(* #32. Six mesh certificates for all large projection orders. *)
From Coq Require QArith ZArith Lqa Lia Qabs List Qround NArith.
From BusyCoq Require Import FIBv8NextScan FIBv8NextMesh FIBv8Scan FIBv8Root FIBv8Large FIBv8Middle FIBv8NextTail.
From BusyCoq Require Individual62 Helper.

Module MeshBase32.
(* Apply the signed mesh at the actual t=j/u. The comparison vector
   need not be positive since the differentiated coefficient vanishes. *)
Import QArith ZArith Lqa Lia.
Import Series27 Transfer27 Cone27 Wave27 D27 HRational27 Scale27
  MidDefs27 MeshDefs32.
Local Open Scope Q_scope.
Local Notation c := constant.
Local Open Scope fps_scope.

Lemma norm_source J k :
  dx (R 6)*source J k ≡ c (factor k)*dx (test*mask J k).
Proof.
  unfold source.
  transitivity (c (factor k)*dx (test*mask J k)*(dx (R 6)*Qinv 6)).
  - ring.
  - rewrite MidBase27.dx_inv. ring.
Qed.
Lemma factor_pos k : (0<factor k)%Q.
Proof. destruct k as [|[|[|[|[|k]]]]]; vm_compute; reflexivity. Qed.
Lemma base_pos u k : (5000<=u)%nat -> pos (power u*R k).
Proof. intro U. apply MidBase27.fire,MidEnergy27.energy. lia. Qed.
Lemma w_pos : pos (W 0).
Proof.
  assert (K:W 0≡dilate (150#151) (c (1#2)*(L*geom 1))).
  { unfold W,adj,b6,disk. cbn [Nat.eqb]. apply dilate_mor. ring. }
  eapply transfer; [symmetry;exact K|].
  intro i. unfold dilate. apply Qmult_le_0_compat.
  - apply Qlt_le_weak,geom_strict. lra.
  - apply mul_pos;[apply const_pos; lra|apply mul_pos;[exact lag_pos|]].
    intro j. apply Qlt_le_weak,geom_strict. lra.
Qed.

Lemma first u h : early -> (5000<=u)%nat -> (h*qn u==1)%Q -> (0<h)%Q ->
  forall j, (qn j<=qn u*(1542#10000))%Q -> (0<=power u j)%Q.
Proof.
  intros (A & P & B) U I H0 j J0.
  assert (S:answer false h (1542#10000) 0 Cases27.V (W 0) (Qinv 0)).
  { exists A. split; [exact P|]. intro i. specialize (B i).
    unfold val in B. cbn [sg].
    pose proof (Qmult_le_0_compat _ _ (Qlt_le_weak _ _ H0)
      (Qmult_le_0_compat _ _ (qn_nneg i) (P i))).
    pose proof (Qmult_le_0_compat _ _ (Qlt_le_weak _ _ H0)
      (mul_pos _ _ w_pos P i)). lra. }
  assert (T:dx (R 0)*Qinv 0 ≡ c 1*dx one).
  { rewrite MidBase27.dx_inv. unfold dx. rewrite dilate_one. ring. }
  pose proof (test_response u (R 0) (W 0) h (MidBase27.log_R 0%nat)
    (base_pos u 0 U) I H0 false _ _ one _ 1 S ltac:(lra) T j ltac:(cbn [sg]; lra)) as N.
  assert (Y:power u*one ≡ power u) by ring.
  rewrite (Y j) in N. cbn [sg] in N. lra.
Qed.

Lemma last J u h : late J -> (5000<=u)%nat -> (h*qn u==1)%Q ->
  (0<h<=1#5000)%Q -> forall k j, (k<6)%nat ->
  ((154#1000)*qn u<=qn j)%Q -> ((test*power u*mask J k)%fps j<=0)%Q.
Proof.
  intros B U I [H0 G] k j K L0.
  set (t:=(qn j*h)%Q).
  assert (T:(qn u*t+0-qn j==0)%Q).
  { unfold t. transitivity (qn j*(h*qn u-1))%Q; [|rewrite I];ring. }
  assert (L1:((154#1000)<=t)%Q).
  { pose proof (Qmult_le_compat_r _ _ _ L0 (Qlt_le_weak _ _ H0)). unfold t. nra. }
  destruct (B k K t h L1 ltac:(lra)) as [A F].
  set (op:=oper h t 0 (W 6) A).
  assert (E:pos (op-source J k)).
  { intro i. specialize (F i). unfold op,sub,add,opp. rewrite oper_at.
    unfold val in F. lra. }
  assert (P:pos (basis u (R 6))).
  { intro i. apply Qmult_le_0_compat;[|apply base_pos;lia].
    apply Qlt_le_weak,geom_strict; lra. }
  pose proof (mul_pos _ _ P E j) as N.
  assert (Z:basis u (R 6)*source J k ≡ c (factor k)*dx (test*power u*mask J k)).
  { unfold basis,dx. rewrite !dilate_mul.
    transitivity (dx (power u)*(dx (R 6)*source J k));[unfold dx;ring|].
    rewrite norm_source. unfold dx. rewrite dilate_mul. ring. }
  assert (Y:basis u (R 6)*(op-source J k) ≡
      basis u (R 6)*op - basis u (R 6)*source J k) by ring.
  rewrite (Y j) in N. unfold sub,add,opp,op in N.
  rewrite (apply_oper u _ _ h (MidBase27.log_R 6%nat) I),T,(Z j),(const_mul _ _ j) in N.
  unfold scale,dx,dilate in N.
  pose proof (Qmult_lt_0_compat _ _ (factor_pos k)
    (geom_strict (100#151) j ltac:(lra))) as F0.
  clear - F0 N. nra.
Qed.
Local Close Scope fps_scope.
Lemma choose u : (5000<=u)%nat ->
  exists f, (2<f)%nat /\
    (forall j, (j<f)%nat -> qn j<=qn u*(1542#10000)) /\
    (forall j, (f<=S j)%nat -> (154#1000)*qn u<=qn j).
Proof.
  intro U. set (z:=(1542*Z.of_nat u+9999)%Z).
  pose proof (Z.div_mod z 10000 ltac:(lia)).
  pose proof (Z.mod_pos_bound z 10000 ltac:(lia)).
  unfold z in *. exists (Z.to_nat ((1542*Z.of_nat u+9999)/10000)).
  split; [lia|]. split; intros j K.
  - assert (A:(10000*Z.of_nat j<=Z.of_nat u*1542)%Z) by lia.
    rewrite Zle_Qle,!inject_Z_mult in A.
    change (10000*qn j<=qn u*1542) in A. lra.
  - assert (A:(154*Z.of_nat u<=1000*Z.of_nat j)%Z) by lia.
    rewrite Zle_Qle,!inject_Z_mult in A.
    change (154*qn u<=1000*qn j) in A. lra.
Qed.

Theorem combine J : early -> late J -> upper J.
Proof.
  intros A B u U.
  assert (G:5000<=qn u).
  { change (inject_Z 5000<=inject_Z (Z.of_nat u)). rewrite <-Zle_Qle. lia. }
  assert (P:0< /qn u) by (apply Qinv_lt_0_compat;lra).
  assert (I:/qn u*qn u==1) by (field;lra).
  assert (H0:/qn u<=1#5000) by nra.
  destruct (choose u U) as [f [F [E L0]]]. exists f.
  split; [exact F|]. split.
  - intros j N. exact (first u _ A U I P j (E j N)).
  - intros k j K N. exact (last J u _ B U I (conj P H0) k j K (L0 j N)).
Qed.
End MeshBase32.

Module MeshDot32.
(* A row uses 200 truncated convolutions against each of the two
   #27 derivative tables.  The vectors are signed, of length <=62. *)
Import QArith Qabs ZArith Lqa Lia List.
Import Series27 D27 MidDefs27 MeshSpec32 MeshRound32 ListNotations.
Local Open Scope Z_scope.
Definition round v := (v+5000000000)/10000000000.
Definition vs := map round MidGrid27.VV.
Definition ws := map round (MidGrid27.WW 6).
Definition check xs :=
  Nat.leb (length xs) 62 && forallb (fun x:Z=>Z.abs x <=? 40000000) xs.
Fixpoint band (xs:list Z) i :=
  nth i xs 0 :: match i with O => [] | S j => band xs j end.
Definition col i :=
  (MidDot27.pack (band vs i),MidDot27.pack (band ws i)).
Definition cols := map col (seq 0 200).
Definition apply_row x y := (MidDot27.exec x (fst y),MidDot27.exec x (snd y)).
Definition run xs := map (apply_row (MidDot27.pack xs)) cols.
Definition machine := engine_of check run.
Local Open Scope Q_scope.
Local Notation q := inject_Z.
Definition small xs := forall x, In x xs -> (-40000000<=x<=40000000)%Z.
Lemma small_ok xs : check xs=true -> (length xs<=62)%nat /\ small xs.
Proof.
  unfold check,small. rewrite Bool.andb_true_iff,Nat.leb_le,forallb_forall.
  intros [K A]. split; [exact K|]. intros x I.
  specialize (A x I). rewrite Z.leb_le in A. lia.
Qed.
Lemma rounded v x :
  Qabs (q v-10000000000000000000*x)<=1 ->
  Qabs (q (round v)-1000000000*x)<=1.
Proof.
  assert (B:(-5000000000<=10000000000*round v-v<=5000000000)%Z).
  { unfold round. pose proof (Z.div_mod (v+5000000000) 10000000000 ltac:(lia)).
    pose proof (Z.mod_pos_bound (v+5000000000) 10000000000 ltac:(lia)). lia. }
  replace (10000000000 * round v - v)%Z with (10000000000 * round v + -v)%Z
    in B by ring.
  destruct B as [L U]. rewrite Zle_Qle,inject_Z_plus,inject_Z_mult,inject_Z_opp in L,U.
  change (-5000000000<=10000000000*q (round v)+ -q v) in L.
  change (10000000000*q (round v)+ -q v<=5000000000) in U.
  intro E. apply Qabs_Qle_condition in E. apply Qabs_Qle_condition. lra.
Qed.

Lemma nth_round l i : nth i (map round l) 0%Z = round (nth i l 0%Z).
Proof. exact (map_nth round l 0%Z i). Qed.
Lemma vc : close vs Cases27.V.
Proof. intros j J. unfold vs. rewrite nth_round. apply rounded,MidGrid27.v_close;assumption. Qed.
Lemma wc : close ws (W 6).
Proof. intros j J. unfold ws. rewrite nth_round. apply rounded,MidGrid27.w_close;assumption. Qed.
Lemma bound x : (-40000000<=x<=40000000)%Z -> Qabs (q x)<=40000000.
Proof.
  intros [A B]. rewrite Zle_Qle in A,B.
  change (-40000000<=q x) in A. change (q x<=40000000) in B.
  apply Qabs_Qle_condition; lra.
Qed.
Lemma valid xs : check xs=true ->
    (forall i,Qabs (data xs i)<=40) /\ (forall i,(62<=i)%nat -> data xs i==0).
Proof.
  intro X. destruct (small_ok _ X) as [L B].
  unfold data. split;intros i.
  - destruct (Nat.lt_ge_cases i (length xs)) as [J|J].
    + pose proof (bound _ (B _ (nth_In xs 0%Z J))) as K.
      apply Qabs_Qle_condition in K. apply Qabs_Qle_condition; split;
      [apply Qle_shift_div_l|apply Qle_shift_div_r];lra.
    + rewrite nth_overflow by lia. vm_compute;discriminate.
  - intro I. rewrite nth_overflow by lia. reflexivity.
Qed.
Local Notation M := 1000000000000000.
Lemma gap {xs vs0 v i} : small xs -> close vs0 v -> (i<200)%nat ->
  Qabs (q (MidDot27.slow xs (band vs0 i)) - M*mul (data xs) v i)
       <=40000000*qn (length xs).
Proof.
  induction i as [|i IH] in xs|-*; intros X V I;
    destruct xs as [|x xs]; cbn [length].
  - rewrite qn0. change (Qabs (0-M*(0*v O))<=40000000*0).
    apply Qabs_Qle_condition; lra.
  - pose proof (V O I) as B. pose proof (bound _ (X x (or_introl eq_refl))) as A.
    pose proof (Qmult_le_compat_nonneg _ _ _ _
      (conj (Qabs_nonneg _) A) (conj (Qabs_nonneg _) B)) as H.
    rewrite <-Qabs_Qmult in H.
    change (Qabs (q (x*nth O vs0 0%Z + MidDot27.slow xs []) -
      M*(q x/1000000*v O))<=40000000*qn (S (length xs))).
    assert (T:MidDot27.slow xs []=0%Z) by (destruct xs; reflexivity).
    rewrite T,Z.add_0_r,inject_Z_mult,qnS.
    pose proof (qn_nneg (length xs)).
    apply Qabs_Qle_condition in H. apply Qabs_Qle_condition.
    unfold Qdiv. change (/1000000) with (1#1000000). lra.
  - assert (Z0:data [] ≡ zero).
    { intro j. unfold data,zero. destruct j;reflexivity. }
    assert (E:mul (data []) v ≡ zero) by (rewrite Z0;ring).
    rewrite (E (S i)),qn0. vm_compute;intro F; discriminate.
  - assert (X0:small xs) by (intros y Y;apply X;right;exact Y).
    specialize (IH xs X0 V ltac:(lia)).
    pose proof (V (S i) I) as B. pose proof (bound _ (X x (or_introl eq_refl))) as A.
    pose proof (Qmult_le_compat_nonneg _ _ _ _
      (conj (Qabs_nonneg _) A) (conj (Qabs_nonneg _) B)) as H.
    rewrite <-Qabs_Qmult in H.
    change (Qabs (q (x*nth (S i) vs0 0%Z + MidDot27.slow xs (band vs0 i)) -
      M*(q x/1000000*v (S i)+mul (data xs) v i))<=40000000*qn (S (length xs))).
    rewrite inject_Z_plus,inject_Z_mult,qnS.
    apply Qabs_Qle_condition in H,IH. apply Qabs_Qle_condition.
    unfold Qdiv. change (/1000000) with (1#1000000). lra.
Qed.
Lemma dot_ok {v vs0} xs i : close vs0 v -> check xs=true -> (i<200)%nat ->
  Qabs (q (MidDot27.exec (MidDot27.pack xs) (MidDot27.pack (band vs0 i)))
           - M*mul v (data xs) i)<=2480000000.
Proof.
  intros V G I. destruct (small_ok _ G) as [L X].
  rewrite MidDot27.exec_ok,!MidDot27.unpack_pack,(comm v _ i).
  pose proof (gap X V I).
  assert (T:qn (length xs)<=62).
  { change (q (Z.of_nat (length xs))<=q 62). rewrite <-Zle_Qle. lia. }
  lra.
Qed.
Theorem machine_ok : sound machine.
Proof.
  split; [exact valid|].
  intros xs G i I. change (exec machine xs) with (run xs).
  unfold run,cols. rewrite map_map.
  rewrite nth_indep with (d':=apply_row (MidDot27.pack xs) (col O))
    by (rewrite length_map,length_seq; lia).
  rewrite (map_nth (fun j=>apply_row (MidDot27.pack xs) (col j)) _ O i),
    seq_nth by lia.
  exact (conj (dot_ok xs i vc G I) (dot_ok xs i wc G I)).
Qed.
End MeshDot32.

(* Reconstruct short signed multipliers from active inequalities.
   This is a search procedure, not part of the soundness argument.
   For j < 62 the coefficient of z[j] in D(t,h)z is t-j*h;
   the remaining coefficients use the already computed prefix. *)
Module MeshBuild32.
Import ZArith List ListNotations MeshTree32 MeshDot32.
Local Open Scope Z_scope.
Definition den := 25600000.
Definition grid := 1000000000.
Definition prec := 100000000000.
Definition round a b := (2*a+b)/(2*b).
Definition terms h :=
  map (fun p => den * fst p + h * snd p) (combine vs ws).
Definition combine_row v w := MidDot27.exec v w.
Definition solve t h v xs i a :=
  let y := den * a * prec + combine_row v xs in
  round y (grid*(t-Z.of_nat i*h)).
Definition init (s:list Z) :=
  combine (seq 0 62) (firstn 62 s).
Definition column t h v (s:list Z) :=
  let step l p := MidDot27.atom (solve t h v l (fst p) (snd p)) :: l in
  fold_left step (init s) [].
(* Extract the residual equation at order j >= 62. Order 199 marks
   the separate last-coefficient bound on w*z. *)
Definition residual c s edge z j :=
  let dot u := combine_row (MidDot27.pack (skipn (j-61) u)) z in
  if Nat.eqb j 199 then dot ws - prec*edge
  else dot c + den*prec*nth j s 0.

(* Homogeneous elimination. Combine columns without division. *)
Definition cancel x y :=
  let a:=hd 0 x in let b:=hd 0 y in
  map (fun p=>a * snd p - b * fst p) (combine (tl x) (tl y)).
Fixpoint eliminate n (l:list (list Z)) :=
  match n,l with
  | S k,x::r=>eliminate k (map (cancel x) r)
  | _,_=>hd [] l
  end.
Definition unit j := map (fun i=>if Nat.eqb i j then grid else 0) (seq 0 200).
Definition scale := repeat 1000000 200.

Definition vertex s t h (spec:list nat*list nat) :=
  let '(holes,eqs):=spec in
  let c:=terms h in let v:=MidDot27.pack (tl c) in
  let prepare src tail weight :=
    let z:=column t h v src in
    map (residual c src tail z) eqs ++ weight :: MidDot27.unpack z in
  let cols:=prepare s 3990000000 prec :: prepare scale 0 0 ::
            map (fun j=>prepare (unit j) 0 0) holes in
  let xs:=eliminate (length eqs) (rev cols) in
  rev (map (fun x=>round (1000000*x) (hd 0 xs)) (tl xs)).

(* Outside the interpolated part a single vector suffices on each
   rectangle. Take the largest lower bound over the four corners
   unless a free coefficient has been specified. *)
Definition flat s a b (recipe:nat * list (nat*Z)) :=
  let '(n,extras):=recipe in
  let v:=MidDot27.pack (tl (terms 0)) in
  let w:=MidDot27.pack (tl (terms 5120)) in
  let step l p :=
    let '(i,y):=p in
    let x:=match find (fun q=>Nat.eqb (fst q) i) extras with
    | Some q=>snd q
    | None=>
      let z:=y+10000 in
      Z.max (Z.max (solve a 0 v l i z) (solve b 0 v l i z))
        (Z.max (solve a 5120 w l i z) (solve b 5120 w l i z))
    end in MidDot27.atom x::l in
  let xs:=fold_left step (firstn n (init s)) [] in
  rev (map (fun x=>round (1000000*x) prec) (MidDot27.unpack xs)).
(* A mesh consists of midpoint subdivisions and a choice of diagonal.
   Intern shared corners in traversal order. Rows 0..8 are the flat
   side strips; their coordinates are common to all six masks. *)
Inductive patch := A | B | H (l r:patch) | V (l r:patch).
Definition corner (p:Z*Z) (l:list (Z*Z)) :=
  let eq q := (Z.eqb (fst p) (fst q) && Z.eqb (snd p) (snd q))%bool in
  let fix pos v :=
    match v with
    | [] => ((9 + length l)%nat,p::l)
    | q::r => if eq q then ((9 + length r)%nat,l) else pos r
    end in pos l.
Definition leaf b a x y d vs :=
  let '(i,vs):=corner (a,y) vs in let '(j,vs):=corner (x,y) vs in
  let '(k,vs):=corner (a,d) vs in let '(m,vs):=corner (x,d) vs in
  (Tile i j k m b,vs).
Fixpoint build p a b c d vs :=
  match p with
  | A => leaf true a b c d vs
  | B => leaf false a b c d vs
  | H l r =>
    let m:=(a+b)/2 in let '(x,v):=build l a m c d vs in
    let '(y,w):=build r m b c d v in (X m x y,w)
  | V l r =>
    let m:=(c+d)/2 in let '(x,v):=build l a b c m vs in
    let '(y,w):=build r a b m d v in (Y m x y,w)
  end.

Definition cuts := [1660;1670;1680;1690;1720;1770;1850;2000;2200].
Definition single i := Tile i i i i true.
Fixpoint strips i l :=
  match l with
  | [] => single i
  | b::r => X (2560*b) (single i) (strips (S i) r)
  end.
Definition assemble s p flat_data point_data :=
  let '(inner,pts):=build p 4019200 4249600 0 5120 [] in
  let tr:=X 4019200 (single 0) (X 4249600 inner
          (strips 1 (firstn 7 (tl cuts)))) in
  let bands:=combine (1540::cuts) (1570::tl cuts++[2200]) in
  let sides:=map (fun f=>flat s (2560*fst (fst f)) (2560*snd (fst f)) (snd f))
                 (combine bands flat_data) in
  let points:=map (fun f=>vertex s (fst (fst f)) (snd (fst f)) (snd f))
                  (combine (rev pts) point_data) in
  (firstn 9 sides ++ points, tr, nth 9 sides []).
End MeshBuild32.

Module MeshRun32.
(* The six masks cover the whole half-strip t>=0.154, h<=1/5000.
   Each entry gives the cuts, the outer strip parameters, and the
   active constraints at the inner vertices, in traversal order. *)
Import ZArith List ListNotations MeshBuild32 MeshDefs32 MeshSpec32
  MeshDot32 MeshCheck32 MeshSourceTable32.
Local Open Scope Z_scope.
Definition masks := [
  (* T *)
  ((H (V (H (V (H (V (H A A) (H A A)) (V A A)) (H (V (H A A) A) (V (H A A) (H A A)))) (V (H (V A
  A) (V A A)) (H (H A A) A))) (H (V (H A (V A A)) (H A A)) (V (H (V (H A A) (H A A)) (H A A))
  (H A (H (V A A) (V A A)))))) (V (H (H (V (V (H A A) A) A) (V (V A A) A)) (V (H (V (H A A) A)
  (V A A)) (H A A))) (H (V (H A (V A A)) (H (H A A) A)) (V (H (V A A) A) (H (V A A) (V A
  A)))))),
  [
  (36%nat,[(1%nat,1824512431861);(2%nat,1163068342936)]);
  (62%nat,[(2%nat,487364566913);(28%nat,-36407520939);(29%nat,-11698373851)]);
  (62%nat,[(2%nat,473809175211);(26%nat,-54850248882);(27%nat,-36496259105);(60%nat,-890754996);(61%nat,-384879105)]);
  (62%nat,[(2%nat,459668487292);(25%nat,-62214345313);(26%nat,-40325562981);(58%nat,-3707073730);(59%nat,-2427475821)]);
  (62%nat,[(2%nat,344091365880);(24%nat,-79230770822);(25%nat,-47660091152);(57%nat,-4181807467);(58%nat,-2795385223)]);
  (62%nat,[(2%nat,258736330127);(22%nat,-75007656975);(59%nat,-1889260219);(60%nat,-1007289598)]);
  (62%nat,[(2%nat,170828792589);(19%nat,-91151214055);(20%nat,-59064038819);(60%nat,-1022126574);(61%nat,-372734799)]);
  (62%nat,[(2%nat,84091703082);(17%nat,-78601060699);(18%nat,-47434972894);(60%nat,-781950057);(61%nat,-307488252)]);
  (62%nat,[(2%nat,117675181502);(3%nat,-220947177246);(16%nat,-41268883874);(61%nat,-261070410)]);
  (13%nat,[(2%nat,127374208410)])],
  ([
  ([44;45],[64;84;199]); ([12;22;48;60],[62;63;65;84;199]); ([4],[64;84]);
  ([58;59;61],[65;66;67;84]); ([22;44;48;60],[62;63;65;84;199]); ([51;52],[62;63;84]);
  ([],[64]); ([2],[64;199]); ([59;60],[63;65;84]); ([41;49;60],[62;63;65;84]);
  ([43;44],[62;63;84]); ([46;47],[62;63;84]); ([],[64]); ([],[64]); ([],[64]);
  ([43;44],[62;63;84]); ([],[64]); ([51;52],[62;63;84]); ([60;61],[62;63;84]);
  ([51;52],[62;63;84]); ([],[64]); ([],[64]); ([41;42],[64;84;199]); ([38;39],[62;63;84]);
  ([40;41],[62;63;84]); ([26;36;60],[62;63;65;84]); ([34;35],[62;63;84]);
  ([35;36],[62;63;84]); ([42;43],[62;63;84]); ([51;52],[62;63;84]); ([45;46],[62;63;84]);
  ([38;39],[62;63;84]); ([43],[62;63]); ([],[64]); ([],[64]); ([],[64]); ([],[64]);
  ([45],[62;63]); ([46;47],[62;63;84]); ([],[64]); ([],[64]); ([50;51;61],[65;66;67;68]);
  ([],[64]); ([],[64]); ([41;42],[62;63;84]); ([50;51;61],[64;65;66;67]);
  ([43;44],[62;63;64]); ([],[64]); ([],[64]); ([],[64]); ([],[64]);
  ([49;50;61],[64;65;66;67]); ([],[64]); ([21;34;60],[62;63;65;84]); ([35],[64;84]);
  ([47;48],[63;84;199]); ([37],[64;84]); ([34],[64;84]); ([34;35],[62;63;84]);
  ([27;35;60],[62;63;65;84]); ([60;61],[62;63;84]); ([36],[64;84]); ([31;32],[62;63;84]);
  ([48;49;61],[62;63;84;199]); ([59;60],[63;65;84]); ([2;28;48;60],[62;63;65;84;199]);
  ([57;58;61],[62;63;64;84]); ([59;60],[63;65;84]); ([28;48],[62;63;84]);
  ([54;55],[62;63;84]); ([56;57],[62;63;84]); ([34],[64;84]); ([60;61],[62;63;84]);
  ([39],[62;63]); ([35;36],[62;63;84]); ([32;33],[62;63;84]); ([37],[62;63]);
  ([40;41],[62;63;77]); ([48;49;61],[63;64;65;66]); ([43],[62;63]); ([43],[62;63]);
  ([31],[64;84]); ([30;31],[62;63;84]); ([31],[64;84]); ([41],[62;63]); ([39],[62;63]);
  ([42],[62;63]); ([29;30],[62;63;84]); ([],[62])])%nat);
  (* X *)
  ((H (V (H (V (H (V (H (V A A) A) (H A A)) (V A A)) (H (V (H A A) A) (V (H A A) (H A A)))) (V (H
  (V A A) (V A A)) (H A A))) (H (V (H A A) (H A A)) (V (H A A) (H A A)))) (V (H (H A A) (V (H
  A (V (H (V A A) (V A A)) A)) (H A A))) (H (V (H A A) (H (H A A) A)) (V (H A A) (H (V A A) (V
  A A)))))),
  [
  (37%nat,[(3%nat,837323149444);(4%nat,369321591502)]);
  (62%nat,[(3%nat,380444710215);(28%nat,-14482046712);(29%nat,-8594307997)]);
  (62%nat,[(3%nat,360593033050);(27%nat,-21324788569);(28%nat,-11075850047)]);
  (62%nat,[(3%nat,344828515379);(26%nat,-36076746021);(27%nat,-23420006047);(59%nat,-2932484312);(60%nat,-1434068798)]);
  (62%nat,[(3%nat,276086623607);(25%nat,-50226042868);(26%nat,-31974312734);(57%nat,-4713384448);(58%nat,-3058805410)]);
  (62%nat,[(3%nat,231379120865);(22%nat,-59103717028);(23%nat,-47344186021);(59%nat,-2108590075);(60%nat,-1106766234)]);
  (62%nat,[(3%nat,195208912881);(20%nat,-52026807430);(21%nat,-35351904271);(60%nat,-1158295965);(61%nat,-421432140)]);
  (62%nat,[(3%nat,199670590587);(18%nat,-42081762173);(19%nat,-29514216614);(60%nat,-883897956);(61%nat,-346422860)]);
  (17%nat,[(3%nat,57632071329);(15%nat,0);(16%nat,-905479715)]);
  (15%nat,[(2%nat,146725627542);(3%nat,0)])],
  ([
  ([42;43],[64;84;199]); ([10;11;48;60],[62;63;65;84;199]); ([10],[64;84]);
  ([56;57;61],[62;63;64;84]); ([4],[64;84]); ([60;61],[63;65;84]);
  ([22;44;48;60],[62;63;65;84;199]); ([53;54],[62;63;84]); ([],[64]); ([2],[64;199]);
  ([61],[63;84]); ([42;48;60],[62;63;65;84]); ([45;46],[62;63;84]); ([48;49],[62;63;84]);
  ([],[62]); ([],[64]); ([],[64]); ([39;40],[62;63;84]); ([],[64]); ([53;54],[62;63;84]);
  ([],[64]); ([54;55],[62;63;84]); ([],[64]); ([],[64]); ([42;45],[64;84;199]);
  ([39;40],[62;63;84]); ([41;42],[62;63;84]); ([26;36;60],[62;63;65;84]);
  ([36;37],[62;63;84]); ([37;38],[62;63;84]); ([48;49],[62;63;84]); ([40;41],[62;63;84]);
  ([43],[62;63]); ([51;52],[62;63;84]); ([],[64]); ([45],[62;63]); ([45],[62;63]); ([],[64]);
  ([],[64]); ([47;48],[62;63;84]); ([],[64]); ([],[64]); ([24;35;60],[62;63;65;84]);
  ([36;37],[62;63;84]); ([24;35;60],[62;63;65;84]); ([33;34],[62;63;84]);
  ([27;35],[62;63;84]); ([36],[64;84]); ([60;61],[62;63;84]); ([50;51],[63;84;199]);
  ([58;59;60],[62;63;64;84]); ([56;57],[62;63;84]); ([59;60],[63;65;84]);
  ([57;58;61],[62;63;64;84]); ([13;29;48;60],[62;63;65;84;199]); ([55;56],[62;63;84]);
  ([56;57],[62;63;84]); ([58;59;60],[62;63;64;84]); ([34],[64;84]); ([61],[63;84]);
  ([39;40],[62;63;84]); ([37],[62;63]); ([42;43],[62;63;84]); ([55;56;61],[67;68;69;70]);
  ([45;46],[62;63;64]); ([43],[62;63]); ([32;33],[62;63;84]); ([31],[64;84]); ([41],[62;63]);
  ([39],[62;63]); ([42],[62;63]); ([30],[62;63]); ([41],[62;63])])%nat);
  (* Y *)
  ((H (V (H (V (H (V (H A A) (H A A)) (V A A)) (H (V (H A A) A) (V (H A A) (H A A)))) (V (H A A)
  (H (H A A) A))) (H (V (H A A) (H A A)) (V (H (H (V A A) (V A A)) (H A A)) (H A (H (V A A) (V
  A A)))))) (V (H (H A A) (V (H (V (H A A) A) (V (H A A) A)) (H A A))) (H (V (H A A) (H (H A
  A) A)) (V (H A A) (H (V A A) (V A A)))))),
  [
  (36%nat,[(2%nat,1211866226789);(3%nat,613631880264)]);
  (62%nat,[(2%nat,750582490546);(28%nat,-27977919011);(29%nat,-15093198441)]);
  (62%nat,[(2%nat,734092296538);(3%nat,0);(27%nat,-32978673744);(28%nat,-14569865843);(61%nat,-34372641)]);
  (62%nat,[(2%nat,724395198906);(3%nat,7921582707);(26%nat,-43287225991);(27%nat,-22093558847);(59%nat,-2607461065);(60%nat,-1332036539)]);
  (62%nat,[(2%nat,642761180412);(25%nat,-57497642268);(26%nat,-27299595018);(57%nat,-4412712725);(58%nat,-2934039905)]);
  (62%nat,[(2%nat,570273342834);(3%nat,-177115029782);(22%nat,-73485402779);(23%nat,-51289963253);(59%nat,-1876462935);(60%nat,-989868749)]);
  (62%nat,[(2%nat,412202234426);(3%nat,-244101801380);(20%nat,-62407667662);(21%nat,-31160044246);(60%nat,-1061011731);(61%nat,-386716302)]);
  (62%nat,[(2%nat,383870283465);(3%nat,-135006942801);(18%nat,-52819764362);(19%nat,-28963702593);(60%nat,-808779722);(61%nat,-317757894)]);
  (16%nat,[(2%nat,279436605313);(3%nat,0);(15%nat,-733034386)]);
  (14%nat,[(2%nat,192306905953);(3%nat,0)])],
  ([
  ([0;1;60],[63;65;84;199]); ([11;12;48;60],[62;63;65;84;199]); ([4],[64;84]);
  ([59;60],[63;65;84]); ([22;44;48;60],[62;63;65;84;199]); ([52;53],[62;63;84]); ([],[64]);
  ([2],[64;199]); ([60;61],[62;63;84]); ([41;44],[64;84;199]); ([44;45],[62;63;84]);
  ([47;48],[62;63;84]); ([],[64]); ([],[64]); ([],[64]); ([41;42],[62;63;84]); ([],[64]);
  ([52;53],[62;63;84]); ([],[64]); ([52;53],[62;63;84]); ([],[64]); ([],[64]);
  ([36;39;60],[62;63;65;84]); ([40;41],[62;63;84]); ([26;36;60],[62;63;65;84]);
  ([36;37],[62;63;84]); ([43;44],[62;63;84]); ([52;53],[62;63;84]); ([46;47],[62;63;84]);
  ([39;40],[62;63;84]); ([43],[62;63]); ([59;60],[62;63;84]); ([],[64]); ([45],[62;63]);
  ([46;47],[62;63;84]); ([],[64]); ([],[64]); ([],[64]); ([],[64]);
  ([52;53;61],[62;63;64;84]); ([],[64]); ([42;43],[62;63;84]); ([52;53;61],[65;66;67;68]);
  ([45;46],[62;63;76]); ([],[64]); ([],[64]); ([],[64]); ([],[64]);
  ([51;52;61],[64;65;66;67]); ([],[64]); ([24;35;60],[62;63;65;84]); ([35;36],[62;63;84]);
  ([27;35;60],[62;63;65;84]); ([32;33],[62;63;84]); ([48;49;61],[62;63;84;199]);
  ([61],[63;84]); ([59;60],[63;65;84]); ([2;28;48;60],[62;63;65;84;199]);
  ([58;59;61],[63;64;65;84]); ([36],[64;84]); ([60;61],[63;65;84]);
  ([3;28;48;60],[62;63;65;84;199]); ([56;57],[62;63;84]); ([13;29;48;60],[62;63;65;84;199]);
  ([55;56],[62;63;84]); ([57;58],[62;63;84]); ([34],[64;84]); ([61],[63;84]); ([39],[62;63]);
  ([37],[62;63]); ([41;42],[62;63;84]); ([50;51;61],[64;65;66;67]); ([43;44],[62;63;64]);
  ([43],[62;63]); ([31;32],[62;63;84]); ([31],[64;84]); ([41],[62;63]); ([39],[62;63]);
  ([42],[62;63]); ([30],[62;63]); ([41],[62;63])])%nat);
  (* U *)
  ((H (V (H (V (H (V (H A A) (H (V A A) A)) (V A (H A A))) (H (V (H A A) A) (V (H A A) (H A A))))
  (V (H (V A A) (V A A)) (H (V A (H A A)) A))) (H (V (H A (V A A)) (H A A)) (V (H (V (H A A)
  (H A A)) (V (H A A) (H A A))) (H (V A A) (V (H A A) (H A A)))))) (V (H (V (H A (V (H A A)
  A)) (H A A)) (V (H (V (H A A) A) (V A A)) (H A A))) (H (V (H A (V A A)) (H (V (H A A) (H A
  A)) (H A B))) (V (H (V A A) A) (H (V A A) (V A A)))))),
  [
  (37%nat,[(2%nat,1454480344441)]);
  (62%nat,[(2%nat,889098546992);(28%nat,-54865359803);(29%nat,-40099780975)]);
  (61%nat,[(2%nat,892303348498);(27%nat,-60117470953);(28%nat,-38620968947)]);
  (62%nat,[(2%nat,873531823657);(3%nat,0);(26%nat,-66519256102);(27%nat,-40960454959);(59%nat,-2336846687);(60%nat,-1256507203)]);
  (62%nat,[(2%nat,772848676490);(25%nat,-81743546859);(26%nat,-43479094562);(57%nat,-4019346461);(58%nat,-2763835694)]);
  (62%nat,[(3%nat,-285219169242);(22%nat,-100466841587);(23%nat,-72264361985);(59%nat,-1662172438);(60%nat,-856821676)]);
  (62%nat,[(3%nat,-342978204250);(20%nat,-85982614199);(21%nat,-47505986835);(60%nat,-953277290);(61%nat,-349578619)]);
  (62%nat,[(3%nat,-364692557368);(18%nat,-70102710239);(19%nat,-35488098712);(60%nat,-725461286);(61%nat,-285834056)]);
  (62%nat,[(2%nat,244283982045);(3%nat,-86359932089);(16%nat,-47382212630);(17%nat,-35741451298);(61%nat,-242454345)]);
  (14%nat,[(2%nat,212417798870);(3%nat,0)])],
  ([
  ([2;39;53;60],[62;63;65;84;199]); ([13;21;49;60],[62;63;65;84;199]); ([4],[64;199]);
  ([58;59;61],[65;66;67;84]); ([22;44;48;60],[62;63;65;84;199]); ([51;52],[62;63;84]);
  ([0],[64;199]); ([7],[64;84]); ([],[64]); ([2],[64;199]); ([60;61],[63;65;84]);
  ([41;49;60],[62;63;65;84]); ([43;44],[62;63;84]); ([47;48],[62;63;84]);
  ([52;53],[62;63;84]); ([46;47],[62;63;84]); ([],[64]); ([],[64]); ([],[64]);
  ([43;44],[62;63;84]); ([],[64]); ([],[84]); ([52;53],[62;63;84]); ([],[64]); ([],[64]);
  ([40;42],[64;84;199]); ([38;39],[62;63;84]); ([40;41],[62;63;84]);
  ([26;36;60],[62;63;65;84]); ([35;36],[62;63;84]); ([36;37],[62;63;84]);
  ([42;43],[62;63;84]); ([46;47],[62;63;84]); ([52;53;61],[62;63;64;84]);
  ([46;47],[62;63;84]); ([39;40],[62;63;84]); ([43],[62;63]); ([],[64]); ([],[64]); ([],[64]);
  ([],[64]); ([45],[62;63]); ([46;47],[62;63;84]); ([],[64]); ([],[64]);
  ([52;53;61],[66;67;68;69]); ([],[64]); ([],[64]); ([42;43],[62;63;84]);
  ([45;46;61],[62;63;64;67]); ([41;42],[62;63;84]); ([51;52;61],[65;66;67;68]);
  ([44;45;61],[62;63;64;65]); ([],[64]); ([],[64]); ([],[64]); ([],[64]);
  ([51;52;61],[64;65;66;67]); ([],[64]); ([],[64]); ([24;35;60],[62;63;65;84]);
  ([34],[64;84]); ([30;37;60],[62;63;65;84]); ([37],[64;84]); ([38],[64;84]);
  ([49;50],[63;84;199]); ([61],[63;84]); ([36],[64;84]); ([35;36],[62;63;84]);
  ([32;33],[62;63;84]); ([48;49;61],[62;63;84;199]); ([59;60],[63;65;84]);
  ([2;28;48;60],[62;63;65;84;199]); ([58;59;61],[63;64;65;84]); ([60;61],[63;65;84]);
  ([28;48],[62;63;84]); ([55;56],[62;63;84]); ([57;58;61],[62;63;64;84]); ([34],[64;84]);
  ([61],[63;84]); ([39],[62;63]); ([36;37],[62;63;84]); ([33;34],[62;63;84]); ([37],[62;63]);
  ([40;41],[62;63;64]); ([44;45],[62;63;64]); ([41],[62;63]); ([50;51;61],[64;65;66;67]);
  ([43;44],[62;63;64]); ([38],[62;63]); ([43],[62;63]); ([43],[62;63]); ([31],[62;84]);
  ([31;32],[62;63;84]); ([31],[64;84]); ([41],[62;63]); ([39],[62;63]); ([42],[62;63]);
  ([30],[62;63]); ([41],[62;63])])%nat);
  (* V *)
  ((H (V (H (V (H (V A A) (V A A)) (H A A)) (V (H (H A A) (V A A)) (H A A))) (H (V (H A A) (H A
  A)) (V (H A A) A))) (V (H (V (V A A) A) (V (H (V A A) (V A A)) A)) (H A A))),
  [
  (13%nat,[(12%nat,-669619727)]);
  (17%nat,[(6%nat,0);(7%nat,0);(8%nat,0);(9%nat,0);(10%nat,0);(11%nat,236344143);(12%nat,0)]);
  (17%nat,[(6%nat,0);(7%nat,0);(8%nat,0);(9%nat,0);(10%nat,0);(11%nat,489552003);(12%nat,0)]);
  (17%nat,[(6%nat,0);(7%nat,0);(8%nat,0);(9%nat,0);(10%nat,0);(11%nat,725907427);(12%nat,0)]);
  (17%nat,[(6%nat,-3661175107);(8%nat,0);(9%nat,0);(10%nat,0);(11%nat,910444310);(12%nat,0)]);
  (17%nat,[(5%nat,0);(6%nat,-3805316582);(8%nat,0);(9%nat,0);(10%nat,0);(11%nat,816800389)]);
  (17%nat,[(5%nat,0);(6%nat,0);(7%nat,0);(8%nat,0);(9%nat,0);(10%nat,77356317);(11%nat,0)]);
  (17%nat,[(5%nat,-1934854733);(7%nat,0);(8%nat,0);(9%nat,0);(10%nat,586059158);(11%nat,0)]);
  (17%nat,[(4%nat,0);(5%nat,0);(6%nat,0);(7%nat,0);(8%nat,0);(9%nat,0);(10%nat,601515425);(11%nat,0)]);
  (17%nat,[(4%nat,0);(5%nat,0);(6%nat,0);(7%nat,0);(8%nat,0);(9%nat,0);(10%nat,221023540);(11%nat,0)])],
  ([
  ([0;15;25;60],[62;63;65;84;199]); ([43;45],[64;84;199]); ([9;10],[62;63;84]); ([61],[63;84]);
  ([28],[62;63]); ([9],[64;84]); ([20;48;60],[62;63;65;84]); ([52;53],[62;63;84]);
  ([57;58;61],[62;63;64;84]); ([39],[62;63]); ([39;40],[62;63;84]); ([],[64]);
  ([1;48;60],[62;63;65;84]); ([53;54],[62;63;84]); ([4;22;49],[62;63;84;199]);
  ([49;50],[62;63;84]); ([45;46],[64;84;199]); ([47;48],[62;63;84]); ([43;44],[62;63;84]);
  ([44;45],[62;63;84]); ([60;61],[63;65;84]); ([50;51],[62;63;84]); ([43],[62;63]);
  ([42],[62;63]); ([50;51],[62;63;84]); ([45],[62;63]); ([45],[62;63]); ([44],[62;63]);
  ([],[64]); ([],[64]); ([],[64]); ([35;41;60],[62;63;65;84]); ([39],[64;84]);
  ([38;39],[62;63;84]); ([41;42],[62;63;84]); ([48;50],[63;84;199]); ([40],[64;84]);
  ([39],[64;84]); ([49;51],[64;84;199]); ([60;61],[62;63;84]); ([40],[64;84]); ([36],[64;84]);
  ([50;51],[62;63;84]); ([41;42],[62;63;84])])%nat);
  (* M *)
  ((H (V (H (V (H (V (H A A) (H (V A A) A)) (V A (H A A))) (H (V (H A A) A) (V (H A A) (H A A))))
  (V (H (V A A) (V A A)) (H (V A (H A A)) A))) (H (V (H A (V A A)) (H A A)) (V (H (V (H A A)
  (H A A)) (V (H A A) (H A A))) (H A (V (H A A) (H A A)))))) (V (H (H A A) (V (H (V (V A A) A)
  (V (H (V A A) A) A)) (H A A))) (H (V (H A A) (H (V (H A A) (H A A)) (V A (H A A)))) (V (H A
  A) (H (V A A) (V A A)))))),
  [
  (38%nat,[(2%nat,1369758801136);(3%nat,899910013793)]);
  (62%nat,[(3%nat,175907873429);(29%nat,-45839991824);(30%nat,-29603726660)]);
  (62%nat,[(3%nat,174523193406);(28%nat,-51338450035);(29%nat,-27859236510)]);
  (62%nat,[(3%nat,170656298666);(27%nat,-55079120076);(28%nat,-28120318387);(60%nat,-1481995432)]);
  (62%nat,[(3%nat,67772852453);(26%nat,-69497283125);(27%nat,-32110584542);(57%nat,-4364359864);(58%nat,-3026518125)]);
  (62%nat,[(3%nat,20730963375);(23%nat,-83215686168);(24%nat,-55495053613);(59%nat,-1862298666);(60%nat,-974981120)]);
  (62%nat,[(3%nat,0);(21%nat,-65887821081);(22%nat,-40678839879);(60%nat,-1006092407);(61%nat,-374493679)]);
  (62%nat,[(3%nat,4835049820);(19%nat,-50670621315);(20%nat,-31237035661);(60%nat,-773303590);(61%nat,-304391601)]);
  (16%nat,[(2%nat,232140985810);(3%nat,0)]);
  (16%nat,[(2%nat,149387008909);(3%nat,0);(15%nat,882351066)])],
  ([
  ([5;53;60],[63;65;84;199]); ([11;12;49;60],[62;63;65;84;199]); ([4],[64;199]);
  ([59;60],[63;65;84]); ([22;45;48;60],[62;63;65;84;199]); ([52;53],[62;63;84]);
  ([0],[62;199]); ([7],[64;84]); ([],[64]); ([2],[64;199]); ([60;61],[62;63;84]);
  ([41;43;60],[62;63;65;84]); ([44;45],[62;63;84]); ([47;48],[62;63;84]);
  ([53;54],[62;63;84]); ([47;48],[62;63;84]); ([],[64]); ([],[64]); ([],[64]);
  ([41;42],[62;63;84]); ([],[64]); ([],[64]); ([53;54],[62;63;84]); ([],[64]); ([],[64]);
  ([40;42],[64;84;199]); ([39;40],[62;63;84]); ([41;42],[62;63;84]);
  ([26;36;60],[62;63;65;84]); ([35;36],[62;63;84]); ([37;38],[62;63;84]);
  ([43;44],[62;63;84]); ([47;48],[62;63;84]); ([53;54;61],[67;68;69;70]);
  ([47;48],[62;63;84]); ([40;41],[62;63;84]); ([43],[62;63]); ([59;60],[62;63;84]); ([],[64]);
  ([],[64]); ([],[64]); ([45],[62;63]); ([45;46],[62;63;84]); ([],[64]); ([],[64]);
  ([54;55;61],[67;68;69;70]); ([],[64]); ([],[64]); ([43;44],[62;63;84]);
  ([46;47;61],[64;65;66;67]); ([42;43],[62;63;79]); ([54;55;61],[67;68;69;70]);
  ([46;47;61],[63;64;65;66]); ([],[64]); ([],[64]); ([],[64]); ([54;55;61],[66;67;68;69]);
  ([],[64]); ([],[64]); ([24;35;60],[62;63;65;84]); ([36;37],[62;63;84]);
  ([27;35;60],[62;63;65;84]); ([33;34],[62;63;84]); ([50;51],[63;84;199]);
  ([60;61],[62;63;84]); ([58;59;61],[63;64;65;84]); ([61],[63;84]); ([59;60],[63;65;84]);
  ([36],[64;84]); ([60;61],[62;63;84]); ([12;28;48;60],[62;63;65;84;199]);
  ([56;57],[62;63;84]); ([57;58;61],[62;63;64;84]); ([3;4;27],[62;63;84;199]);
  ([56;57],[62;63;84]); ([58;60;61],[62;63;64;84]); ([34],[64;84]); ([61],[63;84]);
  ([39;40],[62;63;67]); ([37],[62;63]); ([42;43],[62;63;64]); ([45;46;61],[62;63;64;65]);
  ([41;42],[62;63;64]); ([54;55;61],[66;67;68;69]); ([45;46],[62;63;64]); ([41],[62;63]);
  ([41],[62;63]); ([43],[62;63]); ([43],[62;63]); ([32;33],[62;63;84]); ([31],[64;84]);
  ([39],[62;63]); ([42],[62;63]); ([30],[62;63]); ([41],[62;63])])%nat)].
Definition prepare k :=
  let '(p,flat,pts) := nth k masks (A,[],[]) in
  assemble (zs k) p flat pts.
Definition run k :=
  let '(rows,t,xs) := prepare k in MeshCheck32.check machine (zs k) rows t xs.

Lemma all_masks k : (k<6)%nat -> solved machine (zs k).
Proof.
  assert (H:forallb run (seq 0 6)=true) by Helper.native_check_eq.
  intro K. apply forallb_forall with (x:=k) in H; [|apply in_seq;split;[apply PeanoNat.Nat.le_0_l|exact K]].
  unfold run in H. destruct (prepare k) as [[v t] b]. exists v,t,b; exact H.
Qed.
Theorem late J : table J zs -> tails J -> far -> MeshDefs32.late J.
Proof.
  intros A B C k K. exact (checked machine_ok (A k K)
    (fun i I=>B k i K I) C (all_masks _ K)).
Qed.
End MeshRun32.

Module Mesh32.
(* Uniform upper projection orders of #32: combine the six tables, the
   analytic tails and the triangulated, reflected integer checker. *)
Theorem late : MeshDefs32.late Series32.J.
Proof.
  exact (MeshRun32.late _ MeshSource32.table MeshTail32.tails MeshFar32.far).
Qed.
Theorem upper : MeshDefs32.upper Series32.J.
Proof.
  exact (MeshBase32.combine _ MeshEarly32.early late).
Qed.
End Mesh32.

(* #32. Bounded histories and reduction to the low projection orders. *)

Module SafetyFrame32.
(* The two-row relaxation for #32, reusing the #27 coordinates.  The
   stronger last row of [together] keeps track of the price p' of the
   new third projection.  This row matters for short sequences of passes. *)
Import Individual62.
Import ZArith Lia List.
Import Star27 Frame27 LP27 Rows27 Machine32 Init32 Clock32
  ListNotations.
Local Open Scope Z_scope.
Definition together r s := common r s /\ tight r s.

Definition extra i :=
  times 64 (minus (Yr i) (f (S i))) ++ times (-32) (p (S i)) ++
  times 3 (times 8 (minus (h i) (p i)) ++ a i) ++ times 1408 unit.
Lemma extra_ok r u i : total u=1 -> together (r i) (r (S i)) ->
  valid (env r u) (extra i).
Proof.
  unfold together,tight,Y,X,a8,extra. intros T K.
  unfold valid,Yr,Xr,a,d,g,c,e,h,p,f,m,z;
  repeat first [rewrite val_app|rewrite val_times|rewrite val_minus|
                rewrite val_unit|rewrite val_col by lia];
  cbn beta iota; lia.
Qed.

Lemma fields t m z :
  fm (get t m z)=m /\ fz (get t m z)=z /\ fd (get t m z)=dim t /\
  fg (get t m z)-fc (get t m z)=gap t.
Proof. destruct t as [[d0 g0 c0] [[e0 h0 p0] t]]. repeat split. Qed.
End SafetyFrame32.

Module SafetyDual32.
(* A single row basis for fresh histories of lengths 2..8 and for the
   seven-step suffix of all longer histories.  No padding or birth mix. *)
Import ZArith Lia List.
Import Frame27 LP27 Rows27 SafetyFrame32 ListNotations.
Local Open Scope Z_scope.

Definition tags i : Z := if Nat.eqb i O then 1 else 0.
Lemma scale_one : total tags=1.
Proof. reflexivity. Qed.
Definition entry r := env r tags.
Definition mc i := nth i [0;0;172500;284832;400200;510600;621000;788670;1001610] 0.
Definition er i := nth i [0;0;35425000;79734860;135822160;201982684;280798095;
                            391041053;533923167] 0.
Fixpoint prior k i :=
  match i with
  | O => []
  | S j => times (Dual27.za k) (z j) ++ times (Dual27.db k) (d j) ++ prior (S k) j
  end.
Fixpoint due (r:nat->frame) k i :=
  match i with
  | O => 0
  | S j => Dual27.za k*fz (r j)+Dual27.db k*fd (r j)+due r (S k) j
  end.
Definition testrow (old:bool) i :=
  times 500000 (z i) ++ times (-1) (prior 1 i) ++
    if old then times (-mc (S i)) (m O) else times (er i) unit.
Definition pressure r (old:bool) i :=
  due r 1 i <= 500000*fz (r i) + (if old then -mc (S i)*fm (r O) else er i).
Lemma val_prior r k i : val (entry r) (prior k i)=due r k i.
Proof.
  unfold entry. induction i in k|-*; cbn [prior due]; [reflexivity|].
  rewrite !val_app,!val_times,val_z,val_d,IHi. ring.
Qed.
Lemma testrow_ok r old i : pressure r old i -> valid (entry r) (testrow old i).
Proof.
  unfold pressure,valid,testrow. intro A.
  rewrite !val_app,!val_times,val_prior. unfold entry.
  destruct old; rewrite val_z,val_times,?val_m,?val_unit,?scale_one; lia.
Qed.

Definition pair u x := [minus u (times x unit);minus (times x unit) u].
Definition seed_rows (old:bool) :=
  if old then [minus (m O) (times 3300 unit)] else
  [times (-1) (m O)] ++ pair (d O) 3 ++ pair (g O) 5 ++ pair (c O) 1 ++
  pair (e O) 3 ++ pair (h O) 5 ++ pair (p O) 1 ++ pair (f O) 3 ++
  [minus (z O) (times 188 unit);minus (z 1) (times 3172 unit)].
Definition initial (r:nat->frame) (old:bool) :=
  if old then 3300<=fm (r O) else
  r O = F 3 5 1 3 5 1 3 0 (fz (r O)) /\ 188<=fz (r O) /\ 3172<=fz (r 1%nat).
Lemma seed_ok r old : initial r old -> holds (entry r) (seed_rows old).
Proof.
  destruct old; unfold seed_rows,initial,holds,entry,pair; cbn [app]; intro A.
  - constructor; [|constructor]. unfold valid.
    rewrite val_minus,val_times,val_m,val_unit,scale_one. lia.
  - destruct A as (A & B & C).
    repeat apply Forall_cons; try apply Forall_nil;
      unfold valid,d,g,c,e,h,p,f,m,z;
      repeat first [rewrite val_times|rewrite val_minus|rewrite val_unit|
        rewrite scale_one|rewrite val_col by lia];
      cbn beta iota; try rewrite A; cbn [fd fg fc fe fh fp ff fm fz]; lia.
Qed.

Definition rows n old l :=
  seed_rows old ++ flat_map fixed (seq 0 (S n)) ++
  flat_map usual (seq 0 n) ++ map extra (seq 0 n) ++
  map (testrow old) (seq 0 (S n)) ++ deep (Nat.pred n) ++
  Dual27.additional (n-2) l.
Definition target n :=
  (z n ++ times 2 (minus (g n) (c n)) ++ times (-50) unit).
Definition solved n old l := exists c, check (rows n old l) c (target n)=true.
Definition complete n old := forall b, exists l, Dual27.follows b (n-2) l /\ solved n old l.
Definition cases := forall n old, (2<=n<=8)%nat -> (old=true -> n=7%nat) -> complete n old.

Section Witness.
Variables (r:nat->frame) (b:nat->mode) (n:nat) (old:bool).
Hypothesis (N:(2<=n)%nat) (A:initial r old)
           (F:forall i,(i<=n)%nat -> static (r i))
           (C:forall i,(i<n)%nat -> together (r i) (r (S i)))
           (P:forall i,(i<=n)%nat -> pressure r old i)
           (D:direct (r (Nat.pred n)) (r n))
           (B:forall i,(i<n)%nat -> detail (b i) (r i) (r (S i))).

Lemma more_ok i l : (i<n)%nat -> Dual27.follows b i l ->
  holds (entry r) (Dual27.additional i l).
Proof.
  induction l as [|a l IH] in i|-*; cbn [Dual27.additional Dual27.follows];
    intros I G; [constructor|].
  destruct G as [-> H]. unfold holds. rewrite Forall_app. split.
  - apply branch_ok; [exact scale_one|now apply B].
  - apply IH; [lia|exact H].
Qed.

Lemma all_ok l : Dual27.follows b (n-2) l -> holds (entry r) (rows n old l).
Proof.
  intro L. unfold holds,rows. repeat rewrite Forall_app. repeat split.
  - now apply seed_ok.
  - rewrite Forall_forall. intros u H. apply in_flat_map in H as (i & K & J).
    apply in_seq in K. pose proof (fixed_ok r tags scale_one i (F i ltac:(lia))) as G.
    unfold holds in G. rewrite Forall_forall in G. now apply G.
  - rewrite Forall_forall. intros u H. apply in_flat_map in H as (i & K & J).
    apply in_seq in K. pose proof (usual_ok r tags scale_one i (proj1 (C i ltac:(lia)))) as G.
    unfold holds in G. rewrite Forall_forall in G. now apply G.
  - apply Forall_map. rewrite Forall_forall. intros i H. apply in_seq in H.
    apply extra_ok; [exact scale_one|apply C; lia].
  - apply Forall_map. rewrite Forall_forall. intros i H. apply in_seq in H.
    apply testrow_ok. apply P; lia.
  - apply deep_ok; [exact scale_one|]. now replace (S (Nat.pred n)) with n by lia.
  - apply more_ok; [lia|exact L].
Qed.
Theorem combine : complete n old -> (forall i,positive (r i)) ->
  50<=fz (r n)+2*(fg (r n)-fc (r n)).
Proof.
  intros R E. destruct (R b) as [l [L [k V]]].
  assert (U:forall i,0<=tags i) by (intros [|i]; unfold tags; cbn [Nat.eqb]; lia).
  pose proof (sound V (env_pos r tags E U) (all_ok l L)) as G.
  unfold valid,target,g,c in G.
  rewrite !val_app,val_times,val_times,val_minus,val_minus,
    val_unit,scale_one,val_z,!val_col in G by lia. cbn beta iota in G. lia.
Qed.
End Witness.
End SafetyDual32.

Module SafetyJ32.
(* The #32 baseline with both poles removed.  Only the already verified
   bounds for t=(a-1)/(1-L)^2 from #27 are needed. *)
Import Lia ZArith QArith Lqa.
Import Series27 HAlg27 H27 Series32.
Local Open Scope Q_scope.
Local Open Scope fps_scope.

Definition baseline : ser := fun n => (3*qnat n + (33#2))%Q.
Lemma baseline_eq : U*U*baseline ≡ constant (33#2) - constant (27#2)*L.
Proof.
  transitivity (baseline - delay baseline - delay baseline + delay (delay baseline)).
  - rewrite <- !delay_mul. unfold U. ring.
  - rewrite (comm _ L), delay_mul. intros [|[|i]]; try reflexivity.
    unfold sub, add, opp. cbn [delay constant]. unfold baseline.
    rewrite !qnat_step. ring.
Qed.

Lemma J_formula : J ≡ baseline - constant (9#2) -
    constant 3 * delay (delay t) - constant 3 * delay t.
Proof.
  apply cancel_U, cancel_U. rewrite <- !delay_mul.
  rewrite (assoc U U), (assoc U U).
  change U with (one-L). rewrite Series32.J_num. fold U. unfold Jnumer. rewrite unpole.
  transitivity (U*U*baseline - U*U*constant (9#2) -
    U*U*(constant 3 * (L * (L*t)) + constant 3 * (L*t))).
  - rewrite baseline_eq. unfold U. ring.
  - ring.
Qed.
Local Close Scope fps_scope.

Lemma J_rest n : J (S (S n)) == 3 * qnat (S (S n)) + (33#2) - 3*t n - 3*t (S n).
Proof.
  pose proof J_formula as E. rewrite !const_mul in E.
  rewrite (E (S (S n))). unfold sub, add, opp, scale, baseline.
  cbn [delay constant]. ring.
Qed.
Lemma J_bound n : 0 <= J n <= 24 + 4 * inject_Z (Z.of_nat n).
Proof.
  destruct n as [|[|n]]; [vm_compute; split; discriminate..|].
  rewrite J_rest. fold (qnat (S (S n))).
  pose proof (qnat_pos (S (S n))). pose proof (t_tail n). pose proof (t_all n). lra.
Qed.

End SafetyJ32.

Module SafetyQr32.
(* One use of the zero-order projection per prefix.  The terminal
   parameter z is an integer upper bound; the actual input can be rational. *)
Import ZArith QArith Lia Lqa Qabs List.
Import Star27 Series27 Transfer27 Cone27 Window27 HNorm27 H27 Qr27
  Clock32 Series32 SafetyJ32 ListNotations.
Local Open Scope Q_scope.
Local Notation q := inject_Z.

Definition budget h z := exists T, T O <= q z /\
  pos (Cone27.test*(replay h T-J-constant 82))%fps.
Lemma earlier {h r x v z} : budget (Call x v r::h) z -> budget h x.
Proof.
  intros [T [_ K]]. exists (source (q x) (q (dim r)) (q v) T).
  split; [rewrite source0; apply Qle_refl|exact K].
Qed.
Lemma starts z : budget [] z -> (94<=z)%Z.
Proof.
  intros [T [U K]]. specialize (K O).
  change (0<=(1-0*weights O)*((T O+ -J O)+ -82)) in K.
  assert (J O == 12) as E by reflexivity. rewrite E in K.
  rewrite Zle_Qle. change (94<=q z). lra.
Qed.

Definition debt k h := billQR k h.

Definition price i := J i + (if Nat.ltb i 2 then 0 else 3).
Definition err n := 5 - J n + mul beta price n + 82*beta n.
Lemma charged {h t z} : Log h t -> budget h z ->
    debt 1%nat h <= q z + err (length h).
Proof.
  intros A [T [U F]]. specialize (F (length h)).
  assert (E: same (Cone27.test*(replay h T-J-constant 82))%fps
         (Cone27.test*(replay h T-J)+constant 82*beta-constant 82)%fps).
  { assert (G : same Cone27.test (sub one beta)) by (unfold Cone27.test,beta; rewrite delay_mul; reflexivity).
    rewrite G. ring. }
  rewrite (E _) in F. unfold sub,add,opp in F. rewrite (const_mul 82 beta _) in F.
  assert (0<=constant 82 (length h)) by (destruct (length h);cbn [constant];lra).
  change (0<=mul Cone27.test (sub (replay h T) J) (length h)+82*beta (length h)+
    -constant 82 (length h)) in F.
  pose proof (history_bound J price (fun i=>Qle_refl _) T 82 A ltac:(lra)).
  unfold debt,err. lra.
Qed.

Lemma cost_upper n : (2<=n)%nat -> err n <= 342 * beta n.
Proof.
  intro N. pose proof (Qr27.cost_upper n N) as E.
  assert (P:pos (sub cost price)).
  { intro i. unfold sub,add,opp,cost,price. pose proof (J_bound i). lra. }
  pose proof (mul_pos _ _ beta_pos P n) as G.
  assert (F:same (mul beta (sub cost price)) (sub (mul beta cost) (mul beta price))) by ring.
  rewrite (F n) in G. unfold sub,add,opp in G.
  assert (Z:Qr27.err n=5+mul beta cost n) by (destruct n as [|[|i]]; [lia|lia|reflexivity]).
  rewrite Z in E. pose proof (J_bound n). unfold err. lra.
Qed.

End SafetyQr32.

Module SafetyTrace32.
(* Old calls pay their own mass. At the second call there is enough
   credit to pay the whole convolution error, whatever the old length. *)
Import Individual62.
Import ZArith QArith Lia Lqa List.
Import Star27 Machine32 Init32 Clock32 Marks32 Trace32 Qr27 SafetyQr32
  ListNotations.
Local Open Scope Z_scope.

Inductive Trace : list event -> tape -> Z -> Prop :=
| start : Trace [] bare 0
| step h r t x v m k :
    Trace h r m -> 18<=x -> 3<=dim r -> (v=0 \/ v=2) ->
    Run x v r t -> budget h x -> (length h=1%nat -> 1586<=x) ->
    3<=k<=13 -> Bound 0 (m+2*x+dim r+k) t ->
    Trace (Call x v r::h) t (m+2*x+dim r+k).

Lemma trace_ok {h t m} : Trace h t m -> 0<=m /\ exists a, Bound a m t.
Proof.
  induction 1.
  - split; [lia|exists 1; apply blank_mass].
  - split; [lia|exists 0; assumption].
Qed.
Lemma trace_mass {h t m} : Trace h t m -> (2<=length h)%nat -> 3300<=m.
Proof.
  induction 1 as [|h r t x v m k D IH X R V H A E K B]; cbn [length]; [lia|].
  intro L. destruct (Nat.eq_dec (length h) 1) as [F|F].
  - specialize (E F). destruct D as [|l a b y w p q G Y N W T P U C D0];
      cbn [length] in F; [lia|].
    assert (l=[]) by (destruct l; [reflexivity|cbn [length] in F; lia]).
    subst l. apply starts in P. pose proof (trace_ok G). lia.
  - specialize (IH ltac:(lia)). lia.
Qed.

Lemma traces {h t a z} : Book h t a -> budget h z -> exists m, Trace h t m.
Proof.
  induction 1 as [|h r t x v i a b L IH X D V K R] in z|-*;
    intros H0; [exists 0;constructor|].
  pose proof (earlier H0) as W.
  destruct (IH _ W) as [m U]. destruct (trace_ok U) as [_ [a0 H]].
  pose proof (saved_dim L) as G.
  pose proof (plain_run _ _ _ _ _ _ R) as R0.
  destruct (run_mass _ _ _ _ R0 X V a0 m 0 H ltac:(lia)) as (k & A & B).
  exists (m+2*x+dim r+(v+k)). apply step; try assumption.
  - intro F. pose proof (head_book L) as I0.
    destruct h as [|[u w s] [|p h]]; cbn [length] in F; try lia.
    cbn [Streams.hd label] in I0. rewrite I0 in K. cbn [hit] in K. lia.
  - lia.
  - replace (m+2*x+dim r+(v+k)) with (m+2*x+dim r+v+k) by lia. exact B.
Qed.

Local Open Scope Q_scope.
Local Notation q := inject_Z.
(* The last seven transitions need only indices 2..8 of this bound.
   Index 9 bridges to the tail estimate from #27. *)
Definition share k := beta k *
  (if (k<=?8)%nat then 3#10 else if (k<=?9)%nat then 6#25 else 1#5).
Lemma portions k : (2<=k)%nat ->
  share k <= B k /\ share k <= share (S k) /\ share k <= beta k*(3#10).
Proof.
  intro K. destruct (le_dec k 9) as [N|N].
  - rewrite B_small by assumption.
    destruct k as [|[|[|[|[|[|[|[|[|[|k]]]]]]]]]];
      [lia|lia|repeat split; vm_compute; discriminate..|lia].
  - unfold share. rewrite (proj2 (Nat.leb_gt k 8) ltac:(lia)),
      (proj2 (Nat.leb_gt k 9) ltac:(lia)),
      (proj2 (Nat.leb_gt (S k) 8) ltac:(lia)),
      (proj2 (Nat.leb_gt (S k) 9) ltac:(lia)).
    pose proof (B_bound k K). pose proof (beta_mono k (S k) ltac:(lia)).
    pose proof (beta_pos k). lra.
Qed.
Lemma contribution k x d m b l :
  (2<=k)%nat -> (18<=x)%Z -> (3<=d)%Z -> (0<=m)%Z -> (b<=13)%Z ->
  (l=1%nat -> (1586<=x)%Z) ->
  share k*q (m+2*x+d+b) + (if Nat.eqb l 1 then 342*beta (S k) else 0) <=
    beta k*q x+B k*q d+share (S k)*q m.
Proof.
  intros K X D M U L.
  destruct (portions k K) as (F & G & H). pose proof (beta_pos k) as P.
  assert (A : (3#10)*q (2*x+13)+(if Nat.eqb l 1 then 590 else 0)<=q x).
  { rewrite inject_Z_plus,inject_Z_mult. destruct (Nat.eqb l 1) eqn:E.
    - apply Nat.eqb_eq in E. specialize (L E). rewrite Zle_Qle in L,U.
      unfold inject_Z in *. lra.
    - rewrite Zle_Qle in X,U. unfold inject_Z in *. lra. }
  assert (R:0<=q m) by (change (q 0<=q m);now rewrite <- Zle_Qle).
  assert (S0:0<=q d) by (change (q 0<=q d);rewrite <- Zle_Qle;lia).
  assert (T:beta (S k)<=(17#10)*beta k).
  { destruct (Nat.eq_dec k 2) as [->|J].
    - vm_compute. discriminate.
    - pose proof (beta_upper k ltac:(lia)). lra. }
  assert (P0:0<=share k).
  { unfold share. destruct (k<=?8)%nat,(k<=?9)%nat; lra. }
  assert (P1:0<=q (2*x+13)) by (change (q 0<=q (2*x+13)); rewrite <-Zle_Qle; lia).
  assert (P2:q (m+2*x+d+b)<=q m+q d+q (2*x+13))
    by (rewrite <-!inject_Z_plus,<-Zle_Qle; lia).
  destruct (Nat.eqb l 1); nra.
Qed.

Lemma saved {h t m} k : Trace h t m -> (2<=k)%nat ->
  share k*q m + (if (2<=?length h)%nat then
    342*beta (Nat.pred (k+length h)) else 0) <= debt k h.
Proof.
  induction 1 as [|h r t x v m b D IH X R V H A E K U] in k|-*; intro L.
  - change (share k*0+0<=0). lra.
  - specialize (IH (S k) ltac:(lia)).
    pose proof (contribution k x (dim r) m b (length h) L X R (proj1 (trace_ok D))
      ltac:(lia) E).
    change (debt k (Call x v r::h)) with (beta k*q x+B k*q (dim r)+debt (S k) h).
    cbn [length]. rewrite Nat.add_succ_r. rewrite Nat.add_succ_l in IH.
    cbn [Nat.pred] in IH|-*.
    destruct (length h) as [|[|n]]; cbn [Nat.leb Nat.eqb] in *;
      try rewrite Nat.add_1_r; lra.
Qed.

Lemma old_charge {h t m} k : Trace h t m -> (2<=length h)%nat -> (2<=k)%nat ->
  share k*q m+err (Nat.pred (k+length h)) <= debt k h.
Proof.
  intros D N K. pose proof (saved k D K) as E.
  rewrite (proj2 (Nat.leb_le 2 _) N) in E.
  pose proof (cost_upper (Nat.pred (k+length h)) ltac:(lia)). lra.
Qed.
End SafetyTrace32.

Module SafetySlice32.
(* A trace cut to either a fresh history or a suffix whose prefix
   contains at least the first two calls.  The final input is rounded up. *)
Import Individual62.
Import ZArith Lia List.
Import Star27 Frame27 Machine32 Init32 Clock32 SafetyQr32
  SafetyTrace32 SafetyFrame32 ListNotations.
Local Open Scope Z_scope.

Inductive Slice (r:nat->frame) : bool -> nat -> list event -> tape -> Z -> Z -> Prop :=
| fresh z :
    r O=get bare 0 (2*z) -> budget [] z ->
    Slice r false O [] bare 0 z
| prior h t m z :
    (2<=length h)%nat -> Trace h t m -> Log h t -> budget h z -> 18<=z ->
    r O=get t m (2*z) -> Slice r true O h t m z
| advance old n h s t x v m k z :
    Slice r old n h s m x -> 18<=x -> 3<=dim s ->
    Trace (Call x v s::h) t k -> Log (Call x v s::h) t ->
    budget (Call x v s::h) z -> 18<=z -> (h=[] -> 1586<=z) ->
    r (S n)=get t k (2*z) ->
    together (r n) (r (S n)) ->
    (exists b, detail b (r n) (r (S n))) ->
    (gap t<6 -> direct (r n) (r (S n))) ->
    Slice r old (S n) (Call x v s::h) t k z.

Lemma last {r old n h t m z} : Slice r old n h t m z ->
  Trace h t m /\ Log h t /\ budget h z /\ r n=get t m (2*z).
Proof. destruct 1; repeat split; first [assumption|constructor]. Qed.
Definition length_ok (old:bool) n (h:list event) :=
  if old then (n+2<=length h)%nat else n=length h.

Lemma build n old h t m z : Trace h t m -> Log h t -> budget h z -> 18<=z ->
  (length h=1%nat -> 1586<=z) -> length_ok old n h ->
  forall tail:nat->frame, exists r, Slice r old n h t m z /\
                                  forall i,(n<i)%nat -> r i=tail i.
Proof.
  induction n as [|n IH] in h,t,m,z|-*; intros U D E Z W0 A tl.
  - exists (fun i=>match i with O=>get t m (2*z) | _=>tl i end). split.
    + destruct old.
      * apply prior; assumption || reflexivity.
      * destruct U; [apply fresh; auto|unfold length_ok in A; discriminate].
    + intros [|i]; [lia|reflexivity].
  - destruct U as [|h s t x v m k U X G V R P J K B0].
    + destruct old; unfold length_ok in A; cbn [length] in A; lia.
    + assert (L: Log h s) by (inversion D; subst; assumption).
      assert (A0:length_ok old n h) by
        (destruct old; unfold length_ok in *; cbn [length] in A; lia).
      destruct (IH _ _ _ _ U L P X J A0
        (fun i => if Nat.eqb i (S n) then get t (m+2*x+dim s+k) (2*z) else tl i))
        as (r & W & T).
      pose proof (T (S n) ltac:(lia)) as F0. rewrite Nat.eqb_refl in F0.
      pose proof (last W) as (_ & _ & _ & F1).
      destruct (trace_ok U) as [_ [a H]].
      destruct (local_rows 6 k (2*z) R ltac:(lia) H ltac:(lia)
        ltac:(repeat split;lia)) as ([C T0] & J0 & J1).
      assert (together (get s m (2*x)) (get t (m+2*x+dim s+k) (2*z))) by (split; [exact C|apply T0;lia]).
      exists r. split.
      * eapply advance; [exact W|lia|lia|eapply step; eassumption|exact D|exact E|exact Z|
          intros ->;apply W0;reflexivity|exact F0|..]; rewrite F1,F0; assumption.
      * intros i I. rewrite T by lia. rewrite (proj2 (Nat.eqb_neq i (S n)) ltac:(lia)).
        reflexivity.
Qed.

End SafetySlice32.

Module SafetyCharge32.
(* Rounding the analytic bounds into integer inequalities. *)
Import Individual62.
Import ZArith Lia List QArith Lqa.
Import Star27 Series27 Frame27 Qr27 Clock32 Series32 SafetyJ32 SafetyQr32
  SafetyTrace32 SafetyFrame32 SafetySlice32 SafetyDual32 ListNotations.
Local Open Scope Q_scope.
Local Notation q := inject_Z.

Definition shortJ i := nth i [12;81#4;189#8;837#32;1863#64;513#16;
  8937#256;77517#2048;167157#4096] 0.
Definition shortprice i := shortJ i+(if (i<?2)%nat then 0 else 3).
Lemma short_eq i : (i<=8)%nat -> J i == shortJ i.
Proof.
  intros K. destruct i as [|[|i]]; [reflexivity|reflexivity|rewrite J_rest].
  destruct i as [|[|[|[|[|[|[|i]]]]]]]; [vm_compute; reflexivity..|lia].
Qed.
Lemma short_conv i p : (i<=8)%nat -> mul p price i == mul p shortprice i.
Proof.
  intro K. induction i as [|i IH] in K,p|-*; cbn [mul].
  - unfold price,shortprice. rewrite short_eq by lia. reflexivity.
  - rewrite (IH (tail p) ltac:(lia)). unfold price, shortprice at 1.
    rewrite short_eq by assumption. reflexivity.
Qed.
Lemma round_err i : (i<=8)%nat -> 1000000*err i<=q (er i).
Proof.
  intro K. unfold err. rewrite short_eq,short_conv by assumption.
  destruct i as [|[|[|[|[|[|[|[|[|i]]]]]]]]]; [vm_compute;discriminate..|lia].
Qed.
Lemma round_m k : (k<=8)%nat -> q (mc k)<=1000000*share k.
Proof.
  intro K. destruct k as [|[|[|[|[|[|[|[|[|k]]]]]]]]];
    [vm_compute;discriminate..|lia].
Qed.

Definition line r (old:bool) k i := (due r k i +
  if old then mc (k+i)*fm (r O) else -er (Nat.pred (k+i)))%Z.
Lemma limit {r old i h t m z} : Slice r old i h t m z ->
  forall k, (1<=k)%nat -> (2<=k+i<=9)%nat -> (old=true -> (k+i<=8)%nat) ->
  q (line r old k i)<=1000000*(debt k h-err (Nat.pred (k+length h))).
Proof.
  induction 1 as [z U G |h t m z H D L P Z U|
      old n h s t x v m b z W IH X G D L P Z E F C B0 R]; intros k A N K.
  - unfold line. cbn [due debt billQR length]. rewrite Nat.add_0_r.
    rewrite Z.add_0_l,inject_Z_opp. pose proof (round_err (Nat.pred k) ltac:(lia)). lra.
  - unfold line. cbn [due]. rewrite Nat.add_0_r,Z.add_0_l,U.
    destruct (fields t m (2*z)) as [M _]. rewrite M,inject_Z_mult.
    pose proof (old_charge k D H ltac:(lia)).
    pose proof (round_m k ltac:(specialize (K eq_refl);lia)).
    assert (0<=q m) by (change (q 0<=q m);rewrite <-Zle_Qle; apply (trace_ok D)).
    nra.
  - specialize (IH (S k) ltac:(lia) ltac:(lia) ltac:(intro V; specialize (K V); lia)).
    pose proof (last W) as (_ & _ & _ & T).
    destruct (fields s m (2*x)) as [_ [Y [V _]]].
    assert (I : line r old k (S n) =
      (Dual27.za k*(2*x)+Dual27.db k*dim s + line r old (S k) n)%Z).
    { unfold line. cbn [due]. rewrite Nat.add_succ_r,Nat.add_succ_l,T,Y,V. ring. }
    rewrite I,inject_Z_plus.
    change (debt k (Call x v s::h)) with (beta k*q x+B k*q (dim s)+debt (S k) h).
    cbn [length]. rewrite Nat.add_succ_r. rewrite Nat.add_succ_l in IH.
    pose proof (Charge27.subpay k x (dim s) ltac:(lia) ltac:(lia) ltac:(lia)). lra.
Qed.

Local Open Scope Z_scope.
Lemma current {r old i h t m z} : Slice r old i h t m z ->
  (i<=8)%nat -> (old=true -> (i<=7)%nat) -> pressure r old i.
Proof.
  intros W I K. destruct (last W) as (T & D & P & A).
  assert (U:fz (r i)=2*z) by (rewrite A; apply fields).
  unfold pressure. rewrite U.
  destruct (Nat.eq_dec i O) as [->|G].
  - assert (0<=z) by (inversion W;subst;[apply starts in P|];lia).
    destruct old; change (0<=500000*(2*z)+0); lia.
  - pose proof (limit W 1%nat ltac:(lia) ltac:(lia) ltac:(intro V;specialize (K V);lia)) as L.
    pose proof (charged D P) as C.
    assert (B:line r old 1 i<=1000000*z).
    { rewrite Zle_Qle,inject_Z_mult. change (q 1000000) with 1000000%Q.
      change (q (line r old 1 i)<=1000000*(debt 1 h-err (length h)))%Q in L. lra. }
    unfold line in B. cbn [Nat.pred Nat.add] in B. destruct old; lia.
Qed.

End SafetyCharge32.

Module Safety32.
(* Reduction of Laws32.safety to finitely many integer LP certificates.
   The endpoint may be any rational. Rounding it up by at most one is
   compensated by raising the conclusion from 24 to 25 in the LP. *)
Import Individual62.
Import ZArith Lia List QArith Lqa Qround.
Import Star27 Frame27 Machine32 Init32 Clock32 Trace32 Laws32
  SafetyQr32 SafetyTrace32 SafetyFrame32 SafetySlice32 SafetyDual32 SafetyCharge32
  ListNotations.
Local Open Scope Z_scope.

Lemma beginning {r old i h t m z} : Slice r old i h t m z ->
  if old then 3300<=fm (r O) else
  r O=F 3 5 1 3 5 1 3 0 (fz (r O)) /\ 188<=fz (r O) /\
    ((1<=i)%nat -> 3172<=fz (r 1%nat)).
Proof.
  induction 1 as [z U G |h t m z H D L P Z U|
      old n h s t x v m b z W IH X G D L P Z E F0 C B0 R].
  - apply starts in G. rewrite U. destruct (fields bare 0 (2*z)) as [_ [Y _]].
    rewrite Y. split; [reflexivity|lia].
  - rewrite U. destruct (fields t m (2*z)) as [Y _]. rewrite Y.
    exact (trace_mass D H).
  - destruct old; [assumption|]. destruct IH as (I & J & K).
    split; [assumption|]. split; [assumption|]. intros _.
    destruct n; [|apply K;lia]. assert (h=[]) by (inversion W; reflexivity).
    specialize (E H). rewrite F0. destruct (fields t b (2*z)) as [_ [Y _]]. lia.
Qed.

Lemma prefix {r old i h t m z} : Slice r old i h t m z ->
  (i<=8)%nat -> (old=true -> (i<=7)%nat) ->
  (forall j,(j<=i)%nat -> positive (r j) /\ static (r j) /\ pressure r old j) /\
  (forall j,(j<i)%nat -> together (r j) (r (S j)) /\ exists b, detail b (r j) (r (S j))).
Proof.
  intros W. induction W as [z U G |h t m z H D L P Z U|
      old n h s t x v m b z W IH X G D L P Z E F0 C B0 R]; intros N K.
  - split; intros j J; [assert (j=O) by lia;subst j|lia].
    pose proof (current (fresh r z U G) N K) as V. apply starts in G.
    destruct (basic (z:=2*z) blank_mass ltac:(lia) ltac:(lia) ltac:(lia)). rewrite U in *. tauto.
  - split; intros j J; [assert (j=O) by lia;subst j|lia].
    pose proof (current (SafetySlice32.prior r h t m z H D L P Z U) N K) as V.
    destruct (trace_ok D) as [Q [a I]].
    destruct (basic (z:=2*z) I ltac:(lia) Q ltac:(lia)). rewrite U in *. tauto.
  - specialize (IH ltac:(lia) ltac:(intro T; specialize (K T); lia)).
    destruct IH as [Q V]. split; intros j J.
    + destruct (Nat.eq_dec j (S n)) as [->|I]; [|apply Q;lia].
      pose proof (current
        (advance _ _ _ _ _ _ _ _ _ _ _ W X G D L P Z E F0 C B0 R) N K) as T.
      destruct (trace_ok D) as [H [a I]].
      destruct (basic (z:=2*z) I ltac:(lia) H ltac:(lia)). rewrite F0 in *. tauto.
    + destruct (Nat.eq_dec j n) as [->|I]; [auto|apply V;lia].
Qed.

Lemma window n old h t z m : cases -> (2<=n<=8)%nat -> (old=true -> n=7%nat) ->
  length_ok old n h -> Trace h t m -> Log h t -> budget h z -> 18<=z ->
  gap t<6 -> 25<=z+gap t.
Proof.
  intros A N O0 L T D P Z G.
  assert (L0:(2<=length h)%nat) by (destruct old;unfold length_ok in L;lia).
  destruct (build n old _ _ _ _ T D P Z ltac:(lia) L (fun _=>pad)) as (r & W & Tail).
  destruct (last W) as (_ & _ & _ & E).
  assert (R:direct (r (Nat.pred n)) (r n)).
  { inversion W; subst; [lia|lia|cbn [Nat.pred];auto]. }
  pose proof (beginning W) as U.
  assert (I:initial r old) by (destruct old; unfold initial; [exact U|destruct U as (F & H & K);repeat split; auto; apply K; lia]).
  destruct (prefix W ltac:(lia) ltac:(intros M;rewrite (O0 M);lia)) as (J & K).
  destruct (Long27.modes r n ltac:(intros j J0;apply (proj2 (K j J0)))) as (b & Q).
  assert (V:forall i,positive (r i)).
  { intro i. destruct (le_dec i n) as [H|H]; [apply (proj1 (J _ H))|].
    rewrite Tail by lia. exact (proj1 padded). }
  pose proof (combine r b n old ltac:(lia) I
    (fun i H => proj1 (proj2 (J i H))) (fun i H=>proj1 (K i H))
    (fun i H=>proj2 (proj2 (J i H))) R Q (A n old N O0) V) as Y.
  rewrite E in Y. destruct (fields t m (2*z)) as [_ [M [_ B]]]. lia.
Qed.

Lemma one_visit {h t} : Log h t -> length h=1%nat -> 6<=gap t.
Proof.
  destruct 1 as [|h s u x v D X E V R]; [discriminate|].
  destruct D; [|discriminate]. unfold bare in R.
  rewrite const_unfold,const_unfold in R.
  destruct (view R ltac:(lia)); cbn [gap]; lia.
Qed.

Theorem from_cases : cases -> safety.
Proof.
  intros A h t a P U H Z _ R.
  set (z:=Qfloor (P O)+1).
  assert (Z0:(P O<=inject_Z z<=P O+1)%Q).
  { unfold z. pose proof (Qfloor_le (P O)). pose proof (Qlt_floor (P O)) as Y.
    rewrite inject_Z_plus in Y|-*. change (inject_Z 1) with 1%Q in *. lra. }
  assert (V:18<=z) by (rewrite Zle_Qle; change (18<=inject_Z z)%Q; lra).
  pose proof (unbook U) as D.
  destruct (Z_le_gt_dec 6 (gap t)) as [G|G].
  { rewrite Zle_Qle in G. change (6<=inject_Z (gap t))%Q in G. lra. }
  assert (N:(2<=length h)%nat).
  { destruct (Nat.eq_dec (length h) 1) as [K|K].
    - pose proof (one_visit D K). lia.
    - destruct h; [congruence|cbn [length] in *;lia]. }
  assert (B:budget h z) by (exists P; split; [apply Z0|assumption]).
  destruct (traces U B) as [m M].
  assert (F:25<=z+gap t).
  { destruct (le_dec (length h) 8) as [L|L].
    - eapply (window (length h) false h t z m A); [lia|discriminate|reflexivity|exact M|exact D|exact B|exact V|lia].
    - eapply (window 7 true h t z m A); [lia|auto|unfold length_ok;lia|exact M|exact D|exact B|exact V|lia]. }
  rewrite Zle_Qle,inject_Z_plus in F. change (inject_Z 25) with 25%Q in F. lra.
Qed.
End Safety32.

Module SafetyDone32.
Import List ListNotations ZArith NArith Lia LP27 Cover27 SafetyDual32.

Definition hints2 := (leaf 5911051824726081 268701698).

Definition hints3 := (fork
    (leaf 786292468615909408833 275150802946)
    (leaf 2554910083280699593281 277298331650)
    (leaf 1597949206897124409929 275150606336)
    (leaf 2778576855312038859593 272629760)).

Definition hints4 := (fork
    (leaf 5846289710608487211536645 281754451836932)
    (leaf 20353547134608545872810049 281513933668370)
    (leaf 13704307535851778132349221 281754489585664)
    (leaf 22771398755823370950349385 279445766144)).

Definition hints5 := (fork
    (leaf 47931490907097044596029620261 4707552595968)
    (fork
      (leaf 9684018071067857113845023866917 286182529306624)
      (leaf 3652832228145829181379351875649 39616778600466)
      (leaf 13487009161841794820960952980041 4707552591872)
      (leaf 8416406760928877214974140158537 4707619700736))
    (leaf 107236555909500607407153446949 288516597335724032)
    (fork
      (leaf 19201339778720127742028703793705 275146346496)
      (fork
        (leaf 1224108148370183102917280509661441 288511851397120006)
        (leaf 453376583431419555875592574799945 288511851397120016)
        (leaf 4307029495201821750587385715298889 281475245182976)
        (leaf 3657992349048263306884998156980297 288265560792563728))
      (fork
        (leaf 2460696357737126580305922554532101 288512126006591492)
        (leaf 919233189173973401543698444390697 288511851397120000)
        (leaf 8603097341294127874398881057280585 281750123089920)
        (leaf 7328474662613564376668409969447497 288547035500576768))
      (fork
        (leaf 2450555152935300745093948928889093 288512126073700356)
        (leaf 909091984372147566331724818747689 288511851464228864)
        (leaf 8613238546095990603100088661643849 316934562287616)
        (leaf 7318333457811738541456436343804489 288547035567685632)))).

Definition hints6 := (fork
    (leaf 392654773443182092807774866079787 4824932173217792)
    (fork
      (leaf 79331792950834232166181012498387283 295152725713211101184)
      (fork
        (leaf 5014569233712731231011125714626216521 295188472760639688704)
        (leaf 1857652743723555887524416965224890921 295188472760639700992)
        (leaf 17642194787925519620799814577603187273 40567856198320128)
        (leaf 14983779202099600280041478488995598921 40567856231874560))
      (leaf 110485735034248533936758803612668739 4539058881560576)
      (leaf 68947360165969912908514832978907971 4539127601037312))
    (leaf 878481865971206277967871872172075 295440995672049844224)
    (fork
      (leaf 157297058554621196785941823394775083 288512126278959104)
      (fork
        (leaf 10027853386629404186590180529800314923 295183934251518136320)
        (leaf 3714020406651053646217937903619080777 324259448317022208)
        (leaf 35283185624074425702095567434138751561 324259173472665600)
        (leaf 29966273323403142283642079744350454345 295183934251585245184))
      (fork
        (leaf 20158024560106732820858993340290535763 295184215726494846976)
        (leaf 7530358600149956473894851568321659465 288512126274768896)
        (leaf 28133393010185127591309340799924278093 275184091136)
        (leaf 60034864433654209011477005658283807305 295184215726561951744))
      (fork
        (leaf 20074947810370175578802505673900921171 295183934320237613056)
        (leaf 7447281850413399231838363627054137929 288512194994245632)
        (leaf 28050316260448570349252852858656756557 343903567872)
        (leaf 59951787683917651769420517991894192713 324259517103603712)))).

Definition hints7 := (fork
    (leaf 3214031755479279100568430108886532099 300088635449870911488)
    (fork
      (leaf 649886047853226430889160086410064134147 302236391130603045521408)
      (leaf 245802684245934416593012036818855629643 4647715090324262912)
      (leaf 904434517261612455477138888422701760555 41541484442158104576)
      (leaf 564152150340673992013764280990933549099 41541554810902282240))
    (leaf 7196523445956134911438109310776868867 302531579567904435210240)
    (fork
      (leaf 1288577503679449406869043775554789146627 295436417034797189120)
      (fork
        (leaf 82148176241341821223775714697185641725995 302268348673554571591680)
        (leaf 8647184986419112813455344594313728327723 332041675076630740992)
        (leaf 289039854033733493275281680766681506746699 332041393636298981376)
        (leaf 245483712363392283383964071366807223631915 332041675145350217728))
      (leaf 1799004958424705805086466903067335168299 281479292649472)
      (leaf 1118440224582828878159717688203798745387 351848036827136))).

Definition hints8 := (fork
    (leaf 26329348140602273958123669426116967333889 307290762700646605131009)
    (fork
      (leaf 5323845236365682800403733557075121476272129 309490064517737518882620673)
      (leaf 2008171071472258245870472450978502463164745 42538192115449475366912)
      (leaf 7409116890043819004165951619077885447475539 42833627973928066486272)
      (leaf 4621523740227491111473986834996840259227987 42833700031522104414208))
    (leaf 58953920069107635061417580023029065416705 309792337477533862749015041)
    (fork
      (leaf 10556026910142032955685958975848705748434947 302526891043628293295360)
      (leaf 3935514446976504283929403268458752879165441 38074367998512955918593)
      (leaf 14737437944052832221693091981932414963351555 295436139953840718080)
      (leaf 9162251644420176436309162413770324586856451 295508197547878646016))).

Definition hintsT := (fork
    (leaf 49081846678291777789406084661249 4652500169493054849)
    (fork
      (leaf 7320325844329258758503384230330369 4648018577278109057)
      (leaf 3750653785785083707026203103149011 4647714815446630656)
      (leaf 13800577995619038157504486841203265 41541484442422608128)
      (leaf 8608281137084210528973990511983169 41541554811166785792))
    (leaf 89646665885297664889113106513921 2365880777600589366657)
    (fork
      (leaf 14469875229616474924816598697723905 281771598153089)
      (fork
        (leaf 918578545914955064883630363321502273 36893488439749773697)
        (leaf 460358348149256522126185638104865345 36893488422586679681)
        (leaf 4410398205601232973842365302789331921 36893488182068510978)
        (leaf 3743188039433781373411009713452304961 36893488491020943617))
      (leaf 27450644610634403879558601209633345 281479557153024)
      (leaf 17066050893564748622497608551193153 351848301330688))).
Definition hints n old :=
  if old : bool then hintsT else
    nth (n-2) [hints2;hints3;hints4;hints5;hints6;hints7;hints8] hintsT.
Definition valid n old :=
  verify (hints n old) (fun l c=>check (rows n old l) c (target n)).
Lemma cases : SafetyDual32.cases.
Proof.
  assert (H : (valid 7 true && forallb (fun n=>valid n false) (seq 2 7))%bool=true)
    by Helper.native_check_eq.
  rewrite Bool.andb_true_iff,forallb_forall in H. destruct H as [A B].
  intros n old N E b. eapply cover with (t:=hints n old)
    (f:=fun l c=>check (rows n old l) c (target n)).
  change (valid n old=true). destruct old.
  - now rewrite (E eq_refl).
  - apply B,in_seq. lia.
Qed.
Theorem safe : Laws32.safety.
Proof. exact (Safety32.from_cases cases). Qed.
End SafetyDone32.

Module Link32.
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

Import Mix32 PriceStep32.
Local Notation p := MeshMasks32.qx.
Local Notation Reg := MeshMasks32.base.
Local Definition N := 5000%nat.
Lemma positive : (0<N)%nat.
Proof. exact (Nat.lt_0_succ _). Qed.

Lemma mask u : (N<=u)%nat -> exists f, Reg u f /\ forall j, (j<f)%nat -> 0<=power u j.
Proof.
  intro A0. destruct (Mesh32.upper _ A0) as (f & K & D & G).
  exists f. split; [split; [exact K|]|exact D].
  intros k j L0 X.
  assert (E:pr u (MeshDefs32.mask J k) ≡ (Cone27.test*power u*MeshDefs32.mask J k)%fps)
    by (unfold pr; ring).
  rewrite (E j). apply G; assumption.
Qed.

Lemma finish_fee {d U} :
  band N d U p -> charges (mix N d p Reg).
Proof.
  intros B. constructor.
  - intros x r X M R u j. specialize (R u j).
    unfold due in *. cbn [mix hard soft] in *. destruct (u<?N)%nat eqn:C0.
    + exact (loose _ _ _ _ B x u j _ (proj1 (Nat.ltb_lt _ _) C0) X R).
    + intros v [_ E]. exact (R v E).
  - intros h r a0 k gain z E wait u j K H0 D G Z A F X.
    destruct (u<?N)%nat eqn:C0.
    + destruct (fee _ _ _ _ B _ _ _ _ _ _ _ _ u j (proj1 (Nat.ltb_lt _ _) C0)
        K H0 D G Z A F X) as [V0|V0]; [now left|right].
      unfold paid_late in *. destruct wait; unfold due in *;
        cbn [demand mix hard soft] in *; rewrite C0; exact V0.

    + destruct (RootLateHigh32.high h r a0 k gain z E wait u j _ K H0 D G Z A F
        (proj1 (Nat.ltb_ge _ _) C0) (MeshMasks32.range _)
        (MeshMasks32.low_cost _ (is_legal _ _ _ _ B _ X))) as [V0|V0]; [now left|right].
      unfold paid_late. cbn zeta. intros v V.
      unfold due in V. cbn [mix hard] in V. rewrite C0 in V.
      pose proof (settle (Reg:=Reg) (v:=v) V0 V) as L0.
      unfold due. destruct wait; cbn [demand origin mix hard soft] in *; rewrite C0.
      * intros w [_ Q0]. exact (L0 w Q0).
      * exact L0.
Qed.

Lemma projection {d U x r} :
  band N d U p -> fits d x -> low x r ->
  (forall j, due (hard d) (recorded x) O j (pr O r j)) ->
  pos (test*(r-tagfee p x))%fps.
Proof.
  intros B X M R j.
  assert (T:(test*(r-tagfee p x) ≡ pr O r - cst (p x)*test)%fps)
   by (unfold pr,tagfee; cbn [power]; ring).
  rewrite (T j). unfold sub,add,opp. rewrite (const_mul _ _ j). unfold scale.
  destruct j as [|[|j]].
  - destruct M as [[Y _] [D V0]]. pose proof (qle _ _ Y) as K.
    pose proof (proj2 (MeshMasks32.range x)). unfold pr. cbn [mul power].
    coefficient (one O). coefficient (test O). unfold inject_Z in K,D. lra.
  - pose proof (proj1 (low_floor M)). unfold pr. cbn [mul power]. unfold tail.
    coefficient (test O). coefficient (test 1%nat).
    coefficient (one O). coefficient (one 1%nat). lra.
  - pose proof (cal _ _ _ _ B _ (S (S j)) _ X ltac:(lia) (R _)). lra.
Qed.

Lemma hard_cover {d U x r} :
  band N d U p -> fits d x -> low x r ->
  payable (mix N d p Reg) (recorded x) r -> terms (mix N d p Reg) (recorded x) r.
Proof.
  intros B X M R.
  assert (V:forall u j, (u<N)%nat -> due (hard d) (recorded x) u j (pr u r j)).
  { apply (revive _ _ _ _ B _ _ X M). intros u j K.
    specialize (R u j). unfold due in R. cbn [mix soft] in R.
    rewrite (proj2 (Nat.ltb_lt _ _) K) in R. exact R. }
  pose proof (projection B X M
    (fun j=>V O j (positive))) as D.
  intros u j. unfold due. cbn [mix hard]. destruct (u<?N)%nat eqn:Q0.
  - exact (V _ _ (proj1 (Nat.ltb_lt _ _) Q0)).
  - intros w W. cbn [required] in W. subst w.
    destruct (mask _ (proj1 (Nat.ltb_ge _ _) Q0)) as (f & A & K).
    destruct (lt_dec j f) as [H0|H0].
    + assert (E:(test*(r-tagfee p x)*power u ≡ pr u r-pr u (tagfee p x))%fps)
        by (unfold pr; ring).
      pose proof (pos_limited _ (power u) j D (fun i L0=>K i ltac:(lia))) as Z.
      rewrite (E j) in Z. unfold sub,add,opp in Z. lra.
    + specialize (R u j). unfold due in R. cbn [mix soft] in R.
      rewrite Q0 in R. apply R. split; [exists f; split;auto;lia|reflexivity].
Qed.

Theorem finish_tariff {d U} :
  band N d U p -> Pass U -> tariff (mix N d p Reg) U.
Proof.
  intros B P. pose proof (positive) as NZ.
  constructor.
  - intros x r. exact (hard_cover B).
  - intros x j v X J0 G. unfold due in G. cbn [mix hard] in G.
    rewrite (proj2 (Nat.ltb_lt _ _) NZ) in G.
    pose proof (cal _ _ _ _ B _ _ _ X J0 G) as Z.
    assert (T:test j<=0).
    { destruct j as [|j]; [lia|]. unfold test,sub,add,opp.
      rewrite (delay_mul _ (S j)). cbn [one constant delay]. pose proof (weights_pos j). lra. }
    pose proof (proj2 (MeshMasks32.range x)). nra.
  - exact (fresh _ _ _ _ B).
  - intros x u j X Y. unfold due. cbn [mix soft]. destruct (u<?N)%nat eqn:E.
    + exact (cap _ _ _ _ B _ _ _ (proj1 (Nat.ltb_lt _ _) E) X Y).
    + intros w [_ W]. cbn [required] in W. subst w. exact (fresh_cost _ _ _ _ P Y).
  - intros x u j v X V. unfold due in *. cbn [mix hard] in *.
    destruct (u<?N)%nat eqn:E.
    + destruct (S u<?N)%nat eqn:F.
      * exact (step _ _ _ _ B _ _ _ _ (proj1 (Nat.ltb_lt _ _) F) X V).
      * assert (K:S u=N) by (apply Nat.ltb_lt in E; apply Nat.ltb_ge in F; lia).
        eapply due_le; [apply (edge _ _ _ _ B _ u j K X)|].
        rewrite (pr_a _ _ _). apply V. reflexivity.
    + rewrite (proj2 (Nat.ltb_ge (S u) N) ltac:(apply Nat.ltb_ge in E;lia)) in V.
      intros w W. cbn [required] in W. subst w. rewrite (pr_a _ _ _). apply V. reflexivity.
  - exact (reach _ _ _ _ B).
  - intros i x z y E u j v C0 F Y X V. unfold due in *. cbn [mix hard soft] in *.
    destruct (u<?N)%nat eqn:D.
    + exact (fire _ _ _ _ B _ _ _ _ _ _ _ _ (proj1 (Nat.ltb_lt _ _) D) C0 F Y X V).
    + intros w [[f [K D0]] W]. cbn [required] in W. subst w.
      refine (moved (Reg:=Reg) K (le_S _ _ D0) (ex_intro _ f (conj K D0)) _ F Y V).
      intro I. destruct (C0 I). split; [assumption|eapply is_legal; eassumption].

  - intros i x n u j v C0 F V. unfold due in *. cbn [mix hard] in *.
    destruct (u<?N)%nat eqn:D.
    + exact (omit _ _ _ _ B _ _ _ _ _ _ (proj1 (Nat.ltb_lt _ _) D) C0 F V).
    + intros w [[f [K D0]] E].
      refine (dropped (Reg:=Reg) K (le_S _ _ D0) _ F V w (conj (ex_intro _ f (conj K D0)) E)).
      intro I; specialize (C0 I); tauto.
Qed.

Theorem check d :
  band 5000 d HRoot27.U MeshMasks32.qx -> safety -> ~halts Machine32.machine32 c0.
Proof.
  intros B S0. eapply Join32.enough.
  - exact (finish_tariff B (proj1 RootSigns32.cover)).
  - exact (finish_fee B).
  - exact S0.
Qed.
End Link32.
Section Local32Link.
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

Import Mix32.
Theorem band32_suffices d :
  band 5000 d HRoot27.U MeshMasks32.qx -> ~halts Machine32.machine32 c0.
Proof. intro B. exact (Link32.check _ B SafetyDone32.safe). Qed.
End Local32Link.
