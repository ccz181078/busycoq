(** * The third machine up to block 272,334,775: what is known of the queue behind it *)
From BusyCoq Require Import FibBig FibStack3 FibStack3Hard FibStack3Laws GoldenLog FibStack3Read FibStack3Log
  FibStack3Run FibStack3Exact FibStack3Events.
From Coq Require Import ZArith Lia List Bool.
Import ListNotations.
Ltac Zify.zify_post_hook ::= idtac.
Open Scope Z_scope.
Open Scope list_scope.
Notation NL := (map Z.to_nat).
Notation natB x := (Z.to_nat (val x)).

(** ** The start: four rounds on, in the form of the exact run *)
Definition x4 := {| xm := 3; x0 := ($6)%B; x1 := ($11)%B; xj := ($1)%B; xS := ($13283)%B; xn := 10;
  xF := map bz [4;6;12;28;53;309;417;832;4978]; xA := []; xB := [pO ($6644)%B] |}.
Lemma x4_ok : xok FibStack3.start x4.
Proof.
  assert (I : XI (0,$0,$1,$2,map bz [1;3;6],$10)%B) by (unfold XI; cbn [map]; vals; repeat split; try lia; pzs).
  destruct (itn xstep 4 (0,$0,$1,$2,map bz [1;3;6],$10)%B) as [t|] eqn:E; [|vm_compute in E; discriminate].
  assert (Et : let '(m,a,b,j,r,s) := t in (m,val a,val b,val j,map val r,val s) = (3,6,11,1,xr x4,13283)).
  { vm_compute in E. apply some_inj in E. subst t. vm_compute. reflexivity. }
  destruct t as [ [ [ [ [m a] b] j] r] s]. injection Et as -> Ea Eb Ej Er Es.
  destruct (xiter 4 _ _ I E) as [_ X]. cbn [XD] in X. rewrite Ej, Er in X. cbn [map] in X.
    rewrite !bz_ok in X.
  constructor; cbn [x4 xm x0 x1 xj xS]; vals; try reflexivity; try lia;
    [intro D; exact (proj1 (DT_dead 0 2 [1;3;6]) (X D))|].
  unfold xr, x4. cbn [xF xA xB map pcs flat_map rev List.app pcl]. vals. pzs.
Qed.

(** ** The state after a reading *)
#[local] Instance any_reader : Reader. Proof. exists false (fun _ _ _ => True); trivial. Qed.
Lemma Bl_nat f n lo hi e a : 0 <= lo -> 0 <= hi -> 0 <= e -> fz f = Z.of_nat n ->
  (n * 2^Z.to_nat e * Z.to_nat lo <= a)%nat -> (a <= n * 2^Z.to_nat e * Z.to_nat hi)%nat -> Bl lo hi f e (Z.of_nat a).
Proof.
  intros H0 H1 H2 E A B. unfold Bl. rewrite E, <-(two_nat e H2). apply Nat2Z.inj_le in A, B.
  rewrite !Nat2Z.inj_mul in A, B. rewrite !Z2Nat.id in A, B by assumption. now split.
Qed.
Lemma mid_core s0 m0 j0 m x e lo hi e2 l R us : (DT m0 j0 (l++R) -> Dead s0) -> 0 <= m0 -> 1 <= j0 -> pz (l++R) ->
  EvOk 0 [] m0 j0 l m x e us -> let S := sm (l++R) in let a0 := j0 + V (m0+1) + sm l + Z.of_nat (length l) in
  Z.odd (S + j0 + V m0 + V (m0+1)) = true -> 1000*1000*10 * (a0 + 1) <= S -> 0 <= lo -> 0 <= hi -> 0 <= e2 ->
  2^e2 * lo + 1000 * (x + V (m+1) + 1) <= S -> S + 1000 * (x + V (m+1) + 1) <= 2^e2 * hi ->
  exists w N, let T := sum (NL R ++ w) in (Dead (Z.to_nat m, Z.to_nat x, NL R ++ w, N) -> Dead s0) /\
    Tied (Z.to_nat m) (Z.to_nat x) T N /\
    Z.of_nat (length w) = x + V (m+1) - a0 /\ Bl lo hi F1 (e2 + e) (Z.of_nat T) /\
    (forall b, Half b (Z.to_nat S) -> Ch (Ev (Z.to_nat lo) (Z.to_nat hi) (Z.to_nat e2) (NL us)) 0 b w T) /\ Gw (1024 *
      Z.to_nat S) w.
Proof.
  intros R0 Hm Hj Hp (d & ds & (n & [A1 _ _] & g) & Ed & U & _ & Hm' & X') S a0 Par Big Hlo Hhi He2 Z1 Z2.
  apply Forall_app in Hp as [Pl PR]. pose proof (list_sum_len l Pl) as Sl. pose proof (list_sum_len R PR) as SR.
  destruct (sm_nat l Pl) as [_ Ql]. destruct (sm_nat R PR) as [_ QR].
  assert (ES : S = sm l + sm R) by apply sm_app.
  destruct (g (NL R) (Z.to_nat (S + j0 - 1))) as (w & N & Lw & r1 & t). cbn [map List.app] in *.
  set (Sn := sum (NL l ++ NL R)) in *. assert (En : Z.of_nat Sn = S) by (unfold Sn; rewrite list_sum_app; lia).
  rewrite map_length in *. rewrite !vVS in * by lia. pose proof (V_ge (m+1)). pose proof (V_ge (m0+1)).
    pose proof (V_ge m0).
  assert (E1 : Wt (Z.to_nat m0) (Z.to_nat j0) (NL l) = Z.to_nat (a0+1)) by (unfold Wt; rewrite map_length, vVS by lia;
    lia).
  assert (E2 : Wt (Z.to_nat m) (Z.to_nat x) [] = Z.to_nat (x + V (m+1) + 1)).
  { unfold Wt. rewrite vVS by lia. change (sum []) with O. cbn [length]. lia. }
  rewrite E1, E2 in t. destruct t as [t1 [P1 _ P3 P4] ].
  { split; [lia|]. rewrite vV, vVS by lia. apply Nat2Z.inj. rewrite Nat2Z.inj_mod.
    replace (Z.of_nat _) with (S + j0 + V m0 + V (m0+1)) by lia. rewrite Zmod_odd, Par. reflexivity. }
  assert (Pw : forall k, 0 <= k -> Z.of_nat (2^Z.to_nat k) = 2^k) by (intros; now apply two_nat).
  assert (Z0 : FibStack3Laws.Sz (1000 * Z.to_nat (x + V (m+1) + 1)) (Z.to_nat lo) (Z.to_nat hi) (Z.to_nat e2) Sn).
  { split; apply Nat2Z.inj_le; rewrite Nat2Z.inj_add, !Nat2Z.inj_mul, Pw by exact He2; clear - En Z1 Z2 Hlo Hhi Hm' X'
      H; lia. }
  specialize (P1 _ _ _ _ (le_n _) Z0). assert (B1 : (1000*1000*10 * Z.to_nat (a0+1) <= Sn)%nat) by lia.
  specialize (fun b => P3 B1 _ _ _ _ (le_n _) Z0 b). destruct (P4 ltac:(lia) B1) as [_ P5].
  replace (Z.to_nat S) with Sn by lia. exists w, N. cbv zeta. split.
  { intro D. apply R0, DT_dead. unfold sT. rewrite map_app. exact (dead_back _ _ r1 D). }
  split; [exact t1|]. split; [change (sum []) with O in A1; cbn [length] in A1; lia|]. split.
  { destruct P1 as [Q1 Q2]. replace (Z.to_nat e2 + d)%nat with (Z.to_nat (e2+e)) in * by (clear - Ed He2; lia).
    apply (Bl_nat F1 1); try assumption; [clear - Ed He2; lia|reflexivity| |]; rewrite Nat.mul_1_l; clear - Q1 Q2; lia.
      }
  split; [|exact P5]. intros b Hb. refine (Ch_mono _ _ _ _ _ _ _ (P3 b Hb)). intros c (u & Hu & K1 & K2). exists u.
  split; [|split; assumption]. specialize (U u Hu). apply in_map_iff. exists (0 + Z.of_nat u).
    split; [clear; lia|exact U].
Qed.
Lemma Ev_Bl lo hi e0 us c : 0 <= lo -> 0 <= hi -> 0 <= e0 -> pz us -> Ev (Z.to_nat lo) (Z.to_nat hi) (Z.to_nat e0) (NL
  us) c ->
  exists u, In u us /\ Bl lo hi F7 (e0+u) (Z.of_nat c).
Proof.
  intros H0 H1 H2 Hu (n & Hn & K1 & K2). apply in_map_iff in Hn as (u & <- & Hn). exists u. split; [exact Hn|].
  rewrite Forall_forall in Hu. specialize (Hu u Hn). rewrite <-Z2Nat.inj_add in * by assumption.
  apply (Bl_nat F7 7); try assumption; [lia|reflexivity].
Qed.
(* the blocks of a climb behind a block that is half of the sum *)
Lemma climb_ch Pr u w k W : 2 <= u <= w -> w <= 2*u+2 -> forall s j b, Half b (Z.to_nat s) -> 1 <= j ->
  j + 2 * Z.of_nat k + u <= W -> 40000 * W <= s ->
  Ch Pr 0 b (NL (climbL u w k s j)) (Z.to_nat (s + sm (climbL u w k s j))).
Proof.
  intros Hu Hw. induction k as [|k IH]; intros s j b Hb Hj H1 H2; cbn [climbL map fold_right].
  { rewrite Z.add_0_r. split; [reflexivity|exact Hb]. }
  set (c1 := 3*s+j+u-2) in *. set (c2 := 4*s+2*j+w-1) in *.
  assert (g : Ch Pr 0 b [Z.to_nat c1; Z.to_nat c2] (Z.to_nat (s+c1+c2))).
  { apply (ch64 _ (4 * Z.to_nat W) (Z.to_nat s)); [lia|unfold Ab, c1;
    lia|unfold Ab, c2; lia|
      unfold Ab, c1, c2; lia|exact Hb]. }
  replace (s + (c1 + (c2 + sm (climbL u w k (s+c1+c2) (j+2))))) with (s+c1+c2 + sm (climbL u w k (s+c1+c2) (j+2))) by
    ring.
  assert (I1 : 1 <= j+2) by lia. assert (I2 : j+2 + 2 * Z.of_nat k + u <= W) by lia.
  assert (I3 : 40000 * W <= s+c1+c2) by (unfold c1, c2; lia).
  exact (Ch_trans _ _ _ _ (fun b' Hb' => IH _ _ b' Hb' I1 I2 I3) [_;_] 0 b g).
Qed.

(** ** The computation *)
(* level y_m, counter y_x, the next blocks y_6, y_7, y_f, y_9, then a climb and y_n unknown blocks;
  the sum before the reading was y_T, 2^y_e2 times a number between y_lo and y_hi, it has doubled y_e times, and blocks
  of 7 sums came after y_us doublings *)
Record Mid1 := { y_m : Z; y_x : BZ; y_6 : BZ; y_7 : BZ; y_f : BZ; y_9 : BZ; y_u : BZ; y_w : BZ; y_k : Z; y_S : BZ;
  y_j : BZ; y_T : BZ; y_n : BZ; y_e2 : Z; y_e : BZ; y_us : list BZ; y_lo : Z; y_hi : Z }.
Definition y_c y := NL (climbL (val (y_u y)) (val (y_w y)) (Z.to_nat (y_k y)) (val (y_S y)) (val (y_j y))).
Definition y_r y w := natB (y_6 y) :: natB (y_7 y) :: natB (y_f y) :: natB (y_9 y) :: y_c y ++ w.
Record Mid1_ok y s w N : Prop := {
  o_dead : Dead (Z.to_nat (y_m y), natB (y_x y), y_r y w, N) -> Dead s;
  o_tied : Tied (Z.to_nat (y_m y)) (natB (y_x y)) (sum (y_r y w)) N;
  o_len : Z.of_nat (length w) = val (y_n y);
  o_size : Bl (y_lo y) (y_hi y) F1 (y_e2 y + val (y_e y)) (Z.of_nat (sum (y_r y w)));
  o_chain : Ch (Ev (Z.to_nat (y_lo y)) (Z.to_nat (y_hi y)) (Z.to_nat (y_e2 y)) (NL (map val (y_us y)))) 1 (natB (y_f y))
    (natB (y_9 y) :: y_c y ++ w) (sum (y_r y w));
  o_grow : Gw (1024 * natB (y_T y)) (natB (y_f y) :: natB (y_9 y) :: y_c y ++ w) }.
Section Stage.
Variable mu : BZ -> BZ -> BZ.
Hypothesis mu_ok : forall x y, val (mu x y) = val x * val y.
(* the next piece, a climb; a climb of one round *)
Definition pop l := match l with pC u w k s j :: l => Some (u,w,k,s,j,l) | _ => None end.
Definition pop1 l := match pop l with Some (u,w,k,s,j,l) => if k =? 1 then Some (u,w,s,j,l) else None | None => None
  end.
Lemma pop_ok l u w k s j l' : pop l = Some (u,w,k,s,j,l') -> l = pC u w k s j :: l'.
Proof. destruct l as [|[] l]; try discriminate. now intros [= -> -> -> -> -> ->]. Qed.
Lemma pop1_ok l u w s j l' : pop1 l = Some (u,w,s,j,l') -> l = pC u w 1 s j :: l'.
Proof.
  unfold pop1. destruct (pop l) as [ [ [ [ [ [u0 w0] k] s0] j0] l0]|] eqn:E; [|discriminate]. apply pop_ok in E as ->.
  destruct (Z.eqb_spec k 1) as [->|]; [|discriminate]. now intros [= -> -> -> -> ->].
Qed.
(* i1: the place of block 605 among the pieces, i3: the number of pieces up to block 272,334,757;
  P, E, pr: the precision *)
Definition stage1 i1 i3 P E pr n n' (x:xq) : option Mid1 := let ps := xA x ++ rev (xB x) in
  match pop1 (skipn i1 ps) with None => None | Some (u0,w0,s0,j0,ps') =>
  match pop1 (skipn i3 ps') with None => None | Some (u,w,s,j,l) =>
  match pop l with None => None | Some (u',w',k',s',j',l) =>
  match pop1 l with None => None | Some (u1,w1,s1,j1,l) => match pop1 l with None => None | Some (u2,w2,s2,j2,l) =>
  match pop l with None | Some (_,_::_) => None | Some (u3,w3,k3,s3,j3,[]) =>
    let R := [pC u1 w1 1 s1 j1; pC u2 w2 1 s2 j2; pC u3 w3 k3 s3 j3] in
    let e0 := bits s0 - 480 in let lo := val (bsr e0 s0) - 1 in let hi := lo + 3 in
    match mkCon false P pr lo hi with None => None | Some C => let c := ofC C in
    let r := map (fun g => (g, bz (Z.shiftl 1 (2*P) / (18 * t2 C - g * cD C)))) [18;24] in
    if (wz (FibStack3Run.w c) =? cP C) && (cP C =? P) && (0 <=? E) && (E <=? P) && negb (bu c) &&
      (h2 C <=? 2 * t2 C) then
    match readC mu c (bz (Z.shiftl 1 (P-E))) (2*E+40) lo hi (jfB c r) n n' (xm x) (x0 x) (x1 x) (xj x)
      (xF x ++ map bz (pcs (firstn i1 ps)) ++ [cb1 u0 s0 j0]) (cb2 w0 s0 j0) (firstn i3 ps') (cb1 u s j) (cb2 w s j)
      u' w' (Z.to_nat k') s' j' with None => None | Some (m,(_,v1),x',e,us) =>
    let Su := xS x in
    let a0 := (xj x + x1 x + (Su - psum R) + $(Z.of_nat (length (xF x)) + plen ps - plen R))%B in
    let e2 := bits Su - 440 in let lo := val (bsr e2 Su) - 1 in let hi := lo + 3 in
    let W := ($1000 * (x' + v1 + $1))%B in
    let f := cb1 u2 s2 j2 in let b9 := cb2 w2 s2 j2 in let W3 := (j3 + $(2*k3) + u3)%B in
    if pok ps && ($1 <=? j1)%B && ($1 <=? j2)%B && ($1 <=? j3)%B && bodd (Su + xj x + x0 x + x1 x)%B &&
      ($10000000 * (a0+$1) <=? Su)%B &&
      (0 <=? e2) && (0 <=? lo) && (bshlb e2 (bz lo) + W <=? Su)%B && (Su + W <=? bshlb e2 (bz hi))%B &&
      (ctot u3 w3 k3 s3 j3 =? Su)%B &&
      ($999 * s3 <=? $2000 * b9)%B && ($2000 * b9 <=? $1001 * s3)%B && ($40000 * W3 <=? s3)%B &&
      ($99 * ($4 * f) <=? $100 * ($3 * b9))%B && ($100 * ($3 * b9) <=? $101 * ($4 * f))%B &&
      ($2 <=? u3)%B && (u3 <=? w3)%B && (w3 <=? $2 * u3 + $2)%B then
      Some {| y_m := m; y_x := x'; y_6 := cb1 u1 s1 j1; y_7 := cb2 w1 s1 j1; y_f := f; y_9 := b9; y_u := u3; y_w := w3;
        y_k := k3; y_S := s3; y_j := j3; y_T := Su; y_n := (x' + v1 - a0)%B; y_e2 := e2; y_e := e; y_us := us;
        y_lo := lo; y_hi := hi |} else None end else None end end end end end end end.
End Stage.
Lemma in_sum c l : In c l -> (c <= sum l)%nat.
Proof. induction l as [|a l IH]; [intros []|]. change (sum (a::l)) with (a + sum l)%nat.
  intros [->|H]; [lia|apply IH in H; lia]. Qed.
Lemma pcl1 u w s j : pcl (pC u w 1 s j) = [val (cb1 u s j); val (cb2 w s j)].
Proof. rewrite cb1_ok, cb2_ok. reflexivity. Qed.
Lemma pcs_cons p l : pcs (p::l) = pcl p ++ pcs l. Proof. reflexivity. Qed.
Section Stage.
Variable mu : BZ -> BZ -> BZ.
Hypothesis mu_ok : forall x y, val (mu x y) = val x * val y.
Theorem stage1_ok i1 i3 P E pr n n' s x y : xok s x -> stage1 mu i1 i3 P E pr n n' x = Some y -> exists w N,
  Mid1_ok y s w N.
Proof.
  intros [R0 V0 V1 Hm HS Hj Hp] K. unfold stage1 in K. set (ps := xA x ++ rev (xB x)) in *. cbv zeta in K.
  destruct (pop1 _) as [ [ [ [ [u0 w0] s0] j0] ps']|] eqn:E1; [|discriminate K]. apply pop1_ok in E1.
  destruct (pop1 _) as [ [ [ [ [u w] s1] j] l1]|] eqn:E2 in K; [|discriminate K]. apply pop1_ok in E2.
  destruct (pop l1) as [ [ [ [ [ [u' w'] k'] s'] j'] l2]|] eqn:E3; [|discriminate K]. apply pop_ok in E3 as ->.
  destruct (pop1 l2) as [ [ [ [ [u1 w1] s2] j1] l3]|] eqn:E3; [|discriminate K]. apply pop1_ok in E3 as ->.
  destruct (pop1 l3) as [ [ [ [ [u2 w2] s3] j2] l4]|] eqn:E3; [|discriminate K]. apply pop1_ok in E3 as ->.
  destruct (pop l4) as [ [ [ [ [ [u3 w3] k3] s4] j3] [|] ]|] eqn:E3; try discriminate K. apply pop_ok in E3 as ->.
  set (R := [pC u1 w1 1 s2 j1; pC u2 w2 1 s3 j2; pC u3 w3 k3 s4 j3]) in *.
  set (lo0 := val _ - 1) in K at 1. destruct (mkCon _ _ _ _ _) as [C|] eqn:EC; [|discriminate K].
  destruct (_ && _) eqn:K0 in K; [|discriminate K]. rewrite !andb_true_iff in K0.
    destruct K0 as [ [ [ [ [W0 W1] W2] W3] W4] W5].
  apply Z.eqb_eq in W0, W1. apply Z.leb_le in W2, W3, W5. apply negb_true_iff in W4.
  destruct (readC _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) as [ [ [ [ [m [v0 v1] ] x'] e] us]|] eqn:RC;
    [|discriminate K].
  assert (OC : forall Rr:Reader, Ok C lo0 (lo0+3)) by (intro Rr; refine (mkCon_ok _ _ _ _ _ _ _ EC); discriminate).
  pose proof (oD _ _ _ (OC any_reader)) as D.
  destruct (ofC_ok C W0 D) as [CV D2].
  destruct (_ && _) eqn:K1 in K; [|discriminate K]. apply some_inj in K.
  assert (Eps : pcs ps = (pcs (firstn i1 ps) ++ [val (cb1 u0 s0 j0)]) ++ (val (cb2 w0 s0 j0) :: pcs (firstn i3 ps') ++
    [val (cb1 u s1 j); val (cb2 w s1 j)]) ++ climbL (val u') (val w') (Z.to_nat k') (val s') (val j') ++ pcs R).
  { rewrite <-(firstn_skipn i1 ps) at 1. rewrite E1, pcs_app, pcs_cons, pcl1, <-(firstn_skipn i3 ps') at 1.
    rewrite E2, pcs_app, !pcs_cons, pcl1. rewrite <-!app_assoc. cbn [List.app]. now rewrite <-!app_assoc. }
  set (l := map val (xF x ++ map bz (pcs (firstn i1 ps)) ++ [cb1 u0 s0 j0]) ++ (val (cb2 w0 s0 j0) :: pcs (firstn i3
    ps')
    ++ [val (cb1 u s1 j); val (cb2 w s1 j)]) ++ climbL (val u') (val w') (Z.to_nat k') (val s') (val j')).
  assert (Ex : xr x = l ++ pcs R).
  { unfold xr, l. rewrite <-pcs_app. fold ps. rewrite Eps, !map_app, map_map, (map_ext _ (fun a => a) bz_ok), map_id.
    cbn [map]. now rewrite <-!app_assoc. }
  assert (EV : val v1 = V (m+1) /\ EvOk 0 [] (xm x) (val (xj x)) l m (val x') (val e) (map val us)).
  { rewrite Ex in Hp. apply Forall_app in Hp as [Hp _].
    eapply (readC_ok mu mu_ok (ofC C) _ E) with (v' := (v0,v1)); [..|exact RC]; rewrite ?CV; auto;
      [lia|rewrite bz_ok, Z.shiftl_1_l, W1; reflexivity|lia]. }
  destruct EV as [Vm EV].
  assert (Lx : (length (xr x) = length (xF x) + length (pcs ps))%nat) by (unfold xr;
    now rewrite <-pcs_app, app_length, map_length).
  clear lo0 OC Eps EC RC. rewrite !andb_true_iff in K1.
  destruct K1 as [ [ [ [ [ [ [ [ [ [ [ [ [ [ [ [ [ [Pk J1] J2] J3] Par] Big] G2] G0] Z1] Z2] Ct] B1] B2] W40] N1] N2]
    U1] U2] U3].
  assert (PR : pok R = true).
  { revert Pk. rewrite <-(firstn_skipn i1 ps), E1. clear - E2. unfold pok. rewrite forallb_app. cbn [forallb].
    rewrite <-(firstn_skipn i3 ps') at 1. rewrite E2. rewrite forallb_app. cbn [forallb]. rewrite !andb_true_iff. tauto.
      }
  pose proof (plen_ok _ Pk) as Lp. pose proof (plen_ok _ PR) as LR. pose proof (psum_ok _ PR) as SR.
  assert (M0 : 0 <= m) by (destruct EV as (d & ds & Q); tauto).
  set (e2 := bits (xS x) - 440) in *. set (lo := val (bsr e2 (xS x)) - 1) in *. clearbody e2 lo.
  apply Z.leb_le in G2, G0.
  rewrite bleb_ok, badd_ok, bshlb_ok in Z1, Z2 by assumption. vals.
    rewrite ctot_ok in Ct by (clear - PR; unfold R, pok in PR; cbn [forallb] in PR; lia).
  apply Z.leb_le in J1, J2, J3, Big, Z1, Z2, B1, B2, W40, N1, N2, U1, U2, U3. apply Z.eqb_eq in Ct.
  assert (K3 : 0 <= k3) by (clear - PR; unfold R, pok in PR; cbn [forallb] in PR; lia).
  rewrite Ex, sm_app in HS. rewrite Ex, app_length in Lx. rewrite Ex in R0, Hp.
  pose proof (mid_core s (xm x) (val (xj x)) m (val x') (val e) lo (lo+3) e2 l (pcs R) (map val us) R0 Hm Hj Hp EV) as
    Q.
  cbv zeta in Q. rewrite sm_app, <-HS, <-V0, <-V1, <-Vm in Q.
  destruct Q as (w4 & N & Q1 & Q2 & Q3 & Q4 & Q5 & Q6); try assumption; try lia.
  exists w4, N. apply Forall_app in Hp as [Hl HR]. pose proof (sm_pz l Hl) as Sl. pose proof (sm_pz _ HR) as SR0.
  set (S1 := val (xS x)) in *.
  assert (ER : NL (pcs R) = natB (y_6 y) :: natB (y_7 y) :: natB (y_f y) :: natB (y_9 y) :: y_c y).
  { rewrite <-K. unfold R, y_c. cbn [y_6 y_7 y_f y_9 y_u y_w y_k y_S y_j]. rewrite !pcs_cons, !pcl1.
    cbn [pcl pcs flat_map].
    now rewrite app_nil_r. }
  assert (In1 : forall c, In c (NL (pcs R)) -> (c <= Z.to_nat S1)%nat).
  { intros c Hc. apply in_sum in Hc. pose proof (list_sum_len _ HR). lia. }
  rewrite ER in *. change (Dead (Z.to_nat m, natB x', y_r y w4, N) -> Dead s) in Q1.
    change (_ ++ w4) with (y_r y w4) in *.
  rewrite <-K in *. constructor; cbn [y_m y_x y_n y_lo y_hi y_e2 y_e y_us y_f y_9 y_T] in *; try assumption.
  - vals. fold S1. lia.
  - exists O. split; [apply t43; unfold Near; lia|]. split; [discriminate|].
    apply (Ch_trans _ (Z.to_nat S1)); [exact Q5|].
    unfold y_c. cbn [y_u y_w y_k y_S y_j]. rewrite <-Ct.
    apply (climb_ch _ _ _ _ (val j3 + 2*k3 + val u3)); try lia. unfold Half; lia.
  - fold S1 in Q6 |- *. rewrite !app_comm_cons. apply Gw_trans.
    + apply Gw_of_le. intros c Hc. specialize (In1 c (or_intror (or_intror Hc))). lia.
    + refine (Gw_mono _ _ _ _ Q6). rewrite <-(Nat.mul_1_l (1024 * _)) at 1. apply Nat.mul_le_mono_r.
      apply Nat.neq_0_lt_0, Nat.pow_nonzero. discriminate.
Qed.
End Stage.
