(** * The rounds of FibStack3.v followed forward: exact numbers, with long climbs in one piece *)
From BusyCoq Require Import FibBig FibStack3 FibStack3Hard FibStack3Read FibStack3Run.
From Coq Require Import ZArith Lia List Bool.
Import ListNotations.
Open Scope Z_scope.
Open Scope list_scope.

(** ** Rounds as a goal *)
Lemma Rounds_trans s t u : Rounds s t -> Rounds t u -> Rounds s u.
Proof. induction 1; [easy|]. intro. eapply rs_step; eauto. Qed.
Definition to t : Goal := {| Shown s := Rounds s t; back s u H K := rs_step _ _ _ (r_next _ _ H) K |}.
(* the state with the last block tied to the sum *)
Definition sT m j r := (Z.to_nat m, Z.to_nat j, map Z.to_nat r, Z.to_nat (sm r + j - 1)).
Lemma DT_rounds m j r m' j' r' : (forall G:Goal, DT m' j' r' -> DT m j r) -> Rounds (sT m j r) (sT m' j' r').
Proof. intro H. exact (H (to _) (rs_refl _)). Qed.

(** ** Climbs in one piece *)
(* the blocks of k turns from the counter j at the level m with the sum s, for u = V m and w = V (m+1) *)
Fixpoint climbL u w k s j : list Z := match k with O => [] | S k => let b := 3*s+j+u-2 in let c := 4*s+2*j+w-1 in
  b :: c :: climbL u w k (s+b+c) (j+2) end.
Lemma climb_sum u w k : forall s j, 49 * (s + sm (climbL u w k s j)) + 21 * (j + 2 * Z.of_nat k) + 7 * (u+w-2) =
  2^(3 * Z.of_nat k) * (49*s + 21*j + 7*(u+w-2) - 1) + 1.
Proof.
  induction k as [|k IH]; intros s j; [change (2^(3 * Z.of_nat 0)) with 1; cbn [climbL fold_right]; lia|].
    cbn [climbL fold_right].
  specialize (IH (s + (3*s+j+u-2) + (4*s+2*j+w-1)) (j+2)).
  replace (3 * Z.of_nat (S k)) with (3 * Z.of_nat k + 3) by lia. rewrite Z.pow_add_r by lia. change (2^3) with 8. lia.
Qed.
Lemma climb_pz u w k : 1 <= u -> 0 <= w -> forall s j, 0 <= s -> 1 <= j -> pz (climbL u w k s j).
Proof. intros Hu Hw. induction k as [|k IH]; intros s j Hs Hj; cbn [climbL]; pzs. apply IH; lia. Qed.
Lemma climb_len u w k : forall s j, length (climbL u w k s j) = (2*k)%nat.
Proof. induction k as [|k IH]; intros s j; [reflexivity|]. cbn [climbL length]. rewrite IH. lia. Qed.
Lemma V2 m : 2 <= m -> V (m+1) = V m + V (m-1) + 2 /\ 0 <= V (m-1) <= V m /\ 2 <= V m.
Proof.
  intro H. pose proof (V_rec (m-1) ltac:(lia)) as A. pose proof (V_rec (m-2) ltac:(lia)) as B.
  pose proof (V_ge (m-1)). pose proof (V_S (m-1) ltac:(lia)). pose proof (V_ge (m-2)).
  replace (m-1+2) with (m+1) in * by lia. replace (m-1+1) with m in * by lia. replace (m-2+2) with m in * by lia.
  replace (m-2+1) with (m-1) in * by lia. lia.
Qed.
Lemma climb_DT {G:Goal} m k : 2 <= m -> forall r j, pz r -> 1 <= j -> j + 2 * Z.of_nat k <= V m + 1 ->
  DT m (j + 2 * Z.of_nat k) (r ++ climbL (V m) (V (m+1)) k (sm r) j) -> DT m j r.
Proof.
  intro Hm. destruct (V2 m Hm) as (R1 & R2 & R3). induction k as [|k IH]; intros r j Hr Hj Hk K.
  - cbn [climbL] in K. rewrite app_nil_r in K. now replace (j + 2 * Z.of_nat 0) with j in K by lia.
  - pose proof (sm_pz r Hr). pose proof (t_climb (m-2) r ltac:(lia) Hr j) as T. replace (m-2+2) with m in T by lia.
    replace (m-2+1) with (m-1) in T by lia. apply T; [lia|]. cbn [climbL] in K.
    replace (4 * sm r + 2 * j + V m + V (m-1) + 1) with (4 * sm r + 2 * j + V (m+1) - 1) by lia.
    set (b := 3 * sm r + j + V m - 2) in *. set (c := 4 * sm r + 2 * j + V (m+1) - 1) in *.
    apply IH; [unfold b, c; pzs|lia|lia|].
    replace (sm (r ++ [b;c])) with (sm r + b + c) by (rewrite sm_app; cbn [fold_right]; lia).
    rewrite <-app_assoc. replace (j + 2 + 2 * Z.of_nat k) with (j + 2 * Z.of_nat (S k)) by lia. exact K.
Qed.
(* as sizes *)
Lemma climb_Cl u w lo hi q k : 1 <= u <= w -> w <= 2*u + 2 -> q = negb (Z.odd w) -> forall i s j, 0 <= i -> 0 <= s ->
  1 <= j -> j + 2 * Z.of_nat k <= u + 1 -> 2^i * lo <= s -> s + u + 1 <= 2^i * hi -> Z.odd (s+j+u) = q ->
  Cl lo hi q i k (climbL u w k s j).
Proof.
  intros Hu Hw Hq. induction k as [|k IH]; intros i s j Hi Hs Hj Hk A B P; [reflexivity|]. cbn [climbL Cl].
  set (b := 3*s+j+u-2). set (c := 4*s+2*j+w-1). exists b, c, (climbL u w k (s+b+c) (j+2)).
  assert (F : forall x, 0 <= x -> 2^(i+x) = 2^i * 2^x) by (intros; apply Z.pow_add_r; lia).
  split; [reflexivity|]. unfold Bl. cbn [fz]. rewrite F by lia. change (2^2) with 4.
  split; [unfold b; lia|]. split; [unfold c; lia|].
  assert (Pb : Z.odd b = q). { rewrite <-P. unfold b. replace (3*s+j+u-2) with (s+j+u+2*(s-1)) by lia.
    now rewrite Z.odd_add_mul_2. }
  assert (Pc : Z.odd c = q). { rewrite Hq. unfold c. replace (4*s+2*j+w-1) with (1+w+2*(2*s+j-1)) by lia.
    rewrite Z.odd_add_mul_2, Z.odd_add. now destruct (Z.odd w). }
  split; [exact Pb|]. split; [exact Pc|]. apply IH; rewrite ?F by lia; change (2^3) with 8; unfold b, c in *; try lia.
  replace (s + (3*s+j+u-2) + (4*s+2*j+w-1) + (j+2) + u) with (w + 1 + 2*(4*s+2*j+u-1)) by lia.
  rewrite Z.odd_add_mul_2, Z.odd_add, Hq. now destruct (Z.odd w).
Qed.

(** ** Pieces of the queue *)
Inductive pc := pO (a:BZ) | pC (u w:BZ) (k:Z) (s j:BZ).
Definition pcl p := match p with pO a => [val a] | pC u w k s j =>
  climbL (val u) (val w) (Z.to_nat k) (val s) (val j) end.
Definition pcs := flat_map pcl.
Lemma pcs_app l l' : pcs (l ++ l') = pcs l ++ pcs l'. Proof. apply flat_map_app. Qed.
(* the shift by k bits, and x / 49 *)
Definition bshlb k x := bshl (Z.to_nat (k/54)) (bz (2^(k mod 54)) * x)%B.
Lemma bshlb_ok k x : 0 <= k -> val (bshlb k x) = 2^k * val x.
Proof.
  intro H. unfold bshlb. vals. unfold wz. pose proof (Z.div_pos k 54 H ltac:(lia)).
    rewrite Z2Nat.id, Z.mul_assoc, <-Z.pow_add_r
    by (try apply Z.mod_pos_bound; lia). now rewrite <-Z.div_mod by lia.
Qed.
Transparent val.
Definition bdiv49 x := match x with Bp a => Bp (fst (BigUint.divmodc a (Uint63.of_Z 49))) | Bn a => bz (val x / 49) end.
Lemma bdiv49_ok x : val (bdiv49 x) = val x / 49.
Proof. destruct x as [a|a]; cbn [bdiv49]; [|apply bz_ok]. cbn [val].
  pose proof (BigUint.divmodc_spec a (Uint63.of_Z 49) eq_refl eq_refl) as S. destruct (BigUint.divmodc a _) as [c d].
    apply S. Qed.
Opaque val.
Global Opaque bdiv49 bshlb.
(* the sum after a climb *)
Definition ctot u w k s j := let t := ($7*(u+w-$2))%B in
  bdiv49 (bshlb (3*k) ($49*s + $21*j + t - $1) + $1 - $21*(j + $(2*k)) - t)%B.
Lemma ctot_ok u w k s j : 0 <= k -> val (ctot u w k s j) = val s + sm (climbL (val u) (val w) (Z.to_nat k) (val s) (val
  j)).
Proof.
  intro H. unfold ctot. cbv zeta. rewrite bdiv49_ok. vals. rewrite bshlb_ok by lia. vals.
  pose proof (climb_sum (val u) (val w) (Z.to_nat k) (val s) (val j)) as E. rewrite Z2Nat.id in E by exact H.
  set (x := val s + sm _) in *. symmetry. apply (Z.div_unique_exact _ 49); lia.
Qed.

(** ** The run: a tied state whose queue is F, the pieces A, then B from its end; Su is the sum, n counts all blocks *)
Record xq := { xm : Z; x0 : BZ; x1 : BZ; xj : BZ; xS : BZ; xn : Z; xF : list BZ; xA : list pc; xB : list pc }.
Definition xr x := map val (xF x) ++ pcs (xA x) ++ pcs (rev (xB x)).
Record xok s x : Prop := { x_r : Rounds s (sT (xm x) (val (xj x)) (xr x)); x_0 : val (x0 x) = V (xm x);
  x_1 : val (x1 x) = V (xm x + 1); x_m : 0 <= xm x; x_S : val (xS x) = sm (xr x); x_j : 1 <= val (xj x);
  x_p : pz (xr x) }.
(* the front piece as numbers *)
Definition fill x := let '{| xm := m; x0 := u; x1 := w; xj := j; xS := Su; xn := n; xF := F; xA := A; xB := B |} := x in
  let go F A B := Some {| xm := m; x0 := u; x1 := w; xj := j; xS := Su; xn := n; xF := F; xA := A; xB := B |} in
  match F, A with _::_, _ => Some x
  | [], pO a::A => go [a] A B
  | [], pC u w k s j::A => if 1 <=? k then let b := ($3*s+j+u-$2)%B in let c := ($4*s+$2*j+w-$1)%B in
      go [b;c] (pC u w (k-1) (s+b+c)%B (j+$2)%B :: A) B else go [] A B
  | [], [] => match B with [] => None | _ => go [] (rev B) [] end end.
Lemma fill_ok s x y : xok s x -> fill x = Some y -> xok s y.
Proof.
  intros X K. assert (E : xr y = xr x /\ xm y = xm x /\ x0 y = x0 x /\ x1 y = x1 x /\ xj y = xj x /\ xS y = xS x).
  { destruct x as [m u w j Su n F A B]. cbn [fill] in K.
    destruct F as [|f F]; [|apply some_inj in K; subst y; repeat split].
    unfold xr. destruct A as [|[a|u' w' k s' j'] A]; [destruct B as [|b B]; [discriminate|]| |destruct (1 <=? k) eqn:Q];
      apply some_inj in K; subst y; cbn [xF xA xB xm x0 x1 xj xS]; (split; [|repeat split]).
    - cbn [map pcs flat_map rev List.app]. now rewrite app_nil_r.
    - reflexivity.
    - apply Z.leb_le in Q. unfold pcs. cbn [flat_map pcl]. replace (Z.to_nat k) with (S (Z.to_nat (k-1))) by lia.
      cbn [climbL map List.app]. now vals.
    - apply Z.leb_gt in Q. unfold pcs. cbn [flat_map pcl]. replace (Z.to_nat k) with O by lia. reflexivity. }
  destruct E as (E & E1 & E2 & E3 & E4 & E5). destruct X. constructor; rewrite ?E, ?E1, ?E2, ?E3, ?E4, ?E5; assumption.
Qed.
(* one move; a climb is cut when the count passes lim *)
Definition move lim x := let '{| xm := m; x0 := u; x1 := w; xj := j; xS := Su; xn := n; xF := F; xA := A;
  xB := B |} := x in
  let up j Su n F nw := Some {| xm := m+1; x0 := w; x1 := (u+w+$2)%B; xj := j; xS := Su; xn := n; xF := F; xA := A;
    xB := nw ++ B |} in
  if (u+$2 <=? j)%B then up (j-u-$1)%B ($2*Su+j)%B (n+1) F [pO (Su+j)%B] else
  if (j <? u)%B then if 2 <=? m then let k := Z.max 0 (Z.min (val (u+$1-j)%B / 2) ((lim-n+1)/2)) in
    Some {| xm := m; x0 := u; x1 := w; xj := (j+$(2*k))%B; xS := ctot u w k Su j; xn := n+2*k; xF := F; xA := A;
      xB := pC u w k Su j :: B |} else None else
  match F with [] => None | a::F => if 1 <=? m then let R := (Su-a)%B in
    if (j =? u)%B then let b := (Su+u+w+$2)%B in let c := (R+b+a+u+$2)%B in
      up (a+$1)%B (R+b+ c)%B (n+2) F [pO c; pO b] else
    if (a+$2 <=? w)%B then let b := (Su+u+$1)%B in let c := ($3*(Su+u)+$3*R+a+w+$1)%B in let d := (Su+$1+b+ c+u+$2)%B in
      up ($1)%B (Su+$1+b+ c+d)%B (n+3) ((a+$1)%B::F) [pO d; pO c; pO b] else None else None end.
Lemma move_ok lim s x y : xok s x -> move lim x = Some y -> xok s y.
Proof.
  intros [R U W Hm HS Hj Hp] K. destruct x as [m u w j Su n F A B]. unfold move in K. cbv zeta in K.
  cbn [xm x0 x1 xj xS xn] in *. pose proof (V_ge m) as V0. pose proof (V_rec m Hm) as V2'.
    pose proof (V_ge (m+1)) as V1'.
  replace (V (m+2)) with (V (m+1+1)) in V2' by (f_equal; lia).
  assert (D : forall m' u' w' j' Su' n' F' B' nw, y = {| xm := m'; x0 := u'; x1 := w'; xj := j'; xS := Su'; xn := n';
    xF := F';
    xA := A; xB := B' ++ B |} -> pcs (rev B') = nw -> val u' = V m' -> val w' = V (m'+1) -> 0 <= m' -> 1 <= val j' ->
    (forall G:Goal, DT m' (val j') (map val F' ++ (pcs A ++ pcs (rev B)) ++ nw) ->
      DT m (val j) (xr {| xm := m; x0 := u; x1 := w; xj := j; xS := Su; xn := n; xF := F; xA := A; xB := B |})) ->
    val Su' = sm (map val F' ++ (pcs A ++ pcs (rev B)) ++ nw) -> pz (map val F' ++ (pcs A ++ pcs (rev B)) ++ nw) -> xok
      s y).
  { intros m' u' w' j' Su' n' F' B' nw -> En a1 a2 a3 a4 a5 a6 a7.
    assert (E : xr {| xm := m'; x0 := u'; x1 := w'; xj := j'; xS := Su'; xn := n'; xF := F'; xA := A; xB := B' ++ B |} =
      map val F' ++ (pcs A ++ pcs (rev B)) ++ nw).
    { unfold xr. cbn [xF xA xB]. rewrite rev_app_distr, pcs_app, En, !app_assoc. reflexivity. }
    constructor; rewrite ?E; cbn [xm x0 x1 xj xS]; try assumption.
    eapply Rounds_trans; [exact R|apply DT_rounds, a5]. }
  unfold xr in *. cbn [xF xA xB] in *. set (Q := pcs A ++ pcs (rev B)) in *. clearbody Q.
  assert (N : forall l, pcs (map pO l) = map val l) by (induction l as [|a l IH]; [reflexivity|cbn; now rewrite <-IH]).
  destruct (_ <=? j)%B eqn:Q1; vals; [apply Z.leb_le in Q1|apply Z.leb_gt in Q1; destruct (_ <? _) eqn:Q2;
    [apply Z.ltb_lt in Q2; destruct (2 <=? m) eqn:M; [apply Z.leb_le in M|discriminate]|apply Z.ltb_ge in Q2] ].
  - apply some_inj in K. pose proof (sm_pz _ Hp). eapply (D _ _ _ _ _ _ _ [_] _ (eq_sym K) eq_refl); vals; try lia.
    + intros G T. rewrite <-HS in *. apply t_up; try assumption; [lia|]. rewrite <-U, <-HS, <-app_assoc.
      cbn [pcs flat_map rev List.app pcl] in T. vals. exact T.
    + rewrite app_assoc, sm_app, <-HS. cbn [pcs flat_map rev List.app pcl fold_right]. vals. lia.
    + rewrite app_assoc. cbn [pcs flat_map rev List.app pcl]. vals. pzs.
  - set (k := Z.max 0 _) in *. assert (Hk : 0 <= k /\ (k = 0 \/ 2 * k <= val u + 1 - val j)).
    { unfold k. pose proof (Z.mul_div_le (val u + 1 - val j) 2 ltac:(lia)). lia. } clearbody k.
    destruct (V2 m M) as (_ & _ & V2''). pose proof (sm_pz _ Hp).
    apply some_inj in K. eapply (D _ _ _ _ _ _ _ [_] _ (eq_sym K) eq_refl); vals; try lia.
    + intros G T. cbn [pcs flat_map rev List.app pcl] in T. rewrite app_nil_r, U, W, HS in T.
      apply (climb_DT m (Z.to_nat k) M); try assumption; rewrite Z2Nat.id; try lia. rewrite <-app_assoc. exact T.
    + rewrite ctot_ok, app_assoc, sm_app, <-HS by lia. cbn [pcs flat_map rev List.app pcl]. now rewrite app_nil_r.
    + rewrite app_assoc. cbn [pcs flat_map rev List.app pcl]. rewrite app_nil_r. apply Forall_app. split; [exact Hp|].
      apply climb_pz; lia.
  - destruct F as [|a F]; [discriminate|]. destruct (1 <=? m) eqn:M; [apply Z.leb_le in M|discriminate].
    cbn [map List.app fold_right] in *. vals. set (r := map val F ++ Q) in *.
      assert (Ha : 0 <= val a) by now inversion Hp.
    assert (Hr : pz r) by now inversion Hp. pose proof (sm_pz _ Hr).
    destruct (_ =? _) eqn:Q3; [apply Z.eqb_eq in Q3|apply Z.eqb_neq in Q3; destruct (_ <=? _) eqn:Q4;
      [apply Z.leb_le in Q4|discriminate] ]; apply some_inj in K.
    + eapply (D _ _ _ _ _ _ _ [_;_] _ (eq_sym K) eq_refl); vals; try lia;
        cbn [pcs flat_map rev List.app pcl]; vals; rewrite ?app_assoc; fold r; rewrite ?sm_app; cbn [fold_right];
        [|lia|pzs].
      intros G T. rewrite Q3, U. pose proof (t_eat (m-1) r ltac:(lia) Hr (val a) Ha) as T'.
        replace (m-1+1) with m in T' by lia.
      replace (m-1+2) with (m+1) in T' by lia. apply T'. rewrite <-U, <-W. refine (eq_ind _ (DT _ _) T _ _).
      apply list_eq2; lia.
    + eapply (D _ _ _ _ _ _ _ [_;_;_] _ (eq_sym K) eq_refl); vals; try lia;
        cbn [pcs flat_map rev List.app pcl map]; vals; rewrite ?app_assoc; cbn [List.app]; rewrite ?app_assoc; fold r;
        cbn [fold_right]; rewrite ?sm_app; cbn [fold_right]; [|lia|pzs].
      intros G T. pose proof (t_bump (m-1) r ltac:(lia) Hr (val a) Ha) as T'. replace (m-1+1) with m in T' by lia.
      replace (m-1+2) with (m+1) in T' by lia. replace (val j) with (V m + 1) by lia. apply T'; [lia|].
        rewrite <-U, <-W.
      refine (eq_ind _ (DT _ _) T _ _). apply cons_eq; [reflexivity|]. f_equal. repeat (apply cons_eq; [lia|]).
        reflexivity.
Qed.
(* moves until the count passes the last of the marks lims *)
Fixpoint xrun n lims x := match n with O => None | S n => match lims with [] => Some x | lim::ls =>
  if lim <=? xn x then xrun n ls x else match (match xF x with [] => fill x | _ => move lim x end) with
    Some y => xrun n lims y | None => None end end end.
Lemma xrun_ok s n : forall lims x y, xok s x -> xrun n lims x = Some y -> xok s y.
Proof.
  induction n as [|n IH]; intros lims x y X K; [discriminate|]. cbn [xrun] in K. destruct lims as [|lim ls];
    [apply some_inj in K; now subst|]. destruct (_ <=? _); [exact (IH _ _ _ X K)|].
  destruct (match xF x with [] => _ | _ => _ end) as [z|] eqn:E; [|discriminate].
  refine (IH _ _ _ _ K). destruct (xF x); [exact (fill_ok _ _ _ X E)|exact (move_ok _ _ _ _ X E)].
Qed.
