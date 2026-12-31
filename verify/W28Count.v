From BusyCoq Require Import W28Defs W28Init W28Coord W28Length.
From Coq Require Import ZArith List Bool Lia.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.

Definition runs (x : Z) : Z := ones (Z.ldiff x (2 * x)).

Definition zsum (f : nat -> Z) (n : nat) : Z :=
  fold_right Z.add 0 (map f (seq 0 n)).

Definition Gv (s : Z) (n : nat) : Z := Zs s 0 + zsum (Gstar s) n.

Definition Wv (s : Z) (n i : nat) : Z :=
  Zs s i + zsum (Gstar s) n - zsum (Gstar s) i.

Definition Fc (s : Z) (n : nat) (t : Z) : Z := pi_t (t + s) (Gv s n).

Definition Bn (n : nat) : Z := 10 ^ 8 * 2 ^ Z.max 0 (Z.of_nat n - 100).

Definition reaches (i : nat) (t : Z) : Prop :=
  forall b, pos_b i = Some b -> t <= b.

Fixpoint pos_terms (sg : bool) (p : positive) (k : Z) : list term :=
  match p with
  | xH => [(sg, k)]
  | xO m => pos_terms sg m (k + 1)
  | xI m => (sg, k) :: pos_terms sg m (k + 1)
  end.

Definition bin_terms (sg : bool) (a : Z) : list term :=
  match a with
  | Z0 => []
  | Zpos p => pos_terms sg p 0
  | Zneg p => pos_terms sg p 0
  end.

Definition shift_terms (k : Z) (l : list term) : list term :=
  map (fun t => (fst t, snd t + k)) l.

Fixpoint v_terms (base c : Z) (l : list segment) : list term :=
  match l with
  | [] => []
  | s :: t =>
    let P := base + 3 * seg_len l / 2 in
    (false, P + seg_k s + 2) ::
    (if c =? 3 then [(true, P); (true, P + 1)] else [(true, P)]) ++
    v_terms base 1 t
  end.

Definition plus_terms (z z' : reading_start) : list term :=
  match st_h z with
  | mark_blank =>
    if st_aux z'
    then (true, rd_D z - 1) ::
      (if Z.even (rd_e z) then [(false, st_p z')] else [])
    else [(true, rd_D z + 1)]
  | _ => [(true, rd_D z + 1)]
  end.

Definition minus_terms (z : reading_start) : list term :=
  match st_h z with
  | mark_S => [(false, rd_l z + 2); (false, rd_l z + 3)]
  | mark_H => [(false, rd_l z + 2)]
  | mark_blank => []
  end.

Definition head_terms (s : Z) (i : nat) : list term :=
  if st_aux (rd i) then []
  else
    let P := bpos i - 1 + 3 * rd_q (rd i) / 2 in
    [(true, s + P); (true, s + P + 1); (false, s + P + Kz i + 2)].

Definition high_terms (s : Z) (i : nat) : list term :=
  shift_terms (s + cpos (S i))
    (plus_terms (rd i) (rd (S i)) ++ minus_terms (rd i))
  ++ head_terms s i.

Definition low_terms (s : Z) (i : nat) : list term :=
  bin_terms false (Zs s i mod 2 ^ (s + bpos i)) ++
  shift_terms (s + cpos (S i)) (bin_terms (0 <=? dlt i) (dlt i)).

Definition vterms_at (s : Z) (i : nat) : list term :=
  v_terms (s + bpos i - 1) (vc (rd i)) (vsegs (rd i)).

Definition step_terms (s : Z) (i : nat) : list term :=
  low_terms s i ++ vterms_at s i.

Definition G_terms (s : Z) (n : nat) (l0 : list term) : list term :=
  shift_terms s l0 ++ flat_map (high_terms s) (seq 0 n).

Definition W_terms (s : Z) (n i : nat) (l0 : list term) : list term :=
  G_terms s n l0 ++ flat_map (step_terms s) (seq 0 i).

Definition x0_rep (l0 : list term) : Prop :=
  (length l0 <= 1000)%nat /\ Forall (fun t => 0 <= snd t <= L0) l0 /\
  terms_sum l0 = st_x (rd 0).

Lemma count_bin_ind (P : Z -> Prop) :
  P 0 ->
  (forall a, 0 <= a -> P a -> P (2 * a)) ->
  (forall a, 0 <= a -> P a -> P (2 * a + 1)) ->
  forall a, 0 <= a -> P a.
Proof.
  intros H0 He Ho [|p|p] Ha; [exact H0| |lia].
  clear Ha. induction p as [p IH|p IH|].
  - change (Z.pos p~1) with (2 * Z.pos p + 1). apply Ho; [lia|exact IH].
  - change (Z.pos p~0) with (2 * Z.pos p). apply He; [lia|exact IH].
  - exact (Ho 0 (Z.le_refl 0) H0).
Qed.

Lemma count_split2 a : a = 2 * (a / 2) + a mod 2 /\ 0 <= a mod 2 <= 1.
Proof.
  pose proof (Z.div_mod a 2). pose proof (Z.mod_pos_bound a 2). lia.
Qed.

Lemma count_ones_nonneg a : 0 <= ones a.
Proof.
  destruct a as [|p|p]; cbn [ones]; try lia.
  induction p; cbn [ones_pos]; lia.
Qed.

Lemma count_ones_even a : ones (2 * a) = ones a.
Proof. destruct a; reflexivity. Qed.

Lemma count_ones_odd a : 0 <= a -> ones (2 * a + 1) = 1 + ones a.
Proof. destruct a as [|p|p]; intros H; [reflexivity|reflexivity|lia]. Qed.

Lemma count_ones_bit m g : 0 <= m -> 0 <= g <= 1 -> ones (2 * m + g) = ones m + g.
Proof.
  intros Hm Hg. assert (g = 0 \/ g = 1) as [->| ->] by lia.
  - rewrite Z.add_0_r, count_ones_even. lia.
  - rewrite count_ones_odd by lia. lia.
Qed.

Lemma count_ones_le a : 0 <= a -> ones a <= a.
Proof.
  revert a. apply (count_bin_ind (fun a => ones a <= a)).
  - cbn. lia.
  - intros a Ha IH. rewrite count_ones_even. lia.
  - intros a Ha IH. rewrite count_ones_odd by lia. lia.
Qed.

Lemma count_ones_carry a :
  0 <= a -> forall b c, 0 <= b -> 0 <= c <= 1 -> ones (a + b + c) <= ones a + ones b + c.
Proof.
  revert a.
  apply (count_bin_ind (fun a => forall b c, 0 <= b -> 0 <= c <= 1 ->
    ones (a + b + c) <= ones a + ones b + c)).
  - assert (forall b, 0 <= b -> ones (b + 1) <= ones b + 1) as Hs.
    { apply (count_bin_ind (fun b => ones (b + 1) <= ones b + 1)).
      - cbn. lia.
      - intros b Hb _. rewrite count_ones_odd, count_ones_even by lia. lia.
      - intros b Hb IH. replace (2 * b + 1 + 1) with (2 * (b + 1)) by ring.
        rewrite count_ones_even, count_ones_odd by lia. lia. }
    intros b c Hb Hc. assert (c = 0 \/ c = 1) as [->| ->] by lia.
    + rewrite Z.add_0_l, Z.add_0_r. cbn [ones]. lia.
    + rewrite Z.add_0_l. specialize (Hs b Hb). cbn [ones]. unfold ones in *. lia.
  - intros a Ha IH b c Hb Hc.
    destruct (count_split2 b) as [Eb Hb2].
    destruct (count_split2 (b mod 2 + c)) as [Et Ht2].
    assert (0 <= (b mod 2 + c) / 2 <= 1) as Hc' by (split; [apply Z.div_pos; lia|lia]).
    assert (0 <= b / 2) as Hb' by (apply Z.div_pos; lia).
    replace (2 * a + b + c)
      with (2 * (a + b / 2 + (b mod 2 + c) / 2) + (b mod 2 + c) mod 2) by lia.
    rewrite count_ones_bit, count_ones_even by lia.
    specialize (IH (b / 2) ((b mod 2 + c) / 2) Hb' Hc').
    assert (ones b = ones (b / 2) + b mod 2) as E.
    { rewrite Eb at 1. apply count_ones_bit; lia. }
    lia.
  - intros a Ha IH b c Hb Hc.
    destruct (count_split2 b) as [Eb Hb2].
    destruct (count_split2 (1 + b mod 2 + c)) as [Et Ht2].
    assert (0 <= (1 + b mod 2 + c) / 2 <= 1) as Hc'.
    { split; [apply Z.div_pos; lia|]. apply Z.lt_succ_r. apply Z.div_lt_upper_bound; lia. }
    assert (0 <= b / 2) as Hb' by (apply Z.div_pos; lia).
    replace (2 * a + 1 + b + c)
      with (2 * (a + b / 2 + (1 + b mod 2 + c) / 2) + (1 + b mod 2 + c) mod 2) by lia.
    rewrite count_ones_bit, count_ones_odd by lia.
    specialize (IH (b / 2) ((1 + b mod 2 + c) / 2) Hb' Hc').
    assert (ones b = ones (b / 2) + b mod 2) as E.
    { rewrite Eb at 1. apply count_ones_bit; lia. }
    lia.
Qed.

Lemma count_ones_add a b : 0 <= a -> 0 <= b -> ones (a + b) <= ones a + ones b.
Proof.
  intros Ha Hb. pose proof (count_ones_carry a Ha b 0 Hb).
  rewrite Z.add_0_r in H. lia.
Qed.

Lemma count_ones_concat g :
  0 <= g -> forall c a, 0 <= c < 2 ^ g -> 0 <= a -> ones (c + 2 ^ g * a) = ones c + ones a.
Proof.
  revert g. apply (natlike_ind (fun g => forall c a, 0 <= c < 2 ^ g -> 0 <= a ->
    ones (c + 2 ^ g * a) = ones c + ones a)).
  - intros c a Hc Ha. change (2 ^ 0) with 1 in *.
    assert (c = 0) as -> by lia. rewrite Z.add_0_l, Z.mul_1_l. reflexivity.
  - intros g Hg IH c a Hc Ha.
    rewrite Z.pow_succ_r in * by lia.
    destruct (count_split2 c) as [Ec Hc2].
    assert (0 <= c / 2 < 2 ^ g) as Hc'.
    { split; [apply Z.div_pos; lia|]. apply Z.div_lt_upper_bound; lia. }
    replace (c + 2 * 2 ^ g * a) with (2 * (c / 2 + 2 ^ g * a) + c mod 2) by lia.
    rewrite count_ones_bit by (try lia; pose proof (Z.pow_nonneg 2 g); nia).
    rewrite IH by assumption.
    assert (ones c = ones (c / 2) + c mod 2) as E.
    { rewrite Ec at 1. apply count_ones_bit; lia. }
    lia.
Qed.

Lemma count_ones_mod x t :
  0 <= x -> 0 <= t -> ones x = ones (x mod 2 ^ t) + ones (x / 2 ^ t).
Proof.
  intros Hx Ht. assert (0 < 2 ^ t) as Hp by (apply Z.pow_pos_nonneg; lia).
  rewrite <- count_ones_concat with (g := t).
  - rewrite Z.add_comm, <- Z.div_mod by lia. reflexivity.
  - exact Ht.
  - apply Z.mod_pos_bound; lia.
  - apply Z.div_pos; lia.
Qed.

Lemma count_ones_pow2 k a : 0 <= k -> 0 <= a -> ones (2 ^ k * a) = ones a.
Proof.
  intros Hk Ha. assert (0 < 2 ^ k) as Hp by (apply Z.pow_pos_nonneg; lia).
  pose proof (count_ones_concat k Hk 0 a) as H.
  rewrite Z.add_0_l in H. rewrite H by lia. reflexivity.
Qed.

Lemma count_ones_lt g : 0 <= g -> forall x, 0 <= x < 2 ^ g -> ones x <= g.
Proof.
  revert g. apply (natlike_ind (fun g => forall x, 0 <= x < 2 ^ g -> ones x <= g)).
  - intros x Hx. change (2 ^ 0) with 1 in Hx. assert (x = 0) as -> by lia. cbn. lia.
  - intros g Hg IH x Hx. rewrite Z.pow_succ_r in Hx by lia.
    destruct (count_split2 x) as [Ex Hx2].
    assert (0 <= x / 2 < 2 ^ g) as Hx'.
    { split; [apply Z.div_pos; lia|]. apply Z.div_lt_upper_bound; lia. }
    rewrite Ex. rewrite count_ones_bit by lia. specialize (IH _ Hx'). lia.
Qed.

Lemma count_ones_full g : 0 <= g -> ones (2 ^ g - 1) = g.
Proof.
  revert g. apply (natlike_ind (fun g => ones (2 ^ g - 1) = g)).
  - reflexivity.
  - intros g Hg IH. assert (0 < 2 ^ g) as Hp by (apply Z.pow_pos_nonneg; lia).
    rewrite Z.pow_succ_r by lia.
    replace (2 * 2 ^ g - 1) with (2 * (2 ^ g - 1) + 1) by ring.
    rewrite count_ones_odd by lia. lia.
Qed.

Lemma count_pi_nonneg t W : 0 <= pi_t t W.
Proof.
  unfold pi_t. destruct (t <=? 0); [lia|apply count_ones_nonneg].
Qed.

Lemma count_pi_low t W : t <= 0 -> pi_t t W = 0.
Proof.
  intros H. unfold pi_t. apply Z.leb_le in H. rewrite H. reflexivity.
Qed.

Lemma count_pi_eq t W : 0 <= t -> pi_t t W = ones (W mod 2 ^ t).
Proof.
  intros H. unfold pi_t. destruct (Z.leb_spec t 0); [|reflexivity].
  assert (t = 0) as -> by lia. change (2 ^ 0) with 1. rewrite Z.mod_1_r. reflexivity.
Qed.

Lemma count_pi_add t A B : pi_t t (A + B) <= pi_t t A + pi_t t B.
Proof.
  destruct (Z.le_gt_cases t 0) as [H|H].
  - rewrite !count_pi_low by lia. lia.
  - assert (0 < 2 ^ t) as Hp by (apply Z.pow_pos_nonneg; lia).
    rewrite !count_pi_eq by lia.
    pose proof (Z.mod_pos_bound A (2 ^ t) Hp) as HA.
    pose proof (Z.mod_pos_bound B (2 ^ t) Hp) as HB.
    rewrite Z.add_mod by lia.
    set (a := A mod 2 ^ t) in *. set (b := B mod 2 ^ t) in *.
    pose proof (count_ones_mod (a + b) t) as E.
    pose proof (count_ones_add a b) as S.
    pose proof (count_ones_nonneg ((a + b) / 2 ^ t)) as N.
    lia.
Qed.

Lemma count_pi_split v h W :
  0 <= v -> 0 <= h -> pi_t (v + h) W = pi_t v W + pi_t h (W / 2 ^ v).
Proof.
  intros Hv Hh. rewrite !count_pi_eq by lia.
  assert (0 < 2 ^ v) as Pv by (apply Z.pow_pos_nonneg; lia).
  assert (0 < 2 ^ h) as Ph by (apply Z.pow_pos_nonneg; lia).
  rewrite Z.pow_add_r by lia. rewrite Z.rem_mul_r by lia.
  apply count_ones_concat.
  - exact Hv.
  - apply Z.mod_pos_bound; lia.
  - apply Z.mod_pos_bound; lia.
Qed.

Lemma count_pi_mono t u W : t <= u -> pi_t t W <= pi_t u W.
Proof.
  intros H. destruct (Z.le_gt_cases t 0) as [H0|H0].
  - rewrite (count_pi_low t) by lia. apply count_pi_nonneg.
  - replace u with (t + (u - t)) by ring. rewrite count_pi_split by lia.
    pose proof (count_pi_nonneg (u - t) (W / 2 ^ t)). lia.
Qed.

Lemma count_pi_ones t W : 0 <= W -> pi_t t W <= ones W.
Proof.
  intros HW. destruct (Z.le_gt_cases t 0) as [H|H].
  - rewrite count_pi_low by lia. apply count_ones_nonneg.
  - rewrite count_pi_eq by lia. rewrite (count_ones_mod W t) by lia.
    pose proof (count_ones_nonneg (W / 2 ^ t)). lia.
Qed.

Lemma count_pi_le t W : 0 <= t -> pi_t t W <= t.
Proof.
  intros H. rewrite count_pi_eq by lia. apply count_ones_lt; [exact H|].
  apply Z.mod_pos_bound. apply Z.pow_pos_nonneg; lia.
Qed.

Lemma count_pi_periodic t A H : (2 ^ t | H) -> pi_t t (A + H) = pi_t t A.
Proof.
  intros [k ->]. destruct (Z.le_gt_cases t 0) as [H0|H0].
  - rewrite !count_pi_low by lia. reflexivity.
  - assert (0 < 2 ^ t) by (apply Z.pow_pos_nonneg; lia).
    rewrite !count_pi_eq by lia. rewrite Z.mod_add by lia. reflexivity.
Qed.

Lemma count_pi_shift t k W : 0 <= k -> pi_t t (2 ^ k * W) = pi_t (t - k) W.
Proof.
  intros Hk. assert (0 < 2 ^ k) as Pk by (apply Z.pow_pos_nonneg; lia).
  assert (pi_t k (2 ^ k * W) = 0) as E0.
  { rewrite count_pi_eq by lia. rewrite Z.mul_comm, Z.mod_mul by lia. reflexivity. }
  destruct (Z.le_gt_cases t k) as [H|H].
  - rewrite (count_pi_low (t - k)) by lia.
    pose proof (count_pi_mono t k (2 ^ k * W) H).
    pose proof (count_pi_nonneg t (2 ^ k * W)). lia.
  - replace t with (k + (t - k)) at 1 by ring.
    rewrite count_pi_split by lia. rewrite E0, Z.add_0_l.
    rewrite Z.mul_comm, Z.div_mul by lia. reflexivity.
Qed.

Lemma count_pi_mod t m W : t <= m -> 0 <= m -> pi_t t (W mod 2 ^ m) = pi_t t W.
Proof.
  intros Htm Hm. destruct (Z.le_gt_cases t 0) as [H|H].
  - rewrite !count_pi_low by lia. reflexivity.
  - assert (0 < 2 ^ m) as Pm by (apply Z.pow_pos_nonneg; lia).
    rewrite (Z.div_mod W (2 ^ m)) at 2 by lia.
    rewrite Z.add_comm. symmetry. apply count_pi_periodic.
    apply Z.divide_mul_l. exists (2 ^ (m - t)).
    rewrite <- Z.pow_add_r by lia. f_equal. lia.
Qed.

Lemma count_pi_neg1 h : 0 <= h -> pi_t h (-1) = h.
Proof.
  intros H. assert (0 < 2 ^ h) by (apply Z.pow_pos_nonneg; lia).
  rewrite count_pi_eq by lia.
  replace ((-1) mod 2 ^ h) with (2 ^ h - 1).
  - apply count_ones_full. exact H.
  - apply Z.mod_unique with (-1); lia.
Qed.

Lemma count_runs_nonneg x : 0 <= runs x.
Proof. apply count_ones_nonneg. Qed.

Lemma count_runs_even a : 0 <= a -> runs (2 * a) = runs a.
Proof.
  destruct a as [|p|p]; intros H; [reflexivity| |lia].
  unfold runs. cbn [Z.mul Pos.mul Z.ldiff Pos.ldiff].
  destruct (Pos.ldiff p p~0); reflexivity.
Qed.

Lemma count_ones_Ndouble x : ones (Z.of_N (Pos.Ndouble x)) = ones (Z.of_N x).
Proof. destruct x; reflexivity. Qed.

Lemma count_ones_Nsucc x : ones (Z.of_N (Pos.Nsucc_double x)) = 1 + ones (Z.of_N x).
Proof. destruct x; reflexivity. Qed.

Lemma count_runs_odd a :
  0 <= a -> runs (2 * a + 1) = runs a + (if Z.even a then 1 else 0).
Proof.
  destruct a as [|p|p]; intros H; [reflexivity| |lia].
  unfold runs.
  change (2 * (2 * Z.pos p + 1)) with (Z.pos p~1~0).
  change (2 * Z.pos p + 1) with (Z.pos p~1).
  change (2 * Z.pos p) with (Z.pos p~0).
  change (Z.ldiff (Z.pos p~1) (Z.pos p~1~0))
    with (Z.of_N (Pos.Nsucc_double (Pos.ldiff p p~1))).
  change (Z.ldiff (Z.pos p) (Z.pos p~0)) with (Z.of_N (Pos.ldiff p p~0)).
  rewrite count_ones_Nsucc.
  destruct p as [q|q|].
  - change (Pos.ldiff q~1 q~1~1) with (Pos.Ndouble (Pos.ldiff q q~1)).
    change (Pos.ldiff q~1 q~1~0) with (Pos.Nsucc_double (Pos.ldiff q q~1)).
    change (Z.even (Z.pos q~1)) with false.
    rewrite count_ones_Ndouble, count_ones_Nsucc. lia.
  - change (Pos.ldiff q~0 q~0~1) with (Pos.Ndouble (Pos.ldiff q q~0)).
    change (Pos.ldiff q~0 q~0~0) with (Pos.Ndouble (Pos.ldiff q q~0)).
    change (Z.even (Z.pos q~0)) with true.
    rewrite count_ones_Ndouble. lia.
  - reflexivity.
Qed.

Lemma count_even_double b : Z.even (2 * b) = true.
Proof. rewrite Z.even_mul. reflexivity. Qed.

Lemma count_even_succ_double b : Z.even (2 * b + 1) = false.
Proof. rewrite Z.even_add, count_even_double. reflexivity. Qed.

Lemma count_runs_add1 a : 0 <= a -> runs (a + 1) <= runs a + (if Z.even a then 1 else 0).
Proof.
  revert a.
  apply (count_bin_ind (fun a => runs (a + 1) <= runs a + (if Z.even a then 1 else 0))).
  - cbn. lia.
  - intros b Hb _. rewrite count_even_double, count_runs_odd, count_runs_even by lia.
    destruct (Z.even b); lia.
  - intros b Hb IH. rewrite count_even_succ_double.
    replace (2 * b + 1 + 1) with (2 * (b + 1)) by ring.
    rewrite count_runs_even, count_runs_odd by lia. lia.
Qed.

Lemma count_runs_sub1 a : 0 <= a -> 1 <= a -> runs (a - 1) <= runs a + (if Z.even a then 1 else 0).
Proof.
  revert a.
  apply (count_bin_ind (fun a => 1 <= a ->
    runs (a - 1) <= runs a + (if Z.even a then 1 else 0))).
  - lia.
  - intros b Hb IH H. rewrite count_even_double.
    replace (2 * b - 1) with (2 * (b - 1) + 1) by ring.
    rewrite count_runs_odd, count_runs_even by lia.
    rewrite Z.even_sub. specialize (IH ltac:(lia)).
    destruct (Z.even b); cbn in *; lia.
  - intros b Hb _ _. rewrite count_even_succ_double.
    replace (2 * b + 1 - 1) with (2 * b) by ring.
    rewrite count_runs_even, count_runs_odd by lia. destruct (Z.even b); lia.
Qed.

Lemma count_runs_pow k :
  0 <= k -> forall a, 0 <= a ->
  runs (a + 2 ^ k) <= runs a + 1 /\ (2 ^ k <= a -> runs (a - 2 ^ k) <= runs a + 1).
Proof.
  revert k. apply (natlike_ind (fun k => forall a, 0 <= a ->
    runs (a + 2 ^ k) <= runs a + 1 /\ (2 ^ k <= a -> runs (a - 2 ^ k) <= runs a + 1))).
  - intros a Ha. change (2 ^ 0) with 1. split.
    + pose proof (count_runs_add1 a Ha). destruct (Z.even a); lia.
    + intros H. pose proof (count_runs_sub1 a Ha H). destruct (Z.even a); lia.
  - intros k Hk IH a Ha. assert (0 < 2 ^ k) as Pk by (apply Z.pow_pos_nonneg; lia).
    rewrite Z.pow_succ_r by lia.
    destruct (count_split2 a) as [Ea Ha2].
    assert (0 <= a / 2) as Hb by (apply Z.div_pos; lia).
    set (b := a / 2) in *.
    destruct (IH b Hb) as [IHa IHs].
    assert (k = 0 \/ 0 < k) as Hk0 by lia.
    assert (0 < k -> Z.even (2 ^ k) = true) as Ev.
    { intros H. rewrite Z.even_pow by lia. reflexivity. }
    assert (a mod 2 = 0 \/ a mod 2 = 1) as [E|E] by lia; rewrite E in Ea.
    + rewrite Z.add_0_r in Ea. rewrite Ea. split.
      * replace (2 * b + 2 * 2 ^ k) with (2 * (b + 2 ^ k)) by ring.
        rewrite !count_runs_even by lia. exact IHa.
      * intros H. replace (2 * b - 2 * 2 ^ k) with (2 * (b - 2 ^ k)) by ring.
        rewrite !count_runs_even by lia. apply IHs. lia.
    + rewrite Ea. split.
      * replace (2 * b + 1 + 2 * 2 ^ k) with (2 * (b + 2 ^ k) + 1) by ring.
        rewrite !count_runs_odd by lia.
        destruct Hk0 as [->|Hk0].
        -- change (2 ^ 0) with 1. pose proof (count_runs_add1 b Hb).
           rewrite Z.even_add. destruct (Z.even b); cbn in *; lia.
        -- rewrite Z.even_add, (Ev Hk0). destruct (Z.even b); cbn in *; lia.
      * intros H. replace (2 * b + 1 - 2 * 2 ^ k) with (2 * (b - 2 ^ k) + 1) by ring.
        rewrite !count_runs_odd by lia.
        assert (2 ^ k <= b) as Hle by lia. specialize (IHs Hle).
        destruct Hk0 as [->|Hk0].
        -- change (2 ^ 0) with 1 in *. pose proof (count_runs_sub1 b Hb Hle).
           rewrite Z.even_sub. destruct (Z.even b); cbn in *; lia.
        -- rewrite Z.even_sub, (Ev Hk0). destruct (Z.even b); cbn in *; lia.
Qed.

Lemma count_runs_step a k :
  0 <= a -> 0 <= k ->
  runs (a + 2 ^ k) <= runs a + 1 /\
  (2 ^ k <= a -> runs (a - 2 ^ k) <= runs a + 1).
Proof.
  intros Ha Hk. exact (count_runs_pow k Hk a Ha).
Qed.

Lemma count_sum_app l1 l2 : terms_sum (l1 ++ l2) = terms_sum l1 + terms_sum l2.
Proof.
  induction l1 as [|t l1 IH]; [reflexivity|].
  cbn [app terms_sum fold_right]. unfold terms_sum in IH. rewrite IH.
  unfold terms_sum. ring.
Qed.

Lemma count_sum_cons t l : terms_sum (t :: l) = term_val t + terms_sum l.
Proof. reflexivity. Qed.

Lemma count_sum_filter f l :
  terms_sum l = terms_sum (filter f l) + terms_sum (filter (fun t => negb (f t)) l).
Proof.
  induction l as [|t l IH]; [reflexivity|].
  cbn [filter]. destruct (f t); cbn [negb]; rewrite !count_sum_cons, IH; ring.
Qed.

Lemma count_len_filter (f : term -> bool) l :
  (length (filter f l) + length (filter (fun t => negb (f t)) l))%nat = length l.
Proof.
  induction l as [|t l IH]; [reflexivity|].
  cbn [filter]. destruct (f t); cbn [negb length]; lia.
Qed.

Lemma count_Forall_filter (P : term -> Prop) f l : Forall P l -> Forall P (filter f l).
Proof.
  rewrite !Forall_forall. intros H x Hx. apply filter_In in Hx. apply H, Hx.
Qed.

Lemma count_runs_adds l a :
  Forall (fun t => fst t = true /\ 0 <= snd t) l -> 0 <= a ->
  0 <= a + terms_sum l /\ runs (a + terms_sum l) <= runs a + Z.of_nat (length l).
Proof.
  intros H Ha. induction H as [|[sg e] l [Hs He] Hl IH].
  - cbn. rewrite Z.add_0_r. lia.
  - cbn [fst snd] in *. subst sg. destruct IH as [IH1 IH2].
    rewrite count_sum_cons. unfold term_val. cbn [fst snd length].
    assert (0 < 2 ^ e) by (apply Z.pow_pos_nonneg; lia).
    replace (a + (2 ^ e + terms_sum l)) with (a + terms_sum l + 2 ^ e) by ring.
    destruct (count_runs_step (a + terms_sum l) e IH1 He) as [R _]. lia.
Qed.

Lemma count_sum_nonpos l :
  Forall (fun t => fst t = false /\ 0 <= snd t) l -> terms_sum l <= 0.
Proof.
  intros H. induction H as [|[sg e] l [Hs He] Hl IH]; [cbn; lia|].
  cbn [fst snd] in *. subst sg. rewrite count_sum_cons. unfold term_val. cbn [fst snd].
  assert (0 < 2 ^ e) by (apply Z.pow_pos_nonneg; lia). lia.
Qed.

Lemma count_runs_subs l a :
  Forall (fun t => fst t = false /\ 0 <= snd t) l -> 0 <= a + terms_sum l ->
  runs (a + terms_sum l) <= runs a + Z.of_nat (length l).
Proof.
  intros H. revert a. induction H as [|[sg e] l [Hs He] Hl IH]; intros a Ha.
  - cbn. rewrite Z.add_0_r. lia.
  - cbn [fst snd] in *. subst sg.
    rewrite count_sum_cons in *. unfold term_val in *. cbn [fst snd length] in *.
    pose proof (count_sum_nonpos l Hl).
    assert (0 < 2 ^ e) by (apply Z.pow_pos_nonneg; lia).
    replace (a + (- 2 ^ e + terms_sum l)) with (a - 2 ^ e + terms_sum l) in * by ring.
    specialize (IH (a - 2 ^ e) Ha).
    assert (0 <= a) as Ha0 by lia.
    destruct (count_runs_step a e Ha0 He) as [_ R]. specialize (R ltac:(lia)). lia.
Qed.

Lemma count_runs_omega x n :
  0 <= x -> omega_le x n -> runs x <= Z.of_nat n.
Proof.
  intros Hx (l & Hn & Hok & <-).
  set (P := filter (A := term) fst l).
  set (N := filter (A := term) (fun t => negb (fst t)) l).
  assert (terms_sum l = terms_sum P + terms_sum N) as E by exact (count_sum_filter fst l).
  assert (length P + length N = length l)%nat as L by exact (count_len_filter fst l).
  assert (Forall (fun t => fst t = true /\ 0 <= snd t) P) as HP.
  { apply Forall_forall. intros t Ht. apply filter_In in Ht. destruct Ht as [Ht Hf].
    split; [exact Hf|]. unfold terms_ok in Hok. rewrite Forall_forall in Hok. auto. }
  assert (Forall (fun t => fst t = false /\ 0 <= snd t) N) as HN.
  { apply Forall_forall. intros t Ht. apply filter_In in Ht. destruct Ht as [Ht Hf].
    split; [apply negb_true_iff; exact Hf|].
    unfold terms_ok in Hok. rewrite Forall_forall in Hok. auto. }
  destruct (count_runs_adds P 0 HP (Z.le_refl 0)) as [A1 A2].
  rewrite Z.add_0_l in A1, A2. change (runs 0) with 0 in A2.
  rewrite E. pose proof (count_runs_subs N (terms_sum P) HN ltac:(lia)) as Q.
  unfold term in *. lia.
Qed.

Lemma count_omega_weaken x a b : omega_le x a -> (a <= b)%nat -> omega_le x b.
Proof.
  intros (l & H1 & H2 & H3) H. exists l. split; [lia|split; assumption].
Qed.

Lemma count_omega_0 n : omega_le 0 n.
Proof.
  exists []. split; [cbn; lia|split; [constructor|reflexivity]].
Qed.

Lemma count_omega_add x y a b : omega_le x a -> omega_le y b -> omega_le (x + y) (a + b).
Proof.
  intros (l & H1 & H2 & H3) (m & G1 & G2 & G3). exists (l ++ m).
  split; [rewrite length_app; lia|]. split.
  - apply Forall_app. split; assumption.
  - rewrite count_sum_app, H3, G3. reflexivity.
Qed.

Lemma count_omega_opp x a : omega_le x a -> omega_le (- x) a.
Proof.
  intros (l & H1 & H2 & <-). exists (map (fun t => (negb (fst t), snd t)) l).
  split; [rewrite length_map; exact H1|]. split.
  - apply Forall_map. exact H2.
  - clear H1 H2. induction l as [|[sg e] l IH]; [reflexivity|].
    cbn [map]. rewrite !count_sum_cons, IH. unfold term_val. cbn [fst snd].
    destruct sg; cbn [negb]; ring.
Qed.

Lemma count_shift_ok k l :
  0 <= k -> terms_ok l -> terms_ok (shift_terms k l).
Proof.
  intros Hk H. apply Forall_map. eapply Forall_impl; [|exact H].
  intros t Ht. cbn [snd]. lia.
Qed.

Lemma count_shift_sum k l :
  0 <= k -> terms_ok l -> terms_sum (shift_terms k l) = terms_sum l * 2 ^ k.
Proof.
  intros Hk H. induction H as [|[sg e] l He Hl IH]; [reflexivity|].
  cbn [shift_terms map fst snd] in *. rewrite !count_sum_cons.
  unfold shift_terms in IH. rewrite IH. unfold term_val. cbn [fst snd] in *.
  rewrite Z.pow_add_r by lia. destruct sg; ring.
Qed.

Lemma count_omega_scale x a k : omega_le x a -> omega_le (x * 2 ^ k) a.
Proof.
  intros H. destruct (Z.le_gt_cases 0 k) as [Hk|Hk].
  - destruct H as (l & H1 & H2 & <-). exists (shift_terms k l).
    split; [unfold shift_terms; rewrite length_map; exact H1|]. split.
    + apply count_shift_ok; assumption.
    + apply count_shift_sum; assumption.
  - rewrite Z.pow_neg_r by lia. rewrite Z.mul_0_r. apply count_omega_0.
Qed.

Lemma count_omega_pow k : omega_le (2 ^ k) 1.
Proof.
  destruct (Z.le_gt_cases 0 k) as [Hk|Hk].
  - exists [(true, k)]. split; [cbn; lia|]. split.
    + constructor; [exact Hk|constructor].
    + cbn [terms_sum fold_right term_val fst snd]. unfold term_val. cbn [fst snd]. ring.
  - rewrite Z.pow_neg_r by lia. apply count_omega_0.
Qed.

Lemma count_ins k : forall l t,
  (length l <= k)%nat -> NoDup (map snd l) -> terms_ok l -> 0 <= snd t ->
  exists l', NoDup (map snd l') /\ terms_ok l' /\ (length l' <= S (length l))%nat /\
    terms_sum l' = term_val t + terms_sum l.
Proof.
  induction k as [|k IH]; intros l t Hk Hd Hok Ht.
  - destruct l; [|cbn in Hk; lia]. exists [t]. split.
    + cbn. constructor; [intros []|constructor].
    + split; [constructor; [exact Ht|constructor]|]. split; [cbn; lia|reflexivity].
  - destruct (in_dec Z.eq_dec (snd t) (map snd l)) as [I|I].
    + apply in_map_iff in I. destruct I as (u & Eu & Iu).
      apply in_split in Iu. destruct Iu as (l1 & l2 & ->).
      rewrite map_app in Hd. cbn [map] in Hd. apply NoDup_remove_1 in Hd.
      rewrite <- map_app in Hd.
      apply Forall_app in Hok. destruct Hok as [Ok1 Ok2].
      inversion Ok2 as [|? ? Ou Ok3]; subst.
      assert (terms_ok (l1 ++ l2)) as Ok by (apply Forall_app; split; assumption).
      assert (terms_sum (l1 ++ u :: l2) = term_val u + terms_sum (l1 ++ l2)) as ES.
      { rewrite !count_sum_app, count_sum_cons. ring. }
      rewrite length_app in *. cbn [length] in *.
      destruct (bool_dec (fst u) (fst t)) as [Es|Es].
      * destruct (IH (l1 ++ l2) (fst t, snd t + 1)) as (l' & A & B & C & D).
        { rewrite length_app. lia. }
        { exact Hd. }
        { exact Ok. }
        { cbn [snd]. lia. }
        exists l'. split; [exact A|]. split; [exact B|]. split.
        { rewrite length_app in C. lia. }
        rewrite D, ES.
        assert (term_val (fst t, snd t + 1) = term_val t + term_val u) as ->; [|ring].
        unfold term_val. cbn [fst snd]. rewrite Es, Eu.
        rewrite Z.pow_add_r by lia. destruct (fst t); ring.
      * exists (l1 ++ l2). split; [exact Hd|]. split; [exact Ok|]. split.
        { rewrite length_app. lia. }
        rewrite ES.
        assert (term_val t + term_val u = 0) as Z0.
        { unfold term_val. rewrite Eu. destruct (fst t), (fst u); try congruence; ring. }
        lia.
    + exists (t :: l). split.
      * cbn [map]. constructor; assumption.
      * split; [constructor; assumption|]. split; [cbn; lia|reflexivity].
Qed.

Lemma count_distinct x n :
  omega_le x n ->
  exists l, NoDup (map snd l) /\ terms_ok l /\ (length l <= n)%nat /\ terms_sum l = x.
Proof.
  intros (l & Hn & Hok & <-).
  assert (exists l', NoDup (map snd l') /\ terms_ok l' /\ (length l' <= length l)%nat /\
    terms_sum l' = terms_sum l) as (l' & A & B & C & D).
  { clear Hn. induction Hok as [|t l Ht Hl IH].
    - exists []. split; [constructor|].
      split; [constructor|]. split; [exact (le_n O)|reflexivity].
    - destruct IH as (l' & A & B & C & D).
      destruct (count_ins (length l') l' t (le_n _) A B Ht) as (l'' & A' & B' & C' & D').
      exists l''. split; [exact A'|]. split; [exact B'|].
      split; [unfold term in *; cbn [length]; lia|].
      rewrite D', D. reflexivity. }
  exists l'. split; [exact A|]. split; [exact B|].
  split; [unfold term in *; lia|exact D].
Qed.

Lemma count_NoDup_filter f (l : list term) :
  NoDup (map snd l) -> NoDup (map snd (filter f l)).
Proof.
  induction l as [|t l IH]; intros H; [constructor|].
  cbn [map] in H. inversion H as [|? ? Hn Hd]; subst.
  cbn [filter]. destruct (f t); [|apply IH; exact Hd].
  cbn [map]. constructor; [|apply IH; exact Hd].
  intros I. apply Hn. apply in_map_iff in I. destruct I as (u & Eu & Iu).
  apply filter_In in Iu. apply in_map_iff. exists u. split; [exact Eu|apply Iu].
Qed.

Lemma count_distinct_bound r :
  0 <= r -> forall l, NoDup (map snd l) -> Forall (fun t => 0 <= snd t < r) l ->
  - 2 ^ r < terms_sum l < 2 ^ r.
Proof.
  revert r. apply (natlike_ind (fun r => forall l, NoDup (map snd l) ->
    Forall (fun t => 0 <= snd t < r) l -> - 2 ^ r < terms_sum l < 2 ^ r)).
  - intros l _ H. destruct l as [|t l]; [cbn; lia|].
    inversion H; subst. lia.
  - intros r Hr IH l Hd Hf. assert (0 < 2 ^ r) as Pr by (apply Z.pow_pos_nonneg; lia).
    rewrite Z.pow_succ_r by lia.
    set (f := fun t : term => snd t =? r).
    rewrite (count_sum_filter f l).
    assert (- 2 ^ r < terms_sum (filter (fun t => negb (f t)) l) < 2 ^ r) as A.
    { apply IH; [apply count_NoDup_filter; exact Hd|].
      apply Forall_forall. intros t Ht. apply filter_In in Ht. destruct Ht as [Ht Hn].
      rewrite Forall_forall in Hf. specialize (Hf t Ht). unfold f in Hn.
      apply negb_true_iff, Z.eqb_neq in Hn. lia. }
    assert (- 2 ^ r <= terms_sum (filter f l) <= 2 ^ r) as B.
    { pose proof (count_NoDup_filter f l Hd) as D.
      assert (forall t, In t (filter f l) -> snd t = r) as E.
      { intros t Ht. apply filter_In in Ht. apply Z.eqb_eq, Ht. }
      destruct (filter f l) as [|a [|b m]].
      - cbn. lia.
      - rewrite count_sum_cons. unfold term_val. rewrite (E a (or_introl eq_refl)).
        cbn [terms_sum fold_right]. destruct (fst a); lia.
      - exfalso. cbn [map] in D. inversion D as [|? ? Hn _]; subst. apply Hn.
        left. rewrite (E a (or_introl eq_refl)). apply E. right. left. reflexivity. }
    lia.
Qed.

Lemma count_sum_high r l :
  Forall (fun t => r <= snd t) l -> 0 <= r ->
  terms_ok (shift_terms (- r) l) /\ terms_sum l = terms_sum (shift_terms (- r) l) * 2 ^ r.
Proof.
  intros H Hr.
  assert (terms_ok (shift_terms (- r) l)) as Ok.
  { apply Forall_map. eapply Forall_impl; [|exact H]. intros t Ht. cbn [snd]. lia. }
  split; [exact Ok|].
  rewrite <- count_shift_sum by assumption.
  f_equal. unfold shift_terms. rewrite map_map.
  rewrite <- (map_id l) at 1. apply map_ext. intros [sg e]. cbn [fst snd]. f_equal. ring.
Qed.

Lemma count_omega_split x n r :
  omega_le x n -> 0 <= r ->
  exists h, (h <= n)%nat /\ omega_le (x mod 2 ^ r) (h + 1) /\
    omega_le (x / 2 ^ r) (n - h + 1).
Proof.
  intros Hx Hr. assert (0 < 2 ^ r) as Pr by (apply Z.pow_pos_nonneg; lia).
  destruct (count_distinct x n Hx) as (l & Hd & Hok & Hn & E).
  set (f := fun t : term => snd t <? r).
  pose proof (count_sum_filter f l) as ES.
  pose proof (count_len_filter f l) as EL.
  set (lo := filter f l) in *. set (hi := filter (fun t => negb (f t)) l) in *.
  assert (- 2 ^ r < terms_sum lo < 2 ^ r) as B.
  { apply count_distinct_bound; [exact Hr|apply count_NoDup_filter; exact Hd|].
    apply Forall_forall. intros t Ht. apply filter_In in Ht. destruct Ht as [Ht Hf].
    unfold terms_ok in Hok. rewrite Forall_forall in Hok. specialize (Hok t Ht).
    apply Z.ltb_lt in Hf. lia. }
  destruct (count_sum_high r hi) as [Okh Eh]; [|exact Hr|].
  { apply Forall_forall. intros t Ht. apply filter_In in Ht. destruct Ht as [_ Hf].
    unfold f in Hf. apply negb_true_iff, Z.ltb_ge in Hf. exact Hf. }
  set (H := terms_sum (shift_terms (- r) hi)) in *.
  assert (omega_le (terms_sum lo) (length lo)) as Olo.
  { exists lo. split; [exact (le_n _)|].
    split; [apply count_Forall_filter; exact Hok|reflexivity]. }
  assert (omega_le H (n - length lo)) as Ohi.
  { exists (shift_terms (- r) hi). split.
    - unfold shift_terms. rewrite length_map. unfold term in *. lia.
    - split; [exact Okh|reflexivity]. }
  exists (length lo). split; [unfold term in *; lia|].
  destruct (Z.le_gt_cases 0 (terms_sum lo)) as [S|S].
  - assert (x mod 2 ^ r = terms_sum lo) as ->.
    { symmetry. apply Z.mod_unique with H; lia. }
    assert (x / 2 ^ r = H) as ->.
    { symmetry. apply Z.div_unique with (terms_sum lo); lia. }
    split; eapply count_omega_weaken; try eassumption; lia.
  - assert (x mod 2 ^ r = terms_sum lo + 2 ^ r) as ->.
    { symmetry. apply Z.mod_unique with (H - 1); lia. }
    assert (x / 2 ^ r = H + - (2 ^ 0)) as ->.
    { change (2 ^ 0) with 1. symmetry.
      apply Z.div_unique with (terms_sum lo + 2 ^ r); lia. }
    split; apply count_omega_add; try assumption.
    + apply count_omega_pow.
    + apply count_omega_opp, count_omega_pow.
Qed.

Lemma count_mod_double a g q :
  0 <= g <= 1 -> 1 <= q -> (2 * a + g) mod 2 ^ q = 2 * (a mod 2 ^ (q - 1)) + g.
Proof.
  intros Hg Hq. assert (0 < 2 ^ (q - 1)) as P by (apply Z.pow_pos_nonneg; lia).
  assert (2 ^ q = 2 * 2 ^ (q - 1)) as E.
  { rewrite <- Z.pow_succ_r by lia. f_equal. lia. }
  rewrite E. pose proof (Z.mod_pos_bound a (2 ^ (q - 1)) P).
  pose proof (Z.div_mod a (2 ^ (q - 1))).
  symmetry. apply Z.mod_unique with (a / 2 ^ (q - 1)); lia.
Qed.

Lemma count_mod_quad a g h q :
  0 <= g <= 1 -> 0 <= h <= 1 -> 2 <= q ->
  (2 * (2 * a + h) + g) mod 2 ^ q = 2 * (2 * (a mod 2 ^ (q - 2)) + h) + g.
Proof.
  intros Hg Hh Hq. rewrite count_mod_double by lia. rewrite count_mod_double by lia.
  replace (q - 1 - 1) with (q - 2) by ring. reflexivity.
Qed.

Lemma count_bit_double a g n :
  0 <= g <= 1 -> 0 <= n -> Z.testbit (2 * a + g) (n + 1) = Z.testbit a n.
Proof.
  intros Hg Hn. assert (g = Z.b2z (g =? 1)) as ->.
  { assert (g = 0 \/ g = 1) as [->| ->] by lia; reflexivity. }
  apply Z.testbit_succ_r. exact Hn.
Qed.

Definition count_seg_ok (l : list segment) : Prop := Forall (fun s => 2 <= fst s) l.

Lemma count_seg_len_nonneg l : count_seg_ok l -> 0 <= seg_len l.
Proof.
  intros H. induction H as [|[d c] l Hd Hl IH]; cbn [seg_len fst] in *; lia.
Qed.

Definition count_parse_prop (n : positive) : Prop :=
  forall z l u, parse_pos n z = Some (l, u) -> 0 <= z ->
    z + 2 <= seg_len l /\ count_seg_ok l /\
    Z.testbit (Z.pos n) (seg_len l - z - 1) = true /\
    Z.of_nat (length l) <= runs (Z.pos n mod 2 ^ (seg_len l - z)) /\
    ones (Z.pos n mod 2 ^ (seg_len l - z)) <= Z.of_nat (length l) + 1.

Lemma count_parse_leaf n z c :
  0 <= z -> Z.testbit (Z.pos n) 1 = true ->
  runs (Z.pos n mod 4) = 1 -> ones (Z.pos n mod 4) <= 2 ->
  z + 2 <= seg_len [(z + 2, c)] /\ count_seg_ok [(z + 2, c)] /\
  Z.testbit (Z.pos n) (seg_len [(z + 2, c)] - z - 1) = true /\
  Z.of_nat (length [(z + 2, c)]) <= runs (Z.pos n mod 2 ^ (seg_len [(z + 2, c)] - z)) /\
  ones (Z.pos n mod 2 ^ (seg_len [(z + 2, c)] - z)) <= Z.of_nat (length [(z + 2, c)]) + 1.
Proof.
  intros Hz Hb Hr Ho. cbn [seg_len length].
  replace (z + 2 + 0 - z) with 2 by ring. change (2 ^ 2) with 4. change (2 - 1) with 1.
  split; [lia|]. split; [constructor; [cbn [fst]; lia|constructor]|].
  split; [exact Hb|]. change (Z.of_nat 1) with 1. lia.
Qed.

Lemma count_parse_some_all n :
  count_parse_prop n /\ count_parse_prop (xO n) /\ count_parse_prop (xI n).
Proof.
  induction n as [m [IH [IHo IHi]]|m [IH [IHo IHi]]|].
  - split; [exact IHi|]. split; intros z l u H Hz; cbn [parse_pos] in H;
      injection H as <- <-; apply count_parse_leaf; try exact Hz; try reflexivity.
    + change (Z.pos m~1~0) with (2 * (2 * Z.pos m + 1) + 0).
      change 4 with (2 ^ 2). rewrite count_mod_quad by lia.
      change (2 ^ (2 - 2)) with 1. rewrite Z.mod_1_r. reflexivity.
    + change (Z.pos m~1~0) with (2 * (2 * Z.pos m + 1) + 0).
      change 4 with (2 ^ 2). rewrite count_mod_quad by lia.
      change (2 ^ (2 - 2)) with 1. rewrite Z.mod_1_r. cbn. lia.
    + change (Z.pos m~1~1) with (2 * (2 * Z.pos m + 1) + 1).
      change 4 with (2 ^ 2). rewrite count_mod_quad by lia.
      change (2 ^ (2 - 2)) with 1. rewrite Z.mod_1_r. reflexivity.
    + change (Z.pos m~1~1) with (2 * (2 * Z.pos m + 1) + 1).
      change 4 with (2 ^ 2). rewrite count_mod_quad by lia.
      change (2 ^ (2 - 2)) with 1. rewrite Z.mod_1_r. cbn. lia.
  - split; [exact IHo|]. split; intros z l u H Hz; cbn [parse_pos] in H.
    + destruct (IH (z + 2) l u H ltac:(lia)) as (A & B & C & D & E).
      set (q := seg_len l - z) in *.
      replace (seg_len l - (z + 2)) with (q - 2) in * by (unfold q; ring).
      assert (2 <= q - 2 + 2 /\ 2 <= q) as [_ Hq] by (unfold q; lia).
      change (Z.pos m~0~0) with (2 * (2 * Z.pos m)).
      rewrite <- (Z.add_0_r (2 * (2 * Z.pos m))), <- (Z.add_0_r (2 * Z.pos m)) at 1.
      assert ((2 * (2 * Z.pos m + 0) + 0) mod 2 ^ q = 2 * (2 * (Z.pos m mod 2 ^ (q - 2))))
        as EM.
      { rewrite count_mod_quad by lia. rewrite !Z.add_0_r. reflexivity. }
      assert (0 <= Z.pos m mod 2 ^ (q - 2)) as Hw.
      { apply Z.mod_pos_bound. apply Z.pow_pos_nonneg; lia. }
      split; [lia|]. split; [exact B|]. split.
      { replace (q - 1) with (q - 2 - 1 + 1 + 1) by ring.
        rewrite count_bit_double by (unfold q; lia).
        rewrite count_bit_double by (unfold q; lia). exact C. }
      rewrite !Z.add_0_r in *. 
      replace (2 * (2 * Z.pos m) mod 2 ^ q) with (2 * (2 * (Z.pos m mod 2 ^ (q - 2))))
        by (symmetry; exact EM).
      rewrite !count_runs_even, !count_ones_even by lia. split; assumption.
    + destruct (parse_pos m 0) as [[l0 u0]|] eqn:P; [|discriminate].
      injection H as <- <-.
      destruct (IH 0 l0 u0 P (Z.le_refl 0)) as (A & B & C & D & E).
      rewrite Z.sub_0_r in *. cbn [seg_len length].
      set (q := seg_len l0) in *.
      replace (z + 2 + q - z) with (q + 2) by ring.
      change (Z.pos m~0~1) with (2 * (2 * Z.pos m) + 1).
      assert ((2 * (2 * Z.pos m) + 1) mod 2 ^ (q + 2) = 2 * (2 * (Z.pos m mod 2 ^ q)) + 1)
        as EM.
      { pose proof (count_mod_quad (Z.pos m) 1 0 (q + 2)) as M.
        rewrite !Z.add_0_r in M. rewrite M by lia.
        replace (q + 2 - 2) with q by ring. reflexivity. }
      assert (0 <= Z.pos m mod 2 ^ q) as Hw.
      { apply Z.mod_pos_bound. apply Z.pow_pos_nonneg; lia. }
      split; [lia|]. split; [constructor; [cbn [fst]; lia|exact B]|]. split.
      { replace (q + 2 - 1) with (q - 1 + 1 + 1) by ring.
        rewrite count_bit_double by lia.
        rewrite <- (Z.add_0_r (2 * Z.pos m)). rewrite count_bit_double by lia. exact C. }
      rewrite EM.
      rewrite count_runs_odd, count_runs_even, count_even_double by lia.
      rewrite count_ones_odd, count_ones_even by lia. lia.
  - split; [intros z l u H; discriminate|].
    split; intros z l u H Hz; cbn [parse_pos] in H; injection H as <- <-;
      apply count_parse_leaf; try exact Hz; try reflexivity; cbn; lia.
Qed.

Lemma count_parse_none_all n :
  let P := fun p => forall z, parse_pos p z = None -> ones (Z.pos p) = runs (Z.pos p) in
  P n /\ P (xO n) /\ P (xI n).
Proof.
  intros P. unfold P. induction n as [m [IH [IHo IHi]]|m [IH [IHo IHi]]|].
  - split; [exact IHi|]. split; intros z H; discriminate.
  - split; [exact IHo|]. split; intros z H; cbn [parse_pos] in H.
    + change (Z.pos m~0~0) with (2 * (2 * Z.pos m)).
      rewrite !count_ones_even, !count_runs_even by lia. exact (IH _ H).
    + destruct (parse_pos m 0) as [[l0 u0]|] eqn:E; [discriminate|].
      change (Z.pos m~0~1) with (2 * (2 * Z.pos m) + 1).
      rewrite count_ones_odd, count_ones_even, count_runs_odd, count_runs_even,
        count_even_double by lia.
      rewrite (IH _ E). lia.
  - split; [reflexivity|]. split; intros z H; discriminate.
Qed.

Lemma count_read_segs_ok z : count_seg_ok (read_segs z).
Proof.
  unfold read_segs. destruct (parse (st_A z)) as [[l u]|] eqn:E; [|constructor].
  unfold parse in E. destruct (st_A z) as [|p|p]; try discriminate.
  destruct (count_parse_some_all p) as [H _].
  apply (H 0 l u E (Z.le_refl 0)).
Qed.

Lemma count_vsegs_ok z : count_seg_ok (vsegs z).
Proof.
  unfold vsegs. pose proof (count_read_segs_ok z) as H.
  destruct (st_aux z); [exact H|].
  destruct (read_segs z) as [|s l]; [constructor|]. inversion H; assumption.
Qed.

Lemma count_vsegs_len z : (length (vsegs z) <= length (read_segs z))%nat.
Proof.
  unfold vsegs. destruct (st_aux z); [lia|]. destruct (read_segs z); cbn; lia.
Qed.

Lemma count_start_pos z : start_ok z = true -> 0 < st_A z.
Proof.
  unfold start_ok, start_in_range. rewrite !andb_true_iff.
  intros [[[H _] _] _]. apply Z.ltb_lt. exact H.
Qed.

Lemma count_A_x z :
  start_ok z = true ->
  exists k, 0 <= k /\ st_A z = 2 ^ k * st_x z /\ 0 < st_x z /\
    st_r z = option_map (fun q => q - k) (st_q z).
Proof.
  intros H. pose proof (count_start_pos z H) as HA.
  destruct (st_aux z) eqn:Ea.
  - exists 0. unfold st_x, st_r. rewrite Ea. change (2 ^ 0) with 1.
    split; [lia|]. split; [lia|]. split; [exact HA|].
    destruct (st_q z); cbn [option_map]; [rewrite Z.sub_0_r|]; reflexivity.
  - destruct (coord_x_scale z Ea HA) as (E & _ & K).
    exists (st_K z - 1). split; [lia|]. split; [exact E|].
    assert (0 < 2 ^ (st_K z - 1)) by (apply Z.pow_pos_nonneg; lia).
    split; [nia|].
    unfold st_r. rewrite Ea. destruct (st_q z); cbn [option_map]; [f_equal; ring|reflexivity].
Qed.

Lemma count_read_x z r :
  start_ok z = true -> st_r z = Some r ->
  exists k u, parse (st_A z) = Some (read_segs z, u) /\ 0 <= k /\ rd_q z = r + k /\
    st_A z = 2 ^ k * st_x z /\ 1 <= r /\ 0 < st_x z /\
    st_A z mod 2 ^ rd_q z = 2 ^ k * (st_x z mod 2 ^ r) /\
    Z.testbit (st_x z) (r - 1) = true /\
    Z.of_nat (length (read_segs z)) <= runs (st_x z mod 2 ^ r) /\
    ones (st_x z mod 2 ^ r) <= Z.of_nat (length (read_segs z)) + 1.
Proof.
  intros H Hr. pose proof (count_start_pos z H) as HA.
  destruct (count_A_x z H) as (k & Hk & E & Hx & Er).
  rewrite Er in Hr. unfold st_q in Hr.
  destruct (parse (st_A z)) as [[l u]|] eqn:P; [|discriminate].
  cbn [option_map fst] in Hr. injection Hr as Hr.
  assert (read_segs z = l) as El by (unfold read_segs; rewrite P; reflexivity).
  unfold rd_q. rewrite El. exists k, u.
  unfold parse in P. destruct (st_A z) as [|p|p] eqn:EA; try discriminate.
  destruct (count_parse_some_all p) as [S _].
  destruct (S 0 l u P (Z.le_refl 0)) as (A & B & C & D & F).
  rewrite Z.sub_0_r in *.
  assert (seg_len l = r + k) as Eq by lia.
  assert (0 < 2 ^ k) as Pk by (apply Z.pow_pos_nonneg; lia).
  assert (1 <= r) as R1.
  { destruct (Z.le_gt_cases 1 r) as [R|R]; [exact R|exfalso].
    assert (0 < 2 ^ seg_len l) as Pq by (apply Z.pow_pos_nonneg; lia).
    assert (Z.pos p mod 2 ^ seg_len l = 0) as M.
    { apply Z.mod_divide; [lia|]. rewrite E.
      apply Z.divide_mul_l. exists (2 ^ (k - seg_len l)).
      rewrite <- Z.pow_add_r by lia. f_equal. lia. }
    rewrite M in D. change (runs 0) with 0 in D.
    destruct l; [cbn [seg_len] in A; lia|cbn [length] in D; lia]. }
  assert (0 < 2 ^ r) as Pr by (apply Z.pow_pos_nonneg; lia).
  assert (Z.pos p mod 2 ^ seg_len l = 2 ^ k * (st_x z mod 2 ^ r)) as M.
  { rewrite E, Eq, (Z.add_comm r k), Z.pow_add_r by lia.
    apply Z.mul_mod_distr_l; lia. }
  assert (0 <= st_x z mod 2 ^ r) as Hm by (apply Z.mod_pos_bound; lia).
  assert (forall j, 0 <= j -> forall y, 0 <= y -> runs (2 ^ j * y) = runs y) as RS.
  { apply (natlike_ind (fun j => forall y, 0 <= y -> runs (2 ^ j * y) = runs y)).
    - intros y _. change (2 ^ 0) with 1. rewrite Z.mul_1_l. reflexivity.
    - intros j Hj IH y Hy. rewrite Z.pow_succ_r, <- Z.mul_assoc by lia.
      rewrite count_runs_even by (pose proof (Z.pow_nonneg 2 j); nia).
      apply IH. exact Hy. }
  split; [reflexivity|]. split; [exact Hk|]. split; [exact Eq|].
  split; [exact E|]. split; [exact R1|]. split; [exact Hx|]. split; [exact M|].
  rewrite M in D, F. rewrite RS in D by assumption. rewrite count_ones_pow2 in F by assumption.
  split.
  { replace (r - 1) with (seg_len l - 1 - k) by lia.
    rewrite <- Z.mul_pow2_bits by exact Hk. rewrite Z.mul_comm, <- E. exact C. }
  split; assumption.
Qed.

Lemma count_51_read z r n :
  start_ok z = true -> st_r z = Some r -> omega_le (st_x z) n ->
  ones (st_x z mod 2 ^ r) <= Z.of_nat n + 2 /\
  Z.of_nat (length (read_segs z)) <= Z.of_nat n + 1.
Proof.
  intros H Hr Ho.
  destruct (count_read_x z r H Hr) as (k & u & _ & _ & _ & _ & R1 & Hx & _ & _ & L & O).
  destruct (count_omega_split (st_x z) n r Ho ltac:(lia)) as (h & Hh & Om & _).
  assert (0 <= st_x z mod 2 ^ r) as Hm.
  { apply Z.mod_pos_bound. apply Z.pow_pos_nonneg; lia. }
  pose proof (count_runs_omega _ _ Hm Om). lia.
Qed.

Lemma count_51_prefix z n t :
  start_ok z = true -> st_r z = None -> omega_le (st_x z) n -> 0 <= t ->
  ones (st_x z mod 2 ^ t) <= Z.of_nat n + 2.
Proof.
  intros H Hr Ho Ht. pose proof (count_start_pos z H) as HA.
  destruct (count_A_x z H) as (k & Hk & E & Hx & Er).
  rewrite Er in Hr. unfold st_q in Hr.
  destruct (parse (st_A z)) as [[l u]|] eqn:P; [discriminate|].
  unfold parse in P. destruct (st_A z) as [|p|p] eqn:EA; try discriminate; try lia.
  destruct (count_parse_none_all p) as [S _]. specialize (S 0 P).
  assert (forall j, 0 <= j -> forall y, 0 <= y -> runs (2 ^ j * y) = runs y) as RS.
  { apply (natlike_ind (fun j => forall y, 0 <= y -> runs (2 ^ j * y) = runs y)).
    - intros y _. change (2 ^ 0) with 1. rewrite Z.mul_1_l. reflexivity.
    - intros j Hj IH y Hy. rewrite Z.pow_succ_r, <- Z.mul_assoc by lia.
      rewrite count_runs_even by (pose proof (Z.pow_nonneg 2 j); nia).
      apply IH. exact Hy. }
  rewrite E in S. rewrite RS, count_ones_pow2 in S by lia.
  pose proof (count_runs_omega (st_x z) n ltac:(lia) Ho).
  pose proof (count_pi_ones t (st_x z) ltac:(lia)) as Q.
  rewrite count_pi_eq in Q by lia. lia.
Qed.

Lemma count_next_inv z z' :
  next z = Some z' ->
  start_ok z = true /\
  exists o, read z = Some o /\ next_raw z o = Some z' /\ start_in_range z' = true.
Proof.
  unfold next. destruct (start_ok z); [|discriminate].
  destruct (read z) as [o|]; [|discriminate].
  destruct (next_raw z o) as [w|] eqn:E; [|discriminate].
  destruct (start_in_range w) eqn:R; [|discriminate].
  intros H. injection H as <-. split; [reflexivity|]. exists o. auto.
Qed.

Lemma count_read_inv z o :
  read z = Some o ->
  res_D o = rd_D z /\ res_e o = rd_e z /\ res_q o = rd_q z /\ rd_q z < st_p z.
Proof.
  unfold read, rd_D, rd_e, rd_q, read_segs.
  destruct (parse (st_A z)) as [[l u]|]; [|discriminate].
  destruct (read_fits true (st_M z) 0 l && (seg_len l <? st_p z) && (0 <? u) &&
    (u <? 2 ^ (st_p z - seg_len l))) eqn:E; [|discriminate].
  intros H. injection H as <-. cbn [res_D res_e res_q].
  rewrite !andb_true_iff in E. destruct E as [[[_ E] _] _]. apply Z.ltb_lt in E. auto.
Qed.

Lemma count_ret_inv d v a z' : ret d v a = Some z' -> z' = ret_start d v a.
Proof.
  unfold ret.
  match goal with |- context [if ?c then _ else _] => destruct c end; [|discriminate].
  intros H. injection H as <-. reflexivity.
Qed.

Lemma count_ret_start_facts d v a :
  st_p (ret_start d v a) = st_M (ret_start d v a) - 1 /\
  st_aux (ret_start d v a) = false /\ st_h (ret_start d v a) <> mark_H.
Proof.
  unfold ret_start. cbn [st_p st_M st_aux st_h]. split; [reflexivity|].
  split; [reflexivity|]. destruct (ret_beta a =? 1); discriminate.
Qed.

Lemma count_raw_shape z o z' :
  next_raw z o = Some z' ->
  ((st_p z' = st_M z' - 1 /\ st_aux z' = false /\ st_h z' <> mark_H) \/
   ((st_p z' = st_M z' - 2 \/ st_p z' = st_M z' - 1) /\ st_aux z' = true /\
    st_h z' <> mark_blank)) /\
  (st_h z = mark_blank -> st_aux z' = true -> res_D o - 2 <= st_p z').
Proof.
  unfold next_raw. intros H.
  assert (forall d v a, ret d v a = Some z' ->
    st_p z' = st_M z' - 1 /\ st_aux z' = false /\ st_h z' <> mark_H) as R.
  { intros d v a E. apply count_ret_inv in E. subst z'. apply count_ret_start_facts. }
  destruct (st_h z) eqn:Eh.
  - set (Y := blank_Y (res_D o) (res_u o) (res_e o)) in *.
    set (f := Z.log2 Y) in *.
    destruct ((0 <? Y) && (res_u o <? 2 ^ f) && ((f =? res_D o - 2) || (f =? res_D o - 1)))
      eqn:C; [|discriminate].
    rewrite !andb_true_iff, orb_true_iff, !Z.eqb_eq in C. destruct C as [_ C].
    destruct (Z.even (res_e o)).
    + injection H as <-. cbn [st_p st_M st_aux st_h]. split.
      * right. split; [lia|]. split; [reflexivity|discriminate].
      * lia.
    + destruct (f =? res_D o - 1).
      * injection H as <-. cbn [st_p st_M st_aux st_h]. split.
        { right. split; [lia|]. split; [reflexivity|discriminate]. }
        lia.
      * apply R in H. split; [left; exact H|]. destruct H as (_ & -> & _). discriminate.
  - apply R in H. split; [left; exact H|]. discriminate.
  - destruct (2 ^ (st_p z - res_q o - 1) <? res_u o); [|discriminate].
    apply R in H. split; [left; exact H|]. discriminate.
Qed.

Lemma count_next_ok z z' : next z = Some z' -> start_ok z' = true.
Proof.
  intros H. destruct (count_next_inv z z' H) as (_ & o & _ & N & R).
  destruct (count_raw_shape z o z' N) as [S _].
  unfold start_ok. rewrite R. cbn [andb].
  destruct S as [(P & A & M)|(P & A & M)]; rewrite A.
  - rewrite P, Z.eqb_refl, orb_true_r. cbn [andb].
    destruct (st_h z'); [reflexivity|reflexivity|congruence].
  - apply andb_true_iff. split.
    + apply orb_true_iff. rewrite !Z.eqb_eq. exact P.
    + destruct (st_h z'); [congruence|reflexivity|reflexivity].
Qed.

Lemma count_next_facts z z' :
  next z = Some z' ->
  rd_q z < st_p z /\ st_M z - 2 <= st_p z <= st_M z - 1 /\
  (st_h z = mark_blank -> st_aux z' = true -> rd_D z - 2 <= st_p z').
Proof.
  intros H. destruct (count_next_inv z z' H) as (S & o & Rd & N & _).
  destruct (count_read_inv z o Rd) as (ED & _ & _ & Q).
  split; [exact Q|]. split.
  - unfold start_ok in S. rewrite !andb_true_iff, orb_true_iff, !Z.eqb_eq in S. lia.
  - destruct (count_raw_shape z o z' N) as [_ F]. rewrite ED in F. exact F.
Qed.

Lemma count_omega_seg_sum l :
  count_seg_ok l -> forall c, c = 1 \/ c = 3 ->
  exists y, seg_sum c l = 2 * y /\
    omega_le y (2 * length l + (if c =? 3 then 1 else 0)).
Proof.
  intros H. induction H as [|[d q] l Hd Hl IH]; intros c Hc.
  - exists 0. split; [reflexivity|apply count_omega_0].
  - destruct (IH 1 (or_introl eq_refl)) as (y & E & O).
    cbn [seg_sum]. set (P := 3 * seg_len ((d, q) :: l) / 2). set (k := seg_k (d, q)).
    assert (1 <= k) as K.
    { unfold k, seg_k. cbn [fst snd] in *. destruct q; lia. }
    assert (1 <= P) as P0.
    { unfold P. cbn [seg_len fst] in *. pose proof (count_seg_len_nonneg l Hl).
      Z.to_euclidean_division_equations. lia. }
    assert (2 ^ P * 2 ^ (k + 2) = 2 * 2 ^ (P + k + 1)) as E1.
    { rewrite <- Z.pow_add_r by lia. rewrite <- Z.pow_succ_r by lia. f_equal. lia. }
    assert (2 ^ P = 2 * 2 ^ (P - 1)) as E2.
    { rewrite <- Z.pow_succ_r by lia. f_equal. lia. }
    change (1 =? 3) with false in O. rewrite Nat.add_0_r in O. cbn [length].
    destruct Hc as [->| ->].
    + change (1 =? 3) with false.
      exists (2 ^ (P + k + 1) + - 2 ^ (P - 1) + y). split.
      * rewrite E. rewrite Z.mul_sub_distr_l, E1, Z.mul_1_r. rewrite E2 at 1. ring.
      * eapply count_omega_weaken.
        { apply count_omega_add; [apply count_omega_add|exact O].
          - apply count_omega_pow.
          - apply count_omega_opp, count_omega_pow. }
        lia.
    + change (3 =? 3) with true.
      exists (2 ^ (P + k + 1) + - 2 ^ P + - 2 ^ (P - 1) + y). split.
      * rewrite E, Z.mul_sub_distr_l, E1.
        replace (2 ^ P * 3) with (2 * 2 ^ P + 2 * 2 ^ (P - 1)) by (rewrite E2; ring).
        ring.
      * eapply count_omega_weaken.
        { apply count_omega_add; [apply count_omega_add; [apply count_omega_add|]|exact O].
          - apply count_omega_pow.
          - apply count_omega_opp, count_omega_pow.
          - apply count_omega_opp, count_omega_pow. }
        lia.
Qed.

Lemma count_22 z z' n :
  next z = Some z' -> omega_le (st_x z) n -> omega_le (st_x z') (2 * n + 16).
Proof.
  intros N Ho. destruct (count_next_inv z z' N) as (So & _).
  destruct (coord_r_pos z z' N) as (r & Er & R1 & _).
  destruct (count_read_x z r So Er) as (k & u & _ & _ & _ & _ & _ & Xp & _ & _ & Ls & _).
  destruct (count_omega_split (st_x z) n r Ho ltac:(lia)) as (h & Hh & Om & Ou).
  assert (0 <= st_x z mod 2 ^ r) as Hm.
  { apply Z.mod_pos_bound. apply Z.pow_pos_nonneg; lia. }
  pose proof (count_runs_omega _ _ Hm Om) as Rn.
  set (len := length (read_segs z)) in *.
  assert (len <= h + 1)%nat as Lh by lia.
  rewrite (coord_11_x z z' r N Er).
  destruct (count_omega_seg_sum (read_segs z) (count_read_segs_ok z) 3 (or_intror eq_refl))
    as (y & Ey & Oy).
  change (3 =? 3) with true in Oy. fold len in Oy.
  assert (rd_e z - rd_eta z = 2 * y) as ->.
  { rewrite <- Ey. unfold rd_e, rd_eta, read_e. ring. }
  assert (2 ^ st_j z' * (2 * y) / 2 = y * 2 ^ st_j z') as ->.
  { replace (2 ^ st_j z' * (2 * y)) with (y * 2 ^ st_j z' * 2) by ring.
    apply Z.div_mul. lia. }
  assert (omega_le (ret_delta z z') 2) as Od.
  { destruct (coord_eta z z' N) as [E _].
    assert (omega_le 3 2) as O3.
    { change 3 with (2 ^ 1 + 2 ^ 0). apply (count_omega_add _ _ 1 1); apply count_omega_pow. }
    assert (omega_le 1 2) as O1.
    { change 1 with (2 ^ 0). apply (count_omega_weaken _ 1); [apply count_omega_pow|lia]. }
    unfold ret_delta.
    destruct (st_h z); [destruct (st_aux z'); [|exact O1]| |];
      destruct E as [E|E]; rewrite E.
    - apply count_omega_0.
    - apply (count_omega_opp 1), O1.
    - exact O3.
    - apply (count_omega_opp 3), O3.
    - exact O3.
    - apply (count_omega_opp 3), O3. }
  assert (omega_le (top_plus z z') 2) as Op.
  { assert (forall j, omega_le (2 ^ j) 2) as O1.
    { intros j. apply (count_omega_weaken _ 1); [apply count_omega_pow|lia]. }
    unfold top_plus. destruct (st_h z); [destruct (st_aux z')| |]; try apply O1.
    destruct (Z.even (rd_e z)).
    - unfold Z.sub. apply (count_omega_add _ _ 1 1); [apply count_omega_pow|].
      apply count_omega_opp, count_omega_pow.
    - rewrite Z.sub_0_r. apply O1. }
  assert (omega_le (top_minus z) 2) as Om'.
  { unfold top_minus. destruct (st_h z).
    - apply count_omega_0.
    - assert (12 * 2 ^ rd_l z = 2 ^ rd_l z * 2 ^ 2 + 2 ^ rd_l z * 2 ^ 3) as ->.
      { change (2 ^ 2) with 4. change (2 ^ 3) with 8. ring. }
      apply (count_omega_add _ _ 1 1); apply count_omega_scale, count_omega_pow.
    - rewrite Z.mul_comm. change 4 with (2 ^ 2).
      apply (count_omega_weaken _ 1); [apply count_omega_scale, count_omega_pow|lia]. }
  rewrite (Z.mul_comm (2 ^ st_j z')). unfold ret_T, Z.sub.
  eapply count_omega_weaken.
  { apply count_omega_add; [apply count_omega_add; [apply count_omega_add|]|].
    - apply count_omega_scale. exact Ou.
    - exact Od.
    - apply count_omega_add; [exact Op|apply count_omega_opp; exact Om'].
    - apply count_omega_opp, count_omega_scale. exact Oy. }
  lia.
Qed.

Lemma count_step i :
  reading (S i) <> None ->
  next (rd i) = Some (rd (S i)) /\ reading i = Some (rd i) /\ reading (S i) = Some (rd (S i)).
Proof.
  intros H. destruct (coord_reading_prev i H) as (z & z' & A & B & C).
  unfold rd. rewrite A, B. auto.
Qed.

Lemma count_rd i : reading i <> None -> reading i = Some (rd i).
Proof.
  unfold rd. destruct (reading i); [reflexivity|congruence].
Qed.

Lemma count_from_S k :
  reading_from_first (S k) =
  match reading_from_first k with Some z => next z | None => None end.
Proof. reflexivity. Qed.

Lemma count_start_ok i : reading i <> None -> start_ok (rd i) = true.
Proof.
  intros H. pose proof (count_rd i H) as E. unfold reading in E.
  assert ((origin + i)%nat = S (79 + i)) as O by (unfold origin; lia).
  rewrite O, count_from_S in E.
  destruct (reading_from_first (79 + i)) as [w|]; [|discriminate].
  exact (count_next_ok _ _ E).
Qed.

Lemma count_r i :
  reading (S i) <> None -> st_r (rd i) = Some (rlen i) /\ 1 <= rlen i.
Proof.
  intros H. destruct (coord_C_step i H) as [A _].
  destruct (count_step i H) as (N & _ & _).
  destruct (coord_r_pos _ _ N) as (r & B & C & _).
  split; [exact A|]. rewrite A in B. injection B as <-. exact C.
Qed.

Lemma count_j z : st_j z = 0 \/ st_j z = 2.
Proof. unfold st_j. destruct (st_aux z); auto. Qed.

Lemma count_cpos_ge i : reading i <> None -> - Z.of_nat i <= cpos i.
Proof. intros H. apply coord_pos. exact H. Qed.

Lemma count_prev i : reading (S i) <> None -> reading i <> None.
Proof.
  intros H. destruct (count_step i H) as (_ & A & _). congruence.
Qed.

Lemma count_zsum_fold l x : fold_right Z.add 0 (l ++ [x]) = fold_right Z.add 0 l + x.
Proof.
  induction l as [|a l IH]; cbn [app fold_right]; [ring|]. rewrite IH. ring.
Qed.

Lemma count_cpos_0 : cpos 0 = 0.
Proof. reflexivity. Qed.

Lemma count_zsum_0 f : zsum f 0 = 0.
Proof. reflexivity. Qed.

Lemma count_zsum_S f n : zsum f (S n) = zsum f n + f n.
Proof.
  unfold zsum. rewrite seq_S, map_app. cbn [map Nat.add]. apply count_zsum_fold.
Qed.

Lemma count_zsum_le f g n :
  (forall l, (l < n)%nat -> f l <= g l) -> zsum f n <= zsum g n.
Proof.
  induction n as [|n IH]; intros H; [rewrite !count_zsum_0; lia|].
  rewrite !count_zsum_S. pose proof (H n (Nat.lt_succ_diag_r n)).
  assert (zsum f n <= zsum g n) by (apply IH; intros l Hl; apply H; lia). lia.
Qed.

Lemma count_zsum_mono f m n :
  (forall l, 0 <= f l) -> (m <= n)%nat -> zsum f m <= zsum f n.
Proof.
  intros Hf H. induction H as [|n H IH]; [lia|].
  rewrite count_zsum_S. specialize (Hf n). lia.
Qed.

Lemma count_zsum_scale c f n : zsum (fun l => c * f l) n = c * zsum f n.
Proof.
  induction n as [|n IH]; [rewrite !count_zsum_0; ring|]. rewrite !count_zsum_S, IH. ring.
Qed.

Lemma count_zsum_div k f i n :
  (i <= n)%nat -> (forall l, (i <= l < n)%nat -> (k | f l)) -> (k | zsum f n - zsum f i).
Proof.
  intros H. induction H as [|n H IH]; intros Hf.
  - rewrite Z.sub_diag. apply Z.divide_0_r.
  - rewrite count_zsum_S.
    replace (zsum f n + f n - zsum f i) with (zsum f n - zsum f i + f n) by ring.
    apply Z.divide_add_r.
    + apply IH. intros l Hl. apply Hf. lia.
    + apply Hf. lia.
Qed.

Lemma count_C_sum i :
  reading i <> None ->
  cpos i = zsum (fun l => rlen l - st_j (rd (S l))) i.
Proof.
  induction i as [|i IH]; intros H; [reflexivity|].
  rewrite count_zsum_S, <- IH by (apply count_prev; exact H).
  destruct (coord_C_step i H) as [_ E]. rewrite E. unfold bpos. ring.
Qed.

Lemma count_C_abs i :
  reading i <> None -> Z.abs (cpos i) <= zsum (fun l => rlen l + 2) i.
Proof.
  induction i as [|i IH]; intros H; [rewrite count_cpos_0, count_zsum_0; lia|].
  rewrite count_zsum_S. specialize (IH (count_prev i H)).
  destruct (coord_C_step i H) as [_ E]. destruct (count_r i H) as [_ R].
  rewrite E. unfold bpos. destruct (count_j (rd (S i))) as [J|J]; rewrite J; lia.
Qed.

Lemma count_bounded_le m n : (m <= n)%nat -> bounded n -> bounded m.
Proof. intros H B i Hi. apply B. lia. Qed.

Lemma count_reading i n : bounded n -> (i <= n)%nat -> reading i <> None.
Proof.
  intros B H. apply len_real. eapply count_bounded_le; eassumption.
Qed.

Lemma count_length n i :
  bounded n -> (i < n)%nat ->
  st_r (rd i) = Some (rlen i) /\ 1 <= rlen i /\
  rlen i * 1000000000000 <= Mz i /\ reading (S i) <> None.
Proof.
  intros B H. assert (reading (S i) <> None) as Rs by (apply (count_reading _ n); [exact B|lia]).
  destruct (count_r i Rs) as [A C]. split; [exact A|]. split; [exact C|].
  split; [|exact Rs].
  destruct (B i H) as (z & r & E & F & G).
  unfold rlen, Mz, rd in *. rewrite E in *. rewrite F.
  change (10 ^ 12) with 1000000000000 in G. exact G.
Qed.

Lemma count_M_big n : bounded n -> 10000000000000000000000000000000 < Mz n.
Proof.
  intros B. exact (len_M n B).
Qed.

Lemma count_M_mono i n : bounded n -> (i <= n)%nat -> Mz i <= Mz n.
Proof.
  intros B H. induction H as [|n H IH]; [lia|].
  assert (bounded n) as Bn by (eapply count_bounded_le; [|exact B]; lia).
  specialize (IH Bn). pose proof (len_21_step n B). pose proof (count_M_big n Bn). lia.
Qed.

Lemma count_C_small i :
  bounded i -> Z.abs (cpos i) * 10 ^ 11 <= Mz i.
Proof.
  intros B. change (10 ^ 11) with 100000000000.
  assert (zsum (fun l => rlen l + 2) i * 100000000000 <= Mz i) as S.
  { revert B. induction i as [|i IH]; intros B.
    - pose proof (count_M_big 0 B). rewrite count_zsum_0. lia.
    - assert (bounded i) as Bi by (eapply count_bounded_le; [|exact B]; lia).
      specialize (IH Bi). rewrite count_zsum_S.
      destruct (count_length (S i) i B (Nat.lt_succ_diag_r i)) as (_ & _ & L & _).
      pose proof (len_21_step i B). pose proof (count_M_big i Bi). lia. }
  pose proof (count_C_abs i (count_reading i i B (le_n i))). lia.
Qed.

Lemma count_plus_minus_low z z' :
  next z = Some z' ->
  0 < rd_l z /\
  Forall (fun t => rd_l z <= snd t) (plus_terms z z' ++ minus_terms z).
Proof.
  intros H. destruct (count_next_facts z z' H) as (Q & P & F).
  assert (0 <= rd_q z) as Q0 by (apply count_seg_len_nonneg, count_read_segs_ok).
  assert (rd_D z = st_M z + 3 * rd_q z / 2 + 1) as ED by reflexivity.
  assert (rd_l z = st_p z - rd_q z) as El by reflexivity.
  split; [lia|].
  assert (rd_l z <= rd_D z - 1 /\ rd_l z <= rd_D z + 1) as [D1 D2].
  { rewrite ED, El. Z.to_euclidean_division_equations. lia. }
  apply Forall_app. split.
  - unfold plus_terms. destruct (st_h z) eqn:Eh.
    + destruct (st_aux z') eqn:Ea.
      * specialize (F eq_refl eq_refl).
        constructor; [exact D1|]. destruct (Z.even (rd_e z)); constructor; [|constructor].
        cbn [snd]. rewrite ED, El in *. Z.to_euclidean_division_equations. lia.
      * constructor; [exact D2|constructor].
    + constructor; [exact D2|constructor].
    + constructor; [exact D2|constructor].
  - unfold minus_terms. destruct (st_h z); repeat constructor; cbn [snd]; lia.
Qed.

Lemma count_high_pos s i :
  bounded (S i) -> Z.of_nat i + 2 <= s ->
  Forall (fun t => Mz i < 5 * (snd t - s)) (high_terms s i).
Proof.
  intros B Hs. assert (bounded i) as Bi by (eapply count_bounded_le; [|exact B]; lia).
  destruct (count_length (S i) i B (Nat.lt_succ_diag_r i)) as (Er & R1 & RL & Rs).
  destruct (count_step i Rs) as (N & _ & _).
  destruct (count_plus_minus_low _ _ N) as [L0' F].
  destruct (count_next_facts _ _ N) as (Q & P & _).
  destruct (len_q i B) as (Lq & _ & _). fold (Mz i) in Lq, P.
  pose proof (count_C_small i Bi) as CS. change (10 ^ 11) with 100000000000 in CS.
  pose proof (count_M_big i Bi) as MB.
  destruct (coord_C_step i Rs) as [_ EC]. unfold bpos in EC.
  unfold high_terms. apply Forall_app. split.
  - apply Forall_map. eapply Forall_impl; [|exact F]. intros t Ht. cbn [snd].
    unfold rd_l in Ht. destruct (count_j (rd (S i))) as [J|J]; rewrite J in EC; lia.
  - unfold head_terms. destruct (st_aux (rd i)) eqn:Ea; [constructor|].
    destruct (len_K_range i Bi Ea) as (K1 & _ & _).
    assert (rd_q (rd i) = rlen i + Kz i - 1) as Eq.
    { unfold st_r, st_q in Er. rewrite Ea in Er. unfold rd_q, read_segs, Kz.
      destruct (parse (st_A (rd i))) as [[l u]|]; [|discriminate].
      cbn [option_map fst] in Er. injection Er as Er. lia. }
    unfold bpos. rewrite Eq.
    assert (Mz i < 5 * (cpos i + rlen i - 1 + 3 * (rlen i + Kz i - 1) / 2) /\
      0 <= Kz i + 2) as [A1 A2].
    { Z.to_euclidean_division_equations. lia. }
    repeat constructor; cbn [snd]; lia.
Qed.

Lemma count_sum_divide k l :
  0 <= k -> Forall (fun t => k <= snd t) l -> (2 ^ k | terms_sum l).
Proof.
  intros Hk H. induction H as [|[sg e] l He Hl IH]; [apply Z.divide_0_r|].
  rewrite count_sum_cons. apply Z.divide_add_r; [|exact IH].
  unfold term_val. cbn [fst snd] in *.
  assert ((2 ^ k | 2 ^ e)) as D.
  { exists (2 ^ (e - k)). rewrite <- Z.pow_add_r by lia. f_equal. lia. }
  destruct sg; [exact D|]. apply Z.divide_opp_r. exact D.
Qed.

Lemma count_bpos_ge i : reading (S i) <> None -> 1 - Z.of_nat i <= bpos i.
Proof.
  intros H. destruct (count_r i H) as [_ R].
  pose proof (count_cpos_ge i (count_prev i H)). unfold bpos. lia.
Qed.

Lemma count_high_sum s i :
  reading (S i) <> None -> Z.of_nat i + 2 <= s ->
  terms_ok (high_terms s i) /\ terms_sum (high_terms s i) = Gstar s i.
Proof.
  intros Rs Hs. destruct (count_step i Rs) as (N & _ & _).
  destruct (count_plus_minus_low _ _ N) as [L0' F].
  destruct (count_next_facts _ _ N) as (Q & P & _).
  pose proof (count_cpos_ge (S i) Rs) as CG.
  assert (0 <= s + cpos (S i)) as Sh by lia.
  assert (Forall (fun t => 0 <= snd t) (plus_terms (rd i) (rd (S i)) ++ minus_terms (rd i)))
    as F0.
  { eapply Forall_impl; [|exact F]. intros t Ht. cbn beta in Ht. lia. }
  assert (0 <= rd_q (rd i)) as Q0 by (apply count_seg_len_nonneg, count_read_segs_ok).
  assert (terms_sum (plus_terms (rd i) (rd (S i)) ++ minus_terms (rd i)) =
    top_plus (rd i) (rd (S i)) - top_minus (rd i)) as TS.
  { rewrite count_sum_app. unfold Z.sub. f_equal.
    - unfold plus_terms, top_plus. destruct (st_h (rd i));
        [destruct (st_aux (rd (S i))); [destruct (Z.even (rd_e (rd i)))|]| |];
        cbn [terms_sum fold_right]; unfold term_val; cbn [fst snd]; ring.
    - unfold minus_terms, top_minus. destruct (st_h (rd i)); [reflexivity| |];
        cbn [terms_sum fold_right]; unfold term_val; cbn [fst snd];
        rewrite !Z.pow_add_r by lia.
      + change (2 ^ 2) with 4. change (2 ^ 3) with 8. ring.
      + change (2 ^ 2) with 4. ring. }
  assert (terms_ok (head_terms s i) /\ terms_sum (head_terms s i) = - head_term s i)
    as [HO HS].
  { unfold head_terms. destruct (st_aux (rd i)) eqn:Ea.
    - unfold head_term. rewrite Ea. split; [constructor|reflexivity].
    - pose proof (coord_13 s i Rs Ea Hs) as C13. cbv zeta in C13.
      pose proof (count_bpos_ge i Rs) as BG.
      set (PP := bpos i - 1 + 3 * rd_q (rd i) / 2) in *.
      assert (0 <= s + PP) as P0.
      { unfold PP. Z.to_euclidean_division_equations. lia. }
      assert (1 <= Kz i) as K1.
      { unfold Kz. destruct (coord_x_scale (rd i) Ea) as (_ & _ & K).
        - apply count_start_pos, count_start_ok, count_prev, Rs.
        - exact K. }
      split.
      + repeat constructor; cbn [snd]; lia.
      + rewrite C13. fold (Kz i).
        replace (s + (PP + Kz i + 2)) with (s + PP + Kz i + 2) by ring.
        cbn [terms_sum fold_right]. unfold term_val. cbn [fst snd].
        rewrite (Z.pow_add_r 2 (s + PP) 1) by lia. change (2 ^ 1) with 2. ring. }
  split.
  - unfold high_terms. apply Forall_app. split; [|exact HO].
    apply count_shift_ok; assumption.
  - unfold high_terms. rewrite count_sum_app, count_shift_sum by assumption.
    rewrite TS, HS. unfold Gstar, Tplus, Tminus. ring.
Qed.

Lemma count_high_low s i l :
  bounded (S i) -> Z.of_nat i + 2 <= s -> (l <= i)%nat ->
  (2 ^ (s + bpos l) | Gstar s i).
Proof.
  intros B Hs Hl.
  destruct (count_length (S i) i B (Nat.lt_succ_diag_r i)) as (_ & _ & _ & Rs).
  destruct (count_length (S i) l B ltac:(lia)) as (_ & Rl & RL & Rsl).
  destruct (count_high_sum s i Rs Hs) as [_ <-].
  pose proof (count_bpos_ge l Rsl) as BG.
  apply count_sum_divide; [lia|].
  eapply Forall_impl; [|exact (count_high_pos s i B Hs)].
  intros t Ht. cbn beta in Ht.
  assert (bounded l) as Bl by (eapply count_bounded_le; [|exact B]; lia).
  assert (bounded i) as Bi by (eapply count_bounded_le; [|exact B]; lia).
  pose proof (count_C_small l Bl) as CS. change (10 ^ 11) with 100000000000 in CS.
  pose proof (count_M_mono l i Bi Hl). pose proof (count_M_big l Bl).
  unfold bpos. lia.
Qed.

Lemma count_vterms base c l :
  0 <= base -> c = 1 \/ c = 3 -> count_seg_ok l ->
  terms_ok (v_terms base c l) /\ terms_sum (v_terms base c l) = - seg_weight base c l.
Proof.
  intros Hb Hc H. revert c Hc. induction H as [|[d q] l Hd Hl IH]; intros c Hc.
  - split; [constructor|reflexivity].
  - destruct (IH 1 (or_introl eq_refl)) as [O S].
    cbn [v_terms seg_weight]. set (P := base + 3 * seg_len ((d, q) :: l) / 2).
    set (k := seg_k (d, q)).
    assert (1 <= k) as K.
    { unfold k, seg_k. cbn [fst snd] in *. destruct q; lia. }
    assert (0 <= P) as P0.
    { unfold P. cbn [seg_len fst] in *. pose proof (count_seg_len_nonneg l Hl).
      Z.to_euclidean_division_equations. lia. }
    assert (2 ^ (P + k + 2) = 2 ^ (k + 2) * 2 ^ P) as E.
    { rewrite <- Z.pow_add_r by lia. f_equal. ring. }
    destruct Hc as [->| ->]; cbn [Z.eqb Pos.eqb app]; split.
    + constructor; [cbn [snd]; lia|]. constructor; [exact P0|exact O].
    + rewrite !count_sum_cons, S. unfold term_val. cbn [fst snd]. rewrite E. ring.
    + constructor; [cbn [snd]; lia|]. constructor; [exact P0|].
      constructor; [cbn [snd]; lia|exact O].
    + rewrite !count_sum_cons, S. unfold term_val. cbn [fst snd]. rewrite E.
      rewrite (Z.pow_add_r 2 P 1) by lia. change (2 ^ 1) with 2. ring.
Qed.

Lemma count_vc z : vc z = 1 \/ vc z = 3.
Proof. unfold vc. destruct (st_aux z); auto. Qed.

Lemma count_vterms_sum s i :
  reading (S i) <> None -> Z.of_nat i + 2 <= s ->
  terms_ok (vterms_at s i) /\ terms_sum (vterms_at s i) = - Vt s i.
Proof.
  intros Rs Hs. pose proof (count_bpos_ge i Rs). unfold vterms_at, Vt.
  apply count_vterms; [lia|apply count_vc|apply count_vsegs_ok].
Qed.

Lemma count_23 s n i :
  bounded n -> (i < n)%nat -> Z.of_nat n + 2 <= s ->
  Wv s n i mod 2 ^ (s + bpos i) = Zs s i mod 2 ^ (s + bpos i) /\
  Wv s n (S i) =
    2 ^ (s + bpos i) * (Wv s n i / 2 ^ (s + bpos i))
    + dlt i * 2 ^ (s + cpos (S i)) - Vt s i.
Proof.
  intros B Hi Hs. destruct (count_length n i B Hi) as (_ & _ & _ & Rs).
  pose proof (count_bpos_ge i Rs) as BG.
  assert (0 < 2 ^ (s + bpos i)) as PM by (apply Z.pow_pos_nonneg; lia).
  assert ((2 ^ (s + bpos i) | zsum (Gstar s) n - zsum (Gstar s) i)) as D.
  { apply count_zsum_div; [lia|]. intros l Hl.
    apply count_high_low; [eapply count_bounded_le; [|exact B]; lia|lia|lia]. }
  destruct D as [d D].
  assert (Wv s n i = Zs s i + d * 2 ^ (s + bpos i)) as EW by (unfold Wv; lia).
  split.
  - rewrite EW. apply Z.mod_add. lia.
  - rewrite EW, Z.div_add by lia.
    pose proof (coord_11 s i Rs ltac:(lia)) as C.
    unfold Wv. rewrite count_zsum_S, C.
    rewrite Z.mul_add_distr_l, (Z.mul_comm (2 ^ (s + bpos i)) d), <- D. ring.
Qed.

Definition count_A (i : nat) : Z := 1020 * 2 ^ Z.max 0 (Z.of_nat i - 100).

Lemma count_A_ge i : 1020 <= count_A i.
Proof.
  unfold count_A. pose proof (Z.pow_pos_nonneg 2 (Z.max 0 (Z.of_nat i - 100))). lia.
Qed.

Lemma count_A_double i : (100 <= i)%nat -> count_A (S i) = 2 * count_A i.
Proof.
  intros H. unfold count_A.
  replace (Z.max 0 (Z.of_nat (S i) - 100)) with (Z.succ (Z.max 0 (Z.of_nat i - 100))) by lia.
  rewrite Z.pow_succ_r by lia. ring.
Qed.

Lemma count_A_low i : (i <= 100)%nat -> count_A i = 1020.
Proof.
  intros H. unfold count_A. replace (Z.max 0 (Z.of_nat i - 100)) with 0 by lia. reflexivity.
Qed.

Lemma count_omega_A i :
  bounded i -> omega_le (xz i) (Z.to_nat (count_A i - 20)).
Proof.
  induction i as [|i IH]; intros B.
  - rewrite count_A_low by lia.
    exact (init_omega 0 (rd 0) (Nat.le_0_l 100) (count_rd 0 (count_reading 0 0 B (le_n 0)))).
  - destruct (le_gt_dec (S i) 100) as [H|H].
    + rewrite count_A_low by exact H.
      exact (init_omega (S i) (rd (S i)) H
        (count_rd _ (count_reading (S i) (S i) B (le_n _)))).
    + assert (bounded i) as Bi by (eapply count_bounded_le; [|exact B]; lia).
      specialize (IH Bi).
      destruct (count_step i (count_reading (S i) (S i) B (le_n _))) as (N & _ & _).
      eapply count_omega_weaken; [exact (count_22 _ _ _ N IH)|].
      pose proof (count_A_double i ltac:(lia)). pose proof (count_A_ge i). lia.
Qed.

Lemma count_omega_x i :
  bounded i ->
  omega_le (xz i) (Z.to_nat (1020 * 2 ^ Z.max 0 (Z.of_nat i - 100) - 20)).
Proof.
  exact (count_omega_A i).
Qed.

Lemma count_zsum_A n :
  ((n <= 100)%nat -> zsum count_A (S n) = 1020 * (Z.of_nat n + 1)) /\
  ((100 <= n)%nat -> zsum count_A (S n) = 1020 * (99 + 2 * 2 ^ (Z.of_nat n - 100))).
Proof.
  induction n as [|n [IH1 IH2]].
  - split; [|lia]. intros _. reflexivity.
  - split; intros H.
    + rewrite count_zsum_S, IH1, count_A_low by lia. lia.
    + rewrite count_zsum_S. destruct (le_gt_dec 100 n) as [L|L].
      * rewrite IH2, count_A_double by exact L. unfold count_A.
        replace (Z.max 0 (Z.of_nat n - 100)) with (Z.of_nat n - 100) by lia.
        replace (Z.of_nat (S n) - 100) with (Z.succ (Z.of_nat n - 100)) by lia.
        rewrite Z.pow_succ_r by lia. ring.
      * assert (n = 99%nat) as -> by lia. rewrite IH1 by lia.
        rewrite count_A_low by lia. reflexivity.
Qed.

Lemma count_total n : zsum count_A (S n) * 100 < Bn n.
Proof.
  unfold Bn. change (10 ^ 8) with 100000000.
  destruct (count_zsum_A n) as [H1 H2].
  destruct (le_gt_dec n 100) as [L|L].
  - rewrite H1 by exact L.
    replace (Z.max 0 (Z.of_nat n - 100)) with 0 by lia. change (2 ^ 0) with 1. lia.
  - rewrite H2 by lia.
    replace (Z.max 0 (Z.of_nat n - 100)) with (Z.of_nat n - 100) by lia.
    assert (0 < 2 ^ (Z.of_nat n - 100)) by (apply Z.pow_pos_nonneg; lia). lia.
Qed.

Lemma count_omega_total n :
  zsum (fun i => 1020 * 2 ^ Z.max 0 (Z.of_nat i - 100)) (S n) * 100 < Bn n.
Proof.
  exact (count_total n).
Qed.

Lemma count_Bn_ge n : 100000000 <= Bn n.
Proof.
  unfold Bn. change (10 ^ 8) with 100000000.
  pose proof (Z.pow_pos_nonneg 2 (Z.max 0 (Z.of_nat n - 100))). lia.
Qed.

Lemma count_pos_terms p : forall sg k,
  0 <= k ->
  terms_ok (pos_terms sg p k) /\
  terms_sum (pos_terms sg p k) = (if sg then Z.pos p else - Z.pos p) * 2 ^ k /\
  Z.of_nat (length (pos_terms sg p k)) = ones (Z.pos p).
Proof.
  induction p as [p IH|p IH|]; intros sg k Hk; cbn [pos_terms].
  - destruct (IH sg (k + 1) ltac:(lia)) as (O & S & L). split; [constructor; assumption|].
    split.
    + rewrite count_sum_cons, S. unfold term_val. cbn [fst snd].
      rewrite Z.pow_add_r by lia. change (2 ^ 1) with 2.
      change (Z.pos p~1) with (2 * Z.pos p + 1). destruct sg; ring.
    + cbn [length]. rewrite Nat2Z.inj_succ, L.
      change (Z.pos p~1) with (2 * Z.pos p + 1). rewrite count_ones_odd; lia.
  - destruct (IH sg (k + 1) ltac:(lia)) as (O & S & L). split; [exact O|]. split.
    + rewrite S. rewrite Z.pow_add_r by lia. change (2 ^ 1) with 2.
      change (Z.pos p~0) with (2 * Z.pos p). destruct sg; ring.
    + rewrite L. reflexivity.
  - split; [constructor; [exact Hk|constructor]|]. split.
    + cbn [terms_sum fold_right]. unfold term_val. cbn [fst snd]. destruct sg; ring.
    + reflexivity.
Qed.

Lemma count_bin_terms sg a :
  terms_ok (bin_terms sg a) /\
  terms_sum (bin_terms sg a) = (if sg then Z.abs a else - Z.abs a) /\
  Z.of_nat (length (bin_terms sg a)) = ones (Z.abs a).
Proof.
  destruct a as [|p|p]; cbn [bin_terms Z.abs].
  - split; [constructor|]. split; [destruct sg; reflexivity|reflexivity].
  - destruct (count_pos_terms p sg 0 (Z.le_refl 0)) as (O & S & L).
    change (2 ^ 0) with 1 in S. rewrite Z.mul_1_r in S. auto.
  - destruct (count_pos_terms p sg 0 (Z.le_refl 0)) as (O & S & L).
    change (2 ^ 0) with 1 in S. rewrite Z.mul_1_r in S. auto.
Qed.

Lemma count_low_terms s i :
  reading (S i) <> None -> Z.of_nat i + 2 <= s ->
  terms_ok (low_terms s i) /\
  terms_sum (low_terms s i) =
    - (Zs s i mod 2 ^ (s + bpos i)) + dlt i * 2 ^ (s + cpos (S i)).
Proof.
  intros Rs Hs. pose proof (count_bpos_ge i Rs) as BG.
  pose proof (count_cpos_ge (S i) Rs) as CG.
  assert (0 <= Zs s i mod 2 ^ (s + bpos i)) as M.
  { apply Z.mod_pos_bound. apply Z.pow_pos_nonneg; lia. }
  unfold low_terms.
  destruct (count_bin_terms false (Zs s i mod 2 ^ (s + bpos i))) as (O1 & S1 & _).
  destruct (count_bin_terms (0 <=? dlt i) (dlt i)) as (O2 & S2 & _).
  split.
  - apply Forall_app. split; [exact O1|]. apply count_shift_ok; [lia|exact O2].
  - rewrite count_sum_app, count_shift_sum by (try assumption; lia).
    rewrite S1, S2, Z.abs_eq by exact M. f_equal. f_equal.
    destruct (Z.leb_spec 0 (dlt i)); lia.
Qed.

Lemma count_flat_sum (f : nat -> list term) g n :
  (forall l, (l < n)%nat -> terms_ok (f l) /\ terms_sum (f l) = g l) ->
  terms_ok (flat_map f (seq 0 n)) /\ terms_sum (flat_map f (seq 0 n)) = zsum g n.
Proof.
  induction n as [|n IH]; intros H.
  - split; [constructor|reflexivity].
  - rewrite seq_S, flat_map_app. cbn [flat_map Nat.add]. rewrite app_nil_r.
    destruct IH as [O S]; [intros l Hl; apply H; lia|].
    destruct (H n (Nat.lt_succ_diag_r n)) as [O' S']. split.
    + apply Forall_app. split; assumption.
    + rewrite count_sum_app, count_zsum_S, S, S'. reflexivity.
Qed.

Lemma count_W_sum s n i l0 :
  bounded n -> (i <= n)%nat -> Z.of_nat n + 2 <= s -> x0_rep l0 ->
  terms_ok (W_terms s n i l0) /\ terms_sum (W_terms s n i l0) = Wv s n i.
Proof.
  intros B Hi Hs (_ & F0 & S0).
  assert (terms_ok l0) as O0.
  { eapply Forall_impl; [|exact F0]. intros t Ht. apply Ht. }
  assert (0 <= s) as S0' by lia.
  destruct (count_flat_sum (high_terms s) (Gstar s) n) as [HO HS].
  { intros l Hl. destruct (count_length n l B Hl) as (_ & _ & _ & Rs).
    apply count_high_sum; [exact Rs|lia]. }
  destruct (count_flat_sum (step_terms s) (fun l => Wv s n (S l) - Wv s n l) i) as [TO TS].
  { intros l Hl. assert (l < n)%nat as Ln by lia.
    destruct (count_length n l B Ln) as (_ & _ & _ & Rs).
    assert (Z.of_nat l + 2 <= s) as Ls by lia.
    destruct (count_low_terms s l Rs Ls) as [LO LS].
    destruct (count_vterms_sum s l Rs Ls) as [VO VS].
    unfold step_terms. split; [apply Forall_app; split; assumption|].
    rewrite count_sum_app, LS, VS.
    pose proof (count_bpos_ge l Rs) as BG.
    assert (0 < 2 ^ (s + bpos l)) as P by (apply Z.pow_pos_nonneg; clear - BG Ls; lia).
    destruct (count_23 s n l B Ln Hs) as [M E]. rewrite E, <- M.
    rewrite (Z.mod_eq (Wv s n l) (2 ^ (s + bpos l))) by (apply Z.neq_sym, Z.lt_neq, P). ring. }
  assert (forall k, zsum (fun l => Wv s n (S l) - Wv s n l) k = Wv s n k - Wv s n 0) as Tel.
  { induction k as [|k IH].
    - rewrite count_zsum_0. ring.
    - rewrite count_zsum_S, IH. ring. }
  unfold W_terms, G_terms. split.
  - apply Forall_app. split; [|exact TO]. apply Forall_app. split; [|exact HO].
    apply count_shift_ok; assumption.
  - rewrite !count_sum_app, count_shift_sum by assumption. rewrite HS, TS, Tel, S0.
    assert (Wv s n 0 = st_x (rd 0) * 2 ^ s + zsum (Gstar s) n) as E0.
    { unfold Wv, Zs. rewrite count_cpos_0, Z.add_0_r, count_zsum_0.
      generalize (st_x (rd 0)) (zsum (Gstar s) n). intros x g. ring. }
    rewrite E0. generalize (st_x (rd 0)) (zsum (Gstar s) n) (Wv s n i). intros x g w. ring.
Qed.

Lemma count_v_length base c l :
  c = 1 \/ c = 3 -> (length (v_terms base c l) <= 2 * length l + 1)%nat.
Proof.
  intros Hc.
  assert (forall m, (length (v_terms base 1 m) <= 2 * length m)%nat) as L.
  { induction m as [|a m IH]; [exact (le_n O)|].
    cbn [v_terms]. change (1 =? 3) with false. cbn [length app]. lia. }
  destruct Hc as [->| ->]; [pose proof (L l); lia|].
  destruct l as [|a l]; [exact (le_S _ _ (le_n O))|].
  cbn [v_terms]. change (3 =? 3) with true. cbn [length app]. pose proof (L l). lia.
Qed.

Lemma count_flat_len (f : nat -> list term) n :
  Z.of_nat (length (flat_map f (seq 0 n))) = zsum (fun l => Z.of_nat (length (f l))) n.
Proof.
  induction n as [|n IH]; [reflexivity|].
  rewrite seq_S, flat_map_app. cbn [flat_map Nat.add]. rewrite app_nil_r.
  rewrite length_app, Nat2Z.inj_add, IH, count_zsum_S. reflexivity.
Qed.

Lemma count_high_len s i : (length (high_terms s i) <= 7)%nat.
Proof.
  unfold high_terms, shift_terms, plus_terms, minus_terms, head_terms.
  rewrite length_app, length_map, length_app.
  destruct (st_h (rd i)); destruct (st_aux (rd (S i))); destruct (st_aux (rd i));
    destruct (Z.even (rd_e (rd i))); cbn [length]; lia.
Qed.

Lemma count_reading_omega s n i :
  bounded n -> (i < n)%nat -> Z.of_nat n + 2 <= s ->
  ones (xz i mod 2 ^ rlen i) <= count_A i - 18 /\
  Z.of_nat (length (vsegs (rd i))) <= count_A i - 19.
Proof.
  intros B Hi _. destruct (count_length n i B Hi) as (Er & _ & _ & Rs).
  assert (bounded i) as Bi by (eapply count_bounded_le; [|exact B]; lia).
  pose proof (count_start_ok i (count_prev i Rs)) as So.
  destruct (count_51_read _ _ _ So Er (count_omega_A i Bi)) as [O L].
  pose proof (count_A_ge i). pose proof (count_vsegs_len (rd i)).
  unfold xz. lia.
Qed.

Lemma count_step_len s n i :
  bounded n -> (i < n)%nat -> Z.of_nat n + 2 <= s ->
  Z.of_nat (length (step_terms s i)) <= 3 * count_A i.
Proof.
  intros B Hi Hs. destruct (count_reading_omega s n i B Hi Hs) as [O L].
  destruct (count_length n i B Hi) as (_ & R1 & _ & Rs).
  pose proof (count_cpos_ge i (count_prev i Rs)) as CG.
  unfold step_terms, low_terms, vterms_at, shift_terms.
  rewrite !length_app, length_map, !Nat2Z.inj_add.
  destruct (count_bin_terms false (Zs s i mod 2 ^ (s + bpos i))) as (_ & _ & L1).
  destruct (count_bin_terms (0 <=? dlt i) (dlt i)) as (_ & _ & L2).
  unfold term in *. rewrite L1, L2.
  pose proof (count_v_length (s + bpos i - 1) (vc (rd i)) (vsegs (rd i)) (count_vc _)) as L3.
  assert (0 < 2 ^ rlen i) as Pr by (apply Z.pow_pos_nonneg; lia).
  assert (0 <= s + cpos i) as Sc by lia.
  assert (0 < 2 ^ (s + cpos i)) as Pc by (apply Z.pow_pos_nonneg; lia).
  assert (0 < st_x (rd i)) as Xp.
  { destruct (count_A_x (rd i) (count_start_ok i (count_prev i Rs))) as (_ & _ & _ & X & _).
    exact X. }
  assert (Zs s i mod 2 ^ (s + bpos i) = 2 ^ (s + cpos i) * (xz i mod 2 ^ rlen i)) as M.
  { unfold Zs, xz, bpos. rewrite Z.add_assoc, (Z.pow_add_r 2 (s + cpos i) (rlen i)) by lia.
    apply Z.mul_mod_distr_l; lia. }
  assert (0 <= xz i mod 2 ^ rlen i) as Xm by (apply Z.mod_pos_bound; lia).
  rewrite M, Z.abs_eq by nia. rewrite count_ones_pow2 by assumption.
  assert (ones (Z.abs (dlt i)) <= 2) as D.
  { destruct (count_step i Rs) as (N & _ & _).
    destruct (coord_eta _ _ N) as [E _].
    unfold dlt, ret_delta.
    destruct (st_h (rd i)); [destruct (st_aux (rd (S i)))| |];
      destruct E as [E|E]; rewrite ?E; cbn; lia. }
  unfold term in *. lia.
Qed.

Lemma count_W_length s n i l0 :
  bounded n -> (i <= n)%nat -> Z.of_nat n + 2 <= s -> x0_rep l0 ->
  Z.of_nat (length (W_terms s n i l0)) < Bn n.
Proof.
  intros B Hi Hs (L0' & _ & _). unfold W_terms, G_terms, shift_terms.
  rewrite !length_app, length_map, !Nat2Z.inj_add, !count_flat_len.
  assert (zsum (fun l => Z.of_nat (length (high_terms s l))) n <= zsum count_A n) as H.
  { apply count_zsum_le. intros l _. pose proof (count_high_len s l).
    pose proof (count_A_ge l). lia. }
  assert (zsum (fun l => Z.of_nat (length (step_terms s l))) i <=
    zsum (fun l => 3 * count_A l) i) as T.
  { apply count_zsum_le. intros l Hl. apply (count_step_len s n); [exact B|lia|exact Hs]. }
  rewrite count_zsum_scale in T.
  assert (forall l, 0 <= count_A l) as A0 by (intros l; pose proof (count_A_ge l); lia).
  pose proof (count_zsum_mono count_A i n A0 Hi).
  pose proof (count_zsum_mono count_A n (S n) A0 (Nat.le_succ_diag_r n)).
  pose proof (count_total n). pose proof (count_Bn_ge n). unfold term in *. lia.
Qed.

Lemma count_weight base c T l :
  0 <= base -> 1 <= c <= 3 -> count_seg_ok l ->
  0 <= seg_weight base c l /\ pi_t T (seg_weight base c l) <= seg_overlap base T l.
Proof.
  intros Hb Hc H. revert c Hc. induction H as [|[d q] l Hd Hl IH]; intros c Hc.
  - cbn [seg_weight seg_overlap]. split; [lia|]. unfold pi_t.
    destruct (Z.leb_spec T 0); [lia|].
    rewrite Z.mod_0_l; [cbn [ones]; lia|apply Z.pow_nonzero; lia].
  - destruct (IH 1 ltac:(lia)) as [N P1].
    cbn [seg_weight seg_overlap]. set (P := base + 3 * seg_len ((d, q) :: l) / 2).
    set (k := seg_k (d, q)).
    assert (1 <= k) as K.
    { unfold k, seg_k. cbn [fst snd] in *. destruct q; lia. }
    assert (0 <= P) as P0.
    { unfold P. cbn [seg_len fst] in *. pose proof (count_seg_len_nonneg l Hl).
      Z.to_euclidean_division_equations. lia. }
    assert (8 <= 2 ^ (k + 2)) as E8.
    { change 8 with (2 ^ 3). apply Z.pow_le_mono_r; lia. }
    assert (0 < 2 ^ P) as PP by (apply Z.pow_pos_nonneg; lia).
    split; [nia|].
    pose proof (count_pi_add T ((2 ^ (k + 2) - c) * 2 ^ P) (seg_weight base 1 l)) as A.
    assert (pi_t T ((2 ^ (k + 2) - c) * 2 ^ P) <= Z.max 0 (Z.min (P + k + 2) T - P)) as F.
    { rewrite Z.mul_comm, count_pi_shift by exact P0.
      destruct (Z.le_gt_cases (T - P) 0) as [L|L].
      - rewrite count_pi_low by exact L. lia.
      - pose proof (count_pi_le (T - P) (2 ^ (k + 2) - c) ltac:(lia)) as U1.
        pose proof (count_pi_ones (T - P) (2 ^ (k + 2) - c) ltac:(lia)) as U2.
        pose proof (count_ones_lt (k + 2) ltac:(lia) (2 ^ (k + 2) - c) ltac:(lia)) as U3.
        lia. }
    lia.
Qed.

Lemma count_overlap_shift base t c l :
  seg_overlap (base + c) (t + c) l = seg_overlap base t l.
Proof.
  induction l as [|s l IH]; [reflexivity|].
  cbn [seg_overlap]. rewrite IH. f_equal. lia.
Qed.

Lemma count_V s n i T :
  bounded n -> (i < n)%nat -> Z.of_nat n + 2 <= s ->
  exists X, pi_t T (Vt s i) <= X /\
    X - 2 * Z.of_nat (length (vsegs (rd i))) <= rlen i /\
    3 * (X - 2 * Z.of_nat (length (vsegs (rd i)))) <=
      2 * Z.max 0 (T - s - cpos i - rlen i + 1).
Proof.
  intros B Hi Hs. destruct (count_length n i B Hi) as (Er & _ & _ & Rs).
  destruct (count_step i Rs) as (N & _ & _).
  destruct (coord_15 _ _ _ (T - (s + cpos i)) N Er) as (_ & C2 & C3).
  pose proof (count_bpos_ge i Rs) as BG.
  exists (seg_overlap (rlen i - 1) (T - (s + cpos i)) (vsegs (rd i))).
  split; [|split; [exact C2|]].
  - unfold Vt.
    destruct (count_weight (s + bpos i - 1) (vc (rd i)) T (vsegs (rd i))) as [_ W].
    + lia.
    + destruct (count_vc (rd i)) as [->| ->]; lia.
    + apply count_vsegs_ok.
    + rewrite <- (count_overlap_shift (rlen i - 1) _ (s + cpos i)).
      replace (rlen i - 1 + (s + cpos i)) with (s + bpos i - 1) by (unfold bpos; ring).
      replace (T - (s + cpos i) + (s + cpos i)) with T by ring. exact W.
  - replace (T - s - cpos i - rlen i + 1) with (T - (s + cpos i) - rlen i + 1) by ring.
    exact C3.
Qed.

Lemma count_pos_b i : reading i <> None -> pos_b i = option_map (Z.add (cpos i)) (st_r (rd i)).
Proof.
  intros H. unfold pos_b. destruct (coord_pos i H) as [E _].
  rewrite E, (count_rd i H). reflexivity.
Qed.

Lemma count_W_top s n i t :
  bounded n -> (i <= n)%nat -> Z.of_nat n + 2 <= s -> reaches i t ->
  pi_t (t + s) (Wv s n i) <= count_A i - 18.
Proof.
  intros B Hi Hs R.
  assert (bounded i) as Bi by (eapply count_bounded_le; [|exact B]; lia).
  pose proof (count_reading i n B Hi) as Ri.
  pose proof (count_start_ok i Ri) as So.
  pose proof (count_cpos_ge i Ri) as CG.
  pose proof (count_omega_A i Bi) as Om. unfold xz in Om.
  pose proof (count_A_ge i) as AG.
  assert (0 <= s + cpos i) as Sc by lia.
  assert (0 < st_x (rd i)) as Xp.
  { destruct (count_A_x (rd i) So) as (_ & _ & _ & X & _). exact X. }
  assert (pi_t (t + s) (Wv s n i) = pi_t (t - cpos i) (st_x (rd i)) /\
    (forall r, st_r (rd i) = Some r -> t <= cpos i + r)) as [E Rb].
  { assert (pi_t (t + s) (Zs s i) = pi_t (t - cpos i) (st_x (rd i))) as EZ.
    { unfold Zs. rewrite count_pi_shift by exact Sc. f_equal. ring. }
    assert (forall r, st_r (rd i) = Some r -> t <= cpos i + r) as Rb.
    { intros r Er. apply R. rewrite count_pos_b by exact Ri. rewrite Er. reflexivity. }
    split; [|exact Rb]. rewrite <- EZ.
    destruct (Nat.eq_dec i n) as [->|Ne].
    - f_equal. unfold Wv. ring.
    - assert (i < n)%nat as Ln by lia.
      destruct (count_length n i B Ln) as (Er & _ & _ & Rs).
      specialize (Rb _ Er). pose proof (count_bpos_ge i Rs).
      destruct (count_23 s n i B Ln Hs) as [M _].
      assert (t + s <= s + bpos i) as L by (unfold bpos; lia).
      rewrite <- (count_pi_mod (t + s) (s + bpos i) (Wv s n i)) by lia.
      rewrite M. apply count_pi_mod; lia. }
  rewrite E. destruct (st_r (rd i)) as [r|] eqn:Er.
  - specialize (Rb r eq_refl).
    destruct (count_read_x _ _ So Er) as (_ & _ & _ & _ & _ & _ & R1 & _).
    destruct (count_51_read _ _ _ So Er Om) as [O _].
    pose proof (count_pi_mono (t - cpos i) r (st_x (rd i)) ltac:(lia)) as M.
    rewrite (count_pi_eq r) in M by lia. lia.
  - destruct (Z.le_gt_cases (t - cpos i) 0) as [L|L].
    + rewrite count_pi_low by exact L. lia.
    + pose proof (count_51_prefix _ _ (t - cpos i) So Er Om ltac:(lia)) as O.
      rewrite count_pi_eq by lia. lia.
Qed.

Lemma count_pi_quot T b j d Q :
  0 <= j <= b -> - 2 ^ j <= d < 2 ^ j ->
  pi_t T (2 ^ b * Q) <= pi_t T (2 ^ b * Q + d * 2 ^ (b - j)) + 1.
Proof.
  intros Hj Hd. assert (0 < 2 ^ b) as Pb by (apply Z.pow_pos_nonneg; lia).
  assert (0 < 2 ^ (b - j)) as Pc by (apply Z.pow_pos_nonneg; lia).
  assert (2 ^ b = 2 ^ j * 2 ^ (b - j)) as Eb.
  { rewrite <- Z.pow_add_r by lia. f_equal. lia. }
  set (X := 2 ^ b * Q + d * 2 ^ (b - j)).
  destruct (Z.le_gt_cases T b) as [L|L].
  - assert (pi_t T (2 ^ b * Q) = 0) as ->.
    { rewrite count_pi_shift by lia. apply count_pi_low. lia. }
    pose proof (count_pi_nonneg T X). lia.
  - rewrite count_pi_shift by lia.
    assert (T = b + (T - b)) as ET by ring.
    assert (pi_t (T - b) (X / 2 ^ b) <= pi_t T X) as U.
    { rewrite ET at 2. rewrite count_pi_split by lia.
      pose proof (count_pi_nonneg b X). lia. }
    destruct (Z.le_gt_cases 0 d) as [D|D].
    + assert (X / 2 ^ b = Q) as EX.
      { symmetry. apply Z.div_unique with (d * 2 ^ (b - j)); [|unfold X; ring].
        left. split; [nia|]. rewrite Eb. nia. }
      rewrite EX in U. lia.
    + assert (X / 2 ^ b = Q - 1) as EX.
      { symmetry. apply Z.div_unique with (2 ^ b + d * 2 ^ (b - j)); [|unfold X; ring].
        left. split; [rewrite Eb; nia|nia]. }
      rewrite EX in U.
      pose proof (count_pi_add (T - b) (Q - 1) 1) as A.
      replace (Q - 1 + 1) with Q in A by ring.
      pose proof (count_pi_ones (T - b) 1 ltac:(lia)) as O. change (ones 1) with 1 in O. lia.
Qed.

Lemma count_W_step s n i T :
  bounded n -> (i < n)%nat -> Z.of_nat n + 2 <= s ->
  pi_t T (Wv s n i) <= pi_t T (Wv s n (S i)) + (count_A i - 17) + pi_t T (Vt s i).
Proof.
  intros B Hi Hs. destruct (count_length n i B Hi) as (Er & R1 & _ & Rs).
  destruct (count_reading_omega s n i B Hi Hs) as [O _].
  destruct (count_23 s n i B Hi Hs) as [M E].
  destruct (count_step i Rs) as (N & _ & _).
  pose proof (coord_12 _ _ N) as Dl. fold (dlt i) in Dl.
  destruct (coord_C_step i Rs) as [_ EC].
  pose proof (count_cpos_ge i (count_prev i Rs)) as CG.
  pose proof (count_cpos_ge (S i) Rs) as CG'.
  pose proof (count_bpos_ge i Rs) as BG.
  set (b := s + bpos i) in *. set (j := st_j (rd (S i))) in *.
  assert (0 <= j <= b) as Hj.
  { unfold b, j in *. destruct (count_j (rd (S i))) as [J|J]; lia. }
  assert (s + cpos (S i) = b - j) as Ec by (unfold b, j; lia).
  assert (0 < 2 ^ b) as Pb by (apply Z.pow_pos_nonneg; lia).
  assert (0 < st_x (rd i)) as Xp.
  { destruct (count_A_x (rd i) (count_start_ok i (count_prev i Rs))) as (_ & _ & _ & X & _).
    exact X. }
  assert (0 < 2 ^ rlen i) as Pr by (apply Z.pow_pos_nonneg; lia).
  assert (0 <= s + cpos i) as Sc by lia.
  assert (Zs s i mod 2 ^ b = 2 ^ (s + cpos i) * (xz i mod 2 ^ rlen i)) as Mz'.
  { unfold b, Zs, xz, bpos. rewrite Z.add_assoc, (Z.pow_add_r 2 (s + cpos i) (rlen i)) by lia.
    apply Z.mul_mod_distr_l; [lia|]. pose proof (Z.pow_pos_nonneg 2 (s + cpos i)). lia. }
  assert (0 <= xz i mod 2 ^ rlen i) as Xm by (apply Z.mod_pos_bound; lia).
  assert (pi_t T (Wv s n i mod 2 ^ b) <= count_A i - 18) as L.
  { rewrite M, Mz'.
    pose proof (count_pi_ones T (2 ^ (s + cpos i) * (xz i mod 2 ^ rlen i))) as P.
    rewrite count_ones_pow2 in P by assumption.
    pose proof (Z.pow_nonneg 2 (s + cpos i)). specialize (P ltac:(nia)). lia. }
  pose proof (count_pi_add T (2 ^ b * (Wv s n i / 2 ^ b)) (Wv s n i mod 2 ^ b)) as A1.
  rewrite <- Z.div_mod in A1 by lia.
  pose proof (count_pi_quot T b j (dlt i) (Wv s n i / 2 ^ b) Hj Dl) as A2.
  rewrite <- Ec in A2.
  pose proof (count_pi_add T (Wv s n (S i)) (Vt s i)) as A3.
  replace (Wv s n (S i) + Vt s i)
    with (2 ^ b * (Wv s n i / 2 ^ b) + dlt i * 2 ^ (s + cpos (S i))) in A3
    by (rewrite E; ring).
  lia.
Qed.

Lemma count_W_chain s n i T :
  bounded n -> (i <= n)%nat -> Z.of_nat n + 2 <= s ->
  pi_t T (Gv s n) <= pi_t T (Wv s n i) + cpos i + 3 * zsum count_A i.
Proof.
  intros B Hi Hs. induction i as [|i IH].
  - assert (Gv s n = Wv s n 0) as ->.
    { unfold Gv, Wv. rewrite count_zsum_0. ring. }
    rewrite count_cpos_0, count_zsum_0. lia.
  - assert (i < n)%nat as Ln by lia. specialize (IH ltac:(lia)).
    pose proof (count_W_step s n i T B Ln Hs) as St.
    destruct (count_V s n i T B Ln Hs) as (X & V & X1 & _).
    destruct (count_reading_omega s n i B Ln Hs) as [_ Lv].
    destruct (count_length n i B Ln) as (_ & _ & _ & Rs).
    destruct (coord_C_step i Rs) as [_ EC]. unfold bpos in EC.
    rewrite count_zsum_S.
    pose proof (count_A_ge i).
    destruct (count_j (rd (S i))) as [J|J]; rewrite J in EC; lia.
Qed.

Lemma count_24 s n i t :
  bounded n -> (i <= n)%nat -> Z.of_nat n + 2 <= s -> reaches i t ->
  Fc s n t <= cpos i + 10 * Bn n.
Proof.
  intros B Hi Hs R. unfold Fc.
  pose proof (count_W_chain s n i (t + s) B Hi Hs) as C.
  pose proof (count_W_top s n i t B Hi Hs R) as Tp.
  assert (forall l, 0 <= count_A l) as A0 by (intros l; pose proof (count_A_ge l); lia).
  pose proof (count_zsum_mono count_A (S i) (S n) A0 ltac:(lia)) as M.
  rewrite count_zsum_S in M.
  assert (0 <= zsum count_A i) as Z0'.
  { pose proof (count_zsum_mono count_A 0 i A0 (Nat.le_0_l i)) as Q. exact Q. }
  pose proof (count_total n). pose proof (count_Bn_ge n). specialize (A0 i). lia.
Qed.

Lemma count_25 s n i t :
  bounded n -> (S i <= n)%nat -> Z.of_nat n + 2 <= s -> reaches (S i) t ->
  5 * Fc s n t <= 5 * cpos i + 2 * Z.max 0 (t - cpos i) + 50 * Bn n.
Proof.
  intros B Hi Hs R. unfold Fc. assert (i < n)%nat as Ln by lia.
  pose proof (count_W_chain s n i (t + s) B ltac:(lia) Hs) as C.
  pose proof (count_W_step s n i (t + s) B Ln Hs) as St.
  pose proof (count_W_top s n (S i) t B Hi Hs R) as Tp.
  destruct (count_V s n i (t + s) B Ln Hs) as (X & V & X1 & X2).
  destruct (count_reading_omega s n i B Ln Hs) as [_ Lv].
  assert (forall l, 0 <= count_A l) as A0 by (intros l; pose proof (count_A_ge l); lia).
  pose proof (count_zsum_mono count_A (S (S i)) (S n) A0 ltac:(lia)) as M.
  rewrite !count_zsum_S in M.
  assert (0 <= zsum count_A i) as Z0'.
  { exact (count_zsum_mono count_A 0 i A0 (Nat.le_0_l i)). }
  pose proof (count_total n) as T. rewrite count_zsum_S in T. pose proof (count_Bn_ge n).
  pose proof (count_A_ge i). pose proof (count_A_ge (S i)). lia.
Qed.

Lemma count_sum_le a l :
  terms_ok l -> Forall (fun t => fst t = true -> snd t <= a) l ->
  terms_sum l <= Z.of_nat (length l) * 2 ^ a.
Proof.
  intros Hok H. assert (0 <= 2 ^ a) as Pa by (apply Z.pow_nonneg; lia).
  induction H as [|[sg e] l He Hl IH]; [cbn; lia|].
  inversion Hok as [|? ? Oe Ol]; subst. specialize (IH Ol).
  rewrite count_sum_cons. cbn [length]. rewrite Nat2Z.inj_succ.
  unfold term_val. cbn [fst snd] in *. destruct sg.
  - specialize (He eq_refl). pose proof (Z.pow_le_mono_r 2 e a). lia.
  - pose proof (Z.pow_nonneg 2 e). lia.
Qed.

Lemma count_sum_ge a l :
  Forall (fun t => snd t <= a) l -> - (Z.of_nat (length l) * 2 ^ a) <= terms_sum l.
Proof.
  intros H. assert (0 <= 2 ^ a) as Pa by (apply Z.pow_nonneg; lia).
  induction H as [|[sg e] l He Hl IH]; [cbn; lia|].
  rewrite count_sum_cons. cbn [length]. rewrite Nat2Z.inj_succ.
  unfold term_val. cbn [fst snd] in *.
  assert (2 ^ e <= 2 ^ a) by (apply Z.pow_le_mono_r; lia).
  pose proof (Z.pow_nonneg 2 e). destruct sg; lia.
Qed.

Lemma count_negs l :
  terms_ok l -> Forall (fun t => fst t = false) l ->
  0 <= - terms_sum l /\ ones (- terms_sum l) <= Z.of_nat (length l).
Proof.
  intros Hok H. induction H as [|[sg e] l Hs Hl IH]; [cbn; lia|].
  inversion Hok as [|? ? Oe Ol]; subst. destruct (IH Ol) as [I1 I2].
  cbn [fst snd] in *. subst sg. rewrite count_sum_cons. unfold term_val. cbn [fst snd length].
  replace (- (- 2 ^ e + terms_sum l)) with (2 ^ e + - terms_sum l) by ring.
  assert (0 < 2 ^ e) as Pe by (apply Z.pow_pos_nonneg; lia).
  split; [lia|].
  pose proof (count_ones_add (2 ^ e) (- terms_sum l) ltac:(lia) I1) as A.
  pose proof (count_ones_pow2 e 1 Oe ltac:(lia)) as P1.
  rewrite Z.mul_1_r in P1. change (ones 1) with 1 in P1. lia.
Qed.

Lemma count_pi_negk h k : 0 <= h -> 1 <= k -> h - k + 1 <= pi_t h (- k).
Proof.
  intros Hh Hk. pose proof (count_pi_add h (- k) (k - 1)) as A.
  replace (- k + (k - 1)) with (-1) in A by ring.
  rewrite count_pi_neg1 in A by exact Hh.
  pose proof (count_pi_ones h (k - 1) ltac:(lia)) as O.
  pose proof (count_ones_le (k - 1) ltac:(lia)). lia.
Qed.

Lemma count_neg_core v h k L mid H :
  0 <= v -> 0 <= h -> 1 <= k -> terms_ok mid ->
  Forall (fun t => fst t = false /\ v <= snd t) mid ->
  (2 ^ (v + h) | H) -> L / 2 ^ v = - k ->
  h - k - Z.of_nat (length mid) + 1 <=
  pi_t (v + h) (L + terms_sum mid + H) - pi_t v (L + terms_sum mid + H).
Proof.
  intros Hv Hh Hk Ok F [m ->] EL.
  assert (0 < 2 ^ v) as Pv by (apply Z.pow_pos_nonneg; lia).
  rewrite count_pi_split by assumption.
  assert (Forall (fun t => v <= snd t) mid) as Fv.
  { eapply Forall_impl; [|exact F]. intros t Ht. apply Ht. }
  destruct (count_sum_high v mid Fv Hv) as [Os Es].
  set (mid' := shift_terms (- v) mid) in *.
  assert (Forall (fun t => fst t = false) mid') as Fn.
  { apply Forall_map. eapply Forall_impl; [|exact F]. intros t Ht. apply Ht. }
  destruct (count_negs mid' Os Fn) as [Ng No].
  assert (length mid' = length mid) as Le by (unfold mid', shift_terms; apply length_map).
  assert ((L + terms_sum mid + m * 2 ^ (v + h)) / 2 ^ v =
    - k + terms_sum mid' + m * 2 ^ h) as E.
  { rewrite Es, Z.pow_add_r by assumption.
    replace (L + terms_sum mid' * 2 ^ v + m * (2 ^ v * 2 ^ h))
      with (L + (terms_sum mid' + m * 2 ^ h) * 2 ^ v) by ring.
    rewrite Z.div_add, EL by lia. ring. }
  rewrite E.
  rewrite (count_pi_periodic h _ (m * 2 ^ h)) by (exists m; reflexivity).
  pose proof (count_pi_add h (- k + terms_sum mid') (- terms_sum mid')) as A.
  replace (- k + terms_sum mid' + - terms_sum mid') with (- k) in A by ring.
  pose proof (count_pi_ones h (- terms_sum mid') Ng) as O.
  pose proof (count_pi_negk h k Hh Hk). lia.
Qed.

Lemma count_lt_pow B : 0 <= B -> B < 2 ^ B.
Proof. intros H. apply Z.pow_gt_lin_r; lia. Qed.

Lemma count_neg_isolated l B v h :
  Z.of_nat (length l) <= B -> terms_ok l -> In (false, v) l ->
  (forall e, In (true, e) l -> e < v - h \/ v + h < e) ->
  10 * B < h ->
  h - 4 * B <= pi_t (v + h) (terms_sum l) - pi_t v (terms_sum l).
Proof.
  intros Hl Hok Hin Hpos Hh.
  assert (0 <= B) as B0 by lia. assert (0 <= h) as h0 by lia.
  assert (0 <= v) as v0.
  { unfold terms_ok in Hok. rewrite Forall_forall in Hok. apply (Hok _ Hin). }
  assert (0 < 2 ^ v) as Pv by (apply Z.pow_pos_nonneg; lia).
  set (f := fun t : term => snd t <=? v).
  set (g := fun t : term => snd t <? v + h).
  pose proof (count_sum_filter f l) as E1. pose proof (count_len_filter f l) as N1.
  set (lo := filter f l) in *. set (rest := filter (fun t => negb (f t)) l) in *.
  pose proof (count_sum_filter g rest) as E2. pose proof (count_len_filter g rest) as N2.
  set (mid := filter g rest) in *. set (hi := filter (fun t => negb (g t)) rest) in *.
  assert (terms_ok lo) as Olo by (apply count_Forall_filter; exact Hok).
  assert (In (false, v) lo) as Iv.
  { apply filter_In. split; [exact Hin|]. unfold f. cbn [snd]. apply Z.leb_refl. }
  assert (terms_sum lo < 0 /\ - (Z.of_nat (length lo) * 2 ^ v) <= terms_sum lo) as [S1 S2].
  { split.
    - destruct (in_split _ _ Iv) as (a & b & Es).
      assert (terms_sum lo = - 2 ^ v + terms_sum (a ++ b)) as ->.
      { rewrite Es, !count_sum_app, count_sum_cons. unfold term_val. cbn [fst snd]. ring. }
      assert (terms_sum (a ++ b) <= Z.of_nat (length (a ++ b)) * 2 ^ (v - h)) as U.
      { apply count_sum_le.
        - unfold terms_ok in *. rewrite Es in Olo. apply Forall_app in Olo.
          destruct Olo as [Oa Ob]. inversion Ob; subst. apply Forall_app. split; assumption.
        - apply Forall_forall. intros [sg e] It Hs. cbn [fst snd] in *. subst sg.
          assert (In (true, e) lo) as Il.
          { rewrite Es. apply in_app_iff in It. apply in_app_iff.
            destruct It as [It|It]; [left; exact It|right; right; exact It]. }
          apply filter_In in Il. destruct Il as [Il Fe]. unfold f in Fe. cbn [snd] in Fe.
          apply Z.leb_le in Fe. specialize (Hpos e Il). lia. }
      assert (Z.of_nat (length (a ++ b)) * 2 ^ (v - h) < 2 ^ v) as W; [|lia].
      assert (Z.of_nat (length (a ++ b)) <= B) as Lab.
      { rewrite Es in N1. rewrite length_app in *. cbn [length] in N1. lia. }
      destruct (Z.le_gt_cases 0 (v - h)) as [D|D].
      + assert (2 ^ v = 2 ^ h * 2 ^ (v - h)) as ->.
        { rewrite <- Z.pow_add_r by lia. f_equal. ring. }
        assert (0 < 2 ^ (v - h)) by (apply Z.pow_pos_nonneg; lia).
        assert (B < 2 ^ h).
        { pose proof (count_lt_pow B B0). pose proof (Z.pow_le_mono_r 2 B h). lia. }
        nia.
      + rewrite (Z.pow_neg_r 2 (v - h)) by lia. lia.
    - apply count_sum_ge. apply Forall_forall. intros t It.
      apply filter_In in It. apply Z.leb_le, It. }
  set (k := - (terms_sum lo / 2 ^ v)).
  assert (1 <= k <= Z.of_nat (length lo)) as Hk.
  { unfold k. pose proof (Z.div_mod (terms_sum lo) (2 ^ v)).
    pose proof (Z.mod_pos_bound (terms_sum lo) (2 ^ v) Pv). nia. }
  assert (Forall (fun t => fst t = false /\ v <= snd t) mid) as Fm.
  { apply Forall_forall. intros [sg e] It. apply filter_In in It. destruct It as [It G].
    apply filter_In in It. destruct It as [It F]. unfold f in F. unfold g in G.
    cbn [fst snd] in *. apply negb_true_iff, Z.leb_gt in F. apply Z.ltb_lt in G.
    split; [|lia]. destruct sg; [|reflexivity]. specialize (Hpos e It). lia. }
  assert ((2 ^ (v + h) | terms_sum hi)) as Dh.
  { apply count_sum_divide; [lia|]. apply Forall_forall. intros t It.
    apply filter_In in It. destruct It as [_ G]. unfold g in G.
    apply negb_true_iff, Z.ltb_ge in G. exact G. }
  assert (terms_ok mid) as Om.
  { apply count_Forall_filter, count_Forall_filter, Hok. }
  pose proof (count_neg_core v h k (terms_sum lo) mid (terms_sum hi)
    v0 h0 (proj1 Hk) Om Fm Dh ltac:(unfold k; ring)) as C.
  replace (terms_sum l) with (terms_sum lo + terms_sum mid + terms_sum hi) by lia.
  lia.
Qed.

Lemma count_neg_run l B a v w :
  Z.of_nat (length l) <= B -> terms_ok l -> 0 <= a ->
  (forall e, In (true, e) l -> e < a \/ w <= e) ->
  a + 2 * B <= v -> v < w -> Z.testbit (terms_sum l) v = true ->
  terms_sum (filter (fun t => snd t <=? v) l) < 0 /\
  w - v - 4 * B <= pi_t w (terms_sum l) - pi_t v (terms_sum l).
Proof.
  intros Hl Hok Ha Hpos Hv Hw Ht.
  assert (0 <= B) as B0 by lia. assert (0 <= v) as v0 by lia.
  assert (0 < 2 ^ v) as Pv by (apply Z.pow_pos_nonneg; lia).
  set (f := fun t : term => snd t <=? v).
  set (g := fun t : term => snd t <? w).
  pose proof (count_sum_filter f l) as E1. pose proof (count_len_filter f l) as N1.
  set (lo := filter f l) in *. set (rest := filter (fun t => negb (f t)) l) in *.
  pose proof (count_sum_filter g rest) as E2. pose proof (count_len_filter g rest) as N2.
  set (mid := filter g rest) in *. set (hi := filter (fun t => negb (g t)) rest) in *.
  assert (terms_ok lo) as Olo by (apply count_Forall_filter; exact Hok).
  assert (terms_sum lo < 0) as S1.
  { destruct (Z.lt_ge_cases (terms_sum lo) 0) as [N|N]; [exact N|exfalso].
    assert (terms_sum lo <= Z.of_nat (length lo) * 2 ^ a) as U.
    { apply count_sum_le; [exact Olo|]. apply Forall_forall. intros [sg e] It Hs.
      cbn [fst snd] in *. subst sg. apply filter_In in It. destruct It as [It F].
      unfold f in F. cbn [snd] in F. apply Z.leb_le in F. specialize (Hpos e It). lia. }
    assert (Z.of_nat (length lo) * 2 ^ a < 2 ^ v) as W.
    { assert (0 < 2 ^ a) by (apply Z.pow_pos_nonneg; lia).
      assert (Z.of_nat (length lo) < 2 ^ (2 * B)).
      { pose proof (count_lt_pow B B0). pose proof (Z.pow_le_mono_r 2 B (2 * B)). lia. }
      assert (2 ^ (2 * B) * 2 ^ a <= 2 ^ v).
      { rewrite <- Z.pow_add_r by lia. apply Z.pow_le_mono_r; lia. }
      nia. }
    assert ((2 ^ (v + 1) | terms_sum rest)) as [m Dm].
    { apply count_sum_divide; [lia|]. apply Forall_forall. intros t It.
      apply filter_In in It. destruct It as [_ F]. unfold f in F.
      apply negb_true_iff, Z.leb_gt in F. lia. }
    rewrite Z.testbit_odd, Z.shiftr_div_pow2 in Ht by exact v0.
    rewrite E1, Dm, Z.pow_add_r in Ht by lia. change (2 ^ 1) with 2 in Ht.
    replace (terms_sum lo + m * (2 ^ v * 2)) with (terms_sum lo + (2 * m) * 2 ^ v)
      in Ht by ring.
    rewrite Z.div_add, Z.div_small, Z.add_0_l, Z.odd_mul in Ht by lia. discriminate. }
  split; [exact S1|].
  assert (- (Z.of_nat (length lo) * 2 ^ v) <= terms_sum lo) as S2.
  { apply count_sum_ge. apply Forall_forall. intros t It.
    apply filter_In in It. apply Z.leb_le, It. }
  set (k := - (terms_sum lo / 2 ^ v)).
  assert (1 <= k <= Z.of_nat (length lo)) as Hk.
  { unfold k. pose proof (Z.div_mod (terms_sum lo) (2 ^ v)).
    pose proof (Z.mod_pos_bound (terms_sum lo) (2 ^ v) Pv). nia. }
  assert (Forall (fun t => fst t = false /\ v <= snd t) mid) as Fm.
  { apply Forall_forall. intros [sg e] It. apply filter_In in It. destruct It as [It G].
    apply filter_In in It. destruct It as [It F]. unfold f in F. unfold g in G.
    cbn [fst snd] in *. apply negb_true_iff, Z.leb_gt in F. apply Z.ltb_lt in G.
    split; [|lia]. destruct sg; [|reflexivity]. specialize (Hpos e It). lia. }
  assert ((2 ^ (v + (w - v)) | terms_sum hi)) as Dh.
  { replace (v + (w - v)) with w by ring.
    apply count_sum_divide; [lia|]. apply Forall_forall. intros t It.
    apply filter_In in It. destruct It as [_ G]. unfold g in G.
    apply negb_true_iff, Z.ltb_ge in G. exact G. }
  assert (terms_ok mid) as Om.
  { apply count_Forall_filter, count_Forall_filter, Hok. }
  pose proof (count_neg_core v (w - v) k (terms_sum lo) mid (terms_sum hi)
    v0 ltac:(lia) (proj1 Hk) Om Fm Dh ltac:(unfold k; ring)) as C.
  replace (v + (w - v)) with w in C by ring.
  replace (terms_sum l) with (terms_sum lo + terms_sum mid + terms_sum hi) by lia.
  lia.
Qed.

Lemma count_weight_split base c T Y l :
  0 <= base -> 0 <= T -> 0 <= Y -> 0 <= c <= 3 -> count_seg_ok l ->
  (forall pre sg post, l = pre ++ sg :: post ->
     T <= base + 3 * seg_len (sg :: post) / 2 \/
     3 * seg_len (sg :: post) / 2 + seg_len (sg :: post) + 2 <= Y) ->
  exists V1 V2, seg_weight base c l = V1 + V2 /\ (2 ^ T | V1) /\
    0 <= V2 <= Z.of_nat (length l) * 2 ^ (base + Y).
Proof.
  intros Hb HT HY Hc H. revert c Hc.
  induction H as [|[d q] l Hd Hl IH]; intros c Hc Hp.
  - exists 0, 0. cbn [seg_weight length]. split; [reflexivity|].
    split; [apply Z.divide_0_r|]. lia.
  - destruct (IH 1 ltac:(lia)) as (V1 & V2 & E & D & B).
    { intros pre sg post Es. apply (Hp ((d, q) :: pre) sg post). rewrite Es. reflexivity. }
    specialize (Hp [] (d, q) l eq_refl).
    cbn [seg_weight length]. set (P := base + 3 * seg_len ((d, q) :: l) / 2) in *.
    set (k := seg_k (d, q)).
    assert (1 <= k <= d) as K.
    { unfold k, seg_k. cbn [fst snd] in *. destruct q; lia. }
    pose proof (count_seg_len_nonneg l Hl) as Ln.
    assert (0 <= P) as P0.
    { unfold P. cbn [seg_len fst] in *. Z.to_euclidean_division_equations. lia. }
    assert (8 <= 2 ^ (k + 2)) as E8.
    { change 8 with (2 ^ 3). apply Z.pow_le_mono_r; lia. }
    assert (0 < 2 ^ P) as PP by (apply Z.pow_pos_nonneg; lia).
    assert (0 <= 2 ^ (base + Y)) as PY by (apply Z.pow_nonneg; lia).
    rewrite Nat2Z.inj_succ, Z.mul_succ_l.
    destruct Hp as [Hi|Lo].
    + exists ((2 ^ (k + 2) - c) * 2 ^ P + V1), V2. split; [rewrite E; ring|]. split.
      * apply Z.divide_add_r; [|exact D]. apply Z.divide_mul_r.
        assert (T <= P) as TP by exact Hi.
        exists (2 ^ (P - T)). rewrite <- Z.pow_add_r by lia. f_equal. ring.
      * lia.
    + exists V1, ((2 ^ (k + 2) - c) * 2 ^ P + V2). split; [rewrite E; ring|].
      split; [exact D|].
      assert ((2 ^ (k + 2) - c) * 2 ^ P <= 2 ^ (base + Y)) as U.
      { apply Z.le_trans with (2 ^ (k + 2) * 2 ^ P); [nia|].
        rewrite <- Z.pow_add_r by lia. apply Z.pow_le_mono_r; [lia|].
        unfold P. cbn [seg_len fst] in *. lia. }
      assert (0 <= (2 ^ (k + 2) - c) * 2 ^ P) by nia. lia.
Qed.

Lemma count_bit_Z s i x j :
  0 <= s + cpos i -> Z.testbit (2 ^ (s + cpos i) * x) j = Z.testbit x (j - (s + cpos i)).
Proof.
  intros H. rewrite Z.mul_comm. apply Z.mul_pow2_bits. exact H.
Qed.

Lemma count_neg_quot x M B k :
  0 < M -> x < 0 -> - (k * M) <= x -> k <= B -> 1 <= - (x / M) <= B.
Proof.
  intros HM Hx Hk HB.
  assert (x / M < 0) as U by (apply Z.div_lt_upper_bound; lia).
  assert (- k <= x / M) as L by (apply Z.div_le_lower_bound; lia).
  lia.
Qed.

Lemma count_N_bound m M d V2 A C B :
  0 < M -> 1 <= A -> 2 * B + 1 <= C -> 1 <= m <= B -> - M <= d < M ->
  0 <= V2 <= B * (M * A) -> forall T, T = M * A * C -> - T <= - m * M + d - V2 < 0.
Proof.
  intros HM HA HC Hm Hd HV T ->.
  assert (M <= M * A) as U1.
  { rewrite <- (Z.mul_1_r M) at 1. apply Z.mul_le_mono_nonneg_l; lia. }
  assert (M <= m * M <= B * M) as U2.
  { split.
    - rewrite <- (Z.mul_1_l M) at 1. apply Z.mul_le_mono_nonneg_r; lia.
    - apply Z.mul_le_mono_nonneg_r; lia. }
  assert (B * M <= B * (M * A)) as U3 by (apply Z.mul_le_mono_nonneg_l; lia).
  assert (M * A * (2 * B + 1) <= M * A * C) as U4 by (apply Z.mul_le_mono_nonneg_l; lia).
  replace (M * A * (2 * B + 1)) with (B * (M * A) + B * (M * A) + M * A) in U4 by ring.
  rewrite Z.mul_opp_l. lia.
Qed.

Lemma count_53 s n i l0 h :
  bounded n -> (S i <= n)%nat -> Z.of_nat n + 2 <= s -> x0_rep l0 ->
  2 * h < bpos i - cpos i -> 100 * Bn n < h ->
  (forall e, In (true, e) (W_terms s n i l0) ->
    e < s + bpos i - h \/ s + bpos i + h < e) ->
  exists b, pos_b (S i) = Some b /\ 2 * b < 2 * bpos i + h.
Proof.
  intros Bd Hi Hs X0 Hh HB Hpos.
  assert (i < n)%nat as Ln by lia.
  pose proof (count_reading (S i) n Bd Hi) as RS.
  set (t := bpos i + (h + 1) / 2).
  pose proof (count_Bn_ge n) as BG8.
  assert (reaches (S i) t -> False) as Core.
  2: { rewrite count_pos_b by exact RS.
    destruct (st_r (rd (S i))) as [r'|] eqn:Er'.
    - destruct (Z.lt_ge_cases (2 * (cpos (S i) + r')) (2 * bpos i + h)) as [L|L].
      + exists (cpos (S i) + r'). split; [reflexivity|exact L].
      + exfalso. apply Core. intros b Hb. rewrite count_pos_b, Er' in Hb by exact RS.
        cbn [option_map] in Hb. injection Hb as <-.
        unfold t. Z.to_euclidean_division_equations. lia.
    - exfalso. apply Core. intros b Hb. rewrite count_pos_b, Er' in Hb by exact RS.
      discriminate. }
  intros Reach.
  set (B := Bn n) in *.
  destruct (count_W_sum s n i l0 Bd ltac:(lia) Hs X0) as [Ok ES].
  pose proof (count_W_length s n i l0 Bd ltac:(lia) Hs X0) as Ln0. fold B in Ln0.
  set (l := W_terms s n i l0) in *.
  destruct (count_length n i Bd Ln) as (Er & R1 & _ & Rs).
  destruct (count_step i Rs) as (N & _ & _).
  pose proof (count_cpos_ge i (count_prev i Rs)) as CG.
  pose proof (count_cpos_ge (S i) RS) as CG'.
  assert (bpos i = cpos i + rlen i) as Eb by reflexivity.
  set (a := cpos i) in *. set (r := rlen i) in *. set (b := bpos i) in *.
  assert (0 <= s + a) as Sa by lia.
  assert (0 < s + b - h) as Lo by lia.
  set (v := s + b - 1). set (W := Wv s n i) in *.
  pose proof (count_start_ok i (count_prev i Rs)) as So.
  destruct (count_read_x _ _ So Er)
    as (k & u & _ & Hk & _ & _ & _ & Xp & _ & Top & _ & _).
  fold r in Top.
  destruct (count_23 s n i Bd Ln Hs) as [M EW]. fold b W in M, EW.
  assert (0 < 2 ^ (s + b)) as Pb by (apply Z.pow_pos_nonneg; lia).
  assert (forall j, 0 <= j < s + b -> Z.testbit W j = Z.testbit (st_x (rd i)) (j - (s + a)))
    as Bit.
  { intros j Hj. rewrite <- (Z.mod_pow2_bits_low W (s + b) j) by lia.
    rewrite M, Z.mod_pow2_bits_low by lia. unfold Zs. fold a. apply count_bit_Z. exact Sa. }
  assert (Z.testbit W v = true) as Tv.
  { rewrite Bit by (unfold v; lia).
    replace (v - (s + a)) with (r - 1) by (unfold v; lia). exact Top. }
  destruct (count_neg_run l B (s + b - h) v (s + b + h)) as [Neg _].
  { lia. }
  { exact Ok. }
  { lia. }
  { intros e He. destruct (Hpos e He); lia. }
  { unfold v. lia. }
  { unfold v. lia. }
  { rewrite ES. exact Tv. }
  assert (reaches i b) as Ri.
  { intros b' Hb'. rewrite count_pos_b, Er in Hb' by (apply count_prev, Rs).
    cbn [option_map] in Hb'. injection Hb' as <-. fold a r. lia. }
  pose proof (count_W_top s n i b Bd ltac:(lia) Hs Ri) as Top_i. fold W in Top_i.
  rewrite (Z.add_comm b s) in Top_i.
  assert (forall j, count_A j <= count_A n -> count_A j * 100 < B) as AB.
  { intros j Hj. pose proof (count_total n) as T. rewrite count_zsum_S in T.
    assert (0 <= zsum count_A n) as Z0'.
    { refine (count_zsum_mono count_A 0 n _ (Nat.le_0_l n)).
      intros q. pose proof (count_A_ge q). lia. }
    fold B in T. lia. }
  assert (forall j, (j <= n)%nat -> count_A j <= count_A n) as Am.
  { intros j Hj. unfold count_A.
    pose proof (Z.pow_le_mono_r 2 (Z.max 0 (Z.of_nat j - 100))
      (Z.max 0 (Z.of_nat n - 100))). lia. }
  pose proof (AB i (Am i ltac:(lia))) as ABi.
  pose proof (AB (S i) (Am (S i) Hi)) as ABs.
  assert (forall j, s + b - h + 2 * B <= j <= s + b - 5 * B -> Z.testbit W j = true -> False)
    as NoBit.
  { intros j Hj Tj.
    destruct (count_neg_run l B (s + b - h) j (s + b)) as [_ Run].
    - lia.
    - exact Ok.
    - lia.
    - intros e He. destruct (Hpos e He); lia.
    - lia.
    - lia.
    - rewrite ES. exact Tj.
    - rewrite ES in Run. pose proof (count_pi_nonneg j W). lia. }
  destruct (count_reading_omega s n i Bd Ln Hs) as [_ Lv].
  assert (Z.of_nat (length (vsegs (rd i))) <= B) as LvB.
  { pose proof (count_A_ge i). lia. }
  assert (forall pre sg post, vsegs (rd i) = pre ++ sg :: post ->
    h - 2 * B - 1 <= seg_len (sg :: post) \/ seg_len (sg :: post) < 5 * B) as Segs.
  { intros pre sg post Es.
    assert (exists pre0, read_segs (rd i) = pre0 ++ sg :: post /\
      (st_aux (rd i) = false -> pre0 <> [])) as (pre0 & E0 & Ne).
    { unfold vsegs in Es. destruct (st_aux (rd i)).
      - exists pre. split; [exact Es|discriminate].
      - destruct (read_segs (rd i)) as [|hd tail].
        + destruct pre; discriminate.
        + cbn [tl] in Es. exists (hd :: pre). split; [rewrite Es; reflexivity|discriminate]. }
    destruct (coord_14 _ _ pre0 sg post r N Er E0 Ne) as (S2 & _ & Sr & First & Other).
    destruct pre0 as [|p0 pre0].
    - destruct (First eq_refl) as [_ Sv]. left. lia.
    - specialize (Other ltac:(discriminate)).
      set (Sv := seg_len (sg :: post)) in *.
      assert (0 <= r - Sv - 2) as Nn.
      { destruct (Z.le_gt_cases 0 (r - Sv - 2)) as [G|G]; [exact G|].
        rewrite Z.testbit_neg_r in Other by exact G. discriminate. }
      assert (Z.testbit W (s + b - Sv - 2) = true) as Tj.
      { rewrite Bit by lia.
        replace (s + b - Sv - 2 - (s + a)) with (r - Sv - 2) by lia. exact Other. }
      destruct (Z.lt_ge_cases (s + b - Sv - 2) (s + b - h + 2 * B)) as [L1|L1]; [left; lia|].
      destruct (Z.le_gt_cases (s + b - Sv - 2) (s + b - 5 * B)) as [L2|L2]; [|right; lia].
      exfalso. apply (NoBit (s + b - Sv - 2)); [lia|exact Tj]. }
  assert (0 <= s + b - 1) as Hbase by lia.
  destruct (count_weight_split (s + b - 1) (vc (rd i)) (s + t) (15 * B) (vsegs (rd i)))
    as (V1 & V2 & EV & DV1 & BV2).
  { exact Hbase. }
  { unfold t. Z.to_euclidean_division_equations. lia. }
  { lia. }
  { destruct (count_vc (rd i)) as [->| ->]; lia. }
  { apply count_vsegs_ok. }
  { intros pre sg post Es. specialize (Segs pre sg post Es).
    unfold t. destruct Segs as [G|G]; [left|right];
      Z.to_euclidean_division_equations; lia. }
  set (f := fun x : term => snd x <=? v).
  set (g := fun x : term => snd x <? s + t).
  pose proof (count_sum_filter f l) as E1.
  set (lo := filter f l) in *. set (rest := filter (fun x => negb (f x)) l) in *.
  pose proof (count_sum_filter g rest) as E2. pose proof (count_len_filter g rest) as N2.
  set (mid := filter g rest) in *. set (top := filter (fun x => negb (g x)) rest) in *.
  pose proof (count_len_filter f l) as N1. fold lo rest in N1.
  fold f in Neg. fold lo in Neg.
  assert (- (Z.of_nat (length lo) * 2 ^ v) <= terms_sum lo) as LoG.
  { apply count_sum_ge. apply Forall_forall. intros x Ix.
    apply filter_In in Ix. apply Z.leb_le, Ix. }
  assert ((2 ^ (s + b) | terms_sum rest)) as [R Dr].
  { apply count_sum_divide; [lia|]. apply Forall_forall. intros x Ix.
    apply filter_In in Ix. destruct Ix as [_ F]. unfold f, v in F.
    apply negb_true_iff, Z.leb_gt in F. lia. }
  set (m := - (terms_sum lo / 2 ^ (s + b))).
  assert (2 ^ (s + b) = 2 * 2 ^ v) as Ev.
  { rewrite <- Z.pow_succ_r by (unfold v; lia). f_equal. unfold v. ring. }
  assert (1 <= m <= B) as Hm.
  { unfold m. apply count_neg_quot with (Z.of_nat (length lo)).
    - exact Pb.
    - exact Neg.
    - assert (Z.of_nat (length lo) * 2 ^ v <= Z.of_nat (length lo) * 2 ^ (s + b)) as G.
      { apply Z.mul_le_mono_nonneg_l; [apply Nat2Z.is_nonneg|].
        apply Z.pow_le_mono_r; [reflexivity|]. unfold v. apply Z.le_pred_l. }
      exact (Z.le_trans _ _ _ (proj1 (Z.opp_le_mono _ _) G) LoG).
    - clear - N1 Ln0. unfold term in *. lia. }
  assert (W / 2 ^ (s + b) = - m + R) as EQ.
  { rewrite <- ES, E1, Dr, Z.div_add by lia. unfold m. ring. }
  set (j := st_j (rd (S i))).
  destruct (coord_C_step i Rs) as [_ EC]. fold b j in EC.
  pose proof (coord_12 _ _ N) as Dl. fold (dlt i) j in Dl.
  assert (0 <= j <= 2) as Hj.
  { unfold j. destruct (count_j (rd (S i))) as [J|J]; lia. }
  set (d := dlt i * 2 ^ (s + cpos (S i))).
  assert (- 2 ^ (s + b) <= d < 2 ^ (s + b)) as Hd.
  { assert (2 ^ (s + b) = 2 ^ j * 2 ^ (s + cpos (S i))) as E.
    { rewrite <- Z.pow_add_r by lia. f_equal. lia. }
    assert (0 < 2 ^ (s + cpos (S i))) as P by (apply Z.pow_pos_nonneg; lia).
    unfold d. rewrite E, <- Z.mul_opp_l. split.
    - apply Z.mul_le_mono_nonneg_r; [apply Z.lt_le_incl; exact P|apply Dl].
    - apply Z.mul_lt_mono_pos_r; [exact P|apply Dl]. }
  set (Nn := - m * 2 ^ (s + b) + d - V2).
  set (v1 := s + b + 18 * B).
  assert (0 < 2 ^ v1) as P1 by (apply Z.pow_pos_nonneg; unfold v1; lia).
  assert (- 2 ^ v1 <= Nn < 0) as HN.
  { assert (0 <= B) as B0 by lia.
    assert (1 <= B) as L0B by lia.
    assert (V2 <= B * 2 ^ (s + b - 1 + 15 * B)) as U.
    { apply Z.le_trans with (1 := proj2 BV2). apply Z.mul_le_mono_nonneg_r.
      - apply Z.pow_nonneg. lia.
      - exact LvB. }
    assert (2 ^ (s + b - 1 + 15 * B) <= 2 ^ (s + b) * 2 ^ (15 * B)) as U15.
    { rewrite <- Z.pow_add_r by lia. apply Z.pow_le_mono_r; lia. }
    assert (2 ^ v1 = 2 ^ (s + b) * 2 ^ (15 * B) * 2 ^ (3 * B)) as E18.
    { unfold v1. rewrite <- !Z.pow_add_r by lia. f_equal. ring. }
    assert (2 * B + 1 <= 2 ^ (3 * B)) as L3.
    { pose proof (count_lt_pow (2 * B + 1) ltac:(lia)) as Q1.
      pose proof (Z.pow_le_mono_r 2 (2 * B + 1) (3 * B)) as Q2.
      apply Z.le_trans with (2 ^ (2 * B + 1)); [apply Z.lt_le_incl; exact Q1|].
      apply Q2; [reflexivity|]. clear - L0B. lia. }
    assert (1 <= 2 ^ (15 * B)) as L15.
    { apply (Z.pow_le_mono_r 2 0); lia. }
    unfold Nn. apply (count_N_bound _ _ _ _ (2 ^ (15 * B)) (2 ^ (3 * B)) B).
    - exact Pb.
    - exact L15.
    - exact L3.
    - exact Hm.
    - exact Hd.
    - split; [apply BV2|].
      apply Z.le_trans with (1 := U). apply Z.mul_le_mono_nonneg_l; assumption.
    - exact E18. }
  assert (Wv s n (S i) = Nn + terms_sum mid + (terms_sum top - V1)) as ENext.
  { rewrite EW, EQ. unfold Vt. fold b. rewrite EV. fold d. unfold Nn.
    rewrite Z.mul_add_distr_l, (Z.mul_comm (2 ^ (s + b)) R), <- Dr, E2. ring. }
  assert (Forall (fun x => fst x = false /\ s + b <= snd x) mid) as Fm.
  { apply Forall_forall. intros [sg e] Ix. apply filter_In in Ix. destruct Ix as [Ix G].
    apply filter_In in Ix. destruct Ix as [Ix F]. unfold f, v in F. unfold g in G.
    cbn [fst snd] in *. apply negb_true_iff, Z.leb_gt in F. apply Z.ltb_lt in G.
    split; [|lia]. destruct sg; [|reflexivity]. specialize (Hpos e Ix).
    unfold t in G. Z.to_euclidean_division_equations. lia. }
  assert ((2 ^ (s + t) | terms_sum top - V1)) as Dtop.
  { apply Z.divide_sub_r; [|exact DV1].
    apply count_sum_divide; [unfold t; Z.to_euclidean_division_equations; lia|].
    apply Forall_forall. intros x Ix. apply filter_In in Ix. destruct Ix as [_ G].
    unfold g in G. apply negb_true_iff, Z.ltb_ge in G. exact G. }
  assert (terms_ok mid) as Om.
  { apply count_Forall_filter, count_Forall_filter, Ok. }
  destruct (count_negs mid Om) as [Ng No].
  { eapply Forall_impl; [|exact Fm]. intros x Hx. apply Hx. }
  pose proof (count_W_top s n (S i) t Bd Hi Hs Reach) as TopS.
  rewrite (Z.add_comm t s), ENext, count_pi_periodic in TopS by exact Dtop.
  assert (0 <= s + t - v1) as Hh'.
  { unfold v1, t. Z.to_euclidean_division_equations. lia. }
  assert (s + t - v1 <= pi_t (s + t) Nn) as PN.
  { replace (s + t) with (v1 + (s + t - v1)) at 2 by ring.
    rewrite count_pi_split by (try exact Hh'; unfold v1; lia).
    assert (Nn / 2 ^ v1 = -1) as ->.
    { symmetry. apply Z.div_unique with (Nn + 2 ^ v1); lia. }
    rewrite count_pi_neg1 by exact Hh'. pose proof (count_pi_nonneg v1 Nn). lia. }
  pose proof (count_pi_add (s + t) (Nn + terms_sum mid) (- terms_sum mid)) as A.
  replace (Nn + terms_sum mid + - terms_sum mid) with Nn in A by ring.
  pose proof (count_pi_ones (s + t) (- terms_sum mid) Ng) as O.
  assert (31 * B <= s + t - v1 - B) as Big.
  { unfold v1, t. Z.to_euclidean_division_equations. lia. }
  lia.
Qed.
