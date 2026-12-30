From BusyCoq Require Import W28Defs W28Init W28Coord.
From Coq Require Import ZArith List Bool Lia.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.

Definition length_ok (i : nat) : Prop :=
  exists z r, reading i = Some z /\ st_r z = Some r /\ r * 10 ^ 12 <= st_M z.

Definition bounded (n : nat) : Prop := forall i, (i < n)%nat -> length_ok i.

Definition Mz (i : nat) : Z := st_M (rd i).
Definition Kz (i : nat) : Z := st_K (rd i).
Definition Lz (i : nat) : Z := st_L (rd i).
Definition xz (i : nat) : Z := st_x (rd i).
Definition ux (i : nat) : Z := xz i / 2 ^ rlen i.
Definition is_main (i : nat) : Prop := st_aux (rd i) = false.

Fixpoint round_info (i : nat) : nat * mark :=
  match i with
  | O => (O, st_h (rd 0))
  | S j =>
    let p := round_info j in
    if st_aux (rd (S j)) then p
    else (match snd p with mark_S => S (fst p) | _ => O end, st_h (rd (S j)))
  end.

Definition zc (i : nat) : nat := fst (round_info i).

Definition next_main (i i' : nat) : Prop :=
  is_main i /\ is_main i' /\ reading i' <> None /\
  (i' = S i \/ (i' = S (S i) /\ st_aux (rd (S i)) = true)).

Fixpoint lam_num (z : nat) : Z :=
  match z with
  | O => 3
  | S y => 3 * (5 ^ (Z.of_nat y + 1) - lam_num y)
  end.

Definition lam_den (z : nat) : Z := 5 ^ (Z.of_nat z + 1).

Lemma reading_from_first_S n :
  reading_from_first (S n) =
  match reading_from_first n with Some z => next z | None => None end.
Proof. reflexivity. Qed.

Lemma reading_S i :
  reading (S i) = match reading i with Some z => next z | None => None end.
Proof.
  unfold reading. rewrite Nat.add_succ_r. apply reading_from_first_S.
Qed.

Lemma reading_0_next w : reading 0 = Some w -> exists z, next z = Some w.
Proof.
  unfold reading. change (origin + 0)%nat with (S 79).
  rewrite reading_from_first_S. destruct (reading_from_first 79) as [z|].
  - intro H. exists z. exact H.
  - discriminate.
Qed.

#[local] Opaque reading reading_from_first origin.

Lemma rd_some i z : reading i = Some z -> rd i = z.
Proof. intro H. unfold rd. rewrite H. reflexivity. Qed.

Lemma pow2_pos a : 0 <= a -> 0 < 2 ^ a.
Proof. intro. apply Z.pow_pos_nonneg; lia. Qed.

Lemma pow2_le a b : a <= b -> 2 ^ a <= 2 ^ b.
Proof. intro. apply Z.pow_le_mono_r; lia. Qed.

Lemma pow2_lt a b : 0 <= b -> a < b -> 2 ^ a < 2 ^ b.
Proof.
  intros Hb Hab. destruct (Z_lt_le_dec a 0) as [Ha|Ha].
  - rewrite (Z.pow_neg_r 2 a) by lia. apply pow2_pos. lia.
  - apply Z.pow_lt_mono_r; lia.
Qed.

Lemma pow2_up a k : 0 <= a -> 0 <= k -> 2 ^ (a + k) = 2 ^ k * 2 ^ a.
Proof. intros. rewrite Z.pow_add_r by lia. ring. Qed.

Lemma pow2_double a : 0 <= a -> 2 ^ (a + 1) = 2 * 2 ^ a.
Proof. intro. rewrite pow2_up by lia. reflexivity. Qed.

Lemma pow2_below b k n : 0 <= b -> 0 <= k -> b < 2 ^ k -> 0 < n -> b ^ n < 2 ^ (n * k).
Proof.
  intros Hb Hk Hlt Hn. rewrite (Z.mul_comm n k), Z.pow_mul_r by lia.
  apply Z.pow_lt_mono_l; lia.
Qed.

Lemma pow2_root b k n t :
  0 <= b -> 0 <= k -> 0 < n -> n * k <= t -> 2 ^ t <= b ^ n -> 2 ^ k <= b.
Proof.
  intros Hb Hk Hn Ht Hpow. destruct (Z_lt_le_dec b (2 ^ k)) as [Hlt|]; [|assumption].
  pose proof (pow2_below b k n Hb Hk Hlt Hn).
  pose proof (pow2_le (n * k) t Ht). lia.
Qed.

Lemma pow2_power b k n :
  0 <= k -> 0 <= n -> 2 ^ k <= b -> 2 ^ (k * n) <= b ^ n.
Proof.
  intros Hk Hn Hle. rewrite Z.pow_mul_r by lia.
  apply Z.pow_le_mono_l. split; [|assumption].
  apply Z.pow_nonneg. lia.
Qed.

Lemma lam_den_S y : lam_den (S y) = 5 * lam_den y.
Proof.
  unfold lam_den. rewrite Nat2Z.inj_succ.
  replace (Z.succ (Z.of_nat y) + 1) with (Z.succ (Z.of_nat y + 1)) by lia.
  apply Z.pow_succ_r. lia.
Qed.

Lemma lam_num_S y : lam_num (S y) = 3 * (lam_den y - lam_num y).
Proof. reflexivity. Qed.

Lemma lam_range z : 0 < lam_den z /\ 0 <= lam_num z <= lam_den z.
Proof.
  induction z as [|y IH].
  - change (lam_den 0) with 5. change (lam_num 0) with 3. lia.
  - rewrite lam_den_S, lam_num_S. lia.
Qed.

Lemma lam_tight y :
  3264 * lam_den (S (S y)) <= 10000 * lam_num (S (S y)) <= 4560 * lam_den (S (S y)).
Proof.
  induction y as [|y IH].
  - change (lam_den 2) with 125. change (lam_num 2) with 57. lia.
  - rewrite (lam_den_S (S (S y))), (lam_num_S (S (S y))). lia.
Qed.

Lemma len_16 z :
  (2 <= z)%nat ->
  326 * lam_den z <= 1000 * lam_num z <= 457 * lam_den z.
Proof.
  intro Hz. destruct z as [|[|y]]; try lia.
  pose proof (lam_tight y). pose proof (lam_range (S (S y))). lia.
Qed.

Definition ratio_ok (z : nat) (M K : Z) : Prop :=
  Z.abs (K * lam_den z - lam_num z * M) * 10 ^ 9 < M * lam_den z.

Lemma ratio_bounds z M K lo hi :
  0 < M -> ratio_ok z M K ->
  lo * lam_den z <= 10000000 * lam_num z <= hi * lam_den z ->
  (lo - 1) * M < 10000000 * K < (hi + 1) * M.
Proof.
  intros HM Hr [Hlo Hhi]. unfold ratio_ok in Hr.
  destruct (lam_range z) as [Hd _].
  apply (Z.mul_le_mono_nonneg_r _ _ M) in Hlo; [|lia].
  apply (Z.mul_le_mono_nonneg_r _ _ M) in Hhi; [|lia].
  split; apply (Z.mul_lt_mono_pos_l (lam_den z) _ _ Hd); lia.
Qed.

Lemma ratio_cases z M K :
  0 < M -> ratio_ok z M K ->
  239 * M < 1000 * K /\ 1000 * K < 601 * M /\
  (z = 0%nat -> 5999999 * M < 10000000 * K) /\
  (z = 1%nat -> 1000 * K < 241 * M) /\
  (z <> 1%nat -> 325 * M < 1000 * K).
Proof.
  intros HM Hr. destruct z as [|[|y]].
  - pose proof (ratio_bounds 0 M K 6000000 6000000 HM Hr) as H.
    change (lam_den 0) with 5 in H. change (lam_num 0) with 3 in H.
    specialize (H ltac:(lia)). repeat split; intros; lia.
  - pose proof (ratio_bounds 1 M K 2400000 2400000 HM Hr) as H.
    change (lam_den 1) with 25 in H. change (lam_num 1) with 6 in H.
    specialize (H ltac:(lia)). repeat split; intros; lia.
  - pose proof (ratio_bounds (S (S y)) M K 3264000 4560000 HM Hr) as H.
    pose proof (lam_tight y) as Ht. specialize (H ltac:(lia)).
    repeat split; intros; lia.
Qed.

Lemma ratio_step_S z M K K' L' :
  10 ^ 31 < M -> ratio_ok z M K ->
  Z.abs (2 * L' - (2 * (M - K) + 5 * K)) * 10 ^ 12 <= 60 * M ->
  Z.abs (4 * K' - 3 * (2 * (M - K))) * 10 ^ 12 <= 120 * M ->
  ratio_ok (S z) (K' + L') K'.
Proof.
  intros HM Hr HL HK. unfold ratio_ok in *.
  rewrite lam_den_S, lam_num_S.
  destruct (lam_range z) as [Hd [Hn0 Hn1]].
  set (d := lam_den z) in *. set (n := lam_num z) in *.
  set (a := 4 * K' - 3 * (2 * (M - K))) in *.
  set (b := 2 * L' - (2 * (M - K) + 5 * K)) in *.
  assert (HX : 4 * (K' * (5 * d) - 3 * (d - n) * (K' + L')) =
    -30 * (K * d - n * M) + 5 * (d * a) - 3 * ((d - n) * (a + 2 * b)))
    by (unfold a, b; ring).
  assert (HY : 4 * ((K' + L') * (5 * d)) = 50 * (M * d) + 5 * (d * a) + 10 * (d * b))
    by (unfold a, b; ring).
  assert (Ha : Z.abs (d * a) * 10 ^ 12 <= d * (120 * M)).
  { rewrite Z.abs_mul, (Z.abs_eq d), <- Z.mul_assoc by lia.
    apply Z.mul_le_mono_nonneg_l; lia. }
  assert (Hb : Z.abs (d * b) * 10 ^ 12 <= d * (60 * M)).
  { rewrite Z.abs_mul, (Z.abs_eq d), <- Z.mul_assoc by lia.
    apply Z.mul_le_mono_nonneg_l; lia. }
  assert (Hc : Z.abs ((d - n) * (a + 2 * b)) * 10 ^ 12 <= d * (240 * M)).
  { rewrite Z.abs_mul, (Z.abs_eq (d - n)), <- Z.mul_assoc by lia.
    apply Z.mul_le_mono_nonneg; lia. }
  assert (HMd : 0 < M * d) by (apply Z.mul_pos_pos; lia).
  lia.
Qed.

Lemma ratio_step_blank M K K' L' :
  10 ^ 31 < M -> 0 <= K ->
  Z.abs (2 * L' - (2 * (M - K) + 5 * K)) * 10 ^ 12 <= 60 * M ->
  Z.abs (4 * K' - 3 * (2 * (M - K) + 5 * K)) * 10 ^ 12 <= 120 * M ->
  ratio_ok 0 (K' + L') K'.
Proof.
  intros HM HK0 HL HK. unfold ratio_ok.
  change (lam_den 0) with 5. change (lam_num 0) with 3. lia.
Qed.

Definition segs_ok (l : list segment) : Prop :=
  Forall (fun s => 2 <= fst s /\ Z.even (fst s) = true) l.

Lemma len_parse_pos_spec n : forall z l u,
  0 <= z -> Z.even z = true -> parse_pos n z = Some (l, u) ->
  segs_ok l /\ 0 <= u /\
  (exists w, 0 <= w < 2 ^ (seg_len l - z) /\ Zpos n = w + u * 2 ^ (seg_len l - z)) /\
  snd (List.last l (0, qd1)) <> qd1 /\
  exists d c t, l = (d, c) :: t /\ z + 2 <= d /\
    seg_k (d, c) = z + nu2_pos n + 1 /\ seg_k (d, c) <= d.
Proof.
  induction n as [n IH] using (Wf_nat.induction_ltof1 positive Pos.to_nat).
  unfold Wf_nat.ltof in IH.
  intros z l u Hz He Hp.
  assert (He2 : Z.even (z + 2) = true) by (rewrite Z.even_add, He; reflexivity).
  assert (Hlast : forall (d : Z) (c : qdigit) (u0 : Z) (w : Z),
    c <> qd1 -> 0 <= u0 -> 0 <= w < 4 -> d = z + 2 -> l = [(d, c)] -> u = u0 ->
    Zpos n = 4 * u0 + w -> seg_k (d, c) = z + nu2_pos n + 1 -> seg_k (d, c) <= d ->
    segs_ok l /\ 0 <= u /\
    (exists w0, 0 <= w0 < 2 ^ (seg_len l - z) /\ Zpos n = w0 + u * 2 ^ (seg_len l - z)) /\
    snd (List.last l (0, qd1)) <> qd1 /\
    exists d0 c0 t, l = (d0, c0) :: t /\ z + 2 <= d0 /\
      seg_k (d0, c0) = z + nu2_pos n + 1 /\ seg_k (d0, c0) <= d0).
  { intros d c u0 w Hc Hu Hw Hd Hl Hu0 Hn Hk Hkd. subst l u.
    assert (Hq : seg_len [(d, c)] - z = 2) by (simpl seg_len; lia).
    split; [|split; [|split; [|split]]].
    - constructor; [|constructor]. simpl. rewrite Hd. split; [lia|assumption].
    - assumption.
    - exists w. rewrite Hq. change (2 ^ 2) with 4.
      split; [exact Hw|]. rewrite Hn. ring.
    - exact Hc.
    - exists d, c, []. repeat split; try assumption; lia. }
  destruct n as [[m|m|]|[m|m|]|]; cbn [parse_pos] in Hp.
  - injection Hp as Hl Hu.
    apply (Hlast (z + 2) qd3 (Zpos m) 3);
      [discriminate|lia|lia|reflexivity|symmetry; exact Hl|symmetry; exact Hu
      |reflexivity|unfold seg_k; cbn [fst snd nu2_pos]; lia
      |unfold seg_k; cbn [fst snd]; lia].
  - destruct (parse_pos m 0) as [[l' u']|] eqn:Hm; [|discriminate].
    injection Hp as Hl Hu. subst l u.
    assert (Hm4 : (Pos.to_nat m < Pos.to_nat (xI (xO m)))%nat)
      by (rewrite Pos2Nat.inj_xI, Pos2Nat.inj_xO; lia).
    destruct (IH m Hm4 0 l' u' ltac:(lia) eq_refl Hm)
      as (Hok & Hu' & (w & Hw & Heq) & Hlst & (d & c & t & Hl' & Hd & _ & _)).
    rewrite Z.sub_0_r in Hw, Heq.
    assert (Hq : seg_len ((z + 2, qd1) :: l') - z = seg_len l' + 2)
      by (cbn [seg_len]; lia).
    assert (Hs : 0 <= seg_len l').
    { rewrite Hl'. cbn [seg_len].
      assert (Ht : forall s, segs_ok s -> 0 <= seg_len s).
      { induction 1 as [|[d0 c0] s0 [H0 _] _ IHs]; cbn [seg_len fst] in *; lia. }
      rewrite Hl' in Hok. apply Forall_inv_tail in Hok. apply Ht in Hok. lia. }
    split; [|split; [|split; [|split]]].
    + constructor; [|assumption]. simpl. split; [lia|assumption].
    + assumption.
    + exists (4 * w + 1). rewrite Hq, pow2_up by lia. change (2 ^ 2) with 4.
      change (Z.pos (xI (xO m))) with (4 * Z.pos m + 1). lia.
    + rewrite Hl' in Hlst |- *. exact Hlst.
    + exists (z + 2), qd1, l'. split; [reflexivity|].
      unfold seg_k. cbn [fst snd nu2_pos]. lia.
  - injection Hp as Hl Hu.
    apply (Hlast (z + 2) qd3 0 3);
      [discriminate|lia|lia|reflexivity|symmetry; exact Hl|symmetry; exact Hu
      |reflexivity|unfold seg_k; cbn [fst snd nu2_pos]; lia
      |unfold seg_k; cbn [fst snd]; lia].
  - injection Hp as Hl Hu.
    apply (Hlast (z + 2) qd2 (Zpos m) 2);
      [discriminate|lia|lia|reflexivity|symmetry; exact Hl|symmetry; exact Hu
      |reflexivity
      |unfold seg_k; cbn [fst snd nu2_pos]; lia
      |unfold seg_k; cbn [fst snd]; lia].
  - assert (Hm4 : (Pos.to_nat m < Pos.to_nat (xO (xO m)))%nat).
    { rewrite !Pos2Nat.inj_xO. pose proof (Pos2Nat.is_pos m). lia. }
    destruct (IH m Hm4 (z + 2) l u ltac:(lia) He2 Hp)
      as (Hok & Hu' & (w & Hw & Heq) & Hlst & (d & c & t & Hl' & Hd & Hk & Hkd)).
    assert (Hs : z + 2 <= seg_len l).
    { rewrite Hl'. cbn [seg_len].
      assert (Ht : forall s, segs_ok s -> 0 <= seg_len s).
      { induction 1 as [|[d0 c0] s0 [H0 _] _ IHs]; cbn [seg_len fst] in *; lia. }
      rewrite Hl' in Hok. apply Forall_inv_tail in Hok. apply Ht in Hok. lia. }
    split; [assumption|split; [assumption|split; [|split; [assumption|]]]].
    + exists (4 * w).
      replace (seg_len l - z) with (seg_len l - (z + 2) + 2) by lia.
      rewrite pow2_up by lia. change (2 ^ 2) with 4.
      change (Z.pos (xO (xO m))) with (4 * Z.pos m). lia.
    + exists d, c, t. cbn [nu2_pos]. repeat split; try assumption; lia.
  - injection Hp as Hl Hu.
    apply (Hlast (z + 2) qd2 0 2);
      [discriminate|lia|lia|reflexivity|symmetry; exact Hl|symmetry; exact Hu
      |reflexivity|unfold seg_k; cbn [fst snd nu2_pos]; lia
      |unfold seg_k; cbn [fst snd]; lia].
  - discriminate.
Qed.

Lemma segs_len l : segs_ok l -> 0 <= seg_len l /\ Z.even (seg_len l) = true.
Proof.
  induction 1 as [|[d c] t [H2 He] _ [IH0 IHe]]; cbn [seg_len fst] in *.
  - split; [lia|reflexivity].
  - split; [lia|]. rewrite Z.even_add, He, IHe. reflexivity.
Qed.

Lemma parse_data a l u :
  parse a = Some (l, u) ->
  0 < a /\ segs_ok l /\ 2 <= seg_len l /\ Z.even (seg_len l) = true /\ 0 <= u /\
  (exists w, 0 <= w < 2 ^ seg_len l /\ a = w + u * 2 ^ seg_len l) /\
  snd (List.last l (0, qd1)) <> qd1 /\
  exists d c t, l = (d, c) :: t /\ 2 <= d /\
    seg_k (d, c) = nu2 a + 1 /\ seg_k (d, c) <= d.
Proof.
  destruct a as [|n|n]; try discriminate. cbn [parse]. intro Hp.
  destruct (len_parse_pos_spec n 0 l u ltac:(lia) eq_refl Hp)
    as (Hok & Hu & (w & Hw & Heq) & Hlst & (d & c & t & Hl & Hd & Hk & Hkd)).
  rewrite Z.sub_0_r in Hw, Heq.
  destruct (segs_len l Hok) as [_ Hev].
  assert (Hq : 2 <= seg_len l).
  { rewrite Hl. cbn [seg_len]. rewrite Hl in Hok.
    apply Forall_inv_tail in Hok. apply segs_len in Hok. lia. }
  split; [lia|]. repeat split; try assumption.
  - exists w. split; assumption.
  - exists d, c, t. cbn [nu2]. repeat split; try assumption; lia.
Qed.

Lemma seg_k_range d c : 2 <= d -> Z.even d = true ->
  1 <= seg_k (d, c) <= d /\ 3 * d <= 2 * carry_j (seg_k (d, c)) + 2 /\
  2 <= carry_j (seg_k (d, c)).
Proof.
  intros Hd He. apply Z.even_spec in He. destruct He as [h Hh].
  unfold carry_j, seg_k. cbn [fst snd]. destruct c; lia.
Qed.

Lemma seg_sum_bounds l : segs_ok l -> forall c, 1 <= c <= 3 ->
  0 <= seg_sum c l <= 2 ^ (5 * seg_len l / 2 + 3) /\ Z.even (seg_sum c l) = true.
Proof.
  induction 1 as [|[d g] t [H2 He] Ht IH]; intros c Hc.
  - cbn [seg_sum seg_len]. split; [|reflexivity].
    split; [lia|]. apply Z.pow_nonneg. lia.
  - cbn [fst] in H2, He. cbn [seg_sum seg_len].
    destruct (IH 1 ltac:(lia)) as [[Hs0 Hs1] Hse].
    destruct (segs_len t Ht) as [Ht0 Hte].
    destruct (seg_k_range d g H2 He) as [Hk _].
    apply Z.even_spec in He. destruct He as [a Ha].
    apply Z.even_spec in Hte. destruct Hte as [b Hb].
    set (k := seg_k (d, g)) in *.
    replace (3 * (d + seg_len t) / 2) with (3 * a + 3 * b) by lia.
    replace (5 * (d + seg_len t) / 2 + 3) with (5 * a + 5 * b + 2 + 1) by lia.
    replace (5 * seg_len t / 2 + 3) with (5 * b + 3) in Hs1 by lia.
    assert (Hk2 : 2 ^ 3 <= 2 ^ (k + 2)) by (apply pow2_le; lia).
    change (2 ^ 3) with 8 in Hk2.
    assert (Hterm : 2 ^ (3 * a + 3 * b) * (2 ^ (k + 2) - c) <= 2 ^ (5 * a + 5 * b + 2)).
    { apply Z.le_trans with (2 ^ (3 * a + 3 * b) * 2 ^ (k + 2)).
      - apply Z.mul_le_mono_nonneg_l; [apply Z.pow_nonneg|]; lia.
      - rewrite <- Z.pow_add_r by lia. apply pow2_le. lia. }
    assert (Hrest : 2 ^ (5 * b + 3) <= 2 ^ (5 * a + 5 * b + 2)) by (apply pow2_le; lia).
    assert (Hpos : 0 <= 2 ^ (3 * a + 3 * b) * (2 ^ (k + 2) - c)).
    { apply Z.mul_nonneg_nonneg; [apply Z.pow_nonneg|]; lia. }
    split.
    + rewrite (pow2_double (5 * a + 5 * b + 2)) by lia. lia.
    + rewrite Z.even_add, Z.even_mul, Z.even_pow by lia. rewrite Hse.
      replace (0 <? 3 * a + 3 * b) with true by (symmetry; apply Z.ltb_lt; lia).
      reflexivity.
Qed.

Lemma eta_cases l :
  snd (List.last l (0, qd1)) <> qd1 -> seg_eta l = 1 \/ seg_eta l = 4.
Proof.
  intro H. unfold seg_eta.
  match goal with |- context [match ?x with _ => _ end] => destruct x eqn:E end;
    [elim H; exact E|left; reflexivity|right; reflexivity].
Qed.

Lemma read_e_bounds l :
  segs_ok l -> snd (List.last l (0, qd1)) <> qd1 ->
  1 <= read_e l <= 2 ^ (5 * seg_len l / 2 + 4) /\
  Z.even (read_e l) = Z.even (seg_eta l).
Proof.
  intros Hok Hl. unfold read_e.
  destruct (seg_sum_bounds l Hok 3 ltac:(lia)) as [Hs He].
  destruct (segs_len l Hok) as [H0 _].
  pose proof (eta_cases l Hl) as Heta.
  assert (H3 : 2 ^ 3 <= 2 ^ (5 * seg_len l / 2 + 3)) by (apply pow2_le; lia).
  change (2 ^ 3) with 8 in H3.
  replace (5 * seg_len l / 2 + 4) with (5 * seg_len l / 2 + 3 + 1) by lia.
  rewrite pow2_double by lia. split; [lia|].
  rewrite Z.even_add, He. destruct (Z.even (seg_eta l)); reflexivity.
Qed.

Lemma read_fits_tail M q : q + 2 <= M -> forall l d v t,
  segs_ok l -> 0 <= v <= 2 ^ (d - M + t + 2) -> 2 <= t -> 3 * t <= 2 * (d - M) ->
  t + seg_len l = q -> read_fits false d v l = true.
Proof.
  intro Hq. induction l as [|[ds g] tl IH]; intros d v t Hok Hv Ht Hd Hsum;
    cbn [read_fits seg_len] in *.
  - apply Z.leb_le. apply Z.le_trans with (2 := pow2_le (d - M + t + 2) d ltac:(lia)).
    lia.
  - pose proof (Forall_inv Hok) as [H2 He]. apply Forall_inv_tail in Hok.
    cbn [fst] in H2, He. destruct (segs_len tl Hok) as [Htl _].
    destruct (seg_k_range ds g H2 He) as (Hk & Hj & Hj2).
    cbn [snd]. set (k := seg_k (ds, g)) in *. set (j := carry_j k) in *.
    unfold add_v, carry_d, carry_v. fold j. set (w := v + 2 * (2 ^ k - 1)).
    set (e := d - M + t + ds) in *.
    assert (Hk2 : 2 ^ 1 <= 2 ^ k) by (apply pow2_le; lia).
    change (2 ^ 1) with 2 in Hk2.
    assert (Hj4 : 2 ^ 2 <= 2 ^ j) by (apply pow2_le; lia).
    change (2 ^ 2) with 4 in Hj4.
    assert (Hw : 2 <= w <= 2 ^ (e + 1)).
    { unfold w. split; [lia|].
      pose proof (pow2_le (d - M + t + 2) e ltac:(unfold e; lia)).
      pose proof (pow2_le (k + 1) e ltac:(unfold e; lia)) as Hke.
      rewrite pow2_double in Hke by lia.
      rewrite pow2_double by (unfold e; lia). lia. }
    assert (Hwd : 2 * w <= 2 ^ d).
    { pose proof (pow2_le (e + 2) d ltac:(unfold e; lia)) as Hle.
      replace (e + 2) with (e + 1 + 1) in Hle by lia.
      rewrite pow2_double in Hle by (unfold e; lia). lia. }
    assert (Hv' : 0 <= (2 * w - 1) * 2 ^ j + 1 <= 2 ^ (e + 2 + j)).
    { split.
      - apply Z.add_nonneg_nonneg; [apply Z.mul_nonneg_nonneg|]; lia.
      - replace (e + 2 + j) with (e + 1 + j + 1) by lia.
        rewrite pow2_double, Z.pow_add_r by (unfold e; lia).
        assert (w * 2 ^ j <= 2 ^ (e + 1) * 2 ^ j)
          by (apply Z.mul_le_mono_nonneg_r; lia).
        lia. }
    assert (Hlt : (2 * w - 1) * 2 ^ j + 1 + 2 < 2 ^ (d + j + 1)).
    { replace (d + j + 1) with (d + 1 + j) by lia.
      rewrite Z.pow_add_r, pow2_double by lia.
      assert ((2 * w - 1) * 2 ^ j <= (2 * 2 ^ d - 3) * 2 ^ j)
        by (apply Z.mul_le_mono_nonneg_r; lia).
      lia. }
    set (v' := (2 * w - 1) * 2 ^ j + 1) in *.
    apply andb_true_intro. split; [apply andb_true_intro; split|].
    + apply Z.leb_le. lia.
    + apply Z.ltb_lt. exact Hlt.
    + assert (Hsum' : t + ds + seg_len tl = q) by lia.
      assert (HX : 2 ^ (e + 2 + j + 1) = 2 * 2 ^ (e + 2 + j))
        by (apply pow2_double; unfold e; lia).
      assert (HX4 : 4 <= 2 ^ (e + 2 + j)).
      { apply (pow2_le 2). unfold e. lia. }
      assert (HXX : 2 ^ (e + 2 + j + 1 + 1) = 2 * 2 ^ (e + 2 + j + 1))
        by (apply pow2_double; unfold e; lia).
      assert (Hexp : d + j + 1 - M + (t + ds) + 2 = e + 2 + j + 1)
        by (unfold e; lia).
      destruct g.
      * apply (IH _ _ (t + ds)); try assumption; try lia; rewrite Hexp; lia.
      * apply (IH _ _ (t + ds)); try assumption; try lia; rewrite Hexp; lia.
      * apply (IH _ _ (t + ds)); try assumption; try lia.
        replace (d + j + 1 + 1 - M + (t + ds) + 2) with (e + 2 + j + 1 + 1)
          by (unfold e; lia).
        lia.
Qed.

Lemma read_fits_ok M l :
  segs_ok l -> seg_len l + 2 <= M -> read_fits true M 0 l = true.
Proof.
  intros Hok Hq. destruct l as [|[ds g] tl]; cbn [read_fits seg_len] in *.
  - apply Z.leb_le. apply Z.pow_nonneg. lia.
  - pose proof (Forall_inv Hok) as [H2 He]. apply Forall_inv_tail in Hok.
    cbn [fst] in H2, He. destruct (segs_len tl Hok) as [Htl _].
    destruct (seg_k_range ds g H2 He) as (Hk & Hj & Hj2).
    cbn [snd]. set (k := seg_k (ds, g)) in *. set (j := carry_j k) in *.
    unfold add_v, carry_d, carry_v. fold j. set (w := 2 ^ (k + 1) - 1).
    assert (Hk2 : 2 ^ 2 <= 2 ^ (k + 1)) by (apply pow2_le; lia).
    change (2 ^ 2) with 4 in Hk2.
    assert (Hj4 : 2 ^ 2 <= 2 ^ j) by (apply pow2_le; lia).
    change (2 ^ 2) with 4 in Hj4.
    assert (Hw : 3 <= w <= 2 ^ (ds + 1)).
    { unfold w. pose proof (pow2_le (k + 1) (ds + 1) ltac:(lia)). lia. }
    assert (Hwd : 2 * w <= 2 ^ M).
    { pose proof (pow2_le (ds + 1 + 1) M ltac:(lia)) as Hle.
      rewrite pow2_double in Hle by lia. lia. }
    assert (Hv' : 0 <= (2 * w - 1) * 2 ^ j + 1 <= 2 ^ (ds + 2 + j)).
    { split.
      - apply Z.add_nonneg_nonneg; [apply Z.mul_nonneg_nonneg|]; lia.
      - replace (ds + 2 + j) with (ds + 1 + j + 1) by lia.
        rewrite pow2_double, Z.pow_add_r by lia.
        assert (w * 2 ^ j <= 2 ^ (ds + 1) * 2 ^ j)
          by (apply Z.mul_le_mono_nonneg_r; lia).
        lia. }
    assert (Hlt : (2 * w - 1) * 2 ^ j + 1 + 2 < 2 ^ (M + j + 1)).
    { replace (M + j + 1) with (M + 1 + j) by lia.
      rewrite Z.pow_add_r, pow2_double by lia.
      assert ((2 * w - 1) * 2 ^ j <= (2 * 2 ^ M - 3) * 2 ^ j)
        by (apply Z.mul_le_mono_nonneg_r; lia).
      lia. }
    set (v' := (2 * w - 1) * 2 ^ j + 1) in *.
    apply andb_true_intro. split; [apply andb_true_intro; split|].
    + apply Z.leb_le. lia.
    + apply Z.ltb_lt. exact Hlt.
    + assert (HX : 2 ^ (ds + 2 + j + 1) = 2 * 2 ^ (ds + 2 + j))
        by (apply pow2_double; lia).
      assert (HX4 : 4 <= 2 ^ (ds + 2 + j)) by (apply (pow2_le 2); lia).
      assert (HXX : 2 ^ (ds + 2 + j + 1 + 1) = 2 * 2 ^ (ds + 2 + j + 1))
        by (apply pow2_double; lia).
      assert (Hexp : M + j + 1 - M + ds + 2 = ds + 2 + j + 1) by lia.
      destruct g.
      * apply (read_fits_tail M (ds + seg_len tl) Hq _ _ _ ds);
          try assumption; try lia; rewrite Hexp; lia.
      * apply (read_fits_tail M (ds + seg_len tl) Hq _ _ _ ds);
          try assumption; try lia; rewrite Hexp; lia.
      * apply (read_fits_tail M (ds + seg_len tl) Hq _ _ _ ds);
          try assumption; try lia.
        replace (M + j + 1 + 1 - M + ds + 2) with (ds + 2 + j + 1 + 1) by lia.
        lia.
Qed.

Lemma read_ok z l u :
  parse (st_A z) = Some (l, u) -> seg_len l + 2 <= st_M z -> seg_len l < st_p z ->
  st_A z < 2 ^ st_p z -> 2 ^ seg_len l <= st_A z ->
  read z = Some (ReadResult (rd_q z) (st_A z / 2 ^ seg_len l) (rd_D z) (rd_e z)) /\
  1 <= st_A z / 2 ^ seg_len l < 2 ^ (st_p z - seg_len l).
Proof.
  intros Hp HM Hqp HA Hlo.
  destruct (parse_data _ _ _ Hp)
    as (_ & Hok & Hq & _ & Hu0 & (w & Hw & Heq) & _ & _).
  assert (HQ : 0 < 2 ^ seg_len l) by (apply pow2_pos; lia).
  assert (Hdiv : u = st_A z / 2 ^ seg_len l).
  { apply Z.div_unique with w; [left; assumption|]. rewrite Heq at 1. ring. }
  assert (Hu1 : 1 <= st_A z / 2 ^ seg_len l).
  { apply Z.div_le_lower_bound; [assumption|]. rewrite Z.mul_1_r. assumption. }
  assert (Hu2 : st_A z / 2 ^ seg_len l < 2 ^ (st_p z - seg_len l)).
  { apply Z.div_lt_upper_bound; [assumption|].
    rewrite <- Z.pow_add_r by lia.
    replace (seg_len l + (st_p z - seg_len l)) with (st_p z) by lia. assumption. }
  split; [|split; assumption].
  unfold read, rd_q, rd_D, rd_e, read_segs. rewrite Hp.
  rewrite read_fits_ok by assumption.
  replace (seg_len l <? st_p z) with true by (symmetry; apply Z.ltb_lt; assumption).
  replace (0 <? u) with true by (symmetry; apply Z.ltb_lt; lia).
  replace (u <? 2 ^ (st_p z - seg_len l)) with true
    by (symmetry; apply Z.ltb_lt; lia).
  cbn [andb]. rewrite Hdiv. reflexivity.
Qed.

Lemma len_nu2_double a : 0 < a -> nu2 (2 * a) = 1 + nu2 a.
Proof. destruct a; intro; try lia. reflexivity. Qed.

Lemma len_nu2_shift o n : 0 < o -> Z.odd o = true -> 0 <= n -> nu2 (2 ^ n * o) = n.
Proof.
  intros Ho Hodd Hn. revert n Hn. apply natlike_ind.
  - rewrite Z.pow_0_r, Z.mul_1_l. destruct o as [|p|p]; try lia.
    destruct p; [reflexivity|discriminate|reflexivity].
  - intros n Hn IH. rewrite Z.pow_succ_r, <- Z.mul_assoc by assumption.
    rewrite len_nu2_double, IH; [lia|].
    apply Z.mul_pos_pos; [apply pow2_pos|]; assumption.
Qed.

Lemma ret_some d v a z : ret d v a = Some z -> z = ret_start d v a.
Proof.
  unfold ret. destruct (_ && _); intro H; [|discriminate].
  injection H as H. symmetry. exact H.
Qed.

Lemma ret_ok d v a :
  2 <= d -> 0 < v <= 3 * 2 ^ (d - 2) -> 2 <= a ->
  exists z, ret d v a = Some z /\ st_aux z = false /\ st_K z = a / 2 /\
    st_L z = d + 1 + a mod 2 /\ 2 ^ (st_L z - 4) <= st_x z <= 2 ^ st_L z /\
    start_in_range z = true.
Proof.
  intros Hd Hv Ha.
  assert (HJ : 1 <= a / 2) by lia.
  assert (Hb : 0 <= a mod 2 <= 1) by lia.
  set (J := a / 2) in *. set (b := a mod 2) in *.
  set (P := 2 ^ (d - 2)) in *.
  assert (HP : 0 < P) by (apply pow2_pos; lia).
  assert (H0 : 2 ^ d = 4 * P).
  { unfold P. change 4 with (2 ^ 2). rewrite <- pow2_up by lia. f_equal. lia. }
  assert (H1 : 2 ^ (d + 1) = 8 * P) by (rewrite pow2_double by lia; lia).
  set (o := 2 ^ (d + 1) - 2 * v + 1).
  assert (Ho : 2 * P + 1 <= o <= 8 * P - 1) by (unfold o; lia).
  assert (Hodd : Z.odd o = true).
  { unfold o. rewrite H1. replace (8 * P - 2 * v + 1) with (1 + 2 * (4 * P - v)) by lia.
    apply Z.odd_add_mul_2. }
  set (Q := 2 ^ (J - 1)).
  assert (HQ : 0 < Q) by (apply pow2_pos; lia).
  assert (HA : st_A (ret_start d v a) = Q * o) by reflexivity.
  assert (HA0 : 0 < Q * o) by (apply Z.mul_pos_pos; lia).
  assert (HJJ : 2 ^ J = 2 * Q).
  { unfold Q. replace J with (J - 1 + 1) at 1 by lia. apply pow2_double. lia. }
  assert (Hsm : Q * o < 2 ^ (d + J)).
  { replace (d + J) with (J - 1 + (d + 1)) by lia.
    rewrite Z.pow_add_r by lia. fold Q.
    apply Z.mul_lt_mono_pos_l; lia. }
  assert (HM : st_M (ret_start d v a) = d + J + 1 + b) by reflexivity.
  assert (HK : st_K (ret_start d v a) = J).
  { unfold st_K. rewrite HA. unfold Q. rewrite len_nu2_shift by (assumption || lia). lia. }
  assert (HL : st_L (ret_start d v a) = d + 1 + b).
  { unfold st_L. rewrite HK, HM. lia. }
  assert (Hx : st_x (ret_start d v a) = o).
  { unfold st_x. change (st_aux (ret_start d v a)) with false. cbv iota.
    rewrite HK, HA. fold Q. rewrite Z.mul_comm. apply Z.div_mul. lia. }
  exists (ret_start d v a). split; [|split; [reflexivity|split; [exact HK|split; [exact HL|split]]]].
  - unfold ret. change (ret_J a) with J.
    change (ret_t v a) with ((2 * v - 1) * 2 ^ J + 2 - b).
    change (ret_n d a) with (d + J + 1).
    assert (Ht : (2 * v - 1) * 2 ^ J + 2 - b <= 2 ^ (d + J + 1)).
    { replace (d + J + 1) with (d + 1 + J) by lia.
      rewrite (Z.pow_add_r 2 (d + 1) J), H1, HJJ by lia.
      assert ((2 * v - 1) * (2 * Q) <= (6 * P - 1) * (2 * Q))
        by (apply Z.mul_le_mono_nonneg_r; lia).
      assert (1 * 1 <= P * Q) by (apply Z.mul_le_mono_nonneg; lia).
      lia. }
    rewrite HA. replace (d + J + 1 - 1) with (d + J) by lia.
    replace (0 <? v) with true by (symmetry; apply Z.ltb_lt; lia).
    replace (v <=? 2 ^ d) with true by (symmetry; apply Z.leb_le; lia).
    replace (1 <=? J) with true by (symmetry; apply Z.leb_le; lia).
    replace ((2 * v - 1) * 2 ^ J + 2 - b <=? 2 ^ (d + J + 1)) with true
      by (symmetry; apply Z.leb_le; exact Ht).
    replace (0 <? Q * o) with true by (symmetry; apply Z.ltb_lt; lia).
    replace (Q * o <? 2 ^ (d + J)) with true by (symmetry; apply Z.ltb_lt; lia).
    reflexivity.
  - rewrite HL, Hx. split.
    + apply Z.le_trans with P; [|lia]. apply pow2_le. lia.
    + apply Z.le_trans with (2 ^ (d + 1)); [lia|]. apply pow2_le. lia.
  - unfold start_in_range.
    change (st_p (ret_start d v a)) with (st_M (ret_start d v a) - 1).
    rewrite HA, HM.
    pose proof (pow2_le (d + J) (d + J + 1 + b - 1) ltac:(lia)).
    apply andb_true_intro. split; apply Z.ltb_lt; lia.
Qed.

Lemma start_ok_data z :
  start_ok z = true ->
  0 < st_A z < 2 ^ st_p z /\ st_M z - 2 <= st_p z <= st_M z - 1 /\
  (st_aux z = false -> st_p z = st_M z - 1 /\ st_h z <> mark_H) /\
  (st_aux z = true -> st_h z <> mark_blank).
Proof.
  unfold start_ok, start_in_range. intro H.
  apply andb_prop in H. destruct H as [H Haux].
  apply andb_prop in H. destruct H as [Hr Hp].
  apply andb_prop in Hr. destruct Hr as [H0 H1].
  apply Z.ltb_lt in H0. apply Z.ltb_lt in H1.
  apply orb_prop in Hp. rewrite !Z.eqb_eq in Hp.
  split; [lia|]. split; [lia|]. split; intro Ha; rewrite Ha in Haux.
  - apply andb_prop in Haux. destruct Haux as [He Hh].
    apply Z.eqb_eq in He. split; [assumption|].
    intro Hc. rewrite Hc in Hh. discriminate.
  - intro Hc. rewrite Hc in Haux. discriminate.
Qed.

Lemma next_start_ok z z' : next z = Some z' -> start_ok z' = true.
Proof.
  unfold next. destruct (start_ok z); [|discriminate].
  destruct (read z) as [o|]; [|discriminate].
  destruct (next_raw z o) as [y|] eqn:Hr; [|discriminate].
  destruct (start_in_range y) eqn:Hy; [|discriminate].
  intro H. injection H as H. subst y.
  assert (Hret : forall d v a, ret d v a = Some z' -> start_ok z' = true).
  { intros d v a H. apply ret_some in H. unfold start_ok. rewrite Hy.
    subst z'. cbn [ret_start st_p st_M st_aux st_h andb].
    rewrite Z.eqb_refl, orb_true_r.
    destruct (ret_beta a =? 1); reflexivity. }
  unfold next_raw in Hr. destruct (st_h z).
  - destruct (_ && _) eqn:Hc in Hr; [|discriminate].
    apply andb_prop in Hc. destruct Hc as [_ Hf]. apply orb_prop in Hf.
    destruct (Z.even (res_e o)).
    + injection Hr as Hr. unfold start_ok. rewrite Hy. subst z'.
      cbn [st_p st_M st_aux st_h andb]. rewrite andb_true_r.
      apply orb_true_intro. exact Hf.
    + destruct (_ =? res_D o - 1) in Hr.
      * injection Hr as Hr. unfold start_ok. rewrite Hy. subst z'.
        cbn [st_p st_M st_aux st_h andb]. rewrite andb_true_r.
        apply orb_true_intro. right. apply Z.eqb_eq. lia.
      * exact (Hret _ _ _ Hr).
  - exact (Hret _ _ _ Hr).
  - destruct (_ <? res_u o) in Hr; [|discriminate]. exact (Hret _ _ _ Hr).
Qed.

Lemma next_intro z o z' :
  start_ok z = true -> read z = Some o -> next_raw z o = Some z' ->
  start_in_range z' = true -> next z = Some z'.
Proof.
  intros H1 H2 H3 H4. unfold next. rewrite H1, H2, H3, H4. reflexivity.
Qed.

Definition main_inv (i : nat) : Prop :=
  reading i = Some (rd i) /\ st_aux (rd i) = false /\ start_ok (rd i) = true /\
  10 ^ 31 < Mz i /\ 2 ^ (Lz i - 4) <= xz i <= 2 ^ Lz i /\
  ratio_ok (zc i) (Mz i) (Kz i).

Lemma main_K i :
  main_inv i ->
  239 * Mz i < 1000 * Kz i /\ 1000 * Kz i < 601 * Mz i /\
  (zc i = 0%nat -> 5999999 * Mz i < 10000000 * Kz i) /\
  (zc i = 1%nat -> 1000 * Kz i < 241 * Mz i) /\
  (zc i <> 1%nat -> 325 * Mz i < 1000 * Kz i).
Proof.
  intros (_ & _ & _ & HM & _ & Hr). apply ratio_cases; [lia|assumption].
Qed.

Lemma main_data i :
  main_inv i -> length_ok i ->
  read (rd i) = Some (ReadResult (rd_q (rd i)) (ux i) (rd_D (rd i)) (rd_e (rd i))) /\
  (1 <= rlen i /\ rlen i * 10 ^ 12 <= Mz i /\ rd_q (rd i) = Kz i - 1 + rlen i /\
   Z.even (rd_q (rd i)) = true /\ 2 <= rd_q (rd i)) /\
  rd_D (rd i) = Mz i + 3 * rd_q (rd i) / 2 + 1 /\
  (2 ^ (Lz i - 4 - rlen i) <= ux i <= 2 ^ (Lz i - rlen i) /\ 1 <= ux i /\
   ux i < 2 ^ (st_p (rd i) - rd_q (rd i))) /\
  (2 ^ (3 * rd_q (rd i) / 2 + Kz i + 1) <= rd_e (rd i) <=
     2 ^ (3 * rd_q (rd i) / 2 + Kz i + 4) /\
   1 <= rd_e (rd i) <= 2 ^ (5 * rd_q (rd i) / 2 + 4)).
Proof.
  intros Hinv Hlen.
  destruct (main_K i Hinv) as (HK0 & HK1 & _).
  destruct Hinv as (Hrd & Haux & Hok & HM & Hx & _).
  destruct Hlen as (z0 & r & Hz & Hr & Hr12).
  rewrite Hrd in Hz. injection Hz as Hz. subst z0.
  change (st_M (rd i)) with (Mz i) in Hr12.
  assert (Hrl : rlen i = r) by (unfold rlen; rewrite Hr; reflexivity).
  unfold st_r, st_q in Hr. rewrite Haux in Hr.
  destruct (parse (st_A (rd i))) as [[l u]|] eqn:Hp; [|discriminate].
  cbn [option_map fst] in Hr. injection Hr as Hr.
  change (st_K (rd i)) with (Kz i) in Hr.
  destruct (parse_data _ _ _ Hp)
    as (HA0 & Hsegs & Hq & Hqe & _ & _ & Hlst & (d & g & t & Hl & Hd & Hk & Hkd)).
  assert (Hkk : seg_k (d, g) = Kz i) by (unfold Kz, st_K; lia).
  assert (Hsl : seg_len l = d + seg_len t) by (rewrite Hl; reflexivity).
  assert (Ht : segs_ok t) by (rewrite Hl in Hsegs; exact (Forall_inv_tail Hsegs)).
  destruct (segs_len t Ht) as [Ht0 Hte].
  assert (Hrq : rd_q (rd i) = seg_len l) by (unfold rd_q, read_segs; rewrite Hp; reflexivity).
  assert (Hre : rd_e (rd i) = read_e l) by (unfold rd_e, read_segs; rewrite Hp; reflexivity).
  assert (HrD : rd_D (rd i) = Mz i + 3 * seg_len l / 2 + 1)
    by (unfold rd_D, read_segs; rewrite Hp; reflexivity).
  assert (Hr1 : 1 <= r) by lia.
  destruct (start_ok_data _ Hok) as (HA & _ & Hmain & _).
  destruct (Hmain Haux) as [Hpm _].
  change (st_M (rd i)) with (Mz i) in Hpm.
  assert (HK1' : 1 <= Kz i) by (destruct (coord_x_scale (rd i) Haux HA0) as (_ & _ & H); exact H).
  assert (HL : Lz i = Mz i - Kz i) by reflexivity.
  assert (HAx : st_A (rd i) = 2 ^ (Kz i - 1) * xz i)
    by (destruct (coord_x_scale (rd i) Haux HA0) as (H & _); exact H).
  assert (Hux : st_A (rd i) / 2 ^ seg_len l = ux i).
  { unfold ux. rewrite Hrl, HAx.
    replace (seg_len l) with (Kz i - 1 + r) by lia.
    rewrite Z.pow_add_r by lia.
    apply Z.div_mul_cancel_l; apply Z.pow_nonzero; lia. }
  assert (Hulo : 2 ^ (Lz i - 4 - r) <= ux i).
  { unfold ux. rewrite Hrl. apply Z.div_le_lower_bound; [apply pow2_pos; lia|].
    rewrite <- Z.pow_add_r by lia.
    replace (r + (Lz i - 4 - r)) with (Lz i - 4) by lia. apply Hx. }
  assert (Huhi : ux i <= 2 ^ (Lz i - r)).
  { unfold ux. rewrite Hrl. apply Z.div_le_upper_bound; [apply pow2_pos; lia|].
    rewrite <- Z.pow_add_r by lia.
    replace (r + (Lz i - r)) with (Lz i) by lia. apply Hx. }
  assert (Hu1 : 1 <= ux i).
  { apply Z.le_trans with (2 := Hulo). apply (pow2_le 0). lia. }
  assert (HAlo : 2 ^ seg_len l <= st_A (rd i)).
  { assert (HQ : 0 < 2 ^ seg_len l) by (apply pow2_pos; lia).
    pose proof (Z.mul_div_le (st_A (rd i)) _ HQ) as Hmd. rewrite Hux in Hmd.
    assert (2 ^ seg_len l * 1 <= 2 ^ seg_len l * ux i)
      by (apply Z.mul_le_mono_nonneg_l; lia).
    lia. }
  assert (HqM : seg_len l + 2 <= Mz i) by lia.
  assert (Hqp : seg_len l < st_p (rd i)) by lia.
  destruct (read_ok _ _ _ Hp HqM Hqp (proj2 HA) HAlo) as [Hread Hub].
  rewrite Hux in Hread, Hub.
  destruct (read_e_bounds l Hsegs Hlst) as [He _].
  assert (He1 : 2 ^ (3 * seg_len l / 2 + Kz i + 1) <= read_e l <=
                2 ^ (3 * seg_len l / 2 + Kz i + 4)).
  { assert (Hsum : seg_sum 3 l =
      2 ^ (3 * seg_len l / 2) * (2 ^ (Kz i + 2) - 3) + seg_sum 1 t).
    { rewrite <- Hkk. rewrite Hl at 1. cbn [seg_sum]. rewrite <- Hl. reflexivity. }
    unfold read_e. rewrite Hsum.
    destruct (seg_sum_bounds t Ht 1 ltac:(lia)) as [Hs _].
    pose proof (eta_cases l Hlst) as Heta.
    set (h := 3 * seg_len l / 2).
    assert (Hh : 0 <= h) by (unfold h; lia).
    assert (Hrest : 2 ^ (5 * seg_len t / 2 + 3) <= 2 ^ (h + Kz i + 2))
      by (apply pow2_le; unfold h; lia).
    assert (Hk8 : 2 ^ 3 <= 2 ^ (Kz i + 2)) by (apply pow2_le; lia).
    change (2 ^ 3) with 8 in Hk8.
    assert (H4 : 4 <= 2 ^ (h + Kz i + 2)) by (apply (pow2_le 2); lia).
    assert (Hprod : 2 ^ h * 2 ^ (Kz i + 2) = 2 ^ (h + Kz i + 2))
      by (rewrite <- Z.pow_add_r by lia; f_equal; lia).
    assert (Hlow : 2 ^ (h + Kz i + 1) <= 2 ^ h * (2 ^ (Kz i + 2) - 3)).
    { replace (h + Kz i + 1) with (h + (Kz i + 1)) by lia.
      rewrite (Z.pow_add_r 2 h) by lia.
      apply Z.mul_le_mono_nonneg_l; [apply Z.pow_nonneg; lia|].
      assert (Hk2 : 2 ^ (Kz i + 2) = 2 * 2 ^ (Kz i + 1)).
      { replace (Kz i + 2) with (Kz i + 1 + 1) by lia. apply pow2_double. lia. }
      lia. }
    assert (Hhigh : 2 ^ h * (2 ^ (Kz i + 2) - 3) <= 2 ^ (h + Kz i + 2)).
    { rewrite <- Hprod. apply Z.mul_le_mono_nonneg_l; [apply Z.pow_nonneg|]; lia. }
    assert (Hfour : 2 ^ (h + Kz i + 4) = 4 * 2 ^ (h + Kz i + 2)).
    { replace (h + Kz i + 4) with (h + Kz i + 2 + 2) by lia.
      rewrite pow2_up by lia. reflexivity. }
    clear - Hlow Hhigh Hrest Hs H4 Heta Hfour. lia. }
  rewrite Hrq, Hre, HrD, Hrl.
  split; [rewrite <- HrD, <- Hre, <- Hrq; exact Hread|].
  split; [repeat split; try assumption; lia|].
  split; [reflexivity|].
  split; [split; [split; assumption|split; [assumption|apply Hub]]|].
  split; assumption.
Qed.

Lemma main_blank i :
  main_inv i -> length_ok i -> st_h (rd i) = mark_blank ->
  let D := rd_D (rd i) in
  let e := rd_e (rd i) in
  let Y := blank_Y D (ux i) e in
  let f := Z.log2 Y in
  3 * 2 ^ (D - 3) <= Y <= 5 * 2 ^ (D - 3) /\
  ux i < 2 ^ f /\ Y + 1 < 2 ^ (f + 1) /\ ux i <= 2 ^ (D - 3) /\ e <= 2 ^ (D - 3) /\
  (zc i = 1%nat -> f = D - 1 /\ 0 < ux i - e / 2 /\ 2 ^ (37 * Mz i) < (ux i - e / 2) ^ 50) /\
  (zc i <> 1%nat -> f = D - 2 /\ Y <= 2 ^ (D - 1) - 2).
Proof.
  intros Hinv Hlen _ D e Y f.
  destruct (main_K i Hinv) as (HK0 & HK1 & _ & Hz1 & Hz2).
  destruct (main_data i Hinv Hlen)
    as (_ & (Hr1 & Hr12 & Hq & Hqe & Hq2) & HD & (Hu & Hu1 & _) & (He1 & He2)).
  destruct Hinv as (_ & _ & _ & HM & _).
  assert (HL : Lz i = Mz i - Kz i) by reflexivity.
  fold D in HD. fold e in He1, He2.
  set (q := rd_q (rd i)) in *. set (r := rlen i) in *.
  assert (HeD : e <= 2 ^ (D - 3)).
  { apply Z.le_trans with (2 ^ (5 * q / 2 + 4)); [apply He2|]. apply pow2_le. lia. }
  assert (HuD : ux i <= 2 ^ (D - 3)).
  { apply Z.le_trans with (2 ^ (Lz i - r)); [apply Hu|]. apply pow2_le. lia. }
  set (P := 2 ^ (D - 3)) in *.
  assert (HP : 0 < P) by (apply pow2_pos; lia).
  assert (H1 : 2 ^ (D - 1) = 4 * P).
  { unfold P. change 4 with (2 ^ 2). rewrite <- pow2_up by lia. f_equal. lia. }
  assert (H2 : 2 ^ (D - 2) = 2 * P).
  { unfold P. replace (D - 2) with (D - 3 + 1) by lia. apply pow2_double. lia. }
  assert (H0 : 2 ^ D = 8 * P).
  { unfold P. change 8 with (2 ^ 3). rewrite <- pow2_up by lia. f_equal. lia. }
  assert (HY : Y = 2 ^ (D - 1) + ux i - (e + 1) / 2) by reflexivity.
  assert (HeP : 0 <= (e + 1) / 2 <= e) by lia.
  assert (HYr : 3 * P <= Y <= 5 * P) by lia.
  assert (Hmain :
    (zc i = 1%nat -> f = D - 1 /\ 0 < ux i - e / 2 /\
       2 ^ (37 * Mz i) < (ux i - e / 2) ^ 50) /\
    (zc i <> 1%nat -> f = D - 2 /\ Y <= 2 ^ (D - 1) - 2)).
  { split; intro Hz.
    - specialize (Hz1 Hz).
      set (b := Lz i - r - 5).
      assert (Hb : 0 <= b) by (unfold b; lia).
      assert (Heb : e <= 2 ^ b).
      { apply Z.le_trans with (2 ^ (3 * q / 2 + Kz i + 4)); [apply He1|].
        apply pow2_le. unfold b. lia. }
      assert (Hub : 2 * 2 ^ b <= ux i).
      { apply Z.le_trans with (2 ^ (Lz i - 4 - r)); [|apply Hu].
        replace (Lz i - 4 - r) with (b + 1) by (unfold b; lia).
        rewrite pow2_double by lia. lia. }
      assert (Hbb : 0 < 2 ^ b) by (apply pow2_pos; lia).
      assert (Hdiff : 2 ^ b <= ux i - e / 2) by lia.
      assert (HYD : 2 ^ (D - 1) <= Y) by lia.
      split; [|split].
      + apply Z.log2_unique; [lia|].
        replace (Z.succ (D - 1)) with D by lia. lia.
      + lia.
      + apply Z.lt_le_trans with (2 ^ (b * 50)).
        * apply pow2_lt; unfold b; lia.
        * apply pow2_power; lia.
    - specialize (Hz2 Hz).
      assert (Heb : 2 ^ (Lz i + 3) <= e).
      { apply Z.le_trans with (2 ^ (3 * q / 2 + Kz i + 1)); [|apply He1].
        apply pow2_le. lia. }
      assert (Hub : ux i <= 2 ^ Lz i).
      { apply Z.le_trans with (2 ^ (Lz i - r)); [apply Hu|]. apply pow2_le. lia. }
      assert (H8 : 2 ^ (Lz i + 3) = 8 * 2 ^ Lz i) by (rewrite pow2_up by lia; reflexivity).
      assert (H3 : 2 ^ 2 <= 2 ^ Lz i) by (apply pow2_le; lia).
      change (2 ^ 2) with 4 in H3.
      assert (HYD : Y <= 2 ^ (D - 1) - 2) by lia.
      split; [|assumption].
      apply Z.log2_unique; [lia|].
      replace (Z.succ (D - 2)) with (D - 1) by lia. lia. }
  split; [assumption|].
  assert (Hf : ux i < 2 ^ f /\ Y + 1 < 2 ^ (f + 1)).
  { destruct Hmain as [Ha Hb]. destruct (Nat.eq_dec (zc i) 1) as [Hz|Hz].
    - destruct (Ha Hz) as [Hf _]. rewrite Hf. clear Ha Hb.
      replace (D - 1 + 1) with D by lia. lia.
    - destruct (Hb Hz) as [Hf HY2]. rewrite Hf. clear Ha Hb.
      replace (D - 2 + 1) with (D - 1) by lia. lia. }
  split; [apply Hf|split; [apply Hf|split; [assumption|split; assumption]]].
Qed.

Definition step18 (z z' : reading_start) : Prop :=
  let B2 :=
    match st_h z with
    | mark_S => 2 * st_L z
    | _ => 2 * st_L z + 5 * st_K z
    end in
  Z.abs (2 * st_L z' - (2 * st_L z + 5 * st_K z)) * 10 ^ 12 <= 60 * st_M z /\
  Z.abs (4 * st_K z' - 3 * B2) * 10 ^ 12 <= 120 * st_M z.

Definition aux_rel (m : nat) (z : reading_start) : Prop :=
  let D := rd_D (rd m) in
  2 ^ st_M z <= st_A z ^ 4 /\
  ((st_h z = mark_S /\ st_M z = D /\ D - 2 <= st_p z <= D - 1) \/
   (st_h z = mark_H /\ st_M z = D + 1 /\ st_p z = D /\ zc m = 1%nat /\
    st_A z = 2 ^ (D - 1) + (ux m - rd_e (rd m) / 2))).

Definition main_out (z z' : reading_start) : Prop :=
  st_aux z' = false /\ step18 z z' /\ 2 ^ (st_L z' - 4) <= st_x z' <= 2 ^ st_L z'.

Lemma main_step i :
  main_inv i -> length_ok i ->
  exists z', next (rd i) = Some z' /\
    (main_out (rd i) z' \/
     (st_aux z' = true /\ st_h (rd i) = mark_blank /\ aux_rel i z')).
Proof.
  intros Hinv Hlen.
  destruct (main_K i Hinv) as (HK0 & HK1 & _).
  destruct (main_data i Hinv Hlen)
    as (Hread & (Hr1 & Hr12 & Hq & Hqe & Hq2) & HD & (Hu & Hu1 & Hul) & (He1 & He2)).
  pose proof (main_blank i Hinv Hlen) as Hblank.
  destruct Hinv as (_ & Haux & Hok & HM & _).
  destruct (start_ok_data _ Hok) as (_ & _ & Hmain & _).
  destruct (Hmain Haux) as [Hpm HnH]. clear Hmain.
  change (st_M (rd i)) with (Mz i) in Hpm.
  assert (HL : Lz i = Mz i - Kz i) by reflexivity.
  set (q := rd_q (rd i)) in *. set (D := rd_D (rd i)) in *.
  set (e := rd_e (rd i)) in *. set (u := ux i) in *.
  apply Z.even_spec in Hqe. destruct Hqe as [h Hh2].
  assert (HD3 : 3 <= D) by (clear - HD Hq2 HM; lia).
  assert (HqM : q + 6 <= Mz i) by (clear - Hq HK1 Hr12 HM Hr1; lia).
  destruct (st_h (rd i)) eqn:Hh; [| |elim HnH; reflexivity].
  - specialize (Hblank eq_refl). cbv zeta in Hblank. fold D e u in Hblank.
    set (Y := blank_Y D u e) in *. set (f := Z.log2 Y) in *.
    destruct Hblank as (HYr & Huf & HYf & HuD & HeD & Hz1 & Hz2).
    assert (Hz1f : zc i = 1%nat -> f = D - 1) by (intro Hz; apply Hz1, Hz).
    assert (Hpos : zc i = 1%nat -> 0 < u - e / 2).
    { intro Hz. apply Hz1. assumption. }
    assert (Hpow : zc i = 1%nat -> 2 ^ (Mz i / 2) <= u - e / 2).
    { intro Hz. specialize (Hpos Hz). destruct (Hz1 Hz) as (_ & _ & Hbig).
      apply Z.lt_le_incl in Hbig.
      apply (fun a b c d => pow2_root _ _ 50 (37 * Mz i) a b c d Hbig).
      - clear - Hpos; lia.
      - clear - HM; lia.
      - reflexivity.
      - clear - HM; lia. }
    clear Hz1.
    assert (HY : Y = 2 ^ (D - 1) + u - (e + 1) / 2) by reflexivity.
    set (P := 2 ^ (D - 3)) in *.
    assert (HP : 4 <= P).
    { apply (pow2_le 2). clear - HD Hq2 HM; lia. }
    assert (H1 : 2 ^ (D - 1) = 4 * P).
    { unfold P. change 4 with (2 ^ 2).
      rewrite <- pow2_up by (clear - HD3; lia). f_equal. clear; lia. }
    assert (H2 : 2 ^ (D - 2) = 2 * P).
    { unfold P. replace (D - 2) with (D - 3 + 1) by (clear; lia).
      apply pow2_double. clear - HD3; lia. }
    assert (H0 : 2 ^ D = 8 * P).
    { unfold P. change 8 with (2 ^ 3).
      rewrite <- pow2_up by (clear - HD3; lia). f_equal. clear; lia. }
    assert (Hf : (zc i = 1%nat /\ f = D - 1) \/ (zc i <> 1%nat /\ f = D - 2)).
    { destruct (Nat.eq_dec (zc i) 1) as [Hz|Hz].
      - left. split; [assumption|apply Hz1f; assumption].
      - right. split; [assumption|apply Hz2; assumption]. }
    assert (HY0 : 0 < Y) by (clear - HYr HP; lia).
    assert (HfY : 2 ^ f <= Y) by (apply Z.log2_spec; exact HY0).
    assert (HDf : D - 2 <= f <= D - 1).
    { destruct Hf as [[_ Hf]|[_ Hf]]; rewrite Hf; clear; lia. }
    assert (Hraw : next_raw (rd i) (ReadResult q u D e) =
      if Z.even e then Some (Start D (Y + 1 - 2 ^ f) mark_S f true)
      else if f =? D - 1 then Some (Start (D + 1) (Y + 1) mark_H D true)
      else ret (D + 1) (2 * (2 ^ D - Y - 1)) (3 * (D - 1) + 1)).
    { unfold next_raw. cbn [res_q res_u res_D res_e]. rewrite Hh. fold Y. fold f.
      replace (0 <? Y) with true by (symmetry; apply Z.ltb_lt; exact HY0).
      replace (u <? 2 ^ f) with true by (symmetry; apply Z.ltb_lt; exact Huf).
      replace ((f =? D - 2) || (f =? D - 1)) with true.
      - reflexivity.
      - symmetry. apply orb_true_intro. rewrite !Z.eqb_eq.
        clear - HDf; lia. }
    destruct (Z.even e) eqn:Hev.
    + set (z' := Start D (Y + 1 - 2 ^ f) mark_S f true) in *.
      assert (Hrange : start_in_range z' = true).
      { unfold start_in_range, z'. cbn [st_A st_p].
        rewrite pow2_double in HYf by (clear - HDf HD3; lia).
        apply andb_true_intro. split; apply Z.ltb_lt.
        - clear - HfY; lia.
        - clear - HYf; lia. }
      exists z'. split; [exact (next_intro _ _ _ Hok Hread Hraw Hrange)|].
      right. split; [reflexivity|split; [reflexivity|]].
      unfold aux_rel. fold D. cbv zeta. split.
      * cbn [z' st_M st_A]. destruct Hf as [[Hz Hf]|[Hz Hf]].
        -- pose proof (Hpow Hz) as Ha.
           apply Z.even_spec in Hev. destruct Hev as [c Hc].
           apply Z.le_trans with (2 ^ (Mz i / 2 * 4)).
           ++ apply pow2_le. clear - HD Hq HK1 Hr12 HM Hr1; lia.
           ++ apply pow2_power; [clear - HM; lia|clear; lia|].
              rewrite Hf, H1, HY, H1. clear - Ha Hc; lia.
        -- apply Z.le_trans with (2 ^ ((D - 3) * 4)).
           ++ apply pow2_le. clear - HD Hq2 HM; lia.
           ++ apply pow2_power; [clear - HD3; lia|clear; lia|].
              fold P. rewrite Hf, H2. clear - HYr HP; lia.
      * left. cbn [z' st_h st_M st_p]. split; [reflexivity|split; [reflexivity|exact HDf]].
    + assert (Hodd : Z.odd e = true) by (rewrite <- Z.negb_even, Hev; reflexivity).
      apply Z.odd_spec in Hodd. destruct Hodd as [c Hc].
      destruct (f =? D - 1) eqn:Hf1.
      * apply Z.eqb_eq in Hf1.
        assert (Hz : zc i = 1%nat).
        { destruct Hf as [[Hz _]|[_ Hf]]; [assumption|]. exfalso. clear - Hf Hf1; lia. }
        set (z' := Start (D + 1) (Y + 1) mark_H D true) in *.
        assert (HA : Y + 1 = 2 ^ (D - 1) + (u - e / 2)).
        { rewrite HY. clear - Hc; lia. }
        assert (Hrange : start_in_range z' = true).
        { unfold start_in_range, z'. cbn [st_A st_p].
          apply andb_true_intro. split; apply Z.ltb_lt.
          - clear - HY0; lia.
          - rewrite H0. clear - HYr HP; lia. }
        exists z'. split; [exact (next_intro _ _ _ Hok Hread Hraw Hrange)|].
        right. split; [reflexivity|split; [reflexivity|]].
        unfold aux_rel. fold D e u. cbv zeta. split.
        -- cbn [z' st_M st_A].
           apply Z.le_trans with (2 ^ ((D - 1) * 4)).
           ++ apply pow2_le. clear - HD3; lia.
           ++ apply pow2_power; [clear - HD3; lia|clear; lia|].
              rewrite Hf1, H1 in HfY. rewrite H1. clear - HfY; lia.
        -- right. cbn [z' st_h st_M st_p st_A].
           split; [reflexivity|split; [reflexivity|split; [reflexivity|split; assumption]]].
      * apply Z.eqb_neq in Hf1.
        assert (Hz : zc i <> 1%nat).
        { destruct Hf as [[_ Hf]|[Hz _]]; [|assumption]. elim Hf1. exact Hf. }
        destruct (Hz2 Hz) as (Hf2 & HY2).
        assert (Hv : 0 < 2 * (2 ^ D - Y - 1) <= 3 * 2 ^ (D + 1 - 2)).
        { replace (D + 1 - 2) with (D - 1) by (clear; lia).
          rewrite H1 in HY2 |- *. rewrite H0. clear - HY2 HYr HP; lia. }
        assert (Hd2 : 2 <= D + 1) by (clear - HD3; lia).
        assert (Ha2 : 2 <= 3 * (D - 1) + 1) by (clear - HD3; lia).
        destruct (ret_ok _ _ _ Hd2 Hv Ha2)
          as (z' & Hret & Haz & HKz & HLz & Hxz & Hrange).
        rewrite Hret in Hraw.
        exists z'. split; [exact (next_intro _ _ _ Hok Hread Hraw Hrange)|].
        left. split; [assumption|split; [|assumption]].
        unfold step18. rewrite Hh.
        change (st_L (rd i)) with (Lz i). change (st_K (rd i)) with (Kz i).
        change (st_M (rd i)) with (Mz i). rewrite HKz, HLz.
        clear - HD Hq Hh2 Hr1 Hr12 HM HL. split; lia.
  - set (l := st_p (rd i) - q) in *.
    assert (Hl : 1 <= l).
    { destruct (Z_lt_le_dec l 1) as [Hl|Hl]; [|assumption]. exfalso.
      assert (Hl0 : l <= 0) by (clear - Hl; lia).
      pose proof (pow2_le l 0 Hl0) as Hc.
      change (2 ^ 0) with 1 in Hc. clear - Hc Hul Hu1; lia. }
    assert (HeD : e <= 2 ^ (D - 3)).
    { apply Z.le_trans with (2 ^ (5 * q / 2 + 4)); [apply He2|].
      apply pow2_le. clear - HD HqM Hh2; lia. }
    assert (H6 : 6 * 2 ^ l <= 2 ^ (D - 3)).
    { apply Z.le_trans with (2 ^ (l + 3)).
      - rewrite pow2_up by (clear - Hl; lia). change (2 ^ 3) with 8.
        assert (Hl0 : 0 <= l) by (clear - Hl; lia).
        pose proof (pow2_pos l Hl0) as Hp. clear - Hp; lia.
      - apply pow2_le. unfold l. clear - Hpm HD Hq2 Hh2; lia. }
    assert (Hv : 0 < e + 2 * (3 * 2 ^ l - u - 1) <= 3 * 2 ^ (D - 2)).
    { replace (D - 2) with (D - 3 + 1) by (clear; lia).
      rewrite pow2_double by (clear - HD3; lia).
      destruct He2 as [He2 _]. clear - He2 HeD H6 Hul Hu1; lia. }
    assert (Hd2 : 2 <= D) by (clear - HD3; lia).
    assert (Ha2 : 2 <= 3 * (l + 1) + 1) by (clear - Hl; lia).
    destruct (ret_ok _ _ _ Hd2 Hv Ha2)
      as (z' & Hret & Haz & HKz & HLz & Hxz & Hrange).
    assert (Hraw : next_raw (rd i) (ReadResult q u D e) = Some z').
    { unfold next_raw. cbn [res_q res_u res_D res_e]. rewrite Hh. fold l. exact Hret. }
    exists z'. split; [exact (next_intro _ _ _ Hok Hread Hraw Hrange)|].
    left. split; [assumption|split; [|assumption]].
    unfold step18. rewrite Hh.
    change (st_L (rd i)) with (Lz i). change (st_K (rd i)) with (Kz i).
    change (st_M (rd i)) with (Mz i). rewrite HKz, HLz. unfold l.
    clear - HD Hq Hh2 Hr1 Hr12 HM HL Hpm. split; lia.
Qed.

Definition aux_inv (n : nat) : Prop :=
  exists m, n = S m /\ main_inv m /\ length_ok m /\ st_h (rd m) = mark_blank /\
    reading n = Some (rd n) /\ st_aux (rd n) = true /\ start_ok (rd n) = true /\
    aux_rel m (rd n).

Lemma aux_M m :
  main_inv m -> length_ok m -> aux_rel m (rd (S m)) ->
  rd_D (rd m) <= Mz (S m) <= rd_D (rd m) + 1 /\
  135 * Mz m < 100 * Mz (S m) /\ Mz (S m) <= 2 * Mz m /\
  (zc m = 0%nat -> 189 * Mz m < 100 * Mz (S m)).
Proof.
  intros Hinv Hlen (_ & Hrel).
  destruct (main_K m Hinv) as (HK0 & HK1 & Hz0 & _).
  destruct (main_data m Hinv Hlen)
    as (_ & (Hr1 & Hr12 & Hq & Hqe & Hq2) & HD & _).
  destruct Hinv as (_ & _ & _ & HM & _).
  assert (HMa : rd_D (rd m) <= Mz (S m) <= rd_D (rd m) + 1).
  { unfold Mz at 1 2. destruct Hrel as [(_ & H & _)|(_ & H & _)]; lia. }
  split; [assumption|]. split; [lia|]. split; [lia|].
  intro Hz. specialize (Hz0 Hz). lia.
Qed.

Lemma aux_data m :
  main_inv m -> length_ok m -> reading (S m) = Some (rd (S m)) ->
  st_aux (rd (S m)) = true -> start_ok (rd (S m)) = true ->
  aux_rel m (rd (S m)) -> length_ok (S m) ->
  let z := rd (S m) in
  exists u, read z = Some (ReadResult (rd_q z) u (rd_D z) (rd_e z)) /\
    (rlen (S m) = rd_q z /\ rd_q z * 10 ^ 12 <= Mz (S m) /\ 2 <= rd_q z /\
     Z.even (rd_q z) = true /\ rd_q z < st_p z) /\
    rd_D z = Mz (S m) + 3 * rd_q z / 2 + 1 /\
    (u = st_A z / 2 ^ rd_q z /\ 1 <= u < 2 ^ (st_p z - rd_q z)) /\
    1 <= rd_e z <= 2 ^ (5 * rd_q z / 2 + 4).
Proof.
  intros Hinv Hlen Hrd Haux Hok Hrel (z0 & r & Hz & Hr & Hr12) z.
  destruct (aux_M m Hinv Hlen Hrel) as (HMD & HMlo & _).
  destruct Hrel as [HA4 _].
  destruct Hinv as (_ & _ & _ & HM & _).
  rewrite Hrd in Hz. injection Hz as Hz. subst z0. fold z in Hr, Hr12, Haux, Hok, HA4.
  change (st_M z) with (Mz (S m)) in Hr12, HA4.
  assert (Hrl : rlen (S m) = r) by (unfold rlen; fold z; rewrite Hr; reflexivity).
  unfold st_r, st_q in Hr. rewrite Haux in Hr.
  destruct (parse (st_A z)) as [[l u]|] eqn:Hp; [|discriminate].
  assert (HAlo0 : forall k, 0 <= k -> 4 * k <= Mz (S m) -> 2 ^ k <= st_A z).
  { intros k Hk Hk4. destruct (parse_data _ _ _ Hp) as (HAp & _).
    apply (pow2_root _ _ 4 (Mz (S m))); [apply Z.lt_le_incl, HAp|exact Hk| |exact Hk4|exact HA4].
    reflexivity. }
  clear HA4.
  cbn [option_map fst] in Hr. injection Hr as Hr.
  destruct (parse_data _ _ _ Hp)
    as (HA0 & Hsegs & Hq & Hqe & _ & _ & Hlst & _).
  assert (Hrq : rd_q z = seg_len l) by (unfold rd_q, read_segs; rewrite Hp; reflexivity).
  assert (Hre : rd_e z = read_e l) by (unfold rd_e, read_segs; rewrite Hp; reflexivity).
  assert (HrD : rd_D z = Mz (S m) + 3 * seg_len l / 2 + 1)
    by (unfold rd_D, read_segs; rewrite Hp; reflexivity).
  destruct (start_ok_data _ Hok) as (HA & Hpm & _).
  change (st_M z) with (Mz (S m)) in Hpm.
  assert (HAlo : 2 ^ seg_len l <= st_A z) by (apply HAlo0; lia).
  assert (HqM : seg_len l + 2 <= Mz (S m)) by lia.
  assert (Hqp : seg_len l < st_p z) by lia.
  destruct (read_ok _ _ _ Hp HqM Hqp (proj2 HA) HAlo) as [Hread Hub].
  destruct (read_e_bounds l Hsegs Hlst) as [He _].
  exists (st_A z / 2 ^ seg_len l). rewrite Hrq, Hre in Hread. rewrite Hrq, Hre.
  split; [exact Hread|].
  split; [rewrite Hrl; repeat split; try assumption; lia|].
  split; [assumption|].
  split; [split; [reflexivity|assumption]|assumption].
Qed.

Lemma aux_step m :
  main_inv m -> length_ok m -> st_h (rd m) = mark_blank ->
  reading (S m) = Some (rd (S m)) -> st_aux (rd (S m)) = true ->
  start_ok (rd (S m)) = true -> aux_rel m (rd (S m)) -> length_ok (S m) ->
  exists z', next (rd (S m)) = Some z' /\ main_out (rd m) z'.
Proof.
  intros Hinv Hlen Hblank Hrd Haux Hok Hrel Hlen'.
  destruct (aux_data m Hinv Hlen Hrd Haux Hok Hrel Hlen')
    as (u & Hread & (_ & Hq12 & Hq2 & Hqe & Hqp) & HDa & (Hu & Hub) & He).
  destruct (aux_M m Hinv Hlen Hrel) as (HMD & HMlo & HMhi & _).
  destruct (main_K m Hinv) as (HK0 & HK1 & _).
  destruct (main_data m Hinv Hlen)
    as (_ & (Hr1 & Hr12 & Hq & Hqme & Hqm2) & HD & _).
  pose proof Hinv as Hinv0.
  destruct Hinv as (_ & _ & _ & HM & _).
  destruct (start_ok_data _ Hok) as (HA & Hpm & _).
  destruct Hrel as [_ Hrel].
  assert (HL : Lz m = Mz m - Kz m) by reflexivity.
  set (z := rd (S m)) in *.
  change (st_M z) with (Mz (S m)) in Hpm, Hrel.
  set (q := rd_q z) in *. set (D := rd_D z) in *. set (e := rd_e z) in *.
  set (l := st_p z - q) in *.
  set (Dm := rd_D (rd m)) in *.
  assert (Hl : 1 <= l).
  { destruct (Z_lt_le_dec l 1) as [Hl|]; [|assumption].
    pose proof (Z.pow_le_mono_r 2 l 0 ltac:(lia) ltac:(lia)) as Hc.
    change (2 ^ 0) with 1 in Hc. lia. }
  assert (HeD : e <= 2 ^ (D - 3)).
  { apply Z.le_trans with (2 ^ (5 * q / 2 + 4)); [apply He|]. apply pow2_le. lia. }
  assert (Hfin : forall v a, 0 < v <= 3 * 2 ^ (D - 2) -> 2 <= a ->
    next_raw z (ReadResult q u D e) = ret D v a ->
    Z.abs (2 * (D + 1 + a mod 2) - (2 * Lz m + 5 * Kz m)) * 10 ^ 12 <= 60 * Mz m ->
    Z.abs (4 * (a / 2) - 3 * (2 * Lz m + 5 * Kz m)) * 10 ^ 12 <= 120 * Mz m ->
    exists z', next z = Some z' /\ main_out (rd m) z').
  { intros v a Hv Ha Hraw H18a H18b.
    destruct (ret_ok D v a ltac:(lia) Hv Ha)
      as (z' & Hret & Haz & HKz & HLz & Hxz & Hrange).
    rewrite Hret in Hraw.
    exists z'. split; [exact (next_intro _ _ _ Hok Hread Hraw Hrange)|].
    split; [assumption|split; [|assumption]].
    unfold step18. rewrite Hblank.
    change (st_L (rd m)) with (Lz m). change (st_K (rd m)) with (Kz m).
    change (st_M (rd m)) with (Mz m). rewrite HKz, HLz. split; assumption. }
  destruct Hrel as [(Hh & HMa & Hpa)|(Hh & HMa & Hpa & Hz & HAa)].
  - assert (H6 : 6 * 2 ^ l <= 2 ^ (D - 3)).
    { apply Z.le_trans with (2 ^ (l + 3)).
      - rewrite pow2_up by lia. change (2 ^ 3) with 8.
        pose proof (pow2_pos l). lia.
      - apply pow2_le. unfold l. lia. }
    apply (Hfin (e + 2 * (3 * 2 ^ l - u - 1)) (3 * (l + 1) + 1)).
    + replace (D - 2) with (D - 3 + 1) by lia. rewrite pow2_double by lia. lia.
    + lia.
    + unfold next_raw. cbn [res_q res_u res_D res_e]. rewrite Hh. reflexivity.
    + unfold l. lia.
    + unfold l. lia.
  - assert (Hzm : zc m = 1%nat) by assumption.
    assert (Hdiff : 2 ^ q <= ux m - rd_e (rd m) / 2).
    { pose proof (main_blank m Hinv0 Hlen Hblank) as Hb. cbv zeta in Hb.
      destruct Hb as (_ & _ & _ & _ & _ & Hb1 & _).
      destruct (Hb1 Hzm) as (_ & Hdp & Hbig). clear Hb1.
      apply Z.lt_le_incl in Hbig. apply Z.lt_le_incl in Hdp.
      apply (fun b c d => pow2_root _ _ 50 (37 * Mz m) Hdp b c d Hbig);
        clear Hbig Hdp; lia. }
    assert (Hu2 : 2 ^ (l - 1) < u).
    { assert (HQ : 0 < 2 ^ q) by (apply pow2_pos; lia).
      assert (2 ^ (l - 1) + 1 <= u); [|lia].
      rewrite Hu. apply Z.div_le_lower_bound; [assumption|].
      rewrite Z.mul_add_distr_l, Z.mul_1_r, <- Z.pow_add_r by lia.
      replace (q + (l - 1)) with (Dm - 1) by (unfold l; lia). lia. }
    assert (Hll : 2 ^ l <= 2 ^ (D - 3)) by (apply pow2_le; unfold l; lia).
    assert (Hl2 : 2 ^ l = 2 * 2 ^ (l - 1)).
    { replace l with (l - 1 + 1) at 1 by lia. apply pow2_double. lia. }
    apply (Hfin (e + 2 * (2 ^ l - u - 1)) (3 * l)).
    + replace (D - 2) with (D - 3 + 1) by lia. rewrite pow2_double by lia. lia.
    + lia.
    + unfold next_raw. cbn [res_q res_u res_D res_e]. rewrite Hh. fold l.
      replace (2 ^ (l - 1) <? u) with true by (symmetry; apply Z.ltb_lt; assumption).
      reflexivity.
    + unfold l. lia.
    + unfold l. lia.
Qed.

Lemma round_mark j : st_aux (rd j) = false -> snd (round_info j) = st_h (rd j).
Proof.
  intro H. destruct j as [|j]; [reflexivity|].
  cbn [round_info]. rewrite H. reflexivity.
Qed.

Lemma zc_main j :
  st_aux (rd j) = false -> st_aux (rd (S j)) = false ->
  zc (S j) = match st_h (rd j) with mark_S => S (zc j) | _ => O end.
Proof.
  intros H H'. unfold zc. cbn [round_info]. rewrite H'. cbn [fst].
  rewrite round_mark by assumption. reflexivity.
Qed.

Lemma zc_aux j : st_aux (rd (S j)) = true -> zc (S j) = zc j.
Proof. intro H. unfold zc. cbn [round_info]. rewrite H. reflexivity. Qed.

Lemma zc_after_aux m :
  st_aux (rd m) = false -> st_h (rd m) = mark_blank ->
  st_aux (rd (S m)) = true -> st_aux (rd (S (S m))) = false ->
  zc (S (S m)) = O.
Proof.
  intros H Hb H1 H2. unfold zc. cbn [round_info]. rewrite H2, H1. cbn [fst].
  rewrite round_mark, Hb by assumption. reflexivity.
Qed.

Lemma out_M m z' :
  main_inv m -> main_out (rd m) z' ->
  10 ^ 31 < st_M z' /\
  (st_h (rd m) = mark_S -> 249 * Mz m < 100 * st_M z') /\
  (st_h (rd m) = mark_blank -> 339 * Mz m < 100 * st_M z') /\
  (st_h (rd m) = mark_blank -> zc m = 0%nat -> 474 * Mz m < 100 * st_M z').
Proof.
  intros Hinv (_ & H18 & _).
  destruct (main_K m Hinv) as (HK0 & HK1 & Hz0 & _).
  destruct Hinv as (_ & _ & _ & HM & _).
  unfold step18 in H18.
  change (st_L (rd m)) with (Mz m - Kz m) in H18.
  change (st_K (rd m)) with (Kz m) in H18.
  change (st_M (rd m)) with (Mz m) in H18.
  change (st_L z') with (st_M z' - st_K z') in H18.
  destruct H18 as [Ha Hb].
  destruct (st_h (rd m)) eqn:Hh.
  - split; [lia|]. split; [discriminate|]. split; [lia|].
    intros _ Hz. specialize (Hz0 Hz). lia.
  - split; [lia|]. split; [lia|]. split; discriminate.
  - split; [lia|]. split; [discriminate|]. split; discriminate.
Qed.

Lemma main_inv_step m z' :
  main_inv m -> reading (S m) = Some z' -> start_ok z' = true ->
  main_out (rd m) z' ->
  (ratio_ok (match st_h (rd m) with mark_S => S (zc m) | _ => O end)
     (st_M z') (st_K z') -> ratio_ok (zc (S m)) (st_M z') (st_K z')) ->
  st_h (rd m) <> mark_H ->
  main_inv (S m).
Proof.
  intros Hinv Hrd Hok Hout Hz HnH.
  destruct (out_M m z' Hinv Hout) as (HM' & _).
  destruct (main_K m Hinv) as (HK0 & _).
  destruct Hinv as (_ & _ & _ & HM & _ & Hr).
  destruct Hout as (Haux & H18 & Hx).
  pose proof (rd_some _ _ Hrd) as Hz'.
  unfold main_inv, Mz, Lz, Kz, xz. rewrite Hz'.
  repeat (split; [assumption|]).
  apply Hz.
  replace (st_M z') with (st_K z' + st_L z') by (unfold st_L; lia).
  unfold step18 in H18.
  change (st_L (rd m)) with (Mz m - Kz m) in H18.
  change (st_K (rd m)) with (Kz m) in H18.
  change (st_M (rd m)) with (Mz m) in H18.
  destruct H18 as [Ha Hb].
  destruct (st_h (rd m)); [| |elim HnH; reflexivity].
  - apply (ratio_step_blank (Mz m) (Kz m)); try assumption; lia.
  - apply (ratio_step_S (zc m) (Mz m) (Kz m)); assumption.
Qed.

Lemma main_inv_0 : main_inv 0.
Proof.
  destruct init_reading0 as (w & Hw & Haux & Hh & HL & HK).
  pose proof (rd_some _ _ Hw) as Hrd.
  destruct (reading_0_next w Hw) as (y & Hy).
  apply next_start_ok in Hy.
  assert (HM : st_M w = L0 + K0) by (unfold st_L in HL; lia).
  unfold main_inv, Mz, Lz, Kz, xz. rewrite Hrd.
  repeat (split; [assumption|]).
  split; [rewrite HM; reflexivity|].
  split.
  - rewrite HL. destruct (init_x0_range w Hw) as [H1 H2].
    split; [exact H1|exact (Z.lt_le_incl _ _ H2)].
  - change (zc 0) with 0%nat. rewrite HK, HM. unfold ratio_ok.
    change (lam_den 0) with 5. change (lam_num 0) with 3.
    vm_compute. reflexivity.
Qed.

Lemma inv_all n : bounded n -> main_inv n \/ aux_inv n.
Proof.
  induction n as [|n IH]; intro Hb.
  - left. exact main_inv_0.
  - assert (Hbn : bounded n) by (intros i Hi; apply Hb; lia).
    assert (Hlen : length_ok n) by (apply Hb; lia).
    destruct (IH Hbn) as [Hm|(m & Hn & Hm & Hlm & Hblank & Hrd & Haux & Hok & Hrel)].
    + pose proof Hm as (Hrd & Haux & Hok & _).
      destruct (main_step n Hm Hlen) as (z' & Hnext & Hcase).
      assert (Hrd' : reading (S n) = Some z') by (rewrite reading_S, Hrd; exact Hnext).
      pose proof (next_start_ok _ _ Hnext) as Hok'.
      pose proof (rd_some _ _ Hrd') as Hz'.
      destruct Hcase as [Hout|(Haux' & Hblank & Hrel)].
      * left. apply (main_inv_step n z'); try assumption.
        -- rewrite zc_main; [intro H; exact H|assumption|].
           rewrite Hz'. apply Hout.
        -- destruct (start_ok_data _ Hok) as (_ & _ & Hmn & _). apply Hmn. assumption.
      * right. exists n. unfold aux_inv. rewrite Hz'.
        repeat (split; [assumption || reflexivity|]). assumption.
    + subst n. left.
      destruct (aux_step m Hm Hlm Hblank Hrd Haux Hok Hrel Hlen) as (z' & Hnext & Hout).
      assert (Hrd' : reading (S (S m)) = Some z') by (rewrite reading_S, Hrd; exact Hnext).
      pose proof (next_start_ok _ _ Hnext) as Hok'.
      pose proof (rd_some _ _ Hrd') as Hz'.
      destruct (out_M m z' Hm Hout) as (HM' & _).
      pose proof Hm as (_ & Hauxm & _ & HM & _).
      destruct Hout as (Haux' & H18 & Hx).
      unfold main_inv, Mz, Lz, Kz, xz. rewrite Hz'.
      repeat (split; [assumption|]).
      rewrite zc_after_aux by (rewrite ?Hz'; assumption).
      replace (st_M z') with (st_K z' + st_L z') by (unfold st_L; lia).
      unfold step18 in H18. rewrite Hblank in H18.
      change (st_L (rd m)) with (Mz m - Kz m) in H18.
      change (st_K (rd m)) with (Kz m) in H18.
      change (st_M (rd m)) with (Mz m) in H18.
      destruct H18 as [Ha Hbb].
      destruct (main_K m Hm) as (HK0 & _).
      apply (ratio_step_blank (Mz m) (Kz m)); try assumption; lia.
Qed.

Lemma inv_reading n : main_inv n \/ aux_inv n -> reading n = Some (rd n).
Proof.
  intros [(H & _)|(m & _ & _ & _ & _ & H & _)]; exact H.
Qed.

Lemma inv_main n : bounded n -> is_main n -> main_inv n.
Proof.
  intros Hb Hm. destruct (inv_all n Hb) as [H|(m & _ & _ & _ & _ & _ & Ha & _)];
    [assumption|]. unfold is_main in Hm. congruence.
Qed.

Lemma inv_aux n : bounded n -> st_aux (rd n) = true -> aux_inv n.
Proof.
  intros Hb Ha. destruct (inv_all n Hb) as [(_ & Hm & _)|H]; [congruence|assumption].
Qed.

Lemma len_real n : bounded n -> reading n <> None.
Proof.
  intros Hb H. rewrite (inv_reading n (inv_all n Hb)) in H. discriminate.
Qed.

Lemma len_M n : bounded n -> 10 ^ 31 < Mz n.
Proof.
  intro Hb. destruct (inv_all n Hb)
    as [(_ & _ & _ & H & _)|(m & Hn & Hm & Hl & _ & _ & _ & _ & Hrel)]; [assumption|].
  subst n. destruct (aux_M m Hm Hl Hrel) as (_ & H & _).
  destruct Hm as (_ & _ & _ & HM & _). lia.
Qed.

Lemma len_17_x n :
  bounded n -> is_main n -> 2 ^ (Lz n - 4) <= xz n <= 2 ^ Lz n.
Proof.
  intros Hb Hm. destruct (inv_main n Hb Hm) as (_ & _ & _ & _ & H & _). exact H.
Qed.

Lemma len_17_ratio n :
  bounded n -> is_main n ->
  Z.abs (Kz n * lam_den (zc n) - lam_num (zc n) * Mz n) * 10 ^ 9
    < Mz n * lam_den (zc n).
Proof.
  intros Hb Hm. destruct (inv_main n Hb Hm) as (_ & _ & _ & _ & _ & H). exact H.
Qed.

Lemma len_K_range n :
  bounded n -> is_main n ->
  239 * Mz n < 1000 * Kz n /\ 1000 * Kz n < 601 * Mz n /\
  399 * Mz n < 1000 * Lz n.
Proof.
  intros Hb Hm. destruct (main_K n (inv_main n Hb Hm)) as (H0 & H1 & _).
  assert (HL : Lz n = Mz n - Kz n) by reflexivity. lia.
Qed.

Lemma aux_x n : aux_inv n -> 2 ^ Mz n <= xz n ^ 4.
Proof.
  intros (m & _ & _ & _ & _ & _ & Ha & _ & [H _]).
  unfold xz, st_x. rewrite Ha. exact H.
Qed.

Lemma main_x n : main_inv n -> 2 ^ Mz n <= xz n ^ 4.
Proof.
  intro Hm. destruct (main_K n Hm) as (H0 & H1 & _).
  destruct Hm as (_ & _ & _ & HM & [Hx _] & _).
  assert (HL : Lz n = Mz n - Kz n) by reflexivity.
  apply Z.le_trans with (2 ^ ((Lz n - 4) * 4)); [apply pow2_le; lia|].
  apply pow2_power; [lia|lia|assumption].
Qed.

Lemma len_aux_x n :
  bounded n -> st_aux (rd n) = true -> 2 ^ Mz n <= xz n ^ 4.
Proof. intros Hb Ha. apply aux_x, inv_aux; assumption. Qed.

Lemma len_aux_main n :
  bounded (S n) -> st_aux (rd n) = true -> is_main (S n).
Proof.
  intros Hb Ha.
  assert (Hbn : bounded n) by (intros i Hi; apply Hb; lia).
  destruct (inv_aux n Hbn Ha) as (m & Hn & Hm & Hl & Hblank & Hrd & Haux & Hok & Hrel).
  assert (Hlen : length_ok n) by (apply Hb; lia). subst n.
  destruct (aux_step m Hm Hl Hblank Hrd Haux Hok Hrel Hlen) as (z' & Hnext & Hout).
  assert (Hrd' : reading (S (S m)) = Some z') by (rewrite reading_S, Hrd; exact Hnext).
  unfold is_main. rewrite (rd_some _ _ Hrd'). apply Hout.
Qed.

Lemma len_next_main i :
  bounded (S (S i)) -> is_main i -> exists i', next_main i i'.
Proof.
  intros Hb Hm.
  assert (Hbi : bounded i) by (intros j Hj; apply Hb; lia).
  assert (Hbs : bounded (S i)) by (intros j Hj; apply Hb; lia).
  assert (Hlen : length_ok i) by (apply Hb; lia).
  pose proof (inv_main i Hbi Hm) as Hinv.
  pose proof Hinv as (Hrd & _).
  destruct (main_step i Hinv Hlen) as (z' & Hnext & Hcase).
  assert (Hrd' : reading (S i) = Some z') by (rewrite reading_S, Hrd; exact Hnext).
  pose proof (rd_some _ _ Hrd') as Hz'.
  destruct Hcase as [(Haux & _)|(Haux & _)].
  - exists (S i). unfold next_main.
    split; [assumption|split; [unfold is_main; rewrite Hz'; assumption|]].
    split; [rewrite Hrd'; discriminate|left; reflexivity].
  - assert (Ha : st_aux (rd (S i)) = true) by (rewrite Hz'; assumption).
    exists (S (S i)). unfold next_main.
    split; [assumption|split; [exact (len_aux_main (S i) Hb Ha)|]].
    split; [exact (len_real _ Hb)|right; split; [reflexivity|assumption]].
Qed.

Lemma reading_facts n :
  bounded (S n) ->
  read (rd n) <> None /\ 1000 * rd_q (rd n) < 602 * Mz n /\
  rd_q (rd n) < st_p (rd n) /\ 2 ^ Mz n <= xz n ^ 4 /\
  rd_e (rd n) ^ 4 < 2 ^ (4 * rd_D (rd n) - Mz n).
Proof.
  intro Hb.
  assert (Hbn : bounded n) by (intros i Hi; apply Hb; lia).
  assert (Hlen : length_ok n) by (apply Hb; lia).
  assert (Hfour : forall q M e : Z, 2 <= q -> Z.even q = true -> 10 ^ 31 < M ->
    1000 * q < 602 * M -> 1 <= e <= 2 ^ (5 * q / 2 + 4) ->
    e ^ 4 < 2 ^ (4 * (M + 3 * q / 2 + 1) - M)).
  { intros q M e Hq Hqe HM HqM He. apply Z.even_spec in Hqe. destruct Hqe as [h Hh].
    apply Z.le_lt_trans with ((2 ^ (5 * q / 2 + 4)) ^ 4).
    - apply Z.pow_le_mono_l. lia.
    - rewrite <- Z.pow_mul_r by lia. apply pow2_lt; lia. }
  destruct (inv_all n Hbn) as [Hm|Ha].
  - pose proof (main_x n Hm) as Hx.
    enough (read (rd n) <> None /\ 1000 * rd_q (rd n) < 602 * Mz n /\
      rd_q (rd n) < st_p (rd n) /\
      rd_e (rd n) ^ 4 < 2 ^ (4 * rd_D (rd n) - Mz n))
      as (H1 & H2 & H3 & H4) by (repeat split; assumption).
    clear Hx.
    destruct (main_K n Hm) as (HK0 & HK1 & _).
    destruct (main_data n Hm Hlen)
      as (Hread & (Hr1 & Hr12 & Hq & Hqe & Hq2) & HD & _ & (_ & He)).
    destruct Hm as (_ & Haux & Hok & HM & _).
    destruct (start_ok_data _ Hok) as (_ & Hpm & _).
    change (st_M (rd n)) with (Mz n) in Hpm.
    assert (HqM : 1000 * rd_q (rd n) < 602 * Mz n) by lia.
    split; [rewrite Hread; discriminate|].
    split; [assumption|]. split; [lia|].
    rewrite HD. apply Hfour; assumption.
  - pose proof (aux_x n Ha) as Hx.
    enough (read (rd n) <> None /\ 1000 * rd_q (rd n) < 602 * Mz n /\
      rd_q (rd n) < st_p (rd n) /\
      rd_e (rd n) ^ 4 < 2 ^ (4 * rd_D (rd n) - Mz n))
      as (H1 & H2 & H3 & H4) by (repeat split; assumption).
    clear Hx.
    destruct Ha as (m & Hn & Hm & Hl & _ & Hrd & Haux & Hok & Hrel). subst n.
    destruct (aux_data m Hm Hl Hrd Haux Hok Hrel Hlen)
      as (u & Hread & (_ & Hq12 & Hq2 & Hqe & Hqp) & HD & _ & He).
    destruct (aux_M m Hm Hl Hrel) as (_ & HMlo & _).
    destruct Hm as (_ & _ & _ & HM & _).
    assert (HqM : 1000 * rd_q (rd (S m)) < 602 * Mz (S m)) by lia.
    split; [rewrite Hread; discriminate|].
    split; [assumption|]. split; [assumption|].
    rewrite HD. apply Hfour; try assumption. lia.
Qed.

Lemma len_q n :
  bounded (S n) ->
  1000 * rd_q (rd n) < 602 * Mz n /\ rd_q (rd n) < st_p (rd n) /\
  2 ^ Mz n <= xz n ^ 4.
Proof.
  intro Hb. destruct (reading_facts n Hb) as (_ & H1 & H2 & H3 & _).
  split; [exact H1|split; [exact H2|exact H3]].
Qed.

Lemma len_read n :
  bounded (S n) -> exists o, read (rd n) = Some o.
Proof.
  intro Hb. destruct (reading_facts n Hb) as (H & _).
  destruct (read (rd n)) as [o|]; [exists o; reflexivity|elim H; reflexivity].
Qed.

Lemma len_19_upper n :
  bounded (S n) -> rd_e (rd n) ^ 4 < 2 ^ (4 * rd_D (rd n) - Mz n).
Proof. intro Hb. apply (reading_facts n Hb). Qed.

Lemma len_19_lower n :
  bounded (S n) -> is_main n ->
  2 ^ (3 * rd_q (rd n) / 2 + Kz n + 1) <= rd_e (rd n).
Proof.
  intros Hb Hm.
  assert (Hbn : bounded n) by (intros i Hi; apply Hb; lia).
  assert (Hlen : length_ok n) by (apply Hb; lia).
  destruct (main_data n (inv_main n Hbn Hm) Hlen) as (_ & _ & _ & _ & (He & _)).
  apply He.
Qed.

Lemma len_f n :
  bounded (S n) -> is_main n -> st_h (rd n) = mark_blank ->
  let D := rd_D (rd n) in
  let Y := blank_Y D (ux n) (rd_e (rd n)) in
  let f := Z.log2 Y in
  0 < Y /\ ux n < 2 ^ f /\ Y + 1 < 2 ^ (f + 1) /\
  (zc n = 1%nat -> f = D - 1) /\ (zc n <> 1%nat -> f = D - 2).
Proof.
  intros Hb Hm Hh D Y f.
  assert (Hbn : bounded n) by (intros i Hi; apply Hb; lia).
  assert (Hlen : length_ok n) by (apply Hb; lia).
  destruct (main_blank n (inv_main n Hbn Hm) Hlen Hh)
    as (HY & Hu & HYf & _ & _ & H1 & H2).
  fold D in HY, Hu, HYf, H1, H2. fold Y in HY, Hu, HYf, H1, H2.
  fold f in Hu, HYf, H1, H2.
  assert (H1f : zc n = 1%nat -> f = D - 1) by (intro Hz; apply H1, Hz).
  assert (H2f : zc n <> 1%nat -> f = D - 2) by (intro Hz; apply H2, Hz).
  clear H1 H2.
  assert (HP : 0 < 2 ^ (D - 3)).
  { destruct (main_data n (inv_main n Hbn Hm) Hlen)
      as (_ & (_ & _ & _ & _ & Hq2) & HD & _).
    pose proof (len_M n Hbn). fold D in HD. apply pow2_pos. lia. }
  split; [lia|]. split; [assumption|]. split; [assumption|].
  split; assumption.
Qed.

Lemma len_20 n :
  bounded (S n) -> is_main n -> st_h (rd n) = mark_blank -> zc n = 1%nat ->
  0 < ux n - rd_e (rd n) / 2 /\
  2 ^ (37 * Mz n) < (ux n - rd_e (rd n) / 2) ^ 50.
Proof.
  intros Hb Hm Hh Hz.
  assert (Hbn : bounded n) by (intros i Hi; apply Hb; lia).
  assert (Hlen : length_ok n) by (apply Hb; lia).
  destruct (main_blank n (inv_main n Hbn Hm) Hlen Hh)
    as (_ & _ & _ & _ & _ & H1 & _).
  destruct (H1 Hz) as (_ & H). exact H.
Qed.

Lemma len_aux_H n :
  bounded (S n) -> st_aux (rd (S n)) = true -> st_h (rd (S n)) = mark_H ->
  2 ^ (37 * Mz n) < (st_A (rd (S n)) - 2 ^ (rd_D (rd n) - 1)) ^ 50.
Proof.
  intros Hb Ha Hh.
  destruct (inv_aux (S n) Hb Ha) as (m & Hn & Hm & Hl & Hblank & _ & _ & _ & Hrel).
  injection Hn as Hn. subst m.
  destruct Hrel as [_ [(Hh' & _)|(_ & _ & _ & Hz & HA)]]; [congruence|].
  destruct (main_blank n Hm Hl Hblank) as (_ & _ & _ & _ & _ & H1 & _).
  destruct (H1 Hz) as (_ & _ & H).
  rewrite HA, Z.add_simpl_l. exact H.
Qed.

Lemma len_D n :
  bounded (S n) -> is_main n ->
  Z.abs (2 * rd_D (rd n) - (2 * Lz n + 5 * Kz n)) <= 4 * rlen n + 4.
Proof.
  intros Hb Hm.
  assert (Hbn : bounded n) by (intros i Hi; apply Hb; lia).
  assert (Hlen : length_ok n) by (apply Hb; lia).
  destruct (main_data n (inv_main n Hbn Hm) Hlen)
    as (_ & (Hr1 & _ & Hq & Hqe & _) & HD & _).
  apply Z.even_spec in Hqe. destruct Hqe as [h Hh].
  assert (HL : Lz n = Mz n - Kz n) by reflexivity. lia.
Qed.

Lemma main_next i i' :
  bounded i' -> next_main i i' ->
  main_inv i /\ length_ok i /\ main_out (rd i) (rd i').
Proof.
  intros Hb (Hm & Hm' & _ & Hcase).
  assert (Hlt : (i < i')%nat) by lia.
  assert (Hbi : bounded i) by (intros j Hj; apply Hb; lia).
  assert (Hlen : length_ok i) by (apply Hb; assumption).
  pose proof (inv_main i Hbi Hm) as Hinv.
  pose proof Hinv as (Hrd & _).
  split; [assumption|split; [assumption|]].
  destruct (main_step i Hinv Hlen) as (z' & Hnext & Hstep).
  assert (Hrd' : reading (S i) = Some z') by (rewrite reading_S, Hrd; exact Hnext).
  pose proof (rd_some _ _ Hrd') as Hz'.
  destruct Hcase as [Hi|(Hi & Ha)]; subst i'.
  - destruct Hstep as [Hout|(Haux & _)]; [rewrite Hz'; assumption|].
    unfold is_main in Hm'. rewrite Hz' in Hm'. congruence.
  - assert (Hbs : bounded (S i)) by (intros j Hj; apply Hb; lia).
    assert (Hlen' : length_ok (S i)) by (apply Hb; lia).
    destruct (inv_aux (S i) Hbs Ha)
      as (m & Hn & Hmm & Hl & Hblank & Hrda & Haux & Hok & Hrel).
    injection Hn as Hn. subst m.
    destruct (aux_step i Hmm Hl Hblank Hrda Haux Hok Hrel Hlen') as (y & Hy & Hout).
    assert (Hrdy : reading (S (S i)) = Some y) by (rewrite reading_S, Hrda; exact Hy).
    rewrite (rd_some _ _ Hrdy). assumption.
Qed.

Lemma len_18 i i' :
  bounded i' -> next_main i i' ->
  let B2 :=
    match st_h (rd i) with
    | mark_S => 2 * Lz i
    | _ => 2 * Lz i + 5 * Kz i
    end in
  Z.abs (2 * Lz i' - (2 * Lz i + 5 * Kz i)) * 10 ^ 12 <= 60 * Mz i /\
  Z.abs (4 * Kz i' - 3 * B2) * 10 ^ 12 <= 120 * Mz i.
Proof.
  intros Hb Hn. destruct (main_next i i' Hb Hn) as (_ & _ & (_ & H & _)).
  exact H.
Qed.

Lemma len_growth i i' :
  bounded i' -> next_main i i' ->
  (st_h (rd i) = mark_S -> 249 * Mz i < 100 * Mz i') /\
  (st_h (rd i) = mark_blank -> 339 * Mz i < 100 * Mz i') /\
  (st_h (rd i) = mark_blank -> zc i = 0%nat -> 474 * Mz i < 100 * Mz i').
Proof.
  intros Hb Hn. destruct (main_next i i' Hb Hn) as (Hm & _ & Hout).
  destruct (out_M i (rd i') Hm Hout) as (_ & H). exact H.
Qed.

Lemma len_growth_aux i :
  bounded (S i) -> st_aux (rd (S i)) = true ->
  135 * Mz i < 100 * Mz (S i) /\
  (bounded (S (S i)) -> 249 * Mz (S i) < 100 * Mz (S (S i))).
Proof.
  intros Hb Ha.
  destruct (inv_aux (S i) Hb Ha)
    as (m & Hn & Hm & Hl & Hblank & Hrd & Haux & Hok & Hrel).
  injection Hn as Hn. subst m.
  destruct (aux_M i Hm Hl Hrel) as (HMD & HMlo & _).
  split; [assumption|]. intro Hb'.
  assert (Hlen : length_ok (S i)) by (apply Hb'; lia).
  destruct (aux_step i Hm Hl Hblank Hrd Haux Hok Hrel Hlen) as (y & Hy & Hout).
  assert (Hrdy : reading (S (S i)) = Some y) by (rewrite reading_S, Hrd; exact Hy).
  unfold Mz at 2. rewrite (rd_some _ _ Hrdy).
  destruct (main_K i Hm) as (HK0 & HK1 & _).
  destruct (main_data i Hm Hl) as (_ & (Hr1 & Hr12 & Hq & Hqe & Hq2) & HD & _).
  destruct Hm as (_ & _ & _ & HM & _).
  destruct Hout as (_ & H18 & _). unfold step18 in H18. rewrite Hblank in H18.
  change (st_L (rd i)) with (Mz i - Kz i) in H18.
  change (st_K (rd i)) with (Kz i) in H18.
  change (st_M (rd i)) with (Mz i) in H18.
  change (st_L y) with (st_M y - st_K y) in H18.
  destruct H18 as [H18a H18b]. lia.
Qed.

Lemma len_21_step i :
  bounded (S i) -> 13 * Mz i <= 10 * Mz (S i).
Proof.
  intro Hb.
  assert (Hbi : bounded i) by (intros j Hj; apply Hb; lia).
  assert (Hlen : length_ok i) by (apply Hb; lia).
  pose proof (len_M i Hbi) as HMi.
  destruct (inv_all i Hbi) as [Hm|(m & Hn & _ & _ & _ & _ & Haux & _)].
  - pose proof Hm as (Hrd & _ & Hok & _).
    destruct (main_step i Hm Hlen) as (z' & Hnext & Hcase).
    assert (Hrd' : reading (S i) = Some z') by (rewrite reading_S, Hrd; exact Hnext).
    pose proof (rd_some _ _ Hrd') as Hz'.
    destruct Hcase as [Hout|(_ & _ & Hrel)].
    + destruct (out_M i z' Hm Hout) as (_ & HS & HB & _).
      assert (HnH : st_h (rd i) <> mark_H).
      { destruct (start_ok_data _ Hok) as (_ & _ & Hmn & _). apply Hmn. apply Hm. }
      unfold Mz at 2. rewrite Hz'.
      destruct (st_h (rd i)).
      * specialize (HB eq_refl). lia.
      * specialize (HS eq_refl). lia.
      * elim HnH. reflexivity.
    + rewrite <- Hz' in Hrel.
      destruct (aux_M i Hm Hlen Hrel) as (_ & H & _). lia.
  - subst i. destruct (len_growth_aux m Hbi Haux) as [_ H].
    specialize (H Hb). lia.
Qed.

Definition weight (j : nat) : Z :=
  if st_aux (rd j) then (if Nat.eqb (zc j) 0 then 107 else 123)
  else match st_h (rd j) with
       | mark_blank => if Nat.eqb (zc j) 0 then 100 else 81
       | _ => 100
       end.

Lemma weight_range j : 81 <= weight j <= 123.
Proof.
  unfold weight. destruct (st_aux (rd j)); destruct (Nat.eqb (zc j) 0);
    destruct (st_h (rd j)); lia.
Qed.

Lemma weight_step j :
  bounded (S j) -> 2 * (weight j * Mz j) <= weight (S j) * Mz (S j).
Proof.
  intro Hb.
  assert (Hbj : bounded j) by (intros i Hi; apply Hb; lia).
  assert (Hlen : length_ok j) by (apply Hb; lia).
  pose proof (len_M j Hbj) as HMj.
  destruct (inv_all j Hbj)
    as [Hm|(m & Hn & Hm & Hl & Hblank & Hrd & Haux & Hok & Hrel)].
  - pose proof Hm as (Hrd & Haux & Hok & _).
    destruct (main_step j Hm Hlen) as (z' & Hnext & Hcase).
    assert (Hrd' : reading (S j) = Some z') by (rewrite reading_S, Hrd; exact Hnext).
    pose proof (rd_some _ _ Hrd') as Hz'.
    destruct Hcase as [Hout|(Haux' & Hblank & Hrel)].
    + destruct (out_M j z' Hm Hout) as (HM' & HS & HB & HB0).
      assert (HnH : st_h (rd j) <> mark_H).
      { destruct (start_ok_data _ Hok) as (_ & _ & Hmn & _). apply Hmn. assumption. }
      assert (Haux' : st_aux (rd (S j)) = false) by (rewrite Hz'; apply Hout).
      pose proof (zc_main j Haux Haux') as Hzc.
      assert (HMS : Mz (S j) = st_M z') by (unfold Mz; rewrite Hz'; reflexivity).
      pose proof (weight_range (S j)) as Hw'.
      unfold weight at 1. rewrite Haux.
      destruct (st_h (rd j)) eqn:Hh; [| |elim HnH; reflexivity].
      * assert (Hw : weight (S j) = 100).
        { unfold weight. rewrite Haux', Hzc. destruct (st_h (rd (S j))); reflexivity. }
        rewrite Hw, HMS. specialize (HB eq_refl). specialize (HB0 eq_refl).
        destruct (Nat.eqb_spec (zc j) 0) as [Hz|Hz]; [specialize (HB0 Hz)|]; lia.
      * specialize (HS eq_refl). rewrite HMS.
        assert (81 * st_M z' <= weight (S j) * st_M z')
          by (apply Z.mul_le_mono_nonneg_r; lia).
        lia.
    + assert (Haux1 : st_aux (rd (S j)) = true) by (rewrite Hz'; assumption).
      rewrite <- Hz' in Hrel.
      destruct (aux_M j Hm Hlen Hrel) as (_ & HMlo & _ & HM0).
      unfold weight. rewrite Haux, Haux1, (zc_aux j Haux1), Hblank.
      destruct (Nat.eqb_spec (zc j) 0) as [Hz|Hz]; [specialize (HM0 Hz)|]; lia.
  - subst j.
    destruct (aux_step m Hm Hl Hblank Hrd Haux Hok Hrel Hlen) as (y & Hy & Hout).
    assert (Hrdy : reading (S (S m)) = Some y) by (rewrite reading_S, Hrd; exact Hy).
    pose proof (rd_some _ _ Hrdy) as Hy'.
    destruct (len_growth_aux m Hbj Haux) as [_ H].
    specialize (H Hb).
    assert (Haux2 : st_aux (rd (S (S m))) = false) by (rewrite Hy'; apply Hout).
    pose proof Hm as (_ & Hauxm & _).
    assert (Hw : weight (S (S m)) = 100).
    { unfold weight. rewrite Haux2, (zc_after_aux m Hauxm Hblank Haux Haux2).
      destruct (st_h (rd (S (S m)))); reflexivity. }
    rewrite Hw. unfold weight. rewrite Haux.
    destruct (Nat.eqb (zc (S m)) 0); lia.
Qed.

Lemma len_21 i n :
  bounded (i + n) -> 2 ^ Z.of_nat n * Mz i <= 10 * Mz (i + n).
Proof.
  intro Hb.
  assert (Hpot : 2 ^ Z.of_nat n * (weight i * Mz i) <= weight (i + n) * Mz (i + n)).
  { induction n as [|n IH].
    - rewrite Nat.add_0_r. change (2 ^ Z.of_nat 0) with 1. lia.
    - rewrite Nat.add_succ_r in *.
      assert (Hbn : bounded (i + n)) by (intros j Hj; apply Hb; lia).
      specialize (IH Hbn). pose proof (weight_step (i + n) Hb) as Hs.
      rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. lia. }
  assert (Hbi : bounded i) by (intros j Hj; apply Hb; lia).
  pose proof (len_M i Hbi) as HMi. pose proof (len_M _ Hb) as HMn.
  pose proof (weight_range i) as Hwi. pose proof (weight_range (i + n)) as Hwn.
  assert (Hp : 0 < 2 ^ Z.of_nat n) by (apply pow2_pos; lia).
  assert (H1 : 2 ^ Z.of_nat n * (81 * Mz i) <= 2 ^ Z.of_nat n * (weight i * Mz i)).
  { apply Z.mul_le_mono_nonneg_l; [lia|]. apply Z.mul_le_mono_nonneg_r; lia. }
  assert (H2 : weight (i + n) * Mz (i + n) <= 123 * Mz (i + n))
    by (apply Z.mul_le_mono_nonneg_r; lia).
  assert (H3 : 81 * (2 ^ Z.of_nat n * Mz i) = 2 ^ Z.of_nat n * (81 * Mz i)) by ring.
  set (X := 2 ^ Z.of_nat n * Mz i) in *.
  clear - H1 H2 H3 Hpot HMn. lia.
Qed.
