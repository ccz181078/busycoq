Require Import ZArith Lia List Uint63.
Import ListNotations.
Open Scope Z_scope.

Definition W : Z := 2147483648.

Fixpoint val (l : list int) : Z :=
  match l with [] => 0 | x :: l => to_Z x + W * val l end.
Definition ok (l : list int) := Forall (fun x => 0 <= to_Z x < W) l.

Lemma wB_val : wB = 9223372036854775808.
Proof. reflexivity. Qed.

Lemma to_Z_bound x : 0 <= to_Z x < 9223372036854775808.
Proof. rewrite <- wB_val. apply Uint63.to_Z_bounded. Qed.

Lemma add_small x y : to_Z x + to_Z y < 9223372036854775808 ->
  to_Z (x + y)%uint63 = to_Z x + to_Z y.
Proof.
  intro H. rewrite add_spec, wB_val. apply Z.mod_small.
  pose proof (to_Z_bound x). pose proof (to_Z_bound y). lia.
Qed.

Lemma mul_small x y : to_Z x * to_Z y < 9223372036854775808 ->
  to_Z (x * y)%uint63 = to_Z x * to_Z y.
Proof.
  intro H. rewrite mul_spec, wB_val. apply Z.mod_small.
  pose proof (to_Z_bound x). pose proof (to_Z_bound y). split; [apply Z.mul_nonneg_nonneg|]; lia.
Qed.

Definition BB : int := 2147483648%uint63.

Lemma low_spec x : to_Z (x mod BB)%uint63 = to_Z x mod W.
Proof. rewrite mod_spec. reflexivity. Qed.

Lemma high_spec x : to_Z (x / BB)%uint63 = to_Z x / W.
Proof. rewrite div_spec. reflexivity. Qed.

Lemma split_spec x : to_Z x = to_Z (x mod BB)%uint63 + W * to_Z (x / BB)%uint63.
Proof.
  rewrite low_spec, high_spec. pose proof (Z.div_mod (to_Z x) W ltac:(discriminate)). unfold W in *. lia.
Qed.

Lemma low_bound x : 0 <= to_Z (x mod BB)%uint63 < W.
Proof. rewrite low_spec. apply Z.mod_pos_bound. reflexivity. Qed.

Fixpoint addc (a b : list int) (c : int) {struct a} : list int :=
  match a, b with
  | x :: a, y :: b => let s := (x + y + c)%uint63 in (s mod BB)%uint63 :: addc a b (s / BB)%uint63
  | [], _ => (fix inc (b : list int) (c : int) : list int :=
      match b with
      | [] => [c]
      | y :: b => let s := (y + c)%uint63 in (s mod BB)%uint63 :: inc b (s / BB)%uint63
      end) b c
  | _, [] => (fix inc (b : list int) (c : int) : list int :=
      match b with
      | [] => [c]
      | y :: b => let s := (y + c)%uint63 in (s mod BB)%uint63 :: inc b (s / BB)%uint63
      end) a c
  end.

Fixpoint inc (b : list int) (c : int) : list int :=
  match b with
  | [] => [c]
  | y :: b => let s := (y + c)%uint63 in (s mod BB)%uint63 :: inc b (s / BB)%uint63
  end.

Lemma inc_spec b : forall c, ok b -> 0 <= to_Z c < 2 ->
  val (inc b c) = val b + to_Z c /\ ok (inc b c).
Proof.
  induction b as [|y b IH]; intros c Hb Hc.
  - cbn [inc val]. split; [lia|]. constructor; [unfold W; lia|constructor].
  - inversion Hb as [|? ? Hy Hb']. subst. cbn [inc].
    assert (S : to_Z (y + c)%uint63 = to_Z y + to_Z c) by (apply add_small; unfold W in *; lia).
    assert (C : 0 <= to_Z ((y + c) / BB)%uint63 < 2).
    { rewrite high_spec, S. split; [apply Z.div_pos; unfold W in *; lia|].
      apply Z.div_lt_upper_bound; unfold W in *; lia. }
    destruct (IH _ Hb' C) as [V O]. split.
    + cbn [val]. rewrite V. pose proof (split_spec (y + c)%uint63). lia.
    + constructor; [apply low_bound|exact O].
Qed.

Lemma addc_spec a : forall b c, ok a -> ok b -> 0 <= to_Z c < 2 ->
  val (addc a b c) = val a + val b + to_Z c /\ ok (addc a b c).
Proof.
  induction a as [|x a IH]; intros b c Ha Hb Hc.
  - change (addc [] b c) with (inc b c). destruct (inc_spec b c Hb Hc) as [V O].
    split; [rewrite V; reflexivity|exact O].
  - destruct b as [|y b].
    + change (addc (x :: a) [] c) with (inc (x :: a) c).
      destruct (inc_spec (x :: a) c Ha Hc) as [V O]. split; [rewrite V; cbn [val]; lia|exact O].
    + inversion Ha as [|? ? Hx Ha']. inversion Hb as [|? ? Hy Hb']. subst.
      cbn [addc].
      assert (S0 : to_Z (x + y)%uint63 = to_Z x + to_Z y) by (apply add_small; unfold W in *; lia).
      assert (S : to_Z (x + y + c)%uint63 = to_Z x + to_Z y + to_Z c).
      { rewrite add_small; rewrite S0; unfold W in *; lia. }
      assert (C : 0 <= to_Z ((x + y + c) / BB)%uint63 < 2).
      { rewrite high_spec, S. split; [apply Z.div_pos; unfold W in *; lia|].
        apply Z.div_lt_upper_bound; unfold W in *; lia. }
      destruct (IH b _ Ha' Hb' C) as [V O]. split.
      * cbn [val]. rewrite V. pose proof (split_spec (x + y + c)%uint63). lia.
      * constructor; [apply low_bound|exact O].
Qed.

Fixpoint row (a : list int) (k c : int) : list int :=
  match a with
  | [] => [c]
  | x :: a => let s := (x * k + c)%uint63 in (s mod BB)%uint63 :: row a k (s / BB)%uint63
  end.

Lemma row_spec a : forall k c, ok a -> 0 <= to_Z k < W -> 0 <= to_Z c < W ->
  val (row a k c) = val a * to_Z k + to_Z c /\ ok (row a k c).
Proof.
  induction a as [|x a IH]; intros k c Ha Hk Hc.
  - cbn [row val]. split; [lia|]. constructor; [exact Hc|constructor].
  - inversion Ha as [|? ? Hx Ha']. subst. cbn [row].
    assert (M : to_Z x * to_Z k <= (W - 1) * (W - 1)).
    { apply Z.mul_le_mono_nonneg; lia. }
    assert (P : to_Z (x * k)%uint63 = to_Z x * to_Z k).
    { apply mul_small. unfold W in *. lia. }
    assert (S : to_Z (x * k + c)%uint63 = to_Z x * to_Z k + to_Z c).
    { rewrite add_small; rewrite P; unfold W in *; lia. }
    assert (C : 0 <= to_Z ((x * k + c) / BB)%uint63 < W).
    { rewrite high_spec, S. split.
      - apply Z.div_pos; [|reflexivity].
        assert (0 <= to_Z x * to_Z k) by (apply Z.mul_nonneg_nonneg; lia). lia.
      - apply Z.div_lt_upper_bound; [reflexivity|]. unfold W in *. lia. }
    destruct (IH k _ Ha' Hk C) as [V O]. split.
    + cbn [val]. rewrite V. pose proof (split_spec (x * k + c)%uint63). lia.
    + constructor; [apply low_bound|exact O].
Qed.

Fixpoint mull (a b : list int) : list int :=
  match b with
  | [] => []
  | y :: b => addc (row a y 0%uint63) (0%uint63 :: mull a b) 0%uint63
  end.

Lemma mull_spec b : forall a, ok a -> ok b -> val (mull a b) = val a * val b /\ ok (mull a b).
Proof.
  induction b as [|y b IH]; intros a Ha Hb.
  - cbn. split; [lia|constructor].
  - inversion Hb as [|? ? Hy Hb']. subst. cbn [mull].
    destruct (IH a Ha Hb') as [V O].
    assert (Z0 : to_Z 0%uint63 = 0) by reflexivity.
    destruct (row_spec a y 0%uint63 Ha Hy) as [V1 O1]; [rewrite Z0; unfold W; lia|].
    assert (O2 : ok (0%uint63 :: mull a b)).
    { constructor; [rewrite Z0; unfold W; lia|exact O]. }
    destruct (addc_spec _ _ 0%uint63 O1 O2) as [V3 O3]; [rewrite Z0; lia|].
    split; [|exact O3]. rewrite V3, V1. cbn [val]. rewrite V, Z0. ring.
Qed.

Fixpoint divs (a : list int) (d : int) : list int * int :=
  match a with
  | [] => ([], 0%uint63)
  | x :: a =>
    let '(qs, r) := divs a d in
    let v := (r * 2147483648 + x)%uint63 in
    ((v / d)%uint63 :: qs, (v mod d)%uint63)
  end.

Lemma divs_spec a : forall d, ok a -> 0 < to_Z d < W ->
  val a = to_Z d * val (fst (divs a d)) + to_Z (snd (divs a d)) /\
  0 <= to_Z (snd (divs a d)) < to_Z d /\ ok (fst (divs a d)).
Proof.
  induction a as [|x a IH]; intros d Ha Hd.
  - cbn [divs fst snd val]. change (to_Z 0%uint63) with 0. split; [lia|]. split; [lia|constructor].
  - inversion Ha as [|? ? Hx Ha']. subst. cbn [divs].
    destruct (IH d Ha' Hd) as (V & R & O). destruct (divs a d) as [qs r]. cbn [fst snd] in *.
    assert (B : to_Z r * W <= (W - 1) * W) by (apply Z.mul_le_mono_nonneg_r; unfold W in *; lia).
    assert (P : to_Z (r * 2147483648)%uint63 = to_Z r * W).
    { apply mul_small. change (to_Z 2147483648%uint63) with W. unfold W in *. lia. }
    assert (S : to_Z (r * 2147483648 + x)%uint63 = to_Z r * W + to_Z x).
    { rewrite add_small; rewrite P; unfold W in *; lia. }
    set (v := (r * 2147483648 + x)%uint63) in *.
    pose proof (Z.div_mod (to_Z v) (to_Z d)) as DM.
    pose proof (Z.mod_pos_bound (to_Z v) (to_Z d)) as MB.
    pose proof (to_Z_bound v) as VB.
    split; [|split].
    + cbn [val]. rewrite div_spec, mod_spec, V.
      assert (to_Z v = to_Z d * (to_Z v / to_Z d) + to_Z v mod to_Z d) by (apply DM; lia).
      nia.
    + rewrite mod_spec. apply MB. lia.
    + constructor; [|exact O]. rewrite div_spec. split; [apply Z.div_pos; lia|].
      apply Z.div_lt_upper_bound; [lia|]. rewrite S. nia.
Qed.

Definition divl (a : list int) (d : int) := fst (divs a d).

Lemma divl_spec a d : ok a -> 0 < to_Z d < W -> val (divl a d) = val a / to_Z d /\ ok (divl a d).
Proof.
  intros Ha Hd. destruct (divs_spec a d Ha Hd) as (V & R & O). split; [|exact O].
  unfold divl. apply Z.div_unique with (to_Z (snd (divs a d))); [left; exact R|exact V].
Qed.

Fixpoint trim (l : list int) : list int :=
  match l with
  | [] => []
  | x :: l => match trim l with
              | [] => if (x =? 0)%uint63 then [] else [x]
              | l' => x :: l'
              end
  end.

Lemma trim_spec l : ok l -> val (trim l) = val l /\ ok (trim l).
Proof.
  induction 1 as [|x l Hx Hl IH]; [split; [reflexivity|constructor]|].
  destruct IH as [V O]. cbn [trim val]. destruct (trim l) eqn:E.
  - destruct (x =? 0)%uint63 eqn:Z0.
    + apply eqb_correct in Z0. subst x. split; [|constructor].
      cbn [val] in *. rewrite <- V. reflexivity.
    + split; [|constructor; [exact Hx|constructor]]. cbn [val] in *. rewrite <- V. reflexivity.
  - split; [|constructor; assumption]. cbn [val] in *. rewrite <- V. reflexivity.
Qed.

Fixpoint limbs (n : nat) (z : Z) : list int :=
  match n with
  | O => []
  | S n => if z =? 0 then [] else of_Z (Z.land z 2147483647) :: limbs n (Z.shiftr z 31)
  end.

Lemma limbs_spec n : forall z, 0 <= z < 2 ^ (31 * Z.of_nat n) ->
  val (limbs n z) = z /\ ok (limbs n z).
Proof.
  induction n as [|n IH]; intros z Hz.
  - cbn in *. split; [lia|constructor].
  - cbn [limbs]. destruct (Z.eqb_spec z 0) as [->|NZ]; [split; [reflexivity|constructor]|].
    assert (L : Z.land z 2147483647 = z mod W).
    { change 2147483647 with (Z.ones 31). rewrite Z.land_ones by lia. reflexivity. }
    assert (R : Z.shiftr z 31 = z / W).
    { rewrite Z.shiftr_div_pow2 by lia. reflexivity. }
    assert (M : 0 <= z mod W < W) by (apply Z.mod_pos_bound; reflexivity).
    assert (T : to_Z (of_Z (Z.land z 2147483647)) = z mod W).
    { rewrite L, of_Z_spec. apply Z.mod_small. change wB with 9223372036854775808. unfold W in *. lia. }
    assert (Q : 0 <= Z.shiftr z 31 < 2 ^ (31 * Z.of_nat n)).
    { rewrite R. split; [apply Z.div_pos; [lia|reflexivity]|].
      apply Z.div_lt_upper_bound; [reflexivity|]. change W with (2 ^ 31).
      rewrite <- Z.pow_add_r by lia.
      replace (31 + 31 * Z.of_nat n) with (31 * Z.of_nat (S n)) by lia. lia. }
    destruct (IH _ Q) as [V O]. split.
    + cbn [val]. rewrite T, V, R. pose proof (Z.div_mod z W ltac:(discriminate)). unfold W in *. lia.
    + constructor; [rewrite T; exact M|exact O].
Qed.

Definition of_Zl (z : Z) := limbs (Z.to_nat (Z.log2 z / 31 + 1)) z.

Lemma of_Zl_spec z : 0 <= z -> val (of_Zl z) = z /\ ok (of_Zl z).
Proof.
  intro Hz. apply limbs_spec. split; [exact Hz|].
  pose proof (Z.log2_nonneg z) as L.
  destruct (Z.eq_dec z 0) as [->|NZ]; [vm_compute; reflexivity|].
  destruct (Z.log2_spec z) as [_ U]; [lia|].
  eapply Z.lt_le_trans; [exact U|]. apply Z.pow_le_mono_r; [lia|].
  rewrite Z2Nat.id.
  - pose proof (Z.div_mod (Z.log2 z) 31 ltac:(lia)).
    pose proof (Z.mod_pos_bound (Z.log2 z) 31 ltac:(lia)). lia.
  - pose proof (Z.div_pos (Z.log2 z) 31 L ltac:(lia)). lia.
Qed.

Definition mulN (x y : Z) : Z := val (mull (of_Zl x) (of_Zl y)).
Definition mulZ (x y : Z) : Z := Z.sgn x * Z.sgn y * mulN (Z.abs x) (Z.abs y).

Lemma mulZ_spec x y : mulZ x y = x * y.
Proof.
  unfold mulZ, mulN.
  destruct (of_Zl_spec (Z.abs x)) as [V1 O1]; [lia|].
  destruct (of_Zl_spec (Z.abs y)) as [V2 O2]; [lia|].
  destruct (mull_spec _ _ O1 O2) as [V _]. rewrite V, V1, V2.
  pose proof (Z.sgn_abs x). pose proof (Z.sgn_abs y). nia.
Qed.

Definition pow2l (p : Z) : list int :=
  List.repeat 0%uint63 (Z.to_nat (p / 31)) ++ [of_Z (2 ^ (p mod 31))].

Lemma pow2l_spec p : 0 <= p -> val (pow2l p) = 2 ^ p /\ ok (pow2l p).
Proof.
  intro Hp. unfold pow2l.
  assert (M : 0 <= p mod 31 < 31) by (apply Z.mod_pos_bound; lia).
  assert (B : 0 < 2 ^ (p mod 31) < W).
  { split; [apply Z.pow_pos_nonneg; lia|]. change W with (2 ^ 31). apply Z.pow_lt_mono_r; lia. }
  assert (T : to_Z (of_Z (2 ^ (p mod 31))) = 2 ^ (p mod 31)).
  { rewrite of_Z_spec. apply Z.mod_small. change wB with 9223372036854775808. unfold W in *. lia. }
  assert (G : forall n, val (List.repeat 0%uint63 n ++ [of_Z (2 ^ (p mod 31))])
                        = 2 ^ (31 * Z.of_nat n) * 2 ^ (p mod 31) /\
                        ok (List.repeat 0%uint63 n ++ [of_Z (2 ^ (p mod 31))])).
  { induction n as [|n [V O]].
    - cbn [List.repeat app val]. rewrite T. split; [change (31 * Z.of_nat 0) with 0; lia|].
      constructor; [rewrite T; lia|constructor].
    - cbn [List.repeat app val]. rewrite V. split.
      + change (to_Z 0%uint63) with 0.
        replace (31 * Z.of_nat (S n)) with (31 + 31 * Z.of_nat n) by lia.
        rewrite Z.pow_add_r by lia. change (2 ^ 31) with W. ring.
      + constructor; [change (to_Z 0%uint63) with 0; unfold W; lia|exact O]. }
  destruct (G (Z.to_nat (p / 31))) as [V O]. split; [|exact O].
  pose proof (Z.div_pos p 31 Hp ltac:(lia)) as DP.
  rewrite V, Z2Nat.id by exact DP. rewrite <- Z.pow_add_r by lia.
  f_equal. pose proof (Z.div_mod p 31 ltac:(lia)). lia.
Qed.
