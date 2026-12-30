From BusyCoq Require Import W28Defs W28Init W28Coord W28Length W28Count.
From Coq Require Import ZArith List Bool Lia.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.

Local Opaque reading.

Definition origin_pt (t : nat) : Prop :=
  reading t <> None /\ is_main t /\ zc t = O.

Definition S_run (t z : nat) : Prop :=
  origin_pt t /\
  forall k, (k < z)%nat ->
    reading (t + k) <> None /\ is_main (t + k) /\ st_h (rd (t + k)) = mark_S.

Fixpoint tab (z : nat) : Z * Z :=
  match z with
  | O => (256, 384)
  | S y => (fst (tab y) + 5 * snd (tab y) / 2, 3 * fst (tab y) / 2)
  end.

Definition tL (z : nat) : Z := 2 * fst (tab z).
Definition tA (z : nat) : Z := 3 * snd (tab z).
Definition tC (z : nat) : Z := 5 * snd (tab z).

Definition prev_top (s : Z) (i : nat) : Z :=
  if st_aux (rd (i - 1))
  then Tplus s (i - 2) - Tminus s (i - 1) + Tplus s (i - 1)
  else Tplus s (i - 1).

Definition grp1 (s : Z) (m : nat) : Z :=
  (if Nat.eqb m 0 then Zs s 0 else prev_top s m)
  - match st_h (rd m) with
    | mark_S => 3 * 2 ^ (s + cpos m + Lz m)
    | _ => 0
    end.

Definition pending (s : Z) (n : nat) : Z :=
  if Nat.eqb n 0 then Zs s 0
  else if st_aux (rd n) then Tplus s (n - 1) else prev_top s n.

Definition ones_between (s : Z) (n : nat) (L a b : Z) : Prop :=
  forall k,
    (a * 10000 + 1024) * L <= 5120000 * k ->
    5120000 * k < (b * 10000 - 1024) * L ->
    Z.testbit (Gv s n) (s + k) = true.

Lemma hi_pw a b : 0 <= a -> 0 <= b -> 2 ^ a * 2 ^ b = 2 ^ (a + b).
Proof. intros. symmetry. apply Z.pow_add_r; assumption. Qed.

Lemma hi_pw_le a b : a <= b -> 2 ^ a <= 2 ^ b.
Proof. intros. apply Z.pow_le_mono_r; lia. Qed.

Lemma hi_pw_pos a : 0 <= a -> 0 < 2 ^ a.
Proof. intros. apply Z.pow_pos_nonneg; lia. Qed.

Lemma hi_pw_nonneg a : 0 <= 2 ^ a.
Proof. apply Z.pow_nonneg. lia. Qed.

Lemma hi_pw_S a : 0 <= a -> 2 ^ (a + 1) = 2 * 2 ^ a.
Proof. intros. rewrite Z.pow_add_r by lia. change (2 ^ 1) with 2. ring. Qed.

Lemma hi_pw_up a c : 0 <= a -> 0 <= c -> 2 ^ (a + c) = 2 ^ c * 2 ^ a.
Proof. intros. rewrite Z.pow_add_r by lia. ring. Qed.

Lemma hi_pw_div a b : 0 <= a <= b -> (2 ^ a | 2 ^ b).
Proof.
  intros H. exists (2 ^ (b - a)).
  rewrite hi_pw by lia. f_equal. lia.
Qed.

Lemma high_run_neg R H v w k :
  0 <= v -> - 2 ^ v < R -> R < 0 -> (2 ^ w | H) -> v <= k < w ->
  Z.testbit (R + H) k = true.
Proof.
  intros Hv HR1 HR2 [c Hc] Hk.
  assert (Hw : 0 < 2 ^ w) by (apply hi_pw_pos; lia).
  rewrite <- (Z.mod_pow2_bits_low (R + H) w k) by lia.
  rewrite Hc, Z.mod_add by lia.
  rewrite Z.mod_pow2_bits_low by lia.
  replace R with (Z.lnot (- R - 1)) by (unfold Z.lnot; lia).
  rewrite Z.lnot_spec by lia.
  rewrite <- (Z.mod_small (- R - 1) (2 ^ v)) by lia.
  rewrite Z.mod_pow2_bits_high by lia.
  reflexivity.
Qed.

Lemma high_run_pos R H v w k :
  0 <= v -> 0 <= R -> R < 2 ^ v -> (2 ^ w | H) -> v <= k < w ->
  Z.testbit (R + H) k = false.
Proof.
  intros Hv HR1 HR2 [c Hc] Hk.
  assert (Hw : 0 < 2 ^ w) by (apply hi_pw_pos; lia).
  rewrite <- (Z.mod_pow2_bits_low (R + H) w k) by lia.
  rewrite Hc, Z.mod_add by lia.
  rewrite Z.mod_pow2_bits_low by lia.
  rewrite <- (Z.mod_small R (2 ^ v)) by lia.
  apply Z.mod_pow2_bits_high. lia.
Qed.

Lemma hi_bnd n m : bounded n -> (m <= n)%nat -> bounded m.
Proof. intros H Hm i Hi. apply H. lia. Qed.

Lemma hi_rd n i : bounded n -> (i <= n)%nat -> reading i = Some (rd i).
Proof.
  intros H Hi.
  pose proof (len_real i (hi_bnd n i H Hi)) as Hr.
  unfold rd. destruct (reading i); [reflexivity | congruence].
Qed.

Lemma hi_next n i : bounded n -> (i < n)%nat -> next (rd i) = Some (rd (S i)).
Proof.
  intros H Hi.
  destruct (coord_reading_prev i) as (z & z' & Hz & Hz' & Hn).
  - rewrite (hi_rd n (S i) H) by lia. discriminate.
  - unfold rd. rewrite Hz, Hz'. exact Hn.
Qed.

Lemma hi_nu2 e k : 0 <= e -> 0 <= k -> nu2 (2 ^ e * (2 * k + 1)) = e.
Proof.
  intros He Hk. revert e He. apply natlike_ind.
  - rewrite Z.pow_0_r, Z.mul_1_l.
    destruct k as [|p|p]; [reflexivity | reflexivity | lia].
  - intros e He IH.
    rewrite Z.pow_succ_r by lia. rewrite <- Z.mul_assoc.
    assert (Hp : 0 < 2 ^ e * (2 * k + 1)).
    { apply Z.mul_pos_pos; [apply hi_pw_pos; lia | lia]. }
    destruct (2 ^ e * (2 * k + 1)) as [|p|p]; try lia.
    change (2 * Zpos p) with (Zpos (xO p)).
    cbn [nu2 nu2_pos]. cbn [nu2] in IH. lia.
Qed.

Lemma hi_ok_main z :
  start_ok z = true -> st_aux z = false ->
  st_p z = st_M z - 1 /\ st_h z <> mark_H /\ 0 < st_A z.
Proof.
  unfold start_ok, start_in_range. intros H Ha. rewrite Ha in H.
  apply andb_prop in H as [H1 H2].
  apply andb_prop in H1 as [H0 _].
  apply andb_prop in H0 as [HA _].
  apply andb_prop in H2 as [Hp Hh].
  apply Z.ltb_lt in HA. apply Z.eqb_eq in Hp.
  repeat split; try lia.
  intros E. rewrite E in Hh. discriminate.
Qed.

Lemma hi_ok_aux z :
  start_ok z = true -> st_aux z = true ->
  st_h z <> mark_blank /\ (st_p z = st_M z - 2 \/ st_p z = st_M z - 1).
Proof.
  unfold start_ok. intros H Ha. rewrite Ha in H.
  apply andb_prop in H as [H1 H2].
  apply andb_prop in H1 as [_ Hp].
  split.
  - intros E. rewrite E in H2. discriminate.
  - apply orb_prop in Hp as [Hp | Hp]; apply Z.eqb_eq in Hp; lia.
Qed.

Lemma hi_next_inv z z' :
  next z = Some z' ->
  start_ok z = true /\ exists o, read z = Some o /\ next_raw z o = Some z'.
Proof.
  unfold next. destruct (start_ok z); [|discriminate].
  destruct (read z) as [o|]; [|discriminate].
  destruct (next_raw z o) as [w|] eqn:E; [|discriminate].
  destruct (start_in_range w); [|discriminate].
  intros H. injection H as <-.
  split; [reflexivity|]. exists o. split; [reflexivity | exact E].
Qed.

Lemma hi_read_fields z o :
  read z = Some o -> res_D o = rd_D z /\ res_e o = rd_e z /\ res_q o = rd_q z.
Proof.
  unfold read, rd_D, rd_e, rd_q, read_segs.
  destruct (parse (st_A z)) as [[l u]|]; [|discriminate].
  destruct (_ && _ && _ && _); [|discriminate].
  intros H. injection H as <-. cbn [res_D res_e res_q].
  repeat split; reflexivity.
Qed.

Lemma hi_ret d v a z' :
  ret d v a = Some z' ->
  st_aux z' = false /\ st_h z' <> mark_H /\ 0 <= d /\
  exists beta, 0 <= beta <= 1 /\ st_L z' = d + 1 + beta.
Proof.
  unfold ret.
  destruct (_ && _ && _ && _ && _ && _) eqn:E; [|discriminate].
  intros H. injection H as <-.
  repeat (apply andb_prop in E as [E ?]).
  apply Z.ltb_lt in E.
  match goal with H : (v <=? 2 ^ d) = true |- _ => apply Z.leb_le in H; rename H into Hv end.
  match goal with H : (1 <=? ret_J a) = true |- _ => apply Z.leb_le in H; rename H into HJ end.
  assert (Hd : 0 <= d).
  { destruct (Z_lt_le_dec d 0) as [Hn|Hn]; [|exact Hn].
    rewrite Z.pow_neg_r in Hv by lia. lia. }
  split; [reflexivity|]. split.
  { unfold ret_start. cbn [st_h]. destruct (ret_beta a =? 1); discriminate. }
  split; [exact Hd|].
  exists (ret_beta a).
  split.
  { unfold ret_beta. pose proof (Z.mod_pos_bound a 2). lia. }
  assert (HA : st_A (ret_start d v a)
               = 2 ^ (ret_J a - 1) * (2 * (2 ^ d - v) + 1)).
  { unfold ret_start. cbn [st_A]. rewrite hi_pw_S by exact Hd. ring. }
  unfold st_L, st_K. rewrite HA, hi_nu2 by lia.
  unfold ret_start, ret_n. cbn [st_M]. lia.
Qed.

Lemma hi_step_nonblank z z' :
  next z = Some z' -> st_h z <> mark_blank ->
  st_aux z' = false /\ 0 <= rd_D z /\
  exists beta, 0 <= beta <= 1 /\ st_L z' = rd_D z + 1 + beta.
Proof.
  intros H Hh. destruct (hi_next_inv z z' H) as (_ & o & Hr & Hn).
  destruct (hi_read_fields z o Hr) as (HD & He & Hq).
  unfold next_raw in Hn. cbv zeta in Hn. rewrite HD in Hn.
  destruct (st_h z).
  - congruence.
  - apply hi_ret in Hn as (H1 & _ & H2 & H3). auto.
  - destruct (_ <? _); [|discriminate].
    apply hi_ret in Hn as (H1 & _ & H2 & H3). auto.
Qed.

Lemma hi_step_main z z' :
  next z = Some z' -> st_aux z' = false ->
  exists d beta, (d = rd_D z \/ d = rd_D z + 1) /\ 0 <= beta <= 1 /\
    st_L z' = d + 1 + beta /\ 0 <= rd_D z.
Proof.
  intros H Ha. destruct (st_h z) eqn:Hh.
  2,3: destruct (hi_step_nonblank z z' H) as (_ & HD & beta & Hb & HL);
    [rewrite Hh; discriminate | exists (rd_D z), beta; auto].
  destruct (hi_next_inv z z' H) as (_ & o & Hr & Hn).
  destruct (hi_read_fields z o Hr) as (HD & He & Hq).
  unfold next_raw in Hn. cbv zeta in Hn. rewrite HD, Hh in Hn.
  destruct (_ && _ && _) eqn:E; [|discriminate].
  destruct (Z.even (res_e o)).
  { injection Hn as <-. discriminate. }
  destruct (Z.log2 _ =? rd_D z - 1).
  { injection Hn as <-. discriminate. }
  apply hi_ret in Hn as (_ & _ & H2 & beta & Hb & HL).
  exists (rd_D z + 1), beta.
  repeat split; try (right; reflexivity); try lia.
  apply andb_prop in E as [_ E].
  rewrite orb_false_r in E. apply Z.eqb_eq in E.
  pose proof (Z.log2_nonneg (blank_Y (rd_D z) (res_u o) (res_e o))). lia.
Qed.

Lemma hi_step_aux z z' :
  next z = Some z' -> st_aux z' = true ->
  st_h z = mark_blank /\
  ((Z.even (rd_e z) = true /\ st_h z' = mark_S /\ st_M z' = rd_D z /\
    (st_p z' = rd_D z - 2 \/ st_p z' = rd_D z - 1)) \/
   (Z.even (rd_e z) = false /\ st_h z' = mark_H /\ st_M z' = rd_D z + 1 /\
    st_p z' = rd_D z)).
Proof.
  intros H Ha.
  assert (Hh : st_h z = mark_blank).
  { destruct (st_h z) eqn:Hh; [reflexivity | |];
      destruct (hi_step_nonblank z z' H) as (Hm & _);
      try (rewrite Hh; discriminate); congruence. }
  split; [exact Hh|].
  destruct (hi_next_inv z z' H) as (_ & o & Hr & Hn).
  destruct (hi_read_fields z o Hr) as (HD & He & Hq).
  unfold next_raw in Hn. cbv zeta in Hn. rewrite HD, He, Hh in Hn.
  destruct (_ && _ && _) eqn:E; [|discriminate].
  destruct (Z.even (rd_e z)).
  - left. injection Hn as <-. cbn [st_h st_M st_p].
    repeat split.
    apply andb_prop in E as [_ E].
    apply orb_prop in E as [E|E]; apply Z.eqb_eq in E; lia.
  - destruct (Z.log2 _ =? rd_D z - 1).
    + right. injection Hn as <-. cbn [st_h st_M st_p]. repeat split.
    + apply hi_ret in Hn as (Hm & _). congruence.
Qed.

Lemma hi_M i : Mz i = Lz i + Kz i.
Proof. unfold Mz, Lz, Kz, st_L. lia. Qed.

Lemma hi_h n i :
  bounded n -> (i < n)%nat -> is_main i ->
  st_h (rd i) = mark_S \/ st_h (rd i) = mark_blank.
Proof.
  intros Hb Hi Hm.
  destruct (hi_next_inv _ _ (hi_next n i Hb Hi)) as (Hok & _).
  destruct (hi_ok_main _ Hok Hm) as (_ & Hh & _).
  destruct (st_h (rd i)); auto. congruence.
Qed.

Lemma hi_main0 : is_main 0.
Proof.
  destruct init_reading0 as (w & Hw & Ha & _).
  unfold is_main, rd. rewrite Hw. exact Ha.
Qed.

Lemma hi_aux_pred n i :
  bounded n -> (i <= n)%nat -> st_aux (rd i) = true ->
  exists j, i = S j /\ is_main j /\ st_h (rd j) = mark_blank.
Proof.
  intros Hb Hi Ha. destruct i as [|j].
  - pose proof hi_main0 as H0. unfold is_main in H0. congruence.
  - exists j. split; [reflexivity|].
    assert (Hn : next (rd j) = Some (rd (S j))) by (apply (hi_next n); [exact Hb | lia]).
    destruct (hi_step_aux _ _ Hn Ha) as (Hh & _).
    split; [|exact Hh].
    unfold is_main. destruct (st_aux (rd j)) eqn:E; [|reflexivity].
    destruct (hi_next_inv _ _ Hn) as (Hok & _).
    destruct (hi_ok_aux _ Hok E) as (Hne & _). congruence.
Qed.

Lemma hi_main_pred n i :
  bounded n -> (i <= n)%nat -> is_main i -> i <> O -> exists j, next_main j i.
Proof.
  intros Hb Hi Hm Hz. destruct i as [|i]; [congruence|].
  assert (Hr : reading (S i) <> None).
  { rewrite (hi_rd n (S i) Hb Hi). discriminate. }
  destruct (st_aux (rd i)) eqn:E.
  - destruct (hi_aux_pred n i Hb) as (j & -> & Hj & _); [lia | exact E |].
    exists j. repeat split; auto.
  - exists i. repeat split; auto.
Qed.

Lemma hi_prev n i j :
  bounded n -> (j <= n)%nat -> (i < j)%nat -> is_main i -> is_main j ->
  exists j0, next_main j0 j /\ (i <= j0 < j)%nat.
Proof.
  intros Hb Hj Hij Hi Hm.
  destruct (hi_main_pred n j Hb Hj Hm) as (j0 & H0); [lia|].
  exists j0. split; [exact H0|].
  destruct H0 as (_ & _ & _ & [-> | [-> Ha]]); [lia|].
  split; [|lia].
  destruct (Nat.eq_dec i (S j0)) as [->|]; [|lia].
  unfold is_main in Hi. congruence.
Qed.

Lemma hi_next_lt i j : next_main i j -> (i < j)%nat /\ (j <= S (S i))%nat.
Proof. intros (_ & _ & _ & [-> | [-> _]]); lia. Qed.

Lemma hi_snd i : is_main i -> snd (round_info i) = st_h (rd i).
Proof.
  intros H. destruct i as [|j]; cbn [round_info snd]; [reflexivity|].
  unfold is_main in H. rewrite H. reflexivity.
Qed.

Lemma hi_zc_next i i' :
  next_main i i' ->
  zc i' = match st_h (rd i) with mark_S => S (zc i) | _ => O end.
Proof.
  intros (Hm & Hm' & _ & [-> | [-> Ha]]); unfold is_main in Hm';
    unfold zc; cbn [round_info]; rewrite Hm'.
  - cbn [fst]. rewrite (hi_snd i Hm). reflexivity.
  - rewrite Ha. cbn [fst]. rewrite (hi_snd i Hm). reflexivity.
Qed.

Lemma high_S_run t z :
  S_run t z -> bounded (t + z) ->
  reading (t + z) <> None /\ is_main (t + z) /\ zc (t + z) = z.
Proof.
  intros [Ho Hk]. induction z as [|z IH]; intros Hb.
  - rewrite Nat.add_0_r. exact Ho.
  - assert (Hz : (z < S z)%nat) by lia.
    destruct (Hk z Hz) as (_ & Hm & Hh).
    assert (Hn : next (rd (t + z)) = Some (rd (S (t + z)))).
    { apply (hi_next (t + S z)); [exact Hb | lia]. }
    destruct (hi_step_nonblank _ _ Hn) as (Ha & _).
    { rewrite Hh. discriminate. }
    assert (Hr : reading (t + S z) <> None).
    { rewrite (hi_rd (t + S z) (t + S z) Hb) by lia. discriminate. }
    rewrite Nat.add_succ_r in *.
    repeat split; auto.
    destruct IH as (_ & _ & Hzc).
    { intros k Hk'. apply Hk. lia. }
    { apply (hi_bnd (S (t + z))); [exact Hb | lia]. }
    rewrite (hi_zc_next (t + z) (S (t + z))).
    + rewrite Hh, Hzc. reflexivity.
    + repeat split; auto.
Qed.

Lemma high_next_blank i i' :
  bounded i' -> next_main i i' -> st_h (rd i) = mark_blank -> origin_pt i'.
Proof.
  intros Hb H Hh. pose proof (hi_zc_next i i' H) as Hz. rewrite Hh in Hz.
  destruct H as (_ & Hm & Hr & _).
  repeat split; auto.
Qed.

Lemma high_next_S i i' :
  bounded i' -> next_main i i' -> st_h (rd i) = mark_S ->
  i' = S i /\ zc i' = S (zc i).
Proof.
  intros Hb H Hh. pose proof (hi_zc_next i i' H) as Hz. rewrite Hh in Hz.
  split; [|exact Hz].
  destruct H as (_ & _ & _ & [H | [H Ha]]); [exact H|].
  assert (Hn : next (rd i) = Some (rd (S i))).
  { apply (hi_next i'); [exact Hb | lia]. }
  destruct (hi_step_nonblank _ _ Hn) as (Hm & _).
  { rewrite Hh. discriminate. }
  congruence.
Qed.

Lemma hi_run_le t z y : (y <= z)%nat -> S_run t z -> S_run t y.
Proof. intros H [Ho Hk]. split; [exact Ho|]. intros k Hk'. apply Hk. lia. Qed.

Lemma hi_run_at t z y :
  S_run t z -> (y < z)%nat -> is_main (t + y) /\ st_h (rd (t + y)) = mark_S.
Proof. intros [_ Hk] Hy. destruct (Hk y Hy) as (_ & H). exact H. Qed.

Lemma hi_run_next t y :
  S_run t (S y) -> bounded (t + S y) -> next_main (t + y) (t + S y).
Proof.
  intros HR Hb.
  destruct (high_S_run t (S y) HR Hb) as (Hr & Hm & _).
  destruct (hi_run_at t (S y) y HR) as (Hm0 & _); [lia|].
  split; [exact Hm0|]. split; [exact Hm|]. split; [exact Hr|]. left. lia.
Qed.

Lemma hi_decomp n i :
  bounded n -> (i <= n)%nat -> is_main i ->
  exists t m, i = (t + m)%nat /\ S_run t m /\ zc i = m.
Proof.
  intros Hb. induction i as [i IH] using (well_founded_induction Wf_nat.lt_wf).
  intros Hi Hm.
  assert (Hr : reading i <> None).
  { rewrite (hi_rd n i Hb Hi). discriminate. }
  assert (Horig : zc i = O ->
    exists t m, i = (t + m)%nat /\ S_run t m /\ zc i = m).
  { intros Hz. exists i, O. split; [lia|]. split; [|exact Hz].
    split; [repeat split; auto|]. intros k Hk. lia. }
  destruct (Nat.eq_dec i 0) as [E|E].
  { apply Horig. subst i. reflexivity. }
  destruct (hi_main_pred n i Hb Hi Hm E) as (j & Hj).
  destruct (hi_next_lt _ _ Hj) as (Hj1 & _).
  pose proof (hi_zc_next _ _ Hj) as Hz.
  assert (Hmj : is_main j) by apply Hj.
  destruct (hi_h n j Hb) as [Hh|Hh]; [lia | exact Hmj | |].
  - destruct (high_next_S j i) as (Hi' & _);
      [apply (hi_bnd n); assumption | exact Hj | exact Hh |].
    destruct (IH j) as (t & m & Et & HR & Hzj); [lia | lia | exact Hmj |].
    exists t, (S m). rewrite Hh in Hz. split; [lia|].
    split; [|lia].
    destruct HR as [Ho Hk]. split; [exact Ho|].
    intros k Hk'. destruct (Nat.eq_dec k m) as [->|]; [|apply Hk; lia].
    rewrite <- Et. split.
    + rewrite (hi_rd n j Hb) by lia. discriminate.
    + split; assumption.
  - rewrite Hh in Hz. apply Horig. exact Hz.
Qed.

Lemma hi_pos s i n :
  bounded n -> (i <= n)%nat -> Z.of_nat n + 2 <= s -> 2 <= s + cpos i.
Proof.
  intros Hb Hi Hs.
  destruct (coord_pos i) as (_ & H).
  { rewrite (hi_rd n i Hb Hi). discriminate. }
  lia.
Qed.

Lemma hi_r n i :
  bounded n -> (i < n)%nat ->
  rlen i * 1000000000000 <= Mz i /\ 1 <= rlen i /\
  (st_aux (rd i) = true -> 2 <= rlen i).
Proof.
  intros Hb Hi.
  destruct (Hb i Hi) as (z & r & Hz & Hr & Hl).
  assert (E : rd i = z) by (unfold rd; rewrite Hz; reflexivity).
  assert (Er : rlen i = r) by (unfold rlen; rewrite E, Hr; reflexivity).
  destruct (coord_r_pos _ _ (hi_next n i Hb Hi)) as (r' & Hr' & H1 & H2).
  rewrite E, Hr in Hr'. injection Hr' as <-.
  unfold Mz. rewrite Er, E.
  change (10 ^ 12) with 1000000000000 in Hl.
  rewrite E in H2. auto.
Qed.

Lemma hi_q n i :
  bounded n -> (i < n)%nat ->
  rd_q (rd i) = if st_aux (rd i) then rlen i else Kz i - 1 + rlen i.
Proof.
  intros Hb Hi. destruct (hi_r n i Hb Hi) as (_ & H1 & _).
  unfold rlen, st_r, st_q, rd_q, read_segs, Kz in *.
  destruct (parse (st_A (rd i))) as [[l u]|]; cbn [option_map fst] in *.
  - destruct (st_aux (rd i)); lia.
  - lia.
Qed.

Lemma hi_C n i :
  bounded n -> (i < n)%nat -> cpos (S i) = cpos i + rlen i - st_j (rd (S i)).
Proof.
  intros Hb Hi. destruct (coord_C_step i) as (_ & H).
  { rewrite (hi_rd n (S i) Hb) by lia. discriminate. }
  rewrite H. reflexivity.
Qed.

Lemma hi_size n i :
  bounded n -> (i <= n)%nat -> is_main i ->
  239 * Mz i < 1000 * Kz i /\ 1000 * Kz i < 601 * Mz i /\
  399 * Mz i < 1000 * Lz i /\ 10000000000000000000000000000000 < Mz i /\
  Mz i = Lz i + Kz i /\
  - Lz i <= cpos i * 100000000 <= Lz i.
Proof.
  intros Hb Hi Hm.
  assert (Hbi : bounded i) by (apply (hi_bnd n); assumption).
  destruct (len_K_range i Hbi Hm) as (H1 & H2 & H3).
  pose proof (len_M i Hbi) as H4.
  change (10 ^ 31) with 10000000000000000000000000000000 in H4.
  pose proof (count_C_small i Hbi) as H5.
  change (10 ^ 11) with 100000000000 in H5.
  pose proof (hi_M i) as H6.
  repeat split; try assumption; lia.
Qed.

Lemma high_Tminus s i :
  bounded (S i) -> is_main i -> st_h (rd i) = mark_S -> Z.of_nat i + 2 <= s ->
  Tminus s i = 3 * 2 ^ (s + cpos i + Lz i).
Proof.
  intros Hb Hm Hh Hs.
  assert (Hn : next (rd i) = Some (rd (S i))) by (apply (hi_next (S i)); [exact Hb | lia]).
  destruct (hi_step_nonblank _ _ Hn) as (Ha & _).
  { rewrite Hh. discriminate. }
  destruct (hi_next_inv _ _ Hn) as (Hok & _).
  destruct (hi_ok_main _ Hok Hm) as (Hp & _).
  pose proof (hi_q (S i) i Hb) as Hq. specialize (Hq (Nat.lt_succ_diag_r i)).
  unfold is_main in Hm. rewrite Hm in Hq.
  pose proof (hi_C (S i) i Hb (Nat.lt_succ_diag_r i)) as HC.
  unfold st_j in HC. rewrite Ha in HC.
  destruct (hi_r (S i) i Hb (Nat.lt_succ_diag_r i)) as (Hr1 & Hr2 & _).
  destruct (hi_size (S i) i Hb) as (S1 & S2 & S3 & S4 & S5 & S6); [lia | exact Hm |].
  destruct (coord_pos i) as (_ & HCn).
  { rewrite (hi_rd (S i) i Hb) by lia. discriminate. }
  unfold Tminus, top_minus. rewrite Hh. unfold rd_l, rd_q in *.
  assert (E : st_p (rd i) - seg_len (read_segs (rd i)) = Lz i - rlen i).
  { unfold Lz, st_L. unfold Mz, Kz in *. lia. }
  rewrite E, HC.
  replace (s + cpos i + Lz i) with (Lz i - rlen i + (s + (cpos i + rlen i - 2)) + 2) by ring.
  rewrite (Z.pow_add_r 2 (Lz i - rlen i + (s + (cpos i + rlen i - 2))) 2) by lia.
  rewrite (Z.pow_add_r 2 (Lz i - rlen i) (s + (cpos i + rlen i - 2))) by lia.
  change (2 ^ 2) with 4. ring.
Qed.

Lemma hi_shape s n i :
  bounded n -> (i <= n)%nat -> is_main i -> i <> O -> Z.of_nat n + 2 <= s ->
  exists T, s + cpos i + Lz i - 2 <= T <= s + cpos i + Lz i /\
    (prev_top s i = 2 ^ T \/
     exists j E, i = S j /\ st_aux (rd j) = true /\ prev_top s i = 2 ^ T + E /\
       - (3 * 2 ^ (s + cpos j + st_p (rd j))) <= E <= 0 /\
       (2 ^ (s + cpos j + st_p (rd j) - 1) | E) /\
       s + cpos j + st_p (rd j) + 6 <= T /\ 1 <= s + cpos j + st_p (rd j) /\
       s + cpos i + Lz i - 1 <= T).
Proof.
  intros Hb Hi Hm Hz Hs. destruct i as [|j]; [congruence|].
  assert (Hn : next (rd j) = Some (rd (S j))) by (apply (hi_next n); [exact Hb | lia]).
  pose proof (hi_pos s (S j) n Hb Hi Hs) as HCi.
  unfold is_main in Hm.
  destruct (st_aux (rd j)) eqn:Ea.
  - destruct (hi_aux_pred n j Hb) as (k & -> & Hk & Hkh); [lia | exact Ea |].
    assert (Hnk : next (rd k) = Some (rd (S k))) by (apply (hi_next n); [exact Hb | lia]).
    destruct (hi_next_inv _ _ Hn) as (Hok & _).
    destruct (hi_ok_aux _ Hok Ea) as (Hhj & Hp).
    destruct (hi_step_aux _ _ Hnk Ea) as (_ & Hcase).
    destruct (hi_step_nonblank _ _ Hn Hhj) as (_ & HD & beta & Hbeta & HL).
    change (st_L (rd (S (S k)))) with (Lz (S (S k))) in HL.
    pose proof (hi_q n (S k) Hb) as Hq. rewrite Ea in Hq.
    specialize (Hq ltac:(lia)).
    pose proof (hi_C n (S k) Hb ltac:(lia)) as HC.
    unfold st_j in HC. rewrite Hm in HC.
    destruct (hi_r n (S k) Hb ltac:(lia)) as (Hr1 & _ & Hr2). specialize (Hr2 Ea).
    pose proof (len_M (S k) (hi_bnd n (S k) Hb ltac:(lia))) as HM.
    change (10 ^ 31) with 10000000000000000000000000000000 in HM.
    pose proof (hi_pos s (S k) n Hb ltac:(lia) Hs) as HCk.
    assert (HDk : rd_D (rd (S k)) = Mz (S k) + 3 * rlen (S k) / 2 + 1).
    { unfold rd_D, read_D, Mz. unfold rd_q in Hq. rewrite Hq. reflexivity. }
    change (st_M (rd (S k))) with (Mz (S k)) in Hp, Hcase.
    set (ca := s + cpos (S k)) in *.
    set (p := st_p (rd (S k))) in *.
    set (q := rlen (S k)) in *.
    assert (Hp0 : 0 <= p) by lia.
    assert (Hq32 : 3 <= 3 * q / 2) by (Z.div_mod_to_equations; lia).
    exists (rd_D (rd (S k)) + 1 + (s + cpos (S (S k)))).
    split; [lia|]. right. exists (S k).
    assert (Hprev : prev_top s (S (S k))
      = Tplus s k - Tminus s (S k) + Tplus s (S k)).
    { unfold prev_top.
      replace (S (S k) - 1)%nat with (S k) by lia.
      replace (S (S k) - 2)%nat with k by lia.
      rewrite Ea. reflexivity. }
    assert (HT2 : Tplus s (S k) = 2 ^ (rd_D (rd (S k)) + 1 + (s + cpos (S (S k))))).
    { unfold Tplus, top_plus.
      destruct (st_h (rd (S k))) eqn:Eh; [congruence | |]; apply hi_pw; lia. }
    assert (Ecp : s + cpos (S (S k)) = ca + q - 2) by (unfold ca; lia).
    assert (Hca : 2 <= ca) by exact HCk.
    assert (Hl : 0 <= p - q) by (unfold q in *; lia).
    assert (Hmid : 4 * (2 ^ rd_l (rd (S k)) * 2 ^ (s + cpos (S (S k))))
                   = 2 * 2 ^ (ca + p - 1)).
    { unfold rd_l. rewrite <- Hq in *. fold p. rewrite Ecp.
      rewrite hi_pw by lia. rewrite <- hi_pw_S by lia.
      replace (ca + p - 1 + 1) with (p - rd_q (rd (S k)) + (ca + rd_q (rd (S k)) - 2) + 2) by (rewrite Hq; lia).
      rewrite (Z.pow_add_r 2 (p - rd_q (rd (S k)) + (ca + rd_q (rd (S k)) - 2)) 2) by lia.
      change (2 ^ 2) with 4. ring. }
    assert (HE : exists c, 1 <= c <= 6 /\
      Tplus s k - Tminus s (S k) = - (c * 2 ^ (ca + p - 1))).
    { unfold Tplus, Tminus, top_plus. rewrite Hkh, Ea. fold ca. fold p.
      destruct Hcase as [(He & Hh & HMD & Hpd) | (He & Hh & HMD & Hpd)];
        rewrite He; unfold top_minus; rewrite Hh.
      - assert (Hsub : (2 ^ (rd_D (rd k) - 1) - 2 ^ p) * 2 ^ ca
                       = 2 ^ (ca + (rd_D (rd k) - 1)) - 2 * 2 ^ (ca + p - 1)).
        { rewrite <- hi_pw_S by lia. replace (ca + p - 1 + 1) with (ca + p) by ring.
          rewrite Z.mul_sub_distr_r, !hi_pw by lia.
          f_equal; f_equal; ring. }
        rewrite Hsub.
        destruct Hpd as [Hpd|Hpd].
        + exists 4. split; [lia|].
          replace (ca + (rd_D (rd k) - 1)) with (ca + p - 1 + 2) by lia.
          rewrite (hi_pw_up (ca + p - 1) 2) by lia. change (2 ^ 2) with 4. lia.
        + exists 6. split; [lia|].
          replace (ca + (rd_D (rd k) - 1)) with (ca + p - 1 + 1) by lia.
          rewrite hi_pw_S by lia. lia.
      - exists 1. split; [lia|].
        rewrite Z.sub_0_r, hi_pw by lia.
        replace (rd_D (rd k) - 1 + ca) with (ca + p - 1) by lia.
        lia. }
    destruct HE as (c & Hc & HE).
    exists (- (c * 2 ^ (ca + p - 1))).
    split; [reflexivity|]. split; [exact Ea|].
    split; [rewrite Hprev, HT2, HE; ring|].
    split.
    { assert (H2 : 2 ^ (ca + p) = 2 * 2 ^ (ca + p - 1)).
      { rewrite <- hi_pw_S by lia. f_equal. ring. }
      fold ca p. rewrite H2.
      pose proof (hi_pw_nonneg (ca + p - 1)). nia. }
    split.
    { exists (- c). fold ca p. ring. }
    fold ca p. rewrite Ecp. unfold q in *. lia.
  - destruct (hi_step_main _ _ Hn Hm) as (d & beta & Hd & Hbeta & HL & HD).
    change (st_L (rd (S j))) with (Lz (S j)) in HL.
    exists (rd_D (rd j) + 1 + (s + cpos (S j))).
    split; [lia|]. left.
    unfold prev_top. replace (S j - 1)%nat with j by lia. rewrite Ea.
    unfold Tplus, top_plus. rewrite Hm.
    destruct (st_h (rd j)); apply hi_pw; lia.
Qed.

Lemma high_group_value s i :
  bounded i -> is_main i -> i <> O -> Z.of_nat i + 2 <= s ->
  2 ^ (s + cpos i + Lz i - 2) <= prev_top s i <= 2 ^ (s + cpos i + Lz i).
Proof.
  intros Hb Hm Hz Hs.
  destruct (hi_shape s i i Hb (Nat.le_refl i) Hm Hz Hs) as (T & HT & [HP | H]).
  - rewrite HP. split; apply hi_pw_le; lia.
  - destruct H as (j & E & Hj & Ha & HP & HE & _ & H6 & H1 & HT1).
    rewrite HP.
    set (a := s + cpos j + st_p (rd j)) in *.
    assert (H32 : 2 ^ (a + 3) = 8 * 2 ^ a).
    { rewrite hi_pw_up by lia. reflexivity. }
    assert (Hle : 2 ^ (a + 3) <= 2 ^ (T - 1)) by (apply hi_pw_le; lia).
    assert (HT2 : 2 ^ T = 2 * 2 ^ (T - 1)).
    { rewrite <- hi_pw_S by lia. f_equal. ring. }
    assert (Hlo : 2 ^ (s + cpos i + Lz i - 2) <= 2 ^ (T - 1)) by (apply hi_pw_le; lia).
    assert (Hhi : 2 ^ T <= 2 ^ (s + cpos i + Lz i)) by (apply hi_pw_le; lia).
    pose proof (hi_pw_nonneg a). lia.
Qed.

Lemma hi_zsum_S f n : zsum f (S n) = zsum f n + f n.
Proof.
  unfold zsum. rewrite seq_S, map_app, fold_right_app. cbn [map fold_right Nat.add].
  rewrite Z.add_0_r.
  generalize (f n). intros a.
  induction (map f (seq 0 n)) as [|x l IH]; cbn [fold_right]; lia.
Qed.

Definition hi_term (s : Z) (m : nat) : Z :=
  if st_aux (rd m) then 0 else grp1 s m - head_term s m.

Definition Sg (s : Z) (n : nat) : Z := zsum (hi_term s) n.

Lemma hi_Sg_S s n : Sg s (S n) = Sg s n + hi_term s n.
Proof. apply hi_zsum_S. Qed.

Lemma high_G_split s n :
  bounded n -> Z.of_nat n + 2 <= s ->
  Gv s n =
    pending s n
    + zsum (fun m => if st_aux (rd m) then 0 else grp1 s m - head_term s m) n.
Proof.
  intros Hb Hs.
  change (Gv s n = pending s n + Sg s n).
  induction n as [|n IH].
  - unfold Gv, pending, Sg, zsum. cbn [Nat.eqb seq map fold_right]. ring.
  - assert (Hbn : bounded n) by (apply (hi_bnd (S n)); [exact Hb | lia]).
    specialize (IH Hbn ltac:(lia)).
    assert (HG : Gv s (S n) = Gv s n + Gstar s n).
    { unfold Gv. rewrite hi_zsum_S. ring. }
    rewrite HG, IH, hi_Sg_S. unfold Gstar, hi_term.
    destruct (st_aux (rd n)) eqn:Ea.
    + pose proof (len_aux_main n Hb Ea) as Hm. unfold is_main in Hm.
      destruct (hi_aux_pred (S n) n Hb) as (k & -> & _); [lia | exact Ea |].
      assert (Hh : head_term s (S k) = 0) by (unfold head_term; rewrite Ea; reflexivity).
      assert (HP : pending s (S k) = Tplus s k).
      { unfold pending. cbn [Nat.eqb]. rewrite Ea.
        replace (S k - 1)%nat with k by lia. reflexivity. }
      assert (HP' : pending s (S (S k))
        = Tplus s k - Tminus s (S k) + Tplus s (S k)).
      { unfold pending, prev_top. cbn [Nat.eqb]. rewrite Hm.
        replace (S (S k) - 1)%nat with (S k) by lia.
        replace (S (S k) - 2)%nat with k by lia.
        rewrite Ea. reflexivity. }
      rewrite Hh, HP, HP'. ring.
    + assert (HP' : pending s (S n) = Tplus s n).
      { unfold pending. cbn [Nat.eqb].
        replace (S n - 1)%nat with n by lia.
        destruct (st_aux (rd (S n))); [reflexivity|].
        unfold prev_top. replace (S n - 1)%nat with n by lia. rewrite Ea. reflexivity. }
      assert (HP : grp1 s n = pending s n - Tminus s n).
      { unfold grp1, pending. rewrite Ea.
        destruct (hi_h (S n) n Hb) as [Hh|Hh]; [lia | exact Ea | |]; rewrite Hh.
        - rewrite (high_Tminus s n Hb Ea Hh) by lia. reflexivity.
        - unfold Tminus, top_minus. rewrite Hh. rewrite Z.mul_0_l. reflexivity. }
      rewrite HP, HP'. ring.
Qed.

Definition Pz (i : nat) : Z := bpos i - 1 + 3 * rd_q (rd i) / 2.
Definition Qz (i : nat) : Z := Pz i + Kz i + 2.

Lemma high_26 m :
  bounded (S m) -> is_main m ->
  let P := bpos m - 1 + 3 * rd_q (rd m) / 2 in
  let Q := P + Kz m + 2 in
  Z.abs (2 * P - 3 * Kz m) * 10 ^ 8 <= 2 * Lz m /\
  Z.abs (2 * Q - 5 * Kz m) * 10 ^ 8 <= 2 * Lz m /\
  Z.abs (cpos m) * 10 ^ 8 <= Lz m.
Proof.
  intros Hb Hm. cbv zeta.
  destruct (hi_size (S m) m Hb) as (S1 & S2 & S3 & S4 & S5 & S6); [lia | exact Hm |].
  pose proof (hi_q (S m) m Hb (Nat.lt_succ_diag_r m)) as Hq.
  unfold is_main in Hm. rewrite Hm in Hq.
  destruct (hi_r (S m) m Hb (Nat.lt_succ_diag_r m)) as (Hr1 & Hr2 & _).
  pose proof (count_C_small m (hi_bnd (S m) m Hb (Nat.le_succ_diag_r m))) as HC.
  change (10 ^ 11) with 100000000000 in HC.
  change (10 ^ 8) with 100000000.
  unfold bpos. rewrite Hq.
  repeat split; Z.div_mod_to_equations; lia.
Qed.

Lemma high_26_aux i :
  bounded (S i) -> st_aux (rd i) = true ->
  Z.abs (cpos i + st_p (rd i) - Lz (S i)) * 10 ^ 8 <= Lz (S i).
Proof.
  intros Hb Ha.
  assert (Hn : next (rd i) = Some (rd (S i))) by (apply (hi_next (S i)); [exact Hb | lia]).
  destruct (hi_next_inv _ _ Hn) as (Hok & _).
  destruct (hi_ok_aux _ Hok Ha) as (Hh & Hp).
  destruct (hi_step_nonblank _ _ Hn Hh) as (_ & HD & beta & Hbeta & HL).
  change (st_L (rd (S i))) with (Lz (S i)) in HL.
  change (st_M (rd i)) with (Mz i) in Hp.
  pose proof (hi_q (S i) i Hb (Nat.lt_succ_diag_r i)) as Hq. rewrite Ha in Hq.
  destruct (hi_r (S i) i Hb (Nat.lt_succ_diag_r i)) as (Hr1 & Hr2 & _).
  assert (HDi : rd_D (rd i) = Mz i + 3 * rlen i / 2 + 1).
  { unfold rd_D, read_D, Mz. unfold rd_q in Hq. rewrite Hq. reflexivity. }
  pose proof (count_C_small i (hi_bnd (S i) i Hb (Nat.le_succ_diag_r i))) as HC.
  change (10 ^ 11) with 100000000000 in HC.
  pose proof (len_M i (hi_bnd (S i) i Hb (Nat.le_succ_diag_r i))) as HM.
  change (10 ^ 31) with 10000000000000000000000000000000 in HM.
  change (10 ^ 8) with 100000000.
  Z.div_mod_to_equations; lia.
Qed.

Lemma hi_18 i i' :
  bounded i' -> next_main i i' ->
  - (60 * Mz i) <= (2 * Lz i' - (2 * Lz i + 5 * Kz i)) * 1000000000000 <= 60 * Mz i /\
  (st_h (rd i) = mark_S ->
     - (120 * Mz i) <= (4 * Kz i' - 6 * Lz i) * 1000000000000 <= 120 * Mz i) /\
  (st_h (rd i) <> mark_S ->
     - (120 * Mz i) <= (4 * Kz i' - 3 * (2 * Lz i + 5 * Kz i)) * 1000000000000
       <= 120 * Mz i).
Proof.
  intros Hb H. destruct (len_18 i i' Hb H) as (H1 & H2).
  change (10 ^ 12) with 1000000000000 in *.
  split; [lia|].
  split; intros Hh; destruct (st_h (rd i)); try congruence; lia.
Qed.

Lemma hi_mono n i j :
  bounded n -> (j <= n)%nat -> (i <= j)%nat -> is_main i -> is_main j ->
  Lz i <= Lz j.
Proof.
  intros Hb. induction j as [j IH] using (well_founded_induction Wf_nat.lt_wf).
  intros Hj Hij Hi Hm.
  destruct (Nat.eq_dec i j) as [->|E]; [lia|].
  destruct (hi_prev n i j Hb Hj ltac:(lia) Hi Hm) as (j0 & H0 & Hle).
  assert (Hm0 : is_main j0) by apply H0.
  assert (Hle0 : Lz i <= Lz j0) by (apply IH; [lia | lia | lia | exact Hi | exact Hm0]).
  destruct (hi_18 j0 j (hi_bnd n j Hb Hj) H0) as (H18 & _).
  destruct (hi_size n j0 Hb) as (S1 & S2 & S3 & S4 & S5 & S6); [lia | exact Hm0 |].
  lia.
Qed.

Lemma hi_main n i :
  bounded n -> (i < n)%nat -> is_main i ->
  239 * Mz i < 1000 * Kz i /\ 1000 * Kz i < 601 * Mz i /\
  399 * Mz i < 1000 * Lz i /\ 10000000000000000000000000000000 < Mz i /\
  Mz i = Lz i + Kz i /\
  - Lz i <= cpos i * 100000000 <= Lz i /\
  - (2 * Lz i) <= (2 * Pz i - 3 * Kz i) * 100000000 <= 2 * Lz i /\
  - (2 * Lz i) <= (2 * Qz i - 5 * Kz i) * 100000000 <= 2 * Lz i /\
  Qz i = Pz i + Kz i + 2.
Proof.
  intros Hb Hi Hm.
  destruct (hi_size n i Hb) as (S1 & S2 & S3 & S4 & S5 & S6); [lia | exact Hm |].
  destruct (high_26 i (hi_bnd n (S i) Hb Hi) Hm) as (H1 & H2 & _).
  change (10 ^ 8) with 100000000 in H1, H2.
  change (bpos i - 1 + 3 * rd_q (rd i) / 2) with (Pz i) in H1, H2.
  change (Pz i + Kz i + 2) with (Qz i) in H2.
  repeat split; try assumption; try lia; reflexivity.
Qed.

Lemma hi_far n i j :
  bounded n -> (j < n)%nat -> (i < j)%nat -> is_main i -> is_main j ->
  2 * Lz i <= Pz j.
Proof.
  intros Hb Hj Hij Hi Hm.
  destruct (hi_prev n i j Hb ltac:(lia) Hij Hi Hm) as (j0 & H0 & Hle).
  assert (Hm0 : is_main j0) by apply H0.
  pose proof (hi_mono n i j0 Hb ltac:(lia) ltac:(lia) Hi Hm0) as Hmono.
  destruct (hi_18 j0 j (hi_bnd n j Hb ltac:(lia)) H0) as (H18 & HS & HB).
  destruct (hi_size n j0 Hb) as (T1 & T2 & T3 & T4 & T5 & T6); [lia | exact Hm0 |].
  destruct (hi_main n j Hb Hj Hm) as (S1 & S2 & S3 & S4 & S5 & S6 & S7 & _ & _).
  destruct (hi_h n j0 Hb) as [Hh|Hh]; [lia | exact Hm0 | |].
  - specialize (HS Hh). lia.
  - assert (Hne : st_h (rd j0) <> mark_S) by (rewrite Hh; discriminate).
    specialize (HB Hne). lia.
Qed.

Lemma hi_pend_div s n i e :
  bounded n -> (i <= n)%nat -> is_main i -> i <> O -> Z.of_nat n + 2 <= s ->
  0 <= e -> (e - s) * 10000000 <= 9999999 * Lz i -> (2 ^ e | pending s i).
Proof.
  intros Hb Hi Hm Hz Hs He Hle.
  assert (Hp : pending s i = prev_top s i).
  { unfold pending. destruct (Nat.eqb_spec i 0); [congruence|].
    unfold is_main in Hm. rewrite Hm. reflexivity. }
  rewrite Hp.
  destruct (hi_size n i Hb Hi Hm) as (S1 & S2 & S3 & S4 & S5 & S6).
  destruct (hi_shape s n i Hb Hi Hm Hz Hs) as (T & HT & [HP | H]).
  - rewrite HP. apply hi_pw_div. lia.
  - destruct H as (j & E & Hj & Ha & HP & _ & HD & H6 & H1 & _).
    rewrite HP.
    pose proof (high_26_aux j) as H26.
    rewrite <- Hj in H26. specialize (H26 (hi_bnd n i Hb Hi) Ha).
    change (10 ^ 8) with 100000000 in H26.
    assert (Hle' : e <= s + cpos j + st_p (rd j) - 1)
      by (clear - Hle H26 S3 S4; lia).
    apply Z.divide_add_r.
    + apply hi_pw_div. lia.
    + apply Z.divide_trans with (2 ^ (s + cpos j + st_p (rd j) - 1)); [|exact HD].
      apply hi_pw_div. lia.
Qed.

Lemma hi_auxpend_div s n i e :
  bounded n -> (S i <= n)%nat -> st_aux (rd (S i)) = true -> Z.of_nat n + 2 <= s ->
  0 <= e -> e - s <= Lz i -> (2 ^ e | pending s (S i)).
Proof.
  intros Hb Hi Ha Hs He Hle.
  destruct (hi_aux_pred n (S i) Hb Hi Ha) as (k & Ek & Hm & Hh).
  injection Ek as <-.
  assert (Hn : next (rd i) = Some (rd (S i))) by (apply (hi_next n); [exact Hb | lia]).
  destruct (hi_step_aux _ _ Hn Ha) as (_ & Hcase).
  pose proof (hi_C n i Hb ltac:(lia)) as HC.
  unfold st_j in HC. rewrite Ha in HC.
  destruct (hi_r n i Hb ltac:(lia)) as (Hr1 & Hr2 & _).
  destruct (hi_size n i Hb) as (S1 & S2 & S3 & S4 & S5 & S6); [lia | exact Hm |].
  pose proof (hi_q n i Hb ltac:(lia)) as Hq. unfold is_main in Hm. rewrite Hm in Hq.
  assert (HDi : rd_D (rd i) = Mz i + 3 * rd_q (rd i) / 2 + 1) by reflexivity.
  assert (Hq0 : 0 <= 3 * rd_q (rd i) / 2) by (Z.div_mod_to_equations; lia).
  pose proof (hi_pos s (S i) n Hb Hi Hs) as HCs.
  assert (Hdiv : (2 ^ (e - (s + cpos (S i))) | top_plus (rd i) (rd (S i)))
                 /\ s + cpos (S i) <= e \/ e <= s + cpos (S i)).
  { destruct (Z_le_gt_dec e (s + cpos (S i))) as [|Hg]; [right; assumption|left].
    split; [|lia]. unfold top_plus. rewrite Hh, Ha.
    apply Z.divide_sub_r.
    - apply hi_pw_div. lia.
    - destruct Hcase as [(Hev & _ & _ & Hpd) | (Hev & _)]; rewrite Hev.
      + apply hi_pw_div. lia.
      + apply Z.divide_0_r. }
  unfold pending. cbn [Nat.eqb]. rewrite Ha.
  replace (S i - 1)%nat with i by lia. unfold Tplus.
  destruct Hdiv as [(Hd & Hg) | Hg].
  - replace e with (e - (s + cpos (S i)) + (s + cpos (S i))) at 1 by ring.
    rewrite <- hi_pw by lia.
    apply Z.mul_divide_mono_r. exact Hd.
  - apply Z.divide_mul_r. apply hi_pw_div. lia.
Qed.

Lemma hi_head s n i :
  bounded n -> (i < n)%nat -> is_main i -> Z.of_nat n + 2 <= s ->
  head_term s i = 2 ^ (s + Qz i) - 3 * 2 ^ (s + Pz i) /\ 0 <= s + Pz i.
Proof.
  intros Hb Hi Hm Hs.
  destruct (hi_main n i Hb Hi Hm) as (S1 & S2 & S3 & S4 & S5 & S6 & S7 & S8 & S9).
  split; [|lia].
  assert (Hr : reading (S i) <> None).
  { rewrite (hi_rd n (S i) Hb Hi). discriminate. }
  exact (coord_13 s i Hr Hm ltac:(lia)).
Qed.

Lemma hi_head_range s n i :
  bounded n -> (i < n)%nat -> is_main i -> Z.of_nat n + 2 <= s ->
  2 ^ (s + Qz i - 1) <= head_term s i <= 2 ^ (s + Qz i).
Proof.
  intros Hb Hi Hm Hs.
  destruct (hi_main n i Hb Hi Hm) as (S1 & S2 & S3 & S4 & S5 & S6 & S7 & S8 & S9).
  destruct (hi_head s n i Hb Hi Hm Hs) as (HH & HP).
  rewrite HH.
  assert (H1 : 2 ^ (s + Qz i) = 2 * 2 ^ (s + Qz i - 1)).
  { rewrite <- hi_pw_S by lia. f_equal. ring. }
  assert (H2 : 2 ^ (s + Pz i + 2) <= 2 ^ (s + Qz i - 1)) by (apply hi_pw_le; lia).
  rewrite (hi_pw_up (s + Pz i) 2) in H2 by lia. change (2 ^ 2) with 4 in H2.
  pose proof (hi_pw_nonneg (s + Pz i)). lia.
Qed.

Lemma hi_up s n b j e :
  bounded n -> Z.of_nat n + 2 <= s -> is_main b -> (b <= j)%nat ->
  (1 <= j <= n)%nat -> 0 <= e -> (e - s) * 10000000 <= 9999999 * Lz b ->
  (forall i, (j <= i < n)%nat -> is_main i -> e <= s + Pz i) ->
  (2 ^ e | Gv s n - Sg s j).
Proof.
  intros Hb Hs Hmb Hbj Hj He Hle HP.
  destruct (hi_size n b Hb) as (B1 & B2 & B3 & B4 & B5 & B6); [lia | exact Hmb |].
  assert (Hpend : forall i, (j <= i <= n)%nat -> is_main i -> (2 ^ e | pending s i)).
  { intros i Hi Hm.
    pose proof (hi_mono n b i Hb ltac:(lia) ltac:(lia) Hmb Hm) as Hmono.
    apply (hi_pend_div s n); try assumption; lia. }
  assert (Hsum : forall m, (j <= m)%nat -> (m <= n)%nat -> (2 ^ e | Sg s m - Sg s j)).
  { intros m Hm. induction Hm as [|m Hm IH]; intros Hmn.
    - rewrite Z.sub_diag. apply Z.divide_0_r.
    - rewrite hi_Sg_S.
      replace (Sg s m + hi_term s m - Sg s j) with ((Sg s m - Sg s j) + hi_term s m) by ring.
      apply Z.divide_add_r; [apply IH; lia|].
      unfold hi_term. destruct (st_aux (rd m)) eqn:Ea; [apply Z.divide_0_r|].
      pose proof (hi_mono n b m Hb ltac:(lia) ltac:(lia) Hmb Ea) as Hmono.
      destruct (hi_size n m Hb) as (S1 & S2 & S3 & S4 & S5 & S6); [lia | exact Ea |].
      apply Z.divide_sub_r.
      + assert (Hg : grp1 s m = pending s m - match st_h (rd m) with
          | mark_S => 3 * 2 ^ (s + cpos m + Lz m) | _ => 0 end).
        { unfold grp1, pending. rewrite Ea. reflexivity. }
        rewrite Hg. apply Z.divide_sub_r; [apply Hpend; [lia | exact Ea]|].
        destruct (st_h (rd m)); try apply Z.divide_0_r.
        apply Z.divide_mul_r. apply hi_pw_div. lia.
      + destruct (hi_head s n m Hb ltac:(lia) Ea Hs) as (HH & HP0).
        destruct (hi_main n m Hb ltac:(lia) Ea) as (_ & _ & _ & _ & _ & _ & _ & _ & HQ).
        pose proof (HP m ltac:(lia) Ea) as HPm.
        rewrite HH. apply Z.divide_sub_r.
        * apply hi_pw_div. lia.
        * apply Z.divide_mul_r. apply hi_pw_div. lia. }
  rewrite (high_G_split s n Hb Hs).
  change (2 ^ e | pending s n + Sg s n - Sg s j).
  replace (pending s n + Sg s n - Sg s j) with (pending s n + (Sg s n - Sg s j)) by ring.
  apply Z.divide_add_r; [|apply Hsum; lia].
  destruct (st_aux (rd n)) eqn:Ea; [|apply Hpend; [lia | exact Ea]].
  destruct (hi_aux_pred n n Hb (Nat.le_refl n) Ea) as (i & Ei & Hmi & _).
  assert (Hbi : (b <= i)%nat).
  { destruct (Nat.eq_dec b n) as [->|]; [|lia]. unfold is_main in Hmb. congruence. }
  pose proof (hi_mono n b i Hb ltac:(lia) Hbi Hmb Hmi) as Hmono.
  rewrite Ei. apply (hi_auxpend_div s n); try assumption.
  - lia.
  - rewrite <- Ei. exact Ea.
  - lia.
Qed.

Lemma hi_up_main s n j e :
  bounded n -> Z.of_nat n + 2 <= s -> is_main j -> (1 <= j <= n)%nat -> 0 <= e ->
  (e - s) * 10000000 <= 9999999 * Lz j ->
  ((j < n)%nat -> e <= s + Pz j) ->
  (2 ^ e | Gv s n - Sg s j).
Proof.
  intros Hb Hs Hm Hj He Hle HP.
  apply (hi_up s n j j); auto.
  intros i Hi Hmi.
  destruct (Nat.eq_dec i j) as [->|E]; [apply HP; lia|].
  pose proof (hi_far n j i Hb ltac:(lia) ltac:(lia) Hm Hmi) as H.
  destruct (hi_size n j Hb) as (S1 & S2 & S3 & S4 & S5 & S6); [lia | exact Hm |].
  lia.
Qed.

Lemma hi_Lz0 : 4 <= Lz 0.
Proof.
  destruct (hi_size 0 0) as (S1 & S2 & S3 & S4 & S5 & S6).
  - intros i Hi. exfalso. exact (Nat.nlt_0_r i Hi).
  - apply Nat.le_refl.
  - exact hi_main0.
  - clear S1 S2 S6. revert S3 S4 S5.
    generalize (Mz 0) (Lz 0) (Kz 0). intros. lia.
Qed.

Lemma hi_x0_pow s e x :
  0 <= s -> 4 <= e -> 2 ^ (e - 4) <= x < 2 ^ e ->
  2 ^ (s + e - 4) <= 2 ^ s * x <= 2 ^ (s + e).
Proof.
  intros Hs He (H1 & H2).
  replace (s + e - 4) with (s + (e - 4)) by ring.
  rewrite (Z.pow_add_r 2 s (e - 4)), (Z.pow_add_r 2 s e) by lia.
  pose proof (hi_pw_nonneg s).
  split; apply Z.mul_le_mono_nonneg_l; lia.
Qed.

Lemma hi_x0 s :
  Z.of_nat 0 + 2 <= s ->
  2 ^ (s + cpos 0 + Lz 0 - 4) <= Zs s 0 <= 2 ^ (s + cpos 0 + Lz 0).
Proof.
  intros Hs.
  assert (Hs0 : 0 <= s) by (clear - Hs; lia).
  destruct init_reading0 as (w & Hw & _ & _ & HL & _).
  assert (E : rd 0 = w) by (unfold rd; rewrite Hw; reflexivity).
  assert (HLz : Lz 0 = st_L w) by (unfold Lz; rewrite E; reflexivity).
  assert (HC : cpos 0 = 0) by reflexivity.
  assert (HZ : Zs s 0 = 2 ^ s * st_x w).
  { unfold Zs. rewrite E, HC, (Z.add_0_r s). reflexivity. }
  rewrite HC, (Z.add_0_r s), HZ.
  apply hi_x0_pow; [exact Hs0 | exact hi_Lz0 |].
  rewrite HLz, HL. exact (init_x0_range w Hw).
Qed.

Lemma hi_grp s n m :
  bounded n -> (m <= n)%nat -> is_main m -> Z.of_nat n + 2 <= s ->
  let E := s + cpos m + Lz m in
  4 <= E /\
  (st_h (rd m) = mark_S -> - (3 * 2 ^ E) <= grp1 s m <= - (2 * 2 ^ E)) /\
  (st_h (rd m) <> mark_S -> 2 ^ (E - 4) <= grp1 s m <= 2 ^ E).
Proof.
  intros Hb Hm Ha Hs. cbv zeta.
  destruct (hi_size n m Hb Hm Ha) as (S1 & S2 & S3 & S4 & S5 & S6).
  pose proof (hi_pos s m n Hb Hm Hs) as HC.
  assert (HE : 4 <= s + cpos m + Lz m) by lia.
  split; [exact HE|].
  assert (HP : 2 ^ (s + cpos m + Lz m - 4)
               <= (if Nat.eqb m 0 then Zs s 0 else prev_top s m)
               <= 2 ^ (s + cpos m + Lz m)).
  { destruct (Nat.eqb_spec m 0) as [Em|Hz].
    - rewrite Em. apply hi_x0. clear - Hs. lia.
    - destruct (high_group_value s m (hi_bnd n m Hb Hm) Ha Hz ltac:(lia)) as (H1 & H2).
      split; [|exact H2].
      apply Z.le_trans with (2 ^ (s + cpos m + Lz m - 2)); [apply hi_pw_le; lia | exact H1]. }
  unfold grp1. split; intros Hh.
  - rewrite Hh. pose proof (hi_pw_nonneg (s + cpos m + Lz m - 4)). lia.
  - destruct (st_h (rd m)); try congruence; rewrite Z.sub_0_r; exact HP.
Qed.

Lemma hi_grp_abs s n m :
  bounded n -> (m <= n)%nat -> is_main m -> Z.of_nat n + 2 <= s ->
  - (3 * 2 ^ (s + cpos m + Lz m)) <= grp1 s m <= 3 * 2 ^ (s + cpos m + Lz m).
Proof.
  intros Hb Hm Ha Hs.
  destruct (hi_grp s n m Hb Hm Ha Hs) as (HE & HS & HB).
  pose proof (hi_pw_nonneg (s + cpos m + Lz m)).
  pose proof (hi_pw_nonneg (s + cpos m + Lz m - 4)).
  destruct (st_h (rd m)) eqn:Eh.
  - assert (Hne : mark_blank <> mark_S) by discriminate. specialize (HB Hne). lia.
  - specialize (HS eq_refl). lia.
  - assert (Hne : mark_H <> mark_S) by discriminate. specialize (HB Hne). lia.
Qed.

Lemma hi_Sg_skip s j m : next_main j m -> Sg s m = Sg s (S j).
Proof.
  intros (_ & _ & _ & [-> | [-> Ha]]); [reflexivity|].
  rewrite (hi_Sg_S s (S j)). unfold hi_term. rewrite Ha. ring.
Qed.

Lemma hi_Sg_main s m :
  is_main m -> Sg s (S m) = Sg s m + grp1 s m - head_term s m.
Proof.
  intros H. rewrite hi_Sg_S. unfold hi_term. unfold is_main in H. rewrite H. ring.
Qed.

Lemma hi_Sg_bound s n m :
  bounded n -> (m <= n)%nat -> is_main m -> Z.of_nat n + 2 <= s ->
  - 2 ^ (s + 4 * Lz m / 5) <= Sg s m <= 2 ^ (s + 4 * Lz m / 5).
Proof.
  intros Hb. induction m as [m IH] using (well_founded_induction Wf_nat.lt_wf).
  intros Hm Ha Hs.
  destruct (Nat.eq_dec m 0) as [E|E].
  { replace (Sg s m) with 0 by (rewrite E; reflexivity).
    pose proof (hi_pw_nonneg (s + 4 * Lz m / 5)). lia. }
  destruct (hi_main_pred n m Hb Hm Ha E) as (j & Hj).
  destruct (hi_next_lt _ _ Hj) as (Hj1 & _).
  assert (Haj : is_main j) by apply Hj.
  specialize (IH j Hj1 ltac:(lia) Haj Hs).
  rewrite (hi_Sg_skip s j m Hj), (hi_Sg_main s j Haj).
  pose proof (hi_grp_abs s n j Hb ltac:(lia) Haj Hs) as HG.
  pose proof (hi_head_range s n j Hb ltac:(lia) Haj Hs) as HH.
  destruct (hi_main n j Hb ltac:(lia) Haj) as (S1 & S2 & S3 & S4 & S5 & S6 & S7 & S8 & S9).
  destruct (hi_18 j m (hi_bnd n m Hb Hm) Hj) as (H18 & _).
  pose proof (hi_pos s j n Hb ltac:(lia) Hs) as HC.
  set (a := s + Z.max (cpos j + Lz j) (Qz j)).
  assert (H1 : 2 ^ (s + 4 * Lz j / 5) <= 2 ^ a).
  { apply hi_pw_le. unfold a. Z.div_mod_to_equations; lia. }
  assert (H2 : 2 ^ (s + cpos j + Lz j) <= 2 ^ a) by (apply hi_pw_le; unfold a; lia).
  assert (H3 : 2 ^ (s + Qz j) <= 2 ^ a) by (apply hi_pw_le; unfold a; lia).
  assert (H4 : 2 ^ (a + 3) <= 2 ^ (s + 4 * Lz m / 5)).
  { apply hi_pw_le. unfold a. Z.div_mod_to_equations; lia. }
  assert (Ha0 : 0 <= a) by (unfold a; lia).
  rewrite (hi_pw_up a 3) in H4 by lia. change (2 ^ 3) with 8 in H4.
  pose proof (hi_pw_nonneg (s + Qz j - 1)).
  pose proof (hi_pw_nonneg a).
  lia.
Qed.

Lemma hi_Sg_le s n m :
  bounded n -> (m <= n)%nat -> is_main m -> Z.of_nat n + 2 <= s ->
  - 2 ^ (s + cpos m + Lz m - 1) <= Sg s m <= 2 ^ (s + cpos m + Lz m - 1).
Proof.
  intros Hb Hm Ha Hs.
  pose proof (hi_Sg_bound s n m Hb Hm Ha Hs) as H.
  destruct (hi_size n m Hb Hm Ha) as (S1 & S2 & S3 & S4 & S5 & S6).
  assert (H1 : 2 ^ (s + 4 * Lz m / 5) <= 2 ^ (s + cpos m + Lz m - 1)).
  { apply hi_pw_le. Z.div_mod_to_equations; lia. }
  lia.
Qed.

Lemma hi_R_S s n m :
  bounded n -> (m < n)%nat -> is_main m -> Z.of_nat n + 2 <= s ->
  st_h (rd m) = mark_S ->
  let E := s + cpos m + Lz m in
  - (7 * 2 ^ (E - 1)) <= Sg s m + grp1 s m <= - (3 * 2 ^ (E - 1)).
Proof.
  intros Hb Hm Ha Hs Hh. cbv zeta.
  destruct (hi_grp s n m Hb ltac:(lia) Ha Hs) as (HE & HS & _).
  specialize (HS Hh).
  pose proof (hi_Sg_le s n m Hb ltac:(lia) Ha Hs) as HG.
  assert (H2 : 2 ^ (s + cpos m + Lz m) = 2 * 2 ^ (s + cpos m + Lz m - 1)).
  { rewrite <- hi_pw_S by lia. f_equal. ring. }
  lia.
Qed.

Lemma hi_R_next s n m v :
  bounded n -> (m < n)%nat -> is_main m -> Z.of_nat n + 2 <= s ->
  st_h (rd m) = mark_S \/ cpos m + Lz m + 4 <= Qz m ->
  cpos m + Lz m + 3 <= v -> Qz m + 1 <= v ->
  - 2 ^ (s + v) < Sg s (S m) < 0.
Proof.
  intros Hb Hm Ha Hs Hcase Hv1 Hv2.
  rewrite (hi_Sg_main s m Ha).
  destruct (hi_grp s n m Hb ltac:(lia) Ha Hs) as (HE & _ & _).
  pose proof (hi_grp_abs s n m Hb ltac:(lia) Ha Hs) as HG.
  pose proof (hi_Sg_le s n m Hb ltac:(lia) Ha Hs) as HL.
  pose proof (hi_head_range s n m Hb Hm Ha Hs) as HH.
  destruct (hi_main n m Hb Hm Ha) as (S1 & S2 & S3 & S4 & S5 & S6 & S7 & S8 & S9).
  set (E := s + cpos m + Lz m) in *.
  assert (H2 : 2 ^ E = 2 * 2 ^ (E - 1)).
  { rewrite <- hi_pw_S by lia. f_equal. ring. }
  assert (HQ0 : 0 <= s + Qz m - 1) by lia.
  pose proof (hi_pw_pos (s + Qz m - 1) HQ0) as HQp.
  assert (H3 : 2 ^ (E + 3) <= 2 ^ (s + v)) by (apply hi_pw_le; unfold E; lia).
  rewrite (hi_pw_up E 3) in H3 by lia. change (2 ^ 3) with 8 in H3.
  assert (H4 : 2 ^ (s + Qz m + 1) <= 2 ^ (s + v)) by (apply hi_pw_le; lia).
  rewrite (hi_pw_S (s + Qz m)) in H4 by lia.
  assert (HEp : 0 < 2 ^ (E - 1)) by (apply hi_pw_pos; lia).
  split; [lia|].
  destruct Hcase as [Hh|HQ].
  - pose proof (hi_R_S s n m Hb Hm Ha Hs Hh) as HR. cbv zeta in HR.
    fold E in HR. lia.
  - assert (H5 : 2 ^ (E + 3) <= 2 ^ (s + Qz m - 1)) by (apply hi_pw_le; unfold E; lia).
    rewrite (hi_pw_up E 3) in H5 by lia. change (2 ^ 3) with 8 in H5. lia.
Qed.

Lemma hi_bit s n R k :
  0 <= s + k -> - 2 ^ (s + k) < R < 0 -> (2 ^ (s + k + 1) | Gv s n - R) ->
  Z.testbit (Gv s n) (s + k) = true.
Proof.
  intros Hk [H1 H2] HD.
  replace (Gv s n) with (R + (Gv s n - R)) by ring.
  apply (high_run_neg R (Gv s n - R) (s + k) (s + k + 1)); try assumption; lia.
Qed.

Lemma hi_bit_A s n i j k :
  bounded n -> next_main i j -> (j <= n)%nat -> Z.of_nat n + 2 <= s ->
  st_h (rd i) = mark_S \/ cpos i + Lz i + 4 <= Qz i ->
  cpos i + Lz i + 3 <= k -> Qz i + 1 <= k ->
  (k + 1) * 10000000 <= 9999999 * Lz j ->
  ((j < n)%nat -> k + 1 <= Pz j) ->
  Z.testbit (Gv s n) (s + k) = true.
Proof.
  intros Hb Hn Hj Hs Hcase H1 H2 H3 H4.
  destruct (hi_next_lt _ _ Hn) as (Hij & _).
  assert (Hai : is_main i) by apply Hn.
  assert (Haj : is_main j) by apply Hn.
  destruct (hi_main n i Hb ltac:(lia) Hai) as (S1 & S2 & S3 & S4 & S5 & S6 & S7 & S8 & S9).
  pose proof (hi_pos s i n Hb ltac:(lia) Hs) as HC.
  apply (hi_bit s n (Sg s j)).
  - lia.
  - rewrite (hi_Sg_skip s i j Hn).
    apply (hi_R_next s n); auto; lia.
  - apply hi_up_main; auto; lia.
Qed.

Lemma hi_bit_B s n m k :
  bounded n -> (m < n)%nat -> is_main m -> Z.of_nat n + 2 <= s ->
  st_h (rd m) = mark_S ->
  cpos m + Lz m + 3 <= k -> k + 1 <= Pz m ->
  (k + 1) * 10000000 <= 9999999 * Lz (S m) ->
  ((S m < n)%nat -> k + 1 <= Pz (S m)) ->
  Z.testbit (Gv s n) (s + k) = true.
Proof.
  intros Hb Hm Ha Hs Hh H1 H2 H3 H4.
  destruct (hi_step_nonblank _ _ (hi_next n m Hb Hm)) as (Ha' & _).
  { rewrite Hh. discriminate. }
  destruct (hi_main n m Hb Hm Ha) as (S1 & S2 & S3 & S4 & S5 & S6 & S7 & S8 & S9).
  pose proof (hi_pos s m n Hb ltac:(lia) Hs) as HC.
  pose proof (hi_R_S s n m Hb Hm Ha Hs Hh) as HR. cbv zeta in HR.
  apply (hi_bit s n (Sg s m + grp1 s m)).
  - lia.
  - set (E := s + cpos m + Lz m) in *.
    assert (HE0 : 0 < 2 ^ (E - 1)) by (apply hi_pw_pos; unfold E; lia).
    assert (H8 : 2 ^ (E - 1 + 3) <= 2 ^ (s + k)) by (apply hi_pw_le; unfold E; lia).
    rewrite (hi_pw_up (E - 1) 3) in H8 by (unfold E; lia).
    change (2 ^ 3) with 8 in H8. lia.
  - assert (HG : Gv s n - (Sg s m + grp1 s m)
                 = (Gv s n - Sg s (S m)) - head_term s m).
    { rewrite (hi_Sg_main s m Ha). ring. }
    rewrite HG. apply Z.divide_sub_r.
    + apply hi_up_main; auto; lia.
    + destruct (hi_head s n m Hb Hm Ha Hs) as (HH & HP).
      rewrite HH. apply Z.divide_sub_r.
      * apply hi_pw_div. lia.
      * apply Z.divide_mul_r. apply hi_pw_div. lia.
Qed.

Lemma hi_bit_D s n m k :
  bounded n -> (m < n)%nat -> is_main m -> Z.of_nat n + 2 <= s ->
  st_h (rd m) = mark_S ->
  Pz m + 3 <= cpos m + Lz m ->
  cpos m + Lz m + 3 <= k -> k + 1 <= Qz m ->
  (k + 1) * 10000000 <= 9999999 * Lz (S m) ->
  ((S m < n)%nat -> k + 1 <= Pz (S m)) ->
  Z.testbit (Gv s n) (s + k) = true.
Proof.
  intros Hb Hm Ha Hs Hh H0 H1 H2 H3 H4.
  destruct (hi_step_nonblank _ _ (hi_next n m Hb Hm)) as (Ha' & _).
  { rewrite Hh. discriminate. }
  destruct (hi_main n m Hb Hm Ha) as (S1 & S2 & S3 & S4 & S5 & S6 & S7 & S8 & S9).
  pose proof (hi_pos s m n Hb ltac:(lia) Hs) as HC.
  pose proof (hi_R_S s n m Hb Hm Ha Hs Hh) as HR. cbv zeta in HR.
  destruct (hi_head s n m Hb Hm Ha Hs) as (HH & HP).
  apply (hi_bit s n (Sg s m + grp1 s m + 3 * 2 ^ (s + Pz m))).
  - lia.
  - set (E := s + cpos m + Lz m) in *.
    assert (HE0 : 0 < 2 ^ (E - 1)) by (apply hi_pw_pos; unfold E; lia).
    assert (H8 : 2 ^ (E - 1 + 3) <= 2 ^ (s + k)) by (apply hi_pw_le; unfold E; lia).
    rewrite (hi_pw_up (E - 1) 3) in H8 by (unfold E; lia).
    change (2 ^ 3) with 8 in H8.
    assert (H9 : 2 ^ (s + Pz m + 2) <= 2 ^ (E - 1)) by (apply hi_pw_le; unfold E; lia).
    rewrite (hi_pw_up (s + Pz m) 2) in H9 by lia. change (2 ^ 2) with 4 in H9.
    pose proof (hi_pw_nonneg (s + Pz m)). lia.
  - assert (HG : Gv s n - (Sg s m + grp1 s m + 3 * 2 ^ (s + Pz m))
                 = (Gv s n - Sg s (S m)) - 2 ^ (s + Qz m)).
    { rewrite (hi_Sg_main s m Ha), HH. ring. }
    rewrite HG. apply Z.divide_sub_r.
    + apply hi_up_main; auto; lia.
    + apply hi_pw_div. lia.
Qed.

Lemma high_origin_K t :
  bounded t -> origin_pt t ->
  Z.abs (2 * Kz t - 3 * Lz t) * 10 ^ 9 < 2 * Lz t.
Proof.
  intros Hb (Hr & Hm & Hz). change (10 ^ 9) with 1000000000.
  destruct (Nat.eq_dec t 0) as [->|E].
  - destruct init_reading0 as (w & Hw & _ & _ & HL & HK).
    assert (Er : rd 0 = w) by (unfold rd; rewrite Hw; reflexivity).
    unfold Kz, Lz. rewrite Er, HL, HK. clear. unfold L0, K0. lia.
  - destruct (hi_main_pred t t Hb (Nat.le_refl t) Hm E) as (j & Hj).
    destruct (hi_next_lt _ _ Hj) as (Hj1 & _).
    assert (Haj : is_main j) by apply Hj.
    pose proof (hi_zc_next _ _ Hj) as Hzc. rewrite Hz in Hzc.
    destruct (hi_18 j t Hb Hj) as (H18 & _ & HB).
    assert (Hne : st_h (rd j) <> mark_S).
    { intros He. rewrite He in Hzc. discriminate. }
    specialize (HB Hne).
    destruct (hi_size t j Hb) as (S1 & S2 & S3 & S4 & S5 & S6); [lia | exact Haj |].
    destruct (hi_size t t Hb (Nat.le_refl t) Hm) as (T1 & T2 & T3 & T4 & T5 & T6).
    lia.
Qed.

Definition hi_app (t y : nat) (a b : Z) : Prop :=
  - (a * 256 * Lz t)
    <= (256 * Lz (t + y) - fst (tab y) * Lz t) * 1000000000 <= a * 256 * Lz t /\
  - (b * 256 * Lz t)
    <= (256 * Kz (t + y) - snd (tab y) * Lz t) * 1000000000 <= b * 256 * Lz t.

Lemma hi_err_step X U V L K L' K' al be :
  0 < X ->
  - al <= (256 * L - U) * 1000000000 <= al ->
  - be <= (256 * K - V) * 1000000000 <= be ->
  - (60 * (L + K)) <= (2 * L' - (2 * L + 5 * K)) * 1000000000000 <= 60 * (L + K) ->
  - (120 * (L + K)) <= (4 * K' - 6 * L) * 1000000000000 <= 120 * (L + K) ->
  L + K <= 600 * X ->
  - (2 * al + 5 * be + 10240 * X)
    <= (512 * L' - (2 * U + 5 * V)) * 1000000000 <= 2 * al + 5 * be + 10240 * X /\
  - (3 * al + 10240 * X)
    <= (512 * K' - 3 * U) * 1000000000 <= 3 * al + 10240 * X.
Proof. intros. lia. Qed.

Ltac hi_tab_vals :=
  try change (tL 0) with 512 in *; try change (tL 1) with 2432 in *;
  try change (tL 2) with 4352 in *; try change (tL 3) with 13472 in *;
  try change (tL 4) with 29792 in *; try change (tL 5) with 80312 in *;
  try change (tL 6) with 192032 in *;
  try change (tA 0) with 1152 in *; try change (tA 2) with 5472 in *;
  try change (tA 3) with 9792 in *; try change (tA 4) with 30312 in *;
  try change (tA 5) with 67032 in *; try change (tA 6) with 180702 in *;
  try change (tC 0) with 1920 in *; try change (tC 2) with 9120 in *;
  try change (tC 3) with 16320 in *; try change (tC 4) with 50520 in *;
  try change (tC 5) with 111720 in *;
  try change (fst (tab 0)) with 256 in *; try change (snd (tab 0)) with 384 in *;
  try change (fst (tab 1)) with 1216 in *; try change (snd (tab 1)) with 384 in *;
  try change (fst (tab 2)) with 2176 in *; try change (snd (tab 2)) with 1824 in *;
  try change (fst (tab 3)) with 6736 in *; try change (snd (tab 3)) with 3264 in *;
  try change (fst (tab 4)) with 14896 in *; try change (snd (tab 4)) with 10104 in *;
  try change (fst (tab 5)) with 40156 in *; try change (snd (tab 5)) with 22344 in *;
  try change (fst (tab 6)) with 96016 in *; try change (snd (tab 6)) with 60234 in *.

Lemma hi_app_step t y a b a' b' l k l' k' :
  S_run t (S y) -> bounded (t + S y) -> hi_app t y a b ->
  fst (tab y) = l -> snd (tab y) = k ->
  fst (tab (S y)) = l' -> snd (tab (S y)) = k' ->
  2 * l' = 2 * l + 5 * k -> 2 * k' = 3 * l -> 0 <= l -> 0 <= k -> l + k <= 150000 ->
  0 <= a <= 100000 -> 0 <= b <= 100000 ->
  2 * a + 5 * b + 40 <= 2 * a' -> 3 * a + 40 <= 2 * b' ->
  hi_app t (S y) a' b'.
Proof.
  intros HR Hb [HL HK] El Ek El' Ek' H1 H2 Hl Hk Hlk Ha Hb' Ha' Hbb.
  unfold hi_app. rewrite El', Ek'. rewrite El in HL. rewrite Ek in HK.
  assert (Hn : next_main (t + y) (t + S y)) by (apply hi_run_next; assumption).
  destruct (hi_run_at t (S y) y HR) as (Hm & Hh); [lia|].
  destruct (hi_18 (t + y) (t + S y) Hb Hn) as (H18 & H18S & _).
  specialize (H18S Hh).
  pose proof (hi_M (t + y)) as HM.
  assert (Hmt : is_main t).
  { destruct HR as ((_ & H & _) & _). exact H. }
  destruct (hi_size (t + S y) t Hb) as (B1 & B2 & B3 & B4 & B5 & B6); [lia | exact Hmt |].
  assert (HX : 0 < Lz t) by lia.
  rewrite HM in H18, H18S.
  set (X := Lz t) in *.
  set (L := Lz (t + y)) in *. set (K := Kz (t + y)) in *.
  set (L' := Lz (t + S y)) in *. set (K' := Kz (t + S y)) in *.
  assert (HX0 : 0 <= X) by (apply Z.lt_le_incl; exact HX).
  assert (HaX : 0 <= a * X <= 100000 * X).
  { split; [apply Z.mul_nonneg_nonneg | apply Z.mul_le_mono_nonneg_r]; tauto. }
  assert (HbX : 0 <= b * X <= 100000 * X).
  { split; [apply Z.mul_nonneg_nonneg | apply Z.mul_le_mono_nonneg_r]; tauto. }
  assert (HlX : 0 <= l * X) by (apply Z.mul_nonneg_nonneg; assumption).
  assert (HkX : 0 <= k * X) by (apply Z.mul_nonneg_nonneg; assumption).
  assert (HlkX : l * X + k * X <= 150000 * X).
  { rewrite <- Z.mul_add_distr_r. apply Z.mul_le_mono_nonneg_r; assumption. }
  assert (HS : L + K <= 600 * X) by (clear - HL HK HaX HbX HlkX; lia).
  destruct (hi_err_step X (l * X) (k * X) L K L' K' (a * 256 * X) (b * 256 * X)
              HX HL HK H18 H18S HS) as (R1 & R2).
  assert (E1 : 2 * (l' * X) = 2 * (l * X) + 5 * (k * X)).
  { rewrite !Z.mul_assoc, H1. ring. }
  assert (E2 : 2 * (k' * X) = 3 * (l * X)).
  { rewrite !Z.mul_assoc, H2. reflexivity. }
  assert (E3 : (2 * a + 5 * b + 40) * X <= 2 * a' * X) by (apply Z.mul_le_mono_nonneg_r; lia).
  assert (E4 : (3 * a + 40) * X <= 2 * b' * X) by (apply Z.mul_le_mono_nonneg_r; lia).
  clear - R1 R2 E1 E2 E3 E4.
  split; lia.
Qed.

Lemma hi_app_bound t y :
  S_run t y -> (y <= 6)%nat -> bounded (t + y) -> hi_app t y 23000 16000.
Proof.
  intros HR Hy Hb.
  assert (Hmt : is_main t).
  { destruct HR as ((_ & H & _) & _). exact H. }
  assert (Hbt : bounded t) by (apply (hi_bnd (t + y)); [exact Hb | lia]).
  destruct (hi_size t t Hbt (Nat.le_refl t) Hmt) as (B1 & B2 & B3 & B4 & B5 & B6).
  assert (HX : 0 < Lz t) by lia.
  assert (H0 : hi_app t 0 0 10).
  { assert (Ho : origin_pt t) by (destruct HR; assumption).
    pose proof (high_origin_K t Hbt Ho) as HK.
    change (10 ^ 9) with 1000000000 in HK.
    unfold hi_app. rewrite Nat.add_0_r. hi_tab_vals. lia. }
  assert (Hw : forall z a c, (z = y) -> hi_app t z a c -> a <= 23000 -> c <= 16000 ->
    hi_app t y 23000 16000).
  { intros z a c <- [H1 H2] Ha Hc.
    assert (a * Lz t <= 23000 * Lz t) by (apply Z.mul_le_mono_nonneg_r; lia).
    assert (c * Lz t <= 16000 * Lz t) by (apply Z.mul_le_mono_nonneg_r; lia).
    split; lia. }
  assert (Hstep : forall z, (z <= y)%nat -> S_run t z /\ bounded (t + z)).
  { intros z Hz. split; [apply (hi_run_le t y); assumption|].
    apply (hi_bnd (t + y)); [exact Hb | lia]. }
  destruct (Nat.eq_dec y 0) as [E|N0]; [apply (Hw 0%nat 0 10); auto; lia|].
  destruct (Hstep 1%nat) as (R1 & b1); [lia|].
  assert (H1 : hi_app t 1 100 100).
  { apply (hi_app_step t 0 0 10 100 100 256 384 1216 384 R1 b1 H0); try reflexivity; lia. }
  destruct (Nat.eq_dec y 1) as [E|N1]; [apply (Hw 1%nat 100 100); auto; lia|].
  destruct (Hstep 2%nat) as (R2 & b2); [lia|].
  assert (H2 : hi_app t 2 400 200).
  { apply (hi_app_step t 1 100 100 400 200 1216 384 2176 1824 R2 b2 H1); try reflexivity; lia. }
  destruct (Nat.eq_dec y 2) as [E|N2]; [apply (Hw 2%nat 400 200); auto; lia|].
  destruct (Hstep 3%nat) as (R3 & b3); [lia|].
  assert (H3 : hi_app t 3 1000 700).
  { apply (hi_app_step t 2 400 200 1000 700 2176 1824 6736 3264 R3 b3 H2); try reflexivity; lia. }
  destruct (Nat.eq_dec y 3) as [E|N3]; [apply (Hw 3%nat 1000 700); auto; lia|].
  destruct (Hstep 4%nat) as (R4 & b4); [lia|].
  assert (H4 : hi_app t 4 3000 2000).
  { apply (hi_app_step t 3 1000 700 3000 2000 6736 3264 14896 10104 R4 b4 H3); try reflexivity; lia. }
  destruct (Nat.eq_dec y 4) as [E|N4]; [apply (Hw 4%nat 3000 2000); auto; lia|].
  destruct (Hstep 5%nat) as (R5 & b5); [lia|].
  assert (H5 : hi_app t 5 10000 5000).
  { apply (hi_app_step t 4 3000 2000 10000 5000 14896 10104 40156 22344 R5 b5 H4); try reflexivity; lia. }
  destruct (Nat.eq_dec y 5) as [E|N5]; [apply (Hw 5%nat 10000 5000); auto; lia|].
  destruct (Hstep 6%nat) as (R6 & b6); [lia|].
  assert (H6 : hi_app t 6 23000 16000).
  { apply (hi_app_step t 5 10000 5000 23000 16000 40156 22344 96016 60234 R6 b6 H5); try reflexivity; lia. }
  apply (Hw 6%nat 23000 16000); auto; lia.
Qed.

Lemma high_27 t z :
  S_run t z -> (z <= 6)%nat -> bounded (t + z) ->
  Z.abs (512 * Lz (t + z) - tL z * Lz t) * 10000 < 512 * Lz t /\
  Z.abs (768 * Kz (t + z) - tA z * Lz t) * 10000 < 512 * Lz t /\
  Z.abs (1280 * Kz (t + z) - tC z * Lz t) * 10000 < 512 * Lz t.
Proof.
  intros HR Hz Hb.
  destruct (hi_app_bound t z HR Hz Hb) as [HL HK].
  assert (Hmt : is_main t).
  { destruct HR as ((_ & H & _) & _). exact H. }
  destruct (hi_size (t + z) t Hb) as (B1 & B2 & B3 & B4 & B5 & B6); [lia | exact Hmt |].
  assert (E1 : tL z * Lz t = 2 * (fst (tab z) * Lz t)) by (unfold tL; ring).
  assert (E2 : tA z * Lz t = 3 * (snd (tab z) * Lz t)) by (unfold tA; ring).
  assert (E3 : tC z * Lz t = 5 * (snd (tab z) * Lz t)) by (unfold tC; ring).
  rewrite E1, E2, E3.
  set (U := fst (tab z) * Lz t) in *. set (V := snd (tab z) * Lz t) in *.
  repeat split; lia.
Qed.

Lemma high_27_next t z i' :
  S_run t z -> (z <= 5)%nat -> next_main (t + z) i' -> bounded i' ->
  Z.abs (512 * Lz i' - tL (S z) * Lz t) * 10000 < 512 * Lz t.
Proof.
  intros HR Hz Hn Hb.
  destruct (hi_next_lt _ _ Hn) as (Hlt & _).
  assert (Hbz : bounded (t + z)) by (apply (hi_bnd i'); [exact Hb | lia]).
  destruct (hi_app_bound t z HR ltac:(lia) Hbz) as [HL HK].
  assert (Hmt : is_main t).
  { destruct HR as ((_ & H & _) & _). exact H. }
  destruct (hi_size i' t Hb) as (B1 & B2 & B3 & B4 & B5 & B6); [lia | exact Hmt |].
  destruct (hi_18 _ _ Hb Hn) as (H18 & _).
  pose proof (hi_M (t + z)) as HM.
  assert (E : (z = 0 \/ z = 1 \/ z = 2 \/ z = 3 \/ z = 4 \/ z = 5)%nat) by lia.
  destruct E as [E|[E|[E|[E|[E|E]]]]]; rewrite E in *; hi_tab_vals; lia.
Qed.

Lemma hi_lam z :
  (5 <= z)%nat -> 357 * lam_den z <= 1000 * lam_num z <= 390 * lam_den z.
Proof.
  induction 1 as [|z Hz IH].
  - vm_compute. split; intros H; discriminate H.
  - assert (Ed : lam_den (S z) = 5 * lam_den z).
    { unfold lam_den. rewrite Nat2Z.inj_succ.
      replace (Z.succ (Z.of_nat z) + 1) with (Z.succ (Z.of_nat z + 1)) by lia.
      rewrite Z.pow_succ_r by lia. reflexivity. }
    assert (En : lam_num (S z) = 3 * (lam_den z - lam_num z)) by reflexivity.
    rewrite Ed, En. lia.
Qed.

Lemma hi_lam_all z :
  240 * lam_den z <= 1000 * lam_num z <= 600 * lam_den z.
Proof.
  destruct z as [|[|z]].
  - vm_compute. split; intros H; discriminate H.
  - vm_compute. split; intros H; discriminate H.
  - destruct (len_16 (S (S z))) as (H1 & H2); [lia|].
    assert (0 < lam_den (S (S z))) by (unfold lam_den; apply Z.pow_pos_nonneg; lia).
    lia.
Qed.

Lemma hi_ratio n i a c :
  bounded n -> (i <= n)%nat -> is_main i ->
  a * lam_den (zc i) <= 1000 * lam_num (zc i) <= c * lam_den (zc i) ->
  (a * 1000000 - 1) * Mz i <= Kz i * 1000000000 <= (c * 1000000 + 1) * Mz i.
Proof.
  intros Hb Hi Hm (H1 & H2).
  assert (Hbi : bounded i) by (apply (hi_bnd n); assumption).
  pose proof (len_17_ratio i Hbi Hm) as H.
  change (10 ^ 9) with 1000000000 in H.
  destruct (hi_size n i Hb Hi Hm) as (S1 & S2 & S3 & S4 & S5 & S6).
  assert (Hd : 0 < lam_den (zc i)) by (unfold lam_den; apply Z.pow_pos_nonneg; lia).
  set (d := lam_den (zc i)) in *. set (nu := lam_num (zc i)) in *.
  set (K := Kz i) in *. set (M := Mz i) in *.
  assert (HM : 0 <= M) by lia.
  assert (A1 : a * d * M <= 1000 * nu * M) by (apply Z.mul_le_mono_nonneg_r; lia).
  assert (A2 : 1000 * nu * M <= c * d * M) by (apply Z.mul_le_mono_nonneg_r; lia).
  assert (A3 : - (M * d) <= (K * d - nu * M) * 1000000000 <= M * d) by lia.
  split; apply (Z.mul_le_mono_pos_r _ _ d Hd); nia.
Qed.

Lemma high_28 t z :
  S_run t z -> (6 <= z)%nat -> bounded (t + z) ->
  55 * Lz (t + z) < 100 * Kz (t + z) /\
  100 * Kz (t + z) < 65 * Lz (t + z) /\
  250 * Kz (t + z - 1) < 63 * Lz (t + z).
Proof.
  intros HR Hz Hb.
  destruct z as [|y]; [lia|].
  destruct (high_S_run t (S y) HR Hb) as (_ & Hm & Hzc).
  assert (HRy : S_run t y) by (apply (hi_run_le t (S y)); [lia | exact HR]).
  assert (Hby : bounded (t + y)) by (apply (hi_bnd (t + S y)); [exact Hb | lia]).
  destruct (high_S_run t y HRy Hby) as (_ & Hmy & Hzy).
  pose proof (hi_ratio (t + S y) (t + S y) 357 390 Hb (Nat.le_refl _) Hm) as Q1.
  rewrite Hzc in Q1. specialize (Q1 (hi_lam (S y) ltac:(lia))).
  pose proof (hi_ratio (t + S y) (t + y) 357 390 Hb ltac:(lia) Hmy) as Q2.
  rewrite Hzy in Q2. specialize (Q2 (hi_lam y ltac:(lia))).
  destruct (hi_size (t + S y) (t + S y) Hb (Nat.le_refl _) Hm)
    as (S1 & S2 & S3 & S4 & S5 & S6).
  destruct (hi_size (t + S y) (t + y) Hb ltac:(lia) Hmy)
    as (T1 & T2 & T3 & T4 & T5 & T6).
  destruct (hi_18 _ _ Hb (hi_run_next t y HR Hb)) as (H18 & _).
  replace (t + S y - 1)%nat with (t + y)%nat by lia.
  repeat split; lia.
Qed.

Lemma high_28_next t z i' :
  S_run t z -> (6 <= z)%nat -> next_main (t + z) i' -> bounded i' ->
  2374 * Lz (t + z) < 1000 * Lz i' /\ 1000 * Lz i' < 2626 * Lz (t + z).
Proof.
  intros HR Hz Hn Hb.
  destruct (hi_next_lt _ _ Hn) as (Hlt & _).
  assert (Hbz : bounded (t + z)) by (apply (hi_bnd i'); [exact Hb | lia]).
  destruct (high_28 t z HR Hz Hbz) as (H1 & H2 & _).
  assert (Hm : is_main (t + z)) by apply Hn.
  destruct (hi_size i' (t + z) Hb ltac:(lia) Hm) as (S1 & S2 & S3 & S4 & S5 & S6).
  destruct (hi_18 _ _ Hb Hn) as (H18 & _).
  split; lia.
Qed.

Lemma hi_Bn t n e M0 :
  10000000000000000000000000000000 < M0 ->
  2 ^ Z.of_nat t * M0 <= 10 * e ->
  (n <= t + 106)%nat ->
  0 <= e ->
  forall L, 399 * e < 1000 * L -> Bn n * 10 ^ 16 < L.
Proof.
  intros HM H Hn He L HL.
  unfold Bn. change (10 ^ 16) with 10000000000000000. change (10 ^ 8) with 100000000.
  assert (H2 : 2 ^ Z.max 0 (Z.of_nat n - 100) <= 2 ^ (Z.of_nat t + 6)).
  { apply hi_pw_le. lia. }
  rewrite (hi_pw_up (Z.of_nat t) 6) in H2 by lia. change (2 ^ 6) with 64 in H2.
  assert (Hp : 0 < 2 ^ Z.of_nat t) by (apply hi_pw_pos; lia).
  set (p := 2 ^ Z.of_nat t) in *.
  assert (H3 : p * 10000000000000000000000000000000 <= p * M0).
  { apply Z.mul_le_mono_nonneg_l; lia. }
  lia.
Qed.

Lemma high_29 t n :
  origin_pt t -> (t <= n)%nat -> (n <= t + 106)%nat -> bounded n ->
  Bn n * 10 ^ 16 < Lz t.
Proof.
  intros (_ & Hm & _) Htn Hn Hb.
  assert (Hbt : bounded t) by (apply (hi_bnd n); assumption).
  pose proof (len_21 0 t Hbt) as H21. cbn [Nat.add] in H21.
  assert (H00 : bounded 0) by (intros i Hi; lia).
  pose proof (len_M 0 H00) as HM0.
  change (10 ^ 31) with 10000000000000000000000000000000 in HM0.
  revert H21 HM0. generalize (Mz 0). intros m0 H21 HM0.
  destruct (hi_size t t Hbt (Nat.le_refl t) Hm) as (S1 & S2 & S3 & S4 & S5 & S6).
  apply (hi_Bn t n (Mz t) m0); try assumption; lia.
Qed.

Lemma high_29_long t z n :
  S_run t z -> (6 <= z)%nat -> (t + z <= n)%nat -> (n <= t + z + 101)%nat ->
  bounded n -> Bn n * 10 ^ 16 < Lz (t + z).
Proof.
  intros HR Hz Htn Hn Hb.
  assert (Hbt : bounded (t + z)) by (apply (hi_bnd n); assumption).
  destruct (high_S_run t z HR Hbt) as (_ & Hm & _).
  pose proof (len_21 0 (t + z) Hbt) as H21. cbn [Nat.add] in H21.
  assert (H00 : bounded 0) by (intros i Hi; lia).
  pose proof (len_M 0 H00) as HM0.
  change (10 ^ 31) with 10000000000000000000000000000000 in HM0.
  revert H21 HM0. generalize (Mz 0). intros m0 H21 HM0.
  destruct (hi_size (t + z) (t + z) Hbt (Nat.le_refl _) Hm) as (S1 & S2 & S3 & S4 & S5 & S6).
  apply (hi_Bn (t + z) n (Mz (t + z)) m0); try assumption; lia.
Qed.

Lemma hi_L n i :
  bounded n -> (i <= n)%nat -> is_main i -> 100000000000000000000000000000 < Lz i.
Proof.
  intros Hb Hi Hm.
  destruct (hi_size n i Hb Hi Hm) as (S1 & S2 & S3 & S4 & S5 & S6).
  clear - S3 S4. lia.
Qed.

Lemma hi_round t y n :
  S_run t y -> (y <= 6)%nat -> bounded n -> (t + y < n)%nat ->
  hi_app t y 23000 16000 /\ is_main (t + y) /\
  100000000000000000000000000000 < Lz (t + y) /\
  - Lz (t + y) <= cpos (t + y) * 100000000 <= Lz (t + y) /\
  - (2 * Lz (t + y)) <= (2 * Pz (t + y) - 3 * Kz (t + y)) * 100000000
    <= 2 * Lz (t + y) /\
  - (2 * Lz (t + y)) <= (2 * Qz (t + y) - 5 * Kz (t + y)) * 100000000
    <= 2 * Lz (t + y) /\
  Qz (t + y) = Pz (t + y) + Kz (t + y) + 2.
Proof.
  intros HR Hy Hb Hlt.
  assert (Hby : bounded (t + y)) by (apply (hi_bnd n); [exact Hb | apply Nat.lt_le_incl; exact Hlt]).
  destruct (high_S_run t y HR Hby) as (_ & Hm & _).
  split; [apply hi_app_bound; assumption|].
  split; [exact Hm|].
  split; [apply (hi_L n); [exact Hb | apply Nat.lt_le_incl; exact Hlt | exact Hm]|].
  destruct (hi_main n (t + y) Hb Hlt Hm) as (_ & _ & _ & _ & _ & H).
  exact H.
Qed.

Lemma hi_end t y n :
  S_run t y -> (y <= 6)%nat -> bounded n -> (t + y <= n)%nat ->
  hi_app t y 23000 16000 /\ 100000000000000000000000000000 < Lz (t + y).
Proof.
  intros HR Hy Hb Hle.
  assert (Hby : bounded (t + y)) by (apply (hi_bnd n); [exact Hb | exact Hle]).
  destruct (high_S_run t y HR Hby) as (_ & Hm & _).
  split; [apply hi_app_bound; assumption|].
  apply (hi_L n); assumption.
Qed.

Ltac hi_intro_round H t y n :=
  let HA := fresh "A" in let HAK := fresh "AK" in
  destruct (hi_round t y n) as (HA & H);
    [ assumption || (eapply hi_run_le; [|eassumption]; lia)
    | lia | assumption | lia
    | unfold hi_app in HA; destruct HA as (HA & HAK); hi_tab_vals ].

Ltac hi_intro_end t y n :=
  let HA := fresh "A" in let HAK := fresh "AK" in let HB := fresh "B" in
  destruct (hi_end t y n) as (HA & HB);
    [ assumption || (eapply hi_run_le; [|eassumption]; lia)
    | lia | assumption | lia
    | unfold hi_app in HA; destruct HA as (HA & HAK); hi_tab_vals ].

Ltac hi_side :=
  lazymatch goal with
  | |- S_run _ _ => assumption
  | |- bounded _ => assumption
  | |- is_main _ => assumption
  | |- st_h _ = _ => assumption
  | |- next_main _ _ => assumption
  | |- st_h _ = _ \/ _ => first [assumption | left; assumption | right; lia]
  | |- _ -> _ => idtac
  | |- context [Lz (S _)] => idtac
  | _ => try lia
  end.

Lemma hi_run1 s n t :
  S_run t 1 -> (t + 1 <= n)%nat -> bounded n -> Z.of_nat n + 2 <= s ->
  ones_between s n (Lz t) (tL 0) (tA 0).
Proof.
  intros HR Hn Hb Hs k K1 K2. hi_tab_vals.
  assert (HR0 : S_run t 0) by (apply (hi_run_le t 1); [lia | exact HR]).
  destruct (hi_run_at t 1 0 HR) as (Hm & Hh); [lia|].
  rewrite Nat.add_0_r in Hm, Hh.
  hi_intro_round F0 t 0%nat n. rewrite Nat.add_0_r in *.
  hi_intro_end t 1%nat n.
  apply (hi_bit_B s n t); hi_side.
  - replace (S t) with (t + 1)%nat by lia. lia.
  - intros H. replace (S t) with (t + 1)%nat in * by lia.
    hi_intro_round F1 t 1%nat n. lia.
Qed.

Lemma hi_run_A s n t y k :
  S_run t (S y) -> (y <= 5)%nat -> (t + S y <= n)%nat -> bounded n ->
  Z.of_nat n + 2 <= s ->
  cpos (t + y) + Lz (t + y) + 3 <= k -> Qz (t + y) + 1 <= k ->
  (k + 1) * 10000000 <= 9999999 * Lz (t + S y) ->
  ((t + S y < n)%nat -> k + 1 <= Pz (t + S y)) ->
  Z.testbit (Gv s n) (s + k) = true.
Proof.
  intros HR Hy Hn Hb Hs H1 H2 H3 H4.
  assert (Hby : bounded (t + S y)) by (apply (hi_bnd n); [exact Hb | lia]).
  destruct (hi_run_at t (S y) y HR) as (_ & Hh); [lia|].
  apply (hi_bit_A s n (t + y) (t + S y)); auto.
  apply hi_run_next; assumption.
Qed.

Lemma hi_run3 s n t :
  S_run t 2 -> (t + 2 <= n)%nat -> bounded n -> Z.of_nat n + 2 <= s ->
  ones_between s n (Lz t) (tL 1) (tL 2).
Proof.
  intros HR Hn Hb Hs k K1 K2. hi_tab_vals.
  hi_intro_round F1 t 1%nat n.
  hi_intro_end t 2%nat n.
  apply (hi_run_A s n t 1); hi_side.
  intros H. hi_intro_round F2 t 2%nat n. lia.
Qed.

Lemma hi_run4 s n t :
  S_run t 3 -> (t + 3 <= n)%nat -> bounded n -> Z.of_nat n + 2 <= s ->
  ones_between s n (Lz t) (tL 2) (tA 2).
Proof.
  intros HR Hn Hb Hs k K1 K2. hi_tab_vals.
  destruct (hi_run_at t 3 2 HR) as (Hm & Hh); [lia|].
  hi_intro_round F2 t 2%nat n.
  hi_intro_end t 3%nat n.
  apply (hi_bit_B s n (t + 2)); hi_side.
  - replace (S (t + 2)) with (t + 3)%nat by lia. lia.
  - intros H. replace (S (t + 2)) with (t + 3)%nat in * by lia.
    hi_intro_round F3 t 3%nat n. lia.
Qed.

Lemma hi_run5 s n t :
  S_run t 3 -> (t + 3 <= n)%nat -> bounded n -> Z.of_nat n + 2 <= s ->
  ones_between s n (Lz t) (tC 2) (tA 3).
Proof.
  intros HR Hn Hb Hs k K1 K2. hi_tab_vals.
  hi_intro_round F2 t 2%nat n.
  hi_intro_end t 3%nat n.
  apply (hi_run_A s n t 2); hi_side.
  intros H. hi_intro_round F3 t 3%nat n. lia.
Qed.

Lemma hi_run6 s n t :
  S_run t 4 -> (t + 4 <= n)%nat -> bounded n -> Z.of_nat n + 2 <= s ->
  ones_between s n (Lz t) (tL 3) (tC 3).
Proof.
  intros HR Hn Hb Hs k K1 K2. hi_tab_vals.
  destruct (hi_run_at t 4 3 HR) as (Hm & Hh); [lia|].
  hi_intro_round F3 t 3%nat n.
  hi_intro_end t 4%nat n.
  apply (hi_bit_D s n (t + 3)); hi_side.
  - replace (S (t + 3)) with (t + 4)%nat by lia. lia.
  - intros H. replace (S (t + 3)) with (t + 4)%nat in * by lia.
    hi_intro_round F4 t 4%nat n. lia.
Qed.

Lemma hi_run7 s n t :
  S_run t 4 -> (t + 4 <= n)%nat -> bounded n -> Z.of_nat n + 2 <= s ->
  ones_between s n (Lz t) (tC 3) (tL 4).
Proof.
  intros HR Hn Hb Hs k K1 K2. hi_tab_vals.
  hi_intro_round F3 t 3%nat n.
  hi_intro_end t 4%nat n.
  apply (hi_run_A s n t 3); hi_side.
  intros H. hi_intro_round F4 t 4%nat n. lia.
Qed.

Lemma hi_run8 s n t :
  S_run t 5 -> (t + 5 <= n)%nat -> bounded n -> Z.of_nat n + 2 <= s ->
  ones_between s n (Lz t) (tL 4) (tA 4).
Proof.
  intros HR Hn Hb Hs k K1 K2. hi_tab_vals.
  destruct (hi_run_at t 5 4 HR) as (Hm & Hh); [lia|].
  hi_intro_round F4 t 4%nat n.
  hi_intro_end t 5%nat n.
  apply (hi_bit_B s n (t + 4)); hi_side.
  - replace (S (t + 4)) with (t + 5)%nat by lia. lia.
  - intros H. replace (S (t + 4)) with (t + 5)%nat in * by lia.
    hi_intro_round F5 t 5%nat n. lia.
Qed.

Lemma hi_run9 s n t :
  S_run t 5 -> (t + 5 <= n)%nat -> bounded n -> Z.of_nat n + 2 <= s ->
  ones_between s n (Lz t) (tC 4) (tA 5).
Proof.
  intros HR Hn Hb Hs k K1 K2. hi_tab_vals.
  hi_intro_round F4 t 4%nat n.
  hi_intro_end t 5%nat n.
  apply (hi_run_A s n t 4); hi_side.
  intros H. hi_intro_round F5 t 5%nat n. lia.
Qed.

Lemma hi_run10 s n t :
  S_run t 6 -> (t + 6 <= n)%nat -> bounded n -> Z.of_nat n + 2 <= s ->
  ones_between s n (Lz t) (tL 5) (tC 5).
Proof.
  intros HR Hn Hb Hs k K1 K2. hi_tab_vals.
  destruct (hi_run_at t 6 5 HR) as (Hm & Hh); [lia|].
  hi_intro_round F5 t 5%nat n.
  hi_intro_end t 6%nat n.
  apply (hi_bit_D s n (t + 5)); hi_side.
  - replace (S (t + 5)) with (t + 6)%nat by lia. lia.
  - intros H. replace (S (t + 5)) with (t + 6)%nat in * by lia.
    hi_intro_round F6 t 6%nat n. lia.
Qed.

Lemma hi_run11 s n t :
  S_run t 6 -> (t + 6 <= n)%nat -> bounded n -> Z.of_nat n + 2 <= s ->
  ones_between s n (Lz t) (tC 5) (tA 6).
Proof.
  intros HR Hn Hb Hs k K1 K2. hi_tab_vals.
  hi_intro_round F5 t 5%nat n.
  hi_intro_end t 6%nat n.
  apply (hi_run_A s n t 5); hi_side.
  intros H. hi_intro_round F6 t 6%nat n. lia.
Qed.

Lemma hi_run_blank s n t m j :
  S_run t m -> (m <= 5)%nat -> m <> 1%nat -> st_h (rd (t + m)) = mark_blank ->
  next_main (t + m) j -> (j <= n)%nat -> bounded n -> Z.of_nat n + 2 <= s ->
  ones_between s n (Lz t) (tC m) (tL (S m)).
Proof.
  intros HR Hm Hm1 Hh Hnx Hj Hb Hs k K1 K2.
  destruct (hi_next_lt _ _ Hnx) as (Hlt & _).
  assert (Hbj : bounded j) by (apply (hi_bnd n); assumption).
  pose proof (high_27_next t m j HR Hm Hnx Hbj) as Hnext.
  hi_intro_round F t m n.
  destruct F as (Hmm & F4 & F6 & F7 & F8 & F9).
  assert (Haj : is_main j) by apply Hnx.
  pose proof (hi_L n j Hb Hj Haj) as J4.
  assert (HB : st_h (rd (t + m)) = mark_S \/ cpos (t + m) + Lz (t + m) + 4 <= Qz (t + m)).
  { right. assert (E : (m = 0 \/ m = 2 \/ m = 3 \/ m = 4 \/ m = 5)%nat) by lia.
    destruct E as [E|[E|[E|[E|E]]]]; rewrite E in *; hi_tab_vals; lia. }
  assert (HP : (j < n)%nat -> k + 1 <= Pz j).
  { intros H.
    destruct (hi_main n j Hb H Haj) as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & _ & _).
    pose proof (high_origin_K j Hbj (high_next_blank _ _ Hbj Hnx Hh)) as HK.
    change (10 ^ 9) with 1000000000 in HK.
    assert (E : (m = 0 \/ m = 2 \/ m = 3 \/ m = 4 \/ m = 5)%nat) by lia.
    destruct E as [E|[E|[E|[E|E]]]]; rewrite E in *; hi_tab_vals; lia. }
  apply (hi_bit_A s n (t + m) j);
    [exact Hb | exact Hnx | exact Hj | exact Hs | exact HB | | | | exact HP];
    (assert (E : (m = 0 \/ m = 2 \/ m = 3 \/ m = 4 \/ m = 5)%nat) by lia;
     destruct E as [E|[E|[E|[E|E]]]]; rewrite E in *; hi_tab_vals; lia).
Qed.

Lemma hi_run2 s n t :
  origin_pt t ->
  (st_h (rd t) = mark_S /\ (t + 1 <= n)%nat) \/
  (exists j, next_main t j /\ (j <= n)%nat) ->
  bounded n -> Z.of_nat n + 2 <= s ->
  ones_between s n (Lz t) (tC 0) (tL 1).
Proof.
  intros Ho Hc Hb Hs.
  assert (HR0 : S_run t 0).
  { split; [exact Ho|]. intros k Hk. lia. }
  assert (Hm : is_main t) by apply Ho.
  assert (Htn : (t < n)%nat).
  { destruct Hc as [(_ & H) | (j & H & Hj)]; [lia|].
    destruct (hi_next_lt _ _ H). lia. }
  destruct (hi_h n t Hb Htn Hm) as [Hh|Hh].
  2:{ destruct Hc as [(H & _) | (j & Hnx & Hj)]; [congruence|].
      apply (hi_run_blank s n t 0 j);
        [exact HR0 | lia | discriminate | rewrite Nat.add_0_r; exact Hh
        | rewrite Nat.add_0_r; exact Hnx | exact Hj | exact Hb | exact Hs]. }
  assert (HR : S_run t 1).
  { split; [exact Ho|]. intros k Hk. replace (t + k)%nat with t by lia.
    repeat split; auto. apply Ho. }
  intros k K1 K2. hi_tab_vals.
  hi_intro_round F0 t 0%nat n. rewrite Nat.add_0_r in *.
  hi_intro_end t 1%nat n.
  destruct (Nat.eq_dec n (t + 1)) as [E|E].
  { pose proof (hi_run_A s n t 0 k) as H. rewrite Nat.add_0_r in H.
    apply H; hi_side. intros H0. exfalso. clear - E H0. lia. }
  assert (H1n : (t + 1 < n)%nat) by lia.
  hi_intro_round F1 t 1%nat n.
  destruct F1 as (Hm1 & G4 & G6 & G7 & G8 & G9).
  destruct F0 as (_ & H4 & H6 & H7 & H8 & H9).
  assert (HSt : S t = (t + 1)%nat) by lia.
  pose proof (hi_pos s t n Hb ltac:(lia) Hs) as HC.
  pose proof (hi_pos s (t + 1) n Hb ltac:(lia) Hs) as HC1.
  assert (HR1 : - 2 ^ (s + (k - 1)) < Sg s (S t) < 0).
  { apply (hi_R_next s n); auto; lia. }
  rewrite HSt in HR1.
  pose proof (hi_head_range s n (t + 1) Hb H1n Hm1 Hs) as HH.
  apply (hi_bit s n (Sg s (t + 1) - head_term s (t + 1))).
  - lia.
  - assert (Hq : 2 ^ (s + Qz (t + 1)) <= 2 ^ (s + (k - 1))) by (apply hi_pw_le; lia).
    assert (H2k : 2 ^ (s + k) = 2 * 2 ^ (s + (k - 1))).
    { rewrite <- hi_pw_S by lia. f_equal. ring. }
    assert (Hp : 0 < 2 ^ (s + Qz (t + 1) - 1)) by (apply hi_pw_pos; lia).
    lia.
  - assert (HG : Gv s n - (Sg s (t + 1) - head_term s (t + 1))
                 = (Gv s n - Sg s (S (t + 1))) + grp1 s (t + 1)).
    { rewrite (hi_Sg_main s (t + 1) Hm1). ring. }
    rewrite HG. apply Z.divide_add_r.
    + apply (hi_up s n (t + 1)); hi_side.
      intros i Hi Hmi.
      pose proof (hi_far n (t + 1) i Hb ltac:(lia) ltac:(lia) Hm1 Hmi). lia.
    + assert (Hg : grp1 s (t + 1) = pending s (t + 1) - match st_h (rd (t + 1)) with
          | mark_S => 3 * 2 ^ (s + cpos (t + 1) + Lz (t + 1)) | _ => 0 end).
      { unfold grp1, pending. unfold is_main in Hm1. rewrite Hm1. reflexivity. }
      rewrite Hg. apply Z.divide_sub_r.
      * apply (hi_pend_div s n); hi_side.
      * destruct (st_h (rd (t + 1))); try apply Z.divide_0_r.
        apply Z.divide_mul_r. apply hi_pw_div. lia.
Qed.

Lemma hi_has_next n i :
  bounded n -> (i + 2 <= n)%nat -> is_main i ->
  exists j, next_main i j /\ (j <= n)%nat.
Proof.
  intros Hb Hi Hm.
  destruct (len_next_main i (hi_bnd n (S (S i)) Hb ltac:(lia)) Hm) as (j & Hj).
  exists j. split; [exact Hj|]. destruct (hi_next_lt _ _ Hj). lia.
Qed.

Lemma high_run_1 s n t :
  S_run t 1 -> (t + 3 <= n)%nat -> bounded n -> Z.of_nat n + 2 <= s ->
  ones_between s n (Lz t) (tL 0) (tA 0).
Proof. intros. apply hi_run1; auto; lia. Qed.

Lemma high_run_2 s n t :
  origin_pt t -> (t + 2 <= n)%nat -> bounded n -> Z.of_nat n + 2 <= s ->
  ones_between s n (Lz t) (tC 0) (tL 1).
Proof.
  intros Ho Hn Hb Hs. apply hi_run2; auto. right.
  apply hi_has_next; auto. apply Ho.
Qed.

Lemma high_run_3 s n t :
  S_run t 2 -> (t + 4 <= n)%nat -> bounded n -> Z.of_nat n + 2 <= s ->
  ones_between s n (Lz t) (tL 1) (tL 2).
Proof. intros. apply hi_run3; auto; lia. Qed.

Lemma high_run_4 s n t :
  S_run t 3 -> (t + 5 <= n)%nat -> bounded n -> Z.of_nat n + 2 <= s ->
  ones_between s n (Lz t) (tL 2) (tA 2).
Proof. intros. apply hi_run4; auto; lia. Qed.

Lemma high_run_5 s n t :
  S_run t 3 -> (t + 5 <= n)%nat -> bounded n -> Z.of_nat n + 2 <= s ->
  ones_between s n (Lz t) (tC 2) (tA 3).
Proof. intros. apply hi_run5; auto; lia. Qed.

Lemma high_run_6 s n t :
  S_run t 4 -> (t + 6 <= n)%nat -> bounded n -> Z.of_nat n + 2 <= s ->
  ones_between s n (Lz t) (tL 3) (tC 3).
Proof. intros. apply hi_run6; auto; lia. Qed.

Lemma high_run_7 s n t :
  S_run t 4 -> (t + 6 <= n)%nat -> bounded n -> Z.of_nat n + 2 <= s ->
  ones_between s n (Lz t) (tC 3) (tL 4).
Proof. intros. apply hi_run7; auto; lia. Qed.

Lemma high_run_8 s n t :
  S_run t 5 -> (t + 7 <= n)%nat -> bounded n -> Z.of_nat n + 2 <= s ->
  ones_between s n (Lz t) (tL 4) (tA 4).
Proof. intros. apply hi_run8; auto; lia. Qed.

Lemma high_run_9 s n t :
  S_run t 5 -> (t + 7 <= n)%nat -> bounded n -> Z.of_nat n + 2 <= s ->
  ones_between s n (Lz t) (tC 4) (tA 5).
Proof. intros. apply hi_run9; auto; lia. Qed.

Lemma high_run_10 s n t :
  S_run t 6 -> (t + 8 <= n)%nat -> bounded n -> Z.of_nat n + 2 <= s ->
  ones_between s n (Lz t) (tL 5) (tC 5).
Proof. intros. apply hi_run10; auto; lia. Qed.

Lemma high_run_11 s n t :
  S_run t 6 -> (t + 8 <= n)%nat -> bounded n -> Z.of_nat n + 2 <= s ->
  ones_between s n (Lz t) (tC 5) (tA 6).
Proof. intros. apply hi_run11; auto; lia. Qed.

Lemma high_run_blank s n t m :
  S_run t m -> (m <= 5)%nat -> m <> 1%nat -> st_h (rd (t + m)) = mark_blank ->
  (t + m + 2 <= n)%nat -> bounded n -> Z.of_nat n + 2 <= s ->
  ones_between s n (Lz t) (tC m) (tL (S m)).
Proof.
  intros HR Hm Hm1 Hh Hn Hb Hs.
  destruct (high_S_run t m HR (hi_bnd n (t + m) Hb ltac:(lia))) as (_ & Ha & _).
  destruct (hi_has_next n (t + m) Hb Hn Ha) as (j & Hj & Hjn).
  apply (hi_run_blank s n t m j); auto.
Qed.

Lemma hi_run_long_S s n t z k :
  S_run t z -> (6 <= z)%nat -> st_h (rd (t + z)) = mark_S ->
  (t + z + 1 <= n)%nat -> bounded n -> Z.of_nat n + 2 <= s ->
  (10002 * Lz (t + z) <= 10000 * k /\
     10000 * k < 25000 * Kz (t + z) - 2 * Lz (t + z)) \/
  (25000 * Kz (t + z) + 2 * Lz (t + z) <= 10000 * k /\
     10000 * k < 22498 * Lz (t + z)) ->
  Z.testbit (Gv s n) (s + k) = true.
Proof.
  intros HR Hz Hh Hn Hb Hs Hk.
  set (m := (t + z)%nat) in *.
  assert (Hbm : bounded m) by (apply (hi_bnd n); [exact Hb | lia]).
  destruct (high_S_run t z HR Hbm) as (_ & Hm & _). fold m in Hm.
  destruct (high_28 t z HR Hz Hbm) as (R1 & R2 & _). fold m in R1, R2.
  destruct (hi_main n m Hb ltac:(lia) Hm) as (S1 & S2 & S3 & S4 & S5 & S6 & S7 & S8 & S9).
  destruct (hi_step_nonblank _ _ (hi_next n m Hb ltac:(lia))) as (Ha' & _).
  { rewrite Hh. discriminate. }
  assert (Hnx : next_main m (S m)).
  { repeat split; auto. rewrite (hi_rd n (S m) Hb) by lia. discriminate. }
  destruct (hi_18 m (S m) (hi_bnd n (S m) Hb ltac:(lia)) Hnx) as (H18 & H18S & _).
  specialize (H18S Hh).
  assert (HP : (S m < n)%nat ->
    22498 * Lz m <= 10000 * Pz (S m)).
  { intros H.
    destruct (hi_main n (S m) Hb H Ha') as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & _ & _).
    clear - G3 G4 G5 G7 H18 H18S S3 S4 S5 R1 R2 Hh. lia. }
  assert (HL : 100000000000000000000000000000 < Lz m)
    by (apply (hi_L n); [exact Hb | lia | exact Hm]).
  clear S1 S2 S3 S4.
  destruct Hk as [(K1 & K2) | (K1 & K2)].
  - apply (hi_bit_D s n m); hi_side.
    { lia. }
    intros H. specialize (HP H). lia.
  - apply (hi_bit_A s n m (S m)); hi_side.
    { lia. }
    intros H. specialize (HP H). lia.
Qed.

Lemma high_run_long_S s n t z k :
  S_run t z -> (6 <= z)%nat -> st_h (rd (t + z)) = mark_S ->
  (t + z + 2 <= n)%nat -> bounded n -> Z.of_nat n + 2 <= s ->
  (10002 * Lz (t + z) <= 10000 * k /\
     10000 * k < 25000 * Kz (t + z) - 2 * Lz (t + z)) \/
  (25000 * Kz (t + z) + 2 * Lz (t + z) <= 10000 * k /\
     10000 * k < 22498 * Lz (t + z)) ->
  Z.testbit (Gv s n) (s + k) = true.
Proof. intros. apply (hi_run_long_S s n t z); auto; lia. Qed.

Lemma hi_run_long_blank s n t z j k :
  S_run t z -> (6 <= z)%nat -> st_h (rd (t + z)) = mark_blank ->
  next_main (t + z) j -> (j <= n)%nat -> bounded n -> Z.of_nat n + 2 <= s ->
  25000 * Kz (t + z) + 2 * Lz (t + z) <= 10000 * k ->
  10000 * k < 25000 * Kz (t + z) + 9998 * Lz (t + z) ->
  Z.testbit (Gv s n) (s + k) = true.
Proof.
  intros HR Hz Hh Hnx Hj Hb Hs K1 K2.
  destruct (hi_next_lt _ _ Hnx) as (Hlt & _).
  set (m := (t + z)%nat) in *.
  assert (Hbm : bounded m) by (apply (hi_bnd n); [exact Hb | lia]).
  destruct (high_S_run t z HR Hbm) as (_ & Hm & _). fold m in Hm.
  destruct (high_28 t z HR Hz Hbm) as (R1 & R2 & _). fold m in R1, R2.
  destruct (hi_main n m Hb ltac:(lia) Hm) as (S1 & S2 & S3 & S4 & S5 & S6 & S7 & S8 & S9).
  destruct (hi_18 m j (hi_bnd n j Hb Hj) Hnx) as (H18 & _ & H18B).
  assert (Hne : st_h (rd m) <> mark_S) by (rewrite Hh; discriminate).
  specialize (H18B Hne).
  assert (Haj : is_main j) by apply Hnx.
  assert (HL : 100000000000000000000000000000 < Lz m)
    by (apply (hi_L n); [exact Hb | lia | exact Hm]).
  clear S1 S2 S3 S4.
  apply (hi_bit_A s n m j); hi_side.
  intros H.
  destruct (hi_main n j Hb H Haj) as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & _ & _).
  lia.
Qed.

Lemma high_run_long_blank s n t z k :
  S_run t z -> (6 <= z)%nat -> st_h (rd (t + z)) = mark_blank ->
  (t + z + 2 <= n)%nat -> bounded n -> Z.of_nat n + 2 <= s ->
  25000 * Kz (t + z) + 2 * Lz (t + z) <= 10000 * k ->
  10000 * k < 25000 * Kz (t + z) + 9998 * Lz (t + z) ->
  Z.testbit (Gv s n) (s + k) = true.
Proof.
  intros HR Hz Hh Hn Hb Hs K1 K2.
  destruct (high_S_run t z HR (hi_bnd n (t + z) Hb ltac:(lia))) as (_ & Ha & _).
  destruct (hi_has_next n (t + z) Hb Hn Ha) as (j & Hj & Hjn).
  apply (hi_run_long_blank s n t z j k); auto.
Qed.

Lemma hi_ones_nonneg a : 0 <= ones a.
Proof.
  assert (H : forall p, 0 <= ones_pos p).
  { induction p; cbn [ones_pos]; lia. }
  destruct a; cbn [ones]; auto; lia.
Qed.

Lemma hi_ones_bit a b :
  0 <= a -> 0 <= b <= 1 -> ones (2 * a + b) = ones a + b.
Proof.
  intros Ha Hb. assert (E : b = 0 \/ b = 1) by lia.
  destruct a as [|p|p]; [| | lia].
  - destruct E as [-> | ->]; reflexivity.
  - destruct E as [-> | ->].
    + change (2 * Zpos p + 0) with (Zpos (xO p)). cbn [ones ones_pos]. lia.
    + change (2 * Zpos p + 1) with (Zpos (xI p)). cbn [ones ones_pos]. lia.
Qed.

Lemma hi_ones_app a x y :
  0 <= a -> 0 <= x < 2 ^ a -> 0 <= y -> ones (x + 2 ^ a * y) = ones x + ones y.
Proof.
  intros Ha. revert x y. pattern a. apply natlike_ind; [| | exact Ha].
  - intros x y Hx Hy. rewrite Z.pow_0_r in *.
    assert (x = 0) by lia. subst x. rewrite Z.mul_1_l. reflexivity.
  - intros e He IH x y Hx Hy.
    rewrite Z.pow_succ_r in * by lia.
    assert (Hm := Z.mod_pos_bound x 2 ltac:(lia)).
    assert (Hd := Z.div_mod x 2 ltac:(lia)).
    set (q := x / 2) in *. set (r := x mod 2) in *.
    assert (Hq : 0 <= q < 2 ^ e) by lia.
    assert (Hqy : 0 <= q + 2 ^ e * y).
    { pose proof (hi_pw_nonneg e). nia. }
    replace (x + 2 * 2 ^ e * y) with (2 * (q + 2 ^ e * y) + r) by lia.
    rewrite Hd at 1.
    rewrite (hi_ones_bit (q + 2 ^ e * y) r) by lia.
    rewrite (hi_ones_bit q r) by lia.
    rewrite (IH q y Hq Hy). ring.
Qed.

Lemma hi_ones_full a : 0 <= a -> ones (2 ^ a - 1) = a.
Proof.
  intros Ha. pattern a. apply natlike_ind; [reflexivity | | exact Ha].
  intros e He IH. rewrite Z.pow_succ_r by lia.
  assert (0 < 2 ^ e) by (apply hi_pw_pos; lia).
  replace (2 * 2 ^ e - 1) with (2 * (2 ^ e - 1) + 1) by ring.
  rewrite hi_ones_bit by lia. lia.
Qed.

Lemma hi_mod_split W a b :
  0 <= a <= b ->
  W mod 2 ^ b = W mod 2 ^ a + 2 ^ a * ((W / 2 ^ a) mod 2 ^ (b - a)).
Proof.
  intros H.
  assert (0 < 2 ^ a) by (apply hi_pw_pos; lia).
  assert (0 < 2 ^ (b - a)) by (apply hi_pw_pos; lia).
  rewrite <- Z.rem_mul_r by lia.
  rewrite hi_pw by lia. f_equal. f_equal. lia.
Qed.

Lemma hi_ones_split W a b :
  0 <= a <= b ->
  ones (W mod 2 ^ b)
  = ones (W mod 2 ^ a) + ones ((W / 2 ^ a) mod 2 ^ (b - a)).
Proof.
  intros H.
  assert (0 < 2 ^ a) by (apply hi_pw_pos; lia).
  assert (0 < 2 ^ (b - a)) by (apply hi_pw_pos; lia).
  rewrite (hi_mod_split W a b H).
  apply hi_ones_app; [lia | apply Z.mod_pos_bound; lia |].
  apply Z.mod_pos_bound. lia.
Qed.

Lemma hi_F_mono s n x y : x <= y -> Fc s n x <= Fc s n y.
Proof.
  intros H. unfold Fc, pi_t.
  destruct (Z.leb_spec (x + s) 0); destruct (Z.leb_spec (y + s) 0); try lia.
  - apply hi_ones_nonneg.
  - rewrite (hi_ones_split (Gv s n) (x + s) (y + s)) by lia.
    pose proof (hi_ones_nonneg ((Gv s n / 2 ^ (x + s)) mod 2 ^ (y + s - (x + s)))). lia.
Qed.

Lemma hi_F_nonneg s n x : 0 <= Fc s n x.
Proof.
  unfold Fc, pi_t. destruct (x + s <=? 0); [lia | apply hi_ones_nonneg].
Qed.

Lemma hi_F_run s n u y :
  1 <= s -> 0 <= u <= y ->
  (forall k, u <= k < y -> Z.testbit (Gv s n) (s + k) = true) ->
  Fc s n u + (y - u) <= Fc s n y.
Proof.
  intros Hs Huy Hbit. unfold Fc, pi_t.
  destruct (Z.leb_spec (u + s) 0); [lia|].
  destruct (Z.leb_spec (y + s) 0); [lia|].
  rewrite (hi_ones_split (Gv s n) (u + s) (y + s)) by lia.
  replace (y + s - (u + s)) with (y - u) by ring.
  assert (E : (Gv s n / 2 ^ (u + s)) mod 2 ^ (y - u) = 2 ^ (y - u) - 1).
  { replace (2 ^ (y - u) - 1) with (Z.ones (y - u))
      by (rewrite Z.ones_equiv; apply eq_sym, Z.sub_1_r).
    apply Z.bits_inj'. intros i Hi.
    rewrite Z.testbit_ones_nonneg by lia.
    destruct (Z.ltb_spec i (y - u)).
    - rewrite Z.mod_pow2_bits_low by lia.
      rewrite Z.div_pow2_bits by lia.
      replace (i + (u + s)) with (s + (i + u)) by ring.
      apply Hbit. lia.
    - apply Z.mod_pow2_bits_high. lia. }
  rewrite E, hi_ones_full by lia. lia.
Qed.

Lemma hi_F_bits s n x u y :
  1 <= s -> x <= u -> 0 <= u <= y ->
  (forall k, u <= k < y -> Z.testbit (Gv s n) (s + k) = true) ->
  Fc s n x + (y - u) <= Fc s n y.
Proof.
  intros Hs Hx Huy Hbit.
  pose proof (hi_F_mono s n x u Hx).
  pose proof (hi_F_run s n u y Hs Huy Hbit). lia.
Qed.

Lemma hi_F_seg s n L a b x u y :
  ones_between s n L a b -> 1 <= s -> x <= u -> 0 <= u <= y ->
  (a * 10000 + 1024) * L <= 5120000 * u ->
  5120000 * y <= (b * 10000 - 1024) * L ->
  Fc s n x + (y - u) <= Fc s n y.
Proof.
  intros H Hs Hx Huy H1 H2. apply hi_F_bits; auto.
  intros k Hk. apply H; lia.
Qed.

Definition hi_lo (L a : Z) : Z := (a * 10000 + 1024) * L / 5120000 + 1.
Definition hi_hi (L b : Z) : Z := (b * 10000 - 1024) * L / 5120000.

Lemma hi_lo_spec L a :
  (a * 10000 + 1024) * L < 5120000 * hi_lo L a
  <= (a * 10000 + 1024) * L + 5120000.
Proof. unfold hi_lo. generalize ((a * 10000 + 1024) * L). intros m. Z.div_mod_to_equations; lia. Qed.

Lemma hi_hi_spec L b :
  (b * 10000 - 1024) * L - 5120000 < 5120000 * hi_hi L b
  <= (b * 10000 - 1024) * L.
Proof. unfold hi_hi. generalize ((b * 10000 - 1024) * L). intros m. Z.div_mod_to_equations; lia. Qed.

Lemma hi_lo_nonneg L a : 0 <= L -> 0 <= a -> 0 <= hi_lo L a.
Proof.
  intros HL Ha. unfold hi_lo.
  assert (0 <= (a * 10000 + 1024) * L / 5120000).
  { apply Z.div_pos; [apply Z.mul_nonneg_nonneg|]; lia. }
  lia.
Qed.

Lemma hi_hi_lo L b a : b <= a -> 0 <= L -> hi_hi L b <= hi_lo L a.
Proof.
  intros H HL. unfold hi_hi, hi_lo.
  assert ((b * 10000 - 1024) * L <= (a * 10000 + 1024) * L)
    by (apply Z.mul_le_mono_nonneg_r; lia).
  assert ((b * 10000 - 1024) * L / 5120000 <= (a * 10000 + 1024) * L / 5120000)
    by (apply Z.div_le_mono; lia).
  lia.
Qed.

Lemma hi_F_cut s n L a b x y :
  ones_between s n L a b -> 1 <= s -> 0 <= L -> 0 <= a ->
  x <= hi_lo L a -> hi_lo L a <= y -> y <= hi_hi L b ->
  5120000 * Fc s n x + 5120000 * y - (a * 10000 + 1024) * L - 5120000
  <= 5120000 * Fc s n y.
Proof.
  intros H Hs HL Ha Hx H1 H2.
  pose proof (hi_lo_spec L a) as S1. pose proof (hi_hi_spec L b) as S2.
  pose proof (hi_lo_nonneg L a HL Ha) as H0.
  assert (F : Fc s n x + (y - hi_lo L a) <= Fc s n y).
  { apply (hi_F_seg s n L a b x (hi_lo L a) y H Hs Hx).
    - split; assumption.
    - apply Z.lt_le_incl. exact (proj1 S1).
    - apply Z.le_trans with (5120000 * hi_hi L b);
        [apply Z.mul_le_mono_nonneg_l; [discriminate | exact H2] | exact (proj2 S2)]. }
  clear - F S1. lia.
Qed.

Lemma hi_F_full s n L a b x :
  ones_between s n L a b -> 1 <= s -> 100000000000000000000000000000 < L ->
  0 <= a -> a + 4 <= b -> x <= hi_lo L a ->
  5120000 * Fc s n x + ((b - a) * 10000 - 2048) * L - 10240000
  <= 5120000 * Fc s n (hi_hi L b).
Proof.
  intros H Hs HL Ha Hab Hx.
  assert (HL0 : 0 <= L) by (clear - HL; lia).
  pose proof (hi_lo_spec L a) as S1. pose proof (hi_hi_spec L b) as S2.
  assert (H1 : hi_lo L a <= hi_hi L b).
  { assert (((a + 4) * 10000 - 1024) * L <= (b * 10000 - 1024) * L)
      by (apply Z.mul_le_mono_nonneg_r; lia).
    clear - H0 S1 S2 HL. lia. }
  pose proof (hi_F_cut s n L a b x (hi_hi L b) H Hs HL0 Ha Hx H1 (Z.le_refl _)) as F.
  clear - F S2. lia.
Qed.

Ltac hi_full Hrun s n L a b x F :=
  assert (F : 5120000 * Fc s n x + ((b - a) * 10000 - 2048) * L - 10240000
              <= 5120000 * Fc s n (hi_hi L b));
  [ apply (hi_F_full s n L a b x Hrun);
    [ lia | assumption | lia | lia
    | first [ apply hi_hi_lo; lia
            | let HS := fresh "HS" in
              pose proof (hi_lo_spec L a) as HS;
              match goal with HL : 100000000000000000000000000000 < L |- _ =>
                clear - HL HS end;
              Z.div_mod_to_equations; lia ] ]
  | ].

Ltac hi_cut_side L :=
  match goal with
  | Hx : 9999 * ?M - 10000 < 10000 * ?x <= 9999 * ?M,
    HL : 100000000000000000000000000000 < L |- _ =>
    match goal with
    | N : Z.abs (512 * M - _) * 10000 < _ |- _ =>
      unfold L in *; clear - Hx HL N
    | A : _ <= (256 * M - _) * 1000000000 <= _ |- _ =>
      unfold L in *; clear - Hx HL A
    end
  end.

Ltac hi_cut Hrun s n L a b x y F :=
  assert (F : 5120000 * Fc s n x + 5120000 * y - (a * 10000 + 1024) * L - 5120000
              <= 5120000 * Fc s n y);
  [ apply (hi_F_cut s n L a b x y Hrun);
    [ lia | lia | lia
    | first [ apply hi_hi_lo; lia
            | let HS := fresh "HS" in
              pose proof (hi_lo_spec L a) as HS;
              match goal with HL : 100000000000000000000000000000 < L |- _ =>
                clear - HL HS end;
              Z.div_mod_to_equations; lia ]
    | let HS := fresh "HS" in
      pose proof (hi_lo_spec L a) as HS; revert HS; hi_cut_side L;
      intros HS; lia
    | let HS := fresh "HS" in
      pose proof (hi_hi_spec L b) as HS; revert HS; hi_cut_side L;
      intros HS; lia ]
  | ].

Ltac hi_fin :=
  repeat match goal with x := Lz _ : Z |- _ => unfold x in *; clear x end;
  repeat match goal with
    | H : context [Mz _] |- _ => clear H
    | H : context [cpos _] |- _ => clear H
    | H : context [Kz _] |- _ => clear H
    | H : context [Pz _] |- _ => clear H
    | H : context [Qz _] |- _ => clear H
    end;
  lia.

Lemma high_stable s n i x :
  origin_pt i -> (i <= n)%nat -> bounded n -> Z.of_nat n + 2 <= s ->
  x <= 9999 * Lz i / 10000 ->
  Fc s n x = Fc s i x.
Proof.
  intros Ho Hi Hb Hs Hx. unfold Fc, pi_t.
  destruct (Z.leb_spec (x + s) 0); [reflexivity|].
  f_equal.
  assert (Hm : is_main i) by apply Ho.
  assert (Hbi : bounded i) by (apply (hi_bnd n); assumption).
  destruct (hi_size n i Hb Hi Hm) as (S1 & S2 & S3 & S4 & S5 & S6).
  assert (Hx' : x * 10000 <= 9999 * Lz i) by (Z.div_mod_to_equations; lia).
  set (e := x + s) in *.
  assert (He : 0 <= e) by lia.
  assert (Hpw : 0 < 2 ^ e) by (apply hi_pw_pos; lia).
  assert (Hdiv : (2 ^ e | Gv s n - Gv s i)).
  { destruct (Nat.eq_dec n i) as [->|Hne]; [rewrite Z.sub_diag; apply Z.divide_0_r|].
    assert (HPi : 2 * Pz i >= 4 * Lz i /\ e <= s + Pz i).
    { destruct (hi_main n i Hb ltac:(lia) Hm)
        as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & _ & _).
      pose proof (high_origin_K i Hbi Ho) as HK.
      change (10 ^ 9) with 1000000000 in HK. unfold e. lia. }
    destruct (Nat.eq_dec i 0) as [Ei|Ei].
    - assert (Hn1 : next (rd i) = Some (rd (S i)))
        by (apply (hi_next n); [exact Hb | clear - Hi Hne; lia]).
      destruct init_reading0 as (w & Hw & _ & Hwh & _).
      assert (Hh0 : st_h (rd i) = mark_S) by (unfold rd; rewrite Ei, Hw; exact Hwh).
      destruct (hi_step_nonblank _ _ Hn1) as (Ha1 & _).
      { rewrite Hh0. discriminate. }
      assert (Hnx : next_main i (S i)).
      { split; [exact Hm|]. split; [exact Ha1|]. split; [|left; reflexivity].
        rewrite (hi_rd n (S i) Hb) by (clear - Hi Hne; lia). discriminate. }
      assert (HSn : (S i <= n)%nat) by (clear - Hi Hne; lia).
      destruct (hi_18 i (S i) (hi_bnd n (S i) Hb HSn) Hnx) as (H18 & H18S & _).
      specialize (H18S Hh0).
      assert (HK0 : Z.abs (2 * Kz i - 3 * Lz i) * 1000000000 < 2 * Lz i).
      { change 1000000000 with (10 ^ 9). apply high_origin_K; assumption. }
      assert (HG0 : Gv s i = Zs s i).
      { rewrite Ei. unfold Gv, zsum. cbn [seq map fold_right]. apply Z.add_0_r. }
      assert (HS1 : Sg s (S i) = grp1 s i - head_term s i).
      { rewrite (hi_Sg_main s i Hm).
        replace (Sg s i) with 0 by (rewrite Ei; reflexivity). reflexivity. }
      assert (Hg0 : grp1 s i = Zs s i - 3 * 2 ^ (s + cpos i + Lz i)).
      { unfold grp1. rewrite Hh0.
        replace (Nat.eqb i 0) with true by (rewrite Ei; reflexivity).
        replace (Zs s 0) with (Zs s i) by (rewrite Ei; reflexivity). reflexivity. }
      replace (Gv s n - Gv s i)
        with ((Gv s n - Sg s (S i)) - 3 * 2 ^ (s + cpos i + Lz i) - head_term s i)
        by (rewrite HG0, HS1, Hg0; ring).
      assert (Hxs : e - s = x) by (unfold e; ring).
      assert (HL1 : x * 10000000 <= 9999999 * Lz (S i)).
      { clear - Hx' H18 S5 S1 S4. lia. }
      apply Z.divide_sub_r; [apply Z.divide_sub_r|].
      + apply hi_up_main;
          [exact Hb | exact Hs | exact Ha1 | clear - HSn; lia | exact He
          | rewrite Hxs; exact HL1 | intros H1n].
        destruct (hi_main n (S i) Hb H1n Ha1) as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & _ & _).
        assert (HxP : x <= Pz (S i)).
        { clear - Hx' H18 H18S S1 S2 S3 S4 S5 G7. lia. }
        unfold e. clear - HxP. lia.
      + apply Z.divide_mul_r. apply hi_pw_div. split; [exact He|].
        assert (HxC : x <= cpos i + Lz i).
        { clear - Hx' S6 S3 S4. lia. }
        unfold e. clear - HxC. lia.
      + assert (Hin : (i < n)%nat) by (clear - Hi Hne; lia).
        destruct (hi_head s n i Hb Hin Hm Hs) as (HH & HP0).
        destruct (hi_main n i Hb Hin Hm) as (_ & _ & _ & _ & _ & _ & _ & _ & HQ).
        destruct HPi as (_ & HPe).
        assert (HQe : e <= s + Qz i).
        { rewrite HQ. clear - HPe S1 S4. lia. }
        rewrite HH. apply Z.divide_sub_r.
        * apply hi_pw_div. split; [exact He | exact HQe].
        * apply Z.divide_mul_r. apply hi_pw_div. split; [exact He | exact HPe].
    - assert (HG : Gv s i = pending s i + Sg s i).
      { apply (high_G_split s i Hbi). clear - Hs Hi. lia. }
      replace (Gv s n - Gv s i) with ((Gv s n - Sg s i) - pending s i)
        by (rewrite HG; ring).
      assert (Hxs : e - s = x) by (unfold e; ring).
      assert (HL1 : x * 10000000 <= 9999999 * Lz i).
      { clear - Hx' S3 S4. lia. }
      apply Z.divide_sub_r.
      + apply hi_up_main;
          [exact Hb | exact Hs | exact Hm | clear - Hi Ei; lia | exact He
          | rewrite Hxs; exact HL1 | intros _; exact (proj2 HPi)].
      + apply (hi_pend_div s n);
          [exact Hb | exact Hi | exact Hm | exact Ei | exact Hs | exact He
          | rewrite Hxs; exact HL1]. }
  destruct Hdiv as (c & Hc).
  replace (Gv s n) with (Gv s i + c * 2 ^ e) by lia.
  apply Z.mod_add. lia.
Qed.

Lemma hi_base s n t :
  S_run t 6 -> (t + 6 <= n)%nat -> bounded n -> Z.of_nat n + 2 <= s ->
  63 * Lz (t + 6) < 100 * Fc s n (9999 * Lz (t + 6) / 10000).
Proof.
  intros HR Hn Hb Hs.
  assert (R1 : S_run t 1) by (apply (hi_run_le t 6); [lia | exact HR]).
  assert (R2 : S_run t 2) by (apply (hi_run_le t 6); [lia | exact HR]).
  assert (R3 : S_run t 3) by (apply (hi_run_le t 6); [lia | exact HR]).
  assert (R4 : S_run t 4) by (apply (hi_run_le t 6); [lia | exact HR]).
  assert (R5 : S_run t 5) by (apply (hi_run_le t 6); [lia | exact HR]).
  assert (Ho : origin_pt t) by (destruct HR; assumption).
  destruct (hi_run_at t 6 0 HR) as (Hm0 & Hh0); [lia|]. rewrite Nat.add_0_r in Hm0, Hh0.
  assert (Hc : (st_h (rd t) = mark_S /\ (t + 1 <= n)%nat) \/
               (exists j, next_main t j /\ (j <= n)%nat)).
  { left. split; [exact Hh0 | lia]. }
  pose proof (hi_L n t Hb ltac:(lia) Hm0) as HBt.
  hi_intro_end t 6%nat n.
  pose proof (hi_run1 s n t R1 ltac:(lia) Hb Hs) as U1.
  pose proof (hi_run2 s n t Ho Hc Hb Hs) as U2.
  pose proof (hi_run3 s n t R2 ltac:(lia) Hb Hs) as U3.
  pose proof (hi_run4 s n t R3 ltac:(lia) Hb Hs) as U4.
  pose proof (hi_run5 s n t R3 ltac:(lia) Hb Hs) as U5.
  pose proof (hi_run6 s n t R4 ltac:(lia) Hb Hs) as U6.
  pose proof (hi_run7 s n t R4 ltac:(lia) Hb Hs) as U7.
  pose proof (hi_run8 s n t R5 ltac:(lia) Hb Hs) as U8.
  pose proof (hi_run9 s n t R5 ltac:(lia) Hb Hs) as U9.
  pose proof (hi_run10 s n t HR ltac:(lia) Hb Hs) as U10.
  pose proof (hi_run11 s n t HR ltac:(lia) Hb Hs) as U11.
  hi_tab_vals.
  set (L := Lz t) in *.
  assert (HL : 100000000000000000000000000000 < L) by lia.
  hi_full U1 s n L 512 1152 0 G1.
  hi_full U2 s n L 1920 2432 (hi_hi L 1152) G2.
  hi_full U3 s n L 2432 4352 (hi_hi L 2432) G3.
  hi_full U4 s n L 4352 5472 (hi_hi L 4352) G4.
  hi_full U5 s n L 9120 9792 (hi_hi L 5472) G5.
  hi_full U6 s n L 13472 16320 (hi_hi L 9792) G6.
  hi_full U7 s n L 16320 29792 (hi_hi L 16320) G7.
  hi_full U8 s n L 29792 30312 (hi_hi L 29792) G8.
  hi_full U9 s n L 50520 67032 (hi_hi L 30312) G9.
  hi_full U10 s n L 80312 111720 (hi_hi L 67032) G10.
  hi_full U11 s n L 111720 180702 (hi_hi L 111720) G11.
  pose proof (hi_F_nonneg s n 0) as G0.
  assert (Hy : hi_hi L 180702 <= 9999 * Lz (t + 6) / 10000).
  { pose proof (hi_hi_spec L 180702) as HS. clear - A HL HS.
    Z.div_mod_to_equations; lia. }
  pose proof (hi_F_mono s n _ _ Hy) as Gm.
  lia.
Qed.

Lemma high_31 s n t z :
  S_run t z -> (6 <= z)%nat -> (t + z <= n)%nat -> bounded n ->
  Z.of_nat n + 2 <= s ->
  63 * Lz (t + z) < 100 * Fc s n (9999 * Lz (t + z) / 10000).
Proof.
  intros HR Hz. revert HR.
  induction Hz as [|z Hz IH]; intros HR Hn Hb Hs.
  - apply hi_base; assumption.
  - assert (HRz : S_run t z) by (apply (hi_run_le t (S z)); [lia | exact HR]).
    specialize (IH HRz ltac:(lia) Hb Hs).
    assert (Hbz : bounded (t + S z)) by (apply (hi_bnd n); assumption).
    assert (Hbm : bounded (t + z)) by (apply (hi_bnd n); [exact Hb | lia]).
    destruct (hi_run_at t (S z) z HR) as (Hm & Hh); [lia|].
    destruct (high_28 t z HRz Hz Hbm) as (R1 & R2 & _).
    destruct (high_28_next t z (t + S z) HRz Hz (hi_run_next t z HR Hbz) Hbz) as (N1 & N2).
    destruct (hi_size n (t + z) Hb ltac:(lia) Hm) as (S1 & S2 & S3 & S4 & S5 & S6).
    pose proof (hi_run_long_S s n t z) as Hrun.
    set (L := Lz (t + z)) in *. set (K := Kz (t + z)) in *.
    set (L' := Lz (t + S z)) in *.
    set (u1 := (10002 * L) / 10000 + 1).
    set (y1 := (25000 * K - 2 * L) / 10000).
    set (u2 := (25000 * K + 2 * L) / 10000 + 1).
    set (y2 := (22498 * L) / 10000).
    assert (B1 : 10002 * L < 10000 * u1 <= 10002 * L + 10000)
      by (unfold u1; Z.div_mod_to_equations; lia).
    assert (B2 : 25000 * K - 2 * L - 10000 < 10000 * y1 <= 25000 * K - 2 * L)
      by (unfold y1; Z.div_mod_to_equations; lia).
    assert (B3 : 25000 * K + 2 * L < 10000 * u2 <= 25000 * K + 2 * L + 10000)
      by (unfold u2; Z.div_mod_to_equations; lia).
    assert (B4 : 22498 * L - 10000 < 10000 * y2 <= 22498 * L)
      by (unfold y2; Z.div_mod_to_equations; lia).
    assert (HL : 100000000000000000000000000000 < L) by lia.
    assert (F1 : Fc s n (9999 * L / 10000) + (y1 - u1) <= Fc s n y1).
    { apply hi_F_bits.
      - clear - Hs. lia.
      - clear - B1 HL. Z.div_mod_to_equations; lia.
      - clear - B1 B2 R1 R2 HL. lia.
      - intros k Hk. apply Hrun; hi_side. }
    assert (F2 : Fc s n y1 + (y2 - u2) <= Fc s n y2).
    { apply hi_F_bits.
      - clear - Hs. lia.
      - clear - B2 B3 HL. lia.
      - clear - B3 B4 R1 R2 HL. lia.
      - intros k Hk. apply Hrun; hi_side. }
    assert (Hy : y2 <= 9999 * L' / 10000) by (Z.div_mod_to_equations; lia).
    pose proof (hi_F_mono s n _ _ Hy) as Gm.
    clear - IH F1 F2 Gm B1 B2 B3 B4 N2 HL. unfold L, L' in *. lia.
Qed.

Lemma high_30 s n t :
  origin_pt t -> (t <= n)%nat -> bounded n -> Z.of_nat n + 2 <= s ->
  Lz t < 4 * Fc s n (9999 * Lz t / 10000).
Proof.
  intros Ho Htn Hb Hs. revert Ho Htn.
  induction t as [t IH] using (well_founded_induction Wf_nat.lt_wf).
  intros Ho Htn.
  assert (Hm : is_main t) by apply Ho.
  assert (Hbt : bounded t) by (apply (hi_bnd n); assumption).
  destruct (hi_size n t Hb Htn Hm) as (S1 & S2 & S3 & S4 & S5 & S6).
  destruct (Nat.eq_dec t 0) as [E|E].
  { rewrite (high_stable s n t (9999 * Lz t / 10000) Ho Htn Hb Hs (Z.le_refl _)).
    destruct init_reading0 as (w & Hw & _ & _ & HL & _).
    assert (Er : rd 0 = w) by (unfold rd; rewrite Hw; reflexivity).
    assert (HLz : Lz t = L0) by (unfold Lz; rewrite E, Er; exact HL).
    assert (H4 : 4 <= Lz t) by (rewrite E; exact hi_Lz0).
    remember (9999 * Lz t / 10000) as x eqn:Ex.
    assert (Hx : 0 < x)
      by (rewrite Ex; clear - H4; Z.div_mod_to_equations; lia).
    assert (Hs0 : 0 <= s) by (clear - Hs; lia).
    assert (EF : Fc s t x = pi_t x (st_x w)).
    { unfold Fc, pi_t.
      destruct (Z.leb_spec (x + s) 0); [exfalso; clear - H Hx Hs0; lia|].
      destruct (Z.leb_spec x 0); [exfalso; clear - H0 Hx; lia|].
      assert (HG : Gv s t = 2 ^ s * st_x w).
      { rewrite E. unfold Gv, zsum, Zs. cbn [seq map fold_right].
        assert (HC : cpos 0 = 0) by reflexivity.
        rewrite HC, Er, (Z.add_0_r s). apply Z.add_0_r. }
      assert (Hps : 2 ^ s <> 0) by (apply Z.pow_nonzero; [discriminate | exact Hs0]).
      assert (Hpx : 0 < 2 ^ x) by (apply hi_pw_pos; clear - Hx; lia).
      assert (Hpx0 : 2 ^ x <> 0) by (apply Z.pow_nonzero; clear - Hx; lia).
      rewrite HG, (Z.add_comm x s), (Z.pow_add_r 2 s x) by (clear - Hx Hs0; lia).
      rewrite (Z.mul_mod_distr_l _ _ _ Hpx0 Hps).
      pose proof (hi_ones_app s 0 (st_x w mod 2 ^ x) Hs0) as HA.
      rewrite Z.add_0_l in HA. rewrite HA.
      - reflexivity.
      - split; [apply Z.le_refl | apply hi_pw_pos; exact Hs0].
      - apply Z.mod_pos_bound. exact Hpx. }
    rewrite EF, Ex, HLz, (init_x0_ones w Hw).
    clear. unfold L0, ones0. lia. }
  destruct (hi_main_pred n t Hb Htn Hm E) as (i & Hi).
  destruct (hi_next_lt _ _ Hi) as (Hit & _).
  assert (Hai : is_main i) by apply Hi.
  assert (Hzt : zc t = O) by apply Ho.
  pose proof (hi_zc_next _ _ Hi) as Hzc. rewrite Hzt in Hzc.
  assert (Hhi : st_h (rd i) = mark_blank).
  { destruct (hi_h n i Hb) as [H|H]; [lia | exact Hai | | exact H].
    rewrite H in Hzc. discriminate. }
  destruct (hi_decomp n i Hb ltac:(lia) Hai) as (t0 & m & Ei & HR & _).
  assert (Ho0 : origin_pt t0) by (destruct HR; assumption).
  assert (IH0 : Lz t0 < 4 * Fc s n (9999 * Lz t0 / 10000)).
  { apply IH; [lia | exact Ho0 | lia]. }
  assert (Hm0 : is_main t0) by apply Ho0.
  destruct (hi_size n t0 Hb ltac:(lia) Hm0) as (T1 & T2 & T3 & T4 & T5 & T6).
  rewrite Ei in Hi, Hhi.
  set (X := Lz t0) in *.
  assert (HX : 100000000000000000000000000000 < X) by lia.
  destruct (le_lt_dec 6 m) as [Hm6|Hm5].
  - pose proof (high_31 s n t0 m HR Hm6 ltac:(lia) Hb Hs) as F31.
    assert (Hbm : bounded (t0 + m)) by (apply (hi_bnd n); [exact Hb | lia]).
    destruct (high_28 t0 m HR Hm6 Hbm) as (R1 & R2 & _).
    destruct (high_28_next t0 m t HR Hm6 Hi Hbt) as (N1 & N2).
    assert (Ham : is_main (t0 + m)) by apply Hi.
    destruct (hi_size n (t0 + m) Hb ltac:(lia) Ham) as (U1 & U2 & U3 & U4 & U5 & U6).
    pose proof (hi_run_long_blank s n t0 m t) as Hrun.
    set (L := Lz (t0 + m)) in *. set (K := Kz (t0 + m)) in *.
    set (u := (25000 * K + 2 * L) / 10000 + 1).
    set (y := Z.min ((25000 * K + 9998 * L) / 10000) (9999 * Lz t / 10000)).
    assert (B1 : 25000 * K + 2 * L < 10000 * u <= 25000 * K + 2 * L + 10000)
      by (unfold u; Z.div_mod_to_equations; lia).
    assert (B2 : 10000 * y <= 25000 * K + 9998 * L)
      by (unfold y; Z.div_mod_to_equations; lia).
    assert (B3 : y <= 9999 * Lz t / 10000) by (unfold y; lia).
    assert (HL : 100000000000000000000000000000 < L) by lia.
    assert (B4 : u + 9990 * L / 10000 <= y).
    { unfold y. apply Z.min_glb.
      - clear - B1 HL. Z.div_mod_to_equations; lia.
      - destruct (hi_18 _ _ Hbt Hi) as (H18 & _).
        rewrite (hi_M (t0 + m)) in H18. fold L K in H18.
        clear - B1 H18 R1 R2 HL. Z.div_mod_to_equations; lia. }
    assert (F1 : Fc s n (9999 * L / 10000) + (y - u) <= Fc s n y).
    { apply hi_F_bits.
      - clear - Hs. lia.
      - clear - B1 HL R1. Z.div_mod_to_equations; lia.
      - assert (0 <= 9990 * L / 10000)
          by (clear - HL; Z.div_mod_to_equations; lia).
        clear - B1 B4 H HL R1. lia.
      - intros k Hk. apply Hrun; hi_side. }
    pose proof (hi_F_mono s n _ _ B3) as Gm.
    assert (B5 : 9990 * L <= 10000 * (9990 * L / 10000) + 10000)
      by (Z.div_mod_to_equations; lia).
    clear - F31 F1 Gm B4 B5 N2 HL. unfold L in *. lia.
  - pose proof (high_27_next t0 m t HR ltac:(lia) Hi Hbt) as N.
    assert (Hmt : (t0 + m + 1 <= n)%nat) by lia.
    assert (Hcases : (m = 0 \/ m = 1 \/ m = 2 \/ m = 3 \/ m = 4 \/ m = 5)%nat) by lia.
    assert (Hc2 : (st_h (rd t0) = mark_S /\ (t0 + 1 <= n)%nat) \/
                  (exists j, next_main t0 j /\ (j <= n)%nat)).
    { destruct m as [|m'].
      - right. exists t. rewrite Nat.add_0_r in Hi. split; [exact Hi | lia].
      - left. destruct (hi_run_at t0 (S m') 0 HR) as (_ & H); [lia|].
        rewrite Nat.add_0_r in H. split; [exact H | lia]. }
    pose proof (hi_run2 s n t0 Ho0 Hc2 Hb Hs) as U2.
    set (x := 9999 * Lz t / 10000).
    assert (Hx : 9999 * Lz t - 10000 < 10000 * x <= 9999 * Lz t)
      by (unfold x; Z.div_mod_to_equations; lia).
    assert (H0x : 9999 * X - 10000 < 10000 * (9999 * X / 10000) <= 9999 * X)
      by (Z.div_mod_to_equations; lia).
    destruct Hcases as [Em|[Em|Hcases]].
    + rewrite Em in *. hi_tab_vals.
      hi_cut U2 s n X 1920 2432 (9999 * X / 10000) x G2.
      hi_fin.
    + rewrite Em in *. hi_tab_vals.
      pose proof (hi_run1 s n t0 HR ltac:(lia) Hb Hs) as U1. hi_tab_vals.
      hi_full U1 s n X 512 1152 (9999 * X / 10000) G1.
      hi_full U2 s n X 1920 2432 (hi_hi X 1152) G2.
      assert (Hy : hi_hi X 2432 <= x).
      { pose proof (hi_hi_spec X 2432) as HS. unfold X in *.
        clear - HS Hx N HX. lia. }
      pose proof (hi_F_mono s n _ _ Hy) as Gm.
      hi_fin.
    + assert (R1 : S_run t0 1) by (apply (hi_run_le t0 m); [lia | exact HR]).
      assert (R2 : S_run t0 2) by (apply (hi_run_le t0 m); [lia | exact HR]).
      assert (Hm1 : m <> 1%nat) by lia.
      pose proof (hi_run_blank s n t0 m t HR ltac:(lia) Hm1 Hhi Hi Htn Hb Hs) as UB.
      pose proof (hi_run1 s n t0 R1 ltac:(lia) Hb Hs) as U1.
      pose proof (hi_run3 s n t0 R2 ltac:(lia) Hb Hs) as U3.
      hi_tab_vals.
      hi_full U1 s n X 512 1152 (9999 * X / 10000) G1.
      hi_full U2 s n X 1920 2432 (hi_hi X 1152) G2.
      hi_full U3 s n X 2432 4352 (hi_hi X 2432) G3.
      destruct Hcases as [Em|[Em|[Em|Em]]]; rewrite Em in *; hi_tab_vals.
      * hi_cut UB s n X 9120 13472 (hi_hi X 4352) x GB. hi_fin.
      * hi_cut UB s n X 16320 29792 (hi_hi X 4352) x GB. hi_fin.
      * hi_cut UB s n X 50520 80312 (hi_hi X 4352) x GB. hi_fin.
      * hi_cut UB s n X 111720 192032 (hi_hi X 4352) x GB. hi_fin.
Qed.

Definition partial_count (z : nat) : Z :=
  match z with
  | 1%nat => 249
  | 2%nat => 624
  | 3%nat => 974
  | 4%nat => 4161
  | 5%nat => 7487
  | _ => 0
  end.

Lemma hi_partial s n t z :
  S_run t z -> (1 <= z)%nat -> (z <= 5)%nat -> (t + z <= n)%nat ->
  bounded n -> Z.of_nat n + 2 <= s ->
  partial_count z * Lz t < 100 * Fc s n (9999 * Lz (t + z) / 10000).
Proof.
  intros HR Hz1 Hz5 Hn Hb Hs.
  assert (Ho : origin_pt t) by (destruct HR; assumption).
  assert (R1 : S_run t 1) by (apply (hi_run_le t z); [lia | exact HR]).
  destruct (hi_run_at t z 0 HR) as (Hm0 & Hh0); [lia|]. rewrite Nat.add_0_r in Hm0, Hh0.
  assert (Hc : (st_h (rd t) = mark_S /\ (t + 1 <= n)%nat) \/
               (exists j, next_main t j /\ (j <= n)%nat)).
  { left. split; [exact Hh0 | lia]. }
  pose proof (high_30 s n t Ho ltac:(lia) Hb Hs) as F0.
  pose proof (hi_L n t Hb ltac:(lia) Hm0) as HBt.
  hi_intro_end t z n.
  pose proof (hi_run1 s n t R1 ltac:(lia) Hb Hs) as U1.
  pose proof (hi_run2 s n t Ho Hc Hb Hs) as U2.
  set (X := Lz t) in *.
  set (x := 9999 * Lz (t + z) / 10000).
  assert (Hx : 9999 * Lz (t + z) - 10000 < 10000 * x <= 9999 * Lz (t + z))
    by (unfold x; Z.div_mod_to_equations; lia).
  assert (H0x : 9999 * X - 10000 < 10000 * (9999 * X / 10000) <= 9999 * X)
    by (Z.div_mod_to_equations; lia).
  assert (HX : 100000000000000000000000000000 < X) by lia.
  hi_tab_vals.
  hi_full U1 s n X 512 1152 (9999 * X / 10000) G1.
  assert (Hcases : (z = 1 \/ z = 2 \/ z = 3 \/ z = 4 \/ z = 5)%nat) by lia.
  destruct Hcases as [E|Hcases].
  { rewrite E in *. hi_tab_vals. cbn [partial_count].
    hi_cut U2 s n X 1920 2432 (hi_hi X 1152) x G2. hi_fin. }
  hi_full U2 s n X 1920 2432 (hi_hi X 1152) G2.
  assert (R2 : S_run t 2) by (apply (hi_run_le t z); [lia | exact HR]).
  pose proof (hi_run3 s n t R2 ltac:(lia) Hb Hs) as U3. hi_tab_vals. fold X in U3.
  destruct Hcases as [E|Hcases].
  { rewrite E in *. hi_tab_vals. cbn [partial_count].
    hi_cut U3 s n X 2432 4352 (hi_hi X 2432) x G3. hi_fin. }
  hi_full U3 s n X 2432 4352 (hi_hi X 2432) G3.
  assert (R3 : S_run t 3) by (apply (hi_run_le t z); [lia | exact HR]).
  pose proof (hi_run4 s n t R3 ltac:(lia) Hb Hs) as U4.
  pose proof (hi_run5 s n t R3 ltac:(lia) Hb Hs) as U5.
  hi_tab_vals. fold X in U4, U5.
  hi_full U4 s n X 4352 5472 (hi_hi X 4352) G4.
  hi_full U5 s n X 9120 9792 (hi_hi X 5472) G5.
  destruct Hcases as [E|Hcases].
  { rewrite E in *. hi_tab_vals. cbn [partial_count].
    assert (Hy : hi_hi X 9792 <= x).
  { pose proof (hi_hi_spec X 9792) as HS. unfold X in *.
    clear - HS Hx A HX. lia. }
    pose proof (hi_F_mono s n _ _ Hy) as Gm. hi_fin. }
  assert (R4 : S_run t 4) by (apply (hi_run_le t z); [lia | exact HR]).
  pose proof (hi_run6 s n t R4 ltac:(lia) Hb Hs) as U6.
  pose proof (hi_run7 s n t R4 ltac:(lia) Hb Hs) as U7.
  hi_tab_vals. fold X in U6, U7.
  hi_full U6 s n X 13472 16320 (hi_hi X 9792) G6.
  destruct Hcases as [E|E].
  { rewrite E in *. hi_tab_vals. cbn [partial_count].
    hi_cut U7 s n X 16320 29792 (hi_hi X 16320) x G7. hi_fin. }
  hi_full U7 s n X 16320 29792 (hi_hi X 16320) G7.
  assert (R5 : S_run t 5) by (apply (hi_run_le t z); [lia | exact HR]).
  pose proof (hi_run8 s n t R5 ltac:(lia) Hb Hs) as U8.
  pose proof (hi_run9 s n t R5 ltac:(lia) Hb Hs) as U9.
  hi_tab_vals. fold X in U8, U9.
  rewrite E in *. hi_tab_vals. cbn [partial_count].
  hi_full U8 s n X 29792 30312 (hi_hi X 29792) G8.
  hi_full U9 s n X 50520 67032 (hi_hi X 30312) G9.
  assert (Hy : hi_hi X 67032 <= x).
  { pose proof (hi_hi_spec X 67032) as HS. unfold X in *.
    clear - HS Hx A HX. lia. }
  pose proof (hi_F_mono s n _ _ Hy) as Gm. hi_fin.
Qed.

Lemma high_32_partial s n t z :
  S_run t z -> (1 <= z)%nat -> (z <= 5)%nat -> (t + z + 2 <= n)%nat ->
  bounded n -> Z.of_nat n + 2 <= s ->
  partial_count z * Lz t < 100 * Fc s n (9999 * Lz (t + z) / 10000).
Proof. intros. apply hi_partial; auto; lia. Qed.

Lemma high_30_main s n i :
  is_main i -> (i <= n)%nat -> bounded n -> Z.of_nat n + 2 <= s ->
  Lz i < 4 * Fc s n (9999 * Lz i / 10000).
Proof.
  intros Hm Hi Hb Hs.
  destruct (hi_decomp n i Hb Hi Hm) as (t & z & Ei & HR & _).
  assert (Ho : origin_pt t) by (destruct HR; assumption).
  destruct (hi_size n i Hb Hi Hm) as (S1 & S2 & S3 & S4 & S5 & S6).
  destruct (Nat.eq_dec z 0) as [E|E].
  { rewrite E, Nat.add_0_r in Ei. rewrite Ei in *. apply high_30; assumption. }
  destruct (le_lt_dec 6 z) as [H6|H5].
  - pose proof (high_31 s n t z HR H6 ltac:(lia) Hb Hs) as F.
    rewrite <- Ei in F. lia.
  - pose proof (hi_partial s n t z HR ltac:(lia) ltac:(lia) ltac:(lia) Hb Hs) as F.
    rewrite <- Ei in F.
    assert (Hmt : is_main t) by apply Ho.
    destruct (hi_size n t Hb ltac:(lia) Hmt) as (T1 & T2 & T3 & T4 & T5 & T6).
    hi_intro_end t z n. rewrite <- Ei in *.
    assert (Hcases : (z = 1 \/ z = 2 \/ z = 3 \/ z = 4 \/ z = 5)%nat) by lia.
    destruct Hcases as [Ez|[Ez|[Ez|[Ez|Ez]]]]; rewrite Ez in *; hi_tab_vals;
      cbn [partial_count] in F; lia.
Qed.

Lemma high_32_scale i i' :
  bounded i' -> next_main i i' -> origin_pt i' ->
  209 * Lz i' < 1000 * Lz i /\ 100 * Lz i < 56 * Lz i'.
Proof.
  intros Hb Hn _.
  destruct (hi_next_lt _ _ Hn) as (Hlt & _).
  assert (Hm : is_main i) by apply Hn.
  destruct (hi_size i' i Hb ltac:(lia) Hm) as (S1 & S2 & S3 & S4 & S5 & S6).
  pose proof (hi_ratio i' i 240 600 Hb ltac:(lia) Hm (hi_lam_all (zc i))) as Q.
  destruct (hi_18 i i' Hb Hn) as (H18 & _).
  split; lia.
Qed.

Lemma high_32 s n t :
  origin_pt t -> t <> O -> (t <= n)%nat -> bounded n -> Z.of_nat n + 2 <= s ->
  49 * Lz t < 1000 * Fc s n (6 * Lz t / 10).
Proof.
  intros Ho Ht Htn Hb Hs.
  assert (Hm : is_main t) by apply Ho.
  assert (Hbt : bounded t) by (apply (hi_bnd n); assumption).
  destruct (hi_main_pred n t Hb Htn Hm Ht) as (i & Hi).
  destruct (hi_next_lt _ _ Hi) as (Hit & _).
  assert (Hai : is_main i) by apply Hi.
  pose proof (high_30_main s n i Hai ltac:(lia) Hb Hs) as F.
  destruct (high_32_scale i t Hbt Hi Ho) as (C1 & C2).
  assert (Hy : 9999 * Lz i / 10000 <= 6 * Lz t / 10).
  { destruct (hi_size n i Hb ltac:(lia) Hai) as (S1 & S2 & S3 & S4 & S5 & S6).
    Z.div_mod_to_equations; lia. }
  pose proof (hi_F_mono s n _ _ Hy) as Gm.
  lia.
Qed.
