From BusyCoq Require Import W28Defs W28Init W28Coord W28Length W28Count W28High.
From Coq Require Import ZArith List Bool Lia Arith Wf_nat.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.

Lemma hd_div_b a c : 0 < c -> c * (a / c) <= a < c * (a / c) + c.
Proof.
  intros H. pose proof (Z.div_mod a c ltac:(lia)).
  pose proof (Z.mod_pos_bound a c H). lia.
Qed.

Ltac hd_gen a c :=
  let H := fresh "Dv" in
  pose proof (hd_div_b a c eq_refl) as H;
  let q := fresh "q" in set (q := a / c) in *; clearbody q.

Ltac hd_dlia :=
  repeat match goal with
  | |- context [?a / Zpos ?p] => hd_gen a (Zpos p)
  | H : context [?a / Zpos ?p] |- _ => hd_gen a (Zpos p)
  end; lia.

Ltac hd_conj := repeat match goal with |- _ /\ _ => split end.

Definition stops (i : nat) (num den L : Z) : Prop :=
  exists b, pos_b i = Some b /\ den * b < num * L.

Definition head33 (t : nat) : Prop := 100 * cpos (t + 100) <= 79 * Lz t.

Lemma hd_reading_S i :
  reading (S i) =
  match reading i with Some z => next z | None => None end.
Proof.
  unfold reading, reading_from_first. rewrite Nat.add_succ_r. reflexivity.
Qed.

Lemma hd_none_add k i : reading i = None -> reading (k + i) = None.
Proof.
  intros H. induction k as [|k IH].
  - exact H.
  - change (S k + i)%nat with (S (k + i)). rewrite hd_reading_S, IH. reflexivity.
Qed.

Lemma hd_some_le i j : reading j <> None -> (i <= j)%nat -> reading i <> None.
Proof.
  intros H Hij Hi. apply H. replace j with ((j - i) + i)%nat by lia.
  apply hd_none_add, Hi.
Qed.

Lemma hd_from_first k n :
  reading_from_first n = None -> reading_from_first (k + n) = None.
Proof.
  intros H. induction k as [|k IH].
  - exact H.
  - change (S k + n)%nat with (S (k + n)). unfold reading_from_first in *.
    cbn [Nat.iter nat_rect]. unfold Nat.iter in IH. rewrite IH. reflexivity.
Qed.

Lemma hd_rd i : reading i <> None -> reading i = Some (rd i).
Proof. unfold rd. destruct (reading i); congruence. Qed.

Lemma hd_next i : reading (S i) <> None -> next (rd i) = Some (rd (S i)).
Proof.
  intros H. destruct (coord_reading_prev i H) as (z & z' & E & E' & Hn).
  unfold rd. rewrite E, E'. exact Hn.
Qed.

Lemma hd_reading_def n : reading n = reading_from_first (origin + n).
Proof. reflexivity. Qed.

Local Opaque reading next.

Lemma hd_bounded_le n m : bounded n -> (m <= n)%nat -> bounded m.
Proof. intros H Hm i Hi. apply H. lia. Qed.

Lemma hd_real n m : bounded n -> (m <= n)%nat -> reading m <> None.
Proof.
  intros H Hm. apply len_real. exact (hd_bounded_le _ _ H Hm).
Qed.

Lemma hd_parse_pos : forall n z l u,
  0 <= z -> parse_pos n z = Some (l, u) -> Forall (fun s : segment => 2 <= fst s) l.
Proof.
  fix IH 1. intros n z l u Hz H.
  destruct n as [[m|m|]|[m|m|]|]; cbn [parse_pos] in H.
  - injection H as <- <-. repeat constructor. cbn [fst]. lia.
  - destruct (parse_pos m 0) as [[l' u']|] eqn:E; [|discriminate].
    injection H as <- <-. constructor; [cbn [fst]; lia|].
    exact (IH m 0 l' u' (Z.le_refl 0) E).
  - injection H as <- <-. repeat constructor. cbn [fst]. lia.
  - injection H as <- <-. repeat constructor. cbn [fst]. lia.
  - apply (IH m (z + 2) l u); [lia|exact H].
  - injection H as <- <-. repeat constructor. cbn [fst]. lia.
  - discriminate.
Qed.

Lemma hd_segs z : Forall (fun s : segment => 2 <= fst s) (read_segs z).
Proof.
  unfold read_segs, parse. destruct (st_A z) as [|p|p]; [constructor| |constructor].
  destruct (parse_pos p 0) as [[l u]|] eqn:E; [|constructor].
  exact (hd_parse_pos p 0 l u (Z.le_refl 0) E).
Qed.

Lemma hd_seg_len l : Forall (fun s : segment => 2 <= fst s) l -> 0 <= seg_len l.
Proof.
  induction 1 as [|[d c] t H _ IH]; cbn [seg_len]; [lia|]. cbn [fst] in H. lia.
Qed.

Lemma hd_read z o :
  read z = Some o ->
  res_D o = rd_D z /\ 0 <= rd_q z /\ rd_D z = st_M z + 3 * rd_q z / 2 + 1.
Proof.
  unfold read, rd_D, rd_q. intros H.
  pose proof (hd_seg_len _ (hd_segs z)) as Hq. unfold read_segs in *.
  destruct (parse (st_A z)) as [[l u]|]; [|discriminate].
  match type of H with context [if ?c then _ else _] => destruct c end;
    [|discriminate].
  injection H as <-. cbn [res_D]. split; [reflexivity|]. split; [exact Hq|reflexivity].
Qed.

Lemma hd_range z : start_in_range z = true -> 1 <= st_p z.
Proof.
  unfold start_in_range. intros H. apply andb_true_iff in H. destruct H as [H1 H2].
  apply Z.ltb_lt in H1. apply Z.ltb_lt in H2.
  destruct (Z_lt_le_dec (st_p z) 1) as [Hp|]; [exfalso|assumption].
  destruct (Z.eq_dec (st_p z) 0) as [E|E].
  - rewrite E in H2. change (2 ^ 0) with 1 in H2. lia.
  - rewrite Z.pow_neg_r in H2 by lia. lia.
Qed.

Lemma hd_ok_pos z :
  start_ok z = true -> 1 <= st_p z /\ st_M z - 2 <= st_p z <= st_M z - 1 /\
  (st_aux z = false -> st_p z = st_M z - 1).
Proof.
  unfold start_ok. intros H. apply andb_true_iff in H. destruct H as [H H3].
  apply andb_true_iff in H. destruct H as [H1 H2].
  pose proof (hd_range _ H1) as Hp.
  apply orb_true_iff in H2.
  split; [exact Hp|]. split.
  - destruct H2 as [H2|H2]; apply Z.eqb_eq in H2; lia.
  - intros E. rewrite E in H3. apply andb_true_iff in H3. destruct H3 as [H3 _].
    apply Z.eqb_eq in H3. exact H3.
Qed.

Lemma hd_nu2 k : 0 <= k -> forall m, 0 < m -> Z.odd m = true -> nu2 (2 ^ k * m) = k.
Proof.
  intros Hk. pattern k. apply natlike_ind; [| |exact Hk].
  - intros m Hm Ho. change (2 ^ 0) with 1. rewrite Z.mul_1_l.
    destruct m as [|[p|p|]|p]; try reflexivity; try discriminate; lia.
  - intros j Hj IH m Hm Ho. rewrite Z.pow_succ_r by exact Hj.
    rewrite <- Z.mul_assoc.
    assert (H : 0 < 2 ^ j * m).
    { apply Z.mul_pos_pos; [apply Z.pow_pos_nonneg; lia|exact Hm]. }
    specialize (IH m Hm Ho).
    destruct (2 ^ j * m) as [|p|p]; try lia.
    change (nu2 (2 * Z.pos p)) with (1 + nu2 (Z.pos p)). lia.
Qed.

Lemma hd_K z : 1 <= st_K z.
Proof.
  unfold st_K. assert (0 <= nu2 (st_A z)); [|lia].
  destruct (st_A z) as [|p|p]; cbn [nu2]; try lia.
  induction p; cbn [nu2_pos]; lia.
Qed.

Lemma hd_ret d v a w :
  0 <= d -> ret d v a = Some w ->
  st_aux w = false /\ st_p w = st_M w - 1 /\
  (st_h w = mark_S \/ st_h w = mark_blank) /\ d + 2 <= st_M w /\ d + 1 <= st_L w.
Proof.
  intros Hd H. unfold ret in H.
  match type of H with context [if ?c then _ else _] => destruct c eqn:C end;
    [|discriminate].
  injection H as <-.
  repeat (apply andb_true_iff in C; destruct C as [C ?]).
  apply Z.ltb_lt in C.
  repeat match goal with
  | H : (_ <=? _) = true |- _ => apply Z.leb_le in H
  | H : (_ <? _) = true |- _ => apply Z.ltb_lt in H
  end.
  assert (Hb : 0 <= ret_beta a <= 1).
  { unfold ret_beta. pose proof (Z.mod_pos_bound a 2). lia. }
  assert (HK : st_K (ret_start d v a) = ret_J a).
  { unfold st_K, ret_start. cbn [st_A].
    rewrite hd_nu2; [lia|lia| |].
    - assert (2 ^ (d + 1) = 2 * 2 ^ d) by (rewrite Z.pow_add_r by lia; lia). lia.
    - rewrite Z.pow_add_r by lia. change (2 ^ 1) with 2.
      replace (2 ^ d * 2 - 2 * v + 1) with (1 + 2 * (2 ^ d - v)) by lia.
      rewrite Z.odd_add_mul_2. reflexivity. }
  unfold st_L. rewrite HK. unfold ret_start. cbn [st_aux st_p st_M st_h].
  unfold ret_n. repeat split; try lia.
  destruct (ret_beta a =? 1); [left|right]; reflexivity.
Qed.

Lemma hd_step z z' :
  next z = Some z' ->
  start_ok z = true /\ start_ok z' = true /\
  st_M z + 1 <= rd_D z /\ rd_D z <= st_M z' /\
  (st_aux z' = true ->
     st_h z = mark_blank /\ (st_h z' = mark_S \/ st_h z' = mark_H) /\
     st_M z' <= rd_D z + 1 /\ rd_D z - 2 <= st_p z') /\
  (st_aux z' = false ->
     (st_h z' = mark_S \/ st_h z' = mark_blank) /\ rd_D z + 1 <= st_L z').
Proof.
  Local Transparent next.
  unfold next. intros H.
  Local Opaque next.
  destruct (start_ok z) eqn:Hok; [|discriminate].
  destruct (read z) as [o|] eqn:Hr; [|discriminate].
  destruct (next_raw z o) as [w|] eqn:Hn; [|discriminate].
  destruct (start_in_range w) eqn:Hw; [|discriminate].
  injection H as H. subst w.
  destruct (hd_read _ _ Hr) as (HD & Hq & HDM).
  destruct (hd_ok_pos _ Hok) as (Hp & Hp2 & _).
  assert (HM : st_M z + 1 <= rd_D z) by (hd_dlia).
  split; [reflexivity|].
  assert (Hret : forall d v a, rd_D z <= d -> ret d v a = Some z' ->
    start_ok z' = true /\ st_M z + 1 <= rd_D z /\ rd_D z <= st_M z' /\
    (st_aux z' = true ->
       st_h z = mark_blank /\ (st_h z' = mark_S \/ st_h z' = mark_H) /\
       st_M z' <= rd_D z + 1 /\ rd_D z - 2 <= st_p z') /\
    (st_aux z' = false ->
       (st_h z' = mark_S \/ st_h z' = mark_blank) /\ rd_D z + 1 <= st_L z')).
  { intros d v a Hd E.
    destruct (hd_ret d v a z' ltac:(lia) E) as (Ha & Hpp & Hh & HMw & HLw).
    split.
    { unfold start_ok. rewrite Hw, Ha, Hpp, Z.eqb_refl, orb_true_r.
      destruct Hh as [-> | ->]; reflexivity. }
    split; [exact HM|]. split; [lia|]. split; [congruence|].
    intros _. split; [exact Hh|lia]. }
  unfold next_raw in Hn. cbv zeta in Hn. rewrite HD in Hn.
  destruct (st_h z) eqn:Hh.
  - set (Y := blank_Y (rd_D z) (res_u o) (res_e o)) in *.
    match type of Hn with context [if ?c then _ else _] => destruct c eqn:C end;
      [|discriminate].
    apply andb_true_iff in C. destruct C as [_ Cf].
    destruct (Z.even (res_e o)).
    + injection Hn as Hn. subst z'. cbn [st_aux st_h st_M st_p].
      split.
      { unfold start_ok. rewrite Hw. cbn [st_p st_M st_aux st_h].
        rewrite Cf. reflexivity. }
      split; [exact HM|]. split; [lia|]. split; [|discriminate].
      intros _. split; [reflexivity|]. split; [left; reflexivity|].
      apply orb_true_iff in Cf.
      destruct Cf as [Cf|Cf]; apply Z.eqb_eq in Cf; lia.
    + destruct (Z.log2 Y =? rd_D z - 1) eqn:Cg.
      * injection Hn as Hn. subst z'. cbn [st_aux st_h st_M st_p].
        split.
        { unfold start_ok. rewrite Hw. cbn [st_p st_M st_aux st_h].
          replace (rd_D z + 1 - 1) with (rd_D z) by lia.
          rewrite Z.eqb_refl, orb_true_r. reflexivity. }
        split; [exact HM|]. split; [lia|]. split; [|discriminate].
        intros _. split; [reflexivity|]. split; [right; reflexivity|]. lia.
      * eapply Hret; [|exact Hn]. lia.
  - apply (Hret _ _ _ (Z.le_refl _) Hn).
  - match type of Hn with context [if ?c then _ else _] => destruct c end;
      [|discriminate].
    apply (Hret _ _ _ (Z.le_refl _) Hn).
Qed.

Lemma hd_reading0 :
  reading 0 <> None /\ st_aux (rd 0) = false /\ st_h (rd 0) = mark_S /\
  st_L (rd 0) = L0 /\ st_K (rd 0) = K0.
Proof.
  destruct init_reading0 as (w & E & H).
  unfold rd. rewrite E. split; [congruence|exact H].
Qed.

Lemma hd_ok0 i : reading (S i) <> None -> start_ok (rd i) = true.
Proof. intros H. apply (hd_step _ _ (hd_next i H)). Qed.

Lemma hd_ok i : reading (S i) <> None -> start_ok (rd (S i)) = true.
Proof. intros H. apply (hd_step _ _ (hd_next i H)). Qed.

Lemma hd_D i : reading (S i) <> None -> Mz i + 1 <= rd_D (rd i) <= Mz (S i).
Proof.
  intros H. destruct (hd_step _ _ (hd_next i H)) as (_ & _ & H1 & H2 & _).
  unfold Mz. lia.
Qed.

Lemma hd_Mmono i k : reading (k + i) <> None -> Mz i <= Mz (k + i).
Proof.
  induction k as [|k IH]; intros H.
  - cbn [Nat.add]. lia.
  - change (S k + i)%nat with (S (k + i)) in *.
    pose proof (hd_D (k + i) H).
    assert (reading (k + i) <> None) by (apply (hd_some_le _ _ H); lia).
    specialize (IH H1). lia.
Qed.

Lemma hd_Mle i j : reading j <> None -> (i <= j)%nat -> Mz i <= Mz j.
Proof.
  intros H Hij. replace j with ((j - i) + i)%nat in * by lia. apply hd_Mmono, H.
Qed.

Lemma hd_D_L i t :
  reading t <> None -> is_main t -> (i < t)%nat -> rd_D (rd i) + 1 <= Lz t.
Proof.
  intros H Hm Hit. destruct t as [|j]; [lia|].
  destruct (hd_step _ _ (hd_next j H)) as (_ & _ & _ & _ & _ & Hf).
  destruct (Hf Hm) as (_ & HL). unfold Lz.
  destruct (Nat.eq_dec i j) as [->|Hne]; [exact HL|].
  assert (Hj : reading j <> None) by (apply (hd_some_le _ _ H); lia).
  assert (Hi : reading (S i) <> None) by (apply (hd_some_le _ _ H); lia).
  pose proof (hd_D i Hi). pose proof (hd_D j H).
  pose proof (hd_Mle (S i) j Hj ltac:(lia)). unfold st_L in *.
  unfold Mz in *. lia.
Qed.

Lemma hd_main_mark i :
  reading i <> None -> is_main i ->
  st_h (rd i) = mark_S \/ st_h (rd i) = mark_blank.
Proof.
  intros H Hm. destruct i as [|j].
  - left. apply hd_reading0.
  - destruct (hd_step _ _ (hd_next j H)) as (_ & _ & _ & _ & _ & Hf).
    apply Hf, Hm.
Qed.

Lemma hd_aux i :
  reading i <> None -> st_aux (rd i) = true ->
  exists k, i = S k /\ st_h (rd k) = mark_blank /\ is_main k /\
    (st_h (rd i) = mark_S \/ st_h (rd i) = mark_H).
Proof.
  intros H Ha. destruct i as [|j].
  - destruct hd_reading0 as (_ & Hf & _). congruence.
  - exists j. split; [reflexivity|].
    destruct (hd_step _ _ (hd_next j H)) as (_ & _ & _ & _ & Ht & _).
    destruct (Ht Ha) as (Hb & Hh & _). split; [exact Hb|]. split; [|exact Hh].
    unfold is_main. destruct (st_aux (rd j)) eqn:Hj; [exfalso|reflexivity].
    destruct j as [|k].
    + destruct hd_reading0 as (_ & Hf & _). congruence.
    + assert (Hj' : reading (S k) <> None) by (apply (hd_some_le _ _ H); lia).
      destruct (hd_step _ _ (hd_next k Hj')) as (_ & _ & _ & _ & Ht' & _).
      destruct (Ht' Hj) as (_ & [Hs|Hs] & _); congruence.
Qed.

Lemma hd_Lz0_le t :
  reading t <> None -> is_main t -> st_L (rd 0) <= Lz t.
Proof.
  intros H Hm. destruct t as [|t']; [apply Z.le_refl|].
  pose proof (hd_D_L 0 (S t') H Hm (Nat.lt_0_succ _)) as HD.
  assert (HrS : reading 1 <> None).
  { exact (hd_some_le 1 (S t') H (le_n_S _ _ (Nat.le_0_l _))). }
  pose proof (hd_D 0 HrS) as D1. pose proof (hd_K (rd 0)) as K1.
  unfold Mz in D1. unfold st_L at 1.
  set (w0 := rd 0) in *. clearbody w0. lia.
Qed.

Lemma hd_M0 : 10 ^ 31 < Mz 0.
Proof.
  destruct hd_reading0 as (_ & _ & _ & HL & HK). unfold Mz. unfold st_L in HL.
  set (w0 := rd 0) in *. clearbody w0. unfold L0, K0 in *. lia.
Qed.

Lemma hd_st_j z : 0 <= st_j z <= 2.
Proof. unfold st_j. destruct (st_aux z); lia. Qed.

Lemma hd_cstep i :
  reading (S i) <> None ->
  st_r (rd i) = Some (rlen i) /\ 1 <= rlen i /\
  cpos (S i) = bpos i - st_j (rd (S i)).
Proof.
  intros H. destruct (coord_C_step i H) as (Hr & Hc).
  destruct (coord_r_pos _ _ (hd_next i H)) as (r & Hr' & H1 & _).
  split; [exact Hr|]. split; [|exact Hc].
  rewrite Hr in Hr'. injection Hr' as ->. exact H1.
Qed.

Lemma hd_cmono i k :
  reading (k + i) <> None -> cpos i <= cpos (k + i) + Z.of_nat k.
Proof.
  induction k as [|k IH]; intros H.
  - cbn [Nat.add]. lia.
  - change (S k + i)%nat with (S (k + i)) in *.
    assert (Hk : reading (k + i) <> None) by (apply (hd_some_le _ _ H); lia).
    specialize (IH Hk). destruct (hd_cstep _ H) as (_ & H1 & H2).
    pose proof (hd_st_j (rd (S (k + i)))). unfold bpos in H2. lia.
Qed.

Lemma hd_cle i j :
  reading j <> None -> (i <= j)%nat -> cpos i <= cpos j + Z.of_nat (j - i).
Proof.
  intros H Hij. pose proof (hd_cmono i (j - i)) as G.
  replace (j - i + i)%nat with j in G by lia. apply G, H.
Qed.

Lemma hd_cpos_low i : reading i <> None -> - Z.of_nat i <= cpos i.
Proof. intros H. apply (coord_pos i H). Qed.

Lemma hd_pos_b i :
  reading i <> None ->
  pos_b i = match st_r (rd i) with Some r => Some (cpos i + r) | None => None end.
Proof.
  intros H. unfold pos_b. rewrite (proj1 (coord_pos i H)), (hd_rd i H).
  destruct (st_r (rd i)); reflexivity.
Qed.

Lemma hd_pos_b_some i b :
  reading i <> None -> pos_b i = Some b ->
  b = bpos i /\ st_r (rd i) = Some (rlen i).
Proof.
  intros H E. rewrite hd_pos_b in E by exact H. unfold bpos, rlen.
  destruct (st_r (rd i)); [|discriminate]. injection E as <-.
  split; reflexivity.
Qed.

Lemma hd_pos_b_next i : reading (S i) <> None -> pos_b i = Some (bpos i).
Proof.
  intros H. assert (Hi : reading i <> None) by (apply (hd_some_le _ _ H); lia).
  rewrite (hd_pos_b i Hi), (proj1 (hd_cstep i H)). reflexivity.
Qed.

Lemma hd_rq z r :
  st_r z = Some r -> r = if st_aux z then rd_q z else rd_q z - st_K z + 1.
Proof.
  unfold st_r, st_q, rd_q, read_segs.
  destruct (parse (st_A z)) as [[l u]|]; cbn [option_map fst]; [|discriminate].
  intros H. injection H as <-. reflexivity.
Qed.

Lemma hd_len i : bounded (S i) -> rlen i * 10 ^ 12 <= Mz i.
Proof.
  intros H. destruct (H i (Nat.lt_succ_diag_r i)) as (z & r & E & Er & Hl).
  unfold rlen, Mz, rd. rewrite E, Er. exact Hl.
Qed.

Lemma hd_stops i num den L :
  0 < den -> (reaches i (num * L / den) -> False) -> stops i num den L.
Proof.
  intros Hd H. unfold stops. destruct (pos_b i) as [b|] eqn:E.
  - exists b. split; [reflexivity|].
    destruct (Z_lt_le_dec (den * b) (num * L)) as [|G]; [assumption|].
    exfalso. apply H. intros b' E'. rewrite E in E'. injection E' as <-.
    apply Z.div_le_upper_bound; lia.
  - exfalso. apply H. intros b' E'. congruence.
Qed.

Lemma hd_stops_b i num den L :
  reading i <> None -> stops i num den L ->
  pos_b i = Some (bpos i) /\ den * bpos i < num * L.
Proof.
  intros H (b & E & Hb). destruct (hd_pos_b_some i b H E) as (-> & _).
  split; assumption.
Qed.

Lemma hd_stops_C i num den L :
  0 < den -> bounded (S i) -> stops i num den L -> den * cpos (S i) < num * L.
Proof.
  intros Hd Hb H.
  assert (Hr : reading (S i) <> None) by (apply (hd_real _ _ Hb); lia).
  assert (Hi : reading i <> None) by (apply (hd_some_le _ _ Hr); lia).
  destruct (hd_stops_b _ _ _ _ Hi H) as (_ & Hlt).
  destruct (hd_cstep i Hr) as (_ & _ & Hc).
  pose proof (hd_st_j (rd (S i))).
  assert (den * cpos (S i) <= den * bpos i)
    by (apply Z.mul_le_mono_nonneg_l; lia).
  lia.
Qed.

Lemma hd_L t :
  bounded t -> is_main t ->
  10 ^ 31 < Mz t /\ 239 * Mz t < 1000 * Kz t /\ 1000 * Kz t < 601 * Mz t /\
  399 * Mz t < 1000 * Lz t /\ Lz t = Mz t - Kz t.
Proof.
  intros H Hm. destruct (len_K_range t H Hm) as (H1 & H2 & H3).
  split; [apply len_M, H|]. repeat (split; [assumption|]). reflexivity.
Qed.

Lemma hd_Lpos t : bounded t -> is_main t -> 10 ^ 30 < Lz t.
Proof. intros H Hm. pose proof (hd_L t H Hm). lia. Qed.

Lemma hd_small t :
  origin_pt t -> bounded (t + 100) ->
  (Z.of_nat t + 200) * 10 ^ 20 < Lz t.
Proof.
  intros Ht H.
  pose proof (high_29 t (t + 100) Ht ltac:(lia) ltac:(lia) H) as G.
  unfold Bn in G.
  replace (Z.max 0 (Z.of_nat (t + 100) - 100)) with (Z.of_nat t) in G by lia.
  pose proof (Z.pow_gt_lin_r 2 (Z.of_nat t) ltac:(lia) ltac:(lia)).
  lia.
Qed.

Lemma hd_ones_nonneg a : 0 <= ones a.
Proof. destruct a as [|p|p]; cbn [ones]; try lia. induction p; cbn [ones_pos]; lia. Qed.

Lemma hd_ones_double a : ones (2 * a) = ones a.
Proof. destruct a; reflexivity. Qed.

Lemma hd_ones_succ a : 0 <= a -> ones (2 * a + 1) = ones a + 1.
Proof.
  intros H. destruct a as [|p|p]; try lia; [reflexivity|].
  change (2 * Z.pos p + 1) with (Z.pos (xI p)). cbn [ones ones_pos]. lia.
Qed.

Lemma hd_ones_split n :
  0 <= n -> forall m q, 0 <= m < 2 ^ n -> 0 <= q ->
  ones (m + 2 ^ n * q) = ones m + ones q.
Proof.
  intros Hn. pattern n. apply natlike_ind; [| |exact Hn].
  - intros m q Hm Hq. change (2 ^ 0) with 1 in *.
    assert (m = 0) by lia. subst m. rewrite Z.add_0_l, Z.mul_1_l. reflexivity.
  - intros k Hk IH m q Hm Hq. rewrite Z.pow_succ_r in * by exact Hk.
    pose proof (Z.div_mod m 2 ltac:(lia)) as D.
    pose proof (Z.mod_pos_bound m 2 ltac:(lia)) as B.
    remember (m / 2) as h eqn:Eh. clear Eh.
    assert (Hh : 0 <= h < 2 ^ k) by lia.
    assert (E : m + 2 * 2 ^ k * q = 2 * (h + 2 ^ k * q) + m mod 2)
      by (rewrite D at 1; ring).
    assert (Hs : 0 <= h + 2 ^ k * q).
    { assert (0 <= 2 ^ k * q) by (apply Z.mul_nonneg_nonneg; lia). lia. }
    assert (C : m mod 2 = 0 \/ m mod 2 = 1) by lia.
    destruct C as [C|C]; rewrite C in E, D.
    + rewrite E, Z.add_0_r, hd_ones_double, IH by lia.
      replace (ones m) with (ones h); [reflexivity|].
      rewrite D, Z.add_0_r, hd_ones_double. reflexivity.
    + rewrite E, hd_ones_succ, IH by lia.
      replace (ones m) with (ones h + 1); [lia|].
      rewrite D, hd_ones_succ by lia. reflexivity.
Qed.

Lemma hd_ones_pow2m1 n : 0 <= n -> ones (2 ^ n - 1) = n.
Proof.
  intros Hn. pattern n. apply natlike_ind; [reflexivity| |exact Hn].
  intros k Hk IH. rewrite Z.pow_succ_r by exact Hk.
  assert (0 < 2 ^ k) by (apply Z.pow_pos_nonneg; lia).
  replace (2 * 2 ^ k - 1) with (2 * (2 ^ k - 1) + 1) by lia.
  rewrite hd_ones_succ by lia. lia.
Qed.

Lemma hd_ones_lt n : 0 <= n -> forall m, 0 <= m < 2 ^ n -> ones m <= n.
Proof.
  intros Hn. pattern n. apply natlike_ind; [| |exact Hn].
  - intros m Hm. change (2 ^ 0) with 1 in Hm. assert (m = 0) by lia.
    subst m. cbn [ones]. lia.
  - intros k Hk IH m Hm. rewrite Z.pow_succ_r in Hm by exact Hk.
    pose proof (Z.div_mod m 2 ltac:(lia)) as D.
    pose proof (Z.mod_pos_bound m 2 ltac:(lia)) as B.
    remember (m / 2) as h eqn:Eh. clear Eh.
    assert (Hh : 0 <= h < 2 ^ k) by lia. specialize (IH h Hh).
    assert (C : m mod 2 = 0 \/ m mod 2 = 1) by lia.
    destruct C as [C|C]; rewrite C in D.
    + rewrite D, Z.add_0_r, hd_ones_double. lia.
    + rewrite D, hd_ones_succ by lia. lia.
Qed.

Lemma hd_ones_shift n m : 0 <= n -> 0 <= m -> ones (2 ^ n * m) = ones m.
Proof.
  intros Hn Hm.
  pose proof (hd_ones_split n Hn 0 m) as H. rewrite Z.add_0_l in H.
  rewrite H; [reflexivity| |exact Hm].
  split; [lia|]. apply Z.pow_pos_nonneg; lia.
Qed.

Lemma hd_pi t W : 0 <= t -> pi_t t W = ones (W mod 2 ^ t).
Proof.
  intros H. unfold pi_t. destruct (t <=? 0) eqn:E; [|reflexivity].
  apply Z.leb_le in E. assert (t = 0) by lia. subst t.
  change (2 ^ 0) with 1. rewrite Z.mod_1_r. reflexivity.
Qed.

Lemma hd_pi_nonneg t W : 0 <= pi_t t W.
Proof. unfold pi_t. destruct (t <=? 0); [lia|]. apply hd_ones_nonneg. Qed.

Lemma hd_pi_split a d W :
  0 <= a -> 0 <= d -> pi_t (a + d) W = pi_t a W + ones ((W / 2 ^ a) mod 2 ^ d).
Proof.
  intros Ha Hd. rewrite !hd_pi by lia. rewrite Z.pow_add_r by lia.
  assert (0 < 2 ^ a) by (apply Z.pow_pos_nonneg; lia).
  assert (0 < 2 ^ d) by (apply Z.pow_pos_nonneg; lia).
  rewrite Z.rem_mul_r by lia.
  apply hd_ones_split; [exact Ha|apply Z.mod_pos_bound; lia|].
  apply Z.mod_pos_bound; lia.
Qed.

Lemma hd_pi_mono a b W : 0 <= a -> a <= b -> pi_t a W <= pi_t b W.
Proof.
  intros Ha Hab. assert (E : pi_t b W = pi_t (a + (b - a)) W) by (f_equal; lia).
  rewrite E, hd_pi_split by lia.
  pose proof (hd_ones_nonneg ((W / 2 ^ a) mod 2 ^ (b - a))). lia.
Qed.

Lemma hd_pi_block a b W :
  0 <= a -> a <= b -> (forall k, a <= k < b -> Z.testbit W k = true) ->
  pi_t a W + (b - a) <= pi_t b W.
Proof.
  intros Ha Hab H. assert (E : pi_t b W = pi_t (a + (b - a)) W) by (f_equal; lia).
  rewrite E, hd_pi_split by lia.
  replace ((W / 2 ^ a) mod 2 ^ (b - a)) with (2 ^ (b - a) - 1).
  - rewrite hd_ones_pow2m1; lia.
  - symmetry. apply Z.bits_inj'. intros k Hk.
    replace (2 ^ (b - a) - 1) with (Z.ones (b - a)) by (rewrite Z.ones_equiv; lia).
    destruct (Z_lt_le_dec k (b - a)).
    + rewrite Z.mod_pow2_bits_low by lia. rewrite Z.div_pow2_bits by lia.
      rewrite Z.ones_spec_low by lia. apply H. lia.
    + rewrite Z.mod_pow2_bits_high by lia.
      rewrite Z.ones_spec_high by lia. reflexivity.
Qed.

Lemma hd_pi_shift a t x :
  0 <= a -> 0 <= t -> pi_t (a + t) (2 ^ a * x) = ones (x mod 2 ^ t).
Proof.
  intros Ha Ht. rewrite hd_pi by lia. rewrite Z.pow_add_r by lia.
  assert (0 < 2 ^ a) by (apply Z.pow_pos_nonneg; lia).
  assert (0 < 2 ^ t) by (apply Z.pow_pos_nonneg; lia).
  rewrite Z.mul_mod_distr_l by lia.
  apply hd_ones_shift; [exact Ha|apply Z.mod_pos_bound; lia].
Qed.

Lemma hd_ones_add a b : 0 <= a -> 0 <= b -> ones (a + b) <= ones a + ones b.
Proof.
  intros Ha Hb. set (t := a + b + 1).
  assert (Ht : 0 <= t) by (unfold t; lia).
  pose proof (Z.pow_gt_lin_r 2 t ltac:(lia) Ht) as Hp.
  assert (E : forall c, 0 <= c <= a + b -> pi_t t c = ones c).
  { intros c Hc. rewrite hd_pi by exact Ht.
    rewrite Z.mod_small; [reflexivity|unfold t in *; lia]. }
  rewrite <- !E by lia. apply count_pi_add.
Qed.

Lemma hd_ones_high a D :
  0 <= a -> 0 <= D -> ones (a / 2 ^ D) <= ones a.
Proof.
  intros Ha HD.
  assert (Hp : 0 < 2 ^ D) by (apply Z.pow_pos_nonneg; lia).
  pose proof (Z.div_mod a (2 ^ D) ltac:(lia)) as E.
  assert (Hq : 0 <= a / 2 ^ D) by (apply Z.div_pos; lia).
  rewrite E at 2. rewrite Z.add_comm, hd_ones_split;
    [|exact HD|apply Z.mod_pos_bound; lia|exact Hq].
  pose proof (hd_ones_nonneg (a mod 2 ^ D)). lia.
Qed.

Lemma hd_fold_add l c : fold_right Z.add c l = fold_right Z.add 0 l + c.
Proof. induction l as [|a l IH]; cbn [fold_right]; lia. Qed.

Lemma hd_zsum_S f n : zsum f (S n) = zsum f n + f n.
Proof.
  unfold zsum. rewrite seq_S, map_app, fold_right_app. cbn [map fold_right Nat.add].
  rewrite hd_fold_add. lia.
Qed.

Lemma hd_zsum_0 f : zsum f 0 = 0.
Proof. reflexivity. Qed.

Lemma hd_zsum_le f g n :
  (forall i, (i < n)%nat -> f i <= g i) -> zsum f n <= zsum g n.
Proof.
  induction n as [|n IH]; intros H; [rewrite !hd_zsum_0; lia|].
  rewrite !hd_zsum_S. pose proof (H n (Nat.lt_succ_diag_r n)).
  assert (zsum f n <= zsum g n) by (apply IH; intros i Hi; apply H; lia). lia.
Qed.

Lemma hd_zsum_add f g n :
  zsum (fun i => f i + g i) n = zsum f n + zsum g n.
Proof.
  induction n as [|n IH]; [reflexivity|]. rewrite !hd_zsum_S, IH. lia.
Qed.

Lemma hd_zsum_const c n : zsum (fun _ => c) n = c * Z.of_nat n.
Proof.
  induction n as [|n IH]; [rewrite hd_zsum_0; lia|].
  rewrite hd_zsum_S, IH, Nat2Z.inj_succ. lia.
Qed.

Lemma hd_zsum_scale c f n : zsum (fun i => c * f i) n = c * zsum f n.
Proof.
  induction n as [|n IH]; [rewrite !hd_zsum_0; lia|].
  rewrite !hd_zsum_S, IH. lia.
Qed.

Lemma hd_pi_zsum t f g n :
  (forall i, (i < n)%nat -> pi_t t (f i) <= g i) ->
  pi_t t (zsum f n) <= zsum g n.
Proof.
  induction n as [|n IH]; intros H.
  - rewrite !hd_zsum_0. unfold pi_t. destruct (t <=? 0); [lia|].
    rewrite Zmod_0_l. cbn [ones]. lia.
  - rewrite !hd_zsum_S. pose proof (count_pi_add t (zsum f n) (f n)).
    pose proof (H n (Nat.lt_succ_diag_r n)).
    assert (pi_t t (zsum f n) <= zsum g n) by (apply IH; intros i Hi; apply H; lia).
    lia.
Qed.

Definition hd_lo (L a : Z) : Z := (a * 10000 + 1024) * L / 5120000 + 1.
Definition hd_hi (L b : Z) : Z := (b * 10000 - 1024) * L / 5120000.

Lemma hd_lo_spec L a :
  (a * 10000 + 1024) * L < 5120000 * hd_lo L a <= (a * 10000 + 1024) * L + 5120000.
Proof. unfold hd_lo. hd_dlia. Qed.

Lemma hd_hi_spec L b :
  (b * 10000 - 1024) * L - 5120000 < 5120000 * hd_hi L b <= (b * 10000 - 1024) * L.
Proof. unfold hd_hi. hd_dlia. Qed.

Lemma hd_Fc_mono s n x y : 0 <= s + x -> x <= y -> Fc s n x <= Fc s n y.
Proof. intros H H'. unfold Fc. apply hd_pi_mono; lia. Qed.

Lemma hd_Fc_block s n x y :
  0 <= s + x -> x <= y ->
  (forall k, x <= k < y -> Z.testbit (Gv s n) (s + k) = true) ->
  Fc s n x + (y - x) <= Fc s n y.
Proof.
  intros H H' Hb. unfold Fc.
  pose proof (hd_pi_block (x + s) (y + s) (Gv s n) ltac:(lia) ltac:(lia)) as G.
  replace (y + s - (x + s)) with (y - x) in G by lia. apply G.
  intros k Hk. replace k with (s + (k - s)) by lia. apply Hb. lia.
Qed.

Lemma hd_chain s n L a b v w y :
  ones_between s n L a b -> v <= Fc s n w -> 0 <= s + w ->
  w <= hd_lo L a -> hd_lo L a <= y -> y <= hd_hi L b ->
  v + (y - hd_lo L a) <= Fc s n y.
Proof.
  intros Hb Hv Hw H1 H2 H3.
  pose proof (hd_Fc_mono s n w (hd_lo L a) Hw H1).
  assert (G : Fc s n (hd_lo L a) + (y - hd_lo L a) <= Fc s n y).
  { apply hd_Fc_block; [lia|exact H2|]. intros k Hk. apply Hb.
    - pose proof (hd_lo_spec L a). lia.
    - pose proof (hd_hi_spec L b). lia. }
  lia.
Qed.

Lemma hd_tab :
  tL 0 = 512 /\ tA 0 = 1152 /\ tC 0 = 1920 /\ tL 1 = 2432 /\ tL 2 = 4352 /\
  tA 2 = 5472 /\ tC 2 = 9120 /\ tA 3 = 9792 /\ tL 3 = 13472 /\ tC 3 = 16320 /\
  tL 4 = 29792 /\ tL 5 = 80312 /\ tL 6 = 192032.
Proof. repeat split; vm_compute; reflexivity. Qed.

Lemma hd_S_origin t z : S_run t z -> origin_pt t.
Proof. intros H. apply H. Qed.

Lemma hd_S_le t z z' : S_run t z -> (z' <= z)%nat -> S_run t z'.
Proof.
  intros (Ho & H) Hz. split; [exact Ho|]. intros k Hk. apply H. lia.
Qed.

Lemma hd_S_0 t : origin_pt t -> S_run t 0.
Proof. intros H. split; [exact H|]. intros k Hk. lia. Qed.

Lemma hd_S_snoc t z :
  S_run t z -> reading (t + z) <> None -> is_main (t + z) ->
  st_h (rd (t + z)) = mark_S -> S_run t (S z).
Proof.
  intros (Ho & H) H1 H2 H3. split; [exact Ho|]. intros k Hk.
  destruct (Nat.eq_dec k z) as [->|Hne]; [hd_conj; assumption|].
  apply H. lia.
Qed.

Lemma hd_S_next t z :
  S_run t (S z) -> bounded (t + z + 2) -> next_main (t + z) (S (t + z)).
Proof.
  intros (_ & H) Hb.
  destruct (H z (Nat.lt_succ_diag_r z)) as (_ & Hm & Hs).
  assert (Hb' : bounded (S (S (t + z)))).
  { apply (hd_bounded_le _ _ Hb). lia. }
  destruct (len_next_main _ Hb' Hm) as (i' & Hn).
  assert (Hle : (i' <= S (S (t + z)))%nat).
  { destruct Hn as (_ & _ & _ & [->|(-> & _)]); lia. }
  pose proof (high_next_S _ _ (hd_bounded_le _ _ Hb' Hle) Hn Hs) as (E & _).
  rewrite <- E. exact Hn.
Qed.

Lemma hd_round_snd j :
  reading j <> None -> is_main j -> snd (round_info j) = st_h (rd j).
Proof.
  intros _ Hm. destruct j as [|k]; [reflexivity|].
  cbn [round_info]. unfold is_main in Hm. rewrite Hm. reflexivity.
Qed.

Lemma hd_zc_S j :
  reading (S j) <> None -> is_main j -> is_main (S j) ->
  zc (S j) = match st_h (rd j) with mark_S => S (zc j) | _ => O end.
Proof.
  intros H Hj HSj. unfold zc. cbn [round_info]. unfold is_main in HSj.
  rewrite HSj. cbn [fst].
  rewrite hd_round_snd; [reflexivity| |exact Hj].
  apply (hd_some_le _ _ H). lia.
Qed.

Lemma hd_zc_SS k :
  reading (S (S k)) <> None -> is_main k -> st_aux (rd (S k)) = true ->
  is_main (S (S k)) -> st_h (rd k) = mark_blank -> zc (S (S k)) = O.
Proof.
  intros H Hk Ha Hm Hb.
  assert (E : round_info (S k) = round_info k).
  { cbn [round_info]. rewrite Ha. reflexivity. }
  unfold zc. change (round_info (S (S k))) with
    (let p := round_info (S k) in
     if st_aux (rd (S (S k))) then p
     else (match snd p with mark_S => S (fst p) | _ => O end, st_h (rd (S (S k))))).
  cbv zeta. unfold is_main in Hm. rewrite Hm, E. cbn [fst].
  rewrite hd_round_snd, Hb; [reflexivity| |exact Hk].
  apply (hd_some_le _ _ H). lia.
Qed.

Lemma hd_group m :
  reading m <> None -> is_main m ->
  exists t0, m = (t0 + zc m)%nat /\ S_run t0 (zc m).
Proof.
  induction m as [m IH] using (well_founded_induction lt_wf). intros H Hm.
  destruct m as [|j].
  { exists O. split; [reflexivity|]. apply hd_S_0.
    split; [exact H|split; [exact Hm|reflexivity]]. }
  assert (Hj : reading j <> None) by (apply (hd_some_le _ _ H); lia).
  destruct (st_aux (rd j)) eqn:Ha.
  - destruct (hd_aux j Hj Ha) as (k & Ek & Hb & Hk & _). subst j.
    assert (E : zc (S (S k)) = O) by (apply hd_zc_SS; assumption).
    rewrite E. exists (S (S k)). split; [lia|]. apply hd_S_0.
    split; [assumption|split; assumption].
  - assert (Hjm : is_main j) by exact Ha.
    pose proof (hd_zc_S j H Hjm Hm) as E.
    destruct (st_h (rd j)) eqn:Hh.
    + rewrite E. exists (S j). split; [lia|]. apply hd_S_0.
      split; [assumption|split; assumption].
    + destruct (IH j (Nat.lt_succ_diag_r j) Hj Hjm) as (t0 & Et & HS).
      rewrite E. exists t0. split; [lia|].
      apply hd_S_snoc; [exact HS| | |]; rewrite <- Et; assumption.
    + rewrite E. exists (S j). split; [lia|]. apply hd_S_0.
      split; [assumption|split; assumption].
Qed.

Lemma hd_prev_origin t :
  origin_pt t -> t <> O ->
  exists p, (p < t)%nat /\ next_main p t /\ st_h (rd p) = mark_blank.
Proof.
  intros (H & Hm & Hz) Ht. destruct t as [|j]; [congruence|].
  assert (Hj : reading j <> None) by (apply (hd_some_le _ _ H); lia).
  destruct (st_aux (rd j)) eqn:Ha.
  - destruct (hd_aux j Hj Ha) as (k & Ek & Hb & Hk & _). subst j.
    exists k. split; [lia|]. split; [|exact Hb].
    split; [assumption|split; [assumption|split; [assumption|]]].
    right. split; [reflexivity|exact Ha].
  - assert (Hjm : is_main j) by exact Ha.
    pose proof (hd_zc_S j H Hjm Hm) as E.
    exists j. split; [lia|]. split.
    + split; [assumption|split; [assumption|split; [assumption|]]].
      left. reflexivity.
    + destruct (hd_main_mark j Hj Hjm) as [Hs|Hs]; [|exact Hs].
      rewrite Hs in E. congruence.
Qed.

Lemma hd_in_shift sg e k l :
  In (sg, e) (shift_terms k l) -> exists e0, e = e0 + k /\ In (sg, e0) l.
Proof.
  unfold shift_terms. intros H. apply in_map_iff in H.
  destruct H as ([b x] & E & Hin). cbn [fst snd] in E. injection E as <- <-.
  exists x. split; [reflexivity|exact Hin].
Qed.

Lemma hd_pos_terms sg s e p k :
  0 <= k -> In (s, e) (pos_terms sg p k) -> k <= e /\ 2 ^ (e - k) <= Z.pos p.
Proof.
  revert k. induction p as [p IH|p IH|]; intros k Hk H; cbn [pos_terms] in H.
  - destruct H as [H|H].
    + injection H as <- <-. rewrite Z.sub_diag. change (2 ^ 0) with 1. lia.
    + destruct (IH (k + 1) ltac:(lia) H) as (H1 & H2). split; [lia|].
      replace (e - k) with (Z.succ (e - (k + 1))) by lia.
      rewrite Z.pow_succ_r by lia. lia.
  - destruct (IH (k + 1) ltac:(lia) H) as (H1 & H2). split; [lia|].
    replace (e - k) with (Z.succ (e - (k + 1))) by lia.
    rewrite Z.pow_succ_r by lia. lia.
  - destruct H as [H|[]]. injection H as <- <-. rewrite Z.sub_diag.
    change (2 ^ 0) with 1. lia.
Qed.

Lemma hd_bin_terms sg s e m N :
  0 <= N -> Z.abs m < 2 ^ N -> In (s, e) (bin_terms sg m) -> 0 <= e < N.
Proof.
  intros HN Hm H.
  assert (G : 0 <= e /\ 2 ^ e <= Z.abs m).
  { destruct m as [|p|p]; cbn [bin_terms] in H; [destruct H| |];
      destruct (hd_pos_terms _ _ _ _ _ (Z.le_refl 0) H) as (H1 & H2);
      rewrite Z.sub_0_r in H2; split; assumption. }
  destruct G as (H1 & H2). split; [exact H1|].
  apply (Z.pow_lt_mono_r_iff 2); lia.
Qed.

Lemma hd_low s l sg e :
  reading (S l) <> None -> Z.of_nat l + 2 <= s -> In (sg, e) (low_terms s l) ->
  e < s + bpos l \/ e <= s + cpos (S l) + 2.
Proof.
  intros H Hs Hin. unfold low_terms in Hin. apply in_app_or in Hin.
  assert (Hl : reading l <> None) by (apply (hd_some_le _ _ H); lia).
  pose proof (hd_cpos_low l Hl). destruct (hd_cstep l H) as (_ & Hr & _).
  assert (HN : 0 <= s + bpos l) by (unfold bpos; lia).
  destruct Hin as [Hin|Hin].
  - left.
    assert (Hp : 0 < 2 ^ (s + bpos l)) by (apply Z.pow_pos_nonneg; lia).
    pose proof (Z.mod_pos_bound (Zs s l) _ Hp).
    apply (hd_bin_terms _ _ _ _ _ HN) in Hin; [lia|lia].
  - right. apply hd_in_shift in Hin. destruct Hin as (e0 & -> & Hin).
    pose proof (coord_12 _ _ (hd_next l H)) as Hd. fold (dlt l) in Hd.
    pose proof (hd_st_j (rd (S l))) as Hj.
    assert (Hp : 2 ^ st_j (rd (S l)) <= 2 ^ 2) by (apply Z.pow_le_mono_r; lia).
    change (2 ^ 2) with 4 in Hp.
    apply (hd_bin_terms _ _ _ _ 3) in Hin; [lia|lia|].
    change (2 ^ 3) with 8. lia.
Qed.

Lemma hd_v_terms base sg e l : forall c,
  In (sg, e) (v_terms base c l) ->
  exists pre g post, l = pre ++ g :: post /\
    let P := base + 3 * seg_len (g :: post) / 2 in
    (sg = true /\ (e = P \/ e = P + 1)) \/ (sg = false /\ e = P + seg_k g + 2).
Proof.
  induction l as [|g t IH]; intros c H; cbn [v_terms] in H; [destruct H|].
  cbv zeta in H.
  assert (Here : forall (Q : Prop),
     (Q = ((sg, e) = (false, base + 3 * seg_len (g :: t) / 2 + seg_k g + 2) \/
          (sg, e) = (true, base + 3 * seg_len (g :: t) / 2) \/
          (sg, e) = (true, base + 3 * seg_len (g :: t) / 2 + 1))) -> Q ->
     exists pre g' post, g :: t = pre ++ g' :: post /\
      let P := base + 3 * seg_len (g' :: post) / 2 in
      (sg = true /\ (e = P \/ e = P + 1)) \/
      (sg = false /\ e = P + seg_k g' + 2)).
  { intros Q -> [E|[E|E]]; injection E as -> ->; exists [], g, t;
      (split; [reflexivity|]); cbv zeta.
    - right. split; reflexivity.
    - left. split; [reflexivity|left; reflexivity].
    - left. split; [reflexivity|right; reflexivity]. }
  destruct H as [H|H].
  { apply (Here _ eq_refl). left. symmetry. exact H. }
  apply in_app_or in H. destruct H as [H|H].
  - apply (Here _ eq_refl). right.
    destruct (c =? 3); cbn [In] in H.
    + destruct H as [H|[H|[]]]; [left|right]; symmetry; exact H.
    + destruct H as [H|[]]. left. symmetry. exact H.
  - destruct (IH 1 H) as (pre & g' & post & E & G).
    exists (g :: pre), g', post. split; [rewrite E; reflexivity|exact G].
Qed.

Lemma hd_seg_in pre g post :
  Forall (fun s : segment => 2 <= fst s) (pre ++ g :: post) ->
  2 <= fst g <= seg_len (g :: post).
Proof.
  intros H. apply Forall_app in H. destruct H as (_ & H).
  inversion H as [|x y Hx Hy]. subst.
  pose proof (hd_seg_len _ Hy). destruct g as [d q]. cbn [seg_len fst] in *. lia.
Qed.

Lemma hd_vterm s l sg e :
  reading (S l) <> None -> In (sg, e) (vterms_at s l) ->
  exists V g,
    2 <= V /\ Z.even V = true /\ V <= rlen l /\ 0 <= seg_k g <= V /\
    (st_aux (rd l) = false -> Z.testbit (st_x (rd l)) (rlen l - V - 2) = true) /\
    (st_aux (rd l) = true -> V < rlen l ->
       Z.testbit (st_x (rd l)) (rlen l - V - 2) = true) /\
    ((sg = true /\ (e = s + bpos l - 1 + 3 * V / 2 \/
                    e = s + bpos l - 1 + 3 * V / 2 + 1)) \/
     (sg = false /\ e = s + bpos l - 1 + 3 * V / 2 + seg_k g + 2)).
Proof.
  intros H Hin. unfold vterms_at in Hin.
  destruct (hd_v_terms _ _ _ _ _ Hin) as (pre & g & post & E & G).
  assert (E' : exists pre', read_segs (rd l) = pre' ++ g :: post /\
                 (st_aux (rd l) = false -> pre' <> [])).
  { unfold vsegs in E. destruct (st_aux (rd l)).
    - exists pre. split; [exact E|discriminate].
    - destruct (read_segs (rd l)) as [|h t] eqn:Er; cbn [tl] in E.
      + destruct pre; discriminate.
      + exists (h :: pre). split; [rewrite E; reflexivity|discriminate]. }
  destruct E' as (pre' & E' & Hne).
  destruct (hd_cstep l H) as (Hr & _).
  destruct (coord_14 _ _ pre' g post (rlen l) (hd_next l H) Hr E' Hne)
    as (H1 & H2 & H3 & H4 & H5).
  pose proof (hd_segs (rd l)) as F. rewrite E' in F.
  apply hd_seg_in in F.
  exists (seg_len (g :: post)), g.
  split; [exact H1|]. split; [exact H2|]. split; [lia|].
  split.
  { unfold seg_k. destruct (snd g); lia. }
  split.
  { intros Ha. apply H5. apply Hne, Ha. }
  split.
  { intros Ha Hlt. apply H5. intros Ep. destruct (H4 Ep) as (_ & Es). lia. }
  exact G.
Qed.

Lemma hd_dec_pos (l : list term) x y :
  (forall e, In (true, e) l -> e < x \/ y < e) \/
  (exists e, In (true, e) l /\ x <= e <= y).
Proof.
  induction l as [|[b v] t IH].
  - left. intros e [].
  - destruct IH as [IH|(e & He & Hb)].
    2:{ right. exists e. split; [right; exact He|exact Hb]. }
    destruct b.
    + destruct (Z_lt_le_dec v x) as [Hv|Hv].
      * left. intros e [E|E]; [injection E as <-; left; exact Hv|apply IH, E].
      * destruct (Z_lt_le_dec y v) as [Hw|Hw].
        { left. intros e [E|E]; [injection E as <-; right; exact Hw|apply IH, E]. }
        right. exists v. split; [left; reflexivity|lia].
    + left. intros e [E|E]; [discriminate|apply IH, E].
Qed.

Lemma hd_W_cases s n i l0 sg e :
  In (sg, e) (W_terms s n i l0) ->
  In (sg, e) (G_terms s n l0) \/
  exists l, (l < i)%nat /\
    (In (sg, e) (low_terms s l) \/ In (sg, e) (vterms_at s l)).
Proof.
  unfold W_terms. intros H. apply in_app_or in H. destruct H as [H|H].
  - left. exact H.
  - right. apply in_flat_map in H. destruct H as (l & Hl & H).
    apply in_seq in Hl. exists l. split; [lia|]. unfold step_terms in H.
    apply in_app_or in H. exact H.
Qed.

Lemma hd_W_head s n i l0 t sg e :
  (t < n)%nat -> In (sg, e) (head_terms s t) -> In (sg, e) (W_terms s n i l0).
Proof.
  intros Ht H. unfold W_terms, G_terms. apply in_or_app. left.
  apply in_or_app. right. apply in_flat_map. exists t. split.
  - apply in_seq. lia.
  - unfold high_terms. apply in_or_app. right. exact H.
Qed.

Lemma hd_x0 : exists l0, x0_rep l0.
Proof.
  destruct hd_reading0 as (H & _).
  destruct (init_x0_terms (rd 0) (hd_rd 0 H)) as (l & Hl).
  exists l. exact Hl.
Qed.

Lemma hd_few i d :
  bounded i -> (1 <= i)%nat -> 0 <= d ->
  (forall r, st_r (rd i) = Some r -> d <= r) ->
  ones (xz i mod 2 ^ d) <= 1020 * 2 ^ Z.max 0 (Z.of_nat i - 100) - 18.
Proof.
  intros Hb Hi Hd Hr.
  assert (Hok : start_ok (rd i) = true).
  { destruct i as [|j]; [lia|]. apply hd_ok, (len_real _ Hb). }
  assert (HP : 0 < 2 ^ Z.max 0 (Z.of_nat i - 100))
    by (apply Z.pow_pos_nonneg; lia).
  pose proof (count_omega_x i Hb) as Ho.
  unfold xz in *.
  destruct (st_r (rd i)) as [r|] eqn:Er.
  - specialize (Hr r eq_refl).
    destruct (count_51_read _ _ _ Hok Er Ho) as (H1 & _).
    assert (G : pi_t d (st_x (rd i)) <= pi_t r (st_x (rd i)))
      by (apply hd_pi_mono; assumption).
    rewrite !hd_pi in G by lia. lia.
  - pose proof (count_51_prefix _ _ d Hok Er Ho Hd). lia.
Qed.

Lemma hd_iso s i l0 v h :
  bounded i -> (100 <= i)%nat -> Z.of_nat i + 2 <= s -> x0_rep l0 ->
  In (false, v) (W_terms s i i l0) ->
  (forall e, In (true, e) (W_terms s i i l0) -> e < v - h \/ v + h < e) ->
  10 * Bn i < h -> s + cpos i <= v + h ->
  reaches i (v + h - s) -> False.
Proof.
  intros Hb Hi Hs Hx Hin Hiso Hh Hlo Hr.
  destruct (count_W_sum s i i l0 Hb (le_n i) Hs Hx) as (Hok & Hsum).
  pose proof (count_W_length s i i l0 Hb (le_n i) Hs Hx) as Hlen.
  pose proof (count_neg_isolated _ (Bn i) v h (Z.lt_le_incl _ _ Hlen) Hok Hin Hiso Hh)
    as Hc.
  rewrite Hsum in Hc.
  replace (Wv s i i) with (2 ^ (s + cpos i) * xz i) in Hc
    by (unfold Wv, Zs, xz; lia).
  pose proof (hd_pi_nonneg v (2 ^ (s + cpos i) * xz i)) as Hv.
  assert (Hrd : reading i <> None) by (apply len_real, Hb).
  pose proof (hd_cpos_low i Hrd) as Hc0.
  set (d := v + h - (s + cpos i)).
  assert (Hd : 0 <= d) by (unfold d; lia).
  replace (v + h) with (s + cpos i + d) in Hc at 1 by (unfold d; lia).
  rewrite hd_pi_shift in Hc by lia.
  assert (Hfew : ones (xz i mod 2 ^ d)
                 <= 1020 * 2 ^ Z.max 0 (Z.of_nat i - 100) - 18).
  { apply hd_few; [exact Hb|lia|exact Hd|].
    intros r Er. unfold reaches in Hr. specialize (Hr (cpos i + r)).
    rewrite (hd_pos_b i Hrd), Er in Hr. specialize (Hr eq_refl).
    unfold d. lia. }
  assert (HP : 0 < 2 ^ Z.max 0 (Z.of_nat i - 100))
    by (apply Z.pow_pos_nonneg; lia).
  unfold Bn in *. lia.
Qed.

Lemma hd_reaches_le i t t' : reaches i t -> t' <= t -> reaches i t'.
Proof. intros H H' b E. specialize (H b E). lia. Qed.

Lemma hd_Bn n : 0 < Bn n.
Proof.
  unfold Bn. apply Z.mul_pos_pos; [lia|]. apply Z.pow_pos_nonneg; lia.
Qed.

Lemma hd_read_F t i num den v :
  origin_pt t -> (t <= i)%nat -> (i <= t + 106)%nat -> bounded i -> 0 < den ->
  (forall s, Z.of_nat i + 2 <= s -> v * Lz t < 100 * Fc s i (num * Lz t / den)) ->
  100 * cpos i <= (v - 1) * Lz t -> stops i num den (Lz t).
Proof.
  intros Ht Hti Hi Hb Hden HF Hc. apply hd_stops; [exact Hden|]. intros R.
  set (s := Z.of_nat i + 2).
  pose proof (count_24 s i i _ Hb (le_n i) (Z.le_refl _) R) as H24.
  specialize (HF s (Z.le_refl _)).
  pose proof (high_29 t i Ht Hti Hi Hb). pose proof (hd_Bn i). lia.
Qed.

Lemma hd_F_base s n t :
  origin_pt t -> (t <= n)%nat -> bounded n -> Z.of_nat n + 2 <= s ->
  Lz t < 4 * Fc s n (9999 * Lz t / 10000) /\ 10 ^ 30 < Lz t.
Proof.
  intros Ho Hn Hb Hs. split; [apply high_30; assumption|].
  apply hd_Lpos; [exact (hd_bounded_le _ _ Hb Hn)|apply Ho].
Qed.

Ltac hd_fl L :=
  repeat match goal with
  | _ : context [hd_lo L ?a] |- _ =>
    let x := fresh "lo" in
    pose proof (hd_lo_spec L a); set (x := hd_lo L a) in *; clearbody x
  | |- context [hd_lo L ?a] =>
    let x := fresh "lo" in
    pose proof (hd_lo_spec L a); set (x := hd_lo L a) in *; clearbody x
  | _ : context [hd_hi L ?b] |- _ =>
    let x := fresh "hi" in
    pose proof (hd_hi_spec L b); set (x := hd_hi L b) in *; clearbody x
  | |- context [hd_hi L ?b] =>
    let x := fresh "hi" in
    pose proof (hd_hi_spec L b); set (x := hd_hi L b) in *; clearbody x
  end;
  hd_dlia.

Ltac hd_add L R a b y H w :=
  let G := fresh "G" in
  match type of H with
  | ?v <= Fc ?s ?n w =>
    assert (G : v + (y - hd_lo L a) <= Fc s n y);
    [apply (hd_chain s n L a b v w y R H); hd_fl L|clear H; rename G into H]
  end.

Lemma head_F_224 s n t :
  S_run t 1 -> (t + 100 <= n)%nat -> bounded n -> Z.of_nat n + 2 <= s ->
  148 * Lz t < 100 * Fc s n (224 * Lz t / 100).
Proof.
  intros HS Hn Hb Hs. pose proof (hd_S_origin _ _ HS) as Ho.
  destruct (hd_F_base s n t Ho ltac:(lia) Hb Hs) as (H0 & HL).
  destruct hd_tab as (T0 & A0 & C0 & T1 & T2 & A2 & C2 & A3 & T3 & C3 & T4 & T5 & T6).
  pose proof (high_run_1 s n t (hd_S_le t _ 1 HS ltac:(lia)) ltac:(lia) Hb Hs) as R1.
  rewrite T0, A0 in R1.
  set (L := Lz t) in *.
  set (x0 := 9999 * L / 10000) in *.
  pose proof (Z.le_refl (Fc s n x0)) as G.
  hd_add L R1 512 1152 (224 * L / 100) G x0.
  assert (Hx0 : x0 = 9999 * L / 10000) by reflexivity. clearbody x0.
  hd_fl L.
Qed.

Lemma head_F_48 s n t :
  S_run t 1 -> (t + 100 <= n)%nat -> bounded n -> Z.of_nat n + 2 <= s ->
  249 * Lz t < 100 * Fc s n (48 * Lz t / 10).
Proof.
  intros HS Hn Hb Hs. pose proof (hd_S_origin _ _ HS) as Ho.
  destruct (hd_F_base s n t Ho ltac:(lia) Hb Hs) as (H0 & HL).
  destruct hd_tab as (T0 & A0 & C0 & T1 & T2 & A2 & C2 & A3 & T3 & C3 & T4 & T5 & T6).
  pose proof (high_run_1 s n t (hd_S_le t _ 1 HS ltac:(lia)) ltac:(lia) Hb Hs) as R1.
  rewrite T0, A0 in R1.
  pose proof (high_run_2 s n t Ho ltac:(lia) Hb Hs) as R2.
  rewrite C0, T1 in R2.
  set (L := Lz t) in *.
  set (x0 := 9999 * L / 10000) in *.
  pose proof (Z.le_refl (Fc s n x0)) as G.
  hd_add L R1 512 1152 (hd_hi L 1152) G x0.
  hd_add L R2 1920 2432 (hd_hi L 2432) G (hd_hi L 1152).
  assert (M : Fc s n (hd_hi L 2432) <= Fc s n (48 * L / 10)).
  { apply hd_Fc_mono; hd_fl L. }
  assert (Hx0 : x0 = 9999 * L / 10000) by reflexivity. clearbody x0.
  hd_fl L.
Qed.

Lemma head_F_725 s n t :
  S_run t 2 -> (t + 100 <= n)%nat -> bounded n -> Z.of_nat n + 2 <= s ->
  499 * Lz t < 100 * Fc s n (725 * Lz t / 100).
Proof.
  intros HS Hn Hb Hs. pose proof (hd_S_origin _ _ HS) as Ho.
  destruct (hd_F_base s n t Ho ltac:(lia) Hb Hs) as (H0 & HL).
  destruct hd_tab as (T0 & A0 & C0 & T1 & T2 & A2 & C2 & A3 & T3 & C3 & T4 & T5 & T6).
  pose proof (high_run_1 s n t (hd_S_le t _ 1 HS ltac:(lia)) ltac:(lia) Hb Hs) as R1.
  rewrite T0, A0 in R1.
  pose proof (high_run_2 s n t Ho ltac:(lia) Hb Hs) as R2.
  rewrite C0, T1 in R2.
  pose proof (high_run_3 s n t (hd_S_le t _ 2 HS ltac:(lia)) ltac:(lia) Hb Hs) as R3.
  rewrite T1, T2 in R3.
  set (L := Lz t) in *.
  set (x0 := 9999 * L / 10000) in *.
  pose proof (Z.le_refl (Fc s n x0)) as G.
  hd_add L R1 512 1152 (hd_hi L 1152) G x0.
  hd_add L R2 1920 2432 (hd_hi L 2432) G (hd_hi L 1152).
  hd_add L R3 2432 4352 (725 * L / 100) G (hd_hi L 2432).
  assert (Hx0 : x0 = 9999 * L / 10000) by reflexivity. clearbody x0.
  hd_fl L.
Qed.

Lemma head_F_99 s n t :
  S_run t 3 -> (t + 100 <= n)%nat -> bounded n -> Z.of_nat n + 2 <= s ->
  764 * Lz t < 100 * Fc s n (99 * Lz t / 10).
Proof.
  intros HS Hn Hb Hs. pose proof (hd_S_origin _ _ HS) as Ho.
  destruct (hd_F_base s n t Ho ltac:(lia) Hb Hs) as (H0 & HL).
  destruct hd_tab as (T0 & A0 & C0 & T1 & T2 & A2 & C2 & A3 & T3 & C3 & T4 & T5 & T6).
  pose proof (high_run_1 s n t (hd_S_le t _ 1 HS ltac:(lia)) ltac:(lia) Hb Hs) as R1.
  rewrite T0, A0 in R1.
  pose proof (high_run_2 s n t Ho ltac:(lia) Hb Hs) as R2.
  rewrite C0, T1 in R2.
  pose proof (high_run_3 s n t (hd_S_le t _ 2 HS ltac:(lia)) ltac:(lia) Hb Hs) as R3.
  rewrite T1, T2 in R3.
  pose proof (high_run_4 s n t (hd_S_le t _ 3 HS ltac:(lia)) ltac:(lia) Hb Hs) as R4.
  rewrite T2, A2 in R4.
  set (L := Lz t) in *.
  set (x0 := 9999 * L / 10000) in *.
  pose proof (Z.le_refl (Fc s n x0)) as G.
  hd_add L R1 512 1152 (hd_hi L 1152) G x0.
  hd_add L R2 1920 2432 (hd_hi L 2432) G (hd_hi L 1152).
  hd_add L R3 2432 4352 (hd_hi L 4352) G (hd_hi L 2432).
  hd_add L R4 4352 5472 (99 * L / 10) G (hd_hi L 4352).
  assert (Hx0 : x0 = 9999 * L / 10000) by reflexivity. clearbody x0.
  hd_fl L.
Qed.

Lemma head_F_28 s n t :
  S_run t 4 -> (t + 100 <= n)%nat -> bounded n -> Z.of_nat n + 2 <= s ->
  1142 * Lz t < 100 * Fc s n (28 * Lz t).
Proof.
  intros HS Hn Hb Hs. pose proof (hd_S_origin _ _ HS) as Ho.
  destruct (hd_F_base s n t Ho ltac:(lia) Hb Hs) as (H0 & HL).
  destruct hd_tab as (T0 & A0 & C0 & T1 & T2 & A2 & C2 & A3 & T3 & C3 & T4 & T5 & T6).
  pose proof (high_run_1 s n t (hd_S_le t _ 1 HS ltac:(lia)) ltac:(lia) Hb Hs) as R1.
  rewrite T0, A0 in R1.
  pose proof (high_run_2 s n t Ho ltac:(lia) Hb Hs) as R2.
  rewrite C0, T1 in R2.
  pose proof (high_run_3 s n t (hd_S_le t _ 2 HS ltac:(lia)) ltac:(lia) Hb Hs) as R3.
  rewrite T1, T2 in R3.
  pose proof (high_run_4 s n t (hd_S_le t _ 3 HS ltac:(lia)) ltac:(lia) Hb Hs) as R4.
  rewrite T2, A2 in R4.
  pose proof (high_run_5 s n t (hd_S_le t _ 3 HS ltac:(lia)) ltac:(lia) Hb Hs) as R5.
  rewrite C2, A3 in R5.
  pose proof (high_run_6 s n t (hd_S_le t _ 4 HS ltac:(lia)) ltac:(lia) Hb Hs) as R6.
  rewrite T3, C3 in R6.
  set (L := Lz t) in *.
  set (x0 := 9999 * L / 10000) in *.
  pose proof (Z.le_refl (Fc s n x0)) as G.
  hd_add L R1 512 1152 (hd_hi L 1152) G x0.
  hd_add L R2 1920 2432 (hd_hi L 2432) G (hd_hi L 1152).
  hd_add L R3 2432 4352 (hd_hi L 4352) G (hd_hi L 2432).
  hd_add L R4 4352 5472 (hd_hi L 5472) G (hd_hi L 4352).
  hd_add L R5 9120 9792 (hd_hi L 9792) G (hd_hi L 5472).
  hd_add L R6 13472 16320 (28 * L) G (hd_hi L 9792).
  assert (Hx0 : x0 = 9999 * L / 10000) by reflexivity. clearbody x0.
  hd_fl L.
Qed.

Lemma head_F_46 s n t :
  S_run t 5 -> (t + 100 <= n)%nat -> bounded n -> Z.of_nat n + 2 <= s ->
  2942 * Lz t < 100 * Fc s n (46 * Lz t).
Proof.
  intros HS Hn Hb Hs. pose proof (hd_S_origin _ _ HS) as Ho.
  destruct (hd_F_base s n t Ho ltac:(lia) Hb Hs) as (H0 & HL).
  destruct hd_tab as (T0 & A0 & C0 & T1 & T2 & A2 & C2 & A3 & T3 & C3 & T4 & T5 & T6).
  pose proof (high_run_1 s n t (hd_S_le t _ 1 HS ltac:(lia)) ltac:(lia) Hb Hs) as R1.
  rewrite T0, A0 in R1.
  pose proof (high_run_2 s n t Ho ltac:(lia) Hb Hs) as R2.
  rewrite C0, T1 in R2.
  pose proof (high_run_3 s n t (hd_S_le t _ 2 HS ltac:(lia)) ltac:(lia) Hb Hs) as R3.
  rewrite T1, T2 in R3.
  pose proof (high_run_4 s n t (hd_S_le t _ 3 HS ltac:(lia)) ltac:(lia) Hb Hs) as R4.
  rewrite T2, A2 in R4.
  pose proof (high_run_5 s n t (hd_S_le t _ 3 HS ltac:(lia)) ltac:(lia) Hb Hs) as R5.
  rewrite C2, A3 in R5.
  pose proof (high_run_6 s n t (hd_S_le t _ 4 HS ltac:(lia)) ltac:(lia) Hb Hs) as R6.
  rewrite T3, C3 in R6.
  pose proof (high_run_7 s n t (hd_S_le t _ 4 HS ltac:(lia)) ltac:(lia) Hb Hs) as R7.
  rewrite C3, T4 in R7.
  set (L := Lz t) in *.
  set (x0 := 9999 * L / 10000) in *.
  pose proof (Z.le_refl (Fc s n x0)) as G.
  hd_add L R1 512 1152 (hd_hi L 1152) G x0.
  hd_add L R2 1920 2432 (hd_hi L 2432) G (hd_hi L 1152).
  hd_add L R3 2432 4352 (hd_hi L 4352) G (hd_hi L 2432).
  hd_add L R4 4352 5472 (hd_hi L 5472) G (hd_hi L 4352).
  hd_add L R5 9120 9792 (hd_hi L 9792) G (hd_hi L 5472).
  hd_add L R6 13472 16320 (hd_hi L 16320) G (hd_hi L 9792).
  hd_add L R7 16320 29792 (46 * L) G (hd_hi L 16320).
  assert (Hx0 : x0 = 9999 * L / 10000) by reflexivity. clearbody x0.
  hd_fl L.
Qed.

Lemma head_a1 t :
  S_run t 1 -> head33 t -> bounded (t + 100) -> stops (t + 100) 224 100 (Lz t).
Proof.
  intros HS H33 Hb. pose proof (hd_S_origin _ _ HS) as Ho.
  pose proof (hd_Lpos t (hd_bounded_le _ t Hb ltac:(lia)) (proj1 (proj2 Ho))).
  apply (hd_read_F t (t + 100) 224 100 148); try assumption; try lia.
  - intros s Hs. apply head_F_224; try assumption; lia.
  - unfold head33 in H33. lia.
Qed.

Lemma head_a2 t :
  S_run t 1 -> head33 t -> bounded (t + 101) -> stops (t + 101) 224 100 (Lz t).
Proof.
  intros HS H33 Hb. pose proof (hd_S_origin _ _ HS) as Ho.
  pose proof (hd_Lpos t (hd_bounded_le _ t Hb ltac:(lia)) (proj1 (proj2 Ho))) as HL.
  apply hd_stops; [lia|]. intros R.
  replace (t + 101)%nat with (S (t + 100)) in * by lia.
  set (s := Z.of_nat (S (t + 100)) + 2).
  pose proof (count_25 s (S (t + 100)) (t + 100) _ Hb (le_n _) (Z.le_refl _) R)
    as H25.
  pose proof (head_F_224 s (S (t + 100)) t HS ltac:(lia) Hb (Z.le_refl _)) as HF.
  pose proof (high_29 t (S (t + 100)) Ho ltac:(lia) ltac:(lia) Hb) as HB.
  unfold head33 in H33. hd_dlia.
Qed.

Lemma head_a3 t :
  S_run t 1 -> head33 t -> bounded (t + 102) -> stops (t + 102) 48 10 (Lz t).
Proof.
  intros HS H33 Hb. pose proof (hd_S_origin _ _ HS) as Ho.
  pose proof (hd_Lpos t (hd_bounded_le _ t Hb ltac:(lia)) (proj1 (proj2 Ho))) as HL.
  assert (Hc : 100 * cpos (S (t + 101)) < 224 * Lz t).
  { apply hd_stops_C; [lia|apply (hd_bounded_le _ _ Hb); lia|].
    apply head_a2; [exact HS|exact H33|apply (hd_bounded_le _ _ Hb); lia]. }
  replace (S (t + 101)) with (t + 102)%nat in Hc by lia.
  apply (hd_read_F t (t + 102) 48 10 249); try assumption; try lia.
  intros s Hs. apply head_F_48; try assumption; lia.
Qed.

Lemma head_a4 t :
  S_run t 2 -> head33 t -> bounded (t + 103) -> stops (t + 103) 725 100 (Lz t).
Proof.
  intros HS H33 Hb. pose proof (hd_S_origin _ _ HS) as Ho.
  pose proof (hd_Lpos t (hd_bounded_le _ t Hb ltac:(lia)) (proj1 (proj2 Ho))) as HL.
  assert (Hc : 10 * cpos (S (t + 102)) < 48 * Lz t).
  { apply hd_stops_C; [lia|apply (hd_bounded_le _ _ Hb); lia|].
    apply head_a3; [apply (hd_S_le _ _ _ HS); lia|exact H33|apply (hd_bounded_le _ _ Hb); lia]. }
  replace (S (t + 102)) with (t + 103)%nat in Hc by lia.
  apply (hd_read_F t (t + 103) 725 100 499); try assumption; try lia.
  intros s Hs. apply head_F_725; try assumption; lia.
Qed.

Lemma head_a5 t :
  S_run t 3 -> head33 t -> bounded (t + 104) -> stops (t + 104) 99 10 (Lz t).
Proof.
  intros HS H33 Hb. pose proof (hd_S_origin _ _ HS) as Ho.
  pose proof (hd_Lpos t (hd_bounded_le _ t Hb ltac:(lia)) (proj1 (proj2 Ho))) as HL.
  assert (Hc : 100 * cpos (S (t + 103)) < 725 * Lz t).
  { apply hd_stops_C; [lia|apply (hd_bounded_le _ _ Hb); lia|].
    apply head_a4; [apply (hd_S_le _ _ _ HS); lia|exact H33|apply (hd_bounded_le _ _ Hb); lia]. }
  replace (S (t + 103)) with (t + 104)%nat in Hc by lia.
  apply (hd_read_F t (t + 104) 99 10 764); try assumption; try lia.
  intros s Hs. apply head_F_99; try assumption; lia.
Qed.

Lemma head_a6 t :
  S_run t 4 -> head33 t -> bounded (t + 105) -> stops (t + 105) 28 1 (Lz t).
Proof.
  intros HS H33 Hb. pose proof (hd_S_origin _ _ HS) as Ho.
  pose proof (hd_Lpos t (hd_bounded_le _ t Hb ltac:(lia)) (proj1 (proj2 Ho))) as HL.
  assert (Hc : 10 * cpos (S (t + 104)) < 99 * Lz t).
  { apply hd_stops_C; [lia|apply (hd_bounded_le _ _ Hb); lia|].
    apply head_a5; [apply (hd_S_le _ _ _ HS); lia|exact H33|apply (hd_bounded_le _ _ Hb); lia]. }
  replace (S (t + 104)) with (t + 105)%nat in Hc by lia.
  assert (E : 28 * Lz t = 28 * Lz t / 1) by (rewrite Z.div_1_r; reflexivity).
  apply (hd_read_F t (t + 105) 28 1 1142); try assumption; try lia.
  intros s Hs. rewrite <- E. apply head_F_28; try assumption; lia.
Qed.

Lemma head_a7 t :
  S_run t 5 -> head33 t -> bounded (t + 106) -> stops (t + 106) 46 1 (Lz t).
Proof.
  intros HS H33 Hb. pose proof (hd_S_origin _ _ HS) as Ho.
  pose proof (hd_Lpos t (hd_bounded_le _ t Hb ltac:(lia)) (proj1 (proj2 Ho))) as HL.
  assert (Hc : 1 * cpos (S (t + 105)) < 28 * Lz t).
  { apply hd_stops_C; [lia|apply (hd_bounded_le _ _ Hb); lia|].
    apply head_a6; [apply (hd_S_le _ _ _ HS); lia|exact H33|apply (hd_bounded_le _ _ Hb); lia]. }
  replace (S (t + 105)) with (t + 106)%nat in Hc by lia.
  assert (E : 46 * Lz t = 46 * Lz t / 1) by (rewrite Z.div_1_r; reflexivity).
  apply (hd_read_F t (t + 106) 46 1 2942); try assumption; try lia.
  intros s Hs. rewrite <- E. apply head_F_46; try assumption; lia.
Qed.

Definition hd_B (j : nat) : Z :=
  match j with
  | 2%nat => 224 | 3%nat => 480 | 4%nat => 725 | 5%nat => 990
  | 6%nat => 2800 | _ => 4600
  end.

Lemma hd_C t m j :
  S_run t m -> (1 <= m)%nat -> (m <= 5)%nat -> (j = m + 1 \/ j = m + 2)%nat ->
  head33 t -> bounded (t + 100 + j) ->
  100 * cpos (t + 100 + j) <= hd_B j * Lz t.
Proof.
  intros HS H1 H5 Hj H33 Hb. pose proof (hd_S_origin _ _ HS) as Ho.
  pose proof (hd_Lpos t (hd_bounded_le _ t Hb ltac:(lia)) (proj1 (proj2 Ho))) as HL.
  assert (HS1 : S_run t 1) by (apply (hd_S_le _ _ _ HS); lia).
  assert (Hbb : forall k, (k <= j)%nat -> bounded (t + 100 + k)).
  { intros k Hk. apply (hd_bounded_le _ _ Hb). lia. }
  assert (Hstep : forall k num den, (k < j)%nat -> 0 < den ->
    stops (t + 100 + k) num den (Lz t) ->
    den * cpos (t + 100 + S k) < num * Lz t).
  { intros k num den Hk Hd Hs.
    replace (t + 100 + S k)%nat with (S (t + 100 + k)) by lia.
    apply hd_stops_C; [exact Hd| |exact Hs].
    apply (hd_bounded_le _ _ Hb). lia. }
  assert (Hj7 : (2 <= j <= 7)%nat) by lia.
  destruct j as [|[|[|[|[|[|[|[|j]]]]]]]]; try lia; cbn [hd_B].
  - pose proof (Hstep 1%nat 224 100 ltac:(lia) ltac:(lia)) as C.
    replace (t + 100 + 1)%nat with (t + 101)%nat in C by lia.
    specialize (C (head_a2 t HS1 H33 (hd_bounded_le _ (t + 101) Hb ltac:(lia)))).
    lia.
  - pose proof (Hstep 2%nat 48 10 ltac:(lia) ltac:(lia)) as C.
    replace (t + 100 + 2)%nat with (t + 102)%nat in C by lia.
    specialize (C (head_a3 t HS1 H33 (hd_bounded_le _ (t + 102) Hb ltac:(lia)))).
    lia.
  - pose proof (Hstep 3%nat 725 100 ltac:(lia) ltac:(lia)) as C.
    replace (t + 100 + 3)%nat with (t + 103)%nat in C by lia.
    assert (HS2 : S_run t 2) by (apply (hd_S_le _ _ _ HS); lia).
    specialize (C (head_a4 t HS2 H33 (hd_bounded_le _ (t + 103) Hb ltac:(lia)))).
    lia.
  - pose proof (Hstep 4%nat 99 10 ltac:(lia) ltac:(lia)) as C.
    replace (t + 100 + 4)%nat with (t + 104)%nat in C by lia.
    assert (HS3 : S_run t 3) by (apply (hd_S_le _ _ _ HS); lia).
    specialize (C (head_a5 t HS3 H33 (hd_bounded_le _ (t + 104) Hb ltac:(lia)))).
    lia.
  - pose proof (Hstep 5%nat 28 1 ltac:(lia) ltac:(lia)) as C.
    replace (t + 100 + 5)%nat with (t + 105)%nat in C by lia.
    assert (HS4 : S_run t 4) by (apply (hd_S_le _ _ _ HS); lia).
    specialize (C (head_a6 t HS4 H33 (hd_bounded_le _ (t + 105) Hb ltac:(lia)))).
    lia.
  - pose proof (Hstep 6%nat 46 1 ltac:(lia) ltac:(lia)) as C.
    replace (t + 100 + 6)%nat with (t + 106)%nat in C by lia.
    assert (HS5 : S_run t 5) by (apply (hd_S_le _ _ _ HS); lia).
    specialize (C (head_a7 t HS5 H33 (hd_bounded_le _ (t + 106) Hb ltac:(lia)))).
    lia.
Qed.

Lemma head_71_short t m i' :
  S_run t m -> (1 <= m)%nat -> (m <= 5)%nat ->
  st_h (rd (t + m)) = mark_blank -> next_main (t + m) i' ->
  head33 t -> bounded (i' + 100) -> head33 i'.
Proof.
  intros HS H1 H5 Hm Hn H33 Hb. pose proof (hd_S_origin _ _ HS) as Ho.
  pose proof (high_27_next t m i' HS H5 Hn (hd_bounded_le _ i' Hb ltac:(lia))) as HL'.
  assert (Hi : (i' = t + m + 1 \/ i' = t + m + 2)%nat).
  { destruct Hn as (_ & _ & _ & [E|(E & _)]); lia. }
  set (j := (i' - t)%nat).
  assert (Ej : (i' + 100 = t + 100 + j)%nat) by (unfold j; lia).
  assert (Hj : (j = m + 1 \/ j = m + 2)%nat) by (unfold j; lia).
  rewrite Ej in Hb.
  pose proof (hd_C t m j HS H1 H5 Hj H33 Hb) as C.
  pose proof (hd_Lpos t (hd_bounded_le _ t Hb ltac:(lia)) (proj1 (proj2 Ho))) as HL.
  unfold head33. rewrite Ej. clearbody j. clear Ej Hi Hb Hn.
  destruct hd_tab as (T0 & A0 & C0 & T1 & T2 & A2 & C2 & A3 & T3 & C3 & T4 & T5 & T6).
  assert (Hm5 : m = 1%nat \/ m = 2%nat \/ m = 3%nat \/ m = 4%nat \/ m = 5%nat)
    by lia.
  destruct Hm5 as [E|[E|[E|[E|E]]]]; subst m; destruct Hj as [E|E]; subst j;
    cbn [Nat.add hd_B] in *;
    rewrite ?T2, ?T3, ?T4, ?T5, ?T6 in HL'; lia.
Qed.

Lemma hd_long_read t z :
  S_run t z -> (6 <= z)%nat -> bounded (t + z + 100) ->
  100 * cpos (t + z + 100) < 43 * Lz (t + z) ->
  stops (t + z + 100) 9999 10000 (Lz (t + z)).
Proof.
  intros HS Hz Hb Hc. apply hd_stops; [lia|]. intros R.
  set (s := Z.of_nat (t + z + 100) + 2).
  pose proof (count_24 s _ _ _ Hb (le_n (t + z + 100)) (Z.le_refl _) R) as H24.
  pose proof (high_31 s (t + z + 100) t z HS Hz ltac:(lia) Hb (Z.le_refl _)) as HF.
  pose proof (high_29_long t z (t + z + 100) HS Hz ltac:(lia) ltac:(lia) Hb) as HB.
  pose proof (hd_Bn (t + z + 100)). lia.
Qed.

Lemma head_71_long_C t z :
  S_run t z -> (6 <= z)%nat -> head33 t -> bounded (t + z + 100) ->
  100 * cpos (t + z + 100) < 43 * Lz (t + z).
Proof.
  intros HS Hz H33. revert HS. induction z as [|z IH]; intros HS Hb; [lia|].
  destruct (Nat.eq_dec z 5) as [E|Hz5].
  - subst z.
    assert (HS4 : S_run t 4) by (apply (hd_S_le _ _ _ HS); lia).
    assert (HS5 : S_run t 5) by (apply (hd_S_le _ _ _ HS); lia).
    assert (Hn : next_main (t + 5) (S (t + 5))).
    { apply hd_S_next; [exact HS|]. apply (hd_bounded_le _ _ Hb). lia. }
    pose proof (high_27_next t 5 _ HS5 (le_n _) Hn
                  (hd_bounded_le _ (S (t + 5)) Hb ltac:(lia))) as HL'.
    assert (C : 1 * cpos (S (t + 105)) < 28 * Lz t).
    { apply hd_stops_C; [lia|apply (hd_bounded_le _ _ Hb); lia|].
      apply head_a6; [exact HS4|exact H33|apply (hd_bounded_le _ _ Hb); lia]. }
    pose proof (hd_Lpos t (hd_bounded_le _ t Hb ltac:(lia))
                  (proj1 (proj2 (hd_S_origin _ _ HS)))) as HL.
    destruct hd_tab as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & T6).
    rewrite T6 in HL'.
    replace (t + 6 + 100)%nat with (S (t + 105)) by lia.
    replace (t + 6)%nat with (S (t + 5)) by lia. lia.
  - assert (Hz6 : (6 <= z)%nat) by lia.
    assert (HSz : S_run t z) by (apply (hd_S_le _ _ _ HS); lia).
    assert (Hbz : bounded (t + z + 100)) by (apply (hd_bounded_le _ _ Hb); lia).
    specialize (IH Hz6 HSz Hbz).
    pose proof (hd_long_read t z HSz Hz6 Hbz IH) as R.
    assert (C : 10000 * cpos (S (t + z + 100)) < 9999 * Lz (t + z)).
    { apply hd_stops_C; [lia|apply (hd_bounded_le _ _ Hb); lia|exact R]. }
    assert (Hn : next_main (t + z) (S (t + z))).
    { apply hd_S_next; [exact HS|]. apply (hd_bounded_le _ _ Hb). lia. }
    pose proof (high_28_next t z _ HSz Hz6 Hn
                  (hd_bounded_le _ (S (t + z)) Hb ltac:(lia))) as HL'.
    destruct (proj2 HS z (Nat.lt_succ_diag_r z)) as (_ & Hm & _).
    pose proof (hd_Lpos (t + z) (hd_bounded_le _ (t + z) Hb ltac:(lia)) Hm) as HL.
    replace (t + S z + 100)%nat with (S (t + z + 100)) by lia.
    replace (t + S z)%nat with (S (t + z)) by lia. lia.
Qed.

Lemma head_71_long_read t z :
  S_run t z -> (6 <= z)%nat -> head33 t -> bounded (t + z + 100) ->
  stops (t + z + 100) 1 1 (Lz (t + z)).
Proof.
  intros HS Hz H33 Hb.
  pose proof (head_71_long_C t z HS Hz H33 Hb) as C.
  destruct (hd_long_read t z HS Hz Hb C) as (b & E & Hlt).
  destruct (high_S_run t z HS (hd_bounded_le _ (t + z) Hb ltac:(lia)))
    as (_ & Hm & _).
  pose proof (hd_Lpos (t + z) (hd_bounded_le _ (t + z) Hb ltac:(lia)) Hm) as HL.
  exists b. split; [exact E|lia].
Qed.

Lemma head_71_long_F s n t z :
  S_run t z -> (6 <= z)%nat -> st_h (rd (t + z)) = mark_blank ->
  (t + z + 100 <= n)%nat -> bounded n -> Z.of_nat n + 2 <= s ->
  Lz (t + z) < Fc s n (78 * (2 * Lz (t + z) + 5 * Kz (t + z)) / 200).
Proof.
  intros HS Hz Hblank Hn Hb Hs.
  pose proof (high_31 s n t z HS Hz ltac:(lia) Hb Hs) as HF.
  assert (Hbz : bounded (t + z)) by (apply (hd_bounded_le _ _ Hb); lia).
  destruct (high_28 t z HS Hz Hbz) as (K1 & K2 & _).
  destruct (high_S_run t z HS Hbz) as (_ & Hm & _).
  pose proof (hd_Lpos (t + z) Hbz Hm) as HL.
  set (L := Lz (t + z)) in *. set (K := Kz (t + z)) in *.
  set (x := (25000 * K + 2 * L) / 10000 + 1).
  set (y := 78 * (2 * L + 5 * K) / 200).
  set (x0 := 9999 * L / 10000) in *.
  assert (Hx : 25000 * K + 2 * L < 10000 * x <= 25000 * K + 2 * L + 10000)
    by (unfold x; hd_dlia).
  assert (Hy : 78 * (2 * L + 5 * K) - 200 < 200 * y <= 78 * (2 * L + 5 * K))
    by (unfold y; hd_dlia).
  assert (Hx0 : 9999 * L - 10000 < 10000 * x0 <= 9999 * L)
    by (unfold x0; hd_dlia).
  clearbody x y x0.
  assert (M : Fc s n x0 <= Fc s n x) by (apply hd_Fc_mono; lia).
  assert (B : Fc s n x + (y - x) <= Fc s n y).
  { apply hd_Fc_block; [lia|lia|]. intros k Hk.
    apply (high_run_long_blank s n t z k HS Hz Hblank); try assumption;
      try lia; fold K L; lia. }
  lia.
Qed.

Lemma head_71_long_second t z :
  S_run t z -> (6 <= z)%nat -> st_h (rd (t + z)) = mark_blank ->
  head33 t -> bounded (t + z + 101) ->
  stops (t + z + 101) 78 200 (2 * Lz (t + z) + 5 * Kz (t + z)).
Proof.
  intros HS Hz Hblank H33 Hb.
  assert (Hb0 : bounded (t + z + 100)) by (apply (hd_bounded_le _ _ Hb); lia).
  pose proof (head_71_long_C t z HS Hz H33 Hb0) as C.
  pose proof (hd_long_read t z HS Hz Hb0 C) as R0.
  assert (C1 : 10000 * cpos (S (t + z + 100)) < 9999 * Lz (t + z)).
  { apply hd_stops_C; [lia|apply (hd_bounded_le _ _ Hb); lia|exact R0]. }
  replace (S (t + z + 100)) with (t + z + 101)%nat in C1 by lia.
  apply hd_stops; [lia|]. intros R.
  set (s := Z.of_nat (t + z + 101) + 2).
  pose proof (count_24 s _ _ _ Hb (le_n (t + z + 101)) (Z.le_refl _) R) as H24.
  pose proof (head_71_long_F s (t + z + 101) t z HS Hz Hblank ltac:(lia) Hb
                (Z.le_refl _)) as HF.
  pose proof (high_29_long t z (t + z + 101) HS Hz ltac:(lia) ltac:(lia) Hb) as HB.
  pose proof (hd_Bn (t + z + 101)). lia.
Qed.

Lemma head_71_long_next t z i' :
  S_run t z -> (6 <= z)%nat -> st_h (rd (t + z)) = mark_blank ->
  next_main (t + z) i' -> head33 t -> bounded (i' + 100) -> head33 i'.
Proof.
  intros HS Hz Hblank Hn H33 Hb.
  assert (Hi : (i' = S (t + z) \/ i' = S (S (t + z)))%nat).
  { destruct Hn as (_ & _ & _ & [E|(E & _)]); auto. }
  assert (Hbi : bounded i') by (apply (hd_bounded_le _ _ Hb); lia).
  pose proof (high_28_next t z i' HS Hz Hn Hbi) as HL'.
  pose proof (len_18 _ _ Hbi Hn) as H18. cbv zeta in H18. rewrite Hblank in H18.
  destruct H18 as (H18 & _).
  assert (Hbz : bounded (t + z)) by (apply (hd_bounded_le _ _ Hbi); lia).
  destruct (high_S_run t z HS Hbz) as (_ & Hm & _).
  pose proof (hd_L (t + z) Hbz Hm) as (M1 & _ & _ & M4 & _).
  unfold head33. destruct Hi as [E|E]; subst i'.
  - assert (Hb0 : bounded (t + z + 100)) by (apply (hd_bounded_le _ _ Hb); lia).
    pose proof (head_71_long_C t z HS Hz H33 Hb0) as C.
    pose proof (hd_long_read t z HS Hz Hb0 C) as R0.
    assert (C1 : 10000 * cpos (S (t + z + 100)) < 9999 * Lz (t + z)).
    { apply hd_stops_C; [lia|apply (hd_bounded_le _ _ Hb); lia|exact R0]. }
    replace (S (t + z) + 100)%nat with (S (t + z + 100)) by lia. lia.
  - assert (Hb1 : bounded (t + z + 101)) by (apply (hd_bounded_le _ _ Hb); lia).
    pose proof (head_71_long_second t z HS Hz Hblank H33 Hb1) as R1.
    assert (C1 : 200 * cpos (S (t + z + 101)) <
                 78 * (2 * Lz (t + z) + 5 * Kz (t + z))).
    { apply hd_stops_C; [lia|apply (hd_bounded_le _ _ Hb); lia|exact R1]. }
    replace (S (S (t + z)) + 100)%nat with (S (t + z + 101)) by lia. lia.
Qed.

Lemma head_72_old t l :
  origin_pt t -> st_h (rd t) = mark_blank -> head33 t ->
  bounded (t + 100) -> (l < t + 100)%nat ->
  100000 * bpos l <= 100000 * cpos (t + 100) + Lz t /\
  - Lz t <= 100000 * cpos l.
Proof.
  intros Ho Hblank H33 Hb Hl.
  pose proof (hd_small t Ho Hb) as Hsm.
  assert (Hr : reading (t + 100) <> None) by (apply len_real, Hb).
  assert (HrS : reading (S l) <> None) by (apply (hd_some_le _ _ Hr); lia).
  assert (Hrl : reading l <> None) by (apply (hd_some_le _ _ Hr); lia).
  pose proof (hd_cle (S l) (t + 100) Hr ltac:(lia)) as C.
  destruct (hd_cstep l HrS) as (_ & _ & E).
  pose proof (hd_cpos_low l Hrl). pose proof (hd_st_j (rd (S l))). lia.
Qed.

Lemma head_72_start t l :
  origin_pt t -> st_h (rd t) = mark_blank -> head33 t ->
  bounded (t + 100) -> (l < t + 100)%nat ->
  60 * Lz t <= 100 * bpos l -> 48 * Lz t < 1000 * cpos l.
Proof.
  intros Ho Hblank H33 Hb Hl H60.
  assert (Ht : t <> O).
  { intros ->. destruct hd_reading0 as (_ & _ & H & _). congruence. }
  set (s := Z.of_nat (t + 100) + 2).
  assert (Hr : reading (t + 100) <> None) by (apply len_real, Hb).
  assert (HrS : reading (S l) <> None) by (apply (hd_some_le _ _ Hr); lia).
  pose proof (high_32 s (t + 100) t Ho Ht ltac:(lia) Hb (Z.le_refl _)) as HF.
  assert (R : reaches l (6 * Lz t / 10)).
  { intros b E. rewrite (hd_pos_b_next l HrS) in E. injection E as <-.
    hd_dlia. }
  pose proof (count_24 s (t + 100) l _ Hb ltac:(lia) (Z.le_refl _) R) as H24.
  pose proof (high_29 t (t + 100) Ho ltac:(lia) ltac:(lia) Hb) as HB.
  pose proof (hd_Bn (t + 100)). lia.
Qed.

Lemma head_14_terms s l e :
  reading (S l) <> None -> Z.of_nat l + 2 <= s ->
  (In (true, e) (vterms_at s l) -> 2 * (e - s) <= 5 * bpos l - 3 * cpos l) /\
  (In (false, e) (vterms_at s l) ->
    2 * (e - s) <= 7 * bpos l - 5 * cpos l + 2).
Proof.
  intros H Hs.
  destruct (hd_cstep l H) as (_ & Hr & _).
  split; intros Hin;
    destruct (hd_vterm s l _ e H Hin) as (V & g & H2 & Hev & HV & Hk & _ & _ & G);
    destruct G as [(Hsg & G)|(Hsg & G)]; try discriminate;
    unfold bpos in *; hd_dlia.
Qed.

Lemma head_35 s t l sg e :
  origin_pt t -> st_h (rd t) = mark_blank -> head33 t ->
  bounded (t + 100) -> (l < t + 100)%nat -> Z.of_nat t + 103 <= s ->
  (In (true, e) (vterms_at s l) ->
    100 * (e - s) < 145 * Lz t + 60 * cpos (t + 100)) /\
  (In (false, e) (vterms_at s l) -> 100 * (e - s) < 277 * Lz t) /\
  (In (sg, e) (low_terms s l) -> 100 * (e - s) < 80 * Lz t).
Proof.
  intros Ho Hblank H33 Hb Hl Hs.
  assert (Hr : reading (t + 100) <> None) by (apply len_real, Hb).
  assert (HrS : reading (S l) <> None) by (apply (hd_some_le _ _ Hr); lia).
  pose proof (hd_small t Ho Hb) as Hsm.
  destruct (head_14_terms s l e HrS ltac:(lia)) as (Ht & Hf).
  destruct (head_72_old t l Ho Hblank H33 Hb Hl) as (B1 & C1).
  assert (Hst : 60 * Lz t <= 100 * bpos l -> 48 * Lz t < 1000 * cpos l)
    by (apply head_72_start; assumption).
  unfold head33 in H33.
  split; [|split].
  - intros Hin. specialize (Ht Hin).
    destruct (Z_lt_le_dec (100 * bpos l) (60 * Lz t)) as [G|G]; [lia|].
    specialize (Hst G). lia.
  - intros Hin. specialize (Hf Hin).
    destruct (Z_lt_le_dec (100 * bpos l) (60 * Lz t)) as [G|G]; [lia|].
    specialize (Hst G). lia.
  - intros Hin.
    destruct (hd_low s l sg e HrS ltac:(lia) Hin) as [G|G]; [lia|].
    pose proof (hd_cle (S l) (t + 100) Hr ltac:(lia)) as C. lia.
Qed.

Lemma hd_high s i sg e :
  reading (S i) <> None -> In (sg, e) (high_terms s i) ->
  (rd_D (rd i) - 2 <= e - s - cpos (S i) <= rd_D (rd i) + 1) \/
  (st_h (rd i) <> mark_blank /\
     rd_l (rd i) + 2 <= e - s - cpos (S i) <= rd_l (rd i) + 3) \/
  (st_aux (rd i) = false /\
     let P := bpos i - 1 + 3 * rd_q (rd i) / 2 in
     ((sg = true /\ (e = s + P \/ e = s + P + 1)) \/
      (sg = false /\ e = s + P + Kz i + 2))).
Proof.
  intros H Hin. unfold high_terms in Hin. apply in_app_or in Hin.
  destruct Hin as [Hin|Hin].
  - apply hd_in_shift in Hin. destruct Hin as (e0 & -> & Hin).
    replace (e0 + (s + cpos (S i)) - s - cpos (S i)) with e0 by lia.
    apply in_app_or in Hin.
    destruct (hd_step _ _ (hd_next i H)) as (_ & Hok' & _ & _ & Ha & _).
    destruct Hin as [Hin|Hin].
    + left. unfold plus_terms in Hin.
      assert (One : In (sg, e0) [(true, rd_D (rd i) + 1)] ->
                    rd_D (rd i) - 2 <= e0 <= rd_D (rd i) + 1).
      { intros [E|[]]. injection E as _ <-. lia. }
      destruct (st_h (rd i)); try (apply One; exact Hin).
      destruct (st_aux (rd (S i))) eqn:Hx; [|apply One; exact Hin].
      destruct (Ha eq_refl) as (_ & _ & HM & Hp).
      destruct (hd_ok_pos _ Hok') as (_ & Hp2 & _).
      destruct Hin as [E|Hin]; [injection E as _ <-; lia|].
      destruct (Z.even (rd_e (rd i))); [|destruct Hin].
      destruct Hin as [E|[]]. injection E as _ <-. lia.
    + right. left. unfold minus_terms in Hin.
      destruct (st_h (rd i)) eqn:Hh.
      * destruct Hin.
      * split; [discriminate|].
        destruct Hin as [E|[E|[]]]; injection E as _ <-; lia.
      * split; [discriminate|].
        destruct Hin as [E|[]]; injection E as _ <-; lia.
  - right. right. unfold head_terms in Hin.
    destruct (st_aux (rd i)); [destruct Hin|]. split; [reflexivity|].
    cbv zeta in Hin |- *.
    destruct Hin as [E|[E|[E|[]]]]; injection E as <- <-.
    + left. split; [reflexivity|left; reflexivity].
    + left. split; [reflexivity|right; reflexivity].
    + right. split; reflexivity.
Qed.

Lemma hd_q i :
  reading (S i) <> None -> is_main i -> rd_q (rd i) = Kz i - 1 + rlen i.
Proof.
  intros H Hm. destruct (hd_cstep i H) as (Hr & _).
  pose proof (hd_rq _ _ Hr) as E. unfold is_main in Hm. rewrite Hm in E.
  unfold Kz. lia.
Qed.

Lemma hd_Df i :
  reading (S i) <> None ->
  0 <= rd_q (rd i) /\ rd_D (rd i) = Mz i + 3 * rd_q (rd i) / 2 + 1.
Proof.
  intros H.
  assert (Hex : exists o, read (rd i) = Some o).
  { pose proof (hd_next i H) as G. Local Transparent next. unfold next in G.
    Local Opaque next. destruct (start_ok (rd i)); [|discriminate].
    destruct (read (rd i)) as [o|]; [exists o; reflexivity|discriminate]. }
  destruct Hex as (o & Ho).
  destruct (hd_read _ _ Ho) as (_ & H1 & H2). split; assumption.
Qed.

Lemma hd_G_before s t i sg e :
  origin_pt t -> bounded t -> (i < t)%nat ->
  In (sg, e) (high_terms s i) -> 1000 * (e - s) <= 1001 * Lz t.
Proof.
  intros Ho Hb Hi Hin. destruct Ho as (Hrt & Hmt & _).
  assert (HrS : reading (S i) <> None) by (apply (hd_some_le _ _ Hrt); lia).
  pose proof (hd_D_L i t Hrt Hmt Hi) as HD.
  destruct (hd_L t Hb Hmt) as (M1 & _ & _ & M4 & _).
  assert (HbS : bounded (S i)) by (apply (hd_bounded_le _ _ Hb); lia).
  assert (Hbi : bounded i) by (apply (hd_bounded_le _ _ Hb); lia).
  pose proof (count_C_small _ HbS) as C1.
  pose proof (count_C_small _ Hbi) as C2.
  pose proof (hd_Mle (S i) t Hrt ltac:(lia)) as MS.
  pose proof (hd_Mle i t Hrt ltac:(lia)) as MI.
  destruct (hd_Df i HrS) as (Hq & HDf).
  destruct (hd_high s i sg e HrS Hin) as [G|[(_ & G)|(Ha & G)]].
  - lia.
  - destruct (hd_ok_pos _ (hd_ok0 i HrS)) as (_ & Hp & _).
    unfold rd_l in G. unfold Mz in *.
    hd_dlia.
  - cbv zeta in G.
    pose proof (hd_len i HbS) as Hlen.
    destruct (hd_L i Hbi Ha) as (N1 & _ & _ & N4 & N5).
    pose proof (hd_K (rd i)) as HK. change (st_K (rd i)) with (Kz i) in HK.
    pose proof (hd_q i HrS Ha) as Eq. unfold bpos in G.
    assert (Hmain : e - s <= cpos i + rd_D (rd i))
      by (hd_dlia).
    lia.
Qed.

Lemma hd_G_at s t sg e :
  origin_pt t -> st_h (rd t) = mark_blank -> bounded (t + 100) ->
  In (sg, e) (high_terms s t) ->
  (sg = true /\ Z.abs (4 * (e - s) - 9 * Lz t) * 10000 <= 4 * Lz t) \/
  (sg = false /\ Z.abs (4 * (e - s) - 15 * Lz t) * 10000 <= 4 * Lz t) \/
  474 * Lz t <= 100 * (e - s).
Proof.
  intros Ho Hblank Hb Hin. pose proof Ho as (Hrt & Hmt & _).
  assert (HrS : reading (S t) <> None) by (apply (hd_real _ _ Hb); lia).
  assert (Hbt : bounded t) by (apply (hd_bounded_le _ _ Hb); lia).
  assert (HbS : bounded (S t)) by (apply (hd_bounded_le _ _ Hb); lia).
  pose proof (high_origin_K t Hbt Ho) as HK.
  destruct (hd_L t Hbt Hmt) as (M1 & _ & _ & M4 & M5).
  pose proof (hd_small t Ho Hb) as Hsm.
  destruct (hd_Df t HrS) as (Hq & HDf).
  pose proof (hd_q t HrS Hmt) as Eq.
  destruct (hd_cstep t HrS) as (_ & Hr & _).
  destruct (hd_high s t sg e HrS Hin) as [G|[(Hne & _)|(_ & G)]].
  - right. right. pose proof (hd_cpos_low _ HrS).
    hd_dlia.
  - congruence.
  - cbv zeta in G.
    destruct (high_26 t HbS Hmt) as (P1 & P2 & _). cbv zeta in P1, P2.
    set (P := bpos t - 1 + 3 * rd_q (rd t) / 2) in *. clearbody P.
    destruct G as [(Hsg & G)|(Hsg & G)].
    + left. split; [exact Hsg|]. lia.
    + right. left. split; [exact Hsg|]. lia.
Qed.

Lemma hd_G_after s t n i sg e :
  origin_pt t -> st_h (rd t) = mark_blank ->
  (t + 100 <= n)%nat -> (n <= t + 101)%nat -> bounded n ->
  (t < i)%nat -> (i < n)%nat ->
  In (sg, e) (high_terms s i) -> 474 * Lz t <= 100 * (e - s).
Proof.
  intros Ho Hblank Hn1 Hn2 Hb Hti Hin' Hin. pose proof Ho as (Hrt & Hmt & _).
  assert (Hb100 : bounded (t + 100)) by (apply (hd_bounded_le _ _ Hb); lia).
  assert (HrS : reading (S i) <> None) by (apply (hd_real _ _ Hb); lia).
  assert (Hri : reading i <> None) by (apply (hd_some_le _ _ HrS); lia).
  assert (HrSt : reading (S t) <> None) by (apply (hd_some_le _ _ HrS); lia).
  assert (Hbt : bounded t) by (apply (hd_bounded_le _ _ Hb); lia).
  assert (HbS : bounded (S i)) by (apply (hd_bounded_le _ _ Hb); lia).
  assert (Hbi : bounded i) by (apply (hd_bounded_le _ _ Hb); lia).
  pose proof (high_origin_K t Hbt Ho) as HK.
  destruct (hd_L t Hbt Hmt) as (M1 & _ & _ & M4 & M5).
  pose proof (hd_small t Ho Hb100) as Hsm.
  destruct (hd_Df t HrSt) as (Hq & HDf).
  pose proof (hd_q t HrSt Hmt) as Eq.
  destruct (hd_cstep t HrSt) as (_ & Hr & _).
  pose proof (hd_D t HrSt) as (_ & DM).
  pose proof (hd_Mle (S t) i Hri ltac:(lia)) as Mi.
  assert (HDt : 4749 * Lz t <= 1000 * rd_D (rd t))
    by (hd_dlia).
  assert (HMi : 4749 * Lz t <= 1000 * Mz i) by lia.
  pose proof (hd_cpos_low _ HrS) as Hc.
  destruct (hd_Df i HrS) as (Hqi & HDi).
  destruct (hd_cstep i HrS) as (Hri' & Hri1 & _).
  pose proof (hd_len i HbS) as Hlen.
  destruct (hd_ok_pos _ (hd_ok0 i HrS)) as (_ & Hp & Hpm).
  destruct (st_aux (rd i)) eqn:Ha.
  - destruct (hd_high s i sg e HrS Hin) as [G|[(_ & G)|(Hf & _)]].
    + hd_dlia.
    + unfold rd_l in G. pose proof (hd_rq _ _ Hri') as Er. rewrite Ha in Er.
      unfold Mz in *. lia.
    + congruence.
  - assert (Hmi : is_main i) by exact Ha.
    specialize (Hpm eq_refl).
    destruct (len_next_main t (hd_bounded_le _ (S (S t)) Hb ltac:(lia)) Hmt)
      as (i' & Hnm).
    assert (Hi' : (i' <= i)%nat).
    { destruct Hnm as (_ & _ & _ & [E|(E & Hx)]); [lia|].
      destruct (Nat.eq_dec i (S t)) as [Ei|]; [|lia].
      rewrite Ei in Ha. congruence. }
    assert (Hti' : (t < i')%nat).
    { destruct Hnm as (_ & _ & _ & [E|(E & _)]); lia. }
    assert (Hbi' : bounded i') by (apply (hd_bounded_le _ _ Hb); lia).
    pose proof (high_next_blank _ _ Hbi' Hnm Hblank) as Ho'.
    assert (Hn0 : next_main (t + 0) i') by (rewrite Nat.add_0_r; exact Hnm).
    pose proof (high_27_next t 0 i' (hd_S_0 _ Ho) ltac:(lia) Hn0 Hbi') as HL'.
    destruct hd_tab as (_ & _ & _ & T1 & _). rewrite T1 in HL'.
    pose proof (high_origin_K i' Hbi' Ho') as HK'.
    assert (Big : 4749 * Lz t <= 1000 * Lz i /\ 317 * Lz t <= 100 * Kz i).
    { destruct (Nat.eq_dec i' i) as [E|E]; [rewrite E in *; lia|].
      assert (HrS' : reading (S i') <> None) by (apply (hd_some_le _ _ HrS); lia).
      pose proof Ho' as (_ & Hm' & _).
      destruct (hd_Df i' HrS') as (Hq' & HD').
      pose proof (hd_q i' HrS' Hm') as Eq'.
      destruct (hd_cstep i' HrS') as (_ & Hr' & _).
      pose proof (hd_D i' HrS') as (_ & DM').
      pose proof (hd_Mle (S i') i Hri ltac:(lia)) as Mi'.
      destruct (hd_L i' Hbi' Hm') as (_ & _ & _ & _ & N5).
      destruct (hd_L i Hbi Hmi) as (_ & N2 & _ & N4 & _).
      assert (22 * Lz t <= Mz i) by (hd_dlia).
      lia. }
    destruct Big as (BL & BK).
    destruct (hd_L i Hbi Hmi) as (N1 & N2 & _ & N4 & N5).
    pose proof (hd_K (rd i)) as HKi. change (st_K (rd i)) with (Kz i) in HKi.
    pose proof (hd_q i HrS Hmi) as Eqi.
    destruct (hd_high s i sg e HrS Hin) as [G|[(_ & G)|(_ & G)]].
    + hd_dlia.
    + unfold rd_l in G. unfold Mz in *. lia.
    + cbv zeta in G.
      destruct (high_26 i HbS Hmi) as (P1 & _ & _). cbv zeta in P1.
      set (P := bpos i - 1 + 3 * rd_q (rd i) / 2) in *. clearbody P. lia.
Qed.

Lemma head_72_G s n t l0 sg e :
  origin_pt t -> st_h (rd t) = mark_blank ->
  (t + 100 <= n)%nat -> (n <= t + 101)%nat -> bounded n ->
  Z.of_nat n + 2 <= s -> x0_rep l0 ->
  In (sg, e) (G_terms s n l0) ->
  1000 * (e - s) <= 1001 * Lz t \/
  (sg = true /\ Z.abs (4 * (e - s) - 9 * Lz t) * 10000 <= 4 * Lz t) \/
  (sg = false /\ Z.abs (4 * (e - s) - 15 * Lz t) * 10000 <= 4 * Lz t) \/
  474 * Lz t <= 100 * (e - s).
Proof.
  intros Ho Hblank Hn1 Hn2 Hb Hs Hx Hin. pose proof Ho as (Hrt & Hmt & _).
  unfold G_terms in Hin. apply in_app_or in Hin. destruct Hin as [Hin|Hin].
  - left. apply hd_in_shift in Hin. destruct Hin as (e0 & -> & Hin).
    destruct Hx as (_ & Hx & _). rewrite Forall_forall in Hx.
    specialize (Hx _ Hin). cbn [snd] in Hx.
    assert (Hbt : bounded t) by (apply (hd_bounded_le _ _ Hb); lia).
    pose proof (hd_Lpos t Hbt Hmt) as HLt.
    pose proof (hd_Lz0_le t Hrt Hmt) as G.
    rewrite (proj1 (proj2 (proj2 (proj2 hd_reading0)))) in G.
    replace (e0 + s - s) with e0 by ring. lia.
  - apply in_flat_map in Hin. destruct Hin as (i & Hi & Hin).
    apply in_seq in Hi.
    destruct (lt_eq_lt_dec i t) as [[C|C]|C].
    + left. apply (hd_G_before s t i sg e Ho); try assumption.
      apply (hd_bounded_le _ _ Hb). lia.
    + subst i. right. apply hd_G_at; try assumption.
      apply (hd_bounded_le _ _ Hb). lia.
    + right. right. right.
      apply (hd_G_after s t n i sg e); try assumption; lia.
Qed.

Lemma head_72_first t :
  origin_pt t -> st_h (rd t) = mark_blank -> head33 t ->
  bounded (t + 100) -> stops (t + 100) 3751 1000 (Lz t).
Proof.
  intros Ho Hblank H33 Hb. pose proof Ho as (Hrt & Hmt & _).
  apply hd_stops; [lia|]. intros R.
  destruct hd_x0 as (l0 & Hx).
  set (s := Z.of_nat t + 103).
  assert (Hbt : bounded t) by (apply (hd_bounded_le _ _ Hb); lia).
  assert (HbS : bounded (S t)) by (apply (hd_bounded_le _ _ Hb); lia).
  pose proof (hd_Lpos t Hbt Hmt) as HL.
  pose proof (high_29 t (t + 100) Ho ltac:(lia) ltac:(lia) Hb) as HB.
  pose proof (high_origin_K t Hbt Ho) as HK.
  destruct (high_26 t HbS Hmt) as (_ & P2 & _). cbv zeta in P2.
  pose proof (hd_small t Ho Hb) as Hsm.
  assert (Hr : reading (t + 100) <> None) by (apply len_real, Hb).
  pose proof (hd_cpos_low _ Hr) as Hc0.
  assert (Hv : In (false, s + (bpos t - 1 + 3 * rd_q (rd t) / 2) + Kz t + 2)
                 (W_terms s (t + 100) (t + 100) l0)).
  { apply (hd_W_head _ _ _ _ t); [lia|]. unfold head_terms.
    unfold is_main in Hmt. rewrite Hmt. cbv zeta. right. right. left.
    reflexivity. }
  set (P := bpos t - 1 + 3 * rd_q (rd t) / 2) in *. clearbody P.
  apply (hd_iso s (t + 100) l0 (s + P + Kz t + 2) (Lz t / 2000));
    try assumption; try lia.
  - intros e He.
    destruct (hd_W_cases _ _ _ _ _ _ He) as [HG|(l & Hl & HS)].
    + destruct (head_72_G s (t + 100) t l0 true e Ho Hblank (le_n _) ltac:(lia)
                  Hb ltac:(lia) Hx HG) as [G|[(_ & G)|[(G & _)|G]]];
        [| |discriminate|]; hd_dlia.
    + destruct (head_35 s t l true e Ho Hblank H33 Hb Hl (Z.le_refl _))
        as (F1 & _ & F3).
      unfold head33 in H33. destruct HS as [HS|HS].
      * specialize (F3 HS). hd_dlia.
      * specialize (F1 HS). hd_dlia.
  - unfold head33 in H33. hd_dlia.
  - apply (hd_reaches_le _ _ _ R). hd_dlia.
Qed.

Lemma head_72_36 s t :
  origin_pt t -> st_h (rd t) = mark_blank -> head33 t ->
  bounded (t + 101) -> reaches (t + 101) (3752 * Lz t / 1000) ->
  Z.of_nat t + 103 <= s ->
  let L := Lz t in
  let a := cpos (t + 100) in
  let b := bpos (t + 100) in
  14 * L < 10 * b /\ 1000 * b < 2251 * L /\
  Z.abs (10000 * b - 22500 * L) < 6 * L /\
  10000 * b > 15000 * L + 6000 * a - 5 * L /\
  exists y,
    a < y /\ 1248 * L < 1000 * y /\ 1000 * y < 1252 * L /\
    Z.abs (10000 * (5 * b - 3 * y) - 75000 * L) < 22 * L /\
    Z.testbit (Zs s (t + 100)) (s + y - 2) = true.
Proof.
  intros Ho Hblank H33 Hb Hreach Hs L a b. pose proof Ho as (Hrt & Hmt & _).
  assert (Hb0 : bounded (t + 100)) by (apply (hd_bounded_le _ _ Hb); lia).
  assert (Hbt : bounded t) by (apply (hd_bounded_le _ _ Hb); lia).
  assert (HbS : bounded (S t)) by (apply (hd_bounded_le _ _ Hb); lia).
  assert (Hr0 : reading (t + 100) <> None) by (apply len_real, Hb0).
  assert (HrS : reading (S (t + 100)) <> None) by (apply (hd_real _ _ Hb); lia).
  destruct (hd_stops_b _ _ _ _ Hr0 (head_72_first t Ho Hblank H33 Hb0))
    as (_ & Hb3).
  fold b L in Hb3.
  destruct hd_x0 as (l0 & Hx).
  pose proof (hd_Lpos t Hbt Hmt) as HL. fold L in HL.
  pose proof (high_29 t (t + 101) Ho ltac:(lia) ltac:(lia) Hb) as HB.
  fold L in HB.
  pose proof (hd_small t Ho Hb0) as Hsm. fold L in Hsm.
  pose proof (high_origin_K t Hbt Ho) as HK. fold L in HK.
  destruct (high_26 t HbS Hmt) as (_ & P2 & _). cbv zeta in P2. fold L in P2.
  pose proof (hd_cpos_low _ Hr0) as Hc0. fold a in Hc0.
  destruct (hd_cstep _ HrS) as (Hsr & Hr1 & Hcs).
  pose proof (hd_st_j (rd (S (t + 100)))) as Hj.
  assert (Ea : cpos (t + 100) = a) by reflexivity.
  assert (Eb : bpos (t + 100) = b) by reflexivity.
  assert (Er : rlen (t + 100) = b - a) by (unfold b, bpos, a; lia).
  assert (Ecn : cpos (t + 101) <= b).
  { replace (t + 101)%nat with (S (t + 100)) by lia.
    rewrite Hcs, Eb. lia. }
  assert (H33' : 100 * a <= 79 * L) by exact H33.
  assert (Hn2 : Z.of_nat (t + 101) + 2 <= s) by lia.
  assert (Hv : In (false, s + (bpos t - 1 + 3 * rd_q (rd t) / 2) + Kz t + 2)
                 (W_terms s (t + 101) (t + 101) l0)).
  { apply (hd_W_head _ _ _ _ t); [lia|]. unfold head_terms.
    unfold is_main in Hmt. rewrite Hmt. cbv zeta. right. right. left.
    reflexivity. }
  set (P := bpos t - 1 + 3 * rd_q (rd t) / 2) in *. clearbody P.
  set (v := s + P + Kz t + 2) in *.
  assert (Hvs : 37499 * L <= 10000 * (v - s) <= 37501 * L) by (unfold v; lia).
  clearbody v. clear P2 HK P.
  assert (HG : forall e, In (true, e) (G_terms s (t + 101) l0) ->
     1000 * (e - s) <= 1001 * L \/
     Z.abs (4 * (e - s) - 9 * L) * 10000 <= 4 * L \/
     474 * L <= 100 * (e - s)).
  { intros e He.
    destruct (head_72_G s (t + 101) t l0 true e Ho Hblank ltac:(lia) (le_n _)
                Hb Hn2 Hx He) as [G|[(_ & G)|[(G & _)|G]]];
      [left|right; left|discriminate|right; right]; exact G. }
  assert (Hold : forall e l, (l < t + 100)%nat ->
     In (true, e) (low_terms s l) \/ In (true, e) (vterms_at s l) ->
     100 * (e - s) < 145 * L + 60 * a).
  { intros e l Hl He.
    destruct (head_35 s t l true e Ho Hblank H33 Hb0 Hl Hs) as (F1 & _ & F3).
    fold L a in F1, F3. destruct He as [He|He].
    - specialize (F3 He). lia.
    - exact (F1 He). }
  assert (Hlow : forall e, In (true, e) (low_terms s (t + 100)) -> e - s <= b + 2).
  { intros e He.
    destruct (hd_low s (t + 100) true e HrS ltac:(lia) He) as [G|G].
    - rewrite Eb in G. lia.
    - rewrite Hcs, Eb in G. lia. }
  assert (Hnv : forall e, In (true, e) (vterms_at s (t + 100)) ->
                2 * (e - s) <= 5 * b - 3 * a).
  { intros e He.
    destruct (head_14_terms s (t + 100) e HrS ltac:(lia)) as (F1 & _).
    specialize (F1 He). rewrite Ea, Eb in F1. exact F1. }
  assert (Hsplit : forall e, In (true, e) (W_terms s (t + 101) (t + 101) l0) ->
     In (true, e) (G_terms s (t + 101) l0) \/
     100 * (e - s) < 145 * L + 60 * a \/
     In (true, e) (low_terms s (t + 100)) \/
     In (true, e) (vterms_at s (t + 100))).
  { intros e He.
    destruct (hd_W_cases _ _ _ _ _ _ He) as [G|(l & Hl & G)]; [left; exact G|].
    right. destruct (Nat.eq_dec l (t + 100)) as [E|E].
    - rewrite E in G. right. exact G.
    - left. apply (Hold e l); [lia|exact G]. }
  assert (H1 : 14 * L < 10 * b).
  { destruct (Z_lt_le_dec (14 * L) (10 * b)) as [|Hle]; [assumption|exfalso].
    apply (hd_iso s (t + 101) l0 v (L / 2000) Hb ltac:(lia) Hn2 Hx Hv).
    - intros e He. destruct (Hsplit e He) as [G|[G|[G|G]]].
      + specialize (HG e G). hd_dlia.
      + hd_dlia.
      + specialize (Hlow e G). hd_dlia.
      + specialize (Hnv e G). hd_dlia.
    - hd_dlia.
    - hd_dlia.
    - apply (hd_reaches_le _ _ _ Hreach). fold L.
      hd_dlia. }
  assert (H2 : (Z.abs (10000 * b - 22500 * L) <= 5 * L) \/
               10000 * b < 14505 * L + 6000 * a).
  { destruct (hd_dec_pos (W_terms s (t + 101) (t + 100) l0)
                (s + b - L / 2500) (s + b + L / 2500)) as [Hno|(e & He & Hrg)].
    - exfalso.
      destruct (count_53 s (t + 101) (t + 100) l0 (L / 2500) Hb ltac:(lia) Hn2 Hx)
        as (b' & E' & Hlt).
      + rewrite Ea, Eb. hd_dlia.
      + hd_dlia.
      + rewrite Eb. exact Hno.
      + replace (S (t + 100)) with (t + 101)%nat in E' by lia.
        specialize (Hreach b' E'). fold L in Hreach. rewrite Eb in Hlt.
        hd_dlia.
    - destruct (hd_W_cases _ _ _ _ _ _ He) as [G|(l & Hl & G)].
      + specialize (HG e G). left. hd_dlia.
      + specialize (Hold e l Hl G). right. hd_dlia. }
  assert (H2' : 1000 * b < 2251 * L) by lia.
  assert (H3 : exists e, In (true, e) (vterms_at s (t + 100)) /\
               Z.abs (10000 * (e - s) - 37500 * L) <= 9 * L).
  { destruct (hd_dec_pos (W_terms s (t + 101) (t + 101) l0)
                (v - 8 * L / 10000) (v + 8 * L / 10000))
      as [Hno|(e & He & Hrg)].
    - exfalso.
      apply (hd_iso s (t + 101) l0 v (8 * L / 10000) Hb ltac:(lia) Hn2 Hx Hv Hno).
      + hd_dlia.
      + hd_dlia.
      + apply (hd_reaches_le _ _ _ Hreach). fold L.
        hd_dlia.
    - destruct (Hsplit e He) as [G|[G|[G|G]]].
      + specialize (HG e G). exfalso. hd_dlia.
      + exfalso. hd_dlia.
      + specialize (Hlow e G). exfalso. hd_dlia.
      + exists e. split; [exact G|]. hd_dlia. }
  destruct H3 as (e & He & He3).
  destruct (hd_vterm s (t + 100) true e HrS He)
    as (V & g & V1 & V2 & V3 & _ & Bm & Ba & G).
  destruct G as [(_ & G)|(G & _)]; [|discriminate].
  rewrite Eb in G. rewrite Er in V3, Bm, Ba.
  assert (Ev : V = 2 * (V / 2)).
  { apply Z.even_spec in V2. destruct V2 as (k & ->).
    hd_dlia. }
  set (y := b - V).
  assert (Hy : Z.abs (10000 * (5 * b - 3 * y) - 75000 * L) < 22 * L)
    by (unfold y; hd_dlia).
  assert (Hay : a <= y) by (unfold y; lia).
  assert (Hb5 : 10000 * b > 15000 * L + 6000 * a - 5 * L) by lia.
  assert (Hb6 : Z.abs (10000 * b - 22500 * L) < 6 * L) by lia.
  assert (Hy1 : 1248 * L < 1000 * y) by lia.
  assert (Hy2 : 1000 * y < 1252 * L) by lia.
  split; [exact H1|]. split; [exact H2'|]. split; [exact Hb6|].
  split; [exact Hb5|]. exists y.
  split; [lia|]. split; [exact Hy1|]. split; [exact Hy2|]. split; [exact Hy|].
  unfold Zs. rewrite Ea, Z.mul_comm, Z.mul_pow2_bits by lia.
  replace (s + y - 2 - (s + a)) with (b - a - V - 2) by (unfold y; lia).
  destruct (st_aux (rd (t + 100))).
  - apply Ba; [reflexivity|unfold y in Hy1; lia].
  - apply Bm. reflexivity.
Qed.

Lemma hd_sum_cons x l : terms_sum (x :: l) = term_val x + terms_sum l.
Proof. reflexivity. Qed.

Lemma hd_sum_filter (f : term -> bool) l :
  terms_sum l =
  terms_sum (filter f l) + terms_sum (filter (fun x => negb (f x)) l).
Proof.
  induction l as [|x l IH]; [reflexivity|]. cbn [filter].
  destruct (f x); cbn [negb]; rewrite !hd_sum_cons; lia.
Qed.

Lemma hd_sum_div N l :
  0 <= N -> (forall x, In x l -> N <= snd x) -> (2 ^ N | terms_sum l).
Proof.
  intros HN. induction l as [|x l IH]; intros H.
  - apply Z.divide_0_r.
  - rewrite hd_sum_cons. apply Z.divide_add_r.
    + assert (Hx : N <= snd x) by (apply H; left; reflexivity).
      assert (D : (2 ^ N | 2 ^ snd x)).
      { exists (2 ^ (snd x - N)). rewrite <- Z.pow_add_r by lia. f_equal. lia. }
      unfold term_val. destruct (fst x); [exact D|].
      apply Z.divide_opp_r, D.
    + apply IH. intros y Hy. apply H. right. exact Hy.
Qed.

Lemma hd_sum_abs E l :
  0 <= E -> (forall x, In x l -> 0 <= snd x <= E) ->
  Z.abs (terms_sum l) <= Z.of_nat (length l) * 2 ^ E.
Proof.
  intros HE. induction l as [|x l IH]; intros H.
  - cbn [terms_sum fold_right length]. lia.
  - rewrite hd_sum_cons. cbn [length]. rewrite Nat2Z.inj_succ, Z.mul_succ_l.
    assert (Hx : 0 <= snd x <= E) by (apply H; left; reflexivity).
    assert (Ht : Z.abs (term_val x) <= 2 ^ E).
    { assert (2 ^ snd x <= 2 ^ E) by (apply Z.pow_le_mono_r; lia).
      assert (0 < 2 ^ snd x) by (apply Z.pow_pos_nonneg; lia).
      unfold term_val. destruct (fst x); lia. }
    assert (Z.abs (terms_sum l) <= Z.of_nat (length l) * 2 ^ E)
      by (apply IH; intros y Hy; apply H; right; exact Hy).
    lia.
Qed.

Lemma hd_filter_len (f : term -> bool) l : (length (filter f l) <= length l)%nat.
Proof.
  induction l as [|x l IH]; [apply le_n|]. cbn [filter].
  destruct (f x); cbn [length]; lia.
Qed.

Lemma head_72_G_mod s t :
  origin_pt t -> st_h (rd t) = mark_blank ->
  bounded (t + 101) -> Z.of_nat t + 103 <= s ->
  let T := 224 * Lz t / 100 in
  exists g,
    (2 ^ (s + T) | Gv s (t + 101) - g) /\
    Z.abs g < 2 ^ (s + 1002 * Lz t / 1000).
Proof.
  intros Ho Hblank Hb Hs T. pose proof Ho as (Hrt & Hmt & _).
  assert (Hbt : bounded t) by (apply (hd_bounded_le _ _ Hb); lia).
  pose proof (hd_Lpos t Hbt Hmt) as HL.
  pose proof (high_29 t (t + 101) Ho ltac:(lia) ltac:(lia) Hb) as HB.
  destruct hd_x0 as (l0 & Hx).
  assert (Hn2 : Z.of_nat (t + 101) + 2 <= s) by lia.
  destruct (count_W_sum s (t + 101) 0 l0 Hb ltac:(lia) Hn2 Hx) as (Hok & Hsum).
  pose proof (count_W_length s (t + 101) 0 l0 Hb ltac:(lia) Hn2 Hx) as Hlen.
  unfold W_terms in Hok, Hsum, Hlen. cbn [seq flat_map] in Hok, Hsum, Hlen.
  rewrite app_nil_r in Hok, Hsum, Hlen.
  assert (EG : Wv s (t + 101) 0 = Gv s (t + 101)).
  { unfold Wv, Gv. rewrite hd_zsum_0. lia. }
  rewrite EG in Hsum.
  set (l := G_terms s (t + 101) l0) in *.
  set (M := s + 1001 * Lz t / 1000).
  set (f := fun x : term => snd x <=? M).
  exists (terms_sum (filter f l)).
  assert (HT : 0 <= s + T) by (unfold T; hd_dlia).
  assert (HM : 0 <= M) by (unfold M; hd_dlia).
  split.
  - rewrite <- Hsum, (hd_sum_filter f l).
    match goal with |- (_ | ?a + ?b - ?a) => replace (a + b - a) with b by lia end.
    apply hd_sum_div; [exact HT|]. intros [sg e] Hin.
    apply filter_In in Hin. destruct Hin as (Hin & Hf).
    unfold f in Hf. cbn [snd] in Hf |- *.
    apply negb_true_iff, Z.leb_gt in Hf. unfold M in Hf.
    destruct (head_72_G s (t + 101) t l0 sg e Ho Hblank ltac:(lia) (le_n _)
                Hb Hn2 Hx Hin) as [G|[(_ & G)|[(_ & G)|G]]];
      unfold T; hd_dlia.
  - assert (A : Z.abs (terms_sum (filter f l))
                <= Z.of_nat (length (filter f l)) * 2 ^ M).
    { apply hd_sum_abs; [exact HM|]. intros x Hin.
      apply filter_In in Hin. destruct Hin as (Hin & Hf).
      apply Z.leb_le in Hf. split; [|exact Hf].
      unfold terms_ok in Hok. rewrite Forall_forall in Hok. apply Hok, Hin. }
    pose proof (hd_filter_len f l) as Fl.
    set (c := Z.of_nat (length (filter f l))) in *.
    assert (Hc : 0 <= c < Bn (t + 101)) by (unfold c; lia).
    pose proof (Z.pow_gt_lin_r 2 c ltac:(lia) ltac:(lia)) as Pc.
    assert (PM : 0 < 2 ^ M) by (apply Z.pow_pos_nonneg; lia).
    assert (c * 2 ^ M < 2 ^ c * 2 ^ M) by (apply Z.mul_lt_mono_pos_r; lia).
    rewrite <- Z.pow_add_r in H by lia.
    assert (2 ^ (c + M) <= 2 ^ (s + 1002 * Lz t / 1000)).
    { apply Z.pow_le_mono_r; [lia|]. unfold M. hd_dlia. }
    lia.
Qed.

Lemma hd_pi_le_ones t W : 0 <= W -> pi_t t W <= ones W.
Proof.
  intros HW. destruct (Z_lt_le_dec t 0) as [Ht|Ht].
  - unfold pi_t. replace (t <=? 0) with true by (symmetry; apply Z.leb_le; lia).
    apply hd_ones_nonneg.
  - rewrite hd_pi by exact Ht.
    assert (Hp : 0 < 2 ^ t) by (apply Z.pow_pos_nonneg; lia).
    pose proof (Z.div_mod W (2 ^ t) ltac:(lia)) as E.
    assert (Hq : 0 <= W / 2 ^ t) by (apply Z.div_pos; lia).
    rewrite E at 2. rewrite Z.add_comm, hd_ones_split;
      [|exact Ht|apply Z.mod_pos_bound; lia|exact Hq].
    pose proof (hd_ones_nonneg (W / 2 ^ t)). lia.
Qed.

Lemma hd_pi_weight t base l : forall c,
  Forall (fun s : segment => 2 <= fst s) l -> 0 <= base -> c = 1 \/ c = 3 ->
  pi_t t (seg_weight base c l) <= seg_widths l.
Proof.
  induction l as [|g l IH]; intros c F Hb Hc.
  - cbn [seg_weight seg_widths]. unfold pi_t. destruct (t <=? 0); [lia|].
    rewrite Zmod_0_l. cbn [ones]. lia.
  - inversion F as [|x y Hg Hl]. subst x y.
    cbn [seg_weight seg_widths].
    assert (Hk : 1 <= seg_k g) by (unfold seg_k; destruct (snd g); lia).
    pose proof (hd_seg_len _ F) as Hs.
    set (P := base + 3 * seg_len (g :: l) / 2).
    assert (HP : 0 <= P) by (unfold P; hd_dlia).
    set (m := 2 ^ (seg_k g + 2) - c).
    assert (Hm : 0 <= m < 2 ^ (seg_k g + 2)).
    { assert (2 ^ 2 <= 2 ^ (seg_k g + 2)) by (apply Z.pow_le_mono_r; lia).
      change (2 ^ 2) with 4 in H. unfold m. lia. }
    pose proof (count_pi_add t (m * 2 ^ P) (seg_weight base 1 l)) as A.
    pose proof (IH 1 Hl Hb (or_introl eq_refl)) as B.
    assert (C : pi_t t (m * 2 ^ P) <= seg_k g + 2).
    { assert (0 <= 2 ^ P) by (apply Z.pow_nonneg; lia).
      assert (Hmp : 0 <= m * 2 ^ P) by (apply Z.mul_nonneg_nonneg; lia).
      pose proof (hd_pi_le_ones t _ Hmp) as D.
      rewrite Z.mul_comm, hd_ones_shift in D by lia. rewrite Z.mul_comm in D.
      pose proof (hd_ones_lt (seg_k g + 2) ltac:(lia) m Hm). lia. }
    lia.
Qed.

Lemma hd_mod_mod x A B :
  0 <= A <= B -> (x mod 2 ^ B) mod 2 ^ A = x mod 2 ^ A.
Proof.
  intros H. apply Z.bits_inj'. intros k Hk.
  destruct (Z_lt_le_dec k A).
  - rewrite !Z.mod_pow2_bits_low by lia. reflexivity.
  - rewrite !Z.mod_pow2_bits_high by lia. reflexivity.
Qed.

Lemma hd_zsum_abs f c n :
  (forall i, (i < n)%nat -> Z.abs (f i) <= c) ->
  Z.abs (zsum f n) <= c * Z.of_nat n.
Proof.
  induction n as [|n IH]; intros H.
  - rewrite hd_zsum_0. lia.
  - rewrite hd_zsum_S, Nat2Z.inj_succ, Z.mul_succ_r.
    pose proof (H n (Nat.lt_succ_diag_r n)).
    assert (Z.abs (zsum f n) <= c * Z.of_nat n)
      by (apply IH; intros i Hi; apply H; lia).
    lia.
Qed.

Lemma hd_vsegs_len l :
  bounded (S l) ->
  Z.of_nat (length (vsegs (rd l))) <= 1020 * 2 ^ Z.max 0 (Z.of_nat l - 100).
Proof.
  intros Hb.
  assert (HrS : reading (S l) <> None) by (apply (hd_real _ _ Hb); lia).
  assert (Hbl : bounded l) by (apply (hd_bounded_le _ _ Hb); lia).
  destruct (hd_cstep l HrS) as (Hr & _).
  destruct (count_51_read _ _ _ (hd_ok0 l HrS) Hr (count_omega_x l Hbl))
    as (_ & H).
  assert (0 < 2 ^ Z.max 0 (Z.of_nat l - 100)) by (apply Z.pow_pos_nonneg; lia).
  assert ((length (vsegs (rd l)) <= length (read_segs (rd l)))%nat).
  { unfold vsegs. destruct (st_aux (rd l)); [apply le_n|].
    destruct (read_segs (rd l)); cbn [tl length]; lia. }
  lia.
Qed.

Lemma hd_UV_U s t T :
  origin_pt t -> bounded (t + 101) -> Z.of_nat t + 103 <= s ->
  100 * cpos (t + 100) <= 79 * Lz t ->
  22400 * Lz t - 10000 < 10000 * T <= 22400 * Lz t ->
  T <= bpos (t + 100) ->
  ones (Wv s (t + 101) (t + 100) mod 2 ^ (s + T)) < Bn (t + 101).
Proof.
  intros Ho Hb Hs H33' HT HTb. pose proof Ho as (Hrt & Hmt & _).
  assert (Hb0 : bounded (t + 100))
    by (apply (hd_bounded_le _ _ Hb); clear; lia).
  assert (Hbt : bounded t) by (apply (hd_bounded_le _ _ Hb); clear; lia).
  assert (Hr0 : reading (t + 100) <> None) by (apply len_real, Hb0).
  assert (HrS : reading (S (t + 100)) <> None)
    by (apply (hd_real _ _ Hb); clear; lia).
  pose proof (hd_Lpos t Hbt Hmt) as HL.
  pose proof (hd_small t Ho Hb0) as Hsm.
  assert (Hn2 : Z.of_nat (t + 101) + 2 <= s) by (clear - Hs; lia).
  pose proof (hd_cpos_low _ Hr0) as Hc0.
  destruct (hd_cstep _ HrS) as (Hsr & Hr1 & _).
  assert (Eb : bpos (t + 100) = cpos (t + 100) + rlen (t + 100)) by reflexivity.
  assert (EU : Wv s (t + 101) (t + 100) mod 2 ^ (s + T) =
               Zs s (t + 100) mod 2 ^ (s + T)).
  { destruct (count_23 s (t + 101) (t + 100) Hb
                (ltac:(clear; lia) : (t + 100 < t + 101)%nat) Hn2) as (E & _).
    assert (R : 0 <= s + T <= s + bpos (t + 100))
      by (clear - HT HTb HL Hs; lia).
    rewrite <- (hd_mod_mod (Wv s (t + 101) (t + 100)) (s + T)
                  (s + bpos (t + 100)) R).
    rewrite E. apply hd_mod_mod, R. }
  assert (HBS : Bn (t + 101) = 2 * (10 ^ 8 * 2 ^ Z.of_nat t)).
  { unfold Bn.
    replace (Z.max 0 (Z.of_nat (t + 101) - 100)) with (Z.succ (Z.of_nat t))
      by (clear; lia).
    rewrite Z.pow_succ_r by (clear; lia). ring. }
  assert (Ht2 : 0 < 2 ^ Z.of_nat t)
    by (apply Z.pow_pos_nonneg; [reflexivity|apply Nat2Z.is_nonneg]).
  assert (HsT : 0 <= s + T) by (clear - HT HL Hs; lia).
  rewrite EU, <- hd_pi by exact HsT. unfold Zs.
  replace (s + T) with ((s + cpos (t + 100)) + (T - cpos (t + 100)))
    by (clear; lia).
  rewrite hd_pi_shift by (clear - Hs Hc0 HT HL H33'; lia).
  assert (F : ones (xz (t + 100) mod 2 ^ (T - cpos (t + 100)))
              <= 1020 * 2 ^ Z.max 0 (Z.of_nat (t + 100) - 100) - 18).
  { apply hd_few; [exact Hb0|clear; lia|clear - HT HL H33'; lia|].
    intros r Er. rewrite Hsr in Er. injection Er as <-.
    clear - Eb HTb. lia. }
  replace (Z.max 0 (Z.of_nat (t + 100) - 100)) with (Z.of_nat t) in F
    by (clear; lia).
  unfold xz in F. rewrite HBS.
  change (10 ^ 8) with 100000000.
  set (o := ones (st_x (rd (t + 100)) mod 2 ^ (T - cpos (t + 100)))) in *.
  set (q := 2 ^ Z.of_nat t) in *. clear - F Ht2. clearbody o q. lia.
Qed.

Lemma hd_UV_V_arith X Y a n B1 B2 L :
  X <= a + (2 * n + 2 * Y) -> Y * 100 < B1 -> B1 <= B2 ->
  B2 * 10 ^ 16 < L -> 100 * a <= 79 * L -> (n + 100) * 10 ^ 20 < L -> 0 <= n ->
  1000 * X < 791 * L.
Proof.
  intros P1 Om Bm HB H33 Hsm Hn.
  change (10 ^ 16) with 10000000000000000 in *.
  change (10 ^ 20) with 100000000000000000000 in *. lia.
Qed.

Lemma hd_UV_V s t T :
  origin_pt t -> bounded (t + 101) -> Z.of_nat t + 103 <= s ->
  100 * cpos (t + 100) <= 79 * Lz t -> 0 <= s + T ->
  1000 * ones (zsum (Vt s) (t + 100) mod 2 ^ (s + T)) < 791 * Lz t.
Proof.
  intros Ho Hb Hs H33' HsT. pose proof Ho as (Hrt & Hmt & _).
  assert (Hb0 : bounded (t + 100))
    by (apply (hd_bounded_le _ _ Hb); clear; lia).
  assert (Hr0 : reading (t + 100) <> None) by (apply len_real, Hb0).
  pose proof (high_29 t (t + 101) Ho (ltac:(clear; lia) : (t <= t + 101)%nat)
                (ltac:(clear; lia) : (t + 101 <= t + 106)%nat) Hb) as HB.
  pose proof (hd_small t Ho Hb0) as Hsm.
  rewrite <- hd_pi by exact HsT.
  set (f := fun i : nat => 1020 * 2 ^ Z.max 0 (Z.of_nat i - 100)).
  assert (P1 : pi_t (s + T) (zsum (Vt s) (t + 100))
               <= zsum (fun l => (rlen l - st_j (rd (S l))) + (2 + 2 * f l))
                    (t + 100)).
  { apply hd_pi_zsum. intros l Hl.
    assert (HbSl : bounded (S l))
      by (apply (hd_bounded_le _ _ Hb0); clear - Hl; lia).
    assert (HrSl : reading (S l) <> None)
      by (apply (hd_real _ _ HbSl); clear; lia).
    assert (Hrl : reading l <> None)
      by (apply (hd_some_le _ _ HrSl); clear; lia).
    pose proof (hd_cpos_low l Hrl) as Cl.
    destruct (hd_cstep l HrSl) as (Hrr & Hr1l & _).
    assert (W : pi_t (s + T) (Vt s l) <= seg_widths (vsegs (rd l))).
    { unfold Vt. apply hd_pi_weight.
      - pose proof (hd_segs (rd l)) as F. unfold vsegs.
        destruct (st_aux (rd l)); [exact F|].
        destruct F; [constructor|assumption].
      - unfold bpos. clear - Cl Hr1l Hl Hs. lia.
      - unfold vc. destruct (st_aux (rd l)); auto. }
    destruct (coord_15 _ _ _ T (hd_next l HrSl) Hrr) as (C & _).
    pose proof (hd_vsegs_len l HbSl) as Nl.
    pose proof (hd_st_j (rd (S l))) as Hj. unfold f.
    set (o := pi_t (s + T) (Vt s l)) in *.
    set (w := seg_widths (vsegs (rd l))) in *.
    set (m := Z.of_nat (length (vsegs (rd l)))) in *.
    set (q := 2 ^ Z.max 0 (Z.of_nat l - 100)) in *.
    set (r := rlen l) in *. set (j := st_j (rd (S l))) in *.
    clear - W C Nl Hj. clearbody o w m q r j. lia. }
  rewrite !hd_zsum_add, hd_zsum_const, hd_zsum_scale in P1.
  rewrite <- (count_C_sum (t + 100) Hr0) in P1.
  pose proof (count_omega_total (t + 99)) as Om.
  replace (S (t + 99)) with (t + 100)%nat in Om by (clear; lia). fold f in Om.
  assert (Bm : Bn (t + 99) <= Bn (t + 101)).
  { unfold Bn. apply Z.mul_le_mono_nonneg_l; [discriminate|].
    apply Z.pow_le_mono_r; [reflexivity|clear; lia]. }
  apply (hd_UV_V_arith _ (zsum f (t + 100)) (cpos (t + 100))
           (Z.of_nat (t + 100)) (Bn (t + 99)) (Bn (t + 101)));
    [exact P1|exact Om|exact Bm|exact HB|exact H33'| |apply Nat2Z.is_nonneg].
  replace (Z.of_nat (t + 100) + 100) with (Z.of_nat t + 200) by (clear; lia).
  exact Hsm.
Qed.

Lemma hd_UV_d s t N :
  origin_pt t -> st_h (rd t) = mark_blank -> head33 t ->
  bounded (t + 101) -> Z.of_nat t + 103 <= s -> 0 <= N ->
  exists d,
    Z.abs d < 2 ^ (s + 81 * Lz t / 100) /\
    (2 ^ N | Wv s (t + 101) (t + 100) mod 2 ^ N
             + zsum (Vt s) (t + 100) mod 2 ^ N - Gv s (t + 101) - d).
Proof.
  intros Ho Hblank H33 Hb Hs HN. pose proof Ho as (Hrt & Hmt & _).
  set (L := Lz t).
  assert (Hb0 : bounded (t + 100))
    by (apply (hd_bounded_le _ _ Hb); clear; lia).
  assert (Hbt : bounded t) by (apply (hd_bounded_le _ _ Hb); clear; lia).
  assert (Hr0 : reading (t + 100) <> None) by (apply len_real, Hb0).
  pose proof (hd_Lpos t Hbt Hmt) as HL. fold L in HL.
  pose proof (hd_small t Ho Hb0) as Hsm. fold L in Hsm.
  assert (Hn2 : Z.of_nat (t + 101) + 2 <= s) by (clear - Hs; lia).
  assert (H33' : 100 * cpos (t + 100) <= 79 * L) by exact H33.
  set (dfun := fun l : nat =>
     dlt l * 2 ^ (s + cpos (S l)) - Zs s l mod 2 ^ (s + bpos l)).
  exists (zsum dfun (t + 100)).
  assert (Id : forall k, (k <= t + 100)%nat ->
     Wv s (t + 101) k + zsum (Vt s) k = Gv s (t + 101) + zsum dfun k).
  { induction k as [|k IH]; intros Hk.
    - unfold Wv, Gv. rewrite !hd_zsum_0. lia.
    - specialize (IH ltac:(lia)).
      destruct (count_23 s (t + 101) k Hb ltac:(lia) Hn2) as (E1 & E2).
      assert (Hbk : bounded (S k)) by (apply (hd_bounded_le _ _ Hb0); lia).
      assert (HrSk : reading (S k) <> None) by (apply (hd_real _ _ Hbk); lia).
      assert (Hrk : reading k <> None) by (apply (hd_some_le _ _ HrSk); lia).
      pose proof (hd_cpos_low k Hrk) as Ck.
      destruct (hd_cstep k HrSk) as (_ & Hr1k & _).
      assert (Hp : 0 < 2 ^ (s + bpos k))
        by (apply Z.pow_pos_nonneg; unfold bpos; lia).
      rewrite !hd_zsum_S, E2. unfold dfun at 2. rewrite <- E1.
      assert (Hp0 : 2 ^ (s + bpos k) <> 0) by (apply Z.pow_nonzero; unfold bpos; lia).
      pose proof (Z.div_mod (Wv s (t + 101) k) (2 ^ (s + bpos k)) Hp0) as D.
      clear - IH D.
      set (W := Wv s (t + 101) k) in *.
      set (Y := zsum (Vt s) k) in *.
      set (G := Gv s (t + 101)) in *.
      set (Df := zsum dfun k) in *.
      set (R := W mod 2 ^ (s + bpos k)) in *.
      set (Q := 2 ^ (s + bpos k) * (W / 2 ^ (s + bpos k))) in *.
      set (X := dlt k * 2 ^ (s + cpos (S k))) in *.
      set (V0 := Vt s k) in *.
      clearbody Q R X V0 Df G Y W. lia. }
  split.
  - set (M := 791 * L / 1000).
    assert (HM : 791 * L - 1000 < 1000 * M <= 791 * L)
      by (unfold M; hd_dlia).
    assert (A : Z.abs (zsum dfun (t + 100))
                <= (5 * 2 ^ (s + M)) * Z.of_nat (t + 100)).
    { apply hd_zsum_abs. intros l Hl.
      assert (Hbl : bounded (S l)) by (apply (hd_bounded_le _ _ Hb0); lia).
      assert (HrSl : reading (S l) <> None) by (apply (hd_real _ _ Hbl); lia).
      assert (Hrl : reading l <> None) by (apply (hd_some_le _ _ HrSl); lia).
      pose proof (hd_cpos_low l Hrl) as Cl.
      pose proof (hd_cpos_low _ HrSl) as CSl.
      destruct (hd_cstep l HrSl) as (_ & Hr1l & _).
      destruct (head_72_old t l Ho Hblank H33 Hb0 Hl) as (Bl & _). fold L in Bl.
      pose proof (hd_cle (S l) (t + 100) Hr0 ltac:(lia)) as Cm.
      pose proof (coord_12 _ _ (hd_next l HrSl)) as Hd. fold (dlt l) in Hd.
      pose proof (hd_st_j (rd (S l))) as Hj.
      assert (Hj4 : 2 ^ st_j (rd (S l)) <= 2 ^ 2)
        by (apply Z.pow_le_mono_r; lia).
      change (2 ^ 2) with 4 in Hj4.
      assert (Q1 : 2 ^ (s + cpos (S l)) <= 2 ^ (s + M))
        by (apply Z.pow_le_mono_r; lia).
      assert (Q2 : 2 ^ (s + bpos l) <= 2 ^ (s + M))
        by (apply Z.pow_le_mono_r; lia).
      assert (Q3 : 0 < 2 ^ (s + cpos (S l))) by (apply Z.pow_pos_nonneg; lia).
      assert (Q4 : 0 < 2 ^ (s + bpos l))
        by (apply Z.pow_pos_nonneg; unfold bpos; lia).
      pose proof (Z.mod_pos_bound (Zs s l) _ Q4) as Q5.
      assert (Q6 : Z.abs (dlt l * 2 ^ (s + cpos (S l)))
                   <= 4 * 2 ^ (s + cpos (S l))).
      { rewrite Z.abs_mul, (Z.abs_eq (2 ^ _)) by lia.
        apply Z.mul_le_mono_nonneg_r; lia. }
      unfold dfun.
      set (X := dlt l * 2 ^ (s + cpos (S l))) in *.
      set (R := Zs s l mod 2 ^ (s + bpos l)) in *.
      set (P1 := 2 ^ (s + cpos (S l))) in *.
      set (P2 := 2 ^ (s + bpos l)) in *.
      set (P3 := 2 ^ (s + M)) in *.
      clear - Q1 Q2 Q5 Q6. clearbody X R P1 P2 P3. lia. }
    set (n := Z.of_nat (t + 100)) in *.
    assert (Hn : 0 < 5 * n < 2 ^ (5 * n)).
    { split; [unfold n; lia|]. apply Z.pow_gt_lin_r; unfold n; lia. }
    assert (PM : 0 < 2 ^ (s + M)) by (apply Z.pow_pos_nonneg; lia).
    assert (B : (5 * n) * 2 ^ (s + M) < 2 ^ (5 * n) * 2 ^ (s + M))
      by (apply Z.mul_lt_mono_pos_r; lia).
    rewrite <- Z.pow_add_r in B by (unfold n; lia).
    assert (C : 2 ^ (5 * n + (s + M)) <= 2 ^ (s + 81 * L / 100)).
    { apply Z.pow_le_mono_r; [lia|]. unfold n. hd_dlia. }
    clear - A B C Hn PM.
    set (X := Z.abs (zsum dfun (t + 100))) in *. clearbody X.
    set (P3 := 2 ^ (s + M)) in *.
    set (P4 := 2 ^ (5 * n + (s + M))) in *.
    set (P5 := 2 ^ (s + 81 * L / 100)) in *.
    clearbody P3 P4 P5 n. lia.
  - set (U := Wv s (t + 101) (t + 100) mod 2 ^ N).
    set (V := zsum (Vt s) (t + 100) mod 2 ^ N).
    assert (E : U + V - Gv s (t + 101) - zsum dfun (t + 100) =
       (U - Wv s (t + 101) (t + 100)) + (V - zsum (Vt s) (t + 100))).
    { specialize (Id _ (le_n (t + 100))). clear - Id.
      set (W := Wv s (t + 101) (t + 100)) in *.
      set (Y := zsum (Vt s) (t + 100)) in *.
      set (G := Gv s (t + 101)) in *.
      set (D := zsum dfun (t + 100)) in *.
      clearbody W Y G D. lia. }
    rewrite E.
    assert (D : forall x m, 0 < m -> (m | x mod m - x)).
    { intros x m Hm. exists (- (x / m)). rewrite Z.mod_eq by lia. ring. }
    assert (Hp : 0 < 2 ^ N)
      by (apply Z.pow_pos_nonneg; [reflexivity|exact HN]).
    apply Z.divide_add_r; [unfold U|unfold V]; apply D, Hp.
Qed.

Lemma head_72_UV s t :
  origin_pt t -> st_h (rd t) = mark_blank -> head33 t ->
  bounded (t + 101) -> reaches (t + 101) (3752 * Lz t / 1000) ->
  Z.of_nat t + 103 <= s ->
  let L := Lz t in
  let T := 224 * L / 100 in
  let U := Wv s (t + 101) (t + 100) mod 2 ^ (s + T) in
  let V := zsum (Vt s) (t + 100) mod 2 ^ (s + T) in
  ones U < Bn (t + 101) /\ 1000 * ones V < 791 * L /\
  exists d,
    Z.abs d < 2 ^ (s + 81 * L / 100) /\
    (2 ^ (s + T) | U + V - Gv s (t + 101) - d).
Proof.
  intros Ho Hblank H33 Hb Hreach Hs L T U V.
  destruct (head_72_36 s t Ho Hblank H33 Hb Hreach Hs)
    as (_ & _ & Hb6 & _).
  fold L in Hb6.
  assert (Hbt : bounded t) by (apply (hd_bounded_le _ _ Hb); clear; lia).
  pose proof (hd_Lpos t Hbt (proj1 (proj2 Ho))) as HL. fold L in HL.
  assert (HT : 22400 * L - 10000 < 10000 * T <= 22400 * L).
  { pose proof (hd_div_b (224 * L) 100 eq_refl) as Dv. fold T in Dv.
    clear - Dv. lia. }
  assert (HTb : T <= bpos (t + 100)) by (clear - HT Hb6 HL; lia).
  assert (HsT : 0 <= s + T) by (clear - HT HL Hs; lia).
  assert (H33' : 100 * cpos (t + 100) <= 79 * L) by exact H33.
  split; [exact (hd_UV_U s t T Ho Hb Hs H33' HT HTb)|].
  split; [exact (hd_UV_V s t T Ho Hb Hs H33' HsT)|].
  exact (hd_UV_d s t (s + T) Ho Hblank H33 Hb Hs HsT).
Qed.

Lemma hd_carry U V D N w :
  0 <= D <= N -> 0 <= U < 2 ^ N -> 0 <= V < 2 ^ N ->
  Z.testbit U D = true -> (U + V) mod 2 ^ N = w -> w < 2 ^ D ->
  N - D <= ones U + ones V.
Proof.
  intros HD HU HV Hbit Hw Hlt.
  assert (PD : 0 < 2 ^ D) by (apply Z.pow_pos_nonneg; lia).
  assert (PN : 0 < 2 ^ N) by (apply Z.pow_pos_nonneg; lia).
  set (m := N - D).
  assert (Em : 2 ^ N = 2 ^ D * 2 ^ m).
  { rewrite <- Z.pow_add_r by (unfold m; lia). f_equal. unfold m. lia. }
  set (u := U / 2 ^ D). set (v := V / 2 ^ D).
  assert (Hu : Z.odd u = true).
  { unfold u. rewrite <- Z.shiftr_div_pow2 by lia.
    rewrite <- Z.testbit_odd. exact Hbit. }
  assert (HUD : 2 ^ D <= U).
  { destruct (Z_lt_le_dec U (2 ^ D)) as [G|G]; [exfalso|exact G].
    unfold u in Hu. rewrite Z.div_small in Hu by lia. discriminate. }
  pose proof (Z.mod_pos_bound (U + V) _ PN) as Bw. rewrite Hw in Bw.
  assert (E : U + V = 2 ^ N + w).
  { pose proof (Z.div_mod (U + V) (2 ^ N) ltac:(lia)) as G. rewrite Hw in G.
    assert (Q : (U + V) / 2 ^ N = 1).
    { assert (0 <= (U + V) / 2 ^ N) by (apply Z.div_pos; lia).
      assert ((U + V) / 2 ^ N < 2) by (apply Z.div_lt_upper_bound; lia).
      assert ((U + V) / 2 ^ N <> 0); [|lia].
      intros Z0. rewrite Z0 in G. lia. }
    rewrite Q in G. lia. }
  pose proof (Z.div_mod U (2 ^ D) ltac:(lia)) as DU. fold u in DU.
  pose proof (Z.div_mod V (2 ^ D) ltac:(lia)) as DV. fold v in DV.
  pose proof (Z.mod_pos_bound U _ PD) as BU.
  pose proof (Z.mod_pos_bound V _ PD) as BV.
  set (rU := U mod 2 ^ D) in *. set (rV := V mod 2 ^ D) in *.
  set (c := (rU + rV) / 2 ^ D).
  assert (Hc : 0 <= c <= 1).
  { split; [apply Z.div_pos; lia|].
    assert (c < 2) by (apply Z.div_lt_upper_bound; lia). lia. }
  assert (Sm : u + v + c = 2 ^ m).
  { assert (A : (U + V) / 2 ^ D = u + v + c).
    { replace (U + V) with ((rU + rV) + (u + v) * 2 ^ D) by lia.
      rewrite Z.div_add by lia. fold c. lia. }
    rewrite <- A, E, Em, (Z.mul_comm (2 ^ D)), Z.add_comm, Z.div_add by lia.
    rewrite Z.div_small by lia. lia. }
  assert (Hv0 : 0 <= v) by (apply Z.div_pos; lia).
  assert (Hu1 : 1 <= u).
  { assert (0 <= u) by (apply Z.div_pos; lia).
    destruct (Z.eq_dec u 0) as [Z0|]; [rewrite Z0 in Hu; discriminate|lia]. }
  assert (Om : ones (2 ^ m - 1) = m) by (apply hd_ones_pow2m1; unfold m; lia).
  assert (OU : ones u <= ones U) by (apply hd_ones_high; lia).
  assert (OV : ones v <= ones V) by (apply hd_ones_high; lia).
  assert (G : m <= ones u + ones v); [|unfold m in *; lia].
  destruct (Z.eq_dec c 1) as [C|C].
  - replace (2 ^ m - 1) with (u + v) in Om by lia.
    pose proof (hd_ones_add u v ltac:(lia) Hv0). lia.
  - replace (2 ^ m - 1) with ((u - 1) + v) in Om by lia.
    pose proof (hd_ones_add (u - 1) v ltac:(lia) Hv0) as A.
    apply Z.odd_spec in Hu. destruct Hu as (k & Ek).
    assert (Hk : 0 <= k) by lia.
    assert (O1 : ones u = ones k + 1) by (rewrite Ek; apply hd_ones_succ, Hk).
    assert (O2 : ones (u - 1) = ones k).
    { replace (u - 1) with (2 * k) by lia. apply hd_ones_double. }
    lia.
Qed.

Lemma hd_carry_end s L T b W Z0 Sv G g d B y :
  0 <= s -> 10 ^ 30 < L -> B * 10 ^ 16 < L ->
  22400 * L - 10000 < 10000 * T <= 22400 * L ->
  Z.abs (10000 * b - 22500 * L) < 6 * L ->
  1248 * L < 1000 * y -> 1000 * y < 1252 * L ->
  ones (W mod 2 ^ (s + T)) < B -> 1000 * ones (Sv mod 2 ^ (s + T)) < 791 * L ->
  Z.abs d < 2 ^ (s + 81 * L / 100) ->
  (2 ^ (s + T) | W mod 2 ^ (s + T) + Sv mod 2 ^ (s + T) - G - d) ->
  (2 ^ (s + T) | G - g) -> Z.abs g < 2 ^ (s + 1002 * L / 1000) ->
  W mod 2 ^ (s + b) = Z0 mod 2 ^ (s + b) ->
  Z.testbit Z0 (s + y - 2) = true -> False.
Proof.
  intros Hs0 HL HB HT Hb6 Hy1 Hy2 HU HV Hd Hdiv Hg Hgb C23 Hbit.
  assert (HL0 : 1000000 < L) by (clear - HL; lia).
  assert (Hbp : T <= b) by (clear - HT Hb6 HL0; lia).
  assert (Hlow : s + y - 2 < s + b) by (clear - Hy2 Hbp HT HL0; lia).
  assert (HN : 0 <= s + T) by (clear - Hs0 HT HL0; lia).
  assert (PN : 0 < 2 ^ (s + T)) by (apply Z.pow_pos_nonneg; [reflexivity|exact HN]).
  assert (Hlow2 : s + y - 2 < s + T) by (clear - Hy2 HT HL0; lia).
  assert (Hpos : 0 <= s + y - 2) by (clear - Hs0 Hy1 HL0; lia).
  assert (Ub : Z.testbit (W mod 2 ^ (s + T)) (s + y - 2) = true).
  { rewrite Z.mod_pow2_bits_low by exact Hlow2.
    rewrite <- (Z.mod_pow2_bits_low W (s + b)) by exact Hlow.
    rewrite C23, Z.mod_pow2_bits_low by exact Hlow. exact Hbit. }
  clear C23 Hbit Hlow.
  assert (BU : 0 <= W mod 2 ^ (s + T) < 2 ^ (s + T))
    by (apply Z.mod_pos_bound, PN).
  assert (BV : 0 <= Sv mod 2 ^ (s + T) < 2 ^ (s + T))
    by (apply Z.mod_pos_bound, PN).
  set (U := W mod 2 ^ (s + T)) in *. set (V := Sv mod 2 ^ (s + T)) in *.
  clearbody U V.
  set (E := s + 1003 * L / 1000).
  pose proof (hd_div_b (1003 * L) 1000 eq_refl) as D1.
  pose proof (hd_div_b (1002 * L) 1000 eq_refl) as D2.
  pose proof (hd_div_b (81 * L) 100 eq_refl) as D3.
  set (q1 := 1003 * L / 1000) in *. set (q2 := 1002 * L / 1000) in *.
  set (q3 := 81 * L / 100) in *. clearbody q1 q2 q3.
  assert (HE : 1003 * L - 1000 < 1000 * (E - s) <= 1003 * L)
    by (unfold E; clear - D1; lia).
  assert (HE0 : 0 <= E) by (unfold E; clear - Hs0 D1 HL0; lia).
  assert (HE2 : 0 <= s + q2) by (clear - Hs0 D2 HL0; lia).
  assert (H32 : s + q3 <= s + q2) by (clear - D2 D3 HL0; lia).
  assert (H2E : Z.succ (s + q2) <= E) by (unfold E; clear - D1 D2 HL0; lia).
  assert (HEN : E <= s + T) by (unfold E; clear - D1 HT HL0; lia).
  clearbody E.
  assert (PE : 2 ^ E <= 2 ^ (s + T))
    by (apply Z.pow_le_mono_r; [reflexivity|exact HEN]).
  assert (Bw : Z.abs (g + d) < 2 ^ E).
  { assert (A : 2 ^ (s + q3) <= 2 ^ (s + q2))
      by (apply Z.pow_le_mono_r; [reflexivity|exact H32]).
    assert (C : 2 ^ (Z.succ (s + q2)) <= 2 ^ E)
      by (apply Z.pow_le_mono_r; [reflexivity|exact H2E]).
    rewrite Z.pow_succ_r in C by exact HE2.
    set (p1 := 2 ^ (s + q3)) in *.
    set (p2 := 2 ^ (s + q2)) in *. set (p3 := 2 ^ E) in *.
    clear - A C Hd Hgb. clearbody p1 p2 p3. lia. }
  assert (Ew : (U + V) mod 2 ^ (s + T) = (g + d) mod 2 ^ (s + T)).
  { assert (D : (2 ^ (s + T) | (U + V) - (g + d))).
    { replace (U + V - (g + d)) with ((U + V - G - d) + (G - g)) by ring.
      apply Z.divide_add_r; assumption. }
    destruct D as (k & Ek).
    replace (U + V) with ((g + d) + k * 2 ^ (s + T)) by (rewrite <- Ek; ring).
    apply Z.mod_add. apply Z.pow_nonzero; [discriminate|exact HN]. }
  clear Hdiv Hg Hd Hgb.
  destruct (Z_lt_le_dec (g + d) 0) as [Neg|Pos].
  - assert (Ev : (g + d) mod 2 ^ (s + T) = 2 ^ (s + T) + (g + d)).
    { rewrite <- (Z.mod_add (g + d) 1)
        by (apply Z.pow_nonzero; [discriminate|exact HN]).
      rewrite Z.mul_1_l, Z.mod_small; [ring|].
      set (p3 := 2 ^ E) in *. set (p4 := 2 ^ (s + T)) in *.
      clear - Bw PE Neg. clearbody p3 p4. lia. }
    set (q := 2 ^ (s + T - E) - 1).
    assert (HNE : 0 <= s + T - E) by (clear - HEN; lia).
    assert (Pq : 0 < 2 ^ (s + T - E))
      by (apply Z.pow_pos_nonneg; [reflexivity|exact HNE]).
    assert (Sp : 2 ^ (s + T) + (g + d) = (2 ^ E + (g + d)) + 2 ^ E * q).
    { unfold q. rewrite Z.mul_sub_distr_l, <- Z.pow_add_r by assumption.
      replace (E + (s + T - E)) with (s + T) by ring. ring. }
    assert (R0 : 0 <= 2 ^ E + (g + d) < 2 ^ E).
    { set (p3 := 2 ^ E) in *. clear - Bw Neg. clearbody p3. lia. }
    assert (Hq : 0 <= q) by (unfold q; clear - Pq; lia).
    assert (Om : ones ((U + V) mod 2 ^ (s + T)) =
                 ones (2 ^ E + (g + d)) + (s + T - E)).
    { rewrite Ew, Ev, Sp, (hd_ones_split E HE0 _ q R0 Hq).
      unfold q. rewrite hd_ones_pow2m1 by exact HNE. reflexivity. }
    pose proof (count_pi_add (s + T) U V) as A.
    rewrite !(hd_pi (s + T)) in A by exact HN.
    rewrite (Z.mod_small U), (Z.mod_small V) in A by assumption.
    pose proof (hd_ones_nonneg (2 ^ E + (g + d))) as O0.
    set (o1 := ones ((U + V) mod 2 ^ (s + T))) in *.
    set (o2 := ones (2 ^ E + (g + d))) in *.
    set (oU := ones U) in *. set (oV := ones V) in *.
    clear - Om A O0 HU HV HB HE HT HL0.
    clearbody o1 o2 oU oV. lia.
  - assert (Ev : (g + d) mod 2 ^ (s + T) = g + d).
    { apply Z.mod_small. set (p3 := 2 ^ E) in *. set (p4 := 2 ^ (s + T)) in *.
      clear - Bw PE Pos. clearbody p3 p4. lia. }
    assert (HD : E <= s + y - 2) by (clear - HE Hy1 HL0; lia).
    assert (HD0 : 0 <= s + y - 2 <= s + T) by (clear - Hpos Hlow2; lia).
    assert (Lt : g + d < 2 ^ (s + y - 2)).
    { assert (A : 2 ^ E <= 2 ^ (s + y - 2))
        by (apply Z.pow_le_mono_r; [reflexivity|exact HD]).
      set (p3 := 2 ^ E) in *. set (p5 := 2 ^ (s + y - 2)) in *.
      clear - A Bw. clearbody p3 p5. lia. }
    pose proof (hd_carry U V (s + y - 2) (s + T) (g + d) HD0 BU BV Ub
                  (eq_trans Ew Ev) Lt) as C.
    set (oU := ones U) in *. set (oV := ones V) in *.
    clear - C HU HV HB HT HL0 Hy2.
    clearbody oU oV. lia.
Qed.

Lemma head_72_second t :
  origin_pt t -> st_h (rd t) = mark_blank -> head33 t ->
  bounded (t + 101) -> stops (t + 101) 3752 1000 (Lz t).
Proof.
  intros Ho Hblank H33 Hb. pose proof Ho as (Hrt & Hmt & _).
  apply hd_stops; [lia|]. intros R.
  assert (Hbt : bounded t) by (apply (hd_bounded_le _ _ Hb); lia).
  pose proof (hd_Lpos t Hbt Hmt) as HL.
  pose proof (high_29 t (t + 101) Ho ltac:(lia) ltac:(lia) Hb) as HB.
  set (s := Z.of_nat t + 103).
  assert (Hs : Z.of_nat t + 103 <= s) by (unfold s; lia).
  assert (Hs0 : 0 <= s) by (unfold s; lia).
  assert (Hn2 : Z.of_nat (t + 101) + 2 <= s) by (unfold s; lia).
  clearbody s.
  destruct (head_72_36 s t Ho Hblank H33 Hb R Hs)
    as (_ & _ & Hb6 & _ & y & _ & Hy1 & Hy2 & _ & Hbit).
  destruct (head_72_UV s t Ho Hblank H33 Hb R Hs)
    as (HU & HV & d & Hd & Hdiv).
  destruct (head_72_G_mod s t Ho Hblank Hb Hs) as (g & Hg & Hgb).
  cbv zeta in Hdiv, Hg, HU, HV.
  destruct (count_23 s (t + 101) (t + 100) Hb (ltac:(clear; lia) : (t + 100 < t + 101)%nat)
              Hn2) as (C23 & _).
  assert (HT : 22400 * Lz t - 10000 < 10000 * (224 * Lz t / 100) <= 22400 * Lz t).
  { pose proof (hd_div_b (224 * Lz t) 100 eq_refl) as Dv. clear - Dv.
    set (q := 224 * Lz t / 100) in *. set (L := Lz t) in *. clearbody q L. lia. }
  exact (hd_carry_end s (Lz t) (224 * Lz t / 100) (bpos (t + 100))
           (Wv s (t + 101) (t + 100)) (Zs s (t + 100))
           (zsum (Vt s) (t + 100)) (Gv s (t + 101)) g d (Bn (t + 101)) y
           Hs0 HL HB HT Hb6 Hy1 Hy2 HU HV Hd Hdiv Hg Hgb C23 Hbit).
Qed.

Lemma head_72_next t i' :
  origin_pt t -> st_h (rd t) = mark_blank -> head33 t ->
  next_main t i' -> bounded (i' + 100) -> head33 i'.
Proof.
  intros Ho Hblank H33 Hn Hb. pose proof Ho as (Hrt & Hmt & _).
  assert (Hi : (i' = S t \/ i' = S (S t))%nat).
  { destruct Hn as (_ & _ & _ & [E|(E & _)]); auto. }
  assert (Hbi : bounded i') by (apply (hd_bounded_le _ _ Hb); lia).
  assert (Hn0 : next_main (t + 0) i') by (rewrite Nat.add_0_r; exact Hn).
  pose proof (high_27_next t 0 i' (hd_S_0 _ Ho) ltac:(lia) Hn0 Hbi) as HL'.
  destruct hd_tab as (_ & _ & _ & T1 & _). rewrite T1 in HL'.
  assert (Hbt : bounded t) by (apply (hd_bounded_le _ _ Hbi); lia).
  pose proof (hd_Lpos t Hbt Hmt) as HL.
  unfold head33. destruct Hi as [E|E]; subst i'.
  - assert (Hb0 : bounded (t + 100)) by (apply (hd_bounded_le _ _ Hb); lia).
    assert (C : 1000 * cpos (S (t + 100)) < 3751 * Lz t).
    { apply hd_stops_C; [lia|apply (hd_bounded_le _ _ Hb); lia|].
      apply head_72_first; assumption. }
    replace (S t + 100)%nat with (S (t + 100)) by lia. lia.
  - assert (Hb1 : bounded (t + 101)) by (apply (hd_bounded_le _ _ Hb); lia).
    assert (C : 1000 * cpos (S (t + 101)) < 3752 * Lz t).
    { apply hd_stops_C; [lia|apply (hd_bounded_le _ _ Hb); lia|].
      apply head_72_second; assumption. }
    replace (S (S t) + 100)%nat with (S (t + 101)) by lia. lia.
Qed.

Lemma head_init : bounded 100 /\ cpos 100 = 104 /\ head33 0.
Proof.
  split; [|split].
  - intros i Hi.
    destruct (init_readings i Hi) as (w & w' & r & E & _ & Er & Hlt).
    exists w, r. split; [exact E|]. split; [exact Er|].
    assert (Hri : reading i <> None) by congruence.
    pose proof (hd_Mle 0 i Hri (Nat.le_0_l i)) as G.
    assert (Ew : Mz i = st_M w) by (unfold Mz, rd; rewrite E; reflexivity).
    rewrite Ew in G. pose proof hd_M0 as M0.
    set (m0 := Mz 0) in *. clearbody m0. clear - G M0 Hlt. lia.
  - unfold cpos. rewrite init_C100. reflexivity.
  - unfold head33. change (0 + 100)%nat with 100%nat.
    unfold cpos. rewrite init_C100. unfold Lz.
    rewrite (proj1 (proj2 (proj2 (proj2 hd_reading0)))). clear. unfold L0. lia.
Qed.

Lemma head_33 t : origin_pt t -> bounded (t + 100) -> head33 t.
Proof.
  induction t as [t IH] using (well_founded_induction lt_wf). intros Ho Hb.
  destruct (Nat.eq_dec t 0) as [E|Ht]; [rewrite E; apply head_init|].
  destruct (hd_prev_origin t Ho Ht) as (p & Hp & Hn & Hblank).
  pose proof Hn as (Hpm & _).
  pose proof Ho as (Hrt & _ & _).
  assert (Hrp : reading p <> None) by (apply (hd_some_le _ _ Hrt); lia).
  destruct (hd_group p Hrp Hpm) as (t0 & Et & HS).
  set (m := zc p) in *. clearbody m.
  assert (H0 : head33 t0).
  { apply IH; [lia|apply (hd_S_origin _ _ HS)|].
    apply (hd_bounded_le _ _ Hb). lia. }
  rewrite Et in Hn, Hblank.
  destruct (le_lt_dec 6 m) as [Hm|Hm].
  - apply (head_71_long_next t0 m t); assumption.
  - destruct (Nat.eq_dec m 0) as [E|E].
    + rewrite E, Nat.add_0_r in Hn, Hblank.
      apply (head_72_next t0 t); try assumption. apply (hd_S_origin _ _ HS).
    + apply (head_71_short t0 m t); try assumption; lia.
Qed.

Lemma hd_stop50 i num den L :
  stops i num den L -> 0 < den -> num <= 50 * den -> 0 <= L ->
  exists b, pos_b i = Some b /\ b < 50 * L.
Proof.
  intros (b & E & H) Hd Hn HL. exists b. split; [exact E|].
  apply (Z.mul_lt_mono_pos_l den); [exact Hd|].
  assert (num * L <= (50 * den) * L) by (apply Z.mul_le_mono_nonneg_r; lia).
  lia.
Qed.

Lemma head_unit n :
  bounded n -> (100 <= n)%nat ->
  exists t b, is_main t /\ (t + 100 <= n)%nat /\ pos_b n = Some b /\
    b < 50 * Lz t.
Proof.
  intros Hb Hn.
  set (m0 := (n - 100)%nat).
  assert (Hr0 : reading m0 <> None) by (apply (hd_real _ _ Hb); unfold m0; lia).
  assert (Hp : exists p d, (d <= 1)%nat /\ n = (p + 100 + d)%nat /\ is_main p /\
                 reading p <> None /\ (d = 1%nat -> st_h (rd p) = mark_blank)).
  { destruct (st_aux (rd m0)) eqn:Ha.
    - destruct (hd_aux m0 Hr0 Ha) as (k & Ek & Hbl & Hm & _).
      exists k, 1%nat. split; [lia|]. split; [unfold m0 in Ek; lia|].
      split; [exact Hm|]. split; [apply (hd_some_le _ _ Hr0); lia|].
      intros _. exact Hbl.
    - exists m0, 0%nat. split; [lia|]. split; [unfold m0; lia|].
      split; [exact Ha|]. split; [exact Hr0|]. discriminate. }
  clear Hr0. clearbody m0. clear m0.
  destruct Hp as (p & d & Hd & En & Hpm & Hrp & Hdb).
  destruct (hd_group p Hrp Hpm) as (t0 & Et & HS).
  set (z := zc p) in *. clearbody z.
  pose proof (hd_S_origin _ _ HS) as Ho. pose proof Ho as (_ & Hm0 & _).
  assert (Hb0 : bounded (t0 + 100)) by (apply (hd_bounded_le _ _ Hb); lia).
  assert (Hbt : bounded t0) by (apply (hd_bounded_le _ _ Hb); lia).
  pose proof (head_33 t0 Ho Hb0) as H33.
  pose proof (hd_Lpos t0 Hbt Hm0) as HL0.
  assert (Fin : forall u num den,
     is_main u -> bounded u -> (u + 100 <= n)%nat ->
     stops n num den (Lz u) -> 0 < den -> num <= 50 * den ->
     exists t b, is_main t /\ (t + 100 <= n)%nat /\ pos_b n = Some b /\
       b < 50 * Lz t).
  { intros u num den Hu Hbu Hun Hs Hden Hnum.
    pose proof (hd_Lpos u Hbu Hu) as HLu.
    destruct (hd_stop50 _ _ _ _ Hs Hden Hnum ltac:(lia)) as (b & E & Hlt).
    exists u, b. hd_conj; assumption. }
  destruct (le_lt_dec 6 z) as [Hz|Hz].
  - assert (Hbp : bounded p) by (apply (hd_bounded_le _ _ Hb); lia).
    rewrite Et in Hpm, Hbp, Hdb.
    destruct (Nat.eq_dec d 0) as [E|E].
    + assert (En' : n = (t0 + z + 100)%nat) by lia.
      apply (Fin (t0 + z)%nat 1 1); try assumption; try lia.
      rewrite En'. apply head_71_long_read; try assumption.
      rewrite <- En'. exact Hb.
    + assert (En' : n = (t0 + z + 101)%nat) by lia.
      assert (Hbl : st_h (rd (t0 + z)) = mark_blank) by (apply Hdb; lia).
      assert (Hbn : bounded (t0 + z + 101)) by (rewrite <- En'; exact Hb).
      pose proof (head_71_long_second t0 z HS Hz Hbl H33 Hbn) as (b & Eb & Hlt).
      destruct (high_28 t0 z HS Hz Hbp) as (_ & K2 & _).
      pose proof (hd_Lpos _ Hbp Hpm) as HLp.
      exists (t0 + z)%nat, b. rewrite En'.
      split; [exact Hpm|]. split; [lia|]. split; [exact Eb|]. lia.
  - assert (Go : forall k num den, n = (t0 + k)%nat -> (100 <= k)%nat ->
       stops (t0 + k) num den (Lz t0) -> 0 < den -> num <= 50 * den ->
       exists t b, is_main t /\ (t + 100 <= n)%nat /\ pos_b n = Some b /\
         b < 50 * Lz t).
    { intros k num den Ek Hk Hs Hden Hnum. apply (Fin t0 num den); try assumption.
      - lia.
      - rewrite Ek. exact Hs. }
    assert (Bk : forall k, n = (t0 + k)%nat -> bounded (t0 + k)).
    { intros k Ek. rewrite <- Ek. exact Hb. }
    assert (HSz : forall k, (k <= z)%nat -> S_run t0 k).
    { intros k Hk. apply (hd_S_le _ _ _ HS Hk). }
    assert (Hz6 : (z = 0 \/ z = 1 \/ z = 2 \/ z = 3 \/ z = 4 \/ z = 5)%nat)
      by lia.
    assert (Hd2 : (d = 0 \/ d = 1)%nat) by lia.
    destruct Hz6 as [E|[E|[E|[E|[E|E]]]]]; destruct Hd2 as [F|F].
    + assert (Ek : n = (t0 + 100)%nat) by lia.
      assert (Ep : p = t0) by lia.
      destruct (hd_main_mark p Hrp Hpm) as [Hs|Hs]; rewrite Ep in Hs, Hrp.
      * assert (HS1 : S_run t0 1).
        { apply hd_S_snoc; [apply hd_S_0, Ho| | |]; rewrite Nat.add_0_r;
            assumption. }
        apply (Go 100%nat 224 100); try assumption; try lia.
        apply head_a1; [exact HS1|exact H33|apply Bk, Ek].
      * apply (Go 100%nat 3751 1000); try assumption; try lia.
        apply head_72_first; [exact Ho|exact Hs|exact H33|apply Bk, Ek].
    + assert (Ek : n = (t0 + 101)%nat) by lia.
      assert (Ep : p = t0) by lia.
      assert (Hs : st_h (rd t0) = mark_blank) by (rewrite <- Ep; apply Hdb, F).
      apply (Go 101%nat 3752 1000); try assumption; try lia.
      apply head_72_second; [exact Ho|exact Hs|exact H33|apply Bk, Ek].
    + assert (Ek : n = (t0 + 101)%nat) by lia.
      apply (Go 101%nat 224 100); try assumption; try lia.
      apply head_a2; [apply HSz; lia|exact H33|apply Bk, Ek].
    + assert (Ek : n = (t0 + 102)%nat) by lia.
      apply (Go 102%nat 48 10); try assumption; try lia.
      apply head_a3; [apply HSz; lia|exact H33|apply Bk, Ek].
    + assert (Ek : n = (t0 + 102)%nat) by lia.
      apply (Go 102%nat 48 10); try assumption; try lia.
      apply head_a3; [apply HSz; lia|exact H33|apply Bk, Ek].
    + assert (Ek : n = (t0 + 103)%nat) by lia.
      apply (Go 103%nat 725 100); try assumption; try lia.
      apply head_a4; [apply HSz; lia|exact H33|apply Bk, Ek].
    + assert (Ek : n = (t0 + 103)%nat) by lia.
      apply (Go 103%nat 725 100); try assumption; try lia.
      apply head_a4; [apply HSz; lia|exact H33|apply Bk, Ek].
    + assert (Ek : n = (t0 + 104)%nat) by lia.
      apply (Go 104%nat 99 10); try assumption; try lia.
      apply head_a5; [apply HSz; lia|exact H33|apply Bk, Ek].
    + assert (Ek : n = (t0 + 104)%nat) by lia.
      apply (Go 104%nat 99 10); try assumption; try lia.
      apply head_a5; [apply HSz; lia|exact H33|apply Bk, Ek].
    + assert (Ek : n = (t0 + 105)%nat) by lia.
      apply (Go 105%nat 28 1); try assumption; try lia.
      apply head_a6; [apply HSz; lia|exact H33|apply Bk, Ek].
    + assert (Ek : n = (t0 + 105)%nat) by lia.
      apply (Go 105%nat 28 1); try assumption; try lia.
      apply head_a6; [apply HSz; lia|exact H33|apply Bk, Ek].
    + assert (Ek : n = (t0 + 106)%nat) by lia.
      apply (Go 106%nat 46 1); try assumption; try lia.
      apply head_a7; [apply HSz; lia|exact H33|apply Bk, Ek].
Qed.

Lemma hd_M_big_arith x m y :
  0 <= x -> 2 ^ x * m <= 10 * y -> 10 ^ 31 < m -> x * 10 ^ 31 <= 10 * y.
Proof.
  intros Hx H Hm. pose proof (Z.pow_gt_lin_r 2 x eq_refl Hx) as P.
  change (10 ^ 31) with 10000000000000000000000000000000 in *.
  assert (x * 10000000000000000000000000000000 <= 2 ^ x * m).
  { apply Z.mul_le_mono_nonneg; [exact Hx|apply Z.lt_le_incl, P|discriminate|].
    apply Z.lt_le_incl, Hm. }
  apply (Z.le_trans _ _ _ H0 H).
Qed.

Lemma hd_step_arith Mt Mn Lt Kt c r b P n :
  10 ^ 31 < Mt -> Lt = Mt - Kt -> 1 <= Kt -> b = c + r -> b < 50 * Lt ->
  - n <= c -> 2 ^ 100 <= P -> P * Mt <= 10 * Mn -> n * 10 ^ 31 <= 10 * Mn ->
  r * 10 ^ 12 <= Mn.
Proof.
  intros M1 E HK Eb Hlt Hc HP A B.
  assert (A' : 2 ^ 100 * Mt <= 10 * Mn).
  { apply (Z.le_trans _ (P * Mt)); [|exact A].
    apply Z.mul_le_mono_nonneg_r; [|exact HP].
    apply Z.lt_le_incl. apply (Z.lt_trans _ (10 ^ 31)); [reflexivity|exact M1]. }
  change (2 ^ 100) with 1267650600228229401496703205376 in A'.
  change (10 ^ 31) with 10000000000000000000000000000000 in *.
  change (10 ^ 12) with 1000000000000.
  lia.
Qed.

Lemma head_step n : bounded n -> (100 <= n)%nat -> length_ok n.
Proof.
  intros Hb Hn.
  destruct (head_unit n Hb Hn) as (t & b & Hm & Htn & Eb & Hlt).
  assert (Hrn : reading n <> None) by (apply len_real, Hb).
  destruct (hd_pos_b_some n b Hrn Eb) as (Ebb & Er).
  exists (rd n), (rlen n). split; [apply hd_rd, Hrn|]. split; [exact Er|].
  change (st_M (rd n)) with (Mz n).
  assert (Hbt : bounded t) by (apply (hd_bounded_le _ _ Hb); clear - Htn; lia).
  assert (Etn : (t + (n - t))%nat = n) by (clear - Htn; lia).
  assert (Hb1 : bounded (t + (n - t))) by (rewrite Etn; exact Hb).
  pose proof (len_21 t (n - t) Hb1) as A. rewrite Etn in A.
  pose proof (len_21 0 n Hb) as B. change (0 + n)%nat with n in B.
  pose proof (hd_M_big_arith (Z.of_nat n) (Mz 0) (Mz n) (Nat2Z.is_nonneg n)
                B hd_M0) as B'.
  pose proof (hd_cpos_low n Hrn) as C.
  destruct (hd_L t Hbt Hm) as (M1 & _ & _ & _ & M5).
  assert (P100 : 2 ^ 100 <= 2 ^ Z.of_nat (n - t)).
  { apply Z.pow_le_mono_r; [reflexivity|]. clear - Htn Hn. lia. }
  exact (hd_step_arith (Mz t) (Mz n) (Lz t) (Kz t) (cpos n) (rlen n) b
           (2 ^ Z.of_nat (n - t)) (Z.of_nat n)
           M1 M5 (hd_K (rd t)) Ebb Hlt C P100 A B').
Qed.

Lemma head_all n : length_ok n.
Proof.
  induction n as [n IH] using (well_founded_induction lt_wf).
  destruct (le_lt_dec 100 n) as [H|H].
  - apply head_step; [exact IH|exact H].
  - apply head_init, H.
Qed.

Theorem w28_readings n : reading_from_first n <> None.
Proof.
  intros H.
  assert (G : reading n <> None).
  { destruct (head_all n) as (z & r & E & _). congruence. }
  apply G. rewrite hd_reading_def. apply hd_from_first, H.
Qed.
