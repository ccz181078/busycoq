From BusyCoq Require Import W28Defs W28Init.
From Coq Require Import ZArith List Bool Lia.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.

Definition read_segs (z : reading_start) : list segment :=
  match parse (st_A z) with
  | Some (l, _) => l
  | None => []
  end.

Definition rd_q (z : reading_start) : Z := seg_len (read_segs z).
Definition rd_D (z : reading_start) : Z := read_D (st_M z) (read_segs z).
Definition rd_e (z : reading_start) : Z := read_e (read_segs z).
Definition rd_eta (z : reading_start) : Z := seg_eta (read_segs z).
Definition rd_l (z : reading_start) : Z := st_p z - rd_q z.

Definition top_plus (z z' : reading_start) : Z :=
  match st_h z with
  | mark_blank =>
    if st_aux z'
    then 2 ^ (rd_D z - 1) - (if Z.even (rd_e z) then 2 ^ st_p z' else 0)
    else 2 ^ (rd_D z + 1)
  | _ => 2 ^ (rd_D z + 1)
  end.

Definition top_minus (z : reading_start) : Z :=
  match st_h z with
  | mark_S => 12 * 2 ^ rd_l z
  | mark_H => 4 * 2 ^ rd_l z
  | mark_blank => 0
  end.

Definition ret_T (z z' : reading_start) : Z := top_plus z z' - top_minus z.

Definition ret_delta (z z' : reading_start) : Z :=
  match st_h z with
  | mark_blank => if st_aux z' then 1 - (rd_eta z + 1) / 2 else 1
  | _ => 5 - 2 * rd_eta z
  end.

Fixpoint seg_weight (base c : Z) (l : list segment) : Z :=
  match l with
  | [] => 0
  | s :: t =>
    (2 ^ (seg_k s + 2) - c) * 2 ^ (base + 3 * seg_len l / 2) + seg_weight base 1 t
  end.

Definition seg_head (base c : Z) (l : list segment) : Z :=
  match l with
  | [] => 0
  | s :: _ => (2 ^ (seg_k s + 2) - c) * 2 ^ (base + 3 * seg_len l / 2)
  end.

Definition vsegs (z : reading_start) : list segment :=
  if st_aux z then read_segs z else tl (read_segs z).

Definition vc (z : reading_start) : Z := if st_aux z then 3 else 1.

Fixpoint seg_widths (l : list segment) : Z :=
  match l with
  | [] => 0
  | s :: t => seg_k s + 2 + seg_widths t
  end.

Fixpoint seg_overlap (base t : Z) (l : list segment) : Z :=
  match l with
  | [] => 0
  | s :: rest =>
    let P := base + 3 * seg_len l / 2 in
    Z.max 0 (Z.min (P + seg_k s + 2) t - P) + seg_overlap base t rest
  end.

Definition rd (i : nat) : reading_start :=
  match reading i with
  | Some z => z
  | None => first_start
  end.

Definition cpos (i : nat) : Z :=
  match pos_C i with
  | Some c => c
  | None => 0
  end.

Definition rlen (i : nat) : Z :=
  match st_r (rd i) with
  | Some r => r
  | None => 0
  end.

Definition bpos (i : nat) : Z := cpos i + rlen i.

Definition Zs (s : Z) (i : nat) : Z := 2 ^ (s + cpos i) * st_x (rd i).

Definition dlt (i : nat) : Z := ret_delta (rd i) (rd (S i)).

Definition Tplus (s : Z) (i : nat) : Z :=
  top_plus (rd i) (rd (S i)) * 2 ^ (s + cpos (S i)).

Definition Tminus (s : Z) (i : nat) : Z :=
  top_minus (rd i) * 2 ^ (s + cpos (S i)).

Definition head_term (s : Z) (i : nat) : Z :=
  if st_aux (rd i) then 0 else seg_head (s + bpos i - 1) 3 (read_segs (rd i)).

Definition Gstar (s : Z) (i : nat) : Z := Tplus s i - Tminus s i - head_term s i.

Definition Vt (s : Z) (i : nat) : Z :=
  seg_weight (s + bpos i - 1) (vc (rd i)) (vsegs (rd i)).

Definition segs_even (l : list segment) : Prop :=
  Forall (fun s => 2 <= fst s /\ Z.even (fst s) = true) l.

Lemma segs_even_len l :
  segs_even l -> 0 <= seg_len l /\ Z.even (seg_len l) = true.
Proof.
  induction 1 as [|[d s] t [H2 He] _ [IH0 IHe]]; cbn [seg_len fst] in *.
  - split; [lia | reflexivity].
  - split; [lia |]. now rewrite Z.even_add, He, IHe.
Qed.

Lemma seg_len_app l1 l2 : seg_len (l1 ++ l2) = seg_len l1 + seg_len l2.
Proof.
  induction l1 as [|[d s] t IH]; cbn [seg_len app]; lia.
Qed.

Lemma segs_even_cons_len s t : segs_even (s :: t) -> 2 <= seg_len (s :: t).
Proof.
  intro H. inversion H as [|a b [H2 _] Ht]; subst.
  destruct (segs_even_len t Ht) as [H0 _].
  destruct s as [d q]. cbn [seg_len fst] in *. lia.
Qed.

Lemma nu2_pos_dec p :
  0 <= nu2_pos p /\
  exists o, Z.odd o = true /\ 0 < o /\ Zpos p = 2 ^ nu2_pos p * o.
Proof.
  induction p as [p _|p [IH0 [o [Ho [Hp He]]]]|]; cbn [nu2_pos].
  - split; [lia |]. exists (Zpos p~1). repeat split; lia.
  - split; [lia |]. exists o. repeat split; try assumption.
    rewrite Z.pow_add_r, Pos2Z.inj_xO, He by lia. change (2 ^ 1) with 2. ring.
  - split; [lia |]. exists 1. repeat split; lia.
Qed.

Lemma nu2_dec a :
  0 < a ->
  0 <= nu2 a /\ exists o, Z.odd o = true /\ 0 < o /\ a = 2 ^ nu2 a * o.
Proof.
  destruct a as [|p|p]; intro H; try lia. exact (nu2_pos_dec p).
Qed.

Lemma nu2_double b : 0 < b -> nu2 (2 * b) = 1 + nu2 b.
Proof.
  destruct b; intro H; try lia. reflexivity.
Qed.

Lemma nu2_shift k o :
  0 <= k -> 0 < o -> Z.odd o = true -> nu2 (2 ^ k * o) = k.
Proof.
  intros Hk Ho Hodd. revert k Hk. apply natlike_ind.
  - rewrite Z.pow_0_r, Z.mul_1_l.
    destruct o as [|[p|p|]|p]; try reflexivity; discriminate.
  - intros k Hk IH.
    rewrite Z.pow_succ_r, <- Z.mul_assoc by assumption.
    rewrite nu2_double, IH; [lia |].
    apply Z.mul_pos_pos; [apply Z.pow_pos_nonneg; lia | assumption].
Qed.

Lemma odd_part a :
  0 < a -> a / 2 ^ nu2 a * 2 ^ nu2 a = a /\ Z.odd (a / 2 ^ nu2 a) = true.
Proof.
  intro Ha. destruct (nu2_dec a Ha) as [H0 [o [Ho [_ He]]]].
  assert (Hq : a / 2 ^ nu2 a = o).
  { rewrite He at 1. rewrite Z.mul_comm. apply Z.div_mul.
    apply Z.pow_nonzero; lia. }
  rewrite Hq. split; [lia | assumption].
Qed.

Lemma parse_pos_spec :
  forall n z l u,
    0 <= z -> Z.even z = true -> parse_pos n z = Some (l, u) ->
    exists d s t,
      l = (d, s) :: t /\ segs_even l /\
      (seg_eta l = 1 \/ seg_eta l = 4) /\
      (t <> [] -> s = qd1) /\
      nu2_pos n + z = d - 2 + match s with qd2 => 1 | _ => 0 end /\
      Zpos n * 2 ^ z / 2 ^ seg_len l = u /\
      (forall pre sg post,
          l = pre ++ sg :: post -> pre <> [] ->
          Z.testbit (Zpos n * 2 ^ z) (seg_len pre - 2) = true).
Proof.
  fix IH 1. intros n z l u Hz Hev H.
  assert (Hz2 : Z.even (z + 2) = true) by (now rewrite Z.even_add, Hev).
  assert (Hpow : 0 < 2 ^ z) by (apply Z.pow_pos_nonneg; lia).
  assert (Single :
    forall s m r, s <> qd1 -> 0 <= r < 4 -> Zpos n = m * 4 + r ->
      nu2_pos n + z = z + 2 - 2 + match s with qd2 => 1 | _ => 0 end ->
      l = [(z + 2, s)] -> u = m ->
      exists d s0 t,
        l = (d, s0) :: t /\ segs_even l /\
        (seg_eta l = 1 \/ seg_eta l = 4) /\
        (t <> [] -> s0 = qd1) /\
        nu2_pos n + z = d - 2 + match s0 with qd2 => 1 | _ => 0 end /\
        Zpos n * 2 ^ z / 2 ^ seg_len l = u /\
        (forall pre sg post,
            l = pre ++ sg :: post -> pre <> [] ->
            Z.testbit (Zpos n * 2 ^ z) (seg_len pre - 2) = true)).
  { intros s m r Hs Hr Hn Hnu Hl Hu.
    exists (z + 2), s, []. subst l u. repeat split.
    - constructor; [split; [cbn [fst]; lia | exact Hz2] | constructor].
    - destruct s; [congruence | now left | now right].
    - congruence.
    - exact Hnu.
    - cbn [seg_len]. rewrite Z.add_0_r, Z.pow_add_r by lia.
      rewrite (Z.mul_comm (2 ^ z)), Z.div_mul_cancel_r by lia.
      change (2 ^ 2) with 4. rewrite Hn, Z.div_add_l, Z.div_small by lia. lia.
    - intros pre sg post Heq Hpre.
      destruct pre as [|a [|b pre]]; [congruence | discriminate | discriminate]. }
  destruct n as [[m|m|]|[m|m|]|]; cbn [parse_pos] in H; try discriminate H.
  - injection H as <- <-.
    apply (Single qd3 (Zpos m) 3); try reflexivity; try discriminate;
      cbn [nu2_pos]; lia.
  - destruct (parse_pos m 0) as [[l' u']|] eqn:E; [|discriminate H].
    injection H as <- <-.
    destruct (IH m 0 l' u' (Z.le_refl 0) eq_refl E)
      as (d & s & t & Hl & Hse & Heta & _ & _ & Hu & Hbit).
    rewrite Z.pow_0_r, Z.mul_1_r in Hu, Hbit.
    assert (Hn : Zpos m~0~1 = Zpos m * 4 + 1) by lia.
    exists (z + 2), qd1, l'.
    assert (Hse' : segs_even ((z + 2, qd1) :: l')).
    { constructor; [split; [cbn [fst]; lia | exact Hz2] | exact Hse]. }
    repeat split.
    + exact Hse'.
    + subst l'. exact Heta.
    + cbn [nu2_pos]. lia.
    + destruct (segs_even_len l' Hse) as [Hlen _].
      cbn [seg_len]. rewrite Z.pow_add_r by lia.
      rewrite <- Z.div_div by (try apply Z.pow_pos_nonneg; lia).
      rewrite Z.pow_add_r by lia.
      rewrite (Z.mul_comm (2 ^ z)), Z.div_mul_cancel_r by lia.
      change (2 ^ 2) with 4. rewrite Hn, Z.div_add_l by lia.
      change (1 / 4) with 0. now rewrite Z.add_0_r.
    + intros pre sg post Heq Hpre.
      destruct pre as [|a pre']; [congruence |].
      cbn [app] in Heq. injection Heq as <- Heq.
      cbn [seg_len]. rewrite Z.mul_pow2_bits by lia.
      replace (z + 2 + seg_len pre' - 2 - z) with (seg_len pre') by lia.
      destruct pre' as [|b pre''].
      * cbn [seg_len]. rewrite Hn.
        replace (Zpos m * 4 + 1) with (2 * (Zpos m * 2) + 1) by lia.
        apply Z.testbit_odd_0.
      * assert (H2 : 2 <= seg_len (b :: pre'')).
        { apply segs_even_cons_len. rewrite Heq in Hse.
          apply Forall_app in Hse. exact (proj1 Hse). }
        replace (seg_len (b :: pre''))
          with (seg_len (b :: pre'') - 2 + 2) at 1 by lia.
        rewrite <- Z.div_pow2_bits by lia.
        change (2 ^ 2) with 4. rewrite Hn, Z.div_add_l by lia.
        change (1 / 4) with 0. rewrite Z.add_0_r.
        apply (Hbit _ sg post); [exact Heq | discriminate].
  - injection H as <- <-.
    apply (Single qd3 0 3); try reflexivity; try discriminate;
      cbn [nu2_pos]; lia.
  - injection H as <- <-.
    apply (Single qd2 (Zpos m) 2); try reflexivity; try discriminate;
      cbn [nu2_pos]; lia.
  - destruct (IH m (z + 2) l u ltac:(lia) Hz2 H)
      as (d & s & t & Hl & Hse & Heta & Hs & Hnu & Hu & Hbit).
    assert (Hn : Zpos m~0~0 * 2 ^ z = Zpos m * 2 ^ (z + 2)).
    { rewrite Z.pow_add_r by lia. change (2 ^ 2) with 4.
      replace (Zpos m~0~0) with (4 * Zpos m) by lia. ring. }
    exists d, s, t. rewrite Hn. repeat split; try assumption.
    cbn [nu2_pos]. lia.
  - injection H as <- <-.
    apply (Single qd2 0 2); try reflexivity; try discriminate;
      cbn [nu2_pos]; lia.
Qed.

Lemma parse_spec a l u :
  parse a = Some (l, u) ->
  0 < a /\
  exists d s t,
    l = (d, s) :: t /\ segs_even l /\
    (seg_eta l = 1 \/ seg_eta l = 4) /\
    (t <> [] -> s = qd1) /\
    nu2 a = d - 2 + match s with qd2 => 1 | _ => 0 end /\
    a / 2 ^ seg_len l = u /\
    (forall pre sg post,
        l = pre ++ sg :: post -> pre <> [] ->
        Z.testbit a (seg_len pre - 2) = true).
Proof.
  destruct a as [|p|p]; cbn [parse]; intro H; try discriminate H.
  split; [lia |].
  destruct (parse_pos_spec p 0 l u (Z.le_refl 0) eq_refl H)
    as (d & s & t & Hl & Hse & Heta & Hs & Hnu & Hu & Hbit).
  rewrite Z.pow_0_r, Z.mul_1_r in Hu, Hbit. rewrite Z.add_0_r in Hnu.
  exists d, s, t. repeat split; assumption.
Qed.

Lemma parse_bounds a l u :
  parse a = Some (l, u) -> segs_even l /\ 2 <= seg_len l /\ nu2 a < seg_len l.
Proof.
  intro H.
  destruct (parse_spec _ _ _ H) as (_ & d & s & t & Hl & Hse & _ & _ & Hnu & _).
  split; [exact Hse |].
  assert (Ht : segs_even t) by (rewrite Hl in Hse; now inversion Hse).
  destruct (segs_even_len t Ht) as [Ht0 _].
  split.
  - rewrite Hl in Hse |- *. exact (segs_even_cons_len _ _ Hse).
  - rewrite Hl. cbn [seg_len]. rewrite Hnu. destruct s; lia.
Qed.

Lemma read_inv z o :
  read z = Some o ->
  exists l u,
    parse (st_A z) = Some (l, u) /\
    o = ReadResult (seg_len l) u (read_D (st_M z) l) (read_e l) /\
    seg_len l < st_p z.
Proof.
  unfold read. destruct (parse (st_A z)) as [[l u]|]; [|discriminate].
  destruct (_ && _) eqn:E; [|discriminate].
  intro H. injection H as <-. exists l, u. repeat split.
  rewrite !andb_true_iff in E. destruct E as [[[_ E] _] _].
  now apply Z.ltb_lt.
Qed.

Lemma next_inv z z' :
  next z = Some z' ->
  exists l u,
    start_ok z = true /\
    read z =
      Some (ReadResult (seg_len l) u (read_D (st_M z) l) (read_e l)) /\
    parse (st_A z) = Some (l, u) /\
    seg_len l < st_p z /\
    next_raw z (ReadResult (seg_len l) u (read_D (st_M z) l) (read_e l)) =
      Some z'.
Proof.
  unfold next. destruct (start_ok z) eqn:Hok; [|discriminate].
  destruct (read z) as [o|] eqn:Hr; [|discriminate].
  destruct (next_raw z o) as [w|] eqn:Hn; [|discriminate].
  destruct (start_in_range w); [|discriminate].
  intro H. injection H as <-.
  destruct (read_inv _ _ Hr) as (l & u & Hp & Ho & Hq). subst o.
  exists l, u. repeat split; assumption.
Qed.

Lemma read_segs_parse z l u : parse (st_A z) = Some (l, u) -> read_segs z = l.
Proof.
  unfold read_segs. now intros ->.
Qed.

Lemma st_r_parse z l u :
  parse (st_A z) = Some (l, u) ->
  st_r z = Some (if st_aux z then seg_len l else seg_len l - nu2 (st_A z)).
Proof.
  intro H. unfold st_r, st_q, st_K. rewrite H. cbn [option_map fst].
  destruct (st_aux z); f_equal; lia.
Qed.

Lemma st_x_plain z :
  st_aux z = false -> st_x z = st_A z / 2 ^ nu2 (st_A z).
Proof.
  intro H. unfold st_x, st_K. rewrite H. do 2 f_equal. lia.
Qed.

Lemma seg_sum_even l : segs_even l -> forall c, Z.even (seg_sum c l) = true.
Proof.
  induction 1 as [|s t Hs Ht IH]; intro c; [reflexivity |].
  cbn [seg_sum]. rewrite Z.even_add, IH, Z.even_mul, Z.even_pow; [reflexivity |].
  assert (H2 : 2 <= seg_len (s :: t)).
  { apply segs_even_cons_len. now constructor. }
  apply Z.div_str_pos. lia.
Qed.

Lemma seg_weight_sum base c l :
  0 <= base -> segs_even l -> seg_weight base c l = seg_sum c l * 2 ^ base.
Proof.
  intros Hb H. revert c.
  induction H as [|s t Hs Ht IH]; intro c; [reflexivity |].
  cbn [seg_weight seg_sum]. rewrite IH.
  destruct (segs_even_len (s :: t)) as [H0 _]; [now constructor |].
  rewrite (Z.pow_add_r 2 base) by (try apply Z.div_pos; lia).
  ring.
Qed.

Lemma reading_succ i :
  reading (S i) = match reading i with Some z => next z | None => None end.
Proof.
  unfold reading, reading_from_first. rewrite Nat.add_succ_r.
  apply Nat.iter_succ.
Qed.

Lemma rd_reading i z : reading i = Some z -> rd i = z.
Proof.
  unfold rd. now intros ->.
Qed.

Lemma ret_inv d v a z' :
  ret d v a = Some z' ->
  st_aux z' = false /\ st_x z' = 2 ^ (d + 1) - 2 * v + 1.
Proof.
  unfold ret. destruct (_ && _) eqn:E; [|discriminate].
  intro H. injection H as <-. split; [reflexivity |].
  rewrite !andb_true_iff in E. destruct E as [[[[[Hv Hvd] HJ] _] HA] _].
  apply Z.ltb_lt in Hv, HA. apply Z.leb_le in Hvd, HJ.
  assert (Hd : 0 <= d).
  { destruct (Z.neg_nonneg_cases d) as [Hn|Hn]; [|exact Hn].
    rewrite (Z.pow_neg_r 2 d Hn) in Hvd. lia. }
  rewrite st_x_plain by reflexivity.
  unfold ret_start in *. cbn [st_A] in *.
  set (o := 2 ^ (d + 1) - 2 * v + 1) in *.
  assert (Hpow : 0 < 2 ^ (ret_J a - 1)) by (apply Z.pow_pos_nonneg; lia).
  assert (Ho : 0 < o) by (apply (Z.mul_pos_cancel_l _ _ Hpow); exact HA).
  assert (Hodd : Z.odd o = true).
  { unfold o. rewrite Z.pow_add_r by lia. change (2 ^ 1) with 2.
    replace (2 ^ d * 2 - 2 * v + 1) with (1 + 2 * (2 ^ d - v)) by ring.
    now rewrite Z.odd_add_mul_2. }
  rewrite nu2_shift by (try assumption; lia).
  rewrite Z.mul_comm. apply Z.div_mul. lia.
Qed.

Lemma seg_widths_le l :
  segs_even l -> seg_widths l <= seg_len l + 2 * Z.of_nat (length l).
Proof.
  induction 1 as [|[d s] t [H2 _] _ IH]; [cbn [seg_widths seg_len length]; lia |].
  cbn [seg_widths seg_len length fst] in *. rewrite Nat2Z.inj_succ.
  unfold seg_k. cbn [fst snd]. destruct s; lia.
Qed.

Lemma seg_overlap_widths base t l :
  segs_even l -> seg_overlap base t l <= seg_widths l.
Proof.
  induction 1 as [|[d s] r [H2 _] _ IH]; [cbn [seg_overlap seg_widths]; lia |].
  cbn [fst] in H2.
  assert (Hk : 0 <= seg_k (d, s) + 2).
  { unfold seg_k. cbn [fst snd]. destruct s; lia. }
  cbn [seg_overlap seg_widths]. lia.
Qed.

Lemma seg_overlap_cut base t l :
  segs_even l ->
  3 * (seg_overlap base t l - 2 * Z.of_nat (length l)) <=
  2 * Z.max 0 (t - base).
Proof.
  induction 1 as [|s r Hs Hr IH]; [cbn [seg_overlap length]; lia |].
  assert (Hc : segs_even (s :: r)) by (now constructor).
  destruct (segs_even_len _ Hc) as [_ Hev].
  apply Z.even_spec in Hev. destruct Hev as [h Hh].
  assert (H3 : 3 * seg_len (s :: r) / 2 = 3 * h).
  { rewrite Hh. replace (3 * (2 * h)) with (3 * h * 2) by ring.
    apply Z.div_mul. lia. }
  destruct (Z_lt_le_dec (base + 3 * h) t) as [Hlt|Hge].
  - pose proof (seg_overlap_widths base t _ Hc).
    pose proof (seg_widths_le _ Hc). lia.
  - cbn [seg_overlap length]. rewrite H3, Nat2Z.inj_succ. lia.
Qed.

Lemma coord_reading_prev i :
  reading (S i) <> None ->
  exists z z', reading i = Some z /\ reading (S i) = Some z' /\ next z = Some z'.
Proof.
  rewrite reading_succ. destruct (reading i) as [z|]; [|congruence].
  destruct (next z) as [z'|] eqn:E; [|congruence].
  intros _. exists z, z'. repeat split; assumption.
Qed.

Lemma coord_r_pos z z' :
  next z = Some z' ->
  exists r, st_r z = Some r /\ 1 <= r /\ (st_aux z = true -> 2 <= r).
Proof.
  intro H. destruct (next_inv _ _ H) as (l & u & _ & _ & Hp & _).
  destruct (parse_bounds _ _ _ Hp) as (_ & H2 & Hnu).
  eexists. split; [exact (st_r_parse _ _ _ Hp) |].
  destruct (st_aux z); split; intros; try lia; discriminate.
Qed.

Lemma coord_pos i :
  reading i <> None -> pos_C i = Some (cpos i) /\ - Z.of_nat i <= cpos i.
Proof.
  induction i as [|i IH]; intro H.
  - split; [reflexivity |]. unfold cpos. cbn [pos_C]. lia.
  - destruct (coord_reading_prev i H) as (z & z' & Hz & Hz' & Hn).
    destruct IH as [Hc Hle]; [congruence |].
    destruct (coord_r_pos _ _ Hn) as (r & Hr & H1 & _).
    assert (E : pos_C (S i) = Some (cpos i + r - st_j z')).
    { cbn [pos_C]. rewrite Hc, Hz, Hz', Hr. reflexivity. }
    assert (E' : cpos (S i) = cpos i + r - st_j z').
    { unfold cpos at 1. now rewrite E. }
    rewrite E'. split; [exact E |].
    unfold st_j. destruct (st_aux z'); lia.
Qed.

Lemma coord_C_step i :
  reading (S i) <> None ->
  st_r (rd i) = Some (rlen i) /\ cpos (S i) = bpos i - st_j (rd (S i)).
Proof.
  intro H. destruct (coord_reading_prev i H) as (z & z' & Hz & Hz' & Hn).
  destruct (coord_pos i) as [Hc _]; [congruence |].
  destruct (coord_r_pos _ _ Hn) as (r & Hr & _).
  assert (Hlen : rlen i = r).
  { unfold rlen. now rewrite (rd_reading _ _ Hz), Hr. }
  split; [now rewrite (rd_reading _ _ Hz), Hlen |].
  unfold bpos. rewrite Hlen, (rd_reading _ _ Hz').
  unfold cpos at 1. cbn [pos_C]. rewrite Hc, Hz, Hz', Hr. reflexivity.
Qed.

Lemma coord_x_scale z :
  st_aux z = false -> 0 < st_A z ->
  st_A z = 2 ^ (st_K z - 1) * st_x z /\ Z.odd (st_x z) = true /\ 1 <= st_K z.
Proof.
  intros Haux HA. destruct (nu2_dec _ HA) as [H0 _].
  destruct (odd_part _ HA) as [He Hodd].
  rewrite st_x_plain by assumption. unfold st_K.
  replace (1 + nu2 (st_A z) - 1) with (nu2 (st_A z)) by lia.
  repeat split; [lia | assumption | lia].
Qed.

Lemma coord_u z o r :
  start_ok z = true -> read z = Some o -> st_r z = Some r ->
  res_u o = st_x z / 2 ^ r.
Proof.
  intros _ Hr Hst.
  destruct (read_inv _ _ Hr) as (l & u & Hp & -> & _). cbn [res_u].
  rewrite (st_r_parse _ _ _ Hp) in Hst. injection Hst as <-.
  destruct (parse_spec _ _ _ Hp) as (HA & d & s & t & _ & _ & _ & _ & _ & <- & _).
  destruct (parse_bounds _ _ _ Hp) as (_ & _ & Hnu).
  destruct (nu2_dec _ HA) as [H0 _].
  destruct (st_aux z) eqn:Haux.
  - unfold st_x. now rewrite Haux.
  - rewrite st_x_plain by assumption.
    rewrite Z.div_div by (try apply Z.pow_pos_nonneg; lia).
    rewrite <- Z.pow_add_r by lia. do 2 f_equal. lia.
Qed.

Lemma coord_eta z z' :
  next z = Some z' ->
  (rd_eta z = 1 \/ rd_eta z = 4) /\ (Z.even (rd_e z) = true <-> rd_eta z = 4).
Proof.
  intro H. destruct (next_inv _ _ H) as (l & u & _ & _ & Hp & _).
  destruct (parse_spec _ _ _ Hp) as (_ & d & s & t & _ & Hse & Heta & _).
  unfold rd_eta, rd_e, read_e. rewrite (read_segs_parse _ _ _ Hp).
  split; [exact Heta |].
  rewrite Z.even_add, (seg_sum_even _ Hse).
  destruct Heta as [-> | ->]; cbn; split; congruence.
Qed.

Lemma coord_11_x z z' r :
  next z = Some z' -> st_r z = Some r ->
  st_x z' =
    2 ^ st_j z' * (st_x z / 2 ^ r) + ret_delta z z' + ret_T z z'
    - 2 ^ st_j z' * (rd_e z - rd_eta z) / 2.
Proof.
  intros H Hst.
  destruct (next_inv _ _ H) as (l & u & Hok & Hread & Hp & Hq & Hn).
  pose proof (coord_u _ _ _ Hok Hread Hst) as Hu. cbn [res_u] in Hu.
  rewrite <- Hu.
  destruct (coord_eta _ _ H) as [Heta Heven].
  destruct (parse_spec _ _ _ Hp) as (_ & d & s & t & _ & Hse & _).
  pose proof (seg_sum_even _ Hse 3) as HE.
  apply Z.even_spec in HE. destruct HE as [h Hh].
  unfold ret_delta, ret_T, top_plus, top_minus, rd_eta, rd_e, rd_D, rd_l, rd_q,
    read_e in *.
  rewrite (read_segs_parse _ _ _ Hp) in *. rewrite Hh in *.
  unfold next_raw in Hn. cbn [res_q res_u res_D res_e] in Hn.
  assert (Half : forall k, k * (seg_eta l + 2 * h - seg_eta l) / 2 = k * h).
  { intro k. replace (k * (seg_eta l + 2 * h - seg_eta l)) with (k * h * 2)
      by ring. apply Z.div_mul. lia. }
  rewrite Half. revert Hn. destruct (st_h z); intro Hn.
  - set (Y := blank_Y (read_D (st_M z) l) u (seg_eta l + 2 * h)) in *.
    cbv zeta in Hn.
    destruct (_ && _ && _) eqn:G; [|discriminate Hn].
    destruct (Z.even (seg_eta l + 2 * h)) eqn:Ee.
    + injection Hn as <-. cbn [st_aux st_p].
      unfold st_j, st_x. cbn [st_aux st_A].
      assert (E4 : seg_eta l = 4) by (now apply Heven).
      unfold Y, blank_Y. rewrite E4. change ((4 + 1) / 2) with 2.
      replace ((4 + 2 * h + 1) / 2) with (h + 2)
        by (Z.to_euclidean_division_equations; lia).
      rewrite Z.pow_0_r. lia.
    + assert (E1 : seg_eta l = 1).
      { destruct Heta as [E1|E4]; [exact E1 |].
        apply Heven in E4. congruence. }
      revert Hn.
      destruct (Z.log2 Y =? read_D (st_M z) l - 1); intro Hn.
      * injection Hn as <-. cbn [st_aux st_p].
        unfold st_j, st_x. cbn [st_aux st_A].
        unfold Y, blank_Y. rewrite E1. change ((1 + 1) / 2) with 1.
        replace ((1 + 2 * h + 1) / 2) with (h + 1)
          by (Z.to_euclidean_division_equations; lia).
        rewrite Z.pow_0_r. lia.
      * destruct (ret_inv _ _ _ _ Hn) as [Haux' Hx'].
        unfold st_j. rewrite Haux', Hx'.
        unfold Y, blank_Y.
        replace ((seg_eta l + 2 * h + 1) / 2) with (h + 1)
          by (rewrite E1; Z.to_euclidean_division_equations; lia).
        replace (read_D (st_M z) l + 1 + 1) with (read_D (st_M z) l + 2) by lia.
        assert (P1 : 2 ^ (read_D (st_M z) l + 1) = 2 * 2 ^ read_D (st_M z) l
                     /\ 2 ^ (read_D (st_M z) l + 2) = 4 * 2 ^ read_D (st_M z) l
                     /\ 2 ^ read_D (st_M z) l = 2 * 2 ^ (read_D (st_M z) l - 1)).
        { assert (HD : 1 <= read_D (st_M z) l).
          { pose proof (Z.log2_nonneg Y).
            rewrite !andb_true_iff, orb_true_iff, !Z.eqb_eq in G.
            destruct G as [_ [G|G]]; lia. }
          repeat split.
          - rewrite Z.pow_add_r by lia. change (2 ^ 1) with 2. ring.
          - rewrite Z.pow_add_r by lia. change (2 ^ 2) with 4. ring.
          - rewrite <- Z.pow_succ_r by lia. f_equal. lia. }
        change (2 ^ 2) with 4. lia.
  - destruct (ret_inv _ _ _ _ Hn) as [Haux' Hx'].
    unfold st_j. rewrite Haux', Hx'. change (2 ^ 2) with 4.
    assert (Hl : 2 ^ (st_p z - seg_len l + 2) = 4 * 2 ^ (st_p z - seg_len l)).
    { rewrite Z.pow_add_r by lia. change (2 ^ 2) with 4. ring. }
    lia.
  - destruct (_ <? _); [|discriminate Hn].
    destruct (ret_inv _ _ _ _ Hn) as [Haux' Hx'].
    unfold st_j. rewrite Haux', Hx'. change (2 ^ 2) with 4. lia.
Qed.

Lemma coord_11 s i :
  reading (S i) <> None -> Z.of_nat i + 2 <= s ->
  Zs s (S i) =
    2 ^ (s + bpos i) * (Zs s i / 2 ^ (s + bpos i))
    + dlt i * 2 ^ (s + cpos (S i)) + Gstar s i - Vt s i.
Proof.
  cbv zeta. intros H Hs.
  destruct (coord_reading_prev i H) as (z & z' & Hz & Hz' & Hn).
  destruct (coord_pos i) as [_ Hci]; [congruence |].
  destruct (coord_pos (S i) H) as [_ Hci'].
  rewrite Nat2Z.inj_succ in Hci'.
  destruct (coord_C_step i H) as [Hst Hstep].
  unfold Zs, dlt, Gstar, Tplus, Tminus, head_term, Vt, vc, vsegs.
  unfold bpos in *.
  rewrite (rd_reading _ _ Hz), (rd_reading _ _ Hz') in *.
  set (c := cpos i) in *. set (c' := cpos (S i)) in *. set (r := rlen i) in *.
  destruct (coord_r_pos _ _ Hn) as (r' & Hr' & Hr1 & _).
  assert (Er : r' = r) by congruence. rewrite Er in Hr1. clear r' Hr' Er.
  pose proof (coord_11_x _ _ _ Hn Hst) as Hx.
  destruct (next_inv _ _ Hn) as (l & u & _ & _ & Hp & _).
  destruct (parse_spec _ _ _ Hp) as (_ & d & q & t & Hl & Hse & _).
  pose proof (seg_sum_even _ Hse 3) as HE.
  apply Z.even_spec in HE. destruct HE as [h Hh].
  unfold rd_e, rd_eta, read_e, ret_T in Hx.
  rewrite (read_segs_parse _ _ _ Hp) in *.
  replace (2 ^ st_j z' * (seg_eta l + seg_sum 3 l - seg_eta l))
    with (2 ^ st_j z' * h * 2) in Hx by (rewrite Hh; ring).
  rewrite Z.div_mul in Hx by lia.
  assert (Hj : 0 <= st_j z' <= 2).
  { unfold st_j. destruct (st_aux z'); lia. }
  assert (Hquot : 2 ^ (s + c) * st_x z / 2 ^ (s + (c + r)) = st_x z / 2 ^ r).
  { rewrite Z.add_assoc, (Z.pow_add_r 2 (s + c) r) by lia.
    apply Z.div_mul_cancel_l; apply Z.pow_nonzero; lia. }
  rewrite Hquot.
  set (base := s + (c + r) - 1) in *.
  assert (Hbase : 0 <= base) by (unfold base; lia).
  assert (Hsum :
    (if st_aux z then 0 else seg_head base 3 l) +
    seg_weight base (if st_aux z then 3 else 1) (if st_aux z then l else tl l)
    = seg_sum 3 l * 2 ^ base).
  { rewrite <- (seg_weight_sum base 3 l Hbase Hse).
    destruct (st_aux z); [reflexivity |]. rewrite Hl. reflexivity. }
  assert (Hpow : 2 ^ (s + (c + r)) = 2 ^ st_j z' * 2 ^ (s + c')).
  { rewrite <- Z.pow_add_r by lia. f_equal. lia. }
  assert (Hpow' : 2 * 2 ^ base = 2 ^ st_j z' * 2 ^ (s + c')).
  { rewrite <- Hpow, <- Z.pow_succ_r by assumption. f_equal. unfold base. lia. }
  rewrite Hpow, Hx.
  rewrite Hh in Hsum.
  replace (2 * h * 2 ^ base) with (h * (2 ^ st_j z' * 2 ^ (s + c'))) in Hsum
    by (rewrite <- Hpow'; ring).
  set (hd := if st_aux z then 0 else seg_head base 3 l) in *.
  set (v := seg_weight base _ _) in *.
  replace (top_plus z z' * 2 ^ (s + c') - top_minus z * 2 ^ (s + c') - hd) with
    ((top_plus z z' - top_minus z) * 2 ^ (s + c') - hd) by ring.
  replace v with (h * (2 ^ st_j z' * 2 ^ (s + c')) - hd) by lia.
  ring.
Qed.

Lemma coord_12 z z' :
  next z = Some z' -> - 2 ^ st_j z' <= ret_delta z z' < 2 ^ st_j z'.
Proof.
  intro H. destruct (coord_eta _ _ H) as [Heta _].
  destruct (next_inv _ _ H) as (l & u & _ & _ & Hp & _ & Hn).
  unfold next_raw in Hn. cbn [res_q res_u res_D res_e] in Hn.
  unfold ret_delta, st_j. revert Hn. destruct (st_h z); intro Hn.
  - cbv zeta in Hn. destruct (_ && _ && _); [|discriminate Hn].
    revert Hn. destruct (Z.even _);
      [|destruct (_ =? read_D (st_M z) l - 1)]; intro Hn.
    + injection Hn as <-. cbn [st_aux]. change (2 ^ 0) with 1.
      destruct Heta as [-> | ->]; cbn; lia.
    + injection Hn as <-. cbn [st_aux]. change (2 ^ 0) with 1.
      destruct Heta as [-> | ->]; cbn; lia.
    + destruct (ret_inv _ _ _ _ Hn) as [-> _]. change (2 ^ 2) with 4. lia.
  - destruct (ret_inv _ _ _ _ Hn) as [-> _]. change (2 ^ 2) with 4.
    destruct Heta as [-> | ->]; lia.
  - destruct (_ <? _); [|discriminate Hn].
    destruct (ret_inv _ _ _ _ Hn) as [-> _]. change (2 ^ 2) with 4.
    destruct Heta as [-> | ->]; lia.
Qed.

Lemma coord_13 s i :
  reading (S i) <> None -> st_aux (rd i) = false -> Z.of_nat i + 2 <= s ->
  let P := bpos i - 1 + 3 * rd_q (rd i) / 2 in
  let Q := P + st_K (rd i) + 2 in
  head_term s i = 2 ^ (s + Q) - 3 * 2 ^ (s + P).
Proof.
  cbv zeta. intros H Haux Hs.
  destruct (coord_reading_prev i H) as (z & z' & Hz & _ & Hn).
  destruct (coord_pos i) as [_ Hci]; [congruence |].
  destruct (coord_C_step i H) as [Hst _].
  destruct (coord_r_pos _ _ Hn) as (r & Hr & Hr1 & _).
  rewrite (rd_reading _ _ Hz) in *.
  assert (Er : rlen i = r) by congruence.
  destruct (next_inv _ _ Hn) as (l & u & _ & _ & Hp & _).
  destruct (parse_spec _ _ _ Hp) as (HA & d & q & t & Hl & Hse & _ & _ & Hnu & _).
  destruct (nu2_dec _ HA) as [H0 _].
  unfold head_term, rd_q. rewrite (rd_reading _ _ Hz), Haux.
  rewrite (read_segs_parse _ _ _ Hp).
  assert (HK : seg_k (d, q) = st_K z).
  { unfold seg_k, st_K. cbn [fst snd]. rewrite Hnu. destruct q; lia. }
  assert (HK0 : 0 <= st_K z) by (unfold st_K; lia).
  destruct (segs_even_len _ Hse) as [Hlen _].
  set (L := seg_len l) in *.
  assert (Hh : seg_head (s + bpos i - 1) 3 l =
               (2 ^ (st_K z + 2) - 3) * 2 ^ (s + bpos i - 1 + 3 * L / 2)).
  { unfold L. rewrite Hl. cbn [seg_head]. rewrite HK. reflexivity. }
  rewrite Hh.
  assert (HP : 0 <= s + (bpos i - 1 + 3 * L / 2)).
  { unfold bpos. rewrite Er.
    assert (0 <= 3 * L / 2) by (apply Z.div_pos; lia). lia. }
  replace (s + bpos i - 1 + 3 * L / 2) with (s + (bpos i - 1 + 3 * L / 2))
    by lia.
  replace (s + (bpos i - 1 + 3 * L / 2 + st_K z + 2))
    with (st_K z + 2 + (s + (bpos i - 1 + 3 * L / 2))) by lia.
  rewrite (Z.pow_add_r 2 (st_K z + 2)) by lia. ring.
Qed.

Lemma coord_14 z z' pre sg post r :
  next z = Some z' -> st_r z = Some r ->
  read_segs z = pre ++ sg :: post ->
  (st_aux z = false -> pre <> []) ->
  let Sv := seg_len (sg :: post) in
  2 <= Sv /\ Z.even Sv = true /\ 0 <= r - Sv < r /\
  (pre = [] -> st_aux z = true /\ Sv = r) /\
  (pre <> [] -> Z.testbit (st_x z) (r - Sv - 2) = true).
Proof.
  cbv zeta. intros H Hst Hsegs Hpre.
  destruct (next_inv _ _ H) as (l & u & _ & _ & Hp & _).
  rewrite (read_segs_parse _ _ _ Hp) in Hsegs.
  rewrite (st_r_parse _ _ _ Hp) in Hst. injection Hst as <-.
  destruct (parse_spec _ _ _ Hp)
    as (HA & d & q & t & Hl & Hse & _ & Hs & Hnu & _ & Hbit).
  destruct (parse_bounds _ _ _ Hp) as (_ & H2 & Hnul).
  destruct (nu2_dec _ HA) as [H0 _].
  assert (Hboth : segs_even pre /\ segs_even (sg :: post)).
  { rewrite Hsegs in Hse. now apply Forall_app in Hse. }
  destruct Hboth as [Hepre Hepost].
  pose proof (segs_even_cons_len _ _ Hepost) as HS2.
  destruct (segs_even_len _ Hepost) as [_ HSe].
  assert (Hlen : seg_len l = seg_len pre + seg_len (sg :: post)).
  { rewrite Hsegs. apply seg_len_app. }
  set (Sv := seg_len (sg :: post)) in *.
  assert (Hfirst : pre <> [] -> nu2 (st_A z) = d - 2 /\ d <= seg_len pre
                                /\ 2 <= seg_len pre).
  { intro Hne. destruct pre as [|a pre']; [congruence |].
    rewrite Hl in Hsegs. cbn [app] in Hsegs. injection Hsegs as <- Ht.
    assert (Eq : q = qd1).
    { apply Hs. rewrite Ht. destruct pre'; discriminate. }
    rewrite Eq in Hnu.
    pose proof (segs_even_cons_len _ _ Hepre) as Hp2.
    assert (Hp' : segs_even pre') by (now inversion Hepre).
    destruct (segs_even_len _ Hp') as [Hp0 _].
    cbn [seg_len] in *. lia. }
  assert (Hnil : pre = [] -> st_aux z = true /\ seg_len l = Sv).
  { intro E. split.
    - destruct (st_aux z); [reflexivity |]. now elim Hpre.
    - rewrite Hlen, E. reflexivity. }
  assert (Hdec : pre = [] \/ pre <> []).
  { destruct pre; [now left | right; discriminate]. }
  assert (Hr : 0 <= (if st_aux z then seg_len l else seg_len l - nu2 (st_A z))
                    - Sv).
  { destruct Hdec as [E|E].
    - destruct (Hnil E) as [-> ->]. lia.
    - destruct (Hfirst E) as (F1 & F2 & F3). destruct (st_aux z); lia. }
  split; [exact HS2 |]. split; [exact HSe |]. split; [lia |]. split.
  - intro E. destruct (Hnil E) as [Ha El]. rewrite Ha. now split.
  - intro E. destruct (Hfirst E) as (F1 & F2 & F3).
    pose proof (Hbit _ _ _ Hsegs E) as Hb.
    destruct (st_aux z) eqn:Haux.
    + unfold st_x. rewrite Haux.
      replace (seg_len l - Sv - 2) with (seg_len pre - 2) by lia. exact Hb.
    + rewrite st_x_plain by assumption.
      rewrite Z.div_pow2_bits by lia.
      replace (seg_len l - nu2 (st_A z) - Sv - 2 + nu2 (st_A z))
        with (seg_len pre - 2) by lia.
      exact Hb.
Qed.

Lemma coord_15 z z' r t :
  next z = Some z' -> st_r z = Some r ->
  let n := Z.of_nat (length (vsegs z)) in
  seg_widths (vsegs z) <= r + 2 * n /\
  seg_overlap (r - 1) t (vsegs z) - 2 * n <= r /\
  3 * (seg_overlap (r - 1) t (vsegs z) - 2 * n) <= 2 * Z.max 0 (t - r + 1).
Proof.
  cbv zeta. intros H Hst.
  destruct (next_inv _ _ H) as (l & u & _ & _ & Hp & _).
  rewrite (st_r_parse _ _ _ Hp) in Hst. injection Hst as <-.
  destruct (parse_spec _ _ _ Hp)
    as (HA & d & q & t' & Hl & Hse & _ & _ & Hnu & _).
  destruct (parse_bounds _ _ _ Hp) as (_ & H2 & Hnul).
  unfold vsegs. rewrite (read_segs_parse _ _ _ Hp).
  set (r := if st_aux z then seg_len l else seg_len l - nu2 (st_A z)).
  set (v := if st_aux z then l else tl l).
  assert (Hv : segs_even v /\ seg_len v <= r).
  { unfold v, r. destruct (st_aux z).
    - split; [assumption | lia].
    - rewrite Hl in Hse |- *. cbn [tl seg_len]. split; [now inversion Hse |].
      rewrite Hnu. destruct q; lia. }
  destruct Hv as [Hev Hlen].
  pose proof (seg_widths_le _ Hev) as Hw.
  pose proof (seg_overlap_widths (r - 1) t _ Hev) as Ho.
  pose proof (seg_overlap_cut (r - 1) t _ Hev) as Hc.
  repeat split; lia.
Qed.
