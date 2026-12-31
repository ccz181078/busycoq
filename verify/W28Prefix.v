From BusyCoq Require Import W28Defs W28Sparse.
From Coq Require Import ZArith NArith List Bool Lia.
Import ListNotations.
Close Scope sym_scope.
Local Open Scope Z_scope.
Local Open Scope list_scope.

Definition sfirst : sstart := SStart 6 (sofZ 6) mark_S 5 false.

Definition sj (z : sstart) : Z := if saux z then 0 else 2.

Definition siter (n : nat) : option sstart :=
  Nat.iter n
    (fun o => match o with Some z => snext z | None => None end)
    (Some sfirst).

Fixpoint rows (n : nat) (c : Z) (z : sstart) : list (sstart * Z) :=
  (z, c) ::
  match n with
  | O => []
  | S n' =>
    match snext z, sr z with
    | Some z', Some r => rows n' (c + r - sj z') z'
    | _, _ => []
    end
  end.

Definition row_ok (p : sstart * Z) : bool :=
  let z := fst p in
  let c := snd p in
  (length (sA z) <=? 1000)%nat && (length (sx z) <=? 1000)%nat &&
  spos (sA z) && (Z.abs c <? 1000) &&
  match sr z with Some r => r <? 1000 | None => false end &&
  (saux z ||
   ((sp z =? sM z - 1) && sleb (spw (sM z - 5)) (sA z) &&
    sleb (spw (sL z - 4)) (sx z) && sleb (sx z) (spw (sL z)))).

Definition origin_ok (z : sstart) : bool :=
  negb (saux z) &&
  match sh z with mark_S => true | _ => false end &&
  spos (sA z) &&
  (sL z =? 15546348936670800582926032451279) &&
  (sK z =? 23319523405006200874389048676890) &&
  (spi (9999 * sL z / 10000) (sx z) =? 8742546176177142889167185949213) &&
  (10 ^ 31 <? sL z) &&
  (Z.abs (2 * sK z - 3 * sL z) <? 1000) &&
  (35 * sL z <? 100 * spi (9999 * sL z / 10000) (sx z)) &&
  sltb (sx z) (spw (sL z)) &&
  (stop (sx z) <=? sL z) &&
  (length (sx z) <=? 1000)%nat.

Definition end_ok (p : sstart * Z) : bool :=
  negb (saux (fst p)) &&
  match sh (fst p) with mark_blank => true | _ => false end &&
  (length (sx (fst p)) =? 689)%nat &&
  (snd p =? 104).

Definition check_from (z : sstart) : bool :=
  (length (rows 100 0 z) =? 101)%nat &&
  forallb row_ok (rows 100 0 z) &&
  origin_ok z &&
  match nth_error (rows 100 0 z) 100 with
  | Some p => end_ok p
  | None => false
  end.

Definition window_ok : bool :=
  match siter 80 with
  | Some z => check_from z
  | None => false
  end.

Lemma window_check : window_ok = true.
Proof. vm_cast_no_check (eq_refl true). Qed.

Lemma reading_from_first_succ : forall n,
  reading_from_first (S n) =
  match reading_from_first n with Some z => next z | None => None end.
Proof. reflexivity. Qed.

Lemma siter_succ : forall n,
  siter (S n) = match siter n with Some z => snext z | None => None end.
Proof. reflexivity. Qed.

Lemma reading_succ : forall i,
  reading (S i) = match reading i with Some z => next z | None => None end.
Proof.
  intros i. unfold reading. rewrite Nat.add_succ_r.
  apply reading_from_first_succ.
Qed.

Lemma pos_C_succ : forall i,
  pos_C (S i) =
  match pos_C i, reading i, reading (S i) with
  | Some c, Some z, Some z' => option_map (fun r => c + r - st_j z') (st_r z)
  | _, _, _ => None
  end.
Proof. reflexivity. Qed.

Lemma siter_sound : forall n z,
  siter n = Some z -> reading_from_first n = Some (sdenote z).
Proof.
  intros n. induction n as [|n IH]; intros z H.
  - apply some_injective in H. subst z. reflexivity.
  - rewrite siter_succ in H. destruct (siter n) as [y|]; [|discriminate].
    rewrite reading_from_first_succ, (IH y eq_refl). apply snext_sound, H.
Qed.

Lemma rows_sound : forall n c z i j p,
  reading i = Some (sdenote z) ->
  pos_C i = Some c ->
  nth_error (rows n c z) j = Some p ->
  reading (i + j) = Some (sdenote (fst p)) /\ pos_C (i + j) = Some (snd p).
Proof.
  intros n. induction n as [|n IH]; intros c z i j p Hz Hc Hp.
  - destruct j as [|j].
    + cbn [rows nth_error] in Hp. apply some_injective in Hp. subst p.
      rewrite Nat.add_0_r. split; assumption.
    + cbn [rows nth_error] in Hp. destruct j; discriminate.
  - destruct j as [|j].
    + cbn [rows nth_error] in Hp. apply some_injective in Hp. subst p.
      rewrite Nat.add_0_r. split; assumption.
    + cbn [rows nth_error] in Hp.
      destruct (snext z) as [y|] eqn:N; [|destruct j; discriminate].
      destruct (sr z) as [r|] eqn:R; [|destruct j; discriminate].
      apply snext_sound in N. apply sr_spec in R.
      assert (Hy : reading (S i) = Some (sdenote y)).
      { rewrite reading_succ, Hz. exact N. }
      rewrite Nat.add_succ_r, <- Nat.add_succ_l.
      apply IH with (c := c + r - sj y) (z := y); [exact Hy | | exact Hp].
      rewrite pos_C_succ, Hc, Hz, Hy, R. reflexivity.
Qed.

Lemma row_at : forall z0 n,
  reading 0 = Some (sdenote z0) ->
  match nth_error (rows 100 0 z0) n with
  | Some p => end_ok p
  | None => false
  end = true ->
  exists z c,
    reading n = Some (sdenote z) /\ pos_C n = Some c /\ end_ok (z, c) = true.
Proof.
  intros z0 n R0 H.
  assert (C0 : pos_C 0 = Some 0) by reflexivity.
  destruct (nth_error (rows 100 0 z0) n) as [[z c]|] eqn:P; [|discriminate].
  destruct (rows_sound _ _ _ _ _ _ R0 C0 P) as [A B].
  exists z, c. split; [exact A|]. split; [exact B | exact H].
Qed.

Lemma window_split :
  window_ok = true -> exists z0, siter 80 = Some z0 /\ check_from z0 = true.
Proof.
  unfold window_ok. generalize (siter 80). intros [z|] H.
  - exists z. split; [reflexivity | exact H].
  - discriminate.
Qed.

Lemma window : exists z0,
  reading 0 = Some (sdenote z0) /\
  origin_ok z0 = true /\
  (forall i, (i <= 100)%nat ->
     exists z c,
       reading i = Some (sdenote z) /\ pos_C i = Some c /\ row_ok (z, c) = true) /\
  (exists z c,
     reading 100 = Some (sdenote z) /\ pos_C 100 = Some c /\ end_ok (z, c) = true).
Proof.
  destruct (window_split window_check) as (z0 & E & H). unfold check_from in H.
  apply andb_prop in H. destruct H as [H Hend].
  apply andb_prop in H. destruct H as [H Horigin].
  apply andb_prop in H. destruct H as [Hlen Hall].
  apply Nat.eqb_eq in Hlen.
  apply siter_sound in E.
  assert (R0 : reading 0 = Some (sdenote z0)).
  { unfold reading. rewrite Nat.add_0_r. exact E. }
  assert (C0 : pos_C 0 = Some 0) by reflexivity.
  exists z0. split; [exact R0|]. split; [exact Horigin|]. split.
  - intros i Hi.
    destruct (nth_error (rows 100 0 z0) i) as [[z c]|] eqn:P.
    + destruct (rows_sound _ _ _ _ _ _ R0 C0 P) as [A B].
      exists z, c. split; [exact A|]. split; [exact B|].
      rewrite forallb_forall in Hall. apply Hall.
      apply nth_error_In with i, P.
    + apply nth_error_None in P. rewrite Hlen in P. lia.
  - exact (row_at z0 100%nat R0 Hend).
Qed.

Lemma reading_from_first_earlier : forall k n z,
  reading_from_first (k + n) = Some z -> exists y, reading_from_first n = Some y.
Proof.
  intros k. induction k as [|k IH]; intros n z H.
  - exists z. exact H.
  - change (S k + n)%nat with (S (k + n)) in H.
    rewrite reading_from_first_succ in H.
    destruct (reading_from_first (k + n)) as [y|] eqn:E; [|discriminate].
    apply IH with y, E.
Qed.

Lemma defined_below : forall i z,
  reading i = Some z ->
  forall n, (n <= origin + i)%nat -> exists y, reading_from_first n = Some y.
Proof.
  intros i z H n Hn. unfold reading in H.
  apply reading_from_first_earlier with (k := (origin + i - n)%nat) (z := z).
  replace (origin + i - n + n)%nat with (origin + i)%nat by lia. exact H.
Qed.

Lemma next_some : forall z z',
  next z = Some z' -> start_ok z = true /\ exists o, read z = Some o.
Proof.
  intros z z' H. unfold next in H.
  destruct (start_ok z); [|discriminate].
  destruct (read z) as [o|]; [|discriminate].
  split; [reflexivity|]. exists o. reflexivity.
Qed.

Lemma mark_blank_spec : forall z,
  match sh z with mark_blank => true | _ => false end = true ->
  st_h (sdenote z) = mark_blank.
Proof.
  intros [M A h p aux] H. cbn [sh sdenote st_h] in *.
  destruct h; [reflexivity | discriminate | discriminate].
Qed.

Theorem W28_first_reading :
  reading_from_first 0 = Some (Start 6 6 mark_S 5 false).
Proof. reflexivity. Qed.

Theorem W28_readings_defined : forall n,
  (n <= 180)%nat -> exists z, reading_from_first n = Some z.
Proof.
  intros n Hn.
  destruct window as (z0 & _ & _ & _ & (z & c & H & _)).
  apply (defined_below _ _ H). unfold origin. lia.
Qed.

Theorem W28_prefix_steps : forall n,
  (n < 180)%nat ->
  exists z o z',
    reading_from_first n = Some z /\ start_ok z = true /\
    read z = Some o /\ next z = Some z' /\
    reading_from_first (S n) = Some z'.
Proof.
  intros n Hn.
  destruct (W28_readings_defined (S n) ltac:(lia)) as [z' H'].
  pose proof H' as H. rewrite reading_from_first_succ in H.
  destruct (reading_from_first n) as [z|] eqn:E; [|discriminate].
  destruct (next_some _ _ H) as [Ok [o R]].
  exists z, o, z'. repeat split; assumption.
Qed.

Theorem W28_origin :
  exists z,
    reading 0 = Some z /\ st_aux z = false /\ st_h z = mark_S /\
    st_L z = 15546348936670800582926032451279 /\
    st_K z = 23319523405006200874389048676890 /\
    pi_t (9999 * st_L z / 10000) (st_x z) = 8742546176177142889167185949213.
Proof.
  destruct window as (z0 & R & O & _).
  exists (sdenote z0). split; [exact R|].
  unfold origin_ok in O. rewrite !andb_true_iff in O.
  destruct O as [[[[[[[[[[[Haux Hh] Hpos] HL] HK] Hpi] _] _] _] _] _] _].
  rewrite spos_spec, Z.ltb_lt in Hpos.
  apply Z.eqb_eq in HL, HK, Hpi. apply negb_true_iff in Haux.
  rewrite sL_spec, sK_spec, sx_spec, <- spi_spec by exact Hpos.
  split; [exact Haux|]. split.
  { unfold sdenote. cbn [st_h]. destruct (sh z0); [discriminate | reflexivity | discriminate]. }
  split; [exact HL|]. split; [exact HK|]. exact Hpi.
Qed.

Theorem W28_origin_bounds :
  exists z,
    reading 0 = Some z /\
    10 ^ 31 < st_L z /\
    Z.abs (2 * st_K z - 3 * st_L z) < 1000 /\
    35 * st_L z < 100 * pi_t (9999 * st_L z / 10000) (st_x z) /\
    2 ^ (st_L z - 4) <= st_x z < 2 ^ st_L z.
Proof.
  destruct window as (z0 & R & O & W & _).
  destruct (W 0%nat ltac:(lia)) as (z & c & Rz & _ & Ok).
  exists (sdenote z0). split; [exact R|].
  unfold origin_ok in O. rewrite !andb_true_iff in O.
  destruct O as [[[[[[[[[[[Haux _] Hpos] _] _] _] HB] HD] Hpc] Hx] _] _].
  rewrite spos_spec, Z.ltb_lt in Hpos.
  apply Z.ltb_lt in HB, HD, Hpc. apply negb_true_iff in Haux.
  rewrite sltb_spec, sval_pw, Z.ltb_lt in Hx.
  rewrite sL_spec, sK_spec, sx_spec, <- spi_spec by exact Hpos.
  split; [exact HB|]. split; [exact HD|]. split; [exact Hpc|].
  split; [|exact Hx].
  assert (E : sdenote z = sdenote z0).
  { apply some_injective. rewrite <- Rz. exact R. }
  unfold row_ok in Ok. cbn [fst snd] in Ok. rewrite !andb_true_iff in Ok.
  destruct Ok as [[[[[_ _] Hposz] _] _] Hm].
  rewrite spos_spec, Z.ltb_lt in Hposz.
  assert (Haux' : saux z = false).
  { change (st_aux (sdenote z) = false). rewrite E. exact Haux. }
  rewrite Haux' in Hm. cbn [orb] in Hm. rewrite !andb_true_iff in Hm.
  destruct Hm as [[[_ _] Hlow] _].
  rewrite sleb_spec, sval_pw, Z.leb_le in Hlow.
  rewrite <- (sL_spec z), <- (sx_spec z), E in Hlow by exact Hposz.
  rewrite sL_spec, sx_spec in Hlow by exact Hpos. exact Hlow.
Qed.

Theorem W28_prefix_window : forall i,
  (i <= 100)%nat ->
  exists z r c,
    reading i = Some z /\ st_r z = Some r /\ r < 1000 /\
    pos_C i = Some c /\ Z.abs c < 1000.
Proof.
  intros i Hi. destruct window as (z0 & _ & _ & W & _).
  destruct (W i Hi) as (z & c & R & C & Ok).
  unfold row_ok in Ok. cbn [fst snd] in Ok. rewrite !andb_true_iff in Ok.
  destruct Ok as [[[[[_ _] _] Hc] Hr] _].
  destruct (sr z) as [r|] eqn:E; [|discriminate].
  apply Z.ltb_lt in Hc, Hr. apply sr_spec in E.
  exists (sdenote z), r, c. repeat split; assumption.
Qed.

Theorem W28_prefix_terms : forall i,
  (i <= 100)%nat ->
  exists z lA lx,
    reading i = Some z /\
    (length lA <= 1000)%nat /\ Forall (fun c => 0 <= snd c) lA /\
    st_A z = signed_sum lA /\
    (length lx <= 1000)%nat /\ Forall (fun c => 0 <= snd c) lx /\
    st_x z = signed_sum lx.
Proof.
  intros i Hi. destruct window as (z0 & _ & _ & W & _).
  destruct (W i Hi) as (z & c & R & _ & Ok).
  unfold row_ok in Ok. cbn [fst snd] in Ok. rewrite !andb_true_iff in Ok.
  destruct Ok as [[[[[HA Hx] Hpos] _] _] _].
  apply Nat.leb_le in HA, Hx. rewrite spos_spec, Z.ltb_lt in Hpos.
  exists (sdenote z), (sterms 0 (sA z)), (sterms 0 (sx z)).
  rewrite !sterms_length, !sval_terms, sx_spec by exact Hpos.
  repeat split; try assumption; apply sterms_nonneg; lia.
Qed.

Theorem W28_prefix_main : forall i z,
  (i <= 100)%nat -> reading i = Some z -> st_aux z = false ->
  st_p z = st_M z - 1 /\
  2 ^ (st_M z - 5) <= st_A z /\
  2 ^ (st_L z - 4) <= st_x z <= 2 ^ st_L z.
Proof.
  intros i y Hi Hy Haux. destruct window as (z0 & _ & _ & W & _).
  destruct (W i Hi) as (z & c & R & _ & Ok).
  assert (E : y = sdenote z).
  { apply some_injective. rewrite <- Hy. exact R. }
  subst y. change (saux z = false) in Haux.
  unfold row_ok in Ok. cbn [fst snd] in Ok. rewrite !andb_true_iff in Ok.
  destruct Ok as [[[[[_ _] Hpos] _] _] Hm].
  rewrite spos_spec, Z.ltb_lt in Hpos.
  rewrite Haux in Hm. cbn [orb] in Hm. rewrite !andb_true_iff in Hm.
  destruct Hm as [[[Hp HA] Hlow] Hhigh].
  apply Z.eqb_eq in Hp.
  rewrite sleb_spec, sval_pw, Z.leb_le in HA, Hlow.
  rewrite sleb_spec, sval_pw, Z.leb_le in Hhigh.
  rewrite sL_spec, sx_spec by exact Hpos.
  split; [exact Hp|]. split; [exact HA|]. split; assumption.
Qed.

Theorem W28_reading_100 :
  exists z l,
    reading 100 = Some z /\ st_aux z = false /\ st_h z = mark_blank /\
    pos_C 100 = Some 104 /\
    length l = 689%nat /\ Forall (fun c => 0 <= snd c) l /\
    st_x z = signed_sum l.
Proof.
  destruct window as (z0 & _ & _ & W & (z & c & R & C & Ok)).
  destruct (W 100%nat ltac:(lia)) as (y & d & Ry & _ & Oky).
  unfold row_ok in Oky. cbn [fst snd] in Oky. rewrite !andb_true_iff in Oky.
  destruct Oky as [[[[[_ _] Hpos] _] _] _].
  rewrite spos_spec, Z.ltb_lt in Hpos.
  assert (E : sdenote y = sdenote z).
  { apply some_injective. rewrite <- Ry. exact R. }
  assert (Hposz : 0 < sval (sA z)).
  { change (0 < st_A (sdenote z)). rewrite <- E. exact Hpos. }
  unfold end_ok in Ok. cbn [fst snd] in Ok. rewrite !andb_true_iff in Ok.
  destruct Ok as [[[Haux Hh] Hlen] Hc].
  apply negb_true_iff in Haux. apply Nat.eqb_eq in Hlen. apply Z.eqb_eq in Hc.
  exists (sdenote z), (sterms 0 (sx z)).
  rewrite sterms_length, sval_terms, sx_spec by exact Hposz.
  subst c.
  exact (conj R (conj Haux (conj (mark_blank_spec z Hh)
    (conj C (conj Hlen (conj (sterms_nonneg (sx z) 0 (Z.le_refl 0)) eq_refl)))))).
Qed.

Theorem W28_origin_terms :
  exists z l,
    reading 0 = Some z /\ (length l <= 1000)%nat /\
    Forall (fun c => 0 <= snd c <= st_L z) l /\ st_x z = signed_sum l.
Proof.
  destruct window as (z0 & R & O & _).
  unfold origin_ok in O. rewrite !andb_true_iff in O.
  destruct O as [[[[[[[[[[[_ _] Hpos] _] _] _] _] _] _] _] Htop] Hlen].
  rewrite spos_spec, Z.ltb_lt in Hpos. apply Z.leb_le in Htop.
  apply Nat.leb_le in Hlen.
  exists (sdenote z0), (sterms 0 (sx z0)).
  split; [exact R|]. split; [rewrite sterms_length; exact Hlen|]. split.
  - rewrite sL_spec by exact Hpos.
    apply Forall_impl with (2 := sterms_bound (sx z0) 0). intros a Ha. lia.
  - rewrite sval_terms. apply sx_spec, Hpos.
Qed.
