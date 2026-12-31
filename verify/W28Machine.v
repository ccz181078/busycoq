From BusyCoq Require Import Individual62.
From BusyCoq Require Import W28Defs.
From Coq Require Import ZArith Lia List Bool.
Import ListNotations.

Close Scope sym_scope.
Local Open Scope Z_scope.
Local Open Scope list_scope.

Local Notation "c '-->*' c'" := (c -[ W28 ]->* c') (at level 40).
Local Notation "c '-->+' c'" := (c -[ W28 ]->+ c') (at level 40).

Local Ltac stp := eapply evstep_step; [prove_step | cbn [move_left move_right Streams.hd Streams.tl]].
Local Ltac start := eapply progress_intro; [prove_step | cbn [move_left move_right Streams.hd Streams.tl]].

Fixpoint left_pos (n : positive) : side :=
  match n with
  | xH => S0 >> S1 >> S1 >> const S0
  | xI p => S0 >> S1 >> left_pos p
  | xO p => S0 >> S1 >> S1 >> Streams.tl (left_pos p)
  end.

Definition left_num (n : Z) : side :=
  match n with
  | Zpos p => left_pos p
  | _ => const S0
  end.

Definition E_cfg (n : Z) (r : side) : Q * tape := (S1 >> left_num n) {{E}}> r.
Definition B_cfg (n : Z) (r : side) : Q * tape := left_num n {{B}}> r.
Definition count_cfg (d v : Z) (r : side) : Q * tape := E_cfg (2 ^ (d + 1) - v) r.

Definition bit_word (b : bool) : list Sym := [S0; S0; if b then S1 else S0].

Fixpoint gamma (n : nat) (y : Z) : list Sym :=
  match n with
  | O => []
  | S n => bit_word (Z.odd y) ++ gamma n (Z.div2 y)
  end.

Definition mark_word (h : mark) : list Sym :=
  match h with
  | mark_blank => []
  | mark_S => [S0; S1]
  | mark_H => [S1]
  end.

Definition W28_config (z : reading_start) : Q * tape :=
  E_cfg (2 ^ st_M z) (gamma (Z.to_nat (st_p z)) (st_A z - 1) *> mark_word (st_h z) *> const S0).

Local Notation sgamma n y := (List.tl (gamma n y)).
Local Notation zeros3 := [S0; S0; S0].

Lemma left_num_head n : left_num n = S0 >> Streams.tl (left_num n).
Proof.
  destruct n as [|p|p]; [apply const_unfold | destruct p; reflexivity | apply const_unfold].
Qed.

Lemma left_num_odd n : 0 < n -> left_num (2 * n + 1) = S0 >> S1 >> left_num n.
Proof. intros H. destruct n; try lia. reflexivity. Qed.

Definition next_num (n : Z) : Z := if n =? 0 then 1 else 2 * n.

Lemma left_num_next n :
  0 <= n -> left_num (next_num n) = S0 >> S1 >> S1 >> Streams.tl (left_num n).
Proof.
  intros H. destruct n as [|p|p]; try lia; [| reflexivity].
  change (left_num (next_num 0)) with (S0 >> S1 >> S1 >> const S0).
  reflexivity.
Qed.

Lemma next_num_pos n : 0 <= n -> 0 < next_num n.
Proof. unfold next_num. destruct (Z.eqb_spec n 0); lia. Qed.

Lemma left_num_shift t n :
  0 < n -> [S0; S1] ^^ t *> left_num n = left_num (2 ^ Z.of_nat t * (n + 1) - 1).
Proof.
  intros H. induction t as [|t IH].
  - cbn [lpow Str_app]. f_equal. change (2 ^ Z.of_nat 0) with 1. lia.
  - cbn [lpow]. rewrite Str_app_assoc, IH. cbn [Str_app].
    assert (P : 0 < 2 ^ Z.of_nat t) by (apply Z.pow_pos_nonneg; lia).
    rewrite <- left_num_odd by nia.
    f_equal. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. lia.
Qed.

Lemma left_pos_split p :
  exists (t : nat) (k : Z),
    0 <= k /\ Zpos p = 2 ^ Z.of_nat t * (2 * k + 1) /\
    left_pos p = S0 >> [S1] ^^ (2 * t + (if (k =? 0)%Z then 2 else 1)) *> left_num k.
Proof.
  induction p as [p _|p IH|].
  - exists O, (Zpos p). split; [lia|]. split; [change (2 ^ Z.of_nat 0) with 1; lia|]. reflexivity.
  - destruct IH as (t & k & Hk & Hv & Hw).
    exists (S t), k. split; [assumption|]. split.
    + rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. rewrite Pos2Z.inj_xO, Hv. ring.
    + cbn [left_pos]. rewrite Hw. cbn [Streams.tl].
      replace (2 * S t + (if (k =? 0)%Z then 2 else 1))%nat
        with (S (S (2 * t + (if (k =? 0)%Z then 2 else 1)))) by lia.
      reflexivity.
  - exists O, 0. split; [lia|]. split; [reflexivity|]. reflexivity.
Qed.

Lemma left_num_pow t :
  left_num (2 ^ Z.of_nat t) = S0 >> [S1] ^^ (2 * t + 2) *> const S0.
Proof.
  induction t as [|t IH].
  - reflexivity.
  - rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
    assert (P : 0 < 2 ^ Z.of_nat t) by (apply Z.pow_pos_nonneg; lia).
    destruct (2 ^ Z.of_nat t) as [|p|p]; try lia.
    change (left_num (2 * Zpos p)) with (S0 >> S1 >> S1 >> Streams.tl (left_num (Zpos p))).
    rewrite IH. cbn [Streams.tl].
    replace (2 * S t + 2)%nat with (S (S (2 * t + 2))) by lia.
    reflexivity.
Qed.

Lemma nonpow_split n d :
  0 <= d -> 2 ^ d < n < 2 ^ (d + 1) ->
  exists (t : nat) (k : Z),
    0 < k /\ n = 2 ^ Z.of_nat t * (2 * k + 1) /\
    left_num n = S0 >> [S1] ^^ (2 * t + 1) *> left_num k.
Proof.
  intros Hd H.
  assert (P : 0 < 2 ^ d) by (apply Z.pow_pos_nonneg; lia).
  destruct n as [|p|p]; try lia.
  destruct (left_pos_split p) as (t & k & Hk & Hv & Hw).
  destruct (Z.eqb_spec k 0) as [K|K].
  - subst k. replace (2 ^ Z.of_nat t * (2 * 0 + 1)) with (2 ^ Z.of_nat t) in Hv by lia.
    exfalso. rewrite Hv in H. destruct H as [H1 H2].
    apply Z.pow_lt_mono_r_iff in H1; [| lia | lia].
    apply Z.pow_lt_mono_r_iff in H2; [| lia | lia].
    lia.
  - exists t, k. split; [lia|]. split; assumption.
Qed.

Lemma B_run a g l r :
  (S0 >> [S1] ^^ a *> S0 >> l) {{B}}> (S0 >> [S1] ^^ g *> S0 >> r) -->+
  (S0 >> S1 >> S1 >> l) {{B}}> ([S1] ^^ (a + g) *> S0 >> r).
Proof.
  revert g. induction a as [|a IH]; intros g.
  - cbn [lpow Str_app Nat.add]. start. stp. stp. stp. stp. apply evstep_refl.
  - cbn [lpow app Str_app]. start. stp. stp.
    apply progress_evstep.
    replace (S a + g)%nat with (a + S g)%nat by lia.
    exact (IH (S g)).
Qed.

Lemma B_ones t l r :
  l {{B}}> ([S1] ^^ (2 * t) *> r) -->* ([S0; S1] ^^ t *> l) {{B}}> r.
Proof.
  revert l. induction t as [|t IH]; intros l.
  - apply evstep_refl.
  - replace (2 * S t)%nat with (S (S (2 * t))) by lia.
    cbn [lpow app Str_app]. stp. stp.
    eapply evstep_trans; [apply IH|].
    apply evstep_refl'. f_equal.
    change (S0 >> S1 >> l) with ([S0; S1] *> l).
    rewrite lpow_shift'. reflexivity.
Qed.

Lemma B_even t n r :
  0 <= n ->
  (S0 >> [S1] ^^ (2 * t) *> left_num n) {{B}}> (S0 >> S0 >> r) -->+
  B_cfg (2 ^ Z.of_nat t * (next_num n + 1) - 1) (S0 >> r).
Proof.
  intros H. rewrite (left_num_head n).
  eapply progress_evstep_trans; [exact (B_run (2 * t) 0 (Streams.tl (left_num n)) r)|].
  rewrite Nat.add_0_r, <- left_num_next by assumption.
  eapply evstep_trans; [apply B_ones|].
  unfold B_cfg. rewrite left_num_shift by (apply next_num_pos; assumption).
  apply evstep_refl.
Qed.

Lemma B_odd t n r :
  0 <= n ->
  (S0 >> [S1] ^^ (2 * t + 1) *> left_num n) {{B}}> (S0 >> S0 >> r) -->+
  E_cfg (2 ^ Z.of_nat t * (next_num n + 1) - 1) (S0 >> r).
Proof.
  intros H. rewrite (left_num_head n).
  eapply progress_evstep_trans; [exact (B_run (2 * t + 1) 0 (Streams.tl (left_num n)) r)|].
  rewrite Nat.add_0_r, <- left_num_next by assumption.
  rewrite lpow_add, Str_app_assoc.
  eapply evstep_trans; [apply B_ones|].
  cbn [lpow app Str_app]. stp.
  unfold E_cfg. rewrite left_num_shift by (apply next_num_pos; assumption).
  apply evstep_refl.
Qed.

Lemma peel_nonpow n d r :
  0 <= d -> 2 ^ d < n < 2 ^ (d + 1) ->
  B_cfg n (S0 >> S0 >> r) -->+ E_cfg (n - 1) (S0 >> r).
Proof.
  intros Hd H.
  destruct (nonpow_split n d Hd H) as (t & k & Hk & Hv & Hw).
  unfold B_cfg at 1. rewrite Hw.
  eapply progress_evstep_trans; [apply B_odd; lia|].
  apply evstep_refl'. apply (f_equal (fun m => E_cfg m (S0 >> r))).
  unfold next_num. destruct (Z.eqb_spec k 0); [lia|]. rewrite Hv. ring.
Qed.

Lemma peel_pow t r :
  B_cfg (2 ^ Z.of_nat t) (S0 >> S0 >> r) -->+
  B_cfg (2 ^ Z.of_nat (t + 2) - 1) (S0 >> r).
Proof.
  unfold B_cfg at 1. rewrite left_num_pow.
  replace (2 * t + 2)%nat with (2 * (t + 1))%nat by lia.
  eapply progress_evstep_trans; [exact (B_even (t + 1) 0 r (Z.le_refl 0))|].
  apply evstep_refl'. apply (f_equal (fun m => B_cfg m (S0 >> r))).
  change (next_num 0) with 1.
  rewrite !Nat2Z.inj_add, !Z.pow_add_r by lia.
  change (2 ^ Z.of_nat 1) with 2. change (2 ^ Z.of_nat 2) with 4. lia.
Qed.

Lemma B_zero_one n d r :
  0 <= d -> 2 ^ d < n < 2 ^ (d + 1) ->
  B_cfg n (S0 >> S1 >> S0 >> r) -->+ B_cfg (2 * n - 1) (S0 >> r).
Proof.
  intros Hd H.
  destruct (nonpow_split n d Hd H) as (t & k & Hk & Hv & Hw).
  unfold B_cfg at 1. rewrite Hw. rewrite (left_num_head k).
  eapply progress_evstep_trans; [exact (B_run (2 * t + 1) 1 (Streams.tl (left_num k)) r)|].
  rewrite <- left_num_next by lia.
  replace (2 * t + 1 + 1)%nat with (2 * (t + 1))%nat by lia.
  eapply evstep_trans; [apply B_ones|].
  unfold B_cfg. rewrite left_num_shift by (apply next_num_pos; lia).
  apply evstep_refl'. apply (f_equal (fun m => B_cfg m (S0 >> r))).
  unfold next_num. destruct (Z.eqb_spec k 0); [lia|].
  rewrite Nat2Z.inj_add, Z.pow_add_r by lia. change (2 ^ Z.of_nat 1) with 2. rewrite Hv. ring.
Qed.

Lemma C_start a l r :
  (S0 >> [S1] ^^ (S a) *> S0 >> l) <{{C}} (S0 >> r) -->*
  (S0 >> [S1] ^^ a *> S0 >> l) {{B}}> (S0 >> S0 >> r).
Proof. cbn [lpow app Str_app Streams.hd Streams.tl]. stp. stp. apply evstep_refl. Qed.

Lemma C_nonpow n d r :
  0 <= d -> 2 ^ d < n < 2 ^ (d + 1) ->
  left_num n <{{C}} (S0 >> S0 >> r) -->+ B_cfg (n - 1) (S0 >> S0 >> r).
Proof.
  intros Hd H.
  destruct (nonpow_split n d Hd H) as (t & k & Hk & Hv & Hw).
  rewrite Hw. rewrite (left_num_head k).
  replace (2 * t + 1)%nat with (S (2 * t)) by lia.
  eapply evstep_progress_trans; [apply C_start|].
  rewrite <- left_num_head.
  eapply progress_evstep_trans; [apply B_even; lia|].
  apply evstep_refl'. apply (f_equal (fun m => B_cfg m (S0 >> S0 >> r))).
  unfold next_num. destruct (Z.eqb_spec k 0); [lia|]. rewrite Hv. ring.
Qed.

Lemma C_pow t r :
  left_num (2 ^ Z.of_nat t) <{{C}} (S0 >> S0 >> r) -->+
  E_cfg (2 ^ Z.of_nat (t + 1) - 1) (S0 >> S0 >> r).
Proof.
  rewrite left_num_pow.
  replace (2 * t + 2)%nat with (S (2 * t + 1)) by lia.
  rewrite (const_unfold Sym S0) at 1.
  eapply evstep_progress_trans; [apply C_start|].
  rewrite <- const_unfold.
  eapply progress_evstep_trans; [exact (B_odd t 0 (S0 >> r) (Z.le_refl 0))|].
  apply evstep_refl'. apply (f_equal (fun m => E_cfg m (S0 >> S0 >> r))).
  change (next_num 0) with 1.
  rewrite Nat2Z.inj_add, Z.pow_add_r by lia. change (2 ^ Z.of_nat 1) with 2. lia.
Qed.

Lemma C_clear n l r :
  ([S1] ^^ n *> l) <{{C}} r -->* l <{{C}} ([S0] ^^ n *> r).
Proof.
  revert r. induction n as [|n IH]; intros r.
  - apply evstep_refl.
  - cbn [lpow app Str_app Streams.hd Streams.tl]. stp.
    eapply evstep_trans; [apply IH|].
    apply evstep_refl'. f_equal.
    change (S0 >> r) with ([S0] *> r).
    rewrite lpow_shift'. reflexivity.
Qed.

Definition code (b : bool) : list Sym := if b then [S0; S1] else [S0; S0; S1].
Definition word (bs : list bool) : list Sym := flat_map code bs.

Fixpoint ones_of (bs : list bool) : nat :=
  match bs with
  | [] => O
  | b :: bs => ((if b then 2 else 3) + ones_of bs)%nat
  end.

Fixpoint marks (bs : list bool) : nat :=
  match bs with
  | [] => O
  | b :: bs => ((if b then 1 else 0) + marks bs)%nat
  end.

Lemma ones_marks bs : (ones_of bs + marks bs = 3 * length bs)%nat.
Proof. induction bs as [|[|] bs IH]; cbn [ones_of marks length]; lia. Qed.

Lemma word_app a b : word (a ++ b) = word a ++ word b.
Proof. apply flat_map_app. Qed.

Lemma marks_app a b : marks (a ++ b) = (marks a + marks b)%nat.
Proof. induction a as [|x a IH]; cbn [marks app]; lia. Qed.

Lemma ones_app a b : ones_of (a ++ b) = (ones_of a + ones_of b)%nat.
Proof. induction a as [|x a IH]; cbn [ones_of app]; lia. Qed.

Lemma marks_false n : marks (repeat false n) = O.
Proof. induction n; cbn [repeat marks]; lia. Qed.

Lemma ones_false n : ones_of (repeat false n) = (3 * n)%nat.
Proof. induction n; cbn [repeat ones_of]; lia. Qed.

Lemma run_word bs q l x c :
  q = E \/ q = F ->
  (S1 >> [S1] ^^ (ones_of bs) *> l) {{A}}> x -->* c ->
  (q, (l, Streams.hd (word bs *> S0 >> x), Streams.tl (word bs *> S0 >> x))) -->+ c.
Proof.
  revert q l. induction bs as [|b bs IH]; intros q l Hq H.
  - cbn [word flat_map Str_app Streams.hd Streams.tl].
    destruct Hq; subst q; start; exact H.
  - change (word (b :: bs)) with (code b ++ word bs). rewrite Str_app_assoc.
    cbn [ones_of] in H.
    destruct b; cbn [code Str_app Streams.hd Streams.tl].
    + assert (J : (S1 >> S1 >> l, Streams.hd (word bs *> S0 >> x),
        Streams.tl (word bs *> S0 >> x)) = ((S1 >> S1 >> l) {{Streams.hd (word bs *> S0 >> x)}}
        Streams.tl (word bs *> S0 >> x))) by reflexivity.
      assert (G : (F, (S1 >> S1 >> l, Streams.hd (word bs *> S0 >> x),
        Streams.tl (word bs *> S0 >> x))) -->+ c).
      { apply IH; [right; reflexivity|].
        change (S1 >> S1 >> l) with ([S1] ^^ 2 *> l). rewrite lpow_add'.
        replace (ones_of bs + 2)%nat with (2 + ones_of bs)%nat by lia. exact H. }
      apply progress_evstep in G.
      destruct Hq; subst q; start; stp; exact G.
    + assert (G : (E, (S1 >> S1 >> S1 >> l, Streams.hd (word bs *> S0 >> x),
        Streams.tl (word bs *> S0 >> x))) -->+ c).
      { apply IH; [left; reflexivity|].
        change (S1 >> S1 >> S1 >> l) with ([S1] ^^ 3 *> l). rewrite lpow_add'.
        replace (ones_of bs + 3)%nat with (3 + ones_of bs)%nat by lia. exact H. }
      apply progress_evstep in G.
      destruct Hq; subst q; start; stp; stp; exact G.
Qed.

Lemma run_zero n bs r :
  E_cfg n (word bs *> zeros3 *> r) -->+
  left_num n <{{C}} ([S0] ^^ (ones_of bs + 3) *> S1 >> r).
Proof.
  unfold E_cfg. cbn [Str_app].
  apply run_word; [left; reflexivity|].
  stp. stp.
  pose proof (C_clear (S (S (S (ones_of bs)))) (left_num n) (S1 >> r)) as Q.
  cbn [lpow app Str_app Streams.hd Streams.tl] in Q.
  replace (ones_of bs + 3)%nat with (S (S (S (ones_of bs)))) by lia.
  cbn [lpow app Str_app].
  assert (K : [S1] ^^ (ones_of bs) *> S1 >> left_num n = S1 >> [S1] ^^ (ones_of bs) *> left_num n).
  { change (S1 >> left_num n) with ([S1] *> left_num n). rewrite lpow_shift'. reflexivity. }
  rewrite K. exact Q.
Qed.

Lemma run_H n bs x :
  (bs = [] \/ exists bs', bs = bs' ++ [false]) ->
  E_cfg n (word bs *> S1 >> x) -->+
  (S0 >> [S1] ^^ (S (ones_of bs)) *> left_num n) {{B}}> x.
Proof.
  assert (K : forall m (s : side), [S1] ^^ m *> S1 >> s = S1 >> [S1] ^^ m *> s).
  { intros m s. change (S1 >> s) with ([S1] *> s). rewrite lpow_shift'. reflexivity. }
  intros [H|[bs' H]]; subst bs; unfold E_cfg.
  - cbn [word flat_map Str_app ones_of lpow app Streams.hd Streams.tl]. start. apply evstep_refl.
  - rewrite word_app, Str_app_assoc.
    change (word [false] *> S1 >> x) with (S0 >> S0 >> S1 >> S1 >> x).
    apply run_word; [left; reflexivity|].
    stp. stp. stp.
    apply evstep_refl'.
    rewrite ones_app. cbn [ones_of].
    replace (S (ones_of bs' + (3 + 0)))%nat with (S (S (S (S (ones_of bs'))))) by lia.
    cbn [lpow app Str_app]. rewrite !K. reflexivity.
Qed.

Definition hcode (h : nat) : list Sym :=
  match h with
  | O => [S0; S0; S1]
  | S O => [S0; S1]
  | _ => [S1]
  end.

Lemma zeros_three n : [S0] ^^ (3 * n) = zeros3 ^^ n.
Proof.
  induction n as [|n IH].
  - reflexivity.
  - replace (3 * S n)%nat with (S (S (S (3 * n)))) by lia.
    cbn [lpow app]. rewrite IH. reflexivity.
Qed.

Lemma zeros_hcode bs k h r :
  (ones_of bs + k + h = 3 * length bs + 2)%nat -> (h <= 2)%nat ->
  [S0] ^^ (ones_of bs + k) *> S1 >> r = zeros3 ^^ (length bs) *> hcode h *> r.
Proof.
  intros H Hh.
  replace (ones_of bs + k)%nat with (3 * length bs + (2 - h))%nat by lia.
  rewrite lpow_add, Str_app_assoc, zeros_three. f_equal.
  destruct h as [|[|[|h]]]; try lia; reflexivity.
Qed.

Lemma inc_step d v bs r :
  0 <= d -> 1 <= v -> v + 2 <= 2 ^ d -> (marks bs <= 2)%nat ->
  count_cfg d v (word bs *> zeros3 *> r) -->+
  count_cfg d (v + 2) (zeros3 ^^ (length bs) *> hcode (marks bs) *> r).
Proof.
  intros Hd Hv Hb Hm. unfold count_cfg.
  assert (P : 2 ^ (d + 1) = 2 * 2 ^ d) by (rewrite Z.pow_add_r by lia; lia).
  eapply progress_trans; [apply run_zero|].
  pose proof (ones_marks bs) as OM.
  rewrite <- (zeros_hcode bs 2 (marks bs) r) by lia.
  replace (ones_of bs + 3)%nat with (S (S (S (ones_of bs)))) by lia.
  replace (ones_of bs + 2)%nat with (S (S (ones_of bs))) by lia.
  cbn [lpow app Str_app].
  eapply progress_trans; [apply (C_nonpow _ d); lia|].
  replace (2 ^ (d + 1) - (v + 2)) with (2 ^ (d + 1) - v - 1 - 1) by lia.
  apply (peel_nonpow _ d); lia.
Qed.

Lemma inc_first (m : nat) bs r :
  E_cfg (2 ^ Z.of_nat m) (word bs *> zeros3 *> r) -->+
  E_cfg (2 ^ Z.of_nat (m + 1) - 1) ([S0] ^^ (ones_of bs + 3) *> S1 >> r).
Proof.
  eapply progress_trans; [apply run_zero|].
  replace (ones_of bs + 3)%nat with (S (S (S (ones_of bs)))) by lia.
  cbn [lpow app Str_app].
  apply C_pow.
Qed.

Lemma inc_one d bs r :
  1 <= d -> (marks bs <= 1)%nat ->
  E_cfg (2 ^ d + 1) (word bs *> zeros3 *> r) -->+
  count_cfg (d + 1) 2 (zeros3 ^^ (length bs) *> hcode (S (marks bs)) *> r).
Proof.
  intros Hd Hm. unfold count_cfg.
  assert (P : 2 ^ (d + 1) = 2 * 2 ^ d) by (rewrite Z.pow_add_r by lia; lia).
  assert (P2 : 2 ^ (d + 1 + 1) = 4 * 2 ^ d) by (rewrite !Z.pow_add_r by lia; lia).
  assert (P1 : 2 <= 2 ^ d).
  { change 2 with (2 ^ 1) at 1. apply Z.pow_le_mono_r; lia. }
  assert (Q : 2 ^ Z.of_nat (Z.to_nat d) = 2 ^ d) by (rewrite Z2Nat.id by lia; reflexivity).
  assert (Q2 : 2 ^ Z.of_nat (Z.to_nat d + 2) = 4 * 2 ^ d).
  { rewrite Nat2Z.inj_add, Z2Nat.id by lia. rewrite Z.pow_add_r by lia.
    change (2 ^ Z.of_nat 2) with 4. lia. }
  eapply progress_trans; [apply run_zero|].
  pose proof (ones_marks bs) as OM.
  rewrite <- (zeros_hcode bs 1 (S (marks bs)) r) by lia.
  replace (ones_of bs + 3)%nat with (S (S (S (ones_of bs)))) by lia.
  replace (ones_of bs + 1)%nat with (S (ones_of bs)) by lia.
  cbn [lpow app Str_app].
  eapply progress_trans; [apply (C_nonpow _ d); lia|].
  replace (2 ^ d + 1 - 1) with (2 ^ Z.of_nat (Z.to_nat d)) by lia.
  eapply progress_trans; [apply peel_pow|].
  rewrite Q2.
  replace (2 ^ (d + 1 + 1) - 2) with (4 * 2 ^ d - 1 - 1) by lia.
  apply (peel_nonpow _ (d + 1)); [lia|].
  rewrite P, P2. lia.
Qed.

Lemma odd_add_even y k : Z.odd (y + 2 * k) = Z.odd y.
Proof. apply Z.odd_add_mul_2. Qed.

Lemma div2_add_even y k : Z.div2 (y + 2 * k) = Z.div2 y + k.
Proof.
  rewrite !Z.div2_div. replace (y + 2 * k) with (y + k * 2) by lia.
  apply Z.div_add. lia.
Qed.

Lemma div2_bounds y : 2 * Z.div2 y <= y <= 2 * Z.div2 y + 1.
Proof. rewrite Z.div2_div. Z.to_euclidean_division_equations. lia. Qed.

Lemma odd_div2 y : y = 2 * Z.div2 y + Z.b2z (Z.odd y).
Proof. rewrite Z.div2_div, <- Z.bit0_odd, Z.bit0_mod. apply Z.div_mod. lia. Qed.

Lemma pow_nat_succ n : 2 ^ Z.of_nat (S n) = 2 * 2 ^ Z.of_nat n.
Proof. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. reflexivity. Qed.

Lemma pow_nat_pos n : 0 < 2 ^ Z.of_nat n.
Proof. apply Z.pow_pos_nonneg; lia. Qed.

Lemma gamma_app n m y : gamma (n + m) y = gamma n y ++ gamma m (y / 2 ^ Z.of_nat n).
Proof.
  revert y. induction n as [|n IH]; intros y.
  - cbn [Nat.add gamma app]. rewrite Z.div_1_r. reflexivity.
  - cbn [Nat.add gamma]. rewrite IH, <- app_assoc. do 3 f_equal.
    rewrite Z.div2_div, Z.div_div by (try apply pow_nat_pos; lia).
    f_equal. rewrite pow_nat_succ. reflexivity.
Qed.

Lemma gamma_period n y k : gamma n (y + 2 ^ Z.of_nat n * k) = gamma n y.
Proof.
  revert y k. induction n as [|n IH]; intros y k.
  - reflexivity.
  - cbn [gamma].
    replace (y + 2 ^ Z.of_nat (S n) * k) with (y + 2 * (2 ^ Z.of_nat n * k))
      by (rewrite pow_nat_succ; ring).
    rewrite odd_add_even, div2_add_even, IH. reflexivity.
Qed.

Lemma gamma_zero n : gamma n 0 = zeros3 ^^ n.
Proof.
  induction n as [|n IH].
  - reflexivity.
  - cbn [gamma lpow]. change (Z.div2 0) with 0. rewrite IH. reflexivity.
Qed.

Lemma gamma_ones n : gamma n (2 ^ Z.of_nat n - 1) = word (repeat false n).
Proof.
  induction n as [|n IH].
  - reflexivity.
  - cbn [gamma repeat]. change (word (false :: repeat false n)) with (code false ++ word (repeat false n)).
    pose proof (pow_nat_pos n).
    replace (2 ^ Z.of_nat (S n) - 1) with (1 + 2 * (2 ^ Z.of_nat n - 1)) by (rewrite pow_nat_succ; lia).
    rewrite odd_add_even, div2_add_even. change (Z.div2 1) with 0. rewrite Z.add_0_l, IH. reflexivity.
Qed.

Lemma gamma_snoc n y :
  gamma (S n) y = gamma n y ++ bit_word (Z.odd (y / 2 ^ Z.of_nat n)).
Proof.
  replace (S n) with (n + 1)%nat by lia.
  rewrite gamma_app. cbn [gamma]. rewrite app_nil_r. reflexivity.
Qed.

Lemma gamma_low n y :
  0 <= y < 2 ^ Z.of_nat n -> gamma (S n) y = gamma n y ++ zeros3.
Proof.
  intros H. rewrite gamma_snoc, Z.div_small by assumption. reflexivity.
Qed.

Lemma gamma_high n y :
  0 <= y < 2 ^ Z.of_nat n ->
  gamma (S n) (2 ^ Z.of_nat n + y) = gamma n y ++ [S0; S0; S1].
Proof.
  intros H. rewrite gamma_snoc. f_equal.
  - replace (2 ^ Z.of_nat n + y) with (y + 2 ^ Z.of_nat n * 1) by lia.
    apply gamma_period.
  - replace (2 ^ Z.of_nat n + y) with (y + 1 * 2 ^ Z.of_nat n) by lia.
    pose proof (pow_nat_pos n).
    rewrite Z.div_add, Z.div_small by lia. reflexivity.
Qed.

Lemma gamma_head n y : gamma (S n) y = S0 :: sgamma (S n) y.
Proof. reflexivity. Qed.

Lemma zeros_const n : zeros3 ^^ n *> const S0 = const S0.
Proof.
  apply lpow_all0. cbn [Str_app]. rewrite <- !const_unfold. reflexivity.
Qed.

Lemma const_zeros : const S0 = zeros3 *> const S0.
Proof. cbn [Str_app]. rewrite <- !const_unfold. reflexivity. Qed.

Lemma gamma_extend n m y :
  0 <= y < 2 ^ Z.of_nat n -> (n <= m)%nat ->
  gamma m y *> const S0 = gamma n y *> const S0.
Proof.
  intros H Hm. replace m with (n + (m - n))%nat by lia.
  rewrite gamma_app, Z.div_small, gamma_zero, Str_app_assoc, zeros_const by assumption.
  reflexivity.
Qed.

Lemma sgamma_extend n m y :
  0 < y < 2 ^ Z.of_nat n -> (n <= m)%nat ->
  sgamma m y *> const S0 = sgamma n y *> const S0.
Proof.
  intros H Hm.
  assert (G := gamma_extend n m y ltac:(lia) Hm).
  destruct n as [|n]; [change (2 ^ Z.of_nat 0) with 1 in H; lia|].
  destruct m as [|m]; [lia|].
  rewrite (gamma_head m), (gamma_head n) in G. cbn [Str_app] in G.
  exact (f_equal (@Streams.tl sym) G).
Qed.

Lemma count_up n m d v r :
  0 <= m < 2 ^ Z.of_nat n -> 0 <= d -> 1 <= v -> v + 2 * m <= 2 ^ d ->
  count_cfg d v (zeros3 ^^ n *> r) -->* count_cfg d (v + 2 * m) (gamma n m *> r).
Proof.
  revert m d v r. induction n as [|n IH]; intros m d v r Hm Hd Hv Hb.
  - change (2 ^ Z.of_nat 0) with 1 in Hm. assert (m = 0) by lia. subst m.
    rewrite Z.mul_0_r, Z.add_0_r. apply evstep_refl.
  - rewrite pow_nat_succ in Hm. pose proof (pow_nat_pos n) as P.
    cbn [lpow]. rewrite <- lpow_shift, Str_app_assoc.
    destruct (Z_lt_le_dec m (2 ^ Z.of_nat n)) as [C|C].
    + rewrite gamma_low by lia. rewrite Str_app_assoc.
      apply IH; lia.
    + eapply evstep_trans; [apply (IH (2 ^ Z.of_nat n - 1)); lia|].
      rewrite gamma_ones.
      eapply evstep_trans.
      { apply progress_evstep. apply inc_step; try lia. rewrite marks_false. lia. }
      rewrite marks_false, repeat_length.
      change (hcode 0) with [S0; S0; S1].
      eapply evstep_trans.
      { apply (IH (m - 2 ^ Z.of_nat n)); lia. }
      apply evstep_refl'.
      replace (gamma (S n) m) with (gamma n (m - 2 ^ Z.of_nat n) ++ [S0; S0; S1]).
      2:{ rewrite <- gamma_high by lia. f_equal. lia. }
      rewrite Str_app_assoc. f_equal. lia.
Qed.

Lemma tl_zeros n : List.tl (zeros3 ^^ n ++ [S0; S0; S1]) = zeros3 ^^ n ++ [S0; S1].
Proof.
  assert (H : zeros3 ^^ n ++ [S0; S0; S1] = S0 :: zeros3 ^^ n ++ [S0; S1]).
  { induction n as [|n IH].
    - reflexivity.
    - cbn [lpow app] in *. rewrite IH. reflexivity. }
  rewrite H. reflexivity.
Qed.

Lemma fill n u :
  0 < u < 2 ^ Z.of_nat n ->
  exists bs,
    length bs = n /\ marks bs = 1%nat /\
    (2 ^ Z.of_nat n < 2 * u -> exists bs', bs = bs' ++ [false]) /\
    forall d v r, 0 <= d -> 1 <= v -> v + 2 * (2 ^ Z.of_nat n - 1 - u) <= 2 ^ d ->
      count_cfg d v (sgamma n u *> r) -->*
      count_cfg d (v + 2 * (2 ^ Z.of_nat n - 1 - u)) (word bs *> r).
Proof.
  revert u. induction n as [|n IH]; intros u Hu.
  - change (2 ^ Z.of_nat 0) with 1 in Hu. lia.
  - rewrite pow_nat_succ in Hu. pose proof (pow_nat_pos n) as P.
    assert (W : word (repeat false n ++ [true]) = gamma n (2 ^ Z.of_nat n - 1) ++ [S0; S1])
      by (rewrite word_app, gamma_ones; reflexivity).
    assert (N1 : length (repeat false n ++ [true]) = S n)
      by (rewrite length_app, repeat_length; cbn [length]; lia).
    assert (N2 : marks (repeat false n ++ [true]) = 1%nat)
      by (rewrite marks_app, marks_false; reflexivity).
    destruct (Z_lt_le_dec u (2 ^ Z.of_nat n)) as [C|C].
    + destruct (IH u ltac:(lia)) as (bs & L1 & M1 & _ & R).
      exists (repeat false n ++ [true]). rewrite pow_nat_succ.
      split; [assumption|]. split; [assumption|]. split; [lia|].
      intros d v r Hd Hv Hb.
      destruct n as [|n']; [change (2 ^ Z.of_nat 0) with 1 in C; lia|].
      rewrite gamma_low by lia. rewrite (gamma_head n' u).
      cbn [app List.tl]. rewrite Str_app_assoc.
      eapply evstep_trans; [apply R; lia|].
      eapply evstep_trans.
      { apply progress_evstep. apply inc_step; try lia. }
      rewrite M1, L1. change (hcode 1) with [S0; S1].
      eapply evstep_trans; [apply (count_up (S n') (2 ^ Z.of_nat (S n') - 1)); lia|].
      apply evstep_refl'. rewrite W, Str_app_assoc. f_equal. lia.
    + destruct (Z.eq_dec u (2 ^ Z.of_nat n)) as [C'|C'].
      * exists (repeat false n ++ [true]). rewrite pow_nat_succ.
        split; [assumption|]. split; [assumption|]. split; [lia|].
        intros d v r Hd Hv Hb.
        assert (T : sgamma (S n) u = zeros3 ^^ n ++ [S0; S1]).
        { replace u with (2 ^ Z.of_nat n + 0) by lia.
          rewrite gamma_high, gamma_zero by lia. apply tl_zeros. }
        rewrite T, Str_app_assoc.
        eapply evstep_trans; [apply (count_up n (2 ^ Z.of_nat n - 1)); lia|].
        apply evstep_refl'. rewrite W, Str_app_assoc. f_equal. lia.
      * destruct (IH (u - 2 ^ Z.of_nat n) ltac:(lia)) as (bs & L1 & M1 & _ & R).
        exists (bs ++ [false]). rewrite pow_nat_succ.
        split; [rewrite length_app; cbn [length]; lia|].
        split; [rewrite marks_app, M1; reflexivity|].
        split; [intros _; exists bs; reflexivity|].
        intros d v r Hd Hv Hb.
        destruct n as [|n']; [change (2 ^ Z.of_nat 0) with 1 in *; lia|].
        assert (T : sgamma (S (S n')) u = sgamma (S n') (u - 2 ^ Z.of_nat (S n')) ++ [S0; S0; S1]).
        { replace u with (2 ^ Z.of_nat (S n') + (u - 2 ^ Z.of_nat (S n'))) at 1 by lia.
          rewrite gamma_high by lia. rewrite (gamma_head n' (u - 2 ^ Z.of_nat (S n'))).
          reflexivity. }
        rewrite T, Str_app_assoc.
        eapply evstep_trans; [apply R; lia|].
        apply evstep_refl'. rewrite word_app, Str_app_assoc. f_equal. lia.
Qed.

Lemma bump (f : nat) u y d v :
  0 < u < 2 ^ Z.of_nat f -> 2 ^ Z.of_nat f <= y < 2 * 2 ^ Z.of_nat f ->
  0 <= d -> 1 <= v -> v + 2 * (y - u) <= 2 ^ d ->
  count_cfg d v (sgamma f u *> const S0) -->*
  count_cfg d (v + 2 * (y - u)) (gamma f (y - 2 ^ Z.of_nat f) *> [S0; S1] *> const S0).
Proof.
  intros Hu Hy Hd Hv Hb.
  destruct (fill f u Hu) as (bs & L1 & M1 & _ & R).
  eapply evstep_trans; [apply R; lia|].
  rewrite const_zeros at 1.
  eapply evstep_trans.
  { apply progress_evstep. apply inc_step; lia. }
  rewrite M1, L1. change (hcode 1) with [S0; S1].
  eapply evstep_trans; [apply (count_up f (y - 2 ^ Z.of_nat f)); lia|].
  apply evstep_refl'. f_equal. lia.
Qed.

Lemma low_zero n y r :
  0 <= y < 2 ^ Z.of_nat n - 1 ->
  exists (t : nat) (rest : side),
    gamma n y *> r = word (repeat false t) *> zeros3 *> rest /\
    zeros3 ^^ t *> [S0; S1] *> rest = sgamma n (y + 1) *> r.
Proof.
  revert y. induction n as [|n IH]; intros y Hy.
  - change (2 ^ Z.of_nat 0) with 1 in Hy. lia.
  - rewrite pow_nat_succ in Hy.
    pose proof (odd_div2 y) as D. pose proof (div2_bounds y) as B.
    destruct (Z.odd y) eqn:Od; cbn [Z.b2z] in D.
    + destruct (IH (Z.div2 y) ltac:(lia)) as (t & rest & A1 & A2).
      exists (S t), rest. split.
      * cbn [gamma repeat]. rewrite Od.
        change (word (true :: repeat false t)) with (code true ++ word (repeat false t)).
        change (word (false :: repeat false t)) with (code false ++ word (repeat false t)).
        rewrite !Str_app_assoc, A1. reflexivity.
      * destruct n as [|n']; [change (2 ^ Z.of_nat 0) with 1 in Hy; lia|].
        assert (E1 : y + 1 = 0 + 2 * (Z.div2 y + 1)) by lia.
        assert (T : sgamma (S (S n')) (y + 1) = [S0; S0] ++ gamma (S n') (Z.div2 y + 1)).
        { change (gamma (S (S n')) (y + 1))
            with (bit_word (Z.odd (y + 1)) ++ gamma (S n') (Z.div2 (y + 1))).
          rewrite E1, odd_add_even, div2_add_even. reflexivity. }
        rewrite T, (gamma_head n' (Z.div2 y + 1)).
        cbn [lpow]. rewrite Str_app_assoc, A2. reflexivity.
    + exists O, (gamma n (Z.div2 y) *> r). split.
      * cbn [gamma repeat word flat_map Str_app]. rewrite Od. unfold bit_word.
        rewrite Str_app_assoc. reflexivity.
      * assert (E1 : y + 1 = 1 + 2 * Z.div2 y) by lia.
        cbn [lpow gamma].
        rewrite E1, odd_add_even, div2_add_even. change (Z.div2 1) with 0. rewrite Z.add_0_l.
        unfold bit_word. cbn [app List.tl Str_app Z.odd]. reflexivity.
Qed.

Lemma merge (f : nat) y d :
  1 <= d -> Z.of_nat f + 1 <= d -> 0 <= y < 2 ^ Z.of_nat f ->
  E_cfg (2 ^ d + 1) (gamma f y *> [S0; S1] *> const S0) -->+
  count_cfg (d + 1) (2 * (2 ^ Z.of_nat f - y)) (zeros3 ^^ (S f) *> [S1] *> const S0).
Proof.
  intros Hd Hf Hy.
  assert (P : 2 * 2 ^ Z.of_nat f <= 2 ^ d).
  { rewrite <- pow_nat_succ. apply Z.pow_le_mono_r; lia. }
  assert (P2 : 2 ^ (d + 1) = 2 * 2 ^ d) by (rewrite Z.pow_add_r by lia; lia).
  destruct (Z.eq_dec y (2 ^ Z.of_nat f - 1)) as [C|C].
  - assert (T : gamma f y *> [S0; S1] *> const S0 =
      word (repeat false f ++ [true]) *> zeros3 *> const S0).
    { rewrite C, gamma_ones, word_app, Str_app_assoc, <- const_zeros. reflexivity. }
    rewrite T.
    eapply progress_evstep_trans.
    { apply inc_one; [lia|]. rewrite marks_app, marks_false. cbn [marks]. lia. }
    rewrite marks_app, marks_false, length_app, repeat_length. cbn [marks length Nat.add].
    change (hcode 2) with [S1].
    replace (f + 1)%nat with (S f) by lia.
    apply evstep_refl'. f_equal. lia.
  - destruct (low_zero f y ([S0; S1] *> const S0) ltac:(lia)) as (t & rest & A1 & A2).
    rewrite A1.
    eapply progress_evstep_trans.
    { apply inc_one; [lia|]. rewrite marks_false. lia. }
    rewrite marks_false, repeat_length. change (hcode 1) with [S0; S1].
    change Sym with sym in *. rewrite A2.
    destruct (fill f (y + 1) ltac:(lia)) as (bs & L1 & M1 & _ & R).
    eapply evstep_trans; [apply R; lia|].
    assert (T : word bs *> [S0; S1] *> const S0 = word (bs ++ [true]) *> zeros3 *> const S0).
    { rewrite word_app, Str_app_assoc, <- const_zeros. reflexivity. }
    rewrite T.
    eapply evstep_trans.
    { apply progress_evstep. apply inc_step; try lia. rewrite marks_app, M1. cbn [marks]. lia. }
    rewrite marks_app, M1, length_app, L1. cbn [marks length Nat.add].
    change (hcode 2) with [S1].
    replace (f + 1)%nat with (S f) by lia.
    apply evstep_refl'. f_equal. lia.
Qed.

Lemma finish_return d v (bs : list bool) a z :
  0 <= d ->
  (bs = [] \/ exists bs', bs = bs' ++ [false]) ->
  a = Z.of_nat (S (ones_of bs)) ->
  ret d v a = Some z ->
  count_cfg d v (word bs *> [S1] *> const S0) -->+ W28_config z.
Proof.
  intros Hd Hbs Ha Hret.
  unfold ret in Hret.
  destruct (_ && _) eqn:C in Hret; [|discriminate].
  injection Hret as Hz.
  rewrite !andb_true_iff in C. destruct C as [[[[[C1 C2] C3] C4] C5] C6].
  apply Z.ltb_lt in C1, C5, C6.
  apply Z.leb_le in C2, C3, C4.
  unfold count_cfg.
  eapply progress_evstep_trans.
  { change (word bs *> [S1] *> const S0) with (word bs *> S1 >> const S0).
    apply run_H. exact Hbs. }
  set (n := 2 ^ (d + 1) - v).
  assert (Pd : 2 ^ (d + 1) = 2 * 2 ^ d) by (rewrite Z.pow_add_r by lia; lia).
  assert (Pd0 : 0 < 2 ^ d) by (apply Z.pow_pos_nonneg; lia).
  assert (Hn : 0 < n) by (unfold n; lia).
  set (J := ret_J a) in *.
  assert (HJ : 1 <= J) by exact C3.
  set (j := Z.to_nat J).
  assert (Ej : Z.of_nat j = J) by (unfold j; lia).
  set (nn := ret_n d a) in *.
  assert (Enn : nn = d + J + 1) by reflexivity.
  set (N := Z.to_nat nn).
  assert (EN : Z.of_nat N = nn) by (unfold N; lia).
  assert (PJ : 2 ^ J = 2 * 2 ^ (J - 1)).
  { replace J with (Z.succ (J - 1)) at 1 by lia. rewrite Z.pow_succ_r by lia. reflexivity. }
  assert (PJ0 : 0 < 2 ^ (J - 1)) by (apply Z.pow_pos_nonneg; lia).
  assert (Pn : 2 ^ nn = 2 * 2 ^ (nn - 1)).
  { replace nn with (Z.succ (nn - 1)) at 1 by lia. rewrite Z.pow_succ_r by lia. reflexivity. }
  assert (Pn1 : 2 ^ (nn + 1) = 2 * 2 ^ nn) by (rewrite Z.pow_add_r by lia; lia).
  assert (Pnd : 2 ^ nn = 2 ^ (d + 1) * 2 ^ J).
  { rewrite <- Z.pow_add_r by lia. f_equal. lia. }
  assert (Pn0 : 0 < 2 ^ (nn - 1)) by (apply Z.pow_pos_nonneg; lia).
  assert (Vn : next_num n = 2 * n).
  { unfold next_num. destruct (Z.eqb_spec n 0); lia. }
  set (A' := 2 ^ (J - 1) * (2 ^ (d + 1) - 2 * v + 1)).
  assert (EA : st_A z = A') by (rewrite <- Hz; reflexivity).
  change (st_A (ret_start d v a)) with A' in *.
  assert (Hbeta : ret_beta a = 0 \/ ret_beta a = 1).
  { unfold ret_beta. pose proof (Z.mod_pos_bound a 2 ltac:(lia)). lia. }
  assert (Ea : a = 2 * J + ret_beta a).
  { unfold J, ret_J, ret_beta. apply Z.div_mod. lia. }
  assert (Et : ret_t v a = (2 * v - 1) * 2 ^ J + 2 - ret_beta a) by reflexivity.
  assert (Et2 : ret_t v a = 2 ^ nn - 2 * A' + 2 - ret_beta a).
  { rewrite Et, Pnd. unfold A'. rewrite PJ. ring. }
  assert (W : const S0 = S0 >> S0 >> const S0) by (rewrite <- !const_unfold; reflexivity).
  assert (W1 : S0 >> const S0 = const S0) by (rewrite <- const_unfold; reflexivity).
  destruct Hbeta as [Hb|Hb].
  - assert (Ea' : S (ones_of bs) = (2 * j)%nat) by lia.
    rewrite Ea'. rewrite W at 2.
    eapply evstep_trans; [apply progress_evstep, B_even; lia|].
    rewrite W1, Ej, Vn.
    rewrite W at 1.
    assert (M : 2 ^ J * (2 * n + 1) - 1 = 2 ^ (nn + 1) - ((2 * v - 1) * 2 ^ J + 1)).
    { rewrite Pn1, Pnd. unfold n. ring. }
    eapply evstep_trans.
    { apply progress_evstep, (peel_nonpow _ nn); [lia|]. rewrite M. rewrite Et, Hb in C4. lia. }
    rewrite W1, M.
    replace (2 ^ (nn + 1) - ((2 * v - 1) * 2 ^ J + 1) - 1) with (2 ^ (nn + 1) - ret_t v a)
      by (rewrite Et, Hb; ring).
    change (E_cfg (2 ^ (nn + 1) - ret_t v a) (const S0))
      with (count_cfg nn (ret_t v a) (const S0)).
    rewrite <- (zeros_const N) at 1.
    eapply evstep_trans.
    { apply (count_up N (A' - 1)); rewrite ?EN; try lia. }
    apply evstep_refl'.
    unfold W28_config, count_cfg, E_cfg.
    assert (Zm : st_M z = nn).
    { rewrite <- Hz. cbn [ret_start st_M]. rewrite Hb, Z.add_0_r. reflexivity. }
    assert (Zp : st_p z = nn - 1).
    { rewrite <- Hz. cbn [ret_start st_p]. rewrite Hb, Z.add_0_r. reflexivity. }
    assert (Zh : st_h z = mark_blank).
    { rewrite <- Hz. cbn [ret_start st_h]. rewrite Hb. reflexivity. }
    rewrite Zm, Zp, Zh, EA.
    replace (2 ^ (nn + 1) - (ret_t v a + 2 * (A' - 1))) with (2 ^ nn) by lia.
    cbn [mark_word Str_app].
    rewrite (gamma_extend (Z.to_nat (nn - 1)) N (A' - 1)).
    + reflexivity.
    + rewrite Z2Nat.id by lia. lia.
    + unfold N. lia.
  - assert (Ea' : S (ones_of bs) = (2 * j + 1)%nat) by lia.
    rewrite Ea'. rewrite W at 2.
    eapply evstep_trans; [apply progress_evstep, B_odd; lia|].
    rewrite W1, Ej, Vn.
    assert (M : 2 ^ J * (2 * n + 1) - 1 = 2 ^ (nn + 1) - ret_t v a).
    { rewrite Et, Hb, Pn1, Pnd. unfold n. ring. }
    rewrite M.
    change (E_cfg (2 ^ (nn + 1) - ret_t v a) (const S0))
      with (count_cfg nn (ret_t v a) (const S0)).
    rewrite <- (zeros_const N) at 1.
    eapply evstep_trans.
    { apply (count_up N (A' - 1)); rewrite ?EN; try lia. }
    unfold count_cfg at 1.
    replace (2 ^ (nn + 1) - (ret_t v a + 2 * (A' - 1))) with (2 ^ nn + 1) by lia.
    destruct (low_zero N (A' - 1) (const S0)) as (t & rest & A1 & A2).
    { rewrite EN. lia. }
    rewrite A1.
    eapply evstep_trans.
    { apply progress_evstep. apply inc_one; [lia|]. rewrite marks_false. lia. }
    rewrite marks_false, repeat_length. change (hcode 1) with [S0; S1].
    change Sym with sym in *. rewrite A2. replace (A' - 1 + 1) with A' by lia.
    eapply evstep_trans.
    { apply (bump N A' (2 ^ nn + (A' - 1))); rewrite ?EN; try lia. }
    apply evstep_refl'.
    unfold W28_config, count_cfg.
    assert (Zm : st_M z = nn + 1).
    { rewrite <- Hz. cbn [ret_start st_M]. rewrite Hb. reflexivity. }
    assert (Zp : st_p z = nn).
    { rewrite <- Hz. cbn [ret_start st_p]. rewrite Hb. fold nn. lia. }
    assert (Zh : st_h z = mark_S).
    { rewrite <- Hz. cbn [ret_start st_h]. rewrite Hb. reflexivity. }
    rewrite Zm, Zp, Zh, EA, EN.
    replace (2 ^ (nn + 1 + 1) - (2 + 2 * (2 ^ nn + (A' - 1) - A'))) with (2 ^ (nn + 1)).
    2:{ replace (2 ^ (nn + 1 + 1)) with (2 * 2 ^ (nn + 1)); [lia|].
        rewrite (Z.pow_add_r 2 (nn + 1) 1) by lia. lia. }
    replace (2 ^ nn + (A' - 1) - 2 ^ nn) with (A' - 1) by lia.
    reflexivity.
Qed.

Definition digit_val (g : qdigit) : Z :=
  match g with qd1 => 1 | qd2 => 2 | qd3 => 3 end.

Lemma parse_split y z l u :
  parse_pos y z = Some (l, u) -> 0 < u ->
  exists (m : nat) (g : qdigit) (w : positive) (t : list segment),
    Zpos y = 2 ^ Z.of_nat (2 * m) * (digit_val g + 4 * Zpos w) /\
    l = (z + Z.of_nat (2 * m) + 2, g) :: t /\
    match g with
    | qd1 => parse_pos w 0 = Some (t, u)
    | _ => t = [] /\ u = Zpos w
    end.
Proof.
  assert (H : forall k y z l u, (Pos.to_nat y <= k)%nat ->
    parse_pos y z = Some (l, u) -> 0 < u ->
    exists (m : nat) (g : qdigit) (w : positive) (t : list segment),
      Zpos y = 2 ^ Z.of_nat (2 * m) * (digit_val g + 4 * Zpos w) /\
      l = (z + Z.of_nat (2 * m) + 2, g) :: t /\
      match g with
      | qd1 => parse_pos w 0 = Some (t, u)
      | _ => t = [] /\ u = Zpos w
      end).
  2:{ intros. apply (H (Pos.to_nat y)); [lia|assumption|assumption]. }
  clear y z l u. induction k as [|k IH]; intros y z l u Hk Hp Hu.
  - pose proof (Pos2Nat.is_pos y). lia.
  - destruct y as [[y|y|]|[y|y|]|]; cbn [parse_pos] in Hp.
    + injection Hp as <- <-. exists O, qd3, y, (@nil segment). split; [|split].
      * change (2 ^ Z.of_nat (2 * 0)) with 1. cbn [digit_val]. lia.
      * f_equal. f_equal. lia.
      * split; reflexivity.
    + destruct (parse_pos y 0) as [[l' u']|] eqn:P; [|discriminate].
      injection Hp as <- <-. exists O, qd1, y, l'. split; [|split].
      * change (2 ^ Z.of_nat (2 * 0)) with 1. cbn [digit_val]. lia.
      * f_equal. f_equal. lia.
      * exact P.
    + injection Hp as <- <-. lia.
    + injection Hp as <- <-. exists O, qd2, y, (@nil segment). split; [|split].
      * change (2 ^ Z.of_nat (2 * 0)) with 1. cbn [digit_val]. lia.
      * f_equal. f_equal. lia.
      * split; reflexivity.
    + destruct (IH y (z + 2) l u) as (m & g & w & t & E1 & E2 & E3).
      * rewrite !Pos2Nat.inj_xO in Hk. pose proof (Pos2Nat.is_pos y). lia.
      * assumption.
      * assumption.
      * exists (S m), g, w, t. split; [|split].
        -- replace (Z.of_nat (2 * S m)) with (Z.of_nat (2 * m) + 2) by lia.
           rewrite Z.pow_add_r by lia. change (2 ^ 2) with 4.
           change (Zpos y~0~0) with (4 * Zpos y). rewrite E1. ring.
        -- rewrite E2. f_equal. f_equal. lia.
        -- exact E3.
    + injection Hp as <- <-. lia.
    + discriminate.
Qed.

Lemma gamma_split (k r : nat) y1 :
  gamma (S k + r) (2 ^ Z.of_nat k * (2 * y1 + 1)) =
  zeros3 ^^ k ++ [S0; S0; S1] ++ gamma r y1.
Proof.
  replace (S k + r)%nat with (k + S r)%nat by lia.
  rewrite gamma_app. f_equal.
  - rewrite <- gamma_zero.
    replace (2 ^ Z.of_nat k * (2 * y1 + 1)) with (0 + 2 ^ Z.of_nat k * (2 * y1 + 1)) by lia.
    apply gamma_period.
  - pose proof (pow_nat_pos k).
    replace (2 ^ Z.of_nat k * (2 * y1 + 1) / 2 ^ Z.of_nat k) with (1 + 2 * y1).
    2:{ rewrite (Z.mul_comm (2 ^ Z.of_nat k)), Z.div_mul by lia. lia. }
    cbn [gamma]. rewrite odd_add_even, div2_add_even. reflexivity.
Qed.

Lemma zero_gamma_split (k r : nat) y1 (s : side) :
  S0 >> gamma (S k + r) (2 ^ Z.of_nat k * (2 * y1 + 1)) *> s =
  zeros3 ^^ (S k) *> [S1] *> gamma r y1 *> s.
Proof.
  rewrite gamma_split, !Str_app_assoc.
  generalize (gamma r y1 *> s). intros x.
  induction k as [|k IH].
  - reflexivity.
  - change (zeros3 ^^ S (S k)) with (zeros3 ++ zeros3 ^^ S k).
    rewrite (Str_app_assoc zeros3 (zeros3 ^^ S k)), <- IH.
    cbn [lpow]. rewrite Str_app_assoc. reflexivity.
Qed.

Lemma segment_run (k r : nat) y1 d v (s : side) :
  0 <= d -> 1 <= v ->
  let w := v + 2 * (2 ^ Z.of_nat (S k) - 1) in
  let d' := carry_d (Z.of_nat (S k)) d in
  let v' := carry_v (Z.of_nat (S k)) w in
  w <= 2 ^ d ->
  count_cfg d v (zeros3 ^^ (S k) *> [S1] *> gamma (S r) y1 *> s) -->+
  if Z.even (Z.of_nat (S k))
  then count_cfg d' v' (sgamma (S r) y1 *> s)
  else B_cfg (2 ^ (d' + 1) - v') (sgamma (S r) y1 *> s).
Proof.
  intros Hd Hv w d' v' Hw.
  pose proof (pow_nat_pos (S k)) as Pk.
  assert (Pk2 : 2 <= 2 ^ Z.of_nat (S k)).
  { rewrite pow_nat_succ. pose proof (pow_nat_pos k). lia. }
  eapply evstep_progress_trans.
  { apply (count_up (S k) (2 ^ Z.of_nat (S k) - 1)); unfold w in Hw; lia. }
  fold w. rewrite gamma_ones. unfold count_cfg at 1.
  eapply progress_trans.
  { change (word (repeat false (S k)) *> [S1] *> gamma (S r) y1 *> s)
      with (word (repeat false (S k)) *> S1 >> gamma (S r) y1 *> s).
    apply run_H. right. exists (repeat false k).
    clear. induction k as [|k IH]; [reflexivity|]. cbn [repeat app] in *. f_equal. exact IH. }
  rewrite ones_false.
  set (n := 2 ^ (d + 1) - w).
  assert (Pd : 2 ^ (d + 1) = 2 * 2 ^ d) by (rewrite Z.pow_add_r by lia; lia).
  assert (Pd0 : 0 < 2 ^ d) by (apply Z.pow_pos_nonneg; lia).
  assert (Hn : 0 < n) by (unfold n; lia).
  assert (Vn : next_num n = 2 * n).
  { unfold next_num. destruct (Z.eqb_spec n 0); lia. }
  set (J := carry_j (Z.of_nat (S k))).
  assert (HJ : 0 <= J) by (unfold J, carry_j; Z.to_euclidean_division_equations; lia).
  set (j := Z.to_nat J).
  assert (Ej : Z.of_nat j = J) by (unfold j; lia).
  assert (M : 2 ^ J * (2 * n + 1) - 1 = 2 ^ (d' + 1) - v').
  { unfold d', v', carry_d, carry_v. fold J.
    replace (d + J + 1 + 1) with ((d + 1) + 1 + J) by lia.
    rewrite (Z.pow_add_r 2 (d + 1 + 1) J) by lia.
    rewrite (Z.pow_add_r 2 (d + 1) 1) by lia.
    unfold n. change (2 ^ 1) with 2. ring. }
  assert (G : gamma (S r) y1 *> s = S0 >> S0 >> Streams.tl (Streams.tl (gamma (S r) y1 *> s)))
    by reflexivity.
  assert (G' : S0 >> Streams.tl (Streams.tl (gamma (S r) y1 *> s)) = sgamma (S r) y1 *> s)
    by reflexivity.
  rewrite G at 1.
  destruct (Z.even (Z.of_nat (S k))) eqn:EV.
  - apply Z.even_spec in EV. destruct EV as [h Eh].
    assert (Ea : S (3 * S k) = (2 * j + 1)%nat).
    { assert (J = 3 * h) by (unfold J, carry_j; rewrite Eh; Z.to_euclidean_division_equations; lia).
      lia. }
    rewrite Ea.
    eapply progress_evstep_trans; [apply B_odd; lia|].
    rewrite Ej, Vn, M, G'. apply evstep_refl.
  - assert (OD : Z.odd (Z.of_nat (S k)) = true) by (rewrite <- Z.negb_even, EV; reflexivity).
    apply Z.odd_spec in OD. destruct OD as [h Eh].
    assert (Ea : S (3 * S k) = (2 * j)%nat).
    { assert (J = 3 * h + 2) by (unfold J, carry_j; rewrite Eh; Z.to_euclidean_division_equations; lia).
      lia. }
    rewrite Ea.
    eapply progress_evstep_trans; [apply B_even; lia|].
    rewrite Ej, Vn, M, G'. apply evstep_refl.
Qed.

Lemma parse_len u (Hu : 0 < u) k :
  forall y l, (Pos.to_nat y <= k)%nat -> parse_pos y 0 = Some (l, u) ->
  (exists c, seg_len l = 2 * c /\ 0 <= c) /\ l <> [].
Proof.
  induction k as [|k IH]; intros y l Hk Hp.
  - pose proof (Pos2Nat.is_pos y). lia.
  - destruct (parse_split y 0 l u Hp Hu) as (m & g & w & t & E1 & E2 & E3).
    subst l. split; [|discriminate].
    cbn [seg_len].
    destruct g.
    + assert (Lt : (Pos.to_nat w <= k)%nat).
      { assert (Zpos w < Zpos y).
        { rewrite E1. pose proof (pow_nat_pos (2 * m)). cbn [digit_val]. nia. }
        lia. }
      destruct (IH w t Lt E3) as [[c' [C1 C2]] _].
      exists (Z.of_nat m + 1 + c'). lia.
    + destruct E3 as [E3 _]. subst t. exists (Z.of_nat m + 1). cbn [seg_len]. lia.
    + destruct E3 as [E3 _]. subst t. exists (Z.of_nat m + 1). cbn [seg_len]. lia.
Qed.

Lemma triple_half a b :
  Z.even a = true -> 3 * (a + b) / 2 = 3 * a / 2 + 3 * b / 2.
Proof.
  intros H. apply Z.even_spec in H. destruct H as [h ->].
  replace (3 * (2 * h + b)) with (3 * b + (3 * h) * 2) by ring.
  replace (3 * (2 * h)) with ((3 * h) * 2) by ring.
  rewrite Z.div_add, Z.div_mul by lia. lia.
Qed.

Lemma read_loop (l : list segment) y u (n' : nat) d v (s : side) :
  parse_pos y 0 = Some (l, u) -> 0 < u < 2 ^ Z.of_nat n' ->
  0 <= d -> 1 <= v -> read_fits false d v l = true ->
  let df := d + 3 * seg_len l / 2 + 1 in
  let vf := seg_eta l + (2 * v - 4) * 2 ^ (3 * seg_len l / 2) + seg_sum 1 l in
  count_cfg d v (S0 >> gamma (Z.to_nat (seg_len l) + n') (Zpos y) *> s) -->+
  count_cfg df vf (sgamma n' u *> s) /\ 0 <= df /\ 1 <= vf <= 2 ^ df.
Proof.
  revert y d v. induction l as [|sg l IH]; intros y d v Hp Hu Hd Hv Hf.
  - destruct (parse_len u ltac:(lia) (Pos.to_nat y) y [] ltac:(lia) Hp) as [_ X]. contradiction.
  - destruct (parse_split y 0 (sg :: l) u Hp ltac:(lia)) as (m & g & w & t & E1 & E2 & E3).
    injection E2 as E2 E2'. subst t sg.
    cbn [read_fits] in Hf.
    repeat (apply andb_true_iff in Hf; destruct Hf as [Hf ?]).
    apply Z.leb_le in Hf. apply Z.ltb_lt in H0. rename H into Hrest. rename H0 into Hsmall.
    assert (Hn' : exists r, n' = S r).
    { destruct n'; [change (2 ^ Z.of_nat 0) with 1 in Hu; lia|]. eauto. }
    destruct Hn' as [n0 Hn'].
    destruct g; cbn [snd fst digit_val] in *; change (m + (m + 0))%nat with (2 * m)%nat in *.
    + destruct (parse_len u ltac:(lia) (Pos.to_nat w) w l ltac:(lia) E3) as [[c [C1 C2]] Cne].
      set (k := (2 * m)%nat) in *.
      assert (Ek : seg_k (Z.of_nat k + 2, qd1) = Z.of_nat (S k)) by (unfold seg_k; cbn [fst snd]; lia).
      rewrite Ek in *.
      unfold add_v in *.
      set (wv := v + 2 * (2 ^ Z.of_nat (S k) - 1)) in *.
      set (d' := carry_d (Z.of_nat (S k)) d) in *.
      set (v' := carry_v (Z.of_nat (S k)) wv) in *.
      set (q := Z.to_nat (seg_len l)).
      assert (Ey : Zpos y = 2 ^ Z.of_nat k * (2 * (2 * Zpos w) + 1)) by (rewrite E1; ring).
      assert (Elen : (Z.to_nat (seg_len ((Z.of_nat k + 2, qd1) :: l))%Z + n' =
        S k + S (q + n'))%nat) by (cbn [seg_len]; unfold q; lia).
      assert (Hj : carry_j (Z.of_nat (S k)) = 3 * Z.of_nat m + 2).
      { unfold carry_j, k. Z.to_euclidean_division_equations; lia. }
      assert (Hd' : d' = d + 3 * Z.of_nat m + 3) by (unfold d', carry_d; lia).
      assert (Pd0 : 0 < 2 ^ d') by (apply Z.pow_pos_nonneg; lia).
      assert (Pk2 : 2 <= 2 ^ Z.of_nat (S k)).
      { rewrite pow_nat_succ. pose proof (pow_nat_pos k). lia. }
      assert (Hv' : 2 <= v').
      { unfold v', carry_v. rewrite Hj.
        assert (0 < 2 ^ (3 * Z.of_nat m + 2)) by (apply Z.pow_pos_nonneg; lia).
        unfold wv. nia. }
      assert (Ev : Z.even (Z.of_nat (S k)) = false).
      { unfold k. rewrite Nat2Z.inj_succ, Nat2Z.inj_mul. change (Z.of_nat 2) with 2.
        rewrite Z.even_succ, Z.odd_mul. reflexivity. }
      destruct (IH w d' (v' + 1) E3 Hu ltac:(lia) ltac:(lia) Hrest) as (R & B1 & B2).
      fold q in R.
      assert (Hseg : 3 * seg_len ((Z.of_nat k + 2, qd1) :: l) / 2 =
        3 * Z.of_nat m + 3 + 3 * seg_len l / 2).
      { cbn [seg_len]. rewrite triple_half.
        - f_equal. unfold k. Z.to_euclidean_division_equations; lia.
        - unfold k. replace (Z.of_nat (2 * m) + 2) with (2 * (Z.of_nat m + 1)) by lia.
          rewrite Z.even_mul. reflexivity. }
      assert (Eta : seg_eta ((Z.of_nat k + 2, qd1) :: l) = seg_eta l).
      { unfold seg_eta. destruct l; [contradiction|reflexivity]. }
      assert (Sum : seg_sum 1 ((Z.of_nat k + 2, qd1) :: l) =
        2 ^ (3 * Z.of_nat m + 3 + 3 * seg_len l / 2) * (2 ^ (Z.of_nat (S k) + 2) - 1) + seg_sum 1 l).
      { cbn [seg_sum]. fold seg_len. rewrite Hseg, Ek. reflexivity. }
      assert (Df : d + 3 * seg_len ((Z.of_nat k + 2, qd1) :: l) / 2 + 1 =
        d' + 3 * seg_len l / 2 + 1) by (rewrite Hseg, Hd'; lia).
      assert (Vf : seg_eta ((Z.of_nat k + 2, qd1) :: l) +
        (2 * v - 4) * 2 ^ (3 * seg_len ((Z.of_nat k + 2, qd1) :: l) / 2) +
        seg_sum 1 ((Z.of_nat k + 2, qd1) :: l) =
        seg_eta l + (2 * (v' + 1) - 4) * 2 ^ (3 * seg_len l / 2) + seg_sum 1 l).
      { rewrite Eta, Sum, Hseg.
        assert (0 <= 3 * seg_len l / 2) by (rewrite C1; Z.to_euclidean_division_equations; lia).
        rewrite (Z.pow_add_r 2 (3 * Z.of_nat m + 3)) by lia.
        assert (Pj : 2 ^ (3 * Z.of_nat m + 3) = 2 * 2 ^ (3 * Z.of_nat m + 2)).
        { replace (3 * Z.of_nat m + 3) with (Z.succ (3 * Z.of_nat m + 2)) by lia.
          apply Z.pow_succ_r. lia. }
        unfold v', carry_v. rewrite Hj, Pj. unfold wv.
        replace (2 ^ (Z.of_nat (S k) + 2)) with (4 * 2 ^ Z.of_nat (S k))
          by (rewrite (Z.pow_add_r 2 (Z.of_nat (S k)) 2) by lia; change (2 ^ 2) with 4; lia).
        ring. }
      cbv zeta. unfold segment in *. rewrite Df, Vf. split; [|split; assumption].
      rewrite Elen, Ey, zero_gamma_split.
      eapply progress_trans; [apply segment_run; assumption|].
      fold wv d' v'. rewrite Ev.
      assert (T : sgamma (S (q + n')) (2 * Zpos w) *> s = S0 >> S0 >> gamma (q + n') (Zpos w) *> s).
      { change (2 * Zpos w) with (0 + 2 * Zpos w).
        cbn [gamma]. rewrite odd_add_even, div2_add_even. reflexivity. }
      rewrite T.
      assert (U1 : exists x, gamma (q + n') (Zpos w) *> s = S0 >> x).
      { rewrite Hn'. replace (q + S n0)%nat with (S (q + n0)) by lia.
        rewrite gamma_head. eexists. reflexivity. }
      destruct U1 as [x U1]. rewrite U1.
      eapply progress_trans.
      { apply (peel_nonpow _ d'); [lia|]. rewrite (Z.pow_add_r 2 d' 1) by lia. lia. }
      replace (2 ^ (d' + 1) - v' - 1) with (2 ^ (d' + 1) - (v' + 1)) by lia.
      rewrite <- U1. exact R.
    + destruct E3 as [-> ->].
      set (k := (2 * m + 1)%nat) in *.
      assert (Ek : seg_k (Z.of_nat (2 * m) + 2, qd2) = Z.of_nat (S k))
        by (unfold seg_k, k; cbn [fst snd]; lia).
      rewrite Ek in *.
      unfold add_v in *.
      set (wv := v + 2 * (2 ^ Z.of_nat (S k) - 1)) in *.
      set (d' := carry_d (Z.of_nat (S k)) d) in *.
      set (v' := carry_v (Z.of_nat (S k)) wv) in *.
      assert (Ey : Zpos y = 2 ^ Z.of_nat k * (2 * Zpos w + 1)).
      { rewrite E1. unfold k. rewrite (Nat2Z.inj_add (2 * m) 1), Z.pow_add_r by lia.
        change (2 ^ Z.of_nat 1) with 2. ring. }
      assert (Elen : (Z.to_nat (seg_len [(Z.of_nat (2 * m) + 2, qd2)])%Z + n' = S k + n')%nat)
        by (cbn [seg_len]; unfold k; lia).
      assert (Hj : carry_j (Z.of_nat (S k)) = 3 * Z.of_nat m + 3).
      { unfold carry_j, k. Z.to_euclidean_division_equations; lia. }
      assert (Hd' : d' = d + 3 * Z.of_nat m + 4) by (unfold d', carry_d; lia).
      assert (Ev : Z.even (Z.of_nat (S k)) = true).
      { unfold k. replace (Z.of_nat (S (2 * m + 1))) with (2 * (Z.of_nat m + 1)) by lia.
        rewrite Z.even_mul. reflexivity. }
      assert (Hseg : 3 * seg_len [(Z.of_nat (2 * m) + 2, qd2)] / 2 = 3 * Z.of_nat m + 3).
      { cbn [seg_len]. Z.to_euclidean_division_equations; lia. }
      assert (Sum : seg_sum 1 [(Z.of_nat (2 * m) + 2, qd2)] =
        2 ^ (3 * Z.of_nat m + 3) * (2 ^ (Z.of_nat (S k) + 2) - 1)).
      { cbn [seg_sum]. change (Z.of_nat (2 * m) + 2 + 0) with (seg_len [(Z.of_nat (2 * m) + 2, qd2)]).
        rewrite Hseg, Ek. cbn [seg_sum]. lia. }
      assert (Eta : seg_eta [(Z.of_nat (2 * m) + 2, qd2)] = 1) by reflexivity.
      assert (Vf : seg_eta [(Z.of_nat (2 * m) + 2, qd2)] +
        (2 * v - 4) * 2 ^ (3 * seg_len [(Z.of_nat (2 * m) + 2, qd2)] / 2) +
        seg_sum 1 [(Z.of_nat (2 * m) + 2, qd2)] = v').
      { rewrite Eta, Sum, Hseg. unfold v', carry_v. rewrite Hj. unfold wv.
        replace (2 ^ (Z.of_nat (S k) + 2)) with (4 * 2 ^ Z.of_nat (S k))
          by (rewrite (Z.pow_add_r 2 (Z.of_nat (S k)) 2) by lia; change (2 ^ 2) with 4; lia).
        ring. }
      assert (Df : d + 3 * seg_len [(Z.of_nat (2 * m) + 2, qd2)] / 2 + 1 = d')
        by (rewrite Hseg, Hd'; lia).
      cbv zeta. unfold segment in *. rewrite Df, Vf.
      cbn [read_fits] in Hrest. apply Z.leb_le in Hrest.
      assert (Hv' : 1 <= v').
      { unfold v', carry_v. rewrite Hj.
        assert (0 < 2 ^ (3 * Z.of_nat m + 3)) by (apply Z.pow_pos_nonneg; lia).
        pose proof (pow_nat_pos (S k)). unfold wv. nia. }
      split; [|lia].
      rewrite Elen, Ey, zero_gamma_split. rewrite Hn'.
      eapply progress_evstep_trans; [apply segment_run; assumption|].
      fold wv d' v'. rewrite Ev. apply evstep_refl.
    + destruct E3 as [-> ->].
      set (k := (2 * m)%nat) in *.
      assert (Ek : seg_k (Z.of_nat k + 2, qd3) = Z.of_nat (S k))
        by (unfold seg_k; cbn [fst snd]; lia).
      rewrite Ek in *.
      unfold add_v in *.
      set (wv := v + 2 * (2 ^ Z.of_nat (S k) - 1)) in *.
      set (d' := carry_d (Z.of_nat (S k)) d) in *.
      set (v' := carry_v (Z.of_nat (S k)) wv) in *.
      assert (Ey : Zpos y = 2 ^ Z.of_nat k * (2 * (1 + 2 * Zpos w) + 1)) by (rewrite E1; ring).
      assert (Elen : (Z.to_nat (seg_len [(Z.of_nat k + 2, qd3)])%Z + n' = S k + S n')%nat)
        by (cbn [seg_len]; lia).
      assert (Hj : carry_j (Z.of_nat (S k)) = 3 * Z.of_nat m + 2).
      { unfold carry_j, k. Z.to_euclidean_division_equations; lia. }
      assert (Hd' : d' = d + 3 * Z.of_nat m + 3) by (unfold d', carry_d; lia).
      assert (Pd0 : 0 < 2 ^ d') by (apply Z.pow_pos_nonneg; lia).
      assert (Ev : Z.even (Z.of_nat (S k)) = false).
      { unfold k. rewrite Nat2Z.inj_succ, Nat2Z.inj_mul. change (Z.of_nat 2) with 2.
        rewrite Z.even_succ, Z.odd_mul. reflexivity. }
      assert (Hseg : 3 * seg_len [(Z.of_nat k + 2, qd3)] / 2 = 3 * Z.of_nat m + 3).
      { cbn [seg_len]. unfold k. Z.to_euclidean_division_equations; lia. }
      assert (Sum : seg_sum 1 [(Z.of_nat k + 2, qd3)] =
        2 ^ (3 * Z.of_nat m + 3) * (2 ^ (Z.of_nat (S k) + 2) - 1)).
      { cbn [seg_sum]. change (Z.of_nat k + 2 + 0) with (seg_len [(Z.of_nat k + 2, qd3)]).
        rewrite Hseg, Ek. cbn [seg_sum]. lia. }
      assert (Eta : seg_eta [(Z.of_nat k + 2, qd3)] = 4) by reflexivity.
      assert (Vf : seg_eta [(Z.of_nat k + 2, qd3)] +
        (2 * v - 4) * 2 ^ (3 * seg_len [(Z.of_nat k + 2, qd3)] / 2) +
        seg_sum 1 [(Z.of_nat k + 2, qd3)] = 2 * v' + 2).
      { rewrite Eta, Sum, Hseg.
        assert (Pj : 2 ^ (3 * Z.of_nat m + 3) = 2 * 2 ^ (3 * Z.of_nat m + 2)).
        { replace (3 * Z.of_nat m + 3) with (Z.succ (3 * Z.of_nat m + 2)) by lia.
          apply Z.pow_succ_r. lia. }
        unfold v', carry_v. rewrite Hj, Pj. unfold wv.
        replace (2 ^ (Z.of_nat (S k) + 2)) with (4 * 2 ^ Z.of_nat (S k))
          by (rewrite (Z.pow_add_r 2 (Z.of_nat (S k)) 2) by lia; change (2 ^ 2) with 4; lia).
        ring. }
      assert (Df : d + 3 * seg_len [(Z.of_nat k + 2, qd3)] / 2 + 1 = d' + 1)
        by (rewrite Hseg, Hd'; lia).
      cbv zeta. unfold segment in *. rewrite Df, Vf.
      cbn [read_fits] in Hrest. apply Z.leb_le in Hrest.
      assert (Hv' : 2 <= v').
      { unfold v', carry_v. rewrite Hj.
        assert (0 < 2 ^ (3 * Z.of_nat m + 2)) by (apply Z.pow_pos_nonneg; lia).
        pose proof (pow_nat_pos (S k)).
        assert (2 <= 2 ^ Z.of_nat (S k)).
        { rewrite pow_nat_succ. pose proof (pow_nat_pos k). lia. }
        unfold wv. nia. }
      split; [|lia].
      rewrite Elen, Ey, zero_gamma_split.
      eapply progress_trans; [apply segment_run; assumption|].
      fold wv d' v'. rewrite Ev.
      assert (T : sgamma (S n') (1 + 2 * Zpos w) *> s = S0 >> S1 >> gamma n' (Zpos w) *> s).
      { cbn [gamma]. rewrite odd_add_even, div2_add_even. reflexivity. }
      rewrite T.
      assert (U1 : gamma n' (Zpos w) *> s = S0 >> sgamma n' (Zpos w) *> s).
      { rewrite Hn'. reflexivity. }
      assert (U2 : exists x, sgamma n' (Zpos w) *> s = S0 >> x).
      { rewrite Hn'. eexists. reflexivity. }
      destruct U2 as [x U2]. rewrite U1.
      eapply progress_trans.
      { apply (B_zero_one _ d'); [lia|]. rewrite (Z.pow_add_r 2 d' 1) by lia. lia. }
      unfold count_cfg.
      replace (2 ^ (d' + 1 + 1) - (2 * v' + 2)) with (2 * (2 ^ (d' + 1) - v') - 1 - 1)
        by (rewrite (Z.pow_add_r 2 (d' + 1) 1) by lia; lia).
      rewrite U2.
      apply (peel_nonpow _ (d' + 1)); [lia|].
      rewrite (Z.pow_add_r 2 (d' + 1) 1), (Z.pow_add_r 2 d' 1) by lia. lia.
Qed.

Lemma read_fits_first M y l u :
  parse_pos y 0 = Some (l, u) -> 0 < u ->
  read_fits true M 0 l = read_fits false M 1 l.
Proof.
  intros Hp Hu.
  destruct (parse_split y 0 l u Hp Hu) as (m & g & w & t & _ & -> & _).
  cbn [read_fits]. unfold add_v.
  set (k := seg_k (0 + Z.of_nat (2 * m) + 2, g)).
  assert (Hk : 0 <= k) by (unfold k, seg_k; cbn [fst snd]; destruct g; lia).
  replace (1 + 2 * (2 ^ k - 1)) with (2 ^ (k + 1) - 1)
    by (rewrite (Z.pow_add_r 2 k 1) by lia; change (2 ^ 1) with 2; lia).
  reflexivity.
Qed.

Lemma read_run M p A l u :
  2 <= M -> 0 < A < 2 ^ p -> parse A = Some (l, u) ->
  read_fits true M 0 l = true -> seg_len l < p -> 0 < u < 2 ^ (p - seg_len l) ->
  forall s : side,
  E_cfg (2 ^ M) (gamma (Z.to_nat p) (A - 1) *> s) -->+
  count_cfg (read_D M l) (read_e l) (sgamma (Z.to_nat (p - seg_len l)) u *> s) /\
  0 <= read_D M l /\ 1 <= read_e l <= 2 ^ read_D M l.
Proof.
  intros HM HA Hp Hf Hq Hu s.
  destruct A as [|y|y]; try lia. cbn [parse] in Hp.
  destruct (parse_len u ltac:(lia) (Pos.to_nat y) y l ltac:(lia) Hp) as [[c [C1 C2]] _].
  assert (Hp0 : 0 <= p).
  { destruct (Z_lt_le_dec p 0); [|assumption]. rewrite Z.pow_neg_r in HA; lia. }
  set (n' := Z.to_nat (p - seg_len l)).
  assert (En : Z.to_nat p = (Z.to_nat (seg_len l) + n')%nat) by (unfold n'; lia).
  assert (Hu' : 0 < u < 2 ^ Z.of_nat n') by (unfold n'; rewrite Z2Nat.id by lia; lia).
  rewrite (read_fits_first M y l u Hp ltac:(lia)) in Hf.
  destruct (read_loop l y u n' M 1 s Hp Hu' ltac:(lia) ltac:(lia) Hf) as (R & B1 & B2).
  assert (Df : M + 3 * seg_len l / 2 + 1 = read_D M l) by reflexivity.
  assert (Vf : seg_eta l + (2 * 1 - 4) * 2 ^ (3 * seg_len l / 2) + seg_sum 1 l = read_e l).
  { unfold read_e. destruct (parse_split y 0 l u Hp ltac:(lia)) as (m & g & w & t & _ & E2 & _).
    rewrite E2. cbn [seg_sum]. lia. }
  rewrite Df, Vf in *. split; [|split; assumption].
  destruct (low_zero (Z.to_nat p) (Zpos y - 1) s) as (t & rest & A1 & A2).
  { rewrite Z2Nat.id by lia. lia. }
  rewrite A1.
  replace (2 ^ M) with (2 ^ Z.of_nat (Z.to_nat M)) by (rewrite Z2Nat.id by lia; reflexivity).
  eapply progress_trans; [apply inc_first|].
  rewrite ones_false.
  assert (T : [S0] ^^ (3 * t + 3) *> S1 >> rest = S0 >> gamma (Z.to_nat p) (Zpos y) *> s).
  { replace (Z.pos y - 1 + 1) with (Z.pos y) in A2 by lia.
    assert (Np : exists n0, Z.to_nat p = S n0).
    { destruct (Z.to_nat p) eqn:X; [|eauto].
      assert (p = 0) by lia. subst p. change (2 ^ 0) with 1 in HA. lia. }
    destruct Np as [n0 Np]. rewrite Np in A2 |- *.
    rewrite (gamma_head n0). cbn [Str_app]. rewrite <- A2.
    replace (3 * t + 3)%nat with (3 * t + 1 + 2)%nat by lia.
    rewrite (Nat.add_comm (3 * t + 1) 2), lpow_add, Str_app_assoc.
    cbn [lpow app Str_app]. do 2 f_equal.
    rewrite lpow_add, Str_app_assoc, zeros_three. reflexivity. }
  rewrite T.
  replace (2 ^ Z.of_nat (Z.to_nat M + 1) - 1) with (2 ^ (M + 1) - 1).
  2:{ rewrite Nat2Z.inj_add, Z2Nat.id by lia. reflexivity. }
  change (E_cfg (2 ^ (M + 1) - 1) (S0 >> gamma (Z.to_nat p) (Z.pos y) *> s))
    with (count_cfg M 1 (S0 >> gamma (Z.to_nat p) (Z.pos y) *> s)).
  rewrite En at 1. exact R.
Qed.

Theorem W28_next_run z z' :
  next z = Some z' -> W28_config z -[ W28 ]->+ W28_config z'.
Proof.
  intros H. unfold next in H.
  destruct (start_ok z) eqn:OK; [|discriminate].
  destruct (read z) as [o|] eqn:RD; [|discriminate].
  destruct (next_raw z o) as [z0|] eqn:NR; [|discriminate].
  destruct (start_in_range z0) eqn:RG; [|discriminate].
  injection H as ->.
  unfold start_ok in OK. apply andb_true_iff in OK. destruct OK as [OK _].
  apply andb_true_iff in OK. destruct OK as [HA HP].
  unfold start_in_range in HA. apply andb_true_iff in HA. destruct HA as [HA1 HA2].
  apply Z.ltb_lt in HA1, HA2.
  apply orb_true_iff in HP. rewrite !Z.eqb_eq in HP.
  unfold read in RD.
  destruct (parse (st_A z)) as [[l u]|] eqn:PA; [|discriminate].
  destruct (_ && _) eqn:C in RD; [|discriminate].
  injection RD as <-.
  apply andb_true_iff in C. destruct C as [C Cu].
  apply andb_true_iff in C. destruct C as [C Cu0].
  apply andb_true_iff in C. destruct C as [Cf Cq].
  apply Z.ltb_lt in Cu, Cu0, Cq.
  assert (Hp1 : 1 <= st_p z).
  { destruct (Z_lt_le_dec (st_p z) 1); [|assumption].
    destruct (Z.eq_dec (st_p z) 0) as [E0|E0].
    - rewrite E0 in HA2. change (2 ^ 0) with 1 in HA2. lia.
    - rewrite Z.pow_neg_r in HA2; lia. }
  assert (HM : 2 <= st_M z) by lia.
  unfold W28_config at 1.
  destruct (read_run (st_M z) (st_p z) (st_A z) l u HM (conj HA1 HA2) PA Cf Cq (conj Cu0 Cu)
    (mark_word (st_h z) *> const S0)) as (R1 & HD & He).
  eapply progress_evstep_trans; [exact R1|]. clear R1.
  unfold next_raw in NR. cbv zeta in NR. cbn [res_q res_u res_D res_e] in NR.
  set (q := seg_len l) in *.
  set (Dv := read_D (st_M z) l) in *.
  set (e := read_e l) in *.
  set (lv := st_p z - q) in *.
  assert (Hlv : 1 <= lv) by (unfold lv; lia).
  set (ln := Z.to_nat lv).
  assert (Eln : Z.of_nat ln = lv) by (unfold ln; lia).
  assert (Huln : 0 < u < 2 ^ Z.of_nat ln) by (rewrite Eln; lia).
  assert (Plv : 0 < 2 ^ lv) by (apply Z.pow_pos_nonneg; lia).
  destruct (st_h z) eqn:Hh; cbn [mark_word].
  - cbn [Str_app].
    set (Y := blank_Y Dv u e) in *.
    set (f := Z.log2 Y) in *.
    destruct (_ && _) eqn:C in NR; [|discriminate].
    apply andb_true_iff in C. destruct C as [C Cf2].
    apply andb_true_iff in C. destruct C as [CY Cuf].
    apply Z.ltb_lt in CY, Cuf.
    apply orb_true_iff in Cf2. rewrite !Z.eqb_eq in Cf2.
    assert (Hf0 : 0 <= f) by apply Z.log2_nonneg.
    assert (HY : 2 ^ f <= Y < 2 ^ (f + 1)).
    { unfold f. rewrite Z.add_1_r. apply Z.log2_spec. assumption. }
    rewrite (Z.pow_add_r 2 f 1) in HY by lia. change (2 ^ 1) with 2 in HY.
    assert (Hf1 : 1 <= f).
    { destruct (Z.eq_dec f 0) as [E0|E0]; [rewrite E0 in Cuf; change (2 ^ 0) with 1 in Cuf; lia|lia]. }
    set (fn := Z.to_nat f).
    assert (Efn : Z.of_nat fn = f) by (unfold fn; lia).
    assert (PD : 2 ^ Dv = 2 * 2 ^ (Dv - 1)).
    { replace Dv with (Z.succ (Dv - 1)) at 1 by lia. rewrite Z.pow_succ_r by lia. reflexivity. }
    assert (Hext : sgamma ln u *> const S0 = sgamma fn u *> const S0).
    { destruct (le_ge_dec fn ln) as [G|G].
      - apply sgamma_extend; [rewrite Efn; lia|assumption].
      - symmetry. apply sgamma_extend; [assumption|lia]. }
    fold ln. rewrite Hext.
    assert (EY : Y = 2 ^ (Dv - 1) + u - (e + 1) / 2) by reflexivity.
    assert (Hb : e + 2 * (Y - u) = 2 ^ Dv - (if Z.even e then 0 else 1)).
    { rewrite EY, PD. destruct (Z.even e) eqn:EV.
      - apply Z.even_spec in EV. destruct EV as [h ->].
        Z.to_euclidean_division_equations; lia.
      - assert (OD : Z.odd e = true) by (rewrite <- Z.negb_even, EV; reflexivity).
        apply Z.odd_spec in OD. destruct OD as [h ->].
        Z.to_euclidean_division_equations; lia. }
    eapply evstep_trans.
    { apply (bump fn u Y); rewrite ?Efn, ?Hb; destruct (Z.even e); lia. }
    rewrite Efn, Hb.
    destruct (Z.even e) eqn:EV.
    + injection NR as <-. rewrite Z.sub_0_r.
      apply evstep_refl'. unfold W28_config, count_cfg. cbn [st_M st_p st_h st_A mark_word].
      replace (2 ^ (Dv + 1) - 2 ^ Dv) with (2 ^ Dv)
        by (rewrite (Z.pow_add_r 2 Dv 1) by lia; change (2 ^ 1) with 2; lia).
      fold fn. replace (Y + 1 - 2 ^ f - 1) with (Y - 2 ^ f) by lia. reflexivity.
    + unfold count_cfg at 1.
      replace (2 ^ (Dv + 1) - (2 ^ Dv - 1)) with (2 ^ Dv + 1)
        by (rewrite (Z.pow_add_r 2 Dv 1) by lia; change (2 ^ 1) with 2; lia).
      eapply evstep_trans.
      { apply progress_evstep. apply (merge fn (Y - 2 ^ f) Dv); rewrite ?Efn; lia. }
      rewrite Efn.
      destruct (f =? Dv - 1) eqn:FE.
      * apply Z.eqb_eq in FE. injection NR as <-.
        assert (PY : 2 * 2 ^ f = 2 ^ Dv).
        { rewrite FE, PD. reflexivity. }
        assert (ES : S fn = Z.to_nat Dv) by lia.
        rewrite ES.
        eapply evstep_trans.
        { apply (count_up (Z.to_nat Dv) Y); rewrite ?Z2Nat.id by lia;
            rewrite ?(Z.pow_add_r 2 Dv 1) by lia; change (2 ^ 1) with 2; lia. }
        apply evstep_refl'. unfold W28_config, count_cfg. cbn [st_M st_p st_h st_A mark_word].
        replace (2 * (2 ^ f - (Y - 2 ^ f)) + 2 * Y) with (2 ^ (Dv + 1))
          by (rewrite (Z.pow_add_r 2 Dv 1) by lia; change (2 ^ 1) with 2; lia).
        replace (2 ^ (Dv + 1 + 1) - 2 ^ (Dv + 1)) with (2 ^ (Dv + 1))
          by (rewrite (Z.pow_add_r 2 (Dv + 1) 1) by lia; change (2 ^ 1) with 2; lia).
        replace (Y + 1 - 1) with Y by lia. reflexivity.
      * apply Z.eqb_neq in FE. assert (FD : f = Dv - 2) by lia.
        assert (PY : 4 * 2 ^ f = 2 ^ Dv).
        { rewrite FD. replace Dv with (Dv - 2 + 2) at 2 by lia.
          rewrite (Z.pow_add_r 2 (Dv - 2) 2) by lia. change (2 ^ 2) with 4. lia. }
        assert (ES : S fn = Z.to_nat (Dv - 1)) by lia.
        assert (PS : 2 ^ Z.of_nat (S fn) = 2 * 2 ^ f) by (rewrite pow_nat_succ, Efn; reflexivity).
        eapply evstep_trans.
        { apply (count_up (S fn) (2 ^ Z.of_nat (S fn) - 1));
            rewrite ?(Z.pow_add_r 2 Dv 1) by lia; change (2 ^ 1) with 2; lia. }
        rewrite gamma_ones, PS.
        apply progress_evstep.
        replace (2 * (2 ^ f - (Y - 2 ^ f)) + 2 * (2 * 2 ^ f - 1)) with (2 * (2 ^ Dv - Y - 1)) by lia.
        apply (finish_return (Dv + 1) _ _ (3 * (Dv - 1) + 1)); [lia| | |assumption].
        -- right. exists (repeat false fn).
           clear. induction fn as [|k IH]; [reflexivity|]. cbn [repeat app] in *. f_equal. exact IH.
        -- rewrite ones_false. lia.
  - destruct (fill ln u Huln) as (bs & L1 & M1 & _ & R).
    fold ln.
    assert (Hv : e + 2 * (3 * 2 ^ lv - u - 1) <= 2 ^ Dv /\ 0 < e + 2 * (3 * 2 ^ lv - u - 1)).
    { unfold ret in NR. destruct (_ && _) eqn:C in NR; [|discriminate].
      rewrite !andb_true_iff in C. destruct C as [[[[[C1 C2] _] _] _] _].
      apply Z.ltb_lt in C1. apply Z.leb_le in C2. lia. }
    eapply evstep_trans; [apply R; rewrite ?Eln; lia|].
    assert (T : word bs *> [S0; S1] *> const S0 = word (bs ++ [true]) *> zeros3 *> const S0).
    { rewrite word_app, Str_app_assoc, <- const_zeros. reflexivity. }
    change Sym with sym in *. rewrite T, Eln.
    eapply evstep_trans.
    { apply progress_evstep. apply inc_step; try lia. rewrite marks_app, M1. cbn [marks]. lia. }
    rewrite marks_app, M1, length_app, L1. cbn [marks length Nat.add].
    change (hcode 2) with [S1].
    replace (ln + 1)%nat with (S ln) by lia.
    assert (PS : 2 ^ Z.of_nat (S ln) = 2 * 2 ^ lv) by (rewrite pow_nat_succ, Eln; reflexivity).
    eapply evstep_trans.
    { apply (count_up (S ln) (2 ^ Z.of_nat (S ln) - 1)); lia. }
    rewrite gamma_ones, PS.
    apply progress_evstep.
    replace (e + 2 * (2 ^ lv - 1 - u) + 2 + 2 * (2 * 2 ^ lv - 1))
      with (e + 2 * (3 * 2 ^ lv - u - 1)) by lia.
    apply (finish_return Dv _ _ (3 * (lv + 1) + 1)); [lia| | |assumption].
    + right. exists (repeat false ln).
      clear. induction ln as [|k IH]; [reflexivity|]. cbn [repeat app] in *. f_equal. exact IH.
    + rewrite ones_false. lia.
  - destruct (2 ^ (lv - 1) <? u) eqn:Cu1; [|discriminate].
    apply Z.ltb_lt in Cu1.
    destruct (fill ln u Huln) as (bs & L1 & M1 & Last & R).
    fold ln.
    assert (Hv : e + 2 * (2 ^ lv - u - 1) <= 2 ^ Dv /\ 0 < e + 2 * (2 ^ lv - u - 1)).
    { unfold ret in NR. destruct (_ && _) eqn:C in NR; [|discriminate].
      rewrite !andb_true_iff in C. destruct C as [[[[[C1 C2] _] _] _] _].
      apply Z.ltb_lt in C1. apply Z.leb_le in C2. lia. }
    eapply evstep_trans; [apply R; rewrite ?Eln; lia|].
    rewrite Eln.
    replace (e + 2 * (2 ^ lv - 1 - u)) with (e + 2 * (2 ^ lv - u - 1)) by lia.
    apply progress_evstep.
    apply (finish_return Dv _ _ (3 * lv)); [lia| | |assumption].
    + right. apply Last. rewrite Eln.
      replace lv with (Z.succ (lv - 1)) at 1 by lia. rewrite Z.pow_succ_r by lia. lia.
    + pose proof (ones_marks bs). lia.
Qed.

Theorem W28_first_run : c0 -[ W28 ]->* W28_config first_start.
Proof.
  unfold W28_config, E_cfg, first_start.
  cbn [st_M st_p st_h st_A mark_word].
  change (2 ^ 6) with 64.
  change (6 - 1) with 5.
  change (Z.to_nat 5) with 5%nat.
  cbn [left_num left_pos gamma Z.odd Z.div2 Pos.div2 bit_word app Str_app Streams.tl Streams.hd].
  solve_init.
Qed.
