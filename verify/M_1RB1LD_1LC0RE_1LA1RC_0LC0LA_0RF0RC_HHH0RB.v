(* 1RB1LD_1LC0RE_1LA1RC_0LC0LA_0RF0RC_---0RB halts. *)

From Coq Require Import Bool List Lists.Streams PeanoNat NArith PArith ZArith ZifyN Lia String.
From BusyCoq Require Import Individual62.
Import ListNotations.

Set Default Goal Selector "!".

Definition tm : TM := TM_from_str "1RB1LD_1LC0RE_1LA1RC_0LC0LA_0RF0RC_---0RB".
Arguments tm _ : simpl never.

Module Internal.

Local Open Scope N_scope.

Definition opt_bind {X Y : Type} (o : option X) (f : X -> option Y) : option Y :=
  match o with
  | None => None
  | Some x => f x
  end.

Definition opt_map {X Y : Type} (f : X -> Y) (o : option X) : option Y :=
  match o with
  | None => None
  | Some x => Some (f x)
  end.

Definition repN {X : Type} (k : N) (x : X) : list X :=
  List.repeat x (N.to_nat k).

Lemma repN_0 : forall {X : Type} (x : X), repN 0 x = [].
Proof. reflexivity. Qed.

Lemma repN_succ : forall {X : Type} (k : N) (x : X),
  repN (k + 1) x = x :: repN k x.
Proof.
  intros X k x. unfold repN.
  replace (N.to_nat (k + 1)) with (S (N.to_nat k)) by lia.
  reflexivity.
Qed.

Lemma repN_add : forall {X : Type} (a b : N) (x : X),
  repN (a + b) x = repN a x ++ repN b x.
Proof.
  intros X a b x. unfold repN.
  rewrite N2Nat.inj_add.
  induction (N.to_nat a) as [|n IH]; cbn; [reflexivity | f_equal; exact IH].
Qed.

Lemma repN_cons_app : forall {X : Type} (k : N) (x : X) (l : list X),
  repN k x ++ x :: l = x :: (repN k x ++ l).
Proof.
  intros X k x l. unfold repN.
  induction (N.to_nat k) as [|n IH]; cbn; [reflexivity | f_equal; exact IH].
Qed.

Lemma repN_1 : forall {X : Type} (x : X), repN 1 x = [x].
Proof. reflexivity. Qed.

(* Basic N power-of-2 & bitwise lemmas *)
Lemma N_pow2_pos : forall k : N, 0 < 2 ^ k.
Proof. intros k. apply N.neq_0_lt_0, N.pow_nonzero. lia. Qed.

Lemma N_pow2_ge1 : forall k : N, 1 <= 2 ^ k.
Proof. intros k. pose proof (N_pow2_pos k). lia. Qed.

Lemma N_pow2_neq0 : forall k : N, 2 ^ k <> 0.
Proof. intros k. pose proof (N_pow2_pos k). lia. Qed.

Lemma N_pow2_add : forall a b : N, 2 ^ (a + b) = 2 ^ a * 2 ^ b.
Proof. intros a b. apply N.pow_add_r. Qed.

Lemma N_pow2_succ : forall k : N, 2 ^ (k + 1) = 2 * 2 ^ k.
Proof. intros k. rewrite N_pow2_add. change (2 ^ 1) with 2. lia. Qed.

Lemma N_pow2_succ' : forall k : N, 2 ^ (k + 1) = 2 ^ k * 2.
Proof. intros k. rewrite N_pow2_succ. lia. Qed.

Lemma N_pow2_le_mono : forall a b : N, a <= b -> 2 ^ a <= 2 ^ b.
Proof. intros a b Hab. apply N.pow_le_mono_r; lia. Qed.

Lemma N_pow2_lt_iff : forall a b : N, 2 ^ a < 2 ^ b <-> a < b.
Proof.
  intros a b. split; intros H.
  - destruct (N.lt_ge_cases a b) as [Hlt | Hge]; [exact Hlt |].
    pose proof (N_pow2_le_mono b a Hge). lia.
  - apply N.pow_lt_mono_r; lia.
Qed.

Lemma N_shiftl_eq : forall a k : N, N.shiftl a k = a * 2 ^ k.
Proof. intros a k. apply N.shiftl_mul_pow2. Qed.

Lemma N_shiftr_eq : forall a k : N, N.shiftr a k = a / 2 ^ k.
Proof. intros a k. apply N.shiftr_div_pow2. Qed.

Lemma N_div2_eq : forall a : N, N.div2 a = a / 2.
Proof. intros a. apply N.div2_div. Qed.

Lemma N_even_mod : forall a : N, N.even a = N.eqb (a mod 2) 0.
Proof.
  intros a.
  destruct (N.even a) eqn:He.
  - rewrite N.even_spec in He. destruct He as [q Hq]. subst.
    symmetry. apply N.eqb_eq. rewrite N.mul_comm, N.Div0.mod_mul. reflexivity.
  - symmetry. apply N.eqb_neq. intros Hm.
    assert (Hev : N.Even a).
    { exists (a / 2). pose proof (N.div_mod a 2 ltac:(lia)). lia. }
    apply N.even_spec in Hev. congruence.
Qed.

Lemma N_odd_mod : forall a : N, N.odd a = N.eqb (a mod 2) 1.
Proof.
  intros a. rewrite <- N.negb_even, N_even_mod.
  assert (Hmod : a mod 2 = 0 \/ a mod 2 = 1) by (pose proof (N.mod_lt a 2 ltac:(lia)); lia).
  destruct Hmod as [H0 | H1]; [rewrite H0 | rewrite H1]; reflexivity.
Qed.

Lemma N_ones_eq : forall k : N, N.ones k = 2 ^ k - 1.
Proof.
  intros k. rewrite N.ones_equiv. lia.
Qed.

Lemma N_land_pow2_sub1 : forall x k : N, N.land x (2 ^ k - 1) = x mod 2 ^ k.
Proof.
  intros x k. rewrite <- N_ones_eq. apply N.land_ones.
Qed.

Lemma N_land_1 : forall x : N, N.land x 1 = x mod 2.
Proof.
  intros x. change 1 with (2 ^ 1 - 1). rewrite N_land_pow2_sub1.
  change (2 ^ 1) with 2. reflexivity.
Qed.

Lemma N_add_mul_mod_r : forall a q m : N, m <> 0 -> (a + q * m) mod m = a mod m.
Proof. intros a q m _. apply N.Div0.mod_add. Qed.

Lemma N_mul_add_mod_l : forall m q a : N, m <> 0 -> (m * q + a) mod m = a mod m.
Proof. intros m q a _. rewrite N.add_comm, N.mul_comm. apply N.Div0.mod_add. Qed.

Lemma N_add_mul_div_r : forall a q m : N, m <> 0 -> (a + q * m) / m = a / m + q.
Proof. intros a q m Hm. apply N.div_add. exact Hm. Qed.

Lemma N_mul_add_div_l : forall m q a : N, m <> 0 -> (m * q + a) / m = q + a / m.
Proof. intros m q a Hm. rewrite N.add_comm, N.mul_comm, N.div_add; [lia | exact Hm]. Qed.

Lemma N_div_div_pow : forall x a b : N, (x / 2 ^ a) / 2 ^ b = x / 2 ^ (a + b).
Proof.
  intros x a b. rewrite N.Div0.div_div, N_pow2_add. reflexivity.
Qed.

Lemma N_mod_pow_of_le : forall a b M M' : N,
  M' <= M -> a mod 2 ^ M = b mod 2 ^ M -> a mod 2 ^ M' = b mod 2 ^ M'.
Proof.
  intros a b M M' Hle H.
  assert (Hsplit : 2 ^ M = 2 ^ M' * 2 ^ (M - M')).
  { rewrite <- N_pow2_add. f_equal. lia. }
  assert (Hred : forall x, (x mod 2 ^ M) mod 2 ^ M' = x mod 2 ^ M').
  { intros x. rewrite Hsplit, N.Div0.mod_mul_r.
    rewrite (N.mul_comm (2 ^ M')), N.Div0.mod_add, N.Div0.mod_mod. reflexivity. }
  rewrite <- (Hred a), <- (Hred b), H. reflexivity.
Qed.

Lemma N_mod_pow_div_pow : forall x a b : N,
  (x mod 2 ^ (a + b)) / 2 ^ a = (x / 2 ^ a) mod 2 ^ b.
Proof.
  intros x a b. rewrite N_pow2_add, N.Div0.mod_mul_r.
  rewrite (N.mul_comm (2 ^ a)), N.div_add by (apply N_pow2_neq0).
  rewrite N.div_small by (apply N.mod_lt, N_pow2_neq0).
  lia.
Qed.

Lemma N_div_lt_of_lt_mul : forall a b c : N, b <> 0 -> a < b * c -> a / b < c.
Proof.
  intros a b c Hb Hlt. apply N.Div0.div_lt_upper_bound. exact Hlt.
Qed.

Lemma N_mul_div_cancel_r : forall a b : N, b <> 0 -> (a * b) / b = a.
Proof. intros a b Hb. apply N.div_mul. exact Hb. Qed.

Lemma N_mul_div_cancel_l : forall a b : N, a <> 0 -> (a * b) / a = b.
Proof. intros a b Ha. rewrite N.mul_comm. apply N.div_mul. exact Ha. Qed.

Lemma N_div_mod_decomp : forall x m : N, m <> 0 -> x = m * (x / m) + x mod m.
Proof. intros x m Hm. apply N.div_mod. exact Hm. Qed.

Lemma N_div_mod_decomp' : forall x m : N, m <> 0 -> x = (x / m) * m + x mod m.
Proof. intros x m Hm. pose proof (N.div_mod x m Hm). lia. Qed.

Lemma N_pow2_mul_split : forall a b c : N, a + b = c -> 2 ^ c = 2 ^ a * 2 ^ b.
Proof. intros a b c H. subst c. apply N_pow2_add. Qed.

Lemma N_lt_pow2_self : forall y : N, y < 2 ^ y.
Proof.
  intros y. induction y using N.peano_ind.
  - change (0 < 1). lia.
  - rewrite N.pow_succ_r by lia. pose proof (N_pow2_pos y). lia.
Qed.

Lemma N_lt_pow2_log2_succ : forall b : N, b < 2 ^ (N.log2 b + 1).
Proof.
  intros b. destruct (N.eq_dec b 0) as [-> | Hb].
  - change (0 < 2). lia.
  - replace (N.log2 b + 1) with (N.succ (N.log2 b)) by lia.
    apply N.log2_spec. lia.
Qed.

(* Iterate option bind on N *)
Definition iterOpt {X : Type} (f : X -> option X) (n : N) (o : option X) : option X :=
  N.iter n (fun ox => opt_bind ox f) o.

Lemma iterOpt_0 : forall {X : Type} (f : X -> option X) (o : option X),
  iterOpt f 0 o = o.
Proof. reflexivity. Qed.

Lemma iterOpt_1 : forall {X : Type} (f : X -> option X) (x : X),
  iterOpt f 1 (Some x) = f x.
Proof. reflexivity. Qed.

Lemma iterOpt_succ : forall {X : Type} (f : X -> option X) (n : N) (o : option X),
  iterOpt f (N.succ n) o = opt_bind (iterOpt f n o) f.
Proof. intros X f n o. unfold iterOpt. apply N.iter_succ. Qed.

Lemma iterOpt_add : forall {X : Type} (f : X -> option X) (n m : N) (o : option X),
  iterOpt f (n + m) o = iterOpt f n (iterOpt f m o).
Proof. intros X f n m o. unfold iterOpt. apply N.iter_add. Qed.

Lemma iterOpt_succ_front : forall {X : Type} (f : X -> option X) (n : N) (o : option X),
  iterOpt f (n + 1) o = iterOpt f n (opt_bind o f).
Proof.
  intros X f n o. rewrite iterOpt_add. reflexivity.
Qed.

Lemma iterOpt_none : forall {X : Type} (f : X -> option X) (n : N),
  iterOpt f n None = None.
Proof.
  intros X f n. induction n using N.peano_ind.
  - reflexivity.
  - rewrite iterOpt_succ, IHn. reflexivity.
Qed.

(* 2-bit blocks *)
Inductive Blk : Set := B0 | B1 | B2 | B3.

Definition blk_eqb (a b : Blk) : bool :=
  match a, b with
  | B0, B0 | B1, B1 | B2, B2 | B3, B3 => true
  | _, _ => false
  end.

Lemma blk_eqb_eq : forall a b, blk_eqb a b = true <-> a = b.
Proof. destruct a, b; cbn; split; intro H; try reflexivity; discriminate. Qed.

Definition blkHi (b : Blk) : Sym :=
  match b with B0 | B1 => S0 | B2 | B3 => S1 end.

Definition blkLo (b : Blk) : Sym :=
  match b with B0 | B2 => S0 | B1 | B3 => S1 end.

Definition mkBlk (hi lo : Sym) : Blk :=
  match hi, lo with
  | S0, S0 => B0
  | S0, S1 => B1
  | S1, S0 => B2
  | S1, S1 => B3
  end.

Lemma blkHi_mkBlk : forall hi lo, blkHi (mkBlk hi lo) = hi.
Proof. destruct hi, lo; reflexivity. Qed.

Lemma blkLo_mkBlk : forall hi lo, blkLo (mkBlk hi lo) = lo.
Proof. destruct hi, lo; reflexivity. Qed.

Fixpoint encodeBlks (bs : list Blk) : list Sym :=
  match bs with
  | [] => []
  | b :: bs' => blkHi b :: blkLo b :: encodeBlks bs'
  end.

Fixpoint encodeBlksRev (bs : list Blk) : list Sym :=
  match bs with
  | [] => []
  | b :: bs' => blkLo b :: blkHi b :: encodeBlksRev bs'
  end.

Fixpoint realignOdd (c : Sym) (bs : list Blk) : list Blk :=
  match bs with
  | [] => match c with S0 => [] | S1 => [B2] end
  | b :: bs' => mkBlk c (blkHi b) :: realignOdd (blkLo b) bs'
  end.

Lemma Str_app_nil_zero : [] *> const S0 = [S0] *> const S0.
Proof. cbn. rewrite <- const_unfold. reflexivity. Qed.

Lemma Str_app_one_oneZero : [S1] *> const S0 = [S1; S0] *> const S0.
Proof. cbn. rewrite <- const_unfold. reflexivity. Qed.

Lemma encodeBlks_realignOdd : forall (bs : list Blk) (c : Sym),
  (c :: encodeBlks bs) *> const S0 = encodeBlks (realignOdd c bs) *> const S0.
Proof.
  induction bs as [|b bs IH]; intros c.
  - destruct c; cbn; rewrite <- const_unfold; reflexivity.
  - cbn. rewrite blkHi_mkBlk, blkLo_mkBlk.
    f_equal. f_equal. apply IH.
Qed.

(* Raw machine state & BusyCoq bridge *)
Record State462 := mkSt {
  st_q : Q;
  st_hd : Sym;
  st_l : list Sym;
  st_r : list Sym
}.

Definition to_cfg (s : State462) : Q * tape :=
  (st_q s, (const S0 <* st_l s, st_hd s, st_r s *> const S0)).

Definition stepLF (q' : Q) (w : Sym) (l r : list Sym) : State462 :=
  match l with
  | [] => mkSt q' S0 [] (w :: r)
  | b :: bs => mkSt q' b bs (w :: r)
  end.

Definition stepRF (q' : Q) (w : Sym) (l r : list Sym) : State462 :=
  match r with
  | [] => mkSt q' S0 (w :: l) []
  | b :: bs => mkSt q' b (w :: l) bs
  end.

Definition step462 (s : State462) : option State462 :=
  match st_q s, st_hd s with
  | A, S0 => Some (stepRF B S1 (st_l s) (st_r s))
  | A, S1 => Some (stepLF D S1 (st_l s) (st_r s))
  | B, S0 => Some (stepLF C S1 (st_l s) (st_r s))
  | B, S1 => Some (stepRF E S0 (st_l s) (st_r s))
  | C, S0 => Some (stepLF A S1 (st_l s) (st_r s))
  | C, S1 => Some (stepRF C S1 (st_l s) (st_r s))
  | D, S0 => Some (stepLF C S0 (st_l s) (st_r s))
  | D, S1 => Some (stepLF A S0 (st_l s) (st_r s))
  | E, S0 => Some (stepRF F S0 (st_l s) (st_r s))
  | E, S1 => Some (stepRF C S0 (st_l s) (st_r s))
  | F, S0 => None
  | F, S1 => Some (stepRF B S0 (st_l s) (st_r s))
  end.

Definition start462 : State462 := mkSt A S0 [] [].

Lemma to_cfg_start462 : to_cfg start462 = c0.
Proof. reflexivity. Qed.

Lemma stepRF_sound : forall q q' s w l r,
  tm (q, s) = Some (w, R, q') ->
  to_cfg (mkSt q s l r) -[ tm ]-> to_cfg (stepRF q' w l r).
Proof.
  intros q q' s w l r H. unfold to_cfg; cbn.
  destruct r as [|b bs]; cbn.
  - exact (step_right (l := l *> 0inf) (r := 0inf) H).
  - exact (step_right (l := l *> 0inf) (r := b >> bs *> 0inf) H).
Qed.

Lemma stepLF_sound : forall q q' s w l r,
  tm (q, s) = Some (w, L, q') ->
  to_cfg (mkSt q s l r) -[ tm ]-> to_cfg (stepLF q' w l r).
Proof.
  intros q q' s w l r H. unfold to_cfg; cbn.
  destruct l as [|b bs]; cbn.
  - exact (step_left (l := 0inf) (r := r *> 0inf) H).
  - exact (step_left (l := b >> bs *> 0inf) (r := r *> 0inf) H).
Qed.

Lemma step462_sound : forall s s',
  step462 s = Some s' ->
  to_cfg s -[ tm ]-> to_cfg s'.
Proof.
  intros [q hd l r] s' H.
  destruct q, hd; cbn in H; try discriminate;
    inversion H; subst; clear H;
    first [apply stepRF_sound | apply stepLF_sound]; vm_compute; reflexivity.
Qed.

Lemma step462_none_halted : forall s,
  step462 s = None ->
  halted tm (to_cfg s).
Proof.
  intros [q hd l r] H.
  destruct q, hd; cbn in H; try discriminate.
  unfold halted, to_cfg; cbn. vm_compute. reflexivity.
Qed.

Fixpoint runPowP (k : nat) (s : State462) : option State462 :=
  match k with
  | O => step462 s
  | S k' =>
    match runPowP k' s with
    | None => None
    | Some s' => runPowP k' s'
    end
  end.

Lemma runPowP_sound : forall k s s',
  runPowP k s = Some s' ->
  to_cfg s -[ tm ]->* to_cfg s'.
Proof.
  induction k as [|k IH]; intros s s' H; cbn in H.
  - apply evstep_one. apply step462_sound. exact H.
  - destruct (runPowP k s) as [sm|] eqn:E; [|discriminate].
    eapply evstep_trans; [apply IH; exact E | apply IH; exact H].
Qed.

Definition run58032 (s : State462) : option State462 :=
  opt_bind (runPowP 13 s) (fun s =>
  opt_bind (runPowP 13 s) (fun s =>
  opt_bind (runPowP 13 s) (fun s =>
  opt_bind (runPowP 13 s) (fun s =>
  opt_bind (runPowP 13 s) (fun s =>
  opt_bind (runPowP 13 s) (fun s =>
  opt_bind (runPowP 13 s) (fun s =>
  opt_bind (runPowP 9 s) (fun s =>
  opt_bind (runPowP 7 s) (fun s =>
  opt_bind (runPowP 5 s) (runPowP 4)))))))))).

Lemma opt_bind_some_evstep : forall (o : option State462) (f : State462 -> option State462) (s0 s2 : State462),
  (forall s1, o = Some s1 -> to_cfg s0 -[ tm ]->* to_cfg s1) ->
  (forall s1, f s1 = Some s2 -> to_cfg s1 -[ tm ]->* to_cfg s2) ->
  opt_bind o f = Some s2 ->
  to_cfg s0 -[ tm ]->* to_cfg s2.
Proof.
  intros o f s0 s2 Ho Hf Hb. destruct o as [s1|] eqn:Eo; [|discriminate].
  cbn in Hb. eapply evstep_trans; [apply Ho; reflexivity | apply Hf; exact Hb].
Qed.

Lemma run58032_sound : forall s s',
  run58032 s = Some s' ->
  to_cfg s -[ tm ]->* to_cfg s'.
Proof.
  intros s s' H. unfold run58032 in H.
  repeat (eapply opt_bind_some_evstep; [intros ? Htmp; apply runPowP_sound in Htmp; exact Htmp | intros ? Htmp | exact H]; clear H; rename Htmp into H).
  apply runPowP_sound in H. exact H.
Qed.

Fixpoint list_sym_eqb (a b : list Sym) : bool :=
  match a, b with
  | [], [] => true
  | x :: xs, y :: ys => (sym_eqb x y && list_sym_eqb xs ys)%bool
  | _, _ => false
  end.

Lemma list_sym_eqb_spec : forall a b, list_sym_eqb a b = true -> a = b.
Proof.
  induction a as [|x xs IH]; intros [|y ys] H; cbn in H; try discriminate; [reflexivity|].
  apply andb_true_iff in H. destruct H as [Hx Hxs].
  destruct (sym_eqb_spec x y); [subst | discriminate].
  f_equal. apply IH. exact Hxs.
Qed.

Definition state462_eqb (a b : State462) : bool :=
  (q_eqb (st_q a) (st_q b) && sym_eqb (st_hd a) (st_hd b) &&
   list_sym_eqb (st_l a) (st_l b) && list_sym_eqb (st_r a) (st_r b))%bool.

Lemma state462_eqb_spec : forall a b, state462_eqb a b = true -> a = b.
Proof.
  intros [q1 h1 l1 r1] [q2 h2 l2 r2] H. unfold state462_eqb in H. cbn in H.
  apply andb_true_iff in H. destruct H as [H Hr].
  apply andb_true_iff in H. destruct H as [H Hl].
  apply andb_true_iff in H. destruct H as [Hq Hh].
  destruct (q_eqb_spec q1 q2); [subst | discriminate].
  destruct (sym_eqb_spec h1 h2); [subst | discriminate].
  apply list_sym_eqb_spec in Hl. apply list_sym_eqb_spec in Hr. subst. reflexivity.
Qed.

(* Left counter, block transitions, zipper, Mode-A arithmetic, BZCfg, normEpochStep *)
Definition lcCell (b : bool) : list Sym :=
  if b then [S0; S1; S0] else [S0; S0; S0].

Fixpoint leftCounter_nat (w : nat) (v : N) : list Sym :=
  match w with
  | O => [S0; S1]
  | S w' => lcCell (N.odd v) ++ leftCounter_nat w' (N.div2 v)
  end.

Definition leftCounter (w v : N) : list Sym :=
  leftCounter_nat (N.to_nat w) v.

Lemma leftCounter_0 : forall v, leftCounter 0 v = [S0; S1].
Proof. reflexivity. Qed.

Lemma leftCounter_succ : forall w v,
  leftCounter (w + 1) v = lcCell (N.odd v) ++ leftCounter w (v / 2).
Proof.
  intros w v. unfold leftCounter.
  replace (N.to_nat (w + 1)) with (S (N.to_nat w)) by lia.
  cbn. rewrite N_div2_eq. reflexivity.
Qed.

Definition incLC (w v : N) : N * N :=
  if N.ltb (v + 1) (2 ^ w) then (w, v + 1) else (w + 1, 0).

Definition blkStep (b : Blk) (d : bool) (q : Q) : option (bool * Q * Blk) :=
  match b, d, q with
  | B0, false, A => Some (true, C, B3)
  | B0, false, B => Some (false, C, B2)
  | B0, false, C => Some (false, A, B2)
  | B0, false, D => Some (false, C, B0)
  | B0, false, E => None
  | B0, false, F => None
  | B0, true, A => Some (true, B, B1)
  | B0, true, B => Some (false, A, B3)
  | B0, true, C => Some (true, E, B2)
  | B0, true, D => Some (false, A, B2)
  | B0, true, E => Some (true, F, B0)
  | B0, true, F => None
  | B1, false, A => Some (true, E, B2)
  | B1, false, B => Some (false, C, B3)
  | B1, false, C => Some (false, A, B3)
  | B1, false, D => Some (false, C, B1)
  | B1, false, E => Some (true, B, B0)
  | B1, false, F => None
  | B1, true, A => Some (false, C, B1)
  | B1, true, B => Some (true, E, B0)
  | B1, true, C => Some (true, C, B1)
  | B1, true, D => Some (true, C, B3)
  | B1, true, E => Some (true, C, B0)
  | B1, true, F => Some (true, B, B0)
  | B2, false, A => Some (false, D, B2)
  | B2, false, B => Some (true, F, B0)
  | B2, false, C => Some (false, D, B3)
  | B2, false, D => Some (false, A, B0)
  | B2, false, E => Some (true, E, B2)
  | B2, false, F => Some (false, A, B3)
  | B2, true, A => Some (true, B, B3)
  | B2, true, B => Some (true, C, B3)
  | B2, true, C => Some (false, D, B3)
  | B2, true, D => Some (false, D, B3)
  | B2, true, E => Some (true, F, B2)
  | B2, true, F => None
  | B3, false, A => Some (false, D, B3)
  | B3, false, B => Some (true, C, B0)
  | B3, false, C => Some (true, C, B3)
  | B3, false, D => Some (false, A, B1)
  | B3, false, E => Some (true, C, B1)
  | B3, false, F => Some (true, E, B0)
  | B3, true, A => Some (false, A, B1)
  | B3, true, B => Some (true, E, B2)
  | B3, true, C => Some (true, C, B3)
  | B3, true, D => Some (false, D, B2)
  | B3, true, E => Some (true, C, B2)
  | B3, true, F => Some (true, B, B2)
  end.

Definition ZipCfg := (list Blk * Blk * list Blk * bool * Q)%type.

Inductive ZipStep : ZipCfg -> ZipCfg -> Prop :=
  | zs_moveR ll cur bNext rr' d q q' b' :
      blkStep cur d q = Some (true, q', b') ->
      ZipStep (ll, cur, bNext :: rr', d, q) (b' :: ll, bNext, rr', false, q')
  | zs_moveL bPrev ll' cur rr d q q' b' :
      blkStep cur d q = Some (false, q', b') ->
      ZipStep (bPrev :: ll', cur, rr, d, q) (ll', bPrev, b' :: rr, true, q').

Inductive ZipStar : ZipCfg -> ZipCfg -> Prop :=
  | zst_refl z : ZipStar z z
  | zst_step z1 z2 z3 : ZipStep z1 z2 -> ZipStar z2 z3 -> ZipStar z1 z3.

Lemma zst_trans : forall z1 z2 z3, ZipStar z1 z2 -> ZipStar z2 z3 -> ZipStar z1 z3.
Proof.
  intros z1 z2 z3 H1 H2. induction H1; [exact H2 | eapply zst_step; eauto].
Qed.

Lemma zst_one : forall z1 z2, ZipStep z1 z2 -> ZipStar z1 z2.
Proof. intros z1 z2 H. eapply zst_step; [exact H | apply zst_refl]. Qed.

Definition RightBlockBounce (blks blks' : list Blk) : Prop :=
  ZipStar ([], B1, blks, false, E) ([], B1, blks', true, A).

Definition decodeZipper (l : list Sym) (z : ZipCfg) : State462 :=
  match z with
  | (ll, cur, rr, false, q) => mkSt q (blkHi cur) (encodeBlksRev ll ++ l) (blkLo cur :: encodeBlks rr)
  | (ll, cur, rr, true, q) => mkSt q (blkLo cur) (blkHi cur :: encodeBlksRev ll ++ l) (encodeBlks rr)
  end.

Fixpoint encodeModeA_nat (len : nat) (x : N) : list Blk :=
  match len with
  | O => []
  | S len' => (if N.odd x then B3 else B2) :: encodeModeA_nat len' (N.div2 x)
  end.

Definition encodeModeA (len x : N) : list Blk :=
  encodeModeA_nat (N.to_nat len) x.

Lemma encodeModeA_0 : forall x, encodeModeA 0 x = [].
Proof. reflexivity. Qed.

Lemma encodeModeA_succ : forall len x,
  encodeModeA (len + 1) x = (if N.eqb (x mod 2) 1 then B3 else B2) :: encodeModeA len (x / 2).
Proof.
  intros len x. unfold encodeModeA.
  replace (N.to_nat (len + 1)) with (S (N.to_nat len)) by lia.
  cbn. rewrite N_odd_mod, N_div2_eq. reflexivity.
Qed.

Fixpoint decodeModeA (bs : list Blk) : option (N * N) :=
  match bs with
  | [] => Some (0, 0)
  | B2 :: bs' => opt_map (fun p => (fst p + 1, 2 * snd p)) (decodeModeA bs')
  | B3 :: bs' => opt_map (fun p => (fst p + 1, 2 * snd p + 1)) (decodeModeA bs')
  | _ => None
  end.

Fixpoint ctzFuel_nat (f : nat) (n : N) : N :=
  match f with
  | O => 0
  | S f' => if N.even n then 1 + ctzFuel_nat f' (N.div2 n) else 0
  end.

Definition ctzFuel (f n : N) : N := ctzFuel_nat (N.to_nat f) n.

Lemma ctzFuel_0 : forall n, ctzFuel 0 n = 0.
Proof. reflexivity. Qed.

Lemma ctzFuel_succ : forall f n,
  ctzFuel (f + 1) n = if N.eqb (n mod 2) 0 then 1 + ctzFuel f (n / 2) else 0.
Proof.
  intros f n. unfold ctzFuel.
  replace (N.to_nat (f + 1)) with (S (N.to_nat f)) by lia.
  cbn. rewrite N_even_mod, N_div2_eq. reflexivity.
Qed.

Fixpoint ctoFuel_nat (f : nat) (n : N) : N :=
  match f with
  | O => 0
  | S f' => if N.odd n then 1 + ctoFuel_nat f' (N.div2 n) else 0
  end.

Definition ctoFuel (f n : N) : N := ctoFuel_nat (N.to_nat f) n.

Lemma ctoFuel_0 : forall n, ctoFuel 0 n = 0.
Proof. reflexivity. Qed.

Lemma ctoFuel_succ : forall f n,
  ctoFuel (f + 1) n = if N.eqb (n mod 2) 1 then 1 + ctoFuel f (n / 2) else 0.
Proof.
  intros f n. unfold ctoFuel.
  replace (N.to_nat (f + 1)) with (S (N.to_nat f)) by lia.
  cbn. rewrite N_odd_mod, N_div2_eq. reflexivity.
Qed.

Fixpoint pos_ctz (p : positive) : N :=
  match p with
  | xO q => N.succ (pos_ctz q)
  | _ => 0
  end.

Definition ctz512 (n : N) : N :=
  match n with
  | 0 => 511
  | Npos p => pos_ctz p
  end.

Definition minN (a b : N) : N := if N.leb a b then a else b.

Lemma minN_eq : forall a b, minN a b = N.min a b.
Proof.
  intros a b. unfold minN. destruct (N.leb a b) eqn:E.
  - apply N.leb_le in E. symmetry. apply N.min_l. exact E.
  - apply N.leb_gt in E. symmetry. apply N.min_r. lia.
Qed.

Lemma ctzFuel_le : forall k n, ctzFuel k n <= k.
Proof.
  intros k. induction k using N.peano_ind; intros n.
  - rewrite ctzFuel_0. lia.
  - replace (N.succ k) with (k + 1) by lia. rewrite ctzFuel_succ.
    destruct (N.eqb (n mod 2) 0); [pose proof (IHk (n / 2)); lia | lia].
Qed.

Lemma ctzFuel_min_add : forall a b n, N.min a (ctzFuel (a + b) n) = ctzFuel a n.
Proof.
  intros a. induction a using N.peano_ind; intros b n.
  - rewrite ctzFuel_0. lia.
  - replace (N.succ a + b) with ((a + b) + 1) by lia.
    replace (N.succ a) with (a + 1) by lia.
    rewrite ctzFuel_succ, ctzFuel_succ.
    destruct (N.eqb (n mod 2) 0); [pose proof (IHa b (n / 2)); lia | lia].
Qed.

Lemma ctzFuel_min_le : forall len f n, len <= f -> N.min len (ctzFuel f n) = ctzFuel len n.
Proof.
  intros len f n Hle.
  replace f with (len + (f - len)) by lia.
  apply ctzFuel_min_add.
Qed.

Lemma pos_ctz_spec : forall p f, N.min f (pos_ctz p) = ctzFuel f (Npos p).
Proof.
  induction p as [p IH | p IH |]; intros f.
  - destruct (N.eq_dec f 0) as [-> | Hf].
    + rewrite ctzFuel_0. cbn. lia.
    + replace f with ((f - 1) + 1) by lia. rewrite ctzFuel_succ.
      assert (Hmod : Npos p~1 mod 2 = 1) by lia.
      rewrite Hmod. cbn. lia.
  - destruct (N.eq_dec f 0) as [-> | Hf].
    + rewrite ctzFuel_0. cbn. lia.
    + replace f with ((f - 1) + 1) by lia. rewrite ctzFuel_succ.
      assert (Hmod : Npos p~0 mod 2 = 0) by lia.
      assert (Hdiv : Npos p~0 / 2 = Npos p) by lia.
      rewrite Hmod, Hdiv. cbn [pos_ctz N.eqb].
      pose proof (IH (f - 1)). lia.
  - destruct (N.eq_dec f 0) as [-> | Hf].
    + rewrite ctzFuel_0. cbn. lia.
    + replace f with ((f - 1) + 1) by lia. rewrite ctzFuel_succ.
      cbn. lia.
Qed.

Lemma ctzFuel_zero : forall f, ctzFuel f 0 = f.
Proof.
  intros f. induction f using N.peano_ind.
  - reflexivity.
  - replace (N.succ f) with (f + 1) by lia. rewrite ctzFuel_succ.
    change (0 mod 2) with 0. change (0 / 2) with 0. cbn [N.eqb]. rewrite IHf. lia.
Qed.

Lemma minN_ctz512 : forall len n, len <= 511 -> minN len (ctz512 n) = ctzFuel len n.
Proof.
  intros len n Hle. rewrite minN_eq. destruct n as [|p].
  - cbn [ctz512]. rewrite ctzFuel_zero. lia.
  - cbn [ctz512]. apply pos_ctz_spec.
Qed.

Lemma ctoFuel_eq_ctzFuel_succ : forall f n, ctoFuel f n = ctzFuel f (n + 1).
Proof.
  intros f. induction f using N.peano_ind; intros n.
  - reflexivity.
  - replace (N.succ f) with (f + 1) by lia.
    rewrite ctoFuel_succ, ctzFuel_succ.
    destruct (N.eqb (n mod 2) 1) eqn:E.
    + apply N.eqb_eq in E.
      assert (H0 : (n + 1) mod 2 = 0) by lia.
      assert (Hd : (n + 1) / 2 = n / 2 + 1) by lia.
      rewrite H0, Hd. cbn [N.eqb]. rewrite IHf. reflexivity.
    + apply N.eqb_neq in E.
      assert (H1 : (n + 1) mod 2 = 1) by lia.
      rewrite H1. reflexivity.
Qed.

Definition stepA (len x : N) : option N :=
  if N.eqb (x mod 2) 0 then None
  else if N.eqb (x mod 4) 3 then
    if N.ltb (x + 6) (2 ^ len) then Some (x + 6) else None
  else if N.eqb (x mod 8) 5 then
    if (N.leb 5 len && N.ltb (x + 22) (2 ^ len))%bool then Some (x + 22) else None
  else if N.eqb (x mod 16) 1 then
    if N.eqb (x / 8) 0 then None
    else
      let a := ctzFuel len (x / 8) in
      let nx := x + 2 ^ (a + 5) + 38 in
      if N.ltb nx (2 ^ len) then Some nx else None
  else if N.eqb ((x / 16) mod 2) 0 then
    let r := ctoFuel len (x / 32) in
    let nx := x + 2 ^ (r + 7) + 102 in
    if (N.ltb (5 + r) len && N.ltb nx (2 ^ len))%bool then Some nx else None
  else
    if N.eqb (x / 32) 0 then None
    else
      let m := ctzFuel len (x / 32) in
      if N.leb len (5 + m) then None
      else if N.eqb ((x / 2 ^ (6 + m)) mod 2) 1 then
        let nx := x + (2 ^ (m + 9) - 26) in
        if N.ltb nx (2 ^ len) then Some nx else None
      else
        let r := ctoFuel len (x / 2 ^ (7 + m)) in
        let nx := x + 2 ^ (m + r + 9) + (2 ^ (m + 8) - 26) in
        if N.ltb nx (2 ^ len) then Some nx else None.

Definition BZCfg := (option (N * N) * ZipCfg)%type.

Definition lcTape (lc : option (N * N)) : list Sym :=
  match lc with
  | Some (w, v) => leftCounter w v
  | None => []
  end.

Definition decodeBZ (c : BZCfg) : State462 :=
  decodeZipper (lcTape (fst c)) (snd c).

Definition BZValid (c : BZCfg) : Prop :=
  match fst c with
  | Some (w, v) => v < 2 ^ w
  | None => True
  end.

Definition abzBlockStep (c : BZCfg) : option BZCfg :=
  match c with
  | (lc, (ll, cur, rr, d, q)) =>
    match blkStep cur d q with
    | None => None
    | Some (true, q', b') =>
      Some (lc, (b' :: ll, List.hd B0 rr, List.tl rr, false, q'))
    | Some (false, q', b') =>
      match ll with
      | bPrev :: ll' => Some (lc, (ll', bPrev, b' :: rr, true, q'))
      | [] =>
        match lc with
        | Some (w, v) =>
          if N.eqb w 0 then
            Some (None, ([], B2, b' :: rr, true, q'))
          else
            Some (Some (w - 1, v / 2), ([if N.eqb (v mod 2) 1 then B1 else B0], mkBlk S0 (blkHi b'), realignOdd (blkLo b') rr, false, q'))
        | None =>
          Some (None, ([], B0, b' :: rr, true, q'))
        end
      end
    end
  end.

Definition abzStep (c : BZCfg) : option BZCfg :=
  match c with
  | (Some (w, v), ([], B1, rr, false, E)) =>
    match decodeModeA rr with
    | Some (len, x) =>
      match stepA len x with
      | Some x' => Some (Some (incLC w v), ([], B1, encodeModeA len x', false, E))
      | None => abzBlockStep c
      end
    | None => abzBlockStep c
    end
  | (Some (w, v), ([], B1, rr, true, A)) =>
    Some (Some (incLC w v), ([], B1, rr, false, E))
  | _ => abzBlockStep c
  end.

Definition bzStart58032 : BZCfg :=
  (Some (5, 0), ([], B1,
    [B3; B2; B3; B2; B3; B2; B3; B3; B3; B3; B3; B2; B2; B2; B3; B3; B2; B3; B3; B2;
     B2; B2; B2; B3; B2; B3; B2; B3; B2; B3; B2; B3; B2; B2; B2; B2; B3; B3],
    false, E)).

Fixpoint advanceLCAux_nat (fuel : nat) (w v b : N) : N * N :=
  match fuel with
  | O => (w, v)
  | S fuel' =>
    if N.eqb b 0 then (w, v)
    else if N.ltb (v + b) (2 ^ w) then (w, v + b)
    else advanceLCAux_nat fuel' (w + 1) 0 (b - (2 ^ w - v))
  end.

Definition advanceLCAux (fuel w v b : N) : N * N :=
  advanceLCAux_nat (N.to_nat fuel) w v b.

Lemma advanceLCAux_0 : forall w v b, advanceLCAux 0 w v b = (w, v).
Proof. reflexivity. Qed.

Lemma advanceLCAux_succ : forall fuel w v b,
  advanceLCAux (fuel + 1) w v b =
  if N.eqb b 0 then (w, v)
  else if N.ltb (v + b) (2 ^ w) then (w, v + b)
  else advanceLCAux fuel (w + 1) 0 (b - (2 ^ w - v)).
Proof.
  intros fuel w v b. unfold advanceLCAux.
  replace (N.to_nat (fuel + 1)) with (S (N.to_nat fuel)) by lia.
  reflexivity.
Qed.

Definition advanceLC (w v b : N) : N * N :=
  advanceLCAux (N.log2 b + 2) w v b.

Fixpoint iterModeAFuel_nat (fuel : nat) (len x : N) : N * N :=
  match fuel with
  | O => (x, 0)
  | S fuel' =>
    match stepA len x with
    | None => (x, 0)
    | Some x' =>
      let r := iterModeAFuel_nat fuel' len x' in
      (fst r, snd r + 1)
    end
  end.

Definition iterModeAFuel (fuel len x : N) : N * N :=
  iterModeAFuel_nat (N.to_nat fuel) len x.

Lemma iterModeAFuel_0 : forall len x, iterModeAFuel 0 len x = (x, 0).
Proof. reflexivity. Qed.

Lemma iterModeAFuel_succ : forall fuel len x,
  iterModeAFuel (fuel + 1) len x =
  match stepA len x with
  | None => (x, 0)
  | Some x' =>
    let r := iterModeAFuel fuel len x' in
    (fst r, snd r + 1)
  end.
Proof.
  intros fuel len x. unfold iterModeAFuel.
  replace (N.to_nat (fuel + 1)) with (S (N.to_nat fuel)) by lia.
  reflexivity.
Qed.

Definition iterModeA (len x : N) : N * N :=
  iterModeAFuel (2 ^ len - x) len x.

Fixpoint splitModeA (bs : list Blk) : N * N * list Blk :=
  match bs with
  | [] => (0, 0, [])
  | B2 :: bs' =>
    let r := splitModeA bs' in
    (fst (fst r) + 1, 2 * snd (fst r), snd r)
  | B3 :: bs' =>
    let r := splitModeA bs' in
    (fst (fst r) + 1, 2 * snd (fst r) + 1, snd r)
  | b :: bs' => (0, 0, b :: bs')
  end.

Definition normEpochStep (c : BZCfg) : option BZCfg :=
  match c with
  | (Some (w, v), ([], B1, rr, false, E)) =>
    match rr with
    | B2 :: B3 :: B1 :: rr1 => Some (Some (w + 2, 4 * v), ([], B1, rr1, false, E))
    | B2 :: B3 :: rr2 => Some (Some (w + 1, 2 * v), ([], B1, realignOdd S1 rr2, false, E))
    | _ =>
      let p := splitModeA rr in
      let r := iterModeA (fst (fst p)) (snd (fst p)) in
      if N.ltb 0 (snd r) then
        Some (Some (advanceLC w v (snd r)), ([], B1, encodeModeA (fst (fst p)) (fst r) ++ snd p, false, E))
      else abzStep (Some (w, v), ([], B1, rr, false, E))
    end
  | _ => abzStep c
  end.

Definition Reach (c1 c2 : BZCfg) : Prop :=
  exists n : N, iterOpt normEpochStep n (Some c1) = Some c2.

Definition CanHalt (c1 : BZCfg) : Prop :=
  exists n : N, iterOpt normEpochStep n (Some c1) = None.

Lemma reach_refl : forall c, Reach c c.
Proof. intros c. exists 0. reflexivity. Qed.

Lemma reach_step : forall c1 c2, normEpochStep c1 = Some c2 -> Reach c1 c2.
Proof. intros c1 c2 H. exists 1. exact H. Qed.

Lemma reach_trans : forall c1 c2 c3, Reach c1 c2 -> Reach c2 c3 -> Reach c1 c3.
Proof.
  intros c1 c2 c3 [n1 H1] [n2 H2]. exists (n2 + n1).
  rewrite iterOpt_add, H1. exact H2.
Qed.

Lemma reach_halt : forall c1 c2, Reach c1 c2 -> normEpochStep c2 = None -> CanHalt c1.
Proof.
  intros c1 c2 [n Hn] Hnone. exists (1 + n).
  rewrite iterOpt_add, Hn. exact Hnone.
Qed.

Definition check_prefix58032 : bool :=
  match run58032 start462 with
  | Some s => state462_eqb s (decodeBZ bzStart58032)
  | None => false
  end.

Lemma check_prefix58032_ok : check_prefix58032 = true.
Proof. vm_cast_no_check (eq_refl true). Qed.

Lemma prefix_reach : c0 -[ tm ]->* to_cfg (decodeBZ bzStart58032).
Proof.
  pose proof check_prefix58032_ok as H. unfold check_prefix58032 in H.
  destruct (run58032 start462) as [s|] eqn:E; [|discriminate].
  apply state462_eqb_spec in H. subst s.
  rewrite <- to_cfg_start462. apply run58032_sound. exact E.
Qed.

Local Open Scope N_scope.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Lemma N_mod2_cases : forall x : N, x mod 2 = 0 \/ x mod 2 = 1.
Proof. intros x. pose proof (N.mod_lt x 2 ltac:(lia)). set (r := x mod 2) in *. lia. Qed.

Lemma N_div2_eq_of_even : forall x : N, x mod 2 = 0 -> x = 2 * (x / 2).
Proof. intros x H. pose proof (N.div_mod x 2 ltac:(lia)). lia. Qed.

Lemma N_div2_eq_of_odd : forall x : N, x mod 2 = 1 -> x = 2 * (x / 2) + 1.
Proof. intros x H. pose proof (N.div_mod x 2 ltac:(lia)). lia. Qed.

Lemma N_succ_mod2_0 : forall x : N, x mod 2 = 0 -> (x + 1) mod 2 = 1 /\ (x + 1) / 2 = x / 2.
Proof.
  intros x H. rewrite (N_div2_eq_of_even x H) at 1 2.
  split; [rewrite N_mul_add_mod_l by lia; reflexivity | rewrite N_mul_add_div_l by lia; change (1 / 2) with 0; lia].
Qed.

Lemma N_succ_mod2_1 : forall x : N, x mod 2 = 1 -> (x + 1) mod 2 = 0 /\ (x + 1) / 2 = x / 2 + 1.
Proof.
  intros x H.
  assert (Heq : x + 1 = 2 * (x / 2 + 1) + 0) by (pose proof (N_div2_eq_of_odd x H); lia).
  rewrite Heq.
  split; [rewrite N_mul_add_mod_l by lia; reflexivity | rewrite N_mul_add_div_l by lia; change (0 / 2) with 0; lia].
Qed.

Lemma N_mod16_1_info : forall x : N, x mod 16 = 1 -> (x / 8) mod 2 = 0 /\ x = 1 + 8 * (x / 8).
Proof.
  intros x H. pose proof (N.div_mod x 16 ltac:(lia)) as H16.
  assert (Hx : x = 8 * (2 * (x / 16)) + 1) by lia.
  assert (Hd8 : x / 8 = 2 * (x / 16)) by (rewrite Hx at 1; rewrite N_mul_add_div_l by lia; change (1 / 8) with 0; lia).
  split; [rewrite Hd8, N.mul_comm, N.Div0.mod_mul; reflexivity | lia].
Qed.

Lemma N_mod32_branch : forall x : N,
  x mod 2 <> 0 -> x mod 4 <> 3 -> x mod 8 <> 5 -> x mod 16 <> 1 ->
  ((x / 16) mod 2 = 0 -> x mod 32 = 9 /\ x = 9 + 32 * (x / 32)) /\
  ((x / 16) mod 2 <> 0 -> x mod 32 = 25 /\ x = 25 + 32 * (x / 32)).
Proof.
  intros x H2 H4 H8 H16.
  pose proof (N.div_mod x 32 ltac:(lia)) as H32.
  pose proof (N.mod_lt x 32 ltac:(lia)) as Hr.
  set (r := x mod 32) in *. set (q := x / 32) in *.
  assert (Hr2 : x mod 2 = r mod 2) by (rewrite H32; replace (32 * q + r) with (2 * (16 * q) + r) by lia; rewrite N_mul_add_mod_l by lia; reflexivity).
  assert (Hr4 : x mod 4 = r mod 4) by (rewrite H32; replace (32 * q + r) with (4 * (8 * q) + r) by lia; rewrite N_mul_add_mod_l by lia; reflexivity).
  assert (Hr8 : x mod 8 = r mod 8) by (rewrite H32; replace (32 * q + r) with (8 * (4 * q) + r) by lia; rewrite N_mul_add_mod_l by lia; reflexivity).
  assert (Hr16 : x mod 16 = r mod 16) by (rewrite H32; replace (32 * q + r) with (16 * (2 * q) + r) by lia; rewrite N_mul_add_mod_l by lia; reflexivity).
  assert (Hd16 : (x / 16) mod 2 = r / 16).
  { rewrite H32. replace (32 * q + r) with (16 * (2 * q) + r) by lia.
    rewrite N_mul_add_div_l by lia. rewrite N_mul_add_mod_l by lia.
    apply N.mod_small. apply N.Div0.div_lt_upper_bound. lia. }
  assert (Hr_cases : r = 9 \/ r = 25).
  { assert (Hr_nat : (N.to_nat r < 32)%nat) by lia.
    remember (N.to_nat r) as n eqn:Hn.
    assert (Hr_eq : r = N.of_nat n) by lia.
    rewrite Hr_eq in Hr2, Hr4, Hr8, Hr16 |- *.
    do 32 (destruct n as [|n]; [
      try (exfalso; apply H2; rewrite Hr2; reflexivity);
      try (exfalso; apply H4; rewrite Hr4; reflexivity);
      try (exfalso; apply H8; rewrite Hr8; reflexivity);
      try (exfalso; apply H16; rewrite Hr16; reflexivity);
      (left; reflexivity) || (right; reflexivity)
    |]). lia. }
  split; intros Hb; destruct Hr_cases as [Hr9 | Hr25];
    [rewrite Hr9 in *; split; lia | rewrite Hr25 in Hd16; cbn in Hd16; lia
    | rewrite Hr9 in Hd16; cbn in Hd16; lia | rewrite Hr25 in *; split; lia].
Qed.


(* Zipper step shorthands *)
Lemma zipR : forall ll cur bNext rr' d q q' b' z,
  blkStep cur d q = Some (true, q', b') ->
  ZipStar (b' :: ll, bNext, rr', false, q') z ->
  ZipStar (ll, cur, bNext :: rr', d, q) z.
Proof. intros. eapply zst_step; [eapply zs_moveR; eassumption | assumption]. Qed.

Lemma zipL : forall bPrev ll' cur rr d q q' b' z,
  blkStep cur d q = Some (false, q', b') ->
  ZipStar (ll', bPrev, b' :: rr, true, q') z ->
  ZipStar (bPrev :: ll', cur, rr, d, q) z.
Proof. intros. eapply zst_step; [eapply zs_moveL; eassumption | assumption]. Qed.

(* Binary encoding and fuel helpers *)
Lemma encodeModeA_add : forall k m x : N,
  encodeModeA (k + m) x = encodeModeA k x ++ encodeModeA m (x / 2 ^ k).
Proof.
  intros k. induction k using N.peano_ind; intros m x.
  - change (0 + m) with m. change (2 ^ 0) with 1.
    rewrite encodeModeA_0, N.div_1_r. reflexivity.
  - replace (N.succ k + m) with ((k + m) + 1) by lia.
    replace (N.succ k) with (k + 1) by lia.
    rewrite encodeModeA_succ, encodeModeA_succ, IHk.
    cbn [app]. f_equal. f_equal. f_equal.
    rewrite N.Div0.div_div, <- N_pow2_succ. reflexivity.
Qed.

Lemma encodeModeA_mod : forall k x : N,
  encodeModeA k x = encodeModeA k (x mod 2 ^ k).
Proof.
  intros k. induction k using N.peano_ind; intros x.
  - reflexivity.
  - replace (N.succ k) with (k + 1) by lia.
    rewrite encodeModeA_succ, encodeModeA_succ.
    assert (H1 : (x mod 2 ^ (k + 1)) mod 2 = x mod 2).
    { change 2 with (2 ^ 1) at 2 3.
      apply (N_mod_pow_of_le (x mod 2 ^ (k + 1)) x (k + 1) 1 ltac:(lia)).
      apply N.Div0.mod_mod. }
    assert (H2 : (x mod 2 ^ (k + 1)) / 2 = (x / 2) mod 2 ^ k).
    { replace (k + 1) with (1 + k) by lia.
      change 2 with (2 ^ 1) at 1 3.
      apply N_mod_pow_div_pow. }
    rewrite H1, H2. f_equal. apply IHk.
Qed.

Lemma encodeModeA_add_mul : forall k m a b : N,
  a < 2 ^ k ->
  encodeModeA (k + m) (a + 2 ^ k * b) = encodeModeA k a ++ encodeModeA m b.
Proof.
  intros k m a b Ha. rewrite encodeModeA_add.
  assert (HL : encodeModeA k (a + 2 ^ k * b) = encodeModeA k a).
  { rewrite encodeModeA_mod, N.mul_comm, N.Div0.mod_add, N.mod_small by exact Ha. reflexivity. }
  assert (HR : (a + 2 ^ k * b) / 2 ^ k = b).
  { rewrite N.mul_comm, N.div_add by (apply N_pow2_neq0).
    rewrite N.div_small by exact Ha. lia. }
  rewrite HL, HR. reflexivity.
Qed.

Lemma encodeModeA_zero : forall k : N, encodeModeA k 0 = repN k B2.
Proof.
  intros k. induction k using N.peano_ind.
  - reflexivity.
  - replace (N.succ k) with (k + 1) by lia.
    rewrite encodeModeA_succ, repN_succ.
    change (0 mod 2) with 0. change (0 / 2) with 0.
    cbn [N.eqb Pos.eqb]. rewrite IHk. reflexivity.
Qed.

Lemma encodeModeA_ones : forall k : N, encodeModeA k (2 ^ k - 1) = repN k B3.
Proof.
  intros k. induction k using N.peano_ind.
  - reflexivity.
  - replace (N.succ k) with (k + 1) by lia.
    rewrite encodeModeA_succ, repN_succ.
    pose proof (N_pow2_ge1 k) as Hp.
    rewrite N_pow2_succ.
    assert (Hsp : 2 * 2 ^ k - 1 = 2 * (2 ^ k - 1) + 1) by lia.
    assert (Hm : (2 * 2 ^ k - 1) mod 2 = 1) by (rewrite Hsp, N_mul_add_mod_l by lia; reflexivity).
    assert (Hd : (2 * 2 ^ k - 1) / 2 = 2 ^ k - 1) by (rewrite Hsp, N_mul_add_div_l by lia; change (1 / 2) with 0; lia).
    rewrite Hm, Hd. cbn [N.eqb Pos.eqb]. rewrite IHk. reflexivity.
Qed.

Lemma encodeModeA_two_mul_ones : forall r : N,
  encodeModeA (r + 2) (2 * (2 ^ r - 1)) = [B2] ++ repN r B3 ++ [B2].
Proof.
  intros r.
  replace (r + 2) with ((r + 1) + 1) by lia.
  rewrite encodeModeA_succ.
  assert (Hm : (2 * (2 ^ r - 1)) mod 2 = 0) by (rewrite N.mul_comm, N.Div0.mod_mul; reflexivity).
  assert (Hd : (2 * (2 ^ r - 1)) / 2 = 2 ^ r - 1) by (apply N_mul_div_cancel_l; lia).
  rewrite Hm, Hd. cbn [N.eqb Pos.eqb].
  pose proof (N_pow2_ge1 r) as Hp.
  assert (H1 : encodeModeA (r + 1) (2 ^ r - 1) = repN r B3 ++ [B2]).
  { pose proof (encodeModeA_add_mul r 1 (2 ^ r - 1) 0 ltac:(lia)) as H.
    rewrite N.mul_0_r, N.add_0_r, encodeModeA_ones in H. exact H. }
  rewrite H1. reflexivity.
Qed.

Lemma encodeModeA_pow_succ : forall r : N,
  encodeModeA (r + 2) (2 ^ (r + 1)) = repN (r + 1) B2 ++ [B3].
Proof.
  intros r.
  replace (r + 2) with ((r + 1) + 1) by lia.
  replace (2 ^ (r + 1)) with (0 + 2 ^ (r + 1) * 1) by lia.
  rewrite encodeModeA_add_mul by (apply N_pow2_pos).
  rewrite encodeModeA_zero. reflexivity.
Qed.

Lemma ctzFuel_spec : forall f n : N,
  ctzFuel f n <= f /\
  n = 2 ^ ctzFuel f n * (n / 2 ^ ctzFuel f n) /\
  (ctzFuel f n < f -> (n / 2 ^ ctzFuel f n) mod 2 = 1).
Proof.
  intros f. induction f using N.peano_ind; intros n.
  - rewrite ctzFuel_0. change (2 ^ 0) with 1. rewrite N.div_1_r. lia.
  - replace (N.succ f) with (f + 1) by lia.
    rewrite ctzFuel_succ.
    pose proof (N_mod2_cases n) as Hmod.
    destruct Hmod as [Hm | Hm]; rewrite Hm; cbn [N.eqb Pos.eqb].
    + destruct (IHf (n / 2)) as [Hle [Heq Hodd]].
      assert (Hdiv : (n / 2) / 2 ^ ctzFuel f (n / 2) = n / 2 ^ (1 + ctzFuel f (n / 2))).
      { rewrite N.Div0.div_div, N_pow2_add. change (2 ^ 1) with 2. reflexivity. }
      split; [clear Hdiv Heq Hodd IHf; lia |]. split.
      * rewrite <- Hdiv, N_pow2_add, <- N.mul_assoc, <- Heq.
        change (2 ^ 1) with 2. apply N_div2_eq_of_even. exact Hm.
      * intros Hlt. rewrite <- Hdiv. apply Hodd. clear Hdiv Heq Hodd IHf. lia.
    + change (2 ^ 0) with 1. rewrite N.div_1_r. repeat split; try lia.
Qed.

Lemma ctoFuel_spec : forall f n : N,
  ctoFuel f n <= f /\
  n = (2 ^ ctoFuel f n - 1) + 2 ^ ctoFuel f n * (n / 2 ^ ctoFuel f n) /\
  (ctoFuel f n < f -> (n / 2 ^ ctoFuel f n) mod 2 = 0).
Proof.
  intros f. induction f using N.peano_ind; intros n.
  - rewrite ctoFuel_0. change (2 ^ 0) with 1. rewrite N.div_1_r. lia.
  - replace (N.succ f) with (f + 1) by lia.
    rewrite ctoFuel_succ.
    pose proof (N_mod2_cases n) as Hmod.
    destruct Hmod as [Hm | Hm]; rewrite Hm; cbn [N.eqb Pos.eqb].
    + change (2 ^ 0) with 1. rewrite N.div_1_r. repeat split; try lia.
    + destruct (IHf (n / 2)) as [Hle [Heq Heven]].
      assert (Hdiv : (n / 2) / 2 ^ ctoFuel f (n / 2) = n / 2 ^ (1 + ctoFuel f (n / 2))).
      { rewrite N.Div0.div_div, N_pow2_add. change (2 ^ 1) with 2. reflexivity. }
      pose proof (N_pow2_ge1 (ctoFuel f (n / 2))) as Hp.
      split; [clear Hdiv Heq Heven IHf Hp; lia |]. split.
      * rewrite <- Hdiv, N_pow2_add. change (2 ^ 1) with 2.
        assert (Hn : n = 2 * (n / 2) + 1) by (apply N_div2_eq_of_odd; exact Hm).
        rewrite Hn at 1. rewrite Heq at 1.
        set (P := 2 ^ ctoFuel f (n / 2)) in *.
        set (Q := (n / 2) / P) in *.
        clear Hdiv Heq Heven IHf Hm Hle Hn.
        rewrite <- N.mul_assoc. set (PQ := P * Q). lia.
      * intros Hlt. rewrite <- Hdiv. apply Heven. clear Hdiv Heq Heven IHf Hp. lia.
Qed.

(* Elementary zipper sweeps *)
Lemma zip_inc : forall (n z : N) (bPrev : Blk) (Lc R : list Blk),
  z + 1 < 2 ^ (n + 1) ->
  ZipStar
    (bPrev :: Lc, if N.eqb (z mod 2) 1 then B3 else B2, encodeModeA n (z / 2) ++ R, false, C)
    (Lc, bPrev, encodeModeA (n + 1) (z + 1) ++ R, true, D).
Proof.
  intros n. induction n using N.peano_ind; intros z bPrev Lc R Hz.
  - change (0 + 1) with 1 in *. change (2 ^ 1) with 2 in Hz.
    assert (Hz0 : z = 0) by lia. subst z.
    cbn. apply zst_one. apply zs_moveL. reflexivity.
  - replace (N.succ n) with (n + 1) in * by lia.
    pose proof (N_mod2_cases z) as Hmod.
    destruct Hmod as [Hm | Hm].
    + destruct (N_succ_mod2_0 z Hm) as [Hm' Hd'].
      rewrite (encodeModeA_succ (n + 1) (z + 1)), Hm', Hd', Hm. cbn [N.eqb Pos.eqb app].
      apply zst_one. apply zs_moveL. reflexivity.
    + destruct (N_succ_mod2_1 z Hm) as [Hm' Hd'].
      assert (Hq : z / 2 + 1 < 2 ^ (n + 1)).
      { pose proof (N_div2_eq_of_odd z Hm). rewrite N_pow2_succ in Hz. lia. }
      rewrite (encodeModeA_succ n (z / 2)), (encodeModeA_succ (n + 1) (z + 1)), Hm, Hm', Hd'.
      cbn [N.eqb Pos.eqb app].
      eapply zipR; [reflexivity |].
      eapply zst_trans; [apply IHn; exact Hq |].
      apply zst_one. apply zs_moveL. reflexivity.
Qed.

Lemma zip_e_skip2 : forall (k : N) (Lc : list Blk) (b : Blk) (R : list Blk),
  ZipStar
    (Lc, B2, repN k B2 ++ b :: R, false, E)
    (repN (k + 1) B2 ++ Lc, b, R, false, E).
Proof.
  intros k. induction k using N.peano_ind; intros Lc b R.
  - rewrite repN_0. change (0 + 1) with 1. rewrite repN_1. cbn [app].
    apply zst_one. apply zs_moveR. reflexivity.
  - replace (N.succ k) with (k + 1) by lia.
    rewrite (repN_succ k B2). cbn [app].
    eapply zipR; [reflexivity |].
    eapply zst_trans; [apply IHk |].
    replace (k + 1 + 1) with ((k + 1) + 1) by lia.
    rewrite (repN_succ (k + 1) B2). cbn [app]. rewrite <- repN_cons_app. apply zst_refl.
Qed.

Lemma zip_e_skip2_from5 : forall (k : N) (Lc : list Blk) (b : Blk) (R : list Blk),
  ZipStar
    (Lc, B3, repN k B2 ++ b :: R, false, F)
    (repN k B2 ++ B0 :: Lc, b, R, false, E).
Proof.
  intros k Lc b R. destruct (N.eq_dec k 0) as [-> | Hk].
  - rewrite repN_0. cbn [app]. apply zst_one. apply zs_moveR. reflexivity.
  - replace k with ((k - 1) + 1) by lia.
    rewrite (repN_succ (k - 1) B2) at 1. cbn [app].
    eapply zipR; [reflexivity |].
    apply zip_e_skip2.
Qed.

Lemma zip_d_flip2 : forall (k : N) (bPrev : Blk) (Lc R : list Blk),
  ZipStar
    (repN k B2 ++ bPrev :: Lc, B2, R, true, D)
    (Lc, bPrev, repN (k + 1) B3 ++ R, true, D).
Proof.
  intros k. induction k using N.peano_ind; intros bPrev Lc R.
  - rewrite repN_0. change (0 + 1) with 1. rewrite repN_1. cbn [app].
    apply zst_one. apply zs_moveL. reflexivity.
  - replace (N.succ k) with (k + 1) by lia.
    rewrite (repN_succ k B2). cbn [app].
    eapply zipL; [reflexivity |].
    eapply zst_trans; [apply IHk |].
    rewrite (repN_succ (k + 1) B3). cbn [app]. rewrite <- repN_cons_app. apply zst_refl.
Qed.

Lemma zip_d_flip2_from3 : forall (k : N) (bPrev : Blk) (Lc R : list Blk),
  ZipStar
    (repN k B2 ++ bPrev :: Lc, B3, R, true, D)
    (Lc, bPrev, repN k B3 ++ B2 :: R, true, D).
Proof.
  intros k bPrev Lc R. destruct (N.eq_dec k 0) as [-> | Hk].
  - rewrite repN_0. cbn [app]. apply zst_one. apply zs_moveL. reflexivity.
  - replace k with ((k - 1) + 1) by lia.
    rewrite (repN_succ (k - 1) B2) at 1. cbn [app].
    eapply zipL; [reflexivity |].
    apply zip_d_flip2.
Qed.

Lemma zip_left1_unwind : forall (p : N) (Lc R : list Blk),
  ZipStar
    (repN p B1 ++ Lc, B1, R, true, A)
    (Lc, B1, repN p B3 ++ R, true, A).
Proof.
  intros p. induction p using N.peano_ind; intros Lc R.
  - rewrite repN_0. cbn [app]. apply zst_refl.
  - replace (N.succ p) with (p + 1) by lia.
    rewrite (repN_succ p B1). cbn [app].
    eapply zipL; [reflexivity |].
    eapply zipR; [reflexivity |].
    eapply zipL; [reflexivity |].
    eapply zst_trans; [apply IHp |].
    rewrite (repN_succ p B3). cbn [app]. rewrite <- repN_cons_app. apply zst_refl.
Qed.

(* Universal zipper macros *)
Lemma zip_start_32 : forall R : list Blk,
  ZipStar ([], B1, B3 :: B2 :: R, false, E) ([], B0, B2 :: B3 :: R, true, A).
Proof.
  intros R.
  eapply zipR; [reflexivity |].
  eapply zipR; [reflexivity |].
  eapply zipL; [reflexivity |].
  eapply zipL; [reflexivity |].
  apply zst_refl.
Qed.

Lemma zip_0_22_inc : forall (n z : N) (Lc : list Blk),
  z + 1 < 2 ^ (n + 1) ->
  ZipStar
    (Lc, B0, [B2; B2] ++ encodeModeA (n + 1) z, true, A)
    (B1 :: Lc, B1, [B2] ++ encodeModeA (n + 1) (z + 1), true, A).
Proof.
  intros n z Lc Hz. cbn [app].
  rewrite encodeModeA_succ.
  eapply zipR; [reflexivity |].
  eapply zipR; [reflexivity |].
  eapply zipL; [reflexivity |].
  eapply zipR; [reflexivity |].
  eapply zipR; [reflexivity |].
  pose proof (zip_inc n z B0 (B1 :: B1 :: Lc) [] Hz) as Hinc.
  rewrite !app_nil_r in Hinc.
  eapply zst_trans; [exact Hinc |].
  eapply zipL; [reflexivity |].
  apply zst_refl.
Qed.

Lemma zip_master_sweep : forall (k n z : N) (Lc R : list Blk),
  z + 2 < 2 ^ (n + 1) ->
  ZipStar
    (Lc, B0, [B2; B3] ++ repN k B2 ++ [B3] ++ encodeModeA (n + 1) z ++ R, true, A)
    (B1 :: Lc, B0, [B2] ++ repN k B3 ++ [B2] ++ encodeModeA (n + 1) (z + 2) ++ R, true, A).
Proof.
  intros k n z Lc R Hz. repeat rewrite <- app_assoc. cbn [app].
  rewrite (encodeModeA_succ n z). cbn [app].
  eapply zipR; [reflexivity |].
  eapply zipR; [reflexivity |].
  eapply zst_trans; [apply zip_e_skip2_from5 |].
  eapply zipR; [reflexivity |].
  eapply zst_trans; [apply zip_inc; lia |].
  rewrite (encodeModeA_succ n (z + 1)). cbn [app].
  eapply zipR; [reflexivity |].
  eapply zst_trans; [apply zip_inc; lia |].
  replace (z + 1 + 1) with (z + 2) by lia.
  eapply zst_trans; [apply zip_d_flip2_from3 |].
  eapply zipL; [reflexivity |].
  apply zst_refl.
Qed.

(* Generalized waterfall macros *)
Lemma zip_case3_gen : forall (a' m y : N) (Lc : list Blk),
  y + 2 < 2 ^ (m + 1) ->
  ((2 ^ a' - 1) + 2 ^ (a' + 1) * (y + 2)) + 3 < 2 ^ ((a' + 1) + (m + 1)) ->
  ZipStar
    (Lc, B0, [B2; B3; B2] ++ repN (a' + 1) B2 ++ [B3] ++ encodeModeA (m + 1) y, true, A)
    (Lc, B1, [B3; B3; B3; B2] ++ encodeModeA ((a' + 1) + (m + 1))
      (((2 ^ a' - 1) + 2 ^ (a' + 1) * (y + 2)) + 3), true, A).
Proof.
  intros a' m y Lc Hy HZ.
  set (Z := (2 ^ a' - 1) + 2 ^ (a' + 1) * (y + 2)).
  pose proof (zip_master_sweep (a' + 2) m y Lc [] Hy) as H1.
  rewrite !app_nil_r in H1.
  assert (H1L : [B2; B3] ++ repN (a' + 2) B2 ++ [B3] ++ encodeModeA (m + 1) y =
                [B2; B3; B2] ++ repN (a' + 1) B2 ++ [B3] ++ encodeModeA (m + 1) y).
  { replace (a' + 2) with ((a' + 1) + 1) by lia. rewrite repN_succ. reflexivity. }
  rewrite H1L in H1.
  assert (HZenc : encodeModeA ((a' + 1) + (m + 1)) Z =
                  repN a' B3 ++ [B2] ++ encodeModeA (m + 1) (y + 2)).
  { unfold Z. pose proof (N_pow2_ge1 a') as Hp.
    assert (Hlt1 : 2 ^ a' - 1 < 2 ^ (a' + 1)) by (rewrite N_pow2_succ; lia).
    rewrite encodeModeA_add_mul by exact Hlt1.
    assert (Ha1 : encodeModeA (a' + 1) (2 ^ a' - 1) = repN a' B3 ++ [B2]).
    { pose proof (encodeModeA_add_mul a' 1 (2 ^ a' - 1) 0 ltac:(lia)) as H.
      rewrite N.mul_0_r, N.add_0_r, encodeModeA_ones in H. exact H. }
    rewrite Ha1, <- app_assoc. reflexivity. }
  assert (Hlen : (a' + 1) + (m + 1) = (a' + m + 1) + 1) by lia.
  pose proof (zip_master_sweep 0 (a' + m + 1) Z (B1 :: Lc) [] ltac:(rewrite <- Hlen; lia)) as H2.
  rewrite <- Hlen, !app_nil_r in H2.
  assert (H1R : [B2] ++ repN (a' + 2) B3 ++ [B2] ++ encodeModeA (m + 1) (y + 2) =
                [B2; B3] ++ repN 0 B2 ++ [B3] ++ encodeModeA ((a' + 1) + (m + 1)) Z).
  { rewrite HZenc. replace (a' + 2) with ((a' + 1) + 1) by lia.
    rewrite repN_succ, repN_succ, repN_0. cbn [app]. reflexivity. }
  rewrite H1R in H1.
  pose proof (zip_0_22_inc (a' + m + 1) (Z + 2) (B1 :: B1 :: Lc) ltac:(rewrite <- Hlen; lia)) as H3.
  rewrite <- Hlen in H3.
  replace (Z + 2 + 1) with (Z + 3) in H3 by lia.
  assert (H2R : [B2] ++ repN 0 B3 ++ [B2] ++ encodeModeA ((a' + 1) + (m + 1)) (Z + 2) =
                [B2; B2] ++ encodeModeA ((a' + 1) + (m + 1)) (Z + 2)) by reflexivity.
  rewrite H2R in H2.
  pose proof (zip_left1_unwind 3 Lc ([B2] ++ encodeModeA ((a' + 1) + (m + 1)) (Z + 3))) as H4.
  change (repN 3 B1 ++ Lc) with (B1 :: B1 :: B1 :: Lc) in H4.
  change (repN 3 B3 ++ ([B2] ++ encodeModeA ((a' + 1) + (m + 1)) (Z + 3)))
    with ([B3; B3; B3; B2] ++ encodeModeA ((a' + 1) + (m + 1)) (Z + 3)) in H4.
  eapply zst_trans; [exact H1 |].
  eapply zst_trans; [exact H2 |].
  eapply zst_trans; [exact H3 | exact H4].
Qed.

Lemma zip_case4_gen : forall (r m y : N) (Lc : list Blk),
  y + 2 < 2 ^ (m + 1) ->
  ((2 ^ r - 1) + 2 ^ (r + 1) * (y + 2)) + 3 < 2 ^ ((r + 1) + (m + 1)) ->
  ZipStar
    (Lc, B0, [B2; B3; B2; B3; B2] ++ repN r B3 ++ [B2] ++ encodeModeA (m + 1) y, true, A)
    (Lc, B1, [B3; B3; B3; B3; B2] ++ encodeModeA ((r + 1) + (m + 1))
      (((2 ^ r - 1) + 2 ^ (r + 1) * (y + 2)) + 3), true, A).
Proof.
  intros r m y Lc Hy HZ.
  pose proof (N_pow2_ge1 r) as Hp.
  assert (Hadd : 2 * (2 ^ r - 1) + 2 = 2 ^ (r + 1)) by (rewrite N_pow2_succ; lia).
  assert (Hlt : 2 * (2 ^ r - 1) + 2 < 2 ^ ((r + 1) + 1)).
  { rewrite Hadd, N_pow2_lt_iff. lia. }
  pose proof (zip_master_sweep 1 (r + 1) (2 * (2 ^ r - 1)) Lc (encodeModeA (m + 1) y) Hlt) as H1.
  replace ((r + 1) + 1) with (r + 2) in H1 by lia.
  rewrite encodeModeA_two_mul_ones, Hadd, encodeModeA_pow_succ in H1.
  assert (H1L : [B2; B3] ++ repN 1 B2 ++ [B3] ++ ([B2] ++ repN r B3 ++ [B2]) ++ encodeModeA (m + 1) y =
                [B2; B3; B2; B3; B2] ++ repN r B3 ++ [B2] ++ encodeModeA (m + 1) y).
  { rewrite repN_1. cbn [app]. repeat rewrite <- app_assoc. reflexivity. }
  assert (H1R : [B2] ++ repN 1 B3 ++ [B2] ++ (repN (r + 1) B2 ++ [B3]) ++ encodeModeA (m + 1) y =
                [B2; B3; B2] ++ repN (r + 1) B2 ++ [B3] ++ encodeModeA (m + 1) y).
  { rewrite repN_1. cbn [app]. repeat rewrite <- app_assoc. reflexivity. }
  rewrite H1L, H1R in H1.
  pose proof (zip_case3_gen r m y (B1 :: Lc) Hy HZ) as H2.
  pose proof (zip_left1_unwind 1 Lc
    ([B3; B3; B3; B2] ++ encodeModeA ((r + 1) + (m + 1)) (((2 ^ r - 1) + 2 ^ (r + 1) * (y + 2)) + 3))) as H3.
  change (repN 1 B1 ++ Lc) with (B1 :: Lc) in H3.
  change (repN 1 B3 ++ ([B3; B3; B3; B2] ++ encodeModeA ((r + 1) + (m + 1)) (((2 ^ r - 1) + 2 ^ (r + 1) * (y + 2)) + 3)))
    with ([B3; B3; B3; B3; B2] ++ encodeModeA ((r + 1) + (m + 1)) (((2 ^ r - 1) + 2 ^ (r + 1) * (y + 2)) + 3)) in H3.
  eapply zst_trans; [exact H1 |].
  eapply zst_trans; [exact H2 | exact H3].
Qed.

Lemma zip_case5_shift : forall (k : N) (Lc R : list Blk),
  ZipStar
    (Lc, B0, [B2; B3; B2; B3; B3] ++ repN k B2 ++ R, true, A)
    (repN k B1 ++ Lc, B0, [B2; B3; B2; B3; B3] ++ R, true, A).
Proof.
  intros k. induction k using N.peano_ind; intros Lc R.
  - rewrite repN_0. cbn [app]. apply zst_refl.
  - replace (N.succ k) with (k + 1) by lia.
    pose proof (zip_master_sweep 1 1 1 Lc (repN k B2 ++ R) ltac:(cbn; lia)) as H1.
    assert (H1L : [B2; B3] ++ repN 1 B2 ++ [B3] ++ encodeModeA (1 + 1) 1 ++ repN k B2 ++ R =
                  [B2; B3; B2; B3; B3] ++ repN (k + 1) B2 ++ R).
    { rewrite repN_1, repN_succ. reflexivity. }
    assert (H1R : [B2] ++ repN 1 B3 ++ [B2] ++ encodeModeA (1 + 1) (1 + 2) ++ repN k B2 ++ R =
                  [B2; B3; B2; B3; B3] ++ repN k B2 ++ R).
    { rewrite repN_1. reflexivity. }
    rewrite H1L, H1R in H1.
    eapply zst_trans; [exact H1 |].
    eapply zst_trans; [apply IHk |].
    rewrite repN_succ. cbn [app]. rewrite <- repN_cons_app. apply zst_refl.
Qed.

Lemma zip_case5a_gen : forall (m y : N) (Lc : list Blk),
  y + 4 < 2 ^ (m + 1) ->
  ZipStar
    (Lc, B0, [B2; B3; B2; B3; B3; B3; B3] ++ encodeModeA (m + 1) y, true, A)
    (Lc, B1, [B3; B3; B3; B3; B3; B2; B3] ++ encodeModeA (m + 1) (y + 4), true, A).
Proof.
  intros m y Lc Hy.
  assert (Hlt1 : (7 + 8 * y) + 2 < 2 ^ ((m + 3) + 1)).
  { replace ((m + 3) + 1) with (3 + (m + 1)) by lia.
    rewrite N_pow2_add. change (2 ^ 3) with 8. lia. }
  pose proof (zip_master_sweep 1 (m + 3) (7 + 8 * y) Lc [] Hlt1) as H1.
  assert (He1a : encodeModeA ((m + 3) + 1) (7 + 8 * y) = [B3; B3; B3] ++ encodeModeA (m + 1) y).
  { replace ((m + 3) + 1) with (3 + (m + 1)) by lia.
    change 8 with (2 ^ 3). rewrite encodeModeA_add_mul by lia. reflexivity. }
  assert (He1b : encodeModeA ((m + 3) + 1) ((7 + 8 * y) + 2) = [B3; B2; B2] ++ encodeModeA (m + 1) (y + 1)).
  { replace ((m + 3) + 1) with (3 + (m + 1)) by lia.
    replace ((7 + 8 * y) + 2) with (1 + 2 ^ 3 * (y + 1)) by (change (2 ^ 3) with 8; lia).
    rewrite encodeModeA_add_mul by lia. reflexivity. }
  rewrite He1a, He1b, !app_nil_r in H1.
  assert (Hlt2 : 4 * (y + 1) + 2 < 2 ^ ((m + 2) + 1)).
  { replace ((m + 2) + 1) with (2 + (m + 1)) by lia.
    rewrite N_pow2_add. change (2 ^ 2) with 4. lia. }
  pose proof (zip_master_sweep 1 (m + 2) (4 * (y + 1)) (B1 :: Lc) [] Hlt2) as H2.
  assert (He2a : encodeModeA ((m + 2) + 1) (4 * (y + 1)) = [B2; B2] ++ encodeModeA (m + 1) (y + 1)).
  { replace ((m + 2) + 1) with (2 + (m + 1)) by lia.
    replace (4 * (y + 1)) with (0 + 2 ^ 2 * (y + 1)) by (change (2 ^ 2) with 4; lia).
    rewrite encodeModeA_add_mul by lia. reflexivity. }
  assert (He2b : encodeModeA ((m + 2) + 1) (4 * (y + 1) + 2) = [B2; B3] ++ encodeModeA (m + 1) (y + 1)).
  { replace ((m + 2) + 1) with (2 + (m + 1)) by lia.
    replace (4 * (y + 1) + 2) with (2 + 2 ^ 2 * (y + 1)) by (change (2 ^ 2) with 4; lia).
    rewrite encodeModeA_add_mul by lia. reflexivity. }
  rewrite He2a, He2b, !app_nil_r in H2.
  assert (HZ3 : ((2 ^ 0 - 1) + 2 ^ (0 + 1) * ((y + 1) + 2)) + 3 < 2 ^ ((0 + 1) + (m + 1))).
  { rewrite (N_pow2_add (0 + 1) (m + 1)). change (2 ^ 0) with 1. change (2 ^ (0 + 1)) with 2. lia. }
  pose proof (zip_case3_gen 0 m (y + 1) (B1 :: B1 :: Lc) ltac:(lia) HZ3) as H3.
  assert (He3 : encodeModeA ((0 + 1) + (m + 1)) (((2 ^ 0 - 1) + 2 ^ (0 + 1) * ((y + 1) + 2)) + 3) =
                [B3] ++ encodeModeA (m + 1) (y + 4)).
  { replace (((2 ^ 0 - 1) + 2 ^ (0 + 1) * ((y + 1) + 2)) + 3) with (1 + 2 ^ 1 * (y + 4))
      by (change (2 ^ 0) with 1; change (2 ^ (0 + 1)) with 2; change (2 ^ 1) with 2; lia).
    change (0 + 1) with 1. rewrite encodeModeA_add_mul by lia. reflexivity. }
  rewrite He3 in H3.
  pose proof (zip_left1_unwind 2 Lc ([B3; B3; B3; B2; B3] ++ encodeModeA (m + 1) (y + 4))) as H4.
  change (repN 2 B1 ++ Lc) with (B1 :: B1 :: Lc) in H4.
  change (repN 2 B3 ++ ([B3; B3; B3; B2; B3] ++ encodeModeA (m + 1) (y + 4)))
    with ([B3; B3; B3; B3; B3; B2; B3] ++ encodeModeA (m + 1) (y + 4)) in H4.
  rewrite repN_1 in H1, H2, H3. cbn [app] in H1, H2, H3.
  eapply zst_trans; [exact H1 |].
  eapply zst_trans; [exact H2 |].
  eapply zst_trans; [exact H3 | exact H4].
Qed.

(* Main Mode-A arithmetic bounce theorem *)
Theorem modeA_arith_bounce : forall len x x' : N,
  x < 2 ^ len ->
  stepA len x = Some x' ->
  x' < 2 ^ len /\ RightBlockBounce (encodeModeA len x) (encodeModeA len x').
Proof.
  intros len x x' _ Hstep.
  unfold stepA in Hstep.
  destruct (N.eqb (x mod 2) 0) eqn:H2; [discriminate |].
  apply N.eqb_neq in H2.
  destruct (N.eqb (x mod 4) 3) eqn:H4.
  - (* Branch 1: x mod 4 = 3 *)
    apply N.eqb_eq in H4. clear H2.
    destruct (N.ltb (x + 6) (2 ^ len)) eqn:Hlt; [|discriminate].
    apply N.ltb_lt in Hlt. inversion Hstep; subst x'; clear Hstep.
    split; [exact Hlt |].
    assert (HL4 : 4 <= len).
    { pose proof (N.div_mod x 4 ltac:(lia)).
      assert (H8 : 2 ^ 3 < 2 ^ len) by (change (2 ^ 3) with 8; lia).
      rewrite N_pow2_lt_iff in H8. lia. }
    set (m := len - 3).
    assert (HL : len = 2 + (m + 1)) by lia.
    set (y := x / 4).
    assert (Hx_eq : x = 3 + 2 ^ 2 * y) by (change (2 ^ 2) with 4; pose proof (N.div_mod x 4 ltac:(lia)); unfold y; lia).
    assert (Hx'_eq : x + 6 = 1 + 2 ^ 2 * (y + 2)) by (change (2 ^ 2) with 4; lia).
    assert (HpowL : 2 ^ len = 4 * 2 ^ (m + 1)) by (rewrite HL, N_pow2_add; reflexivity).
    assert (Hy2 : y + 2 < 2 ^ (m + 1)) by lia.
    assert (H2y2 : (2 * y + 1) + 1 < 2 ^ ((m + 1) + 1)) by (rewrite N_pow2_succ; lia).
    assert (HencX : encodeModeA len x = [B3; B3] ++ encodeModeA (m + 1) y).
    { rewrite HL, Hx_eq, encodeModeA_add_mul by lia. reflexivity. }
    assert (HencX' : encodeModeA len (x + 6) = [B3; B2] ++ encodeModeA (m + 1) (y + 2)).
    { rewrite HL, Hx'_eq, encodeModeA_add_mul by lia. reflexivity. }
    unfold RightBlockBounce. rewrite HencX, HencX'. cbn [app].
    eapply zipR; [reflexivity |].
    eapply zipR; [reflexivity |].
    pose proof (zip_inc (m + 1) (2 * y + 1) B0 [B0] [] H2y2) as Hinc.
    assert (Hm1 : (2 * y + 1) mod 2 = 1) by (rewrite N_mul_add_mod_l by lia; reflexivity).
    assert (Hd1 : (2 * y + 1) / 2 = y) by (rewrite N_mul_add_div_l by lia; change (1 / 2) with 0; lia).
    destruct (N_succ_mod2_1 (2 * y + 1) Hm1) as [Hm2 Hd2]. rewrite Hd1 in Hd2.
    rewrite (encodeModeA_succ (m + 1) ((2 * y + 1) + 1)), Hm1, Hd1, Hm2, Hd2, !app_nil_r in Hinc.
    cbn [N.eqb Pos.eqb] in Hinc.
    eapply zst_trans; [exact Hinc |].
    eapply zipL; [reflexivity |].
    pose proof (zip_0_22_inc m (y + 1) [] ltac:(lia)) as H022.
    replace (y + 1 + 1) with (y + 2) in H022 by lia.
    pose proof (zip_left1_unwind 1 [] (B2 :: encodeModeA (m + 1) (y + 2))) as Huw.
    change (repN 1 B1 ++ []) with [B1] in Huw.
    change (repN 1 B3 ++ B2 :: encodeModeA (m + 1) (y + 2)) with (B3 :: B2 :: encodeModeA (m + 1) (y + 2)) in Huw.
    cbn [app] in H022.
    eapply zst_trans; [exact H022 | exact Huw].
  - apply N.eqb_neq in H4.
    destruct (N.eqb (x mod 8) 5) eqn:H8.
    + (* Branch 2: x mod 8 = 5 *)
      apply N.eqb_eq in H8. clear H2 H4.
      destruct ((N.leb 5 len && N.ltb (x + 22) (2 ^ len))%bool) eqn:Hcond; [|discriminate].
      apply andb_true_iff in Hcond. destruct Hcond as [HL5 Hlt].
      apply N.leb_le in HL5. apply N.ltb_lt in Hlt.
      inversion Hstep; subst x'; clear Hstep.
      split; [exact Hlt |].
      set (m := len - 4).
      assert (HL : len = 3 + (m + 1)) by lia.
      set (y := x / 8).
      assert (Hx_eq : x = 5 + 2 ^ 3 * y) by (change (2 ^ 3) with 8; pose proof (N.div_mod x 8 ltac:(lia)); unfold y; lia).
      assert (Hx'_eq : x + 22 = 3 + 2 ^ 3 * (y + 3)) by (change (2 ^ 3) with 8; lia).
      assert (HpowL : 2 ^ len = 8 * 2 ^ (m + 1)) by (rewrite HL, N_pow2_add; reflexivity).
      assert (Hy3 : y + 3 < 2 ^ (m + 1)) by lia.
      assert (HencX : encodeModeA len x = [B3; B2; B3] ++ encodeModeA (m + 1) y).
      { rewrite HL, Hx_eq, encodeModeA_add_mul by lia. reflexivity. }
      assert (HencX' : encodeModeA len (x + 22) = [B3; B3; B2] ++ encodeModeA (m + 1) (y + 3)).
      { rewrite HL, Hx'_eq, encodeModeA_add_mul by lia. reflexivity. }
      unfold RightBlockBounce. rewrite HencX, HencX'. cbn [app].
      eapply zst_trans; [apply zip_start_32 |].
      pose proof (zip_master_sweep 0 m y [] [] ltac:(lia)) as Hms.
      pose proof (zip_0_22_inc m (y + 2) [B1] ltac:(lia)) as H022.
      replace (y + 2 + 1) with (y + 3) in H022 by lia.
      pose proof (zip_left1_unwind 2 [] (B2 :: encodeModeA (m + 1) (y + 3))) as Huw.
      change (repN 2 B1 ++ []) with [B1; B1] in Huw.
      change (repN 2 B3 ++ B2 :: encodeModeA (m + 1) (y + 3)) with (B3 :: B3 :: B2 :: encodeModeA (m + 1) (y + 3)) in Huw.
      rewrite repN_0, !app_nil_r in Hms. cbn [app] in Hms, H022.
      eapply zst_trans; [exact Hms |].
      eapply zst_trans; [exact H022 | exact Huw].
    + apply N.eqb_neq in H8.
      destruct (N.eqb (x mod 16) 1) eqn:H16.
      * (* Branch 3: x mod 16 = 1 *)
        apply N.eqb_eq in H16. clear H2 H4 H8.
        destruct (N.eqb (x / 8) 0) eqn:Hdiv8; [discriminate |].
        apply N.eqb_neq in Hdiv8.
        set (a := ctzFuel len (x / 8)) in *.
        destruct (N.ltb (x + 2 ^ (a + 5) + 38) (2 ^ len)) eqn:Hlt; [|discriminate].
        apply N.ltb_lt in Hlt. inversion Hstep; subst x'; clear Hstep.
        split; [exact Hlt |].
        assert (Ha5L : a + 5 < len).
        { rewrite <- N_pow2_lt_iff. lia. }
        assert (Ha_pos : 1 <= a).
        { unfold a. replace len with ((len - 1) + 1) by lia.
          rewrite ctzFuel_succ.
          assert (H8e : (x / 8) mod 2 = 0) by (exact (proj1 (N_mod16_1_info x H16))).
          rewrite H8e. cbn [N.eqb Pos.eqb]. lia. }
        set (a' := a - 1).
        assert (Ha_eq : a = a' + 1) by lia.
        destruct (ctzFuel_spec len (x / 8)) as [_ [Hctz_eq Hctz_odd]].
        fold a in Hctz_eq, Hctz_odd.
        assert (Hodd : ((x / 8) / 2 ^ a) mod 2 = 1) by (apply Hctz_odd; lia).
        assert (Hdiv_a : (x / 8) / 2 ^ a = x / 2 ^ (a' + 4)).
        { rewrite N.Div0.div_div, Ha_eq. f_equal.
          replace (a' + 4) with (3 + (a' + 1)) by lia.
          rewrite (N_pow2_add 3 (a' + 1)). reflexivity. }
        set (y := x / 2 ^ (a' + 5)).
        assert (Hdiv_step : x / 2 ^ (a' + 4) = 2 * y + 1).
        { assert (Hy_eq : (x / 2 ^ (a' + 4)) / 2 = y).
          { unfold y. rewrite N.Div0.div_div, <- N_pow2_succ'. f_equal. f_equal. lia. }
          rewrite Hdiv_a in Hodd. rewrite <- Hy_eq. apply N_div2_eq_of_odd. exact Hodd. }
        assert (Hx_eq : x = (1 + 2 ^ (a' + 4)) + 2 ^ (a' + 5) * y).
        { assert (Hx8 : x = 1 + 8 * (x / 8)) by (exact (proj2 (N_mod16_1_info x H16))).
          assert (H8a : 8 * 2 ^ a = 2 ^ (a' + 4)).
          { rewrite Ha_eq. replace (a' + 4) with (3 + (a' + 1)) by lia.
            rewrite (N_pow2_add 3 (a' + 1)). reflexivity. }
          assert (H2a4 : 2 ^ (a' + 4) * 2 = 2 ^ (a' + 5)) by (rewrite <- N_pow2_succ'; f_equal; lia).
          rewrite Hx8 at 1. rewrite Hctz_eq, Hdiv_a, Hdiv_step, N.mul_assoc, H8a.
          rewrite N.mul_add_distr_l, N.mul_1_r, N.mul_assoc, H2a4. lia. }
        set (m := len - (a' + 6)).
        assert (HL1 : len = (a' + 5) + (m + 1)) by lia.
        assert (HL2 : len = 4 + ((a' + 1) + (m + 1))) by lia.
        set (Z := (2 ^ a' - 1) + 2 ^ (a' + 1) * (y + 2)).
        assert (Hx'_eq : x + 2 ^ (a + 5) + 38 = 7 + 2 ^ 4 * (Z + 3)).
        { set (P := 2 ^ a'). pose proof (N_pow2_ge1 a') as HP; fold P in HP.
          assert (HPa1 : 2 ^ (a' + 1) = 2 * P) by (rewrite N_pow2_succ; reflexivity).
          assert (HPa4 : 2 ^ (a' + 4) = 16 * P) by (rewrite N_pow2_add; change (2 ^ 4) with 16; unfold P; clear; lia).
          assert (HPa5 : 2 ^ (a' + 5) = 32 * P) by (rewrite N_pow2_add; change (2 ^ 5) with 32; unfold P; clear; lia).
          assert (HPa6 : 2 ^ (a + 5) = 64 * P).
          { rewrite Ha_eq. replace (a' + 1 + 5) with (a' + 6) by lia.
            rewrite N_pow2_add; change (2 ^ 6) with 64; unfold P; lia. }
          rewrite Hx_eq, HPa4, HPa5, HPa6. unfold Z. rewrite HPa1.
          change (2 ^ 4) with 16. rewrite !N.mul_add_distr_l, !N.mul_assoc. clear - HP; lia. }
        assert (HZ3 : Z + 3 < 2 ^ ((a' + 1) + (m + 1))).
        { assert (Hpow : 2 ^ len = 16 * 2 ^ ((a' + 1) + (m + 1))) by (rewrite HL2, (N_pow2_add 4 _); reflexivity).
          rewrite Hx'_eq in Hlt. change (2 ^ 4) with 16 in Hlt. lia. }
        assert (Hy2 : y + 2 < 2 ^ (m + 1)).
        { assert (Hmul : 2 ^ (a' + 1) * (y + 2) < 2 ^ (a' + 1) * 2 ^ (m + 1)).
          { rewrite <- N_pow2_add. unfold Z in HZ3. lia. }
          pose proof (N_pow2_pos (a' + 1)) as Hpos. clear - Hmul Hpos; nia. }
        assert (HencX : encodeModeA len x = [B3; B2; B2] ++ repN (a' + 1) B2 ++ [B3] ++ encodeModeA (m + 1) y).
        { assert (Hlt1 : 1 + 2 ^ (a' + 4) < 2 ^ (a' + 5)).
          { pose proof (N_pow2_pos a'). rewrite !N_pow2_add. change (2 ^ 4) with 16. change (2 ^ 5) with 32. lia. }
          rewrite HL1, Hx_eq, encodeModeA_add_mul by exact Hlt1.
          assert (Hpre : encodeModeA (a' + 5) (1 + 2 ^ (a' + 4)) = [B3; B2; B2] ++ repN (a' + 1) B2 ++ [B3]).
          { replace (a' + 5) with (3 + (a' + 2)) by lia.
            replace (1 + 2 ^ (a' + 4)) with (1 + 2 ^ 3 * 2 ^ (a' + 1))
              by (rewrite <- N_pow2_add; f_equal; f_equal; lia).
            rewrite encodeModeA_add_mul by lia.
            rewrite encodeModeA_pow_succ. reflexivity. }
          rewrite Hpre; repeat rewrite <- app_assoc. reflexivity. }
        assert (HencX' : encodeModeA len (x + 2 ^ (a + 5) + 38) =
                         [B3; B3; B3; B2] ++ encodeModeA ((a' + 1) + (m + 1)) (Z + 3)).
        { rewrite HL2, Hx'_eq, encodeModeA_add_mul by lia. reflexivity. }
        unfold RightBlockBounce. rewrite HencX, HencX'. repeat rewrite <- app_assoc. cbn [app].
        eapply zst_trans; [apply zip_start_32 |].
        pose proof (zip_case3_gen a' m y [] Hy2 HZ3) as H3.
        repeat rewrite <- app_assoc in H3. cbn [app] in H3. exact H3.
      * apply N.eqb_neq in H16.
        destruct (N.eqb ((x / 16) mod 2) 0) eqn:H16e.
        -- (* Branch 4: x mod 32 = 9 *)
           apply N.eqb_eq in H16e.
           set (r := ctoFuel len (x / 32)) in *.
           destruct ((N.ltb (5 + r) len && N.ltb (x + 2 ^ (r + 7) + 102) (2 ^ len))%bool) eqn:Hcond; [|discriminate].
           apply andb_true_iff in Hcond. destruct Hcond as [H5rL Hlt].
           apply N.ltb_lt in H5rL. apply N.ltb_lt in Hlt.
           inversion Hstep; subst x'; clear Hstep.
           split; [exact Hlt |].
           assert (Hr7L : r + 7 < len) by (rewrite <- N_pow2_lt_iff; lia).
           destruct (proj1 (N_mod32_branch x H2 H4 H8 H16) H16e) as [Hx32 Hx32']. clear H2 H4 H8 H16 H16e.
           destruct (ctoFuel_spec len (x / 32)) as [_ [Hcto_eq Hcto_even]].
           fold r in Hcto_eq, Hcto_even.
           assert (Heven : ((x / 32) / 2 ^ r) mod 2 = 0) by (apply Hcto_even; lia).
           assert (Hdiv_r : (x / 32) / 2 ^ r = x / 2 ^ (r + 5)).
           { rewrite N.Div0.div_div. f_equal. replace (r + 5) with (5 + r) by lia.
             rewrite N_pow2_add. reflexivity. }
           set (y := x / 2 ^ (r + 6)).
           assert (Hdiv_step : x / 2 ^ (r + 5) = 2 * y).
           { assert (Hy_eq : (x / 2 ^ (r + 5)) / 2 = y)
               by (unfold y; rewrite N.Div0.div_div, <- N_pow2_succ'; f_equal; f_equal; lia).
             rewrite Hdiv_r in Heven. rewrite <- Hy_eq. apply N_div2_eq_of_even. exact Heven. }
           assert (Hx_eq : x = (9 + 32 * (2 ^ r - 1)) + 2 ^ (r + 6) * y).
           {
             assert (H32r : 32 * 2 ^ r * 2 = 2 ^ (r + 6)).
             { replace (r + 6) with ((5 + r) + 1) by lia. rewrite N_pow2_succ', N_pow2_add. reflexivity. }
              rewrite Hx32' at 1. rewrite Hcto_eq, Hdiv_r, Hdiv_step.
              rewrite N.mul_add_distr_l, !N.mul_assoc, H32r. lia. }
           set (m := len - (r + 7)).
           assert (HL1 : len = (r + 6) + (m + 1)) by lia.
           assert (HL2 : len = 5 + ((r + 1) + (m + 1))) by lia.
           set (Z := (2 ^ r - 1) + 2 ^ (r + 1) * (y + 2)).
           assert (Hx'_eq : x + 2 ^ (r + 7) + 102 = 15 + 2 ^ 5 * (Z + 3)).
           { set (Q0 := 2 ^ r). pose proof (N_pow2_ge1 r) as HQ0; fold Q0 in HQ0.
             assert (HQ1 : 2 ^ (r + 1) = 2 * Q0) by (rewrite N_pow2_succ; reflexivity).
             assert (HQ6 : 2 ^ (r + 6) = 64 * Q0) by (rewrite N_pow2_add; change (2 ^ 6) with 64; unfold Q0; clear; lia).
             assert (HQ7 : 2 ^ (r + 7) = 128 * Q0) by (rewrite N_pow2_add; change (2 ^ 7) with 128; unfold Q0; clear; lia).
              rewrite Hx_eq, HQ6, HQ7. unfold Z. rewrite HQ1.
              change (2 ^ 5) with 32. rewrite !N.mul_add_distr_l, !N.mul_assoc. clear - HQ0; lia. }
           assert (HZ3 : Z + 3 < 2 ^ ((r + 1) + (m + 1))).
           { assert (Hpow : 2 ^ len = 32 * 2 ^ ((r + 1) + (m + 1))) by (rewrite HL2, (N_pow2_add 5 _); reflexivity).
             rewrite Hx'_eq in Hlt. change (2 ^ 5) with 32 in Hlt. lia. }
           assert (Hy2 : y + 2 < 2 ^ (m + 1)).
           { assert (Hmul : 2 ^ (r + 1) * (y + 2) < 2 ^ (r + 1) * 2 ^ (m + 1)).
             { rewrite <- N_pow2_add. unfold Z in HZ3. lia. }
             pose proof (N_pow2_pos (r + 1)) as Hpos. clear - Hmul Hpos; nia. }
           assert (HencX : encodeModeA len x = [B3; B2; B2; B3; B2] ++ repN r B3 ++ [B2] ++ encodeModeA (m + 1) y).
           { assert (Hlt1 : 9 + 32 * (2 ^ r - 1) < 2 ^ (r + 6)).
             { pose proof (N_pow2_ge1 r). rewrite N_pow2_add. change (2 ^ 6) with 64. lia. }
             rewrite HL1, Hx_eq, encodeModeA_add_mul by exact Hlt1.
             assert (Hpre : encodeModeA (r + 6) (9 + 32 * (2 ^ r - 1)) = [B3; B2; B2; B3; B2] ++ repN r B3 ++ [B2]).
             { replace (r + 6) with (5 + (r + 1)) by lia. change 32 with (2 ^ 5).
               rewrite encodeModeA_add_mul by lia.
               pose proof (N_pow2_ge1 r) as Hp.
               assert (Hr1 : encodeModeA (r + 1) (2 ^ r - 1) = repN r B3 ++ [B2]).
               { pose proof (encodeModeA_add_mul r 1 (2 ^ r - 1) 0 ltac:(lia)) as H.
                 rewrite N.mul_0_r, N.add_0_r, encodeModeA_ones in H. exact H. }
               rewrite Hr1. reflexivity. }
             rewrite Hpre; repeat rewrite <- app_assoc. reflexivity. }
           assert (HencX' : encodeModeA len (x + 2 ^ (r + 7) + 102) =
                            [B3; B3; B3; B3; B2] ++ encodeModeA ((r + 1) + (m + 1)) (Z + 3)).
           { rewrite HL2, Hx'_eq, encodeModeA_add_mul by lia. reflexivity. }
           unfold RightBlockBounce. rewrite HencX, HencX'. repeat rewrite <- app_assoc. cbn [app].
           eapply zst_trans; [apply zip_start_32 |].
           pose proof (zip_case4_gen r m y [] Hy2 HZ3) as H4g.
           repeat rewrite <- app_assoc in H4g. cbn [app] in H4g. exact H4g.
        -- (* Branch 5: x mod 32 = 25 *)
           apply N.eqb_neq in H16e.
           destruct (N.eqb (x / 32) 0) eqn:Hdiv32; [discriminate |].
           apply N.eqb_neq in Hdiv32.
           set (k := ctzFuel len (x / 32)) in *.
           destruct (N.leb len (5 + k)) eqn:H5kL; [discriminate |].
           apply N.leb_gt in H5kL.
           destruct (proj2 (N_mod32_branch x H2 H4 H8 H16) H16e) as [Hx32 Hx32']. clear H2 H4 H8 H16 H16e.
           destruct (ctzFuel_spec len (x / 32)) as [_ [Hctz_eq Hctz_odd]].
           fold k in Hctz_eq, Hctz_odd.
           assert (Hodd5 : ((x / 32) / 2 ^ k) mod 2 = 1) by (apply Hctz_odd; lia).
           assert (Hdiv_k : (x / 32) / 2 ^ k = x / 2 ^ (k + 5)).
           { rewrite N.Div0.div_div. f_equal. replace (k + 5) with (5 + k) by lia.
             rewrite N_pow2_add. reflexivity. }
           rewrite Hdiv_k in Hodd5.
           destruct (N.eqb ((x / 2 ^ (6 + k)) mod 2) 1) eqn:Hbit6.
           ++ (* Branch 5a *)
              apply N.eqb_eq in Hbit6.
              destruct (N.ltb (x + (2 ^ (k + 9) - 26)) (2 ^ len)) eqn:Hlt; [|discriminate].
              apply N.ltb_lt in Hlt. inversion Hstep; subst x'; clear Hstep.
              split; [exact Hlt |].
              set (y := x / 2 ^ (k + 7)).
              assert (Hdiv6 : x / 2 ^ (k + 6) = 2 * y + 1).
              { replace (6 + k) with (k + 6) in Hbit6 by lia.
                assert (Hy_eq : (x / 2 ^ (k + 6)) / 2 = y)
                  by (unfold y; rewrite N.Div0.div_div, <- N_pow2_succ'; f_equal; f_equal; lia).
                rewrite <- Hy_eq. apply N_div2_eq_of_odd. exact Hbit6. }
              assert (Hdiv5 : x / 2 ^ (k + 5) = 3 + 4 * y).
              { assert (H56 : (x / 2 ^ (k + 5)) / 2 = x / 2 ^ (k + 6))
                  by (rewrite N.Div0.div_div, <- N_pow2_succ'; f_equal; f_equal; lia).
                pose proof (N_div2_eq_of_odd _ Hodd5). rewrite H56 in H. lia. }
              assert (Hx_eq : x = (25 + 3 * 2 ^ (k + 5)) + 2 ^ (k + 7) * y).
              {
                assert (H32k : 32 * 2 ^ k = 2 ^ (k + 5))
                  by (replace (k + 5) with (5 + k) by lia; rewrite N_pow2_add; reflexivity).
                assert (H4k5 : 2 ^ (k + 5) * 4 = 2 ^ (k + 7))
                  by (replace (k + 7) with ((k + 5) + 2) by lia; rewrite (N_pow2_add (k + 5) 2); reflexivity).
                rewrite Hx32' at 1. rewrite Hctz_eq, Hdiv_k, Hdiv5, N.mul_assoc, H32k.
                rewrite N.mul_add_distr_l, N.mul_assoc, H4k5. lia. }
              set (P := 2 ^ k). pose proof (N_pow2_ge1 k) as HP; fold P in HP.
              assert (HPk5 : 2 ^ (k + 5) = 32 * P) by (rewrite N_pow2_add; change (2 ^ 5) with 32; unfold P; clear; lia).
              assert (HPk7 : 2 ^ (k + 7) = 128 * P) by (rewrite N_pow2_add; change (2 ^ 7) with 128; unfold P; clear; lia).
              assert (HPk9 : 2 ^ (k + 9) = 512 * P) by (rewrite N_pow2_add; change (2 ^ 9) with 512; unfold P; clear; lia).
              assert (Hk9L : k + 9 < len).
              { rewrite <- N_pow2_lt_iff. rewrite Hx_eq, HPk5, HPk7, HPk9 in Hlt. rewrite HPk9. lia. }
              set (m := len - (k + 8)).
              assert (HL : len = (k + 7) + (m + 1)) by lia.
              assert (Hx'_eq : x + (2 ^ (k + 9) - 26) = ((2 ^ k - 1) + 2 ^ k * 95) + 2 ^ (k + 7) * (y + 4)).
              { rewrite Hx_eq, HPk5, HPk7, HPk9. fold P. rewrite N.mul_add_distr_l. clear - HP; lia. }
              assert (Hy4 : y + 4 < 2 ^ (m + 1)).
              { assert (Hmul : 2 ^ (k + 7) * (y + 4) < 2 ^ (k + 7) * 2 ^ (m + 1)).
                { rewrite <- N_pow2_add, <- HL. rewrite Hx'_eq in Hlt. lia. }
                pose proof (N_pow2_pos (k + 7)) as Hpos. clear - Hmul Hpos; nia. }
              assert (HencX : encodeModeA len x = [B3; B2; B2; B3; B3] ++ repN k B2 ++ [B3; B3] ++ encodeModeA (m + 1) y).
              { assert (Hlt1 : 25 + 3 * 2 ^ (k + 5) < 2 ^ (k + 7)) by (rewrite HPk5, HPk7; lia).
                rewrite HL, Hx_eq, encodeModeA_add_mul by exact Hlt1.
                assert (Hpre : encodeModeA (k + 7) (25 + 3 * 2 ^ (k + 5)) = [B3; B2; B2; B3; B3] ++ repN k B2 ++ [B3; B3]).
                { replace (k + 7) with (5 + (k + 2)) by lia.
                  replace (25 + 3 * 2 ^ (k + 5)) with (25 + 2 ^ 5 * (0 + 2 ^ k * 3))
                    by (rewrite HPk5; change (2 ^ 5) with 32; unfold P; clear; lia).
                  rewrite encodeModeA_add_mul by lia.
                  rewrite encodeModeA_add_mul by (apply N_pow2_pos).
                  rewrite encodeModeA_zero. reflexivity. }
                rewrite Hpre; repeat rewrite <- app_assoc. reflexivity. }
              assert (HencX' : encodeModeA len (x + (2 ^ (k + 9) - 26)) =
                               repN k B3 ++ [B3; B3; B3; B3; B3; B2; B3] ++ encodeModeA (m + 1) (y + 4)).
              { assert (Hlt1 : (2 ^ k - 1) + 2 ^ k * 95 < 2 ^ (k + 7)) by (rewrite HPk7; fold P; lia).
                rewrite HL, Hx'_eq, encodeModeA_add_mul by exact Hlt1.
                rewrite encodeModeA_add_mul by (fold P; lia).
                rewrite encodeModeA_ones; repeat rewrite <- app_assoc. reflexivity. }
              unfold RightBlockBounce. rewrite HencX, HencX'. repeat rewrite <- app_assoc. cbn [app].
              eapply zst_trans; [apply zip_start_32 |].
              pose proof (zip_case5_shift k [] ([B3; B3] ++ encodeModeA (m + 1) y)) as Hs1.
              pose proof (zip_case5a_gen m y (repN k B1) Hy4) as Hs2.
              pose proof (zip_left1_unwind k [] ([B3; B3; B3; B3; B3; B2; B3] ++ encodeModeA (m + 1) (y + 4))) as Hs3.
              rewrite !app_nil_r in Hs1, Hs3. cbn [app] in Hs1, Hs2, Hs3.
              repeat rewrite <- app_assoc in Hs1, Hs2, Hs3.
              eapply zst_trans; [exact Hs1 |].
              eapply zst_trans; [exact Hs2 | exact Hs3].
           ++ (* Branch 5b *)
              apply N.eqb_neq in Hbit6.
              set (r := ctoFuel len (x / 2 ^ (7 + k))) in *.
              destruct (N.ltb (x + 2 ^ (k + r + 9) + (2 ^ (k + 8) - 26)) (2 ^ len)) eqn:Hlt; [|discriminate].
              apply N.ltb_lt in Hlt. inversion Hstep; subst x'; clear Hstep.
              split; [exact Hlt |].
              set (P := 2 ^ k). set (Q0 := 2 ^ r).
              pose proof (N_pow2_ge1 k) as HP; fold P in HP.
              pose proof (N_pow2_ge1 r) as HQ0; fold Q0 in HQ0.
              assert (HPk8 : 2 ^ (k + 8) = 256 * P) by (rewrite N_pow2_add; change (2 ^ 8) with 256; unfold P; clear; lia).
              assert (Hkr9L : k + r + 9 < len).
              { rewrite <- N_pow2_lt_iff. rewrite HPk8 in Hlt. lia. }
              assert (Hbit6_0 : (x / 2 ^ (k + 6)) mod 2 = 0).
              { replace (6 + k) with (k + 6) in Hbit6 by lia.
                pose proof (N_mod2_cases (x / 2 ^ (k + 6))). lia. }
              assert (Hdiv5 : x / 2 ^ (k + 5) = 1 + 4 * (x / 2 ^ (k + 7))).
              { assert (H56 : (x / 2 ^ (k + 5)) / 2 = x / 2 ^ (k + 6))
                  by (rewrite N.Div0.div_div, <- N_pow2_succ'; f_equal; f_equal; lia).
                assert (H67 : (x / 2 ^ (k + 6)) / 2 = x / 2 ^ (k + 7))
                  by (rewrite N.Div0.div_div, <- N_pow2_succ'; f_equal; f_equal; lia).
                pose proof (N_div2_eq_of_odd _ Hodd5) as H5.
                pose proof (N_div2_eq_of_even _ Hbit6_0) as H6.
                rewrite H56 in H5. rewrite H67 in H6. lia. }
              destruct (ctoFuel_spec len (x / 2 ^ (7 + k))) as [_ [Hcto_eq Hcto_even]].
              fold r in Hcto_eq, Hcto_even.
              assert (Heven_r : ((x / 2 ^ (7 + k)) / 2 ^ r) mod 2 = 0) by (apply Hcto_even; lia).
              assert (Hdiv_kr : (x / 2 ^ (7 + k)) / 2 ^ r = x / 2 ^ (k + r + 7)).
              { rewrite N.Div0.div_div, <- N_pow2_add. f_equal. f_equal. lia. }
              set (y := x / 2 ^ (k + r + 8)).
              assert (Hdiv_step : x / 2 ^ (k + r + 7) = 2 * y).
              { assert (Hy_eq : (x / 2 ^ (k + r + 7)) / 2 = y)
                  by (unfold y; rewrite N.Div0.div_div, <- N_pow2_succ'; f_equal; f_equal; lia).
                rewrite Hdiv_kr in Heven_r. rewrite <- Hy_eq. apply N_div2_eq_of_even. exact Heven_r. }
              assert (Hx_eq : x = (25 + 2 ^ (k + 5) + 2 ^ (k + 7) * (2 ^ r - 1)) + 2 ^ (k + r + 8) * y).
              {
                assert (H32k : 32 * 2 ^ k = 2 ^ (k + 5))
                  by (replace (k + 5) with (5 + k) by lia; rewrite N_pow2_add; reflexivity).
                assert (H4k5 : 2 ^ (k + 5) * 4 = 2 ^ (k + 7))
                  by (replace (k + 7) with ((k + 5) + 2) by lia; rewrite (N_pow2_add (k + 5) 2); reflexivity).
                assert (H2kr : 2 ^ (k + 7) * 2 ^ r * 2 = 2 ^ (k + r + 8)).
                { rewrite <- N_pow2_add, <- N_pow2_succ'. f_equal. lia. }
                assert (H7k : x / 2 ^ (k + 7) = (2 ^ r - 1) + 2 ^ r * (2 * y)).
                { replace (k + 7) with (7 + k) by lia. rewrite <- Hdiv_step, <- Hdiv_kr. exact Hcto_eq. }
                rewrite Hx32' at 1. rewrite Hctz_eq, Hdiv_k, Hdiv5, N.mul_assoc, H32k.
                rewrite N.mul_add_distr_l, N.mul_1_r, N.mul_assoc, H4k5, H7k.
                rewrite N.mul_add_distr_l, !N.mul_assoc, H2kr. lia. }
              set (m := len - (k + r + 9)).
              assert (HL1 : len = (k + r + 8) + (m + 1)) by lia.
              assert (HL2 : len = (k + 6) + ((r + 2) + (m + 1))) by lia.
              set (Z := (2 ^ (r + 1) - 1) + 2 ^ (r + 2) * (y + 2)).
              assert (Hx'_eq : x + 2 ^ (k + r + 9) + (2 ^ (k + 8) - 26) =
                               (2 ^ (k + 5) - 1) + 2 ^ (k + 6) * (Z + 3)).
              { set (PQ := P * Q0).
                assert (HPk5 : 2 ^ (k + 5) = 32 * P) by (rewrite N_pow2_add; change (2 ^ 5) with 32; unfold P; clear; lia).
                assert (HPk6 : 2 ^ (k + 6) = 64 * P) by (rewrite N_pow2_add; change (2 ^ 6) with 64; unfold P; clear; lia).
                assert (HPk7 : 2 ^ (k + 7) = 128 * P) by (rewrite N_pow2_add; change (2 ^ 7) with 128; unfold P; clear; lia).
                assert (HPkr8 : 2 ^ (k + r + 8) = 256 * PQ)
                  by (rewrite !N_pow2_add; change (2 ^ 8) with 256; unfold PQ, P, Q0; clear; lia).
                assert (HPkr9 : 2 ^ (k + r + 9) = 512 * PQ)
                  by (rewrite !N_pow2_add; change (2 ^ 9) with 512; unfold PQ, P, Q0; clear; lia).
                assert (HQ1 : 2 ^ (r + 1) = 2 * Q0) by (rewrite N_pow2_succ; reflexivity).
                assert (HQ2 : 2 ^ (r + 2) = 4 * Q0) by (rewrite N_pow2_add; change (2 ^ 2) with 4; unfold Q0; clear; lia).
                rewrite Hx_eq, HPk5, HPk6, HPk7, HPk8, HPkr8, HPkr9.
                unfold Z. rewrite HQ1, HQ2. fold Q0.
                assert (Hsub : 128 * P * (Q0 - 1) = 128 * PQ - 128 * P).
                { rewrite N.mul_sub_distr_l, N.mul_1_r, <- N.mul_assoc. reflexivity. }
                assert (Hrhs : 64 * P * (2 * Q0 - 1 + 4 * Q0 * (y + 2) + 3) =
                               640 * PQ + 256 * PQ * y + 128 * P).
                { replace (2 * Q0 - 1 + 4 * Q0 * (y + 2) + 3) with (10 * Q0 + 4 * Q0 * y + 2)
                    by (rewrite N.mul_add_distr_l; clear - HQ0; lia).
                  rewrite !N.mul_add_distr_l.
                  assert (Ha : 64 * P * (10 * Q0) = 640 * PQ)
                    by (unfold PQ; rewrite !N.mul_assoc, (N.mul_comm (64 * P) 10), !N.mul_assoc; change (10 * 64) with 640; reflexivity).
                  assert (Hb : 64 * P * (4 * Q0 * y) = 256 * PQ * y)
                    by (unfold PQ; rewrite !N.mul_assoc, (N.mul_comm (64 * P) 4), !N.mul_assoc; change (4 * 64) with 256; reflexivity).
                  assert (Hc : 64 * P * 2 = 128 * P) by (clear; lia).
                  rewrite Ha, Hb, Hc. reflexivity. }
                rewrite Hsub, Hrhs.
                assert (HPQ : P <= PQ) by (unfold PQ; clear - HP HQ0; nia).
                clear - HP HQ0 HPQ; lia. }
              assert (HZ3 : Z + 3 < 2 ^ ((r + 2) + (m + 1))).
              { assert (Hmul : 2 ^ (k + 6) * (Z + 3) < 2 ^ (k + 6) * 2 ^ ((r + 2) + (m + 1))).
                { rewrite <- N_pow2_add, <- HL2. rewrite Hx'_eq in Hlt. lia. }
                pose proof (N_pow2_pos (k + 6)) as Hpos. clear - Hmul Hpos; nia. }
              assert (Hy2 : y + 2 < 2 ^ (m + 1)).
              { assert (Hmul : 2 ^ (r + 2) * (y + 2) < 2 ^ (r + 2) * 2 ^ (m + 1)).
                { rewrite <- N_pow2_add. unfold Z in HZ3. lia. }
                pose proof (N_pow2_pos (r + 2)) as Hpos. clear - Hmul Hpos; nia. }
              assert (HencX : encodeModeA len x =
                              [B3; B2; B2; B3; B3] ++ repN k B2 ++ [B3; B2] ++ repN r B3 ++ [B2] ++ encodeModeA (m + 1) y).
              { assert (Hlt1 : 25 + 2 ^ (k + 5) + 2 ^ (k + 7) * (2 ^ r - 1) < 2 ^ (k + r + 8)).
                { assert (HPk5 : 2 ^ (k + 5) = 32 * P) by (rewrite N_pow2_add; change (2 ^ 5) with 32; unfold P; clear; lia).
                  assert (HPk7 : 2 ^ (k + 7) = 128 * P) by (rewrite N_pow2_add; change (2 ^ 7) with 128; unfold P; clear; lia).
                  assert (HPkr8 : 2 ^ (k + r + 8) = 256 * (P * Q0))
                    by (rewrite !N_pow2_add; change (2 ^ 8) with 256; unfold P, Q0; clear; lia).
                  rewrite HPk5, HPk7, HPkr8. fold Q0.
                  rewrite N.mul_sub_distr_l, N.mul_1_r, <- N.mul_assoc.
                  set (PQ := P * Q0). assert (P <= PQ) by (unfold PQ; clear - HP HQ0; nia).
                  clear - HP HQ0 H; lia. }
                rewrite HL1, Hx_eq, encodeModeA_add_mul by exact Hlt1.
                assert (Hpre : encodeModeA (k + r + 8) (25 + 2 ^ (k + 5) + 2 ^ (k + 7) * (2 ^ r - 1)) =
                               [B3; B2; B2; B3; B3] ++ repN k B2 ++ [B3; B2] ++ repN r B3 ++ [B2]).
                { assert (Hval : 25 + 2 ^ (k + 5) + 2 ^ (k + 7) * (2 ^ r - 1) =
                                 25 + 2 ^ 5 * (0 + 2 ^ k * (1 + 2 ^ 2 * ((2 ^ r - 1) + 2 ^ r * 0)))).
                  { rewrite N.mul_0_r, N.add_0_r, N.add_0_l, !N.mul_add_distr_l, N.mul_1_r, !N.mul_assoc.
                    assert (H1 : 2 ^ 5 * 2 ^ k = 2 ^ (k + 5))
                      by (rewrite <- N_pow2_add; f_equal; lia).
                    assert (H2' : 2 ^ 5 * 2 ^ k * 2 ^ 2 = 2 ^ (k + 7))
                      by (rewrite <- !N_pow2_add; f_equal; lia).
                    rewrite H2', H1. clear; lia. }
                  rewrite Hval. replace (k + r + 8) with (5 + (k + (2 + (r + 1)))) by lia.
                  rewrite encodeModeA_add_mul by lia.
                  rewrite encodeModeA_add_mul by (apply N_pow2_pos).
                  rewrite encodeModeA_add_mul by lia.
                  rewrite encodeModeA_add_mul by (fold Q0; lia).
                  rewrite encodeModeA_zero, encodeModeA_ones.
                  cbn [encodeModeA encodeModeA_nat N.to_nat]. repeat rewrite <- app_assoc. reflexivity. }
                rewrite Hpre; repeat rewrite <- app_assoc. reflexivity. }
              assert (HencX' : encodeModeA len (x + 2 ^ (k + r + 9) + (2 ^ (k + 8) - 26)) =
                               repN (k + 1) B3 ++ [B3; B3; B3; B3; B2] ++ encodeModeA ((r + 2) + (m + 1)) (Z + 3)).
              { pose proof (N_pow2_ge1 (k + 5)) as Hp5.
                assert (Hlt1 : 2 ^ (k + 5) - 1 < 2 ^ (k + 6)).
                { replace (k + 6) with ((k + 5) + 1) by lia. rewrite N_pow2_succ. lia. }
                rewrite HL2, Hx'_eq, encodeModeA_add_mul by exact Hlt1.
                assert (Hpre : encodeModeA (k + 6) (2 ^ (k + 5) - 1) = repN (k + 1) B3 ++ [B3; B3; B3; B3; B2]).
                { replace (k + 6) with ((k + 5) + 1) by lia.
                  pose proof (encodeModeA_add_mul (k + 5) 1 (2 ^ (k + 5) - 1) 0 ltac:(lia)) as H.
                  rewrite N.mul_0_r, N.add_0_r, encodeModeA_ones in H. rewrite H.
                  replace (k + 5) with ((k + 1) + 4) by lia.
                  rewrite repN_add. cbn [repN N.to_nat List.repeat]. repeat rewrite <- app_assoc. reflexivity. }
                rewrite Hpre; repeat rewrite <- app_assoc. reflexivity. }
              unfold RightBlockBounce. rewrite HencX, HencX'. repeat rewrite <- app_assoc. cbn [app].
              eapply zst_trans; [apply zip_start_32 |].
              assert (HZ3' : ((2 ^ (r + 1) - 1) + 2 ^ ((r + 1) + 1) * (y + 2)) + 3 < 2 ^ (((r + 1) + 1) + (m + 1))).
              { replace ((r + 1) + 1) with (r + 2) by lia. exact HZ3. }
              pose proof (zip_case5_shift k [] ([B3; B2] ++ repN r B3 ++ [B2] ++ encodeModeA (m + 1) y)) as Hs1.
              pose proof (zip_master_sweep 1 2 3 (repN k B1) (repN r B3 ++ [B2] ++ encodeModeA (m + 1) y) ltac:(cbn; lia)) as Hs2.
              pose proof (zip_case4_gen (r + 1) m y (repN (k + 1) B1) Hy2 HZ3') as Hs3.
              pose proof (zip_left1_unwind (k + 1) [] ([B3; B3; B3; B3; B2] ++ encodeModeA ((r + 2) + (m + 1)) (Z + 3))) as Hs4.
              rewrite !app_nil_r in Hs1, Hs4.
              rewrite repN_1 in Hs2.
              cbn [encodeModeA encodeModeA_nat N.to_nat] in Hs2.
              rewrite <- (repN_succ k B1) in Hs2.
              replace ((r + 1) + 1) with (r + 2) in Hs3 by lia.
              rewrite (repN_succ r B3) in Hs3.
              fold Z in Hs3.
              cbn [app] in Hs1, Hs2, Hs3, Hs4.
              repeat rewrite <- app_assoc in Hs1, Hs2, Hs3, Hs4.
              eapply zst_trans; [exact Hs1 |].
              eapply zst_trans; [exact Hs2 |].
              eapply zst_trans; [exact Hs3 | exact Hs4].
Qed.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).

Local Open Scope N_scope.

Ltac solve_steps :=
  repeat (
    first
      [ apply evstep_refl
      | eapply evstep_step; [eapply step462_sound; reflexivity |];
        cbn [stepLF stepRF st_q st_hd st_l st_r] ]).

(* 1. Left-counter reflection *)
Lemma leftCounter_reflect : forall (w v : N) (r : list Sym),
  v < 2 ^ w ->
  snd (incLC w v) < 2 ^ fst (incLC w v) /\
  to_cfg (mkSt D S0 (leftCounter w v) r) -[ tm ]->*
  to_cfg (mkSt E S0 (leftCounter (fst (incLC w v)) (snd (incLC w v))) r).
Proof.
  assert (HR1 : forall r', to_cfg (mkSt D S0 [S0; S1] r') -[ tm ]->* to_cfg (mkSt E S0 [S0; S0; S0; S0; S1] r')).
  { intros r'. solve_steps. }
  assert (HR2 : forall l' r', to_cfg (mkSt D S0 (S0 :: S0 :: S0 :: l') r') -[ tm ]->* to_cfg (mkSt E S0 (S0 :: S1 :: S0 :: l') r')).
  { intros l' r'. solve_steps. }
  assert (HR3 : forall l' r', to_cfg (mkSt D S0 (S0 :: S1 :: S0 :: l') r') -[ tm ]->* to_cfg (mkSt D S0 l' (S1 :: S1 :: S0 :: r'))).
  { intros l' r'. solve_steps. }
  assert (HR4 : forall l' r', to_cfg (mkSt E S0 l' (S1 :: S1 :: S0 :: r')) -[ tm ]->* to_cfg (mkSt E S0 (S0 :: S0 :: S0 :: l') r')).
  { intros l' r'. solve_steps. }
  intros w. induction w using N.peano_ind; intros v r Hv.
  - change (2 ^ 0) with 1 in Hv. assert (Hv0 : v = 0) by lia. subst v.
    unfold incLC. cbn. split; [lia | apply HR1].
  - replace (N.succ w) with (w + 1) in * by lia.
    pose proof (N_pow2_succ w) as Hpow.
    assert (Hmod : v mod 2 = 0 \/ v mod 2 = 1) by (pose proof (N.mod_lt v 2 ltac:(lia)); lia).
    destruct Hmod as [Hm | Hm].
    + assert (Hv1 : v + 1 < 2 ^ (w + 1)) by lia.
      assert (Hv1_ltb : N.ltb (v + 1) (2 ^ (w + 1)) = true) by (apply N.ltb_lt; exact Hv1).
      unfold incLC. rewrite Hv1_ltb. cbn [fst snd].
      split; [exact Hv1 |].
      rewrite !leftCounter_succ, !N_odd_mod, Hm.
      assert (Hm1 : (v + 1) mod 2 = 1) by lia.
      assert (Hd1 : (v + 1) / 2 = v / 2) by lia.
      rewrite Hm1, Hd1. cbn [N.eqb Pos.eqb lcCell app].
      apply HR2.
    + assert (Hq : v / 2 < 2 ^ w) by lia.
      destruct (IHw (v / 2) (S1 :: S1 :: S0 :: r) Hq) as [Hv_ih H_ih].
      assert (Hchain : to_cfg (mkSt D S0 (leftCounter (w + 1) v) r) -[ tm ]->*
                       to_cfg (mkSt E S0 (S0 :: S0 :: S0 :: leftCounter (fst (incLC w (v / 2))) (snd (incLC w (v / 2)))) r)).
      { rewrite leftCounter_succ, N_odd_mod, Hm. cbn [N.eqb Pos.eqb lcCell app].
        eapply evstep_trans; [apply HR3 |].
        eapply evstep_trans; [exact H_ih | apply HR4]. }
      destruct (N.lt_ge_cases (v / 2 + 1) (2 ^ w)) as [Hq1 | Hq1].
      * assert (Hv1 : v + 1 < 2 ^ (w + 1)) by lia.
        assert (Hv1_b : N.ltb (v + 1) (2 ^ (w + 1)) = true) by (apply N.ltb_lt; exact Hv1).
        assert (Hq1_b : N.ltb (v / 2 + 1) (2 ^ w) = true) by (apply N.ltb_lt; exact Hq1).
        unfold incLC in *. rewrite Hv1_b. rewrite Hq1_b in Hchain. cbn [fst snd] in *.
        split; [exact Hv1 |].
        rewrite (leftCounter_succ w (v + 1)), N_odd_mod.
        assert (Hm1 : (v + 1) mod 2 = 0) by lia.
        assert (Hd1 : (v + 1) / 2 = v / 2 + 1) by lia.
        rewrite Hm1, Hd1. cbn [N.eqb lcCell app]. exact Hchain.
      * assert (Hv1_b : N.ltb (v + 1) (2 ^ (w + 1)) = false) by (apply N.ltb_ge; lia).
        assert (Hq1_b : N.ltb (v / 2 + 1) (2 ^ w) = false) by (apply N.ltb_ge; lia).
        unfold incLC in *. rewrite Hv1_b. rewrite Hq1_b in Hchain. cbn [fst snd] in *.
        split; [apply N_pow2_pos |].
        replace (w + 1 + 1) with ((w + 1) + 1) by lia.
        rewrite (leftCounter_succ (w + 1) 0). change (N.odd 0) with false. change (0 / 2) with 0.
        cbn [lcCell app]. exact Hchain.
Qed.

(* 2. Single-block soundness and halting doorway *)
Definition blkIn (l r : list Sym) (b : Blk) (d : bool) (q : Q) : State462 :=
  if d then mkSt q (blkLo b) (blkHi b :: l) r
  else mkSt q (blkHi b) l (blkLo b :: r).

Definition blkOut (l r : list Sym) (d' : bool) (q' : Q) (b' : Blk) : State462 :=
  if d' then stepRF q' (blkLo b') (blkHi b' :: l) r
  else stepLF q' (blkHi b') l (blkLo b' :: r).

Lemma blkStep_sound : forall l r b d q d' q' b',
  blkStep b d q = Some (d', q', b') ->
  to_cfg (blkIn l r b d q) -[ tm ]->* to_cfg (blkOut l r d' q' b').
Proof.
  intros l r b d q d' q' b' H.
  destruct b, d, q; cbn in H; try discriminate;
    inversion H; subst; clear H; unfold blkIn, blkOut; cbn [blkHi blkLo];
    solve_steps.
Qed.

Lemma blkStep_door : forall l r b d q,
  blkStep b d q = None ->
  exists ch, to_cfg (blkIn l r b d q) -[ tm ]->* ch /\ halted tm ch.
Proof.
  intros l r b d q H.
  destruct b, d, q; cbn in H; try discriminate; unfold blkIn; cbn [blkHi blkLo];
    (eexists; split; [apply evstep_refl | apply step462_none_halted; reflexivity]) ||
    (eexists; split; [eapply evstep_step; [eapply step462_sound; reflexivity | apply evstep_refl] | apply step462_none_halted; reflexivity]).
Qed.

Lemma decodeBZ_eq_blkIn : forall lc ll cur rr d q,
  decodeBZ (lc, (ll, cur, rr, d, q)) =
  blkIn (encodeBlksRev ll ++ lcTape lc) (encodeBlks rr) cur d q.
Proof.
  intros lc ll cur rr [] q; reflexivity.
Qed.

Lemma abzBlockStep_sound : forall c,
  BZValid c ->
  (forall c', abzBlockStep c = Some c' ->
    BZValid c' /\ to_cfg (decodeBZ c) -[ tm ]->* to_cfg (decodeBZ c')) /\
  (abzBlockStep c = None ->
    exists ch, to_cfg (decodeBZ c) -[ tm ]->* ch /\ halted tm ch).
Proof.
  intros [lc [[[[ll cur] rr] d] q]] Hv.
  destruct (blkStep cur d q) as [[[d' q'] b']|] eqn:Hblk.
  - pose proof (blkStep_sound (encodeBlksRev ll ++ lcTape lc) (encodeBlks rr) cur d q d' q' b' Hblk) as Hbs.
    rewrite <- decodeBZ_eq_blkIn in Hbs.
    destruct d'.
    + split; [| intros Hnone; cbn [abzBlockStep] in Hnone; rewrite Hblk in Hnone; discriminate].
      intros c' Hc'. cbn [abzBlockStep] in Hc'. rewrite Hblk in Hc'.
      inversion Hc'; subst c'; clear Hc'.
      split; [exact Hv |].
      eapply evstep_trans; [exact Hbs |].
      destruct rr as [|bNext rr']; unfold blkOut, decodeBZ, decodeZipper, to_cfg; cbn.
      * rewrite <- const_unfold. apply evstep_refl.
      * apply evstep_refl.
    + destruct ll as [|bPrev ll'].
      * destruct lc as [[w v]|].
        -- destruct (N.eqb w 0) eqn:Hw0.
           ++ apply N.eqb_eq in Hw0. subst w.
              split; [| intros Hnone; cbn [abzBlockStep] in Hnone; rewrite Hblk in Hnone; discriminate].
              intros c' Hc'. cbn [abzBlockStep] in Hc'. rewrite Hblk in Hc'.
              inversion Hc'; subst c'; clear Hc'.
              split; [exact I | exact Hbs].
           ++ apply N.eqb_neq in Hw0.
              split; [| intros Hnone; cbn [abzBlockStep] in Hnone; rewrite Hblk in Hnone; rewrite (proj2 (N.eqb_neq w 0) Hw0) in Hnone; discriminate].
              intros c' Hc'. cbn [abzBlockStep] in Hc'. rewrite Hblk in Hc'.
              rewrite (proj2 (N.eqb_neq w 0) Hw0) in Hc'.
              inversion Hc'; subst c'; clear Hc'.
              cbn [BZValid fst] in Hv |- *.
              assert (Hv' : v / 2 < 2 ^ (w - 1)).
              { replace w with ((w - 1) + 1) in Hv by lia.
                rewrite N_pow2_succ in Hv. lia. }
              split; [exact Hv' |].
              eapply evstep_trans; [exact Hbs |].
              unfold blkOut, decodeBZ, decodeZipper, lcTape, to_cfg.
              cbn [fst snd encodeBlksRev app st_q st_hd st_l st_r].
              replace w with ((w - 1) + 1) by lia.
              rewrite leftCounter_succ, N_odd_mod.
              replace ((w - 1) + 1 - 1) with (w - 1) by lia.
              assert (Hcons : forall a l1 l2, l1 *> const S0 = l2 *> const S0 -> (a :: l1) *> const S0 = (a :: l2) *> const S0)
                by (intros a l1 l2 H; cbn; rewrite H; reflexivity).
              destruct b', (N.eqb (v mod 2) 1);
                cbn [lcCell stepLF st_q st_hd st_l st_r encodeBlksRev blkHi blkLo mkBlk app];
                (erewrite (Hcons _ (_ :: encodeBlks rr)); [apply evstep_refl | apply encodeBlks_realignOdd]).
        -- split; [| intros Hnone; cbn [abzBlockStep] in Hnone; rewrite Hblk in Hnone; discriminate].
           intros c' Hc'. cbn [abzBlockStep] in Hc'. rewrite Hblk in Hc'.
           inversion Hc'; subst c'; clear Hc'.
           split; [exact I |].
           eapply evstep_trans; [exact Hbs |].
           unfold blkOut, decodeBZ, decodeZipper, lcTape, to_cfg; cbn.
           rewrite <- const_unfold. apply evstep_refl.
      * split; [| intros Hnone; cbn [abzBlockStep] in Hnone; rewrite Hblk in Hnone; discriminate].
        intros c' Hc'. cbn [abzBlockStep] in Hc'. rewrite Hblk in Hc'.
        inversion Hc'; subst c'; clear Hc'.
        split; [exact Hv | exact Hbs].
  - split.
    + intros c' Hc'. cbn [abzBlockStep] in Hc'. rewrite Hblk in Hc'. discriminate.
    + intros _. rewrite decodeBZ_eq_blkIn.
      apply blkStep_door. exact Hblk.
Qed.

(* 3. advanceLC equivalence *)
Lemma advanceLC_eq_iter : forall w v b : N,
  v < 2 ^ w ->
  advanceLC w v b = N.iter b (fun p => incLC (fst p) (snd p)) (w, v) /\
  snd (advanceLC w v b) < 2 ^ fst (advanceLC w v b).
Proof.
  assert (Hwithin : forall b w v : N, v + b < 2 ^ w ->
    N.iter b (fun p => incLC (fst p) (snd p)) (w, v) = (w, v + b)).
  { intros b. induction b using N.peano_ind; intros w v H.
    - change (N.iter 0 _ (w, v)) with (w, v). f_equal. lia.
    - replace (N.succ b) with (b + 1) in * by lia.
      rewrite N.iter_add. change (N.iter 1 ?f ?x) with (f x).
      unfold incLC. cbn [fst snd].
      assert (H1 : N.ltb (v + 1) (2 ^ w) = true) by (apply N.ltb_lt; lia).
      rewrite H1, IHb by lia. f_equal. lia. }
  assert (Hoverflow : forall w v : N, v < 2 ^ w ->
    N.iter (2 ^ w - v) (fun p => incLC (fst p) (snd p)) (w, v) = (w + 1, 0)).
  { intros w v Hv.
    set (m := (2 ^ w - 1) - v).
    assert (Hm1 : 2 ^ w - v = 1 + m) by lia.
    rewrite Hm1, N.iter_add. change (N.iter 1 ?f ?x) with (f x).
    rewrite Hwithin by lia. unfold incLC. cbn [fst snd].
    assert (Hge : N.ltb (v + m + 1) (2 ^ w) = false) by (apply N.ltb_ge; lia).
    rewrite Hge. reflexivity. }
  assert (Haux : forall fuel w v b : N, v < 2 ^ w -> v + b < 2 ^ (w + fuel) ->
    advanceLCAux (fuel + 1) w v b = N.iter b (fun p => incLC (fst p) (snd p)) (w, v) /\
    snd (advanceLCAux (fuel + 1) w v b) < 2 ^ fst (advanceLCAux (fuel + 1) w v b)).
  { intros fuel. induction fuel using N.peano_ind; intros w v b Hv Hvb.
    - rewrite N.add_0_r in Hvb. rewrite advanceLCAux_succ.
      destruct (N.eqb b 0) eqn:Hb0.
      + apply N.eqb_eq in Hb0. subst b. split; [reflexivity | exact Hv].
      + assert (Hfit : N.ltb (v + b) (2 ^ w) = true) by (apply N.ltb_lt; exact Hvb).
        rewrite Hfit. split; [symmetry; apply Hwithin; exact Hvb | exact Hvb].
    - replace (N.succ fuel) with (fuel + 1) in * by lia.
      rewrite advanceLCAux_succ.
      destruct (N.eqb b 0) eqn:Hb0.
      + apply N.eqb_eq in Hb0. subst b. split; [reflexivity | exact Hv].
      + apply N.eqb_neq in Hb0.
        destruct (N.ltb (v + b) (2 ^ w)) eqn:Hfit.
        * apply N.ltb_lt in Hfit.
          split; [symmetry; apply Hwithin; exact Hfit | exact Hfit].
        * apply N.ltb_ge in Hfit.
          pose proof (N_pow2_pos (w + 1)) as H0.
          assert (Hb' : 0 + (b - (2 ^ w - v)) < 2 ^ ((w + 1) + fuel)).
          { replace ((w + 1) + fuel) with (w + (fuel + 1)) by lia. lia. }
          destruct (IHfuel (w + 1) 0 (b - (2 ^ w - v)) H0 Hb') as [Heq Hlt].
          split; [| exact Hlt].
          rewrite Heq, <- (Hoverflow w v Hv), <- N.iter_add.
          f_equal. lia. }
  intros w v b Hv.
  assert (Hvb : v + b < 2 ^ (w + (N.log2 b + 1))).
  { pose proof (N_lt_pow2_log2_succ b) as Hb.
    rewrite N_pow2_add. nia. }
  unfold advanceLC. replace (N.log2 b + 2) with ((N.log2 b + 1) + 1) by lia.
  apply Haux; [exact Hv | exact Hvb].
Qed.

(* 4. stepA strict monotonicity, locality, and iterModeA divide-and-conquer *)
Lemma mod_pow_of_split : forall len a hi lo : N, a <= len ->
  (2 ^ len * hi + lo) mod 2 ^ a = lo mod 2 ^ a.
Proof.
  intros len a hi lo Ha.
  replace len with (a + (len - a)) by lia.
  rewrite N_pow2_add, <- N.mul_assoc, N.add_comm, N.mul_comm, N.Div0.mod_add. reflexivity.
Qed.

Lemma div_pow_of_split : forall len a hi lo : N, a <= len ->
  (2 ^ len * hi + lo) / 2 ^ a = 2 ^ (len - a) * hi + lo / 2 ^ a.
Proof.
  intros len a hi lo Ha.
  replace len with (a + (len - a)) by lia.
  rewrite N_pow2_add, <- N.mul_assoc, N.add_comm, (N.mul_comm (2 ^ a)), N.div_add by (apply N_pow2_neq0).
  replace (a + (len - a) - a) with (len - a) by lia. lia.
Qed.

Lemma div_pow_mod_two_of_split : forall len a hi lo : N, a < len ->
  ((2 ^ len * hi + lo) / 2 ^ a) mod 2 = (lo / 2 ^ a) mod 2.
Proof.
  intros len a hi lo Ha. rewrite div_pow_of_split by lia.
  replace (len - a) with ((len - a - 1) + 1) by lia.
  rewrite N_pow2_succ, <- N.mul_assoc, N.add_comm, N.mul_comm, N.Div0.mod_add. reflexivity.
Qed.

Lemma div_pow_lt_of_lt : forall len a lo : N, a <= len -> lo < 2 ^ len ->
  lo / 2 ^ a < 2 ^ (len - a).
Proof.
  intros len a lo Ha Hlo. apply N.Div0.div_lt_upper_bound.
  rewrite <- N_pow2_add. replace (a + (len - a)) with len by lia. exact Hlo.
Qed.

Lemma hi_add_lt_pow_succ : forall len x lo' : N,
  x < 2 ^ (len + 1) -> lo' < 2 ^ len ->
  2 ^ len * (x / 2 ^ len) + lo' < 2 ^ (len + 1).
Proof.
  intros len x lo' Hx Hlo'.
  assert (Hhi : x / 2 ^ len < 2).
  { apply N.Div0.div_lt_upper_bound. rewrite N_pow2_succ' in Hx. exact Hx. }
  rewrite N_pow2_succ. nia.
Qed.

Lemma ctzFuel_add_pow : forall k f1 f2 q r : N,
  0 < r -> r < 2 ^ k -> k <= f1 -> k <= f2 ->
  ctzFuel f1 r = ctzFuel f2 (2 ^ k * q + r).
Proof.
  intros k. induction k using N.peano_ind; intros f1 f2 q r Hpos Hlt Hf1 Hf2.
  - change (2 ^ 0) with 1 in Hlt. lia.
  - replace (N.succ k) with (k + 1) in * by lia.
    replace f1 with ((f1 - 1) + 1) by lia.
    replace f2 with ((f2 - 1) + 1) by lia.
    rewrite ctzFuel_succ, ctzFuel_succ.
    assert (Hsp : 2 ^ (k + 1) * q + r = 2 * (2 ^ k * q) + r) by (rewrite N_pow2_succ; lia).
    assert (Hm : (2 ^ (k + 1) * q + r) mod 2 = r mod 2) by (rewrite Hsp, N_mul_add_mod_l by lia; reflexivity).
    assert (Hd : (2 ^ (k + 1) * q + r) / 2 = 2 ^ k * q + r / 2) by (rewrite Hsp, N_mul_add_div_l by lia; reflexivity).
    rewrite Hm, Hd.
    assert (Hr2 : r mod 2 = 0 \/ r mod 2 = 1) by (pose proof (N.mod_lt r 2 ltac:(lia)); lia).
    destruct Hr2 as [Hr | Hr]; rewrite Hr; cbn [N.eqb].
    + f_equal. rewrite N_pow2_succ in Hlt. apply IHk; lia.
    + reflexivity.
Qed.

Lemma ctoFuel_add_pow : forall k f1 f2 q r : N,
  ctoFuel f1 r < k -> k <= f1 -> k <= f2 ->
  ctoFuel f1 r = ctoFuel f2 (2 ^ k * q + r).
Proof.
  intros k. induction k using N.peano_ind; intros f1 f2 q r Hcto Hf1 Hf2.
  - lia.
  - replace (N.succ k) with (k + 1) in * by lia.
    replace f1 with ((f1 - 1) + 1) in * by lia.
    replace f2 with ((f2 - 1) + 1) by lia.
    rewrite ctoFuel_succ in Hcto |- *. rewrite ctoFuel_succ.
    assert (Hsp : 2 ^ (k + 1) * q + r = 2 * (2 ^ k * q) + r) by (rewrite N_pow2_succ; lia).
    assert (Hm : (2 ^ (k + 1) * q + r) mod 2 = r mod 2) by (rewrite Hsp, N_mul_add_mod_l by lia; reflexivity).
    assert (Hd : (2 ^ (k + 1) * q + r) / 2 = 2 ^ k * q + r / 2) by (rewrite Hsp, N_mul_add_div_l by lia; reflexivity).
    rewrite Hm, Hd.
    assert (Hr2 : r mod 2 = 0 \/ r mod 2 = 1) by (pose proof (N.mod_lt r 2 ltac:(lia)); lia).
    destruct Hr2 as [Hr | Hr]; rewrite Hr in Hcto |- *; cbn [N.eqb Pos.eqb] in Hcto |- *.
    + reflexivity.
    + f_equal. apply IHk; lia.
Qed.

Lemma stepA_strict : forall len x x' : N,
  x < 2 ^ len -> stepA len x = Some x' -> x < x' /\ x' < 2 ^ len.
Proof.
  intros len x x' _ H. unfold stepA in H.
  destruct (N.eqb (x mod 2) 0); [discriminate |].
  destruct (N.eqb (x mod 4) 3).
  - destruct (N.ltb (x + 6) (2 ^ len)) eqn:E; [|discriminate].
    apply N.ltb_lt in E. inversion H; subst; lia.
  - destruct (N.eqb (x mod 8) 5).
    + destruct ((N.leb 5 len && N.ltb (x + 22) (2 ^ len))%bool) eqn:E; [|discriminate].
      apply andb_true_iff in E. destruct E as [_ E]. apply N.ltb_lt in E.
      inversion H; subst; lia.
    + destruct (N.eqb (x mod 16) 1).
      * destruct (N.eqb (x / 8) 0); [discriminate |].
        set (a := ctzFuel len (x / 8)) in *.
        destruct (N.ltb (x + 2 ^ (a + 5) + 38) (2 ^ len)) eqn:E; [|discriminate].
        apply N.ltb_lt in E. inversion H; subst.
        pose proof (N_pow2_pos (a + 5)) as Hp. clear - E Hp. lia.
      * destruct (N.eqb ((x / 16) mod 2) 0).
        -- set (r := ctoFuel len (x / 32)) in *.
           destruct ((N.ltb (5 + r) len && N.ltb (x + 2 ^ (r + 7) + 102) (2 ^ len))%bool) eqn:E; [|discriminate].
           apply andb_true_iff in E. destruct E as [_ E]. apply N.ltb_lt in E.
           inversion H; subst. pose proof (N_pow2_pos (r + 7)) as Hp. clear - E Hp. lia.
        -- destruct (N.eqb (x / 32) 0); [discriminate |].
           set (m := ctzFuel len (x / 32)) in *.
           destruct (N.leb len (5 + m)); [discriminate |].
           destruct (N.eqb ((x / 2 ^ (6 + m)) mod 2) 1).
           ++ destruct (N.ltb (x + (2 ^ (m + 9) - 26)) (2 ^ len)) eqn:E; [|discriminate].
              apply N.ltb_lt in E. inversion H; subst.
              pose proof (N_pow2_le_mono 9 (m + 9) ltac:(lia)) as Hp.
              change (2 ^ 9) with 512 in Hp. clear - E Hp. lia.
           ++ set (r := ctoFuel len (x / 2 ^ (7 + m))) in *.
              destruct (N.ltb (x + 2 ^ (m + r + 9) + (2 ^ (m + 8) - 26)) (2 ^ len)) eqn:E; [|discriminate].
              apply N.ltb_lt in E. inversion H; subst.
              pose proof (N_pow2_pos (m + r + 9)) as Hp. clear - E Hp. lia.
Qed.

Lemma stepA_locality : forall len x lo' : N,
  x < 2 ^ (len + 1) -> stepA len (x mod 2 ^ len) = Some lo' ->
  stepA (len + 1) x = Some (2 ^ len * (x / 2 ^ len) + lo').
Proof.
  intros len x lo' Hx Hstep.
  set (lo := x mod 2 ^ len) in *.
  set (hi := x / 2 ^ len) in *.
  assert (Hlo_lt : lo < 2 ^ len) by (apply N.mod_lt, N_pow2_neq0).
  assert (Hx_eq : 2 ^ len * hi + lo = x) by (symmetry; apply N.div_mod, N_pow2_neq0).
  assert (Hhi_add : forall lo0, lo0 < 2 ^ len -> 2 ^ len * hi + lo0 < 2 ^ (len + 1))
    by (intros lo0 Hlo0; apply hi_add_lt_pow_succ; assumption).
  clearbody lo hi.
  unfold stepA in Hstep |- *.
  destruct (N.eqb (lo mod 2) 0) eqn:H2; [discriminate |]. apply N.eqb_neq in H2.
  destruct (N.eqb (lo mod 4) 3) eqn:H4.
  - apply N.eqb_eq in H4.
    destruct (N.ltb (lo + 6) (2 ^ len)) eqn:Hg; [|discriminate].
    apply N.ltb_lt in Hg. inversion Hstep; subst lo'; clear Hstep.
    assert (HLgt : 3 < len).
    { rewrite <- N_pow2_lt_iff. change (2 ^ 3) with 8. clear - H4 Hg. lia. }
    assert (Hx4 : x mod 4 = 3).
    { pose proof (mod_pow_of_split len 2 hi lo ltac:(clear - HLgt; lia)) as Hm.
      change (2 ^ 2) with 4 in Hm. rewrite Hx_eq in Hm. clear - Hm H4. lia. }
    assert (Hx2_b : N.eqb (x mod 2) 0 = false) by (apply N.eqb_neq; clear - Hx4; lia).
    assert (Hx4_b : N.eqb (x mod 4) 3 = true) by (apply N.eqb_eq; exact Hx4).
    assert (Hadd : x + 6 = 2 ^ len * hi + (lo + 6)) by (clear - Hx_eq; lia).
    assert (Hlt_b : N.ltb (x + 6) (2 ^ (len + 1)) = true).
    { apply N.ltb_lt. rewrite Hadd. apply Hhi_add; exact Hg. }
    rewrite Hx2_b, Hx4_b, Hlt_b, Hadd. reflexivity.
  - apply N.eqb_neq in H4.
    destruct (N.eqb (lo mod 8) 5) eqn:H8.
    + apply N.eqb_eq in H8.
      destruct ((N.leb 5 len && N.ltb (lo + 22) (2 ^ len))%bool) eqn:Hg; [|discriminate].
      apply andb_true_iff in Hg. destruct Hg as [HL5 Hg].
      apply N.leb_le in HL5. apply N.ltb_lt in Hg. inversion Hstep; subst lo'; clear Hstep.
      assert (Hx8 : x mod 8 = 5).
      { pose proof (mod_pow_of_split len 3 hi lo ltac:(clear - HL5; lia)) as Hm.
        change (2 ^ 3) with 8 in Hm. rewrite Hx_eq in Hm. clear - Hm H8. lia. }
      assert (Hx2_b : N.eqb (x mod 2) 0 = false) by (apply N.eqb_neq; clear - Hx8; lia).
      assert (Hx4_b : N.eqb (x mod 4) 3 = false) by (apply N.eqb_neq; clear - Hx8; lia).
      assert (Hx8_b : N.eqb (x mod 8) 5 = true) by (apply N.eqb_eq; exact Hx8).
      assert (Hadd : x + 22 = 2 ^ len * hi + (lo + 22)) by (clear - Hx_eq; lia).
      assert (HL5_b : N.leb 5 (len + 1) = true) by (apply N.leb_le; clear - HL5; lia).
      assert (Hlt_b : N.ltb (x + 22) (2 ^ (len + 1)) = true).
      { apply N.ltb_lt. rewrite Hadd. apply Hhi_add; exact Hg. }
      rewrite Hx2_b, Hx4_b, Hx8_b, HL5_b, Hlt_b, Hadd. reflexivity.
    + apply N.eqb_neq in H8.
      destruct (N.eqb (lo mod 16) 1) eqn:H16.
      * apply N.eqb_eq in H16.
        destruct (N.eqb (lo / 8) 0) eqn:Hdiv8; [discriminate |]. apply N.eqb_neq in Hdiv8.
        set (a := ctzFuel len (lo / 8)) in *.
        destruct (N.ltb (lo + 2 ^ (a + 5) + 38) (2 ^ len)) eqn:Hg; [|discriminate].
        apply N.ltb_lt in Hg. inversion Hstep; subst lo'; clear Hstep.
        assert (HLgt : 4 < len).
        { rewrite <- N_pow2_lt_iff. change (2 ^ 4) with 16. clear - Hg. lia. }
        assert (Hx16 : x mod 16 = 1).
        { pose proof (mod_pow_of_split len 4 hi lo ltac:(clear - HLgt; lia)) as Hm.
          change (2 ^ 4) with 16 in Hm. rewrite Hx_eq in Hm. clear - Hm H16. lia. }
        assert (Hxdiv8 : x / 8 = 2 ^ (len - 3) * hi + lo / 8).
        { pose proof (div_pow_of_split len 3 hi lo ltac:(clear - HLgt; lia)) as Hd.
          change (2 ^ 3) with 8 in Hd. rewrite Hx_eq in Hd. exact Hd. }
        assert (Hlo8_lt : lo / 8 < 2 ^ (len - 3)).
        { change 8 with (2 ^ 3). apply div_pow_lt_of_lt; [clear - HLgt; lia | exact Hlo_lt]. }
        assert (Hctz : ctzFuel (len + 1) (x / 8) = a).
        { rewrite Hxdiv8. unfold a. symmetry. apply ctzFuel_add_pow; clear - Hdiv8 Hlo8_lt HLgt; lia. }
        assert (Hx2_b : N.eqb (x mod 2) 0 = false) by (apply N.eqb_neq; clear - Hx16; lia).
        assert (Hx4_b : N.eqb (x mod 4) 3 = false) by (apply N.eqb_neq; clear - Hx16; lia).
        assert (Hx8_b : N.eqb (x mod 8) 5 = false) by (apply N.eqb_neq; clear - Hx16; lia).
        assert (Hx16_b : N.eqb (x mod 16) 1 = true) by (apply N.eqb_eq; exact Hx16).
        assert (Hxdiv8_b : N.eqb (x / 8) 0 = false) by (apply N.eqb_neq; clear - Hxdiv8 Hdiv8; lia).
        assert (Hadd : x + 2 ^ (a + 5) + 38 = 2 ^ len * hi + (lo + 2 ^ (a + 5) + 38)) by (clear - Hx_eq; lia).
        assert (Hlt_b : N.ltb (x + 2 ^ (a + 5) + 38) (2 ^ (len + 1)) = true).
        { apply N.ltb_lt. rewrite Hadd. apply Hhi_add; exact Hg. }
        rewrite Hx2_b, Hx4_b, Hx8_b, Hx16_b, Hxdiv8_b, Hctz, Hlt_b, Hadd. reflexivity.
      * apply N.eqb_neq in H16.
        destruct (N.eqb ((lo / 16) mod 2) 0) eqn:Hb4.
        -- apply N.eqb_eq in Hb4.
           set (r := ctoFuel len (lo / 32)) in *.
           destruct ((N.ltb (5 + r) len && N.ltb (lo + 2 ^ (r + 7) + 102) (2 ^ len))%bool) eqn:Hg; [|discriminate].
           apply andb_true_iff in Hg. destruct Hg as [H5r Hg].
           apply N.ltb_lt in H5r. apply N.ltb_lt in Hg. inversion Hstep; subst lo'; clear Hstep.
           assert (Hx32 : x mod 32 = lo mod 32).
           { pose proof (mod_pow_of_split len 5 hi lo ltac:(clear - H5r; lia)) as Hm.
             change (2 ^ 5) with 32 in Hm. rewrite Hx_eq in Hm. exact Hm. }
           assert (Hxdiv32 : x / 32 = 2 ^ (len - 5) * hi + lo / 32).
           { pose proof (div_pow_of_split len 5 hi lo ltac:(clear - H5r; lia)) as Hd.
             change (2 ^ 5) with 32 in Hd. rewrite Hx_eq in Hd. exact Hd. }
           assert (Hcto : ctoFuel (len + 1) (x / 32) = r).
           { rewrite Hxdiv32. unfold r. symmetry. apply ctoFuel_add_pow; clear - H5r; lia. }
           assert (Hx2_b : N.eqb (x mod 2) 0 = false) by (apply N.eqb_neq; clear - Hx32 H2; lia).
           assert (Hx4_b : N.eqb (x mod 4) 3 = false) by (apply N.eqb_neq; clear - Hx32 H4; lia).
           assert (Hx8_b : N.eqb (x mod 8) 5 = false) by (apply N.eqb_neq; clear - Hx32 H8; lia).
           assert (Hx16_b : N.eqb (x mod 16) 1 = false) by (apply N.eqb_neq; clear - Hx32 H16; lia).
           assert (Hxb4_b : N.eqb ((x / 16) mod 2) 0 = true) by (apply N.eqb_eq; clear - Hx32 Hb4; lia).
           assert (H5r_b : N.ltb (5 + r) (len + 1) = true) by (apply N.ltb_lt; clear - H5r; lia).
           assert (Hadd : x + 2 ^ (r + 7) + 102 = 2 ^ len * hi + (lo + 2 ^ (r + 7) + 102)) by (clear - Hx_eq; lia).
           assert (Hlt_b : N.ltb (x + 2 ^ (r + 7) + 102) (2 ^ (len + 1)) = true).
           { apply N.ltb_lt. rewrite Hadd. apply Hhi_add; exact Hg. }
           rewrite Hx2_b, Hx4_b, Hx8_b, Hx16_b, Hxb4_b, Hcto, H5r_b, Hlt_b, Hadd. reflexivity.
        -- apply N.eqb_neq in Hb4.
           destruct (N.eqb (lo / 32) 0) eqn:Hdiv32; [discriminate |]. apply N.eqb_neq in Hdiv32.
           set (m := ctzFuel len (lo / 32)) in *.
           destruct (N.leb len (5 + m)) eqn:Hm_le; [discriminate |]. apply N.leb_gt in Hm_le.
           assert (Hx32 : x mod 32 = lo mod 32).
           { pose proof (mod_pow_of_split len 5 hi lo ltac:(clear - Hm_le; lia)) as Hm.
             change (2 ^ 5) with 32 in Hm. rewrite Hx_eq in Hm. exact Hm. }
           assert (Hxdiv32 : x / 32 = 2 ^ (len - 5) * hi + lo / 32).
           { pose proof (div_pow_of_split len 5 hi lo ltac:(clear - Hm_le; lia)) as Hd.
             change (2 ^ 5) with 32 in Hd. rewrite Hx_eq in Hd. exact Hd. }
           assert (Hlo32_lt : lo / 32 < 2 ^ (len - 5)).
           { change 32 with (2 ^ 5). apply div_pow_lt_of_lt; [clear - Hm_le; lia | exact Hlo_lt]. }
           assert (Hctz : ctzFuel (len + 1) (x / 32) = m).
           { rewrite Hxdiv32. unfold m. symmetry. apply ctzFuel_add_pow; clear - Hdiv32 Hlo32_lt Hm_le; lia. }
           assert (Hx2_b : N.eqb (x mod 2) 0 = false) by (apply N.eqb_neq; clear - Hx32 H2; lia).
           assert (Hx4_b : N.eqb (x mod 4) 3 = false) by (apply N.eqb_neq; clear - Hx32 H4; lia).
           assert (Hx8_b : N.eqb (x mod 8) 5 = false) by (apply N.eqb_neq; clear - Hx32 H8; lia).
           assert (Hx16_b : N.eqb (x mod 16) 1 = false) by (apply N.eqb_neq; clear - Hx32 H16; lia).
           assert (Hxb4_b : N.eqb ((x / 16) mod 2) 0 = false) by (apply N.eqb_neq; clear - Hx32 Hb4; lia).
           assert (Hxdiv32_b : N.eqb (x / 32) 0 = false) by (apply N.eqb_neq; clear - Hxdiv32 Hdiv32; lia).
           assert (Hm_le_b : N.leb (len + 1) (5 + m) = false) by (apply N.leb_gt; clear - Hm_le; lia).
           rewrite Hx2_b, Hx4_b, Hx8_b, Hx16_b, Hxb4_b, Hxdiv32_b, Hctz, Hm_le_b.
           clear H2 H4 H8 H16 Hb4 Hdiv32 Hx32 Hxdiv32 Hlo32_lt Hctz Hx2_b Hx4_b Hx8_b Hx16_b Hxb4_b Hxdiv32_b Hm_le_b.
           destruct (N.eqb ((lo / 2 ^ (6 + m)) mod 2) 1) eqn:Hbit.
           ++ apply N.eqb_eq in Hbit.
              destruct (N.ltb (lo + (2 ^ (m + 9) - 26)) (2 ^ len)) eqn:Hg; [|discriminate].
              apply N.ltb_lt in Hg. inversion Hstep; subst lo'; clear Hstep.
              pose proof (N_pow2_le_mono 9 (m + 9) ltac:(clear; lia)) as Hpow9.
              change (2 ^ 9) with 512 in Hpow9.
              assert (HLgt : 6 + m < len).
              { rewrite <- N_pow2_lt_iff.
                assert (Heq : 2 ^ (m + 9) = 8 * 2 ^ (6 + m))
                  by (replace (m + 9) with (3 + (6 + m)) by lia; rewrite N_pow2_add; reflexivity).
                clear - Hg Hpow9 Heq. lia. }
              assert (Hxbit : (x / 2 ^ (6 + m)) mod 2 = 1).
              { pose proof (div_pow_mod_two_of_split len (6 + m) hi lo ltac:(clear - HLgt; lia)) as Hb.
                rewrite Hx_eq in Hb. clear - Hb Hbit. lia. }
              assert (Hxbit_b : N.eqb ((x / 2 ^ (6 + m)) mod 2) 1 = true) by (apply N.eqb_eq; exact Hxbit).
              assert (Hadd : x + (2 ^ (m + 9) - 26) = 2 ^ len * hi + (lo + (2 ^ (m + 9) - 26))) by (clear - Hx_eq; lia).
              assert (Hlt_b : N.ltb (x + (2 ^ (m + 9) - 26)) (2 ^ (len + 1)) = true).
              { apply N.ltb_lt. rewrite Hadd. apply Hhi_add; exact Hg. }
              rewrite Hxbit_b, Hlt_b, Hadd. reflexivity.
           ++ apply N.eqb_neq in Hbit.
              set (r := ctoFuel len (lo / 2 ^ (7 + m))) in *.
              destruct (N.ltb (lo + 2 ^ (m + r + 9) + (2 ^ (m + 8) - 26)) (2 ^ len)) eqn:Hg; [|discriminate].
              apply N.ltb_lt in Hg. inversion Hstep; subst lo'; clear Hstep.
              assert (HLgt : m + r + 9 < len) by (rewrite <- N_pow2_lt_iff; clear - Hg; lia).
              assert (Hxbit_b : N.eqb ((x / 2 ^ (6 + m)) mod 2) 1 = false).
              { apply N.eqb_neq. pose proof (div_pow_mod_two_of_split len (6 + m) hi lo ltac:(clear - HLgt; lia)) as Hb.
                rewrite Hx_eq in Hb. clear - Hb Hbit. lia. }
              assert (Hxdiv7 : x / 2 ^ (7 + m) = 2 ^ (len - (7 + m)) * hi + lo / 2 ^ (7 + m)).
              { pose proof (div_pow_of_split len (7 + m) hi lo ltac:(clear - HLgt; lia)) as Hd.
                rewrite Hx_eq in Hd. exact Hd. }
              assert (Hcto : ctoFuel (len + 1) (x / 2 ^ (7 + m)) = r).
              { rewrite Hxdiv7. unfold r. symmetry. apply ctoFuel_add_pow; clear - HLgt; lia. }
              assert (Hadd : x + 2 ^ (m + r + 9) + (2 ^ (m + 8) - 26) =
                             2 ^ len * hi + (lo + 2 ^ (m + r + 9) + (2 ^ (m + 8) - 26))) by (clear - Hx_eq; lia).
              assert (Hlt_b : N.ltb (x + 2 ^ (m + r + 9) + (2 ^ (m + 8) - 26)) (2 ^ (len + 1)) = true).
              { apply N.ltb_lt. rewrite Hadd. apply Hhi_add; exact Hg. }
              rewrite Hxbit_b, Hcto, Hlt_b, Hadd. reflexivity.
Qed.

Lemma iterModeAFuel_spec : forall len fuel x : N,
  x < 2 ^ len -> 2 ^ len - x <= fuel ->
  let r := iterModeAFuel fuel len x in
  iterOpt (stepA len) (snd r) (Some x) = Some (fst r) /\
  stepA len (fst r) = None /\ x <= fst r /\ fst r < 2 ^ len.
Proof.
  intros len fuel. induction fuel using N.peano_ind; intros x Hx Hfuel.
  - lia.
  - replace (N.succ fuel) with (fuel + 1) in * by lia.
    cbn zeta. rewrite iterModeAFuel_succ.
    destruct (stepA len x) as [x'|] eqn:Hst.
    + cbn [fst snd].
      destruct (stepA_strict len x x' Hx Hst) as [Hgt Hx'].
      destruct (IHfuel x' Hx' ltac:(lia)) as [Hiter [Hstop [Hle Hlt]]].
      repeat split;
        [rewrite iterOpt_succ_front; cbn [opt_bind]; rewrite Hst; exact Hiter | exact Hstop | lia | exact Hlt].
    + cbn [fst snd]. split; [reflexivity | split; [exact Hst | split; [lia | exact Hx]]].
Qed.

Lemma iterModeA_spec : forall len x : N,
  x < 2 ^ len ->
  let r := iterModeA len x in
  iterOpt (stepA len) (snd r) (Some x) = Some (fst r) /\
  stepA len (fst r) = None /\ x <= fst r /\ fst r < 2 ^ len.
Proof.
  intros len x Hx. unfold iterModeA. apply iterModeAFuel_spec; lia.
Qed.

Lemma iter_stop_unique : forall {X : Type} (f : X -> option X) (b1 b2 : N) (x y1 y2 : X),
  iterOpt f b1 (Some x) = Some y1 -> f y1 = None ->
  iterOpt f b2 (Some x) = Some y2 -> f y2 = None ->
  y1 = y2 /\ b1 = b2.
Proof.
  intros X f b1. induction b1 using N.peano_ind; intros b2 x y1 y2 H1 Hs1 H2 Hs2.
  - cbn in H1. inversion H1; subst y1; clear H1.
    destruct (N.eq_dec b2 0) as [-> | Hb2].
    + cbn in H2. inversion H2; subst; split; reflexivity.
    + replace b2 with ((b2 - 1) + 1) in H2 by lia.
      rewrite iterOpt_succ_front in H2. cbn [opt_bind] in H2.
      rewrite Hs1, iterOpt_none in H2. discriminate.
  - replace (N.succ b1) with (b1 + 1) in * by lia.
    rewrite iterOpt_succ_front in H1. cbn [opt_bind] in H1.
    destruct (f x) as [x'|] eqn:Hfx.
    + destruct (N.eq_dec b2 0) as [-> | Hb2].
      * cbn in H2. inversion H2; subst y2; clear H2. congruence.
      * replace b2 with ((b2 - 1) + 1) in H2 by lia.
        rewrite iterOpt_succ_front in H2. cbn [opt_bind] in H2. rewrite Hfx in H2.
        destruct (IHb1 (b2 - 1) x' y1 y2 H1 Hs1 H2 Hs2) as [Hy Hb].
        split; [exact Hy | lia].
    + rewrite iterOpt_none in H1. discriminate.
Qed.

Lemma iterModeA_eq_of_iter : forall len b x y : N,
  x < 2 ^ len ->
  iterOpt (stepA len) b (Some x) = Some y ->
  stepA len y = None ->
  iterModeA len x = (y, b).
Proof.
  intros len b x y Hx Hiter Hstop.
  destruct (iterModeA_spec len x Hx) as [Hiter' [Hstop' _]].
  destruct (iter_stop_unique (stepA len) (snd (iterModeA len x)) b x (fst (iterModeA len x)) y
              Hiter' Hstop' Hiter Hstop) as [Hy Hb].
  destruct (iterModeA len x); cbn in *; subst; reflexivity.
Qed.

Lemma iter_stepA_locality : forall b len x y : N,
  x < 2 ^ (len + 1) ->
  iterOpt (stepA len) b (Some (x mod 2 ^ len)) = Some y ->
  iterOpt (stepA (len + 1)) b (Some x) = Some (2 ^ len * (x / 2 ^ len) + y).
Proof.
  intros b. induction b using N.peano_ind; intros len x y Hx Hiter.
  - cbn in Hiter |- *. inversion Hiter; subst y; clear Hiter.
    f_equal. apply N.div_mod, N_pow2_neq0.
  - replace (N.succ b) with (b + 1) in * by lia.
    rewrite iterOpt_succ_front in Hiter |- *. cbn [opt_bind] in Hiter |- *.
    destruct (stepA len (x mod 2 ^ len)) as [lo'|] eqn:Hlo.
    + assert (Hlo_lt : lo' < 2 ^ len).
      { exact (proj2 (stepA_strict len (x mod 2 ^ len) lo' (N.mod_lt x (2 ^ len) (N_pow2_neq0 len)) Hlo)). }
      rewrite (stepA_locality len x lo' Hx Hlo).
      set (x' := 2 ^ len * (x / 2 ^ len) + lo').
      assert (Hx'_lt : x' < 2 ^ (len + 1)) by (apply hi_add_lt_pow_succ; assumption).
      assert (Hx'_mod : x' mod 2 ^ len = lo').
      { unfold x'. rewrite N.add_comm, N.mul_comm, N.Div0.mod_add, N.mod_small by exact Hlo_lt. reflexivity. }
      assert (Hx'_div : x' / 2 ^ len = x / 2 ^ len).
      { unfold x'. rewrite N.add_comm, N.mul_comm, N.div_add by (apply N_pow2_neq0).
        rewrite N.div_small by exact Hlo_lt. lia. }
      rewrite <- Hx'_div. apply IHb; [exact Hx'_lt | rewrite Hx'_mod; exact Hiter].
    + rewrite iterOpt_none in Hiter. discriminate.
Qed.

Lemma iterModeA_succ : forall len x : N,
  x < 2 ^ (len + 1) ->
  let rLo := iterModeA len (x mod 2 ^ len) in
  let xMid := 2 ^ len * (x / 2 ^ len) + fst rLo in
  iterModeA (len + 1) x =
    match stepA (len + 1) xMid with
    | None => (xMid, snd rLo)
    | Some x1 =>
      let r2 := iterModeA (len + 1) x1 in
      (fst r2, snd rLo + 1 + snd r2)
    end.
Proof.
  intros len x Hx. cbn zeta.
  set (rLo := iterModeA len (x mod 2 ^ len)).
  set (xMid := 2 ^ len * (x / 2 ^ len) + fst rLo).
  destruct (iterModeA_spec len (x mod 2 ^ len) (N.mod_lt x (2 ^ len) (N_pow2_neq0 len)))
    as [HLoIter [_ [_ HLoLt]]].
  fold rLo in HLoIter, HLoLt.
  pose proof (iter_stepA_locality (snd rLo) len x (fst rLo) Hx HLoIter) as HMidIter.
  fold xMid in HMidIter.
  assert (HMidLt : xMid < 2 ^ (len + 1)) by (apply hi_add_lt_pow_succ; assumption).
  destruct (stepA (len + 1) xMid) as [x1|] eqn:HMidStep.
  - assert (Hx1Lt : x1 < 2 ^ (len + 1)) by (exact (proj2 (stepA_strict (len + 1) xMid x1 HMidLt HMidStep))).
    destruct (iterModeA_spec (len + 1) x1 Hx1Lt) as [H2Iter [H2Stop _]].
    apply iterModeA_eq_of_iter; [exact Hx | | exact H2Stop].
    replace (snd rLo + 1 + snd (iterModeA (len + 1) x1)) with (snd (iterModeA (len + 1) x1) + (1 + snd rLo)) by lia.
    rewrite iterOpt_add, iterOpt_add, HMidIter, iterOpt_1, HMidStep. exact H2Iter.
  - apply iterModeA_eq_of_iter; [exact Hx | exact HMidIter | exact HMidStep].
Qed.

(* 5. Boundary absorption *)
Lemma absorbBC_sound : forall w v : N,
  v < 2 ^ w ->
  (forall R1 : list Blk,
    4 * v < 2 ^ (w + 2) /\
    to_cfg (decodeBZ (Some (w, v), ([], B1, B2 :: B3 :: B1 :: R1, false, E))) -[ tm ]->*
    to_cfg (decodeBZ (Some (w + 2, 4 * v), ([], B1, R1, false, E)))) /\
  (forall R2 : list Blk,
    2 * v < 2 ^ (w + 1) /\
    to_cfg (decodeBZ (Some (w, v), ([], B1, B2 :: B3 :: R2, false, E))) -[ tm ]->*
    to_cfg (decodeBZ (Some (w + 1, 2 * v), ([], B1, realignOdd S1 R2, false, E)))).
Proof.
  assert (HStep3 : forall l r,
    to_cfg (mkSt E S0 l (S1 :: S1 :: S0 :: r)) -[ tm ]->* to_cfg (mkSt E S0 (S0 :: S0 :: S0 :: l) r)).
  { intros l r. solve_steps. }
  assert (HLC_double : forall a b : N, S0 :: S0 :: S0 :: leftCounter a b = leftCounter (a + 1) (2 * b)).
  { intros a b. rewrite leftCounter_succ, N_odd_mod.
    assert (Hm : (2 * b) mod 2 = 0) by lia.
    assert (Hd : (2 * b) / 2 = b) by lia.
    rewrite Hm, Hd. reflexivity. }
  assert (HLC_quad : forall a b : N,
    S0 :: S0 :: S0 :: S0 :: S0 :: S0 :: leftCounter a b = leftCounter (a + 2) (4 * b)).
  { intros a b. replace (a + 2) with ((a + 1) + 1) by lia.
    replace (4 * b) with (2 * (2 * b)) by lia.
    rewrite <- HLC_double, <- HLC_double. reflexivity. }
  intros w v Hv.
  assert (Hv2 : 2 * v < 2 ^ (w + 1)) by (rewrite N_pow2_succ; lia).
  assert (Hv4 : 4 * v < 2 ^ (w + 2)) by (replace (w + 2) with ((w + 1) + 1) by lia; rewrite N_pow2_succ; lia).
  split.
  - intros R1. split; [exact Hv4 |].
    unfold decodeBZ, decodeZipper, lcTape; cbn [fst snd encodeBlksRev encodeBlks blkHi blkLo app].
    eapply evstep_trans; [apply HStep3 |].
    eapply evstep_trans; [apply HStep3 |].
    rewrite HLC_quad. apply evstep_refl.
  - intros R2. split; [exact Hv2 |].
    unfold decodeBZ, decodeZipper, lcTape; cbn [fst snd encodeBlksRev encodeBlks blkHi blkLo app].
    eapply evstep_trans; [apply HStep3 |].
    rewrite HLC_double.
    assert (Hev : forall c1 c2, c1 = c2 -> c1 -[ tm ]->* c2) by (intros c1 c2 ->; apply evstep_refl).
    apply Hev. unfold to_cfg; cbn [st_q st_hd st_l st_r]. f_equal. f_equal.
    change ((S1 :: S1 :: encodeBlks R2) *> const S0) with (Streams.Cons S1 ((S1 :: encodeBlks R2) *> const S0)).
    rewrite encodeBlks_realignOdd. reflexivity.
Qed.

(* 6. Bridge from normEpochStep and CanHalt to BusyCoq halts *)
Lemma decodeModeA_sound : forall R len x,
  decodeModeA R = Some (len, x) ->
  x < 2 ^ len /\ encodeModeA len x = R.
Proof.
  induction R as [|b bs IH]; intros len x H; cbn [decodeModeA] in H.
  - injection H as <- <-. split; [change (0 < 1); lia | reflexivity].
  - destruct b; try discriminate.
    + destruct (decodeModeA bs) as [[l0 x0]|] eqn:E; [|discriminate].
      cbn [opt_map fst snd] in H. injection H as <- <-.
      change (match x0 with 0 => 0 | N.pos q => N.pos q~0 end) with (2 * x0).
      destruct (IH l0 x0 eq_refl) as [Hx0 Henc].
      split; [rewrite N_pow2_succ; lia |].
      rewrite encodeModeA_succ.
      assert (Hm : (2 * x0) mod 2 = 0) by lia.
      assert (Hd : (2 * x0) / 2 = x0) by lia.
      rewrite Hm, Hd. cbn [N.eqb]. rewrite Henc. reflexivity.
    + destruct (decodeModeA bs) as [[l0 x0]|] eqn:E; [|discriminate].
      cbn [opt_map fst snd] in H. injection H as <- <-.
      change (match x0 with 0 => 0 | N.pos q => N.pos q~0 end) with (2 * x0).
      destruct (IH l0 x0 eq_refl) as [Hx0 Henc].
      split; [rewrite N_pow2_succ; lia |].
      rewrite encodeModeA_succ.
      assert (Hm : (2 * x0 + 1) mod 2 = 1) by lia.
      assert (Hd : (2 * x0 + 1) / 2 = x0) by lia.
      rewrite Hm, Hd. cbn [N.eqb Pos.eqb]. rewrite Henc. reflexivity.
Qed.

Lemma splitModeA_sound : forall R,
  snd (fst (splitModeA R)) < 2 ^ fst (fst (splitModeA R)) /\
  encodeModeA (fst (fst (splitModeA R))) (snd (fst (splitModeA R))) ++ snd (splitModeA R) = R.
Proof.
  induction R as [|b bs IH]; cbn [splitModeA].
  - cbn [fst snd]. split; [change (0 < 1); lia | reflexivity].
  - destruct (splitModeA bs) as [[l0 x0] rest] eqn:E; cbn [fst snd] in IH |- *.
    destruct b; cbn [fst snd] in *.
    + split; [change (0 < 1); lia | reflexivity].
    + split; [change (0 < 1); lia | reflexivity].
    + destruct IH as [Hx Henc].
      split; [rewrite N_pow2_succ; lia |].
      rewrite encodeModeA_succ.
      assert (Hm : (2 * x0) mod 2 = 0) by lia.
      assert (Hd : (2 * x0) / 2 = x0) by lia.
      rewrite Hm, Hd. cbn [N.eqb app]. rewrite Henc. reflexivity.
    + destruct IH as [Hx Henc].
      split; [rewrite N_pow2_succ; lia |].
      rewrite encodeModeA_succ.
      assert (Hm : (2 * x0 + 1) mod 2 = 1) by lia.
      assert (Hd : (2 * x0 + 1) / 2 = x0) by lia.
      rewrite Hm, Hd. cbn [N.eqb Pos.eqb app]. rewrite Henc. reflexivity.
Qed.

Lemma ZipStar_app_right : forall rest z z',
  ZipStar z z' ->
  match z, z' with
  | (ll, cur, rr, d, q), (ll', cur', rr', d', q') =>
    ZipStar (ll, cur, rr ++ rest, d, q) (ll', cur', rr' ++ rest, d', q')
  end.
Proof.
  intros rest z z' H. induction H.
  - destruct z as [[[[ll cur] rr] d] q]. apply zst_refl.
  - destruct z1 as [[[[l1 c1] r1] d1] q1].
    destruct z2 as [[[[l2 c2] r2] d2] q2].
    destruct z3 as [[[[l3 c3] r3] d3] q3].
    eapply zst_step; [| exact IHZipStar].
    inversion H; subst; cbn [app].
    + apply zs_moveR. assumption.
    + apply zs_moveL. assumption.
Qed.

Lemma rightBounce_evstep : forall w v blks blks',
  v < 2 ^ w ->
  RightBlockBounce blks blks' ->
  to_cfg (decodeBZ (Some (w, v), ([], B1, blks, false, E))) -[ tm ]->*
  to_cfg (decodeBZ (Some (w, v), ([], B1, blks', true, A))).
Proof.
  intros w v blks blks' Hv Hrb.
  assert (Hzip : forall z z', ZipStep z z' ->
    to_cfg (decodeBZ (Some (w, v), z)) -[ tm ]->* to_cfg (decodeBZ (Some (w, v), z'))).
  { intros z z' Hs.
    assert (Habz : abzBlockStep (Some (w, v), z) = Some (Some (w, v), z')).
    { destruct Hs; cbn [abzBlockStep]; rewrite H; reflexivity. }
    exact (proj2 (proj1 (abzBlockStep_sound (Some (w, v), z) Hv) _ Habz)). }
  assert (Hchain : forall z z', ZipStar z z' ->
    to_cfg (decodeBZ (Some (w, v), z)) -[ tm ]->* to_cfg (decodeBZ (Some (w, v), z'))).
  { intros z z' Hs. induction Hs; [apply evstep_refl | eapply evstep_trans; [apply Hzip; exact H | exact IHHs]]. }
  apply Hchain. exact Hrb.
Qed.

Lemma wallReflect_evstep : forall w v R,
  v < 2 ^ w ->
  BZValid (Some (incLC w v), ([], B1, R, false, E)) /\
  to_cfg (decodeBZ (Some (w, v), ([], B1, R, true, A))) -[ tm ]->*
  to_cfg (decodeBZ (Some (incLC w v), ([], B1, R, false, E))).
Proof.
  intros w v R Hv.
  destruct (leftCounter_reflect w v (S1 :: encodeBlks R) Hv) as [Hv' Hlc].
  destruct (incLC w v) as [w' v'] eqn:Hinc; cbn [fst snd] in Hv', Hlc.
  split; [exact Hv' |].
  unfold decodeBZ, decodeZipper, lcTape; cbn [fst snd encodeBlksRev blkHi blkLo app].
  eapply evstep_step; [eapply step462_sound; reflexivity | exact Hlc].
Qed.

Lemma abzStep_sound : forall c,
  BZValid c ->
  (forall c', abzStep c = Some c' ->
    BZValid c' /\ to_cfg (decodeBZ c) -[ tm ]->* to_cfg (decodeBZ c')) /\
  (abzStep c = None ->
    exists ch, to_cfg (decodeBZ c) -[ tm ]->* ch /\ halted tm ch).
Proof.
  intros c Hv.
  destruct c as [[[w v]|] [[[[[|b0 ll'] cur] rr] d] q]];
    try (apply abzBlockStep_sound; exact Hv).
  destruct cur, d, q; try (apply abzBlockStep_sound; exact Hv).
  - (* Some (w, v), ([], B1, rr, true, A) *)
    cbn [abzStep]. split; [| intros; discriminate].
    intros c' Hc'. inversion Hc'; subst c'; clear Hc'.
    apply wallReflect_evstep. exact Hv.
  - (* Some (w, v), ([], B1, rr, false, E) *)
    cbn [abzStep].
    destruct (decodeModeA rr) as [[len x]|] eqn:Hdec;
      [| apply abzBlockStep_sound; exact Hv].
    destruct (stepA len x) as [x'|] eqn:Hst;
      [| apply abzBlockStep_sound; exact Hv].
    split; [| intros; discriminate].
    intros c' Hc'. inversion Hc'; subst c'; clear Hc'.
    destruct (decodeModeA_sound rr len x Hdec) as [Hx Henc].
    destruct (modeA_arith_bounce len x x' Hx Hst) as [_ Hrb].
    rewrite Henc in Hrb.
    pose proof (rightBounce_evstep w v rr (encodeModeA len x') Hv Hrb) as H1.
    destruct (wallReflect_evstep w v (encodeModeA len x') Hv) as [Hv' H2].
    split; [exact Hv' | eapply evstep_trans; [exact H1 | exact H2]].
Qed.

Lemma modeASuffixStep_evstep : forall w v len x x' rest,
  v < 2 ^ w -> x < 2 ^ len -> stepA len x = Some x' ->
  x' < 2 ^ len /\
  snd (incLC w v) < 2 ^ fst (incLC w v) /\
  to_cfg (decodeBZ (Some (w, v), ([], B1, encodeModeA len x ++ rest, false, E))) -[ tm ]->*
  to_cfg (decodeBZ (Some (incLC w v), ([], B1, encodeModeA len x' ++ rest, false, E))).
Proof.
  intros w v len x x' rest Hv Hx Hst.
  destruct (modeA_arith_bounce len x x' Hx Hst) as [Hx' Hrb].
  pose proof (ZipStar_app_right rest _ _ Hrb) as Hrb'.
  pose proof (rightBounce_evstep w v _ _ Hv Hrb') as H1.
  destruct (wallReflect_evstep w v (encodeModeA len x' ++ rest) Hv) as [Hv' H2].
  destruct (incLC w v) as [w' v'] eqn:Hinc. cbn [BZValid fst snd] in Hv' |- *.
  repeat split; [exact Hx' | exact Hv' | eapply evstep_trans; [exact H1 | exact H2]].
Qed.

Lemma modeASuffixIter_evstep : forall k w v len x x' rest,
  v < 2 ^ w -> x < 2 ^ len ->
  iterOpt (stepA len) k (Some x) = Some x' ->
  to_cfg (decodeBZ (Some (w, v), ([], B1, encodeModeA len x ++ rest, false, E))) -[ tm ]->*
  to_cfg (decodeBZ (Some (N.iter k (fun p => incLC (fst p) (snd p)) (w, v)), ([], B1, encodeModeA len x' ++ rest, false, E))).
Proof.
  intros k. induction k using N.peano_ind; intros w v len x x' rest Hv Hx Hiter.
  - cbn in Hiter |- *. inversion Hiter; subst x'; apply evstep_refl.
  - replace (N.succ k) with (k + 1) in * by lia.
    rewrite iterOpt_succ_front in Hiter. cbn [opt_bind] in Hiter.
    destruct (stepA len x) as [x1|] eqn:Hst; [| rewrite iterOpt_none in Hiter; discriminate].
    destruct (modeASuffixStep_evstep w v len x x1 rest Hv Hx Hst) as [Hx1 [Hv1 H1]].
    rewrite N.iter_add.
    replace (N.iter 1 (fun p : N * N => incLC (fst p) (snd p)) (w, v)) with (incLC w v) by reflexivity.
    eapply evstep_trans; [exact H1 |].
    destruct (incLC w v) as [w1 v1] eqn:Hinc. cbn [fst snd] in Hv1.
    apply IHk; [exact Hv1 | exact Hx1 | exact Hiter].
Qed.

Lemma normEpochStep_sound : forall c,
  BZValid c ->
  (forall c', normEpochStep c = Some c' ->
    BZValid c' /\ to_cfg (decodeBZ c) -[ tm ]->* to_cfg (decodeBZ c')) /\
  (normEpochStep c = None ->
    exists ch, to_cfg (decodeBZ c) -[ tm ]->* ch /\ halted tm ch).
Proof.
  intros c Hv.
  destruct c as [[[w v]|] [[[[[|b0 ll'] cur] rr] d] q]];
    try (apply abzStep_sound; exact Hv).
  destruct cur, d, q; try (apply abzStep_sound; exact Hv).
  (* Some (w, v), ([], B1, rr, false, E) *)
  assert (HmodeA :
    let p := splitModeA rr in
    let r := iterModeA (fst (fst p)) (snd (fst p)) in
    let res :=
      if N.ltb 0 (snd r) then
        Some (Some (advanceLC w v (snd r)), ([], B1, encodeModeA (fst (fst p)) (fst r) ++ snd p, false, E))
      else abzStep (Some (w, v), ([], B1, rr, false, E)) in
    (forall c', res = Some c' ->
      BZValid c' /\ to_cfg (decodeBZ (Some (w, v), ([], B1, rr, false, E))) -[ tm ]->* to_cfg (decodeBZ c')) /\
    (res = None ->
      exists ch, to_cfg (decodeBZ (Some (w, v), ([], B1, rr, false, E))) -[ tm ]->* ch /\ halted tm ch)).
  { cbn zeta.
    destruct (N.ltb 0 (snd (iterModeA (fst (fst (splitModeA rr))) (snd (fst (splitModeA rr)))))) eqn:Hpos.
    - split; [| intros; discriminate].
      intros c' Hc'. inversion Hc'; subst c'; clear Hc'.
      destruct (splitModeA_sound rr) as [Hx HR].
      destruct (iterModeA_spec _ _ Hx) as [Hiter _].
      destruct (advanceLC_eq_iter w v (snd (iterModeA (fst (fst (splitModeA rr))) (snd (fst (splitModeA rr))))) Hv) as [Hadv Hv'].
      pose proof (modeASuffixIter_evstep _ w v _ _ _ (snd (splitModeA rr)) Hv Hx Hiter) as Hreach.
      rewrite HR, <- Hadv in Hreach.
      split; [destruct (advanceLC w v _); exact Hv' | exact Hreach].
    - apply abzStep_sound; exact Hv. }
  destruct rr as [|r0 [|r1 [|r2 rr3]]].
  - exact HmodeA.
  - destruct r0; exact HmodeA.
  - destruct r0, r1; try exact HmodeA.
    cbn [normEpochStep]. split; [| intros; discriminate].
    intros c' Hc'. inversion Hc'; subst c'; clear Hc'.
    exact (proj2 (absorbBC_sound w v Hv) []).
  - destruct r0, r1; try exact HmodeA.
    destruct r2.
    + cbn [normEpochStep]. split; [intros c' Hc'; inversion Hc'; subst c'; exact (proj2 (absorbBC_sound w v Hv) (B0 :: rr3)) | intros; discriminate].
    + cbn [normEpochStep]. split; [intros c' Hc'; inversion Hc'; subst c'; exact (proj1 (absorbBC_sound w v Hv) rr3) | intros; discriminate].
    + cbn [normEpochStep]. split; [intros c' Hc'; inversion Hc'; subst c'; exact (proj2 (absorbBC_sound w v Hv) (B2 :: rr3)) | intros; discriminate].
    + cbn [normEpochStep]. split; [intros c' Hc'; inversion Hc'; subst c'; exact (proj2 (absorbBC_sound w v Hv) (B3 :: rr3)) | intros; discriminate].
Qed.

Lemma bzStart58032_valid : BZValid bzStart58032.
Proof. cbn. lia. Qed.

Lemma canHalt_evstep_halted : forall n c,
  BZValid c ->
  iterOpt normEpochStep n (Some c) = None ->
  exists ch, to_cfg (decodeBZ c) -[ tm ]->* ch /\ halted tm ch.
Proof.
  intros n. induction n using N.peano_ind; intros c Hv Hn.
  - cbn in Hn. discriminate.
  - replace (N.succ n) with (n + 1) in Hn by lia.
    rewrite iterOpt_succ_front in Hn. cbn [opt_bind] in Hn.
    destruct (normEpochStep c) as [c'|] eqn:Hst.
    + destruct (proj1 (normEpochStep_sound c Hv) c' Hst) as [Hv' H1].
      destruct (IHn c' Hv' Hn) as [ch [H2 Hh]].
      exists ch. split; [eapply evstep_trans; [exact H1 | exact H2] | exact Hh].
    + exact (proj2 (normEpochStep_sound c Hv) Hst).
Qed.

Lemma evstep_to_multistep : forall c1 c2,
  c1 -[ tm ]->* c2 -> exists n, c1 -[ tm ]->> n / c2.
Proof.
  intros c1 c2 H. induction H.
  - exists 0%nat. apply multistep_0.
  - destruct IHevstep as [n Hn]. exists (S n). eapply multistep_S; [exact H | exact Hn].
Qed.

Theorem canHalt_to_halts : CanHalt bzStart58032 -> halts tm c0.
Proof.
  intros [n Hn].
  destruct (canHalt_evstep_halted n bzStart58032 bzStart58032_valid Hn) as [ch [Hreach Hh]].
  assert (Htot : c0 -[ tm ]->* ch) by (eapply evstep_trans; [exact prefix_reach | exact Hreach]).
  destruct (evstep_to_multistep c0 ch Htot) as [k Hk].
  exists k, ch. split; [exact Hk | exact Hh].
Qed.

Local Open Scope N_scope.

(* Part A unpacked DP data structures & algorithm *)
Inductive Tree462 (A : Type) : Type :=
  | TNil : Tree462 A
  | TNode : A -> Tree462 A -> Tree462 A -> Tree462 A.
Arguments TNil {A}.
Arguments TNode {A} _ _ _.

Record Entry := mkE { e_s : N; e_c : N; e_b : N }.
Definition sentE : Entry := mkE 1023 0 0.
Definition zeroE (s : N) : Entry := mkE s 0 0.

Definition addE (maskB : N) (e : Entry) (dc db : N) : Entry :=
  mkE (e_s e) (e_c e + dc) (N.land (e_b e + db) maskB).

Definition chkE (e : Entry) : Entry :=
  if N.ltb (e_c e) 2048 then e else sentE.

Definition decodeStop (K code : N) : N :=
  match code with
  | 0 => 1
  | 1 => 25
  | 2 => N.shiftl 1 (K - 3) + 25
  | 3 => N.shiftl 1 (K - 2) + 25
  | 4 => N.shiftl 1 (K - 1) + 25
  | 5 => N.shiftl 9 (K - 4) + 25
  | 6 => N.shiftl 5 (K - 3) + 25
  | 7 => N.shiftl 3 (K - 2) + 25
  | 8 => N.shiftl 3 (K - 3) + 25
  | 9 => N.shiftl 7 (K - 3) + 25
  | 10 => N.shiftl 1 (K - 1) + 1
  | 11 => N.shiftl 1 (K - 1) - 23
  | 12 => N.shiftl 1 K - 23
  | _ =>
    let off := code - 13 in
    let m := N.shiftr off 1 in
    if N.eqb (N.land off 1) 0 then
      (N.shiftl 1 (K - 1) - N.shiftl 3 (m + 5)) + 25
    else
      (N.shiftl 1 K - N.shiftl 3 (m + 5)) + 25
  end.

Definition decodeKey (K idx : N) : N :=
  match idx with
  | 0 => N.shiftl 1 (K - 4) - 1
  | 1 => N.shiftl 1 (K - 3) - 1
  | 2 => N.shiftl 1 (K - 2) - 1
  | 3 => N.shiftl 3 (K - 3) - 1
  | 4 => N.shiftl 1 (K - 1) - 1
  | 5 => N.shiftl 5 (K - 3) - 1
  | 6 => N.shiftl 3 (K - 2) - 1
  | 7 => N.shiftl 7 (K - 3) - 1
  | 8 => N.shiftl 1 K - 1
  | _ =>
    let off := idx - 9 in
    let j := 3 + N.shiftr off 1 in
    if N.eqb (N.land off 1) 0 then
      N.shiftl 5 j - 1
    else
      (N.shiftl 1 (K - 1) + N.shiftl 5 j) - 1
  end.

Definition stepAFastK (len lim x : N) : option N :=
  if N.eqb (N.land x 1) 0 then None
  else if N.eqb (N.land x 3) 3 then
    let nx := x + 6 in if N.ltb nx lim then Some nx else None
  else if N.eqb (N.land x 7) 5 then
    if N.leb 5 len then let nx := x + 22 in if N.ltb nx lim then Some nx else None else None
  else if N.eqb (N.land x 15) 1 then
    let q := N.shiftr x 3 in
    if N.eqb q 0 then None
    else let nx := x + N.shiftl 1 (minN len (ctz512 q) + 5) + 38 in
         if N.ltb nx lim then Some nx else None
  else if N.eqb (N.land (N.shiftr x 4) 1) 0 then
    let r := minN len (ctz512 (N.shiftr x 5 + 1)) in
    if N.ltb (5 + r) len then
      let nx := x + N.shiftl 1 (r + 7) + 102 in
      if N.ltb nx lim then Some nx else None
    else None
  else
    let q := N.shiftr x 5 in
    if N.eqb q 0 then None
    else
      let m := minN len (ctz512 q) in
      if N.leb len (5 + m) then None
      else
        let s6 := N.shiftr x (6 + m) in
        if N.eqb (N.land s6 1) 1 then
          let nx := x + (N.shiftl 1 (m + 9) - 26) in
          if N.ltb nx lim then Some nx else None
        else
          let r := minN len (ctz512 (N.shiftr s6 1 + 1)) in
          let nx := x + N.shiftl 1 (m + r + 9) + (N.shiftl 1 (m + 8) - 26) in
          if N.ltb nx lim then Some nx else None.

Record Head9 := mkH9 { h0:Entry; h1:Entry; h2:Entry; h3:Entry; h4:Entry; h5:Entry; h6:Entry; h7:Entry; h8:Entry }.
Definition Tbl := (Head9 * Tree462 (Entry * Entry))%type.

Definition getT (tbl : Tbl) (idx : N) : Entry :=
  match idx with
  | 0 => h0 (fst tbl) | 1 => h1 (fst tbl) | 2 => h2 (fst tbl) | 3 => h3 (fst tbl)
  | 4 => h4 (fst tbl) | 5 => h5 (fst tbl) | 6 => h6 (fst tbl) | 7 => h7 (fst tbl)
  | 8 => h8 (fst tbl)
  | _ =>
    let j := idx - 9 in
    let go (t : Tree462 (Entry * Entry)) (bit : N) : Tree462 (Entry * Entry) :=
      match t with TNil => TNil | TNode _ l r => if N.eqb (N.land j bit) 0 then l else r end in
    let t := go (go (go (go (go (go (go (go (go (snd tbl) 512) 256) 128) 64) 32) 16) 8) 4) 2 in
    match t with TNil => sentE | TNode v _ _ => if N.eqb (N.land j 1) 0 then fst v else snd v end
  end.

Fixpoint setT9Aux (d : nat) (k : N) (v : Entry * Entry) (bit : N) (t : Tree462 (Entry * Entry)) : Tree462 (Entry * Entry) :=
  match d with
  | O => TNode v TNil TNil
  | S d' =>
    let b' := N.shiftr bit 1 in
    let lr := match t with TNil => (TNil, TNil) | TNode _ l r => (l, r) end in
    if N.eqb (N.land k bit) 0 then TNode (sentE, sentE) (setT9Aux d' k v b' (fst lr)) (snd lr)
    else TNode (sentE, sentE) (fst lr) (setT9Aux d' k v b' (snd lr))
  end.

Definition setT9 (tr : Tree462 (Entry * Entry)) (k : N) (v : Entry * Entry) : Tree462 (Entry * Entry) :=
  setT9Aux 9 k v 256 tr.

Fixpoint tblFill (n : nat) (k : N) (l : list Entry) (tr : Tree462 (Entry * Entry)) : Tree462 (Entry * Entry) :=
  match n with
  | O => tr
  | S n' =>
    match l with
    | [] => tr
    | [a] => setT9 tr k (a, sentE)
    | a :: b :: l2 => tblFill n' (k + 1) l2 (setT9 tr k (a, b))
    end
  end.

Definition tblOfList (xs : list Entry) : Tbl :=
  let pop (l : list Entry) := match l with [] => (sentE, []) | a :: tl => (a, tl) end in
  let p0 := pop xs in let p1 := pop (snd p0) in let p2 := pop (snd p1) in
  let p3 := pop (snd p2) in let p4 := pop (snd p3) in let p5 := pop (snd p4) in
  let p6 := pop (snd p5) in let p7 := pop (snd p6) in let p8 := pop (snd p7) in
  (mkH9 (fst p0) (fst p1) (fst p2) (fst p3) (fst p4) (fst p5) (fst p6) (fst p7) (fst p8),
   tblFill 512 0 (snd p8) TNil).

Definition combB (maskB : N) (e2 : Entry) (w : Entry * Entry) : Entry * Entry :=
  let c2 := e_c e2 in
  let db := e_b e2 + 1 in
  let dc := 1 + N.div2 c2 in
  if N.even c2 then
    (addE maskB (fst w) dc db, addE maskB (snd w) dc db)
  else
    (addE maskB (snd w) dc db, addE maskB (fst w) (dc + 1) db).

Fixpoint walkRawAux (f : nat) (K maskB : N) (tK : Tbl) (s : N) : Entry * Entry :=
  match f with
  | O => (sentE, sentE)
  | S f' =>
    if N.leb 13 s then
      if N.even s then (zeroE (s - 1), zeroE s)
      else if N.eqb s 1023 then (sentE, sentE)
      else let e2 := getT tK (s + 1) in combB maskB e2 (walkRawAux f' K maskB tK (e_s e2))
    else match s with
    | 0 => (zeroE 0, zeroE 10)
    | 1 => (zeroE 1, zeroE 4)
    | 2 =>
      let e2 := getT tK 1 in
      let totHi := 1 + e_c e2 in
      let dc := 1 + N.div2 totHi in
      let db := e_b e2 + 1 in
      let w := walkRawAux f' K maskB tK (e_s e2) in
      let picked := if N.even totHi then fst w else snd w in
      (addE maskB picked dc db, zeroE 5)
    | 3 => (zeroE 2, zeroE 6)
    | 4 => (zeroE 3, zeroE 7)
    | 5 => let e2 := getT tK 0 in combB maskB e2 (walkRawAux f' K maskB tK (e_s e2))
    | 6 => let sb := 13 + N.shiftl (K - 8) 1 in (zeroE sb, zeroE (sb + 1))
    | 7 => (zeroE 8, zeroE 9)
    | 8 => let e2 := getT tK 3 in combB maskB e2 (walkRawAux f' K maskB tK (e_s e2))
    | 9 => let e2 := getT tK 7 in combB maskB e2 (walkRawAux f' K maskB tK (e_s e2))
    | 10 => let e2 := getT tK 10 in combB maskB e2 (walkRawAux f' K maskB tK (e_s e2))
    | 11 => let e2 := getT tK 12 in combB maskB e2 (walkRawAux f' K maskB tK (e_s e2))
    | _ => (zeroE 11, zeroE 12)
    end
  end.

Definition walkRaw (K maskB : N) (tK : Tbl) (s : N) : Entry * Entry := walkRawAux 16 K maskB tK s.

Record WCache := mkWC { wc2:Entry*Entry; wc5:Entry*Entry; wc8:Entry*Entry; wc9:Entry*Entry; wc10:Entry*Entry; wc11:Entry*Entry }.

Fixpoint walkFastAux (f : nat) (K maskB : N) (tK : Tbl) (wc : WCache) (s : N) : Entry * Entry :=
  match f with
  | O => (sentE, sentE)
  | S f' =>
    if N.leb 13 s then
      if N.even s then (zeroE (s - 1), zeroE s)
      else if N.eqb s 1023 then (sentE, sentE)
      else let e2 := getT tK (s + 1) in combB maskB e2 (walkFastAux f' K maskB tK wc (e_s e2))
    else match s with
    | 0 => (zeroE 0, zeroE 10) | 1 => (zeroE 1, zeroE 4) | 2 => wc2 wc
    | 3 => (zeroE 2, zeroE 6) | 4 => (zeroE 3, zeroE 7) | 5 => wc5 wc
    | 6 => let sb := 13 + N.shiftl (K - 8) 1 in (zeroE sb, zeroE (sb + 1))
    | 7 => (zeroE 8, zeroE 9) | 8 => wc8 wc | 9 => wc9 wc | 10 => wc10 wc | 11 => wc11 wc
    | _ => (zeroE 11, zeroE 12)
    end
  end.

Definition walkFast (K maskB : N) (tK : Tbl) (wc : WCache) (s : N) : Entry * Entry :=
  walkFastAux 16 K maskB tK wc s.

Definition evalEntry (K maskB : N) (tK : Tbl) (wc : WCache) (e : Entry) : Entry * Entry :=
  let s1 := e_s e in
  let c1 := e_c e in
  let b1 := e_b e in
  let dc := N.div2 c1 in
  if N.leb 14 s1 then
    if N.even s1 then
      if N.even c1 then (chkE (mkE (s1 - 1) dc b1), chkE (mkE s1 dc b1))
      else (chkE (mkE s1 dc b1), chkE (mkE (s1 - 1) (dc + 1) b1))
    else
      let w := walkFast K maskB tK wc s1 in
      if N.even c1 then (chkE (addE maskB (fst w) dc b1), chkE (addE maskB (snd w) dc b1))
      else (chkE (addE maskB (snd w) dc b1), chkE (addE maskB (fst w) (dc + 1) b1))
  else
    let w := walkFast K maskB tK wc s1 in
    if N.even c1 then (chkE (addE maskB (fst w) dc b1), chkE (addE maskB (snd w) dc b1))
    else (chkE (addE maskB (snd w) dc b1), chkE (addE maskB (fst w) (dc + 1) b1)).

Fixpoint mapT9Aux (d : nat) (evalFn : Entry -> Entry * Entry) (lastP : N) (eNew : Entry * Entry) (k half : N) (t : Tree462 (Entry * Entry)) : Tree462 (Entry * Entry) :=
  match d with
  | O =>
    if N.ltb k lastP then
      let pr := match t with TNil => (sentE, sentE) | TNode v _ _ => v end in
      TNode (evalFn (fst pr)) TNil TNil
    else if N.eqb k lastP then TNode eNew TNil TNil
    else TNil
  | S d' =>
    if N.leb k lastP then
      let half' := N.div2 half in
      let lr := match t with TNil => (TNil, TNil) | TNode _ l r => (l, r) end in
      let l' := mapT9Aux d' evalFn lastP eNew k half' (fst lr) in
      let r' := mapT9Aux d' evalFn lastP eNew (k + half) half' (snd lr) in
      match l', r' with
      | TNil, TNil => TNil
      | _, _ => TNode (sentE, sentE) l' r'
      end
    else TNil
  end.

Definition stepTbl (K maskB : N) (tK : Tbl) (wc : WCache) : Tbl :=
  let lastPair := K - 6 in
  let h := fst tK in
  let p0 := evalEntry K maskB tK wc (h1 h) in
  let p1 := evalEntry K maskB tK wc (h2 h) in
  let p2 := evalEntry K maskB tK wc (h4 h) in
  let p3 := evalEntry K maskB tK wc (h6 h) in
  let p4 := evalEntry K maskB tK wc (h8 h) in
  let eNew := evalEntry K maskB tK wc (h5 h) in
  (mkH9 (fst p0) (fst p1) (fst p2) (fst p3) (fst p4) (snd p1) (snd p2) (snd p3) (snd p4),
   mapT9Aux 9 (evalEntry K maskB tK wc) lastPair eNew 0 256 (snd tK)).

Record UpRec := mkUp { u_id:N; u_L:N; u_x0:N; u_Mj:N; u_k0:N; u_sc:N; u_c:N; u_bm:N }.
Record DownRec := mkDown { d_id:N; d_L:N; d_x0:N; d_Mj:N; d_cur:N; d_bm:N }.

Definition handoffOne (K : N) (u : UpRec) : DownRec :=
  if N.eqb (u_sc u) 1023 then mkDown (u_id u) (u_L u) (u_x0 u) (u_Mj u) (u_x0 u) 0
  else
    let lim := N.shiftl 1 (u_L u) in
    let maskM := N.shiftl 1 (u_Mj u) - 1 in
    let cur1 := N.shiftl (N.shiftr (u_x0 u) K + u_c u) K + decodeStop K (u_sc u) in
    if N.ltb cur1 lim then
      let bm1 := N.land (u_bm u) maskM in
      match stepAFastK (u_L u) lim cur1 with
      | None => mkDown (u_id u) (u_L u) (u_x0 u) (u_Mj u) cur1 bm1
      | Some nx => mkDown (u_id u) (u_L u) (u_x0 u) (u_Mj u) nx (N.land (bm1 + 1) maskM)
      end
    else mkDown (u_id u) (u_L u) (u_x0 u) (u_Mj u) (u_x0 u) 0.

Fixpoint splitLiftUps (K maskB : N) (wk : N -> Entry * Entry) (ups : list UpRec) : list DownRec * list UpRec :=
  match ups with
  | [] => ([], [])
  | u :: tl =>
    let ih := splitLiftUps K maskB wk tl in
    if N.eqb (u_k0 u) K then (handoffOne K u :: fst ih, snd ih)
    else
      let totHi := N.land (N.shiftr (u_x0 u) K) 1 + u_c u in
      let carry := N.div2 totHi in
      let w := wk (u_sc u) in
      let picked := if N.even totHi then fst w else snd w in
      (fst ih, mkUp (u_id u) (u_L u) (u_x0 u) (u_Mj u) (u_k0 u)
                    (e_s picked) (carry + e_c picked)
                    (N.land (u_bm u + e_b picked) maskB) :: snd ih)
  end.

Definition findKeyIdxFastP (K half powK r : N) : option N :=
  let r1 := r + 1 in
  let cand : N :=
    if N.ltb r1 half then
      let j := minN K (ctz512 r1) in
      let q := N.shiftr r1 j in
      if N.eqb q 1 then
        if N.eqb j (K - 4) then 0
        else if N.eqb j (K - 3) then 1
        else if N.eqb j (K - 2) then 2
        else 9999
      else if N.eqb q 3 then
        if N.eqb j (K - 3) then 3 else 9999
      else if N.eqb q 5 then
        if N.leb 3 j then if N.leb j (K - 4) then 9 + N.shiftl (j - 3) 1 else 9999 else 9999
      else 9999
    else if N.eqb r1 half then 4
    else if N.eqb r1 powK then 8
    else
      let r2 := r1 - half in
      let j := minN K (ctz512 r2) in
      let q := N.shiftr r2 j in
      if N.eqb q 1 then
        if N.eqb j (K - 3) then 5
        else if N.eqb j (K - 2) then 6
        else 9999
      else if N.eqb q 3 then
        if N.eqb j (K - 3) then 7 else 9999
      else if N.eqb q 5 then
        if N.leb 3 j then if N.leb j (K - 4) then 10 + N.shiftl (j - 3) 1 else 9999 else 9999
      else 9999 in
  if N.ltb cand (N.shiftl K 1 - 3) then
    if N.eqb (decodeKey K cand) r then Some cand else None
  else None.

Fixpoint stepDownLoop (f : nat) (K half powK maskK len Mj : N) (tK : Tbl) (cur bm : N) : N * N :=
  match f with
  | O => (cur, bm)
  | S f' =>
    if negb (N.eqb (N.land cur 7) 7) then (cur, bm)
    else match findKeyIdxFastP K half powK (N.land cur maskK) with
    | None => (cur, bm)
    | Some idx =>
      let e := getT tK idx in
      let s := e_s e in
      if N.eqb s 1023 then (cur, bm)
      else
        let lim := N.shiftl 1 len in
        let nxt := N.shiftl (N.shiftr cur K + e_c e) K + decodeStop K s in
        if N.ltb nxt lim then
          let maskM := N.shiftl 1 Mj - 1 in
          let bm1 := N.land (bm + e_b e) maskM in
          match stepAFastK len lim nxt with
          | None => (nxt, bm1)
          | Some nx => stepDownLoop f' K half powK maskK len Mj tK nx (N.land (bm1 + 1) maskM)
          end
        else (cur, bm)
    end
  end.

Definition stepDownOneK (K half powK maskK : N) (tK : Tbl) (d : DownRec) : DownRec :=
  if negb (N.eqb (N.land (d_cur d) 7) 7) then d
  else if N.ltb K (d_L d) then
    let res := stepDownLoop 20 K half powK maskK (d_L d) (d_Mj d) tK (d_cur d) (d_bm d) in
    mkDown (d_id d) (d_L d) (d_x0 d) (d_Mj d) (fst res) (snd res)
  else d.

Fixpoint ctzF (f : nat) (n : N) : N :=
  match f with
  | O => 0
  | S f' => if N.even n then 1 + ctzF f' (N.div2 n) else 0
  end.

Definition stepAMod9 (x : N) : option N :=
  if N.eqb (N.land x 1) 0 then None
  else if N.eqb (N.land x 3) 3 then Some (x + 6)
  else if N.eqb (N.land x 7) 5 then Some (x + 22)
  else if N.eqb (N.land x 15) 1 then
    let q := N.shiftr x 3 in
    if N.eqb q 0 then None
    else if N.ltb x 512 then let a := ctzF 6 q in Some (x + N.shiftl 1 (a + 5) + 38)
    else None
  else if N.eqb (N.land (N.shiftr x 4) 1) 0 then
    let r := ctzF 4 (N.shiftr x 5 + 1) in
    if N.ltb (5 + r) 9 then Some (x + N.shiftl 1 (r + 7) + 102) else None
  else
    let q := N.shiftr x 5 in
    if N.eqb q 0 then None
    else if N.ltb x 512 then
      let m := ctzF 4 q in
      if N.ltb (6 + m) 9 then
        let s6 := N.shiftr x (6 + m) in
        if N.eqb (N.land s6 1) 1 then Some (x + (N.shiftl 1 (m + 9) - 26))
        else
          let r := ctzF (N.to_nat (2 - m)) (N.shiftr s6 1 + 1) in
          if N.ltb (7 + m + r) 9 then Some (x + N.shiftl 1 (m + r + 9) + (N.shiftl 1 (m + 8) - 26))
          else None
      else None
    else None.

Fixpoint findStop9Aux (n : nat) (r : N) : option N :=
  match n with
  | O => None
  | S s => if N.eqb (decodeStop 9 (N.of_nat s)) r then Some (N.of_nat s) else findStop9Aux s r
  end.
Definition findStop9 (r : N) : option N := findStop9Aux 15 r.

Fixpoint iterBase9Aux (f : nat) (r c b : N) : Entry :=
  match f with
  | O => sentE
  | S f' =>
    match findStop9 r with
    | Some s => mkE s c b
    | None =>
      match stepAMod9 r with
      | None => sentE
      | Some nx => iterBase9Aux f' (N.land nx 511) (c + N.shiftr nx 9) (b + 1)
      end
    end
  end.
Definition iterBase9 (r0 : N) : Entry := iterBase9Aux 200 r0 0 0.

Fixpoint mkBase9List (n : nat) (idx : N) : list Entry :=
  match n with
  | O => []
  | S n' =>
    let t := iterBase9 (decodeKey 9 idx) in
    chkE t :: mkBase9List n' (idx + 1)
  end.
Definition base9Tbl : Tbl := tblOfList (mkBase9List 15 0).

Definition Jump := (N * N * N * N * N * N)%type.

Fixpoint initUps9Aux (js : list Jump) (uid : N) : bool * list UpRec :=
  match js with
  | [] => (true, [])
  | (len, x0, Mj, x', bmE, k0) :: tl =>
    let r := initUps9Aux tl (uid + 1) in
    if N.leb 9 k0 then
      let ok := (N.leb len 400 && N.ltb x0 (N.shiftl 1 len) && N.leb k0 len && N.leb Mj 140)%bool in
      let t := iterBase9 (N.land x0 511) in
      ((ok && fst r)%bool, mkUp uid len x0 Mj k0 (e_s t) (e_c t) (e_b t) :: snd r)
    else r
  end.
Definition initUps9 (js : list Jump) : bool * list UpRec := initUps9Aux js 0.

Fixpoint finishSmallAux (f : nat) (len lim maskM cur bm : N) : N * N :=
  match f with
  | O => (cur, bm)
  | S f' =>
    match stepAFastK len lim cur with
    | None => (cur, bm)
    | Some nx => finishSmallAux f' len lim maskM nx (N.land (bm + 1) maskM)
    end
  end.
Definition finishSmall (len Mj cur bm : N) : N * N :=
  finishSmallAux 200 len (N.shiftl 1 len) (N.shiftl 1 Mj - 1) cur bm.

Definition checkOneJump (len x0 Mj x' bmE cur0 bm0 : N) : bool :=
  let fin := finishSmall len Mj cur0 bm0 in
  (N.leb len 400 && N.ltb x0 x' && N.eqb (fst fin) x' &&
   N.eqb (N.land (snd fin) (N.shiftl 1 Mj - 1)) bmE &&
   N.ltb bmE (N.shiftl 1 Mj) &&
   match stepAFastK len (N.shiftl 1 len) x' with None => true | Some _ => false end &&
   (if N.eqb Mj 140 then N.leb len 141 else true))%bool.

Fixpoint findMatchDown (len x0 Mj x' bmE : N) (ds : list DownRec) : bool :=
  match ds with
  | [] => false
  | d :: tl =>
    if N.eqb (d_L d) len then
      if N.eqb (d_x0 d) x0 then
        if N.eqb (d_Mj d) Mj then
          if checkOneJump len x0 Mj x' bmE (d_cur d) (d_bm d) then true
          else findMatchDown len x0 Mj x' bmE tl
        else findMatchDown len x0 Mj x' bmE tl
      else findMatchDown len x0 Mj x' bmE tl
    else findMatchDown len x0 Mj x' bmE tl
  end.

Fixpoint verifyAll (downs9 : list DownRec) (jumps : list Jump) : bool :=
  match jumps with
  | [] => true
  | (len, x0, Mj, x', bmE, k0) :: tl =>
    let ok :=
      if N.ltb k0 9 then (N.ltb x0 (N.shiftl 1 len) && checkOneJump len x0 Mj x' bmE x0 0)%bool
      else findMatchDown len x0 Mj x' bmE downs9 in
    (ok && verifyAll downs9 tl)%bool
  end.

Fixpoint mapTree {A B : Type} (f : A -> B) (t : Tree462 A) : Tree462 B :=
  match t with
  | TNil => TNil
  | TNode v l r => TNode (f v) (mapTree f l) (mapTree f r)
  end.

Definition maskEntry (maskB' : N) (e : Entry) : Entry :=
  mkE (e_s e) (e_c e) (N.land (e_b e) maskB').

Definition maskTbl (maskB' : N) (tK : Tbl) : Tbl :=
  let h := fst tK in
  (mkH9 (maskEntry maskB' (h0 h)) (maskEntry maskB' (h1 h)) (maskEntry maskB' (h2 h))
        (maskEntry maskB' (h3 h)) (maskEntry maskB' (h4 h)) (maskEntry maskB' (h5 h))
        (maskEntry maskB' (h6 h)) (maskEntry maskB' (h7 h)) (maskEntry maskB' (h8 h)),
   mapTree (fun p => (maskEntry maskB' (fst p), maskEntry maskB' (snd p))) (snd tK)).

Definition maskUp (maskB' : N) (u : UpRec) : UpRec :=
  mkUp (u_id u) (u_L u) (u_x0 u) (u_Mj u) (u_k0 u) (u_sc u) (u_c u) (N.land (u_bm u) maskB').

Fixpoint checkUpsM (M' : N) (ups : list UpRec) : bool :=
  match ups with
  | [] => true
  | u :: tl => (N.leb (u_Mj u) M' && checkUpsM M' tl)%bool
  end.

Fixpoint upDownChunkRun (steps : nat) (maskB K : N) (tK : Tbl) (upsK : list UpRec)
    (cont : N -> Tbl -> list UpRec -> bool * list DownRec) : bool * list DownRec :=
  match steps with
  | O => cont K tK upsK
  | S steps' =>
    let wc := mkWC (walkRaw K maskB tK 2) (walkRaw K maskB tK 5) (walkRaw K maskB tK 8)
                   (walkRaw K maskB tK 9) (walkRaw K maskB tK 10) (walkRaw K maskB tK 11) in
    let wk := walkFast K maskB tK wc in
    let sp := splitLiftUps K maskB wk upsK in
    let tNext := stepTbl K maskB tK wc in
    let r := upDownChunkRun steps' maskB (K + 1) tNext (snd sp) cont in
    (fst r, let half := N.shiftl 1 (K - 1) in let powK := N.double half in List.map (stepDownOneK K half powK (powK - 1) tK) (fst sp ++ snd r))
  end.

Fixpoint upDownEndMAux (steps : nat) (maskB K : N) (tK : Tbl) (upsK : list UpRec) : list DownRec :=
  match steps with
  | O => let half := N.shiftl 1 (K - 1) in let powK := N.double half in List.map (stepDownOneK K half powK (powK - 1) tK) (List.map (handoffOne K) upsK)
  | S steps' =>
    let wc := mkWC (walkRaw K maskB tK 2) (walkRaw K maskB tK 5) (walkRaw K maskB tK 8)
                   (walkRaw K maskB tK 9) (walkRaw K maskB tK 10) (walkRaw K maskB tK 11) in
    let wk := walkFast K maskB tK wc in
    let sp := splitLiftUps K maskB wk upsK in
    let tNext := stepTbl K maskB tK wc in
    let downsAfter := upDownEndMAux steps' maskB (K + 1) tNext (snd sp) in
    let half := N.shiftl 1 (K - 1) in let powK := N.double half in List.map (stepDownOneK K half powK (powK - 1) tK) (fst sp ++ downsAfter)
  end.

Definition shrinkCont (M' : N) (cont : N -> Tbl -> list UpRec -> bool * list DownRec)
    (K : N) (tK : Tbl) (upsK : list UpRec) : bool * list DownRec :=
  if checkUpsM M' upsK then
    let maskB' := N.shiftl 1 M' - 1 in
    cont K (maskTbl maskB' tK) (List.map (maskUp maskB') upsK)
  else (false, []).

Definition checkPartA (js : list Jump) : bool :=
  let init := initUps9 js in
  let c5 (K : N) (tK : Tbl) (upsK : list UpRec) :=
    (true, upDownEndMAux 40 (N.shiftl 1 16 - 1) K tK upsK) in
  let c4 := shrinkCont 42 (fun K tK upsK => upDownChunkRun 45 (N.shiftl 1 42 - 1) K tK upsK (shrinkCont 16 c5)) in
  let c3 := shrinkCont 75 (fun K tK upsK => upDownChunkRun 60 (N.shiftl 1 75 - 1) K tK upsK c4) in
  let c2 := shrinkCont 118 (fun K tK upsK => upDownChunkRun 86 (N.shiftl 1 118 - 1) K tK upsK c3) in
  let r := upDownChunkRun 125 (N.shiftl 1 140 - 1) 9 base9Tbl (snd init) c2 in
  (fst init && fst r && verifyAll (snd r) js)%bool.

(* Part A Specifications *)
Definition ReachA (len x x' b : N) : Prop :=
  iterOpt (stepA len) b (Some x) = Some x'.

Definition JumpValidA (j : Jump) : Prop :=
  let '(len, x, M, x', bm, _) := j in
  len <= 400 /\ x' < 2 ^ len /\
  exists b, iterModeA len x = (x', b) /\ 0 < b /\
    (if N.eqb M 140 then b = bm /\ b < 2 ^ 140 else b mod 2 ^ M = bm).

Definition JumpValidB (j : Jump) : Prop :=
  let '(len, x, M, x', bm, _) := j in
  len <= 400 /\
  fst (iterModeA len x) = x' /\
  0 < snd (iterModeA len x) /\
  snd (iterModeA len x) mod 2 ^ M = bm /\
  (M = 140 -> snd (iterModeA len x) = bm /\ bm < 2 ^ 140).

Definition JumpsValidB (js : list Jump) : Prop :=
  forall j, In j js -> JumpValidB j.

Definition ModReach (K x y b : N) : Prop :=
  forall len, K <= len -> forall h, h * 2 ^ K + y < 2 ^ len ->
    ReachA len (h * 2 ^ K + x) (h * 2 ^ K + y) b.

Definition ValidStop (K s : N) : Prop := s <= 2 * K - 4.

Definition EntryOK (K M r : N) (e : Entry) : Prop :=
  e_s e <> 1023 ->
  ValidStop K (e_s e) /\
  exists bFull,
    ModReach K r (e_c e * 2 ^ K + decodeStop K (e_s e)) bFull /\
    bFull mod 2 ^ M = e_b e mod 2 ^ M.

Definition TblSpec (K M : N) (tbl : Tbl) : Prop :=
  forall idx, idx < 2 * K - 3 -> EntryOK K M (decodeKey K idx) (getT tbl idx).

Definition UpOK (K M : N) (u : UpRec) : Prop :=
  u_L u <= 400 /\ u_x0 u < 2 ^ (u_L u) /\ K <= u_k0 u /\ u_k0 u <= u_L u /\ u_Mj u <= M /\
  (u_sc u <> 1023 ->
    ValidStop K (u_sc u) /\
    exists b,
      ModReach K (u_x0 u mod 2 ^ K) (u_c u * 2 ^ K + decodeStop K (u_sc u)) b /\
      b mod 2 ^ M = u_bm u mod 2 ^ M).

Definition DownOK (M : N) (d : DownRec) : Prop :=
  d_L d <= 400 /\ d_Mj d <= M /\ d_cur d < 2 ^ (d_L d) /\
  exists b,
    ReachA (d_L d) (d_x0 d) (d_cur d) b /\
    b mod 2 ^ (d_Mj d) = d_bm d mod 2 ^ (d_Mj d).

Definition stepAMod (K x : N) : option N :=
  if N.eqb (x mod 2) 0 then None
  else if N.eqb (x mod 4) 3 then Some (x + 6)
  else if N.eqb (x mod 8) 5 then if N.leb 5 K then Some (x + 22) else None
  else if N.eqb (x mod 16) 1 then
    if N.eqb (x / 8) 0 then None
    else if N.ltb x (2 ^ K) then
      let a := ctzFuel (K - 3) (x / 8) in
      Some (x + 2 ^ (a + 5) + 38)
    else None
  else if N.eqb ((x / 16) mod 2) 0 then
    let r := ctoFuel (K - 5) (x / 32) in
    if N.ltb (5 + r) K then Some (x + 2 ^ (r + 7) + 102) else None
  else
    if N.eqb (x / 32) 0 then None
    else if N.ltb x (2 ^ K) then
      let m := ctzFuel (K - 5) (x / 32) in
      if N.ltb (6 + m) K then
        if N.eqb ((x / 2 ^ (6 + m)) mod 2) 1 then Some (x + (2 ^ (m + 9) - 26))
        else
          let r := ctoFuel (K - 7 - m) (x / 2 ^ (7 + m)) in
          if N.ltb (7 + m + r) K then Some (x + 2 ^ (m + r + 9) + (2 ^ (m + 8) - 26))
          else None
      else None
    else None.

(* Basic ReachA / ModReach / JumpValid lemmas *)
Lemma ReachA_refl : forall len x, ReachA len x x 0.
Proof. intros len x. reflexivity. Qed.

Lemma ReachA_step : forall len x x', stepA len x = Some x' -> ReachA len x x' 1.
Proof. intros len x x' H. unfold ReachA. rewrite iterOpt_1. exact H. Qed.

Lemma ReachA_trans : forall len x y z b1 b2,
  ReachA len x y b1 -> ReachA len y z b2 -> ReachA len x z (b1 + b2).
Proof.
  intros len x y z b1 b2 H1 H2. unfold ReachA in *.
  rewrite N.add_comm, iterOpt_add, H1. exact H2.
Qed.

Lemma stepA_ge_add2 : forall len x x', stepA len x = Some x' -> x + 2 <= x' /\ x' < 2 ^ len.
Proof.
  intros len x x' H. unfold stepA in H.
  destruct (N.eqb (x mod 2) 0); [discriminate |].
  destruct (N.eqb (x mod 4) 3).
  - destruct (N.ltb (x + 6) (2 ^ len)) eqn:E; [|discriminate].
    apply N.ltb_lt in E. injection H as <-. lia.
  - destruct (N.eqb (x mod 8) 5).
    + destruct ((N.leb 5 len && N.ltb (x + 22) (2 ^ len))%bool) eqn:E; [|discriminate].
      apply andb_true_iff in E. destruct E as [_ E]. apply N.ltb_lt in E.
      injection H as <-. lia.
    + destruct (N.eqb (x mod 16) 1).
      * destruct (N.eqb (x / 8) 0); [discriminate |].
        set (a := ctzFuel len (x / 8)) in *.
        destruct (N.ltb (x + 2 ^ (a + 5) + 38) (2 ^ len)) eqn:E; [|discriminate].
        apply N.ltb_lt in E. injection H as <-. clear - E. lia.
      * destruct (N.eqb ((x / 16) mod 2) 0).
        -- set (r := ctoFuel len (x / 32)) in *.
           destruct ((N.ltb (5 + r) len && N.ltb (x + 2 ^ (r + 7) + 102) (2 ^ len))%bool) eqn:E; [|discriminate].
           apply andb_true_iff in E. destruct E as [_ E]. apply N.ltb_lt in E.
           injection H as <-. clear - E. lia.
        -- destruct (N.eqb (x / 32) 0); [discriminate |].
           set (m := ctzFuel len (x / 32)) in *.
           destruct (N.leb len (5 + m)); [discriminate |].
           destruct (N.eqb ((x / 2 ^ (6 + m)) mod 2) 1).
           ++ destruct (N.ltb (x + (2 ^ (m + 9) - 26)) (2 ^ len)) eqn:E; [|discriminate].
              apply N.ltb_lt in E. injection H as <-.
              pose proof (N_pow2_le_mono 9 (m + 9) ltac:(clear; lia)) as Hp.
              change (2 ^ 9) with 512 in Hp. clear - E Hp. lia.
           ++ set (r := ctoFuel len (x / 2 ^ (7 + m))) in *.
              destruct (N.ltb (x + 2 ^ (m + r + 9) + (2 ^ (m + 8) - 26)) (2 ^ len)) eqn:E; [|discriminate].
              apply N.ltb_lt in E. injection H as <-.
              pose proof (N_pow2_le_mono 9 (m + r + 9) ltac:(clear; lia)) as Hp.
              change (2 ^ 9) with 512 in Hp. clear - E Hp. lia.
Qed.

Lemma ReachA_ge_2b : forall b len x x',
  ReachA len x x' b -> x + 2 * b <= x'.
Proof.
  intros b. induction b using N.peano_ind; intros len x x' H.
  - unfold ReachA in H. cbn in H. injection H as ->. lia.
  - replace (N.succ b) with (b + 1) in * by lia.
    unfold ReachA in H. rewrite iterOpt_succ_front in H. cbn [opt_bind] in H.
    destruct (stepA len x) as [x1|] eqn:Hs; [| rewrite iterOpt_none in H; discriminate].
    destruct (stepA_ge_add2 len x x1 Hs) as [H2 _].
    pose proof (IHb len x1 x' H) as Hih. lia.
Qed.

Lemma jumpValidA_of_reach : forall len x M x' bm k0 b,
  len <= 400 -> x < 2 ^ len -> x < x' -> x' < 2 ^ len ->
  bm < 2 ^ M ->
  ReachA len x x' b ->
  stepA len x' = None ->
  b mod 2 ^ M = bm ->
  (M = 140 -> len <= 141) ->
  JumpValidA (len, x, M, x', bm, k0).
Proof.
  intros len x M x' bm k0 b HL Hx Hlt Hx' Hbm Hreach Hstop Hmod HM140.
  cbn [JumpValidA].
  repeat split; [exact HL | exact Hx' |].
  exists b.
  assert (Hiter : iterModeA len x = (x', b)) by (apply iterModeA_eq_of_iter; assumption).
  assert (Hbpos : 0 < b).
  { destruct (N.eq_dec b 0) as [-> | Hne]; [| lia].
    unfold ReachA in Hreach. cbn in Hreach. injection Hreach as ->. lia. }
  repeat split; [exact Hiter | exact Hbpos |].
  destruct (N.eqb M 140) eqn:EM.
  - apply N.eqb_eq in EM. subst M.
    assert (HL141 : len <= 141) by (apply HM140; reflexivity).
    pose proof (ReachA_ge_2b b len x x' Hreach) as H2b.
    pose proof (N_pow2_le_mono len 141 HL141) as Hpow.
    assert (H141 : 2 ^ 141 = 2 * 2 ^ 140) by (replace 141 with (140 + 1) by lia; apply N_pow2_succ).
    assert (Hb_lt : b < 2 ^ 140) by lia.
    rewrite N.mod_small in Hmod by exact Hb_lt. split; assumption.
  - exact Hmod.
Qed.

Lemma jumpValidA_to_B : forall j, JumpValidA j -> JumpValidB j.
Proof.
  intros [[[[[len x] M] x'] bm] k0] [HL [_ [b [Hiter [Hbpos Hmod]]]]].
  cbn [JumpValidB]. rewrite Hiter. cbn [fst snd].
  split; [exact HL | split; [reflexivity | split; [exact Hbpos | split]]].
  - destruct (N.eqb M 140) eqn:EM.
    + apply N.eqb_eq in EM. subst M. destruct Hmod as [-> Hlt]. apply N.mod_small. exact Hlt.
    + exact Hmod.
  - intros ->. cbn [N.eqb Pos.eqb] in Hmod. destruct Hmod as [-> Hlt]. split; [reflexivity | exact Hlt].
Qed.

Lemma ModReach_refl : forall K x, ModReach K x x 0.
Proof. intros K x len _ h _. apply ReachA_refl. Qed.

Lemma ModReach_le : forall K x y b, ModReach K x y b -> x <= y.
Proof.
  intros K x y b H.
  set (len := N.max K (N.log2 y + 1)).
  assert (Hlen : K <= len) by lia.
  assert (Hy : 0 * 2 ^ K + y < 2 ^ len).
  { rewrite N.mul_0_l, N.add_0_l.
    eapply N.lt_le_trans; [apply N_lt_pow2_log2_succ | apply N_pow2_le_mono; lia]. }
  pose proof (H len Hlen 0 Hy) as Hr.
  rewrite !N.mul_0_l, !N.add_0_l in Hr.
  pose proof (ReachA_ge_2b b len x y Hr). lia.
Qed.

Lemma ModReach_trans : forall K x y z b1 b2,
  ModReach K x y b1 -> ModReach K y z b2 -> ModReach K x z (b1 + b2).
Proof.
  intros K x y z b1 b2 H1 H2 len Hlen h Hz.
  assert (Hyz : y <= z) by (eapply ModReach_le; exact H2).
  eapply ReachA_trans; [apply H1; [exact Hlen | lia] | apply H2; assumption].
Qed.

Lemma ModReach_shift : forall K c x y b,
  ModReach K x y b -> ModReach K (c * 2 ^ K + x) (c * 2 ^ K + y) b.
Proof.
  intros K c x y b H len Hlen h Hlt.
  replace (h * 2 ^ K + (c * 2 ^ K + x)) with ((h + c) * 2 ^ K + x) by (rewrite N.mul_add_distr_r; lia).
  replace (h * 2 ^ K + (c * 2 ^ K + y)) with ((h + c) * 2 ^ K + y) by (rewrite N.mul_add_distr_r; lia).
  apply H; [exact Hlen | rewrite N.mul_add_distr_r; lia].
Qed.

Lemma ModReach_lift : forall K x y b,
  ModReach K x y b -> ModReach (K + 1) x y b.
Proof.
  intros K x y b H len Hlen h Hlt.
  rewrite N_pow2_succ in Hlt |- *.
  replace (h * (2 * 2 ^ K)) with ((2 * h) * 2 ^ K) in * by lia.
  apply H; [lia | exact Hlt].
Qed.

(* stepAFastK = stepA *)
Lemma N_land_3 : forall x, N.land x 3 = x mod 4.
Proof. intros x. exact (N_land_pow2_sub1 x 2). Qed.
Lemma N_land_7 : forall x, N.land x 7 = x mod 8.
Proof. intros x. exact (N_land_pow2_sub1 x 3). Qed.
Lemma N_land_15 : forall x, N.land x 15 = x mod 16.
Proof. intros x. exact (N_land_pow2_sub1 x 4). Qed.

Lemma stepAFastK_eq_stepA : forall len x,
  len <= 511 -> stepAFastK len (2 ^ len) x = stepA len x.
Proof.
  intros len x Hlen.
  unfold stepAFastK, stepA.
  rewrite !N_shiftl_eq, !N_shiftr_eq, !N.mul_1_l, !N_land_1, !N_land_3, !N_land_7, !N_land_15.
  destruct (N.eqb (x mod 2) 0); [reflexivity |].
  destruct (N.eqb (x mod 4) 3); [reflexivity |].
  destruct (N.eqb (x mod 8) 5).
  - destruct (N.leb 5 len); cbn [andb]; reflexivity.
  - destruct (N.eqb (x mod 16) 1).
    + change (2 ^ 3) with 8. destruct (N.eqb (x / 8) 0); [reflexivity |].
      rewrite minN_ctz512 by exact Hlen. reflexivity.
    + change (2 ^ 4) with 16.
      destruct (N.eqb ((x / 16) mod 2) 0).
      * change (2 ^ 5) with 32. rewrite minN_ctz512 by exact Hlen.
        rewrite <- ctoFuel_eq_ctzFuel_succ.
        destruct (N.ltb (5 + ctoFuel len (x / 32)) len); cbn [andb]; reflexivity.
      * change (2 ^ 5) with 32. destruct (N.eqb (x / 32) 0); [reflexivity |].
        rewrite minN_ctz512 by exact Hlen.
        set (m := ctzFuel len (x / 32)).
        destruct (N.leb len (5 + m)); [reflexivity |].
        destruct (N.eqb ((x / 2 ^ (6 + m)) mod 2) 1); [reflexivity |].
        rewrite N_div_div_pow. replace (6 + m + 1) with (7 + m) by lia.
        rewrite minN_ctz512 by exact Hlen.
        rewrite <- ctoFuel_eq_ctzFuel_succ. reflexivity.
Qed.

(* stepAMod soundness *)
Lemma stepAMod_sound : forall K x nx,
  9 <= K -> stepAMod K x = Some nx -> ModReach K x nx 1.
Proof.
  intros K x nx HK Hstep len Hlen h Hlt.
  apply ReachA_step.
  set (X := h * 2 ^ K + x).
  assert (HX_eq : 2 ^ K * h + x = X) by (unfold X; lia).
  unfold stepAMod in Hstep. unfold stepA.
  destruct (N.eqb (x mod 2) 0) eqn:H2; [discriminate |]. apply N.eqb_neq in H2.
  destruct (N.eqb (x mod 4) 3) eqn:H4.
  - apply N.eqb_eq in H4. injection Hstep as <-.
    assert (HX4 : X mod 4 = 3)
      by (pose proof (mod_pow_of_split K 2 h x ltac:(clear - HK; lia)) as Hm;
          change (2 ^ 2) with 4 in Hm; rewrite HX_eq in Hm; clear - Hm H4; lia).
    rewrite (proj2 (N.eqb_neq (X mod 2) 0) ltac:(clear - HX4; lia)).
    rewrite (proj2 (N.eqb_eq (X mod 4) 3) HX4).
    assert (Hadd : X + 6 = h * 2 ^ K + (x + 6)) by (unfold X; clear; lia).
    rewrite Hadd, (proj2 (N.ltb_lt _ _) Hlt). reflexivity.
  - apply N.eqb_neq in H4.
    destruct (N.eqb (x mod 8) 5) eqn:H8.
    + apply N.eqb_eq in H8.
      destruct (N.leb 5 K) eqn:HK5; [|discriminate]. injection Hstep as <-.
      assert (HX8 : X mod 8 = 5)
        by (pose proof (mod_pow_of_split K 3 h x ltac:(clear - HK; lia)) as Hm;
            change (2 ^ 3) with 8 in Hm; rewrite HX_eq in Hm; clear - Hm H8; lia).
      rewrite (proj2 (N.eqb_neq (X mod 2) 0) ltac:(clear - HX8; lia)).
      rewrite (proj2 (N.eqb_neq (X mod 4) 3) ltac:(clear - HX8; lia)).
      rewrite (proj2 (N.eqb_eq (X mod 8) 5) HX8).
      assert (Hadd : X + 22 = h * 2 ^ K + (x + 22)) by (unfold X; clear; lia).
      rewrite Hadd, (proj2 (N.leb_le 5 len) ltac:(clear - HK Hlen; lia)), (proj2 (N.ltb_lt _ _) Hlt).
      reflexivity.
    + apply N.eqb_neq in H8.
      destruct (N.eqb (x mod 16) 1) eqn:H16.
      * apply N.eqb_eq in H16.
        destruct (N.eqb (x / 8) 0) eqn:Hdiv8; [discriminate |]. apply N.eqb_neq in Hdiv8.
        destruct (N.ltb x (2 ^ K)) eqn:HxK; [|discriminate]. apply N.ltb_lt in HxK.
        set (a := ctzFuel (K - 3) (x / 8)) in *.
        injection Hstep as <-.
        assert (HX16 : X mod 16 = 1)
          by (pose proof (mod_pow_of_split K 4 h x ltac:(clear - HK; lia)) as Hm;
              change (2 ^ 4) with 16 in Hm; rewrite HX_eq in Hm; clear - Hm H16; lia).
        assert (HX8 : X / 8 = 2 ^ (K - 3) * h + x / 8)
          by (pose proof (div_pow_of_split K 3 h x ltac:(clear - HK; lia)) as Hd;
              change (2 ^ 3) with 8 in Hd; rewrite HX_eq in Hd; exact Hd).
        assert (Hx8_lt : x / 8 < 2 ^ (K - 3))
          by (change 8 with (2 ^ 3); apply div_pow_lt_of_lt; [clear - HK; lia | exact HxK]).
        assert (Hctz : ctzFuel len (X / 8) = a)
          by (rewrite HX8; unfold a; symmetry; apply ctzFuel_add_pow; clear - Hdiv8 Hx8_lt HK Hlen; lia).
        rewrite (proj2 (N.eqb_neq (X mod 2) 0) ltac:(clear - HX16; lia)).
        rewrite (proj2 (N.eqb_neq (X mod 4) 3) ltac:(clear - HX16; lia)).
        rewrite (proj2 (N.eqb_neq (X mod 8) 5) ltac:(clear - HX16; lia)).
        rewrite (proj2 (N.eqb_eq (X mod 16) 1) HX16).
        rewrite (proj2 (N.eqb_neq (X / 8) 0) ltac:(clear - HX8 Hdiv8; lia)).
        rewrite Hctz.
        assert (Hadd : X + 2 ^ (a + 5) + 38 = h * 2 ^ K + (x + 2 ^ (a + 5) + 38)) by (unfold X; clear; lia).
        rewrite Hadd, (proj2 (N.ltb_lt _ _) Hlt). reflexivity.
      * apply N.eqb_neq in H16.
        destruct (N.eqb ((x / 16) mod 2) 0) eqn:Hb4.
        -- apply N.eqb_eq in Hb4.
           set (r := ctoFuel (K - 5) (x / 32)) in *.
           destruct (N.ltb (5 + r) K) eqn:H5r; [|discriminate]. apply N.ltb_lt in H5r.
           injection Hstep as <-.
           assert (HX32 : X mod 32 = x mod 32)
             by (pose proof (mod_pow_of_split K 5 h x ltac:(clear - HK; lia)) as Hm;
                 change (2 ^ 5) with 32 in Hm; rewrite HX_eq in Hm; exact Hm).
           assert (HXdiv32 : X / 32 = 2 ^ (K - 5) * h + x / 32)
             by (pose proof (div_pow_of_split K 5 h x ltac:(clear - HK; lia)) as Hd;
                 change (2 ^ 5) with 32 in Hd; rewrite HX_eq in Hd; exact Hd).
           assert (Hcto : ctoFuel len (X / 32) = r)
             by (rewrite HXdiv32; unfold r; symmetry; apply ctoFuel_add_pow; clear - H5r HK Hlen; lia).
           rewrite (proj2 (N.eqb_neq (X mod 2) 0) ltac:(clear - HX32 H2; lia)).
           rewrite (proj2 (N.eqb_neq (X mod 4) 3) ltac:(clear - HX32 H4; lia)).
           rewrite (proj2 (N.eqb_neq (X mod 8) 5) ltac:(clear - HX32 H8; lia)).
           rewrite (proj2 (N.eqb_neq (X mod 16) 1) ltac:(clear - HX32 H16; lia)).
           rewrite (proj2 (N.eqb_eq ((X / 16) mod 2) 0) ltac:(clear - HX32 Hb4; lia)).
           rewrite Hcto.
           assert (Hadd : X + 2 ^ (r + 7) + 102 = h * 2 ^ K + (x + 2 ^ (r + 7) + 102)) by (unfold X; clear; lia).
           rewrite Hadd, (proj2 (N.ltb_lt (5 + r) len) ltac:(clear - H5r Hlen; lia)), (proj2 (N.ltb_lt _ _) Hlt).
           reflexivity.
        -- apply N.eqb_neq in Hb4.
           destruct (N.eqb (x / 32) 0) eqn:Hdiv32; [discriminate |]. apply N.eqb_neq in Hdiv32.
           destruct (N.ltb x (2 ^ K)) eqn:HxK; [|discriminate]. apply N.ltb_lt in HxK.
           set (m := ctzFuel (K - 5) (x / 32)) in *.
           destruct (N.ltb (6 + m) K) eqn:H6m; [|discriminate]. apply N.ltb_lt in H6m.
           assert (HX32 : X mod 32 = x mod 32)
             by (pose proof (mod_pow_of_split K 5 h x ltac:(clear - HK; lia)) as Hm;
                 change (2 ^ 5) with 32 in Hm; rewrite HX_eq in Hm; exact Hm).
           assert (HXdiv32 : X / 32 = 2 ^ (K - 5) * h + x / 32)
             by (pose proof (div_pow_of_split K 5 h x ltac:(clear - HK; lia)) as Hd;
                 change (2 ^ 5) with 32 in Hd; rewrite HX_eq in Hd; exact Hd).
           assert (Hx32_lt : x / 32 < 2 ^ (K - 5))
             by (change 32 with (2 ^ 5); apply div_pow_lt_of_lt; [clear - HK; lia | exact HxK]).
           assert (Hctz : ctzFuel len (X / 32) = m)
             by (rewrite HXdiv32; unfold m; symmetry; apply ctzFuel_add_pow; clear - Hdiv32 Hx32_lt HK Hlen; lia).
           rewrite (proj2 (N.eqb_neq (X mod 2) 0) ltac:(clear - HX32 H2; lia)).
           rewrite (proj2 (N.eqb_neq (X mod 4) 3) ltac:(clear - HX32 H4; lia)).
           rewrite (proj2 (N.eqb_neq (X mod 8) 5) ltac:(clear - HX32 H8; lia)).
           rewrite (proj2 (N.eqb_neq (X mod 16) 1) ltac:(clear - HX32 H16; lia)).
           rewrite (proj2 (N.eqb_neq ((X / 16) mod 2) 0) ltac:(clear - HX32 Hb4; lia)).
           rewrite (proj2 (N.eqb_neq (X / 32) 0) ltac:(clear - HXdiv32 Hdiv32; lia)).
           rewrite Hctz, (proj2 (N.leb_gt len (5 + m)) ltac:(clear - H6m Hlen; lia)).
           assert (Hbit_eq : (X / 2 ^ (6 + m)) mod 2 = (x / 2 ^ (6 + m)) mod 2)
             by (pose proof (div_pow_mod_two_of_split K (6 + m) h x H6m) as Hb;
                 rewrite HX_eq in Hb; exact Hb).
           rewrite Hbit_eq.
           destruct (N.eqb ((x / 2 ^ (6 + m)) mod 2) 1) eqn:Hbit.
           ++ injection Hstep as <-.
              assert (Hadd : X + (2 ^ (m + 9) - 26) = h * 2 ^ K + (x + (2 ^ (m + 9) - 26))) by (unfold X; clear; lia).
              rewrite Hadd, (proj2 (N.ltb_lt _ _) Hlt). reflexivity.
           ++ set (r := ctoFuel (K - 7 - m) (x / 2 ^ (7 + m))) in *.
              destruct (N.ltb (7 + m + r) K) eqn:H7mr; [|discriminate]. apply N.ltb_lt in H7mr.
              injection Hstep as <-.
              assert (HXdiv7 : X / 2 ^ (7 + m) = 2 ^ (K - (7 + m)) * h + x / 2 ^ (7 + m))
                by (pose proof (div_pow_of_split K (7 + m) h x ltac:(clear - H7mr; lia)) as Hd;
                    rewrite HX_eq in Hd; exact Hd).
              assert (Hcto : ctoFuel len (X / 2 ^ (7 + m)) = r).
              { rewrite HXdiv7. unfold r in H7mr |- *.
                replace (K - 7 - m) with (K - (7 + m)) in H7mr |- * by (clear; lia).
                symmetry. apply ctoFuel_add_pow; clear - H7mr Hlen; lia. }
              rewrite Hcto.
              assert (Hadd : X + 2 ^ (m + r + 9) + (2 ^ (m + 8) - 26) =
                             h * 2 ^ K + (x + 2 ^ (m + r + 9) + (2 ^ (m + 8) - 26))) by (unfold X; clear; lia).
              rewrite Hadd, (proj2 (N.ltb_lt _ _) Hlt). reflexivity.
Qed.

(* decodeStop and decodeKey closed forms *)
Lemma ds_0 : forall K, decodeStop K 0 = 1. Proof. reflexivity. Qed.
Lemma ds_1 : forall K, decodeStop K 1 = 25. Proof. reflexivity. Qed.
Lemma ds_2 : forall K, decodeStop K 2 = 2 ^ (K - 3) + 25.
Proof. intros K. unfold decodeStop. rewrite N_shiftl_eq, N.mul_1_l. reflexivity. Qed.
Lemma ds_3 : forall K, decodeStop K 3 = 2 ^ (K - 2) + 25.
Proof. intros K. unfold decodeStop. rewrite N_shiftl_eq, N.mul_1_l. reflexivity. Qed.
Lemma ds_4 : forall K, decodeStop K 4 = 2 ^ (K - 1) + 25.
Proof. intros K. unfold decodeStop. rewrite N_shiftl_eq, N.mul_1_l. reflexivity. Qed.
Lemma ds_5 : forall K, decodeStop K 5 = 9 * 2 ^ (K - 4) + 25.
Proof. intros K. unfold decodeStop. rewrite N_shiftl_eq. reflexivity. Qed.
Lemma ds_6 : forall K, decodeStop K 6 = 5 * 2 ^ (K - 3) + 25.
Proof. intros K. unfold decodeStop. rewrite N_shiftl_eq. reflexivity. Qed.
Lemma ds_7 : forall K, decodeStop K 7 = 3 * 2 ^ (K - 2) + 25.
Proof. intros K. unfold decodeStop. rewrite N_shiftl_eq. reflexivity. Qed.
Lemma ds_8 : forall K, decodeStop K 8 = 3 * 2 ^ (K - 3) + 25.
Proof. intros K. unfold decodeStop. rewrite N_shiftl_eq. reflexivity. Qed.
Lemma ds_9 : forall K, decodeStop K 9 = 7 * 2 ^ (K - 3) + 25.
Proof. intros K. unfold decodeStop. rewrite N_shiftl_eq. reflexivity. Qed.
Lemma ds_10 : forall K, decodeStop K 10 = 2 ^ (K - 1) + 1.
Proof. intros K. unfold decodeStop. rewrite N_shiftl_eq, N.mul_1_l. reflexivity. Qed.
Lemma ds_11 : forall K, decodeStop K 11 = 2 ^ (K - 1) - 23.
Proof. intros K. unfold decodeStop. rewrite N_shiftl_eq, N.mul_1_l. reflexivity. Qed.
Lemma ds_12 : forall K, decodeStop K 12 = 2 ^ K - 23.
Proof. intros K. unfold decodeStop. rewrite N_shiftl_eq, N.mul_1_l. reflexivity. Qed.

Lemma ds_ge13 : forall K off,
  decodeStop K (13 + off) =
  if N.eqb (off mod 2) 0 then
    (2 ^ (K - 1) - 3 * 2 ^ (off / 2 + 5)) + 25
  else
    (2 ^ K - 3 * 2 ^ (off / 2 + 5)) + 25.
Proof.
  intros K off.
  assert (Hge : 13 <= 13 + off) by lia.
  unfold decodeStop.
  destruct (13 + off) as [|p] eqn:Ep; [lia |].
  do 4 (try (destruct p as [p|p|]); try lia);
    (set (d := _ - 13); replace d with off by (unfold d; lia); clear d;
     rewrite N_land_1, !N_shiftr_eq, !N_shiftl_eq, !N.mul_1_l; change (2 ^ 1) with 2; reflexivity).
Qed.

Lemma ds_odd : forall K m,
  decodeStop K (13 + 2 * m) = 2 ^ (K - 1) - 3 * 2 ^ (m + 5) + 25.
Proof.
  intros K m. rewrite ds_ge13.
  assert (Hm : (2 * m) mod 2 = 0) by (rewrite N.mul_comm, N.Div0.mod_mul; reflexivity).
  assert (Hd : (2 * m) / 2 = m) by (apply N_mul_div_cancel_l; lia).
  rewrite Hm, Hd. reflexivity.
Qed.

Lemma ds_even : forall K m,
  decodeStop K (14 + 2 * m) = 2 ^ K - 3 * 2 ^ (m + 5) + 25.
Proof.
  intros K m. replace (14 + 2 * m) with (13 + (2 * m + 1)) by lia.
  rewrite ds_ge13.
  assert (Hm : (2 * m + 1) mod 2 = 1) by (rewrite N_mul_add_mod_l by lia; reflexivity).
  assert (Hd : (2 * m + 1) / 2 = m) by (rewrite N_mul_add_div_l by lia; change (1 / 2) with 0; lia).
  rewrite Hm, Hd. reflexivity.
Qed.

Lemma dk_0 : forall K, decodeKey K 0 = 2 ^ (K - 4) - 1.
Proof. intros K. unfold decodeKey. rewrite N_shiftl_eq, N.mul_1_l. reflexivity. Qed.
Lemma dk_1 : forall K, decodeKey K 1 = 2 ^ (K - 3) - 1.
Proof. intros K. unfold decodeKey. rewrite N_shiftl_eq, N.mul_1_l. reflexivity. Qed.
Lemma dk_2 : forall K, decodeKey K 2 = 2 ^ (K - 2) - 1.
Proof. intros K. unfold decodeKey. rewrite N_shiftl_eq, N.mul_1_l. reflexivity. Qed.
Lemma dk_3 : forall K, decodeKey K 3 = 3 * 2 ^ (K - 3) - 1.
Proof. intros K. unfold decodeKey. rewrite N_shiftl_eq. reflexivity. Qed.
Lemma dk_4 : forall K, decodeKey K 4 = 2 ^ (K - 1) - 1.
Proof. intros K. unfold decodeKey. rewrite N_shiftl_eq, N.mul_1_l. reflexivity. Qed.
Lemma dk_5 : forall K, decodeKey K 5 = 5 * 2 ^ (K - 3) - 1.
Proof. intros K. unfold decodeKey. rewrite N_shiftl_eq. reflexivity. Qed.
Lemma dk_6 : forall K, decodeKey K 6 = 3 * 2 ^ (K - 2) - 1.
Proof. intros K. unfold decodeKey. rewrite N_shiftl_eq. reflexivity. Qed.
Lemma dk_7 : forall K, decodeKey K 7 = 7 * 2 ^ (K - 3) - 1.
Proof. intros K. unfold decodeKey. rewrite N_shiftl_eq. reflexivity. Qed.
Lemma dk_8 : forall K, decodeKey K 8 = 2 ^ K - 1.
Proof. intros K. unfold decodeKey. rewrite N_shiftl_eq, N.mul_1_l. reflexivity. Qed.

Lemma dk_ge9 : forall K off,
  decodeKey K (9 + off) =
  if N.eqb (off mod 2) 0 then
    5 * 2 ^ (3 + off / 2) - 1
  else
    (2 ^ (K - 1) + 5 * 2 ^ (3 + off / 2)) - 1.
Proof.
  intros K off.
  assert (Hge : 9 <= 9 + off) by lia.
  unfold decodeKey.
  destruct (9 + off) as [|p] eqn:Ep; [lia |].
  do 4 (try (destruct p as [p|p|]); try lia);
    (set (d := _ - 9); replace d with off by (unfold d; lia); clear d;
     rewrite N_land_1, !N_shiftr_eq, !N_shiftl_eq, !N.mul_1_l; change (2 ^ 1) with 2; reflexivity).
Qed.

Lemma dk_lo : forall K k, decodeKey K (9 + 2 * k) = 5 * 2 ^ (3 + k) - 1.
Proof.
  intros K k. rewrite dk_ge9.
  assert (Hm : (2 * k) mod 2 = 0) by (rewrite N.mul_comm, N.Div0.mod_mul; reflexivity).
  assert (Hd : (2 * k) / 2 = k) by (apply N_mul_div_cancel_l; lia).
  rewrite Hm, Hd. reflexivity.
Qed.

Lemma dk_hi : forall K k, decodeKey K (10 + 2 * k) = (2 ^ (K - 1) + 5 * 2 ^ (3 + k)) - 1.
Proof.
  intros K k. replace (10 + 2 * k) with (9 + (2 * k + 1)) by lia.
  rewrite dk_ge9.
  assert (Hm : (2 * k + 1) mod 2 = 1) by (rewrite N_mul_add_mod_l by lia; reflexivity).
  assert (Hd : (2 * k + 1) / 2 = k) by (rewrite N_mul_add_div_l by lia; change (1 / 2) with 0; lia).
  rewrite Hm, Hd. reflexivity.
Qed.

(* Exact ctzFuel / ctoFuel evaluation helpers for step_s* *)
Lemma ctzFuel_exact : forall f m n,
  m < f -> n mod 2 ^ m = 0 -> (n / 2 ^ m) mod 2 = 1 -> ctzFuel f n = m.
Proof.
  intros f m. revert f. induction m using N.peano_ind; intros f n Hmf Hmod Hodd.
  - replace f with ((f - 1) + 1) by lia. rewrite ctzFuel_succ.
    change (2 ^ 0) with 1 in Hodd. rewrite N.div_1_r in Hodd.
    rewrite Hodd. reflexivity.
  - replace (N.succ m) with (m + 1) in * by (clear; lia).
    replace f with ((f - 1) + 1) by (clear - Hmf; lia). rewrite ctzFuel_succ.
    pose proof (N.div_mod n (2 ^ (m + 1)) (N_pow2_neq0 _)) as Hdm.
    rewrite Hmod, N.add_0_r, N_pow2_succ, <- N.mul_assoc in Hdm.
    assert (Heven : n mod 2 = 0) by (rewrite Hdm, N.mul_comm, N.Div0.mod_mul; reflexivity).
    assert (Hdiv2 : n / 2 = 2 ^ m * (n / (2 * 2 ^ m))) by (rewrite Hdm at 1; apply N_mul_div_cancel_l; clear; lia).
    rewrite Heven. cbn [N.eqb].
    replace (m + 1) with (1 + m) by (clear; lia). f_equal.
    apply IHm; [clear - Hmf; lia | rewrite Hdiv2, N.mul_comm, N.Div0.mod_mul; reflexivity | rewrite N.Div0.div_div, <- N_pow2_succ; exact Hodd].
Qed.

Lemma ctoFuel_exact : forall f r n,
  r < f -> (n + 1) mod 2 ^ r = 0 -> ((n + 1) / 2 ^ r) mod 2 = 1 -> ctoFuel f n = r.
Proof.
  intros f r n Hrf Hm Ho. rewrite ctoFuel_eq_ctzFuel_succ.
  apply ctzFuel_exact; assumption.
Qed.

Lemma mod32_25_info : forall x, x mod 32 = 25 ->
  x mod 2 <> 0 /\ x mod 4 <> 3 /\ x mod 8 <> 5 /\ x mod 16 <> 1 /\ (x / 16) mod 2 <> 0.
Proof. intros x H. repeat split; lia. Qed.

Lemma mod32_9_info : forall x, x mod 32 = 9 ->
  x mod 2 <> 0 /\ x mod 4 <> 3 /\ x mod 8 <> 5 /\ x mod 16 <> 1 /\ (x / 16) mod 2 = 0.
Proof. intros x H. repeat split; lia. Qed.

Lemma mod16_1_info_b : forall x, x mod 16 = 1 ->
  x mod 2 <> 0 /\ x mod 4 <> 3 /\ x mod 8 <> 5.
Proof. intros x H. repeat split; lia. Qed.

Local Open Scope N_scope.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Lemma N_pow2_split_l : forall a K, a <= K -> 2 ^ K = 2 ^ a * 2 ^ (K - a).
Proof. intros a K H. rewrite <- N_pow2_add. f_equal. lia. Qed.

(* The 6 exact 1-step ModReach lemmas for walkRaw/walkFast *)
Lemma step_s2_0 : forall K, 9 <= K ->
  ModReach (K + 1) (decodeStop K 2) (3 * 2 ^ K + decodeKey K 1) 1.
Proof.
  intros K HK. apply stepAMod_sound; [clear - HK; lia |].
  rewrite ds_2, dk_1.
  set (x := 2 ^ (K - 3) + 25).
  assert (HP : 2 ^ (K - 3) = 32 * 2 ^ (K - 8))
    by (replace (K - 3) with (5 + (K - 8)) by (clear - HK; lia); rewrite N_pow2_add; reflexivity).
  assert (Hx32 : x = 32 * 2 ^ (K - 8) + 25) by (unfold x; rewrite HP; reflexivity).
  assert (Hmod32 : x mod 32 = 25) by (rewrite Hx32, N_mul_add_mod_l by (clear - HK; lia); reflexivity).
  destruct (mod32_25_info x Hmod32) as [Hm2 [Hm4 [Hm8 [Hm16 Hmb4]]]].
  assert (Hdiv32 : x / 32 = 2 ^ (K - 8)) by (rewrite Hx32, N_mul_add_div_l by (clear - HK; lia); change (25 / 32) with 0; clear; lia).
  assert (HxK1 : x < 2 ^ (K + 1)).
  { assert (H1 : 2 ^ (K + 1) = 16 * 2 ^ (K - 3))
      by (replace (K + 1) with (4 + (K - 3)) by (clear - HK; lia); rewrite N_pow2_add; reflexivity).
    pose proof (N_pow2_le_mono 6 (K - 3) ltac:(clear - HK; lia)). change (2 ^ 6) with 64 in H.
    unfold x. clear - H H1. lia. }
  assert (Hctz : ctzFuel ((K + 1) - 5) (x / 32) = K - 8).
  { rewrite Hdiv32. apply ctzFuel_exact; [clear - HK; lia | apply N.Div0.mod_same | rewrite N.div_same by apply N_pow2_neq0; reflexivity]. }
  assert (Hdiv6 : x / 2 ^ (6 + (K - 8)) = 0).
  { apply N.div_small.
    assert (H1 : 2 ^ (6 + (K - 8)) = 2 * 2 ^ (K - 3))
      by (replace (6 + (K - 8)) with ((K - 3) + 1) by (clear - HK; lia); rewrite N_pow2_succ; reflexivity).
    pose proof (N_pow2_le_mono 6 (K - 3) ltac:(clear - HK; lia)). change (2 ^ 6) with 64 in H.
    unfold x. clear - H H1. lia. }
  assert (Hdiv7 : x / 2 ^ (7 + (K - 8)) = 0).
  { apply N.div_small.
    assert (H1 : 2 ^ (7 + (K - 8)) = 4 * 2 ^ (K - 3))
      by (replace (7 + (K - 8)) with (2 + (K - 3)) by (clear - HK; lia); rewrite N_pow2_add; reflexivity).
    pose proof (N_pow2_le_mono 6 (K - 3) ltac:(clear - HK; lia)). change (2 ^ 6) with 64 in H.
    unfold x. clear - H H1. lia. }
  assert (Hcto : ctoFuel ((K + 1) - 7 - (K - 8)) (x / 2 ^ (7 + (K - 8))) = 0).
  { rewrite Hdiv7. apply ctoFuel_exact; [clear - HK; lia | change (2 ^ 0) with 1; apply N.mod_1_r | reflexivity]. }
  unfold stepAMod.
  rewrite (proj2 (N.eqb_neq _ _) Hm2), (proj2 (N.eqb_neq _ _) Hm4), (proj2 (N.eqb_neq _ _) Hm8),
          (proj2 (N.eqb_neq _ _) Hm16), (proj2 (N.eqb_neq _ _) Hmb4).
  rewrite (proj2 (N.eqb_neq (x / 32) 0) ltac:(rewrite Hdiv32; apply N_pow2_neq0)).
  rewrite (proj2 (N.ltb_lt x (2 ^ (K + 1))) HxK1), Hctz.
  rewrite (proj2 (N.ltb_lt (6 + (K - 8)) (K + 1)) ltac:(clear - HK; lia)), Hdiv6.
  change (0 mod 2 =? 1) with false.
  rewrite Hcto, (proj2 (N.ltb_lt (7 + (K - 8) + 0) (K + 1)) ltac:(clear - HK; lia)).
  f_equal. cbn zeta.
  assert (Hpk8 : 2 ^ (K - 8 + 8) = 2 ^ K) by (f_equal; clear - HK; lia).
  assert (Hpk9 : 2 ^ (K - 8 + 0 + 9) = 2 * 2 ^ K) by (replace (K - 8 + 0 + 9) with (K + 1) by (clear - HK; lia); apply N_pow2_succ).
  pose proof (N_pow2_le_mono 9 K HK) as HK9. change (2 ^ 9) with 512 in HK9.
  pose proof (N_pow2_ge1 (K - 3)) as HK3.
  unfold x. rewrite Hpk8, Hpk9. clear - HK9 HK3. lia.
Qed.

Lemma step_s5 : forall K bit, 9 <= K -> bit < 2 ->
  ModReach (K + 1) (bit * 2 ^ K + decodeStop K 5) ((2 + bit) * 2 ^ K + decodeKey K 0) 1.
Proof.
  intros K bit HK Hbit. apply stepAMod_sound; [clear - HK; lia |].
  rewrite ds_5, dk_0.
  assert (Hb01 : bit = 0 \/ bit = 1) by (clear - Hbit; lia).
  set (x := bit * 2 ^ K + (9 * 2 ^ (K - 4) + 25)).
  assert (HPK : 2 ^ K = 16 * 2 ^ (K - 4)) by (apply (N_pow2_split_l 4 K); clear - HK; lia).
  assert (HP4 : 2 ^ (K - 4) = 32 * 2 ^ (K - 9))
    by (replace (K - 4) with (5 + (K - 9)) by (clear - HK; lia); rewrite N_pow2_add; reflexivity).
  assert (Hx32 : x = 32 * ((16 * bit + 9) * 2 ^ (K - 9)) + 25).
  { unfold x. rewrite HPK, HP4. destruct Hb01 as [-> | ->]; clear; lia. }
  assert (Hmod32 : x mod 32 = 25) by (rewrite Hx32, N_mul_add_mod_l by (clear - HK; lia); reflexivity).
  destruct (mod32_25_info x Hmod32) as [Hm2 [Hm4 [Hm8 [Hm16 Hmb4]]]].
  assert (Hdiv32 : x / 32 = (16 * bit + 9) * 2 ^ (K - 9))
    by (rewrite Hx32, N_mul_add_div_l by (clear - HK; lia); change (25 / 32) with 0; clear; lia).
  assert (HxK1 : x < 2 ^ (K + 1)).
  { pose proof (N_pow2_le_mono 5 (K - 4) ltac:(clear - HK; lia)). change (2 ^ 5) with 32 in H.
    unfold x. rewrite N_pow2_succ, HPK. destruct Hb01 as [-> | ->]; clear - H; lia. }
  assert (Hctz : ctzFuel ((K + 1) - 5) (x / 32) = K - 9).
  { rewrite Hdiv32. apply ctzFuel_exact; [clear - HK; lia | rewrite N.Div0.mod_mul; reflexivity | rewrite N_mul_div_cancel_r by apply N_pow2_neq0; destruct Hb01 as [-> | ->]; reflexivity]. }
  assert (Hdiv6 : x / 2 ^ (6 + (K - 9)) = 8 * bit + 4).
  { assert (H1 : 2 ^ (6 + (K - 9)) = 64 * 2 ^ (K - 9)) by (rewrite N_pow2_add; reflexivity).
    assert (H2 : x = 2 ^ (6 + (K - 9)) * (8 * bit + 4) + (2 ^ (K - 4) + 25)).
    { unfold x. rewrite HPK, H1, HP4. destruct Hb01 as [-> | ->]; clear; lia. }
    assert (H3 : 2 ^ (K - 4) + 25 < 2 ^ (6 + (K - 9))).
    { pose proof (N_pow2_le_mono 5 (K - 4) ltac:(clear - HK; lia)). change (2 ^ 5) with 32 in H.
      rewrite H1, HP4. clear - H. lia. }
    rewrite H2, N_mul_add_div_l by apply N_pow2_neq0.
    rewrite (N.div_small (2 ^ (K - 4) + 25)) by exact H3. clear; lia. }
  assert (Hdiv7 : x / 2 ^ (7 + (K - 9)) = 4 * bit + 2).
  { assert (H1 : (x / 2 ^ (6 + (K - 9))) / 2 = x / 2 ^ (7 + (K - 9)))
      by (rewrite N.Div0.div_div, <- N_pow2_succ'; f_equal; f_equal; clear - HK; lia).
    rewrite <- H1, Hdiv6. destruct Hb01 as [-> | ->]; reflexivity. }
  assert (Hcto : ctoFuel ((K + 1) - 7 - (K - 9)) (x / 2 ^ (7 + (K - 9))) = 0).
  { rewrite Hdiv7. apply ctoFuel_exact; [clear - HK; lia | change (2 ^ 0) with 1; apply N.mod_1_r | change (2 ^ 0) with 1; rewrite N.div_1_r; destruct Hb01 as [-> | ->]; reflexivity]. }
  unfold stepAMod.
  rewrite (proj2 (N.eqb_neq _ _) Hm2), (proj2 (N.eqb_neq _ _) Hm4), (proj2 (N.eqb_neq _ _) Hm8),
          (proj2 (N.eqb_neq _ _) Hm16), (proj2 (N.eqb_neq _ _) Hmb4).
  rewrite (proj2 (N.eqb_neq (x / 32) 0) ltac:(rewrite Hdiv32; pose proof (N_pow2_pos (K - 9)); destruct Hb01 as [-> | ->]; clear - H; lia)).
  rewrite (proj2 (N.ltb_lt x (2 ^ (K + 1))) HxK1), Hctz.
  rewrite (proj2 (N.ltb_lt (6 + (K - 9)) (K + 1)) ltac:(clear - HK; lia)), Hdiv6.
  rewrite (proj2 (N.eqb_neq ((8 * bit + 4) mod 2) 1) ltac:(destruct Hb01 as [-> | ->]; discriminate)).
  rewrite Hcto, (proj2 (N.ltb_lt (7 + (K - 9) + 0) (K + 1)) ltac:(clear - HK; lia)).
  f_equal. cbn zeta.
  assert (Hpk8 : 2 ^ (K - 9 + 8) = 8 * 2 ^ (K - 4))
    by (replace (K - 9 + 8) with (3 + (K - 4)) by (clear - HK; lia); rewrite N_pow2_add; reflexivity).
  assert (Hpk9 : 2 ^ (K - 9 + 0 + 9) = 16 * 2 ^ (K - 4))
    by (replace (K - 9 + 0 + 9) with (4 + (K - 4)) by (clear - HK; lia); rewrite N_pow2_add; reflexivity).
  pose proof (N_pow2_le_mono 5 (K - 4) ltac:(clear - HK; lia)) as HK4. change (2 ^ 5) with 32 in HK4.
  unfold x. rewrite Hpk8, Hpk9, HPK. destruct Hb01 as [-> | ->]; clear - HK4; lia.
Qed.

Lemma step_s89 : forall K bit c, 9 <= K -> bit < 2 -> (c = 3 \/ c = 7) ->
  ModReach (K + 1) (bit * 2 ^ K + (c * 2 ^ (K - 3) + 25)) ((2 + bit) * 2 ^ K + (c * 2 ^ (K - 3) - 1)) 1.
Proof.
  intros K bit c HK Hbit Hc. apply stepAMod_sound; [clear - HK; lia |].
  assert (Hb01 : bit = 0 \/ bit = 1) by (clear - Hbit; lia).
  set (x := bit * 2 ^ K + (c * 2 ^ (K - 3) + 25)).
  assert (HPK : 2 ^ K = 8 * 2 ^ (K - 3)) by (apply (N_pow2_split_l 3 K); clear - HK; lia).
  assert (HP3 : 2 ^ (K - 3) = 32 * 2 ^ (K - 8))
    by (replace (K - 3) with (5 + (K - 8)) by (clear - HK; lia); rewrite N_pow2_add; reflexivity).
  assert (Hx32 : x = 32 * ((8 * bit + c) * 2 ^ (K - 8)) + 25).
  { unfold x. rewrite HPK, HP3. destruct Hb01 as [-> | ->]; clear; lia. }
  assert (Hmod32 : x mod 32 = 25) by (rewrite Hx32, N_mul_add_mod_l by (clear - HK; lia); reflexivity).
  destruct (mod32_25_info x Hmod32) as [Hm2 [Hm4 [Hm8 [Hm16 Hmb4]]]].
  assert (Hdiv32 : x / 32 = (8 * bit + c) * 2 ^ (K - 8))
    by (rewrite Hx32, N_mul_add_div_l by (clear - HK; lia); change (25 / 32) with 0; clear; lia).
  assert (HxK1 : x < 2 ^ (K + 1)).
  { pose proof (N_pow2_le_mono 6 (K - 3) ltac:(clear - HK; lia)). change (2 ^ 6) with 64 in H.
    unfold x. rewrite N_pow2_succ, HPK. destruct Hb01 as [-> | ->], Hc as [-> | ->]; clear - H; lia. }
  assert (Hctz : ctzFuel ((K + 1) - 5) (x / 32) = K - 8).
  { rewrite Hdiv32. apply ctzFuel_exact; [clear - HK; lia | rewrite N.Div0.mod_mul; reflexivity | rewrite N_mul_div_cancel_r by apply N_pow2_neq0; destruct Hb01 as [-> | ->], Hc as [-> | ->]; reflexivity]. }
  assert (Hdiv6 : x / 2 ^ (6 + (K - 8)) = 4 * bit + c / 2).
  { assert (H1 : 2 ^ (6 + (K - 8)) = 64 * 2 ^ (K - 8)) by (rewrite N_pow2_add; reflexivity).
    assert (H2 : x = 2 ^ (6 + (K - 8)) * (4 * bit + c / 2) + (2 ^ (K - 3) + 25)).
    { unfold x. rewrite HPK, H1, HP3. destruct Hb01 as [-> | ->], Hc as [-> | ->]; [change (3 / 2) with 1 | change (7 / 2) with 3 | change (3 / 2) with 1 | change (7 / 2) with 3]; clear; lia. }
    assert (H3 : 2 ^ (K - 3) + 25 < 2 ^ (6 + (K - 8))).
    { pose proof (N_pow2_le_mono 6 (K - 3) ltac:(clear - HK; lia)). change (2 ^ 6) with 64 in H.
      rewrite H1, HP3. clear - H. lia. }
    rewrite H2, N_mul_add_div_l by apply N_pow2_neq0.
    rewrite (N.div_small (2 ^ (K - 3) + 25)) by exact H3. clear; lia. }
  unfold stepAMod.
  rewrite (proj2 (N.eqb_neq _ _) Hm2), (proj2 (N.eqb_neq _ _) Hm4), (proj2 (N.eqb_neq _ _) Hm8),
          (proj2 (N.eqb_neq _ _) Hm16), (proj2 (N.eqb_neq _ _) Hmb4).
  rewrite (proj2 (N.eqb_neq (x / 32) 0) ltac:(rewrite Hdiv32; pose proof (N_pow2_pos (K - 8)); destruct Hb01 as [-> | ->], Hc as [-> | ->]; clear - H; lia)).
  rewrite (proj2 (N.ltb_lt x (2 ^ (K + 1))) HxK1), Hctz.
  rewrite (proj2 (N.ltb_lt (6 + (K - 8)) (K + 1)) ltac:(clear - HK; lia)), Hdiv6.
  rewrite (proj2 (N.eqb_eq ((4 * bit + c / 2) mod 2) 1) ltac:(destruct Hb01 as [-> | ->], Hc as [-> | ->]; reflexivity)).
  f_equal. cbn zeta.
  assert (Hpk9 : 2 ^ (K - 8 + 9) = 2 * 2 ^ K) by (replace (K - 8 + 9) with (K + 1) by (clear - HK; lia); apply N_pow2_succ).
  pose proof (N_pow2_le_mono 9 K HK) as HK9. change (2 ^ 9) with 512 in HK9.
  pose proof (N_pow2_ge1 (K - 3)) as HK3.
  unfold x. rewrite Hpk9. destruct Hb01 as [-> | ->], Hc as [-> | ->]; clear - HK9 HK3; lia.
Qed.

Lemma step_s10 : forall K bit, 9 <= K -> bit < 2 ->
  ModReach (K + 1) (bit * 2 ^ K + decodeStop K 10) ((2 + bit) * 2 ^ K + decodeKey K 10) 1.
Proof.
  intros K bit HK Hbit. apply stepAMod_sound; [clear - HK; lia |].
  assert (Hb01 : bit = 0 \/ bit = 1) by (clear - Hbit; lia).
  rewrite ds_10. replace 10 with (10 + 2 * 0) by (clear - HK; lia). rewrite dk_hi.
  change (3 + 0) with 3. change (5 * 2 ^ 3) with 40.
  set (x := bit * 2 ^ K + (2 ^ (K - 1) + 1)).
  assert (HPK : 2 ^ K = 2 * 2 ^ (K - 1)) by (apply (N_pow2_split_l 1 K); clear - HK; lia).
  assert (HP1 : 2 ^ (K - 1) = 16 * 2 ^ (K - 5)) by (replace (K - 1) with (4 + (K - 5)) by (clear - HK; lia); rewrite N_pow2_add; reflexivity).
  assert (Hx16 : x = 16 * ((2 * bit + 1) * 2 ^ (K - 5)) + 1) by (unfold x; rewrite HPK, HP1; destruct Hb01 as [-> | ->]; clear; lia).
  assert (Hmod16 : x mod 16 = 1) by (rewrite Hx16, N_mul_add_mod_l by (clear - HK; lia); reflexivity).
  destruct (mod16_1_info_b x Hmod16) as [Hm2 [Hm4 Hm8]].
  assert (Hdiv8 : x / 8 = (2 * bit + 1) * 2 ^ (K - 4)).
  { assert (H1 : x = 8 * ((2 * bit + 1) * 2 ^ (K - 4)) + 1).
    { replace (K - 4) with ((K - 5) + 1) by (clear - HK; lia). rewrite N_pow2_succ. rewrite Hx16. destruct Hb01 as [-> | ->]; clear; lia. }
    rewrite H1, N_mul_add_div_l by (clear - HK; lia). change (1 / 8) with 0. clear; lia. }
  assert (HxK1 : x < 2 ^ (K + 1)).
  { pose proof (N_pow2_le_mono 8 (K - 1) ltac:(clear - HK; lia)). change (2 ^ 8) with 256 in H.
    unfold x. rewrite N_pow2_succ, HPK. destruct Hb01 as [-> | ->]; clear - H; lia. }
  assert (Hctz : ctzFuel ((K + 1) - 3) (x / 8) = K - 4).
  { rewrite Hdiv8. apply ctzFuel_exact; [clear - HK; lia | rewrite N.Div0.mod_mul; reflexivity | rewrite N_mul_div_cancel_r by apply N_pow2_neq0; destruct Hb01 as [-> | ->]; reflexivity]. }
  unfold stepAMod.
  rewrite (proj2 (N.eqb_neq _ _) Hm2), (proj2 (N.eqb_neq _ _) Hm4), (proj2 (N.eqb_neq _ _) Hm8),
          (proj2 (N.eqb_eq _ _) Hmod16).
  rewrite (proj2 (N.eqb_neq (x / 8) 0) ltac:(rewrite Hdiv8; pose proof (N_pow2_pos (K - 4)); destruct Hb01 as [-> | ->]; clear - H; lia)).
  rewrite (proj2 (N.ltb_lt x (2 ^ (K + 1))) HxK1), Hctz.
  f_equal. cbn zeta.
  assert (Hpk5 : 2 ^ (K - 4 + 5) = 2 * 2 ^ K) by (replace (K - 4 + 5) with (K + 1) by (clear - HK; lia); apply N_pow2_succ).
  unfold x. rewrite Hpk5. destruct Hb01 as [-> | ->]; clear; lia.
Qed.

Lemma step_s11 : forall K bit, 9 <= K -> bit < 2 ->
  ModReach (K + 1) (bit * 2 ^ K + decodeStop K 11) ((2 + bit) * 2 ^ K + decodeKey K 12) 1.
Proof.
  intros K bit HK Hbit. apply stepAMod_sound; [clear - HK; lia |].
  assert (Hb01 : bit = 0 \/ bit = 1) by (clear - Hbit; lia).
  rewrite ds_11. replace 12 with (10 + 2 * 1) by (clear - HK; lia). rewrite dk_hi.
  change (3 + 1) with 4. change (5 * 2 ^ 4) with 80.
  set (x := bit * 2 ^ K + (2 ^ (K - 1) - 23)).
  assert (HPK : 2 ^ K = 2 * 2 ^ (K - 1)) by (apply (N_pow2_split_l 1 K); clear - HK; lia).
  assert (HP1 : 2 ^ (K - 1) = 32 * 2 ^ (K - 6)) by (replace (K - 1) with (5 + (K - 6)) by (clear - HK; lia); rewrite N_pow2_add; reflexivity).
  pose proof (N_pow2_ge1 (K - 6)) as HP6.
  assert (Hx32 : x = 32 * (2 * bit * 2 ^ (K - 6) + (2 ^ (K - 6) - 1)) + 9).
  { unfold x. rewrite HPK, HP1. destruct Hb01 as [-> | ->]; clear - HP6; lia. }
  assert (Hmod32 : x mod 32 = 9) by (rewrite Hx32, N_mul_add_mod_l by (clear - HK; lia); reflexivity).
  destruct (mod32_9_info x Hmod32) as [Hm2 [Hm4 [Hm8 [Hm16 Hmb4]]]].
  assert (Hdiv32 : x / 32 = 2 * bit * 2 ^ (K - 6) + (2 ^ (K - 6) - 1))
    by (rewrite Hx32, N_mul_add_div_l by (clear - HK; lia); change (9 / 32) with 0; clear; lia).
  assert (Hcto : ctoFuel ((K + 1) - 5) (x / 32) = K - 6).
  { rewrite Hdiv32. apply ctoFuel_exact; [clear - HK; lia | |].
    - replace (2 * bit * 2 ^ (K - 6) + (2 ^ (K - 6) - 1) + 1) with ((2 * bit + 1) * 2 ^ (K - 6)) by (destruct Hb01 as [-> | ->]; clear - HP6; lia).
      rewrite N.Div0.mod_mul. reflexivity.
    - replace (2 * bit * 2 ^ (K - 6) + (2 ^ (K - 6) - 1) + 1) with ((2 * bit + 1) * 2 ^ (K - 6)) by (destruct Hb01 as [-> | ->]; clear - HP6; lia).
      rewrite N_mul_div_cancel_r by apply N_pow2_neq0. destruct Hb01 as [-> | ->]; reflexivity. }
  unfold stepAMod.
  rewrite (proj2 (N.eqb_neq _ _) Hm2), (proj2 (N.eqb_neq _ _) Hm4), (proj2 (N.eqb_neq _ _) Hm8),
          (proj2 (N.eqb_neq _ _) Hm16), (proj2 (N.eqb_eq _ _) Hmb4).
  rewrite Hcto, (proj2 (N.ltb_lt (5 + (K - 6)) (K + 1)) ltac:(clear - HK; lia)).
  f_equal. cbn zeta.
  assert (Hpk7 : 2 ^ (K - 6 + 7) = 2 * 2 ^ K) by (replace (K - 6 + 7) with (K + 1) by (clear - HK; lia); apply N_pow2_succ).
  unfold x. rewrite Hpk7, HP1. destruct Hb01 as [-> | ->]; clear - HP6; lia.
Qed.

Lemma step_sodd : forall K bit m, 9 <= K -> bit < 2 -> m + 9 <= K ->
  ModReach (K + 1) (bit * 2 ^ K + decodeStop K (13 + 2 * m)) ((2 + bit) * 2 ^ K + decodeKey K (14 + 2 * m)) 1.
Proof.
  intros K bit m HK Hbit Hm. apply stepAMod_sound; [clear - HK Hm; lia |].
  assert (Hb01 : bit = 0 \/ bit = 1) by (clear - Hbit; lia).
  rewrite ds_odd. replace (14 + 2 * m) with (10 + 2 * (m + 2)) by (clear - HK Hm; lia). rewrite dk_hi.
  replace (3 + (m + 2)) with (m + 5) by (clear - HK Hm; lia).
  set (x := bit * 2 ^ K + (2 ^ (K - 1) - 3 * 2 ^ (m + 5) + 25)).
  set (Pm := 2 ^ m). pose proof (N_pow2_ge1 m) as HPm; fold Pm in HPm.
  set (Qd := 2 ^ (K - m - 8)). pose proof (N_pow2_ge1 (K - m - 8)) as HQd; fold Qd in HQd.
  set (PQ := Pm * Qd).
  assert (H2m5 : 2 ^ (m + 5) = 32 * Pm) by (rewrite N_pow2_add; change (2 ^ 5) with 32; unfold Pm; clear; lia).
  assert (H2m6 : 2 ^ (6 + m) = 64 * Pm) by (rewrite N_pow2_add; change (2 ^ 6) with 64; unfold Pm; clear; lia).
  assert (H2m7 : 2 ^ (7 + m) = 128 * Pm) by (rewrite N_pow2_add; change (2 ^ 7) with 128; unfold Pm; clear; lia).
  assert (H2m8 : 2 ^ (m + 8) = 256 * Pm) by (rewrite N_pow2_add; change (2 ^ 8) with 256; unfold Pm; clear; lia).
  assert (HPK1 : 2 ^ (K - 1) = 128 * PQ).
  { replace (K - 1) with (7 + m + (K - m - 8)) by (clear - HK Hm; lia).
    rewrite !N_pow2_add. change (2 ^ 7) with 128. unfold PQ, Pm, Qd. clear; lia. }
  assert (HPK : 2 ^ K = 256 * PQ) by (rewrite (N_pow2_split_l 1 K) by (clear - HK Hm; lia); rewrite HPK1; clear; lia).
  assert (HPQ : Pm <= PQ) by (unfold PQ; clear - HPm HQd; nia).
  assert (HPQ2 : 2 <= Qd) by (pose proof (N_pow2_le_mono 1 (K - m - 8) ltac:(clear - HK Hm; lia)); unfold Qd; change (2 ^ 1) with 2 in H; clear - H; lia).
  assert (Hx32 : x = 32 * (((8 * bit + 4) * Qd - 3) * Pm) + 25).
  { unfold x. rewrite HPK, HPK1, H2m5.
    rewrite N.mul_sub_distr_r, N.mul_sub_distr_l.
    assert (H1 : 32 * ((8 * bit + 4) * Qd * Pm) = (8 * bit + 4) * 32 * PQ)
      by (unfold PQ; rewrite <- (N.mul_assoc (8 * bit + 4) Qd Pm), (N.mul_comm Qd Pm), !N.mul_assoc, (N.mul_comm 32 (8 * bit + 4)); reflexivity).
    assert (H2 : 32 * (3 * Pm) = 3 * (32 * Pm)) by (clear; lia).
    rewrite H1, H2. destruct Hb01 as [-> | ->]; clear - HPm HQd HPQ; lia. }
  assert (Hmod32 : x mod 32 = 25) by (rewrite Hx32, N_mul_add_mod_l by (clear - HK Hm; lia); reflexivity).
  destruct (mod32_25_info x Hmod32) as [Hm2 [Hm4 [Hm8 [Hm16 Hmb4]]]].
  assert (Hdiv32 : x / 32 = ((8 * bit + 4) * Qd - 3) * Pm).
  { rewrite Hx32, N_mul_add_div_l by (clear - HK Hm; lia). change (25 / 32) with 0. clear; lia. }
  assert (HxK1 : x < 2 ^ (K + 1)).
  { unfold x. rewrite N_pow2_succ, HPK, HPK1, H2m5.
    destruct Hb01 as [-> | ->]; clear - HPm HQd HPQ; lia. }
  assert (Hodd_q : ((8 * bit + 4) * Qd - 3) mod 2 = 1).
  { replace ((8 * bit + 4) * Qd - 3) with (2 * ((4 * bit + 2) * Qd - 2) + 1) by (destruct Hb01 as [-> | ->]; clear - HQd HPQ2; lia).
    rewrite N_mul_add_mod_l by (clear - HK Hm; lia). reflexivity. }
  assert (Hctz : ctzFuel ((K + 1) - 5) (x / 32) = m).
  { rewrite Hdiv32. apply ctzFuel_exact; [clear - HK Hm; lia | unfold Pm; rewrite N.Div0.mod_mul; reflexivity | unfold Pm; rewrite N_mul_div_cancel_r by apply N_pow2_neq0; exact Hodd_q]. }
  assert (Hdiv6 : x / 2 ^ (6 + m) = (4 * bit + 2) * Qd - 2).
  { assert (H1 : x = 2 ^ (6 + m) * ((4 * bit + 2) * Qd - 2) + (32 * Pm + 25)).
    { rewrite H2m6, Hx32.
      assert (Ha : (8 * bit + 4) * Qd - 3 = 2 * ((4 * bit + 2) * Qd - 2) + 1) by (destruct Hb01 as [-> | ->]; clear - HQd HPQ2; lia).
      rewrite Ha, N.mul_add_distr_r, N.mul_1_l, N.mul_add_distr_l.
      assert (Hb : 32 * (2 * ((4 * bit + 2) * Qd - 2) * Pm) = 64 * Pm * ((4 * bit + 2) * Qd - 2))
        by (set (A := (4 * bit + 2) * Qd - 2); rewrite !N.mul_assoc; change (32 * 2) with 64;
            rewrite <- (N.mul_assoc 64 A Pm), (N.mul_comm A Pm), N.mul_assoc; reflexivity).
      rewrite Hb. clear; lia. }
    assert (H2 : 32 * Pm + 25 < 2 ^ (6 + m)) by (rewrite H2m6; clear - HPm; lia).
    rewrite H1, N_mul_add_div_l by apply N_pow2_neq0.
    rewrite N.div_small by exact H2. clear; lia. }
  assert (Hdiv7 : x / 2 ^ (7 + m) = (2 * bit + 1) * Qd - 1).
  { assert (H1 : (x / 2 ^ (6 + m)) / 2 = x / 2 ^ (7 + m))
      by (rewrite N.Div0.div_div, <- N_pow2_succ'; f_equal; f_equal; clear - HK Hm; lia).
    rewrite <- H1, Hdiv6.
    replace ((4 * bit + 2) * Qd - 2) with (2 * ((2 * bit + 1) * Qd - 1)) by (destruct Hb01 as [-> | ->]; clear - HQd HPQ2; lia).
    apply N_mul_div_cancel_l. clear; lia. }
  assert (Hcto : ctoFuel ((K + 1) - 7 - m) (x / 2 ^ (7 + m)) = K - m - 8).
  { rewrite Hdiv7. apply ctoFuel_exact; [clear - HK Hm; lia | |].
    - replace ((2 * bit + 1) * Qd - 1 + 1) with ((2 * bit + 1) * 2 ^ (K - m - 8)) by (destruct Hb01 as [-> | ->]; unfold Qd; clear - HQd; lia).
      rewrite N.Div0.mod_mul. reflexivity.
    - replace ((2 * bit + 1) * Qd - 1 + 1) with ((2 * bit + 1) * 2 ^ (K - m - 8)) by (destruct Hb01 as [-> | ->]; unfold Qd; clear - HQd; lia).
      rewrite N_mul_div_cancel_r by apply N_pow2_neq0. destruct Hb01 as [-> | ->]; reflexivity. }
  unfold stepAMod.
  rewrite (proj2 (N.eqb_neq _ _) Hm2), (proj2 (N.eqb_neq _ _) Hm4), (proj2 (N.eqb_neq _ _) Hm8),
          (proj2 (N.eqb_neq _ _) Hm16), (proj2 (N.eqb_neq _ _) Hmb4).
  rewrite (proj2 (N.eqb_neq (x / 32) 0) ltac:(rewrite Hdiv32; assert (Hnz : 1 <= (8 * bit + 4) * Qd - 3) by (destruct Hb01 as [-> | ->]; clear - HQd HPQ2; lia); clear - HPm Hnz; nia)).
  rewrite (proj2 (N.ltb_lt x (2 ^ (K + 1))) HxK1), Hctz.
  rewrite (proj2 (N.ltb_lt (6 + m) (K + 1)) ltac:(clear - HK Hm; lia)), Hdiv6.
  assert (Hdiv6_even : ((4 * bit + 2) * Qd - 2) mod 2 = 0).
  { replace ((4 * bit + 2) * Qd - 2) with (2 * ((2 * bit + 1) * Qd - 1)) by (destruct Hb01 as [-> | ->]; clear - HQd HPQ2; lia).
    rewrite N.mul_comm, N.Div0.mod_mul. reflexivity. }
  rewrite Hdiv6_even. cbn [N.eqb].
  rewrite Hcto, (proj2 (N.ltb_lt (7 + m + (K - m - 8)) (K + 1)) ltac:(clear - HK Hm; lia)).
  f_equal. cbn zeta.
  assert (Hpk9 : 2 ^ (m + (K - m - 8) + 9) = 2 * 2 ^ K) by (replace (m + (K - m - 8) + 9) with (K + 1) by (clear - HK Hm; lia); apply N_pow2_succ).
  unfold x. rewrite Hpk9, H2m8, H2m5, HPK, HPK1.
  destruct Hb01 as [-> | ->]; clear - HPm HQd HPQ; lia.
Qed.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).

Lemma findKeyIdxFastP_sound : forall K half powK r idx,
  findKeyIdxFastP K half powK r = Some idx ->
  idx < 2 * K - 3 /\ decodeKey K idx = r.
Proof.
  intros K half powK r idx H. unfold findKeyIdxFastP in H.
  set (cand := if N.ltb (r + 1) half then _ else _) in H.
  destruct (N.ltb cand (N.shiftl K 1 - 3)) eqn:Hlt; [|discriminate].
  destruct (N.eqb (decodeKey K cand) r) eqn:Heq; [|discriminate].
  injection H as <-.
  apply N.ltb_lt in Hlt. apply N.eqb_eq in Heq.
  rewrite N_shiftl_eq in Hlt. change (2 ^ 1) with 2 in Hlt.
  split; [clear - Hlt; lia | exact Heq].
Qed.

Local Open Scope N_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Lemma N_mod2_0_or_1 : forall n : N, n mod 2 = 0 \/ n mod 2 = 1.
Proof. intros n. rewrite <- N_land_1. destruct n as [|[p|p|]]; [left|right|left|right]; reflexivity. Qed.

Lemma N_even_div2 : forall n : N, n mod 2 = 0 -> n = 2 * (n / 2).
Proof. intros n H. pose proof (N.div_mod n 2 ltac:(lia)) as Hdm. rewrite H, N.add_0_r in Hdm. exact Hdm. Qed.

Lemma N_odd_div2 : forall n : N, n mod 2 <> 0 -> n = 2 * (n / 2) + 1.
Proof. intros n H. destruct (N_mod2_0_or_1 n) as [H0|H1]; [contradiction |]. pose proof (N.div_mod n 2 ltac:(lia)) as Hdm. rewrite H1 in Hdm. exact Hdm. Qed.

Lemma N_even_sub_14 : forall s : N, 13 <= s -> s mod 2 = 0 -> s = 14 + 2 * ((s - 14) / 2).
Proof.
  intros s Hs Hev.
  assert (H14 : 14 <= s) by (destruct (N.eq_dec s 13) as [-> | ?]; [discriminate | lia]).
  assert (Hm : (s - 14) mod 2 = 0).
  { pose proof (N_even_div2 s Hev) as H.
    replace (s - 14) with (2 * (s / 2 - 7)) by lia. rewrite N.mul_comm, N.Div0.mod_mul. reflexivity. }
  pose proof (N_even_div2 (s - 14) Hm) as H. lia.
Qed.

Lemma N_odd_sub_13 : forall s : N, 13 <= s -> s mod 2 <> 0 -> s = 13 + 2 * ((s - 13) / 2).
Proof.
  intros s Hs Hodd.
  assert (Hm : (s - 13) mod 2 = 0).
  { pose proof (N_odd_div2 s Hodd) as H.
    replace (s - 13) with (2 * (s / 2 - 6)) by lia. rewrite N.mul_comm, N.Div0.mod_mul. reflexivity. }
  pose proof (N_even_div2 (s - 13) Hm) as H. lia.
Qed.

(* ------------------------------------------------------------------ *)
(* Section 1: Bitwise & Tree462 / getT / mapT9Aux / mapTree lemmas    *)
(* ------------------------------------------------------------------ *)

Lemma N_land_pow2_eq0_testbit : forall x k : N,
  N.eqb (N.land x (2 ^ k)) 0 = negb (N.testbit x k).
Proof.
  intros x k. destruct (N.testbit x k) eqn:Hb.
  - cbn [negb]. apply N.eqb_neq. intros H0.
    assert (Ht : N.testbit (N.land x (2 ^ k)) k = false) by (rewrite H0; apply N.bits_0).
    rewrite N.land_spec, Hb, N.pow2_bits_true in Ht. discriminate.
  - cbn [negb]. apply N.eqb_eq. apply N.bits_inj_iff. intros m.
    rewrite N.land_spec, N.bits_0.
    destruct (N.eq_dec m k) as [-> | Hne].
    + rewrite Hb. reflexivity.
    + rewrite N.pow2_bits_false by lia. rewrite andb_false_r. reflexivity.
Qed.

Lemma N_land_pow2_eq0_div2 : forall j b : N,
  N.eqb (N.land j (2 ^ (b + 1))) 0 = N.eqb (N.land (j / 2) (2 ^ b)) 0.
Proof.
  intros j b. rewrite !N_land_pow2_eq0_testbit. f_equal.
  rewrite N.div2_bits. f_equal. lia.
Qed.

Lemma N_land_pow2_eq0_mod2 : forall q k : N,
  N.eqb (N.land q (2 ^ k)) 0 = N.eqb ((q / 2 ^ k) mod 2) 0.
Proof.
  intros q k. rewrite N_land_pow2_eq0_testbit.
  assert (Htb : N.testbit q k = N.odd (q / 2 ^ k)).
  { rewrite <- N.bit0_odd, <- N_shiftr_eq, N.shiftr_spec by lia. reflexivity. }
  rewrite Htb, N_odd_mod.
  destruct (N.eqb ((q / 2 ^ k) mod 2) 0) eqn:E0.
  - apply N.eqb_eq in E0. rewrite E0. reflexivity.
  - apply N.eqb_neq in E0.
    assert (H1 : (q / 2 ^ k) mod 2 = 1) by (destruct (N_mod2_0_or_1 (q / 2 ^ k)); [contradiction | assumption]).
    rewrite H1. reflexivity.
Qed.

Fixpoint getLeafD (d : nat) (k : N) (t : Tree462 (Entry * Entry)) : Entry * Entry :=
  match d with
  | O => match t with TNil => (sentE, sentE) | TNode v _ _ => v end
  | S d' =>
    match t with
    | TNil => (sentE, sentE)
    | TNode _ l r =>
      if N.eqb (N.land k (2 ^ N.of_nat d')) 0 then getLeafD d' k l else getLeafD d' k r
    end
  end.

Lemma getLeafD_nil : forall d k, getLeafD d k TNil = (sentE, sentE).
Proof. intros [|d'] k; reflexivity. Qed.

Lemma getLeafD_goJ : forall d j t,
  getLeafD (S d) (j / 2) t =
  getLeafD d (j / 2)
    (match t with
     | TNil => TNil
     | TNode _ l r => if N.eqb (N.land j (2 ^ (N.of_nat d + 1))) 0 then l else r
     end).
Proof.
  intros d j [|v l r].
  - cbn [getLeafD]. symmetry. apply getLeafD_nil.
  - cbn [getLeafD]. rewrite N_land_pow2_eq0_div2.
    destruct (N.eqb (N.land (j / 2) (2 ^ N.of_nat d)) 0); reflexivity.
Qed.

Lemma getT_ge9 : forall tbl idx,
  9 <= idx ->
  getT tbl idx =
  let v := getLeafD 9 ((idx - 9) / 2) (snd tbl) in
  if N.eqb ((idx - 9) mod 2) 0 then fst v else snd v.
Proof.
  intros [h tr] idx Hge.
  unfold getT. cbn [fst snd].
  destruct idx as [|p]; [lia |].
  assert (Hstep : forall j,
    let go (t : Tree462 (Entry * Entry)) (bit : N) : Tree462 (Entry * Entry) :=
      match t with TNil => TNil | TNode _ l r => if N.eqb (N.land j bit) 0 then l else r end in
    let t := go (go (go (go (go (go (go (go (go tr 512) 256) 128) 64) 32) 16) 8) 4) 2 in
    (match t with TNil => sentE | TNode v _ _ => if N.eqb (N.land j 1) 0 then fst v else snd v end) =
    (let v := getLeafD 9 (j / 2) tr in if N.eqb (j mod 2) 0 then fst v else snd v)).
  { intros j.
    rewrite (getLeafD_goJ 8 j tr). change (2 ^ (N.of_nat 8 + 1)) with 512.
    rewrite (getLeafD_goJ 7 j). change (2 ^ (N.of_nat 7 + 1)) with 256.
    rewrite (getLeafD_goJ 6 j). change (2 ^ (N.of_nat 6 + 1)) with 128.
    rewrite (getLeafD_goJ 5 j). change (2 ^ (N.of_nat 5 + 1)) with 64.
    rewrite (getLeafD_goJ 4 j). change (2 ^ (N.of_nat 4 + 1)) with 32.
    rewrite (getLeafD_goJ 3 j). change (2 ^ (N.of_nat 3 + 1)) with 16.
    rewrite (getLeafD_goJ 2 j). change (2 ^ (N.of_nat 2 + 1)) with 8.
    rewrite (getLeafD_goJ 1 j). change (2 ^ (N.of_nat 1 + 1)) with 4.
    rewrite (getLeafD_goJ 0 j). change (2 ^ (N.of_nat 0 + 1)) with 2.
    cbn [getLeafD]. rewrite N_land_1.
    set (t := match (match (match (match (match (match (match (match (match tr with
      | TNil => TNil | TNode _ l r => if N.eqb (N.land j 512) 0 then l else r end) with
      | TNil => TNil | TNode _ l r => if N.eqb (N.land j 256) 0 then l else r end) with
      | TNil => TNil | TNode _ l r => if N.eqb (N.land j 128) 0 then l else r end) with
      | TNil => TNil | TNode _ l r => if N.eqb (N.land j 64) 0 then l else r end) with
      | TNil => TNil | TNode _ l r => if N.eqb (N.land j 32) 0 then l else r end) with
      | TNil => TNil | TNode _ l r => if N.eqb (N.land j 16) 0 then l else r end) with
      | TNil => TNil | TNode _ l r => if N.eqb (N.land j 8) 0 then l else r end) with
      | TNil => TNil | TNode _ l r => if N.eqb (N.land j 4) 0 then l else r end) with
      | TNil => TNil | TNode _ l r => if N.eqb (N.land j 2) 0 then l else r end).
    destruct t as [|v l r].
    - destruct (N.eqb (j mod 2) 0); reflexivity.
    - reflexivity. }
  do 4 (try (destruct p as [p|p|]); try lia); apply Hstep.
Qed.

Lemma getLeafD_mkNode : forall d' q l' r',
  getLeafD (S d') q
    (match l', r' with TNil, TNil => TNil | _, _ => TNode (sentE, sentE) l' r' end) =
  if N.eqb (N.land q (2 ^ N.of_nat d')) 0 then getLeafD d' q l' else getLeafD d' q r'.
Proof.
  intros d' q [|vl ll rl] [|vr lr rr]; cbn [getLeafD];
    try reflexivity; destruct (N.eqb (N.land q (2 ^ N.of_nat d')) 0);
    symmetry; apply getLeafD_nil.
Qed.

Lemma getLeafD_mapT9Aux : forall d evalFn lastP eNew base half q t,
  (d <> 0%nat -> half = 2 ^ N.of_nat (d - 1)) ->
  base mod 2 ^ N.of_nat d = 0 ->
  base <= q -> q < base + 2 ^ N.of_nat d ->
  getLeafD d q (mapT9Aux d evalFn lastP eNew base half t) =
  if N.ltb q lastP then evalFn (fst (getLeafD d q t))
  else if N.eqb q lastP then eNew
  else (sentE, sentE).
Proof.
  induction d as [|d' IH]; intros evalFn lastP eNew base half q t Hhalf Hmod Hle Hlt.
  - change (2 ^ N.of_nat 0) with 1 in *.
    assert (Hq : q = base) by lia. subst q.
    cbn [mapT9Aux getLeafD].
    destruct (N.ltb base lastP); [reflexivity |].
    destruct (N.eqb base lastP); reflexivity.
  - cbn [mapT9Aux].
    assert (Hhalf_eq : half = 2 ^ N.of_nat d').
    { rewrite Hhalf by discriminate. f_equal. lia. }
    assert (Hpow : 2 ^ N.of_nat (S d') = 2 * 2 ^ N.of_nat d').
    { replace (N.of_nat (S d')) with (N.of_nat d' + 1) by lia. apply N_pow2_succ. }
    destruct (N.leb base lastP) eqn:Hbl.
    + rewrite getLeafD_mkNode.
      rewrite N_land_pow2_eq0_mod2.
      assert (Hhalf'_spec : d' <> 0%nat -> N.div2 half = 2 ^ N.of_nat (d' - 1)).
      { intros Hd'. rewrite Hhalf_eq, N_div2_eq.
        replace (N.of_nat d') with (N.of_nat (d' - 1) + 1) by lia.
        rewrite N_pow2_succ. apply N_mul_div_cancel_l. lia. }
      assert (Hbase_mul : base = (base / (2 * 2 ^ N.of_nat d')) * (2 * 2 ^ N.of_nat d')).
      { pose proof (N.div_mod base (2 * 2 ^ N.of_nat d') ltac:(pose proof (N_pow2_pos (N.of_nat d')); lia)) as Hdm.
        rewrite <- Hpow in Hdm. rewrite Hmod, N.add_0_r in Hdm. rewrite Hpow in Hdm.
        rewrite N.mul_comm in Hdm. exact Hdm. }
      set (c := base / (2 * 2 ^ N.of_nat d')) in *.
      set (P := 2 ^ N.of_nat d') in *.
      assert (HP : 0 < P) by (unfold P; apply N_pow2_pos).
      destruct (N.lt_ge_cases q (base + P)) as [HqL | HqR].
      * assert (Hq_div : (q / P) mod 2 = 0).
        { replace q with (P * (2 * c) + (q - base)) by (clear - Hle Hbase_mul; nia).
          rewrite N_mul_add_div_l by lia.
          rewrite N.div_small by lia. rewrite N.add_0_r, N.mul_comm, N.Div0.mod_mul. reflexivity. }
        rewrite Hq_div. cbn [N.eqb].
        assert (Ht_left : getLeafD (S d') q t = getLeafD d' q (fst match t with TNil => (TNil, TNil) | TNode _ l r => (l, r) end)).
        { destruct t as [|v l r]; [cbn [getLeafD fst]; symmetry; apply getLeafD_nil |].
          cbn [getLeafD fst]. rewrite N_land_pow2_eq0_mod2. fold P. rewrite Hq_div. reflexivity. }
        rewrite Ht_left.
        apply IH; [exact Hhalf'_spec | | lia | lia].
        rewrite Hbase_mul. replace (c * (2 * P)) with ((2 * c) * P) by nia. apply N.Div0.mod_mul.
      * assert (Hq_div : (q / P) mod 2 = 1).
        { replace q with (P * (2 * c + 1) + (q - (base + P))) by (clear - HqR Hbase_mul; nia).
          rewrite N_mul_add_div_l by lia.
          rewrite N.div_small by lia. rewrite N.add_0_r, N_mul_add_mod_l by lia. reflexivity. }
        rewrite Hq_div. cbn [N.eqb].
        assert (Ht_right : getLeafD (S d') q t = getLeafD d' q (snd match t with TNil => (TNil, TNil) | TNode _ l r => (l, r) end)).
        { destruct t as [|v l r]; [cbn [getLeafD snd]; symmetry; apply getLeafD_nil |].
          cbn [getLeafD snd]. rewrite N_land_pow2_eq0_mod2. fold P. rewrite Hq_div. reflexivity. }
        rewrite Ht_right. replace (base + half) with (base + P) by (rewrite Hhalf_eq; reflexivity).
        apply IH; [exact Hhalf'_spec | | lia | lia].
        replace (base + P) with ((2 * c + 1) * P) by (rewrite Hbase_mul; clear; nia). apply N.Div0.mod_mul.
    + apply N.leb_gt in Hbl.
      rewrite getLeafD_nil.
      rewrite (proj2 (N.ltb_ge q lastP) ltac:(lia)), (proj2 (N.eqb_neq q lastP) ltac:(lia)).
      reflexivity.
Qed.

Lemma getLeafD_mapTree : forall d k f t,
  f (sentE, sentE) = (sentE, sentE) ->
  getLeafD d k (mapTree f t) = f (getLeafD d k t).
Proof.
  induction d as [|d' IH]; intros k f [|v l r] Hsent; cbn [mapTree getLeafD];
    try (symmetry; exact Hsent); try reflexivity.
  destruct (N.eqb (N.land k (2 ^ N.of_nat d')) 0); apply IH; exact Hsent.
Qed.

Lemma maskEntry_sentE : forall maskB', maskEntry maskB' sentE = sentE.
Proof. intros maskB'. unfold maskEntry, sentE. cbn [e_s e_c e_b]. rewrite N.land_0_l. reflexivity. Qed.

Lemma getT_maskTbl : forall maskB' tbl idx,
  getT (maskTbl maskB' tbl) idx = maskEntry maskB' (getT tbl idx).
Proof.
  intros maskB' [h tr] idx.
  destruct (N.lt_ge_cases idx 9) as [Hlt | Hge].
  - assert (Hcases : idx = 0 \/ idx = 1 \/ idx = 2 \/ idx = 3 \/ idx = 4 \/
                     idx = 5 \/ idx = 6 \/ idx = 7 \/ idx = 8) by lia.
    destruct Hcases as [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]]]; reflexivity.
  - rewrite !getT_ge9 by exact Hge. cbn [maskTbl fst snd].
    rewrite getLeafD_mapTree by (cbn [fst snd]; rewrite maskEntry_sentE; reflexivity).
    destruct (N.eqb ((idx - 9) mod 2) 0); reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* Section 2: EntryOK / combB / walkRaw / walkFast / evalEntry / stepTbl *)
(* ------------------------------------------------------------------ *)

Lemma EntryOK_sent : forall K M r, EntryOK K M r sentE.
Proof. intros K M r H. exfalso. apply H. reflexivity. Qed.

Lemma EntryOK_zero : forall K M s, ValidStop K s -> EntryOK K M (decodeStop K s) (zeroE s).
Proof.
  intros K M s Hvs _. cbn [zeroE e_s e_c e_b].
  split; [exact Hvs |].
  exists 0. rewrite N.mul_0_l, N.add_0_l. split; [apply ModReach_refl | reflexivity].
Qed.

Lemma EntryOK_chkE : forall K M r e, EntryOK K M r e -> EntryOK K M r (chkE e).
Proof.
  intros K M r e H. unfold chkE.
  destruct (N.ltb (e_c e) 2048); [exact H | apply EntryOK_sent].
Qed.

Lemma EntryOK_addE : forall K M x0 x e dc db b0,
  ModReach K x0 (dc * 2 ^ K + x) b0 ->
  b0 mod 2 ^ M = db mod 2 ^ M ->
  EntryOK K M x e ->
  EntryOK K M x0 (addE (2 ^ M - 1) e dc db).
Proof.
  intros K M x0 x e dc db b0 Hmr0 Hbm0 He Hne.
  cbn [addE e_s e_c e_b] in Hne |- *.
  destruct (He Hne) as [Hvs [b1 [Hmr1 Hbm1]]].
  split; [exact Hvs |].
  exists (b0 + b1). split.
  - pose proof (ModReach_shift K dc x (e_c e * 2 ^ K + decodeStop K (e_s e)) b1 Hmr1) as Hsh.
    replace (dc * 2 ^ K + (e_c e * 2 ^ K + decodeStop K (e_s e)))
      with ((e_c e + dc) * 2 ^ K + decodeStop K (e_s e)) in Hsh by (rewrite N.mul_add_distr_r; lia).
    eapply ModReach_trans; [exact Hmr0 | exact Hsh].
  - rewrite N_land_pow2_sub1, N.Div0.mod_mod.
    rewrite N.Div0.add_mod, Hbm0, Hbm1, N.add_comm, <- N.Div0.add_mod. reflexivity.
Qed.

Lemma combB_sound : forall K M x0 x1 r e2 w,
  ModReach (K + 1) x0 (2 * 2 ^ K + r) 1 ->
  ModReach (K + 1) x1 (3 * 2 ^ K + r) 1 ->
  EntryOK K M r e2 ->
  (e_s e2 <> 1023 ->
    EntryOK (K + 1) M (decodeStop K (e_s e2)) (fst w) /\
    EntryOK (K + 1) M (2 ^ K + decodeStop K (e_s e2)) (snd w)) ->
  (e_s e2 = 1023 -> w = (sentE, sentE)) ->
  let res := combB (2 ^ M - 1) e2 w in
  EntryOK (K + 1) M x0 (fst res) /\
  EntryOK (K + 1) M x1 (snd res).
Proof.
  intros K M x0 x1 r e2 w Hst0 Hst1 He2 Hwok Hwsent.
  unfold combB.
  destruct (N.eq_dec (e_s e2) 1023) as [Hs | Hs].
  - rewrite (Hwsent Hs). cbn [fst snd].
    destruct (N.even (e_c e2)); cbn [fst snd];
      split; intros Hne; cbn [addE sentE e_s] in Hne; exfalso; exact (Hne eq_refl).
  - destruct (He2 Hs) as [_ [b2 [Hmr2 Hbm2]]].
    destruct (Hwok Hs) as [Hw1 Hw2].
    assert (Hbm : (1 + b2) mod 2 ^ M = (e_b e2 + 1) mod 2 ^ M).
    { rewrite N.add_comm, N.Div0.add_mod, Hbm2, <- N.Div0.add_mod. reflexivity. }
    assert (Hmr0 : ModReach (K + 1) x0 ((2 + e_c e2) * 2 ^ K + decodeStop K (e_s e2)) (1 + b2)).
    { pose proof (ModReach_lift K _ _ _ (ModReach_shift K 2 r _ b2 Hmr2)) as Hsh.
      replace (2 * 2 ^ K + (e_c e2 * 2 ^ K + decodeStop K (e_s e2)))
        with ((2 + e_c e2) * 2 ^ K + decodeStop K (e_s e2)) in Hsh by (rewrite N.mul_add_distr_r; lia).
      eapply ModReach_trans; [exact Hst0 | exact Hsh]. }
    assert (Hmr1 : ModReach (K + 1) x1 ((3 + e_c e2) * 2 ^ K + decodeStop K (e_s e2)) (1 + b2)).
    { pose proof (ModReach_lift K _ _ _ (ModReach_shift K 3 r _ b2 Hmr2)) as Hsh.
      replace (3 * 2 ^ K + (e_c e2 * 2 ^ K + decodeStop K (e_s e2)))
        with ((3 + e_c e2) * 2 ^ K + decodeStop K (e_s e2)) in Hsh by (rewrite N.mul_add_distr_r; lia).
      eapply ModReach_trans; [exact Hst1 | exact Hsh]. }
    rewrite N_div2_eq, N_even_mod.
    destruct (N.eqb (e_c e2 mod 2) 0) eqn:Hpar; cbn [fst snd].
    + apply N.eqb_eq in Hpar.
      pose proof (N_even_div2 (e_c e2) Hpar) as Hc_eq.
      split.
      * eapply EntryOK_addE; [| exact Hbm | exact Hw1].
        replace ((1 + e_c e2 / 2) * 2 ^ (K + 1) + decodeStop K (e_s e2))
          with ((2 + e_c e2) * 2 ^ K + decodeStop K (e_s e2))
          by (rewrite N_pow2_succ; lia).
        exact Hmr0.
      * eapply EntryOK_addE; [| exact Hbm | exact Hw2].
        replace ((1 + e_c e2 / 2) * 2 ^ (K + 1) + (2 ^ K + decodeStop K (e_s e2)))
          with ((3 + e_c e2) * 2 ^ K + decodeStop K (e_s e2))
          by (rewrite N_pow2_succ; lia).
        exact Hmr1.
    + apply N.eqb_neq in Hpar.
      pose proof (N_odd_div2 (e_c e2) Hpar) as Hc_eq.
      split.
      * eapply EntryOK_addE; [| exact Hbm | exact Hw2].
        replace ((1 + e_c e2 / 2) * 2 ^ (K + 1) + (2 ^ K + decodeStop K (e_s e2)))
          with ((2 + e_c e2) * 2 ^ K + decodeStop K (e_s e2))
          by (rewrite N_pow2_succ; lia).
        exact Hmr0.
      * eapply EntryOK_addE; [| exact Hbm | exact Hw1].
        replace ((1 + e_c e2 / 2 + 1) * 2 ^ (K + 1) + decodeStop K (e_s e2))
          with ((3 + e_c e2) * 2 ^ K + decodeStop K (e_s e2))
          by (rewrite N_pow2_succ; lia).
        exact Hmr1.
Qed.

Lemma walkRawAux_sent : forall f K maskB tK,
  walkRawAux f K maskB tK 1023 = (sentE, sentE).
Proof. intros [|f'] K maskB tK; reflexivity. Qed.

Lemma ds_even_lift : forall K m,
  m + 9 <= K ->
  decodeStop K (14 + 2 * m) = decodeStop (K + 1) (13 + 2 * m) /\
  2 ^ K + decodeStop K (14 + 2 * m) = decodeStop (K + 1) (14 + 2 * m).
Proof.
  intros K m Hm. split.
  - rewrite ds_even, ds_odd. replace (K + 1 - 1) with K by lia. reflexivity.
  - rewrite !ds_even.
    assert (Hle : 3 * 2 ^ (m + 5) <= 2 ^ K).
    { rewrite (N_pow2_split_l (m + 5) K) by lia.
      pose proof (N_pow2_le_mono 4 (K - (m + 5)) ltac:(lia)) as H4.
      change (2 ^ 4) with 16 in H4.
      pose proof (N_pow2_pos (m + 5)). nia. }
    rewrite N_pow2_succ. lia.
Qed.

Lemma walkRawAux_sound : forall f K M tK s,
  9 <= K -> K <= 364 ->
  TblSpec K M tK ->
  ValidStop K s ->
  let w := walkRawAux f K (2 ^ M - 1) tK s in
  EntryOK (K + 1) M (decodeStop K s) (fst w) /\
  EntryOK (K + 1) M (2 ^ K + decodeStop K s) (snd w).
Proof.
  induction f as [|f' IH]; intros K M tK s HK HKmax Htbl Hvs.
  - cbn [walkRawAux fst snd]. split; apply EntryOK_sent.
  - assert (Hz : forall s' x, ValidStop (K + 1) s' -> x = decodeStop (K + 1) s' ->
        EntryOK (K + 1) M x (zeroE s'))
      by (intros s' x Hvs' ->; apply EntryOK_zero; exact Hvs').
    assert (Hih_w : forall idx, idx < 2 * K - 3 ->
        e_s (getT tK idx) <> 1023 ->
        EntryOK (K + 1) M (decodeStop K (e_s (getT tK idx))) (fst (walkRawAux f' K (2 ^ M - 1) tK (e_s (getT tK idx)))) /\
        EntryOK (K + 1) M (2 ^ K + decodeStop K (e_s (getT tK idx))) (snd (walkRawAux f' K (2 ^ M - 1) tK (e_s (getT tK idx))))).
    { intros idx Hidx Hne. apply IH; [exact HK | exact HKmax | exact Htbl |].
      destruct (Htbl idx Hidx Hne) as [Hvs' _]. exact Hvs'. }
    assert (Hih_s : forall e2, e_s e2 = 1023 -> walkRawAux f' K (2 ^ M - 1) tK (e_s e2) = (sentE, sentE))
      by (intros e2 ->; apply walkRawAux_sent).
    cbn [walkRawAux].
    destruct (N.leb 13 s) eqn:H13.
    + apply N.leb_le in H13.
      rewrite N_even_mod.
      destruct (N.eqb (s mod 2) 0) eqn:Hpar.
      * apply N.eqb_eq in Hpar.
        set (m := (s - 14) / 2).
        pose proof (N_even_sub_14 s H13 Hpar) as Hs_eq; fold m in Hs_eq.
        assert (Hm : m + 9 <= K) by (unfold ValidStop in Hvs; lia).
        destruct (ds_even_lift K m Hm) as [Hd1 Hd2].
        cbn [fst snd]. split.
        -- apply Hz; [unfold ValidStop in *; lia | rewrite Hs_eq; replace (14 + 2 * m - 1) with (13 + 2 * m) by lia; exact Hd1].
        -- apply Hz; [unfold ValidStop in *; lia | rewrite Hs_eq; exact Hd2].
      * apply N.eqb_neq in Hpar.
        assert (Hs_ne : N.eqb s 1023 = false) by (apply N.eqb_neq; unfold ValidStop in Hvs; lia).
        rewrite Hs_ne.
        set (m := (s - 13) / 2).
        pose proof (N_odd_sub_13 s H13 Hpar) as Hs_eq; fold m in Hs_eq.
        assert (Hm : m + 9 <= K) by (unfold ValidStop in Hvs; lia).
        assert (Hs1 : s + 1 < 2 * K - 3) by (unfold ValidStop in Hvs; lia).
        assert (Hst0 : ModReach (K + 1) (decodeStop K s) (2 * 2 ^ K + decodeKey K (s + 1)) 1).
        { pose proof (step_sodd K 0 m HK ltac:(lia) Hm) as Hs0.
          rewrite N.mul_0_l, N.add_0_l, N.add_0_r in Hs0.
          rewrite Hs_eq. replace (13 + 2 * m + 1) with (14 + 2 * m) by lia. exact Hs0. }
        assert (Hst1 : ModReach (K + 1) (2 ^ K + decodeStop K s) (3 * 2 ^ K + decodeKey K (s + 1)) 1).
        { pose proof (step_sodd K 1 m HK ltac:(lia) Hm) as Hs1'.
          rewrite N.mul_1_l in Hs1'.
          rewrite Hs_eq. replace (13 + 2 * m + 1) with (14 + 2 * m) by lia. exact Hs1'. }
        eapply combB_sound; [exact Hst0 | exact Hst1 | apply Htbl; exact Hs1 | apply Hih_w; exact Hs1 | apply Hih_s].
    + apply N.leb_gt in H13.
      assert (Hcases : s = 0 \/ s = 1 \/ s = 2 \/ s = 3 \/ s = 4 \/ s = 5 \/ s = 6 \/
                       s = 7 \/ s = 8 \/ s = 9 \/ s = 10 \/ s = 11 \/ s = 12) by lia.
      destruct Hcases as [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]]]]]]]; cbn [fst snd].
      * (* s = 0 *)
        split; [apply Hz; [unfold ValidStop; lia | reflexivity] |].
        apply Hz; [unfold ValidStop; lia | rewrite ds_0, ds_10; replace (K + 1 - 1) with K by lia; reflexivity].
      * (* s = 1 *)
        split; [apply Hz; [unfold ValidStop; lia | reflexivity] |].
        apply Hz; [unfold ValidStop; lia | rewrite ds_1, ds_4; replace (K + 1 - 1) with K by lia; reflexivity].
      * (* s = 2 *)
        split.
        -- set (e2 := getT tK 1).
           assert (He2 : EntryOK K M (decodeKey K 1) e2) by (apply Htbl; lia).
           destruct (N.eq_dec (e_s e2) 1023) as [Hse | Hse].
           ++ rewrite (Hih_s e2 Hse).
              destruct (N.even (1 + e_c e2)); cbn [fst snd];
                intros Hne; cbn [addE sentE e_s] in Hne; exfalso; exact (Hne eq_refl).
           ++ destruct (He2 Hse) as [_ [b2 [Hmr2 Hbm2]]].
              destruct (Hih_w 1 ltac:(lia) Hse) as [Hw1 Hw2]. fold e2 in Hw1, Hw2.
              assert (Hbm : (1 + b2) mod 2 ^ M = (e_b e2 + 1) mod 2 ^ M)
                by (rewrite N.add_comm, N.Div0.add_mod, Hbm2, <- N.Div0.add_mod; reflexivity).
              assert (Hmr0 : ModReach (K + 1) (decodeStop K 2) ((3 + e_c e2) * 2 ^ K + decodeStop K (e_s e2)) (1 + b2)).
              { pose proof (ModReach_lift K _ _ _ (ModReach_shift K 3 (decodeKey K 1) _ b2 Hmr2)) as Hsh.
                replace (3 * 2 ^ K + (e_c e2 * 2 ^ K + decodeStop K (e_s e2)))
                  with ((3 + e_c e2) * 2 ^ K + decodeStop K (e_s e2)) in Hsh by (rewrite N.mul_add_distr_r; lia).
                eapply ModReach_trans; [apply step_s2_0; exact HK | exact Hsh]. }
              rewrite N_div2_eq, N_even_mod.
              destruct (N.eqb ((1 + e_c e2) mod 2) 0) eqn:Hpar.
              ** apply N.eqb_eq in Hpar.
                 pose proof (N_even_div2 (1 + e_c e2) Hpar) as Ht_eq.
                 eapply EntryOK_addE; [| exact Hbm | exact Hw1].
                 replace ((1 + (1 + e_c e2) / 2) * 2 ^ (K + 1) + decodeStop K (e_s e2))
                   with ((3 + e_c e2) * 2 ^ K + decodeStop K (e_s e2))
                   by (rewrite N_pow2_succ; nia).
                 exact Hmr0.
              ** apply N.eqb_neq in Hpar.
                 pose proof (N_odd_div2 (1 + e_c e2) Hpar) as Ht_eq.
                 eapply EntryOK_addE; [| exact Hbm | exact Hw2].
                 replace ((1 + (1 + e_c e2) / 2) * 2 ^ (K + 1) + (2 ^ K + decodeStop K (e_s e2)))
                   with ((3 + e_c e2) * 2 ^ K + decodeStop K (e_s e2))
                   by (rewrite N_pow2_succ; nia).
                 exact Hmr0.
        -- apply Hz; [unfold ValidStop; lia |].
           rewrite ds_2, ds_5. replace (K + 1 - 4) with (K - 3) by lia.
           rewrite (N_pow2_split_l 3 K) by lia. change (2 ^ 3) with 8. lia.
      * (* s = 3 *)
        split.
        -- apply Hz; [unfold ValidStop; lia | rewrite ds_3, ds_2; replace (K + 1 - 3) with (K - 2) by lia; reflexivity].
        -- apply Hz; [unfold ValidStop; lia | rewrite ds_3, ds_6; replace (K + 1 - 3) with (K - 2) by lia;
             rewrite (N_pow2_split_l 2 K) by lia; change (2 ^ 2) with 4; lia].
      * (* s = 4 *)
        split.
        -- apply Hz; [unfold ValidStop; lia | rewrite ds_4, ds_3; replace (K + 1 - 2) with (K - 1) by lia; reflexivity].
        -- apply Hz; [unfold ValidStop; lia | rewrite ds_4, ds_7; replace (K + 1 - 2) with (K - 1) by lia;
             rewrite (N_pow2_split_l 1 K) by lia; change (2 ^ 1) with 2; lia].
      * (* s = 5 *)
        assert (Hst0 : ModReach (K + 1) (decodeStop K 5) (2 * 2 ^ K + decodeKey K 0) 1)
          by (pose proof (step_s5 K 0 HK ltac:(lia)) as H; rewrite N.mul_0_l, N.add_0_l, N.add_0_r in H; exact H).
        assert (Hst1 : ModReach (K + 1) (2 ^ K + decodeStop K 5) (3 * 2 ^ K + decodeKey K 0) 1)
          by (pose proof (step_s5 K 1 HK ltac:(lia)) as H; rewrite N.mul_1_l in H; exact H).
        eapply combB_sound; [exact Hst0 | exact Hst1 | apply Htbl; lia | apply Hih_w; lia | apply Hih_s].
      * (* s = 6 *)
        rewrite N_shiftl_eq. change (2 ^ 1) with 2.
        replace ((K - 8) * 2) with (2 * (K - 8)) by lia.
        split.
        -- apply Hz; [unfold ValidStop; lia |].
           rewrite ds_6, ds_odd. replace (K + 1 - 1) with K by lia.
           replace (K - 8 + 5) with (K - 3) by lia.
           rewrite (N_pow2_split_l 3 K) by lia. change (2 ^ 3) with 8. lia.
        -- replace (13 + 2 * (K - 8) + 1) with (14 + 2 * (K - 8)) by lia.
           apply Hz; [unfold ValidStop; lia |].
           rewrite ds_6, ds_even. replace (K - 8 + 5) with (K - 3) by lia.
           rewrite N_pow2_succ, (N_pow2_split_l 3 K) by lia. change (2 ^ 3) with 8. lia.
      * (* s = 7 *)
        split.
        -- apply Hz; [unfold ValidStop; lia | rewrite ds_7, ds_8; replace (K + 1 - 3) with (K - 2) by lia; reflexivity].
        -- apply Hz; [unfold ValidStop; lia | rewrite ds_7, ds_9; replace (K + 1 - 3) with (K - 2) by lia;
             rewrite (N_pow2_split_l 2 K) by lia; change (2 ^ 2) with 4; lia].
      * (* s = 8 *)
        assert (Hst0 : ModReach (K + 1) (decodeStop K 8) (2 * 2 ^ K + decodeKey K 3) 1)
          by (rewrite ds_8, dk_3; pose proof (step_s89 K 0 3 HK ltac:(lia) (or_introl eq_refl)) as H; rewrite N.mul_0_l, N.add_0_l, N.add_0_r in H; exact H).
        assert (Hst1 : ModReach (K + 1) (2 ^ K + decodeStop K 8) (3 * 2 ^ K + decodeKey K 3) 1)
          by (rewrite ds_8, dk_3; pose proof (step_s89 K 1 3 HK ltac:(lia) (or_introl eq_refl)) as H; rewrite N.mul_1_l in H; exact H).
        eapply combB_sound; [exact Hst0 | exact Hst1 | apply Htbl; lia | apply Hih_w; lia | apply Hih_s].
      * (* s = 9 *)
        assert (Hst0 : ModReach (K + 1) (decodeStop K 9) (2 * 2 ^ K + decodeKey K 7) 1)
          by (rewrite ds_9, dk_7; pose proof (step_s89 K 0 7 HK ltac:(lia) (or_intror eq_refl)) as H; rewrite N.mul_0_l, N.add_0_l, N.add_0_r in H; exact H).
        assert (Hst1 : ModReach (K + 1) (2 ^ K + decodeStop K 9) (3 * 2 ^ K + decodeKey K 7) 1)
          by (rewrite ds_9, dk_7; pose proof (step_s89 K 1 7 HK ltac:(lia) (or_intror eq_refl)) as H; rewrite N.mul_1_l in H; exact H).
        eapply combB_sound; [exact Hst0 | exact Hst1 | apply Htbl; lia | apply Hih_w; lia | apply Hih_s].
      * (* s = 10 *)
        assert (Hst0 : ModReach (K + 1) (decodeStop K 10) (2 * 2 ^ K + decodeKey K 10) 1)
          by (pose proof (step_s10 K 0 HK ltac:(lia)) as H; rewrite N.mul_0_l, N.add_0_l, N.add_0_r in H; exact H).
        assert (Hst1 : ModReach (K + 1) (2 ^ K + decodeStop K 10) (3 * 2 ^ K + decodeKey K 10) 1)
          by (pose proof (step_s10 K 1 HK ltac:(lia)) as H; rewrite N.mul_1_l in H; exact H).
        eapply combB_sound; [exact Hst0 | exact Hst1 | apply Htbl; lia | apply Hih_w; lia | apply Hih_s].
      * (* s = 11 *)
        assert (Hst0 : ModReach (K + 1) (decodeStop K 11) (2 * 2 ^ K + decodeKey K 12) 1)
          by (pose proof (step_s11 K 0 HK ltac:(lia)) as H; rewrite N.mul_0_l, N.add_0_l, N.add_0_r in H; exact H).
        assert (Hst1 : ModReach (K + 1) (2 ^ K + decodeStop K 11) (3 * 2 ^ K + decodeKey K 12) 1)
          by (pose proof (step_s11 K 1 HK ltac:(lia)) as H; rewrite N.mul_1_l in H; exact H).
        eapply combB_sound; [exact Hst0 | exact Hst1 | apply Htbl; lia | apply Hih_w; lia | apply Hih_s].
      * (* s = 12 *)
        split.
        -- apply Hz; [unfold ValidStop; lia | rewrite ds_12, ds_11; replace (K + 1 - 1) with K by lia; reflexivity].
        -- apply Hz; [unfold ValidStop; lia | rewrite ds_12, ds_12, N_pow2_succ;
             pose proof (N_pow2_le_mono 9 K HK); change (2 ^ 9) with 512 in H; lia].
Qed.

Lemma walkFastAux_sent : forall f K maskB tK wc,
  walkFastAux f K maskB tK wc 1023 = (sentE, sentE).
Proof. intros [|f'] K maskB tK wc; reflexivity. Qed.

Lemma walkFastAux_sound : forall f K M tK wc s,
  9 <= K -> K <= 364 ->
  TblSpec K M tK ->
  wc = mkWC (walkRaw K (2 ^ M - 1) tK 2) (walkRaw K (2 ^ M - 1) tK 5)
            (walkRaw K (2 ^ M - 1) tK 8) (walkRaw K (2 ^ M - 1) tK 9)
            (walkRaw K (2 ^ M - 1) tK 10) (walkRaw K (2 ^ M - 1) tK 11) ->
  ValidStop K s ->
  let w := walkFastAux f K (2 ^ M - 1) tK wc s in
  EntryOK (K + 1) M (decodeStop K s) (fst w) /\
  EntryOK (K + 1) M (2 ^ K + decodeStop K s) (snd w).
Proof.
  induction f as [|f' IH]; intros K M tK wc s HK HKmax Htbl Hwc Hvs.
  - cbn [walkFastAux fst snd]. split; apply EntryOK_sent.
  - assert (Hraw : forall s0, ValidStop K s0 ->
        EntryOK (K + 1) M (decodeStop K s0) (fst (walkRaw K (2 ^ M - 1) tK s0)) /\
        EntryOK (K + 1) M (2 ^ K + decodeStop K s0) (snd (walkRaw K (2 ^ M - 1) tK s0)))
      by (intros s0 Hs0; apply walkRawAux_sound; assumption).
    cbn [walkFastAux].
    destruct (N.leb 13 s) eqn:H13.
    + apply N.leb_le in H13.
      rewrite N_even_mod.
      destruct (N.eqb (s mod 2) 0) eqn:Hpar.
      * apply N.eqb_eq in Hpar.
        set (m := (s - 14) / 2).
        pose proof (N_even_sub_14 s H13 Hpar) as Hs_eq; fold m in Hs_eq.
        assert (Hm : m + 9 <= K) by (unfold ValidStop in Hvs; lia).
        destruct (ds_even_lift K m Hm) as [Hd1 Hd2].
        cbn [fst snd]. split.
        -- rewrite Hs_eq, Hd1. replace (14 + 2 * m - 1) with (13 + 2 * m) by lia. apply EntryOK_zero. unfold ValidStop in *; lia.
        -- rewrite Hs_eq, Hd2. apply EntryOK_zero. unfold ValidStop in *; lia.
      * apply N.eqb_neq in Hpar.
        assert (Hs_ne : N.eqb s 1023 = false) by (apply N.eqb_neq; unfold ValidStop in Hvs; lia).
        rewrite Hs_ne.
        set (m := (s - 13) / 2).
        pose proof (N_odd_sub_13 s H13 Hpar) as Hs_eq; fold m in Hs_eq.
        assert (Hm : m + 9 <= K) by (unfold ValidStop in Hvs; lia).
        assert (Hs1 : s + 1 < 2 * K - 3) by (unfold ValidStop in Hvs; lia).
        assert (Hst0 : ModReach (K + 1) (decodeStop K s) (2 * 2 ^ K + decodeKey K (s + 1)) 1).
        { pose proof (step_sodd K 0 m HK ltac:(lia) Hm) as Hs0.
          rewrite N.mul_0_l, N.add_0_l, N.add_0_r in Hs0.
          rewrite Hs_eq. replace (13 + 2 * m + 1) with (14 + 2 * m) by lia. exact Hs0. }
        assert (Hst1 : ModReach (K + 1) (2 ^ K + decodeStop K s) (3 * 2 ^ K + decodeKey K (s + 1)) 1).
        { pose proof (step_sodd K 1 m HK ltac:(lia) Hm) as Hs1'.
          rewrite N.mul_1_l in Hs1'.
          rewrite Hs_eq. replace (13 + 2 * m + 1) with (14 + 2 * m) by lia. exact Hs1'. }
        eapply combB_sound; [exact Hst0 | exact Hst1 | apply Htbl; exact Hs1 | |].
        -- intros Hne. apply IH; [exact HK | exact HKmax | exact Htbl | exact Hwc |].
           destruct (Htbl (s + 1) Hs1 Hne) as [Hvs' _]. exact Hvs'.
        -- intros ->. apply walkFastAux_sent.
    + apply N.leb_gt in H13.
      assert (Hcases : s = 0 \/ s = 1 \/ s = 2 \/ s = 3 \/ s = 4 \/ s = 5 \/ s = 6 \/
                       s = 7 \/ s = 8 \/ s = 9 \/ s = 10 \/ s = 11 \/ s = 12) by lia.
      subst wc.
      destruct Hcases as [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]]]]]]];
        try (apply Hraw; unfold ValidStop; lia).
Qed.

Lemma evalEntry_sound : forall K M tK wc r e,
  9 <= K -> K <= 364 ->
  TblSpec K M tK ->
  wc = mkWC (walkRaw K (2 ^ M - 1) tK 2) (walkRaw K (2 ^ M - 1) tK 5)
            (walkRaw K (2 ^ M - 1) tK 8) (walkRaw K (2 ^ M - 1) tK 9)
            (walkRaw K (2 ^ M - 1) tK 10) (walkRaw K (2 ^ M - 1) tK 11) ->
  EntryOK K M r e ->
  let res := evalEntry K (2 ^ M - 1) tK wc e in
  EntryOK (K + 1) M r (fst res) /\
  EntryOK (K + 1) M (2 ^ K + r) (snd res).
Proof.
  intros K M tK wc r e HK HKmax Htbl Hwc He.
  assert (HdoW :
    let dc := N.div2 (e_c e) in
    let w := walkFast K (2 ^ M - 1) tK wc (e_s e) in
    let p := if N.even (e_c e)
             then (chkE (addE (2 ^ M - 1) (fst w) dc (e_b e)), chkE (addE (2 ^ M - 1) (snd w) dc (e_b e)))
             else (chkE (addE (2 ^ M - 1) (snd w) dc (e_b e)), chkE (addE (2 ^ M - 1) (fst w) (dc + 1) (e_b e))) in
    EntryOK (K + 1) M r (fst p) /\ EntryOK (K + 1) M (2 ^ K + r) (snd p)).
  { cbn zeta.
    destruct (N.eq_dec (e_s e) 1023) as [Hs | Hs].
    - rewrite Hs. unfold walkFast. rewrite walkFastAux_sent.
      destruct (N.even (e_c e)); cbn [fst snd];
        split; apply EntryOK_chkE; intros Hne; cbn [addE sentE e_s] in Hne; exfalso; exact (Hne eq_refl).
    - destruct (He Hs) as [Hvs [b1 [Hmr1 Hbm1]]].
      destruct (walkFastAux_sound 16 K M tK wc (e_s e) HK HKmax Htbl Hwc Hvs) as [Hw1 Hw2].
      fold (walkFast K (2 ^ M - 1) tK wc (e_s e)) in Hw1, Hw2.
      pose proof (ModReach_lift K _ _ _ Hmr1) as Hmr0.
      assert (Hmr_1 : ModReach (K + 1) (2 ^ K + r) ((e_c e + 1) * 2 ^ K + decodeStop K (e_s e)) b1).
      { pose proof (ModReach_lift K _ _ _ (ModReach_shift K 1 r _ b1 Hmr1)) as Hsh.
        rewrite N.mul_1_l in Hsh.
        replace (2 ^ K + (e_c e * 2 ^ K + decodeStop K (e_s e)))
          with ((e_c e + 1) * 2 ^ K + decodeStop K (e_s e)) in Hsh by (rewrite N.mul_add_distr_r; lia).
        exact Hsh. }
      rewrite N_div2_eq, N_even_mod.
      destruct (N.eqb (e_c e mod 2) 0) eqn:Hpar; cbn [fst snd].
      + apply N.eqb_eq in Hpar.
        pose proof (N_even_div2 (e_c e) Hpar) as Hc_eq.
        split; apply EntryOK_chkE.
        * eapply EntryOK_addE; [| exact Hbm1 | exact Hw1].
          replace ((e_c e / 2) * 2 ^ (K + 1) + decodeStop K (e_s e))
            with (e_c e * 2 ^ K + decodeStop K (e_s e)) by (rewrite N_pow2_succ; lia).
          exact Hmr0.
        * eapply EntryOK_addE; [| exact Hbm1 | exact Hw2].
          replace ((e_c e / 2) * 2 ^ (K + 1) + (2 ^ K + decodeStop K (e_s e)))
            with ((e_c e + 1) * 2 ^ K + decodeStop K (e_s e)) by (rewrite N_pow2_succ; lia).
          exact Hmr_1.
      + apply N.eqb_neq in Hpar.
        pose proof (N_odd_div2 (e_c e) Hpar) as Hc_eq.
        split; apply EntryOK_chkE.
        * eapply EntryOK_addE; [| exact Hbm1 | exact Hw2].
          replace ((e_c e / 2) * 2 ^ (K + 1) + (2 ^ K + decodeStop K (e_s e)))
            with (e_c e * 2 ^ K + decodeStop K (e_s e)) by (rewrite N_pow2_succ; lia).
          exact Hmr0.
        * eapply EntryOK_addE; [| exact Hbm1 | exact Hw1].
          replace ((e_c e / 2 + 1) * 2 ^ (K + 1) + decodeStop K (e_s e))
            with ((e_c e + 1) * 2 ^ K + decodeStop K (e_s e)) by (rewrite N_pow2_succ; lia).
          exact Hmr_1. }
  unfold evalEntry.
  destruct (N.leb 14 (e_s e)) eqn:H14; [| exact HdoW].
  destruct (N.even (e_s e)) eqn:Hev; [| exact HdoW].
  apply N.leb_le in H14. rewrite N_even_mod in Hev. apply N.eqb_eq in Hev.
  assert (Hs_ne : e_s e <> 1023) by (intro H; rewrite H in Hev; discriminate).
  destruct (He Hs_ne) as [Hvs [b1 [Hmr1 Hbm1]]].
  set (m := (e_s e - 14) / 2).
  pose proof (N_even_sub_14 (e_s e) ltac:(lia) Hev) as Hs_eq; fold m in Hs_eq.
  assert (Hm : m + 9 <= K) by (unfold ValidStop in Hvs; lia).
  destruct (ds_even_lift K m Hm) as [Hd1 Hd2].
  rewrite <- Hs_eq in Hd1, Hd2.
  assert (Hs1_eq : 13 + 2 * m = e_s e - 1) by lia.
  rewrite Hs1_eq in Hd1.
  pose proof (ModReach_lift K _ _ _ Hmr1) as Hmr0.
  assert (Hmr_1 : ModReach (K + 1) (2 ^ K + r) ((e_c e + 1) * 2 ^ K + decodeStop K (e_s e)) b1).
  { pose proof (ModReach_lift K _ _ _ (ModReach_shift K 1 r _ b1 Hmr1)) as Hsh.
    rewrite N.mul_1_l in Hsh.
    replace (2 ^ K + (e_c e * 2 ^ K + decodeStop K (e_s e)))
      with ((e_c e + 1) * 2 ^ K + decodeStop K (e_s e)) in Hsh by (rewrite N.mul_add_distr_r; lia).
    exact Hsh. }
  rewrite N_div2_eq, N_even_mod.
  destruct (N.eqb (e_c e mod 2) 0) eqn:Hpar; cbn [fst snd].
  - apply N.eqb_eq in Hpar.
    pose proof (N_even_div2 (e_c e) Hpar) as Hc_eq.
    split; apply EntryOK_chkE; intros _; cbn [e_s e_c e_b].
    + split; [unfold ValidStop in *; lia |].
      exists b1. split; [| exact Hbm1].
      replace ((e_c e / 2) * 2 ^ (K + 1) + decodeStop (K + 1) (e_s e - 1))
        with (e_c e * 2 ^ K + decodeStop K (e_s e)) by (rewrite <- Hd1, N_pow2_succ; lia).
      exact Hmr0.
    + split; [unfold ValidStop in *; lia |].
      exists b1. split; [| exact Hbm1].
      replace ((e_c e / 2) * 2 ^ (K + 1) + decodeStop (K + 1) (e_s e))
        with ((e_c e + 1) * 2 ^ K + decodeStop K (e_s e)) by (rewrite <- Hd2, N_pow2_succ; lia).
      exact Hmr_1.
  - apply N.eqb_neq in Hpar.
    pose proof (N_odd_div2 (e_c e) Hpar) as Hc_eq.
    split; apply EntryOK_chkE; intros _; cbn [e_s e_c e_b].
    + split; [unfold ValidStop in *; lia |].
      exists b1. split; [| exact Hbm1].
      replace ((e_c e / 2) * 2 ^ (K + 1) + decodeStop (K + 1) (e_s e))
        with (e_c e * 2 ^ K + decodeStop K (e_s e)) by (rewrite <- Hd2, N_pow2_succ; lia).
      exact Hmr0.
    + split; [unfold ValidStop in *; lia |].
      exists b1. split; [| exact Hbm1].
      replace ((e_c e / 2 + 1) * 2 ^ (K + 1) + decodeStop (K + 1) (e_s e - 1))
        with ((e_c e + 1) * 2 ^ K + decodeStop K (e_s e)) by (rewrite <- Hd1, N_pow2_succ; lia).
      exact Hmr_1.
Qed.

Lemma stepTbl_sound : forall K M tK wc,
  9 <= K -> K <= 364 ->
  TblSpec K M tK ->
  wc = mkWC (walkRaw K (2 ^ M - 1) tK 2) (walkRaw K (2 ^ M - 1) tK 5)
            (walkRaw K (2 ^ M - 1) tK 8) (walkRaw K (2 ^ M - 1) tK 9)
            (walkRaw K (2 ^ M - 1) tK 10) (walkRaw K (2 ^ M - 1) tK 11) ->
  TblSpec (K + 1) M (stepTbl K (2 ^ M - 1) tK wc).
Proof.
  intros K M [h tr] wc HK HKmax Htbl Hwc idx Hidx.
  assert (Heval : forall r e, EntryOK K M r e ->
      EntryOK (K + 1) M r (fst (evalEntry K (2 ^ M - 1) (h, tr) wc e)) /\
      EntryOK (K + 1) M (2 ^ K + r) (snd (evalEntry K (2 ^ M - 1) (h, tr) wc e)))
    by (intros r e He; apply evalEntry_sound; assumption).
  destruct (N.lt_ge_cases idx 9) as [H9 | H9].
  - assert (Hcases : idx = 0 \/ idx = 1 \/ idx = 2 \/ idx = 3 \/ idx = 4 \/
                     idx = 5 \/ idx = 6 \/ idx = 7 \/ idx = 8) by lia.
    destruct Hcases as [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]]]; unfold stepTbl; cbn [getT fst snd h0 h1 h2 h3 h4 h5 h6 h7 h8].
    + rewrite dk_0. replace (K + 1 - 4) with (K - 3) by lia. rewrite <- dk_1.
      exact (proj1 (Heval _ _ (Htbl 1 ltac:(lia)))).
    + rewrite dk_1. replace (K + 1 - 3) with (K - 2) by lia. rewrite <- dk_2.
      exact (proj1 (Heval _ _ (Htbl 2 ltac:(lia)))).
    + rewrite dk_2. replace (K + 1 - 2) with (K - 1) by lia. rewrite <- dk_4.
      exact (proj1 (Heval _ _ (Htbl 4 ltac:(lia)))).
    + rewrite dk_3. replace (K + 1 - 3) with (K - 2) by lia. rewrite <- dk_6.
      exact (proj1 (Heval _ _ (Htbl 6 ltac:(lia)))).
    + rewrite dk_4. replace (K + 1 - 1) with K by lia. rewrite <- dk_8.
      exact (proj1 (Heval _ _ (Htbl 8 ltac:(lia)))).
    + rewrite dk_5.
      replace (5 * 2 ^ (K + 1 - 3) - 1) with (2 ^ K + decodeKey K 2)
        by (rewrite dk_2; replace (K + 1 - 3) with (K - 2) by lia; rewrite (N_pow2_split_l 2 K) by lia; change (2 ^ 2) with 4; pose proof (N_pow2_ge1 (K - 2)); lia).
      exact (proj2 (Heval _ _ (Htbl 2 ltac:(lia)))).
    + rewrite dk_6.
      replace (3 * 2 ^ (K + 1 - 2) - 1) with (2 ^ K + decodeKey K 4)
        by (rewrite dk_4; replace (K + 1 - 2) with (K - 1) by lia; rewrite (N_pow2_split_l 1 K) by lia; change (2 ^ 1) with 2; pose proof (N_pow2_ge1 (K - 1)); lia).
      exact (proj2 (Heval _ _ (Htbl 4 ltac:(lia)))).
    + rewrite dk_7.
      replace (7 * 2 ^ (K + 1 - 3) - 1) with (2 ^ K + decodeKey K 6)
        by (rewrite dk_6; replace (K + 1 - 3) with (K - 2) by lia; rewrite (N_pow2_split_l 2 K) by lia; change (2 ^ 2) with 4; pose proof (N_pow2_ge1 (K - 2)); lia).
      exact (proj2 (Heval _ _ (Htbl 6 ltac:(lia)))).
    + rewrite dk_8.
      replace (2 ^ (K + 1) - 1) with (2 ^ K + decodeKey K 8)
        by (rewrite dk_8, N_pow2_succ; pose proof (N_pow2_ge1 K); lia).
      exact (proj2 (Heval _ _ (Htbl 8 ltac:(lia)))).
  - rewrite getT_ge9 by exact H9. unfold stepTbl. cbn [fst snd].
    set (j := idx - 9). set (q := j / 2).
    assert (Hq_le : q <= K - 6) by (pose proof (N.div_mod j 2 ltac:(lia)); destruct (N_mod2_0_or_1 j); unfold q, j in *; lia).
    assert (Hq_lt512 : q < 2 ^ N.of_nat 9) by (change (2 ^ N.of_nat 9) with 512; lia).
    rewrite getLeafD_mapT9Aux by (try reflexivity; try lia; intros _; reflexivity).
    destruct (N.ltb q (K - 6)) eqn:Hq_lt.
    + apply N.ltb_lt in Hq_lt.
      assert (Hget_old : getT (h, tr) (9 + 2 * q) = fst (getLeafD 9 q tr)).
      { rewrite getT_ge9 by lia. cbn [snd].
        replace (9 + 2 * q - 9) with (2 * q) by lia.
        rewrite N_mul_div_cancel_l by lia.
        rewrite N.mul_comm, N.Div0.mod_mul. reflexivity. }
      pose proof (Heval (decodeKey K (9 + 2 * q)) (fst (getLeafD 9 q tr))
        ltac:(rewrite <- Hget_old; apply Htbl; lia)) as [Hok1 Hok2].
      destruct (N.eqb (j mod 2) 0) eqn:Hpar.
      * apply N.eqb_eq in Hpar.
        assert (Hidx_eq : idx = 9 + 2 * q) by (pose proof (N_even_div2 j Hpar); unfold q, j in *; lia).
        rewrite Hidx_eq, dk_lo, <- (dk_lo K q). exact Hok1.
      * apply N.eqb_neq in Hpar.
        assert (Hidx_eq : idx = 10 + 2 * q) by (pose proof (N_odd_div2 j Hpar); unfold q, j in *; lia).
        rewrite Hidx_eq, dk_hi. replace (K + 1 - 1) with K by lia.
        replace (2 ^ K + 5 * 2 ^ (3 + q) - 1) with (2 ^ K + decodeKey K (9 + 2 * q))
          by (rewrite dk_lo; pose proof (N_pow2_ge1 (3 + q)); lia).
        exact Hok2.
    + apply N.ltb_ge in Hq_lt.
      assert (Hq_eq : q = K - 6) by lia.
      rewrite (proj2 (N.eqb_eq q (K - 6)) Hq_eq).
      pose proof (Heval (decodeKey K 5) (h5 h) (Htbl 5 ltac:(lia))) as [Hok1 Hok2].
      destruct (N.eqb (j mod 2) 0) eqn:Hpar.
      * apply N.eqb_eq in Hpar.
        assert (Hidx_eq : idx = 9 + 2 * (K - 6)) by (pose proof (N_even_div2 j Hpar); unfold q, j in *; lia).
        rewrite Hidx_eq, dk_lo. replace (3 + (K - 6)) with (K - 3) by lia. rewrite <- dk_5. exact Hok1.
      * apply N.eqb_neq in Hpar.
        assert (Hidx_eq : idx = 10 + 2 * (K - 6)) by (pose proof (N_odd_div2 j Hpar); unfold q, j in *; lia).
        rewrite Hidx_eq, dk_hi. replace (K + 1 - 1) with K by lia.
        replace (3 + (K - 6)) with (K - 3) by lia.
        replace (2 ^ K + 5 * 2 ^ (K - 3) - 1) with (2 ^ K + decodeKey K 5)
          by (rewrite dk_5; pose proof (N_pow2_ge1 (K - 3)); lia).
        exact Hok2.
Qed.

(* ------------------------------------------------------------------ *)
(* Section 3: handoffOne, splitLiftUps, stepDownOneK, masking, chunks *)
(* ------------------------------------------------------------------ *)

Lemma handoffOne_sound : forall K M u,
  UpOK K M u -> DownOK M (handoffOne K u).
Proof.
  intros K M u [HL [Hx0 [HKk0 [Hk0L [HMjM Hsc]]]]].
  assert (Htriv : DownOK M (mkDown (u_id u) (u_L u) (u_x0 u) (u_Mj u) (u_x0 u) 0)).
  { unfold DownOK; cbn [d_L d_Mj d_cur d_x0 d_bm].
    repeat split; try assumption. exists 0. split; [apply ReachA_refl | reflexivity]. }
  unfold handoffOne.
  destruct (N.eqb (u_sc u) 1023) eqn:H1023; [exact Htriv |].
  apply N.eqb_neq in H1023.
  destruct (Hsc H1023) as [_ [b [Hmr Hbm]]].
  rewrite !N_shiftl_eq, !N_shiftr_eq, !N.mul_1_l.
  set (cur1 := (u_x0 u / 2 ^ K + u_c u) * 2 ^ K + decodeStop K (u_sc u)).
  destruct (N.ltb cur1 (2 ^ u_L u)) eqn:Hlt; [| exact Htriv].
  apply N.ltb_lt in Hlt.
  assert (Hcur1 : cur1 = (u_x0 u / 2 ^ K) * 2 ^ K + (u_c u * 2 ^ K + decodeStop K (u_sc u)))
    by (unfold cur1; rewrite N.mul_add_distr_r; lia).
  rewrite Hcur1 in Hlt |- *.
  pose proof (Hmr (u_L u) ltac:(lia) (u_x0 u / 2 ^ K) Hlt) as Hr1.
  rewrite <- N_div_mod_decomp' in Hr1 by apply N_pow2_neq0.
  cbn zeta. rewrite !N_land_pow2_sub1.
  assert (Hbm1 : b mod 2 ^ u_Mj u = (u_bm u mod 2 ^ u_Mj u) mod 2 ^ u_Mj u).
  { rewrite N.Div0.mod_mod. eapply N_mod_pow_of_le; [exact HMjM | exact Hbm]. }
  rewrite stepAFastK_eq_stepA by lia.
  destruct (stepA (u_L u) ((u_x0 u / 2 ^ K) * 2 ^ K + (u_c u * 2 ^ K + decodeStop K (u_sc u)))) as [nx|] eqn:Hst.
  - unfold DownOK; cbn [d_L d_Mj d_cur d_x0 d_bm].
    destruct (stepA_ge_add2 _ _ _ Hst) as [_ Hnx_lt].
    repeat split; try assumption.
    exists (b + 1). split.
    + eapply ReachA_trans; [exact Hr1 | apply ReachA_step; exact Hst].
    + try rewrite !N_land_pow2_sub1. rewrite N.Div0.mod_mod.
      rewrite N.Div0.add_mod, Hbm1, N.Div0.mod_mod. symmetry.
      rewrite N.Div0.add_mod, N.Div0.mod_mod. reflexivity.
  - unfold DownOK; cbn [d_L d_Mj d_cur d_x0 d_bm].
    repeat split; try assumption. exists b. split; [exact Hr1 | try rewrite !N_land_pow2_sub1; exact Hbm1].
Qed.

Lemma splitLiftUps_sound : forall K M wk ups,
  (forall s, ValidStop K s ->
    EntryOK (K + 1) M (decodeStop K s) (fst (wk s)) /\
    EntryOK (K + 1) M (2 ^ K + decodeStop K s) (snd (wk s))) ->
  wk 1023 = (sentE, sentE) ->
  (forall u, In u ups -> UpOK K M u) ->
  let sp := splitLiftUps K (2 ^ M - 1) wk ups in
  (forall d, In d (fst sp) -> DownOK M d) /\
  (forall u, In u (snd sp) -> UpOK (K + 1) M u).
Proof.
  intros K M wk ups Hwk Hwk1023.
  induction ups as [|u tl IH]; intros Hups.
  - cbn [splitLiftUps fst snd]. split; intros ? [].
  - assert (Hu : UpOK K M u) by (apply Hups; left; reflexivity).
    destruct (IH (fun v Hv => Hups v (or_intror Hv))) as [IH1 IH2].
    cbn [splitLiftUps].
    destruct (N.eqb (u_k0 u) K) eqn:Hk0; cbn [fst snd].
    + split; [| exact IH2].
      intros d [<- | Hd]; [apply handoffOne_sound; exact Hu | apply IH1; exact Hd].
    + apply N.eqb_neq in Hk0.
      split; [exact IH1 |].
      intros v [<- | Hv]; [| apply IH2; exact Hv].
      destruct Hu as [HL [Hx0 [HKk0 [Hk0L [HMjM Hsc]]]]].
      unfold UpOK; cbn zeta; cbn [u_L u_x0 u_k0 u_Mj u_sc u_c u_bm].
      split; [exact HL | split; [exact Hx0 | split; [lia | split; [exact Hk0L | split; [exact HMjM |]]]]].
      intros Hsp.
      destruct (N.eq_dec (u_sc u) 1023) as [Hs1023 | Hs1023].
      * rewrite Hs1023, Hwk1023 in Hsp.
        destruct (N.even _); cbn [fst snd sentE e_s] in Hsp; exfalso; exact (Hsp eq_refl).
      * destruct (Hsc Hs1023) as [Hvs [b1 [Hmr1 Hbm1]]].
        destruct (Hwk (u_sc u) Hvs) as [Hw1 Hw2].
        set (hb := (u_x0 u / 2 ^ K) mod 2).
        assert (Hhb : N.land (N.shiftr (u_x0 u) K) 1 = hb) by (rewrite N_land_1, N_shiftr_eq; reflexivity).
        rewrite Hhb in Hsp |- *.
        set (totHi := hb + u_c u) in *.
        assert (Hx_split : u_x0 u mod 2 ^ (K + 1) = hb * 2 ^ K + u_x0 u mod 2 ^ K)
          by (rewrite N_pow2_succ', N.Div0.mod_mul_r, N.add_comm, N.mul_comm; reflexivity).
        assert (Hmr_sh : ModReach (K + 1) (u_x0 u mod 2 ^ (K + 1)) (totHi * 2 ^ K + decodeStop K (u_sc u)) b1).
        { rewrite Hx_split.
          pose proof (ModReach_lift K _ _ _ (ModReach_shift K hb _ _ b1 Hmr1)) as Hsh.
          replace (hb * 2 ^ K + (u_c u * 2 ^ K + decodeStop K (u_sc u)))
            with (totHi * 2 ^ K + decodeStop K (u_sc u)) in Hsh by (unfold totHi; rewrite N.mul_add_distr_r; lia).
          exact Hsh. }
        rewrite N_div2_eq. rewrite N_even_mod in Hsp |- *.
        destruct (N.eqb (totHi mod 2) 0) eqn:Hpar.
        -- apply N.eqb_eq in Hpar.
           pose proof (N_even_div2 totHi Hpar) as Ht_eq.
           destruct (Hw1 Hsp) as [Hvs2 [b2 [Hmr2 Hbm2]]].
           split; [exact Hvs2 |]. exists (b1 + b2). split.
           ++ pose proof (ModReach_shift (K + 1) (totHi / 2) _ _ b2 Hmr2) as Hsh2.
              replace (totHi * 2 ^ K + decodeStop K (u_sc u))
                with ((totHi / 2) * 2 ^ (K + 1) + decodeStop K (u_sc u)) in Hmr_sh
                by (rewrite N_pow2_succ; nia).
              replace ((totHi / 2) * 2 ^ (K + 1) + (e_c (fst (wk (u_sc u))) * 2 ^ (K + 1) + decodeStop (K + 1) (e_s (fst (wk (u_sc u))))))
                with ((totHi / 2 + e_c (fst (wk (u_sc u)))) * 2 ^ (K + 1) + decodeStop (K + 1) (e_s (fst (wk (u_sc u))))) in Hsh2
                by (rewrite N.mul_add_distr_r; lia).
              eapply ModReach_trans; [exact Hmr_sh | exact Hsh2].
           ++ rewrite N_land_pow2_sub1, N.Div0.mod_mod, N.Div0.add_mod, Hbm1, Hbm2, <- N.Div0.add_mod. reflexivity.
        -- apply N.eqb_neq in Hpar.
           pose proof (N_odd_div2 totHi Hpar) as Ht_eq.
           destruct (Hw2 Hsp) as [Hvs2 [b2 [Hmr2 Hbm2]]].
           split; [exact Hvs2 |]. exists (b1 + b2). split.
           ++ pose proof (ModReach_shift (K + 1) (totHi / 2) _ _ b2 Hmr2) as Hsh2.
              replace (totHi * 2 ^ K + decodeStop K (u_sc u))
                with ((totHi / 2) * 2 ^ (K + 1) + (2 ^ K + decodeStop K (u_sc u))) in Hmr_sh
                by (rewrite N_pow2_succ; nia).
              replace ((totHi / 2) * 2 ^ (K + 1) + (e_c (snd (wk (u_sc u))) * 2 ^ (K + 1) + decodeStop (K + 1) (e_s (snd (wk (u_sc u))))))
                with ((totHi / 2 + e_c (snd (wk (u_sc u)))) * 2 ^ (K + 1) + decodeStop (K + 1) (e_s (snd (wk (u_sc u))))) in Hsh2
                by (rewrite N.mul_add_distr_r; lia).
              eapply ModReach_trans; [exact Hmr_sh | exact Hsh2].
           ++ rewrite N_land_pow2_sub1, N.Div0.mod_mod, N.Div0.add_mod, Hbm1, Hbm2, <- N.Div0.add_mod. reflexivity.
Qed.

Lemma stepDownLoop_sound : forall f K M half powK len x0 Mj tK cur bm,
  9 <= K -> K < len -> len <= 400 -> Mj <= M ->
  TblSpec K M tK ->
  cur < 2 ^ len ->
  (exists b, ReachA len x0 cur b /\ b mod 2 ^ Mj = bm mod 2 ^ Mj) ->
  let res := stepDownLoop f K half powK (2 ^ K - 1) len Mj tK cur bm in
  fst res < 2 ^ len /\
  exists b, ReachA len x0 (fst res) b /\ b mod 2 ^ Mj = snd res mod 2 ^ Mj.
Proof.
  induction f as [|f' IH]; intros K M half powK len x0 Mj tK cur bm HK HKlen HL HMjM Htbl Hcur Hb.
  - cbn [stepDownLoop fst snd]. split; assumption.
  - cbn [stepDownLoop].
    destruct (negb (N.eqb (N.land cur 7) 7)); [cbn [fst snd]; split; assumption |].
    rewrite N_land_pow2_sub1.
    destruct (findKeyIdxFastP K half powK (cur mod 2 ^ K)) as [idx|] eqn:Hfk;
      [| cbn [fst snd]; split; assumption].
    destruct (findKeyIdxFastP_sound _ _ _ _ _ Hfk) as [Hidx_lt Hdk_eq].
    pose proof (Htbl idx Hidx_lt) as Hok. rewrite Hdk_eq in Hok.
    set (e := getT tK idx) in *.
    destruct (N.eqb (e_s e) 1023) eqn:Hs; [cbn [fst snd]; split; assumption |].
    apply N.eqb_neq in Hs.
    destruct (Hok Hs) as [_ [b1 [Hmr1 Hbm1]]].
    rewrite !N_shiftl_eq, !N_shiftr_eq, !N.mul_1_l.
    set (nxt := (cur / 2 ^ K + e_c e) * 2 ^ K + decodeStop K (e_s e)).
    destruct (N.ltb nxt (2 ^ len)) eqn:Hlt; [| cbn [fst snd]; split; assumption].
    apply N.ltb_lt in Hlt.
    assert (Hnxt : nxt = (cur / 2 ^ K) * 2 ^ K + (e_c e * 2 ^ K + decodeStop K (e_s e)))
      by (unfold nxt; rewrite N.mul_add_distr_r; lia).
    rewrite Hnxt in Hlt |- *.
    destruct Hb as [b [Hr Hbm]].
    pose proof (Hmr1 len ltac:(lia) (cur / 2 ^ K) Hlt) as Hr1.
    rewrite <- N_div_mod_decomp' in Hr1 by apply N_pow2_neq0.
    pose proof (ReachA_trans len x0 cur _ b b1 Hr Hr1) as Hr_nxt.
    cbn zeta. rewrite !N_land_pow2_sub1.
    assert (Hbm1' : b1 mod 2 ^ Mj = e_b e mod 2 ^ Mj)
      by (eapply N_mod_pow_of_le; [exact HMjM | exact Hbm1]).
    assert (Hbm_nxt : (b + b1) mod 2 ^ Mj = ((bm + e_b e) mod 2 ^ Mj) mod 2 ^ Mj).
    { rewrite N.Div0.mod_mod, N.Div0.add_mod, Hbm, Hbm1', <- N.Div0.add_mod. reflexivity. }
    rewrite stepAFastK_eq_stepA by lia.
    destruct (stepA len ((cur / 2 ^ K) * 2 ^ K + (e_c e * 2 ^ K + decodeStop K (e_s e)))) as [nx|] eqn:Hst.
    + destruct (stepA_ge_add2 _ _ _ Hst) as [_ Hnx_lt].
      try rewrite !N_land_pow2_sub1.
      eapply IH; [exact HK | exact HKlen | exact HL | exact HMjM | exact Htbl | exact Hnx_lt |].
      exists (b + b1 + 1). split.
      * eapply ReachA_trans; [exact Hr_nxt | apply ReachA_step; exact Hst].
      * rewrite N.Div0.mod_mod. rewrite N.Div0.add_mod, Hbm_nxt, N.Div0.mod_mod.
        symmetry. rewrite N.Div0.add_mod, N.Div0.mod_mod. reflexivity.
    + cbn [fst snd]. split; [exact Hlt |]. exists (b + b1). split; [exact Hr_nxt | try rewrite !N_land_pow2_sub1; exact Hbm_nxt].
Qed.

Lemma stepDownOneK_sound : forall K M half powK tK d,
  9 <= K -> K <= 365 ->
  TblSpec K M tK ->
  DownOK M d ->
  DownOK M (stepDownOneK K half powK (2 ^ K - 1) tK d).
Proof.
  intros K M half powK tK d HK HKmax Htbl Hd.
  destruct Hd as [HL [HMjM [Hcur Hb]]].
  unfold stepDownOneK.
  destruct (negb (N.eqb (N.land (d_cur d) 7) 7)); [unfold DownOK; repeat split; assumption |].
  destruct (N.ltb K (d_L d)) eqn:HKL; [| unfold DownOK; repeat split; assumption].
  apply N.ltb_lt in HKL.
  pose proof (stepDownLoop_sound 20 K M half powK (d_L d) (d_x0 d) (d_Mj d) tK (d_cur d) (d_bm d)
    HK HKL HL HMjM Htbl Hcur Hb) as [H1 H2].
  unfold DownOK; cbn [d_L d_Mj d_cur d_x0 d_bm]. repeat split; assumption.
Qed.

Lemma DownOK_mono : forall M' M d, M' <= M -> DownOK M' d -> DownOK M d.
Proof. intros M' M d Hle [H1 [H2 [H3 H4]]]. repeat split; [exact H1 | lia | exact H3 | exact H4]. Qed.

Lemma EntryOK_mask : forall K M M' r e,
  M' <= M -> EntryOK K M r e -> EntryOK K M' r (maskEntry (2 ^ M' - 1) e).
Proof.
  intros K M M' r e Hle He Hne.
  cbn [maskEntry e_s e_c e_b] in Hne |- *.
  destruct (He Hne) as [Hvs [b [Hmr Hbm]]].
  split; [exact Hvs |]. exists b. split; [exact Hmr |].
  rewrite N_land_pow2_sub1, N.Div0.mod_mod. eapply N_mod_pow_of_le; [exact Hle | exact Hbm].
Qed.

Lemma TblSpec_mask : forall K M M' tK,
  M' <= M -> TblSpec K M tK -> TblSpec K M' (maskTbl (2 ^ M' - 1) tK).
Proof.
  intros K M M' tK Hle Htbl idx Hidx.
  rewrite getT_maskTbl. eapply EntryOK_mask; [exact Hle | apply Htbl; exact Hidx].
Qed.

Lemma UpOK_mask : forall K M M' u,
  M' <= M -> u_Mj u <= M' -> UpOK K M u -> UpOK K M' (maskUp (2 ^ M' - 1) u).
Proof.
  intros K M M' u Hle HMj [HL [Hx0 [HKk0 [Hk0L [_ Hsc]]]]].
  unfold UpOK; cbn [maskUp u_L u_x0 u_k0 u_Mj u_sc u_c u_bm].
  split; [exact HL | split; [exact Hx0 | split; [exact HKk0 | split; [exact Hk0L | split; [exact HMj |]]]]].
  intros Hne. destruct (Hsc Hne) as [Hvs [b [Hmr Hbm]]].
  split; [exact Hvs |]. exists b. split; [exact Hmr |].
  rewrite N_land_pow2_sub1, N.Div0.mod_mod. eapply N_mod_pow_of_le; [exact Hle | exact Hbm].
Qed.

Lemma checkUpsM_sound : forall M' ups,
  checkUpsM M' ups = true -> forall u, In u ups -> u_Mj u <= M'.
Proof.
  intros M'. induction ups as [|u tl IH]; intros H v Hv.
  - destruct Hv.
  - cbn [checkUpsM] in H. apply andb_true_iff in H. destruct H as [H1 H2].
    destruct Hv as [<- | Hv']; [apply N.leb_le; exact H1 | apply IH; assumption].
Qed.

Lemma powK_double_shiftl : forall K, 1 <= K -> N.double (N.shiftl 1 (K - 1)) = 2 ^ K.
Proof.
  intros K HK. rewrite N.double_spec, N_shiftl_eq, N.mul_1_l, <- N_pow2_succ.
  f_equal. lia.
Qed.

Lemma upDownEndMAux_sound : forall steps K M tK upsK,
  9 <= K -> K + N.of_nat steps <= 365 ->
  TblSpec K M tK ->
  (forall u, In u upsK -> UpOK K M u) ->
  forall d, In d (upDownEndMAux steps (2 ^ M - 1) K tK upsK) -> DownOK M d.
Proof.
  induction steps as [|steps' IH]; intros K M tK upsK HK HKmax Htbl Hups d Hd.
  - cbn [upDownEndMAux] in Hd. rewrite powK_double_shiftl in Hd by lia.
    apply in_map_iff in Hd. destruct Hd as [d0 [<- Hd0]].
    apply in_map_iff in Hd0. destruct Hd0 as [u [<- Hu]].
    apply stepDownOneK_sound; [exact HK | lia | exact Htbl | apply handoffOne_sound; apply Hups; exact Hu].
  - cbn [upDownEndMAux] in Hd. rewrite powK_double_shiftl in Hd by lia.
    set (wc := mkWC (walkRaw K (2 ^ M - 1) tK 2) (walkRaw K (2 ^ M - 1) tK 5)
                    (walkRaw K (2 ^ M - 1) tK 8) (walkRaw K (2 ^ M - 1) tK 9)
                    (walkRaw K (2 ^ M - 1) tK 10) (walkRaw K (2 ^ M - 1) tK 11)) in *.
    assert (Hsp : (forall d0, In d0 (fst (splitLiftUps K (2 ^ M - 1) (walkFast K (2 ^ M - 1) tK wc) upsK)) -> DownOK M d0) /\
                  (forall u0, In u0 (snd (splitLiftUps K (2 ^ M - 1) (walkFast K (2 ^ M - 1) tK wc) upsK)) -> UpOK (K + 1) M u0)).
    { apply splitLiftUps_sound; [| apply walkFastAux_sent | exact Hups].
      intros s Hvs. apply walkFastAux_sound; [exact HK | lia | exact Htbl | reflexivity | exact Hvs]. }
    destruct Hsp as [Hsp1 Hsp2].
    assert (HtNext : TblSpec (K + 1) M (stepTbl K (2 ^ M - 1) tK wc))
      by (apply stepTbl_sound; [exact HK | lia | exact Htbl | reflexivity]).
    apply in_map_iff in Hd. destruct Hd as [d0 [<- Hd0]].
    apply stepDownOneK_sound; [exact HK | lia | exact Htbl |].
    apply in_app_iff in Hd0. destruct Hd0 as [Hd0 | Hd0].
    + apply Hsp1; exact Hd0.
    + exact (IH (K + 1) M (stepTbl K (2 ^ M - 1) tK wc)
                (snd (splitLiftUps K (2 ^ M - 1) (walkFast K (2 ^ M - 1) tK wc) upsK))
                ltac:(lia) ltac:(lia) HtNext Hsp2 d0 Hd0).
Qed.

Lemma upDownChunkRun_sound : forall steps K M tK upsK cont,
  9 <= K -> K + N.of_nat steps <= 365 ->
  TblSpec K M tK ->
  (forall u, In u upsK -> UpOK K M u) ->
  (forall t' ups',
     TblSpec (K + N.of_nat steps) M t' ->
     (forall u, In u ups' -> UpOK (K + N.of_nat steps) M u) ->
     fst (cont (K + N.of_nat steps) t' ups') = true ->
     forall d, In d (snd (cont (K + N.of_nat steps) t' ups')) -> DownOK M d) ->
  fst (upDownChunkRun steps (2 ^ M - 1) K tK upsK cont) = true ->
  forall d, In d (snd (upDownChunkRun steps (2 ^ M - 1) K tK upsK cont)) -> DownOK M d.
Proof.
  induction steps as [|steps' IH]; intros K M tK upsK cont HK HKmax Htbl Hups Hcont Hfst d Hd.
  - cbn [upDownChunkRun] in Hfst, Hd.
    rewrite N.add_0_r in Hcont.
    exact (Hcont tK upsK Htbl Hups Hfst d Hd).
  - cbn [upDownChunkRun fst snd] in Hfst, Hd. rewrite powK_double_shiftl in Hd by lia.
    set (wc := mkWC (walkRaw K (2 ^ M - 1) tK 2) (walkRaw K (2 ^ M - 1) tK 5)
                    (walkRaw K (2 ^ M - 1) tK 8) (walkRaw K (2 ^ M - 1) tK 9)
                    (walkRaw K (2 ^ M - 1) tK 10) (walkRaw K (2 ^ M - 1) tK 11)) in *.
    assert (Hsp : (forall d0, In d0 (fst (splitLiftUps K (2 ^ M - 1) (walkFast K (2 ^ M - 1) tK wc) upsK)) -> DownOK M d0) /\
                  (forall u0, In u0 (snd (splitLiftUps K (2 ^ M - 1) (walkFast K (2 ^ M - 1) tK wc) upsK)) -> UpOK (K + 1) M u0)).
    { apply splitLiftUps_sound; [| apply walkFastAux_sent | exact Hups].
      intros s Hvs. apply walkFastAux_sound; [exact HK | lia | exact Htbl | reflexivity | exact Hvs]. }
    destruct Hsp as [Hsp1 Hsp2].
    assert (HtNext : TblSpec (K + 1) M (stepTbl K (2 ^ M - 1) tK wc))
      by (apply stepTbl_sound; [exact HK | lia | exact Htbl | reflexivity]).
    apply in_map_iff in Hd. destruct Hd as [d0 [<- Hd0]].
    apply stepDownOneK_sound; [exact HK | lia | exact Htbl |].
    apply in_app_iff in Hd0. destruct Hd0 as [Hd0 | Hd0].
    + apply Hsp1; exact Hd0.
    + eapply IH with (K := K + 1) (tK := stepTbl K (2 ^ M - 1) tK wc)
                     (upsK := snd (splitLiftUps K (2 ^ M - 1) (walkFast K (2 ^ M - 1) tK wc) upsK))
                     (cont := cont);
        [lia | lia | exact HtNext | exact Hsp2 | | exact Hfst | exact Hd0].
      intros t' ups' Ht' Hups' Hcf d1 Hd1.
      replace (K + 1 + N.of_nat steps') with (K + N.of_nat (S steps')) in Ht', Hups', Hcf, Hd1 by lia.
      exact (Hcont t' ups' Ht' Hups' Hcf d1 Hd1).
Qed.

Lemma shrinkCont_sound : forall M M' cont K tK upsK,
  M' <= M ->
  TblSpec K M tK ->
  (forall u, In u upsK -> UpOK K M u) ->
  (forall t' ups',
     TblSpec K M' t' ->
     (forall u, In u ups' -> UpOK K M' u) ->
     fst (cont K t' ups') = true ->
     forall d, In d (snd (cont K t' ups')) -> DownOK M' d) ->
  fst (shrinkCont M' cont K tK upsK) = true ->
  forall d, In d (snd (shrinkCont M' cont K tK upsK)) -> DownOK M d.
Proof.
  intros M M' cont K tK upsK Hle Htbl Hups Hcont Hfst d Hd.
  unfold shrinkCont in Hfst, Hd.
  destruct (checkUpsM M' upsK) eqn:Hchk; [| cbn [fst] in Hfst; discriminate].
  rewrite N_shiftl_eq, N.mul_1_l in Hfst, Hd.
  eapply DownOK_mono; [exact Hle |].
  eapply Hcont; [eapply TblSpec_mask; [exact Hle | exact Htbl] | | exact Hfst | exact Hd].
  intros u Hu. apply in_map_iff in Hu. destruct Hu as [u0 [<- Hu0]].
  eapply UpOK_mask; [exact Hle | eapply checkUpsM_sound; eassumption | apply Hups; exact Hu0].
Qed.

(* ------------------------------------------------------------------ *)
(* Section 4: Base K=9, initUps9, finishSmall, verifyAll, checkPartA  *)
(* ------------------------------------------------------------------ *)

Lemma ctzF_eq : forall f n, ctzF f n = ctzFuel (N.of_nat f) n.
Proof.
  induction f as [|f' IH]; intros n.
  - cbn [ctzF]. rewrite ctzFuel_0. reflexivity.
  - cbn [ctzF]. replace (N.of_nat (S f')) with (N.of_nat f' + 1) by lia.
    rewrite ctzFuel_succ, N_even_mod, N_div2_eq.
    destruct (N.eqb (n mod 2) 0); [rewrite IH; reflexivity | reflexivity].
Qed.

Lemma stepAMod9_sound : forall x nx, stepAMod9 x = Some nx -> ModReach 9 x nx 1.
Proof.
  intros x nx H. apply stepAMod_sound; [lia |].
  rewrite <- H. unfold stepAMod, stepAMod9.
  rewrite !N_land_1, !N_land_3, !N_land_7, !N_land_15, !N_shiftr_eq, !N_shiftl_eq, !N.mul_1_l.
  change (2 ^ 3) with 8. change (2 ^ 4) with 16. change (2 ^ 5) with 32. change (2 ^ 9) with 512.
  destruct (N.eqb (x mod 2) 0); [reflexivity |].
  destruct (N.eqb (x mod 4) 3); [reflexivity |].
  destruct (N.eqb (x mod 8) 5); [reflexivity |].
  destruct (N.eqb (x mod 16) 1).
  - destruct (N.eqb (x / 8) 0); [reflexivity |].
    destruct (N.ltb x 512); [| reflexivity].
    rewrite ctzF_eq. reflexivity.
  - destruct (N.eqb ((x / 16) mod 2) 0).
    + rewrite ctzF_eq. change (N.of_nat 4) with 4.
      rewrite <- ctoFuel_eq_ctzFuel_succ. reflexivity.
    + destruct (N.eqb (x / 32) 0); [reflexivity |].
      destruct (N.ltb x 512); [| reflexivity].
      rewrite ctzF_eq. change (N.of_nat 4) with 4. change (9 - 5) with 4. change (9 - 7) with 2.
      set (m := ctzFuel 4 (x / 32)).
      destruct (N.ltb (6 + m) 9); [| reflexivity].
      destruct (N.eqb ((x / 2 ^ (6 + m)) mod 2) 1); [reflexivity |].
      rewrite N_div_div_pow. replace (6 + m + 1) with (7 + m) by lia.
      rewrite ctzF_eq, N2Nat.id, <- ctoFuel_eq_ctzFuel_succ. reflexivity.
Qed.

Lemma findStop9Aux_sound : forall n r s,
  findStop9Aux n r = Some s -> s < N.of_nat n /\ decodeStop 9 s = r.
Proof.
  induction n as [|n' IH]; intros r s H; cbn [findStop9Aux] in H; [discriminate |].
  destruct (N.eqb (decodeStop 9 (N.of_nat n')) r) eqn:Heq.
  - injection H as <-. apply N.eqb_eq in Heq. split; [lia | exact Heq].
  - destruct (IH r s H) as [H1 H2]. split; [lia | exact H2].
Qed.

Lemma iterBase9Aux_sound : forall f r0 r c b,
  ModReach 9 r0 (c * 2 ^ 9 + r) b ->
  let res := iterBase9Aux f r c b in
  e_s res <> 1023 ->
  ValidStop 9 (e_s res) /\ ModReach 9 r0 (e_c res * 2 ^ 9 + decodeStop 9 (e_s res)) (e_b res).
Proof.
  induction f as [|f' IH]; intros r0 r c b Hmr; cbn zeta; intros Hne; cbn [iterBase9Aux] in Hne |- *.
  - exfalso. exact (Hne eq_refl).
  - destruct (findStop9 r) as [s|] eqn:Hfs.
    + cbn [e_s e_c e_b] in *.
      destruct (findStop9Aux_sound 15 r s Hfs) as [Hs Hds].
      split; [unfold ValidStop; lia | rewrite Hds; exact Hmr].
    + destruct (stepAMod9 r) as [nx|] eqn:Hst.
      * apply IH; [| exact Hne].
        pose proof (ModReach_shift 9 c r nx 1 (stepAMod9_sound r nx Hst)) as H1.
        pose proof (ModReach_trans 9 r0 _ _ b 1 Hmr H1) as H2.
        rewrite N_shiftr_eq.
        replace (N.land nx 511) with (nx mod 2 ^ 9) by (change (2 ^ 9 - 1) with 511; rewrite <- N_land_pow2_sub1; reflexivity).
        replace ((c + nx / 2 ^ 9) * 2 ^ 9 + nx mod 2 ^ 9) with (c * 2 ^ 9 + nx)
          by (rewrite N.mul_add_distr_r, <- N.add_assoc, <- N_div_mod_decomp' by (change (2 ^ 9) with 512; lia); reflexivity).
        exact H2.
      * exfalso. exact (Hne eq_refl).
Qed.

Lemma iterBase9_sound : forall r0,
  let res := iterBase9 r0 in
  e_s res <> 1023 ->
  ValidStop 9 (e_s res) /\ ModReach 9 r0 (e_c res * 2 ^ 9 + decodeStop 9 (e_s res)) (e_b res).
Proof.
  intros r0. apply iterBase9Aux_sound.
  rewrite N.mul_0_l, N.add_0_l. apply ModReach_refl.
Qed.

Definition entry_eqb (e1 e2 : Entry) : bool :=
  (N.eqb (e_s e1) (e_s e2) && N.eqb (e_c e1) (e_c e2) && N.eqb (e_b e1) (e_b e2))%bool.

Lemma entry_eqb_eq : forall e1 e2, entry_eqb e1 e2 = true -> e1 = e2.
Proof.
  intros [s1 c1 b1] [s2 c2 b2] H. unfold entry_eqb in H. cbn [e_s e_c e_b] in H.
  apply andb_true_iff in H. destruct H as [H12 H3].
  apply andb_true_iff in H12. destruct H12 as [H1 H2].
  apply N.eqb_eq in H1, H2, H3. subst. reflexivity.
Qed.

Lemma base9Tbl_entries :
  List.forallb (fun idx => entry_eqb (getT base9Tbl idx) (chkE (iterBase9 (decodeKey 9 idx))))
    [0; 1; 2; 3; 4; 5; 6; 7; 8; 9; 10; 11; 12; 13; 14] = true.
Proof. vm_cast_no_check (eq_refl true). Qed.

Lemma base9Tbl_sound : TblSpec 9 140 base9Tbl.
Proof.
  intros idx Hidx.
  assert (Hin : In idx [0; 1; 2; 3; 4; 5; 6; 7; 8; 9; 10; 11; 12; 13; 14]).
  { assert (Hcases : idx = 0 \/ idx = 1 \/ idx = 2 \/ idx = 3 \/ idx = 4 \/
                     idx = 5 \/ idx = 6 \/ idx = 7 \/ idx = 8 \/ idx = 9 \/
                     idx = 10 \/ idx = 11 \/ idx = 12 \/ idx = 13 \/ idx = 14) by lia.
    destruct Hcases as [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]]]]]]]]];
      repeat (try (left; reflexivity); right). }
  pose proof (proj1 (forallb_forall _ _) base9Tbl_entries idx Hin) as Heq.
  apply entry_eqb_eq in Heq. rewrite Heq.
  apply EntryOK_chkE. intros Hne.
  destruct (iterBase9_sound (decodeKey 9 idx) Hne) as [Hvs Hmr].
  split; [exact Hvs |]. exists (e_b (iterBase9 (decodeKey 9 idx))). split; [exact Hmr | reflexivity].
Qed.

Lemma initUps9Aux_sound : forall js uid,
  fst (initUps9Aux js uid) = true ->
  forall u, In u (snd (initUps9Aux js uid)) -> UpOK 9 140 u.
Proof.
  induction js as [|[[[[[len x0] Mj] x'] bmE] k0] tl IH]; intros uid Hfst u Hu.
  - cbn [initUps9Aux snd] in Hu. destruct Hu.
  - cbn [initUps9Aux] in Hfst, Hu.
    destruct (N.leb 9 k0) eqn:Hk0.
    + cbn [fst snd] in Hfst, Hu.
      apply andb_true_iff in Hfst. destruct Hfst as [Hok Htl].
      destruct Hu as [<- | Hu']; [| eapply IH; eassumption].
      apply andb_true_iff in Hok. destruct Hok as [Hok HMj].
      apply andb_true_iff in Hok. destruct Hok as [Hok Hk0L].
      apply andb_true_iff in Hok. destruct Hok as [HL Hx0].
      apply N.leb_le in Hk0, HL, Hk0L, HMj.
      apply N.ltb_lt in Hx0. rewrite N_shiftl_eq, N.mul_1_l in Hx0.
      unfold UpOK; cbn zeta; cbn [u_L u_x0 u_k0 u_Mj u_sc u_c u_bm].
      split; [exact HL | split; [exact Hx0 | split; [exact Hk0 | split; [exact Hk0L | split; [exact HMj |]]]]].
      intros Hne.
      destruct (iterBase9_sound (N.land x0 511) Hne) as [Hvs Hmr].
      split; [exact Hvs |]. exists (e_b (iterBase9 (N.land x0 511))).
      split; [| reflexivity].
      replace (x0 mod 2 ^ 9) with (N.land x0 511) by (change 511 with (2 ^ 9 - 1); rewrite N_land_pow2_sub1; reflexivity).
      exact Hmr.
    + eapply IH; eassumption.
Qed.

Lemma finishSmallAux_sound : forall f len x0 Mj cur bm,
  len <= 400 -> cur < 2 ^ len ->
  (exists b, ReachA len x0 cur b /\ b mod 2 ^ Mj = bm mod 2 ^ Mj) ->
  let fin := finishSmallAux f len (2 ^ len) (2 ^ Mj - 1) cur bm in
  fst fin < 2 ^ len /\
  exists b, ReachA len x0 (fst fin) b /\ b mod 2 ^ Mj = snd fin mod 2 ^ Mj.
Proof.
  induction f as [|f' IH]; intros len x0 Mj cur bm HL Hcur Hb.
  - cbn [finishSmallAux fst snd]. split; assumption.
  - cbn [finishSmallAux]. rewrite stepAFastK_eq_stepA by lia.
    destruct (stepA len cur) as [nx|] eqn:Hst.
    + destruct Hb as [b [Hr Hbm]].
      destruct (stepA_ge_add2 _ _ _ Hst) as [_ Hnx_lt].
      rewrite N_land_pow2_sub1.
      eapply IH; [exact HL | exact Hnx_lt |].
      exists (b + 1). split.
      * eapply ReachA_trans; [exact Hr | apply ReachA_step; exact Hst].
      * rewrite N.Div0.mod_mod, N.Div0.add_mod, Hbm, <- N.Div0.add_mod. reflexivity.
    + cbn [fst snd]. split; assumption.
Qed.

Lemma checkOneJump_sound : forall len x0 Mj x' bmE k0 cur0 bm0,
  cur0 < 2 ^ len ->
  (exists b, ReachA len x0 cur0 b /\ b mod 2 ^ Mj = bm0 mod 2 ^ Mj) ->
  checkOneJump len x0 Mj x' bmE cur0 bm0 = true ->
  JumpValidA (len, x0, Mj, x', bmE, k0).
Proof.
  intros len x0 Mj x' bmE k0 cur0 bm0 Hcur0 Hb Hchk.
  unfold checkOneJump, finishSmall in Hchk.
  rewrite !N_shiftl_eq, !N.mul_1_l in Hchk.
  apply andb_true_iff in Hchk; destruct Hchk as [Hchk H140].
  apply andb_true_iff in Hchk; destruct Hchk as [Hchk Hstop].
  apply andb_true_iff in Hchk; destruct Hchk as [Hchk Hbm_lt].
  apply andb_true_iff in Hchk; destruct Hchk as [Hchk Hfb].
  apply andb_true_iff in Hchk; destruct Hchk as [Hchk Hfx].
  apply andb_true_iff in Hchk; destruct Hchk as [HL Hlt].
  apply N.leb_le in HL. apply N.ltb_lt in Hlt, Hbm_lt.
  apply N.eqb_eq in Hfx, Hfb.
  rewrite N_land_pow2_sub1 in Hfb.
  destruct (finishSmallAux_sound 200 len x0 Mj cur0 bm0 HL Hcur0 Hb) as [Hfin_lt [b [Hr Hbm]]].
  rewrite Hfx in Hfin_lt, Hr. rewrite Hfb in Hbm.
  rewrite stepAFastK_eq_stepA in Hstop by lia.
  assert (Hnone : stepA len x' = None).
  { destruct (stepA len x'); [discriminate | reflexivity]. }
  assert (HM140 : Mj = 140 -> len <= 141).
  { intros ->. apply N.leb_le. exact H140. }
  eapply jumpValidA_of_reach; [exact HL | lia | exact Hlt | exact Hfin_lt | exact Hbm_lt | exact Hr | exact Hnone | exact Hbm | exact HM140].
Qed.

Lemma findMatchDown_sound : forall M len x0 Mj x' bmE k0 ds,
  (forall d, In d ds -> DownOK M d) ->
  findMatchDown len x0 Mj x' bmE ds = true ->
  JumpValidA (len, x0, Mj, x', bmE, k0).
Proof.
  intros M len x0 Mj x' bmE k0.
  induction ds as [|d tl IH]; intros Hds H; cbn [findMatchDown] in H; [discriminate |].
  destruct (N.eqb (d_L d) len) eqn:EL; [| apply IH; [intros v Hv; apply Hds; right; exact Hv | exact H]].
  destruct (N.eqb (d_x0 d) x0) eqn:EX; [| apply IH; [intros v Hv; apply Hds; right; exact Hv | exact H]].
  destruct (N.eqb (d_Mj d) Mj) eqn:EM; [| apply IH; [intros v Hv; apply Hds; right; exact Hv | exact H]].
  destruct (checkOneJump len x0 Mj x' bmE (d_cur d) (d_bm d)) eqn:EC;
    [| apply IH; [intros v Hv; apply Hds; right; exact Hv | exact H]].
  apply N.eqb_eq in EL, EX, EM.
  destruct (Hds d (or_introl eq_refl)) as [_ [_ [Hcur Hb]]].
  rewrite EL in Hcur. rewrite EL, EX, EM in Hb.
  eapply checkOneJump_sound; eassumption.
Qed.

Lemma verifyAll_sound : forall M downs9 jumps,
  (forall d, In d downs9 -> DownOK M d) ->
  verifyAll downs9 jumps = true ->
  forall j, In j jumps -> JumpValidA j.
Proof.
  intros M downs9.
  induction jumps as [|[[[[[len x0] Mj] x'] bmE] k0] tl IH]; intros Hdowns Hchk j Hj.
  - destruct Hj.
  - cbn [verifyAll] in Hchk. apply andb_true_iff in Hchk. destruct Hchk as [H1 H2].
    destruct Hj as [<- | Hj']; [| apply IH; assumption].
    destruct (N.ltb k0 9) eqn:Hk9.
    + apply andb_true_iff in H1. destruct H1 as [Hx0 Hc].
      apply N.ltb_lt in Hx0. rewrite N_shiftl_eq, N.mul_1_l in Hx0.
      eapply checkOneJump_sound; [exact Hx0 | exists 0; split; [apply ReachA_refl | reflexivity] | exact Hc].
    + eapply findMatchDown_sound; [exact Hdowns | exact H1].
Qed.

Definition checkPartA_gen (s1 s2 s3 s4 s5 : nat) (js : list Jump) : bool :=
  let init := initUps9 js in
  let c5 (K : N) (tK : Tbl) (upsK : list UpRec) :=
    (true, upDownEndMAux s5 (N.shiftl 1 16 - 1) K tK upsK) in
  let c4 := shrinkCont 42 (fun K tK upsK => upDownChunkRun s4 (N.shiftl 1 42 - 1) K tK upsK (shrinkCont 16 c5)) in
  let c3 := shrinkCont 75 (fun K tK upsK => upDownChunkRun s3 (N.shiftl 1 75 - 1) K tK upsK c4) in
  let c2 := shrinkCont 118 (fun K tK upsK => upDownChunkRun s2 (N.shiftl 1 118 - 1) K tK upsK c3) in
  let r := upDownChunkRun s1 (N.shiftl 1 140 - 1) 9 base9Tbl (snd init) c2 in
  (fst init && fst r && verifyAll (snd r) js)%bool.

Lemma helper_shiftl : forall M, N.shiftl 1 M - 1 = 2 ^ M - 1.
Proof. intros M. rewrite N_shiftl_eq, N.mul_1_l. reflexivity. Qed.

Lemma chunk_step : forall steps M K tK upsK cont,
  TblSpec K M tK -> (forall u, In u upsK -> UpOK K M u) ->
  9 <= K -> K + N.of_nat steps <= 365 ->
  (forall t' ups',
     TblSpec (K + N.of_nat steps) M t' ->
     (forall u, In u ups' -> UpOK (K + N.of_nat steps) M u) ->
     fst (cont (K + N.of_nat steps) t' ups') = true ->
     forall d, In d (snd (cont (K + N.of_nat steps) t' ups')) -> DownOK M d) ->
  fst (upDownChunkRun steps (N.shiftl 1 M - 1) K tK upsK cont) = true ->
  forall d, In d (snd (upDownChunkRun steps (N.shiftl 1 M - 1) K tK upsK cont)) -> DownOK M d.
Proof.
  intros steps M K tK upsK cont Ht Hu HK Hmax Hc Hf d Hd.
  rewrite helper_shiftl in Hf, Hd.
  eapply upDownChunkRun_sound; eassumption.
Qed.

Lemma end_step : forall steps M K tK upsK,
  TblSpec K M tK -> (forall u, In u upsK -> UpOK K M u) ->
  9 <= K -> K + N.of_nat steps <= 365 ->
  forall d, In d (upDownEndMAux steps (N.shiftl 1 M - 1) K tK upsK) -> DownOK M d.
Proof.
  intros steps M K tK upsK Ht Hu HK Hmax d Hd.
  rewrite helper_shiftl in Hd.
  eapply upDownEndMAux_sound; eassumption.
Qed.

Theorem checkPartA_gen_sound : forall s1 s2 s3 s4 s5 js,
  9 + N.of_nat s1 + N.of_nat s2 + N.of_nat s3 + N.of_nat s4 + N.of_nat s5 <= 365 ->
  checkPartA_gen s1 s2 s3 s4 s5 js = true ->
  JumpsValidB js.
Proof.
  intros s1 s2 s3 s4 s5 js Hsum Hchk.
  unfold checkPartA_gen in Hchk.
  apply andb_true_iff in Hchk. destruct Hchk as [H12 Hver].
  apply andb_true_iff in H12. destruct H12 as [Hinit Hrun].
  intros j Hj. apply jumpValidA_to_B.
  eapply verifyAll_sound; [| exact Hver | exact Hj].
  intros d Hd.
  eapply chunk_step with (steps := s1) (M := 140) (K := 9);
    [exact base9Tbl_sound | apply initUps9Aux_sound; exact Hinit | clear; lia | clear -Hsum; lia | | exact Hrun | exact Hd].
  intros t1 u1 Ht1 Hu1 Hf1 d1 Hd1.
  eapply shrinkCont_sound with (M := 140) (M' := 118);
    [clear; lia | exact Ht1 | exact Hu1 | | exact Hf1 | exact Hd1].
  intros t1' u1' Ht1' Hu1' Hf1' d1' Hd1'.
  eapply chunk_step with (steps := s2) (M := 118);
    [exact Ht1' | exact Hu1' | clear; lia | clear -Hsum; lia | | exact Hf1' | exact Hd1'].
  intros t2 u2 Ht2 Hu2 Hf2 d2 Hd2.
  eapply shrinkCont_sound with (M := 118) (M' := 75);
    [clear; lia | exact Ht2 | exact Hu2 | | exact Hf2 | exact Hd2].
  intros t2' u2' Ht2' Hu2' Hf2' d2' Hd2'.
  eapply chunk_step with (steps := s3) (M := 75);
    [exact Ht2' | exact Hu2' | clear; lia | clear -Hsum; lia | | exact Hf2' | exact Hd2'].
  intros t3 u3 Ht3 Hu3 Hf3 d3 Hd3.
  eapply shrinkCont_sound with (M := 75) (M' := 42);
    [clear; lia | exact Ht3 | exact Hu3 | | exact Hf3 | exact Hd3].
  intros t3' u3' Ht3' Hu3' Hf3' d3' Hd3'.
  eapply chunk_step with (steps := s4) (M := 42);
    [exact Ht3' | exact Hu3' | clear; lia | clear -Hsum; lia | | exact Hf3' | exact Hd3'].
  intros t4 u4 Ht4 Hu4 Hf4 d4 Hd4.
  eapply shrinkCont_sound with (M := 42) (M' := 16);
    [clear; lia | exact Ht4 | exact Hu4 | | exact Hf4 | exact Hd4].
  intros t4' u4' Ht4' Hu4' _ d4' Hd4'.
  cbn [snd] in Hd4'.
  eapply end_step with (steps := s5) (M := 16);
    [exact Ht4' | exact Hu4' | clear; lia | clear -Hsum; lia | exact Hd4'].
Qed.

Definition jsAll : list Jump :=
[
  (38%N, 0x30aa86c7d5%N, 140%N, 0x3ffe400019%N, 0x1e8bfb6%N, 32%N);
  (23%N, 0x6fffff%N, 140%N, 0x73ffb9%N, 0x3af%N, 19%N);
  (40%N, 0x80052000c7%N, 140%N, 0xfffb000019%N, 0xf4ffffb%N, 34%N);
  (25%N, 0x1bfffff%N, 140%N, 0x1fbfe99%N, 0x153f%N, 19%N);
  (8%N, 0xdf%N, 140%N, 0xfb%N, 0x2%N, 0%N);
  (29%N, 0x1c08062b%N, 140%N, 0x1fff3e99%N, 0x15815%N, 21%N);
  (44%N, 0xc00c00209bd%N, 140%N, 0xffffff90019%N, 0x665befe2%N, 38%N);
  (17%N, 0x1bfff%N, 140%N, 0x1f899%N, 0x3f%N, 12%N);
  (46%N, 0x2000001410a3%N, 140%N, 0x3ffbfffffe99%N, 0x29963ce19%N, 41%N);
  (8%N, 0xdf%N, 140%N, 0xfb%N, 0x2%N, 0%N);
  (48%N, 0x80080000062b%N, 140%N, 0xffffeff40019%N, 0xa1fe1e2d5%N, 41%N);
  (19%N, 0x6ffff%N, 140%N, 0x7fdb9%N, 0xaf%N, 14%N);
  (6%N, 0x37%N, 140%N, 0x3d%N, 0x1%N, 0%N);
  (47%N, 0x4000040600b5%N, 140%N, 0x7fffffe7ffe9%N, 0x4e1942dae%N, 42%N);
  (49%N, 0x1000000400015%N, 140%N, 0x1fffffff80001%N, 0x101dfea3ea%N, 44%N);
  (48%N, 0x800000020011%N, 140%N, 0xffffffffefe9%N, 0x8a566ff4c%N, 43%N);
  (50%N, 0x200000000211d%N, 140%N, 0x3fff3fffe8019%N, 0x1dcd392892%N, 46%N);
  (52%N, 0x8002000009013%N, 140%N, 0xffffffefff419%N, 0x78a9922601%N, 46%N);
  (11%N, 0x6ff%N, 140%N, 0x7e9%N, 0x7%N, 10%N);
  (57%N, 0x100000010018263%N, 140%N, 0x17fffffe8000019%N, 0x746f07e6739%N, 56%N);
  (28%N, 0xdffffff%N, 140%N, 0xffffc99%N, 0xae3f%N, 20%N);
  (8%N, 0xdf%N, 140%N, 0xfb%N, 0x2%N, 0%N);
  (59%N, 0x5000000602dda25%N, 140%N, 0x7fffe2000000019%N, 0x1e7b5bcb3f8e%N, 54%N);
  (61%N, 0x1000042400000013%N, 140%N, 0x1fffff9000000019%N, 0xc82200000001%N, 53%N);
  (37%N, 0x1bffffffff%N, 140%N, 0x1fffbfffe9%N, 0xb4ab87%N, 28%N);
  (63%N, 0x40000140008000eb%N, 140%N, 0x7fffffffffff4001%N, 0x2db115b884149%N, 55%N);
  (68%N, 0x8000000000010063f%N, 140%N, 0xfffffffffffe7ff59%N, 0x4ea11effa4bb7f%N, 59%N);
  (70%N, 0x20000000000040005b%N, 140%N, 0x3fffff900000000019%N, 0x120ea2a78fbed9d%N, 62%N);
  (45%N, 0x1bffffffffff%N, 140%N, 0x1e7fffe80019%N, 0x44f3ffff%N, 40%N);
  (72%N, 0x8000014400000901e5%N, 140%N, 0xffffffffffe7ffffe9%N, 0x3f6261f6b37e476%N, 66%N);
  (74%N, 0x2000000000040000015%N, 140%N, 0x3fffff7ffffffffffe9%N, 0xcb95cfa90b3235e%N, 69%N);
  (76%N, 0x80000100000000000eb%N, 140%N, 0xfffffffba0000000019%N, 0x31306de02ccfb535%N, 70%N);
  (42%N, 0x37fffffffff%N, 140%N, 0x3fffff7fe99%N, 0xee2153f%N, 34%N);
  (8%N, 0xdf%N, 140%N, 0xfb%N, 0x2%N, 0%N);
  (78%N, 0x2000000098000010065d%N, 140%N, 0x3ffffffffffc40000019%N, 0xda177f476911eab2%N, 71%N);
  (80%N, 0x80000000000848000013%N, 140%N, 0xcfffffffffe800000019%N, 0x1cd1b35f76c000001%N, 77%N);
  (82%N, 0x280000000000900000013%N, 140%N, 0x3fffffbfffffffffffd19%N, 0x65f397d0beb4cb081%N, 78%N);
  (9%N, 0x1bf%N, 140%N, 0x1e1%N, 0x3%N, 0%N);
  (81%N, 0x100000100000000000199%N, 140%N, 0x1fb800000000000000019%N, 0x5ecab9ed39ed01340%N, 74%N);
  (83%N, 0x408900000000000000013%N, 140%N, 0x7fffffffffffffa800019%N, 0x150589b5003e400001%N, 77%N);
  (24%N, 0xdfffff%N, 140%N, 0xffffc1%N, 0xb33%N, 19%N);
  (82%N, 0x200000000000001c00021%N, 140%N, 0x3fff70000000000000019%N, 0xbd8242c233edffffc%N, 76%N);
  (84%N, 0x800112000000000000013%N, 140%N, 0xfbffffffffa0000000019%N, 0x2d32b9df0000000001%N, 79%N);
  (42%N, 0x37fffffffff%N, 140%N, 0x3fffff7fe99%N, 0xee2153f%N, 34%N);
  (8%N, 0xdf%N, 140%N, 0xfb%N, 0x2%N, 0%N);
  (86%N, 0x208000000018000011f225%N, 140%N, 0x27fffffffe800000000019%N, 0x1f96094bb5d3b2b38e%N, 84%N);
  (88%N, 0xc000000000900000000013%N, 140%N, 0xfffffffffffffffffdff59%N, 0x13cfc3a182691b956e1%N, 81%N);
  (7%N, 0x6f%N, 140%N, 0x75%N, 0x1%N, 0%N);
  (93%N, 0x10000000000000000020233f%N, 140%N, 0x1fffffffff3fffffffffffe9%N, 0x471e4ced6e20ddade1a7%N, 87%N);
  (98%N, 0x2000000001000000000000feb%N, 140%N, 0x3ffffffffffffffff3ffffa19%N, 0x87995fec2decf8433aab5%N, 90%N);
  (100%N, 0x8000000000000000200000253%N, 140%N, 0xffffffffe8000000000000019%N, 0x1ace5981517ee314e9d9a1%N, 99%N);
  (102%N, 0x20000000024800000000000013%N, 140%N, 0x3fffffeffffffffffff4000019%N, 0x77a0c52511a471e6000001%N, 95%N);
  (27%N, 0x6ffffff%N, 140%N, 0x7f7ff59%N, 0x56df%N, 20%N);
  (7%N, 0x6f%N, 140%N, 0x75%N, 0x1%N, 0%N);
  (107%N, 0x40000010000000000018080233f%N, 140%N, 0x7fffffffffff9a0000000000019%N, 0xce0ca50128bfd962fc9361f%N, 101%N);
  (109%N, 0x1000000000001024000000000013%N, 140%N, 0x1fffffffffffffffdffffffe8019%N, 0x3482df24e540c2a0a5114001%N, 102%N);
  (16%N, 0xdfff%N, 140%N, 0xe801%N, 0x13%N, 12%N);
  (17%N, 0x1d6f9%N, 140%N, 0x1ff81%N, 0x44%N, 10%N);
  (135%N, 0x400000000000000040000006404d698031%N, 140%N, 0x7ffffe7ffffffffffffffffffffffa0019%N, 0x78e7a6c160fcb963b2b460f034b7d4%N, 129%N);
  (137%N, 0x10000040000000000000000000000024013%N, 140%N, 0x1fffffffff9ffffffffff40000000000019%N, 0x20072dd38743bfd6983d34082cea001%N, 129%N);
  (139%N, 0x40000000010000000000048000000000013%N, 140%N, 0x7ffff9ffffffffff4000000000000000019%N, 0x7680e53a3cf3a9ebf3c000000000001%N, 132%N);
  (141%N, 0x10000100000000000480000000000000021d%N, 140%N, 0x1ffffffffffffffff7ffffffffffffff4019%N, 0x1e7b69de56a075e6d98d6bf867f2cc12%N, 133%N);
  (15%N, 0x6fff%N, 125%N, 0x7801%N, 0x13%N, 12%N);
  (140%N, 0x80000000000000002000000000000006211%N, 126%N, 0xffffffffffffff940000000000000000019%N, 0xed8eb9ce9e5649d6358f95a8df024c4%N, 133%N);
  (142%N, 0x200000000000001048000000000000000013%N, 125%N, 0x3fffffffffffffffe0000000000000000001%N, 0x1d24c19f65ba156190b29fb727c42c15%N, 132%N);
  (141%N, 0x100000000000000008000000000000000011%N, 126%N, 0x1fffffffffffffffffffff7fffffffe80019%N, 0x1db3b796d9777c465d31f580e2ea9bc4%N, 133%N);
  (20%N, 0xdffff%N, 126%N, 0xfffa1%N, 0x1c3%N, 14%N);
  (152%N, 0x800000000000000000000200000000c0320107%N, 118%N, 0xfffffffffffffffcfffffffffffffffffd0019%N, 0x36160c7d076181906bd8a8e6036d9b%N, 147%N);
  (154%N, 0x200000000000000080000000000000000012013%N, 117%N, 0x2ffd00000000000000000000000000000000019%N, 0x1c49360ed50302728d426b8ab61001%N, 153%N);
  (141%N, 0x1bffffffffffffffffffffffffffffffffff%N, 117%N, 0x1fffffffffffd00000000000000000000019%N, 0x110c3387ffffffffffffffffffffff%N, 140%N);
  (156%N, 0xa00c000000000004900000000000000000001e5%N, 116%N, 0xfffffffffffcffffff400000000000000000019%N, 0x762c19014795694a554438c1bb8ee%N, 149%N);
  (158%N, 0x2000000000008000000480000000000000000013%N, 115%N, 0x3fffffffffff3ffffffffffe8000000000000019%N, 0x2f66ca4a092e64000000000000001%N, 152%N);
  (160%N, 0x80000000000200000000000090000000000001e5%N, 114%N, 0xfffffffffff3ffffffffffffff40000000000019%N, 0xe9dcceb9f9d5498554438c1bb8ee%N, 154%N);
  (162%N, 0x20000000000200000000000000048000000000013%N, 113%N, 0x3ffffffffffffffffffffff9ffffffffffffa0019%N, 0x9dd09114335f8300ee145f9f0001%N, 154%N);
  (164%N, 0x800000000000000000000010000000000000241e5%N, 112%N, 0xfffe7fffffffffffffa0000000000000000000019%N, 0x1af2145d35aab5dc4a2b8e758ee%N, 158%N);
  (166%N, 0x200040000000000000024000000000000000000013%N, 111%N, 0x3fffffffffffffffffffffff3fffffe80000000019%N, 0x2cd3c6e707f135fcd40000000001%N, 158%N);
  (168%N, 0x80000000000000000000000200000009000000021d%N, 110%N, 0xfffffcfffffffffe80000000000000000000000019%N, 0x3b4e4ea12f376c7083b2a376ec12%N, 163%N);
  (170%N, 0x2000008000000000090000000000000000000000013%N, 109%N, 0x3ffffffffffffcffffffffff4000000000000000019%N, 0xfe6d83b76000000000000000001%N, 163%N);
  (172%N, 0x800000000000080000000000480000000000000021d%N, 108%N, 0xffffff3ffffffffffffffffffffffff400000000019%N, 0x9927d6155532d8e3432a376ec12%N, 164%N);
  (174%N, 0x20000020000000000000000000000000480000000013%N, 107%N, 0x3fffffffffffffffffffffffe7ffffff400000000019%N, 0x5c3bee8b9c60e4a7c0000000001%N, 166%N);
  (176%N, 0x800000000000000000000000400000004800000001e5%N, 106%N, 0xfffffffffffffff7fffffffffffe8000000000000019%N, 0x287184abad77a27c0438c1bb8ee%N, 169%N);
  (64%N, 0xdfffffffffffffff%N, 106%N, 0xffffffffff7fff59%N, 0x173e0c5f456df%N, 56%N);
  (7%N, 0x6f%N, 106%N, 0x75%N, 0x1%N, 0%N);
  (21%N, 0x1e8c51%N, 92%N, 0x1fd219%N, 0x164%N, 13%N);
  (199%N, 0x4000000000000002000000000000c0000000002000d2401813%N, 91%N, 0x7ffffff3fffa00000000000000000000000000000000000019%N, 0x4f56a9f114a0abd8ebce401%N, 192%N);
  (201%N, 0x1000000200002400000000000000000000000000000000001e5%N, 90%N, 0x1fe7ffffffffffffffffffffffffffffffffffffd0000000019%N, 0x1594951a53b58c38c1bb8ee%N, 192%N);
  (203%N, 0x404000000000000000000000000000000000000012000000013%N, 89%N, 0x7fffffffffbfffffffffffffffffffffffffffffffffffff419%N, 0x14f88c2046a0151e9dd8e01%N, 197%N);
  (11%N, 0x6ff%N, 89%N, 0x7e9%N, 0x7%N, 10%N);
  (208%N, 0x8000000000400000000000000000000000000000000000018889%N, 86%N, 0xfffffffffee80000000000000000000000000000000000000019%N, 0x14a04a1100d1663488e908%N, 200%N);
  (164%N, 0xdffffffffffffffffffffffffffffffffffffffff%N, 86%N, 0xfffffffff3ffffffffffffffffffffffe80000019%N, 0x329506b54d3fd83fffffff%N, 155%N);
  (210%N, 0x20000000002600000000200000000000000000000000090000013%N, 85%N, 0x3fffffffffffffffffffbffffffffffffffe80000000000000019%N, 0xd4376bbb9fc7b78000001%N, 200%N);
  (68%N, 0xdffffffffffffffff%N, 85%N, 0xfffefffffa0000019%N, 0x14a3572fffffff%N, 58%N);
  (30%N, 0x37ffffff%N, 85%N, 0x3fcd0019%N, 0x27fff%N, 22%N);
  (212%N, 0x80000000000000000000800000000000000600020000180812013%N, 84%N, 0xffffffffffffffffffffff9ffffffffffffffffffffffe8000019%N, 0x9039d9f286b43ee761001%N, 204%N);
  (214%N, 0x200000000000000000000010000000000000000000000009000013%N, 83%N, 0x3ffffffffffe7fffffffffffffffffffffffffffe8000000000019%N, 0x78dce0a0879af1f800001%N, 205%N);
  (216%N, 0x800000000004000000000000000000000000000009000000000013%N, 82%N, 0xffffffffffffffffbfffffffffffffffffffffffffffffff400019%N, 0x3c80545979c2f82e00001%N, 210%N);
  (23%N, 0x6fffff%N, 82%N, 0x73ffb9%N, 0x3af%N, 19%N);
  (218%N, 0x20000000000000000800000000000000000000000000000032000d9%N, 81%N, 0x3ff9ffffffffffa0000000000000000000000000000000000000019%N, 0x10b689a82af0ca66af860%N, 210%N);
  (220%N, 0x8010000000000024000000000000000000000000000000000000013%N, 80%N, 0xfffffffffffe7fffffffffffffffffffffa00000000000000000019%N, 0x1%N, 214%N);
  (222%N, 0x2000000000004000000000000000000000024000000000000000021d%N, 79%N, 0x3fffffffffffefffff40000000000000000000000000000000000019%N, 0x7a29a5fbd432a376ec12%N, 217%N);
  (151%N, 0x6fffffffffffffffffffffffffffffffffffff%N, 79%N, 0x7fffffffffffffffffffff9ff4000000000019%N, 0x78b221ddffffffffffff%N, 142%N);
  (224%N, 0x80000000000020000300000000000000000000010004800000000013%N, 78%N, 0xfffffffffffffffffffffffffffffffffffffffffffffcfe80000019%N, 0x25a7656cb25840000001%N, 219%N);
  (226%N, 0x2000000000000000000000000000000000000000000000800900001e5%N, 77%N, 0x3ffffffffefffffffffffffffffffffffffffffffe800000000000019%N, 0x9fbe77f2a82241bb8ee%N, 217%N);
  (60%N, 0xdffffffffffffff%N, 77%N, 0xffffffbe8000019%N, 0x192dc3ffffff%N, 52%N);
  (28%N, 0xdffffff%N, 77%N, 0xffffc99%N, 0xae3f%N, 20%N);
  (8%N, 0xdf%N, 77%N, 0xfb%N, 0x2%N, 0%N);
  (228%N, 0x800000000200000000000000000000000000000006000000860006f25%N, 76%N, 0xffffffffffffffffffffffffffffffffffffffffffffff9ffa0000019%N, 0x2d0ff817d0e4c0ed50e%N, 219%N);
  (230%N, 0x2000000000000000000000000000000000000000000000100024000013%N, 75%N, 0x3fffffffffffffff3ffffffffffffffffffffffffffffffa0000000019%N, 0x6a60a8fb78cc2000001%N, 221%N);
  (232%N, 0x80000000000000020000000000000000000000000000000240000001e5%N, 74%N, 0xfffffffffffffffe7fffffe80000000000000000000000000000000019%N, 0xe3258f07638c1bb8ee%N, 225%N);
  (234%N, 0x20000000000000004000000090000000000000000000000000000000013%N, 73%N, 0x3fffffffffffffffffffffffffffffffffffffffff90000000000000019%N, 0x1fa8000000000000001%N, 228%N);
  (65%N, 0x1bfffffffffffffff%N, 73%N, 0x1ffffffdfffd00019%N, 0x2a169a647ffff%N, 57%N);
  (21%N, 0x1bffff%N, 73%N, 0x1fffb9%N, 0x3af%N, 20%N);
  (239%N, 0x400000000000000000000000000000000000000000a000000200060013eb%N, 70%N, 0x7fffffffff7f400000000000000000000000000000000000000000000019%N, 0x20cccc1b9733a33db5%N, 231%N);
  (191%N, 0x6fffffffffffffffffffffffffffffffffffffffffffffff%N, 70%N, 0x7fffffffffffffffffffffefffffffffffffffffd0000019%N, 0x3dfb514cb367ffffff%N, 179%N);
  (29%N, 0x1bffffff%N, 70%N, 0x1f9e8019%N, 0x13fff%N, 22%N);
  (241%N, 0x10000000001030000000000000000000000200000000000000000c10091e5%N, 69%N, 0x1fffffffffffffffff3a00000000000000000000000000000000000000019%N, 0x3b74717cd475eb0ee%N, 233%N);
  (243%N, 0x4000000000000000020240000000000000000000000000000000000000013%N, 68%N, 0x7fffffffffffffbfffffffffffffe80000000000000000000000000000019%N, 0x1%N, 234%N);
  (128%N, 0xdfffffffffffffffffffffffffffffff%N, 68%N, 0xffffffcfffffffffffffffffa0000019%N, 0x461dca3572fffffff%N, 120%N);
  (245%N, 0x1000000000000008000000000000060000008000000000000000002400021d%N, 67%N, 0x1fffffffffffffffffffffcffffffffffffffffffffffffffffffa00000019%N, 0x6dc0d87171576ec12%N, 237%N);
  (247%N, 0x40000000000000000000008000000000000000000000000000000240000013%N, 66%N, 0x7fffffcfffffffffffffffffffffff40000000000000000000000000000019%N, 0x33c3b11eba0000001%N, 238%N);
  (249%N, 0x1000000800000000000000000000000480000000000000000000000000014cd%N, 65%N, 0x1fffffffffffffffffffffffffffffffffffffffffffff3fffffe8000000019%N, 0xf93f997e162271fa%N, 242%N);
  (251%N, 0x400000000000000000000000000000000000000000000200000009000000013%N, 64%N, 0x7ffff7fffffffffffffffffffffe80000000000000000000000000000000019%N, 0xf8bf3df800000001%N, 244%N);
  (140%N, 0xdffffffffffffffffffffffffffffffffff%N, 64%N, 0xffffffffffffffffffffffffffffee00019%N, 0xae0c242e414fffff%N, 131%N);
  (253%N, 0x100001000000000000000000000060000000000000000000000000000224032d%N, 63%N, 0x1e7fffffffffffffff4000000000000000000000000000000000000000000019%N, 0x1b5c5b555968ca6a%N, 248%N);
  (255%N, 0x4400000000000000004800000000000000000000000000000000000000000013%N, 62%N, 0x7ffffcfffffffffffffffffffffffffffffffffffffffffa0000000000000019%N, 0x1%N, 249%N);
  (257%N, 0x1000008000000000000000000000000000000000000000002400000000000021d%N, 61%N, 0x1fffffffffffffffffffffffffffffffffffffe7fffff40000000000000000019%N, 0x5fbd432a376ec12%N, 248%N);
  (259%N, 0x40000000000000000000000000000000000000400000048000000000000000013%N, 60%N, 0x7fffffffffffffffffffffffffffdfffffffffffffffffffffffffffff4000019%N, 0x911a471e6000001%N, 252%N);
  (27%N, 0x6ffffff%N, 60%N, 0x7f7ff59%N, 0x56df%N, 20%N);
  (7%N, 0x6f%N, 60%N, 0x75%N, 0x1%N, 0%N);
  (264%N, 0x80000000000000000000000000002000000000000000000000000000018080233f%N, 57%N, 0xfffffffffffffffffffffffffffffffffff0000000000000000000000000000001%N, 0x14e9d4d578d6233%N, 254%N);
  (263%N, 0x400000000000000000000000000000000004000000000000000000000000000011%N, 58%N, 0x7ffffffffdfffffffffffffffffffffffffffffd00000000000000000000000019%N, 0x29210c09df69bc4%N, 254%N);
  (105%N, 0x1bfffffffffffffffffffffffff%N, 58%N, 0x1fffffffffffffffa0000000019%N, 0x2b9deffffffffff%N, 104%N);
  (265%N, 0x1000000000400000000000000000000000000000c00000000000000092000000013%N, 57%N, 0x1fffffffffffffffffffffffdffffffffffa0000000000000000000000000000019%N, 0x158ab9000000001%N, 257%N);
  (126%N, 0x37ffffffffffffffffffffffffffffff%N, 57%N, 0x3f7fffffffffffffffe8000000000019%N, 0x1f3ffffffffffff%N, 120%N);
  (52%N, 0xdffffffffffff%N, 57%N, 0xffff7ffffd019%N, 0x229ed5c7ff%N, 45%N);
  (13%N, 0x1bff%N, 57%N, 0x1ce9%N, 0x7%N, 9%N);
  (267%N, 0x400000000000000000000000400000000018100000000000000006000100000d5b9%N, 56%N, 0x7fffffffffffffffffffffffffffcfffffffa000000000000000000000000000019%N, 0xb38ee5b1918350%N, 259%N);
  (269%N, 0x10000000000000000000000000000800000002400000000000000000000000000013%N, 55%N, 0x1fffffffffffffffffffffffffffff7a000000000000000000000000000000000019%N, 0x1%N, 260%N);
  (146%N, 0x37fffffffffffffffffffffffffffffffffff%N, 55%N, 0x3ffcffffffffffffffffffffffffffffffd19%N, 0x7c999c6b4cb07f%N, 139%N);
  (271%N, 0x40000000000000000000000000000118008000000000000000000000000000000133%N, 54%N, 0x7ffffffffffffffffffe7fffffffffffffffffffffffffffffffd000000000000019%N, 0x3e808c8349891%N, 263%N);
  (273%N, 0x10000000000000000000400000000000000000000000000000000120000000000032d%N, 53%N, 0x1ffffffe7fffffffffffffffffffe8000000000000000000000000000000000000019%N, 0x17e4529006ca6a%N, 264%N);
  (275%N, 0x400000040000000000000000000009000000000000000000000000000000000000013%N, 52%N, 0x7ffffffe7ffffffffffd0000000000000000000000000000000000000000000000019%N, 0x1%N, 265%N);
  (277%N, 0x100000004000000000001200000000000000000000000000000000000000000000032d%N, 51%N, 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffe7fa00000019%N, 0x6fc9d9006ca6a%N, 269%N);
  (279%N, 0x4000000000000000000000000000000000000000000000000000000000400240000013%N, 50%N, 0x7fffffffffffefffffffffffffffffffffffffffffffffffffffffd000000000000019%N, 0x3b1eba0000001%N, 271%N);
  (61%N, 0x1bffffffffffffff%N, 50%N, 0x1ffffcffffd00019%N, 0x30d9a647ffff%N, 52%N);
  (281%N, 0x1000000000000200000000000000000000000000000000000000000c00008000012021d%N, 49%N, 0x1ffffffffffffffffffffffdffffffffffffffffffffffffffffffe8000000000000019%N, 0x107aa91d3ec12%N, 271%N);
  (64%N, 0xdfffffffffffffff%N, 49%N, 0xffffffffff7fff59%N, 0x173e0c5f456df%N, 56%N);
  (7%N, 0x6f%N, 49%N, 0x75%N, 0x1%N, 0%N);
  (292%N, 0x800000000000000000000008000000000000000000000000000000c0000000002000ed821%N, 42%N, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd80000019%N, 0x136db7a03fc%N, 281%N);
  (32%N, 0xdfffffff%N, 42%N, 0xf7fffe99%N, 0x6153f%N, 28%N);
  (8%N, 0xdf%N, 42%N, 0xfb%N, 0x2%N, 0%N);
  (36%N, 0xe10002945%N, 41%N, 0xffffcc019%N, 0x30551e%N, 30%N);
  (296%N, 0xc0000000000000000000000000000000000000000000000000000000000000006000029013%N, 40%N, 0xfffffffffffffffffffffffffffffefffffffffffffffffffffe8000000000000000000019%N, 0xcd71ad9801%N, 286%N);
  (88%N, 0xdfffffffffffffffffffff%N, 40%N, 0xfffffffffffffffff3ffe9%N, 0xedf8c2ab87%N, 81%N);
  (301%N, 0x1000000000000000000000000000001000000000000000000000300000000000000001002905%N, 37%N, 0x1fffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffd0000019%N, 0xab269d97e%N, 291%N);
  (29%N, 0x1bffffff%N, 37%N, 0x1f9e8019%N, 0x13fff%N, 22%N);
  (303%N, 0x40000000000000000000000000000000000000008000000000000000000000000000c1009013%N, 36%N, 0x7fffffffffffffffffffffffffffffffffffffbffffffe800000000000000000000000000019%N, 0x8cbb49801%N, 295%N);
  (120%N, 0xdfffffffffffffffffffffffffffff%N, 36%N, 0xfffffffffffffcfffd000000000019%N, 0xfffffffff%N, 110%N);
  (305%N, 0x100000000000000000000000000000000000000800000060000000000000800012000000001e5%N, 35%N, 0x1fffffffffffffffffffffffffffffffffffe7ffffffffd000000000000000000000000000019%N, 0x38c1bb8ee%N, 297%N);
  (307%N, 0x40000000000000000000000000000000000040000000001200000000000000000000000000013%N, 34%N, 0x7ffffffffffffffffffffff3fd000000000000000000000000000000000000000000000000019%N, 0x1%N, 298%N);
  (309%N, 0x100000000000000000000002001200000000000000000000000000000000000000000000000013%N, 33%N, 0x1ffffffffffffffffffffffffffff7fa0000000000000000000000000000000000000000000019%N, 0x1%N, 300%N);
  (186%N, 0x37fffffffffffffffffffffffffffffffffffffffffffff%N, 33%N, 0x3ffffffffffffffffffffffffffffffff3fffffffffe819%N, 0x1b4a3a3ff%N, 176%N);
  (311%N, 0x400000000000000000000000000010180000000000000000000000000000000200000000000b1d%N, 32%N, 0x7fffffffffffffffffffffffffffffffffffffffcfffffffffffffffffffffffffffffff400019%N, 0x97c9d992%N, 303%N);
  (313%N, 0x1000000000000000000000000000000000000000080000000000000000000000000000000480013%N, 31%N, 0x1ffffffffffcfffffffffffffffffffe80000000000000000000000000000000000000000000019%N, 0x187c0001%N, 304%N);
  (315%N, 0x40000000000800000000000000000000900000000000000000000000000000000000000000001e5%N, 30%N, 0x7fffffffffffbfffffffffffffffffffffffffffff4000000000000000000000000000000000019%N, 0xc1bb8ee%N, 307%N);
  (147%N, 0x6ffffffffffffffffffffffffffffffffffff%N, 30%N, 0x7fffffffffffffeffffffffffffffff400019%N, 0x2dfffff%N, 139%N);
  (23%N, 0x6fffff%N, 30%N, 0x73ffb9%N, 0x3af%N, 19%N);
  (317%N, 0x100000000000080000000000000000000000000000300000000000000200000000000000032000c7%N, 29%N, 0x1fffffffffffffffffffffffffffffffffffffffffffffffff3fffffffffffffffd0000000000019%N, 0x1ecffffb%N, 312%N);
  (319%N, 0x40000000000000000000000000000000000000000000000002000000000000000012000000000013%N, 28%N, 0x7fffffff7fffffffffffffffffa00000000000000000000000000000000000000000000000000019%N, 0x1%N, 312%N);
  (214%N, 0x37ffffffffffffffffffffffffffffffffffffffffffffffffffff%N, 28%N, 0x3ffffffffffffffffffffffffffffffffffffffffffffff7d00019%N, 0x247ffff%N, 207%N);
  (21%N, 0x1bffff%N, 28%N, 0x1fffb9%N, 0x3af%N, 20%N);
  (321%N, 0x100000001000000000000000001800000000000000000000000000000000000000000000010c00095%N, 27%N, 0x1ffff3000000000000000000000000000000000000000000000000000000000000000000000000019%N, 0x7149896%N, 312%N);
  (323%N, 0x40000a4000000000000000000000000000000000000000000000000000000000000000000000001e5%N, 26%N, 0x7fcfffffffffffffffffffffffffffffffffffffffffffffffffffff4000000000000000000000019%N, 0x1bb8ee%N, 313%N);
  (325%N, 0x1008000000000000000000000000000000000000000000000000000004800000000000000000000013%N, 25%N, 0x1fffffffffff3fffffffffffffff400000000000000000000000000000000000000000000000000019%N, 0x1%N, 316%N);
  (327%N, 0x40000000000200000000000000004800000000000000000000000000000000000000000000000001e5%N, 24%N, 0x7ffffffbfffffffffffffffffffe800000000000000000000000000000000000000000000000000019%N, 0x1bb8ee%N, 319%N);
  (216%N, 0xdfffffffffffffffffffffffffffffffffffffffffffffffffffff%N, 24%N, 0xffffffffffffffffffffdfffffffffffffd0000000000000000019%N, 0xffffff%N, 207%N);
  (77%N, 0x1bffffffffffffffffff%N, 24%N, 0x1ffffffffffefd000019%N, 0x7fffff%N, 70%N);
  (25%N, 0x1bfffff%N, 24%N, 0x1fbfe99%N, 0x153f%N, 19%N);
  (8%N, 0xdf%N, 24%N, 0xfb%N, 0x2%N, 0%N);
  (329%N, 0x100000008000000000000000000060000000000000000000040000000000000c000000000020c082945%N, 23%N, 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffefffffffa0000000000000000000019%N, 0x1bb51e%N, 321%N);
  (90%N, 0x37fffffffffffffffffffff%N, 23%N, 0x3fffffffffbfffffffffa19%N, 0x3d0eff%N, 82%N);
  (10%N, 0x37f%N, 23%N, 0x3a1%N, 0x3%N, 0%N);
  (340%N, 0x8000000000000000000000000000000000000000000000000000400000030000000001000000000321c6d%N, 16%N, 0xfffffffff9ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe800000000019%N, 0xdb0a%N, 331%N);
  (342%N, 0x20000000010000000000000000000000000000000000000000000000000000000000000000900000000013%N, 15%N, 0x3ffffffffff9fffffffffffffffffffffffffffffffffffffffffffff40000000000000000000000000019%N, 0x1%N, 335%N);
  (344%N, 0x800000000010000000000000000000000000000000000000000000000480000000000000000000000001e5%N, 14%N, 0xfffffffffffffffffff7fffffffffffffffffd000000000000000000000000000000000000000000000019%N, 0x38ee%N, 335%N);
  (193%N, 0x1bfffffffffffffffffffffffffffffffffffffffffffffff%N, 14%N, 0x1f9fffffffffffffffff40000000000000000000000000019%N, 0x3fff%N, 186%N);
  (346%N, 0x20000000000000000001000000000000000000c100000000000000000048000000000000000000000000013%N, 13%N, 0x3fffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffe99%N, 0x1541%N, 336%N);
  (8%N, 0xdf%N, 13%N, 0xfb%N, 0x2%N, 0%N);
  (348%N, 0x800000000000000000000000000000000000000000000000004000000000000000000000000000000002945%N, 12%N, 0xfffffffffffffffffffffffffffcfffffffffd0000000000000000000000000000000000000000000000019%N, 0x51e%N, 344%N);
  (350%N, 0x2000000000000000000000000000800000000012000000000000000000000000000000000000000000000013%N, 11%N, 0x3fffffffffffffffffffffefffffffffffffffffd00000000000000000000000000000000000000000000019%N, 0x1%N, 340%N);
  (189%N, 0x1bffffffffffffffffffffffffffffffffffffffffffffff%N, 11%N, 0x1fffffffffffffffe7ffffffffffffffffffffa000000019%N, 0x7ff%N, 178%N);
  (352%N, 0x8000000000000000000000200000000000000000c000000000000000400000000000000000000024000001e5%N, 10%N, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffff419%N, 0x2ee%N, 343%N);
  (11%N, 0x6ff%N, 10%N, 0x7e9%N, 0x7%N, 10%N);
  (360%N, 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000020000c2b39%N, 5%N, 0xffffffffffffffffffffffffffffffffe900000000000000000000000000000000000000000000000000000019%N, 0x10%N, 349%N);
  (362%N, 0x2000000000000000000000000000000000c00000000000000000000000000000000000000000000000000000013%N, 4%N, 0x3ffffffffffffffffffffffffffffffffffffffffffffffffffe7ffffffffffffa0000000000000000000000019%N, 0x1%N, 353%N);
  (364%N, 0x8000000000000000000000000000000000000000000000000004000000000000024000000000000000000000013%N, 3%N, 0xffffffffffffffffffffffffff3fffffffffffffffffffffffffffffffffffe8000000000000000000000000019%N, 0x1%N, 357%N);
  (366%N, 0x2000000000000000000000000020000000000000000000000000000000000000900000000000000000000000021d%N, 2%N, 0x3ffffdffffff40000000000000000000000000000000000000000000000000000000000000000000000000000019%N, 0x2%N, 359%N);
  (319%N, 0x6fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff%N, 2%N, 0x7ffffffffffdfffffffffffffffffffffffffffffffffffffffffffffe8000000000000000000019%N, 0x3%N, 310%N);
  (88%N, 0xdfffffffffffffffffffff%N, 2%N, 0xfffffffffffffffff3ffe9%N, 0x3%N, 81%N);
  (368%N, 0x80000400000300000000000400000000000000000000000000000000000000000000060000000000000000200015%N, 1%N, 0xfffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffd00000000000000000000000000000019%N, 0x0%N, 361%N);
  (129%N, 0x1bfffffffffffffffffffffffffffffff%N, 1%N, 0x1ffffffffffffffffffe0000000000001%N, 0x1%N, 120%N);
  (367%N, 0x40000000010000000000000000000000000000000000000000000000000180000000000000000008000000000011%N, 2%N, 0x7c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019%N, 0x0%N, 365%N)
].

Lemma checkPartA_jsAll : checkPartA_gen 125 86 60 45 40 jsAll = true.
Proof. vm_cast_no_check (eq_refl true). Qed.

Theorem jsAll_valid : JumpsValidB jsAll.
Proof. exact (checkPartA_gen_sound 125 86 60 45 40 jsAll ltac:(clear; lia) checkPartA_jsAll). Qed.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).

Local Open Scope N_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

(* ------------------------------------------------------------------ *)
(* Section 1: Part B RLE Machine Definitions                          *)
(* ------------------------------------------------------------------ *)

Definition rlePush1 (b : Blk) (l : list (Blk * N)) : list (Blk * N) :=
  match l with
  | [] => [(b, 0)]
  | (b0, m0) :: rest => if blk_eqb b b0 then (b, m0 + 1) :: rest else (b, 0) :: (b0, m0) :: rest
  end.

Definition rlePushM (b : Blk) (m : N) (l : list (Blk * N)) : list (Blk * N) :=
  match l with
  | [] => [(b, m)]
  | (b0, m0) :: rest => if blk_eqb b b0 then (b, m + m0 + 1) :: rest else (b, m) :: (b0, m0) :: rest
  end.

Definition rlePop (l : list (Blk * N)) : Blk * list (Blk * N) :=
  match l with
  | [] => (B0, [])
  | (b0, m0) :: rest => if N.eqb m0 0 then (b0, rest) else (b0, (b0, N.pred m0) :: rest)
  end.

Fixpoint realignRLE (c : Sym) (l : list (Blk * N)) : list (Blk * N) :=
  match l with
  | [] => match c with S0 => [] | S1 => [(B2, 0)] end
  | (b, m) :: rest =>
    let bHi := blkHi b in
    let c' := blkLo b in
    let b0 := mkBlk c bHi in
    let tail := realignRLE c' rest in
    if N.eqb m 0 then rlePush1 b0 tail
    else rlePush1 b0 (rlePushM (mkBlk c' bHi) (N.pred m) tail)
  end.

Fixpoint sweepL23 (ll : list (Blk * N)) (cur : Blk) (rr : list (Blk * N)) : list (Blk * N) * Blk * list (Blk * N) :=
  match ll with
  | [] => ([], cur, rr)
  | (b, m) :: ll' =>
    let c' := if blk_eqb cur B2 then B3 else B2 in
    let r1 := rlePush1 c' rr in
    match b with
    | B2 =>
      if N.eqb m 0 then sweepL23 ll' B2 r1 else sweepL23 ll' B2 (rlePushM B3 (N.pred m) r1)
    | B3 =>
      if N.eqb m 0 then sweepL23 ll' B3 r1 else sweepL23 ll' B3 (rlePushM B2 (N.pred m) r1)
    | _ =>
      if N.eqb m 0 then (ll', b, r1) else ((b, N.pred m) :: ll', b, r1)
    end
  end.

Fixpoint splitModeARLE (l : list (Blk * N)) : N * N * list (Blk * N) :=
  match l with
  | [] => (0, 0, [])
  | (b, m) :: rest =>
    let k := m + 1 in
    match b with
    | B2 =>
      let ih := splitModeARLE rest in
      (fst (fst ih) + k, N.shiftl (snd (fst ih)) k, snd ih)
    | B3 =>
      let ih := splitModeARLE rest in
      (fst (fst ih) + k, N.shiftl (snd (fst ih)) k + (N.shiftl 1 k - 1), snd ih)
    | _ => (0, 0, (b, m) :: rest)
    end
  end.

Fixpoint encodeModeARLEF (f : nat) (rest : list (Blk * N)) (len x : N) : list (Blk * N) :=
  match f with
  | O => rest
  | S f' =>
    if N.eqb len 0 then rest
    else if N.eqb x 0 then rlePushM B2 (len - 1) rest
    else
      let is_odd := N.odd x in
      let b := if is_odd then B3 else B2 in
      let k := minN len (ctz512 (if is_odd then x + 1 else x)) in
      rlePushM b (k - 1) (encodeModeARLEF f' rest (len - k) (N.shiftr x k))
  end.

Definition stepANone (len x : N) : bool :=
  if N.leb len 511 then
    match stepAFastK len (N.shiftl 1 len) x with None => true | Some _ => false end
  else false.

Fixpoint advanceLCFF (f : nat) (w v b : N) : N * N :=
  match f with
  | O => (w, v)
  | S f' =>
    if N.eqb b 0 then (w, v)
    else
      let p := N.shiftl 1 w in
      let vb := v + b in
      if N.ltb vb p then (w, vb)
      else advanceLCFF f' (w + 1) 0 (vb - p)
  end.

Record AuxSt := mkAux { a_ex : bool; a_mw : N; a_mv : N; a_js : list Jump }.
Record PartBSt := mkPB { pb_L : list (Blk * N); pb_cur : Blk; pb_R : list (Blk * N); pb_d : bool; pb_q : Q; pb_aux : AuxSt }.

Definition goR (ll rr : list (Blk * N)) (b' : Blk) (q' : Q) (aux : AuxSt) : option (option PartBSt) :=
  let p := rlePop rr in Some (Some (mkPB (rlePush1 b' ll) (fst p) (snd p) false q' aux)).

Definition goL (ll rr : list (Blk * N)) (b' : Blk) (q' : Q) (aux : AuxSt) : option (option PartBSt) :=
  match ll with
  | [] =>
    if N.eqb (a_mw aux) 0 then None
    else
      let b0 := if N.odd (a_mv aux) then B1 else B0 in
      let cur' := match blkHi b' with S0 => B0 | S1 => B1 end in
      Some (Some (mkPB [(b0, 0)] cur' (realignRLE (blkLo b') rr) false q'
                       (mkAux (a_ex aux) (N.pred (a_mw aux)) (N.div2 (a_mv aux)) (a_js aux))))
  | (b0, m0) :: ll' =>
    if N.eqb m0 0 then Some (Some (mkPB ll' b0 (rlePush1 b' rr) true q' aux))
    else Some (Some (mkPB ((b0, N.pred m0) :: ll') b0 (rlePush1 b' rr) true q' aux))
  end.

Definition stepRLE (fEnc fAdv : nat) (st : PartBSt) : option (option PartBSt) :=
  let ll := pb_L st in let cur := pb_cur st in let rr := pb_R st in
  let d := pb_d st in let q := pb_q st in let aux := pb_aux st in
  match d, cur, q with
  | false, B0, A => goR ll rr B3 C aux
  | false, B0, B => goL ll rr B2 C aux
  | false, B0, C => goL ll rr B2 A aux
  | false, B0, D => goL ll rr B0 C aux
  | false, B0, E => Some None
  | false, B0, F => None

  | false, B1, A => goR ll rr B2 E aux
  | false, B1, B => goL ll rr B3 C aux
  | false, B1, C => goL ll rr B3 A aux
  | false, B1, D => goL ll rr B1 C aux
  | false, B1, E =>
    match ll with
    | _ :: _ => goR ll rr B0 B aux
    | [] =>
      let fallback :=
        let sp := splitModeARLE rr in
        let len := fst (fst sp) in let x := snd (fst sp) in let rest := snd sp in
        match a_js aux with
        | (jL, jx, Mj, x'j, bmj, _) :: js' =>
          if (N.eqb len jL && N.eqb x jx)%bool then
            let rr' := encodeModeARLEF fEnc rest len x'j in
            if (a_ex aux && N.eqb Mj 140)%bool then
              let wv := advanceLCFF fAdv (a_mw aux) (a_mv aux) bmj in
              Some (Some (mkPB [] B1 rr' false E (mkAux true (fst wv) (snd wv) js')))
            else if N.leb Mj (a_mw aux) then
              Some (Some (mkPB [] B1 rr' false E (mkAux false Mj (N.land (a_mv aux + bmj) (N.shiftl 1 Mj - 1)) js')))
            else None
          else if stepANone len x then
            let p := rlePop rr in Some (Some (mkPB [(B0, 0)] (fst p) (snd p) false B aux))
          else None
        | [] =>
          if stepANone len x then
            let p := rlePop rr in Some (Some (mkPB [(B0, 0)] (fst p) (snd p) false B aux))
          else None
        end in
      match rr with
      | (B2, m0) :: (B3, m1) :: r2 =>
        if N.eqb m0 0 then
          if N.eqb m1 0 then
            match r2 with
            | (B1, m2) :: r3 =>
              let rr' := if N.eqb m2 0 then r3 else (B1, N.pred m2) :: r3 in
              Some (Some (mkPB [] B1 rr' false E (mkAux (a_ex aux) (a_mw aux + 2) (N.shiftl (a_mv aux) 2) (a_js aux))))
            | _ =>
              Some (Some (mkPB [] B1 (realignRLE S1 r2) false E (mkAux (a_ex aux) (a_mw aux + 1) (N.shiftl (a_mv aux) 1) (a_js aux))))
            end
          else
            Some (Some (mkPB [] B1 (realignRLE S1 ((B3, N.pred m1) :: r2)) false E (mkAux (a_ex aux) (a_mw aux + 1) (N.shiftl (a_mv aux) 1) (a_js aux))))
        else fallback
      | _ => fallback
      end
    end
  | false, B1, F => None

  | false, B2, A => goL ll rr B2 D aux
  | false, B2, B => goR ll rr B0 F aux
  | false, B2, C =>
    match ll with
    | [] => goL [] rr B3 D aux
    | (B0, m0) :: ll' =>
      if N.eqb m0 0 then let sw := sweepL23 ll B2 rr in Some (Some (mkPB (fst (fst sw)) (snd (fst sw)) (snd sw) true D aux))
      else
        let m := N.pred m0 in
        let l1 := if N.eqb m 0 then ll' else (B0, N.pred m) :: ll' in
        let base := rlePushM B0 1 (rlePush1 B1 l1) in
        match rr with
        | (B3, mr) :: rr' =>
          let p := rlePop rr' in
          if N.eqb mr 0 then Some (Some (mkPB (rlePush1 B1 base) (fst p) (snd p) false C aux))
          else Some (Some (mkPB (rlePushM B3 (N.pred mr) (rlePush1 B1 base)) (fst p) (snd p) false C aux))
        | (B2, mr) :: rr' =>
          let p := rlePop rr' in Some (Some (mkPB (rlePushM B2 mr base) (fst p) (snd p) false E aux))
        | _ => let p := rlePop rr in Some (Some (mkPB base (fst p) (snd p) false E aux))
        end
    | (B1, m0) :: ll' =>
      let l1 := if N.eqb m0 0 then ll' else (B1, N.pred m0) :: ll' in
      let l2 := rlePushM B3 1 l1 in
      match rr with
      | (B3, mr) :: rr' => let p := rlePop rr' in Some (Some (mkPB (rlePushM B3 mr l2) (fst p) (snd p) false C aux))
      | _ => let p := rlePop rr in Some (Some (mkPB l2 (fst p) (snd p) false C aux))
      end
    | _ => let sw := sweepL23 ll B2 rr in Some (Some (mkPB (fst (fst sw)) (snd (fst sw)) (snd sw) true D aux))
    end
  | false, B2, D => goL ll rr B0 A aux
  | false, B2, E =>
    match rr with
    | (B2, mr) :: rr' => let p := rlePop rr' in Some (Some (mkPB (rlePushM B2 (mr + 1) ll) (fst p) (snd p) false E aux))
    | _ => let p := rlePop rr in Some (Some (mkPB (rlePush1 B2 ll) (fst p) (snd p) false E aux))
    end
  | false, B2, F => goL ll rr B3 A aux

  | false, B3, A => goL ll rr B3 D aux
  | false, B3, B => goR ll rr B0 C aux
  | false, B3, C =>
    match rr with
    | (B3, mr) :: rr' => let p := rlePop rr' in Some (Some (mkPB (rlePushM B3 (mr + 1) ll) (fst p) (snd p) false C aux))
    | _ => let p := rlePop rr in Some (Some (mkPB (rlePush1 B3 ll) (fst p) (snd p) false C aux))
    end
  | false, B3, D => goL ll rr B1 A aux
  | false, B3, E =>
    match rr with
    | (B3, mr0) :: (B2, mr1) :: r2 =>
      let r'' := if N.eqb mr1 0 then r2 else (B2, N.pred mr1) :: r2 in
      let r4 := if N.eqb mr0 0 then rlePush1 B3 r'' else rlePushM B2 (N.pred mr0) (rlePush1 B3 r'') in
      let sw := sweepL23 ll B3 (rlePush1 B3 r4) in
      Some (Some (mkPB (fst (fst sw)) (snd (fst sw)) (snd sw) true D aux))
    | (B3, mr0) :: r1 =>
      let p := rlePop r1 in Some (Some (mkPB (rlePushM B3 mr0 (rlePush1 B1 ll)) (fst p) (snd p) false C aux))
    | _ => goR ll rr B1 C aux
    end
  | false, B3, F => goR ll rr B0 E aux

  | true, B0, A =>
    match rr with
    | (B3, mr0) :: (B1, mr1) :: r2 =>
      if N.eqb mr0 0 then Some (Some (mkPB (rlePushM B1 mr1 ll) B0 (rlePush1 B3 r2) true A aux))
      else goR ll rr B1 B aux
    | _ => goR ll rr B1 B aux
    end
  | true, B0, B => goL ll rr B3 A aux
  | true, B0, C => goR ll rr B2 E aux
  | true, B0, D =>
    match ll with
    | (B0, m0) :: ll' =>
      let l1 := if N.eqb m0 0 then ll' else (B0, N.pred m0) :: ll' in
      match rr with
      | (B3, mr0) :: r1 =>
        if N.eqb mr0 0 then
          match r1 with
          | (B2, mr1) :: r2 =>
            let case2 := let p := rlePop r2 in Some (Some (mkPB (rlePushM B2 mr1 (rlePushM B0 1 (rlePush1 B1 l1))) (fst p) (snd p) false E aux)) in
            match r2 with
            | (B3, mr2) :: (B2, mr3) :: r4 =>
              if N.eqb mr2 0 then case2
              else
                let r' := N.pred mr2 in
                if (N.eqb mr1 0 && N.eqb r' 0)%bool then
                  Some (Some (mkPB (rlePush1 B0 (rlePushM B1 mr3 l1)) B0 ((B3, 0) :: (B2, 0) :: rlePushM B3 1 r4) true D aux))
                else
                  let r2' := if N.eqb mr3 0 then r4 else (B2, N.pred mr3) :: r4 in
                  let r4' := if N.eqb r' 0 then rlePush1 B3 r2' else rlePushM B2 (N.pred r') (rlePush1 B3 r2') in
                  Some (Some (mkPB (rlePush1 B0 (rlePush1 B1 l1)) B0 (rlePushM B3 mr1 (rlePush1 B2 (rlePush1 B3 r4'))) true D aux))
            | _ => case2
            end
          | _ => let p := rlePop r1 in Some (Some (mkPB (rlePushM B0 1 (rlePush1 B1 l1)) (fst p) (snd p) false E aux))
          end
        else
          let p0 := N.pred mr0 in
          let l2 := rlePush1 B1 (rlePushM B0 1 (rlePush1 B1 l1)) in
          let l3 := if N.eqb p0 0 then l2 else rlePushM B3 (N.pred p0) l2 in
          let pr := rlePop r1 in Some (Some (mkPB l3 (fst pr) (snd pr) false C aux))
      | _ => let p := rlePop rr in Some (Some (mkPB (rlePush1 B0 (rlePush1 B1 l1)) (fst p) (snd p) false F aux))
      end
    | _ => goL ll rr B2 A aux
    end
  | true, B0, E => goR ll rr B0 F aux
  | true, B0, F => None

  | true, B1, A =>
    match ll with
    | [] =>
      if a_ex aux then
        if N.ltb (a_mv aux + 1) (N.shiftl 1 (a_mw aux)) then
          Some (Some (mkPB [] B1 rr false E (mkAux true (a_mw aux) (a_mv aux + 1) (a_js aux))))
        else
          Some (Some (mkPB [] B1 rr false E (mkAux true (a_mw aux + 1) 0 (a_js aux))))
      else
        Some (Some (mkPB [] B1 rr false E (mkAux false (a_mw aux) (N.land (a_mv aux + 1) (N.shiftl 1 (a_mw aux) - 1)) (a_js aux))))
    | (B1, m0) :: ll' => Some (Some (mkPB ll' B1 (rlePushM B3 m0 rr) true A aux))
    | _ => goL ll rr B1 C aux
    end
  | true, B1, B => goR ll rr B0 E aux
  | true, B1, C => goR ll rr B1 C aux
  | true, B1, D =>
    match rr with
    | (B2, mr0) :: rr' =>
      let r1 := if N.eqb mr0 0 then rr' else (B2, N.pred mr0) :: rr' in
      let sw := sweepL23 ll B3 (rlePush1 B3 r1) in
      Some (Some (mkPB (fst (fst sw)) (snd (fst sw)) (snd sw) true D aux))
    | (B3, mr0) :: rr' =>
      let p := rlePop rr' in Some (Some (mkPB (rlePushM B3 (mr0 + 1) ll) (fst p) (snd p) false C aux))
    | _ => goR ll rr B3 C aux
    end
  | true, B1, E => goR ll rr B0 C aux
  | true, B1, F => goR ll rr B0 B aux

  | true, B2, A =>
    match rr with
    | (B1, mr0) :: rr' =>
      let fallback :=
        let r1 := if N.eqb mr0 0 then rr' else (B1, N.pred mr0) :: rr' in
        match r1 with
        | (B3, mr1) :: r2 => let p := rlePop r2 in Some (Some (mkPB (rlePushM B3 (mr1 + 2) ll) (fst p) (snd p) false C aux))
        | _ => let p := rlePop r1 in Some (Some (mkPB (rlePushM B3 1 ll) (fst p) (snd p) false C aux))
        end in
      if N.eqb mr0 0 then fallback
      else match ll with
      | (B2, ml0) :: ll' =>
        let m := N.pred mr0 in
        let r'' := if N.eqb m 0 then rr' else (B1, N.pred m) :: rr' in
        Some (Some (mkPB ll' B2 (rlePushM B1 1 (rlePushM B3 ml0 r'')) true A aux))
      | _ => fallback
      end
    | _ => goR ll rr B3 B aux
    end
  | true, B2, B => goR ll rr B3 C aux
  | true, B2, C => goL ll rr B3 D aux
  | true, B2, D =>
    match ll with
    | [] => goL [] rr B3 D aux
    | _ :: _ => let sw := sweepL23 ll B2 rr in Some (Some (mkPB (fst (fst sw)) (snd (fst sw)) (snd sw) true D aux))
    end
  | true, B2, E => goR ll rr B2 F aux
  | true, B2, F => None

  | true, B3, A =>
    match ll with
    | (B3, ml0) :: ll' =>
      match ll' with
      | [] => Some (Some (mkPB [] B3 (rlePushM B1 ml0 rr) true A aux))
      | _ :: _ => let p := rlePop ll' in Some (Some (mkPB (snd p) (fst p) (rlePushM B1 (ml0 + 1) rr) true A aux))
      end
    | _ => goL ll rr B1 A aux
    end
  | true, B3, B => goR ll rr B2 E aux
  | true, B3, C => goR ll rr B3 C aux
  | true, B3, D =>
    match ll with
    | [] => goL [] rr B2 D aux
    | _ :: _ => let sw := sweepL23 ll B3 rr in Some (Some (mkPB (fst (fst sw)) (snd (fst sw)) (snd sw) true D aux))
    end
  | true, B3, E => goR ll rr B2 C aux
  | true, B3, F => goR ll rr B2 B aux
  end.

Fixpoint runPowB (fEnc fAdv : nat) (k : nat) (st : option PartBSt) : option (option PartBSt) :=
  match k with
  | O => match st with None => Some None | Some x => stepRLE fEnc fAdv x end
  | S k' =>
    match runPowB fEnc fAdv k' st with
    | None => None
    | Some None => Some None
    | Some (Some x) => runPowB fEnc fAdv k' (Some x)
    end
  end.

Definition initR : list (Blk * N) :=
  [(B3, 0); (B2, 0); (B3, 0); (B2, 0); (B3, 0); (B2, 0); (B3, 4); (B2, 2);
   (B3, 1); (B2, 0); (B3, 1); (B2, 3); (B3, 0); (B2, 0); (B3, 0); (B2, 0);
   (B3, 0); (B2, 0); (B3, 0); (B2, 0); (B3, 0); (B2, 3); (B3, 1)].

Definition ckpt0 : PartBSt := mkPB [] B1 initR false E (mkAux true 5 0 jsAll).

Definition checkPartB_gen (fEnc fAdv k : nat) (st0 : PartBSt) : bool :=
  match runPowB fEnc fAdv k (Some st0) with
  | Some None => true
  | _ => false
  end.

(* ------------------------------------------------------------------ *)
(* Section 2: RLE Decoding & Simulation Specification                 *)
(* ------------------------------------------------------------------ *)

Fixpoint rleToBlks (l : list (Blk * N)) : list Blk :=
  match l with
  | [] => []
  | (b, m) :: rest => repN (m + 1) b ++ rleToBlks rest
  end.

Definition Sim (st : PartBSt) : Prop :=
  exists w v : N,
    v < 2 ^ w /\
    (a_ex (pb_aux st) = true -> w = a_mw (pb_aux st) /\ v = a_mv (pb_aux st)) /\
    (a_ex (pb_aux st) = false -> a_mw (pb_aux st) <= w /\ v mod 2 ^ (a_mw (pb_aux st)) = a_mv (pb_aux st) mod 2 ^ (a_mw (pb_aux st))) /\
    JumpsValidB (a_js (pb_aux st)) /\
    Reach bzStart58032 (Some (w, v), (rleToBlks (pb_L st), pb_cur st, rleToBlks (pb_R st), pb_d st, pb_q st)).

Lemma rleToBlks_cons : forall b m rest,
  rleToBlks ((b, m) :: rest) = repN (m + 1) b ++ rleToBlks rest.
Proof. reflexivity. Qed.

Lemma rleToBlks_cons_head : forall b m rest,
  rleToBlks ((b, m) :: rest) = b :: rleToBlks (if N.eqb m 0 then rest else (b, N.pred m) :: rest).
Proof.
  intros b m rest. cbn [rleToBlks].
  destruct (N.eqb m 0) eqn:Em.
  - apply N.eqb_eq in Em. subst m. cbn [N.add]. rewrite repN_1. reflexivity.
  - apply N.eqb_neq in Em. cbn [rleToBlks].
    replace (m + 1) with ((N.pred m + 1) + 1) by lia.
    rewrite repN_succ. reflexivity.
Qed.

Lemma rlePush1_sound : forall b l,
  rleToBlks (rlePush1 b l) = b :: rleToBlks l.
Proof.
  intros b [|[b0 m0] rest]; cbn [rlePush1 rleToBlks].
  - rewrite repN_1. reflexivity.
  - destruct (blk_eqb b b0) eqn:Eb.
    + apply blk_eqb_eq in Eb. subst b0. cbn [rleToBlks].
      replace (m0 + 1 + 1) with ((m0 + 1) + 1) by lia.
      rewrite repN_succ. reflexivity.
    + cbn [rleToBlks]. rewrite repN_1. reflexivity.
Qed.

Lemma rlePushM_sound : forall b m l,
  rleToBlks (rlePushM b m l) = repN (m + 1) b ++ rleToBlks l.
Proof.
  intros b m [|[b0 m0] rest]; cbn [rlePushM rleToBlks].
  - reflexivity.
  - destruct (blk_eqb b b0) eqn:Eb.
    + apply blk_eqb_eq in Eb. subst b0. cbn [rleToBlks].
      replace (m + m0 + 1 + 1) with ((m + 1) + (m0 + 1)) by lia.
      rewrite repN_add, app_assoc. reflexivity.
    + cbn [rleToBlks]. reflexivity.
Qed.

Lemma rlePop_sound : forall l,
  fst (rlePop l) = List.hd B0 (rleToBlks l) /\
  rleToBlks (snd (rlePop l)) = List.tl (rleToBlks l).
Proof.
  intros [|[b0 m0] rest]; cbn [rlePop rleToBlks].
  - split; reflexivity.
  - destruct (N.eqb m0 0) eqn:Em.
    + apply N.eqb_eq in Em. subst m0. rewrite repN_1. split; reflexivity.
    + apply N.eqb_neq in Em. cbn [fst snd rleToBlks].
      replace (m0 + 1) with ((N.pred m0 + 1) + 1) by lia.
      rewrite repN_succ. split; reflexivity.
Qed.

Lemma realignOdd_rep : forall c b m tail,
  realignOdd c (repN (m + 1) b ++ tail) =
  mkBlk c (blkHi b) :: repN m (mkBlk (blkLo b) (blkHi b)) ++ realignOdd (blkLo b) tail.
Proof.
  intros c b m. revert c. induction m using N.peano_ind; intros c tail.
  - cbn [N.add]. rewrite repN_1, repN_0. reflexivity.
  - replace (N.succ m + 1) with ((m + 1) + 1) by lia.
    rewrite (repN_succ (m + 1) b). cbn [app realignOdd]. f_equal.
    replace (N.succ m) with (m + 1) by lia.
    rewrite (repN_succ m (mkBlk (blkLo b) (blkHi b))). cbn [app]. apply IHm.
Qed.

Lemma realignRLE_sound : forall c l,
  rleToBlks (realignRLE c l) = realignOdd c (rleToBlks l).
Proof.
  intros c l. revert c. induction l as [|[b m] rest IH]; intros c; cbn [realignRLE rleToBlks realignOdd].
  - destruct c; reflexivity.
  - destruct (N.eqb m 0) eqn:Em.
    + apply N.eqb_eq in Em. subst m.
      rewrite rlePush1_sound, IH, repN_1. reflexivity.
    + apply N.eqb_neq in Em.
      rewrite rlePush1_sound, rlePushM_sound, IH, realignOdd_rep.
      replace (N.pred m + 1) with m by lia. reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* Section 3: Macro Reachability Rules in normEpochStep               *)
(* ------------------------------------------------------------------ *)

Lemma normEpochStep_block : forall w v L cur R d q,
  ~ (L = [] /\ cur = B1 /\ d = false /\ q = E) ->
  ~ (L = [] /\ cur = B1 /\ d = true /\ q = A) ->
  normEpochStep (Some (w, v), (L, cur, R, d, q)) = abzBlockStep (Some (w, v), (L, cur, R, d, q)).
Proof.
  intros w v L cur R d q H1 H2.
  destruct L as [|b L']; [| reflexivity].
  destruct cur, d, q; try reflexivity.
  - exfalso; apply H2; repeat split.
  - exfalso; apply H1; repeat split.
Qed.

Lemma pb_blk_r : forall w v L cur R d q q' b',
  ~ (L = [] /\ cur = B1 /\ d = false /\ q = E) ->
  ~ (L = [] /\ cur = B1 /\ d = true /\ q = A) ->
  blkStep cur d q = Some (true, q', b') ->
  Reach (Some (w, v), (L, cur, R, d, q)) (Some (w, v), (b' :: L, List.hd B0 R, List.tl R, false, q')).
Proof.
  intros w v L cur R d q q' b' H1 H2 Hs.
  apply reach_step. rewrite normEpochStep_block by assumption.
  cbn [abzBlockStep]. rewrite Hs. reflexivity.
Qed.

Lemma pb_blk_l : forall w v bPrev L' cur R d q q' b',
  blkStep cur d q = Some (false, q', b') ->
  Reach (Some (w, v), (bPrev :: L', cur, R, d, q)) (Some (w, v), (L', bPrev, b' :: R, true, q')).
Proof.
  intros w v bPrev L' cur R d q q' b' Hs.
  apply reach_step. rewrite normEpochStep_block by (intros [H _]; discriminate).
  cbn [abzBlockStep]. rewrite Hs. reflexivity.
Qed.

Lemma pb_sweepR3_q2 : forall k w v L R,
  Reach (Some (w, v), (L, B3, repN k B3 ++ R, false, C))
        (Some (w, v), (repN (k + 1) B3 ++ L, List.hd B0 R, List.tl R, false, C)).
Proof.
  intros k. induction k using N.peano_ind; intros w v L R.
  - rewrite repN_0, repN_1.
    eapply pb_blk_r; [intros [_ [H _]]; discriminate | intros [_ [H _]]; discriminate | reflexivity].
  - replace (N.succ k) with (k + 1) by lia.
    rewrite repN_succ. cbn [app].
    eapply reach_trans.
    + eapply pb_blk_r; [intros [_ [H _]]; discriminate | intros [_ [H _]]; discriminate | reflexivity].
    + cbn [List.hd List.tl]. pose proof (IHk w v (B3 :: L) R) as H2.
      rewrite repN_cons_app in H2. rewrite repN_succ. exact H2.
Qed.

Lemma pb_sweepR2_q4 : forall k w v L R,
  Reach (Some (w, v), (L, B2, repN k B2 ++ R, false, E))
        (Some (w, v), (repN (k + 1) B2 ++ L, List.hd B0 R, List.tl R, false, E)).
Proof.
  intros k. induction k using N.peano_ind; intros w v L R.
  - rewrite repN_0, repN_1.
    eapply pb_blk_r; [intros [_ [H _]]; discriminate | intros [_ [H _]]; discriminate | reflexivity].
  - replace (N.succ k) with (k + 1) by lia.
    rewrite repN_succ. cbn [app].
    eapply reach_trans.
    + eapply pb_blk_r; [intros [_ [H _]]; discriminate | intros [_ [H _]]; discriminate | reflexivity].
    + cbn [List.hd List.tl]. pose proof (IHk w v (B2 :: L) R) as H2.
      rewrite repN_cons_app in H2. rewrite repN_succ. exact H2.
Qed.

Lemma pb_sweepL3_q3 : forall k w v L R,
  Reach (Some (w, v), (repN k B3 ++ L, B3, R, true, D))
        (Some (w, v), (L, B3, repN k B2 ++ R, true, D)).
Proof.
  intros k. induction k using N.peano_ind; intros w v L R.
  - rewrite !repN_0. apply reach_refl.
  - replace (N.succ k) with (k + 1) by lia.
    rewrite repN_succ. cbn [app].
    eapply reach_trans.
    + eapply pb_blk_l; reflexivity.
    + pose proof (IHk w v L (B2 :: R)) as H2.
      rewrite repN_cons_app in H2. rewrite repN_succ. exact H2.
Qed.

Lemma pb_sweepL2_q3 : forall k w v L R,
  Reach (Some (w, v), (repN k B2 ++ L, B2, R, true, D))
        (Some (w, v), (L, B2, repN k B3 ++ R, true, D)).
Proof.
  intros k. induction k using N.peano_ind; intros w v L R.
  - rewrite !repN_0. apply reach_refl.
  - replace (N.succ k) with (k + 1) by lia.
    rewrite repN_succ. cbn [app].
    eapply reach_trans.
    + eapply pb_blk_l; reflexivity.
    + pose proof (IHk w v L (B3 :: R)) as H2.
      rewrite repN_cons_app in H2. rewrite repN_succ. exact H2.
Qed.

Lemma pb_sweepL3_q0 : forall k w v L R,
  Reach (Some (w, v), (repN k B3 ++ L, B3, R, true, A))
        (Some (w, v), (L, B3, repN k B1 ++ R, true, A)).
Proof.
  intros k. induction k using N.peano_ind; intros w v L R.
  - rewrite !repN_0. apply reach_refl.
  - replace (N.succ k) with (k + 1) by lia.
    rewrite repN_succ. cbn [app].
    eapply reach_trans.
    + eapply pb_blk_l; reflexivity.
    + pose proof (IHk w v L (B1 :: R)) as H2.
      rewrite repN_cons_app in H2. rewrite repN_succ. exact H2.
Qed.

Lemma pb_sweepL1_q0 : forall k w v L R,
  Reach (Some (w, v), (repN k B1 ++ L, B1, R, true, A))
        (Some (w, v), (L, B1, repN k B3 ++ R, true, A)).
Proof.
  intros k. induction k using N.peano_ind; intros w v L R.
  - rewrite !repN_0. apply reach_refl.
  - replace (N.succ k) with (k + 1) by lia.
    rewrite repN_succ. cbn [app].
    eapply reach_trans; [eapply pb_blk_l; reflexivity |].
    eapply reach_trans; [eapply pb_blk_r; [intros [_ [_ [H _]]]; discriminate | intros [_ [_ [_ H]]]; discriminate | reflexivity] |].
    cbn [List.hd List.tl].
    eapply reach_trans; [eapply pb_blk_l; reflexivity |].
    pose proof (IHk w v L (B3 :: R)) as H2.
    rewrite repN_cons_app in H2. rewrite repN_succ. exact H2.
Qed.

Lemma pb_sweepR1_0t0 : forall k w v L R,
  Reach (Some (w, v), (L, B0, B3 :: (repN k B1 ++ R), true, A))
        (Some (w, v), (repN k B1 ++ L, B0, B3 :: R, true, A)).
Proof.
  intros k. induction k using N.peano_ind; intros w v L R.
  - rewrite !repN_0. apply reach_refl.
  - replace (N.succ k) with (k + 1) by lia.
    rewrite repN_succ. cbn [app].
    eapply reach_trans; [eapply pb_blk_r; [intros [_ [H _]]; discriminate | intros [_ [H _]]; discriminate | reflexivity] |].
    cbn [List.hd List.tl].
    eapply reach_trans; [eapply pb_blk_r; [intros [H _]; discriminate | intros [H _]; discriminate | reflexivity] |].
    cbn [List.hd List.tl].
    eapply reach_trans; [eapply pb_blk_l; reflexivity |].
    pose proof (IHk w v (B1 :: L) R) as H2.
    rewrite repN_cons_app in H2. exact H2.
Qed.

Lemma pb_sweepL2_2t0 : forall k w v L R,
  Reach (Some (w, v), (repN k B2 ++ L, B2, B1 :: B1 :: R, true, A))
        (Some (w, v), (L, B2, B1 :: B1 :: (repN k B3 ++ R), true, A)).
Proof.
  intros k. induction k using N.peano_ind; intros w v L R.
  - rewrite !repN_0. apply reach_refl.
  - replace (N.succ k) with (k + 1) by lia.
    rewrite repN_succ. cbn [app].
    eapply reach_trans; [eapply pb_blk_r; [intros [H _]; discriminate | intros [H _]; discriminate | reflexivity] |].
    cbn [List.hd List.tl].
    eapply reach_trans; [eapply pb_blk_l; reflexivity |].
    eapply reach_trans; [eapply pb_blk_r; [intros [H _]; discriminate | intros [H _]; discriminate | reflexivity] |].
    cbn [List.hd List.tl].
    eapply reach_trans; [eapply pb_blk_r; [intros [H _]; discriminate | intros [H _]; discriminate | reflexivity] |].
    cbn [List.hd List.tl].
    eapply reach_trans; [eapply pb_blk_l; reflexivity |].
    eapply reach_trans; [eapply pb_blk_l; reflexivity |].
    eapply reach_trans; [eapply pb_blk_l; reflexivity |].
    pose proof (IHk w v L (B3 :: R)) as H2.
    rewrite repN_cons_app in H2. rewrite repN_succ. exact H2.
Qed.

Lemma pb_rule_2f2_00 : forall w v L1 R,
  Reach (Some (w, v), (B0 :: B0 :: L1, B2, R, false, C))
        (Some (w, v), (B0 :: B0 :: B1 :: L1, List.hd B0 R, List.tl R, false, E)).
Proof.
  intros w v L1 R.
  eapply reach_trans; [eapply pb_blk_l; reflexivity |].
  eapply reach_trans; [eapply pb_blk_l; reflexivity |].
  eapply reach_trans; [eapply pb_blk_r; [intros [_ [H _]]; discriminate | intros [_ [H _]]; discriminate | reflexivity] |].
  cbn [List.hd List.tl].
  eapply reach_trans; [eapply pb_blk_r; [intros [H _]; discriminate | intros [H _]; discriminate | reflexivity] |].
  cbn [List.hd List.tl].
  eapply pb_blk_r; [intros [H _]; discriminate | intros [H _]; discriminate | reflexivity].
Qed.

Lemma pb_rule_2f2_1 : forall w v L1 R,
  Reach (Some (w, v), (B1 :: L1, B2, R, false, C))
        (Some (w, v), (B3 :: B3 :: L1, List.hd B0 R, List.tl R, false, C)).
Proof.
  intros w v L1 R.
  eapply reach_trans; [eapply pb_blk_l; reflexivity |].
  eapply reach_trans; [eapply pb_blk_r; [intros [_ [_ [_ H]]]; discriminate | intros [_ [_ [_ H]]]; discriminate | reflexivity] |].
  cbn [List.hd List.tl].
  eapply pb_blk_r; [intros [H _]; discriminate | intros [H _]; discriminate | reflexivity].
Qed.

Lemma pb_rule_2t0_1 : forall w v L R1,
  Reach (Some (w, v), (L, B2, B1 :: R1, true, A))
        (Some (w, v), (B3 :: B3 :: L, List.hd B0 R1, List.tl R1, false, C)).
Proof.
  intros w v L R1.
  eapply reach_trans; [eapply pb_blk_r; [intros [_ [H _]]; discriminate | intros [_ [H _]]; discriminate | reflexivity] |].
  cbn [List.hd List.tl].
  eapply reach_trans; [eapply pb_blk_l; reflexivity |].
  eapply reach_trans; [eapply pb_blk_r; [intros [_ [H _]]; discriminate | intros [_ [H _]]; discriminate | reflexivity] |].
  cbn [List.hd List.tl].
  eapply pb_blk_r; [intros [H _]; discriminate | intros [H _]; discriminate | reflexivity].
Qed.

Lemma pb_rule_3f4_32 : forall r w v L R'',
  Reach (Some (w, v), (L, B3, repN (r + 1) B3 ++ (B2 :: R''), false, E))
        (Some (w, v), (L, B3, B3 :: (repN r B2 ++ (B3 :: R'')), true, D)).
Proof.
  intros r w v L R''.
  rewrite repN_succ. cbn [app].
  eapply reach_trans; [eapply pb_blk_r; [intros [_ [H _]]; discriminate | intros [_ [H _]]; discriminate | reflexivity] |].
  cbn [List.hd List.tl].
  eapply reach_trans; [exact (pb_sweepR3_q2 r w v (B1 :: L) (B2 :: R'')) |].
  cbn [List.hd List.tl]. rewrite repN_succ. cbn [app].
  eapply reach_trans; [eapply pb_blk_l; reflexivity |].
  eapply reach_trans; [exact (pb_sweepL3_q3 r w v (B1 :: L) (B3 :: R'')) |].
  eapply reach_trans; [eapply pb_blk_l; reflexivity |].
  eapply reach_trans; [eapply pb_blk_r; [intros [_ [_ [_ H]]]; discriminate | intros [_ [_ [_ H]]]; discriminate | reflexivity] |].
  cbn [List.hd List.tl].
  eapply pb_blk_l; reflexivity.
Qed.

Lemma pb_rule_0t3_base : forall w v L1 R,
  Reach (Some (w, v), (B0 :: L1, B0, R, true, D))
        (Some (w, v), (B0 :: B1 :: L1, List.hd B0 R, List.tl R, false, F)).
Proof.
  intros w v L1 R.
  eapply reach_trans; [eapply pb_blk_l; reflexivity |].
  eapply reach_trans; [eapply pb_blk_r; [intros [_ [H _]]; discriminate | intros [_ [H _]]; discriminate | reflexivity] |].
  cbn [List.hd List.tl].
  eapply pb_blk_r; [intros [H _]; discriminate | intros [H _]; discriminate | reflexivity].
Qed.

Lemma pb_rule_0t3_32 : forall k r' w v L1 R2',
  Reach (Some (w, v), (B0 :: L1, B0, B3 :: (repN (k + 1) B2 ++ (repN (r' + 2) B3 ++ (B2 :: R2'))), true, D))
        (Some (w, v), (B0 :: B1 :: L1, B0, repN (k + 1) B3 ++ (B2 :: B3 :: (repN r' B2 ++ (B3 :: R2'))), true, D)).
Proof.
  intros k r' w v L1 R2'.
  eapply reach_trans; [exact (pb_rule_0t3_base w v L1 _) |]. cbn [List.hd List.tl].
  eapply reach_trans; [eapply pb_blk_r; [intros [H _]; discriminate | intros [H _]; discriminate | reflexivity] |].
  rewrite repN_succ. cbn [app List.hd List.tl].
  eapply reach_trans; [exact (pb_sweepR2_q4 k w v (B0 :: B0 :: B1 :: L1) (repN (r' + 2) B3 ++ (B2 :: R2'))) |].
  replace (r' + 2) with ((r' + 1) + 1) by lia.
  rewrite (repN_succ (r' + 1) B3). cbn [app List.hd List.tl].
  eapply reach_trans; [exact (pb_rule_3f4_32 r' w v (repN (k + 1) B2 ++ (B0 :: B0 :: B1 :: L1)) R2') |].
  rewrite (repN_succ k B2). cbn [app].
  eapply reach_trans; [eapply pb_blk_l; reflexivity |].
  eapply reach_trans; [exact (pb_sweepL2_q3 k w v (B0 :: B0 :: B1 :: L1) (B2 :: B3 :: (repN r' B2 ++ (B3 :: R2')))) |].
  rewrite (repN_succ k B3). eapply pb_blk_l; reflexivity.
Qed.

Lemma pb_rule_0t3_loop : forall q2 w v L1 R4,
  Reach (Some (w, v), (B0 :: L1, B0, B3 :: B2 :: B3 :: B3 :: (repN (q2 + 1) B2 ++ R4), true, D))
        (Some (w, v), (B0 :: (repN (q2 + 1) B1 ++ L1), B0, B3 :: B2 :: B3 :: B3 :: R4, true, D)).
Proof.
  intros q2. induction q2 using N.peano_ind; intros w v L1 R4.
  - pose proof (pb_rule_0t3_32 0 0 w v L1 R4) as H.
    cbn [N.add] in H. rewrite repN_0, !repN_1 in H.
    replace (repN 2 B3) with [B3; B3] in H by reflexivity.
    cbn [app] in H. rewrite repN_1. exact H.
  - replace (N.succ q2) with (q2 + 1) by lia.
    rewrite (repN_succ (q2 + 1) B2), (repN_succ (q2 + 1) B1). cbn [app].
    pose proof (pb_rule_0t3_32 0 0 w v L1 (repN (q2 + 1) B2 ++ R4)) as H1.
    cbn [N.add] in H1. rewrite repN_0, !repN_1 in H1.
    replace (repN 2 B3) with [B3; B3] in H1 by reflexivity.
    cbn [app] in H1.
    eapply reach_trans; [exact H1 |].
    pose proof (IHq2 w v (B1 :: L1) R4) as H2.
    rewrite repN_cons_app in H2. exact H2.
Qed.

(* ------------------------------------------------------------------ *)
(* Section 4: Helper Soundness Lemmas (sweepL23, goR, goL, ModeA, LC) *)
(* ------------------------------------------------------------------ *)

Lemma pb_incLC_mod : forall M w v,
  M <= w -> v < 2 ^ w ->
  w <= fst (incLC w v) /\ snd (incLC w v) < 2 ^ (fst (incLC w v)) /\
  snd (incLC w v) mod 2 ^ M = (v + 1) mod 2 ^ M.
Proof.
  intros M w v HMw Hv. unfold incLC.
  destruct (N.ltb (v + 1) (2 ^ w)) eqn:Hlt.
  - apply N.ltb_lt in Hlt. cbn [fst snd]. repeat apply conj; [lia | exact Hlt | reflexivity].
  - apply N.ltb_ge in Hlt. cbn [fst snd].
    repeat apply conj; [lia | apply N_pow2_pos |].
    replace (v + 1) with (2 ^ w) by lia.
    rewrite N.Div0.mod_0_l.
    replace (2 ^ w) with (2 ^ (w - M) * 2 ^ M) by (rewrite <- N_pow2_add; f_equal; lia).
    rewrite N.Div0.mod_mul. reflexivity.
Qed.

Lemma pb_sweepL23_sound : forall L cur R d q,
  (cur = B2 \/ cur = B3) ->
  ((d = true /\ q = D) \/ (d = false /\ q = C /\ cur = B2 /\ L <> [])) ->
  forall w v,
    Reach (Some (w, v), (rleToBlks L, cur, rleToBlks R, d, q))
          (Some (w, v), (rleToBlks (fst (fst (sweepL23 L cur R))), snd (fst (sweepL23 L cur R)), rleToBlks (snd (sweepL23 L cur R)), true, D)).
Proof.
  induction L as [|[b m] L' IH]; intros cur R d q Hcur Hdq w v.
  - destruct Hdq as [[-> ->] | [_ [_ [_ Hne]]]]; [apply reach_refl | contradiction].
  - cbn [sweepL23].
    set (c' := if blk_eqb cur B2 then B3 else B2).
    assert (Hblk : blkStep cur d q = Some (false, D, c')).
    { destruct Hdq as [[-> ->] | [-> [-> [-> _]]]].
      - destruct Hcur as [-> | ->]; reflexivity.
      - reflexivity. }
    destruct b.
    + (* B0 *)
      destruct (N.eqb m 0) eqn:Em; cbn [fst snd]; rewrite rleToBlks_cons_head, Em, rlePush1_sound;
      eapply pb_blk_l; exact Hblk.
    + (* B1 *)
      destruct (N.eqb m 0) eqn:Em; cbn [fst snd]; rewrite rleToBlks_cons_head, Em, rlePush1_sound;
      eapply pb_blk_l; exact Hblk.
    + (* B2 *)
      destruct (N.eqb m 0) eqn:Em.
      * eapply reach_trans.
        -- rewrite rleToBlks_cons_head, Em. eapply pb_blk_l; exact Hblk.
        -- rewrite <- rlePush1_sound. apply IH; [left; reflexivity | left; split; reflexivity].
      * apply N.eqb_neq in Em.
        eapply reach_trans.
        -- cbn [rleToBlks]. replace (m + 1) with (m + 1) by lia.
           rewrite repN_succ. cbn [app]. eapply pb_blk_l; exact Hblk.
        -- eapply reach_trans.
           ++ exact (pb_sweepL2_q3 m w v (rleToBlks L') (c' :: rleToBlks R)).
           ++ replace (repN m B3 ++ c' :: rleToBlks R) with (rleToBlks (rlePushM B3 (N.pred m) (rlePush1 c' R)))
                by (rewrite rlePushM_sound, rlePush1_sound; replace (N.pred m + 1) with m by lia; reflexivity).
              apply IH; [left; reflexivity | left; split; reflexivity].
    + (* B3 *)
      destruct (N.eqb m 0) eqn:Em.
      * eapply reach_trans.
        -- rewrite rleToBlks_cons_head, Em. eapply pb_blk_l; exact Hblk.
        -- rewrite <- rlePush1_sound. apply IH; [right; reflexivity | left; split; reflexivity].
      * apply N.eqb_neq in Em.
        eapply reach_trans.
        -- cbn [rleToBlks]. rewrite repN_succ. cbn [app]. eapply pb_blk_l; exact Hblk.
        -- eapply reach_trans.
           ++ exact (pb_sweepL3_q3 m w v (rleToBlks L') (c' :: rleToBlks R)).
           ++ replace (repN m B2 ++ c' :: rleToBlks R) with (rleToBlks (rlePushM B2 (N.pred m) (rlePush1 c' R)))
                by (rewrite rlePushM_sound, rlePush1_sound; replace (N.pred m + 1) with m by lia; reflexivity).
              apply IH; [right; reflexivity | left; split; reflexivity].
Qed.

Lemma pb_liftReach : forall L cur R d q aux L' cur' R' d' q',
  Sim (mkPB L cur R d q aux) ->
  (forall w v, Reach (Some (w, v), (rleToBlks L, cur, rleToBlks R, d, q))
                     (Some (w, v), (rleToBlks L', cur', rleToBlks R', d', q'))) ->
  Sim (mkPB L' cur' R' d' q' aux).
Proof.
  intros L cur R d q aux L' cur' R' d' q' [w [v [Hv [HexT [HexF [Hjs Hr]]]]]] Hstep.
  exists w, v. repeat apply conj; try assumption.
  exact (reach_trans _ _ _ Hr (Hstep w v)).
Qed.

Lemma pb_goR_sound : forall L cur R d q aux b' q' st',
  Sim (mkPB L cur R d q aux) ->
  (forall w v, normEpochStep (Some (w, v), (rleToBlks L, cur, rleToBlks R, d, q)) =
               abzBlockStep (Some (w, v), (rleToBlks L, cur, rleToBlks R, d, q))) ->
  blkStep cur d q = Some (true, q', b') ->
  goR L R b' q' aux = Some (Some st') ->
  Sim st'.
Proof.
  intros L cur R d q aux b' q' st' Hsim Hblk Hs Hgo.
  unfold goR in Hgo. injection Hgo as <-.
  eapply pb_liftReach; [exact Hsim |].
  intros w v. apply reach_step. rewrite Hblk.
  cbn [abzBlockStep]. rewrite Hs, rlePush1_sound.
  destruct (rlePop_sound R) as [H1 H2]. rewrite H1, H2. reflexivity.
Qed.

Lemma pb_goL_sound : forall L cur R d q aux b' q' st',
  Sim (mkPB L cur R d q aux) ->
  (forall w v, normEpochStep (Some (w, v), (rleToBlks L, cur, rleToBlks R, d, q)) =
               abzBlockStep (Some (w, v), (rleToBlks L, cur, rleToBlks R, d, q))) ->
  blkStep cur d q = Some (false, q', b') ->
  goL L R b' q' aux = Some (Some st') ->
  Sim st'.
Proof.
  intros L cur R d q aux b' q' st' [w [v [Hv [HexT [HexF [Hjs Hr]]]]]] Hblk Hs Hgo.
  destruct aux as [ex mw mv js]. cbn [pb_L pb_cur pb_R pb_d pb_q pb_aux a_ex a_mw a_mv a_js] in *.
  destruct L as [|[b0 m0] L']; unfold goL in Hgo; cbn [a_ex a_mw a_mv a_js] in Hgo.
  - destruct (N.eqb mw 0) eqn:Emw; [discriminate |].
    apply N.eqb_neq in Emw. injection Hgo as <-.
    assert (Hw1 : 1 <= w).
    { destruct ex; [destruct (HexT eq_refl) as [-> _]; lia | destruct (HexF eq_refl) as [Hle _]; lia]. }
    assert (Hv2 : v mod 2 = mv mod 2).
    { destruct ex; [destruct (HexT eq_refl) as [_ ->]; reflexivity |].
      destruct (HexF eq_refl) as [_ Hmod].
      eapply N_mod_pow_of_le with (M := mw) (M' := 1) in Hmod; [exact Hmod | lia]. }
    exists (w - 1), (v / 2). cbn [pb_L pb_cur pb_R pb_d pb_q pb_aux a_ex a_mw a_mv a_js].
    repeat apply conj.
    + apply N_div_lt_of_lt_mul; [lia |].
      rewrite <- N_pow2_succ. replace (w - 1 + 1) with w by lia. exact Hv.
    + intros Hex. destruct (HexT Hex) as [-> ->]. split; [lia | rewrite N_div2_eq; reflexivity].
    + intros Hex. destruct (HexF Hex) as [Hle Hmod]. split; [lia |].
      rewrite N_div2_eq.
      replace (N.pred mw) with (mw - 1) by lia.
      replace (v / 2) with (v / 2 ^ 1) by reflexivity.
      replace (mv / 2) with (mv / 2 ^ 1) by reflexivity.
      rewrite <- !N_mod_pow_div_pow. replace (1 + (mw - 1)) with mw by lia.
      rewrite Hmod. reflexivity.
    + exact Hjs.
    + eapply reach_trans; [exact Hr |].
      apply reach_step. rewrite Hblk. cbn [abzBlockStep rleToBlks]. rewrite Hs.
      destruct (N.eqb w 0) eqn:Ew0; [apply N.eqb_eq in Ew0; lia |].
      rewrite realignRLE_sound, repN_1, N_odd_mod, <- Hv2.
      replace (match blkHi b' with S0 => B0 | S1 => B1 end) with (mkBlk S0 (blkHi b'))
        by (destruct (blkHi b'); reflexivity).
      reflexivity.
  - destruct (N.eqb m0 0) eqn:Em0; injection Hgo as <-;
    exists w, v; cbn [pb_L pb_cur pb_R pb_d pb_q pb_aux a_ex a_mw a_mv a_js];
    repeat apply conj; try assumption;
    (eapply reach_trans; [exact Hr | apply reach_step; rewrite Hblk;
     rewrite rleToBlks_cons_head, Em0; cbn [abzBlockStep]; rewrite Hs, rlePush1_sound; reflexivity]).
Qed.

Lemma pb_splitModeA_rep2 : forall k l,
  splitModeA (repN k B2 ++ l) = (fst (fst (splitModeA l)) + k, snd (fst (splitModeA l)) * 2 ^ k, snd (splitModeA l)).
Proof.
  intros k. induction k using N.peano_ind; intros l.
  - rewrite repN_0, N.add_0_r, N.mul_1_r. cbn [app]. destruct (splitModeA l) as [[a b] c]. reflexivity.
  - replace (N.succ k) with (k + 1) by lia.
    rewrite repN_succ. cbn [app splitModeA]. rewrite IHk. cbn [fst snd].
    rewrite N_pow2_succ'. f_equal. f_equal; lia.
Qed.

Lemma pb_splitModeA_rep3 : forall k l,
  splitModeA (repN k B3 ++ l) = (fst (fst (splitModeA l)) + k, snd (fst (splitModeA l)) * 2 ^ k + (2 ^ k - 1), snd (splitModeA l)).
Proof.
  intros k. induction k using N.peano_ind; intros l.
  - rewrite repN_0, N.add_0_r, N.mul_1_r. change (2 ^ 0 - 1) with 0. rewrite N.add_0_r.
    cbn [app]. destruct (splitModeA l) as [[a b] c]. reflexivity.
  - replace (N.succ k) with (k + 1) by lia.
    rewrite repN_succ. cbn [app splitModeA]. rewrite IHk. cbn [fst snd].
    pose proof (N_pow2_ge1 k) as Hpk.
    f_equal. f_equal; [lia | rewrite N_pow2_succ; lia].
Qed.

Lemma pb_splitModeARLE_sound : forall l,
  splitModeA (rleToBlks l) = (fst (fst (splitModeARLE l)), snd (fst (splitModeARLE l)), rleToBlks (snd (splitModeARLE l))).
Proof.
  induction l as [|[b m] rest IH]; cbn [splitModeARLE rleToBlks].
  - reflexivity.
  - destruct b.
    + cbn [fst snd rleToBlks]. rewrite repN_succ. reflexivity.
    + cbn [fst snd rleToBlks]. rewrite repN_succ. reflexivity.
    + rewrite pb_splitModeA_rep2, IH. cbn [fst snd]. rewrite N_shiftl_eq. reflexivity.
    + rewrite pb_splitModeA_rep3, IH. cbn [fst snd]. rewrite !N_shiftl_eq, N.mul_1_l. reflexivity.
Qed.

Lemma pb_encodeModeA_zero : forall len, encodeModeA len 0 = repN len B2.
Proof.
  intros len. induction len using N.peano_ind.
  - rewrite encodeModeA_0, repN_0. reflexivity.
  - replace (N.succ len) with (len + 1) by lia.
    rewrite encodeModeA_succ, repN_succ. change (0 mod 2) with 0. change (0 / 2) with 0.
    cbn [N.eqb]. rewrite IHlen. reflexivity.
Qed.

Lemma pb_encodeModeA_of_ctz : forall k len x,
  k <= len -> k <= ctzFuel len x ->
  encodeModeA len x = repN k B2 ++ encodeModeA (len - k) (x / 2 ^ k).
Proof.
  intros k. induction k using N.peano_ind; intros len x HkL Hkc.
  - rewrite repN_0, N.sub_0_r. change (2 ^ 0) with 1. rewrite N.div_1_r. reflexivity.
  - replace (N.succ k) with (k + 1) in * by lia.
    assert (HL1 : len = (len - 1) + 1) by lia.
    rewrite HL1 in Hkc |- *. rewrite ctzFuel_succ in Hkc.
    destruct (N.eqb (x mod 2) 0) eqn:Hmod; [| lia].
    apply N.eqb_eq in Hmod.
    rewrite encodeModeA_succ, repN_succ. rewrite Hmod. cbn [N.eqb app]. f_equal.
    rewrite IHk with (len := len - 1) (x := x / 2) by lia.
    replace (len - 1 + 1 - (k + 1)) with (len - 1 - k) by lia.
    rewrite N.Div0.div_div, <- N_pow2_succ. reflexivity.
Qed.

Lemma pb_encodeModeA_of_cto : forall k len x,
  k <= len -> k <= ctzFuel len (x + 1) ->
  encodeModeA len x = repN k B3 ++ encodeModeA (len - k) (x / 2 ^ k).
Proof.
  intros k. induction k using N.peano_ind; intros len x HkL Hkc.
  - rewrite repN_0, N.sub_0_r. change (2 ^ 0) with 1. rewrite N.div_1_r. reflexivity.
  - replace (N.succ k) with (k + 1) in * by lia.
    assert (HL1 : len = (len - 1) + 1) by lia.
    rewrite HL1 in Hkc |- *. rewrite ctzFuel_succ in Hkc.
    destruct (N.eqb ((x + 1) mod 2) 0) eqn:Hmod1; [| lia].
    apply N.eqb_eq in Hmod1.
    assert (Hxmod : x mod 2 = 1).
    { destruct (N_mod2_cases x) as [H0|H1]; [| exact H1].
      rewrite N.Div0.add_mod, H0 in Hmod1. discriminate. }
    assert (Hdiv1 : (x + 1) / 2 = x / 2 + 1).
    { pose proof (N.div_mod x 2 ltac:(lia)) as Hdm. rewrite Hxmod in Hdm.
      replace (x + 1) with (2 * (x / 2 + 1)) by lia.
      rewrite N_mul_div_cancel_l by lia. reflexivity. }
    rewrite Hdiv1 in Hkc.
    rewrite encodeModeA_succ, repN_succ, Hxmod. cbn [N.eqb app]. f_equal.
    rewrite IHk with (len := len - 1) (x := x / 2) by lia.
    replace (len - 1 + 1 - (k + 1)) with (len - 1 - k) by lia.
    rewrite N.Div0.div_div, <- N_pow2_succ. reflexivity.
Qed.

Lemma pb_encodeModeARLEF_sound : forall f rest len x,
  len <= N.of_nat f -> len <= 400 ->
  rleToBlks (encodeModeARLEF f rest len x) = encodeModeA len x ++ rleToBlks rest.
Proof.
  induction f as [|f' IH]; intros rest len x HLf HL400.
  - assert (HL0 : len = 0) by lia. subst len. reflexivity.
  - cbn [encodeModeARLEF].
    destruct (N.eqb len 0) eqn:HL0.
    + apply N.eqb_eq in HL0. subst len. reflexivity.
    + apply N.eqb_neq in HL0.
      destruct (N.eqb x 0) eqn:Hx0.
      * apply N.eqb_eq in Hx0. subst x.
        rewrite rlePushM_sound, pb_encodeModeA_zero.
        replace (len - 1 + 1) with len by lia. reflexivity.
      * apply N.eqb_neq in Hx0.
        rewrite rlePushM_sound, N_shiftr_eq.
        destruct (N.odd x) eqn:Hodd.
        -- rewrite N_odd_mod in Hodd. apply N.eqb_eq in Hodd.
           rewrite minN_ctz512 by lia.
           set (k := ctzFuel len (x + 1)).
           assert (Hk_pos : 1 <= k).
           { unfold k. replace len with ((len - 1) + 1) by lia.
             rewrite ctzFuel_succ.
             assert (H0 : (x + 1) mod 2 = 0) by (rewrite N.Div0.add_mod, Hodd; reflexivity).
             rewrite H0. cbn [N.eqb]. lia. }
           assert (Hk_le : k <= len) by (unfold k; apply ctzFuel_le).
           rewrite IH by lia.
           rewrite app_assoc. replace (k - 1 + 1) with k by lia.
           rewrite <- pb_encodeModeA_of_cto by (unfold k; lia). reflexivity.
        -- rewrite N_odd_mod in Hodd. apply N.eqb_neq in Hodd.
           assert (Hev : x mod 2 = 0) by (destruct (N_mod2_cases x); [assumption | contradiction]).
           rewrite minN_ctz512 by lia.
           set (k := ctzFuel len x).
           assert (Hk_pos : 1 <= k).
           { unfold k. replace len with ((len - 1) + 1) by lia.
             rewrite ctzFuel_succ, Hev. cbn [N.eqb]. lia. }
           assert (Hk_le : k <= len) by (unfold k; apply ctzFuel_le).
           rewrite IH by lia.
           rewrite app_assoc. replace (k - 1 + 1) with k by lia.
           rewrite <- pb_encodeModeA_of_ctz by (unfold k; lia). reflexivity.
Qed.

Lemma pb_stepANone_sound : forall len x, stepANone len x = true -> stepA len x = None.
Proof.
  intros len x H. unfold stepANone in H.
  destruct (N.leb len 511) eqn:HL; [| discriminate].
  apply N.leb_le in HL.
  rewrite N_shiftl_eq, N.mul_1_l, stepAFastK_eq_stepA in H by exact HL.
  destruct (stepA len x); [discriminate | reflexivity].
Qed.

Lemma pb_advanceLCAux_mod : forall fuel M w v b,
  M <= w -> v < 2 ^ w -> v + b < 2 ^ (w + fuel) ->
  w <= fst (advanceLCAux (fuel + 1) w v b) /\
  snd (advanceLCAux (fuel + 1) w v b) < 2 ^ (fst (advanceLCAux (fuel + 1) w v b)) /\
  snd (advanceLCAux (fuel + 1) w v b) mod 2 ^ M = (v + b) mod 2 ^ M.
Proof.
  intros fuel. induction fuel using N.peano_ind; intros M w v b HMw Hv Hlt.
  - rewrite N.add_0_r in Hlt. rewrite advanceLCAux_succ.
    destruct (N.eqb b 0) eqn:Hb0.
    + apply N.eqb_eq in Hb0. subst b. cbn [fst snd]. rewrite N.add_0_r. repeat apply conj; [lia | exact Hv | reflexivity].
    + rewrite (proj2 (N.ltb_lt _ _) Hlt). cbn [fst snd]. repeat apply conj; [lia | exact Hlt | reflexivity].
  - replace (N.succ fuel) with (fuel + 1) in * by lia.
    rewrite advanceLCAux_succ.
    destruct (N.eqb b 0) eqn:Hb0.
    + apply N.eqb_eq in Hb0. subst b. cbn [fst snd]. rewrite N.add_0_r. repeat apply conj; [lia | exact Hv | reflexivity].
    + destruct (N.ltb (v + b) (2 ^ w)) eqn:Hvb.
      * apply N.ltb_lt in Hvb. cbn [fst snd]. repeat apply conj; [lia | exact Hvb | reflexivity].
      * apply N.ltb_ge in Hvb.
        assert (Hsub : 0 + (b - (2 ^ w - v)) < 2 ^ ((w + 1) + fuel)).
        { replace ((w + 1) + fuel) with (w + (fuel + 1)) by lia. pose proof (N_pow2_ge1 w). lia. }
        destruct (IHfuel M (w + 1) 0 (b - (2 ^ w - v)) ltac:(lia) (N_pow2_pos _) Hsub) as [Hw1 [Hv1 Hm1]].
        repeat apply conj; [lia | exact Hv1 |].
        rewrite Hm1, N.add_0_l.
        replace (v + b) with ((b - (2 ^ w - v)) + 2 ^ (w - M) * 2 ^ M)
          by (rewrite <- N_pow2_add; replace (w - M + M) with w by lia; lia).
        rewrite N_add_mul_mod_r by (apply N_pow2_neq0). reflexivity.
Qed.

Lemma pb_advanceLCAux_eq : forall f1 f2 w v b,
  v < 2 ^ w -> v + b < 2 ^ (w + f1) -> v + b < 2 ^ (w + f2) ->
  advanceLCAux (f1 + 1) w v b = advanceLCAux (f2 + 1) w v b.
Proof.
  intros f1. induction f1 using N.peano_ind; intros f2 w v b Hv H1 H2.
  - rewrite N.add_0_r in H1. rewrite (advanceLCAux_succ 0), (advanceLCAux_succ f2).
    destruct (N.eqb b 0); [reflexivity |].
    rewrite (proj2 (N.ltb_lt _ _) H1). reflexivity.
  - replace (N.succ f1) with (f1 + 1) in * by lia.
    destruct (N.eq_dec f2 0) as [-> | Hf2].
    + rewrite N.add_0_r in H2. rewrite (advanceLCAux_succ (f1 + 1)), (advanceLCAux_succ 0).
      destruct (N.eqb b 0); [reflexivity |].
      rewrite (proj2 (N.ltb_lt _ _) H2). reflexivity.
    + replace f2 with ((f2 - 1) + 1) in H2 |- * by lia.
      rewrite (advanceLCAux_succ (f1 + 1)), (advanceLCAux_succ (f2 - 1 + 1)).
      destruct (N.eqb b 0); [reflexivity |].
      destruct (N.ltb (v + b) (2 ^ w)) eqn:Hvb; [reflexivity |].
      apply N.ltb_ge in Hvb.
      apply IHf1; [apply N_pow2_pos | |].
      * replace ((w + 1) + f1) with (w + (f1 + 1)) by lia. lia.
      * replace ((w + 1) + (f2 - 1)) with (w + (f2 - 1 + 1)) by lia. lia.
Qed.

Lemma pb_advanceLCFF_eq_aux : forall f w v b,
  v < 2 ^ w -> advanceLCFF f w v b = advanceLCAux (N.of_nat f) w v b.
Proof.
  induction f as [|f' IH]; intros w v b Hv.
  - reflexivity.
  - cbn [advanceLCFF]. replace (N.of_nat (S f')) with (N.of_nat f' + 1) by lia.
    rewrite advanceLCAux_succ, N_shiftl_eq, N.mul_1_l.
    destruct (N.eqb b 0); [reflexivity |].
    destruct (N.ltb (v + b) (2 ^ w)) eqn:Hvb; [reflexivity |].
    apply N.ltb_ge in Hvb.
    replace (v + b - 2 ^ w) with (b - (2 ^ w - v)) by lia.
    apply IH. apply N_pow2_pos.
Qed.

Lemma pb_pow_add_le_pow : forall w k, 1 <= w -> 1 <= k -> 2 ^ w + 2 ^ k <= 2 ^ (w + k).
Proof.
  intros w k Hw Hk.
  assert (H1 : 2 <= 2 ^ w) by (change 2 with (2 ^ 1); apply N_pow2_le_mono; exact Hw).
  assert (H2 : 2 <= 2 ^ k) by (change 2 with (2 ^ 1); apply N_pow2_le_mono; exact Hk).
  rewrite N_pow2_add. nia.
Qed.

Lemma pb_advanceLC_lt_pow : forall w v b,
  v < 2 ^ w -> v + b < 2 ^ (w + (N.log2 b + 1)).
Proof.
  intros w v b Hv.
  pose proof (N_lt_pow2_log2_succ b) as Hb.
  destruct (N.eq_dec w 0) as [-> | Hw].
  - change (2 ^ 0) with 1 in Hv. replace v with 0 by lia. rewrite !N.add_0_l. exact Hb.
  - pose proof (pb_pow_add_le_pow w (N.log2 b + 1) ltac:(lia) ltac:(lia)). lia.
Qed.

Lemma pb_advanceLC_mod : forall M w v b,
  M <= w -> v < 2 ^ w ->
  w <= fst (advanceLC w v b) /\
  snd (advanceLC w v b) < 2 ^ (fst (advanceLC w v b)) /\
  snd (advanceLC w v b) mod 2 ^ M = (v + b) mod 2 ^ M.
Proof.
  intros M w v b HMw Hv. unfold advanceLC.
  replace (N.log2 b + 2) with ((N.log2 b + 1) + 1) by lia.
  apply pb_advanceLCAux_mod; [exact HMw | exact Hv | apply pb_advanceLC_lt_pow; exact Hv].
Qed.

Lemma pb_advanceLCFF_ge_150 : forall f w v b,
  150 <= N.of_nat f -> v < 2 ^ w -> b < 2 ^ 140 ->
  advanceLCFF f w v b = advanceLC w v b.
Proof.
  intros f w v b Hf Hv Hb.
  rewrite pb_advanceLCFF_eq_aux by exact Hv. unfold advanceLC.
  replace (N.of_nat f) with ((N.of_nat f - 1) + 1) by lia.
  replace (N.log2 b + 2) with ((N.log2 b + 1) + 1) by lia.
  apply pb_advanceLCAux_eq; [exact Hv | | apply pb_advanceLC_lt_pow; exact Hv].
  destruct (N.eq_dec w 0) as [-> | Hw].
  - change (2 ^ 0) with 1 in Hv. replace v with 0 by lia. rewrite !N.add_0_l.
    pose proof (N_pow2_le_mono 140 (N.of_nat f - 1) ltac:(lia)). lia.
  - pose proof (pb_pow_add_le_pow w 140 ltac:(lia) ltac:(lia)).
    pose proof (N_pow2_le_mono (w + 140) (w + (N.of_nat f - 1)) ltac:(lia)). lia.
Qed.

Lemma pb_decodeModeA_split : forall R len x,
  decodeModeA R = Some (len, x) -> splitModeA R = (len, x, []).
Proof.
  induction R as [|b bs IH]; intros len x H; cbn [decodeModeA] in H.
  - injection H as <- <-. reflexivity.
  - destruct b; try discriminate;
    destruct (decodeModeA bs) as [[l' x']|] eqn:Hd; try discriminate;
    cbn [opt_map] in H; injection H as <- <-;
    cbn [splitModeA]; rewrite (IH l' x' eq_refl); reflexivity.
Qed.

Lemma pb_iterModeAFuel_none : forall f len x,
  stepA len x = None -> iterModeAFuel f len x = (x, 0).
Proof.
  intros f len x Hs.
  destruct (N.eq_dec f 0) as [-> | Hf]; [reflexivity |].
  replace f with ((f - 1) + 1) by lia.
  rewrite iterModeAFuel_succ, Hs. reflexivity.
Qed.

Lemma pb_normEpochStep_modeA_none : forall w v R,
  (forall R2, R <> B2 :: B3 :: R2) ->
  stepA (fst (fst (splitModeA R))) (snd (fst (splitModeA R))) = None ->
  normEpochStep (Some (w, v), ([], B1, R, false, E)) = abzBlockStep (Some (w, v), ([], B1, R, false, E)).
Proof.
  intros w v R Hno23 Hs.
  assert (Hfin : forall R',
    stepA (fst (fst (splitModeA R'))) (snd (fst (splitModeA R'))) = None ->
    (let p := splitModeA R' in
     let r := iterModeA (fst (fst p)) (snd (fst p)) in
     if N.ltb 0 (snd r) then
       Some (Some (advanceLC w v (snd r)), ([], B1, encodeModeA (fst (fst p)) (fst r) ++ snd p, false, E))
     else abzStep (Some (w, v), ([], B1, R', false, E))) =
    abzBlockStep (Some (w, v), ([], B1, R', false, E))).
  { intros R' Hs'. cbn zeta.
    unfold iterModeA. rewrite pb_iterModeAFuel_none by exact Hs'. cbn [snd N.ltb].
    cbn [abzStep]. destruct (decodeModeA R') as [[l' x']|] eqn:Hd; [| reflexivity].
    pose proof (pb_decodeModeA_split R' l' x' Hd) as Hsp.
    rewrite Hsp in Hs'. cbn [fst snd] in Hs'. rewrite Hs'. reflexivity. }
  destruct R as [|a tl]; [exact (Hfin [] Hs) |].
  destruct a; try exact (Hfin _ Hs).
  destruct tl as [|b tl2]; [exact (Hfin _ Hs) |].
  destruct b; try exact (Hfin _ Hs).
  exfalso. exact (Hno23 tl2 eq_refl).
Qed.

Lemma pb_normEpochStep_23_other : forall w v b R2,
  b <> B1 ->
  normEpochStep (Some (w, v), ([], B1, B2 :: B3 :: b :: R2, false, E)) =
  Some (Some (w + 1, 2 * v), ([], B1, realignOdd S1 (b :: R2), false, E)).
Proof.
  intros w v b R2 Hb. destruct b; try reflexivity. contradiction.
Qed.

Lemma pb_normEpochStep_modeA_pos : forall w v R,
  (forall R2, R <> B2 :: B3 :: R2) ->
  0 < snd (iterModeA (fst (fst (splitModeA R))) (snd (fst (splitModeA R)))) ->
  normEpochStep (Some (w, v), ([], B1, R, false, E)) =
  Some (Some (advanceLC w v (snd (iterModeA (fst (fst (splitModeA R))) (snd (fst (splitModeA R)))))),
        ([], B1, encodeModeA (fst (fst (splitModeA R))) (fst (iterModeA (fst (fst (splitModeA R))) (snd (fst (splitModeA R))))) ++ snd (splitModeA R), false, E)).
Proof.
  intros w v R Hno23 Hpos.
  assert (Hposb : N.ltb 0 (snd (iterModeA (fst (fst (splitModeA R))) (snd (fst (splitModeA R))))) = true)
    by (apply N.ltb_lt; exact Hpos).
  destruct R as [|a tl]; [cbn [normEpochStep]; rewrite Hposb; reflexivity |].
  destruct a; try (cbn [normEpochStep]; rewrite Hposb; reflexivity).
  destruct tl as [|b tl2]; [cbn [normEpochStep]; rewrite Hposb; reflexivity |].
  destruct b; try (cbn [normEpochStep]; rewrite Hposb; reflexivity).
  exfalso. exact (Hno23 tl2 eq_refl).
Qed.

(* ------------------------------------------------------------------ *)
(* Section 5: Per-Branch Soundness of stepRLE                         *)
(* ------------------------------------------------------------------ *)

Lemma N_land_shiftl1_sub1 : forall x k, N.land x (N.shiftl 1 k - 1) = x mod 2 ^ k.
Proof. intros x k. rewrite N_shiftl_eq, N.mul_1_l, N_land_pow2_sub1. reflexivity. Qed.

Lemma pb_stepRLE_sound : forall fEnc fAdv st st',
  400 <= N.of_nat fEnc -> 150 <= N.of_nat fAdv ->
  Sim st -> stepRLE fEnc fAdv st = Some (Some st') -> Sim st'.
Proof.
  intros fEnc fAdv [L cur R d q aux] st' HfEnc HfAdv Hsim Hstep.
  assert (Hb_cur : forall w v ll c rr dd qq, c <> B1 ->
    normEpochStep (Some (w, v), (ll, c, rr, dd, qq)) = abzBlockStep (Some (w, v), (ll, c, rr, dd, qq)))
    by (intros ? ? ? ? ? ? ? Hne; apply normEpochStep_block; intros [_ [Hc _]]; exact (Hne Hc)).
  assert (Hb_1f : forall w v ll rr qq, qq <> E ->
    normEpochStep (Some (w, v), (ll, B1, rr, false, qq)) = abzBlockStep (Some (w, v), (ll, B1, rr, false, qq)))
    by (intros ? ? ? ? ? Hne; apply normEpochStep_block; [intros [_ [_ [_ Hq]]]; exact (Hne Hq) | intros [_ [_ [Hd _]]]; discriminate]).
  assert (Hb_1t : forall w v ll rr qq, qq <> A ->
    normEpochStep (Some (w, v), (ll, B1, rr, true, qq)) = abzBlockStep (Some (w, v), (ll, B1, rr, true, qq)))
    by (intros ? ? ? ? ? Hne; apply normEpochStep_block; [intros [_ [_ [Hd _]]]; discriminate | intros [_ [_ [_ Hq]]]; exact (Hne Hq)]).
  destruct d, cur, q;
    cbn [stepRLE pb_L pb_cur pb_R pb_d pb_q pb_aux] in Hstep;
    (* Handle all simple goR / goL / None / Some None cases automatically *)
    try discriminate;
    try (eapply pb_goR_sound; [exact Hsim | intros w v; apply Hb_cur; discriminate | reflexivity | exact Hstep]);
    try (eapply pb_goL_sound; [exact Hsim | intros w v; apply Hb_cur; discriminate | reflexivity | exact Hstep]);
    try (eapply pb_goR_sound; [exact Hsim | intros w v; apply Hb_1f; discriminate | reflexivity | exact Hstep]);
    try (eapply pb_goL_sound; [exact Hsim | intros w v; apply Hb_1f; discriminate | reflexivity | exact Hstep]);
    try (eapply pb_goR_sound; [exact Hsim | intros w v; apply Hb_1t; discriminate | reflexivity | exact Hstep]);
    try (eapply pb_goL_sound; [exact Hsim | intros w v; apply Hb_1t; discriminate | reflexivity | exact Hstep]).

  - (* true, B0, A *)
    assert (Hdft : goR L R B1 B aux = Some (Some st') -> Sim st')
      by (intro H; eapply pb_goR_sound; [exact Hsim | intros; apply Hb_cur; discriminate | reflexivity | exact H]).
    destruct R as [|[b0 mr0] R1]; [exact (Hdft Hstep) |].
    destruct b0; try exact (Hdft Hstep).
    destruct R1 as [|[b1 mr1] R2]; [exact (Hdft Hstep) |].
    destruct b1; try exact (Hdft Hstep).
    destruct (N.eqb mr0 0) eqn:Em0; [| exact (Hdft Hstep)].
    apply N.eqb_eq in Em0. subst mr0. injection Hstep as <-.
    eapply pb_liftReach; [exact Hsim |].
    intros w v. cbn [rleToBlks]. rewrite repN_1, rlePushM_sound, rlePush1_sound.
    exact (pb_sweepR1_0t0 (mr1 + 1) w v (rleToBlks L) (rleToBlks R2)).

  - (* true, B0, D *)
    assert (HgoL : goL L R B2 A aux = Some (Some st') -> Sim st')
      by (intro H; eapply pb_goL_sound; [exact Hsim | intros; apply Hb_cur; discriminate | reflexivity | exact H]).
    destruct L as [|[b0 m0] L']; [exact (HgoL Hstep) |].
    destruct b0; try exact (HgoL Hstep).
    set (l1 := if N.eqb m0 0 then L' else (B0, N.pred m0) :: L') in *.
    assert (HL_eq : rleToBlks ((B0, m0) :: L') = B0 :: rleToBlks l1)
      by (unfold l1; apply rleToBlks_cons_head).
    assert (Hdft : (let p := rlePop R in Some (Some (mkPB (rlePush1 B0 (rlePush1 B1 l1)) (fst p) (snd p) false F aux))) = Some (Some st') -> Sim st').
    { intro H. injection H as <-. eapply pb_liftReach; [exact Hsim |].
      intros w v. rewrite HL_eq, !rlePush1_sound. destruct (rlePop_sound R) as [H1 H2]. rewrite H1, H2.
      exact (pb_rule_0t3_base w v (rleToBlks l1) (rleToBlks R)). }
    destruct R as [|[rb0 mr0] r1]; [exact (Hdft Hstep) |].
    destruct rb0; try exact (Hdft Hstep).
    destruct (N.eqb mr0 0) eqn:Emr0.
    + apply N.eqb_eq in Emr0. subst mr0.
      assert (Hfb1 : (let p := rlePop r1 in Some (Some (mkPB (rlePushM B0 1 (rlePush1 B1 l1)) (fst p) (snd p) false E aux))) = Some (Some st') -> Sim st').
      { intro H. injection H as <-. eapply pb_liftReach; [exact Hsim |].
        intros w v. rewrite HL_eq, rlePushM_sound, rlePush1_sound.
        cbn [rleToBlks]. rewrite repN_1. change (repN (1 + 1) B0) with [B0; B0]. cbn [app].
        destruct (rlePop_sound r1) as [H1 H2]. rewrite H1, H2.
        eapply reach_trans; [exact (pb_rule_0t3_base w v (rleToBlks l1) (B3 :: rleToBlks r1)) |].
        cbn [List.hd List.tl]. eapply pb_blk_r; [intros [H0 _]; discriminate | intros [H0 _]; discriminate | reflexivity]. }
      destruct r1 as [|[rb1 mr1] r2]; [exact (Hfb1 Hstep) |].
      destruct rb1; try exact (Hfb1 Hstep).
      assert (Hcase2 : (let p := rlePop r2 in Some (Some (mkPB (rlePushM B2 mr1 (rlePushM B0 1 (rlePush1 B1 l1))) (fst p) (snd p) false E aux))) = Some (Some st') -> Sim st').
      { intro H. injection H as <-. eapply pb_liftReach; [exact Hsim |].
        intros w v. rewrite HL_eq, !rlePushM_sound, rlePush1_sound.
        cbn [rleToBlks]. rewrite repN_1. change (repN (1 + 1) B0) with [B0; B0]. cbn [app].
        destruct (rlePop_sound r2) as [H1 H2]. rewrite H1, H2.
        eapply reach_trans; [exact (pb_rule_0t3_base w v (rleToBlks l1) _) |].
        cbn [List.hd List.tl].
        eapply reach_trans; [eapply pb_blk_r; [intros [H0 _]; discriminate | intros [H0 _]; discriminate | reflexivity] |].
        rewrite (repN_succ mr1 B2) at 1 2. cbn [app List.hd List.tl].
        exact (pb_sweepR2_q4 mr1 w v (B0 :: B0 :: B1 :: rleToBlks l1) (rleToBlks r2)). }
      destruct r2 as [|[rb2 mr2] r3]; [exact (Hcase2 Hstep) |].
      destruct rb2; try exact (Hcase2 Hstep).
      destruct r3 as [|[rb3 mr3] r4]; [exact (Hcase2 Hstep) |].
      destruct rb3; try exact (Hcase2 Hstep).
      destruct (N.eqb mr2 0) eqn:Emr2; [exact (Hcase2 Hstep) |].
      apply N.eqb_neq in Emr2.
      set (r' := N.pred mr2) in *.
      assert (Hmr2 : mr2 + 1 = r' + 2) by (unfold r'; lia).
      destruct (N.eqb mr1 0 && N.eqb r' 0)%bool eqn:Hlp.
      * apply andb_true_iff in Hlp. destruct Hlp as [Hmr1 Hr'].
        apply N.eqb_eq in Hmr1, Hr'. subst mr1.
        injection Hstep as <-. eapply pb_liftReach; [exact Hsim |].
        intros w v. rewrite HL_eq, rlePush1_sound, rlePushM_sound.
        cbn [rleToBlks]. rewrite Hmr2, Hr'. cbn [N.add].
        rewrite !repN_1, rlePushM_sound.
        change (repN 2 B3) with [B3; B3]. change (repN (1 + 1) B3) with [B3; B3]. cbn [app].
        exact (pb_rule_0t3_loop mr3 w v (rleToBlks l1) (rleToBlks r4)).
      * injection Hstep as <-. eapply pb_liftReach; [exact Hsim |].
        intros w v. rewrite HL_eq, !rlePush1_sound, rlePushM_sound, !rlePush1_sound.
        set (r2' := if N.eqb mr3 0 then r4 else (B2, N.pred mr3) :: r4).
        assert (Hr3_eq : rleToBlks ((B2, mr3) :: r4) = B2 :: rleToBlks r2')
          by (unfold r2'; apply rleToBlks_cons_head).
        assert (Hr4'_eq : rleToBlks (if N.eqb r' 0 then rlePush1 B3 r2' else rlePushM B2 (N.pred r') (rlePush1 B3 r2')) =
                          repN r' B2 ++ B3 :: rleToBlks r2').
        { destruct (N.eqb r' 0) eqn:Er'.
          - apply N.eqb_eq in Er'. rewrite Er', rlePush1_sound, repN_0. reflexivity.
          - apply N.eqb_neq in Er'. rewrite rlePushM_sound, rlePush1_sound.
            replace (N.pred r' + 1) with r' by lia. reflexivity. }
        rewrite Hr4'_eq.
        cbn [rleToBlks]. rewrite repN_1, Hmr2.
        replace (repN (mr3 + 1) B2 ++ rleToBlks r4) with (B2 :: rleToBlks r2') by exact (eq_sym Hr3_eq).
        exact (pb_rule_0t3_32 mr1 r' w v (rleToBlks l1) (rleToBlks r2')).
    + apply N.eqb_neq in Emr0. injection Hstep as <-.
      eapply pb_liftReach; [exact Hsim |].
      intros w v. rewrite HL_eq. cbn [rleToBlks].
      set (p0 := N.pred mr0).
      assert (Hp0_eq : mr0 + 1 = (p0 + 1) + 1) by (unfold p0; lia).
      rewrite Hp0_eq, repN_succ. cbn [app].
      destruct (rlePop_sound r1) as [H1 H2]. rewrite H1, H2.
      assert (HL3_eq : rleToBlks (if N.eqb p0 0 then rlePush1 B1 (rlePushM B0 1 (rlePush1 B1 l1))
                                  else rlePushM B3 (N.pred p0) (rlePush1 B1 (rlePushM B0 1 (rlePush1 B1 l1)))) =
                       repN p0 B3 ++ B1 :: B0 :: B0 :: B1 :: rleToBlks l1).
      { destruct (N.eqb p0 0) eqn:Ep0.
        - apply N.eqb_eq in Ep0. rewrite Ep0, rlePush1_sound, rlePushM_sound, rlePush1_sound, repN_0.
          change (repN (1 + 1) B0) with [B0; B0]. reflexivity.
        - apply N.eqb_neq in Ep0. rewrite rlePushM_sound, rlePush1_sound, rlePushM_sound, rlePush1_sound.
          replace (N.pred p0 + 1) with p0 by lia. change (repN (1 + 1) B0) with [B0; B0]. reflexivity. }
      rewrite HL3_eq.
      eapply reach_trans; [exact (pb_rule_0t3_base w v (rleToBlks l1) _) |]. cbn [List.hd List.tl].
      eapply reach_trans; [eapply pb_blk_r; [intros [H _]; discriminate | intros [H _]; discriminate | reflexivity] |].
      rewrite repN_succ. cbn [app List.hd List.tl].
      destruct (N.eq_dec p0 0) as [Hp0_0 | Hp0].
      * rewrite Hp0_0, !repN_0. cbn [app].
        eapply pb_blk_r; [intros [H _]; discriminate | intros [H _]; discriminate | reflexivity].
      * eapply reach_trans; [eapply pb_blk_r; [intros [H _]; discriminate | intros [H _]; discriminate | reflexivity] |].
        replace p0 with ((p0 - 1) + 1) by lia. rewrite (repN_succ (p0 - 1) B3) at 1 2. cbn [app List.hd List.tl].
        exact (pb_sweepR3_q2 (p0 - 1) w v (B1 :: B0 :: B0 :: B1 :: rleToBlks l1) (rleToBlks r1)).

  - (* true, B1, A *)
    destruct L as [|[b0 m0] L'].
    + destruct aux as [ex mw mv js].
      destruct Hsim as [w [v [Hv [HexT [HexF [Hjs Hr]]]]]].
      cbn [pb_L pb_cur pb_R pb_d pb_q pb_aux a_ex a_mw a_mv a_js] in *.
      destruct ex.
      * destruct (HexT eq_refl) as [Hw_eq Hv_eq].
        destruct (N.ltb (mv + 1) (N.shiftl 1 mw)) eqn:Hlt; injection Hstep as <-;
        rewrite N_shiftl_eq, N.mul_1_l, <- Hw_eq, <- Hv_eq in Hlt.
        -- apply N.ltb_lt in Hlt.
           exists w, (v + 1). cbn [pb_L pb_cur pb_R pb_d pb_q pb_aux a_ex a_mw a_mv a_js].
           repeat apply conj; [exact Hlt | intros _; split; [exact Hw_eq | lia] | intros H; discriminate | exact Hjs |].
           eapply reach_trans; [exact Hr | apply reach_step; cbn [rleToBlks normEpochStep abzStep]; unfold incLC; rewrite (proj2 (N.ltb_lt _ _) Hlt); reflexivity].
        -- apply N.ltb_ge in Hlt.
           exists (w + 1), 0. cbn [pb_L pb_cur pb_R pb_d pb_q pb_aux a_ex a_mw a_mv a_js].
           repeat apply conj; [apply N_pow2_pos | intros _; split; [lia | reflexivity] | intros H; discriminate | exact Hjs |].
           eapply reach_trans; [exact Hr | apply reach_step; cbn [rleToBlks normEpochStep abzStep]; unfold incLC;
             destruct (N.ltb (v + 1) (2 ^ w)) eqn:E; [apply N.ltb_lt in E; lia | reflexivity]].
      * injection Hstep as <-.
        destruct (HexF eq_refl) as [Hle Hmod].
        destruct (pb_incLC_mod mw w v Hle Hv) as [Hw1 [Hv1 Hmod1]].
        exists (fst (incLC w v)), (snd (incLC w v)).
        cbn [pb_L pb_cur pb_R pb_d pb_q pb_aux a_ex a_mw a_mv a_js].
        repeat apply conj; [exact Hv1 | intros H; discriminate | | exact Hjs |].
        -- intros _. split; [lia |].
           transitivity (((mv + 1) mod 2 ^ mw) mod 2 ^ mw).
           ++ rewrite Hmod1, N.Div0.mod_mod, N.Div0.add_mod, Hmod, <- N.Div0.add_mod. reflexivity.
           ++ f_equal. symmetry. apply N_land_shiftl1_sub1.
        -- eapply reach_trans; [exact Hr | apply reach_step; cbn [rleToBlks normEpochStep abzStep]; destruct (incLC w v); reflexivity].
    + destruct b0;
        try (eapply pb_goL_sound; [exact Hsim | intros; apply normEpochStep_block; [intros [H _]; cbn [rleToBlks] in H; rewrite repN_succ in H; discriminate | intros [H _]; cbn [rleToBlks] in H; rewrite repN_succ in H; discriminate] | reflexivity | exact Hstep]).
      injection Hstep as <-. eapply pb_liftReach; [exact Hsim |].
      intros w v. cbn [rleToBlks]. rewrite rlePushM_sound.
      exact (pb_sweepL1_q0 (m0 + 1) w v (rleToBlks L') (rleToBlks R)).

  - (* true, B1, D *)
    assert (Hdft : goR L R B3 C aux = Some (Some st') -> Sim st')
      by (intro H; eapply pb_goR_sound; [exact Hsim | intros; apply Hb_1t; discriminate | reflexivity | exact H]).
    destruct R as [|[rb0 mr0] R']; [exact (Hdft Hstep) |].
    destruct rb0; try exact (Hdft Hstep).
    + (* B2 *)
      injection Hstep as <-. eapply pb_liftReach; [exact Hsim |].
      intros w v.
      set (r1 := if N.eqb mr0 0 then R' else (B2, N.pred mr0) :: R').
      rewrite (rleToBlks_cons_head B2 mr0 R').
      eapply reach_trans; [eapply pb_blk_r; [intros [_ [_ [H _]]]; discriminate | intros [_ [_ [_ H]]]; discriminate | reflexivity] |].
      cbn [List.hd List.tl].
      eapply reach_trans; [eapply pb_blk_l; reflexivity |].
      rewrite <- rlePush1_sound.
      exact (pb_sweepL23_sound L B3 (rlePush1 B3 r1) true D (or_intror eq_refl) (or_introl (conj eq_refl eq_refl)) w v).
    + (* B3 *)
      injection Hstep as <-. eapply pb_liftReach; [exact Hsim |].
      intros w v. cbn [rleToBlks]. rewrite rlePushM_sound, repN_succ. cbn [app].
      destruct (rlePop_sound R') as [H1 H2]. rewrite H1, H2.
      eapply reach_trans; [eapply pb_blk_r; [intros [_ [_ [H _]]]; discriminate | intros [_ [_ [_ H]]]; discriminate | reflexivity] |].
      cbn [List.hd List.tl].
      pose proof (pb_sweepR3_q2 mr0 w v (B3 :: rleToBlks L) (rleToBlks R')) as Hsw.
      rewrite repN_cons_app in Hsw. rewrite repN_succ. exact Hsw.

  - (* true, B2, A *)
    assert (Hdft : goR L R B3 B aux = Some (Some st') -> Sim st')
      by (intro H; eapply pb_goR_sound; [exact Hsim | intros; apply Hb_cur; discriminate | reflexivity | exact H]).
    destruct R as [|[rb0 mr0] R']; [exact (Hdft Hstep) |].
    destruct rb0; try exact (Hdft Hstep).
    set (r1 := if N.eqb mr0 0 then R' else (B1, N.pred mr0) :: R') in *.
    assert (HR_eq : rleToBlks ((B1, mr0) :: R') = B1 :: rleToBlks r1)
      by (unfold r1; apply rleToBlks_cons_head).
    assert (Hfb : match r1 with
                  | (B3, mr1) :: r2 => let p := rlePop r2 in Some (Some (mkPB (rlePushM B3 (mr1 + 2) L) (fst p) (snd p) false C aux))
                  | _ => let p := rlePop r1 in Some (Some (mkPB (rlePushM B3 1 L) (fst p) (snd p) false C aux))
                  end = Some (Some st') -> Sim st').
    { intro Hf.
      assert (Hfb0 : (let p := rlePop r1 in Some (Some (mkPB (rlePushM B3 1 L) (fst p) (snd p) false C aux))) = Some (Some st') -> Sim st').
      { intro H0. injection H0 as <-. eapply pb_liftReach; [exact Hsim |].
        intros w v. rewrite HR_eq, rlePushM_sound. change (repN (1 + 1) B3) with [B3; B3]. cbn [app].
        destruct (rlePop_sound r1) as [H1 H2]. rewrite H1, H2.
        exact (pb_rule_2t0_1 w v (rleToBlks L) (rleToBlks r1)). }
      destruct r1 as [|[rb1 mr1] r2]; [exact (Hfb0 Hf) |].
      destruct rb1; try exact (Hfb0 Hf).
      injection Hf as <-. eapply pb_liftReach; [exact Hsim |].
      intros w v. rewrite HR_eq, rlePushM_sound. cbn [rleToBlks]. rewrite repN_succ. cbn [app].
      destruct (rlePop_sound r2) as [H1 H2]. rewrite H1, H2.
      eapply reach_trans; [exact (pb_rule_2t0_1 w v (rleToBlks L) _) |].
      cbn [List.hd List.tl].
      pose proof (pb_sweepR3_q2 mr1 w v (B3 :: B3 :: rleToBlks L) (rleToBlks r2)) as Hsw.
      rewrite !repN_cons_app in Hsw.
      replace (mr1 + 2 + 1) with (((mr1 + 1) + 1) + 1) by lia.
      rewrite (repN_succ ((mr1 + 1) + 1) B3), (repN_succ (mr1 + 1) B3). exact Hsw. }
    destruct (N.eqb mr0 0) eqn:Emr0; [exact (Hfb Hstep) |].
    destruct L as [|[lb0 ml0] L']; [exact (Hfb Hstep) |].
    destruct lb0; try exact (Hfb Hstep).
    apply N.eqb_neq in Emr0. injection Hstep as <-.
    eapply pb_liftReach; [exact Hsim |].
    intros w v. set (m := N.pred mr0).
    set (r'' := if N.eqb m 0 then R' else (B1, N.pred m) :: R').
    assert (HR_eq2 : rleToBlks ((B1, mr0) :: R') = B1 :: B1 :: rleToBlks r'').
    { rewrite HR_eq. unfold r1. exact (f_equal (cons B1) (rleToBlks_cons_head B1 m R')). }
    rewrite HR_eq2, !rlePushM_sound. cbn [rleToBlks].
    change (repN (1 + 1) B1) with [B1; B1]. cbn [app].
    exact (pb_sweepL2_2t0 (ml0 + 1) w v (rleToBlks L') (rleToBlks r'')).

  - (* true, B2, D *)
    destruct L as [|l0 L'].
    + eapply pb_goL_sound; [exact Hsim | intros; apply Hb_cur; discriminate | reflexivity | exact Hstep].
    + injection Hstep as <-. eapply pb_liftReach; [exact Hsim |].
      intros w v.
      exact (pb_sweepL23_sound (l0 :: L') B2 R true D (or_introl eq_refl) (or_introl (conj eq_refl eq_refl)) w v).

  - (* true, B3, A *)
    assert (HgoL : goL L R B1 A aux = Some (Some st') -> Sim st')
      by (intro H; eapply pb_goL_sound; [exact Hsim | intros; apply Hb_cur; discriminate | reflexivity | exact H]).
    destruct L as [|[lb0 ml0] L']; [exact (HgoL Hstep) |].
    destruct lb0; try exact (HgoL Hstep).
    destruct L' as [|l1 L'']; injection Hstep as <-.
    + eapply pb_liftReach; [exact Hsim |].
      intros w v. cbn [rleToBlks]. rewrite rlePushM_sound.
      exact (pb_sweepL3_q0 (ml0 + 1) w v [] (rleToBlks R)).
    + eapply pb_liftReach; [exact Hsim |].
      intros w v. rewrite rleToBlks_cons, rlePushM_sound.
      destruct (rlePop_sound (l1 :: L'')) as [H1 H2].
      destruct l1 as [b1 m1].
      assert (HL'eq : rleToBlks ((b1, m1) :: L'') = List.hd B0 (rleToBlks ((b1, m1) :: L'')) :: List.tl (rleToBlks ((b1, m1) :: L'')))
        by (cbn [rleToBlks]; rewrite repN_succ; reflexivity).
      rewrite HL'eq, <- H1, <- H2.
      eapply reach_trans; [exact (pb_sweepL3_q0 (ml0 + 1) w v _ (rleToBlks R)) |].
      rewrite (repN_succ (ml0 + 1) B1). cbn [app].
      eapply pb_blk_l; reflexivity.

  - (* true, B3, D *)
    destruct L as [|l0 L'].
    + eapply pb_goL_sound; [exact Hsim | intros; apply Hb_cur; discriminate | reflexivity | exact Hstep].
    + injection Hstep as <-. eapply pb_liftReach; [exact Hsim |].
      intros w v.
      exact (pb_sweepL23_sound (l0 :: L') B3 R true D (or_intror eq_refl) (or_introl (conj eq_refl eq_refl)) w v).

  - (* false, B1, E *)
    destruct L as [|l0 L'].
    2: { eapply pb_goR_sound; [exact Hsim | intros; apply normEpochStep_block; [intros [H _]; destruct l0 as [b0 m0]; cbn [rleToBlks] in H; rewrite repN_succ in H; discriminate | intros [_ [_ [H _]]]; discriminate] | reflexivity | exact Hstep]. }
    destruct aux as [ex mw mv js].
    destruct Hsim as [w [v [Hv [HexT [HexF [Hjs Hr]]]]]].
    cbn [pb_L pb_cur pb_R pb_d pb_q pb_aux a_ex a_mw a_mv a_js] in *.
    assert (Hmul2 : forall R2,
      (forall w' v', normEpochStep (Some (w', v'), ([], B1, rleToBlks R, false, E)) =
                     Some (Some (w' + 1, 2 * v'), ([], B1, realignOdd S1 (rleToBlks R2), false, E))) ->
      Sim (mkPB [] B1 (realignRLE S1 R2) false E (mkAux ex (mw + 1) (N.shiftl mv 1) js))).
    { intros R2 Hns. exists (w + 1), (2 * v).
      cbn [pb_L pb_cur pb_R pb_d pb_q pb_aux a_ex a_mw a_mv a_js].
      repeat apply conj.
      - rewrite N_pow2_succ. lia.
      - intros Hex. destruct (HexT Hex) as [-> ->]. split; [reflexivity | rewrite N_shiftl_eq; change (2 ^ 1) with 2; lia].
      - intros Hex. destruct (HexF Hex) as [Hle Hmod]. split; [lia |].
        rewrite N_shiftl_eq, N_pow2_succ. change (2 ^ 1) with 2.
        rewrite N.mul_comm with (n := mv) (m := 2).
        rewrite !N.Div0.mul_mod_distr_l, Hmod. reflexivity.
      - exact Hjs.
      - eapply reach_trans; [exact Hr | apply reach_step; cbn [rleToBlks]; rewrite Hns, realignRLE_sound; reflexivity]. }
    assert (Hmul4 : forall R1, rleToBlks R = B2 :: B3 :: B1 :: rleToBlks R1 ->
      Sim (mkPB [] B1 R1 false E (mkAux ex (mw + 2) (N.shiftl mv 2) js))).
    { intros R1 HReq. exists (w + 2), (4 * v).
      cbn [pb_L pb_cur pb_R pb_d pb_q pb_aux a_ex a_mw a_mv a_js].
      repeat apply conj.
      - rewrite N_pow2_add. change (2 ^ 2) with 4. lia.
      - intros Hex. destruct (HexT Hex) as [-> ->]. split; [reflexivity | rewrite N_shiftl_eq; change (2 ^ 2) with 4; lia].
      - intros Hex. destruct (HexF Hex) as [Hle Hmod]. split; [lia |].
        rewrite N_shiftl_eq, N_pow2_add. change (2 ^ 2) with 4.
        rewrite N.mul_comm with (n := 2 ^ mw) (m := 4), N.mul_comm with (n := mv) (m := 4).
        rewrite !N.Div0.mul_mod_distr_l, Hmod. reflexivity.
      - exact Hjs.
      - eapply reach_trans; [exact Hr | apply reach_step; cbn [rleToBlks]; rewrite HReq; reflexivity]. }
    assert (Hfb : (forall R2, rleToBlks R <> B2 :: B3 :: R2) ->
      (let sp := splitModeARLE R in
       let len := fst (fst sp) in let x := snd (fst sp) in let rest := snd sp in
       match js with
       | (jL, jx, Mj, x'j, bmj, _) :: js' =>
         if (N.eqb len jL && N.eqb x jx)%bool then
           let rr' := encodeModeARLEF fEnc rest len x'j in
           if (ex && N.eqb Mj 140)%bool then
             let wv := advanceLCFF fAdv mw mv bmj in
             Some (Some (mkPB [] B1 rr' false E (mkAux true (fst wv) (snd wv) js')))
           else if N.leb Mj mw then
             Some (Some (mkPB [] B1 rr' false E (mkAux false Mj (N.land (mv + bmj) (N.shiftl 1 Mj - 1)) js')))
           else None
         else if stepANone len x then
           let p := rlePop R in Some (Some (mkPB [(B0, 0)] (fst p) (snd p) false B (mkAux ex mw mv js)))
         else None
       | [] =>
         if stepANone len x then
           let p := rlePop R in Some (Some (mkPB [(B0, 0)] (fst p) (snd p) false B (mkAux ex mw mv js)))
         else None
       end) = Some (Some st') -> Sim st').
    { intros Hno23 Hfb_eq.
      pose proof (pb_splitModeARLE_sound R) as HspEq.
      assert (Hnone_br :
        (if stepANone (fst (fst (splitModeARLE R))) (snd (fst (splitModeARLE R))) then
           let p := rlePop R in Some (Some (mkPB [(B0, 0)] (fst p) (snd p) false B (mkAux ex mw mv js)))
         else None) = Some (Some st') -> Sim st').
      { intros Hn. destruct (stepANone (fst (fst (splitModeARLE R))) (snd (fst (splitModeARLE R)))) eqn:Hsn; [| discriminate].
        injection Hn as <-.
        assert (Hsa : stepA (fst (fst (splitModeA (rleToBlks R)))) (snd (fst (splitModeA (rleToBlks R)))) = None)
          by (rewrite HspEq; exact (pb_stepANone_sound _ _ Hsn)).
        exists w, v. cbn [pb_L pb_cur pb_R pb_d pb_q pb_aux a_ex a_mw a_mv a_js].
        repeat apply conj; try assumption.
        eapply reach_trans; [exact Hr | apply reach_step; cbn [rleToBlks]].
        rewrite pb_normEpochStep_modeA_none by assumption.
        cbn [abzBlockStep blkStep]. rewrite repN_1.
        destruct (rlePop_sound R) as [H1 H2]. rewrite H1, H2. reflexivity. }
      destruct js as [|[[[[[jL jx] Mj] x'j] bmj] k0] js']; [exact (Hnone_br Hfb_eq) |].
      cbn zeta in Hfb_eq.
      destruct (N.eqb (fst (fst (splitModeARLE R))) jL && N.eqb (snd (fst (splitModeARLE R))) jx)%bool eqn:Hmt;
        [| exact (Hnone_br Hfb_eq)].
      apply andb_true_iff in Hmt. destruct Hmt as [HL_eq Hx_eq].
      apply N.eqb_eq in HL_eq, Hx_eq.
      destruct (Hjs _ (or_introl eq_refl)) as [HL400 [Hiter1 [Hiter2_pos [Hiter2_mod H140]]]].
      assert (Hjs' : JumpsValidB js') by (intros j Hj; apply Hjs; right; exact Hj).
      assert (HR'_enc : rleToBlks (encodeModeARLEF fEnc (snd (splitModeARLE R)) (fst (fst (splitModeARLE R))) x'j) =
                        encodeModeA jL x'j ++ rleToBlks (snd (splitModeARLE R))).
      { rewrite HL_eq. apply pb_encodeModeARLEF_sound; lia. }
      assert (Hns : normEpochStep (Some (w, v), ([], B1, rleToBlks R, false, E)) =
                    Some (Some (advanceLC w v (snd (iterModeA jL jx))),
                          ([], B1, rleToBlks (encodeModeARLEF fEnc (snd (splitModeARLE R)) (fst (fst (splitModeARLE R))) x'j), false, E))).
      { assert (Hp : 0 < snd (iterModeA (fst (fst (splitModeA (rleToBlks R)))) (snd (fst (splitModeA (rleToBlks R))))))
          by (rewrite HspEq; cbn [fst snd]; rewrite HL_eq, Hx_eq; exact Hiter2_pos).
        rewrite pb_normEpochStep_modeA_pos by assumption.
        rewrite HspEq. cbn [fst snd]. rewrite HR'_enc, HL_eq, Hx_eq, Hiter1. reflexivity. }
      destruct (ex && N.eqb Mj 140)%bool eqn:Hex140.
      - apply andb_true_iff in Hex140. destruct Hex140 as [HexT' HMj140].
        apply N.eqb_eq in HMj140. injection Hfb_eq as <-.
        destruct (HexT HexT') as [Hw_eq Hv_eq].
        destruct (H140 HMj140) as [Hb_eq Hb_lt].
        assert (Hadv : advanceLCFF fAdv mw mv bmj = advanceLC w v (snd (iterModeA jL jx))).
        { rewrite <- Hw_eq, <- Hv_eq, Hb_eq. apply pb_advanceLCFF_ge_150; assumption. }
        destruct (pb_advanceLC_mod 0 w v (snd (iterModeA jL jx)) ltac:(lia) Hv) as [_ [Hv1 _]].
        exists (fst (advanceLC w v (snd (iterModeA jL jx)))), (snd (advanceLC w v (snd (iterModeA jL jx)))).
        cbn [pb_L pb_cur pb_R pb_d pb_q pb_aux a_ex a_mw a_mv a_js].
        repeat apply conj; [exact Hv1 | intros _; split; rewrite Hadv; reflexivity | intros H; discriminate | exact Hjs' |].
        eapply reach_trans; [exact Hr | apply reach_step; eapply eq_trans; [exact Hns | destruct (advanceLC w v _); reflexivity]].
      - destruct (N.leb Mj mw) eqn:Hble; [| discriminate].
        apply N.leb_le in Hble. injection Hfb_eq as <-.
        assert (HMw : Mj <= w).
        { destruct ex; [destruct (HexT eq_refl) as [-> _]; exact Hble | destruct (HexF eq_refl) as [Hle _]; lia]. }
        assert (Hv_modM : v mod 2 ^ Mj = mv mod 2 ^ Mj).
        { destruct ex; [destruct (HexT eq_refl) as [_ ->]; reflexivity |].
          destruct (HexF eq_refl) as [_ Hmod].
          eapply N_mod_pow_of_le; [exact Hble | exact Hmod]. }
        destruct (pb_advanceLC_mod Mj w v (snd (iterModeA jL jx)) HMw Hv) as [Hw1 [Hv1 Hmod1]].
        exists (fst (advanceLC w v (snd (iterModeA jL jx)))), (snd (advanceLC w v (snd (iterModeA jL jx)))).
        cbn [pb_L pb_cur pb_R pb_d pb_q pb_aux a_ex a_mw a_mv a_js].
        repeat apply conj; [exact Hv1 | intros H; discriminate | | exact Hjs' |].
        + intros _. split; [lia |].
          transitivity (((mv + bmj) mod 2 ^ Mj) mod 2 ^ Mj).
          -- rewrite Hmod1, N.Div0.mod_mod, N.Div0.add_mod, Hv_modM, Hiter2_mod.
             rewrite (N.Div0.add_mod mv bmj (2 ^ Mj)).
             rewrite <- Hiter2_mod, N.Div0.mod_mod, Hiter2_mod. reflexivity.
          -- f_equal. symmetry. apply N_land_shiftl1_sub1.
        + eapply reach_trans; [exact Hr | apply reach_step; eapply eq_trans; [exact Hns | destruct (advanceLC w v _); reflexivity]]. }
    destruct R as [|[rb0 m0] R1]; [apply Hfb; [intros R2 Hc; discriminate | exact Hstep] |].
    destruct rb0; try (apply Hfb; [intros R2 Hc; cbn [rleToBlks] in Hc; rewrite repN_succ in Hc; discriminate | exact Hstep]).
    destruct R1 as [|[rb1 m1] R2]; [apply Hfb; [intros R2 Hc; cbn [rleToBlks] in Hc; destruct (N.eq_dec m0 0) as [-> | Hm0]; [rewrite repN_1 in Hc; discriminate | replace (m0 + 1) with ((m0 - 1 + 1) + 1) in Hc by lia; rewrite !repN_succ in Hc; discriminate] | exact Hstep] |].
    destruct rb1; try (apply Hfb; [intros R2' Hc; cbn [rleToBlks] in Hc; destruct (N.eq_dec m0 0) as [-> | Hm0]; [rewrite repN_1, repN_succ in Hc; discriminate | replace (m0 + 1) with ((m0 - 1 + 1) + 1) in Hc by lia; rewrite !repN_succ in Hc; discriminate] | exact Hstep]).
    destruct (N.eqb m0 0) eqn:Em0.
    2: { apply N.eqb_neq in Em0. apply Hfb; [| exact Hstep].
         intros R2' Hc. cbn [rleToBlks] in Hc.
         replace (m0 + 1) with ((m0 - 1 + 1) + 1) in Hc by lia.
         rewrite !repN_succ in Hc. discriminate. }
    apply N.eqb_eq in Em0. subst m0.
    destruct (N.eqb m1 0) eqn:Em1.
    + apply N.eqb_eq in Em1. subst m1.
      destruct R2 as [|[rb2 m2] R3].
      * injection Hstep as <-. apply (Hmul2 []). intros w' v'. reflexivity.
      * destruct rb2.
        -- injection Hstep as <-. apply (Hmul2 ((B0, m2) :: R3)). intros w' v'.
           rewrite (rleToBlks_cons B2 0), (rleToBlks_cons B3 0), !repN_1. cbn [app].
           rewrite (rleToBlks_cons_head B0 m2 R3). apply pb_normEpochStep_23_other. discriminate.
        -- injection Hstep as <-. apply Hmul4.
           rewrite (rleToBlks_cons B2 0), (rleToBlks_cons B3 0), !repN_1. cbn [app].
           exact (f_equal (fun t => B2 :: B3 :: t) (rleToBlks_cons_head B1 m2 R3)).
        -- injection Hstep as <-. apply (Hmul2 ((B2, m2) :: R3)). intros w' v'.
           rewrite (rleToBlks_cons B2 0), (rleToBlks_cons B3 0), !repN_1. cbn [app].
           rewrite (rleToBlks_cons_head B2 m2 R3). apply pb_normEpochStep_23_other. discriminate.
        -- injection Hstep as <-. apply (Hmul2 ((B3, m2) :: R3)). intros w' v'.
           rewrite (rleToBlks_cons B2 0), (rleToBlks_cons B3 0), !repN_1. cbn [app].
           rewrite (rleToBlks_cons_head B3 m2 R3). apply pb_normEpochStep_23_other. discriminate.
    + apply N.eqb_neq in Em1. injection Hstep as <-. apply (Hmul2 ((B3, N.pred m1) :: R2)).
      intros w' v'.
      rewrite (rleToBlks_cons B2 0), repN_1. cbn [app].
      rewrite (rleToBlks_cons B3 m1).
      replace (m1 + 1) with ((N.pred m1 + 1) + 1) by lia.
      rewrite repN_succ. cbn [app].
      rewrite <- (rleToBlks_cons B3 (N.pred m1)).
      rewrite (rleToBlks_cons_head B3 (N.pred m1) R2).
      apply pb_normEpochStep_23_other. discriminate.

  - (* false, B2, C *)
    destruct L as [|[lb0 m0] L'].
    + eapply pb_goL_sound; [exact Hsim | intros; apply Hb_cur; discriminate | reflexivity | exact Hstep].
    + assert (Hsw_case : (let sw := sweepL23 ((lb0, m0) :: L') B2 R in
        Some (Some (mkPB (fst (fst sw)) (snd (fst sw)) (snd sw) true D aux))) = Some (Some st') -> Sim st').
      { intro Hsw. injection Hsw as <-. eapply pb_liftReach; [exact Hsim |].
        intros w v.
        apply pb_sweepL23_sound; [left; reflexivity | right; repeat split; intros Hc; discriminate Hc]. }
      destruct lb0; try exact (Hsw_case Hstep).
      * (* B0 *)
        destruct (N.eqb m0 0) eqn:Em0; [exact (Hsw_case Hstep) |].
        set (m := N.pred m0) in *.
        set (l1 := if N.eqb m 0 then L' else (B0, N.pred m) :: L') in *.
        set (base := rlePushM B0 1 (rlePush1 B1 l1)) in *.
        assert (HL_eq : rleToBlks ((B0, m0) :: L') = B0 :: B0 :: rleToBlks l1).
        { rewrite (rleToBlks_cons_head B0 m0 L'), Em0.
          exact (f_equal (cons B0) (rleToBlks_cons_head B0 m L')). }
        assert (Hbase_eq : rleToBlks base = B0 :: B0 :: B1 :: rleToBlks l1)
          by (unfold base; rewrite rlePushM_sound, rlePush1_sound; reflexivity).
        assert (Hdft : (let p := rlePop R in Some (Some (mkPB base (fst p) (snd p) false E aux))) = Some (Some st') -> Sim st').
        { intro H. injection H as <-. eapply pb_liftReach; [exact Hsim |].
          intros w v. rewrite HL_eq, Hbase_eq. destruct (rlePop_sound R) as [H1 H2]. rewrite H1, H2.
          exact (pb_rule_2f2_00 w v (rleToBlks l1) (rleToBlks R)). }
        destruct R as [|[rb0 mr] R']; [exact (Hdft Hstep) |].
        destruct rb0; try exact (Hdft Hstep).
        -- (* B2 *)
           injection Hstep as <-. eapply pb_liftReach; [exact Hsim |].
           intros w v. rewrite HL_eq, rlePushM_sound, Hbase_eq. cbn [rleToBlks]. rewrite (repN_succ mr B2) at 1. cbn [app].
           destruct (rlePop_sound R') as [H1 H2]. rewrite H1, H2.
           eapply reach_trans; [exact (pb_rule_2f2_00 w v (rleToBlks l1) _) |]. cbn [List.hd List.tl].
           exact (pb_sweepR2_q4 mr w v (B0 :: B0 :: B1 :: rleToBlks l1) (rleToBlks R')).
        -- (* B3 *)
           destruct (N.eqb mr 0) eqn:Emr; injection Hstep as <-; eapply pb_liftReach; try exact Hsim; intros w v.
           ++ apply N.eqb_eq in Emr. subst mr. rewrite HL_eq, rlePush1_sound, Hbase_eq.
              cbn [rleToBlks]. rewrite repN_1. destruct (rlePop_sound R') as [H1 H2]. rewrite H1, H2.
              eapply reach_trans; [exact (pb_rule_2f2_00 w v (rleToBlks l1) _) |]. cbn [List.hd List.tl].
              eapply pb_blk_r; [intros [H _]; discriminate | intros [H _]; discriminate | reflexivity].
           ++ apply N.eqb_neq in Emr. rewrite HL_eq, rlePushM_sound, rlePush1_sound, Hbase_eq.
              cbn [rleToBlks]. replace (mr + 1) with ((N.pred mr + 1) + 1) by lia.
              rewrite (repN_succ (N.pred mr + 1) B3), (repN_succ (N.pred mr) B3) at 1. cbn [app].
              destruct (rlePop_sound R') as [H1 H2]. rewrite H1, H2.
              eapply reach_trans; [exact (pb_rule_2f2_00 w v (rleToBlks l1) _) |]. cbn [List.hd List.tl].
              eapply reach_trans; [eapply pb_blk_r; [intros [H _]; discriminate | intros [H _]; discriminate | reflexivity] |].
              cbn [List.hd List.tl].
              exact (pb_sweepR3_q2 (N.pred mr) w v (B1 :: B0 :: B0 :: B1 :: rleToBlks l1) (rleToBlks R')).
      * (* B1 *)
        set (l1 := if N.eqb m0 0 then L' else (B1, N.pred m0) :: L') in *.
        set (l2 := rlePushM B3 1 l1) in *.
        assert (HL_eq : rleToBlks ((B1, m0) :: L') = B1 :: rleToBlks l1)
          by (unfold l1; apply rleToBlks_cons_head).
        assert (Hl2_eq : rleToBlks l2 = B3 :: B3 :: rleToBlks l1)
          by (unfold l2; rewrite rlePushM_sound; reflexivity).
        assert (Hdft : (let p := rlePop R in Some (Some (mkPB l2 (fst p) (snd p) false C aux))) = Some (Some st') -> Sim st').
        { intro H. injection H as <-. eapply pb_liftReach; [exact Hsim |].
          intros w v. rewrite HL_eq, Hl2_eq. destruct (rlePop_sound R) as [H1 H2]. rewrite H1, H2.
          exact (pb_rule_2f2_1 w v (rleToBlks l1) (rleToBlks R)). }
        destruct R as [|[rb0 mr] R']; [exact (Hdft Hstep) |].
        destruct rb0; try exact (Hdft Hstep).
        injection Hstep as <-. eapply pb_liftReach; [exact Hsim |].
        intros w v. rewrite HL_eq, rlePushM_sound, Hl2_eq. cbn [rleToBlks]. rewrite (repN_succ mr B3) at 1. cbn [app].
        destruct (rlePop_sound R') as [H1 H2]. rewrite H1, H2.
        eapply reach_trans; [exact (pb_rule_2f2_1 w v (rleToBlks l1) _) |]. cbn [List.hd List.tl].
        exact (pb_sweepR3_q2 mr w v (B3 :: B3 :: rleToBlks l1) (rleToBlks R')).

  - (* false, B2, E *)
    assert (Hdft : (let p := rlePop R in Some (Some (mkPB (rlePush1 B2 L) (fst p) (snd p) false E aux))) = Some (Some st') -> Sim st')
      by (intro H; eapply pb_goR_sound; [exact Hsim | intros; apply Hb_cur; discriminate | reflexivity | exact H]).
    destruct R as [|[rb0 mr] R']; [exact (Hdft Hstep) |].
    destruct rb0; try exact (Hdft Hstep).
    injection Hstep as <-. eapply pb_liftReach; [exact Hsim |].
    intros w v. cbn [rleToBlks]. rewrite rlePushM_sound. destruct (rlePop_sound R') as [H1 H2]. rewrite H1, H2.
    exact (pb_sweepR2_q4 (mr + 1) w v (rleToBlks L) (rleToBlks R')).

  - (* false, B3, C *)
    assert (Hdft : (let p := rlePop R in Some (Some (mkPB (rlePush1 B3 L) (fst p) (snd p) false C aux))) = Some (Some st') -> Sim st')
      by (intro H; eapply pb_goR_sound; [exact Hsim | intros; apply Hb_cur; discriminate | reflexivity | exact H]).
    destruct R as [|[rb0 mr] R']; [exact (Hdft Hstep) |].
    destruct rb0; try exact (Hdft Hstep).
    injection Hstep as <-. eapply pb_liftReach; [exact Hsim |].
    intros w v. cbn [rleToBlks]. rewrite rlePushM_sound. destruct (rlePop_sound R') as [H1 H2]. rewrite H1, H2.
    exact (pb_sweepR3_q2 (mr + 1) w v (rleToBlks L) (rleToBlks R')).

  - (* false, B3, E *)
    assert (Hdft : goR L R B1 C aux = Some (Some st') -> Sim st')
      by (intro H; eapply pb_goR_sound; [exact Hsim | intros; apply Hb_cur; discriminate | reflexivity | exact H]).
    destruct R as [|[rb0 mr0] R1]; [exact (Hdft Hstep) |].
    destruct rb0; try exact (Hdft Hstep).
    assert (Hfb1 : (let p := rlePop R1 in Some (Some (mkPB (rlePushM B3 mr0 (rlePush1 B1 L)) (fst p) (snd p) false C aux))) = Some (Some st') -> Sim st').
    { intro H. injection H as <-. eapply pb_liftReach; [exact Hsim |].
      intros w v. cbn [rleToBlks]. rewrite rlePushM_sound, rlePush1_sound. rewrite (repN_succ mr0 B3) at 1. cbn [app].
      destruct (rlePop_sound R1) as [H1 H2]. rewrite H1, H2.
      eapply reach_trans; [eapply pb_blk_r; [intros [_ [H _]]; discriminate | intros [_ [H _]]; discriminate | reflexivity] |].
      cbn [List.hd List.tl]. exact (pb_sweepR3_q2 mr0 w v (B1 :: rleToBlks L) (rleToBlks R1)). }
    destruct R1 as [|[rb1 mr1] R2]; [exact (Hfb1 Hstep) |].
    destruct rb1; try exact (Hfb1 Hstep).
    injection Hstep as <-. eapply pb_liftReach; [exact Hsim |].
    intros w v.
    set (r'' := if N.eqb mr1 0 then R2 else (B2, N.pred mr1) :: R2).
    set (r4 := if N.eqb mr0 0 then rlePush1 B3 r'' else rlePushM B2 (N.pred mr0) (rlePush1 B3 r'')).
    assert (Hr4_eq : rleToBlks r4 = repN mr0 B2 ++ B3 :: rleToBlks r'').
    { unfold r4. destruct (N.eqb mr0 0) eqn:Em0.
      - apply N.eqb_eq in Em0. subst mr0. rewrite rlePush1_sound, repN_0. reflexivity.
      - apply N.eqb_neq in Em0. rewrite rlePushM_sound, rlePush1_sound.
        replace (N.pred mr0 + 1) with mr0 by lia. reflexivity. }
    eapply reach_trans.
    + rewrite (rleToBlks_cons B3 mr0), (rleToBlks_cons_head B2 mr1 R2).
      exact (pb_rule_3f4_32 mr0 w v (rleToBlks L) (rleToBlks r'')).
    + replace (B3 :: repN mr0 B2 ++ B3 :: rleToBlks r'') with (rleToBlks (rlePush1 B3 r4))
        by (rewrite rlePush1_sound, Hr4_eq; reflexivity).
      exact (pb_sweepL23_sound L B3 (rlePush1 B3 r4) true D (or_intror eq_refl) (or_introl (conj eq_refl eq_refl)) w v).
Qed.

Lemma pb_goR_ne_sn : forall ll rr b' q' aux, goR ll rr b' q' aux <> Some None.
Proof. intros. unfold goR. discriminate. Qed.

Lemma pb_goL_ne_sn : forall ll rr b' q' aux, goL ll rr b' q' aux <> Some None.
Proof.
  intros [|[b0 m0] ll'] rr b' q' aux; unfold goL.
  - destruct (N.eqb (a_mw aux) 0); discriminate.
  - destruct (N.eqb m0 0); discriminate.
Qed.

Lemma pb_stepRLE_halt : forall fEnc fAdv st,
  Sim st -> stepRLE fEnc fAdv st = Some None -> CanHalt bzStart58032.
Proof.
  intros fEnc fAdv [L cur R d q aux] Hsim Hstep.
  destruct d, cur, q;
    cbn [stepRLE pb_L pb_cur pb_R pb_d pb_q pb_aux] in Hstep;
    try discriminate;
    try (exfalso; eapply pb_goR_ne_sn; exact Hstep);
    try (exfalso; eapply pb_goL_ne_sn; exact Hstep).
  - (* true, B0, A *)
    exfalso. destruct R as [|[rb0 mr0] R1]; [eapply pb_goR_ne_sn; exact Hstep |].
    destruct rb0; try (eapply pb_goR_ne_sn; exact Hstep).
    destruct R1 as [|[rb1 mr1] R2]; [eapply pb_goR_ne_sn; exact Hstep |].
    destruct rb1; try (eapply pb_goR_ne_sn; exact Hstep).
    destruct (N.eqb mr0 0); [discriminate | eapply pb_goR_ne_sn; exact Hstep].
  - (* true, B0, D *)
    exfalso. destruct L as [|[lb0 m0] L']; [eapply pb_goL_ne_sn; exact Hstep |].
    destruct lb0; try (eapply pb_goL_ne_sn; exact Hstep).
    destruct R as [|[rb0 mr0] r1]; [discriminate |].
    destruct rb0; try discriminate.
    destruct (N.eqb mr0 0); [| discriminate].
    destruct r1 as [|[rb1 mr1] r2]; [discriminate |].
    destruct rb1; try discriminate.
    destruct r2 as [|[rb2 mr2] r3]; [discriminate |].
    destruct rb2; try discriminate.
    destruct r3 as [|[rb3 mr3] r4]; [discriminate |].
    destruct rb3; try discriminate.
    destruct (N.eqb mr2 0); [discriminate |].
    destruct (N.eqb mr1 0 && N.eqb (N.pred mr2) 0)%bool; discriminate.
  - (* true, B1, A *)
    exfalso. destruct L as [|[lb0 m0] L'].
    + destruct (a_ex aux); [destruct (N.ltb (a_mv aux + 1) (N.shiftl 1 (a_mw aux))); discriminate | discriminate].
    + destruct lb0; try (eapply pb_goL_ne_sn; exact Hstep). discriminate.
  - (* true, B1, D *)
    exfalso. destruct R as [|[rb0 mr0] R']; [eapply pb_goR_ne_sn; exact Hstep |].
    destruct rb0; try (eapply pb_goR_ne_sn; exact Hstep); discriminate.
  - (* true, B2, A *)
    exfalso. destruct R as [|[rb0 mr0] R']; [eapply pb_goR_ne_sn; exact Hstep |].
    destruct rb0; try (eapply pb_goR_ne_sn; exact Hstep).
    assert (Hfb : match (if N.eqb mr0 0 then R' else (B1, N.pred mr0) :: R') with
                  | (B3, mr1) :: r2 => let p := rlePop r2 in Some (Some (mkPB (rlePushM B3 (mr1 + 2) L) (fst p) (snd p) false C aux))
                  | _ => let p := rlePop (if N.eqb mr0 0 then R' else (B1, N.pred mr0) :: R') in Some (Some (mkPB (rlePushM B3 1 L) (fst p) (snd p) false C aux))
                  end <> Some None)
      by (destruct (if N.eqb mr0 0 then R' else (B1, N.pred mr0) :: R') as [|[[] ?] ?]; discriminate).
    destruct (N.eqb mr0 0); [exact (Hfb Hstep) |].
    destruct L as [|[lb0 ml0] L']; [exact (Hfb Hstep) |].
    destruct lb0; [exact (Hfb Hstep) | exact (Hfb Hstep) | discriminate | exact (Hfb Hstep)].
  - (* true, B2, D *)
    exfalso. destruct L; [eapply pb_goL_ne_sn; exact Hstep | discriminate].
  - (* true, B3, A *)
    exfalso. destruct L as [|[lb0 ml0] L']; [eapply pb_goL_ne_sn; exact Hstep |].
    destruct lb0; try (eapply pb_goL_ne_sn; exact Hstep).
    destruct L'; discriminate.
  - (* true, B3, D *)
    exfalso. destruct L; [eapply pb_goL_ne_sn; exact Hstep | discriminate].
  - (* false, B0, E: THE HALTING BRANCH! *)
    destruct Hsim as [w [v [_ [_ [_ [_ Hr]]]]]].
    cbn [pb_L pb_cur pb_R pb_d pb_q] in Hr.
    eapply reach_halt; [exact Hr |].
    rewrite normEpochStep_block by (intros [_ [H _]]; discriminate).
    reflexivity.
  - (* false, B1, E *)
    exfalso. destruct L; [| eapply pb_goR_ne_sn; exact Hstep].
    assert (Hfb :
      (let sp := splitModeARLE R in
       let len := fst (fst sp) in let x := snd (fst sp) in let rest := snd sp in
       match a_js aux with
       | (jL, jx, Mj, x'j, bmj, _) :: js' =>
         if (N.eqb len jL && N.eqb x jx)%bool then
           let rr' := encodeModeARLEF fEnc rest len x'j in
           if (a_ex aux && N.eqb Mj 140)%bool then
             let wv := advanceLCFF fAdv (a_mw aux) (a_mv aux) bmj in
             Some (Some (mkPB [] B1 rr' false E (mkAux true (fst wv) (snd wv) js')))
           else if N.leb Mj (a_mw aux) then
             Some (Some (mkPB [] B1 rr' false E (mkAux false Mj (N.land (a_mv aux + bmj) (N.shiftl 1 Mj - 1)) js')))
           else None
         else if stepANone len x then
           let p := rlePop R in Some (Some (mkPB [(B0, 0)] (fst p) (snd p) false B aux))
         else None
       | [] =>
         if stepANone len x then
           let p := rlePop R in Some (Some (mkPB [(B0, 0)] (fst p) (snd p) false B aux))
         else None
       end) <> Some None).
    { cbn zeta. destruct (a_js aux) as [|[[[[[jL jx] Mj] x'j] bmj] k0] js'].
      - destruct (stepANone _ _); discriminate.
      - destruct (N.eqb _ jL && N.eqb _ jx)%bool.
        + destruct (a_ex aux && N.eqb Mj 140)%bool; [discriminate | destruct (N.leb Mj (a_mw aux)); discriminate].
        + destruct (stepANone _ _); discriminate. }
    destruct R as [|[rb0 m0] R1]; [exact (Hfb Hstep) |].
    destruct rb0; try exact (Hfb Hstep).
    destruct R1 as [|[rb1 m1] R2]; [exact (Hfb Hstep) |].
    destruct rb1; try exact (Hfb Hstep).
    destruct (N.eqb m0 0); [| exact (Hfb Hstep)].
    destruct (N.eqb m1 0); [| discriminate].
    destruct R2 as [|[rb2 m2] R3]; [discriminate |].
    destruct rb2; discriminate.
  - (* false, B2, C *)
    exfalso. destruct L as [|[lb0 m0] L']; [eapply pb_goL_ne_sn; exact Hstep |].
    destruct lb0; try discriminate.
    + destruct (N.eqb m0 0); [discriminate |].
      destruct R as [|[rb0 mr] R']; [discriminate |].
      destruct rb0; try discriminate.
      destruct (N.eqb mr 0); discriminate.
    + destruct R as [|[rb0 mr] R']; [discriminate |].
      destruct rb0; discriminate.
  - (* false, B2, E *)
    exfalso. destruct R as [|[rb0 mr] R']; [discriminate |].
    destruct rb0; discriminate.
  - (* false, B3, C *)
    exfalso. destruct R as [|[rb0 mr] R']; [discriminate |].
    destruct rb0; discriminate.
  - (* false, B3, E *)
    exfalso. destruct R as [|[rb0 mr0] R1]; [eapply pb_goR_ne_sn; exact Hstep |].
    destruct rb0; try (eapply pb_goR_ne_sn; exact Hstep).
    destruct R1 as [|[rb1 mr1] R2]; [discriminate |].
    destruct rb1; discriminate.
Qed.

(* ------------------------------------------------------------------ *)
(* Section 6: runPowB Soundness, Part B Certificate & Final Halting   *)
(* ------------------------------------------------------------------ *)

Lemma runPowB_mid_sound : forall fEnc fAdv k s s',
  400 <= N.of_nat fEnc -> 150 <= N.of_nat fAdv ->
  Sim s -> runPowB fEnc fAdv k (Some s) = Some (Some s') -> Sim s'.
Proof.
  intros fEnc fAdv k. induction k as [|k' IH]; intros s s' HfE HfA Hs H.
  - cbn [runPowB] in H. exact (pb_stepRLE_sound fEnc fAdv s s' HfE HfA Hs H).
  - cbn [runPowB] in H.
    destruct (runPowB fEnc fAdv k' (Some s)) as [[sm|]|] eqn:H1; try discriminate.
    exact (IH sm s' HfE HfA (IH s sm HfE HfA Hs H1) H).
Qed.

Lemma partB_end_sound : forall fEnc fAdv k st0,
  400 <= N.of_nat fEnc -> 150 <= N.of_nat fAdv ->
  Sim st0 -> checkPartB_gen fEnc fAdv k st0 = true -> CanHalt bzStart58032.
Proof.
  intros fEnc fAdv k st0 HfE HfA Hs0 Hchk.
  unfold checkPartB_gen in Hchk.
  assert (Hrun : runPowB fEnc fAdv k (Some st0) = Some None).
  { destruct (runPowB fEnc fAdv k (Some st0)) as [[?|]|]; try discriminate; reflexivity. }
  clear Hchk. revert st0 Hs0 Hrun.
  induction k as [|k' IH]; intros s Hs H.
  - cbn [runPowB] in H. exact (pb_stepRLE_halt fEnc fAdv s Hs H).
  - cbn [runPowB] in H.
    destruct (runPowB fEnc fAdv k' (Some s)) as [[sm|]|] eqn:H1; try discriminate.
    + exact (IH sm (runPowB_mid_sound fEnc fAdv k' s sm HfE HfA Hs H1) H).
    + exact (IH s Hs H1).
Qed.

Lemma sim_ckpt0 : JumpsValidB jsAll -> Sim ckpt0.
Proof.
  intros Hjs. exists 5, 0.
  cbn [ckpt0 pb_L pb_cur pb_R pb_d pb_q pb_aux a_ex a_mw a_mv a_js].
  repeat apply conj.
  - change (2 ^ 5) with 32. lia.
  - intros _; split; reflexivity.
  - intros H; discriminate.
  - exact Hjs.
  - change (rleToBlks initR) with (snd (fst (fst (snd bzStart58032)))).
    exact (reach_refl bzStart58032).
Qed.

Lemma checkPartB_ok : checkPartB_gen 400 150 16 ckpt0 = true.
Proof. vm_cast_no_check (eq_refl true). Qed.

Theorem can_halt : CanHalt bzStart58032.
Proof.
  exact (partB_end_sound 400%nat 150%nat 16%nat ckpt0 ltac:(clear; lia) ltac:(clear; lia) (sim_ckpt0 jsAll_valid) checkPartB_ok).
Qed.

Theorem halt_internal : halts tm c0.
Proof.
  exact (canHalt_to_halts can_halt).
Qed.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).

End Internal.

Theorem halt : halts tm c0.
Proof.
  exact Internal.halt_internal.
Qed.
