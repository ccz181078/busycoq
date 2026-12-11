(* Loop4Mono, PR #136. Physical block/carry lemmas adapted from the PR.
   There is no tape oracle, jump certificate, or inexact left counter.
   A low-bit segment can be reused with any high part until it would
   overshoot the finite right counter. *)
From Coq Require Import Bool List Lists.Streams PeanoNat NArith PArith ZArith ZifyN Lia String FSets.FMapPositive.
From BusyCoq Require Import Individual62 Helper.
Import ListNotations.
Set Default Goal Selector "!".
Local Unset Lia Cache. Local Unset Nia Cache.
Module TM136.
Local Open Scope N_scope.
Definition tm := Eval compute in (TM_from_str "1RB1LD_1LC0RE_1LA1RC_0LC0LA_0RF0RC_---0RB").
Arguments tm _ : simpl never.

Definition opt_bind {X Y : Type} (o : option X) (f : X -> option Y) : option Y :=
  match o with
  | None => None
  | Some x => f x
  end.

Lemma N_pow2_pos : forall k : N, 0 < 2 ^ k.
Proof. intros k. apply N.neq_0_lt_0, N.pow_nonzero. lia. Qed.

Lemma N_pow2_neq0 : forall k : N, 2 ^ k <> 0.
Proof. intros k. pose proof (N_pow2_pos k). lia. Qed.

Lemma N_pow2_add : forall a b : N, 2 ^ (a + b) = 2 ^ a * 2 ^ b.
Proof. intros a b. apply N.pow_add_r. Qed.

Lemma N_pow2_succ : forall k : N, 2 ^ (k + 1) = 2 * 2 ^ k.
Proof. intros k. rewrite N_pow2_add. change (2 ^ 1) with 2. lia. Qed.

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

Lemma N_mul_add_mod_l : forall m q a : N, m <> 0 -> (m * q + a) mod m = a mod m.
Proof. intros m q a _. rewrite N.add_comm, N.mul_comm. apply N.Div0.mod_add. Qed.

Lemma N_mul_add_div_l : forall m q a : N, m <> 0 -> (m * q + a) / m = q + a / m.
Proof. intros m q a Hm. rewrite N.add_comm, N.mul_comm, N.div_add; [lia | exact Hm]. Qed.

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

Inductive Blk : Set := B0 | B1 | B2 | B3.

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

Lemma encodeBlks_realignOdd : forall (bs : list Blk) (c : Sym),
  (c :: encodeBlks bs) *> const S0 = encodeBlks (realignOdd c bs) *> const S0.
Proof.
  induction bs as [|b bs IH]; intros c.
  - destruct c; cbn; rewrite <- const_unfold; reflexivity.
  - cbn. rewrite blkHi_mkBlk, blkLo_mkBlk.
    f_equal. f_equal. apply IH.
Qed.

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

Definition lcCell (b : bool) : list Sym :=
  if b then [S0; S1; S0] else [S0; S0; S0].

Fixpoint leftCounter_nat (w : nat) (v : N) : list Sym :=
  match w with
  | O => [S0; S1]
  | S w' => lcCell (N.odd v) ++ leftCounter_nat w' (N.div2 v)
  end.

Definition leftCounter (w v : N) : list Sym :=
  leftCounter_nat (N.to_nat w) v.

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

Definition bzStart58032 : BZCfg :=
  (Some (5, 0), ([], B1,
    [B3; B2; B3; B2; B3; B2; B3; B3; B3; B3; B3; B2; B2; B2; B3; B3; B2; B3; B3; B2;
     B2; B2; B2; B3; B2; B3; B2; B3; B2; B3; B2; B3; B2; B2; B2; B2; B3; B3],
    false, E)).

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

Definition check_prefix58032 : bool :=
  match run58032 start462 with
  | Some s => state462_eqb s (decodeBZ bzStart58032)
  | None => false
  end.

Lemma check_prefix58032_ok : check_prefix58032 = true.
Proof. native_check_eq. Qed.

Lemma prefix_reach : c0 -[ tm ]->* to_cfg (decodeBZ bzStart58032).
Proof.
  pose proof check_prefix58032_ok as H. unfold check_prefix58032 in H.
  destruct (run58032 start462) as [s|] eqn:E; [|discriminate].
  apply state462_eqb_spec in H. subst s.
  rewrite <- to_cfg_start462. apply run58032_sound. exact E.
Qed.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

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

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).

Ltac solve_steps :=
  repeat (
    first
      [ apply evstep_refl
      | eapply evstep_step; [eapply step462_sound; reflexivity |];
        cbn [stepLF stepRF st_q st_hd st_l st_r] ]).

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

Lemma bzStart58032_valid : BZValid bzStart58032.
Proof. cbn. lia. Qed.

(* The right port is an unknown binary suffix. A scan entering that
   port in state C returns in D and increments its number. No other
   exit is assumed to return. *)
Definition attach (z:ZipCfg) (r:list Blk) : ZipCfg :=
  let '(l,b,s,d,q):=z in (l,b,s++r,d,q).
Definition localStep (z:ZipCfg) : option (ZipCfg*N) :=
  let '(l,b,r,d,q):=z in
  match blkStep b d q with
  | Some(true,q',b')=>match r with
    | c::s=>Some((b'::l,c,s,false,q'),0)
    | []=>match q' with C=>Some((l,b',[],true,D),1) | _=>None end end
  | Some(false,q',b')=>match l with
    | c::s=>Some((s,c,b'::r,true,q'),0) | _=>None end
  | None=>None end.
Lemma localStep_ok z u a : localStep z=Some(u,a) -> forall n h,h+a<2^n ->
  ZipStar (attach z (encodeModeA n h)) (attach u (encodeModeA n (h+a))).
Proof.
  destruct z as [[[[l b] r] d] q]. unfold localStep.
  destruct (blkStep b d q) as [[[[|] q'] b']|] eqn:E; [| |discriminate].
  - destruct r as [|c s].
    + destruct q'; try discriminate. injection 1 as <- <-. intros n h H; cbn [attach app].
      assert (Z:0<n) by (destruct (N.eq_dec n 0) as [->|]; [change (h+1<1) in H|]; lia).
      replace n with ((n-1)+1) in * by lia.
      rewrite encodeModeA_succ at 1. eapply zipR; [exact E|].
      pose proof (zip_inc (n-1) h b' l [] H) as T. now rewrite !app_nil_r in T.
    + injection 1 as <- <-. intros n h H. rewrite N.add_0_r.
      eapply zst_one,zs_moveR,E.
  - destruct l as [|c s]; [discriminate|]. injection 1 as <- <-.
    intros n h H. rewrite N.add_0_r. eapply zst_one,zs_moveL,E.
Qed.
Definition output (z:ZipCfg) : option (list Blk) :=
  match z with ([],B1,r,true,A)=>Some r | _=>None end.
Definition returned r : ZipCfg := ([],B1,r,true,A).
Lemma output_ok z r : output z=Some r -> z=returned r.
Proof. destruct z as [[[[[|b l] c] s] d] q]; destruct c,d,q; cbn [output]; try discriminate.
  injection 1 as <-. reflexivity. Qed.
(* Binary fuel bounds work without constructing a quadratic unary fuel
   for a walk which frequently exits after just a handful of blocks. *)
Definition peek1 (u:ZipCfg*N) : (ZipCfg*N)+option (list Blk*N) :=
  let '(z,c):=u in match output z with Some r=>inr (Some (r,c)) | None=>
    match localStep z with Some (t,a)=>inl (t,c+a) | None=>inr None end end.
Definition observeRun f z c := match Eqb.N_iter_until peek1 (inl (z,c)) f with
  |inr v=>v |inl _=>None end.
Lemma observeRun_ok f z c r e : observeRun f z c=Some (r,e) ->
  forall n h,h+e<2^n -> ZipStar (attach z (encodeModeA n (h+c)))
                                 (attach (returned r) (encodeModeA n (h+e))).
Proof.
  set (P:=fun (u:ZipCfg*N)=>forall n h,h+snd u<2^n ->
    ZipStar (attach z (encodeModeA n (h+c))) (attach (fst u) (encodeModeA n (h+snd u)))).
  set (Q:=fun (o:option (list Blk*N))=>match o with Some (r,c)=>P (returned r,c)|_=>True end).
  assert (A:forall u,P u -> match peek1 u with inl t=>P t|inr v=>Q v end).
  { intros [u a] H; cbn [peek1]. destruct (output u) eqn:O.
    - now apply output_ok in O as ->.
    - destruct (localStep u) as [[t b]|] eqn:E; [|exact I].
      intros n h B. cbn [fst snd] in *.
      eapply zst_trans; [apply H; cbn; lia|]. rewrite N.add_assoc.
      apply (localStep_ok _ _ _ E); lia. }
  pose proof (@Eqb.N_iter_until_spec _ _ peek1 (inl (z,c)) f P Q A
    ltac:(intros n h B; constructor)) as H.
  unfold observeRun; destruct (Eqb.N_iter_until _ _ _) as [u|[[v g]|]]; try discriminate.
  injection 1 as <- <-. exact H.
Qed.
Definition port k x := match observeRun (16*(k+1)*(k+1))
  ([],B1,encodeModeA k x,false,E) 0 with
  | Some(r,c)=>let '(w,y,s):=splitModeA r in match s with
    | []=>if w=?k then Some(c*2^k+y) else None | _=>None end
  | _=>None end.

(* Use the physical meaning of one right bounce, not a second reference
   arithmetic interpreter for the same machine. *)
Inductive ReachA (n:N) : N -> N -> N -> Prop :=
| ReachA_refl x : ReachA n x x 0
| one_bounce x y : RightBlockBounce (encodeModeA n x) (encodeModeA n y) -> ReachA n x y 1
| ReachA_trans x y z a b : ReachA n x y a -> ReachA n y z b -> ReachA n x z (a+b).
Definition ModReach k x y c := forall n,k<=n -> forall h,h*2^k+y<2^n ->
  ReachA n (h*2^k+x) (h*2^k+y) c.
Lemma port_ok k x y : x<2^k -> port k x=Some y -> ModReach k x y 1.
Proof.
  intro X; unfold port. destruct (observeRun _ _ _) as [[r c]|] eqn:E; [|discriminate].
  pose proof (splitModeA_sound r) as S. destruct (splitModeA r) as [[w v] s].
  destruct s; [|discriminate]. cbn [fst snd] in S; rewrite app_nil_r in S.
  destruct (N.eqb_spec w k) as [->|]; [|discriminate]. injection 1 as <-.
  intros n K h L. replace n with (k+(n-k)) in L |- * by lia.
  rewrite N.pow_add_r in L. destruct S as [V <-].
  replace (h*2^k+(c*2^k+v)) with (v+2^k*(h+c)) by ring.
  replace (h*2^k+x) with (x+2^k*h) by ring. apply one_bounce.
  rewrite !encodeModeA_add_mul by assumption.
  pose proof (observeRun_ok _ _ _ _ _ E) as T.
  specialize (T (n-k) h ltac:(nia)). now rewrite N.add_0_r in T.
Qed.
(* The left number has a leading sentinel: w binary digits v encode
   2^w+v. Even an overflow is therefore just addition, not a new phase. *)
Definition lcCode w v:=2^w+v.
Definition unpack z := let w:=N.log2 z in (w,z-2^w).
Lemma unpack_ok z : 0<z -> snd (unpack z)<2^fst (unpack z) /\
  lcCode (fst (unpack z)) (snd (unpack z))=z.
Proof.
  intros P; unfold unpack,lcCode; cbn [fst snd]. pose proof (N.log2_spec z P) as [L U].
  rewrite N.pow_succ_r' in U; lia.
Qed.
Lemma pack_id w v : v<2^w -> unpack (lcCode w v)=(w,v).
Proof.
  intros V; unfold unpack,lcCode.
  rewrite (N.log2_unique (2^w+v) w ltac:(lia) ltac:(rewrite N.pow_succ_r'; lia)). f_equal; lia.
Qed.
Definition advanceLC w v b := unpack (lcCode w v+b).
Lemma left_one w v : v<2^w -> incLC w v=advanceLC w v 1.
Proof.
  intros V. unfold incLC,advanceLC; destruct (N.ltb_spec (v+1) (2^w)).
  - replace (lcCode w v+1) with (lcCode w (v+1)) by (unfold lcCode; lia). now rewrite pack_id.
  - replace (lcCode w v+1) with (lcCode (w+1) 0) by (unfold lcCode; rewrite N_pow2_succ; lia).
    rewrite pack_id; [reflexivity|apply N_pow2_pos].
Qed.
Lemma family_run n x y b (H:ReachA n x y b) : forall w v s,v<2^w ->
  let '(w',v'):=advanceLC w v b in v'<2^w' /\
  to_cfg (decodeBZ (Some(w,v),([],B1,encodeModeA n x++s,false,E))) -[tm]->*
  to_cfg (decodeBZ (Some(w',v'),([],B1,encodeModeA n y++s,false,E))).
Proof.
  induction H; intros w v s V.
  - unfold advanceLC; rewrite N.add_0_r,pack_id by assumption. split; [exact V|constructor].
  - rewrite <-left_one by assumption.
    specialize (ZipStar_app_right s _ _ H) as B.
    specialize (rightBounce_evstep w v _ _ V B) as R.
    destruct (wallReflect_evstep w v (encodeModeA n y++s) V) as [U T].
    destruct (incLC w v) as [w' v']; split; [exact U|eapply evstep_trans; eassumption].
  - specialize (IHReachA1 w v s V). unfold advanceLC in *.
    pose proof (N_pow2_pos w).
    pose proof (unpack_ok (lcCode w v+a) ltac:(unfold lcCode; lia)) as G.
    destruct (unpack (lcCode w v+a)) as [u t]; cbn [fst snd] in G; destruct G as [U E].
    destruct IHReachA1 as [_ R]. specialize (IHReachA2 u t s U). rewrite E,<-N.add_assoc in IHReachA2.
    destruct (unpack (lcCode w v+(a+b))) as [w' v']; destruct IHReachA2; split;
      [assumption|eapply evstep_trans; eassumption].
Qed.

(* One jump records a displacement of the right number, and how many
   increments the left counter receives. All counts are exact. *)
Record leap := Lp { dx:N; ticks:N }.
Definition stay := Lp 0 0.
Definition join a b := Lp (dx a+dx b) (ticks a+ticks b).
Definition high K x j := ModReach K x (x+dx j) (ticks j).
Definition inside len x j := ReachA len x (x+dx j) (ticks j).
Definition low K x := N.land x (N.ones K).
(* Hashing here is a performance choice only. Values are kept in a
   collision bucket, and checked against both the width and the residue.
   Keeping the cache across wall visits avoids re-proving the same walk. *)
Definition key k r := N.succ_pos ((r+239*k) mod 65521).
Definition cell := (N*N*leap)%type.
Definition store := PositiveMap.t (list cell).
Definition empty := PositiveMap.empty (list cell).
Definition bucket i (m:store) := match PositiveMap.find i m with Some s=>s|_=>[] end.
Fixpoint lookup k r (s:list cell) : option leap := match s with
  | []=>None | (k',r',a)::t=>if ((k=?k') && (r=?r'))%bool then Some a else lookup k r t end.
Definition valid (m:store) := forall i k r a,In (k,r,a) (bucket i m) -> high k r a.
Lemma empty_valid : valid empty.
Proof. intros i k r a; unfold bucket,empty; rewrite PositiveMap.gempty; easy. Qed.
Lemma lookup_ok k r s a : lookup k r s=Some a -> In (k,r,a) s.
Proof.
  induction s as [|[[u v] b] s IH]; cbn; [discriminate|].
  destruct (N.eqb_spec k u), (N.eqb_spec r v); cbn; subst; try (intro E; right; now apply IH).
  now injection 1 as <-; left.
Qed.
Definition save i k r a m := PositiveMap.add i ((k,r,a)::bucket i m) m.
Lemma save_valid i k r a m : valid m -> high k r a -> valid (save i k r a m).
Proof.
  intros M H j u v b; unfold save,bucket. destruct (Pos.eq_dec j i) as [->|D].
  - rewrite PositiveMap.gss. intros [E|E]; [injection E as <- <- <-; exact H|apply (M i _ _ _ E)].
  - rewrite PositiveMap.gso by congruence; apply (M j).
Qed.
Definition proc := N -> store -> leap*store.
Definition spec (P:N->leap->Prop) (f:proc) := forall x m, valid m ->
  let '(a,m'):=f x m in valid m' /\ P x a.
Definition monoid (P:N->leap->Prop) :=
  (forall x,P x stay) /\ forall x a b,P x a -> P (x+dx a) b -> P x (join a b).
Lemma high_monoid k : monoid (high k).
Proof.
  split.
  - intros x n L h G. cbn [stay dx ticks] in *; rewrite N.add_0_r. apply ReachA_refl.
  - intros x [a b] [c d] A B n L h G. specialize (A n L h); specialize (B n L h).
    cbn [join dx ticks] in *.
    replace (x+(a+c)) with ((x+a)+c) in * by lia.
    eapply ReachA_trans; [apply A; lia|apply B,G].
Qed.
Lemma inside_monoid n : monoid (inside n).
Proof.
  split.
  - intro x. unfold inside. cbn [dx ticks stay]. rewrite N.add_0_r; apply ReachA_refl.
  - intros x [a b] [c d] A B. unfold inside in *; cbn [join dx ticks] in *.
    rewrite N.add_assoc. eapply ReachA_trans; eassumption.
Qed.
Lemma low_high k x a : high k (low k x) a -> high k x a.
Proof.
  unfold high,low; rewrite N.land_ones. intros H l L h B.
  pose proof (N.div_mod x (2^k) ltac:(apply N.pow_nonzero; discriminate)) as E.
  specialize (H l L (h+x/2^k)). rewrite N.mul_add_distr_r in H.
  rewrite N.mul_comm in E. replace (h*2^k+x) with (h*2^k+x/2^k*2^k+x mod 2^k) by lia.
  replace (h*2^k+(x+dx a)) with (h*2^k+x/2^k*2^k+(x mod 2^k+dx a)) by lia.
  apply H; lia.
Qed.
Lemma high_up k x a : high k x a -> high (k+1) x a.
Proof.
  intros H n L h B. rewrite N.pow_add_r in B |- *.
  change (2^1) with 2 in B |- *.
  rewrite (N.mul_comm (2^k) 2),N.mul_assoc in B |- *.
  apply H; [lia|exact B].
Qed.
Lemma high_inside k n x a : k<=n -> x+dx a<2^n -> high k x a -> inside n x a.
Proof.
  intros L B H. specialize (H n L 0). rewrite !N.mul_0_l,!N.add_0_l in H. exact (H B).
Qed.
(* A cache miss and even a hash collision can only cost time: a hit
   checks the stored width and residue before using its sound segment. *)
Definition remember (k:N) (f:proc) : proc := fun x m =>
  let r:=low k x in let i:=key k r in match lookup k r (bucket i m) with
  | Some a=>(a,m) | None=>let '(a,s):=f r m in (a,save i k r a s) end.
Lemma remember_ok k f : spec (high k) f -> spec (high k) (remember k f).
Proof.
  intros F x m M; unfold remember; set (r:=low k x); set (i:=key k r).
  destruct (lookup k r (bucket i m)) as [a|] eqn:E.
  - split; [exact M|apply low_high,(M i),lookup_ok,E].
  - specialize (F r m M); destruct (f r m) as [b s]; destruct F.
    split; [apply save_valid|apply low_high]; assumption.
Qed.
(* Materialize the 256 common windows by executing the machine itself.
   A failed short observation asks for more bits; it is not a rule
   about all possible high parts. *)
Inductive memo8 := Leaf (y:option N) | Fork (l r:memo8).
Fixpoint table8 (k:nat) p d := match k with
  | O=>Leaf (port 8 p)
  | S n=>Fork (table8 n p (2*d)) (table8 n (p+d) (2*d)) end.
Fixpoint fetch8 t x := match t with Leaf y=>y | Fork l r=>
  fetch8 (if N.odd x then r else l) (N.div2 x) end.
Lemma fetch_sound k : forall p d x,x<2^N.of_nat k ->
  fetch8 (table8 k p d) x=port 8 (p+d*x).
Proof.
  induction k as [|k IH]; intros p d x B; cbn [table8 fetch8].
  - change (x<1) in B. replace x with 0 by lia. now rewrite N.mul_0_r,N.add_0_r.
  - rewrite Nat2N.inj_succ,N.pow_succ_r' in B.
    pose proof (N.div2_odd x) as X. destruct (N.odd x); cbn [N.b2n] in X.
    all: rewrite IH by lia; f_equal; nia.
Qed.
Definition small := table8 8 0 1.
Definition observe k r := if k=?8 then fetch8 small r else port k r.
Lemma observe_ok k r y : r<2^k -> observe k r=Some y -> ModReach k r y 1.
Proof.
  intros B. unfold observe. destruct (N.eqb_spec k 8) as [->|].
  - unfold small; rewrite fetch_sound by exact B. change (0+1*r) with (1*r).
    rewrite N.mul_1_l; now apply port_ok.
  - now apply port_ok.
Qed.
Lemma wider w k x a : w<=k -> high w x a -> high k x a.
Proof.
  intros W H n K h B. replace k with ((k-w)+w) in B |- * by lia.
  rewrite N.pow_add_r,N.mul_assoc in B |- *. apply H; [lia|assumption].
Qed.
Fixpoint peek f k j x := let w:=N.min j k in let r:=low w x in
  let more:=fun _ : unit=>match f with O=>stay|S i=>if w=?k then stay else peek i k (j+j) x end in
  match observe w r with
  | Some y=>if r<?y then Lp (y-r) 1 else more tt | None=>more tt end.
Lemma peek_ok f : forall k j x,high k x (peek f k j x).
Proof.
  induction f as [|f IH]; intros k j x; cbn [peek]; set (w:=N.min j k); set (r:=low w x);
    destruct (observe w r) as [y|] eqn:E; try destruct (N.ltb_spec r y);
    try destruct (w=?k); try apply (proj1 (high_monoid _)); try apply IH.
  all: apply (wider w); [apply N.le_min_r|apply low_high];
    unfold high; cbn [dx ticks]; fold r; replace (r+(y-r)) with y by lia;
    apply observe_ok; [unfold r,low; rewrite N.land_ones; apply N.mod_lt,N.pow_nonzero; discriminate|exact E].
Qed.
Definition scalar k x := if N.odd x then peek 8 k 8 x else stay.
Lemma scalar_all k x : high k x (scalar k x).
Proof. unfold scalar; destruct (N.odd x); [apply peek_ok|apply (proj1 (high_monoid _))]. Qed.
Lemma scalar_ok k x : 9<=k -> high k x (scalar k x).
Proof. intros _; apply scalar_all. Qed.
Definition actual n x := let a:=scalar n x in if x+dx a <? 2^n then a else stay.
Lemma actual_ok n x : inside n x (actual n x).
Proof. unfold actual; destruct (N.ltb_spec (x+dx (scalar n x)) (2^n)).
  - apply (high_inside n); [lia|assumption|apply scalar_all].
  - apply (proj1 (inside_monoid _)).
Qed.
Definition idle : proc := fun _ m=>(stay,m).
Definition dropflag (r:leap*bool*store) : leap*store := (fst (fst r),snd r).
Lemma drop_ok (P:N->leap->Prop) x r :
  (let '(a,_,m):=r in valid m /\ P x a) ->
  (let '(a,m):=dropflag r in valid m /\ P x a).
Proof. now destruct r as [[a s] m]. Qed.
(* Each pass takes one child leap, then one local step. The flag says
   the local step refused; at the finite edge, stop at the last level
   that fits rather than assuming that an overflowing leap is usable. *)
Fixpoint burst (fuel:nat) (gate:N->leap->bool) (child:proc) (one:N->leap)
  (x:N) (m:store) : leap*bool*store := match fuel with
  | O=>(stay,false,m)
  | S n=>let '(a,m1):=child x m in if gate x a then
    let b:=one (x+dx a) in if ticks b=?0 then (a,true,m1) else
    let c:=join a b in let '(e,s,m2):=burst n gate child one (x+dx c) m1 in
    (join c e,s,m2) else (stay,false,m1) end.
Lemma burst_ok P gate f g :
  monoid P -> spec (fun x a=>gate x a=true -> P x a) f ->
  (forall x,P x (g x)) -> forall n x m,valid m ->
  let '(a,_,m'):=burst n gate f g x m in valid m' /\ P x a.
Proof.
  intros [Z J] F G n. induction n as [|n IH]; intros x m M; cbn [burst]; [auto|].
  specialize (F x m M); destruct (f x m) as [a m']; destruct F as [V A].
  destruct (gate x a) eqn:B; [specialize (A eq_refl)|auto].
  destruct (ticks (g (x+dx a)) =? 0); [auto|].
  set (c:=join a (g (x+dx a))). specialize (IH (x+dx c) m' V).
  destruct (burst n gate f g (x+dx c) m') as [[e s] m2]; destruct IH.
  split; [assumption|apply J; [unfold c; apply J; auto|assumption]].
Qed.
Definition every (_:N) (_:leap):=true.
Fixpoint lane (d:nat) k : proc := remember k (fun x m=>dropflag
  (match d with
   | O=>burst 256 every idle (scalar k) x m
   | S e=>burst 32 every (lane e (k-1)) (scalar k) x m end)).
Lemma lane_ok d : forall k,k=9+N.of_nat d -> spec (high k) (lane d k).
Proof.
  induction d as [|e IH]; intros k K; cbn [lane]; apply remember_ok; intros x m M;
    apply drop_ok.
  - apply burst_ok; [apply high_monoid| |intro; apply scalar_ok; lia|assumption].
    intros u s V; split; [assumption|intros _; apply (proj1 (high_monoid _))].
  - apply burst_ok; [apply high_monoid| |intro; apply scalar_ok; lia|assumption].
    intros u s V. specialize (IH (k-1) ltac:(lia) u s V).
    destruct (lane e (k-1) u s) as [a m']; destruct IH as [W H]; split; [exact W|].
    intros _. replace k with ((k-1)+1) by lia. now apply high_up.
Qed.
Definition fit len x a := x+dx a <? N.shiftl 1 len.
Definition last n := fun x m=> dropflag (burst 256 every idle (actual n) x m).
Lemma last_ok n : spec (inside n) (last n).
Proof.
  intros x m M. apply drop_ok,burst_ok; [apply inside_monoid| |apply actual_ok|assumption].
  intros y s V; split; [assumption|intros _; apply (proj1 (inside_monoid _))].
Qed.
Fixpoint descend (d:nat) k n : proc := fun x m =>
  let '(a,stop,m1):=burst 32 (fit n) (lane d k) (actual n) x m in
  if stop then (a,m1) else
    let '(b,m2):=match d with O=>last n | S e=>descend e (k-1) n end (x+dx a) m1 in
    (join a b,m2).
Lemma finite_pass d k n : k=9+N.of_nat d -> k<=n -> forall x m,valid m ->
  let '(a,_,s):=burst 32 (fit n) (lane d k) (actual n) x m in valid s /\ inside n x a.
Proof.
  intros K L. apply burst_ok; [apply inside_monoid| |apply actual_ok].
  intros x m M. specialize (lane_ok d k K x m M) as H.
  destruct (lane d k x m) as [a s]; destruct H as [V A]; split; [exact V|].
  unfold fit. rewrite N.shiftl_mul_pow2,N.mul_1_l; intro B; apply N.ltb_lt in B.
  now apply (high_inside k).
Qed.
Lemma descend_ok d : forall k n,k=9+N.of_nat d -> k<=n -> spec (inside n) (descend d k n).
Proof.
  induction d as [|d IH]; intros k n K L x m M; cbn [descend];
    pose proof (finite_pass _ k n K L x m M) as H;
    destruct (burst _ _ _ _ x m) as [[a s] m1]; destruct H as [V A];
    destruct s; try (split; assumption).
  - pose proof (last_ok n (x+dx a) m1 V) as H.
    destruct (last n (x+dx a) m1) as [b m2]; destruct H; split; [assumption|].
    eapply (proj2 (inside_monoid n)); eassumption.
  - specialize (IH (k-1) n ltac:(lia) ltac:(lia) (x+dx a) m1 V).
    destruct (descend d (k-1) n (x+dx a) m1) as [b m2]; destruct IH; split; [assumption|].
    eapply (proj2 (inside_monoid n)); eassumption.
Qed.
Definition sweep n : proc := fun x m=>if N.odd x then
  if n<?9 then last n x m else descend (N.to_nat (n-9)) n n x m else (stay,m).
Lemma sweep_ok n : spec (inside n) (sweep n).
Proof.
  intros x m M; unfold sweep; destruct (N.odd x); [|split; [exact M|apply (proj1 (inside_monoid _))]].
  destruct (N.ltb_spec n 9); [apply last_ok,M|apply descend_ok; lia || assumption].
Qed.
(* Between right-counter sweeps the machine really is small: two lists
   of two-bit blocks and the exact left counter suffice. *)
Definition wall w v (r:list Blk) : BZCfg := (Some(w,v),([],B1,r,false,E)).
Definition green c c' := BZValid c' /\ to_cfg (decodeBZ c) -[tm]->* to_cfg (decodeBZ c').
Definition stops c := exists ch,to_cfg (decodeBZ c) -[tm]->* ch /\ halted tm ch.
Definition follows c (s:option BZCfg) := match s with Some t=>green c t|None=>stops c end.
Lemma raw_ok c : BZValid c -> follows c (abzBlockStep c).
Proof.
  intros V. destruct (abzBlockStep_sound c V) as [A B].
  destruct (abzBlockStep c); [apply A|apply B]; reflexivity.
Qed.
Definition answer w v r a := let '(n,x,s):=splitModeA r in
  if ticks a=?0 then abzBlockStep (wall w v r) else
  Some (Some (advanceLC w v (ticks a)),([],B1,encodeModeA n (x+dx a)++s,false,E)).
Definition aim r := fst (splitModeA r).
Lemma answer_ok w v r a : v<2^w -> inside (fst (aim r)) (snd (aim r)) a ->
  follows (wall w v r) (answer w v r a).
Proof.
  intros V; unfold aim,answer. pose proof (splitModeA_sound r) as S.
  destruct (splitModeA r) as [[n x] s]; cbn [fst snd] in *; destruct S as [X <-].
  intro H; destruct (ticks _ =? 0); [apply raw_ok,V|].
  pose proof (family_run _ _ _ _ H w v s V) as A.
  destruct (advanceLC w v (ticks a)); exact A.
Qed.
Definition atRight w v r m := let '(n,x):=aim r in let '(a,s):=sweep n x m in (answer w v r a,s).
Definition boundary w v r m : option BZCfg*store := match r with
  | B2::B3::B1::s=>(Some (wall (w+2) (4*v) s),m)
  | B2::B3::s=>(Some (wall (w+1) (2*v) (realignOdd S1 s)),m)
  | _=>atRight w v r m end.
Definition output_valid c (out:option BZCfg*store) := valid (snd out) /\ follows c (fst out).
Lemma boundary_ok w v r m : v<2^w -> valid m -> output_valid (wall w v r) (boundary w v r m).
Proof.
  intros V M; destruct (absorbBC_sound w v V) as [A B]. unfold boundary.
  assert (Z:forall s,output_valid (wall w v s) (atRight w v s m)).
  { intro s; unfold atRight. destruct (aim s) as [n x] eqn:E. pose proof (sweep_ok n x m M) as P.
    destruct (sweep n x m) as [a t], P as [W H]. split; [exact W|apply answer_ok; [assumption|now rewrite E]]. }
  repeat match goal with |- output_valid _ (match ?r with _ => _ end) => destruct r end;
    first [split; [exact M|apply A] | split; [exact M|apply B] | apply Z].
Qed.
Definition run1 (c:BZCfg) (m:store) := match c with
  | (Some(w,v),([],B1,r,false,E))=>boundary w v r m
  | (Some(w,v),([],B1,r,true,A))=>(Some (Some(incLC w v),([],B1,r,false,E)),m)
  | _=>(abzBlockStep c,m) end.
Lemma run1_ok c m : BZValid c -> valid m -> output_valid c (run1 c m).
Proof.
  destruct c as [[[w v]|] [[[[l b] r] d] q]]; [destruct l as [|b' l]|];
    try (intros V M; split; [exact M|apply raw_ok,V]).
  destruct b,d,q; intros V M; first [apply boundary_ok; assumption|
    split; [exact M|first [apply raw_ok,V|apply wallReflect_evstep,V]]].
Qed.
Definition op (u:BZCfg*store) : (BZCfg*store)+unit :=
  let '(s,m):=run1 (fst u) (snd u) in match s with Some t=>inl (t,m)|None=>inr tt end.
Definition finished n := match Eqb.N_iter_until op (inl (bzStart58032,empty)) n with inr _=>true | _=>false end.
Lemma finished_ok n : finished n=true -> halts tm c0.
Proof.
  set (P:=fun u:BZCfg*store=>valid (snd u) /\ BZValid (fst u) /\ c0 -[tm]->* to_cfg (decodeBZ (fst u))).
  assert (H:forall u,P u -> match op u with inl t=>P t | inr _=>halts tm c0 end).
  { intros [c m] [M [V R]]. unfold op; cbn [fst snd] in *; pose proof (run1_ok c m V M) as A.
    destruct (run1 c m) as [[t|] s]; destruct A as [W A].
    - destruct A as [V' A]; split; [exact W|split; [exact V'|eapply evstep_trans; eassumption]].
    - destruct A as [z [S Z]]. eapply halts_evstep; [|exact R].
      eapply halts_evstep; [|exact S]. exists 0%nat,z; split; [constructor|exact Z]. }
  pose proof (@Eqb.N_iter_until_spec _ _ op (inl (bzStart58032,empty)) n P (fun _=>halts tm c0) H
    (conj empty_valid (conj bzStart58032_valid prefix_reach))) as A.
  unfold finished; destruct (Eqb.N_iter_until _ _ _); congruence.
Qed.

Theorem halt : halts tm c0.
Proof. apply (finished_ok 500000). native_check_eq. Qed.
End TM136.
