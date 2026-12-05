(** * F03 pair: left-stack algebra

    Port of the left-stack lemmas (the [*_alg] step lemmas and their
    helpers) of Google DeepMind's word-run reduction for
    1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0RB--- (cryptids PR 61, file
    BusyBeaver/BB6/Accelerations/WordRunReduction/
    M_1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0RBHHH.lean, Apache 2.0).  Lemma names follow Lean where possible. *)

From BusyCoq Require Import Eqv_F03_Defs Eqv_F03_Valid Eqv_F03_Frames.
Require Import List Lia PeanoNat Bool.
Import ListNotations.
Import F03D F03V F03F.

Module F03L.

Local Open Scope nat_scope.

Ltac elim_divmod :=
  repeat match goal with
  | H : context [?x mod ?k] |- _ =>
      lazymatch k with 0 => fail | _ => idtac end;
      let r := fresh "r" in let q := fresh "q" in
      pose proof (Nat.div_mod_eq x k); pose proof (Nat.mod_upper_bound x k ltac:(lia));
      set (r := x mod k) in *; set (q := x / k) in *; clearbody r q
  | |- context [?x mod ?k] =>
      lazymatch k with 0 => fail | _ => idtac end;
      let r := fresh "r" in let q := fresh "q" in
      pose proof (Nat.div_mod_eq x k); pose proof (Nat.mod_upper_bound x k ltac:(lia));
      set (r := x mod k) in *; set (q := x / k) in *; clearbody r q
  | H : context [?x / ?k] |- _ =>
      lazymatch k with 0 => fail | _ => idtac end;
      let r := fresh "r" in let q := fresh "q" in
      pose proof (Nat.div_mod_eq x k); pose proof (Nat.mod_upper_bound x k ltac:(lia));
      set (r := x mod k) in *; set (q := x / k) in *; clearbody r q
  | |- context [?x / ?k] =>
      lazymatch k with 0 => fail | _ => idtac end;
      let r := fresh "r" in let q := fresh "q" in
      pose proof (Nat.div_mod_eq x k); pose proof (Nat.mod_upper_bound x k ltac:(lia));
      set (r := x mod k) in *; set (q := x / k) in *; clearbody r q
  end.
Ltac dlia := elim_divmod; lia.

Lemma pow2_pos k : 1 <= 2 ^ k.
Proof. induction k; cbn; lia. Qed.

Lemma pow2_S k : 2 ^ (S k) = 2 * 2 ^ k.
Proof. reflexivity. Qed.

Lemma vst_one d : validSlTail [(O1, d)] = (d mod 2 =? 0).
Proof. reflexivity. Qed.
Lemma vst_O1 d f r : validSlTail ((O1, d) :: f :: r) = (d mod 2 =? 1) && validSlTail (f :: r).
Proof. reflexivity. Qed.
Lemma vst_O01 d f r : validSlTail ((O01, d) :: f :: r) = validSlTail (f :: r).
Proof. reflexivity. Qed.

Lemma mergedL_tail f L : mergedL (f :: L) -> mergedL L.
Proof. destruct f, L as [|[] ?]; cbn; tauto. Qed.

Lemma lenL_cons_O1 d L : lenL ((O1, d) :: L) = d + 1 + lenL L.
Proof. reflexivity. Qed.
Lemma lenL_cons_O01 d L : lenL ((O01, d) :: L) = 2 * (d + 1) + lenL L.
Proof. reflexivity. Qed.

Lemma validSlTail_props xs : mergedL xs -> validSlTail xs = true ->
  lenL xs mod 2 = 1 /\
  (forall d r, xs = (O1, d) :: r -> compSl xs mod 2 = 0 /\ compSl xs + 1 <= 2 ^ ((lenL xs - 1) / 2)) /\
  (forall d r, xs = (O01, d) :: r ->
     compSl xs mod 2 = 1 /\ 1 <= compSl xs /\ compSl xs < 2 ^ ((lenL xs - 1) / 2)).
Proof.
  induction xs as [|[t d] xs IH]; [discriminate|].
  intros Hm Hv.
  destruct xs as [|[t2 d2] xs].
  - clear IH. destruct t; cbn [validSlTail] in Hv; [|discriminate].
    apply Nat.eqb_eq in Hv. cbn [lenL frameLenL compSl].
    split; [dlia|]. split; [|intros ? ? E; discriminate].
    intros ? ? E. injection E as <- <-. split; [reflexivity|]. pose proof (pow2_pos ((d + 1 + 0 - 1) / 2)); lia.
  - assert (Hm2 := mergedL_tail _ _ Hm).
    destruct t; cbn [validSlTail] in Hv.
    + apply andb_prop in Hv as [Hodd Hv]. apply Nat.eqb_eq in Hodd.
      destruct (IH Hm2 Hv) as (Hb2 & _ & Ho01).
      destruct t2; [cbn in Hm; tauto|].
      destruct (Ho01 d2 xs eq_refl) as (Hc1 & Hc2 & Hc3).
      remember ((O01, d2) :: xs) as X.
      split; [rewrite lenL_cons_O1; dlia|].
      split; [|intros ? ? E; discriminate].
      intros ? ? E; injection E as <- <-.
      assert (Hc : compSl ((O1, d) :: X) = 2 ^ ((d + 1) / 2) * compSl X) by (subst X; reflexivity).
      rewrite Hc, lenL_cons_O1.
      replace ((d + 1) / 2) with (S ((d + 1) / 2 - 1)) by dlia.
      replace ((d + 1 + lenL X - 1) / 2) with (S ((d + 1) / 2 - 1) + (lenL X - 1) / 2) by dlia.
      rewrite (Nat.pow_add_r 2 (S ((d + 1) / 2 - 1)) ((lenL X - 1) / 2)), pow2_S.
      set (P := 2 ^ ((d + 1) / 2 - 1)). set (Q := 2 ^ ((lenL X - 1) / 2)).
      assert (1 <= P) by apply pow2_pos.
      split.
      * dlia.
      * nia.
    + destruct (IH Hm2 Hv) as (Hb2 & Ho1 & _).
      destruct t2; [|cbn in Hm; tauto].
      destruct (Ho1 d2 xs eq_refl) as (Hc1 & Hc2).
      remember ((O1, d2) :: xs) as X.
      split; [rewrite lenL_cons_O01; dlia|].
      split; [intros ? ? E; discriminate|].
      intros ? ? E; injection E as <- <-.
      assert (Hc : compSl ((O01, d) :: X) = 2 ^ (d + 1) * (compSl X + 1) - 1) by (subst X; reflexivity).
      rewrite Hc, lenL_cons_O01.
      replace ((2 * (d + 1) + lenL X - 1) / 2) with ((d + 1) + (lenL X - 1) / 2) by dlia.
      rewrite (Nat.pow_add_r 2 (d + 1) ((lenL X - 1) / 2)).
      assert (EP : 2 ^ (d + 1) = 2 * 2 ^ d) by (rewrite Nat.add_comm; reflexivity).
      rewrite EP. set (P := 2 ^ d). set (Q := 2 ^ ((lenL X - 1) / 2)).
      assert (1 <= P) by apply pow2_pos.
      assert (Hev : (2 * P * (compSl X + 1) - 1) = 2 * (P * (compSl X + 1) - 1) + 1) by nia.
      rewrite Hev. split; [|split]; [dlia|nia|nia].
Qed.

Lemma validSlStruct_props xs : mergedL xs -> validSlStruct xs = true ->
  lenL xs mod 2 = 1 /\ 7 <= lenL xs /\ compSl xs mod 2 = 1 /\ 1 <= compSl xs /\
  compSl xs < 2 ^ ((lenL xs - 1) / 2).
Proof.
  intros Hm Hv. destruct xs as [|[[] d1] [|f2 r2]]; try discriminate.
  cbn [validSlStruct] in Hv. apply andb_prop in Hv as [Hv H7]. apply Nat.leb_le in H7.
  assert (Hv' : validSlTail ((O01, d1) :: f2 :: r2) = true) by exact Hv.
  destruct (validSlTail_props _ Hm Hv') as (Hb & _ & H01).
  destruct (H01 _ _ eq_refl) as (? & ? & ?). auto.
Qed.


Lemma pushO01Cnt_props q X d0 f1 r1 :
  X = (O01, d0) :: f1 :: r1 -> mergedL X -> validSlTail (f1 :: r1) = true -> isEpL X = false ->
  mergedL (pushO01Cnt q X) /\ isEpL (pushO01Cnt q X) = false /\
  lenL (pushO01Cnt q X) = 2 * q + lenL X /\
  compSl (pushO01Cnt q X) + 1 = 2 ^ q * (compSl X + 1) /\
  exists d' f' r', pushO01Cnt q X = (O01, d') :: f' :: r' /\ validSlTail (f' :: r') = true.
Proof.
  intros -> Hm Hv He. destruct q as [|q].
  { cbn [pushO01Cnt]. split; [auto|split; [auto|split; [lia|split; [rewrite Nat.pow_0_r; lia|eauto]]]]. }
  cbn [pushO01Cnt pushO01].
  repeat split.
  - exact Hm.
  - replace (d0 + q + 1) with (S (d0 + q)) by lia; reflexivity.
  - cbn [lenL frameLenL]. lia.
  - change (compSl ((O01, d0 + q + 1) :: f1 :: r1)) with (2 ^ (d0 + q + 1 + 1) * (compSl (f1 :: r1) + 1) - 1).
    change (compSl ((O01, d0) :: f1 :: r1)) with (2 ^ (d0 + 1) * (compSl (f1 :: r1) + 1) - 1).
    replace (d0 + q + 1 + 1) with (S q + (d0 + 1)) by lia. rewrite Nat.pow_add_r.
    pose proof (pow2_pos (S q)). pose proof (pow2_pos (d0 + 1)). nia.
  - eauto.
Qed.

Lemma lAtB_props d2 r2 : mergedL ((O01, d2) :: r2) -> validSlTail r2 = true ->
  let LB := pushZeroFromO1 (pushO1 2 (peelO01 d2 r2)) in
  mergedL LB /\ isEpL LB = false /\ lenL LB = lenL ((O01, d2) :: r2) + 2 /\
  compSl LB + 1 = 2 * compSl ((O01, d2) :: r2) /\
  exists d' f' r', LB = (O01, d') :: f' :: r' /\ validSlTail (f' :: r') = true.
Proof.
  intros Hm Hv LB.
  destruct r2 as [|[[] d3] r3]; [discriminate| |cbn in Hm; tauto].
  destruct d2 as [|k].
  - assert (HLB : LB = (O01, 0) :: (O1, d3 + 2) :: r3) by (subst LB; cbn [peelO01 pushO1]; replace (d3 + 2 + 1) with (S (d3 + 2)) by lia; reflexivity).
    rewrite HLB.
    destruct r3 as [|[t4 d4] r4].
    + rewrite vst_one in Hv. apply Nat.eqb_eq in Hv.
      split; [cbn; split; [discriminate|exact I]|]. split; [reflexivity|].
      split; [cbn [lenL frameLenL]; lia|]. split; [reflexivity|].
      exists 0, (O1, d3 + 2), []. split; [reflexivity|]. rewrite vst_one. apply Nat.eqb_eq. dlia.
    + rewrite vst_O1 in Hv. apply andb_prop in Hv as [Hodd Hv]. apply Nat.eqb_eq in Hodd.
      assert (Hm' : mergedL ((O01, 0) :: (O1, d3 + 2) :: (t4, d4) :: r4)) by (cbn in Hm |- *; tauto).
      split; [exact Hm'|]. split.
      { cbn [isEpL]. apply Nat.eqb_neq. dlia. }
      split; [cbn [lenL frameLenL]; lia|]. split.
      * change (compSl ((O01, 0) :: (O1, d3 + 2) :: (t4, d4) :: r4)) with
          (2 ^ 1 * (compSl ((O1, d3 + 2) :: (t4, d4) :: r4) + 1) - 1).
        change (compSl ((O01, 0) :: (O1, d3) :: (t4, d4) :: r4)) with
          (2 ^ 1 * (compSl ((O1, d3) :: (t4, d4) :: r4) + 1) - 1).
        change (compSl ((O1, d3 + 2) :: (t4, d4) :: r4)) with
          (2 ^ ((d3 + 2 + 1) / 2) * compSl ((t4, d4) :: r4)).
        change (compSl ((O1, d3) :: (t4, d4) :: r4)) with
          (2 ^ ((d3 + 1) / 2) * compSl ((t4, d4) :: r4)).
        replace ((d3 + 2 + 1) / 2) with (S ((d3 + 1) / 2)) by dlia. rewrite pow2_S.
        cbn [Nat.pow]. nia.
      * exists 0, (O1, d3 + 2), ((t4, d4) :: r4). split; [reflexivity|].
        rewrite vst_O1, Hv, andb_true_r. apply Nat.eqb_eq. dlia.
  - assert (HLB : LB = (O01, 0) :: (O1, 1) :: (O01, k) :: (O1, d3) :: r3) by (subst LB; reflexivity).
    rewrite HLB.
    split. { cbn in Hm |- *. repeat split; try discriminate. destruct r3 as [|[] ?]; tauto. }
    split; [reflexivity|]. split; [cbn [lenL frameLenL]; lia|]. split.
    + change (compSl ((O01, 0) :: (O1, 1) :: (O01, k) :: (O1, d3) :: r3)) with
        (2 ^ 1 * (2 ^ ((1 + 1) / 2) * compSl ((O01, k) :: (O1, d3) :: r3) + 1) - 1).
      change (compSl ((O01, k) :: (O1, d3) :: r3)) with (2 ^ (k + 1) * (compSl ((O1, d3) :: r3) + 1) - 1).
      change (compSl ((O01, S k) :: (O1, d3) :: r3)) with (2 ^ (S k + 1) * (compSl ((O1, d3) :: r3) + 1) - 1).
      replace (S k + 1) with (S (k + 1)) by lia. rewrite (pow2_S (k + 1)).
      change (2 ^ ((1 + 1) / 2)) with 2. change (2 ^ 1) with 2.
      pose proof (pow2_pos (k + 1)).
      assert (1 <= 2 ^ (k + 1) * (compSl ((O1, d3) :: r3) + 1)) by nia.
      set (Y := 2 ^ (k + 1) * (compSl ((O1, d3) :: r3) + 1)) in *.
      replace (2 * 2 ^ (k + 1) * (compSl ((O1, d3) :: r3) + 1)) with (2 * Y) by (subst Y; lia).
      lia.
    + exists 0, (O1, 1), ((O01, k) :: (O1, d3) :: r3). split; [reflexivity|].
      rewrite vst_O1, vst_O01. exact Hv.
Qed.


Lemma bounceTailB_alg tailL r_ones extra Rs V B : 1 <= r_ones ->
  (tailL = [] /\ V = 1 /\ B = 1) \/
  (exists d2 r2, tailL = (O01, d2) :: r2 /\ mergedL tailL /\ validSlTail r2 = true /\
     V = compSl tailL /\ B = lenL tailL /\ 1 <= V) ->
  exists Lc,
    mergedL Lc /\ isEpL Lc = false /\
    lenL Lc = B + 2 + 2 * ((r_ones + extra - 1) / 2) /\
    compSl Lc = 2 ^ ((r_ones + extra - 1) / 2 + 1) * V - 1 /\
    (7 <= lenL Lc -> validSlStruct Lc = true) /\
    ((r_ones + extra - 1) mod 2 = 0 -> bounceTailB tailL r_ones extra Rs = Some (mk BR Lc Rs)) /\
    ((r_ones + extra - 1) mod 2 = 1 ->
       bounceTailB tailL r_ones extra Rs = Some (mk ER ((O1, 0) :: Lc) Rs) /\
       mergedL ((O1, 0) :: Lc) /\ lenL ((O1, 0) :: Lc) = 1 + lenL Lc).
Proof.
  intros Hr Ht.
  set (m := r_ones + extra - 1). set (q := m / 2).
  assert (HLB : exists LB d0 f1 r1,
    bounceTailB tailL r_ones extra Rs = Some (finishOnesB LB m Rs) /\
    LB = (O01, d0) :: f1 :: r1 /\ mergedL LB /\ validSlTail (f1 :: r1) = true /\
    isEpL LB = false /\ lenL LB = B + 2 /\ compSl LB + 1 = 2 * V /\ 1 <= V).
  { destruct Ht as [(-> & -> & ->) | (d2 & r2 & -> & Hm & Hv & -> & -> & HV)].
    - exists [(O01, 0); (O1, 0)], 0, (O1, 0), []. repeat split; try reflexivity; try lia; discriminate.
    - destruct (lAtB_props d2 r2 Hm Hv) as (HmB & HeB & HlB & HcB & d' & f' & r' & EB & HvB).
      exists (pushZeroFromO1 (pushO1 2 (peelO01 d2 r2))), d', f', r'.
      repeat split; auto; lia. }
  destruct HLB as (LB & d0 & f1 & r1 & Hb & EB & HmB & HvB & HeB & HlB & HcB & HV).
  destruct (pushO01Cnt_props q LB d0 f1 r1 EB HmB HvB HeB) as (HmC & HeC & HlC & HcC & d' & f' & r' & EC & HvC).
  exists (pushO01Cnt q LB).
  split; [exact HmC|]. split; [exact HeC|]. split; [lia|]. split.
  { rewrite HcB in HcC. rewrite Nat.add_comm, Nat.pow_add_r. change (2 ^ 1) with 2. nia. }
  split.
  { intro H7. rewrite EC. unfold validSlStruct. rewrite <- EC. rewrite HvC. apply Nat.leb_le in H7. rewrite H7. reflexivity. }
  split.
  - intro Hev. rewrite Hb. unfold finishOnesB. fold q.
    destruct (Nat.eqb_spec m 0) as [E0|E0].
    + assert (q = 0) by (subst q; rewrite E0; reflexivity). rewrite H. reflexivity.
    + assert (E : m mod 2 =? 0 = true) by (apply Nat.eqb_eq; exact Hev). rewrite E. reflexivity.
  - intro Hodd. split; [|split].
    + rewrite Hb. unfold finishOnesB. fold q.
      destruct (Nat.eqb_spec m 0) as [E0|E0]; [rewrite E0 in Hodd; discriminate|].
      assert (E : m mod 2 =? 0 = false) by (apply Nat.eqb_neq; lia). rewrite E.
      rewrite EC. reflexivity.
    + rewrite EC in *. cbn in HmC |- *. split; [discriminate|exact HmC].
    + cbn [lenL frameLenL]. lia.
Qed.

Lemma compSl_eq_one_iff xs : mergedL xs -> validSlStruct xs = true -> isEpL xs = false ->
  compSl xs = 1 -> exists j, 2 <= j /\ xs = [(O01, 0); (O1, 2 * j)] /\ lenL xs = 2 * j + 3.
Proof.
  intros Hm Hv He Hc.
  destruct xs as [|[[] d0] [|[t1 d1] r1]]; try discriminate.
  destruct t1; [|cbn in Hm; tauto].
  unfold validSlStruct in Hv. apply andb_prop in Hv as [Hvt H7]. apply Nat.leb_le in H7.
  change (compSl ((O01, d0) :: (O1, d1) :: r1)) with (2 ^ (d0 + 1) * (compSl ((O1, d1) :: r1) + 1) - 1) in Hc.
  assert (Hd0 : d0 = 0 /\ compSl ((O1, d1) :: r1) = 0).
  { destruct d0 as [|d0].
    - split; [reflexivity|]. change (2 ^ (0 + 1)) with 2 in Hc. lia.
    - replace (S d0 + 1) with (S (S d0)) in Hc by lia. rewrite (pow2_S (S d0)), (pow2_S d0) in Hc.
      pose proof (pow2_pos d0). nia. }
  destruct Hd0 as [-> Hc1].
  destruct r1 as [|f2 r2].
  - rewrite vst_one in Hvt. apply Nat.eqb_eq in Hvt.
    exists (d1 / 2). cbn [lenL frameLenL] in H7 |- *.
    split; [dlia|]. split; [f_equal; f_equal; f_equal; f_equal; dlia|dlia].
  - exfalso. rewrite vst_O1 in Hvt. apply andb_prop in Hvt as [Hodd Hvt]. apply Nat.eqb_eq in Hodd.
    assert (Hm2 : mergedL ((O1, d1) :: f2 :: r2)) by (cbn in Hm |- *; tauto).
    destruct (validSlTail_props ((O1, d1) :: f2 :: r2) Hm2 ltac:(rewrite vst_O1, Hvt, andb_true_r; apply Nat.eqb_eq; exact Hodd))
      as (_ & _ & _).
    destruct f2 as [[] d2]; [cbn in Hm; tauto|].
    assert (Hm3 : mergedL ((O01, d2) :: r2)) by (cbn in Hm |- *; tauto).
    destruct r2 as [|f3 r3]; [discriminate|].
    destruct (validSlTail_props ((O01, d2) :: f3 :: r3) Hm3 Hvt) as (_ & _ & H01).
    destruct (H01 _ _ eq_refl) as (_ & Hpos & _).
    change (compSl ((O1, d1) :: (O01, d2) :: f3 :: r3)) with (2 ^ ((d1 + 1) / 2) * compSl ((O01, d2) :: f3 :: r3)) in Hc1.
    pose proof (pow2_pos ((d1 + 1) / 2)). nia.
Qed.


(** ** Reading [validStateBool] on normal left stacks *)

Lemma validSlStruct_shape L : validSlStruct L = true ->
  exists d f r, L = (O01, d) :: f :: r /\ validSlTail (f :: r) = true /\ 7 <= lenL L.
Proof.
  intro H. destruct L as [|[[] d] [|f r]]; try discriminate.
  unfold validSlStruct in H. apply andb_prop in H as [H1 H2]. apply Nat.leb_le in H2.
  exists d, f, r. split; [reflexivity|]. split; [exact H1|exact H2].
Qed.

Lemma vsb_BR n L R : validSlStruct L = true -> isEpL L = false -> compSl L <> 1 ->
  validStateBool n BR L R = okBrNormal n (compSl L) (lenL L) R true.
Proof.
  intros Hv He Hc. destruct (validSlStruct_shape L Hv) as (d & f & r & -> & _ & _).
  unfold validStateBool. rewrite He, Hv. cbn [negb]. apply Nat.eqb_neq in Hc. rewrite Hc. reflexivity.
Qed.

Lemma vsb_CL n L R : validSlStruct L = true -> isEpL L = false ->
  validStateBool n CL L R = okClXs n (compSl L) (lenL L) R true.
Proof.
  intros Hv He. destruct (validSlStruct_shape L Hv) as (d & f & r & -> & _ & _).
  unfold validStateBool. rewrite He, Hv. reflexivity.
Qed.

Lemma vsb_ER0 n L R : validSlStruct L = true -> isEpL L = false ->
  validStateBool n ER ((O1, 0) :: L) R = okEr n 0 (compSl L) (lenL L) R true.
Proof.
  intros Hv He. destruct (validSlStruct_shape L Hv) as (d & f & r & -> & _ & _).
  unfold validStateBool. rewrite He, Hv. reflexivity.
Qed.

(** One unfolding of [okBrEp]. *)
Lemma okBrEp_S n j V B R ar : okBrEp (S n) j V B R ar = true ->
  (fst (peelZeroR R) = 0 /\ okBrNormal n (2 ^ (j + 2) * V - 1) (B + 2 * j + 4) (snd (peelZeroR R)) ar = true) \/
  (fst (peelZeroR R) = 1 /\ okEr n 0 (2 ^ (j + 2) * V - 1) (B + 2 * j + 4) (snd (peelZeroR R)) ar = true).
Proof.
  cbn [okBrEp]. destruct R as [|f R]; [left; auto|].
  destruct (fst (peelZeroR (f :: R)) =? 0) eqn:E0; [apply Nat.eqb_eq in E0; left; auto|].
  destruct (fst (peelZeroR (f :: R)) =? 1) eqn:E1; [apply Nat.eqb_eq in E1; right; auto|discriminate].
Qed.

Lemma stepBrEp_alg n d1 tailL R V B :
  d1 mod 2 = 0 ->
  (tailL = [] /\ V = 1 /\ B = 1 /\ 4 <= d1) \/
  (exists f2 r2, tailL = f2 :: r2 /\ mergedL tailL /\ validSlStruct tailL = true /\
     V = compSl tailL /\ B = lenL tailL) ->
  mergedR R -> anchoredR R ->
  okBrEp n (d1 / 2) V B R true = true ->
  exists s', stepBrO01 ((O01, 0) :: (O1, d1) :: tailL) R = Some s' /\
    RR s' = snd (peelZeroR R) /\ mergedL (LL s') /\ mergedR (RR s') /\ anchoredR (RR s') /\
    exists n', validStateBool n' (md s') (LL s') (RR s') = true.
Proof.
  intros Hd1 Ht HmR HaR Hok.
  destruct n as [|n]; [discriminate|].
  set (j := d1 / 2) in *.
  assert (Ej : d1 = 2 * j) by (subst j; dlia).
  assert (Hbt : (tailL = [] /\ V = 1 /\ B = 1) \/
    (exists d2 r2, tailL = (O01, d2) :: r2 /\ mergedL tailL /\ validSlTail r2 = true /\
       V = compSl tailL /\ B = lenL tailL /\ 1 <= V)).
  { destruct Ht as [(-> & -> & -> & _)|(f2 & r2 & E & Hm & Hv & -> & ->)]; [left; auto|right].
    destruct (validSlStruct_props _ Hm Hv) as (_ & _ & _ & HV & _).
    destruct (validSlStruct_shape _ Hv) as (d & f & r & Es & Hvt & _). rewrite Es in *.
    exists d, (f :: r). repeat split; auto. }
  assert (HB7 : 7 <= B + 2 * j + 4 /\ 1 <= V).
  { destruct Ht as [(-> & -> & -> & H4)|(f2 & r2 & E & Hm & Hv & -> & ->)]; [lia|].
    destruct (validSlStruct_props _ Hm Hv) as (_ & ? & _ & ? & _). lia. }
  assert (Hc1 : 2 ^ (j + 2) * V - 1 <> 1).
  { replace (j + 2) with (S (S j)) by lia. rewrite (pow2_S (S j)), (pow2_S j).
    pose proof (pow2_pos j). nia. }
  apply okBrEp_S in Hok.
  assert (HmRs := mergedR_peelZeroR R HmR). assert (HaRs := anchoredR_peelZeroR R HmR HaR).
  cbn [stepBrO01].
  destruct (peelZeroR R) as [extra Rs] eqn:EP. cbn [fst snd] in *.
  destruct Hok as [(-> & Hok)|(-> & Hok)].
  - destruct (bounceTailB_alg tailL (d1 + 3) 0 Rs V B ltac:(lia) Hbt)
      as (Lc & HmC & HeC & HlC & HcC & HvC & Hev & _).
    assert (Eq : (d1 + 3 + 0 - 1) / 2 = j + 1) by dlia.
    rewrite Eq in HlC, HcC.
    assert (HlC' : lenL Lc = B + 2 * j + 4) by lia.
    assert (HcC' : compSl Lc = 2 ^ (j + 2) * V - 1) by (rewrite HcC; replace (j + 1 + 1) with (j + 2) by lia; reflexivity).
    specialize (HvC ltac:(lia)).
    exists (mk BR Lc Rs). rewrite (Hev ltac:(dlia)).
    split; [reflexivity|]. split; [reflexivity|]. cbn [LL RR md].
    split; [exact HmC|]. split; [exact HmRs|]. split; [exact HaRs|].
    exists n. rewrite vsb_BR; auto; [|congruence]. rewrite HcC', HlC'. exact Hok.
  - destruct (bounceTailB_alg tailL (d1 + 3) 1 Rs V B ltac:(lia) Hbt)
      as (Lc & HmC & HeC & HlC & HcC & HvC & _ & Hodd).
    assert (Eq : (d1 + 3 + 1 - 1) / 2 = j + 1) by dlia.
    rewrite Eq in HlC, HcC.
    assert (HlC' : lenL Lc = B + 2 * j + 4) by lia.
    assert (HcC' : compSl Lc = 2 ^ (j + 2) * V - 1) by (rewrite HcC; replace (j + 1 + 1) with (j + 2) by lia; reflexivity).
    specialize (HvC ltac:(lia)).
    destruct (Hodd ltac:(dlia)) as (Hb & HmE & _).
    exists (mk ER ((O1, 0) :: Lc) Rs). rewrite Hb.
    split; [reflexivity|]. split; [reflexivity|]. cbn [LL RR md].
    split; [exact HmE|]. split; [exact HmRs|]. split; [exact HaRs|].
    exists n. rewrite vsb_ER0; auto. rewrite HcC', HlC'. exact Hok.
Qed.


Lemma stepBrNormal_decomp L : mergedL L -> validSlStruct L = true -> isEpL L = false -> 3 <= compSl L ->
  exists r_ones tailL d2 r2,
    1 <= r_ones /\ r_ones mod 2 = 0 /\ tailL = (O01, d2) :: r2 /\ mergedL tailL /\
    validSlTail r2 = true /\ 1 <= compSl tailL /\
    (forall R, stepBrO01 L R = bounceTailB tailL r_ones (fst (peelZeroR R)) (snd (peelZeroR R))) /\
    (forall R, stepClO01 L R = bounceTailB tailL (r_ones - 1) 0 R) /\
    lenL L = lenL tailL + r_ones /\ compSl L = 2 ^ (r_ones / 2) * compSl tailL + 1.
Proof.
  intros Hm Hv He Hc.
  destruct (validSlStruct_shape L Hv) as (d & [t1 d1] & r1 & -> & Hvt & H7).
  destruct t1; [|cbn in Hm; tauto].
  destruct d as [|d'].
  - destruct r1 as [|f2 r2]; [cbn in Hc; lia|].
    cbn [isEpL] in He. apply Nat.eqb_neq in He.
    rewrite vst_O1 in Hvt. apply andb_prop in Hvt as [Hodd Hvt].
    destruct f2 as [[] d2]; [cbn in Hm; tauto|].
    destruct r2 as [|f3 r3]; [discriminate|]. rewrite vst_O01 in Hvt.
    assert (HmT : mergedL ((O01, d2) :: f3 :: r3)) by (cbn in Hm |- *; tauto).
    destruct (validSlTail_props _ HmT ltac:(rewrite vst_O01; exact Hvt)) as (_ & _ & H01).
    destruct (H01 _ _ eq_refl) as (_ & Hpos & _).
    exists (d1 + 3), ((O01, d2) :: f3 :: r3), d2, (f3 :: r3).
    split; [lia|]. split; [dlia|]. split; [reflexivity|]. split; [exact HmT|].
    split; [exact Hvt|]. split; [exact Hpos|]. split.
    { intro R. cbn [stepBrO01]. destruct (peelZeroR R); reflexivity. }
    split. { intro R. replace (d1 + 3 - 1) with (d1 + 2) by lia. reflexivity. }
    split; [cbn [lenL frameLenL]; lia|].
    change (compSl ((O01, 0) :: (O1, d1) :: (O01, d2) :: f3 :: r3)) with
      (2 ^ (0 + 1) * (2 ^ ((d1 + 1) / 2) * compSl ((O01, d2) :: f3 :: r3) + 1) - 1).
    replace ((d1 + 3) / 2) with ((d1 + 1) / 2 + 1) by dlia.
    change (2 ^ (0 + 1)) with 2. rewrite (Nat.pow_add_r 2 ((d1 + 1) / 2) 1). change (2 ^ 1) with 2.
    set (P := 2 ^ ((d1 + 1) / 2)). set (X := compSl ((O01, d2) :: f3 :: r3)). nia.
  - assert (HmT : mergedL ((O01, d') :: (O1, d1) :: r1)) by exact Hm.
    destruct (validSlTail_props ((O01, d') :: (O1, d1) :: r1) HmT ltac:(rewrite vst_O01; exact Hvt))
      as (_ & _ & H01).
    destruct (H01 _ _ eq_refl) as (_ & Hpos & _).
    exists 2, ((O01, d') :: (O1, d1) :: r1), d', ((O1, d1) :: r1).
    split; [lia|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact HmT|].
    split; [exact Hvt|]. split; [exact Hpos|]. split.
    { intro R. cbn [stepBrO01]. destruct (peelZeroR R); reflexivity. }
    split. { intro R. reflexivity. }
    split; [cbn [lenL frameLenL]; lia|].
    change (compSl ((O01, S d') :: (O1, d1) :: r1)) with (2 ^ (S d' + 1) * (compSl ((O1, d1) :: r1) + 1) - 1).
    change (compSl ((O01, d') :: (O1, d1) :: r1)) with (2 ^ (d' + 1) * (compSl ((O1, d1) :: r1) + 1) - 1).
    replace (S d' + 1) with (S (d' + 1)) by lia. rewrite (pow2_S (d' + 1)).
    change (2 ^ (2 / 2)) with 2. pose proof (pow2_pos (d' + 1)).
    assert (1 <= 2 ^ (d' + 1) * (compSl ((O1, d1) :: r1) + 1)) by nia.
    set (Y := 2 ^ (d' + 1) * (compSl ((O1, d1) :: r1) + 1)) in *.
    replace (2 * 2 ^ (d' + 1) * (compSl ((O1, d1) :: r1) + 1)) with (2 * Y) by (subst Y; lia). lia.
Qed.

Lemma stepBrNormal_zero_step L R : mergedL L -> validSlStruct L = true -> isEpL L = false ->
  3 <= compSl L -> fst (peelZeroR R) = 0 ->
  exists Lc, stepBrO01 L R = Some (mk ER ((O1, 0) :: Lc) (snd (peelZeroR R))) /\
    mergedL ((O1, 0) :: Lc) /\ isEpL Lc = false /\ validSlStruct Lc = true /\
    lenL Lc = lenL L /\ compSl Lc = compSl L - 2.
Proof.
  intros Hm Hv He Hc Hx.
  destruct (validSlStruct_props _ Hm Hv) as (_ & H7 & _).
  destruct (stepBrNormal_decomp L Hm Hv He Hc)
    as (r_ones & tailL & d2 & r2 & Hr1 & Hrev & Ht & HmT & Hvt & HcT & Hbr & Hcl & HlL & HcL).
  assert (HT : (tailL = [] /\ compSl tailL = 1 /\ lenL tailL = 1) \/
    (exists d2 r2, tailL = (O01, d2) :: r2 /\ mergedL tailL /\ validSlTail r2 = true /\
       compSl tailL = compSl tailL /\ lenL tailL = lenL tailL /\ 1 <= compSl tailL))
    by (right; exists d2, r2; repeat split; auto).
  destruct (bounceTailB_alg tailL r_ones (fst (peelZeroR R)) (snd (peelZeroR R)) (compSl tailL) (lenL tailL) Hr1 HT)
    as (Lc & HmC & HeC & HlC & HcC & HvC & _ & Hodd).
  rewrite Hx in *.
  assert (Eq : (r_ones + 0 - 1) / 2 + 1 = r_ones / 2) by dlia.
  destruct (Hodd ltac:(dlia)) as (Hb & HmE & _).
  exists Lc. rewrite Hbr, Hx, Hb.
  split; [reflexivity|]. split; [exact HmE|]. split; [exact HeC|].
  split; [apply HvC; dlia|]. split; [dlia|].
  rewrite HcC, Eq, HcL. pose proof (pow2_pos (r_ones / 2)). nia.
Qed.

Lemma okBrNormal_S n c b R ar : okBrNormal (S n) c b R ar = true ->
  3 <= c /\
  ((fst (peelZeroR R) = 0 /\ okEr (S n) 0 (c - 2) b (snd (peelZeroR R)) ar = true) \/
   (fst (peelZeroR R) = 1 /\ okBrNormal n (2 * c - 3) (b + 2) (snd (peelZeroR R)) ar = true)).
Proof.
  cbn [okBrNormal]. destruct (3 <=? c) eqn:E3; [|discriminate]. apply Nat.leb_le in E3.
  intro H. split; [exact E3|].
  destruct R as [|f R].
  - left. split; [reflexivity|]. exact H.
  - destruct (fst (peelZeroR (f :: R)) =? 0) eqn:E0.
    + apply Nat.eqb_eq in E0; left; split; [exact E0|]. destruct (fuel_S n) as (_ & _ & _ & _ & _ & I6 & _). apply I6. exact H.
    + destruct (fst (peelZeroR (f :: R)) =? 1) eqn:E1; [apply Nat.eqb_eq in E1; right; auto|discriminate].
Qed.


Lemma stepBrNormal_alg n L R : mergedL L -> validSlStruct L = true -> isEpL L = false ->
  mergedR R -> anchoredR R -> okBrNormal n (compSl L) (lenL L) R true = true ->
  exists s', stepBrO01 L R = Some s' /\
    RR s' = snd (peelZeroR R) /\ mergedL (LL s') /\ mergedR (RR s') /\ anchoredR (RR s') /\
    exists n', validStateBool n' (md s') (LL s') (RR s') = true.
Proof.
  intros Hm Hv He HmR HaR Hok.
  destruct n as [|n]; [discriminate|].
  apply okBrNormal_S in Hok as (Hc3 & [(Hx & Hok)|(Hx & Hok)]).
  all: assert (HmRs := mergedR_peelZeroR R HmR); assert (HaRs := anchoredR_peelZeroR R HmR HaR).
  - destruct (stepBrNormal_zero_step L R Hm Hv He Hc3 Hx) as (Lc & Hb & HmE & HeC & HvC & HlC & HcC).
    exists (mk ER ((O1, 0) :: Lc) (snd (peelZeroR R))). rewrite Hb.
    split; [reflexivity|]. split; [reflexivity|]. cbn [LL RR md].
    split; [exact HmE|]. split; [exact HmRs|]. split; [exact HaRs|].
    exists (S n). rewrite vsb_ER0; auto. rewrite HcC, HlC. exact Hok.
  - destruct (validSlStruct_props _ Hm Hv) as (_ & H7 & _).
    destruct (stepBrNormal_decomp L Hm Hv He Hc3)
      as (r_ones & tailL & d2 & r2 & Hr1 & Hrev & Ht & HmT & Hvt & HcT & Hbr & Hcl & HlL & HcL).
    assert (HT : (tailL = [] /\ compSl tailL = 1 /\ lenL tailL = 1) \/
      (exists d2 r2, tailL = (O01, d2) :: r2 /\ mergedL tailL /\ validSlTail r2 = true /\
         compSl tailL = compSl tailL /\ lenL tailL = lenL tailL /\ 1 <= compSl tailL))
      by (right; exists d2, r2; repeat split; auto).
    destruct (bounceTailB_alg tailL r_ones 1 (snd (peelZeroR R)) (compSl tailL) (lenL tailL) Hr1 HT)
      as (Lc & HmC & HeC & HlC & HcC & HvC & Hev & _).
    assert (Eq : (r_ones + 1 - 1) / 2 = r_ones / 2) by dlia.
    rewrite Eq in HlC, HcC.
    assert (HlC' : lenL Lc = lenL L + 2) by dlia.
    assert (HcC' : compSl Lc = 2 * compSl L - 3).
    { rewrite HcC, HcL, Nat.add_comm, Nat.pow_add_r. change (2 ^ 1) with 2.
      pose proof (pow2_pos (r_ones / 2)). nia. }
    specialize (HvC ltac:(lia)).
    exists (mk BR Lc (snd (peelZeroR R))). rewrite Hbr, Hx, (Hev ltac:(dlia)).
    split; [reflexivity|]. split; [reflexivity|]. cbn [LL RR md].
    split; [exact HmC|]. split; [exact HmRs|]. split; [exact HaRs|].
    exists n. rewrite vsb_BR; auto; [|lia]. rewrite HcC', HlC'. exact Hok.
Qed.


Lemma compSl_eq_three_iff xs : mergedL xs -> validSlStruct xs = true -> compSl xs = 3 ->
  exists j, 1 <= j /\ xs = [(O01, 1); (O1, 2 * j)] /\ lenL xs = 2 * j + 5.
Proof.
  intros Hm Hv Hc.
  destruct (validSlStruct_shape xs Hv) as (d0 & [t1 d1] & r1 & -> & Hvt & H7).
  destruct t1; [|cbn in Hm; tauto].
  change (compSl ((O01, d0) :: (O1, d1) :: r1)) with (2 ^ (d0 + 1) * (compSl ((O1, d1) :: r1) + 1) - 1) in Hc.
  assert (HcT : r1 <> [] -> 2 <= compSl ((O1, d1) :: r1) /\ compSl ((O1, d1) :: r1) mod 2 = 0).
  { intro Hn. destruct r1 as [|f2 r2]; [congruence|].
    rewrite vst_O1 in Hvt. apply andb_prop in Hvt as [Hodd Hvt]. apply Nat.eqb_eq in Hodd.
    destruct f2 as [[] d2]; [cbn in Hm; tauto|].
    destruct r2 as [|f3 r3]; [discriminate|].
    assert (Hm3 : mergedL ((O01, d2) :: f3 :: r3)) by (cbn in Hm |- *; tauto).
    destruct (validSlTail_props _ Hm3 Hvt) as (_ & _ & H01).
    destruct (H01 _ _ eq_refl) as (_ & Hpos & _).
    change (compSl ((O1, d1) :: (O01, d2) :: f3 :: r3)) with (2 ^ ((d1 + 1) / 2) * compSl ((O01, d2) :: f3 :: r3)).
    replace ((d1 + 1) / 2) with (S ((d1 + 1) / 2 - 1)) by dlia. rewrite pow2_S.
    pose proof (pow2_pos ((d1 + 1) / 2 - 1)). split; [nia|dlia]. }
  destruct r1 as [|f2 r2].
  - rewrite vst_one in Hvt. apply Nat.eqb_eq in Hvt.
    change (compSl [(O1, d1)]) with 0 in Hc.
    destruct d0 as [|[|d0]].
    + change (2 ^ (0 + 1)) with 2 in Hc. lia.
    + exists (d1 / 2). cbn [lenL frameLenL] in H7 |- *.
      split; [dlia|]. split; [f_equal; f_equal; f_equal; dlia|dlia].
    + replace (S (S d0) + 1) with (S (S (S d0))) in Hc by lia. rewrite (pow2_S (S (S d0))), (pow2_S (S d0)), (pow2_S d0) in Hc.
      pose proof (pow2_pos d0). nia.
  - destruct (HcT ltac:(discriminate)) as (H2 & Hev).
    pose proof (pow2_pos (d0 + 1)). exfalso.
    destruct d0 as [|d0].
    + change (2 ^ (0 + 1)) with 2 in Hc. lia.
    + replace (S d0 + 1) with (S (S d0)) in Hc by lia. rewrite (pow2_S (S d0)), (pow2_S d0) in Hc.
      pose proof (pow2_pos d0). nia.
Qed.

Lemma stepClO01_normal L R : mergedL L -> validSlStruct L = true -> isEpL L = false -> 5 <= compSl L ->
  exists L1, stepClO01 L R = Some (mk BR L1 R) /\ mergedL L1 /\ isEpL L1 = false /\
    validSlStruct L1 = true /\ lenL L1 = lenL L /\ compSl L1 = compSl L - 2.
Proof.
  intros Hm Hv He Hc.
  destruct (validSlStruct_props _ Hm Hv) as (_ & H7 & _).
  destruct (stepBrNormal_decomp L Hm Hv He ltac:(lia))
    as (r_ones & tailL & d2 & r2 & Hr1 & Hrev & Ht & HmT & Hvt & HcT & Hbr & Hcl & HlL & HcL).
  assert (Hr2 : 2 <= r_ones) by dlia.
  assert (HT : (tailL = [] /\ compSl tailL = 1 /\ lenL tailL = 1) \/
    (exists d2 r2, tailL = (O01, d2) :: r2 /\ mergedL tailL /\ validSlTail r2 = true /\
       compSl tailL = compSl tailL /\ lenL tailL = lenL tailL /\ 1 <= compSl tailL))
    by (right; exists d2, r2; repeat split; auto).
  destruct (bounceTailB_alg tailL (r_ones - 1) 0 R (compSl tailL) (lenL tailL) ltac:(lia) HT)
    as (Lc & HmC & HeC & HlC & HcC & HvC & Hev & _).
  assert (Eq : (r_ones - 1 + 0 - 1) / 2 + 1 = r_ones / 2) by dlia.
  exists Lc. rewrite Hcl, (Hev ltac:(dlia)).
  split; [reflexivity|]. split; [exact HmC|]. split; [exact HeC|].
  split; [apply HvC; dlia|]. split; [dlia|].
  rewrite HcC, Eq, HcL. pose proof (pow2_pos (r_ones / 2)). nia.
Qed.

Lemma okClXs_S n c b R ar : okClXs (S n) c b R ar = true ->
  R <> [] /\ fst (peelZeroR R) = 0 /\
  ((c = 1 /\ okEr n 0 (2 ^ ((b - 3) / 2 + 1) - 1) b R ar = true) \/
   (c = 3 /\ okBrNormal n (2 ^ ((b - 5) / 2 + 3) - 1) (b + 2) (snd (peelZeroR R)) ar = true) \/
   (5 <= c /\ okEr n 0 (c - 4) b (snd (peelZeroR R)) ar = true)).
Proof.
  cbn [okClXs]. destruct R as [|f R]; [discriminate|]. intro H.
  split; [discriminate|].
  destruct (fst (peelZeroR (f :: R)) =? 0) eqn:E0; [|discriminate]. apply Nat.eqb_eq in E0.
  split; [exact E0|]. cbn [negb] in H.
  destruct (c =? 1) eqn:E1; [apply Nat.eqb_eq in E1; left; auto|].
  destruct (c =? 3) eqn:E3; [apply Nat.eqb_eq in E3; right; left; auto|].
  destruct (5 <=? c) eqn:E5; [apply Nat.leb_le in E5; right; right; auto|discriminate].
Qed.

Lemma stepClChain_alg n xs R : mergedL xs -> validSlStruct xs = true -> isEpL xs = false ->
  mergedR R -> anchoredR R -> okClXs n (compSl xs) (lenL xs) R true = true ->
  exists s', stepClChain xs R = Some s' /\
    mergedL (LL s') /\ mergedR (RR s') /\ anchoredR (RR s') /\
    exists n', validStateBool n' (md s') (LL s') (RR s') = true.
Proof.
  intros Hm Hv He HmR HaR Hok.
  destruct n as [|n]; [discriminate|].
  destruct (validSlStruct_props _ Hm Hv) as (_ & H7 & Hodd & Hpos & _).
  apply okClXs_S in Hok as (Hne & Hx & [(Hc & Hok)|[(Hc & Hok)|(Hc & Hok)]]).
  - destruct (compSl_eq_one_iff xs Hm Hv He Hc) as (j & Hj & -> & Hl).
    destruct (bounceTailB_alg [] (2 * j + 2) 0 R 1 1 ltac:(lia) (or_introl (conj eq_refl (conj eq_refl eq_refl))))
      as (Lc & HmC & HeC & HlC & HcC & HvC & _ & Hodd').
    assert (Eq : (2 * j + 2 + 0 - 1) / 2 = j) by dlia. rewrite Eq in HlC, HcC.
    destruct (Hodd' ltac:(dlia)) as (Hb & HmE & _).
    exists (mk ER ((O1, 0) :: Lc) R).
    split. { unfold stepClChain. cbn [stepClO01 peelO01]. replace (2 * j + 2 + 0) with (2 * j + 2) in Hb by lia.
      rewrite Hb. reflexivity. }
    cbn [LL RR md]. split; [exact HmE|]. split; [exact HmR|]. split; [exact HaR|].
    exists n. rewrite vsb_ER0; auto; [|apply HvC; lia].
    rewrite HcC, HlC, Nat.mul_1_r. rewrite Hl in Hok.
    replace ((2 * j + 3 - 3) / 2) with j in Hok by dlia. replace (1 + 2 + 2 * j) with (2 * j + 3) by lia. exact Hok.
  - destruct (compSl_eq_three_iff xs Hm Hv Hc) as (j & Hj & -> & Hl).
    rewrite Hl in Hok. replace ((2 * j + 5 - 5) / 2) with j in Hok by dlia.
    assert (Hcl1 : stepClO01 [(O01, 1); (O1, 2 * j)] R = Some (mk BR [(O01, 0); (O1, 2 * j + 2)] R)).
    { cbn [stepClO01 peelO01 bounceTailB peelO01 pushO1]. 
      replace (2 * j + 2 + 1) with (S (2 * j + 2)) by lia. reflexivity. }
    assert (Hep : okBrEp (S n) ((2 * j + 2) / 2) 1 1 R true = true).
    { replace ((2 * j + 2) / 2) with (j + 1) by dlia. cbn [okBrEp].
      destruct R as [|f R']; [congruence|]. rewrite Hx. cbn [Nat.eqb].
      replace (1 + 2 * (j + 1) + 4) with (2 * j + 5 + 2) by lia.
      replace (2 ^ (j + 1 + 2) * 1 - 1) with (2 ^ (j + 3) - 1) by (rewrite Nat.mul_1_r; f_equal; f_equal; lia).
      exact Hok. }
    assert (H4 : 4 <= 2 * j + 2) by lia.
    destruct (stepBrEp_alg (S n) (2 * j + 2) [] R 1 1 ltac:(dlia) (or_introl (conj eq_refl (conj eq_refl (conj eq_refl H4)))) HmR HaR Hep)
      as (s' & Hs & _ & HmL' & HmR' & HaR' & Hv').
    exists s'. split.
    { unfold stepClChain. rewrite Hcl1. cbn [md LL RR]. rewrite Hx. exact Hs. }
    auto.
  - destruct (stepClO01_normal xs R Hm Hv He Hc) as (L1 & Hcl1 & Hm1 & He1 & Hv1 & Hl1 & Hc1).
    assert (Hbr : okBrNormal (S n) (compSl L1) (lenL L1) R true = true).
    { rewrite Hc1, Hl1. cbn [okBrNormal]. replace (3 <=? compSl xs - 2) with true by (symmetry; apply Nat.leb_le; lia).
      destruct R as [|f R']; [congruence|]. rewrite Hx. cbn [Nat.eqb andb].
      replace (compSl xs - 2 - 2) with (compSl xs - 4) by lia. exact Hok. }
    destruct (stepBrNormal_alg (S n) L1 R Hm1 Hv1 He1 HmR HaR Hbr)
      as (s' & Hs & _ & HmL' & HmR' & HaR' & Hv').
    exists s'. split.
    { unfold stepClChain. rewrite Hcl1. cbn [md LL RR].
      destruct (validSlStruct_shape L1 Hv1) as (d & f & r & EL1 & _). rewrite EL1 in *.
      rewrite Hx. exact Hs. }
    auto.
Qed.


(** ** The left stack after a [D0011]-style return: [(O01,0) :: (O1,3k+2) :: xs] *)

Lemma pushZeroFromO1_3k k xs :
  pushZeroFromO1 (pushO1 2 ((O1, 3 * k) :: xs)) = (O01, 0) :: (O1, 3 * k + 2) :: xs.
Proof.
  cbn [pushO1 pushZeroFromO1]. replace (3 * k + 2 + 1) with (S (3 * k + 2)) by lia. reflexivity.
Qed.

Lemma L0_odd k xs : mergedL xs -> validSlStruct xs = true -> k mod 2 = 1 ->
  isEpL ((O01, 0) :: (O1, 3 * k + 2) :: xs) = false /\
  validSlStruct ((O01, 0) :: (O1, 3 * k + 2) :: xs) = true /\
  compSl ((O01, 0) :: (O1, 3 * k + 2) :: xs) = 2 ^ (3 * (k / 2) + 4) * compSl xs + 1 /\
  lenL ((O01, 0) :: (O1, 3 * k + 2) :: xs) = lenL xs + 3 * k + 5.
Proof.
  intros Hm Hv Hk.
  destruct (validSlStruct_shape xs Hv) as (d & f & r & -> & Hvt & H7).
  destruct (validSlStruct_props _ Hm Hv) as (_ & _ & _ & Hpos & _).
  split. { cbn [isEpL]. apply Nat.eqb_neq. dlia. }
  split.
  { unfold validSlStruct. rewrite vst_O1, vst_O01, Hvt, andb_true_r.
    apply andb_true_intro. split; apply Nat.eqb_eq || apply Nat.leb_le; [dlia|cbn [lenL frameLenL] in *; lia]. }
  split; [|cbn [lenL frameLenL]; lia].
  change (compSl ((O01, 0) :: (O1, 3 * k + 2) :: (O01, d) :: f :: r)) with
    (2 ^ (0 + 1) * (2 ^ ((3 * k + 2 + 1) / 2) * compSl ((O01, d) :: f :: r) + 1) - 1).
  replace ((3 * k + 2 + 1) / 2) with (3 * (k / 2) + 3) by dlia.
  replace (3 * (k / 2) + 4) with (S (3 * (k / 2) + 3)) by lia. rewrite (pow2_S (3 * (k / 2) + 3)).
  change (2 ^ (0 + 1)) with 2. pose proof (pow2_pos (3 * (k / 2) + 3)). nia.
Qed.

Lemma L0_even k xs : validSlStruct xs = true -> k mod 2 = 0 ->
  isEpL ((O01, 0) :: (O1, 3 * k + 2) :: xs) = true /\ (3 * k + 2) / 2 = 3 * (k / 2) + 1.
Proof.
  intros Hv Hk. destruct (validSlStruct_shape xs Hv) as (d & f & r & -> & _).
  split; [cbn [isEpL]; apply Nat.eqb_eq; dlia|dlia].
Qed.

Lemma vsb_BR_ep n d1 sl R : sl <> [] -> isEpL ((O01, 0) :: (O1, d1) :: sl) = true ->
  validStateBool n BR ((O01, 0) :: (O1, d1) :: sl) R =
  validSlStruct sl && okBrEp n (d1 / 2) (compSl sl) (lenL sl) R true.
Proof. intros Hn He. destruct sl; [congruence|]. unfold validStateBool. rewrite He. reflexivity. Qed.

Lemma vsb_ER_ep n d1 sl R : sl <> [] -> isEpL ((O01, 0) :: (O1, d1) :: sl) = true ->
  validSlStruct sl = true -> 1 <= d1 / 2 ->
  validStateBool n ER ((O1, 0) :: (O01, 0) :: (O1, d1) :: sl) R =
  okErEp n 0 (d1 / 2) (compSl sl) (lenL sl) R true.
Proof.
  intros Hn He Hv Hj. destruct sl; [congruence|]. unfold validStateBool. rewrite He, Hv.
  replace (1 <=? d1 / 2) with true by (symmetry; apply Nat.leb_le; exact Hj). reflexivity.
Qed.

Lemma d0011_L_alg n d0 xs rest : d0 mod 3 = 0 -> mergedL ((O1, d0) :: xs) -> isEpL xs = false ->
  validSlStruct xs = true -> okD0011 n (d0 / 3) (compSl xs) (lenL xs) rest true = true ->
  exists n', validStateBool n' BR (pushZeroFromO1 (pushO1 2 ((O1, d0) :: xs))) rest = true.
Proof.
  intros Hd Hm He Hv Hok.
  destruct n as [|n]; [discriminate|].
  set (k := d0 / 3) in *. assert (Ed : d0 = 3 * k) by (subst k; dlia). rewrite Ed, pushZeroFromO1_3k.
  assert (Hmx := mergedL_cons_inv _ _ Hm).
  cbn [okD0011] in Hok. exists n.
  destruct (k mod 2 =? 0) eqn:Ek.
  - apply Nat.eqb_eq in Ek. destruct (L0_even k xs Hv Ek) as (Hep & Hdiv).
    rewrite vsb_BR_ep; [|destruct xs; discriminate|exact Hep].
    rewrite Hv, Hdiv. exact Hok.
  - apply Nat.eqb_neq in Ek. destruct (L0_odd k xs Hmx Hv ltac:(dlia)) as (Hep & Hv' & Hc' & Hl').
    rewrite vsb_BR; auto; [|rewrite Hc'; pose proof (pow2_pos (3 * (k / 2) + 4)); destruct (validSlStruct_props _ Hmx Hv) as (_&_&_&?&_); nia].
    rewrite Hc', Hl'. exact Hok.
Qed.

Lemma stepClChain_ep_alg n d1 sl R : d1 mod 2 = 0 -> 1 <= d1 / 2 -> mergedL sl -> validSlStruct sl = true ->
  mergedR R -> anchoredR R ->
  okEr n 0 (2 ^ (d1 / 2 + 1) * compSl sl - 1) (lenL sl + 2 * (d1 / 2) + 2) R true = true ->
  exists s', stepClChain ((O01, 0) :: (O1, d1) :: sl) R = Some s' /\ RR s' = R /\
    mergedL (LL s') /\ mergedR (RR s') /\ anchoredR (RR s') /\
    exists n', validStateBool n' (md s') (LL s') (RR s') = true.
Proof.
  intros Hd Hj Hm Hv HmR HaR Hok.
  destruct (validSlStruct_props _ Hm Hv) as (_ & H7 & _ & Hpos & _).
  destruct (validSlStruct_shape sl Hv) as (d2 & f & r & Esl & Hvt & _).
  assert (HT : (sl = [] /\ compSl sl = 1 /\ lenL sl = 1) \/
    (exists d2 r2, sl = (O01, d2) :: r2 /\ mergedL sl /\ validSlTail r2 = true /\
       compSl sl = compSl sl /\ lenL sl = lenL sl /\ 1 <= compSl sl))
    by (right; exists d2, (f :: r); repeat split; auto).
  destruct (bounceTailB_alg sl (d1 + 2) 0 R (compSl sl) (lenL sl) ltac:(lia) HT)
    as (Lc & HmC & HeC & HlC & HcC & HvC & _ & Hodd).
  assert (Eq : (d1 + 2 + 0 - 1) / 2 = d1 / 2) by dlia. rewrite Eq in HlC, HcC.
  destruct (Hodd ltac:(dlia)) as (Hb & HmE & _).
  exists (mk ER ((O1, 0) :: Lc) R). split.
  { unfold stepClChain. cbn [stepClO01 peelO01]. replace (d1 + 2 + 0) with (d1 + 2) in Hb by lia.
    rewrite Hb. reflexivity. }
  cbn [LL RR md]. split; [reflexivity|]. split; [exact HmE|]. split; [exact HmR|]. split; [exact HaR|].
  exists n. rewrite vsb_ER0; auto; [|apply HvC; lia].
  rewrite HcC, HlC. replace (lenL sl + 2 + 2 * (d1 / 2)) with (lenL sl + 2 * (d1 / 2) + 2) by lia. exact Hok.
Qed.

Lemma okFr_S n k c b R ar : okFr (S n) k c b R ar = true ->
  c <> 0 /\ fst (peelZeroR R) = 0 /\
  ((fst (peelZeroR (snd (peelZeroR R))) = 0 /\
      okD0011 n k c b (snd (peelZeroR (snd (peelZeroR R)))) ar = true) \/
   (fst (peelZeroR (snd (peelZeroR R))) = 1 /\
      (if k mod 2 =? 0 then okErEp n 0 (3 * (k / 2) + 1) c b (snd (peelZeroR (snd (peelZeroR R)))) ar
       else okEr n 0 (2 ^ (3 * (k / 2) + 4) * c + 1) (b + 3 * k + 5) (snd (peelZeroR (snd (peelZeroR R)))) ar) = true)).
Proof.
  cbn [okFr]. destruct (c =? 0) eqn:Ec; [discriminate|]. apply Nat.eqb_neq in Ec.
  intro H. split; [exact Ec|].
  destruct R as [|f R]; [split; [reflexivity|left; auto]|].
  destruct (fst (peelZeroR (f :: R)) =? 0) eqn:E0; [|discriminate]. apply Nat.eqb_eq in E0.
  split; [exact E0|]. cbn [negb] in H.
  destruct (fst (peelZeroR (snd (peelZeroR (f :: R)))) =? 0) eqn:E1; [apply Nat.eqb_eq in E1; left; auto|].
  destruct (fst (peelZeroR (snd (peelZeroR (f :: R)))) =? 1) eqn:E2; [apply Nat.eqb_eq in E2; right; auto|discriminate].
Qed.

Lemma fr_353_alg n d1 sl R : d1 mod 3 = 0 -> mergedL ((O1, d1) :: sl) -> isEpL sl = false ->
  validSlStruct sl = true -> mergedR R -> anchoredR R ->
  okFr n (d1 / 3) (compSl sl) (lenL sl) R true = true ->
  let Rs := snd (peelZeroR R) in
  let s' := finishOnesB (pushZeroFromO1 (pushO1 2 ((O1, d1) :: sl))) (fst (peelZeroR Rs)) (snd (peelZeroR Rs)) in
  fst (peelZeroR R) = 0 /\ mergedL (LL s') /\ mergedR (RR s') /\ anchoredR (RR s') /\
  exists n', validStateBool n' (md s') (LL s') (RR s') = true.
Proof.
  intros Hd Hm He Hv HmR HaR Hok Rs s'.
  destruct n as [|n]; [discriminate|].
  set (k := d1 / 3) in *. assert (Ed : d1 = 3 * k) by (subst k; dlia).
  assert (Hms := mergedL_cons_inv _ _ Hm).
  destruct (validSlStruct_props _ Hms Hv) as (_ & H7 & _ & Hpos & _).
  subst s' Rs. rewrite Ed, pushZeroFromO1_3k. rewrite Ed in Hm.
  assert (HmLB : mergedL ((O01, 0) :: (O1, 3 * k + 2) :: sl)).
  { destruct (validSlStruct_shape sl Hv) as (d & [tf df] & r & -> & _). cbn in Hm |- *. destruct Hm as (H1 & H2 & H3). repeat split; auto; discriminate. }
  assert (Hsl : sl <> []) by (destruct sl; discriminate).
  apply okFr_S in Hok as (_ & Hx & Hc).
  assert (HmR2 := mergedR_peelZeroR _ (mergedR_peelZeroR R HmR)).
  assert (HaR2 := anchoredR_peelZeroR _ (mergedR_peelZeroR R HmR) (anchoredR_peelZeroR R HmR HaR)).
  split; [exact Hx|].
  set (R2 := snd (peelZeroR (snd (peelZeroR R)))) in *.
  destruct Hc as [(Hx2 & Hok)|(Hx2 & Hok)]; rewrite Hx2.
  - change (finishOnesB ((O01, 0) :: (O1, 3 * k + 2) :: sl) 0 R2) with (mk BR ((O01, 0) :: (O1, 3 * k + 2) :: sl) R2).
    cbn [LL RR md]. split; [exact HmLB|]. split; [exact HmR2|]. split; [exact HaR2|].
    rewrite <- pushZeroFromO1_3k.
    assert (Hok' : okD0011 n (3 * k / 3) (compSl sl) (lenL sl) R2 true = true)
      by (replace (3 * k / 3) with k by dlia; exact Hok).
    destruct (d0011_L_alg n (3 * k) sl _ ltac:(dlia) Hm He Hv Hok') as (n' & Hn').
    exists n'. exact Hn'.
  - change (finishOnesB ((O01, 0) :: (O1, 3 * k + 2) :: sl) 1 R2) with (mk ER ((O1, 0) :: (O01, 0) :: (O1, 3 * k + 2) :: sl) R2).
    cbn [LL RR md]. split; [cbn in HmLB |- *; split; [discriminate|exact HmLB]|]. split; [exact HmR2|]. split; [exact HaR2|].
    exists n.
    destruct (k mod 2 =? 0) eqn:Ek.
    + apply Nat.eqb_eq in Ek. destruct (L0_even k sl Hv Ek) as (Hep & Hdiv).
      rewrite vsb_ER_ep; auto; [|lia]. rewrite Hdiv. exact Hok.
    + apply Nat.eqb_neq in Ek. destruct (L0_odd k sl Hms Hv ltac:(dlia)) as (Hep & Hv' & Hc' & Hl').
      rewrite vsb_ER0; auto. rewrite Hc', Hl'. exact Hok.
Qed.

End F03L.
