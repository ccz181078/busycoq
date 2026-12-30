Require Import ZArith NArith Zify ZifyUint63 Lia Uint63.
From BusyCoq Require Import BigUint.

(* BigUint.v's numbers read as N, with the few operations that an evaluator
   needs and BigUint.v does not have: parity and division by a small constant. *)
Definition num (a:BigUint) : N := Z.to_N (toZ a).

Section Numbers.
Local Open Scope uint63_scope.
Definition lit (n:int) : BigUint := if n =? 0 then BigUintNil else BigUintCons n BigUintNil.
Definition npred (a:BigUint) := match dec a 1 with Some b => b | None => BigUintNil end.
Definition neven (a:BigUint) :=
  match a with BigUintNil => true | BigUintCons a0 _ => a0 land 1 =? 0 end.
Definition is1 (a:BigUint) :=
  match a with BigUintCons a0 BigUintNil => a0 =? 1 | _ => false end.
Fixpoint shr (k:int) (a:BigUint) : BigUint :=
  match a with
  | BigUintNil => BigUintNil
  | BigUintCons a0 t =>
    match t with
    | BigUintNil => Cons_simpl ((a0 land mask) >> k) BigUintNil
    | BigUintCons b _ =>
      Cons_simpl (((a0 land mask) >> k) lor ((b << (54 - k)) land mask)) (shr k t)
    end
  end.
Definition ndiv (d:int) (a:BigUint) :=
  if d =? 2 then shr 1 a else if d =? 4 then shr 2 a else if d =? 8 then shr 3 a
  else fst (divmodc a d).
End Numbers.
Notation lt9 c := (Uint63.leb c mask0 = true).
Notation ge1 c := (Uint63.leb 1 c = true).

Lemma num_Z a : Z.of_N (num a) = toZ a.
Proof. apply Z2N.id, toZ_ge0. Qed.
Ltac toz := apply N2Z.inj; rewrite ?N2Z.inj_add, ?N2Z.inj_mul, ?N2Z.inj_min, ?N2Z.inj_succ, ?N2Z.inj_div, ?num_Z.

Lemma num_add a b : num (add a b) = (num a + num b)%N.
Proof. toz. apply add_spec. Qed.
Lemma num_sub a b : num (sub a b) = (num a - num b)%N.
Proof. apply N2Z.inj. rewrite N2Z.inj_sub_max, !num_Z. apply sub_spec. Qed.
Lemma num_succ a : num (succ a) = N.succ (num a).
Proof. toz. rewrite succ_spec. lia. Qed.
Lemma num_pred a : num (npred a) = N.pred (num a).
Proof.
  pose proof (pred_spec a) as H. unfold pred in H. unfold npred.
  pose proof (num_Z a). destruct (dec a 1) as [b|].
  - pose proof (num_Z b). lia.
  - change (num BigUintNil) with 0%N. lia.
Qed.
Lemma num_min a b : num (min a b) = N.min (num a) (num b).
Proof. toz. apply min_spec. Qed.
Lemma num_leb a b : leb a b = (num a <=? num b)%N.
Proof.
  pose proof (num_Z a). pose proof (num_Z b).
  destruct (leb_spec a b); symmetry; [apply N.leb_le|apply N.leb_gt]; lia.
Qed.
Lemma num_is0 a : is0 a = (num a =? 0)%N.
Proof.
  pose proof (num_Z a).
  destruct (is0_spec a); symmetry; [apply N.eqb_eq|apply N.eqb_neq]; lia.
Qed.
Lemma num_lit n : lt9 n -> num (lit n) = Z.to_N (to_Z n).
Proof.
  intro H. apply N2Z.inj. rewrite num_Z, Z2N.id by lia. unfold lit.
  destruct (n =? 0)%uint63 eqn:E; cbn [toZ]; [lia|].
  rewrite mask_spec, Z.mod_small; lia.
Qed.
Lemma num_mul c a : lt9 c -> num (mulc a c) = (Z.to_N (to_Z c) * num a)%N.
Proof. intro H. toz. rewrite mulc_spec by exact H. rewrite Z2N.id by lia. lia. Qed.

Lemma num_even a : neven a = N.even (num a).
Proof.
  replace (N.even (num a)) with (Z.even (toZ a)).
  2:{ rewrite <- num_Z. destruct (num a) as [|[]]; reflexivity. }
  destruct a as [|a0 t]; [reflexivity|]. cbn [neven toZ].
  rewrite Z.even_add, Z.even_mul, mask_spec. change (Z.even (2^54)) with true.
  rewrite Bool.orb_true_r. pose proof (mask1_spec a0) as M.
  assert (P: (to_Z a0 mod 2^54 mod 2 = to_Z a0 mod 2)%Z)
    by (change (2^54)%Z with (2*2^53)%Z; rewrite Z.rem_mul_r by lia;
        rewrite Z.add_mod, (Z.mul_comm 2), Z.mod_mul, Z.add_0_r, !Z.mod_mod by lia; reflexivity).
  rewrite (Zmod_even (to_Z a0 mod 2^54)) in P.
  destruct (Z.even (to_Z a0 mod 2^54)); destruct (a0 land 1 =? 0)%uint63 eqn:E; lia.
Qed.
Lemma lor_shift m x y : (0 <= m -> 0 <= x < 2^m -> Z.lor x (y*2^m) = x + y*2^m)%Z.
Proof.
  intros M X. assert (L: Z.land x (y*2^m) = 0%Z).
  { rewrite <- Z.shiftl_mul_pow2 by lia. apply Z.bits_inj'. intros i I.
    rewrite Z.land_spec, Z.bits_0. destruct (Z.ltb_spec i m).
    - rewrite Z.shiftl_spec_low by lia. apply Bool.andb_false_r.
    - rewrite Z.testbit_eqb by lia.
      rewrite (Z.div_small x) by (split; [lia|]; eapply Z.lt_le_trans; [apply X|apply Z.pow_le_mono_r; lia]).
      reflexivity. }
  rewrite Z.add_nocarry_lxor by exact L. now rewrite Z.lxor_lor.
Qed.
Ltac Zify.zify_post_hook ::= Z.div_mod_to_equations.
Ltac pow_lia :=
  repeat match goal with |- context [(2^(Zpos ?p))%Z] =>
    let v := eval vm_compute in (2^(Zpos p))%Z in change (2^(Zpos p))%Z with v end; 
  lia.
Ltac small_shift K :=
  destruct K as [->|[->| ->]];
  change (to_Z 1) with 1%Z; change (to_Z 2) with 2%Z; change (to_Z 3) with 3%Z;
  change (54-1)%Z with 53%Z; change (54-2)%Z with 52%Z; change (54-3)%Z with 51%Z;
  change (to_Z (54-1)) with 53%Z; change (to_Z (54-2)) with 52%Z; change (to_Z (54-3)) with 51%Z.
Lemma limb_spec k a b : k = 1%uint63 \/ k = 2%uint63 \/ k = 3%uint63 ->
  to_Z (((a land mask) >> k) lor ((b << (54 - k)) land mask))%uint63 =
  ((to_Z a mod 2^54) / 2^(to_Z k) + (to_Z b mod 2^(to_Z k)) * 2^(54 - to_Z k))%Z.
Proof.
  intro K. rewrite lor_spec', lsr_spec, !mask_spec, lsl_spec.
  pose proof (to_Z_bounded b) as B. set (q := to_Z b) in *. set (p := (to_Z a mod 2^54)%Z).
  assert (P: (0 <= p < 2^54)%Z) by (apply Z.mod_pos_bound; lia). clearbody p q.
  small_shift K; cbn [Z.sub Z.add Z.opp Z.pos_sub Pos.pred_double Pos.sub Z.succ_double Z.pred_double Z.double];
  match goal with |- Z.lor ?x ?y = (?x + ?q mod ?k * 2^?m)%Z =>
    replace y with (q mod k * 2^m)%Z by
      (rewrite <- (Znumtheory.Zmod_div_mod (2^54) wB); [change (2^54)%Z with (k*2^m)%Z; symmetry; apply Z.mul_mod_distr_r; discriminate|reflexivity|reflexivity|now exists (2^9)%Z]); apply lor_shift;
    [discriminate|split; [apply Z.div_pos; [apply P|reflexivity]|apply Z.div_lt_upper_bound; [reflexivity|apply P]]] end.
Qed.
Lemma shr_spec k a : k = 1%uint63 \/ k = 2%uint63 \/ k = 3%uint63 ->
  toZ (shr k a) = (toZ a / 2^(to_Z k))%Z.
Proof.
  intro K. induction a as [|a0 t IH].
  { change (toZ (shr k BigUintNil)) with 0%Z. change (toZ BigUintNil) with 0%Z. small_shift K; reflexivity. }
  cbn [shr]. destruct t as [|b r].
  - rewrite Cons_simpl_spec; cbn [toZ]. rewrite !mask_spec, lsr_spec, mask_spec.
    pose proof (to_Z_bounded a0). set (q := to_Z a0) in *. clearbody q. small_shift K; clear -H; pow_lia.
  - rewrite Cons_simpl_spec. set (u := shr k (BigUintCons b r)) in *.
    cbn [toZ] in IH |- *. rewrite IH, mask_spec, limb_spec, !mask_spec by exact K.
    pose proof (to_Z_bounded a0). pose proof (to_Z_bounded b).
    set (T := toZ r) in *. set (q := to_Z a0) in *. set (p := to_Z b) in *. clearbody T q p. clear IH u.
    small_shift K; clear -H H0; pow_lia.
Qed.
Lemma num_div d a : ge1 d -> lt9 d -> num (ndiv d a) = (num a / Z.to_N (to_Z d))%N.
Proof.
  intros P Q. unfold ndiv. toz. rewrite Z2N.id by lia.
  destruct (d =? 2)%uint63 eqn:E2; [apply Uint63.eqb_spec in E2 as ->; rewrite shr_spec by auto; reflexivity|].
  destruct (d =? 4)%uint63 eqn:E4; [apply Uint63.eqb_spec in E4 as ->; rewrite shr_spec by auto; reflexivity|].
  destruct (d =? 8)%uint63 eqn:E8; [apply Uint63.eqb_spec in E8 as ->; rewrite shr_spec by auto; reflexivity|].
  pose proof (divmodc_spec a d P Q) as H. destruct (divmodc a d). apply H.
Qed.

(** Remainders of a division by 2, 4 or 8 are in the lowest limb. *)
Section Low.
Local Open Scope uint63_scope.
Definition low (d:int) (a:BigUint) : BigUint :=
  match a with BigUintNil => BigUintNil | BigUintCons a0 _ => lit (a0 land (d-1)) end.
Definition even_part (a:BigUint) : BigUint :=
  match a with BigUintNil => BigUintNil | BigUintCons a0 t => BigUintCons (a0 land 18014398509481982) t end.
Definition ndivmod (d:int) (a:BigUint) :=
  if d =? 2 then (shr 1 a, low 2 a) else if d =? 4 then (shr 2 a, low 4 a)
  else if d =? 8 then (shr 3 a, low 8 a)
  else let '(q,r) := divmodc a d in (q, lit r).
End Low.
Lemma land_low k a : (0 <= k < 63 -> to_Z (a land (1 << of_Z k - 1))%uint63 = to_Z a mod 2^k)%Z.
Proof.
  intro K. rewrite land_spec'.
  replace (to_Z (1 << of_Z k - 1)%uint63) with (Z.ones k); [apply Z.land_ones; lia|].
  assert (P: (1 <= 2^k < 2^63)%Z) by (split; [apply (Z.pow_le_mono_r 2 0); lia|apply Z.pow_lt_mono_r; lia]).
  rewrite Uint63.sub_spec, lsl_spec, of_Z_spec. rewrite (Z.mod_small k) by (change wB with (2^63)%Z; lia).
  change (to_Z 1) with 1%Z. rewrite Z.mul_1_l, (Z.mod_small (2^k)) by (change wB with (2^63)%Z; lia).
  rewrite Z.mod_small by (change wB with (2^63)%Z; lia). rewrite Z.ones_equiv. lia.
Qed.
Lemma mod_cons a0 t k : (0 <= k <= 54 -> (to_Z a0 mod 2^54 + t * 2^54) mod 2^k = to_Z a0 mod 2^k)%Z.
Proof.
  intro K. replace (2^54)%Z with (2^(54-k) * 2^k)%Z by (rewrite <- Z.pow_add_r by lia; f_equal; lia).
  rewrite Z.mul_assoc, Z.mod_add by (apply Z.pow_nonzero; lia).
  symmetry. apply Znumtheory.Zmod_div_mod; [apply Z.pow_pos_nonneg; lia| |now exists (2^(54-k))%Z].
  apply Z.mul_pos_pos; apply Z.pow_pos_nonneg; lia.
Qed.
Lemma num_low_k k a : (0 <= k <= 9)%Z -> num (low (1 << of_Z k) a) = (num a mod Z.to_N (2^k))%N.
Proof.
  intro K. assert (P: (0 < 2^k)%Z) by (apply Z.pow_pos_nonneg; lia).
  destruct a as [|a0 t]; [cbn [low]; change (num BigUintNil) with 0%N; symmetry; apply N.mod_0_l; lia|].
  cbn [low]. assert (Q: (0 <= to_Z a0 mod 2^k < 2^k)%Z) by (apply Z.mod_pos_bound; lia).
  assert (R: (2^k <= 2^9)%Z) by (apply Z.pow_le_mono_r; lia).
  pose proof (land_low k a0 ltac:(lia)) as L.
  destruct (Z.eq_dec (to_Z a0 mod 2^k) (2^9)) as [E|E]; [lia|].
  rewrite num_lit by (apply Uint63.leb_spec; rewrite L; change (to_Z mask0) with 511%Z; change (2^9)%Z with 512%Z in *; lia).
  rewrite L. apply N2Z.inj. rewrite N2Z.inj_mod, num_Z, !Z2N.id by lia. cbn [toZ].
  rewrite mask_spec, mod_cons by lia. reflexivity.
Qed.
Lemma num_even_part a : num (even_part a) = (2 * (num a / 2))%N.
Proof.
  destruct a as [|a0 t]; [reflexivity|]. toz. cbn [toZ even_part].
  change 18014398509481982%uint63 with (mask - 1)%uint63.
  assert (E: (to_Z ((a0 land (mask - 1)) land mask) = 2 * (to_Z a0 mod 2^54 / 2))%Z).
  { rewrite mask_spec, land_spec'. change (to_Z (mask-1)) with (Z.shiftl (Z.ones 53) 1).
    rewrite <- (Z.land_ones _ 54), <- Z.land_assoc by lia.
    change (Z.land (Z.shiftl (Z.ones 53) 1) (Z.ones 54)) with (Z.shiftl (Z.ones 53) 1).
    rewrite <- (Z.land_ones _ 54) by lia.
    change (2 * (Z.land (to_Z a0) (Z.ones 54) / 2))%Z with (2 * (Z.land (to_Z a0) (Z.ones 54) / 2^1))%Z.
    rewrite <- Z.shiftr_div_pow2, Z.shiftr_land by lia. change (Z.shiftr (Z.ones 54) 1) with (Z.ones 53).
    rewrite Z.mul_comm. change 2%Z with (2^1)%Z. rewrite <- Z.shiftl_mul_pow2 by lia.
    apply Z.bits_inj'. intros i I. rewrite Z.land_spec, !Z.shiftl_spec, Z.land_spec by lia.
    destruct (Z.eq_dec i 0) as [->|]; [cbn; now rewrite Bool.andb_false_r|].
    rewrite Z.shiftr_spec by lia. now replace (i - 1 + 1)%Z with i by lia. }
  rewrite E, mask_spec. pose proof (Z.mod_pos_bound (to_Z a0) (2^54) eq_refl).
  set (p := (to_Z a0 mod 2^54)%Z) in *. clearbody p.
  change (Z.of_N 2) with 2%Z. replace (p + toZ t * 2^54)%Z with (p + (toZ t * 2^53) * 2)%Z by (change (2^54)%Z with (2^53*2)%Z; ring).
  rewrite Z.div_add by discriminate. change (2^54)%Z with (2*2^53)%Z. change (Z.of_N 2) with 2%Z. ring.
Qed.
Lemma num_divmod d a : ge1 d -> lt9 d -> let '(q,r) := ndivmod d a in
  num q = (num a / Z.to_N (to_Z d))%N /\ num r = (num a mod Z.to_N (to_Z d))%N.
Proof.
  intros P Q. pose proof (num_div d a P Q) as D. unfold ndiv in D. unfold ndivmod.
  destruct (d =? 2)%uint63 eqn:E2; [apply Uint63.eqb_spec in E2 as ->; split; [exact D|exact (num_low_k 1 a ltac:(lia))]|].
  destruct (d =? 4)%uint63 eqn:E4; [apply Uint63.eqb_spec in E4 as ->; split; [exact D|exact (num_low_k 2 a ltac:(lia))]|].
  destruct (d =? 8)%uint63 eqn:E8; [apply Uint63.eqb_spec in E8 as ->; split; [exact D|exact (num_low_k 3 a ltac:(lia))]|].
  pose proof (divmodc_spec a d P Q) as H. destruct (divmodc a d) as [q r]. cbn [fst] in D.
  split; [exact D|]. destruct H as [_ H]. pose proof (to_Z_bounded d).
  assert (0 < to_Z d <= 511)%Z.
  { apply Uint63.leb_spec in P. apply Uint63.leb_spec in Q.
    change (to_Z 1) with 1%Z in P. change (to_Z mask0) with 511%Z in Q. lia. }
  rewrite num_lit, H.
  - apply N2Z.inj. rewrite N2Z.inj_mod, num_Z, !Z2N.id by (try lia; apply Z.mod_pos_bound; lia). reflexivity.
  - apply Uint63.leb_spec. rewrite H. change (to_Z mask0) with 511%Z.
    pose proof (Z.mod_pos_bound (toZ a) (to_Z d) ltac:(lia)). lia.
Qed.
Lemma num_subge a b : match subge a b with Some c => (num c + num b = num a)%N | None => True end.
Proof.
  pose proof (subge_spec a b) as H. destruct (subge a b) as [c|]; [|exact I].
  pose proof (num_Z a). pose proof (num_Z b). pose proof (num_Z c). lia.
Qed.
