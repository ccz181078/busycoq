From BusyCoq Require Import BigUint.
From Coq Require Import ZArith Uint63 ZifyUint63 Lia Bool.

(** ** Signed numbers on machine words *)
(* a times b + c, for b below 2^54 *)
Local Open Scope uint63_scope.
Fixpoint mla (a:BigUint) (bH bL c:int) : BigUint := match a with
  | BigUintNil => BigUintCons c BigUintNil
  | BigUintCons a0 a1 => let a0' := a0 land mask in let aH := a0' >> hwB' in let aL := a0' land hmask in let v :=
    aL*bH + aH*bL in
    let c0 := aL*bL + ((v land hmask) << hwB') + c in BigUintCons (c0 land mask) (mla a1 bH bL (aH*bH + (v >> hwB') +
      (c0 >> wB')))
  end.
Lemma lsr_Z a b : to_Z (a >> b) = (to_Z a / 2^to_Z b)%Z. Proof. apply lsr_spec. Qed.
Lemma mla_ok bH bL : (to_Z bH < 2^27)%Z -> (to_Z bL < 2^27)%Z -> forall a c, (to_Z c < 2^54)%Z ->
  toZ (mla a bH bL c) = (toZ a * (to_Z bH * 2^27 + to_Z bL) + to_Z c)%Z.
Proof.
  intros HH HL. pose proof (to_Z_bounded bH) as B1. pose proof (to_Z_bounded bL) as B2.
  induction a as [|a0 a IH]; intros c Hc; pose proof (to_Z_bounded c) as B3; cbn [mla toZ].
  - rewrite mask_spec, Z.mod_small by lia. lia.
  - cbv zeta. pose proof (to_Z_bounded a0) as B4.
    assert (E0 : to_Z (a0 land mask) = (to_Z a0 mod 2^54)%Z) by apply mask_spec.
    pose proof (Z.mod_pos_bound (to_Z a0) (2^54) ltac:(lia)) as B5. rewrite <-E0 in B5. set (x := a0 land mask) in *.
    clearbody x. clear E0 B4 a0.
    assert (E1 : to_Z (x >> hwB') = (to_Z x / 2^27)%Z) by apply lsr_Z.
    assert (E2 : to_Z (x land hmask) = (to_Z x mod 2^27)%Z) by apply hmask_spec.
    pose proof (Z.div_mod (to_Z x) (2^27) ltac:(lia)) as D1.
    pose proof (Z.mod_pos_bound (to_Z x) (2^27) ltac:(lia)) as D2.
    set (aH := x >> hwB') in *. set (aL := x land hmask) in *. rewrite <-E1, <-E2 in *. clearbody aH aL. clear E1 E2.
    assert (D3 : (0 <= to_Z aH < 2^27)%Z) by lia.
    assert (M : forall u w, (0 <= to_Z u < 2^27)%Z -> (0 <= to_Z w < 2^27)%Z -> to_Z (u*w) = (to_Z u * to_Z w)%Z /\
      (0 <= to_Z u * to_Z w <= (2^27-1)*(2^27-1))%Z).
    { intros u w Hu Hw. assert (0 <= to_Z u * to_Z w <= (2^27-1)*(2^27-1))%Z by (split; [apply Z.mul_nonneg_nonneg;
      lia|apply Z.mul_le_mono_nonneg; lia]). rewrite Uint63.mul_spec, Z.mod_small by lia. lia. }
    destruct (M aL bH ltac:(lia) ltac:(lia)) as [M1 N1]. destruct (M aH bL ltac:(lia) ltac:(lia)) as [M2 N2].
    destruct (M aL bL ltac:(lia) ltac:(lia)) as [M3 N3]. destruct (M aH bH ltac:(lia) ltac:(lia)) as [M4 N4]. clear M.
    assert (V : to_Z (aL*bH + aH*bL) = (to_Z aL * to_Z bH + to_Z aH * to_Z bL)%Z) by (rewrite Uint63.add_spec, M1, M2,
      Z.mod_small; lia).
    set (v := aL*bH + aH*bL) in *. clearbody v. assert (E1 : to_Z (v >> hwB') = (to_Z v / 2^27)%Z) by apply lsr_Z.
    assert (E2 : to_Z (v land hmask) = (to_Z v mod 2^27)%Z) by apply hmask_spec.
    pose proof (Z.div_mod (to_Z v) (2^27) ltac:(lia)) as D4.
    pose proof (Z.mod_pos_bound (to_Z v) (2^27) ltac:(lia)) as D5. rewrite <-E1, <-E2 in *.
    set (vH := v >> hwB') in *. set (vL := v land hmask) in *. clearbody vH vL. clear E1 E2.
    assert (E3 : to_Z (vL << hwB') = (to_Z vL * 2^27)%Z) by (rewrite lsl_spec; change (to_Z hwB') with 27%Z;
      rewrite Z.mod_small; lia).
    assert (E4 : to_Z (aL*bL + (vL << hwB') + c) = (to_Z aL * to_Z bL + to_Z vL * 2^27 + to_Z c)%Z) by (rewrite
      !Uint63.add_spec, M3, E3; rewrite (Z.mod_small (_ + _ * _)) by lia; rewrite Z.mod_small; lia).
    set (c0 := aL*bL + (vL << hwB') + c) in *. clearbody c0.
    assert (E5 : to_Z (c0 >> wB') = (to_Z c0 / 2^54)%Z) by apply lsr_Z.
    assert (E6 : to_Z ((c0 land mask) land mask) = (to_Z c0 mod 2^54)%Z) by (rewrite !mask_spec; apply Z.mod_mod;
      lia).
    pose proof (Z.div_mod (to_Z c0) (2^54) ltac:(lia)) as D6.
    pose proof (Z.mod_pos_bound (to_Z c0) (2^54) ltac:(lia)) as D7. rewrite <-E5, <-E6 in *.
    set (cH := c0 >> wB') in *. clearbody cH.
    assert (E7 : to_Z (aH*bH + vH + cH) = (to_Z aH * to_Z bH + to_Z vH + to_Z cH)%Z) by (rewrite !Uint63.add_spec, M4;
      rewrite (Z.mod_small (_ + to_Z vH)) by lia; rewrite Z.mod_small; lia).
    rewrite IH by lia. rewrite E7. set (s := to_Z ((c0 land mask) land mask)) in *. clearbody s.
    replace (to_Z x) with (2^27 * to_Z aH + to_Z aL)%Z by lia. nia.
Qed.
Fixpoint mulv (a b:BigUint) : BigUint := match a with BigUintNil => BigUintNil | BigUintCons a0 a1 =>
  let x := a0 land mask in BigUint.add (BigUintCons 0 (mulv a1 b)) (mla b (x >> hwB') (x land hmask) 0) end.
Lemma mulv_ok a b : toZ (mulv a b) = (toZ a * toZ b)%Z.
Proof.
  induction a as [|a0 a IH]; [reflexivity|]. cbn [mulv toZ]. cbv zeta. pose proof (mask_spec a0) as E.
  pose proof (Z.mod_pos_bound (to_Z a0) (2^54) ltac:(lia)) as B. rewrite <-E in B. set (x := a0 land mask) in *.
  clearbody x.
  assert (E1 : to_Z (x >> hwB') = (to_Z x / 2^27)%Z) by apply lsr_Z.
  assert (E2 : to_Z (x land hmask) = (to_Z x mod 2^27)%Z) by apply hmask_spec.
  pose proof (Z.div_mod (to_Z x) (2^27) ltac:(lia)) as D1.
  pose proof (Z.mod_pos_bound (to_Z x) (2^27) ltac:(lia)) as D2.
  rewrite BigUint.add_spec, mla_ok by (rewrite ?E1, ?E2; change (to_Z 0) with 0%Z; lia). cbn [toZ].
  change (to_Z (0 land mask)) with 0%Z. change (to_Z 0) with 0%Z. rewrite IH, E1, E2.
  replace (to_Z x / 2^27 * 2^27 + to_Z x mod 2^27)%Z with (to_Z x) by lia. ring.
Qed.
(* whole words *)
Fixpoint shlw n (a:BigUint) := match n with O => a | S n => BigUintCons 0 (shlw n a) end.
Fixpoint shrw n (a:BigUint) := match n, a with O, _ => a | S n, BigUintNil => BigUintNil | S n, BigUintCons _ a =>
  shrw n a end.
Definition wz (n:nat) : Z := (54 * Z.of_nat n)%Z.
Lemma wz_S n : (2^wz (S n) = 2^54 * 2^wz n)%Z.
Proof. unfold wz. rewrite <-Z.pow_add_r by lia. f_equal. lia. Qed.
Lemma shlw_ok n a : toZ (shlw n a) = (toZ a * 2^wz n)%Z.
Proof. induction n as [|n IH]; [cbn [shlw]; change (wz 0) with 0%Z; lia|]. cbn [shlw toZ]. rewrite IH, wz_S.
  change (to_Z (0 land mask)) with 0%Z. ring. Qed.
Lemma cons_div a0 a : ((to_Z (a0 land mask) + toZ a * 2^54) / 2^54 = toZ a)%Z.
Proof. rewrite mask_spec, Z.div_add, Z.div_small by (try apply Z.mod_pos_bound; lia). lia. Qed.
Lemma shrw_ok n : forall a, toZ (shrw n a) = (toZ a / 2^wz n)%Z.
Proof.
  induction n as [|n IH]; intro a; [cbn [shrw]; change (2^wz 0)%Z with 1%Z; now rewrite Z.div_1_r|].
  destruct a as [|a0 a]; [cbn [shrw toZ]; symmetry; apply Zdiv_0_l|].
  cbn [shrw toZ]. rewrite IH, wz_S, <-Z.div_div, cons_div by (try apply Z.pow_pos_nonneg; unfold wz; lia). reflexivity.
Qed.
(* r < 54 bits *)
Fixpoint shrb (r:int) (a:BigUint) : BigUint := match a with BigUintNil => BigUintNil | BigUintCons a0 a1 =>
  Cons_simpl (((a0 land mask) >> r) + (((match a1 with BigUintNil => 0 | BigUintCons b _ => b land mask end) << (wB' -
    r)) land mask)) (shrb r a1) end.
Lemma shrb_ok r : (to_Z r < 54)%Z -> forall a, toZ (shrb r a) = (toZ a / 2^to_Z r)%Z.
Proof.
  intro Hr. pose proof (to_Z_bounded r) as B. set (R := to_Z r) in *. set (p := (2^R)%Z). set (q := (2^(54-R))%Z).
  assert (P : (0 < p)%Z) by (apply Z.pow_pos_nonneg; lia). assert (Q : (0 < q)%Z) by (apply Z.pow_pos_nonneg; lia).
  assert (PQ : (p * q = 2^54)%Z) by (unfold p, q; rewrite <-Z.pow_add_r by lia; f_equal; lia).
  induction a as [|a0 a IH]; [cbn [shrb toZ]; symmetry; apply Zdiv_0_l|]. cbn [shrb]. rewrite Cons_simpl_spec.
  cbn [toZ]. rewrite IH.
  assert (Ex : exists y t, to_Z (match a with BigUintNil => 0 | BigUintCons b _ => b land mask end) = y /\
    (0 <= y < 2^54 /\ toZ a = y + t * 2^54 /\ 0 <= t)%Z).
  { destruct a as [|b a']; [exists 0%Z, 0%Z; cbn; lia|]. exists (to_Z (b land mask)), (toZ a'). split; [reflexivity|].
    rewrite mask_spec. pose proof (Z.mod_pos_bound (to_Z b) (2^54) ltac:(lia)). cbn [toZ]. rewrite mask_spec.
    pose proof (toZ_ge0 a'). lia. }
  destruct Ex as (y & t & Ey & Y1 & Y2 & Y3). set (yi := match a with BigUintNil => 0 | BigUintCons b _ => b land mask
    end) in *. clearbody yi.
  pose proof (mask_spec a0) as E0. pose proof (Z.mod_pos_bound (to_Z a0) (2^54) ltac:(lia)) as B0. rewrite <-E0 in B0.
  set (xi := a0 land mask) in *. clearbody xi. clear E0.
  assert (W : to_Z (wB' - r) = (54 - R)%Z) by (rewrite Uint63.sub_spec; change (to_Z wB') with 54%Z; fold R;
    rewrite Z.mod_small; lia).
  assert (S1 : to_Z (xi >> r) = (to_Z xi / p)%Z) by apply lsr_Z.
  assert (S2 : to_Z ((yi << (wB' - r)) land mask) = (q * (y mod p))%Z).
  { rewrite mask_spec, lsl_spec, W, Ey. fold q.
    replace (y * q mod wB mod 2 ^ 54)%Z with (y * q mod 2^54)%Z.
    - rewrite <-PQ, (Z.mul_comm p q), (Z.mul_comm y q). apply Z.mul_mod_distr_l; lia.
    - symmetry. change wB with (2^54 * 2^9)%Z. rewrite Z.rem_mul_r by lia.
      rewrite (Z.mul_comm (2^54) ((_ / _) mod _)), Z.mod_add, Z.mod_mod by lia. reflexivity. }
  pose proof (Z.mod_pos_bound y p P) as Mp. pose proof (Z.div_mod (to_Z xi) p ltac:(lia)) as D1.
  pose proof (Z.mod_pos_bound (to_Z xi) p P) as M1.
  assert (U : (0 <= to_Z xi / p < q)%Z) by (split; [apply Z.div_pos; lia|apply Z.div_lt_upper_bound; lia]).
  assert (T : (0 <= to_Z xi / p + q * (y mod p) < 2^54)%Z) by nia.
  rewrite mask_spec, Uint63.add_spec, S1, S2, (Z.mod_small _ wB), Z.mod_small by (try change wB with (2^63)%Z; lia).
  pose proof (Z.div_mod y p ltac:(lia)) as D2.
  apply (Z.div_unique_pos _ p _ (to_Z xi mod p)); [exact M1|].
  assert (Dt : (toZ a / p = y / p + t * q)%Z). { rewrite Y2, <-PQ.
  replace (y + t * (p*q))%Z with (y + (t*q) * p)%Z by ring. rewrite Z.div_add by lia. reflexivity. }
  rewrite Dt, Y2, <-PQ. nia.
Qed.
Fixpoint mod3 (a:BigUint) : int := match a with BigUintNil => 0 | BigUintCons a0 a => ((a0 land mask) mod 3 + mod3 a)
  mod 3 end.
Lemma mod3_ok a : to_Z (mod3 a) = (toZ a mod 3)%Z.
Proof.
  induction a as [|a0 a IH]; [reflexivity|]. cbn [mod3 toZ]. pose proof (Z.mod_pos_bound (toZ a) 3 ltac:(lia)) as B1.
  pose proof (Z.mod_pos_bound (to_Z (a0 land mask)) 3 ltac:(lia)) as B2.
  rewrite Uint63.mod_spec, Uint63.add_spec, Uint63.mod_spec, IH. change (to_Z 3) with 3%Z.
  rewrite (Z.mod_small _ wB) by (change wB with (2^63)%Z; lia).
  replace (2^54)%Z with (1 + 3 * ((2^54-1)/3))%Z by reflexivity. set (x := to_Z (a0 land mask)).
  set (h := ((2^54-1)/3)%Z). clearbody x h.
  replace (x + toZ a * (1 + 3*h))%Z with (x + toZ a + (toZ a * h) * 3)%Z by ring. rewrite Z.mod_add by lia. symmetry.
  apply Z.add_mod. lia.
Qed.
Local Close Scope uint63_scope.
Local Open Scope Z_scope.

Inductive BZ := Bp (a:BigUint) | Bn (a:BigUint).
Definition val x := match x with Bp a => toZ a | Bn a => - toZ a end.
Definition bsub a b := match subge a b with Some c => Bp c | None => Bn (BigUint.sub b a) end.
Definition badd x y := match x, y with Bp a, Bp b => Bp (BigUint.add a b) | Bn a, Bn b => Bn (BigUint.add a b) | Bp a,
  Bn b => bsub a b | Bn a, Bp b => bsub b a end.
Definition bopp x := match x with Bp a => Bn a | Bn a => Bp a end.
Fixpoint trim a := match a with BigUintNil => a | BigUintCons a0 a => Cons_simpl a0 (trim a) end.
Lemma trim_ok a : toZ (trim a) = toZ a.
Proof. induction a as [|a0 a IH]; [reflexivity|]. cbn [trim]. rewrite Cons_simpl_spec. cbn [toZ]. now rewrite IH. Qed.
Definition bmul x y := match x, y with Bp a, Bp b | Bn a, Bn b => Bp (trim (mulv a b)) | Bp a, Bn b | Bn a, Bp b => Bn
  (trim (mulv a b)) end.
Definition bleb x y := match x, y with Bp a, Bp b => BigUint.leb a b | Bn a, Bn b => BigUint.leb b a | Bn a, Bp b =>
  true | Bp a, Bn b => if is0 a then is0 b else false end.
Definition bshl n x := match x with Bp a => Bp (shlw n a) | Bn a => Bn (shlw n a) end.
Definition bz z := match z with Z.neg p => Bn (ofZ (Z.pos p)) | _ => Bp (ofZ z) end.
Lemma bsub_ok a b : val (bsub a b) = toZ a - toZ b.
Proof. unfold bsub. pose proof (subge_spec a b) as S. destruct (subge a b) as [c|]; cbn [val]; [lia|].
  rewrite BigUint.sub_spec. lia. Qed.
Lemma badd_ok x y : val (badd x y) = val x + val y.
Proof. destruct x, y; cbn [badd val]; rewrite ?bsub_ok, ?BigUint.add_spec; lia. Qed.
Lemma bopp_ok x : val (bopp x) = - val x.
Proof. destruct x; cbn [bopp val]; lia. Qed.
Lemma bmul_ok x y : val (bmul x y) = val x * val y.
Proof. destruct x, y; cbn [bmul val]; rewrite trim_ok, mulv_ok; ring. Qed.
Lemma bleb_ok x y : bleb x y = (val x <=? val y).
Proof.
  destruct x as [a|a], y as [b|b]; cbn [bleb val]; pose proof (toZ_ge0 a); pose proof (toZ_ge0 b).
  - destruct (BigUint.leb_spec a b); symmetry; [apply Z.leb_le|apply Z.leb_gt]; lia.
  - destruct (is0_spec a); [destruct (is0_spec b)|]; symmetry; [apply Z.leb_le|apply Z.leb_gt|apply Z.leb_gt]; lia.
  - symmetry; apply Z.leb_le; lia.
  - destruct (BigUint.leb_spec b a); symmetry; [apply Z.leb_le|apply Z.leb_gt]; lia.
Qed.
Lemma bshl_ok n x : val (bshl n x) = 2^wz n * val x.
Proof. destruct x; cbn [bshl val]; rewrite shlw_ok; ring. Qed.
Lemma bz_ok z : val (bz z) = z.
Proof. destruct z; cbn [bz val]; rewrite ofZ_spec; lia. Qed.
(* x / 2^wz n, and x / (6 * 2^wz n) *)
Definition bshr n x := match x with Bp a => Bp (shrw n a) | Bn a => bz (val x / 2^wz n) end.
Lemma bshr_ok n x : val (bshr n x) = val x / 2^wz n.
Proof. destruct x; cbn [bshr]; [cbn [val]; apply shrw_ok|apply bz_ok]. Qed.
Definition bdiv6 x := match x with Bp a => Bp (fst (divmodc a 6%uint63)) | Bn a => bz (val x / 6) end.
Lemma bdiv6_ok x : val (bdiv6 x) = val x / 6.
Proof. destruct x as [a|a]; cbn [bdiv6]; [|apply bz_ok]. cbn [val].
  pose proof (divmodc_spec a 6%uint63 eq_refl eq_refl) as S. destruct (divmodc a _) as [c d]. cbn [fst]. apply S. Qed.
Definition bmod3 x := match x with Bp a => to_Z (mod3 a) | Bn a => (3 - to_Z (mod3 a)) mod 3 end.
Lemma bmod3_ok x : bmod3 x = val x mod 3.
Proof. destruct x as [a|a]; cbn [bmod3 val]; rewrite mod3_ok; [reflexivity|].
  rewrite <-(Z.mod_add (- toZ a) (toZ a / 3 + 1) 3) by lia. f_equal. pose proof (Z.div_mod (toZ a) 3 ltac:(lia)). lia.
  Qed.

Definition bodd x := match x with Bp (BigUintCons a _) | Bn (BigUintCons a _) => negb (is_even a) | _ => false end.
Lemma odd_limb a : negb (is_even a) = Z.odd (to_Z (a land mask)%uint63).
Proof.
  pose proof (is_even_spec a) as E. rewrite mask_spec, <-Z.bit0_odd, Z.mod_pow2_bits_low, Z.bit0_odd, Zodd_mod by lia.
  destruct (is_even a); rewrite E; reflexivity.
Qed.
Lemma bodd_ok x : bodd x = Z.odd (val x).
Proof.
  destruct x as [ [|a b]|[|a b] ]; try reflexivity; cbn [bodd val toZ];
    rewrite ?Z.odd_opp, odd_limb, Z.odd_add, Z.odd_mul, andb_false_r, xorb_false_r; reflexivity.
Qed.
Definition bhalf x := match x with Bp a => Bp (shrb 1%uint63 a) | Bn a => bz (val x / 2) end.
Lemma bhalf_ok x : val (bhalf x) = val x / 2.
Proof. destruct x; cbn [bhalf]; [cbn [val]; now rewrite shrb_ok|apply bz_ok]. Qed.
(* shift by n bits *)
Definition bsr n x := match x with Bp a => if 0 <=? n then Bp (shrb (Uint63.of_Z (n mod 54)) (shrw (Z.to_nat (n / 54))
  a)) else bz (Z.shiftr (val x) n) | _ => bz (Z.shiftr (val x) n) end.
Lemma bsr_ok n x : val (bsr n x) = Z.shiftr (val x) n.
Proof.
  destruct x as [a|a]; cbn [bsr]; [|apply bz_ok]. destruct (Z.leb_spec 0 n) as [Hn|Hn]; [|apply bz_ok]. cbn [val].
  rewrite Z.shiftr_div_pow2 by exact Hn.
  pose proof (Z.div_mod n 54 ltac:(lia)) as D. pose proof (Z.mod_pos_bound n 54 ltac:(lia)) as M.
  pose proof (Z.div_pos n 54 Hn ltac:(lia)).
  assert (E : to_Z (Uint63.of_Z (n mod 54)) = n mod 54) by (rewrite of_Z_spec, Z.mod_small;
    [reflexivity|change wB with (2^63); lia]).
  rewrite shrb_ok, E, shrw_ok, Z.div_div by (rewrite ?E; try apply Z.pow_nonzero; try apply Z.pow_pos_nonneg;
    unfold wz; lia). f_equal. rewrite <-Z.pow_add_r by (unfold wz; lia). f_equal. unfold wz. lia.
Qed.
(* 2^Q *)
Definition bp2 Q := if 0 <=? Q then bshl (Z.to_nat (Q / 54)) (bz (2^(Q mod 54))) else bz (Z.shiftl 1 Q).
Lemma bp2_ok Q : val (bp2 Q) = Z.shiftl 1 Q.
Proof.
  unfold bp2. destruct (Z.leb_spec 0 Q) as [Hn|Hn]; [|apply bz_ok].
  rewrite bshl_ok, bz_ok, Z.shiftl_mul_pow2, Z.mul_1_l by exact Hn.
  pose proof (Z.div_mod Q 54 ltac:(lia)) as D. pose proof (Z.mod_pos_bound Q 54 ltac:(lia)) as M.
  pose proof (Z.div_pos Q 54 Hn ltac:(lia)).
  rewrite <-Z.pow_add_r by (unfold wz; lia). f_equal. unfold wz. lia.
Qed.
Fixpoint len (a:BigUint) : nat := match a with BigUintNil => O | BigUintCons _ a => S (len a) end.
Lemma len_ok a : toZ a < 2^wz (len a).
Proof.
  induction a as [|x a IH]; [reflexivity|]. cbn [len toZ]. rewrite wz_S. pose proof (mask_spec x) as M.
  pose proof (Z.mod_pos_bound (to_Z x) (2^54) ltac:(lia)). rewrite <-M in *. nia.
Qed.
(* a bound w for d <= w 2^e *)
Definition width d e := match d with
  | Bp a => if bleb (bz (wz (len a))) e then bz 1 else badd (bz (Z.shiftr (toZ a) (val e))) (bz 1)
  | Bn _ => bz 1 end.
Lemma width_ok d e : 0 < val d -> 0 <= val e -> val d <= val (width d e) * 2^val e /\ 0 < val (width d e).
Proof.
  intros Hd He. pose proof (Z.pow_pos_nonneg 2 (val e) ltac:(lia) He) as P.
  destruct d as [a|a]; cbn [width val] in *; [|pose proof (toZ_ge0 a); lia].
  rewrite bleb_ok, bz_ok. destruct (Z.leb_spec (wz (len a)) (val e)) as [L|L]; rewrite ?badd_ok, !bz_ok.
  - pose proof (len_ok a). pose proof (Z.pow_le_mono_r 2 _ _ ltac:(lia) L). lia.
  - rewrite Z.shiftr_div_pow2 by exact He. pose proof (Z.div_mod (toZ a) (2^val e) ltac:(lia)).
    pose proof (Z.mod_pos_bound (toZ a) (2^val e) ltac:(lia)).
    pose proof (Z.div_pos (toZ a) (2^val e) ltac:(lia) ltac:(lia)). lia.
Qed.

Declare Scope B_scope.
Delimit Scope B_scope with B.
Bind Scope B_scope with BZ.
Infix "+" := badd : B_scope.
Infix "*" := bmul : B_scope.
Notation "- x" := (bopp x) : B_scope.
Infix "<=?" := bleb : B_scope.
Definition bmin x y := badd x (bopp y).
Infix "-" := bmin : B_scope.
Definition bltb x y := negb (bleb y x).
Infix "<?" := bltb : B_scope.
Definition beqb x y := if bleb x y then bleb y x else false.
Infix "=?" := beqb : B_scope.
Lemma bmin_ok x y : val (x - y)%B = val x - val y.
Proof. unfold bmin. rewrite badd_ok, bopp_ok. lia. Qed.
Lemma bltb_ok x y : (x <? y)%B = (val x <? val y).
Proof. unfold bltb. rewrite bleb_ok, Z.leb_antisym. now destruct (_ <? _). Qed.
Lemma beqb_ok x y : (x =? y)%B = (val x =? val y).
Proof. unfold beqb. rewrite !bleb_ok. destruct (Z.leb_spec (val x) (val y)), (Z.leb_spec (val y) (val x)); symmetry;
  [apply Z.eqb_eq|apply Z.eqb_neq|apply Z.eqb_neq|apply Z.eqb_neq]; lia. Qed.
Global Opaque badd bmul bopp bleb bshl bshr bdiv6 bmod3 bz val bmin bltb beqb bodd bhalf bsr bp2 width.
Notation "$ z" := (bz z) (at level 5, z at level 4, format "$ z") : B_scope.
Ltac vals := repeat progress rewrite ?bleb_ok, ?bltb_ok, ?beqb_ok, ?badd_ok, ?bmin_ok, ?bmul_ok, ?bopp_ok, ?bshl_ok,
  ?bz_ok,
  ?bshr_ok, ?bdiv6_ok, ?bmod3_ok, ?bodd_ok, ?bhalf_ok, ?bsr_ok, ?bp2_ok in *.
