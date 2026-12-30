From BusyCoq Require Import BigUint FibBig BigMul LogSer LogTree.
From Coq Require Import Reals Lra Lia ZArith Uint63 Bool List.
Local Open Scope Z_scope.

(** ** A series to a given number of words *)
(* quotients and roots by Newton's method; what they give is checked afterwards *)
Definition B1 := BigUintCons 1 BigUintNil.
Definition top k len a := if k <=? len then shrw (Z.to_nat (len-k)) a else shlw (Z.to_nat (k-len)) a.
Definition bpw k := shlw (Z.to_nat k) B1.
(* r <= 2^(54*2k) / (d+1) for the first k words d *)
Fixpoint recip n d len k0 : BigUint*Z := match n with
  | S n => if k0 <=? 4 then (ofZ (2^(108*4) / (toZ (top 4 len d) + 1)), 4) else
    let (r,k) := recip n d len (k0/2+1) in
    let e := BigUint.sub (bpw (k0+k)) (mulb (BigUint.add (top k0 len d) B1) r) in
    (BigUint.add (shlw (Z.to_nat (k0-k)) r) (shrw (Z.to_nat (2*k)) (mulb r e)), k0)
  | O => (BigUintNil, 4) end.
(* about n B^e / d, to w words *)
Definition quo n e d w := let len := to_Z (wlen d 0) in let (r,k) := recip 60 d len (Z.max 4 (w+3)) in
  let j := k + len - e in if 0 <=? j then shrw (Z.to_nat j) (mulb n r) else shlw (Z.to_nat (-j)) (mulb n r).
(* below 2^(54 k) / sqrt 5 *)
Fixpoint isq5 n k0 : BigUint*Z := match n with
  | S n => if k0 <=? 4 then (ofZ (Z.sqrt (2^(108*4) / 5)), 4) else
    let (y,k) := isq5 n (k0/2+1) in let e := BigUint.sub (bpw (2*k)) (mulb y (mla y 0 5 0)) in
    (BigUint.add (shlw (Z.to_nat (k0-k)) y) (shrb 1 (shrw (Z.to_nat (3*k-k0)) (mulb y e))), k0)
  | O => (BigUintNil, 4) end.

Section Ser.
Variables (V : Z) (H c : nat) (g : Z) (p q : int*int).
(* s is the sum of the series of c 2^H terms, x = (b,t) their node and Q the power of q *)
Notation num := (BigUint*Z)%type.
Definition fin (x:num*num) (Q:num) (s:BigUint) : bool :=
  let W := Uint63.of_Z (V+3) in let W1 := Uint63.of_Z (V+2) in let (b,t) := x in let D := nm W W1 b Q in let e := snd
      t + V - snd D in
  let d := fst D in let X := shlw (Z.to_nat e) (fst t) in let Y := mulb s d in let o := Z.of_nat c * 2^Z.of_nat H in
  pok p && pok q && (0 <? cval p) && (2 * cval p <=? cval q) && (0 <=? V) && (V <=? 2^50) && (Nat.leb 4 H) && (Nat.leb
      H 26) &&
    (o <=? 2^50) && (2^g * cval p^16 <=? cval q^16) && (0 <=? g) && (54*V <=? g * (o/16)) && (0 <=? e) &&
    BigUint.leb Y X && BigUint.leb X (BigUint.add Y (BigUint.add d d)).
Definition ser : option BigUint :=
  let W := Uint63.of_Z (V+3) in let W1 := Uint63.of_Z (V+2) in
  let '(l,_,Q,o) := lev W W1 p q c H in let x := node W W1 p q c l 0 in let D := nm W W1 (fst x) Q in
  let s := quo (fst (snd x)) (snd (snd x) + V - snd D) (fst D) V in if fin x Q s then Some s else None.
End Ser.
Lemma Kf_le h : Z.of_nat (Kf h) + 1 = 4^Z.of_nat h.
Proof.
  induction h as [|h IH]; [reflexivity|]. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. cbn [Kf]. lia.
Qed.
(* n small errors together *)
Lemma pow_1u u : (0 <= u)%R -> forall n, (INR n * u <= 1/2)%R -> ((1+u)^n <= 1 + 2 * INR n * u)%R.
Proof.
  intros U n. induction n as [|n IH]; intro H; [cbn; lra|]. rewrite S_INR in *. pose proof (pos_INR n).
  specialize (IH ltac:(nra)). cbn [pow]. nra.
Qed.
Lemma sm_le z : (0 <= z <= 1/2)%R -> forall n a, 0 <= a -> (0 <= sm z a n <= 1)%R.
Proof.
  intros Hz. induction n as [|n IH]; intros a Ha; cbn [sm]; [lra|]. specialize (IH (Z.succ a) ltac:(lia)).
  assert (O : (0 < / od a <= 1)%R). { assert (1 <= od a)%R by (apply IZR_le; lia). split; [apply Rinv_0_lt_compat;
      lra|].
    rewrite <-Rinv_1. apply Rinv_le_contravar; lra. }
  change (a+1) with (Z.succ a). nra.
Qed.
Lemma bt_pos n : forall a, 0 <= a -> (0 < bt a n)%R.
Proof.
  induction n as [|n IH]; intros a Ha; cbn [bt]; [lra|]. apply Rmult_lt_0_compat; [apply IZR_lt; lia|apply IH; lia].
Qed.
(* the terms left out *)
Lemma tail_ok g p q m V : 0 <= g -> 0 <= V -> 0 < p -> 0 < q -> 2^g * p^16 <= q^16 -> 54*V <= g * Z.of_nat m ->
  ((IZR p / IZR q)^(16*m) * bw V <= 1)%R.
Proof.
  intros Hg HV Hp Hq C G. set (z := (IZR p / IZR q)%R). assert (Q : (0 < IZR q)%R) by now apply IZR_lt.
  assert (P : (0 < IZR p)%R) by now apply IZR_lt. assert (Hz : (0 < z)%R) by now apply Rdiv_lt_0_compat.
  assert (G0 : (0 < IZR (2^g))%R) by (apply IZR_lt, Z.pow_pos_nonneg; lia).
  assert (A : (z^16 * IZR (2^g) <= 1)%R).
  { apply IZR_le in C. rewrite mult_IZR, <-!(pow_IZR _ 16) in C. unfold z, Rdiv. rewrite Rpow_mult_distr, pow_inv by
      lra.
    pose proof (pow_lt _ 16 Q) as Q16. apply Rmult_le_reg_r with (r := (IZR q^16)%R); [exact Q16|]. field_simplify;
        lra. }
  apply Rle_trans with ((z^16 * IZR (2^g))^m)%R; [|rewrite <-(pow1 m); apply pow_incr; split; [|exact A]; apply
      Rmult_le_pos;
    [apply pow_le|]; lra].
  rewrite pow_mult, Rpow_mult_distr. apply Rmult_le_compat_l; [apply pow_le, pow_le; lra|].
  unfold bw. rewrite pow_IZR, <-Z.pow_mul_r by lia. apply IZR_le, Z.pow_le_mono_r; lia.
Qed.
(* the rounding *)
Lemma err_ok S B f s vt vD T D : (0 < D -> 0 <= S <= 1 -> 0 <= vt -> 0 <= vD -> 0 <= s -> 1 <= B -> T = S * D -> vt <=
    T <= vt * f ->
  vD <= D <= vD * f -> s * vD <= vt * B <= (s+2) * vD -> 1 <= f -> (f - 1) * B <= 1/16 -> s - 1 <= S * B <= s + 3)%R.
Proof.
  intros HD HS Ht HvD Hs HB E [T1 T2] [D1 D2] [L1 L2] Hf He.
  assert (A : (s <= S * B * f)%R). { apply Rmult_le_reg_r with (1 := HD). replace (S * B * f * D)%R with (T * B * f)%R
      by (subst T; ring).
    apply Rle_trans with (s * vD * f)%R; [rewrite Rmult_assoc; now apply Rmult_le_compat_l|]. apply Rmult_le_compat_r;
        [lra|].
    eapply Rle_trans; [exact L1|]. apply Rmult_le_compat_r; lra. }
  assert (C : (S * B <= (s+2) * f)%R). { apply Rmult_le_reg_r with (1 := HD). replace (S * B * D)%R with (T * B)%R by
      (subst T; ring).
    apply Rle_trans with (vt * f * B)%R; [apply Rmult_le_compat_r; lra|]. apply Rle_trans with ((s+2) * vD * f)%R;
      [replace (vt * f * B)%R with (vt * B * f)%R by ring; apply Rmult_le_compat_r; lra|].
    replace ((s+2) * vD * f)%R with ((s+2) * f * vD)%R by ring. apply Rmult_le_compat_l; [apply Rmult_le_pos;
        lra|exact D1]. }
  assert (F1 : (0 <= S * (B * (f-1)) <= 1/16)%R) by (split; [repeat apply Rmult_le_pos; lra|]; assert (0 <= B *
      (f-1))%R by (apply
    Rmult_le_pos; lra); nra).
  assert (F0 : (0 <= (f-1) * (B-1))%R) by (apply Rmult_le_pos; lra). assert (F2 : (f - 1 <= 1/16)%R) by lra. assert
      (F3 : (s <= S * B + 1/16)%R) by lra.
  assert (F4 : ((s+2) * (f-1) <= (B + 1/16 + 2) * (f-1))%R) by (apply Rmult_le_compat_r; [lra|]; nra). split; lra.
Qed.
Lemma fin_ok V H c g p q x Q s y : let W := Uint63.of_Z (V+3) in let W1 := Uint63.of_Z (V+2) in
  Is W1 (Kf H) Q (IZR (cval q)^(c*2^H)) -> Nd W1 p q c H 0 x -> fin V H c g p q x Q s = true ->
  (0 < y)%R -> (y*y = IZR (cval p) / IZR (cval q))%R ->
  let L := (y/2 * (ln (1+y) - ln (1-y)) * bw V)%R in (IZR (toZ s) - 1 <= L <= IZR (toZ s) + 4)%R.
Proof.
  intros W W1 IQ [Tb Tt] C Hx Z L. unfold fin in C. fold W W1 in C. destruct x as [b t]. cbn [fst snd] in Tb, Tt.
      rename y into x.
  set (D := nm W W1 b Q) in *. set (e := snd t + V - snd D) in *. set (d := fst D) in *. set (o := Z.of_nat c *
      2^Z.of_nat H) in *. cbv zeta in C.
  repeat (rewrite andb_true_iff in C; destruct C as [C ?]). repeat match goal with K : (_ <=? _) = true |- _ => apply
      Z.leb_le in K
    | K : (_ <? _) = true |- _ => apply Z.ltb_lt in K | K : Nat.leb _ _ = true |- _ => apply Nat.leb_le in K end.
  rename C into Pp. assert (Eo : o = Z.of_nat (c * 2^H)) by (unfold o; rewrite Nat2Z.inj_mul, Nat2Z.inj_pow;
      reflexivity). clearbody o.
  set (n := (c * 2^H)%nat) in *. pose proof (nm_ok W W1 _ _ _ _ _ _ Tb IQ) as TD. fold D in TD.
  assert (Hu : 0 <= V+2 < 2^51) by lia. assert (Ew : to_Z W1 = V+2) by (unfold W1; rewrite of_Z_spec, Z.mod_small;
      [reflexivity|
    change wB with (2^63); lia]).
  assert (En : exists m, n = (16 * m)%nat) by (exists (c * 2^(H-4))%nat; unfold n; replace H with (4 + (H-4))%nat at 1
      by lia;
    rewrite Nat.pow_add_r; change (2^4)%nat with 16%nat; lia).
  destruct En as [m En]. assert (Em : o / 16 = Z.of_nat m) by (rewrite Eo, En, Nat2Z.inj_mul, Z.mul_comm; apply
      Z.div_mul; lia).
  rewrite Em in *. set (z := (x*x)%R) in *. assert (Hz : (0 < z)%R) by (unfold z; nra).
  assert (Hz' : (z <= 1/2)%R).
  { rewrite Z. apply Rmult_le_reg_r with (r := IZR (cval q)); [apply IZR_lt; lia|]. unfold Rdiv. rewrite Rmult_assoc,
      Rinv_l by
      (apply not_0_IZR; lia). assert (IZR (2 * cval p) <= IZR (cval q))%R by now apply IZR_le. rewrite mult_IZR in *.
          lra. }
  pose proof (ln_ser x n Hx Hz') as LS. cbv zeta in LS. fold z in LS.
  pose proof (tail_ok g (cval p) (cval q) m V ltac:(assumption) ltac:(assumption) ltac:(assumption) ltac:(lia)
      ltac:(assumption)
    ltac:(assumption)) as TL. rewrite <-Z, <-En in TL.
  assert (HB : (1 <= bw V)%R) by now apply bw_pos.
  enough (IZR (toZ s) - 1 <= sm z 0 n * bw V <= IZR (toZ s) + 3)%R by (unfold L; set (M := (x/2 * (ln (1+x) - ln
      (1-x)))%R) in *; destruct LS as [LS1 LS2];
    apply (Rmult_le_compat_r (bw V) _ _ ltac:(lra)) in LS1, LS2; rewrite Rmult_plus_distr_r in LS2; lra).
  destruct TD as (TD0 & TD1 & TD2), Tt as (Tt0 & Tt1 & Tt2). rewrite Ew in *.
  set (u := (/ bw (V+2))%R) in *. assert (Uu : (u * bw (V+2) = 1)%R) by (apply Rinv_l; pose proof (bw_pos (V+2)
      ltac:(lia)); lra).
  pose proof (Kf_le H) as KK. assert (K4 : 4^Z.of_nat H <= 4^26) by (apply Z.pow_le_mono_r; lia).
  assert (B2 : bw (V+2) = (bw V * bw 2)%R) by (apply bw_add; lia). pose proof (bw_pos (V+2) ltac:(lia)) as B3.
  assert (B4 : bw 2 = IZR (2^108)) by reflexivity.
  assert (U0 : (0 < u)%R) by (apply Rinv_0_lt_compat; lra).
  set (K := S (Kf H + Kf H)) in *. assert (K5 : (INR K <= IZR (2^53))%R) by (rewrite INR_IZR_INZ; apply IZR_le; unfold
      K; lia).
  assert (Ku : (INR K * (u * bw V) <= 1/32)%R).
  { assert (E0 : (u * bw V * IZR (2^108) = 1)%R) by (rewrite <-B4, Rmult_assoc, <-B2; exact Uu).
    assert (0 < u * bw V)%R by (apply Rmult_lt_0_compat; lra). apply Rle_trans with (IZR (2^53) * (u * bw V))%R;
      [apply Rmult_le_compat_r; lra|]. replace (IZR (2^108)) with (IZR (2^53) * IZR (2^55))%R in E0 by (now rewrite
          <-mult_IZR).
    assert (32 <= IZR (2^55))%R by (apply IZR_le; lia). assert (0 < IZR (2^53) * (u * bw V))%R by (apply
        Rmult_lt_0_compat;
      [apply IZR_lt; lia|assumption]). nra. }
  assert (Kv : (INR K * u <= 1/32)%R) by (assert (0 <= INR K * u)%R by (apply Rmult_le_pos; [apply pos_INR|lra]); nra).
  pose proof (pow_1u u ltac:(lra) K ltac:(lra)) as F. assert (F1 : (1 <= (1+u)^K)%R) by (apply pow_R1_Rle; lra).
  assert (Tt3 : (tsum p q 0 n <= vl t * (1+u)^K)%R) by (eapply Rle_trans; [exact Tt2|]; apply Rmult_le_compat_l;
    [now apply vl_pos|apply Rle_pow; [lra|unfold K; lia] ]).
  pose proof (vl_pos t Tt0). pose proof (vl_pos D TD0).
  apply err_ok with (f := ((1+u)^K)%R) (vt := vl t) (vD := vl D) (T := tsum p q 0 n) (D := (bt 0 n * IZR (cval
      q)^n)%R); try assumption.
  - apply Rmult_lt_0_compat; [apply bt_pos; lia|]. apply pow_lt, IZR_lt. lia.
  - apply sm_le; [lra|lia].
  - apply IZR_le, toZ_ge0.
  - unfold tsum. rewrite <-Z. reflexivity.
  - split; assumption.
  - split; assumption.
  - destruct (BigUint.leb_spec (mulb s d) (shlw (Z.to_nat e) (fst t))) as [G1|]; [|discriminate].
    destruct (BigUint.leb_spec (shlw (Z.to_nat e) (fst t)) (BigUint.add (mulb s d) (BigUint.add d d))) as [G2|];
        [|discriminate].
    rewrite !BigUint.add_spec, shlw_ok, mulb_ok in *. replace (wz (Z.to_nat e)) with (54*e) in * by (unfold wz; lia).
    apply IZR_le in G1, G2. rewrite ?plus_IZR, !mult_IZR in *. fold (bw e) in *. unfold vl. fold d.
    assert (Ee : (bw (snd t) * bw V = bw e * bw (snd D))%R) by (rewrite <-!bw_add by assumption; f_equal; unfold e;
        lia).
    pose proof (bw_pos (snd D) TD0). apply (Rmult_le_compat_r (bw (snd D)) _ _ ltac:(lra)) in G1, G2.
    replace (IZR (toZ (fst t)) * bw (snd t) * bw V)%R with (IZR (toZ (fst t)) * bw e * bw (snd D))%R by
      (rewrite !Rmult_assoc, Ee; reflexivity). split; lra.
  - replace (((1+u)^K - 1) * bw V)%R with ((1+u)^K * bw V - bw V)%R by ring. nra.
Qed.
Lemma ser_ok V H c g p q s y : ser V H c g p q = Some s -> (0 < y)%R -> (y*y = IZR (cval p) / IZR (cval q))%R ->
  let L := (y/2 * (ln (1+y) - ln (1-y)) * bw V)%R in (IZR (toZ s) - 1 <= L <= IZR (toZ s) + 4)%R.
Proof.
  intros E Hy Y. unfold ser in E. pose proof (lev_ok (Uint63.of_Z (V+3)) (Uint63.of_Z (V+2)) p q c) as T.
  destruct (lev _ _ p q c H) as [ [ [l P] Q] o] eqn:El. cbv zeta in E.
  match type of E with (if ?b then _ else _) = _ => destruct b eqn:C; [|discriminate] end. injection E as E. rewrite E
      in C.
  pose proof C as C'. unfold fin in C'. destruct (node _ _ p q c l 0) as [b t] eqn:En. cbv zeta in C'.
  repeat (rewrite andb_true_iff in C'; destruct C' as [C' ?]). repeat match goal with K : (_ <=? _) = true |- _ =>
      apply Z.leb_le in K
    | K : (_ <? _) = true |- _ => apply Z.ltb_lt in K end.
  specialize (T ltac:(assumption) ltac:(assumption) ltac:(lia) H). rewrite El in T. destruct T as (_ & [_ IQ] & T).
  refine (fin_ok V H c g p q (b,t) Q s y IQ _ C Hy Y). rewrite <-En. apply T; [lia|].
  rewrite Nat2Z.inj_mul, Nat2Z.inj_pow. lia.
Qed.
