From BusyCoq Require Import BigUint FibBig BigMul LogSer LogTree LogSum.
From Coq Require Import Uint63 Reals Lra Lia ZArith Bool List.
Local Open Scope R_scope.

(** ** ln 2 / ln φ *)
Definition phi := (1 + sqrt 5) / 2.
(* the limit of the series for z = x^2 *)
Definition Lx x := x/2 * (ln (1+x) - ln (1-x)).
Lemma s5_sq : sqrt 5 * sqrt 5 = 5. Proof. apply sqrt_sqrt. lra. Qed.
Lemma s5_bd : 2 < sqrt 5 < 3.
Proof. pose proof s5_sq. pose proof (sqrt_pos 5). split; nra. Qed.
Lemma Lx_ln a b : 0 < b -> b < a -> 2 * a/b * Lx (b/a) = ln (a+b) - ln (a-b).
Proof.
  intros Hb Ha. unfold Lx. replace (1 + b/a) with ((a+b) * / a) by (field; lra). replace (1 - b/a) with ((a-b) * / a)
      by (field; lra).
  rewrite !ln_mult by (try apply Rinv_0_lt_compat; lra). field. lra.
Qed.
Lemma ln_pw x n : 0 < x -> ln (x^n) = INR n * ln x.
Proof. intro H. induction n as [|n IH]; [cbn; rewrite ln_1; ring|]. cbn [pow]. rewrite ln_mult, IH, S_INR by (try
    apply pow_lt; exact H). ring. Qed.
Lemma ln2_eq : ln 2 = 468 * Lx (1/26) - 9602 * Lx (1/4801) + 69992 * Lx (1/8749).
Proof.
  pose proof (Lx_ln 26 1 ltac:(lra) ltac:(lra)) as A. pose proof (Lx_ln 4801 1 ltac:(lra) ltac:(lra)) as B.
  pose proof (Lx_ln 8749 1 ltac:(lra) ltac:(lra)) as C.
  assert (E : 27^9 * 4800 * 8750^4 = 2 * (25^9 * 4802 * 8748^4)) by lra. apply (f_equal ln) in E.
  rewrite !ln_mult, !ln_pw in E by (try apply pow_lt; lra). cbn [INR] in E.
  replace (26+1) with 27 in A by lra. replace (26-1) with 25 in A by lra. replace (4801+1) with 4802 in B by lra.
  replace (4801-1) with 4800 in B by lra. replace (8749+1) with 8750 in C by lra. replace (8749-1) with 8748 in C by
      lra. lra.
Qed.
Lemma lnphi_eq : 5 * ln phi = sqrt 5 * (45 * Lx (sqrt 5/15) + 73 * Lx (sqrt 5/73)).
Proof.
  pose proof s5_sq as S. pose proof s5_bd as D. set (s := sqrt 5) in *. pose proof (Lx_ln 15 s ltac:(lra) ltac:(lra))
      as A.
  pose proof (Lx_ln 73 s ltac:(lra) ltac:(lra)) as B. assert (P : 0 < phi) by (unfold phi; fold s; lra).
  assert (E : (15+s)^3 * (73+s) = phi^2 * ((15-s)^3 * (73-s))).
  { assert (S2 : s^2 = 5) by (cbn [pow]; lra). assert (S3 : s^3 = 5*s) by (cbn [pow]; rewrite Rmult_1_r, S; ring).
    assert (S4 : s^4 = 25) by (replace (s^4) with (s^2*s^2) by ring; rewrite S2; ring).
    assert (S5 : s^5 = 25*s) by (replace (s^5) with (s^2*s^3) by ring; rewrite S2, S3; ring).
    replace (phi^2) with ((3+s)/2) by (unfold phi; fold s; field_simplify; rewrite S2; field).
    field_simplify. rewrite S5, S4, S3, S2. field. }
  apply (f_equal ln) in E. rewrite !ln_mult, !ln_pw in E by (repeat (exact P || apply pow_lt || apply
      Rmult_lt_0_compat); lra).
  cbn [INR] in E. assert (F : s * (2 * 15/s * Lx (s/15)) = 30 * Lx (s/15)) by (field; lra).
  assert (G : s * (2 * 73/s * Lx (s/73)) = 146 * Lx (s/73)) by (field; lra). rewrite A in F. rewrite B in G.
  assert (H : 5 * ln phi = s * (s * ln phi)) by (rewrite <-Rmult_assoc, S; reflexivity). rewrite H. f_equal. apply
      (f_equal (Rmult s)) in E. lra.
Qed.
Lemma lnphi_pos : 0 < ln phi.
Proof. rewrite <-ln_1. apply ln_increasing; [lra|]. unfold phi. pose proof s5_bd. lra. Qed.

(* five series: about ln 2 / ln φ times 2^(54 (V-2)) *)
Infix "[+]" := BigUint.add (at level 50, left associativity).
Definition kz k a := mulb a (ofZ k).
(* l is the quotient; r is about sqrt 5 times 2^(54 V) *)
Definition rat (V : Z) (s1 s2 s3 s4 s5 r l : BigUint) : bool :=
  let A := kz 468 s1 [+] kz 69992 s3 in let U := BigUint.sub A (kz 9602 s2) in let W := kz 45 s4 [+] kz 73 s5 in
  let l' := shlw 2 l in let W' := shlw 2 W in let Y := mulb l' W in let e1 := ofZ (2^20) in let e2 := ofZ (2^10) in
  (3 <=? V)%Z && BigUint.leb (kz 9602 s2) A && BigUint.leb e2 W && BigUint.leb e1 U && 
    BigUint.leb (mulb r r) (shlw (Z.to_nat (2*V)) (ofZ 5)) &&
    BigUint.leb (shlw (Z.to_nat (2*V)) (ofZ 5)) (mulb (r [+] ofZ 2) (r [+] ofZ 2)) && 
    BigUint.leb (Y [+] mulb l' e2) (mulb r (BigUint.sub U e1)) &&
    BigUint.leb (mulb (r [+] ofZ 2) (U [+] e1) [+] mulb l' e2 [+] shlw 2 e2) (Y [+] W').
(* such r and l *)
Definition rt5 V := let (y,k) := isq5 60 (Z.max 4 (V+1)) in shrw (Z.to_nat (k-V)) (kz 5 y).
Definition l2q V s1 s2 s3 s4 s5 r := quo (mulb r (BigUint.sub (kz 468 s1 [+] kz 69992 s3) (kz 9602 s2))) (-2) (kz 45
    s4 [+] kz 73 s5) (V-2).
Definition Est V s x := IZR (toZ s) - 1 <= Lx x * bw V <= IZR (toZ s) + 4.
Lemma ser_est V H c g p q x : 0 < x -> x*x = IZR (cval p) / IZR (cval q) -> forall s, ser V H c g p q = Some s -> Est
    V s x.
Proof. intros X Z s E. exact (ser_ok V H c g p q s x E X Z). Qed.
Lemma ratio_ok s G T b b2 c L r U W u w e1 e2 : s*s = 5 -> 0 < s -> 1 <= c -> 1 <= b2 -> b = c*b2 -> 0 <= L -> 0 <= r ->
  5*G*b = s*w -> u = T*b -> U-e1 < u < U+e1 -> W-e2 < w < W+e2 -> 0 <= U-e1 -> 0 <= W-e2 -> r*r <= 5*(b*b) ->
  5*(b*b) <= (r+2)*(r+2) -> L*b2*W + L*b2*e2 <= r*(U-e1) -> (r+2)*(U+e1) + L*b2*e2 + e2*b2 <= L*b2*W + W*b2 ->
  L*G < T*c < (L+1)*G.
Proof.
  intros S S0 C B2 -> HL Hr EG -> [U1 U2] [W1 W2] U0 W0 R1 R2 K1 K2. set (b := c*b2) in *.
  assert (B : 0 < b) by (apply Rmult_lt_0_compat; lra). assert (SB : 0 < s*b) by now apply Rmult_lt_0_compat.
  replace (5*(b*b)) with ((s*b)*(s*b)) in * by (rewrite <-S; ring).
  assert (A1 : r <= s*b) by (apply Rsqr_incr_0; unfold Rsqr; lra). assert (A2 : s*b <= r+2) by (apply Rsqr_incr_0;
      unfold Rsqr; lra).
  assert (LB : 0 <= L*b2) by (apply Rmult_le_pos; lra).
  assert (P1 : L*b2*w < s*b*(T*b)).
  { apply Rle_lt_trans with (L*b2*(W+e2)); [apply Rmult_le_compat_l; lra|]. apply Rle_lt_trans with (s*b*(U-e1));
      [|apply Rmult_lt_compat_l; lra]. apply Rle_trans with (r*(U-e1)); [lra|]. apply Rmult_le_compat_r; lra. }
  assert (P2 : s*b*(T*b) < (L+1)*b2*w).
  { apply Rlt_le_trans with (s*b*(U+e1)); [apply Rmult_lt_compat_l; lra|]. apply Rle_trans with ((r+2)*(U+e1));
      [apply Rmult_le_compat_r; lra|]. apply Rle_trans with ((L+1)*b2*(W-e2)); [lra|]. apply Rmult_le_compat_l; [|lra].
    apply Rmult_le_pos; lra. }
  apply (Rmult_lt_compat_l s) in P1, P2; [|lra|lra]. replace (s*(s*b*(T*b))) with (5*(T*(b*b))) in * by (rewrite <-S;
      ring).
  replace (s*(L*b2*w)) with (L*b2*(5*G*b)) in P1 by (rewrite EG; ring).
  replace (s*((L+1)*b2*w)) with ((L+1)*b2*(5*G*b)) in P2 by (rewrite EG; ring).
  assert (F : 0 < 5*b2*b) by (repeat apply Rmult_lt_0_compat; lra).
  split; (apply Rmult_lt_reg_r with (r := 5*b2*b); [exact F|]); unfold b in *; lra.
Qed.
Lemma rat_ok V s1 s2 s3 s4 s5 r l : Est V s1 (1/26) -> Est V s2 (1/4801) -> Est V s3 (1/8749) -> Est V s4 (sqrt 5/15) ->
  Est V s5 (sqrt 5/73) -> rat V s1 s2 s3 s4 s5 r l = true ->
  (0 <= V-2)%Z /\ IZR (toZ l) * ln phi < ln 2 * bw (V-2) < (IZR (toZ l) + 1) * ln phi.
Proof.
  intros H1 H2 H3 H4 H5 C. unfold rat in C. unfold Est in *. cbv zeta in C.
  set (A := kz 468 s1 [+] kz 69992 s3) in *. set (U := BigUint.sub A (kz 9602 s2)) in *. set (W := kz 45 s4 [+] kz 73
      s5) in *.
  repeat (rewrite andb_true_iff in C; destruct C as [C ?]). apply Z.leb_le in C.
  repeat match goal with K : BigUint.leb ?a ?b = true |- _ => destruct (BigUint.leb_spec a b); [clear K|discriminate]
      end.
  assert (Ae : (toZ A = 468 * toZ s1 + 69992 * toZ s3)%Z) by (unfold A, kz; rewrite BigUint.add_spec, !mulb_ok,
      !ofZ_spec; lia).
  assert (We : (toZ W = 45 * toZ s4 + 73 * toZ s5)%Z) by (unfold W, kz; rewrite BigUint.add_spec, !mulb_ok, !ofZ_spec;
      lia).
  assert (Ce : (toZ (kz 9602 s2) = 9602 * toZ s2)%Z) by (unfold kz; rewrite mulb_ok, ofZ_spec; lia).
  assert (Ue : (toZ U = 468 * toZ s1 + 69992 * toZ s3 - 9602 * toZ s2)%Z) by (unfold U; rewrite BigUint.sub_spec; lia).
  rewrite ?BigUint.add_spec, ?mulb_ok, ?BigUint.sub_spec, ?BigUint.add_spec, ?mulb_ok, ?shlw_ok, ?ofZ_spec in * by lia.
  split; [lia|]. rewrite Z.max_r in * by lia. replace (wz (Z.to_nat (2*V))) with (54*V+54*V)%Z in * by (unfold wz; lia).
  rewrite Z.pow_add_r in * by lia. change (2^wz 2)%Z with (2^(54*2))%Z in *.
  assert (Bv : bw V = bw (V-2) * bw 2) by (rewrite <-bw_add by lia; f_equal; lia).
  pose proof (bw_pos (V-2) ltac:(lia)) as Bc. assert (Bb : 1 <= bw 2) by (apply bw_pos; lia).
  pose proof ln2_eq as T2. pose proof lnphi_eq as Tp. pose proof s5_sq as Sq. pose proof s5_bd as Sb. pose proof
      lnphi_pos as Gp.
  pose proof (toZ_ge0 l) as Lp. pose proof (toZ_ge0 r) as Rp.
  apply (f_equal IZR) in Ue, We.
  repeat match goal with K : (_ <= _)%Z |- _ => apply IZR_le in K end.
  repeat rewrite ?mult_IZR, ?plus_IZR, ?minus_IZR in *. fold (bw V) in *. fold (bw 2) in *.
  apply ratio_ok with (s := sqrt 5) (b := bw V) (b2 := bw 2) (r := IZR (toZ r)) (U := IZR (toZ U)) (W := IZR (toZ W))
    (u := ln 2 * bw V) (w := (45 * Lx (sqrt 5/15) + 73 * Lx (sqrt 5/73)) * bw V) (e1 := IZR (2^20)) (e2 := IZR (2^10));
    try assumption; try lra; try (change (IZR (2^20)) with 1048576; change (IZR (2^10)) with 1024; rewrite ?T2; lra).
  rewrite Tp. ring.
Qed.
Print Assumptions rat_ok.
