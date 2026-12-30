From BusyCoq Require Import BigUint FibBig BigMul LogSer LogTree LogSum LogTwo FibStack3 GoldenLog FibStack3Read.
From Coq Require Import Reals Lra Lia ZArith.
Local Open Scope R_scope.

(** ** From the real logarithm to the bounds in Z[φ] *)
Definition re (x:Zφ) := IZR (fst x) + IZR (snd x) * phi.
Lemma phi_sq : phi*phi = 1 + phi.
Proof. unfold phi. pose proof s5_sq. nra. Qed.
Lemma phi_gt : 1 < phi. Proof. unfold phi. pose proof s5_bd. lra. Qed.
Lemma re_mul x y : re (x*y)%O = re x * re y.
Proof.
  unfold re, omul. cbn [fst snd]. rewrite !plus_IZR, !mult_IZR.
  replace ((_ + _) * (_ + _)) with (IZR (fst x) * IZR (fst y) + (IZR (fst x) * IZR (snd y) + IZR (snd x) * IZR (fst
      y)) * phi +
    IZR (snd x) * IZR (snd y) * (phi*phi)) by ring. rewrite phi_sq. ring.
Qed.
Lemma re_pw x n : re (pw x n) = re x ^ n.
Proof. induction n as [|n IH]; [unfold re; cbn; ring|]. cbn [pw pow]. now rewrite re_mul, IH. Qed.
Lemma re_sub x y : re (x-y)%O = re x - re y.
Proof. unfold re, osub, oadd, oopp. cbn [fst snd]. rewrite !plus_IZR, !opp_IZR. ring. Qed.
Lemma nn_re x : nn x -> 0 <= re x.
Proof.
  pose proof phi_gt as G. intros [n [A B] ]. apply Rmult_le_reg_r with (r := phi^n); [apply pow_lt; lra|]. rewrite
      Rmult_0_l.
  replace (re x * phi^n) with (re (x * pw φ n)%O) by (rewrite re_mul, re_pw; f_equal; f_equal; unfold re; cbn; ring).
  apply IZR_le in A, B. unfold re. nra.
Qed.
Lemma re_ole x y : re x < re y -> (x <= y)%O.
Proof.
  intro H. unfold ole. destruct (nn_total (y-x)%O) as [N|N]; [exact N|]. apply nn_re in N. replace (-(y-x))%O with
      (x-y)%O in N by ring.
  rewrite re_sub in N. lra.
Qed.
Lemma ln_lt a b m n : 0 < a -> 0 < b -> INR m * ln a < INR n * ln b -> a^m < b^n.
Proof. intros A B H. apply ln_lt_inv; try now apply pow_lt. now rewrite !ln_pw. Qed.
Lemma log_bounds v l : (0 <= v)%Z -> (0 <= l)%Z -> IZR l * ln phi < ln 2 * bw v < (IZR l + 1) * ln phi ->
  Lw (54*v) #2 l /\ Uw (54*v) #2 (l+1).
Proof.
  intros Hv Hl [A B]. pose proof phi_gt as G. assert (E : re φ = phi) by (unfold re; cbn; ring).
  assert (E2 : re #2 = 2) by (unfold re; cbn; ring). assert (Eb : bw v = INR (2^Z.to_nat (54*v))) by (unfold bw;
      rewrite INR_IZR_INZ;
    f_equal; rewrite Nat2Z.inj_pow, Z2Nat.id by lia; reflexivity).
  split; apply re_ole; rewrite !re_pw, E, E2; apply ln_lt; try lra.
  - rewrite <-Eb, INR_IZR_INZ, Z2Nat.id by lia. lra.
  - rewrite <-Eb, INR_IZR_INZ, Z2Nat.id, plus_IZR by lia. lra.
Qed.
Theorem l2_ok V s1 s2 s3 s4 s5 r l : Est V s1 (1/26) -> Est V s2 (1/4801) -> Est V s3 (1/8749) -> Est V s4 (sqrt 5/15)
    ->
  Est V s5 (sqrt 5/73) -> rat V s1 s2 s3 s4 s5 r l = true -> Lw (54*(V-2)) #2 (toZ l) /\ Uw (54*(V-2)) #2 (toZ l + 1).
Proof.
  intros H1 H2 H3 H4 H5 E. eapply rat_ok in E; [|eassumption..]. apply log_bounds; [apply E|apply toZ_ge0|apply E].
Qed.
Print Assumptions l2_ok.
