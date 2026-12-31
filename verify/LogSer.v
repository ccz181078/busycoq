From Coq Require Import Reals Lra Lia ZArith.
Local Open Scope R_scope.

(** ** The series of ln ((1+x)/(1-x)) *)
(* the sum of z^(k+1) / (2(a+k)+1) for k < n *)
Definition od (a:Z) := IZR (2*a+1).
Fixpoint sm (z:R) (a:Z) (n:nat) : R := match n with O => 0 | S n => z * (/ od a + sm z (a+1) n) end.
Lemma sm_app z m : forall n a, sm z a (n+m) = sm z a n + z^n * sm z (a + Z.of_nat n) m.
Proof.
  induction n as [|n IH]; intro a; [cbn [sm Nat.add pow]; rewrite Z.add_0_r; ring|].
  cbn [sm Nat.add pow]. rewrite IH. replace (a + 1 + Z.of_nat n)%Z with (a + Z.of_nat (S n))%Z by lia. ring.
Qed.
(* its derivative *)
Fixpoint ps (x:R) (a:nat) (n:nat) : R := match n with O => 0 | S n => x^(2*a) + ps x (S a) n end.
Fixpoint pt (x:R) (a:nat) (n:nat) : R := match n with O => 0 | S n => x^(S (2*a)) / INR (S (2*a)) + pt x (S a) n end.
Lemma pt_der n : forall a x, derivable_pt_lim (fun x => pt x a n) x (ps x a n).
Proof.
  induction n as [|n IH]; intros a x; [apply derivable_pt_lim_const|]. cbn [pt ps].
  apply (derivable_pt_lim_plus (fun x => x^(S (2*a)) / INR (S (2*a)))); [|apply IH].
  replace (x^(2*a)) with (INR (S (2*a)) * x^(pred (S (2*a))) * / INR (S (2*a)) + x^(S (2*a)) * 0) by
    (cbn [pred]; field; apply not_0_INR; lia).
  apply (derivable_pt_lim_mult (fun x => x^(S (2*a))) (fun _ => / INR (S (2*a)))); [apply derivable_pt_lim_pow|
    apply derivable_pt_lim_const].
Qed.
Lemma ps_geo x n : forall a, ps x a n * (1 - x*x) = x^(2*a) - x^(2*(a+n)).
Proof.
  induction n as [|n IH]; intro a; [rewrite Nat.add_0_r; cbn [ps]; ring|]. cbn [ps]. rewrite Rmult_plus_distr_r, IH.
  replace (S a + n)%nat with (a + S n)%nat by lia. replace (2 * S a)%nat with (2*a+2)%nat by lia. rewrite pow_add. ring.
Qed.
Lemma pt_0 n : forall a, pt 0 a n = 0.
Proof. induction n as [|n IH]; intro a; cbn [pt]; [reflexivity|]. rewrite IH, pow_i by lia. unfold Rdiv. ring. Qed.
Lemma pt_sm x n : forall a, x * pt x a n = x^(2*a) * sm (x*x) (Z.of_nat a) n.
Proof.
  induction n as [|n IH]; intro a; cbn [pt sm]; [ring|]. rewrite Rmult_plus_distr_l, IH.
  replace (Z.of_nat a + 1)%Z with (Z.of_nat (S a)) by lia. replace (2 * S a)%nat with (2*a+2)%nat by lia. rewrite
      pow_add.
  replace (INR (S (2*a))) with (od (Z.of_nat a)) by (unfold od; rewrite INR_IZR_INZ; f_equal; lia).
  cbn [pow]. unfold Rdiv. ring.
Qed.
(* what n terms leave *)
Lemma ln_ser x n : 0 < x -> x*x <= 1/2 -> let z := x*x in let L := x/2 * (ln (1+x) - ln (1-x)) in
  sm z 0 n <= L <= sm z 0 n + z^n.
Proof.
  intros H0 H1 z L. assert (Hx : x < 1) by nra.
  set (f := fun t => ln (1+t) - ln (1-t) - 2 * pt t 0 n). set (f' := fun t => 2 * t^(2*n) / (1 - t*t)).
  destruct (MVT_cor2 f f' 0 x H0) as (c & E & Hc).
  - intros c Hc. unfold f, f'.
    replace (2 * c^(2*n) / (1 - c*c)) with (/ (1+c) * (0+1) - / (1-c) * (0-1) - 2 * ps c 0 n).
    + apply (derivable_pt_lim_minus (fun t => ln (1+t) - ln (1-t))); [apply (derivable_pt_lim_minus (fun t => ln
        (1+t)))|].
      * apply (derivable_pt_lim_comp (fun t => 1+t) ln); [apply (derivable_pt_lim_plus (fun _ => 1) id);
          [apply derivable_pt_lim_const|apply derivable_pt_lim_id]|apply derivable_pt_lim_ln; lra].
      * apply (derivable_pt_lim_comp (fun t => 1-t) ln); [apply (derivable_pt_lim_minus (fun _ => 1) id);
          [apply derivable_pt_lim_const|apply derivable_pt_lim_id]|apply derivable_pt_lim_ln; lra].
      * apply (derivable_pt_lim_scal (fun t => pt t 0 n)), pt_der.
    + pose proof (ps_geo c n 0) as G. cbn [Nat.mul Nat.add pow] in G. assert (N : 1 - c*c <> 0) by nra.
      change (n + (n + 0))%nat with (2*n)%nat in G. set (u := c^(2*n)) in *. clearbody u.
      replace (ps c 0 n) with ((1 - u) / (1-c*c)) by (rewrite <-G; field; exact N). field. repeat split; nra.
  - assert (F : f x = x * f' c).
    { replace (f x) with (f x - f 0) by (unfold f; rewrite pt_0, Rplus_0_r, Rminus_0_r, ln_1; ring). rewrite E. ring. }
    assert (LE : L - sm z 0 n = x/2 * (x * f' c)).
    { rewrite <-F. unfold L, f, z. pose proof (pt_sm x n 0) as P. cbn [Nat.mul pow Z.of_nat] in P. rewrite Rmult_1_l
        in P. rewrite <-P. field. }
    assert (C0 : 0 <= c*c <= z) by (unfold z; nra). assert (G : (1 - c*c) * f' c = 2 * (c*c)^n).
    { unfold f'. rewrite pow_mult. replace (c^2) with (c*c) by ring. field. unfold z in *. lra. }
    pose proof (pow_incr _ _ n C0) as I. pose proof (pow_le (c*c) n ltac:(lra)) as J.
    assert (B : 0 <= f' c) by (unfold z in *; nra). assert (0 <= x/2 * (x * f' c) <= z^n); [|lra].
    replace (x/2 * (x * f' c)) with (z/2 * f' c) by (unfold z; field). fold z in H1. nra.
Qed.
Print Assumptions ln_ser.
