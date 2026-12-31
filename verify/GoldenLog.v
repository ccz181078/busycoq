(** * Bounds for logarithms to the base φ = (1+√5)/2, with integers only *)
From Coq Require Import ZArith Lia List Ring.
Import ListNotations.
Open Scope Z_scope.

(* the ring Z[φ]: (p,q) is p + q φ *)
Definition Zφ := (Z*Z)%type.
Definition ofz (z:Z) : Zφ := (z,0).
Definition oadd (x y:Zφ) : Zφ := (fst x + fst y, snd x + snd y).
Definition omul (x y:Zφ) : Zφ := (fst x * fst y + snd x * snd y, fst x * snd y + snd x * fst y + snd x * snd y).
Definition oopp (x:Zφ) : Zφ := (- fst x, - snd x).
Definition osub x y := oadd x (oopp y).
Declare Scope O_scope.
Delimit Scope O_scope with O.
Bind Scope O_scope with Zφ.
Infix "+" := oadd : O_scope.
Infix "*" := omul : O_scope.
Infix "-" := osub : O_scope.
Notation "- x" := (oopp x) : O_scope.
Notation "# z" := (ofz z) (at level 5, format "# z").
Notation φ := ((0,1):Zφ).
Ltac opair := repeat match goal with x : Zφ |- _ => destruct x end; unfold osub, oadd, oopp, omul, ofz; cbn [fst snd];
  f_equal; ring.
Lemma ofz_add a b : #(a+b) = (#a + #b)%O. Proof. opair. Qed.
Lemma ofz_mul a b : #(a*b) = (#a * #b)%O. Proof. opair. Qed.
Lemma ofz_sub a b : #(a-b) = (#a - #b)%O. Proof. opair. Qed.
Lemma ofz_opp a : #(-a) = (- #a)%O. Proof. opair. Qed.
Lemma O_ring : ring_theory #0 #1 oadd omul osub oopp eq.
Proof. constructor; intros; opair. Qed.
Lemma O_morph : ring_morph #0 #1 oadd omul osub oopp (@eq Zφ) 0 1 Z.add Z.mul Z.sub Z.opp Z.eqb ofz.
Proof. constructor; intros; try reflexivity; try opair. now apply Z.eqb_eq in H as ->. Qed.
Ltac Zcst t := match t with ofz ?z => match isZcst z with true => z | _ => constr:(InitialRing.NotConstant) end | _ =>
  constr:(InitialRing.NotConstant) end.
Add Ring Oring : O_ring (morphism O_morph, constants [Zcst]).

(* x is not negative: both coordinates of some x φ^n are not negative *)
Fixpoint pw (x:Zφ) n := match n with 0%nat => #1 | S n => (x * pw x n)%O end.
Definition co (x:Zφ) := 0 <= fst x /\ 0 <= snd x.
Definition nn x := exists n, co (x * pw φ n)%O.
Definition ole x y := nn (y - x)%O.
Infix "<=" := ole : O_scope.
Lemma pw_add x a b : pw x (a+b) = (pw x a * pw x b)%O.
Proof. induction a; cbn [pw Nat.add]; [ring|rewrite IHa; ring]. Qed.
Lemma pw_mul x a b : pw x (a*b) = pw (pw x a) b.
Proof. induction b; [now rewrite Nat.mul_0_r|]. rewrite Nat.mul_succ_r, Nat.add_comm, pw_add, IHb. reflexivity. Qed.
Lemma pw_dist x y n : pw (x*y) n = (pw x n * pw y n)%O.
Proof. induction n; cbn [pw]; [ring|rewrite IHn; ring]. Qed.
Lemma pw_ofz z n : pw #z n = #(z ^ Z.of_nat n).
Proof. induction n; [reflexivity|]. cbn [pw]. rewrite IHn, <-ofz_mul, Nat2Z.inj_succ, Z.pow_succ_r by lia.
  reflexivity. Qed.
Lemma pw_1 n : pw #1 n = #1.
Proof. rewrite pw_ofz, Z.pow_1_l by lia. reflexivity. Qed.
Lemma co_mul x y : co x -> co y -> co (x*y)%O.
Proof. destruct x, y. unfold co, omul; cbn [fst snd]. nia. Qed.
Lemma co_φ n : co (pw φ n).
Proof. induction n; [split; cbn; lia|]. apply co_mul; [split; cbn; lia|exact IHn]. Qed.
Lemma co_nn x : co x -> nn x.
Proof. exists 0%nat. cbn [pw]. replace (x * #1)%O with x by ring. exact H. Qed.
Lemma nn_ge x n k : co (x * pw φ n)%O -> co (x * pw φ (n+k))%O.
Proof. intro H. rewrite pw_add. replace (x * (pw φ n * pw φ k))%O with (x * pw φ n * pw φ k)%O by ring.
  apply co_mul, co_φ. exact H. Qed.
Lemma nn_add x y : nn x -> nn y -> nn (x+y)%O.
Proof.
  intros [n Hn] [m Hm]. exists (n+m)%nat. apply (nn_ge _ _ m) in Hn. apply (nn_ge _ _ n) in Hm.
  rewrite (Nat.add_comm m n) in Hm.
  replace ((x+y) * pw φ (n+m))%O with (x * pw φ (n+m) + y * pw φ (n+m))%O by ring.
  unfold co, oadd in *; cbn [fst snd]. lia.
Qed.
Lemma nn_mul x y : nn x -> nn y -> nn (x*y)%O.
Proof.
  intros [n Hn] [m Hm]. exists (n+m)%nat. rewrite pw_add.
  replace (x * y * (pw φ n * pw φ m))%O with (x * pw φ n * (y * pw φ m))%O by ring. apply co_mul; assumption.
Qed.
Lemma nn_pw x n : nn x -> nn (pw x n).
Proof. intro H. induction n; [apply co_nn; split; cbn; lia|apply nn_mul; assumption]. Qed.
Lemma nn_φ n : nn (pw φ n). Proof. apply co_nn, co_φ. Qed.
Lemma nn_ofz z : nn #z <-> 0 <= z.
Proof.
  split; [|intro; apply co_nn; split; cbn; lia]. intros [n H].
  assert (E : 0 <= fst (pw φ n) /\ 0 <= snd (pw φ n) /\ 1 <= fst (pw φ n) + snd (pw φ n)).
  { clear H. induction n; [cbn; lia|]. cbn [pw]. unfold omul; cbn [fst snd]. lia. }
  destruct (pw φ n) as [a b]. unfold co, omul, ofz in H. cbn [fst snd] in *. nia.
Qed.
(* one of x and -x is not negative *)
Lemma nn_total x : nn x \/ nn (-x)%O.
Proof.
  destruct x as [p q]. enough (H : forall k p q, Z.abs p + Z.abs q < k ->
    nn (p,q) \/ nn (-(p,q))%O) by (apply (H (Z.abs p + Z.abs q + 1)); lia).
  clear p q. intro k. destruct (Z.le_gt_cases 0 k) as [Hk|]; [|intros; lia]. revert k Hk.
  apply (natlike_ind (fun k => forall p q, Z.abs p + Z.abs q < k -> nn (p,q) \/ nn (-(p,q))%O)); [intros; lia|].
  intros k _ IH p q H.
  assert (D : (0 <= p /\ 0 <= q) \/ (p <= 0 /\ q <= 0) \/ (p < 0 < q) \/ (q < 0 < p)) by lia.
  destruct (Z.le_gt_cases 0 (p+q)) as [E|E]; destruct D as [D|[D|[D|D]]];
    try (left; apply co_nn; exact D); try (right; apply co_nn; split; cbn; lia);
    try (left; exists 1%nat; split; cbn; lia); try (right; exists 1%nat; split; cbn; lia);
  destruct (IH q (p+q) ltac:(lia)) as [[n G]|[n G]]; [left|right|left|right]; exists (S n); cbn [pw];
  match goal with G : co (?x * _)%O |- co (?y * _)%O => replace (y * (φ * pw φ n))%O with (x * pw φ n)%O;
    [exact G|] end;
  replace ((q,p+q):Zφ) with ((p,q) * φ)%O by opair; ring.
Qed.

Lemma ole_refl x : (x <= x)%O. Proof. unfold ole. replace (x-x)%O with (#0) by ring. now apply nn_ofz. Qed.
Lemma ole_trans x y z : (x <= y -> y <= z -> x <= z)%O.
Proof. unfold ole. intros H G. replace (z-x)%O with ((y-x) + (z-y))%O by ring. apply nn_add; assumption. Qed.
Lemma ole_mul x x' y y' : nn x -> nn y' -> (x <= x' -> y <= y' -> x*y <= x'*y')%O.
Proof. unfold ole. intros A B H G. replace (x'*y'-x*y)%O with ((x'-x)*y' + x*(y'-y))%O by ring.
  apply nn_add; apply nn_mul; assumption. Qed.
Lemma ole_nn x y : nn x -> (x <= y)%O -> nn y.
Proof. unfold ole. intros A H. replace y with (x + (y-x))%O by ring. apply nn_add; assumption. Qed.
Lemma ole_pw x y n : nn x -> (x <= y -> pw x n <= pw y n)%O.
Proof. intros A H. induction n; [apply ole_refl|]. apply ole_mul; auto. apply nn_pw, (ole_nn x); assumption. Qed.
Lemma ole_ofz a b : (#a <= #b)%O <-> a <= b.
Proof. unfold ole. rewrite <-ofz_sub, nn_ofz. lia. Qed.
Lemma ole_φ a b : (a <= b)%nat -> (pw φ a <= pw φ b)%O.
Proof.
  intro H. replace b with (a + (b-a))%nat by lia. rewrite pw_add. generalize (b-a)%nat as k. intro k.
  replace (pw φ a) with (pw φ a * #1)%O at 1 by ring. apply ole_mul; [apply nn_φ|apply nn_φ|apply ole_refl|].
  induction k; [apply ole_refl|]. cbn [pw]. replace (#1) with (#1 * #1)%O by ring.
  apply ole_mul; [now apply nn_ofz|apply nn_φ| |exact IHk]. exists 1%nat. split; cbn; lia.
Qed.
(* cancelling *)
Lemma can_φ n x y : (x * pw φ n <= y * pw φ n)%O -> (x <= y)%O.
Proof.
  unfold ole. intros [k H]. exists (n+k)%nat. rewrite pw_add.
  replace ((y-x) * (pw φ n * pw φ k))%O with ((y * pw φ n - x * pw φ n) * pw φ k)%O by ring. exact H.
Qed.
Lemma can_ofz z x y : 0 < z -> (x * #z <= y * #z)%O -> (x <= y)%O.
Proof.
  unfold ole. intros Hz [k H]. exists k. replace ((y * #z - x * #z) * pw φ k)%O with (#z * ((y-x) * pw φ k))%O in
    H by ring.
  destruct ((y-x) * pw φ k)%O as [a b]. unfold co, omul, ofz in *; cbn [fst snd] in *. nia.
Qed.

(* √5, and φ^n = √5 F_n up to 1 *)
Definition s5 : Zφ := (-1,2).
Lemma pw_norm n : let '(a,b) := pw φ n in a*a + a*b - b*b = 1 \/ a*a + a*b - b*b = -1.
Proof. induction n; [left; reflexivity|]. cbn [pw]. destruct (pw φ n) as [a b]. unfold omul; cbn [fst snd]. nia. Qed.
Lemma near n : (2 <= n)%nat -> (s5 * #(snd (pw φ n)) <= pw φ n + #1 /\ pw φ n <= s5 * #(snd (pw φ n)) + #1)%O.
Proof.
  intro H. assert (E : 1 <= fst (pw φ n) /\ 0 <= snd (pw φ n)).
  { destruct n as [|[|n]]; try lia. cbn [pw]. pose proof (co_φ n) as [A B]. destruct n; [cbn; lia|].
    assert (F : 1 <= snd (pw φ (S n))). { clear. induction n; [cbn; lia|]. cbn [pw] in *.
    pose proof (co_φ n) as [A B]. unfold omul in *; cbn [fst snd] in *. lia. }
    unfold omul in *; cbn [fst snd] in *. lia. }
  pose proof (pw_norm n) as N. split; exists n; destruct (pw φ n) as [a b];
    unfold co, s5, osub, oopp, oadd, omul, ofz in *; cbn [fst snd] in *; lia.
Qed.
Lemma bern X h n : nn X -> nn (X - #h)%O -> 0 <= h ->
  (pw X n * (X - #(h * Z.of_nat n)) <= pw (X - #h) n * X)%O.
Proof.
  intros HX Hh H. induction n as [|n IH].
  - cbn [pw]. replace (h * Z.of_nat 0) with 0 by lia. replace (#1 * (X - #0))%O with (#1 * X)%O by ring. apply ole_refl.
  - rewrite Nat2Z.inj_succ. unfold ole in *. cbn [pw]. set (k := Z.of_nat n) in *.
    replace ((X - #h) * pw (X - #h) n * X - X * pw X n * (X - #(h * Z.succ k)))%O
      with ((pw (X - #h) n * X - pw X n * (X - #(h * k))) * (X - #h) + pw X n * #(h * (h * k)))%O.
    + apply nn_add; apply nn_mul; try assumption; [apply nn_pw, HX|apply nn_ofz; unfold k; nia].
    + unfold Z.succ. rewrite !ofz_mul, !ofz_add. ring.
Qed.
Section Compare.
Variables (c : Z) (l n d : nat).
Let X := (#c * pw φ l)%O.
Hypothesis (Hc : 0 < c) (Hd : (1 <= d)%nat) (HX : (#(200 * Z.of_nat n) <= X)%O) (Hn : (1 <= n)%nat).
Lemma nnX : nn X. Proof. apply nn_mul; [apply nn_ofz; lia|apply nn_φ]. Qed.
Lemma nnX4 : nn (X - #40)%O.
Proof. apply (ole_trans #40 #(200 * Z.of_nat n)); [apply ole_ofz; lia|exact HX]. Qed.
Lemma canX x y k : (x * pw X k <= y * pw X k)%O -> (x <= y)%O.
Proof.
  unfold X. rewrite pw_dist, pw_ofz, <-pw_mul. intro H. apply (can_φ (l*k)), (can_ofz (c ^ Z.of_nat k)); [lia|].
  eapply ole_trans; [|eapply ole_trans; [exact H|]]; match goal with |- ole ?a ?b => replace a with b by ring end;
    apply ole_refl.
Qed.
Lemma small40 : (#11 * pw X n <= #10 * φ * pw (X - #40) n)%O.
Proof.
  apply (canX _ _ 1). pose proof (bern X 40 n nnX nnX4 ltac:(lia)) as B.
  apply (ole_trans _ (#10 * φ * (pw X n * (X - #(40 * Z.of_nat n))))%O).
  - unfold ole in *. set (k := Z.of_nat n) in *.
    replace (#10 * φ * (pw X n * (X - #(40*k))) - #11 * pw X n * pw X 1)%O
      with (pw X n * ((#10 * φ - #11) * (X - #(200*k)) + #k * (#1600 * φ - #2200)))%O by (cbn [pw]; rewrite !ofz_mul;
        ring).
    apply nn_mul; [apply nn_pw, nnX|]. apply nn_add; apply nn_mul; try assumption; [exists 3%nat; split; cbn;
      lia|apply nn_ofz; lia|exists 3%nat; split; cbn; lia].
  - replace (#10 * φ * pw (X - #40) n * pw X 1)%O with (#10 * φ * (pw (X - #40) n * X))%O by (cbn [pw]; ring).
    apply ole_mul; [apply co_nn; split; cbn; lia| |apply ole_refl|exact B].
    apply nn_mul; [apply nn_pw, nnX4|apply nnX].
Qed.
Lemma no1110 : ~ (#(11 ^ Z.of_nat d) <= #(10 ^ Z.of_nat d))%O.
Proof. rewrite ole_ofz. pose proof (Z.pow_lt_mono_l 10 11 (Z.of_nat d)). lia. Qed.
Lemma below Y : (pw Y (n*d) * pw φ d <= pw X (n*d))%O -> ~ (X - #40 <= Y)%O.
Proof.
  intros H G. apply no1110, (canX _ _ (n*d)).
  pose proof (ole_pw _ _ d (nn_mul _ _ (proj2 (nn_ofz 11) ltac:(lia)) (nn_pw _ n nnX)) small40) as S.
  rewrite !pw_dist, !pw_ofz, <-!pw_mul in S. eapply ole_trans; [exact S|].
  replace (#(10 ^ Z.of_nat d) * pw φ d * pw (X - #40) (n*d))%O with (#(10 ^ Z.of_nat d) * (pw (X - #40) (n*d) * pw φ
    d))%O by ring.
  pose proof nnX4 as N4. assert (NT : nn #(10 ^ Z.of_nat d)) by (apply nn_ofz; lia).
  apply ole_mul; [exact NT|apply nn_pw, nnX|apply ole_refl|]. eapply ole_trans; [|exact H].
  apply ole_mul; [apply nn_pw, N4|apply nn_φ|apply ole_pw; assumption|apply ole_refl].
Qed.
Lemma above Y : nn Y -> (pw X (n*d) * pw φ d <= pw Y (n*d))%O -> ~ (Y <= X + #40)%O.
Proof.
  intros NY H G. pose proof nnX4 as N4. pose proof nnX as N0.
  assert (Np : nn (X + #40)%O) by (eapply ole_nn; [exact NY|exact G]).
  assert (S : (#11 * pw (X + #40) n <= #10 * φ * pw X n)%O).
  { apply (canX _ _ n). replace (#11 * pw (X + #40) n * pw X n)%O with (#11 * pw X n * pw (X + #40) n)%O by ring.
    apply (ole_trans _ (#10 * φ * pw (X - #40) n * pw (X + #40) n)%O).
    - apply ole_mul; [apply nn_mul; [apply nn_ofz; lia|apply nn_pw, N0]|apply nn_pw, Np|exact small40|apply ole_refl].
    - replace (#10 * φ * pw (X - #40) n * pw (X + #40) n)%O with (#10 * φ * pw ((X - #40) * (X + #40)) n)%O by
      (rewrite pw_dist; ring).
      replace (#10 * φ * pw X n * pw X n)%O with (#10 * φ * pw (X * X) n)%O by (rewrite pw_dist; ring).
      apply ole_mul; [apply co_nn; split; cbn; lia|apply nn_pw, nn_mul; exact N0|apply ole_refl|].
      apply ole_pw; [apply nn_mul; assumption|]. unfold ole.
      replace (X*X - (X - #40)*(X + #40))%O with (#1600) by ring. apply nn_ofz; lia. }
  apply no1110, (can_φ d), (canX _ _ (n*d)).
  pose proof (ole_pw _ _ d (nn_mul _ _ (proj2 (nn_ofz 11) ltac:(lia)) (nn_pw _ n Np)) S) as S'.
  rewrite !pw_dist, !pw_ofz, <-!pw_mul in S'. eapply ole_trans; [|exact S'].
  replace (#(11 ^ Z.of_nat d) * pw φ d * pw X (n*d))%O with (#(11 ^ Z.of_nat d) * (pw X (n*d) * pw φ d))%O by ring.
  apply ole_mul; [apply nn_ofz; lia|apply nn_pw, Np|apply ole_refl|].
  eapply ole_trans; [exact H|apply ole_pw; assumption].
Qed.
End Compare.

(* φ^r ≤ (A/B)^D and (A/B)^D ≤ φ^r *)
Definition Lo D A B r := (pw φ (Z.to_nat r) * pw B D <= pw A D)%O.
Definition Hi D A B r := (pw A D <= pw φ (Z.to_nat r) * pw B D)%O.

Lemma shr_lo x n : 0 <= n -> Z.shiftr x n * 2^n <= x.
Proof. intro H. rewrite Z.shiftr_div_pow2 by lia. pose proof (Z.mul_div_le x (2^n)). lia. Qed.
Lemma shr_hi x n : 0 <= n -> x <= (Z.shiftr x n + 1) * 2^n.
Proof. intro H. rewrite Z.shiftr_div_pow2 by lia. pose proof (Z.mul_succ_div_gt x (2^n)). lia. Qed.
Lemma shr_0 x n : 0 <= x -> 0 <= Z.shiftr x n.
Proof. intro. now apply Z.shiftr_nonneg. Qed.
Lemma nn_ph : nn φ. Proof. apply co_nn; split; cbn; lia. Qed.
Ltac nn := repeat first [assumption | exact nn_ph | apply nn_mul | apply nn_φ | apply nn_pw | (apply nn_ofz; lia)].
(* prove x <= y from a <= b with x = a, y = b in the ring *)
Ltac by_le H := eapply ole_trans; [|eapply ole_trans; [exact H|]];
  match goal with |- ole ?a ?b => replace a with b by ring end; apply ole_refl.
