(** BB(6) holdout 1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_1RB0RE does not halt.

    A visit [V s s'] starts in state B on the first cell of the right half-tape [s]
    and ends in state C one cell to the left, with [s] replaced by [s'] and
    everything to the left untouched.  Seven local rules ([v01] .. [v1101100])
    express visits to longer half-tapes through visits to shorter ones.  With the
    4-cell letters D = 1100, o = 0110, i = 0010, a visit acts on a word over
    {o, i} as a binary increment, and V (D x) = D (V (V x)).

    At the top level the tape is 111 [B> u and one round maps u to 0 (V u).
    With P = 00110 and G = 0011100, four rounds map P^j G x to P^(j+1) G l,
    where s = V x and V (110 s) = D l ([epoch]).

    A half-tape is represented by a word over {D, o, i} in which each D also
    records one pending visit to the rest ([Rep]).  [visit_lemma] shows that if
    [t] represents [s] and the integer rewriting [paintw]/[painta] started at
    [a] is safe on [t], then V (110 s) = D l exists and V^(a-3) l is represented
    by the rewritten word followed by the binary digits of the final integer.
    Starting each epoch at a = 4 gives the word map [Phi].

    The words Phi^n [o; o] are safe for n < 25 by computation.  From n = 25 on
    they satisfy [InvW]: a fixed prefix of 1296 letters, a fixed suffix of 384
    letters, and a linear balance condition, which is closed under [Phi]
    ([InvW_Phi]) and implies safety ([InvW_safe]). *)

From BusyCoq Require Import Individual62.
From Coq Require Import Lia ZArith List Bool PeanoNat String.
Import ListNotations.

Inductive letter := LD | Lo | Li.
Definition word := list letter.

Section WordDefs.
Local Open Scope Z_scope.

Fixpoint painta (a : Z) (t : word) : Z :=
  match t with
  | [] => a
  | LD :: t' => painta (2 * a - 2) t'
  | Lo :: t' => painta (2 * a) t'
  | Li :: t' => painta ((a - 1) / 2) t'
  end.

Fixpoint paintw (a : Z) (t : word) : word :=
  match t with
  | [] => []
  | LD :: t' => LD :: paintw (2 * a - 2) t'
  | Lo :: t' => LD :: paintw (2 * a) t'
  | Li :: t' => (if Z.even a then Li else Lo) :: paintw ((a - 1) / 2) t'
  end.

Fixpoint bits (p : positive) : word :=
  match p with
  | xH => []
  | xO p' => Lo :: bits p'
  | xI p' => Li :: bits p'
  end.

Definition Phi (t : word) : word := paintw 4 t ++ bits (Z.to_pos (painta 4 t)).

Fixpoint iterPhi (n : nat) (t : word) : word :=
  match n with
  | O => t
  | S n' => iterPhi n' (Phi t)
  end.

Fixpoint safe (a : Z) (t : word) : Prop :=
  match t with
  | [] => 3 <= a
  | LD :: t' => 3 <= a /\ safe (2 * a - 2) t'
  | Lo :: t' => 3 <= a /\ safe (2 * a) t'
  | Li :: t' => 7 <= a /\ safe ((a - 1) / 2) t'
  end.

Fixpoint safeb (a : Z) (t : word) : bool :=
  match t with
  | [] => 3 <=? a
  | LD :: t' => (3 <=? a) && safeb (2 * a - 2) t'
  | Lo :: t' => (3 <=? a) && safeb (2 * a) t'
  | Li :: t' => (7 <=? a) && safeb ((a - 1) / 2) t'
  end.

Fixpoint balE (e : Z) (t : word) : Z :=
  match t with
  | [] => e
  | Li :: t' => balE (2 * e) t'
  | _ :: t' => balE e t'
  end.

Fixpoint balx (e x : Z) (t : word) : Z :=
  match t with
  | [] => x
  | LD :: t' => balx e (2 * x) t'
  | Lo :: t' => balx e (2 * x - 2 * e) t'
  | Li :: t' => balx (2 * e) (x - 4 * e) t'
  end.

Fixpoint mu (m : Z) (t : word) : Z :=
  match t with
  | [] => m
  | Li :: t' => mu m t'
  | _ :: t' => mu (2 * m) t'
  end.

Fixpoint fc (f a : Z) (t : word) : Z :=
  match t with
  | [] => f
  | LD :: t' => fc f (2 * a - 2) t'
  | Lo :: t' => fc f (2 * a) t'
  | Li :: t' => fc (if Z.even a then f else 2 * f) ((a - 1) / 2) t'
  end.

Fixpoint cI (t : word) : nat :=
  match t with
  | [] => O
  | Li :: t' => S (cI t')
  | _ :: t' => cI t'
  end.

Fixpoint cD (t : word) : nat :=
  match t with
  | [] => O
  | Li :: t' => cD t'
  | _ :: t' => S (cD t')
  end.

Fixpoint conv (a : Z) (t : word) : nat :=
  match t with
  | [] => O
  | LD :: t' => conv (2 * a - 2) t'
  | Lo :: t' => conv (2 * a) t'
  | Li :: t' => ((if Z.even a then 0 else 1) + conv ((a - 1) / 2) t')%nat
  end.

Fixpoint lb (e : nat) (beta : Z) (t : word) : nat :=
  match t with
  | [] => O
  | LD :: t' => lb (S e) (2 * beta - 2) t'
  | Lo :: t' => lb (S e) (2 * beta) t'
  | Li :: t' =>
      match e with
      | O => lb O 0 t'
      | S e' => ((if Z.even beta then 0 else 1) + lb e' ((beta - 1) / 2) t')%nat
      end
  end.

Fixpoint lowbits (k : nat) (u : Z) : word :=
  match k with
  | O => []
  | S k' => (if Z.even u then Lo else Li) :: lowbits k' (u / 2)
  end.

(* elementary facts *)

Lemma half_bounds (a : Z) : a - 2 <= 2 * ((a - 1) / 2) <= a - 1.
Proof.
  pose proof (Z.div_mod (a - 1) 2 ltac:(lia)).
  pose proof (Z.mod_pos_bound (a - 1) 2 ltac:(lia)).
  lia.
Qed.

Lemma half_even (a : Z) : Z.even a = true -> 2 * ((a - 1) / 2) = a - 2.
Proof.
  intro H. pose proof (half_bounds a).
  apply Z.even_spec in H. destruct H as [k Hk]. lia.
Qed.

Lemma half_odd (a : Z) : Z.even a = false -> 2 * ((a - 1) / 2) = a - 1.
Proof.
  intro H. pose proof (half_bounds a).
  rewrite <- Z.negb_odd in H. apply negb_false_iff in H.
  apply Z.odd_spec in H. destruct H as [k Hk]. lia.
Qed.

Lemma safeb_sound t : forall a, safeb a t = true -> safe a t.
Proof.
  induction t as [|c t IH]; intros a H.
  - cbn [painta paintw bits safe safeb balE balx mu fc cI cD conv lb lowbits app iterPhi] in *. apply Z.leb_le. exact H.
  - destruct c; cbn [painta paintw bits safe safeb balE balx mu fc cI cD conv lb lowbits app iterPhi] in *; apply andb_true_iff in H; destruct H as [H1 H2];
      apply Z.leb_le in H1; split; auto.
Qed.

Lemma iterPhi_add n : forall m t, iterPhi (n + m) t = iterPhi m (iterPhi n t).
Proof.
  induction n as [|n IH]; intros m t; [reflexivity|].
  simpl. apply IH.
Qed.

Lemma painta_app t1 : forall t2 a, painta a (t1 ++ t2) = painta (painta a t1) t2.
Proof.
  induction t1 as [|c t1 IH]; intros t2 a; [reflexivity|].
  destruct c; cbn [painta paintw bits safe safeb balE balx mu fc cI cD conv lb lowbits app iterPhi]; apply IH.
Qed.

Lemma paintw_app t1 : forall t2 a,
  paintw a (t1 ++ t2) = paintw a t1 ++ paintw (painta a t1) t2.
Proof.
  induction t1 as [|c t1 IH]; intros t2 a; [reflexivity|].
  destruct c; cbn [painta paintw bits safe safeb balE balx mu fc cI cD conv lb lowbits app iterPhi]; rewrite IH; reflexivity.
Qed.

Lemma balE_app t1 : forall t2 e, balE e (t1 ++ t2) = balE (balE e t1) t2.
Proof.
  induction t1 as [|c t1 IH]; intros t2 e; [reflexivity|].
  destruct c; cbn [painta paintw bits safe safeb balE balx mu fc cI cD conv lb lowbits app iterPhi]; apply IH.
Qed.

Lemma balx_app t1 : forall t2 e x,
  balx e x (t1 ++ t2) = balx (balE e t1) (balx e x t1) t2.
Proof.
  induction t1 as [|c t1 IH]; intros t2 e x; [reflexivity|].
  destruct c; cbn [painta paintw bits safe safeb balE balx mu fc cI cD conv lb lowbits app iterPhi]; apply IH.
Qed.

Lemma mu_app t1 : forall t2 m, mu m (t1 ++ t2) = mu (mu m t1) t2.
Proof.
  induction t1 as [|c t1 IH]; intros t2 m; [reflexivity|].
  destruct c; cbn [painta paintw bits safe safeb balE balx mu fc cI cD conv lb lowbits app iterPhi]; apply IH.
Qed.

Lemma cI_app t1 t2 : cI (t1 ++ t2) = (cI t1 + cI t2)%nat.
Proof.
  induction t1 as [|c t1 IH]; [reflexivity|].
  destruct c; simpl; rewrite IH; reflexivity.
Qed.

Lemma cD_app t1 t2 : cD (t1 ++ t2) = (cD t1 + cD t2)%nat.
Proof.
  induction t1 as [|c t1 IH]; [reflexivity|].
  destruct c; simpl; rewrite IH; reflexivity.
Qed.

Lemma conv_app t1 : forall t2 a,
  conv a (t1 ++ t2) = (conv a t1 + conv (painta a t1) t2)%nat.
Proof.
  induction t1 as [|c t1 IH]; intros t2 a; [reflexivity|].
  destruct c; cbn [painta paintw bits safe safeb balE balx mu fc cI cD conv lb lowbits app iterPhi]; rewrite IH; lia.
Qed.

Lemma balE_pow t : forall e, balE e t = e * 2 ^ Z.of_nat (cI t).
Proof.
  induction t as [|c t IH]; intros e; [simpl; lia|].
  destruct c; cbn [painta paintw bits safe safeb balE balx mu fc cI cD conv lb lowbits app iterPhi]; rewrite IH; try reflexivity.
  rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. ring.
Qed.

Lemma mu_pow t : forall m, mu m t = m * 2 ^ Z.of_nat (cD t).
Proof.
  induction t as [|c t IH]; intros m; [simpl; lia|].
  destruct c; cbn [painta paintw bits safe safeb balE balx mu fc cI cD conv lb lowbits app iterPhi]; rewrite IH; try reflexivity;
    rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia; ring.
Qed.

Lemma fc_pow t : forall f a, fc f a t = f * 2 ^ Z.of_nat (conv a t).
Proof.
  induction t as [|c t IH]; intros f a; [simpl; lia|].
  destruct c; cbn [painta paintw bits safe safeb balE balx mu fc cI cD conv lb lowbits app iterPhi]; rewrite IH; try reflexivity.
  destruct (Z.even a); cbn [Nat.add]; try reflexivity.
  rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. ring.
Qed.

Lemma balE_pos t : forall e, 0 < e -> 0 < balE e t.
Proof.
  intros e He. rewrite balE_pow.
  pose proof (Z.pow_pos_nonneg 2 (Z.of_nat (cI t)) ltac:(lia) ltac:(lia)). nia.
Qed.

Lemma cD_paintw t : forall a, cD (paintw a t) = (cD t + conv a t)%nat.
Proof.
  induction t as [|c t IH]; intros a; [reflexivity|].
  destruct c; cbn [painta paintw bits safe safeb balE balx mu fc cI cD conv lb lowbits app iterPhi]; try (rewrite IH; reflexivity).
  destruct (Z.even a); cbn [painta paintw bits safe safeb balE balx mu fc cI cD conv lb lowbits app iterPhi]; rewrite IH; lia.
Qed.

Lemma cI_paintw t : forall a, (cI (paintw a t) + conv a t)%nat = cI t.
Proof.
  induction t as [|c t IH]; intros a; [reflexivity|].
  destruct c; cbn [painta paintw bits safe safeb balE balx mu fc cI cD conv lb lowbits app iterPhi]; try apply IH.
  destruct (Z.even a); cbn [painta paintw bits safe safeb balE balx mu fc cI cD conv lb lowbits app iterPhi]; rewrite <- (IH ((a - 1) / 2)); lia.
Qed.

Lemma lowbits_cnt k : forall u, (cD (lowbits k u) + cI (lowbits k u))%nat = k.
Proof.
  induction k as [|k IH]; intros u; [reflexivity|].
  cbn [painta paintw bits safe safeb balE balx mu fc cI cD conv lb lowbits app iterPhi]. pose proof (IH (u / 2)). destruct (Z.even u); cbn [painta paintw bits safe safeb balE balx mu fc cI cD conv lb lowbits app iterPhi]; lia.
Qed.

Lemma to_pos_double (q : Z) : 1 <= q -> Z.to_pos (2 * q) = xO (Z.to_pos q).
Proof. destruct q; intro H; try reflexivity; lia. Qed.

Lemma to_pos_double1 (q : Z) : 1 <= q -> Z.to_pos (2 * q + 1) = xI (Z.to_pos q).
Proof. destruct q; intro H; try reflexivity; lia. Qed.

Lemma bits_split k : forall r b, 1 <= b -> 0 <= r < 2 ^ Z.of_nat k ->
  bits (Z.to_pos (b * 2 ^ Z.of_nat k + r)) = lowbits k r ++ bits (Z.to_pos b).
Proof.
  induction k as [|k IH]; intros r b Hb Hr.
  - simpl in Hr. replace (b * 2 ^ Z.of_nat 0 + r) with b by (simpl; lia). reflexivity.
  - rewrite Nat2Z.inj_succ, Z.pow_succ_r in * by lia.
    set (p := 2 ^ Z.of_nat k) in *.
    assert (Hp : 0 < p) by (apply Z.pow_pos_nonneg; lia).
    pose proof (Z.div_mod r 2 ltac:(lia)) as Hdm.
    pose proof (Z.mod_pos_bound r 2 ltac:(lia)) as Hmb.
    cbn [painta paintw bits safe safeb balE balx mu fc cI cD conv lb lowbits app iterPhi].
    destruct (Z.even r) eqn:Hev.
    + apply Z.even_spec in Hev. destruct Hev as [j Hj].
      assert (Hr2 : r / 2 = j) by lia.
      replace (b * (2 * p) + r) with (2 * (b * p + r / 2)) by lia.
      rewrite to_pos_double by nia. cbn [painta paintw bits safe safeb balE balx mu fc cI cD conv lb lowbits app iterPhi]. f_equal. apply IH; lia.
    + rewrite <- Z.negb_odd in Hev. apply negb_false_iff in Hev.
      apply Z.odd_spec in Hev. destruct Hev as [j Hj].
      assert (Hr2 : r / 2 = j) by lia.
      replace (b * (2 * p) + r) with (2 * (b * p + r / 2) + 1) by lia.
      rewrite to_pos_double1 by nia. cbn [painta paintw bits safe safeb balE balx mu fc cI cD conv lb lowbits app iterPhi]. f_equal. apply IH; lia.
Qed.

Lemma lb_sound t : forall e beta a u,
  a = 2 ^ Z.of_nat e * u + beta -> (lb e beta t <= conv a t)%nat.
Proof.
  induction t as [|c t IH]; intros e beta a u Ha; [cbn [painta paintw bits safe safeb balE balx mu fc cI cD conv lb lowbits app iterPhi]; lia|].
  destruct c; cbn [painta paintw bits safe safeb balE balx mu fc cI cD conv lb lowbits app iterPhi].
  - apply (IH _ _ _ u). rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. lia.
  - apply (IH _ _ _ u). rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. lia.
  - destruct e as [|e].
    + pose proof (IH O 0 ((a - 1) / 2) ((a - 1) / 2)
        ltac:(change (Z.of_nat 0) with 0; rewrite Z.pow_0_r; lia)). lia.
    + rewrite Nat2Z.inj_succ, Z.pow_succ_r in Ha by lia.
      set (p := 2 ^ Z.of_nat e) in *.
      assert (Hev : Z.even a = Z.even beta).
      { subst a. replace (2 * p * u + beta) with (beta + 2 * (p * u)) by ring.
        apply Z.even_add_mul_2. }
      assert (Hh : (a - 1) / 2 = p * u + (beta - 1) / 2).
      { subst a. replace (2 * p * u + beta - 1) with ((beta - 1) + (p * u) * 2) by ring.
        rewrite Z.div_add by lia. lia. }
      rewrite Hev.
      pose proof (IH e ((beta - 1) / 2) ((a - 1) / 2) u Hh). lia.
Qed.

Lemma balx_pos t : forall e x, 0 < e -> 0 < balx e x t -> 0 < x.
Proof.
  induction t as [|c t IH]; intros e x He H; [exact H|].
  destruct c; cbn [painta paintw bits safe safeb balE balx mu fc cI cD conv lb lowbits app iterPhi] in H.
  - apply IH in H; lia.
  - apply IH in H; lia.
  - apply IH in H; lia.
Qed.

Lemma safe_of_bal t : forall a e x,
  0 < e -> 5 * x + 2 * e <= a * e -> 0 < balx e x t -> safe a t.
Proof.
  induction t as [|c t IH]; intros a e x He Ha H.
  - cbn [painta paintw bits safe safeb balE balx mu fc cI cD conv lb lowbits app iterPhi] in *. assert (2 < a) by (apply (Z.mul_lt_mono_pos_r e); lia). lia.
  - destruct c; cbn [painta paintw bits safe safeb balE balx mu fc cI cD conv lb lowbits app iterPhi] in H |- *.
    + pose proof (balx_pos _ _ _ He H) as Hx.
      assert (2 < a) by (apply (Z.mul_lt_mono_pos_r e); lia).
      split; [lia|]. apply (IH _ e (2 * x)); [lia | lia | exact H].
    + pose proof (balx_pos _ _ _ He H) as Hx.
      assert (2 < a) by (apply (Z.mul_lt_mono_pos_r e); lia).
      split; [lia|]. apply (IH _ e (2 * x - 2 * e)); [lia | lia | exact H].
    + assert (He2 : 0 < 2 * e) by lia.
      pose proof (balx_pos _ _ _ He2 H) as Hx.
      assert (22 < a) by (apply (Z.mul_lt_mono_pos_r e); lia).
      split; [lia|].
      pose proof (half_bounds a) as Hh. set (h := (a - 1) / 2) in *.
      assert ((a - 2) * e <= 2 * h * e) by (apply Z.mul_le_mono_nonneg_r; lia).
      apply (IH _ (2 * e) (x - 4 * e)); [lia | lia | exact H].
Qed.

Lemma balx_lin t : forall e x e2 x2 k1 k2,
  balx (k1 * e + k2 * e2) (k1 * x + k2 * x2) t = k1 * balx e x t + k2 * balx e2 x2 t.
Proof.
  induction t as [|c t IH]; intros e x e2 x2 k1 k2; [reflexivity|].
  destruct c; cbn [painta paintw bits safe safeb balE balx mu fc cI cD conv lb lowbits app iterPhi].
  - rewrite <- IH. f_equal; ring.
  - rewrite <- IH. f_equal; ring.
  - rewrite <- IH. f_equal; ring.
Qed.

Lemma balx_split t e x : balx e x t = e * balx 1 0 t + x * balx 0 1 t.
Proof.
  rewrite <- balx_lin. f_equal; ring.
Qed.

Lemma balE_split t e : balE e t = e * balE 1 t.
Proof. rewrite !balE_pow. ring. Qed.

End WordDefs.

Section Closure.
Local Open Scope Z_scope.
Variable bb : Z.

Lemma lower t : forall a e x m, 0 < e -> x + 2 * e <= a * e - bb * m ->
  balx e x t + 2 * balE e t <= painta a t * balE e t - bb * mu m t.
Proof.
  induction t as [|c t IH]; intros a e x m He H; [cbn [painta paintw bits safe safeb balE balx mu fc cI cD conv lb lowbits app iterPhi]; lia|].
  destruct c; cbn [painta paintw bits safe safeb balE balx mu fc cI cD conv lb lowbits app iterPhi].
  - apply IH; lia.
  - apply IH; lia.
  - pose proof (half_bounds a) as Hh. set (h := (a - 1) / 2) in *.
    assert ((a - 2) * e <= 2 * h * e) by (apply Z.mul_le_mono_nonneg_r; lia).
    apply IH; lia.
Qed.

Lemma upper t : forall a e m, 0 < e -> a * e < (bb + 1) * m ->
  painta a t * balE e t < (bb + 1) * mu m t.
Proof.
  induction t as [|c t IH]; intros a e m He H; [cbn [painta paintw bits safe safeb balE balx mu fc cI cD conv lb lowbits app iterPhi]; lia|].
  destruct c; cbn [painta paintw bits safe safeb balE balx mu fc cI cD conv lb lowbits app iterPhi].
  - apply IH; lia.
  - apply IH; lia.
  - pose proof (half_bounds a) as Hh. set (h := (a - 1) / 2) in *.
    assert (2 * h * e <= (a - 1) * e) by (apply Z.mul_le_mono_nonneg_r; lia).
    apply IH; lia.
Qed.

Lemma amplify t : forall a e x m e' y f,
  0 < e -> 0 < e' -> 1 <= f -> e = f * e' ->
  f * (x + (a * e - bb * m) - 2 * e) <= 2 * y ->
  balE e t = fc f a t * balE e' (paintw a t) /\
  fc f a t * (balx e x t + (painta a t * balE e t - bb * mu m t) - 2 * balE e t)
    <= 2 * balx e' y (paintw a t).
Proof.
  induction t as [|c t IH]; intros a e x m e' y f He He' Hf Hee H; [cbn [painta paintw bits safe safeb balE balx mu fc cI cD conv lb lowbits app iterPhi]; split; lia|].
  destruct c; cbn [painta paintw bits safe safeb balE balx mu fc cI cD conv lb lowbits app iterPhi].
  - apply IH; lia.
  - apply IH; lia.
  - assert (Hfe : e' <= f * e).
    { assert (e' <= e) by (rewrite Hee; rewrite <- (Z.mul_1_l e') at 1;
        apply Z.mul_le_mono_nonneg_r; lia).
      assert (1 * e <= f * e) by (apply Z.mul_le_mono_nonneg_r; lia). lia. }
    destruct (Z.even a) eqn:Hev; cbn [painta paintw bits safe safeb balE balx mu fc cI cD conv lb lowbits app iterPhi].
    + pose proof (half_even a Hev) as Hh2. set (h := (a - 1) / 2) in *.
      apply IH; try lia;
        try (replace (h * (2 * e)) with ((a - 2) * e) by (rewrite <- Hh2; ring); lia).
    + pose proof (half_odd a Hev) as Hh2. set (h := (a - 1) / 2) in *.
      apply IH; try lia;
        try (replace (h * (2 * e)) with ((a - 1) * e) by (rewrite <- Hh2; ring); lia).
Qed.

Variable mm : Z.
Hypothesis Hmm : 2 <= mm.

Lemma lowbits_bal k : forall u e y, 0 < e -> 0 <= u < 2 ^ Z.of_nat k ->
  ((mm + 4) * u + mm) * e <= y ->
  mm * balE e (lowbits k u) <= balx e y (lowbits k u).
Proof.
  induction k as [|k IH]; intros u e y He Hu Hy.
  - cbn [painta paintw bits safe safeb balE balx mu fc cI cD conv lb lowbits app iterPhi]. change (Z.of_nat 0) with 0 in Hu. rewrite Z.pow_0_r in Hu.
    assert (u = 0) by lia. subst u. lia.
  - rewrite Nat2Z.inj_succ, Z.pow_succ_r in Hu by lia.
    pose proof (Z.div_mod u 2 ltac:(lia)) as Hdm.
    pose proof (Z.mod_pos_bound u 2 ltac:(lia)) as Hmb.
    cbn [painta paintw bits safe safeb balE balx mu fc cI cD conv lb lowbits app iterPhi]. destruct (Z.even u) eqn:Hev; cbn [painta paintw bits safe safeb balE balx mu fc cI cD conv lb lowbits app iterPhi].
    + apply Z.even_spec in Hev. destruct Hev as [j Hj].
      assert (Hu2 : u / 2 = j) by lia. rewrite Hu2.
      apply IH; [lia | lia | ]. subst u.
      assert (0 <= j * e) by (apply Z.mul_nonneg_nonneg; lia).
      assert (0 <= mm * j * e) by (apply Z.mul_nonneg_nonneg; [apply Z.mul_nonneg_nonneg|]; lia).
      assert (2 * e <= mm * e) by (apply Z.mul_le_mono_nonneg_r; lia).
      lia.
    + rewrite <- Z.negb_odd in Hev. apply negb_false_iff in Hev.
      apply Z.odd_spec in Hev. destruct Hev as [j Hj].
      assert (Hu2 : u / 2 = j) by lia. rewrite Hu2.
      apply IH; [lia | lia | ]. subst u. lia.
Qed.

Lemma tau_bal_gen t e y :
  0 < e -> 4 * balE 1 t <= balx 1 0 t + mm * balx 0 1 t -> 0 <= balx 0 1 t ->
  mm * e <= y -> 4 * balE e t <= balx e y t.
Proof.
  intros He H1 H2 Hy. rewrite (balE_split t e), (balx_split t e y).
  set (te := balE 1 t) in *. set (t0 := balx 1 0 t) in *. set (t1 := balx 0 1 t) in *.
  assert (e * (4 * te) <= e * (t0 + mm * t1)) by (apply Z.mul_le_mono_nonneg_l; lia).
  assert (mm * e * t1 <= y * t1) by (apply Z.mul_le_mono_nonneg_r; lia).
  lia.
Qed.

Variables (n0 c0 : nat) (nn kk : Z) (wq wtau : word).
Hypothesis Hnn : nn = 2 ^ Z.of_nat n0.
Hypothesis Hbb : 1 <= bb.
Hypothesis Hx0 : 8 * nn <= 5 * bb.
Hypothesis Hqw : paintw 4 wq = wq.
Hypothesis Hqup : painta 4 wq * balE nn wq < (bb + 1) * mu 1 wq.
Hypothesis Htau : wtau = bits (Z.to_pos bb).
Hypothesis Hconv : forall a, (c0 <= conv a wtau)%nat.
Hypothesis Hc0 : (20 <= c0)%nat.
Hypothesis Hkk : kk = 2 ^ Z.of_nat c0.
Hypothesis Hmk : 2 * mm + 8 <= kk * kk.
Hypothesis Htb : 4 * balE 1 wtau <= balx 1 0 wtau + mm * balx 0 1 wtau.
Hypothesis Htb1 : 0 <= balx 0 1 wtau.
Hypothesis Htc : (cI wtau <= cD wtau + 40)%nat.

Definition InvW (t : word) : Prop :=
  (exists r, t = wq ++ r ++ wtau) /\ (cI t + n0 <= cD t)%nat /\
  4 * balE nn t <= balx nn (2 * nn - bb) t.

Lemma InvW_safe t : InvW t -> safe 4 t.
Proof.
  intros (_ & _ & Hx).
  assert (Hnn0 : 0 < nn) by (rewrite Hnn; apply Z.pow_pos_nonneg; lia).
  pose proof (balE_pos t nn Hnn0).
  apply (safe_of_bal t 4 nn (2 * nn - bb)); lia.
Qed.

Lemma InvW_Phi t : InvW t -> InvW (Phi t).
Proof.
  intros ([r Ht] & Hcnt & Hx).
  assert (Hnn0 : 0 < nn) by (rewrite Hnn; apply Z.pow_pos_nonneg; lia).
  remember (cD t - cI t - n0)%nat as k eqn:Hk.
  remember (2 ^ Z.of_nat k) as p eqn:Hpdef.
  assert (Hp : 0 < p) by (rewrite Hpdef; apply Z.pow_pos_nonneg; lia).
  assert (He1 : 0 < balE nn t) by (apply balE_pos; exact Hnn0).
  assert (Hm1 : mu 1 t = p * balE nn t).
  { rewrite mu_pow, balE_pow, Hnn, Hpdef, Z.mul_1_l.
    rewrite Z.mul_assoc, <- !Z.pow_add_r by lia. f_equal. lia. }
  assert (Hlow : balx nn (2 * nn - bb) t + 2 * balE nn t
                 <= painta 4 t * balE nn t - bb * mu 1 t) by (apply lower; lia).
  assert (Hup : painta 4 t * balE nn t < (bb + 1) * mu 1 t).
  { rewrite Ht, painta_app, balE_app, mu_app.
    apply upper; [apply balE_pos; exact Hnn0 | exact Hqup]. }
  destruct (amplify t 4 nn (2 * nn - bb) 1 nn (2 * nn - bb) 1 Hnn0 Hnn0
              ltac:(lia) ltac:(lia) ltac:(lia)) as [Hee Hamp].
  assert (Hcv : (c0 <= conv 4 t)%nat).
  { rewrite Ht, !conv_app. pose proof (Hconv (painta (painta 4 wq) r)). lia. }
  assert (Hf1 : fc 1 4 t = 2 ^ Z.of_nat (conv 4 t)) by (rewrite fc_pow; lia).
  assert (Hk1 : 1 <= kk).
  { rewrite Hkk. pose proof (Z.pow_pos_nonneg 2 (Z.of_nat c0) ltac:(lia) ltac:(lia)). lia. }
  assert (Hkf : kk <= fc 1 4 t).
  { rewrite Hf1, Hkk. apply Z.pow_le_mono_r; lia. }
  assert (He2 : 0 < balE nn (paintw 4 t)) by (apply balE_pos; exact Hnn0).
  rewrite Hm1 in Hlow, Hup, Hamp.
  remember (painta 4 t) as a1 eqn:Ha1.
  remember (balE nn t) as e1 eqn:He1def.
  remember (balx nn (2 * nn - bb) t) as x1 eqn:Hx1def.
  remember (fc 1 4 t) as f1 eqn:Hf1def.
  remember (balE nn (paintw 4 t)) as e2 eqn:He2def.
  remember (balx nn (2 * nn - bb) (paintw 4 t)) as y2 eqn:Hy2def.
  remember (a1 - bb * p) as rr eqn:Hrr.
  assert (Hr6 : 6 <= rr).
  { apply Z.mul_le_mono_pos_r with (p := e1); [exact He1|]. rewrite Hrr. lia. }
  assert (Hrp : rr < p).
  { apply (Z.mul_lt_mono_pos_r e1); [exact He1|]. rewrite Hrr. lia. }
  assert (Hy2 : ((mm + 4) * rr + mm) * e2 <= y2).
  { assert (H1 : f1 * ((rr + 2) * e1) <= 2 * y2).
    { eapply Z.le_trans; [|exact Hamp].
      apply Z.mul_le_mono_nonneg_l; [lia|]. rewrite Hrr. lia. }
    rewrite Hee in H1.
    replace (f1 * ((rr + 2) * (f1 * e2))) with (f1 * f1 * ((rr + 2) * e2)) in H1 by ring.
    assert (Hq : 0 <= (rr + 2) * e2) by (apply Z.mul_nonneg_nonneg; lia).
    assert (Hkk2 : kk * kk <= f1 * f1) by (apply Z.mul_le_mono_nonneg; lia).
    assert (H2 : kk * kk * ((rr + 2) * e2) <= f1 * f1 * ((rr + 2) * e2))
      by (apply Z.mul_le_mono_nonneg_r; assumption).
    assert (H3 : (2 * mm + 8) * ((rr + 2) * e2) <= kk * kk * ((rr + 2) * e2))
      by (apply Z.mul_le_mono_nonneg_r; assumption).
    assert (H4 : 0 <= mm * e2) by (apply Z.mul_nonneg_nonneg; lia).
    lia. }
  assert (HPhi : Phi t = paintw 4 t ++ lowbits k rr ++ wtau).
  { unfold Phi. rewrite <- Ha1. replace a1 with (bb * p + rr) by lia.
    rewrite Hpdef. rewrite bits_split by lia. rewrite <- Htau. reflexivity. }
  split; [|split].
  - exists (paintw (painta 4 wq) (r ++ wtau) ++ lowbits k rr).
    rewrite HPhi, Ht, paintw_app, Hqw, <- !app_assoc. reflexivity.
  - rewrite HPhi, !cI_app, !cD_app.
    pose proof (cD_paintw t 4) as Hd. pose proof (cI_paintw t 4) as Hi.
    pose proof (lowbits_cnt k rr) as Hl. lia.
  - rewrite HPhi, !balE_app, !balx_app.
    apply tau_bal_gen; [ | exact Htb | exact Htb1 | ].
    + apply balE_pos, balE_pos. exact Hnn0.
    + apply lowbits_bal.
      * apply balE_pos; exact Hnn0.
      * rewrite <- Hpdef. lia.
      * rewrite <- He2def, <- Hy2def. exact Hy2.
Qed.

Lemma InvW_iter n : forall t, InvW t -> InvW (iterPhi n t).
Proof.
  induction n as [|n IH]; intros t H; [exact H|].
  cbn [iterPhi]. apply IH, InvW_Phi, H.
Qed.

End Closure.

(* constants *)

Definition T0 : word := [Lo; Lo].
Definition wq : word := Eval vm_compute in firstn 1296 (iterPhi 24 T0).
Definition cbb : Z := Eval vm_compute in ((painta 4 wq - 2) / 2 ^ 80)%Z.
Definition wtau : word := Eval vm_compute in bits (Z.to_pos cbb).
Definition T25 : word := Eval vm_compute in iterPhi 25 T0.
Definition wr25 : word :=
  Eval vm_compute in firstn (List.length T25 - 1296 - 384) (skipn 1296 T25).
Definition cnn : Z := (2 ^ Z.of_nat 384)%Z.

Lemma c_Hmm : (2 <= 2 ^ 44)%Z.
Proof. apply Z.leb_le. vm_compute. reflexivity. Qed.
Lemma c_Hbb : (1 <= cbb)%Z.
Proof. apply Z.leb_le. vm_compute. reflexivity. Qed.
Lemma c_Hx0 : (8 * cnn <= 5 * cbb)%Z.
Proof. apply Z.leb_le. vm_compute. reflexivity. Qed.
Lemma c_Hqw : paintw 4 wq = wq.
Proof. vm_compute. reflexivity. Qed.
Lemma c_Hqup : (painta 4 wq * balE cnn wq < (cbb + 1) * mu 1 wq)%Z.
Proof. apply Z.ltb_lt. vm_compute. reflexivity. Qed.
Lemma c_Htau : wtau = bits (Z.to_pos cbb).
Proof. vm_compute. reflexivity. Qed.
Lemma c_lb : (28 <=? lb 0 0 wtau)%nat = true.
Proof. vm_compute. reflexivity. Qed.
Lemma c_Hconv : forall a, (28 <= conv a wtau)%nat.
Proof.
  intro a. pose proof (lb_sound wtau 0 0 a a
    ltac:(change (Z.of_nat 0) with 0%Z; rewrite Z.pow_0_r; lia)) as H.
  pose proof c_lb as H2. apply Nat.leb_le in H2. lia.
Qed.
Lemma c_Hc0 : (20 <= 28)%nat.
Proof. lia. Qed.
Lemma c_Hkk : (2 ^ 28 = 2 ^ Z.of_nat 28)%Z.
Proof. reflexivity. Qed.
Lemma c_Hmk : (2 * 2 ^ 44 + 8 <= 2 ^ 28 * 2 ^ 28)%Z.
Proof. apply Z.leb_le. vm_compute. reflexivity. Qed.
Lemma c_Htb : (4 * balE 1 wtau <= balx 1 0 wtau + 2 ^ 44 * balx 0 1 wtau)%Z.
Proof. apply Z.leb_le. vm_compute. reflexivity. Qed.
Lemma c_Htb1 : (0 <= balx 0 1 wtau)%Z.
Proof. apply Z.leb_le. vm_compute. reflexivity. Qed.
Lemma c_Htc : (cI wtau <= cD wtau + 40)%nat.
Proof. apply Nat.leb_le. vm_compute. reflexivity. Qed.



Definition InvW106 : word -> Prop := InvW cbb 384 cnn wq wtau.

Lemma InvW106_Phi t : InvW106 t -> InvW106 (Phi t).
Proof.
  exact (InvW_Phi cbb (2 ^ 44) c_Hmm 384 28 cnn (2 ^ 28) wq wtau eq_refl c_Hbb c_Hqw c_Hqup
           c_Htau c_Hconv c_Hc0 c_Hkk c_Hmk c_Htb c_Htb1 c_Htc t).
Qed.

Lemma InvW106_iter n : forall t, InvW106 t -> InvW106 (iterPhi n t).
Proof.
  induction n as [|n IH]; intros t H; [exact H|].
  cbn [iterPhi]. apply IH, InvW106_Phi, H.
Qed.

Lemma InvW106_safe t : InvW106 t -> safe 4 t.
Proof. exact (InvW_safe cbb 384 28 cnn wq wtau eq_refl c_Hx0 c_Hc0 c_Htc t). Qed.

Lemma T25_eq : iterPhi 25 T0 = T25.
Proof. vm_compute. reflexivity. Qed.

Lemma InvW106_T25 : InvW106 T25.
Proof.
  unfold InvW106, InvW. split; [|split].
  - exists wr25. vm_compute. reflexivity.
  - apply Nat.leb_le. vm_compute. reflexivity.
  - apply Z.leb_le. vm_compute. reflexivity.
Qed.

Lemma c_small : forallb (fun n => safeb 4 (iterPhi n T0)) (seq 0 25) = true.
Proof. vm_compute. reflexivity. Qed.

Theorem good_T0 : forall n, safe 4 (iterPhi n T0).
Proof.
  intro n. destruct (Nat.lt_ge_cases n 25) as [Hlt|Hge].
  - apply safeb_sound. pose proof c_small as H. rewrite forallb_forall in H.
    apply H. apply in_seq. lia.
  - replace n with (25 + (n - 25))%nat by lia. rewrite iterPhi_add, T25_eq.
    apply InvW106_safe, InvW106_iter, InvW106_T25.
Qed.

(* the machine *)

Open Scope sym.

Definition tm := Eval compute in (TM_from_str "1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_1RB0RE").

Local Notation "c --> c'" := (c -[ tm ]-> c') (at level 40).
Local Notation "c -->* c'" := (c -[ tm ]->* c') (at level 40).
Local Notation "c -->+ c'" := (c -[ tm ]->+ c') (at level 40).

Definition wD : list Sym := [1; 1; 0; 0].
Definition wo : list Sym := [0; 1; 1; 0].
Definition wi : list Sym := [0; 0; 1; 0].
Definition wP : list Sym := [0; 0; 1; 1; 0].
Definition wG : list Sym := [0; 0; 1; 1; 1; 0; 0].

Definition V (s s' : side) : Prop := forall l, l {{B}}> s -->+ l <{{C}} s'.

Ltac vstep :=
  first [ solve [finish]
        | match goal with H : _ |- _ => eapply progress_trans; [apply H | ] end
        | step ].
Ltac vrun := unfold V in *; intros; repeat vstep.

Lemma v01 s : V ([0; 1] *> s) ([0; 0] *> s).
Proof. vrun. Qed.

Lemma v000 s : V ([0; 0; 0] *> s) ([0; 1; 1] *> s).
Proof. vrun. Qed.

Lemma v0010 s s' : V s s' -> V ([0; 0; 1; 0] *> s) ([0; 1; 1; 0] *> s').
Proof. vrun. Qed.

Lemma v1100 s s1 s2 : V s s1 -> V s1 s2 -> V ([1; 1; 0; 0] *> s) ([1; 1; 0; 0] *> s2).
Proof. vrun. Qed.

Lemma v00110 s s' : V s s' -> V ([0; 0; 1; 1; 0] *> s) ([0; 1; 1; 0; 0] *> s').
Proof. vrun. Qed.

Lemma v0011100 s s' : V s s' -> V ([0; 0; 1; 1; 1; 0; 0] *> s) ([0; 1; 1; 0; 1; 1; 0] *> s').
Proof. vrun. Qed.

Lemma v1101100 s s1 s2 : V s s1 -> V ([1; 1; 0] *> s1) s2 ->
  V ([1; 1; 0; 1; 1; 0; 0] *> s) ([1; 1; 0; 0] *> s2).
Proof. vrun. Qed.

Definition top (u : side) : Q * tape := ([1; 1; 1] *> 0inf) {{B}}> u.

Lemma init : c0 -->* top ([1; 1] *> 0inf).
Proof. unfold top. execute. Qed.

Lemma round u u' : V u u' -> top u -->+ top (0 >> u').
Proof. unfold top. vrun. Qed.

Lemma V_o x : V (wo *> x) (wi *> x).
Proof. exact (v01 ([1; 0] *> x)). Qed.

Lemma V_i x y : V x y -> V (wi *> x) (wo *> y).
Proof. exact (v0010 x y). Qed.

Lemma V_D x y z : V x y -> V y z -> V (wD *> x) (wD *> z).
Proof. exact (v1100 x y z). Qed.

Lemma blank3 : [0; 0; 0] *> 0inf = 0inf.
Proof. cbn [Str_app]. rewrite <- !const_unfold. reflexivity. Qed.

Lemma blank_o : [0; 1; 1] *> 0inf = wo *> 0inf.
Proof. unfold wo. cbn [Str_app]. rewrite <- const_unfold. reflexivity. Qed.

Lemma blank_i : [0; 0; 1] *> 0inf = wi *> 0inf.
Proof. unfold wi. cbn [Str_app]. rewrite <- const_unfold. reflexivity. Qed.

Lemma blank_D : [1; 1] *> 0inf = wD *> 0inf.
Proof. unfold wD. cbn [Str_app]. rewrite <- !const_unfold. reflexivity. Qed.

Lemma blank_D' : [1; 1; 0] *> 0inf = wD *> 0inf.
Proof. unfold wD. cbn [Str_app]. rewrite <- !const_unfold. reflexivity. Qed.

Lemma V_blank : V 0inf (wo *> 0inf).
Proof.
  pose proof (v000 0inf) as H. rewrite blank3, blank_o in H. exact H.
Qed.

(* rounds at the top level *)

Definition Rnd (u u2 : side) : Prop := exists u1, V u u1 /\ u2 = 0 >> u1.

Lemma Rnd_top u u2 : Rnd u u2 -> top u -->+ top u2.
Proof. intros [u1 [H ->]]. apply round, H. Qed.

Lemma Rnd_P u u2 : Rnd u u2 -> Rnd (wP *> u) (wP *> u2).
Proof.
  intros [u1 [H ->]]. exists ([0; 1; 1; 0; 0] *> u1).
  split; [exact (v00110 u u1 H) | reflexivity].
Qed.

Fixpoint Pj (j : nat) (u : side) : side :=
  match j with
  | O => u
  | S j' => Pj j' (wP *> u)
  end.

Lemma Rnd_Pj j : forall u u2, Rnd u u2 -> Rnd (Pj j u) (Pj j u2).
Proof.
  induction j as [|j IH]; intros u u2 H; [exact H|].
  cbn [Pj]. apply IH, Rnd_P, H.
Qed.

Definition state (j : nat) (x : side) : Q * tape := top (Pj j (wG *> x)).

Lemma epoch j x s l :
  V x s -> V ([1; 1; 0] *> s) (wD *> l) -> state j x -->+ state (S j) l.
Proof.
  intros H1 H2. unfold state. cbn [Pj].
  assert (R1 : Rnd (wG *> x) (wP *> [1; 1; 0] *> s)).
  { exists ([0; 1; 1; 0; 1; 1; 0] *> s). split; [exact (v0011100 x s H1) | reflexivity]. }
  assert (R2 : Rnd (wP *> [1; 1; 0] *> s) (wP *> 0 >> wD *> l)).
  { apply Rnd_P. exists (wD *> l). split; [exact H2 | reflexivity]. }
  assert (R3 : Rnd (wP *> 0 >> wD *> l) (wP *> [0; 0; 0; 1; 0; 0] *> l)).
  { apply Rnd_P. exists ([0; 0] *> [1; 0; 0] *> l).
    split; [exact (v01 ([1; 0; 0] *> l)) | reflexivity]. }
  assert (R4 : Rnd (wP *> [0; 0; 0; 1; 0; 0] *> l) (wP *> wG *> l)).
  { apply Rnd_P. exists ([0; 1; 1] *> [1; 0; 0] *> l).
    split; [exact (v000 ([1; 0; 0] *> l)) | reflexivity]. }
  eapply progress_trans; [apply Rnd_top, Rnd_Pj, R1|].
  eapply progress_trans; [apply Rnd_top, Rnd_Pj, R2|].
  eapply progress_trans; [apply Rnd_top, Rnd_Pj, R3|].
  apply Rnd_top, Rnd_Pj, R4.
Qed.

Lemma start : c0 -->* state O (wi *> 0inf).
Proof.
  unfold state. cbn [Pj].
  eapply evstep_trans; [exact init|].
  rewrite blank_D.
  assert (R1 : Rnd (wD *> 0inf) (0 >> wD *> wi *> 0inf)).
  { exists (wD *> wi *> 0inf).
    split; [exact (V_D _ _ _ V_blank (V_o 0inf)) | reflexivity]. }
  assert (R2 : Rnd (0 >> wD *> wi *> 0inf) ([0; 0; 0; 1; 0; 0] *> wi *> 0inf)).
  { exists ([0; 0] *> [1; 0; 0] *> wi *> 0inf).
    split; [exact (v01 ([1; 0; 0] *> wi *> 0inf)) | reflexivity]. }
  assert (R3 : Rnd ([0; 0; 0; 1; 0; 0] *> wi *> 0inf) (wG *> wi *> 0inf)).
  { exists ([0; 1; 1] *> [1; 0; 0] *> wi *> 0inf).
    split; [exact (v000 ([1; 0; 0] *> wi *> 0inf)) | reflexivity]. }
  apply progress_evstep.
  eapply progress_trans; [apply Rnd_top, R1|].
  eapply progress_trans; [apply Rnd_top, R2|].
  apply Rnd_top, R3.
Qed.

(* words representing half-tapes *)

Fixpoint Rep (t : word) (s : side) : Prop :=
  match t with
  | [] => s = 0inf
  | LD :: t' => exists x y, s = wD *> x /\ V x y /\ Rep t' y
  | Lo :: t' => exists x, s = wo *> x /\ Rep t' x
  | Li :: t' => exists x, s = wi *> x /\ Rep t' x
  end.

Definition lw (c : letter) : list Sym :=
  match c with
  | LD => wD
  | Lo => wo
  | Li => wi
  end.

Fixpoint ex (t : word) : side :=
  match t with
  | [] => 0inf
  | c :: t' => lw c *> ex t'
  end.

Lemma Rep_bits p : Rep (bits p) (ex (bits p)).
Proof.
  induction p as [p IH|p IH|]; cbn [bits Rep ex lw].
  - exists (ex (bits p)). split; [reflexivity | exact IH].
  - exists (ex (bits p)). split; [reflexivity | exact IH].
  - reflexivity.
Qed.

Lemma V_succ p : V (ex (bits p)) (ex (bits (Pos.succ p))).
Proof.
  induction p as [p IH|p IH|]; cbn [Pos.succ bits ex lw].
  - apply V_i, IH.
  - apply V_o.
  - exact V_blank.
Qed.

Fixpoint Vn (n : nat) (x y : side) : Prop :=
  match n with
  | O => x = y
  | S n' => exists z, V x z /\ Vn n' z y
  end.

Lemma Vn_split n : forall m x z,
  Vn (n + m) x z -> exists y, Vn n x y /\ Vn m y z.
Proof.
  induction n as [|n IH]; intros m x z H.
  - exists x. split; [reflexivity | exact H].
  - cbn [Nat.add Vn] in H. destruct H as (x1 & H1 & H2).
    destruct (IH _ _ _ H2) as (y & H3 & H4).
    exists y. split; [|exact H4]. exists x1. split; assumption.
Qed.

Lemma Vn_D n : forall x y, Vn (n + n) x y -> Vn n (wD *> x) (wD *> y).
Proof.
  induction n as [|n IH]; intros x y H.
  - cbn [Nat.add Vn] in *. rewrite H. reflexivity.
  - replace (S n + S n)%nat with (S (S (n + n))) in H by lia.
    cbn [Vn] in H. destruct H as (z1 & H1 & z2 & H2 & H3).
    exists (wD *> z2). split; [exact (V_D _ _ _ H1 H2) | apply IH, H3].
Qed.

Lemma Vn_o n : forall z z', Vn n z z' ->
  Vn (n + n) (wo *> z) (wo *> z') /\ Vn (S (n + n)) (wo *> z) (wi *> z').
Proof.
  induction n as [|n IH]; intros z z' H.
  - cbn [Nat.add Vn] in *. rewrite H. split; [reflexivity|].
    exists (wi *> z'). split; [apply V_o | reflexivity].
  - cbn [Vn] in H. destruct H as (z1 & H1 & H2).
    destruct (IH _ _ H2) as [A1 A2].
    replace (S n + S n)%nat with (S (S (n + n))) by lia.
    split.
    + exists (wi *> z). split; [apply V_o|].
      exists (wo *> z1). split; [apply V_i, H1 | exact A1].
    + exists (wi *> z). split; [apply V_o|].
      exists (wo *> z1). split; [apply V_i, H1 | exact A2].
Qed.

Lemma Vn_bits n : forall p,
  Vn n (ex (bits p)) (ex (bits (Z.to_pos (Z.pos p + Z.of_nat n)))).
Proof.
  induction n as [|n IH]; intros p.
  - cbn [Vn]. rewrite Z.add_0_r. reflexivity.
  - exists (ex (bits (Pos.succ p))). split; [apply V_succ|].
    replace (Z.pos p + Z.of_nat (S n))%Z with (Z.pos (Pos.succ p) + Z.of_nat n)%Z by lia.
    apply IH.
Qed.

Lemma visit_lemma t : forall a s n,
  Rep t s -> safe a t -> Z.of_nat n = (a - 3)%Z ->
  exists h l w,
    V ([0; 0; 1] *> s) (wo *> h) /\ V h l /\ V ([1; 1; 0] *> s) (wD *> l) /\
    Vn n l w /\ Rep (paintw a t ++ bits (Z.to_pos (painta a t))) w.
Proof.
  induction t as [|c t IH]; intros a s n HR Hs Hn.
  - cbn [Rep] in HR. subst s. cbn [safe] in Hs. cbn [paintw painta app].
    exists (wo *> 0inf), (wi *> 0inf), (ex (bits (Z.to_pos a))).
    split; [|split; [|split; [|split]]].
    + rewrite blank_i. apply V_i, V_blank.
    + apply V_o.
    + rewrite blank_D'. exact (V_D _ _ _ V_blank (V_o 0inf)).
    + pose proof (Vn_bits n 3%positive) as H.
      replace (Z.pos 3 + Z.of_nat n)%Z with a in H by lia. exact H.
    + apply Rep_bits.
  - destruct c; cbn [Rep] in HR; cbn [safe] in Hs; cbn [paintw painta app].
    + destruct HR as (x & y & -> & Hxy & HRy). destruct Hs as [Ha Hs].
      destruct (IH (2 * a - 2)%Z y ((n + n) + 1)%nat HRy Hs ltac:(lia))
        as (hy & ly & w & H1 & H2 & H3 & H4 & H5).
      apply Vn_split in H4. destruct H4 as (w1 & H4a & H4b).
      cbn [Vn] in H4b. destruct H4b as (w' & H4b & ->).
      exists ([1; 1; 0] *> y), (wD *> ly), (wD *> w1).
      split; [|split; [|split; [|split]]].
      * exact (v0011100 x y Hxy).
      * exact H3.
      * exact (v1101100 x y _ Hxy H3).
      * apply Vn_D, H4a.
      * cbn [Rep]. exists w1, w. split; [reflexivity | split; [exact H4b | exact H5]].
    + destruct HR as (x & -> & HRx). destruct Hs as [Ha Hs].
      destruct (IH (2 * a)%Z x (2 + ((n + n) + 1))%nat HRx Hs ltac:(lia))
        as (hx & lx & w & H1 & H2 & H3 & H4 & H5).
      apply Vn_split in H4. destruct H4 as (w2 & H4a & H4).
      apply Vn_split in H4. destruct H4 as (w1 & H4b & H4c).
      cbn [Vn] in H4a. destruct H4a as (z1 & Ha1 & z2 & Ha2 & ->).
      cbn [Vn] in H4c. destruct H4c as (w' & H4c & ->).
      exists (wD *> lx), (wD *> w2), (wD *> w1).
      split; [|split; [|split; [|split]]].
      * exact (v0010 ([1; 1; 0] *> x) (wD *> lx) H3).
      * exact (V_D _ _ _ Ha1 Ha2).
      * exact (v1100 ([1; 1; 0] *> x) (wD *> lx) (wD *> w2) H3 (V_D _ _ _ Ha1 Ha2)).
      * apply Vn_D, H4b.
      * cbn [Rep]. exists w1, w. split; [reflexivity | split; [exact H4c | exact H5]].
    + destruct HR as (x & -> & HRx). destruct Hs as [Ha Hs].
      pose proof (half_bounds a) as Hh.
      set (h := ((a - 1) / 2)%Z) in *.
      destruct (IH h x (Z.to_nat (h - 3)) HRx Hs ltac:(lia))
        as (hx & lx & w & H1 & H2 & H3 & H4 & H5).
      exists ([0; 0; 0] *> x), ([0; 1; 1] *> x), ((if Z.even a then wi else wo) *> w).
      split; [|split; [|split; [|split]]].
      * exact (v0010 ([0; 1; 0] *> x) ([0; 0; 0] *> x) (v01 (0 >> x))).
      * apply v000.
      * exact (v1100 ([0; 1; 0] *> x) ([0; 0; 0] *> x) ([0; 1; 1] *> x) (v01 (0 >> x)) (v000 x)).
      * assert (Hq : Vn (S (Z.to_nat (h - 3))) hx w) by (exists lx; split; assumption).
        destruct (Vn_o _ _ _ Hq) as [Ho Hi].
        destruct (Z.even a) eqn:Hev.
        -- pose proof (half_even a Hev) as Hh2. fold h in Hh2.
           replace n with (S (S (S (S (Z.to_nat (h - 3)) + S (Z.to_nat (h - 3))))))
             by lia.
           exists ([0; 0; 1] *> x). split; [exact (v01 (1 >> x))|].
           exists (wo *> hx). split; [exact H1 | exact Hi].
        -- pose proof (half_odd a Hev) as Hh2. fold h in Hh2.
           replace n with (S (S (S (Z.to_nat (h - 3)) + S (Z.to_nat (h - 3)))))
             by lia.
           exists ([0; 0; 1] *> x). split; [exact (v01 (1 >> x))|].
           exists (wo *> hx). split; [exact H1 | exact Ho].
      * destruct (Z.even a); cbn [Rep]; exists w; (split; [reflexivity | exact H5]).
Qed.

(* the invariant *)

Definition Good (t : word) : Prop := forall n, safe 4 (iterPhi n t).

Definition Inv (c : Q * tape) : Prop :=
  exists j x s t, c = state j x /\ V x s /\ Rep t s /\ Good t.

Lemma Inv_step c : Inv c -> exists c', Inv c' /\ c -->+ c'.
Proof.
  intros (j & x & s & t & -> & Hxs & HR & HG).
  destruct (visit_lemma t 4%Z s 1%nat HR (HG O) eq_refl)
    as (h & l & w & H1 & H2 & H3 & H4 & H5).
  cbn [Vn] in H4. destruct H4 as (w' & H4 & ->).
  exists (state (S j) l). split.
  - exists (S j), l, w, (Phi t).
    split; [reflexivity|]. split; [exact H4|]. split; [exact H5|].
    intro n. exact (HG (S n)).
  - exact (epoch j x s l Hxs H3).
Qed.

Theorem nonhalt : ~ halts tm c0.
Proof.
  apply (multistep_nonhalt tm c0 (state O (wi *> 0inf)) start).
  apply progress_nonhalt with (P := Inv); [exact Inv_step|].
  exists O, (wi *> 0inf), (wo *> wo *> 0inf), T0.
  split; [reflexivity|]. split; [apply V_i, V_blank|]. split.
  - cbn [Rep T0]. exists (wo *> 0inf). split; [reflexivity|].
    exists 0inf. split; reflexivity.
  - exact good_T0.
Qed.
