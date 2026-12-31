From BusyCoq Require Import W28Defs.
From Coq Require Import ZArith NArith List Bool Lia.
Import ListNotations.
Close Scope sym_scope.
Local Open Scope Z_scope.
Local Open Scope list_scope.

Definition sw : Type := list (N * bool).

Definition sg (s : bool) : Z := if s then 1 else -1.

Fixpoint sval (l : sw) : Z :=
  match l with
  | [] => 0
  | (g, s) :: t => 2 ^ Z.of_N g * (sg s + 2 * sval t)
  end.

Definition shl1 (k : N) (l : sw) : sw :=
  match l with
  | [] => []
  | (g, s) :: t => ((k + g)%N, s) :: t
  end.

Lemma sval_shl1 : forall k l, sval (shl1 k l) = 2 ^ Z.of_N k * sval l.
Proof.
  intros k [|[g s] t]; cbn [shl1 sval].
  - lia.
  - rewrite N2Z.inj_add, Z.pow_add_r by lia. ring.
Qed.

Fixpoint bump (s : bool) (l : sw) : sw :=
  match l with
  | [] => [(0%N, s)]
  | (g, t) :: r =>
    if (g =? 0)%N
    then if eqb s t then shl1 1 (bump s r) else shl1 1 r
    else (0%N, s) :: ((g - 1)%N, t) :: r
  end.

Lemma sval_bump : forall s l, sval (bump s l) = sg s + sval l.
Proof.
  intros s l. induction l as [|[g t] r IH]; cbn [bump].
  - cbn [sval]. change (2 ^ Z.of_N 0) with 1. lia.
  - destruct (N.eqb_spec g 0) as [->|Hg].
    + destruct s, t; cbn [eqb]; rewrite sval_shl1, ?IH; cbn [sval sg];
        change (2 ^ Z.of_N 1) with 2; change (2 ^ Z.of_N 0) with 1; lia.
    + cbn [sval]. change (2 ^ Z.of_N 0) with 1.
      replace (Z.of_N g) with (1 + Z.of_N (g - 1)) by lia.
      rewrite Z.pow_add_r by lia. change (2 ^ 1) with 2. ring.
Qed.

Definition merge_step (s : bool) (t : sw) (rec : sw -> sw) : N -> sw -> sw :=
  fix go (g : N) (b : sw) {struct b} : sw :=
    match b with
    | [] => (g, s) :: t
    | (h, u) :: r =>
      match N.compare g h with
      | Lt => (g, s) :: rec (((h - g - 1)%N, u) :: r)
      | Gt => (h, u) :: go (g - h - 1)%N r
      | Eq =>
        if eqb s u
        then shl1 g (shl1 1 (bump s (rec r)))
        else shl1 g (shl1 1 (rec r))
      end
    end.

Fixpoint sadd (a : sw) : sw -> sw :=
  match a with
  | [] => fun b => b
  | (g, s) :: t => merge_step s t (sadd t) g
  end.

Lemma sval_merge : forall s t rec,
  (forall b, sval (rec b) = sval t + sval b) ->
  forall b g, sval (merge_step s t rec g b) = sval ((g, s) :: t) + sval b.
Proof.
  intros s t rec Hrec b. induction b as [|[h u] r IH]; intros g.
  - cbn [merge_step]. change (sval []) with 0. lia.
  - cbn [merge_step]. fold (merge_step s t rec).
    destruct (N.compare_spec g h) as [E|E|E].
    + subst h. destruct s, u; cbn [eqb]; rewrite !sval_shl1, ?sval_bump, Hrec;
        cbn [sval sg]; change (2 ^ Z.of_N 1) with 2; ring.
    + cbn [sval]. rewrite Hrec. cbn [sval].
      replace (Z.of_N h) with (Z.of_N g + 1 + Z.of_N (h - g - 1)) by lia.
      rewrite !Z.pow_add_r by lia. change (2 ^ 1) with 2. ring.
    + cbn [sval]. rewrite IH. cbn [sval].
      replace (Z.of_N g) with (Z.of_N h + 1 + Z.of_N (g - h - 1)) by lia.
      rewrite !Z.pow_add_r by lia. change (2 ^ 1) with 2. ring.
Qed.

Lemma sval_add : forall a b, sval (sadd a b) = sval a + sval b.
Proof.
  intros a. induction a as [|[g s] t IH]; intros b.
  - reflexivity.
  - cbn [sadd]. apply sval_merge. exact IH.
Qed.

Definition sneg (l : sw) : sw := map (fun p => (fst p, negb (snd p))) l.

Lemma sval_neg : forall l, sval (sneg l) = - sval l.
Proof.
  intros l. induction l as [|[g s] t IH].
  - reflexivity.
  - unfold sneg in *. cbn [map sval fst snd]. rewrite IH.
    destruct s; cbn [negb sg]; ring.
Qed.

Definition ssub (a b : sw) : sw := sadd a (sneg b).

Lemma sval_sub : forall a b, sval (ssub a b) = sval a - sval b.
Proof. intros. unfold ssub. rewrite sval_add, sval_neg. lia. Qed.

Fixpoint ssign (l : sw) : comparison :=
  match l with
  | [] => Eq
  | (_, s) :: t =>
    match t with
    | [] => if s then Gt else Lt
    | _ => ssign t
    end
  end.

Lemma ssign_nonempty : forall t, t <> [] -> ssign t <> Eq.
Proof.
  intros t. induction t as [|[g s] r IH]; intros H.
  - congruence.
  - destruct r as [|p r'].
    + destruct s; discriminate.
    + change (ssign ((g, s) :: p :: r')) with (ssign (p :: r')).
      apply IH. discriminate.
Qed.

Lemma ssign_spec : forall l,
  match ssign l with
  | Eq => sval l = 0
  | Gt => 0 < sval l
  | Lt => sval l < 0
  end.
Proof.
  intros l. induction l as [|[g s] r IH].
  - reflexivity.
  - assert (P : 0 < 2 ^ Z.of_N g) by (apply Z.pow_pos_nonneg; lia).
    destruct r as [|p r'].
    + destruct s; cbn [ssign sval sg]; lia.
    + change (ssign ((g, s) :: p :: r')) with (ssign (p :: r')).
      change (sval ((g, s) :: p :: r'))
        with (2 ^ Z.of_N g * (sg s + 2 * sval (p :: r'))).
      assert (N : ssign (p :: r') <> Eq) by (apply ssign_nonempty; discriminate).
      destruct (ssign (p :: r')).
      * congruence.
      * apply Z.mul_pos_neg; [exact P | destruct s; cbn [sg]; lia].
      * apply Z.mul_pos_pos; [exact P | destruct s; cbn [sg]; lia].
Qed.

Definition scmp (a b : sw) : comparison := ssign (ssub a b).

Lemma scmp_spec : forall a b, scmp a b = (sval a ?= sval b).
Proof.
  intros a b. unfold scmp. pose proof (ssign_spec (ssub a b)) as H.
  rewrite sval_sub in H. symmetry. destruct (ssign (ssub a b)).
  - apply Z.compare_eq_iff. lia.
  - apply Z.compare_lt_iff. lia.
  - apply Z.compare_gt_iff. lia.
Qed.

Definition sleb (a b : sw) : bool :=
  match scmp a b with Gt => false | _ => true end.

Lemma sleb_spec : forall a b, sleb a b = (sval a <=? sval b).
Proof. intros. unfold sleb, Z.leb. rewrite scmp_spec. reflexivity. Qed.

Definition sltb (a b : sw) : bool :=
  match scmp a b with Lt => true | _ => false end.

Lemma sltb_spec : forall a b, sltb a b = (sval a <? sval b).
Proof. intros. unfold sltb, Z.ltb. rewrite scmp_spec. reflexivity. Qed.

Definition spos (a : sw) : bool :=
  match ssign a with Gt => true | _ => false end.

Lemma spos_spec : forall a, spos a = (0 <? sval a).
Proof.
  intros a. unfold spos. pose proof (ssign_spec a) as H. symmetry.
  destruct (ssign a).
  - apply Z.ltb_ge. lia.
  - apply Z.ltb_ge. lia.
  - apply Z.ltb_lt. lia.
Qed.

Fixpoint sofpos (p : positive) : sw :=
  match p with
  | xH => [(0%N, true)]
  | xO q => shl1 1 (sofpos q)
  | xI q => bump true (shl1 1 (sofpos q))
  end.

Lemma sval_ofpos : forall p, sval (sofpos p) = Zpos p.
Proof.
  intros p. induction p as [q IH|q IH|]; cbn [sofpos].
  - rewrite sval_bump, sval_shl1, IH. change (2 ^ Z.of_N 1) with 2.
    cbn [sg]. lia.
  - rewrite sval_shl1, IH. change (2 ^ Z.of_N 1) with 2. lia.
  - reflexivity.
Qed.

Definition sofZ (z : Z) : sw :=
  match z with
  | Z0 => []
  | Zpos p => sofpos p
  | Zneg p => sneg (sofpos p)
  end.

Lemma sval_ofZ : forall z, sval (sofZ z) = z.
Proof.
  intros [|p|p]; cbn [sofZ].
  - reflexivity.
  - apply sval_ofpos.
  - rewrite sval_neg, sval_ofpos. reflexivity.
Qed.

Definition spw (e : Z) : sw :=
  if 0 <=? e then [(Z.to_N e, true)] else [].

Lemma sval_pw : forall e, sval (spw e) = 2 ^ e.
Proof.
  intros e. unfold spw. destruct (Z.leb_spec 0 e) as [H|H].
  - cbn [sval sg]. rewrite Z2N.id by lia. lia.
  - rewrite Z.pow_neg_r by lia. reflexivity.
Qed.

Definition sshl (k : Z) (l : sw) : sw :=
  if 0 <=? k then shl1 (Z.to_N k) l else [].

Lemma sval_shl : forall k l, sval (sshl k l) = sval l * 2 ^ k.
Proof.
  intros k l. unfold sshl. destruct (Z.leb_spec 0 k) as [H|H].
  - rewrite sval_shl1, Z2N.id by lia. ring.
  - rewrite Z.pow_neg_r by lia. cbn [sval]. ring.
Qed.

Fixpoint shr_aux (b : bool) (k : N) (l : sw) : sw :=
  match l with
  | [] => if b then [(0%N, false)] else []
  | (g, s) :: t =>
    if (k <=? g)%N
    then
      let r := ((g - k)%N, s) :: t in
      if b then bump false r else r
    else shr_aux (negb s) (k - g - 1) t
  end.

Lemma div_odd_step : forall a v r j,
  0 <= j -> 0 <= r <= 1 -> a = 2 * v + r ->
  a / 2 ^ (j + 1) = v / 2 ^ j.
Proof.
  intros a v r j Hj Hr ->.
  assert (0 < 2 ^ j) by (apply Z.pow_pos_nonneg; lia).
  rewrite Z.pow_add_r by lia. change (2 ^ 1) with 2.
  rewrite (Z.mul_comm (2 ^ j)), <- Z.div_div by lia.
  replace ((2 * v + r) / 2) with v; [reflexivity|].
  apply Z.div_unique with r; lia.
Qed.

Lemma sval_shr_aux : forall l b k,
  sval (shr_aux b k l) = (2 * sval l - Z.b2z b) / 2 ^ (Z.of_N k + 1).
Proof.
  intros l. induction l as [|[g s] t IH]; intros b k.
  - assert (0 < 2 ^ (Z.of_N k + 1)) by (apply Z.pow_pos_nonneg; lia).
    destruct b; cbn [shr_aux Z.b2z].
    + change (sval [(0%N, false)]) with (-1). change (sval []) with 0.
      apply Z.div_unique with (2 ^ (Z.of_N k + 1) - 1); lia.
    + change (sval []) with 0. change (2 * 0 - 0) with 0.
      symmetry. apply Z.div_0_l. lia.
  - cbn [shr_aux]. destruct (N.leb_spec k g) as [H|H].
    + set (V := 2 ^ Z.of_N (g - k) * (sg s + 2 * sval t)).
      assert (E : sval ((g, s) :: t) = 2 ^ Z.of_N k * V).
      { unfold V. cbn [sval].
        replace (Z.of_N g) with (Z.of_N k + Z.of_N (g - k)) by lia.
        rewrite Z.pow_add_r by lia. ring. }
      assert (R : sval (((g - k)%N, s) :: t) = V) by reflexivity.
      assert (P : 0 < 2 ^ Z.of_N k) by (apply Z.pow_pos_nonneg; lia).
      assert (Q : 2 ^ (Z.of_N k + 1) = 2 * 2 ^ Z.of_N k).
      { rewrite Z.pow_add_r by lia. change (2 ^ 1) with 2. ring. }
      rewrite E, Q. destruct b; cbn [Z.b2z].
      * rewrite sval_bump, R. cbn [sg].
        apply Z.div_unique with (2 * 2 ^ Z.of_N k - 1); lia.
      * rewrite R. apply Z.div_unique with 0; lia.
    + rewrite IH. cbn [sval].
      set (j := Z.of_N (k - g - 1)). set (v := sval t).
      assert (Hj : 0 <= j) by (unfold j; lia).
      assert (P : 0 < 2 ^ (Z.of_N g + 1)) by (apply Z.pow_pos_nonneg; lia).
      assert (Q : 0 < 2 ^ (j + 1)) by (apply Z.pow_pos_nonneg; lia).
      replace (Z.of_N k + 1) with ((Z.of_N g + 1) + (j + 1)) by (unfold j; lia).
      rewrite (Z.pow_add_r 2 (Z.of_N g + 1) (j + 1)) by lia.
      rewrite <- Z.div_div by lia.
      assert (A : (2 * (2 ^ Z.of_N g * (sg s + 2 * v)) - Z.b2z b) / 2 ^ (Z.of_N g + 1)
                  = sg s + 2 * v - Z.b2z b).
      { symmetry.
        apply Z.div_unique with (if b then 2 ^ (Z.of_N g + 1) - 1 else 0).
        - destruct b; lia.
        - rewrite Z.pow_add_r by lia. change (2 ^ 1) with 2.
          destruct b; cbn [Z.b2z]; ring. }
      rewrite A. destruct s, b; cbn [sg negb Z.b2z].
      * rewrite (div_odd_step (2 * v - 0) v 0 j) by lia.
        rewrite (div_odd_step (1 + 2 * v - 1) v 0 j) by lia. reflexivity.
      * rewrite (div_odd_step (2 * v - 0) v 0 j) by lia.
        rewrite (div_odd_step (1 + 2 * v - 0) v 1 j) by lia. reflexivity.
      * rewrite (div_odd_step (2 * v - 1) (v - 1) 1 j) by lia.
        rewrite (div_odd_step (-1 + 2 * v - 1) (v - 1) 0 j) by lia. reflexivity.
      * replace (-1 + 2 * v - 0) with (2 * v - 1) by lia. reflexivity.
Qed.

Definition sshr (k : Z) (l : sw) : sw :=
  if 0 <=? k then shr_aux false (Z.to_N k) l else [].

Lemma sval_shr : forall k l, sval (sshr k l) = sval l / 2 ^ k.
Proof.
  intros k l. unfold sshr. destruct (Z.leb_spec 0 k) as [H|H].
  - rewrite sval_shr_aux, Z2N.id by lia. cbn [Z.b2z].
    assert (0 < 2 ^ k) by (apply Z.pow_pos_nonneg; lia).
    rewrite Z.sub_0_r, Z.pow_add_r by lia. change (2 ^ 1) with 2.
    rewrite (Z.mul_comm (2 ^ k)). apply Z.div_mul_cancel_l; lia.
  - rewrite Z.pow_neg_r, Zdiv_0_r by lia. reflexivity.
Qed.

Fixpoint naf (n : nat) (l : sw) : sw :=
  match n with
  | O => l
  | S n' =>
    match l with
    | (g, s) :: (h, u) :: r =>
      if (h =? 0)%N
      then
        if eqb s u
        then (g, negb s) :: naf n' (shl1 1 (bump s r))
        else (g, negb s) :: naf n' (shl1 1 r)
      else (g, s) :: naf n' ((h, u) :: r)
    | _ => l
    end
  end.

Lemma sval_naf : forall n l, sval (naf n l) = sval l.
Proof.
  intros n. induction n as [|n IH]; intros l; [reflexivity|].
  destruct l as [|[g s] [|[h u] r]]; try reflexivity.
  cbn [naf]. destruct (N.eqb_spec h 0) as [->|Hh].
  - destruct s, u; cbn [eqb negb];
      match goal with
      | |- sval ((?g', ?s') :: naf n ?m) = _ =>
        change (sval ((g', s') :: naf n m))
          with (2 ^ Z.of_N g' * (sg s' + 2 * sval (naf n m)))
      end;
      rewrite IH, sval_shl1, ?sval_bump; cbn [sval sg];
      change (2 ^ Z.of_N 1) with 2; change (2 ^ Z.of_N 0) with 1; ring.
  - change (sval ((g, s) :: naf n ((h, u) :: r)))
      with (2 ^ Z.of_N g * (sg s + 2 * sval (naf n ((h, u) :: r)))).
    rewrite IH. reflexivity.
Qed.

Definition snaf (l : sw) : sw := naf (length l) l.

Lemma sval_snaf : forall l, sval (snaf l) = sval l.
Proof. intros. apply sval_naf. Qed.

Definition seven (l : sw) : bool :=
  match l with
  | [] => true
  | (g, _) :: _ => negb (g =? 0)%N
  end.

Lemma seven_spec : forall l, Z.even (sval l) = seven l.
Proof.
  intros [|[g s] t]; [reflexivity|]. cbn [sval seven].
  destruct (N.eqb_spec g 0) as [->|H]; cbn [negb].
  - change (2 ^ Z.of_N 0) with 1. rewrite Z.mul_1_l, Z.even_add_mul_2.
    destruct s; reflexivity.
  - rewrite Z.even_mul, Z.even_pow by lia. reflexivity.
Qed.

Definition slow (l : sw) : Z :=
  match l with
  | [] => 0
  | (g, _) :: _ => Z.of_N g
  end.

Lemma nu2_odd : forall a, Z.odd a = true -> nu2 a = 0.
Proof. intros [|[p|p|]|p] H; try reflexivity; discriminate. Qed.

Lemma nu2_double : forall a, 0 < a -> nu2 (2 * a) = 1 + nu2 a.
Proof. intros [|p|p] H; try lia. reflexivity. Qed.

Lemma nu2_pow : forall g o,
  0 < o -> Z.odd o = true -> nu2 (2 ^ Z.of_N g * o) = Z.of_N g.
Proof.
  intros g o Ho Hodd. induction g as [|g IH] using N.peano_ind.
  - change (2 ^ Z.of_N 0) with 1. rewrite Z.mul_1_l. apply nu2_odd, Hodd.
  - assert (0 < 2 ^ Z.of_N g) by (apply Z.pow_pos_nonneg; lia).
    rewrite N2Z.inj_succ, Z.pow_succ_r, <- Z.mul_assoc by lia.
    rewrite nu2_double by (apply Z.mul_pos_pos; lia). lia.
Qed.

Lemma nu2_spec : forall l, 0 < sval l -> nu2 (sval l) = slow l.
Proof.
  intros [|[g s] t] H.
  - cbn [sval] in H. lia.
  - cbn [sval slow] in *.
    assert (P : 0 < 2 ^ Z.of_N g) by (apply Z.pow_pos_nonneg; lia).
    apply nu2_pow.
    + apply Z.mul_pos_cancel_l in H; assumption.
    + rewrite Z.odd_add_mul_2. destruct s; reflexivity.
Qed.

Lemma ones_double : forall a, 0 <= a -> ones (2 * a) = ones a.
Proof. intros [|p|p] H; try lia; reflexivity. Qed.

Lemma ones_succ_double : forall a, 0 <= a -> ones (2 * a + 1) = 1 + ones a.
Proof. intros [|p|p] H; try lia; reflexivity. Qed.

Lemma ones_concat : forall g c a,
  0 <= c < 2 ^ Z.of_N g -> 0 <= a ->
  ones (c + 2 ^ Z.of_N g * a) = ones c + ones a.
Proof.
  intros g. induction g as [|g IH] using N.peano_ind; intros c a Hc Ha.
  - change (2 ^ Z.of_N 0) with 1 in *. replace c with 0 by lia.
    rewrite Z.add_0_l, Z.mul_1_l. reflexivity.
  - rewrite N2Z.inj_succ, Z.pow_succ_r in * by lia.
    pose proof (Z.div2_odd c) as E.
    assert (B : 0 <= Z.b2z (Z.odd c) <= 1) by (destruct (Z.odd c); cbn; lia).
    set (c' := Z.div2 c) in *.
    assert (Hc' : 0 <= c' < 2 ^ Z.of_N g) by lia.
    assert (P : 0 <= 2 ^ Z.of_N g * a) by (apply Z.mul_nonneg_nonneg; lia).
    rewrite E. destruct (Z.odd c); cbn [Z.b2z].
    + replace (2 * c' + 1 + 2 * 2 ^ Z.of_N g * a)
        with (2 * (c' + 2 ^ Z.of_N g * a) + 1) by ring.
      rewrite !ones_succ_double by lia. rewrite IH by assumption. lia.
    + rewrite Z.add_0_r.
      replace (2 * c' + 2 * 2 ^ Z.of_N g * a)
        with (2 * (c' + 2 ^ Z.of_N g * a)) by ring.
      rewrite !ones_double by lia. apply IH; assumption.
Qed.

Lemma ones_full : forall g, ones (2 ^ Z.of_N g - 1) = Z.of_N g.
Proof.
  intros g. induction g as [|g IH] using N.peano_ind; [reflexivity|].
  assert (0 < 2 ^ Z.of_N g) by (apply Z.pow_pos_nonneg; lia).
  rewrite N2Z.inj_succ, Z.pow_succ_r by lia.
  replace (2 * 2 ^ Z.of_N g - 1) with (2 * (2 ^ Z.of_N g - 1) + 1) by ring.
  rewrite ones_succ_double by lia. lia.
Qed.

Lemma mod_concat : forall a b c X,
  0 <= a -> 0 <= b -> 0 <= c < 2 ^ a ->
  (c + 2 ^ a * X) mod 2 ^ (a + b) = c + 2 ^ a * (X mod 2 ^ b).
Proof.
  intros a b c X Ha Hb Hc.
  assert (0 < 2 ^ a) by (apply Z.pow_pos_nonneg; lia).
  assert (0 < 2 ^ b) by (apply Z.pow_pos_nonneg; lia).
  rewrite Z.pow_add_r by lia. rewrite Z.rem_mul_r by lia.
  rewrite (Z.mul_comm (2 ^ a) X).
  rewrite Z.mod_add, Z.div_add by lia.
  rewrite Z.mod_small, Z.div_small by lia.
  rewrite Z.add_0_l. reflexivity.
Qed.

Fixpoint spop (b : bool) (t : Z) (l : sw) : Z :=
  match l with
  | [] => if b then t else 0
  | (g, s) :: r =>
    if Z.of_N g <? t
    then (if b then Z.of_N g else 1) + spop (negb s) (t - Z.of_N g - 1) r
    else if b then t else 0
  end.

Lemma spop_spec : forall l b t,
  0 <= t -> spop b t l = ones ((sval l - Z.b2z b) mod 2 ^ t).
Proof.
  intros l. induction l as [|[g s] r IH]; intros b t Ht.
  - assert (0 < 2 ^ t) by (apply Z.pow_pos_nonneg; lia).
    cbn [spop sval]. destruct b; cbn [Z.b2z].
    + replace ((0 - 1) mod 2 ^ t) with (2 ^ t - 1).
      * replace t with (Z.of_N (Z.to_N t)) by lia. rewrite ones_full. reflexivity.
      * apply Z.mod_unique with (-1); lia.
    + rewrite Z.sub_0_r, Z.mod_0_l by lia. reflexivity.
  - cbn [spop sval]. set (G := Z.of_N g). set (v := sval r).
    assert (HG : 0 <= G) by (unfold G; lia).
    assert (P : 0 < 2 ^ G) by (apply Z.pow_pos_nonneg; lia).
    destruct (Z.ltb_spec G t) as [H|H].
    + set (t' := t - G - 1).
      assert (Ht' : 0 <= t') by (unfold t'; lia).
      assert (Q : 0 < 2 ^ t') by (apply Z.pow_pos_nonneg; lia).
      rewrite (IH (negb s) t' Ht'). fold v.
      set (X := v - Z.b2z (negb s)).
      pose proof (Z.mod_pos_bound X (2 ^ t') Q) as HM.
      set (M := X mod 2 ^ t') in *.
      destruct b; cbn [Z.b2z].
      * replace (2 ^ G * (sg s + 2 * v) - 1)
          with ((2 ^ G - 1) + 2 ^ (G + 1) * X).
        2:{ unfold X. rewrite Z.pow_add_r by lia. change (2 ^ 1) with 2.
            destruct s; cbn [sg negb Z.b2z]; ring. }
        replace t with ((G + 1) + t') by (unfold t'; lia).
        assert (W : 2 ^ (G + 1) = 2 * 2 ^ G).
        { rewrite Z.pow_add_r by lia. change (2 ^ 1) with 2. ring. }
        rewrite mod_concat by lia. fold M.
        replace (G + 1) with (Z.of_N (N.succ g)) by (unfold G; lia).
        assert (W' : 2 ^ Z.of_N (N.succ g) = 2 * 2 ^ G).
        { rewrite N2Z.inj_succ, Z.pow_succ_r by lia. reflexivity. }
        rewrite ones_concat by lia. unfold G. rewrite ones_full. reflexivity.
      * rewrite Z.sub_0_r.
        replace (2 ^ G * (sg s + 2 * v)) with (0 + 2 ^ G * (1 + 2 * X)).
        2:{ unfold X. destruct s; cbn [sg negb Z.b2z]; ring. }
        replace t with (G + (1 + t')) by (unfold t'; lia).
        rewrite mod_concat by lia.
        assert (I : (1 + 2 * X) mod 2 ^ (1 + t') = 1 + 2 * M).
        { exact (mod_concat 1 t' 1 X ltac:(lia) Ht' ltac:(change (2 ^ 1) with 2; lia)). }
        rewrite I. unfold G.
        rewrite ones_concat by (fold G; lia).
        change (ones 0) with 0.
        rewrite Z.add_0_l, (Z.add_comm 1 (2 * M)), ones_succ_double by lia. reflexivity.
    + assert (E : 2 ^ G = 2 ^ t * 2 ^ (G - t)).
      { rewrite <- Z.pow_add_r by lia. f_equal. lia. }
      assert (Q : 0 < 2 ^ t) by (apply Z.pow_pos_nonneg; lia).
      set (Y := 2 ^ (G - t) * (sg s + 2 * v)).
      replace (2 ^ G * (sg s + 2 * v)) with (2 ^ t * Y)
        by (unfold Y; rewrite E; ring).
      destruct b; cbn [Z.b2z].
      * replace ((2 ^ t * Y - 1) mod 2 ^ t) with (2 ^ t - 1).
        -- replace t with (Z.of_N (Z.to_N t)) by lia. rewrite ones_full. reflexivity.
        -- apply Z.mod_unique with (Y - 1); lia.
      * rewrite Z.sub_0_r, Z.mul_comm, Z.mod_mul by lia. reflexivity.
Qed.

Definition spi (t : Z) (l : sw) : Z :=
  if t <=? 0 then 0 else spop false t l.

Lemma spi_spec : forall t l, spi t l = pi_t t (sval l).
Proof.
  intros t l. unfold spi, pi_t. destruct (Z.leb_spec t 0) as [H|H]; [reflexivity|].
  rewrite spop_spec by lia. cbn [Z.b2z]. rewrite Z.sub_0_r. reflexivity.
Qed.

Definition signed_sum (l : list (bool * Z)) : Z :=
  fold_right (fun (c : bool * Z) (a : Z) =>
                (if fst c then 2 ^ snd c else - 2 ^ snd c) + a) 0 l.

Fixpoint sterms (o : Z) (l : sw) : list (bool * Z) :=
  match l with
  | [] => []
  | (g, s) :: t => (s, o + Z.of_N g) :: sterms (o + Z.of_N g + 1) t
  end.

Lemma sterms_sum : forall l o,
  0 <= o -> signed_sum (sterms o l) = 2 ^ o * sval l.
Proof.
  intros l. induction l as [|[g s] t IH]; intros o Ho.
  - cbn. lia.
  - cbn [sterms sval]. unfold signed_sum in *. cbn [fold_right fst snd].
    rewrite IH by lia. rewrite !Z.pow_add_r by lia. change (2 ^ 1) with 2.
    destruct s; cbn [sg]; ring.
Qed.

Lemma sterms_length : forall l o, length (sterms o l) = length l.
Proof.
  intros l. induction l as [|[g s] t IH]; intros o; cbn [sterms length].
  - reflexivity.
  - rewrite IH. reflexivity.
Qed.

Lemma sterms_nonneg : forall l o,
  0 <= o -> Forall (fun c => 0 <= snd c) (sterms o l).
Proof.
  intros l. induction l as [|[g s] t IH]; intros o Ho; cbn [sterms]; constructor.
  - cbn [snd]. lia.
  - apply IH. lia.
Qed.

Lemma sval_terms : forall l, signed_sum (sterms 0 l) = sval l.
Proof. intros. rewrite sterms_sum by lia. change (2 ^ 0) with 1. lia. Qed.

Definition parse_at (a z : Z) : option (list segment * Z) :=
  match a with
  | Zpos n => parse_pos n z
  | _ => None
  end.

Lemma parse_at_four : forall a z, 0 < a -> parse_at (4 * a) z = parse_at a (z + 2).
Proof. intros [|p|p] z H; try lia. reflexivity. Qed.

Lemma parse_at_pow : forall h a z,
  0 < a -> parse_at (2 ^ (2 * Z.of_N h) * a) z = parse_at a (z + 2 * Z.of_N h).
Proof.
  intros h. induction h as [|h IH] using N.peano_ind; intros a z Ha.
  - change (2 ^ (2 * Z.of_N 0)) with 1. rewrite Z.mul_1_l. f_equal. lia.
  - assert (P : 0 < 2 ^ (2 * Z.of_N h)) by (apply Z.pow_pos_nonneg; lia).
    replace (2 ^ (2 * Z.of_N (N.succ h)) * a)
      with (4 * (2 ^ (2 * Z.of_N h) * a)).
    2:{ rewrite N2Z.inj_succ.
        replace (2 * Z.succ (Z.of_N h)) with (2 * Z.of_N h + 2) by lia.
        rewrite Z.pow_add_r by lia. change (2 ^ 2) with 4. ring. }
    rewrite parse_at_four by (apply Z.mul_pos_pos; lia).
    rewrite IH by exact Ha. f_equal. lia.
Qed.

Lemma parse_at_one : forall m z,
  0 < m ->
  parse_at (4 * m + 1) z =
    match parse_at m 0 with
    | Some (l, u) => Some ((z + 2, qd1) :: l, u)
    | None => None
    end.
Proof. intros [|p|p] z H; try lia. reflexivity. Qed.

Lemma parse_at_two : forall m z,
  0 <= m -> parse_at (4 * m + 2) z = Some ([(z + 2, qd2)], m).
Proof. intros [|p|p] z H; try lia; reflexivity. Qed.

Lemma parse_at_three : forall m z,
  0 <= m -> parse_at (4 * m + 3) z = Some ([(z + 2, qd3)], m).
Proof. intros [|p|p] z H; try lia; reflexivity. Qed.

Definition sdigit (s : bool) (t : sw) : Z :=
  (sg s + 2 * match t with (0%N, u) :: _ => sg u | _ => 0 end) mod 4.

Lemma sdigit_spec : forall s t,
  (sg s + 2 * sval t) mod 4 = sdigit s t
  /\ (sdigit s t = 1 \/ sdigit s t = 3).
Proof.
  intros s t. split.
  - unfold sdigit. destruct t as [|[g u] r].
    + reflexivity.
    + cbn [sval]. destruct g as [|p].
      * change (2 ^ Z.of_N 0) with 1. rewrite Z.mul_1_l.
        replace (sg s + 2 * (sg u + 2 * sval r))
          with (sg s + 2 * sg u + sval r * 4) by ring.
        apply Z.mod_add. lia.
      * replace (2 ^ Z.of_N (Npos p)) with (2 * 2 ^ (Z.of_N (Npos p) - 1)).
        2:{ rewrite <- Z.pow_succ_r by lia. f_equal. lia. }
        replace (sg s + 2 * (2 * 2 ^ (Z.of_N (Npos p) - 1) * (sg u + 2 * sval r)))
          with (sg s + 2 * 0 + (2 ^ (Z.of_N (Npos p) - 1) * (sg u + 2 * sval r)) * 4)
          by ring.
        apply Z.mod_add. lia.
  - unfold sdigit. destruct t as [|[g u] r].
    + destruct s; [left|right]; reflexivity.
    + destruct g as [|p].
      * destruct s, u; cbn [sg]; auto.
      * destruct s; [left|right]; reflexivity.
Qed.

Fixpoint sparse_parse (n : nat) (l : sw) (z : Z) : option (list segment * sw) :=
  match n with
  | O => None
  | S n' =>
    if spos l
    then
      match l with
      | [] => None
      | (g, s) :: t =>
        let z' := z + 2 * Z.of_N (N.div2 g) + 2 in
        if N.odd g
        then Some ([(z', qd2)], shr_aux false 2 ((1%N, s) :: t))
        else
          let m := shr_aux false 2 ((0%N, s) :: t) in
          if sdigit s t =? 1
          then
            if spos m
            then
              match sparse_parse n' m 0 with
              | Some (r, u) => Some ((z', qd1) :: r, u)
              | None => None
              end
            else None
          else Some ([(z', qd3)], m)
      end
    else None
  end.

Lemma sval_low_two : forall l,
  sval (shr_aux false 2 l) = sval l / 4.
Proof.
  intros l. rewrite sval_shr_aux. cbn [Z.b2z]. rewrite Z.sub_0_r.
  change (2 ^ (Z.of_N 2 + 1)) with (2 * 4).
  apply Z.div_mul_cancel_l; lia.
Qed.

Lemma sparse_parse_spec : forall n l z r u,
  sparse_parse n l z = Some (r, u) -> parse_at (sval l) z = Some (r, sval u).
Proof.
  intros n. induction n as [|n IH]; intros l z r u H; [discriminate|].
  cbn [sparse_parse] in H.
  destruct (spos l) eqn:Hpos; [|discriminate].
  rewrite spos_spec, Z.ltb_lt in Hpos.
  destruct l as [|[g s] t]; [discriminate|].
  set (h := N.div2 g) in *.
  set (g0 := if N.odd g then 1%N else 0%N).
  assert (Eg : g = (2 * h + g0)%N).
  { unfold h, g0. rewrite (N.div2_odd g) at 1. destruct (N.odd g); reflexivity. }
  set (l0 := (g0, s) :: t).
  assert (El : sval ((g, s) :: t) = 2 ^ (2 * Z.of_N h) * sval l0).
  { unfold l0. cbn [sval]. rewrite Eg at 1.
    replace (Z.of_N (2 * h + g0)) with (2 * Z.of_N h + Z.of_N g0) by lia.
    rewrite Z.pow_add_r by lia. ring. }
  assert (P : 0 < 2 ^ (2 * Z.of_N h)) by (apply Z.pow_pos_nonneg; lia).
  assert (Hl0 : 0 < sval l0).
  { rewrite El in Hpos. apply Z.mul_pos_cancel_l in Hpos; assumption. }
  rewrite El, parse_at_pow by exact Hl0.
  pose proof (Z.div_mod (sval l0) 4 ltac:(lia)) as D.
  assert (Q : 0 <= sval l0 / 4) by (apply Z.div_pos; lia).
  unfold g0 in l0.
  destruct (N.odd g) eqn:Hodd.
  - set (m := shr_aux false 2 ((1%N, s) :: t)) in H.
    injection H as <- <-. unfold m. rewrite sval_low_two. fold l0.
    assert (R : sval l0 mod 4 = 2).
    { unfold l0. cbn [sval]. change (2 ^ Z.of_N 1) with 2.
      replace (2 * (sg s + 2 * sval t))
        with (2 + (sval t + (if s then 0 else -1)) * 4)
        by (destruct s; cbn [sg]; ring).
      rewrite Z.mod_add by lia. reflexivity. }
    rewrite D at 1. rewrite R. apply parse_at_two. exact Q.
  - assert (R : sval l0 mod 4 = sdigit s t).
    { unfold l0. cbn [sval]. change (2 ^ Z.of_N 0) with 1. rewrite Z.mul_1_l.
      apply sdigit_spec. }
    destruct (sdigit_spec s t) as [_ Dg].
    set (m := shr_aux false 2 ((0%N, s) :: t)) in H.
    assert (Em : sval m = sval l0 / 4) by (apply sval_low_two).
    clearbody m.
    destruct (Z.eqb_spec (sdigit s t) 1) as [E1|E1].
    + destruct (spos m) eqn:Hm; [|discriminate].
      rewrite spos_spec, Z.ltb_lt, Em in Hm.
      destruct (sparse_parse n m 0) as [[r' u']|] eqn:Hr; [|discriminate].
      injection H as <- <-.
      apply IH in Hr. rewrite Em in Hr.
      rewrite D at 1. rewrite R, E1, parse_at_one by exact Hm.
      rewrite Hr. reflexivity.
    + injection H as <- <-. rewrite Em.
      rewrite D at 1. rewrite R.
      replace (sdigit s t) with 3 by lia.
      apply parse_at_three. exact Q.
Qed.

Fixpoint sfits (first : bool) (d : Z) (v : sw) (l : list segment) : bool :=
  match l with
  | [] => sleb v (spw d)
  | s :: t =>
    let k := seg_k s in
    let w := if first
             then sadd (spw (k + 1)) (sofZ (-1))
             else sadd v (sadd (spw (k + 1)) (sofZ (-2))) in
    let d' := carry_d k d in
    let v' := sadd (sshl (carry_j k) (sadd (shl1 1 w) (sofZ (-1)))) (sofZ 1) in
    sleb w (spw d) && sltb (sadd v' (sofZ 2)) (spw d') &&
    match snd s with
    | qd1 => sfits false d' (sadd v' (sofZ 1)) t
    | qd2 => sfits false d' v' t
    | qd3 => sfits false (d' + 1) (sadd (shl1 1 v') (sofZ 2)) t
    end
  end.

Lemma sfits_sound : forall l first d v,
  (forall s, In s l -> 0 <= seg_k s) ->
  sfits first d v l = read_fits first d (sval v) l.
Proof.
  intros l. induction l as [|s t IH]; intros first d v Hk.
  - cbn [sfits read_fits]. rewrite sleb_spec, sval_pw. reflexivity.
  - cbn [sfits read_fits].
    assert (K : 0 <= seg_k s) by (apply Hk; left; reflexivity).
    assert (Hk' : forall s', In s' t -> 0 <= seg_k s')
      by (intros; apply Hk; right; assumption).
    set (k := seg_k s) in *.
    set (w := if first
              then sadd (spw (k + 1)) (sofZ (-1))
              else sadd v (sadd (spw (k + 1)) (sofZ (-2)))).
    assert (W : sval w = add_v first k (sval v)).
    { unfold w, add_v. destruct first; rewrite !sval_add, !sval_pw, !sval_ofZ.
      - lia.
      - rewrite Z.pow_add_r by lia. change (2 ^ 1) with 2. lia. }
    set (v' := sadd (sshl (carry_j k) (sadd (shl1 1 w) (sofZ (-1)))) (sofZ 1)).
    assert (V : sval v' = carry_v k (add_v first k (sval v))).
    { unfold v', carry_v.
      rewrite sval_add, sval_shl, sval_add, sval_shl1, !sval_ofZ, W.
      change (2 ^ Z.of_N 1) with 2.
      replace (2 * add_v first k (sval v) + -1)
        with (2 * add_v first k (sval v) - 1) by lia.
      reflexivity. }
    rewrite sleb_spec, sltb_spec, !sval_pw, sval_add, sval_ofZ, W, V.
    f_equal. destruct (snd s); rewrite IH by assumption.
    + rewrite sval_add, sval_ofZ, V. reflexivity.
    + rewrite V. reflexivity.
    + rewrite sval_add, sval_shl1, sval_ofZ, V. reflexivity.
Qed.

Fixpoint bfits (first : bool) (d B : Z) (l : list segment) : bool :=
  match l with
  | [] => B <=? d
  | s :: t =>
    let k := seg_k s in
    let Bw := if first then k + 1 else Z.max B (k + 1) + 1 in
    let d' := carry_d k d in
    let Bv := Bw + 1 + carry_j k in
    (0 <=? k) && (0 <=? B) && (Bw <=? d) && (Bv + 2 <=? d') &&
    match snd s with
    | qd1 => bfits false d' (Bv + 1) t
    | qd2 => bfits false d' Bv t
    | qd3 => bfits false (d' + 1) (Bv + 2) t
    end
  end.

Lemma bfits_sound : forall l first d B v,
  bfits first d B l = true ->
  0 <= B ->
  (first = false -> v <= 2 ^ B) ->
  (l = [] -> v <= 2 ^ B) ->
  read_fits first d v l = true.
Proof.
  intros l. induction l as [|s t IH]; intros first d B v H HB Hv Hnil.
  - cbn [bfits] in H. apply Z.leb_le in H. cbn [read_fits]. apply Z.leb_le.
    specialize (Hnil eq_refl).
    pose proof (Z.pow_le_mono_r 2 B d ltac:(lia) H). lia.
  - cbn [bfits] in H. cbn [read_fits].
    set (k := seg_k s) in *.
    set (Bw := if first then k + 1 else Z.max B (k + 1) + 1) in *.
    set (d' := carry_d k d) in *.
    set (j := carry_j k) in *.
    set (Bv := Bw + 1 + j) in *.
    apply andb_prop in H. destruct H as [H Hrec].
    apply andb_prop in H. destruct H as [H Hd'].
    apply andb_prop in H. destruct H as [H Hd].
    apply andb_prop in H. destruct H as [Hk _].
    apply Z.leb_le in Hk, Hd, Hd'.
    assert (Hj : 0 <= j) by (unfold j, carry_j; apply Z.div_pos; lia).
    assert (HBw : 0 <= Bw) by (unfold Bw; destruct first; lia).
    set (w := add_v first k v).
    assert (Hw : w <= 2 ^ Bw).
    { unfold w, add_v, Bw. destruct first.
      - lia.
      - specialize (Hv eq_refl).
        set (m := Z.max B (k + 1)).
        assert (2 ^ B <= 2 ^ m) by (apply Z.pow_le_mono_r; lia).
        assert (2 ^ (k + 1) <= 2 ^ m) by (apply Z.pow_le_mono_r; lia).
        assert (M1 : 2 ^ (m + 1) = 2 * 2 ^ m).
        { rewrite Z.pow_add_r by lia. change (2 ^ 1) with 2. ring. }
        assert (K1 : 2 ^ (k + 1) = 2 * 2 ^ k).
        { rewrite Z.pow_add_r by lia. change (2 ^ 1) with 2. ring. }
        lia. }
    set (v' := carry_v k w).
    assert (Hv' : v' <= 2 ^ Bv).
    { unfold v', carry_v. fold j.
      assert (0 < 2 ^ j) by (apply Z.pow_pos_nonneg; lia).
      replace (2 ^ Bv) with (2 * 2 ^ Bw * 2 ^ j).
      2:{ unfold Bv. rewrite !Z.pow_add_r by lia. change (2 ^ 1) with 2. ring. }
      assert ((2 * w - 1) * 2 ^ j <= (2 * 2 ^ Bw - 1) * 2 ^ j)
        by (apply Z.mul_le_mono_nonneg_r; lia).
      lia. }
    assert (HBv : 1 <= Bv) by (unfold Bv; lia).
    assert (T : 2 <= 2 ^ Bv).
    { change 2 with (2 ^ 1) at 1. apply Z.pow_le_mono_r; lia. }
    assert (T' : 2 ^ (Bv + 2) <= 2 ^ d') by (apply Z.pow_le_mono_r; lia).
    rewrite (Z.pow_add_r 2 Bv 2) in T' by lia. change (2 ^ 2) with 4 in T'.
    rewrite !andb_true_iff. repeat split.
    + apply Z.leb_le. pose proof (Z.pow_le_mono_r 2 Bw d ltac:(lia) Hd). lia.
    + apply Z.ltb_lt. lia.
    + destruct (snd s).
      * apply IH with (B := Bv + 1); [exact Hrec | lia | intros _ | intros _];
          rewrite Z.pow_add_r by lia; change (2 ^ 1) with 2; lia.
      * apply IH with (B := Bv); [exact Hrec | lia | intros _; exact Hv' | intros _; exact Hv'].
      * apply IH with (B := Bv + 2); [exact Hrec | lia | intros _ | intros _];
          rewrite Z.pow_add_r by lia; change (2 ^ 2) with 4; lia.
Qed.

Definition sread_fits (M : Z) (l : list segment) : bool :=
  match l with
  | [] => sfits true M [] l
  | _ =>
    if bfits true M 0 l then true
    else forallb (fun s => 0 <=? seg_k s) l && sfits true M [] l
  end.

Lemma sread_fits_sound : forall M l,
  sread_fits M l = true -> read_fits true M 0 l = true.
Proof.
  intros M l H. unfold sread_fits in H. destruct l as [|s t].
  - rewrite sfits_sound in H by (intros ? []). exact H.
  - destruct (bfits true M 0 (s :: t)) eqn:B.
    + apply bfits_sound with (B := 0); [exact B | lia | discriminate | discriminate].
    + apply andb_prop in H. destruct H as [Hk H].
      rewrite sfits_sound in H; [exact H|].
      intros x Hx. rewrite forallb_forall in Hk. apply Z.leb_le, Hk, Hx.
Qed.

Fixpoint ssum (c len : Z) (l : list segment) (acc : sw) : sw :=
  match l with
  | [] => acc
  | s :: t =>
    ssum 1 (len - fst s) t
      (sadd (sshl (3 * len / 2) (sadd (spw (seg_k s + 2)) (sofZ (- c)))) acc)
  end.

Lemma ssum_spec : forall l c len acc,
  len = seg_len l -> sval (ssum c len l acc) = sval acc + seg_sum c l.
Proof.
  intros l. induction l as [|[d q] t IH]; intros c len acc H.
  - cbn [ssum seg_sum]. lia.
  - subst len. cbn [ssum]. rewrite IH.
    2:{ cbn [seg_len fst]. lia. }
    rewrite sval_add, sval_shl, sval_add, sval_pw, sval_ofZ.
    cbn [seg_sum]. unfold Z.sub. ring.
Qed.

Record sres : Type := SRes {
  rq : Z;
  ru : sw;
  rD : Z;
  re : sw
}.

Definition rdenote (o : sres) : read_result :=
  ReadResult (rq o) (sval (ru o)) (rD o) (sval (re o)).

Definition parse_fuel : nat := Z.to_nat 4000.

Definition sread (M : Z) (A : sw) (p : Z) : option sres :=
  match sparse_parse parse_fuel A 0 with
  | Some (l, u) =>
    let q := seg_len l in
    if sread_fits M l && (q <? p) && spos u && sltb u (spw (p - q))
    then Some (SRes q u (read_D M l) (sadd (sofZ (seg_eta l)) (ssum 3 q l [])))
    else None
  | None => None
  end.

Lemma sparse_parse_top : forall A r u,
  sparse_parse parse_fuel A 0 = Some (r, u) -> parse (sval A) = Some (r, sval u).
Proof. intros A r u H. exact (sparse_parse_spec _ _ _ _ _ H). Qed.

Record sstart : Type := SStart {
  sM : Z;
  sA : sw;
  sh : mark;
  sp : Z;
  saux : bool
}.

Definition sdenote (z : sstart) : reading_start :=
  Start (sM z) (sval (sA z)) (sh z) (sp z) (saux z).

Lemma sread_sound : forall z o,
  sread (sM z) (sA z) (sp z) = Some o -> read (sdenote z) = Some (rdenote o).
Proof.
  intros z o H. unfold sread in H. unfold read, sdenote. cbn [st_A st_M st_p].
  destruct (sparse_parse parse_fuel (sA z) 0) as [[l u]|] eqn:P; [|discriminate].
  apply sparse_parse_top in P. rewrite P.
  destruct (sread_fits (sM z) l && (seg_len l <? sp z) && spos u
            && sltb u (spw (sp z - seg_len l))) eqn:C; [|discriminate].
  injection H as <-.
  apply andb_prop in C. destruct C as [C C4].
  apply andb_prop in C. destruct C as [C C3].
  apply andb_prop in C. destruct C as [C1 C2].
  rewrite spos_spec in C3. rewrite sltb_spec, sval_pw in C4.
  rewrite (sread_fits_sound _ _ C1), C2, C3, C4. cbn [andb].
  unfold rdenote. cbn [rq ru rD re]. unfold read_e.
  rewrite sval_add, sval_ofZ, ssum_spec by reflexivity.
  reflexivity.
Qed.

Definition sret (d : Z) (v : sw) (a : Z) : option sstart :=
  let J := ret_J a in
  let n := ret_n d a in
  let M' := n + ret_beta a in
  let A' := sshl (J - 1) (sadd (spw (d + 1)) (sadd (sneg (shl1 1 v)) (sofZ 1))) in
  let t := sadd (sshl J (sadd (shl1 1 v) (sofZ (-1)))) (sofZ (2 - ret_beta a)) in
  if spos v && sleb v (spw d) && (1 <=? J) && sleb t (spw n) &&
     spos A' && sltb A' (spw (n - 1))
  then Some (SStart M' A' (if ret_beta a =? 1 then mark_S else mark_blank)
                    (M' - 1) false)
  else None.

Lemma sret_sound : forall d v a z',
  sret d v a = Some z' -> ret d (sval v) a = Some (sdenote z').
Proof.
  intros d v a z' H. unfold sret in H.
  set (A' := sshl (ret_J a - 1)
               (sadd (spw (d + 1)) (sadd (sneg (shl1 1 v)) (sofZ 1)))) in *.
  set (t := sadd (sshl (ret_J a) (sadd (shl1 1 v) (sofZ (-1))))
                 (sofZ (2 - ret_beta a))) in *.
  assert (EA : sval A' = st_A (ret_start d (sval v) a)).
  { unfold A', ret_start. cbn [st_A].
    rewrite sval_shl, !sval_add, sval_neg, sval_shl1, sval_pw, sval_ofZ.
    change (2 ^ Z.of_N 1) with 2.
    rewrite Z.mul_comm. f_equal. lia. }
  assert (ET : sval t = ret_t (sval v) a).
  { unfold t, ret_t.
    rewrite sval_add, sval_shl, sval_add, sval_shl1, !sval_ofZ.
    change (2 ^ Z.of_N 1) with 2.
    replace (2 * sval v + -1) with (2 * sval v - 1) by lia. lia. }
  unfold ret.
  destruct (spos v && sleb v (spw d) && (1 <=? ret_J a) && sleb t (spw (ret_n d a))
            && spos A' && sltb A' (spw (ret_n d a - 1))) eqn:C; [|discriminate].
  rewrite !spos_spec, !sleb_spec, sltb_spec, !sval_pw, ET, EA in C.
  rewrite C. injection H as <-. f_equal.
  unfold sdenote. cbn [sM sA sh sp saux]. rewrite EA. reflexivity.
Qed.

Fixpoint stop (l : sw) : Z :=
  match l with
  | [] => -1
  | (g, _) :: t => Z.of_N g + 1 + stop t
  end.

Lemma stop_nonneg : forall l, -1 <= stop l.
Proof.
  intros l. induction l as [|[g s] t IH]; cbn [stop]; lia.
Qed.

Lemma sterms_bound : forall l o,
  Forall (fun c => o <= snd c <= o + stop l) (sterms o l).
Proof.
  intros l. induction l as [|[g s] t IH]; intros o; cbn [sterms stop]; constructor.
  - cbn [snd]. pose proof (stop_nonneg t). lia.
  - apply Forall_impl with (2 := IH (o + Z.of_N g + 1)). intros c H. lia.
Qed.

Definition slog2 (y : sw) : Z :=
  if sleb (spw (stop y)) y then stop y else stop y - 1.

Lemma some_injective : forall (A : Type) (a b : A), Some a = Some b -> a = b.
Proof. intros A a b H. congruence. Qed.

Definition snext_raw (z : sstart) (o : sres) : option sstart :=
  let q := rq o in
  let u := ru o in
  let D := rD o in
  let e := re o in
  let l := sp z - q in
  match sh z with
  | mark_S =>
    sret D
      (sadd e (shl1 1 (sadd (sshl l (sofZ 3)) (sneg (sadd u (sofZ 1))))))
      (3 * (l + 1) + 1)
  | mark_H =>
    if sltb (spw (l - 1)) u
    then sret D (sadd e (shl1 1 (sadd (spw l) (sneg (sadd u (sofZ 1))))))
              (3 * l)
    else None
  | mark_blank =>
    let Y := sadd (spw (D - 1)) (sadd u (sneg (sshr 1 (sadd e (sofZ 1))))) in
    let f := slog2 Y in
    if spos Y && (0 <=? f) && sleb (spw f) Y && sltb Y (spw (f + 1))
       && sltb u (spw f) && ((f =? D - 2) || (f =? D - 1))
    then
      if seven e
      then Some (SStart D (sadd Y (sadd (sofZ 1) (sneg (spw f)))) mark_S f true)
      else
        if f =? D - 1
        then Some (SStart (D + 1) (sadd Y (sofZ 1)) mark_H D true)
        else sret (D + 1) (shl1 1 (sadd (spw D) (sneg (sadd Y (sofZ 1)))))
                  (3 * (D - 1) + 1)
    else None
  end.

Lemma snext_raw_sound : forall z o z',
  snext_raw z o = Some z' ->
  next_raw (sdenote z) (rdenote o) = Some (sdenote z').
Proof.
  intros z o z' H. unfold snext_raw in H.
  unfold next_raw, rdenote, sdenote.
  cbn [res_q res_u res_D res_e st_p st_h].
  fold (sdenote z').
  set (q := rq o) in *. set (u := ru o) in *.
  set (D := rD o) in *. set (e := re o) in *.
  set (l := sp z - q) in *.
  destruct (sh z).
  - set (Y := sadd (spw (D - 1))
                (sadd u (sneg (sshr 1 (sadd e (sofZ 1)))))) in *.
    set (f := slog2 Y) in *.
    assert (EY : sval Y = blank_Y D (sval u) (sval e)).
    { unfold Y, blank_Y.
      rewrite !sval_add, sval_neg, sval_shr, sval_add, sval_pw, sval_ofZ.
      change (2 ^ 1) with 2. lia. }
    destruct (spos Y && (0 <=? f) && sleb (spw f) Y && sltb Y (spw (f + 1))
              && sltb u (spw f) && ((f =? D - 2) || (f =? D - 1))) eqn:C;
      [|discriminate].
    apply andb_prop in C. destruct C as [C C6].
    apply andb_prop in C. destruct C as [C C5].
    apply andb_prop in C. destruct C as [C C4].
    apply andb_prop in C. destruct C as [C C3].
    apply andb_prop in C. destruct C as [C1 C2].
    rewrite spos_spec, EY in C1. rewrite sleb_spec, sval_pw, EY in C3.
    rewrite sltb_spec, sval_pw, EY in C4. rewrite sltb_spec, sval_pw in C5.
    apply Z.leb_le in C2, C3. apply Z.ltb_lt in C4.
    assert (F : Z.log2 (blank_Y D (sval u) (sval e)) = f).
    { apply Z.log2_unique; [exact C2|].
      rewrite <- Z.add_1_r. lia. }
    rewrite F, C1, C5, C6. cbn [andb]. rewrite seven_spec.
    destruct (seven e).
    + apply some_injective in H. subst z'. unfold sdenote. cbn [sM sA sh sp saux].
      rewrite !sval_add, sval_neg, sval_pw, sval_ofZ, EY.
      f_equal. f_equal. lia.
    + destruct (f =? D - 1).
      * apply some_injective in H. subst z'. unfold sdenote. cbn [sM sA sh sp saux].
        rewrite sval_add, sval_ofZ, EY. reflexivity.
      * apply sret_sound in H.
        rewrite sval_shl1, sval_add, sval_neg, sval_add, sval_pw, sval_ofZ, EY in H.
        change (2 ^ Z.of_N 1) with 2 in H.
        rewrite <- H. f_equal. lia.
  - apply sret_sound in H.
    rewrite sval_add, sval_shl1, sval_add, sval_neg, sval_add, sval_shl,
      !sval_ofZ in H.
    change (2 ^ Z.of_N 1) with 2 in H.
    rewrite <- H. f_equal. lia.
  - destruct (sltb (spw (l - 1)) u) eqn:C; [|discriminate].
    rewrite sltb_spec, sval_pw in C. rewrite C.
    apply sret_sound in H.
    rewrite sval_add, sval_shl1, sval_add, sval_neg, sval_add, sval_pw,
      sval_ofZ in H.
    change (2 ^ Z.of_N 1) with 2 in H.
    rewrite <- H. f_equal. lia.
Qed.

Definition sin_range (z : sstart) : bool :=
  spos (sA z) && sltb (sA z) (spw (sp z)).

Lemma sin_range_spec : forall z, sin_range z = start_in_range (sdenote z).
Proof.
  intros z. unfold sin_range, start_in_range, sdenote. cbn [st_A st_p].
  rewrite spos_spec, sltb_spec, sval_pw. reflexivity.
Qed.

Definition sstart_ok (z : sstart) : bool :=
  sin_range z &&
  ((sp z =? sM z - 2) || (sp z =? sM z - 1)) &&
  (if saux z
   then match sh z with mark_blank => false | _ => true end
   else (sp z =? sM z - 1) && match sh z with mark_H => false | _ => true end).

Lemma sstart_ok_spec : forall z, sstart_ok z = start_ok (sdenote z).
Proof.
  intros z. unfold sstart_ok, start_ok. rewrite sin_range_spec. reflexivity.
Qed.

Definition snormal (z : sstart) : sstart :=
  SStart (sM z) (snaf (sA z)) (sh z) (sp z) (saux z).

Lemma sdenote_normal : forall z, sdenote (snormal z) = sdenote z.
Proof.
  intros z. unfold sdenote, snormal. cbn [sM sA sh sp saux].
  rewrite sval_snaf. reflexivity.
Qed.

Definition snext (z : sstart) : option sstart :=
  if sstart_ok z then
    match sread (sM z) (sA z) (sp z) with
    | Some o =>
      match snext_raw z o with
      | Some z' =>
        let z'' := snormal z' in
        if sin_range z'' then Some z'' else None
      | None => None
      end
    | None => None
    end
  else None.

Lemma snext_sound : forall z z',
  snext z = Some z' -> next (sdenote z) = Some (sdenote z').
Proof.
  intros z z' H. unfold snext in H. unfold next.
  rewrite <- sstart_ok_spec.
  destruct (sstart_ok z); [|discriminate].
  destruct (sread (sM z) (sA z) (sp z)) as [o|] eqn:R; [|discriminate].
  apply sread_sound in R. rewrite R.
  destruct (snext_raw z o) as [y|] eqn:N; [|discriminate].
  apply snext_raw_sound in N. rewrite N.
  destruct (sin_range (snormal y)) eqn:G; [|discriminate].
  injection H as <-.
  rewrite sin_range_spec, sdenote_normal in G.
  rewrite G, sdenote_normal. reflexivity.
Qed.

Definition sK (z : sstart) : Z := 1 + slow (sA z).

Definition sL (z : sstart) : Z := sM z - sK z.

Definition sx (z : sstart) : sw :=
  if saux z then sA z else sshr (sK z - 1) (sA z).

Definition sr (z : sstart) : option Z :=
  match sparse_parse parse_fuel (sA z) 0 with
  | Some (l, _) =>
    Some (if saux z then seg_len l else seg_len l - sK z + 1)
  | None => None
  end.

Lemma sK_spec : forall z, 0 < sval (sA z) -> st_K (sdenote z) = sK z.
Proof.
  intros z H. unfold st_K, sK, sdenote. cbn [st_A].
  rewrite nu2_spec by exact H. reflexivity.
Qed.

Lemma sL_spec : forall z, 0 < sval (sA z) -> st_L (sdenote z) = sL z.
Proof.
  intros z H. unfold st_L, sL. rewrite sK_spec by exact H. reflexivity.
Qed.

Lemma sx_spec : forall z, 0 < sval (sA z) -> st_x (sdenote z) = sval (sx z).
Proof.
  intros z H. unfold st_x, sx. rewrite sK_spec by exact H.
  unfold sdenote. cbn [st_aux st_A].
  destruct (saux z); [reflexivity|]. rewrite sval_shr. reflexivity.
Qed.

Lemma sr_spec : forall z r, sr z = Some r -> st_r (sdenote z) = Some r.
Proof.
  intros z r H. unfold sr in H.
  destruct (sparse_parse parse_fuel (sA z) 0) as [[l u]|] eqn:P; [|discriminate].
  apply sparse_parse_top in P.
  assert (A : 0 < sval (sA z)).
  { destruct (sval (sA z)) as [|p|p]; [discriminate P | lia | discriminate P]. }
  unfold st_r, st_q. rewrite sK_spec by exact A.
  unfold sdenote. cbn [st_A st_aux]. rewrite P. cbn [option_map fst].
  exact H.
Qed.
