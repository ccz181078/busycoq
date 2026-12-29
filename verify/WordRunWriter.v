(** A letter describes either one word at exponent E or a run of pairs.
    Each pair has exponents E,E+2 and advances E by three.  The list of
    actual words exists only in the soundness proof. *)
From BusyCoq Require Import Individual62 WordRunBase WordRunCursor.
Require Import ZArith Lia List Bool.
Import ListNotations.
Close Scope sym_scope.
Open Scope Z_scope.

Inductive letter := L1 (g : Z) (r : bool) | LP (r : bool) (n : Z).

Inductive lok (S0 : Z) : Z -> list letter -> list Z -> Z -> Prop :=
| lok_nil E : lok S0 E [] [] E
| lok_1 E g r v ls ws E' :
    g = 1 \/ g = 2 \/ g = 3 -> item S0 g E r v -> lok S0 (E + g) ls ws E' ->
    lok S0 E (L1 g r :: ls) (v :: ws) E'
| lok_P0 E r ls ws E' : lok S0 E ls ws E' -> lok S0 E (LP r 0 :: ls) ws E'
| lok_PS E r n v1 v2 ls ws E' :
    0 <= n -> item S0 2 E r v1 -> item S0 1 (E + 2) r v2 ->
    lok S0 (E + 3) (LP r n :: ls) ws E' ->
    lok S0 E (LP r (Z.succ n) :: ls) (v1 :: v2 :: ws) E'.

Lemma lok_app S0 E ls ws E' ls2 ws2 E'' :
  lok S0 E ls ws E' -> lok S0 E' ls2 ws2 E'' -> lok S0 E (ls ++ ls2) (ws ++ ws2) E''.
Proof.
  induction 1; intro K; cbn [app].
  - exact K.
  - apply lok_1; auto.
  - apply lok_P0; auto.
  - apply lok_PS; auto.
Qed.

Lemma lok_le S0 E ls ws E' : lok S0 E ls ws E' -> E <= E'.
Proof. induction 1; lia. Qed.

Lemma lok_posz S0 E ls ws E' : lok S0 E ls ws E' -> posz ws.
Proof.
  induction 1.
  - apply posz_nil.
  - apply posz_cons; [apply H0|assumption].
  - assumption.
  - apply posz_cons; [apply H0|]. apply posz_cons; [apply H1|assumption].
Qed.

(* A decreasing error allowance after division by 2^E.  This lets all
   later writes use the same reference sum, without rounding it again. *)
Definition Tp (E : Z) : Z := (2 + E mod 2) * 2 ^ (E / 2).
Definition Inv (S0 S E : Z) (sp : bool) : Prop :=
  0 <= E /\ Z.abs (S - S0 * 2 ^ E) + 2 ^ 61 * Tp E <= 2 ^ (E + 100) /\ Z.odd S = sp.

Lemma Tp_step E g : 0 <= E -> g = 1 \/ g = 2 \/ g = 3 ->
  2 ^ (E / 2) <= 2 ^ g * Tp E - Tp (E + g).
Proof.
  intros HE Hg. unfold Tp. pose proof (Z.pow_pos_nonneg 2 (E / 2) ltac:(lia)) as P.
  assert (P' : 0 < 2 ^ (E / 2)) by (apply P, Z.div_pos; lia).
  assert (M : E mod 2 = 0 \/ E mod 2 = 1) by (pose proof (Z.mod_pos_bound E 2); lia).
  assert (D1 : (E + 1) / 2 = E / 2 + E mod 2 /\ (E + 1) mod 2 = 1 - E mod 2)
    by (Z.to_euclidean_division_equations; lia).
  assert (D2 : (E + 2) / 2 = E / 2 + 1 /\ (E + 2) mod 2 = E mod 2)
    by (Z.to_euclidean_division_equations; lia).
  assert (D3 : (E + 3) / 2 = E / 2 + 1 + E mod 2 /\ (E + 3) mod 2 = 1 - E mod 2)
    by (Z.to_euclidean_division_equations; lia).
  assert (DP : 0 <= E / 2) by (apply Z.div_pos; lia).
  destruct Hg as [-> | [-> | ->]];
    [destruct D1 as [-> ->]|destruct D2 as [-> ->]|destruct D3 as [-> ->]];
    destruct M as [-> | ->];
    rewrite ?Z.add_0_r, ?Z.pow_add_r by lia;
    change (2 ^ 1) with 2; change (2 ^ 2) with 4; change (2 ^ 3) with 8; lia.
Qed.

Lemma write S0 S E sp g k k' :
  Inv S0 S E sp -> g = 1 \/ g = 2 \/ g = 3 ->
  Z.abs k <= 2 ^ (E / 2 + 60) -> Z.abs k' <= 2 ^ (E / 2 + 60) ->
  1 <= (2 ^ g - 1) * S + k ->
  item S0 g E (xorb sp (Z.odd k)) ((2 ^ g - 1) * S + k) /\
  Inv S0 (2 ^ g * S + k') (E + g) (Z.odd k').
Proof.
  intros (HE & B & Od) Hg Hk Hk' V.
  assert (Hg1 : 1 <= g <= 3) by lia.
  assert (G : 2 <= 2 ^ g <= 8).
  { split; [change 2 with (2 ^ 1) at 1|change 8 with (2 ^ 3)]; apply Z.pow_le_mono_r; lia. }
  assert (DP : 0 <= E / 2) by (apply Z.div_pos; lia).
  assert (D2 : E / 2 + 60 <= E + 100) by (Z.to_euclidean_division_equations; lia).
  assert (TP : 0 <= Tp E).
  { unfold Tp. apply Z.mul_nonneg_nonneg; [|apply Z.pow_nonneg; lia].
    pose proof (Z.mod_pos_bound E 2). lia. }
  assert (EG : 2 ^ (E + g) = 2 ^ E * 2 ^ g) by (apply Z.pow_add_r; lia).
  set (de := S - S0 * 2 ^ E) in *.
  assert (EP : 2 ^ (E / 2 + 60) <= 2 ^ (E + 100)) by (apply Z.pow_le_mono_r; lia).
  assert (A100 : 2 ^ (E + 104) = 16 * 2 ^ (E + 100)).
  { change 16 with (2 ^ 4). rewrite <- Z.pow_add_r by lia. f_equal. lia. }
  split.
  - unfold item, lam. split; [exact V|]. split.
    + rewrite Z.odd_add, Z.odd_mul, Z.odd_sub, Od.
      assert (X : Z.odd (2 ^ g) = false).
      { destruct Hg as [-> | [-> | ->]]; reflexivity. }
      rewrite X. change (Z.odd 1) with true. destruct sp, (Z.odd k); reflexivity.
    + replace ((2 ^ g - 1) * S + k - (2 ^ g - 1) * S0 * 2 ^ E)
        with ((2 ^ g - 1) * de + k) by (unfold de; ring).
      eapply Z.le_trans; [apply Z.abs_triangle|].
      rewrite Z.abs_mul, (Z.abs_eq (2 ^ g - 1)) by lia.
      assert (M : (2 ^ g - 1) * Z.abs de <= 7 * 2 ^ (E + 100)).
      { apply Z.mul_le_mono_nonneg; [lia|lia|apply Z.abs_nonneg|].
        assert (0 <= 2 ^ 61 * Tp E) by (apply Z.mul_nonneg_nonneg; [apply Z.pow_nonneg; lia|exact TP]).
        lia. }
      lia.
  - split; [lia|]. split.
    + replace (2 ^ g * S + k' - S0 * 2 ^ (E + g)) with (2 ^ g * de + k')
        by (unfold de; rewrite EG; ring).
      pose proof (Tp_step E g HE Hg) as TS.
      assert (K61 : 2 ^ (E / 2 + 60) <= 2 ^ 61 * 2 ^ (E / 2)).
      { rewrite <- Z.pow_add_r by lia. apply Z.pow_le_mono_r; lia. }
      assert (A : Z.abs (2 ^ g * de + k') <= 2 ^ g * Z.abs de + Z.abs k').
      { eapply Z.le_trans; [apply Z.abs_triangle|].
        rewrite Z.abs_mul, (Z.abs_eq (2 ^ g)) by lia. lia. }
      assert (M : 2 ^ g * (Z.abs de + 2 ^ 61 * Tp E) <= 2 ^ g * 2 ^ (E + 100)).
      { apply Z.mul_le_mono_nonneg_l; lia. }
      assert (EG2 : 2 ^ (E + g + 100) = 2 ^ g * 2 ^ (E + 100)).
      { rewrite <- Z.pow_add_r by lia. f_equal. lia. }
      assert (M2 : 2 ^ 61 * 2 ^ (E / 2) <= 2 ^ 61 * (2 ^ g * Tp E - Tp (E + g))).
      { apply Z.mul_le_mono_nonneg_l; [apply Z.pow_nonneg; lia|exact TS]. }
      lia.
    + rewrite Z.odd_add, Z.odd_mul.
      assert (X : Z.odd (2 ^ g) = false).
      { destruct Hg as [-> | [-> | ->]]; reflexivity. }
      rewrite X. apply xorb_false_l.
Qed.

Definition bnd (m E : Z) : bool := Z.log2 m <? E / 2 + 49.

Lemma bnd_spec m E x : 0 <= E -> 1 <= m -> bnd m E = true -> Z.abs x <= 8 * m + 16 ->
  Z.abs x <= 2 ^ (E / 2 + 60).
Proof.
  intros HE Hm B Hx. apply Z.ltb_lt in B.
  assert (DP : 0 <= E / 2) by (apply Z.div_pos; lia).
  destruct (Z.log2_spec m) as [_ U]; [lia|].
  assert (M : m < 2 ^ (E / 2 + 49)).
  { eapply Z.lt_le_trans; [exact U|]. apply Z.pow_le_mono_r; lia. }
  assert (K : 2 ^ (E / 2 + 60) = 2 ^ (E / 2 + 49) * 2048).
  { change 2048 with (2 ^ 11). rewrite <- Z.pow_add_r by lia. f_equal. lia. }
  lia.
Qed.

Section Write.
Variable tm : TM.
Variable G : nat -> nat -> list nat -> Q * tape.
Hypothesis RL : rules tm G.
Variable S0 : Z.

Record wst := { wl : lv; wx : Z; wV : list Z; wE : Z; wsp : bool; wL : list letter }.

Definition winv (s : wst) : Prop :=
  lv_ok (wl s) /\ 1 <= wx s /\ posz (wV s) /\
  exists ws, lok S0 0 (rev (wL s)) ws (wE s) /\
    reached tm (zcfg G (h_ (wl s)) (wx s) (wV s ++ ws)) /\
    Inv S0 (sumz (wV s ++ ws)) (wE s) (wsp s).

Definition wstep (s : wst) : option wst :=
  let l := wl s in let x := wx s in let V := wV s in let E := wE s in
  let sp := wsp s in let L := wL s in
  let p := p_ l in let q := q_ l in let c := c_ l in let d := d_ l in
  if negb (2 <=? h_ l) then None else
  if p + 2 <=? x then
    if bnd (Z.max x d) E then
      Some (Build_wst (adv l) (x - p - 1) V (E + 1) (Z.odd (x - 1))
              (L1 1 (xorb sp (Z.odd (x - 1))) :: L))
    else None
  else if (2 <=? x) && (x <=? p) then
    if bnd d E then
      let n := (p - x) / 2 + 1 in
      let ra := xorb sp (Z.odd (p + x - 3)) in
      let r := Z.odd (p + q + 1) in
      let L' := if Bool.eqb ra r then LP r n :: L
                else LP r (n - 1) :: L1 1 r :: L1 2 ra :: L in
      Some (Build_wst l (x + 2 * n) V (E + 3 * n) (Z.odd (x + q)) L')
    else None
  else
  match V with
  | [] => None
  | a :: V' =>
    if negb (bnd (Z.max x (Z.max a d)) E) then None else
    if x =? p + 1 then
      let r1 := xorb sp (Z.odd d) in
      let sp1 := Z.odd (d - a) in
      let r2 := xorb sp1 (Z.odd (a + p + 2)) in
      Some (Build_wst (adv l) (a + 2) V' (E + 2) (Z.odd (a + p + 2))
              (L1 1 r2 :: L1 1 r1 :: L))
    else if negb (x =? 1) then None else
    if a + 2 <=? p then
      let r1 := xorb sp (Z.odd (p - 2 * a - 2)) in
      let sp1 := Z.odd (p - 2 * a - 1) in
      let r2 := xorb sp1 (Z.odd (q + 2)) in
      Some (Build_wst l 2 ((a + 1) :: V') (E + 3) (Z.odd (q + 2))
              (L1 1 r2 :: L1 2 r1 :: L))
    else if ((p + 2 <=? a) && (a <? 2 * p)) || ((2 * p + 3 <=? a) && (a <? p + c)) then
      let k := c - p - 2 * a - 6 in
      let r1 := xorb sp (Z.odd 0) in
      let sp1 := Z.odd 1 in
      let r2 := xorb sp1 (Z.odd k) in
      Some (Build_wst l 2 ((a + 1) :: V') (E + 3) (Z.odd k) (L1 2 r2 :: L1 1 r1 :: L))
    else if (d + 1 <=? a) && (a + 3 <=? 2 * d) then
      let r1 := xorb sp (Z.odd 0) in
      let sp1 := Z.odd 1 in
      let r2 := xorb sp1 (Z.odd (- p - 2)) in
      let sp2 := Z.odd (- p - 2) in
      let r3 := xorb sp2 (Z.odd (p - 4 * a - 13)) in
      let sp3 := Z.odd (p - 4 * a - 13) in
      let r4 := xorb sp3 (Z.odd (q + 4)) in
      Some (Build_wst l 4 ((a + 1) :: V') (E + 6) (Z.odd (q + 4))
              (L1 1 r4 :: L1 3 r3 :: L1 1 r2 :: L1 1 r1 :: L))
    else None
  end.

Lemma pair_step h x w E sp : 2 <= h -> posz w -> 2 <= x -> x <= zb h ->
  Inv S0 (sumz w) E sp -> bnd (zb (h + 2)) E = true ->
  exists v1 v2,
    item S0 2 E (xorb sp (Z.odd (zb h + x - 3))) v1 /\
    item S0 1 (E + 2) (Z.odd (zb h + zb (h - 1) + 1)) v2 /\
    Inv S0 (sumz (w ++ [v1; v2])) (E + 3) (Z.odd (x + zb (h - 1))) /\
    zcfg G h x w -[ tm ]->* zcfg G h (x + 2) (w ++ [v1; v2]).
Proof.
  intros Hh Hw H1 H2 I B.
  pose proof (sumz_pos w Hw) as SP. pose proof (zb_3 h Hh) as B3.
  pose proof (zb_nonneg (h - 1)) as Q0.
  assert (D : zb (h + 2) = zb h + zb (h - 1) + 2 + zb h + 2).
  { replace (h + 2) with (h + 1 + 1) by lia. rewrite (zb_SS (h + 1)) by lia.
    replace (h + 1 - 1) with h by lia. rewrite (zb_SS h) by lia. lia. }
  pose proof (Z_D tm G RL h x w Hh Hw H1 H2) as S. cbv zeta in S.
  set (w1 := 3 * sumz w + zb h + x - 3) in *.
  set (w2 := w1 + sumz w + x + zb (h - 1) + 2) in *.
  pose proof I as (HE & _).
  assert (BK : forall y, Z.abs y <= 8 * zb (h + 2) + 16 -> Z.abs y <= 2 ^ (E / 2 + 60)).
  { intros y Hy. apply (bnd_spec (zb (h + 2))); try assumption; lia. }
  destruct (write S0 (sumz w) E sp 2 (zb h + x - 3) (zb h + x - 3) I) as [I1 J1].
  { lia. } { apply BK; lia. } { apply BK; lia. } { change (2 ^ 2) with 4. lia. }
  assert (E1 : (2 ^ 2 - 1) * sumz w + (zb h + x - 3) = w1).
  { unfold w1. change (2 ^ 2) with 4. lia. }
  rewrite E1 in I1.
  assert (BK2 : forall y, Z.abs y <= 8 * zb (h + 2) + 16 -> Z.abs y <= 2 ^ ((E + 2) / 2 + 60)).
  { intros y Hy. eapply Z.le_trans; [apply BK, Hy|]. apply Z.pow_le_mono_r; [lia|].
    Z.to_euclidean_division_equations. lia. }
  destruct (write S0 _ (E + 2) _ 1 (x + zb (h - 1) + 2) (x + zb (h - 1) + 2) J1) as [I2 J2].
  { lia. } { apply BK2; lia. } { apply BK2; lia. }
  { change (2 ^ 2) with 4. change (2 ^ 1) with 2. lia. }
  assert (E2 : (2 ^ 1 - 1) * (2 ^ 2 * sumz w + (zb h + x - 3)) + (x + zb (h - 1) + 2) = w2).
  { unfold w2, w1. change (2 ^ 2) with 4. change (2 ^ 1) with 2. lia. }
  rewrite E2 in I2.
  assert (P : Z.odd (zb h + x - 3) = xorb (Z.odd (zb h + x - 3)) false) by now rewrite xorb_false_r.
  exists w1, w2. split; [exact I1|]. split.
  { replace (Z.odd (zb h + zb (h - 1) + 1))
      with (xorb (Z.odd (zb h + x - 3)) (Z.odd (x + zb (h - 1) + 2))); [exact I2|].
    rewrite <- Z.odd_add.
    replace (zb h + x - 3 + (x + zb (h - 1) + 2))
      with (zb h + zb (h - 1) + 1 + 2 * (x - 1)) by lia.
    apply Z.odd_add_mul_2. }
  split; [|exact S].
  replace (E + 3) with (E + 2 + 1) by lia.
  replace (sumz (w ++ [w1; w2]))
    with (2 ^ 1 * (2 ^ 2 * sumz w + (zb h + x - 3)) + (x + zb (h - 1) + 2)).
  2: { rewrite sumz_app. cbn [sumz fold_right]. unfold w2, w1.
       change (2 ^ 2) with 4. change (2 ^ 1) with 2. lia. }
  replace (Z.odd (x + zb (h - 1))) with (Z.odd (x + zb (h - 1) + 2)); [exact J2|].
  replace (x + zb (h - 1) + 2) with (x + zb (h - 1) + 2 * 1) by lia. apply Z.odd_add_mul_2.
Qed.

Lemma steady h : 2 <= h -> forall n x w E, posz w -> 2 <= x ->
  x + 2 * (Z.of_nat n - 1) <= zb h ->
  Inv S0 (sumz w) E (Z.odd (x + zb (h - 1))) -> bnd (zb (h + 2)) E = true ->
  exists ws,
    lok S0 E [LP (Z.odd (zb h + zb (h - 1) + 1)) (Z.of_nat n)] ws (E + 3 * Z.of_nat n) /\
    Inv S0 (sumz (w ++ ws)) (E + 3 * Z.of_nat n)
        (Z.odd (x + 2 * Z.of_nat n + zb (h - 1))) /\
    zcfg G h x w -[ tm ]->* zcfg G h (x + 2 * Z.of_nat n) (w ++ ws).
Proof.
  intro Hh. induction n as [|n IH]; intros x w E Hw H1 H2 I B.
  - exists (@nil Z). change (Z.of_nat 0) with 0. rewrite !Z.mul_0_r, !Z.add_0_r, app_nil_r.
    split; [apply lok_P0, lok_nil|]. split; [exact I|apply evstep_refl].
  - assert (L : x <= zb h) by lia.
    destruct (pair_step h x w E _ Hh Hw H1 L I B) as (v1 & v2 & I1 & I2 & J & S).
    assert (R : xorb (Z.odd (x + zb (h - 1))) (Z.odd (zb h + x - 3))
                = Z.odd (zb h + zb (h - 1) + 1)).
    { rewrite <- Z.odd_add.
      replace (x + zb (h - 1) + (zb h + x - 3))
        with (zb h + zb (h - 1) + 1 + 2 * (x - 2)) by lia.
      apply Z.odd_add_mul_2. }
    rewrite R in I1.
    assert (PW : posz (w ++ [v1; v2])).
    { apply posz_app; [exact Hw|]. apply posz_cons; [apply I1|].
      apply posz_cons; [apply I2|apply posz_nil]. }
    assert (PO : Z.odd (x + zb (h - 1)) = Z.odd (x + 2 + zb (h - 1))).
    { replace (x + 2 + zb (h - 1)) with (x + zb (h - 1) + 2 * 1) by lia.
      symmetry. apply Z.odd_add_mul_2. }
    rewrite PO in J.
    assert (B' : bnd (zb (h + 2)) (E + 3) = true).
    { apply Z.ltb_lt in B. apply Z.ltb_lt. eapply Z.lt_le_trans; [exact B|].
      destruct I as (HE & _). Z.to_euclidean_division_equations. lia. }
    destruct (IH (x + 2) (w ++ [v1; v2]) (E + 3) PW) as (ws & K1 & K2 & K3);
      [lia|lia|exact J|exact B'|].
    exists (v1 :: v2 :: ws). rewrite Nat2Z.inj_succ. split.
    + replace (E + 3 * Z.succ (Z.of_nat n)) with (E + 3 + 3 * Z.of_nat n) by lia.
      apply lok_PS; [lia|exact I1|exact I2|exact K1].
    + replace (E + 3 * Z.succ (Z.of_nat n)) with (E + 3 + 3 * Z.of_nat n) by lia.
      replace (x + 2 * Z.succ (Z.of_nat n)) with (x + 2 + 2 * Z.of_nat n) by lia.
      replace (w ++ v1 :: v2 :: ws) with ((w ++ [v1; v2]) ++ ws)
        by (rewrite <- app_assoc; reflexivity).
      split; [exact K2|]. eapply evstep_trans; eassumption.
Qed.

Lemma finish (s : wst) (l' : lv) (x' : Z) (V' : list Z) (E' : Z) (sp' : bool)
  (new : list letter) (ws us : list Z) :
  lv_ok l' -> 1 <= x' -> posz V' ->
  lok S0 0 (rev (wL s)) ws (wE s) ->
  lok S0 (wE s) (rev new) us E' ->
  reached tm (zcfg G (h_ l') x' (V' ++ ws ++ us)) ->
  Inv S0 (sumz (V' ++ ws ++ us)) E' sp' ->
  winv (Build_wst l' x' V' E' sp' (new ++ wL s)).
Proof.
  intros L X P K1 K2 R I. unfold winv. cbn [wl wx wV wE wsp wL].
  split; [exact L|]. split; [exact X|]. split; [exact P|]. exists (ws ++ us).
  split; [rewrite rev_app_distr; eapply lok_app; eassumption|]. split; assumption.
Qed.

Lemma wstep_ok s s' : winv s -> wstep s = Some s' -> winv s'.
Proof.
  destruct s as [l x V E sp L]. intros (LO & Hx & HV & ws & K & R & I).
  cbn [wl wx wV wE wsp wL] in *. pose proof LO as (Hh & P & Qq & Cc & D).
  unfold wstep. cbn [wl wx wV wE wsp wL].
  destruct (Z.leb_spec 2 (h_ l)) as [H2|H2]; cbn [negb]; [|discriminate].
  pose proof (lok_posz _ _ _ _ _ K) as Pws.
  assert (Pw : posz (V ++ ws)) by (apply posz_app; assumption).
  pose proof (sumz_pos _ Pw) as SP.
  pose proof (zb_3 (h_ l) H2) as B3. pose proof (zb_nonneg (h_ l - 1)) as Q0.
  assert (C1 : zb (h_ l + 1) = zb (h_ l) + zb (h_ l - 1) + 2) by (apply zb_SS; lia).
  assert (D1 : zb (h_ l + 2) = zb (h_ l + 1) + zb (h_ l) + 2).
  { replace (h_ l + 2) with (h_ l + 1 + 1) by lia. rewrite (zb_SS (h_ l + 1)) by lia.
    replace (h_ l + 1 - 1) with (h_ l) by lia. reflexivity. }
  pose proof I as (HE & _).
  pose proof (adv_ok l LO) as LA.
  set (S_ := sumz (V ++ ws)) in *.
  destruct (Z.leb_spec (p_ l + 2) x) as [C|C].
  - destruct (bnd (Z.max x (d_ l)) E) eqn:B; [|discriminate].
    intro Es. apply Some_inj in Es. subst s'.
    assert (BK : forall y, Z.abs y <= 8 * Z.max x (d_ l) + 16 -> Z.abs y <= 2 ^ (E / 2 + 60)).
    { intros y Hy. apply (bnd_spec (Z.max x (d_ l))); try assumption; lia. }
    destruct (write S0 S_ E sp 1 (x - 1) (x - 1) I) as [I1 J1];
      [lia|apply BK; lia|apply BK; lia|change (2 ^ 1) with 2; lia|].
    assert (E1 : (2 ^ 1 - 1) * S_ + (x - 1) = S_ + x - 1) by (change (2 ^ 1) with 2; lia).
    rewrite E1 in I1.
    apply (finish (Build_wst l x V E sp L) (adv l) _ V (E + 1) _
             [L1 1 (xorb sp (Z.odd (x - 1)))] ws [S_ + x - 1]); cbn [wL wE wl h_ adv].
    + exact LA.
    + lia.
    + exact HV.
    + exact K.
    + apply lok_1; [lia|exact I1|apply lok_nil].
    + rewrite app_assoc. eapply reached_step; [exact R|]. rewrite P.
      apply (Z_R tm G RL); [exact Hh|exact Pw|lia].
    + rewrite app_assoc, sumz_app. fold S_. cbn [sumz fold_right].
      replace (S_ + (S_ + x - 1 + 0)) with (2 ^ 1 * S_ + (x - 1)) by (change (2 ^ 1) with 2; lia).
      exact J1.
  - destruct ((2 <=? x) && (x <=? p_ l)) eqn:C2.
    + apply andb_prop in C2 as [C2 C3]. apply Z.leb_le in C2, C3.
      destruct (bnd (d_ l) E) eqn:B; [|discriminate].
      intro Es. apply Some_inj in Es. subst s'.
      set (n := (p_ l - x) / 2 + 1).
      assert (Hn : 1 <= n /\ x + 2 * (n - 1) <= p_ l).
      { unfold n. Z.to_euclidean_division_equations. lia. }
      rewrite D in B. rewrite P in C3.
      assert (R' : Z.odd (p_ l + q_ l + 1) = Z.odd (zb (h_ l) + zb (h_ l - 1) + 1))
        by (rewrite P, Qq; reflexivity).
      assert (X' : Z.odd (x + q_ l) = Z.odd (x + 2 * n + zb (h_ l - 1))).
      { rewrite Qq. replace (x + 2 * n + zb (h_ l - 1)) with (x + zb (h_ l - 1) + 2 * n) by lia.
        symmetry. apply Z.odd_add_mul_2. }
      destruct (Bool.eqb (xorb sp (Z.odd (p_ l + x - 3))) (Z.odd (p_ l + q_ l + 1))) eqn:EQ.
      * apply eqb_prop in EQ.
        assert (SPe : sp = Z.odd (x + zb (h_ l - 1))).
        { rewrite R', P in EQ.
          assert (A : sp = xorb (Z.odd (zb (h_ l) + zb (h_ l - 1) + 1))
                             (Z.odd (zb (h_ l) + x - 3))).
          { rewrite <- EQ. destruct sp, (Z.odd (zb (h_ l) + x - 3)); reflexivity. }
          rewrite A, <- Z.odd_add.
          replace (zb (h_ l) + zb (h_ l - 1) + 1 + (zb (h_ l) + x - 3))
            with (x + zb (h_ l - 1) + 2 * (zb (h_ l) - 1)) by lia.
          apply Z.odd_add_mul_2. }
        rewrite SPe in I.
        destruct (steady (h_ l) H2 (Z.to_nat n) x (V ++ ws) E Pw C2) as (us & U1 & U2 & U3);
          [rewrite Z2Nat.id by lia; rewrite <- P; lia|exact I|exact B|].
        rewrite Z2Nat.id in * by lia.
        apply (finish (Build_wst l x V E sp L) l _ V (E + 3 * n) _
                 [LP (Z.odd (p_ l + q_ l + 1)) n] ws us); cbn [wL wE wl].
        -- exact LO.
        -- lia.
        -- exact HV.
        -- exact K.
        -- cbn [rev app]. rewrite R'. exact U1.
        -- rewrite app_assoc. eapply reached_step; [exact R|exact U3].
        -- rewrite app_assoc, X'. exact U2.
      * apply eqb_false_iff in EQ.
        destruct (pair_step (h_ l) x (V ++ ws) E sp H2 Pw C2 C3 I B)
          as (v1 & v2 & I1 & I2 & J & S).
        assert (Ra : xorb sp (Z.odd (p_ l + x - 3)) = xorb sp (Z.odd (zb (h_ l) + x - 3)))
          by (rewrite P; reflexivity).
        assert (Pw2 : posz ((V ++ ws) ++ [v1; v2])).
        { apply posz_app; [exact Pw|]. apply posz_cons; [apply I1|].
          apply posz_cons; [apply I2|apply posz_nil]. }
        assert (PO : Z.odd (x + zb (h_ l - 1)) = Z.odd (x + 2 + zb (h_ l - 1))).
        { replace (x + 2 + zb (h_ l - 1)) with (x + zb (h_ l - 1) + 2 * 1) by lia.
          symmetry. apply Z.odd_add_mul_2. }
        rewrite PO in J.
        assert (B' : bnd (zb (h_ l + 2)) (E + 3) = true).
        { apply Z.ltb_lt in B. apply Z.ltb_lt. eapply Z.lt_le_trans; [exact B|].
          Z.to_euclidean_division_equations. lia. }
        destruct (steady (h_ l) H2 (Z.to_nat (n - 1)) (x + 2) _ (E + 3) Pw2)
          as (us & U1 & U2 & U3);
          [lia|rewrite Z2Nat.id by lia; rewrite <- P; lia|exact J|exact B'|].
        rewrite Z2Nat.id in * by lia.
        apply (finish (Build_wst l x V E sp L) l _ V (E + 3 * n) _
                 [LP (Z.odd (p_ l + q_ l + 1)) (n - 1); L1 1 (Z.odd (p_ l + q_ l + 1));
                  L1 2 (xorb sp (Z.odd (p_ l + x - 3)))] ws (v1 :: v2 :: us)); cbn [wL wE wl].
        -- exact LO.
        -- lia.
        -- exact HV.
        -- exact K.
        -- cbn [rev app]. rewrite Ra, R'.
           apply lok_1; [lia|exact I1|]. apply lok_1; [lia|exact I2|].
           replace (E + 2 + 1) with (E + 3) by lia.
           replace (E + 3 * n) with (E + 3 + 3 * (n - 1)) by lia. exact U1.
        -- rewrite app_assoc. eapply reached_step; [exact R|].
           replace ((V ++ ws) ++ v1 :: v2 :: us) with (((V ++ ws) ++ [v1; v2]) ++ us)
             by (rewrite <- app_assoc; reflexivity).
           replace (x + 2 * n) with (x + 2 + 2 * (n - 1)) by lia.
           eapply evstep_trans; [exact S|exact U3].
        -- rewrite app_assoc, X'.
           replace ((V ++ ws) ++ v1 :: v2 :: us) with (((V ++ ws) ++ [v1; v2]) ++ us)
             by (rewrite <- app_assoc; reflexivity).
           replace (E + 3 * n) with (E + 3 + 3 * (n - 1)) by lia.
           replace (x + 2 * n + zb (h_ l - 1)) with (x + 2 + 2 * (n - 1) + zb (h_ l - 1)) by lia.
           exact U2.
    + destruct V as [|a V']; [discriminate|].
      destruct (bnd (Z.max x (Z.max a (d_ l))) E) eqn:B; cbn [negb]; [|discriminate].
      inversion HV as [|? ? Ha HV']. subst.
      set (w := V' ++ ws).
      assert (Pw' : posz w) by (apply posz_app; assumption).
      pose proof (sumz_pos w Pw') as SPw.
      change ((a :: V') ++ ws) with (a :: w) in R, S_.
      assert (SA : S_ = a + sumz w) by reflexivity.
      assert (BK : forall y, Z.abs y <= 8 * Z.max x (Z.max a (d_ l)) + 16 ->
                             Z.abs y <= 2 ^ (E / 2 + 60)).
      { intros y Hy. apply (bnd_spec (Z.max x (Z.max a (d_ l)))); try assumption; lia. }
      assert (BK2 : forall g y, 0 <= g -> Z.abs y <= 8 * Z.max x (Z.max a (d_ l)) + 16 ->
                                Z.abs y <= 2 ^ ((E + g) / 2 + 60)).
      { intros g y Hg Hy. eapply Z.le_trans; [apply BK, Hy|]. apply Z.pow_le_mono_r; [lia|].
        Z.to_euclidean_division_equations. lia. }
      assert (PB : 0 <= p_ l <= d_ l /\ 0 <= q_ l <= d_ l /\ 0 <= c_ l <= d_ l)
        by (rewrite P, Qq, Cc, D; lia).
      destruct (Z.eqb_spec x (p_ l + 1)) as [C4|C4].
      * intro Es. apply Some_inj in Es. subst s'.
        destruct (write S0 S_ E sp 1 (d_ l) (d_ l - a) I) as [I1 J1];
          [lia|apply BK; lia|apply BK; lia|change (2 ^ 1) with 2; lia|].
        destruct (write S0 _ (E + 1) _ 1 (a + p_ l + 2) (a + p_ l + 2) J1) as [I2 J2];
          [lia|apply BK2; lia|apply BK2; lia|change (2 ^ 1) with 2; lia|].
        set (v1 := (2 ^ 1 - 1) * S_ + d_ l) in *.
        set (v2 := (2 ^ 1 - 1) * (2 ^ 1 * S_ + (d_ l - a)) + (a + p_ l + 2)) in *.
        apply (finish (Build_wst l x (a :: V') E sp L) (adv l) _ V' (E + 2) _
                 [L1 1 (xorb (Z.odd (d_ l - a)) (Z.odd (a + p_ l + 2)));
                  L1 1 (xorb sp (Z.odd (d_ l)))] ws [v1; v2]); cbn [wL wE wl h_ adv].
        -- exact LA.
        -- lia.
        -- exact HV'.
        -- exact K.
        -- cbn [rev app]. apply lok_1; [lia|exact I1|]. apply lok_1; [lia|exact I2|].
           replace (E + 1 + 1) with (E + 2) by lia. apply lok_nil.
        -- rewrite app_assoc. fold w. eapply reached_step; [exact R|]. rewrite C4, P.
           replace v1 with (sumz w + a + zb (h_ l + 2))
             by (unfold v1; change (2 ^ 1) with 2; lia).
           replace v2 with (2 * (sumz w + a) + zb (h_ l + 2) + zb (h_ l) + 2)
             by (unfold v2; change (2 ^ 1) with 2; lia).
           apply (Z_Z tm G RL); [exact H2|exact Pw'|exact Ha].
        -- rewrite app_assoc. fold w. replace (E + 2) with (E + 1 + 1) by lia.
           replace (sumz (w ++ [v1; v2]))
             with (2 ^ 1 * (2 ^ 1 * S_ + (d_ l - a)) + (a + p_ l + 2)); [exact J2|].
           rewrite sumz_app. cbn [sumz fold_right]. unfold v2, v1. change (2 ^ 1) with 2. lia.
      * destruct (Z.eqb_spec x 1) as [C5|C5]; cbn [negb]; [|discriminate].
        assert (Pa : posz ((a + 1) :: V')) by (apply posz_cons; [lia|exact HV']).
        rewrite C5 in R.
        destruct (Z.leb_spec (a + 2) (p_ l)) as [C6|C6].
        { intro Es. apply Some_inj in Es. subst s'.
          destruct (write S0 S_ E sp 2 (p_ l - 2 * a - 2) (p_ l - 2 * a - 1) I) as [I1 J1];
            [lia|apply BK; lia|apply BK; lia|change (2 ^ 2) with 4; lia|].
          destruct (write S0 _ (E + 2) _ 1 (q_ l + 2) (q_ l + 2) J1) as [I2 J2];
            [lia|apply BK2; lia|apply BK2; lia|change (2 ^ 2) with 4; change (2 ^ 1) with 2; lia|].
          set (v1 := (2 ^ 2 - 1) * S_ + (p_ l - 2 * a - 2)) in *.
          set (v2 := (2 ^ 1 - 1) * (2 ^ 2 * S_ + (p_ l - 2 * a - 1)) + (q_ l + 2)) in *.
          apply (finish (Build_wst l x (a :: V') E sp L) l _ ((a + 1) :: V') (E + 3) _
                   [L1 1 (xorb (Z.odd (p_ l - 2 * a - 1)) (Z.odd (q_ l + 2)));
                    L1 2 (xorb sp (Z.odd (p_ l - 2 * a - 2)))] ws [v1; v2]); cbn [wL wE wl].
          - exact LO.
          - lia.
          - exact Pa.
          - exact K.
          - cbn [rev app]. apply lok_1; [lia|exact I1|]. apply lok_1; [lia|exact I2|].
            replace (E + 2 + 1) with (E + 3) by lia. apply lok_nil.
          - change (((a + 1) :: V') ++ ws ++ [v1; v2]) with ((a + 1) :: V' ++ ws ++ [v1; v2]).
            rewrite (app_assoc V'). fold w. eapply reached_step; [exact R|].
            replace v1 with (3 * sumz w + zb (h_ l) + a - 2)
              by (unfold v1; change (2 ^ 2) with 4; lia).
            replace v2 with (3 * sumz w + zb (h_ l) + a - 2 + sumz w + a + zb (h_ l - 1) + 3)
              by (unfold v2; change (2 ^ 2) with 4; change (2 ^ 1) with 2; lia).
            apply (Z_X1 tm G RL); [exact H2|exact Pw'|exact Ha|lia].
          - change (((a + 1) :: V') ++ ws ++ [v1; v2]) with ((a + 1) :: V' ++ ws ++ [v1; v2]).
            rewrite (app_assoc V'). fold w. replace (E + 3) with (E + 2 + 1) by lia.
            replace (sumz ((a + 1) :: w ++ [v1; v2]))
              with (2 ^ 1 * (2 ^ 2 * S_ + (p_ l - 2 * a - 1)) + (q_ l + 2)); [exact J2|].
            change (sumz ((a + 1) :: w ++ [v1; v2])) with (a + 1 + sumz (w ++ [v1; v2])).
            rewrite sumz_app. cbn [sumz fold_right]. unfold v2, v1.
            change (2 ^ 2) with 4; change (2 ^ 1) with 2. lia. }
        destruct (((p_ l + 2 <=? a) && (a <? 2 * p_ l))
                  || ((2 * p_ l + 3 <=? a) && (a <? p_ l + c_ l))) eqn:C7.
        { intro Es. apply Some_inj in Es. subst s'.
          assert (C8 : (zb (h_ l) + 2 <= a /\ a < 2 * zb (h_ l)) \/
                       (2 * zb (h_ l) + 3 <= a /\ a < zb (h_ l) + zb (h_ l + 1))).
          { rewrite <- P, <- Cc. apply orb_prop in C7.
            destruct C7 as [C7|C7]; apply andb_prop in C7 as [A1 A2];
              apply Z.leb_le in A1; apply Z.ltb_lt in A2; [left|right]; lia. }
          destruct (write S0 S_ E sp 1 0 1 I) as [I1 J1];
            [lia|apply BK; lia|apply BK; lia|change (2 ^ 1) with 2; lia|].
          destruct (write S0 _ (E + 1) _ 2 (c_ l - p_ l - 2 * a - 6)
                      (c_ l - p_ l - 2 * a - 6) J1) as [I2 J2];
            [lia|apply BK2; lia|apply BK2; lia
            |change (2 ^ 2) with 4; change (2 ^ 1) with 2; lia|].
          set (v1 := (2 ^ 1 - 1) * S_ + 0) in *.
          set (v2 := (2 ^ 2 - 1) * (2 ^ 1 * S_ + 1) + (c_ l - p_ l - 2 * a - 6)) in *.
          apply (finish (Build_wst l x (a :: V') E sp L) l _ ((a + 1) :: V') (E + 3) _
                   [L1 2 (xorb (Z.odd 1) (Z.odd (c_ l - p_ l - 2 * a - 6)));
                    L1 1 (xorb sp (Z.odd 0))] ws [v1; v2]); cbn [wL wE wl].
          - exact LO.
          - lia.
          - exact Pa.
          - exact K.
          - cbn [rev app]. apply lok_1; [lia|exact I1|]. apply lok_1; [lia|exact I2|].
            replace (E + 1 + 2) with (E + 3) by lia. apply lok_nil.
          - change (((a + 1) :: V') ++ ws ++ [v1; v2]) with ((a + 1) :: V' ++ ws ++ [v1; v2]).
            rewrite (app_assoc V'). fold w. eapply reached_step; [exact R|].
            replace v1 with (sumz w + a) by (unfold v1; change (2 ^ 1) with 2; lia).
            replace v2 with (3 * (sumz w + a + sumz w) + zb (h_ l + 1) + (a - zb (h_ l)) - 3)
              by (unfold v2; change (2 ^ 2) with 4; change (2 ^ 1) with 2; lia).
            apply (Z_X2 tm G RL); assumption.
          - change (((a + 1) :: V') ++ ws ++ [v1; v2]) with ((a + 1) :: V' ++ ws ++ [v1; v2]).
            rewrite (app_assoc V'). fold w. replace (E + 3) with (E + 1 + 2) by lia.
            replace (sumz ((a + 1) :: w ++ [v1; v2]))
              with (2 ^ 2 * (2 ^ 1 * S_ + 1) + (c_ l - p_ l - 2 * a - 6)); [exact J2|].
            change (sumz ((a + 1) :: w ++ [v1; v2])) with (a + 1 + sumz (w ++ [v1; v2])).
            rewrite sumz_app. cbn [sumz fold_right]. unfold v2, v1.
            change (2 ^ 2) with 4; change (2 ^ 1) with 2. lia. }
        destruct ((d_ l + 1 <=? a) && (a + 3 <=? 2 * d_ l)) eqn:C9; [|discriminate].
        apply andb_prop in C9 as [A1 A2]. apply Z.leb_le in A1, A2.
        intro Es. apply Some_inj in Es. subst s'.
        assert (PD : p_ l + 3 <= d_ l) by (rewrite P, D; lia).
        destruct (write S0 S_ E sp 1 0 1 I) as [I1 J1];
          [lia|apply BK; lia|apply BK; lia|change (2 ^ 1) with 2; lia|].
        destruct (write S0 _ (E + 1) _ 1 (- p_ l - 2) (- p_ l - 2) J1) as [I2 J2];
          [lia|apply BK2; lia|apply BK2; lia|change (2 ^ 1) with 2; lia|].
        destruct (write S0 _ (E + 1 + 1) _ 3 (p_ l - 4 * a - 13) (p_ l - 4 * a - 13) J2)
          as [I3 J3];
          [lia|replace (E + 1 + 1) with (E + 2) by lia; apply BK2; lia
          |replace (E + 1 + 1) with (E + 2) by lia; apply BK2; lia
          |change (2 ^ 3) with 8; change (2 ^ 1) with 2; lia|].
        destruct (write S0 _ (E + 1 + 1 + 3) _ 1 (q_ l + 4) (q_ l + 4) J3) as [I4 J4];
          [lia|replace (E + 1 + 1 + 3) with (E + 5) by lia; apply BK2; lia
          |replace (E + 1 + 1 + 3) with (E + 5) by lia; apply BK2; lia
          |change (2 ^ 3) with 8; change (2 ^ 1) with 2; lia|].
        set (v1 := (2 ^ 1 - 1) * S_ + 0) in *.
        set (v2 := (2 ^ 1 - 1) * (2 ^ 1 * S_ + 1) + (- p_ l - 2)) in *.
        set (v3 := (2 ^ 3 - 1) * (2 ^ 1 * (2 ^ 1 * S_ + 1) + (- p_ l - 2))
                   + (p_ l - 4 * a - 13)) in *.
        set (v4 := (2 ^ 1 - 1) * (2 ^ 3 * (2 ^ 1 * (2 ^ 1 * S_ + 1) + (- p_ l - 2))
                                  + (p_ l - 4 * a - 13)) + (q_ l + 4)) in *.
        apply (finish (Build_wst l x (a :: V') E sp L) l _ ((a + 1) :: V') (E + 6) _
                 [L1 1 (xorb (Z.odd (p_ l - 4 * a - 13)) (Z.odd (q_ l + 4)));
                  L1 3 (xorb (Z.odd (- p_ l - 2)) (Z.odd (p_ l - 4 * a - 13)));
                  L1 1 (xorb (Z.odd 1) (Z.odd (- p_ l - 2)));
                  L1 1 (xorb sp (Z.odd 0))] ws [v1; v2; v3; v4]); cbn [wL wE wl].
        -- exact LO.
        -- lia.
        -- exact Pa.
        -- exact K.
        -- cbn [rev app]. apply lok_1; [lia|exact I1|]. apply lok_1; [lia|exact I2|].
           apply lok_1; [lia|exact I3|]. apply lok_1; [lia|exact I4|].
           replace (E + 1 + 1 + 3 + 1) with (E + 6) by lia. apply lok_nil.
        -- change (((a + 1) :: V') ++ ws ++ [v1; v2; v3; v4])
             with ((a + 1) :: V' ++ ws ++ [v1; v2; v3; v4]).
           rewrite (app_assoc V'). fold w. eapply reached_step; [exact R|].
           pose proof (Z_X3 tm G RL (h_ l) a w H2 Pw') as S. cbv zeta in S.
           assert (V1 : v1 = sumz w + a) by (unfold v1; change (2 ^ 1) with 2; lia).
           assert (V2 : v2 = 2 * (sumz w + a) - zb (h_ l) - 1)
             by (unfold v2; change (2 ^ 1) with 2; lia).
           assert (V3 : v3 = 7 * (2 * (sumz w + a) - zb (h_ l) - 1 + (sumz w + a) + sumz w)
                             + 3 * zb (h_ l + 2) + zb (h_ l)
                             + 3 * (a - zb (h_ l + 2) + 1) - 9).
           { unfold v3. change (2 ^ 3) with 8; change (2 ^ 1) with 2. lia. }
           assert (V4 : v4 = 7 * (2 * (sumz w + a) - zb (h_ l) - 1 + (sumz w + a) + sumz w)
                             + 3 * zb (h_ l + 2) + zb (h_ l)
                             + 3 * (a - zb (h_ l + 2) + 1) - 9
                             + (2 * (sumz w + a) - zb (h_ l) - 1) + (sumz w + a) + sumz w + a
                             + zb (h_ l - 1) + 5).
           { unfold v4. change (2 ^ 3) with 8; change (2 ^ 1) with 2. lia. }
           rewrite V4, V3, V2, V1. apply S; lia.
        -- change (((a + 1) :: V') ++ ws ++ [v1; v2; v3; v4])
             with ((a + 1) :: V' ++ ws ++ [v1; v2; v3; v4]).
           rewrite (app_assoc V'). fold w. replace (E + 6) with (E + 1 + 1 + 3 + 1) by lia.
           match type of J4 with Inv _ ?t _ _ =>
             replace (sumz ((a + 1) :: w ++ [v1; v2; v3; v4])) with t; [exact J4|]
           end.
           change (sumz ((a + 1) :: w ++ [v1; v2; v3; v4]))
             with (a + 1 + sumz (w ++ [v1; v2; v3; v4])).
           rewrite sumz_app. cbn [sumz fold_right]. unfold v4, v3, v2, v1.
           change (2 ^ 3) with 8; change (2 ^ 1) with 2. lia.
Qed.

Definition binv (ws : list Z) (l : lv) (x : Z) (V : list Z) : Prop :=
  lv_ok l /\ 1 <= x /\ posz V /\
  exists J, posz J /\ reached tm (zcfg G (h_ l) x (V ++ ws ++ J)).

Fixpoint brun (fuel : nat) (l : lv) (x : Z) (V : list Z) : option (Z * bool) :=
  match fuel with
  | O => None
  | S f =>
    let p := p_ l in let c := c_ l in let d := d_ l in
    if negb (2 <=? h_ l) then None else
    if p + 2 <=? x then brun f (adv l) (x - p - 1) V
    else if (2 <=? x) && (x <=? p) then brun f l (x + 2 * ((p - x) / 2 + 1)) V
    else if x =? p + 1 then
      match V with
      | [] => Some (h_ l, false)
      | a :: V' => brun f (adv l) (a + 2) V'
      end
    else if negb (x =? 1) then None else
    match V with
    | [] => Some (h_ l, true)
    | a :: V' =>
      if a + 2 <=? p then brun f l 2 ((a + 1) :: V')
      else if ((p + 2 <=? a) && (a <? 2 * p)) || ((2 * p + 3 <=? a) && (a <? p + c)) then
        brun f l 2 ((a + 1) :: V')
      else if (d + 1 <=? a) && (a + 3 <=? 2 * d) then brun f l 4 ((a + 1) :: V')
      else None
    end
  end.

Lemma brun_ok ws : posz ws -> forall fuel l x V h f, binv ws l x V ->
  brun fuel l x V = Some (h, f) -> 2 <= h /\ Cur tm G h f ws.
Proof.
  intro Pws. induction fuel as [|fuel IH]; [discriminate|].
  intros l x V h f (LO & Hx & HV & J & PJ & R). pose proof LO as (Hh & P & Qq & Cc & D).
  cbn [brun]. destruct (Z.leb_spec 2 (h_ l)) as [H2|H2]; cbn [negb]; [|discriminate].
  pose proof (adv_ok l LO) as LA.
  pose proof (zb_3 (h_ l) H2) as B3. pose proof (zb_nonneg (h_ l - 1)) as Q0.
  assert (C1 : zb (h_ l + 1) = zb (h_ l) + zb (h_ l - 1) + 2) by (apply zb_SS; lia).
  assert (D1 : zb (h_ l + 2) = zb (h_ l + 1) + zb (h_ l) + 2).
  { replace (h_ l + 2) with (h_ l + 1 + 1) by lia. rewrite (zb_SS (h_ l + 1)) by lia.
    replace (h_ l + 1 - 1) with (h_ l) by lia. reflexivity. }
  assert (Pt : posz (ws ++ J)) by (apply posz_app; assumption).
  assert (Pw : posz (V ++ ws ++ J)) by (apply posz_app; assumption).
  assert (Next : forall l' x' V' us, lv_ok l' -> 1 <= x' -> posz V' -> posz us ->
            zcfg G (h_ l) x (V ++ ws ++ J) -[ tm ]->* zcfg G (h_ l') x' (V' ++ ws ++ J ++ us) ->
            binv ws l' x' V').
  { intros l' x' V' us A1 A2 A3 A4 A5. split; [exact A1|]. split; [exact A2|].
    split; [exact A3|]. exists (J ++ us). split; [apply posz_app; assumption|].
    eapply reached_step; [exact R|exact A5]. }
  destruct (Z.leb_spec (p_ l + 2) x) as [C|C].
  - apply IH. pose proof (sumz_pos _ Pw) as SP.
    apply (Next (adv l) _ V [sumz (V ++ ws ++ J) + x - 1]); try assumption; [lia| |].
    { apply posz_cons; [lia|apply posz_nil]. }
    cbn [adv h_]. rewrite !app_assoc. rewrite <- !(app_assoc V). rewrite P.
    pose proof (Z_R tm G RL (h_ l) x (V ++ ws ++ J) Hh Pw ltac:(lia)) as S.
    rewrite <- !app_assoc in *. exact S.
  - destruct ((2 <=? x) && (x <=? p_ l)) eqn:C2.
    + apply andb_prop in C2 as [C2 C3]. apply Z.leb_le in C2, C3. apply IH.
      set (x' := x + 2 * ((p_ l - x) / 2 + 1)).
      destruct (D_star tm G RL (h_ l) H2 (Z.to_nat (zb (h_ l) + 1 - x)) x _ Pw C2)
        as (us & y & Pus & Ry & Oy & S); [lia|lia|].
      assert (Y : y = x').
      { assert (A : y - x' = 0 \/ y - x' = 1 \/ y - x' = -1).
        { unfold x'. rewrite P in *. Z.to_euclidean_division_equations. lia. }
        assert (O : Z.odd x' = Z.odd x) by (apply Z.odd_add_mul_2).
        destruct A as [A|[A|A]]; [lia| |].
        - assert (y = x' + 1) by lia. rewrite H, Z.odd_add, O in Oy.
          change (Z.odd 1) with true in Oy. destruct (Z.odd x); discriminate.
        - assert (y = x' + -1) by lia. rewrite H, Z.odd_add, O in Oy.
          change (Z.odd (-1)) with true in Oy. destruct (Z.odd x); discriminate. }
      rewrite Y in *. apply (Next l x' V us LO); try assumption; [lia|].
      rewrite <- !app_assoc in *. exact S.
    + destruct (Z.eqb_spec x (p_ l + 1)) as [C4|C4].
      { destruct V as [|a V'].
        - intro E. apply Some_inj in E. inversion E. subst h f. split; [exact H2|].
          exists J. split; [exact PJ|]. cbn [app] in R. rewrite C4, P in R. exact R.
        - inversion HV as [|? ? Ha HV']. subst. apply IH.
          assert (Pw' : posz (V' ++ ws ++ J)) by (apply posz_app; assumption).
          pose proof (sumz_pos _ Pw') as SP.
          pose proof (Z_Z tm G RL (h_ l) a _ H2 Pw' Ha) as S. cbv zeta in S.
          set (w1 := sumz (V' ++ ws ++ J) + a + zb (h_ l + 2)) in *.
          set (w2 := 2 * (sumz (V' ++ ws ++ J) + a) + zb (h_ l + 2) + zb (h_ l) + 2) in *.
          apply (Next (adv l) _ V' [w1; w2]); try assumption; [lia| |].
          { repeat apply posz_cons; try apply posz_nil; unfold w2, w1; lia. }
          cbn [adv h_]. change ((a :: V') ++ ws ++ J) with (a :: V' ++ ws ++ J).
          rewrite P. rewrite <- !app_assoc in *. exact S. }
      destruct (Z.eqb_spec x 1) as [C5|C5]; cbn [negb]; [|discriminate].
      destruct V as [|a V'].
      * intro E. apply Some_inj in E. inversion E. subst h f. split; [exact H2|].
        exists J. split; [exact PJ|]. cbn [app] in R. rewrite C5 in R. exact R.
      * inversion HV as [|? ? Ha HV']. subst.
        assert (Pw' : posz (V' ++ ws ++ J)) by (apply posz_app; assumption).
        pose proof (sumz_pos _ Pw') as SP.
        assert (Pa : posz ((a + 1) :: V')) by (apply posz_cons; [lia|exact HV']).
        assert (Go : forall x' us, 1 <= x' -> posz us ->
          zcfg G (h_ l) 1 (a :: V' ++ ws ++ J)
          -[ tm ]->* zcfg G (h_ l) x' ((a + 1) :: (V' ++ ws ++ J) ++ us) ->
          binv ws l x' ((a + 1) :: V')).
        { intros x' us A1 A2 A3. apply (Next l x' ((a + 1) :: V') us LO A1 Pa A2).
          change ((a :: V') ++ ws ++ J) with (a :: V' ++ ws ++ J).
          change (((a + 1) :: V') ++ ws ++ J ++ us) with ((a + 1) :: V' ++ ws ++ J ++ us).
          rewrite <- !app_assoc in A3. exact A3. }
        destruct (Z.leb_spec (a + 2) (p_ l)) as [C6|C6].
        { apply IH.
          pose proof (Z_X1 tm G RL (h_ l) a _ H2 Pw' Ha ltac:(lia)) as S. cbv zeta in S.
          eapply Go; [| |exact S]; [lia|].
          repeat apply posz_cons; try apply posz_nil; lia. }
        destruct (((p_ l + 2 <=? a) && (a <? 2 * p_ l))
                  || ((2 * p_ l + 3 <=? a) && (a <? p_ l + c_ l))) eqn:C7.
        { apply IH.
          assert (C8 : (zb (h_ l) + 2 <= a /\ a < 2 * zb (h_ l)) \/
                       (2 * zb (h_ l) + 3 <= a /\ a < zb (h_ l) + zb (h_ l + 1))).
          { rewrite <- P, <- Cc. apply orb_prop in C7.
            destruct C7 as [C7|C7]; apply andb_prop in C7 as [A1 A2];
              apply Z.leb_le in A1; apply Z.ltb_lt in A2; [left|right]; lia. }
          pose proof (Z_X2 tm G RL (h_ l) a _ H2 Pw' C8) as S. cbv zeta in S.
          eapply Go; [| |exact S]; [lia|].
          repeat apply posz_cons; try apply posz_nil; destruct C8; lia. }
        destruct ((d_ l + 1 <=? a) && (a + 3 <=? 2 * d_ l)) eqn:C9; [|discriminate].
        apply andb_prop in C9 as [A1 A2]. apply Z.leb_le in A1, A2. apply IH.
        rewrite D in A1, A2.
        pose proof (Z_X3 tm G RL (h_ l) a _ H2 Pw' A1 A2) as S. cbv zeta in S.
        eapply Go; [| |exact S]; [lia|].
        repeat apply posz_cons; try apply posz_nil; lia.
Qed.

End Write.
