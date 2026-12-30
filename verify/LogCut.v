From BusyCoq Require Import BigUint FibBig BigMul LogSer LogTree LogSum LogTwo.
From Coq Require Import Reals Lra Lia ZArith Uint63 Bool List.
Local Open Scope Z_scope.
Notation num := (BigUint*Z)%type.

(** ** The logarithm in pieces *)
(* long numbers as shallow trees, to store them *)
Inductive st := I0 | I1 (a:int) (r:st) | L8 (a b c d e f g h : int) | J (l r:st).
Fixpoint rst n a : st * BigUint := match n with
  | O => match a with
    | BigUintCons a (BigUintCons b (BigUintCons c (BigUintCons d (BigUintCons e (BigUintCons f (BigUintCons g
        (BigUintCons h r))))))) =>
      (L8 a b c d e f g h, r)
    | BigUintNil => (I0, a) | BigUintCons x r => (I1 x I0, r) end
  | S n => match a with BigUintNil => (I0, a) | _ => let (l,a) := rst n a in let (r,a) := rst n a in (J l r, a) end end.
Fixpoint wst t r := match t with
  | I0 => r | I1 a t => BigUintCons a (wst t r) | J a b => wst a (wst b r)
  | L8 a b c d e f g h => BigUintCons a (BigUintCons b (BigUintCons c (BigUintCons d (BigUintCons e (BigUintCons f
      (BigUintCons g
      (BigUintCons h r))))))) end.
Definition un t := wst t BigUintNil.
Definition pk a : option st := match rst 24 a with (t, BigUintNil) => Some t | _ => None end.
Lemma rst_ok n : forall a, let (t,r) := rst n a in wst t r = a.
Proof.
  induction n as [|n IH]; intro a.
  - do 8 (destruct a as [|? a]; [reflexivity|]). reflexivity.
  - destruct a as [|x a]; [reflexivity|]. cbn [rst]. set (a0 := BigUintCons x a). clearbody a0. pose proof (IH a0) as H.
    destruct (rst n a0) as [l b]. pose proof (IH b) as H'. destruct (rst n b) as [r d]. cbn [wst]. now rewrite H'.
Qed.
Lemma pk_ok a t : pk a = Some t -> un t = a.
Proof.
  unfold pk, un. pose proof (rst_ok 24 a) as H. destruct (rst 24 a) as [t' [|]]; [|discriminate]. intro E. now
      injection E as <-.
Qed.
Definition pk2 (f:num) := match pk (fst f) with Some t => Some (t, snd f) | None => None end.
Definition un2 (f:st*Z) : num := (un (fst f), snd f).
Lemma pk2_ok f t : pk2 f = Some t -> un2 t = f.
Proof.
  unfold pk2, un2. destruct f as [m e]. cbn [fst snd]. destruct (pk m) as [t'|] eqn:E; [|discriminate]. intro H.
      injection H as <-.
  cbn [fst snd]. now rewrite (pk_ok _ _ E).
Qed.

(* a series to V words with c 2^H terms; its terms from i c 2^h on, for the next c 2^h *)
Section Cut.
Variables (V : Z) (c : nat) (g : Z) (p q : int*int).
Notation W := (Uint63.of_Z (V+3)).
Notation W1 := (Uint63.of_Z (V+2)).
Definition part h i := let '(l,_,_,o) := lev W W1 p q c h in let (b,t) := node W W1 p q c l (i*o) in (pk2 b, pk2 t).
Definition pwr h := let '(_,P,Q,_) := lev W W1 p q c h in (pk2 P, pk2 Q).
(* four parts and the powers for one *)
Definition last h (x0 x1 x2 x3 : (st*Z)*(st*Z)) (P Q : st*Z) (s:st) := let u x := (un2 (fst x), un2 (snd x)) in
  let P := un2 P in let Q := un2 Q in let P1 := nm W W1 P P in let Q1 := nm W W1 Q Q in
  let y0 := join W W1 P Q (u x0) (u x1) in let y1 := join W W1 P Q (u x2) (u x3) in
  fin V (S (S h)) c g p q (join W W1 P1 Q1 y0 y1) (nm W W1 Q1 Q1) (un s).
Hypothesis Hc : pok p && pok q && (0 <? cval q) && (Z.of_nat c * 2^(Z.of_nat 26) <=? 2^50) = true.
Lemma parts_ok h x0 x1 x2 x3 P Q s y : (h <= 24)%nat -> part h 0 = (Some (fst x0), Some (snd x0)) -> part h 1 = (Some
    (fst x1), Some (snd x1)) ->
  part h 2 = (Some (fst x2), Some (snd x2)) -> part h 3 = (Some (fst x3), Some (snd x3)) -> pwr h = (Some P, Some Q) ->
  last h x0 x1 x2 x3 P Q s = true -> (0 < y)%R -> (y*y = IZR (cval p) / IZR (cval q))%R -> Est V (un s) y.
Proof.
  intros Hh E0 E1 E2 E3 EP L Hy Y. rewrite !andb_true_iff in Hc. destruct Hc as (((Hp&Hq)&Q0)&Hn). apply Z.ltb_lt in
      Q0. apply Z.leb_le in Hn.
  pose proof (lev_ok W W1 p q c Hp Hq Q0 h) as T. unfold part, pwr in *. destruct (lev W W1 p q c h) as [ [ [l P0]
      Q0'] o].
  destruct T as (Eo & [IP IQ] & T). assert (N : 4 * o <= 2^50).
  { rewrite Eo, Nat2Z.inj_mul, Nat2Z.inj_pow. eapply Z.le_trans; [|exact Hn].
    replace (4 * (Z.of_nat c * Z.of_nat 2 ^ Z.of_nat h)) with (Z.of_nat c * 2^(Z.of_nat h + 2)) by (change (Z.of_nat
        2) with 2; rewrite (Z.pow_add_r 2 _ 2) by lia; ring).
    apply Z.mul_le_mono_nonneg_l; [lia|]. apply Z.pow_le_mono_r; lia. }
  assert (U : forall i x, 0 <= i <= 3 -> (let (b,t) := node W W1 p q c l (i*o) in (pk2 b, pk2 t)) = (Some (fst x),
      Some (snd x)) ->
    Nd W1 p q c h (i*o) (un2 (fst x), un2 (snd x))).
  { intros i x Hi E. specialize (T (i*o) ltac:(nia) ltac:(rewrite <-Eo; nia)). destruct (node W W1 p q c l (i*o)) as
      [b t].
    injection E as Eb Et. now rewrite (pk2_ok _ _ Eb), (pk2_ok _ _ Et). }
  apply U in E0, E1, E2, E3; try lia. injection EP as Ep Eq. unfold last in L. cbv zeta in L. rewrite (pk2_ok _ _ Ep),
      (pk2_ok _ _ Eq) in L.
  assert (I0 : Pw W1 p q c h P0 Q0') by now split. pose proof (Pw_S W W1 p q c Hp Hq _ _ _ I0) as I1. pose proof (Pw_S
      W W1 p q c Hp Hq _ _ _ I1) as I2.
  assert (Eo2 : Z.of_nat (c*2^S h) = 2 * o) by (rewrite Eo; cbn [Nat.pow]; lia).
  pose proof (join_ok W W1 p q c Hp Hq Q0 h _ _ _ _ _ I0 E0 ltac:(rewrite <-Eo; replace (0*o+o) with (1*o) by ring;
      exact E1)) as Y0.
  pose proof (join_ok W W1 p q c Hp Hq Q0 h _ _ _ _ _ I0 E2 ltac:(rewrite <-Eo; replace (2*o+o) with (3*o) by ring;
      exact E3)) as Y1.
  pose proof (join_ok W W1 p q c Hp Hq Q0 (S h) _ _ _ _ _ I1 Y0 ltac:(cbn beta; rewrite Eo2; replace (0*o+2*o) with
      (2*o) by ring; exact Y1)) as Y2.
  exact (fin_ok V (S (S h)) c g p q _ _ (un s) y (proj2 I2) Y2 L Hy Y).
Qed.
End Cut.
Print Assumptions parts_ok.
