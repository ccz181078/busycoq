From BusyCoq Require Import BigUint FibBig BigCol.
From BusyCoq Require BigNtt.
From Coq Require Import ZArith Uint63 ZifyUint63 Lia Bool List.
Import ListNotations.

(** ** A product for numbers of any length *)
(* columns for short numbers, then Karatsuba, then transforms, then Karatsuba again above their limit *)
Local Open Scope uint63_scope.
(* half the words of w: cut a there, and shift by that much *)
Fixpoint cut w a := match w with
  | BigUintCons _ (BigUintCons _ w) => match a with BigUintNil => (BigUintNil, BigUintNil)
    | BigUintCons x a => let (l,h) := cut w a in (BigUintCons x l, h) end
  | _ => (BigUintNil, a) end.
Fixpoint shh w a := match w with BigUintCons _ (BigUintCons _ w) => BigUintCons 0 (shh w a) | _ => a end.
Fixpoint wlen a n := match a with BigUintNil => n | BigUintCons _ a => wlen a (n+1) end.
(* the smallest transform for n words, up to 2^23 (6 GB) *)
Fixpoint pick t k n a b := match t with O => None | S t => let s := BigNtt.si k in
  if n + n <=? s then BigNtt.ntm 1 k a b else if n <=? s then BigNtt.ntm 2 k a b else pick t (S k) n a b end.
Fixpoint mulf n a b := match n with O => product a b | S n =>
  let la := wlen a 0 in let lb := wlen b 0 in
  let '(a,b,la,lb) := if la <=? lb then (b,a,lb,la) else (a,b,la,lb) in
  if lb <=? 48 then mulk a b else let (a0,a1) := cut a a in
  if 2*lb <=? la then BigUint.add (mulf n a0 b) (shh a (mulf n a1 b)) else
  match if lb <=? 240 then None else pick (if la+lb <=? 8388608 then 12%nat else 0%nat) 2 (la+lb) a b with Some c => c
      | None =>
  let (b0,b1) := cut a b in let z0 := mulf n a0 b0 in let z2 := mulf n a1 b1 in
  let z1 := BigUint.sub (mulf n (BigUint.add a0 a1) (BigUint.add b0 b1)) (BigUint.add z0 z2) in
  BigUint.add z0 (shh a (BigUint.add z1 (shh a z2))) end end.

Local Open Scope Z_scope.
Lemma pick_ok a b n c : forall t k, pick t k n a b = Some c -> toZ c = toZ a * toZ b.
Proof.
  induction t as [|t IH]; intros k; cbn [pick]; [discriminate|]. repeat destruct (_ <=? _)%uint63; [apply
      BigNtt.ntm_ok..|apply IH].
Qed.
Definition wt w := toZ (shh w (BigUintCons 1 BigUintNil)).
Lemma shh_ok : forall w a, toZ (shh w a) = wt w * toZ a.
Proof.
  fix IH 1. intros [|x [|y w] ] a; [change (wt BigUintNil) with 1; cbn [shh]; ring|change (wt (BigUintCons x
      BigUintNil)) with 1;
    cbn [shh]; ring|].
  unfold wt. cbn [shh toZ]. rewrite IH. unfold wt. change (to_Z (0 land mask)%uint63) with 0. ring.
Qed.
Lemma cut_ok : forall w a, toZ a = toZ (fst (cut w a)) + wt w * toZ (snd (cut w a)).
Proof.
  fix IH 1. intros [|x [|y w] ] a; [change (wt BigUintNil) with 1; cbn [cut fst snd toZ]; ring|change (wt (BigUintCons x
    BigUintNil)) with 1; cbn [cut fst snd toZ]; ring|].
  destruct a as [|z a]; [cbn [cut fst snd toZ]; ring|]. cbn [cut]. rewrite (surjective_pairing (cut w a)). cbn [fst
      snd toZ].
  rewrite (IH w a). unfold wt. cbn [shh toZ]. change (to_Z (0 land mask)%uint63) with 0. ring.
Qed.
Lemma kara a b c d : 0 <= a -> 0 <= b -> 0 <= c -> 0 <= d -> Z.max 0 ((a+b)*(c+d) - (a*c+b*d)) = a*d + b*c.
Proof. intros. replace (_ - _) with (a*d+b*c) by ring. apply Z.max_r, Z.add_nonneg_nonneg; now apply
    Z.mul_nonneg_nonneg. Qed.
Lemma mulf_ok n : forall a b, toZ (mulf n a b) = toZ a * toZ b.
Proof.
  induction n as [|n IH]; intros a b; [apply product_ok|]. cbn [mulf]. generalize (wlen a 0) (wlen b 0). intros la lb.
  assert (G : exists a' b' la' lb', (if (la <=? lb)%uint63 then (b,a,lb,la) else (a,b,la,lb)) = (a',b',la',lb') /\
    toZ a * toZ b = toZ a' * toZ b') by (destruct (la <=? lb)%uint63; do 4 eexists; (split; [reflexivity|]); [apply
        Z.mul_comm|reflexivity]).
  destruct G as (a' & b' & la' & lb' & -> & ->). clear la lb a b. rename a' into a, b' into b.
  destruct (_ <=? 48)%uint63; [apply mulk_ok|].
  pose proof (cut_ok a a) as Ca. pose proof (cut_ok a b) as Cb. destruct (cut a a) as [a0 a1], (cut a b) as [b0 b1].
  cbn [fst snd] in *. destruct (_ <=? _)%uint63; cbv zeta.
  - rewrite BigUint.add_spec, shh_ok, !IH, Ca. ring.
  - match goal with |- context[match ?x with _ => _ end] => destruct x as [c|] eqn:E end.
    { destruct (_ <=? 240)%uint63; [discriminate|]. now apply pick_ok in E. }
    rewrite ?BigUint.add_spec, ?shh_ok, ?BigUint.add_spec, ?shh_ok, ?IH. rewrite BigUint.sub_spec, !BigUint.add_spec,
        !IH, !BigUint.add_spec, kara by apply toZ_ge0. rewrite Ca, Cb. ring.
Qed.
Definition mulb a b := trim (mulf 60 a b).
Lemma mulb_ok a b : toZ (mulb a b) = toZ a * toZ b.
Proof. unfold mulb. rewrite trim_ok. apply mulf_ok. Qed.
Global Strategy opaque [mulb].
Definition fmul x y := match x, y with Bp a, Bp b | Bn a, Bn b => Bp (mulb a b) | Bp a, Bn b | Bn a, Bp b => Bn (mulb
    a b)
  end.
Lemma fmul_ok x y : val (fmul x y) = val x * val y.
Proof. destruct x, y; cbn [fmul val]; rewrite mulb_ok; ring. Qed.
Print Assumptions fmul_ok.
