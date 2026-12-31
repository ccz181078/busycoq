From BusyCoq Require Import BigUint FibBig.
From Coq Require Import ZArith Uint63 ZifyUint63 Lia Bool List.
Import ListNotations.

(** ** Short products, column by column, on digits of 27 bits *)
Local Open Scope uint63_scope.
Fixpoint dg (a:BigUint) := match a with BigUintNil => [] | BigUintCons x a => (x land hmask) :: ((x land mask) >>
    hwB') :: dg a end.
Fixpoint undg (l:list int) := match l with [] => BigUintNil | [x] => BigUintCons x BigUintNil | x::y::l => BigUintCons
  (x + (y << hwB')) (undg l) end.
Fixpoint ip (x y:list int) s := match x, y with a::x, b::y => ip x y (s + a*b) | _, _ => s end.
(* the columns after the last digit of b; r holds the digits of b, last one first *)
Fixpoint col2 a r c := match a with [] => [c land hmask; c >> hwB'] | _::a' => let s := ip r a c in
  (s land hmask) :: col2 a' r (s >> hwB') end.
Fixpoint col1 a b r c := match b with [] => col2 (tl a) r c | d::b => let r := d::r in let s := ip r a c in
  (s land hmask) :: col1 a b r (s >> hwB') end.
(* b has at most 128 words *)
Definition mulk a b := let d := dg b in if Nat.leb (length d) 256 then undg (col1 (dg a) d [] 0) else product a b.

Local Open Scope Z_scope.
Notation X := (2^27).
Fixpoint dv l := match l with [] => 0 | x::l => to_Z x + X * dv l end.
Fixpoint cross r a := match r with [] => 0 | x::r => to_Z x * dv a + cross r (tl a) end.
Fixpoint ipz r a := match r, a with x::r, y::a => to_Z x * to_Z y + ipz r a | _, _ => 0 end.
Notation sm := (Forall (fun x => to_Z x < X)).
Lemma cross_nil r : cross r [] = 0.
Proof. induction r as [|x r IH]; [reflexivity|]. cbn [cross tl dv]. lia. Qed.
Lemma cross_ip : forall r a, cross r a = ipz r a + X * cross r (tl a).
Proof.
  induction r as [|x r IH]; intros [|y a]; cbn [cross ipz tl dv]; rewrite ?cross_nil; try lia. rewrite IH. cbn [tl].
      ring.
Qed.
Lemma ip_ok : forall r a s, sm r -> sm a -> to_Z s + Z.of_nat (length r) * (X*X) < 2^63 -> to_Z (ip r a s) = to_Z s +
    ipz r a.
Proof.
  induction r as [|x r IH]; intros [|y a] s R A H; cbn [ip ipz]; try lia. inversion_clear R. inversion_clear A.
  cbn [length] in H. pose proof (to_Z_bounded x). pose proof (to_Z_bounded y). pose proof (to_Z_bounded s).
  assert (M : 0 <= to_Z x * to_Z y <= (X-1)*(X-1)) by (split; [apply Z.mul_nonneg_nonneg; lia|apply
      Z.mul_le_mono_nonneg; lia]).
  assert (E : to_Z (s + x*y)%uint63 = to_Z s + to_Z x * to_Z y) by (rewrite Uint63.add_spec, Uint63.mul_spec,
    (Z.mod_small (_*_)), Z.mod_small; change wB with (2^63); lia).
  rewrite IH, E by (try assumption; rewrite ?E; lia). lia.
Qed.
Lemma ipz_bd : forall r a, sm r -> sm a -> 0 <= ipz r a <= Z.of_nat (length r) * (X*X).
Proof.
  induction r as [|x r IH]; intros [|y a] R A; cbn [ipz length]; try lia. inversion_clear R. inversion_clear A.
  pose proof (to_Z_bounded x). pose proof (to_Z_bounded y). specialize (IH a ltac:(assumption) ltac:(assumption)).
  assert (0 <= to_Z x * to_Z y <= X*X) by (split; [apply Z.mul_nonneg_nonneg; lia|apply Z.mul_le_mono_nonneg; lia]).
      lia.
Qed.
Lemma spl s : to_Z (s land hmask)%uint63 + X * to_Z (s >> hwB')%uint63 = to_Z s /\ to_Z (s land hmask)%uint63 < X.
Proof.
  rewrite hmask_spec, lsr_spec. change (to_Z hwB') with 27. pose proof (Z.div_mod (to_Z s) X ltac:(lia)).
  pose proof (Z.mod_pos_bound (to_Z s) X ltac:(lia)). lia.
Qed.
Lemma sm_tl a : sm a -> sm (tl a). Proof. intros [|]; [constructor|assumption]. Qed.
Lemma step r a c : sm r -> sm a -> (length r <= 256)%nat -> to_Z c < 2^36 -> let s := ip r a c in
  to_Z s = to_Z c + ipz r a /\ to_Z (s >> hwB')%uint63 < 2^36.
Proof.
  intros R A L C s. assert (L' : Z.of_nat (length r) <= 256) by lia. assert (E : to_Z s = to_Z c + ipz r a) by (apply
      ip_ok; try assumption; lia). split; [exact E|].
  pose proof (ipz_bd r a R A). clearbody s. rewrite lsr_spec. change (2^to_Z hwB') with X. apply Z.div_lt_upper_bound;
      [lia|]. lia.
Qed.
Lemma col2_ok r : sm r -> (length r <= 256)%nat -> forall a c, sm a -> to_Z c < 2^36 ->
  sm (col2 a r c) /\ dv (col2 a r c) = to_Z c + cross r a.
Proof.
  intros R L. induction a as [|x a IH]; intros c A C.
  - cbn [col2 dv]. rewrite cross_nil. destruct (spl c) as [E B]. split; [repeat constructor; [exact B|]|lia].
    rewrite lsr_spec. apply Z.div_lt_upper_bound; change (2^to_Z hwB') with X; lia.
  - cbn [col2 dv]. destruct (step r (x::a) c R A L C) as [E B]. set (s := ip r (x::a) c) in *. destruct (spl s) as [E'
      B'].
    destruct (IH (s >> hwB')%uint63 (sm_tl _ A) B) as [I1 I2]. split; [now constructor|]. rewrite I2, (cross_ip r
        (x::a)). cbn [tl]. lia.
Qed.
Lemma col1_ok a : sm a -> forall b r c, sm r -> sm b -> (length r + length b <= 256)%nat -> to_Z c < 2^36 ->
  sm (col1 a b r c) /\ dv (col1 a b r c) = to_Z c + dv a * dv b + cross r (tl a).
Proof.
  intro A. induction b as [|d b IH]; intros r c R B L C; cbn [length] in L.
  - cbn [col1 dv]. destruct (col2_ok r R ltac:(lia) (tl a) c (sm_tl _ A) C) as [I1 I2]. split; [exact I1|]. rewrite
      I2. ring.
  - cbn [col1 dv]. cbv zeta. inversion_clear B. assert (R' : sm (d::r)) by now constructor.
    destruct (step (d::r) a c R' A ltac:(cbn [length]; lia) C) as [E D]. set (s := ip (d::r) a c) in *. destruct (spl
        s) as [E' B'].
    destruct (IH (d::r) (s >> hwB')%uint63 R' ltac:(assumption) ltac:(cbn [length]; lia) D) as [I1 I2].
    split; [now constructor|]. rewrite I2. pose proof (cross_ip (d::r) a) as K. cbn [cross] in K |- *. lia.
Qed.
Lemma dg_ok a : sm (dg a) /\ dv (dg a) = toZ a.
Proof.
  induction a as [|x a [IH1 IH2] ]; [split; [constructor|reflexivity]|]. cbn [dg dv toZ]. rewrite IH2.
  pose proof (mask_spec x) as M. pose proof (Z.mod_pos_bound (to_Z x) (2^54) ltac:(lia)) as B. rewrite <-M in B.
  destruct (spl (x land mask)%uint63) as [E _]. assert (E2 : to_Z ((x land mask) land hmask)%uint63 = to_Z (x land
      hmask)%uint63).
  { rewrite !hmask_spec, M. change (2^54) with (X*X). rewrite Z.rem_mul_r by lia. rewrite (Z.mul_comm X), Z.mod_add,
      Z.mod_mod; lia. }
  rewrite E2 in E. split; [|change (2^54) with (X*X); lia]. constructor; [apply spl|constructor; [|exact IH1] ].
  rewrite lsr_spec. apply Z.div_lt_upper_bound; change (2^to_Z hwB') with X; lia.
Qed.
Lemma undg_ok : forall l, sm l -> toZ (undg l) = dv l.
Proof.
  fix IH 1. intros [|x [|y l] ] H; [reflexivity|..]; inversion_clear H as [|? ? Hx H']; pose proof (to_Z_bounded x).
  - cbn [undg toZ dv]. rewrite mask_spec, Z.mod_small by lia. lia.
  - inversion_clear H' as [|? ? Hy Hl]. pose proof (to_Z_bounded y). cbn [undg toZ dv]. rewrite IH by exact Hl.
    rewrite mask_spec, Uint63.add_spec, lsl_spec. change (to_Z hwB') with 27. rewrite (Z.mod_small (to_Z y * _)),
      (Z.mod_small (_ + _) wB), Z.mod_small by (change wB with (2^63); lia). change (2^54) with (X*X). ring.
Qed.
Lemma mulk_ok a b : toZ (mulk a b) = toZ a * toZ b.
Proof.
  unfold mulk. destruct (Nat.leb_spec (length (dg b)) 256) as [L|]; [|apply product_ok].
  destruct (dg_ok a) as [A Ea], (dg_ok b) as [B Eb]. destruct (col1_ok (dg a) A (dg b) [] 0%uint63 ltac:(constructor)
      B L
    ltac:(cbn; lia)) as [C Ec]. rewrite undg_ok, Ec, Ea, Eb by exact C. cbn [cross]. change (to_Z 0) with 0. ring.
Qed.
