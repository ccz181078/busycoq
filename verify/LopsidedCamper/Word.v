From Coq Require Import Uint63 ZArith Lia.
From Coq Require Sint63.
Local Open Scope Z_scope.
Local Notation U := Uint63.to_Z.

Lemma base : wB = 9223372036854775808.
Proof. reflexivity. Qed.
Lemma bound (x:int) : 0 <= U x < 9223372036854775808.
Proof. apply to_Z_bounded. Qed.

(* Prove only the range of the final value, not of intermediates. *)
Definition rep (x:int) a := U x = a mod wB.
Lemma plus x y a b : rep x a -> rep y b -> rep (x+y)%uint63 (a+b).
Proof. unfold rep. intros H G. rewrite add_spec, H, G. now rewrite <- Z.add_mod by (rewrite base; lia). Qed.
Lemma minus x y a b : rep x a -> rep y b -> rep (x-y)%uint63 (a-b).
Proof. unfold rep. intros H G. rewrite sub_spec,H,G. apply eq_sym, Zminus_mod. Qed.
Lemma times x y a b : rep x a -> rep y b -> rep (x*y)%uint63 (a*b).
Proof. unfold rep. intros H G. rewrite mul_spec,H,G. apply eq_sym,Z.mul_mod. rewrite base; lia. Qed.
Lemma rep_eq x a : U x = a -> rep x a.
Proof. intros <-. unfold rep. symmetry. apply Z.mod_small, to_Z_bounded. Qed.
Lemma exact_u x a : rep x a -> 0 <= a < 9223372036854775808 -> U x = a.
Proof. unfold rep. intros -> H. apply Z.mod_small. exact H. Qed.
Ltac wrap :=
  first [assumption|apply plus; wrap|apply minus; wrap|apply times; wrap|
         apply rep_eq; first [assumption|reflexivity]].
Ltac fit := apply exact_u; [wrap|lia].

Lemma shift x b : rep (x<<b)%uint63 (U x*2^U b).
Proof. apply lsl_spec. Qed.

Lemma sign_small x : U x < 4611686018427387904 -> Sint63.to_Z x = U x.
Proof.
  intro H. unfold Sint63.to_Z. assert ((x <? Sint63.min_int)%uint63 = true) by (apply ltb_spec; exact H).
  now rewrite H0.
Qed.
Lemma div_small g w : U g < 4611686018427387904 -> 1 <= U w <= 2187 ->
  U (PrimInt63.divs g w) = U g / U w.
Proof.
  intros H B. rewrite <- Sint63.to_Z_mod_Uint63to_Z.
  rewrite Sint63.div_spec by (right; rewrite sign_small by lia; lia).
  rewrite !sign_small by lia. pose proof (bound g).
  rewrite Z.quot_div_nonneg by lia. apply Z.mod_small. rewrite base.
  split; [apply Z.div_pos; lia|apply Z.div_lt_upper_bound; nia].
Qed.

Lemma guard w x g W G :
  33554432 <= x < 562949953421312 -> 1 <= w <= 2187 ->
  (w-16384)*x <= g <= 16384*x ->
  rep W (w*x) -> rep G g ->
  (W-(1024<<14) <=? G-(512<<14))%uint63 = false ->
  8388608 <= g < w*x-8388608 /\ g < 4611686018427387904.
Proof.
  intros X B C HW HG I.
  assert (S : x <= w*x <= 2187*x) by nia.
  assert (A : U (W-(1024<<14))%uint63 = w*x-16777216) by fit.
  assert (T : U (G-(512<<14))%uint63 < U (W-(1024<<14))%uint63).
  { destruct (Z.lt_ge_cases (U (G-(512<<14))%uint63) (U (W-(1024<<14))%uint63)); [auto|].
    exfalso. apply Bool.diff_false_true. rewrite <- I. apply leb_spec. lia. }
  rewrite A in T.
  assert (R:rep (G-(512<<14))%uint63 (g-8388608)) by wrap.
  destruct (Z_lt_ge_dec g 8388608).
  - replace (g-8388608) with ((g-8388608+9223372036854775808)+(-1)*9223372036854775808) in R by ring.
    unfold rep in R. rewrite base, Z.mod_add, Z.mod_small in R by lia. lia.
  - apply exact_u in R; lia.
Qed.

Lemma unpack j f z :
  0 <= z < 1125899906842624 -> 0 <= U (f land 63)%uint63 <= 42 ->
  U f = (64*(z-2*U j)+U (f land 63)%uint63) mod wB ->
  U (((j<<7)+f)>>6)%uint63 = z.
Proof.
  intros Zb F E.
  assert (A : rep ((j<<7)+f)%uint63 (U j*128+(64*(z-2*U j)+U (f land 63)%uint63))).
  { apply plus; [apply shift|exact E]. }
  apply exact_u in A; [|lia]. rewrite lsr_spec,A.
  symmetry. apply Z.div_unique_pos with (r:=U (f land 63)%uint63).
  - change (0 <= U (f land 63)%uint63 < 64). lia.
  - change (2 ^ U 6%uint63) with 64. ring.
Qed.
