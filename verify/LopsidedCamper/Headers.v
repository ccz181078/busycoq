From Coq Require Import ZArith Lia Uint63 PArray List Bool.
From BusyCoq.LopsidedCamper Require Import Fast Affine.
Local Open Scope array_scope.
Local Open Scope Z_scope.
Local Notation U := Uint63.to_Z.

Definition every (n:Z) (f:Z->bool) :=
  forallb (fun k => f (Z.of_nat k)) (seq 0 (Z.to_nat n)).
Lemma every_ok n f : every n f = true -> forall z, 0 <= z < n -> f z = true.
Proof.
  unfold every. rewrite forallb_forall. intros H z Zb.
  specialize (H (Z.to_nat z) ltac:(apply in_seq; lia)).
  now rewrite Z2Nat.id in H by lia.
Qed.

Definition off (h:int) := ((h>>14) land 16383)%uint63.
Definition wid (h:int) := ((h>>2) land 4095)%uint63.
Definition sign h := U (h land 2)%uint63 - 1.
Definition bias h := U (h>>28)%uint63 - 16384.
Definition entry (t:array int) h i :=
  t.[(off h+of_Z i)%uint63].
Definition row t h i :=
  let s := 2*sign h in let b := bias h in
  check (8388608 / U (wid h)) 7 0 (s*(U (wid h)-b)) (s*(0-b)) (s*i) (entry t h i).

(* Validate each interval once even when many predictions point to it. *)
Definition key l := fst (fst (pack (of_Z l))).
Definition ptr h := (U (off h) <? 16384) && (h =? key (U (off h)))%uint63.
Definition bucket t l :=
  let h := key l in
  if U (off h) =? l then
    (1 <=? U (wid h)) && (U (wid h) <=? 2187) &&
    (((sign h =? 1) && (U (wid h)-16384 <=? bias h) && (bias h <=? 0)) ||
     ((sign h =? -1) && (U (wid h) <=? bias h) && (bias h <=? 16384))) &&
    every (U (wid h)) (row t h)
  else true.
Definition verify (p t:array int) :=
  ptr (default p) && every (U (PArray.length p)) (fun i => ptr p.[of_Z i]) &&
  every 16384 (bucket t).
Lemma verify_ok (p t:array int) : verify p t = true ->
  forall i, let h := p.[i] in
    1 <= U (wid h) <= 2187 /\ ((sign h = 1 /\ U (wid h)-16384 <= bias h <= 0) \/
     (sign h = -1 /\ U (wid h) <= bias h <= 16384)) /\
    forall z, 0 <= z < U (wid h) -> row t h z = true.
Proof.
  unfold verify. rewrite !andb_true_iff. intros [[D P] T] i.
  assert (H : ptr p.[i] = true).
  { destruct (i <? PArray.length p)%uint63 eqn:I.
    - apply ltb_spec in I. pose proof (to_Z_bounded i).
      pose proof (every_ok _ _ P (U i) ltac:(lia)) as A. cbv beta in A. now rewrite of_to_Z in A.
    - now rewrite get_out_of_bounds by exact I. }
  cbv zeta. set (h:=p.[i]) in *. rename H into E. unfold ptr in E.
  rewrite andb_true_iff, Z.ltb_lt, Uint63.eqb_spec in E. destruct E as [L K].
  pose proof (to_Z_bounded (off h)).
  pose proof (every_ok _ _ T (U (off h)) ltac:(lia)) as R.
  unfold bucket in R. rewrite <- K, Z.eqb_refl in R.
  rewrite !andb_true_iff, orb_true_iff, !andb_true_iff, !Z.leb_le, !Z.eqb_eq in R.
  destruct R as [[[A B] C] I]. split; [auto|]. split; [tauto|]. apply every_ok; assumption.
Qed.
