(** * The numbers of FibStackHalt.v, with division by 6 and by whole words *)
From BusyCoq Require Import BigUint.
From BusyCoq Require FibStackHalt.
From Coq Require Import ZArith Uint63 ZifyUint63 Lia Bool.
Export FibStackHalt.Numbers.
Local Open Scope Z_scope.

Transparent bz val.
Definition bshr n x := match x with Bp a => Bp (shrw n a) | Bn a => bz (val x / 2^wz n) end.
Lemma bshr_ok n x : val (bshr n x) = val x / 2^wz n.
Proof. destruct x; cbn [bshr]; [cbn [val]; apply shrw_ok|apply bz_ok]. Qed.
Definition bdiv6 x := match x with Bp a => Bp (fst (divmodc a 6%uint63)) | Bn a => bz (val x / 6) end.
Lemma bdiv6_ok x : val (bdiv6 x) = val x / 6.
Proof. destruct x as [a|a]; cbn [bdiv6]; [|apply bz_ok]. cbn [val].
  pose proof (divmodc_spec a 6%uint63 eq_refl eq_refl) as S. destruct (divmodc a _) as [c d]. cbn [fst]. apply S. Qed.
Definition bmod3 x := match x with Bp a => to_Z (snd (divmodc a 3%uint63)) | Bn a =>
  (- to_Z (snd (divmodc a 3%uint63))) mod 3 end.
Lemma bmod3_ok x : bmod3 x = val x mod 3.
Proof.
  destruct x as [a|a]; cbn [bmod3 val]; pose proof (divmodc_spec a 3%uint63 eq_refl eq_refl) as S;
    destruct (divmodc a _) as [c d]; cbn [snd] in *; destruct S as [_ ->];
    [reflexivity|apply Zdiv.Zminus_mod_idemp_r with (a := 0)].
Qed.
Global Opaque bshr bdiv6 bmod3 bz val.
Ltac vals := repeat progress (FibStackHalt.Numbers.vals; rewrite ?bshr_ok, ?bdiv6_ok, ?bmod3_ok in *).
