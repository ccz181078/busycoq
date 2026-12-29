(** Evaluation of the two finite sums, using 31-bit digits so that
    long division by every odd denominator fits in a Uint63. *)
From BusyCoq Require Import WordRunNum WordRunSeries.
From Coq Require Import ZArith Lia List.
From Coq Require Uint63.
Import ListNotations Series.
Local Open Scope Z_scope.

Module Digits.
Local Notation int := Uint63.int.
Local Notation z := Uint63.to_Z.
Local Notation w := Uint63.of_Z.
Fixpoint series (n:nat) (j:int) (a acc:list int) (c:int) : list int :=
  match n with
  | O => acc
  | S n =>
    match a with
    | [] => acc
    | _ => series n (Uint63.add j (w 2)) (trim (divl a c))
             (trim (addc acc (divl a j) (w 0))) c
    end
  end.

Lemma total_zero n : forall j c, total n j 0 c=0.
Proof.
  induction n as [|n H];intros j c;cbn [total];[reflexivity|].
  rewrite !Zdiv_0_l,H. reflexivity.
Qed.
Lemma series_ok n : forall j a acc c, ok a -> ok acc ->
  0<z j -> z j+bits n<W -> 0<z c<W ->
  val (series n j a acc c)=val acc+total n (z j) (val a) (z c).
Proof.
  induction n as [|n H];intros j a acc c A B J N C.
  - cbn [series total]. lia.
  - destruct a as [|x xs] eqn:K;[cbn [series val];rewrite total_zero;lia|].
    rewrite <-K in *. replace (series (S n) j a acc c) with
      (series n (Uint63.add j (w 2)) (trim (divl a c))
          (trim (addc acc (divl a j) (w 0))) c) by (rewrite K;reflexivity).
    unfold bits in N. destruct (divl_spec a c A C) as [V D].
    destruct (trim_spec _ D) as [F G].
    destruct (divl_spec a j A ltac:(lia)) as [Y T].
    destruct (addc_spec _ _ (w 0) B T) as [L R];[change (z (w 0)) with 0;lia|].
    destruct (trim_spec _ R) as [P Q].
    assert (U:z (Uint63.add j (w 2))=z j+2).
    { rewrite add_small;change (z (w 2)) with 2;[reflexivity|unfold W in *;lia]. }
    rewrite H;rewrite ?U;unfold bits;try assumption;try lia.
    rewrite P,L,F,V,Y. change (z (w 0)) with 0. cbn [total]. lia.
Qed.

Definition twice n a c := 2*val (series n (w 1) (of_Zl a) [] (w c)).
Lemma twice_ok n a c : 0<=a -> 1+bits n<W -> 0<c<W ->
  twice n a c=2*total n 1 a c.
Proof.
  intros A N C. destruct (of_Zl_spec a A) as [V B].
  assert (J:z (w c)=c).
  { rewrite Uint63.of_Z_spec,wB_val. apply Z.mod_small. unfold W in *;lia. }
  unfold twice. rewrite series_ok;rewrite ?J;change (z (w 1)) with 1;try assumption;try constructor;try lia.
  rewrite V. reflexivity.
Qed.

(* Form the first numerator for t = 1/3 directly in radix 2^31. *)
Definition log_two n :=
  2*val (series n (w 1) (divl (pow2l (bits n)) (w 3)) [] (w 9)).
Lemma log_two_ok n : 1+bits n<W ->
  log_two n=Ratio.binary n (2^(bits n)).
Proof.
  intro N. destruct (pow2l_spec (bits n) ltac:(unfold bits;lia)) as [P O].
  destruct (divl_spec _ (w 3) O) as [V K];[change (z (w 3)) with 3;unfold W;lia|].
  unfold log_two,Ratio.binary. rewrite series_ok.
  - rewrite V,P. reflexivity.
  - exact K.
  - constructor.
  - reflexivity.
  - exact N.
  - change (z (w 9)) with 9. unfold W;lia.
Qed.

(* Short hexadecimal chunks keep the term depth independent of the number
   of binary digits of a single numeral. *)
Definition chunks l := fold_left (fun a d=>Z.shiftl a 240+d) l 0.
End Digits.
