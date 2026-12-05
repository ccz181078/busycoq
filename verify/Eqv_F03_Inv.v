(** * F03 pair: reading [validStateBool] mode by mode *)

From BusyCoq Require Import Eqv_F03_Defs Eqv_F03_Valid Eqv_F03_Frames Eqv_F03_LStack.
Require Import List Lia PeanoNat Bool.
Import ListNotations.
Import F03D F03V F03F F03L.

Module F03I.

Local Open Scope nat_scope.

Ltac bdestr H :=
  repeat match type of H with
  | (?a && ?b) = true => let H1 := fresh in apply andb_prop in H as [H1 H]
  | (?a || ?b) = false => let H1 := fresh in apply orb_false_elim in H as [H1 H]
  end.

Ltac bsplit := repeat match goal with
  | H : (_ && _) = true |- _ => apply andb_prop in H as [? ?]
  | H : (_ <=? _) = true |- _ => apply Nat.leb_le in H
  | H : (_ =? _) = true |- _ => apply Nat.eqb_eq in H
  end.

Ltac kill H := repeat (discriminate H || match type of H with
  | context [match ?x with _ => _ end] => destruct x
  | context [if ?x then _ else _] => destruct x
  end).

Lemma isEpL_shape L : isEpL L = true ->
  exists d1 sl, L = (O01, 0) :: (O1, d1) :: sl /\ sl <> [] /\ d1 mod 2 = 0.
Proof.
  intro H. destruct L as [|[[] [|d0]] [|[[] d1] [|f sl]]]; try discriminate.
  cbn [isEpL] in H. apply Nat.eqb_eq in H. exists d1, (f :: sl). split; [reflexivity|]. split; [discriminate|exact H].
Qed.

Lemma valid_ER n L R : validStateBool n ER L R = true ->
  exists d0 xs, L = (O1, d0) :: xs /\ d0 mod 3 = 0 /\
   ((isEpL xs = false /\ validSlStruct xs = true /\ okEr n (d0 / 3) (compSl xs) (lenL xs) R true = true) \/
    (exists d1 sl, xs = (O01, 0) :: (O1, d1) :: sl /\ sl <> [] /\ d1 mod 2 = 0 /\
       validSlStruct sl = true /\ 1 <= d1 / 2 /\
       okErEp n (d0 / 3) (d1 / 2) (compSl sl) (lenL sl) R true = true)).
Proof.
  intro H. destruct L as [|[[] d0] [|f xs]]; try discriminate.
  - exists d0, (f :: xs). split; [reflexivity|].
    unfold validStateBool in H; cbn beta iota in H.
    destruct (isEpL (f :: xs)) eqn:He.
    + destruct (isEpL_shape _ He) as (d1 & sl & E & Hn & Hd). injection E as -> ->.
      destruct sl as [|g sl]; [congruence|]. cbn beta iota in H.
      destruct (validSlStruct (g :: sl)) eqn:Hv; [|discriminate].
      destruct (1 <=? d1 / 2) eqn:Hj; [|discriminate]. cbn [negb orb] in H.
      bsplit.
      split; [assumption|]. right. exists d1, (g :: sl). repeat split; auto.
    + destruct (validSlStruct (f :: xs)) eqn:Hv; [|discriminate]. cbn [negb] in H.
      bsplit. split; [assumption|]. left. auto.
Qed.

Lemma valid_CL n L R : validStateBool n CL L R = true ->
  (exists d1 sl, L = (O01, 0) :: (O1, d1) :: sl /\ sl <> [] /\ d1 mod 2 = 0 /\
     validSlStruct sl = true /\ 1 <= d1 / 2 /\
     okEr n 0 (2 ^ (d1 / 2 + 1) * compSl sl - 1) (lenL sl + 2 * (d1 / 2) + 2) R true = true) \/
  (isEpL L = false /\ validSlStruct L = true /\ okClXs n (compSl L) (lenL L) R true = true).
Proof.
  intro H. destruct L as [|[[] d0] [|f xs]]; try discriminate.
  - unfold validStateBool in H; cbn beta iota in H. kill H.
  - unfold validStateBool in H; cbn beta iota in H.
    destruct (isEpL ((O01, d0) :: f :: xs)) eqn:He.
    + left. destruct (isEpL_shape _ He) as (d1 & sl & E & Hn & Hd). injection E as -> -> ->.
      destruct sl as [|g sl]; [congruence|]. bsplit.
      exists d1, (g :: sl). repeat split; auto.
    + right. destruct (validSlStruct ((O01, d0) :: f :: xs)) eqn:Hv; [|discriminate]. auto.
Qed.

Lemma valid_BR n L R : validStateBool n BR L R = true ->
  (exists d0 xs, L = (O1, d0) :: xs /\ R = [] /\ validStateBool n CL xs (pushZerosR d0 [(W01, 0)]) = true) \/
  (exists d1 sl, L = (O01, 0) :: (O1, d1) :: sl /\ sl <> [] /\ d1 mod 2 = 0 /\
     validSlStruct sl = true /\ okBrEp n (d1 / 2) (compSl sl) (lenL sl) R true = true) \/
  (isEpL L = false /\ validSlStruct L = true /\ compSl L = 1 /\
     exists d1, okBrEp n (d1 / 2) 1 1 R true = true /\ exists d0 r, L = (O01, d0) :: (O1, d1) :: r) \/
  (isEpL L = false /\ validSlStruct L = true /\ compSl L <> 1 /\ okBrNormal n (compSl L) (lenL L) R true = true).
Proof.
  intro H. destruct L as [|[[] d0] [|f xs]]; try discriminate.
  - left. exists d0, (f :: xs). split; [reflexivity|].
    unfold validStateBool in H; cbn beta iota in H.
    destruct (isEpL (f :: xs)) eqn:He.
    + destruct (isEpL_shape _ He) as (d1 & sl & E & Hn & Hd). injection E as -> ->.
      destruct sl as [|g sl]; [congruence|]. cbn beta iota in H.
      destruct (validSlStruct (g :: sl)) eqn:Hv; [|discriminate].
      destruct (1 <=? d1 / 2) eqn:Hj; [|discriminate]. cbn [negb orb] in H.
      bsplit. destruct R; [|discriminate]. split; [reflexivity|].
      unfold validStateBool; cbn beta iota. rewrite He, Hv. replace (1 <=? d1 / 2) with true by (symmetry; apply Nat.leb_le; assumption). cbn [negb orb andb]. assumption.
    + destruct (validSlStruct (f :: xs)) eqn:Hv; [|discriminate]. cbn [negb] in H.
      bsplit. destruct R; [|discriminate]. split; [reflexivity|].
      destruct (validSlStruct_shape _ Hv) as (d & g & r & E & _). injection E as -> ->.
      unfold validStateBool; cbn beta iota. rewrite He, Hv. assumption.
  - right. unfold validStateBool in H; cbn beta iota in H.
    destruct (isEpL ((O01, d0) :: f :: xs)) eqn:He.
    + left. destruct (isEpL_shape _ He) as (d1 & sl & E & Hn & Hd). injection E as -> -> ->.
      destruct sl as [|g sl]; [congruence|]. bsplit.
      exists d1, (g :: sl). repeat split; auto.
    + right. destruct (validSlStruct ((O01, d0) :: f :: xs)) eqn:Hv; [|discriminate]. cbn [negb] in H.
      destruct (compSl ((O01, d0) :: f :: xs) =? 1) eqn:Ec.
      * left. apply Nat.eqb_eq in Ec. destruct f as [[] d1]; [|discriminate].
        repeat split; auto. exists d1. split; [exact H|]. eauto.
      * right. apply Nat.eqb_neq in Ec. auto.
Qed.

Lemma valid_FR n L R : validStateBool n FR L R = true ->
  exists d1 sl, L = (O01, 0) :: (O1, d1) :: sl /\ sl <> [] /\ isEpL sl = false /\
    validSlStruct sl = true /\ d1 mod 3 = 0 /\ okFr n (d1 / 3) (compSl sl) (lenL sl) R true = true.
Proof.
  intro H. destruct L as [|[[] d0] [|f xs]]; try discriminate.
  - unfold validStateBool in H; cbn beta iota in H. kill H.
  - unfold validStateBool in H; cbn beta iota in H.
    destruct d0; [|discriminate]. destruct f as [[] d1]; [|discriminate].
    destruct xs as [|g sl]; [discriminate|].
    destruct (isEpL (g :: sl)) eqn:He; [discriminate|].
    destruct (validSlStruct (g :: sl)) eqn:Hv; [|discriminate]. cbn [negb orb] in H.
    bsplit.
    exists d1, (g :: sl). repeat split; auto. discriminate.
Qed.

End F03I.
