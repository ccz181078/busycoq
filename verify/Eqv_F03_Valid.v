(** * F03 pair: fuel monotonicity of the validity checks ([fuel_S], [fuel_le]) *)

From BusyCoq Require Import Eqv_F03_Defs.
Require Import List Lia PeanoNat Bool.
Import ListNotations.
Import F03D.

Module F03V.

Local Open Scope nat_scope.

(** ** Fuel monotonicity *)

Ltac has_ok x :=
  match x with
  | context [okBrNormal] => idtac | context [okBrEp] => idtac | context [okErEp] => idtac
  | context [okFr] => idtac | context [okD0011] => idtac | context [okEr] => idtac
  | context [okClXs] => idtac
  end.

Ltac split_all :=
  repeat (cbn [andb orb negb fst snd] in *;
  match goal with
  | |- context [?x && _] =>
      lazymatch x with true => fail | false => fail | _ =>
      tryif has_ok x then fail else destruct x eqn:? end
  | |- context [if ?x then _ else _] =>
      lazymatch x with true => fail | false => fail | _ =>
      tryif has_ok x then fail else destruct x eqn:? end
  | |- context [match ?x with _ => _ end] =>
      tryif has_ok x then fail else
      (is_var x; destruct x)
  | |- context [match ?x with _ => _ end] =>
      tryif has_ok x then fail else
      lazymatch x with
      | peelZeroR _ => destruct x eqn:?
      end
  end).

Lemma fuel_S n :
  (forall c b R ar, okBrNormal n c b R ar = true -> okBrNormal (S n) c b R ar = true) /\
  (forall j c b R ar, okBrEp n j c b R ar = true -> okBrEp (S n) j c b R ar = true) /\
  (forall k j c b R ar, okErEp n k j c b R ar = true -> okErEp (S n) k j c b R ar = true) /\
  (forall k c b R ar, okFr n k c b R ar = true -> okFr (S n) k c b R ar = true) /\
  (forall k c b R ar, okD0011 n k c b R ar = true -> okD0011 (S n) k c b R ar = true) /\
  (forall k c b R ar, okEr n k c b R ar = true -> okEr (S n) k c b R ar = true) /\
  (forall c b R ar, okClXs n c b R ar = true -> okClXs (S n) c b R ar = true).
Proof.
  induction n as [|n IH].
  { repeat split; intros; discriminate. }
  destruct IH as (I1 & I2 & I3 & I4 & I5 & I6 & I7).
  repeat split; intros;
    match goal with H: _ = true |- _ =>
      cbn [okBrNormal okBrEp okErEp okFr okD0011 okEr okClXs] in H; revert H end;
    remember (S n) as m eqn:Em;
    cbn [okBrNormal okBrEp okErEp okFr okD0011 okEr okClXs];
    subst m; split_all; auto.
Qed.

Lemma fuel_le n m : n <= m ->
  (forall c b R ar, okBrNormal n c b R ar = true -> okBrNormal m c b R ar = true) /\
  (forall j c b R ar, okBrEp n j c b R ar = true -> okBrEp m j c b R ar = true) /\
  (forall k j c b R ar, okErEp n k j c b R ar = true -> okErEp m k j c b R ar = true) /\
  (forall k c b R ar, okFr n k c b R ar = true -> okFr m k c b R ar = true) /\
  (forall k c b R ar, okD0011 n k c b R ar = true -> okD0011 m k c b R ar = true) /\
  (forall k c b R ar, okEr n k c b R ar = true -> okEr m k c b R ar = true) /\
  (forall c b R ar, okClXs n c b R ar = true -> okClXs m c b R ar = true).
Proof.
  induction 1 as [|m _ IH]; [repeat split; auto|].
  destruct IH as (I1 & I2 & I3 & I4 & I5 & I6 & I7).
  destruct (fuel_S m) as (J1 & J2 & J3 & J4 & J5 & J6 & J7).
  repeat split; auto.
Qed.

End F03V.
