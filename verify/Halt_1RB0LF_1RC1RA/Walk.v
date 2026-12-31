(** One sweep of the map at a time, with the affine stretches it stays on.
    Everything here is sound whatever the untrusted division [adiv] returns; see the [_spec] lemmas. *)
From Coq Require Import ZArith Lia Uint63 List Bool.
From BusyCoq.Halt_1RB0LF_1RC1RA Require Import Num Map.
Import ListNotations.
From BusyCoq.Halt_1RB0LF_1RC1RA Require Import Runner.
Local Open Scope Z_scope.
Local Notation phi := Uint63.to_Z.

(** ** The letters of the map, in Z *)
Lemma L_D a b : a + 3 < b -> aStep a b = Some (2*a+6, b-a-3, -30*a+18).
Proof.
  intros H. unfold aStep. destruct (Z.eqb_spec b (a+3)); [lia|]. destruct (Z.ltb_spec (a+3) b); [reflexivity|lia].
Qed.
Lemma L_tail a b : b < a + 3 -> aStep a b =
  if b =? 1 then
    if a mod 4 =? 2 then Some (6, a+7, 2*a*a+39*a+354)
    else Some (22, a-2, 2*a*a+39*a+250)
  else if b =? 3 then
    if a mod 4 =? 2 then Some (6, a+13, 2*a*a+63*a+774)
    else Some (a+8, 2, a+136)
  else if b mod 2 =? 1 then
    if b =? a+1 then Some (6, a+b+2, 8*a*a+30*a+174)
    else if (a-b+5) mod 4 =? 2 then Some (a-b+11, 2*b-4, 4*b*(a+b)-11*a+29*b+13)
    else Some (a-b+19, 2*b-8, 4*b*(a+b)-19*a+37*b-29)
  else if (a-b) mod 4 =? 2 then Some (6, a+b+7, 2*a*a+6*b*b+39*a-9*b+378)
  else Some (22, a+b-2, 2*a*a+6*b*b+39*a-9*b+274).
Proof.
  intros H. unfold aStep. destruct (Z.eqb_spec b (a+3)); [lia|]. destruct (Z.ltb_spec (a+3) b); [lia|reflexivity].
Qed.
