(* Nonhalting from the blank tape. *)
From Coq Require ZArith Lia String.
From BusyCoq Require Individual62.
From BusyCoq Require Import FIBv8Root FIBv8Large FIBv8Middle FIBv8Small.

Module TM27.
Import ZArith Lia String.
Import Individual62.
Definition tm := Eval compute in (TM_from_str "1RB0LF_1LC0RB_0LD1LA_0RA1LE_0LA0RA_1LA---").

Theorem nonhalt: ~halts tm c0.
Proof.
  apply Close27.by_rows. intro u. destruct (PeanoNat.Nat.lt_ge_cases u 4800).
  - now apply GlueMedium27.middle.
  - now apply MidBridge27.rows.
Qed.
End TM27.
Print Assumptions TM27.nonhalt.
