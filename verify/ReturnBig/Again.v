(* The machine of Return436.v again, as a quick test of the evaluator: 379 digits of returns. *)
From BusyCoq Require Import Individual62 Return436 BigUint. From Big Require Import ReturnBig.
Import TM436 TM436Big.
Theorem halt : halts tm c0.
Proof. apply halt_again. native_cast_no_check (@eq_refl bool true). Time Qed.
Print Assumptions halt.
