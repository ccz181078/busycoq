(** * 1RB1LF_1RC1LD_1LB1LE_1LE0LD_0LA0RE_1RD--- halts (this takes about 35 minutes) *)
From BusyCoq Require Import FibBig FibStack3 FibStack3Read FibStack3Run FibStack3Halt1.
From BusyCoq Require Import Individual62.
From Coq Require Import ZArith Lia List.
Import ListNotations.
Open Scope Z_scope.

Definition par2 := {| pP := 26028; pn := N.to_nat 13000; pE := 20; pE' := 12960; pg := Z.shiftl 3 13068;
  px := N.to_nat 8086; pp := N.to_nat 37223; prx := N.to_nat 100000; pcv := N.to_nat 150000; pcl := N.to_nat 20000 |}.
Theorem halt2 : halts (machine M2) c0.
Proof.
  apply first_halts. change (DM 0 2 [4;4] 11). apply (check_doomed par2 cells); [lia|repeat constructor; lia|lia|].
  vm_cast_no_check (eq_refl true).
Qed.
Print Assumptions halt2.
