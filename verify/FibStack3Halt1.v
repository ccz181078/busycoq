(** * 1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LA--- halts *)
From BusyCoq Require Import FibBig FibStack3 FibStack3Read FibStack3Run.
From BusyCoq Require Import Individual62.
From Coq Require Import ZArith Lia List.
Import ListNotations.
Open Scope Z_scope.

(* cells for the logarithm of the size of a block modulo 6: from a log 2 + b log 3 + c on, the level and the parity *)
Definition cells := [(9,(-1),0,10,true); (0,(-1),13,10,true); ((-2),0,14,10,true); (1,0,10,10,true);
  (18,(-1),(-12),12,true); (9,(-1),1,10,true); (0,(-1),14,10,true); (4,0,6,11,true); ((-2),0,15,11,true);
  (6,(-1),6,12,true); (1,0,11,12,true); (0,(-1),15,12,true); ((-2),0,16,12,true); (15,(-1),(-6),14,false);
  (6,(-1),7,12,true); (1,0,12,12,true); (0,(-1),16,12,true); (3,(-1),12,14,false); ((-2),0,17,14,false);
  (24,(-1),(-18),15,false); (15,(-1),(-5),14,false); (6,(-1),8,15,false); (1,0,13,15,false); (0,(-1),17,15,false);
  (12,(-1),0,14,false); (3,(-1),13,15,false); ((-2),0,18,15,false); (1,0,14,15,false); (0,(-1),18,15,false);
  (21,(-1),(-12),17,true); (12,(-1),1,15,false); (3,(-1),14,17,true); ((-2),0,19,17,true); (1,0,15,17,true)].
Definition par1 := {| pP := 1728; pn := 880; pE := 16; pE' := 850; pg := Z.shiftl 3 878;
  px := 598; pp := 2313; prx := 20000; pcv := 5000; pcl := 5000 |}.
Theorem halt1 : halts (machine M1) c0.
Proof.
  apply first_halts. change (DM 0 4 [4;4;12] 25). apply (check_doomed par1 cells); [lia|repeat constructor; lia|lia|].
  vm_cast_no_check (eq_refl true).
Qed.
Print Assumptions halt1.
