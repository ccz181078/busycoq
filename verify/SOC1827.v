From BusyCoq Require Import Individual62 LongAcc Helper.
From Coq Require Import String NArith.
Module LA := LongAcc BB62.
Import LA.
Open Scope sym.

Module TM18.
Definition tm := Eval compute in (TM_from_str "1RB0LD_0LC0RE_1LA0RD_0RB0LC_1RC1RF_1RC---").
Theorem halt : halts_at_trans tm c0 (F,1).
Proof.
  eapply decide_halt with (D:=40) (T:=40000%N) (T0:=10000).
  native_check_eq.
Qed.
End TM18.
Print Assumptions TM18.halt.

Module TM27.
Definition tm := Eval compute in (TM_from_str "1RB---_1LC0RD_1RE0LD_0RE0LB_0LB0RF_1RB1RA").
Theorem halt : halts_at_trans tm c0 (A,1).
Proof.
  eapply decide_halt with (D:=40) (T:=40000%N) (T0:=10000).
  native_check_eq.
Qed.
End TM27.
Print Assumptions TM27.halt.
