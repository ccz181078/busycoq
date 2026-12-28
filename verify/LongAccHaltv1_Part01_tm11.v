From BusyCoq Require Import Individual62.
From BusyCoq Require Import LongAcc.

Module LongAcc62 := LongAcc BB62.
Import LongAcc62.


Require Import String PeanoNat NArith.
Open Scope sym.

Lemma tm11: halts_at_trans (TM_from_str "1RB0LB_0RC0LD_1LD1RE_0LA0RB_0RD1RF_0RD---") c0 (F,1).
Proof.
  eapply decide_halt with (D:=10) (T:=(10^6)%N) (T0:=(10^5)).
  native_check_eq.
Time Qed.
