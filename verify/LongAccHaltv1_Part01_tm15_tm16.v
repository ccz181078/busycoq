From BusyCoq Require Import Individual62.
From BusyCoq Require Import LongAcc.

Module LongAcc62 := LongAcc BB62.
Import LongAcc62.


Require Import String PeanoNat NArith.
Open Scope sym.

Lemma tm16: halts_at_trans (TM_from_str "1RB1LE_1RC0RB_1LD0RE_0LF0LE_1LA0LC_0LE---") c0 (F,1).
Proof.
  eapply decide_halt with (D:=22) (T:=(10^6)%N) (T0:=(10^5)).
  native_check_eq.
Time Qed.
