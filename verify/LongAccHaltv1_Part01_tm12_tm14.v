From BusyCoq Require Import Individual62.
From BusyCoq Require Import LongAcc.

Module LongAcc62 := LongAcc BB62.
Import LongAcc62.


Require Import String PeanoNat NArith.
Open Scope sym.

Lemma tm14: halts_at_trans (TM_from_str "1RB0RE_1LC1RD_1LA0LC_1RA0RB_0RF1LC_1RC---") c0 (F,1).
Proof.
  eapply decide_halt with (D:=14) (T:=(10^6)%N) (T0:=(10^5)).
  native_check_eq.
Time Qed.
