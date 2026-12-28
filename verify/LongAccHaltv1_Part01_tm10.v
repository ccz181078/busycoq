From BusyCoq Require Import Individual62.
From BusyCoq Require Import LongAcc.

Module LongAcc62 := LongAcc BB62.
Import LongAcc62.


Require Import String PeanoNat NArith.
Open Scope sym.

Lemma tm10: halts_at_trans (TM_from_str "1RB---_0RC0RA_0LD0RE_1RE0LE_0RF0LC_1LC1RB") c0 (A,1).
Proof.
  eapply decide_halt with (D:=10) (T:=(10^6)%N) (T0:=(10^5)).
  native_check_eq.
Time Qed.
