From BusyCoq Require Import Individual62.
From BusyCoq Require Import LongAcc.

Module LongAcc62 := LongAcc BB62.
Import LongAcc62.


Require Import String PeanoNat NArith.
Open Scope sym.

Lemma tm13: halts_at_trans (TM_from_str "1RB0RA_0LB0RC_1RD0LF_1LE1RA_---0LF_1LC1LD") c0 (E,0).
Proof.
  eapply decide_halt with (D:=14) (T:=(10^6)%N) (T0:=(10^5)).
  native_check_eq.
Time Qed.
