From BusyCoq Require Import Individual62.
From BusyCoq Require Import LongAcc.

Module LongAcc62 := LongAcc BB62.
Import LongAcc62.


Require Import String PeanoNat NArith.
Open Scope sym.

Lemma tm25: ~halts (TM_from_str "1RB1LD_1RC0RE_1LA1RC_0LC0LA_0RF1RE_---0RB") c0.
Proof.
  eapply decide_loop' with (D:=6) (PP:=2200%N) (P':=500) (P:=6453%N) (T0:=(10^6)%N) (T1:=(10^5)).
  intros.
  native_check_eq.
Time Qed.
