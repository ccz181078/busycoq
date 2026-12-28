From BusyCoq Require Import Individual62.
From BusyCoq Require Import LongAcc.

Module LongAcc62 := LongAcc BB62.
Import LongAcc62.


Require Import String PeanoNat NArith.
Open Scope sym.

Lemma tm20: ~halts (TM_from_str "1LB1RE_1LC0RE_1LD0LC_0RA1RD_1RF0RB_1RC---") c0.
Proof.
  eapply decide_loop' with (D:=20) (PP:=1000%N) (P':=800) (P:=2%N) (T0:=(10^6)%N) (T1:=(10^5)).
  intros.
  native_check_eq.
Time Qed.
