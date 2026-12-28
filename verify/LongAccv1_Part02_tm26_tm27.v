From BusyCoq Require Import Individual62.
From BusyCoq Require Import LongAcc.

Module LongAcc62 := LongAcc BB62.
Import LongAcc62.


Require Import String PeanoNat NArith.
Open Scope sym.

Lemma tm27: ~halts (TM_from_str "1LB0LC_1RC0LC_1RF1RD_0RE0RC_1LE0LA_0RA---") c0.
Proof.
  eapply decide_loop' with (D:=40) (PP:=7000%N) (P':=20) (P:=2%N) (T0:=(10^7)%N) (T1:=(10^5)).
  intros.
  native_check_eq.
Time Qed.
