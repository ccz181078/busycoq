From BusyCoq Require Import Individual62.
From BusyCoq Require Import LongAcc.

Module LongAcc62 := LongAcc BB62.
Import LongAcc62.


Require Import String PeanoNat NArith.
Open Scope sym.

Lemma tm24: ~halts (TM_from_str "1RB1LF_0RC0RB_0LD0LA_1RE---_1LA0LC_1LE0LA") c0.
Proof.
  eapply decide_loop' with (D:=60) (PP:=6000%N) (P':=2000) (P:=832%N) (T0:=(10^6)%N) (T1:=(10^5)).
  intros.
  native_check_eq.
Time Qed.
