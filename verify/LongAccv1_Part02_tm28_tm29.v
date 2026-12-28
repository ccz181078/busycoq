From BusyCoq Require Import Individual62.
From BusyCoq Require Import LongAcc.

Module LongAcc62 := LongAcc BB62.
Import LongAcc62.


Require Import String PeanoNat NArith.
Open Scope sym.

Lemma tm29: ~halts (TM_from_str "1LB0LC_1RC1RD_1LD0RB_0RF1LE_1LA0LE_---1LB") c0.
Proof.
  eapply decide_loop' with (D:=18) (PP:=692%N) (P':=174) (P:=104230%N) (T0:=(10^5)%N) (T1:=(10^4)).
  intros.
  native_check_eq.
Qed.
