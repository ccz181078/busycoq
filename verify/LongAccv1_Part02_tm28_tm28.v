From BusyCoq Require Import Individual62.
From BusyCoq Require Import LongAcc.

Module LongAcc62 := LongAcc BB62.
Import LongAcc62.


Require Import String PeanoNat NArith.
Open Scope sym.

Lemma tm28: ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0LC_1LE0LB_0LF1RA_0RA---") c0.
Proof.
  eapply decide_loop' with (D:=20) (PP:=696%N) (P':=174) (P:=104230%N) (T0:=(10^5)%N) (T1:=(10^4)).
  intros.
  native_check_eq.
Qed.
