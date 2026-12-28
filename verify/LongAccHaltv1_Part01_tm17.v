From BusyCoq Require Import Individual62.
From BusyCoq Require Import LongAcc.

Module LongAcc62 := LongAcc BB62.
Import LongAcc62.


Require Import String PeanoNat NArith.
Open Scope sym.

Lemma tm17: halts_at_trans (TM_from_str "1RB0RD_1LC1RA_1LD0LC_1RE0LA_0RF0RA_0RA---") c0 (F,1).
Proof.
  eapply decide_halt with (D:=22) (T:=(10^6)%N) (T0:=(10^5)).
  native_check_eq.
Time Qed.

Lemma tm18: halts_at_trans (TM_from_str "1RB0LB_0RC0LE_1RD0RC_1LB0RE_0LA1RF_0RA---") c0 (F,1).
Proof.
  eapply decide_halt with (D:=22) (T:=(10^6)%N) (T0:=(10^5)).
  native_check_eq.
Time Qed.
