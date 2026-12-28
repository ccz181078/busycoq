From BusyCoq Require Import Individual62.
From BusyCoq Require Import LongAcc.

Module LongAcc62 := LongAcc BB62.
Import LongAcc62.

Require Import String PeanoNat NArith.
Open Scope sym.

Lemma tm21: ~halts (TM_from_str "1LB0LD_1RC1LF_0RD0RC_1LE0LB_1LF---_1LA0LB") c0.
Proof.
  eapply decide_loop' with (D:=20) (PP:=800%N) (P':=400) (P:=283%N) (T0:=(10^5)%N) (T1:=(10^5)).
  intros.
  native_check_eq.
Time Qed.

Lemma tm22: ~halts (TM_from_str "1LB1RA_1LC0LE_1RD1LA_0RE0RD_1LF0LC_0LC---") c0.
Proof.
  eapply decide_loop' with (D:=60) (PP:=1000%N) (P':=400) (P:=704%N) (T0:=(10^5)%N) (T1:=(10^5)).
  intros.
  native_check_eq.
Time Qed.

Lemma tm23: ~halts (TM_from_str "1RB1LD_1RC0RE_1LA1RC_0LC0LA_0RF1RA_---0RB") c0.
Proof.
  eapply decide_loop' with (D:=6) (PP:=1500%N) (P':=400) (P:=156%N) (T0:=(10^5)%N) (T1:=(10^5)).
  intros.
  native_check_eq.
Time Qed.

Lemma tm26: ~halts (TM_from_str "1RB1LB_1LC1LA_1RD0LB_1LF1RE_0RC0RE_---0LD") c0.
Proof.
  eapply decide_loop' with (D:=10) (PP:=3500%N) (P':=3000) (P:=3887%N) (T0:=(10^6)%N) (T1:=(10^5)).
  intros.
  native_check_eq.
Time Qed.
