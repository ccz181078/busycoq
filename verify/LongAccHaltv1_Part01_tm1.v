From BusyCoq Require Import Individual62.
From BusyCoq Require Import LongAcc.

Module LongAcc62 := LongAcc BB62.
Import LongAcc62.


Require Import String PeanoNat NArith.
Open Scope sym.

Lemma tm1: halts_at_trans (TM_from_str "1RB1LF_0RC---_1RD0RE_1RE0RA_1LF1RC_1LD0LF") c0 (B,1).
Proof.
  eapply decide_halt with (D:=20) (T:=(10^5)%N) (T0:=(10^5)).
  native_check_eq.
Time Qed.

Lemma tm2: halts_at_trans (TM_from_str "1RB1LD_1RC0RB_1LA0LE_1LC0LA_1LF1RB_0RA---") c0 (F,1).
Proof.
  eapply decide_halt with (D:=20) (T:=(10^5)%N) (T0:=(10^5)).
  native_check_eq.
Time Qed.

Lemma tm3: halts_at_trans (TM_from_str "1RB0RA_1LC0RF_1LF0LD_1LE---_1RA1LB_1LD1RB") c0 (D,1).
Proof.
  eapply decide_halt with (D:=20) (T:=(10^5)%N) (T0:=(10^5)).
  native_check_eq.
Time Qed.

Lemma tm4: halts_at_trans (TM_from_str "1RB1LD_1RC0RB_1RD0RD_1LA0LE_1LD1LF_1RA---") c0 (F,1).
Proof.
  eapply decide_halt with (D:=20) (T:=(10^5)%N) (T0:=(10^5)).
  native_check_eq.
Time Qed.

Lemma tm5: halts_at_trans (TM_from_str "1RB1LD_1RC0RB_1LA1RE_1LC0LA_0RF1RA_---0LC") c0 (F,0).
Proof.
  eapply decide_halt with (D:=20) (T:=(10^5)%N) (T0:=(10^5)).
  native_check_eq.
Time Qed.

Lemma tm6: halts_at_trans (TM_from_str "1RB1LA_1LC1RE_0LD0LC_1LE1RF_1RA0RB_0RD---") c0 (F,1).
Proof.
  eapply decide_halt with (D:=20) (T:=(10^5)%N) (T0:=(10^5)).
  native_check_eq.
Time Qed.

Lemma tm7: halts_at_trans (TM_from_str "1RB---_0RC0LD_1LD1RF_0LE0RB_1RB0LB_0RD1RA") c0 (A,1).
Proof.
  eapply decide_halt with (D:=20) (T:=(2*10^5)%N) (T0:=(10^5)).
  native_check_eq.
Time Qed.

Lemma tm8: halts_at_trans (TM_from_str "1RB0LD_1RC---_1LD1RE_0LA1LD_1RA0RF_1RC0RC") c0 (B,1).
Proof.
  eapply decide_halt with (D:=20) (T:=(10^5)%N) (T0:=(10^5)).
  native_check_eq.
Time Qed.

Lemma tm9: halts_at_trans (TM_from_str "1RB1LA_1LC1RD_1LA0LC_1RA0RE_1RF1RD_0RC---") c0 (F,1).
Proof.
  eapply decide_halt with (D:=10) (T:=(10^5)%N) (T0:=(10^5)).
  native_check_eq.
Time Qed.
