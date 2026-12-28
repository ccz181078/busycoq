Require Import List.
From BusyCoq Require Import Individual62.
Require Import NArith.
From BusyCoq Require Import TC62.

Definition TC_param (T:N) := [([T],O)].

Ltac solve_TC T :=
  apply (decide_TC_spec _ (TC_param T));
  native_cast_no_check (eq_refl true).




















































Lemma tm63: ~halts (TM_from_str "1RB0LC_1RC1RA_1LD0RB_---0LE_0LF1LA_0RA0LC") c0.
Proof. solve_TC 12431730476%N. Time Qed.


