Require Import List.
From BusyCoq Require Import Individual62.
Require Import NArith.
From BusyCoq Require Import TC62.

Definition TC_param (T:N) := [([T],O)].

Ltac solve_TC T :=
  apply (decide_TC_spec _ (TC_param T));
  native_cast_no_check (eq_refl true).





















































Lemma tm64: ~halts (TM_from_str "1RB0RE_1RC0RB_1LD0RA_0LE0LC_0RB1RF_0RD---") c0.
Proof. solve_TC 10567415294%N. Time Qed.

