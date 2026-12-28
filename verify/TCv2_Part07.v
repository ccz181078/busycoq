Require Import List.
From BusyCoq Require Import Individual62.
Require Import NArith.
From BusyCoq Require Import TC62.

Definition TC_param (T:N) := [([T],O)].

Ltac solve_TC T :=
  apply (decide_TC_spec _ (TC_param T));
  native_cast_no_check (eq_refl true).











































Lemma tm54: ~halts (TM_from_str "1RB1LD_1RC1RB_1LA0LF_1LC1LE_0LC0LA_---0RB") c0.
Proof. solve_TC 6749391479%N. Time Qed.











