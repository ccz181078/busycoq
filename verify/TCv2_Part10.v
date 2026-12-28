Require Import List.
From BusyCoq Require Import Individual62.
Require Import NArith.
From BusyCoq Require Import TC62.

Definition TC_param (T:N) := [([T],O)].

Ltac solve_TC T :=
  apply (decide_TC_spec _ (TC_param T));
  native_cast_no_check (eq_refl true).















































Lemma tm58: ~halts (TM_from_str "1RB---_1RC0LD_0RD0RB_1LE0RC_1LF1LA_0LB1LE") c0.
Proof. solve_TC 4714067737%N. Time Qed.







