Require Import List.
From BusyCoq Require Import Individual62.
Require Import NArith.
From BusyCoq Require Import TC62.

Definition TC_param (T:N) := [([T],O)].

Ltac solve_TC T :=
  apply (decide_TC_spec _ (TC_param T));
  native_cast_no_check (eq_refl true).






















































Lemma tm65: ~halts (TM_from_str "1RB0LE_0RC0RA_0LD1LF_1LA0LD_1LD0LC_0LB---") c0.
Proof. solve_TC 10567412334%N. Time Qed.
