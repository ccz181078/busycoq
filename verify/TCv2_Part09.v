Require Import List.
From BusyCoq Require Import Individual62.
Require Import NArith.
From BusyCoq Require Import TC62.

Definition TC_param (T:N) := [([T],O)].

Ltac solve_TC T :=
  apply (decide_TC_spec _ (TC_param T));
  native_cast_no_check (eq_refl true).













































Lemma tm56: ~halts (TM_from_str "1RB0LE_1RC1RF_0RD0RE_1LE0RA_0LA0LD_1LD---") c0.
Proof. solve_TC 5265081255%N. Time Qed.









