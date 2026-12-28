Require Import List.
From BusyCoq Require Import Individual62.
Require Import NArith.
From BusyCoq Require Import TC62.

Definition TC_param (T:N) := [([T],O)].

Ltac solve_TC T :=
  apply (decide_TC_spec _ (TC_param T));
  native_cast_no_check (eq_refl true).
































Lemma tm39: ~halts (TM_from_str "1RB1LC_0RC---_1LD0RE_0LA0LE_0LA0LF_0RC0LB") c0.
Proof. solve_TC 980943025%N. Time Qed.



Lemma tm46: ~halts (TM_from_str "1RB0RE_1LC0LC_1LD1LB_1RA1LE_0RA0LF_1RE---") c0.
Proof. solve_TC 2580145386%N. Time Qed.



















