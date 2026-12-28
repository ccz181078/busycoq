Require Import List.
From BusyCoq Require Import Individual62.
Require Import NArith.
From BusyCoq Require Import TC62.

Definition TC_param (T:N) := [([T],O)].

Ltac solve_TC T :=
  apply (decide_TC_spec _ (TC_param T));
  native_cast_no_check (eq_refl true).


















































Lemma tm61: ~halts (TM_from_str "1RB0LC_0RC0RA_1LD0RB_1LE1LF_0LA0LB_1RA---") c0.
Proof. solve_TC 6192366131%N. Time Qed.




