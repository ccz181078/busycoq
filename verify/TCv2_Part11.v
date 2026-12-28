Require Import List.
From BusyCoq Require Import Individual62.
Require Import NArith.
From BusyCoq Require Import TC62.

Definition TC_param (T:N) := [([T],O)].

Ltac solve_TC T :=
  apply (decide_TC_spec _ (TC_param T));
  native_cast_no_check (eq_refl true).

















































Lemma tm60: ~halts (TM_from_str "1RB1RF_0RC0RD_1LD0RE_0LE0LC_1RA0LD_1LC---") c0.
Proof. solve_TC 6216023989%N. Time Qed.





