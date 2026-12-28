Require Import List.
From BusyCoq Require Import Individual62.
Require Import NArith.
From BusyCoq Require Import TC62.

Definition TC_param (T:N) := [([T],O)].

Ltac solve_TC T :=
  apply (decide_TC_spec _ (TC_param T));
  native_cast_no_check (eq_refl true).

























Lemma tm29: ~halts (TM_from_str "1RB0RB_1RC1RA_1LD1RE_1LA0LE_0LD0RF_1LE---") c0.
Proof. solve_TC 2580144959%N. Time Qed.

Lemma tm30: ~halts (TM_from_str "1RB1RF_0RC1RA_1LD0RE_0LE0LC_1RA0LD_1LC---") c0.
Proof. solve_TC 3686017381%N. Time Qed.




























