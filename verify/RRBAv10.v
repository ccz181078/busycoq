From BusyCoq Require Import Individual62.
From BusyCoq Require Import RRBA.
From BusyCoq Require Import TMAddOneSymbol.
Module BB62' := TMAddOneSymbolCtx BB62.
Module RRBA62 := RRBA BB62'.
Module BB62'spec := TMAddOneSymbol BB62.
Require Import NArith.
Require Import String.


Ltac solve_loop1'' min_b n_skip k T :=
  rewrite halts_halts';
  apply BB62'spec.from_nonhalt;
  rewrite <-RRBA62.TM.halts_halts';
  apply (RRBA62.decide_loop1_spec' _ (min_b,8%nat) n_skip k T).
Ltac solve_loop1' n_skip k T := solve_loop1'' 8 n_skip k T.
Ltac solve_loop1_0 T := solve_loop1' 1%nat O T; native_cast_no_check (eq_refl true).
Ltac solve_loop1 := solve_loop1_0 1000%N.

Close Scope sym.


Lemma tm59: ~halts (TM_from_str "1RB1LB_1LC0RD_0RD1LA_---1RE_0LF1RB_0LA1LF") c0.
Proof. solve_loop1. Time Qed.


Lemma tm80: ~halts (TM_from_str "1RB1LC_1LA1LE_1RD---_0LF1RE_1LB0RD_1LF0LB") c0.
Proof. solve_loop1. Time Qed.

Lemma tm84: ~halts (TM_from_str "1RB1LF_0LC0RA_1RE1LD_1LE---_1RA0RC_0LA0LE") c0.
Proof. solve_loop1. Time Qed.


Lemma tm90: ~halts (TM_from_str "1RB0LC_1LC0RA_1LA1LD_0LE---_0RE0RF_1RE1LB") c0.
Proof. solve_loop1. Time Qed.

Lemma tm91: ~halts (TM_from_str "1RB1RC_1LA1RF_1RA0LD_0RE1LC_1RE0RA_1LD---") c0.
Proof. solve_loop1. Time Qed.

Lemma tm132: ~halts (TM_from_str "1RB1RC_1LA1RE_1RA0LD_0RE1LC_1LD1RF_---0RA") c0.
Proof. solve_loop1. Time Qed.

Lemma tm134: ~halts (TM_from_str "1RB1LC_1LA1LE_1RD1LF_0LC1RE_1LB0RD_---0LB") c0.
Proof. solve_loop1. Time Qed.

Lemma tm147: ~halts (TM_from_str "1RB1LE_1LC0RA_1RA0RD_1RF1LB_0LA0LC_---0RD") c0.
Proof. solve_loop1. Time Qed.

Lemma tm158: ~halts (TM_from_str "1RB---_1LC0LF_1LE1RD_0RC0RB_0RF0LC_1LB1RA") c0.
Proof. solve_loop1. Time Qed.
