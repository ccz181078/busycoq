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
Ltac solve_loop1 := solve_loop1_0 300%N.

Close Scope sym.

(* previously solved by MITMWFAR, but now we use RRBA(loop1) to solve them *)

Lemma tm63: ~halts (TM_from_str "1RB1LE_1LC1LF_0LC1RD_1RA0RB_---0RD_0LF0LE") c0.
Proof. solve_loop1. Time Qed.

Lemma tm158: ~halts (TM_from_str "1RB1RF_0LC1LD_1LC1LA_0LA1RE_---0RB_0RE0RF") c0.
Proof. solve_loop1. Time Qed.

Lemma tm167: ~halts (TM_from_str "1RB1LE_1LC1LF_1RA1RD_0RD0RB_---0LC_0LF0LE") c0.
Proof. solve_loop1. Time Qed.



Lemma tm465: ~halts (TM_from_str "1RB1RC_0RC1LE_1LD1LF_0RA0LD_---1RA_0LE0LF") c0.
Proof. solve_loop1. Time Qed.

Lemma tm554: ~halts (TM_from_str "1RB1RF_0LC0RB_1LD1LA_0LA1RE_---1LC_0RE0RF") c0.
Proof. solve_loop1. Time Qed.




Lemma tm730: ~halts (TM_from_str "1RB1LD_0RC1LA_0LD1LA_0LA1RE_---0RF_0RE0RB") c0.
Proof. solve_loop1. Time Qed.




Lemma tm806: ~halts (TM_from_str "1RB1LC_0LA0LC_1LA1RD_0RE0RF_0LC0RB_---0RD") c0.
Proof. solve_loop1. Time Qed.



Lemma tm904: ~halts (TM_from_str "1RB0LC_0LA1LC_1LA1RD_0RF0RE_0RB1LE_---0RD") c0.
Proof. solve_loop1. Time Qed.

Lemma tm987: ~halts (TM_from_str "1RB1LC_0LA0RD_1LA1RE_0LC1LD_0RF0RE_---0RB") c0.
Proof. solve_loop1. Time Qed.

Lemma tm1329: ~halts (TM_from_str "1RB1LF_1LC1RA_0RB0LD_0RA0RE_0LC0LF_---0LE") c0.
Proof. solve_loop1. Time Qed.

Lemma tm1671: ~halts (TM_from_str "1RB1RE_1LC1LD_0RB0LC_0RA1LB_1RF1RA_1RD---") c0.
Proof. solve_loop1. Time Qed.

Lemma tm1733: ~halts (TM_from_str "1RB1RC_0LA0RB_0LD1RA_1LA1LE_1LF1LD_1LC---") c0.
Proof. solve_loop1. Time Qed.

Ltac solve_loop1 ::= solve_loop1_0 1000%N.

Lemma tm1888: ~halts (TM_from_str "1RB---_0RC1LD_1RD1RF_1LE1LB_0RD0LE_1RA1RC") c0.
Proof. solve_loop1. Time Qed.

Lemma tm2195: ~halts (TM_from_str "1RB0LF_1RC1RE_1LD1LA_---1LC_1RA0RB_0LB1LB") c0.
Proof. solve_loop1_0 2000%N. Time Qed.
