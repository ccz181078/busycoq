From BusyCoq Require Import Individual62.
Require Import Lia.
Require Import ZArith.
Require Import String.
From BusyCoq Require Import CubicCap.
From BusyCoq Require Import CubicCup.

Ltac solve_halt :=
  match goal with
  | |- _ = ?x => native_cast_no_check (eq_refl x)
  end.

Definition tm1 := Eval compute in (TM_from_str "1RB0LC_1LA1RB_1RD1LC_1RE1RF_---0LC_1RD0RB").
Lemma halt1:halts tm1 c0.
Proof.
  apply (Cert_WF_halt WF1 750000000).
  solve_halt.
Time Qed.

Definition tm2 := Eval compute in (TM_from_str "1RB0LC_1LA1RB_1RD1LC_1RE1RF_---0LC_0RC0RB").
Lemma halt2:halts tm2 c0.
Proof.
  apply (Cert_WF_halt WF2 750000000).
  solve_halt.
Time Qed.

Definition tm3 := Eval compute in (TM_from_str "1RB0LC_1LA1RB_1RD1LC_1RA1RE_0RF0RB_---1LC").
Lemma halt3:halts tm3 c0.
Proof.
  apply (Cert_WF_halt WF3 750000000).
  solve_halt.
Time Qed.





Definition tm8 := Eval compute in (TM_from_str "1RB1LA_1RC1RC_1RD0RD_1LE1RD_1RF0LA_---1RE").
Lemma halt8:halts tm8 c0.
Proof.
  apply (Cert_WF_halt WF8 750000000).
  solve_halt.
Time Qed.


Definition tm10 := Eval compute in (TM_from_str "1LB1RA_1RB0LC_1RD1LC_1RF1RE_1LA0RA_---1RD").
Lemma halt10:halts tm10 c0.
Proof.
  apply (Cert_WF_halt WF10 750000000).
  solve_halt.
Time Qed.


Definition tm12 := Eval compute in (TM_from_str "1LB1RA_1RB0LC_1RD1LC_1RF1RE_1RA0RA_---0RC").
Lemma halt12:halts tm12 c0.
Proof.
  apply (Cert_WF_halt WF12 750000000).
  solve_halt.
Time Qed.









Definition tm21 := Eval compute in (TM_from_str "1RB1LA_1LC1RE_1LD1RC_1RF0LA_1RD0RC_---1RE").
Lemma halt21:halts tm21 c0.
Proof.
  apply (Cert_WF_halt WF21 750000000).
  solve_halt.
Time Qed.






Definition tm35 := Eval compute in (TM_from_str "1RB1LA_0RC1RE_1LD0LA_0LA---_1RC0RF_1LA0RC").
Lemma halt35:halts tm35 c0.
Proof.
  apply (Cert_WF_halt WF35 750000000).
  solve_halt.
Time Qed.
