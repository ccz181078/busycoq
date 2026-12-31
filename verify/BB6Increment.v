From Coq Require Import List String.
From BusyCoq Require Import Individual62 S2Core.
Import ListNotations.
Local Open Scope string_scope.
Local Close Scope sym_scope.

(* The order is independent of the current final holdouts.  Each of these
   representatives has just one undefined transition; no subtree premise. *)
Definition stage3_increment := [
  "1RB0RC_0LC0LB_0LD1LC_0LE1LA_0LF---_1RF1RA";
  "1RB1LF_0LC0RA_0LE1RD_1RC---_1LA0LA_0LA0LB";
  "1RB1LE_1LC1RD_1LA0LB_0RB0RC_0LF1LC_---0LB";
  "1RB1LC_1LC1RD_1LA0LB_0RB1RE_1RF0RA_---0RC";
  "1RB0LF_1RC1RA_0RD0RB_1LE---_0LA1LE_1RD1LA";
  "1RB---_0RC0RD_1LD1RB_0LE0LC_1RA0LF_1LD1LE"].
Definition IncrementDecided :=
  Forall (fun s => Dec (TM_from_str s)) stage3_increment.

Definition Correct (l : list string) :=
  Forall (fun s => Known (TM_from_str s)) l ->
  forall tm, halts tm c0 \/ ~halts tm c0.

Lemma decided_at n (D:IncrementDecided)
    (e:Nat.ltb n (List.length stage3_increment) = true) :
  Dec (TM_from_str (List.nth n stage3_increment "")).
Proof.
  apply (proj1 (Forall_forall _ _) D).
  apply List.nth_In. now apply PeanoNat.Nat.ltb_lt.
Qed.
