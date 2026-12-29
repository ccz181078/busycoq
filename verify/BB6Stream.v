(* BB(6) #106785, PR #169. After 43,056,149 trips the same 288-cell
   condition returns every 607,067,261 trips. *)
From BusyCoq Require Import Individual62 BB6StreamEngine
  BB6StreamTrace00 BB6StreamTrace01 BB6StreamTrace02 BB6StreamTrace03
  BB6StreamTrace04 BB6StreamTrace05 BB6StreamTrace06.
From Coq Require Import String.
Import Stream106785.

Module M106785.
Definition tm := Eval compute in (TM_from_str "1RB1LD_1RC0RC_1LD0RE_0LB0LA_0RF1LA_---1RC").
Theorem nonhalt : ~halts tm c0.
Proof.
  apply (criterion w3 link0).
  exact (together _ _ _ link1
    (together _ _ _ link2
    (together _ _ _ link3
    (together _ _ _ link4
    (together _ _ _ link5
    link6))))).
Qed.
End M106785.
Print Assumptions M106785.nonhalt.
