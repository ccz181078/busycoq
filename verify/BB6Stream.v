(* BB(6) machine 106785. After 43,056,149 certified trips a 288-cell
   left prefix suffices. Another 607,067,261 trips restore that same
   prefix, the C entry, and the right stream contract. *)
From BusyCoq Require Import Individual62 BB6StreamEngine
  BB6StreamTrace01 BB6StreamTrace02 BB6StreamTrace03 BB6StreamTrace04
  BB6StreamTrace05 BB6StreamTrace06 BB6StreamTrace07 BB6StreamTrace08
  BB6StreamTrace09 BB6StreamTrace10 BB6StreamTrace11 BB6StreamTrace12
  BB6StreamTrace13 BB6StreamTrace14 BB6StreamTrace15 BB6StreamTrace16
  BB6StreamTrace17 BB6StreamTrace18 BB6StreamTrace19 BB6StreamTrace20
  BB6StreamTrace21 BB6StreamTrace22 BB6StreamTrace23 BB6StreamTrace24
  BB6StreamTrace25 BB6StreamTrace26.
From Coq Require Import String.
Import Stream106785.
Local Close Scope sym_scope.
Local Open Scope nat_scope.
Local Opaque table
  initial w01 w02 w03 w04 w05 w06 w07 w08
  w09 w10 w11 w12 w13 w14 w15 w16 w17
  w18 w19 w20 w21 w22 w23 w24 w25 w26.

Module M106785.
Definition tm := Eval compute in
  (TM_from_str "1RB1LD_1RC0RC_1LD0RE_0LB0LA_0RF1LA_---1RC").

Lemma early : section 2 721 initial w01 = true.
Proof. vm_check_eq. Qed.

Lemma prefix : leads initial w03.
Proof.
  eapply leads_trans; [exact (section_ok _ _ _ _ early)|].
  eapply leads_trans; [exact (section_ok _ _ _ _ stream106785_01)|].
  exact (section_ok _ _ _ _ stream106785_02).
Qed.

Lemma period : leads w03 w03.
Proof.
  eapply leads_trans; [exact (section_ok _ _ _ _ stream106785_03)|].
  eapply leads_trans; [exact (section_ok _ _ _ _ stream106785_04)|].
  eapply leads_trans; [exact (section_ok _ _ _ _ stream106785_05)|].
  eapply leads_trans; [exact (section_ok _ _ _ _ stream106785_06)|].
  eapply leads_trans; [exact (section_ok _ _ _ _ stream106785_07)|].
  eapply leads_trans; [exact (section_ok _ _ _ _ stream106785_08)|].
  eapply leads_trans; [exact (section_ok _ _ _ _ stream106785_09)|].
  eapply leads_trans; [exact (section_ok _ _ _ _ stream106785_10)|].
  eapply leads_trans; [exact (section_ok _ _ _ _ stream106785_11)|].
  eapply leads_trans; [exact (section_ok _ _ _ _ stream106785_12)|].
  eapply leads_trans; [exact (section_ok _ _ _ _ stream106785_13)|].
  eapply leads_trans; [exact (section_ok _ _ _ _ stream106785_14)|].
  eapply leads_trans; [exact (section_ok _ _ _ _ stream106785_15)|].
  eapply leads_trans; [exact (section_ok _ _ _ _ stream106785_16)|].
  eapply leads_trans; [exact (section_ok _ _ _ _ stream106785_17)|].
  eapply leads_trans; [exact (section_ok _ _ _ _ stream106785_18)|].
  eapply leads_trans; [exact (section_ok _ _ _ _ stream106785_19)|].
  eapply leads_trans; [exact (section_ok _ _ _ _ stream106785_20)|].
  eapply leads_trans; [exact (section_ok _ _ _ _ stream106785_21)|].
  eapply leads_trans; [exact (section_ok _ _ _ _ stream106785_22)|].
  eapply leads_trans; [exact (section_ok _ _ _ _ stream106785_23)|].
  eapply leads_trans; [exact (section_ok _ _ _ _ stream106785_24)|].
  eapply leads_trans; [exact (section_ok _ _ _ _ stream106785_25)|].
  exact (section_ok _ _ _ _ stream106785_26).
Qed.

Theorem nonhalt : ~halts tm c0.
Proof. exact (criterion w03 prefix period). Qed.
End M106785.
Print Assumptions M106785.nonhalt.
