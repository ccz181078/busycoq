From Coq Require Import List String.
From BusyCoq Require Import Individual62 S2Core S2Trees S2Cast Enumerate62Data.
Import ListNotations TNF62Data.
Local Open Scope string_scope.
Local Close Scope sym_scope.
From BusyCoq Require Bouncer_v4 CPS_LRU_v4 NG_v1_Part04 RWLAccHaltv2_First RWLAccHaltv3_Part03 RWLAccHaltv3_Part04.
Lemma tree15239 : Known (TM_from_str "1RB0RF_1RC---_0LD1RA_---0LE_1RA1LE_1LC1RF").
Proof.
  apply (expand_root (slot RWLAccHaltv2_First.tm80)). intros [[[] []] []].
  - exact (forever (neg NG_v1_Part04.nonhalt13743)).
  - exact (forever (neg CPS_LRU_v4.nonhalt69201)).
  - exact (forever (neg CPS_LRU_v4.nonhalt69222)).
  - exact (forever (neg CPS_LRU_v4.nonhalt69230)).
  - exact (forever (neg CPS_LRU_v4.nonhalt69200)).
  - exact (forever (neg CPS_LRU_v4.nonhalt69209)).
  - exact (one (at_slot (slot RWLAccHaltv2_First.tm76)) eq_refl).
  - exact (forever (neg NG_v1_Part04.nonhalt13739)).
  - exact (one (at_slot (slot RWLAccHaltv2_First.tm77)) eq_refl).
  - exact (one (at_slot (slot RWLAccHaltv2_First.tm78)) eq_refl).
  - exact (forever (neg CPS_LRU_v4.nonhalt69224)).
  - exact (forever (neg CPS_LRU_v4.nonhalt69203)).
  - exact (forever (neg NG_v1_Part04.nonhalt13742)).
  - exact (forever (neg CPS_LRU_v4.nonhalt69215)).
  - exact (forever (neg CPS_LRU_v4.nonhalt69229)).
  - exact (forever (neg CPS_LRU_v4.nonhalt69211)).
  - exact (forever (neg CPS_LRU_v4.nonhalt69227)).
  - exact (forever (neg CPS_LRU_v4.nonhalt69216)).
  - exact (forever (neg CPS_LRU_v4.nonhalt69220)).
  - exact (forever (neg CPS_LRU_v4.nonhalt69212)).
  - exact (forever (neg CPS_LRU_v4.nonhalt69226)).
  - exact (one (at_slot (slot RWLAccHaltv2_First.tm84)) eq_refl).
  - exact (forever (neg CPS_LRU_v4.nonhalt69228)).
  - exact (forever (neg CPS_LRU_v4.nonhalt69213)).
Qed.
Lemma tree15676 : Known (TM_from_str "1RB0LA_1RC1RD_1LB1RA_---0RE_1LF0RC_1LA---").
Proof.
  apply (expand_root (slot RWLAccHaltv3_Part03.tm687)). intros [[[] []] []].
  - exact (forever (neg NG_v1_Part04.nonhalt13745)).
  - exact (forever (neg NG_v1_Part04.nonhalt13757)).
  - exact (forever (neg NG_v1_Part04.nonhalt13752)).
  - exact (forever (neg NG_v1_Part04.nonhalt13753)).
  - exact (forever (neg NG_v1_Part04.nonhalt13750)).
  - exact (one (at_slot (slot RWLAccHaltv3_Part04.tm733)) eq_refl).
  - exact (forever (neg NG_v1_Part04.nonhalt13760)).
  - exact (forever (neg NG_v1_Part04.nonhalt13755)).
  - exact (forever (neg NG_v1_Part04.nonhalt13748)).
  - exact (forever (neg NG_v1_Part04.nonhalt13751)).
  - exact (forever (neg NG_v1_Part04.nonhalt13744)).
  - exact (one (at_slot (slot RWLAccHaltv3_Part04.tm734)) eq_refl).
  - exact (forever (neg NG_v1_Part04.nonhalt13754)).
  - exact (forever (neg NG_v1_Part04.nonhalt13756)).
  - exact (forever (neg NG_v1_Part04.nonhalt13747)).
  - exact (forever (neg NG_v1_Part04.nonhalt13758)).
  - exact (forever (neg NG_v1_Part04.nonhalt13746)).
  - exact (one (at_slot (slot RWLAccHaltv3_Part04.tm735)) eq_refl).
  - exact (forever (neg NG_v1_Part04.nonhalt13759)).
  - exact (forever (neg NG_v1_Part04.nonhalt13749)).
  - exact (forever (neg NG_v1_Part04.nonhalt13761)).
  - exact (forever (neg NG_v1_Part04.nonhalt13762)).
  - exact (one (pos Bouncer_v4.TM1.halt) eq_refl).
  - exact (one (at_slot (slot RWLAccHaltv3_Part04.tm736)) eq_refl).
Qed.
