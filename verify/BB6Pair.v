(* Non-halting from the blank tape for two BB(6) representatives of
   the 2026-12-25 list. Proof by BGGBacioiuC with AI assistance.

   The mirror observation and the earlier finite climb analysis are in
   https://github.com/fractal-geometry-explorer/busy-beaver-explorer/pull/327
   and the entries for both tables in that repository. We use a local
   suffix return in the spirit of SuffixReturn.v (machine 151599).

   The first 1000 visits use BB6PairLoop. The 32 sections together check
   the next 5,599,999,000 visits. The same 122 bits at the foot of the
   reserve suffice for every subsequent 50-visit return. *)
From BusyCoq Require Import Individual62 BB6PairLoop BB6PairEngine
  BB6PairSound BB6PairEnds
  BB6PairTrace01 BB6PairTrace02 BB6PairTrace03 BB6PairTrace04
  BB6PairTrace05 BB6PairTrace06 BB6PairTrace07 BB6PairTrace08
  BB6PairTrace09 BB6PairTrace10 BB6PairTrace11 BB6PairTrace12
  BB6PairTrace13 BB6PairTrace14 BB6PairTrace15 BB6PairTrace16
  BB6PairTrace17 BB6PairTrace18 BB6PairTrace19 BB6PairTrace20
  BB6PairTrace21 BB6PairTrace22 BB6PairTrace23 BB6PairTrace24
  BB6PairTrace25 BB6PairTrace26 BB6PairTrace27 BB6PairTrace28
  BB6PairTrace29 BB6PairTrace30 BB6PairTrace31 BB6PairTrace32.
From Coq Require Import String.
Import Tiles Sound Ends.
Close Scope sym.
Open Scope string_scope.

Module PairCertificate.
Lemma initial : boot Trace01.input = true.
Proof. vm_compute; reflexivity. Qed.
Lemma final : reached Trace32.output = true.
Proof. vm_compute; reflexivity. Qed.

Theorem both : ~ halts Twins.other c0 /\ ~ halts Twins.tm c0.
Proof.
  apply (blank_to_first _ initial).
  apply (segment_ok _ _ _ _ Trace01.replay).
  apply (segment_ok _ _ _ _ Trace02.replay).
  apply (segment_ok _ _ _ _ Trace03.replay).
  apply (segment_ok _ _ _ _ Trace04.replay).
  apply (segment_ok _ _ _ _ Trace05.replay).
  apply (segment_ok _ _ _ _ Trace06.replay).
  apply (segment_ok _ _ _ _ Trace07.replay).
  apply (segment_ok _ _ _ _ Trace08.replay).
  apply (segment_ok _ _ _ _ Trace09.replay).
  apply (segment_ok _ _ _ _ Trace10.replay).
  apply (segment_ok _ _ _ _ Trace11.replay).
  apply (segment_ok _ _ _ _ Trace12.replay).
  apply (segment_ok _ _ _ _ Trace13.replay).
  apply (segment_ok _ _ _ _ Trace14.replay).
  apply (segment_ok _ _ _ _ Trace15.replay).
  apply (segment_ok _ _ _ _ Trace16.replay).
  apply (segment_ok _ _ _ _ Trace17.replay).
  apply (segment_ok _ _ _ _ Trace18.replay).
  apply (segment_ok _ _ _ _ Trace19.replay).
  apply (segment_ok _ _ _ _ Trace20.replay).
  apply (segment_ok _ _ _ _ Trace21.replay).
  apply (segment_ok _ _ _ _ Trace22.replay).
  apply (segment_ok _ _ _ _ Trace23.replay).
  apply (segment_ok _ _ _ _ Trace24.replay).
  apply (segment_ok _ _ _ _ Trace25.replay).
  apply (segment_ok _ _ _ _ Trace26.replay).
  apply (segment_ok _ _ _ _ Trace27.replay).
  apply (segment_ok _ _ _ _ Trace28.replay).
  apply (segment_ok _ _ _ _ Trace29.replay).
  apply (segment_ok _ _ _ _ Trace30.replay).
  apply (segment_ok _ _ _ _ Trace31.replay).
  apply (segment_ok _ _ _ _ Trace32.replay).
  exact (last_safe _ final).
Qed.
End PairCertificate.

Module M81504.
Definition tm := Eval compute in
  (TM_from_str "1RB1RA_0LC0RF_1LD1LC_1RE1LB_---0RA_1RF0RD").
Theorem nonhalt : ~ halts tm c0.
Proof. exact (proj2 PairCertificate.both). Qed.
End M81504.

Module M92364.
Definition tm := Eval compute in
  (TM_from_str "1RB1RA_1LC1RE_---0LD_1LE1LD_0RA0LF_1LF0LB").
Theorem nonhalt : ~ halts tm c0.
Proof. exact (proj1 PairCertificate.both). Qed.
End M92364.

Print Assumptions M81504.nonhalt.
Print Assumptions M92364.nonhalt.
