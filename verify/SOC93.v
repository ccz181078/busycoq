(* SOC93. DennisKoshta's gap recursion (PR #156), compiled to a
   one-sided automaton. Use the mirror to put the gap list on the right. *)
From BusyCoq Require Import Individual62 CTL HashTable Helper.
From Coq Require Import List ZArith String PrimInt63.
Require Uint63.
Import ListNotations.

Module TM93.
Definition tm := Eval compute in (TM_from_str "1LB0LD_1RC1LE_0RD1RC_1LA0RA_1LF0LC_---1LA").

Module DH := DHTMFromTM BB62.
Module Gaps <: CTLCtx Uint63_K DH.TMCtx.

(* push a t adds a run of a ones to class t. The 45 rows reduce to
   eight patterns with one parameter u (a=1). Missing entries go to 6. *)
Definition push a t :=
  let u := nth t
    [2;7;10;14;17;18;17;19;22;23;17;27;28;29;30;31;17;32;33;17;34;32;17;
     19;35;36;37;38;32;39;13;30;40;41;38;19;42;43;39;44;44;44;43;37;43] 6 in
  let k := nth t
    [0;1;2;3;3;2;2;4;2;1;5;3;3;2;2;3;2;2;2;4;3;2;2;
     4;1;3;2;2;6;2;4;2;2;2;2;4;2;7;4;7;7;7;4;7;7] 0 in
  nth a (match k with
         | 0 => [1;u;3;4;5]
         | 1 => [1;u;3;4;8]
         | 2 => [9;u;11;12;13]
         | 3 => [1;u;15;12;16]
         | 4 => [9;u;20;12;21]
         | 5 => [24;u;25;12;26]
         | 6 => [9;u;11;12;13;29;6;18]
         | _ => [24;u;25;12;26;29;6;18]
         end) 6.

Import Uint63 (int, bit, lsr, lsl, land, lor, eqb, add, of_Z, to_Z).
Local Open Scope uint63_scope.
Definition config_t := unit.
Definition global_state_t := unit.
Definition global_state_init (x:unit) := x.
Definition dfa_state_0 : int := 0.
Definition nat_of x := Z.to_nat (to_Z x).

(* Read from the far end, delaying the three nearest bits. Above them
   keep the unfinished run length (saturated at 8), then the gap class. *)
Definition dfa_trans (x:int) (b:BB62.Sym) (_:dir) (s:unit) :=
  let u := lsr x 3 in
  let n := land u 15 in
  let v := if bit x 2 then if eqb n 8 then u else add u 1
           else if eqb u 0 then 0 else
             let q := push (nat_of n) (nat_of (lsr u 4)) in
             lsl (of_Z (Z.of_nat q)) 4 in
  let bits := land (lsl x 1) 7 in
  (lor (lsl v 3) (match b with S0 => bits | S1 => add bits 1 end),s).
End Gaps.

Module Check := FAR Uint63_K DH.TMCtx Gaps.
Theorem nonhalt: ~halts tm c0.
Proof.
  rewrite halts_halts'. apply DH.map_nonhalt.
  rewrite <- Check.TM.halts_halts'.
  apply (Check.FAR_decide_nonhalt_spec _ tt 4096%N 150000%N 150000%N).
  vm_check_eq.
Qed.
End TM93.
