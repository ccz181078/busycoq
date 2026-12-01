(* FAR reformulation of the recursive B/C proof, on the original machine. *)
From BusyCoq Require Import Individual62 CTL HashTable Helper.
From Coq Require Import List ZArith String PrimInt63.
Require Uint63.
Import ListNotations.

Definition tm := Eval compute in (TM_from_str "1RB0LC_0LA1RD_1LA0RE_1RE0RF_1LF---_1LB1RF").

Module DH := DHTMFromTM BB62.

Module RightDFA <: CTLCtx Uint63_K DH.TMCtx.

Local Open Scope uint63_scope.
Local Notation int := Uint63.int.
Local Infix "shl" := Uint63.lsl (at level 30, no associativity).
Local Infix "shr" := Uint63.lsr (at level 30, no associativity).
Local Infix "land" := Uint63.land (at level 40, left associativity).
Local Infix "lor" := Uint63.lor (at level 40, left associativity).
Local Infix "=?" := Uint63.eqb (at level 70, no associativity).

(* Right continuations are classified by the left words admissible at
   return. The three operations pull such a class back through f, t,
   or a normalized B call, where f=1 and t=10 are near-first left tokens.
   In generating the classes, the odd t-run followed by ft needs its own
   contract: B(t^(2k+1) ft Sd) is contained in f^(2k+1) tt Sd, where Sd
   is the invariant language at the outermost return.
   Only entries used by FAR are needed; the check below is on raw steps. *)
Definition pre_f : list int :=
  [28;0;0;10;0;31;13;0;32;29;22;20;34;18;27;36;37;0;0;33;
   23;6;11;30;0;0;0;0;9;0;27;0;19;7;35;0;0;16].
Definition pre_t : list int :=
  [1;9;3;8;0;11;0;20;0;6;0;0;0;7;0;27;0;2;5;0;
   19;12;16;0;0;26;25;15;0;14;24;22;0;10;0;13;0;4].
Definition pre_B : list int :=
  [0;0;0;0;0;0;0;8;0;5;0;4;0;0;0;0;25;0;10;0;
   17;0;0;18;0;0;0;23;2;12;21;0;0;9;0;0;0;15].

Definition as_nat x := Z.to_nat (Uint63.to_Z x).
Definition lookup tab x := nth (as_nat x) tab 0.
Definition through_f n := Nat.iter (as_nat n) (lookup pre_f).

(* Read from the outer end of the right tape. z=1 means that the zero
   after 1^n is pending: the next cell tells whether it closes a buffer
   word or separates two continuations. n >= 7 is kept modulo 2. *)
Definition push (x b : int) : int :=
  let z := x land 3 in
  let n := (x shr 2) land 15 in
  let s := x shr 6 in
  if b =? 0 then
    if (x =? 0) || (z =? 2) then x else
    if z =? 1 then (lookup pre_B (through_f n s) shl 6) lor 2
    else x lor 1
  else
    let s := if z =? 1 then lookup pre_t (through_f (Uint63.sub n 1) s) else s in
    let n := if z =? 0 then (if n =? 8 then 7 else Uint63.add n 1) else 1 in
    (s shl 6) lor (n shl 2).

Definition config_t := unit.
Definition global_state_t := unit.
Definition global_state_init (x : config_t) := x.
Definition dfa_state_0 : int := 0.

(* Delay the last (nearest) bit to distinguish a pop at a frame edge. *)
Definition dfa_trans (x : int) (b : BB62.Sym) (_ : dir)
    (s : global_state_t) : int * global_state_t :=
  ((push (x shr 1) (x land 1) shl 1) lor (match b with S0 => 0 | S1 => 1 end), s).

End RightDFA.

Module Check := FAR Uint63_K DH.TMCtx RightDFA.

Theorem nonhalt: ~halts tm c0.
Proof.
  rewrite halts_halts'. apply DH.map_nonhalt.
  rewrite <- Check.TM.halts_halts'.
  apply (Check.FAR_decide_nonhalt_spec _ tt 512%N 10000%N 10000%N).
  native_check_eq.
Qed.
