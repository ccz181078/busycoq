(* FAR reformulation of Dahoas's proof in PR #123. The seed language
   is built from the left checkpoints in the original proof. *)
From BusyCoq Require Import Individual62 CTL HashTable Helper.
From Coq Require Import List NArith String PrimInt63.
Require Uint63.
Import ListNotations.

Module PR123.

(* The mirror of 1RB0LD_1LC0RE_---1LD_1LE1LA_1RA0LF_1LC1RE. *)
Definition tm := Eval compute in (TM_from_str "1LB0RD_1RC0LE_---1RD_1RE1RA_1LA0RF_1RC1LE").

Module DH := DHTMFromTM BB62.

Module RightDFA <: CTLCtx Uint63_K DH.TMCtx.

Local Open Scope uint63_scope.
Local Notation int := Uint63.int.
Local Notation bit := Uint63.bit.
Local Infix "shl" := Uint63.lsl (at level 30, no associativity).
Local Infix "shr" := Uint63.lsr (at level 30, no associativity).
Local Infix "land" := Uint63.land (at level 40, left associativity).
Local Infix "lor" := Uint63.lor (at level 40, left associativity).
Local Infix "=?" := Uint63.eqb (at level 70, no associativity).

(* In the original left tape, the near-first tokens are f = 1 and t = 01.
   These are the irreducible checkpoints, read far to near, encoded as
   a leading 1 followed by bits f = 0, t = 1. *)
Definition seeds : list int :=
  [2085; 8489; 16901; 16961; 17553; 34821; 37381; 49729;
   135689; 135713; 139281; 140449; 147497; 165009; 271361;
   271625; 294977; 299141; 397857; 397889; 589961; 795649;
   795721; 795785; 795913; 1114273; 1179905; 1320097; 1591553;
   2101769; 2359841; 2393129; 3183137; 4203593; 4784769; 4792385;
   6366209; 6366281; 8914209; 9439265; 9439745; 12732449;
   12732929; 19139145; 19169609; 21121153; 25465121; 33628169;
   33628745; 37758977; 50929673; 50931713; 67257473; 101860481;
   101863553].

Definition mem_seed (q : int) := existsb (Uint63.eqb q) seeds.
Definition trie (q b : int) :=
  if q =? 0 then 0 else
  let q' := (q shl 1) lor b in
  let n := Uint63.head0 q' in
  if existsb (fun s => let m := Uint63.head0 s in
    if Uint63.leb m n then (s shr Uint63.sub n m) =? q' else false) seeds
  then q' else 0.

Definition flag (b : bool) (v : int) : int := if b then v else 0.

(* D is the least language containing seeds and satisfying
     u in D   => ff u, tf u in D
     f u in D => ft u in D.
   Bits 1..3 classify D, f^{-1}D, fD.
   Bit 0 records whether the uncommitted token is t rather than f.
   Values 0 and 1 stand for blank and for a malformed token encoding. *)
Definition push_bit (x b : int) : int :=
  if x =? 0 then (if b =? 0 then 0 else 48) else
  if x =? 1 then 1 else
  if b =? 0 then (if bit x 0 then 1 else x lor 1) else
  let q := trie (x shr 5) (x land 1) in
  let is_seed_f := mem_seed (q shl 1) in
  (q shl 5) lor 16 lor
    (if bit x 0 then
       flag (mem_seed q || bit x 3) 2 lor flag (is_seed_f || bit x 2) 4
     else
       flag (bit x 2) 2 lor flag (is_seed_f || bit x 1) 4 lor flag (bit x 1) 8).

Definition config_t := unit.
Definition global_state_t := unit.
Definition global_state_init (x : config_t) := x.
Definition dfa_state_0 : int := 0.

(* The low nine bits are the exact near end. The high bits are the
   checkpoint-language automaton on the part below those nine bits. *)
Definition dfa_trans (x : int) (b : BB62.Sym) (_ : dir)
    (s : global_state_t) : int * global_state_t :=
  ((push_bit (x shr 9) ((x shr 8) land 1) shl 9) lor
   ((x shl 1) land 511) lor (match b with S0 => 0 | S1 => 1 end), s).

End RightDFA.

Module Check := FAR Uint63_K DH.TMCtx RightDFA.

Theorem nonhalt: ~halts tm c0.
Proof.
  rewrite halts_halts'. apply DH.map_nonhalt.
  rewrite <- Check.TM.halts_halts'.
  apply (Check.FAR_decide_nonhalt_spec _ tt 65536%N 400000%N 400000%N).
  native_check_eq.
Qed.

End PR123.
