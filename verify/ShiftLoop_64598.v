(* BB6 #64598 never halts. The head works in a small irregular zone and makes one trip per
   round through the left side of the tape, which moves 5 cells away each time. From about
   round 4,014,000 on the zone returns to the same picture every 3,263,202 rounds.
   The check starts from blank tape, enters the loop at about round 4,050,000 and goes round
   it once: 8.3 * 10^9 steps outside the noted trips, 11 minutes. *)
From BusyCoq Require Import Individual62 ShiftLoop.
From Coq Require Import String List NArith.
Import ListNotations.
Close Scope sym.

Module M64598.
Definition tm := Eval compute in
  (TM_from_str "1RB0LD_1RC0RD_1LA0RC_1RE1LB_1LF0LA_---0LE").

Definition T (q : Q) (b : Sym) : act := match q, b with
  | A, S0 => Come S1 B | A, S1 => Go S0 D
  | B, S0 => Come S1 C | B, S1 => Come S0 D
  | C, S0 => Go S1 A   | C, S1 => Come S0 C
  | D, S0 => Come S1 E | D, S1 => Go S1 B
  | E, S0 => Go S1 F   | E, S1 => Go S0 A
  | F, S0 => Stop      | F, S1 => Go S0 E end.

(* Trips that can be noted start in state A in front of 101. *)
Fixpoint fits (u : list Sym) x := match u, x with
  | [], _ => true
  | b :: v, Cell c y => if sym_eqb b c then fits v y else false
  | _, Note _ _ _ y => fits u y
  | _, _ => false end.
Definition cond (q : Q) x := match q with A => fits [S1; S0; S1] x | _ => false end.
Definition fuel := Nat.pow 2 20.

Theorem nonhalt : ~ halts tm c0.
Proof.
  apply (check_ok tm true T) with (gap := 40) (fuel := fuel) (shift := 5) (cond := cond)
    (k := 1000) (j := 300) (k1 := 2547697%N) (r1 := 622%N) (k2 := 2053379%N) (r2 := 657%N).
  - now intros [] [].
  - vm_cast_no_check (eq_refl true).
Time Qed.
End M64598.
Print Assumptions M64598.nonhalt.
