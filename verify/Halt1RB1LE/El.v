(** The elements that read the word: a block or a run of the machine's counter, bit by bit.  The program. *)
From Coq Require Import NArith ZArith List Bool. Import ListNotations.

(** [F a]: a fresh block; [Op s]: an open run.  [ed] = ones below - 2 - zeros written early; [ep]: bits read and not used; [al]: nothing below. *)
Inductive en := F (a : N) | Op (s : N).
Record el := mkel { ee : en; ed : Z; ep : list bool; al : bool }.
Open Scope Z_scope.

Definition low (x : el) : Z := match ee x with
  | Op _ => 0
  | F a => let q := Z.of_N (a / 3) in let r := N.eqb (a mod 3) in
    -2 - 2 * q + (if r 0%N then 1 else 0) - (match ep x with [true] => if r 1%N then 0 else 1 | _ => 0 end) end.
Definition due x : nat := Z.to_nat (ed x - low x).
Definition norm x := let z := Z.max 0 (ed x - low x) in mkel (ee x) (ed x - z) (ep x) (al x).

Inductive action := Put (x : el) | Done (z : Z) (w : list bool) | Push (x y : el) | Bad.
Definition below (d : Z) (a : N) := match a with N0 => mkel (Op 0) d [false] false | _ => mkel (F (N.pred a)) d [] false end.
Definition G := [true; false; true; false; true; false; true; true].
Fixpoint copies (w : list bool) (n : nat) (l : list bool) := match n with O => l | S n => w ++ copies w n l end.
Notation zs n l := (copies [false] n l).

Definition act (x : el) (b : bool) : action := let '(mkel e d p al) := x in match p, b with
  | [], b => Put (mkel e d [b] al)
  | [false], b => Put (mkel e d [false; b] al)
  | [true], false => Put (mkel (match e with F a => F (N.succ a) | Op s => Op (N.succ s) end) d [] al)
  | [true], true => match e with F a => Put (mkel (F a) (d + 1) [true] false) | Op s => Done (d + 1) (true :: copies [false; true] (S (N.to_nat s)) []) end
  | [false; false], true => Put (mkel (match e with F a => F (N.succ a) | Op s => Op (N.succ s) end) d [true] al)
  | [false; false], false => match e with
      | F 0 => if al then Put (mkel (F 0) (d + 3) [true] false) else Done (d + 1) [true; false; true; false; true; true; true]
      | F 1 => Done (d + 2) G
      | F a => Push (mkel (F 0) 1 [true] false) (below (d + 2) (a - 2))
      | Op 0 => Done d [true; true; true; true; true]
      | Op 1 => Done (d + 2) [true; false; true; true; true]
      | Op _ => Bad end
  | [false; true], false => match e with F a => Push (mkel (F 0) (-1) [] false) (below (d + 1) a) | Op 0 => Put (mkel (F 0) d [] false) | Op _ => Bad end
  | _, _ => Bad end.

(** [x] reads the bits [u]: what is written, and the elements that are left. *)
Fixpoint feedX (f : nat) (x : el) (u : list bool) : option (list bool * list el) := match u with [] => Some ([], [x]) | b :: u =>
  match f with O => None | S f => match act x b with
  | Put x' => match feedX f (norm x') u with Some (o, c) => Some (zs (due x') o, c) | None => None end
  | Done z w => if 0 <=? z then Some (zs (Z.to_nat z) (w ++ u), []) else None
  | Bad => None
  | Push x' y => match feedX f (norm x') u with None => None | Some (v, c) =>
      match feedX f (norm y) (zs (due x') v) with None => None | Some (o, c') => Some (zs (due y) o, c ++ c') end end end end end.
Fixpoint feedC (f : nat) (c : list el) (u : list bool) : option (list bool * list el) := match c, u with
  | [], _ => Some (u, []) | _, [] => Some ([], c)
  | x :: c, _ => match feedX f x u with None => None | Some (o, a) =>
      match feedC f c o with None => None | Some (o, b) => Some (o, a ++ b) end end end.

(** The counter that stands at [k], one bit into its next letter. *)
Definition ctr (k : N) := mkel (F (3 * k)) (-2 - 2 * Z.of_N k) [true] false.
Definition x0 := mkel (F 0) (-2) [] true.
Definition letter (b : bool) := if b then G else [false; false; false; false].
Definition text (l : list bool) := flat_map letter l.
