(** From one saved tape to another: several rounds in one pass, the result compared with the expected tape at once.  The program. *)
From Coq Require Import NArith ZArith Uint63 PArray List Bool PrimString. Import ListNotations.
From Halt1RB1LE Require Import El RowTree Prog.
Open Scope uint63_scope.
(** A saved tape: [n] letters, 6 a character, or [n] bits. *)
Inductive Pc := PL (s : string) (n : int) | PR (s : string) (n : int).
Definition ch s i := (PrimString.get s i - 48) land 63.
Definition leaf32 s i := let b := i / 6 in
  ((ch s b lxor (ch s (b+1) << 6) lxor (ch s (b+2) << 12) lxor (ch s (b+3) << 18) lxor (ch s (b+4) << 24) lxor (ch s (b+5) << 30) lxor (ch s (b+6) << 36)) >> (i - 6 * b)) land mask.
Fixpoint dect s (d : nat) (sz i : int) : T := match d with O => Lf (leaf32 s i) | S d => let h := sz >> 1 in Nd (dect s d h i) (dect s d h (i + h)) end.
Definition dec s i n := let d := dp n in let sz := 32 << inat d in let t := dect s d sz i in mkrow n d (lowb d sz t n).
Fixpoint bitsn (n : nat) s i := match n with O => [] | S n => (ch s i =? 1) :: bitsn n s (i + 1) end.

(** What is still expected: letters from [i] on, or bits. *)
Inductive Ex := CL (s : string) (i n : int) | CR (u : list bool).
Definition ex p := match p with PL s n => CL s 0 n | PR s n => CR (bitsn (N.to_nat (iN n)) s 0) end.
Fixpoint popb (st : list Ex) : bool * list Ex := match st with [] => (false, []) | CR [] :: t => popb t | CR (b :: u) :: t => (b, CR u :: t)
  | CL s i n :: t => if n <=? i then popb t else match letter (leaf32 s i land 1 =? 1) with b :: u => (b, CR u :: CL s (i + 1) n :: t) | [] => (false, t) end end.
Fixpoint eatb (u : list bool) st := match u with [] => Some st | b :: u => let '(c, st) := popb st in if Bool.eqb b c then eatb u st else None end.
Fixpoint eqT (d : nat) (a b : T) : bool := match a, b with Em, _ => zer b | _, Em => zer a | _, _ => match d with O => lf a =? lf b
  | S d => if eqT d (lo a) (lo b) then eqT d (hi a) (hi b) else false end end.
Definition drp (w : row) k := let '(mkrow n D P) := w in shrr n D P k.
Fixpoint eatw (f : nat) (w : row) st := match f with O => None | S f => let n := rn w in guard (n <=? big) in if n =? 0 then Some st else match st with
  | [] => if zer (rP w) then Some [] else None
  | CR [] :: t => eatw f w t
  | CR u :: _ => let* st := eatb (letter (odd0 (rd w) (rP w))) st in eatw f (drp w 1) st
  | CL s i m :: t => if m <=? i then eatw f w t else let k := m - i in
      if n <=? k then let v := dec s i n in if eqT (rd v) (refit (rd v) (rd w) (rP w)) (rP v) then Some (CL s (i + n) m :: t) else None
      else let a := lowr (rd w) (rP w) k in let v := dec s i k in if eqT (rd v) (rP a) (rP v) then eatw f (drp w k) t else None end end.
Fixpoint eatg F (l : list Sg) st := match l with [] => Some st | Reg w :: l => let* st := eatw F w st in eatg F l st | Raw u :: l => let* st := eatb u st in eatg F l st end.
Fixpoint blankX (st : list Ex) := match st with [] => true | CR u :: t => if forallb negb u then blankX t else false
  | CL s i n :: t => if n <=? i then blankX t else if zer (rP (dec s i (n - i))) then blankX t else false end.

Section Go. Variable tab : array int. Variable F : nat.
Fixpoint push (l : list St) (g : list Sg) (e : list Ex) : option (list St * list Ex) := match l with
  | [] => let* e := eatg F g e in Some ([], e)
  | s :: l => let* (s, o) := feed tab F s g in let* (l, e) := push l o e in Some (s :: l, e) end.
Fixpoint init (n : nat) (e : list Ex) : option (list St * list Ex) := match n with O => Some ([], e)
  | S n => let* (l, e) := init n e in let* (l, e) := push l [Raw [false]] e in let* s := start tt in Some (s :: l, e) end.
(** The letters of a string in blocks. *)
Fixpoint runS (f : nat) l (s : string) (i n : int) e := if n <=? i then Some (l, e) else match f with O => None | S f =>
  let k := if n - i <? 16777216 then n - i else 16777216 in let* (l, e) := push l [Reg (dec s i k)] e in runS f l s (i + k) n e end.
Fixpoint runP l (a : list Pc) e := match a with [] => Some (l, e)
  | PL s n :: a => let* (l, e) := runS F l s 0 n e in runP l a e
  | PR s n :: a => let* (l, e) := push l [Raw (bitsn (N.to_nat (iN n)) s 0)] e in runP l a e end.
(** Blank tape until the first round is over, then the next one. *)
Fixpoint tailZ (f : nat) (s : St) l e (k : int) := match sc s with [] => Some (l, e) | _ => match f with O => None | S f =>
  guard (k <=? big) in let* (s, o) := feed tab F s [Reg (mkrow k (dp k) Em)] in let* (l, e) := push l o e in tailZ f s l e (2 * k) end end.
Fixpoint finish (n : nat) l e := match l with [] => Some e | s :: l => match n with O => None | S n => let* (l, e) := tailZ 40 s l e 64 in finish n l e end end.
End Go.
Definition fuel := Nat.mul 1000 1000.
(** [n] rounds from the tape [a] give the tape [b]. *)
Definition short (p : Pc) := match p with PL _ n => n <=? big | PR _ _ => true end.
Definition run (n : nat) (a b : list Pc) : bool := if negb (forallb short a && forallb short b) then false else let t := tab in let F := fuel in
  match (let* (l, e) := init t F n (map ex b) in let* (l, e) := runP t F l a e in finish t F n l e) with Some e => blankX e | None => false end.
