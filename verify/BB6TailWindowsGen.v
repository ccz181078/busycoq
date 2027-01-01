(* Machine 726, part 2c: the sets of windows and of pass states are computed here, by saturation.
   Nothing is proved about this computation: its result is checked by [closed]. *)
From BusyCoq Require Import Individual62.
From Coq Require Import String Lia List Bool Arith PeanoNat.
From BusyCoq Require Import BB6TailRuns BB6TailWindows.
Import ListNotations.
Import M726 I726.
Close Scope sym.
Local Open Scope nat_scope.

Module G726.

Fixpoint tins (k : list rsym) (t : tr) : tr :=
  match k with
  | [] => t
  | x :: k' =>
    (fix go (t : tr) : tr :=
       match t with
       | TNil => TNode x (tins k' TNil) TNil
       | TNode s d n => if rsym_eqb x s then TNode s (tins k' d) n else TNode s d (go n)
       end) t
  end.

Definition oks (l : list rsym) : list rsym := filter okin l.

(* what a window asks for *)
Definition req_win (A : tr) (w : list rsym) : list (list rsym) * list (list rsym) :=
  match w with
  | [a; b; c; d] =>
    let s1 := match d with
              | R q => if inA A b c (R q) (R 0)
                       then map (fun x => stkey a b c (S (S q)) 0 x (R q) (R 0) x) (oks (text [c; R q; R 0] A))
                       else []
              | _ => []
              end in
    let s2 := match a, b, c with
              | SL, SL, SL =>
                (match d with
                 | R 0 => map (fun x => stkey SL SL SL 2 0 x SL (R 0) x) (oks (text [SL; SL; R 0] A))
                 | _ => []
                 end) ++ (if okin d then [stkey SL SL SL 2 0 d SL SL d] else [])
              | _, _, _ => []
              end in
    let w1 := match d with
              | R 1 => if inA A b c (R 1) ST then [[a; b; c; ST]] else []
              | _ => []
              end in
    (w1, s1 ++ s2)
  | _ => ([], [])
  end.

Definition req_fin (A : tr) (o2 o3 e i2 i3 r1 : rsym) : list (list rsym) :=
  flat_map (fun z1 => [o2; o3; e; z1] ::
    match z1 with
    | ST => []
    | _ => flat_map (fun z2 => [o3; e; z1; z2] ::
        match z2 with
        | ST => []
        | _ => map (fun z3 => [e; z1; z2; z3]) (oks (text [r1; z1; z2] A))
        end) (oks (text [i3; r1; z1] A))
    end) (oks (text [i2; i3; r1] A)).

(* what a pass state asks for *)
Definition req_state (A : tr) (st : list rsym) : list (list rsym) * list (list rsym) :=
  match st with
  | [o1; o2; o3; R p; R f; cur; i1; i2; i3] =>
    match cur with
    | ST => match p with
            | 1 => ([[o1; o2; o3; ST]], [])
            | _ => ([[o1; o2; o3; R p]; [o2; o3; R p; ST]], [])
            end
    | SL => ([], [])
    | R 0 => ([], [])
    | R 1 => ([[o1; o2; o3; R p]],
              map (fun y => stkey o2 o3 (R p) 1 0 y i2 i3 y) (oks (text [i1; i2; i3] A)))
    | R 2 =>
      fold_right (fun y acc =>
        match y with
        | ST => ([o1; o2; o3; R (4 + p)] :: [o2; o3; R (4 + p); ST] :: fst acc, snd acc)
        | R 1 => ([o1; o2; o3; R (4 + p)] :: req_fin A o2 o3 (R (4 + p)) i2 i3 (R 1) ++ fst acc, snd acc)
        | R (S (S y')) => (fst acc, stkey o1 o2 o3 (4 + p) 1 (R (S y')) i2 i3 y :: snd acc)
        | _ => acc
        end) ([], []) (text [i1; i2; i3] A)
    | R 3 => ([], map (fun y => stkey o1 o2 o3 (4 + p) 0 y i2 i3 y) (oks (text [i1; i2; i3] A)))
    | R (S (S (S (S x)))) =>
        ([[o1; o2; o3; R (S (S p))]], [stkey o2 o3 (R (S (S p))) 0 2 (R (S x)) i1 i2 i3])
    end
  | _ => ([], [])
  end.

Definition add (k : list rsym) (tc : tr * nat) : tr * nat :=
  let '(t, n) := tc in if tmem k t then (t, n) else (tins k t, S n).

Definition add_all (r : list (list rsym) * list (list rsym)) (x : (tr * nat) * (tr * nat)) :=
  let '(a, z) := x in (fold_right add a (fst r), fold_right add z (snd r)).

Definition round (A Z : tr) : (tr * nat) * (tr * nat) :=
  let x := fold_right (fun w x => add_all (req_win A w) x) ((A, 0), (Z, 0)) (tkeys 4 A) in
  fold_right (fun s x => add_all (req_state A s) x) x (tkeys 9 Z).

Fixpoint sat (f : nat) (A Z : tr) : tr * tr :=
  match f with
  | 0 => (A, Z)
  | S f => let '((A', na), (Z', nz)) := round A Z in
           match na, nz with
           | 0, 0 => (A, Z)
           | _, _ => sat f A' Z'
           end
  end.

Fixpoint wins (w : list rsym) : list (list rsym) :=
  match w with
  | a :: ((b :: c :: d :: _) as w') => [a; b; c; d] :: wins w'
  | _ => []
  end.

Definition word (c : rc) : list rsym :=
  match c with RC ls qs _ | RB _ ls qs _ => rev (lsyms ls) ++ rsyms qs end.

Definition gen (c : rc) : tr * tr :=
  sat 1000 (fold_right tins TNil (wins (word c))) TNil.

Fixpoint tsize (t : tr) : nat :=
  match t with TNil => 0 | TNode _ d n => S (tsize d + tsize n) end.

End G726.

Import G726.
Definition base726 : rc := Eval vm_compute in
  match rsteps 17836 (RB 1 [] [] 0) with Some c => c | None => RB 0 [] [] 0 end.
Definition AZ726 : tr * tr := gen base726.
