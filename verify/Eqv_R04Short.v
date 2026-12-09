(* Original equivalence: #129, by fractal-geometry-explorer. *)
From BusyCoq Require Import Individual62 ES_v3.
Require Import List String.
Import ListNotations.
Module R04.
Definition tm := Eval compute in (TM_from_str "1RB---_1RC1RF_1LD1RA_1LB0LE_1LF1LF_0RB0LD"%string).
Definition tm' := Eval compute in (TM_from_str "1RB1RE_1LC0RF_1LA0LD_1LE1LC_0RA0LC_1RA---"%string).
Definition machine (b:bool) := if b then tm' else tm.
(* In tape order U is 10; V is 111 in tm and 101 in tm'.
   The left stack is decoded nearest the head first. *)
Inductive Word := U | V.
Definition bits (b:bool) w : list Sym :=
  match w with U => [0;1] | V => if b then [1;0;1] else [1;1;1] end.
Fixpoint left b l : side := match l with [] => 0inf | w::l => bits b w *> left b l end.
Inductive Frame :=
| Go (l:list Word) (r:side)
| Back (l:list Word) (r:side)
| Tail (l:list Word) (r:side).
Definition decode (b:bool) c :=
  match c with
  | Go l r => if b then left b l {{A}}> r else left b l {{B}}> r
  | Back l r => if b then left b l <{{D}} r else left b l <{{E}} r
  | Tail l r => if b then left b l <{{C}} r else left b l <{{D}} r
  end.
Definition next c :=
  match c with
  | Go l (0>>0>>r) => Some (Back l (0>>1>>r))
  | Go l (1>>0>>r) => Some (Go (U::l) r)
  | Go l (1>>1>>r) => Some (Back l (0>>0>>r))
  | Go l (0>>1>>0>>r) => Some (Go (V::l) r)
  | Go _ (0>>1>>1>>_) => None
  | Back [] r => Some (Go [] (1>>r))
  | Back (U::l) r => Some (Tail l (0>>1>>r))
  | Back (V::l) r => Some (Back l (0>>0>>1>>r))
  | Tail [] r => Some (Go [] (0>>1>>r))
  | Tail (U::l) r => Some (Go l (1>>1>>r))
  | Tail (V::l) r => Some (Tail l (0>>1>>0>>r))
  end.
(* The mismatch left by initialization has already been erased here. *)
Definition init := Go [] ([1;0;1] *> 0inf).
Lemma spec b c :
  match next c with
  | Some c' => decode b c -[machine b]->+ decode b c'
  | None => halts (machine b) (decode b c)
  end.
Proof.
  destruct b, c as [l r|[|[] l] r|[|[] l] r]; unfold next;
  repeat lazymatch goal with
  | |- context[match ?r with _ >> _ => _ end] => destruct r
  | |- context[match ?s with 0 => _ | 1 => _ end] => destruct s
  end; cbn [decode left bits]; esx.
Qed.
Lemma model b : halts (machine b) c0 <-> iter_halts next init.
Proof.
  erewrite <-(halts_iff _ _ init next (decode b) (fun _=>True)); trivial.
  - apply halts_evstep_iff; destruct b; cbn [init decode left]; esx.
  - intros c _; specialize (spec b c); destruct (next c); tauto.
Qed.
Theorem eqv : halts tm c0 <-> halts tm' c0.
Proof. rewrite (model false), (model true); tauto. Qed.
End R04.

Print Assumptions R04.eqv.
