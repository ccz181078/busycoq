(* Original equivalence: #128, by fractal-geometry-explorer. *)
From BusyCoq Require Import Individual62 ES_v3.
Require Import List String.
Import ListNotations.

Module Doubling.
Open Scope string.
Definition tmX := Eval compute in (TM_from_str "1RB0RB_1RC0LE_1LD1LA_---0LC_1RF1LE_1RA0RA").
Definition tmY := Eval compute in (TM_from_str "1RB1LA_1LA0RC_1RD1RC_1LE0RC_---0LF_1LE0LA").
Close Scope string.

Open Scope sym.
Definition machine (b:bool) := if b then tmX else tmY.
Notation "c -[ b ]=> c'" := (c -[machine b]->+ c') (at level 40).

Definition unit (b:bool) : list Sym := if b then [1;1] else [1].
Definition digit b n r := (unit b)^^n *> 0 >> r.
Fixpoint runs b l (r:side) : side :=
  match l with [] => r | n::l => digit b (1+n) (runs b l r) end.
Definition L b l := runs b l 0inf.
Definition R b l := runs b l (1 >> 0inf).
(* A sweep across a shortest digit deposits a different word in each encoding. *)
Definition trail (b:bool) : list Sym := if b then [1;0;1] else [1;0].
Definition base (b:bool) : side := if b then 0inf else 1 >> 0inf.

Definition scan (b:bool) (L R:side) :=
  if b then L {{E}}> [0;1;1;1;1;0;0] *> R else L <{{E}} [1;0] *> R.
Definition half (b:bool) (L:side) m q (R:side) :=
  if b then L {{E}}> 0 >> [1;1]^^(3+m) *> 0 >> 0 >> 1 >> [1;1]^^q *> 0 >> R
  else L {{A}}> 0 >> [1]^^m *> 0 >> 0 >> [1]^^(1+q) *> 0 >> R.
Definition ret (b:bool) (L:side) q (R:side) :=
  if b then 0 >> L {{A}}> 1 >> [1;1]^^(1+q) *> 0 >> R
  else 0 >> L {{C}}> [1]^^q *> 0 >> R.
Ltac physical := cbv beta iota zeta delta [machine digit scan half ret unit trail base].

Lemma scan_one b L R : scan b (digit b 1 L) R -[b]=> scan b L (trail b *> R).
Proof. destruct b; physical; es' & L R. Qed.
Lemma scan_many b m L R :
  scan b (digit b (2+m) L) R -[b]=> half b L m 0 (if b then 1 >> R else R).
Proof. destruct b; physical; es' m & L R. Qed.
Lemma scan_stop b R : halts (machine b) (scan b 0inf R).
Proof. destruct b; physical; es' & R. Qed.

Lemma half_round b a m q L R :
  half b (digit b a L) (2+m) q R -[b]=> half b (digit b (1+a) L) m (1+q) R.
Proof. destruct b; [|destruct m]; physical; execute_with_shift_rule. Qed.
Lemma half_odd b a q L R :
  half b (digit b (1+a) L) 1 q R -[b]=> half b L a 0 (digit b (2+q) R).
Proof. destruct b; [|destruct a]; physical; execute_with_shift_rule. Qed.
Lemma half_stop b q R : halts (machine b) (half b 0inf 1 q R).
Proof. destruct b; physical; es' q & R. Qed.
Lemma half_even b a q L R :
  half b (digit b a L) 0 q R -[b]=> ret b (digit b (2+a) (unit b *> L)) q R.
Proof. destruct b; physical; es' a q & L R. Qed.

Lemma ret_one b q y L R :
  ret b L q (digit b (1+y) R) -[b]=> ret b (digit b (1+q) L) y R.
Proof. destruct b; physical; es' q y & L R. Qed.
Lemma ret_end b q L :
  ret b L q (1 >> 0inf) -[b]=> scan b (digit b (1+q) L) (base b).
Proof. destruct b; physical; execute_with_shift_rule. Qed.

Open Scope nat_scope.
Definition bump l := match l with [] => [0] | n::l => S n::l end.
Definition leftlen l := match l with [] => 0 | n::_ => S n end.
Lemma expose b l : L b l = digit b (leftlen l) (L b (tl l)).
Proof. destruct l; [apply const_unfold | reflexivity]. Qed.
Lemma digit_succ b n L : digit b (1+n) L = unit b *> digit b n L.
Proof. destruct b; reflexivity. Qed.
Lemma push b l : L b (bump l) = unit b *> L b l.
Proof.
  destruct l; [|apply digit_succ].
  change (digit b 1 0inf = unit b *> 0inf).
  rewrite digit_succ. change (unit b *> (0%sym >> 0inf) = unit b *> 0inf).
  now rewrite <- const_unfold.
Qed.
Lemma run_min b t r : runs b (repeat 0 t) r = (unit b ++ [0%sym])^^t *> r.
Proof. destruct b; induction t; cbn; [reflexivity|now rewrite IHt|reflexivity|now rewrite IHt]. Qed.
Definition prefix b t := (trail b)^^t *> base b.
(* X's deposited 101s become ordinary 110s by rotating one 1. *)
Lemma prefix_spec (b:bool) t :
  (if b then 1%sym >> prefix b t else prefix b t) = R b (repeat 0 t).
Proof.
  destruct b; unfold prefix, R; rewrite run_min; [symmetry|reflexivity].
  exact (lpow_rotate' [1;0]%sym [1]%sym 0inf t).
Qed.

Inductive Frame :=
| Scan (l:list nat) (t:nat)
| Half (l:list nat) (m q:nat) (r:list nat)
| Return (l:list nat) (q:nat) (r:list nat).
Definition next f :=
  match f with
  | Scan [] _ => None
  | Scan (0::l) t => Some (Scan l (1+t))
  | Scan (S m::l) t => Some (Half l m 0 (repeat 0 t))
  | Half l m q r =>
      match m with
      | 0 => Some (Return (S (leftlen l)::bump (tl l)) q r)
      | 1 => match l with [] => None | a::l => Some (Half l a 0 (S q::r)) end
      | S (S m) => Some (Half (bump l) m (S q) r)
      end
  | Return l q [] => Some (Scan (q::l) 0)
  | Return l q (y::r) => Some (Return (q::l) y r)
  end.
Definition decode b f :=
  match f with
  | Scan l t => scan b (L b l) (prefix b t)
  | Half l m q r => half b (L b l) m q (R b r)
  | Return l q r => ret b (L b l) q (R b r)
  end.

Lemma spec b f :
  match next f with
  | Some f' => decode b f -[b]=> decode b f'
  | None => halts (machine b) (decode b f)
  end.
Proof.
  destruct f as [[|[|m] l] t|l [|[|m]] q r|l q [|y r]]; cbn [next decode].
  - apply scan_stop.
  - destruct b; [apply (scan_one true (L true l) (prefix true t))
                |apply (scan_one false (L false l) (prefix false t))].
  - rewrite <- prefix_spec. apply (scan_many b m (L b l) (prefix b t)).
  - change (half b (L b l) 0 q (R b r) -[b]=>
      ret b (digit b (2+leftlen l) (L b (bump (tl l)))) q (R b r)).
    rewrite push. rewrite (expose b l) at 1.
    apply (half_even b (leftlen l) q (L b (tl l)) (R b r)).
  - destruct l as [|a l]; [apply half_stop|apply (half_odd b a q (L b l) (R b r))].
  - rewrite push, (expose b l), <- digit_succ.
    apply (half_round b (leftlen l) m q (L b (tl l)) (R b r)).
  - apply (ret_end b q (L b l)).
  - apply (ret_one b q y (L b l) (R b r)).
Qed.

Definition init := Scan [2;0] 0.
Lemma seed b : c0 -[machine b]->* decode b init.
Proof. destruct b; cbn [init decode prefix L runs]; physical; execute. Qed.
Lemma model b : halts (machine b) c0 <-> iter_halts next init.
Proof.
  rewrite (halts_evstep_iff _ _ _ (seed b)).
  apply (halts_iff _ _ init next (decode b) (fun _=>True)); trivial.
  intros f _; specialize (spec b f); destruct (next f); tauto.
Qed.
Theorem eqv : halts tmX c0 <-> halts tmY c0.
Proof. rewrite (model true), (model false); reflexivity. Qed.
End Doubling.

Print Assumptions Doubling.eqv.
