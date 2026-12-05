(** * Two machines that differ in two transitions halt together

    tm  = 1RB---_1RC1RF_1LD1RA_1LB0LE_1LF1LF_0RB0LD   (bbchallenge 83770)
    tm' = 1RB1RE_1LC0RF_1LA0LD_1LE1LC_0RA0LC_1RA---   (bbchallenge 175626)

    Both are BB(6) holdouts (base-4 counters, "R04" in the community's
    labelling of these runs).  With the states of tm' renamed F A B C D E ->
    A B C D E F the tables differ only in C1 (tm: 1RA, tm': 0RA) and E1 (tm:
    1LF, tm': 1LD), and both halt only in (renamed) A reading 1.

    The model [J] runs both machines on one tape with three symbols: 0, 1 and
    2, a *mark*, a cell where tm has a 1 and tm' a 0.  C reading 1 makes a mark
    (tm keeps the 1, tm' clears it).  E reading a mark: both write 1 and go to
    F.  E reading a plain 1 with a mark on its left: tm goes to F, reads the
    mark's 1, clears it and goes to D; tm' goes to its D, reads the mark's 0,
    writes 1, goes left in B onto a 1, comes back in F, clears the cell and goes
    to D: three steps where tm takes one.  J's states are 0-5 (tm's A-F), 6
    (tm in F, tm' in its C) and 7 (tm in D, tm' in its A halfway through the
    detour).  J's start is tm after one step (the 1 it wrote is a mark) and
    tm' at its start.

    [to_config false] reads a configuration of J as one of tm (a mark is a 1),
    [to_config true] as one of tm' (a mark is a 0).  Every step of J is at
    least one step of each machine ([f_spec]), provided J's configuration is
    in the invariant [P]: a closed tape language whose abstract
    configurations are a state, the head symbol and the three cells on each
    side, with every 4-cell window of each side in a fixed list (the 3-gram
    closure of J from its start, 243 abstract configurations).  [check] is a
    computation and also rules out every stop of J except state 0 reading 1,
    where both machines halt.

    [eqv] is the whole result: tm halts from blank tape iff tm' does.  It
    does not decide either machine.  The same proof was first done in Lean
    (holdouts/R04-pair in fractal-geometry-explorer/busy-beaver-explorer). *)

From BusyCoq Require Import Individual62.
Require Import List Lia PeanoNat Bool String.
Import ListNotations.

Module R04.

Definition tm := Eval compute in (TM_from_str "1RB---_1RC1RF_1LD1RA_1LB0LE_1LF1LF_0RB0LD"%string).
Definition tm' := Eval compute in (TM_from_str "1RB1RE_1LC0RF_1LA0LD_1LE1LC_0RA0LC_1RA---"%string).
Definition machine (b:bool) := if b then tm' else tm.

(** ** The joint machine *)

Local Open Scope nat_scope.

(** J's table: (write, move, next state); [None] stops J. *)
Definition jtm (q s:nat) : option (nat * dir * nat) :=
  match q, s with
  | 0, 0 => Some (1, R, 1)
  | 1, 0 => Some (1, R, 2)
  | 1, 1 => Some (1, R, 5)
  | 2, 0 => Some (1, L, 3)
  | 2, 1 => Some (2, R, 0)
  | 3, 0 => Some (1, L, 1)
  | 3, 1 => Some (0, L, 4)
  | 4, 0 => Some (1, L, 5)
  | 4, 1 => Some (1, L, 6)
  | 4, 2 => Some (1, L, 5)
  | 5, 0 => Some (0, R, 1)
  | 5, 1 => Some (0, L, 3)
  | 6, 2 => Some (0, L, 7)
  | 7, 1 => Some (0, L, 4)
  | _, _ => None
  end.

(** A configuration: state, cells left of the head (nearest first), head
    symbol, cells right of the head; blank beyond the lists. *)
Definition jcfg : Type := nat * list nat * nat * list nat.

Definition jhd (l:list nat) := match l with [] => 0 | x :: _ => x end.
Definition jtl (l:list nat) := match l with [] => [] | _ :: t => t end.

Definition f (c:jcfg) : option jcfg :=
  let '(q, l, s, r) := c in
  match jtm q s with
  | None => None
  | Some (w, L, q') => Some (q', jtl l, jhd l, w :: r)
  | Some (w, R, q') => Some (q', w :: l, jhd r, jtl r)
  end.

Definition cfg0 : jcfg := (1, [2], 0, []).

(** ** Reading J as each machine *)

Definition px (s:nat) : Sym := match s with 0 => S0 | _ => S1 end.
Definition py (s:nat) : Sym := match s with 1 => S1 | _ => S0 end.
Definition side (p:nat -> Sym) (l:list nat) : Stream Sym := map p l *> const S0.

Definition qx (q:nat) : Q :=
  match q with 0 => A | 1 => B | 2 => C | 3 => D | 4 => E | 5 => F | 6 => F | 7 => D | _ => A end.
Definition qy (q:nat) : Q :=
  match q with 0 => F | 1 => A | 2 => B | 3 => C | 4 => D | 5 => E | 6 => C | 7 => A | _ => F end.

Definition to_config (b:bool) (c:jcfg) : Q * tape :=
  let '(q, l, s, r) := c in
  if b then
    match q with
    | 7 => (A, (side py l, py s, S1 >> side py (jtl r)))
    | _ => (qy q, (side py l, py s, side py r))
    end
  else (qx q, (side px l, px s, side px r)).

(** ** The invariant *)

Definition take3 (l:list nat) := firstn 3 (l ++ [0;0;0]).
Definition win4 (l:list nat) := firstn 4 (l ++ [0;0;0;0]).

Definition memb (x:list nat) (G:list (list nat)) : bool :=
  existsb (fun y => if list_eq_dec Nat.eq_dec x y then true else false) G.

Lemma memb_spec x G: memb x G = true -> In x G.
Proof.
  unfold memb. rewrite existsb_exists. intros [y [H E]].
  destruct (list_eq_dec Nat.eq_dec x y); [subst; exact H | discriminate].
Qed.

(** Every window of a side, from each written cell outward, is in [G]. *)
Fixpoint wok (G:list (list nat)) (l:list nat) : bool :=
  match l with
  | [] => true
  | x :: t => memb (x :: take3 t) G && wok G t
  end.

Definition key (c:jcfg) : list nat :=
  let '(q, l, s, r) := c in q :: s :: take3 l ++ take3 r.

Definition Lg : list (list nat) := [[0;0;0;0]; [0;1;0;0]; [0;1;0;1]; [0;1;1;2]; [1;0;0;0]; [1;0;1;0]; [1;0;1;1]; [1;1;2;1]; [1;2;0;0]; [1;2;1;0]; [1;2;1;1]; [2;0;0;0]; [2;1;0;0]; [2;1;0;1]; [2;1;1;2]].
Definition Rg : list (list nat) := [[0;0;0;0]; [0;0;0;1]; [0;0;1;0]; [0;0;1;1]; [0;1;0;0]; [0;1;0;1]; [0;1;1;0]; [0;1;1;1]; [1;0;0;0]; [1;0;0;1]; [1;0;1;0]; [1;0;1;1]; [1;1;0;0]; [1;1;0;1]; [1;1;1;0]; [1;1;1;1]].
Definition S : list (list nat) := [
  [0;0;2;1;0;0;0;0]; [0;0;2;1;0;0;0;1]; [0;0;2;1;0;0;1;0]; [0;0;2;1;0;0;1;1]; [0;0;2;1;0;1;0;0]; [0;0;2;1;0;1;0;1];
  [0;0;2;1;0;1;1;0]; [0;0;2;1;0;1;1;1]; [0;0;2;1;1;0;0;0]; [0;0;2;1;1;0;0;1]; [0;0;2;1;1;0;1;0]; [0;0;2;1;1;0;1;1];
  [0;0;2;1;1;1;0;0]; [0;0;2;1;1;1;0;1]; [0;0;2;1;1;1;1;0]; [0;0;2;1;1;1;1;1]; [0;1;2;1;0;0;0;0]; [0;1;2;1;0;0;0;1];
  [0;1;2;1;0;0;1;0]; [0;1;2;1;0;0;1;1]; [0;1;2;1;0;1;0;0]; [0;1;2;1;0;1;0;1]; [0;1;2;1;0;1;1;0]; [0;1;2;1;0;1;1;1];
  [0;1;2;1;1;0;0;0]; [0;1;2;1;1;0;0;1]; [0;1;2;1;1;0;1;0]; [0;1;2;1;1;0;1;1]; [0;1;2;1;1;1;0;0]; [0;1;2;1;1;1;0;1];
  [0;1;2;1;1;1;1;0]; [0;1;2;1;1;1;1;1]; [1;0;0;0;0;1;0;1]; [1;0;0;1;0;0;0;0]; [1;0;0;1;0;0;0;1]; [1;0;0;1;0;0;1;0];
  [1;0;0;1;0;0;1;1]; [1;0;0;1;0;1;0;0]; [1;0;0;1;0;1;0;1]; [1;0;0;1;0;1;1;0]; [1;0;0;1;0;1;1;1]; [1;0;0;1;1;0;0;0];
  [1;0;0;1;1;0;0;1]; [1;0;0;1;1;0;1;0]; [1;0;0;1;1;0;1;1]; [1;0;0;1;1;1;0;0]; [1;0;0;1;1;1;0;1]; [1;0;0;1;1;1;1;0];
  [1;0;0;1;1;1;1;1]; [1;0;1;2;1;0;0;0]; [1;0;1;2;1;0;0;1]; [1;0;1;2;1;0;1;0]; [1;0;1;2;1;0;1;1]; [1;0;1;2;1;1;0;0];
  [1;0;1;2;1;1;0;1]; [1;0;1;2;1;1;1;0]; [1;0;1;2;1;1;1;1]; [1;0;2;0;0;0;0;0]; [1;1;0;0;0;0;0;0]; [1;1;0;0;0;0;0;1];
  [1;1;0;0;0;0;1;0]; [1;1;0;0;0;0;1;1]; [1;1;0;0;0;1;0;1]; [1;1;0;1;0;0;0;0]; [1;1;0;1;0;0;0;1]; [1;1;0;1;0;0;1;0];
  [1;1;0;1;0;0;1;1]; [1;1;0;1;0;1;0;0]; [1;1;0;1;0;1;0;1]; [1;1;0;1;0;1;1;0]; [1;1;0;1;0;1;1;1]; [1;1;0;1;1;0;0;0];
  [1;1;0;1;1;0;0;1]; [1;1;0;1;1;0;1;0]; [1;1;0;1;1;0;1;1]; [1;1;0;1;1;1;0;0]; [1;1;0;1;1;1;0;1]; [1;1;0;1;1;1;1;0];
  [1;1;0;1;1;1;1;1]; [1;1;1;2;1;0;0;0]; [1;1;1;2;1;0;0;1]; [1;1;1;2;1;0;1;0]; [1;1;1;2;1;0;1;1]; [1;1;1;2;1;1;0;0];
  [1;1;1;2;1;1;0;1]; [1;1;1;2;1;1;1;0]; [1;1;1;2;1;1;1;1]; [2;0;1;0;1;0;0;0]; [2;0;1;0;1;0;0;1]; [2;0;1;0;1;0;1;0];
  [2;0;1;0;1;0;1;1]; [2;0;1;0;1;1;0;0]; [2;0;1;0;1;1;0;1]; [2;0;1;0;1;1;1;0]; [2;0;1;0;1;1;1;1]; [2;0;1;1;2;0;0;0];
  [2;0;1;1;2;0;0;1]; [2;0;1;1;2;0;1;0]; [2;0;1;1;2;0;1;1]; [2;0;1;1;2;1;0;0]; [2;0;1;1;2;1;0;1]; [2;0;1;1;2;1;1;0];
  [2;0;1;1;2;1;1;1]; [2;0;1;2;0;0;0;0]; [2;0;1;2;0;0;0;1]; [2;1;1;0;0;0;1;0]; [2;1;1;0;0;0;1;1]; [2;1;1;0;1;0;0;0];
  [2;1;1;0;1;0;0;1]; [2;1;1;0;1;0;1;0]; [2;1;1;0;1;0;1;1]; [2;1;1;0;1;1;0;0]; [2;1;1;0;1;1;0;1]; [2;1;1;0;1;1;1;0];
  [2;1;1;0;1;1;1;1]; [2;1;1;1;2;0;0;0]; [2;1;1;1;2;0;0;1]; [2;1;1;1;2;0;1;0]; [2;1;1;1;2;0;1;1]; [2;1;1;1;2;1;0;0];
  [2;1;1;1;2;1;0;1]; [2;1;1;1;2;1;1;0]; [2;1;1;1;2;1;1;1]; [3;0;0;0;0;0;1;0]; [3;0;1;0;0;0;1;0]; [3;0;1;0;1;0;1;0];
  [3;0;1;1;2;0;1;0]; [3;1;0;0;0;0;0;1]; [3;1;0;1;0;0;0;0]; [3;1;0;1;0;0;0;1]; [3;1;0;1;0;0;1;0]; [3;1;0;1;0;0;1;1];
  [3;1;0;1;0;1;0;0]; [3;1;0;1;0;1;0;1]; [3;1;0;1;0;1;1;0]; [3;1;0;1;0;1;1;1]; [3;1;0;1;1;0;0;0]; [3;1;0;1;1;0;0;1];
  [3;1;0;1;1;0;1;0]; [3;1;0;1;1;0;1;1]; [3;1;0;1;1;1;0;0]; [3;1;0;1;1;1;0;1]; [3;1;0;1;1;1;1;0]; [3;1;0;1;1;1;1;1];
  [3;1;1;2;1;0;0;0]; [3;1;1;2;1;0;0;1]; [3;1;1;2;1;0;1;0]; [3;1;1;2;1;0;1;1]; [3;1;1;2;1;1;0;0]; [3;1;1;2;1;1;0;1];
  [3;1;1;2;1;1;1;0]; [3;1;1;2;1;1;1;1]; [3;1;2;0;0;1;0;0]; [3;1;2;1;0;0;1;0]; [3;1;2;1;1;0;1;0]; [4;0;0;0;0;0;0;0];
  [4;0;0;0;0;0;0;1]; [4;0;1;0;0;0;0;0]; [4;0;1;0;0;0;0;1]; [4;0;1;0;0;0;1;0]; [4;0;1;0;0;0;1;1]; [4;0;1;0;1;0;0;0];
  [4;0;1;0;1;0;0;1]; [4;0;1;0;1;0;1;0]; [4;0;1;0;1;0;1;1]; [4;0;1;1;2;0;0;0]; [4;0;1;1;2;0;0;1]; [4;0;1;1;2;0;1;0];
  [4;0;1;1;2;0;1;1]; [4;1;2;1;0;0;0;0]; [4;1;2;1;0;0;0;1]; [4;1;2;1;0;0;1;0]; [4;1;2;1;0;0;1;1]; [4;1;2;1;1;0;0;0];
  [4;1;2;1;1;0;0;1]; [4;1;2;1;1;0;1;0]; [4;1;2;1;1;0;1;1]; [4;2;0;0;0;0;1;0]; [4;2;1;0;0;0;0;1]; [4;2;1;0;1;0;0;1];
  [4;2;1;1;2;0;0;1]; [5;0;0;0;0;1;0;0]; [5;0;0;0;0;1;0;1]; [5;0;1;0;0;0;0;0]; [5;0;1;0;0;0;0;1]; [5;0;1;0;0;0;1;0];
  [5;0;1;0;0;0;1;1]; [5;0;1;0;0;1;0;0]; [5;0;1;0;0;1;0;1]; [5;0;1;0;0;1;1;0]; [5;0;1;0;0;1;1;1]; [5;0;1;0;1;0;0;0];
  [5;0;1;0;1;0;0;1]; [5;0;1;0;1;0;1;0]; [5;0;1;0;1;0;1;1]; [5;0;1;0;1;1;0;0]; [5;0;1;0;1;1;0;1]; [5;0;1;0;1;1;1;0];
  [5;0;1;0;1;1;1;1]; [5;0;1;1;2;0;0;0]; [5;0;1;1;2;0;0;1]; [5;0;1;1;2;0;1;0]; [5;0;1;1;2;0;1;1]; [5;0;1;1;2;1;0;0];
  [5;0;1;1;2;1;0;1]; [5;0;1;1;2;1;1;0]; [5;0;1;1;2;1;1;1]; [5;1;0;0;0;1;0;0]; [5;1;0;0;0;1;0;1]; [5;1;0;1;0;1;0;0];
  [5;1;0;1;0;1;0;1]; [5;1;0;1;1;1;0;0]; [5;1;0;1;1;1;0;1]; [5;1;1;0;0;0;1;0]; [5;1;1;0;0;0;1;1]; [5;1;1;0;1;0;0;0];
  [5;1;1;0;1;0;0;1]; [5;1;1;0;1;0;1;0]; [5;1;1;0;1;0;1;1]; [5;1;1;0;1;1;0;0]; [5;1;1;0;1;1;0;1]; [5;1;1;0;1;1;1;0];
  [5;1;1;0;1;1;1;1]; [5;1;1;1;2;0;0;0]; [5;1;1;1;2;0;0;1]; [5;1;1;1;2;0;1;0]; [5;1;1;1;2;0;1;1]; [5;1;1;1;2;1;0;0];
  [5;1;1;1;2;1;0;1]; [5;1;1;1;2;1;1;0]; [5;1;1;1;2;1;1;1]; [5;1;1;2;1;1;0;0]; [5;1;1;2;1;1;0;1]; [6;2;1;0;0;1;0;0];
  [6;2;1;0;0;1;0;1]; [6;2;1;0;1;1;0;0]; [6;2;1;0;1;1;0;1]; [6;2;1;1;2;1;0;0]; [6;2;1;1;2;1;0;1]; [7;1;0;0;0;0;1;0];
  [7;1;0;1;0;0;1;0]; [7;1;0;1;1;0;1;0]; [7;1;1;2;1;0;1;0]
]%nat.


Definition P (c:jcfg) : Prop :=
  let '(q, l, s, r) := c in
  memb (key c) S = true /\ wok Lg l = true /\ wok Rg r = true.

(** The closure test, from each abstract configuration [q :: s :: lw ++ rw]. *)
Definition ok (k:list nat) : bool :=
  match k with
  | [q; s; l0; l1; l2; r0; r1; r2] =>
    match jtm q s with
    | None => (q =? 0) && (s =? 1)
    | Some (w, R, q') =>
      memb [w; l0; l1; l2] Lg &&
      forallb (fun g => match g with
        | [a; b; c; d] => if list_eq_dec Nat.eq_dec [a; b; c] [r0; r1; r2]
                          then memb [q'; a; w; l0; l1; b; c; d] S else true
        | _ => true end) Rg
    | Some (w, L, q') =>
      memb [w; r0; r1; r2] Rg &&
      forallb (fun g => match g with
        | [a; b; c; d] => if list_eq_dec Nat.eq_dec [a; b; c] [l0; l1; l2]
                          then memb [q'; a; b; c; d; w; r0; r1] S else true
        | _ => true end) Lg
    end
  | _ => false
  end.

Definition check : bool :=
  memb [0;0;0;0] Lg && memb [0;0;0;0] Rg && memb (key cfg0) S && forallb ok S.

Lemma check_ok : check = true.
Proof. vm_compute. reflexivity. Qed.

Lemma take3_win4 l: firstn 3 (win4 l) = take3 l.
Proof. do 3 (destruct l as [|? l]; [reflexivity|]); reflexivity. Qed.

Lemma win4_shape l: win4 l = jhd l :: take3 (jtl l).
Proof. do 4 (destruct l as [|? l]; [reflexivity|]); reflexivity. Qed.

Lemma take3_cons x l: take3 (x :: l) = firstn 3 (x :: take3 l).
Proof. do 3 (destruct l as [|? l]; [reflexivity|]); reflexivity. Qed.

Lemma take3_len l: exists a b c, take3 l = [a; b; c].
Proof. do 3 (destruct l as [|? l]; [repeat eexists|]); repeat eexists. Qed.

Lemma wok_win G l: memb [0;0;0;0] G = true -> wok G l = true -> In (win4 l) G.
Proof.
  intros Z H. rewrite win4_shape. destruct l as [|x t].
  - apply memb_spec, Z.
  - cbn [wok] in H. apply andb_prop in H as [H _]. apply memb_spec, H.
Qed.

Lemma wok_tl G l: wok G l = true -> wok G (jtl l) = true.
Proof. destruct l as [|x t]; [auto|]. intro H. change (memb (x :: take3 t) G && wok G t = true) in H. apply andb_prop in H as [_ H]. exact H. Qed.

Lemma wok_cons G x l: memb (x :: take3 l) G = true -> wok G l = true -> wok G (x :: l) = true.
Proof. intros H1 H2. change (memb (x :: take3 l) G && wok G l = true). rewrite H1, H2. reflexivity. Qed.

Lemma memb_in x G: In x G -> memb x G = true.
Proof.
  intro H. unfold memb. apply existsb_exists. exists x. split; [exact H|].
  destruct (list_eq_dec Nat.eq_dec x x); congruence.
Qed.

Lemma ok_of c: P c -> ok (key c) = true.
Proof.
  destruct c as [[[q l] s] r]. intros [H _].
  pose proof check_ok as K. unfold check in K. repeat (apply andb_prop in K as [K ?]).
  match goal with Hf: forallb ok S = true |- _ => rewrite forallb_forall in Hf; apply Hf, memb_spec, H end.
Qed.

Lemma zeros: memb [0;0;0;0] Lg = true /\ memb [0;0;0;0] Rg = true.
Proof. split; vm_compute; reflexivity. Qed.

(** J stays in [P]. *)
Lemma P_step c c': P c -> f c = Some c' -> P c'.
Proof.
  intros HP E. pose proof (ok_of c HP) as K.
  destruct c as [[[q l] s] r]. destruct HP as [_ [Hl Hr]].
  destruct (take3_len l) as [l0 [l1 [l2 El]]].
  destruct (take3_len r) as [r0 [r1 [r2 Er]]].
  change (ok (q :: s :: take3 l ++ take3 r) = true) in K. rewrite El, Er in K. cbn [app] in K.
  unfold f in E. unfold ok in K.
  destruct (jtm q s) as [[[w []] q']|]; [| |discriminate]; inversion E; subst; clear E;
    apply andb_prop in K as [K1 K2]; rewrite forallb_forall in K2.
  - (* left *)
    pose proof (wok_win Lg l (proj1 zeros) Hl) as W.
    specialize (K2 _ W). rewrite win4_shape in K2.
    destruct (take3_len (jtl l)) as [a [b [c Ec]]]. rewrite Ec in K2.
    assert (Hlw: [jhd l; a; b] = [l0; l1; l2]).
    { rewrite <- El, <- take3_win4, win4_shape, Ec. reflexivity. }
    destruct (list_eq_dec Nat.eq_dec [jhd l; a; b] [l0; l1; l2]); [|contradiction].
    repeat split.
    + unfold key. rewrite Ec, take3_cons, Er. exact K2.
    + apply wok_tl, Hl.
    + apply wok_cons; [rewrite Er; exact K1|exact Hr].
  - (* right *)
    pose proof (wok_win Rg r (proj2 zeros) Hr) as W.
    specialize (K2 _ W). rewrite win4_shape in K2.
    destruct (take3_len (jtl r)) as [a [b [c Ec]]]. rewrite Ec in K2.
    assert (Hrw: [jhd r; a; b] = [r0; r1; r2]).
    { rewrite <- Er, <- take3_win4, win4_shape, Ec. reflexivity. }
    destruct (list_eq_dec Nat.eq_dec [jhd r; a; b] [r0; r1; r2]); [|contradiction].
    repeat split.
    + unfold key. rewrite Ec, take3_cons, El. exact K2.
    + apply wok_cons; [rewrite El; exact K1|exact Hl].
    + apply wok_tl, Hr.
Qed.

Lemma P0: P cfg0.
Proof. repeat split; vm_compute; reflexivity. Qed.

(** In state 7 the cell right of the head is blank (J has just cleared it). *)
Definition s7 (k:list nat) : bool :=
  match k with 7 :: _ :: _ :: _ :: _ :: r0 :: _ => r0 =? 0 | _ => true end.

Lemma s7_ok : forallb s7 S = true.
Proof. vm_compute. reflexivity. Qed.

Lemma state7 l s r: P (7, l, s, r) -> jhd r = 0.
Proof.
  intros [H _]. apply memb_spec in H.
  pose proof s7_ok as K. rewrite forallb_forall in K. specialize (K _ H).
  change (s7 (7 :: s :: take3 l ++ take3 r) = true) in K.
  destruct (take3_len l) as [a [b [c E]]]. rewrite E in K.
  assert (Er: take3 r = jhd r :: firstn 2 (take3 (jtl r))) by (rewrite <- take3_win4, win4_shape; reflexivity).
  rewrite Er in K. cbn in K. apply Nat.eqb_eq in K. exact K.
Qed.

(** In [P], J stops only in state 0 reading 1. *)
Lemma stop_ok c: P c -> f c = None -> exists l r, c = (0, l, 1, r).
Proof.
  intros HP E. pose proof (ok_of c HP) as K.
  destruct c as [[[q l] s] r].
  destruct (take3_len l) as [l0 [l1 [l2 El]]].
  destruct (take3_len r) as [r0 [r1 [r2 Er]]].
  change (ok (q :: s :: take3 l ++ take3 r) = true) in K. rewrite El, Er in K. cbn [app] in K.
  unfold f in E. unfold ok in K.
  destruct (jtm q s) as [[[w []] q']|]; try discriminate.
  apply andb_prop in K as [K1 K2]. apply Nat.eqb_eq in K1, K2. subst. eauto.
Qed.

(** ** Each step of J is a run of each machine *)

Lemma side_cons p x l: side p (x :: l) = p x >> side p l.
Proof. reflexivity. Qed.

Lemma side_nil p: side p [] = const S0.
Proof. reflexivity. Qed.

Lemma f_spec b c: P c ->
  match f c with
  | Some c' => to_config b c -[ machine b ]->+ to_config b c' /\ P c'
  | None => halts (machine b) (to_config b c)
  end.
Proof.
  intros HP.
  destruct (f c) as [c'|] eqn:E.
  2: { destruct (stop_ok c HP E) as [l [r ->]]. apply halted_halts. destruct b; reflexivity. }
  split; [| exact (P_step _ _ HP E)].
  destruct c as [[[q l] s] r].
  assert (H7: q = 7 -> jhd r = 0) by (intro E7; subst q; exact (state7 _ _ _ HP)).
  clear HP. unfold f in E.
  destruct q as [|[|[|[|[|[|[|[|q]]]]]]]], s as [|[|[|s]]]; cbn [jtm] in E; try discriminate E;
    injection E as <-;
    destruct b; cbn [to_config machine jhd jtl];
    try (destruct l as [|x l]; cbn [jhd jtl map app]);
    try (destruct r as [|y r]; cbn [jhd jtl map app]);
    try (specialize (H7 eq_refl); cbn [jhd] in H7; subst y);
    unfold side; cbn [map app];
    first
    [ eapply progress_intro; [prove_step|]; apply evstep_refl'; reflexivity
    | eapply progress_intro; [prove_step|];
      eapply evstep_step; [prove_step|]; eapply evstep_step; [prove_step|];
      apply evstep_refl'; cbn; repeat rewrite <- const_unfold; reflexivity ].
Qed.

(** ** The runs from blank tape *)

Lemma init0: c0 -[tm]->* to_config false cfg0.
Proof.
  eapply evstep_step; [prove_step|]. apply evstep_refl'. reflexivity.
Qed.

Lemma init1: c0 -[tm']->* to_config true cfg0.
Proof.
  apply evstep_refl'. cbn. rewrite <- const_unfold. reflexivity.
Qed.

Lemma eqv_model b: halts (machine b) c0 <-> iter_halts f cfg0.
Proof.
  rewrite (halts_evstep_iff _ _ (to_config b cfg0)).
  2: destruct b; [apply init1 | apply init0].
  apply (halts_iff _ _ cfg0 f (to_config b) P).
  - intros c Hc. apply f_spec, Hc.
  - exact P0.
Qed.

Theorem eqv: halts tm c0 <-> halts tm' c0.
Proof. rewrite (eqv_model false), (eqv_model true). tauto. Qed.

End R04.

Print Assumptions R04.eqv.
