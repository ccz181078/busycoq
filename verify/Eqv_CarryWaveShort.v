(* Original equivalence: #139 and #140, by fractal-geometry-explorer. *)
From BusyCoq Require Import Individual62 ES_v3 ES_v2.
Require Import List String PeanoNat Lia.
Import ListNotations.

(* A common transition system for the three carry-wave machines. *)
Module CarryWave.
Open Scope string.
Definition tm1 := Eval compute in (TM_from_str "1RB1RA_1LC0RC_1RE0LD_0RE0LF_1RA---_1RB1LF").
Definition tm2 := Eval compute in (TM_from_str "1RB1RC_1LC0LE_1RD1RC_1LB0RA_---0LF_1RD1LF").
Definition tm3 := Eval compute in (TM_from_str "1RB0LD_1LC1RD_0LE1LA_0RB1RD_---0LF_1RA1LF").
Close Scope string.
Open Scope list.
Open Scope sym.
Fixpoint digits (b:nat) (l:list nat) (r:side) : side :=
  match l with [] => r | x::l => [1]^^(b+x) *> 0 >> digits b l r end.
Definition lc l := digits 1 l 0inf.
Definition right_end := digits 0 [14;7;6;4;2] 0inf.
Definition rc r := digits 2 r right_end.
Definition put (L:side) n := L <* [0] <* [1]^^n.

Inductive Variant := V1 | V2 | V3.
Definition machine i := match i with V1 => tm1 | V2 => tm2 | V3 => tm3 end.
Notation "c -[ i ]=> c'" := (c -[ machine i ]->+ c') (at level 40).
Notation "c -[ i ]=>* c'" := (c -[ machine i ]->* c') (at level 40).

Definition wave i a (L R:side) :=
  match i with
  | V1 => put L a {{C}}> [1;1;0] *> R
  | V2 => put L a {{B}}> [1;1;0] *> R
  | V3 => put L (1+a) <* [0] {{B}}> [0;0] *> R
  end.
Definition zig i p n r (L R:side) :=
  match i with
  | V1 => put L p <* [0] {{C}}> [1]^^n *> [0;0] *> [1]^^r *> 0 >> R
  | V2 => put L p <* [0] {{A}}> [1]^^n *> [0;0] *> [1]^^r *> 0 >> R
  | V3 => put (put L p) (1+n) <* [0] {{B}}> 0 >> [1]^^r *> 0 >> R
  end.

(* In all three variants this cut has the entire last digit to its left. *)
Definition back i (L R:side) :=
  match i with
  | V1 => L {{B}}> R
  | V2 => L {{D}}> R
  | V3 => L {{D}}> 0 >> R
  end.
Ltac physical := cbv beta iota zeta delta [machine wave zig put back right_end digits].

Lemma to_zig i n y L R :
  wave i (2+n) (put L y) R -[i]=> zig i (1+y) n 1 L R.
Proof.
  destruct i; physical; es' n y & L R.
Qed.

Lemma zig_once i p n r L R :
  zig i p (2+n) r L R -[i]=> zig i (1+p) n (1+r) L R.
Proof.
  destruct i; try destruct n; physical; execute_with_shift_rule.
Qed.

Lemma odd_exit i p r L R :
  zig i p 1 r L R -[i]=> wave i p L ([1]^^(1+r) *> 0 >> R).
Proof. destruct i; physical; es' p r & L R. Qed.
Lemma even_exit i p r L R :
  zig i (1+p) 0 r L R -[i]=> back i (put (put L (1+p)) (3+r)) R.
Proof. destruct i; physical; es' p r & L R. Qed.

Lemma back_digit i n L R :
  back i L ([1]^^(2+n) *> 0 >> R) -[i]=> back i (put L (2+n)) R.
Proof. destruct i; physical; es' n & L R. Qed.
Lemma reset i x L :
  back i (put L x) right_end -[i]=> wave i (61+x) L right_end.
Proof. destruct i; physical; es' x & L. Qed.

Lemma stop i n R : halts (machine i) (wave i 1 0inf ([1]^^(2+n) *> 0 >> R)).
Proof. destruct i; physical; esx. Qed.

Open Scope nat_scope.
(* The empty left end acts as a digit of length zero. *)
Definition first l := match l with [] => 0 | y::_ => 1+y end.
Lemma expose l : lc l = put (lc (tl l)) (first l).
Proof. destruct l; [apply const_unfold|reflexivity]. Qed.

(* Drain the emitted digits while retaining the top digit separately. *)
Fixpoint restore x l ps :=
  match ps with [] => (x,l) | p::ps => restore (1+p) (x::l) ps end.
Lemma restore_run i ps : forall x l,
  back i (lc (x::l)) (rc ps) -[i]=>
  let '(y,k) := restore x l ps in wave i (62+y) (lc k) right_end.
Proof.
  induction ps as [|p ps IH]; intros; cbn [restore].
  - apply (reset i (1+x) (lc l)).
  - eapply progress_trans; [apply (back_digit i p (lc (x::l)) (rc ps))|apply IH].
Qed.

Lemma zig_bulk i k n L R : forall p r,
  zig i p (k*2+n) r L R -[i]=>* zig i (k+p) n (k+r) L R.
Proof.
  induction k as [|k IH]; intros; [apply evstep_refl|].
  replace (S k*2+n) with (2+(k*2+n)) by lia.
  replace (S k+p) with (k+(1+p)) by lia. replace (S k+r) with (k+(1+r)) by lia.
  eapply evstep_trans; [apply progress_evstep, zig_once|apply IH].
Qed.

(* At each anchor the next left digit is about to join the wave. *)
Definition Frame := (list nat * nat * list nat)%type.
Definition decode i '(l,n,ps) := wave i (2+n) (lc l) (rc ps).
Definition next '(l,n,ps) : option Frame :=
  let k := Nat.div2 n in
  let p := first l + k in
  if Nat.odd n then
    match p with 0 => None | S p => Some (tl l,p,k::ps) end
  else let '(x,l') := restore (3+k) (p::tl l) ps in Some (l',60+x,[]).

Lemma wave_reduce i l k n ps :
  decode i (l,k*2+n,ps) -[i]=>
    zig i (1+(first l+k)) n (1+k) (lc (tl l)) (rc ps).
Proof.
  cbn [decode]. rewrite (expose l) at 1.
  replace (1+(first l+k)) with (k+(1+first l)) by lia. replace (1+k) with (k+1) by lia.
  eapply progress_evstep_trans; [apply to_zig|apply zig_bulk].
Qed.
Lemma spec i f :
  match next f with
  | Some f' => decode i f -[i]=> decode i f'
  | None => halts (machine i) (decode i f)
  end.
Proof.
  destruct f as [[l n] ps]; unfold next.
  pose proof (Nat.div2_odd n) as Hn. remember (Nat.div2 n) as k.
  destruct (Nat.odd n); cbn [Nat.b2n] in Hn.
  - replace n with (k*2+1) by lia.
    pose proof (wave_reduce i l k 1 ps) as H.
    destruct (first l+k) as [|p] eqn:E.
    + assert (l=[]) by (destruct l; cbn [first] in E; [reflexivity|lia]). subst l.
      eapply halts_evstep; [apply (stop i k (rc ps))|].
      apply progress_evstep. eapply progress_trans; [apply H|apply odd_exit].
    + eapply progress_trans; [apply H|apply odd_exit].
  - replace n with (k*2+0) by lia.
    pose proof (restore_run i ps (3+k) (first l+k::tl l)) as H.
    destruct (restore (3+k) (first l+k::tl l) ps) as [x r].
    eapply progress_trans; [apply wave_reduce|].
    eapply progress_trans; [apply even_exit|apply H].
Qed.

Definition init : Frame := ([12;8;5],85,[]).
Lemma seed i : c0 -[i]=>* decode i init.
Proof.
  destruct i; cbn [init decode wave put lc rc right_end digits machine];
    [apply without_counter with (n:=11886)|apply without_counter with (n:=11062)|apply without_counter with (n:=14041)];
    apply multistep_c_spec; vm_compute; repeat f_equal; apply const_unfold.
Qed.
Lemma model i : halts (machine i) c0 <-> iter_halts next init.
Proof.
  rewrite (halts_evstep_iff _ _ _ (seed i)).
  apply (halts_iff _ _ init next (decode i) (fun _=>True)); trivial.
  intros c _. specialize (spec i c); destruct (next c); tauto.
Qed.
Theorem eqv12 : halts tm1 c0 <-> halts tm2 c0.
Proof. rewrite (model V1), (model V2); reflexivity. Qed.
Theorem eqv13 : halts tm1 c0 <-> halts tm3 c0.
Proof. rewrite (model V1), (model V3); reflexivity. Qed.
End CarryWave.

Print Assumptions CarryWave.eqv12.
Print Assumptions CarryWave.eqv13.
