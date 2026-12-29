(* Stage 1 rows 12604 and 13067.  Both runs use the same five calls
   into an arbitrary common right half-tape. *)
From BusyCoq Require Import Individual62.
Require Import String.

Module Padding.
Definition tm := Eval compute in (TM_from_str "1RB0RA_1RC0RF_1RD1LE_1RE---_1LF1LE_1RA0LE").
Definition tm' := Eval compute in (TM_from_str "1RB1LC_1RC---_1LD1LC_1RE0LC_1RF0RE_1RA0RD").

Definition ren q := match q with
  A => C | B => D | C => E | D => F | E => A | F => B end.
Lemma same : Perm tm' tm ren.
Proof.
  split.
  - intros q s H; destruct q,s; cbv in H |- *; congruence.
  - intros q s w d q' H; destruct q,s; cbv in H |- *; inversion H; subst; reflexivity.
Qed.

(* At the five cuts the head reads A> 01 r, and returns with <E 01 r'.
   The extra copies of 10 in the left tape are traversed in pairs. *)
Inductive Phase := K0 | K1 | K2 | K3 | K4.
Definition prefix (b:bool) k :=
  let a := if b then 13%nat else 5%nat in
  let l := 0inf << 1 <* [0;1]^^a << 1 in
  let x := 0inf << 1 << 0 << 0 <* [0;1]^^a << 1 in
  let y := l << 0 << 1 in
  let z := match k with
  | K0 => x << 0 << 0
  | K1 => x << 1 << 0
  | K2 => y << 0 << 0 << 0 << 0
  | K3 => y << 0 << 0 << 1 << 0
  | K4 => y << 1 << 0
  end in z <* [0;1]^^(if b then 18 else 0)%nat.

Inductive Cut :=
| call (k:Phase) (r:side)
| ret (k:Phase) (r:side)
| scan (k:Phase) (w:list Sym) (q:Q) (r:side).

Definition cfg b c := match c with
| call k r => prefix b k {{A}}> 0 >> 1 >> r
| ret k r => prefix b k <{{E}} 0 >> 1 >> r
| scan k w q r => w *> (prefix b k << 1 << 0 << 1) {{q}}> r
end.

Definition next k r := match k with
| K0 => call K1 r
| K1 => call K2 r
| K2 => call K3 r
| K3 => call K4 (0 >> 1 >> r)
| K4 => call K0 (0 >> 1 >> r)
end.

(* At A> 010 the last written 1 guards the shared excursion.  Its first
   leftward crossing must be by E or F, both of which leave in state E. *)
Definition f c := match c with
| call k (1 >> r) => Some (ret k (0 >> r))
| call k (0 >> r) => Some (scan k [] A r)
| ret k r => Some (next k r)
| scan k w q (s >> r) =>
  match tm (q,s) with
  | None => None
  | Some (t,R,p) => Some (scan k (t::w) p r)
  | Some (t,L,p) =>
    match w with
    | x::w' => Some (scan k w' p (x >> t >> r))
    | [] => Some (ret k ((match p with E => 1 | _ => 0 end) >> t >> r))
    end
  end
end.

Ltac run n := apply (multistep_progress _ n); apply multistep_c_spec; solve_const0_eq.
Lemma advance b k r : cfg b (ret k r) -[tm]->+ cfg b (next k r).
Proof.
  destruct b,k;
    [run 74 | run 258 | run 74 | run 76 | run 136
    |run 2 | run 90 | run 2 | run 4 | run 32].
Qed.

Lemma f_spec b c : match f c with
  | Some d => cfg b c -[tm]->+ cfg b d
  | None => halts tm (cfg b c)
  end.
Proof.
  destruct c as [k [[] r]|k r|k w q [s r]].
  - run 2.
  - run 4.
  - apply advance.
  - destruct q,s; cbn [f tm]; try destruct w; cbn [cfg]; esx.
Qed.

Definition start := call K0 ([0;1]^^5 *> 0inf).
Lemma entry (b:bool) :
  (if b then C else A);; tape0 -[tm]->* cfg b start.
Proof.
  apply multistep_evstep_iff. destruct b; [exists 1550%nat | exists 188%nat];
    apply multistep_c_spec; solve_const0_eq.
Qed.

Lemma model (b:bool) :
  halts tm ((if b then C else A);; tape0) <-> iter_halts f start.
Proof.
  rewrite (halts_evstep_iff _ _ _ (entry b)).
  apply (halts_iff _ _ _ _ _ (fun _ => True)); trivial.
  intros c _. specialize (f_spec b c). destruct (f c); tauto.
Qed.

Theorem eqv : halts tm c0 <-> halts tm' c0.
Proof.
  rewrite (model false), <-(model true). symmetry.
  split; intro H; [exact (perm_halts _ _ _ A tape0 same H)
                  |exact (perm_halts' _ _ _ A tape0 same H)].
Qed.
End Padding.
Print Assumptions Padding.eqv.
