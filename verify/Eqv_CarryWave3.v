From BusyCoq Require Import Individual62 Eqv_CarryWave.
Require Import Lia List PeanoNat.
Import ListNotations.
Require Import String.

(** * A third holdout with the carry-wave map of Eqv_CarryWave.v

    tm3 = 1RB0LD_1LC1RD_0LE1LA_0RB1RD_---0LF_1RA1LF   (bbchallenge 141594)
    tm1 = 1RB1RA_1LC0RC_1RE0LD_0RE0LF_1RA---_1RB1LF   (bbchallenge 141118)

    Both are BB(6) holdouts.  The tables are 6 to 8 transitions apart even up
    to renaming states, and tm3 does not write tm1's tapes step by step, but
    it runs the same orbit: [halts3_iff] proves

        halts tm3 c0 <-> iter_halts next [26; 13; 9; 6]

    with the map [CarryWave.next] of Eqv_CarryWave.v, so [eqv13]: tm3 halts
    iff tm1 does (and iff tm2 does, by [CarryWave.eqv12]).  None of them is
    decided.

    tm3's tape is a row of digits with one gap, two 0s side by side, the head
    in state B on the second.  One round moves two 1s out of the block at the
    gap, one to each neighbour.  An even block is used up and the gap moves on
    to the block on its left; an odd block keeps one 1, the gap closes, and D
    runs to the right end of the tape to start the next gap.  The wave of
    value [a] of tm1 is the gap at a block of [a + 1] 1s here ([W3]): an odd
    wave value passing on is an even block passing on, an even value stopping
    is an odd block closing, and the halt at value 1 is the halt at block 1.
    The five rules of [CarryWave.Sim] are proved for tm3 below.

    Lean version: [halts_iff_iter] in
    holdouts/1RB0LD_1LC1RD_0LE1LA_0RB1RD_---0LF_1RA1LF/lean/SameOrbit.lean of
    https://github.com/fractal-geometry-explorer/busy-beaver-explorer. *)

Module CarryWave3.

Import CarryWave.

Open Scope string.
Definition tm3 := Eval compute in (TM_from_str "1RB0LD_1LC1RD_0LE1LA_0RB1RD_---0LF_1RA1LF").
Close Scope string.
Open Scope list.
Open Scope nat.
Notation "c -3->+ c'" := (c -[ tm3 ]->+ c') (at level 40).
Notation "c -3->* c'" := (c -[ tm3 ]->* c') (at level 40).
Open Scope sym.

(** * The gap machine

    The tape is a row of digits with one gap, two 0s side by side, the head in
    state B on the second.  [G3 b ls rs] is [(ls) 0 1^b 0 B>0 (rs)].  One round
    moves two 1s out of the block [b] at the gap, one to each neighbour.  An
    even block is used up and the gap moves on to the block on its left; an odd
    block keeps one 1, the gap closes, and D runs to the right end of the tape
    to start the next gap.  The wave of value [a] of tm1 is the gap at a block
    of [a + 1] 1s here ([W3]). *)

Definition G3 (b : nat) (ls rs : list nat) : Q * tape :=
  enc ls <* [0] <* [1]^^b <* [0] {{B}}> [0] *> enc rs.

(** A cycle start: [G3 2 (4 :: 6 :: 7 :: 14 :: ds) []], the gap at the right end. *)
Definition P3 (ds : list nat) : Q * tape :=
  enc ds <* [0] <* [1]^^14 <* [0] <* [1]^^7 <* [0] <* [1]^^6 <* [0] <* [1]^^4 <* [0] <* [1;1] <* [0]
    {{B}}> const 0.

Definition W3 (a : nat) (rs ps : list nat) : Q * tape := G3 (S a) rs (0%nat :: ps ++ F5).

Lemma t3_cycle x L :
  L <* [0] <* [1]^^x <* [0] <* [1]^^14 <* [0] <* [1]^^7 <* [0] <* [1]^^6 <* [0] <* [1]^^4 <* [0]
    <* [1;1] <* [0] {{B}}> const 0 -3->+
  L <* [0] <* [1]^^x <* [1]^^62 <* [0] {{B}}> [0;0] *> enc F5.
Proof. cbn [enc F5]. execute. Qed.

Lemma t3_round b L R :
  L <* [0] <* [1]^^(S (S (S b))) <* [0] {{B}}> [0] *> R -3->+
  L <* [1] <* [0] <* [1]^^(S b) <* [0] {{B}}> [0;1] *> R.
Proof. execute_with_shift_rule. Qed.

Lemma t3_round2 L R :
  L <* [0] <* [1;1] <* [0] {{B}}> [0] *> R -3->+ L <* [1] <* [0] {{B}}> [0;0;1] *> R.
Proof. execute. Qed.

Lemma t3_dissolve L R :
  L <* [1] <* [0] <* [1] <* [0] {{B}}> [0] *> R -3->+ L <* [1] {{D}}> [0;1;1;1] *> R.
Proof. execute. Qed.

Lemma t3_dblock x L R :
  L {{D}}> [0] *> [1]^^(S x) *> R -3->+ L <* [0] <* [1]^^(S x) {{D}}> R.
Proof. execute_with_shift_rule. Qed.

Lemma t3_dend L : L {{D}}> [0] *> const 0 -3->+ L <* [0] {{B}}> const 0.
Proof. execute. Qed.

Lemma t3_halt R :
  const 0 <* [1] <* [0] {{B}}> [0;0;1;0] *> R -3->* const 0 {{E}}> [0;0;1;1;1;1;0;1;0] *> R.
Proof. execute. Qed.

Lemma t3_start : c0 -3->* P3 d0.
Proof. unfold P3, d0. cbn [enc]. run_from_blank 7741. Qed.

Lemma t3_rounds m : forall b k n L R,
  L <* [1]^^k <* [0] <* [1]^^(S b + 2 * m) <* [0] {{B}}> [0] *> [1]^^n *> R -3->*
  L <* [1]^^(k + m) <* [0] <* [1]^^(S b) <* [0] {{B}}> [0] *> [1]^^(n + m) *> R.
Proof.
  induction m as [|m IH]; intros b k n L R.
  - rewrite !Nat.add_0_r. apply evstep_refl.
  - replace (Datatypes.S b + 2 * Datatypes.S m) with (Datatypes.S (Datatypes.S (Datatypes.S (b + 2 * m)))) by lia.
    eapply evstep_trans; [apply progress_evstep, (t3_round (b + 2 * m) (L <* [1]^^k) ([1]^^n *> R)) |].
    replace (k + Datatypes.S m) with (Datatypes.S k + m) by lia.
    replace (n + Datatypes.S m) with (Datatypes.S n + m) by lia.
    apply (IH b (Datatypes.S k) (Datatypes.S n) L R).
Qed.

Lemma t3_drun rs : forall ls, Pos rs ->
  enc ls {{D}}> [0] *> enc rs -3->* enc (rev rs ++ ls) {{D}}> [0] *> const 0.
Proof.
  induction rs as [|r rs IH]; intros ls Hr.
  - apply evstep_refl.
  - apply pos_cons in Hr. destruct Hr as [Hr1 Hr].
    destruct r as [|x]; [lia|].
    eapply evstep_trans; [apply progress_evstep, (t3_dblock x (enc ls) ([0] *> enc rs)) |].
    rewrite enc_rev_app. apply (IH (Datatypes.S x :: ls) Hr).
Qed.

Lemma t3_odd j y rs ps : W3 (2 * j + 3) (y :: rs) ps -3->+ W3 (y + j + 1) rs (j + 2 :: ps).
Proof.
  unfold W3, G3. cbn [enc app].
  replace (Datatypes.S (2 * j + 3)) with (Datatypes.S 1 + 2 * (j + 1)) by lia.
  eapply evstep_progress_trans;
    [apply (t3_rounds (j + 1) 1 y 0 (enc rs <* [0]) ([0] *> enc (ps ++ F5))) |].
  replace (Datatypes.S (y + j + 1)) with (Datatypes.S (y + (j + 1))) by lia.
  replace (j + 2) with (Datatypes.S (0 + (j + 1))) by lia.
  apply (t3_round2 (enc rs <* [0] <* [1]^^(y + (j + 1))) ([1]^^(0 + (j + 1)) *> [0] *> enc (ps ++ F5))).
Qed.

Lemma rev_F5 u ps ls : rev (u :: ps ++ F5) ++ ls = 2 :: 4 :: 6 :: 7 :: 14 :: (rev ps ++ u :: ls).
Proof. cbn [rev]. rewrite rev_app_distr. cbn. rewrite <- !app_assoc. reflexivity. Qed.

Lemma t3_even j y rs ps : Big ps ->
  W3 (2 * j + 2) (y :: rs) ps -3->+ P3 (rev ps ++ (j + 4) :: (y + j + 1) :: rs).
Proof.
  intros Hp. unfold W3, P3, G3. cbn [enc app].
  replace (Datatypes.S (2 * j + 2)) with (Datatypes.S 0 + 2 * (j + 1)) by lia.
  eapply evstep_progress_trans;
    [apply (t3_rounds (j + 1) 0 y 0 (enc rs <* [0]) ([0] *> enc (ps ++ F5))) |].
  replace (y + (j + 1)) with (Datatypes.S (y + j)) by lia.
  eapply progress_evstep_trans;
    [apply (t3_dissolve (enc rs <* [0] <* [1]^^(y + j)) ([1]^^(0 + (j + 1)) *> [0] *> enc (ps ++ F5))) |].
  replace (j + 4) with (Datatypes.S (Datatypes.S (Datatypes.S (j + 1)))) by lia.
  match goal with |- ?c -[ tm3 ]->* _ =>
    replace c with (enc (Datatypes.S (y + j) :: rs) {{D}}>
      [0] *> enc (Datatypes.S (Datatypes.S (Datatypes.S (j + 1))) :: ps ++ F5)) by reflexivity end.
  eapply evstep_trans;
    [apply (t3_drun (Datatypes.S (Datatypes.S (Datatypes.S (j + 1))) :: ps ++ F5) (Datatypes.S (y + j) :: rs)) |].
  - apply pos_cons. split; [lia|]. intros x Hx. apply in_app_or in Hx. destruct Hx as [Hx | Hx].
    + apply Hp in Hx. lia.
    + repeat destruct Hx as [<- | Hx]; try lia. destruct Hx.
  - rewrite rev_F5. replace (y + j + 1) with (Datatypes.S (y + j)) by lia.
    apply progress_evstep, t3_dend.
Qed.

Lemma t3_nil a ps : W3 a [] ps = W3 a [0%nat] ps.
Proof. unfold W3, G3. rewrite enc_nil0. reflexivity. Qed.

Lemma t3_one ps : halts tm3 (W3 1 [] ps).
Proof.
  unfold W3, G3. cbn [enc].
  eapply halts_evstep; [| eapply progress_evstep, (t3_round2 (const 0) ([0] *> enc (ps ++ F5)))].
  eapply halts_evstep; [| apply t3_halt]. apply halted_halts. reflexivity.
Qed.

Lemma t3_cyc x rs : P3 (x :: rs) -3->+ W3 (x + 61) rs [].
Proof.
  unfold P3, W3, G3. cbn [enc app].
  replace ([1]^^(Datatypes.S (x + 61)) *> [0] *> enc rs) with ([1]^^62 *> [1]^^x *> [0] *> enc rs)
    by (rewrite lpow1_add; f_equal; f_equal; lia).
  apply t3_cycle.
Qed.

Theorem halts3_iff : halts tm3 c0 <-> iter_halts next d0.
Proof.
  apply (sim_halts_iff tm3 P3 W3 t3_cyc (fun j y rs ps _ => t3_odd j y rs ps) t3_even t3_nil
    (fun ps _ => t3_one ps) t3_start).
Qed.

(** * tm3 halts iff tm1 halts *)

Theorem eqv13 : halts tm1 c0 <-> halts tm3 c0.
Proof. rewrite halts1_iff, halts3_iff. reflexivity. Qed.

End CarryWave3.

Print Assumptions CarryWave3.eqv13.
