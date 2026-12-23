(** Halting of 1RB0LD_1LC1RE_1LA1RC_1RA0LC_0RF---_0LD1RB.

   Between two visits of the head to the right end the tape is a list of codes (module Tape).
   Cut at the 3s, the list becomes a row of words with gaps between them, and one visit goes
   through the words from right to left: each word changes by a fixed rule, may pass the visit
   on to its left neighbour, and may take a 3 from the gap on its left (module Word).

   The word at the left end aside, every word that occurs falls after a few visits into
   one of three periodic orbits, those of [2], [9] and [5;2;2;6].  So a word, the times at which it was
   made, seen from the right and from the left, and its gap give its state at every later
   visit, and only three things can happen: a gap is used up and two words merge, the leftmost
   word turns, or a full frame leaves a new [2] at the right end.  Module Mach computes the
   next of these events; it looks for the first gap to be used up in a stack of blocks that
   carry summaries, and does not go through the visits in between.

   In the end the same events come back again and again, each time at twice the clock
   or later.  Then the numbers are written a Y + b k + c, one round of events is run once for all
   k < n and all Y above a bound, and n rounds are done in one step (jump, far; modules Shift,
   Cut and Leap).

   The run, 1.4 * 10^7 steps of Mach.tick2 with 52 leaps, is done by native_compute in about
   one minute and 3.3 GB. *)

From BusyCoq Require Individual62 Eqb.
From Coq Require Arith ZArith NArith Znumtheory Lia Bool PrimInt63 Uint63 Sint63.
From Coq Require Import String List.
Import ListNotations.

Definition tm := Eval compute in (Individual62.TM_from_str "1RB0LD_1LC1RE_1LA1RC_1RA0LC_0RF---_0LD1RB").

(** * The tape between two visits to the right end *)
Module Tape.
Import Individual62.
Import Lia List String. Import ListNotations.
Set Default Goal Selector "!".
Notation "c --> c'" := (c -[ tm ]->* c') (at level 40).
Notation "c -->+ c'" := (c -[ tm ]->+ c') (at level 40).

Lemma shift2 l r : l << 1 << 1 << 1 {{C}}> 0 >> 0 >> r --> l << 1 {{C}}> 0 >> 0 >> 1 >> 0 >> r.
Proof. execute. Qed.


Definition Z (k : nat) : list Sym := [1;0]^^k ++ [0].

Lemma base_even l r : l << 0 << 1 << 1 {{C}}> 0 >> r --> l {{C}}> 0 >> 0 >> 0 >> 1 >> r.
Proof. execute. Qed.

Lemma turn1 l r : l << 0 << 1 {{C}}> 0 >> r --> l << 1 << 1 {{B}}> 1 >> r.
Proof. execute. Qed.

Lemma r_P3 l r : l {{B}}> 1 >> 0 >> 1 >> 0 >> 1 >> 0 >> r --> l << 1 << 1 << 1 << 1 << 0 << 1 {{B}}> r.
Proof. execute. Qed.

Lemma r_Z3 l r : l {{B}}> 1 >> 0 >> 1 >> 0 >> 1 >> 0 >> 0 >> r --> l << 1 << 1 << 1 {{B}}> 1 >> 0 >> 1 >> 0 >> r.
Proof. execute. Qed.

Lemma r_Z1 l r : l {{B}}> 1 >> 0 >> 0 >> r --> l << 1 << 1 << 1 {{B}}> r.
Proof. execute. Qed.





Lemma blank_turn l r : l << 0 {{C}}> 0 >> 0 >> 0 >> r --> l << 1 << 1 << 1 << 1 {{B}}> r.
Proof. execute. Qed.

Lemma ones_pair l n : l <* [1]^^(S (S n)) = (l <* [1]^^n) << 1 << 1.
Proof.
  replace (S (S n)) with (2 + n) by lia. rewrite lpow_add. rewrite Str_app_assoc. reflexivity.
Qed.

Lemma ones_shift l n : (l << 1) <* [1]^^n = (l <* [1]^^n) << 1.
Proof.
  induction n as [|n IH]; [reflexivity|].
  change (S n) with (1 + n). rewrite !lpow_add. rewrite !Str_app_assoc. cbn [lpow app Str_app].
  rewrite IH. reflexivity.
Qed.

Lemma shiftk j : forall l r,
  (l << 1) <* [1]^^(2*j) {{C}}> 0 >> 0 >> r --> (l << 1) {{C}}> 0 >> 0 >> [1;0]^^j *> r.
Proof.
  induction j as [|j IH]; intros l r.
  - finish.
  - replace (2 * S j) with (S (S (2 * j))) by lia. rewrite ones_pair. rewrite ones_shift.
    eapply evstep_trans; [apply shift2|].
    rewrite <- ones_shift.
    eapply evstep_trans; [apply (IH l (1 >> 0 >> r))|].
    change (1 >> 0 >> r) with ([1;0] *> r). rewrite lpow_shift'. finish.
Qed.

Lemma split_last_pair l n : l <* [1]^^(S (S n)) = (l << 1 << 1) <* [1]^^n.
Proof.
  replace (S (S n)) with (n + 2) by lia. rewrite lpow_add, Str_app_assoc. reflexivity.
Qed.

Lemma left_even k l r : 1 <= k ->
  (l << 0) <* [1]^^(2*k) {{C}}> 0 >> 0 >> 0 >> r --> l {{C}}> 0 >> 0 >> 0 >> Z k *> r.
Proof.
  intros Hk. destruct k as [|k]; [lia|].
  replace (2 * S k) with (S (S (2 * k))) by lia. rewrite split_last_pair.
  eapply evstep_trans; [apply (shiftk k (l << 0 << 1) (0 >> r))|].
  eapply evstep_trans; [apply base_even|].
  unfold Z. apply evstep_refl'. cbn [lpow app Str_app]. rewrite Str_app_assoc. reflexivity.
Qed.
Lemma turn_odd k l r : 1 <= k ->
  (l << 0) <* [1]^^(2*k-1) {{C}}> 0 >> 0 >> 0 >> r --> l << 1 << 1 {{B}}> Z k *> r.
Proof.
  intros Hk. destruct k as [|k]; [lia|].
  replace (2 * S k - 1) with (2 * k + 1) by lia. rewrite lpow_add, Str_app_assoc. cbn [lpow app Str_app].
  eapply evstep_trans; [apply (shiftk k (l << 0) (0 >> r))|].
  eapply evstep_trans; [apply turn1|].
  unfold Z. apply evstep_refl'. cbn [lpow app Str_app]. rewrite Str_app_assoc. reflexivity.
Qed.

Definition Gl : list Sym := [1;0;1;1;1;1].   (* G = 111101 as it lies on the left side, nearest first *)

Lemma rP3n n : forall l r, l {{B}}> [1;0]^^(3*n) *> r --> (l <* Gl^^n) {{B}}> r.
Proof.
  induction n as [|n IH]; intros l r.
  - finish.
  - replace (3 * S n) with (3 + 3 * n) by lia. rewrite lpow_add, Str_app_assoc. cbn [lpow app Str_app].
    eapply evstep_trans; [apply r_P3|].
    eapply evstep_trans; [apply IH|].
    apply evstep_refl'. change (1 >> 0 >> 1 >> 1 >> 1 >> 1 >> l) with (Gl *> l). rewrite lpow_shift'. cbn [lpow]. rewrite Str_app_assoc. reflexivity.
Qed.

Definition ones (n : nat) : list sym := [1]^^n.
Fixpoint body (cs : list nat) : list sym :=
  match cs with [] => [] | a :: r => [0] ++ ones (3 * a - 1) ++ body r end.
Definition leftOf (cells : list sym) : side := const 0 <* rev cells.

Lemma ones_rev n : rev (ones n) = ones n.
Proof.
  unfold ones. induction n as [|n IH]; [reflexivity|].
  change ([1]^^(S n)) with ([1] ++ [1]^^n). rewrite rev_app_distr, IH. change (rev [S1]) with [S1].
  apply lpow_shift.
Qed.

Lemma leftOf_snoc cells c : leftOf (cells ++ [c]) = leftOf cells << c.
Proof. unfold leftOf. rewrite rev_app_distr. reflexivity. Qed.

Lemma leftOf_ones cells n : leftOf (cells ++ ones n) = leftOf cells <* [1]^^n.
Proof. unfold leftOf. rewrite rev_app_distr, ones_rev, Str_app_assoc. reflexivity. Qed.

Lemma leftOf_app cells xs : leftOf (cells ++ xs) = leftOf cells <* rev xs.
Proof. unfold leftOf. rewrite rev_app_distr, Str_app_assoc. reflexivity. Qed.

Definition Zc (y : nat) : list sym := Z (3 * Nat.div2 y + 1).
Definition Zs (Y : list nat) : list sym := List.concat (map Zc Y).
Definition oddc (y : nat) : Prop := exists r, y = 2 * r + 1 /\ 1 <= r.

Lemma body_snoc Y a : body (Y ++ [a]) = body Y ++ [0] ++ ones (3 * a - 1).
Proof. induction Y as [|z Y IH]; cbn [body app]; [rewrite app_nil_r; reflexivity|]. rewrite IH. rewrite <- !app_assoc. reflexivity. Qed.

Lemma div2_odd k : Nat.div2 (2 * k + 1) = k.
Proof.
  induction k as [|k IH]; [reflexivity|].
  replace (2 * S k + 1) with (S (S (2 * k + 1))) by lia. cbn [Nat.div2]. rewrite IH. reflexivity.
Qed.

Lemma scan Y : forall pre r, Forall oddc Y ->
  leftOf (pre ++ body Y) {{C}}> 0 >> 0 >> 0 >> r --> leftOf pre {{C}}> 0 >> 0 >> 0 >> Zs Y *> r.
Proof.
  induction Y as [|y Y IH] using rev_ind; intros pre r HY.
  - rewrite app_nil_r. finish.
  - apply Forall_app in HY as [HY Hy]. inversion Hy as [|? ? [k [Hk Hk1]] _]; subst.
    rewrite body_snoc. replace (3 * (2 * k + 1) - 1) with (2 * (3 * k + 1)) by lia.
    rewrite app_assoc, app_assoc, leftOf_ones, leftOf_snoc.
    eapply evstep_trans; [apply left_even; lia|].
    eapply evstep_trans; [apply IH; assumption|].
    unfold Zs. rewrite map_app, List.concat_app. cbn [map List.concat]. rewrite app_nil_r.
    unfold Zc. rewrite div2_odd. rewrite Str_app_assoc. finish.
Qed.

Definition Gw : list sym := [1;1;1;1;0;1].
Lemma rev_Gw : rev Gw = Gl. Proof. reflexivity. Qed.
Lemma rev_Gwn n : rev (Gw^^n) = Gl^^n.
Proof.
  induction n as [|n IH]; [reflexivity|].
  change (Gw^^S n) with (Gw ++ Gw^^n). rewrite rev_app_distr, IH, rev_Gw. apply lpow_shift.
Qed.

Lemma P3_split n r : [1;0]^^(3 * n + 3) *> 0 >> r = [1;0]^^(3 * n) *> 1 >> 0 >> 1 >> 0 >> 1 >> 0 >> 0 >> r.
Proof. rewrite lpow_add, Str_app_assoc. reflexivity. Qed.

(* B followed by P^(3n) Z_3: writes G^n 111 and leaves P^2 *)
Lemma wZ3 n cells r :
  leftOf cells {{B}}> [1;0]^^(3 * n + 3) *> 0 >> r --> leftOf (cells ++ Gw^^n ++ [1;1;1]) {{B}}> 1 >> 0 >> 1 >> 0 >> r.
Proof.
  rewrite P3_split.
  eapply evstep_trans; [apply rP3n|].
  eapply evstep_trans; [apply r_Z3|].
  apply evstep_refl'. rewrite leftOf_app, rev_app_distr, rev_Gwn. reflexivity.
Qed.

Definition outY (Y : list nat) : list sym := List.concat (map (fun y => Gw^^(Nat.div2 y) ++ [1;1;1]) Y).

Lemma Z_P2 k r : [1;0]^^2 *> Z k *> r = [1;0]^^(k + 2) *> 0 >> r.
Proof. unfold Z. rewrite Str_app_assoc. rewrite <- (Str_app_assoc ([1;0]^^2)). rewrite <- lpow_add. rewrite (PeanoNat.Nat.add_comm 2 k). reflexivity. Qed.

Lemma rphase Y : forall cells tail, Forall oddc Y ->
  leftOf cells {{B}}> 1 >> 0 >> 1 >> 0 >> Zs Y *> tail -->
  leftOf (cells ++ outY Y) {{B}}> 1 >> 0 >> 1 >> 0 >> tail.
Proof.
  induction Y as [|y Y IH]; intros cells tail HY.
  - rewrite app_nil_r. finish.
  - inversion HY as [|? ? [k [Hk Hk1]] HY']; subst.
    unfold Zs. cbn [map List.concat]. rewrite Str_app_assoc. unfold Zc. rewrite div2_odd.
    set (rest := List.concat _).
    change (1 >> 0 >> 1 >> 0 >> Z (3 * k + 1) *> rest *> tail) with ([1;0]^^2 *> Z (3 * k + 1) *> rest *> tail).
    rewrite Z_P2. replace (3 * k + 1 + 2) with (3 * k + 3) by lia.
    eapply evstep_trans; [apply wZ3|].
    eapply evstep_trans; [apply IH; assumption|].
    unfold outY. cbn [map List.concat]. rewrite div2_odd. rewrite !app_assoc. finish.
Qed.

Fixpoint blocks (ls : list nat) : list sym :=
  match ls with
  | [] => []
  | [l] => ones l
  | l :: r => ones l ++ [0] ++ blocks r
  end.

Lemma blocks_cons l r : r <> [] -> blocks (l :: r) = ones l ++ [0] ++ blocks r.
Proof. destruct r; [congruence|]. reflexivity. Qed.

Lemma blocks_snoc L p : L <> [] -> blocks (L ++ [p]) = blocks L ++ [0] ++ ones p.
Proof.
  induction L as [|l L IH]; intros H; [congruence|].
  destruct L as [|l' L].
  - reflexivity.
  - cbn [app]. rewrite blocks_cons by (destruct L; discriminate).
    change (l' :: L ++ [p]) with ((l' :: L) ++ [p]). rewrite IH by discriminate.
    rewrite (blocks_cons l (l' :: L)) by discriminate. rewrite <- !app_assoc. reflexivity.
Qed.

Lemma ones_add m n : ones m ++ ones n = ones (m + n).
Proof. unfold ones. rewrite lpow_add. reflexivity. Qed.

Lemma blocks_ext L p m : blocks (L ++ [p]) ++ ones m = blocks (L ++ [p + m]).
Proof.
  destruct L as [|l L].
  - cbn. apply ones_add.
  - rewrite !blocks_snoc by discriminate. rewrite <- !app_assoc, ones_add. reflexivity.
Qed.

Inductive Piece := PG | PT | P4 | P1 | P2.
Definition pcells (x : Piece) : list sym :=
  match x with PG => Gw | PT => [1;1;1] | P4 => [1;1;1;1] | P1 => [1] | P2 => [1;1] end.
Definition pw (ls : list nat) (x : Piece) : list nat :=
  match rev ls with
  | [] => ls
  | p :: r => match x with
              | PG => rev r ++ [p + 4; 1%nat]
              | PT => rev r ++ [p + 3]
              | P4 => rev r ++ [p + 4]
              | P1 => rev r ++ [p + 1]
              | P2 => rev r ++ [p + 2]
              end
  end.

Lemma pw_ok ls x : ls <> [] -> blocks ls ++ pcells x = blocks (pw ls x).
Proof.
  intros H. unfold pw. destruct (rev ls) as [|p r] eqn:E.
  - exfalso. apply H. apply (f_equal (@rev nat)) in E. rewrite rev_involutive in E. exact E.
  - assert (Hl : ls = rev r ++ [p]) by (rewrite <- (rev_involutive ls), E; reflexivity).
    rewrite Hl. destruct x; cbn [pcells].
    + change Gw with (ones 4 ++ [0] ++ ones 1). rewrite app_assoc, blocks_ext.
      rewrite <- (app_nil_r (rev r ++ [p + 4])) at 1.
      replace (rev r ++ [p + 4; 1%nat]) with ((rev r ++ [p + 4]) ++ [1%nat]) by (rewrite <- app_assoc; reflexivity).
      rewrite (blocks_snoc (rev r ++ [p + 4])) by (destruct (rev r); discriminate). rewrite app_nil_r. reflexivity.
    + change [1;1;1] with (ones 3). apply blocks_ext.
    + change [1;1;1;1] with (ones 4). apply blocks_ext.
    + change [1] with (ones 1). apply blocks_ext.
    + change [1;1] with (ones 2). apply blocks_ext.
Qed.

Definition pws (ls : list nat) (xs : list Piece) : list nat := fold_left pw xs ls.

Lemma pw_nonempty ls x : ls <> [] -> pw ls x <> [].
Proof.
  intros H. unfold pw. destruct (rev ls) as [|p r]; [assumption|].
  destruct x; destruct (rev r); discriminate.
Qed.

Lemma pws_ok xs : forall ls, ls <> [] -> blocks ls ++ List.concat (map pcells xs) = blocks (pws ls xs).
Proof.
  induction xs as [|x xs IH]; intros ls H.
  - cbn. apply app_nil_r.
  - cbn [map List.concat pws fold_left]. rewrite app_assoc, pw_ok by assumption.
    apply IH. apply pw_nonempty, H.
Qed.

Definition tailT (t : bool) : side := if t then 1 >> const 0 else const 0.
Lemma r_end1c l : l {{B}}> 1 >> 0 >> 1 >> 0 >> 1 >> const 0 --> l << 1 << 1 << 1 << 1 {{C}}> 0 >> 0 >> 0 >> 1 >> const 0.
Proof. execute. Qed.
Lemma r_end0c l : l {{B}}> 1 >> 0 >> 1 >> 0 >> const 0 --> l << 1 {{C}}> 0 >> 0 >> 0 >> 1 >> const 0.
Proof. execute. Qed.
Definition cfgB (ls : list nat) (t : bool) : Q * tape := leftOf (blocks ls) {{C}}> 0 >> 0 >> 0 >> tailT t.
Definition yl (y : nat) : nat := 3 * y - 1.

Lemma blocks_body L Y : L <> [] -> blocks (L ++ map yl Y) = blocks L ++ body Y.
Proof.
  revert L. induction Y as [|y Y IH]; intros L H.
  - rewrite !app_nil_r. reflexivity.
  - change (L ++ map yl (y :: Y)) with (L ++ [yl y] ++ map yl Y). rewrite app_assoc.
    rewrite IH by (destruct L; [congruence|discriminate]). rewrite blocks_snoc by assumption.
    cbn [body]. rewrite <- !app_assoc. reflexivity.
Qed.

Definition piecesY (Y : list nat) : list Piece := List.concat (map (fun y => repeat PG (Nat.div2 y) ++ [PT]) Y).

Lemma pcells_G n : List.concat (map pcells (repeat PG n)) = Gw^^n.
Proof. induction n as [|n IH]; [reflexivity|]. cbn [repeat map List.concat]. rewrite IH. reflexivity. Qed.

Lemma pcells_Y Y : List.concat (map pcells (piecesY Y)) = outY Y.
Proof.
  induction Y as [|y Y IH]; [reflexivity|].
  unfold piecesY, outY in *. cbn [map List.concat]. rewrite !map_app, !List.concat_app, IH, pcells_G.
  reflexivity.
Qed.

Definition endp (t : bool) : Piece := if t then P4 else P1.

(* the rightmost even code a = 2q is not the first block *)
Theorem frame_normal LX q Y t : LX <> [] -> 1 <= q -> Forall oddc Y ->
  cfgB (LX ++ [6 * q - 1] ++ map yl Y) t -->
  cfgB (pws LX ([P2] ++ repeat PG (q - 1) ++ [PT] ++ piecesY Y ++ [endp t])) true.
Proof.
  intros HL Hq HY. unfold cfgB.
  rewrite app_assoc, blocks_body by (destruct LX; [congruence|discriminate]).
  eapply evstep_trans; [apply scan; assumption|].
  rewrite blocks_snoc by assumption. rewrite app_assoc, leftOf_ones, leftOf_snoc.
  replace (6 * q - 1) with (2 * (3 * q) - 1) by lia.
  eapply evstep_trans; [apply turn_odd; lia|].
  rewrite <- leftOf_snoc, <- leftOf_snoc. change ((blocks LX ++ [1]) ++ [1]) with ((blocks LX ++ [1]) ++ [1]).
  rewrite <- app_assoc. cbn [app].
  unfold Z. replace (3 * q) with (3 * (q - 1) + 3) by lia. rewrite Str_app_assoc.
  eapply evstep_trans; [apply wZ3|].
  eapply evstep_trans; [apply rphase; assumption|].
  rewrite <- (pws_ok _ LX HL). cbn [map List.concat].
  rewrite map_app, List.concat_app, pcells_G. cbn [map List.concat].
  rewrite map_app, List.concat_app, pcells_Y. cbn [map List.concat pcells].
  destruct t; cbn [tailT endp pcells].
  - eapply evstep_trans; [apply r_end1c|]. rewrite <- !leftOf_snoc. apply evstep_refl'. f_equal. f_equal. f_equal.
    rewrite !app_nil_r, <- !app_assoc. reflexivity.
  - eapply evstep_trans; [apply r_end0c|]. rewrite <- !leftOf_snoc. apply evstep_refl'. f_equal. f_equal. f_equal.
    rewrite !app_nil_r, <- !app_assoc. reflexivity.
Qed.

Lemma c0_zero : const 0 = const 0 << 0. Proof. apply const_unfold. Qed.
Lemma leftOf_ones0 n : leftOf (ones n) = (const 0 << 0) <* [1]^^n.
Proof. unfold leftOf. rewrite ones_rev. rewrite <- c0_zero. reflexivity. Qed.

Lemma right_from_Z q Y t cells : 1 <= q -> Forall oddc Y -> cells <> [] ->
  leftOf (blocks cells) {{B}}> Z (3 * q) *> Zs Y *> tailT t -->
  cfgB (pws cells (repeat PG (q - 1) ++ [PT] ++ piecesY Y ++ [endp t])) true.
Proof.
  intros Hq HY Hc. unfold cfgB.
  unfold Z. replace (3 * q) with (3 * (q - 1) + 3) by lia. rewrite Str_app_assoc.
  eapply evstep_trans; [apply wZ3|].
  eapply evstep_trans; [apply rphase; assumption|].
  rewrite <- (pws_ok _ cells Hc).
  rewrite map_app, List.concat_app, pcells_G.
  rewrite !map_app, !List.concat_app, pcells_Y. cbn [map List.concat pcells].
  destruct t; cbn [tailT endp pcells].
  - eapply evstep_trans; [apply r_end1c|]. rewrite <- !leftOf_snoc. apply evstep_refl'. f_equal. f_equal. f_equal.
    rewrite !app_nil_r, <- !app_assoc. reflexivity.
  - eapply evstep_trans; [apply r_end0c|]. rewrite <- !leftOf_snoc. apply evstep_refl'. f_equal. f_equal. f_equal.
    rewrite !app_nil_r, <- !app_assoc. reflexivity.
Qed.

(* N head whose first code 2q is the rightmost even code *)
Theorem frame_first_even q Y t : 1 <= q -> Forall oddc Y ->
  cfgB ([6 * q - 1] ++ map yl Y) t -->
  cfgB (pws [2] (repeat PG (q - 1) ++ [PT] ++ piecesY Y ++ [endp t])) true.
Proof.
  intros Hq HY. unfold cfgB at 1.
  rewrite blocks_body by discriminate.
  eapply evstep_trans; [apply scan; assumption|].
  cbn [blocks]. rewrite leftOf_ones0.
  replace (6 * q - 1) with (2 * (3 * q) - 1) by lia.
  eapply evstep_trans; [apply turn_odd; lia|].
  change (const 0 << 1 << 1) with (leftOf (blocks [2])).
  apply right_from_Z; [assumption|assumption|discriminate].
Qed.

(* J head whose first code 2q (block 6q) is the only even code *)
Theorem frame_J_even q Y t : 1 <= q -> Forall oddc Y ->
  cfgB ([6 * q] ++ map yl Y) t -->
  cfgB (pws [4] (repeat PG (q - 1) ++ [PT] ++ piecesY Y ++ [endp t])) true.
Proof.
  intros Hq HY. unfold cfgB at 1.
  rewrite blocks_body by discriminate.
  eapply evstep_trans; [apply scan; assumption|].
  cbn [blocks]. rewrite leftOf_ones0.
  replace (6 * q) with (2 * (3 * q)) by lia.
  eapply evstep_trans; [apply left_even; lia|].
  rewrite c0_zero at 1. eapply evstep_trans; [apply blank_turn|].
  change (const 0 << 1 << 1 << 1 << 1) with (leftOf (blocks [4])).
  apply right_from_Z; [assumption|assumption|discriminate].
Qed.

(* right phase without a pending P^2 (after the blank turn of a full-odd frame) *)
Lemma P3_Z1 n r : [1;0]^^(3 * n + 1) *> 0 >> r = [1;0]^^(3 * n) *> 1 >> 0 >> 0 >> r.
Proof. rewrite lpow_add, Str_app_assoc. reflexivity. Qed.

Lemma rphase0 Y : forall cells tail, Forall oddc Y ->
  leftOf cells {{B}}> Zs Y *> tail --> leftOf (cells ++ outY Y) {{B}}> tail.
Proof.
  induction Y as [|y Y IH]; intros cells tail HY.
  - rewrite app_nil_r. finish.
  - inversion HY as [|? ? [k [Hk Hk1]] HY']; subst.
    unfold Zs. cbn [map List.concat]. rewrite Str_app_assoc. unfold Zc. rewrite div2_odd.
    set (rest := List.concat _). unfold Z. rewrite Str_app_assoc. cbn [Str_app].
    rewrite P3_Z1.
    eapply evstep_trans; [apply rP3n|].
    eapply evstep_trans; [apply r_Z1|].
    replace (1 >> 1 >> 1 >> Gl^^k *> leftOf cells) with (leftOf (cells ++ Gw^^k ++ [1;1;1]))
      by (rewrite leftOf_app, rev_app_distr, rev_Gwn; reflexivity).
    eapply evstep_trans; [apply IH; assumption|].
    unfold outY. cbn [map List.concat]. rewrite div2_odd. rewrite <- !app_assoc. finish.
Qed.

Lemma r_nop1c l : l {{B}}> 1 >> const 0 --> l << 1 << 1 << 1 << 1 {{C}}> 0 >> 0 >> 0 >> const 0.
Proof. execute. Qed.
Lemma r_nop0c l : l << 1 {{B}}> const 0 --> l << 1 << 1 {{C}}> 0 >> 0 >> 0 >> const 0.
Proof. execute. Qed.

Lemma outY_last y Y : exists pre, outY (y :: Y) = pre ++ [1].
Proof.
  induction Y as [|z Y IH] using rev_ind.
  - exists (Gw^^(Nat.div2 y) ++ [1;1]). unfold outY. cbn. rewrite !app_nil_r, <- app_assoc. reflexivity.
  - exists (outY (y :: Y) ++ Gw^^(Nat.div2 z) ++ [1;1]). unfold outY in *.
    rewrite app_comm_cons, map_app, List.concat_app. cbn [map List.concat]. rewrite !app_nil_r, <- !app_assoc. reflexivity.
Qed.

(* N head, every code odd: the head is exposed, new t = 0 *)
Theorem frame_full_odd a Y t : Forall oddc (a :: Y) ->
  cfgB (map yl (a :: Y)) t --> cfgB (pws [4] (piecesY (a :: Y) ++ [endp t])) false.
Proof.
  intros HY. inversion HY as [|? ? [k [Hk Hk1]] HY']; subst.
  unfold cfgB at 1. change (map yl (2 * k + 1 :: Y)) with ([yl (2 * k + 1)] ++ map yl Y).
  rewrite blocks_body by discriminate.
  eapply evstep_trans; [apply scan; assumption|].
  cbn [blocks]. rewrite leftOf_ones0. unfold yl. replace (3 * (2 * k + 1) - 1) with (2 * (3 * k + 1)) by lia.
  eapply evstep_trans; [apply left_even; lia|].
  rewrite c0_zero at 1. eapply evstep_trans; [apply blank_turn|].
  change (const 0 << 1 << 1 << 1 << 1) with (leftOf (blocks [4])).
  replace (Z (3 * k + 1) *> Zs Y *> tailT t) with (Zs (2 * k + 1 :: Y) *> tailT t)
    by (unfold Zs, Zc; cbn [map List.concat]; rewrite div2_odd, Str_app_assoc; reflexivity).
  eapply evstep_trans; [apply rphase0; assumption|].
  unfold cfgB. rewrite <- (pws_ok _ [4]) by discriminate.
  rewrite map_app, List.concat_app, pcells_Y. cbn [map List.concat].
  destruct t; cbn [tailT endp pcells].
  - eapply evstep_trans; [apply r_nop1c|]. rewrite <- !leftOf_snoc. rewrite !app_nil_r, <- !app_assoc. finish.
  - destruct (outY_last (2 * k + 1) Y) as [pre Hp]. rewrite Hp. rewrite app_assoc, leftOf_snoc.
    eapply evstep_trans; [apply r_nop0c|]. rewrite <- !leftOf_snoc. rewrite !app_nil_r, <- !app_assoc. finish.
Qed.

(* ---------- code level ---------- *)
Definition Dx (x : nat) : list nat := repeat 2%nat (Nat.div2 x - 1) ++ [3%nat].
Definition Dw (w : list nat) : list nat := List.concat (map Dx w).

Lemma pw_snoc L p x : pw (L ++ [p]) x =
  L ++ match x with PG => [p + 4; 1%nat] | PT => [p + 3] | P4 => [p + 4] | P1 => [p + 1] | P2 => [p + 2] end.
Proof.
  unfold pw. rewrite rev_app_distr. cbn [rev app]. rewrite rev_involutive. destruct x; reflexivity.
Qed.

Lemma pws_app ls xs ys : pws ls (xs ++ ys) = pws (pws ls xs) ys.
Proof. unfold pws. apply fold_left_app. Qed.

Lemma pws_G k L p : pws (L ++ [p]) (repeat PG k ++ [PT]) =
  match k with O => L ++ [p + 3] | S k' => L ++ [p + 4] ++ repeat 5%nat k' ++ [4%nat] end.
Proof.
  revert L p. induction k as [|k IH]; intros L p.
  - cbn [repeat app pws fold_left]. rewrite pw_snoc. reflexivity.
  - cbn [repeat app]. change (pws (L ++ [p]) (PG :: repeat PG k ++ [PT])) with (pws (pw (L ++ [p]) PG) (repeat PG k ++ [PT])).
    rewrite pw_snoc. replace (L ++ [p + 4; 1%nat]) with ((L ++ [p + 4]) ++ [1%nat]) by (rewrite <- app_assoc; reflexivity).
    rewrite IH. destruct k as [|k]; rewrite <- !app_assoc; cbn [repeat app]; repeat f_equal.
Qed.

Lemma Dw_cons y Y : Dw (y :: Y) = Dx y ++ Dw Y. Proof. reflexivity. Qed.

Lemma piecesY_cons y Y : piecesY (y :: Y) = (repeat PG (Nat.div2 y) ++ [PT]) ++ piecesY Y.
Proof. reflexivity. Qed.

Lemma removelast_app_ne {A} (l m : list A) : m <> [] -> removelast (l ++ m) = l ++ removelast m.
Proof. intros H. apply removelast_app, H. Qed.

Lemma pws_Y Y : forall L p, Y <> [] -> Forall oddc Y ->
  pws (L ++ [p]) (piecesY Y) = L ++ [p + 4] ++ map yl (removelast (Dw Y)) ++ [4%nat].
Proof.
  induction Y as [|y Y IH]; intros L p HY Ho; [congruence|].
  inversion Ho as [|? ? [k [Hk Hk1]] Ho']; subst.
  rewrite piecesY_cons, pws_app, div2_odd. destruct k as [|k]; [lia|].
  rewrite pws_G. rewrite Dw_cons. unfold Dx. rewrite div2_odd.
  replace (S k - 1) with k by lia.
  destruct Y as [|y' Y'].
  - cbn [piecesY map List.concat pws fold_left Dw]. rewrite !app_nil_r.
    rewrite removelast_app_ne by discriminate. cbn [removelast]. rewrite app_nil_r.
    rewrite map_repeat. reflexivity.
  - replace (L ++ [p + 4] ++ repeat 5%nat k ++ [4%nat]) with ((L ++ [p + 4] ++ repeat 5%nat k) ++ [4%nat]) by (rewrite <- !app_assoc; reflexivity).
    rewrite IH by (discriminate || assumption).
    assert (Hd : Dw (y' :: Y') <> []) by (rewrite Dw_cons; unfold Dx; destruct (repeat _ _); discriminate).
    rewrite <- app_assoc. rewrite removelast_app_ne by exact Hd.
    rewrite !map_app, map_repeat. cbn. rewrite <- !app_assoc. reflexivity.
Qed.

Definition fl (J : bool) (a : nat) : nat := if J then 3 * a else 3 * a - 1.
Definition lensJ (J : bool) (cs : list nat) : list nat :=
  match cs with [] => [] | a :: r => fl J a :: map yl r end.

Definition bumpL (X : list nat) (q : nat) : list nat :=
  match rev X with
  | [] => []
  | x :: rX => rev rX ++ (if PeanoNat.Nat.eqb q 1 then [x + 3] else (x + 2) :: repeat 2%nat (q - 2) ++ [3%nat])
  end.

Definition adjc (t : bool) (C : list nat) : list nat :=
  if t then C else removelast C ++ [last C 0%nat - 1].
Definition adjl (t : bool) (ls : list nat) : list nat :=
  if t then ls else removelast ls ++ [last ls 0%nat - 3].

Lemma lensJ_snoc J X x : lensJ J (X ++ [x]) =
  match X with [] => [fl J x] | _ => lensJ J X ++ [yl x] end.
Proof. destruct X as [|a X]; [reflexivity|]. cbn [app lensJ]. rewrite map_app. reflexivity. Qed.

Lemma removelast_snoc {A} (l : list A) x : removelast (l ++ [x]) = l.
Proof. rewrite removelast_app by discriminate. rewrite app_nil_r. reflexivity. Qed.
Lemma last_snoc {A} (l : list A) x d : last (l ++ [x]) d = x.
Proof. apply last_last. Qed.

Lemma lensJ_adj J t C c : 1 <= c -> lensJ J (adjc t (C ++ [c])) = adjl t (lensJ J (C ++ [c])).
Proof.
  intros Hc. destruct t; [reflexivity|]. cbn [adjc adjl]. rewrite removelast_snoc, last_snoc.
  rewrite !lensJ_snoc. destruct C as [|a C].
  - cbn. unfold fl. destruct J; f_equal; lia.
  - rewrite removelast_snoc, last_snoc. unfold yl. f_equal. f_equal. lia.
Qed.

Lemma pws_endp ls t : ls <> [] -> pws ls [endp t] = adjl t (pws ls [P4]).
Proof.
  intros H. destruct (rev ls) as [|p r] eqn:E.
  - exfalso. apply H. apply (f_equal (@rev nat)) in E. rewrite rev_involutive in E. exact E.
  - assert (Hl : ls = rev r ++ [p]) by (rewrite <- (rev_involutive ls), E; reflexivity).
    rewrite Hl. destruct t; [reflexivity|]. cbn [pws fold_left endp]. rewrite !pw_snoc.
    cbn [adjl]. rewrite removelast_snoc, last_snoc. f_equal. f_equal. lia.
Qed.

Lemma lens_Dw_tail M p Y : Y <> [] -> Forall oddc Y ->
  pws (M ++ [p]) (piecesY Y ++ [P4]) = M ++ [p + 4] ++ map yl (Dw Y).
Proof.
  intros HY Ho. rewrite pws_app, pws_Y by assumption.
  replace (M ++ [p + 4] ++ map yl (removelast (Dw Y)) ++ [4%nat]) with ((M ++ [p + 4] ++ map yl (removelast (Dw Y))) ++ [4%nat]) by (rewrite <- !app_assoc; reflexivity).
  cbn [pws fold_left]. rewrite pw_snoc. rewrite <- !app_assoc.
  assert (Hd : exists D, Dw Y = D ++ [3%nat]).
  { destruct Y as [|y Y] using rev_ind; [congruence|]. exists (Dw Y ++ repeat 2%nat (Nat.div2 y - 1)).
    unfold Dw. rewrite map_app, List.concat_app. cbn [map List.concat]. unfold Dx. rewrite !app_nil_r, <- !app_assoc. reflexivity. }
  destruct Hd as [D HD]. rewrite HD, removelast_snoc, map_app. reflexivity.
Qed.

Lemma snoc_ne {A} (l : list A) x : l ++ [x] <> [].
Proof. destruct l; discriminate. Qed.

Definition lenAt (J : bool) (Xi : list nat) (c : nat) : nat := match Xi with [] => fl J c | _ => yl c end.

Lemma lensJ_mid J Xi c R : lensJ J (Xi ++ c :: R) = lensJ J Xi ++ [lenAt J Xi c] ++ map yl R.
Proof. destruct Xi as [|a Xi]; [reflexivity|]. cbn [app lensJ lenAt]. rewrite map_app. reflexivity. Qed.

Lemma lenAt_add J Xi c k : 1 <= c -> lenAt J Xi (c + k) = lenAt J Xi c + 3 * k.
Proof. intros H. destruct Xi; cbn; unfold fl, yl; [destruct J|]; lia. Qed.

Lemma pws_P4 L p : pws (L ++ [p]) [P4] = L ++ [p + 4].
Proof. cbn [pws fold_left]. apply pw_snoc. Qed.


Lemma lensJ_adj' J t L : L <> [] -> 1 <= last L 0%nat -> lensJ J (adjc t L) = adjl t (lensJ J L).
Proof.
  intros H Hl. destruct (rev L) as [|c rC] eqn:E.
  - exfalso. apply H. apply (f_equal (@rev nat)) in E. rewrite rev_involutive in E. exact E.
  - assert (HL : L = rev rC ++ [c]) by (rewrite <- (rev_involutive L), E; reflexivity).
    rewrite HL in *. rewrite last_snoc in Hl. apply lensJ_adj, Hl.
Qed.

Lemma pws_head M px q : 1 <= q ->
  pws (M ++ [px]) ([P2] ++ repeat PG (q - 1) ++ [PT]) =
  if PeanoNat.Nat.eqb q 1 then M ++ [px + 5] else M ++ [px + 6] ++ repeat 5%nat (q - 2) ++ [4%nat].
Proof.
  intros Hq. rewrite pws_app. cbn [pws fold_left]. rewrite pw_snoc. cbn [app].
  change (fold_left pw (repeat PG (q - 1) ++ [PT]) (M ++ [px + 2])) with (pws (M ++ [px + 2]) (repeat PG (q - 1) ++ [PT])).
  rewrite pws_G. destruct (PeanoNat.Nat.eqb_spec q 1) as [->|Hne].
  - cbn. rewrite <- PeanoNat.Nat.add_assoc. reflexivity.
  - destruct (q - 1) as [|k] eqn:Ek; [lia|]. replace (q - 2) with k by lia. rewrite <- PeanoNat.Nat.add_assoc. reflexivity.
Qed.

Lemma pws_tail L p Y t : Forall oddc Y ->
  pws (L ++ [p]) (piecesY Y ++ [endp t]) = adjl t (L ++ [p + 4] ++ map yl (Dw Y)).
Proof.
  intros HY. rewrite pws_app. rewrite pws_endp.
  2:{ destruct Y as [|y Y]; [apply snoc_ne|]. rewrite pws_Y by (discriminate || assumption).
      rewrite app_assoc, app_assoc. apply snoc_ne. }
  f_equal. rewrite <- pws_app. destruct Y as [|y Y].
  - change (piecesY []) with (@nil Piece). change (Dw []) with (@nil nat). cbn [app map]. apply pws_P4.
  - apply lens_Dw_tail; [discriminate|assumption].
Qed.

Lemma last_app_ne (l m : list nat) d : m <> [] -> last (l ++ m) d = last m d.
Proof.
  intros H. induction l as [|a l IH]; [reflexivity|]. cbn [app]. rewrite <- IH.
  destruct (l ++ m) eqn:E; [apply app_eq_nil in E as [_ E]; congruence|]. reflexivity.
Qed.

Theorem normal_lens J a1 X q Y t : 1 <= q -> Forall oddc Y -> Forall (fun c => 1 <= c) (a1 :: X) ->
  lensJ J (adjc t (bumpL (a1 :: X) q ++ Dw Y)) =
  pws (lensJ J (a1 :: X)) ([P2] ++ repeat PG (q - 1) ++ [PT] ++ piecesY Y ++ [endp t]).
Proof.
  intros Hq HY Hpos.
  destruct (rev (a1 :: X)) as [|x rXi] eqn:E; [apply (f_equal (@List.length nat)) in E; rewrite length_rev in E; discriminate|].
  assert (HX : a1 :: X = rev rXi ++ [x]) by (rewrite <- (rev_involutive (a1 :: X)), E; reflexivity).
  set (Xi := rev rXi) in *.
  assert (Hx : 1 <= x) by (rewrite HX in Hpos; apply Forall_app in Hpos as [_ H]; inversion H; assumption).
  unfold bumpL. rewrite E. fold Xi. rewrite HX.
  rewrite (lensJ_mid J Xi x []). cbn [map]. rewrite app_nil_r.
  replace ([P2] ++ repeat PG (q - 1) ++ [PT] ++ piecesY Y ++ [endp t]) with (([P2] ++ repeat PG (q - 1) ++ [PT]) ++ (piecesY Y ++ [endp t]))
    by (rewrite <- !app_assoc; reflexivity).
  rewrite pws_app, pws_head by assumption.
  assert (HDl : forall D, D = Dw Y -> D <> [] -> 1 <= last D 0%nat).
  { intros D -> HD. destruct Y as [|y Y] using rev_ind; [cbn in HD; congruence|].
    unfold Dw. rewrite map_app, List.concat_app. cbn [map List.concat]. unfold Dx. rewrite app_nil_r.
    rewrite app_assoc, last_snoc. lia. }
  destruct (PeanoNat.Nat.eqb_spec q 1) as [Hq1|Hq1].
  - rewrite pws_tail by assumption.
    rewrite <- app_assoc. cbn [app]. rewrite lensJ_adj'.
    + rewrite lensJ_mid. f_equal. rewrite lenAt_add by assumption. replace (lenAt J Xi x + 5 + 4) with (lenAt J Xi x + 3 * 3) by lia. reflexivity.
    + apply snoc_ne' || (intro Hn; apply app_eq_nil in Hn as [_ Hn]; discriminate).
    + destruct (Dw Y) as [|d D] eqn:ED.
      * rewrite last_snoc. lia.
      * rewrite last_app_ne by discriminate. change (last (x + 3 :: d :: D) 0%nat) with (last (d :: D) 0%nat). apply HDl; [reflexivity|discriminate].
  - replace (lensJ J Xi ++ [lenAt J Xi x + 6] ++ repeat 5%nat (q - 2) ++ [4%nat])
      with ((lensJ J Xi ++ [lenAt J Xi x + 6] ++ repeat 5%nat (q - 2)) ++ [4%nat]) by (rewrite <- !app_assoc; reflexivity).
    rewrite pws_tail by assumption.
    rewrite <- app_assoc. cbn [app]. rewrite lensJ_adj'.
    + rewrite lensJ_mid. rewrite lenAt_add by assumption. f_equal.
      rewrite !map_app, map_repeat. cbn [map yl]. rewrite <- !app_assoc. replace (3 * 2) with 6 by lia. reflexivity.
    + intro Hn. apply app_eq_nil in Hn as [_ Hn]. discriminate.
    + rewrite last_app_ne by discriminate.
      destruct (Dw Y) as [|d D] eqn:ED.
      * rewrite app_nil_r. change (x + 2 :: repeat 2%nat (q - 2) ++ [3%nat]) with ((x + 2 :: repeat 2%nat (q - 2)) ++ [3%nat]). rewrite last_snoc. lia.
      * rewrite app_comm_cons, last_app_ne by discriminate. apply HDl; [reflexivity|discriminate].
Qed.

(* N head, first code 2q even, rest odd: becomes J with [3] or [2; 2^(q-2); 3], then D(rest) *)
Definition firstN (q : nat) : list nat := if PeanoNat.Nat.eqb q 1 then [3%nat] else 2%nat :: repeat 2%nat (q - 2) ++ [3%nat].
(* J head, first code 2q even, rest odd: becomes N with [4] or [3; 2^(q-2); 3], then D(rest) *)
Definition firstJ (q : nat) : list nat := if PeanoNat.Nat.eqb q 1 then [4%nat] else 3%nat :: repeat 2%nat (q - 2) ++ [3%nat].

Lemma Dw_last Y : Forall oddc Y -> Y <> [] -> 1 <= last (Dw Y) 0%nat.
Proof.
  intros HY Hn. destruct Y as [|y Y] using rev_ind; [congruence|].
  unfold Dw. rewrite map_app, List.concat_app. cbn [map List.concat]. unfold Dx. rewrite app_nil_r.
  rewrite app_assoc, last_snoc. lia.
Qed.

Lemma tail_last (F : list nat) Y : F <> [] -> 1 <= last F 0%nat -> Forall oddc Y -> 1 <= last (F ++ Dw Y) 0%nat.
Proof.
  intros HF HL HY. destruct Y as [|y Y].
  - cbn. rewrite app_nil_r. exact HL.
  - assert (Hd : Dw (y :: Y) <> []) by (rewrite Dw_cons; unfold Dx; destruct (repeat _ _); discriminate).
    rewrite last_app_ne by exact Hd. apply Dw_last; [assumption|discriminate].
Qed.

Lemma pws_tail1 p Y t : Forall oddc Y -> pws [p] (piecesY Y ++ [endp t]) = adjl t ([p + 4] ++ map yl (Dw Y)).
Proof. intros H. apply (pws_tail [] p Y t H). Qed.

Theorem first_even_lens q Y t : 1 <= q -> Forall oddc Y ->
  lensJ true (adjc t (firstN q ++ Dw Y)) = pws [2%nat] (repeat PG (q - 1) ++ [PT] ++ piecesY Y ++ [endp t]).
Proof.
  intros Hq HY.
  rewrite lensJ_adj'.
  2:{ unfold firstN. destruct (PeanoNat.Nat.eqb q 1); discriminate. }
  2:{ apply tail_last; [unfold firstN; destruct (PeanoNat.Nat.eqb q 1); discriminate| |assumption].
      unfold firstN. destruct (PeanoNat.Nat.eqb q 1); [cbn; lia|].
      change (2%nat :: repeat 2%nat (q - 2) ++ [3%nat]) with ((2%nat :: repeat 2%nat (q - 2)) ++ [3%nat]). rewrite last_snoc. lia. }
  replace ([2%nat]) with ([] ++ [2%nat]) by reflexivity.
  replace (repeat PG (q - 1) ++ [PT] ++ piecesY Y ++ [endp t]) with ((repeat PG (q - 1) ++ [PT]) ++ (piecesY Y ++ [endp t])) by (rewrite <- !app_assoc; reflexivity).
  rewrite pws_app, pws_G. unfold firstN.
  destruct (PeanoNat.Nat.eqb_spec q 1) as [->|Hq1].
  - cbn [Nat.sub app]. rewrite pws_tail1 by assumption. cbn [app lensJ fl]. reflexivity.
  - destruct (q - 1) as [|k] eqn:Ek; [lia|]. replace (q - 2) with k by lia.
    replace ([] ++ [2 + 4] ++ repeat 5%nat k ++ [4%nat]) with (([6%nat] ++ repeat 5%nat k) ++ [4%nat]) by reflexivity.
    rewrite pws_tail by assumption. cbn [app lensJ fl]. rewrite !map_app, map_repeat. cbn [map app].
    change (yl 2) with 5%nat. change (yl 3) with 8%nat. rewrite <- !app_assoc. cbn [app]. f_equal.
Qed.

Theorem J_even_lens q Y t : 1 <= q -> Forall oddc Y ->
  lensJ false (adjc t (firstJ q ++ Dw Y)) = pws [4%nat] (repeat PG (q - 1) ++ [PT] ++ piecesY Y ++ [endp t]).
Proof.
  intros Hq HY.
  rewrite lensJ_adj'.
  2:{ unfold firstJ. destruct (PeanoNat.Nat.eqb q 1); discriminate. }
  2:{ apply tail_last; [unfold firstJ; destruct (PeanoNat.Nat.eqb q 1); discriminate| |assumption].
      unfold firstJ. destruct (PeanoNat.Nat.eqb q 1); [cbn; lia|].
      change (3%nat :: repeat 2%nat (q - 2) ++ [3%nat]) with ((3%nat :: repeat 2%nat (q - 2)) ++ [3%nat]). rewrite last_snoc. lia. }
  replace ([4%nat]) with ([] ++ [4%nat]) by reflexivity.
  replace (repeat PG (q - 1) ++ [PT] ++ piecesY Y ++ [endp t]) with ((repeat PG (q - 1) ++ [PT]) ++ (piecesY Y ++ [endp t])) by (rewrite <- !app_assoc; reflexivity).
  rewrite pws_app, pws_G. unfold firstJ.
  destruct (PeanoNat.Nat.eqb_spec q 1) as [->|Hq1].
  - cbn [Nat.sub app]. rewrite pws_tail1 by assumption. cbn [app lensJ fl]. reflexivity.
  - destruct (q - 1) as [|k] eqn:Ek; [lia|]. replace (q - 2) with k by lia.
    replace ([] ++ [4 + 4] ++ repeat 5%nat k ++ [4%nat]) with (([8%nat] ++ repeat 5%nat k) ++ [4%nat]) by reflexivity.
    rewrite pws_tail by assumption. cbn [app lensJ fl]. rewrite !map_app, map_repeat. cbn [map app].
    change (yl 2) with 5%nat. change (yl 3) with 8%nat. rewrite <- !app_assoc. cbn [app]. f_equal.
Qed.

Theorem full_odd_lens a Y t : Forall oddc (a :: Y) ->
  lensJ false (adjc t (3%nat :: Dw (a :: Y))) = pws [4%nat] (piecesY (a :: Y) ++ [endp t]).
Proof.
  intros HY.
  rewrite lensJ_adj'.
  2:{ discriminate. }
  2:{ change (3%nat :: Dw (a :: Y)) with ([3%nat] ++ Dw (a :: Y)). apply tail_last; [discriminate|cbn; lia|assumption]. }
  replace ([4%nat]) with ([] ++ [4%nat]) by reflexivity.
  rewrite pws_tail by assumption. reflexivity.
Qed.

Fixpoint split_go (rw ys : list nat) : option (list nat * nat * list nat) :=
  match rw with
  | [] => None
  | a :: rw' => if Nat.even a then Some (rev rw', a, ys) else split_go rw' (a :: ys)
  end.
Definition split_even (w : list nat) : option (list nat * nat * list nat) := split_go (rev w) [].

Lemma split_go_spec rw : forall ys,
  match split_go rw ys with
  | Some (X, a, Y) => rev rw ++ ys = X ++ [a] ++ Y /\ Nat.even a = true /\ exists Y0, Y = Y0 ++ ys /\ Forall (fun y => Nat.even y = false) Y0
  | None => Forall (fun y => Nat.even y = false) rw
  end.
Proof.
  induction rw as [|a rw IH]; intros ys; cbn [split_go].
  - constructor.
  - destruct (Nat.even a) eqn:Ea.
    + split; [cbn [rev]; rewrite <- app_assoc; reflexivity|]. split; [assumption|]. exists (@nil nat). split; [reflexivity|constructor].
    + specialize (IH (a :: ys)). destruct (split_go rw (a :: ys)) as [[[X a'] Y]|].
      * destruct IH as [H1 [H2 [Y0 [H3 H4]]]]. split; [cbn [rev]; rewrite <- app_assoc; exact H1|].
        split; [assumption|]. exists (Y0 ++ [a]). split; [rewrite <- app_assoc; exact H3|].
        apply Forall_app; split; [assumption|]. constructor; [assumption|constructor].
      * constructor; assumption.
Qed.

Lemma split_even_spec w :
  match split_even w with
  | Some (X, a, Y) => w = X ++ [a] ++ Y /\ Nat.even a = true /\ Forall (fun y => Nat.even y = false) Y
  | None => Forall (fun y => Nat.even y = false) w
  end.
Proof.
  unfold split_even. pose proof (split_go_spec (rev w) []) as H.
  destruct (split_go (rev w) []) as [[[X a] Y]|].
  - destruct H as [H1 [H2 [Y0 [H3 H4]]]]. rewrite rev_involutive, app_nil_r in H1. rewrite app_nil_r in H3. subst.
    split; [reflexivity|]. split; assumption.
  - apply Forall_rev in H. rewrite rev_involutive in H. exact H.
Qed.

Definition fstep (J : bool) (cs : list nat) (t : bool) : option (bool * list nat * bool) :=
  match cs with
  | [] => None
  | a1 :: rest =>
    match split_even rest with
    | Some (X, a, Y) => Some (J, adjc t (bumpL (a1 :: X) (Nat.div2 a) ++ Dw Y), true)
    | None =>
       if J then (if Nat.even a1 then Some (false, adjc t (firstJ (Nat.div2 a1) ++ Dw rest), true) else None)
       else (if Nat.even a1 then Some (true, adjc t (firstN (Nat.div2 a1) ++ Dw rest), true)
             else Some (false, adjc t (3%nat :: Dw cs), false))
    end
  end.

Definition okc (c : nat) : Prop := 2 <= c.

Lemma odd_oddc y : 2 <= y -> Nat.even y = false -> oddc y.
Proof.
  intros H E. exists (Nat.div2 y). pose proof (PeanoNat.Nat.div2_odd y) as Hd.
  rewrite <- PeanoNat.Nat.negb_even, E in Hd. cbn in Hd. split; lia.
Qed.

Lemma even_half a : 2 <= a -> Nat.even a = true -> a = 2 * Nat.div2 a /\ 1 <= Nat.div2 a.
Proof.
  intros H E. pose proof (PeanoNat.Nat.div2_odd a) as Hd.
  rewrite <- PeanoNat.Nat.negb_even, E in Hd. cbn in Hd. split; lia.
Qed.

Lemma Forall_oddc Y : Forall okc Y -> Forall (fun y => Nat.even y = false) Y -> Forall oddc Y.
Proof.
  intros H1 H2. induction Y as [|y Y IH]; [constructor|].
  inversion H1; inversion H2; subst. constructor; [apply odd_oddc; assumption|apply IH; assumption].
Qed.

Theorem frame_ok J cs t J' cs' t' : Forall okc cs -> fstep J cs t = Some (J', cs', t') ->
  cfgB (lensJ J cs) t --> cfgB (lensJ J' cs') t'.
Proof.
  intros Hok Hf. destruct cs as [|a1 rest]; [discriminate|]. cbn [fstep] in Hf.
  inversion Hok as [|? ? Ha1 Hrest]; subst.
  pose proof (split_even_spec rest) as Hs. destruct (split_even rest) as [[[X a] Y]|].
  - destruct Hs as [-> [Ea HY]]. injection Hf as <- <- <-.
    apply Forall_app in Hrest as [HX Hrest]. inversion Hrest as [|? ? Ha HYok]; subst.
    destruct (even_half a Ha Ea) as [Haq Hq].
    rewrite normal_lens.
    + replace (lensJ J (a1 :: X ++ [a] ++ Y)) with (lensJ J (a1 :: X) ++ [6 * Nat.div2 a - 1] ++ map yl Y).
      * apply frame_normal; [discriminate|assumption|apply Forall_oddc; assumption].
      * cbn [app lensJ]. rewrite map_app. cbn [map app]. do 2 f_equal. f_equal. unfold yl. lia.
    + assumption.
    + apply Forall_oddc; assumption.
    + constructor; [unfold okc in Ha1; lia|]. eapply Forall_impl; [|exact HX]. intros c Hc; unfold okc in Hc; lia.
  - destruct J.
    + destruct (Nat.even a1) eqn:E1; [|discriminate]. injection Hf as <- <- <-.
      destruct (even_half a1 Ha1 E1) as [Haq Hq].
      rewrite J_even_lens by (assumption || (apply Forall_oddc; assumption)).
      replace (lensJ true (a1 :: rest)) with ([6 * Nat.div2 a1] ++ map yl rest) by (cbn; unfold fl; f_equal; lia).
      apply frame_J_even; [assumption|apply Forall_oddc; assumption].
    + destruct (Nat.even a1) eqn:E1.
      * injection Hf as <- <- <-. destruct (even_half a1 Ha1 E1) as [Haq Hq].
        rewrite first_even_lens by (assumption || (apply Forall_oddc; assumption)).
        replace (lensJ false (a1 :: rest)) with ([6 * Nat.div2 a1 - 1] ++ map yl rest) by (cbn; unfold fl; f_equal; lia).
        apply frame_first_even; [assumption|apply Forall_oddc; assumption].
      * injection Hf as <- <- <-.
        rewrite full_odd_lens by (apply Forall_oddc; constructor; assumption).
        replace (lensJ false (a1 :: rest)) with (map yl (a1 :: rest)) by reflexivity.
        apply frame_full_odd. apply Forall_oddc; constructor; assumption.
Qed.

(* the final J7 frame: 21 ones, then C 000 P^2 and an unread remainder *)
Lemma J7_halts Q : halts tm (leftOf (ones 21) {{C}}> 0 >> 0 >> 0 >> 1 >> 0 >> 1 >> 0 >> Q).
Proof.
  eapply halts_evstep with (c' := (const 0 <* [1;1;0;1;1;1;1;1;1;1;1;0;1;1;1;1;1;0;1;1;1;1;1;1;1;1;1;1;1]) {{E}}> 1 >> 0 >> Q).
  - apply halted_halts. reflexivity.
  - unfold leftOf, ones. cbn [rev lpow app Str_app]. execute.
Qed.

(* blank tape to frame 14: N[10,3,3,3], t = 1 *)
Lemma init14 : c0 --> cfgB (lensJ false [10%nat; 3%nat; 3%nat; 3%nat]) true.
Proof.
  replace (cfgB (lensJ false [10%nat; 3%nat; 3%nat; 3%nat]) true)
    with (cconfig_to_config (rev (blocks [29%nat; 8%nat; 8%nat; 8%nat]), [0;0;1], 0, C)) by reflexivity.
  rewrite c0_to_cconfig.
  apply cconfig_evstep_dec_spec with (n := 1700%nat).
  vm_compute. reflexivity.
Qed.

Theorem halt_frame rest t : rest <> [] -> Forall oddc rest -> halts tm (cfgB (lensJ true (7%nat :: rest)) t).
Proof.
  intros Hn HY. unfold cfgB.
  change (lensJ true (7%nat :: rest)) with ([21%nat] ++ map yl rest).
  rewrite blocks_body by discriminate.
  eapply halts_evstep; [|apply scan; assumption].
  destruct rest as [|y rest']; [congruence|]. inversion HY as [|? ? [k [Hk Hk1]] _]; subst.
  unfold Zs. cbn [map List.concat]. unfold Zc. rewrite div2_odd. unfold Z.
  replace (3 * k + 1) with (2 + (3 * k - 1)) by lia. rewrite lpow_add. cbn [lpow app].
  cbn [Str_app blocks]. apply J7_halts.
Qed.

End Tape.

(** * Words, gaps and one visit *)
Module Word.
Import Individual62.
Import List Arith Lia. Import ListNotations.
Import Tape.
Set Default Goal Selector "!".
Local Open Scope nat_scope.

Definition word := list nat.

Fixpoint strip_go (keep : nat) (rw : list nat) (n : nat) : list nat * nat :=
  match rw with
  | 3 :: rw' => if Nat.leb keep (length rw') then strip_go keep rw' (S n) else (rw, n)
  | _ => (rw, n)
  end.
Definition strip (keep : nat) (w : word) : word * nat :=
  let '(rw, n) := strip_go keep (rev w) 0 in (rev rw, n).

Lemma strip_go_spec keep rw : forall n rw' n', strip_go keep rw n = (rw', n') ->
  exists k, rw = repeat 3 k ++ rw' /\ n' = n + k /\ (keep <= length rw -> keep <= length rw').
Proof.
  induction rw as [|a rw IH]; intros n rw' n' H; cbn [strip_go] in H.
  - inversion H; subst. exists 0. split; [reflexivity|]. split; [lia|]. auto.
  - destruct (Nat.eq_dec a 3) as [->|Ha].
    + destruct (Nat.leb keep (length rw)) eqn:E.
      * apply IH in H as [k [H1 [H2 H3]]]. exists (S k). cbn. rewrite H1. split; [reflexivity|].
        split; [lia|]. apply Nat.leb_le in E. intros _. apply H3. lia.
      * inversion H; subst. exists 0. split; [reflexivity|]. split; [lia|]. auto.
    + assert (strip_go keep (a :: rw) n = (a :: rw, n)) as E.
      { cbn. destruct a as [|[|[|[|a]]]]; try reflexivity. congruence. }
      cbn [strip_go] in E. rewrite E in H. inversion H; subst. exists 0. split; [reflexivity|]. split; [lia|]. auto.
Qed.

Lemma strip_spec keep w w' o : strip keep w = (w', o) -> w = w' ++ repeat 3 o /\ (keep <= length w -> keep <= length w').
Proof.
  unfold strip. destruct (strip_go keep (rev w) 0) as [rw n] eqn:E. intros H. inversion H; subst. clear H.
  apply strip_go_spec in E as [k [H1 [H2 H3]]]. subst.
  split.
  - rewrite <- (rev_involutive w), H1, rev_app_distr, rev_repeat. reflexivity.
  - intros Hl. rewrite length_rev. apply H3. rewrite length_rev. exact Hl.
Qed.

Record Act := mkAct { a_w : word; a_take : bool; a_pass : bool; a_out : nat }.

Definition act (w : word) : Act :=
  match split_even w with
  | None => let '(w', o) := strip 0 (Dw w) in mkAct w' false true o
  | Some (X, a, Y) =>
      let q := Init.Nat.div2 a in
      match X with
      | [] => let '(w', o) := strip 0 (bumpL [3] q ++ Dw Y) in mkAct w' true false o
      | _ :: _ => let '(w', o) := strip 0 (bumpL X q ++ Dw Y) in mkAct w' false false o
      end
  end.

Inductive HAct := HStep (J : bool) (w : word) (out : nat) (t' : bool) | HHalt | HFail.

Fixpoint all_odd (w : word) : bool := match w with [] => true | a :: w' => negb (Init.Nat.even a) && all_odd w' end.

Definition hact (J : bool) (w : word) : HAct :=
  match w with
  | [] => HFail
  | a1 :: rest =>
    match split_even rest with
    | Some (X, a, Y) =>
        let '(w', o) := strip 1 (bumpL (a1 :: X) (Init.Nat.div2 a) ++ Dw Y) in HStep J w' o true
    | None =>
      if J then
        if Init.Nat.even a1 then
          let '(w', o) := strip 1 (firstJ (Init.Nat.div2 a1) ++ Dw rest) in HStep false w' o true
        else if Nat.eqb a1 7 then HHalt else HFail
      else
        if Init.Nat.even a1 then
          let '(w', o) := strip 1 (firstN (Init.Nat.div2 a1) ++ Dw rest) in HStep true w' o true
        else
          let '(w', o) := strip 1 (3 :: Dw w) in HStep false w' o false
    end
  end.

Inductive VRes := VR (J : bool) (h : word) (rws : list (nat * word)) (o : nat) (t' : bool) | VHalt | VBad.

(* one visit; rws lists the words from the right end, each with the gap on its left *)
Fixpoint vis_go (fuel : nat) (J : bool) (h : word) (rws : list (nat * word)) : VRes :=
  match fuel with
  | O => VBad
  | S f =>
    match rws with
    | [] => match hact J h with
            | HStep J' h' o t' => VR J' h' [] o t'
            | HHalt => VHalt
            | HFail => VBad
            end
    | (g, w) :: rest =>
        let a := act w in
        match a_w a with
        | [] => VBad
        | _ :: _ =>
          if a_pass a then
            match vis_go f J h rest with
            | VR J' h' rest' o' t' => VR J' h' ((g + o', a_w a) :: rest') (a_out a) t'
            | r => r
            end
          else if a_take a then
            match g with
            | S g' => VR J h ((g', a_w a) :: rest) (a_out a) true
            | O => match rest with
                   | (g2, w2) :: rest2 => vis_go f J h ((g2, w2 ++ w) :: rest2)
                   | [] => vis_go f J (h ++ w) []
                   end
            end
          else VR J h ((g, a_w a) :: rest) (a_out a) true
        end
    end
  end.

Definition flatw (ws : list (nat * word)) : list nat := List.concat (map (fun gw => repeat 3 (fst gw) ++ snd gw) ws).
Definition flat (h : word) (ws : list (nat * word)) (ge : nat) : list nat := h ++ flatw ws ++ repeat 3 ge.

Record VS := mkV { vJ : bool; vh : word; vws : list (nat * word); vge : nat; vt : bool }.

Inductive Frame := FNext (s : VS) | FHalt | FBad.

Definition vis (s : VS) : Frame :=
  match vis_go (S (length (vws s))) (vJ s) (vh s) (rev (vws s)) with
  | VR J' h' rws' o t' =>
      let ge1 := vge s + o in
      if vt s then FNext (mkV J' h' (rev rws') ge1 t')
      else match ge1 with
           | O => FBad
           | S ge2 => FNext (mkV J' h' (rev rws' ++ [(ge2, [2])]) 0 t')
           end
  | VHalt => FHalt
  | VBad => FBad
  end.

(* ---------- list facts ---------- *)
Definition fstep0 (J : bool) (cs : list nat) := fstep J cs true.

Lemma adjc_true C : adjc true C = C.
Proof. reflexivity. Qed.

Lemma fstep_adj J cs t : fstep J cs t = option_map (fun r => let '(J', cs', t') := r in (J', adjc t cs', t')) (fstep0 J cs).
Proof.
  unfold fstep0, fstep. destruct cs as [|a1 rest]; [reflexivity|].
  destruct (split_even rest) as [[[X a] Y]|]; [reflexivity|].
  destruct J, (Nat.even a1); reflexivity.
Qed.

Lemma Dw_app A B : Dw (A ++ B) = Dw A ++ Dw B.
Proof. unfold Dw. rewrite map_app, concat_app. reflexivity. Qed.

Lemma Dw_rep3 g : Dw (repeat 3 g) = repeat 3 g.
Proof. induction g as [|g IH]; [reflexivity|]. cbn [repeat]. change (3 :: repeat 3 g) with ([3] ++ repeat 3 g). rewrite Dw_app, IH. reflexivity. Qed.

Lemma split_go_app_odd rw : forall ys Q,
  split_go rw (ys ++ Q) = match split_go rw ys with Some (X, a, Y) => Some (X, a, Y ++ Q) | None => None end.
Proof.
  induction rw as [|a rw IH]; intros ys Q; cbn [split_go]; [reflexivity|].
  destruct (Nat.even a); [reflexivity|]. apply (IH (a :: ys)).
Qed.

Definition oddl (Q : list nat) : Prop := Forall (fun y => Nat.even y = false) Q.


Lemma split_even_app_odd R Q : oddl Q ->
  split_even (R ++ Q) = match split_even R with Some (X, a, Y) => Some (X, a, Y ++ Q) | None => None end.
Proof.
  intros HQ. unfold split_even. rewrite rev_app_distr.
  assert (forall rq ys, oddl (rev rq) -> split_go (rq ++ rev R) ys = split_go (rev R) (rev rq ++ ys)) as Hgo.
  { induction rq as [|b rq IH]; intros ys H; [reflexivity|].
    cbn [rev] in H. apply Forall_app in H as [H1 H2]. inversion H2; subst.
    cbn [app split_go]. rewrite H3. rewrite IH by assumption. cbn [rev]. rewrite <- app_assoc. reflexivity. }
  rewrite Hgo by (rewrite rev_involutive; assumption). rewrite rev_involutive, app_nil_r.
  rewrite <- (app_nil_l Q). rewrite split_go_app_odd. reflexivity.
Qed.

Lemma split_go_app rw extra : forall ys,
  split_go (rw ++ extra) ys = match split_go rw ys with
                              | Some (X, a, Y) => Some (rev extra ++ X, a, Y)
                              | None => split_go extra (rev rw ++ ys) end.
Proof.
  induction rw as [|b rw IH]; intros ys; cbn [app split_go rev]; [reflexivity|].
  destruct (Nat.even b).
  - rewrite rev_app_distr. reflexivity.
  - rewrite IH. destruct (split_go rw (b :: ys)) as [[[X a] Y]|]; [reflexivity|].
    rewrite <- app_assoc. reflexivity.
Qed.

Lemma split_even_app_some A w X a Y : split_even w = Some (X, a, Y) -> split_even (A ++ w) = Some (A ++ X, a, Y).
Proof.
  unfold split_even. intros H. rewrite rev_app_distr, split_go_app, H, rev_involutive. reflexivity.
Qed.



Lemma oddl_rep3 g : oddl (repeat 3 g).
Proof. induction g; constructor; auto. Qed.

Lemma fstep0_app_odd J P Q : P <> [] -> oddl Q ->
  fstep0 J (P ++ Q) = option_map (fun r => let '(J', cs', t') := r in (J', cs' ++ Dw Q, t')) (fstep0 J P).
Proof.
  intros HP HQ. destruct P as [|a1 R]; [congruence|]. unfold fstep0, fstep. cbn [app].
  rewrite split_even_app_odd by assumption.
  pose proof (split_even_spec R) as S.
  destruct (split_even R) as [[[X a] Y]|].
  - cbn [option_map]. rewrite adjc_true, adjc_true, Dw_app, app_assoc. reflexivity.
  - destruct J, (Nat.even a1) eqn:E; cbn [option_map]; rewrite ?adjc_true; try reflexivity.
    + rewrite Dw_app, app_assoc. reflexivity.
    + rewrite Dw_app, app_assoc. reflexivity.
    + change (3 :: Dw (a1 :: R ++ Q)) with ([3] ++ Dw ((a1 :: R) ++ Q)). rewrite Dw_app. reflexivity.
Qed.

Lemma bumpL_app A X q : X <> [] -> bumpL (A ++ X) q = A ++ bumpL X q.
Proof.
  intros HX. unfold bumpL. rewrite rev_app_distr.
  destruct (rev X) as [|x rX] eqn:E.
  - apply (f_equal (@rev nat)) in E. rewrite rev_involutive in E. cbn in E. congruence.
  - cbn [app]. rewrite rev_app_distr, rev_involutive, <- app_assoc. reflexivity.
Qed.

Lemma flatw_snoc ws g w : flatw (ws ++ [(g, w)]) = flatw ws ++ repeat 3 g ++ w.
Proof. unfold flatw. rewrite map_app, concat_app. cbn. rewrite app_nil_r. reflexivity. Qed.

Lemma rep3_add a b : repeat 3 (a + b) = repeat 3 b ++ repeat 3 a.
Proof. rewrite Nat.add_comm, repeat_app. reflexivity. Qed.

Lemma rep3_S g : repeat 3 (S g) = repeat 3 g ++ [3].
Proof. induction g as [|g IH]; [reflexivity|]. cbn [repeat] in *. rewrite IH at 1. reflexivity. Qed.

Lemma bumpL_ne X q : X <> [] -> bumpL X q <> [].
Proof.
  intros HX. unfold bumpL. destruct (rev X) as [|x rX] eqn:E.
  - apply (f_equal (@rev nat)) in E. rewrite rev_involutive in E. cbn in E. congruence.
  - destruct (Nat.eqb q 1); intros H; apply app_eq_nil in H as [_ H]; discriminate.
Qed.

Lemma strip1_ne w w' o : w <> [] -> strip 1 w = (w', o) -> w' <> [].
Proof.
  intros Hw Hs. apply strip_spec in Hs as [_ H]. destruct w as [|a w]; [congruence|].
  destruct w' as [|b w']; [|discriminate]. cbn in H. lia.
Qed.

Lemma app_ne_l {A} (x y : list A) : x <> [] -> x ++ y <> [].
Proof. destruct x; [congruence|]. discriminate. Qed.

Lemma firstJ_ne q : firstJ q <> [].
Proof. unfold firstJ. destruct (Nat.eqb q 1); discriminate. Qed.
Lemma firstN_ne q : firstN q <> [].
Proof. unfold firstN. destruct (Nat.eqb q 1); discriminate. Qed.

Lemma hact_spec J h :
  match hact J h with
  | HStep J' h' o t' => fstep0 J h = Some (J', h' ++ repeat 3 o, t') /\ h' <> []
  | HHalt => J = true /\ exists rest, h = 7 :: rest /\ oddl rest
  | HFail => True
  end.
Proof.
  destruct h as [|a1 rest]; [exact I|]. unfold hact, fstep0, fstep.
  pose proof (split_even_spec rest) as S.
  destruct (split_even rest) as [[[X a] Y]|].
  - destruct (strip 1 (bumpL (a1 :: X) (Init.Nat.div2 a) ++ Dw Y)) as [w' o] eqn:Es.
    pose proof Es as Es'. apply strip_spec in Es as [-> _]. split; [reflexivity|].
    eapply strip1_ne; [|exact Es']. apply app_ne_l, bumpL_ne. discriminate.
  - destruct J, (Init.Nat.even a1) eqn:E.
    + destruct (strip 1 (firstJ (Init.Nat.div2 a1) ++ Dw rest)) as [w' o] eqn:Es.
      pose proof Es as Es'. apply strip_spec in Es as [-> _]. split; [reflexivity|].
      eapply strip1_ne; [|exact Es']. apply app_ne_l, firstJ_ne.
    + destruct (Nat.eqb a1 7) eqn:E7; [|exact I]. apply Nat.eqb_eq in E7. subst.
      split; [reflexivity|]. exists rest. split; [reflexivity|exact S].
    + destruct (strip 1 (firstN (Init.Nat.div2 a1) ++ Dw rest)) as [w' o] eqn:Es.
      pose proof Es as Es'. apply strip_spec in Es as [-> _]. split; [reflexivity|].
      eapply strip1_ne; [|exact Es']. apply app_ne_l, firstN_ne.
    + destruct (strip 1 (3 :: Dw (a1 :: rest))) as [w' o] eqn:Es.
      pose proof Es as Es'. apply strip_spec in Es as [-> _]. split; [reflexivity|].
      eapply strip1_ne; [|exact Es']. discriminate.
Qed.

Lemma vis_go_spec fuel : forall J h rws, h <> [] ->
  match vis_go fuel J h rws with
  | VR J' h' rws' o t' => fstep0 J (h ++ flatw (rev rws)) = Some (J', h' ++ flatw (rev rws') ++ repeat 3 o, t') /\ h' <> []
  | VHalt => J = true /\ exists rest, h ++ flatw (rev rws) = 7 :: rest /\ oddl rest
  | VBad => True
  end.
Proof.
  induction fuel as [|f IH]; intros J h rws Hh; [exact I|].
  destruct rws as [|[g w] rest].
  - cbn [vis_go rev flatw map List.concat]. rewrite app_nil_r.
    pose proof (hact_spec J h) as S. destruct (hact J h) as [J' h' o t'| |]; [|exact S|exact I].
    destruct S as [S1 S2]. split; [|exact S2]. rewrite S1. reflexivity.
  - cbn [vis_go]. cbn [rev]. rewrite flatw_snoc.
    unfold act. pose proof (split_even_spec w) as Sw.
    destruct (split_even w) as [[[X a] Y]|] eqn:Es.
    + destruct Sw as [Hw [Ea HY]].
      destruct X as [|x X'].
      * destruct (strip 0 (bumpL [3] (Init.Nat.div2 a) ++ Dw Y)) as [w' o] eqn:Est. cbn [a_w a_pass a_take a_out].
        apply strip_spec in Est as [Est _].
        destruct w' as [|w0 w']; [exact I|].
        destruct g as [|g'].
        -- destruct rest as [|[g2 w2] rest2].
           ++ specialize (IH J (h ++ w) [] (app_ne_l _ _ Hh)). cbn [rev flatw map List.concat] in IH |- *.
              rewrite app_nil_r in IH. cbn [repeat app]. exact IH.
           ++ specialize (IH J h ((g2, w2 ++ w) :: rest2) Hh). cbn [rev] in IH |- *.
              rewrite flatw_snoc in IH. rewrite flatw_snoc. cbn [repeat app]. rewrite <- !app_assoc. exact IH.
        -- split; [|exact Hh]. destruct h as [|a1 hr]; [congruence|].
           unfold fstep0, fstep. cbn [app].
           rewrite (rep3_S g').
           assert (split_even (hr ++ flatw (rev rest) ++ (repeat 3 g' ++ [3]) ++ w) = Some ((hr ++ flatw (rev rest) ++ repeat 3 g' ++ [3]) ++ [], a, Y)) as E.
           { replace (hr ++ flatw (rev rest) ++ (repeat 3 g' ++ [3]) ++ w) with ((hr ++ flatw (rev rest) ++ repeat 3 g' ++ [3]) ++ w) by (rewrite <- !app_assoc; reflexivity).
             apply split_even_app_some. exact Es. }
           rewrite E. rewrite app_nil_r. rewrite adjc_true.
           replace (a1 :: hr ++ flatw (rev rest) ++ repeat 3 g' ++ [3]) with ((a1 :: hr ++ flatw (rev rest) ++ repeat 3 g') ++ [3]) by (cbn; rewrite <- !app_assoc; reflexivity).
           rewrite bumpL_app by discriminate. rewrite <- app_assoc, Est. cbn [rev]. rewrite flatw_snoc. cbn [app]. rewrite <- !app_assoc. reflexivity.
      * destruct (strip 0 (bumpL (x :: X') (Init.Nat.div2 a) ++ Dw Y)) as [w' o] eqn:Est. cbn [a_w a_pass a_take a_out].
        apply strip_spec in Est as [Est _].
        destruct w' as [|w0 w']; [exact I|].
        split; [|exact Hh]. destruct h as [|a1 hr]; [congruence|].
        unfold fstep0, fstep. cbn [app].
        assert (split_even (hr ++ flatw (rev rest) ++ repeat 3 g ++ w) = Some ((hr ++ flatw (rev rest) ++ repeat 3 g) ++ x :: X', a, Y)) as E.
        { replace (hr ++ flatw (rev rest) ++ repeat 3 g ++ w) with ((hr ++ flatw (rev rest) ++ repeat 3 g) ++ w) by (rewrite <- !app_assoc; reflexivity).
          apply split_even_app_some. exact Es. }
        rewrite E, adjc_true.
        replace (a1 :: (hr ++ flatw (rev rest) ++ repeat 3 g) ++ x :: X') with ((a1 :: hr ++ flatw (rev rest) ++ repeat 3 g) ++ x :: X') by reflexivity.
        rewrite bumpL_app by discriminate. rewrite <- app_assoc, Est. cbn [rev]. rewrite flatw_snoc. cbn [app]. rewrite <- !app_assoc. reflexivity.
    + destruct (strip 0 (Dw w)) as [w' o] eqn:Est. cbn [a_w a_pass a_take a_out].
      apply strip_spec in Est as [Est _].
      destruct w' as [|w0 w']; [exact I|].
      specialize (IH J h rest Hh).
      destruct (vis_go f J h rest) as [J' h' rest' o' t'| |].
      * destruct IH as [IH1 IH2]. split; [|exact IH2].
        rewrite app_assoc, fstep0_app_odd.
        -- rewrite IH1. cbn [option_map]. cbn [rev]. rewrite flatw_snoc, Dw_app, Dw_rep3, Est, rep3_add.
           rewrite <- !app_assoc. reflexivity.
        -- apply app_ne_l. exact Hh.
        -- apply Forall_app. split; [apply oddl_rep3|exact Sw].
      * destruct IH as [IH1 [r [IH2 IH3]]]. split; [exact IH1|]. exists (r ++ repeat 3 g ++ w).
        rewrite app_assoc, IH2. split; [reflexivity|]. apply Forall_app. split; [exact IH3|].
        apply Forall_app. split; [apply oddl_rep3|exact Sw].
      * exact I.
Qed.

Lemma Forall_okc_Dw w : Forall okc (Dw w).
Proof.
  induction w as [|x w IH]; [constructor|]. change (Dw (x :: w)) with (Dx x ++ Dw w).
  apply Forall_app. split; [|exact IH]. unfold Dx. apply Forall_app. split.
  - apply Forall_forall. intros y Hy. apply repeat_spec in Hy. subst. unfold okc. lia.
  - constructor; [unfold okc; lia|constructor].
Qed.

Lemma Forall_okc_rep2 k : Forall okc (repeat 2 k).
Proof. apply Forall_forall. intros y Hy. apply repeat_spec in Hy. subst. unfold okc. lia. Qed.

Lemma Forall_okc_bumpL X q : Forall okc X -> Forall okc (bumpL X q).
Proof.
  intros H. unfold bumpL. destruct (rev X) as [|x rX] eqn:E; [constructor|].
  assert (Forall okc (rev X)) as H' by (apply Forall_rev; exact H). rewrite E in H'. inversion H' as [|? ? Hx HrX]; subst.
  apply Forall_app. split; [apply Forall_rev; exact HrX|].
  destruct (PeanoNat.Nat.eqb q 1).
  - constructor; [unfold okc in *; lia|constructor].
  - constructor; [unfold okc in *; lia|]. apply Forall_app. split; [apply Forall_okc_rep2|]. constructor; [unfold okc; lia|constructor].
Qed.

Lemma fstep0_okc J cs J' cs' t' : Forall okc cs -> fstep0 J cs = Some (J', cs', t') -> Forall okc cs'.
Proof.
  intros H Hf. destruct cs as [|a1 rest]; [discriminate|]. unfold fstep0, fstep in Hf.
  pose proof (split_even_spec rest) as S.
  destruct (split_even rest) as [[[X a] Y]|].
  - inversion Hf; subst. clear Hf. try rewrite adjc_true. destruct S as [-> _].
    inversion H as [|? ? Ha1 Hr]; subst.
    apply Forall_app. split; [|apply Forall_okc_Dw]. apply Forall_okc_bumpL.
    constructor; [exact Ha1|]. apply Forall_app in Hr as [Hr _]. exact Hr.
  - destruct J, (Init.Nat.even a1); inversion Hf; subst; clear Hf; try rewrite adjc_true.
    + apply Forall_app. split; [|apply Forall_okc_Dw]. unfold firstJ. destruct (PeanoNat.Nat.eqb _ 1).
      * constructor; [unfold okc; lia|constructor].
      * constructor; [unfold okc; lia|]. apply Forall_app. split; [apply Forall_okc_rep2|]. constructor; [unfold okc; lia|constructor].
    + apply Forall_app. split; [|apply Forall_okc_Dw]. unfold firstN. destruct (PeanoNat.Nat.eqb _ 1).
      * constructor; [unfold okc; lia|constructor].
      * constructor; [unfold okc; lia|]. apply Forall_app. split; [apply Forall_okc_rep2|]. constructor; [unfold okc; lia|constructor].
    + constructor; [unfold okc; lia|]. apply Forall_okc_Dw.
Qed.

Definition cfgV (s : VS) := cfgB (lensJ (vJ s) (flat (vh s) (vws s) (vge s))) (vt s).
Definition okV (s : VS) : Prop := Forall okc (flat (vh s) (vws s) (vge s)) /\ vh s <> [].

Lemma flat_rev_rev h ws ge : flat h ws ge = (h ++ flatw (rev (rev ws))) ++ repeat 3 ge.
Proof. rewrite rev_involutive. unfold flat. rewrite app_assoc. reflexivity. Qed.

Lemma adjc_false_rep3 L g : adjc false (L ++ repeat 3 (S g)) = L ++ repeat 3 g ++ [2].
Proof.
  unfold adjc. rewrite rep3_S, app_assoc, removelast_snoc, last_snoc. rewrite <- app_assoc. reflexivity.
Qed.

Theorem vis_step s s' : okV s -> vis s = FNext s' -> cfgV s --> cfgV s' /\ okV s'.
Proof.
  intros [Hok Hh] Hv. unfold vis in Hv.
  pose proof (vis_go_spec (S (length (vws s))) (vJ s) (vh s) (rev (vws s)) Hh) as HS.
  destruct (vis_go (S (length (vws s))) (vJ s) (vh s) (rev (vws s))) as [J' h' rws' o t'| |]; try discriminate.
  destruct HS as [S1 S2].
  assert (fstep0 (vJ s) (flat (vh s) (vws s) (vge s)) = Some (J', (h' ++ flatw (rev rws') ++ repeat 3 o) ++ repeat 3 (vge s), t')) as F.
  { rewrite flat_rev_rev, fstep0_app_odd.
    - rewrite S1. cbn [option_map]. rewrite Dw_rep3. reflexivity.
    - apply app_ne_l. exact Hh.
    - apply oddl_rep3. }
  pose proof (fstep0_okc _ _ _ _ _ Hok F) as Fok.
  assert (forall cs t, fstep (vJ s) (flat (vh s) (vws s) (vge s)) t = Some (J', adjc t cs, t') ->
           cs = (h' ++ flatw (rev rws') ++ repeat 3 o) ++ repeat 3 (vge s) -> True) as _ by auto.
  destruct s as [J h ws ge t]. cbn [vJ vh vws vge vt] in *.
  replace ((h' ++ flatw (rev rws') ++ repeat 3 o) ++ repeat 3 ge) with (h' ++ flatw (rev rws') ++ repeat 3 (ge + o)) in F, Fok
    by (rewrite rep3_add, <- !app_assoc; reflexivity).
  destruct t.
  - inversion Hv; subst. clear Hv. unfold cfgV, okV. cbn [vJ vh vws vge vt].
    split; [|split; [exact Fok|exact S2]].
    apply frame_ok; [exact Hok|]. rewrite fstep_adj, F. reflexivity.
  - destruct (ge + o) as [|ge2] eqn:Eg; [discriminate|]. inversion Hv; subst. clear Hv.
    unfold cfgV, okV. cbn [vJ vh vws vge vt].
    assert (flat h' (rev rws' ++ [(ge2, [2])]) 0 = adjc false (h' ++ flatw (rev rws') ++ repeat 3 (S ge2))) as Ef.
    { rewrite app_assoc, adjc_false_rep3. unfold flat. rewrite flatw_snoc. cbn [repeat]. rewrite app_nil_r, <- !app_assoc. reflexivity. }
    split; [|split].
    + apply frame_ok; [exact Hok|]. rewrite fstep_adj, F. cbn [option_map]. rewrite Ef. reflexivity.
    + rewrite Ef. rewrite app_assoc, adjc_false_rep3. rewrite app_assoc in Fok. apply Forall_app in Fok as [Fok _].
      apply Forall_app. split; [exact Fok|]. apply Forall_app. split.
      * apply Forall_forall. intros y Hy. apply repeat_spec in Hy. subst. unfold okc. lia.
      * constructor; [unfold okc; lia|constructor].
    + exact S2.
Qed.

Theorem vis_halt s : okV s -> vis s = FHalt -> 2 <= length (flat (vh s) (vws s) (vge s)) -> halts tm (cfgV s).
Proof.
  intros [Hok Hh] Hv Hlen. unfold vis in Hv.
  pose proof (vis_go_spec (S (length (vws s))) (vJ s) (vh s) (rev (vws s)) Hh) as HS.
  destruct (vis_go (S (length (vws s))) (vJ s) (vh s) (rev (vws s))); try discriminate.
  1:{ destruct (vt s); [discriminate|]. destruct (vge s + o); discriminate. }
  destruct HS as [HJ [rest [S1 S2]]]. rewrite rev_involutive in S1.
  unfold cfgV. rewrite HJ. unfold flat. rewrite app_assoc, S1. cbn [app].
  apply halt_frame.
  - intros Hn. unfold flat in Hlen. rewrite app_assoc, S1 in Hlen. apply app_eq_nil in Hn as [H1 H2]. cbn [app] in Hlen. rewrite H1, H2 in Hlen. cbn in Hlen. lia.
  - unfold flat in Hok. rewrite app_assoc, S1 in Hok. inversion Hok as [|? ? _ Hr]; subst.
    apply Forall_oddc; [exact Hr|]. apply Forall_app. split; [exact S2|apply oddl_rep3].
Qed.

End Word.

(** * The evaluator *)
Module Mach.
Import List Arith ZArith NArith Bool PrimInt63 Uint63 Sint63. Import Eqb. Import ListNotations.
Import Tape Word.
Local Open Scope sint63_scope.
Local Open Scope bool_scope.
Notation "'do' x <- e ; f" := (match e with Some x => f | None => None end) (at level 200, x pattern, right associativity).
Notation "a &&& b" := (if a then b else false) (at level 40, left associativity).

(* ---- digits: value = sum c 2^(30p), high first, |c| <= 2^29, c <> 0 ---- *)
Inductive dig := E | D (p c : int) (r : dig).
Inductive car := K (cp c : int) (r : dig).
Definition B := 1073741824. Definition H := 536870912. Definition M := 1073741823.
Definition out (p x : int) (r : dig) : car :=
  let l := ((x + H) land M) - H in
  K (p + 1) (asr (x - l) 30) (if l =? 0 then r else D p l r).
Fixpoint flush (n : nat) (cp c p : int) (r : dig) : car :=
  match n with
  | O => K cp c r
  | S n => if cp =? p then K cp c r else if c =? 0 then K cp c r else
           let '(K cp c r) := out cp c r in flush n cp c p r
  end.
Definition fin (p x : int) (s : car) : car :=
  let '(K cp c r) := s in
  if c =? 0 then out p x r else
  if cp =? p then out p (x + c) r else
  let '(K cp c r) := flush 4 cp c p r in out p (x + c) r.
Fixpoint close (n : nat) (cp c : int) (r : dig) : dig :=
  match n with O => r | S n => if c =? 0 then r else let '(K cp c r) := out cp c r in close n cp c r end.
Fixpoint lin (m q k : int) (a : dig) : dig -> car :=
  match a with
  | E => fix lb (b : dig) := match b with E => K 0 k E | D p y b => fin p y (lb b) end
  | D p1 x a' => fix lb (b : dig) := match b with
      | E => fin (p1 + q) (m * x) (lin m q k a' E)
      | D p2 y b' =>
          let p := p1 + q in
          if p =? p2 then fin p (m * x + y) (lin m q k a' b')
          else if p2 <? p then fin p (m * x) (lin m q k a' b)
          else fin p2 y (lb b')
      end
  end.
Definition linc m q k a b := let '(K cp c r) := lin m q k a b in close 4 cp c r.
Definition pw3 (d : int) := if d =? 0 then 1 else if d =? 1 then 3 else if d =? 2 then 9 else 27.
Fixpoint tdiv (r p : int) (l : dig) : option dig :=
  match l with
  | E => if r =? 0 then Some E else None
  | D q c tl =>
      if (r =? 0) || (q =? p - 1) then
        let v := if r =? 0 then c else r * B + c in
        let m := Sint63.rem v 3 in
        let m := if m =? 2 then (-1) else if m =? (-2) then 1 else m in
        let e := Sint63.div (v - m) 3 in
        do t <- tdiv m q tl; Some (if e =? 0 then t else D q e t)
      else None
  end.
Inductive cn := N (d : int) (t : dig) | NX.          (* NX: out of range, every test on it fails *)
Definition okn (d : int) (t : dig) : cn := if (0 <=? d) &&& (d <=? 2) then match t with E => N d t | D p _ _ => if p <? 2147483648 then N d t else NX end else NX.
Fixpoint reduce (n : nat) (d : int) (t : dig) : cn :=
  match n with O => okn d t | S n => if d =? 0 then okn 0 t else
    match tdiv 0 0 t with Some t' => reduce n (d - 1) (linc 1 0 0 t' E) | None => okn d t end end.
Definition grd (m q k : int) : bool :=
  (-2147483648 <=? m) &&& (m <=? 2147483648) &&& (0 <=? q) &&& (q <? 2147483648) &&& (-1099511627776 <=? k) &&& (k <=? 1099511627776).
Definition clc (m q : int) (a b : cn) (k : int) : cn :=
  match a, b with
  | N da ta, N db tb => if grd m q k then
      if da =? db then (if da =? 0 then okn 0 (linc m q k ta tb) else reduce 4 da (linc m q (k * pw3 da) ta tb))
      else if da <? db then reduce 4 db (linc m q (k * pw3 db) (linc (pw3 (db - da)) 0 0 ta E) tb)
      else reduce 4 da (linc m q (k * pw3 da) ta (linc (pw3 (da - db)) 0 0 tb E))
      else NX
  | _, _ => NX end.
Definition c0' := N 0 E.
Definition ci (k : int) : cn := clc 1 0 c0' c0' k.
Fixpoint dsum (t : dig) (s : int) := match t with E => s | D _ c r => dsum r (s + c) end.
Definition pmod (a m : int) := let r := Sint63.rem a m in if r <? 0 then r + m else r.
Fixpoint dsum27 (t : dig) (s : int) := match t with E => s | D p c r =>
  let e := Sint63.rem p 3 in dsum27 r (s + Sint63.rem c 27 * (if e =? 0 then 1 else if e =? 1 then 19 else 10)) end.
(* residue mod 3; 9 = failure *)
Definition cmod3 (a : cn) : int := match a with NX => 9 | N d t =>
  if d =? 0 then pmod (dsum t 0) 3 else
  let s := pmod (dsum27 t 0) (3 * pw3 d) in
  if Sint63.rem s (pw3 d) =? 0 then Sint63.div s (pw3 d) else 9 end.
Fixpoint low (t : dig) : int := match t with E => 0 | D p c E => if p =? 0 then c land 3 else 0 | D _ _ r => low r end.
Definition cmod4 (a : cn) : int := match a with NX => 9 | N d t => if d =? 0 then low t else if d =? 2 then low t else (3 * low t) land 3 end.
Fixpoint dec (t : dig) : option dig := match t with E => Some E | D p c r => if p =? 0 then None else do r <- dec r; Some (D (p - 1) c r) end.
Definition cdiv4 (a : cn) : option cn := match a with NX => None | N d t => do t <- dec (linc 268435456 0 0 t E); Some (okn d t) end.
Definition cdiv3 (a : cn) : cn := match a with NX => NX | N d t => reduce 4 (d + 1) t end.
Definition csgn (a : cn) : option comparison := match a with NX => None | N _ E => Some Eq | N _ (D _ c _) => Some (if c <? 0 then Lt else Gt) end.
Fixpoint dcmp (a b : dig) : comparison :=
  match a, b with
  | E, E => Eq
  | E, D _ c _ => if c <? 0 then Gt else Lt
  | D _ c _, E => if c <? 0 then Lt else Gt
  | D p x a', D q y b' =>
      if p =? q then (if x =? y then dcmp a' b' else if x <? y then Lt else Gt)
      else if q <? p then (if x <? 0 then Lt else Gt) else (if y <? 0 then Gt else Lt)
  end.
Definition ccmp (a b : cn) : option comparison := match a, b with N da ta, N db tb =>
  if da =? db then Some (dcmp ta tb) else csgn (clc (-1) 0 b a 0) | _, _ => None end.
Inductive sm := Sm (x : int) | Big | Bad.
Definition csmall (a : cn) : sm := match a with NX => Bad | N d t =>
  match t with
  | E => Sm 0
  | D p c r => if 1 <? p then (if c <? 0 then Bad else Big) else
      let v := if p =? 0 then c else match r with E => c * B | D _ c' _ => c * B + c' end in
      Sm (if d =? 0 then v else Sint63.div v (pw3 d))
  end end.

(* ---- symbolic numbers a Y + b k + c ---- *)
Inductive num := C (c : cn) | A (a b c : cn).
Record ctx := Cx { ymin : cn; kmax : int }.
Definition isz (a : cn) := match a with N _ E => true | _ => false end.
Definition norm a b c := if isz a &&& isz b then C c else A a b c.
Definition spl (x : num) := match x with C c => (c0', c0', c) | A a b c => (a, b, c) end.
Definition lc (m q : int) (x y : num) (k : int) : num :=
  match x, y with
  | C a, C b => C (clc m q a b k)
  | _, _ => let '(a, b, c) := spl x in let '(a', b', c') := spl y in
            norm (clc m q a a' 0) (clc m q b b' 0) (clc m q c c' k)
  end.
Definition zero := C c0'.
Definition of_int k := C (ci k).
Definition addk a k := if k =? 0 then a else lc 1 0 a zero k.
Definition nadd a b := lc 1 0 a b 0.
Definition nsub a b := lc (-1) 0 b a 0.
Definition sh (g : int) a b k := let e := g + g in let q := Sint63.div e 30 in
  if (0 <=? g) &&& (g <? 2147483648) then lc (1 << (e - 30 * q)) q a b k else C NX.
Definition gadd (a b : int) := if (0 <=? a) &&& (a <? 2147483648) &&& (0 <=? b) &&& (b <? 2147483648) then a + b else -1.
Fixpoint mulbig (c : cn) (t : dig) : cn := match t with E => c0' | D p d r => clc d p c (mulbig c r) 0 end.
Section Ctx.
Variable cx : ctx.
Definition ytop : dig := match ymin cx with N d t => if d =? 0 then t else E | NX => E end.
Definition sgn_at a b c k := csgn (clc 1 0 (if isz a then c0' else mulbig a ytop) (clc k 0 b c 0) 0).
Definition nsgn (x : num) : option comparison :=
  match x with C c => csgn c
  | A a b c => let s0 := sgn_at a b c 0 in let s1 := sgn_at a b c (kmax cx) in
     match csgn a, s0, s1 with
     | Some Eq, Some Gt, Some Gt => Some Gt | Some Eq, Some Lt, Some Lt => Some Lt | Some Eq, Some Eq, Some Eq => Some Eq
     | Some Gt, Some Gt, Some Gt => Some Gt | Some Lt, Some Lt, Some Lt => Some Lt | _, _, _ => None end
  end.
(* 0 <= x, also when x vanishes at one end of the range of k *)
Definition nonneg (x : num) : bool :=
  let ok := fun o => match o with Some Eq | Some Gt => true | _ => false end in
  match x with C c => ok (csgn c) | A a b c => ok (csgn a) &&& ok (sgn_at a b c 0) &&& ok (sgn_at a b c (kmax cx)) end.
Definition ncmp (x y : num) : option comparison :=
  match x, y with C a, C b => ccmp a b | _, _ => nsgn (nsub x y) end.
Definition nmod3 (x : num) : int := match x with C c => cmod3 c
  | A a b c => if (cmod3 a =? 0) &&& (cmod3 b =? 0) then cmod3 c else 9 end.
Definition nmod4 (x : num) : int := match x with C c => cmod4 c
  | A a b c => if (cmod4 a =? 0) &&& (cmod4 b =? 0) then cmod4 c else 9 end.
Definition cmod2 (a : cn) : int := let r := cmod4 a in if r =? 9 then 9 else r land 1.
Definition nmod2 (x : num) : int := match x with C c => cmod2 c
  | A a b c => if (cmod2 a =? 0) &&& (cmod2 b =? 0) then cmod2 c else 9 end.
Definition crt (r3 r4 : int) : int := if (r3 =? 9) || (r4 =? 9) then 99 else Sint63.rem (4 * r3 + 9 * r4) 12.
Definition nmod12 x := crt (nmod3 x) (nmod4 x).
Definition nmod6 x := let r3 := nmod3 x in let r2 := nmod2 x in if (r3 =? 9) || (r2 =? 9) then 99 else Sint63.rem (4 * r3 + 3 * r2) 6.
Definition ndiv4 (x : num) : option num := match x with C c => do c <- cdiv4 c; Some (C c)
  | A a b c => do a <- cdiv4 a; do b <- cdiv4 b; do c <- cdiv4 c; Some (norm a b c) end.
Definition ndiv3 (x : num) : num := match x with C c => C (cdiv3 c) | A a b c => norm (cdiv3 a) (cdiv3 b) (cdiv3 c) end.
Definition nsmall (x : num) : sm := match x with C c => csmall c
  | A _ _ _ => match nsgn (addk x (-1000)) with Some Gt => Big | _ => Bad end end.

(* ---- words ---- *)
Definition ee (w : word) : nat := if Nat.eqb (last w 2%nat) 2 then 0%nat else 1%nat.
Definition famw : list (int * int * word) :=
 [(0,0,[2]%nat);(0,1,[6]%nat);(0,2,[5;2]%nat);(0,3,[8]%nat);(0,4,[5;2;2]%nat);(0,5,[5;5]%nat);(0,6,[2;3;2]%nat);(0,7,[2;6]%nat);(0,8,[4;2]%nat);(0,9,[7]%nat);(0,10,[2;2]%nat);(0,11,[5]%nat);
  (1,0,[9]%nat);(1,1,[2;2;2]%nat);(1,2,[2;5]%nat);(1,3,[6;2]%nat);
  (2,0,[5;2;2;6]%nat);(2,1,[5;2;4;2]%nat);(2,2,[5;2;7]%nat);(2,3,[8;2;2]%nat);(2,4,[8;5]%nat);(2,5,[5;2;2;3;2]%nat)].
Fixpoint weq (a b : word) := match a, b with [], [] => true | x :: a, y :: b => if Nat.eqb x y then weq a b else false | _, _ => false end.
Definition findf w := find (fun '(_, _, v) => weq v w) famw.
Record prof := P { nu : int; fam : int; ia : int; pP : int; pD : int; passes : list int; takes : list (int * int); steps : list word; wfam : list word }.
Definition famlist (f : int) := map snd (filter (fun '(g, _, _) => g =? f) famw).
Fixpoint mkprof (fuel : nat) (w : word) (n p dd : int) ps tk st : option prof :=
  match fuel with O => None | S fuel =>
  match findf w with
  | Some (f, a, _) => Some (P n f a p dd (rev ps) (rev tk) (rev (w :: st)) (famlist f))
  | None => let r := act w in match a_w r with [] => None | w' =>
      mkprof fuel w' (n + 1) (if a_pass r then p + 1 else p) (if a_take r then dd + 1 else dd)
        (if a_pass r then n :: ps else ps) (if a_take r then (n, 2 * dd - p) :: tk else tk) (w :: st) end
  end end.
Fixpoint nthi {X} (l : list X) (n : int) (d : X) : X := match l with [] => d | x :: l => if n =? 0 then x else nthi l (n - 1) d end.

(* ---- items ---- *)
(* ex = false: c0 and cz are only lower bounds of the gap *)
Record item := It { ip : prof; r0 : num; l0 : num; c0 : num; rz : num; lz : num; cz : num; ex : bool }.
Definition piW a := if a <? 6 then 0 else if a <? 10 then 1 else 2.
Definition deW a := if a =? 0 then 0 else if a =? 1 then 1 else if a <? 4 then 2 else 3.
Definition pi f a := if f =? 0 then piW a else if f =? 1 then (if a =? 0 then 0 else 1) else 0.
Definition de f a := if f =? 0 then deW a else if f =? 1 then (if 2 <? a then 1 else 0) else (if 4 <? a then 1 else 0).
Definition mkitem (b : bool) (p : prof) (r l c : num) : item :=
  let x := pi (fam p) (ia p) in let y := de (fam p) (ia p) in
  It p r l c (addk r (nu p - ia p)) (addk l (pP p - x)) (addk c (pP p - 2 * pD p - x + 2 * y)) b.
Definition own_tab (it : item) : option num :=
  match takes (ip it) with [] => None | tk =>
    match nsmall (c0 it) with
    | Sm c => match find (fun '(n, nd) => c - nd <=? 1) tk with Some (n, _) => Some (addk (r0 it) n) | None => None end
    | _ => None end end.
Definition own (it : item) : option num :=
  match takes (ip it), nsmall (c0 it) with
  | _ :: _, Bad => None
  | _, _ =>
  match own_tab it with Some r => Some r | None =>
  let f := fam (ip it) in let a := ia (ip it) in
  if f =? 0 then
    match nsmall (cz it) with
    | Bad => None
    | Sm c => if c <=? 5 then
        match find (fun '(h, nd) => (a <=? h) &&& (c - nd <=? 1)) [(0,0);(1,2);(3,4)] with
        | Some (h, _) => Some (addk (rz it) h)
        | None => Some (addk (rz it) (12 + (if c <=? 4 then 0 else 1))) end
      else let m := nmod3 (cz it) in if m =? 9 then None else let s := pmod (5 - m) 3 in let rem := 5 - s in
        Some (sh 1 (cz it) (rz it) (4 * (s - 5) + (if rem <=? 3 then 1 else 3)))
    | Big => let m := nmod3 (cz it) in
        if m =? 9 then Some (sh 1 (cz it) (rz it) (-17)) else
        let s := pmod (5 - m) 3 in let rem := 5 - s in
        Some (sh 1 (cz it) (rz it) (4 * (s - 5) + (if rem <=? 3 then 1 else 3)))
    end
  else if f =? 1 then
    match nsgn (cz it) with
    | Some Lt => Some (addk (rz it) (if 2 <? a then 6 else 2))
    | Some Eq => Some (addk (rz it) (if 2 <? a then 6 else 2))
    | Some Gt => Some (sh 1 (cz it) (rz it) 2)
    | None => None end
  else
    let m := nmod2 (cz it) in if m =? 9 then None else
    let q2 := addk (cz it) (0 - m) in
    match nsgn q2 with
    | Some Gt => Some (lc 3 0 q2 (rz it) 4)
    | Some _ => Some (addk (rz it) (if 4 <? a then 10 else 4))
    | None => None end
  end end.
Definition count (f : int -> bool) (l : list int) : int := fold_left (fun s x => if f x then s + 1 else s) l 0.
Definition state_tail (it : item) (r : num) : option (word * num * num) :=
    let u := nsub r (rz it) in let f := fam (ip it) in
    if f =? 2 then let a := nmod6 u in if a =? 99 then None else
      let w := addk u (0 - a) in if nmod3 w =? 0 then
      Some (nthi (wfam (ip it)) a [], lz it, addk (nsub (cz it) (ndiv3 w)) (0 - 2 * de f a)) else None
    else let a := if f =? 0 then nmod12 u else (let a := nmod4 u in if a =? 9 then 99 else a) in if 12 <=? a then None else
      do q <- ndiv4 (addk u (0 - a));
      Some (nthi (wfam (ip it)) a [], lc 1 0 q (lz it) (pi f a), lc (-1) 0 q (cz it) (pi f a - 2 * de f a)).
Definition state (it : item) (r : num) : option (word * num * num) :=
  if nu (ip it) =? 0 then state_tail it r else
  match nsmall (nsub r (r0 it)) with
  | Bad => None
  | Big => state_tail it r
  | Sm n => if nu (ip it) <=? n then state_tail it r else if n <? 0 then None else
      let ps := count (fun x => x <? n) (passes (ip it)) in
      let ds := count (fun x => x <? n) (map fst (takes (ip it))) in
      Some (nthi (steps (ip it)) n [], addk (l0 it) ps, addk (c0 it) (ps - 2 * ds))
  end.

(* ---- transfers and summaries ---- *)
Record tr := T { t0 : num; d1 : num; d2 : num }.
Record sum := Su { sg : int; str : option tr; sdl : num; scl : bool }.   (* scl: no number mentions Y or k *)
Definition isC (x : num) : bool := match x with C _ => true | _ => false end.
Definition trC (o : option tr) : bool := match o with Some t => isC (t0 t) &&& isC (d1 t) &&& isC (d2 t) | None => true end.
Definition itC (it : item) : bool := isC (r0 it) &&& isC (l0 it) &&& isC (c0 it) &&& isC (rz it) &&& isC (lz it) &&& isC (cz it).
Definition mksum (cl : bool) (g : int) (t : option tr) (dl : num) : sum := Su g t dl (cl &&& trC t &&& isC dl).
Definition app (g : int) (t : tr) (y : num) : option num :=
  let r := nmod3 y in
  if r =? 0 then Some (sh g y (t0 t) 0) else if r =? 1 then Some (sh g y (nadd (t0 t) (d1 t)) 0)
  else if r =? 2 then Some (sh g y (nadd (t0 t) (d2 t)) 0) else None.
Definition dt (t : tr) (r : int) := if r =? 0 then zero else if r =? 1 then d1 t else d2 t.
Definition comp (g : int) (t f : tr) : option tr :=
  let s0 := nmod3 (t0 f) in let e1 := nmod3 (d1 f) in let e2 := nmod3 (d2 f) in
  if (s0 =? 9) || (e1 =? 9) || (e2 =? 9) then None else
  let ts := if s0 =? 0 then t0 t else nadd (t0 t) (dt t s0) in
  let one := fun rho e em => let s := Sint63.rem (rho + s0 + em) 3 in
    if s =? s0 then sh g e zero 0 else sh g e (nsub (dt t s) (dt t s0)) 0 in
  Some (T (sh g (t0 f) ts 0) (one 1 (d1 f) e1) (one 2 (d2 f) e2)).
Inductive blk := Leaf (it : item) (s : sum) | Node (l r : blk) (lf : bool) (s : sum) | Hidden (s : sum).
Definition bsum b := match b with Leaf _ s => s | Node _ _ _ s => s | Hidden s => s end.
Definition leaf (it : item) : option blk :=
  do dl <- own it;
  let f := fam (ip it) in
  if f =? 0 then let m := nmod3 (lz it) in if m =? 9 then None else
      let v := fun r => if pmod (r - m) 3 =? 2 then 3 else 5 in
      Some (Leaf it (mksum (itC it) 1 (Some (T (lc (-4) 0 (lz it) (rz it) (v 0)) (of_int (v 1 - v 0)) (of_int (v 2 - v 0)))) dl))
  else if f =? 1 then Some (Leaf it (mksum (itC it) 1 (Some (T (lc (-4) 0 (lz it) (rz it) 0) zero zero)) dl))
  else Some (Leaf it (mksum (itC it) 1 None dl)).
Definition ftr (it : item) (s : sum) (y : num) : option (option num) :=
  let gen := fun _ : unit => match str s with None => Some None | Some t => do x <- app 1 t y; Some (Some x) end in
  if pP (ip it) =? 0 then gen tt else
  match nsmall (nsub y (l0 it)) with
  | Bad => None | Big => gen tt
  | Sm k => if pP (ip it) <=? k then gen tt else if k <? 0 then None else Some (Some (addk (r0 it) (nthi (passes (ip it)) k 0)))
  end.
(* outer None: failure; inner None: never passes *)
Definition btr (b : blk) (y : num) : option (option num) :=
  match b with Leaf it s => ftr it s y | Node _ _ _ s | Hidden s =>
    match str s with None => Some None | Some t => do x <- app (sg s) t y; Some (Some x) end end.
Definition mindl (dl : num) (xo : option num) : option (num * bool) :=
  match xo with None => Some (dl, false) | Some x => do c <- ncmp x dl; Some (match c with Lt => (x, true) | _ => (dl, false) end) end.
Definition ctr (a b : sum) : option (option tr) :=
  match str a, str b with Some f, Some t => do u <- comp (sg b) t f; Some (Some u) | _, _ => Some None end.
Definition node (l r : blk) : option blk :=
  let a := bsum l in let b := bsum r in
  do xo <- btr r (sdl a); do (dl, lf) <- mindl (sdl b) xo; do t <- ctr a b;
  Some (Node l r lf (mksum (scl a &&& scl b) (gadd (sg a) (sg b)) t dl)).
Record entry := En { eb : blk; eps : sum; eleft : bool; ehv : num }.
Definition evalf (s : sum) (h : num) : option (option num) :=
  match str s with None => Some None | Some t => do x <- app (sg s) t h; Some (Some x) end.
Definition leb (a b : num) : bool := match a, b with C x, C y => match ccmp x y with Some Gt | None => false | _ => true end | _, _ => nonneg (nsub b a) end.
Fixpoint fex (st : list entry) (h : num) : option (option num) :=
  match st with [] => Some (Some h)
  | e :: rest => if leb (ehv e) h then evalf (eps e) h else
      do yo <- fex rest h; match yo with None => Some None | Some y => btr (eb e) y end end.
Fixpoint hvgo (n : nat) (st : list entry) (lim h : num) : option num :=
  match n with O => None | S n => do yo <- fex st h;
    match yo with None => Some h | Some y => do c <- ncmp y lim; match c with Lt => hvgo n st lim (addk h 1) | _ => Some h end end end.
Definition push (b : blk) (st : list entry) (te : num) : option (list entry) :=
  let s := bsum b in
  do (ps, lf, hv0) <- match st with
    | [] => Some (s, false, zero)
    | e :: _ => do xo <- btr b (sdl (eps e)); do (dl, lf) <- mindl (sdl s) xo; do t <- ctr (eps e) s;
                Some (mksum (scl (eps e) &&& scl s) (gadd (sg (eps e)) (sg s)) t dl, lf, ehv e) end;
  do hv <- match b with
    | Leaf it _ => if pP (ip it) =? 0 then Some hv0 else
        do h <- hvgo 200 st (addk (l0 it) (pP (ip it))) te; if leb hv0 h then Some h else if leb h hv0 then Some hv0 else None
    | _ => Some hv0 end;
  Some (En b ps lf hv :: st).

(* ---- head ---- *)
Record head := Hd { hj : bool; hw : word; h0 : num; te : num; hhalt : bool }.
Definition eok (w w' : word) (o : nat) : bool := Nat.eqb (2 * o + ee w') (1 + ee w).
Fixpoint hrun (n : nat) (j : bool) (w : word) (k : int) : option (int * bool) :=
  match n with O => None | S n => match hact j w with
    | HStep _ w' o false => if eok w w' o then Some (k, false) else None
    | HStep j w' o true => if eok w w' o then hrun n j w' (k + 1) else None
    | HHalt => Some (k, true) | HFail => None end end.
Definition mkhead j w h := do (n, b) <- hrun 100 j w 0; Some (Hd j w h (addk h n) b).
Fixpoint hat (n : nat) (j : bool) (w : word) (k : int) : option (bool * word) :=
  if k =? 0 then Some (j, w) else match n with O => None | S n => match hact j w with HStep j w _ _ => hat n j w (k - 1) | _ => None end end.
Definition head_at (h : head) (t : num) := match nsmall (nsub t (h0 h)) with Sm k => hat 100 (hj h) (hw h) k | _ => None end.

(* ---- finding the failing item ---- *)
Fixpoint desc (b : blk) (below : list entry) (above : list blk) (t : num) : option (item * sum * list entry * list blk) :=
  match b with
  | Hidden _ => None
  | Leaf it s => Some (it, s, below, above)
  | Node l r lf _ => if lf then desc l below (r :: above) t else do st <- push l below t; desc r st above t
  end.
Fixpoint findb (st : list entry) (above : list blk) (t : num) :=
  match st with [] => None | e :: rest => if eleft e then findb rest (eb e :: above) t else desc (eb e) rest above t end.
Fixpoint rmost (b : blk) (below : list entry) (t : num) : option (item * list entry) :=
  match b with Hidden _ => None | Leaf it _ => Some (it, below) | Node l r _ _ => do st <- push l below t; rmost r st t end.
Fixpoint pushes (l : list blk) (st : list entry) (t : num) : option (list entry) :=
  match l with [] => Some st | b :: l => do st <- push b st t; pushes l st t end.
Fixpoint takel {X} (n : nat) (l : list X) (acc : list X) := match n, l with S n, x :: l => takel n l (x :: acc) | _, _ => (acc, l) end.
Fixpoint pair (l : list blk) : option (list blk) := match l with a :: b :: r => do n <- node a b; do t <- pair r; Some (n :: t) | l => Some l end.
Fixpoint build (n : nat) (l : list blk) : option blk := match n with O => None | S n => match l with [] => None | [b] => Some b | _ => do l <- pair l; build n l end end.
Fixpoint absorb (b : blk) (st : list entry) (t te : num) : option (list entry) :=
  match st with e :: rest =>
      if (sg (bsum (eb e)) <=? 2 * sg (bsum b)) &&& leb (ehv e) t then do n <- node (eb e) b; absorb n rest t te
      else push b st te
  | [] => push b st te end.
Definition topn := 24%nat.
Definition compact (st : list entry) (t te : num) : option (list entry) :=
  let '(rtop, rest) := takel topn st [] in          (* rtop: deepest first *)
  let '(rmid, rest') := takel topn rest [] in
  if Nat.ltb (length rmid) topn || negb (forallb (fun e => leb (ehv e) t) rmid) then Some st else
  do b <- build 10 (map eb rmid); do st' <- absorb b rest' t te; pushes (map eb rtop) st' te.

(* ---- machine ---- *)
Variable lookup : word -> option prof.
Record mst := St { hd : head; stk : list entry; kend : num; pend : option num; cnt : int }.
Definition res := (mst + bool)%type.
Definition ret (o : option mst) : res := match o with Some s => inl s | None => inr false end.
Definition do_merge (s : mst) : option mst :=
  let t := te (hd s) in
  do (itb, sb, below, above) <- findb (stk s) [] t;
  let xj := sdl sb in
  do (wb, tb, cb) <- state itb xj;
  match nsmall cb with Sm c => if ex itb &&& (c <=? 1) then
    match below with
    | e :: rest =>
        do (ita, below') <- rmost (eb e) rest t;
        do (wa, la, ca) <- state ita tb;
        do p <- lookup (wa ++ wb); do b <- leaf (mkitem (ex ita) p xj la ca);
        do st <- push b below' t; do st <- pushes above st t;
        Some (St (hd s) st (kend s) (pend s) (cnt s))
    | [] => do (j, w) <- head_at (hd s) tb; do h <- mkhead j (w ++ wb) xj;
        do st <- pushes above [] (te h); Some (St h st (kend s) (pend s) (cnt s))
    end else None | _ => None end.
Definition inject (s : mst) (t1 : num) : option mst :=
  let c := lc 1 0 (kend s) t1 (-1) in
  if negb (nonneg c) then None else
  do p <- lookup [2%nat]; do b <- leaf (mkitem true p zero (addk t1 1) c);
  do st <- push b (stk s) (te (hd s));
  let n := cnt s + 1 in
  if (24 <=? n) &&& Nat.ltb 48 (length st) then
    do st <- compact st (addk (h0 (hd s)) (-1)) (te (hd s)); Some (St (hd s) st zero None 0)
  else Some (St (hd s) st zero None n).
Definition expose (s : mst) (x : num) : res :=
  if hhalt (hd s) then
    match stk s, head_at (hd s) (te (hd s)) with
    | _ :: _, _ | _, Some (_, _ :: _ :: _) => inr true
    | _, _ => match nsgn (lc 1 0 (kend s) x (-1)) with Some Gt => inr true | _ => inr false end end
  else ret (
  do (j, w) <- head_at (hd s) (te (hd s));
  match hact j w with HStep j' w' _ false => do h <- mkhead j' w' (addk (te (hd s)) 1);
      Some (St h (stk s) (kend s) (Some (addk x 1)) (cnt s)) | _ => None end).
Definition tick (s : mst) : res :=
  match fex (stk s) (te (hd s)) with None => inr false | Some xe =>
  match pend s with
  | Some t1 =>
      if match xe with None => true | Some x => match ncmp t1 x with Some Lt => true | _ => false end end then
        match stk s with
        | [] => ret (inject s t1)
        | e :: _ => match ncmp t1 (sdl (eps e)) with
            | Some Lt => ret (inject s t1)
            | Some _ => ret (do_merge s)
            | None => inr false end end
      else inr false
  | None =>
      match stk s, xe with
      | [], Some x => expose s x
      | [], None => inr false
      | _ :: _, None => ret (do_merge s)
      | e :: _, Some x => match ncmp (sdl (eps e)) x with
          | Some Lt => ret (do_merge s)
          | Some Gt => expose s x
          | _ => inr false end
      end
  end end.
End Ctx.

(* ---- table of words, a trie keyed by codes ---- *)
Inductive trie := TN (v : option prof) (l : list (nat * trie)).
Fixpoint tget (t : trie) (w : word) : option prof :=
  match w with [] => let '(TN v _) := t in v
  | a :: w => let '(TN _ l) := t in (fix go l := match l with [] => None | (b, t') :: l => if Nat.eqb a b then tget t' w else go l end) l end.
Fixpoint tput (w : word) (p : prof) (t : trie) : trie :=
  let '(TN v l) := t in
  match w with [] => TN (Some p) l
  | a :: w => TN v ((fix go l := match l with [] => [(a, tput w p (TN None []))] | (b, t') :: l => if Nat.eqb a b then (b, tput w p t') :: l else (b, t') :: go l end) l) end.

(* ---- leaping over many periods ---- *)
Section Leap.
Variable lookup : word -> option prof.
Definition W55 := [5;5]%nat.
Definition cutx (cx : ctx) (s : mst) : option num :=
  match pend s, hhalt (hd s), stk s with
  | None, false, e :: _ :: _ =>
      do (j, w) <- head_at cx (hd s) (te (hd s));
      if j then None else if weq w W55 then
        do xo <- fex cx (stk s) (te (hd s));
        match xo with None => None | Some x => match ncmp cx (sdl (eps e)) x with Some Gt => Some x | _ => None end end
      else None
  | _, _, _ => None end.
Definition topitem (st : list entry) : option (item * list entry) :=
  match st with e :: rest => match eb e with Leaf it _ => Some (it, rest) | _ => None end | [] => None end.
Fixpoint period (cx : ctx) (fuel : nat) (s : mst) : option (mst * num) :=
  match fuel with O => None | S fuel =>
    match tick cx lookup s with inr _ => None | inl s' =>
      match cutx cx s' with Some x => Some (s', x) | None => period cx fuel s' end end end.
(* the state at a cut: one item p r l c on top of st, head N[5;5] at clock t *)
Definition cutst (cx : ctx) (b : bool) (p : prof) (r l c : num) (st : list entry) (t K : num) : option (mst * num) :=
  do b <- leaf cx (mkitem b p r l c); do st <- push cx b st t;
  let s := St (Hd false W55 t t false) st K None 0 in
  do x <- cutx cx s; Some (s, x).
Definition iszero (x : num) := match x with C c => isz c | _ => false end.
Definition cpart (x : num) : option cn := match x with C c => Some c | A a _ c => if isz a then Some c else None end.
Definition csub (a b : cn) := clc (-1) 0 b a 0.
Definition lin1 (c k : cn) : num := norm c0' k c.                  (* k*k + c *)
Definition cmulz (n : int) (a : cn) := clc n 0 a c0' 0.
Definition one_period (cx : ctx) (b : bool) (p : prof) (dr : num) (x0 : int) (l c kl kc t : cn) (K : num) (base : entry) : option (item * num * num) :=
  do (s, _) <- cutst cx b p (nadd (A (ci 12) c0' (ci x0)) dr) (lin1 l kl) (lin1 c kc) [base] (lin1 t (ci 12)) K;
  do (s2, _) <- period cx 200 s;
  do (it2, rest) <- topitem (stk s2);
  match rest with [e] => match eb e with Hidden _ => Some (it2, te (hd s2), kend s2) | _ => None end | _ => None end.
Definition per_ok (ym : cn) (n : int) (b : bool) (p : prof) (dr : num) (x0 : int) (l c kl kc t : cn) (K : num) (base : entry) : bool :=
  let cx := Cx ym (n - 1) in
  match one_period cx b p dr x0 l c kl kc t K base with None => false | Some (it2, t2, K2) =>
    match steps (ip it2), steps p with w :: _, w' :: _ => weq w w' | _, _ => false end &&& (nu (ip it2) =? nu p) &&& (ia (ip it2) =? ia p) &&& Bool.eqb (ex it2) b &&&
    iszero (nsub (l0 it2) (lin1 (clc 1 0 l kl 0) kl)) &&& iszero (nsub (c0 it2) (lin1 (clc 1 0 c kc 0) kc)) &&&
    iszero (nsub t2 (lin1 (clc 1 0 t c0' 12) (ci 12))) &&& iszero (nsub K2 K) &&&
    (nmod12 (rz it2) =? x0) &&&
    match nsgn cx (nsub (rz it2) (A (ci 24) c0' (ci (2 * x0)))) with Some Gt | Some Eq => true | _ => false end end.
Fixpoint up (f : int -> bool) (fuel : nat) (n : int) : int := match fuel with O => n | S k => if f (2 * n) then up f k (2 * n) else n end.
Fixpoint bis (f : int -> bool) (fuel : nat) (lo hi : int) : int := match fuel with O => lo | S k =>
  if hi - lo <=? 1 then lo else let m := asr (lo + hi) 1 in if f m then bis f k m hi else bis f k lo m end.
(* every number kept below the cut is free of Y and k *)
Definition closed (st : list entry) : bool := forallb (fun e => scl (bsum (eb e)) &&& scl (eps e) &&& isC (ehv e)) st.
Definition wfc (a : cn) : bool := match a with N d (D p c E) => (d =? 0) &&& (0 <=? p) &&& (p <? 2147483648) &&& (0 <? c) &&& (c <? 536870912) | _ => false end.
(* a one-digit lower bound for x/12 *)
Definition guess (cx : ctx) (x : num) : option cn :=
  let v := match x with C c => c | A a b c => clc 1 0 (mulbig a (ytop cx)) c 0 end in
  match v with NX => None | N d t => if d =? 0 then match t with D p c _ => if c <? 64 then Some (N 0 (D (p - 1) (H - 1) E)) else Some (N 0 (D p (asr c 5) E)) | E => None end else None end.
(* After a leap the item left on top has the right clock 12Y+.., and so do the left clock and the gap of the item injected next to it.
   The clock between the two items is counted from another origin, and of the gap a lower bound is kept: then Y is gone. *)
Definition lowc (cx : ctx) (x : num) : option num := match x with C _ => Some x
  | A a b c => if isz b then match csgn a with Some Gt => Some (C (clc 1 0 (mulbig a (ytop cx)) c 0)) | _ => None end else None end.
Definition rebase (cx : ctx) (eB eT : entry) (low : list entry) (t : num) : option (list entry) :=
  match eb eB, eb eT with
  | Leaf iB _, Leaf iT _ =>
      do d <- match r0 iT with A a b _ => Some (A a b c0') | C _ => None end;
      do bT <- leaf cx (mkitem (ex iT) (ip iT) (nsub (r0 iT) d) (l0 iT) (c0 iT));
      do cl <- lowc cx (c0 iB);
      do bB <- leaf cx (mkitem (ex iB &&& isC (c0 iB)) (ip iB) (r0 iB) (nsub (l0 iB) d) cl);
      if leb cx (sdl (eps eT)) (nadd (sdl (bsum bT)) d) &&& leb cx (sdl (eps eB)) (sdl (bsum bB)) then
        do st <- push cx bT low t; push cx bB st t
      else None
  | _, _ => None end.
Fixpoint settle (cx : ctx) (st : list entry) (t : num) : option (list entry) :=
  match st with
  | [] => None
  | e :: rest => match rest with
      | [] => None
      | e' :: low => if match low with [] => true | e2 :: _ => scl (eps e2) end then rebase cx e e' low t
                     else do st' <- settle cx rest t; push cx (eb e) st' t end end.
(* n periods at once, once one symbolic period has been checked for all of them *)
Definition far (ym' : cn) (n : int) (b : bool) (p : prof) (dr : num) (x0 : int) (l c kl kc t : cn) (K : num) (rest : list entry) (base : entry) : option (cn * mst) :=
  if (0 <? n) &&& (n <? 1099511627776) &&& per_ok ym' n b p dr x0 l c kl kc t K base then
    let ym2 := clc (1 << (Sint63.rem n 30)) (Sint63.div n 30) ym' c0' 0 in
    do (s', _) <- cutst (Cx ym2 0) b p (nadd (A (ci 12) c0' (ci x0)) dr) (C (clc 1 0 l (cmulz n kl) 0)) (C (clc 1 0 c (cmulz n kc) 0)) rest (C (clc 1 0 t c0' (12 * n))) K;
    Some (ym2, s')
  else None.
Definition jump (ym : cn) (s : mst) : option (cn * mst) :=
  let cx := Cx ym 0 in
  do _ <- cutx cx s;
  do (it, rest) <- topitem (stk s);
  if negb (closed rest) then None else
  match rest, l0 it, c0 it, te (hd s) with
  | e :: _, C l, C c, C t =>
      let x0 := nmod12 (rz it) in let p := ip it in let b := ex it in let dr := nsub (r0 it) (rz it) in
      let base := En (Hidden (eps e)) (eps e) false (ehv e) in
      if leb cx (ehv e) (C t) &&& isC (kend s) &&& isC dr &&& (x0 <? 12) then
      do ym' <- guess cx (rz it);
      match nsgn cx (nsub (rz it) (C (clc 12 0 ym' c0' x0))) with Some Gt => if negb (wfc ym') then None else
        do (it2, _, _) <- one_period (Cx ym' 0) b p dr x0 l c c0' c0' t (kend s) base;
        do l2 <- cpart (l0 it2); do c2 <- cpart (c0 it2);
        let kl := csub l2 l in let kc := csub c2 c in
        let ok := fun n => per_ok ym' n b p dr x0 l c kl kc t (kend s) base in
        if ok 48 then let n0 := up ok 28 48 in far ym' (bis ok 40 n0 (2 * n0)) b p dr x0 l c kl kc t (kend s) rest base else None
      | _ => None end
      else None
  | _, _, _, _ => None end.
(* how deep the lowest entry with Y in it lies; 0 = none *)
Fixpoint depth (st : list entry) : int := match st with [] => 0 | e :: rest =>
  let d := depth rest in if d =? 0 then (if scl (bsum (eb e)) &&& scl (eps e) then 0 else 1) else d + 1 end.
Definition leap (ym : cn) (s : mst) : option (cn * mst) :=
  let cx := Cx ym 0 in
  do _ <- cutx cx s;
  do (it, rest) <- topitem (stk s);
  if closed rest &&& isC (l0 it) &&& isC (c0 it) then jump ym s else
  do st <- settle cx (stk s) (te (hd s));
  let s' := St (hd s) st (kend s) (pend s) (cnt s) in
  if 16 <=? depth (stk s) then Some (ym, s') else
  match jump ym s' with Some _ => Some (ym, s') | None => None end.
Definition tick2 (ys : cn * mst) : (cn * mst) + bool :=
  let '(ym, s) := ys in
  match leap ym s with Some r => inl r | None =>
    match tick (Cx ym 0) lookup s with inl s => inl (ym, s) | inr b => inr b end end.
End Leap.

Definition words : list word := [[2];[2;2;2;2;2;8];[2;2;2;5;8];[2;2;2;8];[2;2;2;8;5];[2;2;8];[2;2;8;5];[2;3;2;7;8];[2;3;2;8];[2;3;2;8;5];[2;5;2;5];[2;5;6];[2;5;8];[2;5;8;5];[2;6;2;5];[2;6;6];[2;6;8];[2;6;8;5];[2;8];[2;8;5];[2;8;8];[4;2;6;6];[4;2;8];[4;2;8;5];[4;5;8];[5;2;2;3;2;8];[5;2;2;3;2;8;5];[5;2;2;6;2;5];[5;2;2;6;6];[5;2;2;6;8];[5;2;2;6;8;5];[5;2;2;8];[5;2;2;8;5];[5;2;4;2;8];[5;2;4;2;8;5];[5;2;5];[5;2;5;2;5];[5;2;5;6];[5;2;7;2;5];[5;2;7;6];[5;2;7;8];[5;2;7;8;5];[5;2;8];[5;2;8;5];[5;5;2;5];[5;5;6];[5;5;8];[5;5;8;5];[5;6];[5;8];[5;8;5];[6;2;5];[6;2;8];[6;2;8;5];[6;6];[6;8];[6;8;5];[7;2;5];[7;6];[7;8];[7;8;5];[8;2;2;8];[8;2;2;8;5];[8;2;5];[8;5;2;5];[8;5;6];[8;5;8];[8;5;8;5];[8;6];[8;8];[8;8;5];[9;2;5];[9;6];[9;8];[9;8;5];[10;6];[10;8]]%nat.
Definition tab : trie := Eval vm_compute in fold_left (fun t w => match mkprof 200 w 0 0 0 [] [] [] with Some p => tput w p t | None => t end) words (TN None []).
Definition init : (cn * mst) + bool :=
  match mkhead false [10]%nat zero with Some h => inl (c0', St h [] (of_int 7) None 0) | None => inr false end.
Definition check (fuel : BinNums.N) : bool := match N_iter_until (tick2 (tget tab)) init fuel with inr b => b | inl _ => false end.
End Mach.

(** * Its numbers *)
Module Num.
Import List Arith ZArith Znumtheory Lia Bool PrimInt63 Uint63 Sint63. Import ListNotations.
Import Mach.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Local Open Scope Z_scope.
Notation sz := Sint63.to_Z.
Notation "2^30" := 1073741824. Notation "2^29" := 536870912. Notation "2^31" := 2147483648.
Notation "2^62" := 4611686018427387904.

Lemma sb x : - 2^62 <= sz x < 2^62.
Proof. pose proof (Sint63.to_Z_bounded x) as H. change (sz min_int) with (-2^62) in H. change (sz max_int) with (2^62 - 1) in H. lia. Qed.
Lemma cm x : - 2^62 <= x < 2^62 -> Sint63.cmod x wB = x.
Proof. intros H. apply Sint63.cmod_small. change (wB / 2) with 2^62. exact H. Qed.
Lemma s_add x y : - 2^62 <= sz x + sz y < 2^62 -> sz (x + y)%sint63 = sz x + sz y.
Proof. intros H. rewrite Sint63.add_spec. apply cm, H. Qed.
Lemma s_sub x y : - 2^62 <= sz x - sz y < 2^62 -> sz (x - y)%sint63 = sz x - sz y.
Proof. intros H. rewrite Sint63.sub_spec. apply cm, H. Qed.
Lemma s_mul x y : - 2^62 <= sz x * sz y < 2^62 -> sz (x * y)%sint63 = sz x * sz y.
Proof. intros H. rewrite Sint63.mul_spec. apply cm, H. Qed.
Lemma eq_c x y : (x =? y)%sint63 = Z.eqb (sz x) (sz y).
Proof.
  destruct (Z.eqb_spec (sz x) (sz y)) as [E|E].
  - apply Sint63.to_Z_inj in E. subst. apply Uint63.eqb_refl.
  - destruct (x =? y)%sint63 eqn:F; [|reflexivity]. apply Uint63.eqb_correct in F. congruence.
Qed.
Lemma lt_c x y : (x <? y)%sint63 = Z.ltb (sz x) (sz y).
Proof. apply eq_true_iff_eq. rewrite Sint63.ltb_spec, Z.ltb_lt. tauto. Qed.
Lemma le_c x y : (x <=? y)%sint63 = Z.leb (sz x) (sz y).
Proof. apply eq_true_iff_eq. rewrite Sint63.leb_spec, Z.leb_le. tauto. Qed.
Ltac cb := rewrite ?eq_c, ?lt_c, ?le_c in *.
Ltac pz := repeat match goal with
  | |- context[Z.eqb ?a ?b] => destruct (Z.eqb_spec a b)
  | |- context[Z.ltb ?a ?b] => destruct (Z.ltb_spec a b)
  | |- context[Z.leb ?a ?b] => destruct (Z.leb_spec a b)
  | H : context[Z.eqb ?a ?b] |- _ => destruct (Z.eqb_spec a b)
  | H : context[Z.ltb ?a ?b] |- _ => destruct (Z.ltb_spec a b)
  | H : context[Z.leb ?a ?b] |- _ => destruct (Z.leb_spec a b) end.

Lemma phi_s x : Uint63.to_Z x = sz x mod wB.
Proof. symmetry. apply Sint63.to_Z_mod_Uint63to_Z. Qed.
Lemma s_small x : 0 <= Uint63.to_Z x < 2^62 -> sz x = Uint63.to_Z x.
Proof. intros H. rewrite Sint63.to_Z_cmodwB. apply cm. lia. Qed.
Lemma s_land x k : 0 <= k < 62 -> forall m, Uint63.to_Z m = Z.ones k -> sz (x land m)%sint63 = sz x mod 2 ^ k.
Proof.
  intros Hk m Hm.
  assert (Uint63.to_Z (x land m)%sint63 = sz x mod 2 ^ k) as E.
  { change (x land m)%sint63 with (Uint63.land x m). rewrite Uint63.land_spec', Hm, Z.land_ones by lia. rewrite phi_s.
    symmetry. apply Zmod_div_mod; [apply Z.pow_pos_nonneg; lia|reflexivity|].
    exists (2 ^ (63 - k)). change wB with (2 ^ 63). rewrite <- Z.pow_add_r by lia. f_equal. lia. }
  rewrite <- E. apply s_small. rewrite E.
  pose proof (Z.mod_pos_bound (sz x) (2 ^ k) ltac:(apply Z.pow_pos_nonneg; lia)).
  assert (2 ^ k <= 2 ^ 62) by (apply Z.pow_le_mono_r; lia). change (2 ^ 62) with 2^62 in *. lia.
Qed.

(* ---- digits ---- *)
Definition Bp (p : Z) := 2 ^ (30 * p).
Lemma Bp_pos p : 0 <= p -> 1 <= Bp p.
Proof. intros H. unfold Bp. pose proof (Z.pow_pos_nonneg 2 (30 * p) ltac:(lia) ltac:(lia)). lia. Qed.
Lemma Bp_S p : 0 <= p -> Bp (p + 1) = 2^30 * Bp p.
Proof. intros H. unfold Bp. replace (30 * (p + 1)) with (30 + 30 * p) by ring. rewrite Z.pow_add_r by lia. reflexivity. Qed.
Lemma Bp_add p q : 0 <= p -> 0 <= q -> Bp (p + q) = Bp p * Bp q.
Proof. intros. unfold Bp. rewrite <- Z.pow_add_r by lia. f_equal. ring. Qed.
Lemma Bp_mono p q : 0 <= p < q -> 2^30 * Bp p <= Bp q.
Proof. intros H. rewrite <- Bp_S by lia. unfold Bp. apply Z.pow_le_mono_r; lia. Qed.
Lemma Bp_0 : Bp 0 = 1. Proof. reflexivity. Qed.

Fixpoint dv (t : dig) : Z := match t with E => 0 | D p c r => sz c * Bp (sz p) + dv r end.
Fixpoint dw (hi : Z) (t : dig) : Prop := match t with E => True | D p c r =>
  0 <= sz p < hi /\ -2^29 <= sz c < 2^29 /\ sz c <> 0 /\ dw (sz p) r end.
Fixpoint dk (hi : Z) (t : dig) : Prop := match t with E => True | D p c r =>
  0 <= sz p < hi /\ -2^29 <= sz c <= 2^29 /\ dk (sz p) r end.
Lemma dw_dk t : forall hi, dw hi t -> dk hi t.
Proof. induction t as [|p c r IH]; intros hi H; cbn in *; [exact I|]. destruct H as [H1 [H2 [H3 H4]]]. repeat split; try lia. auto. Qed.
Lemma dw_le t hi hi' : dw hi t -> hi <= hi' -> dw hi' t.
Proof. destruct t; cbn; [auto|]. intros [? [? [? ?]]] ?. repeat split; try lia. assumption. Qed.
Lemma dk_le t hi hi' : dk hi t -> hi <= hi' -> dk hi' t.
Proof. destruct t; cbn; [auto|]. intros [? [? ?]] ?. repeat split; try lia. assumption. Qed.

Lemma out_spec p x r : - 2305843009213693952 <= sz x <= 2305843009213693952 -> 0 <= sz p <= 34359738368 ->
  exists cp c r' l, out p x r = K cp c r' /\ sz cp = sz p + 1 /\ sz x = sz c * 2^30 + l /\ -2^29 <= l < 2^29 /\
    dv r' = l * Bp (sz p) + dv r /\ (dw (sz p) r -> dw (sz p + 1) r').
Proof.
  intros Hx Hp. unfold out.
  assert (sz (x + H)%sint63 = sz x + 2^29) as E1 by (rewrite s_add; change (sz H) with 2^29; lia).
  assert (sz ((x + H) land M)%sint63 = (sz x + 2^29) mod 2^30) as E2.
  { rewrite (s_land _ 30) by (try lia; reflexivity). rewrite E1. reflexivity. }
  pose proof (Z.mod_pos_bound (sz x + 2^29) 2^30 ltac:(lia)) as B1.
  pose proof (Z.div_mod (sz x + 2^29) 2^30 ltac:(lia)) as DM.
  set (l := ((x + H) land M - H)%sint63).
  assert (sz l = (sz x + 2^29) mod 2^30 - 2^29) as E3 by (unfold l; rewrite s_sub; change (sz H) with 2^29; lia).
  assert (sz (x - l)%sint63 = sz x - sz l) as E4 by (apply s_sub; lia).
  assert (sz (asr (x - l) 30) = (sz x + 2^29) / 2^30) as E5.
  { rewrite Sint63.asr_spec, E4. change (2 ^ sz 30) with 2^30.
    replace (sz x - sz l) with ((sz x + 2^29) / 2^30 * 2^30) by lia. apply Z.div_mul. lia. }
  eexists _, _, _, (sz l). split; [reflexivity|].
  split; [rewrite s_add; change (sz 1) with 1; lia|].
  split; [lia|]. split; [lia|]. cb. change (sz 0) with 0.
  destruct (Z.eqb_spec (sz l) 0) as [E|E].
  - split; [rewrite E; ring|]. intros W. eapply dw_le; [exact W|lia].
  - split; [reflexivity|]. intros W. clearbody l. cbn [dw]. repeat split; try lia. exact W.
Qed.
Local Opaque out.

Definition bnd (n : nat) : Z := match n with O | 1%nat => 0 | 2%nat => 1 | 3%nat => 131072 | _ => 70368744177664 end.
Definition cgood (P : Z) (s : car) (v : Z) : Prop := let '(K cp c r) := s in
  0 <= sz cp <= P /\ Z.abs (sz c) <= 70368744177664 /\ dw (sz cp) r /\ sz c * Bp (sz cp) + dv r = v.

Lemma bnd_le n : bnd n <= 70368744177664. Proof. destruct n as [|[|[|[|n]]]]; cbn; lia. Qed.
Lemma flush_spec n : forall cp c p r v, 0 <= sz p <= 17179869184 -> cgood (sz p) (K cp c r) v -> Z.abs (sz c) <= bnd n ->
  exists cp' c' r', flush n cp c p r = K cp' c' r' /\ cgood (sz p) (K cp' c' r') v /\ (sz c' = 0 \/ sz cp' = sz p).
Proof.
  induction n as [|n IH]; intros cp c p r v Hp Hg Hb; cbn [flush].
  - exists cp, c, r. split; [reflexivity|]. split; [exact Hg|]. cbn in Hb. lia.
  - cb. change (sz 0) with 0. destruct (Z.eqb_spec (sz cp) (sz p)) as [E|E]; [exists cp, c, r; split; [reflexivity|]; split; [exact Hg|lia]|].
    destruct (Z.eqb_spec (sz c) 0) as [F|F]; [exists cp, c, r; split; [reflexivity|]; split; [exact Hg|lia]|].
    destruct Hg as [G1 [G2 [G3 G4]]].
    destruct (out_spec cp c r) as [cp1 [c1 [r1 [l [O1 [O2 [O3 [O4 [O5 O6]]]]]]]]]; [lia|lia|].
    rewrite O1.
    assert (Z.abs (sz c1) <= bnd n) as Hn by (destruct n as [|[|[|[|n]]]]; cbn in *; lia).
    apply IH; [exact Hp| |exact Hn].
    pose proof (bnd_le n). unfold cgood. repeat split; try lia.
    + rewrite O2. apply O6, G3.
    + rewrite O2, Bp_S, O5 by lia. rewrite <- G4, O3. ring.
Qed.

Lemma fin_spec p x s v : 0 <= sz p <= 17179869184 -> Z.abs (sz x) <= 1152921506754330624 -> cgood (sz p) s v ->
  cgood (sz p + 1) (fin p x s) (sz x * Bp (sz p) + v) /\ (let '(K cp _ _) := fin p x s in sz cp = sz p + 1).
Proof.
  intros Hp Hx Hg. unfold fin. destruct s as [cp c r]. pose proof Hg as [G1 [G2 [G3 G4]]].
  assert (forall y r0 v0, Z.abs (sz y) <= 1153000000000000000 -> dw (sz p) r0 -> dv r0 = v0 ->
    cgood (sz p + 1) (out p y r0) (sz y * Bp (sz p) + v0) /\ (let '(K cp _ _) := out p y r0 in sz cp = sz p + 1)) as Ho.
  { intros y r1 v0 Hy Hw Hv. destruct (out_spec p y r1) as [cp1 [c1 [r2 [l [O1 [O2 [O3 [O4 [O5 O6]]]]]]]]]; [lia|lia|].
    rewrite O1. unfold cgood. repeat split; try lia.
    - rewrite O2. apply O6, Hw.
    - rewrite O2, Bp_S, O5, O3 by lia. rewrite Hv. ring. }
  cb. change (sz 0) with 0. destruct (Z.eqb_spec (sz c) 0) as [F|F].
  - rewrite F in G4. apply Ho; [lia| |lia]. eapply dw_le; [exact G3|lia].
  - destruct (Z.eqb_spec (sz cp) (sz p)) as [E|E].
    + assert (sz (x + c)%sint63 = sz x + sz c) as Es by (apply s_add; lia).
      replace (sz x * Bp (sz p) + v) with (sz (x + c)%sint63 * Bp (sz p) + dv r) by (rewrite Es, <- G4, E; ring).
      apply Ho; [lia| |reflexivity]. rewrite <- E. exact G3.
    + destruct (flush_spec 4 cp c p r v Hp Hg ltac:(cbn; lia)) as [cp' [c' [r' [F1 [[F2 [F3 [F4 F5]]] F6]]]]].
      rewrite F1.
      assert (sz (x + c')%sint63 = sz x + sz c') as Es by (apply s_add; lia).
      replace (sz x * Bp (sz p) + v) with (sz (x + c')%sint63 * Bp (sz p) + dv r').
      * apply Ho; [lia| |reflexivity]. eapply dw_le; [exact F4|lia].
      * rewrite Es, <- F5. destruct F6 as [F6|F6]; rewrite F6; ring.
Qed.

Lemma close_spec n : forall cp c r v P, cgood P (K cp c r) v -> P + Z.of_nat n <= 17179869194 -> Z.abs (sz c) <= bnd n ->
  exists h, 0 <= h <= P + Z.of_nat n /\ dw h (close n cp c r) /\ dv (close n cp c r) = v.
Proof.
  induction n as [|n IH]; intros cp c r v P [G1 [G2 [G3 G4]]] HP Hb; cbn [close].
  - exists (sz cp). cbn in Hb. assert (sz c = 0) as E by lia. rewrite E in G4. split; [lia|]. split; [exact G3|lia].
  - cb. change (sz 0) with 0. destruct (Z.eqb_spec (sz c) 0) as [F|F].
    + exists (sz cp). rewrite F in G4. split; [lia|]. split; [exact G3|lia].
    + destruct (out_spec cp c r) as [cp1 [c1 [r1 [l [O1 [O2 [O3 [O4 [O5 O6]]]]]]]]]; [lia|lia|].
      rewrite O1. destruct (IH cp1 c1 r1 v (P + 1)) as [h Hh]; [|lia|destruct n as [|[|[|[|n]]]]; cbn in *; lia|exists h; split; [lia|apply Hh]].
      unfold cgood. repeat split; try lia.
      * rewrite O2. apply O6, G3.
      * rewrite O2, Bp_S, O5 by lia. rewrite <- G4, O3. ring.
Qed.

Section Lin.
Variables m q k : int.
Hypothesis Hm : Z.abs (sz m) <= 2^31.
Hypothesis Hq : 0 <= sz q < 2^31.
Hypothesis Hk : Z.abs (sz k) <= 70368744177664.

Lemma lin_spec a : forall b P, 0 <= P <= 17179869184 -> dk (P - sz q) a -> dk P b -> dk 8589934592 a -> dk 8589934592 b -> P <= 17179869184 ->
  cgood P (lin m q k a b) (sz m * Bp (sz q) * dv a + dv b + sz k).
Proof.
  induction a as [|p1 x a' IHa]; intros b.
  - induction b as [|p y b' IHb]; intros P HP Ha Hb Ha' Hb' HP'.
    + unfold cgood. cbn [lin dv dw]. change (sz 0) with 0. rewrite Bp_0. repeat split; lia.
    + cbn [lin]. cbn [dk] in Hb, Hb'. destruct Hb as [H1 [H2 H3]].
      assert (cgood (sz p) (lin m q k E b') (sz m * Bp (sz q) * dv E + dv b' + sz k)) as G.
      { apply IHb; try lia; try exact I; [exact H3|]. eapply dk_le; [exact H3|lia]. }
      destruct (fin_spec p y _ _ ltac:(lia) ltac:(lia) G) as [F1 F2].
      cbn [lin] in F1, F2. destruct (fin p y _) as [cp c r]. unfold cgood in *. cbn [dv]. repeat split; try lia; try apply F1.
      destruct F1 as [_ [_ [_ F1]]]. rewrite F1. cbn [dv]. ring.
  - induction b as [|p2 y b' IHb]; intros P HP Ha Hb Ha' Hb' HP'.
    + cbn [dk] in Ha, Ha'. destruct Ha as [H1 [H2 H3]].
      assert (sz (p1 + q)%sint63 = sz p1 + sz q) as Ep by (apply s_add; lia).
      assert (sz (m * x)%sint63 = sz m * sz x) as Ex by (apply s_mul; nia).
      cbn [lin].
      assert (cgood (sz (p1 + q)%sint63) (lin m q k a' E) (sz m * Bp (sz q) * dv a' + dv E + sz k)) as G.
      { apply IHa; try lia; try exact I; rewrite ?Ep; try lia; [replace (sz p1 + sz q - sz q) with (sz p1) by ring; exact H3|]. eapply dk_le; [exact H3|lia]. }
      destruct (fin_spec (p1 + q)%sint63 (m * x)%sint63 _ _ ltac:(lia) ltac:(nia) G) as [F1 F2].
      destruct (fin _ _ _) as [cp c r]. unfold cgood in *. repeat split; try lia; try apply F1.
      destruct F1 as [_ [_ [_ F1]]]. rewrite F1. cbn [dv]. rewrite Ex, Ep, Bp_add by lia. ring.
    + cbn [dk] in Ha, Hb, Ha', Hb'. destruct Ha as [H1 [H2 H3]]. destruct Hb as [K1 [K2 K3]].
      assert (sz (p1 + q)%sint63 = sz p1 + sz q) as Ep by (apply s_add; lia).
      assert (Z.abs (sz m * sz x) <= 1152921504606846976) as Bx by nia.
      assert (sz (m * x)%sint63 = sz m * sz x) as Ex by (apply s_mul; nia).
      cbn [lin]. cb. rewrite Ep.
      destruct (Z.eqb_spec (sz p1 + sz q) (sz p2)) as [E|E]; [|destruct (Z.ltb_spec (sz p2) (sz p1 + sz q)) as [L|L]].
      * assert (sz (m * x + y)%sint63 = sz m * sz x + sz y) as Exy by (rewrite s_add; rewrite Ex; lia).
        assert (cgood (sz (p1 + q)%sint63) (lin m q k a' b') (sz m * Bp (sz q) * dv a' + dv b' + sz k)) as G.
        { apply IHa; rewrite ?Ep; try lia; [replace (sz p1 + sz q - sz q) with (sz p1) by ring; exact H3|rewrite E; exact K3| |]; eapply dk_le; [exact H3|lia|exact K3|lia]. }
        destruct (fin_spec (p1 + q)%sint63 (m * x + y)%sint63 _ _ ltac:(lia) ltac:(lia) G) as [F1 F2].
        destruct (fin _ _ _) as [cp c r]. unfold cgood in *. repeat split; try lia; try apply F1.
        destruct F1 as [_ [_ [_ F1]]]. rewrite F1. cbn [dv]. rewrite Exy, <- E, Ep, Bp_add by lia. ring.
      * assert (cgood (sz (p1 + q)%sint63) (lin m q k a' (D p2 y b')) (sz m * Bp (sz q) * dv a' + dv (D p2 y b') + sz k)) as G.
        { apply IHa; rewrite ?Ep; try lia; [replace (sz p1 + sz q - sz q) with (sz p1) by ring; exact H3| | |].
          - cbn [dk]. repeat split; try lia. exact K3.
          - eapply dk_le; [exact H3|lia].
          - cbn [dk]. repeat split; try lia. exact K3. }
        destruct (fin_spec (p1 + q)%sint63 (m * x)%sint63 _ _ ltac:(lia) ltac:(lia) G) as [F1 F2].
        destruct (fin _ _ _) as [cp c r]. unfold cgood in *. repeat split; try lia; try apply F1.
        destruct F1 as [_ [_ [_ F1]]]. rewrite F1. cbn [dv]. rewrite Ex, Ep, Bp_add by lia. ring.
      * assert (cgood (sz p2) (lin m q k (D p1 x a') b') (sz m * Bp (sz q) * dv (D p1 x a') + dv b' + sz k)) as G.
        { apply IHb; try lia; try (cbn [dk]; repeat split; try lia; exact H3); [exact K3|]. eapply dk_le; [exact K3|lia]. }
        destruct (fin_spec p2 y _ _ ltac:(lia) ltac:(lia) G) as [F1 F2].
        cbn [lin] in F1, F2. destruct (fin p2 y _) as [cp c r]. unfold cgood in *. repeat split; try lia; try apply F1.
        destruct F1 as [_ [_ [_ F1]]]. rewrite F1. cbn [dv]. ring.
Qed.
End Lin.


Lemma linc_spec m q k a b P : Z.abs (sz m) <= 2^31 -> 0 <= sz q < 2^31 -> Z.abs (sz k) <= 70368744177664 ->
  0 <= P <= 17179869184 -> dk (P - sz q) a -> dk P b -> dk 8589934592 a -> dk 8589934592 b ->
  exists h, 0 <= h <= P + 4 /\ dw h (linc m q k a b) /\ dv (linc m q k a b) = sz m * Bp (sz q) * dv a + dv b + sz k.
Proof.
  intros Hm Hq Hk HP H1 H2 H3 H4. unfold linc.
  pose proof (lin_spec m q k Hm Hq Hk a b P ltac:(lia) H1 H2 H3 H4 ltac:(lia)) as G.
  destruct (lin m q k a b) as [cp c r]. pose proof G as [G1 [G2 _]].
  apply (close_spec 4 cp c r _ P G); cbn; lia.
Qed.

Lemma pw3_spec d : 0 <= sz d <= 3 -> sz (pw3 d) = 3 ^ sz d.
Proof.
  intros H. unfold pw3. cb. change (sz 0) with 0. change (sz 1) with 1. change (sz 2) with 2.
  assert (sz d = 0 \/ sz d = 1 \/ sz d = 2 \/ sz d = 3) as [E|[E|[E|E]]] by lia; rewrite E; reflexivity.
Qed.

Definition cv (a : cn) (v : Z) : Prop := match a with NX => True | N d t => 0 <= sz d <= 2 /\ dw 2^31 t /\ dv t = v * 3 ^ sz d end.

Lemma okn_spec d t h v : 0 <= sz d -> dw h t -> dv t = v * 3 ^ sz d -> cv (okn d t) v.
Proof.
  intros Hd Hw Hv. unfold okn. cb. change (sz 0) with 0. change (sz 2) with 2.
  destruct (Z.leb_spec 0 (sz d)); [|exact I]. destruct (Z.leb_spec (sz d) 2); [|exact I].
  destruct t as [|p c r]; [cbn [cv dw]; split; [lia|split; [exact I|exact Hv]]|].
  cb. change (sz 2147483648) with 2^31. destruct (Z.ltb_spec (sz p) 2^31); [|exact I].
  cbn [cv]. split; [lia|]. split; [|exact Hv]. cbn [dw] in Hw |- *. repeat split; try lia; apply Hw.
Qed.

Lemma tdiv_spec l : forall r p h t, dw h l -> h <= 8589934592 -> Z.abs (sz r) <= 1 -> (sz r = 0 \/ (sz p = h /\ 0 <= h)) ->
  tdiv r p l = Some t -> dk h t /\ 3 * dv t = sz r * Bp (sz p) + dv l.
Proof.
  induction l as [|q c tl IH]; intros r p h t Hw Hh Hr Hp Ht; cbn [tdiv] in Ht.
  - cb. change (sz 0) with 0 in Ht. destruct (Z.eqb_spec (sz r) 0) as [E|E]; [|discriminate Ht]. injection Ht as <-. cbn. rewrite E. split; [exact I|ring].
  - destruct Hw as [W1 [W2 [W3 W4]]].
    match type of Ht with (if ?g then _ else _) = _ => destruct g eqn:Eg end; [|discriminate Ht].
    set (v := if (r =? 0)%sint63 then c else (r * B + c)%sint63) in *.
    assert (sz v = sz r * 2^30 + sz c /\ sz r * Bp (sz p) = sz r * 2^30 * Bp (sz q)) as [Ev Eb].
    { unfold v. cb. change (sz 0) with 0 in *. destruct (Z.eqb_spec (sz r) 0) as [E|E].
      - rewrite E. split; ring.
      - cbn [orb] in Eg. apply Z.eqb_eq in Eg. destruct Hp as [Hp|[Hp1 Hp2]]; [lia|].
        rewrite s_sub in Eg by (change (sz 1) with 1; lia). change (sz 1) with 1 in Eg. split.
        + rewrite s_add; rewrite s_mul; change (sz B) with 2^30; lia.
        + replace (sz p) with (sz q + 1) by lia. rewrite Bp_S by lia. ring. }
    clearbody v.
    assert (sz (Sint63.rem v 3) = Z.rem (sz v) 3) as Er by (rewrite Sint63.mod_spec; reflexivity).
    pose proof (Z.quot_rem (sz v) 3 ltac:(lia)) as QR.
    assert (Z.abs (Z.rem (sz v) 3) < 3) as Rb by (pose proof (Z.rem_bound_abs (sz v) 3 ltac:(lia)); lia).
    set (m := if (Sint63.rem v 3 =? 2)%sint63 then (-1)%sint63 else if (Sint63.rem v 3 =? -2)%sint63 then 1%sint63 else Sint63.rem v 3) in *.
    assert (Z.abs (sz m) <= 1 /\ exists u, sz v - sz m = 3 * u) as [Bm [u Eu]].
    { unfold m. cb. change (sz 2) with 2. change (sz (-2)) with (-2). rewrite Er.
      destruct (Z.eqb_spec (Z.rem (sz v) 3) 2) as [E|E]; [change (sz (-1)) with (-1); split; [lia|]; exists (Z.quot (sz v) 3 + 1); lia|].
      destruct (Z.eqb_spec (Z.rem (sz v) 3) (-2)) as [F|F]; [change (sz 1) with 1; split; [lia|]; exists (Z.quot (sz v) 3 - 1); lia|].
      rewrite Er. split; [lia|]. exists (Z.quot (sz v) 3). lia. }
    clearbody m.
    assert (sz (v - m)%sint63 = 3 * u) as E1 by (rewrite s_sub; lia).
    assert (sz (Sint63.div (v - m) 3) = u) as E2.
    { rewrite Sint63.div_spec; [|right; change (sz 3) with 3; lia]. rewrite E1. change (sz 3) with 3. rewrite Z.mul_comm. apply Z.quot_mul. lia. }
    set (e := Sint63.div (v - m) 3) in *. clearbody e.
    destruct (tdiv m q tl) as [t'|] eqn:Et; [|discriminate Ht].
    apply (IH m q (sz q)) in Et as [T1 T2]; [|exact W4|lia|lia|right; lia].
    injection Ht as <-. cb. change (sz 0) with 0. cbn [dv].
    destruct (Z.eqb_spec (sz e) 0) as [F|F].
    + split; [eapply dk_le; [exact T1|lia]|]. rewrite T2, Eb. assert (sz r * 2^30 + sz c = sz m) as Q by lia. rewrite <- Q. ring.
    + cbn [dk dv]. split; [repeat split; try lia; exact T1|]. rewrite Z.mul_add_distr_l, T2, Eb.
      assert (sz r * 2^30 + sz c = 3 * sz e + sz m) as Q by lia.
      transitivity ((3 * sz e + sz m) * Bp (sz q) + dv tl); [ring|]. rewrite <- Q. ring.
Qed.

Lemma reduce_spec n : forall d t h v, 0 <= sz d <= 3 -> dw h t -> 0 <= h <= 8589934000 + 10 * Z.of_nat (4 - n) -> (n <= 4)%nat ->
  dv t = v * 3 ^ sz d -> cv (reduce n d t) v.
Proof.
  induction n as [|n IH]; intros d t h v Hd Hw Hh Hn Hv; cbn [reduce]; [eapply okn_spec; [lia|exact Hw|exact Hv]|].
  cb. change (sz 0) with 0. destruct (Z.eqb_spec (sz d) 0) as [Q|Q].
  - eapply okn_spec; [change (sz 0) with 0; lia|exact Hw|]. rewrite Q in Hv. exact Hv.
  - destruct (tdiv 0 0 t) as [t'|] eqn:Et; [|eapply okn_spec; [lia|exact Hw|exact Hv]].
    apply (tdiv_spec _ _ _ h) in Et as [T1 T2]; [|exact Hw|lia|change (sz 0) with 0; lia|left; reflexivity].
    change (sz 0) with 0 in T2.
    destruct (linc_spec 1 0 0 t' E h) as [h' [L1 [L2 L3]]]; change (sz 1) with 1 in *; change (sz 0) with 0 in *;
      try lia; try exact I; try (eapply dk_le; [exact T1|lia]).
    rewrite Bp_0 in L3. cbn [dv] in L3.
    assert (sz (d - 1)%sint63 = sz d - 1) as Ed by (apply s_sub; change (sz 1) with 1; lia).
    apply (IH _ _ h'); [lia|exact L2|lia|lia|].
    rewrite L3, Ed. replace (sz d) with (Z.succ (sz d - 1)) in Hv by lia. rewrite Z.pow_succ_r in Hv by lia. nia.
Qed.

Theorem clc_spec m q a b k x y : cv a x -> cv b y -> cv (clc m q a b k) (sz m * Bp (sz q) * x + y + sz k).
Proof.
  destruct a as [da ta|]; [|intros; exact I]. destruct b as [db tb|]; [|intros; exact I].
  intros [A1 [A2 A3]] [B1 [B2 B3]]. unfold clc.
  destruct (grd m q k) eqn:G; [|exact I]. unfold grd in G. cb.
  change (sz (-2147483648)) with (-2^31) in G. change (sz 2147483648) with 2^31 in G. change (sz 0) with 0 in G.
  change (sz (-1099511627776)) with (-1099511627776) in G. change (sz 1099511627776) with 1099511627776 in G.
  destruct (Z.leb_spec (-2^31) (sz m)); [|discriminate G]. destruct (Z.leb_spec (sz m) 2^31); [|discriminate G].
  destruct (Z.leb_spec 0 (sz q)); [|discriminate G]. destruct (Z.ltb_spec (sz q) 2^31); [|discriminate G].
  destruct (Z.leb_spec (-1099511627776) (sz k)); [|discriminate G]. destruct (Z.leb_spec (sz k) 1099511627776); [|discriminate G]. clear G.
  apply dw_dk in A2 as A4. apply dw_dk in B2 as B4.
  assert (forall d, 0 <= sz d <= 2 -> 1 <= 3 ^ sz d <= 9 /\ sz (k * pw3 d)%sint63 = sz k * 3 ^ sz d) as Hp.
  { intros d Hd. assert (1 <= 3 ^ sz d <= 9) as R by (assert (sz d = 0 \/ sz d = 1 \/ sz d = 2) as [E|[E|E]] by lia; rewrite E; cbn; lia).
    split; [exact R|]. rewrite s_mul; rewrite pw3_spec by lia; [reflexivity|]. nia. }
  destruct (Hp da A1) as [Pa1 Pa2]. destruct (Hp db B1) as [Pb1 Pb2]. clear Hp.
  assert (forall t t' kk, dk 2147483700 t -> dk 2147483700 t' -> Z.abs (sz kk) <= 70368744177664 ->
    exists h, 0 <= h <= 8589933000 /\ dw h (linc m q kk t t') /\ dv (linc m q kk t t') = sz m * Bp (sz q) * dv t + dv t' + sz kk) as L.
  { intros t t' kk Ht Ht' Hkk.
    destruct (linc_spec m q kk t t' (2147483700 + sz q)) as [h [L1 [L2 L3]]]; try lia.
    - eapply dk_le; [exact Ht|lia].
    - eapply dk_le; [exact Ht'|lia].
    - eapply dk_le; [exact Ht|lia].
    - eapply dk_le; [exact Ht'|lia].
    - exists h. split; [lia|]. split; assumption. }
  assert (forall d d' t, 0 <= sz d -> sz d < sz d' <= 2 -> dw 2^31 t ->
    dk 2147483700 (linc (pw3 (d' - d)) 0 0 t E) /\ dv (linc (pw3 (d' - d)) 0 0 t E) = 3 ^ (sz d' - sz d) * dv t) as S.
  { intros d d' t Hd Hd' Ht. apply dw_dk in Ht as Hk.
    assert (sz (d' - d)%sint63 = sz d' - sz d) as Ed by (apply s_sub; lia).
    assert (1 <= 3 ^ (sz d' - sz d) <= 9) as R by (assert (sz d' - sz d = 1 \/ sz d' - sz d = 2) as [Q|Q] by lia; rewrite Q; cbn; lia).
    assert (sz (pw3 (d' - d)) = 3 ^ (sz d' - sz d)) as Ep by (rewrite pw3_spec; rewrite Ed; [reflexivity|lia]).
    destruct (linc_spec (pw3 (d' - d)) 0 0 t E 2^31) as [h [L1 [L2 L3]]]; try exact I; try (rewrite Ep; lia); try (change (sz 0) with 0; lia).
    - change (sz 0) with 0. eapply dk_le; [exact Hk|lia].
    - eapply dk_le; [exact Hk|lia].
    - split; [eapply dk_le; [apply dw_dk, L2|lia]|]. rewrite L3, Ep. change (sz 0) with 0. rewrite Bp_0. cbn [dv]. ring. }
  cb. change (sz 0) with 0.
  destruct (Z.eqb_spec (sz da) (sz db)) as [Q|Q].
  - assert (dv ta = x * 3 ^ sz db) as A3' by (rewrite A3, Q; reflexivity).
    destruct (Z.eqb_spec (sz da) 0) as [F|F].
    + destruct (L ta tb k) as [h [L1 [L2 L3]]]; [eapply dk_le; [exact A4|lia]|eapply dk_le; [exact B4|lia]|lia|].
      eapply okn_spec; [change (sz 0) with 0; lia|exact L2|]. rewrite L3, A3', B3, <- Q, F. change (sz 0) with 0. ring.
    + destruct (L ta tb (k * pw3 da)%sint63) as [h [L1 [L2 L3]]]; [eapply dk_le; [exact A4|lia]|eapply dk_le; [exact B4|lia]|rewrite Pa2; nia|].
      eapply (reduce_spec 4 da _ h); [lia|exact L2|cbn; lia|lia|]. rewrite L3, A3, B3, Pa2, <- Q. ring.
  - destruct (Z.ltb_spec (sz da) (sz db)) as [F|F].
    + destruct (S da db ta) as [S1 S2]; [lia|lia|exact A2|].
      destruct (L (linc (pw3 (db - da)) 0 0 ta E) tb (k * pw3 db)%sint63) as [h [L1 [L2 L3]]]; [exact S1|eapply dk_le; [exact B4|lia]|rewrite Pb2; nia|].
      eapply (reduce_spec 4 db _ h); [lia|exact L2|cbn; lia|lia|]. rewrite L3, S2, A3, B3, Pb2.
      replace (3 ^ (sz db - sz da) * (x * 3 ^ sz da)) with (x * (3 ^ (sz db - sz da) * 3 ^ sz da)) by ring.
      rewrite <- Z.pow_add_r by lia. replace (sz db - sz da + sz da) with (sz db) by ring. ring.
    + destruct (S db da tb) as [S1 S2]; [lia|lia|exact B2|].
      destruct (L ta (linc (pw3 (da - db)) 0 0 tb E) (k * pw3 da)%sint63) as [h [L1 [L2 L3]]]; [eapply dk_le; [exact A4|lia]|exact S1|rewrite Pa2; nia|].
      eapply (reduce_spec 4 da _ h); [lia|exact L2|cbn; lia|lia|]. rewrite L3, S2, A3, B3, Pa2.
      replace (3 ^ (sz da - sz db) * (y * 3 ^ sz db)) with (y * (3 ^ (sz da - sz db) * 3 ^ sz db)) by ring.
      rewrite <- Z.pow_add_r by lia. replace (sz da - sz db + sz db) with (sz da) by ring. ring.
Qed.


Ltac s0 := change (sz 0) with 0 in *; change (sz 1) with 1 in *; change (sz 2) with 2 in *; change (sz 3) with 3 in *; change (sz 9) with 9 in *.

Lemma ci_spec k : cv (ci k) (sz k).
Proof.
  pose proof (clc_spec 1 0 c0' c0' k 0 0) as H. s0. rewrite Bp_0 in H.
  replace (1 * 1 * 0 + 0 + sz k) with (sz k) in H by ring. apply H; (split; [s0; lia|split; [exact I|reflexivity]]).
Qed.
Lemma c0_spec : cv c0' 0.
Proof. split; [s0; lia|split; [exact I|reflexivity]]. Qed.

Lemma dw_bound t : forall h, dw h t -> 0 <= h -> - 2^29 * (Bp h - 1) <= 1073741823 * dv t <= 536870911 * (Bp h - 1).
Proof.
  induction t as [|p c r IH]; intros h Hw Hh; cbn [dv].
  - pose proof (Bp_pos h Hh). lia.
  - destruct Hw as [W1 [W2 [W3 W4]]]. specialize (IH _ W4 ltac:(lia)).
    pose proof (Bp_pos (sz p) ltac:(lia)) as P1. pose proof (Bp_mono (sz p) h ltac:(lia)) as P2.
    assert (sz c * Bp (sz p) <= 536870911 * Bp (sz p)) by (apply Z.mul_le_mono_nonneg_r; lia).
    assert (- 2^29 * Bp (sz p) <= sz c * Bp (sz p)) by (apply Z.mul_le_mono_nonneg_r; lia). lia.
Qed.
Lemma dw_sign h p c r : dw h (D p c r) -> (sz c < 0 -> dv (D p c r) < 0) /\ (0 <= sz c -> 1073741823 * dv (D p c r) >= 536870911 * Bp (sz p)).
Proof.
  intros [W1 [W2 [W3 W4]]]. pose proof (dw_bound _ _ W4 ltac:(lia)) as Hb. pose proof (Bp_pos (sz p) ltac:(lia)) as P1.
  cbn [dv]. split; intros Hc.
  - assert (sz c * Bp (sz p) <= (-1) * Bp (sz p)) by (apply Z.mul_le_mono_nonneg_r; lia). lia.
  - assert (1 * Bp (sz p) <= sz c * Bp (sz p)) by (apply Z.mul_le_mono_nonneg_r; lia). lia.
Qed.

Definition cmpP (o : option comparison) (x y : Z) : Prop :=
  match o with Some Eq => x = y | Some Lt => x < y | Some Gt => y < x | None => True end.

Lemma dcmp_spec a : forall b ha hb, dw ha a -> dw hb b -> cmpP (Some (dcmp a b)) (dv a) (dv b).
Proof.
  induction a as [|p x a IH]; intros b ha hb Ha Hb.
  - destruct b as [|q y b]; [reflexivity|]. cbn [dcmp]. cb. s0. pose proof (dw_sign _ _ _ _ Hb) as [S1 S2].
    pose proof Hb as [W1 _]. pose proof (Bp_pos (sz q) ltac:(lia)).
    destruct (Z.ltb_spec (sz y) 0); cbn [cmpP]; [apply S1; assumption|]. change (dv E) with 0. specialize (S2 ltac:(lia)). lia.
  - destruct b as [|q y b].
    + cbn [dcmp]. cb. s0. pose proof (dw_sign _ _ _ _ Ha) as [S1 S2]. pose proof Ha as [W1 _]. pose proof (Bp_pos (sz p) ltac:(lia)).
      destruct (Z.ltb_spec (sz x) 0); cbn [cmpP]; [apply S1; assumption|]. change (dv E) with 0. specialize (S2 ltac:(lia)). lia.
    + cbn [dcmp]. cb. s0. pose proof Ha as [A1 [A2 [A3 A4]]]. pose proof Hb as [B1 [B2 [B3 B4]]].
      pose proof (dw_bound _ _ A4 ltac:(lia)) as BA. pose proof (dw_bound _ _ B4 ltac:(lia)) as BB.
      pose proof (Bp_pos (sz p) ltac:(lia)) as Pp. pose proof (Bp_pos (sz q) ltac:(lia)) as Pq.
      destruct (Z.eqb_spec (sz p) (sz q)) as [Q|Q].
      * rewrite <- Q in *. destruct (Z.eqb_spec (sz x) (sz y)) as [R|R].
        { specialize (IH _ _ _ A4 B4). cbn [dv]. rewrite <- Q, <- R. destruct (dcmp a b); cbn [cmpP] in *; lia. }
        destruct (Z.ltb_spec (sz x) (sz y)); cbn [cmpP dv]; rewrite <- Q.
        -- assert ((sz x + 1) * Bp (sz p) <= sz y * Bp (sz p)) by (apply Z.mul_le_mono_nonneg_r; lia). lia.
        -- assert ((sz y + 1) * Bp (sz p) <= sz x * Bp (sz p)) by (apply Z.mul_le_mono_nonneg_r; lia). lia.
      * destruct (Z.ltb_spec (sz q) (sz p)) as [R|R].
        -- assert (dw (sz p) (D q y b)) as Hb' by (cbn [dw]; repeat split; try lia; exact B4).
           pose proof (dw_bound _ _ Hb' ltac:(lia)) as BB'.
           destruct (Z.ltb_spec (sz x) 0); cbn [cmpP]; change (dv (D p x a)) with (sz x * Bp (sz p) + dv a).
           ++ assert (sz x * Bp (sz p) <= (-1) * Bp (sz p)) by (apply Z.mul_le_mono_nonneg_r; lia). lia.
           ++ assert (1 * Bp (sz p) <= sz x * Bp (sz p)) by (apply Z.mul_le_mono_nonneg_r; lia). lia.
        -- assert (dw (sz q) (D p x a)) as Ha' by (cbn [dw]; repeat split; try lia; exact A4).
           pose proof (dw_bound _ _ Ha' ltac:(lia)) as BA'.
           destruct (Z.ltb_spec (sz y) 0); cbn [cmpP]; change (dv (D q y b)) with (sz y * Bp (sz q) + dv b).
           ++ assert (sz y * Bp (sz q) <= (-1) * Bp (sz q)) by (apply Z.mul_le_mono_nonneg_r; lia). lia.
           ++ assert (1 * Bp (sz q) <= sz y * Bp (sz q)) by (apply Z.mul_le_mono_nonneg_r; lia). lia.
Qed.

Lemma p3 d : 0 <= sz d <= 2 -> (sz d = 0 /\ 3 ^ sz d = 1) \/ (sz d = 1 /\ 3 ^ sz d = 3) \/ (sz d = 2 /\ 3 ^ sz d = 9).
Proof. intros H. assert (sz d = 0 \/ sz d = 1 \/ sz d = 2) as [Q|[Q|Q]] by lia; rewrite Q; cbn; lia. Qed.

Lemma csgn_spec a v : cv a v -> cmpP (csgn a) v 0.
Proof.
  destruct a as [d t|]; [|intros; exact I]. intros [H1 [H2 H3]]. destruct (p3 d H1) as [[_ Q]|[[_ Q]|[_ Q]]]; rewrite Q in H3;
  (destruct t as [|p c r]; [cbn [dv] in H3; cbn; lia|]; cbn [csgn]; cb; s0;
   pose proof (dw_sign _ _ _ _ H2) as [S1 S2]; pose proof H2 as [W1 _]; pose proof (Bp_pos (sz p) ltac:(lia));
   destruct (Z.ltb_spec (sz c) 0) as [K|K]; cbn [cmpP]; [specialize (S1 K)|specialize (S2 K)]; lia).
Qed.
Lemma ccmp_spec a b x y : cv a x -> cv b y -> cmpP (ccmp a b) x y.
Proof.
  intros Ha Hb. destruct a as [da ta|]; [|exact I]. destruct b as [db tb|]; [|exact I]. cbn [ccmp].
  destruct (da =? db)%sint63 eqn:Eq0.
  - cb. apply Z.eqb_eq in Eq0. destruct Ha as [A1 [A2 A3]]. destruct Hb as [B1 [B2 B3]].
    pose proof (dcmp_spec _ _ _ _ A2 B2) as G. rewrite A3, B3, <- Eq0 in G.
    destruct (p3 da A1) as [[_ Q]|[[_ Q]|[_ Q]]]; rewrite Q in G; destruct (dcmp ta tb); cbn [cmpP] in *; lia.
  - pose proof (csgn_spec _ _ (clc_spec (-1) 0 _ _ 0 _ _ Hb Ha)) as G. change (sz (-1)) with (-1) in G. s0. rewrite Bp_0 in G.
    destruct (csgn _) as [[| |]|]; cbn [cmpP] in *; lia.
Qed.
Lemma isz_spec a v : isz a = true -> cv a v -> v = 0.
Proof.
  destruct a as [d [|]|]; try discriminate. intros _ [H1 [_ H]]. cbn [dv] in H. destruct (p3 d H1) as [[_ Q]|[[_ Q]|[_ Q]]]; rewrite Q in H; lia.
Qed.
Lemma dw0 r : dw 0 r -> r = E.
Proof. destruct r; [reflexivity|]. intros [H _]. lia. Qed.
Lemma csmall_spec a v : cv a v -> match csmall a with Sm x => v = sz x | Big => 1000 < v | Bad => True end.
Proof.
  destruct a as [d t|]; [|intros; exact I]. intros [H1 [H2 H3]]. destruct t as [|p c r].
  { cbn [csmall]. s0. cbn [dv] in H3. destruct (p3 d H1) as [[_ Q]|[[_ Q]|[_ Q]]]; rewrite Q in H3; lia. }
  cbn [csmall]. cb. s0. destruct (Z.ltb_spec 1 (sz p)) as [L|L].
  - destruct (Z.ltb_spec (sz c) 0) as [K|K]; [exact I|]. pose proof (dw_sign _ _ _ _ H2) as [_ S2]. specialize (S2 K).
    assert (2^30 * 2^30 <= Bp (sz p)). { change (2^30 * 2^30) with (Bp 2). unfold Bp. apply Z.pow_le_mono_r; lia. }
    destruct (p3 d H1) as [[_ Q]|[[_ Q]|[_ Q]]]; rewrite Q in H3; lia.
  - destruct H2 as [W1 [W2 [W3 W4]]].
    set (w := if Z.eqb (sz p) 0 then c else match r with E => (c * B)%sint63 | D _ c' _ => (c * B + c')%sint63 end).
    assert (sz w = v * 3 ^ sz d) as Ew.
    { rewrite <- H3. unfold w. cbn [dv]. destruct (Z.eqb_spec (sz p) 0) as [Q|Q].
      - rewrite Q in *. apply dw0 in W4. subst r. rewrite Bp_0. cbn [dv]. ring.
      - assert (sz p = 1) as Q1 by lia. rewrite Q1 in *. change (Bp 1) with 2^30.
        assert (sz (c * B)%sint63 = sz c * 2^30) as Em by (rewrite s_mul; change (sz B) with 2^30; lia).
        destruct r as [|p' c' r']; [cbn [dv]; lia|]. destruct W4 as [V1 [V2 [V3 V4]]].
        assert (sz p' = 0) as Q2 by lia. rewrite Q2 in V4. apply dw0 in V4. subst r'. cbn [dv]. rewrite Q2, Bp_0, s_add; lia. }
    clearbody w. destruct (Z.eqb_spec (sz d) 0) as [Q|Q]; [rewrite Ew, Q; ring|].
    rewrite Sint63.div_spec by (right; rewrite pw3_spec by lia; destruct (p3 d H1) as [[_ R]|[[_ R]|[_ R]]]; rewrite R; lia).
    rewrite pw3_spec, Ew by lia. symmetry. apply Z.quot_mul. destruct (p3 d H1) as [[_ R]|[[_ R]|[_ R]]]; rewrite R; lia.
Qed.

(* ---- residues ---- *)
Lemma pmod_spec a m : 0 < sz m <= 4611686018427387 -> sz (pmod a m) = sz a mod sz m.
Proof.
  intros Hm. unfold pmod. cb. s0. rewrite Sint63.mod_spec.
  pose proof (Z.quot_rem (sz a) (sz m) ltac:(lia)) as QR. pose proof (Z.rem_bound_abs (sz a) (sz m) ltac:(lia)) as RB.
  destruct (Z.ltb_spec (Z.rem (sz a) (sz m)) 0) as [L|L].
  - rewrite s_add; rewrite Sint63.mod_spec; [|lia]. apply Z.mod_unique with (q := Z.quot (sz a) (sz m) - 1); lia.
  - rewrite Sint63.mod_spec. apply Z.mod_unique with (q := Z.quot (sz a) (sz m)); lia.
Qed.
Lemma Bp27 p : 0 <= p -> exists u, Bp p = 27 * u + (if Z.eqb (p mod 3) 0 then 1 else if Z.eqb (p mod 3) 1 then 19 else 10).
Proof.
  revert p. apply natlike_ind.
  - exists 0. reflexivity.
  - intros p Hp [u Hu]. rewrite <- Z.add_1_r, Bp_S by lia.
    pose proof (Z.mod_pos_bound p 3 ltac:(lia)) as Bd. pose proof (Z.div_mod p 3 ltac:(lia)) as DM.
    assert (p mod 3 = 0 \/ p mod 3 = 1 \/ p mod 3 = 2) as [Q|[Q|Q]] by lia; rewrite Q in Hu; cbv beta iota delta [Z.eqb Pos.eqb] in Hu.
    + replace ((p + 1) mod 3) with 1 by (apply Z.mod_unique with (q := p / 3); lia). exists (2^30 * u + 39768215). change (if Z.eqb 1 0 then 1 else if Z.eqb 1 1 then 19 else 10) with 19. rewrite Hu. ring.
    + replace ((p + 1) mod 3) with 2 by (apply Z.mod_unique with (q := p / 3); lia). exists (2^30 * u + 755596098). change (if Z.eqb 2 0 then 1 else if Z.eqb 2 1 then 19 else 10) with 10. rewrite Hu. ring.
    + replace ((p + 1) mod 3) with 0 by (apply Z.mod_unique with (q := p / 3 + 1); lia). exists (2^30 * u + 397682157). change (if Z.eqb 0 0 then 1 else if Z.eqb 0 1 then 19 else 10) with 1. rewrite Hu. ring.
Qed.
Lemma dsum_spec t : forall h s, dw h t -> 0 <= h <= 2^31 -> Z.abs (sz s) <= 2^29 * (2^31 - h) ->
  exists z, sz (dsum t s) = sz s + z /\ exists u, dv t = z + 3 * u.
Proof.
  induction t as [|p c r IH]; intros h s Hw Hh Hs; cbn [dsum dv].
  - exists 0. split; [ring|]. exists 0. ring.
  - destruct Hw as [W1 [W2 [W3 W4]]]. assert (sz (s + c)%sint63 = sz s + sz c) as Es by (apply s_add; lia).
    destruct (IH (sz p) (s + c)%sint63 W4 ltac:(lia) ltac:(rewrite Es; lia)) as [z [Z1 [u Z2]]].
    exists (sz c + z). split; [lia|]. destruct (Bp27 (sz p) ltac:(lia)) as [w Hw]. 
    destruct (Z.eqb (sz p mod 3) 0); [|destruct (Z.eqb (sz p mod 3) 1)]; rewrite Hw.
    + exists (u + 9 * w * sz c). rewrite Z2. ring.
    + exists (u + 9 * w * sz c + 6 * sz c). rewrite Z2. ring.
    + exists (u + 9 * w * sz c + 3 * sz c). rewrite Z2. ring.
Qed.
Lemma dsum27_spec t : forall h s, dw h t -> 0 <= h <= 2^31 -> Z.abs (sz s) <= 1024 * (2^31 - h) ->
  exists z, sz (dsum27 t s) = sz s + z /\ exists u, dv t = z + 27 * u.
Proof.
  induction t as [|p c r IH]; intros h s Hw Hh Hs; cbn [dsum27 dv].
  - exists 0. split; [ring|]. exists 0. ring.
  - destruct Hw as [W1 [W2 [W3 W4]]].
    assert (sz (Sint63.rem p 3) = sz p mod 3) as Ep by (rewrite Sint63.mod_spec; s0; apply Z.rem_mod_nonneg; lia).
    cb. s0. rewrite Ep.
    set (wt := if Z.eqb (sz p mod 3) 0 then 1%sint63 else if Z.eqb (sz p mod 3) 1 then 19%sint63 else 10%sint63).
    destruct (Bp27 (sz p) ltac:(lia)) as [w Hw].
    assert (Bp (sz p) = 27 * w + sz wt /\ 0 <= sz wt <= 19) as [Hw' Bw].
    { rewrite Hw. unfold wt. destruct (Z.eqb (sz p mod 3) 0); [|destruct (Z.eqb (sz p mod 3) 1)]; (split; [reflexivity|]);
      [change (sz 1) with 1|change (sz 19) with 19|change (sz 10) with 10]; lia. }
    clearbody wt.
    assert (sz (Sint63.rem c 27) = Z.rem (sz c) 27) as Ec by (rewrite Sint63.mod_spec; reflexivity).
    pose proof (Z.rem_bound_abs (sz c) 27 ltac:(lia)) as RB. pose proof (Z.quot_rem (sz c) 27 ltac:(lia)) as QR.
    assert (Z.abs (sz (Sint63.rem c 27) * sz wt) <= 1000) as Bm by (rewrite Ec; nia).
    assert (sz (Sint63.rem c 27 * wt)%sint63 = sz (Sint63.rem c 27) * sz wt) as Em by (apply s_mul; lia).
    assert (sz (s + Sint63.rem c 27 * wt)%sint63 = sz s + sz (Sint63.rem c 27) * sz wt) as Es by (rewrite s_add; rewrite Em; lia).
    destruct (IH (sz p) (s + Sint63.rem c 27 * wt)%sint63 W4 ltac:(lia) ltac:(rewrite Es; lia)) as [z [Z1 [u Z2]]].
    exists (sz (Sint63.rem c 27) * sz wt + z). split; [lia|].
    exists (u + w * sz c + Z.quot (sz c) 27 * sz wt). rewrite Z2, Hw', Ec.
    replace (sz c) with (27 * Z.quot (sz c) 27 + Z.rem (sz c) 27) at 1 by lia.
    transitivity (sz c * (27 * w) + (27 * Z.quot (sz c) 27 + Z.rem (sz c) 27) * sz wt + (z + 27 * u)); [rewrite <- QR; ring|ring].
Qed.
Lemma cmod3_spec a v : cv a v -> sz (cmod3 a) = 9 \/ sz (cmod3 a) = v mod 3.
Proof.
  destruct a as [d t|]; [|intros; left; reflexivity]. intros [H1 [H2 H3]]. cbn [cmod3]. cb. s0.
  destruct (Z.eqb_spec (sz d) 0) as [Q|Q].
  - right. destruct (dsum_spec t _ 0%sint63 H2 ltac:(lia) ltac:(s0; lia)) as [z [Z1 [u Z2]]]. s0.
    rewrite pmod_spec by (s0; lia). s0. rewrite Z1. rewrite Q in H3. change (3 ^ 0) with 1 in H3.
    replace v with (0 + z + u * 3) by lia. rewrite Z.mod_add by lia. reflexivity.
  - destruct (dsum27_spec t _ 0%sint63 H2 ltac:(lia) ltac:(s0; lia)) as [z [Z1 [u Z2]]]. s0.
    pose proof (pw3_spec d ltac:(lia)) as Pd.
    assert (sz (3 * pw3 d)%sint63 = 3 * 3 ^ sz d) as Pm by (rewrite s_mul; rewrite Pd; s0; [reflexivity|]; destruct (p3 d H1) as [[_ R]|[[_ R]|[_ R]]]; rewrite R; lia).
    assert (sz (pmod (dsum27 t 0) (3 * pw3 d)) = (v mod 3) * 3 ^ sz d) as Es.
    { rewrite pmod_spec by (rewrite Pm; destruct (p3 d H1) as [[_ R]|[[_ R]|[_ R]]]; rewrite R; lia). rewrite Pm, Z1.
      destruct (p3 d H1) as [[R _]|[[_ R]|[_ R]]]; [lia| |]; rewrite R in *.
      - replace (0 + z) with (v * 3 + (-3 * u) * (3 * 3)) by lia. rewrite Z.mod_add by lia. apply Z.mul_mod_distr_r; lia.
      - replace (0 + z) with (v * 9 + (- u) * (3 * 9)) by lia. rewrite Z.mod_add by lia. apply Z.mul_mod_distr_r; lia. }
    set (s := pmod _ _) in *. clearbody s. right.
    rewrite Sint63.mod_spec, Es, Pd. rewrite Z.rem_mul by (destruct (p3 d H1) as [[_ R]|[[_ R]|[_ R]]]; rewrite R; lia).
    cbn [Z.eqb]. rewrite Sint63.div_spec by (right; rewrite Pd; destruct (p3 d H1) as [[_ R]|[[_ R]|[_ R]]]; rewrite R; lia).
    rewrite Es, Pd. apply Z.quot_mul. destruct (p3 d H1) as [[_ R]|[[_ R]|[_ R]]]; rewrite R; lia.
Qed.
Lemma low_spec t : forall h, dw h t -> 0 <= h -> sz (low t) = dv t mod 4.
Proof.
  induction t as [|p c r IH]; intros h Hw Hh; [reflexivity|]. destruct Hw as [W1 [W2 [W3 W4]]].
  assert (sz p <> 0 -> exists u, Bp (sz p) = 4 * u) as Hu.
  { intros Hp. exists (268435456 * Bp (sz p - 1)). replace (sz p) with (sz p - 1 + 1) at 1 by ring. rewrite Bp_S by lia. ring. }
  destruct r as [|p' c' r'].
  - cbn [low dv]. cb. s0. destruct (Z.eqb_spec (sz p) 0) as [Q|Q].
    + rewrite (s_land _ 2) by (try lia; reflexivity). rewrite Q, Bp_0. f_equal. ring.
    + destruct (Hu Q) as [u ->]. replace (sz c * (4 * u) + 0) with ((sz c * u) * 4) by ring. rewrite Z.mod_mul by lia. reflexivity.
  - change (low (D p c (D p' c' r'))) with (low (D p' c' r')). rewrite (IH _ W4) by lia.
    pose proof W4 as [V1 _]. destruct (Hu ltac:(lia)) as [u Q]. change (dv (D p c (D p' c' r'))) with (sz c * Bp (sz p) + dv (D p' c' r')). rewrite Q.
    replace (sz c * (4 * u) + dv (D p' c' r')) with (dv (D p' c' r') + (sz c * u) * 4) by ring. rewrite Z.mod_add by lia. reflexivity.
Qed.
Lemma cmod4_spec a v : cv a v -> sz (cmod4 a) = 9 \/ sz (cmod4 a) = v mod 4.
Proof.
  destruct a as [d t|]; [|intros; left; reflexivity]. intros [H1 [H2 H3]]. right. cbn [cmod4]. cb. s0.
  pose proof (low_spec t _ H2 ltac:(lia)) as L. pose proof (Z.mod_pos_bound (dv t) 4 ltac:(lia)) as Bd. pose proof (Z.div_mod (dv t) 4 ltac:(lia)) as DM.
  destruct (p3 d H1) as [[R1 R2]|[[R1 R2]|[R1 R2]]]; rewrite R2 in H3; rewrite R1; cbn [Z.eqb Pos.eqb].
  - rewrite L, H3. f_equal. ring.
  - rewrite (s_land _ 2) by (try lia; reflexivity). change (2 ^ 2) with 4. rewrite s_mul by (s0; lia). s0. rewrite L, Z.mul_mod_idemp_r by lia.
    rewrite H3. replace (3 * (v * 3)) with (v + (2 * v) * 4) by ring. apply Z.mod_add. lia.
  - rewrite L, H3. replace (v * 9) with (v + (2 * v) * 4) by ring. apply Z.mod_add. lia.
Qed.
Lemma cmod2_spec a v : cv a v -> sz (cmod2 a) = 9 \/ sz (cmod2 a) = v mod 2.
Proof.
  intros H. unfold cmod2. cb. s0. destruct (cmod4_spec a v H) as [Q|Q]; rewrite Q; [left; reflexivity|].
  destruct (Z.eqb_spec (v mod 4) 9); [left; reflexivity|]. right.
  rewrite (s_land _ 1) by (try lia; reflexivity). rewrite Q. change (2 ^ 1) with 2. symmetry. apply Zmod_div_mod; [lia|lia|exists 2; ring].
Qed.
Lemma dec_spec t : forall t' h, dec t = Some t' -> dw h t -> dw (h - 1) t' /\ dv t = 2^30 * dv t'.
Proof.
  induction t as [|p c r IH]; intros t' h Ht Hw; cbn [dec] in Ht; [injection Ht as <-; split; [exact I|reflexivity]|].
  cb. s0. destruct (Z.eqb_spec (sz p) 0) as [Q|Q]; [discriminate Ht|]. destruct (dec r) as [r'|] eqn:Er; [|discriminate Ht]. injection Ht as <-.
  destruct Hw as [W1 [W2 [W3 W4]]]. destruct (IH _ _ eq_refl W4) as [I1 I2].
  assert (sz (p - 1)%sint63 = sz p - 1) as Ep by (pose proof (sb p); apply s_sub; s0; lia).
  cbn [dw dv]. rewrite Ep. split; [repeat split; try lia; exact I1|]. rewrite I2. replace (Bp (sz p)) with (2^30 * Bp (sz p - 1)) by (rewrite <- Bp_S by lia; f_equal; lia). ring.
Qed.
Lemma cdiv4_spec a b u : cdiv4 a = Some b -> cv a (4 * u) -> cv b u.
Proof.
  destruct a as [d t|]; [|discriminate]. cbn [cdiv4]. intros Hb [H1 [H2 H3]].
  destruct (dec _) as [t'|] eqn:Et; [|discriminate Hb]. injection Hb as <-.
  destruct (linc_spec 268435456 0 0 t E 2^31) as [h [L1 [L2 L3]]]; change (sz 268435456) with 268435456 in *; s0; try lia; try exact I;
    try (eapply dk_le; [apply dw_dk, H2|lia]).
  destruct (dec_spec _ _ _ Et L2) as [D1 D2]. rewrite D2, Bp_0, H3 in L3. cbn [dv] in L3.
  eapply okn_spec; [lia|exact D1|]. lia.
Qed.
Lemma cdiv3_spec a u : cv a (3 * u) -> cv (cdiv3 a) u.
Proof.
  destruct a as [d t|]; [|intros; exact I]. intros [H1 [H2 H3]]. cbn [cdiv3].
  assert (sz (d + 1)%sint63 = sz d + 1) as Ed by (apply s_add; s0; lia).
  eapply (reduce_spec 4 _ _ 2^31); [lia|exact H2|cbn; lia|lia|]. rewrite Ed, Z.pow_add_r by lia. rewrite H3. change (3 ^ 1) with 3. ring.
Qed.
Lemma mulbig_spec c x t : cv c x -> forall h, dw h t -> h <= 2^31 -> cv (mulbig c t) (x * dv t).
Proof.
  intros Hc. induction t as [|p d r IH]; intros h Hw Hh; cbn [mulbig dv].
  - rewrite Z.mul_0_r. apply c0_spec.
  - destruct Hw as [W1 [W2 [W3 W4]]]. pose proof (clc_spec d p c (mulbig c r) 0 _ _ Hc (IH _ W4 ltac:(lia))) as G. s0.
    replace (x * (sz d * Bp (sz p) + dv r)) with (sz d * Bp (sz p) * x + x * dv r + 0) by ring. exact G.
Qed.


Section Env.
Variables Y k0 : Z.
Definition nv (x : num) (v : Z) : Prop := match x with C c => cv c v
  | A a b c => exists va vb vc, cv a va /\ cv b vb /\ cv c vc /\ v = va * Y + vb * k0 + vc end.

Lemma spl_spec x v a b c : nv x v -> spl x = (a, b, c) ->
  exists va vb vc, cv a va /\ cv b vb /\ cv c vc /\ v = va * Y + vb * k0 + vc.
Proof.
  destruct x as [c1|a1 b1 c1]; cbn [spl nv]; intros H Q; injection Q as <- <- <-; [|exact H].
  exists 0, 0, v. repeat split; try exact H; try exact c0_spec; try ring; s0; lia.
Qed.
Lemma norm_spec a b c va vb vc : cv a va -> cv b vb -> cv c vc -> nv (norm a b c) (va * Y + vb * k0 + vc).
Proof.
  intros Ha Hb Hc. unfold norm. destruct (isz a) eqn:Ea; [destruct (isz b) eqn:Eb|].
  - rewrite (isz_spec _ _ Ea Ha), (isz_spec _ _ Eb Hb). replace (0 * Y + 0 * k0 + vc) with vc by ring. exact Hc.
  - exists va, vb, vc. auto.
  - exists va, vb, vc. auto.
Qed.
Lemma lc_spec m q x y k vx vy : nv x vx -> nv y vy -> nv (lc m q x y k) (sz m * Bp (sz q) * vx + vy + sz k).
Proof.
  intros Hx Hy.
  assert (nv (let '(a, b, c) := spl x in let '(a', b', c') := spl y in norm (clc m q a a' 0) (clc m q b b' 0) (clc m q c c' k)) (sz m * Bp (sz q) * vx + vy + sz k)) as G.
  { destruct (spl x) as [[a b] c] eqn:Ex. destruct (spl y) as [[a' b'] c'] eqn:Ey.
    destruct (spl_spec _ _ _ _ _ Hx Ex) as [va [vb [vc [H1 [H2 [H3 ->]]]]]]. destruct (spl_spec _ _ _ _ _ Hy Ey) as [wa [wb [wc [K1 [K2 [K3 ->]]]]]].
    pose proof (norm_spec _ _ _ _ _ _ (clc_spec m q _ _ 0 _ _ H1 K1) (clc_spec m q _ _ 0 _ _ H2 K2) (clc_spec m q _ _ k _ _ H3 K3)) as N. s0.
    match type of N with nv _ ?a => match goal with |- nv _ ?b => replace b with a by ring end end. exact N. }
  destruct x as [c|a b c], y as [c'|a' b' c']; try exact G. apply clc_spec; assumption.
Qed.
Lemma zero_spec : nv zero 0. Proof. exact c0_spec. Qed.
Lemma of_int_spec k : nv (of_int k) (sz k). Proof. apply ci_spec. Qed.
Lemma addk_spec a k v : nv a v -> nv (addk a k) (v + sz k).
Proof.
  intros H. unfold addk. cb. s0. destruct (Z.eqb_spec (sz k) 0) as [Q|Q]; [rewrite Q, Z.add_0_r; exact H|].
  pose proof (lc_spec 1 0 _ _ k _ _ H zero_spec) as G. s0. rewrite Bp_0 in G. replace (v + sz k) with (1 * 1 * v + 0 + sz k) by ring. exact G.
Qed.
Lemma lc1_spec x y k vx vy : nv x vx -> nv y vy -> nv (lc 1 0 x y k) (vx + vy + sz k).
Proof. intros H1 H2. pose proof (lc_spec 1 0 _ _ k _ _ H1 H2) as G. s0. rewrite Bp_0 in G. replace (vx + vy + sz k) with (1 * 1 * vx + vy + sz k) by ring. exact G. Qed.
Lemma nadd_spec x y vx vy : nv x vx -> nv y vy -> nv (nadd x y) (vx + vy).
Proof. intros H1 H2. pose proof (lc1_spec _ _ 0 _ _ H1 H2) as G. s0. rewrite Z.add_0_r in G. exact G. Qed.
Lemma lcm1_spec x y k vx vy : nv x vx -> nv y vy -> nv (lc (-1) 0 x y k) (vy - vx + sz k).
Proof. intros H1 H2. pose proof (lc_spec (-1) 0 _ _ k _ _ H1 H2) as G. change (sz (-1)) with (-1) in G. s0. rewrite Bp_0 in G. replace (vy - vx + sz k) with (-1 * 1 * vx + vy + sz k) by ring. exact G. Qed.
Lemma nsub_spec x y vx vy : nv x vx -> nv y vy -> nv (nsub x y) (vx - vy).
Proof. intros H1 H2. pose proof (lcm1_spec _ _ 0 _ _ H2 H1) as G. s0. rewrite Z.add_0_r in G. exact G. Qed.
Lemma sh_spec g a b k va vb : nv a va -> nv b vb -> 0 <= sz g -> nv (sh g a b k) (4 ^ sz g * va + vb + sz k).
Proof.
  intros Ha Hb Hg. unfold sh. cb. s0. change (sz 2147483648) with 2^31.
  destruct (Z.leb_spec 0 (sz g)); [|exact I]. destruct (Z.ltb_spec (sz g) 2^31); [|exact I].
  assert (sz (g + g)%sint63 = 2 * sz g) as E1 by (rewrite s_add; lia).
  assert (sz (Sint63.div (g + g) 30) = 2 * sz g / 30) as E2.
  { rewrite Sint63.div_spec by (right; change (sz 30) with 30; lia). rewrite E1. change (sz 30) with 30. apply Z.quot_div_nonneg; lia. }
  set (q := Sint63.div (g + g) 30) in *. clearbody q.
  pose proof (Z.div_mod (2 * sz g) 30 ltac:(lia)) as DM. pose proof (Z.mod_pos_bound (2 * sz g) 30 ltac:(lia)) as MB.
  assert (sz (g + g - 30 * q)%sint63 = (2 * sz g) mod 30) as E3.
  { assert (sz (30 * q)%sint63 = 30 * (2 * sz g / 30)) as E4 by (rewrite s_mul; change (sz 30) with 30; rewrite E2; lia). rewrite s_sub; rewrite E1, E4; lia. }
  set (r := (g + g - 30 * q)%sint63) in *. clearbody r.
  assert (sz (1 << r)%sint63 = 2 ^ ((2 * sz g) mod 30)) as E5.
  { assert (0 < 2 ^ ((2 * sz g) mod 30) <= 2 ^ 30) as Pb by (split; [apply Z.pow_pos_nonneg; lia|apply Z.pow_le_mono_r; lia]). change (2 ^ 30) with 2^30 in Pb.
    assert (Uint63.to_Z (1 << r)%sint63 = 2 ^ ((2 * sz g) mod 30)) as U.
    { change (1 << r)%sint63 with (Uint63.lsl 1 r). rewrite Uint63.lsl_spec. rewrite (phi_s r), E3.
      rewrite (Z.mod_small ((2 * sz g) mod 30)) by (change wB with 9223372036854775808; lia). change (Uint63.to_Z 1) with 1. rewrite Z.mul_1_l. apply Z.mod_small. change wB with 9223372036854775808. lia. }
    rewrite s_small; rewrite U; [reflexivity|lia]. }
  pose proof (lc_spec (1 << r)%sint63 q _ _ k _ _ Ha Hb) as G. rewrite E5, E2 in G.
  replace (4 ^ sz g) with (2 ^ ((2 * sz g) mod 30) * Bp (2 * sz g / 30)); [exact G|].
  unfold Bp. rewrite <- Z.pow_add_r; [|lia|]; [|apply Z.mul_nonneg_nonneg; [lia|apply Z.div_pos; lia]].
  replace ((2 * sz g) mod 30 + 30 * (2 * sz g / 30)) with (2 * sz g) by lia. rewrite Z.pow_mul_r by lia. reflexivity.
Qed.

Variable cx : ctx.
Definition cxok := dw 2^31 (ytop cx) /\ dv (ytop cx) <= Y /\ 0 <= k0 <= sz (kmax cx).
Hypothesis Hcx : cxok.

Lemma sgn_at_spec a b c k va vb vc : cv a va -> cv b vb -> cv c vc ->
  cmpP (sgn_at cx a b c k) (va * dv (ytop cx) + vb * sz k + vc) 0.
Proof.
  intros Ha Hb Hc. unfold sgn_at. destruct Hcx as [H1 _]. apply csgn_spec.
  assert (cv (if isz a then c0' else mulbig a (ytop cx)) (va * dv (ytop cx))) as M.
  { destruct (isz a) eqn:Ea; [rewrite (isz_spec _ _ Ea Ha); apply c0_spec|]. eapply mulbig_spec; [exact Ha|exact H1|lia]. }
  pose proof (clc_spec 1 0 _ _ 0 _ _ M (clc_spec k 0 _ _ 0 _ _ Hb Hc)) as G. s0. rewrite Bp_0 in G.
  match type of G with cv _ ?a => match goal with |- cv _ ?b => replace b with a by ring end end. exact G.
Qed.
Lemma nsgn_spec x v : nv x v -> cmpP (nsgn cx x) v 0.
Proof.
  destruct x as [c|a b c]; [apply csgn_spec|]. intros [va [vb [vc [Ha [Hb [Hc ->]]]]]]. cbn [nsgn].
  pose proof (csgn_spec _ _ Ha) as S. pose proof (sgn_at_spec _ _ _ 0 _ _ _ Ha Hb Hc) as S0. pose proof (sgn_at_spec _ _ _ (kmax cx) _ _ _ Ha Hb Hc) as S1. s0.
  destruct Hcx as [_ [Hy [Hk0 Hk1]]]. set (y := dv (ytop cx)) in *. set (K := sz (kmax cx)) in *.
  assert (vb * 0 <= vb * k0 <= vb * K \/ vb * K <= vb * k0 <= vb * 0) as Hb'.
  { destruct (Z.le_ge_cases 0 vb); [left|right]; split; first [apply Z.mul_le_mono_nonneg_l; lia|apply Z.mul_le_mono_nonpos_l; lia]. }
  destruct (csgn a) as [[| |]|]; [| | |exact I]; destruct (sgn_at cx a b c 0) as [[| |]|]; try exact I; destruct (sgn_at cx a b c (kmax cx)) as [[| |]|]; try exact I; cbn [cmpP] in *.
  - rewrite S in *. lia.
  - rewrite S in *. lia.
  - rewrite S in *. lia.
  - assert (va * Y <= va * y) by (apply Z.mul_le_mono_nonpos_l; lia). lia.
  - assert (va * y <= va * Y) by (apply Z.mul_le_mono_nonneg_l; lia). lia.
Qed.
Lemma nonneg_spec x v : nv x v -> nonneg cx x = true -> 0 <= v.
Proof.
  destruct x as [c|a b c]; [intros H E; pose proof (csgn_spec _ _ H) as S; cbn [nonneg] in E; destruct (csgn c) as [[| |]|]; cbn [cmpP] in S; try discriminate E; lia|].
  intros [va [vb [vc [Ha [Hb [Hc ->]]]]]] E. cbn [nonneg] in E.
  pose proof (csgn_spec _ _ Ha) as S. pose proof (sgn_at_spec _ _ _ 0 _ _ _ Ha Hb Hc) as S0. pose proof (sgn_at_spec _ _ _ (kmax cx) _ _ _ Ha Hb Hc) as S1. s0.
  destruct Hcx as [_ [Hy [Hk0 Hk1]]]. set (y := dv (ytop cx)) in *. set (K := sz (kmax cx)) in *.
  assert (vb * 0 <= vb * k0 <= vb * K \/ vb * K <= vb * k0 <= vb * 0) as Hb'.
  { destruct (Z.le_ge_cases 0 vb); [left|right]; split; first [apply Z.mul_le_mono_nonneg_l; lia|apply Z.mul_le_mono_nonpos_l; lia]. }
  assert (0 <= va) as Hva by (destruct (csgn a) as [[| |]|]; cbn [cmpP] in S; try discriminate E; lia).
  assert (va * y <= va * Y) by (apply Z.mul_le_mono_nonneg_l; lia).
  assert (0 <= va * y + vb * 0 + vc) by (destruct (csgn a) as [[| |]|]; try discriminate E; destruct (sgn_at cx a b c 0) as [[| |]|]; cbn [cmpP] in S0; try discriminate E; lia).
  assert (0 <= va * y + vb * K + vc) by (destruct (csgn a) as [[| |]|]; try discriminate E; destruct (sgn_at cx a b c 0) as [[| |]|]; try discriminate E; destruct (sgn_at cx a b c (kmax cx)) as [[| |]|]; cbn [cmpP] in S1; try discriminate E; lia).
  lia.
Qed.
Lemma ncmp_spec x y vx vy : nv x vx -> nv y vy -> cmpP (ncmp cx x y) vx vy.
Proof.
  intros Hx Hy. assert (cmpP (nsgn cx (nsub x y)) vx vy) as G.
  { pose proof (nsgn_spec _ _ (nsub_spec _ _ _ _ Hx Hy)) as G. destruct (nsgn cx _) as [[| |]|]; cbn [cmpP] in *; lia. }
  destruct x, y; try exact G. apply ccmp_spec; assumption.
Qed.
Lemma cmod_zero (a : cn) va n : 0 < n -> va mod n = 0 -> forall w, exists u, va * w = u * n.
Proof. intros Hn H w. exists (va / n * w). rewrite (Z.div_mod va n) at 1 by lia. rewrite H. ring. Qed.
Lemma modA (n : Z) va vb vc : 0 < n -> va mod n = 0 -> vb mod n = 0 -> (va * Y + vb * k0 + vc) mod n = vc mod n.
Proof.
  intros Hn H1 H2. destruct (cmod_zero c0' va n Hn H1 Y) as [u1 E1]. destruct (cmod_zero c0' vb n Hn H2 k0) as [u2 E2].
  rewrite E1, E2. replace (u1 * n + u2 * n + vc) with (vc + (u1 + u2) * n) by ring. apply Z.mod_add. lia.
Qed.
Ltac modt f sp := match goal with
  | Ha : cv ?a _, Hb : cv ?b _, Hc : cv ?c _ |- _ => cb; s0;
    let Q1 := fresh in let Q2 := fresh in
    destruct (Z.eqb_spec (sz (f a)) 0) as [Q1|Q1]; [|left; reflexivity]; destruct (Z.eqb_spec (sz (f b)) 0) as [Q2|Q2]; [|left; reflexivity];
    destruct (sp _ _ Ha) as [R1|R1]; [lia|]; destruct (sp _ _ Hb) as [R2|R2]; [lia|]; destruct (sp _ _ Hc) as [R3|R3]; [left; exact R3|right]; rewrite modA by lia; exact R3 end.
Lemma nmod3_spec x v : nv x v -> sz (nmod3 x) = 9 \/ sz (nmod3 x) = v mod 3.
Proof. destruct x as [c|a b c]; [apply cmod3_spec|]. intros [va [vb [vc [Ha [Hb [Hc ->]]]]]]. cbn [nmod3]. modt cmod3 cmod3_spec. Qed.
Lemma nmod4_spec x v : nv x v -> sz (nmod4 x) = 9 \/ sz (nmod4 x) = v mod 4.
Proof. destruct x as [c|a b c]; [apply cmod4_spec|]. intros [va [vb [vc [Ha [Hb [Hc ->]]]]]]. cbn [nmod4]. modt cmod4 cmod4_spec. Qed.
Lemma nmod2_spec x v : nv x v -> sz (nmod2 x) = 9 \/ sz (nmod2 x) = v mod 2.
Proof. destruct x as [c|a b c]; [apply cmod2_spec|]. intros [va [vb [vc [Ha [Hb [Hc ->]]]]]]. cbn [nmod2]. modt cmod2 cmod2_spec. Qed.
Lemma nmod12_spec x v : nv x v -> sz (nmod12 x) = 99 \/ sz (nmod12 x) = v mod 12.
Proof.
  intros H. unfold nmod12, crt. cb. s0. destruct (nmod3_spec _ _ H) as [Q|Q]; rewrite Q; [left; reflexivity|].
  destruct (Z.eqb_spec (v mod 3) 9); [left; reflexivity|]. destruct (nmod4_spec _ _ H) as [R|R]; rewrite R; [left; reflexivity|].
  destruct (Z.eqb_spec (v mod 4) 9); [left; reflexivity|]. right.
  pose proof (Z.mod_pos_bound v 3 ltac:(lia)). pose proof (Z.mod_pos_bound v 4 ltac:(lia)). pose proof (Z.div_mod v 3 ltac:(lia)). pose proof (Z.div_mod v 4 ltac:(lia)).
  assert (sz (4 * nmod3 x)%sint63 = 4 * (v mod 3)) as E1 by (rewrite s_mul; change (sz 4) with 4; rewrite Q; lia).
  assert (sz (9 * nmod4 x)%sint63 = 9 * (v mod 4)) as E2 by (rewrite s_mul; change (sz 9) with 9; rewrite R; lia).
  rewrite Sint63.mod_spec, s_add by (rewrite E1, E2; lia). rewrite E1, E2. change (sz 12) with 12. rewrite Z.rem_mod_nonneg by lia.
  pose proof (Z.div_mod v 12 ltac:(lia)). pose proof (Z.mod_pos_bound v 12 ltac:(lia)).
  symmetry. apply Z.mod_unique with (q := (4 * (v mod 3) + 9 * (v mod 4) - v mod 12) / 12); [lia|].
  assert (exists u, 4 * (v mod 3) + 9 * (v mod 4) - v mod 12 = u * 12) as [u Eu]; [|rewrite Eu, Z.div_mul by lia; lia].
  exists (v / 12 + v - v / 3 - 3 * (v / 4)). lia.
Qed.
Lemma nmod6_spec x v : nv x v -> sz (nmod6 x) = 99 \/ sz (nmod6 x) = v mod 6.
Proof.
  intros H. unfold nmod6. cb. s0. destruct (nmod3_spec _ _ H) as [Q|Q]; rewrite Q; [left; reflexivity|].
  destruct (Z.eqb_spec (v mod 3) 9); [left; reflexivity|]. destruct (nmod2_spec _ _ H) as [R|R]; rewrite R; [left; reflexivity|].
  destruct (Z.eqb_spec (v mod 2) 9); [left; reflexivity|]. right.
  pose proof (Z.mod_pos_bound v 3 ltac:(lia)). pose proof (Z.mod_pos_bound v 2 ltac:(lia)). pose proof (Z.div_mod v 3 ltac:(lia)). pose proof (Z.div_mod v 2 ltac:(lia)).
  assert (sz (4 * nmod3 x)%sint63 = 4 * (v mod 3)) as E1 by (rewrite s_mul; change (sz 4) with 4; rewrite Q; lia).
  assert (sz (3 * nmod2 x)%sint63 = 3 * (v mod 2)) as E2 by (rewrite s_mul; change (sz 3) with 3; rewrite R; lia).
  rewrite Sint63.mod_spec, s_add by (rewrite E1, E2; lia). rewrite E1, E2. change (sz 6) with 6. rewrite Z.rem_mod_nonneg by lia.
  pose proof (Z.div_mod v 6 ltac:(lia)). pose proof (Z.mod_pos_bound v 6 ltac:(lia)).
  symmetry. apply Z.mod_unique with (q := (4 * (v mod 3) + 3 * (v mod 2) - v mod 6) / 6); [lia|].
  assert (exists u, 4 * (v mod 3) + 3 * (v mod 2) - v mod 6 = u * 6) as [u Eu]; [|rewrite Eu, Z.div_mul by lia; lia].
  exists (v / 6 + v - 2 * (v / 3) - v / 2). lia.
Qed.
Lemma cdiv4_ex a b v : cdiv4 a = Some b -> cv a v -> exists u, v = 4 * u /\ cv b u.
Proof.
  intros Hb Ha. assert (exists u, v = 4 * u) as [u ->]; [|exists u; split; [reflexivity|eapply cdiv4_spec; eassumption]].
  destruct a as [d t|]; [|discriminate Hb]. cbn [cdiv4] in Hb. destruct Ha as [H1 [H2 H3]].
  destruct (dec _) as [t'|] eqn:Et; [|discriminate Hb].
  destruct (linc_spec 268435456 0 0 t E 2^31) as [h [L1 [L2 L3]]]; change (sz 268435456) with 268435456 in *; s0; try lia; try exact I;
    try (eapply dk_le; [apply dw_dk, H2|lia]).
  destruct (dec_spec _ _ _ Et L2) as [D1 D2]. rewrite D2, Bp_0, H3 in L3. cbn [dv] in L3.
  destruct (p3 d H1) as [[_ Q]|[[_ Q]|[_ Q]]]; rewrite Q in L3; [exists (dv t')|exists (3 * dv t' - 2 * v)|exists (dv t' - 2 * v)]; lia.
Qed.
Lemma ndiv4_spec x y v : ndiv4 x = Some y -> nv x v -> exists u, v = 4 * u /\ nv y u.
Proof.
  destruct x as [c|a b c]; cbn [ndiv4]; intros Hy Hx.
  - destruct (cdiv4 c) as [c'|] eqn:Ec; [|discriminate Hy]. injection Hy as <-. eapply cdiv4_ex; eassumption.
  - destruct (cdiv4 a) as [a'|] eqn:Ea; [|discriminate Hy]. destruct (cdiv4 b) as [b'|] eqn:Eb; [|discriminate Hy]. destruct (cdiv4 c) as [c'|] eqn:Ec; [|discriminate Hy].
    injection Hy as <-. destruct Hx as [va [vb [vc [Ha [Hb [Hc ->]]]]]].
    destruct (cdiv4_ex _ _ _ Ea Ha) as [ua [-> Ua]]. destruct (cdiv4_ex _ _ _ Eb Hb) as [ub [-> Ub]]. destruct (cdiv4_ex _ _ _ Ec Hc) as [uc [-> Uc]].
    exists (ua * Y + ub * k0 + uc). split; [ring|]. apply norm_spec; assumption.
Qed.
Lemma ndiv3_spec x v : nv x v -> sz (nmod3 x) = 0 -> exists u, v = 3 * u /\ nv (ndiv3 x) u.
Proof.
  assert (forall c vc, cv c vc -> sz (cmod3 c) = 0 -> exists u, vc = 3 * u /\ cv (cdiv3 c) u) as G.
  { intros c vc Hc H. destruct (cmod3_spec _ _ Hc) as [Q|Q]; [lia|]. exists (vc / 3). pose proof (Z.div_mod vc 3 ltac:(lia)) as DM.
    assert (vc = 3 * (vc / 3)) as E1 by lia. split; [exact E1|]. apply cdiv3_spec. rewrite <- E1. exact Hc. }
  destruct x as [c|a b c]; cbn [nmod3 ndiv3]; [apply G|]. intros [va [vb [vc [Ha [Hb [Hc ->]]]]]]. cb. s0.
  destruct (Z.eqb_spec (sz (cmod3 a)) 0) as [Q1|Q1]; [|s0; lia]. destruct (Z.eqb_spec (sz (cmod3 b)) 0) as [Q2|Q2]; [|s0; lia]. intros Q3.
  destruct (G _ _ Ha Q1) as [ua [-> Ua]]. destruct (G _ _ Hb Q2) as [ub [-> Ub]]. destruct (G _ _ Hc Q3) as [uc [-> Uc]].
  exists (ua * Y + ub * k0 + uc). split; [ring|]. apply norm_spec; assumption.
Qed.
Lemma nsmall_spec x v : nv x v -> match nsmall cx x with Sm n => v = sz n | Big => 1000 < v | Bad => True end.
Proof.
  destruct x as [c|a b c]; [apply csmall_spec|]. intros H. cbn [nsmall].
  pose proof (nsgn_spec _ _ (addk_spec _ (-1000) _ H)) as G. change (sz (-1000)) with (-1000) in G.
  destruct (nsgn cx _) as [[| |]|]; cbn [cmpP] in G; try exact I. lia.
Qed.
End Env.
End Num.

(** * Visits seen from the items *)
Module Visit.
Import Individual62.
Import List Arith ZArith Lia Bool. Import ListNotations.
Import Word Mach.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Local Open Scope Z_scope.
Notation "c -->* c'" := (c -[ tm ]->* c') (at level 40).

(* ---- the orbit of one word ---- *)
Definition e1 (w : word) : Z := Z.of_nat (ee w).
Definition okst (w : word) : Prop :=
  a_w (act w) <> [] /\ (a_pass (act w) = true -> a_take (act w) = false) /\
  2 * Z.of_nat (a_out (act w)) + e1 (a_w (act w)) = 1 + e1 w.
Fixpoint wn (w : word) (n : nat) : word := match n with O => w | S n => a_w (act (wn w n)) end.
Definition bz (b : bool) : Z := if b then 1 else 0.
Fixpoint Pn (w : word) (n : nat) : Z := match n with O => 0 | S n => Pn w n + bz (a_pass (act (wn w n))) end.
Fixpoint Tn (w : word) (n : nat) : Z := match n with O => 0 | S n => Tn w n + bz (a_take (act (wn w n))) end.

Lemma e1_01 w : 0 <= e1 w <= 1.
Proof. unfold e1, ee. destruct (Nat.eqb _ _); cbn; lia. Qed.

(* ---- items: word sw at right clock sr, left clock sl, twice the gap plus e of the left word sc ---- *)
Record sit := SI { sw : word; sr : Z; sl : Z; sc : Z }.
Definition ix (i : sit) (r : Z) : nat := Z.to_nat (r - sr i).
Definition wat i r := wn (sw i) (ix i r).
Definition lat i r := sl i + Pn (sw i) (ix i r).
Definition cat i r := sc i + Pn (sw i) (ix i r) - 2 * Tn (sw i) (ix i r).
Definition psat i r := a_pass (act (wat i r)).
Definition tkat i r := a_take (act (wat i r)).
Definition good i := forall n, okst (wn (sw i) n).

Lemma ix_S i r : sr i <= r -> ix i (r + 1) = S (ix i r).
Proof. unfold ix. lia. Qed.
Lemma wat_S i r : sr i <= r -> wat i (r + 1) = a_w (act (wat i r)).
Proof. intros H. unfold wat. rewrite ix_S by exact H. reflexivity. Qed.
Lemma lat_S i r : sr i <= r -> lat i (r + 1) = lat i r + bz (psat i r).
Proof. intros H. unfold lat, psat, wat. rewrite ix_S by exact H. cbn [Pn]. lia. Qed.
Lemma cat_S i r : sr i <= r -> cat i (r + 1) = cat i r + bz (psat i r) - 2 * bz (tkat i r).
Proof. intros H. unfold cat, psat, tkat, wat. rewrite ix_S by exact H. cbn [Pn Tn]. lia. Qed.

(* ---- lists of items, right to left ---- *)
Fixpoint L (its : list sit) (x : Z) : Z := match its with [] => x | i :: t => L t (lat i x) end.
Fixpoint pas (its : list sit) (x : Z) : bool := match its with [] => true | i :: t => psat i x && pas t (lat i x) end.
Fixpoint badl (its : list sit) (x : Z) : bool :=
  match its with [] => false | i :: t => (tkat i x && (cat i x <=? 1)) || (psat i x && badl t (lat i x)) end.
Fixpoint Rdy (its : list sit) (x : Z) : Prop := match its with [] => True | i :: t => sr i <= x /\ good i /\ Rdy t (lat i x) end.
Definition PassAt its x y := pas its x = true /\ L its x = y.

Lemma L_app a b x : L (a ++ b) x = L b (L a x).
Proof. revert x. induction a as [|i a IH]; intros x; cbn; [reflexivity|apply IH]. Qed.
Lemma pas_app a b x : pas (a ++ b) x = pas a x && pas b (L a x).
Proof. revert x. induction a as [|i a IH]; intros x; cbn; [reflexivity|]. rewrite IH, andb_assoc. reflexivity. Qed.
Lemma badl_app a b x : badl (a ++ b) x = badl a x || (pas a x && badl b (L a x)).
Proof.
  revert x. induction a as [|i a IH]; intros x; cbn; [reflexivity|]. rewrite IH.
  destruct (tkat i x && (cat i x <=? 1)), (psat i x), (badl a (lat i x)), (pas a (lat i x)); reflexivity.
Qed.
Lemma Rdy_app a b x : Rdy (a ++ b) x <-> Rdy a x /\ Rdy b (L a x).
Proof. revert x. induction a as [|i a IH]; intros x; cbn; [tauto|]. rewrite IH. tauto. Qed.

Lemma L_S its : forall x, Rdy its x -> L its (x + 1) = L its x + bz (pas its x) /\ Rdy its (x + 1).
Proof.
  induction its as [|i t IH]; intros x H; cbn [L pas Rdy bz]; [split; [lia|exact I]|].
  destruct H as [H1 [H2 H3]]. rewrite lat_S by exact H1. destruct (psat i x); cbn [bz andb].
  - destruct (IH _ H3) as [E R]. split; [exact E|]. split; [lia|]. split; [exact H2|exact R].
  - rewrite !Z.add_0_r. split; [reflexivity|]. split; [lia|]. split; assumption.
Qed.
Lemma L_adv its x0 x : Rdy its x0 -> x0 <= x -> Rdy its x /\ L its x0 <= L its x.
Proof.
  intros H Hx. replace x with (x0 + Z.of_nat (Z.to_nat (x - x0))) by lia. induction (Z.to_nat (x - x0)) as [|n [IH1 IH2]].
  - rewrite Z.add_0_r. split; [exact H|lia].
  - rewrite Nat2Z.inj_succ, <- Z.add_1_r, Z.add_assoc. destruct (L_S _ _ IH1) as [E R]. split; [exact R|]. rewrite E. destruct (pas its _); cbn [bz]; lia.
Qed.
Lemma L_mono its x0 x x' : Rdy its x0 -> x0 <= x <= x' -> L its x <= L its x'.
Proof. intros H Hx. apply (L_adv its x x'); [apply (L_adv its x0 x H)|]; lia. Qed.
Lemma PA_after its x0 x y x' : Rdy its x0 -> x0 <= x -> PassAt its x y -> x < x' -> y < L its x'.
Proof.
  intros H Hx [P1 P2] Hl. destruct (L_adv _ _ _ H Hx) as [R _]. destruct (L_S _ _ R) as [E _]. rewrite P1, P2 in E. cbn [bz] in E.
  pose proof (L_mono its x0 (x + 1) x' H ltac:(lia)). lia.
Qed.
Lemma PA_le its x0 x y x' : Rdy its x0 -> x0 <= x -> x0 <= x' -> PassAt its x y -> (x' <= x <-> L its x' <= y).
Proof.
  intros H Hx Hx' HP. split; intros Hl.
  - destruct HP as [_ <-]. apply (L_mono its x0); [exact H|lia].
  - destruct (Z.le_gt_cases x' x) as [|G]; [assumption|]. pose proof (PA_after _ _ _ _ _ H Hx HP G). lia.
Qed.
Lemma PA_unique its x0 x x' y : Rdy its x0 -> x0 <= x -> x0 <= x' -> PassAt its x y -> PassAt its x' y -> x = x'.
Proof.
  intros H Hx Hx' P1 P2. pose proof (proj2 (PA_le _ _ _ _ x' H Hx Hx' P1)) as A. pose proof (proj2 (PA_le _ _ _ _ x H Hx' Hx P2)) as B.
  destruct P1 as [_ E1], P2 as [_ E2]. lia.
Qed.
Lemma noPA its x0 y : Rdy its x0 -> L its x0 <= y -> (forall x, x0 <= x -> ~ PassAt its x y) -> forall x, x0 <= x -> L its x <= y.
Proof.
  intros H Hy HN x Hx. replace x with (x0 + Z.of_nat (Z.to_nat (x - x0))) by lia. induction (Z.to_nat (x - x0)) as [|n IH].
  - rewrite Z.add_0_r. exact Hy.
  - rewrite Nat2Z.inj_succ, <- Z.add_1_r, Z.add_assoc. set (z := x0 + Z.of_nat n) in *.
    destruct (L_S its z) as [E _]; [apply (L_adv its x0 z H); lia|]. rewrite E. destruct (pas its z) eqn:Ep; cbn [bz]; [|lia].
    destruct (Z.eq_dec (L its z) y) as [Q|Q]; [|lia]. exfalso. apply (HN z ltac:(lia)). split; assumption.
Qed.

(* ---- the words on the tape ---- *)
Definition lw (h : word) (r : list (nat * word)) : word := match r with [] => h | (_, w) :: _ => w end.
Fixpoint Rl (its : list sit) (x : Z) (h : word) (rws : list (nat * word)) : Prop :=
  match its, rws with
  | [], [] => True
  | i :: t, (g, w) :: r => sr i <= x /\ good i /\ w = wat i x /\ w <> [] /\ 2 * Z.of_nat g + e1 (lw h r) = cat i x /\ Rl t (lat i x) h r
  | _, _ => False
  end.
Lemma Rl_Rdy its : forall x h rws, Rl its x h rws -> Rdy its x.
Proof. induction its as [|i t IH]; intros x h rws H; [exact I|]. destruct rws as [|[g w] r]; [destruct H|]. destruct H as [H1 [H2 [_ [_ [_ H3]]]]]. split; [exact H1|]. split; [exact H2|]. eapply IH; exact H3. Qed.

Lemma visit its : forall x h rws fuel J, Rl its x h rws -> badl its x = false -> (length rws < fuel)%nat ->
  if pas its x then
    match hact J h with
    | HStep J' h' o' t' => 2 * Z.of_nat o' + e1 h' = 1 + e1 h ->
        exists rws' o, vis_go fuel J h rws = VR J' h' rws' o t' /\ Rl its (x + 1) h' rws' /\ 2 * Z.of_nat o + e1 (lw h' rws') = 1 + e1 (lw h rws)
    | HHalt => vis_go fuel J h rws = VHalt
    | HFail => True end
  else exists rws' o, vis_go fuel J h rws = VR J h rws' o true /\ Rl its (x + 1) h rws' /\ 2 * Z.of_nat o + e1 (lw h rws') = 1 + e1 (lw h rws).
Proof.
  induction its as [|i t IH]; intros x h rws fuel J HR HB Hf.
  - destruct rws as [|]; [|destruct HR]. destruct fuel as [|f]; [cbn in Hf; lia|]. cbn [pas vis_go].
    destruct (hact J h) as [J' h' o' t'| |]; [|reflexivity|exact I]. intros He. exists (@nil (nat * word)), o'. split; [reflexivity|]. split; [exact I|exact He].
  - destruct rws as [|[g w] r]; [destruct HR|]. destruct HR as [H1 [H2 [Hw [Hne [Hg H3]]]]].
    destruct fuel as [|f]; [cbn in Hf; lia|]. cbn [length] in Hf. cbn [pas badl vis_go] in *.
    pose proof (H2 (ix i x)) as [G1 [G2 G3]]. fold (wat i x) in G1, G2, G3. rewrite <- Hw in G1, G2, G3.
    assert (psat i x = a_pass (act w)) as Ep by (unfold psat; rewrite <- Hw; reflexivity).
    assert (tkat i x = a_take (act w)) as Et by (unfold tkat; rewrite <- Hw; reflexivity).
    pose proof (wat_S i x H1) as Ew. rewrite <- Hw in Ew. pose proof (lat_S i x H1) as El. pose proof (cat_S i x H1) as Ec.
    rewrite Ep, Et in *. apply orb_false_iff in HB as [B1 B2].
    destruct (a_w (act w)) as [|c0 cs] eqn:Eaw; [congruence|]. rewrite <- Eaw in *.
    destruct (a_pass (act w)) eqn:Epp; cbn [andb bz] in *.
    + rewrite (G2 eq_refl) in Ec. cbn [bz] in Ec. specialize (IH (lat i x) h r f J H3 B2 ltac:(lia)).
      destruct (pas t (lat i x)).
      * destruct (hact J h) as [J' h' o' t'| |]; [|rewrite IH; reflexivity|exact I]. intros He. destruct (IH He) as [rws' [o [V1 [V2 V3]]]].
        rewrite V1. eexists _, _. split; [reflexivity|]. split; [|exact G3]. cbn [Rl]. rewrite El, Ew.
        split; [lia|]. split; [exact H2|]. split; [reflexivity|]. split; [rewrite Eaw; discriminate|]. split; [lia|exact V2].
      * destruct IH as [rws' [o [V1 [V2 V3]]]]. rewrite V1. eexists _, _. split; [reflexivity|]. split; [|exact G3]. cbn [Rl]. rewrite El, Ew.
        split; [lia|]. split; [exact H2|]. split; [reflexivity|]. split; [rewrite Eaw; discriminate|]. split; [lia|exact V2].
    + rewrite Z.add_0_r in El. destruct (a_take (act w)) eqn:Ett; cbn [andb bz] in *.
      * apply Z.leb_gt in B1. pose proof (e1_01 (lw h r)). destruct g as [|g']; [lia|].
        eexists _, _. split; [reflexivity|]. split; [|exact G3]. cbn [Rl]. rewrite El, Ew.
        split; [lia|]. split; [exact H2|]. split; [reflexivity|]. split; [rewrite Eaw; discriminate|]. split; [lia|exact H3].
      * eexists _, _. split; [reflexivity|]. split; [|exact G3]. cbn [Rl]. rewrite El, Ew.
        split; [lia|]. split; [exact H2|]. split; [reflexivity|]. split; [rewrite Eaw; discriminate|]. split; [lia|exact H3].
Qed.

(* ---- the head between two exposures ---- *)
Fixpoint hsteps (n : nat) (J : bool) (w : word) (J' : bool) (w' : word) : Prop :=
  match n with O => J' = J /\ w' = w
  | S n => exists J1 w1 o, hact J w = HStep J1 w1 o true /\ 2 * Z.of_nat o + e1 w1 = 1 + e1 w /\ hsteps n J1 w1 J' w' end.
Definition hend (J : bool) (w : word) (halt : bool) : Prop :=
  if halt then hact J w = HHalt else exists J1 w1 o, hact J w = HStep J1 w1 o false /\ 2 * Z.of_nat o + e1 w1 = 1 + e1 w.
Lemma hsteps_snoc n : forall J w J1 w1 J2 w2 o, hsteps n J w J1 w1 -> hact J1 w1 = HStep J2 w2 o true -> 2 * Z.of_nat o + e1 w2 = 1 + e1 w1 -> hsteps (S n) J w J2 w2.
Proof.
  induction n as [|n IH]; intros J w J1 w1 J2 w2 o H A E.
  - destruct H as [-> ->]. exists J2, w2, o. split; [exact A|]. split; [exact E|]. split; reflexivity.
  - destruct H as [J3 [w3 [o3 [A3 [E3 H]]]]]. exists J3, w3, o3. split; [exact A3|]. split; [exact E3|]. eapply IH; eassumption.
Qed.
Record hsem := HM { mj : bool; mw : word; m0 : Z; mt : Z; mh : bool }.
Definition HS (m : hsem) (J : bool) (w : word) (h : Z) : Prop :=
  m0 m <= h <= mt m /\ hsteps (Z.to_nat (h - m0 m)) (mj m) (mw m) J w /\
  exists Je we, hsteps (Z.to_nat (mt m - h)) J w Je we /\ hend Je we (mh m).

(* ---- a tape state seen at time x ---- *)
Definition Live (v : VS) (its : list sit) (x K : Z) : Prop :=
  okV v /\ Rl its x (vh v) (rev (vws v)) /\ 2 * Z.of_nat (vge v) + e1 (lw (vh v) (rev (vws v))) = K + x.

Lemma vis_quiet v its x K : Live v its x K -> vt v = true -> badl its x = false -> pas its x = false ->
  exists v', cfgV v -->* cfgV v' /\ Live v' its (x + 1) K /\ vt v' = true /\ vJ v' = vJ v /\ vh v' = vh v.
Proof.
  intros [Hok [HR Hg]] Ht HB HP.
  pose proof (visit its x (vh v) (rev (vws v)) (S (length (vws v))) (vJ v) HR HB ltac:(rewrite length_rev; lia)) as V. rewrite HP in V.
  destruct V as [rws' [o [V1 [V2 V3]]]].
  assert (vis v = FNext (mkV (vJ v) (vh v) (rev rws') (vge v + o) true)) as E by (unfold vis; rewrite V1, Ht; reflexivity).
  destruct (vis_step _ _ Hok E) as [S1 S2]. eexists. split; [exact S1|]. unfold Live. cbn [vt vJ vh vws vge]. rewrite rev_involutive.
  split; [split; [exact S2|split; [exact V2|lia]]|]. auto.
Qed.
Lemma vis_head v its x K J' h' o' t' : Live v its x K -> vt v = true -> badl its x = false -> pas its x = true ->
  hact (vJ v) (vh v) = HStep J' h' o' t' -> 2 * Z.of_nat o' + e1 h' = 1 + e1 (vh v) ->
  exists v', cfgV v -->* cfgV v' /\ Live v' its (x + 1) K /\ vt v' = t' /\ vJ v' = J' /\ vh v' = h'.
Proof.
  intros [Hok [HR Hg]] Ht HB HP HA He.
  pose proof (visit its x (vh v) (rev (vws v)) (S (length (vws v))) (vJ v) HR HB ltac:(rewrite length_rev; lia)) as V. rewrite HP, HA in V.
  destruct (V He) as [rws' [o [V1 [V2 V3]]]].
  assert (vis v = FNext (mkV J' h' (rev rws') (vge v + o) t')) as E by (unfold vis; rewrite V1, Ht; reflexivity).
  destruct (vis_step _ _ Hok E) as [S1 S2]. eexists. split; [exact S1|]. unfold Live. cbn [vt vJ vh vws vge]. rewrite rev_involutive.
  split; [split; [exact S2|split; [exact V2|lia]]|]. auto.
Qed.

Theorem advance n : forall v its x K m, Live v its x K -> vt v = true -> HS m (vJ v) (vh v) (L its x) ->
  (forall y, x <= y < x + Z.of_nat n -> badl its y = false /\ ~ PassAt its y (mt m)) ->
  exists v', cfgV v -->* cfgV v' /\ Live v' its (x + Z.of_nat n) K /\ vt v' = true /\ HS m (vJ v') (vh v') (L its (x + Z.of_nat n)).
Proof.
  induction n as [|n IH]; intros v its x K m HL Ht HH Hq.
  - exists v. rewrite Z.add_0_r. split; [apply evstep_refl|]. auto.
  - destruct (Hq x ltac:(lia)) as [HB HN]. pose proof HL as [_ [HR _]]. destruct (L_S its x (Rl_Rdy _ _ _ _ HR)) as [EL _].
    assert (exists v1, cfgV v -->* cfgV v1 /\ Live v1 its (x + 1) K /\ vt v1 = true /\ HS m (vJ v1) (vh v1) (L its (x + 1))) as [v1 [S1 [L1 [T1 H1]]]].
    { destruct (pas its x) eqn:HP; cbn [bz] in EL.
      - destruct HH as [B0 [HA [Je [we [HE HX]]]]]. assert (L its x <> mt m) as Hne by (intros Q; apply HN; split; assumption).
        replace (Z.to_nat (mt m - L its x)) with (S (Z.to_nat (mt m - L its (x + 1)))) in HE by lia. destruct HE as [J1 [w1 [o [A1 [E1 HE]]]]].
        destruct (vis_head v its x K _ _ _ _ HL Ht HB HP A1 E1) as [v1 [S1 [L1 [T1 [Q1 Q2]]]]]. exists v1. split; [exact S1|]. split; [exact L1|]. split; [exact T1|].
        rewrite Q1, Q2. split; [lia|]. split; [|exists Je, we; split; assumption].
        replace (Z.to_nat (L its (x + 1) - m0 m)) with (S (Z.to_nat (L its x - m0 m))) by lia. eapply hsteps_snoc; eassumption.
      - destruct (vis_quiet v its x K HL Ht HB HP) as [v1 [S1 [L1 [T1 [Q1 Q2]]]]]. exists v1. rewrite Q1, Q2, EL, Z.add_0_r. auto. }
    destruct (IH v1 its (x + 1) K m L1 T1 H1) as [v2 [S2 [L2 [T2 H2]]]]; [intros y Hy; apply Hq; lia|].
    exists v2. replace (x + Z.of_nat (S n)) with (x + 1 + Z.of_nat n) by lia. split; [eapply evstep_trans; eassumption|]. auto.
Qed.
End Visit.

(** * The table of words *)
Module Prof.
Import List Arith ZArith Znumtheory Lia Bool PrimInt63 Uint63 Sint63. Import ListNotations.
Import Word Mach Num Visit.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Local Open Scope Z_scope.

(* ---- orbits ---- *)
Lemma wn_add w n m : wn w (n + m) = wn (wn w n) m.
Proof. induction m as [|m IH]; [rewrite Nat.add_0_r; reflexivity|]. rewrite Nat.add_succ_r. cbn [wn]. rewrite IH. reflexivity. Qed.
Lemma Pn_add w n m : Pn w (n + m) = Pn w n + Pn (wn w n) m.
Proof. induction m as [|m IH]; [rewrite Nat.add_0_r; cbn; lia|]. rewrite Nat.add_succ_r. cbn [Pn]. rewrite IH, wn_add. lia. Qed.
Lemma Tn_add w n m : Tn w (n + m) = Tn w n + Tn (wn w n) m.
Proof. induction m as [|m IH]; [rewrite Nat.add_0_r; cbn; lia|]. rewrite Nat.add_succ_r. cbn [Tn]. rewrite IH, wn_add. lia. Qed.
Lemma Pn_mono w n m : (n <= m)%nat -> Pn w n <= Pn w m.
Proof. intros H. replace m with (n + (m - n))%nat by lia. induction (m - n)%nat as [|k IH]; [rewrite Nat.add_0_r; lia|]. rewrite Nat.add_succ_r. cbn [Pn]. destruct (a_pass _); cbn [bz]; lia. Qed.

(* the three periodic families: orbits of 2, 9 and 5226 *)
Definition fper (F : nat) : nat := match F with O => 12 | S O => 4 | _ => 6 end.
Definition f0 (F : nat) : word := match F with O => [2] | S O => [9] | _ => [5;2;2;6] end%nat.
Definition fP (F : nat) : Z := match F with O => 3 | S O => 1 | _ => 0 end.
Definition fT (F : nat) : Z := match F with O => 3 | S O => 1 | _ => 1 end.
Lemma f0_per F : wn (f0 F) (fper F) = f0 F /\ Pn (f0 F) (fper F) = fP F /\ Tn (f0 F) (fper F) = fT F.
Proof. destruct F as [|[|F]]; vm_compute; auto. Qed.
Lemma f0_q F q a : wn (f0 F) (fper F * q + a) = wn (f0 F) a /\ Pn (f0 F) (fper F * q + a) = fP F * Z.of_nat q + Pn (f0 F) a /\
  Tn (f0 F) (fper F * q + a) = fT F * Z.of_nat q + Tn (f0 F) a.
Proof.
  destruct (f0_per F) as [H1 [H2 H3]]. induction q as [|q [I1 [I2 I3]]].
  - rewrite Nat.mul_0_r. cbn [Nat.add Z.of_nat]. rewrite !Z.mul_0_r. auto.
  - replace (fper F * S q + a)%nat with (fper F + (fper F * q + a))%nat by lia. rewrite wn_add, Pn_add, Tn_add, H1, H2, H3, I1, I2, I3. split; [reflexivity|]. split; lia.
Qed.
Lemma fsplit F u : exists q a, u = (fper F * q + a)%nat /\ (a < fper F)%nat.
Proof. exists (u / fper F)%nat, (u mod fper F)%nat. assert (fper F <> 0)%nat by (destruct F as [|[|F]]; discriminate). split; [apply Nat.div_mod; assumption|apply Nat.mod_upper_bound; assumption]. Qed.

Definition okb (w : word) : bool :=
  match a_w (act w) with [] => false | _ => true end && negb (a_pass (act w) && a_take (act w)) &&
  Nat.eqb (2 * a_out (act w) + ee (a_w (act w))) (1 + ee w).
Lemma okb_ok w : okb w = true -> okst w.
Proof.
  unfold okb, okst, e1. intros H. apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2]. apply Nat.eqb_eq in H3.
  split; [intros E; rewrite E in H1; discriminate|]. split; [|lia]. intros E. rewrite E in H2. destruct (a_take (act w)); [discriminate|reflexivity].
Qed.
Lemma f0_ok F u : okst (wn (f0 F) u).
Proof.
  destruct (fsplit F u) as [q [a [-> Ha]]]. rewrite (proj1 (f0_q F q a)). apply okb_ok.
  assert (forallb (fun a => okb (wn (f0 F) a)) (seq 0 (fper F)) = true) as G by (destruct F as [|[|F]]; vm_compute; reflexivity).
  rewrite forallb_forall in G. apply (G a). apply in_seq. lia.
Qed.

(* ---- small facts on machine integers ---- *)
Lemma sz_inj x y : sz x = sz y -> x = y. Proof. apply Sint63.to_Z_inj. Qed.
Lemma nthi_spec {X} (l : list X) : forall n d, 0 <= sz n -> nthi l n d = nth (Z.to_nat (sz n)) l d.
Proof.
  induction l as [|x l IH]; intros n d H; cbn [nthi]; [destruct (Z.to_nat (sz n)); reflexivity|]. cb. s0.
  destruct (Z.eqb_spec (sz n) 0) as [Q|Q]; [rewrite Q; reflexivity|]. pose proof (sb n).
  assert (sz (n - 1)%sint63 = sz n - 1) as E by (apply s_sub; s0; lia). rewrite IH by lia. rewrite E.
  replace (Z.to_nat (sz n)) with (S (Z.to_nat (sz n - 1))) by lia. reflexivity.
Qed.
Lemma count_spec f l : Z.of_nat (length l) <= 100000 -> sz (count f l) = Z.of_nat (length (filter f l)).
Proof.
  unfold count. intros H. assert (forall s, 0 <= sz s -> sz s + Z.of_nat (length l) <= 1000000 -> sz (fold_left (fun s x => if f x then (s + 1)%sint63 else s) l s) = sz s + Z.of_nat (length (filter f l))) as G.
  { clear H. induction l as [|x l IH]; intros s H1 H2; cbn [fold_left filter length] in *; [lia|]. destruct (f x); [|apply IH; lia].
    assert (sz (s + 1)%sint63 = sz s + 1) as E by (apply s_add; s0; lia). rewrite IH by lia. cbn [length]. lia. }
  rewrite G by (s0; lia). s0. lia.
Qed.

(* ---- the table entry of a word ---- *)
Fixpoint lweq (a b : list word) := match a, b with [], [] => true | x :: a, y :: b => weq x y && lweq a b | _, _ => false end.
Lemma weq_ok a : forall b, weq a b = true -> a = b.
Proof. induction a as [|x a IH]; destruct b as [|y b]; cbn; try discriminate; [reflexivity|]. destruct (Nat.eqb_spec x y); [|discriminate]. intros H. subst. f_equal. apply IH, H. Qed.
Lemma lweq_ok a : forall b, lweq a b = true -> a = b.
Proof. induction a as [|x a IH]; destruct b as [|y b]; cbn; try discriminate; [reflexivity|]. intros H. apply andb_prop in H as [H1 H2]. f_equal; [apply weq_ok|apply IH]; assumption. Qed.
Fixpoint ztq (a b : list (Z * Z)) := match a, b with [], [] => true | (x, y) :: a, (z, t) :: b => Z.eqb x z && Z.eqb y t && ztq a b | _, _ => false end.
Lemma ztq_ok a : forall b, ztq a b = true -> a = b.
Proof. induction a as [|[x y] a IH]; destruct b as [|[z t] b]; cbn; try discriminate; [reflexivity|]. intros H. apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2]. apply Z.eqb_eq in H1, H2. subst. f_equal. apply IH, H3. Qed.

Definition tkl (w : word) (N : nat) : list nat := filter (fun n => a_take (act (wn w n))) (seq 0 N).
Definition pst (w : word) (p : prof) (n : nat) : bool :=
  okb (wn w n) && weq (nth n (steps p) []) (wn w n) &&
  Z.eqb (Z.of_nat (length (filter (fun x => Z.ltb (sz x) (Z.of_nat n)) (passes p)))) (Pn w n) &&
  Z.eqb (Z.of_nat (length (filter (fun x => Z.ltb (sz x) (Z.of_nat n)) (map fst (takes p))))) (Tn w n).
Definition pps (w : word) (p : prof) (k : nat) : bool :=
  let n := sz (nth k (passes p) 0%sint63) in
  Z.leb 0 n && Z.ltb n (sz (nu p)) && a_pass (act (wn w (Z.to_nat n))) && Z.eqb (Pn w (Z.to_nat n)) (Z.of_nat k).
Definition prof_ok (w : word) (p : prof) : bool :=
  let N := Z.to_nat (sz (nu p)) in let F := Z.to_nat (sz (fam p)) in let a := Z.to_nat (sz (ia p)) in
  (Z.leb 0 (sz (nu p)) && Z.leb (sz (nu p)) 1000 && Z.leb 0 (sz (fam p)) && Z.leb (sz (fam p)) 2 && Z.leb 0 (sz (ia p)) && Nat.ltb a (fper F)) &&
  (weq (wn w N) (wn (f0 F) a) && Z.eqb (sz (pP p)) (Pn w N) && Z.eqb (sz (pD p)) (Tn w N) && Z.leb (sz (pP p)) 1000 && Z.leb (sz (pD p)) 1000) &&
  (lweq (wfam p) (map (wn (f0 F)) (seq 0 (fper F))) && Z.leb (Z.of_nat (length (passes p))) 1000 && Z.leb (Z.of_nat (length (takes p))) 1000 &&
   weq (nth 0 (steps p) []) w) &&
  (forallb (pst w p) (seq 0 N) && forallb (pps w p) (seq 0 (Z.to_nat (sz (pP p)))) &&
   ztq (map (fun t => (sz (fst t), sz (snd t))) (takes p)) (map (fun n => (Z.of_nat n, 2 * Tn w n - Pn w n)) (tkl w N)) &&
   forallb (fun t => Z.leb (Z.abs (sz (snd t))) 999) (takes p)).

Record PS (w : word) (p : prof) (N F a : nat) : Prop := {
  p_nu : sz (nu p) = Z.of_nat N; p_N : Z.of_nat N <= 1000; p_f : sz (fam p) = Z.of_nat F; p_F : Z.of_nat F <= 2; p_a : sz (ia p) = Z.of_nat a; p_al : (a < fper F)%nat;
  p_w : wn w N = wn (f0 F) a; p_P : sz (pP p) = Pn w N; p_D : sz (pD p) = Tn w N; p_Pb : 0 <= Pn w N <= 1000; p_Db : 0 <= Tn w N <= 1000;
  p_fam : wfam p = map (wn (f0 F)) (seq 0 (fper F)); p_lp : Z.of_nat (length (passes p)) <= 1000; p_lt : Z.of_nat (length (takes p)) <= 1000;
  p_s0 : nth 0 (steps p) [] = w;
  p_st : forall n, (n < N)%nat -> okst (wn w n) /\ nth n (steps p) [] = wn w n /\
     Z.of_nat (length (filter (fun x => Z.ltb (sz x) (Z.of_nat n)) (passes p))) = Pn w n /\
     Z.of_nat (length (filter (fun x => Z.ltb (sz x) (Z.of_nat n)) (map fst (takes p)))) = Tn w n;
  p_ps : forall k, (Z.of_nat k < Pn w N) -> exists n, (n < N)%nat /\ sz (nth k (passes p) 0%sint63) = Z.of_nat n /\ a_pass (act (wn w n)) = true /\ Pn w n = Z.of_nat k;
  p_tk : map (fun t => (sz (fst t), sz (snd t))) (takes p) = map (fun n => (Z.of_nat n, 2 * Tn w n - Pn w n)) (tkl w N);
  p_nd : forall t, In t (takes p) -> Z.abs (sz (snd t)) <= 999 }.

Lemma Pn_nn w n : 0 <= Pn w n. Proof. induction n; cbn [Pn]; [lia|]. destruct (a_pass _); cbn [bz]; lia. Qed.
Lemma Tn_nn w n : 0 <= Tn w n. Proof. induction n; cbn [Tn]; [lia|]. destruct (a_take _); cbn [bz]; lia. Qed.
Lemma prof_ok_PS w p : prof_ok w p = true -> exists N F a, PS w p N F a.
Proof.
  unfold prof_ok. set (N := Z.to_nat (sz (nu p))). set (F := Z.to_nat (sz (fam p))). set (a := Z.to_nat (sz (ia p))). intros H.
  apply andb_prop in H as [H H4]. apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
  apply andb_prop in H1 as [H1 A6]. apply andb_prop in H1 as [H1 A5]. apply andb_prop in H1 as [H1 A4]. apply andb_prop in H1 as [H1 A3]. apply andb_prop in H1 as [A1 A2].
  apply andb_prop in H2 as [H2 B5]. apply andb_prop in H2 as [H2 B4]. apply andb_prop in H2 as [H2 B3]. apply andb_prop in H2 as [B1 B2].
  apply andb_prop in H3 as [H3 C4]. apply andb_prop in H3 as [H3 C3]. apply andb_prop in H3 as [C1 C2].
  apply andb_prop in H4 as [H4 D4]. apply andb_prop in H4 as [H4 D3]. apply andb_prop in H4 as [D1 D2].
  apply Z.leb_le in A1, A2, A3, A4, A5, B4, B5, C2, C3. apply Nat.ltb_lt in A6. apply Z.eqb_eq in B2, B3.
  pose proof (Pn_nn w N). pose proof (Tn_nn w N).
  exists N, F, a. constructor; try lia; try (apply weq_ok; assumption); try (apply lweq_ok; assumption); try (apply ztq_ok; assumption).
  - intros n Hn. rewrite forallb_forall in D1. specialize (D1 n ltac:(apply in_seq; lia)). unfold pst in D1.
    apply andb_prop in D1 as [D1 E4]. apply andb_prop in D1 as [D1 E3]. apply andb_prop in D1 as [E1 E2]. apply Z.eqb_eq in E3, E4.
    split; [apply okb_ok, E1|]. split; [apply weq_ok; assumption|]. split; assumption.
  - intros k Hk. rewrite forallb_forall in D2. specialize (D2 k ltac:(apply in_seq; lia)). unfold pps in D2.
    apply andb_prop in D2 as [D2 E4]. apply andb_prop in D2 as [D2 E3]. apply andb_prop in D2 as [E1 E2]. apply Z.eqb_eq in E4. apply Z.leb_le in E1. apply Z.ltb_lt in E2.
    exists (Z.to_nat (sz (nth k (passes p) 0%sint63))). split; [lia|]. split; [lia|]. split; assumption.
  - intros t Ht. rewrite forallb_forall in D4. specialize (D4 t Ht). apply Z.leb_le in D4. exact D4.
Qed.

Section It.
Variables (w : word) (p : prof) (N F a : nat).
Hypothesis HP : PS w p N F a.
Lemma orb u : wn w (N + u) = wn (f0 F) (a + u) /\ Pn w (N + u) = Pn w N - Pn (f0 F) a + Pn (f0 F) (a + u) /\ Tn w (N + u) = Tn w N - Tn (f0 F) a + Tn (f0 F) (a + u).
Proof. rewrite !wn_add, !Pn_add, !Tn_add, (p_w _ _ _ _ _ HP). split; [reflexivity|]. split; lia. Qed.
Lemma prof_good n : okst (wn w n).
Proof.
  destruct (Nat.lt_ge_cases n N) as [H|H]; [apply (p_st _ _ _ _ _ HP n H)|]. replace n with (N + (n - N))%nat by lia.
  rewrite (proj1 (orb _)). apply f0_ok.
Qed.
End It.

(* the trie *)
Fixpoint tall (f : word -> prof -> bool) (w : word) (t : trie) : bool :=
  let '(TN v l) := t in match v with Some p => f (rev w) p | None => true end &&
  (fix go l := match l with [] => true | (b, t') :: l => tall f (b :: w) t' && go l end) l.
Lemma tall_get f w' : forall w t p, tall f w t = true -> tget t w' = Some p -> f (rev w ++ w') p = true.
Proof.
  induction w' as [|a w' IH]; intros w [v l] p H G; cbn [tget] in G; cbn [tall] in H; apply andb_prop in H as [H1 H2].
  - subst v. rewrite app_nil_r. exact H1.
  - induction l as [|[b t'] l IHl]; [discriminate G|]. apply andb_prop in H2 as [H2 H3]. destruct (Nat.eqb_spec a b) as [<-|_].
    + specialize (IH _ _ _ H2 G). cbn [rev] in IH. rewrite <- app_assoc in IH. exact IH.
    + apply IHl; assumption.
Qed.
Lemma tab_ok w p : tget tab w = Some p -> exists N F a, PS w p N F a.
Proof. intros H. apply prof_ok_PS. apply (tall_get prof_ok w [] tab p); [vm_compute; reflexivity|exact H]. Qed.
End Prof.

(** * One item *)
Module Item.
Import List Arith ZArith Znumtheory Lia Bool PrimInt63 Uint63 Sint63. Import ListNotations.
Import Word Mach Num Visit Prof.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Local Open Scope Z_scope.
Ltac closed x := tryif (match x with context [?v] => is_var v end) then fail else idtac.
Ltac lit := repeat match goal with
  | |- context [Sint63.to_Z ?x] => closed x; let v := eval vm_compute in (Sint63.to_Z x) in progress change (Sint63.to_Z x) with v
  | H : context [Sint63.to_Z ?x] |- _ => closed x; let v := eval vm_compute in (Sint63.to_Z x) in progress change (Sint63.to_Z x) with v in H end.

Lemma int_of n x : sz x = Z.of_nat n -> x = Uint63.of_Z (Z.of_nat n).
Proof. intros H. apply Uint63.to_Z_inj. rewrite Uint63.of_Z_spec, phi_s, H. reflexivity. Qed.
Lemma pi_de F a : Z.of_nat F <= 2 -> (a < fper F)%nat -> forall f x, sz f = Z.of_nat F -> sz x = Z.of_nat a ->
  sz (pi f x) = Pn (f0 F) a /\ sz (de f x) = Tn (f0 F) a.
Proof.
  intros HF Ha f x Hf Hx. apply int_of in Hf, Hx. subst.
  assert (forallb (fun F => forallb (fun a => Z.eqb (sz (pi (Uint63.of_Z (Z.of_nat F)) (Uint63.of_Z (Z.of_nat a)))) (Pn (f0 F) a) &&
     Z.eqb (sz (de (Uint63.of_Z (Z.of_nat F)) (Uint63.of_Z (Z.of_nat a)))) (Tn (f0 F) a)) (seq 0 (fper F))) [0;1;2]%nat = true) as G by (vm_compute; reflexivity).
  rewrite forallb_forall in G. specialize (G F ltac:(cbn; lia)). cbv beta in G. rewrite forallb_forall in G. specialize (G a ltac:(apply in_seq; lia)).
  cbv beta in G. apply andb_prop in G as [G1 G2]. apply Z.eqb_eq in G1, G2. split; assumption.
Qed.
Lemma f0_small F a : Z.of_nat F <= 2 -> (a < fper F)%nat -> 0 <= Pn (f0 F) a <= 3 /\ 0 <= Tn (f0 F) a <= 3.
Proof.
  intros HF Ha.
  assert (forallb (fun F => forallb (fun a => Z.leb 0 (Pn (f0 F) a) && Z.leb (Pn (f0 F) a) 3 && Z.leb 0 (Tn (f0 F) a) && Z.leb (Tn (f0 F) a) 3) (seq 0 (fper F))) [0;1;2]%nat = true) as G by (vm_compute; reflexivity).
  rewrite forallb_forall in G. specialize (G F ltac:(cbn; lia)). cbv beta in G. rewrite forallb_forall in G. specialize (G a ltac:(apply in_seq; lia)).
  cbv beta in G. rewrite !andb_true_iff, !Z.leb_le in G. lia.
Qed.
Lemma fper_12 F : (fper F <= 12)%nat. Proof. destruct F as [|[|F]]; cbn; lia. Qed.

(* the families, phase by phase *)
Definition ph (F b : nat) : bool * bool * Z * Z := (a_take (act (wn (f0 F) b)), a_pass (act (wn (f0 F) b)), Pn (f0 F) b, Tn (f0 F) b).

Section Env.
Variables Y k0 : Z.
Notation nv := (Num.nv Y k0).

Record IT (it : item) (i : sit) (N F a : nat) : Prop := {
  i_ps : PS (sw i) (ip it) N F a;
  i_r : nv (r0 it) (sr i); i_l : nv (l0 it) (sl i); i_c : nv (Mach.c0 it) (sc i);
  i_rz : nv (rz it) (sr i + Z.of_nat N - Z.of_nat a);
  i_lz : nv (lz it) (sl i + Pn (sw i) N - Pn (f0 F) a);
  i_cz : nv (cz it) (sc i + Pn (sw i) N - 2 * Tn (sw i) N - Pn (f0 F) a + 2 * Tn (f0 F) a) }.

Lemma nv_eq x v v' : nv x v -> v = v' -> nv x v'. Proof. intros H <-. exact H. Qed.

Lemma mkitem_IT e p w vr vl vc r l c N F a : PS w p N F a -> nv r vr -> nv l vl -> nv c vc -> IT (mkitem e p r l c) (SI w vr vl vc) N F a.
Proof.
  intros HP Hr Hl Hc. destruct (pi_de F a (p_F _ _ _ _ _ HP) (p_al _ _ _ _ _ HP) _ _ (p_f _ _ _ _ _ HP) (p_a _ _ _ _ _ HP)) as [E1 E2].
  destruct (f0_small F a (p_F _ _ _ _ _ HP) (p_al _ _ _ _ _ HP)) as [B1 B2].
  pose proof (p_nu _ _ _ _ _ HP). pose proof (p_N _ _ _ _ _ HP). pose proof (p_a _ _ _ _ _ HP). pose proof (p_al _ _ _ _ _ HP). pose proof (fper_12 F).
  pose proof (p_P _ _ _ _ _ HP) as EP. pose proof (p_D _ _ _ _ _ HP) as ED. pose proof (p_Pb _ _ _ _ _ HP). pose proof (p_Db _ _ _ _ _ HP).
  unfold mkitem. constructor; cbn [ip Mach.r0 l0 Mach.c0 rz lz cz sw sr sl sc]; try assumption.
  - eapply nv_eq; [apply addk_spec, Hr|]. rewrite s_sub by lia. lia.
  - eapply nv_eq; [apply addk_spec, Hl|]. rewrite s_sub by lia. lia.
  - eapply nv_eq; [apply addk_spec, Hc|].
    assert (sz (2 * pD p)%sint63 = 2 * sz (pD p)) as Q1 by (rewrite s_mul; lit; lia).
    assert (sz (2 * de (fam p) (ia p))%sint63 = 2 * sz (de (fam p) (ia p))) as Q2 by (rewrite s_mul; lit; lia).
    assert (sz (pP p - 2 * pD p)%sint63 = sz (pP p) - 2 * sz (pD p)) as Q3 by (rewrite s_sub; rewrite Q1; lia).
    assert (sz (pP p - 2 * pD p - pi (fam p) (ia p))%sint63 = sz (pP p) - 2 * sz (pD p) - sz (pi (fam p) (ia p))) as Q4 by (rewrite s_sub; rewrite Q3; lia).
    rewrite s_add; rewrite Q4, Q2; lia.
Qed.

(* the orbit after the transient *)
Lemma late i p N F a x : PS (sw i) p N F a -> sr i + Z.of_nat N <= x ->
  exists u, x = sr i + Z.of_nat N - Z.of_nat a + Z.of_nat u /\ (a <= u)%nat /\ wat i x = wn (f0 F) u /\
    lat i x = sl i + Pn (sw i) N - Pn (f0 F) a + Pn (f0 F) u /\
    cat i x = sc i + Pn (sw i) N - 2 * Tn (sw i) N - Pn (f0 F) a + 2 * Tn (f0 F) a + Pn (f0 F) u - 2 * Tn (f0 F) u.
Proof.
  intros HP Hx. set (d := Z.to_nat (x - sr i - Z.of_nat N)). exists (a + d)%nat. split; [lia|]. split; [lia|].
  assert (ix i x = (N + d)%nat) as E by (unfold ix; lia). unfold wat, lat, cat. rewrite E.
  destruct (orb _ _ _ _ _ HP d) as [H1 [H2 H3]]. rewrite H1, H2, H3. split; [reflexivity|]. split; lia.
Qed.
Lemma win i x N : sr i <= x < sr i + Z.of_nat N -> exists n, (n < N)%nat /\ x = sr i + Z.of_nat n /\ ix i x = n.
Proof. intros H. exists (Z.to_nat (x - sr i)). unfold ix. lia. Qed.

Variable cx : ctx.
Hypothesis Hcx : cxok Y k0 cx.

Lemma filt (l : list int) (n : int) k : sz n = Z.of_nat k -> filter (fun x => (x <? n)%sint63) l = filter (fun x => Z.ltb (sz x) (Z.of_nat k)) l.
Proof. intros H. apply filter_ext. intros x. rewrite lt_c, H. reflexivity. Qed.

Lemma state_ok it i N F a r x w l c : IT it i N F a -> nv r x -> sr i <= x -> state cx it r = Some (w, l, c) ->
  w = wat i x /\ nv l (lat i x) /\ nv c (cat i x).
Proof.
  intros HI Hr Hx. pose proof (i_ps _ _ _ _ _ HI) as HP. pose proof (p_nu _ _ _ _ _ HP) as En. pose proof (p_N _ _ _ _ _ HP) as BN.
  pose proof (p_f _ _ _ _ _ HP) as Ef. pose proof (p_F _ _ _ _ _ HP) as BF.
  unfold state. assert (sr i + Z.of_nat N <= x -> state_tail it r = Some (w, l, c) -> w = wat i x /\ nv l (lat i x) /\ nv c (cat i x)) as T.
  { clear Hx. intros Hx. destruct (late i _ N F a x HP Hx) as [u [Eu [Hu [-> [-> ->]]]]]. unfold state_tail.
    pose proof (nsub_spec Y k0 _ _ _ _ Hr (i_rz _ _ _ _ _ HI)) as Hu'. set (un := nsub r (rz it)) in *.
    assert (nv un (Z.of_nat u)) as HU by (eapply nv_eq; [exact Hu'|lia]). clear Hu'.
    pose proof (i_lz _ _ _ _ _ HI) as HL. pose proof (i_cz _ _ _ _ _ HI) as HC.
    set (LZ := sl i + Pn (sw i) N - Pn (f0 F) a) in *. set (CZ := sc i + Pn (sw i) N - 2 * Tn (sw i) N - Pn (f0 F) a + 2 * Tn (f0 F) a) in *.
    destruct (fsplit F u) as [q [b [-> Hb]]]. destruct (f0_q F q b) as [-> [-> ->]].
    pose proof (p_fam _ _ _ _ _ HP) as Ew. pose proof (fper_12 F) as F12. destruct (f0_small F b BF Hb) as [Bp Bt].
    assert (forall x, sz x = Z.of_nat b -> nthi (wfam (ip it)) x [] = wn (f0 F) b) as Hw.
    { intros y Hy. rewrite nthi_spec by lia. rewrite Hy, Nat2Z.id, Ew. rewrite nth_indep with (d' := wn (f0 F) 0) by (rewrite length_map, length_seq; lia).
      rewrite map_nth, seq_nth by lia. reflexivity. }
    assert (forall y, sz y = Z.of_nat b -> sz (0 - y)%sint63 = - Z.of_nat b) as Hneg by (intros y Hy; rewrite s_sub; lit; lia).
    cbv zeta. rewrite !eq_c, Ef. lit.
    destruct (Z.eqb_spec (Z.of_nat F) 2) as [F2|F2].
    - assert (F = 2%nat) by lia. subst F. cbn [fper] in *.
      destruct (nmod6_spec Y k0 _ _ HU) as [Q|Q]; rewrite Q; [cbn; discriminate|].
      assert (Z.of_nat (6 * q + b) mod 6 = Z.of_nat b) as Eb by (symmetry; apply Z.mod_unique with (q := Z.of_nat q); lia). rewrite Eb in Q |- *.
      destruct (Z.eqb_spec (Z.of_nat b) 99); [lia|].
      pose proof (addk_spec Y k0 _ (0 - nmod6 un)%sint63 _ HU) as HW. rewrite (Hneg _ Q) in HW.
      set (wn' := addk un (0 - nmod6 un)%sint63) in *.
      destruct (Z.eqb_spec (sz (nmod3 wn')) 0) as [R|R]; [|discriminate]. intros E. injection E as <- <- <-.
      split; [apply Hw, Q|]. destruct (pi_de 2 b BF Hb _ _ Ef Q) as [P1 P2]. unfold fP, fT.
      assert (Pn (f0 2) b = 0) as P0. { clear - Hb. do 6 (destruct b as [|b]; [vm_compute; reflexivity|]). lia. }
      split; [eapply nv_eq; [exact HL|lia]|].
      destruct (ndiv3_spec Y k0 _ _ HW R) as [z [Ez Hz]].
      eapply nv_eq; [apply addk_spec, nsub_spec; [exact HC|exact Hz]|].
      assert (sz (2 * de (fam (ip it)) (nmod6 un))%sint63 = 2 * Tn (f0 2) b) as Q2 by (rewrite s_mul; rewrite P2; lit; lia).
      rewrite s_sub; rewrite Q2; lit; lia.
    - assert (exists A, A = Z.of_nat b /\ (fper F * q = 4 * (if Z.eqb (Z.of_nat F) 0 then 3 * q else q))%nat /\ fP F = (if Z.eqb (Z.of_nat F) 0 then 3 else 1) /\ fT F = fP F /\
         (sz (if Z.eqb (Z.of_nat F) 0 then nmod12 un else if Z.eqb (sz (nmod4 un)) 9 then 99%sint63 else nmod4 un) = 99 \/
          sz (if Z.eqb (Z.of_nat F) 0 then nmod12 un else if Z.eqb (sz (nmod4 un)) 9 then 99%sint63 else nmod4 un) = Z.of_nat b)) as [A [EA [Eq [EP [ET Q]]]]].
      { exists (Z.of_nat b). split; [reflexivity|]. destruct F as [|[|F]]; [| |lia]; cbn [fper] in *; cbn [Z.of_nat Z.eqb fP fT].
        - split; [lia|]. split; [reflexivity|]. split; [reflexivity|]. destruct (nmod12_spec Y k0 _ _ HU) as [Q|Q]; [left; exact Q|right]. rewrite Q.
          symmetry. apply Z.mod_unique with (q := Z.of_nat q); lia.
        - split; [lia|]. split; [reflexivity|]. split; [reflexivity|]. destruct (Z.eqb_spec (sz (nmod4 un)) 9) as [Q|Q]; [left; reflexivity|right].
          destruct (nmod4_spec Y k0 _ _ HU) as [Q'|Q']; [lia|]. rewrite Q'. symmetry. apply Z.mod_unique with (q := Z.of_nat q); lia. }
      set (an := if Z.eqb (Z.of_nat F) 0 then nmod12 un else if Z.eqb (sz (nmod4 un)) 9 then 99%sint63 else nmod4 un) in *. rewrite le_c. lit.
      destruct (Z.leb_spec 12 (sz an)) as [Q1|Q1]; [discriminate|]. destruct Q as [Q|Q]; [lia|].
      pose proof (addk_spec Y k0 _ (0 - an)%sint63 _ HU) as HW. rewrite (Hneg _ Q) in HW.
      destruct (ndiv4 (addk un (0 - an)%sint63)) as [qn|] eqn:E4; [|discriminate]. intros E. injection E as <- <- <-.
      destruct (ndiv4_spec Y k0 _ _ _ E4 HW) as [z [Ez Hz]].
      split; [apply Hw, Q|]. destruct (pi_de F b BF Hb _ _ Ef Q) as [P1 P2].
      assert (sz (2 * de (fam (ip it)) an)%sint63 = 2 * Tn (f0 F) b) as Q2 by (rewrite s_mul; rewrite P2; lit; lia).
      assert (z = Z.of_nat (if Z.eqb (Z.of_nat F) 0 then 3 * q else q)%nat) as Hz' by lia.
      split.
      + eapply nv_eq; [apply lc1_spec; [exact Hz|exact HL]|]. rewrite P1, Hz', EP. destruct (Z.eqb _ _); lia.
      + eapply nv_eq; [apply lcm1_spec; [exact Hz|exact HC]|]. rewrite s_sub; rewrite Q2, P1; [|lia]. rewrite Hz', ET, EP. destruct (Z.eqb _ _); lia. }
  rewrite eq_c, En. lit. destruct (Z.eqb_spec (Z.of_nat N) 0) as [N0|N0]; [apply T; lia|].
  pose proof (nsmall_spec Y k0 cx Hcx _ _ (nsub_spec Y k0 _ _ _ _ Hr (i_r _ _ _ _ _ HI))) as SM.
  destruct (nsmall cx (nsub r (r0 it))) as [n| |]; [|apply T; lia|discriminate].
  rewrite le_c, En. destruct (Z.leb_spec (Z.of_nat N) (sz n)); [apply T; lia|]. rewrite lt_c. lit. destruct (Z.ltb_spec (sz n) 0); [lia|].
  cbv zeta. intros E. injection E as <- <- <-.
  assert (sz n = Z.of_nat (Z.to_nat (sz n))) as Ek by lia. set (k := Z.to_nat (sz n)) in *.
  destruct (p_st _ _ _ _ _ HP k ltac:(lia)) as [_ [S1 [S2 S3]]].
  assert (ix i x = k) as Ei by (unfold ix; lia). unfold wat, lat, cat. rewrite Ei.
  pose proof (p_lp _ _ _ _ _ HP) as L1. pose proof (p_lt _ _ _ _ _ HP) as L2.
  assert (sz (count (fun x => (x <? n)%sint63) (passes (ip it))) = Pn (sw i) k) as C1 by (rewrite count_spec by lia; rewrite (filt _ _ _ Ek); exact S2).
  assert (sz (count (fun x => (x <? n)%sint63) (map fst (takes (ip it)))) = Tn (sw i) k) as C2 by (rewrite count_spec by (rewrite length_map; lia); rewrite (filt _ _ _ Ek); exact S3).
  split; [rewrite nthi_spec by lia; rewrite Ek, Nat2Z.id; exact S1|].
  assert (Pn (sw i) k <= Z.of_nat (length (passes (ip it)))) as U1 by (rewrite <- S2; apply inj_le, filter_length_le).
  assert (Tn (sw i) k <= Z.of_nat (length (takes (ip it)))) as U2 by (rewrite <- S3; rewrite <- (length_map fst (takes (ip it))); apply inj_le, filter_length_le).
  pose proof (Pn_nn (sw i) k). pose proof (Tn_nn (sw i) k).
  split; [eapply nv_eq; [apply addk_spec, (i_l _ _ _ _ _ HI)|lia]|]. eapply nv_eq; [apply addk_spec, (i_c _ _ _ _ _ HI)|].
  assert (sz (2 * count (fun x => (x <? n)%sint63) (map fst (takes (ip it))))%sint63 = 2 * Tn (sw i) k) as C3 by (rewrite s_mul; rewrite C2; lit; lia).
  rewrite s_sub; rewrite C3, C1; lia.
Qed.

(* small values stay far from the range of machine integers *)
Lemma csmall_bnd a v n : cv a v -> csmall a = Sm n -> Z.abs (sz n) <= 1152921504606846976.
Proof.
  intros Ha H. pose proof (csmall_spec _ _ Ha) as S. rewrite H in S. subst v. destruct a as [d t|]; [|discriminate H].
  destruct Ha as [H1 [H2 H3]]. cbn [csmall] in H. destruct t as [|p c r]; [injection H as <-; lit; lia|]. rewrite lt_c in H. lit.
  destruct (Z.ltb_spec 1 (sz p)) as [Hp|Hp]; [destruct (c <? 0)%sint63; discriminate H|]. clear H.
  assert (dw 2 (D p c r)) as W by (cbn [dw] in H2 |- *; repeat split; try lia; apply H2).
  pose proof (dw_bound _ _ W ltac:(lia)) as B. change (Bp 2) with 1152921504606846976 in B. rewrite H3 in B.
  destruct (p3 d H1) as [[_ Q]|[[_ Q]|[_ Q]]]; rewrite Q in B; lia.
Qed.
Lemma nsmall_bnd x v n : nv x v -> nsmall cx x = Sm n -> Z.abs (sz n) <= 1152921504606846976.
Proof. destruct x as [c|a b c]; [apply csmall_bnd|]. intros _ H. cbn [nsmall] in H. destruct (nsgn cx _) as [[| |]|]; discriminate H. Qed.

(* where the families take and pass *)
Lemma take0 u : a_take (act (wn (f0 0) u)) = true -> exists q, (u = 12 * q)%nat /\ Pn (f0 0) u - 2 * Tn (f0 0) u = - 3 * Z.of_nat q \/
  (u = 12 * q + 1)%nat /\ Pn (f0 0) u - 2 * Tn (f0 0) u = - 3 * Z.of_nat q - 2 \/ (u = 12 * q + 3)%nat /\ Pn (f0 0) u - 2 * Tn (f0 0) u = - 3 * Z.of_nat q - 4.
Proof.
  destruct (fsplit 0 u) as [q [b [-> Hb]]]. destruct (f0_q 0 q b) as [-> [-> ->]]. cbn [fper fP fT] in *. intros E0. exists q. revert E0.
  do 12 (destruct b as [|b]; [match goal with |- a_take ?x = true -> _ => let v := eval vm_compute in (a_take x) in change (a_take x) with v end; intros E; try discriminate E;
    match goal with |- context [Pn (f0 0) ?n] => let v := eval vm_compute in (Pn (f0 0) n) in change (Pn (f0 0) n) with v; let v := eval vm_compute in (Tn (f0 0) n) in change (Tn (f0 0) n) with v end; lia|]). lia.
Qed.
Lemma take1 u : a_take (act (wn (f0 1) u)) = true -> exists q, (u = 4 * q + 2)%nat /\ Pn (f0 1) u - 2 * Tn (f0 1) u = 1 - Z.of_nat q.
Proof.
  destruct (fsplit 1 u) as [q [b [-> Hb]]]. destruct (f0_q 1 q b) as [-> [-> ->]]. cbn [fper fP fT] in *. intros E0. exists q. revert E0.
  do 4 (destruct b as [|b]; [match goal with |- a_take ?x = true -> _ => let v := eval vm_compute in (a_take x) in change (a_take x) with v end; intros E; try discriminate E;
    match goal with |- context [Pn (f0 1) ?n] => let v := eval vm_compute in (Pn (f0 1) n) in change (Pn (f0 1) n) with v; let v := eval vm_compute in (Tn (f0 1) n) in change (Tn (f0 1) n) with v end; lia|]). lia.
Qed.
Lemma take2 u : a_take (act (wn (f0 2) u)) = true -> exists q, (u = 6 * q + 4)%nat /\ Pn (f0 2) u - 2 * Tn (f0 2) u = - 2 * Z.of_nat q.
Proof.
  destruct (fsplit 2 u) as [q [b [-> Hb]]]. destruct (f0_q 2 q b) as [-> [-> ->]]. cbn [fper fP fT] in *. intros E0. exists q. revert E0.
  do 6 (destruct b as [|b]; [match goal with |- a_take ?x = true -> _ => let v := eval vm_compute in (a_take x) in change (a_take x) with v end; intros E; try discriminate E;
    match goal with |- context [Pn (f0 2) ?n] => let v := eval vm_compute in (Pn (f0 2) n) in change (Pn (f0 2) n) with v; let v := eval vm_compute in (Tn (f0 2) n) in change (Tn (f0 2) n) with v end; lia|]). lia.
Qed.
Lemma pass2 u : a_pass (act (wn (f0 2) u)) = false.
Proof.
  destruct (fsplit 2 u) as [q [b [-> Hb]]]. rewrite (proj1 (f0_q 2 q b)). cbn [fper] in Hb. do 6 (destruct b as [|b]; [vm_compute; reflexivity|]). lia.
Qed.

(* the first failing take inside the transient *)
Fixpoint inc (l : list nat) : Prop := match l with [] => True | x :: r => (forall y, In y r -> (x < y)%nat) /\ inc r end.
Lemma inc_tkl w N : inc (tkl w N).
Proof.
  unfold tkl. generalize 0%nat as s. induction N as [|N IH]; intros s; cbn [seq filter]; [exact I|]. destruct (a_take _); [|apply IH].
  split; [|apply IH]. intros y Hy. apply filter_In in Hy as [Hy _]. apply in_seq in Hy. lia.
Qed.
Lemma find_first (c : int) (h : nat -> Z) : Z.abs (sz c) <= 1152921504606846976 -> forall (tk : list (int * int)) (ns : list nat),
  map (fun t => (sz (fst t), sz (snd t))) tk = map (fun n => (Z.of_nat n, h n)) ns -> (forall t, In t tk -> Z.abs (sz (snd t)) <= 999) -> inc ns ->
  match find (fun '(n, nd) => (c - nd <=? 1)%sint63) tk with
  | Some (m, _) => exists n, In n ns /\ sz m = Z.of_nat n /\ forall n', In n' ns -> (n' < n)%nat -> 1 < sz c - h n'
  | None => forall n', In n' ns -> 1 < sz c - h n' end.
Proof.
  intros Hc. induction tk as [|[m nd] tk IH]; intros [|n ns] E B S; try discriminate E; cbn [find]; [intros ? []|].
  cbn [map fst snd] in E. injection E as E1 E2 E3. pose proof (B _ (or_introl eq_refl)) as B1. cbn [snd] in B1.
  rewrite le_c, s_sub by lia. lit. destruct S as [S1 S2]. destruct (Z.leb_spec (sz c - sz nd) 1) as [Q|Q].
  - exists n. split; [left; reflexivity|]. split; [exact E1|]. intros n' [<-|H] L; [lia|]. specialize (S1 _ H). lia.
  - specialize (IH ns E3 (fun t Ht => B t (or_intror Ht)) S2). destruct (find _ tk) as [[m' nd']|].
    + destruct IH as [k [K1 [K2 K3]]]. exists k. split; [right; exact K1|]. split; [exact K2|]. intros n' [<-|H] L; [lia|apply K3; assumption].
    + intros n' [<-|H]; [lia|apply IH, H].
Qed.
Definition quiet (i : sit) (lo hi : Z) : Prop := forall x, lo <= x < hi -> (tkat i x && (cat i x <=? 1)) = false.

Lemma own_tab_ok it i N F a : IT it i N F a -> (takes (ip it) = [] \/ nsmall cx (Mach.c0 it) <> Bad) ->
  match own_tab cx it with
  | Some d => exists dv, nv d dv /\ sr i <= dv /\ quiet i (sr i) dv
  | None => quiet i (sr i) (sr i + Z.of_nat N) end.
Proof.
  intros HI HB. pose proof (i_ps _ _ _ _ _ HI) as HP. pose proof (p_tk _ _ _ _ _ HP) as TK. pose proof (p_nd _ _ _ _ _ HP) as ND.
  assert (forall hi, hi <= sr i + Z.of_nat N -> (forall n', In n' (tkl (sw i) N) -> sr i + Z.of_nat n' < hi -> 1 < sc i - (2 * Tn (sw i) n' - Pn (sw i) n')) -> quiet i (sr i) hi) as G.
  { intros hi Hh H x Hx. destruct (win i x N ltac:(lia)) as [n [Hn [Ex Ei]]]. unfold tkat, wat, cat. rewrite Ei. destruct (a_take (act (wn (sw i) n))) eqn:Et; [|reflexivity].
    cbn [andb]. apply Z.leb_gt. specialize (H n ltac:(apply filter_In; split; [apply in_seq; lia|exact Et]) ltac:(lia)). lia. }
  unfold own_tab. destruct (takes (ip it)) as [|t tk] eqn:Etk.
  - apply G; [lia|]. intros n' Hn'. destruct (tkl (sw i) N); [destruct Hn'|discriminate TK].
  - destruct HB as [HB|HB]; [discriminate HB|]. pose proof (nsmall_spec Y k0 cx Hcx _ _ (i_c _ _ _ _ _ HI)) as SM.
    assert (forall n', In n' (tkl (sw i) N) -> Z.abs (2 * Tn (sw i) n' - Pn (sw i) n') <= 999) as BT.
    { intros n' Hn'. assert (In (Z.of_nat n', 2 * Tn (sw i) n' - Pn (sw i) n') (map (fun t => (sz (fst t), sz (snd t))) (t :: tk))) as Q.
      { rewrite TK. apply (in_map (fun n => (Z.of_nat n, 2 * Tn (sw i) n - Pn (sw i) n))), Hn'. }
      apply in_map_iff in Q as [t' [Q1 Q2]]. apply (f_equal snd) in Q1. cbn [snd] in Q1. rewrite <- Q1. apply ND, Q2. }
    destruct (nsmall cx (Mach.c0 it)) as [c| |] eqn:Ec; [| |congruence].
    + pose proof (nsmall_bnd _ _ _ (i_c _ _ _ _ _ HI) Ec) as BD.
      pose proof (find_first c (fun n => 2 * Tn (sw i) n - Pn (sw i) n) BD (t :: tk) (tkl (sw i) N) TK ND (inc_tkl _ _)) as FF.
      destruct (find _ (t :: tk)) as [[m nd]|].
      * destruct FF as [n [F1 [F2 F3]]]. exists (sr i + Z.of_nat n). split; [eapply nv_eq; [apply addk_spec, (i_r _ _ _ _ _ HI)|lia]|]. split; [lia|].
        apply filter_In in F1 as [F1 _]. apply in_seq in F1. apply G; [lia|]. intros n' H1 H2. rewrite SM. apply F3; [exact H1|lia].
      * apply G; [lia|]. intros n' H1 _. rewrite SM. apply FF, H1.
    + apply G; [lia|]. intros n' H1 _. specialize (BT n' H1). lia.
Qed.

Lemma own_ok it i N F a d : IT it i N F a -> own cx it = Some d -> exists dv, nv d dv /\ sr i <= dv /\ quiet i (sr i) dv.
Proof.
  intros HI. pose proof (i_ps _ _ _ _ _ HI) as HP. pose proof (own_tab_ok _ _ _ _ _ HI) as W. pose proof (p_al _ _ _ _ _ HP) as Ha. pose proof (fper_12 F) as F12.
  pose proof (p_f _ _ _ _ _ HP) as Ef. pose proof (p_F _ _ _ _ _ HP) as BF. pose proof (p_a _ _ _ _ _ HP) as Ea. pose proof (i_rz _ _ _ _ _ HI) as HR. pose proof (i_cz _ _ _ _ _ HI) as HC.
  set (RZ := sr i + Z.of_nat N - Z.of_nat a) in *. set (CZ := sc i + Pn (sw i) N - 2 * Tn (sw i) N - Pn (f0 F) a + 2 * Tn (f0 F) a) in *.
  assert (forall dv, quiet i (sr i) (sr i + Z.of_nat N) ->
    (forall u, (a <= u)%nat -> RZ + Z.of_nat u < dv -> a_take (act (wn (f0 F) u)) = true -> 1 < CZ + (Pn (f0 F) u - 2 * Tn (f0 F) u)) -> quiet i (sr i) dv) as G.
  { intros dv Q H x Hx. destruct (Z.lt_ge_cases x (sr i + Z.of_nat N)) as [L|L]; [apply Q; lia|].
    destruct (late i _ N F a x HP L) as [u [Eu [Hu [E1 [_ E3]]]]]. unfold tkat. rewrite E1, E3. destruct (a_take (act (wn (f0 F) u))) eqn:Et; [|reflexivity]. cbn [andb]. apply Z.leb_gt.
    specialize (H u Hu ltac:(unfold RZ; lia) Et). unfold CZ in H. lia. }
  unfold own. intros E.
  assert (takes (ip it) = [] \/ nsmall cx (Mach.c0 it) <> Bad) as HB.
  { destruct (takes (ip it)); [left; reflexivity|right]. destruct (nsmall cx (Mach.c0 it)); [discriminate|discriminate|discriminate E]. }
  specialize (W HB).
  assert (match own_tab cx it with Some r => Some r | None =>
    let f := fam (ip it) in let a := ia (ip it) in
    if (f =? 0)%sint63 then match nsmall cx (cz it) with
      | Bad => None
      | Sm c => if (c <=? 5)%sint63 then
          match find (fun '(h, nd) => (a <=? h)%sint63 &&& (c - nd <=? 1)%sint63) [(0,0);(1,2);(3,4)]%sint63 with
          | Some (h, _) => Some (addk (rz it) h)
          | None => Some (addk (rz it) (12 + (if c <=? 4 then 0 else 1))%sint63) end
        else let m := nmod3 (cz it) in if (m =? 9)%sint63 then None else let s := pmod (5 - m) 3 in let rem := (5 - s)%sint63 in
          Some (sh 1 (cz it) (rz it) (4 * (s - 5) + (if rem <=? 3 then 1 else 3))%sint63)
      | Big => let m := nmod3 (cz it) in
          if (m =? 9)%sint63 then Some (sh 1 (cz it) (rz it) (-17)%sint63) else
          let s := pmod (5 - m) 3 in let rem := (5 - s)%sint63 in
          Some (sh 1 (cz it) (rz it) (4 * (s - 5) + (if rem <=? 3 then 1 else 3))%sint63) end
    else if (f =? 1)%sint63 then match nsgn cx (cz it) with
      | Some Lt => Some (addk (rz it) (if 2 <? a then 6 else 2)%sint63)
      | Some Eq => Some (addk (rz it) (if 2 <? a then 6 else 2)%sint63)
      | Some Gt => Some (sh 1 (cz it) (rz it) 2)
      | None => None end
    else let m := nmod2 (cz it) in if (m =? 9)%sint63 then None else
      let q2 := addk (cz it) (0 - m)%sint63 in
      match nsgn cx q2 with
      | Some Gt => Some (lc 3 0 q2 (rz it) 4)
      | Some _ => Some (addk (rz it) (if 4 <? a then 10 else 4)%sint63)
      | None => None end end = Some d) as E'.
  { destruct (takes (ip it)); [exact E|]. destruct (nsmall cx (Mach.c0 it)); [exact E|exact E|discriminate E]. }
  clear E. destruct (own_tab cx it) as [r|]; [injection E' as <-; exact W|].
  cbv zeta in E'. rewrite !eq_c in E'. rewrite Ef in E'. lit.
  assert (forall m, sz m = CZ mod 3 -> exists s, 0 <= s <= 2 /\ (CZ - 5 + s) mod 3 = 0 /\
     sz (4 * (pmod (5 - m) 3 - 5) + (if (5 - pmod (5 - m) 3 <=? 3) then 1 else 3))%sint63 = 4 * (s - 5) + (if Z.leb (5 - s) 3 then 1 else 3)) as M3.
  { intros m Hm. pose proof (Z.mod_pos_bound CZ 3 ltac:(lia)) as MB. pose proof (Z.div_mod CZ 3 ltac:(lia)) as DM.
    assert (m = 0 \/ m = 1 \/ m = 2)%sint63 as [Q|[Q|Q]]; [| subst m..].
    { assert (sz m = 0 \/ sz m = 1 \/ sz m = 2) as [Q|[Q|Q]] by lia; [left|right; left|right; right]; apply sz_inj; rewrite Q; reflexivity. }
    - exists 2. lit. split; [lia|]. split; [|vm_compute; reflexivity]. symmetry. apply Z.mod_unique with (q := CZ / 3 - 1); lia.
    - exists 1. lit. split; [lia|]. split; [|vm_compute; reflexivity]. symmetry. apply Z.mod_unique with (q := CZ / 3 - 1); lia.
    - exists 0. lit. split; [lia|]. split; [|vm_compute; reflexivity]. symmetry. apply Z.mod_unique with (q := CZ / 3 - 1); lia. }
  destruct (Z.eqb_spec (Z.of_nat F) 0) as [F0|F0]; [|destruct (Z.eqb_spec (Z.of_nat F) 1) as [F1|F1]].
  - assert (F = 0%nat) by lia. subst F. cbn [fper] in *.
    assert (forall s k, 0 <= s <= 2 -> (CZ - 5 + s) mod 3 = 0 -> 5 < CZ -> nv (sh 1 (cz it) (rz it) k) (4 * CZ + RZ + sz k) -> sz k <= 4 * (s - 5) + (if Z.leb (5 - s) 3 then 1 else 3) -> sr i <= 4 * CZ + RZ + sz k ->
       exists dv, nv (sh 1 (cz it) (rz it) k) dv /\ sr i <= dv /\ quiet i (sr i) dv) as GB.
    { intros s k Hs Hm HCZ Hv Hk Hsr. eexists. split; [exact Hv|]. split; [exact Hsr|]. apply G; [exact W|]. intros u Hu Hlt Ht. pose proof (Z.div_mod (CZ - 5 + s) 3 ltac:(lia)) as DM. rewrite Hm in DM.
      destruct (Z.leb_spec (5 - s) 3); destruct (take0 u Ht) as [q [[-> ->] | [[-> ->] | [-> ->]]]]; lia. }
    pose proof (nsmall_spec Y k0 cx Hcx _ _ HC) as SM.
    assert (forall k, nv (sh 1 (cz it) (rz it) k) (4 * CZ + RZ + sz k)) as HS.
    { intros k. pose proof (sh_spec Y k0 1 _ _ k _ _ HC HR ltac:(lit; lia)) as Q. lit. change (4 ^ 1) with 4 in Q. exact Q. }
    destruct (nsmall cx (cz it)) as [c| |] eqn:Ec; [| |discriminate E'].
    + pose proof (nsmall_bnd _ _ _ HC Ec) as BC. rewrite le_c in E'. lit. destruct (Z.leb_spec (sz c) 5) as [C5|C5].
      * assert (forall h nd dv, (ia (ip it) <=? h)%sint63 = Z.leb (Z.of_nat a) (sz h) /\ (Z.abs (sz nd) <= 4 -> (c - nd <=? 1)%sint63 = Z.leb (sz c - sz nd) 1) /\ nv (addk (rz it) h) (RZ + sz h) /\ dv = dv :> Z) as K.
        { intros h nd dv. split; [rewrite le_c, Ea; reflexivity|]. split; [intros Hn; rewrite le_c, s_sub by lia; reflexivity|]. split; [apply addk_spec, HR|reflexivity]. }
        cbn [find] in E'. rewrite (proj1 (K 0%sint63 0%sint63 0)), (proj1 (K 1%sint63 0%sint63 0)), (proj1 (K 3%sint63 0%sint63 0)) in E'.
        rewrite (proj1 (proj2 (K 0%sint63 0%sint63 0)) ltac:(lit; lia)), (proj1 (proj2 (K 0%sint63 2%sint63 0)) ltac:(lit; lia)), (proj1 (proj2 (K 0%sint63 4%sint63 0)) ltac:(lit; lia)) in E'. lit.
        rewrite le_c in E'. lit.
        assert (exists h, d = addk (rz it) h /\ Z.of_nat a <= sz h /\ (forall u, (a <= u)%nat -> Z.of_nat u < sz h -> a_take (act (wn (f0 0) u)) = true -> 1 < CZ + (Pn (f0 0) u - 2 * Tn (f0 0) u))) as [h [-> [Hah Hh]]].
        { destruct (Z.leb_spec (Z.of_nat a) 0); destruct (Z.leb_spec (sz c - 0) 1); [|destruct (Z.leb_spec (Z.of_nat a) 1); destruct (Z.leb_spec (sz c - 2) 1);
            [|destruct (Z.leb_spec (Z.of_nat a) 3); destruct (Z.leb_spec (sz c - 4) 1); [|destruct (Z.leb_spec (sz c) 4)..]..]..]; injection E' as <-; eexists; (split; [reflexivity|]); (split; [lit; lia|]);
            intros u Hu Hlt Ht; lit; destruct (take0 u Ht) as [q [[-> ->] | [[-> ->] | [-> ->]]]]; lia. }
        exists (RZ + sz h). split; [apply addk_spec, HR|]. split; [unfold RZ; lia|]. apply G; [exact W|]. intros u Hu Hlt Ht. apply Hh; [exact Hu|lia|exact Ht].
      * destruct (nmod3_spec Y k0 _ _ HC) as [Q|Q]; rewrite Q in E'; [discriminate E'|]. pose proof (Z.mod_pos_bound CZ 3 ltac:(lia)). destruct (Z.eqb_spec (CZ mod 3) 9); [lia|].
        injection E' as <-. destruct (M3 _ Q) as [s [S1 [S2 S3]]]. apply (GB s); [exact S1|exact S2|lia|apply HS|rewrite S3; lia|rewrite S3; pose proof (Z.div_mod (CZ - 5 + s) 3 ltac:(lia)) as DM; rewrite S2 in DM; unfold RZ; destruct (Z.leb_spec (5 - s) 3); lia].
    + destruct (nmod3_spec Y k0 _ _ HC) as [Q|Q]; rewrite Q in E'.
      * injection E' as <-. pose proof (Z.mod_pos_bound (5 - CZ) 3 ltac:(lia)). apply (GB ((5 - CZ) mod 3)); [lia| |lia|apply HS|lit; destruct (Z.leb_spec (5 - (5 - CZ) mod 3) 3); lia|lit; unfold RZ; lia].
        pose proof (Z.div_mod (5 - CZ) 3 ltac:(lia)). symmetry. apply Z.mod_unique with (q := - ((5 - CZ) / 3)); lia.
      * pose proof (Z.mod_pos_bound CZ 3 ltac:(lia)). destruct (Z.eqb_spec (CZ mod 3) 9); [lia|].
        injection E' as <-. destruct (M3 _ Q) as [s [S1 [S2 S3]]]. apply (GB s); [exact S1|exact S2|lia|apply HS|rewrite S3; lia|rewrite S3; pose proof (Z.div_mod (CZ - 5 + s) 3 ltac:(lia)) as DM; rewrite S2 in DM; unfold RZ; destruct (Z.leb_spec (5 - s) 3); lia].
  - assert (F = 1%nat) by lia. subst F. cbn [fper] in *. rewrite lt_c, Ea in E'. lit. pose proof (nsgn_spec Y k0 cx Hcx _ _ HC) as SG.
    assert (CZ <= 0 -> Some (addk (rz it) (if Z.ltb 2 (Z.of_nat a) then 6 else 2)%sint63) = Some d -> exists dv, nv d dv /\ sr i <= dv /\ quiet i (sr i) dv) as K.
    { intros HZ Q. injection Q as <-. exists (RZ + (if Z.ltb 2 (Z.of_nat a) then 6 else 2)). split; [eapply nv_eq; [apply addk_spec, HR|destruct (Z.ltb _ _); reflexivity]|]. split; [unfold RZ; destruct (Z.ltb_spec 2 (Z.of_nat a)); lia|].
      apply G; [exact W|]. intros u Hu Hlt Ht. destruct (take1 u Ht) as [q [-> ->]]. destruct (Z.ltb_spec 2 (Z.of_nat a)); lia. }
    destruct (nsgn cx (cz it)) as [[| |]|]; cbn [cmpP] in SG; [apply K; [lia|exact E']|apply K; [lia|exact E']| |discriminate E'].
    injection E' as <-. exists (4 * CZ + RZ + 2). split.
    { pose proof (sh_spec Y k0 1 _ _ 2 _ _ HC HR ltac:(lit; lia)) as Q. lit. change (4 ^ 1) with 4 in Q. exact Q. }
    split; [unfold RZ; lia|]. apply G; [exact W|]. intros u Hu Hlt Ht. destruct (take1 u Ht) as [q [-> ->]]. lia.
  - assert (F = 2%nat) by lia. subst F. cbn [fper] in *. rewrite lt_c, Ea in E'. lit.
    destruct (nmod2_spec Y k0 _ _ HC) as [Q|Q]; rewrite Q in E'; [discriminate E'|]. pose proof (Z.mod_pos_bound CZ 2 ltac:(lia)) as MB. pose proof (Z.div_mod CZ 2 ltac:(lia)) as DM.
    destruct (Z.eqb_spec (CZ mod 2) 9); [lia|].
    pose proof (addk_spec Y k0 _ (0 - nmod2 (cz it))%sint63 _ HC) as HQ. rewrite s_sub in HQ by (lit; lia). lit. rewrite Q in HQ.
    pose proof (nsgn_spec Y k0 cx Hcx _ _ HQ) as SG.
    assert (CZ - CZ mod 2 <= 0 -> Some (addk (rz it) (if Z.ltb 4 (Z.of_nat a) then 10 else 4)%sint63) = Some d -> exists dv, nv d dv /\ sr i <= dv /\ quiet i (sr i) dv) as K.
    { intros HZ Q'. injection Q' as <-. exists (RZ + (if Z.ltb 4 (Z.of_nat a) then 10 else 4)). split; [eapply nv_eq; [apply addk_spec, HR|destruct (Z.ltb _ _); reflexivity]|]. split; [unfold RZ; destruct (Z.ltb_spec 4 (Z.of_nat a)); lia|].
      apply G; [exact W|]. intros u Hu Hlt Ht. destruct (take2 u Ht) as [q [-> ->]]. destruct (Z.ltb_spec 4 (Z.of_nat a)); lia. }
    destruct (nsgn cx _) as [[| |]|]; cbn [cmpP] in SG; [apply K; [lia|exact E']|apply K; [lia|exact E']| |discriminate E'].
    injection E' as <-. eexists. split; [apply lc_spec; [exact HQ|exact HR]|]. lit. rewrite Bp_0. split; [unfold RZ; lia|].
    apply G; [exact W|]. intros u Hu Hlt Ht. destruct (take2 u Ht) as [q [-> ->]]. lia.
Qed.

(* the transfer function of one item *)
Definition dz (a1 a2 r : Z) : Z := if Z.eqb r 0 then 0 else if Z.eqb r 1 then a1 else a2.
Definition lim (i : sit) (N : nat) : Z := sl i + Pn (sw i) N.
Lemma famF f F : sz f = Z.of_nat F -> (f =? 0)%sint63 = Z.eqb (Z.of_nat F) 0 /\ (f =? 1)%sint63 = Z.eqb (Z.of_nat F) 1.
Proof. intros H. rewrite !eq_c, H. split; reflexivity. Qed.
Lemma reach i p N F a u : PS (sw i) p N F a -> (a <= u)%nat ->
  let x := sr i + Z.of_nat N - Z.of_nat a + Z.of_nat u in
  sr i + Z.of_nat N <= x /\ psat i x = a_pass (act (wn (f0 F) u)) /\ lat i x = lim i N - Pn (f0 F) a + Pn (f0 F) u.
Proof.
  intros HP Hu x. assert (sr i + Z.of_nat N <= x) as Hx by (unfold x; lia). split; [exact Hx|].
  destruct (late i p N F a x HP Hx) as [u' [Eu [_ [E1 [E2 _]]]]]. assert (u' = u) by (unfold x in Eu; lia). subst u'. unfold psat, lim. rewrite E1, E2. split; reflexivity.
Qed.
Lemma pass_ge F a u y : a_pass (act (wn (f0 F) u)) = true -> Pn (f0 F) a <= y -> Pn (f0 F) u = y -> (a <= u)%nat.
Proof.
  intros H1 H2 H3. destruct (Nat.le_gt_cases a u) as [L|L]; [exact L|]. pose proof (Pn_mono (f0 F) (S u) a L) as M. cbn [Pn] in M. rewrite H1 in M. cbn [bz] in M. lia.
Qed.

Definition LT (it : item) (i : sit) (N : nat) (s : sum) : Prop :=
  match str s with
  | None => forall x, sr i + Z.of_nat N <= x -> psat i x = false
  | Some t => exists a0 a1 a2, nv (t0 t) a0 /\ nv (d1 t) a1 /\ nv (d2 t) a2 /\
      forall y, lim i N <= y -> let x := 4 * y + a0 + dz a1 a2 (y mod 3) in sr i + Z.of_nat N <= x /\ psat i x = true /\ lat i x = y end.

Lemma leaf_ok it i N F a b : IT it i N F a -> leaf cx it = Some b ->
  exists s d, b = Leaf it s /\ sg s = 1%sint63 /\ (exists dv, nv d dv /\ sr i <= dv /\ quiet i (sr i) dv) /\ sdl s = d /\ LT it i N s /\ scl s = (itC it &&& trC (str s) &&& isC (sdl s)).
Proof.
  intros HI. pose proof (i_ps _ _ _ _ _ HI) as HP. pose proof (i_rz _ _ _ _ _ HI) as HR. pose proof (i_lz _ _ _ _ _ HI) as HL.
  destruct (famF _ F (p_f _ _ _ _ _ HP)) as [E0 E1]. pose proof (p_F _ _ _ _ _ HP) as BF. unfold leaf. destruct (own cx it) as [d|] eqn:Eo; [|discriminate].
  pose proof (own_ok _ _ _ _ _ _ HI Eo) as HO. cbv zeta. rewrite E0, E1. clear E0 E1.
  assert (forall k, nv (lc (-4) 0 (lz it) (rz it) k) (-4 * (lim i N - Pn (f0 F) a) + (sr i + Z.of_nat N - Z.of_nat a) + sz k)) as HT.
  { intros k. pose proof (lc_spec Y k0 (-4) 0 _ _ k _ _ HL HR) as Q. lit. rewrite Bp_0 in Q. eapply nv_eq; [exact Q|]. unfold lim. lia. }
  destruct (Z.eqb_spec (Z.of_nat F) 0) as [F0|F0]; [|destruct (Z.eqb_spec (Z.of_nat F) 1) as [F1|F1]].
  - assert (F = 0%nat) by lia. subst F. destruct (nmod3_spec Y k0 _ _ HL) as [Q|Q]; rewrite eq_c, Q; [cbn; discriminate|]. lit.
    set (LZ := sl i + Pn (sw i) N - Pn (f0 0) a) in *. pose proof (Z.mod_pos_bound LZ 3 ltac:(lia)) as MB. pose proof (Z.div_mod LZ 3 ltac:(lia)) as DM. destruct (Z.eqb_spec (LZ mod 3) 9); [lia|].
    set (m := nmod3 (lz it)) in *. set (v := fun r : int => if (pmod (r - m) 3 =? 2)%sint63 then 3%sint63 else 5%sint63).
    assert (forall r, 0 <= sz r <= 2 -> sz (v r) = if Z.eqb ((sz r - LZ) mod 3) 2 then 3 else 5) as Hv.
    { intros r Hr. unfold v. rewrite eq_c, pmod_spec by (lit; lia). rewrite s_sub by lia. rewrite Q. lit.
      replace ((sz r - LZ mod 3) mod 3) with ((sz r - LZ) mod 3) by (rewrite Zminus_mod_idemp_r; reflexivity). destruct (Z.eqb _ 2); reflexivity. }
    intros E. injection E as <-. eexists _, d. split; [reflexivity|]. split; [reflexivity|]. split; [exact HO|]. split; [reflexivity|]. split; [|reflexivity].
    unfold LT, mksum. cbn [str t0 d1 d2]. exists (-4 * LZ + (sr i + Z.of_nat N - Z.of_nat a) + sz (v 0%sint63)), (sz (v 1%sint63) - sz (v 0%sint63)), (sz (v 2%sint63) - sz (v 0%sint63)).
    assert (forall r, 0 <= sz r <= 2 -> 3 <= sz (v r) <= 5) as Bv by (intros r Hr; rewrite Hv by exact Hr; destruct (Z.eqb _ 2); lia).
    pose proof (Bv 0%sint63 ltac:(lit; lia)). pose proof (Bv 1%sint63 ltac:(lit; lia)). pose proof (Bv 2%sint63 ltac:(lit; lia)).
    split; [eapply nv_eq; [apply (HT (v 0%sint63))|unfold lim, LZ; lia]|]. split; [eapply nv_eq; [apply (of_int_spec Y k0 (v 1%sint63 - v 0%sint63)%sint63)|apply s_sub; lia]|]. split; [eapply nv_eq; [apply (of_int_spec Y k0 (v 2%sint63 - v 0%sint63)%sint63)|apply s_sub; lia]|].
    intros y Hy. pose proof (Z.mod_pos_bound y 3 ltac:(lia)) as MY. pose proof (Z.div_mod y 3 ltac:(lia)) as DY.
    set (j := y - LZ). pose proof (Z.mod_pos_bound j 3 ltac:(lia)) as MJ. pose proof (Z.div_mod j 3 ltac:(lia)) as DJ.
    pose proof (f0_small 0 a BF (p_al _ _ _ _ _ HP)) as [Ba _].
    assert (sz (v 0%sint63) + dz (sz (v 1%sint63) - sz (v 0%sint63)) (sz (v 2%sint63) - sz (v 0%sint63)) (y mod 3) = if Z.eqb (j mod 3) 2 then 3 else 5) as V.
    { assert (forall r, 0 <= sz r <= 2 -> sz r = y mod 3 -> sz (v r) = if Z.eqb (j mod 3) 2 then 3 else 5) as V.
      { intros r Hr Er. rewrite Hv, Er by exact Hr. unfold j. rewrite Zminus_mod_idemp_l. reflexivity. }
      unfold dz. destruct (Z.eqb_spec (y mod 3) 0) as [R|R]; [rewrite Z.add_0_r; apply V; lit; lia|]. destruct (Z.eqb_spec (y mod 3) 1) as [R1|R1].
      - rewrite <- (V 1%sint63 ltac:(lit; lia) ltac:(lit; lia)). lia.
      - rewrite <- (V 2%sint63 ltac:(lit; lia) ltac:(lit; lia)). lia. }
    assert (0 <= j / 3) as J0 by (apply Z.div_pos; unfold lim in Hy; unfold j, LZ; lia).
    set (b := if Z.eqb (j mod 3) 0 then 5%nat else if Z.eqb (j mod 3) 1 then 9%nat else 11%nat).
    set (u := (12 * Z.to_nat (j / 3) + b)%nat).
    assert (a_pass (act (wn (f0 0) u)) = true /\ Pn (f0 0) u = j) as [U1 U2].
    { unfold u. change 12%nat with (fper 0). destruct (f0_q 0 (Z.to_nat (j / 3)) b) as [-> [-> _]]. cbn [fP]. rewrite Z2Nat.id by exact J0. unfold b.
      destruct (Z.eqb_spec (j mod 3) 0) as [R|R]; [split; [vm_compute; reflexivity|change (Pn (f0 0) 5) with 0; lia]|].
      destruct (Z.eqb_spec (j mod 3) 1) as [R1|R1]; (split; [vm_compute; reflexivity|]); [change (Pn (f0 0) 9) with 1|change (Pn (f0 0) 11) with 2]; lia. }
    assert (a <= u)%nat as Hau by (eapply (pass_ge 0 a u j); [exact U1|unfold lim in Hy; unfold j, LZ; lia|exact U2]).
    destruct (reach i _ N 0 a u HP Hau) as [R1 [R2 R3]].
    assert (4 * y + (-4 * LZ + (sr i + Z.of_nat N - Z.of_nat a) + sz (v 0%sint63)) + dz (sz (v 1%sint63) - sz (v 0%sint63)) (sz (v 2%sint63) - sz (v 0%sint63)) (y mod 3) = sr i + Z.of_nat N - Z.of_nat a + Z.of_nat u) as EX.
    { assert (Z.of_nat u = 4 * j + (if Z.eqb (j mod 3) 2 then 3 else 5)) as Eu.
      { unfold u, b. rewrite Nat2Z.inj_add, Nat2Z.inj_mul, Z2Nat.id by exact J0. destruct (Z.eqb_spec (j mod 3) 0) as [R|R]; [rewrite R; cbn [Z.eqb]; lia|]. destruct (Z.eqb_spec (j mod 3) 1) as [R1'|R1']; [rewrite R1'; cbn [Z.eqb Pos.eqb]; lia|].
        replace (j mod 3) with 2 by lia. cbn [Z.eqb Pos.eqb]. lia. }
      unfold j in Eu at 1. lia. }
    cbv zeta. rewrite EX. split; [exact R1|]. split; [rewrite R2; exact U1|]. rewrite R3, U2. unfold lim, j, LZ. lia.
  - assert (F = 1%nat) by lia. subst F.
    intros E. injection E as <-. eexists _, d. split; [reflexivity|]. split; [reflexivity|]. split; [exact HO|]. split; [reflexivity|]. split; [|reflexivity].
    unfold LT, mksum. cbn [str t0 d1 d2]. eexists _, 0, 0. split; [apply HT|]. split; [apply zero_spec|]. split; [apply zero_spec|].
    intros y Hy. replace (dz 0 0 (y mod 3)) with 0 by (unfold dz; destruct (Z.eqb (y mod 3) 0), (Z.eqb (y mod 3) 1); reflexivity). lit.
    pose proof (f0_small 1 a BF (p_al _ _ _ _ _ HP)) as [Ba _]. set (j := y - (lim i N - Pn (f0 1) a)). set (u := (4 * Z.to_nat j + 0)%nat).
    assert (a_pass (act (wn (f0 1) u)) = true /\ Pn (f0 1) u = j) as [U1 U2].
    { unfold u. change 4%nat with (fper 1). destruct (f0_q 1 (Z.to_nat j) 0) as [-> [-> _]]. cbn [fP]. rewrite Z2Nat.id by (unfold j; lia). split; [vm_compute; reflexivity|]. change (Pn (f0 1) 0) with 0. lia. }
    assert (a <= u)%nat as Hau by (eapply (pass_ge 1 a u j); [exact U1|unfold j; lia|exact U2]).
    destruct (reach i _ N 1 a u HP Hau) as [R1 [R2 R3]].
    assert (4 * y + (-4 * (lim i N - Pn (f0 1) a) + (sr i + Z.of_nat N - Z.of_nat a) + 0) + 0 = sr i + Z.of_nat N - Z.of_nat a + Z.of_nat u) as EX by (unfold u, j; lia).
    cbv zeta. rewrite EX. split; [exact R1|]. split; [rewrite R2; exact U1|]. rewrite R3, U2. unfold j. lia.
  - assert (F = 2%nat) by lia. subst F.
    intros E. injection E as <-. eexists _, d. split; [reflexivity|]. split; [reflexivity|]. split; [exact HO|]. split; [reflexivity|]. split; [|reflexivity].
    unfold LT, mksum. cbn [str]. intros x Hx. destruct (late i _ N 2 a x HP Hx) as [u [_ [_ [Eu _]]]]. unfold psat. rewrite Eu. apply pass2.
Qed.
End Env.
End Item.

(** * Blocks and the stack *)
Module Stack.
Import List Arith ZArith Znumtheory Lia Bool PrimInt63 Uint63 Sint63. Import ListNotations.
Import Word Mach Num Visit Prof Item.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Local Open Scope Z_scope.

Lemma small3 r : 0 <= sz r <= 2 -> (r = 0 \/ r = 1 \/ r = 2)%sint63.
Proof. intros H. assert (sz r = 0 \/ sz r = 1 \/ sz r = 2) as [Q|[Q|Q]] by lia; [left|right; left|right; right]; apply sz_inj; rewrite Q; reflexivity. Qed.
Lemma rem3 r a b : (r = 1 \/ r = 2)%sint63 -> 0 <= sz a <= 2 -> 0 <= sz b <= 2 -> sz (Sint63.rem (r + a + b) 3) = (sz r + sz a + sz b) mod 3.
Proof. intros [->| ->] Ha Hb; apply small3 in Ha as [->|[->| ->]]; apply small3 in Hb as [->|[->| ->]]; vm_compute; reflexivity. Qed.
Lemma pow4_mod G : 0 <= G -> (4 ^ G) mod 3 = 1.
Proof.
  intros H. pattern G. apply natlike_ind; [reflexivity| |exact H]. intros x Hx IH. rewrite Z.pow_succ_r by exact Hx. rewrite Z.mul_mod, IH by lia. reflexivity.
Qed.

Lemma bounded its x0 a d : Rdy its x0 -> L its x0 <= a -> (forall x, x0 <= x < d -> ~ PassAt its x a) -> forall x, x0 <= x <= d -> L its x <= a.
Proof.
  intros H Ha HN x Hx. replace x with (x0 + Z.of_nat (Z.to_nat (x - x0))) by lia. assert (Z.of_nat (Z.to_nat (x - x0)) <= d - x0) as Hn by lia.
  induction (Z.to_nat (x - x0)) as [|n IH]; [rewrite Z.add_0_r; exact Ha|]. rewrite Nat2Z.inj_succ, <- Z.add_1_r, Z.add_assoc. specialize (IH ltac:(lia)). set (z := x0 + Z.of_nat n) in *.
  destruct (L_S its z) as [E _]; [apply (L_adv its x0 z H); lia|]. rewrite E. destruct (pas its z) eqn:Ep; cbn [bz]; [|lia].
  destruct (Z.eq_dec (L its z) a) as [Q|Q]; [|lia]. exfalso. apply (HN z ltac:(lia)). split; assumption.
Qed.
Lemma pas_nobad its : forall x, Rdy its x -> pas its x = true -> badl its x = false.
Proof.
  induction its as [|i t IH]; intros x H P; [reflexivity|]. destruct H as [H1 [H2 H3]]. cbn [pas badl] in *. apply andb_prop in P as [P1 P2].
  destruct (H2 (ix i x)) as [_ [G _]]. unfold tkat, psat, wat in *. rewrite (G P1), P1. cbn [andb orb]. apply IH; assumption.
Qed.
Lemma PassAt_app a b x z y : PassAt a x z -> PassAt b z y -> PassAt (a ++ b) x y.
Proof. intros [P1 E1] [P2 E2]. unfold PassAt. rewrite pas_app, L_app, P1, E1. split; assumption. Qed.
Lemma PassAt_inv a b x y : PassAt (a ++ b) x y -> PassAt a x (L a x) /\ PassAt b (L a x) y.
Proof. intros [P E]. rewrite pas_app in P. rewrite L_app in E. apply andb_prop in P as [P1 P2]. repeat split; assumption. Qed.

Section Env.
Variables Y k0 : Z.
Notation nv := (Num.nv Y k0).
Definition gv (g : int) (G : Z) : Prop := 0 <= G /\ (sz g = G \/ sz g < 0).
Definition TR (g : int) (t : tr) (f : Z -> Z) : Prop :=
  exists G a0 a1 a2, gv g G /\ nv (t0 t) a0 /\ nv (d1 t) a1 /\ nv (d2 t) a2 /\ forall y, f y = 4 ^ G * y + a0 + dz a1 a2 (y mod 3).
Definition SMl (s : sum) (its : list sit) (x0 lo : Z) : Prop :=
  match str s with
  | None => forall x, x0 <= x -> lo <= L its x -> pas its x = false
  | Some t => exists f, TR (sg s) t f /\ forall y, lo <= y -> L its x0 <= y -> x0 <= f y /\ PassAt its (f y) y end.
Definition SM (s : sum) (its : list sit) (x0 : Z) : Prop := SMl s its x0 (L its x0).
Definition PO (its : list sit) (x0 y : Z) (o : option num) : Prop :=
  match o with None => forall x, x0 <= x -> ~ PassAt its x y | Some n => exists x, nv n x /\ x0 <= x /\ PassAt its x y end.
Definition LK (ie : list sit) (x0 db : Z) (da : option Z) (lf : bool) (d : Z) : Prop :=
  x0 <= d <= db /\ match da with None => d = db /\ lf = false
  | Some a => (if lf then PassAt ie d a /\ d < db else d = db) /\ forall x, x0 <= x < d -> ~ PassAt ie x a end.
Definition SC (s : sum) : Prop := scl s = true -> trC (str s) = true /\ isC (sdl s) = true.

Lemma mksum_SC cl g t d : SC (mksum cl g t d).
Proof. unfold SC, mksum. cbn [scl str sdl]. destruct cl; [|discriminate]. destruct (trC t); [|discriminate]. auto. Qed.
Lemma sh_ok g G a b k va vb : gv g G -> nv a va -> nv b vb -> nv (sh g a b k) (4 ^ G * va + vb + sz k).
Proof.
  intros [HG [Hg|Hg]] Ha Hb; [rewrite <- Hg; apply sh_spec; [assumption|assumption|lia]|].
  unfold sh. cbv zeta. rewrite le_c. change (sz 0) with 0. destruct (Z.leb_spec 0 (sz g)); [lia|]. exact I.
Qed.
Lemma gadd_ok a b A B0 : gv a A -> gv b B0 -> gv (gadd a b) (A + B0).
Proof.
  intros [HA Ha] [HB Hb]. split; [lia|]. unfold gadd. rewrite !le_c, !lt_c. lit. pz; try (right; vm_compute; reflexivity). left. rewrite s_add by lia. lia.
Qed.
Lemma app_ok g t f y vy r : TR g t f -> nv y vy -> app g t y = Some r -> nv r (f vy).
Proof.
  intros [G [a0 [a1 [a2 [Hg [H0 [H1 [H2 Hf]]]]]]]] Hy. rewrite Hf. unfold app. cbv zeta. rewrite !eq_c. lit. pose proof (Z.mod_pos_bound vy 3 ltac:(lia)) as MB.
  assert (forall b vb, nv b vb -> nv (sh g y b 0) (4 ^ G * vy + vb)) as S by (intros b vb Hb; eapply nv_eq; [apply (sh_ok g G); eassumption|lit; lia]).
  unfold dz. destruct (nmod3_spec Y k0 _ _ Hy) as [Q|Q]; rewrite Q; [cbn; discriminate|].
  destruct (Z.eqb_spec (vy mod 3) 0); [intros E; injection E as <-; rewrite Z.add_0_r; apply S, H0|].
  destruct (Z.eqb_spec (vy mod 3) 1); [intros E; injection E as <-; rewrite <- Z.add_assoc; apply S, nadd_spec; assumption|].
  destruct (Z.eqb_spec (vy mod 3) 2); [intros E; injection E as <-; rewrite <- Z.add_assoc; apply S, nadd_spec; assumption|discriminate].
Qed.
Lemma dt_ok t b1 b2 r : nv (d1 t) b1 -> nv (d2 t) b2 -> nv (dt t r) (dz b1 b2 (sz r)).
Proof. intros H1 H2. unfold dt, dz. rewrite !eq_c. lit. destruct (Z.eqb (sz r) 0); [apply zero_spec|]. destruct (Z.eqb (sz r) 1); assumption. Qed.
Lemma comp_ok ga gb t f u fa fb : TR ga f fa -> TR gb t fb -> comp gb t f = Some u -> TR (gadd ga gb) u (fun y => fb (fa y)).
Proof.
  intros [Ga [a0 [a1 [a2 [Hga [A0 [A1 [A2 Hfa]]]]]]]] [Gb [b0 [b1 [b2 [Hgb [B0 [B1 [B2 Hfb]]]]]]]]. unfold comp. cbv zeta. rewrite !eq_c. lit.
  pose proof (Z.mod_pos_bound a0 3 ltac:(lia)) as M0. pose proof (Z.mod_pos_bound a1 3 ltac:(lia)) as M1. pose proof (Z.mod_pos_bound a2 3 ltac:(lia)) as M2.
  pose proof (nmod3_spec Y k0 _ _ A0) as Q0. pose proof (nmod3_spec Y k0 _ _ A1) as Q1. pose proof (nmod3_spec Y k0 _ _ A2) as Q2.
  set (s0 := nmod3 (t0 f)) in *. set (e1 := nmod3 (d1 f)) in *. set (e2 := nmod3 (d2 f)) in *.
  destruct (Z.eqb_spec (sz s0) 9) as [X0|X0]; [cbn [orb]; discriminate|]. destruct (Z.eqb_spec (sz e1) 9) as [X1|X1]; [cbn [orb]; discriminate|].
  destruct (Z.eqb_spec (sz e2) 9) as [X2|X2]; [cbn [orb]; discriminate|]. cbn [orb]. destruct Q0 as [Q0|Q0]; [exfalso; exact (X0 Q0)|]. destruct Q1 as [Q1|Q1]; [exfalso; exact (X1 Q1)|]. destruct Q2 as [Q2|Q2]; [exfalso; exact (X2 Q2)|].
  clearbody s0 e1 e2.
  intros E. injection E as <-.
  assert (forall rho e em ve, (rho = 1 \/ rho = 2)%sint63 -> nv e ve -> sz em = ve mod 3 ->
    nv (if (Sint63.rem (rho + s0 + em) 3 =? s0)%sint63 then sh gb e zero 0 else sh gb e (nsub (dt t (Sint63.rem (rho + s0 + em) 3)) (dt t s0)) 0)
       (4 ^ Gb * ve + (dz b1 b2 ((sz rho + a0 + ve) mod 3) - dz b1 b2 (a0 mod 3)))) as One.
  { intros rho e em ve Hr He Hem. pose proof (Z.mod_pos_bound ve 3 ltac:(lia)).
    assert (sz (Sint63.rem (rho + s0 + em) 3) = (sz rho + a0 + ve) mod 3) as Es.
    { rewrite rem3 by (assumption || lia). rewrite Q0, Hem. rewrite Z.add_mod_idemp_r by lia. rewrite <- !Z.add_assoc, (Z.add_comm (a0 mod 3)), Z.add_assoc, Z.add_mod_idemp_r by lia. f_equal. lia. }
    rewrite eq_c, Es, Q0. destruct (Z.eqb_spec ((sz rho + a0 + ve) mod 3) (a0 mod 3)) as [Q|Q].
    - rewrite Q. eapply nv_eq; [apply (sh_ok gb Gb); [exact Hgb|exact He|apply zero_spec]|lit; lia].
    - eapply nv_eq; [apply (sh_ok gb Gb); [exact Hgb|exact He|apply nsub_spec; apply dt_ok; eassumption]|]. rewrite Es, Q0. lit. lia. }
  exists (Ga + Gb), (4 ^ Gb * a0 + (b0 + dz b1 b2 (a0 mod 3))), (4 ^ Gb * a1 + (dz b1 b2 ((1 + a0 + a1) mod 3) - dz b1 b2 (a0 mod 3))), (4 ^ Gb * a2 + (dz b1 b2 ((2 + a0 + a2) mod 3) - dz b1 b2 (a0 mod 3))).
  split; [apply gadd_ok; assumption|]. cbn [t0 d1 d2]. split; [|split; [|split]].
  - rewrite <- Q0. destruct (Z.eqb_spec (sz s0) 0) as [Q|Q].
    + eapply nv_eq; [apply (sh_ok gb Gb); eassumption|]. unfold dz. rewrite Q. cbn [Z.eqb]. lit. lia.
    + eapply nv_eq; [apply (sh_ok gb Gb); [exact Hgb|exact A0|apply nadd_spec; [exact B0|apply dt_ok; eassumption]]|]. lit. lia.
  - rewrite <- eq_c. apply (One 1%sint63 _ _ a1); [left; reflexivity|exact A1|exact Q1].
  - rewrite <- eq_c. apply (One 2%sint63 _ _ a2); [right; reflexivity|exact A2|exact Q2].
  - intros y. rewrite Hfb, Hfa. rewrite Z.pow_add_r by (apply Hga || apply Hgb). pose proof (Z.mod_pos_bound y 3 ltac:(lia)) as MY.
    assert ((4 ^ Ga * y + a0 + dz a1 a2 (y mod 3)) mod 3 = (y mod 3 + a0 + dz a1 a2 (y mod 3)) mod 3) as Em.
    { rewrite <- !Z.add_assoc. rewrite <- (Z.add_mod_idemp_l (4 ^ Ga * y)) by lia. rewrite <- (Z.mul_mod_idemp_l (4 ^ Ga)) by lia. rewrite pow4_mod by apply Hga. rewrite Z.mul_1_l. reflexivity. }
    rewrite Em. assert (forall a b, dz a b 0 = 0) as DZ0 by reflexivity. assert (forall a b, dz a b 1 = a) as DZ1 by reflexivity. assert (forall a b, dz a b 2 = b) as DZ2 by reflexivity.
    destruct (Z.eq_dec (y mod 3) 0) as [R|R]; [rewrite R, !DZ0; replace (0 + a0 + 0) with a0 by lia; ring|].
    destruct (Z.eq_dec (y mod 3) 1) as [R1|R1]; [rewrite R1, !DZ1; ring|]. replace (y mod 3) with 2 by lia. rewrite !DZ2. ring.
Qed.

Lemma SMl_adv s its x0 lo x1 lo' : Rdy its x0 -> SMl s its x0 lo -> x0 <= x1 -> lo <= lo' -> SMl s its x1 lo'.
Proof.
  intros HR H Hx Hl. unfold SMl in *. destruct (str s) as [t|].
  - destruct H as [f [Hf H]]. exists f. split; [exact Hf|]. intros y Hy1 Hy2. pose proof (L_mono its x0 x0 x1 HR ltac:(lia)) as M.
    destruct (H y ltac:(lia) ltac:(lia)) as [H1 H2]. split; [|exact H2]. apply (PA_le its x0 (f y) y x1 HR H1 Hx H2). exact Hy2.
  - intros x H1 H2. apply H; lia.
Qed.
Lemma SM_adv s its x0 x1 : Rdy its x0 -> SM s its x0 -> x0 <= x1 -> SM s its x1.
Proof. intros HR H Hx. eapply SMl_adv; [exact HR|exact H|exact Hx|]. apply (L_mono its x0); [exact HR|lia]. Qed.
Lemma SMl_SM s its x0 lo x1 : Rdy its x0 -> SMl s its x0 lo -> x0 <= x1 -> lo <= L its x1 -> SM s its x1.
Proof. intros HR H Hx Hl. eapply SMl_adv; eassumption. Qed.
Lemma evalf_ok s its x0 lo y vy o : SMl s its x0 lo -> nv y vy -> lo <= vy -> L its x0 <= vy -> evalf s y = Some o -> PO its x0 vy o.
Proof.
  unfold SMl, evalf. intros H Hy H1 H2. destruct (str s) as [t|].
  - destruct H as [f [Hf H]]. destruct (app (sg s) t y) as [x|] eqn:Ea; [|discriminate]. intros E. injection E as <-. destruct (H vy H1 H2) as [H3 H4].
    exists (f vy). split; [eapply app_ok; eassumption|]. split; assumption.
  - intros E. injection E as <-. intros x Hx [P1 P2]. rewrite (H x Hx ltac:(lia)) in P1. discriminate P1.
Qed.
Lemma ctr_ok a b u g d c il ie x0 lo lob : ctr a b = Some u -> g = gadd (sg a) (sg b) -> Rdy (ie ++ il) x0 -> SMl a il (L ie x0) lo -> SMl b ie x0 lob ->
  (forall z y, L ie x0 <= z -> PassAt il z y -> lo <= y -> lob <= z) -> SMl (mksum c g u d) (ie ++ il) x0 lo.
Proof.
  intros Hu -> HR Ha Hb HZ. apply Rdy_app in HR as [HR1 HR2]. unfold ctr in Hu. unfold SMl, mksum in *. cbn [str sg] in *. destruct (str a) as [fa|].
  - destruct Ha as [Fa [Ta Ha]]. destruct (str b) as [tb|].
    + destruct Hb as [Fb [Tb Hb]]. destruct (comp (sg b) tb fa) as [u'|] eqn:Ec; [|discriminate]. injection Hu as <-. exists (fun y => Fb (Fa y)). split; [eapply comp_ok; eassumption|].
      intros y H1 H2. rewrite L_app in H2. destruct (Ha y H1 H2) as [H3 H4]. destruct (Hb (Fa y) (HZ _ _ H3 H4 H1) H3) as [H5 H6]. split; [exact H5|]. eapply PassAt_app; eassumption.
    + injection Hu as <-. intros x Hx Hl. rewrite pas_app. rewrite L_app in Hl. destruct (pas il (L ie x)) eqn:Ep; [|apply andb_false_r].
      rewrite (Hb x Hx); [reflexivity|]. apply (HZ _ (L il (L ie x))); [apply (L_mono ie x0); [exact HR1|lia]|split; [exact Ep|reflexivity]|exact Hl].
  - assert (u = None) as -> by (destruct (str b); congruence). intros x Hx Hl. rewrite pas_app. rewrite L_app in Hl. rewrite (Ha (L ie x)); [apply andb_false_r|apply (L_mono ie x0); [exact HR1|lia]|exact Hl].
Qed.

Lemma LT_SMl it i N s x0 : LT Y k0 it i N s -> sg s = 1%sint63 -> good i -> sr i <= x0 -> SMl s [i] x0 (lim i N).
Proof.
  intros H Hg HG Hx. unfold LT in H. unfold SMl. assert (Rdy [i] (sr i)) as HR by (cbn; split; [lia|split; [exact HG|exact I]]). destruct (str s) as [t|].
  - destruct H as [a0 [a1 [a2 [H0 [H1 [H2 H]]]]]]. exists (fun y => 4 * y + a0 + dz a1 a2 (y mod 3)). split.
    + exists 1, a0, a1, a2. rewrite Hg. split; [split; [lia|left; reflexivity]|]. repeat (split; [assumption|]). intros y. reflexivity.
    + intros y Hy1 Hy2. destruct (H y Hy1) as [H3 [H4 H5]]. set (x := 4 * y + a0 + dz a1 a2 (y mod 3)) in *.
      assert (PassAt [i] x y) as HP by (split; [cbn [pas]; rewrite H4; reflexivity|exact H5]). split; [|exact HP]. apply (PA_le [i] (sr i) x y x0 HR); [lia|exact Hx|exact HP|exact Hy2].
  - intros x Hx2 Hl. cbn [L] in Hl. cbn [pas]. rewrite andb_true_r. destruct (Z.le_gt_cases (sr i + Z.of_nat N) x) as [Q|Q]; [apply H, Q|].
    destruct (psat i x) eqn:Ep; [|reflexivity]. exfalso. pose proof (PA_after [i] (sr i) x (lat i x) (sr i + Z.of_nat N) HR ltac:(lia)) as PA.
    specialize (PA ltac:(split; [cbn [pas]; rewrite Ep; reflexivity|reflexivity]) ltac:(lia)). cbn [L] in PA. unfold lat at 2 in PA. unfold ix in PA. replace (Z.to_nat (sr i + Z.of_nat N - sr i)) with N in PA by lia. unfold lim in Hl. lia.
Qed.

Lemma LK_adv ie x0 db da lf d x1 : LK ie x0 db da lf d -> x0 <= x1 <= d -> LK ie x1 db da lf d.
Proof. intros [H1 H2] Hx. split; [lia|]. destruct da as [a|]; [|exact H2]. destruct H2 as [H2 H3]. split; [exact H2|]. intros x H. apply H3. lia. Qed.
Lemma LK_nobad ie il x0 db da lf d : Rdy ie x0 -> LK ie x0 db da lf d -> (forall x, x0 <= x < db -> badl ie x = false) ->
  (forall y, L ie x0 <= y -> match da with Some a => y < a | None => True end -> badl il y = false) -> match da with Some a => L ie x0 <= a | None => True end ->
  forall x, x0 <= x < d -> badl (ie ++ il) x = false.
Proof.
  intros HR [H1 H2] Ha Hb Hda x Hx. rewrite badl_app, Ha by lia. cbn [orb]. destruct (pas ie x) eqn:Ep; [|reflexivity]. cbn [andb]. apply Hb; [apply (L_mono ie x0); [exact HR|lia]|].
  destruct da as [a|]; [|exact I]. destruct H2 as [_ H2]. pose proof (bounded ie x0 a d HR Hda H2 x ltac:(lia)) as B0.
  destruct (Z.eq_dec (L ie x) a) as [Q|Q]; [|lia]. exfalso. apply (H2 x Hx). split; assumption.
Qed.

Variable cx : ctx.
Hypothesis Hcx : cxok Y k0 cx.
(* the part of the tape below a cut, seen only through one summary *)
Variable hid : list sit.
Variable hs : sum.
Variables xh dh : Z.
Definition HH : Prop := Rdy hid xh /\ SM hs hid xh /\ nv (sdl hs) dh /\ (forall x, xh <= x < dh -> badl hid x = false) /\ SC hs.
Hypothesis Hhid : HH.

Definition low (i : sit) (c : Z) : sit := SI (sw i) (sr i) (sl i) c.
Definition LB (it : item) (i : sit) (c : Z) : Prop := c <= sc i /\ (ex it = true -> c = sc i).
Ltac lw := unfold low in *; cbn [sw sr sl sc] in *.
Lemma low_quiet i c lo hi : c <= sc i -> quiet (low i c) lo hi -> quiet i lo hi.
Proof.
  intros Hc H x Hx. specialize (H x Hx). change (tkat (low i c) x) with (tkat i x) in H. destruct (tkat i x); [|reflexivity]. cbn [andb] in *. apply Z.leb_gt in H. apply Z.leb_gt.
  unfold cat, low, ix in *. cbn [sw sr sl sc] in *. lia.
Qed.
Fixpoint BK (b : blk) (its : list sit) (x0 d : Z) : Prop := match b with
  | Leaf it s => exists i c0 N F a, its = [i] /\ LB it i c0 /\ IT Y k0 it (low i c0) N F a /\ sr i <= x0 <= d /\ LT Y k0 it i N s /\ sg s = 1%sint63 /\ nv (sdl s) d /\ quiet i (sr i) d /\ SC s /\ (scl s = true -> itC it = true)
  | Node l r lf s => exists il ir da db, its = ir ++ il /\ BK r ir x0 db /\ BK l il (L ir x0) da /\ nv (sdl s) d /\ LK ir x0 db (Some da) lf d /\ SM s its x0 /\ SC s /\
      (scl s = true -> scl (bsum l) = true /\ scl (bsum r) = true)
  | Hidden s => s = hs /\ its = hid /\ d = dh /\ xh <= x0 <= dh end.

Lemma IT_good it i c N F a : IT Y k0 it (low i c) N F a -> good i.
Proof. intros H n. apply (prof_good _ _ _ _ _ (i_ps _ _ _ _ _ _ _ H)). Qed.
Lemma BK_d b its x0 d : BK b its x0 d -> x0 <= d.
Proof. destruct b; cbn [BK]; [intros [i [c0 [N [F [a [_ [_ [_ [H _]]]]]]]]]; lia|intros [il [ir [da [db [_ [_ [_ [_ [[H _] _]]]]]]]]]; lia|intros [_ [_ [-> H]]]; lia]. Qed.
Lemma BK_nv b its x0 d : BK b its x0 d -> nv (sdl (bsum b)) d.
Proof. destruct b; cbn [BK bsum]; [intros [i [c0 [N [F [a H]]]]]; apply H|intros [il [ir [da [db H]]]]; apply H|intros [-> [_ [-> _]]]; apply Hhid]. Qed.
Lemma BK_SC b its x0 d : BK b its x0 d -> SC (bsum b).
Proof. destruct b; cbn [BK bsum]; [intros [i [c0 [N [F [a H]]]]]; apply H|intros [il [ir [da [db H]]]]; apply H|intros [-> _]; apply Hhid]. Qed.
Lemma BK_Rdy b : forall its x0 d, BK b its x0 d -> Rdy its x0.
Proof.
  induction b as [it s|l IHl r IHr lf s|s]; intros its x0 d; cbn [BK].
  - intros [i [c0 [N [F [a [-> [_ [H1 [H2 _]]]]]]]]]. cbn. split; [lia|]. split; [eapply IT_good, H1|exact I].
  - intros [il [ir [da [db [-> [H1 [H2 _]]]]]]]. apply Rdy_app. split; [eapply IHr, H1|eapply IHl, H2].
  - intros [_ [-> [_ H]]]. apply (L_adv hid xh x0); [apply Hhid|lia].
Qed.
Lemma BK_adv b : forall its x0 d x1, BK b its x0 d -> x0 <= x1 <= d -> BK b its x1 d.
Proof.
  induction b as [it s|l IHl r IHr lf s|s]; intros its x0 d x1; cbn [BK].
  - intros [i [c0 [N [F [a [-> [H0 [H1 [H2 H3]]]]]]]]] Hx. exists i, c0, N, F, a. split; [reflexivity|]. split; [exact H0|]. split; [exact H1|]. split; [lia|exact H3].
  - intros [il [ir [da [db [-> [H1 [H2 [H3 [H4 [H5 H6]]]]]]]]]] Hx. exists il, ir, da, db. split; [reflexivity|]. pose proof (BK_Rdy _ _ _ _ H1) as R1. pose proof (BK_Rdy _ _ _ _ H2) as R2.
    split; [apply (IHr _ x0); [exact H1|destruct H4; lia]|]. split.
    { apply (IHl _ (L ir x0)); [exact H2|]. split; [apply (L_mono ir x0); [exact R1|lia]|]. destruct H4 as [_ [_ H4]]. apply (bounded ir x0 da d R1 (BK_d _ _ _ _ H2) H4). lia. }
    split; [exact H3|]. split; [eapply LK_adv; eassumption|]. split; [|exact H6]. eapply SM_adv; [apply Rdy_app; split; eassumption|exact H5|lia].
  - intros [-> [-> [-> H]]] Hx. repeat split; lia.
Qed.
Lemma BK_nobad b : forall its x0 d, BK b its x0 d -> forall x, x0 <= x < d -> badl its x = false.
Proof.
  induction b as [it s|l IHl r IHr lf s|s]; intros its x0 d; cbn [BK].
  - intros [i [c0 [N [F [a [-> [_ [_ [H2 [_ [_ [_ [H3 _]]]]]]]]]]]]] x Hx. cbn [badl]. rewrite (H3 x ltac:(lia)), andb_false_r. reflexivity.
  - intros [il [ir [da [db [-> [H1 [H2 [_ [H4 _]]]]]]]]]. apply (LK_nobad ir il x0 db (Some da) lf d (BK_Rdy _ _ _ _ H1) H4 (IHr _ _ _ H1)); [|eapply BK_d, H2]. intros y Q1 Q2. apply (IHl _ _ _ H2). lia.
  - intros [-> [-> [-> H]]] x Hx. apply Hhid. lia.
Qed.
Lemma BK_SM b its x0 d : BK b its x0 d -> match b with Leaf _ _ => True | _ => SM (bsum b) its x0 end.
Proof. destruct b; cbn [BK bsum]; [auto|intros [il [ir [da [db H]]]]; apply H|]. intros [-> [-> [_ H]]]. eapply SM_adv; [apply Hhid|apply Hhid|lia]. Qed.

Lemma ftr_ok it s i c0 N F a x0 y vy o : IT Y k0 it (low i c0) N F a -> LT Y k0 it i N s -> sg s = 1%sint63 -> sr i <= x0 -> nv y vy -> lat i x0 <= vy -> ftr cx it s y = Some o -> PO [i] x0 vy o.
Proof.
  intros HI HL Hg Hx Hy Hl. pose proof (i_ps _ _ _ _ _ _ _ HI) as HP. pose proof (LT_SMl it i N s x0 HL Hg (IT_good _ _ _ _ _ _ HI) Hx) as SL.
  assert (lim i N <= vy -> evalf s y = Some o -> PO [i] x0 vy o) as Gen by (intros Q1 Q2; eapply evalf_ok; [exact SL|exact Hy|exact Q1|exact Hl|exact Q2]).
  pose proof (p_P _ _ _ _ _ HP) as EP. pose proof (p_Pb _ _ _ _ _ HP) as BP. pose proof (p_lp _ _ _ _ _ HP) as LP.
  unfold ftr. cbv zeta. fold (evalf s y).
  replace (match str s with None => Some None | Some t => match app 1 t y with Some x => Some (Some x) | None => None end end) with (evalf s y) by (unfold evalf; rewrite Hg; reflexivity).
  lw. rewrite eq_c, EP. lit. pose proof (Pn_nn (sw i) (ix i x0)). unfold lat in Hl. unfold lim in Gen.
  destruct (Z.eqb_spec (Pn (sw i) N) 0) as [Q|Q]; [apply Gen; lia|].
  pose proof (nsmall_spec Y k0 cx Hcx _ _ (nsub_spec Y k0 _ _ _ _ Hy (i_l _ _ _ _ _ _ _ HI))) as SM0. lw. destruct (nsmall cx (nsub y (l0 it))) as [k| |]; [|apply Gen; lia|discriminate].
  rewrite le_c, EP. destruct (Z.leb_spec (Pn (sw i) N) (sz k)) as [Q1|Q1]; [apply Gen; lia|]. rewrite lt_c. lit. destruct (Z.ltb_spec (sz k) 0) as [Q2|Q2]; [discriminate|].
  intros E. injection E as <-. destruct (p_ps _ _ _ _ _ HP (Z.to_nat (sz k)) ltac:(lia)) as [n [Hn [E1 [E2 E3]]]]. pose proof (IT_good it i c0 N F a HI) as HGi. exists (sr i + Z.of_nat n). rewrite Z2Nat.id in E3 by lia.
  assert (Z.of_nat (length (passes (ip it))) <= 100000) as L1 by lia.
  split; [eapply nv_eq; [apply addk_spec, (i_r _ _ _ _ _ _ _ HI)|]; rewrite nthi_spec by lia; rewrite E1; reflexivity|].
  assert (ix i (sr i + Z.of_nat n) = n) as Ei by (unfold ix; lia).
  assert (PassAt [i] (sr i + Z.of_nat n) vy) as PA by (split; [cbn [pas]; unfold psat, wat; rewrite Ei, E2; reflexivity|cbn [L]; unfold lat; rewrite Ei, E3; lia]).
  split; [|exact PA]. apply (PA_le [i] (sr i) (sr i + Z.of_nat n) vy x0); [cbn; split; [lia|split; [exact HGi|exact I]]|lia|exact Hx|exact PA|]. cbn [L]. unfold lat. lia.
Qed.
Lemma btr_ok b its x0 d y vy o : BK b its x0 d -> nv y vy -> L its x0 <= vy -> btr cx b y = Some o -> PO its x0 vy o.
Proof.
  intros H Hy Hl. pose proof (BK_SM _ _ _ _ H) as HS0. destruct b as [it s|l r lf s|s]; cbn [bsum] in HS0; cbn [btr].
  - cbn [BK] in H. destruct H as [i [c0 [N [F [a [-> [_ [H1 [H2 [H3 [H4 _]]]]]]]]]]]. eapply ftr_ok; try eassumption. lia.
  - intros E. eapply evalf_ok; [exact HS0|exact Hy|exact Hl|exact Hl|exact E].
  - intros E. eapply evalf_ok; [exact HS0|exact Hy|exact Hl|exact Hl|exact E].
Qed.
Lemma mindl_ok ie x0 db a dl xo d' lf : Rdy ie x0 -> nv dl db -> x0 <= db -> PO ie x0 a xo -> mindl cx dl xo = Some (d', lf) -> exists d, nv d' d /\ LK ie x0 db (Some a) lf d.
Proof.
  intros HR Hd Hx HP. unfold mindl. destruct xo as [x|]; cbn [PO] in HP.
  - destruct HP as [vx [P1 [P2 P3]]]. pose proof (ncmp_spec Y k0 cx Hcx _ _ _ _ P1 Hd) as C0. destruct (ncmp cx x dl) as [c|]; [|discriminate].
    assert (forall x', x0 <= x' -> PassAt ie x' a -> x' = vx) as U by (intros x' H1 H2; eapply (PA_unique ie x0 x' vx a HR); eassumption).
    destruct c; cbn [cmpP] in C0; intros E; injection E as <- <-.
    + exists db. split; [exact Hd|]. split; [lia|]. split; [reflexivity|]. intros x' H1 H2. specialize (U x' ltac:(lia) H2). lia.
    + exists vx. split; [exact P1|]. split; [lia|]. split; [split; [exact P3|lia]|]. intros x' H1 H2. specialize (U x' ltac:(lia) H2). lia.
    + exists db. split; [exact Hd|]. split; [lia|]. split; [reflexivity|]. intros x' H1 H2. specialize (U x' ltac:(lia) H2). lia.
  - intros E. injection E as <- <-. exists db. split; [exact Hd|]. split; [lia|]. split; [reflexivity|]. intros x' H1. apply HP. lia.
Qed.

Fixpoint STK (st : list entry) (its : list sit) (x0 : Z) (D : option Z) : Prop := match st with
  | [] => its = [] /\ D = None
  | e :: rest => exists ie ir db da d hv, its = ie ++ ir /\ D = Some d /\ BK (eb e) ie x0 db /\ STK rest ir (L ie x0) da /\ nv (sdl (eps e)) d /\ LK ie x0 db da (eleft e) d /\
      SC (eps e) /\ nv (ehv e) hv /\ SMl (eps e) its x0 hv /\ (forall x1, x0 <= x1 -> hv < L its x1 -> SM (bsum (eb e)) ie x1) end.
Definition le_o (x : Z) (D : option Z) : Prop := match D with Some d => x <= d | None => True end.
Lemma STK_D st its x0 D : STK st its x0 D -> le_o x0 D.
Proof. destruct st as [|e st]; [intros [_ ->]; exact I|]. intros [ie [ir [db [da [d [hv [_ [-> [_ [_ [_ [[H _] _]]]]]]]]]]]]. cbn. lia. Qed.
Lemma STK_Rdy st : forall its x0 D, STK st its x0 D -> Rdy its x0.
Proof. induction st as [|e st IH]; intros its x0 D; [intros [-> _]; exact I|]. intros [ie [ir [db [da [d [hv [-> [_ [H1 [H2 _]]]]]]]]]]. apply Rdy_app. split; [eapply BK_Rdy, H1|eapply IH, H2]. Qed.
Lemma STK_adv st : forall its x0 D x1, STK st its x0 D -> x0 <= x1 -> le_o x1 D -> STK st its x1 D.
Proof.
  induction st as [|e st IH]; intros its x0 D x1 H Hx Hd; [exact H|]. pose proof (STK_Rdy _ _ _ _ H) as HR. destruct H as [ie [ir [db [da [d [hv [-> [-> [H1 [H2 [H3 [H4 [H5 [H6 [H7 H8]]]]]]]]]]]]]]]. cbn in Hd.
  pose proof (BK_Rdy _ _ _ _ H1) as R1. exists ie, ir, db, da, d, hv. split; [reflexivity|]. split; [reflexivity|]. split; [eapply BK_adv; [exact H1|destruct H4; lia]|]. split.
  { eapply IH; [exact H2|apply (L_mono ie x0); [exact R1|lia]|]. pose proof (STK_D _ _ _ _ H2) as D2. destruct da as [a|]; [|exact I]. cbn in *. destruct H4 as [_ [_ H4]]. apply (bounded ie x0 a d R1 D2 H4). lia. }
  split; [exact H3|]. split; [eapply LK_adv; [exact H4|lia]|]. split; [exact H5|]. split; [exact H6|]. split; [eapply SMl_adv; [exact HR|exact H7|exact Hx|lia]|]. intros x2 Q1 Q2. apply H8; [lia|exact Q2].
Qed.
Lemma STK_nobad st : forall its x0 D, STK st its x0 D -> forall x, x0 <= x -> match D with Some d => x < d | None => True end -> badl its x = false.
Proof.
  induction st as [|e st IH]; intros its x0 D; [intros [-> _]; reflexivity|]. intros [ie [ir [db [da [d [hv [-> [-> [H1 [H2 [_ [H4 _]]]]]]]]]]]] x Hx Hd.
  apply (LK_nobad ie ir x0 db da (eleft e) d (BK_Rdy _ _ _ _ H1) H4 (BK_nobad _ _ _ _ H1)); [|exact (STK_D _ _ _ _ H2)|lia]. intros y Q1 Q2. apply (IH _ _ _ H2); assumption.
Qed.

Lemma leb_ok a b x y : nv a x -> nv b y -> leb cx a b = true -> x <= y.
Proof.
  intros Ha Hb E. assert (nonneg cx (nsub b a) = true -> x <= y) as G by (intros Q; pose proof (nonneg_spec Y k0 cx Hcx _ _ (nsub_spec Y k0 _ _ _ _ Hb Ha) Q); lia).
  unfold leb in E. destruct a as [a|a1 a2 a3], b as [b|b1 b2 b3]; try exact (G E). clear G.
  pose proof (ncmp_spec Y k0 cx Hcx _ _ _ _ Ha Hb) as C0. cbn [ncmp] in C0. destruct (ccmp a b) as [[| |]|]; cbn in C0; try discriminate E; lia.
Qed.
Lemma fex_ok st : forall its x0 D h vh o, STK st its x0 D -> nv h vh -> L its x0 <= vh -> fex cx st h = Some o -> PO its x0 vh o.
Proof.
  induction st as [|e st IH]; intros its x0 D h vh o H Hh Hl; cbn [fex].
  - destruct H as [-> _]. intros E. injection E as <-. exists vh. split; [exact Hh|]. split; [exact Hl|]. split; reflexivity.
  - destruct H as [ie [ir [db [da [d [hv [-> [-> [H1 [H2 [H3 [H4 [H5 [H6 [H7 H8]]]]]]]]]]]]]]]. destruct (leb cx (ehv e) h) eqn:El.
    + intros E. eapply evalf_ok; [exact H7|exact Hh|eapply leb_ok; eassumption|exact Hl|exact E].
    + rewrite L_app in Hl. destruct (fex cx st h) as [yo|] eqn:Ef; [|discriminate]. specialize (IH _ _ _ _ _ _ H2 Hh Hl Ef). destruct yo as [y|]; cbn [PO] in IH.
      * destruct IH as [vy [Q1 [Q2 Q3]]]. intros E. pose proof (btr_ok _ _ _ _ _ _ _ H1 Q1 Q2 E) as B0. destruct o as [x|]; cbn [PO] in *.
        -- destruct B0 as [vx [B1 [B2 B3]]]. exists vx. split; [exact B1|]. split; [exact B2|]. eapply PassAt_app; eassumption.
        -- intros x Hx HP. apply PassAt_inv in HP as [P1 P2]. assert (L ie x0 <= L ie x) as M by (apply (L_mono ie x0); [eapply BK_Rdy, H1|lia]).
           pose proof (PA_unique ir (L ie x0) (L ie x) vy vh (STK_Rdy _ _ _ _ H2) M Q2 P2 Q3) as U. rewrite U in P1. exact (B0 x Hx P1).
      * intros E. injection E as <-. intros x Hx HP. apply PassAt_inv in HP as [_ P2]. apply (IH (L ie x)); [apply (L_mono ie x0); [eapply BK_Rdy, H1|lia]|exact P2].
Qed.
Lemma hvgo_ok n : forall st its x0 D l vl h vh h', STK st its x0 D -> nv l vl -> nv h vh -> L its x0 <= vh -> hvgo cx n st l h = Some h' ->
  exists vh', nv h' vh' /\ L its x0 <= vh' /\ ((forall x, x0 <= x -> ~ PassAt its x vh') \/ exists y, x0 <= y /\ PassAt its y vh' /\ vl <= y).
Proof.
  induction n as [|n IH]; intros st its x0 D l vl h vh h' H Hl Hh Hb; cbn [hvgo]; [discriminate|]. destruct (fex cx st h) as [yo|] eqn:Ef; [|discriminate].
  pose proof (fex_ok _ _ _ _ _ _ _ H Hh Hb Ef) as P. destruct yo as [y|]; cbn [PO] in P; [|intros E; injection E as <-; exists vh; split; [exact Hh|]; split; [exact Hb|]; left; exact P].
  destruct P as [vy [P1 [P2 P3]]]. pose proof (ncmp_spec Y k0 cx Hcx _ _ _ _ P1 Hl) as C0. destruct (ncmp cx y l) as [[| |]|]; cbn in C0; [| | |discriminate].
  - intros E; injection E as <-; exists vh; split; [exact Hh|]; split; [exact Hb|]; right. exists vy. split; [exact P2|]. split; [exact P3|lia].
  - intros E. eapply (IH st its x0 D l vl (addk h 1) (vh + 1)); try eassumption; [apply addk_spec, Hh|lia].
  - intros E; injection E as <-; exists vh; split; [exact Hh|]; split; [exact Hb|]; right. exists vy. split; [exact P2|]. split; [exact P3|lia].
Qed.

(* the head clock from which the passes of a new item are in its periodic part *)
Lemma hv_leaf it s i c0 N F a its x0 D st te vt hv0 vh0 hv :
  IT Y k0 it (low i c0) N F a -> LT Y k0 it i N s -> sg s = 1%sint63 -> sr i <= x0 -> STK st its (lat i x0) D -> nv te vt -> L its (lat i x0) <= vt -> nv hv0 vh0 ->
  (if (pP (ip it) =? 0)%sint63 then Some hv0 else match hvgo cx 200 st (addk (l0 it) (pP (ip it))) te with
     Some h => if leb cx hv0 h then Some h else if leb cx h hv0 then Some hv0 else None | None => None end) = Some hv ->
  exists vh lob, nv hv vh /\ vh0 <= vh /\ SMl s [i] x0 lob /\ (forall z y, L [i] x0 <= z -> PassAt its z y -> vh <= y -> lob <= z) /\
    (forall x1, x0 <= x1 -> vh < L its (L [i] x1) -> lob <= L [i] x1).
Proof.
  intros H1 H3 H4 H2 HS0 Ht Hl Hv0 E2. pose proof (IT_good _ _ _ _ _ _ H1) as Gd. pose proof (LT_SMl it i N s x0 H3 H4 Gd H2) as SL. pose proof (STK_Rdy _ _ _ _ HS0) as RS.
  assert (forall x1, x0 <= x1 -> L [i] x0 <= L [i] x1) as LM by (intros x1 Q; apply (L_mono [i] x0); [split; [exact H2|split; [exact Gd|exact I]]|lia]).
  pose proof (p_P _ _ _ _ _ (i_ps _ _ _ _ _ _ _ H1)) as EP. lw. rewrite eq_c, EP in E2. lit. destruct (Z.eqb_spec (Pn (sw i) N) 0) as [Q|Q].
  - injection E2 as <-. exists vh0, (lim i N). split; [exact Hv0|]. split; [lia|]. split; [exact SL|]. assert (forall x1, lim i N <= L [i] x1) as LL by (intros x1; cbn [L]; unfold lim, lat; pose proof (Pn_nn (sw i) (ix i x1)); lia).
    split; [intros z y Q1 _ _; specialize (LL x0); lia|intros; apply LL].
  - assert (nv (addk (l0 it) (pP (ip it))) (lim i N)) as Hlim by (eapply nv_eq; [apply addk_spec, (i_l _ _ _ _ _ _ _ H1)|unfold lim; cbn [sw sr sl sc]; lia]).
    destruct (hvgo cx 200 st (addk (l0 it) (pP (ip it))) te) as [h|] eqn:Eh; [|discriminate E2]. destruct (hvgo_ok _ _ _ _ _ _ _ _ _ _ HS0 Hlim Ht Hl Eh) as [vh' [V1 [V2 V3]]].
    assert (exists vh, nv hv vh /\ vh0 <= vh /\ vh' <= vh) as [vh [W1 [W2 W3]]].
    { destruct (leb cx hv0 h) eqn:C1; [pose proof (leb_ok _ _ _ _ Hv0 V1 C1); injection E2 as <-; exists vh'; split; [assumption|lia]|].
      destruct (leb cx h hv0) eqn:C2; [|discriminate E2]. pose proof (leb_ok _ _ _ _ V1 Hv0 C2). injection E2 as <-. exists vh0. split; [assumption|lia]. }
    exists vh, (lim i N). split; [exact W1|]. split; [exact W2|]. split; [exact SL|]. split.
    + intros z y Q1 Q2 Q3. destruct V3 as [V3|[y0 [V3 [V4 V5]]]].
      * pose proof (noPA its _ vh' RS V2 V3 z Q1) as B0. destruct Q2 as [Q2 Q4]. exfalso. apply (V3 z Q1). split; [exact Q2|lia].
      * assert (y0 <= z) as G by (apply (PA_le its _ z y y0 RS Q1 V3 Q2); destruct V4 as [_ V4]; lia). lia.
    + intros x1 Q1 Q2. destruct V3 as [V3|[y0 [V3 [V4 V5]]]].
      * pose proof (noPA its _ vh' RS V2 V3 _ (LM _ Q1)). lia.
      * destruct (Z.le_gt_cases (L [i] x1) y0) as [G|G]; [|lia]. apply (PA_le its _ y0 vh' _ RS V3 (LM _ Q1) V4) in G. lia.
Qed.

Lemma push_ok b st te st' ib its x0 db D vt : BK b ib x0 db -> STK st its (L ib x0) D -> nv te vt -> L its (L ib x0) <= vt -> push cx b st te = Some st' ->
  exists d, STK st' (ib ++ its) x0 (Some d).
Proof.
  intros HB HS0 Ht Hl HP. pose proof (BK_Rdy _ _ _ _ HB) as RB. pose proof (STK_Rdy _ _ _ _ HS0) as RS. unfold push in HP. cbv zeta in HP. set (s := bsum b) in *.
  match type of HP with (match ?X with Some _ => _ | None => _ end) = _ => destruct X as [[[ps lf] hv0]|] eqn:E1; [|discriminate HP] end.
  match type of HP with (match ?X with Some _ => _ | None => _ end) = _ => destruct X as [hv|] eqn:E2; [|discriminate HP] end. injection HP as <-.
  (* the window of the new block *)
  assert (forall vh0, nv hv0 vh0 -> exists vh lob, nv hv vh /\ vh0 <= vh /\ SMl s ib x0 lob /\
    (forall z y, L ib x0 <= z -> PassAt its z y -> vh <= y -> lob <= z) /\ (forall x1, x0 <= x1 -> vh < L its (L ib x1) -> lob <= L ib x1)) as HV.
  { intros vh0 Hv0. pose proof (BK_SM _ _ _ _ HB) as SMb. fold s in SMb.
    assert (forall x1, x0 <= x1 -> L ib x0 <= L ib x1) as LM by (intros x1 Q; apply (L_mono ib x0); [exact RB|lia]).
    destruct b as [it s'|l r lf' s'|s']; [|injection E2 as <-; exists vh0, (L ib x0); repeat (split; [solve [assumption | lia | auto]|]); auto..].
    cbn [BK] in HB. destruct HB as [i [c0 [N [F [a [-> [_ [H1 [H2 [H3 [H4 _]]]]]]]]]]].
    exact (hv_leaf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H1 H3 H4 (proj1 H2) HS0 Ht Hl Hv0 E2). }
  destruct st as [|e rest].
  - injection E1 as <- <- <-. destruct HS0 as [-> ->]. destruct (HV 0 (zero_spec Y k0)) as [vh [lob [V1 [V2 [V3 [V4 V5]]]]]]. exists db. cbn [STK eb eps eleft ehv].
    exists ib, [], db, None, db, vh. split; [reflexivity|]. split; [reflexivity|]. split; [exact HB|]. split; [split; reflexivity|]. split; [eapply BK_nv, HB|]. split; [split; [pose proof (BK_d _ _ _ _ HB); lia|split; reflexivity]|].
    split; [eapply BK_SC, HB|]. split; [exact V1|]. rewrite app_nil_r. split.
    + unfold SMl in *. destruct (str s) as [t|].
      * destruct V3 as [f [F1 F2]]. exists f. split; [exact F1|]. intros y Q1 Q2. apply F2; [|exact Q2]. apply (V4 y y Q2); [split; reflexivity|exact Q1].
      * intros x Q1 Q2. apply V3; [exact Q1|]. apply (V4 (L ib x) (L ib x)); [apply (L_mono ib x0); [exact RB|lia]|split; reflexivity|exact Q2].
    + intros x1 Q1 Q2. eapply SMl_SM; [exact RB|exact V3|exact Q1|]. apply (V5 x1 Q1 Q2).
  - pose proof HS0 as HS1. destruct HS0 as [ie [ir [db' [da [d [hv' [Eits [-> [H1 [H2 [H3 [H4 [H5 [H6 [H7 H8]]]]]]]]]]]]]]].
    destruct (btr cx b (sdl (eps e))) as [xo|] eqn:Eb; [|discriminate E1]. destruct (mindl cx (sdl s) xo) as [[dl lf']|] eqn:Em; [|discriminate E1].
    destruct (ctr (eps e) s) as [t|] eqn:Ec; [|discriminate E1]. injection E1 as <- <- <-.
    pose proof (btr_ok _ _ _ _ _ _ _ HB H3 (STK_D _ _ _ _ HS1) Eb) as PB. destruct (mindl_ok _ _ _ _ _ _ _ _ RB (BK_nv _ _ _ _ HB) (BK_d _ _ _ _ HB) PB Em) as [d' [M1 M2]].
    destruct (HV hv' H6) as [vh [lob [V1 [V2 [V3 [V4 V5]]]]]]. exists d'. cbn [STK eb eps eleft ehv]. exists ib, its, db, (Some d), d', vh.
    split; [reflexivity|]. split; [reflexivity|]. split; [exact HB|]. split; [exact HS1|]. split; [exact M1|]. split; [exact M2|]. split; [apply mksum_SC|]. split; [exact V1|]. split.
    + eapply ctr_ok; [exact Ec|reflexivity|apply Rdy_app; split; assumption|eapply SMl_adv; [exact RS|exact H7|lia|exact V2]|exact V3|exact V4].
    + intros x1 Q1 Q2. rewrite L_app in Q2. eapply SMl_SM; [exact RB|exact V3|exact Q1|apply (V5 x1 Q1 Q2)].
Qed.

(* the same without knowing that the new item is still alive *)
Lemma push_weak it s i c0 N F a its x0 D e0 st te vt st' dv : IT Y k0 it (low i c0) N F a -> LT Y k0 it i N s -> sg s = 1%sint63 -> nv (sdl s) dv -> sr i <= x0 ->
  STK (e0 :: st) its (lat i x0) D -> nv te vt -> L its (lat i x0) <= vt -> push cx (Leaf it s) (e0 :: st) te = Some st' ->
  exists e, st' = e :: e0 :: st /\ eb e = Leaf it s /\ (exists hv, nv (ehv e) hv /\ SMl (eps e) (i :: its) x0 hv) /\ exists d, nv (sdl (eps e)) d /\ d <= dv.
Proof.
  intros H1 H3 H4 Hd H2 HS0 Ht Hl HP. pose proof (IT_good _ _ _ _ _ _ H1) as Gd. pose proof (STK_Rdy _ _ _ _ HS0) as RS. unfold push in HP. cbn [bsum] in HP.
  destruct (btr cx (Leaf it s) (sdl (eps e0))) as [xo|] eqn:Eb; [|discriminate HP]. destruct (mindl cx (sdl s) xo) as [[dl lf']|] eqn:Em; [|discriminate HP].
  destruct (ctr (eps e0) s) as [t|] eqn:Ec; [|discriminate HP].
  match type of HP with (match ?X with Some _ => _ | None => _ end) = _ => destruct X as [hv|] eqn:E2; [|discriminate HP] end. injection HP as <-.
  pose proof HS0 as [ie [ir [db' [da [d [hv' [Eits [-> [_ [_ [N3 [_ [_ [N6 [N7 _]]]]]]]]]]]]]]]. pose proof (STK_D _ _ _ _ HS0) as LD. cbn [le_o] in LD.
  destruct (hv_leaf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H1 H3 H4 H2 HS0 Ht Hl N6 E2) as [vh [lob [V1 [V2 [V3 [V4 V5]]]]]].
  eexists. split; [reflexivity|]. cbn [eb eps ehv]. split; [reflexivity|]. split.
  - exists vh. split; [exact V1|]. change (i :: its) with ([i] ++ its). eapply ctr_ok; [exact Ec|reflexivity| |eapply SMl_adv; [exact RS|exact N7|cbn [L]; lia|exact V2]|exact V3|exact V4].
    apply Rdy_app. split; [split; [exact H2|split; [exact Gd|exact I]]|exact RS].
  - pose proof (ftr_ok _ _ _ _ _ _ _ _ _ _ _ H1 H3 H4 H2 N3 LD Eb) as PB. unfold mindl in Em. unfold mksum. cbn [sdl]. destruct xo as [x|]; cbn [PO] in PB.
    + destruct PB as [vx [P1 _]]. pose proof (ncmp_spec Y k0 cx Hcx _ _ _ _ P1 Hd) as C1. destruct (ncmp cx x (sdl s)) as [[| |]|]; cbn [cmpP] in C1; [| | |discriminate Em]; injection Em as <- <-.
      * exists dv. split; [exact Hd|lia].
      * exists vx. split; [exact P1|lia].
      * exists dv. split; [exact Hd|lia].
    + injection Em as <- <-. exists dv. split; [exact Hd|lia].
Qed.
Lemma fex_weak it s i c0 N F a its x0 D e st h vh hv o : IT Y k0 it (low i c0) N F a -> LT Y k0 it i N s -> sg s = 1%sint63 -> sr i <= x0 -> eb e = Leaf it s ->
  STK st its (lat i x0) D -> nv (ehv e) hv -> SMl (eps e) (i :: its) x0 hv -> nv h vh -> L its (lat i x0) <= vh -> fex cx (e :: st) h = Some o -> PO (i :: its) x0 vh o.
Proof.
  intros H1 H3 H4 H2 He HS0 H6 H7 Hh Hl. pose proof (IT_good _ _ _ _ _ _ H1) as Gd. assert (Rdy [i] x0) as Ri by (split; [exact H2|split; [exact Gd|exact I]]).
  cbn [fex]. rewrite He. destruct (leb cx (ehv e) h) eqn:El.
  - intros E. eapply evalf_ok; [exact H7|exact Hh|eapply leb_ok; eassumption|exact Hl|exact E].
  - destruct (fex cx st h) as [yo|] eqn:Ef; [|discriminate]. pose proof (fex_ok _ _ _ _ _ _ _ HS0 Hh Hl Ef) as P0. destruct yo as [y|]; cbn [PO] in P0.
    + destruct P0 as [vy [Q1 [Q2 Q3]]]. intros E. pose proof (ftr_ok _ _ _ _ _ _ _ _ _ _ _ H1 H3 H4 H2 Q1 Q2 E) as B0. change (i :: its) with ([i] ++ its). destruct o as [x|]; cbn [PO] in *.
      * destruct B0 as [vx [B1 [B2 B3]]]. exists vx. split; [exact B1|]. split; [exact B2|]. eapply PassAt_app; eassumption.
      * intros x Hx HP. apply PassAt_inv in HP as [P1 P2]. assert (L [i] x0 <= L [i] x) as M by (apply (L_mono [i] x0); [exact Ri|lia]).
        pose proof (PA_unique its (lat i x0) (L [i] x) vy vh (STK_Rdy _ _ _ _ HS0) M Q2 P2 Q3) as U. rewrite U in P1. exact (B0 x Hx P1).
    + intros E. injection E as <-. intros x Hx HP. change (i :: its) with ([i] ++ its) in HP. apply PassAt_inv in HP as [_ P2]. apply (P0 (L [i] x)); [apply (L_mono [i] x0); [exact Ri|lia]|exact P2].
Qed.

(* ---- joining blocks ---- *)
Lemma node_ok l r b il ir x0 da db : BK r ir x0 db -> BK l il (L ir x0) da -> SM (bsum l) il (L ir x0) -> SM (bsum r) ir x0 -> node cx l r = Some b ->
  exists d, BK b (ir ++ il) x0 d /\ SM (bsum b) (ir ++ il) x0.
Proof.
  intros HR HL SL SR. unfold node. cbv zeta. pose proof (BK_Rdy _ _ _ _ HR) as RR. pose proof (BK_Rdy _ _ _ _ HL) as RL.
  destruct (btr cx r (sdl (bsum l))) as [xo|] eqn:Eb; [|discriminate]. destruct (mindl cx (sdl (bsum r)) xo) as [[dl lf]|] eqn:Em; [|discriminate].
  destruct (ctr (bsum l) (bsum r)) as [t|] eqn:Ec; [|discriminate]. intros E. injection E as <-.
  pose proof (btr_ok _ _ _ _ _ _ _ HR (BK_nv _ _ _ _ HL) (BK_d _ _ _ _ HL) Eb) as PB.
  destruct (mindl_ok _ _ _ _ _ _ _ _ RR (BK_nv _ _ _ _ HR) (BK_d _ _ _ _ HR) PB Em) as [d [M1 M2]].
  match goal with |- context [Node l r lf ?s0] => set (s := s0) end.
  assert (SM s (ir ++ il) x0) as S.
  { unfold SM. rewrite L_app. eapply ctr_ok; [exact Ec|reflexivity|apply Rdy_app; split; assumption|exact SL|exact SR|]. intros z y Hz _ _. exact Hz. }
  exists d. split; [|exact S]. cbn [BK]. exists il, ir, da, db. split; [reflexivity|]. split; [exact HR|]. split; [exact HL|]. split; [exact M1|]. split; [exact M2|]. split; [exact S|]. split; [apply mksum_SC|].
  unfold s, mksum. cbn [scl]. destruct (scl (bsum l)); [|discriminate]. destruct (scl (bsum r)); [auto|discriminate].
Qed.

(* lists of blocks, leftmost first *)
Fixpoint BLS (F : bool) (bs : list blk) (its : list sit) (x0 : Z) : Prop := match bs with
  | [] => its = []
  | b :: bs => exists ib irest d, its = irest ++ ib /\ BLS F bs irest x0 /\ BK b ib (L irest x0) d /\ (F = true -> SM (bsum b) ib (L irest x0)) end.
Lemma BLS_snoc new : forall iab ir r x0 db, BLS false new iab (L ir x0) -> BK r ir x0 db -> BLS false (new ++ [r]) (ir ++ iab) x0.
Proof.
  induction new as [|b new IH]; intros iab ir r x0 db H HB; cbn [app BLS] in *.
  - subst iab. exists ir, [], db. rewrite app_nil_r. split; [reflexivity|]. split; [reflexivity|]. split; [exact HB|discriminate].
  - destruct H as [ib [irest [d [-> [H1 [H2 _]]]]]]. exists ib, (ir ++ irest), d. split; [apply app_assoc|]. split; [eapply IH; eassumption|]. rewrite L_app. split; [exact H2|discriminate].
Qed.
Lemma pushes_ok F bs : forall st st' its0 its x0 D te vt, BLS F bs its0 x0 -> STK st its (L its0 x0) D -> nv te vt -> L its (L its0 x0) <= vt -> pushes cx bs st te = Some st' ->
  exists D', STK st' (its0 ++ its) x0 D'.
Proof.
  induction bs as [|b bs IH]; intros st st' its0 its x0 D te vt H HS0 Ht Hl; cbn [pushes BLS] in *.
  - subst its0. intros E. injection E as <-. exists D. exact HS0.
  - destruct H as [ib [irest [d [-> [H1 [H2 _]]]]]]. destruct (push cx b st te) as [st1|] eqn:Ep; [|discriminate]. rewrite L_app in HS0, Hl.
    destruct (push_ok _ _ _ _ _ _ _ _ _ _ H2 HS0 Ht Hl Ep) as [d1 H3]. rewrite <- app_assoc. eapply IH; [exact H1|exact H3|exact Ht|]. rewrite L_app. exact Hl.
Qed.
Lemma pair_ok n : forall l l' its x0, (length l <= n)%nat -> BLS true l its x0 -> pair cx l = Some l' -> BLS true l' its x0.
Proof.
  induction n as [|n IH]; intros l l' its x0 Hn H; destruct l as [|a [|b r]]; cbn [pair]; try (intros E; injection E as <-; exact H); [cbn in Hn; lia|].
  destruct (node cx a b) as [nb|] eqn:En; [|discriminate]. destruct (pair cx r) as [t|] eqn:Ep; [|discriminate]. intros E. injection E as <-.
  cbn [BLS] in H. destruct H as [ia [i1 [da [-> [[ib [i2 [db [-> [H1 [H2 H3]]]]]] [H4 H5]]]]]]. rewrite L_app in H4, H5.
  destruct (node_ok _ _ _ _ _ _ _ _ H2 H4 (H5 eq_refl) (H3 eq_refl) En) as [d [N1 N2]]. cbn [BLS]. exists (ib ++ ia), i2, d. split; [symmetry; apply app_assoc|].
  split; [apply (IH r); [cbn in Hn; lia|exact H1|exact Ep]|]. split; [exact N1|intros _; exact N2].
Qed.
Lemma build_ok n : forall l b its x0, BLS true l its x0 -> build cx n l = Some b -> exists d, BK b its x0 d /\ SM (bsum b) its x0.
Proof.
  induction n as [|n IH]; intros l b its x0 H; cbn [build]; [discriminate|]. destruct l as [|a [|a' r]]; [discriminate| |].
  - intros E. injection E as <-. cbn [BLS] in H. destruct H as [ib [irest [d [-> [-> [H1 H2]]]]]]. exists d. split; [exact H1|exact (H2 eq_refl)].
  - destruct (pair cx (a :: a' :: r)) as [l'|] eqn:Ep; [|discriminate]. intros E. eapply IH; [|exact E]. eapply pair_ok; [reflexivity|exact H|exact Ep].
Qed.
Lemma absorb_ok st : forall b st' t te ib its x0 d D vt vte, BK b ib x0 d -> SM (bsum b) ib x0 -> STK st its (L ib x0) D -> nv t vt -> vt < L its (L ib x0) -> nv te vte -> L its (L ib x0) <= vte ->
  absorb cx b st t te = Some st' -> exists d', STK st' (ib ++ its) x0 (Some d').
Proof.
  induction st as [|e st IH]; intros b st' t te ib its x0 d D vt vte HB HM0 HS0 Ht Hlt Hte Hle; cbn [absorb]; [intros E; eapply push_ok; eassumption|].
  match goal with |- (if ?c then _ else _) = _ -> _ => destruct c eqn:Ec end; [|intros E; eapply push_ok; eassumption].
  assert (leb cx (ehv e) t = true) as El by (destruct (leb cx (ehv e) t); [reflexivity|]; destruct (sg (bsum (eb e)) <=? 2 * sg (bsum b))%sint63; discriminate Ec).
  destruct (node cx (eb e) b) as [n|] eqn:En; [|discriminate]. destruct HS0 as [ie [ir [db [da [d1 [hv [-> [-> [H1 [H2 [_ [_ [_ [H6 [_ H8]]]]]]]]]]]]]]].
  pose proof (leb_ok _ _ _ _ H6 Ht El) as Hh. destruct (node_ok _ _ _ _ _ _ _ _ HB H1 (H8 (L ib x0) ltac:(lia) ltac:(lia)) HM0 En) as [d2 [N1 N2]].
  rewrite L_app in Hlt, Hle. intros E. rewrite app_assoc. eapply (IH n st' t te (ib ++ ie) ir x0); try eassumption; rewrite L_app; eassumption.
Qed.
Fixpoint BLE (es : list entry) (its : list sit) (x0 h : Z) : Prop := match es with
  | [] => its = []
  | e :: es => exists ib irest d hv, its = irest ++ ib /\ BLE es irest x0 h /\ BK (eb e) ib (L irest x0) d /\ nv (ehv e) hv /\ (hv < h -> SM (bsum (eb e)) ib (L irest x0)) end.
Lemma BLE_BLS es : forall its x0 h, BLE es its x0 h -> BLS false (map eb es) its x0.
Proof. induction es as [|e es IH]; intros its x0 h H; [exact H|]. destruct H as [ib [irest [d [hv [-> [H1 [H2 _]]]]]]]. exists ib, irest, d. split; [reflexivity|]. split; [eapply IH, H1|]. split; [exact H2|discriminate]. Qed.
Lemma BLE_full t vt es : nv t vt -> forall its x0 h, BLE es its x0 h -> vt < h -> forallb (fun e => leb cx (ehv e) t) es = true -> BLS true (map eb es) its x0.
Proof.
  intros Ht. induction es as [|e es IH]; intros its x0 h H Hh HF; [exact H|]. cbn [forallb] in HF. apply andb_prop in HF as [F1 F2]. destruct H as [ib [irest [d [hv [-> [H1 [H2 [H3 H4]]]]]]]].
  exists ib, irest, d. split; [reflexivity|]. split; [eapply IH; eassumption|]. split; [exact H2|]. intros _. apply H4. pose proof (leb_ok _ _ _ _ H3 Ht F1). lia.
Qed.
Lemma takel_ok n : forall st acc acc' rest iacc its x0 D, BLE acc iacc x0 (L its (L iacc x0)) -> STK st its (L iacc x0) D -> takel n st acc = (acc', rest) ->
  exists iacc' ir D', iacc ++ its = iacc' ++ ir /\ BLE acc' iacc' x0 (L its (L iacc x0)) /\ STK rest ir (L iacc' x0) D'.
Proof.
  induction n as [|n IH]; intros st acc acc' rest iacc its x0 D HA HS0 E; cbn [takel] in E; [injection E as <- <-; exists iacc, its, D; auto|].
  destruct st as [|e st]; [injection E as <- <-; exists iacc, its, D; auto|]. destruct HS0 as [ie [ir [db [da [d1 [hv [-> [-> [H1 [H2 [_ [_ [_ [H6 [_ H8]]]]]]]]]]]]]]].
  rewrite L_app in *. rewrite <- (L_app iacc ie) in *. rewrite app_assoc. eapply IH; [|exact H2|exact E]. cbn [BLE]. exists ie, iacc, db, hv. split; [reflexivity|]. split; [exact HA|]. split; [exact H1|]. split; [exact H6|].
  intros Q. apply H8; [lia|]. rewrite <- L_app. rewrite <- L_app in Q. rewrite <- app_assoc in Q. rewrite !L_app in *. exact Q.
Qed.
Lemma compact_ok st st' its x0 D t vt te vte : STK st its x0 D -> nv t vt -> vt < L its x0 -> nv te vte -> L its x0 <= vte -> compact cx st t te = Some st' -> exists D', STK st' its x0 D'.
Proof.
  intros HS0 Ht Hlt Hte Hle. unfold compact. destruct (takel topn st []) as [rtop rest] eqn:E1. destruct (takel topn rest []) as [rmid rest'] eqn:E2.
  match goal with |- (if ?c then _ else _) = _ -> _ => destruct c eqn:Ec end; [intros E; injection E as <-; exists D; exact HS0|].
  apply orb_false_iff in Ec as [_ Ec]. apply negb_false_iff in Ec. destruct (build cx 10 (map eb rmid)) as [b|] eqn:Eb; [|discriminate].
  destruct (absorb cx b rest' t te) as [st1|] eqn:Ea; [|discriminate]. intros E.
  destruct (takel_ok topn st [] rtop rest [] its x0 D eq_refl HS0 E1) as [itop [irest [D1 [Q1 [Q2 Q3]]]]]. cbn [Datatypes.app L] in Q1, Q2. rewrite Q1 in *. clear Q1 its. rewrite L_app in *.
  destruct (takel_ok topn rest [] rmid rest' [] irest (L itop x0) D1 eq_refl Q3 E2) as [imid [ir2 [D2 [P1 [P2 P3]]]]]. cbn [Datatypes.app L] in P1, P2.
  destruct (build_ok _ _ _ _ _ (BLE_full _ _ _ Ht _ _ _ P2 Hlt Ec) Eb) as [d [B1 B2]]. rewrite P1 in *. clear P1 irest. rewrite L_app in *.
  destruct (absorb_ok _ _ _ _ _ _ _ _ _ _ _ _ B1 B2 P3 Ht Hlt Hte Hle Ea) as [d1 A1].
  eapply pushes_ok; [eapply BLE_BLS, Q2|exact A1|exact Hte|rewrite L_app; exact Hle|exact E].
Qed.

(* ---- taking blocks apart ---- *)
Lemma rmost_ok b : forall below t ib ibl x0 d D vt it below', BK b ib x0 d -> STK below ibl (L ib x0) D -> nv t vt -> L ibl (L ib x0) <= vt -> rmost cx b below t = Some (it, below') ->
  exists i ir s d' D', ib ++ ibl = i :: ir /\ BK (Leaf it s) [i] x0 d' /\ STK below' ir (lat i x0) D'.
Proof.
  induction b as [it0 s|l IHl r IHr lf s|s]; intros below t ib ibl x0 d D vt it below' HB HS0 Ht Hl; cbn [rmost]; [| |discriminate].
  - intros E. injection E as <- <-. pose proof HB as HB'. destruct HB as [i [c0 [N [F [a [-> _]]]]]]. exists i, ibl, s, d, D. split; [reflexivity|]. split; [exact HB'|exact HS0].
  - destruct HB as [il [ir [da [db [-> [H1 [H2 _]]]]]]]. rewrite L_app in HS0, Hl. destruct (push cx l below t) as [st|] eqn:Ep; [|discriminate]. destruct (push_ok _ _ _ _ _ _ _ _ _ _ H2 HS0 Ht Hl Ep) as [d1 P1].
    intros E. rewrite <- app_assoc. eapply (IHr st t ir (il ++ ibl)); [exact H1|exact P1|exact Ht|rewrite L_app; exact Hl|exact E].
Qed.
Lemma desc_ok b : forall below above t ib ibl x0 d D vt it s below' above', BK b ib x0 d -> STK below ibl (L ib x0) D -> nv t vt -> L ibl (L ib x0) <= vt ->
  desc cx b below above t = Some (it, s, below', above') ->
  exists i iab ibl' new xj D', ib ++ ibl = iab ++ i :: ibl' /\ above' = new ++ above /\ BLS false new iab x0 /\ BK (Leaf it s) [i] (L iab x0) xj /\ STK below' ibl' (lat i (L iab x0)) D' /\ PassAt iab d xj.
Proof.
  induction b as [it0 s0|l IHl r IHr lf s0|s0]; intros below above t ib ibl x0 d D vt it s below' above' HB HS0 Ht Hl; cbn [desc]; [| |discriminate].
  - intros E. injection E as <- <- <- <-. pose proof HB as HB'. destruct HB as [i [c0 [N [F [a [-> _]]]]]]. exists i, [], ibl, [], d, D. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact HB'|]. split; [exact HS0|split; reflexivity].
  - destruct HB as [il [ir [da [db [-> [H1 [H2 [_ [[_ [H4 _]] _]]]]]]]]]. rewrite L_app in HS0, Hl. destruct lf.
    + intros E. destruct H4 as [H4 _]. destruct (IHl _ _ _ _ _ _ _ _ _ _ _ _ _ H2 HS0 Ht Hl E) as [i [iab [ibl' [new [xj [D' [Q1 [Q2 [Q3 [Q4 [Q5 Q6]]]]]]]]]]].
      exists i, (ir ++ iab), ibl', (new ++ [r]), xj, D'. rewrite <- !app_assoc, Q1. split; [reflexivity|]. split; [exact Q2|]. split; [eapply BLS_snoc; eassumption|]. rewrite L_app. split; [exact Q4|]. split; [exact Q5|]. eapply PassAt_app; eassumption.
    + destruct (push cx l below t) as [st|] eqn:Ep; [|discriminate]. destruct (push_ok _ _ _ _ _ _ _ _ _ _ H2 HS0 Ht Hl Ep) as [d1 P1]. subst db.
      intros E. rewrite <- app_assoc. eapply (IHr st above t ir (il ++ ibl)); [exact H1|exact P1|exact Ht|rewrite L_app; exact Hl|exact E].
Qed.
Lemma findb_ok st : forall above t its x0 d vt it s below' above', STK st its x0 (Some d) -> nv t vt -> L its x0 <= vt -> findb cx st above t = Some (it, s, below', above') ->
  exists i iab ibl' new xj D', its = iab ++ i :: ibl' /\ above' = new ++ above /\ BLS false new iab x0 /\ BK (Leaf it s) [i] (L iab x0) xj /\ STK below' ibl' (lat i (L iab x0)) D' /\ PassAt iab d xj.
Proof.
  induction st as [|e st IH]; intros above t its x0 d vt it s below' above' HS0 Ht Hl; cbn [findb]; [discriminate|].
  destruct HS0 as [ie [ir [db [da [d1 [hv [-> [Q [H1 [H2 [_ [H4 _]]]]]]]]]]]]. injection Q as <-. rewrite L_app in Hl. destruct H4 as [_ H4]. destruct (eleft e).
  - destruct da as [a|]; [|destruct H4 as [_ H4]; discriminate H4]. destruct H4 as [[H4 _] _]. intros E. destruct (IH _ _ _ _ _ _ _ _ _ _ H2 Ht Hl E) as [i [iab [ibl' [new [xj [D' [Q1 [Q2 [Q3 [Q4 [Q5 Q6]]]]]]]]]]].
    exists i, (ie ++ iab), ibl', (new ++ [eb e]), xj, D'. rewrite <- !app_assoc, Q1. split; [reflexivity|]. split; [exact Q2|]. split; [eapply BLS_snoc; eassumption|]. rewrite L_app. split; [exact Q4|]. split; [exact Q5|]. eapply PassAt_app; eassumption.
  - assert (d = db) as -> by (destruct da; [apply H4|apply H4]). intros E. eapply desc_ok; eassumption.
Qed.
End Env.
End Stack.

(** * The head between two exposures, computed and real *)
Module Head.
Import List Arith ZArith Znumtheory Lia Bool PrimInt63 Uint63 Sint63. Import ListNotations.
Import Word Mach Num Visit Prof Item Stack.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Local Open Scope Z_scope.
Notation i0 := 0%sint63 (only parsing). Notation i1 := 1%sint63 (only parsing). Notation im1 := (-1)%sint63 (only parsing). Notation i12 := 12%sint63 (only parsing).
Lemma sz1 : sz i1 = 1. Proof. reflexivity. Qed.
Lemma szm1 : sz im1 = -1. Proof. reflexivity. Qed.
Lemma eok_ok w w' o : eok w w' o = true -> 2 * Z.of_nat o + e1 w' = 1 + e1 w.
Proof. unfold eok, e1. intros H. apply Nat.eqb_eq in H. lia. Qed.
Lemma hrun_ok n : forall j w k v b, hrun n j w k = Some (v, b) -> 0 <= sz k -> sz k + Z.of_nat n <= 1000000 ->
  exists q Je we, sz v = sz k + Z.of_nat q /\ (q <= n)%nat /\ hsteps q j w Je we /\ hend Je we b.
Proof.
  induction n as [|n IH]; intros j w k v b H Hk Hn; cbn [hrun] in H; [discriminate|].
  destruct (hact j w) as [j' w' o [|]| |] eqn:Ea; try discriminate H.
  - destruct (eok w w' o) eqn:Eo; [|discriminate H]. assert (sz (k + 1)%sint63 = sz k + 1) as Ek by (rewrite s_add; change (sz 1) with 1; lia).
    destruct (IH _ _ _ _ _ H ltac:(lia) ltac:(lia)) as [q [Je [we [Q1 [Q2 [Q3 Q4]]]]]]. exists (S q), Je, we. split; [lia|]. split; [lia|]. split; [|exact Q4].
    exists j', w', o. split; [exact Ea|]. split; [apply eok_ok, Eo|exact Q3].
  - destruct (eok w w' o) eqn:Eo; [|discriminate H]. injection H as <- <-. exists O, j, w. split; [lia|]. split; [lia|]. split; [split; reflexivity|].
    exists j', w', o. split; [exact Ea|apply eok_ok, Eo].
  - injection H as <- <-. exists O, j, w. split; [lia|]. split; [lia|]. split; [split; reflexivity|exact Ea].
Qed.
Lemma hsteps_det n : forall j w Ja wa Jb wb, hsteps n j w Ja wa -> hsteps n j w Jb wb -> Ja = Jb /\ wa = wb.
Proof.
  induction n as [|n IH]; intros j w Ja wa Jb wb H1 H2; cbn [hsteps] in *.
  - destruct H1 as [-> ->], H2 as [-> ->]. split; reflexivity.
  - destruct H1 as [j1 [w1 [o1 [E1 [_ H1]]]]], H2 as [j2 [w2 [o2 [E2 [_ H2]]]]]. rewrite E1 in E2. injection E2 as <- <- <-. eapply IH; eassumption.
Qed.
Lemma hsteps_app n m : forall j w Ja wa Jb wb, hsteps n j w Ja wa -> hsteps m Ja wa Jb wb -> hsteps (n + m) j w Jb wb.
Proof.
  induction n as [|n IH]; intros j w Ja wa Jb wb H1 H2.
  - destruct H1 as [-> ->]. exact H2.
  - destruct H1 as [j1 [w1 [o1 [E1 [E2 H1]]]]]. exists j1, w1, o1. split; [exact E1|]. split; [exact E2|]. eapply IH; eassumption.
Qed.
Lemma hat_ok n : forall j w k j' w' N Je we, hat n j w k = Some (j', w') -> 0 <= sz k -> hsteps (Z.to_nat (sz k) + N) j w Je we ->
  hsteps (Z.to_nat (sz k)) j w j' w'.
Proof.
  induction n as [|n IH]; intros j w k j' w' N Je we H Hk HS0; cbn [hat] in H; rewrite eq_c in H; change (sz 0) with 0 in H; destruct (Z.eqb_spec (sz k) 0) as [Q|Q].
  - injection H as <- <-. rewrite Q. split; reflexivity.
  - discriminate H.
  - injection H as <- <-. rewrite Q. split; reflexivity.
  - pose proof (sb k). assert (sz (k - 1)%sint63 = sz k - 1) as Ek by (rewrite s_sub; change (sz 1) with 1; lia).
    replace (Z.to_nat (sz k)) with (S (Z.to_nat (sz (k - 1)%sint63))) in * by lia.
    destruct HS0 as [j1 [w1 [o [E1 [E2 HS0]]]]]. rewrite E1 in H. exists j1, w1, o. split; [exact E1|]. split; [exact E2|]. eapply IH; [exact H|lia|exact HS0].
Qed.

Section Env.
Variables Y k0 : Z.
Notation nv := (Num.nv Y k0).
Definition HDR (h : head) (m : hsem) : Prop :=
  mj m = hj h /\ mw m = hw h /\ nv (h0 h) (m0 m) /\ nv (te h) (mt m) /\ mh m = hhalt h.
Lemma mkhead_ok j w x v h : mkhead j w x = Some h -> nv x v -> exists m, HDR h m /\ HS m j w v /\ m0 m = v.
Proof.
  unfold mkhead. intros H Hx. destruct (hrun 100 j w 0) as [[n b]|] eqn:E; [|discriminate H]. injection H as <-.
  destruct (hrun_ok _ _ _ _ _ _ E ltac:(change (sz 0) with 0; lia) ltac:(change (sz 0) with 0; lia)) as [q [Je [we [Q1 [Q2 [Q3 Q4]]]]]]. change (sz 0) with 0 in Q1.
  exists (HM j w v (v + Z.of_nat q) b). split; [|split; [|reflexivity]].
  - split; [reflexivity|]. split; [reflexivity|]. split; [exact Hx|]. split; [|reflexivity]. eapply nv_eq; [apply addk_spec, Hx|]. cbn [mt]. lia.
  - unfold HS. cbn [m0 mt mj mw mh]. split; [lia|]. rewrite Z.sub_diag. split; [split; reflexivity|]. exists Je, we.
    replace (Z.to_nat (v + Z.of_nat q - v)) with q by lia. split; assumption.
Qed.
Variable cx : ctx.
Hypothesis Hcx : cxok Y k0 cx.
Lemma head_at_ok h m j w x t j' w' : HDR h m -> HS m j w x -> nv t x -> head_at cx h t = Some (j', w') -> j' = j /\ w' = w.
Proof.
  intros [H1 [H2 [H3 [H4 H5]]]] [B0 [HA [Je [we [HE HX]]]]] Ht H. unfold head_at in H.
  pose proof (nsmall_spec Y k0 cx Hcx _ _ (nsub_spec Y k0 _ _ _ _ Ht H3)) as S0. destruct (nsmall cx (nsub t (h0 h))) as [k| |]; try discriminate H.
  rewrite <- H1, <- H2 in H. rewrite S0 in HA.
  assert (hsteps (Z.to_nat (sz k)) (mj m) (mw m) j' w') as G.
  { eapply (hat_ok _ _ _ _ _ _ (Z.to_nat (mt m - x))); [exact H|lia|]. eapply hsteps_app; [exact HA|exact HE]. }
  destruct (hsteps_det _ _ _ _ _ _ _ G HA) as [-> ->]. split; reflexivity.
Qed.
End Env.
End Head.

(** * One event of the machine of module Mach is a run of the real one *)
Module Step.
Import Individual62.
Import List Arith ZArith Lia Bool. Import ListNotations.
Import Word Mach Num Visit Prof Item Stack Head.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Local Open Scope Z_scope.
Notation "c -->* c'" := (c -[ tm ]->* c') (at level 40).

(* ---- the words of a part of the tape ---- *)
Definition le1 (e : Z) (r : list (nat * word)) : Z := match r with [] => e | (_, w) :: _ => e1 w end.
Fixpoint Rp (its : list sit) (x e : Z) (rws : list (nat * word)) : Prop :=
  match its, rws with
  | [], [] => True
  | i :: t, (g, w) :: r => sr i <= x /\ good i /\ w = wat i x /\ w <> [] /\ 2 * Z.of_nat g + le1 e r = cat i x /\ Rp t (lat i x) e r
  | _, _ => False end.
Lemma e1_lw h a b : e1 (lw h (a ++ b)) = le1 (e1 (lw h b)) a.
Proof. destruct a as [|[g w] a]; reflexivity. Qed.
Lemma Rl_app a : forall b x h rws, Rl (a ++ b) x h rws <-> exists r1 r2, rws = r1 ++ r2 /\ Rp a x (e1 (lw h r2)) r1 /\ Rl b (L a x) h r2.
Proof.
  induction a as [|i a IH]; intros b x h rws.
  - cbn [Datatypes.app L]. split.
    + intros H. exists (@nil (nat * word)), rws. split; [reflexivity|]. split; [exact I|exact H].
    + intros [r1 [r2 [-> [H1 H2]]]]. destruct r1; [exact H2|destruct H1].
  - split.
    + destruct rws as [|[g w] r]; [intros []|]. intros [H1 [H2 [H3 [H4 [H5 H6]]]]]. apply IH in H6 as [r1 [r2 [-> [Q1 Q2]]]]. exists ((g, w) :: r1), r2.
      split; [reflexivity|]. split; [|exact Q2]. cbn [Rp]. rewrite e1_lw in H5. repeat (split; [assumption|]). exact Q1.
    + intros [r1 [r2 [-> [H1 H2]]]]. destruct r1 as [|[g w] r1]; [destruct H1|]. destruct H1 as [H1 [H3 [H4 [H5 [H6 H7]]]]]. cbn [Datatypes.app Rl]. rewrite e1_lw.
      repeat (split; [assumption|]). apply IH. exists r1, r2. split; [reflexivity|]. split; [exact H7|exact H2].
Qed.
Lemma e1_app a w : w <> [] -> e1 (a ++ w) = e1 w.
Proof. intros H. destruct (exists_last H) as [w0 [c ->]]. unfold e1, ee. rewrite app_assoc, !last_last. reflexivity. Qed.
Lemma flatw_app a b : flatw (a ++ b) = flatw a ++ flatw b.
Proof. unfold flatw. rewrite map_app, concat_app. reflexivity. Qed.
Lemma flatw1 g w : flatw [(g, w)] = repeat 3%nat g ++ w.
Proof. unfold flatw. cbn [map fst snd List.concat]. apply app_nil_r. Qed.
Lemma at0 i : wat i (sr i) = sw i /\ lat i (sr i) = sl i /\ cat i (sr i) = sc i.
Proof. unfold wat, lat, cat, ix. rewrite Z.sub_diag. cbn [Z.to_nat wn Pn Tn]. split; [reflexivity|]. lia. Qed.

(* two items without a gap are one item *)
Lemma merge_item v iab i ia ir x K : Live v (iab ++ i :: ia :: ir) x K -> cat i (L iab x) <= 1 ->
  let xj := L iab x in let tb := lat i xj in let i' := SI (wat ia tb ++ wat i xj) xj (lat ia tb) (cat ia tb) in good i' ->
  exists v', cfgV v' = cfgV v /\ vt v' = vt v /\ vJ v' = vJ v /\ vh v' = vh v /\ Live v' (iab ++ i' :: ir) x K.
Proof.
  intros [Hok [HR Hg]] Hc xj tb i' Hgood. apply Rl_app in HR as [r1 [r2 [E [R1 R2]]]].
  destruct r2 as [|[g w] r2]; [destruct R2|]. destruct R2 as [A1 [A2 [A3 [A4 [A5 R2]]]]]. destruct r2 as [|[g2 w2] r2]; [destruct R2|].
  destruct R2 as [B1 [B2 [B3 [B4 [B5 R2]]]]]. cbn [lw] in A5. pose proof (e1_01 w2). assert (g = O) as -> by lia.
  set (rn := r1 ++ (g2, w2 ++ w) :: r2). pose proof (at0 i') as [Q1 [Q2 Q3]]. change (sr i') with (L iab x) in Q1, Q2, Q3.
  assert (flat (vh v) (rev rn) (vge v) = flat (vh v) (vws v) (vge v)) as F.
  { rewrite <- (rev_involutive (vws v)), E. unfold rn, flat. rewrite !rev_app_distr. cbn [rev]. rewrite !flatw_app, !flatw1. cbn [repeat Datatypes.app]. rewrite <- !app_assoc. reflexivity. }
  exists (mkV (vJ v) (vh v) (rev rn) (vge v) (vt v)). split; [unfold cfgV; cbn [vJ vh vws vge vt]; rewrite F; reflexivity|]. do 3 (split; [reflexivity|]).
  split; [|split].
  - destruct Hok as [O1 O2]. split; [cbn [vh vws vge]; rewrite F; exact O1|exact O2].
  - cbn [vh vws]. rewrite rev_involutive. apply Rl_app. exists r1, ((g2, w2 ++ w) :: r2). split; [reflexivity|]. split.
    + cbn [lw] in *. rewrite e1_app by assumption. exact R1.
    + cbn [Rl]. rewrite Q1, Q2, Q3. split; [apply Z.le_refl|]. split; [exact Hgood|]. split; [change (sw i') with (wat ia tb ++ wat i xj); rewrite B3, A3; reflexivity|].
      split; [destruct w2; [congruence|discriminate]|]. split; [exact B5|exact R2].
  - cbn [vge vh vws]. rewrite rev_involutive. rewrite E in Hg. unfold rn. rewrite e1_lw in *. cbn [lw] in *. rewrite e1_app by assumption. exact Hg.
Qed.
(* the leftmost item joins the head *)
Lemma merge_head v iab i x K : Live v (iab ++ [i]) x K -> cat i (L iab x) <= 1 ->
  exists v', cfgV v' = cfgV v /\ vt v' = vt v /\ vJ v' = vJ v /\ vh v' = vh v ++ wat i (L iab x) /\ Live v' iab x K.
Proof.
  intros [Hok [HR Hg]] Hc. apply Rl_app in HR as [r1 [r2 [E [R1 R2]]]].
  destruct r2 as [|[g w] r2]; [destruct R2|]. destruct R2 as [A1 [A2 [A3 [A4 [A5 R2]]]]]. destruct r2 as [|]; [|destruct R2].
  cbn [lw] in A5. pose proof (e1_01 (vh v)). assert (g = O) as -> by lia.
  assert (flat (vh v ++ w) (rev r1) (vge v) = flat (vh v) (vws v) (vge v)) as F.
  { rewrite <- (rev_involutive (vws v)), E. unfold flat. rewrite rev_app_distr. cbn [rev Datatypes.app]. unfold flatw at 2. cbn [map fst snd repeat Datatypes.app List.concat]. rewrite <- !app_assoc. reflexivity. }
  exists (mkV (vJ v) (vh v ++ w) (rev r1) (vge v) (vt v)). split; [unfold cfgV; cbn [vJ vh vws vge vt]; rewrite F; reflexivity|]. do 2 (split; [reflexivity|]).
  split; [cbn [vh]; rewrite A3; reflexivity|]. split; [|split].
  - destruct Hok as [O1 O2]. split; [cbn [vh vws vge]; rewrite F; exact O1|]. cbn [vh]. destruct (vh v); [congruence|discriminate].
  - cbn [vh vws]. rewrite rev_involutive. rewrite <- (app_nil_r iab). apply Rl_app. exists r1, (@nil (nat * word)). split; [symmetry; apply app_nil_r|]. split; [|exact I].
    cbn [lw] in *. rewrite e1_app by assumption. exact R1.
  - cbn [vge vh vws]. rewrite rev_involutive. rewrite E, e1_lw in Hg. rewrite <- (app_nil_r r1), e1_lw. cbn [lw] in *. rewrite e1_app by assumption. exact Hg.
Qed.

(* ---- single visits ---- *)
Lemma vgo_step v its x K m : Live v its x K -> HS m (vJ v) (vh v) (L its x) -> badl its x = false -> ~ PassAt its x (mt m) ->
  exists J1 h1 rws' o, vis_go (S (length (vws v))) (vJ v) (vh v) (rev (vws v)) = VR J1 h1 rws' o true /\ Rl its (x + 1) h1 rws' /\
    2 * Z.of_nat o + e1 (lw h1 rws') = 1 + e1 (lw (vh v) (rev (vws v))) /\ HS m J1 h1 (L its (x + 1)).
Proof.
  intros [Hok [HR Hg]] HH0 HB HN.
  pose proof (visit its x (vh v) (rev (vws v)) (S (length (vws v))) (vJ v) HR HB ltac:(rewrite length_rev; lia)) as V.
  destruct (L_S its x (Rl_Rdy _ _ _ _ HR)) as [EL _]. destruct (pas its x) eqn:HP; cbn [bz] in EL.
  - destruct HH0 as [B0 [HA [Je [we [HE HX]]]]]. assert (L its x <> mt m) as Hne by (intros Q; apply HN; split; assumption).
    replace (Z.to_nat (mt m - L its x)) with (S (Z.to_nat (mt m - L its (x + 1)))) in HE by lia. destruct HE as [J1 [w1 [o [A1 [E1 HE]]]]].
    rewrite A1 in V. destruct (V E1) as [rws' [o' [V1 [V2 V3]]]]. exists J1, w1, rws', o'. split; [exact V1|]. split; [exact V2|]. split; [exact V3|].
    split; [lia|]. split; [|exists Je, we; split; assumption].
    replace (Z.to_nat (L its (x + 1) - m0 m)) with (S (Z.to_nat (L its x - m0 m))) by lia. eapply hsteps_snoc; eassumption.
  - destruct V as [rws' [o' [V1 [V2 V3]]]]. exists (vJ v), (vh v), rws', o'. rewrite EL, Z.add_0_r. auto.
Qed.
(* the visit after the full frame leaves a new [2] at the right end *)
Lemma vis_new v its x K m : Live v its x K -> vt v = false -> HS m (vJ v) (vh v) (L its x) -> badl its x = false -> ~ PassAt its x (mt m) -> 0 <= K + x - 1 ->
  good (SI [2%nat] 0 (x + 1) (K + x - 1)) ->
  exists v', cfgV v -->* cfgV v' /\ Live v' (SI [2%nat] 0 (x + 1) (K + x - 1) :: its) 0 0 /\ vt v' = true /\ HS m (vJ v') (vh v') (L its (x + 1)).
Proof.
  intros HL Ht HH0 HB HN HK Hgood. destruct (vgo_step _ _ _ _ _ HL HH0 HB HN) as [J1 [h1 [rws' [o [V1 [V2 [V3 V4]]]]]]]. destruct HL as [Hok [HR Hg]].
  pose proof (e1_01 (lw h1 rws')). destruct (vge v + o)%nat as [|ge2] eqn:Eg; [lia|].
  assert (vis v = FNext (mkV J1 h1 (rev rws' ++ [(ge2, [2%nat])]) 0 true)) as E by (unfold vis; rewrite V1, Ht, Eg; reflexivity).
  destruct (vis_step _ _ Hok E) as [S1 S2]. eexists. split; [exact S1|]. cbn [vt vJ vh]. split; [|split; [reflexivity|exact V4]].
  split; [exact S2|]. cbn [vh vws vge]. rewrite rev_app_distr, rev_involutive. cbn [rev Datatypes.app]. split; [|reflexivity].
  pose proof (at0 (SI [2%nat] 0 (x + 1) (K + x - 1))) as [Q1 [Q2 Q3]]. cbn [sr sw sl sc] in Q1, Q2, Q3. cbn [Rl]. rewrite Q1, Q2, Q3.
  split; [cbn [sr]; lia|]. split; [exact Hgood|]. split; [reflexivity|]. split; [discriminate|]. split; [lia|exact V2].
Qed.
Lemma flat_len v its x K : Live v its x K -> its <> [] \/ (2 <= length (vh v))%nat \/ 1 < K + x -> (2 <= length (flat (vh v) (vws v) (vge v)))%nat.
Proof.
  intros [[_ Hne] [HR Hg]] H. rewrite flat_rev_rev, !length_app, repeat_length. assert (1 <= length (vh v))%nat by (destruct (vh v); [congruence|cbn; lia]).
  destruct (rev (vws v)) as [|[g w] r] eqn:E.
  - destruct H as [H|[H|H]]; [destruct its; [congruence|destruct HR]|lia|]. pose proof (e1_01 (lw (vh v) [])). lia.
  - destruct its as [|i t]; [destruct HR|]. destruct HR as [_ [_ [_ [A4 _]]]]. cbn [rev]. rewrite flatw_snoc, !length_app. destruct w; [congruence|]. cbn [length]. lia.
Qed.
Lemma vis_end v its x K m : Live v its x K -> HS m (vJ v) (vh v) (mt m) -> mh m = true -> pas its x = true -> its <> [] \/ (2 <= length (vh v))%nat \/ 1 < K + x -> halts tm (cfgV v).
Proof.
  intros HL [_ [_ [Je [we [HE HX]]]]] Hm HP Hl. rewrite Z.sub_diag in HE. destruct HE as [-> ->]. rewrite Hm in HX. cbn [hend] in HX.
  pose proof (flat_len _ _ _ _ HL Hl) as Hlen. destruct HL as [Hok [HR Hg]].
  pose proof (visit its x (vh v) (rev (vws v)) (S (length (vws v))) (vJ v) HR (pas_nobad _ _ (Rl_Rdy _ _ _ _ HR) HP) ltac:(rewrite length_rev; lia)) as V.
  rewrite HP, HX in V. apply vis_halt; [exact Hok| |exact Hlen]. unfold vis. rewrite V. reflexivity.
Qed.
End Step.

(** * Merging, injecting and exposing, and the step of the machine *)
Module Run.
Import Individual62.
Import List Arith ZArith Lia Bool. Import ListNotations.
Import Word Mach Num Visit Prof Item Stack Head Step.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Local Open Scope Z_scope.
Notation "c -->* c'" := (c -[ tm ]->* c') (at level 40).

Section Env.
Variables Y k0 : Z.
Notation nv := (Num.nv Y k0).
Variable cx : ctx.
Hypothesis Hcx : cxok Y k0 cx.
Variable hid : list sit.
Variable hs : sum.
Variables xh dh : Z.
Hypothesis Hhid : HH Y k0 hid hs xh dh.
Hypothesis Hne : xh <= dh -> hid <> [].
Variable lookup : word -> option prof.
Hypothesis Hlk : forall w p, lookup w = Some p -> exists N F a, PS w p N F a.
Notation STK := (Stack.STK Y k0 hid hs xh dh).
Notation BK := (Stack.BK Y k0 hid hs xh dh).
Notation HDR := (Head.HDR Y k0).

Definition pnd (o : option num) (v : VS) (x : Z) : Prop := match o with None => vt v = true | Some t1 => vt v = false /\ nv t1 x end.
Definition INV (s : mst) (v : VS) (its : list sit) (x K : Z) : Prop := exists m D,
  Live v its x K /\ STK (stk s) its x D /\ nv (kend s) K /\ HDR (hd s) m /\ HS m (vJ v) (vh v) (L its x) /\ pnd (pend s) v x.

Lemma inv_adv st v its x K m D x1 : Live v its x K -> STK st its x D -> vt v = true -> HS m (vJ v) (vh v) (L its x) -> x <= x1 -> le_o x1 D ->
  (forall y, x <= y < x1 -> ~ PassAt its y (mt m)) ->
  exists v', cfgV v -->* cfgV v' /\ Live v' its x1 K /\ STK st its x1 D /\ vt v' = true /\ HS m (vJ v') (vh v') (L its x1).
Proof.
  intros HL HS0 Ht Hh Hx HD HN. destruct (advance (Z.to_nat (x1 - x)) v its x K m HL Ht Hh) as [v' [S1 [L1 [T1 H1]]]].
  - intros y Hy. split; [|apply HN; lia]. eapply STK_nobad; [exact Hhid|exact HS0|lia|]. destruct D; [cbn [le_o] in HD; lia|exact I].
  - replace (x + Z.of_nat (Z.to_nat (x1 - x))) with x1 in * by lia. exists v'. split; [exact S1|]. split; [exact L1|]. split; [eapply STK_adv; eassumption|]. split; assumption.
Qed.
Lemma leaf_BK it i c1 N F a b : IT Y k0 it (low i c1) N F a -> LB it i c1 -> leaf cx it = Some b -> exists d, BK b [i] (sr i) d.
Proof.
  intros HI HB Hb. destruct (leaf_ok Y k0 cx Hcx _ _ _ _ _ _ HI Hb) as [s [d [-> [E1 [[dv [D1 [D2 D3]]] [E2 [E3 E4]]]]]]].
  exists dv. cbn [Stack.BK]. exists i, c1, N, F, a. split; [reflexivity|]. split; [exact HB|]. split; [exact HI|].
  split; [split; [lia|exact D2]|]. split; [exact E3|]. split; [exact E1|]. split; [rewrite E2; exact D1|]. split; [destruct HB as [HB _]; eapply low_quiet; [exact HB|exact D3]|].
  split; intros Q; rewrite E4 in Q; destruct (itC it), (trC (str s)), (isC (sdl s)); try discriminate Q; [split; reflexivity|reflexivity].
Qed.
Lemma BK_ne b : forall its x0 d, BK b its x0 d -> its <> [].
Proof.
  induction b as [it s|l IHl r IHr lf s|s]; intros its x0 d H.
  - destruct H as [i [c1 [N [F [a [-> _]]]]]]. discriminate.
  - destruct H as [il [ir [da [db [-> [H1 _]]]]]]. specialize (IHr _ _ _ H1). destruct ir; [congruence|discriminate].
  - destruct H as [_ [-> [_ H]]]. apply Hne. lia.
Qed.

(* the failing item is glued to its left neighbour *)
Lemma do_merge_ok s v its x K m : Live v its x K -> STK (stk s) its x (Some x) -> nv (kend s) K -> HDR (hd s) m -> HS m (vJ v) (vh v) (L its x) -> pnd (pend s) v x ->
  forall s', do_merge cx lookup s = Some s' -> exists v' its', cfgV v' = cfgV v /\ INV s' v' its' x K.
Proof.
  intros HL HS0 HK HD Hh Hp s' H. unfold do_merge in H. cbv zeta in H. pose proof HD as [_ [_ [_ [D4 _]]]]. pose proof Hh as [B0 _].
  destruct (findb cx (stk s) [] (te (hd s))) as [[[[itb sb] below] above]|] eqn:Ef; [|discriminate H].
  destruct (findb_ok Y k0 cx Hcx hid hs xh dh Hhid _ _ _ _ _ _ _ _ _ _ _ HS0 D4 ltac:(lia) Ef) as [i [iab [ibl [new [xj [D1 [-> [Ea [F1 [F2 [F3 [_ F4]]]]]]]]]]]].
  rewrite app_nil_r in Ea. subst new. rewrite F4 in F2, F3.
  destruct (state cx itb (sdl sb)) as [[[wb tb] cb]|] eqn:Es; [|discriminate H].
  pose proof F2 as [i1 [cb0 [N1 [F0 [a1 [Qi [LBb [ITb [Xb [_ [_ [Nb _]]]]]]]]]]]]. injection Qi as <-.
  destruct (state_ok Y k0 cx Hcx _ _ _ _ _ _ _ _ _ _ ITb Nb ltac:(cbn [low sr]; lia) Es) as [Wb [Tb Cb]].
  change (wat (low i cb0) xj) with (wat i xj) in Wb. change (lat (low i cb0) xj) with (lat i xj) in Tb.
  pose proof (nsmall_spec Y k0 cx Hcx _ _ Cb) as SMc. destruct (nsmall cx cb) as [c| |]; try discriminate H.
  match type of H with (if ?X then _ else _) = _ => destruct X eqn:Ec; [|discriminate H] end.
  assert (cat i xj <= 1) as Hc1.
  { destruct (ex itb) eqn:Ex; [|discriminate Ec]. rewrite le_c in Ec. apply Z.leb_le in Ec. rewrite sz1 in Ec. destruct LBb as [_ LBb]. rewrite (LBb Ex) in SMc.
    change (cat (low i (sc i)) xj) with (cat i xj) in SMc. lia. }
  assert (L (iab ++ i :: ibl) x = L ibl (lat i xj)) as EL by (rewrite L_app, F4; reflexivity).
  destruct below as [|e rest].
  - destruct F3 as [-> ->]. destruct (head_at cx (hd s) tb) as [[j w]|] eqn:Eh; [|discriminate H].
    cbn [L] in EL. rewrite EL in *. destruct (head_at_ok Y k0 cx Hcx _ _ _ _ _ _ _ _ HD Hh Tb Eh) as [-> ->].
    destruct (mkhead (vJ v) (vh v ++ wb) (sdl sb)) as [h|] eqn:Em; [|discriminate H]. destruct (mkhead_ok Y k0 _ _ _ _ _ Em Nb) as [m' [M1 [M2 M3]]].
    destruct (merge_head v iab i x K HL ltac:(rewrite F4; exact Hc1)) as [v' [V1 [V2 [V3 [V4 V5]]]]]. rewrite F4 in V4.
    destruct (pushes cx above [] (te h)) as [st|] eqn:Ep; [|discriminate H]. injection H as <-.
    pose proof M1 as [_ [_ [_ [M4 _]]]]. pose proof M2 as [M5 _].
    assert (STK [] [] (L iab x) None) as SN by (split; reflexivity).
    destruct (pushes_ok Y k0 cx Hcx hid hs xh dh Hhid _ _ _ _ _ _ _ _ _ _ F1 SN M4 ltac:(cbn [L]; lia) Ep) as [D2 G].
    rewrite app_nil_r in G. exists v', iab. split; [exact V1|]. exists m', D2. split; [exact V5|]. split; [exact G|]. split; [exact HK|]. split; [exact M1|].
    split; [rewrite V3, V4, F4, <- Wb; exact M2|]. unfold pnd in *. cbn [pend]. rewrite V2. exact Hp.
  - destruct F3 as [ie [ir [db [da [d1 [hv [-> [_ [G1 [G2 _]]]]]]]]]].
    destruct (rmost cx (eb e) rest (te (hd s))) as [[ita below']|] eqn:Er; [|discriminate H].
    destruct (rmost_ok Y k0 cx Hcx hid hs xh dh Hhid _ _ _ _ _ _ _ _ _ _ _ G1 G2 D4 ltac:(rewrite <- L_app; lia) Er) as [ia [ir' [sa [da' [D3 [Q3 [Ra Rs]]]]]]].
    rewrite Q3 in *. clear Q3 G1 G2. destruct Ra as [i2 [ca0 [Na [Fa [aa [Qi2 [LBa [ITa [Xa _]]]]]]]]]. injection Qi2 as <-.
    destruct (state cx ita tb) as [[[wa la] ca]|] eqn:Esa; [|discriminate H].
    destruct (state_ok Y k0 cx Hcx _ _ _ _ _ _ _ _ _ _ ITa Tb ltac:(cbn [low sr]; lia) Esa) as [Wa [Ta Ca]].
    change (wat (low ia ca0) (lat i xj)) with (wat ia (lat i xj)) in Wa. change (lat (low ia ca0) (lat i xj)) with (lat ia (lat i xj)) in Ta.
    destruct (lookup (wa ++ wb)) as [p|] eqn:El; [|discriminate H]. destruct (Hlk _ _ El) as [Np [Fp [ap HP]]]. rewrite Wa, Wb in HP.
    destruct (leaf cx (mkitem (ex ita) p (sdl sb) la ca)) as [b|] eqn:Eb; [|discriminate H].
    set (i' := SI (wat ia (lat i xj) ++ wat i xj) xj (lat ia (lat i xj)) (cat ia (lat i xj))).
    assert (good i') as Hgood by exact (prof_good _ _ _ _ _ HP).
    pose proof (mkitem_IT Y k0 (ex ita) p _ _ _ _ _ _ _ _ _ _ HP Nb Ta Ca) as ITn.
    destruct (leaf_BK _ i' (cat (low ia ca0) (lat i xj)) _ _ _ b ITn) as [dn BN]; [|exact Eb|].
    { destruct LBa as [LBa1 LBa2]. unfold LB, i'. cbn [sc]. change (ex (mkitem (ex ita) p (sdl sb) la ca)) with (ex ita). unfold cat, low, ix. cbn [sc sw sr].
      split; [lia|]. intros Q. rewrite (LBa2 Q). reflexivity. }
    pose proof (at0 i') as [_ [At _]]. change (sr i') with xj in At, BN. change (sl i') with (lat ia (lat i xj)) in At.
    destruct (push cx b below' (te (hd s))) as [st1|] eqn:E1; [|discriminate H]. destruct (pushes cx above st1 (te (hd s))) as [st2|] eqn:E2; [|discriminate H]. injection H as <-.
    assert (L (iab ++ i' :: ir') x = L (iab ++ i :: ia :: ir') x) as EL2 by (rewrite !L_app, F4; cbn [L]; rewrite At; reflexivity).
    assert (L ir' (lat ia (lat i xj)) = L (iab ++ i :: ia :: ir') x) as EL3 by (rewrite L_app, F4; reflexivity).
    destruct (push_ok Y k0 cx Hcx hid hs xh dh Hhid _ _ _ _ [i'] ir' xj _ D3 _ BN ltac:(cbn [L]; rewrite At; exact Rs) D4 ltac:(cbn [L]; rewrite At, EL3; lia) E1) as [d2 P1].
    destruct (pushes_ok Y k0 cx Hcx hid hs xh dh Hhid _ _ _ _ _ _ _ _ _ _ F1 ltac:(rewrite F4; exact P1) D4 ltac:(rewrite <- L_app; cbn [Datatypes.app]; rewrite EL2; lia) E2) as [D5 P2].
    destruct (merge_item v iab i ia ir' x K HL ltac:(rewrite F4; exact Hc1)) as [v' [V1 [V2 [V3 [V4 V5]]]]]; [rewrite F4; exact Hgood|]. rewrite F4 in V5. fold i' in V5.
    exists v', (iab ++ i' :: ir'). split; [exact V1|]. exists m, D5. cbn [stk kend hd pend]. split; [exact V5|]. split; [exact P2|]. split; [exact HK|]. split; [exact HD|].
    split; [rewrite V3, V4, EL2; exact Hh|]. unfold pnd in *. rewrite V2. exact Hp.
Qed.

(* the full frame has left a [2] *)
Lemma inject_ok s v its x K m D t1 : Live v its x K -> STK (stk s) its x D -> nv (kend s) K -> HDR (hd s) m -> HS m (vJ v) (vh v) (L its x) -> vt v = false -> nv t1 x ->
  match D with Some d => x < d | None => True end -> ~ PassAt its x (mt m) ->
  forall s', inject cx lookup s t1 = Some s' -> exists v' its', cfgV v -->* cfgV v' /\ INV s' v' its' 0 0.
Proof.
  intros HL HS0 HK HD Hh Ht Hx HxD HN s' H. unfold inject in H. cbv zeta in H. pose proof HD as [_ [_ [D3 [D4 _]]]].
  pose proof (lc1_spec Y k0 (kend s) t1 im1 _ _ HK Hx) as C1. rewrite szm1 in C1.
  destruct (nonneg cx (lc i1 i0 (kend s) t1 im1)) eqn:En; cbn [negb] in H; [|discriminate H]. pose proof (nonneg_spec Y k0 cx Hcx _ _ C1 En) as HP0.
  destruct (lookup [2%nat]) as [p|] eqn:El; [|discriminate H]. destruct (Hlk _ _ El) as [Np [Fp [ap HP]]].
  set (i := SI [2%nat] 0 (x + 1) (K + x - 1)). assert (good i) as Hgood by exact (prof_good _ _ _ _ _ HP).
  destruct (leaf cx _) as [b|] eqn:Eb in H; [|discriminate H].
  assert (badl its x = false) as HB by (eapply STK_nobad; [exact Hhid|exact HS0|lia|exact HxD]).
  destruct (vis_new v its x K m HL Ht Hh HB HN ltac:(lia) Hgood) as [v' [S1 [L1 [T1 H1]]]]. fold i in L1.
  assert (IT Y k0 (mkitem true p zero (addk t1 i1) (lc i1 i0 (kend s) t1 im1)) (low i (K + x + -1)) Np Fp ap) as ITn.
  { apply mkitem_IT; [exact HP|apply zero_spec| |exact C1]. eapply nv_eq; [apply addk_spec, Hx|reflexivity]. }
  destruct (leaf_BK _ i (K + x + -1) _ _ _ b ITn) as [dn BN]; [split; [cbn [i sc]; lia|intros _; cbn [i sc]; lia]|exact Eb|]. change (sr i) with 0 in BN.
  pose proof (at0 i) as [_ [At _]]. change (sr i) with 0 in At. change (sl i) with (x + 1) in At.
  assert (STK (stk s) its (x + 1) D) as HS1 by (eapply STK_adv; [exact Hhid|exact HS0|lia|destruct D; [cbn [le_o]; lia|exact I]]).
  pose proof H1 as [B1 _].
  destruct (push cx b (stk s) (te (hd s))) as [st1|] eqn:E1; [|discriminate H].
  destruct (push_ok Y k0 cx Hcx hid hs xh dh Hhid _ _ _ _ [i] its 0 _ D _ BN ltac:(cbn [L]; rewrite At; exact HS1) D4 ltac:(cbn [L]; rewrite At; lia) E1) as [d2 P1].
  assert (L (i :: its) 0 = L its (x + 1)) as EL by (cbn [L]; rewrite At; reflexivity).
  assert (forall st n, (exists D', STK st (i :: its) 0 D') -> exists v' its', cfgV v -->* cfgV v' /\ INV (St (hd s) st zero None n) v' its' 0 0) as Fin.
  { intros st n [D' P2]. exists v', (i :: its). split; [exact S1|]. exists m, D'. cbn [stk kend hd pend]. split; [exact L1|]. split; [exact P2|]. split; [apply zero_spec|]. split; [exact HD|].
    split; [rewrite EL; exact H1|exact T1]. }
  match type of H with (if ?X then _ else _) = _ => destruct X end; [|injection H as <-; apply Fin; exists (Some d2); exact P1].
  destruct (compact cx st1 _ _) as [st2|] eqn:E2 in H; [|discriminate H]. injection H as <-. apply Fin.
  eapply (compact_ok Y k0 cx Hcx hid hs xh dh Hhid); [exact P1|apply addk_spec, D3| |exact D4| |exact E2]; cbn [Datatypes.app]; rewrite EL; rewrite ?szm1; lia.
Qed.

Definition RES (v : VS) (r : mst + bool) : Prop := match r with
  | inl s' => exists v' its' x' K', cfgV v -->* cfgV v' /\ INV s' v' its' x' K' | inr true => halts tm (cfgV v) | inr false => True end.
(* the head has walked through its letters *)
Lemma expose_ok s v its x K m D xn : Live v its x K -> STK (stk s) its x D -> nv (kend s) K -> HDR (hd s) m -> HS m (vJ v) (vh v) (L its x) -> vt v = true -> nv xn x ->
  match D with Some d => x < d | None => True end -> PassAt its x (mt m) -> RES v (expose cx s xn).
Proof.
  intros HL HS0 HK HD Hh Ht Hx HxD [HP1 HP2]. pose proof HD as [_ [_ [_ [D4 D5]]]]. rewrite HP2 in Hh. unfold expose.
  destruct (hhalt (hd s)) eqn:Eh.
  - assert (its <> [] \/ (2 <= length (vh v))%nat \/ 1 < K + x -> halts tm (cfgV v)) as G by (intros Q; eapply vis_end; eassumption).
    destruct (stk s) as [|e rest] eqn:Est.
    + assert (RES v match nsgn cx (lc i1 i0 (kend s) xn im1) with Some Gt => inr true | _ => inr false end) as G2.
      { pose proof (nsgn_spec Y k0 cx Hcx _ _ (lc1_spec Y k0 (kend s) xn im1 _ _ HK Hx)) as SG. rewrite szm1 in SG.
        destruct (nsgn cx _) as [[| |]|]; try exact I. cbn [cmpP] in SG. apply G. right. right. lia. }
      destruct (head_at cx (hd s) (te (hd s))) as [[j [|w1 [|w2 w]]]|] eqn:Ea; try exact G2. clear G2.
      destruct (head_at_ok Y k0 cx Hcx _ _ _ _ _ _ _ _ HD Hh D4 Ea) as [_ Ew]. apply G. right. left. rewrite <- Ew. cbn [length]. lia.
    + destruct HS0 as [ie [ir [db [da [d1 [hv [-> [_ [G1 _]]]]]]]]]. apply BK_ne in G1. apply G. left. destruct ie; [congruence|discriminate].
  - destruct (head_at cx (hd s) (te (hd s))) as [[j w]|] eqn:Ea; [|exact I]. destruct (head_at_ok Y k0 cx Hcx _ _ _ _ _ _ _ _ HD Hh D4 Ea) as [-> ->].
    destruct Hh as [_ [_ [Je [we [HE HX]]]]]. rewrite Z.sub_diag in HE. destruct HE as [-> ->]. rewrite D5 in HX. destruct HX as [J1 [w1 [o [A1 A2]]]]. rewrite A1.
    destruct (mkhead J1 w1 (addk (te (hd s)) i1)) as [h|] eqn:Em; [|exact I]. destruct (mkhead_ok Y k0 _ _ _ _ _ Em (addk_spec Y k0 _ i1 _ D4)) as [m' [M1 [M2 _]]]. rewrite sz1 in M2.
    pose proof HL as [_ [HR _]]. pose proof (Rl_Rdy _ _ _ _ HR) as RD. destruct (L_S its x RD) as [EL _]. rewrite HP1, HP2 in EL. cbn [bz] in EL.
    destruct (vis_head v its x K _ _ _ _ HL Ht (pas_nobad _ _ RD HP1) HP1 A1 A2) as [v' [S1 [L1 [T1 [Q1 Q2]]]]].
    cbn [ret]. exists v', its, (x + 1), K. split; [exact S1|]. exists m', D. cbn [stk kend hd pend]. split; [exact L1|].
    split; [eapply STK_adv; [exact Hhid|exact HS0|lia|destruct D; [cbn [le_o]; lia|exact I]]|]. split; [exact HK|]. split; [exact M1|]. split; [rewrite Q1, Q2, EL; exact M2|].
    split; [exact T1|]. eapply nv_eq; [apply addk_spec, Hx|reflexivity].
Qed.

Lemma RES_evstep v v1 r : cfgV v -->* cfgV v1 -> RES v1 r -> RES v r.
Proof.
  intros S1. destruct r as [s'|[|]]; cbn [RES]; [|intros H; eapply halts_evstep; eassumption|auto].
  intros [v' [its' [x' [K' [S2 H]]]]]. exists v', its', x', K'. split; [eapply evstep_trans; eassumption|exact H].
Qed.
Lemma merge_RES s v its x K m : Live v its x K -> STK (stk s) its x (Some x) -> nv (kend s) K -> HDR (hd s) m -> HS m (vJ v) (vh v) (L its x) -> pnd (pend s) v x ->
  RES v (ret (do_merge cx lookup s)).
Proof.
  intros H1 H2 H3 H4 H5 H6. destruct (do_merge cx lookup s) as [s'|] eqn:E; [|exact I]. destruct (do_merge_ok _ _ _ _ _ _ H1 H2 H3 H4 H5 H6 _ E) as [v' [its' [Q1 Q2]]].
  cbn [ret RES]. exists v', its', x, K. split; [rewrite Q1; apply evstep_refl|exact Q2].
Qed.
Theorem tick_ok s v its x K : INV s v its x K -> RES v (tick cx lookup s).
Proof.
  intros [m [D [HL [HS0 [HK [HD [Hh Hp]]]]]]]. unfold tick. pose proof HD as [_ [_ [_ [D4 _]]]]. pose proof Hh as [B0 _].
  destruct (fex cx (stk s) (te (hd s))) as [xe|] eqn:Ef; [|exact I].
  pose proof (fex_ok Y k0 cx Hcx hid hs xh dh Hhid _ _ _ _ _ _ _ HS0 D4 ltac:(lia) Ef) as PE.
  pose proof (STK_Rdy Y k0 hid hs xh dh Hhid _ _ _ _ HS0) as RD. pose proof (STK_D Y k0 hid hs xh dh _ _ _ _ HS0) as LD.
  destruct (pend s) as [t1|] eqn:Epn.
  - destruct Hp as [Ht Hx].
    match goal with |- RES _ (if ?X then _ else _) => destruct X eqn:Ex; [|exact I] end.
    assert (~ PassAt its x (mt m)) as HN.
    { destruct xe as [xn|]; [|apply PE; lia]. destruct PE as [x1 [N1 [N2 N3]]]. pose proof (ncmp_spec Y k0 cx Hcx _ _ _ _ Hx N1) as C1. destruct (ncmp cx t1 xn) as [[| |]|]; try discriminate Ex. cbn [cmpP] in C1.
      intros Q. pose proof (PA_unique _ _ _ _ _ RD (Z.le_refl x) N2 Q N3). lia. }
    assert (match D with Some d => x < d | None => True end -> RES v (ret (inject cx lookup s t1))) as G.
    { intros HxD. destruct (inject cx lookup s t1) as [s'|] eqn:Ei; [|exact I]. destruct (inject_ok _ _ _ _ _ _ _ _ HL HS0 HK HD Hh Ht Hx HxD HN _ Ei) as [v' [its' [S1 I1]]].
      cbn [ret RES]. exists v', its', 0, 0. split; assumption. }
    destruct (stk s) as [|e rest] eqn:Est; [destruct HS0 as [_ ->]; apply G; exact I|]. rewrite <- Est in HS0.
    assert (exists d, D = Some d /\ nv (sdl (eps e)) d) as [d [-> Nd]] by (rewrite Est in HS0; destruct HS0 as [ie [ir [db [da [d [hv [_ [-> [_ [_ [G3 _]]]]]]]]]]]; exists d; split; [reflexivity|exact G3]).
    pose proof (ncmp_spec Y k0 cx Hcx _ _ _ _ Hx Nd) as C1. cbn [le_o] in LD.
    destruct (ncmp cx t1 (sdl (eps e))) as [[| |]|]; cbn [cmpP] in C1; [| | |exact I].
    + eapply merge_RES; [exact HL|rewrite <- C1 in HS0; exact HS0|exact HK|exact HD|exact Hh|rewrite Epn; split; assumption].
    + apply G. exact C1.
    + lia.
  - destruct (stk s) as [|e rest] eqn:Est.
    + destruct xe as [xn|]; [|exact I]. pose proof HS0 as [-> ->]. destruct PE as [x1 [N1 [N2 N3]]].
      destruct (inv_adv (stk s) v [] x K m None x1 HL ltac:(rewrite Est; exact HS0) Hp Hh N2 I) as [v1 [S1 [L1 [K1 [T1 H1]]]]]; [intros y Hy Q; pose proof (PA_unique _ _ _ _ _ RD (proj1 Hy) N2 Q N3); lia|].
      eapply RES_evstep; [exact S1|]. eapply expose_ok; [exact L1|exact K1|exact HK|exact HD|exact H1|exact T1|exact N1|exact I|exact N3].
    + rewrite <- Est in HS0.
      assert (exists d, D = Some d /\ nv (sdl (eps e)) d) as [d [-> Nd]] by (rewrite Est in HS0; destruct HS0 as [ie [ir [db [da [d [hv [_ [-> [_ [_ [G3 _]]]]]]]]]]]; exists d; split; [reflexivity|exact G3]).
      cbn [le_o] in LD.
      assert ((forall y, x <= y < d -> ~ PassAt its y (mt m)) -> RES v (ret (do_merge cx lookup s))) as GM.
      { intros Q. destruct (inv_adv (stk s) v its x K m (Some d) d HL HS0 Hp Hh LD ltac:(cbn [le_o]; lia) Q) as [v1 [S1 [L1 [K1 [T1 H1]]]]].
        eapply RES_evstep; [exact S1|]. eapply merge_RES; [exact L1|exact K1|exact HK|exact HD|exact H1|rewrite Epn; exact T1]. }
      destruct xe as [xn|]; [|apply GM; intros y Hy; apply PE; lia]. destruct PE as [x1 [N1 [N2 N3]]].
      pose proof (ncmp_spec Y k0 cx Hcx _ _ _ _ Nd N1) as C1. destruct (ncmp cx (sdl (eps e)) xn) as [[| |]|]; cbn [cmpP] in C1; [exact I| | |exact I].
      * apply GM. intros y Hy Q. pose proof (PA_unique _ _ _ _ _ RD (proj1 Hy) N2 Q N3). lia.
      * destruct (inv_adv (stk s) v its x K m (Some d) x1 HL HS0 Hp Hh N2 ltac:(cbn [le_o]; lia)) as [v1 [S1 [L1 [K1 [T1 H1]]]]]; [intros y Hy Q; pose proof (PA_unique _ _ _ _ _ RD (proj1 Hy) N2 Q N3); lia|].
        eapply RES_evstep; [exact S1|]. eapply expose_ok; [exact L1|exact K1|exact HK|exact HD|exact H1|exact T1|exact N1|exact C1|exact N3].
Qed.
End Env.
End Run.

(** * What the checks made before a leap say about the numbers *)
Module Shift.
Import List Arith ZArith Znumtheory Lia Bool PrimInt63 Uint63 Sint63. Import ListNotations.
Import Word Mach Num Visit Prof Item Stack.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Local Open Scope Z_scope.

Lemma an3 (a b : bool) : (if a then b else false) = true -> a = true /\ b = true.
Proof. destruct a; [auto|discriminate]. Qed.
Lemma pow_spec n : 0 < sz n < 1099511627776 -> sz (1 << (Sint63.rem n 30))%sint63 * Bp (sz (Sint63.div n 30)) = 2 ^ sz n.
Proof.
  intros Hn. assert (sz (Sint63.rem n 30) = sz n mod 30) as E1.
  { rewrite Sint63.mod_spec. change (sz 30%sint63) with 30. apply Z.rem_mod_nonneg; lia. }
  assert (sz (Sint63.div n 30) = sz n / 30) as E2.
  { rewrite Sint63.div_spec by (left; intros Q; rewrite Q in Hn; vm_compute in Hn; destruct Hn as [Hn _]; discriminate Hn). change (sz 30%sint63) with 30. apply Z.quot_div_nonneg; lia. }
  pose proof (Z.mod_pos_bound (sz n) 30 ltac:(lia)) as B1. pose proof (Z.div_mod (sz n) 30 ltac:(lia)) as B2. pose proof (Z.div_pos (sz n) 30 ltac:(lia) ltac:(lia)) as B3.
  assert (Uint63.to_Z (Sint63.rem n 30) = sz n mod 30) as E3 by (rewrite phi_s, E1; apply Z.mod_small; change wB with 9223372036854775808; lia).
  assert (2 ^ (sz n mod 30) <= 2 ^ 29) as B4 by (apply Z.pow_le_mono_r; lia). change (2 ^ 29) with 536870912 in B4.
  assert (0 < 2 ^ (sz n mod 30)) as B5 by (apply Z.pow_pos_nonneg; lia).
  assert (Uint63.to_Z (1 << (Sint63.rem n 30))%sint63 = 2 ^ (sz n mod 30)) as E4.
  { rewrite lsl_spec, E3. change (Uint63.to_Z 1%sint63) with 1. rewrite Z.mul_1_l. apply Z.mod_small. change wB with 9223372036854775808. lia. }
  rewrite s_small by (rewrite E4; lia). rewrite E4, E2. unfold Bp. rewrite <- Z.pow_add_r by lia. f_equal. lia.
Qed.
Lemma ytop_ok a V Y k m : cv a V -> 0 <= V <= Y -> 0 <= k <= sz m -> cxok Y k (Cx a m).
Proof.
  intros Ha HV Hk. unfold cxok. cbn [kmax]. unfold ytop. cbn [ymin]. split; [|split; [|exact Hk]]; destruct a as [d t|]; try exact I; try (cbn; lia).
  - destruct (d =? 0)%sint63; [apply Ha|exact I].
  - destruct Ha as [H1 [H2 H3]]. rewrite eq_c. destruct (Z.eqb_spec (sz d) (sz 0%sint63)) as [Q|Q]; [|cbn; lia]. change (sz 0%sint63) with 0 in Q. rewrite Q in H3. change (3 ^ 0) with 1 in H3. lia.
Qed.
Lemma wfc_ok a : wfc a = true -> exists V, cv a V /\ 0 < V.
Proof.
  destruct a as [d [|p c r]|]; cbn [wfc]; try discriminate. destruct r; try discriminate. intros H. repeat match goal with H : (if _ then _ else false) = true |- _ => apply an3 in H as [? ?] end.
  rewrite ?eq_c, ?lt_c, ?le_c in *. repeat match goal with H : Z.eqb _ _ = true |- _ => apply Z.eqb_eq in H | H : Z.ltb _ _ = true |- _ => apply Z.ltb_lt in H | H : Z.leb _ _ = true |- _ => apply Z.leb_le in H end.
  change (sz 0%sint63) with 0 in *. change (sz 2147483648%sint63) with 2147483648 in *. change (sz 536870912%sint63) with 536870912 in *.
  exists (sz c * Bp (sz p)). pose proof (Bp_pos (sz p) ltac:(lia)). split; [|nia]. cbn [cv dv dw]. split; [lia|]. split; [split; [lia|]; split; [lia|]; split; [lia|exact I]|].
  match goal with H : sz d = 0 |- _ => rewrite H end. change (3 ^ 0) with 1. lia.
Qed.

Section Env.
Variables Y k0 : Z.
Notation nv := (Num.nv Y k0).
Lemma iszero_ok x v : iszero x = true -> nv x v -> v = 0.
Proof. destruct x; cbn [iszero Num.nv]; [apply isz_spec|discriminate]. Qed.
Lemma iszero_sub x y a b : iszero (nsub x y) = true -> nv x a -> nv y b -> a = b.
Proof. intros H Hx Hy. pose proof (iszero_ok _ _ H (nsub_spec Y k0 _ _ _ _ Hx Hy)). lia. Qed.
Lemma cpart_ok x v c : cpart x = Some c -> nv x v -> exists z, cv c z.
Proof. destruct x as [d|a b d]; cbn [cpart Num.nv]; [intros H; injection H as <-; eauto|]. destruct (isz a); [|discriminate]. intros H; injection H as <-. intros [va [vb [vc [_ [_ [H _]]]]]]. eauto. Qed.
Lemma lin1_ok l kl vl vk : cv l vl -> cv kl vk -> nv (lin1 l kl) (vl + vk * k0).
Proof. intros H1 H2. eapply nv_eq; [apply norm_spec; [apply c0_spec|exact H2|exact H1]|lia]. Qed.
Lemma csub_ok a b x y : cv a x -> cv b y -> cv (csub a b) (x - y).
Proof. intros H1 H2. pose proof (clc_spec (-1)%sint63 0%sint63 b a 0%sint63 _ _ H2 H1) as G. change (sz (-1)%sint63) with (-1) in G. change (sz 0%sint63) with 0 in G. rewrite Bp_0 in G. replace (x - y) with (-1 * 1 * y + x + 0) by lia. exact G. Qed.
Lemma cadd_ok a b k x y : cv a x -> cv b y -> cv (clc 1 0 a b k) (x + y + sz k).
Proof. intros H1 H2. pose proof (clc_spec 1%sint63 0%sint63 a b k _ _ H1 H2) as G. change (sz 1%sint63) with 1 in G. change (sz 0%sint63) with 0 in G. rewrite Bp_0 in G. replace (x + y + sz k) with (1 * 1 * x + y + sz k) by lia. exact G. Qed.
Lemma cmulz_ok n a x : cv a x -> cv (cmulz n a) (sz n * x).
Proof. intros H1. pose proof (clc_spec n 0%sint63 a c0' 0%sint63 _ _ H1 c0_spec) as G. change (sz 0%sint63) with 0 in G. rewrite Bp_0 in G. replace (sz n * x) with (sz n * 1 * x + 0 + 0) by lia. exact G. Qed.
Lemma rnum_ok x0 dr d : nv dr d -> nv (nadd (A (ci 12) c0' (ci x0)) dr) (12 * Y + sz x0 + d).
Proof. intros H. apply nadd_spec; [|exact H]. exists 12, 0, (sz x0). split; [apply (ci_spec 12%sint63)|]. split; [apply c0_spec|]. split; [apply ci_spec|lia]. Qed.
End Env.

Section Look.
Variable lookup : word -> option prof.
Lemma per_ok_val ym n b p dr x0 l c kl kc t K base Y k0 vl vc KL KC VT vK : per_ok lookup ym n b p dr x0 l c kl kc t K base = true -> cxok Y k0 (Cx ym (n - 1)%sint63) -> 0 <= sz x0 < 12 ->
  cv l vl -> cv c vc -> cv kl KL -> cv kc KC -> cv t VT -> Num.nv Y k0 K vK ->
  exists it2 t2 K2, one_period lookup (Cx ym (n - 1)%sint63) b p dr x0 l c kl kc t K base = Some (it2, t2, K2) /\ nth 0 (steps (ip it2)) [] = nth 0 (steps p) [] /\
    sz (nu (ip it2)) = sz (nu p) /\ sz (ia (ip it2)) = sz (ia p) /\ ex it2 = b /\
    forall R L2 C2 T2 k2, Num.nv Y k0 (rz it2) R -> Num.nv Y k0 (l0 it2) L2 -> Num.nv Y k0 (Mach.c0 it2) C2 -> Num.nv Y k0 t2 T2 -> Num.nv Y k0 K2 k2 ->
      L2 = vl + KL * (k0 + 1) /\ C2 = vc + KC * (k0 + 1) /\ T2 = VT + 12 * (k0 + 1) /\ k2 = vK /\ R mod 12 = sz x0 /\ 24 * Y + 2 * sz x0 <= R.
Proof.
  intros H Hcx Hx0 Hl Hc Hkl Hkc Ht HK. unfold per_ok in H. cbv zeta in H. destruct (one_period lookup _ b p dr x0 l c kl kc t K base) as [[[it2 t2] K2]|]; [|discriminate H].
  exists it2, t2, K2. split; [reflexivity|]. repeat match goal with H : (if _ then _ else false) = true |- _ => apply an3 in H as [? ?] end.
  rewrite ?eq_c in *. repeat match goal with H : Z.eqb _ _ = true |- _ => apply Z.eqb_eq in H end.
  split. { destruct (steps (ip it2)) as [|w ws], (steps p) as [|w' ws']; try discriminate. cbn [nth]. apply weq_ok. assumption. }
  split; [assumption|]. split; [assumption|]. split; [apply Bool.eqb_prop; assumption|]. intros R L2 C2 T2 k2 QR QL QC QT QK.
  assert (cv (clc 1 0 l kl 0) (vl + KL)) as El by (replace (vl + KL) with (vl + KL + sz 0%sint63) by (change (sz 0%sint63) with 0; lia); apply cadd_ok; assumption).
  assert (cv (clc 1 0 c kc 0) (vc + KC)) as Ec by (replace (vc + KC) with (vc + KC + sz 0%sint63) by (change (sz 0%sint63) with 0; lia); apply cadd_ok; assumption).
  assert (cv (clc 1 0 t c0' 12) (VT + 12)) as Et by (replace (VT + 12) with (VT + 0 + sz 12%sint63) by (change (sz 12%sint63) with 12; lia); apply cadd_ok; [assumption|apply c0_spec]).
  repeat match goal with H : iszero (nsub (l0 it2) _) = true |- _ => pose proof (iszero_sub _ _ _ _ _ _ H QL (lin1_ok Y k0 _ _ _ _ El Hkl)); clear H
    | H : iszero (nsub (Mach.c0 it2) _) = true |- _ => pose proof (iszero_sub _ _ _ _ _ _ H QC (lin1_ok Y k0 _ _ _ _ Ec Hkc)); clear H
    | H : iszero (nsub t2 _) = true |- _ => pose proof (iszero_sub _ _ _ _ _ _ H QT (lin1_ok Y k0 _ _ _ _ Et (ci_spec 12%sint63))); clear H
    | H : iszero (nsub K2 _) = true |- _ => pose proof (iszero_sub _ _ _ _ _ _ H QK HK); clear H end.
  change (sz 12%sint63) with 12 in *. split; [lia|]. split; [lia|]. split; [lia|]. split; [assumption|]. split.
  - destruct (nmod12_spec Y k0 _ _ QR) as [Q|Q]; lia.
  - assert (Num.nv Y k0 (A (ci 24) c0' (ci (2 * x0)%sint63)) (24 * Y + 2 * sz x0)) as E1.
    { exists 24, 0, (2 * sz x0). split; [apply (ci_spec 24%sint63)|]. split; [apply c0_spec|]. split; [|lia]. replace (2 * sz x0) with (sz (2 * x0)%sint63) by (rewrite s_mul; change (sz 2%sint63) with 2; lia). apply ci_spec. }
    pose proof (nsgn_spec Y k0 _ Hcx _ _ (nsub_spec Y k0 _ _ _ _ QR E1)) as S0.
    match type of S0 with cmpP (nsgn ?a ?b) _ _ => destruct (nsgn a b) as [[| |]|] end; try discriminate; cbn [cmpP] in S0; lia.
Qed.
Lemma far_inv ym' n b p dr x0 l c kl kc t K rest base r V vl vc KL KC VT : far lookup ym' n b p dr x0 l c kl kc t K rest base = Some r -> cv ym' V -> 0 <= V ->
  cv l vl -> cv c vc -> cv kl KL -> cv kc KC -> cv t VT ->
  0 < sz n /\ sz (n - 1)%sint63 = sz n - 1 /\ per_ok lookup ym' n b p dr x0 l c kl kc t K base = true /\ exists ym2 s' u l' c' t', r = (ym2, s') /\
    (forall Y, 2 ^ sz n * V <= Y -> cxok Y 0 (Cx ym2 0%sint63)) /\ cv l' (vl + KL * sz n) /\ cv c' (vc + KC * sz n) /\ cv t' (VT + 12 * sz n) /\
    cutst (Cx ym2 0%sint63) b p (nadd (A (ci 12) c0' (ci x0)) dr) (C l') (C c') rest (C t') K = Some (s', u).
Proof.
  intros H HV0 HV Hl Hc Hkl Hkc Ht. unfold far in H. match type of H with (if ?X then _ else _) = _ => destruct X eqn:E; [|discriminate H] end.
  repeat match goal with H : (if _ then _ else false) = true |- _ => apply an3 in H as [? ?] end. rewrite ?lt_c in *. repeat match goal with H : Z.ltb _ _ = true |- _ => apply Z.ltb_lt in H end.
  change (sz 0%sint63) with 0 in *. change (sz 1099511627776%sint63) with 1099511627776 in *. cbv zeta in H. set (ym2 := clc _ _ ym' c0' 0%sint63) in *.
  destruct (cutst _ b p _ _ _ rest _ K) as [[s' u]|] eqn:E2; [|discriminate H]. injection H as <-.
  split; [assumption|]. split; [rewrite s_sub; change (sz 1%sint63) with 1; lia|]. split; [assumption|].
  eexists ym2, s', u, _, _, _. split; [reflexivity|]. split; [|split; [|split; [|split; [|exact E2]]]].
  - intros Y HY. pose proof (clc_spec (1 << (Sint63.rem n 30))%sint63 (Sint63.div n 30) ym' c0' 0%sint63 _ _ HV0 c0_spec) as G. rewrite pow_spec in G by lia. change (sz 0%sint63) with 0 in G.
    eapply ytop_ok; [exact G| |change (sz 0%sint63) with 0; lia]. pose proof (Z.pow_nonneg 2 (sz n) ltac:(lia)). nia.
  - replace (vl + KL * sz n) with (vl + sz n * KL + sz 0%sint63) by (change (sz 0%sint63) with 0; lia). apply cadd_ok; [exact Hl|apply cmulz_ok, Hkl].
  - replace (vc + KC * sz n) with (vc + sz n * KC + sz 0%sint63) by (change (sz 0%sint63) with 0; lia). apply cadd_ok; [exact Hc|apply cmulz_ok, Hkc].
  - replace (VT + 12 * sz n) with (VT + 0 + sz (12 * n)%sint63) by (rewrite s_mul; change (sz 12%sint63) with 12; lia). apply cadd_ok; [exact Ht|apply c0_spec].
Qed.
Lemma jump_inv ym s r : jump lookup ym s = Some r -> exists xn it e rest l c t ym' it2 u1 u2 l2 c2 n,
  let x0 := nmod12 (rz it) in let dr := nsub (r0 it) (rz it) in let base := En (Hidden (eps e)) (eps e) false (ehv e) in
  cutx (Cx ym 0%sint63) s = Some xn /\ topitem (stk s) = Some (it, e :: rest) /\ closed (e :: rest) = true /\ l0 it = C l /\ Mach.c0 it = C c /\ te (hd s) = C t /\
  leb (Cx ym 0%sint63) (ehv e) (C t) = true /\ isC (kend s) = true /\ isC dr = true /\ sz x0 < 12 /\ wfc ym' = true /\
  (forall Y V R, cxok Y 0 (Cx ym 0%sint63) -> cv ym' V -> Num.nv Y 0 (rz it) R -> 12 * V + sz x0 < R) /\
  one_period lookup (Cx ym' 0%sint63) (ex it) (ip it) dr x0 l c c0' c0' t (kend s) base = Some (it2, u1, u2) /\ cpart (l0 it2) = Some l2 /\ cpart (Mach.c0 it2) = Some c2 /\
  far lookup ym' n (ex it) (ip it) dr x0 l c (csub l2 l) (csub c2 c) t (kend s) (e :: rest) base = Some r.
Proof.
  unfold jump. cbv zeta. intros H. destruct (cutx _ s) as [xn|]; [|discriminate H]. destruct (topitem (stk s)) as [[it [|e rest]]|]; [destruct (negb _); discriminate H| |discriminate H].
  destruct (closed (e :: rest)) eqn:E1; cbn [negb] in H; [|discriminate H]. destruct (l0 it) as [l|] eqn:E2; [|discriminate H]. destruct (Mach.c0 it) as [c|] eqn:E3; [|discriminate H].
  destruct (te (hd s)) as [t|] eqn:E4; [|discriminate H]. match type of H with (if ?X then _ else _) = _ => destruct X eqn:E; [|discriminate H] end.
  repeat match goal with H : (if _ then _ else false) = true |- _ => apply an3 in H as [? ?] end. rewrite ?lt_c in *. repeat match goal with H : Z.ltb _ _ = true |- _ => apply Z.ltb_lt in H end.
  change (sz 12%sint63) with 12 in *. destruct (guess _ (rz it)) as [ym'|]; [|discriminate H].
  destruct (nsgn _ _) as [[| |]|] eqn:E5 in H; try discriminate H. destruct (wfc ym') eqn:E6; cbn [negb] in H; [|discriminate H].
  destruct (one_period _ _ _ _ _ _ _ _ _ _ _ _ _) as [[[it2 u1] u2]|] eqn:E7 in H; [|discriminate H]. destruct (cpart (l0 it2)) as [l2|] eqn:E8; [|discriminate H]. destruct (cpart (Mach.c0 it2)) as [c2|] eqn:E9; [|discriminate H].
  match type of H with (if ?X then _ else _) = _ => destruct X; [|discriminate H] end.
  eexists xn, it, e, rest, l, c, t, ym', it2, u1, u2, l2, c2, _. repeat (split; [first [reflexivity|assumption]|]). split; [|split; [exact E7|split; [exact E8|split; [exact E9|exact H]]]].
  intros Y V R Hcx HV HR. pose proof (clc_spec 12%sint63 0%sint63 ym' c0' (nmod12 (rz it)) _ _ HV c0_spec) as G. change (sz 12%sint63) with 12 in G. change (sz 0%sint63) with 0 in G. rewrite Bp_0 in G.
  pose proof (nsgn_spec Y 0 _ Hcx _ _ (nsub_spec Y 0 (rz it) (C (clc 12 0 ym' c0' (nmod12 (rz it)))) _ _ HR G)) as S0. rewrite E5 in S0. cbn [cmpP] in S0. lia.
Qed.
End Look.
Lemma lowc_ok Y k0 cx x v y : cxok Y k0 cx -> lowc cx x = Some y -> Num.nv Y k0 x v -> exists u, Num.nv Y k0 y u /\ u <= v /\ (isC x = true -> u = v).
Proof.
  intros [H1 [H2 _]] H Hx. destruct x as [c|a b c]; cbn [lowc] in H.
  - injection H as <-. exists v. split; [exact Hx|]. split; [lia|auto].
  - destruct (isz b) eqn:Eb; [|discriminate H]. destruct (csgn a) as [[| |]|] eqn:Ea; try discriminate H. injection H as <-. destruct Hx as [va [vb [vc [Q1 [Q2 [Q3 ->]]]]]].
    pose proof (isz_spec _ _ Eb Q2) as ->. pose proof (csgn_spec _ _ Q1) as S0. rewrite Ea in S0. cbn [cmpP] in S0. exists (va * dv (ytop cx) + vc + sz 0%sint63).
    split; [cbn [Num.nv]; apply cadd_ok; [eapply mulbig_spec; [exact Q1|exact H1|lia]|exact Q3]|]. split; [change (sz 0%sint63) with 0; nia|discriminate].
Qed.
End Shift.

(** * Leaps: the closed part of the stack, cuts, periods, settling *)
Module Cut.
Import Individual62.
Import List Arith ZArith Lia Bool. Import ListNotations.
Import Word Mach Num Visit Prof Item Stack Head Step Run.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Local Open Scope Z_scope.
Notation "c -->* c'" := (c -[ tm ]->* c') (at level 40).

(* ---- what does not mention Y and k holds for all Y and k ---- *)
Section Two.
Variables Y k0 Y' k0' : Z.
Lemma nv_C x v : isC x = true -> Num.nv Y k0 x v -> Num.nv Y' k0' x v.
Proof. destruct x; [auto|discriminate]. Qed.
Lemma IT_C it i N F a : itC it = true -> IT Y k0 it i N F a -> IT Y' k0' it i N F a.
Proof.
  unfold itC. intros H [H0 H1 H2 H3 H4 H5 H6].
  destruct (isC (r0 it)) eqn:E1; [|discriminate H]. destruct (isC (l0 it)) eqn:E2; [|discriminate H]. destruct (isC (Mach.c0 it)) eqn:E3; [|discriminate H].
  destruct (isC (rz it)) eqn:E4; [|discriminate H]. destruct (isC (lz it)) eqn:E5; [|discriminate H].
  split; [assumption|eapply nv_C; eassumption..].
Qed.
Lemma trC_inv t : trC (Some t) = true -> isC (t0 t) = true /\ isC (d1 t) = true /\ isC (d2 t) = true.
Proof. cbn [trC]. destruct (isC (t0 t)), (isC (d1 t)); try discriminate. auto. Qed.
Lemma LT_C it i N s : trC (str s) = true -> LT Y k0 it i N s -> LT Y' k0' it i N s.
Proof.
  unfold LT. destruct (str s) as [t|]; [|auto]. intros H [b0 [b1 [b2 [H1 [H2 [H3 H4]]]]]]. apply trC_inv in H as [Q1 [Q2 Q3]]. exists b0, b1, b2.
  split; [eapply nv_C; eassumption|]. split; [eapply nv_C; eassumption|]. split; [eapply nv_C; eassumption|exact H4].
Qed.
Lemma SMl_C s its x lo : trC (str s) = true -> SMl Y k0 s its x lo -> SMl Y' k0' s its x lo.
Proof.
  unfold SMl. destruct (str s) as [t|]; [|auto]. intros H [f [[G [b0 [b1 [b2 [H0 [H1 [H2 [H3 H4]]]]]]]] H5]]. apply trC_inv in H as [Q1 [Q2 Q3]]. exists f. split; [|exact H5].
  exists G, b0, b1, b2. split; [exact H0|]. split; [eapply nv_C; eassumption|]. split; [eapply nv_C; eassumption|]. split; [eapply nv_C; eassumption|exact H4].
Qed.
Lemma BK_C hid hs xh dh hid' hs' xh' dh' b : dh < xh -> forall its x0 d, scl (bsum b) = true -> BK Y k0 hid hs xh dh b its x0 d -> BK Y' k0' hid' hs' xh' dh' b its x0 d.
Proof.
  intros Hn. induction b as [it s|l IHl r IHr lf s|s]; intros its x0 d E H; cbn [bsum] in E.
  - destruct H as [i [c1 [N [F [a [-> [H1 [H2 [H3 [H4 [H5 [H6 [H7 [H8 H9]]]]]]]]]]]]]]. destruct (H8 E) as [Q1 Q2]. cbn [BK]. exists i, c1, N, F, a.
    split; [reflexivity|]. split; [exact H1|]. split; [apply IT_C; [exact (H9 E)|exact H2]|]. split; [exact H3|]. split; [apply LT_C; assumption|]. split; [exact H5|].
    split; [eapply nv_C; eassumption|]. split; [exact H7|]. split; [exact H8|exact H9].
  - destruct H as [il [ir [da [db [-> [H1 [H2 [H3 [H4 [H5 [H6 H7]]]]]]]]]]]. destruct (H6 E) as [Q1 Q2]. destruct (H7 E) as [Q3 Q4]. cbn [BK]. exists il, ir, da, db.
    split; [reflexivity|]. split; [apply IHr; assumption|]. split; [apply IHl; assumption|]. split; [eapply nv_C; eassumption|]. split; [exact H4|]. split; [apply SMl_C; assumption|]. split; assumption.
  - destruct H as [_ [_ [_ H]]]. lia.
Qed.
Lemma STK_C hid hs xh dh hid' hs' xh' dh' : dh < xh -> (forall b its x0 d, BK Y k0 hid hs xh dh b its x0 d -> SC (bsum b)) ->
  forall st its x0 D, closed st = true -> STK Y k0 hid hs xh dh st its x0 D -> STK Y' k0' hid' hs' xh' dh' st its x0 D.
Proof.
  intros Hn HSC. induction st as [|e st IH]; intros its x0 D E H; [exact H|]. unfold closed in E. cbn [forallb] in E. apply andb_true_iff in E as [E0 E]. fold (closed st) in E.
  destruct (scl (bsum (eb e))) eqn:E1; [|discriminate E0]. destruct (scl (eps e)) eqn:E2; [|discriminate E0].
  destruct H as [ie [ir [db [da [d [hv [-> [-> [H1 [H2 [H3 [H4 [H5 [H6 [H7 H8]]]]]]]]]]]]]]]. destruct (H5 E2) as [Q1 Q2]. destruct (HSC _ _ _ _ H1 E1) as [Q3 Q4].
  exists ie, ir, db, da, d, hv. split; [reflexivity|]. split; [reflexivity|]. split; [eapply BK_C; eassumption|]. split; [apply IH; assumption|]. split; [eapply nv_C; eassumption|].
  split; [exact H4|]. split; [exact H5|]. split; [eapply nv_C; eassumption|]. split; [apply SMl_C; assumption|]. intros x1 R1 R2. apply SMl_C; [exact Q3|]. exact (H8 x1 R1 R2).
Qed.
End Two.

(* nothing hidden *)
Definition noh : sum := Su i0 (Some (T zero zero zero)) zero true.
Lemma HH0 Y k0 : HH Y k0 [] noh 1 0.
Proof.
  split; [exact I|]. split; [|split; [apply zero_spec|split; [reflexivity|intros _; split; reflexivity]]].
  exists (fun y : Z => y). split.
  - exists 0, 0, 0, 0. split; [split; [lia|left; reflexivity]|]. do 3 (split; [apply zero_spec|]). intros y. unfold dz. repeat match goal with |- context [if ?b then _ else _] => destruct b end; lia.
  - intros y _ H. split; [exact H|]. split; reflexivity.
Qed.
Notation STK0 Y k0 := (Stack.STK Y k0 [] noh 1 0).
(* the stack below a cut, seen through the summary of its top entry *)
Lemma hide Y k0 e rest hid y D T : STK0 Y k0 (e :: rest) hid y D -> closed (e :: rest) = true -> L hid y = T ->
  (forall hv, Num.nv Y k0 (ehv e) hv -> hv <= T) -> exists d, D = Some d /\ y <= d /\ hid <> [] /\ forall Y' k0', HH Y' k0' hid (eps e) y d /\
  forall y', y <= y' <= d -> STK Y' k0' hid (eps e) y d [En (Hidden (eps e)) (eps e) false (ehv e)] hid y' (Some d).
Proof.
  intros HS0 HC HT Hhv. pose proof (STK_Rdy _ _ _ _ _ _ (HH0 Y k0) _ _ _ _ HS0) as RD. pose proof (STK_D _ _ _ _ _ _ _ _ _ _ HS0) as LD.
  pose proof (STK_nobad _ _ _ _ _ _ (HH0 Y k0) _ _ _ _ HS0) as NB. unfold closed in HC. cbn [forallb] in HC. apply andb_true_iff in HC as [E0 _].
  destruct (scl (bsum (eb e))) eqn:E1; [|discriminate E0]. destruct (scl (eps e)) eqn:E2; [|discriminate E0].
  destruct HS0 as [ie [ir [db [da [d [hv [-> [-> [H1 [H2 [H3 [H4 [H5 [H6 [H7 H8]]]]]]]]]]]]]]]. destruct (H5 E2) as [Q1 Q2]. specialize (Hhv _ H6). cbn [le_o] in LD.
  exists d. split; [reflexivity|]. split; [exact LD|]. split.
  { apply (BK_ne Y k0 [] noh 1 0 ltac:(lia)) in H1. destruct ie; [congruence|discriminate]. }
  intros Y' k0'. pose proof (SMl_C Y k0 Y' k0' _ _ _ _ Q1 H7) as S7. split.
  - split; [exact RD|]. split; [eapply SMl_SM; [exact RD|exact S7|lia|lia]|]. split; [eapply nv_C; eassumption|]. split; [intros x Hx; apply NB; lia|exact H5].
  - intros y' Hy. exists (ie ++ ir), (@nil sit), d, (@None Z), d, hv. split; [symmetry; apply app_nil_r|]. split; [reflexivity|]. split; [split; [reflexivity|split; [reflexivity|split; [reflexivity|exact Hy]]]|].
    split; [split; reflexivity|]. cbn [eps eleft ehv eb bsum]. split; [eapply nv_C; eassumption|]. split; [split; [lia|split; reflexivity]|]. split; [exact H5|]. split; [eapply nv_C; eassumption|].
    split; [eapply SMl_adv; [exact RD|exact S7|lia|lia]|]. intros x1 R1 R2. eapply SMl_SM; [exact RD|exact S7|lia|lia].
Qed.
End Cut.

(** * From one symbolic period to n of them *)
Module Leap.
Import Individual62.
Import List Arith ZArith Lia Bool. Import ListNotations.
Import Word Mach Num Visit Prof Item Stack Head Step Run Shift Cut.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Local Open Scope Z_scope.
Notation "c -->* c'" := (c -[ tm ]->* c') (at level 40).

Lemma HSW t : HS (HM false W55 t t false) false W55 t.
Proof.
  unfold HS. cbn [m0 mt mj mw mh]. split; [lia|]. rewrite Z.sub_diag. split; [split; reflexivity|]. exists false, W55. split; [split; reflexivity|].
  cbn [hend]. eexists _, _, _. split; [reflexivity|vm_compute; reflexivity].
Qed.
(* the state of the tape when the head N[5;5] is about to turn, the newest item being w R l c *)
Definition CUT (its : list sit) (w : word) (b : bool) (R l c T K : Z) (v : VS) (y : Z) : Prop := exists i x,
  sw i = w /\ sr i = R /\ sl i = l /\ c <= sc i /\ (b = true -> c = sc i) /\ R <= x /\ lat i x = y /\ Live v (i :: its) x K /\ PassAt (i :: its) x T /\ vt v = true /\ vJ v = false /\ vh v = W55.

Section Env.
Variables Y k0 : Z.
Notation nv := (Num.nv Y k0).
Variable cx : ctx.
Hypothesis Hcx : cxok Y k0 cx.
Variable hid : list sit.
Variable hs : sum.
Variables xh dh : Z.
Hypothesis Hhid : HH Y k0 hid hs xh dh.
Notation STK := (Stack.STK Y k0 hid hs xh dh).
Notation BK := (Stack.BK Y k0 hid hs xh dh).
Notation INV := (Run.INV Y k0 hid hs xh dh).

Lemma cutx_inv s xn : cutx cx s = Some xn -> pend s = None /\ hhalt (hd s) = false /\ exists e e1 st, stk s = e :: e1 :: st /\ head_at cx (hd s) (te (hd s)) = Some (false, W55) /\
  fex cx (stk s) (te (hd s)) = Some (Some xn) /\ ncmp cx (sdl (eps e)) xn = Some Gt.
Proof.
  unfold cutx. destruct (pend s); [discriminate|]. destruct (hhalt (hd s)); [discriminate|]. destruct (stk s) as [|e [|e1 st]] eqn:Est; try discriminate. rewrite <- Est.
  destruct (head_at cx (hd s) (te (hd s))) as [[j w]|] eqn:E1; [|discriminate]. destruct j; [discriminate|]. destruct (weq w W55) eqn:E2; [|discriminate]. apply weq_ok in E2. subst w.
  destruct (fex cx (stk s) (te (hd s))) as [[x|]|] eqn:E3; try discriminate. destruct (ncmp cx (sdl (eps e)) x) as [[| |]|] eqn:E4; try discriminate. intros H. injection H as ->.
  split; [reflexivity|]. split; [reflexivity|]. exists e, e1, st. rewrite Est. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|exact E4].
Qed.
Lemma cutx_ok s v its x K xn : INV s v its x K -> cutx cx s = Some xn -> exists v1 x1 D T, cfgV v -->* cfgV v1 /\ x <= x1 /\ Live v1 its x1 K /\ STK (stk s) its x1 D /\ PassAt its x1 T /\
  vt v1 = true /\ vJ v1 = false /\ vh v1 = W55 /\ nv (te (hd s)) T /\ nv (kend s) K.
Proof.
  intros [m [D [HL [HS0 [HK [HD [Hh Hp]]]]]]] H. destruct (cutx_inv _ _ H) as [Ep [Eh [e [e1 [st [Est [Ea [Ef Ec]]]]]]]]. rewrite Ep in Hp. cbn [pnd] in Hp.
  pose proof HD as [_ [_ [_ [D4 _]]]]. pose proof Hh as [B0 _]. pose proof (fex_ok Y k0 cx Hcx hid hs xh dh Hhid _ _ _ _ _ _ _ HS0 D4 ltac:(lia) Ef) as [x1 [N1 [N2 N3]]].
  pose proof (STK_Rdy Y k0 hid hs xh dh Hhid _ _ _ _ HS0) as RD.
  assert (exists d, D = Some d /\ nv (sdl (eps e)) d) as [d [-> Nd]] by (rewrite Est in HS0; destruct HS0 as [ie [ir [db [da [d [hv [_ [-> [_ [_ [G3 _]]]]]]]]]]]; exists d; split; [reflexivity|exact G3]).
  pose proof (ncmp_spec Y k0 cx Hcx _ _ _ _ Nd N1) as C1. rewrite Ec in C1. cbn [cmpP] in C1.
  destruct (inv_adv Y k0 hid hs xh dh Hhid (stk s) v its x K m (Some d) x1 HL HS0 Hp Hh N2 ltac:(cbn [le_o]; lia)) as [v1 [S1 [L1 [K1 [T1 H1]]]]]; [intros y Hy Q; pose proof (PA_unique _ _ _ _ _ RD (proj1 Hy) N2 Q N3); lia|].
  exists v1, x1, (Some d), (mt m). split; [exact S1|]. split; [exact N2|]. split; [exact L1|]. split; [exact K1|]. split; [exact N3|]. split; [exact T1|].
  rewrite (proj2 N3) in H1. destruct (head_at_ok Y k0 cx Hcx _ _ _ _ _ _ _ _ HD H1 D4 Ea) as [Q1 Q2]. split; [symmetry; exact Q1|]. split; [symmetry; exact Q2|]. split; [exact D4|exact HK].
Qed.
Lemma topitem_ok st its x D it rest : STK st its x D -> topitem st = Some (it, rest) -> exists i its1 c1 N F a da, its = i :: its1 /\ LB it i c1 /\ IT Y k0 it (low i c1) N F a /\ sr i <= x /\ STK rest its1 (lat i x) da /\
  D <> None.
Proof.
  destruct st as [|e st]; [discriminate|]. cbn [topitem]. destruct (eb e) as [it0 s0| |] eqn:Eb; try discriminate. intros HS0 H. injection H as -> ->.
  destruct HS0 as [ie [ir [db [da [d [hv [-> [-> [H1 [H2 _]]]]]]]]]]. rewrite Eb in H1. destruct H1 as [i [c1 [N [F [a [-> [Q1 [Q2 [Q3 _]]]]]]]]].
  exists i, ir, c1, N. exists F, a, da. split; [reflexivity|]. split; [exact Q1|]. split; [exact Q2|]. split; [lia|]. split; [exact H2|discriminate].
Qed.
Lemma push_nil b0 t st' : push cx b0 [] t = Some st' -> exists e, st' = [e].
Proof.
  unfold push. cbv zeta. intros H. match type of H with (match ?X with Some _ => _ | None => _ end) = _ => destruct X as [hv|]; [|discriminate H] end. injection H as <-. eauto.
Qed.
Lemma cutst_ok b p r l c st t K s u w N F a R vl vc T vK v its y D : PS w p N F a -> nv r R -> nv l vl -> nv c vc -> nv t T -> nv K vK ->
  CUT its w b R vl vc T vK v y -> STK st its y D -> cutst cx b p r l c st t K = Some (s, u) -> exists its' x, INV s v its' x vK.
Proof.
  intros HP Hr Hl Hc Ht HK [i [x [<- [<- [<- [Q1 [Q2 [Q3 [Q4 [Q5 [Q6 [Q7 [Q8 Q9]]]]]]]]]]]]] HS0 H. unfold cutst in H.
  destruct (leaf cx (mkitem b p r l c)) as [b0|] eqn:E1; [|discriminate H]. destruct (push cx b0 st t) as [st'|] eqn:E2; [|discriminate H].
  match type of H with (match cutx cx ?z with Some _ => _ | None => _ end) = _ => set (s0 := z) in *; destruct (cutx cx s0) as [xn|] eqn:E3; [|discriminate H] end. injection H as <- <-.
  assert (IT Y k0 (mkitem b p r l c) (low i vc) N F a) as ITn by (apply (mkitem_IT Y k0); assumption). pose proof (IT_good Y k0 _ _ _ _ _ _ ITn) as Gd.
  destruct (leaf_ok Y k0 cx Hcx _ _ _ _ _ _ ITn E1) as [sm [dd [-> [G1 [[dv [D1 [D2 D3]]] [G2 [G3 G4]]]]]]]. cbn [low sr] in D2, D3. subst dd.
  destruct (cutx_inv _ _ E3) as [_ [_ [e [e1 [st1 [Est [_ [Ef Ec]]]]]]]]. cbn [s0 stk Mach.hd te] in Est, Ef.
  destruct st as [|e0 st]. { exfalso. apply push_nil in E2 as [e2 ->]. discriminate Est. }
  pose proof Q6 as [PP PL]. cbn [L] in PL. rewrite Q4 in PL.
  destruct (push_weak Y k0 cx Hcx hid hs xh dh Hhid _ _ _ _ _ _ _ _ x _ _ _ _ _ _ _ ITn G3 G1 D1 Q3 ltac:(rewrite Q4; exact HS0) Ht ltac:(rewrite Q4; lia) E2) as [e' [Est' [Eb [[hv [V1 V2]] [d' [W1 W2]]]]]].
  rewrite Est' in Est. injection Est as <- <- <-. subst st'.
  pose proof (fex_weak Y k0 cx Hcx hid hs xh dh Hhid _ _ _ _ _ _ _ _ x _ _ _ _ _ _ _ ITn G3 G1 Q3 Eb ltac:(rewrite Q4; exact HS0) V1 V2 Ht ltac:(rewrite Q4; lia) Ef) as [x2 [X1 [X2 X3]]].
  assert (Rdy (i :: its) x) as RD by (split; [exact Q3|split; [exact Gd|rewrite Q4; eapply STK_Rdy; [exact Hhid|exact HS0]]]).
  pose proof (PA_unique _ _ _ _ _ RD (Z.le_refl x) X2 Q6 X3) as <-. pose proof (ncmp_spec Y k0 cx Hcx _ _ _ _ W1 X1) as C1. rewrite Ec in C1. cbn [cmpP] in C1.
  assert (BK (Leaf (mkitem b p r l c) sm) [i] x dv) as BN.
  { cbn [Stack.BK]. exists i, vc, N, F, a. split; [reflexivity|]. split; [split; [exact Q1|exact Q2]|]. split; [exact ITn|]. split; [lia|]. split; [exact G3|]. split; [exact G1|].
    split; [exact D1|]. split; [eapply low_quiet; [exact Q1|exact D3]|]. split; intros Q; rewrite G4 in Q; destruct (itC _), (trC (str sm)), (isC (sdl sm)); try discriminate Q; [split; reflexivity|reflexivity]. }
  destruct (push_ok Y k0 cx Hcx hid hs xh dh Hhid _ _ _ _ [i] its x _ D _ BN ltac:(cbn [L]; rewrite Q4; exact HS0) Ht ltac:(cbn [L]; rewrite Q4; lia) E2) as [d2 P1].
  exists (i :: its), x, (HM false W55 T T false), (Some d2). split; [exact Q5|]. split; [exact P1|]. split; [exact HK|].
  split; [split; [reflexivity|split; [reflexivity|split; [exact Ht|split; [exact Ht|reflexivity]]]]|]. split; [|exact Q7]. rewrite Q8, Q9, (proj2 Q6). apply HSW.
Qed.

Hypothesis Hne : xh <= dh -> hid <> [].
Variable lookup : word -> option prof.
Hypothesis Hlk : forall w p, lookup w = Some p -> exists N F a, PS w p N F a.
Lemma period_ok fuel : forall s v its x K s' u, INV s v its x K -> period lookup cx fuel s = Some (s', u) ->
  exists v' its' x' K', cfgV v -->* cfgV v' /\ INV s' v' its' x' K' /\ cutx cx s' = Some u.
Proof.
  induction fuel as [|fuel IH]; intros s v its x K s' u HI H; [discriminate H|]. cbn [period] in H. pose proof (tick_ok Y k0 cx Hcx hid hs xh dh Hhid Hne lookup Hlk _ _ _ _ _ HI) as G.
  destruct (tick cx lookup s) as [s1|]; [|discriminate H]. destruct G as [v1 [its1 [x1 [K1 [S1 I1]]]]]. destruct (cutx cx s1) as [u1|] eqn:E.
  - injection H as <- <-. exists v1, its1, x1, K1. split; [exact S1|]. split; [exact I1|exact E].
  - destruct (IH _ _ _ _ _ _ _ I1 H) as [v2 [its2 [x2 [K2 [S2 G]]]]]. exists v2, its2, x2, K2. split; [eapply evstep_trans; eassumption|exact G].
Qed.
Lemma one_period_ok b p dr x0 l c kl kc t K hv it2 t2 K2 w N F a R vl vc T vK v y : PS w p N F a -> nv (nadd (A (ci i12) c0' (ci x0)) dr) R -> nv (lin1 l kl) vl -> nv (lin1 c kc) vc -> nv (lin1 t (ci i12)) T -> nv K vK ->
  CUT hid w b R vl vc T vK v y -> STK [En (Hidden hs) hs false hv] hid y (Some dh) -> one_period lookup cx b p dr x0 l c kl kc t K (En (Hidden hs) hs false hv) = Some (it2, t2, K2) ->
  exists v' y' w2 N2 F2 a2 R2 L2 C2 T2 k2, cfgV v -->* cfgV v' /\ PS w2 (ip it2) N2 F2 a2 /\ nv (rz it2) (R2 + Z.of_nat N2 - Z.of_nat a2) /\ nv (l0 it2) L2 /\ nv (Mach.c0 it2) C2 /\ nv t2 T2 /\ nv K2 k2 /\
    CUT hid w2 (ex it2) R2 L2 C2 T2 k2 v' y' /\ xh <= y' <= dh.
Proof.
  intros HP Hr Hl Hc Ht HK HC HS0 H. unfold one_period in H. destruct (cutst cx b p _ _ _ _ _ K) as [[s u]|] eqn:E1; [|discriminate H].
  destruct (cutst_ok _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HP Hr Hl Hc Ht HK HC HS0 E1) as [its0 [x1 I1]].
  destruct (period lookup cx 200 s) as [[s2 u2]|] eqn:E2; [|discriminate H]. destruct (period_ok _ _ _ _ _ _ _ _ I1 E2) as [v2 [its2 [x2 [k2 [S2 [I2 E3]]]]]].
  destruct (topitem (stk s2)) as [[it rest]|] eqn:E4; [|discriminate H]. destruct rest as [|e [|]]; try discriminate H. destruct (eb e) eqn:Eb; try discriminate H. injection H as <- <- <-.
  destruct (cutx_ok _ _ _ _ _ _ I2 E3) as [v3 [x3 [D [T2 [S3 [X3 [L3 [K3 [P3 [Q1 [Q2 [Q3 [N1 N2]]]]]]]]]]]]].
  destruct (topitem_ok _ _ _ _ _ _ K3 E4) as [i [its1 [c1 [Na [Fa [aa [da [-> [LB1 [IT1 [Rx [K4 _]]]]]]]]]]]].
  destruct K4 as [ie [ir [db [da' [d [hv' [-> [_ [B1 [B2 _]]]]]]]]]]. destruct B2 as [-> _]. rewrite Eb in B1. destruct B1 as [_ [-> [_ B1]]]. rewrite app_nil_r in *.
  exists v3, (lat i x3), (sw i), Na. exists Fa, aa, (sr i), (sl i). exists c1, T2, k2. split; [eapply evstep_trans; eassumption|]. split; [exact (i_ps _ _ _ _ _ _ _ IT1)|]. split; [exact (i_rz _ _ _ _ _ _ _ IT1)|].
  split; [exact (i_l _ _ _ _ _ _ _ IT1)|]. split; [exact (i_c _ _ _ _ _ _ _ IT1)|]. split; [exact N1|]. split; [exact N2|]. split; [|exact B1].
  exists i, x3. destruct LB1 as [LB1 LB2]. repeat (split; [first [reflexivity|assumption]|]). assumption.
Qed.
End Env.

Section Iter.
Variable lookup : word -> option prof.
Hypothesis Hlk : forall w p, lookup w = Some p -> exists N F a, PS w p N F a.
Variable hid : list sit.
Variable hs : sum.
Variables xh dh : Z.
Hypothesis Hhid : forall Y k0, HH Y k0 hid hs xh dh.
Hypothesis Hne : hid <> [].
Variable hv : num.
Hypothesis Hst : forall Y k0 y, xh <= y <= dh -> Stack.STK Y k0 hid hs xh dh [En (Hidden hs) hs false hv] hid y (Some dh).
Variables (w : word) (p : prof) (N F a : nat) (b : bool) (dr K : num) (x0 n : PrimInt63.int) (l c kl kc t ym : cn).
Variables (vl vc KL KC VT vK V : Z).
Hypothesis HP : PS w p N F a.
Hypothesis Hdr : forall Y k0, Num.nv Y k0 dr (Z.of_nat a - Z.of_nat N).
Hypothesis HK : forall Y k0, Num.nv Y k0 K vK.
Hypothesis Hx0 : 0 <= sz x0 < 12.
Hypothesis Hl : cv l vl.
Hypothesis Hc : cv c vc.
Hypothesis Hkl : cv kl KL.
Hypothesis Hkc : cv kc KC.
Hypothesis Ht : cv t VT.
Hypothesis Hym : cv ym V.
Hypothesis HV : 0 <= V.
Hypothesis Hn : sz (PrimInt63.sub n i1) = sz n - 1.
Hypothesis Hok : per_ok lookup ym n b p dr x0 l c kl kc t K (En (Hidden hs) hs false hv) = true.
Definition CK (k Y : Z) (v : VS) (y : Z) : Prop := CUT hid w b (12 * Y + sz x0 + (Z.of_nat a - Z.of_nat N)) (vl + KL * k) (vc + KC * k) (VT + 12 * k) vK v y.

Lemma per_step k Y v y : 0 <= k < sz n -> V <= Y -> xh <= y <= dh -> CK k Y v y -> exists Y' v' y', 2 * Y <= Y' /\ cfgV v -->* cfgV v' /\ xh <= y' <= dh /\ CK (k + 1) Y' v' y'.
Proof.
  intros Hk HY Hy HC. assert (cxok Y k (Cx ym (PrimInt63.sub n i1))) as Hcx by (eapply ytop_ok; [exact Hym|lia|rewrite Hn; lia]).
  destruct (per_ok_val lookup _ _ _ _ _ _ _ _ _ _ _ _ _ Y k vl vc KL KC VT vK Hok Hcx Hx0 Hl Hc Hkl Hkc Ht (HK _ _)) as [it2 [t2 [K2 [E1 [E2 [E3 [E4 [E5 G]]]]]]]].
  destruct (one_period_ok Y k _ Hcx hid hs xh dh (Hhid Y k) (fun _ => Hne) lookup Hlk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HP (rnum_ok Y k _ _ _ (Hdr Y k)) (lin1_ok Y k _ _ _ _ Hl Hkl) (lin1_ok Y k _ _ _ _ Hc Hkc)
    (lin1_ok Y k _ _ _ _ Ht (ci_spec i12)) (HK _ _) HC (Hst Y k y Hy) E1) as [v' [y' [w2 [N2 [F2 [a2 [R2 [L2 [C2 [T2 [k2 [S1 [P2 [Q1 [Q2 [Q3 [Q4 [Q5 [Q6 Q7]]]]]]]]]]]]]]]]]]].
  destruct (G _ _ _ _ _ Q1 Q2 Q3 Q4 Q5) as [G1 [G2 [G3 [G4 [G5 G6]]]]]. subst L2 C2 T2 k2.
  assert (w2 = w) as -> by (rewrite <- (p_s0 _ _ _ _ _ P2), <- (p_s0 _ _ _ _ _ HP); exact E2).
  assert (N2 = N) as -> by (pose proof (p_nu _ _ _ _ _ P2); pose proof (p_nu _ _ _ _ _ HP); lia). assert (a2 = a) as -> by (pose proof (p_a _ _ _ _ _ P2); pose proof (p_a _ _ _ _ _ HP); lia).
  pose proof (Z.div_mod (R2 + Z.of_nat N - Z.of_nat a) 12 ltac:(lia)) as DM. rewrite G5 in DM. exists ((R2 + Z.of_nat N - Z.of_nat a) / 12), v', y'. split; [lia|]. split; [exact S1|]. split; [exact Q7|].
  unfold CK. rewrite E5 in Q6. replace (12 * ((R2 + Z.of_nat N - Z.of_nat a) / 12) + sz x0 + (Z.of_nat a - Z.of_nat N)) with R2 by lia. exact Q6.
Qed.
Lemma per_iter Y v y : V <= Y -> xh <= y <= dh -> CK 0 Y v y -> forall j : nat, Z.of_nat j <= sz n -> exists Y' v' y', 2 ^ Z.of_nat j * V <= Y' /\ cfgV v -->* cfgV v' /\ xh <= y' <= dh /\ CK (Z.of_nat j) Y' v' y'.
Proof.
  intros HY Hy HC. induction j as [|j IH]; intros Hj.
  - exists Y, v, y. split; [change (2 ^ Z.of_nat 0) with 1; lia|]. split; [apply evstep_refl|]. split; [exact Hy|exact HC].
  - destruct (IH ltac:(lia)) as [Y1 [v1 [y1 [B1 [S1 [B2 C1]]]]]]. pose proof (Z.pow_pos_nonneg 2 (Z.of_nat j) ltac:(lia) ltac:(lia)) as P2.
    destruct (per_step (Z.of_nat j) Y1 v1 y1 ltac:(lia) ltac:(nia) B2 C1) as [Y2 [v2 [y2 [B3 [S2 [B4 C2]]]]]]. exists Y2, v2, y2. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. split; [nia|].
    split; [eapply evstep_trans; eassumption|]. split; [exact B4|]. rewrite <- Z.add_1_r. exact C2.
Qed.
End Iter.
End Leap.

(** * The whole run *)
Module Main.
Import Individual62.
Import List Arith ZArith Lia Bool. Import ListNotations.
Import Eqb Word Mach Num Visit Prof Item Stack Head Step Run Shift Cut Leap.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Local Open Scope Z_scope.
Notation "c -->* c'" := (c -[ tm ]->* c') (at level 40).

(* ---- moving the clock between the two items next to a leap ---- *)
Section Env.
Variables Y k0 : Z.
Notation nv := (Num.nv Y k0).
Variable cx : ctx.
Hypothesis Hcx : cxok Y k0 cx.
Variable hid : list sit.
Variable hs : sum.
Variables xh dh : Z.
Hypothesis Hhid : HH Y k0 hid hs xh dh.
Notation STK := (Stack.STK Y k0 hid hs xh dh).
Notation BK := (Stack.BK Y k0 hid hs xh dh).
Definition SAME (its its' : list sit) (x : Z) : Prop := L its' x = L its x /\ forall h rws, Rl its x h rws -> Rl its' x h rws.

Lemma rebase_ok eB eT bot t its x D vt st' : STK (eB :: eT :: bot) its x D -> nv t vt -> L its x <= vt -> rebase cx eB eT bot t = Some st' -> exists its' D', STK st' its' x D' /\ SAME its its' x.
Proof.
  intros HS0 Ht Hl H. pose proof (STK_D Y k0 hid hs xh dh _ _ _ _ HS0) as LD. unfold rebase in H. destruct HS0 as [ie [ir [db [da [d [hv [-> [-> [H1 [H2 [H3 _]]]]]]]]]]]. cbn [le_o] in LD.
  destruct (eb eB) as [iB sB| |] eqn:EB; [|discriminate H|discriminate H]. destruct (eb eT) as [iT sT| |] eqn:ET; [|discriminate H|discriminate H].
  destruct H1 as [i [cB [NB [FB [aB [-> [LBB [ITB [XB _]]]]]]]]]. pose proof (STK_D Y k0 hid hs xh dh _ _ _ _ H2) as LT0.
  destruct H2 as [ie2 [ir2 [db2 [da2 [dT [hv2 [-> [-> [P1 [P2 [P3 _]]]]]]]]]]]. rewrite ET in P1. destruct P1 as [j [cT [NT [FT [aT [-> [LBT [ITT [XT _]]]]]]]]]. cbn [le_o] in LT0. change (L [i] x) with (lat i x) in *. change (L [j] (lat i x)) with (lat j (lat i x)) in *.
  pose proof (i_r _ _ _ _ _ _ _ ITT) as RT. cbn [low sr] in RT.
  match type of H with (match ?X with Some _ => _ | None => _ end) = _ => destruct X as [dd|] eqn:Ed; [|discriminate H] end.
  assert (exists q, nv dd q) as [q Hq].
  { destruct (r0 iT) as [|a0 b0 c1]; [discriminate Ed|]. injection Ed as <-. destruct RT as [va [vb [vc [Q1 [Q2 _]]]]]. exists (va * Y + vb * k0 + 0), va, vb, 0. split; [exact Q1|]. split; [exact Q2|]. split; [apply c0_spec|reflexivity]. }
  destruct (leaf cx (mkitem (ex iT) _ _ _ _)) as [bT|] eqn:E1 in H; [|discriminate H]. destruct (lowc cx (Mach.c0 iB)) as [cl|] eqn:E2; [|discriminate H].
  destruct (leaf cx (mkitem (ex iB &&& _) _ _ _ _)) as [bB|] eqn:E3 in H; [|discriminate H]. match type of H with (if ?X then _ else _) = _ => destruct X eqn:E4; [|discriminate H] end. apply an3 in E4 as [E4 E5].
  destruct (push cx bT bot t) as [st1|] eqn:E6; [|discriminate H].
  destruct (lowc_ok Y k0 cx _ _ _ Hcx E2 (i_c _ _ _ _ _ _ _ ITB)) as [u [U1 [U2 U3]]]. cbn [low sc] in U2, U3.
  set (j' := SI (sw j) (sr j - q) (sl j) (sc j)). set (i' := SI (sw i) (sr i) (sl i - q) (sc i)).
  pose proof (mkitem_IT Y k0 (ex iT) _ _ _ _ _ _ _ _ _ _ _ (i_ps _ _ _ _ _ _ _ ITT) (nsub_spec Y k0 _ _ _ _ RT Hq) (i_l _ _ _ _ _ _ _ ITT) (i_c _ _ _ _ _ _ _ ITT)) as IT1.
  pose proof (mkitem_IT Y k0 (ex iB &&& isC (Mach.c0 iB)) _ _ _ _ _ _ _ _ _ _ _ (i_ps _ _ _ _ _ _ _ ITB) (i_r _ _ _ _ _ _ _ ITB) (nsub_spec Y k0 _ _ _ _ (i_l _ _ _ _ _ _ _ ITB) Hq) U1) as IT2.
  destruct (leaf_BK Y k0 cx Hcx hid hs xh dh _ j' cT _ _ _ bT IT1) as [d1 B1]; [exact LBT|exact E1|].
  destruct (leaf_BK Y k0 cx Hcx hid hs xh dh _ i' u _ _ _ bB IT2) as [d2 B2]; [|exact E3|].
  { destruct LBB as [LB1 LB2]. unfold LB. change (sc i') with (sc i). split; [lia|]. intros Q. change ((ex iB &&& isC (Mach.c0 iB)) = true) in Q. apply an3 in Q as [Q1 Q2]. rewrite (U3 Q2). exact (LB2 Q1). }
  change (sr j') with (sr j - q) in B1. change (sr i') with (sr i) in B2.
  pose proof (leb_ok Y k0 cx Hcx _ _ _ _ P3 (nadd_spec Y k0 _ _ _ _ (BK_nv Y k0 hid hs xh dh Hhid _ _ _ _ B1) Hq) E4) as M1. pose proof (leb_ok Y k0 cx Hcx _ _ _ _ H3 (BK_nv Y k0 hid hs xh dh Hhid _ _ _ _ B2) E5) as M2.
  assert (lat i' x = lat i x - q) as L1 by (unfold lat, ix; cbn [i' sw sr sl]; lia).
  assert (lat j' (lat i x - q) = lat j (lat i x) /\ wat j' (lat i x - q) = wat j (lat i x) /\ cat j' (lat i x - q) = cat j (lat i x)) as [L2 [L3 L4]].
  { unfold lat at 1 3, wat, cat, ix. cbn [j' sw sr sl sc]. replace (lat i x - q - (sr j - q)) with (lat i x - sr j) by lia. repeat split; reflexivity. }
  assert (BK bT [j'] (lat i x - q) d1) as B3 by (eapply BK_adv; [exact Hhid|exact B1|lia] || (eapply BK_adv; [exact B1|lia])).
  assert (BK bB [i'] x d2) as B4 by (eapply BK_adv; [exact Hhid|exact B2|lia] || (eapply BK_adv; [exact B2|lia])).
  cbn [L Datatypes.app] in Hl.
  destruct (push_ok Y k0 cx Hcx hid hs xh dh Hhid _ _ _ _ [j'] ir2 _ _ _ _ B3 ltac:(cbn [L]; rewrite L2; exact P2) Ht ltac:(cbn [L]; rewrite L2; exact Hl) E6) as [d3 S1].
  destruct (push_ok Y k0 cx Hcx hid hs xh dh Hhid _ _ _ _ [i'] ([j'] ++ ir2) _ _ _ _ B4 ltac:(cbn [L]; rewrite L1; exact S1) Ht ltac:(cbn [L Datatypes.app]; rewrite L1, L2; exact Hl) H) as [d4 S2].
  exists ([i'] ++ [j'] ++ ir2), (Some d4). split; [exact S2|]. split; [cbn [L Datatypes.app]; rewrite L1, L2; reflexivity|].
  intros h rws G. cbn [Datatypes.app Rl] in *. destruct rws as [|[g1 w1] [|[g2 w2] r]]; [exact G|destruct G as [_ [_ [_ [_ [_ G]]]]]; destruct G|].
  destruct G as [G1 [G2 [G3 [G4 [G5 [G6 [G7 [G8 [G9 [G10 G11]]]]]]]]]]. rewrite L1, L2, L3, L4. repeat (split; [first [assumption|cbn [j' i' sr]; lia]|]). exact G11.
Qed.
Lemma Rl_tail ir ir' ie : forall x, (forall h rws, Rl ir (L ie x) h rws -> Rl ir' (L ie x) h rws) -> forall h rws, Rl (ie ++ ir) x h rws -> Rl (ie ++ ir') x h rws.
Proof.
  induction ie as [|i ie IH]; intros x H h rws; [apply H|]. cbn [Datatypes.app Rl]. destruct rws as [|[g w] r]; [auto|]. intros [G1 [G2 [G3 [G4 [G5 G6]]]]].
  repeat (split; [assumption|]). apply (IH _ H), G6.
Qed.
Lemma settle_eq e e' bot t : settle cx (e :: e' :: bot) t = if match bot with [] => true | e2 :: _ => scl (eps e2) end then rebase cx e e' bot t else match settle cx (e' :: bot) t with Some st' => push cx (eb e) st' t | None => None end.
Proof. reflexivity. Qed.
Lemma settle_ok t vt : nv t vt -> forall st its x D st', STK st its x D -> L its x <= vt -> settle cx st t = Some st' -> exists its' D', STK st' its' x D' /\ SAME its its' x.
Proof.
  intros Ht. induction st as [|e st IH]; intros its x D st' HS0 Hl H; [discriminate H|]. destruct st as [|e' bot]; [discriminate H|]. rewrite settle_eq in H.
  match type of H with (if ?X then _ else _) = _ => destruct X end; [eapply rebase_ok; eassumption|]. destruct (settle cx (e' :: bot) t) as [st1|] eqn:E1; [|discriminate H].
  destruct HS0 as [ie [ir [db [da [d [hv [-> [-> [H1 [H2 _]]]]]]]]]]. rewrite L_app in Hl. destruct (IH _ _ _ _ H2 Hl eq_refl) as [ir' [D1 [S1 [EL ER]]]].
  destruct (push_ok Y k0 cx Hcx hid hs xh dh Hhid _ _ _ _ ie ir' _ _ _ _ H1 S1 Ht ltac:(rewrite EL; exact Hl) H) as [d2 S2].
  exists (ie ++ ir'), (Some d2). split; [exact S2|]. split; [rewrite !L_app; exact EL|]. apply Rl_tail, ER.
Qed.
End Env.

Section Look.
Variable lookup : word -> option prof.
Hypothesis Hlk : forall w p, lookup w = Some p -> exists N F a, PS w p N F a.
Definition GOOD (ym : cn) (s : mst) (v : VS) : Prop := exists Y its x K, cxok Y 0 (Cx ym i0) /\ Run.INV Y 0 [] noh 1 0 s v its x K.

Lemma jump_ok ym s v ym2 s2 : GOOD ym s v -> jump lookup ym s = Some (ym2, s2) -> exists v2, cfgV v -->* cfgV v2 /\ GOOD ym2 s2 v2.
Proof.
  intros [Y [its [x [K [Hcx HI]]]]] H. apply jump_inv in H as [xn [it [e [rest [l [c [t [ym' [it2 [u1 [u2 [l2 [c2 [n H]]]]]]]]]]]]]]. cbv zeta in H.
  destruct H as [E1 [E2 [E3 [E4 [E5 [E6 [E7 [E8 [E9 [E10 [E11 [E12 [E13 [E14 [E15 E16]]]]]]]]]]]]]]].
  destruct (cutx_ok Y 0 _ Hcx [] noh 1 0 (HH0 Y 0) _ _ _ _ _ _ HI E1) as [v1 [x1 [D [T [S1 [X1 [L1 [K1 [P1 [Q1 [Q2 [Q3 [N1 N2]]]]]]]]]]]]].
  destruct (topitem_ok Y 0 [] noh 1 0 _ _ _ _ _ _ K1 E2) as [i [hid [c1 [N [F [a [da [-> [LB1 [IT1 [Rx [K2 _]]]]]]]]]]]]. pose proof P1 as [_ PL]. cbn [L] in PL.
  rewrite E6 in N1. destruct (hide Y 0 e rest hid (lat i x1) da T K2 E3 PL) as [d [-> [Hy [Hne G]]]]; [intros hv Qh; exact (leb_ok Y 0 _ Hcx _ _ _ _ Qh N1 E7)|].
  pose proof (i_ps _ _ _ _ _ _ _ IT1) as HP. pose proof (i_r _ _ _ _ _ _ _ IT1) as Rr. pose proof (i_rz _ _ _ _ _ _ _ IT1) as Rz. pose proof (i_l _ _ _ _ _ _ _ IT1) as Rl0. pose proof (i_c _ _ _ _ _ _ _ IT1) as Rc.
  cbn [low sw sr sl sc] in HP, Rr, Rz, Rl0, Rc. rewrite E4 in Rl0. rewrite E5 in Rc. cbn [Num.nv] in Rl0, Rc, N1.
  assert (forall Y' k', Num.nv Y' k' (nsub (r0 it) (rz it)) (Z.of_nat a - Z.of_nat N)) as Hdr.
  { intros Y' k'. eapply nv_C; [exact E9|]. eapply nv_eq; [exact (nsub_spec Y 0 _ _ _ _ Rr Rz)|lia]. }
  assert (forall Y' k', Num.nv Y' k' (kend s) K) as HK by (intros Y' k'; eapply nv_C; [exact E8|exact N2]).
  destruct (wfc_ok _ E11) as [V [V1 V2]]. pose proof (E12 _ _ _ Hcx V1 Rz) as V3. set (x0 := nmod12 (rz it)) in *.
  assert (sz x0 = (sr i + Z.of_nat N - Z.of_nat a) mod 12) as Ex0 by (destruct (nmod12_spec Y 0 _ _ Rz) as [Q|Q]; [fold x0 in Q; lia|exact Q]).
  pose proof (Z.mod_pos_bound (sr i + Z.of_nat N - Z.of_nat a) 12 ltac:(lia)) as MB. pose proof (Z.div_mod (sr i + Z.of_nat N - Z.of_nat a) 12 ltac:(lia)) as DM. set (Y1 := (sr i + Z.of_nat N - Z.of_nat a) / 12) in *. rewrite <- Ex0 in MB, DM.
  assert (forall KL KC, CUT hid (sw i) (ex it) (12 * Y1 + sz x0 + (Z.of_nat a - Z.of_nat N)) (sl i + KL * 0) (c1 + KC * 0) (T + 12 * 0) K v1 (lat i x1)) as C0.
  { intros KL KC. rewrite !Z.mul_0_r, !Z.add_0_r. exists i, x1. destruct LB1 as [LB1 LB2]. split; [reflexivity|]. split; [lia|]. split; [reflexivity|]. split; [exact LB1|]. split; [exact LB2|]. split; [lia|]. split; [reflexivity|].
    split; [exact L1|]. split; [exact P1|]. split; [exact Q1|]. split; [exact Q2|exact Q3]. }
  assert (cxok Y1 0 (Cx ym' i0)) as Hcx1 by (eapply ytop_ok; [exact V1|lia|change (sz i0) with 0; lia]).
  destruct (one_period_ok Y1 0 _ Hcx1 hid (eps e) (lat i x1) d (proj1 (G Y1 0)) (fun _ => Hne) lookup Hlk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HP (rnum_ok Y1 0 _ _ _ (Hdr Y1 0)) (lin1_ok Y1 0 _ _ _ _ Rl0 c0_spec) (lin1_ok Y1 0 _ _ _ _ Rc c0_spec)
    (lin1_ok Y1 0 _ _ _ _ N1 (ci_spec i12)) (HK _ _) (C0 0 0) (proj2 (G Y1 0) _ (conj (Z.le_refl _) Hy)) E13) as [_ [_ [_ [_ [_ [_ [_ [L2 [C2 [_ [_ [_ [_ [_ [W1 [W2 _]]]]]]]]]]]]]]]].
  destruct (cpart_ok _ _ _ _ _ E14 W1) as [zl Zl]. destruct (cpart_ok _ _ _ _ _ E15 W2) as [zc Zc]. pose proof (csub_ok _ _ _ _ Zl Rl0) as Hkl. pose proof (csub_ok _ _ _ _ Zc Rc) as Hkc.
  destruct (far_inv lookup _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ V _ _ _ _ _ E16 V1 ltac:(lia) Rl0 Rc Hkl Hkc N1) as [B1 [B2 [B3 [ym3 [s3 [u [l' [c' [t' [Er [B4 [B5 [B6 [B7 B8]]]]]]]]]]]]]]. injection Er as <- <-.
  assert (V <= Y1) as HV1 by lia. assert (Z.of_nat (Z.to_nat (sz n)) <= sz n) as Hj by (rewrite Z2Nat.id; lia).
  destruct (per_iter lookup Hlk hid (eps e) (lat i x1) d (fun Y' k' => proj1 (G Y' k')) Hne (ehv e) (fun Y' k' => proj2 (G Y' k')) (sw i) (ip it) N F a (ex it) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ K V HP Hdr HK MB Rl0 Rc Hkl Hkc N1 V1 ltac:(lia) B2 B3
    Y1 v1 (lat i x1) HV1 (conj (Z.le_refl _) Hy) (C0 _ _) (Z.to_nat (sz n)) Hj) as [Yn [vn [yn [J1 [J2 [J3 J4]]]]]].
  rewrite Z2Nat.id in J1, J4 by lia. pose proof (B4 _ J1) as Hcxn.
  assert (Stack.STK Yn 0 [] noh 1 0 (e :: rest) hid yn (Some d)) as K3.
  { eapply STK_adv; [apply HH0| |exact (proj1 J3)|exact (proj2 J3)]. eapply (STK_C Y 0 Yn 0 [] noh 1 0 [] noh 1 0); [lia| |exact E3|exact K2]. intros b0 its0 x2 d0. apply BK_SC, HH0. }
  change (Num.nv Yn 0 (Mach.C l') (sl i + (zl - sl i) * sz n)) in B5. change (Num.nv Yn 0 (Mach.C c') (c1 + (zc - c1) * sz n)) in B6. change (Num.nv Yn 0 (Mach.C t') (T + 12 * sz n)) in B7.
  destruct (cutst_ok Yn 0 _ Hcxn [] noh 1 0 (HH0 Yn 0) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HP (rnum_ok Yn 0 _ _ _ (Hdr Yn 0)) B5 B6 B7 (HK _ _) J4 K3 B8) as [its' [x' I2]].
  exists vn. split; [eapply evstep_trans; eassumption|]. exists Yn, its', x', K. split; [exact Hcxn|exact I2].
Qed.
Lemma leap_ok ym s v ym2 s2 : GOOD ym s v -> leap lookup ym s = Some (ym2, s2) -> exists v2, cfgV v -->* cfgV v2 /\ GOOD ym2 s2 v2.
Proof.
  intros HG H. unfold leap in H. cbv zeta in H. destruct (cutx _ s) as [xn|] eqn:E1; [|discriminate H]. destruct (topitem (stk s)) as [[it rest]|]; [|discriminate H].
  match type of H with (if ?X then _ else _) = _ => destruct X end; [eapply jump_ok; eassumption|]. destruct (settle _ (stk s) (te (hd s))) as [st|] eqn:E2; [|discriminate H].
  assert ((ym, St (hd s) st (kend s) (pend s) (cnt s)) = (ym2, s2)) as Q.
  { match type of H with (if ?X then _ else _) = _ => destruct X end; [injection H as <- <-; reflexivity|]. destruct (jump lookup ym _); [injection H as <- <-; reflexivity|discriminate H]. }
  injection Q as <- <-. exists v. split; [apply evstep_refl|]. destruct HG as [Y [its [x [K [Hcx [m [D [HL [HS0 [HK [HD [Hh Hp]]]]]]]]]]]].
  pose proof HD as [_ [_ [_ [D4 _]]]]. pose proof Hh as [B0 _].
  destruct (settle_ok Y 0 _ Hcx [] noh 1 0 (HH0 Y 0) _ _ D4 _ _ _ _ _ HS0 ltac:(lia) E2) as [its' [D' [S1 [EL ER]]]].
  exists Y, its', x, K. split; [exact Hcx|]. exists m, D'. cbn [stk kend Mach.hd pend]. destruct HL as [L1 [L2 L3]]. split; [split; [exact L1|split; [apply ER, L2|exact L3]]|].
  split; [exact S1|]. split; [exact HK|]. split; [exact HD|]. split; [rewrite EL; exact Hh|exact Hp].
Qed.
End Look.

Local Notation start := Individual62.Enumerate.Permute.Flip.Compute.TM.c0.
Definition REACH (ys : cn * mst) : Prop := exists v, start -->* cfgV v /\ GOOD (fst ys) (snd ys) v.
Theorem check_ok fuel : check fuel = true -> halts tm start.
Proof.
  intros H. pose proof (N_iter_until_spec (f := tick2 (tget tab)) (x := init) (T := fuel) REACH (fun b => b = true -> halts tm start)) as G. unfold check in H.
  destruct (N_iter_until (tick2 (tget tab)) init fuel) as [|b]; [discriminate H|]. apply G; [| |exact H]; clear G H.
  - intros [ym s] [v [S0 HG]]. cbn [fst snd] in HG. unfold tick2. destruct (leap (tget tab) ym s) as [[ym2 s2]|] eqn:E.
    + destruct (leap_ok _ tab_ok _ _ _ _ _ HG E) as [v2 [S1 G2]]. exists v2. split; [eapply evstep_trans; eassumption|exact G2].
    + destruct HG as [Y [its [x [K [Hcx HI]]]]]. pose proof (tick_ok Y 0 _ Hcx [] noh 1 0 (HH0 Y 0) ltac:(lia) _ tab_ok _ _ _ _ _ HI) as T1. change (Cx ym i0) with (Cx ym i0) in T1.
      destruct (tick (Cx ym i0) (tget tab) s) as [s1|[|]]; cbn [RES] in T1; [|intros _; eapply halts_evstep; eassumption|discriminate].
      destruct T1 as [v1 [its1 [x1 [K1 [S1 I1]]]]]. exists v1. split; [eapply evstep_trans; eassumption|]. exists Y, its1, x1, K1. split; [exact Hcx|exact I1].
  - unfold init. destruct (mkhead false [10%nat] zero) as [h|] eqn:E; [|discriminate]. destruct (mkhead_ok 0 0 _ _ _ _ _ E (zero_spec 0 0)) as [m [M1 [M2 _]]].
    exists (mkV false [10%nat] [] 3 true). split; [exact Tape.init14|]. exists 0, (@nil sit), 0, 7. split; [eapply ytop_ok; [apply c0_spec|lia|change (sz i0) with 0; lia]|].
    exists m, (@None Z). cbn [fst snd stk kend Mach.hd pend]. split; [split; [split; [repeat constructor|discriminate]|split; [exact I|reflexivity]]|]. split; [split; reflexivity|]. split; [apply (of_int_spec 0 0)|]. split; [exact M1|]. split; [exact M2|reflexivity].
Qed.
End Main.

Import Individual62 NArith.

Lemma run : Mach.check 14000000%N = true.
Proof. native_check_eq. Qed.

Theorem halt : halts tm c0.
Proof. exact (Main.check_ok _ run). Qed.
