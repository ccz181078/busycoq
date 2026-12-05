From BusyCoq Require Import Individual62.
Require Import Lia List.
Import ListNotations.
Require Import String.

(** * Two machines that run the same run, one with every block of 1s doubled

    tmX = 1RB0RB_1RC0LE_1LD1LA_---0LC_1RF1LE_1RA0RA
    tmY = 1RB1LA_1LA0RC_1RD1RC_1LE0RC_---0LF_1LE0LA

    Both are BB(6) holdouts.  At every right turn, the tape of tmX is the tape of
    tmY with every block of 1s twice as long.  Between turns the two runs do not
    stay in step (tmX makes many short trips that tmY does not), so there is no
    local simulation between them.  Instead, both round trips are given as one
    map [nxt] on frames made of lists of block lengths:

    - [rd l], a right record.  tmY: [0^inf 1^bk 0 ... 0 1^b1 0 1 D> 0^inf]; tmX
      the same with every block doubled and the end [0 1 1 A> 0^inf].  The list
      [l = [b1; ...; bk]] lists the blocks nearest the head first.
    - [hv l a m q ys], a block being halved.  tmY:
      [L 0 1^a A> 0 1^m 0 0 1^(q+1) 0 Rys]; tmX:
      [L' 0 1^(2a) E> 0 1^(2m+6) 0 0 1^(2q+1) 0 R'ys], where [L] holds the
      blocks [l] and [Rys] the blocks [ys] followed by a single 1.

    From a record, skip the trailing blocks of one 1 ([lead1]); the next block,
    of [b+2] ones, is halved.  Each round moves one 1 to the block on the left
    and one past the gap.  If nothing is left the head sweeps right to the next
    record; if one 1 is left it joins the block after the gap and the block on
    the left is halved next.  [nxt] is undefined, and the machines halt, when
    the head runs off the left end: at a record whose blocks are all 1, or when
    the last round leaves one 1 and there is no block on the left.

    The step rules of both machines are proved for every value of their
    parameters by [execute_with_shift_rule]; the sweeps over lists of blocks
    are proved by induction ([sweepY], [sweepX]).  [halts_iff] from [TM.v] then
    gives, for each machine, halting from blank tape iff the iterates of [nxt]
    from [rd [3;1]] get stuck ([haltsX_iff], [haltsY_iff]).  [eqv] is the whole
    result: tmX halts from blank tape iff tmY does.  It decides neither machine.

    A Lean proof of the same statement, and a Python version of the map, are in
    holdouts/F10-doubling of
    https://github.com/fractal-geometry-explorer/busy-beaver-explorer. *)

Module Doubling.

Open Scope string.
Definition tmX := Eval compute in (TM_from_str "1RB0RB_1RC0LE_1LD1LA_---0LC_1RF1LE_1RA0RA").
Definition tmY := Eval compute in (TM_from_str "1RB1LA_1LA0RC_1RD1RC_1LE0RC_---0LF_1LE0LA").
Close Scope string.
Open Scope list.
Notation "c -X->+ c'" := (c -[ tmX ]->+ c') (at level 40).
Notation "c -X->* c'" := (c -[ tmX ]->* c') (at level 40).
Notation "c -Y->+ c'" := (c -[ tmY ]->+ c') (at level 40).
Notation "c -Y->* c'" := (c -[ tmY ]->* c') (at level 40).

(** * Step rules of tmY

    Left of the head, [l <* w] adds the word [w] next to the head; [<[...]]
    writes it in tape order. *)

Lemma y_round_z a l r:
  l <* [0] <* [1]^^a {{A}}> [0;1;1;0;0] *> r -Y->+
  l <* [0] <* [1]^^a <* [1] {{A}}> [0;0;0;1] *> r.
Proof. execute_with_shift_rule. Qed.

Lemma y_round_s a m l r:
  l <* [0] <* [1]^^a {{A}}> [0;1;1;1] *> [1]^^m *> [0;0] *> r -Y->+
  l <* [0] <* [1]^^a <* [1] {{A}}> [0;1] *> [1]^^m *> [0;0;1] *> r.
Proof. execute_with_shift_rule. Qed.

Lemma y_even a l r:
  l <* [0] <* [1]^^a {{A}}> [0;0;0] *> r -Y->+
  l <* <[1;0] {{C}}> [1] *> [1]^^a *> [0] *> r.
Proof. execute_with_shift_rule. Qed.

Lemma y_odd_z l r:
  l <* <[0;1] {{A}}> [0;1;0;0] *> r -Y->+ l {{A}}> [0;0;0;1;0;1] *> r.
Proof. execute_with_shift_rule. Qed.

Lemma y_odd_s a l r:
  l <* [0] <* [1]^^a <* [1;1] {{A}}> [0;1;0;0] *> r -Y->+
  l {{A}}> [0;1] *> [1]^^a *> [0;0;1;0;1] *> r.
Proof. execute_with_shift_rule. Qed.

Lemma y_odd_end r:
  const 0 {{A}}> [0;1;0;0] *> r -Y->* const 0 {{E}}> [0;1;0;1;0;1] *> r.
Proof. execute_with_shift_rule. Qed.

Lemma y_sweep1 n l r:
  l {{C}}> [1]^^n *> [0;1] *> r -Y->+ l <* [1]^^n <* <[1;0] {{C}}> r.
Proof. execute_with_shift_rule. Qed.

Lemma y_sweep_end l:
  l {{C}}> const 0 -Y->+ l <* [1] {{D}}> const 0.
Proof. execute_with_shift_rule. Qed.

Lemma y_enter_z t l:
  l <* <[0;1;1] <* (<[0;1])^^t <* <[0;1] {{D}}> const 0 -Y->+
  l {{A}}> [0;0;0;1;0] *> [1;0]^^t *> [1] *> const 0.
Proof. execute_with_shift_rule. Qed.

Lemma y_enter_s b t l:
  l <* [0] <* [1]^^b <* [1;1;1] <* (<[0;1])^^t <* <[0;1] {{D}}> const 0 -Y->+
  l {{A}}> [0;1] *> [1]^^b *> [0;0;1;0] *> [1;0]^^t *> [1] *> const 0.
Proof. execute_with_shift_rule. Qed.

Lemma y_enter_end t:
  const 0 <* (<[0;1])^^t <* <[0;1] {{D}}> const 0 -Y->*
  const 0 {{E}}> [0;1;0] *> [1;0]^^t *> [1] *> const 0.
Proof. execute_with_shift_rule. Qed.

(** * Step rules of tmX *)

Lemma x_round a m l r:
  l <* [0] <* [1;1]^^a {{E}}> [0;1;1;1;1;1;1;1;1;1;1] *> [1;1]^^m *> [0;0] *> r -X->+
  l <* [0] <* [1;1]^^a <* [1;1] {{E}}> [0;1;1;1;1;1;1] *> [1;1]^^m *> [0;0;1;1] *> r.
Proof. execute_with_shift_rule. Qed.

Lemma x_even a q l r:
  l <* [0] <* [1;1]^^a {{E}}> [0;1;1;1;1;1;1;0;0;1] *> [1;1]^^q *> [0] *> r -X->+
  l <* [1;1] <* [0] <* [1;1]^^a <* <[1;1;1;1;0] {{A}}> [1;1;1] *> [1;1]^^q *> [0] *> r.
Proof. execute_with_shift_rule. Qed.

Lemma x_odd a q l r:
  l <* [0] <* [1;1]^^a <* [1;1] {{E}}> [0;1;1;1;1;1;1;1;1;0;0;1] *> [1;1]^^q *> [0] *> r -X->+
  l {{E}}> [0;1;1;1;1;1;1] *> [1;1]^^a *> [0;0;1;0;1;1;1;1] *> [1;1]^^q *> [0] *> r.
Proof. execute_with_shift_rule. Qed.

Lemma x_odd_end q r:
  const 0 {{E}}> [0;1;1;1;1;1;1;1;1;0;0;1] *> [1;1]^^q *> [0] *> r -X->*
  const 0 <* [1] {{D}}> [0;1;0;1;1;0;1;1;0;1;1;1;1] *> [1;1]^^q *> [0] *> r.
Proof. execute_with_shift_rule. Qed.

Lemma x_sweep1 n l r:
  l {{A}}> [1] *> [1;1]^^n *> [0;1] *> r -X->+ l <* [1;1]^^n <* [0] {{A}}> [1;1] *> r.
Proof. execute_with_shift_rule. Qed.

Lemma x_sweep_end l:
  l {{A}}> [1;1] *> const 0 -X->+ l <* [1;1] {{A}}> const 0.
Proof. execute_with_shift_rule. Qed.

Lemma x_enter b t l:
  l <* [0] <* [1;1]^^b <* [1;1;1;1] <* (<[0;1;1])^^t <* <[0;1;1] {{A}}> const 0 -X->+
  l {{E}}> [0;1;1;1;1;1;1] *> [1;1]^^b *> [0;0;1;0] *> [1;1;0]^^t *> [1] *> const 0.
Proof. intros. execute_with_rotate. use_shift_rule'. execute_with_shift_rule'. Qed.

Lemma x_enter_end t:
  const 0 <* (<[0;1;1])^^t <* <[0;1;1] {{A}}> const 0 -X->*
  const 0 <* [1] {{D}}> [0;1;0;1] *> [1;0;1]^^t *> [1;0;1] *> const 0.
Proof. execute_with_shift_rule. Qed.

(** * The frame map *)

Open Scope nat.

Inductive Fr :=
| rd (l : list nat)
| hv (l : list nat) (a m q : nat) (ys : list nat).

Fixpoint lead1 (l : list nat) : nat * list nat :=
  match l with
  | 1 :: l' => (S (fst (lead1 l')), snd (lead1 l'))
  | _ => (0, l)
  end.

Definition bump (l : list nat) : list nat :=
  match l with
  | [] => [1]
  | b :: l' => S b :: l'
  end.

Definition nxt (f : Fr) : option Fr :=
  match f with
  | rd l =>
    match snd (lead1 l) with
    | S (S b) :: l' => Some (hv (tl l') (hd 0 l') b 0 (repeat 1 (fst (lead1 l))))
    | _ => None
    end
  | hv l a m q ys =>
    match m with
    | 0 => Some (rd (rev ys ++ S q :: S (S a) :: bump l))
    | 1 =>
      match a with
      | 0 => None
      | S a' => Some (hv (tl l) (hd 0 l) a' 0 (S (S q) :: ys))
      end
    | S (S m') => Some (hv l (S a) m' (S q) ys)
    end
  end.

Definition Pos (l : list nat) : Prop := forall x, In x l -> 1 <= x.

Definition Good (f : Fr) : Prop :=
  match f with
  | rd l => Pos l
  | hv l a _ _ ys => Pos l /\ Pos ys /\ (1 <= a \/ l = [])
  end.

Lemma lead1_spec l : repeat 1 (fst (lead1 l)) ++ snd (lead1 l) = l.
Proof.
  induction l as [|x l IH]; [reflexivity|].
  destruct x as [|[|x]]; try reflexivity.
  cbn. rewrite IH. reflexivity.
Qed.

Lemma lead1_rest l l' : snd (lead1 l) <> 1 :: l'.
Proof.
  induction l as [|x l IH]; [discriminate|].
  destruct x as [|[|x]]; cbn; try discriminate; auto.
Qed.

Lemma next_rec l f : nxt (rd l) = Some f ->
  exists t b l', l = repeat 1 t ++ S (S b) :: l' /\
    f = hv (tl l') (hd 0 l') b 0 (repeat 1 t).
Proof.
  intros H. cbn in H. pose proof (lead1_spec l) as Hs.
  destruct (lead1 l) as [t r]. cbn in *.
  destruct r as [|[|[|b]] l']; try discriminate.
  inversion H. subst. eauto.
Qed.

Lemma next_rec_none l : Pos l -> nxt (rd l) = None -> exists t, l = repeat 1 t.
Proof.
  intros G H. cbn in H. pose proof (lead1_spec l) as Hs. pose proof (lead1_rest l) as Hr.
  destruct (lead1 l) as [t r]. cbn in *.
  destruct r as [|[|[|b]] l']; try discriminate.
  - exists t. rewrite <- Hs, app_nil_r. reflexivity.
  - exfalso. assert (1 <= 0); [|lia]. apply G. rewrite <- Hs. apply in_or_app. right. left. reflexivity.
  - exfalso. eapply Hr. reflexivity.
Qed.

Lemma pos_app A B : Pos (A ++ B) <-> Pos A /\ Pos B.
Proof.
  unfold Pos. split.
  - intros H. split; intros x Hx; apply H, in_or_app; auto.
  - intros [H1 H2] x Hx. apply in_app_or in Hx. destruct Hx; auto.
Qed.

Lemma pos_cons x A : Pos (x :: A) <-> 1 <= x /\ Pos A.
Proof.
  unfold Pos. split.
  - intros H. split; [apply H; left; reflexivity | intros y Hy; apply H; right; exact Hy].
  - intros [H1 H2] y [Hy|Hy]; [subst; exact H1 | auto].
Qed.

Lemma pos_nil : Pos [].
Proof. intros x []. Qed.

Lemma pos_repeat t : Pos (repeat 1 t).
Proof. intros x Hx. apply repeat_spec in Hx. lia. Qed.

Lemma pos_rev A : Pos A -> Pos (rev A).
Proof. intros H x Hx. apply H, in_rev, Hx. Qed.

Lemma pos_tl A : Pos A -> Pos (tl A).
Proof. destruct A; [auto | intros H; apply pos_cons in H; tauto]. Qed.

Lemma pos_bump A : Pos A -> Pos (bump A).
Proof.
  destruct A as [|a A]; intros H; cbn.
  - apply pos_cons. split; [lia | apply pos_nil].
  - apply pos_cons in H. apply pos_cons. split; [lia | tauto].
Qed.

Lemma hd_good A : Pos A -> 1 <= hd 0 A \/ tl A = [].
Proof. destruct A; [auto | intros H; apply pos_cons in H; left; cbn; tauto]. Qed.

Lemma good_next f f' : Good f -> nxt f = Some f' -> Good f'.
Proof.
  destruct f as [l | l a m q ys].
  - intros G H. apply next_rec in H. destruct H as [t [b [l' [E1 E2]]]]. subst.
    cbn in G. apply pos_app in G. destruct G as [_ G]. apply pos_cons in G. destruct G as [_ G].
    cbn. split; [apply pos_tl; exact G | split; [apply pos_repeat | apply hd_good; exact G]].
  - intros G H. cbn in G. destruct G as [G1 [G2 G3]].
    destruct m as [|[|m]].
    + cbn in H. inversion H. subst. cbn.
      apply pos_app. split; [apply pos_rev; exact G2|].
      apply pos_cons. split; [lia|]. apply pos_cons. split; [lia|]. apply pos_bump. exact G1.
    + destruct a as [|a]; cbn in H; [discriminate|]. inversion H. subst. cbn.
      split; [apply pos_tl; exact G1|]. split; [apply pos_cons; split; [lia | exact G2]|].
      apply hd_good. exact G1.
    + cbn in H. inversion H. subst. unfold Good. split; [exact G1|]. split; [exact G2|]. lia.
Qed.

(** * Tapes made of blocks *)

Open Scope sym.

(** [lcat w bs T]: the blocks [w^^b] for [b] in [bs], nearest first, each followed (away from the head) by a 0,
    then [T]. *)
Fixpoint lcat (w : list Sym) (bs : list nat) (T : side) : side :=
  match bs with
  | [] => T
  | b :: bs' => w^^b *> 0 >> lcat w bs' T
  end.

Definition lb w l := lcat w l (const 0).
Definition rb w ys := lcat w ys (1 >> const 0).

Lemma lcat_app w A B T : lcat w (A ++ B) T = lcat w A (lcat w B T).
Proof. induction A as [|a A IH]; [reflexivity | cbn; rewrite IH; reflexivity]. Qed.

Lemma lb_head w l : lb w l = w^^(hd 0%nat l) *> 0 >> lb w (tl l).
Proof. destruct l; [apply const_unfold | reflexivity]. Qed.

Lemma lb_bump1 l : lb [1] (bump l) = 1 >> lb [1] l.
Proof.
  destruct l; [|reflexivity].
  unfold lb. cbn. f_equal. symmetry. apply const_unfold.
Qed.

Lemma lb_bump2 l : lb [1;1] (bump l) = 1 >> 1 >> lb [1;1] l.
Proof.
  destruct l; [|reflexivity].
  unfold lb. cbn. f_equal. f_equal. symmetry. apply const_unfold.
Qed.

Lemma ones1 t T : lcat [1] (repeat 1%nat t) T = [1;0]^^t *> T.
Proof. induction t as [|t IH]; [reflexivity | cbn; rewrite IH; reflexivity]. Qed.

Lemma ones2 t T : lcat [1;1] (repeat 1%nat t) T = [1;1;0]^^t *> T.
Proof. induction t as [|t IH]; [reflexivity | cbn; rewrite IH; reflexivity]. Qed.

Lemma lpow_cons1 n T : [1] *> [1]^^n *> T = [1]^^n *> [1] *> T.
Proof. induction n as [|n IH]; [reflexivity | cbn in *; rewrite IH; reflexivity]. Qed.

Lemma lpow_cons2 n T : [1;1] *> [1;1]^^n *> T = [1;1]^^n *> [1;1] *> T.
Proof. induction n as [|n IH]; [reflexivity | cbn in *; rewrite IH; reflexivity]. Qed.

(** * Frames of tmY *)

Definition cY (f : Fr) : Q * tape :=
  match f with
  | rd l => 1 >> 0 >> lb [1] l {{D}}> const 0
  | hv l a m q ys => [1]^^a *> 0 >> lb [1] l {{A}}>
      0 >> [1]^^m *> 0 >> 0 >> [1]^^(S q) *> 0 >> rb [1] ys
  end.

Lemma sweepY ys n L : Pos ys ->
  L {{C}}> [1]^^n *> 0 >> rb [1] ys -Y->+
  1 >> 0 >> lcat [1] (rev ys) ([1]^^(S n) *> L) {{D}}> const 0.
Proof.
  revert n L. induction ys as [|y ys IH]; intros n L G.
  - eapply progress_trans; [apply (y_sweep1 n L (const 0))|].
    apply (y_sweep_end (0 >> 1 >> [1]^^n *> L)).
  - apply pos_cons in G. destruct G as [G1 G2]. destruct y as [|y]; [lia|].
    eapply progress_trans; [apply (y_sweep1 n L ([1]^^y *> 0 >> rb [1] ys))|].
    cbn [rev]. rewrite lcat_app. cbn [lcat].
    apply IH. exact G2.
Qed.

Lemma lb_ones1 t x l : lb [1] (repeat 1%nat t ++ x :: l) = [1;0]^^t *> [1]^^x *> 0 >> lb [1] l.
Proof. unfold lb. rewrite lcat_app, ones1. reflexivity. Qed.

Lemma lb_ones2 t x l : lb [1;1] (repeat 1%nat t ++ x :: l) = [1;1;0]^^t *> [1;1]^^x *> 0 >> lb [1;1] l.
Proof. unfold lb. rewrite lcat_app, ones2. reflexivity. Qed.

Lemma lb_sweep w ys x y l : lb w (rev ys ++ x :: y :: l) = lcat w (rev (x :: ys)) (w^^y *> 0 >> lb w l).
Proof. unfold lb. cbn [rev]. rewrite !lcat_app. reflexivity. Qed.

Lemma soundY f f' : Good f -> nxt f = Some f' -> cY f -Y->+ cY f'.
Proof.
  destruct f as [l | l a m q ys]; intros G H.
  - apply next_rec in H. destruct H as [t [b [l' [E1 E2]]]]. subst.
    cbn [cY]. rewrite lb_ones1, <- lb_head. unfold rb. rewrite ones1.
    destruct b as [|b]; [apply y_enter_z | apply y_enter_s].
  - cbn in G. destruct G as [G1 [G2 G3]].
    destruct m as [|[|m]].
    + cbn in H. inversion H. subst. cbn [cY].
      rewrite lb_sweep, lb_bump1.
      eapply progress_trans; [apply (y_even a (lb [1] l)) |].
      apply (sweepY (S q :: ys) (S a) (0 >> 1 >> lb [1] l)).
      apply pos_cons. split; [lia | exact G2].
    + destruct a as [|a]; cbn in H; [discriminate|]. inversion H. subst. cbn [cY].
      rewrite <- lb_head.
      destruct a as [|a]; [apply y_odd_z | apply y_odd_s].
    + cbn in H. inversion H. subst. cbn [cY].
      destruct m as [|m]; [apply y_round_z | apply y_round_s].
Qed.

Lemma stopY f : Good f -> nxt f = None -> halts tmY (cY f).
Proof.
  destruct f as [l | l a m q ys]; intros G H.
  - apply next_rec_none in H; [|exact G]. destruct H as [t E]. subst.
    cbn [cY]. unfold lb. rewrite ones1.
    eapply halts_evstep; [| apply y_enter_end].
    apply halted_halts. reflexivity.
  - cbn in G. destruct G as [G1 [G2 G3]].
    destruct m as [|[|m]]; [discriminate | | discriminate].
    destruct a as [|a]; [|discriminate].
    destruct G3 as [G3|G3]; [lia|]. subst. cbn [cY]. unfold lb. cbn [lcat lpow Str_app].
    rewrite <- const_unfold.
    eapply halts_evstep; [| apply y_odd_end].
    apply halted_halts. reflexivity.
Qed.

(** * Frames of tmX *)

Definition cX (f : Fr) : Q * tape :=
  match f with
  | rd l => 1 >> 1 >> 0 >> lb [1;1] l {{A}}> const 0
  | hv l a m q ys => [1;1]^^a *> 0 >> lb [1;1] l {{E}}>
      0 >> [1;1]^^(S (S (S m))) *> 0 >> 0 >> 1 >> [1;1]^^q *> 0 >> rb [1;1] ys
  end.

Lemma sweepX ys n L : Pos ys ->
  L {{A}}> 1 >> [1;1]^^n *> 0 >> rb [1;1] ys -X->+
  1 >> 1 >> 0 >> lcat [1;1] (rev ys) ([1;1]^^n *> L) {{A}}> const 0.
Proof.
  revert n L. induction ys as [|y ys IH]; intros n L G.
  - eapply progress_trans; [apply (x_sweep1 n L (const 0))|].
    apply (x_sweep_end (0 >> [1;1]^^n *> L)).
  - apply pos_cons in G. destruct G as [G1 G2]. destruct y as [|y]; [lia|].
    eapply progress_trans; [apply (x_sweep1 n L (1 >> [1;1]^^y *> 0 >> rb [1;1] ys))|].
    cbn [rev]. rewrite lcat_app. cbn [lcat].
    apply (IH (S y) (0 >> [1;1]^^n *> L)). exact G2.
Qed.

Lemma soundX f f' : Good f -> nxt f = Some f' -> cX f -X->+ cX f'.
Proof.
  destruct f as [l | l a m q ys]; intros G H.
  - apply next_rec in H. destruct H as [t [b [l' [E1 E2]]]]. subst.
    cbn [cX]. rewrite lb_ones2, <- lb_head. unfold rb. rewrite ones2.
    apply x_enter.
  - cbn in G. destruct G as [G1 [G2 G3]].
    destruct m as [|[|m]].
    + cbn in H. inversion H. subst. cbn [cX].
      rewrite lb_sweep, lb_bump2.
      eapply progress_trans; [apply (x_even a q (lb [1;1] l)) |].
      cbn [rev]. rewrite lcat_app. cbn [lcat].
      apply (sweepX ys (S q) (0 >> [1;1]^^(S (S a)) *> 0 >> 1 >> 1 >> lb [1;1] l)).
      exact G2.
    + destruct a as [|a]; cbn in H; [discriminate|]. inversion H. subst. cbn [cX].
      rewrite <- lb_head.
      apply x_odd.
    + cbn in H. inversion H. subst. cbn [cX].
      apply x_round.
Qed.

Lemma stopX f : Good f -> nxt f = None -> halts tmX (cX f).
Proof.
  destruct f as [l | l a m q ys]; intros G H.
  - apply next_rec_none in H; [|exact G]. destruct H as [t E]. subst.
    cbn [cX]. unfold lb. rewrite ones2.
    eapply halts_evstep; [| apply x_enter_end].
    apply halted_halts. reflexivity.
  - cbn in G. destruct G as [G1 [G2 G3]].
    destruct m as [|[|m]]; [discriminate | | discriminate].
    destruct a as [|a]; [|discriminate].
    destruct G3 as [G3|G3]; [lia|]. subst. cbn [cX]. unfold lb. cbn [lcat lpow Str_app].
    rewrite <- const_unfold.
    eapply halts_evstep; [| apply x_odd_end].
    apply halted_halts. reflexivity.
Qed.

(** * From blank tape *)

Lemma startY : c0 -Y->* cY (rd [3;1]%nat).
Proof. unfold cY, lb. cbn. execute. Qed.

Lemma startX : c0 -X->* cX (rd [3;1]%nat).
Proof. unfold cX, lb. cbn. execute. Qed.

Lemma good0 : Good (rd [3;1]%nat).
Proof. cbn. apply pos_cons. split; [lia|]. apply pos_cons. split; [lia | apply pos_nil]. Qed.

Lemma step_ok (tm : TM) (C : Fr -> Q * tape) :
  (forall f f', Good f -> nxt f = Some f' -> C f -[ tm ]->+ C f') ->
  (forall f, Good f -> nxt f = None -> halts tm (C f)) ->
  forall f, Good f ->
  match nxt f with
  | Some f' => C f -[ tm ]->+ C f' /\ Good f'
  | None => halts tm (C f)
  end.
Proof.
  intros Hs Hh f G. destruct (nxt f) as [f'|] eqn:E.
  - split; [apply Hs; assumption | eapply good_next; eassumption].
  - apply Hh; assumption.
Qed.

(** tmY halts from blank tape iff the map, iterated from [rd [3;1]], gets stuck. *)
Theorem haltsY_iff : halts tmY c0 <-> iter_halts nxt (rd [3;1]%nat).
Proof.
  rewrite (halts_evstep_iff _ _ _ startY).
  apply (halts_iff tmY Fr (rd [3;1]%nat) nxt cY Good).
  - apply step_ok; [apply soundY | apply stopY].
  - apply good0.
Qed.

(** tmX halts from blank tape iff the map, iterated from [rd [3;1]], gets stuck. *)
Theorem haltsX_iff : halts tmX c0 <-> iter_halts nxt (rd [3;1]%nat).
Proof.
  rewrite (halts_evstep_iff _ _ _ startX).
  apply (halts_iff tmX Fr (rd [3;1]%nat) nxt cX Good).
  - apply step_ok; [apply soundX | apply stopX].
  - apply good0.
Qed.

(** The doubled pair halts together. *)
Theorem eqv : halts tmX c0 <-> halts tmY c0.
Proof. rewrite haltsX_iff, haltsY_iff. reflexivity. Qed.

End Doubling.

Print Assumptions Doubling.eqv.
