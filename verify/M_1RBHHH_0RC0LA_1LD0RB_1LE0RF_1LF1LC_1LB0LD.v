(** Non-halting proof for BB(6) holdout 1RB---_0RC0LA_1LD0RB_1LE0RF_1LF1LC_1LB0LD
    (and shared core for its mirrored/permuted siblings
     1RB0LE_1RC0LD_1RD1RA_1RE0RB_0LA0RF_1LE--- and
     1RB0LC_1RC1RE_1RD0RA_0LE0RF_1RA0LD_1LD---).

    Translated from the zero-Mathlib Lean 4 formalization at
    https://github.com/sennemmi/bb6-three-lean-proofs
    with the classical case split in [resolve] replaced by a constructive
    [splitB] decision, so [Print Assumptions] is completely closed. *)

From Coq Require Import String Bool List Lists.Streams PeanoNat Compare_dec Lia Wf_nat.
From BusyCoq Require Import Individual62.
Import ListNotations.

Set Default Goal Selector "!".

Definition tm : TM :=
  Eval compute in (TM_from_str "1RB---_0RC0LA_1LD0RB_1LE0RF_1LF1LC_1LB0LD"%string).
Arguments tm _ : simpl never.

Module SOBC.

Open Scope nat_scope.

Definition W := list bool.

Inductive Ctrl : Type :=
  | cq | cd | ce | cf.

Record Form : Type := mkForm {
  fleft  : W;
  fctrl  : Ctrl;
  fright : W
}.

Definition pre (l : W) (x : Form) : Form :=
  mkForm (l ++ fleft x) (fctrl x) (fright x).

Infix "◁" := pre (at level 60, right associativity).

Definition fQ (w : W) : Form := mkForm [] cq w.
Definition fD (w : W) : Form := mkForm [] cd w.
Definition fE (w : W) : Form := mkForm [] ce w.
Definition fF (w : W) : Form := mkForm [] cf w.

Definition wU : W := [true; false].
Definition wJ : W := [true; true; false].
Definition wL (b : bool) : W := [true; false; b; false].
Definition wP (b : bool) : W := [true; false; b; false; true; false].

Definition fA (w : W) : Form := wU ◁ fF (false :: w).
Definition fC (w : W) : Form := [true] ◁ fE w.

(* ------------------------------------------------------------------ *)
(* Tape encoding and machine semantics                                 *)
(* ------------------------------------------------------------------ *)

Definition symOf (b : bool) : Sym := if b then S1 else S0.

Fixpoint push_left (l : side) (w : W) : side :=
  match w with
  | [] => l
  | b :: w' => push_left (l << symOf b) w'
  end.

Lemma push_left_app : forall l u v,
  push_left l (u ++ v) = push_left (push_left l u) v.
Proof.
  intros l u. revert l.
  induction u as [| a u IH]; intros l v.
  - reflexivity.
  - simpl. apply IH.
Qed.

Fixpoint tail_stream (w : W) : side :=
  match w with
  | [] => (1 >> 0inf)%sym
  | b :: w' => (symOf b >> 1 >> 1 >> tail_stream w')%sym
  end.

Definition locate (mode : Ctrl) (l r : side) : Q * tape :=
  match mode with
  | cq => (l {{C}}> r)%sym
  | cd => (l <{{D}} r)%sym
  | ce => (l <{{E}} (1 >> r))%sym
  | cf => (l <{{F}} (1 >> 1 >> r))%sym
  end.

Definition renderOver (l : side) (x : Form) : Q * tape :=
  locate (fctrl x) (push_left l (fleft x)) (tail_stream (fright x)).

Definition render (x : Form) : Q * tape :=
  renderOver (0inf)%sym x.

Lemma render_pre : forall l x,
  render (l ◁ x) = renderOver (push_left (0inf)%sym l) x.
Proof.
  intros l [lx c rx].
  unfold render, renderOver, pre. simpl.
  rewrite push_left_app. reflexivity.
Qed.

Definition Rel (x y : Form) : Prop :=
  render x -[ tm ]->+ render y.

Definition Local (x y : Form) : Prop :=
  forall l : W, Rel (l ◁ x) (l ◁ y).

Lemma rel_trans : forall x y z, Rel x y -> Rel y z -> Rel x z.
Proof.
  intros x y z Hxy Hyz.
  eapply progress_trans; eauto.
Qed.

Lemma noPre : forall x, [] ◁ x = x.
Proof.
  intros [l c r]. reflexivity.
Qed.

Lemma joint : forall l u x, (l ++ u) ◁ x = l ◁ u ◁ x.
Proof.
  intros l u [lx c rx]. unfold pre. simpl.
  rewrite app_assoc. reflexivity.
Qed.

Lemma Local_tr : forall x y z, Local x y -> Local y z -> Local x z.
Proof.
  intros x y z H1 H2 l. exact (rel_trans _ _ _ (H1 l) (H2 l)).
Qed.

Lemma Local_prepend : forall x y u, Local x y -> Local (u ◁ x) (u ◁ y).
Proof.
  intros x y u H l.
  rewrite <- joint, <- joint. apply H.
Qed.

Lemma Local_blank : forall x y, Local x y -> Rel x y.
Proof.
  intros x y H. specialize (H []). rewrite !noPre in H. exact H.
Qed.

Lemma local_over : forall x y,
  (forall l : side, renderOver l x -[ tm ]->+ renderOver l y) ->
  Local x y.
Proof.
  intros x y H l. unfold Rel.
  rewrite !render_pre. apply H.
Qed.

(* ------------------------------------------------------------------ *)
(* 22 Kernel micro-rules proved directly on [tm]                       *)
(* ------------------------------------------------------------------ *)

Local Ltac solve_kernel :=
  apply local_over; intro l;
  unfold renderOver, locate, fQ, fD, fE, fF, fA, fC, pre, wU, wJ, wL, wP, symOf;
  simpl; start_progress.

Lemma law_q0 : forall w, Local (fQ (false :: w)) (fD (true :: w)).
Proof. intro w. solve_kernel. Qed.

Lemma law_q1b : forall b w, Local (fQ (true :: b :: w)) (wP b ◁ fQ w).
Proof. intros [|] w; solve_kernel. Qed.

Lemma law_q1 : Local (fQ [true]) (fE [false]).
Proof. solve_kernel. Qed.

Lemma law_pd : forall b w, w <> [] -> Local (wP b ◁ fD w) (fD (false :: negb b :: w)).
Proof. intros [|] w _; solve_kernel. Qed.

Lemma law_ud : forall w, w <> [] -> Local (wU ◁ fD w) (fC w).
Proof. intros w _. solve_kernel. Qed.

Lemma law_jd : forall w, w <> [] -> Local (wJ ◁ fD w) (fQ (true :: w)).
Proof. intros w _. solve_kernel. Qed.

Lemma law_pc : forall b w, Local (wP b ◁ fC (false :: w)) (fC (false :: negb b :: negb b :: w)).
Proof. intros [|] w; solve_kernel. Qed.

Lemma law_pc1 : forall w, Local (wP true ◁ fC w) (fC (false :: false :: w)).
Proof. intro w. solve_kernel. Qed.

Lemma law_pc0 : forall w, Local (wP false ◁ fC w) (wU ◁ fQ (true :: false :: w)).
Proof. intro w. solve_kernel. Qed.

Lemma law_pe0 : forall w, Local (wP false ◁ fE w) (fA w).
Proof. intro w. solve_kernel. Qed.

Lemma law_pe1 : forall w, Local (wP true ◁ fE w) (fE (false :: false :: w)).
Proof. intro w. solve_kernel. Qed.

Lemma law_pa : forall b w, Local (wP b ◁ fA w) (wL b ◁ wJ ◁ fQ (true :: false :: w)).
Proof. intros [|] w; solve_kernel. Qed.

Lemma law_lc : forall b w, Local (wL b ◁ fC w) (fD (false :: negb b :: w)).
Proof. intros [|] w; solve_kernel. Qed.

Lemma law_ld0 : forall w, Local (wL false ◁ fD (false :: w)) (fA w).
Proof. intro w. solve_kernel. Qed.

Lemma law_ld1 : forall w, Local (wL true ◁ fD (false :: w)) (fE (false :: false :: w)).
Proof. intro w. solve_kernel. Qed.

Lemma law_la1 : forall w, Local (wL true ◁ fA w) (wU ◁ wJ ◁ fQ (true :: false :: w)).
Proof. intro w. solve_kernel. Qed.

Lemma law_la0 : forall w, Local (wL false ◁ fA w) ([true; false; false; true; false] ◁ fQ (true :: false :: w)).
Proof. intro w. solve_kernel. Qed.

Lemma law_ldu : forall w, w <> [] -> Local ([true; false; false; true; false] ◁ fD w) (fC (true :: w)).
Proof. intros w _. solve_kernel. Qed.

Lemma law_pq10 : forall b, Local (wP b ◁ fQ [true; false]) (fD [false; negb b; false; false; false]).
Proof. intros [|]; solve_kernel. Qed.

Lemma law_pq11 : forall b, Local (wP b ◁ fQ [true; true]) (fD [false; negb b; false; false; false; false]).
Proof. intros [|]; solve_kernel. Qed.

Lemma law_db : forall w, w <> [] -> Rel (fD w) (fQ (true :: w)).
Proof.
  intros w _.
  unfold Rel, render, renderOver, locate, fD, fQ, symOf; simpl.
  start_progress.
Qed.

Lemma law_cb : forall w, Rel (fC w) (fQ (false :: w)).
Proof.
  intro w.
  unfold Rel, render, renderOver, locate, fC, fE, fQ, pre, symOf; simpl.
  start_progress.
Qed.

Lemma law_ab : forall w, Rel (fA w) (wU ◁ fQ (true :: false :: w)).
Proof.
  intro w.
  unfold Rel, render, renderOver, locate, fA, fF, fQ, pre, wU, symOf; simpl.
  start_progress.
Qed.

(* ------------------------------------------------------------------ *)
(* Word utilities (Util.lean)                                          *)
(* ------------------------------------------------------------------ *)

Fixpoint us (n : nat) (w : W) : W :=
  match n with
  | 0 => w
  | S k => true :: false :: us k w
  end.

Fixpoint ds (n : nat) (w : W) : W :=
  match n with
  | 0 => w
  | S k => false :: true :: ds k w
  end.

Definition zeros (n : nat) (w : W) : W := repeat false n ++ w.
Definition ones  (n : nat) (w : W) : W := repeat true n ++ w.

Lemma z0 : forall w, zeros 0 w = w.
Proof. reflexivity. Qed.

Lemma zs : forall n w, zeros (S n) w = false :: zeros n w.
Proof. reflexivity. Qed.

Lemma zlen : forall n w, length (zeros n w) = n + length w.
Proof. intros n w. unfold zeros. rewrite app_length, repeat_length. reflexivity. Qed.

Lemma zeros_add : forall n m w, zeros (n + m) w = zeros n (zeros m w).
Proof.
  induction n as [| k IH]; intros m w.
  - reflexivity.
  - change (zeros (S k + m) w) with (false :: zeros (k + m) w).
    rewrite IH. reflexivity.
Qed.

Lemma zeros_app : forall r b v, zeros r b ++ v = zeros r (b ++ v).
Proof. intros r b v. unfold zeros. rewrite app_assoc. reflexivity. Qed.

Fixpoint wB (w : W) : W :=
  match w with
  | [] => []
  | a :: s => wP a ++ wB s
  end.

Fixpoint dd (s w : W) : W :=
  match s with
  | [] => w
  | a :: s' => false :: negb a :: dd s' w
  end.

Fixpoint ee (s w : W) : W :=
  match s with
  | [] => w
  | a :: s' => negb a :: negb a :: ee s' w
  end.

Fixpoint wI (w : W) : W :=
  match w with
  | [] => [true]
  | a :: s => true :: a :: wI s
  end.

Definition fX (a : nat) (b : W) : Form := fQ (us a (true :: true :: wI b)).
Definition fN (w : W) : nat := 2 ^ length w.

Lemma pow2_pos : forall n, 0 < 2 ^ n.
Proof. induction n; simpl; lia. Qed.

Lemma n0 : fN [] = 1.
Proof. reflexivity. Qed.

Lemma ns : forall j w, fN (j :: w) = fN w * 2.
Proof. intros j w. unfold fN. simpl. lia. Qed.

Lemma npos : forall w, 0 < fN w.
Proof. intro w. apply pow2_pos. Qed.

Lemma nz : forall r w, fN (zeros r w) = 2 ^ r * fN w.
Proof. intros r w. unfold fN. rewrite zlen, Nat.pow_add_r. reflexivity. Qed.

Lemma bapp : forall s t, wB (s ++ t) = wB s ++ wB t.
Proof.
  induction s as [| a s IH]; intro t.
  - reflexivity.
  - cbn [wB app]. rewrite IH, app_assoc. reflexivity.
Qed.

Lemma bcons : forall a w x, wB (a :: w) ◁ x = wP a ◁ wB w ◁ x.
Proof. intros a w x. cbn [wB]. apply joint. Qed.

Lemma zjoin : forall k w, ds k (false :: w) = false :: us k w.
Proof.
  induction k as [| n IH]; intro w.
  - reflexivity.
  - simpl. rewrite IH. reflexivity.
Qed.

Lemma ojoin : forall k w, true :: ds k w = us k (true :: w).
Proof.
  induction k as [| n IH]; intro w.
  - reflexivity.
  - simpl. rewrite IH. reflexivity.
Qed.

Lemma push_us : forall k w, us k (true :: false :: w) = us (S k) w.
Proof.
  induction k as [| n IH]; intro w.
  - reflexivity.
  - simpl. rewrite IH. reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* Counter saturation (Counter.lean)                                   *)
(* ------------------------------------------------------------------ *)

Definition Last (b : W) : Prop := exists v : W, b = v ++ [true].

Lemma Last_push : forall b c, Last b -> Last (c :: b).
Proof. intros b c [v ->]. exists (c :: v). reflexivity. Qed.

Lemma Last_prepend : forall b c, Last b -> Last (c ++ b).
Proof. intros b c [v ->]. exists (c ++ v). rewrite app_assoc. reflexivity. Qed.

Lemma Last_nz : forall b, Last b -> b <> [].
Proof. intros b [v ->] H. destruct v; discriminate H. Qed.

Definition wHd (v : W) : bool :=
  match v with
  | [] => false
  | a :: _ => a
  end.

Inductive Sat : W -> nat -> W -> Prop :=
  | sat_t0  : Sat [false] 2 []
  | sat_t1  : Sat [true]  1 []
  | sat_t00 : Sat [false; false] 6  [true]
  | sat_t10 : Sat [true; false]  5  [true]
  | sat_t01 : Sat [false; true]  14 [true; true]
  | sat_t11 : Sat [true; true]   13 [true; true]
  | sat_p0 {u h b} (j : bool) :
      Sat u h b -> Sat (false :: j :: u) (2 * h) (Bool.eqb j (wHd u) :: b)
  | sat_p1 {u h b} (j : bool) :
      Sat u h b -> Sat (true :: j :: u) (2 * h - 1) (Bool.eqb j (wHd u) :: b).

Lemma makeSat : forall u, u <> [] -> exists h z, Sat u h z.
Proof.
  intro u.
  induction u as [u IH] using (well_founded_induction (Wf_nat.well_founded_ltof _ (@length bool))).
  destruct u as [| a [| j [| w v]]].
  - intro H. contradiction.
  - intros _. destruct a; [exists 1, ([] : W); exact sat_t1 | exists 2, ([] : W); exact sat_t0].
  - intros _. destruct a, j.
    + exists 13, [true; true]; exact sat_t11.
    + exists 5,  [true]; exact sat_t10.
    + exists 14, [true; true]; exact sat_t01.
    + exists 6,  [true]; exact sat_t00.
  - intros _.
    destruct (IH (w :: v)) as [h [z Hz]].
    + unfold Wf_nat.ltof. simpl. lia.
    + discriminate.
    + destruct a.
      * exists (2 * h - 1), (Bool.eqb j (wHd (w :: v)) :: z). exact (sat_p1 j Hz).
      * exists (2 * h), (Bool.eqb j (wHd (w :: v)) :: z). exact (sat_p0 j Hz).
Qed.

Lemma Sat_nz : forall u t b, Sat u t b -> u <> [].
Proof. intros u t b H. inversion H; discriminate. Qed.

Lemma Sat_pos : forall u t b, Sat u t b -> 0 < t.
Proof. intros u t b H. induction H; lia. Qed.

Lemma Sat_head : forall u t b, Sat u t b -> wHd u = (t mod 2 =? 1).
Proof.
  intros u t b H. destruct H; try reflexivity.
  - simpl wHd. rewrite Nat.mul_comm, Nat.Div0.mod_mul. reflexivity.
  - pose proof (Sat_pos _ _ _ H).
    simpl wHd.
    replace (2 * h - 1) with (1 + (h - 1) * 2) by lia.
    rewrite Nat.Div0.mod_add. reflexivity.
Qed.

Lemma Sat_front : forall u t b, Sat u t b -> t mod 2 = 0 -> wHd u = false.
Proof. intros u t b H Hm. rewrite (Sat_head _ _ _ H), Hm. reflexivity. Qed.

Lemma Sat_front' : forall u t b, Sat u t b -> t mod 2 = 1 -> wHd u = true.
Proof. intros u t b H Hm. rewrite (Sat_head _ _ _ H), Hm. reflexivity. Qed.

Lemma Sat_even : forall u t b,
  Sat u t b -> length u mod 2 = 0 ->
  Last b /\ 2 * fN b < t /\ (wHd u = false -> 2 * fN b + 1 < t).
Proof.
  intros u t b H. induction H; intro He; simpl length in He.
  - discriminate.
  - discriminate.
  - repeat split; [exists ([] : W); reflexivity | simpl; lia | intros _; simpl; lia].
  - repeat split; [exists ([] : W); reflexivity | simpl; lia | intro C; discriminate C].
  - repeat split; [exists [true]; reflexivity | simpl; lia | intros _; simpl; lia].
  - repeat split; [exists [true]; reflexivity | simpl; lia | intro C; discriminate C].
  - assert (He' : length u mod 2 = 0).
    { replace (S (S (length u))) with (length u + 1 * 2) in He by lia.
      rewrite Nat.Div0.mod_add in He. exact He. }
    destruct (IHSat He') as [Hl [Hn _]].
    rewrite ns.
    repeat split; [apply Last_push; exact Hl | lia | intros _; lia].
  - assert (He' : length u mod 2 = 0).
    { replace (S (S (length u))) with (length u + 1 * 2) in He by lia.
      rewrite Nat.Div0.mod_add in He. exact He. }
    destruct (IHSat He') as [Hl [Hn _]].
    rewrite ns.
    repeat split; [apply Last_push; exact Hl | lia | intro C; discriminate C].
Qed.

Lemma Sat_odd : forall u t b, Sat u t b -> t <= 2 * fN b -> length u mod 2 = 1.
Proof.
  intros u t b H Hle.
  destruct (Nat.eq_dec (length u mod 2) 0) as [He | Hne].
  - destruct (Sat_even _ _ _ H He) as [_ [Hlt _]]. lia.
  - pose proof (Nat.mod_upper_bound (length u) 2 ltac:(lia)). lia.
Qed.

Lemma Sat_endEq : forall u t b, Sat u t b -> t = 1 -> u = wI b.
Proof.
  intros u t b H. induction H; intro Ht; try lia.
  - reflexivity.
  - pose proof (Sat_pos _ _ _ H).
    assert (Hh : h = 1) by lia.
    pose proof (Sat_front' _ _ _ H ltac:(subst; reflexivity)) as Hf.
    rewrite Hf, (IHSat Hh).
    destruct j; reflexivity.
Qed.

Lemma Sat_next : forall u t b,
  Sat u t b -> 1 < t ->
  exists v, Sat v (t - 1) b /\ forall a, Local (wP a ◁ fQ u) (fD (false :: negb a :: v)).
Proof.
  assert (Hsimple : forall w a, Local (wP a ◁ fQ (false :: w)) (fD (false :: negb a :: true :: w))).
  { intros w a.
    eapply Local_tr.
    - apply Local_prepend, law_q0.
    - apply law_pd. discriminate. }
  intros u t b H. induction H; intro Ht.
  - exists [true]. split; [exact sat_t1 | exact (Hsimple [])].
  - lia.
  - exists [true; false]. split; [exact sat_t10 | exact (Hsimple [false])].
  - exists [false; false; false]. split; [exact (sat_p0 false sat_t0) | exact law_pq10].
  - exists [true; true]. split; [exact sat_t11 | exact (Hsimple [true])].
  - exists [false; false; false; false]. split; [exact (sat_p0 false sat_t00) | exact law_pq11].
  - exists (true :: j :: u). split; [exact (sat_p1 j H) | exact (Hsimple (j :: u))].
  - pose proof (Sat_pos _ _ _ H).
    destruct (IHSat ltac:(lia)) as [v [Hsv Hrv]].
    assert (Heq : Bool.eqb (negb j) (wHd v) = Bool.eqb j (wHd u)).
    { rewrite (Sat_head _ _ _ Hsv), (Sat_head _ _ _ H).
      destruct (Nat.eq_dec (h mod 2) 0) as [Hp | Hp].
      - assert (Hp1 : (h - 1) mod 2 = 1).
        { pose proof (Nat.div_mod h 2 ltac:(lia)).
          replace (h - 1) with (1 + (h / 2 - 1) * 2) by lia.
          rewrite Nat.Div0.mod_add. reflexivity. }
        rewrite Hp, Hp1. destruct j; reflexivity.
      - pose proof (Nat.mod_upper_bound h 2 ltac:(lia)).
        assert (Hp1 : h mod 2 = 1) by lia.
        assert (Hp0 : (h - 1) mod 2 = 0).
        { pose proof (Nat.div_mod h 2 ltac:(lia)).
          replace (h - 1) with ((h / 2) * 2) by lia.
          rewrite Nat.Div0.mod_mul. reflexivity. }
        rewrite Hp1, Hp0. destruct j; reflexivity. }
    exists (false :: negb j :: v). split.
    + pose proof (sat_p0 (negb j) Hsv) as Hq'.
      rewrite Heq in Hq'.
      replace (2 * (h - 1)) with (2 * h - 1 - 1) in Hq' by lia.
      exact Hq'.
    + intro a.
      eapply Local_tr.
      * apply Local_prepend.
        eapply Local_tr; [apply law_q1b | apply Hrv].
      * apply law_pd. discriminate.
Qed.

Lemma qI : forall b, Local (fQ (wI b)) (wB b ◁ fE [false]).
Proof.
  induction b as [| a v IH].
  - exact law_q1.
  - simpl wI. rewrite bcons.
    eapply Local_tr; [apply law_q1b | apply Local_prepend; exact IH].
Qed.

Lemma q_0 : forall k w, Local (fQ (us k (false :: w))) (fD (ds k (true :: w))).
Proof.
  induction k as [| k IH]; intro w.
  - exact (law_q0 w).
  - simpl us. simpl ds.
    eapply Local_tr; [apply law_q1b |].
    eapply Local_tr; [apply Local_prepend; apply IH |].
    apply law_pd. destruct k; discriminate.
Qed.

Lemma q_11 : forall k u v,
  Local (wP true ◁ fQ u) (fD (false :: false :: v)) ->
  Local (fQ (us k (true :: true :: u))) (fD (ds k (false :: false :: v))).
Proof.
  induction k as [| k IH]; intros u v H.
  - simpl. eapply Local_tr; [apply law_q1b | exact H].
  - simpl us. simpl ds.
    eapply Local_tr; [apply law_q1b |].
    eapply Local_tr; [apply Local_prepend; exact (IH u v H) |].
    apply law_pd. rewrite zjoin. discriminate.
Qed.

Lemma raw0 : forall k w, Rel (fQ (us k (false :: w))) (fQ (us k (true :: true :: w))).
Proof.
  intros k w.
  assert (Hne : ds k (true :: w) <> []) by (destruct k; discriminate).
  pose proof (rel_trans _ _ _ (Local_blank _ _ (q_0 k w)) (law_db _ Hne)) as Hq.
  rewrite ojoin in Hq. exact Hq.
Qed.

Lemma raw11 : forall k u v,
  Local (wP true ◁ fQ u) (fD (false :: false :: v)) ->
  Rel (fQ (us k (true :: true :: u))) (fQ (us (S k) (true :: true :: v))).
Proof.
  intros k u v H.
  pose proof (q_11 k u v H) as Hq.
  rewrite zjoin in Hq.
  pose proof (rel_trans _ _ _ (Local_blank _ _ Hq) (law_db (false :: us k (false :: v)) ltac:(discriminate))) as Hr.
  change (true :: false :: us k (false :: v)) with (us (S k) (false :: v)) in Hr.
  exact (rel_trans _ _ _ Hr (raw0 (S k) v)).
Qed.

Lemma stepX : forall k u b h,
  Sat u h b ->
  fQ (us k (true :: true :: u)) = fX (k + (h - 1)) b \/
  Rel (fQ (us k (true :: true :: u))) (fX (k + (h - 1)) b).
Proof.
  intros k u b h. revert k u b.
  induction h as [h IH] using lt_wf_ind.
  intros k u b Hs.
  destruct (le_lt_dec h 1) as [Hle | Hgt].
  - pose proof (Sat_pos _ _ _ Hs).
    assert (Hh : h = 1) by lia.
    left. rewrite (Sat_endEq _ _ _ Hs Hh), Hh.
    replace (k + (1 - 1)) with k by lia. reflexivity.
  - destruct (Sat_next _ _ _ Hs Hgt) as [v [Hsv Hhv]].
    pose proof (raw11 k u v (Hhv true)) as Hr.
    destruct (IH (h - 1) ltac:(lia) (S k) v b Hsv) as [Heq | Hrel].
    + right. replace (k + (h - 1)) with (S k + (h - 1 - 1)) by lia.
      rewrite <- Heq. exact Hr.
    + right. replace (k + (h - 1)) with (S k + (h - 1 - 1)) by lia.
      exact (rel_trans _ _ _ Hr Hrel).
Qed.

(* ------------------------------------------------------------------ *)
(* Threshold blocks and Pairs invariant (Threshold.lean)               *)
(* ------------------------------------------------------------------ *)

Definition bit (n : nat) : bool := (n mod 2 =? 0).

Inductive Block : W -> nat -> W -> Prop :=
  | blk_emp : Block [] 6 [true]
  | blk_run {c h z} (r : nat) :
      Block c h z -> r < h ->
      Block (zeros r (true :: c)) (2 ^ (r + 1) * (h - r)) (zeros r (bit r :: z)).

Inductive Pairs : W -> Prop :=
  | prs_emp : Pairs []
  | prs_run {c} (r : nat) : Pairs c -> r mod 2 = 0 -> Pairs (zeros r (true :: c)).

Lemma endneq : forall n w k, zeros n (k :: w) <> [].
Proof. intros [| n] w k; discriminate. Qed.

Lemma eqrun : forall r n b c,
  zeros r (true :: b) = zeros n (true :: c) -> r = n /\ b = c.
Proof.
  induction r as [| r IH]; intros [| n] b c He; simpl in He.
  - injection He; auto.
  - discriminate.
  - discriminate.
  - injection He as He'. destruct (IH n b c He') as [-> ->]. auto.
Qed.

Lemma end_eqrun : forall b,
  Last b -> exists r c, b = zeros r (true :: c) /\ (c = [] \/ Last c).
Proof.
  induction b as [| a v IH]; intro Hl.
  - exfalso. exact (Last_nz _ Hl eq_refl).
  - assert (Hq : (a = true /\ v = []) \/ Last v).
    { destruct Hl as [[| g w] Hx]; simpl in Hx; injection Hx as H1 H2.
      - left. auto.
      - right. exists w. exact H2. }
    destruct a.
    + exists 0, v. split; [reflexivity |].
      destruct Hq as [[_ Hv] | Hv]; [left; exact Hv | right; exact Hv].
    + assert (Hlv : Last v) by (destruct Hq as [[C _] | Hv]; [discriminate C | exact Hv]).
      destruct (IH Hlv) as [r [c [-> Hp]]].
      exists (S r), c. split; [reflexivity | exact Hp].
Qed.

Lemma Block_inv : forall r c h z,
  Block (zeros r (true :: c)) h z ->
  exists t y, Block c t y /\ r < t /\ h = 2 ^ (r + 1) * (t - r) /\ z = zeros r (bit r :: y).
Proof.
  intros r c h z Hp.
  remember (zeros r (true :: c)) as b eqn:Hq.
  destruct Hp as [| c' t y n Ha Hk].
  - exfalso. exact (endneq _ _ _ (eq_sym Hq)).
  - destruct (eqrun _ _ _ _ Hq) as [-> ->].
    exists t, y. repeat split; auto.
Qed.

Lemma Pairs_inv : forall r c, Pairs (zeros r (true :: c)) -> Pairs c /\ r mod 2 = 0.
Proof.
  intros r c Hp.
  remember (zeros r (true :: c)) as b eqn:Hq.
  destruct Hp as [| c' n Ha Hk].
  - exfalso. exact (endneq _ _ _ (eq_sym Hq)).
  - destruct (eqrun _ _ _ _ Hq) as [-> ->]. auto.
Qed.

Lemma Block_unique : forall b h z g w,
  Block b h z -> Block b g w -> h = g /\ z = w.
Proof.
  intros b h z g w Hp. revert g w.
  induction Hp as [| c t y r Ha IH Hk]; intros g w Hq.
  - inversion Hq as [| c' t' y' r' _ _ Heq].
    + auto.
    + exfalso. exact (endneq _ _ _ Heq).
  - destruct (Block_inv _ _ _ _ Hq) as [t' [y' [Ha' [_ [-> ->]]]]].
    destruct (IH _ _ Ha') as [-> ->]. auto.
Qed.

Lemma Block_min4 : forall b h z,
  Block b h z -> 6 <= h /\ h mod 2 = 0 /\ (b <> [] -> h mod 4 = 0).
Proof.
  intros b h z Hp. induction Hp as [| c t y r Ha [Hm [He _]] Hk].
  - split; [lia | split; [reflexivity | intro C; contradiction]].
  - destruct r as [| [| n]].
    + change (2 ^ (0 + 1)) with 2.
      assert (H2 : (2 * (t - 0)) mod 2 = 0) by (rewrite Nat.mul_comm, Nat.Div0.mod_mul; reflexivity).
      assert (H4 : (2 * (t - 0)) mod 4 = 0).
      { pose proof (Nat.div_mod t 2 ltac:(lia)).
        replace (2 * (t - 0)) with ((t / 2) * 4) by lia.
        rewrite Nat.Div0.mod_mul. reflexivity. }
      repeat split; [lia | exact H2 | intros _; exact H4].
    + change (2 ^ (1 + 1)) with 4.
      assert (H2 : (4 * (t - 1)) mod 2 = 0).
      { replace (4 * (t - 1)) with ((2 * (t - 1)) * 2) by lia.
        rewrite Nat.Div0.mod_mul. reflexivity. }
      assert (H4 : (4 * (t - 1)) mod 4 = 0) by (rewrite Nat.mul_comm, Nat.Div0.mod_mul; reflexivity).
      repeat split; [lia | exact H2 | intros _; exact H4].
    + replace (S (S n) + 1) with (3 + n) by lia.
      rewrite Nat.pow_add_r. simpl (2 ^ 3).
      pose proof (pow2_pos n).
      assert (Hpos : 0 < 2 ^ n * (t - S (S n))) by (apply Nat.mul_pos_pos; lia).
      repeat split.
      * rewrite <- Nat.mul_assoc. lia.
      * replace (8 * 2 ^ n * (t - S (S n))) with ((4 * 2 ^ n * (t - S (S n))) * 2) by lia.
        rewrite Nat.Div0.mod_mul. reflexivity.
      * intros _.
        replace (8 * 2 ^ n * (t - S (S n))) with ((2 * 2 ^ n * (t - S (S n))) * 4) by lia.
        rewrite Nat.Div0.mod_mul. reflexivity.
Qed.

Lemma Block_rem : forall b h z, Block b h z -> h mod 2 = 0.
Proof. intros b h z H. exact (proj1 (proj2 (Block_min4 _ _ _ H))). Qed.

Lemma Block_low : forall b h z, Block b h z -> 6 <= h.
Proof. intros b h z H. exact (proj1 (Block_min4 _ _ _ H)). Qed.

Lemma Block_high : forall b h z, Block b h z -> h <= 6 * fN b.
Proof.
  intros b h z Hp. induction Hp as [| c t y r Ha IH Hk].
  - simpl. lia.
  - rewrite nz, ns.
    replace (r + 1) with (S r) by lia.
    rewrite Nat.pow_succ_r'.
    assert (Hu : 2 * 2 ^ r * (t - r) <= 2 * 2 ^ r * (6 * fN c)).
    { apply Nat.mul_le_mono_l. lia. }
    lia.
Qed.

Lemma Block_len : forall b h z, Block b h z -> length z = length b + 1.
Proof.
  intros b h z Hp. induction Hp; simpl; [reflexivity |].
  rewrite !zlen. simpl. lia.
Qed.

Lemma Block_N : forall b h z, Block b h z -> fN z = fN b * 2.
Proof.
  intros b h z Hp. unfold fN. rewrite (Block_len _ _ _ Hp).
  rewrite Nat.pow_add_r. simpl. lia.
Qed.

Lemma Block_last : forall b h z, Block b h z -> Last z.
Proof.
  intros b h z Hp. induction Hp.
  - exists ([] : W). reflexivity.
  - apply Last_prepend, Last_push. exact IHHp.
Qed.

Lemma Pairs_pad : forall z r, Pairs z -> Last z -> r mod 2 = 0 -> Pairs (zeros r z).
Proof.
  intros z r Hp Hl Hev.
  destruct (end_eqrun _ Hl) as [n [c [-> _]]].
  rewrite <- zeros_add.
  destruct (Pairs_inv _ _ Hp) as [Hpc Hnev].
  apply prs_run; [exact Hpc |].
  pose proof (Nat.div_mod r 2 ltac:(lia)).
  pose proof (Nat.div_mod n 2 ltac:(lia)).
  replace (r + n) with ((r / 2 + n / 2) * 2) by lia.
  rewrite Nat.Div0.mod_mul. reflexivity.
Qed.

Lemma Block_pairs : forall b h z, Block b h z -> Pairs z.
Proof.
  intros b h z Hp. induction Hp as [| c t y r Ha IH Hk].
  - apply (prs_run 0 prs_emp eq_refl).
  - destruct (Nat.eq_dec (r mod 2) 0) as [He | Hne].
    + unfold bit. rewrite He. simpl. exact (prs_run r IH He).
    + pose proof (Nat.mod_upper_bound r 2 ltac:(lia)).
      assert (Hr1 : r mod 2 = 1) by lia.
      unfold bit. rewrite Hr1. simpl.
      replace (zeros r (false :: y)) with (zeros (r + 1) y).
      * apply Pairs_pad; [exact IH | exact (Block_last _ _ _ Ha) |].
        pose proof (Nat.div_mod r 2 ltac:(lia)).
        replace (r + 1) with ((r / 2 + 1) * 2) by lia.
        rewrite Nat.Div0.mod_mul. reflexivity.
      * rewrite zeros_add. reflexivity.
Qed.

Lemma Block_stable : forall b h z,
  Block b h z -> Pairs b ->
  z = b ++ [true] /\ Block z (h + 6 * fN b) (z ++ [true]).
Proof.
  intros b h z Hp. induction Hp as [| c t y r Ha IH Hk]; intro He.
  - split; [reflexivity | exact (blk_run 0 blk_emp ltac:(lia))].
  - destruct (Pairs_inv _ _ He) as [Hd Hev].
    destruct (IH Hd) as [Hyz Hhz].
    pose proof (blk_run r Hhz ltac:(lia)) as Hq.
    assert (Hb1 : bit r = true) by (unfold bit; rewrite Hev; reflexivity).
    rewrite Hb1 in Hq |- *.
    split.
    + rewrite zeros_app, Hyz. reflexivity.
    + rewrite zeros_app, nz, ns. simpl app.
      replace (t + 6 * fN c - r) with ((t - r) + 6 * fN c) in Hq by lia.
      rewrite Nat.mul_add_distr_l in Hq.
      replace (2 ^ (r + 1) * (6 * fN c)) with (6 * (2 ^ r * (fN c * 2))) in Hq.
      * exact Hq.
      * replace (r + 1) with (S r) by lia. simpl (2 ^ S r). lia.
Qed.

Lemma zeros_le_prefix : forall a b w y,
  zeros a w = zeros b (true :: y) -> a <= b.
Proof.
  induction a as [| a IH]; intros b w y H.
  - lia.
  - destruct b as [| b].
    + simpl in H. discriminate.
    + simpl in H. injection H as H'. specialize (IH b w y H'). lia.
Qed.

Lemma Block_dvd : forall r c h z,
  Block (zeros r c) h z -> exists d, h = 2 ^ (r + 1) * d.
Proof.
  intros [| r] c h z Hp.
  - pose proof (Block_rem _ _ _ Hp) as Hrem.
    pose proof (Nat.div_mod h 2 ltac:(lia)).
    exists (h / 2). change (2 ^ (0 + 1)) with 2. lia.
  - remember (zeros (S r) c) as b eqn:Hq.
    destruct Hp as [| y t z' n He Hk].
    + simpl in Hq. discriminate.
    + pose proof (zeros_le_prefix _ _ _ _ (eq_sym Hq)) as Hx.
      exists (2 ^ (n - S r) * (t - n)).
      rewrite Nat.mul_assoc, <- Nat.pow_add_r.
      replace (S r + 1 + (n - S r)) with (n + 1) by lia.
      reflexivity.
Qed.

Lemma Block_change : forall b h z g w,
  Block b h z -> Block z g w -> h <> g.
Proof.
  intros b h z g w Hp. revert g w.
  induction Hp as [| c t y r Ha IH Hk]; intros g w Hq.
  - destruct (Block_unique _ _ _ _ _ Hq (blk_run 0 blk_emp ltac:(lia))) as [-> _].
    simpl. lia.
  - destruct (Nat.eq_dec (r mod 2) 0) as [Hev | Hnev].
    + assert (Hb1 : bit r = true) by (unfold bit; rewrite Hev; reflexivity).
      rewrite Hb1 in Hq.
      destruct (Block_inv _ _ _ _ Hq) as [g' [w' [Hq1 [_ [-> _]]]]].
      intro He.
      apply Nat.mul_cancel_l in He; [| pose proof (pow2_pos (r + 1)); lia].
      exact (IH _ _ Hq1 ltac:(lia)).
    + pose proof (Nat.mod_upper_bound r 2 ltac:(lia)).
      assert (Hr1 : r mod 2 = 1) by lia.
      assert (Hb0 : bit r = false) by (unfold bit; rewrite Hr1; reflexivity).
      rewrite Hb0 in Hq.
      replace (zeros r (false :: y)) with (zeros (r + 1) y) in Hq by (rewrite zeros_add; reflexivity).
      destruct (Block_dvd _ _ _ _ Hq) as [d ->].
      intro He.
      replace (r + 1 + 1) with (S (r + 1)) in He by lia.
      rewrite Nat.pow_succ_r' in He.
      replace (2 * 2 ^ (r + 1) * d) with (2 ^ (r + 1) * (2 * d)) in He by lia.
      apply Nat.mul_cancel_l in He; [| pose proof (pow2_pos (r + 1)); lia].
      pose proof (Block_rem _ _ _ Ha).
      pose proof (Nat.div_mod t 2 ltac:(lia)).
      pose proof (Nat.div_mod r 2 ltac:(lia)).
      lia.
Qed.

Lemma Block_drop : forall j b h z,
  Block (j :: b) h z -> exists g w, Block b g w /\ h <= 2 * g.
Proof.
  intros j b h z Hp.
  remember (j :: b) as a eqn:He.
  destruct Hp as [| c t y r Ha Hk].
  - discriminate.
  - destruct r as [| r].
    + rewrite z0 in He. injection He as _ <-.
      exists t, y. split; [exact Ha | simpl; lia].
    + rewrite zs in He. injection He as _ <-.
      exists (2 ^ (r + 1) * (t - r)), (zeros r (bit r :: y)).
      split; [exact (blk_run r Ha ltac:(lia)) |].
      replace (S r + 1) with (S (r + 1)) by lia.
      rewrite Nat.pow_succ_r'.
      rewrite <- Nat.mul_assoc.
      apply Nat.mul_le_mono_l, Nat.mul_le_mono_l. lia.
Qed.

Lemma Block_dropAll : forall c b h z,
  Block (c ++ b) h z -> exists g w, Block b g w /\ h <= fN c * g.
Proof.
  induction c as [| j c IH]; intros b h z Hp.
  - exists h, z. split; [exact Hp | simpl; lia].
  - simpl in Hp.
    destruct (Block_drop _ _ _ _ Hp) as [m [y [Hd He]]].
    destruct (IH _ _ _ Hd) as [g [w [Hq Hv]]].
    exists g, w. split; [exact Hq |].
    rewrite ns. lia.
Qed.

Lemma splitB : forall b,
  b = [] \/ Last b ->
  (exists h z, Block b h z) \/
  (exists p r y h z,
    b = p ++ zeros r (true :: y) /\ (p = [] \/ Last p) /\
    Block y h z /\ h <= r /\ (Pairs b -> Pairs y /\ r mod 2 = 0)).
Proof.
  intro b.
  induction b as [b IH] using (well_founded_induction (Wf_nat.well_founded_ltof _ (@length bool))).
  intros [-> | Hl].
  - left. exists 6, [true]. exact blk_emp.
  - destruct (end_eqrun _ Hl) as [n [c [Hbq Hq]]].
    assert (Hlt : Wf_nat.ltof _ (@length bool) c b).
    { unfold Wf_nat.ltof. rewrite Hbq, zlen. simpl. lia. }
    destruct (IH c Hlt Hq) as [[h [z Hv]] | [p [r [y [h [z [He [Hlp [Hk [Hm Hd]]]]]]]]]].
    + destruct (lt_dec n h) as [Ha | Hna].
      * left. rewrite Hbq. exists (2 ^ (n + 1) * (h - n)), (zeros n (bit n :: z)).
        exact (blk_run n Hv Ha).
      * right. exists ([] : W), n, c, h, z.
        split; [exact Hbq |].
        split; [left; reflexivity |].
        split; [exact Hv |].
        split; [lia |].
        intro Hpb. rewrite Hbq in Hpb. exact (Pairs_inv _ _ Hpb).
    + right. exists (zeros n (true :: p)), r, y, h, z.
      split; [rewrite Hbq, He, zeros_app; reflexivity |].
      split; [right; destruct Hlp as [-> | Hlp']; [exists (repeat false n); reflexivity | apply Last_prepend, Last_push; exact Hlp'] |].
      split; [exact Hk |].
      split; [exact Hm |].
      intro Hpb. rewrite Hbq in Hpb. exact (Hd (proj1 (Pairs_inv _ _ Hpb))).
Qed.

(* ------------------------------------------------------------------ *)
(* Block evaluation and arm dynamics (EvalBlock.lean)                  *)
(* ------------------------------------------------------------------ *)

Lemma Sat_shiftD : forall u t b r,
  Sat u t b -> wHd u = false ->
  Sat (ds r u) (2 ^ r * t) (zeros r b).
Proof.
  intros u t b r Hs He. induction r as [| k IH].
  - simpl. rewrite Nat.add_0_r. exact Hs.
  - assert (Hf : wHd (ds k u) = false) by (destruct k; simpl; auto).
    pose proof (sat_p0 true IH) as Hq.
    rewrite Hf in Hq. simpl in Hq.
    rewrite Nat.pow_succ_r'. simpl ds. rewrite zs.
    rewrite <- Nat.mul_assoc. exact Hq.
Qed.

Lemma Sat_shift : forall u t b r,
  Sat u t b -> t mod 2 = r mod 2 ->
  Sat (ds r (false :: false :: u)) (2 ^ (r + 1) * t) (zeros r (bit r :: b)).
Proof.
  intros u t b r Hs He.
  pose proof (Sat_shiftD _ _ _ r (sat_p0 false Hs) eq_refl) as Hq.
  assert (Hm : Bool.eqb false (wHd u) = bit r).
  { rewrite (Sat_head _ _ _ Hs), He.
    unfold bit.
    destruct (Nat.eq_dec (r mod 2) 0) as [Hf | Hf].
    - rewrite Hf. reflexivity.
    - pose proof (Nat.mod_upper_bound r 2 ltac:(lia)).
      assert (Hr1 : r mod 2 = 1) by lia.
      rewrite Hr1. reflexivity. }
  rewrite Hm in Hq.
  replace (2 ^ r * (2 * t)) with (2 ^ (r + 1) * t) in Hq.
  - exact Hq.
  - replace (r + 1) with (S r) by lia. simpl (2 ^ S r). lia.
Qed.

Definition arm (n : nat) (u : W) : Form := fA (us (n - 1) (false :: u)).
Definition outlet (n : nat) (u : W) : Form := fQ (us n (true :: true :: u)).

Lemma blockJ : forall s v x, wB (s ++ v) ◁ x = wB s ◁ wB v ◁ x.
Proof. intros s v x. rewrite bapp, joint. reflexivity. Qed.

Lemma bsplit : forall r s x, wB (zeros r s) ◁ x = wB (zeros r []) ◁ wB s ◁ x.
Proof. intros r s x. unfold zeros. rewrite app_nil_r, blockJ. reflexivity. Qed.

Lemma zsucc : forall n x, wB (zeros (S n) []) ◁ x = wP false ◁ wB (zeros n []) ◁ x.
Proof. intros n x. rewrite zs, bcons. reflexivity. Qed.

Lemma pushX : forall n b, Local (fX n b) (wB (zeros n (true :: b)) ◁ fE [false]).
Proof.
  induction n as [| k IH]; intro b.
  - exact (qI (true :: b)).
  - rewrite zs, bcons.
    eapply Local_tr; [apply law_q1b | apply Local_prepend; exact (IH b)].
Qed.

Lemma jump : forall n v, Local (wJ ◁ fQ (us n (false :: v))) (outlet n v).
Proof.
  intros n v.
  assert (Hne : ds n (true :: v) <> []) by (destruct n; discriminate).
  pose proof (Local_tr _ _ _ (Local_prepend _ _ wJ (q_0 n v)) (law_jd _ Hne)) as Hq.
  rewrite ojoin in Hq. exact Hq.
Qed.

Lemma armStep : forall n v b, 1 <= n -> Local (wP b ◁ arm n v) (wL b ◁ outlet n v).
Proof.
  intros [| k] v b He; [lia |].
  unfold arm. simpl (S k - 1). rewrite Nat.sub_0_r.
  eapply Local_tr; [apply law_pa | apply Local_prepend; exact (jump (S k) v)].
Qed.

Lemma arm0 : forall n u v,
  1 <= n -> Local (wP true ◁ fQ v) (fD (false :: false :: u)) ->
  Local (wP false ◁ arm n v) (arm (S n) u).
Proof.
  intros n u v He Hs.
  pose proof (q_11 n v u Hs) as Hq. rewrite zjoin in Hq.
  eapply Local_tr; [exact (armStep n v false He) |].
  eapply Local_tr; [apply Local_prepend; exact Hq |].
  unfold arm. replace (S n - 1) with n by lia.
  exact (law_ld0 _).
Qed.

Lemma arm1 : forall n u v,
  1 <= n -> Local (wP true ◁ fQ v) (fD (false :: false :: u)) ->
  Local (wP true ◁ arm n v) (fE (false :: ds n (false :: false :: u))).
Proof.
  intros n u v He Hs.
  pose proof (q_11 n v u Hs) as Hq. rewrite zjoin in Hq.
  rewrite zjoin.
  eapply Local_tr; [exact (armStep n v true He) |].
  eapply Local_tr; [apply Local_prepend; exact Hq |].
  exact (law_ld1 _).
Qed.

Lemma walk : forall u t b n,
  Sat u t b -> 1 <= n -> n <= t ->
  exists v, Sat v (t + 1 - n) b /\ Local (wB (zeros n []) ◁ fE (false :: u)) (arm n v).
Proof.
  intros u t b n Hs. induction n as [| j IH]; intros He Hk; [lia |].
  rewrite zsucc.
  destruct j as [| j'].
  - exists u. split.
    + replace (t + 1 - 1) with t by lia. exact Hs.
    + exact (law_pe0 (false :: u)).
  - destruct (IH ltac:(lia) ltac:(lia)) as [v [Hsv Hd]].
    destruct (Sat_next _ _ _ Hsv ltac:(lia)) as [w [Hsw Hrw]].
    exists w. split.
    + replace (t + 1 - S (S j')) with (t + 1 - S j' - 1) by lia. exact Hsw.
    + eapply Local_tr; [apply Local_prepend; exact Hd |].
      exact (arm0 (S j') w v ltac:(lia) (Hrw true)).
Qed.

Lemma lift_block : forall u t b r,
  Sat u t b -> t mod 2 = 0 -> r < t ->
  exists v, Sat v (2 ^ (r + 1) * (t - r)) (zeros r (bit r :: b)) /\
            Local (wB (true :: zeros r []) ◁ fE (false :: u)) (fE (false :: v)).
Proof.
  intros u t b r Hs He Hk.
  rewrite bcons.
  destruct r as [| r'].
  - exists (false :: false :: u). split.
    + pose proof (Sat_shift _ _ _ 0 Hs He) as Hsh.
      replace (t - 0) with t by lia. exact Hsh.
    + exact (law_pe1 (false :: u)).
  - destruct (walk _ _ _ (S r') Hs ltac:(lia) ltac:(lia)) as [v [Hsv Hrv]].
    destruct (Sat_next _ _ _ Hsv ltac:(lia)) as [w [Hsw Hxw]].
    replace (t + 1 - S r' - 1) with (t - S r') in Hsw by lia.
    assert (Hmod : (t - S r') mod 2 = S r' mod 2).
    { pose proof (Nat.div_mod t 2 ltac:(lia)).
      pose proof (Nat.div_mod (S r') 2 ltac:(lia)).
      pose proof (Nat.mod_upper_bound (S r') 2 ltac:(lia)).
      destruct (Nat.eq_dec (S r' mod 2) 0) as [Hr0 | Hr1].
      - rewrite Hr0.
        replace (t - S r') with ((t / 2 - S r' / 2) * 2) by lia.
        rewrite Nat.Div0.mod_mul. reflexivity.
      - assert (H1' : S r' mod 2 = 1) by lia. rewrite H1'.
        replace (t - S r') with (1 + (t / 2 - S r' / 2 - 1) * 2) by lia.
        rewrite Nat.Div0.mod_add. reflexivity. }
    exists (ds (S r') (false :: false :: w)). split.
    + exact (Sat_shift _ _ _ (S r') Hsw Hmod).
    + eapply Local_tr; [apply Local_prepend; exact Hrv |].
      exact (arm1 (S r') w v ltac:(lia) (Hxw true)).
Qed.

Lemma evaluate : forall b h z,
  Block b h z ->
  exists u, Sat u h z /\ Local (wB (true :: b) ◁ fE [false]) (fE (false :: u)).
Proof.
  intros b h z Hp. induction Hp as [| c t y r Ha IH Hk].
  - exists [false; false]. split; [exact sat_t00 | exact (law_pe1 [false])].
  - destruct IH as [u [Hsu Hru]].
    destruct (lift_block _ _ _ r Hsu (Block_rem _ _ _ Ha) Hk) as [v [Hsv Hrv]].
    assert (Heq : true :: zeros r (true :: c) = (true :: zeros r []) ++ (true :: c)).
    { unfold zeros. simpl. rewrite app_nil_r. reflexivity. }
    rewrite Heq, blockJ.
    exists v. split; [exact Hsv |].
    eapply Local_tr; [apply Local_prepend; exact Hru | exact Hrv].
Qed.

Lemma from_stack : forall b h z n,
  Block b h z -> 1 <= n -> n <= h ->
  exists w, Sat w (h + 1 - n) z /\ Local (wB (zeros n (true :: b)) ◁ fE [false]) (arm n w).
Proof.
  intros b h z n Hp He Hg.
  destruct (evaluate _ _ _ Hp) as [u [Hsu Hru]].
  destruct (walk _ _ _ n Hsu He Hg) as [w [Hsw Hrw]].
  rewrite bsplit.
  exists w. split; [exact Hsw |].
  eapply Local_tr; [apply Local_prepend; exact Hru | exact Hrw].
Qed.

Lemma evalX : forall b h z n,
  Block b h z -> 1 <= n -> n <= h ->
  exists w, Sat w (h + 1 - n) z /\ Local (fX n b) (arm n w).
Proof.
  intros b h z n Hp He Hg.
  destruct (from_stack _ _ _ n Hp He Hg) as [w [Hsw Hrw]].
  exists w. split; [exact Hsw |].
  eapply Local_tr; [apply pushX | exact Hrw].
Qed.

Lemma critical : forall b h z,
  Block b h z ->
  Local (wB (zeros h (true :: b)) ◁ fE [false]) (arm h (wI z)).
Proof.
  intros b h z Hp.
  pose proof (Block_low _ _ _ Hp).
  destruct (from_stack _ _ _ h Hp ltac:(lia) ltac:(lia)) as [w [Hsw Hrw]].
  rewrite <- (Sat_endEq _ _ _ Hsw ltac:(lia)). exact Hrw.
Qed.

(* ------------------------------------------------------------------ *)
(* Invariant and return targets (Return.lean)                          *)
(* ------------------------------------------------------------------ *)

Definition Fit (b : W) (a : nat) : Prop :=
  Last b /\ forall h z, Block b h z -> h < a + 4 * fN b.

Definition Inv (x : Form) : Prop :=
  exists a b, x = fX a b /\ 1 <= a /\ Fit b a.

Definition Ready (u : W) : Prop :=
  exists t b, Sat u t b /\ 1 < t /\ Fit b (t - 1).

Lemma Fit_up : forall b a n, Fit b a -> a <= n -> Fit b n.
Proof.
  intros b a n [Hl Hf] He. split; [exact Hl |].
  intros h z Hp. specialize (Hf _ _ Hp). lia.
Qed.

Lemma Fit_extend : forall b a j n, Fit b a -> 2 * a <= n + 1 -> Fit (j :: b) n.
Proof.
  intros b a j n [Hl Hf] He. split; [apply Last_push; exact Hl |].
  intros h z Hp.
  destruct (Block_drop _ _ _ _ Hp) as [g [w [Hq Hv]]].
  specialize (Hf _ _ Hq). rewrite ns. lia.
Qed.

Lemma quickFit : forall b a, Last b -> 2 * fN b < a -> Fit b a.
Proof.
  intros b a Hl He. split; [exact Hl |].
  intros h z Hp. pose proof (Block_high _ _ _ Hp). lia.
Qed.

Lemma Sat_switch : forall u t b j,
  Sat (false :: u) t b -> exists q, Sat (j :: u) q b /\ t <= q + 1.
Proof.
  intros u t b [|] Hs.
  - inversion Hs as [| | | | | | u' h' b' j' Hs' |]; subst.
    + exists 1. split; [exact sat_t1 | lia].
    + exists 5. split; [exact sat_t10 | lia].
    + exists 13. split; [exact sat_t11 | lia].
    + exists (2 * h' - 1). split; [exact (sat_p1 j' Hs') | lia].
  - exists t. split; [exact Hs | lia].
Qed.

Lemma Ready_pad : forall u j, Ready (false :: u) -> Ready (false :: j :: j :: u).
Proof.
  intros u j [t [b [Hs [Hk Hf]]]].
  destruct (Sat_switch _ _ _ j Hs) as [q [Hsq Hl]].
  pose proof (sat_p0 j Hsq) as Hr.
  simpl wHd in Hr. rewrite Bool.eqb_reflx in Hr.
  exists (2 * q), (true :: b).
  split; [exact Hr | split; [lia | exact (Fit_extend b (t - 1) true (2 * q - 1) Hf ltac:(lia))]].
Qed.

Lemma Ready_eePad : forall u w, Ready (false :: u) -> Ready (false :: ee w u).
Proof.
  intros u w Hp. induction w as [| j w IH].
  - exact Hp.
  - simpl ee. apply Ready_pad. exact IH.
Qed.

Lemma Ready_ddPad : forall u w, Ready u -> wHd u = false -> Ready (dd w u).
Proof.
  intros u w Hp He. induction w as [| j w IH].
  - exact Hp.
  - destruct IH as [t [b [Hs [Hk Hf]]]].
    pose proof (sat_p0 (negb j) Hs) as Hr.
    assert (Heq : wHd (dd w u) = false) by (destruct w; simpl; auto).
    rewrite Heq in Hr.
    assert (Hb : Bool.eqb (negb j) false = j) by (destruct j; reflexivity).
    rewrite Hb in Hr.
    simpl dd.
    exists (2 * t), (j :: b).
    split; [exact Hr | split; [lia | exact (Fit_extend b (t - 1) j (2 * t - 1) Hf ltac:(lia))]].
Qed.

Lemma exitFit : forall z g y h m,
  Block z g y -> Pairs z -> h <= m -> m <= g ->
  Fit (zeros m (true :: y)) (2 ^ (m + 1) * (g - h) - 1).
Proof.
  intros z g y h m Hp He Hm1 Hm2.
  split; [apply Last_prepend, Last_push; exact (Block_last _ _ _ Hp) |].
  intros t0 w0 Hq.
  destruct (Block_inv _ _ _ _ Hq) as [t [w [Hq1 [_ [-> _]]]]].
  destruct (Block_unique _ _ _ _ _ Hq1 (proj2 (Block_stable _ _ _ Hp He))) as [-> _].
  rewrite nz, ns, (Block_N _ _ _ Hp).
  replace (g + 6 * fN z - m) with ((g - m) + 6 * fN z) by lia.
  rewrite Nat.mul_add_distr_l.
  assert (Ha : 2 ^ (m + 1) * (g - m) <= 2 ^ (m + 1) * (g - h)) by (apply Nat.mul_le_mono_l; lia).
  assert (Hf : 2 ^ (m + 1) * (6 * fN z) = 12 * (2 ^ m * fN z)).
  { replace (m + 1) with (S m) by lia. simpl (2 ^ S m). lia. }
  assert (Hd : 4 * (2 ^ m * (fN z * 2 * 2)) = 16 * (2 ^ m * fN z)) by lia.
  pose proof (Nat.mul_pos_pos _ _ (pow2_pos m) (npos z)).
  lia.
Qed.

Lemma exit0 : forall z g y h m u,
  Block z g y -> Pairs z -> h < g -> h <= m -> m <= g ->
  Sat u (g - h) y -> wHd u = false ->
  Ready (false :: us m (false :: u)).
Proof.
  intros z g y h m u Hp He Ha Hm1 Hm2 Hs Hd0.
  pose proof (Sat_shiftD _ _ _ m (sat_p0 false Hs) eq_refl) as Hr.
  rewrite Hd0 in Hr. simpl Bool.eqb in Hr. rewrite zjoin in Hr.
  replace (2 ^ m * (2 * (g - h))) with (2 ^ (m + 1) * (g - h)) in Hr
    by (replace (m + 1) with (S m) by lia; simpl (2 ^ S m); lia).
  pose proof (Nat.mul_pos_pos (2 ^ m) (g - h) (pow2_pos m) ltac:(lia)).
  exists (2 ^ (m + 1) * (g - h)), (zeros m (true :: y)).
  split; [exact Hr |].
  split; [replace (m + 1) with (S m) by lia; rewrite Nat.pow_succ_r'; lia |].
  exact (exitFit _ _ _ _ _ Hp He Hm1 Hm2).
Qed.

Lemma Sat_shiftU : forall v g h y m,
  Sat v (g - h + 1) y -> wHd v = true ->
  Sat (us m (true :: true :: v)) (2 ^ (m + 1) * (g - h) + 1) (zeros m (true :: y)).
Proof.
  intros v g h y m Hs Hj. induction m as [| m IH].
  - pose proof (sat_p1 true Hs) as Hr.
    rewrite Hj in Hr. simpl Bool.eqb in Hr.
    change (2 ^ (0 + 1)) with 2.
    replace (2 * (g - h + 1) - 1) with (2 * (g - h) + 1) in Hr by lia.
    exact Hr.
  - pose proof (sat_p1 false IH) as Hp.
    assert (Heq : wHd (us m (true :: true :: v)) = true) by (destruct m; reflexivity).
    rewrite Heq in Hp. simpl Bool.eqb in Hp.
    simpl us. rewrite zs.
    replace (S m + 1) with (S (m + 1)) by lia. rewrite Nat.pow_succ_r'.
    replace (2 * (2 ^ (m + 1) * (g - h) + 1) - 1)
      with (2 * 2 ^ (m + 1) * (g - h) + 1) in Hp by nia.
    exact Hp.
Qed.

Lemma exit11 : forall z g y h v,
  Block z g y -> Pairs z -> h < g ->
  Sat v (g - h + 1) y -> wHd v = true ->
  Ready (us h (true :: true :: v)) /\ Ready (false :: false :: us h (true :: true :: v)).
Proof.
  intros z g y h v Hp He Ha Hs Hj.
  pose proof (Sat_shiftU _ _ _ _ h Hs Hj) as Hr.
  pose proof (Nat.mul_pos_pos (2 ^ (h + 1)) (g - h) (pow2_pos (h + 1)) ltac:(lia)).
  split.
  - exists (2 ^ (h + 1) * (g - h) + 1), (zeros h (true :: y)).
    split; [exact Hr | split; [lia |]].
    apply (Fit_up _ (2 ^ (h + 1) * (g - h) - 1));
      [exact (exitFit z g y h h Hp He ltac:(lia) ltac:(lia)) | lia].
  - pose proof (sat_p0 false Hr) as Hu.
    assert (Heq : wHd (us h (true :: true :: v)) = true) by (destruct h; reflexivity).
    rewrite Heq in Hu. simpl Bool.eqb in Hu. rewrite <- zs in Hu.
    exists (2 * (2 ^ (h + 1) * (g - h) + 1)), (zeros (S h) (true :: y)).
    split; [exact Hu | split; [lia |]].
    apply (Fit_up _ (2 ^ (S h + 1) * (g - h) - 1)).
    + exact (exitFit z g y h (S h) Hp He ltac:(lia) ltac:(lia)).
    + replace (S h + 1) with (S (h + 1)) by lia. rewrite Nat.pow_succ_r'. nia.
Qed.

Definition Target (x : Form) : Prop := exists y, Rel x y /\ Inv y.

Lemma trgAux : forall x n u t b,
  Rel x (outlet n u) -> Sat u t b ->
  1 <= n + (t - 1) -> Fit b (n + (t - 1)) -> Target x.
Proof.
  intros x n u t b Hr Hs Hq Hf.
  exists (fX (n + (t - 1)) b). split.
  - destruct (stepX n u b t Hs) as [He | He].
    + rewrite <- He. exact Hr.
    + exact (rel_trans _ _ _ Hr He).
  - exists (n + (t - 1)), b. split; [reflexivity | split; [exact Hq | exact Hf]].
Qed.

Lemma trgReady : forall x n u, Rel x (outlet n u) -> Ready u -> Target x.
Proof.
  intros x n u Hr [t [b [Hs [Hk Hf]]]].
  exact (trgAux x n u t b Hr Hs ltac:(lia) (Fit_up b (t - 1) (n + (t - 1)) Hf ltac:(lia))).
Qed.

Lemma trgEven : forall x n u,
  Rel x (outlet n u) -> u <> [] -> length u mod 2 = 0 ->
  (n > 0 \/ wHd u = false) -> Target x.
Proof.
  intros x n u Hr Hne Hev Hfirst.
  destruct (makeSat u Hne) as [t [b Hs]].
  destruct (Sat_even _ _ _ Hs Hev) as [Hl [Hu1 Hu2]].
  assert (Hv : 2 * fN b < n + (t - 1)).
  { destruct Hfirst as [Hw | Hw]; [lia | specialize (Hu2 Hw); lia]. }
  pose proof (npos b).
  exact (trgAux _ _ _ _ _ Hr Hs ltac:(lia) (quickFit _ _ Hl Hv)).
Qed.

Lemma trgC : forall x u, Rel x (fC u) -> Ready u -> Target x.
Proof.
  intros x u Hr Hp.
  apply (trgReady x 0 u); [| exact Hp].
  exact (rel_trans _ _ _ Hr (rel_trans _ _ _ (law_cb u) (raw0 0 u))).
Qed.

Lemma ddZ : forall k w u, dd (zeros k w) u = ds k (dd w u).
Proof.
  induction k as [| k IH]; intros w u; [reflexivity |].
  rewrite zs. simpl dd. rewrite IH. reflexivity.
Qed.

Lemma initialZeros : forall s,
  (exists k, s = zeros k []) \/ (exists k c, s = zeros k (true :: c)).
Proof.
  induction s as [| a v IH].
  - left. exists 0. reflexivity.
  - destruct a.
    + right. exists 0, v. reflexivity.
    + destruct IH as [[k ->] | [k [c ->]]].
      * left. exists (S k). reflexivity.
      * right. exists (S k), c. reflexivity.
Qed.

Lemma trgD : forall x s Y,
  Rel x (fD (dd s Y)) -> Ready Y ->
  (exists w, Y = false :: true :: true :: true :: true :: w) ->
  length Y mod 2 = 1 ->
  Target x.
Proof.
  intros x s Y Hr Hp [w ->] HoddY.
  assert (Hne : dd s (false :: true :: true :: true :: true :: w) <> [])
    by (destruct s; discriminate).
  pose proof (rel_trans _ _ _ Hr (law_db _ Hne)) as Hr'.
  destruct (initialZeros s) as [[k ->] | [k [c ->]]].
  - rewrite ddZ, ojoin in Hr'. simpl dd in Hr'. rewrite push_us in Hr'.
    apply (trgEven x (S k) (true :: true :: w) Hr' ltac:(discriminate)).
    + simpl length in HoddY |- *.
      replace (S (S (S (S (S (length w)))))) with (S (length w) + 2 * 2) in HoddY by lia.
      rewrite Nat.Div0.mod_add in HoddY.
      replace (S (S (length w))) with (length w + 1 * 2) by lia.
      rewrite Nat.Div0.mod_add.
      pose proof (Nat.mod_upper_bound (length w) 2 ltac:(lia)).
      destruct (Nat.eq_dec (length w mod 2) 0) as [Hw0 | Hw1]; [exact Hw0 |].
      assert (Hw1' : length w mod 2 = 1) by lia.
      pose proof (Nat.div_mod (length w) 2 ltac:(lia)).
      replace (S (length w)) with ((length w / 2 + 1) * 2) in HoddY by lia.
      rewrite Nat.Div0.mod_mul in HoddY. discriminate.
    + left. lia.
  - rewrite ddZ, ojoin in Hr'. simpl dd in Hr'. rewrite push_us in Hr'.
    apply (trgReady x (S k) (dd c (false :: true :: true :: true :: true :: w))).
    + exact (rel_trans _ _ _ Hr' (raw0 (S k) _)).
    + exact (Ready_ddPad _ c Hp eq_refl).
Qed.

Lemma ds_len : forall n v, length (ds n v) = 2 * n + length v.
Proof. induction n as [| n IH]; intro v; simpl; [reflexivity | rewrite IH; lia]. Qed.

Lemma trgArm : forall x n v,
  1 <= n -> Rel x (arm n v) -> length v mod 2 = 1 -> Target x.
Proof.
  intros x [| k] v Ha Hr HoddV; [lia |].
  assert (Hne : ds (S k) (true :: v) <> []) by discriminate.
  unfold arm in Hr. simpl (S k - 1) in Hr. rewrite Nat.sub_0_r in Hr.
  pose proof (rel_trans _ _ _ Hr (law_ab _)) as Hbase.
  pose proof (Local_blank _ _ (Local_tr _ _ _ (Local_prepend _ _ wU (q_0 (S k) v)) (law_ud _ Hne))) as Hstep.
  pose proof (rel_trans _ _ _ Hbase Hstep) as Hq.
  pose proof (rel_trans _ _ _ Hq (rel_trans _ _ _ (law_cb _) (raw0 0 _))) as Hp.
  apply (trgEven x 0 (ds (S k) (true :: v)) Hp Hne).
  - rewrite ds_len. simpl length.
    pose proof (Nat.div_mod (length v) 2 ltac:(lia)).
    replace (2 * S k + S (length v)) with ((S k + length v / 2 + 1) * 2) by lia.
    rewrite Nat.Div0.mod_mul. reflexivity.
  - right. reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* Upper exits (Upper.lean)                                            *)
(* ------------------------------------------------------------------ *)

Definition incTail (n : nat) (w : W) : W := us n (false :: w).
Definition marker  (n : nat) (w : W) : W := us n (true :: true :: w).
Definition fromRun (s : W) (h : nat) (z : W) : Form := wB s ◁ arm h (wI z).

Record Upper (h : nat) (z v d : W) : Prop := mkUpper {
  u_exit1  : Local (wP true ◁ arm h (wI z)) (fC (false :: incTail h d));
  u_exit00 : Local (wP false ◁ wP false ◁ arm h (wI z)) (fC (false :: incTail (S h) d));
  u_exit10 : Local (wP true ◁ wP false ◁ arm h (wI z)) (fC (false :: false :: marker h v));
  u_exit0  : Local (wP false ◁ arm h (wI z)) (fC (marker h v));
  u_rd1    : Ready (false :: incTail h d);
  u_rd00   : Ready (false :: incTail (S h) d);
  u_rd10   : Ready (false :: false :: marker h v);
  u_rd0    : Ready (marker h v)
}.

Lemma pushUd : forall h u v,
  Local (wP true ◁ fQ v) (fD (false :: false :: u)) ->
  Local (wU ◁ outlet h v) (fC (false :: incTail h u)).
Proof.
  intros h u v Hq.
  pose proof (q_11 h v u Hq) as Hp. rewrite zjoin in Hp.
  exact (Local_tr _ _ _ (Local_prepend _ _ wU Hp) (law_ud (false :: us h (false :: u)) ltac:(discriminate))).
Qed.

Lemma armL1 : forall h v, 1 <= h -> Local (wL true ◁ arm h v) (wU ◁ outlet h v).
Proof.
  intros [| k] v He; [lia |].
  unfold arm. simpl (S k - 1). rewrite Nat.sub_0_r.
  exact (Local_tr _ _ _ (law_la1 _) (Local_prepend _ _ wU (jump (S k) v))).
Qed.

Lemma armL0 : forall h v, 1 <= h -> Local (wL false ◁ arm h v) (fC (marker h v)).
Proof.
  intros [| k] v He; [lia |].
  assert (Hne : ds (S k) (true :: v) <> []) by discriminate.
  pose proof (Local_tr _ _ _ (Local_prepend _ _ _ (q_0 (S k) v)) (law_ldu _ Hne)) as Hp.
  rewrite ojoin in Hp.
  unfold arm. simpl (S k - 1). rewrite Nat.sub_0_r.
  exact (Local_tr _ _ _ (law_la0 _) Hp).
Qed.

Lemma upper : forall z g y h,
  Block z g y -> Pairs z -> 1 <= h -> h < g -> h mod 2 = 0 ->
  exists v d, Upper h z v d /\ Sat d (g - h) y.
Proof.
  intros z g y h Hp He Ha Hk Ht.
  destruct (evalX _ _ _ h Hp Ha ltac:(lia)) as [v [Hsv Hqv]].
  replace (g + 1 - h) with (g - h + 1) in Hsv by lia.
  destruct (Sat_next _ _ _ Hsv ltac:(lia)) as [d [Hsd Hqd]].
  replace (g - h + 1 - 1) with (g - h) in Hsd by lia.
  pose proof (Block_rem _ _ _ Hp) as Hrem.
  assert (Hgh0 : (g - h) mod 2 = 0).
  { pose proof (Nat.div_mod g 2 ltac:(lia)).
    pose proof (Nat.div_mod h 2 ltac:(lia)).
    replace (g - h) with ((g / 2 - h / 2) * 2) by lia.
    rewrite Nat.Div0.mod_mul. reflexivity. }
  assert (Hgh1 : (g - h + 1) mod 2 = 1).
  { pose proof (Nat.div_mod g 2 ltac:(lia)).
    pose proof (Nat.div_mod h 2 ltac:(lia)).
    replace (g - h + 1) with (1 + (g / 2 - h / 2) * 2) by lia.
    rewrite Nat.Div0.mod_add. reflexivity. }
  pose proof (Sat_front _ _ _ Hsd Hgh0) as Hvd.
  pose proof (Sat_front' _ _ _ Hsv Hgh1) as Hvi.
  destruct (exit11 _ _ _ _ _ Hp He Hk Hsv Hvi) as [Hw Hww].
  assert (Hr : forall j, Local (wP j ◁ arm h (wI z)) (wL j ◁ arm h v)).
  { intro j. exact (Local_tr _ _ _ (armStep h (wI z) j Ha) (Local_prepend _ _ _ Hqv)). }
  pose proof (Local_tr _ _ _ (Hr false) (armL0 h v Ha)) as Hr0.
  pose proof (Local_tr _ _ _ (Local_tr _ _ _ (Hr true) (armL1 h v Ha)) (pushUd h d v (Hqd true))) as Hr1.
  pose proof (Local_tr _ _ _ (Local_prepend _ _ (wP true) Hr0) (law_pc1 _)) as Hr10.
  pose proof (Local_tr _ _ _ (Local_tr _ _ _ (Local_prepend _ _ (wP false) Hr0) (law_pc0 _))
                (pushUd (S h) d v (Hqd true))) as Hr00.
  exists v, d. split; [| exact Hsd].
  exact (mkUpper h z v d Hr1 Hr00 Hr10 Hr0
    (exit0 _ _ _ h h d Hp He Hk ltac:(lia) ltac:(lia) Hsd Hvd)
    (exit0 _ _ _ h (S h) d Hp He Hk ltac:(lia) ltac:(lia) Hsd Hvd)
    Hww Hw).
Qed.

Lemma padPath : forall x u s,
  Local x (fC (false :: u)) -> Local (wB s ◁ x) (fC (false :: ee s u)).
Proof.
  intros x u s Hq. induction s as [| j s IH].
  - exact Hq.
  - rewrite bcons.
    exact (Local_tr _ _ _ (Local_prepend _ _ (wP j) IH) (law_pc j _)).
Qed.

Lemma strip : forall w : W, w <> [] -> exists p a, w = p ++ [a].
Proof.
  induction w as [| j w IH]; intro Hl; [contradiction |].
  destruct w as [| k w'].
  - exists ([] : W), j. reflexivity.
  - destruct (IH ltac:(discriminate)) as [p [a ->]].
    exists (j :: p), a. reflexivity.
Qed.

Lemma end1 : forall p x j, wB (p ++ [j]) ◁ x = wB p ◁ wP j ◁ x.
Proof. intros p x j. rewrite blockJ, bcons. reflexivity. Qed.

Lemma end2 : forall p x j k, wB (p ++ [j; k]) ◁ x = wB p ◁ wP j ◁ wP k ◁ x.
Proof. intros p x j k. rewrite blockJ, bcons, (bcons k []). reflexivity. Qed.

Lemma Upper_weak : forall h z v u s,
  Upper h z v u -> s <> [] ->
  exists Y, Local (fromRun s h z) (fC Y) /\ Ready Y.
Proof.
  intros h z v u s Hp Hl.
  destruct (strip _ Hl) as [a [b ->]].
  unfold fromRun.
  destruct b.
  - rewrite end1. exists (false :: ee a (incTail h u)).
    split; [exact (padPath _ _ a (u_exit1 _ _ _ _ Hp)) | exact (Ready_eePad _ a (u_rd1 _ _ _ _ Hp))].
  - destruct a as [| a0 a'].
    + simpl. exists (marker h v).
      split; [exact (u_exit0 _ _ _ _ Hp) | exact (u_rd0 _ _ _ _ Hp)].
    + destruct (strip (a0 :: a') ltac:(discriminate)) as [s0 [j ->]].
      rewrite <- app_assoc. change ([j] ++ [false]) with [j; false].
      rewrite end2.
      destruct j.
      * exists (false :: ee s0 (false :: marker h v)).
        split; [exact (padPath _ _ s0 (u_exit10 _ _ _ _ Hp)) | exact (Ready_eePad _ s0 (u_rd10 _ _ _ _ Hp))].
      * exists (false :: ee s0 (incTail (S h) u)).
        split; [exact (padPath _ _ s0 (u_exit00 _ _ _ _ Hp)) | exact (Ready_eePad _ s0 (u_rd00 _ _ _ _ Hp))].
Qed.

Definition Hard (s : W) : Prop :=
  exists p : W, s = (false :: false :: p) ++ [true] \/ s = (false :: false :: p) ++ [false; false].

Definition Dark (Y : W) : Prop :=
  Ready Y /\ (exists w, Y = false :: true :: true :: true :: true :: w) /\ length Y mod 2 = 1.

Lemma ee_len : forall p w, length (ee p w) = 2 * length p + length w.
Proof. induction p as [| a p IH]; intro w; simpl; [reflexivity | rewrite IH; lia]. Qed.

Lemma us_len : forall n w, length (us n w) = 2 * n + length w.
Proof. induction n as [| n IH]; intro w; simpl; [reflexivity | rewrite IH; lia]. Qed.

Lemma Dark_intro : forall h u p,
  Ready (false :: incTail h u) -> length u mod 2 = 1 ->
  Dark (false :: ee (false :: false :: p) (incTail h u)).
Proof.
  intros h u p Hr Hv.
  split; [exact (Ready_eePad _ _ Hr) |].
  split; [exists (ee p (incTail h u)); reflexivity |].
  pose proof (Nat.div_mod (length u) 2 ltac:(lia)).
  replace (length (false :: ee (false :: false :: p) (incTail h u)))
    with (1 + (length p + h + length u / 2 + 3) * 2)
    by (unfold incTail; simpl length; rewrite ee_len, us_len; simpl length; lia).
  rewrite Nat.Div0.mod_add. reflexivity.
Qed.

Lemma Upper_strong : forall h z v u s,
  Upper h z v u -> Hard s -> length u mod 2 = 1 ->
  exists Y, Local (fromRun s h z) (fC Y) /\ Dark Y.
Proof.
  intros h z v u s Hp [w [-> | ->]] Hr; unfold fromRun.
  - rewrite end1.
    exists (false :: ee (false :: false :: w) (incTail h u)).
    split; [exact (padPath _ _ _ (u_exit1 _ _ _ _ Hp)) | exact (Dark_intro _ _ _ (u_rd1 _ _ _ _ Hp) Hr)].
  - rewrite end2.
    exists (false :: ee (false :: false :: w) (incTail (S h) u)).
    split; [exact (padPath _ _ _ (u_exit00 _ _ _ _ Hp)) | exact (Dark_intro _ _ _ (u_rd00 _ _ _ _ Hp) Hr)].
Qed.

(* ------------------------------------------------------------------ *)
(* Closure (Closure.lean, made 100% constructive via splitB)           *)
(* ------------------------------------------------------------------ *)

Lemma hardZ : forall n, 4 <= n -> Hard (zeros n []).
Proof.
  intros n Hq.
  set (j := n - 4).
  exists (zeros j []). right.
  replace n with (2 + (j + 2)) by lia.
  rewrite !zeros_add. unfold zeros. simpl.
  rewrite app_nil_r. reflexivity.
Qed.

Definition badprefix (n : nat) (w : W) (r : nat) : W :=
  zeros n (true :: w) ++ zeros r [].

Lemma badne : forall n r w, badprefix n w r <> [].
Proof.
  intros n r w H. unfold badprefix in H.
  apply app_eq_nil in H. exact (endneq _ _ _ (proj1 H)).
Qed.

Lemma hardBad : forall n r w,
  2 <= n -> r mod 2 = 0 -> (w = [] \/ Last w) -> Hard (badprefix n w r).
Proof.
  intros n r w Hq He Hl.
  set (j := n - 2).
  assert (Hn : n = S (S j)) by lia.
  unfold badprefix. rewrite Hn.
  destruct r as [| [| k]].
  - rewrite z0, app_nil_r, !zs.
    destruct Hl as [-> | [p ->]].
    + exists (zeros j []). left. cbn [app]. rewrite zeros_app. reflexivity.
    + exists (zeros j (true :: p)). left. cbn [app]. rewrite zeros_app. reflexivity.
  - simpl in He. discriminate.
  - exists (zeros j (true :: w) ++ zeros k []). right.
    replace (zeros (S (S k)) []) with (zeros k [] ++ [false; false]).
    + rewrite !zs. cbn [app]. rewrite app_assoc. reflexivity.
    + replace (S (S k)) with (k + 2) by lia.
      rewrite zeros_add, zeros_app. reflexivity.
Qed.

Lemma cutZeros : forall n h w, h <= n -> zeros n w = zeros (n - h) [] ++ zeros h w.
Proof.
  intros n h w Hk. rewrite zeros_app, app_nil_l, <- zeros_add.
  replace (n - h + h) with n by lia. reflexivity.
Qed.

Lemma overshoot : forall y h z n,
  Block y h z -> h < n -> Local (fX n y) (fromRun (zeros (n - h) []) h z).
Proof.
  intros y h z n Hp Hq.
  pose proof (pushX n y) as Ha.
  rewrite (cutZeros n h _ ltac:(lia)), blockJ in Ha.
  exact (Local_tr _ _ _ Ha (Local_prepend _ _ _ (critical _ _ _ Hp))).
Qed.

Lemma invalid : forall y h z r w a,
  Block y h z -> h <= r ->
  Local (fX a (w ++ zeros r (true :: y))) (fromRun (badprefix a w (r - h)) h z).
Proof.
  intros y h z r w a Hp Hq.
  pose proof (pushX a (w ++ zeros r (true :: y))) as Hu.
  assert (He : zeros a (true :: (w ++ zeros r (true :: y))) =
               badprefix a w (r - h) ++ zeros h (true :: y)).
  { unfold badprefix. rewrite <- app_assoc, <- (cutZeros r h _ Hq), zeros_app. reflexivity. }
  rewrite He, blockJ in Hu.
  exact (Local_tr _ _ _ Hu (Local_prepend _ _ _ (critical _ _ _ Hp))).
Qed.

Lemma stableExit : forall y h z s,
  Block y h z -> Pairs y -> Hard s ->
  exists Y, Local (fromRun s h z) (fC Y) /\ Dark Y.
Proof.
  intros y h z s Hp He Hl.
  pose proof (proj2 (Block_stable _ _ _ Hp He)) as Hq.
  pose proof (npos y).
  pose proof (Block_low _ _ _ Hp).
  destruct (upper _ _ _ h Hq (Block_pairs _ _ _ Hp) ltac:(lia) ltac:(lia) (Block_rem _ _ _ Hp))
    as [v [d [Hm Hr]]].
  assert (Hk : h + 6 * fN y - h <= 2 * fN (z ++ [true])).
  { rewrite (Block_N _ _ _ Hq), (Block_N _ _ _ Hp). lia. }
  exact (Upper_strong _ _ _ _ _ Hm Hl (Sat_odd _ _ _ Hr Hk)).
Qed.

Lemma lower : forall y h z,
  Block y h z -> (forall g u, Block z g u -> g < h) ->
  exists Y, Local (fX h z) (fC Y) /\ Dark Y.
Proof.
  intros y h z Hp Hk.
  destruct (splitB z (or_intror (Block_last _ _ _ Hp)))
    as [[g [w Hv]] | [a [r [c [t [u [He [Hl [Hj [Hm Hd]]]]]]]]]].
  - pose proof (Hk _ _ Hv) as Hsmaller.
    assert (Hyne : y <> []).
    { intro Hy. subst y.
      destruct (Block_unique _ _ _ _ _ Hp blk_emp) as [-> _].
      pose proof (Block_low _ _ _ Hv). lia. }
    pose proof (proj2 (proj2 (Block_min4 _ _ _ Hp)) Hyne) as Hh4.
    pose proof (proj2 (proj2 (Block_min4 _ _ _ Hv)) (Last_nz _ (Block_last _ _ _ Hp))) as Hg4.
    assert (Hdiff : 4 <= h - g).
    { pose proof (Nat.div_mod h 4 ltac:(lia)).
      pose proof (Nat.div_mod g 4 ltac:(lia)). lia. }
    destruct (stableExit _ _ _ _ Hv (Block_pairs _ _ _ Hp) (hardZ (h - g) Hdiff)) as [Y [Hr Hq]].
    exists Y. split; [exact (Local_tr _ _ _ (overshoot _ _ _ _ Hv Hsmaller) Hr) | exact Hq].
  - destruct (Hd (Block_pairs _ _ _ Hp)) as [Hcp Hev].
    pose proof (Block_low _ _ _ Hp).
    pose proof (Block_rem _ _ _ Hj).
    assert (Hrt : (r - t) mod 2 = 0).
    { pose proof (Nat.div_mod r 2 ltac:(lia)).
      pose proof (Nat.div_mod t 2 ltac:(lia)).
      replace (r - t) with ((r / 2 - t / 2) * 2) by lia.
      rewrite Nat.Div0.mod_mul. reflexivity. }
    destruct (stableExit _ _ _ _ Hj Hcp (hardBad h (r - t) a ltac:(lia) Hrt Hl)) as [Y [Hr' Hq]].
    rewrite He.
    exists Y. split; [exact (Local_tr _ _ _ (invalid c t u r a h Hj Hm) Hr') | exact Hq].
Qed.

Lemma carryD : forall x y s,
  Local x (fD y) -> y <> [] -> Local (wB s ◁ x) (fD (dd s y)).
Proof.
  intros x y s Hp He. induction s as [| j s IH].
  - exact Hp.
  - rewrite bcons.
    assert (Hk : dd s y <> []) by (destruct s; simpl; [exact He | discriminate]).
    exact (Local_tr _ _ _ (Local_prepend _ _ (wP j) IH) (law_pd j _ Hk)).
Qed.

Lemma dd_snoc : forall s j Y, dd (s ++ [j]) Y = dd s (false :: negb j :: Y).
Proof.
  induction s as [| a s IH]; intros j Y; [reflexivity |].
  simpl. rewrite IH. reflexivity.
Qed.

Lemma lowerD : forall y h z s,
  Block y h z -> (forall g u, Block z g u -> g < h) -> s <> [] ->
  exists Y, Local (fromRun s h z) (fD (dd s Y)) /\ Dark Y.
Proof.
  intros y h z s Hp Hk Hl.
  destruct (lower _ _ _ Hp Hk) as [Y [Hr Hq]].
  destruct (strip _ Hl) as [a [j ->]].
  pose proof (Block_low _ _ _ Hp).
  pose proof (Local_tr _ _ _ (Local_tr _ _ _ (armStep h (wI z) j ltac:(lia)) (Local_prepend _ _ _ Hr))
                (law_lc j _)) as Hf.
  exists Y. split; [| exact Hq].
  unfold fromRun. rewrite end1, dd_snoc.
  exact (carryD _ (false :: negb j :: Y) a Hf ltac:(discriminate)).
Qed.

Lemma no_block_after_fail : forall p r y t u g w,
  Block y t u -> t <= r -> ~ Block (p ++ zeros r (true :: y)) g w.
Proof.
  intros p r y t u g w Hy Htr Hb.
  destruct (Block_dropAll _ _ _ _ Hb) as [g' [w' [Hb' _]]].
  destruct (Block_inv _ _ _ _ Hb') as [t' [u' [Hy' [Hrlt _]]]].
  destruct (Block_unique _ _ _ _ _ Hy Hy') as [-> _].
  lia.
Qed.

Lemma resolve : forall x y h z s,
  Block y h z -> s <> [] -> Local x (fromRun s h z) -> Target x.
Proof.
  intros x y h z s Hp Hl Hq.
  destruct (splitB z (or_intror (Block_last _ _ _ Hp)))
    as [[g [w Hz]] | [p0 [r0 [y0 [t0 [u0 [He [_ [Hy0 [Htr _]]]]]]]]]].
  - destruct (lt_dec h g) as [Hlt | Hnlt].
    + pose proof (Block_low _ _ _ Hp).
      destruct (upper _ _ _ h Hz (Block_pairs _ _ _ Hp) ltac:(lia) Hlt (Block_rem _ _ _ Hp))
        as [v [d [Hj _]]].
      destruct (Upper_weak _ _ _ _ _ Hj Hl) as [Y [Hr Ht]].
      exact (trgC _ _ (Local_blank _ _ (Local_tr _ _ _ Hq Hr)) Ht).
    + assert (Hk : forall g' u', Block z g' u' -> g' < h).
      { intros g' u' Hz'.
        destruct (Block_unique _ _ _ _ _ Hz' Hz) as [-> _].
        pose proof (Block_change _ _ _ _ _ Hp Hz). lia. }
      destruct (lowerD _ _ _ _ Hp Hk Hl) as [Y [Hr [Ht1 [Ht2 Ht3]]]].
      exact (trgD _ _ _ (Local_blank _ _ (Local_tr _ _ _ Hq Hr)) Ht1 Ht2 Ht3).
  - assert (Hk : forall g' u', Block z g' u' -> g' < h).
    { intros g' u' Hz'. rewrite He in Hz'.
      exfalso. exact (no_block_after_fail _ _ _ _ _ _ _ Hy0 Htr Hz'). }
    destruct (lowerD _ _ _ _ Hp Hk Hl) as [Y [Hr [Ht1 [Ht2 Ht3]]]].
    exact (trgD _ _ _ (Local_blank _ _ (Local_tr _ _ _ Hq Hr)) Ht1 Ht2 Ht3).
Qed.

Theorem closure : forall x, Inv x -> exists y, Rel x y /\ Inv y.
Proof.
  intros x [a [b [-> [Hq Hf]]]].
  destruct (splitB b (or_intror (proj1 Hf)))
    as [[h [z Hp]] | [w [r [y [h [z [-> [_ [Hp [Hm _]]]]]]]]]].
  - destruct (le_lt_dec a h) as [Hk | Hgt].
    + destruct (evalX _ _ _ a Hp Hq Hk) as [v [Hsv Hrv]].
      assert (Hl : h + 1 - a <= 2 * fN z).
      { rewrite (Block_N _ _ _ Hp). pose proof (proj2 Hf _ _ Hp). lia. }
      exact (trgArm _ _ _ Hq (Local_blank _ _ Hrv) (Sat_odd _ _ _ Hsv Hl)).
    + assert (Hl : zeros (a - h) [] <> []).
      { unfold zeros. destruct (a - h) eqn:E; [lia | discriminate]. }
      exact (resolve _ _ _ _ _ Hp Hl (overshoot _ _ _ _ Hp Hgt)).
  - exact (resolve _ _ _ _ _ Hp (badne a (r - h) w) (invalid y h z r w a Hp Hm)).
Qed.

Theorem inv_nonhalt : forall x, Inv x -> ~ halts tm (render x).
Proof.
  intros x Hinv.
  apply (progress_nonhalt_cond tm Form x render Inv); [exact closure | exact Hinv].
Qed.

Lemma oneFit : forall n, 5 <= n -> Fit [true] n.
Proof.
  intros n Hn. split; [exists ([] : W); reflexivity |].
  intros t z Hp.
  pose proof (blk_run 0 blk_emp ltac:(lia)) as Hq.
  destruct (Block_unique _ _ _ _ _ Hp Hq) as [-> _].
  simpl. lia.
Qed.

(* ------------------------------------------------------------------ *)
(* Blank-tape entrance for 1RB---_0RC0LA_1LD0RB_1LE0RF_1LF1LC_1LB0LD   *)
(* ------------------------------------------------------------------ *)

Fixpoint tail_list (w : W) : list Sym :=
  match w with
  | [] => [1%sym]
  | b :: w' => symOf b :: 1%sym :: 1%sym :: tail_list w'
  end.

Lemma tail_stream_eq : forall w, tail_stream w = (tail_list w *> 0inf)%sym.
Proof.
  induction w as [| b w IH]; [reflexivity | simpl; rewrite IH; reflexivity].
Qed.

Lemma render_fQ_cconfig : forall b w,
  render (fQ (b :: w)) = cconfig_to_config ([], (1 :: 1 :: tail_list w)%sym, symOf b, C).
Proof.
  intros b w. unfold render, renderOver, locate, fQ. simpl.
  rewrite tail_stream_eq. reflexivity.
Qed.

Definition x59 : Form := fX 6 [true].

Lemma x59_inv : Inv x59.
Proof.
  exists 6, [true]. split; [reflexivity | split; [lia | apply oneFit; lia]].
Qed.

Lemma entry59 : c0 -[ tm ]->* render x59.
Proof.
  rewrite c0_to_cconfig.
  unfold x59, fX; simpl us; simpl wI.
  rewrite render_fQ_cconfig.
  apply cconfig_evstep_dec_spec with (n := 1000).
  vm_compute. reflexivity.
Qed.

End SOBC.

Theorem nonhalt : ~ halts tm c0.
Proof.
  eapply multistep_nonhalt.
  - exact SOBC.entry59.
  - exact (SOBC.inv_nonhalt SOBC.x59 SOBC.x59_inv).
Qed.
