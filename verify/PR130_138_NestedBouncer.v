(* BB6 holdout 112769.  The arithmetic invariant comes from PR #130
   (fractal-geometry-explorer); the sweeps use BusyCoq's ES_v3 and standard shift rules. *)
From BusyCoq Require Import Individual62 ES_v3.
Require Import List Lia PeanoNat NArith String Ascii.
Import ListNotations.
Set Default Goal Selector "!".
Open Scope nat_scope.
Module TM1.
Fixpoint bits (s : string) : list sym :=
  match s with
  | EmptyString => []
  | String b s => (if Ascii.eqb b "1"%char then S1 else S0) :: bits s
  end.
Local Ltac es_v3_TL ::= constr:(N.to_nat 1200).

Definition tm := Eval compute in (TM_from_str "1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB---").

Notation "c --> c'" := (c -[ tm ]-> c') (at level 40).
Notation "c -->* c'" := (c -[ tm ]->* c') (at level 40).
Notation "c -->+ c'" := (c -[ tm ]->+ c') (at level 40).

Notation Tape := (Stream sym).
Notation blank := (const S0).

Lemma lpow_side_add a b (w : list sym) (s : Tape) :
  w^^(a + b) *> s = w^^a *> w^^b *> s.
Proof. now rewrite lpow_add, Str_app_assoc. Qed.

Lemma lpow_side_rotate n (x y y' : list sym) :
  x ++ y = y' ++ x -> forall s : Tape, x *> y^^n *> s = y'^^n *> x *> s.
Proof.
  intros H. induction n as [| n IH]; intros s.
  - reflexivity.
  - cbn [lpow]. rewrite !Str_app_assoc, <- IH.
    now rewrite <- (Str_app_assoc x), H, Str_app_assoc.
Qed.

(** ** Runs *)

Lemma run_ev : forall n c c', multistep_c tm n c = Some c' -> c -->* c'.
Proof. intros n c c' H. apply evstep_c_spec. eauto. Qed.

Lemma run_pg : forall n c c', multistep_c tm (S n) c = Some c' -> c -->+ c'.
Proof.
  intros n c c' H. apply multistep_c_spec in H. inversion H; subst.
  eapply progress_intro; [eassumption |]. apply evstep_c_spec. exists n. apply multistep_c_spec. assumption.
Qed.

(** Checked by computation: [run n] proves [c -->* c'] and [run1 n] proves [c -->+ c'] for an [n]-step run. *)
Ltac run n := apply (run_ev n); vm_compute; reflexivity.
Ltac run1 n := apply (run_pg n); vm_compute; reflexivity.

Lemma ep : forall m c c', c -->* m -> m -->+ c' -> c -->+ c'.
Proof. intros. eapply evstep_progress_trans; eassumption. Qed.
Lemma pp : forall m c c', c -->+ m -> m -->+ c' -> c -->+ c'.
Proof. intros. eapply progress_trans; eassumption. Qed.
Lemma pg_ev : forall c c', c -->+ c' -> c -->* c'.
Proof. intros. apply progress_evstep. assumption. Qed.

(** ** Comparing configurations *)

Lemma pg_conv : forall c1 c2 c1' c2', c1 -->+ c2 -> c1 = c1' -> c2 = c2' -> c1' -->+ c2'.
Proof. intros. subst. assumption. Qed.
Lemma ev_conv : forall c1 c2 c1' c2', c1 -->* c2 -> c1 = c1' -> c2 = c2' -> c1' -->* c2'.
Proof. intros. subst. assumption. Qed.

(** Copies of a repeat's word at its inner end move to its outer end. *)
Lemma lpow_side_out1 : forall n a (s : Tape), [a]^^n *> a >> s = a >> [a]^^n *> s.
Proof. intros. exact (eq_sym (lpow_side_rotate n [a] [a] [a] eq_refl s)). Qed.
Lemma lpow_side_out2 : forall n a b (s : Tape), [a; b]^^n *> a >> b >> s = a >> b >> [a; b]^^n *> s.
Proof. intros. exact (eq_sym (lpow_side_rotate n [a; b] [a; b] [a; b] eq_refl s)). Qed.
Lemma lpow_side_out3 : forall n a b c (s : Tape), [a; b; c]^^n *> a >> b >> c >> s = a >> b >> c >> [a; b; c]^^n *> s.
Proof. intros. exact (eq_sym (lpow_side_rotate n [a; b; c] [a; b; c] [a; b; c] eq_refl s)). Qed.

(** A normal form for tapes: every count split at its sums ([lpow_side_add]), constant repeats unrolled, the rotations
    of the hint database [trot] applied, literal copies of a repeat's word moved to its outer end, and adjacent
    repeats of one word merged again. *)
Create HintDb trot.
Create HintDb tdefs.
Local Ltac es_v3_pre ::= autounfold with tdefs.
Lemma lpow_side_merge : forall a b w (s : Tape), w^^a *> w^^b *> s = w^^(a + b) *> s.
Proof. intros. symmetry. apply lpow_side_add. Qed.

Ltac tnorm :=
  autounfold with tdefs;
  repeat rewrite lpow_side_add;
  cbn [lpow app Str_app];
  repeat progress (try autorewrite with trot; rewrite ?lpow_side_out1, ?lpow_side_out2, ?lpow_side_out3);
  repeat rewrite lpow_side_merge.

Ltac teq := solve [tnorm; repeat (reflexivity || lia || f_equal)].

(** [conv H]: close [c1' -->+ c2'] (or [-->*]) with [H : c1 -->+ c2] (or [-->*]) when the configurations are
    equal up to [teq]. *)
Ltac conv H :=
  first
  [ exact H
  | eapply pg_conv; [exact H | teq | teq]
  | eapply ev_conv; [exact H | teq | teq]
  | eapply ev_conv; [exact (pg_ev _ _ H) | teq | teq] ].

(** [lia] with the facts [b = 2 * (b / 2) + b mod 2], [b mod 2 < 2] for every [b mod 2] around. *)
Ltac modlia :=
  repeat match goal with
  | |- context [?b mod 2] =>
    let r := fresh "r" in
    pose proof (Nat.div_mod_eq b 2); pose proof (Nat.mod_upper_bound b 2 ltac:(lia)); set (r := b mod 2) in *
  | H : context [?b mod 2] |- _ =>
    let r := fresh "r" in
    pose proof (Nat.div_mod_eq b 2); pose proof (Nat.mod_upper_bound b 2 ltac:(lia)); set (r := b mod 2) in *
  end; lia.

(** * The sweep configurations and the clean phase (port of [lean/Macro.lean])

    At the start of every sweep of the main regime the tape is

      0^∞ C> 0 1 0 (110)^p 1111 (110)^x 11100 (100)^y R

    ([cfg p (lv x y R)]): a counter [(110)^p], the marker [1111], the front level and the rest of the tape [R].
    One sweep turns three [100] into four [110]; a phase of [k] sweeps takes [(x, 3k + y)] to [(x + 4k, y)]. *)


Notation W := [1;1;0]%sym.
Notation V := [1;0;0]%sym.

(** A level [(110)^x 11100 (100)^y] in front of [R]. *)
Definition lv (x y : nat) (R : Tape) : Tape := W^^x *> [1;1;1;0;0]%sym *> V^^y *> R.

(** The sweep configuration [0^∞ C> 0 1 0 (110)^p 1111 T]. *)
Definition cfg (p : nat) (T : Tape) : Q * tape := blank {{C}}> ([0;1;0]%sym *> W^^p *> [1;1;1;1]%sym *> T).

#[export] Hint Unfold lv cfg : tdefs.

Lemma rot : forall n s, S1 >> S1 >> [0;1;1]%sym^^n *> s = W^^n *> S1 >> S1 >> s.
Proof. intros. exact (lpow_side_rotate n [1;1]%sym [0;1;1]%sym W eq_refl s). Qed.
#[export] Hint Rewrite rot : trot.
Lemma rotW1 : forall n s, S1 >> [1;0;1]%sym^^n *> s = W^^n *> S1 >> s.
Proof. intros. exact (lpow_side_rotate n [1]%sym [1;0;1]%sym W eq_refl s). Qed.
Lemma rotV2 : forall n s, S1 >> S0 >> [0;1;0]%sym^^n *> s = V^^n *> S1 >> S0 >> s.
Proof. intros. exact (lpow_side_rotate n [1;0]%sym [0;1;0]%sym V eq_refl s). Qed.
Lemma rotV1 : forall n s, S1 >> [0;0;1]%sym^^n *> s = V^^n *> S1 >> s.
Proof. intros. exact (lpow_side_rotate n [1]%sym [0;0;1]%sym V eq_refl s). Qed.
#[export] Hint Rewrite rotW1 rotV2 rotV1 : trot.

(** One sweep: three [100] become four [110]. *)
Lemma sweep : forall p x y R, cfg p (lv x (y + 3) R) -->+ cfg p (lv (x + 4) y R).
Proof.
  intros p x y R. destruct x as [| [| x]].
  - es' p y & R.
  - es' p y & R.
  - change (cfg p (lv (2 + x) (y + 3) R) -->+ cfg p (lv (2 + x + 4) y R)).
    es' p x y & R.
Qed.

(** A phase: [k] sweeps take [(x, 3k + y)] to [(x + 4k, y)]. *)
Lemma phase : forall p k x y R, cfg p (lv x (3 * k + y) R) -->* cfg p (lv (x + 4 * k) y R).
Proof.
  intros p k. induction k as [| k IH]; intros x y R.
  - rewrite Nat.add_0_r. apply evstep_refl.
  - eapply evstep_trans.
    + apply pg_ev. replace (3 * S k + y) with (3 * k + y + 3) by lia. apply sweep.
    + replace (x + 4 * S k) with (x + 4 + 4 * k) by lia. apply IH.
Qed.

(** Phase end with two [100] left: the front level is reset, the counter gains 2 and the next level ticks. *)
Lemma end2 : forall p x z w R,
  cfg p (lv (x + 2) 2 (lv (z + 2) (w + 2) R)) -->+ cfg (p + 2) (lv 0 (x + 4) (lv (z + 4) w R)).
Proof. intros p x z w R. es' p x z w & R. Qed.

(** Phase end with no [100] left. *)
Lemma end0 : forall p x z w R,
  cfg p (lv (x + 2) 0 (lv (z + 2) (w + 2) R)) -->+ cfg (p + 2) (lv 0 (x + 2) (lv (z + 4) w R)).
Proof. intros p x z w R. es' p x z w & R. Qed.

(** The configuration right after a phase that ends with one [100] left ([y = 1]). *)
Definition cfgOne (p X : nat) (T : Tape) : Q * tape :=
  blank {{C}}> ([0;1;0]%sym *> W^^(p + 1) *> [1;0;1;1;1;1]%sym *> V^^X *> T).
#[export] Hint Unfold cfgOne : tdefs.

(** Phase end with one [100] left: the start of the [y = 1] regime. *)
Lemma end1 : forall p x z w R,
  cfg p (lv (x + 2) 1 (lv (z + 2) (w + 4) R)) -->+ cfgOne p (x + 4) (lv (z + 4) (w + 2) R).
Proof. intros p x z w R. es' p x z w & R. Qed.

(** What the converted front leaves behind after [oneCounter]: [(110)^2 11110 (110)^3 11 (100)^(X+2)]. *)
Definition twin (X : nat) (R : Tape) : Tape :=
  W^^2 *> [1;1;1;1;0]%sym *> W^^3 *> [1;1]%sym *> V^^(X + 2) *> R.
#[export] Hint Unfold twin : tdefs.

(** The second part of the [y = 1] regime: the counter becomes a new front of [p + 1] with an empty counter. *)
Lemma oneCounter : forall p X R, cfgOne p (X + 6) R -->+ cfg 0 (lv 0 (p + 1) (twin X R)).
Proof. intros p X R. es' p X & R. Qed.

(** The pieces of a carry (gen_carry.py), generated by gen/gen_coq.py *)


(** Right pass over a level (c + 6, 0). *)
Lemma rp0 (c : nat) (X R : Tape) :
  (X) {{A}}> ([1;1;0]%sym^^(6 + c) *> [1;1]%sym *> R) -->+
  ([0;1;0;0]%sym *> [1;0;0]%sym^^(5 + c) *> [0]%sym *> X) {{A}}> (R).
Proof. es' c & X R. Qed.

(** Right pass over a level (c + 6, 1). *)
Lemma rp1 (c : nat) (X R : Tape) :
  (X) {{A}}> ([1;1;0]%sym^^(6 + c) *> [1;1;1;0;0]%sym *> R) -->+
  ([0;1;0;0;1;0]%sym *> [0;1;0]%sym^^(5 + c) *> [0;1]%sym *> X) {{A}}> (R).
Proof. es' c & X R. Qed.

(* The two right sweeps and three left returns across a run of digits. *)
Lemma scanA0 n (X R : Tape) :
  X {{A}}> [1;0;1]%sym^^n *> R -->* [1;0;0]%sym^^n *> X {{A}}> R.
Proof. es' n & X R. Qed.

Lemma scanA1 n (X R : Tape) :
  X {{A}}> [0;1;1]%sym^^n *> R -->* [0;1;0]%sym^^n *> X {{A}}> R.
Proof. es' n & X R. Qed.

Lemma scanB n (X R : Tape) :
  [1;0;0]%sym^^n *> X {{B}}> [0]%sym *> R -->* X {{B}}> [0]%sym *> [0;1;1]%sym^^n *> R.
Proof.
  change (([0]%sym *> V^^n *> X) <{{B}} R -->* ([0]%sym *> X) <{{B}} [0;1;1]%sym^^n *> R).
  cbn [Str_app]. rewrite (lpow_unrotate_3 n S0 S1 S0).
  apply (shift_rule_L []). intros l r. es' & l r.
Qed.

Lemma scanC n (X R : Tape) :
  [0;0;1]%sym^^n *> X {{C}}> [1]%sym *> R -->* X {{C}}> [1]%sym *> [1;0;1]%sym^^n *> R.
Proof.
  change (([1]%sym *> [0;0;1]%sym^^n *> X) <{{C}} R -->* ([1]%sym *> X) <{{C}} [1;0;1]%sym^^n *> R).
  cbn [Str_app]. rewrite (lpow_unrotate_3 n S1 S0 S0).
  apply (shift_rule_L []). intros l r. es' & l r.
Qed.

Lemma scanD n (X R : Tape) :
  [1;0;0]%sym^^n *> X {{D}}> [0]%sym *> R -->* X {{D}}> [0]%sym *> [1;0;0]%sym^^n *> R.
Proof.
  change (([0]%sym *> V^^n *> X) <{{D}} R -->* ([0]%sym *> X) <{{D}} V^^n *> R).
  cbn [Str_app]. rewrite (lpow_unrotate_3 n S0 S1 S0).
  apply (shift_rule_L []). intros l r. es' & l r.
Qed.

Local Definition scan_count (n : nat) := n.

Local Lemma scan_head n (s : sym) w (r : Tape) :
  Streams.hd ((s :: w)^^(scan_count (S n)) *> r) = s.
Proof. reflexivity. Qed.

Local Lemma scan_tail n (s : sym) w (r : Tape) :
  Streams.tl ((s :: w)^^(scan_count (S n)) *> r) = w *> (s :: w)^^(scan_count n) *> r.
Proof.
  change (Streams.tl (((s :: w) ++ (s :: w)^^n) *> r) = w *> (s :: w)^^n *> r).
  now rewrite Str_app_assoc.
Qed.

Local Ltac compute_cut :=
  repeat progress
    (cbn [multistep_c step_c to_DH_config tm move_left move_right Streams.hd Streams.tl
          fst snd const Str_app lpow List.app Nat.add];
     rewrite ?scan_head, ?scan_tail);
  reflexivity.

Local Ltac jump k :=
  eapply evstep_trans; [apply (run_ev k); compute_cut |].
Local Ltac jump1 k :=
  eapply progress_evstep_trans; [apply (run_pg k); compute_cut |].

Local Ltac start_scan :=
  lazymatch goal with
  | |- ?l {{A}}> W^^(?k + ?n) *> ?r -->+ ?dst =>
    let j := eval compute in (k - 1) in
    change (l {{A}}> S1 >> S1 >> S0 >> W^^(scan_count (j + n)) *> r -->+ dst)
  end;
  jump1 0.

Local Ltac start_return k :=
  lazymatch goal with
  | |- ?src -->+ _ =>
    match src with
    | context [_^^(5 + ?n)] =>
      replace (5 + n) with (scan_count (5 + n)) by reflexivity
    end
  end;
  jump1 k.

Local Ltac reblock :=
  match goal with
  | |- (?q,(?l,?m,?r)) -->* ?dst =>
    change ((l {{q}}> m >> r) -->* dst)
  end.

Local Ltac turn n x y z r :=
  let h := fresh in
  pose proof (lpow_side_rotate n x y z eq_refl r) as h;
  cbn [Str_app] in h; rewrite h; clear h.

Local Ltac scan_fast :=
  try reblock;
  lazymatch goal with
  | |- ?l {{A}}> S1 >> S0 >> [1;1;0]%sym^^?n *> ?r -->* ?dst =>
    change (l {{A}}> S1 >> S0 >> [1;1;0]%sym^^n *> r -->* dst);
    turn n [1;0]%sym [1;1;0]%sym [1;0;1]%sym r;
    eapply evstep_trans; [apply scanA0 |]
  | |- ?l {{A}}> S1 >> [0;1;1]%sym^^?n *> ?r -->* ?dst =>
    change (l {{A}}> S1 >> [0;1;1]%sym^^n *> r -->* dst);
    turn n [1]%sym [0;1;1]%sym [1;0;1]%sym r;
    eapply evstep_trans; [apply scanA0 |]
  | |- ?l {{A}}> S0 >> S1 >> [1;0;1]%sym^^?n *> ?r -->* ?dst =>
    change (l {{A}}> S0 >> S1 >> [1;0;1]%sym^^n *> r -->* dst);
    turn n [0;1]%sym [1;0;1]%sym [0;1;1]%sym r;
    eapply evstep_trans; [apply scanA1 |]
  | |- [1;0;0]%sym^^_ *> _ {{B}}> S0 >> _ -->* _ =>
    eapply evstep_trans; [apply scanB |]
  | |- S1 >> S0 >> [0;1;0]%sym^^?n *> ?l {{B}}> S0 >> ?r -->* ?dst =>
    change (S1 >> S0 >> [0;1;0]%sym^^n *> l {{B}}> S0 >> r -->* dst);
    turn n [1;0]%sym [0;1;0]%sym [1;0;0]%sym l;
    eapply evstep_trans; [apply scanB |]
  | |- S0 >> S0 >> [1;0;0]%sym^^?n *> ?l {{C}}> S1 >> ?r -->* ?dst =>
    change (S0 >> S0 >> [1;0;0]%sym^^n *> l {{C}}> S1 >> r -->* dst);
    turn n [0;0]%sym [1;0;0]%sym [0;0;1]%sym l;
    eapply evstep_trans; [apply scanC |]
  | |- [1;0;0]%sym^^_ *> _ {{D}}> S0 >> _ -->* _ =>
    eapply evstep_trans; [apply scanD |]
  | |- S1 >> S0 >> [0;1;0]%sym^^?n *> ?l {{D}}> S0 >> ?r -->* ?dst =>
    change (S1 >> S0 >> [0;1;0]%sym^^n *> l {{D}}> S0 >> r -->* dst);
    turn n [1;0]%sym [0;1;0]%sym [1;0;0]%sym l;
    eapply evstep_trans; [apply scanD |]
  | |- ?g => fail 1 "unrecognized scan" g
  end.

(* A carry crosses the digits twice in each direction. The remaining
   parameters are the bounded runs on the tail between these sweeps. *)
Local Ltac end_scan k :=
  first [solve [run k] | jump k; apply evstep_refl'; unfold scan_count; teq].
Local Ltac carry_C k :=
  start_scan; scan_fast; jump 12; scan_fast; jump 5; scan_fast;
  jump k; scan_fast; end_scan 4.
Local Ltac carry_B k j :=
  start_scan; scan_fast; jump k; scan_fast; jump 2; scan_fast;
  jump j; scan_fast; end_scan 1.

(** Tick: (a + 1, b + 2) becomes (a + 3, b). *)
Lemma tG (a b : nat) (X R : Tape) :
  (X) {{A}}> ([1;1;0]%sym^^(1 + a) *> [1;1]%sym *> [1;0;0]%sym^^(2 + b) *> R) -->+
  (X) {{C}}> ([1;1;0;1;1]%sym *> [0;1;1]%sym^^a *> [0;1;1;0;1;1]%sym *> [1;0;0]%sym^^b *> R).
Proof. carry_C 18. Qed.

(** Tick of a level with no 110: (0, b + 2) becomes (2, b). *)
Lemma tO (b : nat) (X R : Tape) :
  (X) {{A}}> ([1;1]%sym *> [1;0;0]%sym^^(2 + b) *> R) -->+
  (X) {{C}}> ([1;1;0;1;1;0;1;1]%sym *> [1;0;0]%sym^^b *> R).
Proof. es' b & X R. Qed.

(** Tick of the word 11 11 11 11 (100)^(b+4): it becomes (6, b). *)
Lemma tQ (b : nat) (X R : Tape) :
  (X) {{A}}> ([1;1;1;1;1;1;1;1]%sym *> [1;0;0]%sym^^(4 + b) *> R) -->+
  (X) {{C}}> ([1;1;0;1;1;0;1;1;0;1;1;0;1;1;0;1;1;0;1;1]%sym *> [1;0;0]%sym^^b *> R).
Proof. es' b & X R. Qed.

(** Left step, signal C, over a Z form of (c + 6, 0). *)
Lemma lC0 (c : nat) (X Tf : Tape) :
  ([0;1;0;0]%sym *> [1;0;0]%sym^^(5 + c) *> [0]%sym *> X) {{C}}> ([1]%sym *> Tf) -->+
  (X) {{B}}> ([0;0;1;0]%sym *> [0;1;0]%sym^^(5 + c) *> [0;1]%sym *> Tf).
Proof. es' c & X Tf. Qed.

(** Left step, signal C, over a Z form of (c + 6, 1). *)
Lemma lC1 (c : nat) (X Tf : Tape) :
  ([0;1;0;0;1;0]%sym *> [0;1;0]%sym^^(5 + c) *> [0;1]%sym *> X) {{C}}> ([1]%sym *> Tf) -->+
  (X) {{B}}> ([1;0;1;0;0]%sym *> [1;0;0]%sym^^(5 + c) *> [1;0;0;1]%sym *> Tf).
Proof. start_return 3. scan_fast. run 4. Qed.

(** Left step, signal Bv, over a Z form of (c + 6, 0). *)
Lemma lV0 (c n : nat) (X Tf : Tape) :
  ([0;1;0;0]%sym *> [1;0;0]%sym^^(5 + c) *> [0]%sym *> X) {{B}}> ([1;0]%sym *> [1;0;0]%sym^^(1 + n) *> Tf) -->+
  (X) {{B}}> ([1;0]%sym *> [1;0;0]%sym^^(5 + c) *> [1;1;0;1;1;0;1;1]%sym *> [1;0;0]%sym^^n *> Tf).
Proof. start_return 3. scan_fast. jump 2. scan_fast. jump 26. scan_fast. run 1. Qed.

(** Left step, signal Bv, over a Z form of (c + 6, 1). *)
Lemma lV1 (c n : nat) (X Tf : Tape) :
  ([0;1;0;0;1;0]%sym *> [0;1;0]%sym^^(5 + c) *> [0;1]%sym *> X) {{B}}> ([1;0]%sym *> [1;0;0]%sym^^n *> Tf) -->+
  (X) {{C}}> ([1;1;0;1;1]%sym *> [0;1;1]%sym^^(5 + c) *> [1;1;1;0;0]%sym *> [1;0;0]%sym^^n *> Tf).
Proof. start_return 3. scan_fast. run 4. Qed.

(** Left step, signal Bz, over a Z form of (c + 6, 0). *)
Lemma lZ0 (c n : nat) (X Tf : Tape) :
  ([0;1;0;0]%sym *> [1;0;0]%sym^^(5 + c) *> [0]%sym *> X) {{B}}> ([0;0]%sym *> [1;0;0]%sym^^(6 + n) *> Tf) -->+
  (X) {{B}}> ([1;0]%sym *> [1;0;0]%sym^^(5 + c) *> [1;1;0;1;1;0;1;1;0;1;1;0;1;1;0;1;1;0;1;1]%sym *> [1;0;0]%sym^^(1 + n) *> Tf).
Proof. start_return 15. scan_fast. jump 2. scan_fast. jump 118. scan_fast. run 1. Qed.

(** Left step, signal Bz, over a Z form of (c + 6, 1). *)
Lemma lZ1 (c n : nat) (X Tf : Tape) :
  ([0;1;0;0;1;0]%sym *> [0;1;0]%sym^^(5 + c) *> [0;1]%sym *> X) {{B}}> ([0;0]%sym *> [1;0;0]%sym^^(1 + n) *> Tf) -->+
  (X) {{C}}> ([1;1;0;1;1]%sym *> [0;1;1]%sym^^(5 + c) *> [1;1;1;1;1;1;1;1]%sym *> [1;0;0]%sym^^n *> Tf).
Proof. start_return 15. scan_fast. run 4. Qed.

(** * The carry counter behind the first level (port of [lean/Carry.lean])

    A level is [enc a b = (110)^a 11 (100)^b], a list of levels [encs].  A carry enters a level list from the left
    in state [A].  Every level with [b = 0] or [b = 1] (and [a >= 6]) is crossed and left in a "Z form"; the first
    level with [b >= 2] ticks and the head turns back in state [C].  On the way back each crossed level is restored,
    right to left; the head arrives from the right with a signal ([Sig]) and each left step ([lstep]) finishes the
    level to its right and leaves the current one as a signal. *)


(** A level [(110)^a 11 (100)^b] in front of [R]. *)
Definition enc (a b : nat) (R : Tape) : Tape := W^^a *> [1;1]%sym *> V^^b *> R.

(** A list of levels in front of [R]. *)
Fixpoint encs (Ls : list (nat * nat)) (R : Tape) : Tape :=
  match Ls with
  | [] => R
  | (a, b) :: Ls => enc a b (encs Ls R)
  end.

(** A crossed level: [(false, c)] is [(c + 6, 0)], [(true, c)] is [(c + 6, 1)]. *)
Definition zlev (z : bool * nat) : nat * nat :=
  match z with
  | (false, c) => (c + 6, 0)
  | (true, c) => (c + 6, 1)
  end.

(** The Z form a crossed level is left in (left tape, nearest cell first). *)
Definition Zl (z : bool * nat) (X : Tape) : Tape :=
  match z with
  | (false, c) => [0;1;0;0]%sym *> [1;0;0]%sym^^(5 + c) *> [0]%sym *> X
  | (true, c) => [0;1;0;0;1;0]%sym *> [0;1;0]%sym^^(5 + c) *> [0;1]%sym *> X
  end.

(** The signal the head brings back from the right. *)
Inductive Sig := SC | Bv (n : nat) | Bz (n : nat).

(** The tape right of the head for a signal, in front of the finished levels [F]. *)
Definition stape (s : Sig) (F : Tape) : Tape :=
  match s with
  | SC => F
  | Bv n => [1;0]%sym *> V^^n *> F
  | Bz n => [0;0]%sym *> V^^n *> F
  end.

(** The head's state for a signal. *)
Definition sst (s : Sig) : state := match s with SC => C | _ => B end.

#[export] Hint Unfold enc stape sst : tdefs.

(** One left step: the signal and finished levels before and after crossing the level [z] back. *)
Definition lstep (z : bool * nat) (s : Sig * list (nat * nat)) : Sig * list (nat * nat) :=
  match z, s with
  | (false, c), (SC, Fs) => (Bz (c + 6), Fs)
  | (true, c), (SC, Fs) => (Bv (c + 7), Fs)
  | (false, c), (Bv (S n), Fs) => (Bv (c + 5), (2, n) :: Fs)
  | (true, c), (Bv n, Fs) => (SC, (c + 6, 0) :: (0, n + 1) :: Fs)
  | (false, c), (Bz (S (S (S (S (S (S n)))))), Fs) => (Bv (c + 5), (6, n + 1) :: Fs)
  | (true, c), (Bz (S n), Fs) => (SC, (c + 6, 0) :: (0, 0) :: (0, 0) :: (0, 0) :: (0, n) :: Fs)
  | _, s => s
  end.

Lemma enc_head : forall a b R, exists T, enc a b R = [1]%sym *> T.
Proof. intros [| a] b R; eexists; reflexivity. Qed.

Lemma encs_head : forall f Fs R, exists T, encs (f :: Fs) R = [1]%sym *> T.
Proof. intros [a b] Fs R. apply enc_head. Qed.

(** The signals that occur. *)
Definition Good (s : Sig * list (nat * nat)) (R : Tape) : Prop :=
  match s with
  | (SC, Fs) => exists T, encs Fs R = [1]%sym *> T
  | (Bv n, _) => 1 <= n
  | (Bz n, _) => 6 <= n
  end.

(** ** The pieces in these words *)

Lemma rpass : forall z X R, X {{A}}> enc (fst (zlev z)) (snd (zlev z)) R -->+ Zl z X {{A}}> R.
Proof.
  intros [[|] c] X R; simpl.
  - pose proof (rp1 c X R) as h. conv h.
  - pose proof (rp0 c X R) as h. conv h.
Qed.

Lemma tickG : forall a b X R, X {{A}}> enc (a + 1) (b + 2) R -->+ X {{C}}> enc (a + 3) b R.
Proof. intros. pose proof (tG a b X R) as h. conv h. Qed.

Lemma tickO : forall b X R, X {{A}}> enc 0 (b + 2) R -->+ X {{C}}> enc 2 b R.
Proof. intros. pose proof (tO b X R) as h. conv h. Qed.

Lemma tickQ : forall b X R,
  X {{A}}> encs [(0, 0); (0, 0); (0, 0); (0, b + 4)] R -->+ X {{C}}> enc 6 b R.
Proof. intros. pose proof (tQ b X R) as h. cbn [encs]. conv h. Qed.

Lemma lpass : forall z s X R, Good s R ->
  Zl z X {{sst (fst s)}}> stape (fst s) (encs (snd s) R) -->+
  X {{sst (fst (lstep z s))}}> stape (fst (lstep z s)) (encs (snd (lstep z s)) R).
Proof.
  intros [b c] [σ Fs] X R h. destruct σ as [| n | n]; simpl in h.
  - destruct h as [T hT]. destruct b; simpl; rewrite hT.
    + pose proof (lC1 c X T) as e. conv e.
    + pose proof (lC0 c X T) as e. conv e.
  - destruct b.
    + pose proof (lV1 c n X (encs Fs R)) as e. simpl. conv e.
    + destruct n as [| m]; [lia |].
      pose proof (lV0 c m X (encs Fs R)) as e. simpl. conv e.
  - destruct n as [| [| [| [| [| [| m]]]]]]; try lia.
    destruct b.
    + pose proof (lZ1 c (5 + m) X (encs Fs R)) as e. simpl. conv e.
    + pose proof (lZ0 c m X (encs Fs R)) as e. simpl. conv e.
Qed.

(** An end consists of a fixed word or a short ordinary digit in front of a fixed word.
    Throughout a [tail_chain], each call ticks that digit and returns to the left. *)
Inductive TailRoute := Direct | ViaC (k : nat) | ViaB (k j : nat) | Digit.
Definition TailRule := (Sig * list (nat * nat) * nat * TailRoute)%type.
Definition TailEntry := (Tape * (nat -> TailRule * TailRule))%type.

Definition bump j k c : TailRule * TailRule :=
  ((Bz (c + 8), [], j, Direct), (Bv (c + 9), [], j, ViaC k)).
Definition tick i k l j c : TailRule * TailRule :=
  ((Bv (c + 7), [], i, ViaB k l), (SC, [(c + 8, 0)], j, ViaC (4 + k))).

Definition special5 c : TailRule :=
  match c with
  | 0 => (SC, [], 27, Direct)
  | 1 => (SC, [], 28, Direct)
  | S (S n) => (SC, [(n + 8, 0)], 6, ViaB 82 173)
  end.

(* [n] is the number of ordinary ticks remaining at the start. Only the
   final digit, with no copies of V left, needs a separately analysed return. *)
Definition tail_chain base a n xs (last : nat -> TailRule * TailRule) : list TailEntry :=
  map (fun k => (enc (a + 2 * k) (2 * (n - k)) (xs *> blank),
      fun c => let j := base + k + 1 in ((Bz (c + 8), [], j, Digit), (Bv (c + 9), [], j, Digit)))) (seq 0 n)
  ++ [(enc (a + 2 * n) 0 (xs *> blank), last)].

Definition tail_entries : list TailEntry :=
  Eval cbn [tail_chain map seq app Nat.add Nat.mul Nat.sub bits Ascii.eqb Bool.eqb] in
   tail_chain 0 2 1 (bits "110110111001101101110011"%string) (tick 3 234 26 2) ++
   tail_chain 2 0 2 (bits "1101101110010011011011010111111"%string) (tick 5 114 304 26) ++
   [(bits "1101101101101111100100100100110110111001101101110011"%string *> blank, fun c => (special5 c, (SC, [(c + 8, 0)], 29, ViaC 86)))] ++
   tail_chain 6 0 3 (bits "11011011011011110110111001101101110011"%string) (tick 11 354 26 10) ++
   tail_chain 10 0 3 (bits "110110111001001101101110010011011011010111111"%string) (tick 15 130 118 14) ++
   [(bits "11111111100100100100100110110110110111101101110010011011011010111111"%string *> blank, bump 15 130)] ++
   [(bits "11011011011011011011100110110110110111101101110010011011011010111111"%string *> blank, bump 16 234)] ++
   [(bits "11011011011011011011111111111001001001101101101101111011011010111111"%string *> blank, tick 17 376 118 25)] ++
   [(bits "110110110110110110111001101101101101111100100100100110110111001101101110011"%string *> blank, bump 18 202)] ++
   [(bits "110110110110110110111111111110010010011011011100100110110111001101101110011"%string *> blank, tick 20 298 26 19)] ++
   tail_chain 19 0 3 (bits "1101101110010010010011011011011011110110111001101101110011"%string) (tick 24 130 118 23) ++
   [(bits "111111111001001001001001101101101101110010011011011011011110110111001101101110011"%string *> blank, bump 24 130)] ++
   [(bits "110110110110110110111001101101101101110010011011011011011110110111001101101110011"%string *> blank, fun c => ((Bv (c + 7), [(2, 6)], 9, ViaB 214 26), (SC, [(c + 8, 0); (0, 8)], 9, ViaC 218)))] ++
   [(bits "111111111001001001001001101101101101111100100100100110110111001101101110011"%string *> blank, bump 17 130)] ++
   [(bits "111111111001001001101101101101111011011010111111"%string *> blank, bump 5 316)] ++
   [(bits "110110110110110110111110010010010010010011011011011011110110111001101101110011"%string *> blank, tick 30 98 118 31)] ++
   [(bits "110110110110110110110111110010010010010010011011011011011110110111001101101110011"%string *> blank, fun c => ((Bv (c + 7), [(6, 2)], 7, ViaB 106 118), (SC, [(c + 8, 0); (0, 0); (0, 0); (0, 0); (0, 6)], 7, ViaC 110)))] ++
   [(bits "1111111110010010011011011100100110110111001101101110011"%string *> blank, tick 7 178 26 6)] ++
   [(bits "110110110110110110111001101101110010010010011011011011011110110111001101101110011"%string *> blank, fun c => ((Bv (c + 7), [(2, 6)], 8, ViaB 182 26), (SC, [(c + 8, 0); (0, 8)], 8, ViaC 186)))] ++
   [(bits "111111111001001001001001101101110010010010011011011011011110110111001101101110011"%string *> blank, bump 30 130)].

Definition tail_entry i : TailEntry :=
  let z : TailRule := (SC, [], 0, Direct) in nth i tail_entries (blank, fun _ => (z, z)).

Definition tl i : Tape := fst (tail_entry i).
Definition tail_rule c i (b : bool) : TailRule :=
  let '(a, d) := snd (tail_entry i) c in if b then d else a.

Local Ltac tail_expand t :=
  eval cbv beta iota zeta delta [enc encs stape tl tail_entry tail_entries nth fst] in t.
Local Ltac unfold_tail :=
  lazymatch goal with
  | |- ?X {{A}}> ?src -->+ ?Y {{?q}}> ?dst =>
    let src' := tail_expand src in
    let dst' := tail_expand dst in
    let q' := eval cbv beta iota zeta delta [sst] in q in
    change (X {{A}}> src' -->+ Y {{q'}}> dst')
  end.

Lemma tick_digit a b X R :
  X {{A}}> enc a (2 + b) R -->+ X {{C}}> enc (a + 2) b R.
Proof.
  replace (2 + b) with (b + 2) by lia.
  destruct a as [| a]; [apply tickO |].
  replace (S a + 2) with (a + 3) by lia.
  replace (S a) with (a + 1) by lia. apply tickG.
Qed.

Lemma tail_digit (bit : bool) c a b R X :
  X {{A}}> enc (8 + c) (if bit then 1 else 0) (enc a (2 + b) R) -->+
  X {{B}}> stape (if bit then Bv (c + 9) else Bz (c + 8)) (enc (a + 2) b R).
Proof.
  pose proof (rpass (bit, c + 2) X (enc a (2 + b) R)) as HA.
  pose proof (tick_digit a b (Zl (bit, c + 2) X) R) as HT.
  pose proof (lpass (bit, c + 2) (SC, []) X (enc (a + 2) b R) (enc_head (a + 2) b R)) as HL.
  destruct bit; cbn [zlev lstep fst snd sst encs] in *;
    replace (c + 2 + 6) with (8 + c) in HA by lia;
    try (replace (c + 2 + 7) with (c + 9) in HL by lia);
    try (replace (c + 2 + 6) with (c + 8) in HL by lia);
    exact (pp _ _ _ HA (pp _ _ _ HT HL)).
Qed.

Definition tail_run c i (b : bool) (rule : TailRule) : Prop :=
  let '(s, Fs, j, _) := rule in
  forall X, X {{A}}> enc (8 + c) (if b then 1 else 0) (tl i) -->+
    X {{sst s}}> stape s (encs Fs (tl j)).

Local Ltac tail_cases c i b tac :=
  do 32 (destruct i as [| i];
    [destruct b;
     try (lazymatch goal with
          | |- context [tail_rule c 5 false] => destruct c as [| [| c]]
          end); tac constr:(tt) |]);
  lia.

Local Ltac check_tail :=
  lazymatch goal with
  | |- tail_run ?c _ _ ?rule =>
    let r := eval cbn [tail_rule tail_entry tail_entries nth snd bump tick special5] in rule in
    lazymatch r with
    | (_, _, _, ?route) =>
      cbn [tail_run tail_rule tail_entry tail_entries nth snd bump tick special5];
      let X := fresh "X" in intro X;
      lazymatch route with
      | Digit =>
        cbn [tl tail_entry tail_entries nth fst encs];
        first [exact (tail_digit true c _ _ _ X) | exact (tail_digit false c _ _ _ X)]
      | _ =>
        unfold_tail;
        lazymatch route with
        | Direct => first [is_var c; es' c & X | es' & X]
        | ViaC ?k => carry_C k
        | ViaB ?k ?j => carry_B k j
        end
      end
    | _ => fail 2 "tail route did not reduce" r
    end
  | |- ?g => fail 2 "tail run goal" g
  end.

Lemma tail_run_spec c i b : i < 32 -> tail_run c i b (tail_rule c i b).
Proof.
  intro hi. let check := fun _ => check_tail in tail_cases c i b check.
Qed.

Definition CEnd (j : nat) : Prop := j = 27 \/ j = 28.

(** The cut: a level is big if [a + b - b mod 2 >= 8]; the word [11 11 11 11 (100)^m] (four levels
    [(0,0)^3 (0,m)]) counts as one big group if [m >= 6]. *)
Definition BigLv (a b : nat) : Prop := 8 <= a + b - b mod 2.
Ltac bigv := unfold BigLv; first [lia | modlia].

Inductive BigL : list (nat * nat) -> Prop :=
  | BigL_nil : BigL []
  | BigL_lv a b Ls : BigLv a b -> BigL Ls -> BigL ((a, b) :: Ls)
  | BigL_q m Ls : 6 <= m -> BigL Ls -> BigL ((0, 0) :: (0, 0) :: (0, 0) :: (0, m) :: Ls).

(** The signals with the bounds that keep the finished levels big. *)
Definition Strong (s : Sig) : Prop :=
  match s with
  | SC => True
  | Bv n => 7 <= n
  | Bz n => 7 <= n
  end.

(** The result of a carry that turned back at the tape end: signal, finished levels, new tape end. *)
Definition TailRes (i : nat) (z : bool * nat) : Prop :=
  exists (s : Sig) (Fs : list (nat * nat)) (j : nat), j < 32 /\ Strong s /\ BigL Fs /\ (Fs = [] -> s = SC -> CEnd j) /\
    forall X, X {{A}}> enc (fst (zlev z)) (snd (zlev z)) (tl i) -->+ X {{sst s}}> stape s (encs Fs (tl j)).

Definition tail_ok (rule : TailRule) : Prop :=
  let '(s, Fs, j, _) := rule in
  j < 32 /\ Strong s /\ BigL Fs /\ (Fs = [] -> s = SC -> CEnd j).

Lemma tail_ok_spec c i b : i < 32 -> tail_ok (tail_rule c i b).
Proof.
  intro hi. let check := fun _ =>
    cbn [tail_ok tail_rule tail_entry tail_entries nth snd bump tick special5 Strong];
    split; [lia |]; split; [try exact I; lia |];
    split; [repeat first [apply BigL_nil | apply BigL_q; [lia|] | apply BigL_lv; [bigv|]] |];
    intros Hnil Hsig; try discriminate Hnil; try discriminate Hsig; unfold CEnd; lia
  in tail_cases c i b check.
Qed.

Lemma tail_step : forall i, i < 32 -> forall b c, 2 <= c -> TailRes i (b, c).
Proof.
  intros i hi b c hc.
  destruct (Nat.le_exists_sub 2 c hc) as [k [-> _]].
  pose proof (tail_run_spec k i b hi) as Hrun.
  pose proof (tail_ok_spec k i b hi) as Hok.
  destruct (tail_rule k i b) as [[[s Fs] j] route].
  cbn [tail_run tail_ok] in *. destruct Hok as (hj & hs & hFs & hE).
  exists s, Fs, j. repeat split; try assumption.
  destruct b; cbn [zlev fst snd]; replace (k + 2 + 6) with (8 + k) by lia; exact Hrun.
Qed.

(** * A carry into the big levels and the tape end (port of [lean/Deep.lean])

    The levels behind the front are big ([BigL]) and the tape ends in one of 32 fixed words [tl i]
    ([tail_entries]).  [deep]: a carry entering such a level list in state [A] comes back as a strong signal in
    front of big finished levels and again one of the 32 tape ends.  So the set "big levels, then one of the 32 tape
    ends" is closed under carries, however many levels there are. *)


Lemma tl_head : forall j, j < 32 -> exists T, tl j = [1]%sym *> T.
Proof. intros j hj. do 32 (destruct j as [| j]; [eexists; reflexivity |]). lia. Qed.

Lemma good_of_strong : forall s Fs j, j < 32 -> Strong s -> Good (s, Fs) (tl j).
Proof.
  intros [| n | n] Fs j hj h; simpl in h |- *; try lia.
  destruct Fs as [| f Fs]; [apply tl_head; assumption | apply encs_head].
Qed.

(* One column crossing: run the right-hand carry between the two sweeps.
   The output of the left sweep is already expressed by [lstep]. *)
Lemma cross_big (b : bool) c Ls i s Fs j X :
  j < 32 -> Strong s -> BigL Fs ->
  Zl (b, c + 2) X {{A}}> encs Ls (tl i) -->+ Zl (b, c + 2) X {{sst s}}> stape s (encs Fs (tl j)) ->
  let '(s', Fs') := lstep (b, c + 2) (s, Fs) in
  Strong s' /\ BigL Fs' /\ (Fs' = [] -> s' = SC -> False) /\
  X {{A}}> encs ((c + 8, if b then 1 else 0) :: Ls) (tl i) -->+
    X {{sst s'}}> stape s' (encs Fs' (tl j)).
Proof.
  intros hj hs hF Hrun.
  assert (hz : zlev (b, c + 2) = (c + 8, if b then 1 else 0)).
  { destruct b; cbn [zlev]; f_equal; lia. }
  pose proof (rpass (b, c + 2) X (encs Ls (tl i))) as Hright.
  rewrite hz in Hright.
  pose proof (lpass (b, c + 2) (s, Fs) X (tl j) (good_of_strong s Fs j hj hs)) as Hleft.
  enough (H : Strong (fst (lstep (b, c + 2) (s, Fs))) /\
              BigL (snd (lstep (b, c + 2) (s, Fs))) /\
              (snd (lstep (b, c + 2) (s, Fs)) = [] -> fst (lstep (b, c + 2) (s, Fs)) = SC -> False)).
  { destruct (lstep (b, c + 2) (s, Fs)) as [s' Fs'].
    cbn [fst snd] in *. destruct H as (Hs & HF & HE).
    repeat split; try assumption. exact (pp _ _ _ Hright (pp _ _ _ Hrun Hleft)). }
  destruct s as [| n | n]; cbn [Strong] in hs.
  - destruct b; cbn [lstep Strong fst snd]; repeat split; try assumption; try lia; discriminate.
  - destruct n as [| n]; [lia |].
    destruct b; cbn [lstep Strong fst snd]; repeat split; try exact I; try lia; try discriminate;
      repeat (apply BigL_lv; [bigv |]); assumption.
  - do 6 (destruct n as [| n]; [lia |]).
    destruct b; cbn [lstep Strong fst snd]; repeat split; try exact I; try lia; try discriminate;
      solve [apply BigL_lv; [bigv | first [assumption | apply BigL_q; [lia | assumption]]]].
Qed.

Lemma small_digit b : b < 2 -> exists bit : bool, b = if bit then 1 else 0.
Proof. destruct b as [| [| b]]; [now exists false | now exists true | lia]. Qed.

(** The carry into big levels in front of one of the 32 tape ends. *)
Lemma deep : forall Ls, BigL Ls -> Ls <> [] -> forall i, i < 32 -> forall X,
  exists s Fs j, j < 32 /\ Strong s /\ BigL Fs /\ (Fs = [] -> s = SC -> CEnd j) /\
    X {{A}}> encs Ls (tl i) -->+ X {{sst s}}> stape s (encs Fs (tl j)).
Proof.
  intros Ls hL. induction hL as [| a b Ls hab hL IH | m Ls hm hL IH]; intros hne i hi X.
  - contradiction.
  - unfold BigLv in hab. destruct (Nat.lt_ge_cases b 2) as [hb | hb].
    + (* crossed: a >= 8 *)
      assert (hb' : b mod 2 = b) by (apply Nat.mod_small; lia).
      rewrite hb' in hab.
      destruct (Nat.le_exists_sub 8 a ltac:(lia)) as [c [-> _]].
      destruct (small_digit b hb) as [zb ->].
      destruct Ls as [| l Ls].
      * destruct (tail_step i hi zb (c + 2) ltac:(lia)) as (s & Fs & j & hj & hs & hF & he & H).
        exists s, Fs, j. repeat split; try assumption.
        specialize (H X). destruct zb; cbn [zlev fst snd] in H;
          replace (c + 8) with (c + 2 + 6) by lia; exact H.
      * destruct (IH ltac:(discriminate) i hi (Zl (zb, c + 2) X)) as (s & Fs & j & hj & hs & hF & _ & H).
        pose proof (cross_big zb c (l :: Ls) i s Fs j X hj hs hF H) as K.
        destruct (lstep (zb, c + 2) (s, Fs)) as [s' Fs'].
        destruct K as (hs' & hF' & he & H').
        exists s', Fs', j. repeat split; try assumption.
        intros hnil hsc. exfalso. exact (he hnil hsc).
    + destruct (Nat.le_exists_sub 2 b hb) as [b' [-> _]].
      exists SC, ((a + 2, b') :: Ls), i. repeat split; try assumption.
      { apply BigL_lv; [unfold BigLv in *; modlia | exact hL]. }
      { intros e; discriminate e. }
      replace (b' + 2) with (2 + b') by lia. apply tick_digit.
  - destruct (Nat.le_exists_sub 4 m ltac:(lia)) as [m' [-> _]].
    exists SC, ((6, m') :: Ls), i. repeat split; try assumption.
    { apply BigL_lv; [unfold BigLv in *; modlia | exact hL]. }
    { intros e; discriminate e. }
    exact (tickQ m' X (encs Ls (tl i))).
Qed.

(** The front around the carry (gen_front.py), generated by gen/gen_coq.py *)


(** What the front leaves left of the head after its pass, r = 0. *)
Definition preL0 (p x : nat) : Tape := [0;1;0;0;1;0]%sym *> [0;1;0]%sym^^(1 + x) *> [0;1;0;0;0;1;0;0]%sym *> [1;0;0]%sym^^p *> [1]%sym *> blank.

(** What the front leaves left of the head after its pass, r = 1. *)
Definition preL1 (p x : nat) : Tape := [0;1;0;0;1;0;0;1;0]%sym *> [0;1;0]%sym^^(1 + x) *> [0;1;0;0;1;1;0;0]%sym *> [1;0;0]%sym^^p *> [1]%sym *> blank.

(** What the front leaves left of the head after its pass, r = 2. *)
Definition preL2 (p x : nat) : Tape := [0;1;0;0;1;0;0;1;0;0;1;0]%sym *> [0;1;0]%sym^^(1 + x) *> [0;1;0;0;0;0;0;0;1;0]%sym *> [0;1;0]%sym^^p *> [0;1]%sym *> blank.

(** * A clean phase end, with the carry into all the levels behind the front (port of [lean/Front.lean])

    A phase on the front [(110)^(x+2) 11100 (100)^r] (r = 0, 1, 2 left over) ends like this: the head passes the
    counter and the front ([pass]) and enters the first level in state [A]; the carry runs into the levels behind
    ([deep]); the head comes back with a signal and the front finishes ([finish]): the counter gains 2, or the
    [y = 1] regime starts ([cfgOne]), and a level that did not absorb the carry is finished ([finL]).
    [nEnd]: every clean phase end keeps the tape behind the front in [DeepT]. *)


(** The left tape after the front's pass. *)
Definition preL (r p x : nat) : Tape :=
  match r with
  | 0 => preL0 p x
  | 1 => preL1 p x
  | _ => preL2 p x
  end.
#[export] Hint Unfold preL0 preL1 preL2 : tdefs.

Lemma pass : forall r, r <= 2 -> forall p x R, cfg p (lv (x + 2) r R) -->+ preL r p x {{A}}> R.
Proof.
  intros r hr p x R. destruct r as [| [| [| r]]]; [| | | lia]; cbn [preL]; es' p x & R.
Qed.

(** The level the front finishes for a signal that did not absorb the carry. *)
Definition finL (s : Sig) : list (nat * nat) :=
  match s with
  | Bv (S n) => [(2, n)]
  | Bz (S (S (S (S (S (S n)))))) => [(6, n + 1)]
  | _ => []
  end.

(** The configuration after a clean phase end with [r] left over and signal [s] from the first level. *)
Definition nres (r p x : nat) (s : Sig) (T : Tape) : Q * tape :=
  match r, s with
  | 0, SC => cfg (p + 2) (lv 0 (x + 2) T)
  | 0, _ => cfgOne p (x + 2) T
  | 1, SC => cfgOne p (x + 4) T
  | 1, _ => cfg (p + 2) (lv 0 (x + 2) T)
  | _, _ => cfg (p + 2) (lv 0 (x + 4) T)
  end.

Lemma finish : forall r, r <= 2 -> forall p x s F, Good (s, []) F ->
  preL r p x {{sst s}}> stape s F -->+ nres r p x s (encs (finL s) F).
Proof.
  intros r hr p x s F hg.
  destruct s as [| n | n]; simpl in hg.
  - destruct hg as [T ->].
    destruct r as [| [| [| r]]]; [| | | lia]; cbn [preL nres finL encs sst stape]; es' p x & T.
  - destruct n as [| m]; [lia |].
    destruct r as [| [| [| r]]]; [| | | lia]; cbn [preL nres finL encs sst stape];
      change (S m) with (1 + m); es' m p x & F.
  - destruct n as [| [| [| [| [| [| m]]]]]]; try lia.
    destruct r as [| [| [| r]]]; [| | | lia]; cbn [preL nres finL encs sst stape];
      change (S (S (S (S (S (S m)))))) with (6 + m); es' m p x & F.
Qed.

(** The three tape ends a carry can run into with no big level before it. *)
Definition Bare (i : nat) : Prop := i = 27 \/ i = 28 \/ i = 30.

Lemma bare_of_cend : forall j, CEnd j -> Bare j.
Proof. unfold CEnd, Bare. intros. lia. Qed.

Lemma t30_eq : encs [(6, 1)] (tl 7) = tl 30.
Proof. cbn [encs tl tail_entry tail_entries nth fst]. teq. Qed.

Lemma eBare27 : forall X, X {{A}}> tl 27 -->+ X {{B}}> stape (Bz 6) (tl 7).
Proof. intro X. run1 75. Qed.

Lemma eBare28 : forall X, X {{A}}> tl 28 -->+ X {{B}}> stape (Bz 7) (tl 7).
Proof. intro X. run1 83. Qed.

Lemma eBare30 : forall X, X {{A}}> tl 30 -->+ X {{B}}> stape (Bv 7) (tl 8).
Proof. intro X. run1 171. Qed.

(** The tape behind the front: big levels, then one of the 32 tape ends, which is one of [Bare] if there is no
    big level. *)
Definition DeepT (T : Tape) : Prop :=
  exists Ls i, T = encs Ls (tl i) /\ BigL Ls /\ i < 32 /\ (Ls = [] -> Bare i).

Lemma encs_append : forall A B R, encs (A ++ B) R = encs A (encs B R).
Proof. induction A as [| [x y] A IH]; intros; simpl; [reflexivity | rewrite IH; reflexivity]. Qed.

Lemma big_finL : forall s, Strong s -> forall F, BigL F -> BigL (finL s ++ F).
Proof.
  intros [| n | n] hs F hF; simpl in hs.
  - exact hF.
  - destruct n as [| m]; [lia |]. apply BigL_lv; [bigv | exact hF].
  - destruct n as [| [| [| [| [| [| m]]]]]]; try lia. apply BigL_lv; [bigv | exact hF].
Qed.

Lemma finL_nil : forall s, Strong s -> finL s = [] -> s = SC.
Proof.
  intros [| n | n] hs h; simpl in hs; [reflexivity | |].
  - destruct n as [| m]; [lia | discriminate].
  - destruct n as [| [| [| [| [| [| m]]]]]]; try lia. discriminate.
Qed.

Lemma good_nil : forall s Fs R, Good (s, Fs) R -> Good (s, []) (encs Fs R).
Proof. intros [| n | n] Fs R h; exact h. Qed.

(** A clean phase end keeps the tape behind the front in [DeepT], whatever the carry does. *)
Lemma nEnd : forall r, r <= 2 -> forall p x T, DeepT T ->
  exists s T', DeepT T' /\ cfg p (lv (x + 2) r T) -->+ nres r p x s T'.
Proof.
  intros r hr p x T [Ls [i [-> [hL [hi hb]]]]].
  pose proof (pass r hr p x (encs Ls (tl i))) as h1.
  destruct Ls as [| l Ls].
  - destruct (hb eq_refl) as [-> | [-> | ->]].
    + pose proof (finish r hr p x (Bz 6) (tl 7) ltac:(simpl; lia)) as h3.
      exists (Bz 6), (encs (finL (Bz 6)) (tl 7)). split.
      * exists (@nil (nat * nat)), 30. split; [exact t30_eq |]. split; [exact BigL_nil |]. split; [lia |]. intros _. unfold Bare; lia.
      * eapply progress_trans; [exact h1 |]. eapply progress_trans; [apply eBare27 | exact h3].
    + pose proof (finish r hr p x (Bz 7) (tl 7) ltac:(simpl; lia)) as h3.
      exists (Bz 7), (encs (finL (Bz 7)) (tl 7)). split.
      * exists [(6, 2)], 7. split; [reflexivity |]. split; [apply BigL_lv; [bigv | exact BigL_nil] |].
        split; [lia |]. intros e; discriminate e.
      * eapply progress_trans; [exact h1 |]. eapply progress_trans; [apply eBare28 | exact h3].
    + pose proof (finish r hr p x (Bv 7) (tl 8) ltac:(simpl; lia)) as h3.
      exists (Bv 7), (encs (finL (Bv 7)) (tl 8)). split.
      * exists [(2, 6)], 8. split; [reflexivity |]. split; [apply BigL_lv; [bigv | exact BigL_nil] |].
        split; [lia |]. intros e; discriminate e.
      * eapply progress_trans; [exact h1 |]. eapply progress_trans; [apply eBare30 | exact h3].
  - destruct (deep (l :: Ls) hL ltac:(discriminate) i hi (preL r p x)) as [s [Fs [j [hj [hs [hF [hc h2]]]]]]].
    pose proof (finish r hr p x s (encs Fs (tl j)) (good_nil s Fs _ (good_of_strong s Fs j hj hs))) as h3.
    exists s, (encs (finL s) (encs Fs (tl j))). split.
    + exists (finL s ++ Fs), j. split; [symmetry; apply encs_append |]. split; [apply big_finL; assumption |].
      split; [exact hj |]. intros e. apply app_eq_nil in e as [e1 e2].
      apply bare_of_cend. exact (hc e2 (finL_nil s hs e1)).
    + eapply progress_trans; [exact h1 |]. eapply progress_trans; [exact h2 | exact h3].
Qed.

(** The second bouncer at the start of a full round. *)
Definition c4 (T : Tape) : Tape := [1;1;1;1]%sym *> T.

Definition S2c (a b c d : nat) (T : Tape) : Q * tape := cfg 0 (W^^a *> c4 (W^^b *> V *> V *> enc c d T)).

(** The copy stage. *)
Definition Cp (n w : nat) (R : Tape) : Q * tape :=
  blank {{C}}> ([0;1;0]%sym *> W^^n *> V *> V *> W^^w *> V *> V *> R).

(** The copy stage after a carry that did not come back as [SC]. *)
Definition Cq (n w : nat) (R : Tape) : Q * tape :=
  blank {{C}}> ([0;1;0]%sym *> W^^n *> V *> V *> W^^w *> [1;0;1;1;1;1]%sym *> R).

(** A block [1011 W^v 11 V^m]. *)
Definition Bk (v m : nat) (R : Tape) : Tape := [1;0;1;1]%sym *> enc v m R.

(** The left tape when the copy stage reaches the first level. *)
Definition LX (n w : nat) : Tape :=
  [0;1;0;0;1;0;0;0]%sym *> [1;0;0]%sym^^(1 + w) *> [1;0;1;0;0;1;0;0;0;1;0]%sym *> [0;1;0]%sym^^n *> [0;1]%sym *> blank.

#[export] Hint Unfold c4 S2c Cp Cq Bk LX : tdefs.

Lemma e_ye0 (X x : nat) (T : Tape) :
  (cfg 0 (lv (x + 4) 0 (twin (X + 38) T))) -->+ (S2c (x + 4) 2 10 (X + 34) T).
Proof. es' X x & T. Qed.

Lemma e_ye1 (X x : nat) (T : Tape) :
  (cfg 0 (lv (x + 4) 1 (twin (X + 38) T))) -->+ (S2c (x + 4) 4 16 (X + 28) T).
Proof. es' X x & T. Qed.

Lemma e_ye2 (X x : nat) (T : Tape) :
  (cfg 0 (lv (x + 4) 2 (twin (X + 38) T))) -->+ (S2c (x + 4) 6 22 (X + 22) T).
Proof. es' X x & T. Qed.

Lemma e_ye1z (X : nat) (T : Tape) :
  (cfg 0 (lv 0 1 (twin (X + 38) T))) -->+ (S2c 0 4 16 (X + 28) T).
Proof.
  eapply progress_evstep_trans with (c':=(([1;0]%sym *> [0;1;0]%sym^^3 *> bits "0001001000000010010000001001" *> blank) {{B}}> (bits "0011011011" *> [1;0;0]%sym^^(37 + X) *> T)));
    es' X & T.
Qed.

Lemma e_bend (b c d : nat) (T : Tape) :
  (S2c 0 (b + 2) (c + 2) (d + 20) T) -->+ (Cp 0 (b + 4) (enc (c + 6) (d + 16) T)).
Proof. es' b c d & T. Qed.

Lemma e_cpx (n w : nat) (R : Tape) :
  (Cp n (w + 2) R) -->+ (LX n w {{A}}> R).
Proof. es' n w & R. Qed.

Lemma e_cpC (n w : nat) (F : Tape) :
  (LX n w {{C}}> [1]%sym *> F) -->+ (Cp (n + 2) (w + 2) ([1]%sym *> F)).
Proof. es' n w & F. Qed.

Lemma e_cpBv (m n w : nat) (F : Tape) :
  (LX n w {{B}}> stape (Bv (m + 1)) F) -->+ (Cq (n + 2) (w + 1) (enc 2 m F)).
Proof. es' m n w & F. Qed.

Lemma e_cpBz (m n w : nat) (F : Tape) :
  (LX n w {{B}}> stape (Bz (m + 6)) F) -->+ (Cq (n + 2) (w + 1) (enc 6 (m + 1) F)).
Proof. es' m n w & F. Qed.

(* The four ways the copy stage can turn its first level into blocks. *)
Inductive CopyWidth := Narrow | WithZero | WithFour | Wide (extra : nat).

Definition copy_width k :=
  match k with Narrow => 5 | WithZero => 9 | WithFour => 13 | Wide w => w + 15 end.

Definition copy_blocks k v m F :=
  match k with
  | Narrow => Bk (v + 18) (m + 3) F
  | WithZero => Bk 10 0 (Bk (v + 4) (m + 9) F)
  | WithFour => Bk 10 4 (Bk (v + 4) (m + 9) F)
  | Wide w => Bk 10 (w + 6) (Bk (v + 4) (m + 9) F)
  end.

Lemma copy_blocks_spec k v m n F : v = 2 \/ v = 6 ->
  Cq (n + 2) (copy_width k) (enc v (m + 12) F) -->+
  cfg 0 (lv 0 (n + 2) (copy_blocks k v m F)).
Proof.
  intros [-> | ->]; destruct k as [| | | w]; cbn [copy_width copy_blocks];
    first [es' m n w & F | es' m n & F].
Qed.

(* A large block is absorbed alone, or together with a small predecessor. *)
Inductive BlockPrefix := Plain | ZeroBlock | FourBlock.

Definition block_tape k v M R :=
  match k with
  | Plain => Bk v M R
  | ZeroBlock => Bk 10 0 (Bk v M R)
  | FourBlock => Bk 10 4 (Bk v M R)
  end.
Definition block_need k := match k with Plain => 8 | _ => 12 end.
Definition block_gain k := match k with Plain => 12 | ZeroBlock => 26 | FourBlock => 30 end.
Definition block_credit k := match k with Plain => 0 | ZeroBlock => 2 | FourBlock => 3 end.

Lemma block_reset k r m v x R : r <= 2 ->
  cfg 0 (lv (x + 2) r (block_tape k (v + 2) (m + block_need k) R)) -->+
  cfg 0 (lv (x + v + 4 + block_gain k) (m + block_credit k + r) R).
Proof.
  intro hr. destruct r as [| [| [| r]]]; [| | | lia];
    destruct k; cbn [block_tape block_need block_gain block_credit]; es' m v x & R.
Qed.

(** * From blank tape into the clean regime (port of [start] and [start_deep] of [lean/Start.lean], [lean/Front.lean])

    [start]: after 58,429 steps from blank tape the machine is at the sweep configuration [(p, y) = (2, 72)] with
    the levels [(12, 26) (10, 3) (2, 1) (2, 0) (2, 0)] and [11] behind it; checked by computation
    ([multistep_c] under [vm_compute]).  [start_deep]: the tape behind its front is two big levels and tape end 0. *)


(** The rest of the tape behind the second level at step 58,429. *)
Definition R3 : Tape := lv 10 3 (lv 2 1 (lv 2 0 (lv 2 0 ([1;1]%sym *> blank)))).

Lemma start : c0 -->* cfg 2 (lv 0 72 (lv 12 26 R3)).
Proof. run 58429. Qed.

Lemma start_deep : DeepT (lv 12 26 R3).
Proof.
  exists [(12, 27); (10, 4)], 0. split; [reflexivity |].
  split; [apply BigL_lv; [bigv |]; apply BigL_lv; [bigv | exact BigL_nil] |].
  split; [lia | intros e; discriminate e].
Qed.

(** * The y = 1 regime and the block phases, put together; the closed set; the main theorem
    (port of [lean/OneRun.lean])

    [yStage]: from [cfg 0 (lv 0 q (twin X T))] (what [oneCounter] leaves) the front's phase ends against the twin
    levels, the second bouncer runs down ([bnc], by induction) and the copy stage [Cp 0 (2q + 4)] starts.
    [deepF]: a carry into the first level [(a, b)] of the copy stage and everything behind it.
    [absorb], [eEnd]: the phases of a block front.
    [Fam]: the configurations the run keeps coming back to; [famStep]: from each of them the run reaches another
    one in at least one step.  [nonhalt]: the machine never halts from blank tape. *)


(** Equal configurations up to arithmetic in the arguments. *)
Ltac aeq := solve [cbn [encs stape sst fst snd]; repeat match goal with
  | |- ?x = ?x => reflexivity
  | |- @eq nat _ _ => lia
  | |- _ = _ => progress f_equal
  end].
Ltac aconv H :=
  first
  [ exact H
  | eapply pg_conv; [exact H | aeq | aeq]
  | eapply ev_conv; [exact H | aeq | aeq]
  | conv H ].

(** ** The second bouncer *)

Lemma dbl : forall a b c d T, S2c (a + 8) (b + 2) (c + 2) (d + 18) T -->+ S2c (a + 4) (b + 8) (c + 20) d T.
Proof. intros a b c d T. es' a b c d & T. Qed.

Lemma lastb : forall b c d T, S2c 4 (b + 2) (c + 2) (d + 18) T -->+ S2c 0 (b + 8) (c + 20) d T.
Proof. intros b c d T. es' b c d & T. Qed.

Lemma bnc : forall j b c d T,
  S2c (4 * j + 4) (b + 2) (c + 2) (d + 18 * j + 18) T -->+ S2c 0 (b + 6 * j + 8) (c + 18 * j + 20) d T.
Proof.
  induction j as [| j IH]; intros b c d T.
  - aconv (lastb b c d T).
  - apply (pp (S2c (4 * j + 4) (b + 8) (c + 20) (d + 18 * j + 18) T)).
    + aconv (dbl (4 * j) b c (d + 18 * j + 18) T).
    + aconv (IH (b + 6) (c + 18) d T).
Qed.

Lemma yeR : forall r, r <= 2 -> forall x X T,
  cfg 0 (lv (x + 4) r (twin (X + 38) T)) -->+ S2c (x + 4) (2 * r + 2) (6 * r + 10) (X + 34 - 6 * r) T.
Proof.
  intros r hr x X T. destruct r as [| [| [| r]]]; [| | | lia].
  - aconv (e_ye0 X x T).
  - aconv (e_ye1 X x T).
  - aconv (e_ye2 X x T).
Qed.

(** From the new front to the copy stage. *)
Lemma yStage : forall q Xt T, q mod 2 = 1 -> 6 * q + 32 <= Xt ->
  cfg 0 (lv 0 q (twin Xt T)) -->+ Cp 0 (2 * q + 4) (enc (6 * q + 14) (Xt - 6 * q - 8) T).
Proof.
  intros q Xt T hq hX.
  destruct (Nat.le_exists_sub 38 Xt ltac:(modlia)) as [X [-> _]].
  destruct (Nat.lt_ge_cases q 3) as [hq3 | hq3].
  - assert (q = 1) by modlia. subst q.
    apply (pp (S2c 0 4 16 (X + 28) T)).
    + aconv (e_ye1z X T).
    + aconv (e_bend 2 14 (X + 8) T).
  - pose proof (Nat.div_mod_eq q 3) as hd. pose proof (Nat.mod_upper_bound q 3 ltac:(lia)) as hr.
    set (r := q mod 3) in *. set (k' := q / 3) in *.
    destruct (Nat.le_exists_sub 1 k' ltac:(lia)) as [k [hk _]].
    apply (ep (cfg 0 (lv (4 * k + 4) r (twin (X + 38) T)))).
    { aconv (phase 0 (k + 1) 0 r (twin (X + 38) T)). }
    apply (pp (S2c (4 * k + 4) (2 * r + 2) (6 * r + 10) (X + 34 - 6 * r) T)).
    { aconv (yeR r ltac:(lia) (4 * k) X T). }
    apply (pp (S2c 0 (2 * r + 6 * k + 8) (6 * r + 18 * k + 28) (X + 34 - 6 * r - 18 * k - 18) T)).
    { aconv (bnc k (2 * r) (6 * r + 8) (X + 34 - 6 * r - 18 * k - 18) T). }
    aconv (e_bend (2 * r + 6 * k + 6) (6 * r + 8 + 18 * k + 18) (X - 6 * r - 18 * k - 4) T).
Qed.

(** ** The carry of the copy stage *)

(** The tape ends that may follow the copy stage's first level directly. *)
Definition T4 (i : nat) : Prop := i = 27 \/ i = 28 \/ i = 30 \/ i = 31.

(** What a carry into the first level [(a, b)] brings back. *)
Definition CopyOut (a b : nat) (s : Sig) (Fs : list (nat * nat)) (j : nat) : Prop :=
  match s with
  | SC => exists a' b' Fs', Fs = (a', b') :: Fs' /\ (Fs' = [] -> T4 j) /\
      ((2 <= b /\ a' = a + 2 /\ b' + 2 = b) \/ (b <= 1 /\ a <= a'))
  | Bv n => b <= 1 /\ a <= n + 1 /\ (Fs = [] -> Bare j)
  | Bz n => b <= 1 /\ a <= n /\ (Fs = [] -> Bare j)
  end.

Lemma copy_tail_ok c i b : T4 i ->
  let '(s, Fs, j, _) := tail_rule c i b in CopyOut (c + 8) (if b then 1 else 0) s Fs j.
Proof.
  intros [-> | [-> | [-> | ->]]]; destruct b; cbn [tail_rule tail_entry tail_entries nth snd bump tick special5 CopyOut];
    first
      [ do 3 eexists; split; [reflexivity |]; split;
        [intros H; try discriminate H; unfold T4; lia | right; lia]
      | split; [lia |]; split; [lia |]; intros H; try discriminate H; unfold Bare; lia ].
Qed.

Lemma copy_tail c i (b : bool) : i < 32 -> T4 i -> forall X,
  exists s Fs j, j < 32 /\ Strong s /\ BigL Fs /\ CopyOut (c + 8) (if b then 1 else 0) s Fs j /\
    X {{A}}> enc (c + 8) (if b then 1 else 0) (tl i) -->+ X {{sst s}}> stape s (encs Fs (tl j)).
Proof.
  intros hi ht X.
  pose proof (tail_run_spec c i b hi) as Hrun.
  pose proof (tail_ok_spec c i b hi) as Hok.
  pose proof (copy_tail_ok c i b ht) as Hcopy.
  destruct (tail_rule c i b) as [[[s Fs] j] route].
  cbn [tail_run tail_ok] in *. destruct Hok as (hj & hs & hFs & _).
  exists s, Fs, j. repeat split; try assumption.
  replace (c + 8) with (8 + c) by lia. apply Hrun.
Qed.

Lemma copy_cross_ok (b : bool) c s Fs j :
  Strong s -> (Fs = [] -> s = SC -> CEnd j) ->
  let '(s', Fs') := lstep (b, c + 2) (s, Fs) in
  CopyOut (c + 8) (if b then 1 else 0) s' Fs' j.
Proof.
  intros hs he. destruct s as [| n | n]; cbn [Strong] in hs.
  - destruct b; cbn [lstep CopyOut]; repeat split; try lia;
      intro e; apply bare_of_cend; exact (he e eq_refl).
  - destruct n as [| n]; [lia |].
    destruct b; cbn [lstep CopyOut];
      first [do 3 eexists; split; [reflexivity |]; split; [discriminate | right; lia]
            | split; [lia |]; split; [lia | discriminate]].
  - do 6 (destruct n as [| n]; [lia |]).
    destruct b; cbn [lstep CopyOut];
      first [do 3 eexists; split; [reflexivity |]; split; [discriminate | right; lia]
            | split; [lia |]; split; [lia | discriminate]].
Qed.

Lemma deepF : forall a b Ls, BigL Ls -> forall i, i < 32 -> (Ls = [] -> T4 i) -> 8 <= a -> forall X,
  exists s Fs j, j < 32 /\ Strong s /\ BigL Fs /\ CopyOut a b s Fs j /\
    X {{A}}> encs ((a, b) :: Ls) (tl i) -->+ X {{sst s}}> stape s (encs Fs (tl j)).
Proof.
  intros a b Ls hL i hi ht ha X.
  destruct (Nat.le_exists_sub 8 a ha) as [c [-> _]].
  destruct (Nat.lt_ge_cases b 2) as [hb | hb].
  - destruct Ls as [| l Ls].
    + destruct b as [| [| b]]; [| | lia].
      * exact (copy_tail c i false hi (ht eq_refl) X).
      * exact (copy_tail c i true hi (ht eq_refl) X).
    + destruct (small_digit b hb) as [zb ->].
      destruct (deep (l :: Ls) hL ltac:(discriminate) i hi (Zl (zb, c + 2) X))
        as (s & Fs & j & hj & hs & hF & he & H).
      pose proof (cross_big zb c (l :: Ls) i s Fs j X hj hs hF H) as K.
      pose proof (copy_cross_ok zb c s Fs j hs he) as HC.
      destruct (lstep (zb, c + 2) (s, Fs)) as [s' Fs'].
      destruct K as (hs' & hF' & _ & H').
      exists s', Fs', j. repeat split; assumption.
  - destruct (Nat.le_exists_sub 2 b hb) as [b' [-> _]].
    exists SC, ((c + 10, b') :: Ls), i. split; [exact hi |]. split; [exact I |].
    split; [apply BigL_lv; [unfold BigLv; modlia | exact hL] |]. split.
    + exists (c + 10), b', Ls. split; [reflexivity |]. split; [exact ht |]. left; lia.
    + aconv (tick_digit (c + 8) b' X (encs Ls (tl i))).
Qed.

(** ** The phases of a block front *)

Ltac d3 Y := pose proof (Nat.div_mod_eq Y 3); pose proof (Nat.mod_upper_bound Y 3 ltac:(lia)).

(** The sweeps of a phase, with the count [Y] split as [3 (Y / 3) + Y mod 3]. *)
Lemma phase3 : forall p X Y R, cfg p (lv X Y R) -->* cfg p (lv (X + 4 * (Y / 3)) (Y mod 3) R).
Proof.
  intros. pose proof (phase p (Y / 3) X (Y mod 3) R) as h. rewrite <- (Nat.div_mod_eq Y 3) in h. exact h.
Qed.

(* A full phase: count down the front, then absorb the block(s) behind it. *)
Lemma absorb k X Y v M R :
  2 <= X + 4 * (Y / 3) -> 2 <= v -> block_need k <= M ->
  cfg 0 (lv X Y (block_tape k v M R)) -->+
    cfg 0 (lv (X + 4 * (Y / 3) + v + block_gain k)
              (M - block_need k + block_credit k + Y mod 3) R).
Proof.
  intros h1 hv hM. d3 Y.
  destruct (Nat.le_exists_sub 2 _ h1) as [x [hx _]].
  destruct (Nat.le_exists_sub 2 v hv) as [v' [-> _]].
  destruct (Nat.le_exists_sub (block_need k) M hM) as [m [-> _]].
  pose proof (phase3 0 X Y (block_tape k (v' + 2) (m + block_need k) R)) as HP.
  rewrite hx in HP. apply (ep _ _ _ HP). aconv (block_reset k (Y mod 3) m v' x R ltac:(lia)).
Qed.

(** The last phase of a block front: sweeps, then the phase end with the carry into everything behind it. *)
Lemma eEnd : forall X Y R, DeepT R -> 2 <= X + 4 * (Y / 3) ->
  exists s T', DeepT T' /\ cfg 0 (lv X Y R) -->+ nres (Y mod 3) 0 (X + 4 * (Y / 3) - 2) s T'.
Proof.
  intros X Y R hR h1. d3 Y.
  pose proof (phase3 0 X Y R) as h.
  replace (X + 4 * (Y / 3)) with (X + 4 * (Y / 3) - 2 + 2) in h by lia.
  destruct (nEnd (Y mod 3) ltac:(lia) 0 (X + 4 * (Y / 3) - 2) R hR) as [s [T' [hT h2]]].
  exists s, T'. split; [exact hT |]. exact (ep _ _ _ h h2).
Qed.

(** ** The closed set *)

(** The configurations the run keeps coming back to: a clean phase start, the start of the [y = 1] regime
    ([cfgOne]), and a copy stage; each with the tape behind it in the closed set [DeepT] (or [BigL]), and with
    the sizes that keep the next stage going. *)
Definition Fam (c : Q * tape) : Prop :=
  (exists p y T, c = cfg p (lv 0 y T) /\ DeepT T /\ p mod 2 = 0 /\ 5 * p + 40 <= y) \/
  (exists p X T, c = cfgOne p X T /\ DeepT T /\ p mod 2 = 0 /\ 6 * p + 44 <= X) \/
  (exists n wa a b Ls i, c = Cp n wa (encs ((a, b) :: Ls) (tl i)) /\ (wa = 6 \/ wa = 10 \/ wa = 14 \/ 18 <= wa) /\
    BigL Ls /\ i < 32 /\ (Ls = [] -> T4 i) /\ 20 <= a /\ 22 <= a + b - b mod 2 /\ 16 <= n + b).

Lemma famNres : forall r, r <= 2 -> forall p x s T, DeepT T -> p mod 2 = 0 ->
  5 * p + 50 <= x + 2 -> 6 * p + 44 <= x + 2 -> Fam (nres r p x s T).
Proof.
  intros r hr p x s T hT hp h1 h2.
  destruct r as [| [| [| r]]]; [| | | lia]; destruct s as [| n | n]; cbn [nres].
  - left. exists (p + 2), (x + 2), T. split; [reflexivity |]. split; [exact hT |]. split; modlia.
  - right; left. exists p, (x + 2), T. split; [reflexivity |]. split; [exact hT |]. split; lia.
  - right; left. exists p, (x + 2), T. split; [reflexivity |]. split; [exact hT |]. split; lia.
  - right; left. exists p, (x + 4), T. split; [reflexivity |]. split; [exact hT |]. split; lia.
  - left. exists (p + 2), (x + 2), T. split; [reflexivity |]. split; [exact hT |]. split; modlia.
  - left. exists (p + 2), (x + 2), T. split; [reflexivity |]. split; [exact hT |]. split; modlia.
  - left. exists (p + 2), (x + 4), T. split; [reflexivity |]. split; [exact hT |]. split; modlia.
  - left. exists (p + 2), (x + 4), T. split; [reflexivity |]. split; [exact hT |]. split; modlia.
  - left. exists (p + 2), (x + 4), T. split; [reflexivity |]. split; [exact hT |]. split; modlia.
Qed.

Lemma eFam : forall X Y R, DeepT R -> 50 <= X -> exists c', Fam c' /\ cfg 0 (lv X Y R) -->+ c'.
Proof.
  intros X Y R hR h. d3 Y.
  destruct (eEnd X Y R hR ltac:(lia)) as [s [T' [hT h2]]].
  eexists. split; [| exact h2]. apply famNres; [lia | exact hT | reflexivity | lia | lia].
Qed.

(** The block fronts that [Cq] makes end their phases in the closed set. *)
Lemma finBlock k X Y v M F :
  DeepT F -> 2 <= X + 4 * (Y / 3) -> 2 <= v -> block_need k <= M ->
  50 <= X + 4 * (Y / 3) + v + block_gain k ->
  exists c', Fam c' /\ cfg 0 (lv X Y (block_tape k v M F)) -->+ c'.
Proof.
  intros hF hXY hv hM hX.
  destruct (eFam _ (M - block_need k + block_credit k + Y mod 3) F hF hX) as (c' & hc & H).
  exists c'. split; [exact hc |].
  eapply pp; [apply absorb; assumption | exact H].
Qed.

Lemma finG : forall n w v M F, DeepT F -> 13 <= n -> 2 <= w -> 6 <= v -> 12 <= M ->
  exists c', Fam c' /\ cfg 0 (lv 0 (n + 2) (Bk 10 (w + 6) (Bk v M F))) -->+ c'.
Proof.
  intros n w v M F hF hn hw hv hM. d3 (n + 2).
  assert (hX : 2 <= 0 + 4 * ((n + 2) / 3)) by lia.
  pose proof (absorb Plain 0 (n + 2) 10 (w + 6) (Bk v M F) hX ltac:(lia) ltac:(cbn; lia)) as HA.
  set (X := 0 + 4 * ((n + 2) / 3) + 10 + block_gain Plain) in HA.
  set (Y := w + 6 - block_need Plain + block_credit Plain + (n + 2) mod 3) in HA.
  assert (hlarge : 50 <= X + 4 * (Y / 3) + v + block_gain Plain) by (unfold X; cbn [block_gain]; lia).
  destruct (finBlock Plain X Y v M F hF ltac:(lia) ltac:(lia) ltac:(cbn; lia) hlarge) as (c' & hc & K).
  exists c'. split; [exact hc | exact (pp _ _ _ HA K)].
Qed.

Lemma cqFam : forall n wa v0 M F, DeepT F -> (wa = 6 \/ wa = 10 \/ wa = 14 \/ 18 <= wa) ->
  (v0 = 2 \/ v0 = 6) -> 17 <= M -> 15 <= n ->
  exists c', Fam c' /\ Cq (n + 2) (wa - 1) (enc v0 M F) -->+ c'.
Proof.
  intros n wa v0 M F hF hw hv0 hM hn.
  destruct (Nat.le_exists_sub 12 M ltac:(lia)) as [m [-> _]].
  assert (Hwidth : exists k, wa - 1 = copy_width k).
  { destruct hw as [-> | [-> | [-> | hw]]].
    - now exists Narrow.
    - now exists WithZero.
    - now exists WithFour.
    - exists (Wide (wa - 16)). cbn [copy_width]. lia. }
  destruct Hwidth as [k Hwidth]. rewrite Hwidth.
  pose proof (copy_blocks_spec k v0 m n F hv0) as H.
  assert (Hfinish : exists c', Fam c' /\ cfg 0 (lv 0 (n + 2) (copy_blocks k v0 m F)) -->+ c').
  { destruct k as [| | | w]; cbn [copy_blocks]; d3 (n + 2).
    - apply (finBlock Plain); cbn [block_need block_gain]; try exact hF; lia.
    - apply (finBlock ZeroBlock); cbn [block_need block_gain]; try exact hF; lia.
    - apply (finBlock FourBlock); cbn [block_need block_gain]; try exact hF; lia.
    - (* From [wa >= 18] the wide block is large enough for an ordinary phase. *)
      assert (2 <= w) by (cbn [copy_width] in *; lia).
      apply finG; try exact hF; lia. }
  destruct Hfinish as (c' & hc & K). exists c'. split; [exact hc | exact (pp _ _ _ H K)].
Qed.

(** ** Each family comes back to the closed set *)

Lemma stepN : forall p y T, DeepT T -> p mod 2 = 0 -> 5 * p + 40 <= y ->
  exists c', Fam c' /\ cfg p (lv 0 y T) -->+ c'.
Proof.
  intros p y T hT hp hy. d3 y.
  destruct (Nat.le_exists_sub 1 (y / 3) ltac:(lia)) as [k [hk _]].
  pose proof (phase p (k + 1) 0 (y mod 3) T) as h1.
  replace (3 * (k + 1) + y mod 3) with y in h1 by lia.
  replace (0 + 4 * (k + 1)) with (4 * k + 2 + 2) in h1 by lia.
  destruct (nEnd (y mod 3) ltac:(lia) p (4 * k + 2) T hT) as [s [T' [hT' h2]]].
  eexists. split; [| exact (ep _ _ _ h1 h2)].
  apply famNres; [lia | exact hT' | exact hp | lia | lia].
Qed.

Lemma stepOne : forall p X T, DeepT T -> p mod 2 = 0 -> 6 * p + 44 <= X ->
  exists c', Fam c' /\ cfgOne p X T -->+ c'.
Proof.
  intros p X T hT hp hX.
  destruct (Nat.le_exists_sub 6 X ltac:(lia)) as [X' [-> _]].
  pose proof (oneCounter p X' T) as h1.
  pose proof (yStage (p + 1) X' T ltac:(modlia) ltac:(lia)) as h2.
  destruct hT as [Ls [i [-> [hL [hi hb]]]]].
  eexists. split; [| exact (pp _ _ _ h1 h2)].
  right; right. exists 0, (2 * (p + 1) + 4), (6 * (p + 1) + 14), (X' - 6 * (p + 1) - 8), Ls, i.
  split; [reflexivity |]. split; [modlia |]. split; [exact hL |]. split; [exact hi |]. split.
  { intros e. destruct (hb e) as [-> | [-> | ->]]; unfold T4; lia. }
  split; [lia |]. split; [modlia | lia].
Qed.

Lemma bigL_tail : forall a b Ls, BigL ((a, b) :: Ls) -> 1 <= a -> BigL Ls.
Proof. intros a b Ls h ha. inversion h; subst; [assumption | lia]. Qed.

Lemma stepCp : forall n wa a b Ls i, (wa = 6 \/ wa = 10 \/ wa = 14 \/ 18 <= wa) -> BigL Ls -> i < 32 ->
  (Ls = [] -> T4 i) -> 20 <= a -> 22 <= a + b - b mod 2 -> 16 <= n + b ->
  exists c', Fam c' /\ Cp n wa (encs ((a, b) :: Ls) (tl i)) -->+ c'.
Proof.
  intros n wa a b Ls i hw hL hi ht ha hab hnb.
  destruct (Nat.le_exists_sub 2 wa ltac:(lia)) as [w [-> _]].
  pose proof (e_cpx n w (encs ((a, b) :: Ls) (tl i))) as h1.
  destruct (deepF a b Ls hL i hi ht ltac:(lia) (LX n w)) as [s [Fs [j [hj [hs [hF [hout h2]]]]]]].
  destruct s as [| N | N]; cbn [CopyOut] in hout.
  - destruct hout as [a' [b' [Fs' [-> [ht' hcase]]]]].
    cbn [sst stape encs] in h2.
    destruct (enc_head a' b' (encs Fs' (tl j))) as [T' hT']. rewrite hT' in h2.
    pose proof (e_cpC n w T') as h3.
    exists (Cp (n + 2) (w + 2) ([1]%sym *> T')). split.
    + right; right. exists (n + 2), (w + 2), a', b', Fs', j.
      split; [cbn [encs]; rewrite hT'; reflexivity |]. split; [exact hw |].
      split; [exact (bigL_tail a' b' Fs' hF ltac:(lia)) |]. split; [exact hj |]. split; [exact ht' |].
      destruct hcase as [[hb2 [-> hb']] | [hb1 ha']].
      * subst b. split; [lia |]. split; [modlia | lia].
      * split; [lia |]. split; [modlia | modlia].
    + exact (pp _ _ _ h1 (pp _ _ _ h2 h3)).
  - destruct hout as [hb1 [hN hnil]].
    destruct (Nat.le_exists_sub 1 N ltac:(lia)) as [m [-> _]].
    pose proof (e_cpBv m n w (encs Fs (tl j))) as h3.
    destruct (cqFam n (w + 2) 2 m (encs Fs (tl j)) (ex_intro _ Fs (ex_intro _ j (conj eq_refl (conj hF (conj hj hnil)))))
      hw (or_introl eq_refl) ltac:(modlia) ltac:(modlia)) as [c' [hc h4]].
    replace (w + 2 - 1) with (w + 1) in h4 by lia.
    exists c'. split; [exact hc |]. exact (pp _ _ _ h1 (pp _ _ _ h2 (pp _ _ _ h3 h4))).
  - destruct hout as [hb1 [hN hnil]].
    destruct (Nat.le_exists_sub 6 N ltac:(modlia)) as [m [-> _]].
    pose proof (e_cpBz m n w (encs Fs (tl j))) as h3.
    destruct (cqFam n (w + 2) 6 (m + 1) (encs Fs (tl j)) (ex_intro _ Fs (ex_intro _ j (conj eq_refl (conj hF (conj hj hnil)))))
      hw (or_intror eq_refl) ltac:(modlia) ltac:(modlia)) as [c' [hc h4]].
    replace (w + 2 - 1) with (w + 1) in h4 by lia.
    exists c'. split; [exact hc |]. exact (pp _ _ _ h1 (pp _ _ _ h2 (pp _ _ _ h3 h4))).
Qed.

Lemma famStep : forall c, Fam c -> exists c', Fam c' /\ c -->+ c'.
Proof.
  intros c [h | [h | h]].
  - destruct h as (p & y & T & -> & hT & hp & hy). exact (stepN p y T hT hp hy).
  - destruct h as (p & X & T & -> & hT & hp & hX). exact (stepOne p X T hT hp hX).
  - destruct h as (n & wa & a & b & Ls & i & -> & hw & hL & hi & ht & ha & hab & hnb).
    exact (stepCp n wa a b Ls i hw hL hi ht ha hab hnb).
Qed.

(** ** The main theorem *)

(** The machine never halts from blank tape: the run reaches the clean phase start of step 58,429 ([start]), which
    is in the closed set [Fam], and from every configuration of [Fam] the run reaches another one in at least one
    step ([famStep]). *)
Theorem nonhalt : ~ halts tm c0.
Proof.
  apply (multistep_nonhalt tm c0 (cfg 2 (lv 0 72 (lv 12 26 R3)))); [exact start |].
  apply (progress_nonhalt tm Fam); [exact famStep |].
  left. exists 2, 72, (lv 12 26 R3). split; [reflexivity |]. split; [exact start_deep |]. split; [reflexivity | lia].
Qed.

End TM1.
Print Assumptions TM1.nonhalt.

(* PR #138: the same invariant reached from a second blank start. *)
Module TM2.
Import TM1.
Definition tm := Eval compute in (TM_from_str "1RB0RE_1LC1RD_1LA0LC_0RA1RF_1RD0LB_1RA---").
Definition entry := cfg 2 (lv 0 3912 (encs [(2,6)] (tl 9))).

(* Use bounded chunks of the library's simulator, as in Bouncer_v3. *)
Fixpoint run_chunks n k rem c :=
  match n with
  | 0 => multistep_c TM1.tm rem c
  | S n => match multistep_c TM1.tm k c with
           | Some d => run_chunks n k rem d | None => None end
  end.
Lemma run_chunks_sound n k rem c d :
  run_chunks n k rem c = Some d -> c -[TM1.tm]->* d.
Proof.
  revert c. induction n; intros c; cbn [run_chunks].
  - intro H. apply evstep_c_spec; eauto.
  - destruct (multistep_c TM1.tm k c) eqn:E; [|discriminate].
    intro H. eapply evstep_trans; [apply evstep_c_spec; eauto|now apply IHn].
Qed.

Lemma seed : (B;; tape0) -[TM1.tm]->* entry.
Proof. apply (run_chunks_sound 8814 8815 3781). native_check_eq. Qed.

Lemma entry_ok : Fam entry.
Proof.
  left. exists 2, 3912, (encs [(2,6)] (tl 9)).
  split; [reflexivity|]. split; [|split; [reflexivity|lia]].
  exists [(2,6)], 9. split; [reflexivity|].
  split; [apply BigL_lv; [bigv|constructor]|].
  split; [lia|discriminate].
Qed.
Lemma nonhalt_B : ~halts TM1.tm (B;; tape0).
Proof. eapply multistep_nonhalt; [apply seed|eapply progress_nonhalt; [apply famStep|apply entry_ok]]. Qed.

Definition ren q := match q with A=>B | B=>C | C=>A | q=>q end.
Lemma perm_start : Perm (flip tm) TM1.tm ren.
Proof.
  split.
  - intros q s H; destruct q,s; cbv in H |- *; congruence.
  - intros q s w d p H; destruct q,s; cbv in H |- *; inversion H; reflexivity.
Qed.
Theorem nonhalt : ~halts tm c0.
Proof.
  intro H. apply nonhalt_B.
  exact (perm_halts _ _ _ A tape0 perm_start (flip_halts _ _ H)).
Qed.
End TM2.
Print Assumptions TM2.nonhalt.
