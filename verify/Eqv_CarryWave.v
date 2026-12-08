From BusyCoq Require Import Individual62.
Require Import Lia List PeanoNat.
Import ListNotations.
Require Import String.

(** * Three holdouts that halt iff one carry-wave map gets stuck

    tm1 = 1RB1RA_1LC0RC_1RE0LD_0RE0LF_1RA---_1RB1LF   (bbchallenge 141118)
    tm2 = 1RB1RC_1LC0LE_1RD1RC_1LB0RA_---0LF_1RD1LF   (bbchallenge 41157)
    tm3 = 1RB0LD_1LC1RD_0LE1LA_0RB1RD_---0LF_1RA1LF   (bbchallenge 141594)

    All three are BB(6) holdouts.  Their tables are several transitions apart,
    even up to renaming states, so no table-level reduction links them.  They
    are linked through one map [next] on lists of digits:

        halts tmK c0 <-> iter_halts next [26; 13; 9; 6]      (K = 1, 2, 3)

    and so [eqv12], [eqv13]: the three machines halt together.  Neither of the
    three is decided; this turns three open holdouts into one question.

    The tape.  Digits are blocks of 1s, each followed by one 0; lists of digits
    are written nearest the head first.  At a cycle start ([S1], [S2], [P3])
    the four lowest digits are 14 7 6 4, at the right end of the tape.  A cycle
    adds 48 to the next digit [x] and starts a carry wave of value [a = x+61]
    on it ([W1], [W2], [W3]).  The wave walks left, one digit per pass:

    - odd [a = 2j+3] on a digit [y]: the digit [j+2] stays behind and the wave
      goes on with value [y+j+1] (tm1, tm2: zigzags inside the digit; tm3: a
      gap of two 0s moves left and halves the block, which holds [a+1] 1s);
    - even [a = 2j+2] on a digit [y]: the digit becomes [j+4], its left
      neighbour [y+j+1], and the head runs back right to the next cycle start;
    - at the left end of the tape [y = 0]; there [a = 1] halts all three.

    [wave], [waveL] and [next] are this map ([waveL] with explicit fuel; the
    fuel is never used up, see [waveL_fuel]).  The step rules of each machine
    are proved for all values of their parameters by [execute] and
    [execute_with_shift_rule]; the zigzags, rounds and sweeps by induction.
    [wave_sim] composes them for any machine that has the five rules of the
    section [Sim]; [halts_iff] from [TM.v] finishes each machine.

    Lean versions: holdouts/<machine>/lean/Wave.lean ([halts_iff]) for tm1 and
    tm2, and holdouts/1RB0LD_1LC1RD_0LE1LA_0RB1RD_---0LF_1RA1LF/lean/SameOrbit.lean
    ([halts_iff_iter]) for tm3, in
    https://github.com/fractal-geometry-explorer/busy-beaver-explorer. *)

Module CarryWave.

Open Scope string.
Definition tm1 := Eval compute in (TM_from_str "1RB1RA_1LC0RC_1RE0LD_0RE0LF_1RA---_1RB1LF").
Definition tm2 := Eval compute in (TM_from_str "1RB1RC_1LC0LE_1RD1RC_1LB0RA_---0LF_1RD1LF").
Definition tm3 := Eval compute in (TM_from_str "1RB0LD_1LC1RD_0LE1LA_0RB1RD_---0LF_1RA1LF").
Close Scope string.
Open Scope list.
Notation "c -1->+ c'" := (c -[ tm1 ]->+ c') (at level 40).
Notation "c -1->* c'" := (c -[ tm1 ]->* c') (at level 40).
Notation "c -2->+ c'" := (c -[ tm2 ]->+ c') (at level 40).
Notation "c -2->* c'" := (c -[ tm2 ]->* c') (at level 40).
Notation "c -3->+ c'" := (c -[ tm3 ]->+ c') (at level 40).
Notation "c -3->* c'" := (c -[ tm3 ]->* c') (at level 40).

(** * The carry-wave map *)

Open Scope nat.

(** The wave at the left end of the tape (no digit further left); [None] is a
    halt.  [fuel] only makes the recursion structural: [waveL_fuel]. *)
Fixpoint waveL (fuel a : nat) (ps : list nat) : option (list nat) :=
  match fuel with
  | O => None
  | S fuel' =>
    if Nat.eqb a 1 then None
    else if Nat.odd a then waveL fuel' (a / 2) (a / 2 + 1 :: ps)
    else Some (rev ps ++ [a / 2 + 3; a / 2])
  end.

(** The wave of value [a] on the digit [y], digits [rs] further left, digits
    [ps] already written to its right (nearest first). *)
Fixpoint wave (a : nat) (rs ps : list nat) : option (list nat) :=
  match rs with
  | [] => waveL (S a) a ps
  | y :: rs' =>
    if Nat.odd a then wave (y + a / 2) rs' (a / 2 + 1 :: ps)
    else Some (rev ps ++ (a / 2 + 3) :: (y + a / 2) :: rs')
  end.

(** One cycle: the low digit [x] gains 48 and a wave of value [x + 61] starts
    on it. *)
Definition next (ds : list nat) : option (list nat) :=
  match ds with
  | [] => None
  | x :: rs => wave (x + 61) rs []
  end.

(** The digits at the first cycle start, reached from blank tape by all three
    machines. *)
Definition d0 := [26; 13; 9; 6].

Lemma half_odd j : (2 * j + 3) / 2 = j + 1.
Proof. symmetry. apply (Nat.div_unique _ 2 _ 1); lia. Qed.

Lemma half_even j : (2 * j + 2) / 2 = j + 1.
Proof. symmetry. apply (Nat.div_unique _ 2 _ 0); lia. Qed.

Lemma odd_odd j : Nat.odd (2 * j + 3) = true.
Proof.
  replace (2 * j + 3) with (1 + 2 * (j + 1)) by lia.
  rewrite Nat.odd_add_mul_2. reflexivity.
Qed.

Lemma odd_even j : Nat.odd (2 * j + 2) = false.
Proof.
  replace (2 * j + 2) with (0 + 2 * (j + 1)) by lia.
  rewrite Nat.odd_add_mul_2. reflexivity.
Qed.

(** Every [a >= 1] is [1], [2j+2] or [2j+3]. *)
Lemma parity a : 1 <= a -> a = 1 \/ (exists j, a = 2 * j + 2) \/ (exists j, a = 2 * j + 3).
Proof.
  intros H. destruct (Nat.Even_or_Odd a) as [[k E] | [k E]].
  - right. left. exists (k - 1). lia.
  - destruct k as [|k]; [left; lia | right; right; exists k; lia].
Qed.

(** The fuel of [waveL] is enough: any fuel above [a] gives the same answer. *)
Lemma waveL_fuel n m a ps : a < n -> a < m -> waveL n a ps = waveL m a ps.
Proof.
  revert m a ps. induction n as [|n IH]; intros m a ps Hn Hm; [lia|].
  destruct m as [|m]; [lia|]. cbn [waveL].
  destruct (Nat.eqb a 1) eqn:E1; [reflexivity|].
  destruct (Nat.odd a) eqn:E2; [|reflexivity].
  apply Nat.eqb_neq in E1.
  assert (a / 2 < a - 1).
  { destruct a as [|a]; [discriminate|].
    destruct (parity (S a)) as [H|[[j H]|[j H]]]; [lia | lia | |].
    - rewrite H, odd_even in E2. discriminate.
    - rewrite H, half_odd. lia. }
  apply IH; lia.
Qed.

(** * Composing the rules *)

Definition Pos (l : list nat) : Prop := forall x, In x l -> 1 <= x.
Definition Big (l : list nat) : Prop := forall x, In x l -> 2 <= x.
Definition Inv (ds : list nat) : Prop := ds <> [] /\ Pos ds.

Lemma pos_cons x l : Pos (x :: l) <-> 1 <= x /\ Pos l.
Proof.
  unfold Pos. split.
  - intros H. split; [apply H; left; reflexivity | intros y Hy; apply H; right; exact Hy].
  - intros [H1 H2] y [Hy|Hy]; [subst; exact H1 | auto].
Qed.

Lemma big_cons x l : Big (x :: l) <-> 2 <= x /\ Big l.
Proof.
  unfold Big. split.
  - intros H. split; [apply H; left; reflexivity | intros y Hy; apply H; right; exact Hy].
  - intros [H1 H2] y [Hy|Hy]; [subst; exact H1 | auto].
Qed.

Lemma big_nil : Big [].
Proof. intros x []. Qed.

Lemma inv_out ps u v rs : Big ps -> 1 <= u -> 1 <= v -> Pos rs -> Inv (rev ps ++ u :: v :: rs).
Proof.
  intros Hp Hu Hv Hr. split.
  - intros E. destruct (rev ps); discriminate.
  - intros x Hx. apply in_app_or in Hx. destruct Hx as [Hx | [<- | [<- | Hx]]]; auto.
    apply in_rev in Hx. apply Hp in Hx. lia.
Qed.

Section Sim.

Variable tm : TM.
Variable S : list nat -> Q * tape.
Variable W : nat -> list nat -> list nat -> Q * tape.

Hypothesis Hcycle : forall x rs, S (x :: rs) -[ tm ]->+ W (x + 61) rs [].
Hypothesis Hodd : forall j y rs ps, Big ps ->
  W (2 * j + 3) (y :: rs) ps -[ tm ]->+ W (y + j + 1) rs (j + 2 :: ps).
Hypothesis Heven : forall j y rs ps, Big ps ->
  W (2 * j + 2) (y :: rs) ps -[ tm ]->+ S (rev ps ++ (j + 4) :: (y + j + 1) :: rs).
Hypothesis Hnil : forall a ps, W a [] ps = W a [0] ps.
Hypothesis Hone : forall ps, Big ps -> halts tm (W 1 [] ps).

Definition Outcome (c : Q * tape) (o : option (list nat)) : Prop :=
  match o with
  | Some ds => c -[ tm ]->+ S ds /\ Inv ds
  | None => halts tm c
  end.

Lemma outcome_pre c c' o : c -[ tm ]->+ c' -> Outcome c' o -> Outcome c o.
Proof.
  destruct o as [ds|]; cbn.
  - intros H [H' I]. split; [eapply progress_trans; eassumption | exact I].
  - intros H H'. eapply halts_evstep; [exact H' | apply progress_evstep, H].
Qed.

Lemma waveL_sim n : forall a ps, 1 <= a -> a < n -> Big ps -> Outcome (W a [] ps) (waveL n a ps).
Proof.
  induction n as [|n IH]; intros a ps Ha Hn Hp; [lia|].
  cbn [waveL]. destruct (parity a Ha) as [-> | [[j ->] | [j ->]]].
  - apply Hone, Hp.
  - replace (Nat.eqb (2 * j + 2) 1) with false by (symmetry; apply Nat.eqb_neq; lia).
    rewrite odd_even, half_even. split.
    + rewrite Hnil. replace (rev ps ++ [j + 1 + 3; j + 1]) with (rev ps ++ (j + 4) :: (0 + j + 1) :: [])
        by (f_equal; f_equal; lia). apply Heven, Hp.
    + apply inv_out; auto; [lia | lia | intros x []].
  - replace (Nat.eqb (2 * j + 3) 1) with false by (symmetry; apply Nat.eqb_neq; lia).
    rewrite odd_odd, half_odd.
    apply (outcome_pre _ (W (j + 1) [] (j + 2 :: ps))).
    + rewrite Hnil. replace (j + 1) with (0 + j + 1) at 1 by lia. apply Hodd, Hp.
    + replace (j + 1 + 1) with (j + 2) by lia. apply IH; [lia | lia |].
      apply big_cons. split; [lia | exact Hp].
Qed.

Lemma wave_sim rs : forall a ps, 2 <= a -> Pos rs -> Big ps -> Outcome (W a rs ps) (wave a rs ps).
Proof.
  induction rs as [|y rs IH]; intros a ps Ha Hr Hp.
  - apply waveL_sim; auto; lia.
  - apply pos_cons in Hr. destruct Hr as [Hy Hr].
    cbn [wave]. destruct (parity a) as [-> | [[j ->] | [j ->]]]; [lia | lia | |].
    + rewrite odd_even, half_even. split.
      * replace (j + 1 + 3) with (j + 4) by lia. replace (y + (j + 1)) with (y + j + 1) by lia.
        apply Heven, Hp.
      * apply inv_out; auto; lia.
    + rewrite odd_odd, half_odd.
      apply (outcome_pre _ (W (y + j + 1) rs (j + 2 :: ps))); [apply Hodd, Hp|].
      replace (y + (j + 1)) with (y + j + 1) by lia. replace (j + 1 + 1) with (j + 2) by lia.
      apply IH; [lia | exact Hr |]. apply big_cons. split; [lia | exact Hp].
Qed.

Lemma next_sim ds : Inv ds ->
  match next ds with
  | Some ds' => S ds -[ tm ]->+ S ds' /\ Inv ds'
  | None => halts tm (S ds)
  end.
Proof.
  intros [Hn Hp]. destruct ds as [|x rs]; [congruence|].
  apply pos_cons in Hp. destruct Hp as [_ Hp].
  change (Outcome (S (x :: rs)) (wave (x + 61) rs [])).
  apply (outcome_pre _ _ _ (Hcycle x rs)).
  apply wave_sim; [lia | exact Hp | exact big_nil].
Qed.

Theorem sim_halts_iff : c0 -[ tm ]->* S d0 -> (halts tm c0 <-> iter_halts next d0).
Proof.
  intros H. rewrite (halts_evstep_iff _ _ _ H).
  apply (halts_iff tm (list nat) d0 next S Inv).
  - apply next_sim.
  - split; [discriminate|]. intros x Hx. repeat destruct Hx as [<- | Hx]; try lia. destruct Hx.
Qed.

End Sim.

(** * Tapes made of digits *)

Open Scope sym.

(** Digits nearest first, each followed (away from the head) by one 0, then
    blank tape. *)
Fixpoint enc (ds : list nat) : side :=
  match ds with
  | [] => const 0
  | d :: ds' => [1]^^d *> 0 >> enc ds'
  end.

(** The four fixed low digits and the 2 after them, during a wave. *)
Definition F5 : list nat := [14; 7; 6; 4; 2].

(** The digits [ps] a wave has written to its right, then the low digits. *)
Definition RT (ps : list nat) : side := enc (ps ++ F5).

Lemma RT_cons p ps : RT (p :: ps) = [1]^^p *> 0 >> RT ps.
Proof. reflexivity. Qed.

Lemma RT_nil : RT [] = [1]^^14 *> 0 >> enc [7; 6; 4; 2].
Proof. reflexivity. Qed.

Lemma enc_nil0 : enc [0%nat] = enc [].
Proof. cbn. symmetry. apply const_unfold. Qed.

Lemma rev_cons_app (x : nat) l r : rev (x :: l) ++ r = rev l ++ x :: r.
Proof. cbn [rev]. rewrite <- app_assoc. reflexivity. Qed.

Lemma enc_rev_app r rs ls : enc (rev (r :: rs) ++ ls) = enc (rev rs ++ r :: ls).
Proof. cbn [rev]. rewrite <- app_assoc. reflexivity. Qed.

(** A run of [n] steps from blank tape to a configuration without variables,
    evaluated by [vm_compute]. *)
Ltac run_from_blank k :=
  apply without_counter with (n := k); apply multistep_c_spec;
  vm_compute; repeat f_equal; apply const_unfold.

Lemma lpow1_S n (X : side) : [1]^^n *> 1 >> X = [1]^^(S n) *> X.
Proof. induction n as [|n IH]; [reflexivity | cbn in *; rewrite IH; reflexivity]. Qed.

Lemma lpow1_add n m (X : side) : [1]^^n *> [1]^^m *> X = [1]^^(n + m) *> X.
Proof. rewrite lpow_add, Str_app_assoc. reflexivity. Qed.

(** * tm1 = 1RB1RA_1LC0RC_1RE0LD_0RE0LF_1RA---_1RB1LF *)

Definition S1 (ds : list nat) : Q * tape :=
  enc ds <* [0] <* [1]^^14 <* [0] <* [1]^^7 <* [0] <* [1]^^6 <* [0] <* [1]^^4 <* [0]
    {{C}}> [1] *> const 0.

Definition W1 (a : nat) (rs ps : list nat) : Q * tape :=
  enc rs <* [0] <* [1]^^a {{C}}> [1;1;0] *> RT ps.

(** The zigzag inside a digit: [L 0 1^p 0 C> 1^n 0 0 1^r 0 R]. *)
Definition Z1 (p n r : nat) (L R : side) : Q * tape :=
  L <* [0] <* [1]^^p <* [0] {{C}}> [1]^^n *> [0;0] *> [1]^^r *> [0] *> R.

(** The sweep to the right: [L D> 0 0 1^d 0 R]. *)
Definition D1 (L : side) (d : nat) (R : side) : Q * tape :=
  L {{D}}> [0;0] *> [1]^^d *> [0] *> R.

Lemma t1_cycle x L :
  L <* [0] <* [1]^^x <* [0] <* [1]^^14 <* [0] <* [1]^^7 <* [0] <* [1]^^6 <* [0] <* [1]^^4 <* [0]
    {{C}}> [1] *> const 0 -1->+
  L <* [0] <* [1]^^x <* [1]^^61 {{C}}> [1;1;0] *> enc F5.
Proof. cbn [enc F5]. execute. Qed.

Lemma t1_w2z q y L R :
  L <* [0] <* [1]^^y <* [0] <* [1]^^(S (S q)) {{C}}> [1;1;0] *> R -1->+ Z1 (S y) q 1 L R.
Proof. unfold Z1. execute_with_shift_rule. Qed.

Lemma t1_zigA p q r L R : Z1 p (S (S (S q))) r L R -1->+ Z1 (S p) (S q) (S r) L R.
Proof. unfold Z1. execute_with_shift_rule. Qed.

Lemma t1_zigB p r L R : Z1 p 2 r L R -1->+ Z1 (S p) 0 (S r) L R.
Proof. unfold Z1. execute_with_shift_rule. Qed.

Lemma t1_zend1 p r L R :
  Z1 p 1 r L R -1->+ L <* [0] <* [1]^^p {{C}}> [1;1;0] *> [1]^^(S r) *> [0] *> R.
Proof. unfold Z1. execute_with_shift_rule. Qed.

Lemma t1_zend0 g p r L R :
  Z1 p 0 r L ([1]^^(S (S g)) *> [0] *> R) -1->+ D1 (L <* [0] <* [1]^^p <* [0] <* [1]^^(S (S (S r)))) g R.
Proof. unfold Z1, D1. execute_with_shift_rule. Qed.

Lemma t1_dsw d g L R :
  D1 L d ([1]^^(S (S g)) *> [0] *> R) -1->+ D1 (L <* [0] <* [1]^^(S (S d))) g R.
Proof. unfold D1. execute_with_shift_rule. Qed.

Lemma t1_dfin L :
  D1 L 12 (enc [7; 6; 4; 2]) -1->+
  L <* [0] <* [1]^^14 <* [0] <* [1]^^7 <* [0] <* [1]^^6 <* [0] <* [1]^^4 <* [0] {{C}}> [1] *> const 0.
Proof. unfold D1. cbn [enc]. execute. Qed.

Lemma t1_halt g R :
  const 0 <* [1] {{C}}> [1;1;0] *> [1]^^(S (S g)) *> [0] *> R -1->*
  [1;0;1;1;1] *> const 0 {{E}}> [1]^^(S (S g)) *> [0] *> R.
Proof. execute. Qed.

Lemma t1_start : c0 -1->* S1 d0.
Proof. unfold S1, d0. cbn [enc]. run_from_blank 6517. Qed.

Lemma t1_zig p m r L R : Z1 p (S (S m)) r L R -1->+ Z1 (S p) m (S r) L R.
Proof. destruct m as [|q]; [apply t1_zigB | apply t1_zigA]. Qed.

Lemma t1_zigs i : forall p n r L R, Z1 p (n + 2 * i) r L R -1->* Z1 (p + i) n (r + i) L R.
Proof.
  induction i as [|i IH]; intros p n r L R.
  - rewrite !Nat.add_0_r. apply evstep_refl.
  - replace (n + 2 * Datatypes.S i) with (Datatypes.S (Datatypes.S (n + 2 * i))) by lia.
    eapply evstep_trans; [apply progress_evstep, t1_zig |].
    replace (p + Datatypes.S i) with (Datatypes.S p + i) by lia.
    replace (r + Datatypes.S i) with (Datatypes.S r + i) by lia.
    apply IH.
Qed.

Lemma t1_sweep ps : forall ds d, Big ps ->
  D1 (enc ds) d (RT ps) -1->+ S1 (rev ps ++ Datatypes.S (Datatypes.S d) :: ds).
Proof.
  induction ps as [|p ps IH]; intros ds d Hp.
  - rewrite RT_nil. eapply progress_trans; [apply (t1_dsw d 12) |]. apply t1_dfin.
  - apply big_cons in Hp. destruct Hp as [Hp1 Hp].
    destruct p as [|[|g]]; [lia | lia |].
    rewrite RT_cons. eapply progress_trans; [apply (t1_dsw d g) |].
    rewrite rev_cons_app. apply (IH (Datatypes.S (Datatypes.S d) :: ds) g Hp).
Qed.

Lemma t1_odd j y rs ps : W1 (2 * j + 3) (y :: rs) ps -1->+ W1 (y + j + 1) rs (j + 2 :: ps).
Proof.
  unfold W1. cbn [enc].
  replace (2 * j + 3) with (Datatypes.S (Datatypes.S (1 + 2 * j))) by lia.
  eapply progress_evstep_trans; [apply t1_w2z |].
  eapply evstep_trans; [apply t1_zigs |].
  apply progress_evstep.
  rewrite RT_cons. replace (y + j + 1) with (Datatypes.S y + j) by lia.
  replace (j + 2) with (Datatypes.S (1 + j)) by lia.
  apply t1_zend1.
Qed.

Lemma t1_even j y rs ps : Big ps ->
  W1 (2 * j + 2) (y :: rs) ps -1->+ S1 (rev ps ++ (j + 4) :: (y + j + 1) :: rs).
Proof.
  intros Hp. unfold W1. cbn [enc].
  replace (2 * j + 2) with (Datatypes.S (Datatypes.S (0 + 2 * j))) by lia.
  eapply progress_trans; [apply t1_w2z |].
  eapply evstep_progress_trans; [apply t1_zigs |].
  destruct ps as [|p ps].
  - rewrite RT_nil. eapply progress_trans; [apply (t1_zend0 12) |].
    replace (j + 4) with (Datatypes.S (Datatypes.S (Datatypes.S (1 + j)))) by lia.
    replace (y + j + 1) with (Datatypes.S y + j) by lia.
    apply t1_dfin.
  - apply big_cons in Hp. destruct Hp as [Hp1 Hp].
    destruct p as [|[|g]]; [lia | lia |].
    rewrite RT_cons. eapply progress_trans; [apply (t1_zend0 g) |].
    replace (j + 4) with (Datatypes.S (Datatypes.S (Datatypes.S (1 + j)))) by lia.
    replace (y + j + 1) with (Datatypes.S y + j) by lia.
    rewrite rev_cons_app.
    apply (t1_sweep ps (Datatypes.S (Datatypes.S (Datatypes.S (1 + j))) :: (Datatypes.S y + j) :: rs) g Hp).
Qed.

Lemma t1_nil a ps : W1 a [] ps = W1 a [0%nat] ps.
Proof. unfold W1. rewrite enc_nil0. reflexivity. Qed.

Lemma t1_one ps : Big ps -> halts tm1 (W1 1 [] ps).
Proof.
  intros Hp. unfold W1. cbn [enc].
  assert (E : [1]^^1 *> [0] *> const 0 = const 0 <* [1]).
  { cbn. rewrite <- const_unfold. reflexivity. }
  destruct ps as [|p ps].
  - rewrite RT_nil. rewrite E.
    eapply halts_evstep; [| apply (t1_halt 12)]. apply halted_halts. reflexivity.
  - apply big_cons in Hp. destruct Hp as [Hp1 Hp].
    destruct p as [|[|g]]; [lia | lia |].
    rewrite RT_cons, E.
    eapply halts_evstep; [| apply t1_halt]. apply halted_halts. reflexivity.
Qed.

Lemma t1_cyc x rs : S1 (x :: rs) -1->+ W1 (x + 61) rs [].
Proof.
  unfold S1, W1. cbn [enc].
  replace (RT []) with (enc F5) by reflexivity.
  replace ([1]^^(x + 61) *> [0] *> enc rs) with ([1]^^61 *> [1]^^x *> [0] *> enc rs)
    by (rewrite lpow1_add; f_equal; f_equal; lia).
  apply t1_cycle.
Qed.

Theorem halts1_iff : halts tm1 c0 <-> iter_halts next d0.
Proof.
  apply (sim_halts_iff tm1 S1 W1 t1_cyc (fun j y rs ps _ => t1_odd j y rs ps) t1_even t1_nil t1_one t1_start).
Qed.

(** * tm2 = 1RB1RC_1LC0LE_1RD1RC_1LB0RA_---0LF_1RD1LF

    The twin of tm1: the same tapes, other states, and a different run back
    to the right end (state C crossing the digits). *)

Definition S2 (ds : list nat) : Q * tape :=
  enc ds <* [0] <* [1]^^14 <* [0] <* [1]^^7 <* [0] <* [1]^^6 <* [0] <* [1]^^4 <* [0]
    {{A}}> [1] *> const 0.

Definition W2 (a : nat) (rs ps : list nat) : Q * tape :=
  enc rs <* [0] <* [1]^^a {{B}}> [1;1;0] *> RT ps.

Definition Z2 (p n r : nat) (L R : side) : Q * tape :=
  L <* [0] <* [1]^^p <* [0] {{A}}> [1]^^n *> [0;0] *> [1]^^r *> [0] *> R.

(** The run to the right: [... 0 1^m C> 0 R], the digit [m] still growing. *)
Definition C2 (m : nat) (ds : list nat) (R : side) : Q * tape :=
  enc ds <* [0] <* [1]^^m {{C}}> [0] *> R.

Lemma t2_cycle x L :
  L <* [0] <* [1]^^x <* [0] <* [1]^^14 <* [0] <* [1]^^7 <* [0] <* [1]^^6 <* [0] <* [1]^^4 <* [0]
    {{A}}> [1] *> const 0 -2->+
  L <* [0] <* [1]^^x <* [1]^^61 {{B}}> [1;1;0] *> enc F5.
Proof. cbn [enc F5]. execute. Qed.

Lemma t2_w2z q y L R :
  L <* [0] <* [1]^^y <* [0] <* [1]^^(S (S q)) {{B}}> [1;1;0] *> R -2->+ Z2 (S y) q 1 L R.
Proof. unfold Z2. execute_with_shift_rule. Qed.

Lemma t2_zigA p q r L R : Z2 p (S (S (S q))) r L R -2->+ Z2 (S p) (S q) (S r) L R.
Proof. unfold Z2. execute_with_shift_rule. Qed.

Lemma t2_zigB p r L R : Z2 p 2 r L R -2->+ Z2 (S p) 0 (S r) L R.
Proof. unfold Z2. execute_with_shift_rule. Qed.

Lemma t2_zend1 p r L R :
  Z2 p 1 r L R -2->+ L <* [0] <* [1]^^p {{B}}> [1;1;0] *> [1]^^(S r) *> [0] *> R.
Proof. unfold Z2. execute_with_shift_rule. Qed.

Lemma t2_zend0 p r L R :
  Z2 p 0 r L R -2->+ L <* [0] <* [1]^^p <* [0] <* [1]^^(S (S r)) {{C}}> [0] *> R.
Proof. unfold Z2. execute_with_shift_rule. Qed.

Lemma t2_cs d L R :
  L {{C}}> [0] *> [1]^^(S (S d)) *> [0] *> R -2->+ L <* [1] <* [0] <* [1]^^(S d) {{C}}> [0] *> R.
Proof. execute_with_shift_rule. Qed.

Lemma t2_cfin L :
  L {{C}}> [0] *> enc F5 -2->+
  L <* [1] <* [0] <* [1]^^14 <* [0] <* [1]^^7 <* [0] <* [1]^^6 <* [0] <* [1]^^4 <* [0] {{A}}> [1] *> const 0.
Proof. cbn [enc F5]. execute. Qed.

Lemma t2_halt g R :
  const 0 <* [1] {{B}}> [1;1;0] *> [1]^^(S (S g)) *> [0] *> R -2->*
  const 0 {{E}}> [0;0;1;0;1;0] *> [1]^^(S (S g)) *> [0] *> R.
Proof. execute. Qed.

Lemma t2_start : c0 -2->* S2 d0.
Proof. unfold S2, d0. cbn [enc]. run_from_blank 6053. Qed.

Lemma t2_zig p m r L R : Z2 p (S (S m)) r L R -2->+ Z2 (S p) m (S r) L R.
Proof. destruct m as [|q]; [apply t2_zigB | apply t2_zigA]. Qed.

Lemma t2_zigs i : forall p n r L R, Z2 p (n + 2 * i) r L R -2->* Z2 (p + i) n (r + i) L R.
Proof.
  induction i as [|i IH]; intros p n r L R.
  - rewrite !Nat.add_0_r. apply evstep_refl.
  - replace (n + 2 * Datatypes.S i) with (Datatypes.S (Datatypes.S (n + 2 * i))) by lia.
    eapply evstep_trans; [apply progress_evstep, t2_zig |].
    replace (p + Datatypes.S i) with (Datatypes.S p + i) by lia.
    replace (r + Datatypes.S i) with (Datatypes.S r + i) by lia.
    apply IH.
Qed.

Lemma t2_sweep ps : forall ds m, Big ps -> C2 m ds (RT ps) -2->+ S2 (rev ps ++ Datatypes.S m :: ds).
Proof.
  induction ps as [|p ps IH]; intros ds m Hp.
  - unfold C2. replace (RT []) with (enc F5) by reflexivity. apply t2_cfin.
  - apply big_cons in Hp. destruct Hp as [Hp1 Hp].
    destruct p as [|[|g]]; [lia | lia |].
    unfold C2. rewrite RT_cons. eapply progress_trans; [apply (t2_cs g) |].
    rewrite rev_cons_app. apply (IH (Datatypes.S m :: ds) (Datatypes.S g) Hp).
Qed.

Lemma t2_odd j y rs ps : W2 (2 * j + 3) (y :: rs) ps -2->+ W2 (y + j + 1) rs (j + 2 :: ps).
Proof.
  unfold W2. cbn [enc].
  replace (2 * j + 3) with (Datatypes.S (Datatypes.S (1 + 2 * j))) by lia.
  eapply progress_evstep_trans; [apply t2_w2z |].
  eapply evstep_trans; [apply t2_zigs |].
  apply progress_evstep.
  rewrite RT_cons. replace (y + j + 1) with (Datatypes.S y + j) by lia.
  replace (j + 2) with (Datatypes.S (1 + j)) by lia.
  apply t2_zend1.
Qed.

Lemma t2_even j y rs ps : Big ps ->
  W2 (2 * j + 2) (y :: rs) ps -2->+ S2 (rev ps ++ (j + 4) :: (y + j + 1) :: rs).
Proof.
  intros Hp. unfold W2. cbn [enc].
  replace (2 * j + 2) with (Datatypes.S (Datatypes.S (0 + 2 * j))) by lia.
  eapply progress_trans; [apply t2_w2z |].
  eapply evstep_progress_trans; [apply t2_zigs |].
  eapply progress_trans; [apply t2_zend0 |].
  replace (j + 4) with (Datatypes.S (Datatypes.S (Datatypes.S (1 + j)))) by lia.
  replace (y + j + 1) with (Datatypes.S y + j) by lia.
  apply (t2_sweep ps ((Datatypes.S y + j) :: rs) (Datatypes.S (Datatypes.S (1 + j))) Hp).
Qed.

Lemma t2_nil a ps : W2 a [] ps = W2 a [0%nat] ps.
Proof. unfold W2. rewrite enc_nil0. reflexivity. Qed.

Lemma t2_one ps : Big ps -> halts tm2 (W2 1 [] ps).
Proof.
  intros Hp. unfold W2. cbn [enc].
  assert (E : [1]^^1 *> [0] *> const 0 = const 0 <* [1]).
  { cbn. rewrite <- const_unfold. reflexivity. }
  destruct ps as [|p ps].
  - rewrite RT_nil. rewrite E.
    eapply halts_evstep; [| apply (t2_halt 12)]. apply halted_halts. reflexivity.
  - apply big_cons in Hp. destruct Hp as [Hp1 Hp].
    destruct p as [|[|g]]; [lia | lia |].
    rewrite RT_cons, E.
    eapply halts_evstep; [| apply t2_halt]. apply halted_halts. reflexivity.
Qed.

Lemma t2_cyc x rs : S2 (x :: rs) -2->+ W2 (x + 61) rs [].
Proof.
  unfold S2, W2. cbn [enc].
  replace (RT []) with (enc F5) by reflexivity.
  replace ([1]^^(x + 61) *> [0] *> enc rs) with ([1]^^61 *> [1]^^x *> [0] *> enc rs)
    by (rewrite lpow1_add; f_equal; f_equal; lia).
  apply t2_cycle.
Qed.

Theorem halts2_iff : halts tm2 c0 <-> iter_halts next d0.
Proof.
  apply (sim_halts_iff tm2 S2 W2 t2_cyc (fun j y rs ps _ => t2_odd j y rs ps) t2_even t2_nil t2_one t2_start).
Qed.

(** * tm3 = 1RB0LD_1LC1RD_0LE1LA_0RB1RD_---0LF_1RA1LF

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

(** * The three machines halt together *)

Theorem eqv12 : halts tm1 c0 <-> halts tm2 c0.
Proof. rewrite halts1_iff, halts2_iff. reflexivity. Qed.

Theorem eqv13 : halts tm1 c0 <-> halts tm3 c0.
Proof. rewrite halts1_iff, halts3_iff. reflexivity. Qed.

End CarryWave.

Print Assumptions CarryWave.eqv12.
Print Assumptions CarryWave.eqv13.
