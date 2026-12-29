(** Ordinary transitions of the word-run machine.  G stores the most
    recent word first on the tape.  The queue below reverses this order
    and carries out arithmetic in Z.  Here bf h + 2 = F_(h+3). *)
From BusyCoq Require Import Individual62.
Require Import List Lia PeanoNat ZArith Bool.
Import ListNotations.
Close Scope sym_scope.

Fixpoint bf (n : nat) : nat :=
  match n with
  | O => 0
  | S m => match m with O => 1 | S k => bf m + bf k + 2 end
  end.

Lemma bf_SS k : bf (S (S k)) = bf (S k) + bf k + 2.
Proof. reflexivity. Qed.
Lemma bf_pos k : 1 <= bf (S k).
Proof. induction k; [cbn; lia|]. rewrite bf_SS. lia. Qed.
Lemma bf_3 k : 3 <= bf (S (S k)).
Proof. rewrite bf_SS. pose proof (bf_pos k). lia. Qed.
Lemma bf_mono k : bf k <= bf (S k).
Proof. destruct k; [cbn; lia|]. rewrite bf_SS. lia. Qed.

Definition pos (ms : list nat) := Forall (fun x => 1 <= x) ms.

Record rules (tm : TM) (G : nat -> nat -> list nat -> Q * tape) : Prop := {
  r_R : forall h x A, pos A -> bf h + 2 <= x ->
    G h x A -[ tm ]->* G (S h) (x - bf h - 1) ((list_sum A + x - 1) :: A);
  r_Z : forall k A a, pos A -> 1 <= a ->
    G (S (S k)) (bf (S (S k)) + 1) (A ++ [a])
    -[ tm ]->* G (S (S (S k))) (a + 2)
          ((2 * (list_sum A + a) + bf (S (S (S (S k)))) + bf (S (S k)) + 2)
           :: (list_sum A + a + bf (S (S (S (S k))))) :: A);
  r_D : forall k x A, pos A -> 2 <= x -> x <= bf (S (S k)) ->
    let w1 := 3 * list_sum A + bf (S (S k)) + x - 3 in
    G (S (S k)) x A
    -[ tm ]->* G (S (S k)) (x + 2) ((w1 + list_sum A + x + bf (S k) + 2) :: w1 :: A);
  r_X1 : forall k A a, pos A -> 1 <= a -> a + 2 <= bf (S (S k)) ->
    let w1 := 3 * list_sum A + bf (S (S k)) + a - 2 in
    G (S (S k)) 1 (A ++ [a])
    -[ tm ]->* G (S (S k)) 2 ((w1 + list_sum A + a + bf (S k) + 3) :: w1 :: A ++ [a + 1]);
  r_X2 : forall k A a, pos A ->
    let h := bf (S (S k)) in
    let b1 := bf (S (S (S k))) in
    (h + 2 <= a /\ a < 2 * h) \/ (2 * h + 3 <= a /\ a < h + b1) ->
    let S0_ := list_sum A + a in
    G (S (S k)) 1 (A ++ [a])
    -[ tm ]->* G (S (S k)) 2
          ((3 * (S0_ + list_sum A) + b1 + (a - h) - 3) :: S0_ :: A ++ [a + 1]);
  r_X3 : forall k A a, pos A ->
    let h := bf (S (S k)) in
    let d := bf (S (S (S (S k)))) in
    d + 1 <= a -> a + 3 <= 2 * d ->
    let S_ := list_sum A + a in
    let w2 := 2 * S_ - h - 1 in
    let w3 := 7 * (w2 + S_ + list_sum A) + 3 * d + h + 3 * (a - d + 1) - 9 in
    G (S (S k)) 1 (A ++ [a])
    -[ tm ]->* G (S (S k)) 4
          ((w3 + w2 + S_ + list_sum A + a + bf (S k) + 5) :: w3 :: w2 :: S_ :: A ++ [a + 1]);
  r_H : forall k A a, pos A -> 2 * bf (S (S (S (S k)))) <= a ->
    halts tm (G (S (S k)) 1 (A ++ [a]))
}.

Lemma list_sum_rev l : list_sum (rev l) = list_sum l.
Proof.
  induction l as [|a l IH]; [reflexivity|]. cbn [rev].
  rewrite list_sum_app, IH. change (list_sum (a :: l)) with (a + list_sum l)%nat.
  change (list_sum [a]) with (a + 0)%nat. lia.
Qed.

Lemma pos_rev Q : pos Q -> pos (rev Q).
Proof. apply Forall_rev. Qed.

Lemma pos_app a b : pos a -> pos b -> pos (a ++ b).
Proof. intros. apply Forall_app. split; assumption. Qed.

Lemma pos_cons a l : 1 <= a -> pos l -> pos (a :: l).
Proof. intros. constructor; assumption. Qed.

Section Queue.
Variable tm : TM.
Variable G : nat -> nat -> list nat -> Q * tape.
Hypothesis RL : rules tm G.

Definition qc (h x : nat) (q : list nat) := G h x (rev q).
Definition reached (c : Q * tape) := c0 -[ tm ]->* c.

Lemma reached_step c c' : reached c -> c -[ tm ]->* c' -> reached c'.
Proof. intros. eapply evstep_trans; eassumption. Qed.

Lemma qc_R h x q : pos q -> bf h + 2 <= x ->
  qc h x q -[ tm ]->* qc (S h) (x - bf h - 1) (q ++ [list_sum q + x - 1]).
Proof.
  intros Hq Hx. unfold qc. rewrite rev_app_distr. cbn [rev app].
  rewrite <- (list_sum_rev q). apply (r_R _ _ RL); [apply pos_rev, Hq|exact Hx].
Qed.

Lemma qc_D k x q : pos q -> 2 <= x -> x <= bf (S (S k)) ->
  let w1 := 3 * list_sum q + bf (S (S k)) + x - 3 in
  qc (S (S k)) x q
  -[ tm ]->* qc (S (S k)) (x + 2) (q ++ [w1; w1 + list_sum q + x + bf (S k) + 2]).
Proof.
  intros Hq H1 H2 w1. unfold qc. rewrite rev_app_distr. cbn [rev app].
  unfold w1. rewrite <- (list_sum_rev q). apply (r_D _ _ RL); [apply pos_rev, Hq| |]; assumption.
Qed.

Lemma qc_Z k a q : pos q -> 1 <= a ->
  qc (S (S k)) (bf (S (S k)) + 1) (a :: q)
  -[ tm ]->* qc (S (S (S k))) (a + 2)
        (q ++ [list_sum q + a + bf (S (S (S (S k))));
               2 * (list_sum q + a) + bf (S (S (S (S k)))) + bf (S (S k)) + 2]).
Proof.
  intros Hq Ha. unfold qc. rewrite rev_app_distr. cbn [rev app].
  rewrite <- (list_sum_rev q). apply (r_Z _ _ RL); [apply pos_rev, Hq|exact Ha].
Qed.

Lemma qc_X1 k a q : pos q -> 1 <= a -> a + 2 <= bf (S (S k)) ->
  let w1 := 3 * list_sum q + bf (S (S k)) + a - 2 in
  qc (S (S k)) 1 (a :: q)
  -[ tm ]->* qc (S (S k)) 2 ((a + 1) :: q ++ [w1; w1 + list_sum q + a + bf (S k) + 3]).
Proof.
  intros Hq H1 H2 w1. unfold qc. cbn [rev]. rewrite rev_app_distr. cbn [rev app].
  unfold w1. rewrite <- (list_sum_rev q).
  apply (r_X1 _ _ RL); [apply pos_rev, Hq| |]; assumption.
Qed.

Lemma qc_X2 k a q : pos q ->
  let h := bf (S (S k)) in
  let b1 := bf (S (S (S k))) in
  (h + 2 <= a /\ a < 2 * h) \/ (2 * h + 3 <= a /\ a < h + b1) ->
  let S_ := list_sum q + a in
  qc (S (S k)) 1 (a :: q)
  -[ tm ]->* qc (S (S k)) 2
        ((a + 1) :: q ++ [S_; 3 * (S_ + list_sum q) + b1 + (a - h) - 3]).
Proof.
  intros Hq h b1 Ha S_. unfold qc. cbn [rev]. rewrite rev_app_distr. cbn [rev app].
  unfold S_, b1, h in *. rewrite <- (list_sum_rev q).
  apply (r_X2 _ _ RL); [apply pos_rev, Hq|exact Ha].
Qed.

Lemma qc_X3 k a q : pos q ->
  let h := bf (S (S k)) in
  let d := bf (S (S (S (S k)))) in
  d + 1 <= a -> a + 3 <= 2 * d ->
  let S_ := list_sum q + a in
  let w2 := 2 * S_ - h - 1 in
  let w3 := 7 * (w2 + S_ + list_sum q) + 3 * d + h + 3 * (a - d + 1) - 9 in
  qc (S (S k)) 1 (a :: q)
  -[ tm ]->* qc (S (S k)) 4
        ((a + 1) :: q ++ [S_; w2; w3; w3 + w2 + S_ + list_sum q + a + bf (S k) + 5]).
Proof.
  intros Hq h d H1 H2 S_ w2 w3. unfold qc. cbn [rev]. rewrite rev_app_distr. cbn [rev app].
  unfold w3, w2, S_, d, h in *. rewrite <- (list_sum_rev q).
  apply (r_X3 _ _ RL); [apply pos_rev, Hq| |]; assumption.
Qed.

Lemma qc_H k a q : pos q -> 2 * bf (S (S (S (S k)))) <= a -> halts tm (qc (S (S k)) 1 (a :: q)).
Proof. intros Hq Ha. unfold qc. cbn [rev]. apply (r_H _ _ RL); [apply pos_rev, Hq|exact Ha]. Qed.

Open Scope Z_scope.

Definition zb (h : Z) : Z := Z.of_nat (bf (Z.to_nat h)).
Definition posz (l : list Z) := Forall (fun x => 1 <= x) l.
Definition nl (l : list Z) := map Z.to_nat l.
Definition sumz (l : list Z) := fold_right Z.add 0 l.

Lemma sumz_app a b : sumz (a ++ b) = sumz a + sumz b.
Proof. induction a; cbn [app sumz fold_right] in *; [reflexivity|fold (sumz (a0 ++ b)) (sumz a0); lia]. Qed.
Lemma posz_app a b : posz a -> posz b -> posz (a ++ b).
Proof. intros. apply Forall_app. split; assumption. Qed.
Lemma posz_cons a l : 1 <= a -> posz l -> posz (a :: l).
Proof. intros. constructor; assumption. Qed.
Lemma posz_nil : posz [].
Proof. constructor. Qed.
Lemma sumz_pos l : posz l -> 0 <= sumz l.
Proof. induction 1; cbn [sumz fold_right]; [lia|fold (sumz l); lia]. Qed.
Lemma sumz_nl l : posz l -> list_sum (nl l) = Z.to_nat (sumz l).
Proof.
  induction 1 as [|x l Hx Hl IH]; [reflexivity|].
  cbn [nl map list_sum fold_right sumz]. fold (nl l) (list_sum (nl l)) (sumz l).
  rewrite IH. pose proof (sumz_pos l Hl). lia.
Qed.
Lemma pos_nl l : posz l -> pos (nl l).
Proof. induction 1; constructor; [lia|assumption]. Qed.
Lemma nl_app a b : nl (a ++ b) = nl a ++ nl b.
Proof. apply map_app. Qed.

Definition zcfg (h x : Z) (q : list Z) := qc (Z.to_nat h) (Z.to_nat x) (nl q).

Ltac znat := rewrite ?sumz_nl by assumption; unfold zb in *; lia.

Lemma Z_R h x q : 1 <= h -> posz q -> zb h + 2 <= x ->
  zcfg h x q -[ tm ]->* zcfg (h + 1) (x - zb h - 1) (q ++ [sumz q + x - 1]).
Proof.
  intros Hh Hq Hx. pose proof (sumz_pos q Hq) as SP. unfold zcfg. rewrite nl_app.
  replace (Z.to_nat (h + 1)) with (S (Z.to_nat h)) by lia.
  replace (Z.to_nat (x - zb h - 1)) with (Z.to_nat x - bf (Z.to_nat h) - 1)%nat
    by (unfold zb in *; lia).
  replace (nl [sumz q + x - 1]) with [(list_sum (nl q) + Z.to_nat x - 1)%nat].
  - apply qc_R; [apply pos_nl, Hq|unfold zb in *; lia].
  - cbn [nl map]. f_equal. unfold zb in *. znat.
Qed.

Lemma Z_D h x q : 2 <= h -> posz q -> 2 <= x -> x <= zb h ->
  let w1 := 3 * sumz q + zb h + x - 3 in
  let w2 := w1 + sumz q + x + zb (h - 1) + 2 in
  zcfg h x q -[ tm ]->* zcfg h (x + 2) (q ++ [w1; w2]).
Proof.
  intros Hh Hq H1 H2 w1 w2. pose proof (sumz_pos q Hq) as SP. unfold zcfg. rewrite nl_app.
  set (k := Z.to_nat (h - 2)). replace (Z.to_nat h) with (S (S k)) by lia.
  replace (Z.to_nat (x + 2)) with (Z.to_nat x + 2)%nat by lia.
  assert (B : zb h = Z.of_nat (bf (S (S k)))) by (unfold zb; do 2 f_equal; lia).
  assert (B1 : zb (h - 1) = Z.of_nat (bf (S k))) by (unfold zb; do 2 f_equal; lia).
  pose proof (bf_3 k) as H3.
  set (v1 := (3 * list_sum (nl q) + bf (S (S k)) + Z.to_nat x - 3)%nat).
  replace (nl [w1; w2])
    with [v1; (v1 + list_sum (nl q) + Z.to_nat x + bf (S k) + 2)%nat].
  - apply qc_D; [apply pos_nl, Hq|lia|lia].
  - cbn [nl map]. unfold v1, w2, w1. rewrite sumz_nl by exact Hq.
    f_equal; [lia|f_equal; lia].
Qed.

Lemma Z_Z h a q : 2 <= h -> posz q -> 1 <= a ->
  let w1 := sumz q + a + zb (h + 2) in
  let w2 := 2 * (sumz q + a) + zb (h + 2) + zb h + 2 in
  zcfg h (zb h + 1) (a :: q) -[ tm ]->* zcfg (h + 1) (a + 2) (q ++ [w1; w2]).
Proof.
  intros Hh Hq Ha w1 w2. pose proof (sumz_pos q Hq) as SP. unfold zcfg. rewrite nl_app.
  set (k := Z.to_nat (h - 2)). replace (Z.to_nat h) with (S (S k)) by lia.
  replace (Z.to_nat (h + 1)) with (S (S (S k))) by lia.
  replace (Z.to_nat (a + 2)) with (Z.to_nat a + 2)%nat by lia.
  assert (B : zb h = Z.of_nat (bf (S (S k)))) by (unfold zb; do 2 f_equal; lia).
  assert (B2 : zb (h + 2) = Z.of_nat (bf (S (S (S (S k)))))) by (unfold zb; do 2 f_equal; lia).
  replace (Z.to_nat (zb h + 1)) with (bf (S (S k)) + 1)%nat by lia.
  cbn [nl map]. fold (nl q).
  replace [Z.to_nat w1; Z.to_nat w2] with
    [(list_sum (nl q) + Z.to_nat a + bf (S (S (S (S k)))))%nat;
     (2 * (list_sum (nl q) + Z.to_nat a) + bf (S (S (S (S k)))) + bf (S (S k)) + 2)%nat].
  - apply qc_Z; [apply pos_nl, Hq|lia].
  - unfold w2, w1. rewrite sumz_nl by exact Hq. f_equal; [lia|f_equal; lia].
Qed.

Lemma Z_X1 h a q : 2 <= h -> posz q -> 1 <= a -> a + 2 <= zb h ->
  let w1 := 3 * sumz q + zb h + a - 2 in
  let w2 := w1 + sumz q + a + zb (h - 1) + 3 in
  zcfg h 1 (a :: q) -[ tm ]->* zcfg h 2 ((a + 1) :: q ++ [w1; w2]).
Proof.
  intros Hh Hq H1 H2 w1 w2. pose proof (sumz_pos q Hq) as SP. unfold zcfg.
  set (k := Z.to_nat (h - 2)). replace (Z.to_nat h) with (S (S k)) by lia.
  change (Z.to_nat 1) with 1%nat. change (Z.to_nat 2) with 2%nat.
  assert (B : zb h = Z.of_nat (bf (S (S k)))) by (unfold zb; do 2 f_equal; lia).
  assert (B1 : zb (h - 1) = Z.of_nat (bf (S k))) by (unfold zb; do 2 f_equal; lia).
  change (nl (a :: q)) with (Z.to_nat a :: nl q).
  change (nl ((a + 1) :: q ++ [w1; w2])) with (Z.to_nat (a + 1) :: nl (q ++ [w1; w2])).
  rewrite nl_app. replace (Z.to_nat (a + 1)) with (Z.to_nat a + 1)%nat by lia.
  pose proof (bf_3 k) as H3.
  set (v1 := (3 * list_sum (nl q) + bf (S (S k)) + Z.to_nat a - 2)%nat).
  replace (nl [w1; w2])
    with [v1; (v1 + list_sum (nl q) + Z.to_nat a + bf (S k) + 3)%nat].
  - apply qc_X1; [apply pos_nl, Hq|lia|lia].
  - cbn [nl map]. unfold v1, w2, w1. rewrite sumz_nl by exact Hq.
    f_equal; [lia|f_equal; lia].
Qed.

Lemma Z_X2 h a q : 2 <= h -> posz q ->
  (zb h + 2 <= a /\ a < 2 * zb h) \/ (2 * zb h + 3 <= a /\ a < zb h + zb (h + 1)) ->
  let w1 := sumz q + a in
  let w2 := 3 * (w1 + sumz q) + zb (h + 1) + (a - zb h) - 3 in
  zcfg h 1 (a :: q) -[ tm ]->* zcfg h 2 ((a + 1) :: q ++ [w1; w2]).
Proof.
  intros Hh Hq H w1 w2. pose proof (sumz_pos q Hq) as SP. unfold zcfg.
  set (k := Z.to_nat (h - 2)). replace (Z.to_nat h) with (S (S k)) by lia.
  change (Z.to_nat 1) with 1%nat. change (Z.to_nat 2) with 2%nat.
  assert (B : zb h = Z.of_nat (bf (S (S k)))) by (unfold zb; do 2 f_equal; lia).
  assert (B1 : zb (h + 1) = Z.of_nat (bf (S (S (S k))))) by (unfold zb; do 2 f_equal; lia).
  pose proof (bf_3 k) as H3.
  change (nl (a :: q)) with (Z.to_nat a :: nl q).
  change (nl ((a + 1) :: q ++ [w1; w2])) with (Z.to_nat (a + 1) :: nl (q ++ [w1; w2])).
  rewrite nl_app. replace (Z.to_nat (a + 1)) with (Z.to_nat a + 1)%nat by lia.
  set (v1 := (list_sum (nl q) + Z.to_nat a)%nat).
  replace (nl [w1; w2])
    with [v1; (3 * (v1 + list_sum (nl q)) + bf (S (S (S k)))
               + (Z.to_nat a - bf (S (S k))) - 3)%nat].
  - apply qc_X2; [apply pos_nl, Hq|]. destruct H; [left|right]; lia.
  - cbn [nl map]. unfold v1, w2, w1. rewrite sumz_nl by exact Hq.
    f_equal; [lia|f_equal; lia].
Qed.

Lemma Z_X3 h a q : 2 <= h -> posz q -> zb (h + 2) + 1 <= a -> a + 3 <= 2 * zb (h + 2) ->
  let w1 := sumz q + a in
  let w2 := 2 * w1 - zb h - 1 in
  let w3 := 7 * (w2 + w1 + sumz q) + 3 * zb (h + 2) + zb h + 3 * (a - zb (h + 2) + 1) - 9 in
  let w4 := w3 + w2 + w1 + sumz q + a + zb (h - 1) + 5 in
  zcfg h 1 (a :: q) -[ tm ]->* zcfg h 4 ((a + 1) :: q ++ [w1; w2; w3; w4]).
Proof.
  intros Hh Hq H1 H2 w1 w2 w3 w4. pose proof (sumz_pos q Hq) as SP. unfold zcfg.
  set (k := Z.to_nat (h - 2)). replace (Z.to_nat h) with (S (S k)) by lia.
  change (Z.to_nat 1) with 1%nat. change (Z.to_nat 4) with 4%nat.
  assert (B : zb h = Z.of_nat (bf (S (S k)))) by (unfold zb; do 2 f_equal; lia).
  assert (B1 : zb (h - 1) = Z.of_nat (bf (S k))) by (unfold zb; do 2 f_equal; lia).
  assert (B2 : zb (h + 2) = Z.of_nat (bf (S (S (S (S k)))))) by (unfold zb; do 2 f_equal; lia).
  pose proof (bf_3 k) as H3. pose proof (bf_3 (S (S k))) as H4.
  change (nl (a :: q)) with (Z.to_nat a :: nl q).
  change (nl ((a + 1) :: q ++ [w1; w2; w3; w4]))
    with (Z.to_nat (a + 1) :: nl (q ++ [w1; w2; w3; w4])).
  rewrite nl_app. replace (Z.to_nat (a + 1)) with (Z.to_nat a + 1)%nat by lia.
  set (v1 := (list_sum (nl q) + Z.to_nat a)%nat).
  set (v2 := (2 * v1 - bf (S (S k)) - 1)%nat).
  set (v3 := (7 * (v2 + v1 + list_sum (nl q)) + 3 * bf (S (S (S (S k)))) + bf (S (S k))
              + 3 * (Z.to_nat a - bf (S (S (S (S k)))) + 1) - 9)%nat).
  replace (nl [w1; w2; w3; w4])
    with [v1; v2; v3; (v3 + v2 + v1 + list_sum (nl q) + Z.to_nat a + bf (S k) + 5)%nat].
  - apply qc_X3; [apply pos_nl, Hq|lia|lia].
  - assert (M : Z.of_nat (list_sum (nl q)) = sumz q) by (rewrite sumz_nl by exact Hq; lia).
    assert (E1 : Z.to_nat w1 = v1) by (unfold v1, w1; lia).
    assert (V1 : Z.of_nat v1 = w1) by (unfold v1, w1 in *; lia).
    assert (MM : (bf (S (S k)) <= bf (S (S (S (S k)))))%nat)
      by (pose proof (bf_mono (S (S k))); pose proof (bf_mono (S (S (S k)))); lia).
    assert (L : a <= w1) by (unfold w1;lia).
    (* From here on only the values matter, not the nested subtractions. *)
    clearbody v1 w1.
    assert (V2 : Z.of_nat v2 = w2) by (unfold v2, w2; lia).
    clearbody v2 w2.
    assert (V3 : Z.of_nat v3 = w3) by (unfold v3, w3; lia).
    clearbody v3 w3.
    assert (E2 : Z.to_nat w2 = v2) by lia.
    assert (E3 : Z.to_nat w3 = v3) by lia.
    assert (E4 : Z.to_nat w4
                 = (v3 + v2 + v1 + list_sum (nl q) + Z.to_nat a + bf (S k) + 5)%nat)
      by (unfold w4; lia).
    cbn [nl map]. rewrite E1, E2, E3, E4. reflexivity.
Qed.

Lemma Z_H h a q : 2 <= h -> posz q -> 2 * zb (h + 2) <= a -> halts tm (zcfg h 1 (a :: q)).
Proof.
  intros Hh Hq Ha. unfold zcfg.
  set (k := Z.to_nat (h - 2)). replace (Z.to_nat h) with (S (S k)) by lia.
  change (Z.to_nat 1) with 1%nat. change (nl (a :: q)) with (Z.to_nat a :: nl q).
  assert (B2 : zb (h + 2) = Z.of_nat (bf (S (S (S (S k)))))) by (unfold zb; do 2 f_equal; lia).
  apply qc_H; [apply pos_nl, Hq|lia].
Qed.

Lemma zb_SS h : 1 <= h -> zb (h + 1) = zb h + zb (h - 1) + 2.
Proof.
  intro H. unfold zb. replace (Z.to_nat (h + 1)) with (S (S (Z.to_nat (h - 1)))) by lia.
  replace (Z.to_nat h) with (S (Z.to_nat (h - 1))) by lia. rewrite bf_SS. lia.
Qed.
Lemma zb_nonneg h : 0 <= zb h.
Proof. unfold zb. lia. Qed.
Lemma zb_3 h : 2 <= h -> 3 <= zb h.
Proof.
  intro H. unfold zb. replace (Z.to_nat h) with (S (S (Z.to_nat (h - 2)))) by lia.
  pose proof (bf_3 (Z.to_nat (h - 2))). lia.
Qed.

Record lv := { h_ : Z; p_ : Z; q_ : Z; c_ : Z; d_ : Z }.
Definition lv_ok (l : lv) :=
  1 <= h_ l /\ p_ l = zb (h_ l) /\ q_ l = zb (h_ l - 1) /\
  c_ l = zb (h_ l + 1) /\ d_ l = zb (h_ l + 2).
Definition adv (l : lv) :=
  Build_lv (h_ l + 1) (c_ l) (p_ l) (d_ l) (d_ l + c_ l + 2).

Lemma adv_ok l : lv_ok l -> lv_ok (adv l).
Proof.
  intros (H & P & Qq & Cc & D). unfold adv, lv_ok. cbn [h_ p_ q_ c_ d_].
  split; [lia|]. split; [exact Cc|]. split; [rewrite P; f_equal; lia|].
  split; [rewrite D; f_equal; lia|].
  rewrite D, Cc. replace (h_ l + 1 + 2) with (h_ l + 2 + 1) by lia.
  rewrite (zb_SS (h_ l + 2)) by lia. replace (h_ l + 2 - 1) with (h_ l + 1) by lia. lia.
Qed.

Record ex := { el : lv; ex_ : Z; fr : list Z; bk : list Z; su : Z }.

Definition ex_ok (s : ex) :=
  lv_ok (el s) /\ 1 <= ex_ s /\ posz (fr s) /\ posz (bk s) /\
  su s = sumz (fr s ++ rev (bk s)) /\
  reached (zcfg (h_ (el s)) (ex_ s) (fr s ++ rev (bk s))).

Definition qpop (f b : list Z) : option (Z * list Z * list Z) :=
  match f with
  | a :: f => Some (a, f, b)
  | [] => match rev' b with a :: r => Some (a, r, []) | [] => None end
  end.

Lemma qpop_spec f b a f' b' : posz f -> posz b -> qpop f b = Some (a, f', b') ->
  f ++ rev b = a :: f' ++ rev b' /\ posz f' /\ posz b' /\ 1 <= a.
Proof.
  intros Hf Hb. unfold qpop. destruct f as [|x f].
  - unfold rev'. rewrite <- rev_alt. destruct (rev b) as [|y r] eqn:E; [discriminate|].
    intro K. inversion K. subst. cbn [app rev]. rewrite app_nil_r.
    assert (P : posz (a :: f')) by (rewrite <- E; apply Forall_rev, Hb).
    inversion P. subst. repeat split; try assumption; constructor.
  - intro K. inversion K. subst. inversion Hf. subst. repeat split; assumption.
Qed.

Lemma Some_inj {A : Type} (a b : A) : Some a = Some b -> a = b.
Proof. congruence. Qed.

Definition xstep (s : ex) : option ex :=
  let l := el s in let x := ex_ s in let S_ := su s in
  let h := h_ l in let p := p_ l in let q := q_ l in let c := c_ l in let d := d_ l in
  if p + 2 <=? x then
    let w := S_ + x - 1 in
    Some (Build_ex (adv l) (x - p - 1) (fr s) (w :: bk s) (S_ + w))
  else if negb (2 <=? h) then None
  else if (2 <=? x) && (x <=? p) then
    let w1 := 3 * S_ + p + x - 3 in
    let w2 := w1 + S_ + x + q + 2 in
    Some (Build_ex l (x + 2) (fr s) (w2 :: w1 :: bk s) (S_ + w1 + w2))
  else if x =? p + 1 then
    match qpop (fr s) (bk s) with
    | Some (a, f, b) =>
      let w1 := S_ + d in
      let w2 := 2 * S_ + d + p + 2 in
      Some (Build_ex (adv l) (a + 2) f (w2 :: w1 :: b) (S_ - a + w1 + w2))
    | None => None
    end
  else if x =? 1 then
    match qpop (fr s) (bk s) with
    | Some (a, f, b) =>
      let Sq := S_ - a in
      if a + 2 <=? p then
        let w1 := 3 * Sq + p + a - 2 in
        let w2 := w1 + Sq + a + q + 3 in
        Some (Build_ex l 2 ((a + 1) :: f) (w2 :: w1 :: b) (S_ + 1 + w1 + w2))
      else if ((p + 2 <=? a) && (a <? 2 * p)) || ((2 * p + 3 <=? a) && (a <? p + c)) then
        let w1 := S_ in
        let w2 := 3 * (w1 + Sq) + c + (a - p) - 3 in
        Some (Build_ex l 2 ((a + 1) :: f) (w2 :: w1 :: b) (S_ + 1 + w1 + w2))
      else if (d + 1 <=? a) && (a + 3 <=? 2 * d) then
        let w1 := S_ in
        let w2 := 2 * w1 - p - 1 in
        let w3 := 7 * (w2 + w1 + Sq) + 3 * d + p + 3 * (a - d + 1) - 9 in
        let w4 := w3 + w2 + w1 + Sq + a + q + 5 in
        Some (Build_ex l 4 ((a + 1) :: f) (w4 :: w3 :: w2 :: w1 :: b)
                (S_ + 1 + w1 + w2 + w3 + w4))
      else None
    | None => None
    end
  else None.

Lemma xstep_ok s s' : ex_ok s -> xstep s = Some s' -> ex_ok s'.
Proof.
  destruct s as [l x f b S_]. unfold ex_ok, xstep. cbn [el ex_ fr bk su].
  intros (L & Hx & Hf & Hb & HS & R). pose proof L as (Hh & P & Qq & Cc & D).
  set (q0 := f ++ rev b) in *.
  assert (Pq : posz q0) by (apply posz_app; [exact Hf|apply Forall_rev, Hb]).
  pose proof (sumz_pos q0 Pq) as SP. pose proof (zb_nonneg (h_ l)) as BN.
  pose proof (adv_ok l L) as LA.
  destruct (Z.leb_spec (p_ l + 2) x) as [K|K].
  - intro E. apply Some_inj in E. subst s'. unfold ex_ok; cbn [el ex_ fr bk su].
    assert (Q' : f ++ rev ((S_ + x - 1) :: b) = q0 ++ [sumz q0 + x - 1]).
    { cbn [rev]. rewrite app_assoc. fold q0. rewrite HS. reflexivity. }
    rewrite Q'. split; [exact LA|]. split; [lia|]. split; [exact Hf|].
    split; [apply posz_cons; [lia|exact Hb]|].
    split.
    { rewrite sumz_app. cbn [sumz fold_right]. lia. }
    eapply reached_step; [exact R|]. rewrite P.
    apply Z_R; [exact Hh|exact Pq|lia].
  - destruct (Z.leb_spec 2 (h_ l)) as [K2|K2]; cbn [negb]; [|discriminate].
    pose proof (zb_3 (h_ l) K2) as B3.
    assert (Qn : 0 <= q_ l) by (rewrite Qq; apply zb_nonneg).
    assert (Cn : 0 <= c_ l) by (rewrite Cc; apply zb_nonneg).
    assert (Dn : 3 <= d_ l) by (rewrite D; apply zb_3; lia).
    destruct ((2 <=? x) && (x <=? p_ l)) eqn:K3.
    + apply andb_prop in K3 as [K3 K4]. apply Z.leb_le in K3, K4.
      intro E. apply Some_inj in E. subst s'. unfold ex_ok; cbn [el ex_ fr bk su].
      remember (3 * S_ + p_ l + x - 3) as w1 eqn:W1.
      remember (w1 + S_ + x + q_ l + 2) as w2 eqn:W2.
      assert (Q' : f ++ rev (w2 :: w1 :: b) = q0 ++ [w1; w2]).
      { cbn [rev]. rewrite <- app_assoc. cbn [app]. unfold q0. rewrite <- app_assoc.
        reflexivity. }
      rewrite Q'. split; [exact L|]. split; [lia|]. split; [exact Hf|].
      split; [repeat apply posz_cons; try exact Hb; lia|].
      split.
      { rewrite sumz_app. cbn [sumz fold_right]. lia. }
      eapply reached_step; [exact R|]. rewrite W2, W1, HS, P, Qq.
      apply Z_D; [exact K2|exact Pq|lia|lia].
    + destruct (Z.eqb_spec x (p_ l + 1)) as [K4|K4].
      * destruct (qpop f b) as [[[a f'] b']|] eqn:Ep; [|discriminate].
        destruct (qpop_spec _ _ _ _ _ Hf Hb Ep) as (Eq & Hf' & Hb' & Ha).
        fold q0 in Eq. intro E. apply Some_inj in E. subst s'. unfold ex_ok; cbn [el ex_ fr bk su].
        set (q1 := f' ++ rev b') in *.
        assert (P1 : posz q1) by (apply posz_app; [exact Hf'|apply Forall_rev, Hb']).
        pose proof (sumz_pos q1 P1) as SP1.
        assert (S1 : S_ = a + sumz q1).
        { rewrite HS, Eq. reflexivity. }
        remember (S_ + d_ l) as w1 eqn:W1.
        remember (2 * S_ + d_ l + p_ l + 2) as w2 eqn:W2.
        assert (Q' : f' ++ rev (w2 :: w1 :: b') = q1 ++ [w1; w2]).
        { cbn [rev]. rewrite <- app_assoc. cbn [app]. unfold q1. rewrite <- app_assoc.
          reflexivity. }
        rewrite Q'. split; [exact LA|]. split; [lia|]. split; [exact Hf'|].
        split; [repeat apply posz_cons; try exact Hb'; lia|].
        split.
        { rewrite sumz_app. cbn [sumz fold_right]. lia. }
        eapply reached_step; [exact R|]. rewrite Eq, K4, P.
        replace w1 with (sumz q1 + a + zb (h_ l + 2)) by (rewrite W1, S1, D; lia).
        replace w2 with (2 * (sumz q1 + a) + zb (h_ l + 2) + zb (h_ l) + 2)
          by (rewrite W2, S1, D, P; lia).
        apply Z_Z; [exact K2|exact P1|exact Ha].
      * destruct (Z.eqb_spec x 1) as [K5|K5]; [|discriminate].
        destruct (qpop f b) as [[[a f'] b']|] eqn:Ep; [|discriminate].
        destruct (qpop_spec _ _ _ _ _ Hf Hb Ep) as (Eq & Hf' & Hb' & Ha).
        fold q0 in Eq. set (q1 := f' ++ rev b') in *.
        assert (P1 : posz q1) by (apply posz_app; [exact Hf'|apply Forall_rev, Hb']).
        pose proof (sumz_pos q1 P1) as SP1.
        assert (S1 : S_ = a + sumz q1).
        { rewrite HS, Eq. reflexivity. }
        replace (S_ - a) with (sumz q1) by lia. cbv zeta.
        rewrite Eq, K5 in R.
        assert (Fin : forall x' ws, 1 <= x' -> posz ws ->
                  zcfg (h_ l) 1 (a :: q1) -[ tm ]->* zcfg (h_ l) x' ((a + 1) :: q1 ++ ws) ->
                  ex_ok (Build_ex l x' ((a + 1) :: f') (rev ws ++ b')
                           (S_ + 1 + sumz ws))).
        { intros x' ws Hx' Hws Hr. unfold ex_ok. cbn [el ex_ fr bk su].
          assert (Q' : ((a + 1) :: f') ++ rev (rev ws ++ b') = (a + 1) :: q1 ++ ws).
          { rewrite rev_app_distr, rev_involutive. cbn [app]. unfold q1.
            rewrite <- app_assoc. reflexivity. }
          rewrite Q'. split; [exact L|]. split; [exact Hx'|].
          split; [apply posz_cons; [lia|exact Hf']|].
          split; [apply posz_app; [apply Forall_rev, Hws|exact Hb']|].
          split.
          { change (sumz ((a + 1) :: q1 ++ ws)) with (a + 1 + sumz (q1 ++ ws)).
            rewrite sumz_app. lia. }
          eapply reached_step; [exact R|exact Hr]. }
        destruct (Z.leb_spec (a + 2) (p_ l)) as [K6|K6].
        { intro E. apply Some_inj in E. subst s'.
          remember (3 * sumz q1 + p_ l + a - 2) as w1 eqn:W1.
          remember (w1 + sumz q1 + a + q_ l + 3) as w2 eqn:W2.
          replace (S_ + 1 + w1 + w2) with (S_ + 1 + sumz [w1; w2])
            by (cbn [sumz fold_right]; lia).
          apply (Fin 2 [w1; w2]); [lia| |].
          - repeat apply posz_cons; try apply posz_nil; lia.
          - rewrite W2, W1, P, Qq. apply Z_X1; [exact K2|exact P1|exact Ha|lia]. }
        destruct (((p_ l + 2 <=? a) && (a <? 2 * p_ l))
                  || ((2 * p_ l + 3 <=? a) && (a <? p_ l + c_ l))) eqn:K7.
        { apply orb_prop in K7. intro E. apply Some_inj in E. subst s'.
          remember (3 * (S_ + sumz q1) + c_ l + (a - p_ l) - 3) as w2 eqn:W2.
          replace (S_ + 1 + S_ + w2) with (S_ + 1 + sumz [S_; w2])
            by (cbn [sumz fold_right]; lia).
          assert (K8 : (zb (h_ l) + 2 <= a /\ a < 2 * zb (h_ l)) \/
                       (2 * zb (h_ l) + 3 <= a /\ a < zb (h_ l) + zb (h_ l + 1))).
          { rewrite <- P, <- Cc. destruct K7 as [K7|K7]; apply andb_prop in K7 as [A B];
              apply Z.leb_le in A; apply Z.ltb_lt in B; [left|right]; lia. }
          apply (Fin 2 [S_; w2]); [lia| |].
          - repeat apply posz_cons; try apply posz_nil; destruct K8; lia.
          - rewrite W2, S1, P, Cc, (Z.add_comm a (sumz q1)).
            apply Z_X2; assumption. }
        destruct ((d_ l + 1 <=? a) && (a + 3 <=? 2 * d_ l)) eqn:K8; [|discriminate].
        apply andb_prop in K8 as [A B]. apply Z.leb_le in A, B.
        intro E. apply Some_inj in E. subst s'.
        remember (2 * S_ - p_ l - 1) as w2 eqn:W2.
        remember (7 * (w2 + S_ + sumz q1) + 3 * d_ l + p_ l + 3 * (a - d_ l + 1) - 9)
          as w3 eqn:W3.
        remember (w3 + w2 + S_ + sumz q1 + a + q_ l + 5) as w4 eqn:W4.
        replace (S_ + 1 + S_ + w2 + w3 + w4) with (S_ + 1 + sumz [S_; w2; w3; w4])
          by (cbn [sumz fold_right]; lia).
        assert (PD : p_ l + 3 <= d_ l).
        { rewrite D, P. replace (h_ l + 2) with (h_ l + 1 + 1) by lia.
          rewrite (zb_SS (h_ l + 1)) by lia. replace (h_ l + 1 - 1) with (h_ l) by lia.
          pose proof (zb_3 (h_ l + 1) ltac:(lia)). lia. }
        apply (Fin 4 [S_; w2; w3; w4]); [lia| |].
        { repeat apply posz_cons; try apply posz_nil; lia. }
        rewrite W4, W3, W2, S1, P, Qq, D, (Z.add_comm a (sumz q1)).
        apply Z_X3; [exact K2|exact P1|lia|lia].
Qed.

Fixpoint run1 (fuel : nat) (cut : Z) (s : ex) : option ex :=
  if cut <=? h_ (el s) then Some s else
  match fuel with
  | O => None
  | S f => match xstep s with Some s' => run1 f cut s' | None => None end
  end.

Lemma run1_ok fuel cut : forall s s', ex_ok s -> run1 fuel cut s = Some s' -> ex_ok s'.
Proof.
  induction fuel as [|fuel IH]; intros s s' H; cbn [run1];
    destruct (cut <=? h_ (el s)).
  - intro E. inversion E. subst. exact H.
  - discriminate.
  - intro E. inversion E. subst. exact H.
  - destruct (xstep s) as [s1|] eqn:E; [|discriminate].
    apply IH. eapply xstep_ok; eassumption.
Qed.

End Queue.

(** The comparison at the read head that the generic proofs need, including
    the values where the queue word equals a threshold. *)
Open Scope nat_scope.
Definition fork k w :=
  let p:=bf (k+2) in let c:=bf (k+3) in let d:=bf (k+4) in
    (p+2<=w /\ w+2<=c) \/ (c+2<=w /\ w+1<=2*c) \/
    (2*c+3<=w /\ w+2<=c+d) \/ c+d+1<=w.
Definition guard k a w :=
  (a=bf (k+2)+1 -> fork k w) /\ (a=bf (k+4) -> bf (k+4)<=w).
Definition after k a w :=
  if (Nat.eqb a (bf (k+2)) || Nat.eqb (a+1) (bf (k+4)))%bool then [w+(a+1)]
  else if Nat.eqb a (bf (k+2)+1) then [w+1;a] else [w;a+1].
