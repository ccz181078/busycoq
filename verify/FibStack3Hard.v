(** * The hard rounds of FibStack3.v that [Next] lacks, the two exact halts, and [dead_halts] *)
From BusyCoq Require Import Individual62 ES_v3 FibStack3.
Require Import Lia List Arith.
Import ListNotations.

(** ** The rounds *)
Lemma W_mid k r N n : n = S k -> W k r N n = P (S k) (V r N).
Proof. intros ->. unfold W. destruct (Nat.leb_spec (S k) k), (Nat.eqb_spec (S k) (S k)); try lia; reflexivity. Qed.

(* a first block of v (m+1) - 1: the second pass ends one level lower *)
Lemma low m a r N : pos r -> 1 <= a -> 3 <= N -> S a = v (S m) ->
  X m (v m + 1) (a::r) N -->+ X m (v m + 2) (S a :: (r ++ [S N]) ++ [2*(N + a + sum r) + 1 + sum (r ++ [S N])])
    (2*(N + a + sum r) + 1 + sum (r ++ [S N]) + (v m + 1) + sum (S a :: r ++ [S N])).
Proof.
  intros Hr Ha HN Hv. pose proof (pos_app r N Hr) as Hr2. pose proof (v_le m).
  follow11' (used m a r N Hr Ha HN). set (N2 := N + a + sum r). assert (HN2 : 1 <= N2) by lia.
  rewrite <-Hv. replace (S a) with (a+1) at 1 by lia. rewrite split_D.
  replace (P a (S_ (Yt (r++[S N]) N2))) with (P (a+O) (S_ (Yt (r++[S N]) N2))) by (f_equal; f_equal; lia).
  follow (zigST a 1 O O (Dl 1 (rest (S m))) (S_ (Yt (r++[S N]) N2))).
  fit (zig _ _ (rest (S m)) (trip_P (1+a) _ _ (trip_S _ _ (trip_P (O+a) _ _ (trip_TS (r++[S N]) N2 Hr2 HN2))))).
  fit (pass m (S (S a)) (v m + 2) _ _ ltac:(vlia) ltac:(vlia) (trip_S _ _ (trip_P (a+1) _ _ (trip_V (r++[S N]) N2 Hr2
      HN2)))).
  replace (v m + 2) with (S (v m + 1)) by lia. replace (a+1) with (S a) by lia.
  follow (finish_ m (v m + 1) (S a :: r ++ [S N]) (2*N2+1+sum (r++[S N])) ltac:(constructor; [lia|exact Hr2])
      ltac:(lia)).
  unfold N2. done_.
Qed.

(* a first block of v (m+3) - 2: the round ends one level higher *)
Lemma top m a r N : pos r -> 3 <= N -> a + 2 = v (S (S (S m))) ->
  X m (v m + 1) (a::r) N -->+ X (S m) 1 (S a :: r3 a r N ++ [2 * N3 m a r N + 1 + sum (r3 a r N)])
    (2 * N3 m a r N + 1 + sum (r3 a r N) + sum (S a :: r3 a r N)).
Proof.
  intros Hr HN Ha. pose proof (v_le m). pose proof (v_le (S m)).
  assert (Hr3 : pos (r3 a r N)) by (apply pos_app, pos_app, Hr).
  follow11' (hard_trips m a r N Hr HN ltac:(vlia)).
  rewrite W_mid by vlia. rewrite P_add. replace (v (S m) + 1 + S (a - v (S m) - 1)) with (S a) by vlia.
  follow (progress_evstep _ _ _ (up_pass m 1 _ _ (trip_S _ _ (trip_P (S a) _ _ (trip_V (r3 a r N) (N3 m a r N) Hr3
      ltac:(unfold N3; lia)))))).
  follow (finish_ (S m) O (S a :: r3 a r N) (2 * N3 m a r N + 1 + sum (r3 a r N)) ltac:(constructor; [lia|exact Hr3])
      ltac:(unfold N3; lia)).
  done_.
Qed.

(** ** The rounds whose first block merges with the next one *)
Notation Kl j L := ([0;1;0;1;1]^^j *> L).
Notation Hl k L := ([0;1;1;0;1]^^k *> L).
Notation A0 j L := (Kl j ([1;0] *> L)).
Notation A1 j L := (Kl j ([0;1;0;1;1;1;0] *> L)).
Notation A2 j L := (Kl j ([0;1;0;0;0;1;0;1;1;1;0] *> L)).
Notation A3 k j L := (Kl j ([1] *> Hl k ([0;1;1;1;0] *> L))).
Notation BC L X := (L {{B}}> [1;0;0] *> X).

Lemma rotA n Y : [0;0;1;0;1]^^n *> [0;0] *> Y = [0;0] *> P n Y.
Proof.
  induction n as [|n IH]; [reflexivity|].
  change ([0;0;1;0;1] *> ([0;0;1;0;1]^^n *> [0;0] *> Y) = [0;0;1;0;1;0;0] *> P n Y). rewrite IH. reflexivity.
Qed.
Lemma rotB n Y : [1] *> [0;1;0;0;1]^^n *> Y = P n ([1] *> Y).
Proof.
  induction n as [|n IH]; [reflexivity|].
  change ([1;0;1;0;0] *> ([1] *> [0;1;0;0;1]^^n *> Y) = [1;0;1;0;0] *> P n ([1] *> Y)). rewrite IH. reflexivity.
Qed.
Lemma m_end_raw j k L X :
  [0;1;0;1;1]^^(j + 1) *> [1] *> [0;1;1;0;1]^^(k + 2) *> [0;1;1;1;0;0;0;1;0;1;1;1;0;0;0] *> L {{B}}> [1;0;0] *> X -->*
  [1;0;1;1;1;0;0;0] *> L {{B}}> [0;0;0;0;1;0;1;1] *> [0;1;0;0;1]^^(k + 2) *> [0] *> [0;0;1;0;1]^^(j + 1) *> [0;0] *> X.
Proof. es' j k & L X. Qed.
Lemma m_end2_raw j L X :
  [0;1;0;1;1]^^(j + 1) *> [0;1;0;0;0;1;0;1;1;1;0;0;0;1;0;1;1;1;0;0;0] *> L {{B}}> [1;0;0] *> X -->*
  [1;0;1;1;1;0;0;0] *> L {{B}}> [0;0;0;0;1;0;1;1;0;1;0;0;1;0] *> [0;0;1;0;1]^^(j + 1) *> [0;0] *> X.
Proof. es' j & L X. Qed.
Lemma m_end j k L X : BC (A3 (S (S k)) (S j) ([0;0] *> Ml L)) X -->* LT (Ml L) (P (S (S k)) (S_ (P (S j) X))).
Proof.
  pose proof (m_end_raw j k L X) as H. replace (j+1) with (S j) in H by lia. replace (k+2) with (S (S k)) in H by lia.
  rewrite rotA in H. change (S_ (P (S j) X)) with ([1] *> [0;0;0] *> P (S j) X). rewrite <-rotB. exact H.
Qed.
Lemma m_end2 j L X : BC (A2 (S j) ([0;0] *> Ml L)) X -->* LT (Ml L) (P 1 (S_ (P (S j) X))).
Proof.
  pose proof (m_end2_raw j L X) as H. replace (j+1) with (S j) in H by lia. rewrite rotA in H. exact H.
Qed.
Lemma m_c_raw j L X :
  [0;1;0;1;1]^^(j + 1) *> [0;1;0;1;1;1;0;0;0;0;1;0] *> L {{B}}> [1;0;0] *> X -->*
  [0;0;0;0;1;0;1;1] *> [0;1;0;1;1]^^(j + 1) *> [0;1;0;1;1;1;0] *> L {{A}}> X.
Proof. es' j & L X. Qed.
Lemma m_g3_raw j L X :
  [0;1;0;1;1]^^(j + 1) *> [0;1;0;1;1;1;0;0;0;1;0;0;0;0;1;0] *> L {{B}}> [1;0;0] *> X -->*
  [0;0;0;0;1;0;1;1] *> [0;1;0;1;1]^^(j + 1) *> [0;1;0;0;0;1;0;1;1;1;0] *> L {{A}}> X.
Proof. es' j & L X. Qed.
Lemma m_p1_raw j L X :
  [0;1;0;1;1]^^(j + 1) *> [0;1;0;0;0;1;0;1;1;1;0;0;0;0;1;0] *> L {{B}}> [1;0;0] *> X -->*
  [0;0;0;0;1;0;1;1] *> [0;1;0;1;1]^^(j) *> [1;0;1;1;0;1;0;1;1;0;1;0;1;1;1;0] *> L {{A}}> X.
Proof. es' j & L X. Qed.
Lemma m_pk_raw j k L X :
  [0;1;0;1;1]^^(j + 1) *> [1] *> [0;1;1;0;1]^^(k + 2) *> [0;1;1;1;0;0;0;0;1;0] *> L {{B}}> [1;0;0] *> X -->*
  [0;0;0;0;1;0;1;1] *> [0;1;0;1;1]^^(j) *> [1;0;1;1] *> [0;1;0;1;1]^^(k + 2) *> [0;1;0;1;1;1;0] *> L {{A}}> X.
Proof. es' j k & L X. Qed.
Lemma rotC n Z : [1;0;1;1] *> Kl n Z = [1] *> Hl n ([0;1;1] *> Z).
Proof.
  induction n as [|n IH]; [reflexivity|].
  change ([1;0;1;1;0;1;0;1;1] *> Kl n Z = [1;0;1;1;0] *> ([1] *> Hl n ([0;1;1] *> Z))). rewrite <-IH. reflexivity.
Qed.
Lemma rotD n W : Hl n ([0;1;1;0;1] *> W) = Hl (S n) W.
Proof.
  induction n as [|n IH]; [reflexivity|].
  change ([0;1;1;0;1] *> Hl n ([0;1;1;0;1] *> W) = [0;1;1;0;1] *> Hl (S n) W). rewrite IH. reflexivity.
Qed.
Lemma mc X X' j L : Trip X X' -> BC (A1 (S j) (El 1 L)) X -->* BC (A1 (S (S j)) L) X'.
Proof.
  trip Z H. pose proof (m_c_raw j L X) as R. replace (j+1) with (S j) in R by lia.
  by_trip (H (A1 (S (S j)) L)); [exact R|finish].
Qed.
Lemma mg3 X X' j L : Trip X X' -> BC (A1 (S j) ([0] *> [0;1;0] *> El 1 L)) X -->* BC (A2 (S (S j)) L) X'.
Proof.
  trip Z H. pose proof (m_g3_raw j L X) as R. replace (j+1) with (S j) in R by lia.
  by_trip (H (A2 (S (S j)) L)); [exact R|finish].
Qed.
Lemma mp1 X X' j L : Trip X X' -> BC (A2 (S j) (El 1 L)) X -->* BC (A3 2 (S j) L) X'.
Proof.
  trip Z H. pose proof (m_p1_raw j L X) as R. replace (j+1) with (S j) in R by lia.
  by_trip (H (A3 2 (S j) L)); [exact R|finish].
Qed.
Lemma mpk X X' k j L : Trip X X' -> BC (A3 (S (S k)) (S j) (El 1 L)) X -->* BC (A3 (S (S (S k))) (S j) L) X'.
Proof.
  trip Z H. pose proof (m_pk_raw j k L X) as R. replace (j+1) with (S j) in R by lia.
  replace (k+2) with (S (S k)) in R by lia. rewrite rotC in R.
  change ([0;1;1] *> [0;1;0;1;1;1;0] *> L) with ([0;1;1;0;1] *> [0;1;1;1;0] *> L) in R. rewrite rotD in R.
  by_trip (H (A3 (S (S (S k))) (S j) L)); [exact R|finish].
Qed.

Lemma m_g1 a n L X : L {{A}}> [1;0;0] *> P (S a) ([1;0] *> P (S n) X) -->* [0;0;0] *> Kl (S n) ([1;0] *> El (S a) L)
    {{A}}> X.
Proof. es' a n & L X. Qed.
Lemma mc1 X X' j L : Trip X X' -> BC (A0 (S j) (El 1 L)) X -->* BC (A1 (S j) L) X'.
Proof. trip Z H. by_trip (H (A1 (S j) L)); [es' j & L X|finish]. Qed.

Lemma mcs (Y : nat -> side) : (forall k, Trip (Y k) (Y (S k))) ->
  forall n j i L, BC (A1 (S j) (El n L)) (Y i) -->* BC (A1 (S (j + n)) L) (Y (i + n)).
Proof.
  intros H n. induction n as [|n IH]; intros j i L; [rewrite !Nat.add_0_r; finish|].
  follow (mc _ _ j (El n L) (H i)). rewrite !Nat.add_succ_r. exact (IH (S j) (S i) L).
Qed.
Lemma mpks (Y : nat -> side) : (forall k, Trip (Y k) (Y (S k))) ->
  forall n k j i L, BC (A3 (S (S k)) (S j) (El n L)) (Y i) -->* BC (A3 (S (S (k + n))) (S j) L) (Y (i + n)).
Proof.
  intros H n. induction n as [|n IH]; intros k j i L; [rewrite !Nat.add_0_r; finish|].
  follow (mpk _ _ k j (El n L) (H i)). rewrite !Nat.add_succ_r. exact (IH (S k) j (S i) L).
Qed.

(* a first block of exactly v (m+1): it merges with the next block *)
Lemma merge m n r r' N : pos r -> 3 <= N -> r ++ [S N] = S n :: r' ->
  X m (v m + 1) (v (S m) :: r) N -->+ X m (v m + 2) (v (S m) + 1 + S n :: r') (N + v (S m) + sum r + v (S m) + v m + 4).
Proof.
  intros Hr HN Hn. pose proof (v_pos m) as Hw. pose proof (v_le m). pose proof (pos_app r N Hr) as Hr2. rewrite Hn in
      Hr2.
  follow11' (used m (v (S m)) r N Hr ltac:(lia) HN). rewrite Hn.
  pose proof (v_SS m) as e2. remember (v (S m)) as w eqn:Ew. set (N2 := N + w + sum r).
  replace (P w (S_ (Yt (S n :: r') N2))) with (P (w+O) (S_ (Yt (S n :: r') N2))) by (f_equal; f_equal; lia).
  follow (zigST w 1 O O (rest (S m)) (S_ (Yt (S n :: r') N2))).
  follow (pass m (S w) (S (S (v m))) _ _ ltac:(lia) ltac:(rewrite <-Ew; lia) (trip_S _ _ (trip_P w _ _ (trip_TS (S n
      :: r') N2 Hr2 ltac:(lia))))).
  change (Dl (S (v m)) (rest m)) with (Dl 1 (Dl (v m) (rest m))).
  follow (s11 (S (v m)) (Dl (v m) (rest m)) (S_ (P w (P 1 (V (S n :: r') N2))))).
  destruct w as [|w']; [lia|].
  follow (conv1' (S (v m)) (0>>Ml (Dl (v m) (rest m))) (P (S w') (P 1 (V (S n :: r') N2))) (ex_intro _ _ eq_refl)).
  rewrite P_add. replace (S w' + 1) with (S (S w')) by lia.
  change (V (S n :: r') N2) with ([1;0] *> P (S n) (S_ (Yt r' N2))).
  set (M := [0;0] *> Ml (Dl (v m) (rest m))).
  follow (m_g1 (S w') n (0>>[0;1;0] *> El (S (S (v m))) M) (S_ (Yt r' N2))).
  set (Y := fun k => S_ (Yt r' (k + N2))).
  assert (hY : forall k, Trip (Y k) (Y (S k))) by (intro k; apply trip_S, trip_Y).
  follow (proj2 (hY O) (A0 (S n) (El (S (S w')) (0>>[0;1;0] *> El (S (S (v m))) M)))).
  follow (mc1 _ _ n (El (S w') (0>>[0;1;0] *> El (S (S (v m))) M)) (hY 1%nat)).
  follow (mcs Y hY (S w') n 2%nat (0>>[0;1;0] *> El (S (S (v m))) M)).
  follow (mg3 _ _ (n + S w') (El (S (v m)) M) (hY (2 + S w')%nat)).
  follow (mp1 _ _ (S (n + S w')) (El (v m) M) (hY (S (2 + S w'))%nat)).
  follow (mpks Y hY (v m) O (S (n + S w')) (S (S (2 + S w')))%nat M).
  follow (m_end (S (n + S w')) (O + v m) (Dl (v m) (rest m)) (Y (S (S (2 + S w')) + v m)%nat)).
  unfold Y. done_.
Qed.

(* a first block of v (m+3) - 1: it merges with the next block, one level up *)
Lemma mergeTop m a n r r' N : pos r -> 3 <= N -> a + 1 = v (S (S (S m))) -> r3 a r N = S n :: r' ->
  X m (v m + 1) (a::r) N -->+ X (S m) 1 (a + 1 + S n :: r') (N3 m a r N + a + 3).
Proof.
  intros Hr HN Ha Hn. pose proof (v_le m). pose proof (v_le (S m)).
  assert (Hr3 : pos (r3 a r N)) by (apply pos_app, pos_app, Hr). rewrite Hn in Hr3.
  follow11' (hard_trips m a r N Hr HN ltac:(vlia)).
  rewrite W_in by vlia. replace (a - v (S m) - 1 - (v (S m) + v m + 2)) with O by vlia.
  rewrite P_add. replace (v (S m) + 1 + (v (S m) + v m + 2)) with a by vlia. rewrite Hn.
  follow (progress_evstep _ _ _ (up_pass m 1 _ _ (trip_S _ _ (trip_P a _ _ (trip_TS (S n :: r') (N3 m a r N) Hr3
      ltac:(unfold N3; lia)))))).
  set (N3' := N3 m a r N).
  destruct a as [|a']; [vlia|].
  change (Dl (S (v (S m))) (rest (S m))) with (Dl 1 (Dl (v (S m)) (rest (S m)))).
  follow (s11 O (Dl (v (S m)) (rest (S m))) (S_ (P (S a') (P 1 (V (S n :: r') N3'))))).
  follow (conv1' O (0>>Ml (Dl (v (S m)) (rest (S m)))) (P (S a') (P 1 (V (S n :: r') N3'))) (ex_intro _ _ eq_refl)).
  rewrite P_add. replace (S a' + 1) with (S (S a')) by lia.
  change (V (S n :: r') N3') with ([1;0] *> P (S n) (S_ (Yt r' N3'))).
  set (M := [0;0] *> Ml (Dl (v (S m)) (rest (S m)))).
  follow (m_g1 (S a') n (0>>[0;1;0] *> El 1 M) (S_ (Yt r' N3'))).
  set (Y := fun k => S_ (Yt r' (k + N3'))).
  assert (hY : forall k, Trip (Y k) (Y (S k))) by (intro k; apply trip_S, trip_Y).
  follow (proj2 (hY O) (A0 (S n) (El (S (S a')) (0>>[0;1;0] *> El 1 M)))).
  follow (mc1 _ _ n (El (S a') (0>>[0;1;0] *> El 1 M)) (hY 1%nat)).
  follow (mcs Y hY (S a') n 2%nat (0>>[0;1;0] *> El 1 M)).
  follow (mg3 _ _ (n + S a') M (hY (2 + S a')%nat)).
  follow (m_end2 (S (n + S a')) (Dl (v (S m)) (rest (S m))) (Y (S (2 + S a'))%nat)).
  unfold Y. done_.
Qed.

(** ** The rounds with a first block of v (m+1) + 1, and the halts with an exact first block *)
Lemma g_s110 L Y :
  [1;1;0;0;1;0;0;0;0] *> L {{D}}> [0;1;0;0;0;1;0;0;0;1] *> Y -->*
  [0;0;1;0;0;0;1;0;1;1;1;0;0;0;0] *> L {{A}}> [1;0;0;1] *> Y.
Proof. es' & L Y. Qed.
Lemma g_e1 L Y :
  [0;0;1;0;0;0;1;0;1;1;1;0;0;0] *> L {{D}}> [0;1;0;0;0;1] *> Y -->*
  L {{B}}> [0;0;0;0;1;0;1;1;0;1;0;0;1;0;0;0;1;0;1;1] *> Y.
Proof. es' & L Y. Qed.
Lemma s110 w K r N : pos r -> 1 <= N ->
  S11 (Dl (S (S w)) K) (S_ (Yt r N)) -->* CV (0>>[0;1;0;0;0;1;0;1;1;1;0;0;0] *> Dl (S w) K) (Yt r N).
Proof. intros Hr HN. destruct (Yt_pos r N Hr HN) as (Y & E & _). rewrite E. exact (g_s110 ([1;0;0;0] *> Dl w K)
    ([0;1;0;0] *> Y)). Qed.
Lemma e1 L r N : pos r -> 1 <= N ->
  PT (0>>[0;1;0;0;0;1;0;1;1;1;0;0;0] *> L) (Yt r N) -->* LT L (P 1 (S_ (T (Yt r N)))).
Proof. intros Hr HN. destruct (Yt_pos r N Hr HN) as (Y & E & _). rewrite E. exact (g_e1 L ([0;1;0;0] *> Y)). Qed.

Lemma exact_start m n r N : pos r -> 1 <= n -> 3 <= N ->
  X m (v m + 1) (v (S m) + 1 :: n :: r) N -->+ LT (Ml (Dl (v m) (rest m)))
   (P (v m + 2) (S_ (P (v (S m) + 1) (S_ (W n ((r ++ [S N]) ++ [S (N + (v (S m) + 1) + sum (n::r))])
     (N + (v (S m) + 1) + sum (n::r) + sum (n :: r ++ [S N])) (v (S (S m)))))))).
Proof.
  intros Hr Hn HN. assert (Hr1 : pos (n::r)) by (constructor; assumption).
  pose proof (pos_app _ N Hr1) as Hr2. pose proof (v_le m). pose proof (v_pos m) as Hw. pose proof (v_SS m) as e2.
  follow11' (used m (v (S m) + 1) (n::r) N Hr1 ltac:(lia) HN).
  set (N2 := N + (v (S m) + 1) + sum (n::r)). set (Y0 := S_ (Yt ((n::r)++[S N]) N2)).
  fit (zigST (v (S m)) 1 O 1 (rest (S m)) Y0).
  fit (pass m (S (v (S m))) (S (S (v m))) _ _ ltac:(lia) ltac:(lia) (trip_S _ _ (trip_P (v (S m)) _ _ (trip_T O Y0)))).
  change (P 0 Y0) with Y0. set (R := Dl (v m) (rest m)).
  destruct (v (S m)) as [|w1]; [lia|]. replace (S w1 + 1) with (S (S w1)) in * by lia.
  change (Dl (S (v m)) (rest m)) with (Dl 1 R).
  follow (s11 (S (v m)) R (S_ (P (S (S w1)) (T Y0)))).
  follow (conv1' (S (v m)) (0>>Ml R) (P (S (S w1)) (T Y0)) (ex_intro _ _ eq_refl)).
  follow (convT _ _ (S w1) (El (S (S (v m))) ([0;0] *> Ml R)) (trip_S _ _ (trip_Y ((n::r)++[S N]) N2))).
  rewrite rot.
  follow (s110 w1 (Ew (Dl (S (S (v m))) (Ml R))) ((n::r)++[S N]) (S N2) Hr2 ltac:(lia)).
  follow (conv ((n::r)++[S N]) (S N2) ([0;1;0;0;0;1;0;1;1;1;0;0;0] *> Dl (S w1) (Ew (Dl (S (S (v m))) (Ml R)))) Hr2
      ltac:(lia)).
  pose proof (pos_app _ N2 Hr2) as Hr3.
  follow (e1 (Dl (S w1) (Ew (Dl (S (S (v m))) (Ml R)))) (((n::r)++[S N])++[S N2]) (S N2 - 1 + sum ((n::r)++[S N])) Hr3
      ltac:(lia)).
  set (r5 := (r ++ [S N]) ++ [S N2]). pose proof (pos_app _ N2 (pos_app r N Hr)) as Hr5.
  set (N5 := S N2 - 1 + sum ((n::r)++[S N])).
  change (((n::r)++[S N])++[S N2]) with (n::r5).
  replace (S_ (T (Yt (n::r5) N5))) with (S_ (W n r5 N5 O)) by (rewrite W_in by lia; rewrite Nat.sub_0_r; reflexivity).
  fit (zigs2 (fun k => S_ (W n r5 N5 k)) (S w1) (S (v m)) 1 (Ml R) (fun k => trip_S _ _ (trip_W n r5 N5 k Hr5
      ltac:(lia)))).
  replace (S (w1 + S (v m) + 1)) with (v (S (S m))) by lia. replace (v m + 2) with (S (S (v m))) by lia.
  replace N5 with (N2 + sum (n :: r ++ [S N])) by (unfold N5; cbn [List.app]; lia). finish.
Qed.

Lemma wlow m n r N : pos r -> 1 <= n -> 3 <= N -> n + 2 <= v (S (S m)) ->
  X m (v m + 1) (v (S m) + 1 :: n :: r) N -->+ X m (v m + 2) (v (S m) + 1 :: S n :: r ++ [S N] ++ [N + (v (S m) + 1) +
      n + sum r + 1])
    (6*N + 6*sum r + 4*n + 4*(v (S m) + 1) + v m + 4).
Proof.
  intros Hr Hn HN Hc. pose proof (v_SS m). follow11' (exact_start m n r N Hr Hn HN). rewrite W_end by lia.
  replace (r ++ [S N] ++ [N + (v (S m) + 1) + n + sum r + 1]) with ((r ++ [S N]) ++ [S (N + (v (S m) + 1) + sum
      (n::r))])
    by (rewrite <-app_assoc; cbn [List.app]; repeat f_equal; rewrite sum_cons; lia).
  replace (6*N + 6*sum r + 4*n + 4*(v (S m) + 1) + v m + 4) with
    (2 * (N + (v (S m) + 1) + sum (n::r) + sum (n :: r ++ [S N])) + 1 + sum ((r ++ [S N]) ++ [S (N + (v (S m) + 1) +
        sum (n::r))]) + (v (S (S m)) - n - 2))
    by (repeat rewrite ?sum_cons, ?sum_snoc; lia).
  unfold X. cbn [Yt]. finish.
Qed.

Notation N2e N w n r := (N + (w + 1) + sum (n::r)).
Notation N3e N w n r := (N2e N w n r + sum (n :: r ++ [S N])).
Lemma exact_far m n k r N : pos r -> 3 <= N -> n = v (S (S m)) + S (S k) ->
  X m (v m + 1) (v (S m) + 1 :: n :: r) N -->+ LT (Ml (Dl (v (S m)) (rest (S m))))
   (P 1 (S_ (P (S (v (S m))) (S_ (P (1 + v (S (S m))) (W (S k)
     (((r ++ [S N]) ++ [S (N2e N (v (S m)) n r)]) ++ [S (N3e N (v (S m)) n r)])
     (N3e N (v (S m)) n r + sum (S k :: (r ++ [S N]) ++ [S (N2e N (v (S m)) n r)]))
     (v (S (S (S m)))))))))).
Proof.
  intros Hr HN Hk. pose proof (v_SS m) as e2. pose proof (v_SS (S m)) as e3. pose proof (v_le m).
  follow11' (exact_start m n r N Hr ltac:(lia) HN). rewrite W_in by lia. replace (n - v (S (S m))) with (S (S k)) by
      lia.
  set (N2 := N2e N (v (S m)) n r). set (N3 := N2 + sum (n :: r ++ [S N])). set (r5 := (r ++ [S N]) ++ [S N2]).
  pose proof (pos_app _ N2 (pos_app r N Hr)) as Hr5. fold r5 in Hr5.
  set (c := v (S (S m))). set (w := v (S m)). set (Y5 := S_ (Yt r5 N3)).
  follow (progress_evstep _ _ _ (up_pass m 1 _ _ (trip_S _ _ (trip_P (w + 1) _ _ (trip_S _ _ (trip_P c _ _ (trip_T (S
      k) Y5))))))).
  rewrite P_add. replace (c+1) with (S c) by lia. replace (w+1) with (S w) by lia.
  set (R1 := Dl (v (S m)) (rest (S m))). change (Dl (S (v (S m))) (rest (S m))) with (Dl 1 R1).
  follow (s11 O R1 (S_ (P (S w) (S_ (P (S c) (T (P (S k) Y5))))))).
  follow (conv1' O (0>>Ml R1) (P (S w) (S_ (P (S c) (T (P (S k) Y5))))) (ex_intro _ _ eq_refl)).
  follow (conv1' w ([0;1;0] *> El 1 ([0;0] *> Ml R1)) (P (S c) (T (P (S k) Y5))) (ex_intro _ _ eq_refl)).
  follow (convT _ _ c (El (S w) (0>>[0;1;0] *> El 1 ([0;0] *> Ml R1))) (trip_P (S k) _ _ (trip_S _ _ (trip_Y r5 N3)))).
  change ([1;0] *> El (S w) (0>>[0;1;0] *> El 1 ([0;0] *> Ml R1))) with ([1;0] *> El (S w) ([0;0] *> ([1;0] *> El 1
      ([0;0] *> Ml R1)))).
  rewrite !rot. set (Lx := Ew (Dl (S w) (Ew (Dl 1 (Ml R1))))). change (Dl (S c) Lx) with (Dl 1 (Dl c Lx)).
  follow (s11 k (Dl c Lx) (S_ (Yt r5 (S N3)))).
  follow (conv (S k :: r5) (S N3) (0>>Ml (Dl c Lx)) ltac:(constructor; [lia|exact Hr5]) ltac:(lia)).
  follow (X_of_PT (Dl c Lx) (Yt ((S k::r5)++[S N3]) (S N3 - 1 + sum (S k :: r5)))).
  follow (progress_evstep _ _ _ (mark (Dl c Lx) (Yt ((S k::r5)++[S N3]) (S N3 - 1 + sum (S k :: r5))))).
  set (r6 := r5 ++ [S N3]). pose proof (pos_app _ N3 Hr5) as Hr6. fold r6 in Hr6.
  set (N5 := S N3 - 1 + sum (S k :: r5)). change ((S k::r5)++[S N3]) with (S k :: r6).
  replace (T (Yt (S k :: r6) N5)) with (W (S k) r6 N5 O) by (rewrite W_in by lia; rewrite Nat.sub_0_r; reflexivity).
  fit (zigs2 (fun j => W (S k) r6 N5 j) c w 1 (Ew (Dl 1 (Ml R1))) (fun j => trip_W (S k) r6 N5 j Hr6 ltac:(lia))).
  follow (zigE _ _ (Ml R1) (trip_P (S w) _ _ (trip_S _ _ (trip_P (1+c) _ _ (trip_W (S k) r6 N5 (c + w + 1) Hr6
      ltac:(lia)))))).
  replace (S (c + w + 1)) with (v (S (S (S m)))) by lia. replace N5 with (N3 + sum (S k :: r5)) by (unfold N5; lia).
  finish.
Qed.

Lemma wnest m n r N : pos r -> 3 <= N -> v (S (S m)) + 2 <= n -> n + 3 <= v (S (S (S (S m)))) ->
  X m (v m + 1) (v (S m) + 1 :: n :: r) N -->+ X (S m) 1 (v (S m) + 1 :: S n :: r ++ [S N] ++ [N + (v (S m) + 1) + n +
      sum r + 1]
    ++ [2*N + 2*n + 2*sum r + (v (S m) + 1) + 2]) (12*N + 10*n + 12*sum r + 7*(v (S m) + 1) + 9).
Proof.
  intros Hr HN H1 H2. pose proof (v_SS m) as e2. pose proof (v_SS (S m)) as e3. pose proof (v_SS (S (S m))) as e4.
  follow11' (exact_far m n (n - v (S (S m)) - 2) r N Hr HN ltac:(lia)). rewrite W_end by lia. rewrite P_add.
  set (k := n - v (S (S m)) - 2).
  replace (r ++ [S N] ++ [N + (v (S m) + 1) + n + sum r + 1] ++ [2*N + 2*n + 2*sum r + (v (S m) + 1) + 2]) with
    (((r ++ [S N]) ++ [S (N2e N (v (S m)) n r)]) ++ [S (N3e N (v (S m)) n r)])
    by (rewrite <-!app_assoc; cbn [List.app]; repeat f_equal; repeat rewrite ?sum_cons, ?sum_snoc; lia).
  replace (12*N + 10*n + 12*sum r + 7*(v (S m) + 1) + 9) with
    (2 * (N3e N (v (S m)) n r + sum (S k :: (r ++ [S N]) ++ [S (N2e N (v (S m)) n r)])) + 1
      + sum (((r ++ [S N]) ++ [S (N2e N (v (S m)) n r)]) ++ [S (N3e N (v (S m)) n r)]) + (v (S (S (S m))) - S k - 2))
    by (unfold k; repeat rewrite ?sum_cons, ?sum_snoc; lia).
  unfold X. cbn [Yt]. replace (1 + v (S (S m)) + S (S k)) with (S n) by lia. replace (S (v (S m))) with (v (S m) + 1)
      by lia.
  finish.
Qed.

(** ** Halting *)
Lemma trip_halts2 p q L Y : halts tm ([0;0;0] *> L {{A}}> T ([0;1;0;0] *> P (S p) (S_ (P (S q) (T (1>>Y)))))).
Proof.
  eapply halts_evstep with (c' := [1;0;1;0;1;1] *> [0;1;0;1;1]^^(S q) *> [0;0;1;0] *> El (S (S p)) ([1;1] *> L) {{F}}>
      1>>Y).
  - apply halted_halts. reflexivity.
  - follow (V0 L (P (S p) (S_ (P (S q) (T (1>>Y)))))).
    follow (V1 (S p) L ([0;1;0;0] *> P q (T (1>>Y)))).
    follow (crossA (S p + 1) ([1;1] *> L) ([1;0;1;0;1;0;1;0;0] *> P q (T (1>>Y)))).
    replace (S p + 1) with (S (S p)) by lia. generalize (El (S (S p)) ([1;1] *> L)) as K; intro K.
    es' q & K Y.
Qed.
Lemma trips_halt2 i : forall p q L Y, halts tm ([0;0;0] *> L {{A}}> P i (T ([0;1;0;0] *> P (S p) (S_ (P (S q) (T
    (1>>Y))))))).
Proof.
  induction i as [|i IH]; intros; [apply trip_halts2|].
  eapply halts_evstep; [apply (IH p q ([0;1;0;1;1] *> L) Y)|].
  change (P (S i) ?X) with (P 1 (P i X)). generalize (P i (T ([0;1;0;0] *> P (S p) (S_ (P (S q) (T (1>>Y))))))) as Z;
      intro Z. es' & L Z.
Qed.
(* the last trips of a halting run: the second block from the end is used up and meets the marker *)
Lemma halts_end2 n p q L Y : halts tm (LT (Dl (S (S (S n))) L) (P 1 (T (P 1 (S_ (P (S (S p)) (S_ (P (S q) (T
    (1>>Y)))))))))).
Proof.
  eapply halts_evstep; [apply (trips_halt2 5 p q ([0;1;0;1;1;1;0;0;0] *> Dl n L) Y)|].
  follow (zig _ _ (Dl (S (S n)) L) (trip_P 1 _ _ (trip_T O (S_ (P (S (S p)) (S_ (P (S q) (T (1>>Y))))))))).
  follow (zig _ _ (Dl (S n) L) (trip_P 3 _ _ (trip_TS1 (P (S p) (S_ (P (S q) (T (1>>Y)))))))).
  change (P 1 (P 3 (P 1 ?X))) with (P 5 X). generalize (P 5 (T ([0;1;0;0] *> P (S p) (S_ (P (S q) (T (1>>Y))))))) as
      Z; intro Z.
  change (Dl (S n) L) with ([0;1;0;0;0] *> Dl n L). generalize (Dl n L) as K; intro K. es' & K Z.
Qed.


Lemma one_PS k Y : exists Z, P k (S_ Y) = 1>>Z.
Proof. destruct k; eexists; reflexivity. Qed.
Lemma v2_ge m : 3 <= v (S (S m)).
Proof. pose proof (v_SS m). pose proof (v_pos m). lia. Qed.

(* a first block of v (m+2) + 1 in front of a second block of at least v (m+5) - 1 *)
Lemma exact_halts_a m n r N : pos r -> 3 <= N -> v (S (S (S (S (S m))))) <= S n ->
  halts tm (X (S m) (v (S m) + 1) (v (S (S m)) + 1 :: n :: r) N).
Proof.
  intros Hr HN Hn. pose proof (v_SS (S m)). pose proof (v_SS (S (S m))). pose proof (v_SS (S (S (S m)))). pose proof
      (v2_ge m).
  eapply halts_evstep; [|apply progress_evstep, (exact_far (S m) n (n - v (S (S (S m))) - 2) r N Hr HN ltac:(lia))].
  rewrite W_in by lia. rewrite P_add.
  match goal with |- context [P (S ?k - ?c) (S_ ?Y)] => destruct (one_PS (S k - c) Y) as [Y' ->] end.
  eapply halts_evstep; [|apply progress_evstep, mark].
  destruct (v (S (S m))) as [|[|[|n'] ] ] eqn:E2; try lia.
  match goal with |- context [P (1 + ?a + ?b) _] => replace (1 + a + b) with (S (a + b)) by lia end.
  apply halts_end2.
Qed.

(* a first block of v (m+4) in front of a second block of at least v (m+4) *)
Lemma exact_halts_b m n r N : pos r -> 3 <= N -> v (S (S (S (S m)))) <= n ->
  halts tm (X (S m) (v (S m) + 1) (v (S (S (S (S m)))) :: n :: r) N).
Proof.
  intros Hr HN Hn. pose proof (v_SS m). pose proof (v_SS (S m)). pose proof (v_SS (S (S m))). pose proof (v2_ge m).
      pose proof (v_pos m).
  assert (Hr1 : pos (n::r)) by (constructor; [lia|exact Hr]).
  set (a := v (S (S (S (S m))))).
  eapply halts_evstep; [|apply progress_evstep, (hard_trips (S m) a (n::r) N Hr1 HN ltac:(unfold a; lia))].
  rewrite W_in by (unfold a; lia). replace (a - v (S (S m)) - 1 - (v (S (S m)) + v (S m) + 2)) with 1%nat by (unfold
      a; lia).
  set (N3' := N3 (S m) a (n::r) N). set (r3' := r3 a (n::r) N). set (Y0 := S_ (Yt r3' N3')).
  assert (Hr3 : pos r3') by (apply pos_app, pos_app, Hr1). assert (HN3 : 3 <= N3') by (unfold N3', N3; lia).
  eapply halts_evstep; cycle 1.
  { follow (progress_evstep _ _ _ (up_pass (S m) 1 _ _ (trip_S _ _ (trip_P (v (S (S m)) + 1) _ _ (trip_P (v (S (S m))
      + v (S m) + 2) _ _ (trip_T O Y0)))))).
    rewrite !P_add. change (P 0 Y0) with Y0.
    set (b := v (S (S m)) + v (S (S (S m)))).
    match goal with |- context [P ?x (T Y0)] => replace x with (S (S b)) by (unfold b; lia) end.
    set (R2 := Dl (v (S (S m))) (rest (S (S m)))). change (Dl (S (v (S (S m)))) (rest (S (S m)))) with (Dl 1 R2).
    follow (s11 O R2 (S_ (P (S (S b)) (T Y0)))).
    follow (conv1' O (0>>Ml R2) (P (S (S b)) (T Y0)) (ex_intro _ _ eq_refl)).
    follow (convT _ _ (S b) (El 1 ([0;0] *> Ml R2)) (trip_S _ _ (trip_Y r3' N3'))).
    rewrite rot.
    follow (s110 b (Ew (Dl 1 (Ml R2))) r3' (S N3') Hr3 ltac:(lia)).
    follow (conv r3' (S N3') ([0;1;0;0;0;1;0;1;1;1;0;0;0] *> Dl (S b) (Ew (Dl 1 (Ml R2)))) Hr3 ltac:(lia)).
    pose proof (pos_app _ N3' Hr3) as Hr4.
    follow (e1 (Dl (S b) (Ew (Dl 1 (Ml R2)))) (r3' ++ [S N3']) (S N3' - 1 + sum r3') Hr4 ltac:(lia)).
    set (r7 := ((r ++ [S N]) ++ [S (N + a + sum (n::r))]) ++ [S N3']). set (N5 := S N3' - 1 + sum r3').
    assert (Hr7 : pos r7) by (apply pos_app, pos_app, pos_app, Hr).
    change (r3' ++ [S N3']) with (n :: r7).
    replace (S_ (T (Yt (n::r7) N5))) with (S_ (W n r7 N5 O)) by (rewrite W_in by lia; rewrite Nat.sub_0_r; reflexivity).
    fit (zigs2 (fun k => S_ (W n r7 N5 k)) (S b) O 1 (Ml R2) (fun k => trip_S _ _ (trip_W n r7 N5 k Hr7 ltac:(lia)))).
    rewrite W_in by (unfold b, a in *; lia).
    apply evstep_refl. }
  match goal with |- context [P (n - ?c) (S_ ?Y)] => destruct (one_PS (n - c) Y) as [Y' ->] end.
  cbn beta. eapply halts_evstep; [|apply progress_evstep, mark].
  destruct (v (S (S m))) as [|[|[|n'] ] ] eqn:E2; try lia.
  match goal with |- context [P ?x (S_ (P ?y (T _)))] => replace x with (S (S (x - 2))) by lia; replace y with (S (y -
      1)) by lia end.
  apply halts_end2.
Qed.

(** ** The statements *)
Inductive Hard : nat*nat*list nat*nat -> nat*nat*list nat*nat -> Prop :=
| h_low m a r N : S a = v (S m) ->
    Hard [[m, v m + 1, a::r, N]] [[m, v m + 2, S a :: (r ++ [S N]) ++ [2*(N + a + sum r) + 1 + sum (r ++ [S N])],
      2*(N + a + sum r) + 1 + sum (r ++ [S N]) + (v m + 1) + sum (S a :: r ++ [S N])]]
| h_top m a r N : a + 2 = v (S (S (S m))) ->
    Hard [[m, v m + 1, a::r, N]] [[S m, 1, S a :: r3 a r N ++ [2 * N3 m a r N + 1 + sum (r3 a r N)],
      2 * N3 m a r N + 1 + sum (r3 a r N) + sum (S a :: r3 a r N)]]
| h_merge m n r r' N : r ++ [S N] = S n :: r' ->
    Hard [[m, v m + 1, v (S m) :: r, N]] [[m, v m + 2, v (S m) + 1 + S n :: r', N + v (S m) + sum r + v (S m) + v m +
        4]]
| h_mergeTop m a n r r' N : a + 1 = v (S (S (S m))) -> r3 a r N = S n :: r' ->
    Hard [[m, v m + 1, a::r, N]] [[S m, 1, a + 1 + S n :: r', N3 m a r N + a + 3]]
| h_wlow m n r N : n + 2 <= v (S (S m)) ->
    Hard [[m, v m + 1, v (S m) + 1 :: n :: r, N]]
      [[m, v m + 2, v (S m) + 1 :: S n :: r ++ [S N] ++ [N + (v (S m) + 1) + n + sum r + 1],
        6*N + 6*sum r + 4*n + 4*(v (S m) + 1) + v m + 4]]
| h_wnest m n r N : v (S (S m)) + 2 <= n -> n + 3 <= v (S (S (S (S m)))) ->
    Hard [[m, v m + 1, v (S m) + 1 :: n :: r, N]]
      [[S m, 1, v (S m) + 1 :: S n :: r ++ [S N] ++ [N + (v (S m) + 1) + n + sum r + 1]
          ++ [2*N + 2*n + 2*sum r + (v (S m) + 1) + 2],
        12*N + 10*n + 12*sum r + 7*(v (S m) + 1) + 9]].

(* two exact sizes of the first block that halt, depending on the second block *)
Inductive ExactHalt : nat*nat*list nat*nat -> Prop :=
| eh_b m n r N : v (S (S (S (S m)))) <= n -> ExactHalt [[S m, v (S m) + 1, v (S (S (S (S m)))) :: n :: r, N]]
| eh_a m n r N : v (S (S (S (S (S m))))) <= S n -> ExactHalt [[S m, v (S m) + 1, v (S (S m)) + 1 :: n :: r, N]].

Inductive Round s t : Prop :=
| r_next : Next s t -> Round s t
| r_hard : Hard s t -> Round s t.
Inductive Rounds : nat*nat*list nat*nat -> nat*nat*list nat*nat -> Prop :=
| rs_refl s : Rounds s s
| rs_step s t u : Round s t -> Rounds t u -> Rounds s u.
Definition Dead s := exists t, Rounds s t /\ (Fatal t \/ ExactHalt t).

Ltac pos_tac := unfold pos in *; repeat match goal with
  | |- Forall _ (_ ++ _) => apply Forall_app; split
  | |- Forall _ (_ :: _) => constructor
  | |- Forall _ [] => constructor
  | |- le 1 _ => lia
  end; try assumption.

Lemma hard s t : good s -> Hard s t -> good t /\ cfg s -->+ cfg t.
Proof.
  intros G H. destruct H; cbn [cfg good] in *; destruct G as [Hr HN].
  - inversion Hr as [|? ? Ha Hr']. split; [split; [pos_tac|lia]|]. apply low; assumption.
  - inversion Hr as [|? ? Ha Hr']. split; [split; [pos_tac|unfold N3; lia]|]. apply top; assumption.
  - inversion Hr as [|? ? Ha Hr']. pose proof (pos_app r N Hr') as Hr2. rewrite H in Hr2. inversion Hr2.
    split; [split; [pos_tac|lia]|]. apply merge; assumption.
  - inversion Hr as [|? ? Ha Hr']. assert (Hr3 : pos (r3 a r N)) by (apply pos_app, pos_app, Hr').
    rewrite H0 in Hr3. inversion Hr3. split; [split; [pos_tac|unfold N3; lia]|]. apply mergeTop; assumption.
  - inversion Hr as [|? ? Ha Hr']. inversion Hr' as [|? ? Hn Hr'']. split; [split; [pos_tac|lia]|]. apply wlow;
      assumption.
  - inversion Hr as [|? ? Ha Hr']. inversion Hr' as [|? ? Hn Hr'']. split; [split; [pos_tac|lia]|]. apply wnest;
      assumption.
Qed.
Lemma exact_halts s : good s -> ExactHalt s -> halts tm (cfg s).
Proof.
  intros G H. destruct H; cbn [cfg good] in *; destruct G as [Hr HN];
    inversion Hr as [|? ? Ha Hr']; inversion Hr' as [|? ? Hn Hr''].
  - apply exact_halts_b; assumption.
  - apply exact_halts_a; assumption.
Qed.

Theorem dead_halts s : good s -> Dead s -> halts tm (cfg s).
Proof.
  intros G (t & H & E). revert G. induction H as [s|s t u R _ IH]; intro G.
  - destruct E as [E|E]; [|apply exact_halts; assumption].
    destruct E. destruct G as [Hr HN]. inversion Hr. apply fatal; assumption.
  - assert (Hs : good t /\ cfg s -->+ cfg t) by (destruct R as [R|R]; [apply next|apply hard]; assumption).
    destruct Hs as [G' Hs]. eapply halts_evstep; [exact (IH E G')|apply progress_evstep, Hs].
Qed.
