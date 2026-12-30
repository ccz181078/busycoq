(** * 1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LA--- and two machines with the same table:
    1RB1LF_1RC1LD_1LB1LE_1LE0LD_0LA0RE_1RD--- and 1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RC---
    (its mirror image, started in the states C and D).

    A counter with the levels v = 0, 1, 3, 6, 11, 19, 32, .. in front of a stack of blocks (10100)^n takes the
    blocks from the front and puts new ones at the end.  A used-up counter in front of a block of at least twice the
    level three further up halts.  Here: every round, for all sizes ([next]), the halt ([fatal]), the runs from blank
    tape to the first round, and so [first_halts]: the machines halt if rounds of [Next] lead from their first round
    start to a [Fatal] one.  That they do is arithmetic: FibStackHalt.v has a shorter proof for the first two, and
    FibStack3Halt3.v is about the third. *)
From BusyCoq Require Import Individual62 ES_v3.
Require Import ZArith Lia List String.
Import ListNotations.

Definition tm := Eval compute in (TM_from_str "1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LA---"%string).
Notation "c -->* c'" := (c -[ tm ]->* c') (at level 40).
Notation "c -->+ c'" := (c -[ tm ]->+ c') (at level 40).

(* Words are written from the head outwards on both sides. *)
Notation P n X := ([1;0;1;0;0]^^n *> X).
Notation S_ X := ([1;0;0;0] *> X).
Notation T X := ([1;0;1] *> X).
Notation Dl n L := ([0;1;0;0;0]^^n *> L).
Notation El n L := ([0;0;0;1;0]^^n *> L).
Notation Ml L := ([1;0;1;1;1;0;0;0] *> L).
Notation Ew L := ([1;0;0;0] *> L).
(* the head at a word of the chain, at a word of the converted stack, after the pass *)
Notation LT L X := (L {{B}}> [0;0;0;0;1;0;1] *> X).
Notation PT L X := (L {{D}}> [0;1;0;0;0] *> X).
Notation S11 L X := ([1;1;0] *> L {{D}}> [0;1;0;0;0] *> X).
Notation CV L X := (L {{A}}> [1;0;0] *> X).

(* the head goes right over X and comes back with X' *)
Definition Trip (X X':side) :=
  (exists Z, X' = 1 >> Z) /\ forall L, [0;0;0] *> L {{A}}> X -->* L {{B}}> [1;0;0] *> X'.

Tactic Notation "trip" ident(Z) ident(H) := intros [[Z ->] H].
Ltac es_v3_TL ::= constr:(N.to_nat 2000).
Ltac natcst n := lazymatch n with O => idtac | S ?n => natcst n end.
Ltac es_v3_pre ::= repeat match goal with
  | |- context[?w ^^ (S ?n)] => natcst n; let t := eval cbv in (w ^^ (S n)) in change (w ^^ (S n)) with t
  | |- context[_ ^^ (S ?n)] => is_var n; replace (S n) with (n+1) by (rewrite Nat.add_comm; reflexivity) end.
Ltac by_trip H := eapply evstep_trans; [|eapply evstep_trans; [apply H|]].


Lemma P_add a b Y : P a (P b Y) = P (a+b) Y.
Proof. apply lpow_add'. Qed.
Ltac fit H := let h := fresh "h" in pose proof H as h; cbn [Nat.add] in h; rewrite ?P_add in h; follow h; clear h.
Ltac evstep_to c := eapply evstep_trans with (c':=c).
Ltac follow11' H := eapply progress_evstep_trans; [apply H|].
Ltac fin := try change (list_sum []) with O; rewrite ?P_add; finish.

Lemma zeros k : 0inf = [0]^^k *> 0inf.
Proof. symmetry. apply lpow_all0. solve_const0_eq. Qed.
(* only k blank cells to the right are visited, and j of them are blank again at the end *)
Ltac pad k j Y := rewrite (zeros j) at 3 4; rewrite (zeros k) at 1 2; cbn [lpow List.app]; generalize 0inf as Y; intro Y.

Lemma trip_S X X' : Trip X X' -> Trip (S_ X) (S_ X').
Proof.
  trip Z H. split; [eexists; reflexivity|intro L].
  by_trip (H ([1;0;1;1] *> L)); [es' & L X|es' & L Z].
Qed.
Lemma trip_P1 X X' : Trip X X' -> Trip (P 1 X) (P 1 X').
Proof.
  trip Z H. split; [eexists; reflexivity|intro L].
  by_trip (H ([0;1;0;1;1] *> L)); [es' & L X|es' & L Z].
Qed.
Lemma trip_P n X X' : Trip X X' -> Trip (P n X) (P n X').
Proof. intro H. induction n; [exact H|exact (trip_P1 _ _ IHn)]. Qed.

(* the stack: blocks r, last block N *)
Fixpoint Yt r N : side := match r with [] => P N (1 >> 0inf) | n::r => P n (S_ (Yt r N)) end.
(* the stack while its first block is being used up *)
Definition V r N := T (Streams.tl (Yt r N)).
Definition pos := Forall (le 1).
Notation sum := list_sum.

Lemma trip_Y r N : Trip (Yt r N) (Yt r (S N)).
Proof.
  induction r as [|n r IH]; cbn [Yt].
  - replace (S N) with (N+1) by lia. rewrite <-lpow_add'. apply trip_P.
    split; [eexists; reflexivity|intro L; pad 7 2 Y; es' & L Y].
  - apply trip_P, trip_S, IH.
Qed.
Lemma Yt_pos r N : pos r -> 1 <= N -> exists Y, Yt r N = P 1 Y /\ V r N = T ([0;1;0;0] *> Y).
Proof.
  intros H HN. unfold V. destruct r as [|[|a] r]; cbn [Yt].
  - destruct N; [lia|]. eexists; split; reflexivity.
  - inversion H; lia.
  - eexists; split; reflexivity.
Qed.
Lemma trip_T w Y : Trip (T (P (S w) Y)) (P 1 (T (P w Y))).
Proof. split; [eexists; reflexivity|intro L; es' w & L Y]. Qed.
Lemma trip_TS1 Y : Trip (T (S_ (P 1 Y))) (P 1 (T ([0;1;0;0] *> Y))).
Proof. split; [eexists; reflexivity|intro L; es' & L Y]. Qed.
Lemma trip_TS r N : pos r -> 1 <= N -> Trip (T (S_ (Yt r N))) (P 1 (V r N)).
Proof. intros H HN. destruct (Yt_pos r N H HN) as (Y & -> & ->). apply trip_TS1. Qed.

(* one left word *)
Lemma pop X X' L : Trip X X' -> PT (El 1 L) X -->* PT L (P 1 X').
Proof. trip Z H. by_trip (H ([0;1;0;1;1;1;0] *> L)); [es' & L X|es' & L Z]. Qed.
Lemma zig X X' L : Trip X X' -> LT (Dl 1 L) X -->* LT L (P 1 X').
Proof. trip Z H. by_trip (H ([0;1;0;1;1;1;0;0;0] *> L)); [es' & L X|es' & L Z]. Qed.
Lemma mark L X : LT (Ml L) X -->+ LT L (P 1 (T X)).
Proof. es' & L X. Qed.
Lemma zigE X X' L : Trip X X' -> LT (Ew (Dl 1 L)) X -->* LT L (P 1 (S_ X')).
Proof. trip Z H. by_trip (H ([0;1;0;0;0;1;0;1;1;1;0;0;0] *> L)); [es' & L X|es' & L Z]. Qed.

Lemma pops (Y:nat->side) n : (forall k, Trip (Y k) (Y (S k))) ->
  forall i k L, PT (El n L) (P i (Y k)) -->* PT L (P (i+n) (Y (n+k))).
Proof.
  intro H. induction n; intros; [fin|].
  fit (pop _ _ (El n L) (trip_P i _ _ (H k))). fit (IHn (1+i) (S k) L). fin.
Qed.
Lemma zigs (Y:nat->side) n : (forall k, Trip (Y k) (Y (S k))) ->
  forall i k L, LT (Dl n L) (P i (Y k)) -->* LT L (P (i+n) (Y (n+k))).
Proof.
  intro H. induction n; intros; [fin|].
  fit (zig _ _ (Dl n L) (trip_P i _ _ (H k))). fit (IHn (1+i) (S k) L). fin.
Qed.
(* a zigzag that moves the marker T over n words, of the first or of the second block *)
Lemma zigT n : forall i w L Y, LT (Dl n L) (P i (T (P (n+w) Y))) -->* LT L (P (i+2*n) (T (P w Y))).
Proof.
  induction n; intros; [fin|].
  fit (zig _ _ (Dl n L) (trip_P i _ _ (trip_T (n+w) Y))). fit (IHn (1+(i+1)) w L Y). fin.
Qed.
Lemma zigST n : forall i k w L Y,
  LT (Dl n L) (P i (S_ (P k (T (P (n+w) Y))))) -->* LT L (P (i+n) (S_ (P (k+n) (T (P w Y))))).
Proof.
  induction n; intros; [fin|].
  fit (zig _ _ (Dl n L) (trip_P i _ _ (trip_S _ _ (trip_P k _ _ (trip_T (n+w) Y))))).
  fit (IHn (1+i) (k+1) w L Y). fin.
Qed.
Lemma popY n i r N L : PT (El n L) (P i (S_ (Yt r N))) -->* PT L (P (i+n) (S_ (Yt r (n+N)))).
Proof. apply (pops (fun k => S_ (Yt r k))). intro k. apply trip_S, trip_Y. Qed.
Lemma zigY n i r N L : LT (Dl n L) (P i (S_ (Yt r N))) -->* LT L (P (i+n) (S_ (Yt r (n+N)))).
Proof. apply (zigs (fun k => S_ (Yt r k))). intro k. apply trip_S, trip_Y. Qed.

(* the levels 0, 1, 3, 6, 11, 19, 32, .. and the chain of finished levels *)
Fixpoint v m := match m with O => 0 | S m' => match m' with O => 1 | S n => v m' + v n + 2 end end%nat.
Lemma v_SS m : v (S (S m)) = v (S m) + v m + 2. Proof. reflexivity. Qed.
Lemma v_le m : v m <= v (S m). Proof. destruct m; [cbn; lia|rewrite v_SS; lia]. Qed.
Fixpoint rest m : side := match m with
  | O => [1;0;1;1] *> 0inf
  | S m' => match m' with O => [1;0;1;1;1;0;1;1] *> 0inf | S n => Ml (Dl (v n) (rest n)) end end.
Lemma rest_SS m : rest (S (S m)) = Ml (Dl (v m) (rest m)). Proof. reflexivity. Qed.
Ltac vlia := repeat match goal with
  | |- context[v (S (S ?m))] => rewrite (v_SS m) in *
  | H : context[v (S (S ?m))] |- _ => rewrite (v_SS m) in *
  end; lia.

Lemma cross n W W' L : Trip W W' -> S11 (Dl 1 L) (P (S n) (T W)) -->* S11 (Dl (S n) (Ml L)) W'.
Proof.
  trip Z H. by_trip (H ([0;1;0] *> El (S n) ([0;0;1;0;1;1;1;0;0;0] *> L))); [es' n & L W|es' n & L Z].
Qed.
Lemma pass0 W W' : Trip W W' -> LT (rest 1) W -->* S11 (Dl 1 (rest 0)) W'.
Proof.
  trip Z H. unfold rest.
  by_trip (H ([0;1;0;0;0;0;1;0;0;0;1;0;1;1] *> 0inf)); es.
Qed.
Lemma pass1 W W' : Trip W W' -> LT (rest 2) (P 1 W) -->+ S11 (Dl 2 (rest 1)) W'.
Proof.
  trip Z H. unfold rest, v.
  eapply progress_evstep_trans; [|eapply evstep_trans; [apply (H ([0;1;0;0;0;0;1;0;0;0;0;1;0;0;0;1;0;1;1;1;0;1;1] *> 0inf))|]]; es.
Qed.
Global Opaque v rest.
(* the pass over the finished levels *)
Lemma pass m : forall x y U U', v m + 1 <= x -> y + 2 * v (S m) + 1 = x + v (S (S m)) -> Trip U U' ->
  LT (rest (S m)) (P x U) -->* S11 (Dl (S (v m)) (rest m)) (P y U').
Proof.
  enough (H : forall m, (forall x y U U', v m + 1 <= x -> y + 2 * v (S m) + 1 = x + v (S (S m)) -> Trip U U' ->
     LT (rest (S m)) (P x U) -->* S11 (Dl (S (v m)) (rest m)) (P y U')) /\
     (forall x y U U', v (S m) + 1 <= x -> y + 2 * v (S (S m)) + 1 = x + v (S (S (S m))) -> Trip U U' ->
     LT (rest (S (S m))) (P x U) -->* S11 (Dl (S (v (S m))) (rest (S m))) (P y U'))) by apply (H m).
  clear m. induction m as [|m [IH1 IH2]]; split; try exact IH2; intros x y U U' Hx Hy H.
  - replace y with x by (change (v 2) with (3)%nat in Hy; change (v 1) with (1)%nat in Hy; lia).
    apply pass0, trip_P, H.
  - change (v 3) with (6)%nat in Hy; change (v 2) with (3)%nat in Hy; change (v 1) with (1)%nat in Hx.
    replace x with (1+y) by lia. apply progress_evstep, pass1, trip_P, H.
  - pose proof (v_le m). rewrite rest_SS.
    follow (progress_evstep _ _ _ (mark (Dl (v (S m)) (rest (S m))) (P x U))).
    replace x with (v (S m) + S y) by vlia.
    fit (zigT (v (S m)) 1 (S y) (rest (S m)) U).
    fit (IH1 (1+2*v (S m)) (v (S (S m))) _ _ ltac:(vlia) ltac:(vlia) (trip_T y U)).
    fit (cross (v (S (S m))) _ _ (Dl (v m) (rest m)) (trip_P y _ _ H)). rewrite rest_SS. fin.
Qed.

(* the same from the start of a round, with something left of the counter *)
Lemma up_pass m w U U' : Trip U U' ->
  LT (Ml (Dl (v m) (rest m))) (P (v m + S w) U) -->+ S11 (Dl (S (v (S m))) (rest (S m))) (P w U').
Proof.
  intro H. destruct m as [|m].
  - apply pass1, trip_P, H.
  - pose proof (v_le m). follow11' (mark (Dl (v (S m)) (rest (S m))) (P (v (S m) + S w) U)).
    fit (zigT (v (S m)) 1 (S w) (rest (S m)) U).
    fit (pass m (1+2*v (S m)) (v (S (S m))) _ _ ltac:(vlia) ltac:(vlia) (trip_T w U)).
    fit (cross (v (S (S m))) _ _ (Dl (v m) (rest m)) (trip_P w _ _ H)). rewrite rest_SS. fin.
Qed.

(* the conversion: the stack is rebuilt with one more last block *)
Lemma sep X X' L : Trip X X' -> PT ([0;0;1;0;0;0;0;1;0;0] *> L) X -->* PT (0>>L) (P 1 (S_ X')).
Proof. trip Z H. by_trip (H ([0;1;0;0;0;1;0;1;1;1;0;0] *> L)); [es' & L X|es' & L Z]. Qed.
Lemma crossA a : forall L Y, CV L (P a Y) -->* CV (El a L) Y.
Proof.
  induction a; intros; [finish|].
  evstep_to (CV ([0;0;0;1;0] *> L) (P a Y)); [|follow IHa; rewrite lpow_shift'; finish].
  change (P (S a) Y) with ([1;0;1;0;0] *> P a Y). generalize (P a Y) as Z; intro Z. es' & L Z.
Qed.
Lemma conv1 a L Y : CV L (P a (S_ (P 1 Y))) -->* CV ([0;0;1;0] *> El a L) (P 1 Y).
Proof. follow (crossA a L (S_ (P 1 Y))). generalize (El a L) as K; intro K. es' & K Y. Qed.
Lemma sum_cons a r : sum (a::r) = a + sum r. Proof. reflexivity. Qed.
(* sweeps over a block and back *)
Lemma low0 n L Y : [1;0] *> L {{B}}> [0;1;0;1;0] *> P n (S_ (1>>Y)) -->* CV ([1;1;1;0] *> L) (P n ([1;0;1;0;1] *> Y)).
Proof. es' n & L Y. Qed.
Lemma low0_end n L Y : [1;0] *> L {{B}}> [0;1;0;1;0] *> P n (1>>0>>0>>0>>0>>Y) -->* CV ([1;1;1;0] *> L) (P n ([1;0;1;0;0] *> Y)).
Proof. es' n & L Y. Qed.
Lemma V0 L X : [0;0;0] *> L {{A}}> T ([0;1;0;0] *> X) -->* [0;1;0;1;1;0;0] *> L {{C}}> [1;0;0] *> X.
Proof. es' & L X. Qed.
Lemma V1 n L Y : [0;1;0;1;1;0;0] *> L {{C}}> [1;0;0] *> P n (S_ (1>>Y)) -->* CV ([1;1] *> L) (P (n+1) ([1;0;1;0;1] *> Y)).
Proof. es' n & L Y. Qed.
Lemma V1_end n L Y : [0;1;0;1;1;0;0] *> L {{C}}> [1;0;0] *> P n (1>>0>>0>>0>>0>>Y) -->* CV ([1;1] *> L) (P (n+1) ([1;0;1;0;0] *> Y)).
Proof. es' n & L Y. Qed.
Lemma low1 n L Y : [1;0] *> L {{B}}> [0;1;0;1;0] *> P n (S_ (P 1 Y)) -->*
  [1;0] *> El n ([1;1;1;0] *> L) {{B}}> [0;1;0;1;0] *> P 1 Y.
Proof.
  follow (low0 n L ([0;1;0;0] *> Y)). follow (crossA n ([1;1;1;0] *> L) ([1;0;1;0;1;0;1;0;0] *> Y)).
  generalize (El n ([1;1;1;0] *> L)) as K; intro K. es' & K Y.
Qed.
Lemma low1_end n L : [1;0] *> L {{B}}> [0;1;0;1;0] *> P n (1>>0inf) -->* [1;0] *> El n ([1;1;1;0] *> L) {{B}}> [0;1;0;1] *> 0inf.
Proof.
  rewrite (zeros 4) at 1 2. cbn [lpow List.app]. follow (low0_end n L 0inf).
  follow (crossA n ([1;1;1;0] *> L) ([1;0;1;0;0] *> 0inf)).
  generalize (El n ([1;1;1;0] *> L)) as K; intro K. pad (S O) 3 Y. es' & K Y.
Qed.
Lemma V2 n L Y : [0;0;0] *> L {{A}}> T ([0;1;0;0] *> P n (S_ (P 1 Y))) -->*
  [1;0] *> El (S n) ([1;1] *> L) {{B}}> [0;1;0;1;0] *> P 1 Y.
Proof.
  follow (V0 L (P n (S_ (P 1 Y)))). follow (V1 n L ([0;1;0;0] *> Y)).
  follow (crossA (n+1) ([1;1] *> L) ([1;0;1;0;1;0;1;0;0] *> Y)). rewrite Nat.add_1_r.
  generalize (El (S n) ([1;1] *> L)) as K; intro K. es' & K Y.
Qed.
Lemma V2_end n L : [0;0;0] *> L {{A}}> T ([0;1;0;0] *> P n (1>>0inf)) -->* [1;0] *> El (S n) ([1;1] *> L) {{B}}> [0;1;0;1] *> 0inf.
Proof.
  evstep_to ([0;0;0] *> L {{A}}> T ([0;1;0;0] *> P n (1>>0>>0>>0>>0>>0inf))); [rewrite (zeros 4) at 1 2; finish|].
  follow (V0 L (P n (1>>0>>0>>0>>0>>0inf))). follow (V1_end n L 0inf).
  follow (crossA (n+1) ([1;1] *> L) ([1;0;1;0;0] *> 0inf)). rewrite Nat.add_1_r.
  generalize (El (S n) ([1;1] *> L)) as K; intro K. pad (S O) 3 Y. es' & K Y.
Qed.
Lemma conv_end K : CV K (P 4 (1>>0inf)) -->* PT K (P 4 (S_ (P 3 (1>>0inf)))).
Proof. pad 23 2 Y. es' & K Y. Qed.
Lemma low_end K : [1;0] *> El 1 K {{B}}> [0;1;0;1] *> 0inf -->* PT K (P 3 (1>>0inf)).
Proof. pad 12 2 Y. es' & K Y. Qed.

Lemma conv r : forall N L, pos r -> 4 <= N ->
  CV (0>>L) (Yt r N) -->* PT (0>>L) (Yt (r++[N]) (N - 1 + sum r)).
Proof.
  induction r as [|a r IH]; intros N L Hr HN; cbn [Yt List.app]; rewrite ?sum_cons.
  - replace N with (4+(N-4)) by lia. generalize (N-4) as b; intro b.
    evstep_to (PT (El b (0>>L)) (P 4 (S_ (Yt [] 3)))).
    { rewrite <-(Nat.add_comm b 4), <-lpow_add'. follow (crossA b (0>>L) (P 4 (1>>0inf))).
      exact (conv_end (El b (0>>L))). }
    fit (popY b 4 [] 3 (0>>L)). cbn [Yt]. fin.
  - inversion Hr as [|? ? Ha Hr']; subst. destruct a as [|a]; [lia|].
    evstep_to (CV (0>>[0;1;0] *> El (S a) (0>>L)) (Yt r N)).
    { destruct (Yt_pos r N Hr' ltac:(lia)) as (Y & -> & _). apply conv1. }
    follow (IH N ([0;1;0] *> El (S a) (0>>L)) Hr' HN).
    assert (exists K, El a (0>>L) = 0>>K) as [K HK] by (destruct a; eexists; reflexivity).
    evstep_to (PT (0>>K) (P 1 (S_ (Yt (r++[N]) (S (N-1+sum r)))))).
    { change ([0;0;1;0;0;0;0;1;0] *> El a (0>>L) {{D}}> [0;1;0;0;0] *> Yt (r++[N]) (N-1+sum r)
        -->* PT (0>>K) (P 1 (S_ (Yt (r++[N]) (S (N-1+sum r)))))).
      rewrite HK. apply (sep _ _ K), trip_Y. }
    rewrite <-HK. fit (popY a 1 (r++[N]) (S (N-1+sum r)) (0>>L)). fin.
Qed.

(* the last block on its way back *)
Lemma low_back n L : [1;0] *> El (S n) L {{B}}> [0;1;0;1] *> 0inf -->* PT L (P (2*n+3) (1>>0inf)).
Proof.
  evstep_to (PT (El n L) (P 0 (Yt [] 3))).
  { exact (low_end (El n L)). }
  fit (pops (Yt []) n (trip_Y []) 0 3 L). cbn [Yt]. fin.
Qed.
Lemma pop_end a L Y : PT ([1;1;1;0] *> L) (P (S a) Y) -->* PT L (S_ (P (S a) Y)).
Proof. change (P (S a) Y) with (P 1 (P a Y)). generalize (P a Y) as Z; intro Z. es' & L Z. Qed.
Lemma V_end a L Y : PT ([1;1] *> L) (P (S a) Y) -->* L {{B}}> [1;0;0] *> S_ (P (S a) Y).
Proof. change (P (S a) Y) with (P 1 (P a Y)). generalize (P a Y) as Z; intro Z. es' & L Z. Qed.
(* the blocks behind the first one, there and back *)
Lemma low_stack r : forall N L, pos r -> 1 <= N ->
  [1;0] *> L {{B}}> [0;1;0;1;0] *> Yt r N -->* PT L (S_ (Yt r (2*N+1+sum r))).
Proof.
  induction r as [|a r IH]; intros N L Hr HN; cbn [Yt]; rewrite ?sum_cons.
  - destruct N as [|n]; [lia|]. follow (low1_end (S n) L).
    follow (low_back n ([1;1;1;0] *> L)). follow (pop_end (2*n+2) L (1>>0inf)). change (sum []) with O. fin.
  - inversion Hr as [|? ? Ha Hr']; subst. destruct a as [|a]; [lia|].
    evstep_to ([1;0] *> El (S a) ([1;1;1;0] *> L) {{B}}> [0;1;0;1;0] *> Yt r N).
    { destruct (Yt_pos r N Hr' HN) as (Y & -> & _). apply low1. }
    follow (IH N (El (S a) ([1;1;1;0] *> L)) Hr' HN).
    fit (popY (S a) 0 r (2*N+1+sum r) ([1;1;1;0] *> L)). follow (pop_end a L (S_ (Yt r (S a+(2*N+1+sum r))))). fin.
Qed.
(* the long trip: a first block that is being used up comes back whole, and the last block doubles *)
Lemma trip_V r N : pos r -> 1 <= N -> Trip (V r N) (S_ (Yt r (2*N+1+sum r))).
Proof.
  intros Hr HN. split; [eexists; reflexivity|intro L]. unfold V.
  destruct r as [|a r]; cbn [Yt]; rewrite ?sum_cons.
  - destruct N as [|n]; [lia|]. follow (V2_end n L).
    follow (low_back n ([1;1] *> L)). follow (V_end (2*n+2) L (1>>0inf)). change (sum []) with O. fin.
  - inversion Hr as [|? ? Ha Hr']; subst. destruct a as [|a]; [lia|].
    evstep_to ([1;0] *> El (S a) ([1;1] *> L) {{B}}> [0;1;0;1;0] *> Yt r N).
    { destruct (Yt_pos r N Hr' HN) as (Y & -> & _). apply V2. }
    follow (low_stack r N (El (S a) ([1;1] *> L)) Hr' HN).
    fit (popY (S a) 0 r (2*N+1+sum r) ([1;1] *> L)). follow (V_end a L (S_ (Yt r (S a+(2*N+1+sum r))))). fin.
Qed.

(* a round starts here: level m, counter j, blocks r, last block N *)
Definition X m j r N := LT (Ml (Dl (v m) (rest m))) (P j (S_ (Yt r N))).

Lemma X_of_PT L W : PT ([0;0] *> Ml L) W -->* LT (Ml L) W.
Proof. es' & L W. Qed.
Lemma s11 e L Y : S11 (Dl 1 L) (P (S e) Y) -->* CV ([0;0] *> Ml L) (P (S e) Y).
Proof. es' e & L Y. Qed.
Lemma finish_ m e r N : pos r -> 4 <= N ->
  S11 (Dl (S (v m)) (rest m)) (P (S e) (S_ (Yt r N))) -->* X m (S e) (r++[N]) (N + e + sum r).
Proof.
  intros Hr HN. follow (s11 e (Dl (v m) (rest m)) (S_ (Yt r N))).
  follow (conv (S e::r) N (0>>Ml (Dl (v m) (rest m))) ltac:(constructor; [lia|exact Hr]) HN).
  follow (X_of_PT (Dl (v m) (rest m)) (Yt ((S e::r)++[N]) (N - 1 + sum (S e::r)))).
  unfold X. cbn [Yt List.app]; rewrite ?sum_cons. fin.
Qed.
Ltac fits H := let h := fresh "h" in pose proof H as h; cbn [Nat.add] in h; rewrite ?P_add in h; follow (progress_evstep _ _ _ h); clear h.
Ltac fit10 H := let h := fresh "h" in pose proof H as h; cbn [Nat.add] in h; rewrite ?P_add in h; follow11' h; clear h.
Lemma pos_app r N : pos r -> pos (r ++ [S N]).
Proof. intro H. apply Forall_app; split; [exact H|constructor; [lia|constructor]]. Qed.
Lemma sum_snoc r N : sum (r ++ [N]) = sum r + N.
Proof. rewrite list_sum_app, sum_cons. change (sum []) with O. lia. Qed.
Ltac slia := rewrite ?sum_snoc, ?sum_cons, ?sum_snoc in *; vlia.
Ltac done_ := unfold X; cbn [Yt List.app]; rewrite ?P_add; apply evstep_refl'; repeat (f_equal; try slia).

(* the counter is at least two above its level: one level up *)
Lemma up m e r N : pos r -> 3 <= N ->
  X m (v m + S (S e)) r N -->+ X (S m) (S e) (r++[S N]) (S N + e + sum r).
Proof.
  intros Hr HN. follow11' (up_pass m (S e) _ _ (trip_S _ _ (trip_Y r N))).
  apply finish_; [exact Hr|lia].
Qed.
Lemma split_D n k L : Dl (n+k) L = Dl n (Dl k L).
Proof. symmetry. apply lpow_add'. Qed.
(* a zigzag over the marker in front of the stack *)
Lemma T_zig n r N i L : pos r -> 1 <= N ->
  LT (Dl (S (S n)) L) (P i (T (S_ (Yt r N)))) -->* LT L (P (i+3+n) (S_ (Yt r (2*N+1+sum r+n)))).
Proof.
  intros Hr HN. fit (zig _ _ (Dl (S n) L) (trip_P i _ _ (trip_TS r N Hr HN))).
  fit (zig _ _ (Dl n L) (trip_P (1+(i+1)) _ _ (trip_V r N Hr HN))).
  fit (zigY n (1+(1+(i+1))) r (2*N+1+sum r) L). fin.
Qed.
(* at least two below its level: two levels down *)
Lemma down m j q r N : pos r -> 1 <= N -> v (S (S m)) = j + S (S q) ->
  X (S (S m)) j r N -->+ X m (v (S (S m)) + j + 2) r (2*N + sum r + q + 1).
Proof.
  intros Hr HN Hq. unfold X at 1. rewrite Hq at 1. rewrite split_D.
  fit10 (mark (Dl j (Dl (S (S q)) (rest (S (S m))))) (P j (S_ (Yt r N)))).
  replace (P j (S_ (Yt r N))) with (P (j+O) (S_ (Yt r N))) by (f_equal; f_equal; lia).
  fit (zigT j 1 0 (Dl (S (S q)) (rest (S (S m)))) (S_ (Yt r N))).
  fit (T_zig q r N (1+2*j) (rest (S (S m))) Hr HN). rewrite rest_SS. done_.
Qed.
(* one below: two levels down and one up *)
Lemma below m j e r N : pos r -> 2 <= N -> v (S (S m)) = S j -> 2 * v (S (S m)) + 1 = v m + S (S e) ->
  X (S (S m)) j r N -->+ X (S m) (S e) (r ++ [2*N+1+sum r]) (2*N + 1 + sum r + e + sum r).
Proof.
  intros Hr HN Hj He. unfold X at 1. rewrite Hj at 1. replace (S j) with (j+1) by lia. rewrite split_D.
  fit10 (mark (Dl j (Dl 1 (rest (S (S m))))) (P j (S_ (Yt r N)))).
  replace (P j (S_ (Yt r N))) with (P (j+O) (S_ (Yt r N))) by (f_equal; f_equal; lia).
  fit (zigT j 1 0 (Dl 1 (rest (S (S m)))) (S_ (Yt r N))).
  fit (zig _ _ (rest (S (S m))) (trip_P (1+2*j) _ _ (trip_TS r N Hr ltac:(lia)))).
  rewrite rest_SS. replace (S (1+2*j+1)) with (v m + S (S e)) by lia.
  fits (up_pass m (S e) _ _ (trip_V r N Hr ltac:(lia))).
  apply finish_; [exact Hr|lia].
Qed.
(* at its level: one level down, and the first block joins the counter *)
Lemma eat0 n L X' Z : Trip X' (1>>Z) ->
  S11 (Dl 1 L) (P (S n) (T ([0;1;0;0] *> X'))) -->* PT (El (S n) ([0;0] *> Ml L)) (P 1 (1>>Z)).
Proof.
  intros [_ H]. by_trip (H ([0;1;0;1;1;1;0] *> El (S n) ([0;0] *> Ml L))).
  - es' n & L X'.
  - generalize (El (S n) ([0;0] *> Ml L)) as K; intro K. es' & K Z.
Qed.
Lemma eat m a r N : pos r -> 1 <= a -> 1 <= N ->
  X (S m) (v (S m)) (a::r) N -->+ X m (v (S (S m)) + 1 + a) r (N + v (S (S m)) + 2).
Proof.
  intros Hr Ha HN. destruct a as [|a]; [lia|]. pose proof (v_le m). unfold X at 1. cbn [Yt].
  follow11' (mark (Dl (v (S m)) (rest (S m))) (P (v (S m)) (S_ (Yt (S a::r) N)))).
  replace (P (v (S m)) (S_ (Yt (S a::r) N))) with (P (v (S m)+O) (S_ (Yt (S a::r) N))) by (f_equal; f_equal; lia).
  fit (zigT (v (S m)) 1 0 (rest (S m)) (S_ (Yt (S a::r) N))).
  fit (pass m (1+2*v (S m)) (v (S (S m))) _ _ ltac:(vlia) ltac:(vlia) (trip_TS (S a::r) N ltac:(constructor; assumption) HN)).
  pose proof (trip_P a _ _ (trip_S _ _ (trip_Y r N))) as Ht. destruct (Ht) as [[Z HZ] _]. rewrite HZ in Ht.
  replace (v (S (S m)) + 1) with (S (v (S (S m)))) by lia.
  follow (eat0 (v (S (S m))) (Dl (v m) (rest m)) _ Z Ht). rewrite <-HZ.
  fit (popY (S (v (S (S m)))) (1+a) r (S N) ([0;0] *> Ml (Dl (v m) (rest m)))).
  follow (X_of_PT (Dl (v m) (rest m)) (P (1 + a + S (v (S (S m)))) (S_ (Yt r (S (v (S (S m))) + S N))))). done_.
Qed.

(* a used-up counter in front of a first block a *)
Lemma used0 r N m Z : v m <> 0%nat -> 3 <= N -> pos r -> Yt r (S N) = 1>>Z ->
  S11 (Dl (S (v m)) (rest m)) (S_ (Yt r (S N))) -->* LT (Dl (v m) (rest m)) (P 1 (S_ (T (Yt (r++[S N]) (N + sum r))))).
Proof.
  intros Hm HN Hr HZ. destruct (v m) as [|w]; [lia|].
  set (K := Dl (S w) (rest m)).
  evstep_to (CV (0>>[0;1;0;0;0;1;0;1;1;1;0;0;0] *> K) (Yt r (S N))).
  { rewrite HZ. change (Dl (S (S w)) (rest m)) with (Dl 1 (0>>Streams.tl K)). change K with (0>>Streams.tl K) at 2.
    generalize (Streams.tl K) as L; intro L. es' & L Z. }
  follow (conv r (S N) ([0;1;0;0;0;1;0;1;1;1;0;0;0] *> K) Hr ltac:(lia)).
  replace (S N - 1 + sum r) with (N + sum r) by lia.
  destruct (Yt_pos (r++[S N]) (N+sum r) (pos_app r N Hr) ltac:(lia)) as (Y & -> & _).
  generalize K as L; intro L. es' & L Y.
Qed.
Lemma v_pos m : v (S m) <> 0%nat.
Proof. induction m; [discriminate|vlia]. Qed.
Lemma used m a r N : pos r -> 1 <= a -> 3 <= N ->
  X m (v m + 1) (a::r) N -->+
  LT (Dl (v (S m)) (rest (S m))) (P 1 (S_ (T (P a (S_ (Yt (r++[S N]) (N + a + sum r))))))).
Proof.
  intros Hr Ha HN. assert (Hr' : pos (a::r)) by (constructor; assumption).
  follow11' (up_pass m O _ _ (trip_S _ _ (trip_Y (a::r) N))).
  destruct (Yt_pos (a::r) (S N) Hr' ltac:(lia)) as (Y & HY & _).
  follow (used0 (a::r) N (S m) _ (v_pos m) HN Hr' HY). cbn [Yt List.app]. rewrite sum_cons. done_.
Qed.

(* a small first block: one level down, the first block grows by one, and there is a new last block *)
Lemma bump m a q r N : pos r -> 1 <= a -> 3 <= N -> v (S (S m)) = a + S (S q) ->
  X (S m) (v (S m) + 1) (a::r) N -->+
  X m (v (S (S m)) + 1) (S a::r++[S N]) (3*N + 3*sum r + a + v (S (S m))).
Proof.
  intros Hr Ha HN Hq. pose proof (pos_app r N Hr) as Hr2.
  follow11' (used (S m) a r N Hr Ha HN). set (N2 := N + a + sum r). assert (HN2 : 1 <= N2) by lia.
  rewrite Hq at 1. rewrite split_D. set (L := rest (S (S m))).
  replace (P a (S_ (Yt (r++[S N]) N2))) with (P (a+O) (S_ (Yt (r++[S N]) N2))) by (f_equal; f_equal; lia).
  follow (zigST a 1 O O (Dl (S (S q)) L) (S_ (Yt (r++[S N]) N2))).
  fit (zig _ _ (Dl (S q) L) (trip_P (1+a) _ _ (trip_S _ _ (trip_P (O+a) _ _ (trip_TS (r++[S N]) N2 Hr2 HN2))))).
  fit (zig _ _ (Dl q L) (trip_P (1+(1+a)) _ _ (trip_S _ _ (trip_P (a+1) _ _ (trip_V (r++[S N]) N2 Hr2 HN2))))).
  fit (zigY q (1+(1+(1+a))) (a+1::r++[S N]) (2*N2+1+sum (r++[S N])) L).
  unfold L, N2. rewrite rest_SS. done_.
Qed.

(* zigzags over n1 words, the end of a block and n2 + 1 more words *)
Lemma zigs2 (Y:nat->side) n1 n2 i L : (forall k, Trip (Y k) (Y (S k))) ->
  LT (Dl n1 (Ew (Dl (S n2) L))) (P i (Y O)) -->* LT L (P (S n2) (S_ (P (i+n1) (Y (n1+n2+1))))).
Proof.
  intro H. fit (zigs Y n1 H i O (Ew (Dl (S n2) L))).
  fit (zigE _ _ (Dl n2 L) (trip_P (i+n1) _ _ (H (n1+O)))).
  fit (zigs (fun k => S_ (P (i+n1) (Y (S (n1+O)+k)))) n2 (fun k => trip_S _ _ (trip_P _ _ _ (eq_rect_r (fun x => Trip _ (Y x)) (H _) (Nat.add_succ_r _ _)))) 1 O L).
  done_.
Qed.
(* the right tape while the marker T moves through a block k, after n trips *)
Definition W k r N n := if n <=? k then P n (T (P (k-n) (S_ (Yt r N)))) else
  if n =? S k then P (S k) (V r N) else P (S k) (S_ (Yt r (2*N+1+sum r+(n-k-2)))).
Lemma trip_W k r N n : pos r -> 1 <= N -> Trip (W k r N n) (W k r N (S n)).
Proof.
  intros Hr HN. unfold W.
  destruct (Nat.leb_spec n k), (Nat.leb_spec (S n) k), (Nat.eqb_spec (S n) (S k)), (Nat.eqb_spec n (S k)); try lia.
  - replace (k-n) with (S (k-S n)) by lia. rewrite <-(Nat.add_1_r n), <-(P_add n 1). apply trip_P, trip_T.
  - replace (k-n) with O by lia. replace (S k) with (n+1) by lia. rewrite <-(P_add n 1). apply trip_P, trip_TS; assumption.
  - replace (S n-k-2) with O by lia. rewrite Nat.add_0_r. apply trip_P, trip_V; assumption.
  - replace (2*N+1+sum r+(S n-k-2)) with (S (2*N+1+sum r+(n-k-2))) by lia. apply trip_P, trip_S, trip_Y.
Qed.
(* the conversion of a block with the marker in it *)
Lemma convT Y Y' k L : Trip Y Y' ->
  CV (0>>[0;1;0] *> L) (P (S k) (T Y)) -->* S11 (Dl (S k) ([1;0] *> L)) Y'.
Proof.
  trip Z H. follow (crossA (S k) (0>>[0;1;0] *> L) (T Y)).
  change (El (S k) (0>>[0;1;0] *> L)) with ([0;0;0;1;0] *> El k (0>>[0;1;0] *> L)).
  by_trip (H ([0;1;0] *> El (S k) (0>>[0;1;0] *> L))).
  - change (El (S k) (0>>[0;1;0] *> L)) with ([0;0;0;1;0] *> El k (0>>[0;1;0] *> L)).
    generalize (El k (0>>[0;1;0] *> L)) as K; intro K. es' & K Y.
  - es' k & L Z.
Qed.
Lemma conv1' k L Y : (exists Z, Y = P 1 Z) -> CV (0>>L) (P (S k) (S_ Y)) -->* CV (0>>[0;1;0] *> El (S k) (0>>L)) Y.
Proof. intros [Z ->]. apply conv1. Qed.

Lemma rot n L : [1;0] *> El n ([0;0] *> L) = Ew (Dl n L).
Proof. induction n as [|n IH]; [reflexivity|]. change ([1;0;0;0;0] *> [1;0] *> El n ([0;0] *> L) = [1;0;0;0;0] *> Ew (Dl n L)). rewrite IH. reflexivity. Qed.

(* a pass over the levels up to m when the marker is c words deep in a block that goes on for k+1 more words *)
Lemma cut m c e k r N : pos r -> 3 <= N ->
  S11 (Dl (S (v m)) (rest m)) (P (S e) (S_ (P (S c) (T (P (S k) (S_ (Yt r N))))))) -->*
  LT (Dl c (Ew (Dl (S e) (Ml (Dl (v m) (rest m)))))) (P 1 (W (S k) (r++[S N]) (N + S k + sum r) O)).
Proof.
  intros Hr HN. set (R := Dl (v m) (rest m)).
  follow (s11 e R (S_ (P (S c) (T (P (S k) (S_ (Yt r N))))))).
  follow (conv1' e (0>>Ml R) (P (S c) (T (P (S k) (S_ (Yt r N))))) (ex_intro _ _ eq_refl)).
  follow (convT _ _ c (El (S e) ([0;0] *> Ml R)) (trip_P (S k) _ _ (trip_S _ _ (trip_Y r N)))).
  rewrite rot. change (Dl (S c) (Ew (Dl (S e) (Ml R)))) with (Dl 1 (Dl c (Ew (Dl (S e) (Ml R))))).
  follow (s11 k (Dl c (Ew (Dl (S e) (Ml R)))) (S_ (Yt r (S N)))).
  follow (conv (S k::r) (S N) (0>>Ml (Dl c (Ew (Dl (S e) (Ml R))))) ltac:(constructor; [lia|exact Hr]) ltac:(lia)).
  replace (S N - 1) with N by lia.
  follow (X_of_PT (Dl c (Ew (Dl (S e) (Ml R)))) (Yt ((S k::r)++[S N]) (N + sum (S k::r)))).
  follow (progress_evstep _ _ _ (mark (Dl c (Ew (Dl (S e) (Ml R)))) (Yt ((S k::r)++[S N]) (N + sum (S k::r))))).
  unfold W. cbn [Nat.leb]. done_.
Qed.

Notation r3 a r N := ((r ++ [S N]) ++ [S (N + a + sum r)]).
Definition N3 m a r N := N + a + sum r + (a - v (S m) - 1) + sum (r ++ [S N]).

(* a hard round cuts the first block a in two; W shows the right part after the zigzags up to level m *)
Lemma hard_trips m a r N : pos r -> 3 <= N -> v (S m) + 2 <= a ->
  X m (v m + 1) (a::r) N -->+ LT (Ml (Dl (v m) (rest m)))
    (P (v m + 2) (S_ (P (v (S m) + 1) (W (a - v (S m) - 1) (r3 a r N) (N3 m a r N) (v (S m) + v m + 2))))).
Proof.
  intros Hr HN Ha. pose proof (pos_app r N Hr) as Hr2. pose proof (v_le m).
  follow11' (used m a r N Hr ltac:(lia) HN). set (N2 := N + a + sum r).
  destruct (Nat.le_exists_sub _ _ Ha) as (k & Hk & _).
  replace (P a (S_ (Yt (r++[S N]) N2))) with (P (v (S m) + (k+2)) (S_ (Yt (r++[S N]) N2))) by (f_equal; f_equal; lia).
  fit (zigST (v (S m)) 1 O (k+2) (rest (S m)) (S_ (Yt (r++[S N]) N2))).
  replace (k+2) with (S (S k)) by lia.
  fit (pass m (1+v (S m)) (S (S (v m))) _ _ ltac:(lia) ltac:(vlia) (trip_S _ _ (trip_P (O+v (S m)) _ _ (trip_T (S k) (S_ (Yt (r++[S N]) N2)))))).
  replace (v (S m)+1) with (S (v (S m))) by lia.
  follow (cut m (v (S m)) (S (v m)) k (r++[S N]) N2 Hr2 ltac:(lia)).
  fit (zigs2 _ (v (S m)) (S (v m)) 1 (Ml (Dl (v m) (rest m))) (fun n => trip_W (S k) (r3 a r N) (N2 + S k + sum (r++[S N])) n (pos_app _ _ Hr2) ltac:(lia))).
  unfold N3. fold N2. replace (a - v (S m) - 1) with (S k) by lia. done_.
Qed.
Lemma W_end k r N n : k + 2 <= n -> W k r N n = P (S k) (S_ (Yt r (2*N+1+sum r+(n-k-2)))).
Proof. intro H. unfold W. destruct (Nat.leb_spec n k), (Nat.eqb_spec n (S k)); try lia; reflexivity. Qed.
Lemma W_in k r N n : n <= k -> W k r N n = P n (T (P (k-n) (S_ (Yt r N)))).
Proof. intro H. unfold W. destruct (Nat.leb_spec n k); [reflexivity|lia]. Qed.

(* a first block between v (m+1) + 2 and v (m+3) - 3 *)
Lemma mid m a r N : pos r -> 3 <= N -> v (S m) + 2 <= a -> a + 3 <= v (S (S (S m))) ->
  X m (v m + 1) (a::r) N -->+ X m (v m + 2) (S a::r3 a r N) (6*N + 6*sum r + 4*a + v m + 4).
Proof.
  intros Hr HN Ha Ha2. follow11' (hard_trips m a r N Hr HN Ha). rewrite W_end by vlia. unfold N3. done_.
Qed.

(* a first block b + 1 + z beyond the next level b = v (m+3) *)
Notation N4 m z a r N := (N3 m a r N + (z+1) + sum (r3 a r N)).
Lemma far m z a r N : pos r -> 3 <= N -> a = v (S (S (S m))) + 1 + z ->
  X m (v m + 1) (a::r) N -->+ LT (Ml (Dl (v (S m)) (rest (S m))))
    (P 1 (S_ (P (v (S (S (S m)))) (W (z+1) (r3 a r N ++ [S (N3 m a r N)]) (N4 m z a r N) (v (S (S (S m)))))))).
Proof.
  intros Hr HN Ha. pose proof (pos_app _ (N + a + sum r) (pos_app r N Hr)) as Hr3.
  follow11' (hard_trips m a r N Hr HN ltac:(vlia)). rewrite W_in by vlia. set (N' := N3 m a r N).
  assert (HN' : 3 <= N') by (unfold N', N3; lia).
  destruct (v (S (S (S m)))) as [|c] eqn:Hc; [vlia|].
  replace (a - v (S m) - 1 - (v (S m) + v m + 2)) with (S (z+1)) by vlia. rewrite ?P_add.
  replace (v (S m) + 1 + (v (S m) + v m + 2)) with c by vlia.
  fits (up_pass m 1 _ _ (trip_S _ _ (trip_P c _ _ (trip_T (z+1) (S_ (Yt (r3 a r N) N')))))).
  replace (c+1) with (S c) by lia. replace (z+1) with (S z) by lia.
  follow (cut (S m) c O z (r3 a r N) N' Hr3 HN').
  fit (zigs2 _ c O 1 (Ml (Dl (v (S m)) (rest (S m)))) (fun n => trip_W (S z) (r3 a r N ++ [S N']) (N' + S z + sum (r3 a r N)) n (pos_app _ _ Hr3) ltac:(lia))).
  done_.
Qed.
(* a first block between v (m+3) + 1 and 2 v (m+3) - 2 *)
Lemma upper m z a r N : pos r -> 3 <= N -> a = v (S (S (S m))) + 1 + z -> z + 3 <= v (S (S (S m))) ->
  X m (v m + 1) (a::r) N -->+ X (S m) 1 (S a::r3 a r N ++ [S (N3 m a r N)])
    (2*N4 m z a r N + 1 + sum (r3 a r N ++ [S (N3 m a r N)]) + (v (S (S (S m))) - z - 3)).
Proof.
  intros Hr HN Ha Hz. follow11' (far m z a r N Hr HN Ha). rewrite W_end by lia. done_.
Qed.

(* a trip that meets the marker in a block that is being used up halts *)
Lemma trip_halts k L Y : halts tm ([0;0;0] *> L {{A}}> T ([0;1;0;0] *> P (S k) (T (1>>Y)))).
Proof.
  eapply halts_evstep with (c' := [1;0;1;0;1;1] *> [0;1;0;1;1]^^(S k) *> [0;1;0;1;1;0;0] *> L {{F}}> 1>>Y).
  - apply halted_halts. reflexivity.
  - es' k & L Y.
Qed.
Lemma trips_halt i : forall k L Y, halts tm ([0;0;0] *> L {{A}}> P i (T ([0;1;0;0] *> P (S k) (T (1>>Y))))).
Proof.
  induction i as [|i IH]; intros; [apply trip_halts|].
  eapply halts_evstep; [apply (IH k ([0;1;0;1;1] *> L) Y)|].
  change (P (S i) ?X) with (P 1 (P i X)). generalize (P i (T ([0;1;0;0] *> P (S k) (T (1>>Y))))) as Z; intro Z. es' & L Z.
Qed.

(* a first block of at least 2 v (m+3), at a level of at least 1 *)
Lemma fatal m z r N : pos r -> 3 <= N ->
  halts tm (X (S m) (v (S m) + 1) (2 * v (S (S (S (S m)))) + z :: r) N).
Proof.
  intros Hr HN. set (b := v (S (S (S (S m))))). pose proof (v_pos m).
  assert (Hq : exists q, v (S (S m)) = S (S (S q))) by (exists (v (S (S m)) - 3); vlia).
  assert (Hb : 6 <= b) by (unfold b; vlia). destruct Hq as [q Hq].
  eapply halts_evstep; [|apply progress_evstep, (far (S m) (b - 1 + z) _ r N Hr HN); fold b; lia].
  fold b. rewrite W_in by lia. rewrite P_add.
  replace (b - 1 + z + 1 - b) with z by lia. replace (b + b) with (1 + S (2*b-2)) by lia. rewrite <-P_add.
  generalize (2*b-2) as c; intro c.
  match goal with |- context[P z (S_ ?Y)] => assert (HZ : exists Z, P z (S_ Y) = 1>>Z) by (destruct z; eexists; reflexivity) end.
  destruct HZ as [Z ->]. rewrite Hq. generalize (rest (S (S m))) as L; intro L.
  apply halts_evstep with (c' := LT (Dl 1 (Dl q L)) (P 5 (T ([0;1;0;0] *> P (S c) (T (1>>Z)))))).
  - eapply halts_evstep; [apply (trips_halt 5 c ([0;1;0;1;1;1;0;0;0] *> Dl q L) Z)|].
    generalize (P 5 (T ([0;1;0;0] *> P (S c) (T (1>>Z))))) as K; intro K. generalize (Dl q L) as M; intro M. es' & M K.
  - fits (mark (Dl (S (S (S q))) L) (P 1 (S_ (P 1 (P (S c) (T (1>>Z))))))).
    fit (zig _ _ (Dl (S (S q)) L) (trip_P 1 _ _ (trip_T O (S_ (P 1 (P (S c) (T (1>>Z)))))))).
    follow (zig _ _ (Dl (S q) L) (trip_P 3 _ _ (trip_TS1 (P (S c) (T (1>>Z)))))). fin.
Qed.

(* the round map on level, counter, blocks and last block *)
Notation "[[ m , j , r , N ]]" := (m%nat, j%nat, r%nat, N%nat).
Inductive Next : nat*nat*list nat*nat -> nat*nat*list nat*nat -> Prop :=
| n_up m e r N : Next [[m, v m + S (S e), r, N]] [[S m, S e, r++[S N], S N + e + sum r]]
| n_down m j q r N : v (S (S m)) = j + S (S q) -> Next [[S (S m), j, r, N]] [[m, v (S (S m)) + j + 2, r, 2*N + sum r + q + 1]]
| n_below m j e r N : v (S (S m)) = S j -> 2 * v (S (S m)) + 1 = v m + S (S e) ->
    Next [[S (S m), j, r, N]] [[S m, S e, r++[2*N+1+sum r], 2*N + 1 + sum r + e + sum r]]
| n_eat m a r N : Next [[S m, v (S m), a::r, N]] [[m, v (S (S m)) + 1 + a, r, N + v (S (S m)) + 2]]
| n_bump m a q r N : v (S (S m)) = a + S (S q) ->
    Next [[S m, v (S m) + 1, a::r, N]] [[m, v (S (S m)) + 1, S a::r++[S N], 3*N + 3*sum r + a + v (S (S m))]]
| n_mid m a r N : v (S m) + 2 <= a -> a + 3 <= v (S (S (S m))) ->
    Next [[m, v m + 1, a::r, N]] [[m, v m + 2, S a::r3 a r N, 6*N + 6*sum r + 4*a + v m + 4]]
| n_upper m z a r N : a = v (S (S (S m))) + 1 + z -> z + 3 <= v (S (S (S m))) ->
    Next [[m, v m + 1, a::r, N]] [[S m, 1, S a::r3 a r N ++ [S (N3 m a r N)],
      2*N4 m z a r N + 1 + sum (r3 a r N ++ [S (N3 m a r N)]) + (v (S (S (S m))) - z - 3)]].
Inductive Fatal : nat*nat*list nat*nat -> Prop :=
| fatal_ m z r N : Fatal [[S m, v (S m) + 1, 2 * v (S (S (S (S m)))) + z :: r, N]].

Definition cfg s := let '(m,j,r,N) := s in X m j r N.
Definition good (s:nat*nat*list nat*nat) := let '(m,j,r,N) := s in pos r /\ 3 <= N.
Ltac solve_pos := unfold pos in *; repeat match goal with
  | |- Forall _ [] => constructor | |- Forall _ (_::_) => constructor
  | |- Forall _ (_++_) => apply Forall_app; split | H : ?P |- ?P => exact H end; try lia.
Lemma next s t : good s -> Next s t -> good t /\ cfg s -->+ cfg t.
Proof.
  intros G H. destruct H; destruct G as [Hr HN]; try (inversion Hr; []); subst; unfold cfg;
  (split; [split; [solve_pos|lia]|]).
  - apply up; assumption.
  - apply down; [assumption|lia|assumption].
  - apply below; [assumption|lia|assumption|assumption].
  - apply eat; [assumption|assumption|lia].
  - eapply bump; eassumption.
  - apply mid; assumption.
  - apply upper; try assumption; reflexivity.
Qed.
(* rounds that lead to a fatal block show that the machine halts *)
Inductive Doomed : nat*nat*list nat*nat -> Prop :=
| d_fatal s : Fatal s -> Doomed s
| d_next s t : Next s t -> Doomed t -> Doomed s.
Theorem doomed s : good s -> Doomed s -> halts tm (cfg s).
Proof.
  intros G H. induction H as [s []|s t H _ IH].
  - destruct G as [Hr HN]. inversion Hr. apply fatal; assumption.
  - destruct (next s t G H) as [G' R]. eapply halts_evstep; [exact (IH G')|apply progress_evstep, R].
Qed.

(* the first round starts of the runs from blank tape in states A, C and D *)
Ltac enter q fuel := unfold X; with_strategy transparent [v rest] cbv [v rest Nat.add Yt lpow Str_app List.app];
  match goal with |- _ -->* ?x => change (cconfig_to_config ([],[],0%sym,q) -->* x) end;
  repeat rewrite Str_cons_def; repeat rewrite <-Str_app_assoc; repeat rewrite simpl_directed_head_r;
  repeat rewrite l_const0_app_nil; repeat rewrite config_to_cconfig;
  apply cconfig_evstep_dec_spec with (n:=N.to_nat fuel); vm_compute; reflexivity.
Ltac from_start q fuel := let H := fresh in intro H; refine (halts_evstep _ _ _ (doomed _ _ H) _); [split; [solve_pos|lia]|unfold cfg; enter q fuel].
Theorem haltA : Doomed [[0, 4, [4;4;12], 25]] -> halts tm (A;; 0inf {{0}} 0inf)%sym.
Proof. from_start A 60000%N. Qed.
Theorem haltC : Doomed [[0, 2, [4;4], 11]] -> halts tm (C;; 0inf {{0}} 0inf)%sym.
Proof. from_start C 15000%N. Qed.
Theorem haltD : Doomed [[0, 2, [1;3;6], 11]] -> halts tm (D;; 0inf {{0}} 0inf)%sym.
Proof. from_start D 15000%N. Qed.

(* the other two machines are the mirror image of this table, started in the states C and D *)
Ltac mirror ren H := let Hd := fresh in intro Hd; refine (perm_halts (flip tm) _ ren _ (0inf {{0}} 0inf)%sym _ (flip_halts _ _ (H Hd)));
  split; intros q s; destruct q, s; cbv; intros; try congruence; match goal with H : _ = _ |- _ => injection H as <- <- <-; reflexivity end.
Inductive Machine := M1 | M2 | M3.
Definition machine i := match i with M1 => tm
  | M2 => ltac:(let t := eval compute in (TM_from_str "1RB1LF_1RC1LD_1LB1LE_1LE0LD_0LA0RE_1RD---"%string) in exact t)
  | M3 => ltac:(let t := eval compute in (TM_from_str "1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RC---"%string) in exact t) end.
Definition first i := match i with
  M1 => [[0, 4, [4;4;12], 25]] | M2 => [[0, 2, [4;4], 11]] | M3 => [[0, 2, [1;3;6], 11]] end.
Theorem first_halts i : Doomed (first i) -> halts (machine i) c0.
Proof.
  destruct i; [exact haltA|..].
  - mirror (fun q => match q with A => D | B => E | C => A | D => B | E => C | F => F end) haltC.
  - mirror (fun q => match q with A => C | B => D | C => E | D => A | E => B | F => F end) haltD.
Qed.
Print Assumptions first_halts.
