(** What the elements of El.v do, proved for the machine 1RB1LE_0RC0RA_0RD1RF_1LD1LA_0LA0LE_0LB---.  Follows Rules, Counter and Words of the Lean proof. *)
From BusyCoq Require Import Individual62.
From Coq Require Import String NArith ZArith List Bool Lia. Import ListNotations.
From Halt1RB1LE Require Import El.
Set Default Goal Selector "1".
Definition tm := Eval compute in (TM_from_str "1RB1LE_0RC0RA_0RD1RF_1LD1LA_0LA0LE_0LB---"%string).
Notation tape := (Stream Sym). Notation hd := Streams.hd. Notation tl := Streams.tl.
Definition sy (b : bool) : Sym := if b then S1 else S0.
Fixpoint app (u : list bool) (R : tape) : tape := match u with [] => R | b :: u => Cons (sy b) (app u R) end.
Lemma app_app u v R : app (u ++ v) R = app u (app v R). Proof. induction u; cbn; congruence. Qed.
Fixpoint rep (n : nat) (w : list bool) (R : tape) : tape := match n with O => R | S n => app w (rep n w R) end.
Lemma rep_comm n w R : rep n w (app w R) = app w (rep n w R). Proof. induction n; cbn; congruence. Qed.
Lemma rep_add m n w R : rep (m + n) w R = rep m w (rep n w R). Proof. induction m; cbn; congruence. Qed.
Lemma app_copies n w l R : app (copies w n l) R = rep n w (app l R). Proof. induction n; cbn. reflexivity. rewrite app_app. congruence. Qed.
Lemma rep_rot n x y R : app [x] (rep n [y; x] R) = rep n [x; y] (app [x] R). Proof. induction n; cbn in *. reflexivity. rewrite <- IHn. reflexivity. Qed.
Notation t := true. Notation f := false.

Definition cfg : Type := Q * (tape * Sym * tape).
Definition Rch (c d : cfg) := c -[ tm ]->* d.
Lemma Rt a b c : Rch a b -> Rch b c -> Rch a c. Proof. apply evstep_trans. Qed.
Definition B' (L R : tape) : cfg := (B, (L, hd R, tl R)).
Ltac st := unfold Rch, B'; cbn; repeat (first [apply evstep_refl | eapply evstep_step; [prove_step | cbn]]).

Definition blk (a m : nat) (L : tape) := rep m [t] (rep a [f; t] (app [f; f] L)).
Definition Sb (j : nat) (M R : tape) := B' (blk j 1 M) R.
Definition enter (a m : nat) (L R : tape) : cfg := (A, (blk a m L, S1, R)).
Lemma blk1 j M : blk j 1 M = rep j [t; f] (app [t; f; f] M). Proof. unfold blk. exact (rep_rot j t f (app [f; f] M)). Qed.

Lemma read_10 j M R : Rch (Sb j M (app [t; f] R)) (Sb (S j) M R). Proof. unfold Sb. rewrite !blk1. st. Qed.
Lemma read_001 j M R : Rch (Sb j M (app [f; f; t] R)) (Sb (S j) M (app [t] R)). Proof. unfold Sb. rewrite !blk1. st. Qed.
Lemma read_010 L R : Rch (B' L (app [f; t; f] R)) (Sb 0 L R). Proof. st. Qed.
Lemma ones_E m L : forall X, Rch (E, (rep m [t] (app [f] L), S1, X)) (E, (L, S0, rep (S m) [f] X)).
Proof.
  induction m; intros X. st. eapply Rt with (b := (E, (rep m [t] (app [f] L), S1, app [f] X))). st.
  change (rep (S (S m)) [f] X) with (app [f] (rep (S m) [f] X)). rewrite <- rep_comm. apply IHm.
Qed.
Lemma ones_l m L R : Rch (A, (rep m [t] (app [f] L), S1, R)) (E, (L, S0, rep m [f] (app [t] R))).
Proof. destruct m; [st|]. eapply Rt. 2: apply ones_E. st. Qed.
Lemma shift_E n : forall L R, Rch (E, (rep n [t; f] L, S0, R)) (E, (L, S0, rep n [t; f] R)).
Proof. induction n; intros L R. st. cbn. eapply Rt. 2: { change (Cons S1 (Cons S0 (rep n [t; f] R))) with (app [t; f] (rep n [t; f] R)). rewrite <- rep_comm. apply IHn. } st. Qed.
Lemma shift_B n : forall L R, Rch (B' L (rep n [t; f] R)) (B' (rep n [t; f] L) R).
Proof. induction n; intros L R. st. cbn. eapply Rt. 2: { change (Cons S1 (Cons S0 (rep n [t; f] L))) with (app [t; f] (rep n [t; f] L)). rewrite <- rep_comm. apply IHn. } st. Qed.
Lemma enter_S a m L R : Rch (enter (S a) m L R) (Sb a (app [t] L) (rep m [f] (app [t] R))).
Proof.
  unfold enter, blk. cbn [rep]. change (app [f; t] (rep a [f; t] (app [f; f] L))) with (app [f] (app [t] (rep a [f; t] (app [f; f] L)))).
  eapply Rt. apply ones_l. generalize (rep m [f] (app [t] R)). intros X. rewrite rep_rot.
  change (app [t] (app [f; f] L)) with (app [t; f] (app [f] L)). rewrite rep_comm. change (app [t; f] (rep a [t; f] (app [f] L))) with (rep (S a) [t; f] (app [f] L)).
  eapply Rt. apply shift_E. unfold Sb. rewrite blk1. eapply Rt. 2: { apply shift_B. } st.
Qed.
Lemma enter_0 m L R : Rch (enter 0 m L R) (B' (app [t] L) (rep (S m) [f] (app [t] R))).
Proof. unfold enter, blk. cbn [rep]. eapply Rt. exact (ones_l m (app [f] L) R). st. Qed.
Lemma read_11 j M R : Rch (Sb j M (app [t; t] R)) (Sb j (app [t] M) (app [t] R)).
Proof.
  destruct j. st. eapply Rt. 2: apply read_10. eapply Rt. 2: exact (enter_S j 0 M (app [f; t] R)). st.
Qed.
Lemma push a M R : Rch (Sb (S (S a)) M (app [f; f; f] R)) (Sb 0 (blk a 3 (app [t] M)) (app [t] R)).
Proof.
  eapply Rt with (b := enter (S a) 1 M (app [f; t; t; t] R)). st. eapply Rt. apply enter_S.
  eapply Rt. apply (read_010 _ (app [t; t; t] R)). eapply Rt. apply (read_11 0 _ (app [t] R)). apply (read_11 0).
Qed.

(** ** Elements on a run of [m] ones *)
Definition place (e : en) (M R : tape) := match e with F a => Sb (N.to_nat a) M R | Op s => B' (rep (N.to_nat s) [t; f] M) R end.
Definition resume (y : nat) (L W : tape) := match y with S y => Sb y (app [t] L) W | O => B' (app [t] L) (app [f] W) end.
Lemma close y m L R : Rch (enter y m L R) (resume y L (rep m [f] (app [t] R))). Proof. destruct y. exact (enter_0 m L R). apply enter_S. Qed.
Definition Ctx (al : bool) (y : nat) (L : tape) := al = true -> y = O /\ L = const S0.
Definition Out (al : bool) (e : en) (m : nat) (R W : tape) := forall y L, Ctx al y L -> Rch (place e (blk y m L) R) (resume y L W).
(** The block below, read again. *)
Definition OutR (al : bool) (a : N) (m : nat) (V W : tape) := match a with N0 => Out al (Op 0) m (app [f] V) W | _ => Out al (F (N.pred a)) m V W end.
Lemma Out_weak al e m R W : Out false e m R W -> Out al e m R W. Proof. intros h y L _. apply h. discriminate. Qed.
Definition Go (e : en) (m : nat) (R : tape) (e' : en) (m' : nat) (R' : tape) := forall y L, Rch (place e (blk y m L) R) (place e' (blk y m' L) R').
Lemma Go_out al e m R e' m' R' W : Go e m R e' m' R' -> Out al e' m' R' W -> Out al e m R W.
Proof. intros g h y L c. eapply Rt. apply g. apply h. exact c. Qed.
Lemma Go_t e m R e' m' R' e2 m2 R2 : Go e m R e' m' R' -> Go e' m' R' e2 m2 R2 -> Go e m R e2 m2 R2. Proof. intros g h y L. eapply Rt. apply g. apply h. Qed.
Ltac pl := intros y L; cbn [place]; rewrite ?N2Nat.inj_succ.
Lemma F10 a m R : Go (F a) m (app [t; f] R) (F (N.succ a)) m R. Proof. pl. apply read_10. Qed.
Lemma F001 a m R : Go (F a) m (app [f; f; t] R) (F (N.succ a)) m (app [t] R). Proof. pl. apply read_001. Qed.
Lemma F11 a m R : Go (F a) m (app [t; t] R) (F a) (S m) (app [t] R). Proof. pl. apply read_11. Qed.
Lemma Q10 a m R : Go (Op a) m (app [t; f] R) (Op (N.succ a)) m R. Proof. pl. st. Qed.
Lemma Q001 a m R : Go (Op a) m (app [f; f; t] R) (Op (N.succ a)) m (app [t] R). Proof. pl. st. Qed.
Lemma Q010 m R : Go (Op 0) m (app [f; t; f] R) (F 0) m R. Proof. pl. st. Qed.
Lemma Q1000 m R : Go (Op 1) m (app [f; f; f] R) (Op 0) (S m) (app [t; t; t; t] R). Proof. pl. st. Qed.
Lemma NC y L : Ctx false y L. Proof. discriminate. Qed.
Lemma below_step al a m y L V W : Ctx al y L -> OutR al a (S m) V W -> Rch (resume (N.to_nat a) (blk y m L) V) (resume y L W).
Proof.
  intros c k. destruct a as [|p]. exact (k y L c). unfold OutR in k. specialize (k y L c). cbn [place] in k. rewrite N2Nat.inj_pred in k.
  destruct (N.to_nat (N.pos p)) eqn:e. lia. exact k.
Qed.
Lemma out_F010 al a m R V W : Out false (F 0) 1 R V -> OutR al a (S m) V W -> Out al (F a) m (app [f; t; f] R) W.
Proof.
  intros h k y L c. eapply Rt. 2: apply (below_step _ _ _ _ _ _ _ c k). eapply Rt. 2: apply (h _ _ (NC _ _)). apply read_010.
Qed.
Lemma out_push al a m R V W : Out false (F 0) 3 (app [t] R) V -> OutR al a (S (S m)) V W -> Out al (F (N.succ (N.succ a))) m (app [f; f; f] R) W.
Proof.
  intros h k y L c. cbn [place]. rewrite !N2Nat.inj_succ. eapply Rt. apply push. eapply Rt. apply (h _ _ (NC _ _)). exact (below_step al a (S m) y L V W c k).
Qed.
Lemma out_F1 al m R : Out al (F 1) m (app [f; f; f] R) (rep m [f] (app G R)).
Proof. intros y L _. eapply Rt. 2: exact (close y m L (app [f; t; f; t; f; t; t] R)). cbn [place]. change (N.to_nat 1) with 1%nat. st. Qed.
Lemma out_F0 al m R : Out al (F 0) (S m) (app [f; f; f] R) (rep m [f] (app [t; f; t; f; t; t; t] R)).
Proof. intros y L _. eapply Rt. 2: exact (close y m L (app [f; t; f; t; t; t] R)). st. Qed.
Lemma out_Q0 al m R : Out al (Op 0) (S (S m)) (app [f; f; f] R) (rep m [f] (app [t; t; t; t; t] R)).
Proof. intros y L _. eapply Rt. 2: exact (close y m L (app [t; t; t; t] R)). st. Qed.
Lemma cross s : forall y m L R, Rch (A, (tl (rep s [t; f] (blk y (S m) L)), S1, R)) (enter y m L (rep s [f; t] R)).
Proof.
  induction s; intros. st. cbn [rep]. rewrite <- (rep_comm s [f; t] R). eapply Rt. 2: apply IHs. destruct s; st.
Qed.
Lemma out_Q11 al s m R : Out al (Op s) (S m) (app [t; t] R) (rep m [f] (app [t] (rep (S (N.to_nat s)) [f; t] R))).
Proof.
  intros y L _. cbn [place rep]. rewrite <- (rep_comm _ [f; t] R). eapply Rt. 2: apply close. eapply Rt. 2: apply cross. destruct (N.to_nat s); st.
Qed.
Lemma blank : app [f] (const S0) = const S0. Proof. symmetry. apply const_unfold. Qed.
(** With nothing below, the fresh block [(0, 1)] on [0 0 0] stays. *)
Lemma alone R y L : Ctx true y L -> Rch (place (F 0) (blk y 0 L) (app [f; f; f] R)) (place (F 0) (blk y 0 L) (app [t; t; t; t] R)).
Proof.
  intros c. destruct (c eq_refl) as [-> ->]. assert (e : blk (N.to_nat 0) 1 (blk 0 0 (const S0)) = app [t] (const S0)).
  { change (app [t] (app [f] (app [f] (app [f] (app [f] (const S0))))) = app [t] (const S0)). rewrite !blank. reflexivity. }
  cbn [place]. unfold Sb. rewrite e. st.
Qed.
