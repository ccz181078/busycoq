(** * Word-run rules of 1RB1LF_1RC1LD_1LB1LE_1LE0LD_0LA0RE_1RD---

    W15 starts this machine in state A, W19 in state B and W46 (mirrored) in
    state D. The configurations and bounces follow the word-run reduction of
    google-deepmind/cryptids
    (BusyBeaver/BB6/Accelerations/WordRunReduction, Apache 2.0). *)

From BusyCoq Require Import Individual62 WordRunBase.
Require Import Lia List PeanoNat Wf_nat.
Require String.
Import (notations) Coq.Strings.String.
Import ListNotations.
Open Scope list.
Open Scope sym_scope.

Definition tm := Eval compute in (TM_from_str "1RB1LF_1RC1LD_1LB1LE_1LE0LD_0LA0RE_1RD---").

Notation "c -->* c'" := (c -[ tm ]->* c') (at level 40).

(** ** Words *)
Definition L00 : list Sym := [1;0].
Definition L10 : list Sym := [0;1;0].
Definition L20 : list Sym := [0;0;1;0].
Definition L01 : list Sym := [1;1;0].
Definition L30 : list Sym := [0;0;0;1;0].
Definition R2 : list Sym := [1;1;0].
Definition R3 : list Sym := [1;1;1;0].
Definition R10 : list Sym := [1;0].
Definition R11 : list Sym := [0;1;0].
Definition R12 : list Sym := [0;0;1;0].
Definition R13 : list Sym := [0;0;0;1;0].
Definition R14 : list Sym := [0;0;0;0;1;0].
Definition WQ : list Sym := [1;0;0;1;0].
Definition WP : list Sym := [1;1;0;1;0].

(** ** Configurations between bounces *)
(* On the right every word starts with 0; a right side [r] stands for the tape
   after that first 0, so each word is written rotated: the 0 at its end. *)
Definition sARB (l r : side) : Q * tape := (0 >> l) {{A}}> (0 >> 0 >> r).
Definition sEL1 (l r : side) : Q * tape := l <{{E}} (1 >> 0 >> r).
Definition sARA (l r : side) : Q * tape := l <{{A}} (0 >> 1 >> 0 >> r).
Definition sDL (k : nat) (l r : side) : Q * tape := l <{{D}} ([0]^^k *> 0 >> 1 >> 0 >> r).

Lemma chain c1 c2 c1' c3 : c1' -->* c2 -> c1 = c1' -> c2 -->* c3 -> c1 -->* c3.
Proof. intros H1 -> H2. eapply evstep_trans; eassumption. Qed.

Lemma finish_eq c c' : c = c' -> c -->* c'.
Proof. intros ->. apply evstep_refl. Qed.

Ltac words := cbv [sARB sEL1 sARA sDL L00 L10 L20 L01 L30 R2 R3 R10 R11 R12 R13 R14 WQ WP].

(* Each fixed turn is checked by evaluating the small-step interpreter. *)
Local Ltac run n :=
  apply evstep_c_spec; exists n;
  first [reflexivity | cbn; repeat rewrite <-const_unfold; reflexivity].

Lemma zshift k s : [0]^^k *> 0 >> s = 0 >> [0]^^k *> s.
Proof. induction k as [|k IH]; [reflexivity|]. cbn [lpow app Str_app]. now rewrite IH. Qed.

Ltac one_step :=
  words; eapply evstep_step; [prove_step|]; apply finish_eq; simpl_tape; rewrite ?zshift; reflexivity.

(** ** Single motifs *)
Lemma b_EL1_nil r : sEL1 (const 0) r -->* sARA (const 0) r.
Proof. run 1%nat. Qed.
Lemma b_EL1_00 l r : sEL1 (L00 *> l) r -->* sARB (0 >> l) r.
Proof. run 3. Qed.
Lemma b_EL1_0s l r : sEL1 (0 >> l) r -->* sARA l r.
Proof. run 1%nat. Qed.
Lemma b_ARA_nil r : sARA (const 0) r -->* sARB (L00 *> const 0) r.
Proof. run 6. Qed.
Lemma b_ARA_00 l r : sARA (L00 *> l) r -->* sDL 2 l r.
Proof. run 4. Qed.
Lemma b_ARA_20 l r : sARA (0 >> 0 >> L00 *> l) r -->* sARB (L00 *> L00 *> l) r.
Proof. run 6. Qed.
Lemma b_ARB_r2 l r : sARB l (R2 *> r) -->* sARB (L10 *> l) r.
Proof. run 7. Qed.
Lemma b_ARB_r3 l r : sARB l (R3 *> r) -->* sARB (L20 *> l) r.
Proof. run 8. Qed.
Lemma b_ARB_r11 l r : sARB l (R11 *> r) -->* sEL1 l (R3 *> r).
Proof. run 6. Qed.
Lemma b_ARB_r13 l r : sARB l (R13 *> r) -->* sEL1 l (R2 *> R11 *> r).
Proof. run 6. Qed.
Lemma b_DL_nil k r : sDL k (const 0) r -->* sEL1 (const 0) ([0]^^k *> 1 >> 0 >> r).
Proof. intros. one_step. Qed.
Lemma b_DL_00 k l r : sDL k (L00 *> l) r -->* sDL (S k) (0 >> l) r.
Proof. run 1%nat. Qed.
Lemma b_DL_0s k l r : sDL k (0 >> l) r -->* sEL1 l ([0]^^k *> 1 >> 0 >> r).
Proof. intros. one_step. Qed.

(** ** Basic sweeps *)
Lemma s_one_P l r : sARB l (WP *> r) -->* sARB (WQ *> l) r.
Proof. run 13. Qed.

Lemma shift_r (w : list Sym) n s : w^^n *> w *> s = w *> w^^n *> s.
Proof. rewrite <- !Str_app_assoc. now rewrite lpow_shift. Qed.

Lemma pow_S (w : list Sym) n s : w^^(S n) *> s = w *> w^^n *> s.
Proof. cbn [lpow]. apply Str_app_assoc. Qed.

Lemma pow_S' (w : list Sym) n s : w^^(S n) *> s = w^^n *> w *> s.
Proof. rewrite pow_S. symmetry. apply shift_r. Qed.

Lemma pow_add (w : list Sym) n m s : w^^(n+m) *> s = w^^n *> w^^m *> s.
Proof. rewrite lpow_add. apply Str_app_assoc. Qed.

Lemma sweep_P n : forall l r, sARB l (WP^^n *> r) -->* sARB (WQ^^n *> l) r.
Proof.
  induction n as [|n IH]; intros l r; [apply evstep_refl|].
  rewrite pow_S, (pow_S' WQ). eapply evstep_trans; [apply s_one_P|]. apply IH.
Qed.

Lemma s_one_Q l r : sEL1 (WQ *> l) (R14 *> r) -->* sEL1 l (R14 *> WP *> r).
Proof. run 37. Qed.

Lemma sweep_Q n : forall l r, sEL1 (WQ^^n *> l) (R14 *> r) -->* sEL1 l (R14 *> WP^^n *> r).
Proof.
  induction n as [|n IH]; intros l r; [apply evstep_refl|].
  rewrite pow_S, (pow_S' WP). eapply evstep_trans; [apply s_one_Q|]. apply IH.
Qed.

Lemma s_top_turn_34 l r : sARB (L20 *> l) (R13 *> r) -->* sEL1 l (R14 *> R3 *> r).
Proof. run 34. Qed.

Lemma s_Q_20 l r : sEL1 (L20 *> WQ *> l) (R14 *> r) -->* sEL1 l (R14 *> R3 *> WP *> r).
Proof. run 73. Qed.

Lemma s_10_one_Q l r : sEL1 (L10 *> WQ *> l) r -->* sEL1 (L10 *> l) (R13 *> r).
Proof. run 7. Qed.

Lemma s_10_one_20 l r : sEL1 (L10 *> L20 *> l) r -->* sEL1 (L10 *> l) (R12 *> r).
Proof. run 6. Qed.

Lemma sweep_10_Q n : forall l r, sEL1 (L10 *> WQ^^n *> l) r -->* sEL1 (L10 *> l) (R13^^n *> r).
Proof.
  induction n as [|n IH]; intros l r; [apply evstep_refl|].
  rewrite pow_S, (pow_S' R13). eapply evstep_trans; [apply s_10_one_Q|]. apply IH.
Qed.

(** ** Blocks of mids *)
Fixpoint enc (ms : list nat) (t : side) : side :=
  match ms with [] => t | m :: ms => WP^^m *> R3 *> enc ms t end.

Fixpoint revL (a : list nat) (l : side) : side :=
  match a with [] => l | x :: a => revL a (L20 *> WQ^^x *> l) end.

Fixpoint encS (a : list nat) (r : side) : side :=
  match a with [] => r | x :: a => R13^^x *> R12 *> encS a r end.

Fixpoint addLast (k : nat) (ms : list nat) : list nat :=
  match ms with
  | [] => []
  | m :: ms' => match ms' with [] => [m + k] | _ => m :: addLast k ms' end
  end.

(* every block but the last is non-empty *)
Fixpoint vmids (ms : list nat) : Prop :=
  match ms with
  | [] => True
  | m :: ms' => match ms' with [] => True | _ => 1 <= m /\ vmids ms' end
  end.

Lemma addLast_cons2 k m m2 ms : addLast k (m :: m2 :: ms) = m :: addLast k (m2 :: ms).
Proof. reflexivity. Qed.

Lemma addLast_snoc k ms x : addLast k (ms ++ [x]) = ms ++ [x + k].
Proof.
  induction ms as [|m ms IH]; [reflexivity|].
  cbn [app addLast]. rewrite IH. destruct (ms ++ [x]) eqn:E; [|reflexivity].
  destruct ms; discriminate.
Qed.

Lemma addLast_nil_iff k ms : addLast k ms = [] -> ms = [].
Proof. destruct ms as [|m [|m2 ms]]; cbn; congruence. Qed.

Lemma addLast_add a b ms : addLast b (addLast a ms) = addLast (a + b) ms.
Proof.
  destruct ms as [|x ms] using rev_ind; [reflexivity|].
  rewrite !addLast_snoc. f_equal. f_equal. lia.
Qed.

Lemma addLast_0 ms : addLast 0 ms = ms.
Proof.
  destruct ms as [|x ms] using rev_ind; [reflexivity|].
  rewrite addLast_snoc. f_equal. f_equal. lia.
Qed.

Lemma vmids_snoc ms x : pos ms -> vmids (ms ++ [x]).
Proof.
  induction ms as [|m ms IH]; intros H; [exact I|].
  inversion H; subst. cbn [app vmids]. destruct (ms ++ [x]) eqn:E; [exact I|].
  split; auto.
Qed.

Lemma vmids_addLast k ms : vmids ms -> vmids (addLast k ms).
Proof.
  induction ms as [|m ms IH]; [auto|].
  destruct ms as [|m2 ms]; [intros; exact I|].
  intros [Hm H]. rewrite addLast_cons2. specialize (IH H).
  cbn [vmids]. destruct (addLast k (m2 :: ms)) eqn:E; [exact I|]. split; auto.
Qed.

Lemma vmids_pos ms : pos ms -> vmids ms.
Proof.
  induction 1 as [|x l Hx Hl IH]; [exact I|].
  cbn [vmids]. destruct l; auto.
Qed.

Lemma enc_app a b t : enc (a ++ b) t = enc a (enc b t).
Proof. induction a as [|x a IH]; [reflexivity|]. cbn [enc app]. now rewrite IH. Qed.

Lemma revL_app a b l : revL (a ++ b) l = revL b (revL a l).
Proof. revert l. induction a as [|x a IH]; intros l; [reflexivity|]. cbn [revL app]. apply IH. Qed.

Lemma encS_app a b r : encS (a ++ b) r = encS a (encS b r).
Proof. induction a as [|x a IH]; [reflexivity|]. cbn [encS app]. now rewrite IH. Qed.

Lemma sweep_enc ms : forall l r, sARB l (enc ms r) -->* sARB (revL ms l) r.
Proof.
  induction ms as [|m ms IH]; intros l r; [apply evstep_refl|].
  cbn [enc revL]. eapply evstep_trans; [apply sweep_P|].
  eapply evstep_trans; [apply b_ARB_r3|]. apply IH.
Qed.

(** ** The universal bounce *)
Definition coreA (a : nat) (ms : list nat) := match ms with [] => a | _ => a - 1 end.
Definition coreM (ms : list nat) := match ms with [] => [] | _ => addLast 1 ms end.

(* normalise words: peel the successors and sums out of the exponents *)
Ltac pw := repeat (rewrite pow_add || rewrite pow_S).
Ltac go H := eapply chain; [eapply H | reflexivity |].

Lemma bounce_core ms : vmids ms -> forall a, 1 <= a -> forall l t,
  sARB l (WP^^a *> R3 *> enc ms (R13 *> t)) -->*
  sEL1 l (R14 *> WP^^(coreA a ms) *> R3 *> enc (coreM ms) t).
Proof.
  induction ms as [|m ms IH]; intros V a Ha l t.
  - cbn [enc coreA coreM].
    go sweep_P. go b_ARB_r3. go s_top_turn_34.
    go sweep_Q. apply evstep_refl.
  - destruct ms as [|m2 ms].
    + destruct a as [|a]; [lia|].
      cbn [enc coreA coreM addLast]. rewrite Nat.sub_succ, Nat.sub_0_r.
      go sweep_P. go b_ARB_r3. go sweep_P. go b_ARB_r3. go s_top_turn_34.
      go sweep_Q. rewrite (pow_S WQ a). go s_Q_20.
      go sweep_Q. apply finish_eq. rewrite Nat.add_1_r, (pow_S WP m). reflexivity.
    + destruct V as [Hm V]. destruct a as [|a]; [lia|].
      destruct m as [|m]; [lia|].
      change (coreA (S a) (S m :: m2 :: ms)) with (S a - 1). rewrite Nat.sub_succ, Nat.sub_0_r.
      change (coreM (S m :: m2 :: ms)) with (S m :: addLast 1 (m2 :: ms)).
      change (enc (S m :: m2 :: ms) (R13 *> t))
        with (WP^^(S m) *> R3 *> enc (m2 :: ms) (R13 *> t)).
      go sweep_P. go b_ARB_r3.
      eapply chain; [eapply (IH V (S m)); lia | reflexivity |].
      change (coreA (S m) (m2 :: ms)) with (S m - 1). rewrite Nat.sub_succ, Nat.sub_0_r.
      change (coreM (m2 :: ms)) with (addLast 1 (m2 :: ms)).
      rewrite (pow_S WQ a). go s_Q_20. go sweep_Q.
      apply finish_eq. cbn [enc]. rewrite (pow_S WP m). reflexivity.
Qed.

(** ** Longer fixed turns *)
Notation "0inf" := (const s0).

Lemma hub_entry r : sEL1 0inf (R12 *> r) -->* sARB 0inf (WP *> r).
Proof. run 16. Qed.
Lemma hub_exit r : sEL1 0inf (R14 *> r) -->* sEL1 0inf (R12 *> WP *> r).
Proof. run 35. Qed.
Lemma subhub_reflect l r : sEL1 (L01 *> WQ *> l) (R14 *> r) -->* sARB (L01 *> l) (WP *> WP *> r).
Proof. run 47. Qed.
Lemma r13_entry l r : sARB (WQ *> l) (R13 *> r) -->* sEL1 (L10 *> l) (R12 *> R3 *> r).
Proof. run 28. Qed.
Lemma r13_exit l r : sEL1 (L10 *> L01 *> l) r -->* sEL1 l (R14 *> r).
Proof. run 8. Qed.
Lemma el1_01_20 l r : sEL1 (L01 *> L20 *> l) (R14 *> r) -->* sARB (L00 *> l) (WP *> WP *> r).
Proof. run 47. Qed.
Lemma el1_20_nil r : sEL1 (L20 *> 0inf) (R14 *> r) -->* sEL1 0inf (R12 *> R3 *> WP *> r).
Proof. run 71. Qed.
Lemma wrap_core l r : sARB l (R3 *> R12 *> r) -->* sARB (L01 *> l) (WP *> r).
Proof. run 21. Qed.
Lemma eat_base_1 r :
  sARA 0inf (R12 *> R13 *> R12 *> r) -->* sARB (L01 *> L00 *> L10 *> L20 *> 0inf) (WP *> r).
Proof. run 134. Qed.
Lemma eat_base_2 r :
  sARA 0inf (R12 *> R13 *> R13 *> r) -->* sEL1 0inf (R12 *> R3 *> WP *> WP *> R3 *> r).
Proof. run 263. Qed.
Lemma r12_r3_r12_turn l r :
  sARB (WQ *> l) (R12 *> R3 *> R12 *> r) -->* sARB (L01 *> WQ *> L20 *> l) (WP *> r).
Proof. run 43. Qed.
Lemma r12_r3_r13_turn l r :
  sARB (WQ *> WQ *> l) (R12 *> R3 *> R13 *> r) -->* sEL1 l (R14 *> R3 *> WP *> WP *> R3 *> r).
Proof. run 174. Qed.
Lemma x1_entry l r :
  sARB (L01 *> WQ *> l) (WP *> R12 *> R3 *> R13 *> r) -->*
  sARB (L01 *> l) (WP *> R3 *> WP *> WP *> R3 *> r).
Proof. run 197. Qed.
Lemma ara_nil_exit r : sEL1 (L10 *> L00 *> 0inf) r -->* sEL1 0inf (R12 *> R3 *> r).
Proof. run 42. Qed.
Lemma r3_r12_r13_turn l r :
  sARB (WQ *> l) (R3 *> R12 *> R13 *> r) -->* sEL1 l (R14 *> WP *> R12 *> R3 *> r).
Proof. run 107. Qed.
Lemma halt_turn_core l r :
  sARB (WQ *> l) (R12 *> R3 *> R12 *> R3 *> R13 *> R13 *> R13 *> r) -->*
  sEL1 (L00 *> l) (R14 *> WP *> WP *> WP *> WP *> WP *> R3 *> r).
Proof. run 713. Qed.
Lemma r2_nil_entry l : sARB (WQ *> l) (R2 *> 0inf) -->* sEL1 (L10 *> l) (R13 *> R2 *> 0inf).
Proof. run 20. Qed.
Lemma r3_r2_bounce l :
  sARB (L01 *> l) (WP *> R3 *> R2 *> 0inf) -->* sEL1 l (R14 *> R13 *> R12 *> R2 *> 0inf).
Proof. run 55. Qed.
Lemma r2_r12_flush l r : sARB l (R2 *> R12 *> r) -->* sEL1 (L10 *> l) (WP *> r).
Proof. run 13. Qed.
Lemma r2_r11_flush l r : sARB l (R2 *> R11 *> r) -->* sEL1 (L10 *> l) (R3 *> r).
Proof. run 13. Qed.
Lemma el1_10_00_Q l r : sEL1 (L10 *> L00 *> WQ *> l) r -->* sEL1 l (R14 *> R3 *> r).
Proof. run 44. Qed.
Lemma el1_00_r14 l r : sEL1 (L00 *> l) (R14 *> r) -->* sARA l (R2 *> R12 *> r).
Proof. run 10. Qed.
Lemma ara_one_Q l r : sARA (WQ *> l) r -->* sARA l (WP *> r).
Proof. run 15. Qed.
Lemma ara_20_exit l r : sEL1 (L10 *> L00 *> L00 *> l) r -->* sARA l (R2 *> R11 *> r).
Proof. run 17. Qed.

Lemma turn_Z_enter l r : sARB (L20 *> l) (R12 *> r) -->* sARB (L01 *> l) (WP *> r).
Proof. run 13. Qed.

(** ** Quadratic hubs *)
Lemma hub_one a ms : vmids ms -> forall t,
  sEL1 0inf (R12 *> WP^^a *> R3 *> enc ms (R13 *> t)) -->*
  sEL1 0inf (R12 *> WP^^(a + (match ms with [] => 2 | _ => 1 end)) *> R3 *> enc (coreM ms) t).
Proof.
  intros V t. go hub_entry. rewrite <- (pow_S WP a).
  eapply chain; [eapply (bounce_core ms V (S a)); lia | reflexivity |].
  destruct ms as [|m ms].
  - cbn [coreA coreM]. go hub_exit. apply finish_eq.
    replace (a + 2) with (S (S a)) by lia. rewrite (pow_S WP (S a)). reflexivity.
  - cbn [coreA]. rewrite Nat.sub_succ, Nat.sub_0_r. go hub_exit. apply finish_eq.
    rewrite Nat.add_1_r, (pow_S WP a). reflexivity.
Qed.

Definition bA (c a : nat) (ms : list nat) := match ms with [] => a + 2 * c | _ => a + c end.
Definition bM (c : nat) (ms : list nat) := match ms with [] => [] | _ => addLast c ms end.

Lemma hub_multi c : forall a ms, vmids ms -> forall t,
  sEL1 0inf (R12 *> WP^^a *> R3 *> enc ms (R13^^c *> t)) -->*
  sEL1 0inf (R12 *> WP^^(bA c a ms) *> R3 *> enc (bM c ms) t).
Proof.
  induction c as [|c IH]; intros a ms V t.
  - apply finish_eq. unfold bA, bM. destruct ms; rewrite ?addLast_0, ?Nat.mul_0_r, ?Nat.add_0_r; reflexivity.
  - rewrite (pow_S R13 c).
    eapply chain; [eapply (hub_one a ms V (R13^^c *> t)) | reflexivity |].
    destruct ms as [|m ms].
    + cbn [coreM]. eapply chain; [eapply (IH (a + 2) [] I t) | reflexivity |].
      apply finish_eq. unfold bA, bM.
      replace (a + 2 + 2 * c) with (a + 2 * S c) by lia. reflexivity.
    + change (coreM (m :: ms)) with (addLast 1 (m :: ms)).
      eapply chain; [eapply (IH (a + 1) (addLast 1 (m :: ms)) (vmids_addLast 1 _ V) t) | reflexivity |].
      apply finish_eq. unfold bA, bM.
      assert (E : addLast 1 (m :: ms) <> []) by (intro X; apply addLast_nil_iff in X; discriminate).
      destruct (addLast 1 (m :: ms)) as [|y ys] eqn:EE; [congruence|].
      rewrite <- EE, addLast_add.
      replace (a + 1 + c) with (a + S c) by lia. reflexivity.
Qed.

Lemma subhub_one a ms : 1 <= a -> vmids ms -> forall l t,
  sARB (L01 *> WQ *> l) (WP^^a *> R3 *> enc ms (R13 *> t)) -->*
  sARB (L01 *> l) (WP^^(a + (match ms with [] => 2 | _ => 1 end)) *> R3 *> enc (coreM ms) t).
Proof.
  intros Ha V l t.
  eapply chain; [eapply (bounce_core ms V a Ha) | reflexivity |].
  destruct ms as [|m ms].
  - cbn [coreA coreM]. go subhub_reflect. apply finish_eq.
    replace (a + 2) with (S (S a)) by lia. rewrite (pow_S WP (S a)), (pow_S WP a). reflexivity.
  - cbn [coreA]. destruct a as [|a]; [lia|]. rewrite Nat.sub_succ, Nat.sub_0_r.
    go subhub_reflect. apply finish_eq.
    replace (S a + 1) with (S (S a)) by lia. rewrite (pow_S WP (S a)), (pow_S WP a). reflexivity.
Qed.

Lemma subhub_multi k : forall a ms, 1 <= a -> vmids ms -> forall u c l t,
  sARB (L01 *> WQ^^(k+u) *> l) (WP^^a *> R3 *> enc ms (R13^^(k+c) *> t)) -->*
  sARB (L01 *> WQ^^u *> l) (WP^^(bA k a ms) *> R3 *> enc (bM k ms) (R13^^c *> t)).
Proof.
  induction k as [|k IH]; intros a ms Ha V u c l t.
  - apply finish_eq. unfold bA, bM. destruct ms; rewrite ?addLast_0, ?Nat.mul_0_r, ?Nat.add_0_r; reflexivity.
  - change (S k + u) with (S (k + u)). change (S k + c) with (S (k + c)).
    rewrite (pow_S WQ (k+u)), (pow_S R13 (k+c)).
    eapply chain; [eapply (subhub_one a ms Ha V) | reflexivity |].
    destruct ms as [|m ms].
    + cbn [coreM]. eapply chain; [eapply (IH (a + 2) [] ltac:(lia) I u c l t) | reflexivity |].
      apply finish_eq. unfold bA, bM.
      replace (a + 2 + 2 * k) with (a + 2 * S k) by lia. reflexivity.
    + change (coreM (m :: ms)) with (addLast 1 (m :: ms)).
      eapply chain; [eapply (IH (a + 1) (addLast 1 (m :: ms)) ltac:(lia) (vmids_addLast 1 _ V) u c l t) | reflexivity |].
      apply finish_eq. unfold bA, bM.
      assert (E : addLast 1 (m :: ms) <> []) by (intro X; apply addLast_nil_iff in X; discriminate).
      destruct (addLast 1 (m :: ms)) as [|y ys] eqn:EE; [congruence|].
      rewrite <- EE, addLast_add.
      replace (a + 1 + k) with (a + S k) by lia. reflexivity.
Qed.

(** ** Layer tails *)
Lemma bf_lt n : bf n < bf (S n).
Proof. induction n; [cbn; lia|]. rewrite bf_SS. lia. Qed.

Lemma bf_ge3 n : 2 <= n -> 3 <= bf n.
Proof.
  induction 1; [cbn; lia|]. pose proof (bf_lt m). lia.
Qed.

Lemma bf_pos1 n : 1 <= n -> 1 <= bf n.
Proof. induction 1; [cbn; lia|]. pose proof (bf_lt m). lia. Qed.

Fixpoint baseT (n : nat) : side :=
  match n with
  | O => R12 *> R2 *> 0inf
  | S m => R13^^(bf n) *> R12 *> R3 *>
           match m with O => R2 *> 0inf | S j => baseT j end
  end.

Definition baseTm1 (n : nat) : side :=
  match n with O => R2 *> 0inf | S j => baseT j end.

Lemma baseT_S n : baseT (S n) = R13^^(bf (S n)) *> R12 *> R3 *> baseTm1 n.
Proof. destruct n; reflexivity. Qed.

Lemma baseT_succ_cons n : R13^^(bf (S n) + 1) *> R12 *> R3 *> baseTm1 n = R13 *> baseT (S n).
Proof. rewrite Nat.add_1_r, pow_S, <- baseT_S. reflexivity. Qed.

(** ** Draining the left side *)
Lemma sara_sweep_Q m : forall l r, sARA (WQ^^m *> l) r -->* sARA l (WP^^m *> r).
Proof.
  induction m as [|m IH]; intros l r; [apply evstep_refl|].
  rewrite pow_S, (pow_S' WP). eapply evstep_trans; [apply ara_one_Q|]. apply IH.
Qed.

Fixpoint drainT (a : list nat) (r : side) : side :=
  match a with [] => r | x :: a => R3 *> R13^^x *> drainT a r end.

Fixpoint drainH (a : list nat) (c : nat) (r : side) : side :=
  match a with [] => R13^^c *> r | b :: rest => R13^^b *> R3 *> drainH rest c r end.

Lemma drainH_to_T xs c r : R3 *> drainH xs c r = drainT (xs ++ [c]) r.
Proof.
  induction xs as [|b xs IH]; [reflexivity|]. cbn [drainH drainT app]. now rewrite IH.
Qed.

Lemma ara_20_r12 m l r :
  sARA (L20 *> l) (WP^^m *> R2 *> R12 *> r) -->* sARA l (R2 *> R11 *> R13^^m *> WP *> r).
Proof.
  change (sARA (L20 *> l) (WP^^m *> R2 *> R12 *> r))
    with (sARA (0 >> 0 >> L00 *> l) (WP^^m *> R2 *> R12 *> r)).
  go b_ARA_20. go sweep_P. go r2_r12_flush. go sweep_10_Q. go ara_20_exit. apply evstep_refl.
Qed.

Lemma ara_20_r11 m l r :
  sARA (L20 *> l) (WP^^m *> R2 *> R11 *> r) -->* sARA l (R2 *> R11 *> R13^^m *> R3 *> r).
Proof.
  change (sARA (L20 *> l) (WP^^m *> R2 *> R11 *> r))
    with (sARA (0 >> 0 >> L00 *> l) (WP^^m *> R2 *> R11 *> r)).
  go b_ARA_20. go sweep_P. go r2_r11_flush. go sweep_10_Q. go ara_20_exit. apply evstep_refl.
Qed.

Lemma ara_nil_r11 m r :
  sARA 0inf (WP^^m *> R2 *> R11 *> r) -->* sEL1 0inf (R12 *> R3 *> R13^^m *> R3 *> r).
Proof. go b_ARA_nil. go sweep_P. go r2_r11_flush. go sweep_10_Q. go ara_nil_exit. apply evstep_refl. Qed.

Lemma ara_nil_r12 m r :
  sARA 0inf (WP^^m *> R2 *> R12 *> r) -->* sEL1 0inf (R12 *> R3 *> R13^^m *> WP *> r).
Proof. go b_ARA_nil. go sweep_P. go r2_r12_flush. go sweep_10_Q. go ara_nil_exit. apply evstep_refl. Qed.

Lemma sara_drain as_ : forall a c l r,
  sARA (revL (a :: as_) l) (WP^^c *> R2 *> R12 *> r) -->*
  sARA l (WP^^a *> R2 *> R11 *> drainH as_ c (WP *> r)).
Proof.
  induction as_ as [|b rest IH]; intros a c l r.
  - cbn [revL drainH]. go ara_20_r12. go sara_sweep_Q. apply evstep_refl.
  - change (revL (a :: b :: rest) l) with (revL (b :: rest) (L20 *> WQ^^a *> l)).
    eapply chain; [eapply (IH b c (L20 *> WQ^^a *> l) r) | reflexivity |].
    go ara_20_r11. go sara_sweep_Q. apply evstep_refl.
Qed.

Lemma drain_to_hub ms c r :
  sEL1 (L00 *> WQ^^c *> revL ms 0inf) (R14 *> r) -->*
  sEL1 0inf (R12 *> drainT (ms ++ [c]) (WP *> r)).
Proof.
  go el1_00_r14. go sara_sweep_Q.
  destruct ms as [|a as_].
  - cbn [revL app drainT]. go ara_nil_r12. apply evstep_refl.
  - eapply chain; [eapply (sara_drain as_ a c 0inf r) | reflexivity |].
    go ara_nil_r11. apply finish_eq.
    change ((a :: as_) ++ [c]) with (a :: (as_ ++ [c])). cbn [drainT].
    rewrite <- drainH_to_T. reflexivity.
Qed.

Lemma hub_drain_aux as_ : pos as_ -> forall p ms, pos ms -> forall t,
  sEL1 0inf (R12 *> WP^^p *> R3 *> enc ms (drainT as_ t)) -->*
  sEL1 0inf (R12 *> WP^^(p + list_sum as_) *> R3 *> enc (ms ++ as_) t).
Proof.
  induction 1 as [|a as_ Ha Has IH]; intros p ms Hms t.
  - apply finish_eq. cbn [list_sum fold_right drainT]. rewrite Nat.add_0_r, app_nil_r. reflexivity.
  - cbn [drainT].
    assert (E : enc ms (R3 *> R13^^a *> drainT as_ t) = enc (ms ++ [O]) (R13^^a *> drainT as_ t)).
    { rewrite enc_app. reflexivity. }
    rewrite E.
    eapply chain; [eapply (hub_multi a p (ms ++ [O]) (vmids_snoc _ _ Hms)) | reflexivity |].
    assert (EA : bA a p (ms ++ [O]) = p + a) by (unfold bA; destruct ms; reflexivity).
    assert (EM : bM a (ms ++ [O]) = ms ++ [a]).
    { unfold bM. destruct (ms ++ [O]) eqn:X; [destruct ms; discriminate|]. rewrite <- X, addLast_snoc. reflexivity. }
    rewrite EA, EM.
    eapply chain; [eapply (IH (p + a) (ms ++ [a])); apply pos_app; [assumption | repeat constructor; assumption] | reflexivity |].
    apply finish_eq. rewrite <- app_assoc. cbn [app list_sum fold_right]. rewrite Nat.add_assoc. reflexivity.
Qed.

Lemma hub_drain H as_ t : pos as_ ->
  sEL1 0inf (R12 *> drainT (H :: as_) t) -->* sEL1 0inf (R12 *> WP^^(2 * H + list_sum as_) *> R3 *> enc as_ t).
Proof.
  intros Has. cbn [drainT].
  eapply chain; [eapply (hub_multi H 0 [] I (drainT as_ t)) | reflexivity |].
  cbn [bA bM enc]. rewrite Nat.add_0_l.
  apply (hub_drain_aux as_ Has (2 * H) [] (Forall_nil _) t).
Qed.

(** ** Bounces on the right of a marker 01 *)
Lemma bounce01 c l r :
  sARB (L01 *> l) (WP^^(c+1) *> R13 *> r) -->* sEL1 l (R14 *> R13^^c *> R12 *> R3 *> r).
Proof.
  go sweep_P. rewrite (Nat.add_1_r c), (pow_S WQ c). go r13_entry. go sweep_10_Q. go r13_exit.
  apply evstep_refl.
Qed.

Lemma unwind m d c l r :
  sARB (L01 *> WQ^^m *> L01 *> WQ^^(d+1) *> l) (WP^^(c+1) *> R13 *> r) -->*
  sARB (L01 *> WQ^^d *> l) (WP^^(m+2) *> R13^^c *> R12 *> R3 *> r).
Proof.
  go bounce01. go sweep_Q. rewrite (Nat.add_1_r d), (pow_S WQ d). go subhub_reflect.
  apply finish_eq. replace (m + 2) with (S (S m)) by lia. rewrite (pow_S WP (S m)), (pow_S WP m).
  reflexivity.
Qed.

Lemma revL_step ms : pos ms -> forall a c l r,
  sEL1 (WQ^^c *> revL ms (L20 *> WQ^^(a+1) *> l)) (R14 *> r) -->*
  sEL1 (WQ^^a *> l) (R14 *> R3 *> enc ms (WP^^(c+1) *> r)).
Proof.
  induction 1 as [|m ms Hm Hms IH]; intros a c l r.
  - cbn [revL enc]. go sweep_Q. rewrite (Nat.add_1_r a), (pow_S WQ a). go s_Q_20.
    apply finish_eq. rewrite (Nat.add_1_r c), (pow_S WP c). reflexivity.
  - destruct m as [|m]; [lia|]. cbn [revL enc].
    replace (S m) with (m + 1) at 1 by lia.
    eapply chain; [eapply (IH m c (L20 *> WQ^^(a+1) *> l) r) | reflexivity |].
    go sweep_Q. rewrite (Nat.add_1_r a), (pow_S WQ a). go s_Q_20.
    apply finish_eq. rewrite (pow_S WP m). reflexivity.
Qed.

Lemma chain_H ms : pos ms -> forall H c r,
  sEL1 (WQ^^c *> revL ms (L20 *> WQ^^H *> 0inf)) (R14 *> r) -->*
  sEL1 0inf (R12 *> WP^^H *> R3 *> enc ms (WP^^(c+1) *> r)).
Proof.
  intros Hms [|h] c r.
  - destruct Hms as [|m ms Hm Hms].
    + cbn [revL enc lpow Str_app]. go sweep_Q. go el1_20_nil.
      apply finish_eq. rewrite (Nat.add_1_r c), (pow_S WP c). reflexivity.
    + destruct m as [|m]; [lia|]. cbn [revL enc].
      replace (WQ^^0 *> 0inf) with (0inf) by reflexivity.
      replace (S m) with (m + 1) at 1 by lia.
      eapply chain; [eapply (revL_step ms Hms m c (L20 *> 0inf) r) | |].
      { replace (L20 *> 0inf) with (L20 *> WQ^^0 *> 0inf) by reflexivity.
        reflexivity. }
      go sweep_Q. go el1_20_nil. apply finish_eq. rewrite (pow_S WP m). reflexivity.
  - rewrite <- (Nat.add_1_r h).
    eapply chain; [eapply (revL_step ms Hms h c 0inf r) | reflexivity |].
    go sweep_Q. go hub_exit. apply finish_eq. rewrite (Nat.add_1_r h), (pow_S WP h). reflexivity.
Qed.

Lemma chain_arb ms : pos ms -> forall H c r,
  sEL1 (WQ^^c *> revL ms (L20 *> WQ^^H *> 0inf)) (R14 *> r) -->*
  sARB 0inf (WP^^(H+1) *> R3 *> enc ms (WP^^(c+1) *> r)).
Proof.
  intros Hms H c r. eapply chain; [eapply (chain_H ms Hms H c r) | reflexivity |].
  go hub_entry. apply finish_eq. rewrite (Nat.add_1_r H), (pow_S WP H). reflexivity.
Qed.

Lemma wrap c l r : sARB l (WP^^c *> R3 *> R12 *> r) -->* sARB (L01 *> WQ^^c *> l) (WP *> r).
Proof. go sweep_P. apply wrap_core. Qed.

Lemma climb : forall k a d l,
  sARB (L01 *> WQ^^(bf k + 1 + d) *> l) (WP^^(a+1) *> R3 *> baseT k) -->*
  sARB (L01 *> WQ^^d *> l) (WP^^(a + bf (S k) + 2) *> R13 *> baseTm1 k).
Proof.
  induction k as [k IHk] using lt_wf_ind. intros a d l.
  destruct k as [|[|k]].
  - change (baseT 0) with (R12 *> R2 *> 0inf). change (baseTm1 0) with (R2 *> 0inf).
    change (bf 0 + 1 + d)%nat with (S d). change (bf 1) with (S O).
    go wrap. change (WP *> R2 *> 0inf) with (WP^^1 *> R2 *> 0inf). go sweep_P.
    change (WQ^^1 *> L01 *> WQ^^(a+1) *> L01 *> WQ^^S d *> l)
      with (WQ *> L01 *> WQ^^(a+1) *> L01 *> WQ^^S d *> l).
    go r2_nil_entry. go r13_exit. go sweep_Q. rewrite (pow_S WQ d). go subhub_reflect.
    apply finish_eq. replace (a + 1 + 2) with (S (S (a + 1))) by lia.
    rewrite (pow_S WP (S (a+1))), (pow_S WP (a+1)). reflexivity.
  - change (baseT 1) with (R13^^1 *> R12 *> R3 *> R2 *> 0inf).
    change (baseTm1 1) with (baseT 0). change (baseT 0) with (R12 *> R2 *> 0inf).
    change (bf 1) with (S O). change (bf 2) with (S (S (S O))).
    replace (S O + 1 + d)%nat with (S O + (d + 1))%nat by lia.
    change (R13^^1 *> R12 *> R3 *> R2 *> 0inf) with (R13^^(S O + O) *> R12 *> R3 *> R2 *> 0inf).
    eapply chain;
      [eapply (subhub_multi 1 (a+1) [] ltac:(lia) I (d+1) 0 l (R12 *> R3 *> R2 *> 0inf))
      | reflexivity |].
    cbn [bA bM enc]. change (R13^^0 *> R12 *> R3 *> R2 *> 0inf) with (R12 *> R3 *> R2 *> 0inf).
    go wrap. change (WP *> R3 *> R2 *> 0inf) with (WP *> R3 *> R2 *> 0inf).
    go r3_r2_bounce. go sweep_Q. rewrite (Nat.add_1_r d), (pow_S WQ d). go subhub_reflect.
    apply finish_eq. replace (a + 3 + 2) with (S (S (a + 1 + 2 * 1))) by lia.
    rewrite (pow_S WP (S (a+1+2*1))), (pow_S WP (a+1+2*1)). reflexivity.
  - change (baseT (S (S k))) with (R13^^(bf (S (S k))) *> R12 *> R3 *> baseT k).
    change (baseTm1 (S (S k))) with (baseT (S k)).
    pose proof (bf_SS k) as F2. pose proof (bf_SS (S k)) as F3.
    pose proof (bf_lt k) as M0.
    set (F := bf (S (S k))) in *.
    replace (F + 1 + d) with (F + (d+1)) by lia.
    replace (R13^^F) with (R13^^(F+0)) by (f_equal; lia).
    eapply chain;
      [eapply (subhub_multi F (a+1) [] ltac:(lia) I (d+1) 0 l (R12 *> R3 *> baseT k))
      | reflexivity |].
    cbn [bA bM enc].
    change (R13^^0 *> R12 *> R3 *> baseT k) with (R12 *> R3 *> baseT k).
    go wrap. change (WP *> R3 *> baseT k) with (WP^^(0+1) *> R3 *> baseT k).
    replace (a + 1 + 2 * F) with (bf k + 1 + (a + 2 * F - bf k)) by lia.
    eapply chain; [eapply (IHk k ltac:(lia)) | reflexivity |].
    replace (0 + bf (S k) + 2) with (bf (S k) + 1 + 1) by lia.
    eapply chain; [eapply unwind | reflexivity |].
    apply finish_eq. replace (a + 2 * F - bf k + 2) with (a + bf (S (S (S k))) + 2) by lia.
    rewrite baseT_succ_cons. reflexivity.
Qed.

(** ** Eating the stream on the right *)
Lemma flush ms : forall c l r,
  sEL1 (L10 *> WQ^^c *> revL ms l) r -->* sEL1 (L10 *> l) (encS ms (R13^^c *> r)).
Proof.
  induction ms as [|m ms IH]; intros c l r; [apply sweep_10_Q|].
  cbn [revL encS]. eapply chain; [eapply (IH c (L20 *> WQ^^m *> l) r) | reflexivity |].
  go s_10_one_20. go sweep_10_Q. apply evstep_refl.
Qed.

Lemma eat_base a r : 1 <= a ->
  sARA 0inf (R12 *> R13^^a *> R12 *> r) -->*
  sARB (L01 *> WQ^^a *> L20 *> WQ^^(a-1) *> 0inf) (WP *> r).
Proof.
  intros Ha. destruct a as [|[|a]]; [lia| |].
  - change (R13^^1 *> R12 *> r) with (R13 *> R12 *> r). apply eat_base_1.
  - rewrite (pow_S R13 (S a)), (pow_S R13 a). go eat_base_2.
    change (R12 *> R3 *> WP *> WP *> R3 *> R13^^a *> R12 *> r)
      with (R12 *> WP^^0 *> R3 *> enc [2] (R13^^a *> R12 *> r)).
    eapply chain; [eapply (hub_multi a 0 [2] I (R12 *> r)) | reflexivity |].
    cbn [bA bM]. change (addLast a [2]) with [2 + a]. cbn [enc].
    rewrite Nat.add_0_l. go hub_entry. rewrite <- (pow_S WP a). go sweep_P. go b_ARB_r3. go wrap.
    apply finish_eq.
    replace (S (S a) - 1) with (S a) by lia.
    replace (2 + a) with (S (S a)) by lia. reflexivity.
Qed.

Lemma eat_step a c H ms r : 1 <= a -> 1 <= c -> pos ms ->
  sARB (L01 *> WQ^^c *> revL ms (L20 *> WQ^^H *> 0inf)) (WP *> R13^^a *> R12 *> r) -->*
  sARB (L01 *> WQ^^a *> L20 *> WQ^^c *> revL ms (L20 *> WQ^^(H+a) *> 0inf)) (WP *> r).
Proof.
  intros Ha Hc Hms. destruct a as [|a]; [lia|].
  rewrite (pow_S R13 a).
  change (WP *> R13 *> R13^^a *> R12 *> r) with (WP^^(0+1) *> R13 *> R13^^a *> R12 *> r).
  go bounce01. change (R13^^0 *> R12 *> R3 *> R13^^a *> R12 *> r) with (R12 *> R3 *> R13^^a *> R12 *> r).
  eapply chain; [eapply (chain_H ms Hms) | reflexivity |].
  go hub_entry. rewrite <- (pow_S WP H). go sweep_P. go b_ARB_r3. go sweep_enc. go sweep_P.
  destruct a as [|a].
  - change (R13^^0 *> R12 *> r) with (R12 *> r). rewrite (Nat.add_1_r c), (pow_S WQ c).
    go r12_r3_r12_turn. apply finish_eq. rewrite (Nat.add_1_r H). reflexivity.
  - destruct c as [|c]; [lia|]. rewrite (pow_S R13 a).
    replace (S c + 1) with (S (S c)) by lia. rewrite (pow_S WQ (S c)), (pow_S WQ c).
    go r12_r3_r13_turn.
    replace (L20 *> WQ^^S H *> 0inf) with (L20 *> WQ^^(H+1) *> 0inf) by (rewrite Nat.add_1_r; reflexivity).
    eapply chain; [eapply (chain_H ms Hms (H+1) c) | reflexivity |].
    assert (E : enc ms (WP^^(c+1) *> R3 *> WP *> WP *> R3 *> R13^^a *> R12 *> r)
                = enc (ms ++ [c+1] ++ [2]) (R13^^a *> R12 *> r)).
    { rewrite !enc_app. reflexivity. }
    rewrite E.
    assert (V : vmids (ms ++ [c+1] ++ [2])).
    { apply vmids_pos. apply pos_app; [assumption|]. repeat constructor; lia. }
    eapply chain; [eapply (hub_multi a (H+1) _ V) | reflexivity |].
    assert (EA : bA a (H+1) (ms ++ [c+1] ++ [2]) = H+1+a) by (unfold bA; destruct ms; reflexivity).
    assert (EM : bM a (ms ++ [c+1] ++ [2]) = (ms ++ [c+1]) ++ [2+a]).
    { unfold bM. rewrite app_assoc. destruct ((ms ++ [c+1]) ++ [2]) eqn:X;
        [destruct ms; discriminate|]. rewrite <- X, addLast_snoc. reflexivity. }
    rewrite EA, EM.
    go hub_entry. rewrite <- (pow_S WP (H+1+a)). go sweep_P. go b_ARB_r3. go sweep_enc.
    rewrite revL_app. cbn [revL]. go turn_Z_enter. apply finish_eq.
    replace (2 + a) with (S (S a)) by lia.
    replace (S (H + 1 + a)) with (H + S (S a)) by lia.
    replace (c + 1) with (S c) by lia. rewrite (revL_app ms). reflexivity.
Qed.

Lemma eat_list vs v : forall c H ms r, pos vs -> 1 <= v -> 1 <= c -> pos ms ->
  sARB (L01 *> WQ^^c *> revL ms (L20 *> WQ^^H *> 0inf)) (WP *> encS (vs ++ [v]) r) -->*
  sARB (L01 *> WQ^^v *> revL (ms ++ c :: vs) (L20 *> WQ^^(H + list_sum vs + v) *> 0inf)) (WP *> r).
Proof.
  induction vs as [|w vs IH]; intros c H ms r Pvs Hv Hc Hms.
  - cbn [app encS list_sum fold_right]. eapply chain; [eapply (eat_step v c H ms r Hv Hc Hms) | reflexivity |].
    apply finish_eq. rewrite revL_app. cbn [revL]. rewrite Nat.add_0_r. reflexivity.
  - inversion Pvs as [|? ? Hw Pvs']; subst. cbn [app encS].
    eapply chain; [eapply (eat_step w c H ms (encS (vs ++ [v]) r) Hw Hc Hms) | reflexivity |].
    assert (Hms' : pos (ms ++ [c])) by (apply pos_app; [assumption | repeat constructor; assumption]).
    replace (L20 *> WQ^^c *> revL ms (L20 *> WQ^^(H+w) *> 0inf))
      with (revL (ms ++ [c]) (L20 *> WQ^^(H+w) *> 0inf)) by (rewrite revL_app; reflexivity).
    eapply chain; [eapply (IH w (H+w) (ms ++ [c]) r Pvs' Hv Hw Hms') | reflexivity |].
    apply finish_eq. rewrite <- app_assoc. cbn [app]. unfold list_sum. cbn [fold_right].
    repeat (f_equal; try lia).
Qed.

Lemma eat A_ v r : pos A_ -> 1 <= v ->
  sARA 0inf (R12 *> encS (A_ ++ [v]) r) -->*
  sARB (L01 *> WQ^^v *> revL A_ (L20 *> WQ^^(list_sum A_ + v - 1) *> 0inf)) (WP *> r).
Proof.
  intros PA Hv. destruct PA as [|a0 As Ha0 PAs].
  - cbn [app encS list_sum fold_right revL]. rewrite Nat.add_0_l. apply eat_base. assumption.
  - cbn [app encS]. eapply chain; [eapply (eat_base a0 (encS (As ++ [v]) r) Ha0) | reflexivity |].
    change (L20 *> WQ^^(a0-1) *> 0inf) with (revL [] (L20 *> WQ^^(a0-1) *> 0inf)) at 1.
    eapply chain;
      [apply (eat_list As v a0 (a0-1) [] r PAs Hv Ha0 (Forall_nil _)) | reflexivity |].
    apply finish_eq. cbn [app]. unfold list_sum. cbn [fold_right].
    repeat (f_equal; try lia).
Qed.

(** ** The common form at the start of a bounce *)
(* A: the blocks, newest first; x: the last block *)
Definition st (A_ : list nat) (x : nat) (t : side) : Q * tape :=
  sARB 0inf (enc A_ (WP^^x *> R13 *> t)).

Lemma enter A_ x t : 1 <= x ->
  st A_ x t -->* sARA 0inf (R12 *> encS (A_ ++ [x-1]) (R3 *> t)).
Proof.
  intros Hx. destruct x as [|x]; [lia|]. rewrite Nat.sub_succ, Nat.sub_0_r. unfold st.
  go sweep_enc. go sweep_P. go b_ARB_r13. go b_EL1_00.
  match goal with |- _ -->* ?T =>
    change (sARB (L20 *> WQ^^x *> revL A_ 0inf) (R2 *> R11 *> t) -->* T) end.
  go b_ARB_r2. go b_ARB_r11.
  change (L10 *> L20 *> WQ^^x *> revL A_ 0inf) with (L10 *> WQ^^0 *> L20 *> WQ^^x *> revL A_ 0inf).
  replace (L20 *> WQ^^x *> revL A_ 0inf) with (revL (A_ ++ [x]) 0inf)
    by (rewrite revL_app; reflexivity).
  eapply chain; [eapply flush | reflexivity |].
  change (L10 *> 0inf) with (0 >> L00 *> 0inf).
  go b_EL1_0s. go b_ARA_00. go b_DL_nil. go b_EL1_nil. apply evstep_refl.
Qed.

Ltac ent :=
  match goal with |- st ?A ?x ?t -->* _ => eapply chain; [eapply (enter A x t); lia | reflexivity |] end.

Ltac eatt A v :=
  match goal with |- sARA _ (R12 *> encS _ ?r) -->* _ =>
    eapply chain; [eapply (eat A v r); [assumption|lia] | reflexivity |] end.

(** ** Hubs used by the bounces *)
Lemma finish_climb k d p c ms : pos ms -> bf k + 1 <= c + d ->
  sEL1 0inf (R12 *> WP^^p *> R3 *> enc ms (WP^^c *> R3 *> R13^^d *> R12 *> R3 *> baseT k)) -->*
  sARB 0inf (WP^^(p+d+2) *> R3 *> enc ms (WP^^(c+d-bf k) *> R13 *> baseT (S k))).
Proof.
  intros Hms Hc.
  assert (E : enc ms (WP^^c *> R3 *> R13^^d *> R12 *> R3 *> baseT k)
              = enc (ms ++ [c]) (R13^^d *> R12 *> R3 *> baseT k)) by (rewrite enc_app; reflexivity).
  rewrite E.
  eapply chain; [eapply (hub_multi d p (ms ++ [c]) (vmids_snoc _ _ Hms)) | reflexivity |].
  assert (EA : bA d p (ms ++ [c]) = p + d) by (unfold bA; destruct ms; reflexivity).
  assert (EM : bM d (ms ++ [c]) = ms ++ [c + d]).
  { unfold bM. destruct (ms ++ [c]) eqn:X; [destruct ms; discriminate|]. rewrite <- X, addLast_snoc. reflexivity. }
  rewrite EA, EM, enc_app. cbn [enc].
  go hub_entry. rewrite <- (pow_S WP (p+d)). go sweep_P. go b_ARB_r3. go sweep_enc. go wrap.
  change (WP *> R3 *> baseT k) with (WP^^(0+1) *> R3 *> baseT k).
  replace (c + d) with (bf k + 1 + (c + d - bf k - 1)) at 1 by lia.
  eapply chain; [eapply (climb k) | reflexivity |].
  replace (0 + bf (S k) + 2) with (bf (S k) + 1 + 1) by lia.
  eapply chain; [eapply bounce01 | reflexivity |].
  rewrite baseT_succ_cons.
  eapply chain; [eapply (chain_arb ms Hms) | reflexivity |].
  apply finish_eq. replace (S (p + d) + 1) with (p + d + 2) by lia.
  replace (c + d - bf k - 1 + 1) with (c + d - bf k) by lia. reflexivity.
Qed.

Lemma step_00 a ms t l : 1 <= a -> pos ms ->
  sARB (L01 *> L20 *> l) (WP^^a *> R3 *> enc ms (R13 *> t)) -->*
  sARB (L00 *> l) (WP^^(a + (match ms with [] => 2 | _ => 1 end)) *> R3 *> enc (coreM ms) t).
Proof.
  intros Ha Hms. eapply chain; [eapply (bounce_core ms (vmids_pos _ Hms) a Ha) | reflexivity |].
  destruct ms as [|m ms].
  - cbn [coreA coreM]. go el1_01_20. apply finish_eq.
    replace (a + 2) with (S (S a)) by lia. rewrite (pow_S WP (S a)), (pow_S WP a). reflexivity.
  - cbn [coreA]. destruct a as [|a]; [lia|]. rewrite Nat.sub_succ, Nat.sub_0_r.
    go el1_01_20. apply finish_eq.
    replace (S a + 1) with (S (S a)) by lia. rewrite (pow_S WP (S a)), (pow_S WP a). reflexivity.
Qed.

Lemma drain_00 a ms msL c t : 1 <= a -> pos ms ->
  sARB (L00 *> WQ^^c *> revL msL 0inf) (WP^^a *> R3 *> enc ms (R13 *> t)) -->*
  sEL1 0inf (R12 *> drainT (msL ++ [c]) (WP^^(coreA a ms + 1) *> R3 *> enc (coreM ms) t)).
Proof.
  intros Ha Hms. eapply chain; [eapply (bounce_core ms (vmids_pos _ Hms) a Ha) | reflexivity |].
  eapply chain; [eapply drain_to_hub | reflexivity |].
  apply finish_eq. rewrite (Nat.add_1_r (coreA a ms)), (pow_S WP). reflexivity.
Qed.

Lemma r12_step1 a l r :
  sARB l (WP^^a *> R3 *> R12 *> R13 *> r) -->* sEL1 l (R14 *> WP^^a *> R12 *> R3 *> r).
Proof.
  go wrap. change (WP *> R13 *> r) with (WP^^(0+1) *> R13 *> r). go bounce01. go sweep_Q.
  apply evstep_refl.
Qed.

Lemma r12_step2 m l r :
  sARB l (WP^^(m+2) *> R12 *> R3 *> R13 *> r) -->* sEL1 l (R14 *> WP^^m *> R3 *> WP *> WP *> R3 *> r).
Proof.
  go sweep_P. replace (m+2) with (S (S m)) by lia. rewrite (pow_S WQ (S m)), (pow_S WQ m).
  go r12_r3_r13_turn. go sweep_Q. apply evstep_refl.
Qed.

Lemma chain13 ms m l r :
  sARB (L01 *> l) (enc ms (WP^^(m+1) *> R13 *> r)) -->*
  sEL1 l (R14 *> encS ms (R13^^m *> R12 *> R3 *> r)).
Proof.
  go sweep_enc. go sweep_P. rewrite (Nat.add_1_r m), (pow_S WQ m). go r13_entry. go flush.
  go r13_exit. apply evstep_refl.
Qed.

Lemma turn_Z c m l r :
  sEL1 (L01 *> L20 *> WQ^^(c+1) *> l) (R14 *> WP^^m *> R13 *> r) -->*
  sEL1 (WQ^^c *> l) (R14 *> R3 *> R13^^(m+1) *> R12 *> R3 *> r).
Proof.
  go el1_01_20.
  replace (WP *> WP *> WP^^m *> R13 *> r) with (WP^^(S (S m)) *> R13 *> r)
    by (rewrite (pow_S WP (S m)), (pow_S WP m); reflexivity).
  go sweep_P. rewrite (pow_S WQ (S m)). go r13_entry. go sweep_10_Q.
  rewrite (Nat.add_1_r c), (pow_S WQ c). go el1_10_00_Q. apply finish_eq.
  rewrite (Nat.add_1_r m). reflexivity.
Qed.

Lemma finish_Z H aL p1 A_pre r : pos A_pre ->
  sEL1 (L01 *> L20 *> WQ^^(aL+1) *> revL A_pre (L20 *> WQ^^H *> 0inf)) (R14 *> WP^^p1 *> R13 *> r) -->*
  sARB 0inf (WP^^(H+p1+2) *> R3 *> enc (A_pre ++ [aL+p1+2]) (R12 *> R3 *> r)).
Proof.
  intros HA. go turn_Z. eapply chain; [eapply (chain_H A_pre HA) | reflexivity |].
  assert (E : enc A_pre (WP^^(aL+1) *> R3 *> R13^^(p1+1) *> R12 *> R3 *> r)
              = enc (A_pre ++ [aL+1]) (R13^^(p1+1) *> R12 *> R3 *> r)) by (rewrite enc_app; reflexivity).
  rewrite E.
  eapply chain; [eapply (hub_multi (p1+1) H _ (vmids_snoc _ (aL+1) HA)) | reflexivity |].
  assert (EA : bA (p1+1) H (A_pre ++ [aL+1]) = H + (p1+1)) by (unfold bA; destruct A_pre; reflexivity).
  assert (EM : bM (p1+1) (A_pre ++ [aL+1]) = A_pre ++ [aL+p1+2]).
  { unfold bM. destruct (A_pre ++ [aL+1]) eqn:X; [destruct A_pre; discriminate|].
    rewrite <- X, addLast_snoc. f_equal. f_equal. lia. }
  rewrite EA, EM. go hub_entry. rewrite <- (pow_S WP (H + (p1+1))).
  apply finish_eq. replace (S (H + (p1 + 1))) with (H+p1+2) by lia. reflexivity.
Qed.

(** ** The bounces of the word system *)
(* [st (newest :: ... :: oldest) x (baseT h)] is layer h *)

Lemma revL_split_head H A_ :
  exists msL cL, revL A_ (L20 *> WQ^^H *> 0inf) = L20 *> WQ^^cL *> revL msL 0inf
                 /\ msL ++ [cL] = H :: A_.
Proof.
  destruct A_ as [|aLast A' _] using rev_ind.
  - exists (@nil nat), H. split; reflexivity.
  - exists (H :: A'), aLast. split.
    + rewrite revL_app. reflexivity.
    + reflexivity.
Qed.

Lemma b_up h A_ x : pos A_ -> bf h + 2 <= x ->
  st A_ x (baseT h) -->* st ((list_sum A_ + x - 1) :: A_) (x - bf h - 1) (baseT (S h)).
Proof.
  intros PA Hx.
  ent.
  eatt A_ (x-1).
  change (WP *> R3 *> baseT h) with (WP^^(0+1) *> R3 *> baseT h).
  replace (x-1) with (bf h + 1 + (x - bf h - 2)) at 1 by lia.
  eapply chain; [eapply (climb h) | reflexivity |].
  replace (0 + bf (S h) + 2) with (bf (S h) + 1 + 1) by lia.
  eapply chain; [eapply bounce01 | reflexivity |].
  rewrite baseT_succ_cons.
  eapply chain; [eapply (chain_arb A_ PA) | reflexivity |].
  apply finish_eq. unfold st. cbn [enc].
  replace (list_sum A_ + (x - 1) - 1 + 1) with (list_sum A_ + x - 1) by lia.
  replace (x - bf h - 2 + 1) with (x - bf h - 1) by lia. reflexivity.
Qed.

Lemma b_mid k A_ x : pos A_ -> 2 <= x -> x <= bf (k+2) ->
  st A_ x (baseT (k+2)) -->*
  st ((3 * list_sum A_ + bf (k+2) + x - 3) :: A_) (x + bf (k+1) + 3) (baseT (k+1)).
Proof.
  intros PA Hx1 Hx2.
  assert (F2 : bf (k+2) = bf (k+1) + bf k + 2).
  { replace (k+2) with (S (S k)) by lia. replace (k+1) with (S k) by lia. apply bf_SS. }
  assert (F3 : bf (k+2) < bf (k+3)).
  { replace (k+3) with (S (k+2)) by lia. apply bf_lt. }
  ent.
  eatt A_ (x-1).
  set (H := list_sum A_ + (x-1) - 1).
  destruct (revL_split_head H A_) as (msL & cL & Hrev & Hcat). rewrite Hrev.
  assert (EB : baseT (k+2) = R13^^(bf (k+2)) *> R12 *> R3 *> baseT k).
  { replace (k+2) with (S (S k)) by lia. reflexivity. }
  rewrite EB.
  set (c := bf (k+2) - x + 1).
  replace (bf (k+2)) with ((x-1) + c) at 1 by (unfold c; lia).
  change (WP *> R3 *> R13^^((x-1)+c) *> R12 *> R3 *> baseT k)
    with (WP^^1 *> R3 *> enc [] (R13^^((x-1)+c) *> R12 *> R3 *> baseT k)).
  replace (L01 *> WQ^^(x-1) *> L20 *> WQ^^cL *> revL msL 0inf)
    with (L01 *> WQ^^((x-1)+0) *> L20 *> WQ^^cL *> revL msL 0inf) by (rewrite Nat.add_0_r; reflexivity).
  eapply chain; [eapply (subhub_multi (x-1) 1 [] ltac:(lia) I 0 c) | reflexivity |].
  cbn [bA bM enc]. change (WQ^^0 *> L20 *> WQ^^cL *> revL msL 0inf) with (L20 *> WQ^^cL *> revL msL 0inf).
  replace c with (S (bf (k+2) - x)) by (unfold c; lia). rewrite (pow_S R13 (bf (k+2) - x)).
  eapply chain;
    [eapply (step_00 (1 + 2*(x-1)) []); [lia | constructor] | reflexivity |].
  cbn [coreM enc]. replace (1 + 2 * (x - 1) + 2) with (2*x+1) by lia.
  destruct (Nat.eq_dec x (bf (k+2))) as [Ex|Nx].
  - replace (bf (k+2) - x) with O by lia. change (R13^^0 *> R12 *> R3 *> baseT k) with (R12 *> R3 *> baseT k).
    go wrap.
    replace (2*x+1) with (bf k + 1 + bf (k+3)) by
      (replace (k+3) with (S (S (S k))) by lia; rewrite bf_SS;
       replace (S (S k)) with (k+2) by lia; replace (S k) with (k+1) by lia; lia).
    change (WP *> R3 *> baseT k) with (WP^^(0+1) *> R3 *> baseT k).
    eapply chain; [eapply (climb k) | reflexivity |].
    replace (0 + bf (S k) + 2) with (bf (S k) + 1 + 1) by lia.
    eapply chain; [eapply bounce01 | reflexivity |].
    rewrite baseT_succ_cons. go sweep_Q.
    eapply chain; [eapply drain_to_hub | reflexivity |].
    rewrite Hcat.
    change (WP *> WP^^(bf (k+3)) *> R13 *> baseT (S k))
      with (WP *> WP^^(bf (k+3)) *> R13 *> baseT (S k)).
    rewrite <- (pow_S WP (bf (k+3))).
    eapply chain; [eapply (hub_drain H A_ _ PA) | reflexivity |].
    go hub_entry. rewrite <- (pow_S WP (2 * H + list_sum A_)).
    apply finish_eq. unfold st. cbn [enc].
    assert (F4 : bf (k+3) = bf (k+2) + bf (k+1) + 2).
    { replace (k+3) with (S (S (S k))) by lia. rewrite bf_SS.
      replace (S (S k)) with (k+2) by lia. replace (S k) with (k+1) by lia. reflexivity. }
    replace (S (2 * H + list_sum A_)) with (3 * list_sum A_ + bf (k+2) + x - 3) by (unfold H; lia).
    replace (S (bf (k+3))) with (x + bf (k+1) + 3) by lia.
    replace (S k) with (k+1) by lia. reflexivity.
  - replace (bf (k+2) - x) with (S (bf (k+2) - x - 1)) by lia.
    rewrite (pow_S R13 (bf (k+2) - x - 1)).
    eapply chain; [eapply (drain_00 (2*x+1) []); [lia | constructor] | reflexivity |].
    cbn [coreA coreM enc]. rewrite Hcat.
    eapply chain; [eapply (hub_drain H A_ _ PA) | reflexivity |].
    replace (2*x+1+1) with (2*x+2) by lia.
    eapply chain; [eapply (finish_climb k (bf (k+2) - x - 1) (2 * H + list_sum A_) (2*x+2) A_ PA); lia | reflexivity |].
    apply finish_eq. unfold st. cbn [enc].
    replace (2 * H + list_sum A_ + (bf (k+2) - x - 1) + 2) with (3 * list_sum A_ + bf (k+2) + x - 3)
      by (unfold H; lia).
    replace (2 * x + 2 + (bf (k+2) - x - 1) - bf k) with (x + bf (k+1) + 3) by lia.
    replace (S k) with (k+1) by lia. reflexivity.
Qed.

(* the oldest block is read by the new layer *)
Lemma b_pop k A_ a : pos A_ -> 1 <= a ->
  st (A_ ++ [a]) (bf (k+2) + 1) (baseT (k+2)) -->*
  st ((list_sum (A_ ++ [a]) + bf (k+4)) :: A_) (a + bf (k+2) + 3) (baseT (k+2)).
Proof.
  intros PA Ha.
  replace (k+4) with (S (S (S (S k)))) by lia. replace (k+2) with (S (S k)) by lia.
  pose proof (bf_SS k) as F2. pose proof (bf_SS (S k)) as F3. pose proof (bf_SS (S (S k))) as F4.
  pose proof (bf_lt k) as M0.
  set (F := bf (S (S k))) in *.
  assert (PA' : pos (A_ ++ [a])) by (apply pos_app; [assumption | repeat constructor; assumption]).
  set (A' := A_ ++ [a]) in *.
  ent.
  replace (F + 1 - 1) with F by lia.
  eatt A' F.
  set (H := list_sum A' + F - 1).
  change (baseT (S (S k))) with (R13^^F *> R12 *> R3 *> baseT k).
  change (WP *> R3 *> R13^^F *> R12 *> R3 *> baseT k)
    with (WP^^1 *> R3 *> enc [] (R13^^F *> R12 *> R3 *> baseT k)).
  replace (R13^^F *> R12 *> R3 *> baseT k) with (R13^^(F+0) *> R12 *> R3 *> baseT k)
    by (rewrite Nat.add_0_r; reflexivity).
  replace (L01 *> WQ^^F *> revL A' (L20 *> WQ^^H *> 0inf))
    with (L01 *> WQ^^(F+0) *> revL A' (L20 *> WQ^^H *> 0inf)) by (rewrite Nat.add_0_r; reflexivity).
  eapply chain; [eapply (subhub_multi F 1 [] ltac:(lia) I 0 0) | reflexivity |].
  cbn [bA bM enc].
  change (R13^^0 *> R12 *> R3 *> baseT k) with (R12 *> R3 *> baseT k).
  change (WQ^^0 *> revL A' (L20 *> WQ^^H *> 0inf)) with (revL A' (L20 *> WQ^^H *> 0inf)).
  go wrap.
  replace (1 + 2 * F) with (bf k + 1 + bf (S (S (S k)))) by lia.
  change (WP *> R3 *> baseT k) with (WP^^(0+1) *> R3 *> baseT k).
  eapply chain; [eapply (climb k) | reflexivity |].
  replace (0 + bf (S k) + 2) with (bf (S k) + 1 + 1) by lia.
  eapply chain; [eapply bounce01 | reflexivity |].
  rewrite baseT_succ_cons. go sweep_Q.
  unfold A' at 1. rewrite revL_app. cbn [revL].
  replace a with (a - 1 + 1) at 1 by lia.
  eapply chain; [eapply (finish_Z H (a-1) _ A_ _ PA) | reflexivity |].
  set (P := bf (S (S (S k)))) in *. set (z := a - 1 + P + 2).
  set (a0 := H + P + 2).
  change (enc (A_ ++ [z]) (R12 *> R3 *> baseT (S k)))
    with (enc (A_ ++ [z]) (R12 *> R3 *> baseT (S k))).
  change (WP^^a0 *> R3 *> enc (A_ ++ [z]) (R12 *> R3 *> baseT (S k)))
    with (enc ((a0 :: A_) ++ [z]) (R12 *> R3 *> baseT (S k))).
  go sweep_enc. rewrite revL_app. cbn [revL].
  go turn_Z_enter.
  change (WP *> R3 *> baseT (S k)) with (WP^^(0+1) *> R3 *> baseT (S k)).
  replace z with (bf (S k) + 1 + (z - bf (S k) - 1)) at 1 by (unfold z; lia).
  eapply chain; [eapply (climb (S k)) | reflexivity |].
  change (bf (S (S k))) with F.
  replace (0 + F + 2) with (F + 1 + 1) by lia.
  eapply chain; [eapply bounce01 | reflexivity |].
  unfold F at 1. rewrite baseT_succ_cons.
  eapply chain; [eapply (chain_arb A_ PA a0) | reflexivity |].
  apply finish_eq. unfold st. cbn [enc].
  replace (a0 + 1) with (list_sum A' + bf (S (S (S (S k))))) by (unfold a0, H; lia).
  replace (z - bf (S k) - 1 + 1) with (a + F + 3) by (unfold z; lia).
  rewrite ?Nat.add_0_r. reflexivity.
Qed.

(** The newest block is 1: the oldest block [a] is read. *)
Definition tM1 (k : nat) : side :=
  R13^^(bf (k+2)) *> R12 *> R13^^(bf (k+1) + 2) *> R12 *> R3 *> baseT (k+1).
Definition tM2 (k : nat) : side :=
  R13^^(bf (k+4) - 1) *> R12 *> R13 *> R12 *> R3 *> baseT (k+2).

Lemma enter_x1 A_ a t :
  st (A_ ++ [a]) 1 t -->* sARA 0inf (R12 *> encS (A_ ++ [a]) (R12 *> R3 *> t)).
Proof.
  ent.
  apply finish_eq. rewrite (encS_app (A_ ++ [a])). reflexivity.
Qed.

Lemma baseT_k2 k : baseT (k+2) = R13^^(bf (k+2)) *> R12 *> R3 *> baseT k.
Proof. replace (k+2) with (S (S k)) by lia. reflexivity. Qed.

Lemma bfk2 k : bf (k+2) = bf (k+1) + bf k + 2.
Proof. replace (k+2) with (S (S k)) by lia. replace (k+1) with (S k) by lia. apply bf_SS. Qed.
Lemma bfk3 k : bf (k+3) = bf (k+2) + bf (k+1) + 2.
Proof.
  replace (k+3) with (S (S (S k))) by lia. replace (k+2) with (S (S k)) by lia.
  replace (k+1) with (S k) by lia. apply bf_SS.
Qed.
Lemma bfk4 k : bf (k+4) = bf (k+3) + bf (k+2) + 2.
Proof.
  replace (k+4) with (S (S (S (S k)))) by lia. replace (k+3) with (S (S (S k))) by lia.
  replace (k+2) with (S (S k)) by lia. apply bf_SS.
Qed.

(* the climb of the layers [k] in the form used below *)
Lemma climb_to k d c l :
  c = bf k + 1 + d ->
  sARB (L01 *> WQ^^c *> l) (WP *> R3 *> baseT k) -->*
  sEL1 (WQ^^d *> l) (R14 *> R13 *> baseT (k+1)).
Proof.
  intros ->. change (WP *> R3 *> baseT k) with (WP^^(0+1) *> R3 *> baseT k).
  eapply chain; [eapply (climb k) | reflexivity |].
  replace (0 + bf (S k) + 2) with (bf (S k) + 1 + 1) by lia.
  eapply chain; [eapply bounce01 | reflexivity |].
  rewrite baseT_succ_cons. apply finish_eq. replace (S k) with (k+1) by lia. reflexivity.
Qed.

Lemma b_x1_lt k A_ a : pos A_ -> 1 <= a -> a + 1 <= bf (k+2) ->
  st (A_ ++ [a]) 1 (baseT (k+2)) -->*
  st ((3 * list_sum A_ + bf (k+2) + a - 2) :: A_ ++ [a+1]) (bf (k+1) + 3) (baseT (k+1)).
Proof.
  intros PA Ha Hlt. pose proof (bfk2 k) as F2.
  eapply chain; [eapply enter_x1 | reflexivity |].
  rewrite baseT_k2. set (F := bf (k+2)) in *.
  replace (R13^^F *> R12 *> R3 *> baseT k)
    with (R13 *> R13^^(F-1) *> R12 *> R3 *> baseT k)
    by (rewrite <- (pow_S R13); replace (S (F-1)) with F by lia; reflexivity).
  eatt A_ a.
  set (H := list_sum A_ + a - 1).
  destruct (revL_split_head H A_) as (msL & cL & Hrev & Hcat). rewrite Hrev.
  set (L0 := L20 *> WQ^^cL *> revL msL 0inf).
  replace (WQ^^a *> L0) with (WQ *> WQ^^(a-1) *> L0)
    by (rewrite <- (pow_S WQ); replace (S (a-1)) with a by lia; reflexivity).
  go x1_entry.
  change (WP *> R3 *> WP *> WP *> R3 *> R13^^(F-1) *> R12 *> R3 *> baseT k)
    with (WP^^1 *> R3 *> enc [2] (R13^^(F-1) *> R12 *> R3 *> baseT k)).
  replace (R13^^(F-1)) with (R13^^((a-1) + (F-a))) by (f_equal; lia).
  replace (L01 *> WQ^^(a-1) *> L0) with (L01 *> WQ^^((a-1)+0) *> L0)
    by (rewrite Nat.add_0_r; reflexivity).
  eapply chain; [eapply (subhub_multi (a-1) 1 [2] ltac:(lia) I 0 (F-a)) | reflexivity |].
  cbn [bA bM addLast]. change (WQ^^0 *> L0) with L0.
  replace (1 + (a-1)) with a by lia. replace (2 + (a-1)) with (a+1) by lia.
  replace (F-a) with (S (F-a-1)) by lia. rewrite (pow_S R13 (F-a-1)).
  unfold L0.
  eapply chain; [eapply (step_00 a [a+1]); [assumption | repeat constructor; lia] | reflexivity |].
  cbn [coreM addLast]. replace (a+1+1) with (a+2) by lia.
  destruct (Nat.eq_dec (a+1) F) as [Ex|Nx].
  - replace (F-a-1) with O by lia.
    change (R13^^0 *> R12 *> R3 *> baseT k) with (R12 *> R3 *> baseT k).
    set (M0 := L00 *> WQ^^cL *> revL msL 0inf).
    replace (enc [a+2] (R12 *> R3 *> baseT k)) with (WP^^(F+1) *> R3 *> R12 *> R3 *> baseT k)
      by (cbn [enc]; replace (F+1) with (a+2) by lia; reflexivity).
    replace (a+1) with F by lia.
    go sweep_P. go b_ARB_r3. go wrap.
    change (WP *> R3 *> baseT k) with (WP *> R3 *> baseT k).
    eapply chain; [eapply (climb_to k (bf (k+1) + 2)) | reflexivity |].
    { rewrite F2. lia. }
    replace (L20 *> WQ^^F *> M0) with (revL [] (L20 *> WQ^^(F-1+1) *> M0))
      by (cbn [revL]; replace (F-1+1) with F by lia; reflexivity).
    eapply chain; [eapply (revL_step [] (Forall_nil _)) | reflexivity |].
    cbn [enc]. go sweep_Q. unfold M0.
    eapply chain; [eapply drain_to_hub | reflexivity |].
    rewrite Hcat, <- (pow_S WP).
    eapply chain; [eapply (hub_drain H A_ _ PA) | reflexivity |].
    go hub_entry. rewrite <- (pow_S WP (2 * H + list_sum A_)).
    apply finish_eq. unfold st.
    replace (S (2 * H + list_sum A_)) with (3 * list_sum A_ + F + a - 2) by (unfold H; lia).
    replace (S (F-1)) with (a+1) by lia.
    replace (S (bf (k+1) + 2)) with (bf (k+1) + 3) by lia.
    replace (bf (k+1) + 2 + 1) with (bf (k+1) + 3) by lia. replace (a+1) with F by lia.
    cbn [enc]. rewrite enc_app. reflexivity.
  - replace (F-a-1) with (S (F-a-2)) by lia. rewrite (pow_S R13 (F-a-2)).
    eapply chain; [eapply (drain_00 (a+1) [a+2]); [lia | repeat constructor; lia] | reflexivity |].
    cbn [coreA coreM addLast]. rewrite Hcat.
    eapply chain; [eapply (hub_drain H A_ _ PA) | reflexivity |].
    replace (a+1-1+1) with (a+1) by lia. replace (a+2+1) with (a+3) by lia.
    assert (E : forall t, enc A_ (enc [a+3] t) = enc A_ (WP^^(a+3) *> R3 *> t)) by reflexivity.
    assert (PA1 : pos (A_ ++ [a+1])) by (apply pos_app; [assumption | repeat constructor; lia]).
    assert (E2 : forall t, WP^^(2 * H + list_sum A_) *> R3 *> enc A_ (WP^^(a+1) *> R3 *> t)
                 = WP^^(2 * H + list_sum A_) *> R3 *> enc (A_ ++ [a+1]) t)
      by (intros; rewrite enc_app; reflexivity).
    rewrite E2.
    eapply chain; [eapply (finish_climb k (F - a - 2) (2 * H + list_sum A_) (a+3) (A_ ++ [a+1]) PA1); lia | reflexivity |].
    apply finish_eq. unfold st.
    replace (2 * H + list_sum A_ + (F - a - 2) + 2) with (3 * list_sum A_ + F + a - 2) by (unfold H; lia).
    replace (a+3 + (F-a-2) - bf k) with (bf (k+1) + 3) by lia.
    cbn [enc]. replace (S k) with (k+1) by lia. reflexivity.
Qed.

(* after reading [a], the machine is in the layer of kind M1 *)
Lemma x1_climb k A_ a : pos A_ -> bf (k+2) <= a ->
  st (A_ ++ [a]) 1 (baseT (k+2)) -->*
  sEL1 (L01 *> WQ^^(a - bf (k+2)) *> revL A_ (L20 *> WQ^^(list_sum A_ + a - 1) *> 0inf))
       (R14 *> WP^^(bf (k+2) - 1) *> R3 *> WP^^(bf (k+1) + 3) *> R13 *> baseT (k+1)).
Proof.
  intros PA Hge. pose proof (bfk2 k) as F2.
  eapply chain; [eapply enter_x1 | reflexivity |].
  rewrite baseT_k2. set (F := bf (k+2)) in *.
  replace (R13^^F *> R12 *> R3 *> baseT k)
    with (R13 *> R13^^(F-1) *> R12 *> R3 *> baseT k)
    by (rewrite <- (pow_S R13); replace (S (F-1)) with F by lia; reflexivity).
  eatt A_ a.
  set (Lu := revL A_ (L20 *> WQ^^(list_sum A_ + a - 1) *> 0inf)).
  replace (WQ^^a *> L20 *> WQ^^(list_sum A_ + a - 1) *> 0inf) with (WQ^^a *> L20 *> WQ^^(list_sum A_ + a - 1) *> 0inf) by reflexivity.
  replace (WQ^^a *> Lu) with (WQ *> WQ^^(a-1) *> Lu)
    by (rewrite <- (pow_S WQ); replace (S (a-1)) with a by lia; reflexivity).
  go x1_entry.
  change (WP *> R3 *> WP *> WP *> R3 *> R13^^(F-1) *> R12 *> R3 *> baseT k)
    with (WP^^1 *> R3 *> enc [2] (R13^^(F-1) *> R12 *> R3 *> baseT k)).
  replace (R13^^(F-1)) with (R13^^((F-1)+0)) by (rewrite Nat.add_0_r; reflexivity).
  replace (WQ^^(a-1)) with (WQ^^((F-1) + (a-F))) by (f_equal; lia).
  eapply chain; [eapply (subhub_multi (F-1) 1 [2] ltac:(lia) I (a-F) 0) | reflexivity |].
  cbn [bA bM addLast]. change (R13^^0 *> R12 *> R3 *> baseT k) with (R12 *> R3 *> baseT k).
  replace (1 + (F-1)) with F by lia. replace (2 + (F-1)) with (F+1) by lia.
  cbn [enc]. set (L0 := L01 *> WQ^^(a-F) *> Lu).
  go sweep_P. go b_ARB_r3. go wrap.
  eapply chain; [eapply (climb_to k (bf (k+1) + 2)) | reflexivity |].
  { lia. }
  replace (L20 *> WQ^^F *> L0) with (revL [] (L20 *> WQ^^(F-1+1) *> L0))
    by (cbn [revL]; replace (F-1+1) with F by lia; reflexivity).
  eapply chain; [eapply (revL_step [] (Forall_nil _)) | reflexivity |].
  cbn [enc]. go sweep_Q. apply finish_eq.
  replace (bf (k+1) + 2 + 1) with (bf (k+1) + 3) by lia. reflexivity.
Qed.

Lemma b_x1_gt k A_ a : pos A_ -> bf (k+2) + 1 <= a ->
  st (A_ ++ [a]) 1 (baseT (k+2)) -->*
  st ((list_sum A_ + a) :: A_) (a - bf (k+2)) (tM1 k).
Proof.
  intros PA Hge. pose proof (bfk2 k) as F2.
  eapply chain; [eapply (x1_climb k A_ a PA); lia | reflexivity |].
  set (F := bf (k+2)) in *.
  set (Lu := revL A_ (L20 *> WQ^^(list_sum A_ + a - 1) *> 0inf)).
  replace (a - F) with (S (a - F - 1)) by lia. rewrite (pow_S WQ (a-F-1)).
  set (L1 := WQ^^(a-F-1) *> Lu).
  go subhub_reflect.
  replace (WP *> WP *> WP^^(F-1) *> R3 *> WP^^(bf (k+1) + 3) *> R13 *> baseT (k+1))
    with (enc [F+1] (WP^^((bf (k+1) + 2)+1) *> R13 *> baseT (k+1))).
  2:{ cbn [enc]. replace (F+1) with (S (S (F-1))) by lia.
      rewrite (pow_S WP (S (F-1))), (pow_S WP (F-1)).
      replace (bf (k+1) + 2 + 1) with (bf (k+1) + 3) by lia. reflexivity. }
  eapply chain; [eapply (chain13 [F+1] (bf (k+1) + 2)) | reflexivity |].
  cbn [encS].
  replace (R13^^(F+1) *> R12 *> R13^^(bf (k+1) + 2) *> R12 *> R3 *> baseT (k+1))
    with (R13 *> tM1 k)
    by (unfold tM1; fold F; rewrite (Nat.add_1_r F), (pow_S R13 F); reflexivity).
  unfold L1, Lu.
  eapply chain; [eapply (chain_arb A_ PA) | reflexivity |].
  apply finish_eq. unfold st. cbn [enc].
  replace (list_sum A_ + a - 1 + 1) with (list_sum A_ + a) by lia.
  replace (a - F - 1 + 1) with (a - F) by lia. replace (S (a - F - 1)) with (a - F) by lia. reflexivity.
Qed.

(** *** Layer M1 *)
Lemma M1_climb k A_ x : pos A_ -> bf (k+3) + 1 <= x ->
  st A_ x (tM1 k) -->*
  sEL1 (L01 *> WQ^^(x - bf (k+3) - 1) *> revL A_ (L20 *> WQ^^(list_sum A_ + x - 2) *> 0inf))
       (R14 *> WP^^(bf (k+2) + bf (k+3)) *> R3 *> WP^^2 *> R13 *> baseT (k+2)).
Proof.
  intros PA Hx. pose proof (bfk2 k) as F2. pose proof (bfk3 k) as F3.
  assert (G1 : 1 <= bf (k+1)) by (apply bf_pos1; lia).
  set (F := bf (k+2)) in *. set (G := bf (k+1)) in *.
  ent.
  eatt A_ (x-1).
  replace (list_sum A_ + (x-1) - 1) with (list_sum A_ + x - 2) by lia.
  set (Lu := revL A_ (L20 *> WQ^^(list_sum A_ + x - 2) *> 0inf)).
  unfold tM1. fold F. fold G.
  change (WP *> R3 *> ?t) with (WP^^1 *> R3 *> enc [] t).
  replace (R13^^F) with (R13^^(F+0)) by (rewrite Nat.add_0_r; reflexivity).
  replace (WQ^^(x-1)) with (WQ^^(F + (x-1-F))) by (f_equal; lia).
  eapply chain; [eapply (subhub_multi F 1 [] ltac:(lia) I (x-1-F) 0) | reflexivity |].
  cbn [bA bM enc].
  change (R13^^0 *> R12 *> ?t) with (R12 *> t).
  rewrite (Nat.add_comm G 2). change (2 + G)%nat with (S (S G)). rewrite (pow_S R13 (S G)).
  go r12_step1.
  replace (x-1-F) with (S (x-F-2)) by lia. rewrite (pow_S WQ (x-F-2)).
  go subhub_reflect.
  rewrite (pow_S R13 G).
  replace (WP *> WP *> WP^^(1+2*F) *> R12 *> R3 *> R13 *> R13^^G *> R12 *> R3 *> baseT (k+1))
    with (WP^^((1+2*F)+2) *> R12 *> R3 *> R13 *> R13^^G *> R12 *> R3 *> baseT (k+1))
    by (replace ((1+2*F)+2) with (S (S (1+2*F))) by lia;
        rewrite (pow_S WP (S (1+2*F))), (pow_S WP (1+2*F)); reflexivity).
  go r12_step2.
  replace (x-F-2) with (S (x-F-3)) by lia. rewrite (pow_S WQ (x-F-3)).
  go subhub_reflect.
  replace (WP *> WP *> WP^^(1+2*F) *> R3 *> WP *> WP *> R3 *> R13^^G *> R12 *> R3 *> baseT (k+1))
    with (WP^^(2*F+3) *> R3 *> enc [2] (R13^^(G+0) *> R12 *> R3 *> baseT (k+1)))
    by (rewrite Nat.add_0_r; replace (2*F+3) with (S (S (1+2*F))) by lia;
        rewrite (pow_S WP (S (1+2*F))), (pow_S WP (1+2*F)); reflexivity).
  replace (x-F-3) with (G + (x - bf (k+3) - 1)) by lia.
  eapply chain; [eapply (subhub_multi G (2*F+3) [2] ltac:(lia) I _ 0) | reflexivity |].
  cbn [bA bM addLast]. change (R13^^0 *> R12 *> ?t) with (R12 *> t). cbn [enc].
  set (L1 := L01 *> WQ^^(x - bf (k+3) - 1) *> Lu).
  replace (2*F+3+G) with (F + bf (k+3) + 1) by lia.
  go sweep_P. go b_ARB_r3. go wrap.
  eapply chain; [eapply (climb_to (k+1) 1) | reflexivity |].
  { fold F. lia. }
  replace (k+1+1) with (k+2) by lia.
  replace (L20 *> WQ^^(F + bf (k+3) + 1) *> L1)
    with (revL [] (L20 *> WQ^^(F + bf (k+3) + 1) *> L1)) by reflexivity.
  eapply chain; [eapply (revL_step [] (Forall_nil _)) | reflexivity |].
  cbn [enc]. go sweep_Q. apply finish_eq. reflexivity.
Qed.

Lemma b_M1_gt k A_ x : pos A_ -> bf (k+3) + 2 <= x ->
  st A_ x (tM1 k) -->*
  st ((list_sum A_ + x - 1) :: A_) (x - bf (k+3) - 1) (tM2 k).
Proof.
  intros PA Hx. pose proof (bfk2 k) as F2. pose proof (bfk3 k) as F3. pose proof (bfk4 k) as F4.
  eapply chain; [eapply (M1_climb k A_ x PA); lia | reflexivity |].
  set (Lu := revL A_ (L20 *> WQ^^(list_sum A_ + x - 2) *> 0inf)).
  replace (x - bf (k+3) - 1) with (S (x - bf (k+3) - 2)) by lia.
  rewrite (pow_S WQ (x - bf (k+3) - 2)).
  set (L1 := WQ^^(x - bf (k+3) - 2) *> Lu).
  go subhub_reflect.
  replace (WP *> WP *> WP^^(bf (k+2) + bf (k+3)) *> R3 *> WP^^2 *> R13 *> baseT (k+2))
    with (enc [bf (k+4)] (WP^^(1+1) *> R13 *> baseT (k+2))).
  2:{ cbn [enc]. replace (bf (k+4)) with (S (S (bf (k+2) + bf (k+3)))) by lia.
      rewrite (pow_S WP (S (bf (k+2) + bf (k+3)))), (pow_S WP (bf (k+2) + bf (k+3))). reflexivity. }
  eapply chain; [eapply (chain13 [bf (k+4)] 1) | reflexivity |].
  cbn [encS].
  replace (R13^^(bf (k+4)) *> R12 *> R13^^1 *> R12 *> R3 *> baseT (k+2)) with (R13 *> tM2 k)
    by (unfold tM2; rewrite <- (pow_S R13); replace (S (bf (k+4) - 1)) with (bf (k+4)) by lia; reflexivity).
  unfold L1, Lu.
  eapply chain; [eapply (chain_arb A_ PA) | reflexivity |].
  apply finish_eq. unfold st. cbn [enc].
  replace (list_sum A_ + x - 2 + 1) with (list_sum A_ + x - 1) by lia.
  replace (x - bf (k+3) - 2 + 1) with (x - bf (k+3) - 1) by lia.
  replace (S (x - bf (k+3) - 2)) with (x - bf (k+3) - 1) by lia. reflexivity.
Qed.

(** *** Layer M1, short last block *)
Lemma hub12_step1 p m ms r : pos ms ->
  sEL1 0inf (R12 *> WP^^p *> R3 *> enc (ms ++ [m+1]) (R12 *> R13 *> r)) -->*
  sEL1 0inf (R12 *> WP^^(p+1) *> R3 *> enc ms (WP^^(m+2) *> R12 *> R3 *> r)).
Proof.
  intros Hms. go hub_entry. rewrite <- (pow_S WP p). go sweep_P. go b_ARB_r3.
  replace (enc (ms ++ [m+1]) (R12 *> R13 *> r))
    with (enc ms (WP^^(m+1) *> R3 *> R12 *> R13 *> r)) by (rewrite enc_app; reflexivity).
  go sweep_enc. go sweep_P. rewrite (Nat.add_1_r m), (pow_S WQ m). go r3_r12_r13_turn.
  rewrite <- (Nat.add_1_r p).
  eapply chain; [eapply (chain_H ms Hms) | reflexivity |].
  apply finish_eq. replace (m + 2) with (S (m + 1)) by lia. rewrite (pow_S' WP (m+1)). reflexivity.
Qed.

Lemma hub12_step2 p m ms r : pos ms ->
  sEL1 0inf (R12 *> WP^^p *> R3 *> enc ms (WP^^(m+2) *> R12 *> R3 *> R13 *> r)) -->*
  sEL1 0inf (R12 *> WP^^(p+1) *> R3 *> enc (ms ++ [m+1; 2]) r).
Proof.
  intros Hms. go hub_entry. rewrite <- (pow_S WP p). go sweep_P. go b_ARB_r3. go sweep_enc.
  go sweep_P. replace (m+2) with (S (S m)) by lia. rewrite (pow_S WQ (S m)), (pow_S WQ m).
  go r12_r3_r13_turn. rewrite <- (Nat.add_1_r p).
  eapply chain; [eapply (chain_H ms Hms) | reflexivity |].
  apply finish_eq. rewrite enc_app. reflexivity.
Qed.

Lemma b_M1_mid k A_ x : pos A_ -> 2 <= x -> x <= bf (k+3) ->
  st A_ x (tM1 k) -->*
  st ((3 * list_sum A_ + bf (k+3) + x - 3) :: A_ ++ [x + bf (k+2) + 1]) 2 (baseT (k+2)).
Proof.
  intros PA Hx1 Hx2. pose proof (bfk2 k) as F2. pose proof (bfk3 k) as F3.
  assert (G1 : 1 <= bf (k+1)) by (apply bf_pos1; lia).
  set (F := bf (k+2)) in *. set (G := bf (k+1)) in *.
  assert (PAs : forall y, 1 <= y -> pos (A_ ++ [y]))
    by (intros; apply pos_app; [assumption | repeat constructor; assumption]).
  ent.
  eatt A_ (x-1).
  set (H := list_sum A_ + (x-1) - 1).
  destruct (revL_split_head H A_) as (msL & cL & Hrev & Hcat). rewrite Hrev.
  set (l0 := WQ^^cL *> revL msL 0inf).
  unfold tM1. fold F. fold G. set (T := baseT (k+1)).
  change (WP *> R3 *> ?t) with (WP^^1 *> R3 *> enc [] t).
  assert (Fin : forall p c d ms n m s, pos ms -> G + 1 <= c + d ->
            p + d + 2 = n -> c + d - G = m -> s = ms ->
            sEL1 0inf (R12 *> WP^^p *> R3 *> enc ms (WP^^c *> R3 *> R13^^d *> R12 *> R3 *> T))
            -->* st (n :: s) m (baseT (k+2))).
  { intros p c d ms n m s Hms Hc <- <- ->.
    eapply chain; [eapply (finish_climb (k+1) d p c ms Hms); exact Hc | reflexivity |].
    apply finish_eq. unfold st. cbn [enc]. fold G. replace (S (k+1)) with (k+2) by lia. reflexivity. }
  destruct (Compare_dec.lt_dec x F) as [Lt|Ge].
  - (* x < F *)
    set (c := F - x + 1).
    replace (R13^^F) with (R13^^((x-1) + c)) by (f_equal; unfold c; lia).
    replace (L01 *> WQ^^(x-1) *> L20 *> l0) with (L01 *> WQ^^((x-1)+0) *> L20 *> l0)
      by (rewrite Nat.add_0_r; reflexivity).
    eapply chain; [eapply (subhub_multi (x-1) 1 [] ltac:(lia) I 0 c) | reflexivity |].
    cbn [bA bM enc]. change (WQ^^0 *> L20 *> l0) with (L20 *> l0).
    replace c with (S (F - x)) by (unfold c; lia). rewrite (pow_S R13 (F-x)).
    eapply chain; [eapply (step_00 (1+2*(x-1)) []); [lia | constructor] | reflexivity |].
    cbn [coreM enc]. replace (1 + 2 * (x - 1) + 2) with (2*x+1) by lia.
    replace (F - x) with (S (F - x - 1)) by lia. rewrite (pow_S R13 (F-x-1)). unfold l0.
    eapply chain; [eapply (drain_00 (2*x+1) []); [lia | constructor] | reflexivity |].
    cbn [coreA coreM enc]. rewrite Hcat.
    eapply chain; [eapply (hub_drain H A_ _ PA) | reflexivity |].
    replace (2*x+1+1) with (2*x+2) by lia.
    set (p := 2 * H + list_sum A_).
    replace (enc A_ (WP^^(2*x+2) *> R3 *> R13^^(F-x-1) *> R12 *> R13^^(G+2) *> R12 *> R3 *> T))
      with (enc (A_ ++ [2*x+2]) (R13^^(F-x-1) *> R12 *> R13^^(G+2) *> R12 *> R3 *> T))
      by (rewrite enc_app; reflexivity).
    eapply chain; [eapply (hub_multi (F-x-1) p _ (vmids_snoc _ (2*x+2) PA)) | reflexivity |].
    assert (EA : bA (F-x-1) p (A_ ++ [2*x+2]) = p + (F-x-1)) by (unfold bA; destruct A_; reflexivity).
    assert (EM : bM (F-x-1) (A_ ++ [2*x+2]) = A_ ++ [x+F+1]).
    { unfold bM. destruct (A_ ++ [2*x+2]) eqn:X; [destruct A_; discriminate|].
      rewrite <- X, addLast_snoc. f_equal. f_equal. lia. }
    rewrite EA, EM.
    replace (R13^^(G+2)) with (R13^^(S (S G))) by (f_equal; lia). rewrite (pow_S R13 (S G)).
    replace (x+F+1) with ((x+F)+1) by lia.
    eapply chain; [eapply (hub12_step1 _ (x+F) A_ _ PA) | reflexivity |].
    rewrite (pow_S R13 G).
    eapply chain; [eapply (hub12_step2 _ (x+F) A_ _ PA) | reflexivity |].
    replace (enc (A_ ++ [x+F+1; 2]) (R13^^G *> R12 *> R3 *> T))
      with (enc (A_ ++ [x+F+1]) (WP^^2 *> R3 *> R13^^G *> R12 *> R3 *> T))
      by (rewrite !enc_app; reflexivity).
    apply Fin; [apply PAs; lia | lia | unfold p, H; lia | lia | reflexivity].
  - destruct (Nat.eq_dec x F) as [Ex|Nx].
    + (* x = F *)
      replace (R13^^F) with (R13^^((F-1) + 1)) by (f_equal; lia).
      replace (L01 *> WQ^^(x-1) *> L20 *> l0) with (L01 *> WQ^^((F-1)+0) *> L20 *> l0)
        by (rewrite Nat.add_0_r; subst x; reflexivity).
      eapply chain; [eapply (subhub_multi (F-1) 1 [] ltac:(lia) I 0 1) | reflexivity |].
      cbn [bA bM enc]. change (WQ^^0 *> L20 *> l0) with (L20 *> l0).
      change (R13^^1 *> ?t) with (R13 *> t).
      eapply chain; [eapply (step_00 (1+2*(F-1)) []); [lia | constructor] | reflexivity |].
      cbn [coreM enc]. replace (1 + 2 * (F - 1) + 2) with (2*F+1) by lia.
      replace (R13^^(G+2)) with (R13^^(S (G+1))) by (f_equal; lia). rewrite (pow_S R13 (G+1)).
      go r12_step1. unfold l0.
      eapply chain; [eapply drain_to_hub | reflexivity |].
      rewrite Hcat, <- (pow_S WP (2*F+1)).
      eapply chain; [eapply (hub_drain H A_ _ PA) | reflexivity |].
      set (p := 2 * H + list_sum A_).
      replace (S (2*F+1)) with (2*F+2) by lia.
      replace (R13^^(G+1)) with (R13^^(S G)) by (f_equal; lia). rewrite (pow_S R13 G).
      eapply chain; [eapply (hub12_step2 p (2*F) A_ _ PA) | reflexivity |].
      replace (enc (A_ ++ [2*F+1; 2]) (R13^^G *> R12 *> R3 *> T))
        with (enc (A_ ++ [2*F+1]) (WP^^2 *> R3 *> R13^^G *> R12 *> R3 *> T))
        by (rewrite !enc_app; reflexivity).
      apply Fin; [apply PAs; lia | lia | unfold p, H; lia | lia | f_equal; f_equal; lia].
    + (* x >= F+1 *)
      set (u := x - 1 - F).
      replace (R13^^F) with (R13^^(F+0)) by (rewrite Nat.add_0_r; reflexivity).
      replace (WQ^^(x-1)) with (WQ^^(F+u)) by (f_equal; unfold u; lia).
      eapply chain; [eapply (subhub_multi F 1 [] ltac:(lia) I u 0) | reflexivity |].
      cbn [bA bM enc]. change (R13^^0 *> R12 *> ?t) with (R12 *> t).
      replace (R13^^(G+2)) with (R13^^(S (G+1))) by (f_equal; lia). rewrite (pow_S R13 (G+1)).
      go r12_step1.
      replace (R13^^(G+1)) with (R13^^(S G)) by (f_equal; lia). rewrite (pow_S R13 G).
      assert (P3 : forall n s, WP *> WP *> WP^^n *> s = WP^^(n+2) *> s).
      { intros n s. replace (n+2) with (S (S n)) by lia. rewrite (pow_S WP (S n)), (pow_S WP n). reflexivity. }
      destruct (Nat.eq_dec x (F+1)) as [E1|N1].
      * replace u with O by (unfold u; lia). change (WQ^^0 *> L20 *> l0) with (L20 *> l0).
        go el1_01_20. rewrite P3. go r12_step2. unfold l0.
        eapply chain; [eapply drain_to_hub | reflexivity |].
        rewrite Hcat, <- (pow_S WP (1+2*F)).
        eapply chain; [eapply (hub_drain H A_ _ PA) | reflexivity |].
        replace (enc A_ (WP^^(S (1+2*F)) *> R3 *> WP *> WP *> R3 *> R13^^G *> R12 *> R3 *> T))
          with (enc (A_ ++ [2*F+2]) (WP^^2 *> R3 *> R13^^G *> R12 *> R3 *> T))
          by (rewrite enc_app; cbn [enc]; replace (S (1+2*F)) with (2*F+2) by lia; reflexivity).
        apply Fin; [apply PAs; lia | lia | unfold H; lia | lia | f_equal; f_equal; lia].
      * replace u with (S (x - F - 2)) by (unfold u; lia). rewrite (pow_S WQ (x-F-2)).
        go subhub_reflect. rewrite P3. go r12_step2.
        destruct (Nat.eq_dec x (F+2)) as [E2|N2].
        -- replace (x-F-2) with O by lia. change (WQ^^0 *> L20 *> l0) with (L20 *> l0).
           go el1_01_20. rewrite P3.
           replace (1+2*F+2) with (2*F+3) by lia.
           replace (R13^^G) with (R13^^(S (G-1))) by (f_equal; lia). rewrite (pow_S R13 (G-1)).
           change (WP *> WP *> R3 *> ?t) with (enc [2] t). unfold l0.
           eapply chain; [eapply (drain_00 (2*F+3) [2]); [lia | repeat constructor; lia] | reflexivity |].
           cbn [coreA coreM addLast]. rewrite Hcat.
           eapply chain; [eapply (hub_drain H A_ _ PA) | reflexivity |].
           replace (2*F+3-1+1) with (2*F+3) by lia.
           replace (enc A_ (WP^^(2*F+3) *> R3 *> enc [2+1] (R13^^(G-1) *> R12 *> R3 *> T)))
             with (enc (A_ ++ [2*F+3]) (WP^^3 *> R3 *> R13^^(G-1) *> R12 *> R3 *> T))
             by (rewrite enc_app; reflexivity).
           apply Fin; [apply PAs; lia | lia | unfold H; lia | lia | f_equal; f_equal; lia].
        -- set (n := x - F - 3).
           replace (x-F-2) with (S n) by (unfold n; lia). rewrite (pow_S WQ n).
           go subhub_reflect. rewrite P3.
           replace (1+2*F+2) with (2*F+3) by lia.
           change (WP *> WP *> R3 *> ?t) with (enc [2] t).
           replace (R13^^G) with (R13^^(n + (G-n))) by (f_equal; unfold n; lia).
           replace (L01 *> WQ^^n *> L20 *> l0) with (L01 *> WQ^^(n+0) *> L20 *> l0)
             by (rewrite Nat.add_0_r; reflexivity).
           eapply chain;
             [eapply (subhub_multi n (2*F+3) [2] ltac:(lia) I 0 (G-n)) | reflexivity |].
           cbn [bA bM addLast]. change (WQ^^0 *> L20 *> l0) with (L20 *> l0).
           replace (2*F+3+n) with (F+x) by (unfold n; lia).
           replace (2+n) with (x-F-1) by (unfold n; lia).
           replace (G-n) with (S (bf (k+3) - x)) by (unfold n; lia).
           rewrite (pow_S R13 (bf (k+3) - x)).
           eapply chain;
             [eapply (step_00 (F+x) [x-F-1]); [lia | repeat constructor; lia] | reflexivity |].
           cbn [coreM addLast]. replace (x-F-1+1) with (x-F) by lia.
           destruct (Nat.eq_dec x (bf (k+3))) as [E3|N3].
           ++ replace (bf (k+3) - x) with O by lia.
              change (R13^^0 *> R12 *> ?t) with (R12 *> t). cbn [enc].
              set (M0 := L00 *> l0).
              go sweep_P. go b_ARB_r3.
              replace (WP^^(x-F)) with (WP^^(G+2)) by (f_equal; lia).
              go wrap.
              eapply chain; [eapply (climb_to (k+1) 1) | reflexivity |].
              { fold G. lia. }
              replace (k+1+1) with (k+2) by lia.
              replace (F+x+1) with (F+x+1) by lia.
              replace (L20 *> WQ^^(F+x+1) *> M0)
                with (revL [] (L20 *> WQ^^(F+x+1) *> M0)) by reflexivity.
              eapply chain; [eapply (revL_step [] (Forall_nil _)) | reflexivity |].
              cbn [enc]. go sweep_Q. unfold M0, l0.
              eapply chain; [eapply drain_to_hub | reflexivity |].
              rewrite Hcat, <- (pow_S WP (F+x)).
              eapply chain; [eapply (hub_drain H A_ _ PA) | reflexivity |].
              go hub_entry. rewrite <- (pow_S WP (2 * H + list_sum A_)).
              apply finish_eq. unfold st.
              replace (S (2 * H + list_sum A_)) with (3 * list_sum A_ + bf (k+3) + x - 3) by (unfold H; lia).
              replace (S (F+x)) with (x+F+1) by lia.
              cbn [enc]. rewrite enc_app. reflexivity.
           ++ replace (bf (k+3) - x) with (S (bf (k+3) - x - 1)) by lia.
              rewrite (pow_S R13 (bf (k+3) - x - 1)). unfold l0.
              eapply chain;
                [eapply (drain_00 (F+x+1) [x-F]); [lia | repeat constructor; lia] | reflexivity |].
              cbn [coreA coreM addLast]. rewrite Hcat.
              eapply chain; [eapply (hub_drain H A_ _ PA) | reflexivity |].
              replace (F+x+1-1+1) with (x+F+1) by lia.
              replace (enc A_ (WP^^(x+F+1) *> R3 *> enc [x-F+1] (R13^^(bf (k+3) - x - 1) *> R12 *> R3 *> T)))
                with (enc (A_ ++ [x+F+1]) (WP^^(x-F+1) *> R3 *> R13^^(bf (k+3) - x - 1) *> R12 *> R3 *> T))
                by (rewrite enc_app; reflexivity).
              apply Fin; [apply PAs; lia | lia | unfold H; lia | lia | reflexivity].
Qed.

(** *** Layer M2 *)
Definition tTk (k : nat) : side := R13^^(bf (k+2) - 3) *> R12 *> R3 *> baseT k.

Lemma baseT_split3 k : baseT (k+2) = R13 *> R13 *> R13 *> tTk k.
Proof.
  rewrite baseT_k2. unfold tTk.
  assert (3 <= bf (k+2)) by (apply bf_ge3; lia).
  rewrite <- !(pow_S R13). replace (S (S (S (bf (k+2) - 3)))) with (bf (k+2)) by lia. reflexivity.
Qed.

Lemma bf_k4_ge k : 11 <= bf (k+4).
Proof.
  pose proof (bfk4 k). pose proof (bfk3 k).
  assert (3 <= bf (k+2)) by (apply bf_ge3; lia).
  assert (1 <= bf (k+1)) by (apply bf_pos1; lia). lia.
Qed.

Lemma halt_turn ms c l r :
  sARB l (enc ms (WP^^(c+1) *> R12 *> R3 *> R12 *> R3 *> R13 *> R13 *> R13 *> r)) -->*
  sEL1 (L00 *> WQ^^c *> revL ms l) (R14 *> WP^^5 *> R3 *> r).
Proof.
  go sweep_enc. go sweep_P. rewrite (Nat.add_1_r c), (pow_S WQ c). go halt_turn_core.
  apply evstep_refl.
Qed.

Lemma halts_01 l r : halts tm (sARA (L01 *> l) r).
Proof.
  eapply halts_evstep with (c' := (F;; (l << 0) {{1}} (1 >> 0 >> 1 >> 0 >> r))).
  - apply halted_halts. reflexivity.
  - words. eapply evstep_step; [prove_step|]. simpl_tape. apply evstep_refl.
Qed.

Lemma b_M2_halt k A_ x : pos A_ -> bf (k+4) + 1 <= x -> halts tm (st A_ x (tM2 k)).
Proof.
  intros PA Hx. pose proof (bf_k4_ge k) as G4.
  set (F4 := bf (k+4)) in *.
  assert (E : exists l r, st A_ x (tM2 k) -->* sARA (L01 *> l) r).
  2:{ destruct E as (l & r & E). eapply halts_evstep; [apply (halts_01 l r) | exact E]. }
  do 2 eexists.
  ent.
  eatt A_ (x-1).
  set (Lu := revL A_ (L20 *> WQ^^(list_sum A_ + (x - 1) - 1) *> 0inf)).
  unfold tM2. fold F4.
  change (WP *> R3 *> ?t) with (WP^^1 *> R3 *> enc [] t).
  replace (R13^^(F4-1)) with (R13^^((F4-1)+0)) by (rewrite Nat.add_0_r; reflexivity).
  replace (WQ^^(x-1)) with (WQ^^((F4-1) + (x-F4))) by (f_equal; lia).
  eapply chain; [eapply (subhub_multi (F4-1) 1 [] ltac:(lia) I (x-F4) 0) | reflexivity |].
  cbn [bA bM enc]. change (R13^^0 *> R12 *> ?t) with (R12 *> t).
  go r12_step1.
  replace (x-F4) with (S (x-F4-1)) by lia. rewrite (pow_S WQ (x-F4-1)).
  go subhub_reflect.
  replace (WP *> WP *> WP^^(1+2*(F4-1)) *> R12 *> R3 *> R12 *> R3 *> baseT (k+2))
    with (enc [] (WP^^(2*F4+1) *> R12 *> R3 *> R12 *> R3 *> R13 *> R13 *> R13 *> tTk k)).
  2:{ cbn [enc]. rewrite <- baseT_split3.
      replace (2*F4+1) with (S (S (1+2*(F4-1)))) by lia.
      rewrite (pow_S WP (S (1+2*(F4-1)))), (pow_S WP (1+2*(F4-1))). reflexivity. }
  eapply chain; [eapply (halt_turn [] (2*F4)) | reflexivity |].
  cbn [revL]. go el1_00_r14. go sara_sweep_Q. apply evstep_refl.
Qed.

(** *** Layer M2, the ordinary case *)
Lemma sweep_to_arb p m ms r :
  sEL1 0inf (R12 *> WP^^p *> R3 *> enc ms (WP^^m *> r)) -->*
  sARB (WQ^^m *> revL ((p+1) :: ms) 0inf) r.
Proof.
  go hub_entry. rewrite <- (pow_S WP p). rewrite <- (Nat.add_1_r p).
  go sweep_P. go b_ARB_r3. go sweep_enc. go sweep_P. apply evstep_refl.
Qed.

Lemma m2_finish k p c ms : pos ms -> 1 <= c ->
  sEL1 0inf (R12 *> WP^^p *> R3 *> enc ms (WP^^(c+1) *> R12 *> R3 *> R12 *> R3 *> baseT (k+2))) -->*
  sARB 0inf (WP^^(2*p + list_sum ms + c + bf (k+2) + 1) *> R3 *>
             enc (ms ++ [c]) (WP^^(bf (k+1) + 5) *> R13 *> baseT (k+1))).
Proof.
  intros Hms Hc. pose proof (bfk2 k) as F2.
  assert (G : 3 <= bf (k+2)) by (apply bf_ge3; lia).
  rewrite baseT_split3.
  eapply chain; [eapply sweep_to_arb | reflexivity |].
  rewrite (Nat.add_1_r c), (pow_S WQ c). go halt_turn_core.
  eapply chain; [eapply drain_to_hub | reflexivity |].
  change (WP *> WP *> WP *> WP *> WP *> WP *> R3 *> tTk k) with (WP^^6 *> R3 *> tTk k).
  change (((p+1) :: ms) ++ [c]) with ((p+1) :: (ms ++ [c])).
  assert (PA : pos (ms ++ [c])) by (apply pos_app; [assumption | repeat constructor; assumption]).
  eapply chain; [eapply (hub_drain (p+1) (ms ++ [c]) _ PA) | reflexivity |].
  unfold tTk.
  eapply chain;
    [eapply (finish_climb k (bf (k+2) - 3) (2 * (p+1) + list_sum (ms ++ [c])) 6 (ms ++ [c]) PA); lia
    | reflexivity |].
  apply finish_eq. rewrite list_sum_app. cbn [list_sum fold_right].
  replace (2 * (p + 1) + (list_sum ms + (c + O)) + (bf (k+2) - 3) + 2)
    with (2 * p + list_sum ms + c + bf (k+2) + 1) by lia.
  replace (6 + (bf (k+2) - 3) - bf k) with (bf (k+1) + 5) by lia.
  replace (S k) with (k+1) by lia. reflexivity.
Qed.

Lemma b_M2_mid k A_ x : pos A_ -> 2 <= x -> x + 1 <= bf (k+4) ->
  st A_ x (tM2 k) -->*
  st ((7 * list_sum A_ + 3 * bf (k+4) + bf (k+2) + 3 * x - 9) :: A_ ++ [bf (k+4) + x])
     (bf (k+1) + 5) (baseT (k+1)).
Proof.
  intros PA Hx1 Hx2. pose proof (bf_k4_ge k) as G4.
  assert (G : 3 <= bf (k+2)) by (apply bf_ge3; lia).
  set (F4 := bf (k+4)) in *. set (F := bf (k+2)) in *.
  assert (PAs : forall y, 1 <= y -> pos (A_ ++ [y]))
    by (intros; apply pos_app; [assumption | repeat constructor; assumption]).
  ent. eatt A_ (x-1).
  set (H := list_sum A_ + (x-1) - 1).
  destruct (revL_split_head H A_) as (msL & cL & Hrev & Hcat). rewrite Hrev.
  set (l0 := WQ^^cL *> revL msL 0inf).
  unfold tM2. fold F4. set (B2 := baseT (k+2)).
  change (WP *> R3 *> ?t) with (WP^^1 *> R3 *> enc [] t).
  replace (R13^^(F4-1)) with (R13^^((x-1) + (F4-x))) by (f_equal; lia).
  replace (L01 *> WQ^^(x-1) *> L20 *> l0) with (L01 *> WQ^^((x-1)+0) *> L20 *> l0)
    by (rewrite Nat.add_0_r; reflexivity).
  eapply chain; [eapply (subhub_multi (x-1) 1 [] ltac:(lia) I 0 (F4-x)) | reflexivity |].
  cbn [bA bM enc]. change (WQ^^0 *> L20 *> l0) with (L20 *> l0).
  replace (F4 - x) with (S (F4 - x - 1)) by lia. rewrite (pow_S R13 (F4-x-1)).
  eapply chain; [eapply (step_00 (1+2*(x-1)) []); [lia | constructor] | reflexivity |].
  cbn [coreM enc]. replace (1 + 2 * (x - 1) + 2) with (2*x+1) by lia.
  assert (Fin : forall p c ms n s, pos ms -> 1 <= c ->
            2*p + list_sum ms + c + F + 1 = n -> s = ms ++ [c] ->
            sEL1 0inf (R12 *> WP^^p *> R3 *> enc ms (WP^^(c+1) *> R12 *> R3 *> R12 *> R3 *> B2))
            -->* st (n :: s) (bf (k+1) + 5) (baseT (k+1))).
  { intros p c ms n s Hms Hc <- ->.
    eapply chain; [eapply (m2_finish k p c ms Hms Hc) | reflexivity |].
    apply evstep_refl. }
  destruct (Nat.eq_dec x (F4-1)) as [E|N].
  - replace (F4 - x - 1) with O by lia. change (R13^^0 *> R12 *> ?t) with (R12 *> t).
    go r12_step1. unfold l0.
    eapply chain; [eapply drain_to_hub | reflexivity |].
    rewrite Hcat, <- (pow_S WP (2*x+1)).
    eapply chain; [eapply (hub_drain H A_ _ PA) | reflexivity |].
    replace (S (2*x+1)) with (2*x+1+1) by lia.
    apply Fin; [assumption | lia | unfold H; lia | f_equal; f_equal; lia].
  - replace (F4 - x - 1) with (S (F4 - x - 2)) by lia. rewrite (pow_S R13 (F4-x-2)).
    unfold l0.
    eapply chain; [eapply (drain_00 (2*x+1) []); [lia | constructor] | reflexivity |].
    cbn [coreA coreM enc]. rewrite Hcat.
    eapply chain; [eapply (hub_drain H A_ _ PA) | reflexivity |].
    replace (2*x+1+1) with (2*x+2) by lia.
    set (p := 2 * H + list_sum A_).
    replace (enc A_ (WP^^(2*x+2) *> R3 *> R13^^(F4-x-2) *> R12 *> R13 *> R12 *> R3 *> B2))
      with (enc (A_ ++ [2*x+2]) (R13^^(F4-x-2) *> R12 *> R13 *> R12 *> R3 *> B2))
      by (rewrite enc_app; reflexivity).
    eapply chain; [eapply (hub_multi (F4-x-2) p _ (vmids_snoc _ (2*x+2) PA)) | reflexivity |].
    assert (EA : bA (F4-x-2) p (A_ ++ [2*x+2]) = p + (F4-x-2)) by (unfold bA; destruct A_; reflexivity).
    assert (EM : bM (F4-x-2) (A_ ++ [2*x+2]) = A_ ++ [(F4+x-1)+1]).
    { unfold bM. destruct (A_ ++ [2*x+2]) eqn:X; [destruct A_; discriminate|].
      rewrite <- X, addLast_snoc. f_equal. f_equal. lia. }
    rewrite EA, EM.
    eapply chain; [eapply (hub12_step1 _ (F4+x-1) A_ _ PA) | reflexivity |].
    replace (F4+x-1+2) with ((F4+x)+1) by lia.
    apply Fin; [assumption | lia | unfold p, H; lia | reflexivity].
Qed.

(** ** The rules used by the queue layer (WordRunBase) *)
Definition G (h x : nat) (A : list nat) := st A x (baseT h).

Lemma machine_rules : rules tm G.
Proof.
  split.
  - intros h x A PA Hx. unfold G. apply b_up; assumption.
  - intros k A a PA Ha. unfold G.
    pose proof (b_pop k A a PA Ha) as P.
    replace (k+2) with (S (S k)) in P by lia. replace (k+4) with (S (S (S (S k)))) in P by lia.
    set (w := list_sum (A ++ [a]) + bf (S (S (S (S k))))) in *.
    assert (Ew : w = list_sum A + a + bf (S (S (S (S k)))))
      by (unfold w; rewrite list_sum_app; cbn [list_sum fold_right]; lia).
    eapply evstep_trans; [exact P|].
    eapply chain; [eapply (b_up (S (S k)) (w :: A))| reflexivity |].
    + constructor; [lia|assumption].
    + lia.
    + apply finish_eq. change (list_sum (w :: A)) with (w + list_sum A).
      replace (a + bf (S (S k)) + 3 - bf (S (S k)) - 1) with (a + 2) by lia.
      replace (w + list_sum A + (a + bf (S (S k)) + 3) - 1)
        with (2 * (list_sum A + a) + bf (S (S (S (S k)))) + bf (S (S k)) + 2) by lia.
      rewrite <- Ew. reflexivity.
  - intros k x A PA Hx1 Hx2 w1. unfold G.
    pose proof (b_mid k A x PA Hx1) as P.
    replace (k+2) with (S (S k)) in P by lia. replace (k+1) with (S k) in P by lia.
    eapply evstep_trans; [exact (P Hx2)|]. fold w1.
    assert (W1 : 1 <= w1) by (pose proof (bf_3 k); unfold w1; lia).
    eapply chain; [eapply (b_up (S k) (w1 :: A))| reflexivity |].
    + constructor; assumption.
    + lia.
    + apply finish_eq. change (list_sum (w1 :: A)) with (w1 + list_sum A).
      replace (x + bf (S k) + 3 - bf (S k) - 1) with (x + 2) by lia.
      replace (w1 + list_sum A + (x + bf (S k) + 3) - 1) with (w1 + list_sum A + x + bf (S k) + 2) by lia.
      reflexivity.
  - intros k A a PA Ha1 Ha2 w1. unfold G.
    pose proof (b_x1_lt k A a PA Ha1) as P.
    replace (k+2) with (S (S k)) in P by lia. replace (k+1) with (S k) in P by lia.
    eapply evstep_trans; [apply P; lia|]. fold w1.
    assert (W1 : 1 <= w1) by (pose proof (bf_3 k); unfold w1; lia).
    eapply chain; [eapply (b_up (S k) (w1 :: A ++ [a+1]))| reflexivity |].
    + constructor; [assumption|]. apply pos_app; [assumption | repeat constructor; lia].
    + lia.
    + apply finish_eq.
      change (list_sum (w1 :: A ++ [a+1])) with (w1 + list_sum (A ++ [a+1])).
      rewrite list_sum_app. cbn [list_sum fold_right].
      replace (bf (S k) + 3 - bf (S k) - 1) with 2 by lia.
      replace (w1 + (list_sum A + (a + 1 + O)) + (bf (S k) + 3) - 1)
        with (w1 + list_sum A + a + bf (S k) + 3) by (unfold list_sum; lia).
      reflexivity.
  - intros k A a PA h b1 Ha S0_. unfold G.
    pose proof (bf_3 k) as H3. pose proof (bf_pos k) as H1.
    assert (Eh : bf (k+2) = h) by (unfold h; f_equal; lia).
    assert (Eb : bf (k+3) = b1) by (unfold b1; f_equal; lia).
    assert (Hb : b1 = h + bf (S k) + 2) by apply bf_SS. fold h in H3.
    pose proof (b_x1_gt k A a PA) as P. rewrite Eh in P.
    replace (k+2) with (S (S k)) in P by lia.
    eapply evstep_trans; [apply P; lia|]. fold S0_.
    assert (PA' : pos (S0_ :: A)) by (constructor; [unfold S0_; lia|assumption]).
    pose proof (b_M1_mid k (S0_ :: A) (a - h) PA') as Q. rewrite Eh, Eb in Q.
    replace (k+2) with (S (S k)) in Q by lia.
    eapply chain; [apply Q; lia | reflexivity |].
    apply finish_eq. change (list_sum (S0_ :: A)) with (S0_ + list_sum A).
    replace (3 * (S0_ + list_sum A) + b1 + (a - h) - 3)
      with (3 * (S0_ + list_sum A) + b1 + (a - h) - 3) by reflexivity.
    replace (a - h + h + 1) with (a + 1) by lia. reflexivity.
  - intros k A a PA h d Ha1 Ha2 S_ w2 w3. unfold G.
    pose proof (bf_3 k) as H3. pose proof (bf_pos k) as H1. fold h in H3.
    set (g := bf (S k)) in *. set (b1 := bf (S (S (S k)))).
    assert (Hd : d = b1 + h + 2) by apply bf_SS.
    assert (Hb : b1 = h + g + 2) by apply bf_SS.
    assert (Eg : bf (k+1) = g) by (unfold g; f_equal; lia).
    assert (Eh : bf (k+2) = h) by (unfold h; f_equal; lia).
    assert (Eb : bf (k+3) = b1) by (unfold b1; f_equal; lia).
    assert (Ed : bf (k+4) = d) by (unfold d; f_equal; lia).
    pose proof (b_x1_gt k A a PA) as P. rewrite Eh in P.
    replace (k+2) with (S (S k)) in P by lia.
    eapply evstep_trans; [apply P; lia|]. fold S_.
    assert (PA' : pos (S_ :: A)) by (constructor; [unfold S_; lia|assumption]).
    pose proof (b_M1_gt k (S_ :: A) (a - h) PA') as Q. rewrite Eb in Q.
    eapply chain; [apply Q; lia | reflexivity |].
    change (list_sum (S_ :: A)) with (S_ + list_sum A).
    replace (S_ + list_sum A + (a - h) - 1) with w2 by (unfold w2, S_; lia).
    replace (a - h - b1 - 1) with (a - d + 1) by lia.
    assert (PA'' : pos (w2 :: S_ :: A)) by (constructor; [unfold w2, S_; lia|exact PA']).
    pose proof (b_M2_mid k (w2 :: S_ :: A) (a - d + 1) PA'') as R. rewrite Ed, Eh, Eg in R.
    replace (k+1) with (S k) in R by lia.
    eapply chain; [apply R; lia | reflexivity |].
    change (list_sum (w2 :: S_ :: A)) with (w2 + (S_ + list_sum A)).
    replace (7 * (w2 + (S_ + list_sum A)) + 3 * d + h + 3 * (a - d + 1) - 9) with w3
      by (unfold w3; lia).
    replace (d + (a - d + 1)) with (a + 1) by lia.
    assert (PA3 : pos (w3 :: (w2 :: S_ :: A) ++ [a+1])).
    { constructor; [unfold w3; lia|]. apply pos_app; [exact PA''|repeat constructor; lia]. }
    eapply chain; [eapply (b_up (S k) _ _ PA3) | reflexivity |].
    + fold g. lia.
    + apply finish_eq.
      change (list_sum (w3 :: (w2 :: S_ :: A) ++ [a+1]))
        with (w3 + (w2 + (S_ + list_sum (A ++ [a+1])))).
      rewrite list_sum_app. cbn [list_sum fold_right app]. fold g.
      replace (g + 5 - g - 1) with 4 by lia.
      replace (w3 + (w2 + (S_ + (list_sum A + (a + 1 + O)))) + (g + 5) - 1)
        with (w3 + w2 + S_ + list_sum A + a + g + 5) by (unfold list_sum; lia).
      reflexivity.
  - intros k A a PA Ha. unfold G.
    pose proof (bf_3 k) as H3. pose proof (bf_pos k) as H1.
    set (h := bf (S (S k))) in *. set (d := bf (S (S (S (S k))))) in *.
    set (b1 := bf (S (S (S k)))).
    assert (Hd : d = b1 + h + 2) by apply bf_SS.
    assert (Hb : b1 = h + bf (S k) + 2) by apply bf_SS.
    assert (Eh : bf (k+2) = h) by (unfold h; f_equal; lia).
    assert (Eb : bf (k+3) = b1) by (unfold b1; f_equal; lia).
    assert (Ed : bf (k+4) = d) by (unfold d; f_equal; lia).
    pose proof (b_x1_gt k A a PA) as P. rewrite Eh in P.
    replace (k+2) with (S (S k)) in P by lia.
    eapply halts_evstep; [|apply P; lia].
    set (S_ := list_sum A + a).
    assert (PA' : pos (S_ :: A)) by (constructor; [unfold S_; lia|assumption]).
    pose proof (b_M1_gt k (S_ :: A) (a - h) PA') as Q. rewrite Eb in Q.
    eapply halts_evstep; [|apply Q; lia].
    apply b_M2_halt; [|rewrite Ed; lia].
    constructor; [change (list_sum (S_ :: A)) with (S_ + list_sum A); lia|exact PA'].
Qed.
