(* 1RB0RF_1LC0RC_0LD1LC_1RE1LB_1RF---_1LE1RA never halts.

   The tape at a separator is a pair of stacks of blocks. The local rules on
   these stacks are those of google-deepmind/cryptids. With the two stacks
   exchanged they are the rules of BB6StackLadder.v, which closes them under a
   regular set of stacks. *)
From BusyCoq Require Import Individual62 BB6StackLadder.
From Coq Require Import List PeanoNat Lia String PArith.
Import ListNotations.
Import StackLadder.
Close Scope sym.

Module M250.

Definition tm := Eval compute in
  (TM_from_str "1RB0RF_1LC0RC_0LD1LC_1RE1LB_1RF---_1LE1RA").

Notation "c -->* d" := (c -[tm]->* d) (at level 40).
Notation "c -->+ d" := (c -[tm]->+ d) (at level 40).

(* [a :: l] is [1^(a+1) 0] followed by [l], read away from the head. *)
Fixpoint stk (l : list nat) : side :=
  match l with
  | [] => const S0
  | a :: l' => [S1]^^(S a) *> S0 >> stk l'
  end.

(* The mode [MB] of BB6StackLadder.v is the state [E] here, and so on. *)
Definition st (m : mode) : state :=
  match m with MB => E | MC => A | MD => B | ME => C end.

Definition cfg m l r : Q * tape := stk r {{st m}}> S0 >> stk l.

Lemma stk_bump l : stk (bump l) = S1 >> stk l.
Proof.
  destruct l as [|a l]; [|reflexivity].
  cbn. now rewrite <- const_unfold.
Qed.

Lemma ones_comm k (l : side) : [S1]^^k *> S1 >> l = S1 >> [S1]^^k *> l.
Proof. induction k; cbn; congruence. Qed.

Lemma ones_add a b (l : side) : [S1]^^a *> [S1]^^b *> l = [S1]^^(a + b) *> l.
Proof. now rewrite lpow_add, Str_app_assoc. Qed.

Lemma walk_right k : forall l r,
  stk l {{A}}> [S1]^^(2 * k) *> r -->* stk (repeat 0 k ++ l) {{A}}> r.
Proof.
  induction k as [|k IH]; intros l r; [apply evstep_refl|].
  replace (2 * S k) with (S (S (2 * k))) by lia.
  cbn [lpow app Str_app repeat].
  replace (0 :: repeat 0 k ++ l)%list with (repeat 0 k ++ 0 :: l)%list
    by (clear; induction k; cbn; congruence).
  eapply evstep_trans; [|apply IH].
  cbn [stk lpow app Str_app]. do 2 step. finish.
Qed.

Lemma walk_left k : forall l r,
  [S1]^^k *> l <{{C}} r -->* l <{{C}} [S1]^^k *> r.
Proof.
  induction k as [|k IH]; intros l r; [apply evstep_refl|].
  cbn [lpow app Str_app]. step.
  eapply evstep_trans; [apply IH|].
  rewrite ones_comm. finish.
Qed.

Lemma B_even l r k :
  cfg MB (2 * k :: l) r -->+ cfg MC l (repeat 0 k ++ bump (bump r)).
Proof.
  unfold cfg. cbn [st].
  eapply progress_evstep_trans with
    (c' := stk (bump (bump r)) {{A}}> [S1]^^(2 * k) *> S0 >> stk l).
  - cbn [stk]. rewrite !stk_bump. cbn [lpow app Str_app]. start_progress.
  - apply walk_right.
Qed.

Lemma B_odd l r k :
  cfg MB (S (2 * k) :: l) r -->+ cfg MB (bump l) (repeat 0 k ++ bump (bump r)).
Proof.
  unfold cfg. cbn [st].
  eapply progress_evstep_trans with
    (c' := stk (bump (bump r)) {{A}}> [S1]^^(2 * k) *> S1 >> S0 >> stk l).
  - cbn [stk]. rewrite !stk_bump. cbn [lpow app Str_app].
    rewrite ones_comm. start_progress.
  - eapply evstep_trans; [apply walk_right|].
    rewrite (stk_bump l). do 2 step. finish.
Qed.

Lemma C_nil r : cfg MC [] r -->+ cfg MD [] (bump r).
Proof. unfold cfg. cbn [st stk]. rewrite stk_bump. start_progress. Qed.

Lemma C_zero l r : cfg MC (0 :: l) r -->+ cfg MB l (bump (bump r)).
Proof. unfold cfg. cbn [st stk lpow app Str_app]. rewrite !stk_bump. start_progress. Qed.

Lemma C_succ l r a : cfg MC (S a :: l) r -->+ cfg ME (a :: l) (bump r).
Proof. unfold cfg. cbn [st stk lpow app Str_app]. rewrite stk_bump. start_progress. Qed.

Lemma D_nil l : cfg MD l [] -->+ cfg ME (bump l) [].
Proof. unfold cfg. cbn [st stk]. rewrite stk_bump. start_progress. Qed.

Lemma D_nil_cons r d : cfg MD [] (d :: r) -->+ cfg ME [S d] r.
Proof.
  unfold cfg. cbn [st stk].
  eapply progress_evstep_trans with
    (c' := [S1]^^(S d) *> S0 >> stk r <{{C}} S1 >> const S0).
  - cbn [lpow app Str_app]. start_progress.
  - eapply evstep_trans; [apply (walk_left (S d))|].
    rewrite ones_comm, <- const_unfold. apply evstep_refl.
Qed.

Lemma D_cons l r a d :
  cfg MD (a :: l) (d :: r) -->+ cfg ME (S (S (a + d)) :: l) r.
Proof.
  unfold cfg. cbn [st stk].
  eapply progress_evstep_trans with
    (c' := [S1]^^(S d) *> S0 >> stk r <{{C}} S1 >> [S1]^^(S a) *> S0 >> stk l).
  - cbn [lpow app Str_app]. start_progress.
  - eapply evstep_trans; [apply (walk_left (S d))|].
    rewrite ones_comm, ones_add.
    replace (S d + S a) with (S (S (a + d))) by lia. apply evstep_refl.
Qed.

Lemma E_nil l : cfg ME l [] -->+ cfg MB l [0].
Proof.
  unfold cfg. cbn [st stk lpow app Str_app]. rewrite <- const_unfold.
  start_progress.
Qed.

Lemma E_zero l r : cfg ME l (0 :: r) -->+ cfg MD (0 :: l) r.
Proof. unfold cfg. cbn [st stk lpow app Str_app]. start_progress. Qed.

Lemma E_one l r : cfg ME l (1 :: r) -->+ cfg MB (0 :: l) (bump r).
Proof. unfold cfg. cbn [st stk lpow app Str_app]. rewrite stk_bump. start_progress. Qed.

Lemma E_two l r d : cfg ME l (S (S d) :: r) -->+ cfg ME (0 :: l) (d :: r).
Proof. unfold cfg. cbn [st stk lpow app Str_app]. start_progress. Qed.

Lemma init : c0 -->* cfg MD [] [0].
Proof.
  unfold cfg. cbn [st stk lpow app Str_app]. rewrite <- const_unfold.
  execute.
Qed.

Theorem nonhalt : ~ halts tm c0.
Proof.
  apply (nonhalt_from tm cfg B_even B_odd C_nil C_zero C_succ D_nil D_nil_cons
           D_cons E_nil E_zero E_one E_two (MD, [], [0]) 5467%positive init).
  vm_compute. reflexivity.
Qed.

End M250.
Print Assumptions M250.nonhalt.
