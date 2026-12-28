(* 1RB1LC_1LA---_1LD0LA_1RE0LE_0RF1RE_1LB1RD never halts.

   The tape at a separator is a pair of stacks of blocks. The local rules on
   these stacks are those of google-deepmind/cryptids; BB6StackLadder.v closes
   them under a regular set of left stacks. *)
From BusyCoq Require Import Individual62 BB6StackLadder.
From Coq Require Import List PeanoNat Lia String PArith.
Import ListNotations.
Import StackLadder.
Close Scope sym.

Module M675.

Definition tm := Eval compute in
  (TM_from_str "1RB1LC_1LA---_1LD0LA_1RE0LE_0RF1RE_1LB1RD").

Notation "c -->* d" := (c -[tm]->* d) (at level 40).
Notation "c -->+ d" := (c -[tm]->+ d) (at level 40).

(* [a :: l] is [1^(a+1) 0] followed by [l], read away from the head. *)
Fixpoint stk (l : list nat) : side :=
  match l with
  | [] => const S0
  | a :: l' => [S1]^^(S a) *> S0 >> stk l'
  end.

Definition st (m : mode) : state :=
  match m with MB => B | MC => C | MD => D | ME => E end.

Definition cfg m l r : Q * tape := stk l {{st m}}> S0 >> stk r.

Lemma stk_bump l : stk (bump l) = S1 >> stk l.
Proof.
  destruct l as [|a l]; [|reflexivity].
  cbn. now rewrite <- const_unfold.
Qed.

Lemma stk_zeros k l :
  stk (repeat 0 k ++ l) = [S1; S0]^^k *> stk l.
Proof.
  induction k as [|k IH]; [reflexivity|].
  cbn [repeat app stk lpow]. rewrite IH. reflexivity.
Qed.

Lemma ones_comm k (l : side) : [S1]^^k *> S1 >> l = S1 >> [S1]^^k *> l.
Proof. induction k; cbn; congruence. Qed.

Lemma walk_right k : forall l r,
  l {{E}}> [S1]^^k *> r -->* [S1]^^k *> l {{E}}> r.
Proof.
  induction k as [|k IH]; intros l r; [apply evstep_refl|].
  cbn [lpow app Str_app]. step.
  eapply evstep_trans; [apply IH|].
  rewrite ones_comm. finish.
Qed.

Lemma walk_left k : forall l r,
  [S1]^^(2 * k) *> l <{{C}} stk r -->* l <{{C}} stk (repeat 0 k ++ r).
Proof.
  induction k as [|k IH]; intros l r; [apply evstep_refl|].
  replace (2 * S k) with (S (S (2 * k))) by lia.
  cbn [lpow app Str_app repeat].
  replace (0 :: repeat 0 k ++ r)%list with (repeat 0 k ++ 0 :: r)%list
    by (clear; induction k; cbn; congruence).
  eapply evstep_trans; [|apply IH].
  cbn [stk lpow app Str_app]. do 2 step. finish.
Qed.

Lemma ones_add a b (l : side) : [S1]^^a *> [S1]^^b *> l = [S1]^^(a + b) *> l.
Proof. now rewrite lpow_add, Str_app_assoc. Qed.

Lemma B_even l r k :
  cfg MB (2 * k :: l) r -->+ cfg MC l (repeat 0 k ++ bump (bump r)).
Proof.
  unfold cfg. cbn [st].
  eapply progress_evstep_trans with
    (c' := [S1]^^(2 * k) *> S0 >> stk l <{{C}} stk (bump (bump r))).
  - cbn [stk]. rewrite !stk_bump. cbn [lpow app Str_app].
    start_progress.
  - eapply evstep_trans; [apply walk_left|]. finish.
Qed.

Lemma B_odd l r k :
  cfg MB (S (2 * k) :: l) r -->+ cfg MB (bump l) (repeat 0 k ++ bump (bump r)).
Proof.
  unfold cfg. cbn [st].
  eapply progress_evstep_trans with
    (c' := [S1]^^(2 * k) *> S1 >> S0 >> stk l <{{C}} stk (bump (bump r))).
  - cbn [stk]. rewrite !stk_bump. cbn [lpow app Str_app].
    rewrite ones_comm. start_progress.
  - eapply evstep_trans; [apply walk_left|].
    rewrite stk_bump. do 2 step. finish.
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
    (c' := [S1]^^1 *> const S0 {{E}}> [S1]^^(S d) *> S0 >> stk r).
  - cbn [lpow app Str_app]. start_progress.
  - eapply evstep_trans; [apply (walk_right (S d))|].
    replace (S (S d)) with (S d + 1) by lia.
    rewrite <- const_unfold, <- ones_add. apply evstep_refl.
Qed.

Lemma D_cons l r a d :
  cfg MD (a :: l) (d :: r) -->+ cfg ME (S (S (a + d)) :: l) r.
Proof.
  unfold cfg. cbn [st stk].
  eapply progress_evstep_trans with
    (c' := [S1]^^1 *> [S1]^^(S a) *> S0 >> stk l {{E}}>
           [S1]^^(S d) *> S0 >> stk r).
  - cbn [lpow app Str_app]. start_progress.
  - eapply evstep_trans; [apply (walk_right (S d))|].
    replace (S (S (S (a + d)))) with (S d + 1 + S a) by lia.
    rewrite <- !ones_add. apply evstep_refl.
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

Lemma init : c0 -->* cfg MB [0] [].
Proof.
  unfold cfg. cbn [st stk lpow app Str_app]. rewrite <- const_unfold.
  execute.
Qed.

Theorem nonhalt : ~ halts tm c0.
Proof.
  apply (nonhalt_from tm cfg B_even B_odd C_nil C_zero C_succ D_nil D_nil_cons
           D_cons E_nil E_zero E_one E_two (MB, [0], []) 2431%positive init).
  vm_compute. reflexivity.
Qed.

End M675.
Print Assumptions M675.nonhalt.
