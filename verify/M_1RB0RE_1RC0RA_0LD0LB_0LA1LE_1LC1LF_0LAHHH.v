(* PR #49: one accelerated RLE semantics for both stack-equivalent machines. *)

From BusyCoq Require Import Individual62 PR49Shared.
From Coq Require Import Lia ZifyNat ZifyN NArith PeanoNat Bool String Lists.Streams List.
Import ListNotations.

Open Scope list.
Open Scope sym.

Open Scope N_scope.

Definition tm := Eval compute in (TM_from_str "1RB0RE_1RC0RA_0LD0LB_0LA1LE_1LC1LF_0LA---").

Local Notation "c --> c'" := (c -[ tm ]-> c')   (at level 40).
Local Notation "c -->* c'" := (c -[ tm ]->* c') (at level 40).
Local Notation "c -->+ c'" := (c -[ tm ]->+ c') (at level 40).

Definition cfg_BR (L R : list N) : Q * tape :=
  encLeft1 L {{B}}> encRight1 R.

Definition cfg_C (L R : list N) : Q * tape :=
  C;; encLeft1 L {{0%sym}} encRight1 R.

Definition cfg_B (L R : list N) : Q * tape :=
  B;; encLeft1 L {{0%sym}} encRight1 R.

Definition cfg_DR0 (L R : list N) : Q * tape :=
  D;; encLeft1 L {{0%sym}} (0%sym >> encRight1 R).

Definition cfg_Halt (l r : side) : Q * tape :=
  F;; l {{1%sym}} r.

Lemma init_reaches_stack : c0 -->+ cfg_B [0] [].
Proof.
  unfold c0, cfg_B; rewrite encLeft_zero; simpl; start_progress.
Qed.

Lemma rule_B_nil (L : list N) :
  cfg_B L [] -->+ cfg_C (bumpHead L) [].
Proof.
  unfold cfg_B, cfg_C; rewrite <- encLeft_cons_one; simpl; start_progress.
Qed.

Lemma rule_B_zero (L R : list N) :
  cfg_B L (0 :: R) -->+ cfg_B (0 :: L) R.
Proof.
  unfold cfg_B; rewrite encRight_zero, encLeft_zero; simpl; start_progress.
Qed.

Lemma rule_B_succ (d : N) (L R : list N) :
  cfg_B L ((d + 1) :: R) -->+ cfg_BR L (0 :: d :: R).
Proof.
  unfold cfg_B, cfg_BR.
  rewrite encRight_add_one, (encRight_zero (d :: R)), (encRight_cons_tail d R).
  simpl; start_progress.
Qed.

Lemma rule_BR_nil (L : list N) :
  cfg_BR L [] -->+ cfg_C (bumpHead L) [].
Proof.
  exact (rule_B_nil L).
Qed.

Lemma rule_BR_zero (L R : list N) :
  cfg_BR L (0 :: R) -->+ cfg_BR (0 :: L) R.
Proof.
  unfold cfg_BR; rewrite encRight_zero, encLeft_zero; simpl; start_progress.
Qed.

Lemma rule_BR_one (L R : list N) :
  cfg_BR L (1 :: R) -->+ cfg_DR0 L (bumpHead R).
Proof.
  unfold cfg_BR, cfg_DR0; rewrite encRight_one, <- encRight_cons_one; simpl; start_progress.
Qed.

Lemma rule_BR_add_two (d : N) (L R : list N) :
  cfg_BR L ((d + 2) :: R) -->+ cfg_B (bumpHead L) (d :: R).
Proof.
  unfold cfg_BR, cfg_B.
  rewrite encRight_add_two, (encRight_cons_tail d R), <- encLeft_cons_one.
  simpl; start_progress.
Qed.

Lemma rule_DR0_nil (R : list N) :
  cfg_DR0 [] R -->+ cfg_C [1] R.
Proof.
  unfold cfg_DR0, cfg_C; simpl; start_progress.
Qed.

Lemma rule_DR0_zero (L R : list N) :
  cfg_DR0 (0 :: L) R -->+ cfg_DR0 L (0 :: R).
Proof.
  unfold cfg_DR0; rewrite encLeft_zero, encRight_zero; simpl; start_progress.
Qed.

Lemma rule_DR0_succ (a : N) (L R : list N) :
  cfg_DR0 ((a + 1) :: L) R -->+ cfg_C (a :: L) (0 :: R).
Proof.
  unfold cfg_DR0, cfg_C; rewrite encLeft_add_one, encRight_zero; simpl; start_progress.
Qed.

Lemma rule_C_nil (R : list N) :
  cfg_C [] R -->+ cfg_DR0 [] R.
Proof.
  unfold cfg_C, cfg_DR0; simpl; start_progress.
Qed.

Lemma rule_C_zero_nil (R : list N) :
  cfg_C [0] R -->+ cfg_C [] (1 :: R).
Proof.
  unfold cfg_C; rewrite encLeft_zero, encRight_one; simpl; start_progress.
Qed.

Lemma rule_C_zero_zero (L R : list N) :
  cfg_C (0 :: 0 :: L) R -->+ cfg_C (bumpHead L) (1 :: R).
Proof.
  unfold cfg_C.
  rewrite (encLeft_zero (0 :: L)), (encLeft_zero L), encRight_one, <- encLeft_cons_one.
  simpl; start_progress.
Qed.

Lemma rule_C_zero_one (L R : list N) :
  cfg_C (0 :: 1 :: L) R -->+ cfg_C (bumpHead (bumpHead L)) (0 :: bumpHead R).
Proof.
  unfold cfg_C.
  rewrite (encLeft_zero (1 :: L)), (encLeft_one L), (encRight_zero (bumpHead R)).
  rewrite <- !encLeft_cons_one.
  simpl; start_progress.
Qed.

Lemma rule_C_zero_add_two (a : N) (L R : list N) :
  cfg_C (0 :: (a + 2) :: L) R -->+ cfg_BR (a :: L) (0 :: 1 :: R).
Proof.
  unfold cfg_C, cfg_BR.
  rewrite (encLeft_zero ((a + 2) :: L)), encLeft_add_two.
  rewrite (encRight_zero (1 :: R)), encRight_one.
  simpl; start_progress.
Qed.

Lemma rule_C_one_nil (R : list N) :
  cfg_C [1] R -->+ cfg_B [0] (1 :: R).
Proof.
  unfold cfg_C, cfg_B; rewrite (encLeft_one []), (encLeft_zero []), encRight_one.
  simpl; start_progress.
Qed.

Lemma rule_C_one_zero (L R : list N) :
  cfg_C (1 :: 0 :: L) R -->+ cfg_DR0 L (2 :: R).
Proof.
  unfold cfg_C, cfg_DR0; rewrite (encLeft_one (0 :: L)), (encLeft_zero L), encRight_two.
  simpl; start_progress.
Qed.

Lemma rule_C_one_succ (a : N) (L R : list N) :
  cfg_C (1 :: (a + 1) :: L) R -->+ cfg_C (a :: L) (2 :: R).
Proof.
  unfold cfg_C; rewrite (encLeft_one ((a + 1) :: L)), encLeft_add_one, encRight_two.
  simpl; start_progress.
Qed.

Lemma rule_C_add_two_step (a : N) (L R : list N) :
  cfg_C ((a + 2) :: L) R -->+ cfg_Halt (encTailL a L) (1%sym >> 1%sym >> 0%sym >> encRight1 R).
Proof.
  unfold cfg_C, cfg_Halt; rewrite encLeft_add_two, (encLeft_cons_tail a L).
  simpl; start_progress.
Qed.

Lemma rule_C_add_two_halt (a : N) (L R : list N) :
  halts tm (cfg_C ((a + 2) :: L) R).
Proof.
  eapply halts_evstep; [| apply pev, rule_C_add_two_step].
  apply halted_halts. reflexivity.
Qed.

Lemma stack_rules : StackRules tm cfg_BR cfg_C cfg_B cfg_DR0.
Proof.
  constructor.
  - exact rule_B_nil.
  - exact rule_B_zero.
  - exact rule_B_succ.
  - exact rule_BR_nil.
  - exact rule_BR_zero.
  - exact rule_BR_one.
  - exact rule_BR_add_two.
  - exact rule_DR0_nil.
  - exact rule_DR0_zero.
  - exact rule_DR0_succ.
  - exact rule_C_nil.
  - exact rule_C_zero_nil.
  - exact rule_C_zero_zero.
  - exact rule_C_zero_one.
  - exact rule_C_zero_add_two.
  - exact rule_C_one_nil.
  - exact rule_C_one_zero.
  - exact rule_C_one_succ.
  - exact rule_C_add_two_halt.
Qed.

Definition ckpt0 : RleFullState := mkRleState SM_B (LS_raw [IT_z 1]) [] false.

Lemma run_ckpt0 : runChunks 19%nat 500%nat ckpt0 = true.
Proof.
  vm_compute. reflexivity.
Qed.

Lemma reach_0 : StateHalts tm cfg_BR cfg_C cfg_B cfg_DR0 ckpt0.
Proof.
  exact (runChunks_halts tm cfg_BR cfg_C cfg_B cfg_DR0 stack_rules 19%nat 500%nat ckpt0 run_ckpt0).
Qed.

Lemma halt : halts tm c0.
Proof.
  destruct reach_0 as [hfalse | hcan]; [discriminate |].
  eapply halts_evstep; [exact hcan | exact (pev tm init_reaches_stack)].
Qed.
