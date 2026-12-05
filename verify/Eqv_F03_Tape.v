(** * F03 pair: tape lemmas shared by both machines *)

From BusyCoq Require Import Individual62.
Require Import List Lia PeanoNat Bool String.
Import ListNotations.

Module F03T.

Definition tm := Eval compute in (TM_from_str "1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0RB---"%string).
Definition tm' := Eval compute in (TM_from_str "1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RC---"%string).
Definition machine (b:bool) := if b then tm' else tm.

Local Open Scope nat_scope.

Lemma walkC0 b k l r:
  [S1]^^k *> l <{{C}} r -[ machine b ]->* l <{{C}} [S0]^^k *> r.
Proof.
  gen l r. induction k as [|k IH]; intros l r; [finish|].
  cbn [lpow app Str_app].
  destruct b; (eapply evstep_step; [prove_step|]); simpl_tape;
  (eapply evstep_trans; [apply IH|]); rewrite lpow_shift1; finish.
Qed.


Lemma shiftD b k l r:
  [S1]^^k *> l <{{D}} S0 >> r -[ machine b ]->* l <{{D}} S0 >> [S1]^^k *> r.
Proof.
  gen l r. induction k as [|k IH]; intros l r; [finish|].
  cbn [lpow app Str_app].
  destruct b; do 3 (eapply evstep_step; [prove_step|]; simpl_tape);
  (eapply evstep_trans; [apply IH|]); rewrite lpow_shift1; finish.
Qed.

Lemma walkPairsB b q l r:
  l {{B}}> [S1;S1]^^q *> r -[ machine b ]->* [S0;S1]^^q *> l {{B}}> r.
Proof.
  gen l r. induction q as [|q IH]; intros l r; [finish|].
  cbn [lpow app Str_app].
  destruct b; do 2 (eapply evstep_step; [prove_step|]; simpl_tape);
  (eapply evstep_trans; [apply (IH (S0 >> S1 >> l))|]);
  apply evstep_refl'; change (S0 >> S1 >> l) with ([S0;S1] *> l); rewrite lpow_shift'; reflexivity.
Qed.

Lemma walkW001 b k l r:
  l {{E}}> [S0;S0;S1]^^k *> r -[ machine b ]->* [S1;S1;S1]^^k *> l {{E}}> r.
Proof.
  gen l r. induction k as [|k IH]; intros l r; [finish|].
  cbn [lpow app Str_app].
  destruct b; do 3 (eapply evstep_step; [prove_step|]; simpl_tape);
  (eapply evstep_trans; [apply (IH (S1 >> S1 >> S1 >> l))|]);
  apply evstep_refl'; change (S1 >> S1 >> S1 >> l) with ([S1;S1;S1] *> l); rewrite lpow_shift'; reflexivity.
Qed.

End F03T.
