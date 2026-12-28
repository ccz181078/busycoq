(* TM28 in its original mirror. B of TM27 maps to its initial A. *)
From BusyCoq Require Import Individual62 Permute Fast14 Helper.
From Coq Require Import NArith String.
Import TM14.
Open Scope sym.

Module TM28.
Definition tm := Eval compute in (TM_from_str "1LB0RC_1RA1LD_1RA0RC_0LE---_0LF1LF_0LA0RB").
Definition rename q := match q with A=>C | B=>A | C=>B | _=>q end.
Lemma same_table : Perm TM14.tm tm rename.
Proof.
  split.
  - intros q b; destruct q,b; cbn; congruence.
  - intros q b w d q' H; destruct q,b; cbn in H; try discriminate;
      inversion H; subst; reflexivity.
Qed.

Lemma from_B n : N.iter n (batch 1000) (Go (Slow R B) Blank Blank) = Stop ->
  halts tm c0.
Proof.
  intro H. apply (@perm_halts TM14.tm tm rename B (0inf {{S0}} 0inf) same_table).
  assert (K:forall c, safe (N.iter n (batch 1000) c) -> safe c).
  { clear H. induction n using N.peano_ind; intro c; [trivial|].
    rewrite N.iter_succ. intro T. apply IHn,(batch_ok 1000),T. }
  apply (K (Go (Slow R B) Blank Blank)). rewrite H. exact I.
Qed.

Theorem halt : halts tm c0.
Proof. apply (from_B 50000000%N). native_check_eq. Time Qed.
End TM28.
Print Assumptions TM28.halt.
