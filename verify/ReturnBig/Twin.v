(** The machine 1RB0RA_1LC0RA_0LD0LC_1RD1RE_1LF0LE_---0LB is the table of Return436.v
    started in F, mirrored. From F the blank tape gives the seed of Return436.v with one
    more 1 at the right end, so the same rules for returns apply. *)
Require Import NArith String.
From BusyCoq Require Import Individual62 ES_v3 Return436.
From Big Require Import ReturnBig.
Import TM436 TM436Big.
Definition tm' := Eval compute in (TM_from_str "1RB0RA_1LC0RA_0LD0LC_1RD1RE_1LF0LE_---0LB").
Definition ren q := match q with A => B | B => C | C => D | D => E | E => F | F => A end.
Lemma twin_perm : Perm (flip tm) tm' ren.
Proof.
  split; [intros q s H|intros q s w d q' H];
    destruct q, s; cbv in H |- *; inversion H; subst; reflexivity.
Qed.

Definition seed' := bseed (b1 bNil).
Lemma boot' : reaches (F;; tape0) (enter blank (T seed')).
Proof. esx. Qed.

Lemma twin_halts : halts tm (enter blank (T seed')) -> halts tm' c0.
Proof.
  intro H. apply (perm_halts _ _ _ F tape0 twin_perm).
  change (F;; tape0) with (flip_conf (F;; tape0)). apply flip_halts.
  eapply halts_evstep; [exact H|exact boot'].
Qed.
