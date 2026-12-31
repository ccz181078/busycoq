From BusyCoq Require Import Individual62 W28Defs.
From BusyCoq Require Eqv_v3.

Local Ltac cmp := split;
  [intros q s h; destruct q,s; cbv in h |- *; congruence
  |intros q s w d q' h; destruct q,s; cbv in h |- *; inversion h; subst; reflexivity].

Lemma mirror tm1 tm2 :
  Perm (flip tm1) tm2 (fun q => q) -> halts tm1 c0 -> halts tm2 c0.
Proof.
  intros P H. exact (perm_halts _ _ _ A tape0 P (flip_halts _ _ H)).
Qed.

Lemma mirror_iff tm1 tm2 :
  Perm (flip tm1) tm2 (fun q => q) -> Perm (flip tm2) tm1 (fun q => q) ->
  halts tm1 c0 <-> halts tm2 c0.
Proof.
  intros P Q. split; apply mirror; assumption.
Qed.

Lemma halts_W28 : halts W28 c0 <-> halts Eqv_v3.TM408.tm' c0.
Proof. apply mirror_iff; cmp. Qed.

Lemma halts_W28_2 : halts W28_2 c0 <-> halts Eqv_v3.TM408.tm c0.
Proof. apply mirror_iff; cmp. Qed.

Lemma halts_W28_2' : halts W28_2 c0 <-> halts Eqv_v3.TM407.tm' c0.
Proof. apply mirror_iff; cmp. Qed.

Lemma halts_W28_3 : halts W28_3 c0 <-> halts Eqv_v3.TM407.tm c0.
Proof. apply mirror_iff; cmp. Qed.

Theorem eqv_W28_2 : halts W28_2 c0 <-> halts W28 c0.
Proof.
  rewrite halts_W28_2, halts_W28. exact Eqv_v3.TM408.eqv.
Qed.

Theorem eqv_W28_3 : halts W28_3 c0 <-> halts W28_2 c0.
Proof.
  rewrite halts_W28_3, halts_W28_2'. exact Eqv_v3.TM407.eqv.
Qed.
