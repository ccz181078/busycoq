(** Non-halting proof for BB(6) holdout 1RB0LC_1RC1RE_1RD0RA_0LE0RF_1RA0LD_1LD---.
    Mirrored and state-permuted sibling of 1RB---_0RC0LA_1LD0RB_1LE0RF_1LF1LC_1LB0LD;
    reuses the shared constructive closure in M_1RBHHH_0RC0LA_1LD0RB_1LE0RF_1LF1LC_1LB0LD. *)

From Coq Require Import String Bool List PeanoNat Lia.
From BusyCoq Require Import Individual62 M_1RBHHH_0RC0LA_1LD0RB_1LE0RF_1LF1LC_1LB0LD.
Import ListNotations.

Set Default Goal Selector "!".

Definition tm : TM :=
  Eval compute in (TM_from_str "1RB0LC_1RC1RE_1RD0RA_0LE0RF_1RA0LD_1LD---"%string).
Arguments tm _ : simpl never.

Module Proof348.

Import SOBC.
Open Scope nat_scope.

Local Notation src_tm := M_1RBHHH_0RC0LA_1LD0RB_1LE0RF_1LF1LC_1LB0LD.tm.

Definition isoPerm (q : Q) : Q :=
  match q with
  | A => D
  | B => E
  | C => F
  | D => B
  | E => C
  | F => A
  end.

Lemma valid : Perm (flip tm) src_tm isoPerm.
Proof.
  split;
  [ intros q s H; destruct q, s; cbv in H |- *; try discriminate; reflexivity
  | intros q s s' d q' H; destruct q, s; cbv in H |- *; inversion H; subst; reflexivity ].
Qed.

Definition x348 : Form := fX 7 [true].

Lemma x348_inv : Inv x348.
Proof.
  exists 7, [true]. split; [reflexivity | split; [lia | apply oneFit; lia]].
Qed.

Lemma entry348 : (D;; 0inf {{0}} 0inf)%sym -[ src_tm ]->* render x348.
Proof.
  change (D;; 0inf {{0}} 0inf)%sym with (cconfig_to_config ([], [], 0%sym, D)).
  unfold x348, fX; simpl us; simpl wI.
  rewrite render_fQ_cconfig.
  apply cconfig_evstep_dec_spec with (n := 1500).
  vm_compute. reflexivity.
Qed.

Lemma nonhalt_src : ~ halts src_tm (isoPerm A;; (0inf {{0}} 0inf)%sym).
Proof.
  simpl isoPerm.
  eapply multistep_nonhalt; [exact entry348 | exact (inv_nonhalt x348 x348_inv)].
Qed.

End Proof348.

Theorem nonhalt : ~ halts tm c0.
Proof.
  intro H.
  apply (perm_nonhalt (flip tm) M_1RBHHH_0RC0LA_1LD0RB_1LE0RF_1LF1LC_1LB0LD.tm
           Proof348.isoPerm A (0inf {{0}} 0inf)%sym Proof348.valid Proof348.nonhalt_src).
  exact (flip_halts tm c0 H).
Qed.
