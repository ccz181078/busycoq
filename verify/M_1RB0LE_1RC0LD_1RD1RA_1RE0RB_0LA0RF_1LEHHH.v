(** Non-halting proof for BB(6) holdout 1RB0LE_1RC0LD_1RD1RA_1RE0RB_0LA0RF_1LE---.
    Mirrored and state-permuted sibling of 1RB---_0RC0LA_1LD0RB_1LE0RF_1LF1LC_1LB0LD;
    reuses the shared constructive closure in M_1RBHHH_0RC0LA_1LD0RB_1LE0RF_1LF1LC_1LB0LD. *)

From Coq Require Import String Bool List PeanoNat Lia.
From BusyCoq Require Import Individual62 M_1RBHHH_0RC0LA_1LD0RB_1LE0RF_1LF1LC_1LB0LD.
Import ListNotations.

Set Default Goal Selector "!".

Definition tm : TM :=
  Eval compute in (TM_from_str "1RB0LE_1RC0LD_1RD1RA_1RE0RB_0LA0RF_1LE---"%string).
Arguments tm _ : simpl never.

Module Proof73.

Import SOBC.
Open Scope nat_scope.

Local Notation src_tm := M_1RBHHH_0RC0LA_1LD0RB_1LE0RF_1LF1LC_1LB0LD.tm.

Definition isoPerm (q : Q) : Q :=
  match q with
  | A => C
  | B => D
  | C => E
  | D => F
  | E => B
  | F => A
  end.

Lemma valid : Perm (flip tm) src_tm isoPerm.
Proof.
  split;
  [ intros q s H; destruct q, s; cbv in H |- *; try discriminate; reflexivity
  | intros q s s' d q' H; destruct q, s; cbv in H |- *; inversion H; subst; reflexivity ].
Qed.

Definition u73 : W :=
  [false; true; false; true; false; true; false; true; false; true;
   false; true; false; true; false; true; false; true; false; true;
   false; true; true; false; false; true; false; true; false; true;
   false; false; false].

Definition b73 : W :=
  [false; false; false; false; false; false; false; false; false; false;
   true; true; false; false; false; true].

Definition x73 : Form := fQ (true :: true :: u73).

Definition h73 : nat := 63 * 2 ^ 11.
Definition a73 : nat := h73 - 1.

Lemma height73 : Sat u73 h73 b73.
Proof.
  pose proof (sat_p0 true (sat_p0 true (sat_p0 true (sat_p0 true (sat_p0 true
    (sat_p0 true (sat_p0 true (sat_p0 true (sat_p0 true (sat_p0 true
    (sat_p0 true (sat_p1 false (sat_p0 true (sat_p0 true (sat_p0 true
    (sat_p0 false sat_t0)))))))))))))))) as H.
  assert (Heq : 2 * (2 * (2 * (2 * (2 * (2 * (2 * (2 * (2 * (2 * (2 *
                (2 * (2 * (2 * (2 * (2 * 2)))) - 1))))))))))) = h73).
  { unfold h73. change (2 ^ 11) with 2048. lia. }
  rewrite Heq in H. exact H.
Qed.

Lemma fit73 : Fit b73 a73.
Proof.
  split.
  - exists [false; false; false; false; false; false; false; false; false; false;
            true; true; false; false; false].
    reflexivity.
  - intros t z Hp.
    pose proof (blk_run 3 blk_emp ltac:(lia)) as H1.
    pose proof (blk_run 0 H1 ltac:(change (2 ^ (3 + 1)) with 16; lia)) as H2.
    pose proof (blk_run 10 H2 ltac:(change (2 ^ (0 + 1)) with 2; change (2 ^ (3 + 1)) with 16; lia)) as Hq.
    destruct (Block_unique _ _ _ _ _ Hp Hq) as [-> _].
    unfold a73, h73, fN. simpl length.
    change (2 ^ 11) with 2048.
    change (2 ^ (10 + 1)) with 2048.
    change (2 ^ (0 + 1)) with 2.
    change (2 ^ (3 + 1)) with 16.
    change (2 ^ 16) with (64 * 1024).
    lia.
Qed.

Lemma target73_inv : Inv (fX a73 b73).
Proof.
  exists a73, b73. split; [reflexivity | split; [unfold a73, h73; change (2 ^ 11) with 2048; lia | exact fit73]].
Qed.

Lemma entry73 : (C;; 0inf {{0}} 0inf)%sym -[ src_tm ]->* render x73.
Proof.
  change (C;; 0inf {{0}} 0inf)%sym with (cconfig_to_config ([], [], 0%sym, C)).
  unfold x73. rewrite render_fQ_cconfig.
  apply cconfig_evstep_dec_spec with (n := 6 * 1000).
  vm_compute. reflexivity.
Qed.

Lemma nonhalt_src : ~ halts src_tm (isoPerm A;; (0inf {{0}} 0inf)%sym).
Proof.
  simpl isoPerm.
  eapply multistep_nonhalt; [exact entry73 |].
  destruct (stepX 0 u73 b73 h73 height73) as [Heq | Hrel].
  - change (fQ (us 0 (true :: true :: u73))) with x73 in Heq.
    change (0 + (h73 - 1)) with a73 in Heq.
    rewrite Heq. exact (inv_nonhalt _ target73_inv).
  - change (fQ (us 0 (true :: true :: u73))) with x73 in Hrel.
    change (0 + (h73 - 1)) with a73 in Hrel.
    eapply multistep_nonhalt; [apply progress_evstep; exact Hrel |].
    exact (inv_nonhalt _ target73_inv).
Qed.

End Proof73.

Theorem nonhalt : ~ halts tm c0.
Proof.
  intro H.
  apply (perm_nonhalt (flip tm) M_1RBHHH_0RC0LA_1LD0RB_1LE0RF_1LF1LC_1LB0LD.tm
           Proof73.isoPerm A (0inf {{0}} 0inf)%sym Proof73.valid Proof73.nonhalt_src).
  exact (flip_halts tm c0 H).
Qed.
