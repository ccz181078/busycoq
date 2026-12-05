(** * 1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0RB--- halts iff
      1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RC---

    The two machines differ only in F0.  Both run the abstract system
    [F03D.stepMacro1] (Eqv_F03_Sound), whose invariant [F03D.valid] holds at
    the start state and is preserved by every step (Eqv_F03_Pres), stopping
    only at E facing 011, a halt of both machines.  [halts_iff] (TM.v) then
    ties both machines to the same iteration of [stepMacro1].

    The abstract system and its invariant are a port of Google DeepMind's
    word-run reduction for 1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0RB---
    (cryptids PR 61, Apache 2.0). *)

From BusyCoq Require Import Individual62.
From BusyCoq Require Import Eqv_F03_Defs Eqv_F03_Tape Eqv_F03_Sound Eqv_F03_Pres.
Require Import List.
Import ListNotations.

Module F03.

Import F03D F03T F03S F03P.

Lemma valid_s0 : valid s0.
Proof.
  unfold valid, s0; cbn [LL RR md].
  split; [cbn; split; [discriminate|exact I]|]. split; [cbn; intro; reflexivity|].
  split; [cbn; discriminate|]. exists 64. vm_compute. reflexivity.
Qed.

Lemma Hpres s s' : valid s -> stepMacro1 s = Some s' -> valid s'.
Proof.
  intros H E. destruct (valid_step s H) as [(Hm & d & rest & Hr)|(s'' & E' & H')].
  - (* E facing 011 has no step *)
    destruct s as [m L R]; cbn [md RR] in Hm, Hr. subst m R. discriminate.
  - congruence.
Qed.

Lemma Hstuck s : valid s -> stepMacro1 s = None ->
  md s = ER /\ exists d rest, RR s = (D011, d) :: rest.
Proof.
  intros H E. destruct (valid_step s H) as [Hs|(s' & E' & _)]; [exact Hs|congruence].
Qed.

Lemma eqv_model b : halts (machine b) c0 <-> iter_halts stepMacro1 s0.
Proof.
  rewrite (halts_evstep_iff _ _ (to_config s0) (start_runs b)).
  apply (halts_iff _ _ s0 stepMacro1 to_config valid).
  - apply step_hyp; [exact Hpres|exact Hstuck].
  - exact valid_s0.
Qed.

Theorem eqv : halts tm c0 <-> halts tm' c0.
Proof.
  pose proof (eqv_model false) as H0. pose proof (eqv_model true) as H1.
  cbn [machine] in H0, H1. tauto.
Qed.

End F03.

Print Assumptions F03.eqv.
