(* 1RB1LD_0LC0RA_1RA1LC_1RE0LC_---1RF_0RD0RB (bbchallenge id 726) never halts.

   The tape is a row of runs of ones with single zeros between them; on the right it ends
   with a tail of runs of length 1.  The machine can only halt when that tail is used up.

   1. BB6TailRuns: the machine on rows of runs.  One step of [rstep] is one or more steps
      of the machine, and [rstep] has a result unless the tail is used up.
   2. BB6TailWindows, BB6TailWindowsSound, BB6TailWindowsGen, BB6TailBound: a set of
      windows of four neighbouring runs that no pass of the head leaves.  It is computed
      here and checked by [closed].  All that is used of it later: no run is longer than 21.
   3. BB6TailClaims: a claim (M, rs, l) says that the runs next to the tail are rs, that
      the run left of them has its length in M, and that the tail has lost at most l runs.
      A claim is followed through every way in which the head can come back to these
      runs, until the head leaves the known part of the tape again.
   4. BB6TailSearch: a search for a set of claims in which every claim that follows from
      a member is covered by a member.  Its table is only a help: every answer of the
      table is checked again on the claims themselves.
   5. Here: the windows are closed, the search ends, and the configuration after 17,836
      steps of [rstep] has a tail of 100 runs, more than any claim loses.

   The claims, and the way a long claim is cut, follow the Lean proof of this machine in
   https://github.com/fractal-geometry-explorer/busy-beaver-explorer (holdouts/, 26 December 2026).
   The window set, the run-level model and the search in Coq are new.

   To check:  ulimit -s unlimited;
              coqc -q -Q . BusyCoq -Q BigInt BigInt M_1RB1LD_0LC0RA_1RA1LC_1RE0LC_HHH1RF_0RD0RB.v
   after the seven BB6Tail*.v files.  [search_run_true] runs the search with native_compute:
   about 106 million claims.  Set OCAMLRUNPARAM='o=10,s=32M' to keep the memory near 6.5 GB. *)
From BusyCoq Require Import Individual62.
From Coq Require Import String Lia List Bool Arith PeanoNat PArith.
From BusyCoq Require Import BB6TailRuns BB6TailWindows BB6TailWindowsSound BB6TailWindowsGen BB6TailClaims BB6TailBound BB6TailSearch.
Import ListNotations.
Import M726 I726 S726 G726 C726 B726.
Close Scope sym.
Local Open Scope nat_scope.

Module F726.

Definition N : nat := 100.
Definition A : tr := fst AZ726.
Definition Z : tr := snd AZ726.

Lemma base_reach : rsteps 17836 (RB 1 [] [] 0) = Some base726.
Proof. vm_compute. reflexivity. Qed.

Lemma checks : closed A Z && chkA A && chkZ Z && wins_ok A (word base726) = true.
Proof. vm_cast_no_check (eq_refl true). Qed.

Lemma closedAZ : closed A Z = true.
Proof.
  destruct (andb_prop _ _ checks) as [H123 H4]. destruct (andb_prop _ _ H123) as [H12 H3].
  destruct (andb_prop _ _ H12) as [H1 H2]. exact H1.
Qed.
Lemma chkA_ok : chkA A = true.
Proof.
  destruct (andb_prop _ _ checks) as [H123 H4]. destruct (andb_prop _ _ H123) as [H12 H3].
  destruct (andb_prop _ _ H12) as [H1 H2]. exact H2.
Qed.
Lemma chkZ_ok : chkZ Z = true.
Proof.
  destruct (andb_prop _ _ checks) as [H123 H4]. destruct (andb_prop _ _ H123) as [H12 H3]. exact H3.
Qed.
Lemma base_wins : wins_ok A (word base726) = true.
Proof. destruct (andb_prop _ _ checks) as [H123 H4]. exact H4. Qed.

Definition Good := B726.Good A Z.

Lemma base_good : Good base726.
Proof.
  split.
  - exists 0. apply wins_ok_Wd. exact base_wins.
  - constructor.
Qed.

(* the search *)
Definition fuel : nat := Pos.iter S O 1048576%positive.
Global Opaque fuel.
(* The search is a function of a unit, so that the compiled code does not keep the first
   table (and with it every later change of the table) for the whole computation. *)
Definition search_run (u : unit) (n : positive) : bool :=
  T726.done (Pos.iter (T726.body N fuel 40 5) (T726.init u) n).

Lemma search_run_eq u n :
  T726.done (Pos.iter (T726.body N fuel 40 5) (T726.init u) n) = search_run u n.
Proof. reflexivity. Qed.

Lemma search_run_true : search_run tt 268435456%positive = true.
Proof. native_cast_no_check (eq_refl true). Qed.

Lemma final_done :
  T726.done (Pos.iter (T726.body N fuel 40 5) (T726.init tt) 268435456%positive) = true.
Proof. rewrite (search_run_eq tt 268435456%positive). exact search_run_true. Qed.

Theorem nonhalt : ~ halts tm c0.
Proof.
  destruct (T726.search_closed N fuel 40 5 (T726.init tt) 268435456%positive
              (T726.init_inv N fuel) final_done) as (F & HFr & HFc).
  apply (multistep_nonhalt _ _ (conf base726)).
  - eapply evstep_trans; [apply start_conf | apply (rsteps_sound _ _ _ base_reach)].
  - apply progress_nonhalt with
      (P := fun tc => exists c, tc = conf c /\ exists c', reach c c' /\ InvF N Good F c').
    + intros tc (c & -> & c' & [k Hk] & Hinv). destruct k as [|k].
      * inversion Hk; subst c'.
        destruct (closed_step N Good (B726.Good_step A Z closedAZ) (B726.Good_J A Z)
                    (B726.Good_bnd A Z chkA_ok chkZ_ok) F fuel HFr HFc c Hinv)
          as (c1 & E1 & c2 & Hr & Hi).
        exists (conf c1). split; [|apply rstep_sound, E1].
        exists c1. split; [reflexivity|]. exists c2. auto.
      * cbn [rsteps] in Hk. destruct (rstep c) as [c1|] eqn:E; [|discriminate].
        exists (conf c1). split; [|apply rstep_sound, E].
        exists c1. split; [reflexivity|]. exists c'. split; [exists k; exact Hk | exact Hinv].
    + exists base726. split; [reflexivity|]. exists base726. split; [apply reach_refl|].
      split; [exact base_good|]. exists root. split; [exact HFr|].
      left. unfold base726, root, canon, gam. cbn [rev app].
      eexists. eexists. split; [reflexivity|]. split; [cbn; lia | unfold N; lia].
Qed.

End F726.

Theorem nonhalt :
  ~ halts (TM_from_str "1RB1LD_0LC0RA_1RA1LC_1RE0LC_---1RF_0RD0RB"%string) c0.
Proof. exact F726.nonhalt. Qed.

Print Assumptions nonhalt.
