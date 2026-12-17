(** The BB(6) holdout 1RB0RA_1LC1RA_0LD1LD_0LE0LC_1LA0LF_---1LC
    does not halt from the blank tape. We use the reflected and renamed
    transition table with a blank start in state E. Its symbolic runner,
    block laws, and ClA invariant are shared with the proof for that table's
    state-A start. The E-start prefix follows BB6.MainE in the Lean proof. *)

From BusyCoq Require Import Individual62.
From BusyCoq Require M_1RB1LE_0RC1RC_0RD0RB_1RE0RF_1LA0LE_HHH1RB.
From Coq Require Import NArith String List.
Import ListNotations.
Local Open Scope N_scope.
Local Set Default Goal Selector "!".

Module Reflected := M_1RB1LE_0RC1RC_0RD0RB_1RE0RF_1LA0LE_HHH1RB.
Import Reflected.

Definition tm :=
  Eval compute in (TM_from_str "1RB0RA_1LC1RA_0LD1LD_0LE0LC_1LA0LF_---1LC"%string).

(* Reflect the target and rename its states back to those in Reflected.tm. *)
Definition unrename (q : Q) : Q :=
  match q with
  | A => E | BB62.B => A | C => BB62.B | D => C | E => D | F => F
  end.

Lemma reflected_table : Perm (flip tm) Reflected.tm unrename.
Proof.
  split.
  - intros [] [] H; discriminate || reflexivity.
  - intros [] [] s d q H; inversion H; reflexivity.
Qed.

Definition e_start : Q * tape := E;; tape0.

Lemma e_start_to_C_init :
  e_start -[ Reflected.tm ]->+ cfgC (lp [S1] 2) [].
Proof. unfold e_start; cstep. Qed.

(* The E-start prefix in BB6.MainE reaches these blocks after 44738 sweeps.
   The BusyCoq runner takes 312144 symbolic steps from the initial C configuration. *)
Definition start_items : list Item := [Reflected.B 4077 12696; Reflected.B 14721 69982].

Definition start_tokens : list RTok :=
  P0T ++ [RN false 4077; RZ 1; RN false 2; RZ 12696;
          RN false 14721; RZ 1; RN false 2; RZ 69982].

Lemma start_tokens_decode : decR 0 start_tokens = encF start_items.
Proof.
  unfold start_tokens, start_items, encF.
  rewrite decR_app, decR_P0T.
  f_equal; tok_norm.
Qed.

Lemma macro_blank_E : checkReq true 312144%positive [L1 2] [] start_tokens = true.
Proof. vm_check_eq. Qed.

Lemma init_to_blank_E :
  exists L, e_start -[ Reflected.tm ]->* cfgC L (encF start_items).
Proof.
  destruct (checkReq_sound _ _ _ _ _ macro_blank_E) as [Lo Hrun].
  specialize (Hrun 0 [] [] (fun _ => conj eq_refl eq_refl)).
  cbn [decL decLt decR] in Hrun.
  rewrite !app_nil_r, start_tokens_decode in Hrun.
  exists (decL Lo).
  eapply evstep_trans; apply progress_evstep; [exact e_start_to_C_init | exact Hrun].
Qed.

(* Build the same continuation cache as for the state-A start, then follow
   392 waves from the E-start block configuration to the ClA invariant. *)
Lemma cert_ok : run_cert_gen_from start_items Reflected.cert_cache_waves 392%nat
                  Reflected.cert_fuel = Some true.
Proof. vm_check_eq. Qed.

Lemma e_start_nonhalt : ~ halts Reflected.tm e_start.
Proof. exact (run_cert_sound_from _ _ _ _ _ init_to_blank_E cert_ok). Qed.

Theorem nonhalt : ~ halts tm c0.
Proof.
  intro H.
  apply e_start_nonhalt.
  apply (perm_halts (flip tm) Reflected.tm unrename A tape0 reflected_table).
  exact (flip_halts tm c0 H).
Qed.

Print Assumptions nonhalt.
