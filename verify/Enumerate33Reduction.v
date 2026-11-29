From Coq Require Import List String Bool Lia.
From BusyCoq Require Import Individual33 Enumerate33Proof EnumerateInstance.
From BusyCoq Require Inductive33 RWLAcc33.
Import ListNotations Enumerate33Proof.Enumerate33Proof.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Close Scope sym_scope.
Set Default Goal Selector "!".

Definition decided tm := I.halts tm I.c0 \/ ~ I.halts tm I.c0.
Definition missing tm := U.P.holes states symbols tm.

Lemma nonhalt_subtree tm : ~ I.halts tm I.c0 -> subtree_known tm.
Proof.
  intros H u Hu. right. rewrite (halts_agree u).
  apply (U.P.E.child_nonhalt u tm G.c0 Hu). now rewrite <- halts_agree.
Qed.

Lemma one_hole_subtree tm : missing tm = 1 -> decided tm -> subtree_known tm.
Proof.
  intros H [D|D]; [|now apply nonhalt_subtree].
  apply halts_agree in D as (n & [q [[l s] r]] & Hr & Hh).
  intros u Hu. rewrite (halts_agree u).
  apply (U.P.expand_last states symbols states_complete symbols_complete
    states_nodup symbols_nodup tm (q,s) H); [|exact Hu].
  exists n. exact (G.halts_at_intro tm G.c0 n q l s r Hr Hh).
Qed.

Module J := Inductive33.Inductive33.TM.
Module R := RWLAcc33.RWLAcc33.TM.

Lemma run_IJ tm n x y : I.multistep tm n x y -> J.multistep tm n x y.
Proof. revert tm n x y. cast_run J.multistep_0 J.multistep_S (@J.step_left) (@J.step_right). Qed.

Lemma run_RI tm n x y : R.multistep tm n x y -> I.multistep tm n x y.
Proof. revert tm n x y. cast_run I.multistep_0 I.multistep_S (@I.step_left) (@I.step_right). Qed.

Lemma run_IR tm n x y : I.multistep tm n x y -> R.multistep tm n x y.
Proof. revert tm n x y. cast_run R.multistep_0 R.multistep_S (@R.step_left) (@R.step_right). Qed.

Lemma ind_nonhalt tm : ~ J.halts tm J.c0 -> ~ I.halts tm I.c0.
Proof. intros H (n & x & Hr & Hh). apply H. exists n,x. split; auto using run_IJ. Qed.

Lemma rwl_nonhalt tm : ~ R.halts tm R.c0 -> ~ I.halts tm I.c0.
Proof. intros H (n & x & Hr & Hh). apply H. exists n,x. split; auto using run_IR. Qed.

Lemma rwl_halt tm h : R.halts_at_trans tm R.c0 h -> I.halts tm I.c0.
Proof. intros [n H]. inversion H; subst. eexists n,_. split; eauto using run_RI. Qed.

Record Certificate := certificate {
  code : string;
  sound : subtree_known (TM_from_str code)
}.

Definition from_nonhalt s (H : ~ I.halts (TM_from_str s) I.c0) : Certificate :=
  certificate s (nonhalt_subtree _ H).

Definition from_ind s (H : ~ J.halts (TM_from_str s) J.c0) : Certificate :=
  from_nonhalt s (ind_nonhalt _ H).

Definition from_halt s h (H : R.halts_at_trans (TM_from_str s) R.c0 h)
    (E : missing (TM_from_str s) = 1) : Certificate :=
  certificate s (one_hole_subtree _ E (or_introl (rwl_halt _ _ H))).

Lemma nonhalt_mirror s tm :
  (forall h, U.P.E.Permute.Flip.flip (TM_from_str s) h = tm h) ->
  ~ I.halts tm I.c0 -> ~ I.halts (TM_from_str s) I.c0.
Proof.
  intros E H. rewrite halts_agree, (U.P.flip_blank_iff _ BB33.A),
    (U.P.halts_ext _ _ _ E), <- halts_agree. exact H.
Qed.

Definition holdouts : list string :=
  ["1RB1LB2LC_1LA2RB1RB_---0LA2LA";
   "1RB2LA1LA_2LA0RA2RC_---0LC2RA";
   "1RB2LA1LA_2LA0RA2RC_---1RB2RA";
   "1RB0LB0RC_2LC2LA1RA_1RA1LC---";
   "1RB2LC1RC_2LC---2RB_2LA0LB0RA";
   "1RB2RA1LC_2LC1RB2RB_---2LA1LA"].

Lemma holdouts_one_hole : Forall (fun s => missing (TM_from_str s) = 1) holdouts.
Proof. repeat constructor. Qed.

Definition unresolved certs :=
  filter (fun s => negb (existsb (fun c => String.eqb s (code c)) certs)).

Lemma cover_by_certificates certs raw :
  Forall (fun s => subtree_known (TM_from_str s)) (unresolved certs raw) ->
  Forall (fun s => subtree_known (TM_from_str s)) raw.
Proof.
  rewrite !Forall_forall. intros H s S.
  destruct (existsb (fun c => String.eqb s (code c)) certs) eqn:E.
  - apply existsb_exists in E as (c & _ & E). apply String.eqb_eq in E. rewrite E. apply sound.
  - apply H, filter_In. now rewrite E.
Qed.

Theorem reduce_to_six certs :
  unresolved certs holdout_list = holdouts ->
  Forall (fun s => decided (TM_from_str s)) holdouts ->
  forall tm, decided tm.
Proof.
  intros E H. apply enumerate_correct, (cover_by_certificates certs). rewrite E.
  apply Forall_forall. intros s S. apply one_hole_subtree.
  - exact (proj1 (Forall_forall _ _) holdouts_one_hole _ S).
  - exact (proj1 (Forall_forall _ _) H _ S).
Qed.
