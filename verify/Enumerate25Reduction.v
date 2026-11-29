From Coq Require Import List String Bool.
From BusyCoq Require Import Individual25 Enumerate25Proof.
Import ListNotations Enumerate25Proof.Enumerate25Proof.
Local Open Scope string_scope.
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

(* The enumerator uses the representative whose first move is to the right. *)
Definition normalize tm :=
  match tm (A,S0) with
  | Some (_,L,_) => U.P.E.Permute.Flip.flip tm
  | _ => tm
  end.

Lemma normalize_halts tm : I.halts (normalize tm) I.c0 <-> I.halts tm I.c0.
Proof.
  unfold normalize. destruct (tm (A,S0)) as [[[s []] q]|]; try reflexivity.
  rewrite !halts_agree. symmetry. apply (U.P.flip_blank_iff tm A).
Qed.

Record Certificate := certificate {
  code : string;
  sound : subtree_known (TM_from_str code)
}.

Definition pack tm (H : subtree_known tm) : Certificate.
Proof.
  refine (certificate (TM_to_str tm) _).
  intros u Hu. apply H. intro h. specialize (Hu h). now rewrite decode_encode in Hu.
Defined.

Definition cert_nonhalt tm (H : ~ I.halts tm I.c0) : Certificate :=
  pack (normalize tm) (nonhalt_subtree _ (fun K => H (proj1 (normalize_halts tm) K))).

Definition cert_halt tm (H : I.halts tm I.c0) (E : missing (normalize tm) = 1) : Certificate :=
  pack (normalize tm) (one_hole_subtree _ E (or_introl (proj2 (normalize_halts tm) H))).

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

Theorem reduce_to_holdouts certs remaining :
  unresolved certs holdout_list = remaining ->
  Forall (fun s => missing (TM_from_str s) = 1) remaining ->
  Forall (fun s => decided (TM_from_str s)) remaining ->
  forall tm, decided tm.
Proof.
  intros E N H. apply enumerate_correct, (cover_by_certificates certs). rewrite E.
  apply Forall_forall. intros s S. apply one_hole_subtree.
  - exact (proj1 (Forall_forall _ _) N _ S).
  - exact (proj1 (Forall_forall _ _) H _ S).
Qed.
