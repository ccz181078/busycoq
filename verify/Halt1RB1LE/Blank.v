(** Rounds on a blank tape. *)
From Coq Require Import List Bool. Import ListNotations.
From BusyCoq Require Import Individual62.
From Halt1RB1LE Require Import El Mach Words.
Definition B0 : tape := const S0.
Lemma zeros u : forallb negb u = true -> Mach.app u B0 = B0.
Proof. induction u as [|b u IH]; intros h. reflexivity. cbn in h. apply andb_prop in h. destruct h as [h k]. destruct b; [discriminate|]. cbn [Mach.app]. rewrite (IH k). exact blank. Qed.
Lemma Rch_refl c : Rch c c. Proof. apply evstep_refl. Qed.
Lemma Rch_trans a b c : Rch a b -> Rch b c -> Rch a c. Proof. apply evstep_trans. Qed.
