(* BB6 holdout 1RB1LD_0LC0RA_1RA1LC_1RE0LC_---1RF_0RD0RB (bbchallenge id 726).
   Part 1: the machine on rows of runs of ones. *)
From BusyCoq Require Import Individual62.
From Coq Require Import String Lia List.
Import ListNotations.
Close Scope sym.
Local Open Scope nat_scope.

Module M726.

Definition tm := Eval compute in
  (TM_from_str "1RB1LD_0LC0RA_1RA1LC_1RE0LC_---1RF_0RD0RB").

(* A half tape as a row of runs of ones separated by single zeros, nearest run first. *)
Fixpoint ones (n : nat) (s : side) : side :=
  match n with O => s | S k => S1 >> ones k s end.
Fixpoint enc (rs : list nat) : side :=
  match rs with [] => 0inf%sym | r :: rs => ones r (S0 >> enc rs) end.

Definition CC (ls qs : list nat) : Q * tape := enc ls <{{C}} (S0 >> enc qs).
Definition BB (p : nat) (ls qs : list nat) : Q * tape := enc (p :: ls) {{B}}> enc qs.

Ltac raw count :=
  let k := eval compute in (Nat.pred count) in
  apply multistep_progress with (n:=k); apply multistep_c_spec; reflexivity.

Lemma enc_nil : enc [] = enc [0].
Proof. cbn. rewrite <- const_unfold. reflexivity. Qed.

Lemma ones_snoc n s : ones n (S1 >> s) = S1 >> ones n s.
Proof. induction n; cbn; [reflexivity | now rewrite IHn]. Qed.

(* C walks left over a run of ones. *)
Lemma walk_ones n : forall l r, ones n l <{{C}} r -[tm]->* l <{{C}} ones n r.
Proof.
  induction n; intros l r; [apply evstep_refl|].
  cbn [ones]. eapply evstep_step; [prove_step|].
  cbn [move_left move_right Streams.hd Streams.tl].
  eapply evstep_trans; [apply (IHn l (S1 >> r))|]. rewrite ones_snoc. apply evstep_refl.
Qed.

Lemma walk r ls qs : CC (S r :: ls) qs -[tm]->+ CC ls (S r :: qs).
Proof.
  unfold CC. change (enc (S r :: ls)) with (ones (S r) (S0 >> enc ls)).
  eapply evstep_progress_trans; [apply walk_ones|].
  cbn [enc ones]. raw 3.
Qed.

Lemma fill q ls qs : CC (0 :: q :: ls) qs -[tm]->+ BB (S (S q)) ls qs.
Proof. unfold CC, BB. cbn [enc ones]. raw 2. Qed.

Lemma read0 p ls qs : BB p ls (0 :: qs) -[tm]->+ CC (p :: ls) qs.
Proof. unfold CC, BB. cbn [enc ones]. raw 1. Qed.

Lemma read1 p ls qs : BB p ls (1 :: qs) -[tm]->+ BB 1 (p :: ls) qs.
Proof. unfold BB. cbn [enc ones]. raw 2. Qed.

Lemma read2 p r ls qs : BB p ls (2 :: S r :: qs) -[tm]->+ BB (4 + p) ls (r :: qs).
Proof. unfold BB. cbn [enc ones plus]. raw 8. Qed.

Lemma read3 p ls qs : BB p ls (3 :: qs) -[tm]->+ BB (4 + p) ls qs.
Proof. unfold BB. cbn [enc ones plus]. raw 8. Qed.

Lemma read4 p r ls qs : BB p ls (S (S (S (S r))) :: qs) -[tm]->+ BB 0 (S (S p) :: ls) (S r :: qs).
Proof. unfold BB. cbn [enc ones]. raw 5. Qed.

(* Run-level configurations: the right side is [qs ++ repeat 1 n] (a tail of n runs of length one). *)
Inductive rc := RC (ls qs : list nat) (n : nat) | RB (p : nat) (ls qs : list nat) (n : nat).

Definition conf (c : rc) : Q * tape :=
  match c with
  | RC ls qs n => CC ls (qs ++ repeat 1 n)
  | RB p ls qs n => BB p ls (qs ++ repeat 1 n)
  end.

Definition rstep (c : rc) : option rc :=
  match c with
  | RC [] qs n => Some (RB 2 [] qs n)
  | RC (0 :: []) qs n => Some (RB 2 [] qs n)
  | RC (0 :: q :: ls) qs n => Some (RB (S (S q)) ls qs n)
  | RC (1 :: ls) [] n => Some (RC ls [] (S n))
  | RC (S r :: ls) qs n => Some (RC ls (S r :: qs) n)
  | RB p ls [] n => Some (match p with 1 => RC ls [] (S n) | _ => RC (p :: ls) [] n end)
  | RB p ls (0 :: _) n => None
  | RB p ls (1 :: qs) n => Some (RB 1 (p :: ls) qs n)
  | RB p ls (2 :: []) 0 => None
  | RB p ls (2 :: []) (S n) => Some (RC (4 + p :: ls) [] n)
  | RB p ls (2 :: 0 :: _) n => None
  | RB p ls (2 :: 1 :: qs) n => Some (RC (4 + p :: ls) qs n)
  | RB p ls (2 :: S (S y) :: qs) n => Some (RB (4 + p) ls (S y :: qs) n)
  | RB p ls (3 :: qs) n => Some (RB (4 + p) ls qs n)
  | RB p ls (S (S (S (S x))) :: qs) n => Some (RB 0 (S (S p) :: ls) (S x :: qs) n)
  end.

Lemma edge0 qs : CC [] qs -[tm]->+ BB 2 [] qs.
Proof. unfold CC, BB. cbn [enc ones]. rewrite <- const_unfold. raw 2. Qed.

Lemma edge1 qs : CC [0] qs -[tm]->+ BB 2 [] qs.
Proof. unfold CC, BB. cbn [enc ones]. rewrite <- const_unfold. raw 2. Qed.

Lemma readend p ls : BB p ls [] -[tm]->+ CC (p :: ls) [].
Proof. unfold CC, BB. cbn [enc ones]. raw 1. Qed.

Lemma tailpass n : forall p ls, BB p ls (repeat 1 n) -[tm]->+ CC (p :: ls) (repeat 1 n).
Proof.
  induction n; intros p ls; cbn [repeat].
  - apply readend.
  - eapply progress_trans; [apply read1|].
    eapply progress_trans; [apply IHn|]. apply (walk 0).
Qed.

Lemma rstep_sound c c' : rstep c = Some c' -> conf c -[tm]->+ conf c'.
Proof.
  destruct c as [ls qs n|p ls qs n]; cbn [rstep conf].
  - destruct ls as [|[|[|r]] ls].
    + intro H; inversion H; subst. apply edge0.
    + destruct ls as [|q ls]; intro H; inversion H; subst; [apply edge1 | apply fill].
    + destruct qs as [|x qs]; intro H; inversion H; subst; cbn [conf app]; apply (walk 0).
    + intro H; inversion H; subst. cbn [conf app]. apply walk.
  - destruct qs as [|[|[|[|[|x]]]] qs].
    + intro H; inversion H; subst. cbn [app].
      destruct p as [|[|p]]; cbn [conf app]; try apply tailpass.
      eapply progress_trans; [apply tailpass|]. apply (walk 0).
    + discriminate.
    + intro H; inversion H; subst. apply read1.
    + destruct qs as [|[|[|y]] qs].
      * destruct n; intro H; inversion H; subst. cbn [conf app repeat].
        eapply progress_trans; [apply (read2 p 0)|]. apply read0.
      * discriminate.
      * intro H; inversion H; subst. cbn [conf app].
        eapply progress_trans; [apply (read2 p 0)|]. apply read0.
      * intro H; inversion H; subst. cbn [conf app]. apply (read2 p (S y)).
    + intro H; inversion H; subst. apply read3.
    + intro H; inversion H; subst. cbn [conf app]. apply (read4 p x).
Qed.

(* Iterated run-level steps, for reaching the base configuration by computation. *)
Fixpoint rsteps (k : nat) (c : rc) : option rc :=
  match k with
  | O => Some c
  | S k => match rstep c with Some c' => rsteps k c' | None => None end
  end.

Lemma rsteps_sound k : forall c c', rsteps k c = Some c' -> conf c -[tm]->* conf c'.
Proof.
  induction k; intros c c'; cbn [rsteps].
  - intro H; inversion H; subst. apply evstep_refl.
  - destruct (rstep c) as [d|] eqn:E; [|discriminate]. intro H.
    eapply evstep_trans; [apply progress_evstep, rstep_sound, E | apply IHk, H].
Qed.

Lemma start_conf : c0 -[tm]->* conf (RB 1 [] [] 0).
Proof. apply progress_evstep. unfold c0, conf, BB. cbn [enc ones app repeat]. rewrite <- const_unfold. raw 1. Qed.

End M726.
