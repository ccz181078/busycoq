(** A row of counters reads letters as RowPoly.rows says. *)
From Coq Require Import NArith ZArith List Bool Lia. Import ListNotations.
From Halt1RB1LE Require Import El Mach Words RowPoly.
Open Scope N_scope.
Definition cs (xs : list nat) : list el := map (fun n => ctr (N.of_nat n)) xs.
Lemma cs_app a b : cs (a ++ b) = cs a ++ cs b. Proof. apply map_app. Qed.
Lemma text_app a b : text (a ++ b) = text a ++ text b. Proof. apply flat_map_app. Qed.
Lemma cs_rep n : cs (repeat O n) = repeat c0 n. Proof. induction n. reflexivity. change (cs (repeat O (S n))) with (c0 :: cs (repeat O n)). rewrite IHn. reflexivity. Qed.
Lemma one_rd l a : Rd [ctr (N.of_nat a)] (letter l) (letter (fst (one l a))) (cs (snd (one l a))).
Proof.
  intros R W h. destruct l; cbn [one fst snd] in *.
  - destruct h as (V & h & e). cbn in e. subst V. exists (Mach.app (letter false) W). split; [|reflexivity]. rewrite Nat2N.inj_succ in h. exact (ctr_G _ _ _ h).
  - rewrite cs_rep in h. eexists. split; [|reflexivity]. exact (ctr_Z _ _ _ h).
Qed.
Lemma row_rd xs : forall l, Rd (cs xs) (letter l) (letter (fst (row l xs))) (cs (snd (row l xs))).
Proof.
  induction xs as [|a xs IH]; intros l. apply Rd_nil. cbn [row]. assert (k := one_rd l a). destruct (one l a) as [o q]. cbn [fst snd] in *. assert (k2 := IH o). destruct (row o xs) as [o2 q2].
  cbn [fst snd] in *. rewrite cs_app. exact (Rd_par [_] _ _ _ (cs xs) _ _ k k2).
Qed.
Theorem rows_rd t : forall xs, Rd (cs xs) (text t) (text (fst (rows t xs))) (cs (snd (rows t xs))).
Proof.
  induction t as [|l t IH]; intros xs. apply Rd_refl. cbn [rows]. assert (k := row_rd xs l). destruct (row l xs) as [o q]. cbn [fst snd] in *. assert (k2 := IH q). destruct (rows t q) as [o2 q2].
  exact (Rd_seq _ _ _ _ _ _ _ k k2).
Qed.
