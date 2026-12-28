(* Both blank configurations enter the common calculation. The last
   computed boundary enters a cone that is closed under the return. *)
From BusyCoq Require Import Individual62 BB6PairLoop BB6PairEngine BB6PairSound.
From Coq Require Import List Lia PeanoNat.
Import ListNotations Twins Tiles Evidence Sound.
Close Scope sym.
Local Open Scope nat_scope.

Module Ends.
Fixpoint prepend (xs:syms) (u:word) :=
 match xs with [] => u | S0::w => o (prepend w u) | S1::w => i (prepend w u) end.
Fixpoint flatten (xs:list block) :=
 match xs with
 | [] => hole
 | x::w => prepend (bits (index x)) (flatten w)
 end.
Lemma prep_ok xs u t : plug (prepend xs u) t = join xs (plug u t).
Proof. induction xs as [|[] xs IH]; cbn; congruence. Qed.
Lemma flat_ok xs t : plug (flatten xs) t = pile xs t.
Proof.
 induction xs as [|x xs IH]; [reflexivity|].
 cbn [flatten pile]. rewrite prep_ok, IH. reflexivity.
Qed.
Fixpoint starts x y := match x,y with
 | hole, _ => true
 | o a, o b | i a, i b => starts a b
 | _,_ => false end.
Lemma starts_ok x y : starts x y = true ->
 forall t, exists u, plug y t = plug x u.
Proof.
 revert y. induction x as [|x IH|x IH].
 - intros y H t. exists (plug y t). reflexivity.
 - intros [|y|y]; try discriminate. intros H t.
   destruct (IH _ H t) as [u E]. exists u. cbn; now rewrite E.
 - intros [|y|y]; try discriminate. intros H t.
   destruct (IH _ H t) as [u E]. exists u. cbn; now rewrite E.
Qed.
Fixpoint blank n := match n with 0 => hole | S j => o (blank j) end.
Lemma blank_ok n : plug (blank n) 0inf%sym = 0inf%sym.
Proof.
 induction n as [|n IH]; [reflexivity|].
 cbn [plug blank]. rewrite IH. solve_const0_eq.
Qed.

(* Stop the last D update three raw steps before the next word scan.
   This is exactly the visit configuration used by the block engine. *)
Lemma enter w y n t b :
 read 1024 w = Some (rd,y) ->
 at_word w (S n) t b -[tm]->+
 visit (plug (o(i(o y))) t) (S n + b).
Proof.
 intro H. pose proof (read_ok 1024 t _ _ _ H) as V.
 unfold at_word,edge,visit. cbn [Nat.add plug].
 eapply progress_trans; [exact (scan_ok _ _ _ V _) | ].
 eapply progress_trans; [ | exact (climb (n+b) (S0 >> S1 >> S0 >> plug y t))].
 raw 2.
Qed.
Definition initial_word := blank 4096.
Definition boot_test (v:list block) (res:option(word*nat)) := match res with
 | Some (w,S n) =>
    match read 1024 w with
    | Some (rd,y) => if credit <=? S n then starts (flatten v) (o(i(o y))) else false
    | _ => false end
 | _ => false end.

Definition boot v := boot_test v (run 1756 initial_word 3).
Local Opaque run read key.
Lemma from_test v res f h : run f (blank h) 3 = res -> boot_test v res = true -> Safe v credit ->
 forall b, ~ halts tm (edge 0inf%sym (3+b)).
Proof.
 destruct res as [[w [|n]]|]; intros J H; cbn [boot_test] in H; try discriminate H; revert H.
 destruct (read 1024 w) as [[[] y]|] eqn:E; try discriminate.
 destruct (credit <=? S n) eqn:L; [ |discriminate].
 intros H U b. apply Nat.leb_le in L.
 pose proof (run_ok _ _ _ _ _ 0inf%sym b J) as P.
 pose proof (enter _ _ n 0inf%sym b E) as Q.
 pose proof (progress_trans _ _ _ _ P Q) as R.
 unfold at_word in R. rewrite blank_ok in R.
 rewrite (halts_evstep_iff _ _ _ (progress_evstep _ _ _ R)).
 destruct (starts_ok _ _ H 0inf%sym) as [u T].
 rewrite T,flat_ok. replace (S n+b) with (credit+(S n+b-credit)) by lia.
 apply U.
Qed.

Lemma blank_to_first v : boot v = true -> Safe v credit ->
 ~ halts other c0 /\ ~ halts tm c0.
Proof.
 intros B0 H. pose proof (from_test v _ 1756 4096 eq_refl B0 H) as P.
 split.
 - rewrite symmetry, (halts_evstep_iff _ _ _ (without_counter _ _ _ _ seed254)).
   exact (P 0).
 - rewrite (halts_evstep_iff _ _ _ (without_counter _ _ _ _ seed231)).
   exact (P 1).
Qed.

(* Some ones may be explicit in the last block stream. *)
Fixpoint skip_ones w := match w with i u => skip_ones u | _ => w end.
Definition goal_word := o(i(o key)).
Definition reached (v:list block) := starts goal_word (skip_ones (flatten v)).
Lemma skip_ok w : starts goal_word (skip_ones w) = true ->
 forall t n, ~ halts tm (visit (plug w t) (S n)).
Proof.
 induction w as [|w|w IH]; [discriminate| |].
 - intros H t n. destruct (starts_ok _ _ H t) as [u E].
   cbn [skip_ones] in E. rewrite E. exact (forever u n).
 - intros H t n.
   assert (R : visit (plug (i w) t) (S n) -[tm]->+ visit (plug w t) (S (S n)))
      by raw 1.
   rewrite (halts_evstep_iff _ _ _ (progress_evstep _ _ _ R)).
   apply IH. exact H.
Qed.
Lemma last_safe v : reached v = true -> Safe v credit.
Proof.
 intros H ext b. unfold home. rewrite <- flat_ok.
 exact (skip_ok _ H ext (511+b)).
Qed.
End Ends.
