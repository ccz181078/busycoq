(* 1RB1RA_1RC1LB_0LD0RA_1RF1LE_---1LF_1LC0LF never halts; share the excursion proof with #177. *)

From Coq Require Import Arith Lia ZifyNat PeanoNat Bool String Lists.Streams List.
From BusyCoq Require Import Individual62.
Import ListNotations.

Open Scope list_scope.
Open Scope sym_scope.
Open Scope bool_scope.
Open Scope nat_scope.

Set Default Goal Selector "!".

From BusyCoq Require Import M_1RB0RA_0RC0LD_1LA1RF_1LE1LD_1LB1RE_HHH1RA.

(* Use #177's coordinates only after the machine-specific blank prefix. *)
Module CanonicalEntry.
Local Notation "c -->* c'" := (c -[ M_1RB0RA_0RC0LD_1LA1RF_1LE1LD_1LB1RE_HHH1RA.tm ]->* c') (at level 40).
Local Notation "c -->+ c'" := (c -[ M_1RB0RA_0RC0LD_1LA1RF_1LE1LD_1LB1RE_HHH1RA.tm ]->+ c') (at level 40).

Lemma fixed64 (Lrem : side) :
  K qA ([0; 1; 1]%sym ^^ 4 *> Lrem) 0%sym 0inf%sym -->+
  K qB ([1]%sym ^^ 10 *> Lrem) 1%sym ([1]%sym ^^ 4 *> 0inf%sym).
Proof. run_prog. Qed.

Lemma bev3_nil_to_bodd0 :
  Bev 3 [] 3 [4] -->+ Bodd 0 [] 9 [].
Proof.
  unfold Bev, Bodd.
  rewrite encL_nil.
  rewrite default3 at 1.
  eapply ptrans; [exact (b1_three_zeros 6 0inf%sym ([1]%sym ^^ 3 *> encS [4])) |].
  eapply ep_trans; [exact (a0_cascade 3 (0%sym >> 0inf%sym) (encS [4])) |].
  repeat rewrite z_cons_def.
  rewrite encS_cons, encS_nil.
  run_prog.
Qed.

Lemma bounce7_to_beq0 :
  Bounce 7 [] [8] -->+ Beq 0 [(5, 7)].
Proof.
  unfold Bounce, Beq.
  rewrite encL_nil, encL_cons, encL_nil, encS_cons, encS_nil.
  run_prog.
Qed.

Lemma beq0_to_bev0 :
  Beq 0 [(5, 7)] -->+ Bev 0 [(3, 7)] 4 [].
Proof.
  unfold Beq, Bev.
  rewrite encL_cons, encL_cons, encL_nil, encS_nil.
  run_prog.
Qed.

Lemma amega_to_bev0 (z w : nat) (l : list (nat * nat)) :
  Amega z w l 4 [] -->+ Bev 0 ((z, w) :: l) 3 [].
Proof.
  unfold Amega, Bev.
  rewrite encS_nil.
  exact (a0_step (encL ((z, w) :: l)) ([1]%sym ^^ 3 *> 0inf%sym)).
Qed.

Lemma bev3_to_beq4 (z w : nat) (l' : list (nat * nat)) :
  Bev 3 ((z + 2, w) :: l') 3 [] -->+ Beq 4 ((z, w) :: l').
Proof.
  unfold Bev, Beq.
  rewrite encL_cons, encL_cons, encS_nil.
  replace (z + 2 + 1) with (z + 3) by lia.
  rewrite zeros3, zeros1.
  eapply ptrans; [exact (b1_three_zeros 6 _ _) |].
  eapply ep_trans; [exact (a0_cascade 3 _ 0inf%sym) |].
  exact (fixed64 _).
Qed.

Lemma beq4_to_bev0 (z w : nat) (l' : list (nat * nat)) :
  Beq 4 ((z + 2, w) :: l') -->+ Bev 0 ((z, w) :: l') 12 [4].
Proof.
  unfold Beq, Bev.
  rewrite encL_cons, encL_cons, encS_cons, encS_nil.
  replace (z + 2 + 1) with (z + 3) by lia.
  rewrite zeros3, zeros1.
  change (2 * 4 + 2) with (9 + 1).
  eapply ptrans; [exact (b1_three_zeros 9 _ _) |].
  change (9 + 1) with ((2 * 3 + 1) + 3).
  rewrite zeros3'.
  replace ([1]%sym ^^ 4 *> 0inf%sym) with ([1]%sym ^^ (3 + 1) *> 0inf%sym) at 1 by reflexivity.
  set (Y := 1%sym >> 1%sym >> 0%sym >>
    ([0]%sym ^^ z *> (1%sym >> 1%sym >> 0%sym >> 1%sym >> ([0; 1; 1]%sym ^^ (w + 5) *> encL l')))).
  eapply ptrans; [exact (a0_odd_zeros 3 0%sym (0%sym >> 0%sym >> Y) 0inf%sym) |].
  eapply ptrans; [exact (ebounce_zero 3 (0%sym >> Y) 0inf%sym) |].
  eapply ep_trans; [exact (a0_cascade 3 (0%sym >> 0%sym >> Y) 0inf%sym) |].
  eapply ep_trans; [exact (pev (fixed64 _)) |].
  subst Y.
  pose proof (b1_two_zeros_one 10
    (1%sym >> 0%sym >> ([0]%sym ^^ z *> (1%sym >> 1%sym >> 0%sym >> 1%sym >> ([0; 1; 1]%sym ^^ (w + 5) *> encL l'))))
    ([1]%sym ^^ 4 *> 0inf%sym)) as H.
  change (2 * 0 + 1) with 1.
  rewrite ones_one.
  exact H.
Qed.

Lemma bounce8_to_beq0 (l : list (nat * nat)) :
  Bounce 8 l [4] -->+ Beq 0 ((1, 8) :: l).
Proof.
  unfold Bounce, Beq.
  rewrite encL_cons, encS_cons, encS_nil.
  run_prog.
Qed.

Lemma bodd_s0_eq_nil (k : nat) (l : list (nat * nat)) (m : nat) :
  Bodd k l m [0] = Bodd k l m [].
Proof.
  unfold Bodd.
  rewrite encS_cons, encS_nil.
  cbn [lpow Str_app].
  rewrite z_cons_def.
  reflexivity.
Qed.

Theorem entry_part1 : Bev 0 [] 3 [4] -->+ Bodd 8 [] 18 [4].
Proof.
  eapply ep_trans; [exact (R4nil_iter 3 0 0 [4]) |].
  eapply ptrans; [exact bev3_nil_to_bodd0 |].
  eapply ptrans; [exact (R8nil 0 4 []) |].
  eapply ptrans; [exact (bev0_nil_bounce 7 [8]) |].
  eapply ptrans; [exact bounce7_to_beq0 |].
  eapply ptrans; [exact beq0_to_bev0 |].
  eapply ptrans; [exact (R4 0 3 1 7 [] []) |].
  exact (R7 1 4 7 [] []).
Qed.

Theorem entry_part2 : Bodd 8 [] 18 [4] -->+ Bodd 27 [] 42 [4].
Proof.
  eapply ptrans; [exact (R8nil 8 5 [4]) |].
  eapply ptrans; [exact (bev0_nil_bounce 23 [17; 4]) |].
  eapply ptrans; [exact (R15 23 14 4 [] []) |].
  eapply ptrans; [exact (amega_to_bev0 14 23 []) |].
  eapply ep_trans; [exact (R4_iter 3 0 0 8 23 [] []) |].
  eapply ptrans; [exact (bev3_to_beq4 6 23 []) |].
  eapply ptrans; [exact (beq4_to_bev0 4 23 []) |].
  eapply ep_trans; [exact (R4_iter 2 0 10 0 23 [] [4]) |].
  exact (R6 2 12 23 [] [4]).
Qed.

Theorem entry_part3 : Bodd 27 [] 42 [4] -->+ Bodd 9 [(2, 61)] 18 [].
Proof.
  eapply ptrans; [exact (R8nil 27 10 [4]) |].
  eapply ptrans; [exact (bev0_nil_bounce 61 [41; 4]) |].
  eapply ptrans; [exact (R15 61 38 4 [] []) |].
  eapply ptrans; [exact (amega_to_bev0 38 61 []) |].
  eapply ep_trans; [exact (R4_iter 3 0 0 32 61 [] []) |].
  eapply ptrans; [exact (bev3_to_beq4 30 61 []) |].
  eapply ptrans; [exact (beq4_to_bev0 28 61 []) |].
  eapply ep_trans; [exact (R4_iter 12 0 0 4 61 [] [4]) |].
  eapply ptrans; [exact (R5 8 2 61 [] [4]) |].
  eapply ptrans; [exact (bounce8_to_beq0 [(2, 61)]) |].
  rewrite <- (bodd_s0_eq_nil 9 [(2, 61)] 18).
  exact (R3 0 8 [(2, 61)]).
Qed.

Theorem entry_part4 : Bodd 9 [(2, 61)] 18 [] -->+ Beq 5 [(2, 33); (118, 275)].
Proof.
  eapply ptrans; [exact (R8 9 4 0 61 [] []) |].
  eapply ptrans; [exact (R6 0 29 61 [] [17]) |].
  eapply ptrans; [exact (R8nil 63 29 [17]) |].
  eapply ptrans; [exact (bev0_nil_bounce 133 [96; 17]) |].
  eapply ptrans; [exact (R15 133 93 17 [] []) |].
  eapply ptrans; [exact (R9 12 59 133 [] []) |].
  eapply ptrans; [exact (R12 12 [(59, 133)]) |].
  eapply ptrans; [exact (R1 12 57 133 []) |].
  eapply ep_trans; [exact (R4_iter 28 0 10 1 133 [] [17]) |].
  eapply ptrans; [exact (R7 28 38 133 [] [17]) |].
  eapply ptrans; [exact (R8nil 134 59 [38; 17]) |].
  eapply ptrans; [exact (bev0_nil_bounce 275 [197; 38; 17]) |].
  eapply ptrans; [exact (R15 275 194 38 [] [17]) |].
  eapply ptrans; [exact (R9 33 118 275 [] [17]) |].
  exact (R14 33 2 [(118, 275)]).
Qed.

Theorem entry : Bev 0 [] 3 [4] -->+ Beq 5 [(2, 33); (118, 275)].
Proof.
  exact (ptrans entry_part1 (ptrans entry_part2 (ptrans entry_part3 entry_part4))).
Qed.

End CanonicalEntry.

Definition tm := Eval compute in (TM_from_str "1RB1RA_1RC1LB_0LD0RA_1RF1LE_---1LF_1LC0LF").

(* A reflection interchanges the tape halves, and a state permutation
   aligns the two literal transition tables. It does not align their
   blank initial configurations, so the physical entry starts separately. *)
Definition twin_state (q : Q) : Q :=
  match q with A => F | B => C | C => D | D => A | E => B | F => E end.

Definition canonical_state (q : Q) : Q :=
  match q with A => D | B => E | C => B | D => C | E => F | F => A end.

Definition flip_dir (d : dir) : dir := match d with L => R | R => L end.

Definition reflect_tape (f : Q -> Q) (c : config) : config :=
  let '(q, (l, s, r)) := c in (f q, (r, s, l)).

Definition map_instruction (f : Q -> Q) (i : Sym * dir * Q) : Sym * dir * Q :=
  let '(s, d, q) := i in (s, flip_dir d, f q).

Lemma twin_table q s :
  tm (twin_state q, s) =
  option_map (map_instruction twin_state) (M_1RB0RA_0RC0LD_1LA1RF_1LE1LD_1LB1RE_HHH1RA.tm (q, s)).
Proof. destruct q, s; reflexivity. Qed.

Lemma canonical_table q s :
  M_1RB0RA_0RC0LD_1LA1RF_1LE1LD_1LB1RE_HHH1RA.tm (canonical_state q, s) =
  option_map (map_instruction canonical_state) (tm (q, s)).
Proof. destruct q, s; reflexivity. Qed.

Lemma canonical_of_twin c :
  reflect_tape canonical_state (reflect_tape twin_state c) = c.
Proof. destruct c as [q [[l s] r]]. destruct q; reflexivity. Qed.

(* Exact-step and halting-budget semantics are unchanged by reflection.
   This is table transport, not a second proof of the excursion rules. *)
Section Transport.
Variables (source target : TM) (f : Q -> Q).
Hypothesis table : forall q s,
  target (f q, s) = option_map (map_instruction f) (source (q, s)).

Lemma reflect_step c d :
  c -[ source ]-> d -> reflect_tape f c -[ target ]-> reflect_tape f d.
Proof.
  intro H. destruct H as [q q' s s' l r H | q q' s s' l r H].
  - apply step_right. rewrite table, H. reflexivity.
  - apply step_left. rewrite table, H. reflexivity.
Qed.

Lemma reflect_exact n c d :
  c -[ source ]->> n / d ->
  reflect_tape f c -[ target ]->> n / reflect_tape f d.
Proof. induction 1; [constructor | econstructor; eauto using reflect_step]. Qed.

Lemma reflect_progress c d :
  c -[ source ]->+ d ->
  reflect_tape f c -[ target ]->+ reflect_tape f d.
Proof.
  induction 1.
  - apply progress_base, reflect_step; assumption.
  - eapply progress_step; eauto using reflect_step.
Qed.

Lemma reflect_halts_in c n :
  halts_in source c n -> halts_in target (reflect_tape f c) n.
Proof.
  intros [d [Hsteps Hhalt]]. exists (reflect_tape f d); split.
  - apply reflect_exact. exact Hsteps.
  - destruct d as [q [[l s] r]].
    cbn [reflect_tape halted] in *. rewrite table, Hhalt. reflexivity.
Qed.
End Transport.

Lemma twin_halts_in_iff c n :
  halts_in tm (reflect_tape twin_state c) n <-> halts_in M_1RB0RA_0RC0LD_1LA1RF_1LE1LD_1LB1RE_HHH1RA.tm c n.
Proof.
  split.
  - intro H. apply (reflect_halts_in tm M_1RB0RA_0RC0LD_1LA1RF_1LE1LD_1LB1RE_HHH1RA.tm canonical_state canonical_table) in H.
    now rewrite canonical_of_twin in H.
  - apply (reflect_halts_in M_1RB0RA_0RC0LD_1LA1RF_1LE1LD_1LB1RE_HHH1RA.tm tm twin_state twin_table).
Qed.

Lemma physical_prefix :
  c0 -[ tm ]->+ reflect_tape twin_state (Bev 0 [] 3 [4]).
Proof.
  unfold reflect_tape, twin_state, Bev, encL, encS.
  unfold c0, tape0, q0, s0, K, qB.
  cbn [Str_app lpow List.app].
  repeat rewrite <- const_unfold.
  eapply progress_intro; [prove_step | fast_simpl_tape].
  do 49 fast_step.
  apply evstep_refl'.
  repeat rewrite <- const_unfold.
  reflexivity.
Qed.

Theorem entry :
  c0 -[ tm ]->+ reflect_tape twin_state (Beq 5 [(2, 33); (118, 275)]).
Proof.
  eapply progress_trans; [exact physical_prefix |].
  apply (reflect_progress M_1RB0RA_0RC0LD_1LA1RF_1LE1LD_1LB1RE_HHH1RA.tm tm twin_state twin_table).
  exact CanonicalEntry.entry.
Qed.

Lemma nonhalt : ~ halts tm c0.
Proof.
  eapply multistep_nonhalt.
  - exact (progress_evstep _ _ _ entry).
  - intros [n H].
    set (l := [(2, 33); (118, 275)]).
    assert (Hl : ValidL l).
    { apply validL_cons; [lia |].
      apply validL_cons; [lia | exact validL_nil]. }
    apply (root_nonhalt (Beq 5 l) (root_of_5 Hl)).
    exists n.
    exact (proj1 (twin_halts_in_iff (Beq 5 l) n) H).
Qed.
