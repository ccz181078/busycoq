(* 1RB0LD_1LC0RE_---1LD_1LE1LA_1RA0LF_1LC1RE never halts. *)

From Coq Require Import Bool List Lists.Streams PeanoNat Lia String.
From BusyCoq Require Import Individual62.
Import ListNotations.

Set Default Goal Selector "!".

Definition tm : TM := TM_from_str "1RB0LD_1LC0RE_---1LD_1LE1LA_1RA0LF_1LC1RE".
Arguments tm _ : simpl never.

Module Internal.

Close Scope sym_scope.
Open Scope list_scope.
Open Scope bool_scope.
Open Scope nat_scope.

Local Notation "'0inf'" := (@const Sym S0).

(* ========================================================================== *)
(* Section 1: Tape Helpers, Fast Execution Tactics, & Step-Indexed Safety     *)
(* ========================================================================== *)

Lemma zero_cons_0inf : S0 >> 0inf = 0inf.
Proof.
  symmetry. apply const_unfold.
Qed.

Ltac fast_simpl_tape :=
  try rewrite move_left_const;
  try rewrite move_right_const;
  cbn [move_left move_right Streams.hd Streams.tl Str_app].

Ltac fast_step :=
  (eapply evstep_step || eapply progress_step);
  [prove_step | fast_simpl_tape].

Ltac fast_finish :=
  (apply evstep_refl';
   cbn [Streams.hd Streams.tl];
   (reflexivity || (repeat rewrite <- const_unfold; reflexivity)))
  || finish_progress.

Ltac run_steps :=
  cbn [Str_app Streams.hd Streams.tl];
  eapply progress_intro;
  [prove_step | fast_simpl_tape];
  repeat (try solve [fast_finish]; fast_step).

Definition Leads (c : Q * tape) (P : Q * tape -> Prop) : Prop :=
  forall n, halts_in tm c n ->
    exists m d, m <= n /\ P d /\ halts_in tm d m.

Definition Advances (c : Q * tape) (P : Q * tape -> Prop) : Prop :=
  forall n, halts_in tm c n ->
    exists m d, m < n /\ P d /\ halts_in tm d m.

Lemma Advances_to_leads {c : Q * tape} {P : Q * tape -> Prop}
    (H : Advances c P) : Leads c P.
Proof.
  intros n Hh.
  destruct (H n Hh) as [m [d [Hlt [HP Hhm]]]].
  exists m, d. repeat split; [lia | exact HP | exact Hhm].
Qed.

Lemma Advances_mono {c : Q * tape} {P R : Q * tape -> Prop}
    (H : Advances c P) (Himp : forall d, P d -> R d) : Advances c R.
Proof.
  intros n Hh.
  destruct (H n Hh) as [m [d [Hlt [HP Hhm]]]].
  exists m, d. repeat split; [exact Hlt | exact (Himp d HP) | exact Hhm].
Qed.

Lemma Advances_of_stepPlus {c d : Q * tape} {P : Q * tape -> Prop}
    (Hstep : c -[ tm ]->+ d) (HP : P d) : Advances c P.
Proof.
  intros n Hhalt.
  destruct (progress_multistep tm c d Hstep) as [k Hms].
  destruct (Nat.leb_spec (S k) n) as [Hle | Hgt].
  - exists (n - S k), d.
    repeat split.
    + lia.
    + exact HP.
    + exact (preceeds_halt tm c d (S k) n Hhalt Hms Hle).
  - exfalso.
    assert (Hk : S k > n) by lia.
    exact (exceeds_halt tm c d (S k) n Hhalt Hk Hms).
Qed.

Lemma Advances_of_stepPlus_leads {c c' : Q * tape} {P : Q * tape -> Prop}
    (Hstep : c -[ tm ]->+ c') (Hleads : Leads c' P) : Advances c P.
Proof.
  intros n Hhalt.
  destruct (Advances_of_stepPlus Hstep (@eq_refl _ c') n Hhalt)
    as [n1 [d1 [Hlt1 [Heq1 Hh1]]]].
  subst d1.
  destruct (Hleads n1 Hh1) as [m [d [Hle2 [HP Hhm]]]].
  exists m, d. repeat split; [lia | exact HP | exact Hhm].
Qed.

Lemma Leads_of_stepPlus_leads {c c' : Q * tape} {P : Q * tape -> Prop}
    (Hstep : c -[ tm ]->+ c') (Hleads : Leads c' P) : Leads c P.
Proof.
  exact (Advances_to_leads (Advances_of_stepPlus_leads Hstep Hleads)).
Qed.

Definition Safe (k : nat) (c : Q * tape) : Prop :=
  forall j, j <= k -> ~ halts_in tm c j.

Lemma Safe_of_advances {P : Q * tape -> Prop}
    (Hadv : forall c, P c -> Advances c P) :
  forall k c, P c -> Safe k c.
Proof.
  intro k.
  induction k as [k IH] using strong_induction.
  intros c HP j Hj Hhalt.
  destruct (Hadv c HP j Hhalt) as [m [d [Hlt [HPd Hhm]]]].
  assert (Hmk : m < k) by lia.
  exact (IH m Hmk d HPd m (Nat.le_refl m) Hhm).
Qed.

Lemma nonhalt_of_advances {P : Q * tape -> Prop} (c_init : Q * tape)
    (Hinit : c0 -[ tm ]->* c_init)
    (HP0 : P c_init)
    (Hadv : forall c, P c -> Advances c P) :
  ~ halts tm c0.
Proof.
  apply (multistep_nonhalt tm c0 c_init Hinit).
  intros [k Hhalt].
  exact (Safe_of_advances Hadv k c_init HP0 k (Nat.le_refl k) Hhalt).
Qed.

(* ========================================================================== *)
(* Section 2: Segmented Macro-Transition System & Atomic Progress Rules       *)
(* ========================================================================== *)

Inductive SegMode : Type :=
  | mRA
  | mRAE
  | mLD1
  | mLD0.

Inductive RTok : Type :=
  | r0
  | r1
  | r2
  | r3.

Inductive RState : Type :=
  | sG
  | sS3
  | sA
  | sE
  | sA0
  | sA00
  | sA000
  | sBad.

Definition rstate_eqb (x y : RState) : bool :=
  match x, y with
  | sG, sG | sS3, sS3 | sA, sA | sE, sE
  | sA0, sA0 | sA00, sA00 | sA000, sA000 | sBad, sBad => true
  | _, _ => false
  end.

Lemma rstate_eqb_eq (x y : RState) : rstate_eqb x y = true <-> x = y.
Proof.
  destruct x, y; cbn; split; intro H; congruence || discriminate.
Qed.

Lemma rstate_eqb_neq (x y : RState) : rstate_eqb x y = false <-> x <> y.
Proof.
  destruct x, y; cbn; split; intro H; congruence || discriminate.
Qed.

Fixpoint oneRuns (k : nat) (Ls : list bool) : list bool :=
  match k with
  | 0 => Ls
  | S k' => false :: oneRuns k' Ls
  end.

Fixpoint encL (Ls : list bool) : side :=
  match Ls with
  | [] => 0inf
  | false :: rest => S1 >> encL rest
  | true :: rest => S0 >> S1 >> encL rest
  end.

Fixpoint encR (Rs : list RTok) : side :=
  match Rs with
  | [] => 0inf
  | r0 :: rest => S1 >> encR rest
  | r1 :: rest => S0 >> S1 >> encR rest
  | r2 :: rest => S0 >> S0 >> S1 >> encR rest
  | r3 :: rest => S0 >> S0 >> S0 >> S1 >> encR rest
  end.

Definition dfaStep (tok : RTok) (st : RState) : RState :=
  match tok, st with
  | r0, sG => sG
  | r1, sG => sG
  | r2, sG => sG
  | r3, sG => sS3
  | r1, sS3 => sA
  | r0, sA => sA0
  | r1, sA => sE
  | r1, sE => sA
  | r0, sA0 => sA00
  | r1, sA0 => sE
  | r0, sA00 => sA000
  | r1, sA00 => sG
  | r2, sA00 => sG
  | r3, sA00 => sS3
  | r1, sA000 => sA
  | _, _ => sBad
  end.

Fixpoint evalR (Rs : list RTok) : RState :=
  match Rs with
  | [] => sG
  | tok :: rest => dfaStep tok (evalR rest)
  end.

Fixpoint validL (Ls : list bool) : bool :=
  match Ls with
  | [] => true
  | false :: rest => validL rest
  | true :: rest =>
    match rest with
    | [] => true
    | false :: rest' => validL rest'
    | true :: _ => false
    end
  end.

Definition isRAL (Ls : list bool) : bool :=
  match Ls with
  | [] => true
  | false :: [] => true
  | false :: false :: _ => true
  | _ => false
  end.

Definition isRAELS (Ls : list bool) : bool :=
  match Ls with
  | [] => true
  | true :: _ => true
  | false :: _ => false
  end.

Definition startsWith00 (Rs : list RTok) : bool :=
  match Rs with
  | r0 :: r0 :: _ => true
  | _ => false
  end.

Definition startsWith1 (Rs : list RTok) : bool :=
  match Rs with
  | r1 :: _ => true
  | _ => false
  end.

Definition isRARState (st : RState) : bool :=
  match st with
  | sBad => false
  | sE => false
  | _ => true
  end.

Definition isLD1RState (st : RState) : bool :=
  match st with
  | sG => true
  | sA00 => true
  | _ => false
  end.

Inductive SegState : Type :=
  | mkSeg (m : SegMode) (k : nat) (Ls : list bool) (Rs : list RTok).

Definition validMode (m : SegMode) (k : nat) (Ls : list bool) (Rs : list RTok) : bool :=
  match m with
  | mRA => andb (isRAL (oneRuns k Ls)) (isRARState (evalR Rs))
  | mRAE => andb (andb (Nat.eqb k 3) (isRAELS Ls)) (rstate_eqb (evalR Rs) sE)
  | mLD1 => andb (andb (andb (Nat.eqb k 0) (isRAL Ls)) (startsWith00 Rs)) (isLD1RState (evalR Rs))
  | mLD0 => andb (andb (Nat.eqb k 0) (startsWith1 Rs)) (rstate_eqb (evalR Rs) sG)
  end.

Definition ValidSeg (s : SegState) : Prop :=
  let '(mkSeg m k Ls Rs) := s in
  validL Ls = true /\ validMode m k Ls Rs = true.

Definition evalCfg (s : SegState) : Q * tape :=
  let '(mkSeg m k Ls Rs) := s in
  let Lb := encL (oneRuns k Ls) in
  let Rb := encR Rs in
  match m with
  | mRA => (S1 >> S0 >> Lb) {{A}}> Rb
  | mRAE => (S1 >> S0 >> Lb) {{A}}> Rb
  | mLD1 => Lb <{{D}} Rb
  | mLD0 => Lb <{{D}} Rb
  end.

Definition s0_seg : SegState := mkSeg mRA 1 [] [r0; r0].

Lemma valid_s0_seg : ValidSeg s0_seg.
Proof.
  split; reflexivity.
Qed.

Lemma init_reaches_s0_seg : c0 -[ tm ]->+ evalCfg s0_seg.
Proof.
  unfold c0, tape0, evalCfg, s0_seg, oneRuns, encL, encR.
  run_steps.
Qed.

Definition pushZeroL (Ls : list bool) : list bool :=
  match Ls with
  | [] => []
  | false :: rest => true :: rest
  | true :: rest => true :: rest
  end.

Lemma validL_oneRuns (k : nat) (Ls : list bool) (hL : validL Ls = true) :
  validL (oneRuns k Ls) = true.
Proof.
  induction k as [| k ih].
  - exact hL.
  - exact ih.
Qed.

Lemma isRAL_oneRuns_succ (k : nat) (Ls : list bool) (h : isRAL (oneRuns k Ls) = true) :
  isRAL (oneRuns (S k) Ls) = true.
Proof.
  destruct k as [| k].
  - destruct Ls as [| [|] Ls']; cbn in *; congruence || reflexivity.
  - reflexivity.
Qed.

Lemma zero_cons_encL (Ls : list bool) (h : isRAL Ls = true) :
  S0 >> encL Ls = encL (pushZeroL Ls).
Proof.
  destruct Ls as [| [|] rest].
  - cbn [encL pushZeroL]. exact zero_cons_0inf.
  - discriminate h.
  - reflexivity.
Qed.

Lemma validL_pushZeroL (Ls : list bool) (hL : validL Ls = true) (hRAL : isRAL Ls = true) :
  validL (pushZeroL Ls) = true.
Proof.
  destruct Ls as [| [|] [| [|] rest]]; cbn in *; congruence || reflexivity.
Qed.

(* Atomic multi-step machine rules *)

Lemma raw_RA_1 (Lb Rb : side) :
  ((S1 >> S0 >> Lb) {{A}}> (S1 >> Rb)) -[ tm ]->+
    ((S1 >> S0 >> S1 >> Lb) {{A}}> Rb).
Proof. run_steps. Qed.

Lemma raw_RA_010 (Lb Rb : side) :
  ((S1 >> S0 >> Lb) {{A}}> (S0 >> S1 >> S0 >> Rb)) -[ tm ]->+
    ((S1 >> S0 >> S1 >> S1 >> S0 >> Lb) {{A}}> Rb).
Proof. run_steps. Qed.

Lemma raw_RA_0101 (Lb Rb : side) :
  ((S1 >> S0 >> Lb) {{A}}> (S0 >> S1 >> S0 >> S1 >> Rb)) -[ tm ]->+
    ((S1 >> S0 >> S1 >> S1 >> S1 >> S0 >> Lb) {{A}}> Rb).
Proof.
  exact (progress_trans tm _ _ _
    (raw_RA_010 Lb (S1 >> Rb))
    (raw_RA_1 (S1 >> S1 >> S0 >> Lb) Rb)).
Qed.

Lemma raw_RA_00 (Lb Rb : side) :
  ((S1 >> S0 >> Lb) {{A}}> (S0 >> S0 >> Rb)) -[ tm ]->+
    (Lb <{{D}} (S1 >> S1 >> S0 >> S1 >> Rb)).
Proof. run_steps. Qed.

Lemma raw_RA_011 (Lb Rb : side) :
  ((S1 >> S0 >> Lb) {{A}}> (S0 >> S1 >> S1 >> Rb)) -[ tm ]->+
    (Lb <{{D}} (S1 >> S1 >> S0 >> S1 >> S0 >> Rb)).
Proof. run_steps. Qed.

Lemma raw_D1_combined (Rb : side) :
  ((S1 >> 0inf) <{{D}} (S1 >> S1 >> Rb)) -[ tm ]->+
    ((S1 >> S0 >> S1 >> S1 >> S1 >> 0inf) {{A}}> (S0 >> S1 >> Rb)).
Proof. run_steps. Qed.

Lemma raw_RAE_35_base (Rb : side) :
  ((S1 >> S0 >> S1 >> S1 >> S1 >> 0inf) {{A}}>
    (S0 >> S1 >> S1 >> S0 >> S1 >> Rb)) -[ tm ]->+
    ((S1 >> S0 >> S1 >> S1 >> S0 >> S1 >> S1 >> S1 >> S1 >> 0inf) {{A}}>
      (S0 >> S1 >> Rb)).
Proof. run_steps. Qed.

Lemma raw_RAE_35_ext (Lb Rb : side) :
  ((S1 >> S0 >> S1 >> S1 >> S1 >> S0 >> S1 >> Lb) {{A}}>
    (S0 >> S1 >> S1 >> S0 >> S1 >> Rb)) -[ tm ]->+
    ((S1 >> S0 >> S1 >> S1 >> S0 >> S1 >> S1 >> S1 >> S1 >> S1 >> Lb) {{A}}>
      (S0 >> S1 >> Rb)).
Proof. run_steps. Qed.

Lemma raw_LD_empty (Rb : side) :
  (0inf <{{D}} Rb) -[ tm ]->+ ((S1 >> S0 >> S1 >> 0inf) {{A}}> Rb).
Proof. run_steps. Qed.

Lemma raw_LD_1_R0 (Rb : side) :
  ((S1 >> 0inf) <{{D}} (S0 >> Rb)) -[ tm ]->+ ((S1 >> S0 >> S1 >> 0inf) {{A}}> Rb).
Proof. run_steps. Qed.

Lemma raw_LD_11 (Lb Rb : side) :
  ((S1 >> S1 >> Lb) <{{D}} Rb) -[ tm ]->+ (Lb <{{D}} (S0 >> S1 >> Rb)).
Proof. run_steps. Qed.

Lemma raw_LD_110 (Lb Rb : side) :
  ((S0 >> S1 >> S1 >> Lb) <{{D}} Rb) -[ tm ]->+ (Lb <{{D}} (S0 >> S1 >> S0 >> Rb)).
Proof. run_steps. Qed.

Lemma raw_LD_101_R0 (Lb Rb : side) :
  ((S1 >> S0 >> S1 >> Lb) <{{D}} (S0 >> Rb)) -[ tm ]->+
    ((S1 >> S0 >> S1 >> S1 >> Lb) {{A}}> Rb).
Proof. run_steps. Qed.

Fixpoint stepRALoop (k : nat) (Ls : list bool) (Rs : list RTok) : SegState :=
  match Rs with
  | [] => mkSeg mLD1 0 (oneRuns k Ls) [r0; r0; r1]
  | r0 :: Rs' => stepRALoop (S k) Ls Rs'
  | r1 :: Rs1 =>
    match Rs1 with
    | [] => mkSeg mRA 2 (pushZeroL (oneRuns k Ls)) []
    | r0 :: Rs2 =>
      match Rs2 with
      | [] => mkSeg mLD1 0 (oneRuns k Ls) [r0; r0; r1]
      | r0 :: Rs' => mkSeg mLD1 0 (oneRuns k Ls) (r0 :: r0 :: r1 :: r1 :: Rs')
      | r1 :: Rs' => mkSeg mLD1 0 (oneRuns k Ls) (r0 :: r0 :: r1 :: r2 :: Rs')
      | r2 :: Rs' => mkSeg mLD1 0 (oneRuns k Ls) (r0 :: r0 :: r1 :: r3 :: Rs')
      | r3 :: Rs' => mkSeg mLD1 0 (oneRuns k Ls) (r0 :: r0 :: r1 :: r3 :: Rs')
      end
    | r1 :: Rs' => mkSeg mRA 3 (pushZeroL (oneRuns k Ls)) Rs'
    | r2 :: Rs' => mkSeg mRA 2 (pushZeroL (oneRuns k Ls)) (r1 :: Rs')
    | r3 :: Rs' => mkSeg mRA 2 (pushZeroL (oneRuns k Ls)) (r2 :: Rs')
    end
  | r2 :: Rs' => mkSeg mLD1 0 (oneRuns k Ls) (r0 :: r0 :: r1 :: r0 :: Rs')
  | r3 :: Rs' => mkSeg mLD1 0 (oneRuns k Ls) (r0 :: r0 :: r1 :: r1 :: Rs')
  end.

Lemma reach_RA_sweep (Rs : list RTok) :
  forall (k : nat) (Ls : list bool),
    validL Ls = true ->
    isRAL (oneRuns k Ls) = true ->
    isRARState (evalR Rs) = true ->
    ValidSeg (stepRALoop k Ls Rs) /\
      (evalCfg (mkSeg mRA k Ls Rs) -[ tm ]->+ evalCfg (stepRALoop k Ls Rs)).
Proof.
  induction Rs as [| r Rs' ih]; intros k Ls hL hRAL hR.
  - split.
    + split; [exact (validL_oneRuns k Ls hL) |].
      cbn [stepRALoop validMode Nat.eqb startsWith00 isLD1RState evalR dfaStep].
      rewrite hRAL. reflexivity.
    + cbn [stepRALoop evalCfg oneRuns encR].
      pose proof (raw_RA_00 (encL (oneRuns k Ls)) 0inf) as h0.
      rewrite !zero_cons_0inf in h0. exact h0.
  - destruct r.
    + assert (hR' : isRARState (evalR Rs') = true).
      { cbn [evalR] in hR. destruct (evalR Rs'); cbn in *; discriminate || reflexivity. }
      pose proof (isRAL_oneRuns_succ k Ls hRAL) as hRAL'.
      destruct (ih (S k) Ls hL hRAL' hR') as [hv' hstep'].
      split; [exact hv' |].
      eapply progress_trans; [| exact hstep'].
      cbn [evalCfg oneRuns encL encR].
      exact (raw_RA_1 (encL (oneRuns k Ls)) (encR Rs')).
    + destruct Rs' as [| t2 Rs2].
      * split.
        -- split; [exact (validL_pushZeroL (oneRuns k Ls) (validL_oneRuns k Ls hL) hRAL) | reflexivity].
        -- cbn [stepRALoop evalCfg oneRuns encL encR].
           rewrite <- (zero_cons_encL (oneRuns k Ls) hRAL).
           pose proof (raw_RA_010 (encL (oneRuns k Ls)) 0inf) as h0.
           rewrite !zero_cons_0inf in h0. exact h0.
      * destruct t2.
        -- destruct Rs2 as [| t3 Rs3].
           ++ split.
              ** split; [exact (validL_oneRuns k Ls hL) |].
                 cbn [stepRALoop validMode Nat.eqb startsWith00 isLD1RState evalR dfaStep].
                 rewrite hRAL. reflexivity.
              ** cbn [stepRALoop evalCfg oneRuns encR].
                 pose proof (raw_RA_011 (encL (oneRuns k Ls)) 0inf) as h0.
                 rewrite !zero_cons_0inf in h0. exact h0.
           ++ destruct t3.
              ** split.
                 --- split; [exact (validL_oneRuns k Ls hL) |].
                     cbn [stepRALoop validMode Nat.eqb startsWith00 evalR] in *.
                     rewrite hRAL. cbn [andb].
                     destruct (evalR Rs3); cbn in *; discriminate || reflexivity.
                 --- cbn [stepRALoop evalCfg oneRuns encR].
                     exact (raw_RA_011 (encL (oneRuns k Ls)) (S1 >> encR Rs3)).
              ** split.
                 --- split; [exact (validL_oneRuns k Ls hL) |].
                     cbn [stepRALoop validMode Nat.eqb startsWith00 evalR] in *.
                     rewrite hRAL. cbn [andb].
                     destruct (evalR Rs3); cbn in *; discriminate || reflexivity.
                 --- cbn [stepRALoop evalCfg oneRuns encR].
                     exact (raw_RA_011 (encL (oneRuns k Ls)) (S0 >> S1 >> encR Rs3)).
              ** split.
                 --- split; [exact (validL_oneRuns k Ls hL) |].
                     cbn [stepRALoop validMode Nat.eqb startsWith00 evalR] in *.
                     rewrite hRAL. cbn [andb].
                     destruct (evalR Rs3); cbn in *; discriminate || reflexivity.
                 --- cbn [stepRALoop evalCfg oneRuns encR].
                     exact (raw_RA_011 (encL (oneRuns k Ls)) (S0 >> S0 >> S1 >> encR Rs3)).
              ** exfalso. cbn [evalR] in hR.
                 destruct (evalR Rs3); cbn in hR; discriminate.
        -- split.
           ++ split; [exact (validL_pushZeroL (oneRuns k Ls) (validL_oneRuns k Ls hL) hRAL) |].
              cbn [stepRALoop validMode oneRuns isRAL andb].
              cbn [evalR] in hR.
              destruct (evalR Rs2); cbn in *; discriminate || reflexivity.
           ++ cbn [stepRALoop evalCfg oneRuns encL encR].
              rewrite <- (zero_cons_encL (oneRuns k Ls) hRAL).
              exact (raw_RA_0101 (encL (oneRuns k Ls)) (encR Rs2)).
        -- split.
           ++ split; [exact (validL_pushZeroL (oneRuns k Ls) (validL_oneRuns k Ls hL) hRAL) |].
              cbn [stepRALoop validMode oneRuns isRAL andb evalR] in *.
              destruct (evalR Rs2); cbn in *; discriminate || reflexivity.
           ++ cbn [stepRALoop evalCfg oneRuns encL encR].
              rewrite <- (zero_cons_encL (oneRuns k Ls) hRAL).
              exact (raw_RA_010 (encL (oneRuns k Ls)) (S0 >> S1 >> encR Rs2)).
        -- split.
           ++ split; [exact (validL_pushZeroL (oneRuns k Ls) (validL_oneRuns k Ls hL) hRAL) |].
              cbn [stepRALoop validMode oneRuns isRAL andb evalR] in *.
              destruct (evalR Rs2); cbn in *; discriminate || reflexivity.
           ++ cbn [stepRALoop evalCfg oneRuns encL encR].
              rewrite <- (zero_cons_encL (oneRuns k Ls) hRAL).
              exact (raw_RA_010 (encL (oneRuns k Ls)) (S0 >> S0 >> S1 >> encR Rs2)).
    + split.
      * split; [exact (validL_oneRuns k Ls hL) |].
        cbn [stepRALoop validMode Nat.eqb startsWith00 evalR] in *.
        rewrite hRAL. cbn [andb].
        destruct (evalR Rs'); cbn in *; discriminate || reflexivity.
      * cbn [stepRALoop evalCfg oneRuns encR].
        exact (raw_RA_00 (encL (oneRuns k Ls)) (S1 >> encR Rs')).
    + split.
      * split; [exact (validL_oneRuns k Ls hL) |].
        cbn [stepRALoop validMode Nat.eqb startsWith00 evalR] in *.
        rewrite hRAL. cbn [andb].
        destruct (evalR Rs'); cbn in *; discriminate || reflexivity.
      * cbn [stepRALoop evalCfg oneRuns encR].
        exact (raw_RA_00 (encL (oneRuns k Ls)) (S0 >> S1 >> encR Rs')).
Qed.

Lemma step_RA_sound (k : nat) (Ls : list bool) (Rs : list RTok)
    (hv : ValidSeg (mkSeg mRA k Ls Rs)) :
  ValidSeg (stepRALoop k Ls Rs) /\
    (evalCfg (mkSeg mRA k Ls Rs) -[ tm ]->+ evalCfg (stepRALoop k Ls Rs)).
Proof.
  destruct hv as [hL hM].
  cbn [validMode] in hM.
  apply Bool.andb_true_iff in hM.
  exact (reach_RA_sweep Rs k Ls hL (proj1 hM) (proj2 hM)).
Qed.

Definition stepRAE (Ls : list bool) (Rs : list RTok) : SegState :=
  match Rs with
  | r1 :: r1 :: Rs2 =>
    let dst := if rstate_eqb (evalR Rs2) sE then mRAE else mRA in
    mkSeg dst 3 (true :: false :: false :: Ls) Rs2
  | r1 :: r0 :: r1 :: Rs3 =>
    match Ls with
    | [] => mkSeg mRA 2 [true; false; false; false] (r1 :: Rs3)
    | _ :: Ls'' => mkSeg mRA 2 (true :: false :: false :: false :: false :: Ls'') (r1 :: Rs3)
    end
  | _ => mkSeg mRA 2 [] []
  end.

Lemma step_RAE_sound (k : nat) (Ls : list bool) (Rs : list RTok)
    (hv : ValidSeg (mkSeg mRAE k Ls Rs)) :
  ValidSeg (stepRAE Ls Rs) /\
    (evalCfg (mkSeg mRAE k Ls Rs) -[ tm ]->+ evalCfg (stepRAE Ls Rs)).
Proof.
  destruct hv as [hL hM].
  cbn [validMode] in hM.
  apply Bool.andb_true_iff in hM. destruct hM as [hM1 hRE].
  apply Bool.andb_true_iff in hM1. destruct hM1 as [hk hELS].
  apply Nat.eqb_eq in hk. subst k.
  apply rstate_eqb_eq in hRE.
  destruct Rs as [| t0 Rs1]; [cbn in hRE; discriminate |].
  destruct t0; try (exfalso; cbn [evalR] in hRE; destruct (evalR Rs1); cbn in hRE; discriminate).
  destruct Rs1 as [| t1 Rs2]; [cbn in hRE; discriminate |].
  destruct t1.
  - destruct Rs2 as [| t2 Rs3]; [cbn in hRE; discriminate |].
    destruct t2; try (exfalso; cbn [evalR] in hRE; destruct (evalR Rs3); cbn in hRE; discriminate).
    assert (hRnew : isRARState (evalR (r1 :: Rs3)) = true).
    { cbn [evalR] in hRE |- *. destruct (evalR Rs3); cbn in *; discriminate || reflexivity. }
    destruct Ls as [| b Ls''].
    + split.
      * split; [reflexivity | cbn [stepRAE validMode oneRuns isRAL andb]; exact hRnew].
      * cbn [stepRAE evalCfg oneRuns encL encR]. exact (raw_RAE_35_base (encR Rs3)).
    + destruct b; [| cbn in hELS; discriminate].
      assert (hL'' : validL Ls'' = true).
      { destruct Ls'' as [| [|] ?]; cbn in hL |- *; exact hL || discriminate || reflexivity. }
      split.
      * split; [exact hL'' | cbn [stepRAE validMode oneRuns isRAL andb]; exact hRnew].
      * cbn [stepRAE evalCfg oneRuns encL encR]. exact (raw_RAE_35_ext (encL Ls'') (encR Rs3)).
  - cbn [stepRAE].
    pose proof (raw_RA_0101 (encL (oneRuns 3 Ls)) (encR Rs2)) as hstep0.
    destruct (rstate_eqb (evalR Rs2) sE) eqn:heq.
    + split.
      * split; [exact hL | cbn [validMode Nat.eqb isRAELS andb]; exact heq].
      * exact hstep0.
    + split.
      * split; [exact hL |].
        cbn [validMode oneRuns isRAL andb].
        cbn [evalR] in hRE.
        destruct (evalR Rs2); cbn in *; discriminate || reflexivity.
      * exact hstep0.
  - exfalso; cbn [evalR] in hRE; destruct (evalR Rs2); cbn in hRE; discriminate.
  - exfalso; cbn [evalR] in hRE; destruct (evalR Rs2); cbn in hRE; discriminate.
Qed.

Definition stepLD1 (Ls : list bool) (Rs : list RTok) : SegState :=
  match Ls with
  | [] => mkSeg mRA 1 [] Rs
  | false :: [] =>
    match Rs with
    | r0 :: r0 :: Rs' =>
      let dst := if rstate_eqb (evalR (r1 :: Rs')) sE then mRAE else mRA in
      mkSeg dst 3 [] (r1 :: Rs')
    | _ => mkSeg mRA 1 [] Rs
    end
  | false :: false :: Ls' => mkSeg mLD0 0 Ls' (r1 :: Rs)
  | _ => mkSeg mRA 1 [] Rs
  end.

Lemma step_LD1_sound (k : nat) (Ls : list bool) (Rs : list RTok)
    (hv : ValidSeg (mkSeg mLD1 k Ls Rs)) :
  ValidSeg (stepLD1 Ls Rs) /\
    (evalCfg (mkSeg mLD1 k Ls Rs) -[ tm ]->+ evalCfg (stepLD1 Ls Rs)).
Proof.
  destruct hv as [hL hM].
  cbn [validMode] in hM.
  apply Bool.andb_true_iff in hM. destruct hM as [hM1 hR].
  apply Bool.andb_true_iff in hM1. destruct hM1 as [hM2 h00].
  apply Bool.andb_true_iff in hM2. destruct hM2 as [hk hRAL].
  apply Nat.eqb_eq in hk. subst k.
  destruct Ls as [| b0 Ls1].
  - split.
    + split; [reflexivity |].
      cbn [stepLD1 validMode oneRuns isRAL andb].
      destruct (evalR Rs); cbn in *; discriminate || reflexivity.
    + cbn [stepLD1 evalCfg oneRuns encL]. exact (raw_LD_empty (encR Rs)).
  - destruct b0; [cbn in hRAL; discriminate |].
    destruct Ls1 as [| b1 Ls2].
    + destruct Rs as [| t0 Rs1]; [cbn in h00; discriminate |].
      destruct t0; try (cbn in h00; discriminate).
      destruct Rs1 as [| t1 Rs']; [cbn in h00; discriminate |].
      destruct t1; try (cbn in h00; discriminate).
      cbn [stepLD1].
      pose proof (raw_D1_combined (encR Rs')) as hstep0.
      destruct (rstate_eqb (evalR (r1 :: Rs')) sE) eqn:heq.
      * split.
        -- split; [reflexivity | cbn [validMode Nat.eqb isRAELS andb]; exact heq].
        -- exact hstep0.
      * split.
        -- split; [reflexivity |].
           cbn [validMode oneRuns isRAL andb].
           cbn [evalR] in hR, heq |- *.
           destruct (evalR Rs'); cbn in *; discriminate || reflexivity.
        -- exact hstep0.
    + destruct b1; [cbn in hRAL; discriminate |].
      split.
      * split; [exact hL |].
        cbn [stepLD1 validMode Nat.eqb startsWith1 evalR andb].
        destruct (evalR Rs); cbn in *; discriminate || reflexivity.
      * cbn [stepLD1 evalCfg oneRuns encL encR].
        exact (raw_LD_11 (encL Ls2) (encR Rs)).
Qed.

Definition stepLD0 (Ls : list bool) (Rs : list RTok) : option SegState :=
  match Ls with
  | [] => Some (mkSeg mRA 1 [] Rs)
  | false :: [] =>
    match Rs with
    | r1 :: Rs' => Some (mkSeg mRA 1 [] (r0 :: Rs'))
    | _ => None
    end
  | true :: [] => None
  | false :: false :: Ls' => Some (mkSeg mLD0 0 Ls' (r1 :: Rs))
  | true :: false :: Ls' =>
    match Rs with
    | r1 :: Rs' => Some (mkSeg mLD0 0 Ls' (r1 :: r2 :: Rs'))
    | _ => None
    end
  | false :: true :: Ls' =>
    match Rs with
    | r1 :: Rs' => Some (mkSeg mRA 2 Ls' (r0 :: Rs'))
    | _ => None
    end
  | true :: true :: _ => None
  end.

Lemma step_LD0_sound (k : nat) (Ls : list bool) (Rs : list RTok) (s' : SegState)
    (hv : ValidSeg (mkSeg mLD0 k Ls Rs)) (h : stepLD0 Ls Rs = Some s') :
  ValidSeg s' /\ (evalCfg (mkSeg mLD0 k Ls Rs) -[ tm ]->+ evalCfg s').
Proof.
  destruct hv as [hL hM].
  cbn [validMode] in hM.
  apply Bool.andb_true_iff in hM. destruct hM as [hM1 hRG].
  apply Bool.andb_true_iff in hM1. destruct hM1 as [hk h1].
  apply Nat.eqb_eq in hk. subst k.
  apply rstate_eqb_eq in hRG.
  destruct Rs as [| t0 Rs']; [cbn in h1; discriminate |].
  destruct t0; try (cbn in h1; discriminate).
  destruct Ls as [| b0 Ls1].
  - injection h as <-.
    split.
    + split; [reflexivity | cbn [validMode oneRuns isRAL andb]; rewrite hRG; reflexivity].
    + cbn [evalCfg oneRuns encL]. exact (raw_LD_empty (encR (r1 :: Rs'))).
  - destruct b0.
    + destruct Ls1 as [| b1 Ls2]; [cbn in h; discriminate |].
      destruct b1; [cbn in hL; discriminate |].
      injection h as <-.
      split.
      * split; [exact hL |].
        cbn [validMode Nat.eqb startsWith1 evalR andb] in *.
        destruct (evalR Rs'); cbn in *; discriminate || reflexivity.
      * cbn [evalCfg oneRuns encL encR].
        exact (raw_LD_110 (encL Ls2) (S0 >> S1 >> encR Rs')).
    + destruct Ls1 as [| b1 Ls2].
      * injection h as <-.
        split.
        -- split; [reflexivity |].
           cbn [validMode oneRuns isRAL evalR andb] in *.
           destruct (evalR Rs'); cbn in *; discriminate || reflexivity.
        -- cbn [evalCfg oneRuns encL encR].
           exact (raw_LD_1_R0 (S1 >> encR Rs')).
      * destruct b1.
        -- injection h as <-.
           assert (hL2 : validL Ls2 = true).
           { destruct Ls2 as [| [|] ?]; cbn in hL |- *; exact hL || discriminate || reflexivity. }
           split.
           ++ split; [exact hL2 |].
              cbn [validMode oneRuns isRAL evalR andb] in *.
              destruct (evalR Rs'); cbn in *; discriminate || reflexivity.
           ++ cbn [evalCfg oneRuns encL encR].
              exact (raw_LD_101_R0 (encL Ls2) (S1 >> encR Rs')).
        -- injection h as <-.
           split.
           ++ split; [exact hL |].
              cbn [validMode Nat.eqb startsWith1 andb].
              change (evalR (r1 :: r1 :: Rs')) with (dfaStep r1 (evalR (r1 :: Rs'))).
              rewrite hRG. reflexivity.
           ++ cbn [evalCfg oneRuns encL encR].
              exact (raw_LD_11 (encL Ls2) (encR (r1 :: Rs'))).
Qed.

Definition stepMacro (s : SegState) : option SegState :=
  let '(mkSeg m k Ls Rs) := s in
  match m with
  | mRA => Some (stepRALoop k Ls Rs)
  | mRAE => Some (stepRAE Ls Rs)
  | mLD1 => Some (stepLD1 Ls Rs)
  | mLD0 => stepLD0 Ls Rs
  end.

Lemma segmented_step_sound (s s' : SegState) (hv : ValidSeg s)
    (h : stepMacro s = Some s') :
  ValidSeg s' /\ (evalCfg s -[ tm ]->+ evalCfg s').
Proof.
  destruct s as [m k Ls Rs].
  destruct m; cbn [stepMacro] in h.
  - injection h as <-. exact (step_RA_sound k Ls Rs hv).
  - injection h as <-. exact (step_RAE_sound k Ls Rs hv).
  - injection h as <-. exact (step_LD1_sound k Ls Rs hv).
  - exact (step_LD0_sound k Ls Rs s' hv h).
Qed.

(* ========================================================================== *)
(* Section 3: Universal Call-Return Parity Conservation Theorem               *)
(* ========================================================================== *)

Fixpoint lead0 (Rs : list RTok) : nat :=
  match Rs with
  | r0 :: rest => S (lead0 rest)
  | _ => 0
  end.

Fixpoint drop0 (Rs : list RTok) : list RTok :=
  match Rs with
  | r0 :: rest => drop0 rest
  | _ => Rs
  end.

Lemma stepRALoop_drop0 (Rs : list RTok) :
  forall (k : nat) (Ls : list bool),
    stepRALoop k Ls Rs = stepRALoop (k + lead0 Rs) Ls (drop0 Rs).
Proof.
  induction Rs as [| r rest ih]; intros k Ls.
  - cbn [lead0 drop0]. rewrite Nat.add_0_r. reflexivity.
  - destruct r; cbn [lead0 drop0]; try (rewrite Nat.add_0_r; reflexivity).
    cbn [stepRALoop]. rewrite (ih (S k) Ls). f_equal. lia.
Qed.

Lemma isRARState_drop0 (Rs : list RTok) (hR : isRARState (evalR Rs) = true) :
  isRARState (evalR (drop0 Rs)) = true.
Proof.
  induction Rs as [| r rest ih].
  - exact hR.
  - destruct r; try exact hR.
    apply ih. cbn [evalR] in hR.
    destruct (evalR rest); cbn in *; discriminate || reflexivity.
Qed.

Lemma drop0_head_ne_r0 (Rs : list RTok) :
  match drop0 Rs with
  | r0 :: _ => False
  | _ => True
  end.
Proof.
  induction Rs as [| r rest ih]; [exact I |].
  destruct r; [exact ih | exact I | exact I | exact I].
Qed.

Definition GoodRetR (Rs : list RTok) : Prop :=
  evalR Rs = sG /\
  ((exists Us, Rs = r1 :: r0 :: r0 :: r1 :: Us) \/
   (exists Us, Rs = r1 :: r1 :: Us) \/
   (exists Us, Rs = r1 :: r2 :: Us)).

Lemma goodRetR_startsWith1 {Rs : list RTok} (h : GoodRetR Rs) :
  startsWith1 Rs = true.
Proof.
  destruct h as [_ [[Us ->] | [[Us ->] | [Us ->]]]]; reflexivity.
Qed.

Lemma goodRetR_push_r1 {Rs : list RTok} (h : GoodRetR Rs) :
  GoodRetR (r1 :: Rs).
Proof.
  destruct h as [hG hShape].
  split.
  - cbn [evalR]. rewrite hG. reflexivity.
  - right. left.
    destruct hShape as [[Us ->] | [[Us ->] | [Us ->]]].
    + exists (r0 :: r0 :: r1 :: Us). reflexivity.
    + exists (r1 :: Us). reflexivity.
    + exists (r2 :: Us). reflexivity.
Qed.

Lemma goodRetR_push_r1_r2 {Rs' : list RTok} (h : GoodRetR (r1 :: Rs')) :
  GoodRetR (r1 :: r2 :: Rs').
Proof.
  destruct h as [hG _].
  split.
  - cbn [evalR] in hG |- *.
    destruct (evalR Rs'); cbn in *; congruence || discriminate.
  - right. right. exists Rs'. reflexivity.
Qed.

Lemma goodRetR_lead0_replace_r0 {Rs' : list RTok} (h : GoodRetR (r1 :: Rs')) :
  Nat.even (lead0 (r0 :: Rs')) = false.
Proof.
  destruct h as [_ [[Us hEq] | [[Us hEq] | [Us hEq]]]];
    injection hEq as ->; reflexivity.
Qed.

Lemma validL_oneRuns_tail (k : nat) (Ls : list bool) (hL : validL Ls = true) :
  validL (true :: oneRuns (S k) Ls) = true.
Proof.
  cbn [oneRuns validL].
  exact (validL_oneRuns k Ls hL).
Qed.

Lemma mLD0_drain_zeros (m : nat) (L_bot : list bool) (hL : validL L_bot = true) :
  forall Rs, GoodRetR Rs ->
    Leads (evalCfg (mkSeg mLD0 0 (oneRuns m L_bot) Rs))
      (fun cfg => exists R', GoodRetR R' /\
        cfg = evalCfg (mkSeg mLD0 0 (if Nat.even m then L_bot else false :: L_bot) R')).
Proof.
  induction m as [m ih] using strong_induction.
  intros Rs hGood.
  destruct m as [| [| m']].
  - intros n hn. exists n, (evalCfg (mkSeg mLD0 0 L_bot Rs)).
    split; [lia | split; [exists Rs; split; [exact hGood | reflexivity] | exact hn]].
  - intros n hn. exists n, (evalCfg (mkSeg mLD0 0 (false :: L_bot) Rs)).
    split; [lia | split; [exists Rs; split; [exact hGood | reflexivity] | exact hn]].
  - assert (hv : ValidSeg (mkSeg mLD0 0 (false :: false :: oneRuns m' L_bot) Rs)).
    { split; [exact (validL_oneRuns (S (S m')) L_bot hL) |].
      cbn [validMode Nat.eqb andb].
      rewrite (goodRetR_startsWith1 hGood), (proj1 hGood). reflexivity. }
    pose proof (proj2 (step_LD0_sound 0 (false :: false :: oneRuns m' L_bot) Rs
      (mkSeg mLD0 0 (oneRuns m' L_bot) (r1 :: Rs)) hv eq_refl)) as hstep.
    cbn [oneRuns Nat.even].
    exact (Leads_of_stepPlus_leads hstep (ih m' ltac:(lia) (r1 :: Rs) (goodRetR_push_r1 hGood))).
Qed.

Lemma mLD1_return_leads (kp : nat) (L_bot : list bool) (hL : validL L_bot = true)
    (Us : list RTok) (hR : isLD1RState (evalR (r0 :: r0 :: r1 :: Us)) = true) :
  Leads (evalCfg (mkSeg mLD1 0 (oneRuns (S (S kp)) L_bot) (r0 :: r0 :: r1 :: Us)))
    (fun cfg => exists R', GoodRetR R' /\
      cfg = evalCfg (mkSeg mLD0 0 (if Nat.even (S (S kp)) then L_bot else false :: L_bot) R')).
Proof.
  assert (hv1 : ValidSeg (mkSeg mLD1 0 (oneRuns (S (S kp)) L_bot) (r0 :: r0 :: r1 :: Us))).
  { split; [exact (validL_oneRuns (S (S kp)) L_bot hL) |].
    cbn [validMode Nat.eqb oneRuns isRAL startsWith00 andb]. exact hR. }
  pose proof (step_LD1_sound 0 (oneRuns (S (S kp)) L_bot) (r0 :: r0 :: r1 :: Us) hv1) as h1.
  cbn [oneRuns stepLD1] in h1.
  assert (hGood : GoodRetR (r1 :: r0 :: r0 :: r1 :: Us)).
  { split; [| left; exists Us; reflexivity].
    pose proof (proj2 (proj1 h1)) as hm1.
    cbn [validMode Nat.eqb startsWith1 andb] in hm1.
    apply rstate_eqb_eq in hm1. exact hm1. }
  cbn [oneRuns Nat.even].
  exact (Leads_of_stepPlus_leads (proj2 h1) (mLD0_drain_zeros kp L_bot hL _ hGood)).
Qed.

Theorem callRA_advances_budget :
  forall (n : nat) (k : nat) (L_bot : list bool) (Rs : list RTok),
    2 <= k + lead0 Rs ->
    ValidSeg (mkSeg mRA k L_bot Rs) ->
    halts_in tm (evalCfg (mkSeg mRA k L_bot Rs)) n ->
    exists m d, m < n /\
      (exists R', GoodRetR R' /\
        d = evalCfg (mkSeg mLD0 0
          (if Nat.even (k + lead0 Rs) then L_bot else false :: L_bot) R')) /\
      halts_in tm d m.
Proof.
  intro n.
  induction n as [n ih] using strong_induction.
  intros k L_bot Rs hk hv hHalt.
  pose proof (proj1 hv) as hL.
  pose proof (step_RA_sound k L_bot Rs hv) as hRA.
  destruct (Advances_of_stepPlus (proj2 hRA) (@eq_refl _ _) n hHalt)
    as [n1 [d1 [hn1lt [heq1 hHalt1]]]].
  subst d1.
  rewrite (stepRALoop_drop0 Rs k L_bot) in hRA, hHalt1.
  assert (hR0 : isRARState (evalR Rs) = true).
  { pose proof (proj2 hv) as hm. cbn [validMode] in hm.
    apply Bool.andb_true_iff in hm. exact (proj2 hm). }
  pose proof (isRARState_drop0 Rs hR0) as hRdrop.
  pose proof (drop0_head_ne_r0 Rs) as hNoR0.
  destruct (k + lead0 Rs) as [| [| kp]] eqn:hkp; [lia | lia |].
  assert (hRecCase :
    forall (k_next : nat) (R_next : list RTok),
      2 <= k_next ->
      ValidSeg (mkSeg mRA k_next (true :: oneRuns (S kp) L_bot) R_next) ->
      halts_in tm (evalCfg (mkSeg mRA k_next (true :: oneRuns (S kp) L_bot) R_next)) n1 ->
      exists m d, m < n /\
        (exists R', GoodRetR R' /\
          d = evalCfg (mkSeg mLD0 0
            (if Nat.even (S (S kp)) then L_bot else false :: L_bot) R')) /\
        halts_in tm d m).
  { intros k_next R_next hk_next hv_sub hHalt_sub.
    destruct (ih n1 hn1lt k_next (true :: oneRuns (S kp) L_bot) R_next
      ltac:(lia) hv_sub hHalt_sub)
      as [n2 [d2 [hn2lt [[R1 [hGood1 heq2]] hHalt2]]]].
    subst d2.
    destruct hGood1 as [hG1 hSh1].
    assert (hR1_ex : exists R1', R1 = r1 :: R1').
    { destruct hSh1 as [[Us ->] | [[Us ->] | [Us ->]]]; eexists; reflexivity. }
    destruct hR1_ex as [R1' ->].
    assert (hGood1' : GoodRetR (r1 :: R1')) by (split; assumption).
    destruct (Nat.even (k_next + lead0 R_next)) eqn:hPar.
    - assert (hv_ld0 : ValidSeg (mkSeg mLD0 0 (true :: false :: oneRuns kp L_bot) (r1 :: R1'))).
      { split; [exact (validL_oneRuns_tail kp L_bot hL) |].
        cbn [validMode Nat.eqb startsWith1 andb]. rewrite hG1. reflexivity. }
      pose proof (proj2 (step_LD0_sound 0 (true :: false :: oneRuns kp L_bot) (r1 :: R1')
        (mkSeg mLD0 0 (oneRuns kp L_bot) (r1 :: r2 :: R1')) hv_ld0 eq_refl)) as hstep_10.
      pose proof (goodRetR_push_r1_r2 hGood1') as hGood2.
      pose proof (Leads_of_stepPlus_leads hstep_10 (mLD0_drain_zeros kp L_bot hL _ hGood2)) as hLeads.
      cbn [oneRuns] in hHalt2.
      destruct (hLeads n2 hHalt2) as [m [d [hmn2 [hd hHm]]]].
      cbn [Nat.even].
      exists m, d. repeat split; [lia | exact hd | exact hHm].
    - assert (hv_ld0 : ValidSeg (mkSeg mLD0 0 (false :: true :: oneRuns (S kp) L_bot) (r1 :: R1'))).
      { split; [exact (validL_oneRuns_tail kp L_bot hL) |].
        cbn [validMode Nat.eqb startsWith1 andb]. rewrite hG1. reflexivity. }
      pose proof (step_LD0_sound 0 (false :: true :: oneRuns (S kp) L_bot) (r1 :: R1')
        (mkSeg mRA 2 (oneRuns (S kp) L_bot) (r0 :: R1')) hv_ld0 eq_refl) as hstep_01.
      destruct (Advances_of_stepPlus (proj2 hstep_01) (@eq_refl _ _) n2 hHalt2)
        as [n3 [d3 [hn3lt [heq3 hHalt3]]]].
      subst d3.
      pose proof (goodRetR_lead0_replace_r0 hGood1') as hOddLead.
      destruct (ih n3 ltac:(lia) 2 (oneRuns (S kp) L_bot) (r0 :: R1')
        ltac:(lia) (proj1 hstep_01) hHalt3)
        as [n4 [d4 [hn4lt [[R2 [hGood2 heq4]] hHalt4]]]].
      subst d4.
      cbn [Nat.add] in hHalt4.
      change (Nat.even (S (S (lead0 (r0 :: R1'))))) with (Nat.even (lead0 (r0 :: R1'))) in hHalt4.
      rewrite hOddLead in hHalt4.
      pose proof (mLD0_drain_zeros (S (S kp)) L_bot hL R2 hGood2) as hLeads.
      cbn [oneRuns] in hLeads, hHalt4.
      destruct (hLeads n4 hHalt4) as [m [d [hmn4 [hd hHm]]]].
      exists m, d. repeat split; [lia | exact hd | exact hHm]. }
  destruct (drop0 Rs) as [| t0 rest0] eqn:hD.
  - cbn [stepRALoop] in hRA, hHalt1.
    destruct (mLD1_return_leads kp L_bot hL [] eq_refl n1 hHalt1) as [m [d [hmn1 [hd hHm]]]].
    exists m, d. repeat split; [lia | exact hd | exact hHm].
  - destruct t0.
    + exact (False_ind _ hNoR0).
    + destruct rest0 as [| t1 rest1].
      * cbn [stepRALoop oneRuns pushZeroL] in hRA, hHalt1.
        exact (hRecCase 2 [] ltac:(lia) (proj1 hRA) hHalt1).
      * destruct t1.
        -- destruct rest1 as [| t2 rest2].
           ++ cbn [stepRALoop] in hRA, hHalt1.
              destruct (mLD1_return_leads kp L_bot hL [] eq_refl n1 hHalt1) as [m [d [hmn1 [hd hHm]]]].
              exists m, d. repeat split; [lia | exact hd | exact hHm].
           ++ destruct t2.
              ** cbn [stepRALoop] in hRA, hHalt1.
                 assert (hLD1R : isLD1RState (evalR (r0 :: r0 :: r1 :: r1 :: rest2)) = true).
                 { pose proof (proj2 (proj1 hRA)) as hm. cbn [validMode] in hm.
                   apply Bool.andb_true_iff in hm. exact (proj2 hm). }
                 destruct (mLD1_return_leads kp L_bot hL (r1 :: rest2) hLD1R n1 hHalt1)
                   as [m [d [hmn1 [hd hHm]]]].
                 exists m, d. repeat split; [lia | exact hd | exact hHm].
              ** cbn [stepRALoop] in hRA, hHalt1.
                 assert (hLD1R : isLD1RState (evalR (r0 :: r0 :: r1 :: r2 :: rest2)) = true).
                 { pose proof (proj2 (proj1 hRA)) as hm. cbn [validMode] in hm.
                   apply Bool.andb_true_iff in hm. exact (proj2 hm). }
                 destruct (mLD1_return_leads kp L_bot hL (r2 :: rest2) hLD1R n1 hHalt1)
                   as [m [d [hmn1 [hd hHm]]]].
                 exists m, d. repeat split; [lia | exact hd | exact hHm].
              ** cbn [stepRALoop] in hRA, hHalt1.
                 assert (hLD1R : isLD1RState (evalR (r0 :: r0 :: r1 :: r3 :: rest2)) = true).
                 { pose proof (proj2 (proj1 hRA)) as hm. cbn [validMode] in hm.
                   apply Bool.andb_true_iff in hm. exact (proj2 hm). }
                 destruct (mLD1_return_leads kp L_bot hL (r3 :: rest2) hLD1R n1 hHalt1)
                   as [m [d [hmn1 [hd hHm]]]].
                 exists m, d. repeat split; [lia | exact hd | exact hHm].
              ** exfalso. cbn [evalR] in hRdrop.
                 destruct (evalR rest2); cbn in hRdrop; discriminate.
        -- cbn [stepRALoop oneRuns pushZeroL] in hRA, hHalt1.
           exact (hRecCase 3 rest1 ltac:(lia) (proj1 hRA) hHalt1).
        -- cbn [stepRALoop oneRuns pushZeroL] in hRA, hHalt1.
           exact (hRecCase 2 (r1 :: rest1) ltac:(lia) (proj1 hRA) hHalt1).
        -- cbn [stepRALoop oneRuns pushZeroL] in hRA, hHalt1.
           exact (hRecCase 2 (r2 :: rest1) ltac:(lia) (proj1 hRA) hHalt1).
    + cbn [stepRALoop] in hRA, hHalt1.
      assert (hLD1R : isLD1RState (evalR (r0 :: r0 :: r1 :: r0 :: rest0)) = true).
      { pose proof (proj2 (proj1 hRA)) as hm. cbn [validMode] in hm.
        apply Bool.andb_true_iff in hm. exact (proj2 hm). }
      destruct (mLD1_return_leads kp L_bot hL (r0 :: rest0) hLD1R n1 hHalt1)
        as [m [d [hmn1 [hd hHm]]]].
      exists m, d. repeat split; [lia | exact hd | exact hHm].
    + cbn [stepRALoop] in hRA, hHalt1.
      assert (hLD1R : isLD1RState (evalR (r0 :: r0 :: r1 :: r1 :: rest0)) = true).
      { pose proof (proj2 (proj1 hRA)) as hm. cbn [validMode] in hm.
        apply Bool.andb_true_iff in hm. exact (proj2 hm). }
      destruct (mLD1_return_leads kp L_bot hL (r1 :: rest0) hLD1R n1 hHalt1)
        as [m [d [hmn1 [hd hHm]]]].
      exists m, d. repeat split; [lia | exact hd | exact hHm].
Qed.

Theorem callRA_advances (k : nat) (L_bot : list bool) (Rs : list RTok)
    (hk : 2 <= k + lead0 Rs) (hv : ValidSeg (mkSeg mRA k L_bot Rs)) :
  Advances (evalCfg (mkSeg mRA k L_bot Rs))
    (fun cfg => exists R', GoodRetR R' /\
      cfg = evalCfg (mkSeg mLD0 0
        (if Nat.even (k + lead0 Rs) then L_bot else false :: L_bot) R')).
Proof.
  intros n hHalt.
  exact (callRA_advances_budget n k L_bot Rs hk hv hHalt).
Qed.

(* ========================================================================== *)
(* Section 4: Reflected Symbolic Verifier over the 132-Checkpoint Graph       *)
(* ========================================================================== *)

Record RMask : Type := mkRMask {
  rm_g : bool;
  rm_s3 : bool;
  rm_a : bool;
  rm_e : bool;
  rm_a0 : bool;
  rm_a00 : bool;
  rm_a000 : bool
}.

Definition rmask_contains (m : RMask) (st : RState) : bool :=
  match st with
  | sG => rm_g m
  | sS3 => rm_s3 m
  | sA => rm_a m
  | sE => rm_e m
  | sA0 => rm_a0 m
  | sA00 => rm_a00 m
  | sA000 => rm_a000 m
  | sBad => false
  end.

Definition rmask_anyNonE (m : RMask) : bool :=
  orb (orb (orb (orb (orb (rm_g m) (rm_s3 m)) (rm_a m)) (rm_a0 m)) (rm_a00 m)) (rm_a000 m).

Definition rmask_advance (r : RTok) (m : RMask) : RMask :=
  match r with
  | r0 => mkRMask (rm_g m) false false false (rm_a m) (rm_a0 m) (rm_a00 m)
  | r1 => mkRMask (orb (rm_g m) (rm_a00 m)) false
            (orb (orb (rm_s3 m) (rm_e m)) (rm_a000 m))
            (orb (rm_a m) (rm_a0 m)) false false false
  | r2 => mkRMask (orb (rm_g m) (rm_a00 m)) false false false false false false
  | r3 => mkRMask false (orb (rm_g m) (rm_a00 m)) false false false false false
  end.

Fixpoint rmask_evalPrefix (Rs : list RTok) (m : RMask) : RMask :=
  match Rs with
  | [] => m
  | r :: rest => rmask_advance r (rmask_evalPrefix rest m)
  end.

Lemma rmask_advance_sound (r : RTok) (m : RMask) (st : RState)
    (hm : rmask_contains m st = true) (hnb : dfaStep r st <> sBad) :
  rmask_contains (rmask_advance r m) (dfaStep r st) = true.
Proof.
  destruct m as [g s3 a e a0 a00 a000], r, st;
    cbn in *; subst; try congruence;
    repeat rewrite Bool.orb_true_r; cbn; reflexivity.
Qed.

Lemma rmask_evalPrefix_sound (Rs Ws : list RTok) (m : RMask)
    (hm : rmask_contains m (evalR Ws) = true) (hnb : evalR (Rs ++ Ws) <> sBad) :
  rmask_contains (rmask_evalPrefix Rs m) (evalR (Rs ++ Ws)) = true.
Proof.
  induction Rs as [| r rest ih].
  - exact hm.
  - assert (hnb_rest : evalR (rest ++ Ws) <> sBad).
    { intro hbad. apply hnb. cbn [app evalR]. rewrite hbad. destruct r; reflexivity. }
    exact (rmask_advance_sound r (rmask_evalPrefix rest m) (evalR (rest ++ Ws))
      (ih hnb_rest) hnb).
Qed.

Lemma rmask_not_e_of_false (m : RMask) (st : RState)
    (hm : rmask_contains m st = true) (he : rm_e m = false) :
  st <> sE.
Proof.
  intro h. subst st. cbn [rmask_contains] in hm. congruence.
Qed.

Lemma rmask_eq_e_of_anyNonE_false (m : RMask) (st : RState)
    (hm : rmask_contains m st = true) (hn : rmask_anyNonE m = false) :
  st = sE.
Proof.
  unfold rmask_anyNonE in hn.
  destruct m as [g s3 a e a0 a00 a000], st;
    cbn in *; subst; try discriminate;
    repeat rewrite Bool.orb_true_r in hn; cbn in hn;
    try discriminate; reflexivity.
Qed.

Definition maskSGSA00 : RMask := mkRMask true false false false false true false.
Definition maskUA : RMask := mkRMask true true false true false true true.

Inductive SymTail : Type :=
  | stEven0
  | stAny (m : RMask).

Definition symtail_mask (t : SymTail) : RMask :=
  match t with
  | stEven0 => maskSGSA00
  | stAny m => m
  end.

Definition TailSat (t : SymTail) (Ws : list RTok) : Prop :=
  match t with
  | stEven0 => GoodRetR (r1 :: Ws)
  | stAny m => rmask_contains m (evalR Ws) = true
  end.

Lemma tailSat_mask (t : SymTail) (Ws : list RTok) (ht : TailSat t Ws) :
  rmask_contains (symtail_mask t) (evalR Ws) = true.
Proof.
  destruct t as [| m].
  - pose proof (proj1 ht) as hG.
    cbn [evalR] in hG. cbn [symtail_mask maskSGSA00 rmask_contains].
    destruct (evalR Ws); cbn in *; discriminate || reflexivity.
  - exact ht.
Qed.

Fixpoint list_bool_eqb (xs ys : list bool) : bool :=
  match xs, ys with
  | [], [] => true
  | x :: xs', y :: ys' => andb (Bool.eqb x y) (list_bool_eqb xs' ys')
  | _, _ => false
  end.

Lemma list_bool_eqb_eq (xs : list bool) :
  forall ys, list_bool_eqb xs ys = true -> xs = ys.
Proof.
  induction xs as [| x xs' ih]; intros [| y ys'] h; try discriminate.
  - reflexivity.
  - cbn [list_bool_eqb] in h.
    apply Bool.andb_true_iff in h. destruct h as [hx hxs].
    destruct x, y; try discriminate; f_equal; exact (ih ys' hxs).
Qed.

Inductive LTree : Type :=
  | ltEmpty
  | ltLeaf (Ls : list bool)
  | ltNode (l r : LTree).

Fixpoint ltree_in (Ls : list bool) (T : LTree) : Prop :=
  match T with
  | ltEmpty => False
  | ltLeaf Ls' => Ls = Ls'
  | ltNode l r => ltree_in Ls l \/ ltree_in Ls r
  end.

Fixpoint ltree_checkAll (f : list bool -> bool) (T : LTree) : bool :=
  match T with
  | ltEmpty => true
  | ltLeaf Ls => f Ls
  | ltNode l r => andb (ltree_checkAll f l) (ltree_checkAll f r)
  end.

Lemma ltree_checkAll_sound (f : list bool -> bool) (T : LTree)
    (h : ltree_checkAll f T = true) :
  forall Ls, ltree_in Ls T -> f Ls = true.
Proof.
  revert h.
  induction T as [| Ls' | l ihl r ihr]; intro h.
  - intros Ls hIn. exact (False_ind _ hIn).
  - intros Ls ->. exact h.
  - cbn [ltree_checkAll] in h. apply Bool.andb_true_iff in h.
    intros Ls [hl | hr].
    + exact (ihl (proj1 h) Ls hl).
    + exact (ihr (proj2 h) Ls hr).
Qed.

Fixpoint ltree_memByPath (p : list bool) (Ls : list bool) (T : LTree) : bool :=
  match p, T with
  | [], ltLeaf Ls' => list_bool_eqb Ls Ls'
  | false :: rest, ltNode l _ => ltree_memByPath rest Ls l
  | true :: rest, ltNode _ r => ltree_memByPath rest Ls r
  | _, _ => false
  end.

Lemma ltree_memByPath_sound (p : list bool) (Ls : list bool) :
  forall (T : LTree), ltree_memByPath p Ls T = true -> ltree_in Ls T.
Proof.
  induction p as [| b rest ih]; intros T h.
  - destruct T as [| Ls' | l r]; try discriminate.
    cbn [ltree_memByPath ltree_in] in *.
    exact (list_bool_eqb_eq Ls Ls' h).
  - destruct T as [| Ls' | l r]; try (destruct b; discriminate).
    destruct b.
    + right. exact (ih r h).
    + left. exact (ih l h).
Qed.

Inductive CPTrie : Type :=
  | ctTip (p : list bool)
  | ctBranch (e : list bool) (l r : CPTrie).

Fixpoint cptrie_lookup (tr : CPTrie) (Ls : list bool) : list bool :=
  match tr, Ls with
  | ctTip p, _ => p
  | ctBranch e _ _, [] => e
  | ctBranch _ l _, false :: rest => cptrie_lookup l rest
  | ctBranch _ _ r, true :: rest => cptrie_lookup r rest
  end.

Definition cpTree : LTree :=
  (ltNode
  (ltNode
  (ltNode
  (ltNode
  (ltNode
  (ltNode
  (ltNode
  (ltLeaf [true; false; false; true; false; false; true; false; false; true; false; true; false; false; false; false; false; false; true; false; false; true; false; false])
  (ltLeaf [true; false; false; false; false; false; false; true; false; false; true; false; false; false; true; false; false; true; false; false; true; false; false; false; false; true]))
  (ltNode
  (ltLeaf [true; false; false; true; false; false; false; false; false; false; false; false; false; true; false; false; true; false; false; true; false; false; false; false; true])
  (ltLeaf [true; false; false; false; false; false; false; false; false; false; false; true; false; true; false; false; false; false; false; false; false; false; true; false; false])))
  (ltNode
  (ltNode
  (ltLeaf [true; false; false; false; false; true; false; false; false; false; false; true; false; false; false; false; false; false; false; false; true; false; false])
  (ltLeaf [false; true; false; false; false; true; false; false; false; false; true; false; false; false; true; false; false; true; false; false; false; false]))
  (ltNode
  (ltLeaf [true; false; false; false; false; false; false; false; true; false; false; false; false; false; false; false; false; true; false; false])
  (ltLeaf [false; false; false; false; true; false; false; false; false; true; false; false; false; true; false; false; true; false; false; false; false]))))
  (ltNode
  (ltNode
  (ltNode
  (ltLeaf [false; true; false; false; false; true; false; false; true; false; false; true; false; false; false; true; false; false; true; false; false; false; false; false; false; false; false])
  (ltLeaf [true; false; false; false; false; true; false; false; false; true; false; false; true; false; false; false; false]))
  (ltNode
  (ltLeaf [false; true; false; true; false; false; false; false; false; true; false; false; true; false; false; false; false])
  (ltLeaf [false; false; false; false; true; false; false; true; false; false; true; false; false; false; true; false; false; true; false; false; false; false; false; false; false; false])))
  (ltNode
  (ltNode
  (ltLeaf [true; false; false; false; false; false; true; false; false; true; false; false; false; false])
  (ltLeaf [false; false; true; false; false; false; false; false; true; false; false; true; false; false; false; false]))
  (ltNode
  (ltLeaf [false; true; false; true; false; false; false; false; false; false; false; false; true; false; true; false; false; true; false; false; true; false; false; false; false; true])
  (ltLeaf [true; false; false; false; false; false; false; false; false; true; false; true; false; false; true; false; false; true; false; false; false; false; true])))))
  (ltNode
  (ltNode
  (ltNode
  (ltNode
  (ltLeaf [true; false; false; true; false; false; true; false; false; false; true; false; false; true; false; false; false; false; false; false; false; false])
  (ltLeaf [false; false; true; false; false; false; false; false; false; false; false; true; false; true; false; false; true; false; false; true; false; false; false; false; true]))
  (ltNode
  (ltLeaf [true; false; false; true; false; false; false; true; false; false; true; false; false; true; false; false; false; false; true])
  (ltLeaf [false; true; false; false; false; true; false; false; true; false; false; false; false; true; false; true; false; false; true; false; false; false; false])))
  (ltNode
  (ltNode
  (ltLeaf [false; true; false; true; false; false; true; false; false; false; true; false; false; true; false; false; true; false; false; false; false; true])
  (ltLeaf [true; false; false; true; false; false; false; false; true; false; true; false; false; true; false; false; false; false]))
  (ltNode
  (ltLeaf [true; false; false; true; false; false; false; false; true; false; true; false; false; true; false; false; false; false; true])
  (ltLeaf [false; false; false; false; true; false; false; true; false; false; false; false; true; false; true; false; false; true; false; false; false; false]))))
  (ltNode
  (ltNode
  (ltNode
  (ltLeaf [false; false; true; false; false; true; false; false; false; true; false; false; true; false; false; true; false; false; false; false; true])
  (ltLeaf [true; false; false; true; false; false; true; false; false; true; false; false; false; true; false; false; true; false; false; false; false; false; false; false; false]))
  (ltNode
  (ltLeaf [true; false; false; false; false; false; false; true; false; false; false; false; true; false; true; false; false; true; false; false; true; false; false; false; false; true])
  (ltLeaf [false; true; false; true; false; false; true; false; false; false; false; true; false; true; false; false; true; false; false; false; false; true])))
  (ltNode
  (ltNode
  (ltLeaf [true; false; false; false; false; true; false; false; true; false; false; false; true; false; false; true; false; false; true; false; false; false; false; true])
  (ltLeaf [false; true; false; false; true; false; false; false; true; false; false; true; false; false; false; false; false; true; false; false; true; false; false; false; false]))
  (ltNode
  (ltLeaf [false; false; true; false; false; true; false; false; false; false; true; false; true; false; false; true; false; false; false; false; true])
  (ltNode
  (ltLeaf [true; false; false; false; false; true; false; false; false; true; false; false; true; false; false; true; false; false; false; false; true])
  (ltLeaf [false; false; false; true; false; false; false; true; false; false; true; false; false; false; false; false; true; false; false; true; false; false; false; false])))))))
  (ltNode
  (ltNode
  (ltNode
  (ltNode
  (ltNode
  (ltLeaf [true; false; false; false; false; false; true; false; false; true; false; false; true; false; false; false; false; true])
  (ltLeaf [false; false; false; false; true; false; false; true; false; false; false; false; false; true; false; false; true; false; false; false; false]))
  (ltNode
  (ltLeaf [true; false; false; false; false; false; false; false; false; false; true; false; false; true; false; false; false; false; true])
  (ltLeaf [true; false; false; true; false; false; false; false; false; true; false; false; true; false; false; false; false])))
  (ltNode
  (ltNode
  (ltLeaf [false; true; false; true; false; false; false; false; false; false; false; false; false; true; false; false; true; false; false; false; false; true])
  (ltLeaf [true; false; false; true; false; true; false; false; false; false; true; false; false; false; false; true; false; false; true; false; false]))
  (ltNode
  (ltLeaf [false; true; false; false; false; true; false; false; true; false; false; true; false; false; false; true; false; false; true; false; false; true; false; false; false; false; true])
  (ltLeaf [false; false; true; false; false; false; false; false; false; false; false; false; true; false; false; true; false; false; false; false; true]))))
  (ltNode
  (ltNode
  (ltNode
  (ltLeaf [true; false; false; false; false; false; false; false; false; true; false; true; false; false; false; false; false; false; false; false; true; false; false])
  (ltLeaf [true; false; false; true; false; false; true; false; false; false; true; false; false; true; false; false; true; false; false; false; false; true]))
  (ltNode
  (ltLeaf [false; false; false; false; true; false; false; true; false; false; true; false; false; false; true; false; false; true; false; false; true; false; false; false; false; true])
  (ltLeaf [false; true; false; true; false; false; true; false; true; false; false; false; false; true; false; false; false; false; true; false; false; true; false; false])))
  (ltNode
  (ltNode
  (ltLeaf [true; false; false; true; false; false; false; true; false; false; false; false; false; false; false; false; true; false; false])
  (ltLeaf [false; true; false; false; false; true; false; false; false; false; false; false; false; false; false; true; false; false; true; false; false; false; false]))
  (ltNode
  (ltLeaf [false; true; false; true; false; false; false; false; false; false; false; false; true; false; true; false; false; false; false; false; false; false; false; true; false; false])
  (ltLeaf [false; false; true; false; false; true; false; true; false; false; false; false; true; false; false; false; false; true; false; false; true; false; false])))))
  (ltNode
  (ltNode
  (ltNode
  (ltNode
  (ltLeaf [true; false; false; false; false; false; false; false; false; false; true; false; false; true; false; false; false; false])
  (ltLeaf [true; false; false; false; false; true; false; false; false; true; false; false; true; false; false; false; false; true]))
  (ltNode
  (ltLeaf [false; false; false; false; true; false; false; false; false; false; false; false; false; false; true; false; false; true; false; false; false; false])
  (ltLeaf [false; false; true; false; false; false; false; false; false; false; false; true; false; true; false; false; false; false; false; false; false; false; true; false; false])))
  (ltNode
  (ltNode
  (ltLeaf [false; true; false; false; true; false; false; true; false; false; false; true; false; false; true; false; false; true; false; false; false; true; false; false; true; false; false; false; false; true])
  (ltLeaf [true; false; false; false; false; false; true; false; false; true; false; false; false; false; true]))
  (ltNode
  (ltLeaf [false; true; false; true; false; false; false; false; true; false; false; false; true; false; false; true; false; false; false; false; true])
  (ltLeaf [false; true; false; true; false; false; true; false; false; false; true; false; false; false; false; false; false; false; false; true; false; false]))))
  (ltNode
  (ltNode
  (ltNode
  (ltLeaf [false; false; false; true; false; false; true; false; false; false; true; false; false; true; false; false; true; false; false; false; true; false; false; true; false; false; false; false; true])
  (ltLeaf [true; false; true; false; false; false; false; true; false; false; false; false; true; false; false; true; false; false]))
  (ltNode
  (ltLeaf [false; false; true; false; false; false; false; true; false; false; false; true; false; false; true; false; false; false; false; true])
  (ltLeaf [false; false; true; false; false; true; false; false; false; true; false; false; false; false; false; false; false; false; true; false; false])))
  (ltNode
  (ltNode
  (ltLeaf [false; false; false; true; false; false; false; true; false; false; true; false; false; true; false; false; false; true; false; false; true; false; false; false; false; true])
  (ltLeaf [true; false; true; false; false; false; false; false; false; true; false; false; true; false; false]))
  (ltNode
  (ltLeaf [false; true; false; true; false; false; false; false; false; true; false; false; true; false; false; false; false; true])
  (ltNode
  (ltLeaf [false; false; false; false; true; false; false; true; false; false; true; false; false; false; true; false; false; true; false; false; false; false; true])
  (ltLeaf [true; false; false; false; false; false; false; true; false; false; true; false; false; false; true; false; false; true; false; false; false; false; false; false; false; false]))))))))
  (ltNode
  (ltNode
  (ltNode
  (ltNode
  (ltNode
  (ltNode
  (ltLeaf [true; false; false; true; false; false; true; false; false; false; true; false; false; true; false; false; false; false; true])
  (ltLeaf [false; false; true; false; false; false; false; false; true; false; false; true; false; false; false; false; true]))
  (ltNode
  (ltLeaf [false; true; false; true; false; false; false; false; false; false; true; false; false; true; false; false; false; true; false; false; true; false; false; false; false; false; false; false; false])
  (ltLeaf [true; false; false; false; false; false; false; false; false; false; false; true; false; true; false; false; true; false; false; true; false; false; false; false; true])))
  (ltNode
  (ltNode
  (ltLeaf [true; false; false; true; false; false; false; false; false; false; false; false; false; true; false; false; true; false; false; false; false; false; false; false; false])
  (ltLeaf [false; true; false; true; false; true; false; false; false; false; true; false; false; false; false; true; false; false; true; false; false]))
  (ltNode
  (ltLeaf [false; false; true; false; false; false; false; false; false; true; false; false; true; false; false; false; true; false; false; true; false; false; false; false; false; false; false; false])
  (ltLeaf [false; true; false; false; true; false; false; false; true; false; false; true; false; false; true; false; true; false; false; false; false; false; false; true; false; false; true; false; false; true; false; false]))))
  (ltNode
  (ltNode
  (ltNode
  (ltLeaf [true; false; false; false; false; true; false; false; false; false; false; true; false; false; true; false; false; true; false; false; false; false; true])
  (ltLeaf [false; false; true; false; true; false; false; false; false; true; false; false; false; false; true; false; false; true; false; false]))
  (ltNode
  (ltLeaf [false; false; false; true; false; false; false; true; false; false; true; false; false; true; false; true; false; false; false; false; false; false; true; false; false; true; false; false; true; false; false])
  (ltLeaf [true; false; false; false; false; false; false; false; true; false; false; true; false; false; true; false; false; false; false; true])))
  (ltNode
  (ltNode
  (ltLeaf [false; true; false; true; false; true; false; false; false; false; false; false; true; false; false; true; false; false])
  (ltLeaf [false; false; false; false; true; false; false; true; false; false; true; false; true; false; false; false; false; false; false; true; false; false; true; false; false; true; false; false]))
  (ltNode
  (ltLeaf [true; false; false; true; false; true; false; false; false; false; false; false; false; false; true; false; false])
  (ltLeaf [false; false; true; false; true; false; false; false; false; false; false; true; false; false; true; false; false])))))
  (ltNode
  (ltNode
  (ltNode
  (ltNode
  (ltLeaf [false; true; false; true; false; false; false; false; false; false; true; false; false; false; true; false; false; true; false; false; true; false; false; false; false; true; false])
  (ltLeaf [true; false; false; false; false; false; false; true; false; false; false; true; false; false; true; false; false; true; false; false; false; false; true; false]))
  (ltNode
  (ltLeaf [true; false; false; true; false; false; true; false; true; false; false; false; false; false; false; true; false; false; true; false; false; true; false; false])
  (ltLeaf [false; false; true; false; false; false; false; false; false; true; false; false; false; true; false; false; true; false; false; true; false; false; false; false; true; false])))
  (ltNode
  (ltNode
  (ltLeaf [false; true; false; false; true; false; false; false; true; false; false; false; false; true; false; true; false; false; true; false; false; true; false; false; false])
  (ltLeaf [true; false; false; false; false; true; false; false; true; false; true; false; false; false; false; false; false; false; false; true; false; false; false]))
  (ltNode
  (ltLeaf [false; false; false; true; false; false; false; true; false; false; false; false; true; false; true; false; false; true; false; false; true; false; false; false])
  (ltLeaf [true; false; false; false; false; true; false; true; false; false; false; false; false; false; false; false; true; false; false; false]))))
  (ltNode
  (ltNode
  (ltNode
  (ltLeaf [false; false; false; false; true; false; false; false; false; true; false; true; false; false; true; false; false; true; false; false; false])
  (ltLeaf [true; false; false; false; true; false; false; false; false; false; false; false; false; true; false; false; false]))
  (ltNode
  (ltLeaf [false; true; false; true; false; false; false; true; false; false; true; false; false; true; false; false; false])
  (ltLeaf [false; true; false; false; true; false; false; false; true; false; false; false; false; false; false; true; false; true; false; false; false; false; false; false; true; false; false; true; false; false])))
  (ltNode
  (ltNode
  (ltLeaf [true; false; false; false; false; true; false; true; false; false; true; false; false; true; false; false; false])
  (ltLeaf [false; false; true; false; false; false; true; false; false; true; false; false; true; false; false; false]))
  (ltNode
  (ltLeaf [false; false; false; true; false; false; false; true; false; false; false; false; false; false; true; false; true; false; false; false; false; false; false; true; false; false; true; false; false])
  (ltNode
  (ltLeaf [true; false; false; false; true; false; false; true; false; false; true; false; false; false])
  (ltLeaf [false; true; false; true; false; true; false; false; false; false; false; false; true; false; false; false; false])))))))
  (ltNode
  (ltNode
  (ltNode
  (ltNode
  (ltNode
  (ltLeaf [false; false; false; false; true; false; false; false; false; false; false; true; false; true; false; false; false; false; false; false; true; false; false; true; false; false])
  (ltLeaf [true; false; true; false; false; false; false; false; false; true; false; false; false; false]))
  (ltNode
  (ltLeaf [false; false; true; false; true; false; false; false; false; false; false; true; false; false; false; false])
  (ltLeaf [false; true; false; true; false; false; true; false; false; false; false; false; true; false; false; true; false; false; false; false; false; false; false; false])))
  (ltNode
  (ltNode
  (ltLeaf [true; false; false; false; false; false; false; true; false; true; false; false; false; false; false; false; true; false; false; true; false; false])
  (ltLeaf [true; false; false; true; false; false; false; false; false; true; false; false; true; false; false; false; false; false; false; false; false]))
  (ltNode
  (ltLeaf [false; false; true; false; false; true; false; false; false; false; false; true; false; false; true; false; false; false; false; false; false; false; false])
  (ltLeaf [true; false; false; false; false; false; false; false; false; false; true; false; false; true; false; false; true; false; false; false; false; true]))))
  (ltNode
  (ltNode
  (ltNode
  (ltLeaf [true; false; false; false; false; true; false; false; false; true; false; false; false; false; false; false; false; false; true; false; false])
  (ltLeaf [false; true; false; false; true; false; false; false; true; false; false; false; false; false; true; false; false; false; false; false; false; true; false; false; true; false; false; true; false; false]))
  (ltNode
  (ltLeaf [true; false; false; false; false; false; true; false; false; false; false; false; false; false; false; true; false; false])
  (ltLeaf [false; false; false; true; false; false; false; true; false; false; false; false; false; true; false; false; false; false; false; false; true; false; false; true; false; false; true; false; false])))
  (ltNode
  (ltNode
  (ltLeaf [true; false; false; true; false; true; false; false; true; false; false; false; false])
  (ltLeaf [false; false; false; false; true; false; false; false; false; false; true; false; false; false; false; false; false; true; false; false; true; false; false; true; false; false]))
  (ltNode
  (ltLeaf [true; false; false; false; false; false; true; false; false; false; false; false; false; true; false; false; true; false; false; true; false; false])
  (ltLeaf [true; false; false; false; false; true; false; true; false; false; true; false; false; true; false; false; false; false; true; false])))))
  (ltNode
  (ltNode
  (ltNode
  (ltNode
  (ltLeaf [false; true; false; true; false; false; false; false; true; false; true; false; false; true; false; false; true; false; false; false; false; true; false])
  (ltLeaf [false; true; false; false; true; false; false; true; false; false; false; true; false; false; true; false; false; true; false; false; true; false; true; false; false; false; false; false; false; true; false; false; true; false; false]))
  (ltNode
  (ltLeaf [true; false; false; false; true; false; false; true; false; false; true; false; false; false; false; true; false])
  (ltLeaf [false; false; true; false; false; false; false; true; false; true; false; false; true; false; false; true; false; false; false; false; true; false])))
  (ltNode
  (ltNode
  (ltLeaf [false; false; false; true; false; false; true; false; false; false; true; false; false; true; false; false; true; false; false; true; false; true; false; false; false; false; false; false; true; false; false; true; false; false])
  (ltLeaf [true; false; true; false; false; false; false; false; false; false; false; true; false; false; false]))
  (ltNode
  (ltLeaf [false; true; false; true; false; false; false; true; false; false; true; false; false; true; false; false; false; false; true; false])
  (ltLeaf [false; false; false; true; false; false; false; true; false; false; true; false; false; true; false; false; true; false; true; false; false; false; false; false; false; true; false; false; true; false; false]))))
  (ltNode
  (ltNode
  (ltNode
  (ltLeaf [true; false; true; false; false; true; false; false; false; false; false])
  (ltLeaf [false; false; true; false; false; false; true; false; false; true; false; false; true; false; false; false; false; true; false]))
  (ltNode
  (ltLeaf [false; false; false; false; true; false; false; true; false; false; true; false; false; true; false; true; false; false; false; false; false; false; true; false; false; true; false; false])
  (ltLeaf [false; true; false; true; false; true; false; false; false; false; false; false; false; false; true; false; false; false])))
  (ltNode
  (ltNode
  (ltLeaf [false; true; false; true; false; false; false; false; false; false; true; false; false; true; false; false; false; true; false; false; true; false; false; true; false; false; false; false; true])
  (ltLeaf [false; false; true; false; true; false; false; false; false; false; false; false; false; true; false; false; false]))
  (ltNode
  (ltLeaf [false; false; true; false; false; false; false; false; false; true; false; false; true; false; false; false; true; false; false; true; false; false; true; false; false; false; false; true])
  (ltNode
  (ltLeaf [false; true; false; true; false; true; false; false; true; false; false; false; false; false])
  (ltLeaf [false; false; true; false; true; false; false; true; false; false; false; false; false]))))))))).

Definition cpTrie : CPTrie :=
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctTip [])
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctTip [false; true; true; false; false; true; false])
  (ctTip [true; true; false; false; false; false; false]))
  (ctTip [true; true; false; true; true; false; true]))
  (ctBranch []
  (ctBranch []
  (ctTip [false; false; false; false; true; true; true])
  (ctTip [true; false; true; true; false; false; false]))
  (ctTip [])))
  (ctTip []))
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctTip [false; true; false; false; false; false; true])
  (ctTip [false; false; true; false; true; true; true]))
  (ctTip []))
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctTip [])
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctTip [])
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctTip [false; false; false; true; false; true; true])
  (ctTip [false; true; true; true; true; true; true; false]))
  (ctTip []))
  (ctTip [false; true; false; true; false; true; false]))
  (ctTip []))
  (ctTip [])))
  (ctTip []))
  (ctTip [])))
  (ctTip [true; true; true; true; false; true; false]))
  (ctTip [true; false; false; true; true; false; true]))
  (ctTip [])))
  (ctTip []))
  (ctTip [])))
  (ctTip []))
  (ctTip [])))
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctTip [])
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctTip [true; false; true; true; true; true; false])
  (ctTip [true; true; false; true; false; true; true]))
  (ctTip [true; false; true; false; true; true; false]))
  (ctTip []))
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctTip [false; false; true; true; true; true; true; true])
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctTip [false; true; true; true; true; false; false])
  (ctTip [true; true; true; false; true; true; true]))
  (ctTip [true; false; false; true; false; true; false]))
  (ctTip [])))
  (ctTip []))
  (ctTip [])))
  (ctTip []))
  (ctTip [])))
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctTip [])
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctTip [])
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctTip [])
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctTip [false; true; true; true; false; false; false])
  (ctTip [true; true; true; false; true; false; false]))
  (ctTip []))
  (ctTip [])))
  (ctTip []))
  (ctTip [])))
  (ctTip []))
  (ctTip [])))
  (ctTip []))
  (ctTip []))
  (ctTip [])))
  (ctTip []))
  (ctTip [])))
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctTip [false; true; false; false; true; true; true])
  (ctBranch []
  (ctBranch []
  (ctTip [])
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctTip [false; true; true; false; false; true; true])
  (ctTip [false; false; true; false; false; false; true]))
  (ctTip []))
  (ctTip [])))
  (ctTip [])))
  (ctTip []))
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctTip [true; false; true; false; false; true; true])
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctTip [])
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctTip [])
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctTip [true; false; false; false; true; true; false])
  (ctTip [true; true; true; true; true; true; false]))
  (ctTip []))
  (ctTip [])))
  (ctTip []))
  (ctTip [])))
  (ctTip []))
  (ctTip []))
  (ctTip [])))
  (ctTip []))
  (ctTip [])))
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctTip [])
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctBranch [false; false; false; true; true; false; true]
  (ctTip [])
  (ctTip [true; false; false; false; false; false; true]))
  (ctTip []))
  (ctTip []))
  (ctTip []))
  (ctTip [])))
  (ctTip []))
  (ctTip [])))
  (ctBranch []
  (ctBranch []
  (ctTip [false; true; true; true; false; true; false])
  (ctTip [true; true; true; false; false; true; true]))
  (ctTip [])))
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctTip [])
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctTip [])
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctBranch [true; false; true; true; true; false; true]
  (ctTip [true; true; true; true; false; false; true])
  (ctTip []))
  (ctTip []))
  (ctTip []))
  (ctTip [])))
  (ctTip []))
  (ctTip [])))
  (ctTip []))
  (ctTip [])))
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctTip [true; true; false; false; true; true; false])
  (ctTip [false; false; true; true; true; true; false]))
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctTip [false; true; true; true; false; true; true])
  (ctTip [false; false; true; true; false; false; false]))
  (ctTip []))
  (ctTip [])))
  (ctTip []))
  (ctTip [false; true; false; true; true; true; true]))
  (ctTip [])))
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctTip [true; true; true; true; true; false; true])
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctTip [true; true; false; false; false; true; false])
  (ctTip [true; false; false; true; true; true; true]))
  (ctTip []))
  (ctTip [])))
  (ctTip []))
  (ctTip [true; false; false; true; false; false; true]))
  (ctTip []))
  (ctTip [true; true; true; true; true; true; true; true]))
  (ctTip []))
  (ctTip [])))
  (ctTip [])))
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctTip [])
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctTip [false; true; false; true; true; false; true])
  (ctTip [false; false; false; false; true; false; true]))
  (ctTip []))
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctTip [false; false; true; false; false; true; true])
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctTip [])
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctTip [])
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctTip [false; false; false; true; false; false; false])
  (ctTip [false; true; false; false; true; true; false]))
  (ctTip []))
  (ctTip [])))
  (ctTip []))
  (ctTip [])))
  (ctTip []))
  (ctTip []))
  (ctTip [])))
  (ctTip []))
  (ctTip [])))
  (ctTip []))
  (ctTip [])))
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctTip [])
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctTip [true; false; true; true; false; true; true])
  (ctTip [true; true; false; true; false; false; true]))
  (ctTip [true; false; true; false; true; false; false]))
  (ctTip []))
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctTip [false; false; true; true; true; false; true])
  (ctTip [true; false; false; false; true; true; true]))
  (ctTip []))
  (ctTip [])))
  (ctTip []))
  (ctTip [])))
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctTip [])
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctTip [])
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctTip [])
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctTip [false; true; true; false; true; false; false])
  (ctTip [true; true; true; false; false; false; true]))
  (ctTip []))
  (ctTip [])))
  (ctTip []))
  (ctTip [])))
  (ctTip []))
  (ctTip [])))
  (ctTip []))
  (ctTip []))
  (ctTip [])))
  (ctTip []))
  (ctTip [])))
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctTip [false; true; false; false; true; false; false])
  (ctBranch []
  (ctBranch []
  (ctTip [])
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctTip [false; true; false; true; true; true; false])
  (ctTip [false; false; false; true; true; true; false]))
  (ctTip []))
  (ctTip [])))
  (ctTip [])))
  (ctTip []))
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctTip [true; false; true; false; false; false; false])
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctTip [])
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctTip [])
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctTip [true; false; false; false; false; true; false])
  (ctTip [true; true; true; true; true; false; false]))
  (ctTip []))
  (ctTip [])))
  (ctTip []))
  (ctTip [])))
  (ctTip []))
  (ctTip []))
  (ctTip [])))
  (ctTip []))
  (ctTip [])))
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctTip [])
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctBranch [false; false; false; true; false; true; false]
  (ctTip [])
  (ctTip [false; true; true; true; true; true; false]))
  (ctTip []))
  (ctTip []))
  (ctTip []))
  (ctTip [])))
  (ctTip []))
  (ctTip [])))
  (ctBranch []
  (ctBranch []
  (ctTip [false; true; true; false; true; true; false])
  (ctTip [true; true; true; false; false; false; false]))
  (ctTip [])))
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctTip [])
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctTip [])
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctBranch [true; false; true; true; false; true; false]
  (ctTip [true; true; true; false; true; true; false])
  (ctTip []))
  (ctTip []))
  (ctTip []))
  (ctTip [])))
  (ctTip []))
  (ctTip [])))
  (ctTip []))
  (ctTip [])))
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctTip [true; true; false; false; false; true; true])
  (ctTip [false; false; true; true; false; true; true]))
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctTip [false; true; true; false; true; true; true])
  (ctTip [false; false; true; false; true; false; false]))
  (ctTip []))
  (ctTip [])))
  (ctTip []))
  (ctTip [false; true; false; true; false; true; true]))
  (ctTip [])))
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctTip [true; true; true; true; false; true; true])
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctTip [true; false; true; true; true; true; true; true])
  (ctTip [true; false; false; true; true; false; false]))
  (ctTip []))
  (ctTip [])))
  (ctTip []))
  (ctTip [true; false; false; false; true; false; true]))
  (ctTip []))
  (ctTip [true; true; true; true; true; true; true; false]))
  (ctTip []))
  (ctTip [])))
  (ctTip [])))
  (ctTip [])))
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctTip [])
  (ctBranch []
  (ctBranch []
  (ctTip [])
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctTip [false; false; false; false; false; true; true])
  (ctTip [true; false; false; false; false; true; true]))
  (ctTip []))
  (ctTip [])))
  (ctTip [])))
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctTip [])
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctBranch [false; true; true; false; false; false; false]
  (ctTip [])
  (ctTip [false; true; false; false; false; true; false]))
  (ctTip []))
  (ctTip [true; true; false; false; true; true; true]))
  (ctTip []))
  (ctTip [])))
  (ctTip []))
  (ctTip [])))
  (ctBranch []
  (ctBranch []
  (ctTip [])
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctTip [false; true; false; true; false; false; false])
  (ctTip [false; false; false; true; true; true; true]))
  (ctTip []))
  (ctTip [])))
  (ctTip [])))
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctTip [false; false; false; false; true; true; false])
  (ctTip [true; false; false; true; false; true; true]))
  (ctTip []))
  (ctTip [])))
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctTip [false; false; true; true; false; true; false])
  (ctTip [true; false; true; false; false; false; true]))
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctTip [])
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctTip [])
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctTip [false; true; true; true; true; true; true; true])
  (ctTip [false; false; false; false; false; false; true]))
  (ctTip []))
  (ctTip [])))
  (ctTip []))
  (ctTip [])))
  (ctTip []))
  (ctTip []))
  (ctTip [])))
  (ctTip [true; true; false; false; true; false; false]))
  (ctTip [])))
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctTip [true; true; false; true; false; true; false])
  (ctTip [true; true; false; true; true; true; false]))
  (ctTip []))
  (ctTip []))
  (ctTip []))
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctBranch [false; false; false; true; true; false; false]
  (ctTip [])
  (ctTip [false; true; true; false; true; false; true]))
  (ctTip []))
  (ctTip [false; true; false; false; false; false; false]))
  (ctTip []))
  (ctTip [])))
  (ctTip []))
  (ctTip [])))
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctTip [])
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctTip [false; false; false; false; true; false; false])
  (ctTip [true; false; false; true; false; false; false]))
  (ctTip []))
  (ctTip [])))
  (ctTip []))
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctTip [true; true; false; true; false; false; false])
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctBranch [false; false; false; true; false; false; true]
  (ctTip [])
  (ctTip [false; true; true; false; false; false; true]))
  (ctTip []))
  (ctTip [false; false; true; true; true; true; true; false]))
  (ctTip []))
  (ctTip [])))
  (ctTip []))
  (ctTip [])))
  (ctBranch []
  (ctBranch []
  (ctTip [false; false; true; true; true; false; false])
  (ctTip [true; false; true; false; true; false; true]))
  (ctTip [])))
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctTip [true; false; true; false; true; true; true])
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctTip [])
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctBranch [true; false; true; true; true; false; false]
  (ctTip [true; true; false; true; true; true; true])
  (ctTip []))
  (ctTip []))
  (ctTip []))
  (ctTip [])))
  (ctTip []))
  (ctTip [])))
  (ctTip []))
  (ctTip [])))
  (ctTip [])))
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctTip [true; false; true; true; false; false; true])
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctTip [])
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctBranch [true; false; true; true; true; true; true; false]
  (ctTip [true; true; true; false; false; true; false])
  (ctTip []))
  (ctTip []))
  (ctTip []))
  (ctTip [])))
  (ctTip []))
  (ctTip [])))
  (ctTip []))
  (ctTip [])))
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctTip [])
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctTip [])
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctTip [true; false; false; false; true; false; false])
  (ctTip [false; false; false; false; false; true; false]))
  (ctTip []))
  (ctTip [])))
  (ctTip []))
  (ctTip [])))
  (ctTip []))
  (ctTip []))
  (ctTip []))
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctTip [])
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctBranch [false; true; false; false; false; true; true]
  (ctTip [true; true; false; false; true; false; true])
  (ctTip []))
  (ctTip []))
  (ctTip []))
  (ctTip []))
  (ctTip [])))
  (ctTip []))
  (ctTip [])))
  (ctBranch []
  (ctBranch []
  (ctTip [])
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctTip [])
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctBranch [false; false; true; false; true; false; true]
  (ctTip [])
  (ctTip [false; false; true; false; true; true; false]))
  (ctTip []))
  (ctTip []))
  (ctTip []))
  (ctTip [])))
  (ctTip []))
  (ctTip [])))
  (ctTip [])))
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctTip [false; true; false; true; true; false; false])
  (ctTip [false; false; true; false; false; true; false]))
  (ctTip []))
  (ctTip [])))
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctTip [])
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctTip [])
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctTip [false; false; true; false; false; false; false])
  (ctTip [true; false; false; false; false; false; false]))
  (ctTip []))
  (ctTip [false; true; false; true; false; false; true]))
  (ctTip []))
  (ctTip [])))
  (ctTip []))
  (ctTip [])))
  (ctBranch []
  (ctBranch []
  (ctTip [false; false; true; true; false; false; true])
  (ctTip [false; false; false; false; false; false; false]))
  (ctTip [])))
  (ctTip [true; false; true; false; false; true; false]))
  (ctTip [])))
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctTip [true; false; false; true; true; true; false])
  (ctTip [false; true; false; false; true; false; true]))
  (ctTip []))
  (ctTip [true; true; false; true; true; false; false]))
  (ctTip []))
  (ctTip [])))
  (ctTip [])))
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctTip [true; true; true; false; true; false; true])
  (ctBranch []
  (ctBranch []
  (ctBranch []
  (ctTip [true; true; false; false; false; false; true])
  (ctTip [false; true; true; true; true; false; true]))
  (ctTip []))
  (ctTip [])))
  (ctTip []))
  (ctTip [false; true; true; true; false; false; true]))
  (ctTip []))
  (ctTip [true; true; true; true; false; false; false]))
  (ctTip []))
  (ctTip [])))
  (ctTip []))).

Definition isCP (Ls : list bool) : bool :=
  ltree_memByPath (cptrie_lookup cpTrie Ls) Ls cpTree.

Lemma isCP_sound (Ls : list bool) (h : isCP Ls = true) : ltree_in Ls cpTree.
Proof.
  exact (ltree_memByPath_sound (cptrie_lookup cpTrie Ls) Ls cpTree h).
Qed.

Definition CPInv (cfg : Q * tape) : Prop :=
  exists Ls Rs, ltree_in Ls cpTree /\ GoodRetR Rs /\ cfg = evalCfg (mkSeg mLD0 0 Ls Rs).

Definition isEmpty_rtok (Rs : list RTok) : bool :=
  match Rs with
  | [] => true
  | _ :: _ => false
  end.

Lemma lead0_append_of_drop0_ne_nil (Rs Ws : list RTok)
    (h : isEmpty_rtok (drop0 Rs) = false) :
  lead0 (Rs ++ Ws) = lead0 Rs.
Proof.
  revert h.
  induction Rs as [| r rest ih]; intro h.
  - cbn in h. discriminate h.
  - destruct r; cbn [app lead0 drop0] in *; try reflexivity.
    f_equal. exact (ih h).
Qed.

Lemma even_succ (n : nat) : Nat.even (S n) = negb (Nat.even n).
Proof.
  induction n as [| n ih].
  - reflexivity.
  - change (Nat.even (S (S n))) with (Nat.even n).
    rewrite ih, Bool.negb_involutive. reflexivity.
Qed.

Lemma even_add_cong (k a b : nat) (hab : Nat.even a = Nat.even b) :
  Nat.even (k + a) = Nat.even (k + b).
Proof.
  induction k as [| k ih].
  - exact hab.
  - cbn [Nat.add]. rewrite !even_succ, ih. reflexivity.
Qed.

Lemma lead0_append_even0 (Rs Ws : list RTok) (hW : GoodRetR (r1 :: Ws)) :
  Nat.even (lead0 (Rs ++ Ws)) = Nat.even (lead0 Rs).
Proof.
  induction Rs as [| r rest ih].
  - cbn [app lead0].
    destruct hW as [_ [[Us hEq] | [[Us hEq] | [Us hEq]]]];
      injection hEq as ->; reflexivity.
  - destruct r; cbn [app lead0]; try reflexivity.
    rewrite !even_succ, ih. reflexivity.
Qed.

Lemma lead0_append_ge (Rs Ws : list RTok) : lead0 Rs <= lead0 (Rs ++ Ws).
Proof.
  induction Rs as [| r rest ih]; [cbn [lead0]; lia |].
  destruct r; cbn [app lead0]; lia.
Qed.

Definition is_even0 (t : SymTail) : bool :=
  match t with
  | stEven0 => true
  | stAny _ => false
  end.

Definition callLeaf (k2 : nat) (parKnown : bool) (Ls : list bool) : bool :=
  if andb (Nat.leb 2 k2) parKnown then
    isCP (if Nat.even k2 then Ls else false :: Ls)
  else false.

Lemma callLeaf_sound (k : nat) (Ls : list bool) (Rs Ws : list RTok)
    (t : SymTail) (parKnown : bool)
    (hv : ValidSeg (mkSeg mRA k Ls (Rs ++ Ws)))
    (hW : TailSat t Ws)
    (hPar : parKnown = true -> isEmpty_rtok (drop0 Rs) = false \/ t = stEven0)
    (hc : callLeaf (k + lead0 Rs) parKnown Ls = true) :
  Advances (evalCfg (mkSeg mRA k Ls (Rs ++ Ws))) CPInv.
Proof.
  unfold callLeaf in hc.
  destruct (andb (Nat.leb 2 (k + lead0 Rs)) parKnown) eqn:hg; [| discriminate hc].
  apply Bool.andb_true_iff in hg. destruct hg as [hk2 hpk].
  apply Nat.leb_le in hk2.
  pose proof (lead0_append_ge Rs Ws) as hge.
  assert (hk2_full : 2 <= k + lead0 (Rs ++ Ws)) by lia.
  assert (hEvenEq : Nat.even (k + lead0 (Rs ++ Ws)) = Nat.even (k + lead0 Rs)).
  { apply even_add_cong.
    destruct (hPar hpk) as [hne | ->].
    - rewrite (lead0_append_of_drop0_ne_nil Rs Ws hne). reflexivity.
    - exact (lead0_append_even0 Rs Ws hW). }
  pose proof (isCP_sound _ hc) as hCP.
  eapply Advances_mono; [exact (callRA_advances k Ls (Rs ++ Ws) hk2_full hv) |].
  intros d [R' [hGood' ->]].
  rewrite hEvenEq.
  exists (if Nat.even (k + lead0 Rs) then Ls else false :: Ls), R'.
  split; [exact hCP | split; [exact hGood' | reflexivity]].
Qed.

Fixpoint checkSym (fuel : nat) (m : SegMode) (k : nat)
    (Ls : list bool) (Rs : list RTok) (t : SymTail) : bool :=
  match fuel with
  | 0 => false
  | S fuel' =>
    match m with
    | mRA =>
      let k2 := k + lead0 Rs in
      let R2 := drop0 Rs in
      match R2 with
      | [] => callLeaf k2 (is_even0 t) Ls
      | r0 :: _ => false
      | r2 :: rest =>
        checkSym fuel' mLD1 0 (oneRuns k2 Ls) (r0 :: r0 :: r1 :: r0 :: rest) t
      | r3 :: rest =>
        checkSym fuel' mLD1 0 (oneRuns k2 Ls) (r0 :: r0 :: r1 :: r1 :: rest) t
      | r1 :: rest0 =>
        match rest0 with
        | [] => callLeaf k2 true Ls
        | r1 :: rest1 =>
          checkSym fuel' mRA 3 (pushZeroL (oneRuns k2 Ls)) rest1 t
        | r2 :: rest1 =>
          checkSym fuel' mRA 2 (pushZeroL (oneRuns k2 Ls)) (r1 :: rest1) t
        | r3 :: rest1 =>
          checkSym fuel' mRA 2 (pushZeroL (oneRuns k2 Ls)) (r2 :: rest1) t
        | r0 :: rest1 =>
          match rest1 with
          | [] =>
            match t with
            | stEven0 =>
              andb
                (andb
                  (checkSym fuel' mLD1 0 (oneRuns k2 Ls) [r0; r0; r1; r1; r0; r1] (stAny maskUA))
                  (checkSym fuel' mLD1 0 (oneRuns k2 Ls) [r0; r0; r1; r2] (stAny maskSGSA00)))
                (checkSym fuel' mLD1 0 (oneRuns k2 Ls) [r0; r0; r1; r3] (stAny maskSGSA00))
            | stAny _ => callLeaf k2 true Ls
            end
          | r0 :: rest2 =>
            checkSym fuel' mLD1 0 (oneRuns k2 Ls) (r0 :: r0 :: r1 :: r1 :: rest2) t
          | r1 :: rest2 =>
            checkSym fuel' mLD1 0 (oneRuns k2 Ls) (r0 :: r0 :: r1 :: r2 :: rest2) t
          | r2 :: rest2 =>
            checkSym fuel' mLD1 0 (oneRuns k2 Ls) (r0 :: r0 :: r1 :: r3 :: rest2) t
          | r3 :: _ => callLeaf k2 true Ls
          end
        end
      end
    | mRAE =>
      match Rs with
      | r1 :: Rs1 =>
        match Rs1 with
        | r1 :: rest =>
          let mNext := rmask_evalPrefix rest (symtail_mask t) in
          let L' := true :: false :: false :: Ls in
          let okE := orb (negb (rm_e mNext)) (checkSym fuel' mRAE 3 L' rest t) in
          let okA := orb (negb (rmask_anyNonE mNext)) (checkSym fuel' mRA 3 L' rest t) in
          andb okE okA
        | r0 :: Rs2 =>
          match Rs2 with
          | r1 :: rest =>
            let L' := match Ls with
              | [] => [true; false; false; false]
              | _ :: Ls'' => true :: false :: false :: false :: false :: Ls''
              end in
            checkSym fuel' mRA 2 L' (r1 :: rest) t
          | _ => false
          end
        | _ => false
        end
      | _ => false
      end
    | mLD1 =>
      match Ls with
      | [] => checkSym fuel' mRA 1 [] Rs t
      | false :: Ls1 =>
        match Ls1 with
        | [] =>
          match Rs with
          | r0 :: Rs1 =>
            match Rs1 with
            | r0 :: rest =>
              let R' := r1 :: rest in
              let mNext := rmask_evalPrefix R' (symtail_mask t) in
              let okE := orb (negb (rm_e mNext)) (checkSym fuel' mRAE 3 [] R' t) in
              let okA := orb (negb (rmask_anyNonE mNext)) (checkSym fuel' mRA 3 [] R' t) in
              andb okE okA
            | _ => false
            end
          | _ => false
          end
        | false :: Ls' => checkSym fuel' mLD0 0 Ls' (r1 :: Rs) t
        | true :: _ => false
        end
      | true :: _ => false
      end
    | mLD0 =>
      match Ls with
      | [] => checkSym fuel' mRA 1 [] Rs t
      | false :: Ls1 =>
        match Ls1 with
        | [] =>
          match Rs with
          | r1 :: rest => checkSym fuel' mRA 1 [] (r0 :: rest) t
          | _ => false
          end
        | false :: Ls' => checkSym fuel' mLD0 0 Ls' (r1 :: Rs) t
        | true :: Ls' =>
          match Rs with
          | r1 :: rest => checkSym fuel' mRA 2 Ls' (r0 :: rest) t
          | _ => false
          end
        end
      | true :: Ls1 =>
        match Ls1 with
        | false :: Ls' =>
          match Rs with
          | r1 :: rest => checkSym fuel' mLD0 0 Ls' (r1 :: r2 :: rest) t
          | _ => false
          end
        | _ => false
        end
      end
    end
  end.

Lemma stepRALoop_append_drop0 (Rs Ws : list RTok) :
  forall (k : nat) (Ls : list bool),
    isEmpty_rtok (drop0 Rs) = false ->
    stepRALoop k Ls (Rs ++ Ws) = stepRALoop (k + lead0 Rs) Ls (drop0 Rs ++ Ws).
Proof.
  induction Rs as [| r rest ih]; intros k Ls h.
  - cbn in h. discriminate h.
  - destruct r; cbn [app lead0 drop0] in *; try (rewrite Nat.add_0_r; reflexivity).
    cbn [stepRALoop]. rewrite (ih (S k) Ls h). f_equal. lia.
Qed.

Lemma evalR_ne_sBad_of_valid {m : SegMode} {k : nat} {Ls : list bool} {Rs : list RTok}
    (hv : ValidSeg (mkSeg m k Ls Rs)) :
  evalR Rs <> sBad.
Proof.
  pose proof (proj2 hv) as hm.
  destruct m; cbn [validMode] in hm; apply Bool.andb_true_iff in hm; intro hbad;
    rewrite hbad in hm; cbn in hm; destruct hm as [_ hfalse]; discriminate hfalse.
Qed.

Theorem checkSym_sound (fuel : nat) :
  forall (m : SegMode) (k : nat) (Ls : list bool) (Rs : list RTok) (t : SymTail),
    checkSym fuel m k Ls Rs t = true ->
    forall (Ws : list RTok), TailSat t Ws -> ValidSeg (mkSeg m k Ls (Rs ++ Ws)) ->
      Advances (evalCfg (mkSeg m k Ls (Rs ++ Ws))) CPInv.
Proof.
  induction fuel as [| fuel ih].
  - intros m k Ls Rs t hc. discriminate hc.
  - intros m k Ls Rs t hc Ws hW hv.
    destruct m.
    + (* mRA *)
      cbn [checkSym] in hc.
      pose proof (step_RA_sound k Ls (Rs ++ Ws) hv) as hStepRA.
      destruct (drop0 Rs) as [| t0 rest0] eqn:hD.
      * apply (callLeaf_sound k Ls Rs Ws t (is_even0 t) hv hW); [| exact hc].
        intro hpk. right. destruct t; [reflexivity | discriminate hpk].
      * assert (hne : isEmpty_rtok (drop0 Rs) = false) by (rewrite hD; reflexivity).
        pose proof (stepRALoop_append_drop0 Rs Ws k Ls hne) as hLoop.
        rewrite hD in hLoop.
        destruct t0.
        -- discriminate hc.
        -- (* t0 = r1 *)
           destruct rest0 as [| t1 rest1].
           ++ exact (callLeaf_sound k Ls Rs Ws t true hv hW (fun _ => or_introl hne) hc).
           ++ destruct t1.
              ** (* t1 = r0 *)
                 destruct rest1 as [| t2 rest2].
                 --- destruct t as [| mt].
                     +++ apply Bool.andb_true_iff in hc. destruct hc as [hc12 hc3].
                         apply Bool.andb_true_iff in hc12. destruct hc12 as [hc1 hc2].
                         rewrite hLoop in hStepRA.
                         destruct hW as [hGW [[Us hEq] | [[Us hEq] | [Us hEq]]]];
                           injection hEq as ->;
                           cbn [app stepRALoop] in hStepRA.
                         *** assert (hU : rmask_contains maskUA (evalR Us) = true).
                             { cbn [evalR] in hGW. cbn [maskUA rmask_contains].
                               destruct (evalR Us); cbn in *; discriminate || reflexivity. }
                             exact (Advances_of_stepPlus_leads (proj2 hStepRA)
                               (Advances_to_leads (ih mLD1 0 (oneRuns (k + lead0 Rs) Ls)
                                 [r0; r0; r1; r1; r0; r1] (stAny maskUA) hc1 Us hU (proj1 hStepRA)))).
                         *** assert (hU : rmask_contains maskSGSA00 (evalR Us) = true).
                             { cbn [evalR] in hGW. cbn [maskSGSA00 rmask_contains].
                               destruct (evalR Us); cbn in *; discriminate || reflexivity. }
                             exact (Advances_of_stepPlus_leads (proj2 hStepRA)
                               (Advances_to_leads (ih mLD1 0 (oneRuns (k + lead0 Rs) Ls)
                                 [r0; r0; r1; r2] (stAny maskSGSA00) hc2 Us hU (proj1 hStepRA)))).
                         *** assert (hU : rmask_contains maskSGSA00 (evalR Us) = true).
                             { cbn [evalR] in hGW. cbn [maskSGSA00 rmask_contains].
                               destruct (evalR Us); cbn in *; discriminate || reflexivity. }
                             exact (Advances_of_stepPlus_leads (proj2 hStepRA)
                               (Advances_to_leads (ih mLD1 0 (oneRuns (k + lead0 Rs) Ls)
                                 [r0; r0; r1; r3] (stAny maskSGSA00) hc3 Us hU (proj1 hStepRA)))).
                     +++ exact (callLeaf_sound k Ls Rs Ws (stAny mt) true hv hW (fun _ => or_introl hne) hc).
                 --- destruct t2.
                     +++ rewrite hLoop in hStepRA. cbn [app stepRALoop] in hStepRA.
                         exact (Advances_of_stepPlus_leads (proj2 hStepRA)
                           (Advances_to_leads (ih mLD1 0 (oneRuns (k + lead0 Rs) Ls)
                             (r0 :: r0 :: r1 :: r1 :: rest2) t hc Ws hW (proj1 hStepRA)))).
                     +++ rewrite hLoop in hStepRA. cbn [app stepRALoop] in hStepRA.
                         exact (Advances_of_stepPlus_leads (proj2 hStepRA)
                           (Advances_to_leads (ih mLD1 0 (oneRuns (k + lead0 Rs) Ls)
                             (r0 :: r0 :: r1 :: r2 :: rest2) t hc Ws hW (proj1 hStepRA)))).
                     +++ rewrite hLoop in hStepRA. cbn [app stepRALoop] in hStepRA.
                         exact (Advances_of_stepPlus_leads (proj2 hStepRA)
                           (Advances_to_leads (ih mLD1 0 (oneRuns (k + lead0 Rs) Ls)
                             (r0 :: r0 :: r1 :: r3 :: rest2) t hc Ws hW (proj1 hStepRA)))).
                     +++ exact (callLeaf_sound k Ls Rs Ws t true hv hW (fun _ => or_introl hne) hc).
              ** rewrite hLoop in hStepRA. cbn [app stepRALoop] in hStepRA.
                 exact (Advances_of_stepPlus_leads (proj2 hStepRA)
                   (Advances_to_leads (ih mRA 3 (pushZeroL (oneRuns (k + lead0 Rs) Ls))
                     rest1 t hc Ws hW (proj1 hStepRA)))).
              ** rewrite hLoop in hStepRA. cbn [app stepRALoop] in hStepRA.
                 exact (Advances_of_stepPlus_leads (proj2 hStepRA)
                   (Advances_to_leads (ih mRA 2 (pushZeroL (oneRuns (k + lead0 Rs) Ls))
                     (r1 :: rest1) t hc Ws hW (proj1 hStepRA)))).
              ** rewrite hLoop in hStepRA. cbn [app stepRALoop] in hStepRA.
                 exact (Advances_of_stepPlus_leads (proj2 hStepRA)
                   (Advances_to_leads (ih mRA 2 (pushZeroL (oneRuns (k + lead0 Rs) Ls))
                     (r2 :: rest1) t hc Ws hW (proj1 hStepRA)))).
        -- rewrite hLoop in hStepRA. cbn [app stepRALoop] in hStepRA.
           exact (Advances_of_stepPlus_leads (proj2 hStepRA)
             (Advances_to_leads (ih mLD1 0 (oneRuns (k + lead0 Rs) Ls)
               (r0 :: r0 :: r1 :: r0 :: rest0) t hc Ws hW (proj1 hStepRA)))).
        -- rewrite hLoop in hStepRA. cbn [app stepRALoop] in hStepRA.
           exact (Advances_of_stepPlus_leads (proj2 hStepRA)
             (Advances_to_leads (ih mLD1 0 (oneRuns (k + lead0 Rs) Ls)
               (r0 :: r0 :: r1 :: r1 :: rest0) t hc Ws hW (proj1 hStepRA)))).
    + (* mRAE *)
      cbn [checkSym] in hc.
      pose proof (step_RAE_sound k Ls (Rs ++ Ws) hv) as hStep.
      destruct Rs as [| t0 Rs1]; [discriminate hc |].
      destruct t0; try discriminate hc.
      destruct Rs1 as [| t1 rest1]; [discriminate hc |].
      destruct t1; try discriminate hc.
      * (* t1 = r0 *)
        destruct rest1 as [| t2 rest2]; [discriminate hc |].
        destruct t2; try discriminate hc.
        cbn [app stepRAE] in hStep.
        destruct Ls as [| b0 Ls''].
        -- exact (Advances_of_stepPlus_leads (proj2 hStep)
             (Advances_to_leads (ih mRA 2 [true; false; false; false]
               (r1 :: rest2) t hc Ws hW (proj1 hStep)))).
        -- exact (Advances_of_stepPlus_leads (proj2 hStep)
             (Advances_to_leads (ih mRA 2 (true :: false :: false :: false :: false :: Ls'')
               (r1 :: rest2) t hc Ws hW (proj1 hStep)))).
      * (* t1 = r1 *)
        apply Bool.andb_true_iff in hc. destruct hc as [hcE0 hcA0].
        cbn [app stepRAE] in hStep.
        pose proof (tailSat_mask t Ws hW) as hmW.
        destruct (rstate_eqb (evalR (rest1 ++ Ws)) sE) eqn:hEeq.
        -- apply rstate_eqb_eq in hEeq.
           assert (hnb : evalR (rest1 ++ Ws) <> sBad) by (rewrite hEeq; discriminate).
           pose proof (rmask_evalPrefix_sound rest1 Ws (symtail_mask t) hmW hnb) as hIn.
           apply Bool.orb_true_iff in hcE0.
           assert (hcE : checkSym fuel mRAE 3 (true :: false :: false :: Ls) rest1 t = true).
           { destruct hcE0 as [hfe | hok]; [| exact hok].
             apply Bool.negb_true_iff in hfe.
             exfalso. exact (rmask_not_e_of_false _ _ hIn hfe hEeq). }
           exact (Advances_of_stepPlus_leads (proj2 hStep)
             (Advances_to_leads (ih mRAE 3 (true :: false :: false :: Ls) rest1 t hcE Ws hW (proj1 hStep)))).
        -- apply rstate_eqb_neq in hEeq.
           pose proof (evalR_ne_sBad_of_valid (proj1 hStep)) as hnb.
           pose proof (rmask_evalPrefix_sound rest1 Ws (symtail_mask t) hmW hnb) as hIn.
           apply Bool.orb_true_iff in hcA0.
           assert (hcA : checkSym fuel mRA 3 (true :: false :: false :: Ls) rest1 t = true).
           { destruct hcA0 as [hfn | hok]; [| exact hok].
             apply Bool.negb_true_iff in hfn.
             exfalso. exact (hEeq (rmask_eq_e_of_anyNonE_false _ _ hIn hfn)). }
           exact (Advances_of_stepPlus_leads (proj2 hStep)
             (Advances_to_leads (ih mRA 3 (true :: false :: false :: Ls) rest1 t hcA Ws hW (proj1 hStep)))).
    + (* mLD1 *)
      cbn [checkSym] in hc.
      pose proof (step_LD1_sound k Ls (Rs ++ Ws) hv) as hStep.
      destruct Ls as [| b0 Ls1].
      * cbn [stepLD1] in hStep.
        exact (Advances_of_stepPlus_leads (proj2 hStep)
          (Advances_to_leads (ih mRA 1 [] Rs t hc Ws hW (proj1 hStep)))).
      * destruct b0; [discriminate hc |].
        destruct Ls1 as [| b1 Ls'].
        -- destruct Rs as [| t0 Rs1]; [discriminate hc |].
           destruct t0; try discriminate hc.
           destruct Rs1 as [| t1 rest]; [discriminate hc |].
           destruct t1; try discriminate hc.
           apply Bool.andb_true_iff in hc. destruct hc as [hcE0 hcA0].
           cbn [app stepLD1] in hStep.
           pose proof (tailSat_mask t Ws hW) as hmW.
           destruct (rstate_eqb (evalR (r1 :: rest ++ Ws)) sE) eqn:hEeq.
           ++ apply rstate_eqb_eq in hEeq.
              assert (hnb : evalR ((r1 :: rest) ++ Ws) <> sBad) by (cbn [app]; rewrite hEeq; discriminate).
              pose proof (rmask_evalPrefix_sound (r1 :: rest) Ws (symtail_mask t) hmW hnb) as hIn.
              apply Bool.orb_true_iff in hcE0.
              assert (hcE : checkSym fuel mRAE 3 [] (r1 :: rest) t = true).
              { destruct hcE0 as [hfe | hok]; [| exact hok].
                apply Bool.negb_true_iff in hfe.
                exfalso. exact (rmask_not_e_of_false _ _ hIn hfe hEeq). }
              exact (Advances_of_stepPlus_leads (proj2 hStep)
                (Advances_to_leads (ih mRAE 3 [] (r1 :: rest) t hcE Ws hW (proj1 hStep)))).
           ++ apply rstate_eqb_neq in hEeq.
              pose proof (evalR_ne_sBad_of_valid (proj1 hStep)) as hnb.
              pose proof (rmask_evalPrefix_sound (r1 :: rest) Ws (symtail_mask t) hmW hnb) as hIn.
              apply Bool.orb_true_iff in hcA0.
              assert (hcA : checkSym fuel mRA 3 [] (r1 :: rest) t = true).
              { destruct hcA0 as [hfn | hok]; [| exact hok].
                apply Bool.negb_true_iff in hfn.
                exfalso. exact (hEeq (rmask_eq_e_of_anyNonE_false _ _ hIn hfn)). }
              exact (Advances_of_stepPlus_leads (proj2 hStep)
                (Advances_to_leads (ih mRA 3 [] (r1 :: rest) t hcA Ws hW (proj1 hStep)))).
        -- destruct b1; [discriminate hc |].
           cbn [stepLD1] in hStep.
           exact (Advances_of_stepPlus_leads (proj2 hStep)
             (Advances_to_leads (ih mLD0 0 Ls' (r1 :: Rs) t hc Ws hW (proj1 hStep)))).
    + (* mLD0 *)
      cbn [checkSym] in hc.
      destruct Ls as [| b0 Ls1].
      * pose proof (step_LD0_sound k [] (Rs ++ Ws) (mkSeg mRA 1 [] (Rs ++ Ws)) hv eq_refl) as hStep.
        exact (Advances_of_stepPlus_leads (proj2 hStep)
          (Advances_to_leads (ih mRA 1 [] Rs t hc Ws hW (proj1 hStep)))).
      * destruct b0.
        -- destruct Ls1 as [| b1 Ls']; [discriminate hc |].
           destruct b1; [discriminate hc |].
           destruct Rs as [| t0 rest]; [discriminate hc |].
           destruct t0; try discriminate hc.
           pose proof (step_LD0_sound k (true :: false :: Ls') (r1 :: rest ++ Ws)
             (mkSeg mLD0 0 Ls' (r1 :: r2 :: rest ++ Ws)) hv eq_refl) as hStep.
           exact (Advances_of_stepPlus_leads (proj2 hStep)
             (Advances_to_leads (ih mLD0 0 Ls' (r1 :: r2 :: rest) t hc Ws hW (proj1 hStep)))).
        -- destruct Ls1 as [| b1 Ls'].
           ++ destruct Rs as [| t0 rest]; [discriminate hc |].
              destruct t0; try discriminate hc.
              pose proof (step_LD0_sound k [false] (r1 :: rest ++ Ws)
                (mkSeg mRA 1 [] (r0 :: rest ++ Ws)) hv eq_refl) as hStep.
              exact (Advances_of_stepPlus_leads (proj2 hStep)
                (Advances_to_leads (ih mRA 1 [] (r0 :: rest) t hc Ws hW (proj1 hStep)))).
           ++ destruct b1.
              ** destruct Rs as [| t0 rest]; [discriminate hc |].
                 destruct t0; try discriminate hc.
                 pose proof (step_LD0_sound k (false :: true :: Ls') (r1 :: rest ++ Ws)
                   (mkSeg mRA 2 Ls' (r0 :: rest ++ Ws)) hv eq_refl) as hStep.
                 exact (Advances_of_stepPlus_leads (proj2 hStep)
                   (Advances_to_leads (ih mRA 2 Ls' (r0 :: rest) t hc Ws hW (proj1 hStep)))).
              ** pose proof (step_LD0_sound k (false :: false :: Ls') (Rs ++ Ws)
                   (mkSeg mLD0 0 Ls' (r1 :: Rs ++ Ws)) hv eq_refl) as hStep.
                 exact (Advances_of_stepPlus_leads (proj2 hStep)
                   (Advances_to_leads (ih mLD0 0 Ls' (r1 :: Rs) t hc Ws hW (proj1 hStep)))).
Qed.

Definition checkAllCPs : bool :=
  ltree_checkAll (fun Ls => andb (validL Ls) (checkSym 250 mLD0 0 Ls [r1] stEven0)) cpTree.

Lemma checkAllCPs_true : checkAllCPs = true.
Proof.
  vm_compute. reflexivity.
Qed.

Theorem cpInv_advances : forall cfg, CPInv cfg -> Advances cfg CPInv.
Proof.
  intros cfg [Ls [Rs [hIn [hGood ->]]]].
  pose proof (ltree_checkAll_sound
    (fun Ls0 => andb (validL Ls0) (checkSym 250 mLD0 0 Ls0 [r1] stEven0))
    cpTree checkAllCPs_true Ls hIn) as hCheck.
  apply Bool.andb_true_iff in hCheck. destruct hCheck as [hL hSym].
  assert (hW_ex : exists Ws, Rs = r1 :: Ws).
  { destruct hGood as [hG_ [[Us ->] | [[Us ->] | [Us ->]]]]; eexists; reflexivity. }
  destruct hW_ex as [Ws ->].
  assert (hv : ValidSeg (mkSeg mLD0 0 Ls ([r1] ++ Ws))).
  { split; [exact hL |].
    cbn [app validMode Nat.eqb startsWith1 andb].
    rewrite (proj1 hGood). reflexivity. }
  exact (checkSym_sound 250 mLD0 0 Ls [r1] stEven0 hSym Ws hGood hv).
Qed.

(* ========================================================================== *)
(* Section 5: 32-Macro-Step Initial Orbit Bridge & Final Non-Halting Theorem  *)
(* ========================================================================== *)

Fixpoint runMacro (n : nat) (s : SegState) : option SegState :=
  match n with
  | 0 => Some s
  | S n' =>
    match stepMacro s with
    | Some s' => runMacro n' s'
    | None => None
    end
  end.

Lemma runMacro_sound (n : nat) :
  forall s s', ValidSeg s -> runMacro n s = Some s' ->
    ValidSeg s' /\ (evalCfg s -[ tm ]->* evalCfg s').
Proof.
  induction n as [| n ih]; intros s s' hv h.
  - cbn [runMacro] in h. injection h as <-.
    split; [exact hv | apply evstep_refl].
  - cbn [runMacro] in h.
    destruct (stepMacro s) as [s1 |] eqn:h1; [| discriminate h].
    destruct (segmented_step_sound s s1 hv h1) as [hv1 hp1].
    destruct (ih s1 s' hv1 h) as [hv' hs'].
    split; [exact hv' | exact (evstep_trans tm _ _ _ (progress_evstep tm _ _ hp1) hs')].
Qed.

Definition cpInitL : list bool :=
  [true; false; true; false; false; false; false; false; false; true; false; false; true; false; false].
Definition cpInitR : list RTok := [r1; r0; r0; r1].

Lemma runMacro_32 : runMacro 32 s0_seg = Some (mkSeg mLD0 0 cpInitL cpInitR).
Proof.
  vm_compute. reflexivity.
Qed.

Lemma cpInitL_in : ltree_in cpInitL cpTree.
Proof.
  apply isCP_sound. vm_compute. reflexivity.
Qed.

Lemma cpInitR_good : GoodRetR cpInitR.
Proof.
  split; [reflexivity | left; exists (@nil RTok); reflexivity].
Qed.

Theorem nonhalt_internal : ~ halts tm c0.
Proof.
  pose proof (proj2 (runMacro_sound 32 s0_seg (mkSeg mLD0 0 cpInitL cpInitR)
    valid_s0_seg runMacro_32)) as h32.
  assert (hInit : c0 -[ tm ]->* evalCfg (mkSeg mLD0 0 cpInitL cpInitR)).
  { exact (evstep_trans tm _ _ _ (progress_evstep tm _ _ init_reaches_s0_seg) h32). }
  apply (@nonhalt_of_advances CPInv (evalCfg (mkSeg mLD0 0 cpInitL cpInitR))).
  - exact hInit.
  - exists cpInitL, cpInitR.
    split; [exact cpInitL_in | split; [exact cpInitR_good | reflexivity]].
  - exact cpInv_advances.
Qed.

End Internal.

Theorem nonhalt : ~ halts tm c0.
Proof. exact Internal.nonhalt_internal. Qed.
