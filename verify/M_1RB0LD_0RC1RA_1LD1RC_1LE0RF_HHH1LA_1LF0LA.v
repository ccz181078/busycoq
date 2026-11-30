(* 1RB0LD_0RC1RA_1LD1RC_1LE0RF_---1LA_1LF0LA never halts. *)

From Coq Require Import Bool List Lists.Streams PeanoNat NArith Lia String.
From BusyCoq Require Import Individual62.
Import ListNotations.

Set Default Goal Selector "!".

Definition tm : TM := TM_from_str "1RB0LD_0RC1RA_1LD1RC_1LE0RF_---1LA_1LF0LA".
Arguments tm _ : simpl never.

Module Internal.

Close Scope sym_scope.
Open Scope list_scope.
Open Scope bool_scope.
Open Scope nat_scope.

Local Notation "'0inf'" := (@const Sym S0).

(* ========================================================================== *)
(* Section 1: Tape Helpers, Fast Execution Tactics, & Constructive Safety     *)
(* ========================================================================== *)

Lemma zero_cons_0inf : S0 >> 0inf = 0inf.
Proof.
  symmetry. apply const_unfold.
Qed.

Fixpoint repSym (b : Sym) (k : nat) (s : side) : side :=
  match k with
  | 0 => s
  | S k' => b >> repSym b k' s
  end.

Lemma repSym_snoc (b : Sym) (k : nat) (s : side) :
  repSym b k (b >> s) = b >> repSym b k s.
Proof.
  induction k as [| k ih].
  - reflexivity.
  - cbn [repSym]. f_equal. exact ih.
Qed.

Definition ptrans {c1 c2 c3 : Q * tape}
    (h1 : c1 -[ tm ]->+ c2) (h2 : c2 -[ tm ]->+ c3) : c1 -[ tm ]->+ c3 :=
  progress_trans tm c1 c2 c3 h1 h2.

Definition ps_trans {c1 c2 c3 : Q * tape}
    (h1 : c1 -[ tm ]->+ c2) (h2 : c2 -[ tm ]->* c3) : c1 -[ tm ]->+ c3 :=
  progress_evstep_trans tm c1 c2 c3 h1 h2.

Definition sp_trans {c1 c2 c3 : Q * tape}
    (h1 : c1 -[ tm ]->* c2) (h2 : c2 -[ tm ]->+ c3) : c1 -[ tm ]->+ c3 :=
  evstep_progress_trans tm c1 c2 c3 h1 h2.

Definition s_trans {c1 c2 c3 : Q * tape}
    (h1 : c1 -[ tm ]->* c2) (h2 : c2 -[ tm ]->* c3) : c1 -[ tm ]->* c3 :=
  evstep_trans tm c1 c2 c3 h1 h2.

Definition p_to_s {c1 c2 : Q * tape}
    (h : c1 -[ tm ]->+ c2) : c1 -[ tm ]->* c2 :=
  progress_evstep tm c1 c2 h.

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

Definition Safe (n : nat) (c : Q * tape) : Prop :=
  forall j, j <= n -> ~ halts_in tm c j.

Arguments Safe _ _ : simpl never.

Lemma Safe_of_stepPlus {n : nat} {c c' : Q * tape}
    (Hstep : c -[ tm ]->+ c')
    (Hnext : forall n', n' < n -> Safe n' c') :
  Safe n c.
Proof.
  intros j Hj Hhalt.
  destruct (progress_multistep tm c c' Hstep) as [k Hms].
  destruct (Nat.leb_spec (S k) j) as [Hle | Hgt].
  - assert (Hlt : j - S k < n) by lia.
    exact (Hnext (j - S k) Hlt (j - S k) (Nat.le_refl _)
      (preceeds_halt tm c c' (S k) j Hhalt Hms Hle)).
  - assert (Hgt' : S k > j) by lia.
    exact (exceeds_halt tm c c' (S k) j Hhalt Hgt' Hms).
Qed.

Lemma nonhalt_of_forall_safe (c_start : Q * tape)
    (Hinit : c0 -[ tm ]->* c_start)
    (Hsafe : forall n, Safe n c_start) :
  ~ halts tm c0.
Proof.
  apply (multistep_nonhalt tm c0 c_start Hinit).
  intros [n Hhalt].
  exact (Hsafe n n (Nat.le_refl n) Hhalt).
Qed.

(* ========================================================================== *)
(* Section 2: 1-Param Left & Tagged Right Stack Encodings                     *)
(* ========================================================================== *)

Inductive RElem : Type :=
  | r0 (d : nat)
  | r1 (d : nat).

Fixpoint encL (Ls : list nat) : side :=
  match Ls with
  | [] => 0inf
  | a :: Lr => repSym S1 (S a) (S0 >> encL Lr)
  end.

Fixpoint encR (Rs : list RElem) : side :=
  match Rs with
  | [] => 0inf
  | r0 d :: Rr => repSym S1 (S d) (S0 >> encR Rr)
  | r1 d :: Rr => repSym S1 (S d) (S0 >> (S0 >> encR Rr))
  end.

Definition bumpL (Ls : list nat) : list nat :=
  match Ls with
  | [] => [0]
  | a :: Lr => S a :: Lr
  end.

Definition bumpR (Rs : list RElem) : list RElem :=
  match Rs with
  | [] => [r0 0]
  | r0 d :: Rr => r0 (S d) :: Rr
  | r1 d :: Rr => r1 (S d) :: Rr
  end.

Lemma encL_cons_one (Ls : list nat) :
  S1 >> encL Ls = encL (bumpL Ls).
Proof.
  destruct Ls as [| a Lr].
  - cbn [bumpL encL repSym]. rewrite zero_cons_0inf. reflexivity.
  - reflexivity.
Qed.

Lemma encR_cons_one (Rs : list RElem) :
  S1 >> encR Rs = encR (bumpR Rs).
Proof.
  destruct Rs as [| [d | d] Rr].
  - cbn [bumpR encR repSym]. rewrite zero_cons_0inf. reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

(* ========================================================================== *)
(* Section 3: Stack Configurations & Exact 1-Step Transition Rules            *)
(* ========================================================================== *)

Definition cfgA (Ls : list nat) (Rs : list RElem) : Q * tape :=
  (A, (encL Ls, S0, encR Rs)).

Definition cfgB (Ls : list nat) (Rs : list RElem) : Q * tape :=
  (B, (encL Ls, S0, encR Rs)).

Definition cfgC (Ls : list nat) (Rs : list RElem) : Q * tape :=
  (C, (encL Ls, S0, encR Rs)).

Definition cfgD (Ls : list nat) (Rs : list RElem) : Q * tape :=
  (D, (encL Ls, S0, encR Rs)).

Definition cfgF (Ls : list nat) (Rs : list RElem) : Q * tape :=
  (F, (encL Ls, S0, encR Rs)).

Definition cfgE (Ls : list nat) (Rs : list RElem) : Q * tape :=
  encL Ls <{{E}} encR Rs.

Lemma walk_right_C (d : nat) :
  forall (s z : side),
    (s {{C}}> repSym S1 d z) -[ tm ]->* (repSym S1 d s {{C}}> z).
Proof.
  induction d as [| d ih]; intros s z.
  - cbn [repSym]. apply evstep_refl.
  - cbn [repSym].
    assert (h1 : (s {{C}}> (S1 >> repSym S1 d z)) -[ tm ]->+
                 ((S1 >> s) {{C}}> repSym S1 d z)) by run_steps.
    pose proof (ih (S1 >> s) z) as h2.
    rewrite repSym_snoc in h2.
    exact (s_trans (p_to_s h1) h2).
Qed.

Lemma rule_A_nil (Ls : list nat) :
  cfgA Ls [] -[ tm ]->+ cfgB (bumpL Ls) [].
Proof.
  unfold cfgA, cfgB. rewrite <- encL_cons_one. cbn [encR]. run_steps.
Qed.

Lemma rule_A_r0_zero (Ls : list nat) (Rs : list RElem) :
  cfgA Ls (r0 0 :: Rs) -[ tm ]->+ cfgA (bumpL (bumpL Ls)) Rs.
Proof.
  unfold cfgA. rewrite <- !encL_cons_one. cbn [encR repSym]. run_steps.
Qed.

Lemma rule_A_r1_zero (Ls : list nat) (Rs : list RElem) :
  cfgA Ls (r1 0 :: Rs) -[ tm ]->+ cfgB (bumpL (bumpL (bumpL Ls))) Rs.
Proof.
  unfold cfgA, cfgB. rewrite <- !encL_cons_one. cbn [encR repSym]. run_steps.
Qed.

Lemma rule_A_r0_succ (Ls : list nat) (d : nat) (Rs : list RElem) :
  cfgA Ls (r0 (S d) :: Rs) -[ tm ]->+ cfgF (bumpL Ls) (r0 d :: Rs).
Proof.
  unfold cfgA, cfgF. rewrite <- encL_cons_one. cbn [encR repSym]. run_steps.
Qed.

Lemma rule_A_r1_succ (Ls : list nat) (d : nat) (Rs : list RElem) :
  cfgA Ls (r1 (S d) :: Rs) -[ tm ]->+ cfgF (bumpL Ls) (r1 d :: Rs).
Proof.
  unfold cfgA, cfgF. rewrite <- encL_cons_one. cbn [encR repSym]. run_steps.
Qed.

Lemma rule_B_nil (Ls : list nat) :
  cfgB Ls [] -[ tm ]->+ cfgD Ls [r0 0].
Proof.
  unfold cfgB, cfgD. cbn [encR repSym]. rewrite zero_cons_0inf. run_steps.
Qed.

Lemma rule_B_r0_to_C (Ls : list nat) (d : nat) (Rs : list RElem) :
  cfgB Ls (r0 d :: Rs) -[ tm ]->+ cfgC (d :: Ls) Rs.
Proof.
  assert (h1 : cfgB Ls (r0 d :: Rs) -[ tm ]->+
               ((S0 >> encL Ls) {{C}}> encR (r0 d :: Rs))).
  { unfold cfgB. run_steps. }
  pose proof (walk_right_C (S d) (S0 >> encL Ls) (S0 >> encR Rs)) as h2.
  exact (ps_trans h1 h2).
Qed.

Lemma rule_C_cons (a : nat) (Ls : list nat) (Rs : list RElem) :
  cfgC (a :: Ls) Rs -[ tm ]->+ cfgB (a :: Ls) Rs.
Proof.
  unfold cfgC, cfgB.
  destruct a as [| a']; cbn [encL repSym]; run_steps.
Qed.

Lemma rule_B_r0 (Ls : list nat) (d : nat) (Rs : list RElem) :
  cfgB Ls (r0 d :: Rs) -[ tm ]->+ cfgB (d :: Ls) Rs.
Proof.
  exact (ptrans (rule_B_r0_to_C Ls d Rs) (rule_C_cons d Ls Rs)).
Qed.

Lemma rule_B_r1 (Ls : list nat) (d : nat) (Rs : list RElem) :
  cfgB Ls (r1 d :: Rs) -[ tm ]->+ cfgD (d :: Ls) (bumpR Rs).
Proof.
  assert (h1 : cfgB Ls (r1 d :: Rs) -[ tm ]->+
               ((S0 >> encL Ls) {{C}}> encR (r1 d :: Rs))).
  { unfold cfgB. run_steps. }
  pose proof (walk_right_C (S d) (S0 >> encL Ls) (S0 >> (S0 >> encR Rs))) as h2.
  assert (h3 : (encL (d :: Ls) {{C}}> (S0 >> (S0 >> encR Rs))) -[ tm ]->+
               cfgD (d :: Ls) (bumpR Rs)).
  { unfold cfgD. rewrite <- encR_cons_one.
     destruct d as [| d']; cbn [encL repSym]; run_steps. }
  exact (ptrans (ps_trans h1 h2) h3).
Qed.

Lemma rule_D (Ls : list nat) (Rs : list RElem) :
  cfgD Ls Rs -[ tm ]->+ cfgE Ls (bumpR Rs).
Proof.
  unfold cfgD, cfgE. rewrite <- encR_cons_one. run_steps.
Qed.

Lemma rule_E_zero (Ls : list nat) (Rs : list RElem) :
  cfgE (0 :: Ls) Rs -[ tm ]->+ cfgA Ls (bumpR Rs).
Proof.
  unfold cfgE, cfgA. rewrite <- encR_cons_one. cbn [encL repSym]. run_steps.
Qed.

Lemma rule_E_one (Ls : list nat) (Rs : list RElem) :
  cfgE (1 :: Ls) Rs -[ tm ]->+ cfgE Ls (r0 0 :: bumpR Rs).
Proof.
  unfold cfgE. cbn [encL encR repSym]. rewrite <- encR_cons_one. run_steps.
Qed.

Lemma rule_E_two (Ls : list nat) (Rs : list RElem) :
  cfgE (2 :: Ls) Rs -[ tm ]->+ cfgF Ls (bumpR (bumpR (bumpR Rs))).
Proof.
  unfold cfgE, cfgF. rewrite <- !encR_cons_one. cbn [encL repSym]. run_steps.
Qed.

Lemma rule_E_add3 (a : nat) (Ls : list nat) (Rs : list RElem) :
  cfgE (S (S (S a)) :: Ls) Rs -[ tm ]->+ cfgF (a :: Ls) (bumpR (bumpR Rs)).
Proof.
  unfold cfgE, cfgF. rewrite <- !encR_cons_one.
  change (encL (S (S (S a)) :: Ls)) with (S1 >> (S1 >> (S1 >> encL (a :: Ls)))).
  run_steps.
Qed.

Lemma rule_F_zero (Ls : list nat) (Rs : list RElem) :
  cfgF (0 :: Ls) Rs -[ tm ]->+ cfgB (bumpL Ls) (bumpR Rs).
Proof.
  unfold cfgF, cfgB. rewrite <- encL_cons_one, <- encR_cons_one.
  cbn [encL repSym]. run_steps.
Qed.

Lemma rule_F_one (Ls : list nat) (Rs : list RElem) :
  cfgF (1 :: Ls) Rs -[ tm ]->+ cfgE Ls (r1 0 :: bumpR Rs).
Proof.
  unfold cfgF, cfgE. cbn [encL encR repSym]. rewrite <- encR_cons_one. run_steps.
Qed.

Lemma rule_F_two (Ls : list nat) (Rs : list RElem) :
  cfgF (2 :: Ls) Rs -[ tm ]->+ cfgF Ls (r0 1 :: bumpR Rs).
Proof.
  unfold cfgF. cbn [encL encR repSym]. rewrite <- encR_cons_one. run_steps.
Qed.

Lemma rule_F_add3 (a : nat) (Ls : list nat) (Rs : list RElem) :
  cfgF (S (S (S a)) :: Ls) Rs -[ tm ]->+ cfgF (a :: Ls) (r0 0 :: bumpR Rs).
Proof.
  unfold cfgF. cbn [encR repSym]. rewrite <- encR_cons_one.
  change (encL (S (S (S a)) :: Ls)) with (S1 >> (S1 >> (S1 >> encL (a :: Ls)))).
  run_steps.
Qed.

Lemma init_to_cfgB_zero :
  c0 -[ tm ]->+ cfgB [0] [].
Proof.
  unfold c0, tape0, cfgB. cbn [encL encR repSym].
  rewrite zero_cons_0inf. run_steps.
Qed.

(* ========================================================================== *)
(* Section 4: Bottom Mirror-Wall Crystal (ones m ++ [0])                      *)
(* ========================================================================== *)

Fixpoint ones (m : nat) : list nat :=
  match m with
  | 0 => []
  | S m' => 1 :: ones m'
  end.

Fixpoint r0Ones (m : nat) : list RElem :=
  match m with
  | 0 => []
  | S m' => r0 1 :: r0Ones m'
  end.

Lemma ones_add (a b : nat) : ones (a + b) = ones a ++ ones b.
Proof.
  induction a as [| a ih].
  - reflexivity.
  - cbn [Nat.add ones app]. f_equal. exact ih.
Qed.

Lemma r0Ones_snoc (m : nat) (Rs : list RElem) :
  r0Ones m ++ r0 1 :: Rs = r0Ones (S m) ++ Rs.
Proof.
  induction m as [| m ih].
  - reflexivity.
  - cbn [r0Ones app]. f_equal. exact ih.
Qed.

Lemma ones_snoc (m : nat) (Ls : list nat) :
  ones m ++ 1 :: Ls = ones (S m) ++ Ls.
Proof.
  induction m as [| m ih].
  - reflexivity.
  - cbn [ones app]. f_equal. exact ih.
Qed.

Lemma E_ones_go (m : nat) :
  forall (Rs : list RElem),
    cfgE (ones m ++ [0]) (r0 0 :: Rs) -[ tm ]->+ cfgA [] (r0Ones (S m) ++ Rs).
Proof.
  induction m as [| m ih]; intro Rs.
  - cbn [ones r0Ones app]. exact (rule_E_zero [] (r0 0 :: Rs)).
  - cbn [ones app].
    pose proof (rule_E_one (ones m ++ [0]) (r0 0 :: Rs)) as h1.
    cbn [bumpR] in h1.
    pose proof (ih (r0 1 :: Rs)) as h2.
    rewrite r0Ones_snoc in h2.
    exact (ptrans h1 h2).
Qed.

Lemma B_r0Ones_go (m : nat) :
  forall (Ls : list nat) (Rs : list RElem),
    cfgB Ls (r0Ones m ++ Rs) -[ tm ]->* cfgB (ones m ++ Ls) Rs.
Proof.
  induction m as [| m ih]; intros Ls Rs.
  - cbn [r0Ones ones app]. apply evstep_refl.
  - cbn [r0Ones app].
    pose proof (rule_B_r0 Ls 1 (r0Ones m ++ Rs)) as h1.
    pose proof (ih (1 :: Ls) Rs) as h2.
    rewrite ones_snoc in h2.
    exact (p_to_s (ps_trans h1 h2)).
Qed.

Lemma A_nil_r0_one (Rs : list RElem) :
  cfgA [] (r0 1 :: Rs) -[ tm ]->+ cfgB [0] (r0 1 :: Rs).
Proof.
  exact (ptrans (rule_A_r0_succ [] 0 Rs) (rule_F_zero [] (r0 0 :: Rs))).
Qed.

Lemma E_ones_zero (m : nat) (Rs : list RElem) :
  cfgE (ones (S m) ++ [0]) Rs -[ tm ]->+ cfgB (ones (S m) ++ [0]) (bumpR Rs).
Proof.
  cbn [ones app].
  pose proof (rule_E_one (ones m ++ [0]) Rs) as h1.
  pose proof (E_ones_go m (bumpR Rs)) as h2.
  pose proof (A_nil_r0_one (r0Ones m ++ bumpR Rs)) as h3.
  pose proof (B_r0Ones_go (S m) [0] (bumpR Rs)) as h4.
  exact (ps_trans (ptrans h1 (ptrans h2 h3)) h4).
Qed.

Lemma D_ones_zero (m : nat) (Rs : list RElem) :
  cfgD (ones (S m) ++ [0]) Rs -[ tm ]->+ cfgB (ones (S m) ++ [0]) (bumpR (bumpR Rs)).
Proof.
  exact (ptrans (rule_D (ones (S m) ++ [0]) Rs) (E_ones_zero m (bumpR Rs))).
Qed.

Lemma F_ones_zero (m : nat) (Rs : list RElem) :
  cfgF (ones (S (S m)) ++ [0]) Rs -[ tm ]->+
    cfgB (ones (S (S m)) ++ [0]) (bumpR (bumpR (bumpR (bumpR Rs)))).
Proof.
  assert (h1 : cfgF (ones (S (S m)) ++ [0]) Rs -[ tm ]->+
               cfgE (ones (S m) ++ [0]) (r1 0 :: bumpR Rs)).
  { exact (rule_F_one (ones (S m) ++ [0]) Rs). }
  pose proof (E_ones_zero m (r1 0 :: bumpR Rs)) as h2.
  cbn [bumpR] in h2.
  pose proof (rule_B_r1 (ones (S m) ++ [0]) 1 (bumpR Rs)) as h3.
  pose proof (D_ones_zero (S m) (bumpR (bumpR Rs))) as h4.
  exact (ptrans h1 (ptrans h2 (ptrans h3 h4))).
Qed.

(* ========================================================================== *)
(* Section 5: Reflective Raw & Parametric Stack Steppers                      *)
(* ========================================================================== *)

Inductive IMode : Type :=
  | mA | mB | mD | mF | mE.

Definition evalIMode (md : IMode) (Ls : list nat) (Rs : list RElem) : Q * tape :=
  match md with
  | mA => cfgA Ls Rs
  | mB => cfgB Ls Rs
  | mD => cfgD Ls Rs
  | mF => cfgF Ls Rs
  | mE => cfgE Ls Rs
  end.

Definition RawState : Type := IMode * (list nat * list RElem).

Definition stepRaw (st : RawState) : option RawState :=
  let '(md, (Ls, Rs)) := st in
  match md with
  | mA =>
    match Rs with
    | [] => Some (mB, (bumpL Ls, []))
    | r0 0 :: R' => Some (mA, (bumpL (bumpL Ls), R'))
    | r1 0 :: R' => Some (mB, (bumpL (bumpL (bumpL Ls)), R'))
    | r0 (S d) :: R' => Some (mF, (bumpL Ls, r0 d :: R'))
    | r1 (S d) :: R' => Some (mF, (bumpL Ls, r1 d :: R'))
    end
  | mB =>
    match Rs with
    | [] => Some (mD, (Ls, [r0 0]))
    | r0 d :: R' => Some (mB, (d :: Ls, R'))
    | r1 d :: R' => Some (mD, (d :: Ls, bumpR R'))
    end
  | mD => Some (mE, (Ls, bumpR Rs))
  | mF =>
    match Ls with
    | [] => None
    | 0 :: L' => Some (mB, (bumpL L', bumpR Rs))
    | 1 :: L' => Some (mE, (L', r1 0 :: bumpR Rs))
    | 2 :: L' => Some (mF, (L', r0 1 :: bumpR Rs))
    | S (S (S a)) :: L' => Some (mF, (a :: L', r0 0 :: bumpR Rs))
    end
  | mE =>
    match Ls with
    | [] => None
    | 0 :: L' => Some (mA, (L', bumpR Rs))
    | 1 :: L' => Some (mE, (L', r0 0 :: bumpR Rs))
    | 2 :: L' => Some (mF, (L', bumpR (bumpR (bumpR Rs))))
    | S (S (S a)) :: L' => Some (mF, (a :: L', bumpR (bumpR Rs)))
    end
  end.

Lemma stepRaw_sound (s s' : RawState) (h : stepRaw s = Some s') :
  evalIMode (fst s) (fst (snd s)) (snd (snd s)) -[ tm ]->+
  evalIMode (fst s') (fst (snd s')) (snd (snd s')).
Proof.
  destruct s as [md [Ls Rs]].
  destruct md; cbn [stepRaw] in h.
  - destruct Rs as [| [d | d] R'].
    + injection h as <-. exact (rule_A_nil Ls).
    + destruct d as [| d']; injection h as <-;
        [exact (rule_A_r0_zero Ls R') | exact (rule_A_r0_succ Ls d' R')].
    + destruct d as [| d']; injection h as <-;
        [exact (rule_A_r1_zero Ls R') | exact (rule_A_r1_succ Ls d' R')].
  - destruct Rs as [| [d | d] R'].
    + injection h as <-. exact (rule_B_nil Ls).
    + injection h as <-. exact (rule_B_r0 Ls d R').
    + injection h as <-. exact (rule_B_r1 Ls d R').
  - injection h as <-. exact (rule_D Ls Rs).
  - destruct Ls as [| [| [| [| a]]] L']; try discriminate h; injection h as <-.
    + exact (rule_F_zero L' Rs).
    + exact (rule_F_one L' Rs).
    + exact (rule_F_two L' Rs).
    + exact (rule_F_add3 a L' Rs).
  - destruct Ls as [| [| [| [| a]]] L']; try discriminate h; injection h as <-.
    + exact (rule_E_zero L' Rs).
    + exact (rule_E_one L' Rs).
    + exact (rule_E_two L' Rs).
    + exact (rule_E_add3 a L' Rs).
Qed.

Fixpoint iter_pos {X : Type} (p : positive) (f : X -> X) (x : X) : X :=
  match p with
  | xH => f x
  | xO q => iter_pos q f (iter_pos q f x)
  | xI q => f (iter_pos q f (iter_pos q f x))
  end.

Definition stepRawOpt (o : option RawState) : option RawState :=
  match o with
  | Some s => stepRaw s
  | None => None
  end.

Lemma iter_pos_raw_none (p : positive) :
  iter_pos p stepRawOpt None = None.
Proof.
  induction p as [q ih | q ih |]; cbn [iter_pos]; rewrite ?ih; reflexivity.
Qed.

Lemma iter_pos_raw_sound (p : positive) :
  forall (s s' : RawState),
    iter_pos p stepRawOpt (Some s) = Some s' ->
    evalIMode (fst s) (fst (snd s)) (snd (snd s)) -[ tm ]->+
    evalIMode (fst s') (fst (snd s')) (snd (snd s')).
Proof.
  induction p as [q ih | q ih |]; intros s s' h; cbn [iter_pos] in h.
  - destruct (iter_pos q stepRawOpt (Some s)) as [s1 |] eqn:h1.
    + destruct (iter_pos q stepRawOpt (Some s1)) as [s2 |] eqn:h2.
      * exact (ptrans (ptrans (ih s s1 h1) (ih s1 s2 h2)) (stepRaw_sound s2 s' h)).
      * discriminate h.
    + rewrite iter_pos_raw_none in h. discriminate h.
  - destruct (iter_pos q stepRawOpt (Some s)) as [s1 |] eqn:h1.
    + exact (ptrans (ih s s1 h1) (ih s1 s' h)).
    + rewrite iter_pos_raw_none in h. discriminate h.
  - exact (stepRaw_sound s s' h).
Qed.

Definition bumpL_ne (Ls : list nat) : option (list nat) :=
  match Ls with
  | [] => None
  | a :: Lr => Some (S a :: Lr)
  end.

Definition bumpR_ne (Rs : list RElem) : option (list RElem) :=
  match Rs with
  | [] => None
  | r0 d :: Rr => Some (r0 (S d) :: Rr)
  | r1 d :: Rr => Some (r1 (S d) :: Rr)
  end.

Lemma bumpL_ne_append (Ls L' Lt : list nat) (h : bumpL_ne Ls = Some L') :
  bumpL (Ls ++ Lt) = L' ++ Lt.
Proof.
  destruct Ls as [| a Lr]; [discriminate h | injection h as <-; reflexivity].
Qed.

Lemma bumpR_ne_append (Rs R' Rt : list RElem) (h : bumpR_ne Rs = Some R') :
  bumpR (Rs ++ Rt) = R' ++ Rt.
Proof.
  destruct Rs as [| [d | d] Rr];
    [discriminate h | injection h as <-; reflexivity | injection h as <-; reflexivity].
Qed.

Definition stepParam (paramR : bool) (st : RawState) : option RawState :=
  let '(md, (Ls, Rs)) := st in
  match md with
  | mA =>
    match Rs with
    | [] =>
      if paramR then None
      else match bumpL_ne Ls with Some L1 => Some (mB, (L1, [])) | None => None end
    | r0 0 :: R' =>
      match bumpL_ne Ls with
      | Some L1 => match bumpL_ne L1 with Some L2 => Some (mA, (L2, R')) | None => None end
      | None => None
      end
    | r1 0 :: R' =>
      match bumpL_ne Ls with
      | Some L1 =>
        match bumpL_ne L1 with
        | Some L2 => match bumpL_ne L2 with Some L3 => Some (mB, (L3, R')) | None => None end
        | None => None
        end
      | None => None
      end
    | r0 (S d) :: R' =>
      match bumpL_ne Ls with Some L1 => Some (mF, (L1, r0 d :: R')) | None => None end
    | r1 (S d) :: R' =>
      match bumpL_ne Ls with Some L1 => Some (mF, (L1, r1 d :: R')) | None => None end
    end
  | mB =>
    match Rs with
    | [] => if paramR then None else Some (mD, (Ls, [r0 0]))
    | r0 d :: R' => Some (mB, (d :: Ls, R'))
    | r1 d :: R' =>
      if paramR then
        match bumpR_ne R' with Some R1 => Some (mD, (d :: Ls, R1)) | None => None end
      else Some (mD, (d :: Ls, bumpR R'))
    end
  | mD =>
    if paramR then
      match bumpR_ne Rs with Some R1 => Some (mE, (Ls, R1)) | None => None end
    else Some (mE, (Ls, bumpR Rs))
  | mF =>
    match Ls with
    | [] => None
    | 0 :: L' =>
      match bumpL_ne L' with
      | None => None
      | Some L1 =>
        if paramR then
          match bumpR_ne Rs with Some R1 => Some (mB, (L1, R1)) | None => None end
        else Some (mB, (L1, bumpR Rs))
      end
    | 1 :: L' =>
      if paramR then
        match bumpR_ne Rs with Some R1 => Some (mE, (L', r1 0 :: R1)) | None => None end
      else Some (mE, (L', r1 0 :: bumpR Rs))
    | 2 :: L' =>
      if paramR then
        match bumpR_ne Rs with Some R1 => Some (mF, (L', r0 1 :: R1)) | None => None end
      else Some (mF, (L', r0 1 :: bumpR Rs))
    | S (S (S a)) :: L' =>
      if paramR then
        match bumpR_ne Rs with Some R1 => Some (mF, (a :: L', r0 0 :: R1)) | None => None end
      else Some (mF, (a :: L', r0 0 :: bumpR Rs))
    end
  | mE =>
    match Ls with
    | [] => None
    | 0 :: L' =>
      if paramR then
        match bumpR_ne Rs with Some R1 => Some (mA, (L', R1)) | None => None end
      else Some (mA, (L', bumpR Rs))
    | 1 :: L' =>
      if paramR then
        match bumpR_ne Rs with Some R1 => Some (mE, (L', r0 0 :: R1)) | None => None end
      else Some (mE, (L', r0 0 :: bumpR Rs))
    | 2 :: L' =>
      if paramR then
        match bumpR_ne Rs with
        | Some R1 =>
          match bumpR_ne R1 with
          | Some R2 => match bumpR_ne R2 with Some R3 => Some (mF, (L', R3)) | None => None end
          | None => None
          end
        | None => None
        end
      else Some (mF, (L', bumpR (bumpR (bumpR Rs))))
    | S (S (S a)) :: L' =>
      if paramR then
        match bumpR_ne Rs with
        | Some R1 => match bumpR_ne R1 with Some R2 => Some (mF, (a :: L', R2)) | None => None end
        | None => None
        end
      else Some (mF, (a :: L', bumpR (bumpR Rs)))
    end
  end.

Lemma stepParam_sound_L (s s' : RawState) (Lt : list nat)
    (h : stepParam false s = Some s') :
  evalIMode (fst s) (fst (snd s) ++ Lt) (snd (snd s)) -[ tm ]->+
  evalIMode (fst s') (fst (snd s') ++ Lt) (snd (snd s')).
Proof.
  destruct s as [md [Ls Rs]].
  destruct md; cbn [stepParam] in h.
  - destruct Rs as [| [d | d] R'].
    + destruct (bumpL_ne Ls) as [L1 |] eqn:h1; [| discriminate h].
      injection h as <-. cbn [fst snd].
      rewrite <- (bumpL_ne_append Ls L1 Lt h1). exact (rule_A_nil (Ls ++ Lt)).
    + destruct d as [| d'].
      * destruct (bumpL_ne Ls) as [L1 |] eqn:h1; [| discriminate h].
        destruct (bumpL_ne L1) as [L2 |] eqn:h2; [| discriminate h].
        injection h as <-. cbn [fst snd].
        rewrite <- (bumpL_ne_append L1 L2 Lt h2), <- (bumpL_ne_append Ls L1 Lt h1).
        exact (rule_A_r0_zero (Ls ++ Lt) R').
      * destruct (bumpL_ne Ls) as [L1 |] eqn:h1; [| discriminate h].
        injection h as <-. cbn [fst snd].
        rewrite <- (bumpL_ne_append Ls L1 Lt h1).
        exact (rule_A_r0_succ (Ls ++ Lt) d' R').
    + destruct d as [| d'].
      * destruct (bumpL_ne Ls) as [L1 |] eqn:h1; [| discriminate h].
        destruct (bumpL_ne L1) as [L2 |] eqn:h2; [| discriminate h].
        destruct (bumpL_ne L2) as [L3 |] eqn:h3; [| discriminate h].
        injection h as <-. cbn [fst snd].
        rewrite <- (bumpL_ne_append L2 L3 Lt h3), <- (bumpL_ne_append L1 L2 Lt h2),
                <- (bumpL_ne_append Ls L1 Lt h1).
        exact (rule_A_r1_zero (Ls ++ Lt) R').
      * destruct (bumpL_ne Ls) as [L1 |] eqn:h1; [| discriminate h].
        injection h as <-. cbn [fst snd].
        rewrite <- (bumpL_ne_append Ls L1 Lt h1).
        exact (rule_A_r1_succ (Ls ++ Lt) d' R').
  - destruct Rs as [| [d | d] R']; injection h as <-; cbn [fst snd app].
    + exact (rule_B_nil (Ls ++ Lt)).
    + exact (rule_B_r0 (Ls ++ Lt) d R').
    + exact (rule_B_r1 (Ls ++ Lt) d R').
  - injection h as <-. exact (rule_D (Ls ++ Lt) Rs).
  - destruct Ls as [| [| [| [| a]]] L']; try discriminate h.
    + destruct (bumpL_ne L') as [L1 |] eqn:h1; [| discriminate h].
      injection h as <-. cbn [fst snd app].
      rewrite <- (bumpL_ne_append L' L1 Lt h1). exact (rule_F_zero (L' ++ Lt) Rs).
    + injection h as <-. exact (rule_F_one (L' ++ Lt) Rs).
    + injection h as <-. exact (rule_F_two (L' ++ Lt) Rs).
    + injection h as <-. exact (rule_F_add3 a (L' ++ Lt) Rs).
  - destruct Ls as [| [| [| [| a]]] L']; try discriminate h; injection h as <-.
    + exact (rule_E_zero (L' ++ Lt) Rs).
    + exact (rule_E_one (L' ++ Lt) Rs).
    + exact (rule_E_two (L' ++ Lt) Rs).
    + exact (rule_E_add3 a (L' ++ Lt) Rs).
Qed.

Lemma stepParam_sound_LR (s s' : RawState) (Lt : list nat) (Rt : list RElem)
    (h : stepParam true s = Some s') :
  evalIMode (fst s) (fst (snd s) ++ Lt) (snd (snd s) ++ Rt) -[ tm ]->+
  evalIMode (fst s') (fst (snd s') ++ Lt) (snd (snd s') ++ Rt).
Proof.
  destruct s as [md [Ls Rs]].
  destruct md; cbn [stepParam] in h.
  - destruct Rs as [| [d | d] R']; [discriminate h | |].
    + destruct d as [| d'].
      * destruct (bumpL_ne Ls) as [L1 |] eqn:h1; [| discriminate h].
        destruct (bumpL_ne L1) as [L2 |] eqn:h2; [| discriminate h].
        injection h as <-. cbn [fst snd app].
        rewrite <- (bumpL_ne_append L1 L2 Lt h2), <- (bumpL_ne_append Ls L1 Lt h1).
        exact (rule_A_r0_zero (Ls ++ Lt) (R' ++ Rt)).
      * destruct (bumpL_ne Ls) as [L1 |] eqn:h1; [| discriminate h].
        injection h as <-. cbn [fst snd app].
        rewrite <- (bumpL_ne_append Ls L1 Lt h1).
        exact (rule_A_r0_succ (Ls ++ Lt) d' (R' ++ Rt)).
    + destruct d as [| d'].
      * destruct (bumpL_ne Ls) as [L1 |] eqn:h1; [| discriminate h].
        destruct (bumpL_ne L1) as [L2 |] eqn:h2; [| discriminate h].
        destruct (bumpL_ne L2) as [L3 |] eqn:h3; [| discriminate h].
        injection h as <-. cbn [fst snd app].
        rewrite <- (bumpL_ne_append L2 L3 Lt h3), <- (bumpL_ne_append L1 L2 Lt h2),
                <- (bumpL_ne_append Ls L1 Lt h1).
        exact (rule_A_r1_zero (Ls ++ Lt) (R' ++ Rt)).
      * destruct (bumpL_ne Ls) as [L1 |] eqn:h1; [| discriminate h].
        injection h as <-. cbn [fst snd app].
        rewrite <- (bumpL_ne_append Ls L1 Lt h1).
        exact (rule_A_r1_succ (Ls ++ Lt) d' (R' ++ Rt)).
  - destruct Rs as [| [d | d] R']; [discriminate h | |].
    + injection h as <-. exact (rule_B_r0 (Ls ++ Lt) d (R' ++ Rt)).
    + destruct (bumpR_ne R') as [R1 |] eqn:h1; [| discriminate h].
      injection h as <-. cbn [fst snd app].
      rewrite <- (bumpR_ne_append R' R1 Rt h1).
      exact (rule_B_r1 (Ls ++ Lt) d (R' ++ Rt)).
  - destruct (bumpR_ne Rs) as [R1 |] eqn:h1; [| discriminate h].
    injection h as <-. cbn [fst snd].
    rewrite <- (bumpR_ne_append Rs R1 Rt h1).
    exact (rule_D (Ls ++ Lt) (Rs ++ Rt)).
  - destruct Ls as [| [| [| [| a]]] L']; try discriminate h.
    + destruct (bumpL_ne L') as [L1 |] eqn:h1; [| discriminate h].
      destruct (bumpR_ne Rs) as [R1 |] eqn:h2; [| discriminate h].
      injection h as <-. cbn [fst snd app].
      rewrite <- (bumpL_ne_append L' L1 Lt h1), <- (bumpR_ne_append Rs R1 Rt h2).
      exact (rule_F_zero (L' ++ Lt) (Rs ++ Rt)).
    + destruct (bumpR_ne Rs) as [R1 |] eqn:h1; [| discriminate h].
      injection h as <-. cbn [fst snd app].
      rewrite <- (bumpR_ne_append Rs R1 Rt h1).
      exact (rule_F_one (L' ++ Lt) (Rs ++ Rt)).
    + destruct (bumpR_ne Rs) as [R1 |] eqn:h1; [| discriminate h].
      injection h as <-. cbn [fst snd app].
      rewrite <- (bumpR_ne_append Rs R1 Rt h1).
      exact (rule_F_two (L' ++ Lt) (Rs ++ Rt)).
    + destruct (bumpR_ne Rs) as [R1 |] eqn:h1; [| discriminate h].
      injection h as <-. cbn [fst snd app].
      rewrite <- (bumpR_ne_append Rs R1 Rt h1).
      exact (rule_F_add3 a (L' ++ Lt) (Rs ++ Rt)).
  - destruct Ls as [| [| [| [| a]]] L']; try discriminate h.
    + destruct (bumpR_ne Rs) as [R1 |] eqn:h1; [| discriminate h].
      injection h as <-. cbn [fst snd app].
      rewrite <- (bumpR_ne_append Rs R1 Rt h1).
      exact (rule_E_zero (L' ++ Lt) (Rs ++ Rt)).
    + destruct (bumpR_ne Rs) as [R1 |] eqn:h1; [| discriminate h].
      injection h as <-. cbn [fst snd app].
      rewrite <- (bumpR_ne_append Rs R1 Rt h1).
      exact (rule_E_one (L' ++ Lt) (Rs ++ Rt)).
    + destruct (bumpR_ne Rs) as [R1 |] eqn:h1; [| discriminate h].
      destruct (bumpR_ne R1) as [R2 |] eqn:h2; [| discriminate h].
      destruct (bumpR_ne R2) as [R3 |] eqn:h3; [| discriminate h].
      injection h as <-. cbn [fst snd app].
      rewrite <- (bumpR_ne_append R2 R3 Rt h3), <- (bumpR_ne_append R1 R2 Rt h2),
              <- (bumpR_ne_append Rs R1 Rt h1).
      exact (rule_E_two (L' ++ Lt) (Rs ++ Rt)).
    + destruct (bumpR_ne Rs) as [R1 |] eqn:h1; [| discriminate h].
      destruct (bumpR_ne R1) as [R2 |] eqn:h2; [| discriminate h].
      injection h as <-. cbn [fst snd app].
      rewrite <- (bumpR_ne_append R1 R2 Rt h2), <- (bumpR_ne_append Rs R1 Rt h1).
      exact (rule_E_add3 a (L' ++ Lt) (Rs ++ Rt)).
Qed.

Fixpoint runParam (paramR : bool) (n : nat) (s : RawState) : option RawState :=
  match n with
  | 0 => Some s
  | S n' =>
    match stepParam paramR s with
    | None => None
    | Some s' => runParam paramR n' s'
    end
  end.

Lemma runParam_sound_L (n : nat) :
  forall (s s' : RawState) (Lt : list nat),
    runParam false (S n) s = Some s' ->
    evalIMode (fst s) (fst (snd s) ++ Lt) (snd (snd s)) -[ tm ]->+
    evalIMode (fst s') (fst (snd s') ++ Lt) (snd (snd s')).
Proof.
  induction n as [| n ih]; intros s s' Lt h.
  - cbn [runParam] in h.
    destruct (stepParam false s) as [s1 |] eqn:hs; [| discriminate h].
    injection h as ->. exact (stepParam_sound_L s s' Lt hs).
  - remember (S n) as sn eqn:hsn.
    cbn [runParam] in h. subst sn.
    destruct (stepParam false s) as [s1 |] eqn:hs; [| discriminate h].
    exact (ptrans (stepParam_sound_L s s1 Lt hs) (ih s1 s' Lt h)).
Qed.

Lemma runParam_sound_LR (n : nat) :
  forall (s s' : RawState) (Lt : list nat) (Rt : list RElem),
    runParam true (S n) s = Some s' ->
    evalIMode (fst s) (fst (snd s) ++ Lt) (snd (snd s) ++ Rt) -[ tm ]->+
    evalIMode (fst s') (fst (snd s') ++ Lt) (snd (snd s') ++ Rt).
Proof.
  induction n as [| n ih]; intros s s' Lt Rt h.
  - cbn [runParam] in h.
    destruct (stepParam true s) as [s1 |] eqn:hs; [| discriminate h].
    injection h as ->. exact (stepParam_sound_LR s s' Lt Rt hs).
  - remember (S n) as sn eqn:hsn.
    cbn [runParam] in h. subst sn.
    destruct (stepParam true s) as [s1 |] eqn:hs; [| discriminate h].
    exact (ptrans (stepParam_sound_LR s s1 Lt Rt hs) (ih s1 s' Lt Rt h)).
Qed.

(* ========================================================================== *)
(* Section 6: Crystal Definitions & Verified Crossing Lemmas                  *)
(* ========================================================================== *)

Definition P23 : list nat :=
  [4; 1; 1; 2; 2; 9; 1; 3; 3; 4; 3; 2; 1; 1; 2; 2; 9; 1; 3; 3; 4; 3; 2].

Definition C10 : list nat :=
  [1; 1; 2; 2; 6; 6; 4; 4; 3; 2].

Definition C10Rot : list nat :=
  [6; 6; 4; 4; 3; 2; 1; 1; 2; 2].

Definition C10RotTail : list nat :=
  [6; 4; 4; 3; 2; 1; 1; 2; 2].

Definition LD11 : list nat :=
  [1; 1; 4; 2; 1; 1; 7; 4; 4; 3; 2].

Definition RCMid : list RElem :=
  [r0 2; r0 1; r1 8; r0 1; r0 3; r1 1; r1 4; r0 3; r0 1; r0 4].

Definition RRet : list RElem :=
  [r0 2; r0 1; r0 12; r0 1; r0 6; r0 3; r1 1; r1 4; r0 3; r0 1; r0 4].

Definition RRetTail : list RElem :=
  [r0 1; r0 12; r0 1; r0 6; r0 3; r1 1; r1 4; r0 3; r0 1; r0 4].

Definition RRetMidTail : list RElem := RRetTail ++ RCMid.

Definition RLdE : list RElem :=
  [r1 0; r0 1; r0 2; r0 1; r1 8; r0 1; r0 3; r1 1; r1 4; r0 3; r0 1; r0 4].

Definition RLdETailRC : list RElem :=
  [r0 1; r0 2; r0 1; r1 8; r0 1; r0 3; r1 1; r1 4; r0 3; r0 1; r0 4;
   r0 2; r0 1; r1 8; r0 1; r0 3; r1 1; r1 4; r0 3; r0 1; r0 4].

Definition RP23Tail : list RElem :=
  [r0 2; r0 1; r0 8; r1 1; r0 3; r0 1; r1 7; r0 3; r0 1; r0 4;
   r0 2; r0 1; r0 8; r1 1; r0 3; r0 1; r1 7; r0 3; r0 1; r0 7].

Fixpoint repC10 (k : nat) : list nat :=
  match k with
  | 0 => []
  | S k' => C10 ++ repC10 k'
  end.

Fixpoint repC10Rot (k : nat) : list nat :=
  match k with
  | 0 => []
  | S k' => C10Rot ++ repC10Rot k'
  end.

Fixpoint repRC (k : nat) : list RElem :=
  match k with
  | 0 => []
  | S k' => RCMid ++ repRC k'
  end.

Lemma repC10_add (a b : nat) : repC10 (a + b) = repC10 a ++ repC10 b.
Proof.
  induction a as [| a ih].
  - reflexivity.
  - cbn [Nat.add repC10]. rewrite ih, app_assoc. reflexivity.
Qed.

Lemma repRC_add (a b : nat) : repRC (a + b) = repRC a ++ repRC b.
Proof.
  induction a as [| a ih].
  - reflexivity.
  - cbn [Nat.add repRC]. rewrite ih, app_assoc. reflexivity.
Qed.

Lemma repRC_snoc (k : nat) (Rt : list RElem) :
  repRC k ++ RCMid ++ Rt = repRC (S k) ++ Rt.
Proof.
  induction k as [| k ih].
  - reflexivity.
  - change ((RCMid ++ repRC k) ++ RCMid ++ Rt = RCMid ++ repRC (S k) ++ Rt).
    rewrite <- app_assoc. rewrite ih. reflexivity.
Qed.

Lemma repC10Rot_snoc (k : nat) (Lt : list nat) :
  repC10Rot k ++ C10Rot ++ Lt = repC10Rot (S k) ++ Lt.
Proof.
  induction k as [| k ih].
  - reflexivity.
  - change ((C10Rot ++ repC10Rot k) ++ C10Rot ++ Lt = C10Rot ++ repC10Rot (S k) ++ Lt).
    rewrite <- app_assoc. rewrite ih. reflexivity.
Qed.

Lemma rot_shift (k : nat) :
  [1; 1; 2; 2] ++ repC10Rot k ++ [6] = repC10 k ++ [1; 1; 2; 2; 6].
Proof.
  induction k as [| k ih].
  - reflexivity.
  - change (1 :: 1 :: 2 :: 2 :: C10Rot ++ repC10Rot k ++ [6] =
            C10 ++ repC10 k ++ [1; 1; 2; 2; 6]).
    change (1 :: 1 :: 2 :: 2 :: C10Rot ++ repC10Rot k ++ [6])
      with (C10 ++ ([1; 1; 2; 2] ++ repC10Rot k ++ [6])).
    rewrite ih. reflexivity.
Qed.

Lemma P23_entry_cert :
  runParam false 125 (mB, (P23 ++ C10, [])) = Some (mD, (LD11, r0 2 :: RP23Tail)).
Proof. vm_compute. reflexivity. Qed.

Lemma P23_entry (Lt : list nat) :
  cfgB (P23 ++ C10 ++ Lt) [] -[ tm ]->+ cfgD (LD11 ++ Lt) (r0 2 :: RP23Tail).
Proof.
  pose proof (runParam_sound_L 124 (mB, (P23 ++ C10, [])) (mD, (LD11, r0 2 :: RP23Tail)) Lt P23_entry_cert) as h.
  cbn [evalIMode fst snd] in h. rewrite <- app_assoc in h. exact h.
Qed.

Lemma D_C10_step_cert :
  runParam true 41 (mD, (LD11 ++ C10, [r0 2])) = Some (mD, (LD11, r0 2 :: RCMid)).
Proof. vm_compute. reflexivity. Qed.

Lemma D_C10_step (Lt : list nat) (Rt : list RElem) :
  cfgD (LD11 ++ C10 ++ Lt) (r0 2 :: Rt) -[ tm ]->+ cfgD (LD11 ++ Lt) (r0 2 :: RCMid ++ Rt).
Proof.
  pose proof (runParam_sound_LR 40 (mD, (LD11 ++ C10, [r0 2])) (mD, (LD11, r0 2 :: RCMid)) Lt Rt D_C10_step_cert) as h.
  cbn [evalIMode fst snd app] in h. rewrite <- app_assoc in h. exact h.
Qed.

Lemma D_C10_pow (k : nat) :
  forall (Lt : list nat) (Rt : list RElem),
    cfgD (LD11 ++ repC10 k ++ Lt) (r0 2 :: Rt) -[ tm ]->*
    cfgD (LD11 ++ Lt) (r0 2 :: repRC k ++ Rt).
Proof.
  induction k as [| k ih]; intros Lt Rt.
  - cbn [repC10 repRC app]. apply evstep_refl.
  - change (repC10 (S k) ++ Lt) with (C10 ++ (repC10 k ++ Lt)).
    pose proof (D_C10_step (repC10 k ++ Lt) Rt) as hs.
    pose proof (ih Lt (RCMid ++ Rt)) as hr.
    rewrite repRC_snoc in hr.
    exact (p_to_s (ps_trans hs hr)).
Qed.

Lemma LD_entry_cert :
  runParam true 28 (mD, (LD11, [r0 2])) = Some (mE, ([], RLdE)).
Proof. vm_compute. reflexivity. Qed.

Lemma LD_entry (Lt : list nat) (Rt : list RElem) :
  cfgD (LD11 ++ Lt) (r0 2 :: Rt) -[ tm ]->+ cfgE Lt (RLdE ++ Rt).
Proof.
  pose proof (runParam_sound_LR 27 (mD, (LD11, [r0 2])) (mE, ([], RLdE)) Lt Rt LD_entry_cert) as h.
  cbn [evalIMode fst snd app] in h. exact h.
Qed.

Lemma B_RC_step_cert :
  runParam true 121 (mB, ([6], RRet ++ RCMid)) = Some (mB, (C10Rot ++ [6], RRet)).
Proof. vm_compute. reflexivity. Qed.

Lemma B_RC_step (Lt : list nat) (Rt : list RElem) :
  cfgB (6 :: Lt) (RRet ++ RCMid ++ Rt) -[ tm ]->+ cfgB (C10Rot ++ 6 :: Lt) (RRet ++ Rt).
Proof.
  pose proof (runParam_sound_LR 120 (mB, ([6], RRet ++ RCMid)) (mB, (C10Rot ++ [6], RRet)) Lt Rt B_RC_step_cert) as h.
  cbn [evalIMode fst snd] in h.
  repeat rewrite <- app_assoc in h. cbn [app] in h.
  exact h.
Qed.

Lemma B_RC_pow (k : nat) :
  forall (Lt : list nat) (Rt : list RElem),
    cfgB (6 :: Lt) (RRet ++ repRC k ++ Rt) -[ tm ]->*
    cfgB (repC10Rot k ++ 6 :: Lt) (RRet ++ Rt).
Proof.
  induction k as [| k ih]; intros Lt Rt.
  - cbn [repRC repC10Rot app]. apply evstep_refl.
  - change (repRC (S k) ++ Rt) with (RCMid ++ (repRC k ++ Rt)).
    pose proof (B_RC_step Lt (repRC k ++ Rt)) as hs.
    change (C10Rot ++ 6 :: Lt) with (6 :: (C10RotTail ++ 6 :: Lt)) in hs.
    pose proof (ih (C10RotTail ++ 6 :: Lt) Rt) as hr.
    change (6 :: C10RotTail ++ 6 :: Lt) with (C10Rot ++ 6 :: Lt) in hr.
    rewrite repC10Rot_snoc in hr.
    exact (p_to_s (ps_trans hs hr)).
Qed.

Lemma P23_exit_cert :
  runParam false 384 (mB, ([6], RRet ++ RP23Tail)) =
  Some (mB, (P23 ++ C10 ++ [1; 1; 2; 2; 6], [])).
Proof. vm_compute. reflexivity. Qed.

Lemma P23_exit (Lt : list nat) :
  cfgB (6 :: Lt) (RRet ++ RP23Tail) -[ tm ]->+
  cfgB (P23 ++ C10 ++ [1; 1; 2; 2; 6] ++ Lt) [].
Proof.
  pose proof (runParam_sound_L 383 (mB, ([6], RRet ++ RP23Tail))
    (mB, (P23 ++ C10 ++ [1; 1; 2; 2; 6], [])) Lt P23_exit_cert) as h.
  cbn [evalIMode fst snd] in h.
  repeat rewrite <- app_assoc in h. exact h.
Qed.

Definition RP0Mid : list RElem :=
  [r0 0; r1 3; r0 1; r0 1; r0 3; r1 1; r1 4; r0 1;
   r0 2; r0 1; r0 12; r0 1; r0 6; r0 3; r1 1; r1 4; r0 3; r0 1; r0 4;
   r0 2; r0 1; r1 8; r0 1; r0 3; r1 1; r1 4; r0 3; r0 1; r0 4].

Lemma P0_partA_cert :
  runParam true 111 (mE, ([1; 1; 2; 2; 6; 6; 3; 4], RLdE ++ RCMid)) =
  Some (mF, ([0], RP0Mid)).
Proof. vm_compute. reflexivity. Qed.

Lemma P0_partB_cert :
  runParam true 27 (mB, ([], bumpR RP0Mid)) =
  Some (mB, ([6; 6; 4; 6; 2], RRet ++ RCMid)).
Proof. vm_compute. reflexivity. Qed.

Lemma P0_inner (a : nat) (Lt : list nat) (Rt : list RElem) :
  cfgE ([1; 1; 2; 2; 6; 6; 3; 4] ++ a :: Lt) (RLdE ++ RCMid ++ Rt) -[ tm ]->+
  cfgB (6 :: [6; 4; 6; 2] ++ S a :: Lt) (RRet ++ RCMid ++ Rt).
Proof.
  pose proof (runParam_sound_LR 110 (mE, ([1; 1; 2; 2; 6; 6; 3; 4], RLdE ++ RCMid))
    (mF, ([0], RP0Mid)) (a :: Lt) Rt P0_partA_cert) as hA.
  cbn [evalIMode fst snd] in hA. rewrite <- app_assoc in hA.
  pose proof (rule_F_zero (a :: Lt) (RP0Mid ++ Rt)) as hMid.
  change (bumpR (RP0Mid ++ Rt)) with (bumpR RP0Mid ++ Rt) in hMid.
  cbn [bumpL] in hMid.
  pose proof (runParam_sound_LR 26 (mB, ([], bumpR RP0Mid))
    (mB, ([6; 6; 4; 6; 2], RRet ++ RCMid)) (S a :: Lt) Rt P0_partB_cert) as hB.
  cbn [evalIMode fst snd] in hB.
  change ([6; 6; 4; 6; 2] ++ S a :: Lt) with (6 :: [6; 4; 6; 2] ++ S a :: Lt) in hB.
  rewrite <- app_assoc in hB.
  exact (ptrans hA (ptrans hMid hB)).
Qed.

(* ========================================================================== *)
(* Section 7: Binary-N Triple-Crystal Round Stepper                           *)
(* ========================================================================== *)

Lemma N_leb_to_nat (a b : N) (h : (a <=? b)%N = true) :
  N.to_nat a <= N.to_nat b.
Proof.
  apply N.leb_le in h. lia.
Qed.

Record DefState : Type := mkDef {
  ds_k : N;
  ds_m : N;
  ds_def : list nat
}.

Definition denoteShift (ke me : nat) (s : DefState) : Q * tape :=
  cfgB (P23 ++ repC10 (N.to_nat (ds_k s) + ke) ++ ds_def s ++
        ones (N.to_nat (ds_m s) + me) ++ [0]) [].

Inductive RoundRes : Type :=
  | rrOk (k m : N) (def_ : list nat)
  | rrFail.

Definition mkR (rb : bool) (rd : nat) : RElem :=
  if rb then r1 rd else r0 rd.

Lemma bumpR_mkR (rb : bool) (rd : nat) (Rs : list RElem) :
  bumpR (mkR rb rd :: Rs) = mkR rb (S rd) :: Rs.
Proof.
  destruct rb; reflexivity.
Qed.

Ltac inv_match h :=
  repeat lazymatch type of h with
  | (match ?x with _ => _ end) = _ =>
    destruct x; try discriminate h
  end.

Definition tryP0 (k m : N) (Ls : list nat) : RoundRes :=
  match Ls with
  | 1 :: 1 :: 2 :: 2 :: 6 :: 6 :: 3 :: 4 :: a :: rest =>
    rrOk k m (1 :: 1 :: 2 :: 2 :: 6 :: 6 :: 4 :: 6 :: 2 :: S a :: rest)
  | _ => rrFail
  end.

Lemma tryP0_sound (k m kf mf : N) (Ls Lf : list nat)
    (h : tryP0 k m Ls = rrOk kf mf Lf) :
  exists a rest,
    Ls = [1; 1; 2; 2; 6; 6; 3; 4] ++ a :: rest /\
    kf = k /\ mf = m /\
    Lf = 1 :: 1 :: 2 :: 2 :: 6 :: 6 :: 4 :: 6 :: 2 :: S a :: rest.
Proof.
  unfold tryP0 in h. inv_match h.
  injection h as <- <- <-.
  eexists _, _. repeat split; reflexivity.
Qed.

Definition eqRElem (x y : RElem) : bool :=
  match x, y with
  | r0 a, r0 b => Nat.eqb a b
  | r1 a, r1 b => Nat.eqb a b
  | _, _ => false
  end.

Fixpoint eqRList (xs ys : list RElem) : bool :=
  match xs, ys with
  | [], [] => true
  | x :: xt, y :: yt => andb (eqRElem x y) (eqRList xt yt)
  | _, _ => false
  end.

Lemma eqRList_spec (xs : list RElem) :
  forall (ys : list RElem), eqRList xs ys = true -> xs = ys.
Proof.
  induction xs as [| [a | a] xt ih]; intros [| [b | b] yt] h; try discriminate h;
    try reflexivity; cbn [eqRList eqRElem] in h;
    apply Bool.andb_true_iff in h; destruct h as [h1 h2];
    apply Nat.eqb_eq in h1; subst b; f_equal; exact (ih yt h2).
Qed.

Definition matchRRet (Rs : list RElem) : nat :=
  match Rs with
  | r0 1 :: r0 (S (S _)) :: _ =>
    if eqRList Rs RRetTail then 1
    else if eqRList Rs RRetMidTail then 2
    else 0
  | _ => 0
  end.

Lemma matchRRet_1 (Rs : list RElem) (h : matchRRet Rs = 1) :
  Rs = RRetTail.
Proof.
  unfold matchRRet in h.
  destruct Rs as [| [[| [| d0]] | d0] [| [[| [| d1]] | d1] R2]]; try discriminate h.
  destruct (eqRList _ RRetTail) eqn:he1; [exact (eqRList_spec _ RRetTail he1) |].
  destruct (eqRList _ RRetMidTail); discriminate h.
Qed.

Lemma matchRRet_2 (Rs : list RElem) (h : matchRRet Rs = 2) :
  Rs = RRetMidTail.
Proof.
  unfold matchRRet in h.
  destruct Rs as [| [[| [| d0]] | d0] [| [[| [| d1]] | d1] R2]]; try discriminate h.
  destruct (eqRList _ RRetTail) eqn:he1; [discriminate h |].
  destruct (eqRList _ RRetMidTail) eqn:he2; [exact (eqRList_spec _ RRetMidTail he2) | discriminate h].
Qed.

Inductive F3Res : Type :=
  | f3Rem0 (rb : bool) (rd : nat) (Rs : list RElem)
  | f3Rem1 (rb : bool) (rd : nat) (Rs : list RElem)
  | f3Rem2 (rb : bool) (rd : nat) (Rs : list RElem).

Fixpoint drainF3 (a : nat) (rb : bool) (rd : nat) (Rs : list RElem) : F3Res :=
  match a with
  | 0 => f3Rem0 rb rd Rs
  | 1 => f3Rem1 rb rd Rs
  | 2 => f3Rem2 rb rd Rs
  | S (S (S a')) =>
    drainF3 a' false 0 ((if rb then r1 (S rd) else r0 (S rd)) :: Rs)
  end.

Definition evalF3Res (Ls : list nat) (Rt : list RElem) (fr : F3Res) : Q * tape :=
  match fr with
  | f3Rem0 rb rd Rs => cfgF (0 :: Ls) (mkR rb rd :: Rs ++ Rt)
  | f3Rem1 rb rd Rs => cfgF (1 :: Ls) (mkR rb rd :: Rs ++ Rt)
  | f3Rem2 rb rd Rs => cfgF (2 :: Ls) (mkR rb rd :: Rs ++ Rt)
  end.

Lemma drainF3_sound (a : nat) :
  forall (Ls : list nat) (rb : bool) (rd : nat) (Rs Rt : list RElem),
    cfgF (a :: Ls) (mkR rb rd :: Rs ++ Rt) -[ tm ]->*
    evalF3Res Ls Rt (drainF3 a rb rd Rs).
Proof.
  induction a as [a ih] using strong_induction.
  intros Ls rb rd Rs Rt.
  destruct a as [| [| [| a']]].
  - cbn [drainF3 evalF3Res]. apply evstep_refl.
  - cbn [drainF3 evalF3Res]. apply evstep_refl.
  - cbn [drainF3 evalF3Res]. apply evstep_refl.
  - cbn [drainF3].
    pose proof (rule_F_add3 a' Ls (mkR rb rd :: Rs ++ Rt)) as h1.
    change (mkR rb rd :: Rs ++ Rt) with ((mkR rb rd :: Rs) ++ Rt) in h1.
    cbn [app] in h1. rewrite bumpR_mkR in h1.
    assert (hlt : a' < S (S (S a'))) by lia.
    pose proof (ih a' hlt Ls false 0 (mkR rb (S rd) :: Rs) Rt) as h2.
    cbn [mkR app] in h1, h2 |- *.
    exact (s_trans (p_to_s h1) h2).
Qed.

Inductive BRes : Type :=
  | brToB (Ls : list nat) (m : N) (Rs : list RElem) (wt : bool)
  | brFail.

Definition bumpToB (Ls : list nat) (m : N) (rb : bool) (rd : nat) (Rs : list RElem) (wt : bool) : BRes :=
  let nr := (if rb then r1 (S rd) else r0 (S rd)) :: Rs in
  match Ls with
  | [] =>
    if (3 <=? m)%N then brToB [2] (m - 1)%N nr true
    else brFail
  | a :: Ls' => brToB (S a :: Ls') m nr wt
  end.

Lemma bumpToB_sound (me : nat) (Rt : list RElem) (Ls : list nat) (m : N)
    (rb : bool) (rd : nat) (Rs : list RElem) (wt : bool)
    (hm : 2 <= N.to_nat m)
    (Lb : list nat) (mb : N) (Rb : list RElem) (wtb : bool)
    (h : bumpToB Ls m rb rd Rs wt = brToB Lb mb Rb wtb) :
  cfgF (0 :: (Ls ++ ones (N.to_nat m + me) ++ [0])) (mkR rb rd :: Rs ++ Rt) -[ tm ]->*
    cfgB (Lb ++ ones (N.to_nat mb + me) ++ [0]) (Rb ++ Rt) /\
  2 <= N.to_nat mb.
Proof.
  pose proof (rule_F_zero (Ls ++ ones (N.to_nat m + me) ++ [0]) (mkR rb rd :: Rs ++ Rt)) as hf0.
  cbn [app] in hf0. rewrite bumpR_mkR in hf0.
  destruct Ls as [| a Ls']; cbn [bumpToB] in h.
  - destruct ((3 <=? m)%N) eqn:hle; [| discriminate h].
    injection h as <- <- <- <-.
    pose proof (N_leb_to_nat 3%N m hle) as hm3.
    assert (hsub : N.to_nat (m - 1)%N = N.to_nat m - 1).
    { apply N2Nat.inj_sub. }
    assert (hm_eq : N.to_nat m + me = S (N.to_nat (m - 1)%N + me)) by lia.
    split; [| lia].
    cbn [app] in hf0 |- *. rewrite hm_eq in hf0 |- *. cbn [ones bumpL app] in hf0 |- *.
    unfold mkR in hf0 |- *. exact (p_to_s hf0).
  - injection h as <- <- <- <-.
    split; [| exact hm].
    cbn [bumpL app] in hf0 |- *. unfold mkR in hf0. exact (p_to_s hf0).
Qed.

Fixpoint runLeft (Ls : list nat) (isF : bool) (m : N) (rb : bool) (rd : nat)
    (Rs : list RElem) (wt : bool) : BRes :=
  match Ls with
  | [] =>
    if isF then brToB [] m ((if rb then r1 (S (S (S (S rd)))) else r0 (S (S (S (S rd))))) :: Rs) true
    else brToB [] m ((if rb then r1 (S rd) else r0 (S rd)) :: Rs) true
  | a :: Ls' =>
    if isF then
      match a with
      | 0 => bumpToB Ls' m rb rd Rs wt
      | 1 => runLeft Ls' false m true 0 ((if rb then r1 (S rd) else r0 (S rd)) :: Rs) wt
      | 2 => runLeft Ls' true m false 1 ((if rb then r1 (S rd) else r0 (S rd)) :: Rs) wt
      | S (S (S a')) =>
        match drainF3 a' false 0 ((if rb then r1 (S rd) else r0 (S rd)) :: Rs) with
        | f3Rem0 rb1 rd1 R1 => bumpToB Ls' m rb1 rd1 R1 wt
        | f3Rem1 rb1 rd1 R1 => runLeft Ls' false m true 0 ((if rb1 then r1 (S rd1) else r0 (S rd1)) :: R1) wt
        | f3Rem2 rb1 rd1 R1 => runLeft Ls' true m false 1 ((if rb1 then r1 (S rd1) else r0 (S rd1)) :: R1) wt
        end
      end
    else
      match a with
      | 0 => brFail
      | 1 => runLeft Ls' false m false 0 ((if rb then r1 (S rd) else r0 (S rd)) :: Rs) wt
      | 2 => runLeft Ls' true m rb (S (S (S rd))) Rs wt
      | S (S (S a')) =>
        match drainF3 a' rb (S (S rd)) Rs with
        | f3Rem0 rb1 rd1 R1 => bumpToB Ls' m rb1 rd1 R1 wt
        | f3Rem1 rb1 rd1 R1 => runLeft Ls' false m true 0 ((if rb1 then r1 (S rd1) else r0 (S rd1)) :: R1) wt
        | f3Rem2 rb1 rd1 R1 => runLeft Ls' true m false 1 ((if rb1 then r1 (S rd1) else r0 (S rd1)) :: R1) wt
        end
      end
  end.

Lemma runLeft_sound (me : nat) (Rt : list RElem) (Ls : list nat) :
  forall (isF : bool) (m : N) (rb : bool) (rd : nat) (Rs : list RElem) (wt : bool)
         (Lb : list nat) (mb : N) (Rb : list RElem) (wtb : bool),
    2 <= N.to_nat m ->
    runLeft Ls isF m rb rd Rs wt = brToB Lb mb Rb wtb ->
    (if isF then cfgF else cfgE) (Ls ++ ones (N.to_nat m + me) ++ [0]) (mkR rb rd :: Rs ++ Rt) -[ tm ]->*
      cfgB (Lb ++ ones (N.to_nat mb + me) ++ [0]) (Rb ++ Rt) /\
    2 <= N.to_nat mb.
Proof.
  induction Ls as [| a Ls' ih]; intros isF m rb rd Rs wt Lb mb Rb wtb hm h.
  - destruct isF; cbn [runLeft] in h; injection h as <- <- <- <-.
    + split; [| exact hm].
      assert (hm2 : N.to_nat m + me = S (S (N.to_nat m + me - 2))) by lia.
      cbn [app]. rewrite hm2.
      pose proof (F_ones_zero (N.to_nat m + me - 2) (mkR rb rd :: Rs ++ Rt)) as hf.
      cbn [app] in hf. rewrite !bumpR_mkR in hf. unfold mkR in hf. exact (p_to_s hf).
    + split; [| exact hm].
      assert (hm1 : N.to_nat m + me = S (N.to_nat m + me - 1)) by lia.
      cbn [app]. rewrite hm1.
      pose proof (E_ones_zero (N.to_nat m + me - 1) (mkR rb rd :: Rs ++ Rt)) as he.
      cbn [app] in he. rewrite bumpR_mkR in he. unfold mkR in he. exact (p_to_s he).
  - assert (hF_drain : forall (a0 : nat) (rb0 : bool) (rd0 : nat) (R0 : list RElem),
      (match drainF3 a0 rb0 rd0 R0 with
       | f3Rem0 rb1 rd1 R1 => bumpToB Ls' m rb1 rd1 R1 wt
       | f3Rem1 rb1 rd1 R1 => runLeft Ls' false m true 0 (mkR rb1 (S rd1) :: R1) wt
       | f3Rem2 rb1 rd1 R1 => runLeft Ls' true m false 1 (mkR rb1 (S rd1) :: R1) wt
       end) = brToB Lb mb Rb wtb ->
      cfgF (a0 :: (Ls' ++ ones (N.to_nat m + me) ++ [0])) (mkR rb0 rd0 :: R0 ++ Rt) -[ tm ]->*
        cfgB (Lb ++ ones (N.to_nat mb + me) ++ [0]) (Rb ++ Rt) /\
      2 <= N.to_nat mb).
    { intros a0 rb0 rd0 R0 hd_eq.
       pose proof (drainF3_sound a0 (Ls' ++ ones (N.to_nat m + me) ++ [0]) rb0 rd0 R0 Rt) as hd.
       destruct (drainF3 a0 rb0 rd0 R0) as [rb1 rd1 R1 | rb1 rd1 R1 | rb1 rd1 R1];
         cbn [evalF3Res] in hd.
       - destruct (bumpToB_sound me Rt Ls' m rb1 rd1 R1 wt hm Lb mb Rb wtb hd_eq) as [hs hm'].
         exact (conj (s_trans hd hs) hm').
       - pose proof (rule_F_one (Ls' ++ ones (N.to_nat m + me) ++ [0]) (mkR rb1 rd1 :: R1 ++ Rt)) as hf1.
         cbn [app] in hf1. rewrite bumpR_mkR in hf1.
         destruct (ih false m true 0 (mkR rb1 (S rd1) :: R1) wt Lb mb Rb wtb hm hd_eq) as [hs hm'].
         cbn [mkR app] in hf1, hs.
         exact (conj (s_trans hd (s_trans (p_to_s hf1) hs)) hm').
       - pose proof (rule_F_two (Ls' ++ ones (N.to_nat m + me) ++ [0]) (mkR rb1 rd1 :: R1 ++ Rt)) as hf2.
         cbn [app] in hf2. rewrite bumpR_mkR in hf2.
         destruct (ih true m false 1 (mkR rb1 (S rd1) :: R1) wt Lb mb Rb wtb hm hd_eq) as [hs hm'].
         cbn [mkR app] in hf2, hs.
         exact (conj (s_trans hd (s_trans (p_to_s hf2) hs)) hm'). }
    destruct isF; cbn [runLeft] in h; fold mkR in h.
    + destruct a as [| [| [| a']]].
      * exact (bumpToB_sound me Rt Ls' m rb rd Rs wt hm Lb mb Rb wtb h).
      * pose proof (rule_F_one (Ls' ++ ones (N.to_nat m + me) ++ [0]) (mkR rb rd :: Rs ++ Rt)) as hf1.
        cbn [app] in hf1. rewrite bumpR_mkR in hf1.
        destruct (ih false m true 0 (mkR rb (S rd) :: Rs) wt Lb mb Rb wtb hm h) as [hs hm'].
        cbn [mkR app] in hf1, hs |- *.
        exact (conj (s_trans (p_to_s hf1) hs) hm').
      * pose proof (rule_F_two (Ls' ++ ones (N.to_nat m + me) ++ [0]) (mkR rb rd :: Rs ++ Rt)) as hf2.
        cbn [app] in hf2. rewrite bumpR_mkR in hf2.
        destruct (ih true m false 1 (mkR rb (S rd) :: Rs) wt Lb mb Rb wtb hm h) as [hs hm'].
        cbn [mkR app] in hf2, hs |- *.
        exact (conj (s_trans (p_to_s hf2) hs) hm').
      * pose proof (rule_F_add3 a' (Ls' ++ ones (N.to_nat m + me) ++ [0]) (mkR rb rd :: Rs ++ Rt)) as hf3.
        cbn [app] in hf3. rewrite bumpR_mkR in hf3.
        destruct (hF_drain a' false 0 (mkR rb (S rd) :: Rs) h) as [hs hm'].
        cbn [mkR app] in hf3, hs |- *.
        exact (conj (s_trans (p_to_s hf3) hs) hm').
    + destruct a as [| [| [| a']]]; [discriminate h | | |].
      * pose proof (rule_E_one (Ls' ++ ones (N.to_nat m + me) ++ [0]) (mkR rb rd :: Rs ++ Rt)) as he1.
        cbn [app] in he1. rewrite bumpR_mkR in he1.
        destruct (ih false m false 0 (mkR rb (S rd) :: Rs) wt Lb mb Rb wtb hm h) as [hs hm'].
        cbn [mkR app] in he1, hs |- *.
        exact (conj (s_trans (p_to_s he1) hs) hm').
      * pose proof (rule_E_two (Ls' ++ ones (N.to_nat m + me) ++ [0]) (mkR rb rd :: Rs ++ Rt)) as he2.
        cbn [app] in he2. rewrite !bumpR_mkR in he2.
        destruct (ih true m rb (S (S (S rd))) Rs wt Lb mb Rb wtb hm h) as [hs hm'].
        cbn [app] in hs |- *.
        exact (conj (s_trans (p_to_s he2) hs) hm').
      * pose proof (rule_E_add3 a' (Ls' ++ ones (N.to_nat m + me) ++ [0]) (mkR rb rd :: Rs ++ Rt)) as he3.
        cbn [app] in he3. rewrite !bumpR_mkR in he3.
        destruct (hF_drain a' rb (S (S rd)) Rs h) as [hs hm'].
        cbn [app] in hs |- *.
        exact (conj (s_trans (p_to_s he3) hs) hm').
Qed.

Inductive SweepRes : Type :=
  | swCont (Ls : list nat) (m : N) (rb : bool) (rd : nat) (Rs : list RElem) (wt : bool)
  | swDone (Ls : list nat) (m : N) (rcUsed : bool) (wt : bool)
  | swFail.

Fixpoint runB (Rs : list RElem) (Ls : list nat) (m : N) (wt : bool) : SweepRes :=
  match Rs with
  | [] => swFail
  | r0 d :: R' =>
    match d, Ls with
    | 2, 6 :: L' =>
      match matchRRet R' with
      | 1 => swDone L' m true wt
      | 2 => swDone L' m false wt
      | _ => runB R' (2 :: Ls) m wt
      end
    | _, _ => runB R' (d :: Ls) m wt
    end
  | r1 d :: R' =>
    match R' with
    | [] => swFail
    | r0 d2 :: R'' => swCont (d :: Ls) m false (S (S d2)) R'' wt
    | r1 d2 :: R'' => swCont (d :: Ls) m true (S (S d2)) R'' wt
    end
  end.

Definition SweepDenote (me : nat) (Rt : list RElem) (sr : SweepRes) : option (Q * tape) :=
  match sr with
  | swCont Ls m rb rd Rs _ =>
    Some (cfgE (Ls ++ ones (N.to_nat m + me) ++ [0]) (mkR rb rd :: Rs ++ Rt))
  | swDone Ls m rcUsed _ =>
    Some (cfgB (6 :: Ls ++ ones (N.to_nat m + me) ++ [0])
            ((if rcUsed then RRet else RRet ++ RCMid) ++ Rt))
  | swFail => None
  end.

Definition SweepValid (sr : SweepRes) : Prop :=
  match sr with
  | swCont _ m _ _ _ _ => 2 <= N.to_nat m
  | swDone _ m _ _ => 2 <= N.to_nat m
  | swFail => True
  end.

Lemma runB_sound (me : nat) (Rt : list RElem) (Rs : list RElem) :
  forall (Ls : list nat) (m : N) (wt : bool) (c2 : Q * tape),
    2 <= N.to_nat m ->
    SweepDenote me Rt (runB Rs Ls m wt) = Some c2 ->
    cfgB (Ls ++ ones (N.to_nat m + me) ++ [0]) (Rs ++ Rt) -[ tm ]->* c2 /\
    SweepValid (runB Rs Ls m wt).
Proof.
  induction Rs as [| [d | d] R' ih]; intros Ls m wt c2 hm h2.
  - discriminate h2.
  - assert (hr0 : forall (L0 : list nat),
      SweepDenote me Rt (runB R' (d :: L0) m wt) = Some c2 ->
      cfgB (L0 ++ ones (N.to_nat m + me) ++ [0]) ((r0 d :: R') ++ Rt) -[ tm ]->* c2 /\
      SweepValid (runB R' (d :: L0) m wt)).
    { intros L0 hsub.
       pose proof (rule_B_r0 (L0 ++ ones (N.to_nat m + me) ++ [0]) d (R' ++ Rt)) as hstep.
       destruct (ih (d :: L0) m wt c2 hm hsub) as [hrest hv].
       exact (conj (s_trans (p_to_s hstep) hrest) hv). }
    cbn [runB] in h2 |- *.
    destruct d as [| [| [| d' ] ] ]; try (exact (hr0 Ls h2)).
    destruct Ls as [| [| [| [| [| [| [| [| a' ] ] ] ] ] ] ] L']; try (exact (hr0 _ h2)).
    destruct (matchRRet R') as [| [| [| mr]]] eqn:hmr.
    + exact (hr0 (6 :: L') h2).
    + cbn [SweepDenote] in h2. injection h2 as <-.
      rewrite (matchRRet_1 R' hmr).
      split; [apply evstep_refl | exact hm].
    + cbn [SweepDenote] in h2. injection h2 as <-.
      rewrite (matchRRet_2 R' hmr).
      split; [apply evstep_refl | exact hm].
    + exact (hr0 (6 :: L') h2).
  - destruct R' as [| [d2 | d2] R'']; cbn [runB SweepDenote] in h2; [discriminate h2 | |].
    + injection h2 as <-.
      pose proof (rule_B_r1 (Ls ++ ones (N.to_nat m + me) ++ [0]) d (r0 d2 :: R'' ++ Rt)) as h1.
      pose proof (rule_D (d :: Ls ++ ones (N.to_nat m + me) ++ [0]) (bumpR (r0 d2 :: R'' ++ Rt))) as hd.
      cbn [bumpR mkR app] in h1, hd |- *.
      exact (conj (p_to_s (ptrans h1 hd)) hm).
    + injection h2 as <-.
      pose proof (rule_B_r1 (Ls ++ ones (N.to_nat m + me) ++ [0]) d (r1 d2 :: R'' ++ Rt)) as h1.
      pose proof (rule_D (d :: Ls ++ ones (N.to_nat m + me) ++ [0]) (bumpR (r1 d2 :: R'' ++ Rt))) as hd.
      cbn [bumpR mkR app] in h1, hd |- *.
      exact (conj (p_to_s (ptrans h1 hd)) hm).
Qed.

Fixpoint runSweep (fuel : nat) (sr : SweepRes) : SweepRes :=
  match fuel with
  | 0 => sr
  | S fuel' =>
    match sr with
    | swCont Ls m rb rd Rs wt =>
      match runLeft Ls false m rb rd Rs wt with
      | brToB L1 m1 R1 wt1 => runSweep fuel' (runB R1 L1 m1 wt1)
      | brFail => swFail
      end
    | _ => sr
    end
  end.

Lemma runSweep_sound (me : nat) (Rt : list RElem) (fuel : nat) :
  forall (sr : SweepRes) (c1 c2 : Q * tape),
    SweepValid sr ->
    SweepDenote me Rt sr = Some c1 ->
    SweepDenote me Rt (runSweep fuel sr) = Some c2 ->
    c1 -[ tm ]->* c2 /\ SweepValid (runSweep fuel sr).
Proof.
  induction fuel as [| fuel ih]; intros sr c1 c2 hv h1 h2.
  - cbn [runSweep] in h2 |- *. rewrite h1 in h2. injection h2 as <-.
    exact (conj (evstep_refl tm c1) hv).
  - destruct sr as [Ls m rb rd Rs wt | Ls m rc wt |].
    + cbn [SweepValid] in hv.
      cbn [SweepDenote] in h1. injection h1 as <-.
      cbn [runSweep] in h2 |- *.
      destruct (runLeft Ls false m rb rd Rs wt) as [L1 m1 R1 wt1 |] eqn:hl.
      * destruct (runLeft_sound me Rt Ls false m rb rd Rs wt L1 m1 R1 wt1 hv hl) as [hs1 hm1].
        destruct (runB R1 L1 m1 wt1) as [L2 m2 rb2 rd2 R2 wt2 | L2 m2 rc2 wt2 |] eqn:hb.
        -- assert (hbc : SweepDenote me Rt (runB R1 L1 m1 wt1) =
             Some (cfgE (L2 ++ ones (N.to_nat m2 + me) ++ [0]) (mkR rb2 rd2 :: R2 ++ Rt))).
           { rewrite hb. reflexivity. }
           destruct (runB_sound me Rt R1 L1 m1 wt1 _ hm1 hbc) as [hs2 hv2].
           rewrite hb in hv2.
           destruct (ih (swCont L2 m2 rb2 rd2 R2 wt2) _ c2 hv2 eq_refl h2) as [hs3 hv3].
           exact (conj (s_trans hs1 (s_trans hs2 hs3)) hv3).
        -- assert (hbd : SweepDenote me Rt (runB R1 L1 m1 wt1) = Some c2).
           { rewrite hb. destruct fuel; exact h2. }
           destruct (runB_sound me Rt R1 L1 m1 wt1 c2 hm1 hbd) as [hs2 hv2].
           rewrite hb in hv2.
           assert (hvfin : SweepValid (runSweep fuel (swDone L2 m2 rc2 wt2))).
           { destruct fuel; exact hv2. }
           exact (conj (s_trans hs1 hs2) hvfin).
        -- destruct fuel; discriminate h2.
      * discriminate h2.
    + cbn [runSweep] in h2 |- *. rewrite h1 in h2. injection h2 as <-.
      exact (conj (evstep_refl tm c1) hv).
    + discriminate h1.
Qed.

Definition stripC10Once (Lout : list nat) : list nat * N :=
  match Lout with
  | 6 :: 4 :: 4 :: 3 :: 2 :: rest => (rest, 1%N)
  | _ => (1 :: 1 :: 2 :: 2 :: 6 :: Lout, 0%N)
  end.

Lemma stripC10Once_sound (Lout Lc : list nat) (dk : N)
    (h : stripC10Once Lout = (Lc, dk)) :
  1 :: 1 :: 2 :: 2 :: 6 :: Lout = repC10 (N.to_nat dk) ++ Lc.
Proof.
  unfold stripC10Once in h.
  repeat lazymatch type of h with
  | (match ?x with _ => _ end) = _ => destruct x
  end; injection h as <- <-; reflexivity.
Qed.

Fixpoint stripLeadOnes (Ls : list nat) (acc : nat) : list nat * nat :=
  match Ls with
  | [] => ([], acc)
  | 1 :: rest => stripLeadOnes rest (S acc)
  | _ => (Ls, acc)
  end.

Lemma ones_rev (n : nat) : rev (ones n) = ones n.
Proof.
  induction n as [| n ih].
  - reflexivity.
  - cbn [ones rev]. rewrite ih.
    pose proof (ones_snoc n []) as ha. rewrite app_nil_r in ha. exact ha.
Qed.

Lemma stripLeadOnes_sound (Ls : list nat) :
  forall (acc : nat) (Lr : list nat) (dm : nat),
    stripLeadOnes Ls acc = (Lr, dm) ->
    ones acc ++ Ls = ones dm ++ Lr.
Proof.
  induction Ls as [| a rest ih]; intros acc Lr dm h.
  - cbn [stripLeadOnes] in h. injection h as <- <-. reflexivity.
  - destruct a as [| [| a']]; cbn [stripLeadOnes] in h.
    + injection h as <- <-. reflexivity.
    + pose proof (ih (S acc) Lr dm h) as h1.
      rewrite <- ones_snoc in h1. exact h1.
    + injection h as <- <-. reflexivity.
Qed.

Definition stripTrailFinish (kf mOut : N) (Ls : list nat) : RoundRes :=
  let '(Lr, dm) := stripLeadOnes (rev_append Ls []) 0 in
  rrOk kf (mOut + N.of_nat dm)%N (rev_append Lr []).

Lemma stripTrailFinish_sound (ke me : nat) (kf mOut k' m' : N) (Ls L' : list nat)
    (h : stripTrailFinish kf mOut Ls = rrOk k' m' L') :
  denoteShift ke me (mkDef kf mOut Ls) = denoteShift ke me (mkDef k' m' L').
Proof.
  unfold stripTrailFinish in h.
  destruct (stripLeadOnes (rev_append Ls []) 0) as [Lr dm] eqn:hs.
  injection h as <- <- <-.
  rewrite rev_append_rev, app_nil_r in hs.
  pose proof (stripLeadOnes_sound (rev Ls) 0 Lr dm hs) as h1.
  cbn [ones app] in h1.
  apply (f_equal (@rev nat)) in h1.
  rewrite rev_involutive, rev_app_distr, ones_rev in h1.
  rewrite rev_append_rev, app_nil_r.
  unfold denoteShift. cbn [ds_k ds_m ds_def].
  rewrite h1. repeat rewrite <- app_assoc.
  do 4 f_equal.
  rewrite app_assoc. rewrite <- ones_add.
  assert (hm_eq : dm + (N.to_nat mOut + me) = N.to_nat (mOut + N.of_nat dm)%N + me).
  { rewrite N2Nat.inj_add, Nat2N.id. lia. }
  rewrite hm_eq. reflexivity.
Qed.

Lemma round_entry (k2 m2 ke me : nat) (def_ : list nat) :
  let Rt := repRC (k2 + ke) ++ RP23Tail in
  cfgB (P23 ++ repC10 ((k2 + 2) + ke) ++ def_ ++ ones ((m2 + 2) + me) ++ [0]) [] -[ tm ]->+
    cfgE (def_ ++ ones ((m2 + 2) + me) ++ [0]) (RLdE ++ RCMid ++ Rt).
Proof.
  intro Rt.
  assert (hk_split : (k2 + 2) + ke = S (S (k2 + ke))) by lia.
  rewrite hk_split.
  change (repC10 (S (S (k2 + ke)))) with (C10 ++ repC10 (S (k2 + ke))).
  repeat rewrite <- app_assoc.
  pose proof (P23_entry (repC10 (S (k2 + ke)) ++ def_ ++ ones ((m2 + 2) + me) ++ [0])) as h1.
  pose proof (D_C10_pow (S (k2 + ke)) (def_ ++ ones ((m2 + 2) + me) ++ [0]) RP23Tail) as h2.
  repeat rewrite <- app_assoc in h1; repeat rewrite <- app_assoc in h2.
  pose proof (ps_trans h1 h2) as h12.
  change (repRC (S (k2 + ke)) ++ RP23Tail) with (RCMid ++ Rt) in h12.
  pose proof (LD_entry (def_ ++ ones ((m2 + 2) + me) ++ [0]) (RCMid ++ Rt)) as h3.
  exact (ptrans h12 h3).
Qed.

Lemma round_finish_core (k2 ke me mOut : nat) (Lout Lc : list nat) (dk : nat) (rcUsed : bool)
    (hstrip : 1 :: 1 :: 2 :: 2 :: 6 :: Lout = repC10 dk ++ Lc) :
  let Rt := repRC (k2 + ke) ++ RP23Tail in
  let kBase := if rcUsed then k2 + 1 else k2 + 2 in
  cfgB (6 :: Lout ++ ones (mOut + me) ++ [0])
       ((if rcUsed then RRet else RRet ++ RCMid) ++ Rt) -[ tm ]->+
    cfgB (P23 ++ repC10 ((kBase + dk) + ke) ++ Lc ++ ones (mOut + me) ++ [0]) [].
Proof.
  intros Rt kBase.
  set (q := if rcUsed then k2 else S k2).
  assert (hR_eq : (if rcUsed then RRet else RRet ++ RCMid) ++ Rt =
                  RRet ++ repRC (q + ke) ++ RP23Tail).
  { subst Rt q. destruct rcUsed.
     - reflexivity.
     - cbn [Nat.add repRC]. repeat rewrite <- app_assoc. reflexivity. }
  rewrite hR_eq.
  pose proof (B_RC_pow (q + ke) (Lout ++ ones (mOut + me) ++ [0]) RP23Tail) as h5.
  assert (h6 : cfgB (repC10Rot (q + ke) ++ 6 :: Lout ++ ones (mOut + me) ++ [0]) (RRet ++ RP23Tail) -[ tm ]->+
               cfgB (P23 ++ repC10 (S (q + ke)) ++ (1 :: 1 :: 2 :: 2 :: 6 :: Lout) ++ ones (mOut + me) ++ [0]) []).
  { destruct (q + ke) as [| n].
     - cbn [repC10Rot repC10 app].
       pose proof (P23_exit (Lout ++ ones (mOut + me) ++ [0])) as hp.
       cbn [app] in hp |- *. exact hp.
     - change (repC10Rot (S n) ++ 6 :: Lout ++ ones (mOut + me) ++ [0])
         with (6 :: (C10RotTail ++ repC10Rot n ++ 6 :: Lout ++ ones (mOut + me) ++ [0])).
       pose proof (P23_exit (C10RotTail ++ repC10Rot n ++ 6 :: Lout ++ ones (mOut + me) ++ [0])) as hp.
       assert (hfin : P23 ++ C10 ++ [1; 1; 2; 2; 6] ++
                      (C10RotTail ++ repC10Rot n ++ 6 :: Lout ++ ones (mOut + me) ++ [0]) =
                      P23 ++ repC10 (S (S n)) ++ (1 :: 1 :: 2 :: 2 :: 6 :: Lout) ++ ones (mOut + me) ++ [0]).
       { pose proof (f_equal (fun xs => xs ++ (Lout ++ ones (mOut + me) ++ [0])) (rot_shift (S n))) as hrs.
          cbn [repC10Rot C10Rot C10RotTail repC10 app] in hrs |- *.
          repeat rewrite <- app_assoc in hrs; repeat rewrite <- app_assoc.
          cbn [app] in hrs |- *.
          do 33 f_equal. exact hrs. }
       rewrite hfin in hp. exact hp. }
  pose proof (sp_trans h5 h6) as h56.
  rewrite hstrip in h56.
  repeat rewrite app_assoc in h56.
  rewrite <- (app_assoc P23 (repC10 (S (q + ke))) (repC10 dk)) in h56.
  rewrite <- repC10_add in h56.
  assert (hk_eq : S (q + ke) + dk = (kBase + dk) + ke).
  { subst q kBase. destruct rcUsed; lia. }
  rewrite hk_eq in h56.
  repeat rewrite <- (@app_assoc nat) in h56.
  repeat rewrite <- (@app_assoc RElem) in h56.
  exact h56.
Qed.

Definition stepRoundCore (rld : list RElem) (k m : N) (def_ : list nat) : RoundRes :=
  if andb (2 <=? k)%N (2 <=? m)%N then
    match tryP0 k m def_ with
    | rrOk k1 m1 d1 => rrOk k1 m1 d1
    | rrFail =>
      match runSweep 160 (swCont def_ m true 0 rld false) with
      | swDone Lout mOut rcUsed wt =>
        let '(Lc, dk) := stripC10Once Lout in
        let kf := ((if rcUsed then (k - 1)%N else k) + dk)%N in
        if wt then stripTrailFinish kf mOut Lc
        else rrOk kf mOut Lc
      | _ => rrFail
      end
    end
  else rrFail.

Lemma stepRoundCore_sound (k m k' m' : N) (def_ def_' : list nat)
    (h : stepRoundCore RLdETailRC k m def_ = rrOk k' m' def_') (ke me : nat) :
  denoteShift ke me (mkDef k m def_) -[ tm ]->+ denoteShift ke me (mkDef k' m' def_').
Proof.
  unfold stepRoundCore in h.
  destruct ((2 <=? k)%N) eqn:hk2; [| discriminate h].
  destruct ((2 <=? m)%N) eqn:hm2; [| discriminate h].
  cbn [andb] in h.
  pose proof (N_leb_to_nat 2%N k hk2) as hkn.
  pose proof (N_leb_to_nat 2%N m hm2) as hmn.
  set (k2 := N.to_nat k - 2).
  set (m2 := N.to_nat m - 2).
  assert (hk_split : N.to_nat k = k2 + 2) by lia.
  assert (hm_split : N.to_nat m = m2 + 2) by lia.
  destruct (tryP0 k m def_) as [k1 m1 d1 |] eqn:hp0.
  - injection h as -> -> ->.
    destruct (tryP0_sound k m k' m' def_ def_' hp0) as [a [rest [hdef [hkeq [hmeq hdeq]]]]].
    subst def_ k' m' def_'.
    unfold denoteShift. cbn [ds_k ds_m ds_def].
    rewrite hk_split, hm_split.
    pose proof (round_entry k2 m2 ke me ([1; 1; 2; 2; 6; 6; 3; 4] ++ a :: rest)) as h123.
    cbn zeta in h123.
    set (Rt := repRC (k2 + ke) ++ RP23Tail) in *.
    pose proof (P0_inner a (rest ++ ones ((m2 + 2) + me) ++ [0]) Rt) as hp_in.
    repeat rewrite <- app_assoc in h123; repeat rewrite <- app_assoc in hp_in.
    assert (hstrip0 : 1 :: 1 :: 2 :: 2 :: 6 :: (6 :: 4 :: 6 :: 2 :: S a :: rest) =
                      repC10 0 ++ (1 :: 1 :: 2 :: 2 :: 6 :: 6 :: 4 :: 6 :: 2 :: S a :: rest))
      by reflexivity.
    pose proof (round_finish_core k2 ke me (m2 + 2)
      (6 :: 4 :: 6 :: 2 :: S a :: rest)
      (1 :: 1 :: 2 :: 2 :: 6 :: 6 :: 4 :: 6 :: 2 :: S a :: rest) 0 false hstrip0) as h56.
    cbn zeta in h56. fold Rt in h56.
    cbn [app] in h123, hp_in, h56 |- *.
    rewrite Nat.add_0_r in h56.
    repeat rewrite <- (@app_assoc nat) in h123.
    repeat rewrite <- (@app_assoc nat) in hp_in.
    repeat rewrite <- (@app_assoc nat) in h56.
    repeat rewrite <- (@app_assoc nat).
    exact (ptrans (ptrans h123 hp_in) h56).
  - destruct (runSweep 160 (swCont def_ m true 0 RLdETailRC false))
      as [Lout mOut rbOut rdOut Rout wt | Lout mOut rcUsed wt |] eqn:hrun;
      try discriminate h.
    destruct (stripC10Once Lout) as [Lc dk] eqn:hsc.
    set (kf := ((if rcUsed then (k - 1)%N else k) + dk)%N) in *.
    assert (hcore : denoteShift ke me (mkDef k m def_) -[ tm ]->+
                    denoteShift ke me (mkDef kf mOut Lc)).
    { unfold denoteShift. cbn [ds_k ds_m ds_def].
       rewrite hk_split, hm_split.
       pose proof (round_entry k2 m2 ke me def_) as h123.
       cbn zeta in h123.
       set (Rt := repRC (k2 + ke) ++ RP23Tail) in *.
       assert (h_in : SweepDenote me Rt (swCont def_ m true 0 RLdETailRC false) =
                      Some (cfgE (def_ ++ ones ((m2 + 2) + me) ++ [0]) (RLdE ++ RCMid ++ Rt))).
       { cbn [SweepDenote mkR]. rewrite hm_split.
          change (r1 0 :: RLdETailRC ++ Rt) with (RLdE ++ RCMid ++ Rt). reflexivity. }
       assert (h_out : SweepDenote me Rt (runSweep 160 (swCont def_ m true 0 RLdETailRC false)) =
                       Some (cfgB (6 :: Lout ++ ones (N.to_nat mOut + me) ++ [0])
                               ((if rcUsed then RRet else RRet ++ RCMid) ++ Rt))).
       { rewrite hrun. reflexivity. }
       destruct (runSweep_sound me Rt 160 (swCont def_ m true 0 RLdETailRC false) _ _ hmn h_in h_out) as [h4 _].
       pose proof (stripC10Once_sound Lout Lc dk hsc) as hstrip.
       pose proof (round_finish_core k2 ke me (N.to_nat mOut) Lout Lc (N.to_nat dk) rcUsed hstrip) as h56.
       cbn zeta in h56. fold Rt in h56.
       assert (hkf_eq : ((if rcUsed then k2 + 1 else k2 + 2) + N.to_nat dk) = N.to_nat kf).
       { subst kf. rewrite N2Nat.inj_add.
          destruct rcUsed.
          - rewrite N2Nat.inj_sub. lia.
          - lia. }
       rewrite hkf_eq in h56.
       exact (ptrans (ps_trans h123 h4) h56). }
    destruct wt.
    + rewrite <- (stripTrailFinish_sound ke me kf mOut k' m' Lc def_' h).
      exact hcore.
    + injection h as <- <- <-. exact hcore.
Qed.

Definition stepRound (rld : list RElem) (r : RoundRes) : RoundRes :=
  match r with
  | rrOk k m def_ => stepRoundCore rld k m def_
  | rrFail => rrFail
  end.

Definition runRoundsPos (rld : list RElem) (p : positive) (r : RoundRes) : RoundRes :=
  iter_pos p (stepRound rld) r.

Lemma iter_pos_round_fail (p : positive) :
  iter_pos p (stepRound RLdETailRC) rrFail = rrFail.
Proof.
  induction p as [q ih | q ih |]; cbn [iter_pos]; rewrite ?ih; reflexivity.
Qed.

Lemma runRoundsPos_sound (p : positive) :
  forall (k m k' m' : N) (d d' : list nat) (ke me : nat),
    runRoundsPos RLdETailRC p (rrOk k m d) = rrOk k' m' d' ->
    denoteShift ke me (mkDef k m d) -[ tm ]->+ denoteShift ke me (mkDef k' m' d').
Proof.
  unfold runRoundsPos.
  induction p as [q ih | q ih |]; intros k m k' m' d d' ke me h; cbn [iter_pos] in h.
  - destruct (iter_pos q (stepRound RLdETailRC) (rrOk k m d)) as [k1 m1 d1 |] eqn:h1.
    + destruct (iter_pos q (stepRound RLdETailRC) (rrOk k1 m1 d1)) as [k2 m2 d2 |] eqn:h2.
      * exact (ptrans (ptrans (ih k m k1 m1 d d1 ke me h1) (ih k1 m1 k2 m2 d1 d2 ke me h2))
                      (stepRoundCore_sound k2 m2 k' m' d2 d' h ke me)).
      * discriminate h.
    + rewrite iter_pos_round_fail in h. discriminate h.
  - destruct (iter_pos q (stepRound RLdETailRC) (rrOk k m d)) as [k1 m1 d1 |] eqn:h1.
    + exact (ptrans (ih k m k1 m1 d d1 ke me h1) (ih k1 m1 k' m' d1 d' ke me h)).
    + rewrite iter_pos_round_fail in h. discriminate h.
  - exact (stepRoundCore_sound k m k' m' d d' h ke me).
Qed.

(* ========================================================================== *)
(* Section 7b: Verified Prefix-Free Unary PTrie Multi-Round Accelerator       *)
(* ========================================================================== *)

Inductive PrefBRes : Type :=
  | pbrToB (Ls : list nat) (db : nat) (Rs : list RElem)
  | pbrFail.

Definition bumpToBPref (Ls : list nat) (db : nat) (rb : bool) (rd : nat) (Rs : list RElem) : PrefBRes :=
  let nr := (if rb then r1 (S rd) else r0 (S rd)) :: Rs in
  match Ls with
  | [] => pbrToB [] (S db) nr
  | x :: Ls' => pbrToB (S x :: Ls') db nr
  end.

Lemma bumpToBPref_sound (m me a : nat) (rest : list nat) (Rt : list RElem)
    (Ls : list nat) (db : nat) (rb : bool) (rd : nat) (Rs : list RElem)
    (Lb : list nat) (dbb : nat) (Rb : list RElem)
    (h : bumpToBPref Ls db rb rd Rs = pbrToB Lb dbb Rb) :
  cfgF (0 :: (Ls ++ (a + db) :: rest ++ ones (m + me) ++ [0])) (mkR rb rd :: Rs ++ Rt) -[ tm ]->*
  cfgB (Lb ++ (a + dbb) :: rest ++ ones (m + me) ++ [0]) (Rb ++ Rt).
Proof.
  pose proof (rule_F_zero (Ls ++ (a + db) :: rest ++ ones (m + me) ++ [0]) (mkR rb rd :: Rs ++ Rt)) as hf0.
  cbn [app] in hf0. rewrite bumpR_mkR in hf0.
  destruct Ls as [| x Ls']; cbn [bumpToBPref] in h; injection h as <- <- <-.
  - cbn [bumpL app] in hf0 |- *.
    replace (a + S db) with (S (a + db)) by lia.
    unfold mkR in hf0. exact (p_to_s hf0).
  - cbn [bumpL app] in hf0 |- *. unfold mkR in hf0. exact (p_to_s hf0).
Qed.

Fixpoint runLeftPref (Ls : list nat) (isF : bool) (db : nat) (rb : bool) (rd : nat)
    (Rs : list RElem) : PrefBRes :=
  match Ls with
  | [] => pbrFail
  | x :: Ls' =>
    if isF then
      match x with
      | 0 => bumpToBPref Ls' db rb rd Rs
      | 1 => runLeftPref Ls' false db true 0 ((if rb then r1 (S rd) else r0 (S rd)) :: Rs)
      | 2 => runLeftPref Ls' true db false 1 ((if rb then r1 (S rd) else r0 (S rd)) :: Rs)
      | S (S (S x')) =>
        match drainF3 x' false 0 ((if rb then r1 (S rd) else r0 (S rd)) :: Rs) with
        | f3Rem0 rb1 rd1 R1 => bumpToBPref Ls' db rb1 rd1 R1
        | f3Rem1 rb1 rd1 R1 => runLeftPref Ls' false db true 0 ((if rb1 then r1 (S rd1) else r0 (S rd1)) :: R1)
        | f3Rem2 rb1 rd1 R1 => runLeftPref Ls' true db false 1 ((if rb1 then r1 (S rd1) else r0 (S rd1)) :: R1)
        end
      end
    else
      match x with
      | 0 => pbrFail
      | 1 => runLeftPref Ls' false db false 0 ((if rb then r1 (S rd) else r0 (S rd)) :: Rs)
      | 2 => runLeftPref Ls' true db rb (S (S (S rd))) Rs
      | S (S (S x')) =>
        match drainF3 x' rb (S (S rd)) Rs with
        | f3Rem0 rb1 rd1 R1 => bumpToBPref Ls' db rb1 rd1 R1
        | f3Rem1 rb1 rd1 R1 => runLeftPref Ls' false db true 0 ((if rb1 then r1 (S rd1) else r0 (S rd1)) :: R1)
        | f3Rem2 rb1 rd1 R1 => runLeftPref Ls' true db false 1 ((if rb1 then r1 (S rd1) else r0 (S rd1)) :: R1)
        end
      end
  end.

Lemma runLeftPref_sound (m me a : nat) (rest : list nat) (Rt : list RElem) (Ls : list nat) :
  forall (isF : bool) (db : nat) (rb : bool) (rd : nat) (Rs : list RElem)
         (Lb : list nat) (dbb : nat) (Rb : list RElem),
    runLeftPref Ls isF db rb rd Rs = pbrToB Lb dbb Rb ->
    (if isF then cfgF else cfgE) (Ls ++ (a + db) :: rest ++ ones (m + me) ++ [0]) (mkR rb rd :: Rs ++ Rt) -[ tm ]->*
      cfgB (Lb ++ (a + dbb) :: rest ++ ones (m + me) ++ [0]) (Rb ++ Rt).
Proof.
  induction Ls as [| x Ls' ih]; intros isF db rb rd Rs Lb dbb Rb h.
  - discriminate h.
  - assert (hF_drain : forall (a0 : nat) (rb0 : bool) (rd0 : nat) (R0 : list RElem),
      (match drainF3 a0 rb0 rd0 R0 with
       | f3Rem0 rb1 rd1 R1 => bumpToBPref Ls' db rb1 rd1 R1
       | f3Rem1 rb1 rd1 R1 => runLeftPref Ls' false db true 0 (mkR rb1 (S rd1) :: R1)
       | f3Rem2 rb1 rd1 R1 => runLeftPref Ls' true db false 1 (mkR rb1 (S rd1) :: R1)
       end) = pbrToB Lb dbb Rb ->
      cfgF (a0 :: (Ls' ++ (a + db) :: rest ++ ones (m + me) ++ [0])) (mkR rb0 rd0 :: R0 ++ Rt) -[ tm ]->*
        cfgB (Lb ++ (a + dbb) :: rest ++ ones (m + me) ++ [0]) (Rb ++ Rt)).
    { intros a0 rb0 rd0 R0 hd_eq.
       pose proof (drainF3_sound a0 (Ls' ++ (a + db) :: rest ++ ones (m + me) ++ [0]) rb0 rd0 R0 Rt) as hd.
       destruct (drainF3 a0 rb0 rd0 R0) as [rb1 rd1 R1 | rb1 rd1 R1 | rb1 rd1 R1];
         cbn [evalF3Res] in hd.
       - exact (s_trans hd (bumpToBPref_sound m me a rest Rt Ls' db rb1 rd1 R1 Lb dbb Rb hd_eq)).
       - pose proof (rule_F_one (Ls' ++ (a + db) :: rest ++ ones (m + me) ++ [0]) (mkR rb1 rd1 :: R1 ++ Rt)) as hf1.
         cbn [app] in hf1. rewrite bumpR_mkR in hf1.
         pose proof (ih false db true 0 (mkR rb1 (S rd1) :: R1) Lb dbb Rb hd_eq) as hs.
         cbn [mkR app] in hf1, hs.
         exact (s_trans hd (s_trans (p_to_s hf1) hs)).
       - pose proof (rule_F_two (Ls' ++ (a + db) :: rest ++ ones (m + me) ++ [0]) (mkR rb1 rd1 :: R1 ++ Rt)) as hf2.
         cbn [app] in hf2. rewrite bumpR_mkR in hf2.
         pose proof (ih true db false 1 (mkR rb1 (S rd1) :: R1) Lb dbb Rb hd_eq) as hs.
         cbn [mkR app] in hf2, hs.
         exact (s_trans hd (s_trans (p_to_s hf2) hs)). }
    destruct isF; cbn [runLeftPref] in h; fold mkR in h.
    + destruct x as [| [| [| x']]].
      * exact (bumpToBPref_sound m me a rest Rt Ls' db rb rd Rs Lb dbb Rb h).
      * pose proof (rule_F_one (Ls' ++ (a + db) :: rest ++ ones (m + me) ++ [0]) (mkR rb rd :: Rs ++ Rt)) as hf1.
        cbn [app] in hf1. rewrite bumpR_mkR in hf1.
        pose proof (ih false db true 0 (mkR rb (S rd) :: Rs) Lb dbb Rb h) as hs.
        cbn [mkR app] in hf1, hs |- *.
        exact (s_trans (p_to_s hf1) hs).
      * pose proof (rule_F_two (Ls' ++ (a + db) :: rest ++ ones (m + me) ++ [0]) (mkR rb rd :: Rs ++ Rt)) as hf2.
        cbn [app] in hf2. rewrite bumpR_mkR in hf2.
        pose proof (ih true db false 1 (mkR rb (S rd) :: Rs) Lb dbb Rb h) as hs.
        cbn [mkR app] in hf2, hs |- *.
        exact (s_trans (p_to_s hf2) hs).
      * pose proof (rule_F_add3 x' (Ls' ++ (a + db) :: rest ++ ones (m + me) ++ [0]) (mkR rb rd :: Rs ++ Rt)) as hf3.
        cbn [app] in hf3. rewrite bumpR_mkR in hf3.
        pose proof (hF_drain x' false 0 (mkR rb (S rd) :: Rs) h) as hs.
        cbn [mkR app] in hf3, hs |- *.
        exact (s_trans (p_to_s hf3) hs).
    + destruct x as [| [| [| x']]]; [discriminate h | | |].
      * pose proof (rule_E_one (Ls' ++ (a + db) :: rest ++ ones (m + me) ++ [0]) (mkR rb rd :: Rs ++ Rt)) as he1.
        cbn [app] in he1. rewrite bumpR_mkR in he1.
        pose proof (ih false db false 0 (mkR rb (S rd) :: Rs) Lb dbb Rb h) as hs.
        cbn [mkR app] in he1, hs |- *.
        exact (s_trans (p_to_s he1) hs).
      * pose proof (rule_E_two (Ls' ++ (a + db) :: rest ++ ones (m + me) ++ [0]) (mkR rb rd :: Rs ++ Rt)) as he2.
        cbn [app] in he2. rewrite !bumpR_mkR in he2.
        pose proof (ih true db rb (S (S (S rd))) Rs Lb dbb Rb h) as hs.
        cbn [app] in hs |- *.
        exact (s_trans (p_to_s he2) hs).
      * pose proof (rule_E_add3 x' (Ls' ++ (a + db) :: rest ++ ones (m + me) ++ [0]) (mkR rb rd :: Rs ++ Rt)) as he3.
        cbn [app] in he3. rewrite !bumpR_mkR in he3.
        pose proof (hF_drain x' rb (S (S rd)) Rs h) as hs.
        cbn [app] in hs |- *.
        exact (s_trans (p_to_s he3) hs).
Qed.

Inductive PrefSweepRes : Type :=
  | pswCont (Ls : list nat) (db : nat) (rb : bool) (rd : nat) (Rs : list RElem)
  | pswDone (Ls : list nat) (db : nat) (rcUsed : bool)
  | pswFail.

Fixpoint runBPref (Rs : list RElem) (Ls : list nat) (db : nat) : PrefSweepRes :=
  match Rs with
  | [] => pswFail
  | r0 d :: R' =>
    match d, Ls with
    | 2, 6 :: L' =>
      match matchRRet R' with
      | 1 => pswDone L' db true
      | 2 => pswDone L' db false
      | _ => runBPref R' (2 :: Ls) db
      end
    | _, _ => runBPref R' (d :: Ls) db
    end
  | r1 d :: R' =>
    match R' with
    | [] => pswFail
    | r0 d2 :: R'' => pswCont (d :: Ls) db false (S (S d2)) R''
    | r1 d2 :: R'' => pswCont (d :: Ls) db true (S (S d2)) R''
    end
  end.

Definition PrefSweepDenote (m me a : nat) (rest : list nat) (Rt : list RElem)
    (sr : PrefSweepRes) : option (Q * tape) :=
  match sr with
  | pswCont Ls db rb rd Rs =>
    Some (cfgE (Ls ++ (a + db) :: rest ++ ones (m + me) ++ [0]) (mkR rb rd :: Rs ++ Rt))
  | pswDone Ls db rcUsed =>
    Some (cfgB (6 :: Ls ++ (a + db) :: rest ++ ones (m + me) ++ [0])
            ((if rcUsed then RRet else RRet ++ RCMid) ++ Rt))
  | pswFail => None
  end.

Lemma runBPref_sound (m me a : nat) (rest : list nat) (Rt : list RElem) (Rs : list RElem) :
  forall (Ls : list nat) (db : nat) (c2 : Q * tape),
    PrefSweepDenote m me a rest Rt (runBPref Rs Ls db) = Some c2 ->
    cfgB (Ls ++ (a + db) :: rest ++ ones (m + me) ++ [0]) (Rs ++ Rt) -[ tm ]->* c2.
Proof.
  induction Rs as [| [d | d] R' ih]; intros Ls db c2 h2.
  - discriminate h2.
  - assert (hr0 : forall (L0 : list nat),
      PrefSweepDenote m me a rest Rt (runBPref R' (d :: L0) db) = Some c2 ->
      cfgB (L0 ++ (a + db) :: rest ++ ones (m + me) ++ [0]) ((r0 d :: R') ++ Rt) -[ tm ]->* c2).
    { intros L0 hsub.
       pose proof (rule_B_r0 (L0 ++ (a + db) :: rest ++ ones (m + me) ++ [0]) d (R' ++ Rt)) as hstep.
       exact (s_trans (p_to_s hstep) (ih (d :: L0) db c2 hsub)). }
    cbn [runBPref] in h2.
    destruct d as [| [| [| d' ] ] ]; try (exact (hr0 Ls h2)).
    destruct Ls as [| [| [| [| [| [| [| [| a' ] ] ] ] ] ] ] L']; try (exact (hr0 _ h2)).
    destruct (matchRRet R') as [| [| [| mr]]] eqn:hmr.
    + exact (hr0 (6 :: L') h2).
    + cbn [PrefSweepDenote] in h2. injection h2 as <-.
      rewrite (matchRRet_1 R' hmr). apply evstep_refl.
    + cbn [PrefSweepDenote] in h2. injection h2 as <-.
      rewrite (matchRRet_2 R' hmr). apply evstep_refl.
    + exact (hr0 (6 :: L') h2).
  - destruct R' as [| [d2 | d2] R'']; cbn [runBPref PrefSweepDenote] in h2; [discriminate h2 | |].
    + injection h2 as <-.
      pose proof (rule_B_r1 (Ls ++ (a + db) :: rest ++ ones (m + me) ++ [0]) d (r0 d2 :: R'' ++ Rt)) as h1.
      pose proof (rule_D (d :: Ls ++ (a + db) :: rest ++ ones (m + me) ++ [0]) (bumpR (r0 d2 :: R'' ++ Rt))) as hd.
      cbn [bumpR mkR app] in h1, hd |- *.
      exact (p_to_s (ptrans h1 hd)).
    + injection h2 as <-.
      pose proof (rule_B_r1 (Ls ++ (a + db) :: rest ++ ones (m + me) ++ [0]) d (r1 d2 :: R'' ++ Rt)) as h1.
      pose proof (rule_D (d :: Ls ++ (a + db) :: rest ++ ones (m + me) ++ [0]) (bumpR (r1 d2 :: R'' ++ Rt))) as hd.
      cbn [bumpR mkR app] in h1, hd |- *.
      exact (p_to_s (ptrans h1 hd)).
Qed.

Fixpoint runSweepPref (fuel : nat) (sr : PrefSweepRes) : PrefSweepRes :=
  match fuel with
  | 0 => sr
  | S fuel' =>
    match sr with
    | pswCont Ls db rb rd Rs =>
      match runLeftPref Ls false db rb rd Rs with
      | pbrToB L1 db1 R1 => runSweepPref fuel' (runBPref R1 L1 db1)
      | pbrFail => pswFail
      end
    | _ => sr
    end
  end.

Lemma runSweepPref_sound (m me a : nat) (rest : list nat) (Rt : list RElem) (fuel : nat) :
  forall (sr : PrefSweepRes) (c1 c2 : Q * tape),
    PrefSweepDenote m me a rest Rt sr = Some c1 ->
    PrefSweepDenote m me a rest Rt (runSweepPref fuel sr) = Some c2 ->
    c1 -[ tm ]->* c2.
Proof.
  induction fuel as [| fuel ih]; intros sr c1 c2 h1 h2.
  - cbn [runSweepPref] in h2. rewrite h1 in h2. injection h2 as <-. apply evstep_refl.
  - destruct sr as [Ls db rb rd Rs | Ls db rc |].
    + cbn [PrefSweepDenote] in h1. injection h1 as <-.
      cbn [runSweepPref] in h2.
      destruct (runLeftPref Ls false db rb rd Rs) as [L1 db1 R1 |] eqn:hl; [| discriminate h2].
      pose proof (runLeftPref_sound m me a rest Rt Ls false db rb rd Rs L1 db1 R1 hl) as hs1.
      destruct (runBPref R1 L1 db1) as [L2 db2 rb2 rd2 R2 | L2 db2 rc2 |] eqn:hb.
      * assert (hbc : PrefSweepDenote m me a rest Rt (runBPref R1 L1 db1) =
          Some (cfgE (L2 ++ (a + db2) :: rest ++ ones (m + me) ++ [0]) (mkR rb2 rd2 :: R2 ++ Rt))).
        { rewrite hb. reflexivity. }
        pose proof (runBPref_sound m me a rest Rt R1 L1 db1 _ hbc) as hs2.
        exact (s_trans hs1 (s_trans hs2 (ih (pswCont L2 db2 rb2 rd2 R2) _ c2 eq_refl h2))).
      * assert (hbd : PrefSweepDenote m me a rest Rt (runBPref R1 L1 db1) = Some c2).
        { rewrite hb. destruct fuel; exact h2. }
        exact (s_trans hs1 (runBPref_sound m me a rest Rt R1 L1 db1 c2 hbd)).
      * destruct fuel; discriminate h2.
    + cbn [runSweepPref] in h2. rewrite h1 in h2. injection h2 as <-. apply evstep_refl.
    + discriminate h1.
Qed.

Inductive PrefRoundRes : Type :=
  | prrOk (k : N) (db : nat) (Ls : list nat)
  | prrFail.

Definition tryP0Pref (k : N) (db : nat) (Ls : list nat) : PrefRoundRes :=
  match Ls with
  | [1; 1; 2; 2; 6; 6; 3; 4] =>
    prrOk k (S db) [1; 1; 2; 2; 6; 6; 4; 6; 2]
  | 1 :: 1 :: 2 :: 2 :: 6 :: 6 :: 3 :: 4 :: x :: restP =>
    prrOk k db (1 :: 1 :: 2 :: 2 :: 6 :: 6 :: 4 :: 6 :: 2 :: S x :: restP)
  | _ => prrFail
  end.

Lemma tryP0Pref_spec (k k' : N) (db db' : nat) (Ls Ls' : list nat)
    (h : tryP0Pref k db Ls = prrOk k' db' Ls') :
  (Ls = [1; 1; 2; 2; 6; 6; 3; 4] /\
   k' = k /\ db' = S db /\ Ls' = [1; 1; 2; 2; 6; 6; 4; 6; 2]) \/
  (exists x restP,
     Ls = [1; 1; 2; 2; 6; 6; 3; 4] ++ x :: restP /\
     k' = k /\ db' = db /\
     Ls' = 1 :: 1 :: 2 :: 2 :: 6 :: 6 :: 4 :: 6 :: 2 :: S x :: restP).
Proof.
  unfold tryP0Pref in h. inv_match h.
  - injection h as <- <- <-. left. repeat split; reflexivity.
  - injection h as <- <- <-. right. eexists _, _. repeat split; reflexivity.
Qed.

Lemma tryP0Pref_sound (k k' : N) (db db' m2 ke me a : nat) (Ls Ls' rest : list nat)
    (hk2 : (2 <=? k)%N = true)
    (h : tryP0Pref k db Ls = prrOk k' db' Ls') :
  denoteShift ke me (mkDef k (N.of_nat (m2 + 2)) (Ls ++ (a + db) :: rest)) -[ tm ]->+
  denoteShift ke me (mkDef k' (N.of_nat (m2 + 2)) (Ls' ++ (a + db') :: rest)).
Proof.
  pose proof (N_leb_to_nat 2%N k hk2) as hkn.
  set (k2 := N.to_nat k - 2).
  assert (hk_split : N.to_nat k = k2 + 2) by lia.
  destruct (tryP0Pref_spec k k' db db' Ls Ls' h)
    as [[hLs [hk_eq [hdb_eq hLs']]] | [x [restP [hLs [hk_eq [hdb_eq hLs']]]]]];
    subst Ls k' db' Ls'.
  - unfold denoteShift. cbn [ds_k ds_m ds_def].
    rewrite hk_split, Nat2N.id.
    pose proof (round_entry k2 m2 ke me ([1; 1; 2; 2; 6; 6; 3; 4] ++ (a + db) :: rest)) as h123.
    cbn zeta in h123.
    set (Rt := repRC (k2 + ke) ++ RP23Tail) in *.
    pose proof (P0_inner (a + db) (rest ++ ones ((m2 + 2) + me) ++ [0]) Rt) as hp_in.
    repeat rewrite <- app_assoc in h123; repeat rewrite <- app_assoc in hp_in.
    assert (hstrip0 : 1 :: 1 :: 2 :: 2 :: 6 :: (6 :: 4 :: 6 :: 2 :: S (a + db) :: rest) =
                      repC10 0 ++ ([1; 1; 2; 2; 6; 6; 4; 6; 2] ++ S (a + db) :: rest))
      by reflexivity.
    pose proof (round_finish_core k2 ke me (m2 + 2)
      (6 :: 4 :: 6 :: 2 :: S (a + db) :: rest)
      ([1; 1; 2; 2; 6; 6; 4; 6; 2] ++ S (a + db) :: rest) 0 false hstrip0) as h56.
    cbn zeta in h56. fold Rt in h56.
    cbn [app] in h123, hp_in, h56 |- *.
    rewrite Nat.add_0_r in h56.
    replace (a + S db) with (S (a + db)) by lia.
    repeat rewrite <- (@app_assoc nat) in h123.
    repeat rewrite <- (@app_assoc nat) in hp_in.
    repeat rewrite <- (@app_assoc nat) in h56.
    repeat rewrite <- (@app_assoc nat).
    exact (ptrans (ptrans h123 hp_in) h56).
  - unfold denoteShift. cbn [ds_k ds_m ds_def].
    rewrite hk_split, Nat2N.id.
    pose proof (round_entry k2 m2 ke me
      (([1; 1; 2; 2; 6; 6; 3; 4] ++ x :: restP) ++ (a + db) :: rest)) as h123.
    cbn zeta in h123.
    set (Rt := repRC (k2 + ke) ++ RP23Tail) in *.
    pose proof (P0_inner x (restP ++ (a + db) :: rest ++ ones ((m2 + 2) + me) ++ [0]) Rt) as hp_in.
    repeat rewrite <- app_assoc in h123; repeat rewrite <- app_assoc in hp_in.
    assert (hstrip0 : 1 :: 1 :: 2 :: 2 :: 6 :: (6 :: 4 :: 6 :: 2 :: S x :: restP ++ (a + db) :: rest) =
                      repC10 0 ++ ((1 :: 1 :: 2 :: 2 :: 6 :: 6 :: 4 :: 6 :: 2 :: S x :: restP) ++ (a + db) :: rest))
      by reflexivity.
    pose proof (round_finish_core k2 ke me (m2 + 2)
      (6 :: 4 :: 6 :: 2 :: S x :: restP ++ (a + db) :: rest)
      ((1 :: 1 :: 2 :: 2 :: 6 :: 6 :: 4 :: 6 :: 2 :: S x :: restP) ++ (a + db) :: rest) 0 false hstrip0) as h56.
    cbn zeta in h56. fold Rt in h56.
    cbn [app] in h123, hp_in, h56 |- *.
    rewrite Nat.add_0_r in h56.
    repeat rewrite <- (@app_assoc nat) in h123.
    repeat rewrite <- (@app_assoc nat) in hp_in.
    repeat rewrite <- (@app_assoc nat) in h56.
    repeat rewrite <- (@app_assoc nat).
    exact (ptrans (ptrans h123 hp_in) h56).
Qed.

Definition stepPrefRoundCore (k : N) (db : nat) (Ls : list nat) : PrefRoundRes :=
  if (2 <=? k)%N then
    match tryP0Pref k db Ls with
    | prrOk k1 db1 L1 => prrOk k1 db1 L1
    | prrFail =>
      match runSweepPref 160 (pswCont Ls db true 0 RLdETailRC) with
      | pswDone Lout dbOut rcUsed =>
        let '(Lc, dk) := stripC10Once Lout in
        prrOk ((if rcUsed then (k - 1)%N else k) + dk)%N dbOut Lc
      | _ => prrFail
      end
    end
  else prrFail.

Lemma stepPrefRoundCore_sound (k k' : N) (db db' m2 ke me a : nat) (Ls Ls' rest : list nat)
    (h : stepPrefRoundCore k db Ls = prrOk k' db' Ls') :
  denoteShift ke me (mkDef k (N.of_nat (m2 + 2)) (Ls ++ (a + db) :: rest)) -[ tm ]->+
  denoteShift ke me (mkDef k' (N.of_nat (m2 + 2)) (Ls' ++ (a + db') :: rest)).
Proof.
  unfold stepPrefRoundCore in h.
  destruct ((2 <=? k)%N) eqn:hk2; [| discriminate h].
  destruct (tryP0Pref k db Ls) as [k1 db1 L1 |] eqn:hp0.
  - injection h as -> -> ->.
    exact (tryP0Pref_sound k k' db db' m2 ke me a Ls Ls' rest hk2 hp0).
  - destruct (runSweepPref 160 (pswCont Ls db true 0 RLdETailRC))
      as [Lout dbOut rbOut rdOut Rout | Lout dbOut rcUsed |] eqn:hrun;
      try discriminate h.
    destruct (stripC10Once Lout) as [Lc dk] eqn:hsc.
    injection h as <- <- <-.
    pose proof (N_leb_to_nat 2%N k hk2) as hkn.
    set (k2 := N.to_nat k - 2).
    assert (hk_split : N.to_nat k = k2 + 2) by lia.
    unfold denoteShift. cbn [ds_k ds_m ds_def].
    rewrite hk_split, Nat2N.id.
    pose proof (round_entry k2 m2 ke me (Ls ++ (a + db) :: rest)) as h123.
    cbn zeta in h123.
    set (Rt := repRC (k2 + ke) ++ RP23Tail) in *.
    assert (h_in : PrefSweepDenote (m2 + 2) me a rest Rt (pswCont Ls db true 0 RLdETailRC) =
                   Some (cfgE ((Ls ++ (a + db) :: rest) ++ ones ((m2 + 2) + me) ++ [0]) (RLdE ++ RCMid ++ Rt))).
    { cbn [PrefSweepDenote mkR]. repeat rewrite <- app_assoc. reflexivity. }
    assert (h_out : PrefSweepDenote (m2 + 2) me a rest Rt (runSweepPref 160 (pswCont Ls db true 0 RLdETailRC)) =
                    Some (cfgB (6 :: (Lout ++ (a + dbOut) :: rest) ++ ones ((m2 + 2) + me) ++ [0])
                            ((if rcUsed then RRet else RRet ++ RCMid) ++ Rt))).
    { rewrite hrun. cbn [PrefSweepDenote]. repeat rewrite <- app_assoc. reflexivity. }
    pose proof (runSweepPref_sound (m2 + 2) me a rest Rt 160 _ _ _ h_in h_out) as h4.
    pose proof (stripC10Once_sound Lout Lc dk hsc) as hstrip0.
    assert (hstrip : 1 :: 1 :: 2 :: 2 :: 6 :: (Lout ++ (a + dbOut) :: rest) =
                     repC10 (N.to_nat dk) ++ (Lc ++ (a + dbOut) :: rest)).
    { change (1 :: 1 :: 2 :: 2 :: 6 :: (Lout ++ (a + dbOut) :: rest))
         with ((1 :: 1 :: 2 :: 2 :: 6 :: Lout) ++ (a + dbOut) :: rest).
       rewrite hstrip0, <- app_assoc. reflexivity. }
    pose proof (round_finish_core k2 ke me (m2 + 2)
      (Lout ++ (a + dbOut) :: rest) (Lc ++ (a + dbOut) :: rest) (N.to_nat dk) rcUsed hstrip) as h56.
    cbn zeta in h56. fold Rt in h56.
    assert (hkf_eq : ((if rcUsed then k2 + 1 else k2 + 2) + N.to_nat dk) =
                     N.to_nat ((if rcUsed then (k - 1)%N else k) + dk)%N).
    { rewrite N2Nat.inj_add. destruct rcUsed; [rewrite N2Nat.inj_sub; lia | lia]. }
    rewrite hkf_eq in h56.
    exact (ptrans (ps_trans h123 h4) h56).
Qed.

Fixpoint runPrefRounds (n : nat) (r : PrefRoundRes) : PrefRoundRes :=
  match n with
  | 0 => r
  | S n' =>
    match r with
    | prrOk k db Ls => runPrefRounds n' (stepPrefRoundCore k db Ls)
    | prrFail => prrFail
    end
  end.

Lemma runPrefRounds_sound (n : nat) :
  forall (k k' : N) (db db' m2 ke me a : nat) (Ls Ls' rest : list nat),
    runPrefRounds n (prrOk k db Ls) = prrOk k' db' Ls' ->
    denoteShift ke me (mkDef k (N.of_nat (m2 + 2)) (Ls ++ (a + db) :: rest)) -[ tm ]->*
    denoteShift ke me (mkDef k' (N.of_nat (m2 + 2)) (Ls' ++ (a + db') :: rest)).
Proof.
  induction n as [| n ih]; intros k k' db db' m2 ke me a Ls Ls' rest h.
  - cbn [runPrefRounds] in h. injection h as <- <- <-. apply evstep_refl.
  - cbn [runPrefRounds] in h.
    destruct (stepPrefRoundCore k db Ls) as [k1 db1 L1 |] eqn:hs; [| destruct n; discriminate h].
    exact (s_trans (p_to_s (stepPrefRoundCore_sound k k1 db db1 m2 ke me a Ls L1 rest hs))
                   (ih k1 k' db1 db' m2 ke me a L1 Ls' rest h)).
Qed.

Fixpoint eqNatList (xs ys : list nat) : bool :=
  match xs, ys with
  | [], [] => true
  | x :: xt, y :: yt => andb (Nat.eqb x y) (eqNatList xt yt)
  | _, _ => false
  end.

Lemma eqNatList_spec (xs : list nat) :
  forall (ys : list nat), eqNatList xs ys = true -> xs = ys.
Proof.
  induction xs as [| x xt ih]; intros [| y yt] h; try discriminate h.
  - reflexivity.
  - cbn [eqNatList] in h. apply Bool.andb_true_iff in h. destruct h as [h1 h2].
    apply Nat.eqb_eq in h1. subst y. f_equal. exact (ih yt h2).
Qed.

Definition checkMRRule (Ps Qs : list nat) (kEnd : N) (db nR : nat) : bool :=
  match nR with
  | 0 => false
  | S nR' =>
    match runPrefRounds (S nR') (prrOk 8%N 0 Ps) with
    | prrOk kOut dbOut Lout =>
      andb (N.eqb kOut kEnd) (andb (Nat.eqb dbOut db) (eqNatList Lout Qs))
    | prrFail => false
    end
  end.

Lemma checkMRRule_sound (Ps Qs : list nat) (kEnd : N) (db nR : nat)
    (h : checkMRRule Ps Qs kEnd db nR = true)
    (k m : N) (hk8 : (8 <=? k)%N = true) (hm2 : (2 <=? m)%N = true)
    (ke me a : nat) (rest : list nat) :
  denoteShift ke me (mkDef k m (Ps ++ a :: rest)) -[ tm ]->+
  denoteShift ke me (mkDef ((k - 8)%N + kEnd)%N m (Qs ++ (a + db) :: rest)).
Proof.
  destruct nR as [| nR']; [discriminate h |].
  unfold checkMRRule in h.
  remember (S nR') as sn eqn:hsn.
  destruct (runPrefRounds sn (prrOk 8%N 0 Ps)) as [kOut dbOut Lout |] eqn:hr; [| discriminate h].
  apply Bool.andb_true_iff in h. destruct h as [hk h2].
  apply Bool.andb_true_iff in h2. destruct h2 as [hdb hL].
  apply N.eqb_eq in hk. apply Nat.eqb_eq in hdb.
  pose proof (eqNatList_spec Lout Qs hL) as hLeq.
  subst kOut dbOut Lout sn.
  cbn [runPrefRounds] in hr.
  destruct (stepPrefRoundCore 8%N 0 Ps) as [k1 db1 L1 |] eqn:hs1.
  - pose proof (N_leb_to_nat 8%N k hk8) as hkn.
    pose proof (N_leb_to_nat 2%N m hm2) as hmn.
    set (k8 := N.to_nat k - 8).
    set (m2 := N.to_nat m - 2).
    pose proof (stepPrefRoundCore_sound 8%N k1 0 db1 m2 (k8 + ke) me a Ps L1 rest hs1) as hp1.
    pose proof (runPrefRounds_sound nR' k1 kEnd db1 db m2 (k8 + ke) me a L1 Qs rest hr) as hps.
    pose proof (ps_trans hp1 hps) as hall.
    unfold denoteShift in hall |- *. cbn [ds_k ds_m ds_def] in hall |- *.
    rewrite Nat2N.id, Nat.add_0_r in hall.
    replace (N.to_nat 8%N + (k8 + ke)) with (N.to_nat k + ke) in hall by (cbn; lia).
    replace (N.to_nat kEnd + (k8 + ke)) with (N.to_nat (k - 8 + kEnd)%N + ke) in hall
      by (rewrite N2Nat.inj_add, N2Nat.inj_sub; cbn; lia).
    replace ((m2 + 2) + me) with (N.to_nat m + me) in hall by lia.
    exact hall.
  - destruct nR'; discriminate hr.
Qed.

Inductive PTrie : Type :=
  | ptMiss
  | ptHit (Qs : list nat) (kEnd : N) (db nR : nat)
  | ptPop (sub : PTrie)
  | ptCase (t0 tS : PTrie).

Fixpoint checkPTrie (t : PTrie) (inElem : bool) (revP : list nat) (acc : nat) : bool :=
  match t with
  | ptMiss => true
  | ptHit Qs kEnd db nR =>
    if inElem then false else checkMRRule (rev revP) Qs kEnd db nR
  | ptPop sub =>
    if inElem then false else checkPTrie sub true revP 0
  | ptCase t0 tS =>
    if inElem then
      andb (checkPTrie t0 false (acc :: revP) 0) (checkPTrie tS true revP (S acc))
    else false
  end.

Inductive MRHit : Type :=
  | mhHit (Qs : list nat) (kEnd : N) (a db : nat) (rest : list nat)
  | mhMiss.

Fixpoint findPTrie (t : PTrie) (cur : nat) (Ls : list nat) : MRHit :=
  match t with
  | ptMiss => mhMiss
  | ptHit Qs kEnd db _ =>
    match Ls with
    | a :: rest => mhHit Qs kEnd a db rest
    | [] => mhMiss
    end
  | ptPop sub =>
    match Ls with
    | x :: rest => findPTrie sub x rest
    | [] => mhMiss
    end
  | ptCase t0 tS =>
    match cur with
    | 0 => findPTrie t0 0 Ls
    | S cur' => findPTrie tS cur' Ls
    end
  end.

Lemma findPTrie_sound (t : PTrie) :
  forall (inElem : bool) (revP : list nat) (acc cur : nat) (Ls : list nat)
         (Qs : list nat) (kEnd : N) (a db : nat) (rest : list nat),
    checkPTrie t inElem revP acc = true ->
    findPTrie t cur Ls = mhHit Qs kEnd a db rest ->
    exists Ps nR,
      (if inElem then rev revP ++ (acc + cur) :: Ls else rev revP ++ Ls) = Ps ++ a :: rest /\
      checkMRRule Ps Qs kEnd db nR = true.
Proof.
  induction t as [| Q0 k0 db0 nR0 | sub ih | t0 ih0 tS ihS];
    intros inElem revP acc cur Ls Qs kEnd a db rest hc hf.
  - discriminate hf.
  - destruct inElem; [discriminate hc |].
    cbn [findPTrie] in hf. destruct Ls as [| a0 rest0]; [discriminate hf |].
    injection hf as <- <- <- <- <-.
    exists (rev revP), nR0. exact (conj eq_refl hc).
  - destruct inElem; [discriminate hc |].
    cbn [findPTrie] in hf. destruct Ls as [| x rest0]; [discriminate hf |].
    exact (ih true revP 0 x rest0 Qs kEnd a db rest hc hf).
  - destruct inElem; [| discriminate hc].
    cbn [checkPTrie] in hc. apply Bool.andb_true_iff in hc. destruct hc as [hc0 hcS].
    cbn [findPTrie] in hf. destruct cur as [| cur'].
    + destruct (ih0 false (acc :: revP) 0 0 Ls Qs kEnd a db rest hc0 hf)
        as [Ps [nR [heq hrule]]].
      cbn [rev] in heq. rewrite <- app_assoc in heq. cbn [app] in heq.
      rewrite Nat.add_0_r.
      exists Ps, nR. exact (conj heq hrule).
    + destruct (ihS true revP (S acc) cur' Ls Qs kEnd a db rest hcS hf)
        as [Ps [nR [heq hrule]]].
      replace (acc + S cur') with (S acc + cur') by lia.
      exists Ps, nR. exact (conj heq hrule).
Qed.

Definition stepMacroCore (tbl : PTrie) (rld : list RElem) (k m : N) (def_ : list nat) : RoundRes :=
  if andb (8 <=? k)%N (2 <=? m)%N then
    match findPTrie tbl 0 def_ with
    | mhHit Qs kEnd a db rest =>
      rrOk ((k - 8)%N + kEnd)%N m (Qs ++ (a + db) :: rest)
    | mhMiss => stepRoundCore rld k m def_
    end
  else stepRoundCore rld k m def_.

Lemma stepMacroCore_sound (tbl : PTrie) (htbl : checkPTrie tbl false [] 0 = true)
    (k m k' m' : N) (def_ def_' : list nat)
    (h : stepMacroCore tbl RLdETailRC k m def_ = rrOk k' m' def_') (ke me : nat) :
  denoteShift ke me (mkDef k m def_) -[ tm ]->+ denoteShift ke me (mkDef k' m' def_').
Proof.
  unfold stepMacroCore in h.
  destruct ((8 <=? k)%N) eqn:hk8; [| exact (stepRoundCore_sound k m k' m' def_ def_' h ke me)].
  destruct ((2 <=? m)%N) eqn:hm2; [| exact (stepRoundCore_sound k m k' m' def_ def_' h ke me)].
  cbn [andb] in h.
  destruct (findPTrie tbl 0 def_) as [Qs kEnd a db rest |] eqn:hf.
  - injection h as <- <- <-.
    destruct (findPTrie_sound tbl false [] 0 0 def_ Qs kEnd a db rest htbl hf)
      as [Ps [nR [hdef hrule]]].
    cbn [rev app] in hdef. subst def_.
    exact (checkMRRule_sound Ps Qs kEnd db nR hrule k m hk8 hm2 ke me a rest).
  - exact (stepRoundCore_sound k m k' m' def_ def_' h ke me).
Qed.

Definition stepMacro (tbl : PTrie) (rld : list RElem) (r : RoundRes) : RoundRes :=
  match r with
  | rrOk k m def_ => stepMacroCore tbl rld k m def_
  | rrFail => rrFail
  end.

Definition runMacroPos (tbl : PTrie) (rld : list RElem) (p : positive) (r : RoundRes) : RoundRes :=
  iter_pos p (stepMacro tbl rld) r.

Lemma iter_pos_macro_fail (tbl : PTrie) (p : positive) :
  iter_pos p (stepMacro tbl RLdETailRC) rrFail = rrFail.
Proof.
  induction p as [q ih | q ih |]; cbn [iter_pos]; rewrite ?ih; reflexivity.
Qed.

Lemma runMacroPos_sound (tbl : PTrie) (htbl : checkPTrie tbl false [] 0 = true) (p : positive) :
  forall (k m k' m' : N) (d d' : list nat) (ke me : nat),
    runMacroPos tbl RLdETailRC p (rrOk k m d) = rrOk k' m' d' ->
    denoteShift ke me (mkDef k m d) -[ tm ]->+ denoteShift ke me (mkDef k' m' d').
Proof.
  unfold runMacroPos.
  induction p as [q ih | q ih |]; intros k m k' m' d d' ke me h; cbn [iter_pos] in h.
  - destruct (iter_pos q (stepMacro tbl RLdETailRC) (rrOk k m d)) as [k1 m1 d1 |] eqn:h1.
    + destruct (iter_pos q (stepMacro tbl RLdETailRC) (rrOk k1 m1 d1)) as [k2 m2 d2 |] eqn:h2.
      * exact (ptrans (ptrans (ih k m k1 m1 d d1 ke me h1) (ih k1 m1 k2 m2 d1 d2 ke me h2))
                      (stepMacroCore_sound tbl htbl k2 m2 k' m' d2 d' h ke me)).
      * discriminate h.
    + rewrite iter_pos_macro_fail in h. discriminate h.
  - destruct (iter_pos q (stepMacro tbl RLdETailRC) (rrOk k m d)) as [k1 m1 d1 |] eqn:h1.
    + exact (ptrans (ih k m k1 m1 d d1 ke me h1) (ih k1 m1 k' m' d1 d' ke me h)).
    + rewrite iter_pos_macro_fail in h. discriminate h.
  - exact (stepMacroCore_sound tbl htbl k m k' m' d d' h ke me).
Qed.

(* ========================================================================== *)
(* Section 8: Multi-Round PTrie Data, Orbit Certificates, & Non-Halting       *)
(* ========================================================================== *)

Definition ptSub_0 : PTrie :=
  (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;7] 8%N 5 4) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss
  (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;7;4;4;2;5;3] 8%N 2 4) ptMiss))))) ptMiss))) ptMiss))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;6;6;4;6;2;3;7;4;4;2;1;1;1] 8%N 1 4) ptMiss))))))))))))))))) ptMiss))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase
  ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;7;9;3;1;2;1;1] 8%N 1 4) ptMiss)))))) ptMiss))))) ptMiss)))))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase
  ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;7;11;1;1;2;1] 8%N 3 4) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;7;11;1;1;2;1;4;1] 8%N 1 4) ptMiss))))) (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;3;1;1;3;2;1;4;1;2;1] 8%N 4 5)
  ptMiss)))))))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;7;11;1;1;1;2;1;2;2;1] 8%N 3 4) ptMiss))))) ptMiss)))
  ptMiss)))) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;7;11;1;1;1;2;2;1;1] 8%N 5 4) ptMiss)))) ptMiss))))) ptMiss)))) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase
  ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;8;6;4;9;6;4] 9%N 3 10) ptMiss)))) ptMiss)))))))) ptMiss)))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss
  (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;7;11;1;1;1;2;2;1;3;1] 8%N 1 4) ptMiss))))) (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;7;11;1;1;1;2;2;1;2] 8%N 1 4) ptMiss))))))))))) ptMiss)))))) (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;7;11;1;1]
  8%N 3 4) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;7;11;1;1;8] 8%N 2 4) ptMiss))))) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;6;6;4;4;8;5;3;1;1;3;2;1;4;1;5;1] 8%N 1 5) ptMiss))))) (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;3;1;1;3;2;1;4;1;4] 8%N 1 5) ptMiss))))))))))) ptMiss))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;6;6;4;6;2;3;7;11;1;4] 8%N 2 4) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;7;11;1;4;2;2;2;1] 8%N 1 4) ptMiss))))) ptMiss))))
  ptMiss)))))))))) ptMiss))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;7;11;6;3] 8%N 2 4) ptMiss))))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;7;11;8] 8%N 2 4) ptMiss)))))
  ptMiss))) (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;7;11;2] 8%N 1 4) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;7;11;7] 8%N 2 4) ptMiss))))) ptMiss))))))))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss
  (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;7;6;5;3] 8%N 2 4) ptMiss))))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;6;6;4;6;2;3;7;6;7;1;1;2;1] 8%N 3 4) ptMiss))))) ptMiss))) ptMiss)))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;7;6;10;3] 8%N 2 4) ptMiss)))) ptMiss))))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase
  ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;7;6;7;3;1] 8%N 1 4) ptMiss))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;7;6;7;7] 8%N 2 4) ptMiss))))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;7;6;7;2;1] 8%N 1 4)
  ptMiss))))))))))) ptMiss))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;7;6;1;5;3] 8%N 2 4) ptMiss))))) (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;6;6;4;6;2;3;7;6;1;7] 8%N 2 4) (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;7;6;1;7;2] 8%N 1 4) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;6;6;4;6;2;3;7;6;1;7;2;5;3] 8%N 2 4) ptMiss))))) ptMiss))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;7;6;1;7;2;2;1] 8%N 1 4) ptMiss))))) ptMiss)))))))))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;7;6;1;2;1] 8%N 1 4) ptMiss))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss
  (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;7;6;1;4;1;3] 8%N 2 4) ptMiss))))) ptMiss))) ptMiss))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase
  ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;7;6;1;1;4;3] 8%N 2 4) ptMiss))))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;7;6;1;1;6] 8%N 2 4) ptMiss))))) ptMiss)))))))))))) (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;7;5] 8%N 1 4) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase
  ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;3;1;1;3;1;2;3;6] 8%N 2 5) ptMiss))))) ptMiss))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;7;10;3;1] 8%N 1 4)
  ptMiss))))) (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;7;10;2] 8%N 1 4) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;7;10;2;6] 8%N 2 4) ptMiss))))) (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;6;6;4;6;2;3;7;10;2;1;1] 8%N 1 4) ptMiss)))))))))))))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;7;5;1] 8%N 1 4) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss
  (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;7;5;1;2;2;7] 8%N 2 4) ptMiss))))) ptMiss))) ptMiss)))) (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;7;5;1;2;1] 8%N 1 4) ptMiss))))) (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;7;5;1;1] 8%N 1 4) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase
  (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;4;3;1;3;5;2] 9%N 3 6) ptMiss))))) ptMiss)))))))))))))))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase
  ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;7;4;1;3] 8%N 1 4) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;6;6;4;6;2;3;7;4;1;6;3;1;2;1] 8%N 1 4) ptMiss))) ptMiss))))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;7;4;1;6;3;2] 8%N 1 4) ptMiss)))))))) ptMiss))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;6;6;4;6;2;3;7;4;1;3;6] 8%N 2 4) ptMiss))))) ptMiss))))))))))) ptMiss))))))))).

Definition ptSub_1 : PTrie :=
  (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop
  (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;1;7;4;5;3;2;4] 8%N 6 4) ptMiss))))) ptMiss))) ptMiss))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;6;6;4;6;2;3;1;7;4;5;8;2] 8%N 4 4) ptMiss))))))))))) ptMiss))) ptMiss)))) ptMiss))) ptMiss))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss
  (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;1;7;8;1;2;2;1;1;1] 8%N 1 4) ptMiss))))))))) ptMiss))))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;6;6;4;6;2;3;1;7;8;1;8] 8%N 2 4) ptMiss))))) ptMiss))))))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;1;7;7;4] 8%N 2 4) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase
  ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;1;7;7;4;3;2;1] 8%N 1 4) ptMiss))))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;3;1;2;1;6;3;1;2;1;4] 8%N 1 5) ptMiss))))) ptMiss))))))) ptMiss)))))) (ptCase (ptPop (ptCase
  ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;1;7;7;2;7;1;1] 8%N 5 4) ptMiss))))
  ptMiss))))))))))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;6;6;4;6;2;3;1;7;7;2;2;1;3;1;6] 8%N 2 4) ptMiss))))) ptMiss))))))))) ptMiss)))))))))) ptMiss)))))) (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;1;7] 8%N 9 4) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;6;6;4;6;2;3;1;7;9;1;1] 8%N 1 4) ptMiss)))))))))))))) ptMiss))))).

Definition ptSub_2 : PTrie :=
  (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss
  (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;7;2;1;3;1;4;5] 9%N 9 11) ptMiss))))) ptMiss))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;1;6;1;7;1;2;3;3] 8%N 3 4) (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;6;6;4;6;2;3;1;6;1;7;1;2;3;3;3] 8%N 1 4) ptMiss)))))))) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;10;4;4;1;2;1;4;2;1;1] 8%N 1 2) ptMiss)))))))) (ptCase (ptHit [1;1;2;2;6;1;1;3;10;4;4;1;2;1;4;1]
  8%N 1 2) ptMiss))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;10;4;4;1;2;1;8] 8%N 2 2) ptMiss))))) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;10;4;4;1;2;1;3;2;1] 8%N 1 2) ptMiss)))))
  (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;1;6;1;7;1;2;3;2;1] 8%N 3 4) ptMiss))))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;10;4;4;1;2;1;3;1;1] 8%N 1 2) ptMiss))))))))))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase
  ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;10;4;4;1;2;1;4] 8%N 1 2) ptMiss))))))))))) ptMiss))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase
  (ptHit [1;1;2;2;6;1;1;3;10;4;4;1;2;1;2;1] 8%N 3 2) ptMiss)))) ptMiss))))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;6;1;1;3;10;4;4;1;2;2;1;7] 8%N 4 2) ptMiss))))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;10;4;4;1;2;2;1;2;1] 8%N 3 2) ptMiss))))) ptMiss))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;6;1;1;3;10;4;4;1;2;2;2;6] 8%N 4 2) ptMiss))))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;10;4;4;1;2;2;2;1;1] 8%N 3 2) ptMiss))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;10;4;4;1;2;2;5;3] 8%N 2 2) ptMiss)))) ptMiss))))))))))))))
  (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;10;4;4;1;3] 8%N 1 2) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;10;4;4;1;6;3;3;1]
  8%N 1 2) ptMiss))))) ptMiss))))))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;10;4;4;1;8;3;1] 8%N 1 2) ptMiss))))) (ptCase (ptHit [1;1;2;2;6;1;1;3;10;4;4;1;8;2] 8%N 1 2) (ptCase ptMiss (ptCase (ptPop
  (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;10;4;4;1;8;2;2;1] 8%N 1 2) (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;10;4;4;1;8;2;2;1;1] 8%N 1 2) ptMiss)))))))) ptMiss)))))))))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase
  ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;10;4;4;1;3;1;2;1;1] 8%N 1 2) ptMiss)))))))) ptMiss)))))))))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss
  (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;10;4;4;1;1;2;2;1] 8%N 2 2) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;10;4;4;1;1;2;2;1;3;1] 8%N 1 2) ptMiss))))) ptMiss)))))))) ptMiss))))) ptMiss))) (ptCase
  ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;10;4;4;1] 8%N 4 2) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;10;4;4;1;3;2;1] 8%N 1 2) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;6;1;1;3;10;4;4;1;3;2;6] 8%N 2 2) ptMiss))))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;10;4;4;1;3;2;1;1] 8%N 1 2) ptMiss)))))) ptMiss))))) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;10;4;4;1;5;1] 8%N 1 2) (ptCase ptMiss (ptCase ptMiss
  (ptCase (ptHit [1;1;2;2;6;1;1;3;10;4;4;1;5;1;1] 8%N 1 2) ptMiss)))))))) (ptCase (ptHit [1;1;2;2;6;1;1;3;10;4;4;1;4] 8%N 1 2) ptMiss))))))))))) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;6;6;4;6;2;3;1;6;4;3] 8%N 9 4) ptMiss))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase
  ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;1;6;4;1;2;5;3;3;1] 8%N 3 4) ptMiss))))) ptMiss))) ptMiss))))))))))) ptMiss)))))))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;6;6;4;6;2;3;1;6;1;2;1;2;3;1] 8%N 1 4) ptMiss))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;4;9;4;1;1;7;2;1] 9%N 3 6)
  ptMiss))))) ptMiss))) ptMiss))) ptMiss)))))))))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;10;4;5;4] 8%N 1 2) ptMiss))))) ptMiss))))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase
  (ptHit [1;1;2;2;6;6;4;6;2;3;1;7;12] 8%N 4 4) ptMiss)))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;1;7;12;4] 8%N 3 4) (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;3;1;2;1;6;2;6;1]
  8%N 2 5) ptMiss)))))))) ptMiss))))))))) ptMiss))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;6;6;4;4;8;5;3;1;2;1;1;6;6;1] 8%N 5 5) ptMiss))))) ptMiss))) ptMiss))) ptMiss))) ptMiss))) ptMiss))) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;6;6;4;6;2;3;4;3;1;2;1;2;1] 9%N 3 10) (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;4;3;1;2;1;2;1;3] 9%N 1 10) ptMiss)))))))) ptMiss)))) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase
  ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;3;1;2;1;6;8;3;4;4;2] 8%N 1 5) ptMiss))))) ptMiss))))))) ptMiss))) ptMiss)))
  ptMiss))) ptMiss)))))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;1;7;5;4;2;1;3] 8%N 1 4) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;6;6;4;6;2;3;1;7;5;4;2;1;8] 8%N 2 4) ptMiss))))) ptMiss))))))))) ptMiss))) (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;1;7;5;4] 8%N 3 4) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;1;7;5;4;2;4] 8%N 2 4) (ptCase
  ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;1;7;5;4;2;4;2] 8%N 1 4) ptMiss)))))))) ptMiss))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;1;7;5;4;9] 8%N 2 4) ptMiss))))) (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;6;6;4;6;2;3;1;7;5;4;4;1] 8%N 1 4) ptMiss))))) (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;1;7;5;4;3] 8%N 1 4) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;1;7;5;4;8] 8%N 2 4) ptMiss))))) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss
  (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;1;7;5;4;3;2;1] 8%N 1 4) ptMiss))))) (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;4;3;1;2;1;2;1] 9%N 3 10) (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;4;3;1;2;1;2;1;3] 9%N 1 10) ptMiss)))))))))))))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss
  (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase
  (ptHit [1;1;2;2;6;1;1;3;7;1;4;5;7;1;7] 9%N 5 8) ptMiss))))) ptMiss)))))) ptMiss))) ptMiss))))) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;7;1;4;5;8] 9%N 3 8) ptMiss))))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;1;7;5;4;1;1]
  8%N 4 4) ptMiss))))))) ptMiss))))) ptMiss)))))))))).

Definition ptSub_3 : PTrie :=
  (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss
  (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;7;9;1;4;1;1] 8%N 4 5) ptMiss))))) ptMiss)))) ptMiss))))) ptMiss)))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss
  (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;7;9;4;1] 8%N 1 5) ptMiss))))) (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;7;9;3] 8%N 1 5) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss
  (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;7;9;3;5;3;1;4] 8%N 2 5) ptMiss))))) ptMiss))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;7;9;3;5;3;2] 8%N 1 5) ptMiss)))))))) ptMiss))) ptMiss))) ptMiss)))))) (ptCase ptMiss (ptCase ptMiss
  (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;3;1;2;6;3;2;4;1] 9%N 7 6) ptMiss))))) ptMiss))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;7;9;8] 8%N
  4 5) ptMiss))))) ptMiss))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;3;1;2;6;3;2;3] 9%N 3 6) ptMiss)))) ptMiss)))))))))))))) ptMiss))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss
  (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;5;1;1;3;2;4;1;4;1;1] 8%N 1 1) ptMiss)))))))))))))))) ptMiss)))))))) (ptCase ptMiss (ptCase (ptPop (ptCase
  ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;5;1;3;2;3;4;2;1;2] 8%N 1 1) ptMiss))))) (ptCase ptMiss
  (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;1;2;1;1;10;1;1;4;1] 8%N 5 2) ptMiss))))) ptMiss))) ptMiss))) ptMiss))) ptMiss))))))))) ptMiss))) ptMiss))))) (ptCase
  (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;1;5;1;3;2;7;3;5;1] 8%N 4 1) ptMiss))))))) ptMiss))))) ptMiss)))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;2;2;1;1;5;5;4;2] 8%N 1 4)
  ptMiss)))))))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;2;2;1;1;5;5;2;1;1] 8%N 5 4) ptMiss))))) ptMiss))) ptMiss))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase
  ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;2;2;1;1;5;5;2;1;2] 8%N 1 4) (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;2;2;1;1;5;5;2;1;2;1] 8%N 1 4) ptMiss)))))))) ptMiss))))))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;6;6;4;4;8;7;1;2;3;3;1;1;2] 8%N 1 5) (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;2;3;3;1;1;2;1] 8%N 1 5) ptMiss))))))))))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase
  (ptHit [1;1;2;2;6;6;4;4;8;7;1;2;3;3;1;1;3;1] 8%N 1 5) ptMiss))) ptMiss))))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;2;2;1;1;5;7] 8%N 1 4) ptMiss)))))))))) ptMiss))))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop
  (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;1;5;1;3;2;4;2;1;1;4;2;4;1] 8%N 1 1) ptMiss))))) ptMiss))))))) ptMiss))))))))) (ptCase (ptHit [1;1;2;2;1;5;1;3;2;4;2;1] 8%N 3 1) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;1;5;1;3;2;4;2;1;2;4;2] 8%N 1 1) ptMiss)))))))) ptMiss))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;5;1;3;2;4;2;1;3] 8%N 1 1) ptMiss)))))))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;1;5;1;3;2;4;1;2;1;2] 8%N 3 1) ptMiss))))) ptMiss))) ptMiss))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;5;1;3;2;4;1;4;2;3] 8%N 1 1)
  ptMiss)))))))) ptMiss))))))))) (ptCase (ptHit [1;1;2;2;1;5;1;3;2;4] 8%N 3 1) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase
  ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;5;1;3;2;4;3;2;2;2;12;2] 8%N 3 1) ptMiss))))) ptMiss)))))) ptMiss)))) (ptCase ptMiss
  (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;5;1;3;2;4;3;2;2;2;2;1;1] 8%N 1 1) ptMiss)))))))) ptMiss)))) ptMiss)))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;1;5;1;3;2;4;3;2;1;6] 8%N 2 1) ptMiss))))) ptMiss))))))))) ptMiss))))))))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss
  (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;5;1;3;2;3;2;1;2;1;4;2] 8%N 3 1) ptMiss))))) ptMiss))))))))) ptMiss))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase
  (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;5;1;3;2;3;2;1;2;4;1] 8%N 3 1) ptMiss))))) ptMiss))) ptMiss))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;5;1;3;2;3;2;1;2;3] 8%N 3 1) (ptCase ptMiss (ptCase ptMiss
  (ptCase (ptHit [1;1;2;2;1;5;1;3;2;3;2;1;2;3;3] 8%N 1 1) ptMiss)))))))) ptMiss))))))))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;1;2;1;1;10;2;1] 8%N 3 2)
  (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;2;3;3;1;1;2;1;4] 8%N 1 5) ptMiss))))))))) ptMiss))))) ptMiss))) ptMiss)))))))))))))))).

Definition ptSub_4 : PTrie :=
  (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;6;6;4;6;2;3;4;1;3;1;1;3] 8%N 6 4) ptMiss))))) ptMiss))) ptMiss)))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase
  ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;4;1;3;8;3;1] 8%N 8 4) ptMiss))))) ptMiss)))))) ptMiss)))) ptMiss))) ptMiss)))))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase
  ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;7;1;1;2;2;1;5;1;3] 8%N 1 2) ptMiss)))))))) ptMiss))) ptMiss)))) ptMiss))) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss
  (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;9;8;1;5;1] 9%N 3 11) ptMiss))))) ptMiss))) ptMiss))) (ptCase
  ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;9;8;1;4] 9%N 3 11) ptMiss))))) ptMiss))))))))))) ptMiss))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase
  ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;4;1;3;1;1;7;2;1;2;1] 8%N 3 4) ptMiss))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss
  (ptCase (ptHit [1;1;2;1;2;4;8;1;1;3;2;7;2] 9%N 3 6) ptMiss))) ptMiss))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;4;1;3;1;1;7;2;7;2] 8%N 1 4) ptMiss))))))) ptMiss))))))))))) ptMiss))))))
  ptMiss)))))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;7;1;1;2;2;1;2;7] 8%N 2 2) (ptCase ptMiss
  (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;7;1;1;2;2;1;2;7;2] 8%N 1 2) ptMiss)))))))) ptMiss))) ptMiss)))) ptMiss)))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;7;1;1;2;2;1] 8%N 2 2) ptMiss)))))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss
  (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;7;1;1;7;1;1;4;2] 8%N 3 2) ptMiss))))) ptMiss))) ptMiss))))))))) ptMiss))) (ptCase ptMiss (ptCase
  ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;4;1;6;3;1;4] 8%N 7 4) ptMiss))) ptMiss))) (ptCase ptMiss (ptCase (ptPop
  (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;4;1;6;3;1;4] 8%N 8 4) ptMiss))))) ptMiss)))))) ptMiss))))) ptMiss)))))))))) ptMiss))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase
  ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;4;3;4;3] 8%N 2 4) ptMiss))))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;4;3;6] 8%N 2 4) ptMiss))))) ptMiss))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;7;1;4] 8%N 1 2) ptMiss)))))))))).

Definition ptSub_5 : PTrie :=
  (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss
  (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;7;2;1;7;7;3] 8%N 3 5) ptMiss))))) ptMiss))) ptMiss)))) ptMiss))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptHit
  [1;1;2;1;3;1;2;3;3;1;2;4;1;1] 9%N 6 6) ptMiss))) ptMiss))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss
  (ptCase ptMiss (ptCase (ptHit [1;1;2;1;3;1;2;3;3;1;2;4;8;5;1;4] 9%N 1 6) ptMiss)))))))))) ptMiss))))) ptMiss))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss
  (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;7;2;1;5;3;1;1;2;4;8;1] 8%N 1 5) ptMiss))))) ptMiss))))))) ptMiss))))))))))))))) ptMiss))) ptMiss)))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase
  ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;7;1;1;2;1;2;4;1;4;5;2;1] 9%N 1 7) ptMiss))))) ptMiss)))))))) ptMiss))))) ptMiss))) (ptCase ptMiss
  (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;7;2;1;7] 8%N 3 5) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;7;2;1;7;2;2;1] 8%N 1 5) ptMiss))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase
  (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;7;2;1;7;2;2;7] 8%N 2 5) ptMiss)))) ptMiss))))))))))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;6;6;4;4;8;7;7;2;1;7;3;2;2;1] 8%N 1 5) ptMiss))))) ptMiss)))) ptMiss))))))))))))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase
  (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;3;1;2;3;3;1;4;1;1;5;1] 9%N 1 6) ptMiss))))) ptMiss)))) ptMiss))))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop
  (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;3;1;1;4;2;2;7;2;1;2] 9%N 3 11) ptMiss))))) ptMiss))) ptMiss))) ptMiss)))))) ptMiss)))))))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss
  (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;3;1;1;4;2;2;7;2;8] 9%N 2 11)
  ptMiss))))) ptMiss))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;3;1;1;4;2;2;7;2;2;1;2;1] 9%N 1 11) ptMiss))))) ptMiss)))))))))) (ptCase ptMiss (ptCase ptMiss (ptCase
  ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;4;3;1;2;1;2;4;8;1;3] 10%N 1 12) ptMiss)))))))) ptMiss))))))))) (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;7;2;1;3;2;1;5] 8%N 1 5) (ptCase ptMiss (ptCase
  ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;7;2;1;3;2;1;5;1] 8%N 1 5) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;7;2;1;3;2;1;5;1;2;1] 8%N 1 5) ptMiss))))) ptMiss)))))))))))) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase
  ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;7;2;1;3;1;4] 8%N 5 5) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;7;2;1;3;1;4;9;3] 8%N 2 5) ptMiss))))) ptMiss))) (ptCase (ptPop
  (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;7;2;1;3;1;4;6;7] 8%N 2 5) ptMiss))))) ptMiss))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss
  (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;7;2;1;3;1;4;6;1;2;1;1] 8%N 1 5) (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;7;2;1;3;1;4;6;1;2;1;1;1] 8%N 1 5) ptMiss))))))))))) ptMiss))))))) (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;7;2;1;3;1;4;5] 8%N 1 5) (ptCase ptMiss (ptCase ptMiss (ptCase
  ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;7;2;1;3;1;4;5;1;2;1] 8%N 1 5) ptMiss))))) ptMiss))))))))))))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase
  (ptHit [1;1;2;2;1;7;1;1;2;1;2;4;4;1] 9%N 7 7) ptMiss)))) ptMiss)))))))))))))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase
  (ptHit [1;1;2;2;6;6;4;4;8;7;7;2;1;3;2;1;1;4] 8%N 4 5) ptMiss))))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;4;1;7;8;8] 8%N 4 2) ptMiss))))) ptMiss))) ptMiss))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase
  ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;4;1;7;8;1;1;2;1] 8%N 3 2) ptMiss))))) ptMiss))) (ptCase (ptHit [1;1;2;2;6;1;1;3;4;1;7;8;1;1] 8%N 3 2) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;7;1;1;2;1;2;4;4;1;4] 9%N 1 7) ptMiss)))))))))) (ptCase
  ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;7;1;1;2;1;2;4;7;4;1] 9%N 5 7) (ptCase ptMiss (ptCase ptMiss (ptCase
  (ptHit [1;1;2;2;1;7;1;1;2;1;2;4;7;4;1;5] 9%N 1 7) ptMiss))))))) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;3;1;1;4;2;2;1;1;2;1;1] 9%N 6 11) ptMiss))))) ptMiss))))))))) ptMiss)))))))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop
  (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;4;1;7;8;1;2;3;4;1] 8%N 1 2) ptMiss))))))))))) (ptCase ptMiss (ptCase
  (ptHit [1;1;2;2;6;1;1;3;4;1;7;8;1;4] 8%N 4 2) ptMiss))))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;4;1;7;8;1;2;1;2] 8%N 3 2) ptMiss))))) ptMiss))) ptMiss)))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;4;1;7;8;2]
  8%N 3 2) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;4;1;7;8;2;2;4] 8%N 2 2) ptMiss))))) ptMiss))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;7;2;1;3;2;2;1] 8%N 2 5) ptMiss)))))))) (ptCase ptMiss (ptCase ptMiss
  (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;7;2;1;3;4;2] 8%N 3 5) ptMiss))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss
  (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;7;1;1;2;1;2;4;2;1;4;4;2;1] 9%N 1 7) ptMiss))))))))))) ptMiss))) ptMiss))))) ptMiss)))))))))))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase
  (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss
  (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;7;2;1;4;2;1;2;1;3;1;1;1] 8%N 1 5) ptMiss)))))))))))))) ptMiss))))) ptMiss))) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss
  (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;3;1;2;3;3;1;1;4;1;1;2;2;2;2;1] 9%N 3 6) ptMiss))))) ptMiss))) (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;6;6;4;4;8;7;7;2;1;4;2;1;9;7] 8%N 2 5) ptMiss))))) (ptCase ptMiss (ptCase (ptHit [1;1;2;1;3;1;2;3;3;1;1;4;1;1;2;2;1] 9%N 2 6) ptMiss))))))))))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;7;2;1;4;2;1;4;1;1] 8%N 1 5) ptMiss)))))))) (ptCase
  ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;7;2;1;4;2;1;3;7] 8%N 2 5) ptMiss))))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;7;2;1;4;2;1;3;2;1] 8%N 1 5) ptMiss))))) ptMiss))))))) (ptCase
  ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;7;2;1;4;2;1;2;4;7] 8%N 2 5) ptMiss)))
  ptMiss))))) ptMiss))) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;7;2;1;4;2;1;2;2;3;2;1] 8%N 1 5) ptMiss)))))))))) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase
  ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;7;2;1;4;2;1;2;4;2;9] 8%N 2 5) ptMiss))))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;7;2;1;4;2;1;2;4;2;4;1] 8%N 1 5)
  ptMiss))))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;7;2;1;4;2;1;2;4;2;3;1;1] 8%N 1 5) ptMiss)))))))))))))) ptMiss))))))))) (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;7;2;1;4;2;1] 8%N 4 5) (ptCase ptMiss (ptCase ptMiss
  (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;7;2;1;4;2;1;4] 8%N 1 5) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;7;2;1;4;2;1;4;6] 8%N 2 5) ptMiss))))) ptMiss))))))))))))))) (ptCase (ptPop (ptCase ptMiss (ptCase
  ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;3;1;2;3;3;1;2;4;2;8;3] 9%N
  1 6) ptMiss))))) ptMiss))) ptMiss)))) ptMiss)))))))) ptMiss)))) ptMiss)))) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase
  ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;7;2;1;7;7;8] 8%N 3 5) ptMiss)))))))) ptMiss))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase
  ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;7;2;1;7;7;3;3] 8%N 3 5) ptMiss))))) ptMiss))))))))) ptMiss)))))))))) ptMiss)))) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;4;1;7;4;2] 8%N 1 2) ptMiss))))) ptMiss))))))).

Definition ptSub_6 : PTrie :=
  (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;6;1;1;3;4;2;1;1;4;1;4;1;5] 8%N 1 2) ptMiss)))))))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;8;6;2;2;1;4] 8%N 1 5) ptMiss)))))))) ptMiss))) (ptCase ptMiss
  (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;4;2;1;1;4;1;8;8] 8%N 2 2) ptMiss)))) ptMiss))))) ptMiss))))))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase
  ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;8;6;1;1;3;2;1;4] 8%N 1 5) ptMiss)))))))) ptMiss))) ptMiss)))) (ptCase ptMiss (ptCase ptMiss (ptCase
  ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;4;2;1;1;4;1;2;1;2;1] 8%N 4 2) ptMiss)))))))) ptMiss))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;6;6;4;4;8;7;1;1;8;6;1;1;5;1] 8%N 1 5) ptMiss))) ptMiss))))) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;4;2;1;1;4;1;2;1;5;1] 8%N 1 2) ptMiss))))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss
  (ptCase (ptHit [1;1;2;2;6;1;1;3;4;2;1;1;4;1;2;1;4;2;1] 8%N 1 2) ptMiss))))) ptMiss))))))))))))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase
  (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;8;1;4;4;1;1;5;2;1] 8%N 2 5) ptMiss))))) ptMiss))))))) ptMiss))) ptMiss)))) (ptCase (ptPop (ptCase ptMiss (ptCase
  (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;8;1;4;4;1;6] 8%N 2 5) (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;8;1;4;4;1;6;2] 8%N 1 5) ptMiss)))))) ptMiss))) ptMiss))) ptMiss)))))))) ptMiss)))))) (ptCase (ptPop (ptCase ptMiss
  (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;4;2;1;1;4;1;2;1;2;1] 8%N 3 2) ptMiss)))) ptMiss))))) ptMiss)))) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase
  ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;6;1;1;3;4;2;1;1;4;1;4;6;3;1;1;1] 8%N 1 2) ptMiss))))))))))) ptMiss))))))) ptMiss)))))) (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;8;6] 8%N 3 5) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase
  ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;2;1;8;6;4;1;4;1] 9%N 1 6) ptMiss))))) ptMiss))))))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;4;2;1;1;4;1;8;2] 8%N 1 2) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss
  (ptCase (ptHit [1;1;2;2;6;1;1;3;4;2;1;1;4;1;8;7] 8%N 2 2) ptMiss))))) ptMiss))))))))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;8;6;3] 8%N 1 5) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss
  (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;8;6;3;2;2;1;1] 8%N 1 5) ptMiss)))))))) ptMiss)))) ptMiss)))))))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;8;6;3] 8%N 3 5)
  ptMiss))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;4;2;1;1;4;1;2;4;2] 8%N 1 2) ptMiss))))))) ptMiss))))) (ptCase (ptHit [1;1;2;2;6;1;1;3;4;2;1;1;4;1] 8%N 4 2) (ptCase (ptPop (ptCase ptMiss (ptCase
  ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;8;6;4;1] 8%N 1 5) (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;8;6;4;1;1] 8%N 1 5) ptMiss)))))) ptMiss))))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;4;2;1;1;4;1;4] 8%N 1 2)
  ptMiss))))))))))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase
  ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;4;2;6;4;2;1;1;5;2;1] 8%N 1 2) ptMiss))))) ptMiss))) ptMiss)))) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;6;1;1;3;4;2;6;4;2;1;2;4;1;2] 8%N 1 2) ptMiss))))))))))) ptMiss))))))))) ptMiss)))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase
  (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;13;2;14;7;4] 8%N 1 4) ptMiss)))))))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase
  ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;13;2;14;2;1;2;1;3] 8%N 1 4) ptMiss)))))))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;13;2;14;2;1;1;4;1;1] 8%N 3 4)
  ptMiss)))) ptMiss))))) ptMiss))))))) ptMiss)))) ptMiss)))))) ptMiss))))) ptMiss)))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop
  (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;11;1;3;7;2;5;2] 8%N 1 4) ptMiss))))) ptMiss))))))) ptMiss))) ptMiss))) ptMiss))) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss
  (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;6;2;4;5;3;7] 8%N 2 5) ptMiss))))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;6;2;4;5;3;2;1] 8%N 1 5) ptMiss)))))))) (ptCase ptMiss (ptCase ptMiss
  (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;6;2;4;5;3;8] 8%N 2 5) ptMiss))))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;6;2;4;5;3;3;1] 8%N 1 5) ptMiss))))))))))))) ptMiss)))))
  ptMiss))))))).

Definition ptSub_7 : PTrie :=
  (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;4;2;1;2;1;2;1] 8%N 5 2) ptMiss))))) ptMiss))) (ptCase ptMiss (ptCase (ptPop
  (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;4;2;1;2;1;2;2;1] 8%N 1 2) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss
  (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;4;2;1;2;1;2;2;1;5;1;3;2;1] 8%N 1 2) ptMiss))))))))))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;7;5;1;2;1;4] 9%N 6 10) ptMiss))))) ptMiss))) (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;6;1;1;3;4;2;1;2;1;2;2;1;2;1] 8%N 1 2) (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;4;2;1;2;1;2;2;1;2;1;1] 8%N 1 2) ptMiss)))))))) ptMiss))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase
  ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;4;2;1;2;1;2;2;1;1;4;2] 8%N 1 2) ptMiss)))))))) ptMiss))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;4;2;1;2;1;2;2;1;2;1] 8%N 1 2) (ptCase (ptPop (ptCase ptMiss
  (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;4;2;1;2;1;2;2;1;2;6] 8%N 2 2) (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;8;1;1;2;1;1;2;2;6] 8%N 7 4) ptMiss)))))))) ptMiss))))))))) ptMiss))))) ptMiss))))) ptMiss))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop
  (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;2;1;4;2;1;2;4;1]
  8%N 3 5) ptMiss))))) ptMiss))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;2;1;4;2;1;2;5] 8%N 1 5) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;2;1;4;2;1;2;10] 8%N 2 5) ptMiss))))) (ptCase ptMiss
  (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;2;1;4;2;1;2;5;1] 8%N 1 5) ptMiss))))))))))) ptMiss))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;4;2;1;11;1;1] 8%N 4 2) ptMiss)))))))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss
  (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;5;8;7;2;4;1;1] 8%N 3 1) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;4;2;1;11;1;4;5] 8%N 1 2) (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;4;2;1;11;1;4;5;1] 8%N 1 2)
  ptMiss)))))))))))))) ptMiss))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;5;8;7;2;4;1;4] 8%N 2 1) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase
  (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;5;8;7;2;4;1;4;2;2;2;1] 8%N 1 1) ptMiss))))) ptMiss)))) ptMiss)))))))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;5;8;7;2;4;1;2;1] 8%N 1 1) (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;1;5;8;7;2;4;1;2;1;1] 8%N 1 1) ptMiss)))))) ptMiss))))) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;4;2;1;11;2;4] 8%N 1 2) ptMiss))))) (ptCase (ptHit [1;1;2;2;1;5;8;7;2;4;2] 8%N 1 1) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss
  (ptCase (ptHit [1;1;2;2;1;5;8;7;2;4;7] 8%N 2 1) (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;5;8;7;2;4;7;2] 8%N 1 1) (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;5;8;7;2;4;7;2;1] 8%N 1 1) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase
  (ptHit [1;1;2;2;1;5;8;7;2;4;7;2;1;2;1] 8%N 1 1) ptMiss))))) ptMiss))))))))))))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;5;8;7;2;4;2;1] 8%N 1 1) ptMiss))))))))))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;1;5;8;7;2;2;1;1] 8%N 5 1) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;5;8;7;2;2;1;1;5;1] 8%N 1 1) ptMiss))))))))))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase
  ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;5;8;7;2;5;3;3;1;4;1] 8%N 3 1) ptMiss))))) ptMiss))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;5;8;7;2;5;3;3;1;5] 8%N 1 1)
  ptMiss)))))))) ptMiss))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;2;1;4;4;1;1;2;1;8] 8%N
  4 5) ptMiss))))) ptMiss))) ptMiss)))))))))))) ptMiss))) ptMiss)))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;5;8;7;2;1;7;4] 8%N 1 1) ptMiss))))))) ptMiss))))))))
  (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;5;8;7;2;2;1;1;4] 8%N 2 1) ptMiss))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;1;5;8;7;2;2;1;1;2;1] 8%N 1 1) ptMiss))) ptMiss))))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;5;8;7;2;2;1;2] 8%N 1 1) ptMiss))))) ptMiss))))))) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase
  (ptHit [1;1;2;2;1;5;8;7;4;7] 8%N 2 1) (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;5;8;7;4;7;2] 8%N 1 1) ptMiss)))))))) ptMiss))) (ptCase (ptHit [1;1;2;2;1;5;8;7;4;1] 8%N 1 1) (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;5;8;7;4;1;1] 8%N 1 1) ptMiss)))))))) (ptCase (ptHit
  [1;1;2;2;6;6;4;4;8;7;1;1;2;1] 8%N 7 5) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;6;6;4;4;8;5;3;1;1;3;4;1;1;4;2] 9%N 1 11) ptMiss))))))) ptMiss))))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;3;1;1;3;4;1;8] 9%N 2 11) ptMiss))))) (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;6;6;4;6;2;8;6;4;1;4] 10%N 1 16) ptMiss))))))))))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;5;8;7;8;8] 8%N 2 1) ptMiss))))) (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;6;6;4;6;2;3;7;5;4;1;2] 9%N 1 10) ptMiss))))) ptMiss))))))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;2;1;7] 8%N 1 5) ptMiss)))))))) ptMiss))))).

Definition ptSub_8 : PTrie :=
  (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;4;2;2;1] 8%N 2 2) ptMiss))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss
  (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;7;1;4;7] 8%N 2 1) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;7;1;4;7;1;4;2] 8%N 1 1) ptMiss)))))))) (ptCase ptMiss (ptCase ptMiss (ptCase
  ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;4;2;2;1;2;1;2;1;3;4] 8%N 1 2) ptMiss))))) ptMiss))))))) (ptCase ptMiss (ptCase
  ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;7;1;4;7;1;2;2;6] 8%N 4 1) ptMiss))))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;7;1;4;7;1;2;2;1;1] 8%N 3 1) ptMiss))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase
  ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;7;1;4;7;1;2;5;3;7] 8%N 2 1) ptMiss))))) ptMiss)))))))) ptMiss)))))))))))))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;7;1;4;7;2] 8%N 1 1) (ptCase
  ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;7;1;4;7;2;2;1] 8%N 1 1) ptMiss))))) ptMiss)))))))))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss
  (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;7;1;4;2;1;2;7;1;1;3] 8%N 1 1) ptMiss)))))))) ptMiss))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase
  (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;7;1;4;2;1;2;7;7] 8%N 2 1) ptMiss))))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;7;1;4;2;1;2;7;2;1] 8%N 1 1) ptMiss))))))))))) ptMiss))) ptMiss)))) ptMiss))))))))))))) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase
  ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss
  (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;3;1;1;4;5;3;3;1;4;1] 8%N 6 5) ptMiss))) ptMiss))))) ptMiss))) (ptCase ptMiss (ptCase (ptPop
  (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;7;1;1;2;1;2;2;3;1;1;1;1;7] 8%N 5 1) ptMiss)))))))) ptMiss)))))) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;7;1;1;2;1;2;2;3;1;1;1;4] 8%N 2 1) (ptCase
  ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;7;1;1;2;1;2;2;3;1;1;1;4;2;2;1] 8%N 1 1) ptMiss))))) ptMiss))))))))) ptMiss))))) ptMiss)))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase
  ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;7;1;1;2;1;2;2;6;3;1;4] 8%N 4 1) ptMiss))))) ptMiss))) ptMiss))) ptMiss))))))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop
  (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;3;1;1;4;5;1;3;1;1;3] 8%N 6 5) ptMiss))))) ptMiss))) (ptCase ptMiss (ptCase ptMiss
  (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;7;1;1;2;1;2;2;3;1;2;1;3;3;1] 8%N 1 1) ptMiss))))) ptMiss))))))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase
  ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;7;1;1;2;1;2;2;3;1;2;3;6;5;1] 8%N 1 1) ptMiss))))) ptMiss))))))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;7;1;1;2;1;2;2;3;1;2;3;1;1] 8%N 3 1) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop
  (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;7;1;1;2;1;2;2;3;1;2;3;1;1;8] 8%N 2 1) ptMiss))))) ptMiss))))))))) ptMiss))) (ptCase (ptHit [1;1;2;2;1;7;1;1;2;1;2;2;3;1;2;3] 8%N 2 1) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;1;7;1;1;2;1;2;2;3;1;2;3;3;1] 8%N 1 1) ptMiss))))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;7;1;1;2;1;2;2;3;1;2;3;2;2;1] 8%N 1 1) ptMiss))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase
  ptMiss (ptCase (ptHit [1;1;2;1;2;4;3;1;1;2;1;2;2;1;8] 9%N 5 6) ptMiss))))) ptMiss)))))))))))) ptMiss))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;7;1;1;2;1;2;2;3;1;2;1] 8%N 1 1) ptMiss))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss
  (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;7;1;1;2;1;2;2;3;1;2;2;1;1] 8%N 1 1) ptMiss))))))) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;7;1;1;2;1;2;2;3;1;2;1;6] 8%N 2 1) ptMiss))) (ptCase ptMiss
  (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;7;1;1;2;1;2;2;3;1;2;1;6;3] 8%N 1 1) ptMiss))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;7;1;1;2;1;2;2;3;1;2;1;6;7] 8%N 2
  1) ptMiss))) ptMiss))))) ptMiss))))))))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss
  (ptCase (ptHit [1;1;2;2;1;7;1;1;2;1;2;2;3;1;2;5;8;7] 8%N 2 1) ptMiss))) ptMiss))))) ptMiss))) ptMiss)))) (ptCase (ptHit [1;1;2;2;1;7;1;1;2;1;2;2;3;1;2;5;3] 8%N 2 1) (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;7;1;1;2;1;2;2;3;1;2;5;3;2] 8%N 1 1) ptMiss))))))) ptMiss))))))))))))))
  ptMiss)))))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;7;1;1;2;1;2;4;1;1;3] 8%N 1 1) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss
  (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;7;1;1;2;1;2;4;1;1;3;6] 8%N 2 1) ptMiss))))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;7;1;1;2;1;2;4;1;1;3;1;1] 8%N 1 1) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;7;1;1;2;1;2;4;1;1;3;1;1;2;1] 8%N 1 1)
  ptMiss))))) ptMiss)))))))))))))))) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;3;1;1;4;2;1;3;1;1] 8%N 6 5) ptMiss)))))
  ptMiss))))))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;7;1;1;2;1;2;9;1;4] 8%N 4 1) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss
  (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;3;1;1;4;2;1;8;2;3;1] 8%N 3 5) ptMiss))))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;7;1;1;2;1;2;9;1;4;4;1] 8%N 1 1) ptMiss))))))))))) ptMiss))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss
  (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;3;1;1;4;2;1;3;4;4] 8%N 2 5) ptMiss))))) ptMiss))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;3;1;1;4;2;1;3;5] 8%N 1 5) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss
  (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;4;3;1;1;4;1;1;4;1;1;1;3] 9%N 3 6) ptMiss))))) ptMiss)))))) (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;3;1;1;4;2;1;3;10] 8%N 2 5) ptMiss))))) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss
  (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;3;1;1;4;2;1;3;5;2;1;7] 8%N 2 5) ptMiss))))) ptMiss))) (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;3;1;1;4;2;1;3;5;2;1;1] 8%N 1 5) (ptCase ptMiss (ptCase ptMiss
  (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;7;2;1;4;2;1;2;4;1;1] 9%N 6 11) ptMiss))))) ptMiss)))))))))))) ptMiss)))))))))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop
  (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;3;1;1;4;4;2;4;4] 8%N 4 5) (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;3;1;1;4;4;2;4;4;4] 8%N 1 5) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;6;6;4;4;8;5;3;1;1;4;4;2;4;4;9] 8%N 2 5) ptMiss))))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;3;1;1;4;4;2;4;4;4;1] 8%N 1 5) ptMiss))))))))))) ptMiss))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;3;1;1;4;4;2;5] 8%N 3 5) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase
  (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;3;1;1;4;4;2;5;9] 8%N 2 5) ptMiss))))) ptMiss))) (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;3;1;1;4;4;2;5;3] 8%N 1 5) ptMiss)))))))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase
  ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;3;1;1;4;4;1;2;1;1] 8%N 4 5) ptMiss))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;3;1;1;4;4;1;2;3;5;1] 8%N 3 5) ptMiss)))))
  ptMiss))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;3;1;1;4;4;1;2;3;6] 8%N 1 5) (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;3;1;1;4;4;1;2;3;6;1] 8%N 1 5) ptMiss)))))))))) ptMiss)))))))))))))) (ptCase (ptHit [1;1;2;2;1;7;1;1;2;1;2;4] 8%N
  2 1) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;7;1;1;2;1;2;4;1;2;3] 8%N 2 1) ptMiss))))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;7;1;1;2;1;2;4;1;4] 8%N 2 1) (ptCase ptMiss (ptCase ptMiss
  (ptCase (ptHit [1;1;2;2;1;7;1;1;2;1;2;4;1;4;2] 8%N 1 1) (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;7;1;1;2;1;2;4;1;4;2;1] 8%N 1 1) ptMiss))))))))))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss
  (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;7;1;1;2;1;2;4;1;2;1;6;2;1] 8%N 1 1) ptMiss))))))))) ptMiss))))) ptMiss))))))))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase
  (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;3;1;1;4;2;2;1;1;1] 8%N 5 5) ptMiss))))) ptMiss))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;7;1;1;2;1;2;4;7] 8%N 2 1) ptMiss))))) (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;1;7;1;1;2;1;2;4;2;1] 8%N 1 1) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;7;1;1;2;1;2;4;2;1;7] 8%N 2 1) ptMiss))))) ptMiss))) ptMiss))))))))))))) ptMiss))) ptMiss))))) (ptCase ptMiss (ptCase ptMiss
  (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;7;1;1;7;8] 8%N 4 1) ptMiss))))) ptMiss))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;1;7;1;1;7;2;4] 8%N 2 1) ptMiss)))) ptMiss))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss
  (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;3;1;1;1;7;4;3] 8%N 4 4) ptMiss))))) ptMiss))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss
  (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;4;3;1;2;1;5;3;7;2;1] 9%N 3 6) ptMiss))))) ptMiss))))))))) ptMiss))) ptMiss))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;4;3;1;2;1;5;3] 9%N 3 6) ptMiss)))))))) ptMiss))) ptMiss)))) (ptCase (ptPop (ptCase ptMiss
  (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;3;1;1;2;1;3;2;1;4] 8%N 1 5) ptMiss))))))))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss
  (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;3;1;1;1;4;2;1] 8%N 3 4) ptMiss)))) ptMiss))))) ptMiss)))) ptMiss))))) ptMiss)))))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase
  ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss
  (ptCase (ptHit [1;1;2;2;1;7;1;7;1;2;2;6;1;4;1;1] 8%N 3 1) ptMiss)))) ptMiss))) ptMiss))))) ptMiss)))))) ptMiss))) ptMiss)))))) ptMiss))) ptMiss))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss
  (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;7;1;7;1;2;2;7] 8%N 2 1) ptMiss)))) ptMiss))) ptMiss))))) ptMiss))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase
  ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;7;1;7;1;2;1;1;2;3;4] 8%N 1 1) ptMiss)))))))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;2;1;3;7;6;2;1] 9%N 4 6)
  ptMiss))))) ptMiss))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;7;1;7;1;2;1;1;4;5;1] 8%N 1 1) ptMiss))))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;7;1;7;1;2;1;1;4;4;1] 8%N 1 1) (ptCase ptMiss
  (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;7;1;7;1;2;1;1;4;4;1;1] 8%N 1 1) ptMiss)))))))))))))) ptMiss))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;7;1;7;1;2;1;2;2;1] 8%N 3 1) (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;1;7;1;7;1;2;1;2;2;1;3] 8%N 1 1) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;7;1;7;1;2;1;2;2;1;3;2;1] 8%N 1 1) ptMiss))))) ptMiss)))))))))) ptMiss))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase
  ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;7;1;7;1;2;1;2;6;3;2;2;1] 8%N 1 1) ptMiss))))) ptMiss)))))))))) (ptCase
  ptMiss (ptCase (ptHit [1;1;2;2;1;7;1;7;1;2;1;2;8] 8%N 2 1) ptMiss))))) ptMiss))))))))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;7;1;7;1;2;1;7] 8%N 5 1) ptMiss)))))))) (ptCase
  ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;7;1;7;1;2;2;6;6;1] 8%N 1 1) ptMiss)))))))))) ptMiss)))))))) (ptCase (ptPop (ptCase
  ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss
  (ptCase (ptHit [1;1;2;1;2;2;1;3;1;2;1;13;2;1;1] 9%N 1 6) ptMiss)))))))))))))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;2;1;3;1;2;1;8;1;1] 9%N 1 6) ptMiss)))))))))))) ptMiss))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss
  (ptCase (ptHit [1;1;2;1;2;2;1;3;1;2;1] 9%N 9 6) ptMiss))))) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;2;1;3;7;7] 9%N 5 6) (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;2;1;3;7;7;5] 9%N 1 6) ptMiss))))))) ptMiss))))
  ptMiss)))))))) ptMiss))))))))) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase
  ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;8;1;4;2;2;1;1;4] 8%N 2 4) (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;8;1;4;2;2;1;1;4;2] 8%N 1 4) ptMiss)))))))) ptMiss))) ptMiss))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop
  (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;8;1;4;2;2;2;1;2;1;3] 8%N 1 4) ptMiss)))))))) ptMiss))) ptMiss))) ptMiss)))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss
  (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;8;1;4;2;2;1;8;2] 8%N 3 4) ptMiss))))) ptMiss))))))))) (ptCase (ptPop (ptCase ptMiss
  (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;4;4;1;8;8;2] 8%N 1 2) ptMiss))))))) ptMiss))))) ptMiss)))))) ptMiss)))))))) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase
  (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;7;1;7;4;3] 8%N 4 1) ptMiss)))) ptMiss))))))))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase
  ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;2;2;6;3;8] 8%N 2 5) ptMiss))) ptMiss))))) ptMiss))))))))) ptMiss))) ptMiss))))) (ptCase ptMiss (ptCase (ptPop
  (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;2;4;1;1;6;1] 8%N 1 5) ptMiss))))))))) ptMiss))))
  ptMiss))))) ptMiss)))))))))) ptMiss)))))).

Definition ptSub_9 : PTrie :=
  (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss
  (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;1;2;2;2;1;4;3;7] 8%N 5 1) ptMiss)))))))) ptMiss)))
  ptMiss))) ptMiss)))))) ptMiss))) ptMiss)))))) ptMiss)))) ptMiss))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;7] 8%N 8 4)
  ptMiss))))) ptMiss)))))) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;1;2;1;1;11] 8%N 2 1) ptMiss))))) ptMiss)))
  (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase
  ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;1;2;1;1;10;1;1;1;4;2] 8%N 3 1) ptMiss))))) ptMiss))))))))) ptMiss)))) ptMiss))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;1;2;1;1;10;2;1] 8%N 1 1) ptMiss)))))))))))
  ptMiss)))))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;2;2;1;1;7;2;1] 8%N 6 3) ptMiss))))) ptMiss))) ptMiss)))
  ptMiss)))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;2;3;5;3;2;3] 8%N 1 4) ptMiss)))))
  ptMiss))))) ptMiss)))) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;6;6;4;4;8;7;1;2;3;2;3;1;3;4;1] 8%N 1 4) ptMiss)))))))) ptMiss)))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;6;6;4;6;2;2;2;1;1;5;7;8] 9%N 3 9) ptMiss)))))))) ptMiss))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;2;3;3;1;6;8]
  9%N 3 10) ptMiss))))) ptMiss)))))))))))) ptMiss)))))) ptMiss)))))))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;2;2;1;1;5] 8%N 2 3) ptMiss))))))))))) ptMiss)))) ptMiss))))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3] 8%N 4 1) (ptCase ptMiss
  (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;4] 8%N 1 1) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop
  (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;11;3;7;6;1;1] 8%N 3 3) ptMiss))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss
  (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;11;3;7;9;3;2;1] 8%N 1 3) ptMiss)))))))))) ptMiss))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;6;6;4;6;2;11;3;7;6;1;2;1] 8%N 1 3) ptMiss))) ptMiss))))) ptMiss)))))) ptMiss))) ptMiss)))))) ptMiss))) ptMiss))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;4;2;2;6] 8%N 2 1) ptMiss))))) (ptCase ptMiss (ptCase
  (ptHit [1;1;2;2;6;1;1;3;4;2;2;1;1] 8%N 1 1) ptMiss)))))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;13;2] 8%N 5 3) ptMiss))))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;4;2;6] 8%N 2 1)
  ptMiss))))) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;4;2;1;2;1] 8%N 1 1) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;4;2;1;2;1;1;2;1] 8%N 1
  1) ptMiss))))) ptMiss)))))))))) (ptCase (ptHit [1;1;2;2;6;1;1;3;4;2;1;1] 8%N 1 1) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss
  (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;4;3;1;8;2] 10%N 6 11) ptMiss))))) ptMiss))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;2;1;10;4] 8%N 1 4) ptMiss)))))))) ptMiss))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase
  (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;2;1;4;2;1;2;2;1] 8%N 3 4) ptMiss))))) ptMiss))) (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;2;1;4;2;1;2] 8%N 3 4) (ptCase (ptPop
  (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;2;1;4;2;1;2;2;2;1] 8%N 1 4) ptMiss))) ptMiss))))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;6;6;4;4;8;7;1;1;2;1;4;2;1;2;8] 8%N 2 4) ptMiss))))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;2;1;4;2;1;2;3;1] 8%N 1 4) ptMiss))))))))))) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop
  (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;4;2;1;11;2;1;1;1;2;3] 8%N 3 1) ptMiss)))))))) ptMiss)))))) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;2;1;4;2;2;1;1] 8%N 5 4)
  ptMiss)))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;2;1;4;2;2;1;1;5] 8%N 3 4) ptMiss))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss
  (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;7;9;3;1;2;1;1;2] 9%N 2 9) ptMiss))))))) ptMiss))))))))))) ptMiss)))) ptMiss))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss
  (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;2;1;3;1;3;2;2;1;1;5;2] 9%N 1 5) ptMiss))))) ptMiss))))))) ptMiss))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;6;1;1;3;4;2;1;11;1;2;1;2] 8%N 3 1) ptMiss))))) ptMiss))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;2;1;4;7;1;1;4] 8%N 1 4) ptMiss))) ptMiss))))) ptMiss)))))) (ptCase (ptPop (ptCase
  ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;4;2;1;11;2;2;1;2;1] 8%N 3 1) (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;2;1;4;2;2;7;1;1] 8%N 4 4)
  ptMiss)))))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;4;2;1;11;2;2;1;1;4] 8%N 2 1) ptMiss)))) ptMiss))))) ptMiss)))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase
  ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;4;2;1;11;2;1;4;1;1] 8%N 3 1) ptMiss))))) ptMiss))) (ptCase (ptHit [1;1;2;2;6;1;1;3;4;2;1;11;2;1;4] 8%N 2 1) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;6;1;1;3;4;2;1;11;2;1;4;8] 8%N 2 1) ptMiss))))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;2;1;4;2;7;1;2;1] 8%N 2 4) ptMiss))))) (ptCase (ptHit [1;1;2;2;6;1;1;3;4;2;1;11;2;1;4;2] 8%N 1 1) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;6;1;1;3;4;2;1;11;2;1;4;7] 8%N 2 1) ptMiss))))) ptMiss)))))))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;4;2;1;11;2;1;4;2] 8%N 3 1) ptMiss))))) ptMiss))))))))) (ptCase ptMiss (ptCase ptMiss
  (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;2;1;4;2;2;1] 8%N 2 4) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;4;2;1;11;2;8] 8%N 2 1) (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;4;2;1;11;2;8;2] 8%N 1 1) ptMiss))))))))
  (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;2;1;4;2;2;1;2;1] 8%N 1 4) ptMiss)))))))))))))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;6;6;4;4;8;7;1;1;2;1;4;4;7] 8%N 2 4) ptMiss))) ptMiss))))) ptMiss))) ptMiss))))))) (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;2;1] 8%N 6 4) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop
  (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;2;1;3;1;5;2;1;2;1] 9%N 3 5) ptMiss))))) ptMiss))) ptMiss)))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;2;1;5;4] 8%N 2 4) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;6;6;4;6;2;3;7;10;2;4] 9%N 1 9) ptMiss))))) (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;2;1;5;4;2] 8%N 1 4) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;2;1;5;4;7] 8%N 2 4) ptMiss))))) ptMiss))))))))) (ptCase ptMiss (ptCase (ptPop (ptCase
  ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;2;1;5;2;1;2;2;6] 8%N 2 4) ptMiss)))))
  (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;2;1;5;2;1;2;2;1;1] 8%N 1 4) ptMiss)))))))) ptMiss)))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;2;1;5;2;1;1;2;1] 8%N 1 4) ptMiss))))) ptMiss))))))))
  (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;2;1;5;2;1;2] 8%N 1 4) ptMiss))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop
  (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;2;1;5;2;1;1;1;1;8] 8%N 2 4) ptMiss))) ptMiss))))) ptMiss))) ptMiss)))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;2;1;3;1;5;7;2] 9%N 3 5) ptMiss))) ptMiss)))))
  ptMiss))))))))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;7;5] 9%N 3 9) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;7;5;4;7] 9%N 2 9) ptMiss)))))
  ptMiss))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;7;5;4;1;1;2;1] 9%N 1 9) ptMiss))))) ptMiss)))))))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss
  (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;7;5;8] 9%N 2 9) ptMiss))))) ptMiss)))))))))))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;6;6;4;4;8;7;1;1;8;4;3] 8%N 4 4) ptMiss))))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;8;6] 8%N 4 4) ptMiss))))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;4;2;1;1;4;3] 8%N 2 1) (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;4;2;1;1;4;3;2] 8%N 1 1)
  ptMiss)))))))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;8;6;4] 8%N 3 3) ptMiss))))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;4;2;1;1;1;1] 8%N 1 1) ptMiss)))))))))))))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase
  ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;4;1;7] 8%N 2 1) ptMiss))))) ptMiss))) ptMiss))))))))))))).

Definition ptSub_10 : PTrie :=
  (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop
  (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;6;6;4;4;8;5;3;1;1;4;5;3;3;1;6;1] 8%N 1 4) ptMiss))))) (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;3;1;1;4;5;3;3;1;5] 8%N 1 4) ptMiss)))))))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss
  (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;7;1;1;2;1;2;4;2;1;4;2;1;2] 10%N 3 12) ptMiss))))) ptMiss))))))))) ptMiss))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;6;6;4;4;8;5;3;1;1;4;5;3;7;4;1] 8%N 1 4) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;3;1;1;4;5;3;7;4;1;1;7] 8%N 2 4) ptMiss))))) ptMiss)))
  ptMiss)))))))) ptMiss))))) ptMiss)))))) ptMiss))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;3;1;1;4;5;1;3;1;1;3] 8%N 3 4) ptMiss))) ptMiss))) ptMiss)))))
  (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;3;1;1;4;5;1;3;3;1;3;2;1] 8%N 1 4) ptMiss)))
  ptMiss))))) ptMiss)))))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss
  (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;3;1;1;4;5;1;3;3;1;8;3;3] 8%N 3 4) ptMiss))))) ptMiss))))))))) ptMiss)))))))))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop
  (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;3;1;1;4;5;1;6;1;3;2;5] 8%N 4 4) ptMiss))))) ptMiss))) ptMiss))) ptMiss))))))))))))))) ptMiss)))) ptMiss))) ptMiss))))) (ptCase ptMiss (ptCase (ptPop (ptCase
  ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;3;1;1;4;7;1;1;1;4] 8%N 2 4) ptMiss)))
  ptMiss)))))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;3;1;1;4;12;6] 8%N 5 4) ptMiss)))))) ptMiss)))) ptMiss))))) ptMiss)))) (ptCase (ptPop (ptCase ptMiss (ptCase
  (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;3;1;1;4;2;2;7;2] 8%N 1 4) (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;3;1;1;4;2;2;7;2;1] 8%N 1 4) (ptCase ptMiss (ptCase (ptPop
  (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;3;1;1;4;2;2;7;2;1;2;1] 8%N 1 4) ptMiss))))) ptMiss)))))))))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;4;3;1;2;1;2;4] 9%N 8 5) (ptCase ptMiss (ptCase ptMiss
  (ptCase (ptHit [1;1;2;1;2;4;3;1;2;1;2;4;8] 9%N 1 5) ptMiss)))))))))))))) ptMiss))) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;6;6;4;4;8;5;3;1;1;4;2;2;1;4;3] 8%N 2 4) ptMiss))))) ptMiss))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;3;1;1;4;2;2;1;1;1] 8%N 1 4) ptMiss)))))))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase
  ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;3;1;1;4;2;2;2;9;3;1;1] 8%N 4 4) ptMiss)))))))) ptMiss)))
  (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;3;1;1;4;2;2;2;11;1;1;2;1] 8%N 4 4) ptMiss)))))))) ptMiss))) ptMiss))) ptMiss)))) ptMiss))))))))))
  ptMiss))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;3;1;1;4;2;2;1] 8%N 2 4) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;3;1;1;4;2;2;1;1;2;1] 8%N 1 4) (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;6;6;4;4;8;5;3;1;1;4;2;2;1;1;2;1;1] 8%N 1 4) ptMiss)))))) ptMiss))))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;3;1;1;4;2;2;1;2] 8%N 1 4) ptMiss))))))))))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss
  (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;3;1;1;4;4;1;2;1;3] 8%N 4 4) ptMiss))))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;3;1;1;4;4;1;2;3] 8%N 4 4) ptMiss))))) ptMiss))) ptMiss))) (ptCase ptMiss (ptCase
  (ptHit [1;1;2;2;6;6;4;4;8;5;3;1;1;4;4;2] 8%N 3 4) ptMiss))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;3;1;1;4;2;1;3;1;1] 8%N 3 4) ptMiss))))) (ptCase (ptPop (ptCase
  ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;3;1;1;4;2;1;8;1;1] 8%N 3 4) ptMiss)))) ptMiss))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;3;1;1;4;2;1;8;2]
  8%N 3 4) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;3;1;1;4;2;1;8;2;4;2;1] 8%N 1 4) ptMiss))))) ptMiss)))) (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;3;1;1;4;2;1;8;2;3] 8%N 1 4) (ptCase ptMiss
  (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;3;1;1;4;2;1;8;2;3;1] 8%N 1 4) ptMiss))))))))))) ptMiss)))))) (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;3;1;1;4;2;1;3] 8%N 2 4) ptMiss)))) ptMiss))))))))))) ptMiss)))) ptMiss))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop
  (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;3;1;1;1] 8%N 3 3) ptMiss))))) ptMiss))))))))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss
  (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;3;1;4;3;2;1;4] 9%N 3 5) ptMiss))))) ptMiss)))))))))))) ptMiss))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss
  (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase
  ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;4;2;2;1;2;1;1;4;7] 8%N 2 1) ptMiss))) ptMiss))))) ptMiss))) ptMiss))))))) ptMiss)))) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase
  (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;4;2;2;1;1;1;1;2;1;2;2;1;1] 8%N 5 1) ptMiss))))) ptMiss))) ptMiss))) ptMiss)))) ptMiss))))) ptMiss)))))
  (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;13;6;3] 8%N 7 3) ptMiss))))) ptMiss)))))) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase
  ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;6;8;4;5;5] 8%N 1 4) (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;6;8;4;5;5;1] 8%N 1 4) ptMiss))))))))))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase
  ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;4;2;2;1;6;8;1;1] 8%N 3 1) ptMiss))))) ptMiss))) ptMiss)))) ptMiss))) (ptCase (ptHit [1;1;2;2;6;1;1;3;4;2;2;1;6;2] 8%N 1 1) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;6;1;1;3;4;2;2;1;6;5;3] 8%N 2 1) ptMiss))))) ptMiss))) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;6;8;4;6] 8%N 1 4) ptMiss))))) (ptCase (ptHit [1;1;2;2;6;1;1;3;4;2;2;1;6;2;1] 8%N 1 1) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase
  ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;4;2;2;1;6;2;6;2;2;1] 8%N 1 1) ptMiss))))) ptMiss)))))))))) ptMiss)))))))))) ptMiss))))) ptMiss))))))))) (ptCase (ptPop
  (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;4;4;1] 8%N 1 1) ptMiss))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase
  ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;2;1;3;7;6;2;1] 9%N 1 5) ptMiss))) ptMiss))))) ptMiss)))))) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase
  ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;7;1;1;1;4;2] 8%N 3 4) ptMiss))))) ptMiss))))))))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;2;1;3;1;2;1] 9%N 6 5) (ptCase ptMiss
  (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;7;4;4;2] 9%N 2 9) ptMiss))))))))))) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss
  (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;2;1;11;3;2;2;1;4] 9%N 1 5) ptMiss)))))))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss
  (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;12;6;2;2;1;3;3;1] 8%N 1 4) ptMiss))))) ptMiss)))))) ptMiss))))))))))) ptMiss))) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase
  (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;12;1;1;3;4;1;1] 8%N 1 4) ptMiss)))))))) ptMiss))))))) ptMiss))))))))) ptMiss)))) ptMiss)))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase
  ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;6;6;4;4;8;7;1;1;10;1;1;2;2;1;2] 8%N 3 4) ptMiss))))) ptMiss))) ptMiss)))) ptMiss))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;4;8;1;2;1;1;1] 8%N 1 1) ptMiss))))))))) ptMiss))))) ptMiss)))))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss
  (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;6;3;4] 8%N 1 4) ptMiss)))))))) ptMiss))) ptMiss))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;8;3;1] 8%N 1 3) (ptCase ptMiss (ptCase ptMiss (ptCase
  (ptHit [1;1;2;2;6;6;4;6;2;8;3;1;1] 8%N 1 3) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;2;2;3;3;1] 8%N 3 4) ptMiss))))) ptMiss))) (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;6;6;4;6;2;8;3;1;1;2;1] 8%N 1 3) ptMiss))))) ptMiss))))))))))))))))))) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase
  ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;6;6;4;4;8;7;4;1;4;1;2;1;6;1;1] 8%N 1 4) ptMiss)))))))))))))) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;1;2;3;4;2;1;1;4;1] 8%N 3 1) ptMiss)))) ptMiss))))) ptMiss))))))) (ptCase (ptPop (ptCase
  ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;7;1;4;7;3;3;1;1] 9%N 5 6) ptMiss))))) (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;6;6;4;4;8;7;4;1;9;2;4;1] 8%N 3 4) ptMiss))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;4;1;9;2;8] 8%N 2 4) ptMiss))) ptMiss))))) ptMiss))))))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss
  (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;1;2;3;4;1;2;1;2;2;3;4;1] 8%N 1 1) ptMiss))))) ptMiss))))))))))
  ptMiss))) ptMiss)))) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;7;1;4;7;3;5;1;5;1] 9%N 1 6) ptMiss)))))
  ptMiss)))) ptMiss)))) ptMiss))))) ptMiss)))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;6;6;4;4;8;7;4;1;7;3;2;10] 8%N 2 4) ptMiss))) ptMiss))))) ptMiss))) ptMiss)))))) ptMiss))))))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss
  (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;4;1;12;1;6;3] 8%N 3 4) ptMiss))))) ptMiss))))) ptMiss))) ptMiss)))) ptMiss))) ptMiss)))))))))) ptMiss)))) ptMiss))))))) ptMiss)))).

Definition ptSub_11 : PTrie :=
  (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;2;2;1;1] 8%N 5 2) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss
  (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;2;3;2;3;1;1] 8%N 1 3) ptMiss)))))))) ptMiss)))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;2;2;1;1;5;1] 8%N 1 2) (ptCase ptMiss (ptCase ptMiss
  (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;2;2;1;1;5;1;1;2;1] 8%N 1 2) ptMiss))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss
  (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;2;3;6;3;2;9] 8%N 2 3) ptMiss))))) ptMiss))) ptMiss))))))) ptMiss)))))))))))))))))) ptMiss))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop
  (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;3;1;1;7;4;1;7] 9%N 1 4) (ptCase ptMiss (ptCase ptMiss (ptCase
  (ptHit [1;1;2;1;3;1;1;7;4;1;7;1] 9%N 1 4) ptMiss))))))))))) ptMiss))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;4;1;7;3;2] 8%N 1 3) ptMiss)))))))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase
  ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;4;1;9;1;1;2;1;3] 8%N 1 3) ptMiss)))))))) ptMiss))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase
  (ptHit [1;1;2;2;6;6;4;4;8;7;4;1;9;1;1;3;1] 8%N 1 3) ptMiss))))))))))) ptMiss))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;4;1;9;1;4] 8%N 2 3) ptMiss))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss
  (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;4;1;9;1;2;1] 8%N 1 3) ptMiss))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;4;1;9;1;2;2;2;1] 8%N 1 3) ptMiss))))) (ptCase ptMiss (ptCase ptMiss
  (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;4;1;9;1;2;2;1;6] 8%N 2 3) ptMiss))))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;4;1;9;1;2;2;1;1;1] 8%N 1 3) ptMiss)))))))))) ptMiss)))))))) (ptCase ptMiss (ptCase
  (ptHit [1;1;2;2;6;6;4;4;8;7;4;1;9;2] 8%N 1 3) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;4;1;9;7] 8%N 2 3) ptMiss))))) ptMiss))))))))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss
  (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;4;1;4;1;7] 8%N 2 3) ptMiss))))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;4;1;4;1;2;1] 8%N 1 3) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase
  ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;4;1;4;1;2;1;1;2;2;1] 8%N 1 3) ptMiss))))) ptMiss)))) ptMiss)))))))))) ptMiss))))))) ptMiss)))))) ptMiss))))) ptMiss)))).

Definition ptSub_12 : PTrie :=
  (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;7;2;1] 8%N 3 3) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss
  (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;7;2;1;2;1;2;1] 8%N 3 3) ptMiss)))) ptMiss))))) ptMiss)))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;7;2;1;3] 8%N 1 3) (ptCase ptMiss (ptCase (ptPop
  (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;7;1;1;2;1;2;4;4;1] 9%N 3 5) (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;7;1;1;2;1;2;4;4;1;3] 9%N 1 5) ptMiss)))))))) (ptCase (ptPop (ptCase ptMiss (ptCase
  (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;7;2;1;3;7;1;1] 8%N 3 3) ptMiss))))) ptMiss))) ptMiss)))) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss
  (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;3;1;2;3;3;1;4;2;1;1;2;1] 9%N 3 4) ptMiss))))) ptMiss))) ptMiss)))) ptMiss)))))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;7;2;1;3;2;1;1] 8%N 1 3) (ptCase ptMiss (ptCase (ptPop
  (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;7;2;1;3;2;1;1;2;1;1] 8%N 1 3) ptMiss)))))))) ptMiss)))))))))) (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;7;2;1;3;1] 8%N 1 3) ptMiss))))))))))) ptMiss))))))))) (ptCase (ptPop
  (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;9] 8%N 6 3) ptMiss))))) ptMiss))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss
  (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;8;6;1;1;2;1] 8%N 3 3) (ptCase ptMiss (ptCase
  ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;8;6;1;1;2;1;3] 8%N 1 3) ptMiss)))))))) ptMiss))) (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;8;6;1;1] 8%N 3 3) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;6;6;4;4;8;7;1;1;8;6;1;1;3;2;1] 8%N 1 3) ptMiss))))) ptMiss)))))))))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;8;11;2;3] 8%N 1 3) ptMiss))))))))
  ptMiss)))))) (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;8;6] 8%N 2 3) (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;8;6;2] 8%N 1 3) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase
  ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;1;7;5;4;4;2;1] 9%N 4 8) ptMiss)))))))) ptMiss))) (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;8;6;7] 8%N 2 3) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;6;6;4;4;8;7;1;1;8;6;7;7] 8%N 2 3) ptMiss))))) ptMiss))))))))) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;6;6;4;6;2;3;1;7;5;4;4;1;3] 9%N 3 8) ptMiss))))) ptMiss))))))))) ptMiss)))))))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;8;4;6] 8%N 2 3) ptMiss))))) (ptCase ptMiss
  (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;8;4;1;1] 8%N 1 3) ptMiss)))))) ptMiss))))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss
  (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;8;2;1;6;9] 8%N 2 3) ptMiss))))) ptMiss)))))))) ptMiss))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss
  (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;8;6;10;1;2;3] 8%N 2 2) ptMiss))))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;8;2;4;3;1;2;1] 8%N 2 3) ptMiss))))) ptMiss)))))))
  (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;8;6;10;1;2;1] 8%N 1 2) (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;8;6;10;1;2;1;1] 8%N 1 2) ptMiss)))))) ptMiss))))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;8;6;10;2] 8%N 1 2) (ptCase (ptPop
  (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;2;1;6;3;2;4;3;1] 9%N 5 4) ptMiss))))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;8;2;6;3;1] 8%N 3 3) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase
  ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;8;2;6;3;1;2;2;1;1;2;1] 8%N 1 3) ptMiss))) ptMiss))))) (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;6;6;4;4;8;7;1;1;8;2;6;3;1;2;2;1;2] 8%N 1 3) ptMiss))))) ptMiss))))))) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;8;2;6;3;1;4;6] 8%N 2 3) ptMiss)))))
  ptMiss)))))) (ptCase (ptHit [1;1;2;1;2;2;1;6;3;2;4;2;4] 9%N 3 4) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;2;1;6;3;2;4;2;4;9] 9%N 2 4) ptMiss))))) ptMiss))) (ptCase (ptHit [1;1;2;1;2;2;1;6;3;2;4;2;4;3] 9%N 1
  4) ptMiss))))))))))) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;1;7;7;2;2;1;2] 9%N 5 8) ptMiss)))) ptMiss))))) (ptCase (ptHit [1;1;2;2;6;6;4;6;2;8;6;10;7] 8%N 2 2) (ptCase ptMiss (ptCase (ptPop
  (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;2;1;6;3;2;4;3;2;1] 9%N 2 4) ptMiss))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;8;6;10;7;7] 8%N 2 2) ptMiss))))) ptMiss))))))))) (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;6;6;4;6;2;8;6;10;2;1] 8%N 1 2) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;8;6;10;2;6] 8%N 2 2) ptMiss))))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;8;6;10;2;1;1] 8%N 1 2) ptMiss)))))))))))))) (ptCase (ptPop (ptCase ptMiss (ptCase
  (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;8;3;1;2;1;7] 8%N 4 3) ptMiss))))) (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;6;6;4;4;8;7;1;1;8;3;1;2;1;2;1] 8%N 3 3) (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;8;3;1;2;1;2;1;3] 8%N 1 3) ptMiss)))))))) ptMiss))) ptMiss)))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase
  ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;8;3;1;6;2;5] 8%N 1 3) ptMiss)))))))) ptMiss))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;2;1;8;3;1;2;1] 9%N 8 4) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss
  (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;2;1;8;3;1;2;1;8;1] 9%N 1 4) ptMiss)))))))))) ptMiss))))) (ptCase (ptHit [1;1;2;2;6;6;4;6;2;8;6;5;7] 8%N 2 2) ptMiss))))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss
  (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;8;6;5;2;7;2;2;1] 8%N 1 2) ptMiss))))) ptMiss)))))))))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;8;6;5;2;2;1] 8%N 1 2) (ptCase ptMiss (ptCase ptMiss
  (ptCase (ptHit [1;1;2;2;6;6;4;6;2;8;6;5;2;2;1;1] 8%N 1 2) ptMiss)))))))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;8;6;5;2;1;1] 8%N 1 2) ptMiss)))))))) (ptCase (ptHit [1;1;2;2;6;6;4;6;2;8;6;5;1] 8%N 1 2) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase
  ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;8;3;1;1;3;1] 8%N 1 3) ptMiss))))))))))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;8;6;5;1;1] 8%N 1 2) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase
  ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;8;8;2;8] 8%N 2 3) (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;8;8;2;8;2] 8%N 1 3) ptMiss))))))))
  ptMiss))))))))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;8;6;5;1;1;1;2;1] 8%N 1 2) ptMiss))))) ptMiss))))))))))))) (ptCase (ptHit [1;1;2;2;6;6;4;6;2;8;6;4] 8%N 1 2) (ptCase (ptPop (ptCase ptMiss
  (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;8;2;1] 8%N 3 3) (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;8;2;1;3] 8%N 1 3) ptMiss)))))))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;8;6;4;1] 8%N 1 2) (ptCase (ptPop (ptCase ptMiss (ptCase
  ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;8;6;4;6;6;4] 8%N 1 2) ptMiss)))))))) ptMiss))) ptMiss))) (ptCase ptMiss (ptCase ptMiss
  (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;8;1;2;2;1] 8%N 2 3) ptMiss)))))))) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase
  (ptHit [1;1;2;2;6;6;4;6;2;8;6;4;1;2;1;2;2;1] 8%N 1 2) ptMiss))))) ptMiss)))) ptMiss))))))) (ptCase (ptHit [1;1;2;2;6;6;4;6;2;8;6;4;1;1] 8%N 1 2) ptMiss)))))))))))))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase
  ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;8;1;1;2;1;2;1;4;1] 8%N 1 2) ptMiss))))) (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;2;1;2;1;2;1] 8%N 4 3) (ptCase (ptPop (ptCase ptMiss
  (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;2;1;3;1;3;1;2;1;7] 9%N 2 4) ptMiss))))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;8;1;1;2;1;2;1;8] 8%N 2 2) ptMiss))))) ptMiss))))))))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase
  ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;6;6;4;6;2;8;1;1;2;1;1;2;1;11;7] 8%N 2 2) ptMiss))) ptMiss)))) ptMiss))) ptMiss))))) ptMiss))) ptMiss))))))) ptMiss))) ptMiss)))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;2;1;2;1] 8%N 4 3) ptMiss)))))))) ptMiss))) (ptCase ptMiss (ptCase (ptPop
  (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;8;1;1;2;2;1] 8%N 1 2) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;8;1;1;2;2;1;6] 8%N 2 2)
  ptMiss))))) ptMiss))))))) ptMiss))))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;2;1] 8%N 4 3) (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;2;1;4] 8%N 1 3) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss
  (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;7;6;10;3;3] 9%N 1 8) ptMiss))))) ptMiss)))))))))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop
  (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;2;1;4;7;1;1] 8%N 3 3) ptMiss))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;2;1;3;1;3;2;2;1;1] 9%N 5 4) ptMiss)))) ptMiss))))) (ptCase ptMiss (ptCase (ptPop (ptCase
  ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;2;1;4;7;1;2;1] 8%N 1 3) ptMiss))) ptMiss))))) ptMiss)))))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase
  (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;2;1;4;2;5;3] 8%N 2 3) (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;2;1;3;1;3;1;2;1;2;1] 9%N 4 4) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase
  (ptHit [1;1;2;1;2;2;1;3;1;3;1;2;1;2;1;4;7] 9%N 2 4) ptMiss))))) ptMiss))) ptMiss))))))))))))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;2;1;4;2;7;1;1] 8%N 3 3) ptMiss))))) ptMiss))) (ptCase ptMiss (ptCase
  (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;2;1;4;2;7;1;2;2;1] 8%N 1 3) ptMiss)))) ptMiss)))))))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss
  (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;2;1;4;2;7;2;1;1] 8%N 1 3) ptMiss)))))))))))))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;6;6;4;4;8;7;1;1;2;1;4;2;2;4;3] 8%N 2 3) ptMiss))))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;2;1;4;2;2;6] 8%N 2 3) ptMiss))))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;2;1;4;2;2;1;1] 8%N 1 3) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase
  (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;2;1;4;2;2;1;1;1;2;1] 8%N 1 3) ptMiss))))) ptMiss))))))))))))) (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;2;1;4;2;1] 8%N 1 3) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase
  ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;2;1;4;2;1;7] 8%N 2 3) ptMiss))))) ptMiss))) ptMiss))))))) ptMiss))))))))))))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase
  ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;13;6;3] 8%N 4 2) ptMiss))))) ptMiss))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;13;3;1;3] 8%N 1 2) ptMiss)))))))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop
  (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase
  ptMiss (ptCase (ptHit [1;1;2;1;3;1;4;8;3;2;2;7;2;2] 9%N 1 4) ptMiss))))) ptMiss))))))) ptMiss))) ptMiss))) ptMiss))) ptMiss)))))) ptMiss))) ptMiss))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase
  ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;13;7;4;2;6] 8%N 2 2) ptMiss))))) ptMiss)))))) ptMiss)))) ptMiss)))) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase
  (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;3;1;4;2;6;1;2;1;1] 9%N 3 4) ptMiss)))) ptMiss))))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;6;8;4;5] 8%N 1 3) ptMiss))))))) ptMiss))))
  ptMiss)))))))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;13;6;4] 8%N 1 2) ptMiss))))))) ptMiss)))))))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase
  ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;11;3;7] 8%N 2 2) ptMiss))) ptMiss))))) ptMiss))) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase
  (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;6;6;4;4;8;7;6;2;4;2;1;8;2;1] 8%N 1 3) ptMiss))))))))))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;6;2;4;2;1;3;1] 8%N 1 3) ptMiss))))))))))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss
  (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;6;2;4;1;2;1;2;4;1;1] 8%N 1 3) ptMiss)))))))) (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;6;2;4;1;2;1;2;3] 8%N 1 3) ptMiss)))))))) ptMiss))) ptMiss)))
  (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase
  (ptHit [1;1;2;2;6;6;4;6;2;11;1;3;3;4;1;1;3;8] 8%N 2 2) ptMiss))))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;6;2;4;1;10;3;2;2] 8%N 1 3) ptMiss))))) ptMiss))))))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;11;1;3;3;4;1;3] 8%N 2 2) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase
  ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;11;1;3;3;4;1;3;2;1] 8%N 1 2) ptMiss))))))))))) ptMiss))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;6;2;4;1;2;2;1] 8%N 2 3) ptMiss)))))))) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss
  (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;11;1;3;3;1;2;1] 8%N 1 2) ptMiss))))) ptMiss))))))) (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;6;2;4] 8%N 3 3) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;6;6;4;6;2;11;1;3;7;2] 8%N 1 2) ptMiss)))))))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;6;2;4;8] 8%N 2 3) ptMiss))))) ptMiss))))))))))) ptMiss)))))))) (ptCase (ptHit [1;1;2;2;6;6;4;6;2;8] 8%N 2 2) (ptCase
  (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss
  (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;8;1;2;8;2;1;2;1;2] 8%N 3 2) ptMiss))))) ptMiss))) ptMiss))) ptMiss)))) (ptCase (ptHit [1;1;2;2;6;6;4;6;2;8;1;2;8;2] 8%N 3 2) ptMiss))))) ptMiss)))))) (ptCase ptMiss (ptCase
  ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;1;5;3;3;3] 8%N 1 3) ptMiss)))))))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss
  (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;8;1;2;3;3;1;2;1] 8%N 1 2) ptMiss))))) ptMiss))))))) ptMiss))))))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop
  (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;8;1;4;2;5;3] 8%N 2 2) ptMiss))))) ptMiss))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;6;6;4;6;2;8;1;4;2;2;5;1;3] 8%N 2 2) ptMiss))))) ptMiss))) ptMiss))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;8;1;4;2;2;2;1;1] 8%N 1 2) ptMiss)))))))) (ptCase (ptHit [1;1;2;2;6;6;4;6;2;8;1;4;2;2;1] 8%N 1 2) (ptCase ptMiss (ptCase ptMiss
  (ptCase (ptHit [1;1;2;2;6;6;4;6;2;8;1;4;2;2;1;1] 8%N 1 2) ptMiss)))))))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;8;1;4;2;1;2;1] 8%N 1 2) ptMiss))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss
  (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;1;2;2;7] 8%N 5 3) ptMiss))))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;8;1;4;2;1;1;6] 8%N 2 2) ptMiss))))) ptMiss)))))))))))))))))) (ptCase ptMiss (ptCase
  ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;8;1;2;2;1] 8%N 1 2) ptMiss)))) ptMiss)))))))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1] 8%N 4 3) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase
  ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;10;4;3] 8%N 4 3) ptMiss))))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase
  ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;10;6;4;6] 8%N 2 3) ptMiss))))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;10;6;4;1;1] 8%N 1 3) ptMiss))))))))))))))
  (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;10;1;1;2;2;1] 8%N 1 3) ptMiss))) ptMiss))))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;10;1;1;3] 8%N 1 3) ptMiss))))))))
  ptMiss))) ptMiss)))) ptMiss))) ptMiss)))))))))).

Definition ptSub_13 : PTrie :=
  (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss
  (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;6;3;1;1;2;4;1;4;3] 8%N 1 3) ptMiss))))))))))) ptMiss))) ptMiss))) ptMiss)))) ptMiss)))) (ptCase (ptPop (ptCase
  ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;17;3;1] 8%N 3 2) ptMiss)))) ptMiss)))))))) ptMiss)))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss
  (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;12;2] 8%N 3 2) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase
  ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;7;2;5;2;3;1;4;1;1;5;1] 9%N 1 5) ptMiss))) ptMiss))))) ptMiss))))))))) ptMiss))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;12;2;2;2;1;2] 8%N 1 2)
  ptMiss))))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;12;2;2;2;2;1;1] 8%N 3 2) ptMiss))))) ptMiss)))))))))))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop
  (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;7;2;5;2;3;3;2;3] 9%N 2 5) (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;7;2;5;2;3;3;2;3;2] 9%N 1 5) ptMiss)))))))) ptMiss))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop
  (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;7;2;5;2;3;3;2;1;2] 9%N 1 5) ptMiss))))) ptMiss))))))) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;6;6;4;4;8;7;4;1;7;3;2;6] 9%N 1 9) ptMiss))))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;7;2;5;2;3;5;2;1;2;1] 9%N 1 5) ptMiss))))) ptMiss))))))) (ptCase (ptHit [1;1;2;2;1;7;2;5;2;3;5;1] 9%N 1 5) (ptCase (ptPop
  (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;4;1;7;3;2;6;1;5] 9%N 1 9) ptMiss)))))))) ptMiss))) ptMiss))) ptMiss))) (ptCase
  ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;7;2;5;2;3;5;1;1;1] 9%N 1 5) (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;7;2;5;2;3;5;1;1;1;1] 9%N 1 5) ptMiss)))))))))))))) ptMiss)))))))))) ptMiss)))))) (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;7] 8%N 2 2)
  ptMiss))))) ptMiss))).

Definition ptSub_14 : PTrie :=
  (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;4;1;3;1;1] 8%N 3 2) (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;6;6;4;6;2;3;4;1;3;1;1;3] 8%N 1 2) ptMiss)))))))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;4;1;8;7] 8%N 2 2) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss
  (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;4;1;8;7;2;1] 8%N 1 2) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;4;1;8;7;2;6] 8%N 2 2) ptMiss))))) ptMiss)))))))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss
  (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;4;1;8;7;3] 8%N 1 2) ptMiss))))) ptMiss))))))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;1;2;4;6;3;1;1;2;1] 9%N 5 4) ptMiss)))))))) ptMiss))))))))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;4;1;6;3;1;4] 8%N
  4 2) ptMiss))))) ptMiss))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;4;1;6;3;2] 8%N 3 2) ptMiss))))) ptMiss))))))))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;6;6;4;6;2;3;4;1;3;6;3] 8%N 2 2) ptMiss))))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;4;1;3;8] 8%N 2 2) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase
  (ptHit [1;1;2;2;6;6;4;6;2;3;4;1;3;8;2;2;1;1] 8%N 1 2) ptMiss)))))))) ptMiss)))))))))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;4;1;3;3;1] 8%N 1 2) ptMiss))))) ptMiss))))))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;4;3] 8%N 2 2) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss
  (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;4;3;1;2;1;1] 8%N 1 2) ptMiss)))))) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss
  (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;6;6;4;4;8;7;1;1;8;1;4;4;1] 11%N 7 21) ptMiss))))) ptMiss)))))))))))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;6;6;4;6;2;3;4;3;1;7;2;1;1;1;4;2] 8%N 3 2) ptMiss))) ptMiss)))) ptMiss))))) ptMiss))) ptMiss)))))))) ptMiss)))))) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;4;3;1;2;1;2] 8%N 1 2) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase
  ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;4;6;3;1;2;1;2;3] 9%N 1 4) ptMiss)))))))) ptMiss))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss
  (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;4;3;1;2;1;2;7;1;1] 8%N 3 2) ptMiss))))) ptMiss))) ptMiss)))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss
  (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;4;3;1;2;1;2;2;7;1;1] 8%N 3 2) ptMiss))))) ptMiss))) (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;4;3;1;2;1;2;2;7] 8%N 2 2) (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;4;3;1;2;1;2;2;7;2] 8%N 1 2) ptMiss)))))))) (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;6;6;4;6;2;3;4;3;1;2;1;2;2;2;1] 8%N 1 2) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;4;3;1;2;1;2;2;2;6] 8%N 2 2) ptMiss))))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;6;6;4;6;2;3;4;3;1;2;1;2;2;2;1;7] 8%N 2 2) ptMiss))))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;4;3;1;2;1;2;2;2;1;2;1] 8%N 1 2) ptMiss))))) ptMiss))))))) (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;4;3;1;2;1;2;2;1] 8%N 1 2) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss
  (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;4;3;1;2;1;2;2;6] 8%N 2 2) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;4;3;1;2;1;2;2;6;1;4] 8%N 2 2) ptMiss))))) ptMiss))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;5;8;7;2;4;2;3]
  9%N 6 5) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;4;3;1;2;1;2;2;6;7] 8%N 2 2) ptMiss))))) ptMiss))))))))) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;4;3;1;2;1;2;2;1;2;1] 8%N 1 2) ptMiss)))))
  (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;4;3;1;2;1;2;2;1;1] 8%N 1 2) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;4;3;1;2;1;2;2;1;6] 8%N 2 2) (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;4;3;1;2;1;2;2;1;6;2] 8%N 1 2) ptMiss))))))))
  (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;4;3;1;2;1;2;2;1;1;1] 8%N 1 2) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;5;8;7;2;4;2;4;3] 9%N 3 5) ptMiss))))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;4;3;1;2;1;2;2;1;1;1;1] 8%N 1 2)
  ptMiss)))))))))))))) (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;4;3;1;2;1;2;1] 8%N 1 2) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;6;6;4;6;2;3;4;3;1;2;1;2;4;1;3;2] 8%N 1 2) ptMiss)))))))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;4;3;1;2;1;2;4;3] 8%N 2 2) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;4;3;1;2;1;2;4;3;3;1] 8%N 1 2) ptMiss)))))
  (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;4;3;1;2;1;2;4;3;2] 8%N 1 2) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;4;3;1;2;1;2;4;3;7;2] 8%N 1 2) ptMiss)))))))) ptMiss))))))))) (ptCase ptMiss (ptCase ptMiss
  (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;4;3;1;2;1;2;6;1;4] 8%N 2 2) ptMiss))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;4;3;1;2;1;2;6;1;2;1] 8%N 1 2) ptMiss))) ptMiss)))))
  (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;4;3;1;2;1;2;6;3;1] 8%N 1 2) ptMiss))))) (ptCase (ptHit [1;1;2;1;2;4;6;3;1;1;7] 9%N 5 4) (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;4;6;3;1;1;7;5] 9%N 1 4) ptMiss))))))))))) (ptCase (ptPop
  (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;4;3;1;2;1;2;1;7] 8%N 2 2) ptMiss))))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;4;3;1;2;1;2;1;2;1] 8%N 1 2) (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;6;6;4;6;2;3;4;3;1;2;1;2;1;2;1;1] 8%N 1 2) ptMiss)))))))) (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;4;3;1;2;1;2;1;1] 8%N 1 2) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;6;6;4;6;2;3;4;3;1;2;1;2;1;1;2;6] 8%N 2 2) ptMiss))))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;4;3;1;2;1;2;1;1;2;1;1] 8%N 1 2) ptMiss)))))))) (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;4;3;1;2;1;2;1;1;1] 8%N 1 2) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase
  ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;4;3;1;2;1;2;1;1;1;7] 8%N 2 2) ptMiss))))) ptMiss))) ptMiss)))))))))))))))) ptMiss))))))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;4;3;2;1] 8%N 1 2) (ptCase ptMiss (ptCase
  (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;4;3;2;1;2;2;1] 8%N 1 2) ptMiss))))) (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;4;3;2;1;2;1] 8%N 1 2) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase
  ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;4;3;2;1;2;4;3;1;1] 8%N 3 2) ptMiss))))) ptMiss))) (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;4;3;2;1;2;4;3] 8%N 2 2) ptMiss))))) ptMiss))) (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;6;6;4;6;2;3;4;3;2;1;2;1;1] 8%N 1 2) ptMiss)))))))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;4;3;2;1;1;2;1] 8%N 1 2) ptMiss))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss
  (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;3;2;1;1;2;2;1;1;10] 8%N 2 3) ptMiss))))) ptMiss))) ptMiss))))))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss
  (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;4;2;1;1;4;7] 9%N 4 6) ptMiss))))) ptMiss))))))))))))))))))))) ptMiss))).

Definition ptSub_15 : PTrie :=
  (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;1;6] 8%N 2 2) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss
  (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;8;6;4;1;2;1;2;2;1] 9%N 3 8) ptMiss))))) ptMiss))) ptMiss))) (ptCase ptMiss (ptCase
  ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;8;6;4;1;2;1;1;2] 9%N 1 8) ptMiss)))))))))))))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;6;6;4;6;2;3;1;6;1;7;1;2;3] 8%N 3 2) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;1;6;1;7;1;2;3;2;2;1] 8%N 1 2) ptMiss))) ptMiss))))) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;6;6;4;6;2;3;1;6;1;7;1;2;3;4;1] 8%N 1 2) ptMiss))))) ptMiss)))))))))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;1;2;4;3;1;1;2;2;1;3;3;2;1] 9%N 2 4) ptMiss))))) ptMiss))))))) ptMiss))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;1;6;1;7;7;4;3] 8%N
  1 2) ptMiss)))))))) ptMiss))))))))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;1;6;1;7;1;2;1;3;1] 8%N 1 2) ptMiss)))))
  ptMiss))))))) ptMiss))))))) ptMiss))) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;1;6;1;2;1;2] 8%N 1 2) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;1;6;1;2;1;7] 8%N 2 2) (ptCase ptMiss (ptCase
  ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;1;6;1;2;1;7;7] 8%N 2 2) (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;1;6;1;2;1;7;7;2] 8%N 1 2) ptMiss)))))))) ptMiss))))))))) ptMiss)))))) (ptCase ptMiss
  (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;1;6;1;2;7] 8%N 2 2) (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;1;6;1;2;7;2] 8%N 1 2) ptMiss))))))) ptMiss))))))))))) ptMiss)))))).

Definition ptSub_16 : PTrie :=
  (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss
  (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;4;10;6] 9%N 1 1) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss
  (ptCase (ptHit [1;1;2;1;2;4;10;6;1;7] 9%N 2 1) ptMiss))))) (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;4;10;6;1;2;1] 9%N 1 1) ptMiss))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase
  (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;4;10;6;1;6;1;2;1;1] 9%N 1 1) ptMiss)))))) ptMiss))))) ptMiss)))))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;1;2;4;10;6;1;1;4;3] 9%N 2 1) ptMiss))))) ptMiss))) (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;4;10;6;1;1;1;1] 9%N 1 1) ptMiss)))))))))))))))))))) ptMiss))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss
  (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;4;9;4;1;1] 9%N 1 1) ptMiss)))))) ptMiss))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss
  (ptCase (ptHit [1;1;2;1;2;4;9;1;2;1;2;1] 9%N 1 1) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;4;9;1;2;1;2;1;2;1] 9%N 1 1) ptMiss))))) ptMiss)))))))))) ptMiss)))))) ptMiss)))))))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss
  (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;4;3;1;2;1;8] 9%N 2 1) ptMiss))))) (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;4;3;1;2;1;3;1] 9%N 1 1) (ptCase
  (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;8;6;3] 9%N 3 6) ptMiss))))) ptMiss))))))))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;4;3;1;2;1] 9%N 4 1) ptMiss)))))))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase
  ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;3;1;1;3;4;2] 10%N 8 12) ptMiss))))) ptMiss))))) (ptCase (ptPop (ptCase
  ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;5;8;7;4;3;3;2;1;2] 9%N 3 2) ptMiss))))) ptMiss))) ptMiss)))) ptMiss))) ptMiss))) ptMiss)))))))))
  ptMiss))) ptMiss)))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;4;3;1;2;4;1;1] 9%N 3 1) ptMiss))))) ptMiss))) (ptCase
  ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;4;3;1;2;4;8] 9%N 2 1) ptMiss))))) ptMiss))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;4;3;1;2;4;2;1] 9%N 1 1) ptMiss)))))))))))
  (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;4;3;1;2;2;1;1;4;4] 9%N 2 1) ptMiss)))))
  ptMiss))) (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;4;3;1;2;2;1;1;5] 9%N 1 1) ptMiss)))))))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;4;3;1;2;5;3] 9%N 3 1) ptMiss)))))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase
  (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;4;3;1;2;1;2;1;2;1] 9%N 3 1) ptMiss))))) ptMiss))) (ptCase (ptHit [1;1;2;1;2;4;3;1;2;1;2;1] 9%N 3 1) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;1;2;4;3;1;2;1;2;1;8] 9%N 2 1) ptMiss))))) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;4;3;1;2;1;2;1;3;2;1;1] 9%N 1 1) ptMiss)))))))) ptMiss))))))))) ptMiss))))) (ptCase ptMiss (ptCase ptMiss (ptCase
  (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;4;3;1;2;2;1;2] 9%N 1 1) ptMiss))))) ptMiss))))))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss
  (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;8;3;1;1;3;1] 9%N 3 6) (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;8;3;1;1;3;1;3] 9%N 1 6) ptMiss)))))))) (ptCase ptMiss (ptCase
  (ptHit [1;1;2;2;6;1;1;3;4;2;1;1;5;4;4;1] 9%N 1 3) ptMiss))))))))))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;4;3;1;7;3;6] 9%N 4 1) (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;1;2;4;3;1;7;3;6;4] 9%N 1 1) ptMiss)))))))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;4;2;1;1;5;2;1;2;3] 9%N 1 3) (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;4;2;1;1;5;2;1;2;3;1] 9%N 1 3) ptMiss))))))))))) (ptCase ptMiss
  (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;8;6;5;2;2;7] 9%N 3 5) ptMiss))))))) ptMiss)))))))) ptMiss)))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase
  ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;8;1;2;1] 9%N 4 6) ptMiss))))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;8;6;4;2;2;2;1] 9%N 2 5)
  ptMiss)))))))) ptMiss)))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;8;1;2;1;1;2;1] 9%N 3 6) ptMiss))))) ptMiss)))
  (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;8;1;2;1;1] 9%N 3 6) ptMiss))))) ptMiss))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;8;6;4;4] 9%N 1 5) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;8;6;4;9] 9%N 2 5) ptMiss))))) (ptCase (ptPop (ptCase
  ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;8;6;4;4;2;1] 9%N 1 5) ptMiss))))) (ptCase (ptHit [1;1;2;2;6;6;4;6;2;8;6;4;4;1] 9%N 1 5) ptMiss))))))))))) ptMiss))) (ptCase (ptHit [1;1;2;1;2;4;3;1;3] 9%N 1 1) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase
  (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;6;6;4;4;8;7;1;1;8;2;1;4;1;8] 9%N 2 6) ptMiss))))) ptMiss))))))))) ptMiss))) ptMiss)))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase
  (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;8;6;4;1;2;4;2;7] 9%N 2 5) ptMiss))))) ptMiss))) ptMiss)))))))))) ptMiss))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss
  (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;8;1;4;4;1] 9%N 1 6) (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;8;1;4;4;1;1] 9%N 1 6) ptMiss)))))))) (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;8;1;4;3] 9%N 1 6) ptMiss))))))))))) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase
  ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;8;1;2;1] 9%N 4 6) ptMiss)))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;8;6;4;8] 9%N 4 5) ptMiss)))) ptMiss)))))))) (ptCase (ptHit
  [1;1;2;1;2;4;3;1;8] 9%N 2 1) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;4;3;1;8;1;2;1] 9%N 1 1) ptMiss))) ptMiss))))) (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;4;3;1;8;2] 9%N 1 1) ptMiss)))))))) (ptCase ptMiss (ptCase ptMiss
  (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;4;2;1;1;10] 9%N 4 3) ptMiss))))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;8;6;10] 9%N 3 5) (ptCase ptMiss (ptCase (ptPop
  (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;8;6;10;4;1;7] 9%N 2 5) ptMiss))))) ptMiss))) ptMiss))))))) ptMiss)))))))))) (ptCase ptMiss (ptCase
  (ptHit [1;1;2;1;2;4;3;1;3;1;1] 9%N 1 1) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;4;3;1;3;1;1;1;1] 9%N 1 1) ptMiss))))))))))))))))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop
  (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;4;3;1;1;2;2;1] 9%N 2 1) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;4;3;1;1;2;2;1;2;2;1] 9%N 1 1) ptMiss)))))
  (ptCase (ptHit [1;1;2;1;2;4;3;1;1;2;2;1;2;1] 9%N 1 1) ptMiss)))))))))))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss
  (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;4;1;7;8;2;4;2;1] 9%N 4 3) ptMiss))))) ptMiss))))) ptMiss))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase
  ptMiss (ptCase (ptHit [1;1;2;2;1;7;1;1;2;1;2;4;4;1;8] 10%N 3 8) ptMiss))))) ptMiss))))) ptMiss)))))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;4;1;7;8;1;4]
  9%N 10 3) ptMiss))))) ptMiss))) ptMiss))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;3;1;2;3;3;1;4;7;2;7]
  10%N 1 7) ptMiss))))) ptMiss)))))))))) ptMiss))))))))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss
  (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;7;1;1;2;1;2;4;4;1;15] 10%N 2 8) (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;3;1;1;4;2;2;2;6;4;3] 10%N 5 12) ptMiss)))))))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase
  ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;3;1;1;4;2;2;2;9;1;3] 10%N 5 12) ptMiss))))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;7;1;1;2;1;2;4;4;1;10;1;1] 10%N 1 8) ptMiss)))))))))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase
  ptMiss (ptCase (ptHit [1;1;2;2;1;7;1;1;2;1;2;4;4;1;10;1] 10%N 3 8) ptMiss))))) ptMiss))))))))) ptMiss))) (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;4;3;1;1;2;2;7] 9%N 5 1) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;1;2;4;3;1;1;2;2;7;4;4] 9%N 2 1) ptMiss))))) ptMiss))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;4;3;1;1;2;2;7;11] 9%N 2 1) ptMiss))))) ptMiss))) (ptCase (ptHit [1;1;2;1;2;4;3;1;1;2;2;7;5] 9%N 1 1) (ptCase ptMiss
  (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;4;3;1;1;2;2;7;5;2;1] 9%N 1 1) ptMiss))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;7;2;1;3;1;4;6;1;1] 9%N 3 6) ptMiss))))) (ptCase ptMiss
  (ptCase (ptHit [1;1;2;1;2;4;3;1;1;2;2;7;5;1;1] 9%N 1 1) ptMiss)))))))))))))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;4;3;1;1;2;2;1;6;4;1;1] 9%N 1
  1) (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;4;3;1;1;2;2;1;6;4;1;1;1] 9%N 1 1) ptMiss))))))) ptMiss))))) ptMiss))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;4;3;1;1;2;2;1;7] 9%N 6 1) ptMiss)))) ptMiss)))))))))))))))))))) (ptCase (ptPop
  (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;4;3;1;1;4;1;1] 9%N 4 1) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase
  ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;4;3;1;1;4;1;1;5;5;3] 9%N 2 1) (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;7;2;1;4;2;1;2;4;1;1] 9%N 4 6) ptMiss)))))))) ptMiss))) ptMiss))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss
  (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;7;2;1;4;2;1;2;2;3;8] 9%N 2 6) ptMiss))))) ptMiss))))))))))))
  ptMiss)))))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;4;3;1;1;4;1;1;4;2;1] 9%N 1 1) ptMiss))))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;1;2;4;3;1;1;4;1;1;4;1;1;1] 9%N 1 1) ptMiss))))))))))))))))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop
  (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;3;1;2;3;3;1;1;4;1;1;2;2;1;4] 10%N 1 7) ptMiss)))))))) ptMiss))) ptMiss))))))) ptMiss))) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss
  (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;4;3;1;1;4;1;1;4;7] 9%N 2 1) ptMiss)))) ptMiss))))) ptMiss)))) ptMiss)))))))))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase
  ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;8;6;5;6] 9%N 2 6) ptMiss)))) ptMiss)))))))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase
  ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;4;2;1;1;4;1;8;1;1] 9%N 4 3) ptMiss)))))))) ptMiss))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;1;2;4;3;1;2;1;3;4;8;2] 9%N 1 1) ptMiss)))))))) ptMiss))))))))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss
  (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;8;6;3;2;1;1;1] 9%N 3 6) ptMiss))))) ptMiss))) ptMiss))))))) ptMiss))))))) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop
  (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;8;1;2;2;1;6] 9%N 3 6) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;8;1;2;2;1;6;3;1] 9%N 1 6) ptMiss))))))))) ptMiss))))) ptMiss))) (ptCase ptMiss (ptCase (ptPop (ptCase
  ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;8;6;10;2;5;1;1] 9%N 4 5) ptMiss)))))))) ptMiss))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase
  ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;8;6;10;2;5;1;4] 9%N 2 5) ptMiss)))) ptMiss))))) ptMiss)))))) ptMiss)))))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;6;1;1;3;4;2;1;1;5;1] 9%N 12 3) ptMiss))))) ptMiss))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;4;3;1;2;1;2;4] 9%N 7 1) (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;4;3;1;2;1;2;4;7] 9%N 1 1) ptMiss))))))))
  (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;8;6;8] 9%N 3 6) ptMiss))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;4;3;1;2;1;3;2;4] 9%N 6 1) (ptCase ptMiss (ptCase
  ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;8;6;1;2;2;1] 9%N 3 6) ptMiss))))))) ptMiss)))))))))))))) ptMiss)))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss
  (ptCase (ptPop (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;4;3;1;1;2;1;2;2;2;1] 9%N 1 1) ptMiss))) ptMiss))) ptMiss))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss
  (ptCase (ptHit [1;1;2;1;2;4;3;1;1;2;1;2;2;1;1;4] 9%N 2 1) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;4;3;1;1;2;1;2;2;1;1;4;2;1] 9%N 1 1) ptMiss)))))))))) ptMiss))))) ptMiss))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop
  (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;4;3;1;1;2;1;2;2;1;4;1;4;1] 9%N 1 1) ptMiss))))) ptMiss))))))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss
  (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;4;3;1;1;2;1;2;2;1;8;7] 9%N 2 1) ptMiss))) ptMiss))))) ptMiss))))))))) ptMiss))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase
  ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;4;3;1;1;2;1;2;7;3;1] 9%N 3 1) ptMiss)))) ptMiss))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;4;3;1;1;2;1;2;7;4] 9%N 3 1) ptMiss)))))
  ptMiss)))))))))) ptMiss))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;4;3;1;1;2;2;1;1] 9%N 5 1) ptMiss)))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase
  ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;7;1;1;2;1;2;4;2;1;4;2;1;2] 10%N 1 8) ptMiss)))))))))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss
  (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;4;3;1;1;2;2;6;4;2;2;1;1] 9%N 1 1) ptMiss))) ptMiss))))) ptMiss))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;7;1;1;2;1;2;4;2;1;4;2;1] 10%N
  4 8) ptMiss))))) ptMiss))))))))) ptMiss))))))))) ptMiss))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase
  ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;7;2;1;7;9;1] 9%N 3 6) (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;7;2;1;7;9;1;3] 9%N 1 6) ptMiss)))))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;7;2;1;7;8;4] 9%N 2 6) ptMiss))))
  ptMiss))))) ptMiss)))) ptMiss))) ptMiss))) ptMiss))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop
  (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;4;1;7;4;2;2;1;5;1] 9%N 1 3) ptMiss))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;4;1;7;4;2;2;1;5;2;1] 9%N 1 3) ptMiss)))) ptMiss)))))))) ptMiss)))))))) ptMiss)))))))))))))) (ptCase ptMiss
  (ptCase (ptHit [1;1;2;1;2;4;3;1] 9%N 4 1) ptMiss)))))))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss
  (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;2;3;3;1;1;4;1;5;3] 9%N 3 1) ptMiss)))))))) ptMiss))) ptMiss)))) (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;2;3;3;1;1;4;2]
  9%N 1 1) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;2;3;3;1;1;4;2;7;2] 9%N 1 1) ptMiss)))))))) ptMiss))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;1;2;2;3;3;1;1;4;2;1;1] 9%N 1 1) ptMiss)))))))))))) ptMiss)))))))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop
  (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;2;3;3;1;8;2;1;5;1] 9%N 1 1) ptMiss))) ptMiss))))) ptMiss)))))) ptMiss))) ptMiss))) ptMiss)))) ptMiss))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss
  (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;7;1;1;2;2;1;1;2;1] 9%N 4 3) ptMiss))))) ptMiss))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss
  (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;2;3;3;1;3;1;2;2;1] 9%N 2 1) ptMiss)))))) ptMiss))))) ptMiss))) (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;2;3;3;1;3] 9%N 4 1) ptMiss))))) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss
  (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;4;6;3;1;1;2;1;4] 10%N 2 7) ptMiss)))))))) ptMiss)))))) (ptCase (ptHit [1;1;2;2;6;1;1;3;7;1;4;5] 9%N 5 3) (ptCase ptMiss
  (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;4;3;1;2;1;2;1;2;7] 9%N 2 5) ptMiss))))) (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;6;6;4;6;2;3;4;3;1;2;1;2;1;2;2;1] 9%N 1 5) ptMiss))))) ptMiss))))))) (ptCase (ptHit [1;1;2;2;6;1;1;3;7;1;4;5;5] 9%N 1 3) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss
  (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;4;3;1;2;1;2;2;1;6;3] 9%N 1 5) ptMiss))))) ptMiss))))))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;7;1;4;5;5;2;1] 9%N 1 3) (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;7;1;4;5;5;2;1;1] 9%N 1 3) ptMiss))))))))
  (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;7;1;4;5;5;1;2;1] 9%N 1 3) ptMiss))))) (ptCase (ptHit [1;1;2;2;6;1;1;3;7;1;4;5;5;1;1] 9%N 1 3) ptMiss))))))))))))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss
  (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;4;3;6;4;2;2;1;1] 9%N 5 5) ptMiss))) ptMiss)))))))) ptMiss))) (ptCase (ptPop
  (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;4;3;6;4;2;1;2;3] 9%N 3 5) ptMiss))))) ptMiss)))))))) ptMiss))))) (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;6;6;4;6;2;3;4;3;6] 9%N 9 5) ptMiss))))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;7;1;4;5;5] 9%N 3 3) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss
  (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;4;3;1;2;1;2;2;2;6;3] 9%N 1 5) ptMiss))))) (ptCase (ptHit [1;1;2;2;6;1;1;3;7;1;4;5;5;2;4;2] 9%N 1 3) ptMiss)))))))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase
  ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;4;3;1;2;1;2;2;2;1;2;1] 9%N 4 5) ptMiss)))))))) ptMiss))) ptMiss)))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;6;6;4;6;2;3;4;3;1;2;1;2;2;1;3;1] 9%N 1 5) ptMiss))))) (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;4;3;1;2;1;2;2;1;2] 9%N 1 5) ptMiss))))))))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss
  (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;7;1;4;4;4;5;4] 9%N 2 3) (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;7;1;4;4;4;5;4;2] 9%N 1 3) ptMiss)))))))) ptMiss))) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;7;1;4;4;4;7;1] 9%N 1
  3) ptMiss))))) (ptCase (ptHit [1;1;2;2;6;1;1;3;7;1;4;4;4;6] 9%N 1 3) (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;7;1;4;4;4;6;1] 9%N 1 3) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;7;1;4;4;4;6;6] 9%N 2 3) ptMiss))))) (ptCase ptMiss
  (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;7;1;4;4;4;6;1;1;1] 9%N 1 3) ptMiss)))))))))))))))) ptMiss)))))))))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss
  (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;9;8;1;4;7] 10%N 4
  12) ptMiss))))) ptMiss))) (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;2;3;3;1;2;2;3;9;4] 9%N 3 1) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;2;3;3;1;2;2;3;9;4;2;4] 9%N 2 1) ptMiss))))) ptMiss))) (ptCase (ptPop (ptCase ptMiss
  (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;2;3;3;1;2;2;3;9;4;4;1] 9%N 1 1) ptMiss))))) ptMiss))))))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;9;8;1;5;1] 10%N 7 12) ptMiss))))
  ptMiss)))))))))))))) ptMiss))) ptMiss))))) ptMiss))) ptMiss))))))))))) ptMiss))) ptMiss)))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;4;3;4] 9%N 2 1) ptMiss))))) ptMiss))) ptMiss))) (ptCase
  ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;4;9] 9%N 4 1) ptMiss))))) ptMiss))) ptMiss))) (ptCase (ptHit [1;1;2;1;2;4] 9%N 5 1) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss
  (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;4;6;2;1] 9%N 1 1) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;4;6;2;4;3] 9%N 2 1) ptMiss))))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss
  (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;4;6;2;6;7;7] 9%N 2 1) ptMiss))))) ptMiss)))))))))
  ptMiss))))))))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;4;6;2;1;4;3] 9%N 2 1) ptMiss))))) (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;4;6;2;1;6] 9%N 2 1) ptMiss))))) (ptCase ptMiss (ptCase (ptHit
  [1;1;2;1;2;4;6;2;1;1;1] 9%N 1 1) ptMiss))))))))))) ptMiss)))) ptMiss))))))))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase
  ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;7;2;5;2;8;2;3;2;1] 9%N 1
  2) ptMiss))))) ptMiss)))))))))) ptMiss)))))) (ptCase (ptHit [1;1;2;2;1;7;2;5;2;3] 9%N 2 2) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase
  ptMiss (ptCase (ptHit [1;1;2;2;1;7;2;5;2;3;1;4;7] 9%N 2 2) ptMiss))))) ptMiss))))))))) ptMiss))) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;7;2;5;2;3;3;1] 9%N 1 2) ptMiss))))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss
  (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;7;2;5;2;3;2;2;6] 9%N 2 2) ptMiss))))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;7;2;5;2;3;2;2;1;1] 9%N 1 2) ptMiss)))))))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss
  (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;4;2;2;1;6;3;1;2;2] 10%N 1 9) ptMiss))))) ptMiss))))))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss
  (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;7;1;4;7;3;3;1;1] 10%N 3 8) ptMiss))))) ptMiss)))))))))))))))))) ptMiss))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss
  (ptCase (ptHit [1;1;2;2;1;7;2;5;2;1;6] 9%N 2 2) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;7;2;5;2;1;6;2;1;1;1] 9%N 1 2) ptMiss)))))))))))))))
  ptMiss))))) ptMiss))))))))) ptMiss))))) ptMiss)))))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss
  (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;2;1;2;6;1] 9%N 3 1) ptMiss))))) ptMiss))) ptMiss)))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase
  ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;5;1;3;2;4;2;1;3;4;2] 9%N 1 2) ptMiss)))))))) ptMiss))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;5;1;3;2;4;2;1;4] 9%N 1 2) (ptCase (ptPop (ptCase ptMiss (ptCase
  ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;5;1;3;2;4;2;1;9] 9%N 2 2) ptMiss))))) ptMiss))))))) ptMiss))))) ptMiss))) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase
  ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;2;2;6;7;2;2;2;1;2] 9%N 3 1) ptMiss))))) ptMiss))))))))) ptMiss))) (ptCase ptMiss
  (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;2;2;6;7;7] 9%N 1 1) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;5;1;3;2;4;3;2;1;1;1;1] 9%N 3 2) ptMiss))))) ptMiss))))))))) ptMiss))))))))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop
  (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;5;1;3;2;4;5;1] 9%N 3 2) ptMiss)))) ptMiss))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;5;1;3;2;4;6] 9%N 3 2) (ptCase
  (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;2;3;3;1;6;3] 10%N 3 12) ptMiss))))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;5;1;3;2;4;6;2;2;3] 9%N 2 2) ptMiss)))))
  (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;5;1;3;2;4;6;2;4] 9%N 2 2) ptMiss))))) ptMiss))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;5;1;3;2;4;6;3] 9%N 1 2) ptMiss)))))))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase
  (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;2;2;6;1;2;6;1;4;3;1] 9%N 1 1) ptMiss))))) ptMiss))))))) ptMiss))) (ptCase ptMiss (ptCase ptMiss
  (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;2;3;7;1;1;3] 9%N 3 6) ptMiss)))))))) ptMiss))))) ptMiss)))))))))))) ptMiss)))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop
  (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase
  (ptHit [1;1;2;1;2;2;1;3;2;10;1;3;3;1] 9%N 4 1) ptMiss)))))))) ptMiss))) ptMiss)))) ptMiss))))))))) ptMiss))) ptMiss)))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase
  (ptHit [1;1;2;1;2;2;1;3;1;3;1;2;1] 9%N 3 1) ptMiss))))) ptMiss))) ptMiss)))) ptMiss))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss
  (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;7;11;2;4] 9%N 3 5) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;7;11;2;4;4;1] 9%N 1 5) ptMiss))))) (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;7;11;2;4;3] 9%N 1 5) ptMiss)))))))) ptMiss)))
  (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;6;6;4;6;2;8;6;4;4;4;1;1;4] 10%N 4 11) ptMiss)))))))) ptMiss))) ptMiss))) ptMiss))))) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;7;11;2;3;5] 9%N 1 5) ptMiss))))))) ptMiss)))))))) (ptCase ptMiss (ptCase
  ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;2;1;3;1;3;1;2;1;8] 9%N 2 1) ptMiss))) ptMiss))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;1;2;2;1;3;1;3;1;2;1;2;1] 9%N 3 1) ptMiss)))) ptMiss))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;2;1;3;1;3;1;2;1;2;4;4] 9%N 1
  1) ptMiss)))))))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;2;1;3;1;3;1;2;1;2;2;1;2] 9%N 3 1) (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;2;1;3;1;3;1;2;1;2;2;1;2;3] 9%N 1 1) ptMiss)))))))) ptMiss))) ptMiss))))
  ptMiss))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;2;1;3;1;3;1;7;4] 9%N 3 1) ptMiss))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;7;11;8] 9%N 6 5) ptMiss))))
  ptMiss)))))))))))))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;2;1;3;1;3;2;1;1;2;1] 9%N 1 1) ptMiss))) ptMiss))))) (ptCase ptMiss (ptCase (ptHit
  [1;1;2;1;2;2;1;3;1;3;2;1;2] 9%N 1 1) ptMiss))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;1;2;2;1;3;1;3;2;1;7;5;1] 9%N 1 1) ptMiss))))) (ptCase (ptHit [1;1;2;1;2;2;1;3;1;3;2;1;7;4] 9%N 1 1) ptMiss)))))))) ptMiss))) ptMiss))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;2;1;3;1;3;2;2;1;1] 9%N 3 1) ptMiss)))))
  ptMiss)))))))))))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;4;3;1;3;5] 10%N 3 7) ptMiss)))))))) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase
  ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;2;1;3;1;5;2;1;1] 9%N 1 1) ptMiss)))))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;6;6;4;6;2;3;7;10;2;4;1] 9%N 1 5) ptMiss))))) ptMiss))))))) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;2;1;3;1;5;1;2;1] 9%N 1 1) ptMiss))))) ptMiss))))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss
  (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;2;1;3;1;9;1;1] 9%N 3 1) ptMiss))))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase
  (ptHit [1;1;2;2;6;6;4;6;2;8;6;5;2;2;1;1] 10%N 4 11) ptMiss)))))))) ptMiss))) ptMiss))) ptMiss)))) (ptCase (ptHit [1;1;2;1;2;2;1;3;1;9] 9%N 2 1) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;1;2;2;1;3;1;9;2;2;1] 9%N 1 1) ptMiss))))) ptMiss)))))))))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;6;6;4;4;8;5;3;1;1;3;4;1;4;1;1] 9%N 3 6) ptMiss))))) ptMiss))) ptMiss)))) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;3;1;1;3;4;1;1;2;1] 9%N 3 6) ptMiss)))) (ptCase ptMiss (ptCase ptMiss
  (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;8;2;1;4;1] 10%N 6 12) ptMiss))))) ptMiss))))))))) (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;7;5;8] 9%N 2 5) ptMiss))))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;3;1;1;3;4;2] 9%N 1
  6) (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;3;1;1;3;4;2;1] 9%N 1 6) ptMiss)))))))) (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;7;5;2] 9%N 1 5) (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;7;5;2;1] 9%N 1 5) ptMiss)))))))))))))) (ptCase (ptPop (ptCase ptMiss
  (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;2;1;2;6;3;9] 9%N
  2 1) ptMiss)))) ptMiss)))))))))) ptMiss)))))))) ptMiss)))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop
  (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;8;8;9;3] 10%N 1 12) ptMiss))))))))))) ptMiss)))
  (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;7;5;1;6;1;2;2;1] 9%N 1 5) ptMiss))) ptMiss))))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;6;6;4;6;2;3;7;5;1;6;1;8] 9%N 2 5) ptMiss))))) ptMiss))))))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;8;6;5;2;1;7]
  10%N 5 11) ptMiss)))))))) ptMiss))) ptMiss))) ptMiss))))) ptMiss)))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop
  (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;7;4;4;6;3;2] 9%N 3 5) ptMiss))))) ptMiss)))))))))))))))))) ptMiss))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;2;1;3;7] 9%N 3 1) ptMiss)))))))) (ptCase (ptPop (ptCase ptMiss
  (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase
  (ptPop (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;10;4;4;1;2;1;2;1] 9%N 6 3) ptMiss))) ptMiss))))) ptMiss))))))))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;6;1;1;3;10;4;4;1;5;1] 9%N 5 3) ptMiss)))))))) ptMiss))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;2;1;8;1;1;8;2] 9%N 1 1) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;1;2;2;1;8;1;1;8;2;1;1] 9%N 1 1) ptMiss))))))))) ptMiss)))))))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;2;1;11;3;1;1;3;1] 9%N 1 1) ptMiss))))) ptMiss)))))
  (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;5;1;2;4;8;4;1;1;2;1] 9%N 1
  3) ptMiss))) ptMiss))))) ptMiss))))))))) ptMiss))))))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss
  (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;2;1;8;1;1;2;1;2;1;2;4] 9%N 3 1) ptMiss)))))))) ptMiss))) ptMiss)))) ptMiss))) ptMiss))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss
  (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;10;4;4;1;2;1;4] 9%N 6 3) (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;10;4;4;1;2;1;4;6] 9%N 1 3) ptMiss))))))))))) ptMiss))) ptMiss))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase
  ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;2;1;8;1;1;2;1;2;1] 9%N 6 1) ptMiss))) ptMiss))))) ptMiss))))))))) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;2;1;8;1;1;3] 9%N 4 1) ptMiss))))) (ptCase ptMiss
  (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;10;4;4;1;3;3;1;1] 9%N 1 3) ptMiss)))) ptMiss))))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss
  (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;2;1;8;1;1;3;4;8] 9%N 2 1) (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;2;1;8;1;1;3;4;8;2] 9%N 1 1) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase
  (ptHit [1;1;2;1;2;2;1;8;1;1;3;4;8;7] 9%N 2 1) ptMiss))))) ptMiss))))))))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;10;4;4;1;8;8] 9%N 2 3) ptMiss))))) ptMiss)))))))))))) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss
  (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;2;1;8;1;1;3;1;2;2;1;1;1] 9%N 1 1) ptMiss)))) ptMiss)))) ptMiss)))))))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop
  (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;2;1;8;1;1;3;8] 9%N 2 1) (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;2;1;8;1;1;3;8;2] 9%N 1 1) ptMiss)))))) ptMiss))) ptMiss))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase
  ptMiss (ptCase (ptHit [1;1;2;1;2;2;1;8;1;1;2;4;4] 9%N 1 1) ptMiss))))) ptMiss)))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;2;1;8;4;1;3] 9%N 9 1) ptMiss))))) ptMiss))) ptMiss)))))))))))) (ptCase (ptPop (ptCase ptMiss (ptCase
  (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;2;1;6;3;1;1;6] 9%N 1 1) ptMiss)))))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss
  (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;2;1;6;3;1;1;4;4;2] 9%N 1 1) ptMiss))))))) ptMiss)))) ptMiss)))))))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase
  ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;1;7;7;4;2;2] 9%N 1 5) ptMiss)))))))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;2;1;6;3;2;3] 9%N 6 1) ptMiss)))))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss
  (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;2;1;6;3;2;4;2;1;3] 9%N 1 1) ptMiss)))))))) ptMiss))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase
  (ptHit [1;1;2;1;2;2;1;6;3;2;4;2;4] 9%N 2 1) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;2;1;6;3;2;4;2;4;8;2] 9%N 1 1) ptMiss)))))))) ptMiss))) ptMiss))))))) ptMiss)))
  (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;2;1;6;3;2;4;3] 9%N 1 1) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;2;1;6;3;2;4;8] 9%N 2 1) ptMiss))))) ptMiss)))))))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss
  (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;1;7;7;4;3;3;1] 9%N 1 5) ptMiss))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;1;7;7;4;3;3;1;2] 9%N 1 5)
  ptMiss))))) ptMiss))))))) ptMiss))))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;3;1;2;1;6;3;1;2;1] 9%N 6 6) ptMiss)))) ptMiss)))))
  ptMiss)))))))))))))))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;2;1;8;3;1;4;1] 9%N 5 1) ptMiss))))) ptMiss))) ptMiss))) (ptCase
  (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;2;1;8;8;3;1;8;2] 9%N 1 1) ptMiss)))
  ptMiss)))))))) ptMiss))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;2;1;8;8;3;1;3] 9%N 4 1) ptMiss))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop
  (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;2;1;8;8;3;1;3;8] 9%N 2 1) ptMiss))) ptMiss))) ptMiss))))) ptMiss))))))))) ptMiss))) ptMiss)))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase
  ptMiss (ptCase (ptHit [1;1;2;1;2;2;1;8;3;1;2;4;2] 9%N 1 1) ptMiss)))))))) ptMiss))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;3;1;2;1;1;1;1;3] 9%N 10 6) ptMiss))))))))
  ptMiss))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;7;1;4;5;5] 10%N 3 9) ptMiss))))) ptMiss))))))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;2;1;8;3;1] 9%N 4 1) ptMiss))))))) (ptCase ptMiss (ptCase ptMiss
  (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase
  ptMiss (ptCase (ptHit [1;1;2;2;1;5;8;7;2;1;7;4;1] 11%N 2 14) ptMiss))))) ptMiss))))))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;1;7;5;4;4;1;2;2;1] 9%N 1 5) ptMiss))) ptMiss)))))
  (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;1;7;5;4;4;1;3] 9%N 1 5) ptMiss)))))))) ptMiss))) (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;2;1;8;6;4;1] 9%N 1 1) ptMiss)))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss
  (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;2;1;8;6;4;1;2;1;2] 9%N 1 1) ptMiss))))) ptMiss))))))) ptMiss))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;6;6;4;6;2;3;1;7;5;4;5;1] 9%N 1 5) ptMiss))))) (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;1;7;5;4;4] 9%N 1 5) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;1;7;5;4;4;2;1] 9%N 1 5) ptMiss))))) ptMiss)))))) (ptCase ptMiss (ptCase
  (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;1;7;5;4;10] 9%N 2 5) ptMiss)))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;6;6;4;6;2;3;1;7;5;4;10;2] 9%N 3 5) ptMiss))))) ptMiss))))))))) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;2;1;8;6;10;2] 9%N 1 1) ptMiss))))))) ptMiss)))))))))) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase
  ptMiss (ptCase (ptHit [1;1;2;1;2;2;1;8;3;1] 9%N 6 1) ptMiss))))) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;2;1;8;6;3;4] 9%N 5 1)
  ptMiss))))) ptMiss))))))))) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss
  (ptCase (ptHit [1;1;2;1;2;2;1;11;1;3;2;5;7] 9%N 2 1) ptMiss))))) ptMiss))))))))) ptMiss))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;2;1;11;1;3;2;1;1] 9%N 3 1) ptMiss))))) ptMiss)))))))) ptMiss))))))))))) (ptCase (ptPop
  (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase
  ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;1;6;4;3;10;1] 9%N 3 5) ptMiss)))) ptMiss))))) ptMiss))))))) ptMiss)))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;10;4;5;4] 9%N 4
  3) ptMiss))))))) ptMiss)))))))))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase
  ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;2;1;11;3;2;1;7;4] 9%N 3 1) ptMiss))))) ptMiss)))))))))))) ptMiss)))) ptMiss)))))))) ptMiss)))))))))))))) (ptCase (ptPop (ptCase
  ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss
  (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;2;2;5;3;1;2;1;2] 9%N 4 1) ptMiss)))))))) ptMiss))) ptMiss)))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;2;2;5;3;2;1;2;1] 9%N 1 1)
  ptMiss))) ptMiss))))) ptMiss))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;2;2;5;3;3;1;1] 9%N 3 1) ptMiss))))) ptMiss))))))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase
  ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;2;3;3;1;6] 9%N 3 6) ptMiss))))) ptMiss))))) ptMiss))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss
  (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;2;2;5;3;3;7] 9%N 2 1) ptMiss)))) ptMiss))) ptMiss))))) (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;2;2;5;3;2] 9%N 2 1) (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;2;2;5;3;2;2] 9%N 1 1) (ptCase ptMiss (ptCase ptMiss
  (ptCase (ptHit [1;1;2;1;2;2;2;5;3;2;2;1] 9%N 1 1) ptMiss))))))))))))))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss
  (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;4;3;2;1;2;2;1;2;4] 9%N 2 5) ptMiss))) ptMiss)))))))) ptMiss))))) ptMiss)))))))) ptMiss))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase
  ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss
  (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;2;2;2;1;1;6;1;7;2;2;3] 9%N 2 1) ptMiss)))) ptMiss)))))))) ptMiss))) ptMiss))))) ptMiss))))) ptMiss)))))))) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop
  (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;2;2;5;3;3;7] 9%N 2 1) ptMiss)))) ptMiss))) ptMiss))) ptMiss))))) ptMiss)))))))) ptMiss))))) ptMiss)))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss
  (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;3;1;1;7;4;1] 9%N 5 1) ptMiss))))) ptMiss))) ptMiss))) (ptCase ptMiss (ptCase
  (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;1;7;1;4;7;3;8;8] 9%N 2 2) ptMiss)))) ptMiss))))) ptMiss))))))) ptMiss))) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss
  (ptCase (ptPop (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;7;1;4;7;2;2;3;3;2;1;1] 9%N 2 2) ptMiss))) ptMiss))))) ptMiss))) ptMiss)))))) ptMiss)))) ptMiss)))) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase
  (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;7;1;4;7;3;3;1;2;1] 9%N 1 2) ptMiss))))) ptMiss)))))))))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase
  ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;6;8;4;4;1;4] 9%N 1 6) ptMiss))))))))))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;7;1;4;7;3;5;1] 9%N 1 2) ptMiss))))) ptMiss))))))))) ptMiss))))))))))) ptMiss))) (ptCase ptMiss
  (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase
  ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;7;1;7;1;2;1;2;3;1;8] 9%N 2 2) ptMiss))) ptMiss)))) ptMiss)))) ptMiss)))))))) (ptCase ptMiss (ptCase ptMiss (ptCase
  (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;3;1;4;1;7;1;2;1;1;4;4] 9%N 1 1) ptMiss)))))))) (ptCase ptMiss (ptCase ptMiss (ptCase
  (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;7;1;1;1;4;2;4;4] 9%N 1 6) ptMiss))) ptMiss))))) ptMiss)))))) ptMiss))) ptMiss))) ptMiss))))))))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop
  (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;3;1;4;1;7;2;6] 9%N 5 1) ptMiss)))))))) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase
  ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;3;1;4;1;7;7;1;1] 9%N 6 1) ptMiss))))) ptMiss)))))) ptMiss)))) ptMiss))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;1;3;1;4;1;7;6;3;1] 9%N 3 1) ptMiss)))) ptMiss))) ptMiss))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;3;1;4;1;7;1;1;1;4] 9%N 2 1) ptMiss)))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop
  (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;3;1;4;1;7;1;1;1;4;2] 9%N 3 1) ptMiss))))) ptMiss)))))))) ptMiss))))) ptMiss))))))) ptMiss)))))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;3;1;4;8] 9%N 2 1)
  (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;3;1;4;8;2;2;1] 9%N 1 1) ptMiss))))) ptMiss)))))))))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase
  (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;7;1;7;1;1;2;4] 9%N 6 2) ptMiss))))) ptMiss))) ptMiss))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;7;1;7;4;3] 9%N 5 2) (ptCase ptMiss (ptCase
  ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;7;1;7;4;3;5;1;2;1] 9%N 1 2) ptMiss))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss
  (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;4;8;1;2;1;4;3;2;4;1] 9%N 1 3) ptMiss))))) ptMiss))))))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;6;6;4;4;8;7;1;1;10;1;1;2;4;4] 9%N 3 6) ptMiss))))) ptMiss))))))))))))))))))))) ptMiss))) ptMiss)))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;3;1;4;2;5;3]
  9%N 2 1) ptMiss))))) (ptCase ptMiss (ptCase (ptHit [1;1;2;1;3;1;4;2;7] 9%N 2 1) ptMiss))))) ptMiss))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;3;1;4;2;6] 9%N 2 1) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss
  (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;3;1;4;2;6;1;2;2;1] 9%N 1 1) ptMiss)))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase
  (ptHit [1;1;2;1;3;1;4;2;6;1;2;7;2] 9%N 3 1) ptMiss))))) ptMiss))))))))))))))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;3;1;4;2;6;2;1;1;1] 9%N 1 1)
  ptMiss))))))))))))))))) ptMiss)))))))))) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss
  (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;3;1;2;3;3;1;2;1;2;1;4] 9%N 1 1) ptMiss))))))))))) ptMiss))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;3;1;2;3;3;1;2;1] 9%N 4 1)
  (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;3;1;2;3;3;1;2;1;4] 9%N 1 1) ptMiss))))))))))) ptMiss))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase
  ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;3;1;2;3;3;1;2;7;1;1;1;4] 9%N 2 1) ptMiss)))) ptMiss)))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss
  (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;3;1;2;3;3;1;2;7;1;1;4;1] 9%N 3 1) ptMiss))))) ptMiss))) ptMiss)))))) ptMiss))))))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;3;1;2;3;3;1;2;2;7] 9%N 2 1)
  ptMiss)))) ptMiss))))))))))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss
  (ptCase (ptHit [1;1;2;2;1;7;1;1;2;1;2;4;7;8;4] 9%N 1 2) ptMiss)))))))) ptMiss))) ptMiss))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;3;1;1;4;2;2;1;1;2;1;1] 9%N 3 6) ptMiss))))) ptMiss))) (ptCase
  ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;7;1;1;2;1;2;4;7;4;1] 9%N 1 2) ptMiss))))))))))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;7;1;1;2;1;2;4;2;1] 9%N 3 2) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase
  ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;7;1;1;2;1;2;4;2;1;4;2;1] 9%N 1 2) ptMiss))))) ptMiss)))) (ptCase (ptHit [1;1;2;2;1;7;1;1;2;1;2;4;2;1;3] 9%N 1 2) ptMiss)))))))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss
  (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;3;1;2;3;3;1;4;7;3;2;1;1] 9%N 1 1) ptMiss)))))))) ptMiss)))) (ptCase (ptHit [1;1;2;1;3;1;2;3;3;1;4;7;2] 9%N 1 1)
  ptMiss)))))))) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;3;1;2;3;3;1;4;2;2;1;1] 9%N 1 1) ptMiss)))))))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;3;1;2;3;3;1;4;2;1;1] 9%N 1 1)
  ptMiss)))))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;3;1;2;3;3;1;4;6] 9%N 2 1) ptMiss))))) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;3;1;2;3;3;1;4;1;2;1] 9%N 1 1) ptMiss))))) (ptCase (ptHit
  [1;1;2;1;3;1;2;3;3;1;4;1;1] 9%N 1 1) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;7;1;1;2;1;2;4;1;4;2] 9%N 3 2) ptMiss))))) ptMiss))))))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase
  ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;7;1;1;2;1;2;4;2;1;7;4] 9%N 3 2) ptMiss))))) ptMiss)))))))))))) ptMiss)))) (ptCase (ptPop (ptCase
  ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;6;6;4;4;8;5;3;1;1;4;2;2;1;2;3;2;6] 9%N 2 6) ptMiss))))) ptMiss)))))) ptMiss)))))))))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;7;1;1;2;1;2;4;4;1] 9%N 1 2) ptMiss))))) (ptCase (ptHit [1;1;2;2;1;7;1;1;2;1;2;4;3] 9%N 1 2) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase
  ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;7;1;1;2;1;2;4;8;2] 9%N 1 2) ptMiss)))))))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;3;1;1;4;2;2;1;1;1] 9%N 3 6) ptMiss))))) (ptCase ptMiss (ptCase
  (ptHit [1;1;2;2;1;7;1;1;2;1;2;4;3;1;1] 9%N 1 2) ptMiss)))))))))))))) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss
  (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;3;1;2;3;3;1;1;2;1;2;2;4] 9%N 3 1) (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;3;1;2;3;3;1;1;2;1;2;2;4;3] 9%N 1 1) ptMiss))))))))))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase
  ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;3;1;2;3;3;1;1;2;1;2;7;1;1] 9%N 3 1) ptMiss)))) ptMiss))))) ptMiss))))))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;1;7;1;1;2;1;2;2;3;1;1;1;4] 9%N 3 2) ptMiss))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;7;1;1;2;1;2;2;3;1;1;1;4;3;2;1] 9%N
  3 2) ptMiss))))) ptMiss))) ptMiss)))) ptMiss))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;3;1;2;3;3;1;1;2;1;2;4;1;1] 9%N 3 1) ptMiss))))) ptMiss)))))))))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase
  (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;7;1;1;2;1;2;2;3;1;2;3;3] 9%N 3 2) ptMiss))))) ptMiss))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;1;7;1;1;2;1;2;2;3;1;2;3;2;1] 9%N 3 2) ptMiss))))) ptMiss))))))))) ptMiss))))) ptMiss))) ptMiss)))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;7;1;1;2;1;2;4;3] 9%N 3 2) ptMiss))))) (ptCase ptMiss (ptCase (ptPop
  (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptHit
  [1;1;2;1;3;1;2;3;3;1;2;4;4;3;3;2;1] 9%N 1 1) ptMiss))) ptMiss))))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;3;1;1;4;2;1;3;4;2;1;1] 9%N 2 6) ptMiss)))))))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;1;2;4;3;1;1;4;1;1;5;1;1;2] 10%N 1 7) ptMiss))))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;3;1;1;4;2;1;3;5;5;1] 9%N 1 6) ptMiss))))))))))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase
  ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;3;1;2;3;3;1;2;4;1;1;7;5;1] 9%N 1 1) ptMiss))))) ptMiss))))))) ptMiss))) ptMiss))) (ptCase (ptHit [1;1;2;1;3;1;2;3;3;1;2;4;1;1] 9%N 3 1) (ptCase ptMiss (ptCase ptMiss (ptCase
  (ptHit [1;1;2;2;1;7;1;1;2;1;2;9;1;4] 9%N 5 2) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;3;1;2;3;3;1;2;4;1;1;8] 9%N 2 1) ptMiss))))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;7;1;1;2;1;2;9;1;4;5] 9%N 1 2) ptMiss))))))))))) (ptCase ptMiss (ptCase ptMiss
  (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;3;1;1;4;4;2;5;10] 9%N 2 6) ptMiss))) ptMiss))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;6;6;4;4;8;5;3;1;1;4;4;2;5;4;1] 9%N 3 6) ptMiss)))) ptMiss))))) ptMiss))))))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;3;1;1;4;2;1;3;5;4] 9%N 2
  6) ptMiss))))) (ptCase ptMiss (ptCase (ptHit [1;1;2;1;3;1;2;3;3;1;2;4;8] 9%N 2 1) ptMiss))))) ptMiss))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;3;1;2;3;3;1;2;4;7] 9%N 2 1) (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;1;3;1;2;3;3;1;2;4;7;2] 9%N 1 1) ptMiss)))))))) ptMiss)))))))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss
  (ptCase ptMiss (ptCase (ptHit [1;1;2;1;3;1;2;3;3;1;2;4;2;3;1;1] 9%N 1 1) ptMiss)))))))))))))) ptMiss))))))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase
  ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;7;1;1;2;1;2;4;4;1;2;1] 9%N 1 2) ptMiss)))))))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;7;1;1;2;1;2;4;4;2;2;1] 9%N 1 2) ptMiss))))) ptMiss))) (ptCase (ptPop (ptCase ptMiss
  (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;7;1;1;2;1;2;4;4;1;6;2] 9%N 1 2) ptMiss)))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;1;7;1;1;2;1;2;4;4;1;6;3] 9%N 1 2) ptMiss))))) ptMiss))))))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;3;1;1;4;2;2;2;1;2;1] 9%N 6 6) ptMiss))) ptMiss))))) ptMiss))) (ptCase
  (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;7;1;1;2;1;2;4;4;7] 9%N 2 2) ptMiss)))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;7;1;1;2;1;2;4;4;5;3] 9%N 2 2) ptMiss)))) ptMiss)))))))))))))) (ptCase (ptPop (ptCase ptMiss
  (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;3;1;2;3;3;1;5;1] 9%N 1 1) ptMiss))))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;3;1;2;3;3;1;4;1] 9%N 1 1) ptMiss)))))))))))))) ptMiss))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss
  (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;3;1;1;2;1;5;1;1;2] 9%N
  5 6) ptMiss))))) ptMiss))) ptMiss))) ptMiss))) ptMiss)))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptHit [1;1;2;1;3;1;2;6;3;2] 9%N 3 1) ptMiss))) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss
  (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptHit [1;1;2;1;3;1;2;6;3;1;2;1;2;3] 9%N 3 1) ptMiss))) ptMiss))))) ptMiss))))))))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;6;6;4;6;2;3;3;1;1;1;4;2;1;4] 9%N 1 5) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;3;1;1;1;4;2;1;4;6] 9%N 2 5) ptMiss))))) ptMiss))))))) ptMiss))))) ptMiss))) (ptCase ptMiss (ptCase ptMiss
  (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;3;1;2;6;3;2;2;1;3] 9%N 1 1) ptMiss))))))) ptMiss)))))))))) ptMiss))))))))))) ptMiss))))))))) ptMiss))))))))).

Definition ptSub_17 : PTrie :=
  (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7] 8%N 2 1) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss
  (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;2;3;6;3;2] 8%N 1 1) ptMiss)))))))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss
  (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;2;3;8;6;4] 8%N 1 1) ptMiss)))))))) ptMiss))) ptMiss))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;6;6;4;4;8;7;1;2;3;8;3;1] 8%N 1 1) ptMiss))))) ptMiss))))))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;2;3;3;4;1;3] 8%N 2 1) ptMiss)))))
  ptMiss))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;2;3;3;6;1;1;4;1] 8%N 1 1) ptMiss))))) (ptCase (ptHit
  [1;1;2;2;6;6;4;4;8;7;1;2;3;3;6;1;1;3] 8%N 1 1) ptMiss)))))))) ptMiss))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;2;3;3;6;6;3] 8%N 2 1) ptMiss)))))
  (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;2;3;3;6;8] 8%N 2 1) ptMiss))))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;2;3;3;6;3;1] 8%N 1 1) ptMiss))))) ptMiss))))))) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase
  (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;2;3;3;1;2;5;3] 8%N 2 1) ptMiss))))) ptMiss))) ptMiss))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;2;3;3;1;2;1;2;1] 8%N 1
  1) ptMiss))))) ptMiss))))))) (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;2;3;3;1;1] 8%N 1 1) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;2;3;3;1;6;2] 8%N 1 1) ptMiss)))))))) (ptCase ptMiss (ptCase ptMiss
  (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;2;3;3;1;1;1;1] 8%N 1 1) ptMiss)))))))))))))) (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;2;3;2] 8%N 1 1) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase
  ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;2;3;5;6;3;3;1] 8%N 3 1) ptMiss))))) ptMiss))) ptMiss))) ptMiss))))))) (ptCase ptMiss (ptCase (ptPop
  (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;2;3;5;3;1;2;1] 8%N 1 1) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;6;6;4;4;8;7;1;2;3;5;3;1;2;1;4;3] 8%N 2 1) ptMiss))))) ptMiss))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;2;3;5;3;1;2;1;1;1] 8%N 1 1) ptMiss))))))))) ptMiss))))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;2;3;5;3;2] 8%N 1 1) ptMiss)))))))) (ptCase ptMiss (ptCase
  ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;2;3;7;2] 8%N 1 1) ptMiss)))))))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;2;3;2;1] 8%N 1 1) (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;2;3;2;1;1] 8%N 1 1) (ptCase ptMiss (ptCase ptMiss
  (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;2;3;2;1;1;1] 8%N 1 1) ptMiss))))))))))))))))) ptMiss))) ptMiss))) ptMiss)))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop
  (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;4;9;4;1;1] 9%N 6 2) ptMiss)))) ptMiss))))) (ptCase ptMiss
  (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;3;1;1;1;6;4;7] 8%N 4 1) ptMiss)))) ptMiss)))))))))))))) (ptCase ptMiss (ptCase ptMiss (ptCase
  ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;4;10;6;1;5;3] 9%N 4 2)
  ptMiss)))) ptMiss)))))))) ptMiss))))) ptMiss))))))))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss
  (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;3;1;1;4;1;8;3;1;7] 8%N 1 1) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;3;1;1;4;1;8;3;1;12] 8%N 2 1) ptMiss))))) ptMiss)))))))))
  ptMiss))) ptMiss))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;3;1;1;4;1;8;2;5;1] 8%N 1 1) ptMiss))) ptMiss))))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase
  ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;3;1;1;4;1;8;2;3;1] 8%N 3 1) ptMiss))))) ptMiss))))))))) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss
  (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;7;2;1;3;1;4;5;4;1] 9%N 1 7) ptMiss)))))))) ptMiss))) ptMiss)))) ptMiss))))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop
  (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;3;1;1;4;1;8;6] 8%N 7 1) ptMiss))))) ptMiss)))))))))))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;1;2;4;3;1;1;2;2;1;3;3] 9%N 1 2) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;4;3;1;1;2;2;1;3;3;2;1;2;1] 9%N 1 2) ptMiss))))) ptMiss)))))))
  ptMiss)))))))))) ptMiss))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;4;3;1;1;2;2;1;2;1] 9%N 3 2) ptMiss))))) ptMiss))))))))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase
  (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;4;2;1;1;10;4] 9%N 4 4) ptMiss))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;6;1;1;3;4;2;1;1;10;2;1;7] 9%N 2 4) ptMiss))))) ptMiss))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;8;6;4;6;6;4] 9%N 3 6) ptMiss))))) ptMiss)))))))) ptMiss))))) (ptCase ptMiss
  (ptCase (ptHit [1;1;2;2;6;1;1;3;4;2;1;1;11] 9%N 3 4) ptMiss))))) ptMiss)))))))))))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop
  (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;4;3;1;2;1;3;1;4;1] 9%N 3 2) ptMiss)))) ptMiss))))) ptMiss))))))) ptMiss)))) ptMiss))) ptMiss)))))) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase
  (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;3;1;2;1;2;1;4;1] 8%N 4 1) (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;6;6;4;4;8;5;3;1;2;1;2;1;4;1;4] 8%N 1 1) ptMiss))))))))))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;6;6;4;4;8;5;3;1;2;1;7;4;4;2;1] 8%N 3 1) ptMiss))))) ptMiss))) ptMiss)))) ptMiss))) ptMiss))) ptMiss)))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss
  (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;3;1;2;1;2;1;2;1;1;4;2] 8%N 3 1) ptMiss))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;2;3;3;1;8;2;1;4] 9%N 5 2) ptMiss)))) ptMiss))))))))))
  ptMiss))))) ptMiss))))))) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;3;1;2;1;6;2;1] 8%N 3 1) ptMiss))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss
  (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;3;1;2;1;6;1;4;7] 8%N 2 1) ptMiss))))) ptMiss)))))))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss
  (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;3;1;2;1;6;1;2;6;3] 8%N 2 1) ptMiss)))) ptMiss))))) ptMiss))) ptMiss)))))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop
  (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;7;1;4;5;5;4;4;1] 9%N 1 4) ptMiss))))) ptMiss)))))))))) ptMiss))) (ptCase (ptPop
  (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;4;3;1;2;1;2;1;1;4;2] 9%N 1 6) ptMiss)))))))) ptMiss))) ptMiss)))) (ptCase (ptPop (ptCase ptMiss
  (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;7;1;4;5;5;2;1;2] 9%N 4 4) ptMiss)))))))) ptMiss))) ptMiss)))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase
  ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;7;1;4;5;7;1] 9%N 1 4) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;7;1;4;5;7;4;3] 9%N 2 4) (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;7;1;4;5;7;4;3;2] 9%N 1 4)
  ptMiss)))))))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;4;6;3;1;1;7;8;1] 10%N 1 8) ptMiss))))) ptMiss))))))) ptMiss))))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase
  ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;7;1;4;5;7;1;1] 9%N 3 4) ptMiss))))) ptMiss)))))))))))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase
  ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;7;1;4;5;4;2;3] 9%N 6 4) ptMiss))))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;7;1;4;5;4;4] 9%N 6 4) ptMiss))))) ptMiss))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;7;1;4;5;5] 9%N 5 4) ptMiss))))) (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;6;6;4;4;8;5;3;1;2;1;6;8] 8%N 2 1) ptMiss))))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;3;1;2;1;6;3;1] 8%N 1 1) ptMiss))))))))))) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss
  (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;3;1;2;1;1;6;2;2;1;2;4;1] 8%N 1 1) ptMiss))))) ptMiss))))))) ptMiss))) ptMiss)))
  ptMiss)))) (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;3;1;2;1;1;6] 8%N 4 1) ptMiss)))) ptMiss)))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase
  (ptHit [1;1;2;2;6;6;4;6;2;3;4;3;1;2;1;2;1;3] 9%N 3 6) ptMiss))))) ptMiss))) ptMiss)))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;3;1;2;1;6;3] 8%N 3 1) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss
  (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;4;3;6;11;1;1] 9%N 1 6) ptMiss)))))))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;4;3;6;10;7] 9%N 2 6) ptMiss)))))
  (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;4;3;6;10;2;1] 9%N 1 6) ptMiss))))) ptMiss))))))))))))) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase
  ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;3;1;2;1;6;6;4;1;5] 8%N 1 1) ptMiss)))))))) ptMiss))) ptMiss))) ptMiss))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss
  (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;3;1;2;1;11;1;4] 8%N 8 1) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;3;1;2;1;11;1;4;8;1] 8%N 1 1) ptMiss)))))))))) ptMiss)))))))))))))) (ptCase ptMiss
  (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;3;1;2;1;6;3;1;2;1] 8%N 3 1) ptMiss)))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase
  ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;3;1;2;1;6;3;1;2;1;8] 8%N 2 1) ptMiss))) ptMiss))))) ptMiss))) ptMiss))))) ptMiss))))) ptMiss)))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss
  (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;3;1;2;1;4;1;3;1;1;4;2;1] 8%N 1 1) ptMiss)))))
  ptMiss))))))))))))) ptMiss))) ptMiss))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;3;1;2;1;1;1;1;3] 8%N 5 1) ptMiss))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;6;6;4;4;8;5;3;1;2;1;1;4;3;4] 8%N 1 1) ptMiss))))) ptMiss))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;3;1;2;1;6;2] 8%N 5 1) (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;7;1;4;5;5] 9%N 2 4) (ptCase ptMiss (ptCase
  ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;7;1;4;5;5;2] 9%N 1 4) ptMiss)))))))))) ptMiss)))))))))))))) ptMiss))))))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;6;6;4;4;8;5;3;1;1;2;1] 8%N 3 1) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;3;1;1;2;1;2;2;2;1;1] 8%N 1
  1) ptMiss))))))) ptMiss)))))))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;3;1;1;2;1;3;7] 8%N 2 1) ptMiss))))) ptMiss))) ptMiss)))))))))) ptMiss))) (ptCase (ptHit
  [1;1;2;2;6;6;4;4;8;5;3;1;1] 8%N 3 1) ptMiss)))) ptMiss))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;4;8;1;1] 9%N 3 2)
  (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;4;8;1;1;7;6;3] 9%N 2 2) ptMiss)))) ptMiss)))))
  ptMiss)))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;9;8;1;4] 9%N 1 7) ptMiss))))))))))) ptMiss))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop
  (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;4;8;1;1;3;2;2;1;2;1] 9%N 1 2) ptMiss))))) ptMiss))))))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss
  (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;1;6;1;2;1;7;4;4] 10%N 4 12) ptMiss))))) ptMiss))) ptMiss))) ptMiss)))))))))))) (ptCase (ptHit
  [1;1;2;2;6;6;4;4;8;7;1;1;9] 9%N 10 7) ptMiss)))))))))) ptMiss))) ptMiss))) ptMiss))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop
  (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;4;6;3;1;2;6] 9%N 6 2) ptMiss))))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;1;5;8;7;2;2;1;1;5;2] 9%N 1 3) ptMiss))))) ptMiss))))))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;5;8;7;2;2;1;2;2;1] 9%N 4 3) (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;1;5;8;7;2;2;1;2;2;1;4] 9%N 1 3) ptMiss))))))))))) ptMiss))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;5;8;7;2;2;1;2] 9%N 4 3) (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;5;8;7;2;2;1;2;4] 9%N 1 3) ptMiss))))))))))) (ptCase (ptPop (ptCase ptMiss
  (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;5;8;7;2;4;2;4] 9%N 3 3) ptMiss))))) ptMiss))) ptMiss))) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;4;6;3;1;1;2;1] 9%N 3 2) ptMiss)))) (ptCase (ptPop
  (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;5;8;7;2;4;2;1;2;3] 9%N 2 3) ptMiss)))) ptMiss))))) ptMiss))))) ptMiss)))))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop
  (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;4;6;3;1;2;1;2] 9%N 1 2) (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;4;6;3;1;2;1;2;1] 9%N 1 2) ptMiss)))))))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss
  (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;4;6;3;1;2;2;1;1] 9%N 3 2) ptMiss))))) ptMiss)))))))))))) ptMiss))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;4;6;3] 9%N 3 2) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase
  ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;7;5;4;1;2;3] 10%N 1 12) ptMiss)))))))) ptMiss))) ptMiss))) (ptCase (ptHit [1;1;2;1;2;4;6;3;4;1] 9%N 1 2) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss
  (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;3;1;1;3;4;1;4;1] 10%N 3 13) (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;8;6;4;1;2;4] 11%N 3 18) ptMiss)))))))) (ptCase ptMiss (ptCase (ptHit
  [1;1;2;1;2;4;6;3;4;1;7] 9%N 2 2) ptMiss))))) ptMiss))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;8;6;4;1;4;4] 11%N 2 18) ptMiss))))
  ptMiss))))) ptMiss)))) ptMiss))))))))) ptMiss))))))))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss
  (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;3;2;1;1;2;2;1;7;4;1] 8%N 1 1) (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;3;2;1;1;2;2;1;7;4;1;1] 8%N 1 1) ptMiss)))))))) ptMiss)))))))))) ptMiss)))
  (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;3;2;1;1;2;2;1;1] 8%N 2 1) ptMiss)))))))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase
  ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;8;6;4;13] 9%N 2 6) ptMiss))))) ptMiss))))))))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;1;2;4;3;4;5;2;2;1;1] 9%N 1 2) ptMiss))))) ptMiss))))) ptMiss)))))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;4;3;4;7;1] 9%N 1 2) ptMiss))))))))))) ptMiss))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop
  (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;4;6;2;1;3;2;1;2;1] 9%N 1 2)
  ptMiss)))) ptMiss)))))))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;4;2;1;2;1;2;2;1;2;6] 9%N 5 4) ptMiss)))))
  ptMiss))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;4;6;2;1;3;3;7;4;1] 9%N 1 2) ptMiss))) ptMiss))))) ptMiss)))))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;1;2;4;6;2;1;3;3;1;1] 9%N 4 2) (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;4;6;2;1;3;3;1;1;4] 9%N 1 2) ptMiss))))))))))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase
  (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;4;6;2;1;3;1;3;1;2;3;3;1] 9%N 1 2) ptMiss))))) ptMiss)))) ptMiss)))) ptMiss))))) ptMiss))))))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss
  (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;4;6;2;1;3;3;1;4] 9%N 2 2) ptMiss)))) ptMiss))))) ptMiss))))))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss
  (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;4;6;2;1;1;1;5;2;1] 9%N 3 2) ptMiss))))) ptMiss))) ptMiss)))) ptMiss)))))))))))) ptMiss)))))))) ptMiss))))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss
  (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;6;6;4;4;8;5;3;1;1;2;2;1;1;1;4] 8%N 4 1) ptMiss)))))))) ptMiss))) ptMiss)))) ptMiss)))))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;4;3;1;3;5] 9%N 2 2) ptMiss))))) (ptCase (ptPop (ptCase
  ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;4;2;1;1;5;1;4;1;1] 9%N 4 4) ptMiss)))))))) ptMiss))) (ptCase ptMiss (ptCase
  (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;8;6;10;2;1;2;4] 9%N 5 6) ptMiss)))))))) ptMiss))) ptMiss))))
  ptMiss))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;4;2;1;1;5;1;4;2;1] 9%N 3 4) ptMiss))))) ptMiss))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;4;2;1;1;5;1;4;3] 9%N 1 4) (ptCase
  ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;8;6;10;1;2;1] 9%N 2 6) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;8;6;10;1;2;1;2;2;1] 9%N 1 6) ptMiss)))))
  ptMiss))))))))))))))))))) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;8;1;2;1;2] 9%N 8 7) ptMiss))))) ptMiss)))))))))
  ptMiss)))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;4;2;1;1;5;2;2] 9%N 1 4) ptMiss))))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase
  ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;8;8;2;5;3] 9%N 3 7) ptMiss)))))))) ptMiss))) ptMiss)))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss
  (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;8;8;3;1;2;1] 9%N 1 7) ptMiss))))) ptMiss)))))))))) ptMiss))) ptMiss)))))))) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;3;1;1;3;5;1] 8%N 1 1)
  ptMiss))))) (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;3;1;1;3;4] 8%N 1 1) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;2;1;6;3;2;4] 10%N 6 8)
  ptMiss)))) ptMiss))))) ptMiss)))) ptMiss))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;3;1;1;3;4;1] 8%N 1 1) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;3;1;1;3;4;1;2;1] 8%N 1 1) ptMiss))))) (ptCase (ptHit
  [1;1;2;2;6;6;4;4;8;5;3;1;1;3;4;1;1] 8%N 1 1) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;3;1;1;3;4;1;1;2;1] 8%N 1 1) ptMiss))))) ptMiss))))))))))))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase
  ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;3;1;1;3;1;2;1;1;4;3] 8%N 4 1) ptMiss))))
  (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;4;3;1;2;2;1;1;4;4] 9%N 6 2) ptMiss)))) ptMiss)))))))))) ptMiss)))))))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss
  (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;4;3;1;2;2;1;2] 9%N 6 2) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;4;3;1;2;2;1;2;5;4] 9%N 2 2) ptMiss))))) ptMiss))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase
  ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;4;3;1;2;2;1;2;12] 9%N 2 2) ptMiss))))) ptMiss))) (ptCase (ptHit [1;1;2;1;2;4;3;1;2;2;1;2;6] 9%N 1 2) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;1;2;4;3;1;2;2;1;2;9;1;3] 9%N 2 2) ptMiss))))) ptMiss))) (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;4;3;1;2;2;1;2;11] 9%N 2 2) ptMiss))))) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;4;3;1;2;2;1;2;6;2;1] 9%N 1 2) ptMiss))))) (ptCase (ptHit
  [1;1;2;1;2;4;3;1;2;2;1;2;6;1] 9%N 1 2) ptMiss))))))))))) ptMiss))))))))) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;3;1;1;3;1;4;2] 8%N 1 1) ptMiss))))))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss
  (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;4;3;1;2;1;2;1;2;1] 9%N 6 2) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss
  (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;4;2;1;1;4;1;2;1;2;1;5] 9%N 1 4) ptMiss))))))))))) ptMiss))))))))) ptMiss))))))))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;3;1;1;3;2;1] 8%N 3 1) ptMiss)))) (ptCase (ptPop (ptCase
  ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;3;1;1;3;1;2;3] 8%N 3 1) ptMiss)))))))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop
  (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;8;1;2;7;2;5] 9%N 2 7) ptMiss))))) ptMiss))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;8;6;4;9;6] 9%N
  1 6) ptMiss)))))))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;8;6;4;4;1;4;1;3] 9%N 1 6) ptMiss)))))))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase
  (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;8;6;4;4;1;3;2;1;2] 9%N 3 6) ptMiss))))) ptMiss))) ptMiss))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss
  (ptCase (ptHit [1;1;2;2;6;6;4;6;2;8;6;4;4;1;3;4;7] 9%N 2 6) ptMiss))) ptMiss))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;8;6;4;4;1;3;4;1;1] 9%N 3 6) ptMiss)))) ptMiss))))) ptMiss))))))) ptMiss)))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop
  (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;8;1;2;1;1;2;1] 9%N 4 7) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;3;1;1;3;2;1;4;1;2;1;8] 8%N 2 1) ptMiss)))))
  ptMiss))))))))) ptMiss))) (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;3;1;1;3;2;1;4;1] 8%N 3 1) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;8;1;2;1;1;5;1] 9%N 1 7) ptMiss))))) (ptCase ptMiss
  (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;8;1;2;1;1;9] 9%N 2 7) ptMiss))))) ptMiss)))))))))))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase
  ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;8;6;4;4;4;1;1] 9%N 3 6) ptMiss)))) ptMiss))) ptMiss))))) ptMiss)))))) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase
  (ptHit [1;1;2;2;6;1;1;3;4;2;1;1;5;2;1;2;3] 9%N 3 4) ptMiss))) ptMiss))) ptMiss)))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;6;6;4;4;8;5;3;1;1;3;2;1;1;1;7;4;2] 8%N 1 1) ptMiss))))) ptMiss))))))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;3;1;1;3;2;1;1;2;1;1] 8%N 6 1) (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;4;3;1;7;3;6;4] 9%N 2 2)
  ptMiss))))))))))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;3;1;1;3;2;1;1;2;1;1;2;1;1] 8%N 1 1) ptMiss)))) ptMiss)))) ptMiss))))))))))) (ptCase ptMiss
  (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;3;1;1;3;2;1;7] 8%N 4 1) ptMiss)))) ptMiss)))))))) ptMiss))))))))))))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase
  ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;7;2;5;2;3;1;1;4] 9%N 1 3) ptMiss)))))))) ptMiss))))) ptMiss))) (ptCase (ptPop (ptCase ptMiss (ptCase
  (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;6;3;1;1;2;4] 8%N 2 1) ptMiss))))) ptMiss))) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss
  (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;7;2;5;2;3;1;2;1;6] 9%N 3 3) ptMiss))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;6;3;1;1;4;7;7] 8%N 2 1)
  ptMiss))))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;6;3;1;1;4;7;2;1] 8%N 1 1) ptMiss))))))))))) ptMiss))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;6;3;1;1;4;1;7] 8%N 2 1)
  (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;6;3;1;1;4;1;7;2] 8%N 1 1) ptMiss)))))))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;6;3;1;1;4;1;2;1] 8%N 1 1) ptMiss))))) ptMiss))))))) (ptCase (ptHit [1;1;2;2;1;7;2;5;2;3] 9%N 3 3) (ptCase (ptPop (ptCase ptMiss (ptCase
  ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;6;3;1;1;8;1;1;8] 8%N 2 1) ptMiss)))))
  ptMiss))))))))) ptMiss))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;6;3;1;1;8;2;1] 8%N 1 1) ptMiss))))))))))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss
  (ptCase (ptHit [1;1;2;2;1;7;2;5;2;3;3;2;1] 9%N 1 3) ptMiss))))) ptMiss)))))))))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;6;3;1;1] 8%N 4 1) ptMiss))))))) ptMiss)))))))))))))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase
  (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;7;2;1] 8%N 1 1) ptMiss))))))))) ptMiss))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss
  (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase
  (ptPop (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;7;5;1;2;1;3;2;1] 9%N 1 6) ptMiss))) ptMiss))))) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;7;5;1;2;1;5;1] 9%N 1 6) ptMiss))))) (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;7;5;1;2;1;4] 9%N 1 6)
  (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;4;2;1;1;5;1;4;3] 10%N 3 10) ptMiss))))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;7;5;1;2;1;4;1] 9%N 1 6) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss
  (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;8;6;10;2;1;2;4] 10%N 7 12) ptMiss))))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;7;5;1;2;1;4;1;2;1;1;1;1]
  9%N 1 6) ptMiss)))))))))))))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;7;5;1;2;1;4;1;1;7] 9%N 2 6) ptMiss))))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;7;5;1;2;1;4;1;1;2;1]
  9%N 1 6) ptMiss))))) ptMiss)))))))))))))))) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;2;1;7;2;2;1;1;5]
  8%N 1 1) ptMiss))))))) ptMiss)))))))) ptMiss)))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;6;6;4;6;2;3;7;5;1;2;1;2;1;5] 9%N 1 6) ptMiss)))))))) ptMiss))) ptMiss))) ptMiss))))))))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss
  (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;2;1;2;1;2;1;2;4] 8%N 2 1) ptMiss))))) ptMiss))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;2;1;3;1;3;1;2;1;5;1] 9%N 1 2) ptMiss))))) ptMiss)))))))))) ptMiss))) ptMiss))))
  (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase
  ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;2;1;1;2;1;1;4;1;3] 8%N 4 1) ptMiss)))) ptMiss)))))))))) ptMiss)))))))) ptMiss))) ptMiss)))) (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;2;1] 8%N 3 1) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss
  (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;2;1;8] 8%N 2 1) ptMiss))))) ptMiss))))))))) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop
  (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;5;1;3;2;4;2;1;4;3;4] 9%N 1 3) ptMiss))))) ptMiss))))))) ptMiss))) ptMiss)))) ptMiss)))))))))) (ptCase
  ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;1;2;2;7] 8%N 3 1) ptMiss)))))))) (ptCase ptMiss (ptCase ptMiss (ptCase
  ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;1;2;7;1;2;3] 8%N 3 1) ptMiss))))))) ptMiss))))) ptMiss))))))) ptMiss)))) (ptCase ptMiss (ptCase
  ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;1;2;1;3] 8%N 2 1) ptMiss)))) ptMiss))))))))))) (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1] 8%N 3 1) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop
  (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;2;2;6;3] 8%N 2 1) ptMiss)))) ptMiss))))) ptMiss)))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase
  ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;2;4;1;1] 8%N 3 1) ptMiss))))) ptMiss))) (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;2;4] 8%N 2 1) (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;2;4;2] 8%N 1 1) ptMiss)))))))) ptMiss))) (ptCase (ptPop (ptCase ptMiss
  (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;9] 8%N 2 1) ptMiss))))) ptMiss))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;8] 8%N 2 1) (ptCase (ptPop (ptCase ptMiss (ptCase
  (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;2;1;8;1;1;2;4;4] 9%N 2 2) ptMiss)))))))) ptMiss))))))
  (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;8;1;4] 8%N 2 1) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;8;1;4;1;4] 8%N 2 1) ptMiss))))) ptMiss))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;8;1;4;2] 8%N 1
  1) ptMiss)))))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;8;1;2;1] 8%N 1 1) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;8;1;2;4;3] 8%N 2 1) ptMiss))))) (ptCase ptMiss
  (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;8;1;2;6] 8%N 2 1) ptMiss))))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;8;1;2;1;1] 8%N 1 1) (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;8;1;2;1;1;1] 8%N 1 1) ptMiss))))))))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop
  (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;8;1;7;1;2;1] 8%N 1 1) ptMiss))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss
  (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;8;1;7;1;2;2;1;1;2;1] 8%N 1 1) ptMiss))))) ptMiss))))))))) ptMiss)))))) ptMiss))))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase
  (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;8;1;7;1;1;3] 8%N 3 1) ptMiss))) ptMiss))))) ptMiss))))))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase
  ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;8;1;2;2;1;6] 8%N 2 1) ptMiss))))) ptMiss)))))))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase
  ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;8;1;2;7;1;1] 8%N 3 1) ptMiss))))) ptMiss))) (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;8;1;2;7] 8%N 2 1) (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;8;1;2;7;2] 8%N 1 1) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss
  (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;8;1;2;7;7] 8%N 2 1) (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;8;1;2;7;7;2] 8%N 1 1) ptMiss)))))))) ptMiss)))))))) ptMiss))))))))))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase
  (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;8;8] 8%N 2 1) (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;8;8;2] 8%N 1 1) ptMiss)))))))) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss
  (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;7;1;4;5;5;5] 10%N 1 10) ptMiss)))))))) ptMiss))) ptMiss))) ptMiss)))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss
  (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;8;3;1;5;3] 8%N 2 1) ptMiss))))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;8;3;1;7] 8%N 2 1) ptMiss))))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;8;3;1;2;1] 8%N 1 1) (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;6;6;4;4;8;7;1;1;8;3;1;2;1;1] 8%N 1 1) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;8;3;1;2;1;1;1;2;1] 8%N 1 1) ptMiss))))) ptMiss))))))))))))) (ptCase (ptHit
  [1;1;2;2;6;6;4;4;8;7;1;1;8;3;1;1] 8%N 1 1) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;8;3;1;6] 8%N 2 1) ptMiss))))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;1;2;2;1;8;3;1;2;1] 9%N 6 2) ptMiss))))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;8;3;1;1;1;1] 8%N 1 1) ptMiss)))))))))))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;6;6;4;4;8;7;1;1;8;5;1;3] 8%N 2 1) ptMiss))))) ptMiss))) ptMiss))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;8;2;1] 8%N 1 1) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss
  (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;8;2;4;3;1;1] 8%N 3 1) ptMiss))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;2;1;6;3;2;3;9;2] 9%N 1 2) ptMiss))))))) ptMiss))))) (ptCase ptMiss (ptCase
  ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;1;7;7;4;2;3] 9%N 1 6) ptMiss))))) ptMiss))))))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;6;6;4;4;8;7;1;1;8;2;6;6] 8%N 4 1) ptMiss))))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;8;2;6;1;1;2;1] 8%N 3 1) ptMiss))))) ptMiss))) (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;8;2;6;1;1] 8%N 3 1) (ptCase
  ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;2;1;6;3;2;4;2;1] 9%N 4 2) ptMiss)))))))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;6;6;4;6;2;3;1;7;7;4;3;3;1] 9%N 4 6) ptMiss))))) ptMiss))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;1;7;7;4;3;3;3] 9%N 5 6) (ptCase ptMiss (ptCase ptMiss
  (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;3;1;2;1;6;3;1;2;1;2;1;3] 9%N 2 7) ptMiss)))))))) ptMiss))))))))) ptMiss))))))) (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;8;2;6] 8%N 2 1) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase
  ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;8;2;6;1;4;7] 8%N 2 1) ptMiss))))) ptMiss))))))))) ptMiss))) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;8;2;6;3;1] 8%N 1
  1) ptMiss))))) (ptCase (ptHit [1;1;2;1;2;2;1;6;3;2;4] 9%N 4 2) (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;2;1;6;3;2;4;4] 9%N 1 2) ptMiss))))))))))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;6;6;4;4;8;7;1;1;8;2;1;6] 8%N 2 1) ptMiss))))) ptMiss))))))))))))))) ptMiss)))))))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase
  ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;6;2;4;1;2;1;2] 8%N 1 1) ptMiss))))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase
  ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;6;2;4;1;2;2;1;1] 8%N 3 1) ptMiss))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;6;2;4;1;2;5;3] 8%N 2 1) ptMiss)))) ptMiss)))))))))))))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss
  (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;6;2;4;2;1] 8%N 1 1) ptMiss)))))))))) ptMiss))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss
  (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;4;8;1;2;1;1;1] 9%N 2 4) (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;4;8;1;2;1;1;1;2] 9%N 1 4) ptMiss))))))))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss
  (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;10;6;5;1;1;4] 9%N
  3 7) ptMiss))))) ptMiss))))) ptMiss)))))) ptMiss))))))))))))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;3;1;4;3;2;2;6] 9%N 6 2) ptMiss))))) ptMiss))) ptMiss)))
  ptMiss)))))))))))) ptMiss))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;6;3;1;1;4] 8%N 2 1)
  ptMiss)))) ptMiss))))) ptMiss))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;6;3;1;4;1] 8%N 3 1) (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;3;1;4;8;1;4] 9%N 3
  2) ptMiss)))))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;6;3;1;8] 8%N 2 1) ptMiss))) ptMiss))))) ptMiss))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;1;3;1;4;2;6;3] 9%N 3 2) ptMiss))))) ptMiss))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptHit [1;1;2;1;3;1;4;2;6;4;1] 9%N 1 2) ptMiss))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase
  (ptHit [1;1;2;1;3;1;4;2;6;4;2;1] 9%N 1 2) ptMiss)))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;3;1;4;2;6;4;2;7] 9%N 2 2) ptMiss)))) ptMiss))))) ptMiss)))))))))) (ptCase (ptPop (ptCase ptMiss
  (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;3;1;4;2;6;3;2;1;1] 9%N 3 2) ptMiss))))) ptMiss)))))) ptMiss)))) ptMiss)))))) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss
  (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;3;1;4;8;3;2;2;7]
  9%N 3 2) ptMiss)))))))) ptMiss))) ptMiss)))) ptMiss)))))) (ptCase (ptHit [1;1;2;1;3;1;4;8] 9%N 5 2) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;3;1;4;8;6;1] 9%N 1 2) ptMiss))))) ptMiss))))))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop
  (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;3;1;4;2;6;4;3] 9%N 4 2) ptMiss))))) (ptCase ptMiss (ptCase (ptHit [1;1;2;1;3;1;4;2;6;6] 9%N 4 2) ptMiss))))) ptMiss))) (ptCase ptMiss
  (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;6;8;4] 8%N 3 1) ptMiss))))) ptMiss)))))))))))) ptMiss))))))))))))))).

Definition mkMrTrie (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 : PTrie) : PTrie :=
  (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss
  (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase
  ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;4;4;1;1;2;4;1;4] 8%N 3 2) ptMiss)))))))) ptMiss))) ptMiss))) ptMiss)))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase
  (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;8;1;2;3;3;1;2;1;8] 8%N 6 4) ptMiss))))) ptMiss))) ptMiss))) ptMiss))) ptMiss))) ptMiss))))
  (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;1;5;3;3;3;4] 8%N 3 5) ptMiss))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss
  (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;1;5;3;3;3;8] 8%N 2 5) ptMiss))) ptMiss))) ptMiss))))) ptMiss))))))))) ptMiss))))))))) ptMiss))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase
  ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;8;6;4;2;2;1] 8%N 4 4) ptMiss))))))) ptMiss))))) ptMiss)))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss
  (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;8;6;5;2;1;1;4] 8%N 3 4) ptMiss))))) ptMiss))) ptMiss))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase
  (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;4;2;1;1;5;2;2;1;8] 8%N 2 2) ptMiss))) ptMiss))))) ptMiss))) ptMiss))))))) ptMiss)))) ptMiss))))) ptMiss)))))))) (ptCase p0 (ptCase ptMiss (ptCase ptMiss (ptCase p1 (ptCase ptMiss
  (ptCase p2 (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss
  (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;5;1;2;4;4;2;1;7] 8%N 2 2) ptMiss))))) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;5;1;2;4;4;2;1;2;2;1] 8%N 1 2) ptMiss))))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;6;1;1;3;5;1;2;4;4;2;1;2;1;1] 8%N 1 2) ptMiss))))))))))) ptMiss))))) ptMiss))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss
  (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;6;3;1;1;8;4;1] 8%N 1 5) ptMiss))) ptMiss))))) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;12;2;4;5;1] 8%N 1 4) (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;12;2;4;5;1;1] 8%N 1 4)
  ptMiss)))))))) ptMiss))))))))) ptMiss))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;5;1;2;4] 8%N 7 2) (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;5;1;2;4;7] 8%N 1 2) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss
  (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;7;2;5;2;3;4;1;3;2;1] 9%N 1 7) ptMiss))))) ptMiss)))))))))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss
  (ptCase (ptHit [1;1;2;2;6;1;1;3;5;1;2;4;7;1;1] 8%N 1 2) ptMiss)))))))))))))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;7;4;4;6] 8%N 1 4) ptMiss)))))))
  ptMiss)))))))))))))))))))) (ptCase p3 (ptCase p4 (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase
  (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;4;3;4;6;2;3] 9%N 3 6) ptMiss)))))))) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss
  (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;4;3;4;7;1;7] 9%N 4 6) ptMiss)))) ptMiss)))))))) ptMiss)))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;4;3;4;6;2;1] 9%N 2 6) ptMiss))))) ptMiss)))))))
  (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;4;3;4;8;1;4] 9%N 1 6) ptMiss))))))))))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase
  (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;4;3;2;1;1;2;1;8] 8%N 2 4) ptMiss))) ptMiss))))) ptMiss))) ptMiss))))))) (ptCase (ptHit [1;1;2;2;6;1;1;3;7;1;11] 8%N 2 2) (ptCase (ptPop (ptCase ptMiss
  (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;7;1;11;1;2;3] 8%N 2 2) ptMiss))))) ptMiss))) ptMiss))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;7;1;11;2] 8%N 1 2) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase
  ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;4;3;2;1;2;1;2;1] 8%N 3 4) ptMiss))))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;7;1;11;7] 8%N 2 2) ptMiss))))) ptMiss))))))))) ptMiss))))))))) ptMiss))))))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss
  (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase p5 (ptCase p6 (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss
  (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;4;2;1;1;4;2;2;1;1;1] 8%N 1 2) ptMiss)))))))))) ptMiss)))))))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase
  ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;4;2;1;1;11;2] 8%N 1 2) ptMiss)))))))) ptMiss))) (ptCase (ptHit [1;1;2;2;6;1;1;3;4;2;1;1;5] 8%N 1 2) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase
  ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;8;6;5;2;2;1;1] 8%N 3 4) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;8;6;5;2;2;1;1;8] 8%N 2 4) ptMiss))))) ptMiss)))))))))
  ptMiss)))))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;4;2;1;1;5;2;1;1;1] 8%N 1 2) (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;4;2;1;1;5;2;1;1;1;1] 8%N 1 2) ptMiss)))))))))))))) (ptCase (ptHit
  [1;1;2;2;6;1;1;3;4;2;1;1;5;1] 8%N 1 2) ptMiss)))))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;4;2;1;1;10] 8%N 4 2) ptMiss))))) (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;6;1;1;3;4;2;1;1;5;1] 8%N 3 2) ptMiss))))) ptMiss))) (ptCase (ptHit [1;1;2;2;6;1;1;3;4;2;1;1] 8%N 6 2) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;4;2;1;1;5;4] 8%N 2 2) ptMiss))))) (ptCase ptMiss (ptCase (ptPop
  (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;4;2;1;1;5;2;1] 8%N 1 2) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;8;3;2;1;1] 8%N 5 5) ptMiss))))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;8;6;5;2;1;1] 8%N
  3 4) ptMiss))))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;4;2;1;1;5;2;1;1] 8%N 1 2) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;6;1;1;3;4;2;1;1;5;2;1;1;2;2;2;1] 8%N 1 2) ptMiss))))) ptMiss)))) (ptCase (ptHit [1;1;2;2;6;1;1;3;4;2;1;1;5;2;1;1;2;1] 8%N 1 2) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;4;2;1;1;5;2;1;1;2;6] 8%N 2 2) (ptCase ptMiss (ptCase ptMiss (ptCase
  (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;8;3;1;2;1;1;2;3] 8%N 3 5) ptMiss)))))))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;4;2;1;1;5;2;1;1;2;1;1] 8%N 1 2) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;4;2;1;1;5;2;1;1;2;1;1;2;1] 8%N 1 2)
  ptMiss))))) (ptCase (ptHit [1;1;2;2;6;1;1;3;4;2;1;1;5;2;1;1;2;1;1;1] 8%N 1 2) ptMiss))))))))))) (ptCase (ptHit [1;1;2;2;6;1;1;3;4;2;1;1;5;2;1;1;1] 8%N 1 2) ptMiss))))))))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss
  (ptCase (ptHit [1;1;2;2;6;1;1;3;4;2;1;1;5;2;2;2;1] 8%N 1 2) ptMiss))))) ptMiss))) ptMiss)))))))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;2;6;6;4;6;2;8;6;4;1;1;2;1] 8%N 3 4) ptMiss))))) ptMiss))) ptMiss)))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;8;7;4] 8%N 3 5) ptMiss))))) ptMiss)))))))))
  (ptCase (ptHit [1;1;2;2;6;6;4;6;2;8;6;4] 8%N 2 4) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;8;6;4;8] 8%N 2 4) ptMiss))))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;8;1;2;1] 8%N 2 5)
  ptMiss))))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;8;6;4;2;6] 8%N 2 4) ptMiss))))) ptMiss)))))))))))))))))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss
  (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;8;6;4] 8%N 5 4) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;8;6;4;4;4] 8%N 2 4) ptMiss)))))
  ptMiss))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;8;6;4;5] 8%N 1 4) ptMiss)))))) ptMiss)))))))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;4;2;1;1;4] 8%N 4 2) (ptCase (ptPop (ptCase ptMiss
  (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;8;4;1;1] 8%N 3 5) ptMiss))))) ptMiss))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;4;2;1;1;4;4] 8%N 1 2) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss
  (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;4;2;1;1;4;4;2;1;2;1] 8%N 1 2) (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;4;2;1;1;4;4;2;1;2;1;1] 8%N 1 2) ptMiss)))))))) ptMiss))))))) (ptCase (ptHit
  [1;1;2;2;6;1;1;3;4;2;1;1;4;4;1] 8%N 1 2) ptMiss)))))))))) ptMiss))))))))))) (ptCase ptMiss (ptCase ptMiss (ptCase p7 (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss
  (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;8;6;4;5;5] 8%N 3 4) ptMiss))))) ptMiss))))))))) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss
  (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;1;1;3;10;4;5;4;7] 9%N 3 8) ptMiss)))))))) ptMiss))) ptMiss)))) ptMiss)))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop
  (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;9;14] 8%N 2 5) ptMiss))) ptMiss))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase
  ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;9;8;1;3;1] 8%N 1 5) ptMiss)))))))))) ptMiss))))))))))) ptMiss))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss
  (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;5;8;7;2;1;8;2;1] 8%N 1 1) ptMiss))))))))))) ptMiss))))))))) (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss
  (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;5;8;7;1;2;1;2;4;1] 8%N 1 1) ptMiss))))) ptMiss))))))) ptMiss))) ptMiss))) ptMiss)))) (ptCase (ptHit [1;1;2;2;1;5;8;7] 8%N 3 1) (ptCase ptMiss (ptCase
  ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;2;1] 8%N 7 5) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;2;1;8;1] 8%N 1 5) (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;2;1;8;1;1] 8%N 1 5) (ptCase ptMiss
  (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;4;8;7;1;1;2;1;8;1;1;2;1] 8%N 1 5) ptMiss))))) ptMiss)))))))))) ptMiss)))))))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase
  (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;5;8;7;2;1;1;1;4;2] 8%N 3 1) ptMiss))) ptMiss))))) ptMiss))) (ptCase ptMiss (ptCase
  ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;5;8;7;2;1;1;7;2;2;1;2] 8%N 3 1) ptMiss))))) ptMiss)))
  ptMiss))) ptMiss)))) ptMiss))) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;1;2;4;3;1;8;2] 10%N 9 12) ptMiss))))) ptMiss))))))))) ptMiss))) ptMiss)))))))) (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop
  (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit
  [1;1;2;1;3;1;4;2;6;3;1;7] 9%N 9 6) ptMiss))))) ptMiss))) ptMiss)))))) ptMiss)))) ptMiss)))) ptMiss))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;13;6;4;1;2] 8%N 1 4) (ptCase ptMiss
  (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;13;6;4;1;2;1] 8%N 1 4) ptMiss)))))))) ptMiss)))))))))) ptMiss))))))))))))))) ptMiss)))))) (ptCase (ptPop (ptCase ptMiss (ptCase p8 (ptCase ptMiss (ptCase (ptHit [1;1;2;2;1;7;2] 8%N 1 1) ptMiss))))) ptMiss))))) (ptCase (ptPop (ptCase ptMiss (ptCase
  (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase p9 (ptCase ptMiss (ptCase p10 ptMiss))))))))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase
  ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase p11 (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3] 8%N 1 2) (ptCase p12 (ptCase p13 (ptCase ptMiss (ptCase p14 (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss
  (ptCase (ptHit [1;1;2;2;6;6;4;4;8;5;3;1;2;1] 8%N 4 3) ptMiss))))) (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2;3;1;7] 8%N 2 2) ptMiss))))) ptMiss))) (ptCase ptMiss (ptCase p15 ptMiss)))))))))))) ptMiss))))) ptMiss))) (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop
  (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptHit [1;1;2;2;6;6;4;6;2] 8%N 1 1) ptMiss)))))) (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss
  (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase ptMiss (ptCase p16 ptMiss)))))))))) (ptCase ptMiss (ptCase (ptPop (ptCase ptMiss (ptCase ptMiss (ptCase p17 ptMiss)))) ptMiss)))))))) ptMiss)))))) ptMiss)))))))) ptMiss)))))))) ptMiss)))) ptMiss)))) ptMiss)))
  ptMiss))).

Definition s0 : DefState :=
  mkDef 6%N 6%N [1; 1; 2; 2; 1; 5; 3; 3; 1; 4; 5; 5; 2; 3; 18; 6].

Definition s_init_pre : DefState :=
  mkDef 57800%N 2834%N [1; 1; 2; 1; 2; 4; 8; 6; 1; 3; 5; 2; 1; 1; 3; 20; 3; 7; 4; 1; 2].

Definition sMu : DefState :=
  mkDef 57831%N 2845%N [1; 1; 2; 2; 6; 6; 3; 4; 7; 1; 1; 2; 1; 1; 7; 1; 1; 6; 3; 5; 5; 3; 1; 4; 6].

Definition s_cyc_pre : DefState :=
  mkDef 362340%N 17350%N [1; 1; 2; 1; 2; 4; 3; 1; 1; 2; 1; 6; 2; 1; 1; 1; 4; 1; 2; 1; 1; 2; 3; 9; 5; 2; 2].

Definition sMuEnd : DefState :=
  mkDef 362375%N 17349%N [1; 1; 2; 2; 6; 6; 3; 4; 7; 1; 1; 2; 1; 1; 7; 1; 1; 6; 3; 5; 5; 3; 1; 4; 6].

Definition rawStart : RawState := (mB, ([0], [])).

Definition rawS0 : RawState :=
  (mB, (P23 ++ repC10 6 ++ ds_def s0 ++ ones 6 ++ [0], [])).

Lemma init_raw_cert :
  iter_pos 40954%positive stepRawOpt (Some rawStart) = Some rawS0.
Proof. vm_compute. reflexivity. Qed.

Lemma init_reaches_s0 :
  c0 -[ tm ]->+ denoteShift 0 0 s0.
Proof.
  pose proof (iter_pos_raw_sound 40954%positive rawStart rawS0 init_raw_cert) as h2.
  cbn [evalIMode fst snd] in h2.
  exact (ptrans init_to_cfgB_zero h2).
Qed.

Lemma mrTrie_ok :
  checkPTrie (mkMrTrie ptSub_0 ptSub_1 ptSub_2 ptSub_3 ptSub_4 ptSub_5 ptSub_6 ptSub_7 ptSub_8 ptSub_9 ptSub_10 ptSub_11 ptSub_12 ptSub_13 ptSub_14 ptSub_15 ptSub_16 ptSub_17) false [] 0 = true.
Proof. vm_compute. reflexivity. Qed.

Lemma s0_to_init_pre_cert :
  runMacroPos (mkMrTrie ptSub_0 ptSub_1 ptSub_2 ptSub_3 ptSub_4 ptSub_5 ptSub_6 ptSub_7 ptSub_8 ptSub_9 ptSub_10 ptSub_11 ptSub_12 ptSub_13 ptSub_14 ptSub_15 ptSub_16 ptSub_17) RLdETailRC 229617%positive
    (rrOk (ds_k s0) (ds_m s0) (ds_def s0)) =
  rrOk (ds_k s_init_pre) (ds_m s_init_pre) (ds_def s_init_pre).
Proof. vm_compute. reflexivity. Qed.

Lemma init_pre_to_sMu_cert :
  runRoundsPos RLdETailRC 189%positive
    (rrOk (ds_k s_init_pre) (ds_m s_init_pre) (ds_def s_init_pre)) =
  rrOk (ds_k sMu) (ds_m sMu) (ds_def sMu).
Proof. vm_compute. reflexivity. Qed.

Lemma s0_reaches_sMu :
  denoteShift 0 0 s0 -[ tm ]->+ denoteShift 0 0 sMu.
Proof.
  pose proof (runMacroPos_sound (mkMrTrie ptSub_0 ptSub_1 ptSub_2 ptSub_3 ptSub_4 ptSub_5 ptSub_6 ptSub_7 ptSub_8 ptSub_9 ptSub_10 ptSub_11 ptSub_12 ptSub_13 ptSub_14 ptSub_15 ptSub_16 ptSub_17) mrTrie_ok 229617%positive
    (ds_k s0) (ds_m s0) (ds_k s_init_pre) (ds_m s_init_pre)
    (ds_def s0) (ds_def s_init_pre) 0 0 s0_to_init_pre_cert) as h1.
  pose proof (runRoundsPos_sound 189%positive
    (ds_k s_init_pre) (ds_m s_init_pre) (ds_k sMu) (ds_m sMu)
    (ds_def s_init_pre) (ds_def sMu) 0 0 init_pre_to_sMu_cert) as h2.
  exact (ptrans h1 h2).
Qed.

Lemma sMu_to_cyc_pre_cert :
  runMacroPos (mkMrTrie ptSub_0 ptSub_1 ptSub_2 ptSub_3 ptSub_4 ptSub_5 ptSub_6 ptSub_7 ptSub_8 ptSub_9 ptSub_10 ptSub_11 ptSub_12 ptSub_13 ptSub_14 ptSub_15 ptSub_16 ptSub_17) RLdETailRC 1211606%positive
    (rrOk (ds_k sMu) (ds_m sMu) (ds_def sMu)) =
  rrOk (ds_k s_cyc_pre) (ds_m s_cyc_pre) (ds_def s_cyc_pre).
Proof. vm_compute. reflexivity. Qed.

Lemma cyc_pre_to_sMuEnd_cert :
  runRoundsPos RLdETailRC 213%positive
    (rrOk (ds_k s_cyc_pre) (ds_m s_cyc_pre) (ds_def s_cyc_pre)) =
  rrOk (ds_k sMuEnd) (ds_m sMuEnd) (ds_def sMuEnd).
Proof. vm_compute. reflexivity. Qed.

Lemma sMu_cycle (ke me : nat) :
  denoteShift ke me sMu -[ tm ]->+ denoteShift ke me sMuEnd.
Proof.
  pose proof (runMacroPos_sound (mkMrTrie ptSub_0 ptSub_1 ptSub_2 ptSub_3 ptSub_4 ptSub_5 ptSub_6 ptSub_7 ptSub_8 ptSub_9 ptSub_10 ptSub_11 ptSub_12 ptSub_13 ptSub_14 ptSub_15 ptSub_16 ptSub_17) mrTrie_ok 1211606%positive
    (ds_k sMu) (ds_m sMu) (ds_k s_cyc_pre) (ds_m s_cyc_pre)
    (ds_def sMu) (ds_def s_cyc_pre) ke me sMu_to_cyc_pre_cert) as h1.
  pose proof (runRoundsPos_sound 213%positive
    (ds_k s_cyc_pre) (ds_m s_cyc_pre) (ds_k sMuEnd) (ds_m sMuEnd)
    (ds_def s_cyc_pre) (ds_def sMuEnd) ke me cyc_pre_to_sMuEnd_cert) as h2.
  exact (ptrans h1 h2).
Qed.

Definition dk_cyc : nat := N.to_nat 304544%N.
Definition dm_cyc : nat := N.to_nat 14504%N.

Lemma k_cyc_eq : N.to_nat 362375%N = N.to_nat 57831%N + dk_cyc.
Proof.
  unfold dk_cyc. rewrite <- N2Nat.inj_add. reflexivity.
Qed.

Lemma m_cyc_eq : N.to_nat 17349%N = N.to_nat 2845%N + dm_cyc.
Proof.
  unfold dm_cyc. rewrite <- N2Nat.inj_add. reflexivity.
Qed.

Lemma denoteShift_cycle_step (ke me : nat) :
  denoteShift ke me sMuEnd = denoteShift (ke + dk_cyc) (me + dm_cyc) sMu.
Proof.
  unfold denoteShift, sMuEnd, sMu. cbn [ds_k ds_m ds_def].
  rewrite k_cyc_eq, m_cyc_eq.
  replace (N.to_nat 57831%N + dk_cyc + ke) with (N.to_nat 57831%N + (ke + dk_cyc)) by lia.
  replace (N.to_nat 2845%N + dm_cyc + me) with (N.to_nat 2845%N + (me + dm_cyc)) by lia.
  reflexivity.
Qed.

Lemma sMu_safe (n : nat) :
  forall (ke me : nat), Safe n (denoteShift ke me sMu).
Proof.
  induction n as [n ih] using strong_induction.
  intros ke me.
  pose proof (sMu_cycle ke me) as hstep.
  rewrite denoteShift_cycle_step in hstep.
  exact (Safe_of_stepPlus hstep (fun n' hlt => ih n' hlt (ke + dk_cyc) (me + dm_cyc))).
Qed.

Theorem nonhalt_internal : ~ halts tm c0.
Proof.
  apply (nonhalt_of_forall_safe (denoteShift 0 0 sMu)).
  - exact (p_to_s (ptrans init_reaches_s0 s0_reaches_sMu)).
  - intro n. exact (sMu_safe n 0 0).
Qed.

End Internal.

Theorem nonhalt : ~ halts tm c0.
Proof. exact Internal.nonhalt_internal. Qed.
