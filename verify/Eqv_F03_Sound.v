(** * F03 pair: the tape half

    Every step of the abstract system [F03D.stepMacro1] is a real run of
    both machines, the only stuck shape a valid state can reach (E facing
    [D011]) is a halt of both machines, and both machines reach [F03D.s0]
    from the blank tape.

    Port of the tape lemmas (section 3, the tape parts of
    [stepMacro1_sound'] and [stepMacro1_none_halts]) of Google DeepMind's
    word-run reduction for 1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0RB---
    (cryptids PR 61, file
    BusyBeaver/BB6/Accelerations/WordRunReduction/
    M_1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0RBHHH.lean, Apache 2.0).

    The two machines differ only in F0: tm writes 0 and moves right into B,
    tm' does F0 -> 1RC, C0 -> 0LD, D1 -> 0RB, which lands in the same
    configuration whenever the cell right of F is 0.  The only place F
    reads 0 is the FR rule, and [stepMacro1] only fires that rule when the
    next two cells are 0, so step soundness needs no side conditions. *)

From BusyCoq Require Import Individual62.
From BusyCoq Require Import Eqv_F03_Defs Eqv_F03_Tape.
Require Import List Lia PeanoNat Bool String.
Import ListNotations.

Module F03S.

Import F03D F03T.

Local Open Scope nat_scope.

(** ** List and stream helpers *)

Lemma const0_cons : const S0 = S0 >> const S0.
Proof. apply const_unfold. Qed.

Lemma lpow_snoc {A} (xs : list A) n (r : Stream A) :
  xs ^^ n *> xs *> r = xs ^^ (S n) *> r.
Proof.
  rewrite <- Str_app_assoc, lpow_shift. reflexivity.
Qed.

Lemma lpow_sum {A} (xs : list A) n m (r : Stream A) :
  xs ^^ n *> xs ^^ m *> r = xs ^^ (n + m) *> r.
Proof. rewrite lpow_add, Str_app_assoc. reflexivity. Qed.

Lemma lpow_one_double {A} (x : A) q (r : Stream A) :
  [x] ^^ (q + q) *> r = [x; x] ^^ q *> r.
Proof.
  gen r. induction q as [|q IH]; intro r; [reflexivity|].
  replace (S q + S q) with (S (S (q + q))) by lia.
  cbn [lpow app Str_app]. rewrite IH. reflexivity.
Qed.

Lemma lpow_one_triple {A} (x : A) q (r : Stream A) :
  [x] ^^ (q + q + q) *> r = [x; x; x] ^^ q *> r.
Proof.
  gen r. induction q as [|q IH]; intro r; [reflexivity|].
  replace (S q + S q + S q) with (S (S (S (q + q + q)))) by lia.
  cbn [lpow app Str_app]. rewrite IH. reflexivity.
Qed.

(** ** Encoding lemmas *)

Lemma eL_O1 d L : eL ((O1, d) :: L) = [S1] ^^ S d *> eL L.
Proof. reflexivity. Qed.

Lemma eL_O01 d L : eL ((O01, d) :: L) = [S0; S1] ^^ S d *> eL L.
Proof. reflexivity. Qed.

Lemma eL_pushO1 n L : eL (pushO1 n L) = [S1] ^^ S n *> eL L.
Proof.
  destruct L as [|[[|] d] rest]; try reflexivity.
  cbn [pushO1 eL]. rewrite lpow_sum. f_equal. f_equal. lia.
Qed.

Lemma eL_pushO01 n L : eL (pushO01 n L) = [S0; S1] ^^ S n *> eL L.
Proof.
  destruct L as [|[[|] d] rest]; try reflexivity.
  cbn [pushO01 eL]. rewrite lpow_sum. f_equal. f_equal. lia.
Qed.

Lemma eL_pushO01Cnt k L : eL (pushO01Cnt k L) = [S0; S1] ^^ k *> eL L.
Proof. destruct k; [reflexivity|]. apply eL_pushO01. Qed.

Lemma eL_peelO1 d r : [S1] *> eL (peelO1 d r) = eL ((O1, d) :: r).
Proof. destruct d; reflexivity. Qed.

Lemma eL_peelO01 d r : [S0; S1] *> eL (peelO01 d r) = eL ((O01, d) :: r).
Proof. destruct d; reflexivity. Qed.

Lemma eL_pushZeroFromO1 d r :
  eL (pushZeroFromO1 ((O1, d) :: r)) = S0 >> eL ((O1, d) :: r).
Proof.
  cbn [pushZeroFromO1]. rewrite eL_pushO01, <- eL_peelO1. reflexivity.
Qed.

Lemma pushO1_shape n L : exists d r, pushO1 n L = (O1, d) :: r.
Proof. destruct L as [|[[|] d] rest]; cbn; eauto. Qed.

Lemma eL_pushZeroFromO1_pushO1 n L :
  eL (pushZeroFromO1 (pushO1 n L)) = S0 >> [S1] ^^ S n *> eL L.
Proof.
  destruct (pushO1_shape n L) as [d [r E]].
  rewrite E, eL_pushZeroFromO1, <- E, eL_pushO1. reflexivity.
Qed.

Lemma eR_W001 d R : eR ((W001, d) :: R) = [S0; S0; S1] ^^ S d *> eR R.
Proof. reflexivity. Qed.

Lemma eR_pushW001 n R : eR (pushW001 n R) = [S0; S0; S1] ^^ S n *> eR R.
Proof.
  destruct R as [|[[| | | |] d] rest]; try reflexivity.
  cbn [pushW001 eR]. rewrite lpow_sum. f_equal. f_equal. lia.
Qed.

Lemma eR_peelW001 d r : [S0; S0; S1] *> eR (peelW001 d r) = eR ((W001, d) :: r).
Proof. destruct d; reflexivity. Qed.

Lemma eR_bumpZeroR R : eR (bumpZeroR R) = S0 >> eR R.
Proof.
  induction R as [|[[| | | |] d] rest IH].
  - apply const0_cons.
  - cbn [bumpZeroR]. rewrite <- eR_peelW001. reflexivity.
  - cbn [bumpZeroR eR wordR Str_app]. rewrite IH. reflexivity.
  - cbn [bumpZeroR]. rewrite eR_pushW001. reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

Lemma eR_prependZ00 q R : eR (prependZ00 q R) = [S0; S0] ^^ q *> eR R.
Proof.
  induction q as [|q IH]; [reflexivity|].
  cbn [prependZ00 eR wordR lpow app Str_app]. rewrite IH. reflexivity.
Qed.

Lemma eR_pushZerosR cnt R : eR (pushZerosR cnt R) = [S0] ^^ cnt *> eR R.
Proof.
  unfold pushZerosR. rewrite eR_prependZ00, <- lpow_one_double.
  pose proof (Nat.div_mod_eq cnt 2) as Hc.
  pose proof (Nat.mod_upper_bound cnt 2) as Hb.
  destruct (cnt mod 2 =? 1) eqn:E.
  - apply Nat.eqb_eq in E. rewrite eR_bumpZeroR.
    change (S0 >> eR R) with ([S0] *> eR R). rewrite lpow_snoc.
    f_equal. f_equal. lia.
  - apply Nat.eqb_neq in E. f_equal. f_equal. lia.
Qed.

Lemma eR_peelZeroR R :
  eR R = S0 >> [S1] ^^ fst (peelZeroR R) *> eR (snd (peelZeroR R)).
Proof.
  destruct R as [|[[| | | |] d] rest].
  - apply const0_cons.
  - cbn [peelZeroR fst snd lpow Str_app]. rewrite <- eR_peelW001. reflexivity.
  - cbn [peelZeroR fst snd lpow Str_app]. rewrite eR_bumpZeroR. reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

(** ** Raw runs of both machines *)

Section Runs.
Variable b : bool.
Local Notation M := (machine b).

Lemma to_config_BR L R : to_config (mk BR L R) = eL L {{B}}> eR R.
Proof. reflexivity. Qed.
Lemma to_config_CL L R : to_config (mk CL L R) = eL L <{{C}} eR R.
Proof. reflexivity. Qed.
Lemma to_config_ER L R : to_config (mk ER L R) = eL L {{E}}> eR R.
Proof. reflexivity. Qed.
Lemma to_config_FR L R : to_config (mk FR L R) = eL L {{F}}> eR R.
Proof. reflexivity. Qed.

Lemma finishOnesB_raw m LB Rs :
  eL LB {{B}}> [S1] ^^ m *> eR Rs -[ M ]->* to_config (finishOnesB LB m Rs).
Proof.
  unfold finishOnesB.
  destruct (m =? 0) eqn:E0.
  { apply Nat.eqb_eq in E0. subst m. finish. }
  pose proof (Nat.div_mod_eq m 2) as Hm.
  pose proof (Nat.mod_upper_bound m 2) as Hb.
  remember (m / 2) as q eqn:Hq.
  destruct (m mod 2 =? 0) eqn:E.
  - apply Nat.eqb_eq in E.
    replace m with (q + q) by lia.
    rewrite lpow_one_double, to_config_BR, eL_pushO01Cnt.
    apply walkPairsB.
  - apply Nat.eqb_neq in E.
    replace m with (S (q + q)) by lia.
    rewrite <- lpow_snoc, lpow_one_double, to_config_ER, eL_pushO1, eL_pushO01Cnt.
    eapply evstep_trans; [apply walkPairsB|].
    destruct b; execute.
Qed.

Lemma bounceTailB_raw tailL r_ones extra Rs s' :
  1 <= r_ones ->
  bounceTailB tailL r_ones extra Rs = Some s' ->
  eL tailL <{{D}} S0 >> [S1] ^^ (r_ones + extra) *> eR Rs -[ M ]->+ to_config s'.
Proof.
  intros Hr Hb.
  replace (r_ones + extra) with (S (r_ones + extra - 1)) by lia.
  destruct tailL as [|[[|] d2] r2]; cbn [bounceTailB] in Hb; inversion Hb; subst s'; clear Hb.
  - replace (r_ones + extra - 1) with (r_ones + extra - 1) by reflexivity.
    eapply progress_evstep_trans; [|apply finishOnesB_raw].
    cbn [eL]. rewrite const0_cons.
    destruct b; execute.
  - eapply progress_evstep_trans; [|apply finishOnesB_raw].
    rewrite <- eL_peelO01, eL_pushZeroFromO1_pushO1.
    destruct b; execute.
Qed.

Lemma stepClO01_h4 l r :
  [S0; S1] *> l <{{C}} r -[ M ]->+ l <{{D}} S0 >> S1 >> r.
Proof. destruct b; execute. Qed.

Lemma stepClO01_raw L R s1 :
  stepClO01 L R = Some s1 -> eL L <{{C}} eR R -[ M ]->+ to_config s1.
Proof.
  intro Hs.
  destruct L as [|[[|] d] rest]; cbn [stepClO01] in Hs; try discriminate.
  rewrite <- eL_peelO01.
  eapply progress_trans; [apply stepClO01_h4|].
  destruct (peelO01 d rest) as [|[[|] d2] r2] eqn:Et.
  - change (S1 >> eR R) with ([S1] ^^ (1 + 0) *> eR R).
    eapply bounceTailB_raw; [lia|exact Hs].
  - rewrite eL_O1.
    eapply evstep_progress_trans; [apply shiftD|].
    change (S1 >> eR R) with ([S1] *> eR R). rewrite lpow_snoc.
    replace (S (S d2)) with (d2 + 2 + 0) by lia.
    eapply bounceTailB_raw; [lia|exact Hs].
  - change (S1 >> eR R) with ([S1] ^^ (1 + 0) *> eR R).
    eapply bounceTailB_raw; [lia|exact Hs].
Qed.

Lemma stepBrO01_raw L R s2 :
  stepBrO01 L R = Some s2 -> eL L {{B}}> eR R -[ M ]->+ to_config s2.
Proof.
  intro Hs.
  destruct L as [|[[|] d] rest]; cbn [stepBrO01] in Hs; try discriminate.
  destruct (peelZeroR R) as [extra Rs] eqn:Ep.
  pose proof (eR_peelZeroR R) as HR. rewrite Ep in HR. cbn [fst snd] in HR.
  rewrite HR.
  assert (Hfall : bounceTailB (peelO01 d rest) 2 extra Rs = Some s2 ->
    eL ((O01, d) :: rest) {{B}}> S0 >> [S1] ^^ extra *> eR Rs -[ M ]->+ to_config s2).
  { intro Hf. rewrite <- eL_peelO01.
    eapply progress_trans.
    { eapply progress_step; [destruct b; prove_step|]. simpl_tape.
      apply stepClO01_h4. }
    change (S1 >> S1 >> [S1] ^^ extra *> eR Rs) with ([S1] ^^ (2 + extra) *> eR Rs).
    eapply bounceTailB_raw; [lia|exact Hf]. }
  destruct d as [|d'].
  - destruct rest as [|[[|] d2] r2]; try (apply Hfall; exact Hs).
    rewrite eL_O01, eL_O1. cbn [lpow app Str_app].
    apply progress_trans with (eL r2 <{{D}} S0 >> [S1] ^^ (d2 + 3 + extra) *> eR Rs);
      [|eapply bounceTailB_raw; [lia|exact Hs]].
    apply progress_evstep_trans with
      ([S1] ^^ S (S d2) *> eL r2 <{{D}} S0 >> S1 >> [S1] ^^ extra *> eR Rs).
    + destruct b; execute.
    + eapply evstep_trans; [apply shiftD|].
      change (S1 >> [S1] ^^ extra *> eR Rs) with ([S1] *> [S1] ^^ extra *> eR Rs).
      rewrite lpow_snoc, lpow_sum. finish.
  - apply Hfall; exact Hs.
Qed.

Lemma stepClChain_raw L R s' :
  stepClChain L R = Some s' -> eL L <{{C}} eR R -[ M ]->+ to_config s'.
Proof.
  intro Hs. unfold stepClChain in Hs.
  destruct (stepClO01 L R) as [s1|] eqn:E1; [|discriminate].
  pose proof (stepClO01_raw _ _ _ E1) as H1.
  destruct s1 as [m1 L1 R1]; cbn [md LL RR] in Hs.
  destruct m1; try (inversion Hs; subst; exact H1).
  destruct L1 as [|[[|] d1] rest1]; try (inversion Hs; subst; exact H1).
  destruct (fst (peelZeroR R1) =? 0); [|inversion Hs; subst; exact H1].
  eapply progress_trans; [exact H1|].
  apply stepBrO01_raw. exact Hs.
Qed.

Theorem stepMacro1_runs s s' :
  stepMacro1 s = Some s' -> to_config s -[ M ]->+ to_config s'.
Proof.
  intro H. destruct s as [m L R].
  destruct m; unfold stepMacro1 in H; cbn [md LL RR] in H.
  - (* BR *)
    destruct L as [|[[|] d] xs]; [discriminate| |].
    + destruct (peelZeroR R) as [extra Rs] eqn:Ep.
      pose proof (eR_peelZeroR R) as HR. rewrite Ep in HR. cbn [fst snd] in HR.
      rewrite to_config_BR, HR, eL_O1.
      destruct (extra =? 0) eqn:E0; [|destruct (extra =? 1) eqn:E1; [|discriminate]];
        inversion H; subst s'; clear H;
        [apply Nat.eqb_eq in E0 | apply Nat.eqb_eq in E1]; subst extra;
        rewrite to_config_CL, eR_pushZerosR; cbn [eR wordR Str_app lpow app].
      * apply progress_evstep_trans with ([S1] ^^ S d *> eL xs <{{C}} S1 >> eR Rs);
          [destruct b; execute|].
        eapply evstep_trans; [apply walkC0|].
        change (S0 >> S1 >> eR Rs) with ([S0] *> S1 >> eR Rs).
        rewrite lpow_snoc. finish.
      * apply progress_evstep_trans with ([S1] ^^ S d *> eL xs <{{C}} S1 >> S1 >> eR Rs);
          [destruct b; execute|].
        eapply evstep_trans; [apply walkC0|].
        change (S0 >> S1 >> S1 >> eR Rs) with ([S0] *> S1 >> S1 >> eR Rs).
        rewrite lpow_snoc. finish.
    + apply stepBrO01_raw. exact H.
  - (* CL *)
    destruct L as [|[[|] d] rest]; try discriminate.
    apply stepClChain_raw. exact H.
  - (* ER *)
    destruct R as [|[[| | | |] d] rest].
    + inversion H; subst s'; clear H.
      rewrite to_config_ER, to_config_BR, eL_pushO1. cbn [eR].
      destruct b; execute.
    + inversion H; subst s'; clear H.
      rewrite to_config_ER, to_config_ER, eR_W001, eL_pushO1.
      match goal with |- context [[S1] ^^ ?n *> eL L] =>
        replace n with (S d + S d + S d) by lia end.
      rewrite lpow_one_triple.
      apply progress_evstep_trans with
        ([S1; S1; S1] *> eL L {{E}}> [S0; S0; S1] ^^ d *> eR rest).
      * destruct b; execute.
      * eapply evstep_trans; [apply walkW001|]. rewrite lpow_snoc. finish.
    + destruct L as [|[[|] dL] xs]; try discriminate.
      destruct xs as [|[[|] dx] xs']; try discriminate.
      destruct (peelZeroR rest) as [ex1 Rs1] eqn:Ep.
      pose proof (eR_peelZeroR rest) as HR. rewrite Ep in HR. cbn [fst snd] in HR.
      rewrite to_config_ER, eL_O1. cbn [eR wordR Str_app]. rewrite HR.
      destruct (ex1 =? 0) eqn:E0; [|destruct (ex1 =? 1) eqn:E1; [|discriminate]].
      * apply Nat.eqb_eq in E0; subst ex1.
        eapply progress_trans; [|apply stepClChain_raw; exact H].
        rewrite eR_pushZerosR. cbn [eR wordR Str_app lpow app].
        apply progress_evstep_trans with
          ([S1] ^^ S (S (S dL)) *> eL ((O01, dx) :: xs') <{{C}} S1 >> eR Rs1).
        -- destruct b; execute.
        -- eapply evstep_trans; [apply walkC0|].
           change (S0 >> S1 >> eR Rs1) with ([S0] *> S1 >> eR Rs1).
           rewrite lpow_snoc. finish.
      * apply Nat.eqb_eq in E1; subst ex1.
        inversion H; subst s'; clear H.
        rewrite to_config_CL, eR_pushZerosR. cbn [eR wordR Str_app lpow app].
        apply progress_evstep_trans with
          ([S1] ^^ S (S (S dL)) *> eL ((O01, dx) :: xs') <{{C}} S1 >> S1 >> eR Rs1).
        -- destruct b; execute.
        -- eapply evstep_trans; [apply walkC0|].
           change (S0 >> S1 >> S1 >> eR Rs1) with ([S0] *> S1 >> S1 >> eR Rs1).
           rewrite lpow_snoc. finish.
    + inversion H; subst s'; clear H.
      rewrite to_config_ER, to_config_FR, eL_pushO01. cbn [eR wordR Str_app lpow app].
      destruct b; execute.
    + discriminate.
    + inversion H; subst s'; clear H.
      rewrite to_config_ER, to_config_BR, eL_pushZeroFromO1_pushO1.
      cbn [eR wordR Str_app lpow app].
      destruct b; execute.
  - (* FR *)
    destruct L as [|[[|] d0] [|[[|] d1] sl]]; try discriminate;
      destruct d0; try discriminate.
    destruct (peelZeroR R) as [ex1 Rs] eqn:Ep1.
    pose proof (eR_peelZeroR R) as HR1. rewrite Ep1 in HR1. cbn [fst snd] in HR1.
    destruct (ex1 =? 0) eqn:E0; [|discriminate].
    apply Nat.eqb_eq in E0; subst ex1.
    destruct (peelZeroR Rs) as [ex2 Rs2] eqn:Ep2.
    pose proof (eR_peelZeroR Rs) as HR2. rewrite Ep2 in HR2. cbn [fst snd] in HR2.
    injection H as <-.
    apply progress_evstep_trans with
      (eL (pushZeroFromO1 (pushO1 2 ((O1, d1) :: sl))) {{B}}> [S1] ^^ ex2 *> eR Rs2);
      [|apply finishOnesB_raw].
    rewrite to_config_FR, HR1, HR2, eL_pushZeroFromO1_pushO1.
    cbn [eL lpow app Str_app].
    destruct b; execute.
Qed.

(** E facing [D011]: E0 -> 1RA, A1 -> 0RF, and F1 is undefined in both
    machines. *)
Theorem er_d011_halts L d rest :
  halts M (to_config (mk ER L ((D011, d) :: rest))).
Proof.
  apply halts_evstep with (c' := S0 >> S1 >> eL L {{F}}> S1 >> eR rest).
  - apply halted_halts. destruct b; reflexivity.
  - rewrite to_config_ER. cbn [eR wordR Str_app]. destruct b; execute.
Qed.

(** From the blank tape to [s0] (59 steps; F is never reached). *)
Theorem start_runs : c0 -[ M ]->* to_config s0.
Proof.
  unfold s0, to_config, c0, tape0. cbn [md LL RR eL eR wordR lpow app Str_app].
  destruct b; execute.
Qed.

(** The only stuck shape, stated on any state. *)
Theorem stuck_halts s :
  md s = ER -> (exists d rest, RR s = (D011, d) :: rest) ->
  halts M (to_config s).
Proof.
  destruct s as [m L R]; cbn [md RR]. intros -> [d [rest ->]].
  apply er_d011_halts.
Qed.

(** The step hypothesis of [halts_iff] (TM.v), given the invariant half:
    [P] is preserved by [stepMacro1], and a state in [P] where [stepMacro1]
    stops is E facing [D011]. *)
Theorem step_hyp (P : sys -> Prop)
  (Hpres : forall s s', P s -> stepMacro1 s = Some s' -> P s')
  (Hstuck : forall s, P s -> stepMacro1 s = None ->
    md s = ER /\ exists d rest, RR s = (D011, d) :: rest) :
  forall s, P s ->
  match stepMacro1 s with
  | Some s' => to_config s -[ M ]->+ to_config s' /\ P s'
  | None => halts M (to_config s)
  end.
Proof.
  intros s Hs. destruct (stepMacro1 s) as [s'|] eqn:E.
  - split; [apply stepMacro1_runs; exact E | eapply Hpres; eauto].
  - destruct (Hstuck s Hs E) as [Hm Hr]. apply stuck_halts; assumption.
Qed.

End Runs.

End F03S.
