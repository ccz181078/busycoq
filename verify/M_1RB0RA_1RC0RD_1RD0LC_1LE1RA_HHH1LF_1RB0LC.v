(** PR #110: two blank-tape entries into the same column closure.
    The second machine uses the same transition graph in different state
    coordinates, but its blank-tape startup reaches a different era. *)

From Coq Require Import Bool List Lists.Streams PeanoNat Lia ZifyNat QArith Lqa ZArith String.
From BusyCoq Require Import Individual62 M_1RB0LA_1LC1RF_HHH1LD_1RE0LA_1RA0RB_1RE0RF.
Import ListNotations.

Set Default Goal Selector "!".
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).

Local Notation "'0inf'" := (@const Sym S0).

Definition tm := Eval compute in (TM_from_str "1RB0RA_1RC0RD_1RD0LC_1LE1RA_---1LF_1RB0LC").
Arguments tm _ : simpl never.

Definition isoPerm (q : Q) : Q :=
  match q with
  | A => C
  | B => D
  | C => E
  | D => F
  | E => B
  | F => A
  end.

Definition conjCfg (c : Q * tape) : Q * tape :=
  let '(q, t) := c in (isoPerm q, t).

Lemma transition_conj (q : Q) (s : Sym) :
  tm (isoPerm q, s) =
    option_map (fun '(s', d, q') => (s', d, isoPerm q')) (M_1RB0LA_1LC1RF_HHH1LD_1RE0LA_1RA0RB_1RE0RF.tm (q, s)).
Proof. destruct q, s; reflexivity. Qed.

Lemma step_conj (c c' : Q * tape) :
  c -[ M_1RB0LA_1LC1RF_HHH1LD_1RE0LA_1RA0RB_1RE0RF.tm ]-> c' ->
  conjCfg c -[ tm ]-> conjCfg c'.
Proof.
  destruct 1; cbn [conjCfg].
  - apply step_left. rewrite transition_conj, H. reflexivity.
  - apply step_right. rewrite transition_conj, H. reflexivity.
Qed.

Lemma multistep_conj (n : nat) (c c' : Q * tape) :
  c -[ M_1RB0LA_1LC1RF_HHH1LD_1RE0LA_1RA0RB_1RE0RF.tm ]->> n / c' ->
  conjCfg c -[ tm ]->> n / conjCfg c'.
Proof.
  induction 1 as [c | n c c1 c2 H1 _ IH].
  - constructor.
  - econstructor; [exact (step_conj c c1 H1) | exact IH].
Qed.

Lemma init_reaches_era18 :
  c0 -[ tm ]->* (0inf <{{C}} (w1 ^^ 18 *> w0 *> wE *> w2 *> 0inf)).
Proof.
  unfold w1, w0, wE, w2; cbn [lpow List.app].
  rewrite c0_to_cconfig.
  repeat rewrite Str_cons_def.
  repeat rewrite <- Str_app_assoc.
  repeat rewrite simpl_directed_head_l.
  repeat rewrite simpl_directed_head_r.
  repeat rewrite l_const0_app_nil.
  repeat rewrite r_const0_app_nil.
  repeat rewrite config_to_cconfig.
  apply cconfig_evstep_dec_spec with (n := 18 * 400).
  vm_compute.
  reflexivity.
Qed.

Lemma primed_tail_prefix (N : nat) :
  exists rest, tailSeq 18 (S (S N)) = 7 :: 7 :: rest.
Proof.
  induction N as [| N [rest hrest]].
  - exists ([] : list nat). reflexivity.
  - exists (rest ++ [(18 + S (S N)) / 3 + 1]).
    change (tailSeq 18 (S (S N)) ++ [(18 + S (S N)) / 3 + 1] =
            7 :: 7 :: rest ++ [(18 + S (S N)) / 3 + 1]).
    rewrite hrest. reflexivity.
Qed.

Lemma run1_primed_safe (N : nat) :
  isSafeZero (fst (run1Full s4 0 (tailSeq 18 N) 0)) = true.
Proof.
  destruct N as [| [| N]]; try reflexivity.
  destruct (primed_tail_prefix N) as [rest hrest].
  pose proof (tailSeq_allPos 18 (S (S N))) as hpos.
  rewrite hrest in hpos |- *.
  assert (hrest_pos : forall x, In x rest -> 1 <= x).
  { intros x hx. apply hpos. right; right; exact hx. }
  (* The first two gaps move s4 to the ordinary s1 column. *)
  change (isSafeZero (fst (run1Full s4 0 (7 :: 7 :: rest) 0))) with
    (isSafeZero (2 :: fst (run1Full s1 2 rest 0))).
  pose proof (run1Full_from_s1_allPos s1 2 rest 0 (or_introl eq_refl) hrest_pos) as hall.
  apply isSafeZero_of_allPos.
  intros x [<- | hx']; [lia | exact (hall x hx')].
Qed.

Lemma eraStream_primed (N : nat) :
  exists r', RunEv (eraStream 18 N) (w2 *> 0inf) r'.
Proof.
  pose proof (tailSeq_allPos 18 N) as hpos.
  pose proof (safe1_of_allPos s4 (tailSeq 18 N) hpos) as hsafe1.
  assert (hinv4 : Inv1 s4 0 0%Q 2%Q) by (cbn [Inv1]; repeat split; qlra).
  pose proof (inv1_full s4 0 (tailSeq 18 N) 0 0%Q 2%Q hinv4
    (proj1 (tailSeq_good 18 N 2%Q ltac:(vm_compute; discriminate))) hsafe1) as hgood1.
  pose proof (run1_primed_safe N) as hsf1.
  set (res := run1Full s4 0 (tailSeq 18 N) 0).
  fold res in hgood1, hsf1.
  destruct (main_stream (List.length (fst res)) (sum_list (fst res) + snd res)
    (fst res) (snd res) (Nat.le_refl _) (Nat.le_refl _) hgood1 hsf1) as [r1 hr1].
  pose proof (rep_B_run1Evs s4 0 (tailSeq 18 N) 0 hsafe1) as hev_eq.
  cbn [repB List.app] in hev_eq. fold res in hev_eq.
  rewrite <- hev_eq in hr1.
  destruct (lift1_run s4 (tailSeq 18 N) 0 hsafe1 hr1) as [r_end hrun_tail].
  cbn [repB tok1] in hrun_tail. rewrite app_nil_r in hrun_tail.
  assert (hstep1 : RunEv (gapEv 1) (w2 *> 0inf) (w4 *> 0inf)).
  { cbn [gapEv repB List.app].
    exact (RunEv_cons (stepEv_w2_B 0inf) (runEv_single (stepEv_w3_S 0inf))). }
  pose proof (runEv_append hstep1 hrun_tail) as hfull.
  change (gapEv 1 ++ gapsEv (tailSeq 18 N)) with (gapsEv (1 :: tailSeq 18 N)) in hfull.
  rewrite <- (eraStream_eq_gapsEv 18 N) in hfull.
  destruct (runEv_prefix hfull) as [r' [hr' _]].
  exists r'. exact hr'.
Qed.

Theorem nonhalt : ~ halts tm c0.
Proof.
  apply (entry_nonhalt tm conjCfg multistep_conj 18 ltac:(lia) (w2 *> 0inf)).
  - exact init_reaches_era18.
  - exact eraStream_primed.
Qed.
