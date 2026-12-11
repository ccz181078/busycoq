(* Two BEC machines with a common physical table.  A frozen column is
   summarized by its fee and two local transition laws.  The event machine
   acts only at the exposed end; unknown wall length and suffixes cannot be
   inspected. TM145 also proves a paired return on an arbitrary pure word. *)
From Coq Require Import Bool List Streams PeanoNat NArith ZifyN Lia String.
From BusyCoq Require Import Individual62 ES_v3 Helper.
From BusyCoq Require Eqb.
Import ListNotations.
Local Close Scope sym_scope. Local Open Scope N_scope.
Local Open Scope bool_scope. Local Open Scope list_scope.
Set Default Goal Selector "!".
Local Unset Lia Cache. Local Unset Nia Cache.
Module BECPorts.

Module Physical.
Ltac es_v3_TL ::= constr:(3000%nat).
Definition tm_mir : TM := fun '(q, s) =>
  match q, s with
  | A, S0 => Some (S1, R, B)
  | A, S1 => Some (S0, L, B)
  | B, S0 => Some (S1, R, C)
  | B, S1 => Some (S0, L, D)
  | C, S0 => Some (S0, L, A)
  | C, S1 => Some (S1, R, D)
  | D, S0 => Some (S1, L, C)
  | D, S1 => Some (S1, L, E)
  | E, S0 => Some (S1, L, F)
  | E, S1 => Some (S0, R, E)
  | F, S0 => Some (S1, L, D)
  | F, S1 => None
  end.
Arguments tm_mir _ : simpl never.

Definition eq0 (n : N) : bool := (n =? 0)%N.

Definition eq1 (n : N) : bool := (n =? 1)%N.

Definition eq2 (n : N) : bool := (n =? 2)%N.

Definition repWord (w : list Sym) (n : N) (s : side) : side :=
  N.iter n (fun r => w *> r) s.

Definition encBlk (z a : N) (s : side) : side :=
  repWord [S0] (z + 1) (repWord [S1] (a + 1) s).

Definition repBlk (z a n : N) (s : side) : side :=
  N.iter n (encBlk z a) s.

Definition encSlot2 (m prevTopAr : N) (rb : side) : side :=
  if eq0 m then encBlk 0 prevTopAr rb
  else encBlk 0 0 (repBlk 2 0 (m - 1) (encBlk 2 prevTopAr rb)).

Definition cfgEL (l1 rm1 : N) (lb rb : side) : Q * tape :=
  (repWord [S1] l1 lb) <{{E}} (repWord [S1] (rm1 + 1) rb).

Definition cfgAL (l1 : N) (lb rb : side) : Q * tape :=
  (repWord [S1] l1 lb) <{{A}} rb.

Lemma eq0_spec (x : N) : Bool.reflect (x = 0) (eq0 x). Proof. apply N.eqb_spec. Qed.

Lemma repWord_succ w n s : repWord w (N.succ n) s = w *> repWord w n s.
Proof. unfold repWord. apply N.iter_succ. Qed.

Lemma repBlk_0 z a s : repBlk z a 0 s = s.
Proof. reflexivity. Qed.

Lemma repBlk_1 z a s : repBlk z a 1 s = encBlk z a s.
Proof. reflexivity. Qed.

Lemma repBlk_succ z a n s : repBlk z a (N.succ n) s = encBlk z a (repBlk z a n s).
Proof. unfold repBlk. apply N.iter_succ. Qed.

Lemma repBlk_add1 z a n s : repBlk z a (n + 1) s = encBlk z a (repBlk z a n s).
Proof. rewrite N.add_1_r. apply repBlk_succ. Qed.

Lemma repBlk_add z a k1 k2 s : repBlk z a (k1 + k2) s = repBlk z a k1 (repBlk z a k2 s).
Proof. unfold repBlk. apply N.iter_add. Qed.

Lemma repBlk_comm1 z a k s : repBlk z a k (encBlk z a s) = encBlk z a (repBlk z a k s).
Proof.
  change (repBlk z a k (repBlk z a 1 s) = repBlk z a 1 (repBlk z a k s)).
  rewrite <- !repBlk_add, N.add_comm. reflexivity.
Qed.

Definition encDig2 (st : N) (lb : side) : side :=
  if eq0 st then encBlk 4 1 lb else encBlk 1 4 lb.

Definition encDig4 (st : N) (lb : side) : side :=
  if eq0 st then encBlk 7 1 lb
  else if eq1 st then encBlk 1 2 (encBlk 2 1 lb)
  else if eq2 st then encBlk 4 4 lb
  else encBlk 1 7 lb.

Definition ptrans {c1 c2 c3} (h1 : c1 -[ tm_mir ]->+ c2) (h2 : c2 -[ tm_mir ]->+ c3) :
    c1 -[ tm_mir ]->+ c3 := progress_trans tm_mir c1 c2 c3 h1 h2.

Definition ps_trans {c1 c2 c3} (h1 : c1 -[ tm_mir ]->+ c2) (h2 : c2 -[ tm_mir ]->* c3) :
    c1 -[ tm_mir ]->+ c3 := progress_evstep_trans tm_mir c1 c2 c3 h1 h2.

Definition sp_trans {c1 c2 c3} (h1 : c1 -[ tm_mir ]->* c2) (h2 : c2 -[ tm_mir ]->+ c3) :
    c1 -[ tm_mir ]->+ c3 := evstep_progress_trans tm_mir c1 c2 c3 h1 h2.

Definition ss_trans {c1 c2 c3} (h1 : c1 -[ tm_mir ]->* c2) (h2 : c2 -[ tm_mir ]->* c3) :
    c1 -[ tm_mir ]->* c3 := evstep_trans tm_mir c1 c2 c3 h1 h2.

Definition p_to_s {c1 c2} (h : c1 -[ tm_mir ]->+ c2) : c1 -[ tm_mir ]->* c2 :=
  progress_evstep tm_mir c1 c2 h.

Lemma repeat_list (w:list Sym) n l : repWord w n l = (w ^^ N.to_nat n) *> l.
Proof. induction n using N.peano_ind; [reflexivity|].
  rewrite N2Nat.inj_succ, repWord_succ, IHn. cbn [lpow]. now rewrite Str_app_assoc. Qed.
Ltac local_wds :=
  unfold cfgEL,cfgAL,encBlk;
  repeat rewrite repeat_list;
  repeat rewrite N2Nat.inj_add;
  change (N.to_nat 0) with 0%nat in *; change (N.to_nat 1) with 1%nat in *;
  change (N.to_nat 2) with 2%nat in *; change (N.to_nat 3) with 3%nat in *;
  change (N.to_nat 4) with 4%nat in *; change (N.to_nat 5) with 5%nat in *;
  change (N.to_nat 6) with 6%nat in *; change (N.to_nat 7) with 7%nat in *;
  change (N.to_nat 8) with 8%nat in *; change (N.to_nat 9) with 9%nat in *;
  change (N.to_nat 10) with 10%nat in *;
  repeat match goal with |- context [Nat.add ?x ?k] =>
    is_ground k; tryif is_ground x then fail 1 else rewrite (Nat.add_comm x k)
  end.

Lemma rule_M6_one (zr ar : N) (lb rb : side) :
  cfgAL 2 (encBlk 1 1 lb) (encBlk zr ar rb) -[ tm_mir ]->+
  cfgAL 2 lb (encBlk 0 0 (encBlk (zr + 2) ar rb)).
Proof. local_wds. es' (N.to_nat zr) (N.to_nat ar) & lb rb. Qed.

Lemma rule_M6_tail k : forall (lb r0 : side),
  cfgAL 2 (repBlk 1 1 k lb) (encBlk 0 0 r0) -[ tm_mir ]->*
  cfgAL 2 lb (encBlk 0 0 (repBlk 2 0 k r0)).
Proof.
  induction k using N.peano_ind; intros lb r0.
  - apply evstep_refl.
  - rewrite !repBlk_succ.
    eapply ss_trans; [apply p_to_s, rule_M6_one|].
    eapply ss_trans; [apply IHk|].
    rewrite repBlk_comm1. apply evstep_refl.
Qed.

Lemma odom_entry (lb rb : side) :
  cfgAL 0 (encBlk 0 1 lb) (encBlk 0 2 (encBlk 1 0 (encBlk 2 0 rb))) -[ tm_mir ]->+
  cfgAL 4 lb (encBlk 0 2 (encBlk 0 0 (encBlk 2 0 rb))).
Proof. local_wds. es' & lb rb. Qed.

Lemma odom_exit (lb rb : side) :
  cfgEL 3 4 lb (encBlk 0 0 (encBlk 2 0 rb)) -[ tm_mir ]->+
  cfgAL 0 (encBlk 0 1 (encBlk 1 1 lb)) (encBlk 0 2 (encBlk 1 0 rb)).
Proof. local_wds. es' & lb rb. Qed.

Lemma odom_left_11 (ar' : N) (lb rb : side) :
  cfgAL 4 (encBlk 1 1 lb) (encBlk 0 (ar' + 2) rb) -[ tm_mir ]->+
  cfgAL 4 lb (encBlk 0 2 (encBlk 0 (ar' + 2) rb)).
Proof. local_wds. es' (N.to_nat ar') & lb rb. Qed.

Lemma odom_left_14 (ar' : N) (lb rb : side) :
  cfgAL 4 (encBlk 1 4 lb) (encBlk 0 (ar' + 2) rb) -[ tm_mir ]->+
  cfgAL 4 lb (encBlk 0 5 (encBlk 0 (ar' + 2) rb)).
Proof. local_wds. es' (N.to_nat ar') & lb rb. Qed.

Lemma odom_left_17 (ar' : N) (lb rb : side) :
  cfgAL 4 (encBlk 1 7 lb) (encBlk 0 (ar' + 2) rb) -[ tm_mir ]->+
  cfgAL 4 lb (encBlk 0 8 (encBlk 0 (ar' + 2) rb)).
Proof. local_wds. es' (N.to_nat ar') & lb rb. Qed.

Lemma odom_abs_0 (ar' : N) (lb rb : side) :
  cfgAL 4 (encBlk 4 1 lb) (encBlk 0 (ar' + 2) rb) -[ tm_mir ]->+
  cfgEL 3 (ar' + 4) (encBlk 1 4 lb) rb.
Proof. local_wds. es' (N.to_nat ar') & lb rb. Qed.

Lemma odom_abs_1 (ar' : N) (lb rb : side) :
  cfgAL 4 (encBlk 4 4 lb) (encBlk 0 (ar' + 2) rb) -[ tm_mir ]->+
  cfgEL 3 (ar' + 4) (encBlk 1 7 lb) rb.
Proof. local_wds. es' (N.to_nat ar') & lb rb. Qed.

Lemma odom_abs_2 (ar' : N) (lb rb : side) :
  cfgAL 4 (encBlk 7 1 lb) (encBlk 0 (ar' + 2) rb) -[ tm_mir ]->+
  cfgEL 3 (ar' + 4) (encBlk 1 2 (encBlk 2 1 lb)) rb.
Proof. local_wds. es' (N.to_nat ar') & lb rb. Qed.

Lemma odom_abs_3 (ar' : N) (lb rb : side) :
  cfgAL 4 (encBlk 1 2 (encBlk 2 1 lb)) (encBlk 0 (ar' + 2) rb) -[ tm_mir ]->+
  cfgEL 3 (ar' + 4) (encBlk 4 4 lb) rb.
Proof. local_wds. es' (N.to_nat ar') & lb rb. Qed.

Lemma odom_ret_0 (ar' : N) (lb rb : side) :
  cfgEL 3 4 lb (encBlk 0 (ar' + 2) rb) -[ tm_mir ]->+
  cfgEL 3 (ar' + 4) (encBlk 1 1 lb) rb.
Proof. local_wds. es' (N.to_nat ar') & lb rb. Qed.

Lemma odom_ret_1 (ar' : N) (lb rb : side) :
  cfgEL 3 7 lb (encBlk 0 (ar' + 2) rb) -[ tm_mir ]->+
  cfgEL 3 (ar' + 4) (encBlk 4 1 lb) rb.
Proof. local_wds. es' (N.to_nat ar') & lb rb. Qed.

Lemma odom_ret_2 (ar' : N) (lb rb : side) :
  cfgEL 3 10 lb (encBlk 0 (ar' + 2) rb) -[ tm_mir ]->+
  cfgEL 3 (ar' + 4) (encBlk 7 1 lb) rb.
Proof. local_wds. es' (N.to_nat ar') & lb rb. Qed.

Lemma el37_exit_00 (zr1 ar1 : N) (l0 rb : side) :
  cfgEL 3 7 l0 (encBlk 0 0 (encBlk (zr1 + 1) ar1 rb)) -[ tm_mir ]->+
  cfgAL 0 (encBlk 0 1 (encBlk 4 1 l0)) (encBlk 0 2 (encBlk zr1 ar1 rb)).
Proof. local_wds. es' (N.to_nat zr1) (N.to_nat ar1) & l0 rb. Qed.

Lemma el34_exit_00 (zr1 ar1 : N) (l0 rb : side) :
  cfgEL 3 4 l0 (encBlk 0 0 (encBlk (zr1 + 1) ar1 rb)) -[ tm_mir ]->+
  cfgAL 0 (encBlk 0 1 (encBlk 1 1 l0)) (encBlk 0 2 (encBlk zr1 ar1 rb)).
Proof. local_wds. es' (N.to_nat zr1) (N.to_nat ar1) & l0 rb. Qed.

Lemma odom_entry_gen (zr1 ar1 : N) (lb rb : side) :
  cfgAL 0 (encBlk 0 1 lb) (encBlk 0 2 (encBlk (zr1 + 1) ar1 rb)) -[ tm_mir ]->+
  cfgAL 4 lb (encBlk 0 2 (encBlk zr1 ar1 rb)).
Proof. local_wds. es' (N.to_nat zr1) (N.to_nat ar1) & lb rb. Qed.

Lemma rule_AL2_4a (a ar : N) (lb rb : side) :
  cfgAL 2 (encBlk 4 a lb) (encBlk 0 0 (encBlk 2 ar rb)) -[ tm_mir ]->+
  cfgAL (a + 1) lb (encBlk 0 0 (encBlk 2 5 (encBlk 0 ar rb))).
Proof. local_wds. es' (N.to_nat a) (N.to_nat ar) & lb rb. Qed.

Lemma rule_AL2_7a (a ar : N) (lb rb : side) :
  cfgAL 2 (encBlk 7 a lb) (encBlk 0 0 (encBlk 2 0 (encBlk 2 0 (encBlk 2 ar rb)))) -[ tm_mir ]->+
  cfgAL (a + 1) lb (encBlk 0 0 (encBlk 2 8 (encBlk 0 2 (encBlk 0 2 (encBlk 0 ar rb))))).
Proof. local_wds. es' (N.to_nat a) (N.to_nat ar) & lb rb. Qed.

Definition WaveRel (x y : side) : Prop :=
  forall ar' rb,
    cfgAL 4 x (encBlk 0 (ar' + 2) rb) -[ tm_mir ]->+ cfgEL 3 (ar' + 4) y rb.

Lemma wave_11 m : forall x y,
  WaveRel x y -> WaveRel (repBlk 1 1 m x) (repBlk 1 1 m y).
Proof.
  induction m using N.peano_ind; intros x y Hw ar' rb.
  - apply Hw.
  - rewrite !repBlk_succ.
    eapply ptrans; [apply odom_left_11|].
    eapply ptrans; [apply (IHm _ _ Hw 0)|].
    apply odom_ret_0.
Qed.

Inductive MultiWaveRel : N -> side -> side -> Prop :=
| MW_zero (x : side) : MultiWaveRel 0 x x
| MW_step (u : N) (x mid y : side) :
    WaveRel x mid -> MultiWaveRel u mid y -> MultiWaveRel (u + 1) x y.

Lemma multiWave_cast {u1 u2 x y} (hu : u1 = u2) (h : MultiWaveRel u1 x y) :
  MultiWaveRel u2 x y.
Proof. subst. exact h. Qed.

Lemma multiWave_trans {u1 u2 x mid y}
    (h1 : MultiWaveRel u1 x mid) (h2 : MultiWaveRel u2 mid y) :
  MultiWaveRel (u1 + u2) x y.
Proof.
  induction h1 as [z | u x1 m1 y1 Hw _ IH].
  - exact h2.
  - apply (multiWave_cast (u1 := (u + u2) + 1)); [lia|].
    eapply MW_step; [exact Hw | apply IH, h2].
Qed.

Lemma multiWave_single {x y} (hw : WaveRel x y) : MultiWaveRel 1 x y.
Proof. exact (MW_step 0 x y y hw (MW_zero y)). Qed.

Lemma mw_one_inv {x y} (h : MultiWaveRel 1 x y) : WaveRel x y.
Proof.
  inversion h as [|u x0 mid y0 Hw Hrest Heq].
  assert (Hu : u = 0) by lia. subst u.
  inversion Hrest; [subst; exact Hw | lia].
Qed.

Lemma mw_dig2_01 z : MultiWaveRel 1 (encDig2 0 z) (encDig2 1 z).
Proof. apply multiWave_single. intros ar' r. apply odom_abs_0. Qed.

Lemma mw_dig2_10 m {x y} (hw : WaveRel x y) :
  MultiWaveRel 1 (encDig2 1 (repBlk 1 1 m x)) (encDig2 0 (repBlk 1 1 m y)).
Proof.
  apply multiWave_single. intros ar' r. unfold encDig2.
  eapply ptrans; [apply odom_left_14|].
  eapply ptrans; [apply (wave_11 m _ _ hw 3)|].
  apply odom_ret_1.
Qed.

Lemma mw_dig4_01 z : MultiWaveRel 1 (encDig4 0 z) (encDig4 1 z).
Proof. apply multiWave_single. intros ar' r. apply odom_abs_2. Qed.

Lemma mw_dig4_12 z : MultiWaveRel 1 (encDig4 1 z) (encDig4 2 z).
Proof. apply multiWave_single. intros ar' r. apply odom_abs_3. Qed.

Lemma mw_dig4_23 z : MultiWaveRel 1 (encDig4 2 z) (encDig4 3 z).
Proof. apply multiWave_single. intros ar' r. apply odom_abs_1. Qed.

Lemma mw_dig4_30 m {x y} (hw : WaveRel x y) :
  MultiWaveRel 1 (encDig4 3 (repBlk 1 1 m x)) (encDig4 0 (repBlk 1 1 m y)).
Proof.
  apply multiWave_single. intros ar' r. unfold encDig4.
  eapply ptrans; [apply odom_left_17|].
  eapply ptrans; [apply (wave_11 m _ _ hw 6)|].
  apply odom_ret_2.
Qed.

Lemma mw_cycle2 m {u x y} (h : MultiWaveRel u x y) :
  MultiWaveRel (2 * u) (encDig2 0 (repBlk 1 1 m x)) (encDig2 0 (repBlk 1 1 m y)).
Proof.
  induction h as [z | u x1 m1 y1 Hw _ IH].
  - apply MW_zero.
  - apply (multiWave_cast (u1 := (1 + 1) + 2 * u)); [lia|].
    eapply multiWave_trans; [| exact IH].
    eapply multiWave_trans; [apply mw_dig2_01 | apply mw_dig2_10, Hw].
Qed.

Lemma mw_cycle4 m {u x y} (h : MultiWaveRel u x y) :
  MultiWaveRel (4 * u) (encDig4 0 (repBlk 1 1 m x)) (encDig4 0 (repBlk 1 1 m y)).
Proof.
  induction h as [z | u x1 m1 y1 Hw _ IH].
  - apply MW_zero.
  - apply (multiWave_cast (u1 := (((1 + 1) + 1) + 1) + 4 * u)); [lia|].
    eapply multiWave_trans; [| exact IH].
    eapply multiWave_trans; [eapply multiWave_trans; [eapply multiWave_trans; [apply mw_dig4_01 | apply mw_dig4_12] | apply mw_dig4_23] | apply mw_dig4_30, Hw].
Qed.

Lemma mw_rad4_noCarry {st nst} z (hst : st < nst) (hnst : nst <= 3) :
  MultiWaveRel (nst - st) (encDig4 st z) (encDig4 nst z).
Proof.
  assert (Hst : st = 0 \/ st = 1 \/ st = 2) by lia.
  assert (Hnst : nst = 1 \/ nst = 2 \/ nst = 3) by lia.
  destruct Hst as [-> | [-> | ->]]; destruct Hnst as [-> | [-> | ->]]; try lia.
  - apply mw_dig4_01.
  - apply (multiWave_cast (u1 := 1 + 1)); [reflexivity|].
    eapply multiWave_trans; [apply mw_dig4_01 | apply mw_dig4_12].
  - apply (multiWave_cast (u1 := (1 + 1) + 1)); [reflexivity|].
    eapply multiWave_trans; [eapply multiWave_trans; [apply mw_dig4_01 | apply mw_dig4_12] | apply mw_dig4_23].
  - apply mw_dig4_12.
  - apply (multiWave_cast (u1 := 1 + 1)); [reflexivity|].
    eapply multiWave_trans; [apply mw_dig4_12 | apply mw_dig4_23].
  - apply mw_dig4_23.
Qed.

Lemma mw_rad4_suffix nst z (hnst : nst <= 3) :
  MultiWaveRel nst (encDig4 0 z) (encDig4 nst z).
Proof.
  destruct (eq0_spec nst) as [->|Hne].
  - apply MW_zero.
  - apply (multiWave_cast (u1 := nst - 0)); [lia|]. apply mw_rad4_noCarry; lia.
Qed.

Lemma oneWave_outer m {x y} (rb : side) (hw : WaveRel x y) :
  cfgAL 0 (encBlk 0 1 (repBlk 1 1 m x)) (encBlk 0 2 (encBlk 1 0 (encBlk 2 0 rb))) -[ tm_mir ]->+
  cfgAL 0 (encBlk 0 1 (repBlk 1 1 (m + 1) y)) (encBlk 0 2 (encBlk 1 0 rb)).
Proof.
  eapply ptrans; [apply odom_entry|].
  eapply ptrans; [apply (wave_11 m _ _ hw 0)|].
  eapply ps_trans; [apply odom_exit|].
  rewrite repBlk_add1. apply evstep_refl.
Qed.

Lemma multiWave_outer {u x y} (hmw : MultiWaveRel u x y) :
  forall m (rb : side),
    cfgAL 0 (encBlk 0 1 (repBlk 1 1 m x)) (encBlk 0 2 (encBlk 1 0 (repBlk 2 0 u rb))) -[ tm_mir ]->*
    cfgAL 0 (encBlk 0 1 (repBlk 1 1 (m + u) y)) (encBlk 0 2 (encBlk 1 0 rb)).
Proof.
  induction hmw as [z | u x1 mid y1 Hw _ IH]; intros m rb.
  - rewrite repBlk_0, N.add_0_r. apply evstep_refl.
  - rewrite repBlk_add1.
    eapply ss_trans; [apply p_to_s, (oneWave_outer m _ Hw)|].
    eapply ss_trans; [apply (IH (m + 1) rb)|].
    replace (m + 1 + u) with (m + (u + 1)) by lia. apply evstep_refl.
Qed.

Lemma repBlk_2 z a s : repBlk z a 2 s = encBlk z a (encBlk z a s).
Proof. reflexivity. Qed.

Lemma rule_base_al0_21 (lb : side) :
  cfgAL 0 (encBlk 2 1 lb) (encBlk 0 2 (const S0)) -[ tm_mir ]->+
  cfgAL 2 lb (encBlk 0 0 (encBlk 2 2 (const S0))).
Proof. local_wds. es' & lb. Qed.

Lemma rule_el34_nil (lb : side) :
  cfgEL 3 4 lb (const S0) -[ tm_mir ]->+
  cfgAL 0 (encBlk 2 1 lb) (encBlk 0 2 (const S0)).
Proof. local_wds. es' & lb. Qed.

Lemma mw_lift_11 m {u x y} (h : MultiWaveRel u x y) :
  MultiWaveRel u (repBlk 1 1 m x) (repBlk 1 1 m y).
Proof.
  induction h as [z|u x1 mid y1 Hw _ IH].
  - apply MW_zero.
  - eapply MW_step; [apply wave_11, Hw | exact IH].
Qed.

Lemma multiWave_split u1 : forall u2 x y,
  MultiWaveRel (u1 + u2) x y ->
  exists mid, MultiWaveRel u1 x mid /\ MultiWaveRel u2 mid y.
Proof.
  induction u1 using N.peano_ind; intros u2 x y Hmw.
  - exists x. split; [apply MW_zero | exact Hmw].
  - assert (H' : MultiWaveRel ((u1 + u2) + 1) x y) by (apply (multiWave_cast (u1 := N.succ u1 + u2)); [lia | exact Hmw]).
    inversion H' as [|u' x0 mid y0 Hw Hrest Heq]; [lia|].
    assert (Hu : u' = u1 + u2) by lia; subst u'.
    destruct (IHu1 u2 mid y Hrest) as [mid2 [Hm1 Hm2]].
    exists mid2. split; [|exact Hm2].
    apply (multiWave_cast (u1 := u1 + 1)); [lia | eapply MW_step; [exact Hw | exact Hm1]].
Qed.

Lemma oneWave_to_ar m ar {x y} rb (hw : WaveRel x y) :
  cfgAL 0 (encBlk 0 1 (repBlk 1 1 m x)) (encBlk 0 2 (encBlk 1 0 (encBlk 2 ar rb))) -[ tm_mir ]->+
  cfgAL 0 (encBlk 0 1 (repBlk 1 1 (m + 1) y)) (encBlk 0 2 (encBlk 1 ar rb)).
Proof.
  eapply ptrans; [apply (odom_entry_gen 0 0)|].
  eapply ptrans; [apply (wave_11 m _ _ hw 0)|].
  eapply ps_trans; [apply (el34_exit_00 1 ar)|].
  rewrite repBlk_add1. apply evstep_refl.
Qed.

Lemma oneWave_last m ar (har : 2 <= ar) {x y} rb (hw : WaveRel x y) :
  cfgAL 0 (encBlk 0 1 (repBlk 1 1 m x)) (encBlk 0 2 (encBlk 1 ar rb)) -[ tm_mir ]->+
  cfgEL 3 (ar + 2) (repBlk 1 1 (m + 1) y) rb.
Proof.
  eapply ptrans; [apply (odom_entry_gen 0 ar)|].
  eapply ptrans; [apply (wave_11 m _ _ hw 0)|].
  pose proof (odom_ret_0 (ar - 2) (repBlk 1 1 m y) rb) as HR.
  replace (ar - 2 + 2) with ar in HR by lia.
  replace (ar - 2 + 4) with (ar + 2) in HR by lia.
  rewrite repBlk_add1. exact HR.
Qed.

Lemma runWaves_20_tail m0 k : forall ar (har : 2 <= ar) x y rb,
  MultiWaveRel (k + 1) x y ->
  cfgAL 0 (encBlk 0 1 (repBlk 1 1 m0 x))
    (encBlk 0 2 (if eq0 k then encBlk 1 ar rb
                 else encBlk 1 0 (repBlk 2 0 (k - 1) (encBlk 2 ar rb)))) -[ tm_mir ]->+
  cfgEL 3 (ar + 2) (repBlk 1 1 (m0 + k + 1) y) rb.
Proof.
  intros ar har x y rb Hmw.
  destruct (eq0_spec k) as [->|Hk].
  - rewrite N.add_0_r. apply oneWave_last; [exact har | apply mw_one_inv, Hmw].
  - set (j := k - 1).
    assert (Hjk : k = j + 1) by (unfold j; lia).
    destruct (multiWave_split j 2 x y ltac:(apply (multiWave_cast (u1 := k + 1)); [lia | exact Hmw])) as [mid1 [H1 H2]].
    destruct (multiWave_split 1 1 mid1 y H2) as [mid2 [Ha Hb]].
    eapply sp_trans; [apply (multiWave_outer H1 m0 (encBlk 2 ar rb))|].
    eapply ptrans; [apply (oneWave_to_ar (m0 + j) ar rb (mw_one_inv Ha))|].
    eapply ps_trans; [apply (oneWave_last (m0 + j + 1) ar har rb (mw_one_inv Hb))|].
    replace (m0 + j + 1 + 1) with (m0 + k + 1) by lia. apply evstep_refl.
Qed.

Definition WaveSink (c ar : N) (rb : side) (goal : side -> Q * tape) : Prop :=
  forall x y, MultiWaveRel c x y -> cfgEL 3 (ar + 2) x rb -[ tm_mir ]->+ goal y.

Lemma el37_slot2_waves {c ar} (har : 2 <= ar) m {rb goal} (hs : WaveSink c ar rb goal) :
  forall x y, MultiWaveRel (m + c) (encBlk 4 1 x) y ->
    cfgEL 3 7 x (encSlot2 m ar rb) -[ tm_mir ]->+ goal (repBlk 1 1 m y).
Proof.
  intros x y Hmw. unfold encSlot2. destruct (eq0_spec m) as [->|Hm].
  - rewrite repBlk_0.
    pose proof (odom_ret_1 (ar - 2) x rb) as HR.
    replace (ar - 2 + 2) with ar in HR by lia.
    replace (ar - 2 + 4) with (ar + 2) in HR by lia.
    eapply ptrans; [exact HR | apply hs, Hmw].
  - destruct (multiWave_split m c _ _ Hmw) as [mid [H1 H2]].
    set (km := m - 1). assert (Hkm : m = km + 1) by (unfold km; lia).
    eapply ptrans; [| apply hs, (mw_lift_11 m H2)].
    destruct (eq0_spec km) as [Hkm0|Hkm'].
    + rewrite Hkm0, repBlk_0.
      eapply ptrans; [apply (el37_exit_00 1 ar)|].
      pose proof (runWaves_20_tail 0 0 ar har _ _ rb ltac:(apply (multiWave_cast (u1 := m)); [lia | exact H1])) as Hrun.
      cbn [eq0 N.eqb] in Hrun. rewrite !repBlk_0 in Hrun.
      eapply ps_trans; [exact Hrun|]. replace m with (0 + 0 + 1) by lia. apply evstep_refl.
    + replace km with ((km - 1) + 1) by lia. rewrite repBlk_add1.
      eapply ptrans; [apply (el37_exit_00 1 0)|].
      pose proof (runWaves_20_tail 0 km ar har _ _ rb ltac:(apply (multiWave_cast (u1 := m)); [lia | exact H1])) as Hrun.
      destruct (eq0_spec km); [lia|]. rewrite repBlk_0 in Hrun.
      eapply ps_trans; [exact Hrun|]. replace (0 + km + 1) with m by lia. apply evstep_refl.
Qed.

Lemma el34_slot2_waves {c ar} (har : 2 <= ar) km {rb goal} (hs : WaveSink c ar rb goal) :
  forall x y, MultiWaveRel (km + c) (encBlk 1 1 x) y ->
    cfgEL 3 4 x (encSlot2 km ar rb) -[ tm_mir ]->+ goal (repBlk 1 1 km y).
Proof.
  intros x y Hmw. unfold encSlot2. destruct (eq0_spec km) as [->|Hkm].
  - rewrite repBlk_0.
    pose proof (odom_ret_0 (ar - 2) x rb) as HR.
    replace (ar - 2 + 2) with ar in HR by lia.
    replace (ar - 2 + 4) with (ar + 2) in HR by lia.
    eapply ptrans; [exact HR | apply hs, Hmw].
  - destruct (multiWave_split km c _ _ Hmw) as [mid [H1 H2]].
    set (k := km - 1). assert (Hk : km = k + 1) by (unfold k; lia).
    eapply ptrans; [| apply hs, (mw_lift_11 km H2)].
    destruct (eq0_spec k) as [Hk0|Hk'].
    + rewrite Hk0, repBlk_0.
      eapply ptrans; [apply (el34_exit_00 1 ar)|].
      pose proof (runWaves_20_tail 0 0 ar har _ _ rb ltac:(apply (multiWave_cast (u1 := km)); [lia | exact H1])) as Hrun.
      cbn [eq0 N.eqb] in Hrun. rewrite !repBlk_0 in Hrun.
      eapply ps_trans; [exact Hrun|]. replace km with (0 + 0 + 1) by lia. apply evstep_refl.
    + replace k with ((k - 1) + 1) by lia. rewrite repBlk_add1.
      eapply ptrans; [apply (el34_exit_00 1 0)|].
      pose proof (runWaves_20_tail 0 k ar har _ _ rb ltac:(apply (multiWave_cast (u1 := km)); [lia | exact H1])) as Hrun.
      destruct (eq0_spec k); [lia|]. rewrite repBlk_0 in Hrun.
      eapply ps_trans; [exact Hrun|]. replace (0 + k + 1) with km by lia. apply evstep_refl.
Qed.

Lemma waveSink_rad2_from0 {c ar} (har : 2 <= ar) m c' r {rb goal}
    (hs : WaveSink c ar rb goal) (hr : r <= 1) (hsum : 2 * c' + r = m + c) :
  WaveSink c' 5 (encSlot2 m ar rb) (fun y => goal (repBlk 1 1 m (encDig2 r y))).
Proof.
  intros x y Hmw.
  pose proof (mw_cycle2 0 Hmw) as Hcyc. rewrite !repBlk_0 in Hcyc.
  assert (Hsuf : MultiWaveRel r (encDig2 0 y) (encDig2 r y)).
  { assert (r = 0 \/ r = 1) as [->| ->] by lia; [apply MW_zero | apply mw_dig2_01]. }
  apply (el37_slot2_waves har m hs).
  apply (multiWave_cast (u1 := 2 * c' + r)); [exact hsum | eapply multiWave_trans; [exact Hcyc | exact Hsuf]].
Qed.

Lemma waveSink_rad4_from0 {c ar} (har : 2 <= ar) km c' r {rb goal}
    (hs : WaveSink c ar rb goal) (hr : r <= 3) (hsum : 4 * c' + r = km + c) :
  WaveSink c' 8 (encBlk 0 2 (encBlk 0 2 (encSlot2 km ar rb)))
    (fun y => goal (repBlk 1 1 (km + 2) (encDig4 r y))).
Proof.
  intros x y Hmw.
  pose proof (mw_cycle4 0 Hmw) as Hcyc. rewrite !repBlk_0 in Hcyc.
  pose proof (mw_rad4_suffix r y hr) as Hsuf.
  assert (Hmw4 : MultiWaveRel (km + c) (encBlk 7 1 x) (encDig4 r y))
    by (apply (multiWave_cast (u1 := 4 * c' + r)); [exact hsum | eapply multiWave_trans; [exact Hcyc | exact Hsuf]]).
  eapply ptrans; [apply (odom_ret_2 0)|].
  eapply ptrans; [apply (odom_ret_0 0)|].
  pose proof (el34_slot2_waves har km hs _ _ (mw_lift_11 2 Hmw4)) as Hel.
  rewrite repBlk_2 in Hel.
  eapply ps_trans; [exact Hel|].
  rewrite <- repBlk_2, <- repBlk_add. apply evstep_refl.
Qed.

(* A frozen stack is used only through these two cuts. Its tape behind
   the return head may be arbitrarily long, and its left input is an
   arbitrary stream. Neither has to be copied by a cycle checker. *)
Record Port := P { fee:N; guard:N; rside:side; lside:side->side; opaqueTail:side }.
Definition entryOK p := forall l,
  cfgAL 0 (lside p l) (encBlk 0 2 (const S0)) -[tm_mir]->+
  cfgAL 2 l (encBlk 0 0 (encBlk 2 (guard p) (rside p))).
Definition portOK p := 2<=guard p /\ entryOK p /\
  WaveSink (fee p) (guard p) (rside p)
    (fun y=>cfgAL 0 (lside p y) (encBlk 0 2 (const S0))).

Definition initPort (big:bool) := let c:=if big then 2 else 1 in
  P c 5 (encBlk 0 0 (repBlk 2 0 (2*c-1) (encBlk 2 2 (const S0))))
        (fun y=>encBlk 2 1 (repBlk 1 1 (2*c) (encBlk 4 1 y))) (const S0).
Lemma initPort_ok b : portOK (initPort b).
Proof.
  destruct b; unfold portOK, entryOK, initPort; cbn [fee guard rside lside];
    split; try lia; split; intros.
  - eapply ptrans; [apply rule_base_al0_21|].
    eapply sp_trans; [apply rule_M6_tail|].
    change (2*2) with (3+1). change (2*2-1) with 3.
    rewrite repBlk_add1. apply (rule_AL2_4a 1 0).
  - intros x y H. pose proof (mw_cycle2 0 H) as U; rewrite !repBlk_0 in U.
    change (2*2-1) with (2+1). rewrite repBlk_add1.
    eapply ptrans; [apply (el37_exit_00 1 0)|].
    pose proof (runWaves_20_tail 0 3 2 ltac:(lia) _ _ (const S0) U) as V.
    cbn [eq0 N.eqb] in V. rewrite !repBlk_0 in V. eapply ptrans; [exact V|apply rule_el34_nil].
  - eapply ptrans; [apply rule_base_al0_21|].
    eapply sp_trans; [apply rule_M6_tail|].
    change (2*1) with 2. change (2*1-1) with 1. rewrite repBlk_2.
    apply (rule_AL2_4a 1 0).
  - intros x y H. pose proof (mw_cycle2 0 H) as U; rewrite !repBlk_0 in U.
    change (2*1-1) with 1. rewrite repBlk_1.
    eapply ptrans; [apply (el37_exit_00 1 0)|].
    pose proof (runWaves_20_tail 0 1 2 ltac:(lia) _ _ (const S0) U) as V.
    cbn [eq0 N.eqb] in V. rewrite !repBlk_0 in V. eapply ptrans; [exact V|apply rule_el34_nil].
Qed.

Definition extend2 m c p := P c 5 (encSlot2 m (guard p) (rside p))
  (fun l=>lside p (repBlk 1 1 m (encBlk 4 1 l))) (opaqueTail p).
Definition extend4 k c p := P c 8 (encBlk 0 2 (encBlk 0 2 (encSlot2 k (guard p) (rside p))))
  (fun l=>lside p (repBlk 1 1 (k+2) (encBlk 7 1 l))) (opaqueTail p).
Lemma extend2_ok m c p : portOK p -> 2*c=m+fee p -> portOK (extend2 m c p).
Proof.
  intros [G [E S]] H; unfold portOK,entryOK,extend2; cbn [fee guard rside lside].
  split; [lia|split].
  - intro l. eapply ptrans; [apply E|]. unfold encSlot2; destruct (eq0_spec m) as [->|M].
    + rewrite repBlk_0. apply (rule_AL2_4a 1).
    + eapply sp_trans; [apply rule_M6_tail|].
      replace m with ((m-1)+1) at 1 by lia. rewrite repBlk_add1. apply (rule_AL2_4a 1 0).
  - apply (waveSink_rad2_from0 G m c 0 S); lia.
Qed.
Lemma extend4_ok k c p : portOK p -> 4*c=k+fee p -> portOK (extend4 k c p).
Proof.
  intros [G [E S]] H; unfold portOK,entryOK,extend4; cbn [fee guard rside lside].
  split; [lia|split].
  - intro l. eapply ptrans; [apply E|]. eapply sp_trans; [apply rule_M6_tail|].
    replace (k+2) with (2+k) by lia; rewrite repBlk_add,repBlk_2.
    unfold encSlot2; destruct (eq0_spec k) as [->|K].
    + rewrite repBlk_0. apply (rule_AL2_7a 1).
    + replace k with ((k-1)+1) at 1 by lia. rewrite repBlk_add1. apply (rule_AL2_7a 1 0).
  - apply (waveSink_rad4_from0 G k c 0 S); lia.
Qed.
End Physical.

Module Tape.
Import Physical.

(* Open c a is deliberately opaque. It need not describe a finite or
   materializable F-stack, only a healthy port with that fee and guard. *)
Inductive F := Base (big:bool) | Open (c a:N) | D2 (m c:N) (f:F) | D4 (k c:N) (f:F).
Definition fcost f := match f with Base b=>if b then 2 else 1
  | Open c _ | D2 _ c _ | D4 _ c _ => c end.
Definition far f := match f with Base _ | D2 _ _ _ => 5 | Open _ a => a | D4 _ _ _ => 8 end.
Fixpoint port p f := match f with Base b => initPort b | Open _ _ => p
  | D2 m c g => extend2 m c (port p g) | D4 k c g => extend4 k c (port p g) end.
Fixpoint good p f : Prop := match f with Base _ => True
  | Open c a => portOK p /\ fee p=c /\ guard p=a
  | D2 m c g => good p g /\ 2*c=m+fcost g
  | D4 k c g => good p g /\ 4*c=k+fcost g end.
Lemma good_spec p f : good p f -> portOK (port p f) /\ fee (port p f)=fcost f /\ guard (port p f)=far f.
Proof.
  induction f; cbn [good port fcost far]; intros H.
  - split; [apply initPort_ok|destruct big; split; reflexivity].
  - exact H.
  - destruct H as [G K]; destruct (IHf G) as [OK [C A]].
    split; [apply extend2_ok; congruence|split; reflexivity].
  - destruct H as [G K]; destruct (IHf G) as [OK [C A]].
    split; [apply extend4_ok; congruence|split; reflexivity].
Qed.

(* A wall stores k+1+v*t copies, where t is never read by the
   executable. If a view would need to ask t=0, it must refuse. *)
Definition Atom := (N*N)%type.
Definition wl : list Atom := [(1,1);(1,1);(4,1);(1,1);(1,4)].
Definition wr : list Atom := [(2,3);(2,0);(2,0);(2,5);(0,0)].
Definition atoms (w:list Atom) (s:side) :=
  fold_right (fun za tail=>encBlk (fst za) (snd za) tail) s w.
Definition word (b:bool) := if b then wl else wr.
Definition wall (b:bool) (k:N) s := N.iter k (atoms (word b)) s.
Lemma wall_add b i j s : wall b (i+j) s = wall b i (wall b j s).
Proof. apply N.iter_add. Qed.
Lemma wall_one b i s : wall b (N.succ i) s=atoms (word b) (wall b i s).
Proof. apply N.iter_succ. Qed.

Inductive Stack := Nil | Frz (f:F) | Br (z a k:N) (s:Stack)
  | W (b:bool) (k v:N) (s:Stack) | Hole.
Fixpoint sideOf t p s := match s with
  | Nil => const S0 | Frz f => rside (port p f)
  | Br z a k s => repBlk z a (N.succ k) (sideOf t p s)
  | W b k v s => wall b (N.succ k+v*t) (sideOf t p s) | Hole=>opaqueTail p end.
Definition br z a k s := match s with
  | Br x y j tl => if (z=?x) && (a=?y) then Br z a (N.succ(k+j)) tl else Br z a k s
  | _ => Br z a k s end.
Definition wput b k v s := match s with
  | W d i j tl => if Bool.eqb b d then W b (N.succ(k+i)) (v+j) tl else W b k v s
  | _ => W b k v s end.
Lemma br_ok t p z a k s : sideOf t p (br z a k s)=repBlk z a (N.succ k) (sideOf t p s).
Proof. destruct s; cbn [br]; try reflexivity.
  destruct (N.eqb_spec z z0), (N.eqb_spec a a0); subst; cbn; try reflexivity.
  rewrite <-repBlk_add; f_equal; lia. Qed.
Lemma wput_ok t p b k v s : sideOf t p (wput b k v s)=wall b (N.succ k+v*t) (sideOf t p s).
Proof. destruct s; cbn [wput]; try reflexivity.
  destruct b, b0; cbn [Bool.eqb sideOf]; try reflexivity;
    rewrite <-wall_add; f_equal; nia. Qed.
Definition put z a s := br z a 0 s.
Definition pack (w:list Atom) s := fold_right (fun za tl => put (fst za) (snd za) tl) s w.
Lemma pack_ok t p w s : sideOf t p (pack w s)=atoms w (sideOf t p s).
Proof. induction w as [|[z a] ws IH]; [reflexivity|].
  change (sideOf t p (br z a 0 (pack ws s))=encBlk z a (atoms ws (sideOf t p s))).
  rewrite br_ok,IH. reflexivity. Qed.
Definition tailBr z a k s := if k=?0 then s else Br z a (k-1) s.
Lemma headBr t p z a k s :
  sideOf t p (Br z a k s) = encBlk z a (sideOf t p (tailBr z a k s)).
Proof. unfold tailBr; destruct (N.eqb_spec k 0) as [->|E]; [reflexivity|].
  cbn [sideOf]. rewrite repBlk_succ. replace (N.succ(k-1)) with k by lia. reflexivity. Qed.
Fixpoint strip (w:list Atom) (s:Stack) : option Stack := match w with []=>Some s
  | (z,a)::tl => match s with Br x y k rest =>
      if (z=?x) && (a=?y) then strip tl (tailBr x y k rest) else None
      | _ =>None end end.
Lemma strip_ok t p w s e : strip w s=Some e -> sideOf t p s=atoms w (sideOf t p e).
Proof. revert s; induction w as [|[z a] tl IH]; intros s H; [injection H as <-; reflexivity|].
  destruct s; cbn [strip] in H; try discriminate.
  destruct (N.eqb_spec z z0), (N.eqb_spec a a0); subst; cbn in H; try discriminate.
  rewrite headBr,(IH _ H). reflexivity. Qed.

(* Only fold blocks just written on the exposed end. The incoming run may
   be longer than the initial run of the word; keep its excess at the top. *)
Definition foldParts (b:bool) az aa n tail (s:Stack) : Stack :=
  match s with Br z a k rest =>
    if (z=?az) && (a=?aa) && (n<=?N.succ k) then
      match strip tail rest with Some e =>
        let h:=wput b 0 0 e in if N.succ k=?n then h else Br z a (k-n) h
      | None=>s end else s
  | _=>s end.
Definition foldW b := if b:bool then foldParts true 1 1 2 [(4,1);(1,1);(1,4)]
  else foldParts false 2 3 1 [(2,0);(2,0);(2,5);(0,0)].
Definition emit b z a k s := foldW b (br z a k s).
Lemma foldW_ok t p b s : sideOf t p (foldW b s)=sideOf t p s.
Proof.
  assert (H:forall d az aa n ws,
    (forall u, wall d 1 u=repBlk az aa n (atoms ws u)) ->
    sideOf t p (foldParts d az aa n ws s)=sideOf t p s).
  { intros d az aa n ws E. destruct s as [|f|z a k r| |]; try reflexivity.
    unfold foldParts. destruct (_ && _) eqn:G; [|reflexivity].
    rewrite !Bool.andb_true_iff in G. destruct G as [[Hz Ha] Hn].
    apply N.eqb_eq in Hz,Ha; apply N.leb_le in Hn; subst z a.
    destruct (strip ws r) as [tail|] eqn:S; [|reflexivity].
    pose proof (strip_ok t p _ _ _ S) as U.
    destruct (N.eqb_spec (N.succ k) n) as [K|K]; cbn [sideOf]; rewrite wput_ok,U;
      change (N.succ 0+0*t) with 1; rewrite E.
    - now rewrite K.
    - rewrite <-repBlk_add. f_equal; lia. }
  destruct b; apply H; reflexivity.
Qed.
Lemma emit_ok t p b z a k s :
  sideOf t p (emit b z a k s)=repBlk z a (N.succ k) (sideOf t p s).
Proof. unfold emit. rewrite foldW_ok,br_ok. reflexivity. Qed.

(* Explicit frozen frames open at most one layer. There is no branch
   which allows the kernel to inspect the contents of an unknown port. *)
Definition slot m a f :=
  if m=?0 then Br 0 a 0 (Frz f) else
  let tail:=Br 2 a 0 (Frz f) in
  Br 0 0 0 (if m=?1 then tail else Br 2 0 (m-2) tail).
Definition reveal f := match f with
  | Base false => Some (pack [(0,0);(2,0);(2,2)] Nil)
  | Base true => Some (Br 0 0 0 (Br 2 0 2 (Br 2 2 0 Nil)))
  | Open _ _ => None
  | D2 m _ g => Some (slot m (far g) g)
  | D4 k _ g => Some (Br 0 2 1 (slot k (far g) g)) end.
Lemma slot_ok t p m g : good p g -> sideOf t p (slot m (far g) g)=
  encSlot2 m (guard (port p g)) (rside (port p g)).
Proof.
  intro G; destruct (good_spec _ _ G) as [_ [_ ->]]. unfold slot,encSlot2,eq0.
  destruct (N.eqb_spec m 0) as [->|G0]; [reflexivity|].
  destruct (N.eqb_spec m 1) as [->|G1]; [reflexivity|].
  cbn [sideOf repBlk_1]. replace (N.succ(m-2)) with (m-1) by lia. reflexivity.
Qed.
Lemma reveal_ok t p f s : good p f -> reveal f=Some s -> sideOf t p (Frz f)=sideOf t p s.
Proof.
  destruct f as [b| |m c g|k c g]; cbn [reveal good]; try discriminate.
  - destruct b; intros _ [= <-]; reflexivity.
  - intros [G _] [= <-]. rewrite slot_ok by assumption. reflexivity.
  - intros [G _] [= <-]. cbn [sideOf]. rewrite slot_ok by assumption. reflexivity.
Qed.
Inductive View := Blank | Head (z a:N) (s:Stack).
Definition top (s:Stack) : option View := match s with
  | Nil=>Some Blank | Br z a k r=>Some (Head z a (tailBr z a k r)) | _=>None end.
Definition openWall b k v r := if k=?0 then
  if v=?0 then Some (pack (word b) r) else None
  else Some (pack (word b) (W b (k-1) v r)).
Definition pop s := match s with
  | Frz f=> match reveal f with Some e=>top e | None=>None end
  | W b k v r=>match openWall b k v r with Some e=>top e | None=>None end
  | _=>top s end.
Definition viewSide t p h := match h with Blank=>const S0
  | Head z a s=>encBlk z a (sideOf t p s) end.
Fixpoint ok p s := match s with Frz f => good p f | Br _ _ _ r | W _ _ _ r=>ok p r | _=>True end.
Lemma top_ok t p s h : top s=Some h -> sideOf t p s=viewSide t p h.
Proof. destruct s;cbn [top];try discriminate;intros [= <-];[reflexivity|apply headBr]. Qed.
Lemma openWall_ok t p b k v r e : openWall b k v r=Some e ->
  sideOf t p (W b k v r)=sideOf t p e.
Proof. unfold openWall. destruct (N.eqb_spec k 0) as [->|G].
  - destruct (N.eqb_spec v 0) as [->|?]; [intros [= <-];rewrite pack_ok; reflexivity|discriminate].
  - intros [= <-]; rewrite pack_ok. cbn [sideOf].
    replace (N.succ k + v*t) with (N.succ (N.succ(k-1)+v*t)) by lia.
    apply wall_one. Qed.
Lemma pop_ok t p s h : ok p s -> pop s=Some h -> sideOf t p s=viewSide t p h.
Proof. destruct s as [|f|z a k r|b k v r |]; cbn [pop].
  - intros _ H; exact (top_ok t p _ _ H).
  - intro G. destruct (reveal f) eqn:E; [|discriminate].
    intros H; eapply eq_trans; [apply reveal_ok; eassumption |apply top_ok;exact H].
  - intros _ H; exact (top_ok t p _ _ H).
  - intro G. destruct (openWall b k v r) eqn:E; [|discriminate].
    intros H; eapply eq_trans; [apply openWall_ok; eassumption|apply top_ok;exact H].
  - discriminate 2.
Qed.
End Tape.

Module Bits.
Import Physical Tape.

Lemma br_pres p z a k s : ok p (br z a k s) <-> ok p s.
Proof. destruct s; cbn [br]; try tauto. destruct (_ && _); reflexivity. Qed.
Lemma wput_pres p b k v s : ok p (wput b k v s) <-> ok p s.
Proof. destruct s; cbn [wput]; try tauto. destruct (Bool.eqb b b0); reflexivity. Qed.
Lemma tail_pres p z a k s : ok p (tailBr z a k s) <-> ok p s.
Proof. unfold tailBr. destruct (k=?0); reflexivity. Qed.
Lemma strip_pres p w s e : strip w s=Some e -> (ok p e <-> ok p s).
Proof.
  revert s; induction w as [|[z a] w IH]; intros s; [now intros [= <-]|].
  destruct s; cbn [strip]; try discriminate. destruct (_ && _); [|discriminate].
  intro E; rewrite (IH _ E),tail_pres. reflexivity.
Qed.
Lemma fold_pres p b s : ok p (foldW b s) <-> ok p s.
Proof.
  assert (G:forall d z a n w, ok p (foldParts d z a n w s)<->ok p s).
  { intros d az aa n w. destruct s as [|f|z a k r| |]; try reflexivity.
    unfold foldParts. destruct (_&&_); [|reflexivity].
    destruct (strip w r) eqn:E; [|reflexivity].
    destruct (N.succ k=?n); cbn [ok]; rewrite wput_pres; now apply (strip_pres _ _ _ _ E). }
  destruct b; apply G.
Qed.
Lemma emit_pres p b z a k s : ok p (emit b z a k s) <-> ok p s.
Proof. unfold emit. rewrite fold_pres,br_pres; reflexivity. Qed.
Lemma pack_pres p w s : ok p (pack w s)<->ok p s.
Proof. induction w as [|[z a] w IH]; [reflexivity|]; change (ok p (br z a 0 (pack w s))<->ok p s).
  now rewrite br_pres. Qed.
Lemma pop_pres p s z a r : ok p s -> pop s=Some (Head z a r) -> ok p r.
Proof.
  assert (P:forall u, top u=Some (Head z a r) -> ok p u -> ok p r).
  { destruct u as [|f|x y k tl| |]; cbn [top]; try discriminate. intros [= <- <- <-].
    exact (proj2 (tail_pres p x y k tl)). }
  destruct s as [|f|x y k tl|b k v tl |]; cbn [pop]; intro G; try discriminate.
  - destruct f as [big| |m c f|m c f]; cbn [reveal]; [|discriminate| |].
    + destruct big; intro E; apply (P _ E); cbv; tauto.
    + intro E; apply (P _ E). destruct G as [G _].
      unfold slot; destruct (m=?0), (m=?1); exact G.
    + intro E; apply (P _ E). destruct G as [G _].
      cbn [ok]; unfold slot; destruct (m=?0), (m=?1); exact G.
  - intro E; exact (P _ E G).
  - unfold openWall. destruct (k=?0), (v=?0); cbn; try discriminate; intro E;
      apply (P _ E); apply pack_pres; exact G.
Qed.

(* For a raw step, only the leading run of ones is separate; zero runs
   elsewhere continue to have their ordinary (z,a) tokenization. *)
Definition Cap := (N*Stack)%type.
Definition capSide t p (u:Cap) := repWord [S1] (fst u) (sideOf t p (snd u)).
Definition capOK p (u:Cap) := ok p (snd u).
Local Notation "'let?' x ':=' a 'in' b" := (match a with Some x=>b | None=>None end)
  (at level 200, x pattern, a at level 100, b at level 200, right associativity).
Definition getbit b (u:Cap) : option (Sym*Cap) :=
  let '(h,s):=u in if h=?0 then let? w:=pop s in
    match w with Blank=>Some (S0,(0,Nil)) | Head z a r=>
      Some (S0,if z=?0 then (N.succ a,r) else (0,emit b (z-1) a 0 r)) end
  else Some (S1,(h-1,s)).
Definition putbit b ch (u:Cap) : option Cap :=
  let '(h,s):=u in match ch with S1=>Some (N.succ h,s)
  | S0=>if h=?0 then let? w:=pop s in match w with
     Blank=>Some (0,Nil) | Head z a r=>Some (0,emit b (N.succ z) a 0 r) end
    else Some (0,emit b 0 (h-1) 0 s) end.
Lemma split1 n s : repWord [S1] (N.succ n) s=S1 >> repWord [S1] n s.
Proof. apply repWord_succ. Qed.
Lemma blockS z a s : encBlk (N.succ z) a s=S0 >> encBlk z a s.
Proof. unfold encBlk. rewrite N.add_succ_l,repWord_succ. reflexivity. Qed.
Lemma zcons : S0 >> const S0 = const S0.
Proof. symmetry;apply const_unfold. Qed.
Lemma getbit_ok t p b u ch v : capOK p u -> getbit b u=Some(ch,v) ->
  capOK p v /\ capSide t p u=ch >> capSide t p v.
Proof.
  destruct u as [h s]. unfold getbit,capOK,capSide; cbn [fst snd]. intro G.
  destruct (N.eqb_spec h 0) as [->|H].
  - destruct (pop s) as [[|z a r]|] eqn:E; try discriminate.
    + intros [= <- <-]; simpl fst; simpl snd. split; [exact I|].
      pose proof (pop_ok t p _ _ G E) as U; change (sideOf t p s=S0 >> const S0); rewrite U; symmetry;apply zcons.
    + pose proof (pop_ok t p _ _ G E) as U; pose proof (pop_pres p _ _ _ _ G E) as G'.
      destruct (N.eqb_spec z 0) as [->|Z0]; intros [= <- <-]; cbn [fst snd]; split.
      * exact G'.
      * change (sideOf t p s=S0 >> repWord [S1] (N.succ a) (sideOf t p r)). rewrite U.
        cbn [viewSide]; unfold encBlk. replace (a+1) with (N.succ a) by lia. reflexivity.
      * now apply emit_pres.
      * change (sideOf t p s=S0 >> sideOf t p (emit b (z-1) a 0 r)).
        rewrite U,emit_ok,repBlk_1. cbn [viewSide]. replace z with (N.succ(z-1)) at 1 by lia. apply blockS.
  - intros [= <- <-]; cbn [fst snd]; split; [exact G|].
    replace h with (N.succ(h-1)) at 1 by lia. apply split1.
Qed.
Lemma putbit_ok t p b u ch v : capOK p u -> putbit b ch u=Some v ->
  capOK p v /\ capSide t p v=ch >> capSide t p u.
Proof.
  destruct u as [h s];unfold putbit,capOK,capSide;cbn [fst snd]; intro G.
  destruct ch; [|intros [= <-]; split; [exact G|apply split1]].
  destruct (N.eqb_spec h 0) as [->|H].
  - destruct (pop s) as [[|z a r]|] eqn:E; try discriminate; intros [= <-]; cbn [fst snd].
    + split; [exact I|]; change (const S0=S0 >> sideOf t p s).
      rewrite (pop_ok t p _ _ G E). symmetry;apply zcons.
    + split; [apply emit_pres; eapply pop_pres;eassumption|].
      change (sideOf t p (emit b (N.succ z) a 0 r)=S0 >> sideOf t p s).
      rewrite emit_ok,repBlk_1,(pop_ok t p _ _ G E). apply blockS.
  - intros [= <-]; cbn [fst snd];split; [now apply emit_pres|].
    change (sideOf t p (emit b 0 (h-1) 0 s)=S0 >> repWord [S1] h (sideOf t p s)).
    rewrite emit_ok,repBlk_1. unfold encBlk. replace (h-1+1) with h by lia. reflexivity.
Qed.

Inductive Cursor := HeadAt (q:Q) (d:dir) (l r:Cap).
Definition denote t p s := match s with HeadAt q d l r =>
  match d with L=>capSide t p l <{{q}} capSide t p r
  | R=>capSide t p l {{q}}> capSide t p r end end.
Definition cursorOK p s := match s with HeadAt _ _ l r=> capOK p l /\ capOK p r end.
Definition write q x l r := let? (y,d,j):=tm_mir (q,x) in
  match d with L=>let? z:=putbit false y r in Some (HeadAt j L l z)
  | R=>let? z:=putbit true y l in Some (HeadAt j R z r) end.
Definition tick s := match s with HeadAt q L l r=>
  let? (x,z):=getbit true l in write q x z r
  | HeadAt q R l r=>let? (x,z):=getbit false r in write q x l z end.
Lemma write_ok t p q ch l r u : capOK p l -> capOK p r -> write q ch l r=Some u ->
  cursorOK p u /\ (q;; capSide t p l {{ch}} capSide t p r) -[tm_mir]-> denote t p u.
Proof.
  intros HL HR. unfold write. destruct (tm_mir (q,ch)) as [[[y [|]] j]|] eqn:E; try discriminate.
  - destruct (putbit false y r) eqn:V; [|discriminate]; intros [= <-].
    destruct (putbit_ok t p _ _ _ _ HR V) as [Hv Eq].
    split; [now split|cbn [denote]; rewrite Eq; now apply step_left].
  - destruct (putbit true y l) eqn:V; [|discriminate]; intros [= <-].
    destruct (putbit_ok t p _ _ _ _ HL V) as [Hv Eq].
    split; [now split|cbn [denote]; rewrite Eq; now apply step_right].
Qed.
Lemma tick_ok t p s u : cursorOK p s -> tick s=Some u ->
  cursorOK p u /\ denote t p s -[tm_mir]-> denote t p u.
Proof.
  destruct s as [q [|] l r]; intros [HL HR]; cbn [tick denote].
  - destruct (getbit true l) as [[ch z]|] eqn:E; [|discriminate].
    destruct (getbit_ok t p _ _ _ _ HL E) as [Hz Eq]; rewrite Eq; apply write_ok; assumption.
  - destruct (getbit false r) as [[ch z]|] eqn:E; [|discriminate].
    destruct (getbit_ok t p _ _ _ _ HR E) as [Hz Eq]; rewrite Eq; apply write_ok; assumption.
Qed.
End Bits.

Module Digits.
Import Physical Tape Bits.
Local Notation "'let?' x ':=' a 'in' b" := (match a with Some x=>b | None=>None end)
  (at level 200, x pattern, a at level 100, b at level 200, right associativity).

Ltac es_v3_TL ::= constr:(3000%nat).
Ltac local_pulse a l r := local_wds; es' (N.to_nat a) & l r.
Lemma before8 (a:N) l r :
  cfgAL 4 (encBlk 1 10 l) (encBlk 0 (a+2) r) -[tm_mir]->+
  cfgAL 4 l (encBlk 0 11 (encBlk 0 (a+2) r)).
Proof. local_pulse a l r. Qed.
Lemma after8 (a:N) l r :
  cfgEL 3 13 l (encBlk 0 (a+2) r) -[tm_mir]->+cfgEL 3 (a+4) (encBlk 10 1 l) r.
Proof. local_pulse a l r. Qed.

Fixpoint consume w s : option Stack := match w with []=>Some s
  | (z,a)::w=>match pop s with Some (Head x y r)=>
      if (z=?x) && (a=?y) then consume w r else None | _=>None end end.
Lemma consume_spec t p w s r : ok p s -> consume w s=Some r ->
  ok p r /\ sideOf t p s=atoms w (sideOf t p r).
Proof. revert s; induction w as [|[z a] w IH]; intros s G; [intros [= <-];now split|].
  cbn [consume]. destruct (pop s) as [[|x y tl]|] eqn:E; try discriminate.
  destruct (N.eqb_spec z x), (N.eqb_spec a y); subst; cbn; try discriminate.
  intro K; destruct (IH _ (pop_pres p _ _ _ _ G E) K) as [H U]. split; [exact H|].
  rewrite (pop_ok t p _ _ G E); cbn [viewSide]; rewrite U; reflexivity.
Qed.
(* Gaps are skipped in one operation. At the start of a wall only its
   first copy is opened; no recursive scan of a repeated word. *)
Definition gap0 s := match s with Br z a k tl =>
    if (z=?1) && (a=?1) then (N.succ k,tl) else (0,s)
  | _=>(0,s) end.
Fixpoint gap s := match s with W true k v tl =>
  match openWall true k v tl with Some e=>gap0 e | None=>(0,s) end
  | Br z a k tl=>if (z=?1) && (a=?1) then
    let '(m,r):=gap tl in (N.succ k+m,r) else (0,s)
  | _=>(0,s) end.
Definition prefix m s := if m=?0 then s else emit true 1 1 (m-1) s.
Lemma prefix_spec t p m s : ok p s ->
  ok p (prefix m s) /\ sideOf t p (prefix m s)=repBlk 1 1 m (sideOf t p s).
Proof. unfold prefix; destruct (N.eqb_spec m 0) as [->|M]; intro G; split; try assumption; try reflexivity.
  - now apply emit_pres.
  - rewrite emit_ok. f_equal; lia.
Qed.
Lemma gap_spec t p s : ok p s -> let '(m,e):=gap s in
  ok p e /\ sideOf t p s=repBlk 1 1 m (sideOf t p e).
Proof.
  assert (H:forall s1, ok p s1 -> let '(m,e):=gap0 s1 in ok p e /\ sideOf t p s1=repBlk 1 1 m (sideOf t p e)).
  { intros u K; destruct u as [|f|z a k r|b k v r |].
    - split; [exact K|reflexivity].
    - split; [exact K|reflexivity].
    - cbn [gap0]. destruct (N.eqb_spec z 1), (N.eqb_spec a 1); subst; cbn;
        (split; [exact K|reflexivity]).
    - split; [exact K|reflexivity].
    - split; [exact K|reflexivity]. }
  induction s as [|f|z a k r IH|[|] k v tl IH |]; cbn [gap]; intro G.
  1,2,5,6: split; [exact G|reflexivity].
  - destruct (N.eqb_spec z 1), (N.eqb_spec a 1); subst; cbn [andb];
      try solve [split; [exact G|reflexivity]].
    specialize (IH G); destruct (gap r) as [m u]; destruct IH as [U E].
    split; [exact U|cbn [sideOf]; rewrite repBlk_add,E; reflexivity].
  - destruct (openWall true k v tl) eqn:E; [|now split].
  rewrite (openWall_ok t p _ _ _ _ _ E). apply H.
  change (ok p tl) in G. unfold openWall in E; destruct (k=?0), (v=?0); try discriminate;
    injection E as <-; first [exact (proj2 (pack_pres p wl tl) G)
       |exact (proj2 (pack_pres p wl (W true (k-1) v tl)) G)].
Qed.
(* The digit width is not bounded by 3: physically 00, a little-endian
   string of tripled bits, then 11. An empty digit is the 0011 gap.
   A run of low ones is cleared before either setting the first zero or
   passing the carry through the end marker to the following digit. *)
Definition run s n := repWord [s] n.
Definition core n x r := cfgAL 2 x (S0 >> run S1 (n+3) r).
Ltac words := unfold core,run; local_wds.
Lemma begin_wave l r : cfgAL 4 ([S0;S0] *> l) (S0 >> r) -[tm_mir]->+
    core 0 l (S0 >> r).
Proof. words. es' & l r. Qed.
Lemma pass_one n l r : core n ([S1;S1;S1] *> l) r -[tm_mir]->+ core (n+3) l r.
Proof. words. es' (N.to_nat n) & l r. Qed.
Lemma finish_zero n a l r : core n ([S0;S0;S0] *> l) (encBlk 0 (a+2) r) -[tm_mir]->+
  cfgEL 3 (a+4) ([S0;S0] *> run S0 n ([S1;S1;S1] *> l)) r.
Proof. words. es' (N.to_nat n) (N.to_nat a) & l r. Qed.
Lemma finish_end n a l r : cfgEL 3 (n+4) l (encBlk 0 (a+2) r) -[tm_mir]->+
  cfgEL 3 (a+4) ([S0;S0] *> run S0 n ([S1;S1] *> l)) r.
Proof. unfold run; local_wds. es' (N.to_nat n) (N.to_nat a) & l r. Qed.

Lemma run_add b n m l : run b (n+m) l=run b n (run b m l).
Proof. apply N.iter_add. Qed.
Lemma pass_ones k : forall n l r, core n (run S1 (3*k) l) r -[tm_mir]->* core (n+3*k) l r.
Proof.
  induction k using N.peano_ind; intros n l r.
  - rewrite N.add_0_r; apply evstep_refl.
  - replace (3*N.succ k) with (3+3*k) by lia. rewrite run_add.
    eapply ss_trans; [apply p_to_s,pass_one|]. replace (n+(3+3*k)) with (n+3+3*k) by lia.
    apply IHk.
Qed.
Definition front b n l := [S0;S0] *> run b n l.
Lemma waves_zero k l : WaveRel (front S1 (3*k) ([S0;S0;S0] *> l))
                               (front S0 (3*k) ([S1;S1;S1] *> l)).
Proof.
  intros a r. eapply ptrans; [apply begin_wave|].
  eapply sp_trans;[apply pass_ones|]. rewrite N.add_0_l. apply finish_zero.
Qed.
Lemma waves_end k l u : WaveRel l u ->
  WaveRel (front S1 (3*k) ([S1;S1] *> l)) (front S0 (3*k) ([S1;S1] *> u)).
Proof.
  intros H a r. eapply ptrans; [apply begin_wave|].
  eapply sp_trans; [apply pass_ones|]. rewrite N.add_0_l.
  unfold core,run.
  replace (3*k+3) with (3*k+2+1) by lia.
  eapply ptrans; [apply (H (3*k) (encBlk 0 (a+2) r))|]. apply finish_end.
Qed.

Definition flip0 lead rem a r := if rem=?0 then emit true (lead+1) (a+3) 0 r
  else emit true (lead+1) 2 0 (emit true (rem-1) a 0 r).
Definition tail0 rem a l := run S0 rem (run S1 (a+1) l).
Ltac runs :=
  unfold encBlk,front,tail0; fold (run S0) (run S1);
  repeat match goal with
  | |- context[[S0;S0] *> ?l] => change ([S0;S0] *> l) with (run S0 2 l)
  | |- context[[S1;S1] *> ?l] => change ([S1;S1] *> l) with (run S1 2 l)
  | |- context[[S0;S0;S0] *> ?l] => change ([S0;S0;S0] *> l) with (run S0 3 l)
  | |- context[[S1;S1;S1] *> ?l] => change ([S1;S1;S1] *> l) with (run S1 3 l)
  end; repeat rewrite <-run_add; unfold run; repeat first [reflexivity|lia|progress f_equal].
Lemma flip0_ok t p k rem a r : ok p r -> ok p (flip0 k rem a r) /\
  sideOf t p (flip0 k rem a r)=front S0 k ([S1;S1;S1] *> tail0 rem a (sideOf t p r)).
Proof.
  intro G;unfold flip0;destruct (N.eqb_spec rem 0) as [->|J];split;
    try solve [rewrite !emit_pres;assumption];rewrite !emit_ok; cbn [N.succ]; rewrite !repBlk_1.
  - unfold tail0;change (run S0 0 (run S1 (a+1) (sideOf t p r))) with (run S1 (a+1) (sideOf t p r));runs.
  - runs.
Qed.

Fixpoint carry fuel s {struct fuel} : option Stack := match fuel with
  |O=>None |S k=>let '(m,u):=gap s in
    let out:=match pop u with
    |Some (Head x a r)=>if 4<=?x then Some (flip0 0 (x-4) a r) else
      if x=?1 then let v:=N.succ a in let b:=v/3 in
      match v mod 3 with
      | 2=>match carry k r with Some y=>Some (emit true (3*b+1) 1 0 y)|_=>None end
      | 0=>match pop r with Some(Head w c tl)=>if 2<=?w then Some (flip0 (3*b) (w-2) c tl) else None|_=>None end
      | _=>None end else None | _=>None end in option_map (prefix m) out end.
Lemma carry_ok t p fuel s e : ok p s -> carry fuel s=Some e ->
  ok p e /\ WaveRel (sideOf t p s) (sideOf t p e).
Proof.
  revert s e;induction fuel as [|k IH];intros s e G;[discriminate|].
  cbn [carry];pose proof (gap_spec t p _ G) as Gap.
  destruct (gap s) as [m u];destruct Gap as [Gu U].
  destruct (pop u) as [[|x a r]|] eqn:P;try discriminate.
  pose proof (pop_pres p _ _ _ _ Gu P) as Gr; pose proof (pop_ok t p _ _ Gu P) as E.
  cbn [viewSide] in E;rewrite U,E.
  assert (wrap: forall out,ok p out -> WaveRel (encBlk x a (sideOf t p r)) (sideOf t p out) ->
    option_map (prefix m) (Some out)=Some e -> ok p e /\
    WaveRel (repBlk 1 1 m (encBlk x a (sideOf t p r))) (sideOf t p e)).
  { intros out W H [= <-];destruct (prefix_spec t p m out W) as [V ->];split;[exact V|now apply wave_11]. }
  destruct (N.leb_spec0 4 x) as [X|X].
  - destruct (flip0_ok t p 0 (x-4) a r Gr) as [W V];apply wrap;[exact W|rewrite V].
    eapply eq_ind_r with (P:=fun side=>WaveRel side _); [apply (waves_zero 0)|].
    change (encBlk x a (sideOf t p r)=[S0;S0] *> ([S0;S0;S0] *> tail0 (x-4) a (sideOf t p r)));runs.
  - destruct (N.eqb_spec x 1) as [->|];[|discriminate].
    remember (N.succ a / 3) as b; remember (N.succ a mod 3) as v.
    assert (D:N.succ a=3*b+v) by (subst;apply N.div_mod;discriminate).
    destruct v as [|[v|[v|v|]|]];try discriminate.
    + destruct (pop r) as [[|w c tl]|] eqn:T;try discriminate.
      destruct (N.leb_spec0 2 w) as [W|];[|discriminate].
      pose proof (pop_ok t p _ _ Gr T) as Er; cbn [viewSide] in Er.
      destruct (flip0_ok t p (3*b) (w-2) c tl (pop_pres p _ _ _ _ Gr T)) as [Gt Et].
      apply wrap;[exact Gt|rewrite Er,Et].
      eapply eq_ind_r with (P:=fun side=>WaveRel side _);[apply waves_zero|runs].
    + destruct (carry k r) as [y|] eqn:J;[|discriminate].
      destruct (IH _ _ Gr J) as [Gy Hy]. apply wrap;[now apply emit_pres|].
      rewrite emit_ok;change (WaveRel (encBlk 1 a (sideOf t p r)) (encBlk (3*b+1) 1 (sideOf t p y))).
      pose proof (waves_end b _ _ Hy) as H.
      replace (encBlk 1 a (sideOf t p r)) with (front S1 (3*b) ([S1;S1] *> sideOf t p r)) by runs.
      replace (encBlk (3*b+1) 1 (sideOf t p y)) with (front S0 (3*b) ([S1;S1] *> sideOf t p y)) by runs.
      exact H.
Qed.
End Digits.

Module Walls.
Import Physical Tape Bits.
Definition leftCorner : list Atom := [(2,1);(1,1);(4,1);(1,1);(1,5)].
Definition rightCorner : list Atom := [(0,2);(0,0);(2,0);(2,0);(2,5);(0,0)].
Definition m4l : list Atom := [(0,1);(1,1);(1,4);(1,1);(1,1);(1,4);(1,1);(4,1)].
Definition m4l0 : list Atom := [(0,1);(1,1);(1,4);(1,1);(1,1);(1,4);(1,1);(4,2)].
Definition m4r : list Atom := [(0,2);(0,2);(0,2);(0,0);(2,5);(0,0)].
Definition m5r : list Atom := [(0,0);(2,0);(2,0);(2,5);(0,0)].
Definition wtail : list Atom := [(1,1);(1,1);(4,1);(1,1);(1,5)].
Ltac local_heads := cbn [leftCorner rightCorner m4l m4l0 m4r m5r wtail wl wr word atoms fold_right fst snd];
  unfold cfgAL,encBlk; repeat rewrite repeat_list.
Ltac es_v3_TL ::= constr:(6000%nat).
Lemma turn r :
  cfgAL 0 (atoms leftCorner (const S0)) (atoms rightCorner r) -[tm_mir]->+
  cfgAL 0 (atoms m4l0 (const S0)) (atoms m4r r).
Proof. local_heads. es' & r. Qed.
Lemma forth l r :
  cfgAL 0 (atoms m4l l) (atoms m4r (atoms wr r)) -[tm_mir]->+
  cfgAL 0 (atoms m4l (atoms wl l)) (atoms m4r r).
Proof. local_heads. es' & l r. Qed.
Lemma firstForth l r :
  cfgAL 0 (atoms m4l0 l) (atoms m4r (atoms wr r)) -[tm_mir]->+
  cfgAL 0 (atoms m4l (atoms wtail l)) (atoms m4r r).
Proof. local_heads. es' & l r. Qed.
Lemma back l r :
  cfgAL 5 (atoms wl l) (atoms m5r r) -[tm_mir]->+
  cfgAL 5 l (atoms m5r (atoms wr r)).
Proof. local_heads. es' & l r. Qed.
Lemma wall_comm b k s : wall b k (atoms (word b) s)=atoms (word b) (wall b k s).
Proof. change (wall b k (wall b 1 s)=wall b 1 (wall b k s)). rewrite <-!wall_add,N.add_comm. reflexivity. Qed.
Lemma forthN k : forall l r, cfgAL 0 (atoms m4l l) (atoms m4r (wall false k r)) -[tm_mir]->*
  cfgAL 0 (atoms m4l (wall true k l)) (atoms m4r r).
Proof. induction k using N.peano_ind;intros l r; [apply evstep_refl|]. rewrite !wall_one.
  eapply ss_trans; [apply p_to_s,forth|]. eapply ss_trans; [apply IHk|].
  rewrite wall_comm. apply evstep_refl. Qed.
Lemma backN k : forall l r, cfgAL 5 (wall true k l) (atoms m5r r) -[tm_mir]->*
  cfgAL 5 l (atoms m5r (wall false k r)).
Proof. induction k using N.peano_ind;intros l r; [apply evstep_refl|]. rewrite !wall_one.
  eapply ss_trans; [apply p_to_s,back|]. eapply ss_trans; [apply IHk|].
  rewrite wall_comm. apply evstep_refl. Qed.
End Walls.

Module Trips.
Import Physical Tape Bits Digits.
Local Notation "'let?' x ':=' a 'in' b" := (match a with Some x=>b | None=>None end)
  (at level 200, x pattern, a at level 100, b at level 200, right associativity).
Definition astate h l r:=HeadAt A L (h,l) (0,r).
Definition estate h j l r:=HeadAt E L (h,l) (N.succ j,r).
Definition emitn b z a n s := if n=?0 then s else emit b z a (n-1) s.
Lemma emitn_ok t p b z a n s : sideOf t p (emitn b z a n s)=repBlk z a n (sideOf t p s).
Proof. unfold emitn. destruct (N.eqb_spec n 0) as [->|D]; [reflexivity|].
  rewrite emit_ok. f_equal; lia. Qed.
Lemma putn_pres b z a n s p : ok p s -> ok p (emitn b z a n s).
Proof. unfold emitn; destruct (n=?0); [trivial|apply emit_pres]. Qed.
(* Right-going, four digit types share exactly one RLE sweep law. *)
Definition send a := (a=?1)||(a=?4)||(a=?7)||(a=?10).
Lemma send1 a ar l r : send a=true ->
  cfgAL 4 (encBlk 1 a l) (encBlk 0 (ar+2) r) -[tm_mir]->+
  cfgAL 4 l (encBlk 0 (a+1) (encBlk 0 (ar+2) r)).
Proof. unfold send; rewrite !orb_true_iff; intros [[[H|H]|H]|H]; apply N.eqb_eq in H; subst a;
  [apply odom_left_11|apply odom_left_14|apply odom_left_17|apply before8]. Qed.
Lemma sendN a n ar l r : send a=true -> 2<=ar ->
  cfgAL 4 (repBlk 1 a n l) (encBlk 0 ar r) -[tm_mir]->*
  cfgAL 4 l (repBlk 0 (a+1) n (encBlk 0 ar r)).
Proof.
  revert ar l r; induction n using N.peano_ind; intros ar l r S G; [apply evstep_refl|].
  rewrite !repBlk_succ. eapply ss_trans.
  - pose proof (send1 a (ar-2) (repBlk 1 a n l) r S) as U.
    replace (ar-2+2) with ar in U by lia. exact (p_to_s U).
  - assert (K:2<=a+1) by (unfold send in S; rewrite !orb_true_iff in S;
       destruct S as [[[J|J]|J]|J]; apply N.eqb_eq in J;lia).
    eapply ss_trans;[apply IHn;assumption|]. rewrite repBlk_comm1; apply evstep_refl.
Qed.
Lemma recv1 a ar l r : send a=true -> cfgEL 3 (a+3) l (encBlk 0 (ar+2) r) -[tm_mir]->+
  cfgEL 3 (ar+4) (encBlk a 1 l) r.
Proof. unfold send; rewrite !orb_true_iff; intros [[[H|H]|H]|H]; apply N.eqb_eq in H;subst a;
  [apply odom_ret_0|apply odom_ret_1|apply odom_ret_2|apply after8]. Qed.
Lemma recvN a n l r : send a=true ->
  cfgEL 3 (a+3) l (repBlk 0 (a+1) n r) -[tm_mir]->*
  cfgEL 3 (a+3) (repBlk a 1 n l) r.
Proof.
  revert l r; induction n using N.peano_ind; intros l r S; [apply evstep_refl|].
  assert (K:1<=a) by (unfold send in S; rewrite !orb_true_iff in S;
    destruct S as [[[J|J]|J]|J];apply N.eqb_eq in J;lia).
  rewrite !repBlk_succ. eapply ss_trans.
  - pose proof (recv1 a (a-1) l (repBlk 0 (a+1) n r) S) as U.
    replace (a-1+2) with (a+1) in U by lia. replace (a-1+4) with (a+3) in U by lia.
    exact (p_to_s U).
  - eapply ss_trans; [apply IHn,S|].
    rewrite repBlk_comm1. apply evstep_refl.
Qed.
Definition doAL4 l r := match l,r with Br 1 a k tl,Br 0 b j rr=>
  if send a && (2<=?b) then Some (astate 4 tl (emit false 0 (a+1) k r)) else None
  | _,_=>None end.
Definition doEL3 h l r := match r with Br 0 b k rr=>
  let a:=b-1 in if (1<=?b) && send a && (h=?a+4) then
    Some (estate 3 (a+3) (emit true a 1 k l) rr) else None
  | _=>None end.
Definition doAL2 l r := match l,r with Br 1 1 k tl,Br z a j rr=>
  Some (astate 2 tl (pack [(0,0)] (emitn false 2 0 k
     (emit false (z+2) a 0 (tailBr z a j rr)))))
  | _,_=>None end.
Definition sweeps s := match s with
  | HeadAt A L (4,l) (0,r) =>doAL4 l r
  | HeadAt A L (2,l) (0,r) =>doAL2 l r
  | HeadAt E L (3,l) (h,r) =>doEL3 h l r
  | _=>None end.
End Trips.

Module Machine.
Import Physical Tape Bits Digits Walls Trips.
Local Notation "'let?' x ':=' a 'in' b" := (match a with Some x=>b | None=>None end)
  (at level 200, x pattern, a at level 100, b at level 200, right associativity).

Inductive State := Exposed (s:Cursor) | Closed (f:F) (s:Stack).
Definition physical t p st := match st with Exposed s=>denote t p s
  | Closed f s=>cfgAL 0 (lside (port p f) (sideOf t p s)) (encBlk 0 2 (const S0)) end.
Definition healthy p st := match st with Exposed s=>cursorOK p s | Closed f s=>good p f /\ ok p s end.
Definition al h l r := Exposed (HeadAt A L (h,l) (0,r)).
Definition takeDigit f s := let '(m,r):=gap s in
  match r with Br z a k tl =>
    if a=?1 then
      if z=?4 then let c:=(m+fcost f)/2 in
        if 2*c=?m+fcost f then Some (D2 m c f,tailBr z a k tl) else None
      else if (z=?7) && (2<=?m) then let n:=m-2 in let c:=(n+fcost f)/4 in
        if 4*c=?n+fcost f then Some (D4 n c f,tailBr z a k tl) else None
      else None else None
  | _=>None end.
Fixpoint freeze fuel f s := match fuel with
  | O=>Closed f s | S k=>match takeDigit f s with
     | Some (g,r)=>freeze k g r | None=>Closed f s end end.
Fixpoint waves k s := match k with O=>Some s | S k=>
  let? e:=carry 64 s in waves k e end.
Definition release f s := al 2 s (pack [(0,0);(2,far f)] (Frz f)).
Definition atPort f l r := if r=?N.succ(far f+2) then
  let? y:=waves (N.to_nat (fcost f)) l in Some (freeze 128 f y) else None.
Definition capture (big:bool) l r := match r with Br 0 2 0 Nil=>
  let? u:=consume (if big then [(2,1);(1,1);(1,1);(1,1);(1,1);(4,1)]
                   else [(2,1);(1,1);(1,1);(4,1)]) l in
  Some (freeze 128 (Base big) u) | _=>None end.
Definition corner l r := let? a:=consume leftCorner l in
  match a with Nil=>let? b:=consume rightCorner r in Some (al 0 (pack m4l0 Nil) (pack m4r b))
  | _=>None end.
Definition runForth l r := let? a:=consume m4l l in let? b:=consume m4r r in
  match b with W false k v tl =>
    Some (al 0 (pack m4l (wput true k v a)) (pack m4r tl))
  | _=>None end.
Definition runFirst l r := let? a:=consume m4l0 l in let? b:=consume m4r r in
  let? c:=consume wr b in Some (al 0 (pack m4l (pack wtail a)) (pack m4r c)).
Definition runBack l r := match l with W true k v tl=>
  let? a:=consume m5r r in Some (al 5 tl (pack m5r (wput false k v a)))
  | _=>None end.
Definition odometer l r := let? x:=consume [(0,1)] l in let? u:=consume [(0,2)] r in
  match pop u with Some(Head 1 ar tail)=>
    if 2<=?ar then let? y:=carry 64 x in
      Some (Exposed (estate 3 (ar+2) (emit true 1 1 0 y) tail))
    else if ar=?0 then match tail with Br 2 0 k rest=>
      let? y:=waves (N.to_nat (N.succ k)) x in
      Some (al 0 (pack [(0,1)] (emit true 1 1 k y)) (pack [(0,2);(1,0)] rest))
      | _=>None end else None | _=>None end.
Definition special big s :=
  match s with
  | HeadAt A L (0,l) (0,r) =>
    match capture big l r with Some _ as out=>out|None=>
    match corner l r with Some _ as out=>out|None=>
    match runForth l r with Some _ as out=>out|None=>
    match runFirst l r with Some _ as out=>out|None=>odometer l r end end end end
  | HeadAt A L (5,l) (0,r) =>runBack l r
  | HeadAt E L (3,l) (h,Frz f) =>atPort f l h
  | _=> let? t:=sweeps s in Some (Exposed t) end.
Definition event big st := match st with Closed f s=>Some (release f s)
  | Exposed s=>match special big s with Some _ as out=>out|None=>
     let? u:=tick s in Some (Exposed u) end end.
Definition cycleHead : list Atom :=
  [(4,1);(4,1)]++List.repeat (1,1) 9++[(1,4);(1,1);(1,4)]++
  List.repeat (1,1) 3++[(1,2);(2,1);(1,1);(1,1);(1,4);(1,1);(1,1);(1,4);(1,1);(1,4)].
Definition start (big:bool) := Exposed (HeadAt (if big then A else E) L (0,Nil) (0,Nil)).
Definition seed k v := Closed (Open 141 5) (pack cycleHead (W true k v (pack wtail Nil))).
Definition atCycle fee1 s := match s with Closed f l=>if (fcost f=?fee1) && (far f=?5) then
  match consume cycleHead l with Some (W true k v tail)=>
    match consume wtail tail with Some Nil=>Some (k,v) | _=>None end | _=>None end
  else None | _=>None end.
End Machine.

Module Stop.
Import Eqb. Local Open Scope N_scope. Local Open Scope bool_scope. Local Open Scope list_scope.
Import Physical Tape Bits Digits Walls Trips Machine.
Definition acceptable s := match atCycle 141 s with Some(k,_)=>2000<=?k | _=>false end.
Definition until s : State+bool := if acceptable s then inr true else
  match event false s with None=>inr false | Some e=>inl e end.
Definition found n s := match N_iter_until until (inl s) n with inr true=>true | _=>false end.
Definition openSeed := match seed 2000 1 with Closed f s=>release f s | s=>s end.
End Stop.

Module SoundTrip.
Import Physical Tape Bits Trips.
Section Trips.
Variables (t:N) (p:Port).
Local Notation si := (sideOf t p).
Definition trip c d := cursorOK p d /\ denote t p c -[tm_mir]->* denote t p d.
Lemma ast h l r : denote t p (astate h l r)=cfgAL h (si l) (si r).
Proof. reflexivity. Qed.
Lemma est h j l r : denote t p (estate h j l r)=cfgEL h j (si l) (si r).
Proof. unfold cfgEL;rewrite N.add_1_r;reflexivity. Qed.
Lemma trip4 l r u : ok p l -> ok p r -> doAL4 l r=Some u -> trip (astate 4 l r) u.
Proof.
  intros K G; unfold doAL4; destruct l as [| |z a k tl|wb wk wv wt |];try discriminate.
  destruct z as [|[z|z|]];try discriminate.
  destruct r as [| |w b j rr| |];try discriminate. destruct w;try discriminate.
  destruct (send a && (2<=?b)) eqn:E; [|discriminate]. intros [= <-].
  apply andb_true_iff in E as [S B]. apply N.leb_le in B.
  split; [change (ok p tl /\ ok p (emit false 0 (a+1) k (Br 0 b j rr))); rewrite emit_pres;now split|].
  change (cfgAL 4 (si (Br 1 a k tl)) (si (Br 0 b j rr)) -[tm_mir]->*
    cfgAL 4 (si tl) (si (emit false 0 (a+1) k (Br 0 b j rr)))).
  rewrite emit_ok,(headBr t p 0 b j rr). apply sendN;assumption.
Qed.
Lemma trip3 h l r u : ok p l -> ok p r -> doEL3 h l r=Some u ->
  trip (HeadAt E L (3,l) (h,r)) u.
Proof.
  intros K G;unfold doEL3; destruct r as [| |z b k rr| |];try discriminate.
  destruct z;try discriminate. destruct ((1<=?b) && send (b-1) && (h=? b-1+4)) eqn:J; [|discriminate].
  intros [= <-]; apply andb_true_iff in J as [J H]; apply andb_true_iff in J as [J S].
  apply N.eqb_eq in H;apply N.leb_le in J;subst h.
  split;[change (ok p (emit true (b-1) 1 k l) /\ ok p rr);rewrite emit_pres;now split|].
  replace (b-1+4) with (N.succ (b-1+3)) by lia.
  change (denote t p (estate 3 (b-1+3) l (Br 0 b k rr)) -[tm_mir]->*
    denote t p (estate 3 (b-1+3) (emit true (b-1) 1 k l) rr)).
  rewrite !est,emit_ok. pose proof (recvN (b-1) (N.succ k) (si l) (si rr) S) as T.
  replace (b-1+1) with b in T by lia; exact T.
Qed.
Lemma trip2 l r u : ok p l -> ok p r -> doAL2 l r=Some u -> trip (astate 2 l r) u.
Proof.
  intros K G;unfold doAL2; destruct l as [| |w b k tl| |];try discriminate.
  destruct w as [|[w|w|]];try discriminate. destruct b as [|[b|b|]];try discriminate.
  destruct r as [| |z a j rr| |];try discriminate.
  intros [= <-]. split.
  - split;[exact K|]. change (ok p (pack [(0,0)] (emitn false 2 0 k (emit false (z+2) a 0 (tailBr z a j rr))))).
    rewrite pack_pres. apply putn_pres. rewrite emit_pres,tail_pres. exact G.
  - change (cfgAL 2 (si (Br 1 1 k tl)) (si (Br z a j rr)) -[tm_mir]->*
      cfgAL 2 (si tl) (si (pack [(0,0)] (emitn false 2 0 k (emit false (z+2) a 0 (tailBr z a j rr)))))).
    rewrite pack_ok,emitn_ok,emit_ok,(headBr t p z a j rr).
    change (cfgAL 2 (repBlk 1 1 (N.succ k) (si tl)) (encBlk z a (si (tailBr z a j rr))) -[tm_mir]->*
      cfgAL 2 (si tl) (encBlk 0 0 (repBlk 2 0 k (encBlk (z+2) a (si (tailBr z a j rr)))))).
    rewrite repBlk_succ. eapply ss_trans;[apply p_to_s,rule_M6_one|apply rule_M6_tail].
Qed.
Ltac discriminate_shape H :=
  lazymatch type of H with context[match ?x with _=>_ end] => is_var x;destruct x end.
Lemma sweeps_ok c u : cursorOK p c -> sweeps c=Some u -> trip c u.
Proof.
  destruct c as [q d [h l] [j r]]; intros [K G] H;unfold sweeps in H.
  repeat first [ solve [discriminate] | solve [eapply trip4;eassumption] |
    solve [eapply trip3;eassumption] | solve [eapply trip2;eassumption] | discriminate_shape H ].
Qed.
End Trips.
End SoundTrip.

Module Sound.
Import Physical Tape Bits Digits Walls Trips Machine Stop.

Lemma takeDigit_ok t p f s g e : good p f -> ok p s -> takeDigit f s=Some(g,e) ->
  good p g /\ ok p e /\ lside (port p f) (sideOf t p s)=lside (port p g) (sideOf t p e).
Proof.
  intros G K. unfold takeDigit. pose proof (gap_spec t p _ K) as H; destruct (gap s) as [m r]; destruct H as [V U].
  destruct r as [| |z a k r| |];try discriminate. destruct (N.eqb_spec a 1) as [->|];[|discriminate].
  destruct (N.eqb_spec z 4) as [->|].
  - destruct (N.eqb_spec (2*((m+fcost f)/2)) (m+fcost f)) as [C|]; [|discriminate].
    intros [= <- <-]. split; [now split|split;[now apply (proj2 (tail_pres _ _ _ _ _))|]].
    rewrite U,headBr. reflexivity.
  - destruct (andb (z=?7) (2<=?m)) eqn:B; [|discriminate]. apply andb_true_iff in B as [B M]; apply N.eqb_eq in B; apply N.leb_le in M; subst z.
    destruct (N.eqb_spec (4*((m-2+fcost f)/4)) (m-2+fcost f)) as [C|]; [|discriminate].
    intros [= <- <-]. split; [now split|split;[now apply (proj2 (tail_pres _ _ _ _ _))|]].
    rewrite U,headBr. cbn [port extend4 lside]. replace (m-2+2) with m by lia; reflexivity.
Qed.
Lemma freeze_ok t p n f s : good p f -> ok p s ->
  healthy p (freeze n f s) /\ physical t p (Closed f s)=physical t p (freeze n f s).
Proof.
  revert f s; induction n as [|n IH]; intros f s F S; cbn [freeze]; [now split|].
  destruct (takeDigit f s) as [[g e]|] eqn:E; [|now split].
  destruct (takeDigit_ok t p _ _ _ _ F S E) as [G [K U]].
  destruct (IH _ _ G K) as [H J]; split;[exact H|rewrite <-J;cbn [physical];now rewrite U].
Qed.
Lemma waves_ok t p n s e : ok p s -> waves n s=Some e ->
  ok p e /\ MultiWaveRel (N.of_nat n) (sideOf t p s) (sideOf t p e).
Proof. revert s; induction n as [|n IH]; intros s G; cbn [waves].
  - intros [= <-]. split; [exact G|constructor].
  - destruct (carry 64 s) as [u|] eqn:C; [|discriminate]. intro J.
    destruct (carry_ok t p _ _ _ G C) as [U W]. destruct (IH _ U J) as [K H].
    split; [exact K|]. rewrite Nat2N.inj_succ,<-N.add_1_r; eapply MW_step;eassumption.
Qed.
Definition outcome t p s u := healthy p u /\ physical t p s -[tm_mir]->* physical t p u.
Lemma release_ok t p f s : good p f -> ok p s -> healthy p (release f s) /\
  physical t p (Closed f s) -[tm_mir]->+ physical t p (release f s).
Proof.
  intros G S; destruct (good_spec _ _ G) as [[Ar [E Sink]] [C A]]. unfold release,al.
  split; [split;[exact S|apply (proj2 (pack_pres _ _ _));exact G]|].
  change (cfgAL 0 (lside (port p f) (sideOf t p s)) (encBlk 0 2 (const S0)) -[tm_mir]->+
    cfgAL 2 (sideOf t p s) (sideOf t p (pack [(0,0);(2,far f)] (Frz f)))).
  rewrite pack_ok,<-A. apply E.
Qed.
Lemma atPort_ok t p f l h u : good p f -> ok p l -> atPort f l h=Some u ->
  outcome t p (Exposed (HeadAt E L (3,l) (h,Frz f))) u.
Proof.
  intros F K; unfold atPort. destruct (N.eqb_spec h (N.succ(far f+2))) as [->|];[|discriminate].
  destruct (waves _ l) as [y|] eqn:W;[|discriminate]. intros [= <-].
  destruct (waves_ok t p _ _ _ K W) as [Y C]. rewrite N2Nat.id in C.
  destruct (freeze_ok t p 128 f y F Y) as [V Eq]; split; [exact V|].
  change (physical t p (Exposed (HeadAt E L (3,l) (N.succ(far f+2),Frz f))) -[tm_mir]->*
    physical t p (freeze 128 f y)); rewrite <-Eq.
  destruct (good_spec _ _ F) as [[_ [_ Sink]] [FC AR]].
  replace (N.succ(far f+2)) with (far f+2+1) by lia.
  change (cfgEL 3 (far f+2) (sideOf t p l) (rside (port p f)) -[tm_mir]->*
    cfgAL 0 (lside (port p f) (sideOf t p y)) (encBlk 0 2 (const S0))).
  rewrite <-AR. apply p_to_s,Sink. now rewrite FC.
Qed.
Definition capword (b:bool) : list Atom := if b then [(2,1);(1,1);(1,1);(1,1);(1,1);(4,1)]
  else [(2,1);(1,1);(1,1);(4,1)].
Lemma capture_ok t p big l r u : ok p l -> capture big l r=Some u ->
  outcome t p (al 0 l r) u.
Proof.
  intro K; unfold capture. destruct r as [| |z a k r| |]; try discriminate.
  destruct z as [|z];[|discriminate]. destruct a as [|[a|[a|a|]|]]; try discriminate.
  destruct k as [|k]; [|discriminate]. destruct r; try discriminate.
  change (match consume (capword big) l with Some u=>Some (freeze 128 (Base big) u)|None=>None end = Some u -> outcome t p (al 0 l (Br 0 2 0 Nil)) u).
  destruct (consume (capword big) l) as [e|] eqn:C; [|discriminate]; intros [= <-].
  destruct (consume_spec t p _ _ _ K C) as [V L0].
  destruct (freeze_ok t p 128 (Base big) e I V) as [G Eq]. split;[exact G|].
  change (physical t p (al 0 l (Br 0 2 0 Nil)) -[tm_mir]->* physical t p (freeze 128 (Base big) e)).
  rewrite <-Eq.
  change (cfgAL 0 (sideOf t p l) (encBlk 0 2 (const S0)) -[tm_mir]->*
    cfgAL 0 (lside (initPort big) (sideOf t p e)) (encBlk 0 2 (const S0))).
  rewrite L0;destruct big; apply evstep_refl.
Qed.

Local Opaque pack emit wput.
Section Moves.
Variables (t:N) (p:Port).
Local Notation si := (sideOf t p).
Ltac parsed w s K r H := let U:=fresh "U" in let J:=fresh "J" in
  destruct (consume w s) as [r|] eqn:U; [|discriminate];
  destruct (consume_spec t p _ _ _ K U) as [J H].
Lemma al_ph h l r : physical t p (al h l r)=cfgAL h (si l) (si r).
Proof. reflexivity. Qed.
Lemma nn_ph h j l r : physical t p (Exposed (estate h j l r))=cfgEL h j (si l) (si r).
Proof. unfold cfgEL; rewrite N.add_1_r. reflexivity. Qed.
Ltac alwf l r := change (ok p l /\ ok p r); split;
  repeat first [rewrite pack_pres|rewrite wput_pres|rewrite emit_pres]; first [assumption|exact I].
Ltac al_to h l r := match goal with |- ?src -[_]->* _ => change (src -[tm_mir]->* cfgAL h (si l) (si r)) end.
Lemma corner_ok l r u : ok p l -> ok p r -> corner l r=Some u -> outcome t p (al 0 l r) u.
Proof.
  intros L0 R0; unfold corner. parsed leftCorner l L0 a U. destruct a; try discriminate.
  parsed rightCorner r R0 b V; intros [= <-]; split; [alwf (pack m4l0 Nil) (pack m4r b)|].
  rewrite al_ph. al_to 0 (pack m4l0 Nil) (pack m4r b). rewrite !pack_ok,U,V. apply p_to_s,turn.
Qed.
Lemma runForth_ok l r u : ok p l -> ok p r -> runForth l r=Some u -> outcome t p (al 0 l r) u.
Proof.
  intros L0 R0; unfold runForth. parsed m4l l L0 a U. parsed m4r r R0 b V.
  destruct b as [| | |[|] k v tl |]; try discriminate.
  intros [= <-]; split; [alwf (pack m4l (wput true k v a)) (pack m4r tl)|].
  rewrite al_ph. al_to 0 (pack m4l (wput true k v a)) (pack m4r tl).
  rewrite !pack_ok,wput_ok,U,V. apply forthN.
Qed.
Lemma runFirst_ok l r u : ok p l -> ok p r -> runFirst l r=Some u -> outcome t p (al 0 l r) u.
Proof.
  intros L0 R0; unfold runFirst. parsed m4l0 l L0 a U. parsed m4r r R0 b V.
  match goal with J:ok p b|-_=>parsed wr b J c H end.
  intros [= <-]; split; [alwf (pack m4l (pack wtail a)) (pack m4r c)|].
  rewrite al_ph. al_to 0 (pack m4l (pack wtail a)) (pack m4r c).
  rewrite !pack_ok,U,V,H. apply p_to_s,firstForth.
Qed.
Lemma runBack_ok l r u : ok p l -> ok p r -> runBack l r=Some u -> outcome t p (al 5 l r) u.
Proof.
  intros L0 R0; unfold runBack. destruct l as [| | |[|] k v tl |]; try discriminate.
  parsed m5r r R0 a V. intros [= <-]; split; [alwf tl (pack m5r (wput false k v a))|].
  rewrite al_ph. al_to 5 tl (pack m5r (wput false k v a)). rewrite !pack_ok,wput_ok,V. apply backN.
Qed.
Lemma odo_ok l r u : ok p l -> ok p r -> odometer l r=Some u -> outcome t p (al 0 l r) u.
Proof.
  intros L0 R0; unfold odometer. parsed [(0,1)] l L0 x U. parsed [(0,2)] r R0 b V.
  destruct (pop b) as [[|z ar tail]|] eqn:E; try discriminate.
  match goal with J:ok p b|-_=>pose proof (pop_ok t p _ _ J E) as T;
    pose proof (pop_pres p _ _ _ _ J E) as G end.
  destruct z as [|[z|z|]]; try discriminate. cbn [viewSide] in T.
  destruct (N.leb_spec0 2 ar) as [K|K].
  - destruct (carry 64 x) as [y|] eqn:C; [|discriminate]. intros [= <-].
    match goal with J:ok p x|-_=>destruct (carry_ok t p _ _ _ J C) as [Y W] end.
    split; [change (ok p (emit true 1 1 0 y) /\ ok p tail); rewrite emit_pres; now split|].
    rewrite al_ph,nn_ph,emit_ok,U,V,T. apply p_to_s. apply (oneWave_last 0 ar K _ W).
  - destruct (N.eqb_spec ar 0) as [->|]; [|discriminate].
    destruct tail as [| |z a k rr| |]; try discriminate.
    destruct z as [|[z|[z|z|]|]]; try discriminate.
    destruct a; try discriminate. destruct (waves _ x) as [y|] eqn:C; [|discriminate]. intros [= <-].
    match goal with J:ok p x|-_=>destruct (waves_ok t p _ _ _ J C) as [Y W] end. rewrite N2Nat.id in W.
    split; [alwf (pack [(0,1)] (emit true 1 1 k y)) (pack [(0,2);(1,0)] rr)|].
    rewrite al_ph. al_to 0 (pack [(0,1)] (emit true 1 1 k y)) (pack [(0,2);(1,0)] rr).
    rewrite !pack_ok,emit_ok,U,V,T. apply (multiWave_outer W 0).
Qed.
End Moves.
End Sound.

Module Event.
Import Physical Tape Bits Digits Walls Trips Machine SoundTrip Sound.
Section Moves.
Variables (t:N) (p:Port).
Lemma at0_ok big l r u : ok p l -> ok p r -> special big (HeadAt A L (0,l) (0,r))=Some u ->
  outcome t p (al 0 l r) u.
Proof.
  intros K G;unfold special.
  destruct (capture big l r) eqn:Hc;[intros [= <-];eapply capture_ok;eassumption|].
  destruct (corner l r) eqn:Ht;[intros [= <-];eapply corner_ok;eassumption|].
  destruct (runForth l r) eqn:Ha;[intros [= <-];eapply runForth_ok;eassumption|].
  destruct (runFirst l r) eqn:Hb;[intros [= <-];eapply runFirst_ok;eassumption|].
  apply odo_ok;assumption.
Qed.
Lemma sweep_out c u : cursorOK p c ->
  (match sweeps c with Some x=>Some (Exposed x)|None=>None end)=Some u -> outcome t p (Exposed c) u.
Proof. intro G;destruct (sweeps c) as [x|] eqn:H;[|discriminate];intros [= <-];apply (sweeps_ok t p _ _ G H). Qed.
Lemma special_ok big c u : cursorOK p c -> special big c=Some u -> outcome t p (Exposed c) u.
Proof.
  destruct c as [q d [h l] [j r]]; intros [K G] H;unfold special in H.
  repeat first [solve [apply (at0_ok big);assumption] | solve [eapply runBack_ok;eassumption] |
    solve [eapply atPort_ok;eassumption] | solve [apply sweep_out;[now split|exact H]] |
    lazymatch type of H with context[match ?x with _=>_ end] => is_var x;destruct x end ].
Qed.
Lemma event_ok big s u : healthy p s -> event big s=Some u -> outcome t p s u.
Proof.
  destruct s as [c|f l];cbn [event];intro G.
  - destruct (special big c) as [y|] eqn:E;[intros [= <-];eapply special_ok;eassumption|].
    destruct (tick c) as [y|] eqn:E0;[|discriminate]. intros [= <-].
    destruct (tick_ok t p _ _ G E0) as [K H];split;[exact K|apply p_to_s,progress_base,H].
  - intros [= <-]. destruct G as [G K]. destruct (release_ok t p _ _ G K) as [V T];split;[exact V|now apply p_to_s].
Qed.
End Moves.
End Event.

Module Pure.
Import Physical Tape Trips.
(* The two sweeps use the same letter in opposite directions. Compose
   them around the induction hypothesis; no reversed intermediate tape. *)
Definition inlet (xs:list N) l := fold_right (encBlk 1) l xs.
Definition outlet (xs:list N) l := fold_right (fun a=>encBlk a 1) l xs.
Definition pair11 l := encBlk 1 1 (encBlk 1 1 l).
Definition stop0 l := pair11 (encBlk 1 2 (S0 >> S0 >> S0 >> l)).
Definition stop1 l := pair11 (encBlk 4 2 l).
Ltac literal145 := unfold cfgAL,cfgEL,encBlk; repeat rewrite repeat_list.
Lemma start145 l : cfgAL 0 (encBlk 0 1 l) (encBlk 0 2 (encBlk 1 2 (const S0))) -[tm_mir]->+
  cfgAL 4 l (encBlk 0 2 (encBlk 0 2 (const S0))).
Proof. literal145. es' & l. Qed.
Lemma bottom145 l r : cfgAL 4 (encBlk 1 2 (S0 >> S0 >> S0 >> l)) (encBlk 0 2 (encBlk 0 2 r)) -[tm_mir]->+
  cfgEL 3 4 (encBlk 4 2 l) (encBlk 0 2 r).
Proof. literal145. es' & l r. Qed.
Lemma send_ge a ar l r : send a=true -> 2<=ar ->
  cfgAL 4 (encBlk 1 a l) (encBlk 0 ar r) -[tm_mir]->*
  cfgAL 4 l (encBlk 0 (a+1) (encBlk 0 ar r)).
Proof. intros A1 K;pose proof (send1 a (ar-2) l r A1) as H.
  replace (ar-2+2) with ar in H by lia;apply p_to_s,H. Qed.
Lemma recv_ge a ar l r : send a=true -> 2<=ar ->
  cfgEL 3 (a+3) l (encBlk 0 ar r) -[tm_mir]->*
  cfgEL 3 (ar+2) (encBlk a 1 l) r.
Proof. intros A1 K;pose proof (recv1 a (ar-2) l r A1) as H.
  replace (ar-2+2) with ar in H by lia;replace (ar-2+4) with (ar+2) in H by lia;apply p_to_s,H. Qed.
Lemma positive_send a : send a=true -> 1<=a.
Proof. unfold send;rewrite !orb_true_iff;intros [[[H|H]|H]|H]; apply N.eqb_eq in H;lia. Qed.
Lemma bounce145 xs (X:Forall (fun a=>send a=true) xs) : forall ar l r,2<=ar ->
  cfgAL 4 (inlet xs (stop0 l)) (encBlk 0 ar r) -[tm_mir]->*
  cfgEL 3 (ar+2) (outlet xs (stop1 l)) r.
Proof.
  induction X as [|a xs A1 X IH];intros ar l r K;cbn [inlet outlet fold_right].
  - unfold stop0,stop1,pair11.
    eapply ss_trans;[apply (send_ge 1 ar);[reflexivity|exact K]|].
    eapply ss_trans;[apply (send_ge 1 2);[reflexivity|lia]|].
    eapply ss_trans;[apply p_to_s,bottom145|].
    eapply ss_trans;[apply (recv_ge 1 2);[reflexivity|lia]|].
    apply (recv_ge 1 ar);[reflexivity|assumption].
  - eapply ss_trans;[apply send_ge;assumption|].
    eapply ss_trans;[apply IH;pose proof (positive_send _ A1);lia|].
    replace (a+1+2) with (a+3) by lia. apply recv_ge;assumption.
Qed.
Lemma pure145 xs l : Forall (fun a=>send a=true) xs ->
  cfgAL 0 (encBlk 0 1 (inlet xs (stop0 l))) (encBlk 0 2 (encBlk 1 2 (const S0))) -[tm_mir]->*
  cfgAL 0 (encBlk 2 1 (encBlk 1 1 (outlet xs (stop1 l)))) (encBlk 0 2 (const S0)).
Proof. intro X;eapply ss_trans;[apply p_to_s,start145|].
  eapply ss_trans;[apply bounce145;[exact X|lia]|].
  eapply ss_trans;[apply (recv_ge 1 2);[reflexivity|lia]|apply p_to_s,rule_el34_nil].
Qed.
End Pure.

Module Word.
Import Physical Tape Bits Digits Trips Pure.
Definition hcut : list (N*bool) := [(467,true);(86,true);(1,false);(100,false);
  (8,false);(3,false);(139,true);(552,false)].
Definition hword b := flat_map (fun '(k,f) => List.repeat (1,1) (N.to_nat k)++
  [if (b && f)%bool then (1,4) else (4,1)]) hcut.
Definition H16 := hword true.
Definition H8 := hword false.
Definition rbr z a m s := if m=?0 then s else br z a (m-1) s.
Lemma rbr_ph t p z a m s : sideOf t p (rbr z a m s)=repBlk z a m (sideOf t p s).
Proof. unfold rbr;destruct (N.eqb_spec m 0) as [->|H];[reflexivity|].
  rewrite br_ok;f_equal;lia. Qed.
Lemma rbr_pres p z a m s : ok p (rbr z a m s)<->ok p s.
Proof. unfold rbr;destruct (m=?0);[reflexivity|apply br_pres]. Qed.
Definition runs := list (N*N).
Definition unpack (ws:runs) := flat_map (fun '(a,m)=>List.repeat a (N.to_nat m)) ws.
Fixpoint spell (out:bool) (ws:runs) s := match ws with
  | []=>s | (a,m)::xs=>if out then rbr a 1 m (spell out xs s) else rbr 1 a m (spell out xs s) end.
Definition valid (ws:runs) := Forall (fun a=>send a=true) (unpack ws).
Lemma inlet_app xs ys s : inlet (xs++ys) s=inlet xs (inlet ys s).
Proof. apply fold_right_app. Qed.
Lemma outlet_app xs ys s : outlet (xs++ys) s=outlet xs (outlet ys s).
Proof. apply fold_right_app. Qed.
Lemma outlet_rep a m u : outlet (List.repeat a (N.to_nat m)) u=repBlk a 1 m u.
Proof. induction m using N.peano_ind;[reflexivity|]. rewrite N2Nat.inj_succ,repBlk_succ;cbn [List.repeat outlet fold_right];f_equal;exact IHm. Qed.
Lemma inlet_rep a m u : inlet (List.repeat a (N.to_nat m)) u=repBlk 1 a m u.
Proof. induction m using N.peano_ind;[reflexivity|]. rewrite N2Nat.inj_succ,repBlk_succ;cbn [List.repeat inlet fold_right];f_equal;exact IHm. Qed.
Lemma spell_ph t p b xs s : sideOf t p (spell b xs s)=(if b then outlet else inlet) (unpack xs) (sideOf t p s).
Proof. induction xs as [|[a m] xs IH];[destruct b;reflexivity|].
  cbn [unpack flat_map spell]. destruct b;rewrite rbr_ph,IH;
    [rewrite outlet_app,outlet_rep|rewrite inlet_app,inlet_rep];reflexivity.
Qed.
Lemma spell_pres p b xs s : ok p (spell b xs s)<->ok p s.
Proof. induction xs as [|[a m] xs IH];[reflexivity|];cbn [spell];destruct b;rewrite rbr_pres;exact IH. Qed.
Lemma repeat_send a m : send a=true -> Forall (fun a=>send a=true) (List.repeat a m).
Proof. induction m;intros A1;cbn;constructor;auto. Qed.
Lemma cons_valid a m ws : send a=true -> valid ws -> valid ((a,m)::ws).
Proof. intros A V;unfold valid;cbn [unpack flat_map];apply Forall_app;auto using repeat_send. Qed.
Fixpoint readPure s : option runs := match s with Hole=>Some [] | Br 1 a k r=>
  if send a then match readPure r with Some xs=>Some ((a,N.succ k)::xs)|_=>None end else None
  | _=>None end.
Lemma pure_ph t p s xs : readPure s=Some xs -> valid xs /\ sideOf t p s=inlet (unpack xs) (opaqueTail p).
Proof. revert xs;induction s as [| |z a k r IH| |];cbn [readPure];try discriminate.
  - destruct z as [|[z|z|]];try discriminate. destruct (send a) eqn:A1;[|discriminate].
    destruct (readPure r) as [v|] eqn:V;[|discriminate]. intros u [= <-].
    destruct (IH _ eq_refl) as [X U]. split;[apply cons_valid;assumption|].
    change (repBlk 1 a (N.succ k) (sideOf t p r)=inlet (unpack ((a,N.succ k)::v)) (opaqueTail p)).
    pose proof (spell_ph t p false ((a,N.succ k)::v) Hole) as Q;cbn [spell] in Q;rewrite rbr_ph,spell_ph in Q.
    rewrite U;exact Q.
  - intros xs [= <-];split;[constructor|reflexivity].
Qed.
Fixpoint eqPlain x y := match x,y with
  | Nil,Nil | Hole,Hole=>true | Br z a k u,Br z' a' k' v=>
    (z=?z')&&(a=?a')&&(k=?k')&&eqPlain u v | _,_=>false end.
Lemma eqPlain_ok x y : eqPlain x y=true -> x=y.
Proof. revert y;induction x;destruct y;cbn [eqPlain];try discriminate;try reflexivity.
  rewrite !andb_true_iff;intros [[[Z A] K] E];apply N.eqb_eq in Z,A,K;f_equal;auto. Qed.
Fixpoint hasOpen f := match f with Base _=>false|Open _ _=>true|D2 _ _ g|D4 _ _ g=>hasOpen g end.
Fixpoint layerWord f s := match f with Open _ _=>s
  |Base b=>put 2 1 (rbr 1 1 (2*(if b then 2 else 1)) (put 4 1 s))
  |D2 m _ g=>layerWord g (rbr 1 1 m (put 4 1 s))
  |D4 k _ g=>layerWord g (rbr 1 1 (k+2) (put 7 1 s)) end.
Lemma layer_ph t p f s : lside (port p f) (sideOf t p s)=
  (if hasOpen f then lside p else fun s=>s) (sideOf t p (layerWord f s)).
Proof. revert s;induction f as [b| |m c g IH|k c g IH];intro s.
  - destruct b;cbn [hasOpen port initPort lside layerWord];unfold put;rewrite br_ok,rbr_ph,br_ok;reflexivity.
  - reflexivity.
  - cbn [hasOpen layerWord port extend2 lside];rewrite <-IH,rbr_ph;unfold put;rewrite br_ok;reflexivity.
  - cbn [hasOpen layerWord port extend4 lside];rewrite <-IH,rbr_ph;unfold put;rewrite br_ok;reflexivity.
Qed.
Definition holeAt p x := P (fee p) (guard p) (rside p) (lside p) x.
Definition samePort p q := fee p=fee q /\ guard p=guard q /\ rside p=rside q /\ lside p=lside q.
Lemma same_port p q f : samePort p q -> samePort (port p f) (port q f).
Proof. intro S;induction f as [| |m c g IH|k c g IH];try exact S;
  unfold samePort in *;cbn [port extend2 extend4 fee guard rside lside];
  repeat split;try reflexivity;destruct IH as [F [G [R L]]];now rewrite ?G,?R,?L. Qed.
Lemma same_guard p q : samePort p q -> (portOK p<->portOK q).
Proof. intros [F [G [R L]]];unfold portOK,entryOK;rewrite F,G,R,L;reflexivity. Qed.
Lemma same_good p q f : samePort p q -> (good p f<->good q f).
Proof. intro S;induction f;cbn [good];try reflexivity;try (rewrite IHf;reflexivity).
  destruct S as [F [G [R L]]];rewrite (same_guard p q),F,G;[reflexivity|repeat split;assumption]. Qed.
End Word.

Module Unwind.
Import Eqb. Local Open Scope N_scope. Local Open Scope bool_scope. Local Open Scope list_scope.
Import Physical Tape Bits Digits Trips Machine Event Word Pure.
Local Notation "'let?' x ':=' a 'in' b" := (match a with Some x=>b | None=>None end)
  (at level 200, x pattern, a at level 100, b at level 200, right associativity).
Definition hunt {Y} (see:State->option Y) (next:State->option State) n seed :=
  let move s:=match see s with Some y=>inr (Some y) |None=>
         match next s with Some u=>inl u |None=>inr None end end in
  match N_iter_until move (inl seed) n with inr v=>v | _=>None end.
Lemma hunt_ok {Y} (see:State->option Y) next n seed (P:State->Prop) (R:Y->Prop):
  P seed -> (forall s u,P s -> next s=Some u -> P u) ->
  (forall s y,P s -> see s=Some y -> R y) -> forall y,hunt see next n seed=Some y -> R y.
Proof.
  intros G N0 H;unfold hunt.
  match goal with |- context[N_iter_until ?next0 ?x ?m] =>
    pose proof (@N_iter_until_spec _ _ next0 x m P (fun o=>forall y,o=Some y->R y)) as S end.
  assert (K:forall u,P u -> match see u with Some y=> forall k,Some y=Some k->R k
    |None=>match next u with Some v=>P v|None=>forall k,None=Some k->R k end end).
  { intros u V;destruct (see u) eqn:B;[intros k [= <-];eapply H;eassumption|].
    destruct (next u) eqn:C;[eapply N0;eassumption|discriminate]. }
  specialize (S ltac:(intros u V;cbv beta;specialize(K _ V);destruct (see u), (next u);exact K) G).
  destruct (N_iter_until _ _ _) as [v|v];[discriminate|exact S].
Qed.
Local Opaque hunt pack H16 H8.
(* Check just the two exits that expose the unknown left continuation. *)
Definition uSrc f := Exposed (estate 3 7 (pack H16 Hole) (Frz f)).
Definition uSee base s : option runs := match s with
  | Exposed (HeadAt A L (0,l) (0,r))=>if base:bool then
      match consume [(0,2);(1,2)] r with Some Nil=>let? x:=consume [(0,1)] l in readPure x|_=>None end
      else None
  | Exposed (HeadAt E L (3,l) (8,Frz (Open _ _)))=>if base:bool then None else
      let? x:=consume H16 l in readPure x
  | _=>None end.
Definition unwind base f := hunt (uSee base) (event true) 100000 (uSrc f).
Definition rescue p := forall xs l,Forall (fun a=>send a=true) xs ->
  cfgEL 3 7 (atoms H16 (inlet xs (stop0 l))) (rside p) -[tm_mir]->*
  cfgAL 0 (lside p (atoms H8 (outlet xs (stop1 l)))) (encBlk 0 2 (const S0)).
Definition uGoal base p ws l := if base:bool then
  cfgAL 0 (encBlk 0 1 (inlet (unpack ws) l)) (encBlk 0 2 (encBlk 1 2 (const S0)))
  else cfgEL 3 7 (atoms H16 (inlet (unpack ws) l)) (rside p).
Lemma uSrc_ph t p f : physical t p (uSrc f)=cfgEL 3 7 (atoms H16 (opaqueTail p)) (rside (port p f)).
Proof. change (cfgEL 3 7 (sideOf t p (pack H16 Hole)) (rside (port p f)) = cfgEL 3 7 (atoms H16 (opaqueTail p)) (rside (port p f))).
  rewrite pack_ok;reflexivity. Qed.
Lemma uSee_ok t p s base ws : healthy p s -> uSee base s=Some ws ->
  valid ws /\ physical t p s=uGoal base p ws (opaqueTail p).
Proof.
  destruct s as [[q d [i l] [j r]]|];[|discriminate 2];intros [K G] E0;unfold uSee in E0.
  repeat first [solve [discriminate E0] |
    lazymatch type of E0 with context[match ?v with _=>_ end] => is_var v;destruct v end ].
  - destruct (consume [(0,2);(1,2)] r) as [e|] eqn:R;[|discriminate];destruct e;try discriminate.
    destruct (consume [(0,1)] l) as [x|] eqn:L0;[|discriminate].
    destruct (pure_ph t p _ _ E0) as [X U];split;[exact X|].
    destruct (consume_spec t p _ _ _ K L0) as [_ Q];destruct (consume_spec t p _ _ _ G R) as [_ D0].
    change (cfgAL 0 (sideOf t p l) (sideOf t p r)=uGoal true p ws (opaqueTail p)).
    cbn [snd] in Q,D0;rewrite Q,D0,U;reflexivity.
  - destruct (consume H16 l) as [x|] eqn:L0;[|discriminate].
    destruct (pure_ph t p _ _ E0) as [X U];split;[exact X|].
    destruct (consume_spec t p _ _ _ K L0) as [_ Q].
    change (cfgEL 3 7 (sideOf t p l) (rside p)=uGoal false p ws (opaqueTail p)).
    cbn [snd] in Q;rewrite Q,U;reflexivity.
Qed.
Lemma unfold_ok base p f ws : good p f -> unwind base f=Some ws -> forall x,
    valid ws /\ cfgEL 3 7 (atoms H16 x) (rside (port p f)) -[tm_mir]->* uGoal base p ws x.
Proof.
  intros G H x. set (q:=holeAt p x).
  assert (S:samePort q p) by (repeat split;reflexivity).
  pose proof (proj2 (same_good q p f S) G) as V.
  pose proof (same_port q p f S) as F. destruct F as [_ [_ [R _]]].
  set (origin:=physical 0 q (uSrc f)).
  assert (C: healthy q (uSrc f)) by (split;
    [change (ok q (pack H16 Hole));rewrite pack_pres;exact I|exact V]).
  eapply (hunt_ok (uSee base) (event true) 100000 (uSrc f)
    (fun s=>healthy q s /\ origin -[tm_mir]->* physical 0 q s)
    (fun ws=>valid ws /\ cfgEL 3 7 (atoms H16 x) (rside (port p f)) -[tm_mir]->* uGoal base p ws x));
    [split;[exact C|apply evstep_refl]| | |exact H].
  - intros s u [K A0] E;destruct (event_ok 0 q true _ _ K E) as [Y B];split;[exact Y|eapply ss_trans;eassumption].
  - intros s y [K A0] E;destruct (uSee_ok 0 q _ _ _ K E) as [Y B];split;[exact Y|].
    unfold origin in A0;rewrite uSrc_ph,R,B in A0.
    destruct base;exact A0.
Qed.
Definition aligned base f ws := eqPlain
  (if base:bool then put 2 1 (put 1 1 (spell true ws Hole)) else pack H8 (spell true ws Hole))
  (layerWord f (pack H8 Hole)).
Definition checkU base f := if Bool.eqb (hasOpen f) (negb base) then
  match unwind base f with Some ws=>aligned base f ws |None=>false end else false.
Definition lip base p y := if base:bool then encBlk 2 1 (encBlk 1 1 y) else lside p (atoms H8 y).
Lemma align_ok base p f ws : hasOpen f=negb base -> aligned base f ws=true -> forall x,
  lip base p (outlet (unpack ws) x)=lside (port p f) (atoms H8 x).
Proof.
  intros O A x;apply eqPlain_ok in A. set (q:=holeAt p x).
  assert (S:samePort q p) by (repeat split;reflexivity).
  destruct (same_port q p f S) as [_ [_ [_ L0]]].
  pose proof (layer_ph 0 q f (pack H8 Hole)) as H;rewrite O,pack_ok,L0,<-A in H.
  destruct base;cbn [negb lip] in *.
  - unfold put in H;rewrite br_ok,br_ok,spell_ph in H;exact (eq_sym H).
  - rewrite pack_ok,spell_ph in H;exact (eq_sym H).
Qed.
Lemma checkU_ok base p f : good p f -> checkU base f=true -> (if base then True else rescue p) -> rescue (port p f).
Proof.
  intros G;unfold checkU. destruct (Bool.eqb (hasOpen f) (negb base)) eqn:O;[|discriminate].
  apply Bool.eqb_prop in O. destruct (unwind base f) as [ws|] eqn:R;[|discriminate].
  intros A S xs l V. destruct (unfold_ok _ p _ _ G R (inlet xs (stop0 l))) as [Y B].
  assert (K:Forall (fun a=>send a=true) (unpack ws++xs)) by (apply Forall_app;split;assumption).
  pose proof (align_ok _ p _ _ O A (outlet xs (stop1 l))) as E.
  destruct base;cbn [uGoal lip] in *;rewrite <-inlet_app in B; rewrite <-E.
  - eapply ss_trans;[exact B|]. rewrite <-outlet_app. apply pure145,K.
  - eapply ss_trans;[exact B|]. rewrite <-outlet_app. apply S,K.
Qed.
End Unwind.

Module Gate.
Import Physical Tape Bits Digits Trips Machine Event Word Pure Unwind Sound.
Local Notation "'let?' x ':=' a 'in' b" := (match a with Some x=>b | None=>None end)
  (at level 200, x pattern, a at level 100, b at level 200, right associativity).
Definition boundary145 s := let? x:=consume [(1,2)] s in match x with Br z a k tl=>
  if 3<=?z then Some (put (z-3) a (tailBr z a k tl)) else None | _=>None end.
Lemma boundary_ok t p s e : ok p s -> boundary145 s=Some e ->
  ok p e /\ sideOf t p s=encBlk 1 2 (S0 >> S0 >> S0 >> sideOf t p e).
Proof.
  intro G;unfold boundary145;destruct (consume [(1,2)] s) as [v|] eqn:B;[|discriminate].
  destruct (consume_spec t p _ _ _ G B) as [K U]. destruct v as [| |z a k tl| |];try discriminate.
  destruct (N.leb_spec0 3 z) as [E|];[|discriminate]. intros [= <-].
  split;[unfold put;rewrite br_pres,tail_pres;exact K|].
  rewrite U,headBr;unfold put;rewrite br_ok,repBlk_1.
  cbn [atoms fold_right fst snd]. f_equal.
  replace z with (N.succ(N.succ(N.succ(z-3)))) at 1 by lia;now rewrite !blockS.
Qed.
(* Keep two terminal 11s for the turn; scan pure digits in RLE, not bits. *)
Fixpoint scan145 s : option (runs*Stack) := match s with
  | Br 1 a k tl=>if send a then match boundary145 tl with
    | Some e=>if (a=?1)&&(1<=?k) then Some ([(1,k-1)],e) else None
    | None=>let? (ws,e):=scan145 tl in Some ((a,N.succ k)::ws,e) end else None
  | _=>None end.
Lemma scan_ok t p s ws e : ok p s -> scan145 s=Some(ws,e) ->
  ok p e /\ valid ws /\ sideOf t p s=inlet (unpack ws) (stop0 (sideOf t p e)).
Proof.
  revert ws e;induction s as [| |z a k tl IH| |];cbn [scan145];try discriminate 2.
  destruct z as [|[z|z|]];try discriminate 2. destruct (send a) eqn:A0;[|discriminate 2].
  intros ws e K;change (ok p tl) in K;destruct (boundary145 tl) as [y|] eqn:B.
  - destruct ((a=?1)&&(1<=?k)) eqn:G;[|discriminate];intros [= <- <-].
    apply andb_true_iff in G as [G J];apply N.eqb_eq in G;subst a;apply N.leb_le in J.
    destruct (boundary_ok t p _ _ K B) as [Y E];split;[exact Y|];split.
    + apply cons_valid;[reflexivity|constructor].
    + change (repBlk 1 1 (N.succ k) (sideOf t p tl)=inlet (unpack [(1,k-1)]) (stop0 (sideOf t p y))).
      cbn [unpack flat_map];rewrite app_nil_r,inlet_rep,E. unfold stop0,pair11.
      replace (N.succ k) with ((k-1)+2) by lia. rewrite repBlk_add;reflexivity.
  - destruct (scan145 tl) as [[us r]|] eqn:R;[|discriminate]. intros [= <- <-].
    destruct (IH _ _ K eq_refl) as [Y [V U]]. split;[exact Y|];split;[apply cons_valid;assumption|].
    cbn [unpack flat_map sideOf];rewrite inlet_app,inlet_rep,U;reflexivity.
Qed.
Definition backTail e := pack [(1,1);(1,1);(4,2)] e.
Definition deep : nat := N.to_nat 2048.
Definition gate f l := let? m:=consume H16 l in let? (ws,e):=scan145 m in
  Some(freeze deep f (pack H8 (spell true ws (backTail e)))).
Definition exception s := match s with Exposed (HeadAt E L (3,l) (8,Frz (Open c a)))=>gate (Open c a) l|_=>None end.
Definition wide s := match exception s with Some _ as ans=>ans|None=>event true s end.
Local Opaque pack H16 H8 spell freeze deep.
Lemma gate_ok t p c a l u : rescue p -> good p (Open c a) -> ok p l -> gate (Open c a) l=Some u ->
  outcome t p (Exposed (estate 3 7 l (Frz (Open c a)))) u.
Proof.
  intros P G K;unfold gate;destruct (consume H16 l) as [m|] eqn:B;[|discriminate].
  destruct (scan145 m) as [[ws e]|] eqn:W;[|discriminate];intros [= <-].
  destruct (consume_spec t p _ _ _ K B) as [M V]. destruct (scan_ok t p _ _ _ M W) as [Y [X U]].
  set (l':=pack H8 (spell true ws (backTail e))).
  assert (J:ok p l') by (unfold l',backTail;rewrite pack_pres,spell_pres,pack_pres;exact Y).
  destruct (freeze_ok t p deep _ _ G J) as [F E];split;[exact F|].
  change (physical t p (Exposed (estate 3 7 l (Frz (Open c a)))) -[tm_mir]->* physical t p (freeze deep (Open c a) l')).
  rewrite <-E. change (cfgEL 3 7 (sideOf t p l) (rside p) -[tm_mir]->*
    cfgAL 0 (lside p (sideOf t p l')) (encBlk 0 2 (const S0))).
  unfold l',backTail;rewrite pack_ok,spell_ph,pack_ok,V,U. apply P,X.
Qed.
Local Opaque gate.
Lemma exception_ok t p s u : rescue p -> healthy p s -> exception s=Some u -> outcome t p s u.
Proof.
  destruct s as [[q d [h l] [j r]]|];[|discriminate 3];intros X [K G] H;unfold exception in H.
  repeat lazymatch type of H with
    | None=Some _ => discriminate H | gate _ _=Some _=>eapply gate_ok;eassumption
    | context[match ?v with _=>_ end]=>is_var v;destruct v end.
Qed.
Lemma wide_ok t p s u : rescue p -> healthy p s -> wide s=Some u -> outcome t p s u.
Proof. intros X G;unfold wide;destruct (exception s) eqn:E;
  [intros [= <-];eapply exception_ok;eassumption|apply event_ok,G]. Qed.
End Gate.

Module Compute.
Import Tape Bits Digits Walls Machine Word Unwind Gate.
Definition edge145:list Atom := flat_map (fun '(k,b)=>List.repeat (1,1) (N.to_nat k)++
  [if b:bool then (4,1) else (1,4)])
  [(1,false);(22,true);(1,true);(1,false);(1,false);(2,false);(1,false);
   (2,true);(1,true);(2,false);(1,false)].
Definition raisedTail := pack edge145 (W true 8000 1 (pack wtail Nil)).
Definition depart := release (Open 189 5) raisedTail.
Definition see145 s : option (F*N*N) := match s with Closed f l=>
  if andb (fcost f=?189) (far f=?5) then match consume edge145 l with Some (W true k v tl)=>
    match consume wtail tl with Some Nil=>Some (f,k,v)|_=>None end | _=>None end else None
  | _=>None end.
Definition first145 := hunt see145 (event true) 70000000 (start true).
Definition next145 := hunt see145 wide 190000000 depart.
Definition cert145 := match first145,next145 with Some(b,k,_),Some(s,j,_)=>
  andb (andb (8000<=?k) (8000<=?j)) (andb (checkU true b) (checkU false s))|_,_=>false end.
End Compute.

Module End145.
Import Physical Tape Bits Digits Walls Trips Machine Sound Event   Word Unwind Gate Compute.
Definition point145 p k := cfgAL 0 (lside p (atoms edge145 (wall true (N.succ k) (atoms wtail (const S0)))))
  (encBlk 0 2 (const S0)).
Definition safe145 p := good p (Open 189 5) /\ rescue p.
Definition live145 c := exists p k,safe145 p /\ 8000<=k /\ c=point145 p k.
Local Opaque pack H8 H16 edge145 wtail hunt.
Lemma see145_ok t p st f k v : healthy p st -> see145 st=Some (f,k,v) ->
  good p f /\ fcost f=189 /\ far f=5 /\ physical t p st=point145 (port p f) (k+v*t).
Proof.
  destruct st as [q|g s];[discriminate 2|]. intros [G K];unfold see145.
  destruct (Datatypes.andb (fcost g=?189) (far g=?5)) eqn:C;[|discriminate].
  apply andb_true_iff in C as [C A];apply N.eqb_eq in C,A.
  destruct (consume edge145 s) as [u|] eqn:B;[|discriminate];destruct (consume_spec t p _ _ _ K B) as [U T].
  destruct u as [| | |[|] j w r|];try discriminate.
  destruct (consume wtail r) as [x|] eqn:R;[|discriminate];destruct x;try discriminate.
  intros [= <- <- <-]. change (ok p r) in U;destruct (consume_spec t p _ _ _ U R) as [_ V].
  split;[exact G|];split;[exact C|];split;[exact A|].
  unfold point145;cbn [physical];rewrite T;cbn [sideOf];rewrite V.
  replace (N.succ j+w*t) with (N.succ(j+w*t)) by lia;reflexivity.
Qed.
Lemma hit145 t p next st n f k v :
  (forall x y,healthy p x -> next x=Some y -> outcome t p x y) ->
  healthy p st -> hunt see145 next n st=Some(f,k,v) -> good p f /\ fcost f=189 /\ far f=5 /\
  physical t p st -[tm_mir]->* point145 (port p f) (k+v*t).
Proof.
  intros N0 G;apply (hunt_ok see145 next n st
    (fun s=>healthy p s /\ physical t p st -[tm_mir]->* physical t p s)
    (fun '(f,k,v)=>good p f /\ fcost f=189 /\ far f=5 /\ physical t p st -[tm_mir]->* point145 (port p f) (k+v*t))).
  - split;[exact G|apply evstep_refl].
  - intros x y [K V] T;destruct (N0 _ _ K T) as [U R];split;[exact U|eapply ss_trans;eassumption].
  - intros x [[d j] w] [K R] V;destruct (see145_ok t p _ _ _ _ K V) as [D [C [A T]]].
    split;[exact D|];split;[exact C|];split;[exact A|];rewrite <-T;exact R.
Qed.
Lemma package145 p f : good p f -> fcost f=189 -> far f=5 -> good (port p f) (Open 189 5).
Proof. intros G C A;destruct (good_spec _ _ G) as [P [F R]];split;[exact P|split;congruence]. Qed.
Lemma reach145 b k v : first145=Some (b,k,v) -> checkU true b=true -> 8000<=k ->
  exists c,c0 -[tm_mir]->* c /\ live145 c.
Proof.
  intros R B K;set (p:=initPort true).
  destruct (hit145 0 p _ _ _ _ _ _ (event_ok 0 p true) (conj I I:healthy p (start true)) R)
    as [G [F [A J]]].
  exists (point145 (port p b) (k+v*0));split;[exact J|].
  exists (port p b),(k+v*0);split;[|split;[lia|reflexivity]].
  split;[eapply package145;eassumption|eapply (checkU_ok true);[exact G|exact B|exact I]].
Qed.
Lemma cycle145 b j v : next145=Some (b,j,v) -> checkU false b=true -> 8000<=j -> forall c,live145 c ->
  exists d,live145 d /\ c -[tm_mir]->+ d.
Proof.
  intros R B K c (p & k & [P X] & H & ->);set (t:=k-8000).
  assert (V:ok p raisedTail) by (unfold raisedTail;rewrite pack_pres;change (ok p (pack wtail Nil));rewrite pack_pres;exact I).
  destruct (release_ok t p _ _ P V) as [G S];change (healthy p depart) in G.
  destruct (hit145 t p _ _ _ _ _ _ (fun s y=>wide_ok t p s y X) G R) as [Y [F [A J]]].
  exists (point145 (port p b) (j+v*t));split.
  - exists (port p b),(j+v*t);split;[|split;[lia|reflexivity]].
    split;[eapply package145;eassumption|eapply (checkU_ok false);eassumption].
  - eapply progress_evstep_trans;[|exact J].
    change (cfgAL 0 (lside p (sideOf t p raisedTail)) (encBlk 0 2 (const S0)) -[tm_mir]->+ physical t p depart) in S.
    unfold raisedTail in S;rewrite pack_ok in S;cbn [sideOf] in S;rewrite pack_ok in S.
    unfold point145; replace (N.succ 8000+1*t) with (N.succ k) in S by (unfold t;lia);exact S.
Qed.
End End145.

Module Invariant.
Import Eqb. Local Open Scope N_scope. Local Open Scope bool_scope. Local Open Scope list_scope.
Import Physical Tape Bits Digits Walls Trips Machine Stop.
Definition family p k := cfgAL 0
  (lside p (atoms cycleHead (wall true (N.succ k) (atoms wtail (const S0)))))
  (encBlk 0 2 (const S0)).
Definition InLoop c := exists p k, portOK p /\ fee p=141 /\ guard p=5 /\ 2000<=k /\ c=family p k.
Lemma at_cycle_ok t p s : healthy p s -> acceptable s=true -> InLoop (physical t p s).
Proof.
  destruct s as [c|f l];[discriminate 2|]. intros [G K];unfold acceptable,atCycle.
  destruct (Datatypes.andb (fcost f=?141) (far f=?5)) eqn:J;[|discriminate].
  apply andb_true_iff in J as [J H];apply N.eqb_eq in J,H.
  destruct (consume cycleHead l) as [b|] eqn:B;[|discriminate].
  destruct (consume_spec t p _ _ _ K B) as [Bl Ul].
  destruct b as [| | |[|] k v tl|];try discriminate.
  destruct (consume wtail tl) as [u|] eqn:Z;[|discriminate];destruct u;try discriminate.
  change (ok p tl) in Bl. destruct (consume_spec t p _ _ _ Bl Z) as [_ Ut].
  intro I;apply N.leb_le in I. destruct (good_spec _ _ G) as [P [C A]].
  exists (port p f),(k+v*t);split;[exact P|];split;[congruence|];split;[congruence|];split;[lia|].
  cbn [physical];unfold family. rewrite Ul. cbn [sideOf]. rewrite Ut.
  replace (N.succ k+v*t) with (N.succ (k+v*t)) by lia; reflexivity.
Qed.
Definition Reaches c := exists d, c -[tm_mir]->* d /\ InLoop d.
Lemma found_ok t p c s n :
  (forall x y, healthy p x -> event false x=Some y ->
      healthy p y /\ physical t p x -[tm_mir]->* physical t p y) ->
  healthy p s -> c -[tm_mir]->* physical t p s -> found n s=true -> Reaches c.
Proof.
  intros S G K. unfold found.
  pose proof (@N_iter_until_spec _ _ until (inl s) n
    (fun x=>healthy p x /\ c -[tm_mir]->* physical t p x)
    (fun b=>b=true -> Reaches c)) as T.
  assert (I:forall x, healthy p x /\ c -[tm_mir]->* physical t p x ->
      match until x with inl y=>healthy p y /\ c -[tm_mir]->* physical t p y
      | inr b=>b=true -> Reaches c end).
  { intros x [V R]. unfold until. destruct (acceptable x) eqn:B.
    - intros _. exists (physical t p x);split;[exact R|eapply at_cycle_ok;eassumption].
    - destruct (event false x) as [y|] eqn:E;[|discriminate].
      destruct (S _ _ V E) as [Y J];split;[exact Y|eapply ss_trans;eassumption]. }
  specialize (T I (conj G K)). destruct (N_iter_until until (inl s) n) as [a|[]];try discriminate;trivial.
Qed.
Lemma seed_ok p k : portOK p -> fee p=141 -> guard p=5 -> healthy p (seed k 1).
Proof. intros P C A; split;[exact (conj P (conj C A))|].
  change (ok p (pack cycleHead (W true k 1 (pack wtail Nil)))).
  rewrite pack_pres;change (ok p (pack wtail Nil));rewrite pack_pres;exact I.
Qed.
Lemma seed_ph p k : 2000<=k -> physical (k-2000) p (seed 2000 1)=family p k.
Proof. intro H; cbn [seed physical port];rewrite pack_ok;cbn [sideOf];rewrite pack_ok.
  unfold family;replace (N.succ 2000+1*(k-2000)) with (N.succ k) by lia;reflexivity.
Qed.
End Invariant.

Module Cycle.
Import Stop.
Example symbolic_cycle : found 15000000 openSeed=true.
Proof. native_check_eq. Qed.
End Cycle.

Module End143.
Import Physical Tape Bits Digits Walls Trips Machine Stop   Sound Event Invariant Cycle.
Lemma advances c : InLoop c -> exists d, InLoop d /\ c -[tm_mir]->+ d.
Proof.
  intros (p & k & P & C & A0 & J & ->). set (t:=k-2000).
  destruct (seed_ok p 2000 P C A0) as [G R].
  destruct (release_ok t p _ _ G R) as [V U].
  change (healthy p openSeed) in V.
  change (physical t p (seed 2000 1) -[tm_mir]->+ physical t p openSeed) in U.
  destruct (found_ok t p _ openSeed _ (event_ok t p false) V (evstep_refl _ _) symbolic_cycle)
    as [d [K I]]. exists d;split;[exact I|].
  unfold t in U;rewrite seed_ph in U by assumption. eapply progress_evstep_trans; eassumption.
Qed.
Lemma enters : found 425000000 (start false)=true ->
    Reaches ((const S0) <{{E}} (const S0)).
Proof. apply (found_ok 0 (initPort false) _ (start false) _ (event_ok 0 (initPort false) false));
  [split;exact I|apply evstep_refl]. Qed.
End End143.
End BECPorts.

Module TM145.
Import BECPorts.Physical BECPorts.Compute BECPorts.End145.
Definition tm := Eval compute in (TM_from_str "1RB0LB_1RC0LD_0LA1RD_1LC1LE_1LF0RE_1LD---").
Lemma checked_nonhalt : cert145=true -> ~halts tm c0.
Proof.
  unfold cert145;destruct first145 as [[[f k] v]|] eqn:B;[|discriminate];
    destruct next145 as [[[g j] w]|] eqn:C;[|discriminate].
  rewrite !Bool.andb_true_iff;intros [[K J] [X Y]];apply N.leb_le in K,J.
  destruct (reach145 _ _ _ B X K) as [c [H G]].
  change (~halts tm_mir c0);eapply multistep_nonhalt;[exact H|].
  exact (progress_nonhalt tm_mir live145 c (cycle145 _ _ _ C Y J) G).
Qed.
Theorem nonhalt : ~halts tm c0.
Proof. apply checked_nonhalt. native_check_eq. Qed.
End TM145.

Module TM143.
Import BECPorts.Physical BECPorts.Machine BECPorts.Stop BECPorts.Invariant BECPorts.End143.
Definition tm := Eval compute in (TM_from_str "1RB0LA_1RC---_1RD1RA_0RE1LC_1LF0RF_1LD0RC").
Definition permQ (q:Q) := match q with A=>E|B=>BusyCoq.BB62.F|C=>D|D=>C|E=>A|BusyCoq.BB62.F=>B end.
Definition mirrorCfg (c:Q*tape) : Q*tape := let '(q,(l,s,r)):=c in (permQ q,(r,s,l)).
Lemma mirror_step c d : c -[tm_mir]-> d -> mirrorCfg c -[tm]-> mirrorCfg d.
Proof. intro H;inversion H;subst;destruct q,s;cbv [tm_mir] in H0;try discriminate;
  inversion H0;subst;unfold mirrorCfg,move_left,move_right,permQ;
  first [apply step_left;reflexivity|apply step_right;reflexivity]. Qed.
Lemma mirror_steps c d : c -[tm_mir]->* d -> mirrorCfg c -[tm]->* mirrorCfg d.
Proof. induction 1;[constructor|eapply evstep_step;[apply mirror_step|];eassumption]. Qed.
Lemma mirror_progress c d : c -[tm_mir]->+ d -> mirrorCfg c -[tm]->+ mirrorCfg d.
Proof. induction 1;[apply progress_base,mirror_step|eapply progress_step;[apply mirror_step|]];eassumption. Qed.
Lemma checked_nonhalt : found 425000000 (start false)=true -> ~halts tm c0.
Proof.
  intro H;destruct (enters H) as [d [K I]];clear H. apply mirror_steps in K.
  change (c0 -[tm]->* mirrorCfg d) in K. eapply multistep_nonhalt;[exact K|].
  apply (progress_nonhalt tm (fun e=>exists u,InLoop u /\ e=mirrorCfg u)).
  - intros e (u & J & ->). destruct (advances _ J) as [w [V U]].
    exists (mirrorCfg w);split;[exists w;split;[exact V|reflexivity]|exact (mirror_progress u w U)].
  - exists d;split;[exact I|reflexivity].
Qed.
Theorem nonhalt : ~halts tm c0.
Proof. apply checked_nonhalt. native_check_eq. Qed.
End TM143.
