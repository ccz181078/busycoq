From Coq Require Import List String NArith.
From BusyCoq Require Import Individual33 Helper.
Import ListNotations.
Local Open Scope string_scope.
Local Close Scope sym_scope.
Set Default Goal Selector "!".

Module I := Individual33.Individual33.Enumerate.Permute.Flip.Compute.TM.
Module Cfg := Individual33.Individual33.Enumerate.Permute.Flip.Compute.

Module WilyCoyote.

Definition tm531 := Eval compute in (TM_from_str "1RB2LA1LA_2LA0RA2RC_---0LC2RA").
Definition tm532 := Eval compute in (TM_from_str "1RB2LA1LA_2LA0RA2RC_---1RB2RA").

(* In the short execution, the only entry to C writes 2 and moves right. *)
Definition ready (c : Q * tape) : Prop :=
  let '(q,(l,_,_)) := c in q = C -> hd l = S2.

Local Lemma tick c : ready c ->
  match I.step_c tm532 c with
  | Some c' => I.progress tm531 c c' /\ I.progress tm532 c c' /\ ready c'
  | None => I.halts tm531 c /\ I.halts tm532 c
  end.
Proof.
  intros H; destruct c as [q [[l s] r]]. destruct q,s; cbn [I.step_c tm532].
  all: try solve [split; apply I.halted_halts; reflexivity].
  all: try solve [split; [apply I.progress_base, I.step_c_spec; reflexivity|];
    split; [apply I.progress_base, I.step_c_spec; reflexivity|];
    intros E; try discriminate E; reflexivity].
  (* C1 -> C2 -> A0 -> B takes the place of C1 -> B. *)
  destruct l as [a l]. specialize (H eq_refl). cbn in H. subst a.
  split.
  - eapply I.progress_step; [eapply I.step_left; reflexivity|].
    eapply I.progress_step; [eapply I.step_right; reflexivity|].
    apply I.progress_base, I.step_right. reflexivity.
  - split; [apply I.progress_base, I.step_c_spec; reflexivity|discriminate].
Qed.

Theorem eqv : I.halts tm531 I.c0 <-> I.halts tm532 I.c0.
Proof.
  transitivity (iter_halts (I.step_c tm532) I.c0); [|symmetry].
  all: eapply I.halts_iff with (C:=fun c => c) (P:=ready);
    [intros c H; pose proof (tick c H) as T; destruct (I.step_c tm532 c); tauto
    | cbn; discriminate].
Qed.

End WilyCoyote.

Module RelabelledPair.

Definition tm153 := Eval compute in (TM_from_str "1RB0LB0RC_2LC2LA1RA_1RA1LC---").
Definition tm758 := Eval compute in (TM_from_str "1RB2LC1RC_2LC---2RB_2LA0LB0RA").

Definition next tm (c : Q * Cfg.ctape) :=
  match Cfg.cstep tm c with
  | inleft (exist _ c' _) => Some c'
  | inright _ => None
  end.

Local Lemma next_spec tm c :
  match next tm c with
  | Some c' => I.step tm (Cfg.lift c) (Cfg.lift c')
  | None => I.halted tm (Cfg.lift c)
  end.
Proof. unfold next. now destruct (Cfg.cstep tm c) as [[c' S]|H]. Qed.

Definition mirror_rename (c : Q * Cfg.ctape) : Q * Cfg.ctape :=
  let '(q,(l,s,r)) := c in
  let f s := match s with S0 => S0 | S1 => S2 | S2 => S1 end in
  (match q with A => C | B => A | C => B end, (List.map f r, f s, List.map f l)).

Local Lemma mirror_rename_step c :
  next tm758 (mirror_rename c) = option_map mirror_rename (next tm153 c).
Proof. destruct c as [q [[l s] r]]. destruct q,s,l,r; reflexivity. Qed.

Local Lemma mirror_rename_halts c :
  I.halts tm153 (Cfg.lift c) <-> I.halts tm758 (Cfg.lift (mirror_rename c)).
Proof.
  transitivity (iter_halts (next tm153) c).
  - eapply I.halts_iff with (P:=fun _ => True); [|exact Logic.I].
    intros x _. pose proof (next_spec tm153 x) as H.
    destruct (next tm153 x); eauto using I.progress_base, I.halted_halts.
  - symmetry. eapply I.halts_iff with (C:=fun x => Cfg.lift (mirror_rename x))
      (P:=fun _ => True); [|exact Logic.I].
    intros x _. pose proof (next_spec tm758 (mirror_rename x)) as H.
    rewrite mirror_rename_step in H. destruct (next tm153 x); cbn in H;
      eauto using I.progress_base, I.halted_halts.
Qed.

Local Definition advance tm oc := match oc with Some c => next tm c | None => None end.

Definition run tm n := N.iter n (advance tm) (Some Cfg.starting).

Local Lemma run_spec tm n c : run tm n = Some c -> I.evstep tm I.c0 (Cfg.lift c).
Proof.
  unfold run. rewrite N2Nat.inj_iter. revert c.
  generalize (N.to_nat n) as k. induction k as [|k IH]; intros c E.
  - inversion E. apply I.evstep_refl.
  - change (advance tm (Nat.iter k (advance tm) (Some Cfg.starting)) = Some c) in E.
    destruct (Nat.iter k (advance tm) (Some Cfg.starting)) as [b|] eqn:B; [|discriminate].
    change (next tm b = Some c) in E.
    pose proof (next_spec tm b) as S. rewrite E in S.
    eapply I.evstep_trans; [now apply IH|].
    eapply I.evstep_step; [exact S|apply I.evstep_refl].
Qed.

Local Definition meeting :=
  match run tm153 1790901%N, run tm758 1841608%N with
  | Some x, Some y => if Cfg.eqb (mirror_rename x) y then true else false
  | _, _ => false
  end.

Local Lemma meeting_ok : meeting = true.
Proof. native_check_eq. Qed.

Local Opaque run.

Theorem eqv : I.halts tm153 I.c0 <-> I.halts tm758 I.c0.
Proof.
  pose proof meeting_ok as M. unfold meeting in M.
  destruct (run tm153 1790901%N) as [x|] eqn:X; [|discriminate].
  destruct (run tm758 1841608%N) as [y|] eqn:Y; [|discriminate].
  destruct (Cfg.eqb (mirror_rename x) y) as [E|E]; [|discriminate].
  rewrite (I.halts_evstep_iff _ _ _ (run_spec _ _ _ X)),
    (I.halts_evstep_iff _ _ _ (run_spec _ _ _ Y)), <- E.
  apply mirror_rename_halts.
Qed.
End RelabelledPair.
