(* Machine 726, part 2d: from the window invariant, every run has at most 21 ones. *)
From BusyCoq Require Import Individual62.
From Coq Require Import String Lia List Bool Arith PeanoNat.
From BusyCoq Require Import BB6TailRuns BB6TailWindows BB6TailWindowsSound BB6TailClaims.
Import ListNotations.
Import M726 I726 S726 C726.
Close Scope sym.
Local Open Scope nat_scope.

Module B726.

Definition symok (s : rsym) : bool := match s with R r => r <=? 21 | _ => true end.
Definition chkA (A : tr) : bool := forallb (forallb symok) (tkeys 4 A).
Definition chkZ (Z : tr) : bool :=
  forallb (fun k => match k with
                    | [_; _; _; R p; _; _; _; _; _] => p <=? 21
                    | _ => true
                    end) (tkeys 9 Z).

Section Good.
Variables A Z : tr.
Hypothesis HC : closed A Z = true.
Hypothesis HA : chkA A = true.
Hypothesis HZ : chkZ Z = true.

Lemma win_ok a b c d : inA A a b c d = true -> forallb symok [a; b; c; d] = true.
Proof.
  intro H. unfold chkA in HA. rewrite forallb_forall in HA. apply HA.
  apply tkeys_complete; [reflexivity | exact H].
Qed.

Lemma wd_allok : forall w, Wd A w -> 4 <= length w -> forallb symok w = true.
Proof.
  induction w as [|a w IH]; intros Hw Hl; [cbn in Hl; lia|].
  destruct w as [|b [|c [|d w]]]; try (cbn in Hl; lia).
  pose proof (win_ok _ _ _ _ (Wd_head _ _ _ _ _ _ Hw)) as H. cbn in H.
  repeat (apply andb_true_iff in H; destruct H as [? H]).
  destruct w as [|e w].
  - cbn. repeat (apply andb_true_iff; split); auto.
  - cbn [forallb]. apply andb_true_iff. split; [assumption|].
    apply IH; [exact (Wd_tail _ _ _ Hw) | cbn; lia].
Qed.

Lemma allok_runs rs : forallb symok (map R rs) = true -> Forall (fun x => x <= 21) rs.
Proof.
  induction rs as [|r rs IH]; cbn; intro H; [constructor|].
  apply andb_true_iff in H. destruct H as [H1 H2]. constructor; [apply Nat.leb_le, H1 | auto].
Qed.

Lemma allok_rev w : forallb symok (rev w) = true -> forallb symok w = true.
Proof.
  intro H. rewrite forallb_forall in *. intros x Hx. apply H. apply in_rev. rewrite rev_involutive. exact Hx.
Qed.

Lemma lsyms_bnd ls : Wd A (rev (lsyms ls)) -> Forall (fun x => x <= 21) ls.
Proof.
  intro H. destruct ls as [|r ls]; [constructor|].
  apply allok_runs. assert (Ha : forallb symok (lsyms (r :: ls)) = true).
  { apply allok_rev. apply wd_allok; [exact H|]. rewrite length_rev. unfold lsyms. rewrite length_app. cbn. lia. }
  unfold lsyms in Ha. rewrite forallb_app in Ha. apply andb_true_iff in Ha. tauto.
Qed.

Definition Good (c : rc) : Prop := (exists f, I1 A Z c f) /\ J c.

Lemma Good_step c c' : Good c -> rstep c = Some c' -> Good c'.
Proof.
  intros [[f HI] HJ] E. destruct (inv1_step A Z HC c f c' HJ HI E) as [HJ' HI'].
  split; [exists (fstep c); exact HI' | exact HJ'].
Qed.

Lemma Good_J c : Good c -> Jn c.
Proof. intros [_ H]. destruct c; exact H. Qed.

Lemma Good_bnd c : Good c -> Bnd c.
Proof.
  intros [[f HI] _]. destruct c as [ls qs n|p ls qs n]; cbn [I1 Bnd] in *.
  - assert (Ha : forallb symok (rev (lsyms ls) ++ rsyms qs) = true).
    { apply wd_allok; [exact HI|]. rewrite length_app, length_rev. unfold lsyms, rsyms.
      rewrite !length_app. cbn. lia. }
    rewrite forallb_app in Ha. apply andb_true_iff in Ha. destruct Ha as [Ha1 Ha2]. split.
    + apply allok_runs. apply allok_rev in Ha1. unfold lsyms in Ha1.
      rewrite forallb_app in Ha1. apply andb_true_iff in Ha1. tauto.
    + apply allok_runs. unfold rsyms in Ha2. rewrite forallb_app in Ha2. apply andb_true_iff in Ha2. tauto.
  - destruct HI as (o3 & o2 & o1 & X & i1 & i2 & i3 & Hl & HL & HS & HR). split; [|split].
    + unfold chkZ in HZ. rewrite forallb_forall in HZ.
      specialize (HZ (stkey o1 o2 o3 p f (fst (cur_rest qs)) i1 i2 i3)).
      apply Nat.leb_le. apply HZ. apply tkeys_complete; [reflexivity | exact HS].
    + apply lsyms_bnd, HL.
    + destruct qs as [|q qs]; [constructor|]. cbn [tl]. cbn [cur_rest snd] in HR.
      assert (Ha : forallb symok ([i1; i2; i3] ++ rsyms qs) = true).
      { apply wd_allok; [exact HR|]. unfold rsyms. rewrite !length_app. cbn. lia. }
      rewrite forallb_app in Ha. apply andb_true_iff in Ha. destruct Ha as [_ Ha].
      apply allok_runs. unfold rsyms in Ha. rewrite forallb_app in Ha. apply andb_true_iff in Ha. tauto.
Qed.

End Good.
End B726.
