From Coq Require Import List String.
From BusyCoq Require Import Individual62 Enumerate62Proof.
Import ListNotations Enumerate62Proof.Enumerate62Proof.
Local Close Scope sym_scope.
Set Default Goal Selector "!".

Definition Known := subtree_known.
Definition Covers := Forall Known.
Definition Dec (m:TM) := halts m c0 \/ ~halts m c0.
Definition holes m := U.P.holes states symbols m.

Lemma same_tree (m n:TM) : (forall h, m h = n h) -> Known m -> Known n.
Proof.
  intros E H u Hu. apply H. intro h. rewrite E. apply Hu.
Qed.

Lemma same_halt (m n:TM) : (forall h, m h = n h) -> (halts m c0 <-> halts n c0).
Proof.
  intro e. split; intros [k [[q [[l s] r]] [R H]]]; exists k,(q,(l,s,r)); split.
  - eapply child_multistep; [|exact R]. intros h. right. symmetry. apply e.
  - unfold halted in *. now rewrite <- e.
  - eapply child_multistep; [|exact R]. intros h. right. apply e.
  - unfold halted in *. now rewrite e.
Qed.

Definition canon (m:TM) :=
  match m (A,S0) with
  | Some (_,L,_) => TM_from_str (TM_to_str (flip m))
  | _ => m
  end.
Lemma mirror (m:TM) : halts (canon m) c0 <-> halts m c0.
Proof.
  unfold canon. destruct (m (A,S0)) as [[[s []] q]|]; try reflexivity.
  rewrite (same_halt _ _ (decode_encode (flip m))), !halts_agree. symmetry. apply U.P.flip_blank_iff.
Qed.

Lemma no {m} (H : ~halts m c0) : ~halts (canon m) c0.
Proof. now rewrite mirror. Qed.
Lemma yes {m} (H : halts m c0) : Dec (canon m).
Proof. left. now rewrite mirror. Qed.
Lemma at_slot {m h} (H:halts_at_trans m c0 h) : Dec (canon m).
Proof. apply yes. destruct H as [n H]. inversion H; subst. exists n. eexists. split; eassumption. Qed.
Lemma root {m} (H:Known m) : Dec m.
Proof. apply H. intro. now right. Qed.

Lemma change_dir {m n} (H : halts m c0 <-> halts n c0) :
  halts (canon m) c0 <-> halts (canon n) c0.
Proof. now rewrite !mirror. Qed.
Lemma pass {m n} (H : halts m c0 <-> halts n c0) : Dec (canon n) -> Dec (canon m).
Proof. unfold Dec. now rewrite (change_dir H). Qed.
Lemma pass_no {m n} (H : halts m c0 <-> halts n c0) : ~halts (canon n) c0 -> ~halts (canon m) c0.
Proof. now rewrite (change_dir H). Qed.

Lemma forever {m} (H:~halts m c0) : Known m.
Proof. intros u Hu. right. exact (child_nonhalt u m c0 Hu H). Qed.
Lemma one {m} (D:Dec m) (E:holes m=1) : Known m.
Proof.
  destruct D as [D|D]; [|now apply forever].
  apply halts_agree in D as (n & [q [[l s] r]] & Hr & Hh).
  intros u Hu. rewrite (halts_agree u).
  apply (U.P.expand_last states symbols states_complete symbols_complete
    states_nodup symbols_nodup m (q,s) E); [|exact Hu].
  exists n. exact (G.halts_at_intro m G.c0 n q l s r Hr Hh).
Qed.

Definition add {m l} (H:Known m) (K:Covers l) : Covers (m::l) := Forall_cons m H K.
Definition nilC : Covers [] := Forall_nil _.

Lemma flip_tree m : Known (flip m) -> Known m.
Proof.
  intros H u C. destruct (H (flip u)) as [D|D].
  - intro a. unfold flip. destruct (C a) as [E|E]; rewrite E; auto.
  - left. rewrite halts_agree, (U.P.flip_blank_iff u A). now apply halts_agree.
  - right. rewrite halts_agree, (U.P.flip_blank_iff u A), <- halts_agree. exact D.
Qed.

Definition renamed (m:TM) (f g:Q->Q) : TM := fun '(q,s) =>
  match m (g q,s) with Some (x,d,r) => Some (x,d,f r) | _ => None end.

Lemma join_tree (m n:TM) (f g:Q->Q) q t :
  (forall x,g (f x)=x) -> (forall h, renamed m f g h=n h) ->
  evstep m c0 (q,t) -> evstep n c0 (f q,t) -> Known n -> Known m.
Proof.
  intros inv eq X Y K u C.
  assert (J:is_child_of (renamed u f g) n).
  { intros [a b]. rewrite <- eq. unfold renamed.
    destruct (C (g a,b)) as [e|e]; rewrite e; auto. }
  assert (P:Perm u (renamed u f g) f).
  { split; [intros a b e|intros a b x d r e]; unfold renamed; now rewrite inv,e. }
  assert (L:halts u c0 <-> halts (renamed u f g) c0).
  { rewrite (halts_evstep_iff _ _ _ (child_evstep _ _ _ _ C X)),
            (halts_evstep_iff _ _ _ (child_evstep _ _ _ _ J Y)).
    split; [apply (perm_halts _ _ _ q t P)|apply (perm_halts' _ _ _ q t P)]. }
  rewrite L. exact (K _ J).
Qed.

Lemma expand_root {m h} (H:halts_at_trans m c0 h)
    (children:forall y, Known (TM_from_str (TM_to_str (U.P.update m h y)))) : Known m.
Proof.
  intros u Hu. destruct (u h) as [y|] eqn:E.
  - apply (same_tree _ _ (decode_encode _) (children y)).
    now apply (U.P.child_update_count m u h y).
  - left. destruct H as [n H]. inversion H; subst. exists n. eexists.
    split; [eapply child_multistep; eauto|exact E].
Qed.

Lemma cover_append a b : Covers a -> Covers b -> Covers (a ++ b).
Proof. intros A B. apply Forall_app. now split. Qed.
Print Assumptions join_tree.
Print Assumptions mirror.
