(* BB6 #64598. Cycle from BusyCoq PR #168 (SerbianKnifeFight).
   As in Bouncer_v1, absorb complete words into an inductive left tape. *)
From BusyCoq Require Import Individual62.
From Coq Require Import String List NArith.
Import Eqb BoundedConfig.

Module M64598.
Definition tm := Eval compute in (TM_from_str "1RB0LD_1RC0RD_1LA0RC_1RE1LB_1LF0LA_---0LE").
Notation "c -->* d" := (c -[tm]->* d) (at level 40).
Notation "c -->+ d" := (c -[tm]->+ d) (at level 40).
Notation u := <[1;1;1;1;1;1;1;0;1].
Notation v := <[1;1;1;0;1;1;0;1;1;0;1].
Notation x := [0;0;1;0;1;1;0;1;1].
Notation y := [0;1;1;0;1;1;0;1;0;1;1].
Notation b := [1;0;0;0;1;0;0;1;0;0;1].
Notation "l |> r" := (l <* <[1;1;1;0;0] {{C}}> r) (at level 30).

Inductive LC : side -> Prop :=
| base : LC (0inf <* v)
| add_u l : LC l -> LC (l <* u)
| add_v l : LC l -> LC (l <* v).

Lemma bounce l : LC l ->
  (forall r, l <{{A}} r -->* l |> r) /\
  (forall r, l <{{B}} b *> r -->* l |> y *> r).
Proof.
  intros H. induction H as [|l H [a c]|l H [a c]]; split; intro r;
    repeat (es; er; try follow).
Qed.

Lemma take_u l r : l |> x *> r -->+ l <* u |> r.
Proof. er. Qed.
Lemma take_v l r : l |> y *> r -->+ l <* v |> r.
Proof. er. Qed.

Notation seed := [0;0;1;0;0;1;0;0;1;0;1;1;0;1;0;1;1;0;0;1;0;1].
Lemma init : c0 -->* 0inf <* v |> seed *> 0inf.
Proof. esx. Qed.

(* Leave six words on the right; otherwise a local excursion may
   cross the cut before the long sweep. *)
Fixpoint room n w :=
  match n with
  | O => true
  | S k => match skip_prefix_list x w with
           | Some z => room k z
           | None => match skip_prefix_list y w with
                     | Some z => room k z | None => false end
           end
  end.

Definition start w := Build_T <[1;1;1;0;0] w C R.
Definition fuel := Nat.pow 2 16.
Definition sweep w :=
  match steps1 tm fuel (start w) with
  | Some (Build_T z [] A L,true) => Some z
  | Some (Build_T z [] B L,true) => skip_prefix_list b z &&& (fun t => Some (y ++ t)%list)
  | _ => None
  end.

Definition move w :=
  if room 7 w then
    match skip_prefix_list x w with Some z => Some z | None => skip_prefix_list y w end
  else sweep w.

Definition covers (w:list Sym) c := exists l r, LC l /\ c = (l |> w *> r).
Definition sound (f:list Sym -> option (list Sym)) :=
  forall w z, f w = Some z ->
  forall c, covers w c -> exists d, covers z d /\ c -->+ d.

Lemma move_ok : sound move.
Proof.
  intros w z e c (l&r&h&->). unfold move in e.
  destruct (room 7 w).
  - destruct (skip_prefix_list x w) as [t|] eqn:g.
    + inverts e. apply skip_prefix_list_spec in g. subst.
      rewrite Str_app_assoc. eexists; split; [|apply take_u].
      do 2 eexists; split; [constructor; eassumption|reflexivity].
    + apply skip_prefix_list_spec in e. subst.
      rewrite Str_app_assoc. eexists; split; [|apply take_v].
      do 2 eexists; split; [constructor; eassumption|reflexivity].
  - pose proof (steps1_spec tm fuel (start w)) as p.
    unfold sweep in e.
    destruct (steps1 _ _ _) as [[[t [|s t'] q d] a]|]; try discriminate.
    destruct a,q,d; try discriminate.
    + inverts e. eexists; split.
      * exists l,r. auto.
      * follow10 (p l r). apply (proj1 (bounce l h)).
    + unfold if_Some in e. destruct (skip_prefix_list b t) as [k|] eqn:g; inverts e.
      apply skip_prefix_list_spec in g. subst.
      eexists; split.
      * exists l,r. auto.
      * follow10 (p l r). cbn [to_config]. rewrite !Str_app_assoc.
        apply (proj2 (bounce l h)).
Qed.

Definition run n w := Pos.iter (fun t => t &&& move) (Some w) n.
Lemma run_ok n : sound (run n).
Proof.
  induction n as [|n ih] using Pos.peano_ind; [exact move_ok|].
  intros w z h c a. unfold run in h. rewrite Pos.iter_succ in h.
  destruct (Pos.iter _ _ n) as [t|] eqn:e; [|discriminate].
  destruct (ih _ _ e _ a) as (d&hd&p).
  destruct (move_ok _ _ h _ hd) as (f&hf&q).
  exists f; split; [assumption|eapply progress_trans; eassumption].
Qed.

Lemma clip k w c : covers w c -> covers (firstn k w) c.
Proof.
  intros (l&r&h&->). exists l, (skipn k w *> r).
  split; [assumption|rewrite <- Str_app_assoc,firstn_skipn; reflexivity].
Qed.

Definition input := Str_firstn 512 (seed *> 0inf).
Definition check n m :=
  match run n input with
  | None => false
  | Some w => let z := firstn 512 w in
              match run m z with
              | None => false
              | Some t => eqb (firstn 512 t) z
              end
  end.

Lemma criterion n m : check n m = true -> ~halts tm c0.
Proof.
  unfold check. destruct (run n input) as [w|] eqn:g; [|discriminate].
  destruct (run m (firstn 512 w)) as [t|] eqn:e; [|discriminate].
  destruct (eqb_spec (firstn 512 t) (firstn 512 w)) as [same|]; [intros _|discriminate].
  assert (h : covers input (0inf <* v |> seed *> 0inf)).
  { exists (0inf <* v), (Str_nth_tl 512 (seed *> 0inf)).
    split; [constructor|unfold input; now rewrite <-Str_firstn_spec]. }
  destruct (run_ok n _ _ g _ h) as (d&hd&p).
  eapply multistep_nonhalt; [follow init; apply progress_evstep; exact p|].
  apply progress_nonhalt with (P:=covers (firstn 512 w)); [|apply clip; exact hd].
  intros c a. destruct (run_ok m _ _ e c a) as (f&hf&q).
  exists f; split; [rewrite <-same; apply clip|]; assumption.
Qed.

(* Counts include transfers to LC: 4050000 + 2031823 up to the cut,
   then 3263202 + 1637706 for the period. *)
Theorem nonhalt : ~halts tm c0.
Proof.
  apply (criterion 6081823 4900908).
  native_check_eq.
Qed.
End M64598.
