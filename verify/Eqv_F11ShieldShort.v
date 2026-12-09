(* A compact reworking of PR #142 (fractal-geometry-explorer). *)
From BusyCoq Require Import Individual62 ES_v3.
Require Import List String Bool.
Import ListNotations.
Local Open Scope sym.
Module F11Shield.
Definition tm := Eval compute in (TM_from_str "1RB---_0RC0RF_0RD0RA_1RE0LB_1LF0LE_1RC0LE").
Definition tm' := Eval compute in (TM_from_str "1RB0RA_1LC0RA_0LF0LD_1LE---_0LC0LB_1LA0RE").

Definition ren (q : Q) : Q :=
  match q with
  | A => D | B => E | C => C | D => F | E => A | F => B
  end.

Ltac compare_tables :=
  split;
  [intros q s H; destruct q, s; cbv in H |- *; congruence
  |intros q s w d q' H; destruct q, s; cbv in H |- *; inversion H; subst; reflexivity].
Lemma partner_perm : Perm (flip tm) tm' ren.
Proof. compare_tables. Qed.

(* Use a pointwise permutation to undo mirroring without funext. *)
Lemma flip_flip_perm : Perm (flip (flip tm)) tm (fun q => q).
Proof. compare_tables. Qed.
Definition mf := flip tm.

(* A regular prefix is one free bit followed by one of four words.
   The exceptional prefix (a0001) occurs only with an even marked tail. *)
Inductive Prefix := P0101 | P1001 | P1011 | P1101.
Inductive Ending := Bare | EvenMark | OddMark.
Inductive Shape := regular (a : Sym) (p : Prefix) (e : Ending) | exceptional (a : Sym).
Definition shapes :=
  flat_map (fun a => exceptional a ::
    flat_map (fun p => map (regular a p) [Bare; EvenMark; OddMark])
      [P0101; P1001; P1011; P1101]) [0;1].
Lemma shapes_all e : In e shapes.
Proof. destruct e as [[] [] [] | []]; cbv [shapes flat_map map app In]; tauto. Qed.

Definition parts e : list Sym * Ending :=
  match e with
  | exceptional a => ([a;0;0;0;1],EvenMark)
  | regular a p z => (a :: match p with
      | P0101 => [0;1;0;1] | P1001 => [1;0;0;1]
      | P1011 => [1;0;1;1] | P1101 => [1;1;0;1]
      end,z)
  end.
Definition block : list Sym := [0;1;0;1].
Definition word (b:bool) (e:Shape) :=
  let '(u,z) := parts e in
  u ++ [0;1]^^(if b then 6 else 2) ++
  match z with
  | Bare => [0;0;1;0;1] | EvenMark => [0;1;1;0;1;0;1] | OddMark => [0;1;1;0;1]
  end.
Definition tape b e n := word b e *> block^^n *> 0inf.
Definition repr b e k := vside_app_seg (word b e)
  (vside_app_seg (block^^k) (vside_app block "x"%string vside_0inf)).

Lemma repr_spec b e k n :
  to_side (fun _ => n) (fun _ => 0inf) (repr b e k) = tape b e (k+n).
Proof. unfold repr, tape. rewrite !vside_app_seg_spec. cbn [to_side]. now rewrite lpow_add'. Qed.

(* The search only proposes symbolically certified returns. *)
Definition candidates := flat_map (fun e =>
  flat_map (fun k => map (fun p => (e,k,p)) [A;B;C;D;E;F]) [0%nat;1%nat]) shapes.
Definition cert b e q p g k :=
  vsideRL_es mf (q,[]) (p,[]) (repr b e 0) (repr b g k) 200 "r"%string.
Definition accepts e q '(g,k,p) := cert false e q p g k && cert true e q p g k.
Definition visit e q := find (accepts e q) candidates.
Definition check e q := if visit e q then true else false.
Lemma checked : forallb (fun e => check e B && check e E && check e F) shapes = true.
Proof. vm_compute. reflexivity. Qed.

Lemma check_of e q : (q=B \/ q=E \/ q=F) -> check e q = true.
Proof.
  intros Hq. pose proof checked as H.
  apply forallb_forall with (x:=e) in H; [|apply shapes_all].
  rewrite !andb_true_iff in H. destruct Hq as [-> | [-> | ->]]; tauto.
Qed.
Lemma decode_visit b e g k q p : cert b e q p g k = true ->
  forall n L, L {{q}}> tape b e n -[mf]->+ L <{{p}} tape b g (k+n).
Proof.
  unfold cert. intros Hv n L.
  apply (vsideRL_es_spec mf (fun _=>n) (fun _=>0inf)) in Hv.
  rewrite !repr_spec in Hv. exact (Hv L).
Qed.
Local Opaque cert.
Lemma visit_spec e q b : (q=B \/ q=E \/ q=F) ->
  match visit e q with
  | Some (g,k,p) => forall n L, L {{q}}> tape b e n -[mf]->+ L <{{p}} tape b g (k+n)
  | None => False
  end.
Proof.
  intros Hq. pose proof (check_of e q Hq) as H.
  unfold check, visit in *. destruct (find (accepts e q) candidates) as [[[g k] p]|] eqn:E; [|discriminate].
  apply find_some in E as [_ HC]. unfold accepts in HC. apply andb_true_iff in HC.
  destruct b; apply decode_visit; tauto.
Qed.
Local Opaque visit.

(* Right visits are single steps over an already checked shield. *)
Inductive Frame := frame (s:Q) (l:side) (r:list Sym) (e:Shape) (n:nat).
Definition decode b '(frame s l r e n) := l <{{s}} (r *> tape b e n).
Definition next '(frame q l r e n) :=
  match l with a >> l =>
    match mf (q,a) with
    | None => None
    | Some (w,L,p) => Some (frame p l (w::r) e n)
    | Some (w,R,p) =>
        match r with
        | a::r => Some (frame p (a>>w>>l) r e n)
        | [] => option_map (fun '(e',k,q') => frame q' (w>>l) [] e' (k+n)) (visit e p)
        end
    end
  end.
Lemma right_moves q a w p : mf (q,a) = Some (w,R,p) -> p=B \/ p=E \/ p=F.
Proof. destruct q,a; cbv; intros H; inversion H; subst; auto. Qed.
Lemma spec b c :
  match next c with
  | Some c' => decode b c -[mf]->+ decode b c'
  | None => halts mf (decode b c)
  end.
Proof.
  destruct c as [q [a l] r e n]; cbn [next decode].
  destruct (mf (q,a)) as [[[w []] p]|] eqn:E.
  - eapply progress_intro; [eapply step_left; exact E|apply evstep_refl].
  - destruct r as [|a' r].
    + pose proof (visit_spec e p b (right_moves _ _ _ _ E)) as Hv.
      destruct (visit e p) as [[[g k] s]|]; [|contradiction].
      cbn [decode].
      eapply evstep_progress_trans; [eapply evstep_step; [eapply step_right; exact E|apply evstep_refl]|apply Hv].
    + eapply progress_intro; [eapply step_right; exact E|apply evstep_refl].
  - apply halted_halts. exact E.
Qed.

Definition initial_shape := regular 0 P1011 EvenMark.
Definition init := frame F ([1;1;0;1] *> 0inf) [] initial_shape 0.
Lemma seed (b:bool) : (if b then A else E);; tape0 -[mf]->* decode b init.
Proof.
  apply (cconfig_evstep_dec_spec mf ([], [], S0, if b then A else E)
    ([1;0;1],word b initial_shape,S1,F) 200). destruct b; vm_compute; reflexivity.
Qed.
Lemma model (b:bool) :
  halts mf ((if b then A else E);; tape0) <-> iter_halts next init.
Proof.
  rewrite (halts_evstep_iff _ _ _ (seed b)).
  apply (halts_iff _ _ init next (decode b) (fun _ => True)); [|trivial].
  intros c _. specialize (spec b c). destruct (next c); tauto.
Qed.

Lemma eqv : halts tm c0 <-> halts tm' c0.
Proof.
  assert (HA : halts tm c0 <-> halts mf c0).
  { split; intro H; apply flip_halts in H; [exact H|].
    exact (perm_halts _ _ _ A tape0 flip_flip_perm H). }
  rewrite HA, (model true).
  replace c0 with (ren E;; tape0) by reflexivity.
  rewrite <- (model false). split; intro H.
  - exact (perm_halts _ _ _ E tape0 partner_perm H).
  - exact (perm_halts' _ _ _ E tape0 partner_perm H).
Qed.
End F11Shield.
Print Assumptions F11Shield.eqv.
