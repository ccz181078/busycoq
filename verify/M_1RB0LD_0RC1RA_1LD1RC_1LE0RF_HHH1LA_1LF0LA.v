(* Bouncer with a 51-cell right crystal and a 3-cell left crystal. *)
From BusyCoq Require Import Individual62 ES_v3 Longitudinal Helper.
Require Import List String NArith Lia.
Import ListNotations.
Import Eqb.
Open Scope list.
Open Scope sym.

Module TM1.
Definition tm := Eval compute in (TM_from_str "1RB0LD_0RC1RA_1LD1RC_1LE0RF_---1LA_1LF0LA").
Notation H q := (q,@nil Sym).

Definition word (d : nat) (b : bool) := [1]^^(1+d) ++ [0]^^(if b then 2 else 1).
Definition w (ds : list nat) := flat_map (fun n => word (Nat.div2 n) (Nat.odd n)) ds.
Definition RC := w [4;2;17;2;6;3;9;6;2;8].
Definition RP := w [4;2;16;3;6;2;15;6;2;8;4;2;16;3;6;2;15;6;2;14].
Definition RET := w [4;2;24;2;12;6;3;9;6;2;8].
Definition OUT := [1;1;0;1;1;1;1;1;0;1;1;0;1;1;0;0;1;1;0].
Definition LI := [1;1;0].
Definition LE := [1;0].
Definition LD := w [1%nat;2;4;2;17;2;6;3;9;6;2;8].
Notation RW n := (RC^^n *> RP *> 0inf).
Notation LW n := ([1;1;0]^^n *> [1;0] *> 0inf).

Lemma left_E n : sideRLs (flip tm) [(H E,H C)] (LW (1+n)) ([1;0] *> LW (1+n)).
Proof. es' n. Qed.

Lemma left_F n : sideRLs (flip tm) [(H F,H C)] (LW (1+n)) ([1] *> LW (2+n)).
Proof. es' n. Qed.

Lemma right_C n : sideRLs tm [(H C,H F)] (RET *> RW n) (OUT *> RW (1+n)).
Proof. es' n. Qed.

Lemma left_A n : sideRLs (flip tm) [(H A,H C)] (LW (2+n)) ([1;1;1;1] *> LW (2+n)).
Proof. es' n. Qed.

Record strip := strip_at { cells : list Sym; copies : N }.
Definition view a p e s := cells s *> p^^(N.to_nat (copies s) + a) *> e.

Definition put p b s :=
  if eqb (b :: cells s) p then strip_at [] (N.succ (copies s))
  else strip_at (b :: cells s) (copies s).

Definition get p s :=
  match cells s with
  | b :: bs => Some (b, strip_at bs (copies s))
  | [] =>
    match copies s, p with
    | Npos n, b :: bs => Some (b, strip_at bs (Pos.pred_N n))
    | _, _ => None
    end
  end.

Lemma put_spec a p e s b : view a p e (put p b s) = b >> view a p e s.
Proof.
  destruct s as [u n]; unfold put, view; cbn [cells copies].
  destruct (eqb_spec (b::u) p) as [<- | H]; cbn [cells copies]; [| reflexivity].
  rewrite N2Nat.inj_succ. cbn [Nat.add lpow].
  rewrite Str_app_assoc. reflexivity.
Qed.

Lemma get_spec a p e s b s' :
  get p s = Some (b,s') -> view a p e s = b >> view a p e s'.
Proof.
  destruct s as [[|x xs] [|n]], p; cbn [get cells copies]; intros H; try discriminate H;
  inversion H; subst; clear H; try reflexivity.
  pose proof (N2Nat.inj_succ (Pos.pred_N n)) as E.
  rewrite N.succ_pos_pred in E.
  unfold view; cbn [cells copies].
  rewrite E. cbn [Nat.add lpow]. rewrite Str_app_assoc. reflexivity.
Qed.

Record config := at_ { ls : strip; rs : strip; st : Q; dr : dir }.
Definition left a l := view a LI (LE *> 0inf) l.
Definition right b r := view b RC (RP *> 0inf) r.
Definition state a b x := left a (ls x) {{{ (st x, @nil Sym, dr x) }}} right b (rs x).

Definition raw x :=
  let '(at_ l r q d) := x in
  match d with
  | L =>
    match get LI l with
    | Some (c,l') =>
      match tm (q,c) with
      | Some (s,L,q') => Some (at_ l' (put RC s r) q' L)
      | Some (s,R,q') => Some (at_ (put LI s l') r q' R)
      | None => None
      end
    | None => None
    end
  | R =>
    match get RC r with
    | Some (c,r') =>
      match tm (q,c) with
      | Some (s,L,q') => Some (at_ l (put RC s r') q' L)
      | Some (s,R,q') => Some (at_ (put LI s l) r' q' R)
      | None => None
      end
    | None => None
    end
  end.

Lemma raw_spec a b x y : raw x = Some y -> state a b x -[ tm ]->+ state a b y.
Proof.
  destruct x as [l r q []]; cbn [raw].
  - destruct (get LI l) as [[s l']|] eqn:E; [|congruence].
    destruct (tm (q,s)) as [[[t d] q']|] eqn:T; [|congruence].
    destruct d; intros Ht; inversion Ht; subst;
    unfold state, left, right; cbn [ls rs st dr to_DH_config Str_app];
    rewrite (get_spec a _ (LE *> 0inf) _ _ _ E), put_spec.
    all: eapply progress_intro; [first [eapply step_left; exact T | eapply step_right; exact T] | apply evstep_refl].
  - destruct (get RC r) as [[s r']|] eqn:E; [|congruence].
    destruct (tm (q,s)) as [[[t d] q']|] eqn:T; [|congruence].
    destruct d; intros Ht; inversion Ht; subst;
    unfold state, left, right; cbn [ls rs st dr to_DH_config Str_app];
    rewrite (get_spec b _ (RP *> 0inf) _ _ _ E), put_spec.
    all: eapply progress_intro; [first [eapply step_left; exact T | eapply step_right; exact T] | apply evstep_refl].
Qed.

(* Use the pointwise inverse of flip, not equality of functions. *)
Lemma back_step x y :
  x -[ flip tm ]-> y -> flip_conf x -[ tm ]-> flip_conf y.
Proof.
  intro Hs. inverts Hs as T.
  all: unfold flip in T;
    destruct (tm (q, s)) as [[[t []] z]|] eqn:U; try discriminate;
    injection T as <- <-; solve [apply step_left; exact U | apply step_right; exact U].
Qed.

Lemma back_progress x y :
  x -[ flip tm ]->+ y -> flip_conf x -[ tm ]->+ flip_conf y.
Proof. induction 1; eauto using back_step. Qed.

Lemma left_call h h' l l' :
  sideRLs (flip tm) [(H h,H h')] l l' ->
  forall r, l <{{h}} r -[ tm ]->+ l' {{h'}}> r.
Proof.
  intros Hs r.
  pose proof (sideRLs_1 _ _ _ _ _ Hs r) as P.
  change (r {{h}}> l -[ flip tm ]->+ r <{{h'}} l') in P.
  exact (back_progress _ _ P).
Qed.

Definition lturn q (n:N) : option strip :=
  if (n =? 0)%N then None else
  match q with
  | E => Some (strip_at [1;0] n)
  | F => Some (strip_at [1] (N.succ n))
  | A => if (2 <=? n)%N then Some (strip_at [1;1;1;1] n) else None
  | _ => None
  end.

Lemma lturn_spec a b n q r l :
  lturn q n = Some l ->
  state a b (at_ (strip_at [] n) r q L) -[ tm ]->+ state a b (at_ l r C R).
Proof.
  unfold lturn. destruct (n =? 0)%N eqn:T; [discriminate|].
  apply N.eqb_neq in T.
  assert (P : 1 <= N.to_nat n + a) by lia.
  Ltac unfold_left := unfold state, left, view;
    cbn [ls rs st dr cells copies to_DH_config Str_app].
  destruct q; try discriminate.
  - destruct (2 <=? n)%N eqn:H; [|discriminate].
    apply N.leb_le in H.
    injection 1 as <-. unfold_left.
    replace (N.to_nat n + a) with (2+(N.to_nat n + a - 2)) by lia.
    exact (left_call _ _ _ _ (left_A (N.to_nat n + a - 2)) (right b r)).
  - injection 1 as <-. unfold_left.
    replace (N.to_nat n + a) with (1+(N.to_nat n + a - 1)) by lia.
    exact (left_call _ _ _ _ (left_E (N.to_nat n + a - 1)) (right b r)).
  - injection 1 as <-. unfold_left.
    rewrite N2Nat.inj_succ.
    replace (N.to_nat n + a) with (1+(N.to_nat n + a - 1)) by lia.
    replace (S (N.to_nat n) + a) with (2+(N.to_nat n + a - 1)) by lia.
    exact (left_call _ _ _ _ (left_F (N.to_nat n + a - 1)) (right b r)).
Qed.

Definition jump x :=
  let '(at_ l r q d) := x in
  match d with
  | L =>
    match l with
    | strip_at [] n =>
      match lturn q n with Some l' => Some (at_ l' r C R) | None => None end
    | _ => None
    end
  | R =>
    match q with
    | C => if eqb (cells r) RET then Some (at_ l (strip_at OUT (N.succ (copies r))) F L) else None
    | _ => None
    end
  end.

Lemma jump_spec a b x y : jump x = Some y -> state a b x -[ tm ]->+ state a b y.
Proof.
  destruct x as [l [r n] q []]; cbn [jump].
  - destruct l as [[|s l] m]; [|discriminate].
    destruct (lturn q m) eqn:E; [|discriminate].
    injection 1 as <-; now apply lturn_spec.
  - destruct q; try discriminate; cbn [cells copies].
    destruct (eqb_spec r RET) as [-> | ]; [|discriminate].
    injection 1 as <-.
    unfold state, right, view; cbn [ls rs st dr cells copies to_DH_config Str_app].
    rewrite N2Nat.inj_succ.
    exact (sideRLs_1 _ _ _ _ _ (right_C (N.to_nat n + b)) (left a l)).
Qed.

Definition next x :=
  match jump x with Some y => Some y | None => raw x end.

Lemma next_spec a b x y : next x = Some y -> state a b x -[ tm ]->+ state a b y.
Proof.
  unfold next; destruct (jump x) eqn:E.
  - injection 1 as <-; now apply jump_spec.
  - apply raw_spec.
Qed.

Definition run k x :=
  N.iter k (fun x => match x with Some y => next y | None => None end) (Some x).

Lemma run_spec a b k x y : run k x = Some y -> state a b x -[ tm ]->* state a b y.
Proof.
  revert y; induction k using N.peano_ind; intros y.
  - injection 1 as <-; apply evstep_refl.
  - unfold run at 1; rewrite N.iter_succ; fold (run k x).
    destruct (run k x) as [z|] eqn:E; [|discriminate].
    intros H; eapply evstep_trans; [apply IHk; reflexivity|].
    eapply progress_evstep, next_spec; exact H.
Qed.

Lemma run_plus_spec a b k x y :
  run (N.succ k) x = Some y -> state a b x -[ tm ]->+ state a b y.
Proof.
  unfold run at 1; rewrite N.iter_succ; fold (run k x).
  destruct (run k x) as [z|] eqn:E; [|discriminate].
  intros H; eapply evstep_progress_trans; [eapply run_spec; exact E|eapply next_spec; exact H].
Qed.

Definition u ds := flat_map (fun d => word d false) ds.
Definition trim (l:list Sym) := firstn (List.length l-3) l.
Definition x0 :=
  at_ (strip_at (trim (u [1;1;2;2;1;5;3;3;1;4;5;5;2;3;18;6]%nat)) 7)
      (strip_at (firstn 6 LD) 6) E L.
Definition defect :=
  0 :: trim (skipn 14 (u [1;1;2;2;6;6;3;4;7;1;1;2;1;1;7;1;1;6;3;5;5;3;1;4;6]%nat)).
Definition checkpoint m k := at_ (strip_at defect m) (strip_at OUT k) F L.
Definition mu := checkpoint 2846 57831.
Definition nu := checkpoint 17350 362375.

Lemma init_raw : c0 -[ tm ]->* state 0 0 x0.
Proof.
  eapply without_counter.
  eapply multistep_c_spec with (n:=N.to_nat 228432).
  vm_compute; repeat rewrite <- const_unfold; reflexivity.
Qed.

Definition cycle n := state (N.to_nat (14504*n)) (N.to_nat (304544*n)) mu.

Lemma cycle_shift n :
  state (N.to_nat (14504*n)) (N.to_nat (304544*n)) nu = cycle (N.succ n).
Proof.
  unfold cycle, state, mu, nu, checkpoint, left, right, view.
  cbn [ls rs st dr cells copies to_DH_config].
  rewrite <- !N2Nat.inj_add.
  rewrite !N.mul_succ_r.
  replace (17350 + 14504*n)%N with (2846 + (14504*n + 14504))%N by lia.
  replace (362375 + 304544*n)%N with (57831 + (304544*n + 304544))%N by lia.
  reflexivity.
Qed.

Lemma init_cert : run 429027282 x0 = Some mu.
Proof. native_check_eq. Qed.

Lemma cycle_cert : run 2262112746 mu = Some nu.
Proof. native_check_eq. Qed.

Theorem nonhalt: ~halts tm c0.
Proof.
  eapply multistep_nonhalt with (c':=cycle 0).
  - eapply evstep_trans; [apply init_raw|].
    eapply run_spec, init_cert.
  - eapply (progress_nonhalt_simple tm N cycle 0%N).
    intro n. exists (N.succ n).
    rewrite <- cycle_shift.
    apply (run_plus_spec _ _ 2262112745), cycle_cert.
Qed.

Print Assumptions nonhalt.
End TM1.
