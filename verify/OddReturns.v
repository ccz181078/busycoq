(* An induction over 140 returns to the blank left boundary.
   A digit is a positive run of ones followed by one or two zeros.
   See tail_step for the unbounded right tail, m_fold for the growing
   internal block and check for the symbolic return calculation.
   The finite approach uses the same rules with packed odd runs. *)
From BusyCoq Require Import Individual62 ES_v3.
Require Import ZifyNat Lia String List PeanoNat Bool.
Open Scope sym_scope.

Definition tm := Eval compute in (TM_from_str "1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB1RE").
Local Notation "c -->* c'" := (c -[ tm ]->* c') (at level 40).
Local Notation "c -->+ c'" := (c -[ tm ]->+ c') (at level 40).
Local Notation O1 := [1].
Local Notation O2 := [1;1].
Local Notation Y := [0;1].

Definition edge n v := O1^^n *> 0inf <{{B}} O2 *> v.
Definition scan l v := [1] *> l {{A}}> [0] *> v.

Lemma init : c0 -->* edge 5 0inf.
Proof. unfold edge. esx. Qed.

Lemma even_scan l n v :
  scan l (O2^^n *> [0] *> v) -->+ l <{{B}} O2^^n *> [0;0;1] *> v.
Proof. unfold scan. es' n & l v. Qed.

Lemma odd_scan l n v :
  scan l (O2^^n *> [1;0] *> v) -->+
  [1;0;1;1] *> Y^^n *> l {{A}}> v.
Proof. unfold scan. es' n & l v. Qed.

Inductive kind := BB | FF | II.
Definition tag q l n v :=
  let r := O2^^n *> [0;0] *> v in
  match q with
  | BB => l <{{B}} r
  | FF => l <{{F}} [0;1;1] *> r
  | II => [1;0] *> l {{A}}> [0;1;1] *> r
  end.
Definition start l n v := O1^^n *> l <{{B}} O2 *> v.

Lemma yB l n v : tag BB (Y *> l) n v -->+ tag BB l (1+n) v.
Proof. unfold tag. esx. Qed.
Lemma yF l n v : tag FF (Y *> l) n v -->+ tag II l n v.
Proof. unfold tag. esx. Qed.
Lemma yI l n v : tag II (Y *> l) n v -->+ tag FF l (1+n) ([1;0] *> v).
Proof. unfold tag. es' n & l v. Qed.
Lemma zB l n v : tag BB ([0;0;1] *> l) n v -->+ tag FF l n v.
Proof. unfold tag. esx. Qed.
Lemma xB l n v : tag BB (O1 *> l) (1+n) v -->+ tag BB l 0 (O1 *> O2^^n *> [0;0] *> v).
Proof. unfold tag. esx. Qed.
Lemma xF l n v : tag FF (O1 *> l) n v -->+ start (Y *> l) (2+n*2) v.
Proof.
  unfold tag, start. rewrite lpow_add, lpow_mul.
  change (O1^^2) with O2.
  rewrite Str_app_assoc. es' n & l v.
Qed.
Lemma xI l n v : tag II (O1 *> l) n v -->+ tag BB l (2+n) ([1;0] *> v).
Proof. unfold tag. es' n & l v. Qed.

Lemma x0 l v : tag BB (O1 *> l) 0 v -->+ scan ([0] *> l) v.
Proof. unfold tag, scan. esx. Qed.
Lemma start_X l n v :
  start l (2+n) v -->+ scan ([0] *> O1^^n *> l) (O1 *> v).
Proof. unfold start, scan. esx. Qed.
Lemma close_edge n v :
  tag BB 0inf n v -->+ edge (3+n*2) v.
Proof.
  unfold tag, edge. rewrite lpow_add, lpow_mul.
  change (O1^^2) with O2. rewrite Str_app_assoc.
  es' n & v.
Qed.

Local Notation J := [0;1;1].
Lemma scan_blank l : scan l 0inf -->+ tag BB l 0 (O1 *> 0inf).
Proof. unfold scan, tag. esx. Qed.
Lemma double_digit l n v :
  scan l (O2^^n *> [1;0;0] *> v) -->+ scan (J *> Y^^n *> l) v.
Proof. apply (odd_scan l n ([0] *> v)). Qed.
Lemma single_double l n m v :
  scan l (O2^^n *> [1;0] *> O1^^m *> [0;0] *> v) -->+
  start (J *> Y^^n *> l) (1+m) v.
Proof. unfold scan, start. es' n m & l v. Qed.
Lemma single_single l n m v :
  scan l (O2^^n *> [1;0] *> O1^^m *> [0] *> v) -->+
  scan (O1^^m *> J *> Y^^n *> l) v.
Proof. unfold scan. es' n m & l v. Qed.

(* J applied to a scan.  The output index is half the even carry. *)
Definition M v i w := forall l, scan (J *> l) v -->+ tag BB l i w.
Definition dig n v := O2^^n *> [1;0;0] *> v.
Definition ell v := [1;0] *> v.
Definition two v := [1;1;0;0] *> v.
Definition ds k := [1;0;0]^^k *> 0inf.

Lemma ysB n l i w : tag BB (Y^^n *> l) i w -->* tag BB l (n+i) w.
Proof.
  revert i. induction n; intro i.
  - apply evstep_refl.
  - change (tag BB (Y *> Y^^n *> l) i w -->* tag BB l (S n+i) w).
    follow100 yB. replace (S n+i) with (n+(1+i)) by lia. apply IHn.
Qed.

Lemma odd_return n v i w (H : M v i w) l :
  scan l (dig n v) -->+ tag BB l (n+i) w.
Proof. follow11 (double_digit l n v). follow10 H. apply ysB. Qed.

Lemma m_odd n v i w (H : M v i w) : M (dig n v) 0 (dig (n+i) w).
Proof.
  intro l. follow11 (odd_return n v i w H).
  follow11 (yB (O1 *> l)). unfold dig.
  change ([1;0;0] *> w) with (1 >> [0;0] *> w).
  rewrite lpow_rotate. apply xB.
Qed.

Lemma m_blank : M 0inf 0 (ds 2).
Proof.
  intro l. follow11 scan_blank. follow11 (yB (O1 *> l)).
  replace (ds 2) with ([1;0;0;1] *> 0inf) by (unfold ds; solve_const0_eq).
  apply xB.
Qed.

Lemma m_d k : M (ds k) 0 (ds (2+k)).
Proof.
  induction k.
  - apply m_blank.
  - apply (m_odd 0 _ _ _ IHk).
Qed.

Lemma m_two v : M (two v) 0 (dig 1 (ell v)).
Proof. intro l. unfold scan, tag, two, dig, ell. esx. Qed.

Lemma m_ld1 : M (ell (ds 1)) 3 (ell (ell (ds 1))).
Proof. intro l. unfold scan, tag, ell, ds. esx. Qed.
Lemma m_ld2 : M (ell (ds 2)) 0 (dig 1 (dig 1 (ds 1))).
Proof. intro l. unfold scan, tag, dig, ell, ds. esx. Qed.
Lemma m_ld3 v : M (ell (dig 0 (dig 0 (dig 0 v)))) 0 (dig 1 (dig 1 (two v))).
Proof. intro l. unfold scan, tag, dig, ell, two. esx. Qed.

Lemma r_d l k : scan l (ds (S k)) -->+ tag BB l 0 (ds (2+k)).
Proof. apply (odd_return 0 _ _ _ (m_d k)). Qed.

Lemma m_lld_finish l v :
  tag BB ([0] *> J *> J *> l) 0 (dig 0 v) -->+ tag BB l 3 (ell (ell v)).
Proof. unfold tag, dig, ell. esx. Qed.

Lemma m_lld k : M (ell (ell (ds (S k)))) 3 (ell (ell (ds (2+k)))).
Proof.
  intro l. follow11 (single_single (J *> l) 0 1 (ds (S k))).
  follow11 (r_d (O1 *> J *> J *> l) k). follow11 (x0 (J *> J *> l)).
  follow11 (r_d ([0] *> J *> J *> l) (S k)). apply (m_lld_finish l (ds (2+k))).
Qed.

(* Nonempty right ends, closed under any number of applications of M. *)
Inductive Tail : Stream sym -> Prop :=
| one_odd n : Tail (dig n 0inf)
| more_odd n v : Tail v -> Tail (dig n v)
| end_two k : Tail (two (ds k))
| end_L k : Tail (dig 1 (ell (ds (S k))))
| end_LL n k : Tail (dig n (ell (ell (ds (S k))))).

Lemma tail_step v : Tail v -> exists w, M v 0 w /\ Tail w.
Proof.
  induction 1 as [n|n v H (w & Hm & Hw)|[|k]|[|[|k]]|n k].
  - eexists. split; [apply (m_odd _ _ _ _ m_blank)|].
    apply more_odd. apply (more_odd 0 (ds 1)). apply (one_odd 0).
  - eexists. split; [apply (m_odd _ _ _ _ Hm)|now apply more_odd].
  - eexists. split; [apply m_two|].
    apply more_odd. replace (ell (ds 0)) with (dig 0 0inf)
      by (unfold dig, ell, ds; solve_const0_eq). apply one_odd.
  - eexists. split; [apply m_two|apply end_L].
  - eexists. split; [apply (m_odd _ _ _ _ m_ld1)|apply (end_LL _ 0)].
  - eexists. split; [apply (m_odd _ _ _ _ m_ld2)|].
    do 3 apply more_odd. apply (one_odd 0).
  - eexists. split; [apply (m_odd 1 _ _ _ (m_ld3 (ds k)))|].
    do 3 apply more_odd. apply end_two.
  - eexists. split; [apply (m_odd _ _ _ _ (m_lld k))|apply (end_LL _ (S k))].
Qed.

(* The one fold needed when the variable run is not scanned as odds. *)
Definition short v := dig 0 (dig 0 (dig 1 v)).
Definition grp v := dig 3 (dig 4 (short v)).
Definition cut v := ell (dig 4 (short v)).
Fixpoint copies k v := match k with O => v | S j => grp (copies j v) end.

Lemma m_fold v u (H : M (cut v) 0 (short u)) :
  M (cut (grp v)) 0 (short (grp u)).
Proof.
  intro l.
  eapply progress_trans with (c':=scan (J *> Y^^4 *> J *> Y^^3 *> J *> Y *> J^^3 *> l) (cut v)).
  - unfold scan, cut, grp, short, dig, ell. es' & l v.
  - follow11 H. unfold tag, grp, short, dig. esx.
Qed.

Lemma m_copies k v u (H : M (cut v) 0 (short u)) :
  M (cut (copies k v)) 0 (short (copies k u)).
Proof. induction k; [assumption|now apply m_fold]. Qed.

Lemma m_skip k v u (H : M v 0 u) : M (copies k v) 0 (copies k u).
Proof.
  induction k; [assumption|].
  simpl copies. unfold grp, short.
  do 5 apply m_odd with (i:=O). assumption.
Qed.

(* Leading odd digits are one block, with its last digit kept separately:
   only that digit can receive a carry from the right.  Concatenating two
   blocks costs a single node. *)
Inductive tree := nilT | join (a:tree) (x:nat) (b:tree).
Fixpoint pull a x b :=
  match a with
  | nilT => (x,b)
  | join l y r => pull l y (join r x b)
  end.

Fixpoint paint p v :=
  match p with
  | nilT => v
  | join a x b => paint a (dig x (paint b v))
  end.

Lemma pull_spec a x b v :
  let '(y,t) := pull a x b in
  paint (join a x b) v = dig y (paint t v).
Proof. revert x b. induction a; intros; [reflexivity|apply IHa1]. Qed.

Lemma m_tree p v u (H : M v 0 u) : M (paint p v) 0 (paint p u).
Proof.
  revert v u H. induction p as [|a I n b IIb]; intros; [assumption|].
  - simpl. apply I. rewrite (plus_n_O n) at 2.
    apply m_odd. now apply IIb.
Qed.

Lemma m_block p n v i w (H : M v i w) :
  M (paint p (dig n v)) 0 (paint p (dig (n+i) w)).
Proof. apply m_tree. now apply m_odd. Qed.

Open Scope sym_scope.

(* Keep the odd runs packed for the initial computation; use singleton
   blocks in the symbolic period to expose the cut immediately before Gap. *)
Inductive word :=
| blank | hole | Gap (v:word)
| odd (p:tree) (n:nat) (v:word)
| even (n:nat) (v:word)
| single (b:bool) (n:nat) (v:word).

Local Notation od := (odd nilT).
Definition L v := match v with blank => od 0 blank | _ => single true 0 v end.
Definition hd p n v :=
  match p with
  | nilT => od n v
  | join a x b => let '(y,q) := pull a x b in od y (odd q n v)
  end.
Definition unpack v := match v with odd p n u => hd p n u | _ => v end.

Section Semantics.
Variable k : nat.
Variable t : Stream sym.
Fixpoint tape v :=
  match v with
  | blank => 0inf
  | hole => t
  | Gap u => copies k (tape u)
  | odd p n u => paint p (dig n (tape u))
  | even n u => O2^^n *> [0;0] *> tape u
  | single b n u => O2^^n *> (if b then [1;0] else [0]) *> tape u
  end.

Lemma tape_L v : tape (L v) = ell (tape v).
Proof. destruct v; try reflexivity. simpl. unfold dig, ell. solve_const0_eq. Qed.
Lemma tape_unpack v : tape (unpack v) = tape v.
Proof.
  destruct v as [| | |[|a x b] n u| |]; try reflexivity.
  pose proof (pull_spec a x b (dig n (tape u))) as H.
  unfold unpack, hd. destruct (pull a x b). symmetry. exact H.
Qed.
End Semantics.

Section Solver.
Variable pack : bool.
Definition push p n v :=
  if pack then match v with
               | odd a m w => odd (join p n a) m w
               | _ => odd p n v
               end
  else odd p n v.
Definition inc v :=
  match unpack v with
  | blank => Some (od 0 blank)
  | even n u => Some (push nilT n u)
  | odd _ n u => Some (even (S n) u)
  | single true n u => Some (single false (S n) u)
  | single false n u => Some (single true n u)
  | _ => None
  end.

Lemma tape_push k t p n v :
  tape k t (push p n v) = paint p (dig n (tape k t v)).
Proof. unfold push. destruct pack, v; reflexivity. Qed.

Lemma ones n v : 1 >> O2^^n *> v = O2^^n *> 1 >> v.
Proof. symmetry. apply lpow_rotate. Qed.

Lemma tape_inc k t v u : inc v = Some u ->
  tape k t u = O1 *> tape k t v.
Proof.
  unfold inc. rewrite <- (tape_unpack k t v) at 1.
  destruct v as [| | |[|a x b] i v|i v|[] i v]; unfold unpack, hd;
    try destruct (pull a x b); intro E; inversion E; subst;
    try rewrite tape_push; simpl; unfold dig; simpl;
    try solve [solve_const0_eq]; try reflexivity;
    repeat rewrite <- ones; reflexivity.
Qed.

Inductive result := ret (q:kind) (n:nat) (v:word).
Definition send a :=
  match a with
  | ret BB i v => ret BB (S i) v
  | ret FF i v => ret II i v
  | ret II i v => ret FF (S i) (L v)
  end.
Fixpoint sends n a := match n with O => a | S i => sends i (send a) end.

Inductive job :=
| Read (v:word)
| Pass (v:word)
| Cross (a:result)
| Walk (cap:bool) (m:nat) (a:result)
| Back (cap:bool) (m:nat) (v:word).
Definition solver := job -> option result.
Definition fresh (f:solver) cap m v :=
  match inc v with Some u => f (Back cap m u) | None => None end.

Definition walk1 (f:solver) (cap:bool) m a :=
  match m with
  | O => if cap then match a with ret BB _ _ => Some a | _ => None end
         else Some (send a)
  | S j =>
    match a with
    | ret BB O w => f (Back cap j w)
    | _ => match f (Cross a) with Some b => f (Walk cap j b) | None => None end
    end
  end.

Definition back1 (f:solver) (cap:bool) m v :=
  match f (Read v) with
  | None => None
  | Some a =>
    match m with
    | S j => f (Walk cap j (send a))
    | O => match a with
           | ret BB n w => if cap then Some a else Some (ret FF n w)
           | _ => None
           end
    end
  end.

Definition cross1 (f:solver) a :=
  match a with
  | ret BB (S i) v => Some (ret BB 0 (push nilT i v))
  | ret FF i v => fresh f false (i*2) v
  | ret II i v => Some (ret BB (2+i) (L v))
  | _ => None
  end.

Definition after_X (f:solver) n a :=
  match a with
  | Some b => match f (Cross b) with
              | Some c => Some (sends n c) | _ => None end
  | _ => None
  end.
Definition after_S (f:solver) n v :=
  after_X f n
    match unpack v with
    | odd _ j u => fresh f false (j*2) u
    | even (S j) u => fresh f false (1+j*2) u
    | single b j u =>
        match f (Read u) with
        | Some a => f (Walk false (if b then 1+j*2 else j*2) a)
        | _ => None
        end
    | _ => None
    end.

Definition read1 (f:solver) v :=
  match unpack v with
  | blank => Some (ret BB 0 (od 0 blank))
  | odd _ n u =>
    match f (Pass u) with
    | Some (ret BB i w) => Some (ret BB (i+n) w)
    | _ => None end
  | even n u => Some (ret BB n (L u))
  | single true n u => after_S f n u
  | single false n u =>
    match inc u with Some w => Some (ret BB n w) | _ => None end
  | _ => None
  end.

Definition normal (f:solver) v :=
  match f (Read v) with Some a => f (Cross (send a)) | _ => None end.

Definition shortW v := od 0 (od 0 (od 1 v)).
Definition cutW v := single true 0 (od 4 (shortW v)).
Definition cutGap v :=
  match v with
  | single true O (od 4 (od O (od O (od 1 (Gap u))))) => Some u
  | _ => None end.
Definition insertGap a :=
  match a with
  | Some (ret BB O (od O (od O (od 1 u)))) => Some (ret BB 0 (shortW (Gap u)))
  | _ => None end.

Definition pass1 (f:solver) v :=
  match cutGap v with
  | Some u => insertGap (f (Pass (cutW u)))
  | None =>
    match v with
    | hole => Some (ret BB 0 hole)
    | Gap u =>
      match f (Pass u) with
      | Some (ret BB O w) => Some (ret BB 0 (Gap w))
      | _ => None end
    | odd p n u =>
      match f (Pass u) with
      | Some (ret BB i w) => Some (ret BB 0 (push p (i+n) w))
      | _ => None end
    | _ => normal f v
    end
  end.

Fixpoint eval fuel c :=
  match fuel with
  | O => None
  | S i => let f := eval i in
    match c with
    | Read v => read1 f v
    | Pass v => pass1 f v
    | Cross a => cross1 f a
    | Walk b m a => walk1 f b m a
    | Back b m v => back1 f b m v
    end
  end.

Section Proofs.
Variable k : nat.
Definition state l t a :=
  let '(ret q n w) := a in tag q l n (tape k t w).
Definition out (b:bool) l t a :=
  if b then let '(ret _ n w) := a in edge (3+n*2) (tape k t w)
  else state l t a.
Definition frame (b:bool) l := if b then 0inf else Y *> l.
Definition source t c l :=
  match c with
  | Read v => scan l (tape k t v)
  | Pass v => scan (J *> l) (tape k t v)
  | Cross a => state (O1 *> l) t a
  | Walk b m a => state (O1^^m *> frame b l) t a
  | Back b m v => scan ([0] *> O1^^m *> frame b l) (tape k t v)
  end.
Definition cap c := match c with Walk b _ _ | Back b _ _ => b | _ => false end.
Definition leads t c a :=
  exists u, Tail u /\ forall l, source t c l -->+ out (cap c) l u a.
Definition sound (f:solver) := forall c a, f c = Some a -> forall t, Tail t -> leads t c a.

Lemma send_spec a t l : state (Y *> l) t a -->+ state l t (send a).
Proof.
  destruct a as [[] i v]; [apply yB|apply yF|].
  cbn [send state]. rewrite tape_L. apply yI.
Qed.

Lemma sends_spec n a t l : state (Y^^n *> l) t a -->* state l t (sends n a).
Proof.
  revert a. induction n; intro a; [apply evstep_refl|].
  follow100 (send_spec a t (Y^^n *> l)). apply IHn.
Qed.

Lemma fresh_spec f (H:sound f) b m v a (E:fresh f b m v=Some a) t (T:Tail t) :
  exists u, Tail u /\ forall l, start (frame b l) (2+m) (tape k t v) -->+ out b l u a.
Proof.
  unfold fresh in E. destruct (inc v) as [w|] eqn:I; try discriminate.
  destruct (H _ _ E t T) as (u & U & R). exists u. split; auto.
  intro l. follow11 (start_X (frame b l) m). rewrite <- (tape_inc k t _ _ I). apply R.
Qed.

Section Soundness.
Variable f : solver.
Hypothesis H : sound f.
Variable t : Stream sym.
Hypothesis T : Tail t.

Lemma cross_spec a b : cross1 f a = Some b -> leads t (Cross a) b.
Proof.
  destruct a as [[] i v]; cbn [cross1]; intro E.
  - destruct i; [discriminate|]. inversion E; subst.
    exists t. split; auto. intro l. cbn [source cap out state]. rewrite tape_push.
    simpl paint. unfold dig. simpl. rewrite <- ones. apply xB.
  - destruct (fresh_spec _ H _ _ _ _ E t T) as (u & U & R).
    exists u. split; auto. intro l. follow11 (xF l i (tape k t v)). apply R.
  - inversion E; subst. exists t. split; auto. intro l.
    cbn [source cap out state]. rewrite tape_L. apply xI.
Qed.

Lemma walk_next b m a r :
  match f (Cross a) with Some c => f (Walk b m c) | None => None end = Some r ->
  leads t (Walk b (S m) a) r.
Proof.
  destruct (f (Cross a)) as [c|] eqn:C; [|discriminate]. intro E.
  destruct (H _ _ C t T) as (u & U & R).
  destruct (H _ _ E u U) as (v & V & R1).
  exists v. split; auto. intro l.
  follow11 (R (O1^^m *> frame b l)). apply R1.
Qed.

Lemma walk_spec b m a r : walk1 f b m a = Some r -> leads t (Walk b m a) r.
Proof.
  destruct m.
  - destruct b.
    + destruct a as [[] n v]; intros E; inversion E; subst.
      exists t. split; auto. intro l. apply close_edge.
    + intro E. inversion E; subst. exists t. split; auto. intro l. apply send_spec.
  - destruct a as [[] [|n] v]; try apply walk_next.
    intro E. cbn [walk1] in E.
    destruct (H _ _ E t T) as (u & U & R).
    exists u. split; auto. intro l.
    follow11 (x0 (O1^^m *> frame b l) (tape k t v)). apply R.
Qed.

Lemma back_spec b m v r : back1 f b m v = Some r -> leads t (Back b m v) r.
Proof.
  unfold back1. destruct (f (Read v)) as [a|] eqn:C; [|discriminate].
  destruct (H _ _ C t T) as (u & U & R). destruct m.
  - destruct a as [[] n w]; try discriminate. destruct b; intro E; inversion E; subst;
      exists u; split; auto; intro l.
    + follow11 (R ([0] *> 0inf)). replace ([0] *> 0inf) with 0inf by solve_const0_eq.
      apply close_edge.
    + follow11 (R ([0;0;1] *> l)). apply zB.
  - intro E. destruct (H _ _ E u U) as (w & W & R').
    exists w. split; auto. intro l.
    follow11 (R (Y *> O1^^m *> frame b l)).
    follow11 (send_spec a u (O1^^m *> frame b l)). apply R'.
Qed.

Lemma normal_spec v a : normal f v = Some a -> leads t (Pass v) a.
Proof.
  unfold normal. destruct (f (Read v)) as [b|] eqn:F; [|discriminate].
  intro E. destruct (H _ _ F t T) as (u & U & R).
  destruct (H _ _ E u U) as (w & W & R').
  exists w. split; auto. intro l. follow11 (R (J *> l)).
  follow11 (send_spec b u (O1 *> l)). apply R'.
Qed.

Ltac inv_pattern E :=
  repeat match type of E with
         | context [match ?x with _ => _ end] => destruct x; try discriminate
         end; inversion E; subst.
Lemma cut_gap v u : cutGap v = Some u -> v = cutW (Gap u).
Proof. unfold cutGap. intro E. inv_pattern E. reflexivity. Qed.
Lemma insert_gap a b : insertGap (Some a) = Some b ->
  exists u, a = ret BB 0 (shortW u) /\ b = ret BB 0 (shortW (Gap u)).
Proof. unfold insertGap. intro E. inv_pattern E. eexists; split; reflexivity. Qed.

Lemma pass_spec v a : pass1 f v = Some a -> leads t (Pass v) a.
Proof.
  unfold pass1. destruct (cutGap v) as [x|] eqn:C.
  - apply cut_gap in C. subst v.
    destruct (f (Pass (cutW x))) as [b|] eqn:F; [|discriminate].
    intro E. apply insert_gap in E as (w & -> & ->).
    destruct (H _ _ F t T) as (u & U & R).
    exists u. split; auto. apply (m_copies k (tape k t x) (tape k u w)). exact R.
  - destruct v as [| |v|p n v| |]; try apply normal_spec.
    + intro E. inversion E; subst. destruct (tail_step _ T) as (w & R & W). exists w. now split.
    + destruct (f (Pass v)) as [[[] [|i] w]|] eqn:F; try discriminate.
      intro E. inversion E; subst. destruct (H _ _ F t T) as (u & U & R).
      exists u. split; auto. apply (m_skip k (tape k t v) (tape k u w)). exact R.
    + destruct (f (Pass v)) as [[[] i w]|] eqn:F; try discriminate.
      intro E. inversion E; subst. destruct (H _ _ F t T) as (u & U & R).
      exists u. split; auto. cbn [source cap out state]. rewrite tape_push, Nat.add_comm.
      apply m_block. exact R.
Qed.

Definition ss n v := O2^^n *> [1;0] *> v.

Lemma combine n v a r :
  after_X f n (Some a) = Some r ->
  (exists u, Tail u /\ forall l,
    scan l (ss n v) -->+ state (O1 *> Y^^n *> l) u a) ->
  exists w, Tail w /\ forall l, scan l (ss n v) -->+ state l w r.
Proof.
  unfold after_X. destruct (f (Cross a)) as [c|] eqn:F; [|discriminate].
  intros E (u & U & R). inversion E; subst. destruct (H _ _ F u U) as (w & W & R').
  exists w. split; auto. intro l. follow11 (R l).
  follow10 (R' (Y^^n *> l)). apply sends_spec.
Qed.

Lemma after_double n j v r :
  after_X f n (fresh f false j v) = Some r ->
  exists w, Tail w /\ forall l,
    scan l (ss n (O1^^(1+j) *> [0;0] *> tape k t v)) -->+ state l w r.
Proof.
  destruct (fresh f false j v) as [a|] eqn:E; [|discriminate]. intro F.
  eapply combine; [exact F|].
  destruct (fresh_spec _ H _ _ _ _ E t T) as (u & U & R).
  exists u. split; auto. intro l.
  follow11 (single_double l n (1+j) (tape k t v)).
  apply (R (O1 *> Y^^n *> l)).
Qed.

Lemma after_single n j v r :
  after_X f n
   (match f (Read v) with Some a => f (Walk false j a) | _ => None end) = Some r ->
  exists w, Tail w /\ forall l,
    scan l (ss n (O1^^j *> [0] *> tape k t v)) -->+ state l w r.
Proof.
  destruct (f (Read v)) as [a|] eqn:E; [|discriminate].
  destruct (f (Walk false j a)) as [b|] eqn:F; [|discriminate].
  intro G. eapply combine; [exact G|].
  destruct (H _ _ E t T) as (u & U & R).
  destruct (H _ _ F u U) as (w & W & R').
  exists w. split; auto. intro l.
  follow11 (single_single l n j (tape k t v)).
  follow11 (R (O1^^j *> J *> Y^^n *> l)). apply (R' (O1 *> Y^^n *> l)).
Qed.

Lemma unpack_od v p n w : unpack v = odd p n w -> p=nilT.
Proof.
  destruct v as [| | |[|a x b] j v| |]; unfold unpack, hd;
  try destruct (pull a x b); intro E; now inversion E.
Qed.
Lemma after_spec n v a : after_S f n v = Some a ->
  exists w, Tail w /\ forall l, scan l (ss n (tape k t v)) -->+ state l w a.
Proof.
  unfold after_S. rewrite <- (tape_unpack k t v).
  destruct (unpack v) as [| | |p j u|[|j] u|[] j u] eqn:E; try discriminate; intro F.
  - apply unpack_od in E. subst p.
    apply after_double in F. simpl in F; rewrite lpow_mul in F. cbn [tape paint]. unfold dig.
    simpl in F |- *. now rewrite <- ones.
  - apply after_double in F. simpl in F; rewrite lpow_mul in F. exact F.
  - apply after_single in F. simpl in F; rewrite lpow_mul in F. simpl in F |- *. now rewrite <- ones.
  - apply after_single in F. simpl in F; rewrite lpow_mul in F. exact F.
Qed.

Lemma read_spec v a : read1 f v = Some a -> leads t (Read v) a.
Proof.
  unfold read1, leads. cbn [source cap out].
  rewrite <- (tape_unpack k t v).
  destruct (unpack v) as [| | |p n u|i v'|[] i v'] eqn:E; try discriminate.
  - intro F. inversion F; subst. exists t. split; auto. intro l.
    change (scan l 0inf -->+ tag BB l 0 (dig 0 0inf)).
    replace (dig 0 0inf) with (O1 *> 0inf) by (unfold dig; solve_const0_eq).
    apply scan_blank.
  - apply unpack_od in E. subst p.
    destruct (f (Pass u)) as [[[] i w]|] eqn:F; try discriminate.
    intro G. inversion G; subst. destruct (H _ _ F t T) as (r & U & R).
    exists r. split; auto. rewrite Nat.add_comm. apply odd_return. exact R.
  - intro F. inversion F; subst. exists t. split; auto. intro l.
    cbn [state]. rewrite tape_L. apply (even_scan l i ([0] *> tape k t v')).
  - apply after_spec.
  - destruct (inc v') as [w|] eqn:F; try discriminate.
    intro G. inversion G; subst. exists t. split; auto. intro l.
    cbn [state]. rewrite (tape_inc k t _ _ F). apply even_scan.
Qed.
End Soundness.

Theorem eval_spec d : sound (eval d).
Proof.
  induction d; [intros c a E; discriminate|].
  intros [] z E t T; cbn [eval] in E;
    eauto using read_spec, pass_spec, cross_spec, walk_spec, back_spec.
Qed.

End Proofs.

End Solver.

Import ListNotations.
Local Open Scope nat_scope.

Fixpoint fill (d:list nat) (w:word) : word :=
  match d with
  | [] => w
  | O::ds => single true 0 (fill ds w)
  | S n::ds => if Nat.odd n then even (S (Nat.div2 n)) (fill ds w)
               else od (Nat.div2 n) (fill ds w)
  end.

Definition Pdigits := [3;3;7;0;7;7;3;7;5;1;1;7;3;3;12;3;3;15;1;1;5;1;1;9;1;1;9;1;1;9;1;1;9;1;1;9;1;1;9;0;3;7;3;7;3;5;7;1;5].
Definition P v := fill Pdigits v.
Definition A0 v := fill [7;9;1;1;3] v.
Definition Q0digits := [7;3;1;9;3;3;1;7;1;1;7;3;3;17;3;3;3;1;1;11;3;3;7;3;3;7;3;3;6;3;3;5;13;9;1;1;5;1;1;7;3;3;13;3;3;7;3;7;3;7;3;3;3;3;3;5;1;1;19;3;3;7;1;1;11;3;9;1;1;5;0;21;0;0;3;3;21;1;1;1;3;25;1;3;7;3;3;41;1;1;1;3;7;3;3;5;9;1;1;21;1;1;1;5;1;1;5;1;1;9;1;1;7;1;1;5;9;1;1;5;1;1;9;1;1;5;7;3;3;9;1;1;11;3;3;7;1;1;9;1;1;9;1;1;3;7].
Definition Q0 v := fill Q0digits v.
Definition B0digits := [1;1;1;1;1;4;0;2;3;2;0;0;17;0;0;2].
Definition B0 v := fold_right od v B0digits.
Definition top e w := od 5 (od 1 (od 1 (even (10+e) (P w)))).
Definition pat e i j v := top e (Nat.iter i A0 (Gap (Nat.iter j A0 (Q0 v)))).

Fixpoint steps (pack:bool) (f:solver) r m v :=
  match r with
  | O => Some (m,v)
  | S r' => match fresh pack f true m v with
            | Some (ret BB i w) => steps pack f r' (1+i*2) w
            | _ => None end
  end.

Lemma check e :
  steps false (eval false 2048) 140 5 (pat e 9 3 hole) =
  Some (5,pat (56+e) 2 11 (B0 hole)).
Proof. vm_compute. reflexivity. Qed.

Definition segment n := match n with O => evstep tm | S _ => progress tm end.
Lemma steps_spec p d r k m w m' w' :
  steps p (eval p d) r m w = Some (m',w') ->
  forall t, Tail t -> exists u, Tail u /\
   segment r (edge (2+m) (tape k t w)) (edge (2+m') (tape k u w')).
Proof.
  revert m w. induction r; intros m w E t T.
  - inversion E; subst. exists t. split; auto. apply evstep_refl.
  - cbn [steps] in E.
    destruct (fresh p (eval p d) true m w) as [[[] i v]|] eqn:F; try discriminate.
    destruct (fresh_spec p k _ (eval_spec p k d) _ _ _ _ F t T) as (x & X & R).
    destruct (IHr _ _ E x X) as (u & U & S0'). exists u. split; auto.
    simpl segment. follow10 (R 0inf).
    destruct r; [exact S0'|apply progress_evstep; exact S0'].
Qed.

Lemma fill_tape k t d v :
  tape k t (fill d v) = tape 0 (tape k t v) (fill d hole).
Proof.
  induction d as [|[|n] d IH]; try reflexivity.
  - cbn [fill tape]. now rewrite IH.
  - cbn [fill]. destruct (Nat.odd n); cbn [tape]; now rewrite IH.
Qed.
Lemma pat_spec e i j k t v :
  tape k t (pat e i j v) =
  tape 0 (copies (i+k+j) (tape 0 (tape k t v) (Q0 hole))) (top e hole).
Proof.
  assert (W:forall a b w, copies a (copies b w) = copies (a+b) w)
    by (induction a; intros; [reflexivity|cbn [copies]; now rewrite IHa]).
  assert (R:forall a w, tape k t (Nat.iter a A0 w) = copies a (tape k t w))
    by (induction a; intros; [reflexivity|change (grp (tape k t (Nat.iter a A0 w)) = grp (copies a (tape k t w))); now rewrite IHa]).
  unfold pat, top, P, Q0. generalize Pdigits Q0digits. intros pd qd. cbn [tape]. rewrite (fill_tape k t).
  rewrite R. cbn [tape]. rewrite R, W, W.
  rewrite (fill_tape k t). reflexivity.
Qed.

Lemma pat_next e k t :
  tape k t (pat e 2 11 (B0 hole)) =
  tape (S k) (tape 0 t (B0 hole)) (pat e 9 3 hole).
Proof.
  rewrite !pat_spec. replace (2+k+11) with (9+S k+3) by lia. reflexivity.
Qed.

Definition cycle e k t := edge 7 (tape k t (pat e 9 3 hole)).
Lemma tail_B0 t : Tail t -> Tail (tape 0 t (B0 hole)).
Proof.
  intro T. unfold B0. generalize B0digits. induction l.
  - exact T.
  - apply more_odd. exact IHl.
Qed.

Lemma periodic e k t : Tail t -> ~halts tm (cycle e k t).
Proof.
  intro T. eapply progress_nonhalt with
    (P:=fun c => exists i j v, Tail v /\ c=cycle i j v).
  2: { exists e,k,t. now split. }
  intros c (i & j & v & V & ->).
  destruct (steps_spec false 2048 140 j _ _ _ _ (check i) v V) as (u & U & R).
  exists (cycle (56+i) (S j) (tape 0 u (B0 hole))). split.
  - do 3 eexists. split; [|reflexivity]. now apply tail_B0.
  - rewrite pat_next in R. exact R.
Qed.

Fixpoint strip pat w :=
  match pat with
  | hole => Some w
  | od n v => match unpack w with
              | od m u => if Nat.eqb n m then strip v u else None
              | _ => None end
  | even n v => match w with
                | even m u => if Nat.eqb n m then strip v u else None
                | _ => None end
  | single true O v => match w with
                       | single true O u => strip v u
                       | _ => None end
  | _ => None
  end.

Fixpoint all_d p :=
  match p with
  | nilT => true
  | join l O r => andb (all_d l) (all_d r)
  | _ => false end.
Definition tailb v :=
  match v with
  | odd _ _ (even 1 (odd q O blank)) => all_d q
  | _ => false end.

Definition initial e k := top e (Nat.iter (9+k+3) A0 (Q0 hole)).
Definition reaches e k r :=
  match r with
  | Some (5,w) => match strip (initial e k) w with Some v => tailb v | _ => false end
  | _ => false end.
Definition rounds := 150 * 1000.
Definition budget := 2000 * 1000.
Definition offset := 59 * 1000 + 687.

Lemma strip_spec p w u t : strip p w = Some u ->
  tape 0 t w = tape 0 (tape 0 t u) p.
Proof.
  revert w. induction p as [| | |[|] n p IH|n p IH|[] [|n] p IH];
    intros w E; try discriminate.
  - inversion E. reflexivity.
  - rewrite <- (tape_unpack 0 t w).
    cbn [strip] in E. destruct (unpack w) as [| | |[|] m v| |]; try discriminate.
    destruct (n =? m) eqn:A; [|discriminate].
    apply Nat.eqb_eq in A. subst m. cbn [tape]. now rewrite (IH v E).
  - destruct w as [| | | |m v|]; try discriminate.
    cbn [strip] in E. destruct (n =? m) eqn:A; [|discriminate].
    apply Nat.eqb_eq in A. subst m. cbn [tape]. now rewrite (IH v E).
  - destruct w as [| | | | |[] [|m] v]; try discriminate.
    cbn [tape]. now rewrite (IH v E).
Qed.

Lemma tree_tail p t : Tail t -> Tail (paint p t).
Proof.
  revert t. induction p; intros; [assumption|].
  apply IHp1, more_odd. now apply IHp2.
Qed.

Lemma all_d_spec q : all_d q = true -> forall k, exists n, paint q (ds k) = ds n.
Proof.
  induction q as [|l I [|n] r J']; try discriminate; intros E k.
  - now exists k.
  - apply andb_true_iff in E as [E F].
    destruct (J' F k) as [m H]. simpl paint. rewrite H. apply (I E (S m)).
Qed.

Lemma tailb_spec t v : tailb v = true -> Tail (tape 0 t v).
Proof.
  destruct v as [| | |p n [| | | |[|[|]] [| | |q [|] []| |]|]| |]; try discriminate.
  intro E. destruct (all_d_spec q E 1) as [m R].
  apply tree_tail, more_odd.
  change (Tail (two (paint q (ds 1)))). rewrite R. apply end_two.
Qed.

Lemma initial_spec e k u : tape 0 u (initial e k) = tape k u (pat e 9 3 hole).
Proof.
  rewrite pat_spec. unfold initial, top, P, Q0.
  generalize Pdigits Q0digits. intros pd qd. cbn [tape].
  rewrite (fill_tape 0 u pd).
  assert (R:forall a w, tape 0 u (Nat.iter a A0 w) = copies a (tape 0 u w))
    by (induction a; intros; [reflexivity|change (grp (tape 0 u (Nat.iter a A0 w)) = grp (copies a (tape 0 u w))); now rewrite IHa]).
  rewrite R. reflexivity.
Qed.

Lemma good_entry d r e k : reaches e k (steps true (eval true d) r 3 blank) = true ->
  ~halts tm c0.
Proof.
  destruct (steps true (eval true d) r 3 blank) as [[m v]|] eqn:F; [|discriminate].
  unfold reaches. destruct m as [|[|[|[|[|[|]]]]]]; try discriminate.
  destruct (strip (initial e k) v) as [w|] eqn:G; [|discriminate]. intro H.
  destruct (steps_spec true d r 0 _ _ _ _ F _ (one_odd 0)) as (u & U & R).
  apply (multistep_nonhalt _ _ _ init).
  eapply multistep_nonhalt with (c':=edge 7 (tape 0 u v)).
  - destruct r; [exact R|apply progress_evstep; exact R].
  - rewrite (strip_spec _ _ _ u G), initial_spec. apply periodic, tailb_spec, H.
Qed.

Lemma reached : reaches offset 212 (steps true (eval true budget) rounds 3 blank) = true.
Proof. native_check_eq. Qed.

Theorem nonhalt: ~halts tm c0.
Proof. exact (good_entry budget rounds offset 212 reached). Qed.
