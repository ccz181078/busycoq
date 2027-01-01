(* Machine 726, part 2: a window invariant on run-level configurations. *)
From BusyCoq Require Import Individual62.
From Coq Require Import String Lia List Bool Arith PeanoNat.
From BusyCoq Require Import BB6TailRuns.
Import ListNotations.
Import M726.
Close Scope sym.
Local Open Scope nat_scope.

Module I726.

(* Symbols of abstract words: a run, the left edge, the tail. *)
Inductive rsym := R (r : nat) | SL | ST.

Definition rsym_eqb (a b : rsym) : bool :=
  match a, b with
  | R x, R y => Nat.eqb x y
  | SL, SL => true
  | ST, ST => true
  | _, _ => false
  end.

Lemma rsym_eqb_eq a b : rsym_eqb a b = true -> a = b.
Proof.
  destruct a, b; cbn; try discriminate; auto.
  intro H. apply Nat.eqb_eq in H. congruence.
Qed.

(* Sets of symbol strings as first-child/next-sibling tries (prefix-closed membership). *)
Inductive tr := TNil | TNode (s : rsym) (down next : tr).

Fixpoint tfind (x : rsym) (t : tr) : option tr :=
  match t with
  | TNil => None
  | TNode s d n => if rsym_eqb x s then Some d else tfind x n
  end.

Fixpoint tmem (k : list rsym) (t : tr) : bool :=
  match k with
  | [] => true
  | x :: k' => match tfind x t with Some d => tmem k' d | None => false end
  end.

Fixpoint tsibs (t : tr) : list rsym :=
  match t with TNil => [] | TNode s _ n => s :: tsibs n end.

Fixpoint tdown (k : list rsym) (t : tr) : tr :=
  match k with
  | [] => t
  | x :: k' => match tfind x t with Some d => tdown k' d | None => TNil end
  end.

Definition text (k : list rsym) (t : tr) : list rsym := tsibs (tdown k t).

Fixpoint tlevel (f : tr -> list (list rsym)) (t : tr) : list (list rsym) :=
  match t with
  | TNil => []
  | TNode s d n => map (cons s) (f d) ++ tlevel f n
  end.

Fixpoint tkeys (m : nat) (t : tr) : list (list rsym) :=
  match m with
  | 0 => [[]]
  | S m' => tlevel (tkeys m') t
  end.

Lemma tfind_sibs x t d : tfind x t = Some d -> In x (tsibs t).
Proof.
  induction t; cbn; [discriminate|].
  destruct (rsym_eqb x s) eqn:E; [|auto].
  intros _. left. symmetry. now apply rsym_eqb_eq.
Qed.

Lemma tmem_ext k : forall t y, tmem (k ++ [y]) t = true -> In y (text k t).
Proof.
  induction k; intros t y; cbn.
  - destruct (tfind y t) eqn:E; [|discriminate]. intros _. eapply tfind_sibs, E.
  - unfold text. cbn. destruct (tfind a t); [apply IHk | discriminate].
Qed.

Lemma tlevel_in f x t d k : tfind x t = Some d -> In k (f d) -> In (x :: k) (tlevel f t).
Proof.
  induction t; cbn; [discriminate|].
  destruct (rsym_eqb x s) eqn:E.
  - intros H1 H2. inversion H1; subst. apply rsym_eqb_eq in E. subst.
    apply in_or_app. left. now apply in_map.
  - intros H1 H2. apply in_or_app. right. auto.
Qed.

Lemma tkeys_complete m : forall t k, length k = m -> tmem k t = true -> In k (tkeys m t).
Proof.
  induction m; intros t k Hl Hm.
  - destruct k; [now left | discriminate].
  - destruct k as [|x k]; [discriminate|]. cbn in *.
    destruct (tfind x t) eqn:E; [|discriminate].
    eapply tlevel_in; [exact E|]. apply IHm; [lia | exact Hm].
Qed.

(* Window sets and the window property of a word. *)
Definition inA (A : tr) (a b c d : rsym) : bool := tmem [a; b; c; d] A.

Definition Wd (A : tr) (w : list rsym) : Prop :=
  forall x a b c d y, w = x ++ a :: b :: c :: d :: y -> inA A a b c d = true.

Lemma Wd_app_l A P Q : Wd A (P ++ Q) -> Wd A P.
Proof. intros H x a b c d y E. apply (H x a b c d (y ++ Q)). rewrite E, <- app_assoc. reflexivity. Qed.

Lemma Wd_app_r A P Q : Wd A (P ++ Q) -> Wd A Q.
Proof. intros H x a b c d y E. apply (H (P ++ x) a b c d y). rewrite E, <- app_assoc. reflexivity. Qed.

Lemma Wd_join A P a b c Q :
  Wd A (P ++ [a; b; c]) -> Wd A ([a; b; c] ++ Q) -> Wd A (P ++ [a; b; c] ++ Q).
Proof.
  intros H1 H2 x a' b' c' d' y E.
  apply app_eq_app in E. destruct E as [l [[E1 E2]|[E1 E2]]].
  - destruct l as [|l1 [|l2 [|l3 [|l4 l]]]]; cbn in E2.
    + apply (H2 [] a' b' c' d' y). cbn. now rewrite E2.
    + inversion E2; subst. apply (H1 x l1 a b c []). now rewrite <- app_assoc.
    + inversion E2; subst. apply (H1 x l1 l2 a b [c]). now rewrite <- app_assoc.
    + inversion E2; subst. apply (H1 x l1 l2 l3 a [b; c]). now rewrite <- app_assoc.
    + inversion E2; subst. apply (H1 x l1 l2 l3 l4 (l ++ [a; b; c])).
      rewrite <- app_assoc. reflexivity.
  - apply (H2 l a' b' c' d' y). exact E2.
Qed.

Lemma Wd_short A w : length w < 4 -> Wd A w.
Proof.
  intros H x a b c d y E. subst. rewrite length_app in H. cbn in H. lia.
Qed.

Lemma Wd_one A a b c d : inA A a b c d = true -> Wd A [a; b; c; d].
Proof.
  intros H x a' b' c' d' y E.
  destruct x as [|x1 [|x2 [|x3 [|x4 [|x5 x]]]]]; cbn in E; inversion E; subst; auto.
  all: try (destruct x; discriminate).
Qed.

Lemma Wd_snoc A P a b c d :
  Wd A (P ++ [a; b; c]) -> inA A a b c d = true -> Wd A (P ++ [a; b; c; d]).
Proof.
  intros H1 H2. change [a; b; c; d] with ([a; b; c] ++ [d]).
  apply Wd_join; [exact H1 | now apply Wd_one].
Qed.

Lemma Wd_cons A a b c d Q :
  inA A a b c d = true -> Wd A ([b; c; d] ++ Q) -> Wd A (a :: b :: c :: d :: Q).
Proof.
  intros H1 H2. change (a :: b :: c :: d :: Q) with ([a] ++ [b; c; d] ++ Q).
  apply Wd_join; [now apply Wd_one | exact H2].
Qed.

Lemma Wd_head A a b c d Q : Wd A (a :: b :: c :: d :: Q) -> inA A a b c d = true.
Proof. intro H. apply (H [] a b c d Q). reflexivity. Qed.

Lemma Wd_tail A a Q : Wd A (a :: Q) -> Wd A Q.
Proof. apply (Wd_app_r A [a] Q). Qed.

(* Boolean window check of an explicit word. *)
Fixpoint wins_ok (A : tr) (w : list rsym) : bool :=
  match w with
  | a :: ((b :: c :: d :: _) as w') => inA A a b c d && wins_ok A w'
  | _ => true
  end.

Lemma wins_ok_Wd A w : wins_ok A w = true -> Wd A w.
Proof.
  induction w as [|a w IH]; intro H.
  - apply Wd_short. cbn. lia.
  - destruct w as [|b [|c [|d w]]]; try (apply Wd_short; cbn; lia).
    cbn [wins_ok] in H. apply andb_true_iff in H. destruct H as [H1 H2].
    apply Wd_cons; [exact H1 | exact (IH H2)].
Qed.

(* Abstract words of the two sides. *)
Definition lsyms (ls : list nat) : list rsym := map R ls ++ [SL; SL; SL].
Definition rsyms (qs : list nat) : list rsym := map R qs ++ [ST].
Definition cur_rest (qs : list nat) : rsym * list rsym :=
  match qs with [] => (ST, []) | c :: qs' => (R c, rsyms qs') end.

Lemma rsyms_cur qs : rsyms qs = fst (cur_rest qs) :: snd (cur_rest qs).
Proof. destruct qs; reflexivity. Qed.

Lemma lsyms_split ls : exists o3 o2 o1 X, lsyms ls = o3 :: o2 :: o1 :: X.
Proof. destruct ls as [|a [|b [|c ls]]]; cbn; eauto. Qed.

Definition okin (y : rsym) : bool :=
  match y with ST => true | R (S _) => true | _ => false end.

Definition stkey (o1 o2 o3 : rsym) (p f : nat) (cur i1 i2 i3 : rsym) : list rsym :=
  [o1; o2; o3; R p; R f; cur; i1; i2; i3].
Definition inS (Z : tr) o1 o2 o3 p f cur i1 i2 i3 : bool :=
  tmem (stkey o1 o2 o3 p f cur i1 i2 i3) Z.

(* Flag of the configuration produced by a step: 0 fresh run, 1 run shortened by one, 2 remainder. *)
Definition fstep (c : rc) : nat :=
  match c with
  | RB _ _ (2 :: S (S _) :: _) _ => 1
  | RB _ _ (S (S (S (S _))) :: _) _ => 2
  | _ => 0
  end.

Definition J (c : rc) : Prop :=
  match c with RC _ qs _ | RB _ _ qs _ => Forall (fun x => x <> 0) qs end.

Definition I1 (A Z : tr) (c : rc) (f : nat) : Prop :=
  match c with
  | RC ls qs _ => Wd A (rev (lsyms ls) ++ rsyms qs)
  | RB p ls qs _ =>
    exists o3 o2 o1 X i1 i2 i3,
      lsyms ls = o3 :: o2 :: o1 :: X /\ Wd A (rev (lsyms ls)) /\
      inS Z o1 o2 o3 p f (fst (cur_rest qs)) i1 i2 i3 = true /\
      Wd A ([i1; i2; i3] ++ snd (cur_rest qs))
  end.

(* The closure conditions, as boolean checks. *)
Definition chk_fin (A : tr) (o2 o3 e i2 i3 r1 : rsym) : bool :=
  forallb (fun z1 => negb (okin z1) || (inA A o2 o3 e z1 &&
    match z1 with
    | ST => true
    | _ => forallb (fun z2 => negb (okin z2) || (inA A o3 e z1 z2 &&
        match z2 with
        | ST => true
        | _ => forallb (fun z3 => negb (okin z3) || inA A e z1 z2 z3) (text [r1; z1; z2] A)
        end)) (text [i3; r1; z1] A)
    end)) (text [i2; i3; r1] A).

Definition chk_state (A Z : tr) (st : list rsym) : bool :=
  match st with
  | [o1; o2; o3; R p; R f; cur; i1; i2; i3] =>
    match cur with
    | ST => match p with
            | 1 => inA A o1 o2 o3 ST
            | _ => inA A o1 o2 o3 (R p) && inA A o2 o3 (R p) ST
            end
    | SL => true
    | R 0 => true
    | R 1 => inA A o1 o2 o3 (R p) &&
             forallb (fun y => negb (okin y) || inS Z o2 o3 (R p) 1 0 y i2 i3 y) (text [i1; i2; i3] A)
    | R 2 => forallb (fun y =>
               match y with
               | ST => inA A o1 o2 o3 (R (4 + p)) && inA A o2 o3 (R (4 + p)) ST
               | R 1 => inA A o1 o2 o3 (R (4 + p)) && chk_fin A o2 o3 (R (4 + p)) i2 i3 (R 1)
               | R (S (S y')) => inS Z o1 o2 o3 (4 + p) 1 (R (S y')) i2 i3 y
               | _ => true
               end) (text [i1; i2; i3] A)
    | R 3 => forallb (fun y => negb (okin y) || inS Z o1 o2 o3 (4 + p) 0 y i2 i3 y) (text [i1; i2; i3] A)
    | R (S (S (S (S x)))) =>
        inA A o1 o2 o3 (R (S (S p))) && inS Z o2 o3 (R (S (S p))) 0 2 (R (S x)) i1 i2 i3
    end
  | _ => true
  end.

Definition chk_win (A Z : tr) (w : list rsym) : bool :=
  match w with
  | [a; b; c; d] =>
    (match d with
     | R q => negb (inA A b c (R q) (R 0)) ||
              forallb (fun x => negb (okin x) || inS Z a b c (S (S q)) 0 x (R q) (R 0) x) (text [c; R q; R 0] A)
     | _ => true
     end) &&
    (match a, b, c with
     | SL, SL, SL =>
       (match d with
        | R 0 => forallb (fun x => negb (okin x) || inS Z SL SL SL 2 0 x SL (R 0) x) (text [SL; SL; R 0] A)
        | _ => true
        end) && (negb (okin d) || inS Z SL SL SL 2 0 d SL SL d)
     | _, _, _ => true
     end) &&
    (match d with
     | R 1 => negb (inA A b c (R 1) ST) || inA A a b c ST
     | _ => true
     end)
  | _ => true
  end.

Definition closed (A Z : tr) : bool :=
  forallb (chk_win A Z) (tkeys 4 A) && forallb (chk_state A Z) (tkeys 9 Z).

End I726.
