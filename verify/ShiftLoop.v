(* A decider for machines on which every long trip into one side of the tape (the stream)
   only pushes that side a few cells further away.

   The simulator below notes such trips where it sees them and takes them in one step
   afterwards. If the zone where the head works then comes back to the same picture, for
   every continuation of the tape on both sides, the machine runs forever.

   Looking for a late loop of the working zone goes back to BGGBacioiuC's proofs for
   #151599 (SuffixReturn.v) and for #81504 and #92364. *)
From BusyCoq Require Import Individual62.
From Coq Require Import List NArith.
Import ListNotations.
Close Scope sym.
Local Open Scope nat_scope.

(* Go: write and move into the stream. Come: write and move out of it. *)
Inductive act := Go (d : Sym) (p : Q) | Come (d : Sym) (p : Q) | Stop.

(* One side of the tape, nearest cell first; Hole is an unknown continuation.
   Note r v p x: a head that enters x in state r comes back in state p with v in front of x. *)
Inductive word := Hole | Blank | Cell (b : Sym) (x : word)
  | Note (r : Q) (v : list Sym) (p : Q) (x : word).

Fixpoint push w x := match w with [] => x | b :: w => Cell b (push w x) end.
Fixpoint back c x := match c with [] => x | b :: c => back c (Cell b x) end.

(* A visit starts at some edge and ends when the head is back there (Back: new cells w, used
   up cells c, rest x) or turns round for a new trip before that (Turn). *)
Inductive visit := Back (w c : list Sym) (x : word) (p : Q)
  | Turn (m : list Sym) (x : word) (p : Q) | Bad.
(* a: the other side of the tape; g, h: how far the head is from its outermost point (up to
   gap). They only steer where visits start, as cond does; the proof does not use them. *)
Inductive conf := Enter (g h : nat) (q : Q) (a x : word)
  | Leave (g h : nat) (q : Q) (a x : word) | Fail.

Section Simulator.
Variable T : Q -> Sym -> act.
Variables gap fuel shift : nat.
Variable cond : Q -> word -> bool.

(* m: cells between the edge and the head; far: a noted trip has been taken *)
Fixpoint enter n q m w c x (far : bool) := match n with O => Bad | S n =>
  match w, far, x with
  | b :: w, _, _ => match T q b with
    | Go d p => enter n p (d :: m) w c x far
    | Come d p => leave n p m (d :: w) c x far
    | Stop => Bad end
  | [], true, _ => Turn m x q
  | [], _, Cell b x => match T q b with
    | Go d p => enter n p (d :: m) [] (b :: c) x far
    | Come d p => leave n p m [d] (b :: c) x far
    | Stop => Bad end
  | [], _, Note r v p y => if q_eqb q r then leave n p m v c x true else enter n q m [] c y far
  | [], _, Blank => enter n q m [] c (Cell S0 Blank) far
  | [], _, Hole => Bad end end
with leave n q m w c x far := match n with O => Bad | S n =>
  match m with
  | [] => Back w c x q
  | b :: m => match T q b with
    | Go d p => enter n p (d :: m) w c x far
    | Come d p => leave n p m (d :: w) c x far
    | Stop => Bad end end end.

Fixpoint same (u v : list Sym) := match u, v with
  | [], [] => true | a :: u, b :: v => if sym_eqb a b then same u v else false | _, _ => false end.
Definition pad w x := match x with Blank => w ++ repeat S0 shift | _ => w end.
Definition close q w c x p := let u := pad w x in
  if same (skipn shift u) (rev c)
  then push (firstn shift u) (Note q (firstn shift u) p (back c x)) else push w x.

Fixpoint freeIn n g h q a x := match n with O => Enter g h q a x | S n =>
  match x with
  | Cell b y => if match g with O => cond q x | _ => false end
    then match enter fuel q [] [] [] x false with
      | Back w c z p => freeOut n g h p a (close q w c z p)
      | Turn m z p => freeIn n g h p (push m a) z
      | Bad => Fail end
    else match T q b with
      | Go d p => freeIn n (pred g) (match g with O => h | _ => S h end) p (Cell d a) y
      | Come d p => freeOut n (match h with O => g | _ => S g end) (pred h) p a (Cell d y)
      | Stop => Fail end
  | Note r v p y => if q_eqb q r then freeOut n gap 0 p a (push v x) else freeIn n g h q a y
  | Blank => freeIn n g h q a (Cell S0 Blank)
  | Hole => Fail end end
with freeOut n g h q a x := match n with O => Leave g h q a x | S n =>
  match a with
  | Cell b a => match T q b with
    | Go d p => freeIn n (pred g) (match g with O => h | _ => S h end) p (Cell d a) x
    | Come d p => freeOut n (match h with O => g | _ => S g end) (pred h) p a (Cell d x)
    | Stop => Fail end
  | Blank => freeOut n g h q (Cell S0 Blank) x
  | _ => Fail end end.

Definition free n s := match s with
  | Enter g h q a x => freeIn n g h q a x | Leave g h q a x => freeOut n g h q a x | Fail => Fail end.
Definition run k r s := N.iter k (free 1000) (free (S (N.to_nat r)) s).

(* Everything beyond the first k cells and notes becomes unknown. *)
Fixpoint clip k x := match k, x with
  | O, _ => Hole | S k, Cell b x => Cell b (clip k x) | S k, Note r v p x => Note r v p (clip k x)
  | _, _ => x end.
Definition cut k j s := match s with
  | Enter g h q a x => Enter g h q (clip k a) (clip j x) | _ => Fail end.
Definition conf_dec (s t : conf) : {s = t} + {s <> t}.
Proof. repeat decide equality. Defined.
(* From blank tape into the loop (k1, r1), then once round it (k2, r2) with only the first k
   and j items of the two sides known. *)
Definition check k j k1 r1 k2 r2 :=
  match cut k j (run k1 r1 (Enter gap 0 q0 Blank Blank)) with
  | Enter (S _) _ _ _ (Cell _ _) as s => if conf_dec (cut k j (run k2 r2 s)) s then true else false
  | _ => false end.
End Simulator.

Section Sound.
Variable tm : TM.
Variable left : bool. (* the stream is the left side *)
Variable T : Q -> Sym -> act.
Hypothesis table : forall q b, match T q b with
  | Go d p => tm (q, b) = Some (d, if left then L else R, p)
  | Come d p => tm (q, b) = Some (d, if left then R else L, p)
  | Stop => True end.
Notation "c -->* d" := (c -[tm]->* d) (at level 40).

Definition at_ (s : side) b (a : side) (q : Q) : Q * tape :=
  if left then q;; s {{b}} a else q;; a {{b}} s.
Definition into s a q := at_ (Streams.tl s) (Streams.hd s) a q.
Definition outof s a q := at_ s (Streams.hd a) (Streams.tl a) q.

Lemma step_ok q b s a : match T q b with
  | Go d p => at_ s b a q -[tm]-> into s (d >> a) p
  | Come d p => at_ s b a q -[tm]-> outof (d >> s) a p
  | Stop => True end.
Proof.
  generalize (table q b). unfold into, outof, at_.
  destruct (T q b), left; intro e; try exact I; first [exact (step_left e) | exact (step_right e)].
Qed.

Fixpoint den (h : side) x : side := match x with
  | Hole => h | Blank => const S0 | Cell b x => b >> den h x | Note _ _ _ x => den h x end.
Fixpoint ok h x : Prop := match x with
  | Note r v p x => (forall a, into (den h x) a r -->* outof (v *> den h x) a p) /\ ok h x
  | Cell _ x => ok h x | _ => True end.

Lemma zero : S0 >> const S0 = const S0.
Proof. symmetry. exact (const_unfold _ S0). Qed.
Lemma zeros n : repeat S0 n *> const S0 = const S0.
Proof. induction n as [|n ih]; [reflexivity|]. cbn. now rewrite ih, zero. Qed.
Lemma den_blank h : den h (Cell S0 Blank) = den h Blank.
Proof. exact zero. Qed.
Lemma den_push h w x : den h (push w x) = w *> den h x.
Proof. induction w; cbn; congruence. Qed.
Lemma ok_push h w x : ok h x -> ok h (push w x).
Proof. now induction w. Qed.
Lemma den_back h c : forall x, den h (back c x) = rev c *> den h x.
Proof. induction c as [|b c ih]; intro x; [reflexivity|]. cbn. now rewrite ih, Str_app_assoc. Qed.
Lemma ok_back h c : forall x, ok h x -> ok h (back c x).
Proof. induction c as [|b c ih]; intros x o; [exact o | now apply ih]. Qed.

(* P is any property of configurations that is kept by the machine. *)
Definition closed (P : Q * tape -> Prop) := forall c d, P c -> c -->* d -> P d.
Lemma next P q b s a : closed P -> P (at_ s b a q) -> match T q b with
  | Go d p => P (into s (d >> a) p) | Come d p => P (outof (d >> s) a p) | Stop => True end.
Proof.
  intros k i. pose proof (step_ok q b s a) as e.
  destruct (T q b); try exact I; (eapply k; [exact i | eapply evstep_step; [exact e | apply evstep_refl]]).
Qed.

Section Visit.
Variables (h s0 : side) (P : side -> Q * tape -> Prop).
Hypothesis keep : forall a, closed (P a).
Definition good r := match r with
  | Back w c x p => ok h x /\ s0 = rev c *> den h x /\ forall a, P a (outof (w *> den h x) a p)
  | Turn m x p => ok h x /\ forall a, P a (into (den h x) (m *> a) p)
  | Bad => True end.
Ltac turn q b :=
  match goal with i : forall a, P a _ |- _ =>
    pose proof (fun a => next (P a) q b _ _ (keep a) (i a)); destruct (T q b); [| |exact I] end.

Lemma visit_ok : forall n,
  (forall q m w c x far, ok h x -> s0 = rev c *> den h x ->
    (forall a, P a (into (w *> den h x) (m *> a) q)) -> good (enter T n q m w c x far)) /\
  (forall q m w c x far, ok h x -> s0 = rev c *> den h x ->
    (forall a, P a (outof (w *> den h x) (m *> a) q)) -> good (leave T n q m w c x far)).
Proof.
  induction n as [|n [ihE ihL]]; [now split|]. split; intros q m w c x far o e i; cbn [enter leave].
  - destruct w as [|b w]; [destruct far; [now split|]; destruct x as [| |b x|r v p y]|].
    + exact I.
    + apply ihE; [exact I | now rewrite den_blank | intro; rewrite den_blank; apply i].
    + assert (e' : s0 = rev (b :: c) *> den h x) by (rewrite e; cbn; now rewrite Str_app_assoc).
      turn q b; [now apply ihE | now apply ihL].
    + destruct (q_eqb_spec q r) as [->|_]; [|now apply ihE; [apply o | |]].
      apply ihL; [exact o | exact e | intro a; exact (keep a _ _ (i a) (proj1 o _))].
    + turn q b; [now apply ihE | now apply ihL].
  - destruct m as [|b m]; [now split|]. turn q b; [now apply ihE | now apply ihL].
Qed.
End Visit.

Lemma same_ok u : forall v, same u v = true -> u = v.
Proof.
  induction u as [|a u ih]; intros [|b v]; cbn; try easy.
  destruct (sym_eqb_spec a b) as [->|_]; [|easy]. intro e. now rewrite (ih v e).
Qed.

Variables gap fuel shift : nat.
Variable cond : Q -> word -> bool.
Notation close := (close shift).

Lemma close_ok h q w c x p : ok h x ->
  (forall a, into (rev c *> den h x) a q -->* outof (w *> den h x) a p) ->
  ok h (close q w c x p) /\ den h (close q w c x p) = w *> den h x.
Proof.
  intros o f. unfold close. assert (e : pad shift w x *> den h x = w *> den h x).
  { destruct x; try reflexivity. cbn. now rewrite Str_app_assoc, zeros. }
  revert e. generalize (pad shift w x) as u. intros u e. cbv zeta.
  destruct (same (skipn shift u) (rev c)) eqn:t; [|split; [now apply ok_push | apply den_push]].
  apply same_ok in t. assert (d : firstn shift u *> den h (back c x) = w *> den h x).
  { now rewrite den_back, <- t, <- Str_app_assoc, firstn_skipn. }
  rewrite den_push. split; [|exact d]. apply ok_push. cbn [ok]. split; [|now apply ok_back].
  intro a. pose proof (f a) as g. rewrite <- d, <- den_back in g. exact g.
Qed.

Definition covers s c := match s with
  | Enter _ _ q a x => exists i h, ok h x /\ c = into (den h x) (den i a) q
  | Leave _ _ q a x => exists i h, ok h x /\ c = outof (den h x) (den i a) q
  | Fail => False end.
Definition reach (P : Q * tape -> Prop) s := match s with
  | Fail => True | _ => exists c, covers s c /\ P c end.

Section Free.
Variable P : Q * tape -> Prop.
Hypothesis keep : closed P.
Ltac turn q b :=
  match goal with i : P _ |- _ =>
    pose proof (next P q b _ _ keep i); destruct (T q b); [| |exact I] end.

Lemma free_ok : forall n,
  (forall g h q a x i j, ok j x -> P (into (den j x) (den i a) q) ->
    reach P (freeIn T gap fuel shift cond n g h q a x)) /\
  (forall g h q a x i j, ok j x -> P (outof (den j x) (den i a) q) ->
    reach P (freeOut T gap fuel shift cond n g h q a x)).
Proof.
  induction n as [|n [ihE ihL]].
  { split; intros; eexists; (split; [do 2 eexists; split; [eassumption | reflexivity] | eassumption]). }
  split; intros g h q a x i j o r; cbn [freeIn freeOut].
  - destruct x as [| |b x|r' v p y].
    + exact I.
    + apply (ihE _ _ q a (Cell S0 Blank) i j); [exact I | now rewrite den_blank].
    + destruct (match g with O => cond q (Cell b x) | _ => false end).
      * assert (k : good j (den j (Cell b x)) (fun e d => into (den j (Cell b x)) e q -->* d)
                      (enter T fuel q [] [] [] (Cell b x) false)).
        { apply visit_ok; [|exact o | reflexivity | intro; apply evstep_refl].
          intros e c d; apply evstep_trans. }
        destruct (enter T fuel q [] [] [] (Cell b x) false) as [w c z p|m z p|]; [| |exact I].
        -- destruct k as (k & e & f). destruct (close_ok j q w c z p k) as [k' e'].
           { intro s. rewrite <- e. apply f. }
           apply (ihL _ _ p a _ i j k'). rewrite e'. exact (keep _ _ r (f _)).
        -- destruct k as (k & f). apply (ihE _ _ p _ z i j k). rewrite den_push. exact (keep _ _ r (f _)).
      * turn q b; [now apply (ihE _ _ p (Cell d a) x i j) | now apply (ihL _ _ p a (Cell d x) i j)].
    + destruct (q_eqb_spec q r') as [->|_].
      * apply (ihL _ _ p a (push v (Note r' v p y)) i j); [now apply ok_push|].
        rewrite den_push. exact (keep _ _ r (proj1 o _)).
      * exact (ihE _ _ q a y i j (proj2 o) r).
  - destruct a as [| |b a|]; try exact I.
    + apply (ihL _ _ q (Cell S0 Blank) x i j o). now rewrite den_blank.
    + turn q b; [now apply (ihE _ _ p (Cell d a) x i j) | now apply (ihL _ _ p a (Cell d x) i j)].
Qed.
End Free.

Lemma iter_ok P n k s : closed P -> reach P s ->
  reach P (N.iter k (free T gap fuel shift cond n) s).
Proof.
  intros i r. induction k as [|k ih] using N.peano_ind; [exact r|]. rewrite N.iter_succ.
  destruct (N.iter k _ s); try exact I;
    destruct ih as (c & (y & z & o & ->) & p); exact (proj1 (free_ok P i n) _ _ _ _ _ _ _ o p)
      || exact (proj2 (free_ok P i n) _ _ _ _ _ _ _ o p).
Qed.

Lemma clip_ok k : forall x h, exists i, den i (clip k x) = den h x /\ (ok h x -> ok i (clip k x)).
Proof.
  induction k as [|k ih]; intros x h; [exists (den h x); now split|].
  destruct x as [| |b x|r v p x]; try (exists h; now split); destruct (ih x h) as (i & e & o);
    exists i; cbn; rewrite e; intuition.
Qed.
Lemma cut_ok P k j s : reach P s -> reach P (cut k j s).
Proof.
  destruct s as [g h q a x| |]; try easy. intros (c & (y & z & o & ->) & p).
  destruct (clip_ok k a y) as (y' & e & _), (clip_ok j x z) as (z' & f & o').
  exists (into (den z x) (den y a) q). split; [|exact p]. exists y', z'. rewrite e, f. auto.
Qed.

Theorem check_ok k j k1 r1 k2 r2 :
  check T gap fuel shift cond k j k1 r1 k2 r2 = true -> ~ halts tm c0.
Proof.
  assert (c1 : closed (fun d => c0 -->* d)) by (intros c d; apply evstep_trans).
  assert (init : reach (fun d => c0 -->* d) (Enter gap 0 q0 Blank Blank)).
  { exists c0. split; [|apply evstep_refl]. exists (const S0), (const S0). split; [exact I|].
    unfold into, at_. now destruct left. }
  apply (iter_ok _ (S (N.to_nat r1)) 1 _ c1) in init. apply (iter_ok _ 1000 k1 _ c1), (cut_ok _ k j) in init.
  unfold check. change (cut k j (N.iter k1 _ _)) with (cut k j (run T gap fuel shift cond k1 r1 (Enter gap 0 q0 Blank Blank))) in init.
  destruct (cut k j (run _ _ _ _ _ k1 r1 _)) as [[|g] h q a [| |b x|]| |]; try discriminate.
  set (s := Enter (S g) h q a (Cell b x)) in *. destruct (conf_dec _ s) as [e|]; [intros _|discriminate].
  destruct init as (d & v & f). eapply multistep_nonhalt; [exact f|].
  apply progress_nonhalt with (P := covers s); [|exact v]. clear c1 d v f.
  intros c (y & z & o & ->). assert (c2 : closed (fun d => into (den z (Cell b x)) (den y a) q -[tm]->+ d)).
  { intros c' d; apply progress_evstep_trans. }
  assert (l : reach (fun d => into (den z (Cell b x)) (den y a) q -[tm]->+ d) (free T gap fuel shift cond (S (N.to_nat r2)) s)).
  { cbn [free freeIn s]. pose proof (step_ok q b (den z x) (den y a)) as t.
    destruct (T q b) as [d p|d p|]; [| |exact I].
    - apply (proj1 (free_ok _ c2 _) _ _ p (Cell d a) x y z o). exact (progress_base t).
    - apply (proj2 (free_ok _ c2 _) _ _ p a (Cell d x) y z o). exact (progress_base t). }
  apply (iter_ok _ 1000 k2 _ c2), (cut_ok _ k j) in l.
  change (cut k j (N.iter k2 _ _)) with (cut k j (run T gap fuel shift cond k2 r2 s)) in l.
  rewrite e in l. exact l.
Qed.
End Sound.
