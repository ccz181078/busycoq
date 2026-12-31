(** Endpoint pruning, shared by upper and lower envelopes. *)
From Coq Require Import ZArith Lia Uint63 List Bool.
From BusyCoq.Halt_1RB0LF_1RC1RA Require Import Runner Ints HCore.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation phi := Uint63.to_Z.

Definition le_pair a b c d := ((a <=? c) && (b <=? d))%uint63.

Section Prune.
Variable le : int -> int -> int -> int -> bool.
Variable at_x : Line -> L3v.
Definition covers p q := le (k1 p) (k2 p) (k1 q) (k2 q) = true.
Hypothesis refl : forall p, covers p p.
Hypothesis trans : forall p q r, covers p q -> covers q r -> covers p r.

Fixpoint seen (a b:int) (l:list L3v) :=
  match l with
  | [] => false
  | k::t => le a b (k1 k) (k2 k) || seen a b t
  end.
Fixpoint prune (a b:int) (l:list L3v) :=
  match l with
  | [] => []
  | k::t => if le (k1 k) (k2 k) a b then prune a b t else k::prune a b t
  end.
Fixpoint keep (raw:list Line) (acc:list L3v) :=
  match raw with
  | [] => acc
  | x::t =>
    let p := at_x x in
    if seen (k1 p) (k2 p) acc then keep t acc
    else keep t (p::prune (k1 p) (k2 p) acc)
  end.
Definition hit p l := exists q, In q l /\ covers p q.
Lemma seen_hit p l : seen (k1 p) (k2 p) l = true -> hit p l.
Proof.
  induction l as [|a l IH]; [discriminate|].
  simpl. rewrite orb_true_iff. intros [H|H].
  - exists a. split; [left|]; auto.
  - destruct (IH H) as (q & I & D). exists q. split; [right|]; auto.
Qed.

Lemma prune_spec p l q :
  (In q (prune (k1 p) (k2 p) l) -> In q l) /\
  (In q l -> In q (prune (k1 p) (k2 p) l) \/ covers q p).
Proof.
  induction l as [|a t [A B]]; [simpl; tauto|].
  cbn [prune In]. destruct (le (k1 a) (k2 a) (k1 p) (k2 p)) eqn:D.
  - split; [auto|]. intros [<-|I]; [right; exact D|auto].
  - cbn [In]. tauto.
Qed.
Lemma keep_spec xs l :
  (forall q, In q (keep xs l) -> In q l \/ exists x, In x xs /\ q = at_x x) /\
  (forall q, In q l \/ (exists x, In x xs /\ q = at_x x) -> hit q (keep xs l)).
Proof.
  revert l. induction xs as [|x t IH]; intro l; cbn [keep].
  - split; [auto|]. intros q [H|(y & [] & _)]. exists q; auto.
  - destruct (seen (k1 (at_x x)) (k2 (at_x x)) l) eqn:Hx.
    + destruct (IH l) as [A B]. split.
      * intros q I. destruct (A q I) as [H|(y & J & H)]; [auto|].
        right. exists y. auto using in_cons.
      * intros q [I|(y & [<-|I] & ->)]; [apply B; auto| |apply B; right; eauto].
        destruct (seen_hit _ _ Hx) as (k & Hk & D).
        destruct (B k (or_introl Hk)) as (r & Hr & E).
        exists r; split; [assumption|eapply trans; eauto].
    + destruct (IH (at_x x::prune (k1 (at_x x)) (k2 (at_x x)) l)) as [A B].
      split.
      * intros q I. destruct (A q I) as [[<-|J]|(y & J & H)].
        -- right. exists x. auto using in_eq.
        -- left. now apply (proj1 (prune_spec (at_x x) l q)).
        -- right. exists y. auto using in_cons.
      * intros q [I|(y & [<-|I] & ->)].
        -- destruct (proj2 (prune_spec (at_x x) l q) I) as [P|P].
           ++ apply B; left; right; auto.
           ++ destruct (B (at_x x) (or_introl (or_introl eq_refl))) as (r & Hr & E).
              exists r; split; [assumption|eapply trans; eauto].
        -- apply B. left; left; auto.
        -- apply B. right; eauto.
Qed.
End Prune.

Definition lo_point r a b x :=
  mkL3 (lt x) (lo_at1 r a x + 2)%uint63 (lo_at2 r b x + 2)%uint63.
Definition hi_point r a b x :=
  mkL3 (lt x) (hi_at1 r a x - 2)%uint63 (hi_at2 r b x - 2)%uint63.
Definition ge_pair a b c d := le_pair c d a b.

Lemma lo_keep_id r a b xs acc : lo_keep r a b xs acc = keep le_pair (lo_point r a b) xs acc.
Proof.
  revert acc. induction xs as [|x xs IH]; intro acc; [reflexivity|].
  cbn [lo_keep keep]. rewrite !IH. reflexivity.
Qed.
Lemma hi_keep_id r a b xs acc : hi_keep r a b xs acc = keep ge_pair (hi_point r a b) xs acc.
Proof.
  revert acc. induction xs as [|x xs IH]; intro acc; [reflexivity|].
  cbn [hi_keep keep]. rewrite !IH. reflexivity.
Qed.

Lemma le_pair_spec a b c d :
  le_pair a b c d = true <-> phi a <= phi c /\ phi b <= phi d.
Proof. unfold le_pair. rewrite andb_true_iff, !leb_spec. tauto. Qed.

Definition trim (p:L3v) := mkLine (kt p) (k1 p).
Lemma in_finL k ps : In k (finL ps) <-> exists p, In p ps /\ k = trim p.
Proof.
  induction ps as [|p t IH]; cbn [In finL].
  - firstorder.
  - rewrite IH. fold (trim p). split.
    + intros [<-|(q&I&->)]; eauto.
    + intros (q&[<-|I]&->); eauto.
Qed.

Lemma pruning le pt dom (xs:list Line)
  (refl : forall p, covers le p p)
  (trans : forall p q r, covers le p q -> covers le q r -> covers le p r)
  (ok : forall x, In x xs -> line_okb (trim (pt x)) = true)
  (D : forall x y, In x xs -> In y xs -> covers le (pt x) (pt y) ->
       dom (trim (pt y)) x = true) :
  let ks := finL (keep le pt xs []) in
  forallb line_okb ks = true /\
  forallb (fun x => existsb (fun k => dom k x) ks) xs = true.
Proof.
  cbv zeta. destruct (keep_spec le pt refl trans xs []) as [A B].
  rewrite !forallb_forall. split.
  - intros k I. apply in_finL in I as (p & I & ->).
    destruct (A p I) as [ |(x & H & ->)]; auto.
  - intros x I. destruct (B (pt x) ltac:(right; eauto)) as (p & J & C).
    apply existsb_exists. exists (trim p). split.
    + apply in_finL. eauto.
    + destruct (A p J) as [ |(y & H & ->)]; auto.
Qed.

Lemma safe_line_bd x : safe_line x = true ->
  1073741827 <= phi (lv x) < 4611686018427387902.
Proof.
  unfold safe_line. intro H. apply ltb_true in H.
  pose proof (phi_bd63 (lv x)).
  assert (A : phi (lv x - 1073741827)%uint63 =
    if phi (lv x) <? 1073741827 then phi (lv x) - 1073741827 + P63
    else phi (lv x) - 1073741827).
  { destruct (Z.ltb_spec (phi (lv x)) 1073741827).
    - apply phi_of_cg; [unfold cg; replace P63 with (1*P63) at 2 by reflexivity; rewrite Z.mod_add by lia; fold (cg (lv x - 1073741827)%uint63 (phi (lv x) - 1073741827)); cgs|lia].
    - pv. }
  change (phi (lv x - 1073741827)%uint63 < 4611686017353646075) in H.
  rewrite A in H. destruct (Z.ltb_spec (phi (lv x)) 1073741827); lia.
Qed.

Lemma fl_val (t a c : int) : phi t <= TT -> phi c <= phi a -> phi a - phi c <= 4294967296 ->
  TT * phi ((t * (a - c)) >> 30)%uint63 <= phi t * (phi a - phi c) < TT * (phi ((t * (a - c)) >> 30)%uint63 + 1) /\
  0 <= phi ((t * (a - c)) >> 30)%uint63 <= 4294967296.
Proof.
  intros Lt Hc Hd. pose proof (phi_bd63 t) as Bt.
  assert (Dm : phi (a - c)%uint63 = phi a - phi c) by pv.
  assert (B : 0 <= phi t * (phi a - phi c) <= TT * 4294967296).
  { split; [apply Z.mul_nonneg_nonneg; lia|apply Z.mul_le_mono_nonneg; lia]. }
  assert (M : phi (t * (a - c))%uint63 = phi t * (phi a - phi c)).
  { apply phi_of_cg; [cgs; unfold cg; rewrite Dm; reflexivity|lia]. }
  rewrite phi_lsr30, M.
  pose proof (fl_lo (phi t * (phi a - phi c))) as F1. pose proof (fl_hi (phi t * (phi a - phi c))) as F2.
  set (m := phi t * (phi a - phi c)) in *. set (f := m / TT) in *.
  clear M Dm. clearbody f. lia.
Qed.

Section Endpoints.
Variables r a b : int.
Hypotheses (Ha : 0 <= phi r - phi a <= TT) (Hb : 0 <= phi b - phi r <= TT).
Let F (x:Line) := ((lt x * (r-a)) >> 30)%uint63.
Let G (x:Line) := ((lt x * (b-r)) >> 30)%uint63.
Let K (x:Line) := ((lt x * (b-a)) >> 30)%uint63.
Definition valid x := phi (lt x) <= TT /\ safe_line x = true.
Lemma bounds x : valid x ->
  1073741827 <= phi (lv x) < 4611686018427387902 /\
  0 <= phi (F x) <= TT /\ 0 <= phi (G x) <= TT /\
  phi (F x)+phi (G x) <= phi (K x) <= phi (F x)+phi (G x)+1.
Proof.
  intros [L S]. split; [now apply safe_line_bd|].
  destruct (fl_val (lt x) r a L ltac:(lia) ltac:(lia)) as [D D'].
  destruct (fl_val (lt x) b r L ltac:(lia) ltac:(lia)) as [E E'].
  destruct (fl_val (lt x) b a L ltac:(lia) ltac:(lia)) as [H H'].
  assert (T : forall d, 0 <= d <= TT -> phi (lt x)*d <= TT*TT).
  { intros d Bd. apply Z.mul_le_mono_nonneg; pose proof (phi_bd63 (lt x)); lia. }
  specialize (T _ Ha) as U. specialize (T _ Hb) as V.
  replace (phi b - phi a) with ((phi r-phi a)+(phi b-phi r)) in H by lia.
  rewrite Z.mul_add_distr_l in H. unfold F,G,K. lia.
Qed.

Lemma points x : valid x ->
  phi (k1 (lo_point r a b x)) = phi (lv x)-phi (F x)+2 /\
  phi (k2 (lo_point r a b x)) = phi (lv x)+phi (G x)+1+2 /\
  phi (k1 (hi_point r a b x)) = phi (lv x)-phi (F x)-1-2 /\
  phi (k2 (hi_point r a b x)) = phi (lv x)+phi (G x)-2.
Proof.
  intro V. pose proof (bounds _ V) as (A&B&C&D).
  cbn [k1 k2 hi_point lo_point]. unfold lo_at1,lo_at2,hi_at1,hi_at2.
  fold (F x) (G x). repeat split; pv.
Qed.

Lemma ok_points x : valid x ->
  line_okb (trim (lo_point r a b x)) = true /\ line_okb (trim (hi_point r a b x)) = true.
Proof.
  intro V. pose proof (bounds _ V) as (A&B&C&D).
  destruct (points _ V) as (L&_&U&_). destruct V as [T _].
  unfold line_okb. cbn [lv lt trim]. change (phi (lt x) <= phi TONE) in T.
  apply leb_spec in T. change (kt (lo_point r a b x)) with (lt x).
  change (kt (hi_point r a b x)) with (lt x). rewrite T.
  split; apply ltb_spec; change (phi 4611686018427387904) with 4611686018427387904; lia.
Qed.

Local Ltac rewrite_value v :=
  match goal with |- context[phi ?e] =>
    let R := fresh in assert (R : phi e = v) by pv; rewrite R
  end.
Lemma dom_points x y : valid x -> valid y ->
  (covers le_pair (lo_point r a b x) (lo_point r a b y) ->
    dom_lo_b r a b (trim (lo_point r a b y)) x = true) /\
  (covers ge_pair (hi_point r a b x) (hi_point r a b y) ->
    dom_hi_b r a b (trim (hi_point r a b y)) x = true).
Proof.
  intros X Y. destruct (bounds _ X) as (A&B&C&D).
  destruct (bounds _ Y) as (E&H&I&J).
  destruct (points _ X) as (L1&L2&U1&U2). destruct (points _ Y) as (M1&M2&V1&V2).
  split; unfold covers, ge_pair; rewrite le_pair_spec; intros [P Q].
  - unfold dom_lo_b. cbn [trim lv lt]. change (kt (lo_point r a b y)) with (lt y).
    fold (F x) (G x) (K y). apply andb_true_iff. split; apply leb_spec.
    + rewrite_value (phi (k1 (lo_point r a b y))+phi (F x)). lia.
    + rewrite_value (phi (lv x)+phi (G x)+1).
      rewrite_value (phi (k1 (lo_point r a b y))+phi (K y)). lia.
  - unfold dom_hi_b. cbn [trim lv lt]. change (kt (hi_point r a b y)) with (lt y).
    fold (F x) (G x) (K y). apply andb_true_iff. split; apply leb_spec.
    + rewrite_value (phi (k1 (hi_point r a b y))+phi (F x)+1). lia.
    + rewrite_value (phi (k1 (hi_point r a b y))+phi (K y)+1).
      rewrite_value (phi (lv x)+phi (G x)). lia.
Qed.
End Endpoints.

Lemma finish_checks r a b lo hi :
  0 <= phi r - phi a <= TT -> 0 <= phi b - phi r <= TT ->
  Forall line_ok lo -> Forall line_ok hi ->
  forallb safe_line lo = true -> forallb safe_line hi = true ->
  let L := finL (lo_keep r a b lo []) in
  let H := finL (hi_keep r a b hi []) in
  (forallb line_okb L = true /\ forallb (fun x => existsb (fun k => dom_lo_b r a b k x) L) lo = true) /\
  (forallb line_okb H = true /\ forallb (fun x => existsb (fun k => dom_hi_b r a b k x) H) hi = true).
Proof.
  rewrite !Forall_forall, !forallb_forall. intros A B L H SL SH.
  assert (VL : forall x, In x lo -> valid x) by (intros x I; split; [exact (proj1 (L _ I))|auto]).
  assert (VH : forall x, In x hi -> valid x) by (intros x I; split; [exact (proj1 (H _ I))|auto]).
  rewrite lo_keep_id, hi_keep_id. split; apply pruning.
  all: try solve [unfold covers, ge_pair; intros; rewrite !le_pair_spec in *; lia].
  - intros x I. exact (proj1 (ok_points _ _ _ A B _ (VL _ I))).
  - intros x y I J. exact (proj1 (dom_points _ _ _ A B _ _ (VL _ I) (VL _ J))).
  - intros x I. exact (proj2 (ok_points _ _ _ A B _ (VH _ I))).
  - intros x y I J. exact (proj2 (dom_points _ _ _ A B _ _ (VH _ I) (VH _ J))).
Qed.
