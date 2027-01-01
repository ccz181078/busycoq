(** Chains of rows and irregular elements, and pieces of the word. *)
From Coq Require Import NArith ZArith Uint63 PArray List Bool Lia. Import ListNotations.
From Halt1RB1LE Require Import El RowPoly RowTree RowTreeOk RowStep RowRead RowOk Mach Words Rows Prog Rep Small Small2 Letters Table Loop.
Open Scope N_scope.
Definition IC T (i : it) (c : list el) := match i with Rw r => RC r c | Df d => ok T d /\ c = ev T d end.
Fixpoint CC T (l : list it) (c : list el) : Prop := match l with [] => c = [] | i :: q => exists a b, IC T i a /\ CC T q b /\ c = a ++ b end.
Lemma CC_app T a : forall b x y, CC T a x -> CC T b y -> CC T (a ++ b) (x ++ y).
Proof. induction a as [|i a IH]; intros b x y h k. cbn in h. subst x. exact k. destruct h as (u & v & h1 & h2 & ->). exists u, (v ++ y). split. exact h1. split. apply IH; assumption. symmetry. apply app_assoc. Qed.
Fixpoint AC T (l : list it) (c : list el) : Prop := match l with [] => c = [] | i :: q => exists a b, IC T i a /\ AC T q b /\ c = b ++ a end.
Lemma AC_rev T l : forall c, AC T l c -> CC T (rev l) c.
Proof. induction l as [|i l IH]; intros c h. exact h. destruct h as (a & b & h1 & h2 & ->). cbn [rev]. apply CC_app. auto. exists a, []. split. exact h1. split. reflexivity. symmetry. apply app_nil_r. Qed.
Lemma IC_le T U i c : Le T U -> IC T i c -> IC U i c.
Proof. intros L. destruct i as [r|d]; cbn [IC]. auto. intros [o ->]. destruct (L d o) as [o' e]. auto. Qed.
Lemma CC_le T U l : Le T U -> forall c, CC T l c -> CC U l c.
Proof. intros L. induction l as [|i l IH]; intros c h. exact h. destruct h as (a & b & h1 & h2 & e). exists a, b. eauto using IC_le. Qed.
Lemma AC_le T U l : Le T U -> forall c, AC T l c -> AC U l c.
Proof. intros L. induction l as [|i l IH]; intros c h. exact h. destruct h as (a & b & h1 & h2 & e). exists a, b. eauto using IC_le. Qed.
Lemma addR_ok T acc r acc' y a : addR acc r = Some acc' -> AC T acc y -> RC r a -> AC T acc' (y ++ a).
Proof.
  intros h k m. unfold addR in h. destruct (rn r =? 0)%uint63 eqn:e. injection h as <-. rewrite (eq0 _ _ m e), app_nil_r. exact k.
  assert (N : AC T (Rw r :: acc) (y ++ a)) by (exists a, y; auto). destruct acc as [|[q|d] t]; [injection h as <-; exact N| |injection h as <-; exact N].
  hyp h. injection h as <-. destruct k as (u & v & k1 & k2 & ->). exists (u ++ a), v. split. exact (cat_rc _ _ _ _ _ e0 k1 m). split. exact k2. symmetry. apply app_assoc.
Qed.
Lemma addD_ok T acc d y : TOk T -> ok T d -> AC T acc y -> AC T (addD acc d) (y ++ ev T d).
Proof.
  intros t o k. unfold addD. destruct (d =? 0)%uint63 eqn:e. apply eqb_t, nn_inj in e. subst d. rewrite (t_0 _ t), app_nil_r. exact k. exists (ev T d), y. repeat split; assumption.
Qed.
Lemma put3_ok T acc X d Y acc' y a b : put3 acc X d Y = Some acc' -> TOk T -> ok T d -> AC T acc y -> RC X a -> RC Y b -> AC T acc' (y ++ a ++ ev T d ++ b).
Proof. intros h t o k ka kb. unfold put3 in h. hyp h. rewrite !app_assoc. exact (addR_ok _ _ _ _ _ _ h (addD_ok _ _ _ _ t o (addR_ok _ _ _ _ _ _ e k ka)) kb). Qed.

(** ** Counters among elements *)
Lemma one1_ok k r : one1 k = Some r -> RC r [ctr k].
Proof.
  unfold one1. destruct (N.leb_spec k 4398046511104) as [h|h]; [|discriminate]. cbv zeta. intros e. injection e as <-. set (n := Ni (k + 1)). assert (en : nn n = k + 1) by (apply Ni_ok; eapply N.le_lt_trans; [apply N.add_le_mono_r; exact h|reflexivity]).
  destruct (up_ok 0 (Lf 1) eq_refl (dp n)) as [a b]. rewrite Nat.add_0_r in a, b. exists [N.to_nat k]. split. split. cbn [rn size]. lia. split. cbn [rd rP]. symmetry. exact b. split. exact a. cbn [rd]. apply dp_ok. rewrite en. assert (2 ^ 44 = 17592186044416) by reflexivity. lia.
  unfold cs. cbn [map]. rewrite N2Nat.id. reflexivity.
Qed.
Lemma ofL_ok l : forall r, ofL l = Some r -> RC r (map ctr l).
Proof. induction l as [|k l IH]; intros r h; cbn [ofL] in h. injection h as <-. apply RC_r0. hyp h. hyp h. exact (cat_rc _ _ _ _ _ h (one1_ok _ _ e0) (IH _ eq_refl)). Qed.
Lemma unrow_ok f : forall r l c, unrow f r = Some l -> RC r c -> c = map ctr l.
Proof.
  induction f; intros r l c h k; [discriminate|]. cbn [unrow] in h. destruct (rn r =? 0)%uint63 eqn:e. injection h as <-. exact (eq0 _ _ k e). hyp h. destruct p as [j r']. hyp h. injection h as <-. destruct (pop_rc _ _ _ _ e0 k) as (c' & k' & ->). cbn [map]. unfold ctrI. f_equal. exact (IHf _ _ _ e1 k').
Qed.
Lemma group_ok l : forall T cur run nr acc T' acc' y, group T l cur run nr acc = Some (T', acc') -> TOk T -> AC T acc y -> TOk T' /\ Le T T' /\ AC T' acc' (y ++ rev cur ++ map ctr (rev run) ++ l).
Proof.
  assert (P : forall T cur run acc y d U r acc', intern T (rev cur) = Some (d, U) -> ofL (rev run) = Some r -> addR (addD acc d) r = Some acc' -> TOk T -> AC T acc y -> TOk U /\ Le T U /\ AC U acc' (y ++ rev cur ++ map ctr (rev run))).
  { intros T cur run acc y d U r acc' h1 h2 h3 t k. destruct (intern_ok _ _ _ _ t h1) as (t1 & L & o & e). split. exact t1. split. exact L. rewrite app_assoc, <- e. exact (addR_ok _ _ _ _ _ _ h3 (addD_ok _ _ _ _ t1 o (AC_le _ _ _ L _ k)) (ofL_ok _ _ h2)). }
  induction l as [|x l IH]; intros T cur run nr acc T' acc' y h t k; cbn [group] in h.
  - hyp h. destruct p as [d U]. hyp h. hyp h. injection h as <- <-. rewrite app_nil_r. exact (P _ _ _ _ _ _ _ _ _ e e0 e1 t k).
  - destruct (isC x) as [j|] eqn:ex. { apply isC_ok in ex. subst x. destruct (IH _ _ _ _ _ _ _ _ h t k) as (a & b & c). split. exact a. split. exact b. cbn [rev] in c. rewrite map_app, <- app_assoc in c. exact c. }
    assert (E : forall T' acc', group T l (x :: (map ctr run ++ cur)) [] 0 acc = Some (T', acc') -> TOk T' /\ Le T T' /\ AC T' acc' (y ++ rev cur ++ map ctr (rev run) ++ x :: l)).
    { intros T1 acc1 h1. destruct (IH _ _ _ _ _ _ _ _ h1 t k) as (a & b & c). split. exact a. split. exact b. cbn [rev map List.app] in c. rewrite rev_app_distr, <- map_rev, <- !app_assoc in c. exact c. }
    destruct (match cur with [] => true | _ => (16 <=? nr)%uint63 end); [|exact (E _ _ h)]. clear E. hyp h. destruct p as [d U]. hyp h. hyp h. destruct (P _ _ _ _ _ _ _ _ _ e e0 e1 t k) as (t1 & L & k1). destruct (IH _ _ _ _ _ _ _ _ h t1 k1) as (a & b & c).
    split. exact a. split. exact (Le_trans _ _ _ L b). cbn [rev map List.app] in c. rewrite <- !app_assoc in c. exact c.
Qed.
Section S. Variables (tab : array int) (F : nat).
Hypothesis readok : forall d len r inp xs, sz d <= 2 ^ 45 -> nn len <= sz d -> wf d inp -> val d inp < 2 ^ nn len -> Rep xs r ->
  size xs + nn len <= 2 ^ 44 -> Reads d xs (nn len) (val d inp) (read tab d len r inp).
Hypothesis tabok : SpI 3 (u8 tab).
Strategy 1000 [dfct rdw cut wide1 put3 addR].
Lemma chain_ok n : forall c T acc w T' c' o x y l, (List.length c <= n)%nat -> chain tab F T c acc w = Some (T', c', o) -> TOk T -> CC T c x -> AC T acc y -> WR w l ->
  TOk T' /\ Le T T' /\ exists l' x', WR o l' /\ CC T' c' (y ++ x') /\ Rd x (text l) (text l') x'.
Proof.
  induction n; intros c T acc w T' c' o x y l hn h t kc ka kw.
  { destruct c; [|cbn in hn; lia]. cbn [chain] in h. injection h as <- <- <-. cbn in kc. subst x. split. exact t. split. apply Le_refl. exists l, []. split. exact kw. split. rewrite app_nil_r. exact (AC_rev _ _ _ ka). apply Rd_nil. }
  destruct c as [|i c]. { apply (IHn [] T acc w T' c' o x y l); auto. cbn. lia. }
  assert (D : forall d r cr c0 x0, (List.length c0 <= n)%nat -> ok T d -> RC r cr -> CC T c0 x0 -> x = (ev T d ++ cr) ++ x0 ->
    (let* (T, o, X, d, Y) := dfct tab F 64 T d r w in let* acc := put3 acc X d Y in chain tab F T c0 acc o) = Some (T', c', o) ->
    TOk T' /\ Le T T' /\ exists l' x', WR o l' /\ CC T' c' (y ++ x') /\ Rd x (text l) (text l') x').
  { intros d r cr c0 x0 hl od kr k0 -> h'. hyp h'. destruct p as [[[[T1 o1] X] d1] Y]. hyp h'. destruct (dfct_ok tab F readok tabok _ _ _ _ _ _ _ _ _ _ _ _ e t od kr kw) as (t1 & L & o2 & (l1 & cx & cy & k1 & k2 & k3 & k4)).
    destruct (IHn _ _ _ _ _ _ _ _ _ _ hl h' t1 (CC_le _ _ _ L _ k0) (put3_ok _ _ _ _ _ _ _ _ _ e0 t1 o2 (AC_le _ _ _ L _ ka) k2 k3) k1) as (t2 & L2 & (l2 & x2 & m1 & m2 & m3)).
    split. exact t2. split. exact (Le_trans _ _ _ L L2). exists l2, ((cx ++ ev T1 d1 ++ cy) ++ x2). split. exact m1. split. rewrite app_assoc. exact m2. exact (Rd_par _ _ _ _ _ _ _ k4 m3). }
  destruct kc as (a & b & k1 & k2 & ->). cbn [List.length] in hn. destruct i as [r|d]; cbn [IC] in k1.
  - cbn [chain] in h. hyp h. destruct p as [o1 r1]. hyp h. destruct (rdw_ok tab readok _ _ _ _ _ _ e k1 kw) as (l1 & c1 & q1 & _ & _ & q2 & q3). destruct (IHn c _ _ _ _ _ _ _ _ _ ltac:(lia) h t k2 (addR_ok _ _ _ _ _ _ e0 ka q2) q1) as (t2 & L2 & (l2 & x2 & m1 & m2 & m3)).
    split. exact t2. split. exact L2. exists l2, (c1 ++ x2). split. exact m1. split. rewrite app_assoc. exact m2. exact (Rd_par _ _ _ _ _ _ _ q3 m3).
  - destruct k1 as [od ->]. assert (N : (let* (T, o, X, d, Y) := dfct tab F 64 T d r0 w in let* acc := put3 acc X d Y in chain tab F T c acc o) = Some (T', c', o) -> TOk T' /\ Le T T' /\ exists l' x', WR o l' /\ CC T' c' (y ++ x') /\ Rd (ev T d ++ b) (text l) (text l') x').
    { apply (D d r0 [] c b). lia. exact od. apply RC_r0. exact k2. rewrite app_nil_r. reflexivity. }
    destruct c as [|[r|d2] c]; cbn [chain raw] in h; try fold (chain tab F) in h; try fold (raw tab F) in h; [exact (N h)| |exact (N h)]. destruct k2 as (a & b' & k1 & k2 & ->). cbn [List.length] in hn. apply (D d r a c b'); try assumption. lia. rewrite <- app_assoc. reflexivity.
Qed.
Lemma wide_ok n : forall xs r want u o ys r' c, wide tab F n xs r want u = Some (o, ys, r') -> RC r c -> exists c', RC r' c' /\ Rd (xs ++ c) u o (ys ++ c').
Proof.
  induction n; intros xs r want u o ys r' c h k; [discriminate|]. cbn [wide] in h. destruct (cut r want) as [g r1] eqn:ec. assert (kc := cut_rc r want c k). rewrite ec in kc. destruct kc as (x & y & k1 & k2 & ->).
  hyp h. hyp h. destruct p as [o1 ys1]. rewrite (unrow_ok _ _ _ _ e k1). apply feedC_ok in e0. destruct (rn r1 =? 0)%uint63 eqn:e1.
  - injection h as <- <- <-. exists []. split. apply RC_r0. rewrite (eq0 _ _ k2 e1), !app_nil_r. exact e0.
  - destruct (parse o1) as [l1|] eqn:e2. 2: { rewrite <- (unrow_ok _ _ _ _ e k1). apply (IHn _ _ _ _ _ _ _ _ h). exact k. }
    hyp h. hyp h. destruct p as [a r2]. injection h as <- <- <-. apply parse_ok in e2. subst o1. destruct (rdw_ok tab readok _ _ _ _ _ _ e4 k2 (word_ok _ _ e3)) as (l' & c' & q1 & _ & _ & q2 & q3). exists c'. split. exact q2. rewrite (letters_ok _ _ q1), app_assoc. exact (Rd_par _ _ _ _ _ _ _ e0 q3).
Qed.
Lemma wide1_ok T xs r u acc T' acc' o c y : wide1 tab F T xs r u acc = Some (T', acc', o) -> TOk T -> RC r c -> AC T acc y -> TOk T' /\ Le T T' /\ exists x', AC T' acc' (y ++ x') /\ Rd (xs ++ c) u o x'.
Proof.
  intros h t k ka. unfold wide1 in h. hyp h. destruct p as [[o1 ys] r1]. hyp h. destruct p as [T1 acc1]. hyp h. injection h as <- <- <-. destruct (wide_ok _ _ _ _ _ _ _ _ _ e k) as (c' & k1 & k2). destruct (group_ok _ _ _ _ _ _ _ _ _ e0 t ka) as (t1 & L & k3).
  split. exact t1. split. exact L. exists (ys ++ c'). split; [|exact k2]. rewrite app_assoc. exact (addR_ok _ _ _ _ _ _ e1 k3 k1).
Qed.
Lemma raw_ok n : forall c T acc u T' c' o x y, (List.length c <= n)%nat -> raw tab F T c acc u = Some (T', c', o) -> TOk T -> CC T c x -> AC T acc y ->
  TOk T' /\ Le T T' /\ exists x', CC T' c' (y ++ x') /\ Rd x u o x'.
Proof.
  induction n; intros c T acc u T' c' o x y hn h t kc ka.
  { destruct c; [|cbn in hn; lia]. cbn [raw] in h. injection h as <- <- <-. cbn in kc. subst x. split. exact t. split. apply Le_refl. exists []. split. rewrite app_nil_r. exact (AC_rev _ _ _ ka). apply Rd_nil. }
  destruct c as [|i c]. { apply (IHn [] T acc u T' c' o x y); auto. cbn. lia. }
  assert (D : forall xs r cr c0 x0, (List.length c0 <= n)%nat -> RC r cr -> CC T c0 x0 -> x = (xs ++ cr) ++ x0 ->
    (let* (T, acc, o) := wide1 tab F T xs r u acc in raw tab F T c0 acc o) = Some (T', c', o) -> TOk T' /\ Le T T' /\ exists x', CC T' c' (y ++ x') /\ Rd x u o x').
  { intros xs r cr c0 x0 hl kr k0 -> h'. hyp h'. destruct p as [[T1 acc1] o1]. destruct (wide1_ok _ _ _ _ _ _ _ _ _ _ e t kr ka) as (t1 & L & (x1 & k1 & k2)).
    destruct (IHn _ _ _ _ _ _ _ _ _ hl h' t1 (CC_le _ _ _ L _ k0) k1) as (t2 & L2 & (x2 & m2 & m3)).
    split. exact t2. split. exact (Le_trans _ _ _ L L2). exists (x1 ++ x2). split. rewrite app_assoc. exact m2. exact (Rd_par _ _ _ _ _ _ _ k2 m3). }
  destruct kc as (a & b & k1 & k2 & ->). cbn [List.length] in hn. destruct i as [r|d]; cbn [IC] in k1.
  - cbn [raw] in h. destruct (parse u) as [l|] eqn:e. 2: { apply (D [] r a c b); auto. lia. } apply parse_ok in e. subst u. hyp h. hyp h. destruct p as [a1 r1]. hyp h.
    destruct (rdw_ok tab readok _ _ _ _ _ _ e0 k1 (word_ok _ _ e)) as (l1 & c1 & q1 & _ & _ & q2 & q3). destruct (IHn c _ _ _ _ _ _ _ _ ltac:(lia) h t k2 (addR_ok _ _ _ _ _ _ e1 ka q2)) as (t2 & L2 & (x2 & m2 & m3)).
    split. exact t2. split. exact L2. exists (c1 ++ x2). split. rewrite app_assoc. exact m2. rewrite (letters_ok _ _ q1) in m3. exact (Rd_par _ _ _ _ _ _ _ q3 m3).
  - destruct k1 as [od ->]. assert (N : (let* (T, acc, o) := wide1 tab F T (ev T d) r0 u acc in raw tab F T c acc o) = Some (T', c', o) -> TOk T' /\ Le T T' /\ exists x', CC T' c' (y ++ x') /\ Rd (ev T d ++ b) u o x').
    { apply (D (ev T d) r0 [] c b). lia. apply RC_r0. exact k2. rewrite app_nil_r. reflexivity. }
    destruct c as [|[r|d2] c]; cbn [chain raw] in h; try fold (chain tab F) in h; try fold (raw tab F) in h; [exact (N h)| |exact (N h)]. destruct k2 as (a & b' & k1 & k2 & ->). cbn [List.length] in hn. apply (D (ev T d) r a c b'); try assumption. lia. rewrite <- app_assoc. reflexivity.
Qed.

(** ** A chain reads pieces *)
Definition GS (g : Sg) (u : list bool) := match g with Reg w => exists l, WR w l /\ u = text l | Raw v => u = v end.
Fixpoint GL (l : list Sg) (u : list bool) : Prop := match l with [] => u = [] | g :: l => exists a b, GS g a /\ GL l b /\ u = a ++ b end.
Lemma GL_app a : forall b u v, GL a u -> GL b v -> GL (a ++ b) (u ++ v).
Proof. induction a as [|g a IH]; intros b u v h k. cbn in h. subst u. exact k. destruct h as (x & y & h1 & h2 & ->). exists x, (y ++ v). split. exact h1. split. auto. symmetry. apply app_assoc. Qed.
Lemma GL1 g u : GS g u -> GL [g] u. Proof. intros h. exists u, []. split. exact h. split. reflexivity. symmetry. apply app_nil_r. Qed.
Definition SOk (s : St) x := TOk (sT s) /\ CC (sT s) (sc s) x.
Definition Step x u s' o := exists x' v, SOk s' x' /\ GL o v /\ Rd x u v x'.
Lemma runL_ok f : forall s w s' o x l, runL tab F f s w = Some (s', o) -> SOk s x -> WR w l -> Step x (text l) s' o.
Proof.
  induction f; intros s w s' o x l h [t k] kw; [discriminate|]. cbn [runL] in h.
  assert (P : forall s1, sT s1 = sT s -> sc s1 = sc s -> (let* (a, b) := halves w in let* (s, o) := runL tab F f s1 a in let* (s, o') := runL tab F f s b in Some (s, o ++ o')) = Some (s', o) -> Step x (text l) s' o).
  { intros s1 e1 e2 h'. hyp h'. destruct p as [a b]. hyp h'. destruct p as [s2 o2]. hyp h'. destruct p as [s3 o3]. injection h' as <- <-. destruct (halves_wr _ _ _ _ e kw) as (l1 & l2 & k1 & k2 & -> & _).
    assert (S1 : SOk s1 x) by (split; rewrite e1, ?e2; assumption). destruct (IHf _ _ _ _ _ _ e0 S1 k1) as (x1 & v1 & m1 & m2 & m3). destruct (IHf _ _ _ _ _ _ e3 m1 k2) as (x2 & v2 & n1 & n2 & n3).
    exists x2, (v1 ++ v2). split. exact n1. split. exact (GL_app _ _ _ _ m2 n2). rewrite text_app. exact (Rd_seq _ _ _ _ _ _ _ m3 n3). }
  destruct (sc s) as [|i c] eqn:es. { injection h as <- <-. cbn in k. subst x. exists [], (text l). split. split. exact t. rewrite es. reflexivity. split. apply GL1. exists l. auto. apply Rd_nil. }
  cbv zeta in h. destruct (if (64 <? rn w)%uint63 then (cap s <? rn w)%uint63 else false). exact (P s eq_refl es h).
  destruct (chain tab F (sT s) (i :: c) [] w) as [[[T1 c1] o1]|] eqn:ec.
  - injection h as <- <-. destruct (chain_ok _ _ _ _ _ _ _ _ _ [] _ (le_n _) ec t k eq_refl kw) as (t1 & _ & (l1 & x1 & m1 & m2 & m3)). exists x1, (text l1). split; [|split; [apply GL1; exists l1; auto|exact m3]].
    unfold out1. destruct (cap s <? 2 * rn w)%uint63; [destruct (1 <=? calm s)%uint63|]; split; assumption.
  - destruct (64 <? rn w)%uint63. exact (P (mkS (sT s) (i :: c) _ 0) eq_refl eq_refl h). hyp h. destruct p as [[T1 c1] o1]. injection h as <- <-. destruct (raw_ok _ _ _ _ _ _ _ _ _ [] (le_n _) e t k eq_refl) as (t1 & _ & (x1 & m2 & m3)).
    exists x1, o1. split. split; assumption. split. apply GL1. reflexivity. rewrite (letters_ok _ _ kw) in m3. exact m3.
Qed.
Lemma runR_ok f : forall s u s' o x, runR tab F f s u = Some (s', o) -> SOk s x -> Step x u s' o.
Proof.
  assert (N : forall s x, SOk s x -> Step x [] s []) by (intros s x h; exists x, []; split; [exact h|split; [reflexivity|apply Rd_refl]]).
  induction f; intros s u s' o x h [t k]; (destruct u as [|b u]; cbn [runR] in h; [injection h as <- <-; apply N; split; assumption|]). discriminate.
  destruct (sc s) as [|i c] eqn:es. { injection h as <- <-. cbn in k. subst x. exists [], (b :: u). split. split. exact t. rewrite es. reflexivity. split. apply GL1. reflexivity. apply Rd_nil. }
  hyp h. destruct p as [[T1 c1] o1]. hyp h. destruct p as [s2 o2]. injection h as <- <-. destruct (raw_ok _ _ _ _ _ _ _ _ _ [] (le_n _) e t k eq_refl) as (t1 & _ & (x1 & m2 & m3)).
  destruct (IHf _ _ _ _ x1 e0) as (x2 & v2 & n1 & n2 & n3). split; assumption. exists x2, (o1 ++ v2). split. exact n1. split. exists o1, v2. split. reflexivity. auto. rewrite <- (firstn_skipn 64 (b :: u)). exact (Rd_seq _ _ _ _ _ _ _ m3 n3).
Qed.
Lemma again_ok T0 c : forall T T' c' x, again (xsof T0) T c = Some (T', c') -> TOk T -> CC T0 c x -> TOk T' /\ Le T T' /\ CC T' c' x.
Proof.
  induction c as [|[r|d] c IH]; intros T T' c' x h t k; cbn [again] in h.
  - injection h as <- <-. split. exact t. split. apply Le_refl. exact k.
  - hyp h. destruct p as [T1 c1]. injection h as <- <-. destruct k as (a & b & k1 & k2 & ->). destruct (IH _ _ _ _ e t k2) as (t1 & L & m). split. exact t1. split. exact L. exists a, b. auto.
  - hyp h. destruct p as [d1 T1]. hyp h. destruct p as [T2 c2]. injection h as <- <-. destruct k as (a & b & [_ ->] & k2 & ->). destruct (intern_ok _ _ _ _ t e) as (t1 & L & o1 & e1). destruct (IH _ _ _ _ e0 t1 k2) as (t2 & L2 & m).
    split. exact t2. split. exact (Le_trans _ _ _ L L2). exists (ev T0 d), b. destruct (L2 _ o1) as [o2 e2]. split. split. exact o2. rewrite e2, e1. reflexivity. auto.
Qed.
Lemma fresh_ok s s' x : fresh s = Some s' -> SOk s x -> SOk s' x.
Proof.
  intros h [t k]. unfold fresh in h. destruct (cnt (sT s) <? 16384)%uint63. injection h as <-. split; assumption. hyp h. destruct p as [T1 c1]. injection h as <-. destruct (again_ok _ _ _ _ _ _ e newT_ok k) as (a & _ & b). split; assumption.
Qed.
Lemma feed_ok l : forall s s' o x u, feed tab F s l = Some (s', o) -> SOk s x -> GL l u -> Step x u s' o.
Proof.
  induction l as [|g l IH]; intros s s' o x u h k kg; cbn [feed] in h.
  - injection h as <- <-. cbn in kg. subst u. exists x, []. split. exact k. split. reflexivity. apply Rd_refl.
  - destruct kg as (a & b & k1 & k2 & ->). hyp h. destruct p as [s1 o1]. hyp h. hyp h. destruct p as [s3 o3]. injection h as <- <-. assert (S : Step x a s1 o1). { destruct g as [w|v]; cbn [GS] in k1. destruct k1 as (l1 & k1 & ->). exact (runL_ok _ _ _ _ _ _ _ e k k1). subst v. exact (runR_ok _ _ _ _ _ _ e k). }
    destruct S as (x1 & v1 & m1 & m2 & m3). destruct (IH _ _ _ _ _ e1 (fresh_ok _ _ _ e0 m1) k2) as (x2 & v2 & n1 & n2 & n3). exists x2, (v1 ++ v2). split. exact n1. split. exact (GL_app _ _ _ _ m2 n2). exact (Rd_seq _ _ _ _ _ _ _ m3 n3).
Qed.
Lemma start_ok s : start tt = Some s -> SOk s [x0].
Proof.
  unfold start. intros h. destruct (intern (newT tt) [x0]) as [[d T]|] eqn:e; [|discriminate h]. injection h as <-. destruct (intern_ok _ _ _ _ newT_ok e) as (t & _ & o & e1). split. exact t. exists [x0], []. split. split. exact o. symmetry. exact e1. split; reflexivity.
Qed.
End S.
