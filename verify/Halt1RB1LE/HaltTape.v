(** The round that halts, for a saved tape: the program and its proof. *)
From Coq Require Import NArith ZArith Uint63 PArray List Bool PrimString Lia. Import ListNotations.
From Halt1RB1LE Require Import El RowPoly RowTree RowTreeOk RowStep RowRead RowOk Mach Words Rows Prog Rep Small Small2 Letters Table Loop Chain Tape Blank TapeOk HaltEl.
Section P. Variable tab : array int. Variable F : nat. Open Scope uint63_scope.
Definition over (s : St) := match sc s with [] => true | _ => false end.
Fixpoint dS (j : nat) s (w : string) (i n : int) := if over s then Some s else if n <=? i then Some s else match j with O => None | S j =>
  let k := if n - i <? 16777216 then n - i else 16777216 in let* (s, _) := feed tab F s [Reg (dec w i k)] in dS j s w (i + k) n end.
Fixpoint dP s (a : list Pc) := match a with [] => Some s
  | PL w n :: a => let* s := dS F s w 0 n in dP s a
  | PR w n :: a => if over s then Some s else let* (s, _) := feed tab F s [Raw (bitsn (N.to_nat (iN n)) w 0)] in dP s a end.
Fixpoint dZ (j : nat) s (k : int) := if over s then Some s else match j with O => None | S j =>
  guard (k <=? big) in let* (s, _) := feed tab F s [Reg (mkrow k (dp k) Em)] in dZ j s (2 * k) end.
Definition pb p := match p with PL w n => text (letters (dec w 0 n)) | PR w n => bitsn (N.to_nat (iN n)) w 0 end.
(** The first [k] pieces are read bit by bit and contain the halt; the elements that are then left must be done with the rest. *)
Definition haltT (k : nat) (a : list Pc) := guard (forallb short a) in let* c := feedH F x0 (flat_map pb (firstn k a)) in
  let* (d, T) := intern (newT tt) c in let* s := dP (mkS T [Df d] 64 0) (skipn k a) in dZ 40 s 64.
End P.
Definition halt (k : nat) (a : list Pc) := match haltT tab fuel k a with Some _ => true | None => false end.

Open Scope N_scope.
Section S. Variables (tab : array int) (F : nat).
Hypothesis readok : forall d len r inp xs, sz d <= 2 ^ 45 -> nn len <= sz d -> wf d inp -> val d inp < 2 ^ nn len -> Rep xs r ->
  size xs + nn len <= 2 ^ 44 -> Reads d xs (nn len) (val d inp) (read tab d len r inp).
Hypothesis tabok : SpI 3 (u8 tab).
Variable c : list el.
Definition Q s u := exists o x, SOk s x /\ Rd c u o x.
Lemma over_ok s x : over s = true -> SOk s x -> x = [].
Proof. unfold over. destruct (sc s) eqn:e; [|discriminate]. intros _ [_ k]. rewrite e in k. exact k. Qed.
Lemma over_Q s u v : over s = true -> Q s u -> Q s (u ++ v).
Proof. intros h (o & x & k & r). assert (e := over_ok _ _ h k). subst x. exists (o ++ v), []. split. exact k. exact (Rd_seq _ _ _ _ _ _ _ r (Rd_nil v)). Qed.
Lemma feed_Q s s' o g u v : feed tab F s g = Some (s', o) -> GL g v -> Q s u -> Q s' (u ++ v).
Proof. intros h k (o1 & x & k1 & r). destruct (feed_ok tab F readok tabok _ _ _ _ _ _ h k1 k) as (x' & w & m1 & _ & m3). exists (o1 ++ w), x'. split. exact m1. exact (Rd_seq _ _ _ _ _ _ _ r m3). Qed.
Lemma dS_ok j : forall s w i n s' u, dS tab F j s w i n = Some s' -> nn n <= 2 ^ 43 -> Q s u -> Q s' (u ++ text (LS w (nn i) (nn n - nn i))).
Proof.
  induction j; intros s w i n s' u h hn k; cbn [dS] in h; (destruct (over s) eqn:eo; [injection h as <-; apply over_Q; assumption|]); (destruct (leb_nn n i) as [q|q]; [injection h as <-; rewrite LS_0 by lia; cbn [text flat_map]; rewrite app_nil_r; exact k|]). discriminate.
  cbv zeta in h. set (m := if (n - i <? 16777216)%uint63 then (n - i)%uint63 else 16777216%uint63) in *. assert (ek : nn (n - i)%uint63 = nn n - nn i) by (apply nn_sub; lia). assert (hc : nn m <= nn n - nn i) by (unfold m; destruct (ltb_nn (n - i) 16777216) as [z|z]; rewrite ek in z; lia). clearbody m.
  hyp h. destruct p as [s1 o1]. assert (k1 := feed_Q _ _ _ _ _ (text (LS w (nn i) (nn m))) e ltac:(apply GL1; eexists; split; [apply dec_ok; lia|reflexivity]) k). assert (k2 := IHj _ _ _ _ _ _ h hn k1). assert (2 ^ 43 + 2 ^ 43 < 2 ^ 63) by reflexivity.
  rewrite nn_add in k2 by lia. rewrite <- app_assoc, <- text_app, <- LS_app in k2. replace (nn m + (nn n - (nn i + nn m))) with (nn n - nn i) in k2 by lia. exact k2.
Qed.
Lemma dP_ok a : forall s s' u, dP tab F s a = Some s' -> forallb short a = true -> Q s u -> Q s' (u ++ flat_map PB a).
Proof.
  induction a as [|p a IH]; intros s s' u h ha k; cbn [dP] in h. injection h as <-. cbn. rewrite app_nil_r. exact k. cbn [forallb] in ha. apply andb_prop in ha. destruct ha as [ha ha']. cbn [flat_map]. destruct p as [w n|w n].
  - hyp h. rewrite app_assoc. apply (IH _ _ _ h ha'). apply leb_t in ha. rewrite big_v in ha. assert (k1 := dS_ok _ _ _ _ _ _ _ e ha k). change (nn 0) with 0 in k1. rewrite N.sub_0_r in k1. exact k1.
  - destruct (over s) eqn:eo. injection h as <-. apply over_Q; assumption. hyp h. destruct p as [s1 o1]. rewrite app_assoc. apply (IH _ _ _ h ha'). apply (feed_Q _ _ _ _ _ _ e). apply GL1. reflexivity. exact k.
Qed.
Lemma dZ_ok j : forall s k s' u, dZ tab F j s k = Some s' -> Q s u -> exists z o, forallb negb z = true /\ Rd c (u ++ z) o [].
Proof.
  induction j; intros s k s' u h q; cbn [dZ] in h; (destruct (over s) eqn:eo; [destruct q as (o & x & k1 & r); assert (e := over_ok _ _ eo k1); subst x; exists [], o; rewrite app_nil_r; auto|]). discriminate.
  hyp h. hyp h. destruct p as [s1 o1]. apply leb_t in e. rewrite big_v in e. destruct (dp_ok k) as [a b]. eapply N.le_trans. exact e. discriminate.
  assert (kz : WR (mkrow k (dp k) Em) (lets (nn k) 0)). { exists 0. split. split. reflexivity. split. apply val_O. split. apply wf_O. split. apply pow_pos. exact b. split. exact a. reflexivity. }
  assert (k1 := feed_Q _ _ _ _ _ (text (lets (nn k) 0)) e0 ltac:(apply GL1; eexists; split; [exact kz|reflexivity]) q). destruct (IHj _ _ _ _ h k1) as (z & o & h1 & h2). exists (text (lets (nn k) 0) ++ z), o. split. rewrite forallb_app, lets0. exact h1. rewrite app_assoc. exact h2.
Qed.
End S.
Lemma pb_ok a : forallb short a = true -> flat_map pb a = flat_map PB a.
Proof.
  induction a as [|p a IH]; intros h. reflexivity. cbn [forallb] in h. apply andb_prop in h. destruct h as [h h']. cbn [flat_map]. rewrite (IH h'). f_equal. destruct p as [w n|w n]; [|reflexivity]. apply leb_t in h. rewrite big_v in h.
  cbn [pb PB]. f_equal. assert (k := dec_ok w 0 n h ltac:(discriminate)). change (nn 0) with 0 in k. exact (letters_ok _ _ k).
Qed.
Theorem halt_tape k a : halt k a = true -> HC (tape_of a).
Proof.
  unfold halt, haltT. destruct (forallb short a) eqn:ha; [|discriminate]. generalize fuel. intros F h.
  assert (es := firstn_skipn k a). rewrite <- es in ha. rewrite forallb_app in ha. apply andb_prop in ha. destruct ha as [h1 h2]. rewrite (pb_ok _ h1) in h.
  destruct (feedH F x0 _) as [c|] eqn:e1; [|discriminate]. destruct (intern (newT tt) c) as [[d T]|] eqn:e2; [|discriminate]. destruct (dP _ _ _ _) as [s|] eqn:e3; [|discriminate]. destruct (dZ _ _ _ _ _) as [s'|] eqn:e4; [|discriminate].
  destruct (intern_ok _ _ _ _ newT_ok e2) as (t & _ & o & e). assert (q : Q c (mkS T [Df d] 64 0) []). { exists [], c. split. split. exact t. exists c, []. split. split. exact o. symmetry. exact e. split; [reflexivity|symmetry; apply app_nil_r]. apply Rd_refl. }
  assert (q1 := dP_ok tab F read_ok u8_ok c _ _ _ _ e3 h2 q). destruct (dZ_ok tab F read_ok u8_ok c _ _ _ _ _ e4 q1) as (z & o1 & z1 & r). cbn [List.app] in r.
  unfold tape_of. rewrite <- es, flat_map_app, app_app. apply halt_ok. apply (feedH_ok _ _ _ _ e1 _ (o1 ;; B0)). assert (r1 := r B0 B0 eq_refl). rewrite app_app, (zeros _ z1) in r1. exact r1.
Qed.
