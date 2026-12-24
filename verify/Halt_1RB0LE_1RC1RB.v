(** * 1RB0LE_1RC1RB_1RD0RA_0RE---_1LF1LA_1LA1LF halts (a BB(6) holdout)

    The machine halts after 38,327,816,444,997,519 steps.  The halt was found, and first
    proved in Lean, in github.com/fractal-geometry-explorer/busy-beaver-explorer
    (holdouts/1RB0LE_1RC1RB_1RD0RA_0RE---_1LF1LA_1LA1LF).  This file proves it from the
    transition table alone, with no data files.

    The zone is a word of 4-cell letters [1110] ([true]) and [1111] ([false]) at the left
    end of the tape, after an optional prefix cell.  At a right turn the head is in A, just
    right of the zone, on a block [1 1 1] of the frozen tape.  One bounce (left sweep in
    E/F, the left end, right sweep in B) comes back to a right turn with the zone [tmap w],
    the running XOR of [w 1] read from the right, and the frozen tape two cells shorter:
    one bounce is one row of Pascal's triangle mod 2.

    - The list program ([astep]): the machine between events, as steps on lists of
      letters; [halts_of_list_run] turns a run of it that ends in a halting configuration
      into the halt.
    - Many sweeps at once: the far part of the zone only sees running XORs, and [2^t]
      of them are one running XOR with delay [2^t] ([bulk_block], [flushW_spec]).  The
      far part is kept in two bulks of machine words whose sweeps are put off; a run on
      the small window next to the head ([wrun]) needs only the parity of each bulk
      before each sweep.  These parities are claimed ahead and checked when the bulk is
      flushed ([Reach], [exec_sound], [drive_sound]).
    - The policy ([pol]) chooses the operations and predicts the parities.  It is not
      trusted: a wrong choice makes a check fail.
    - The last stretch ([firstRun], [tail_halts]) follows the machine from the end of the
      list run to the halting transition.

    The final lemma evaluates 245,194,932 steps of the list program and the last stretch
    in one go.

    Trust: [Print Assumptions halt] lists only the Uint63 primitives of the standard
    library and their specifications.  The last step is a native_cast_no_check, as in
    Bellv2.v.  Compiling takes about 2 hours with -native-compiler yes and needs about
    2 GB of memory; all but the last lemma compiles in a few seconds.

    AI assistance: this proof was produced with the help of Claude (Anthropic). *)

From Coq Require Uint63 ZArith List Bool Lia.

(** * Machine words (placed first: the [Uint63] notations clash with BusyCoq's)

    The bulk and the tail of the frozen word are kept as lists of machine integers, 32
    letters per word.  [wbits] reads a word as 32 letters, [pack] writes one. *)

Module Word.
Import Uint63 ZArith List Bool Lia.
Import ListNotations.
Local Open Scope uint63.

Definition idx32 : list int :=
  [0;1;2;3;4;5;6;7;8;9;10;11;12;13;14;15;16;17;18;19;20;21;22;23;24;25;26;27;28;29;30;31].
Definition wbits (x : int) : list bool := map (bit x) idx32.

Fixpoint packn (k : int) (l : list bool) : int :=
  match l with
  | [] => 0
  | b :: l => (b2i b << k) lor packn (k + 1) l
  end.
Definition pack (l : list bool) : int := packn 0 l.

Lemma wbits_lxor x y :
  wbits (x lxor y) = map (fun p => xorb (fst p) (snd p)) (combine (wbits x) (wbits y)).
Proof. unfold wbits, idx32. cbn [map combine fst snd]. now rewrite !lxor_spec. Qed.

Lemma bit_packn l : forall k j, (to_Z k + Z.of_nat (length l) <= 63)%Z -> (to_Z j < 63)%Z ->
  bit (packn k l) j = (k <=? j) && nth (Z.to_nat (to_Z j - to_Z k)) l false.
Proof.
  induction l as [|b l IH]; intros k j Hk Hj; cbn [packn length] in *.
  - rewrite bit_0. destruct (Z.to_nat _); now rewrite andb_false_r.
  - assert (Hb : (0 <= to_Z k < 9223372036854775808)%Z) by apply to_Z_bounded.
    assert (Hk1 : to_Z (k + 1) = (to_Z k + 1)%Z).
    { rewrite add_spec, Z.mod_small; [reflexivity|].
      change wB with 9223372036854775808%Z. change (to_Z 1) with 1%Z. lia. }
    rewrite lor_spec, bit_lsl, bit_b2i.
    rewrite IH; [|rewrite Hk1; lia|exact Hj].
    destruct (lebP (k + 1) j) as [H4|H4]; rewrite Hk1 in H4;
      destruct (ltbP j k) as [H|H]; cbn [orb andb]; try lia.
    + destruct (lebP digits j) as [H1|H1]; [change (to_Z digits) with 63%Z in H1; lia|].
      destruct (lebP k j) as [H2|H2]; [|lia].
      destruct (eqbP (j - k) 0) as [H3|H3].
      * rewrite sub_spec, Z.mod_small in H3 by (change wB with 9223372036854775808%Z; pose proof (to_Z_bounded j); lia).
        change (to_Z 0) with 0%Z in H3. lia.
      * cbn [andb orb].
        replace (Z.to_nat (to_Z j - to_Z k)) with (S (Z.to_nat (to_Z j - to_Z (k + 1)))) by (rewrite Hk1; lia).
        reflexivity.
    + destruct (lebP k j); [lia|]. reflexivity.
    + destruct (lebP digits j) as [H1|H1]; [change (to_Z digits) with 63%Z in H1; lia|].
      destruct (lebP k j) as [H2|H2]; [|lia].
      assert (to_Z j = to_Z k) by lia.
      destruct (eqbP (j - k) 0) as [H3|H3].
      * replace (Z.to_nat (to_Z j - to_Z k)) with O by lia. cbn. now rewrite orb_false_r.
      * exfalso. apply H3. rewrite sub_spec. replace (to_Z j - to_Z k)%Z with 0%Z by lia. reflexivity.
Qed.

Lemma wbits_pack l : length l = 32%nat -> wbits (pack l) = l.
Proof.
  intro H. unfold wbits, idx32, pack. cbn [map].
  rewrite !bit_packn by first [reflexivity | (rewrite H; change (to_Z 0) with 0%Z; lia)].
  do 32 (destruct l as [|? l]; [discriminate|]). destruct l; [|discriminate]. reflexivity.
Qed.

Lemma length_wbits x : length (wbits x) = 32%nat.
Proof. reflexivity. Qed.

(* Lists of words.  [xorW] keeps the longer list, [xorT] has the length of its first
   argument. *)
Fixpoint xorW (a b : list int) : list int :=
  match a, b with
  | [], b => b
  | a, [] => a
  | x :: a, y :: b => (x lxor y) :: xorW a b
  end.

Fixpoint xorT (a p : list int) : list int :=
  match a, p with
  | [], _ => []
  | a, [] => a
  | x :: a, y :: p => (x lxor y) :: xorT a p
  end.

Lemma lxor_cancel x y : (x lxor y) lxor y = x.
Proof.
  apply bit_ext. intro n. rewrite !lxor_spec. now destruct (bit x n), (bit y n).
Qed.

Lemma length_xorT a : forall p, length (xorT a p) = length a.
Proof. induction a as [|x a IH]; intros [|y p]; cbn; auto. Qed.

Lemma xorT_cancel a : forall p t, (length a <= length p)%nat ->
  firstn (length a) (xorW (xorT a p) (p ++ t)) = a.
Proof.
  induction a as [|x a IH]; intros [|y p] t H; cbn in *; try reflexivity; try lia.
  f_equal; [apply lxor_cancel|apply IH; lia].
Qed.

Lemma xorW_T a : forall p, length a = length p -> xorW (xorT a p) p = a.
Proof.
  induction a as [|x a IH]; intros [|y p] H; cbn in *; try reflexivity; try discriminate.
  f_equal; [apply lxor_cancel|apply IH; lia].
Qed.

Lemma xorW_app a : forall b a' b', length a = length b ->
  xorW (a ++ a') (b ++ b') = xorW a b ++ xorW a' b'.
Proof.
  induction a as [|x a IH]; intros [|y b] a' b' H; cbn in *; try reflexivity; try discriminate.
  f_equal. apply IH. lia.
Qed.

(* The running XOR with delay [s]: [y_i = a_i xor y_(i-s)], row by row. *)
Fixpoint runx (fuel s : nat) (prev a : list int) : list int :=
  match fuel with
  | O => []
  | S f =>
    match a with
    | [] => []
    | _ => let r := xorT (firstn s a) prev in r ++ runx f s r (skipn s a)
    end
  end.

Lemma runx_nil f s r : runx f s r [] = [].
Proof. now destruct f. Qed.

Lemma runx_spec fuel s : (0 < s)%nat -> forall prev a, length prev = s ->
  (length a < fuel)%nat ->
  firstn (length a) (xorW (runx fuel s prev a) (prev ++ runx fuel s prev a)) = a /\
  length (runx fuel s prev a) = length a.
Proof.
  intro Hs. induction fuel as [|f IH]; intros prev a Hp Hf; [lia|].
  destruct a as [|x a0]; [now split|].
  remember (x :: a0) as a eqn:Ea.
  assert (E : runx (S f) s prev a =
    xorT (firstn s a) prev ++ runx f s (xorT (firstn s a) prev) (skipn s a)) by (now subst a).
  rewrite E. clear E.
  destruct (Nat.le_gt_cases s (length a)) as [Hl|Hl].
  - assert (H1 : length (firstn s a) = s) by (rewrite length_firstn; lia).
    assert (H2 : length (skipn s a) = (length a - s)%nat) by apply length_skipn.
    destruct (IH (xorT (firstn s a) prev) (skipn s a)) as [I1 I2].
    { now rewrite length_xorT. } { rewrite H2. lia. }
    split.
    + rewrite xorW_app by (now rewrite length_xorT, H1).
      rewrite xorW_T by lia.
      replace (length a) with (length (firstn s a) + length (skipn s a))%nat by lia.
      rewrite firstn_app_2, I1. apply firstn_skipn.
    + rewrite length_app, I2, length_xorT. lia.
  - rewrite (@firstn_all2 _ s a) by lia. rewrite (@skipn_all2 _ s a) by lia. rewrite runx_nil, !app_nil_r. split.
    + apply xorT_cancel. lia.
    + apply length_xorT.
Qed.

Fixpoint packs (k : nat) (l : list bool) : list int :=
  match k with
  | O => []
  | S k => pack (firstn 32 l) :: packs k (skipn 32 l)
  end.

Definition flat (ws : list int) : list bool := flat_map wbits ws.

Lemma length_flat ws : length (flat ws) = (32 * length ws)%nat.
Proof.
  induction ws as [|w ws IH]; [reflexivity|].
  unfold flat in *. cbn [flat_map]. rewrite length_app, IH, length_wbits. cbn [length]. lia.
Qed.

Lemma flat_app a b : flat (a ++ b) = flat a ++ flat b.
Proof. apply flat_map_app. Qed.

Lemma flat_packs k : forall l, length l = (32 * k)%nat -> flat (packs k l) = l.
Proof.
  induction k as [|k IH]; intros l H.
  - destruct l; [reflexivity|discriminate].
  - cbn [packs]. unfold flat in *. cbn [flat_map].
    rewrite wbits_pack by (rewrite length_firstn; lia).
    rewrite IH by (rewrite length_skipn; lia). apply firstn_skipn.
Qed.

Lemma length_packs k : forall l, length (packs k l) = k.
Proof. induction k as [|k IH]; intro l; cbn; auto. Qed.

Definition zerosW (s : nat) : list int := repeat 0 s.

Lemma length_zerosW s : length (zerosW s) = s.
Proof. apply repeat_length. Qed.

Lemma flat_zeros s : flat (zerosW s) = repeat false (32 * s).
Proof.
  unfold zerosW.
  induction s as [|s IH]; [reflexivity|].
  replace (32 * S s)%nat with (32 + 32 * s)%nat by lia.
  rewrite repeat_app. cbn [repeat]. unfold flat in *. cbn [flat_map]. now rewrite IH.
Qed.

Lemma nth_wbits_lxor x y i :
  nth i (wbits (x lxor y)) false = xorb (nth i (wbits x) false) (nth i (wbits y) false).
Proof.
  unfold wbits, idx32. cbn [map].
  do 32 (destruct i as [|i]; [apply lxor_spec|]). now destruct i.
Qed.

Fixpoint eqbl (a b : list bool) : bool :=
  match a, b with
  | [], [] => true
  | x :: a, y :: b => Bool.eqb x y && eqbl a b
  | _, _ => false
  end.

Lemma eqbl_eq a : forall b, eqbl a b = true -> a = b.
Proof.
  induction a as [|x a IH]; intros [|y b] H; cbn in H; try reflexivity; try discriminate.
  apply andb_true_iff in H. destruct H as [H1 H2]. apply eqb_prop in H1. f_equal; auto.
Qed.
(* One sweep of a word: the bits [il] of [w] are read, the outgoing letters are put at
   the bits [k], [k + 1], ... of the result. *)
Fixpoint qsw (c : bool) (w : int) (il : list int) (k : int) (acc : int) : int * bool :=
  match il with
  | [] => (acc, c)
  | i :: il => qsw (xorb c (bit w i)) w il (k + 1) (acc lor (b2i c << k))
  end.

Definition zeroW : int := 0.

End Word.

From BusyCoq Require Import Individual62.
Require Import String.
Require Import Lia List Bool PeanoNat NArith.
Import ListNotations.

Open Scope list.

Definition tm := Eval compute in (TM_from_str "1RB0LE_1RC1RB_1RD0RA_0RE---_1LF1LA_1LA1LF").

Notation "c -->* c'" := (c -[ tm ]->* c') (at level 40).
Notation "c -->+ c'" := (c -[ tm ]->+ c') (at level 40).

(* Words are listed nearest the head first. *)
Definition lt (a : bool) : list Sym := if a then [0; 1; 1; 1]%sym else [1; 1; 1; 1]%sym.

Fixpoint zl (ws : list bool) (s : side) : side :=
  match ws with
  | [] => s
  | a :: ws => lt a *> zl ws s
  end.

Fixpoint sx (q : bool) (ws : list bool) : list bool :=
  match ws with
  | [] => []
  | a :: ws => xorb q a :: sx (xorb q a) ws
  end.

Definition tmap (ws : list bool) : list bool := true :: sx true ws.

Fixpoint par (q : bool) (ws : list bool) : bool :=
  match ws with
  | [] => q
  | a :: ws => par (xorb q a) ws
  end.

(* The left sweep carries a parity: E is odd, F is even. *)
Definition pst (q : bool) : Q := if q then E else F.
Definition ol (q : bool) : list Sym := if q then [0; 1; 0; 1]%sym else [1; 1; 1; 1]%sym.
Definition rl (q : bool) : list Sym := if q then [1; 1; 0; 1]%sym else [1; 1; 1; 1]%sym.

Fixpoint sweepR (q : bool) (ws : list bool) (r : side) : side :=
  match ws with
  | [] => r
  | a :: ws => sweepR (xorb q a) ws (ol (xorb q a) *> r)
  end.

Fixpoint rsweepL (q : bool) (ws : list bool) (l : side) : side :=
  match ws with
  | [] => l
  | a :: ws => rl (xorb q a) *> rsweepL (xorb q a) ws l
  end.

Lemma sweep ws s : forall q r,
  zl ws s <{{pst q}} r -->* s <{{pst (par q ws)}} sweepR q ws r.
Proof.
  induction ws as [|a ws IH]; intros q r.
  - finish.
  - eapply evstep_trans; [|apply IH].
    cbn [zl]. destruct (zl ws s) as [y Y]. destruct a, q; execute.
Qed.

Lemma rsweep ws : forall q l r,
  l {{B}}> sweepR q ws r -->* rsweepL q ws l {{B}}> r.
Proof.
  induction ws as [|a ws IH]; intros q l r.
  - finish.
  - cbn [sweepR rsweepL]. eapply evstep_trans; [apply IH|].
    destruct (xorb q a); execute.
Qed.

(* The tape left of the zone: blank, or a single 1. *)
Definition pre (p : bool) : side := if p then [1]%sym *> const 0 else const 0.

Lemma lend p q r :
  pre p <{{pst q}} r -->* [1; 1]%sym *> pre (xorb p q) {{B}}> r.
Proof.
  destruct p, q; unfold pre, pst; es.
Qed.

Lemma regroup ws : forall q s,
  rsweepL q ws ([1; 1]%sym *> s) = [1; 1]%sym *> zl (sx q ws) s.
Proof.
  induction ws as [|a ws IH]; intros q s.
  - reflexivity.
  - cbn [rsweepL sx zl]. rewrite IH. destruct (xorb q a); reflexivity.
Qed.

Definition npre (p : bool) (ws : list bool) : bool := xorb p (par true ws).

(* One bounce. *)
Lemma bounce ws p r :
  zl ws (pre p) {{A}}> [1; 1; 1]%sym *> r -->+
  zl (tmap ws) (pre (npre p ws)) {{A}}> [1]%sym *> r.
Proof.
  eapply progress_evstep_trans with (c' := zl ws (pre p) <{{pst true}} [0; 1; 1]%sym *> r).
  { destruct (zl ws (pre p)) as [y Y]. execute. }
  eapply evstep_trans; [apply sweep|].
  eapply evstep_trans; [apply lend|].
  eapply evstep_trans; [apply rsweep|].
  rewrite regroup. unfold npre, tmap. cbn [zl lt]. execute.
Qed.

(* A frozen block of 2k+1 cells gives k bounces. *)
Fixpoint titer (k : nat) (ws : list bool) : list bool :=
  match k with
  | O => ws
  | S k => titer k (tmap ws)
  end.

Lemma bounces k : forall ws p r, exists p',
  zl ws (pre p) {{A}}> [1]%sym *> [1; 1]%sym ^^ k *> r -->*
  zl (titer k ws) (pre p') {{A}}> [1]%sym *> r.
Proof.
  induction k as [|k IH]; intros ws p r.
  - exists p. finish.
  - destruct (IH (tmap ws) (npre p ws) r) as [p' H]. exists p'.
    eapply evstep_trans; [|apply H].
    apply progress_evstep. pose proof (bounce ws p ([1; 1]%sym ^^ k *> r)) as B.
    cbn [lpow]. rewrite Str_app_assoc. exact B.
Qed.

(* If the block is followed by 0 1, the next right sweep ends with B on 0 0 1. *)
Lemma halts_of_odd k ws p r :
  halts tm (zl ws (pre p) {{A}}> [1]%sym *> [1; 1]%sym ^^ k *> [0; 1]%sym *> r).
Proof.
  destruct (bounces k ws p ([0; 1]%sym *> r)) as [p' H].
  eapply halts_evstep; [|apply H].
  eapply halts_evstep with
    (c' := zl (titer k ws) (pre p') <{{pst true}} [0; 0; 1]%sym *> r).
  2:{ destruct (zl (titer k ws) (pre p')) as [y Y]. execute. }
  eapply halts_evstep; [|apply sweep].
  eapply halts_evstep; [|apply lend].
  eapply halts_evstep; [|apply rsweep].
  solve_halt.
Qed.

(* The first right turn from blank tape (step 48): tape 1 11 11 11 10 11 10 A> 1. *)
Lemma start :
  c0 -->* [0; 1; 1; 1; 0; 1; 1; 1; 1; 1; 1; 1; 1]%sym *> const 0 {{A}}> [1]%sym *> const 0.
Proof.
  first [solve_init | es].
Qed.


(** ** The list program

    From here on words are in 2-cell letters, nearest the head first: [false] is [11];
    [true] is [10] left of the head and [01] right of it.  A state of the list program is
    a right turn of the machine: [T] is an ordinary turn, [T2] a turn while a lone 1
    separates a near part from a far part of the zone, [EO] a turn on the last 1 of the
    tape.  [astep] computes the next right turn on lists, and each of its steps is a
    stretch of the machine's run ([astep_sim]). *)

Definition lt2 (x : bool) : list Sym := if x then [0; 1]%sym else [1; 1]%sym.

Fixpoint zl2 (ws : list bool) (s : side) : side :=
  match ws with
  | [] => s
  | x :: ws => lt2 x *> zl2 ws s
  end.

Lemma zl2_app xs ys s : zl2 (xs ++ ys) s = zl2 xs (zl2 ys s).
Proof.
  induction xs as [|a xs IH]; cbn [zl2 app]; [reflexivity|now rewrite IH].
Qed.

(* The left sweep: the running XOR, never an early turn. *)
Lemma sweep2 ws s : forall q r,
  zl2 ws s <{{pst q}} r -->* s <{{pst (par q ws)}} zl2 (rev (sx q ws)) r.
Proof.
  induction ws as [|a ws IH]; intros q r.
  - finish.
  - cbn [sx par rev]. rewrite zl2_app. eapply evstep_trans; [|apply IH].
    cbn [zl2]. destruct (zl2 ws s) as [y Y]. destruct a, q; execute.
Qed.

(* The right sweep is in B (even) or A (odd); A on [11] is the next right turn. *)
Definition fst (e : bool) : Q := if e then A else B.

Fixpoint rswL (e : bool) (W xs : list bool) : list bool * bool * option (list bool) :=
  match xs with
  | [] => (W, e, None)
  | x :: xs => if e && negb x then (W, e, Some xs) else rswL (xorb e x) (xorb e x :: W) xs
  end.

Definition rswC (Sl R : side) (x : list bool * bool * option (list bool)) : Q * tape :=
  match x with
  | (W, _, Some r) => zl2 W Sl {{A}}> lt2 false *> zl2 r R
  | (W, e, None) => zl2 W Sl {{fst e}}> R
  end.

Lemma rs_from xs : forall e W Sl R,
  zl2 W Sl {{fst e}}> zl2 xs R -->* rswC Sl R (rswL e W xs).
Proof.
  induction xs as [|x xs IH]; intros e W Sl R.
  - finish.
  - cbn [rswL]. destruct (e && negb x) eqn:H.
    + destruct e, x; try discriminate. finish.
    + eapply evstep_trans; [|apply IH]. cbn [zl2].
      destruct e, x; try discriminate; execute.
Qed.

Definition rt := pre.

Definition Zt (Z : option (list bool)) (p : bool) : side :=
  match Z with
  | None => pre p
  | Some Fa => [1]%sym *> zl2 Fa (pre p)
  end.

Inductive AS :=
| T (w : list bool) (p : bool) (s : list bool) (r : bool)
| T2 (N Fa : list bool) (p : bool) (s : list bool) (r : bool)
| EO (W : list bool) (Z : option (list bool)) (p : bool).

Definition cfg (a : AS) : Q * tape :=
  match a with
  | T w p s r => zl2 w (pre p) {{A}}> lt2 false *> zl2 s (rt r)
  | T2 N Fa p s r => zl2 N ([1]%sym *> zl2 Fa (pre p)) {{A}}> lt2 false *> zl2 s (rt r)
  | EO W Z p => zl2 W (Zt Z p) {{A}}> [1]%sym *> const 0
  end.

(* The right end of the tape. *)
Definition endS (W : list bool) (e r : bool) (Z : option (list bool)) (p : bool) : option AS :=
  match e, r, Z with
  | false, false, None => Some (T2 [] W p [] true)
  | false, false, Some _ => None
  | true, true, Z => Some (EO W Z p)
  | _, _, None => Some (T (false :: W) p [] true)
  | _, _, Some Fa => Some (T2 (false :: W) Fa p [] true)
  end.

Lemma end_F_blank l : l {{B}}> const 0 -->* [1]%sym *> l {{A}}> [1; 1; 1]%sym *> const 0.
Proof. es. Qed.
Lemma end_E_blank l : l {{A}}> const 0 -->* [1; 1]%sym *> l {{A}}> [1; 1; 1]%sym *> const 0.
Proof. es. Qed.
Lemma end_F_one l :
  l {{B}}> [1]%sym *> const 0 -->* [1; 1]%sym *> l {{A}}> [1; 1; 1]%sym *> const 0.
Proof. es. Qed.

Lemma endS_sim W e r Z p b : endS W e r Z p = Some b ->
  zl2 W (Zt Z p) {{fst e}}> rt r -->* cfg b.
Proof.
  destruct e, r, Z; cbn [endS]; intro H; inversion H; subst; clear H;
    cbn [cfg fst rt pre Zt zl2 lt2];
    first [apply end_F_blank | apply end_E_blank | apply end_F_one | finish].
Qed.

Definition fromSweep (Z : option (list bool)) (p r : bool)
    (x : list bool * bool * option (list bool)) : option AS :=
  match x with
  | (W, _, Some r') => Some (match Z with None => T W p r' r | Some Fa => T2 W Fa p r' r end)
  | (W, e, None) => endS W e r Z p
  end.

Lemma fromSweep_sim Z p r x b : fromSweep Z p r x = Some b ->
  rswC (Zt Z p) (rt r) x -->* cfg b.
Proof.
  destruct x as [[W e] [r'|]]; cbn [fromSweep rswC].
  - intro H; inversion H; subst; clear H. destruct Z; finish.
  - apply endS_sim.
Qed.

(* A bounce with no lone 1 in the zone. *)
Definition coreP (w : list bool) (p : bool) (t : list bool) (r : bool) : option AS :=
  fromSweep None (xorb p (par true w)) r (rswL false [false] (rev (sx true w) ++ t)).

Lemma coreP_sim w p t r b : coreP w p t r = Some b ->
  zl2 w (pre p) <{{pst true}} zl2 t (rt r) -->* cfg b.
Proof.
  intro H.
  eapply evstep_trans; [apply sweep2|].
  eapply evstep_trans; [apply lend|].
  rewrite <- zl2_app.
  eapply evstep_trans; [apply (rs_from _ false [false])|].
  apply (fromSweep_sim None), H.
Qed.

(* A bounce with the lone 1 and far part [Fa] beyond the near part [N]. *)
Fixpoint coreO (N Fa : list bool) (p : bool) (t : list bool) (r : bool) : option AS :=
  match Fa with
  | [] => if p then coreP (N ++ [false]) false t r else coreP N true t r
  | false :: Fa => coreO (N ++ [false]) Fa p t r
  | true :: Fa' =>
    if par true N then
      fromSweep (Some (false :: Fa')) p r (rswL false [] (rev (sx true N) ++ t))
    else
      match rswL false [false] (rev (sx false Fa)) with
      | (W1, false, None) =>
        fromSweep (Some W1) (xorb p (par false Fa)) r (rswL false [] (rev (sx true N) ++ t))
      | _ => None
      end
  end.

Lemma o_even X r : [1]%sym *> X <{{F}} r -->* X <{{F}} [1]%sym *> r.
Proof. destruct X. execute. Qed.
Lemma o_odd_turn X r : [1; 0; 1]%sym *> X <{{E}} r -->* [1; 1; 1]%sym *> X {{B}}> r.
Proof. execute. Qed.

Lemma coreO_sim Fa : forall N p t r b, coreO N Fa p t r = Some b ->
  zl2 N ([1]%sym *> zl2 Fa (pre p)) <{{pst true}} zl2 t (rt r) -->* cfg b.
Proof.
  induction Fa as [|x Fa IH]; intros N p t r b H.
  - cbn [coreO] in H. destruct p.
    + replace (zl2 N ([1]%sym *> zl2 [] (pre true))) with (zl2 (N ++ [false]) (pre false))
        by (rewrite zl2_app; reflexivity).
      apply coreP_sim, H.
    + apply (coreP_sim N true), H.
  - destruct x.
    + cbn [coreO] in H.
      eapply evstep_trans; [apply sweep2|].
      destruct (par true N).
      * cbn [pst zl2 lt2].
        eapply evstep_trans; [apply (o_odd_turn (zl2 Fa (pre p)))|].
        rewrite <- zl2_app.
        eapply evstep_trans; [apply (rs_from _ false [] ([1]%sym *> zl2 (false :: Fa) (pre p)))|].
        apply (fromSweep_sim (Some (false :: Fa))), H.
      * cbn [pst].
        eapply evstep_trans; [apply o_even|].
        eapply evstep_trans; [apply (sweep2 (true :: Fa) (pre p) false)|].
        eapply evstep_trans; [apply lend|].
        eapply evstep_trans; [apply (rs_from _ false [false])|].
        destruct (rswL false [false] (rev (sx false (true :: Fa)))) as [[W1 [|]] [r1|]];
          try discriminate.
        cbn [rswC fst]. rewrite <- zl2_app.
        eapply evstep_trans with
          (c' := zl2 [] ([1]%sym *> zl2 W1 (pre (xorb p (par false (true :: Fa))))) {{fst false}}>
                zl2 (rev (sx true N) ++ t) (rt r)).
        { cbn [zl2 fst]. execute. }
        eapply evstep_trans; [apply rs_from|].
        apply (fromSweep_sim (Some W1)), H.
    + cbn [coreO] in H.
      replace (zl2 N ([1]%sym *> zl2 (false :: Fa) (pre p)))
        with (zl2 (N ++ [false]) ([1]%sym *> zl2 Fa (pre p))) by (rewrite zl2_app; reflexivity).
      apply IH, H.
Qed.

Definition astep (a : AS) : option AS :=
  match a with
  | T w p s r => coreP w p (true :: s) r
  | T2 N Fa p s r => coreO N Fa p (true :: s) r
  | EO W None p => coreP W p [] false
  | EO W (Some Fa) p => coreO W Fa p [] false
  end.

Lemma astep_sim a b : astep a = Some b -> cfg a -->* cfg b.
Proof.
  destruct a as [w p s r|N Fa p s r|W [Fa|] p]; cbn [astep]; intro H.
  - eapply evstep_trans; [|apply (coreP_sim _ _ _ _ _ H)].
    cbn [cfg zl2 lt2 pst]. destruct (zl2 w (pre p)). execute.
  - eapply evstep_trans; [|apply (coreO_sim _ _ _ _ _ _ H)].
    cbn [cfg zl2 lt2 pst]. destruct (zl2 N _). execute.
  - eapply evstep_trans; [|apply (coreO_sim _ _ _ _ _ _ H)].
    cbn [cfg Zt zl2 rt pre pst]. destruct (zl2 W _). rewrite (const_unfold _ 0) at 1. execute.
  - eapply evstep_trans; [|apply (coreP_sim _ _ _ _ _ H)].
    cbn [cfg Zt zl2 rt pre pst]. destruct (zl2 W _). rewrite (const_unfold _ 0) at 1. execute.
Qed.

Fixpoint arun (k : nat) (a : AS) : option AS :=
  match k with
  | O => Some a
  | S k => match arun k a with Some b => astep b | None => None end
  end.

Lemma arun_sim k : forall a b, arun k a = Some b -> cfg a -->* cfg b.
Proof.
  induction k as [|k IH]; intros a b H; cbn [arun] in H.
  - inversion H. finish.
  - destruct (arun k a) as [c|] eqn:E; [|discriminate].
    eapply evstep_trans; [apply (IH _ _ E)|apply astep_sim, H].
Qed.

(* The first right turn from blank tape is a state of the list program. *)
Definition S0 : AS := EO [true; false; true; false; false; false] None true.

Lemma start_cfg : c0 -->* cfg S0.
Proof. exact start. Qed.

(* The halt as two finite statements: a run of the list program, and a halt from its
   last tape. *)
Lemma halts_of_list_run k a : arun k S0 = Some a -> halts tm (cfg a) -> halts tm c0.
Proof.
  intros H1 H2. eapply halts_evstep; [exact H2|].
  eapply evstep_trans; [apply start_cfg|apply (arun_sim _ _ _ H1)].
Qed.

(** ** A sweep of the far list, read from its far end

    [astep] sweeps the zone [w] as [rswL false [false] (rev (sx true w) ++ t)].  Read from
    the far end the swept input is [qs c (rev w)], which is causal, so the sweep splits at
    any position.  Over a part whose even positions are all [false] ([il U]) the sweep
    never stops and maps the odd positions by the same [qs]. *)

Fixpoint qs (c : bool) (z : list bool) : list bool :=
  match z with
  | [] => []
  | x :: z => c :: qs (xorb c x) z
  end.

Lemma qs_app z1 : forall c z2, qs c (z1 ++ z2) = qs c z1 ++ qs (par c z1) z2.
Proof.
  induction z1 as [|x z1 IH]; intros c z2; cbn [qs par app]; [reflexivity|now rewrite IH].
Qed.

Lemma par_app w1 : forall q w2, par q (w1 ++ w2) = par (par q w1) w2.
Proof.
  induction w1 as [|a w1 IH]; intros q w2; cbn [par app]; [reflexivity|apply IH].
Qed.

Lemma par_xorb w : forall q a, par (xorb q a) w = xorb (par q w) a.
Proof.
  induction w as [|b w IH]; intros q a; cbn [par]; [reflexivity|].
  rewrite <- IH. f_equal. destruct q, a, b; reflexivity.
Qed.

Lemma par_rev w : forall q, par q (rev w) = par q w.
Proof.
  induction w as [|a w IH]; intro q; cbn [rev par]; [reflexivity|].
  rewrite par_app, IH. cbn [par]. now rewrite par_xorb.
Qed.

Lemma par_par w x : par (par x w) w = x.
Proof.
  revert x. induction w as [|b w IH]; intro x; cbn [par]; [reflexivity|].
  rewrite (par_xorb w (par (xorb x b) w) b), IH. destruct x, b; reflexivity.
Qed.

Lemma sx_rev w : forall q, rev (sx q w) = qs (par q w) (rev w).
Proof.
  induction w as [|a w IH]; intro q; cbn [sx par rev]; [reflexivity|].
  rewrite IH, qs_app, par_rev. cbn [qs]. now rewrite par_par.
Qed.

Lemma rswL_app xs : forall e W ys W' e',
  rswL e W xs = (W', e', None) -> rswL e W (xs ++ ys) = rswL e' W' ys.
Proof.
  induction xs as [|x xs IH]; intros e W ys W' e' H; cbn [rswL app] in *.
  - now inversion H.
  - destruct (e && negb x); [discriminate|now apply IH].
Qed.

Fixpoint il (U : list bool) : list bool :=
  match U with
  | [] => []
  | u :: U => false :: u :: il U
  end.

Lemma par_il U : forall q, par q (il U) = par q U.
Proof.
  induction U as [|u U IH]; intro q; cbn [il par]; [reflexivity|].
  rewrite xorb_false_r. apply IH.
Qed.

Lemma bulk_sweep U : forall c W,
  rswL false (false :: W) (qs c (il U)) = (false :: (rev (il (qs c U)) ++ W), false, None).
Proof.
  induction U as [|u U IH]; intros c W.
  - reflexivity.
  - cbn [il qs]. rewrite xorb_false_r.
    destruct c; cbn [rswL andb negb xorb]; rewrite IH; cbn [rev]; now rewrite <- !app_assoc.
Qed.

Lemma split_sweep U win t c :
  rswL false [false] (qs c (il U ++ win) ++ t) =
  rswL false (false :: rev (il (qs c U))) (qs (par c U) win ++ t).
Proof.
  rewrite qs_app, <- app_assoc.
  rewrite (rswL_app _ _ _ _ _ _ (bulk_sweep U c [])), par_il, app_nil_r. reflexivity.
Qed.

(** ** Many sweeps of the bulk at once

    A stream [f : nat -> bool] is a power series over GF(2).  With [D f = f + y f], one
    sweep [Q c] of the bulk satisfies [D (Q c f) = y f + c], so after the sweeps [cs]
    [D^n (Rn cs f) = y^n f + Cs cs] ([Dn_Rn]).  [D^n] is injective on prefixes
    ([agree_of_Dn]), so a candidate for the bulk after the sweeps that passes this one
    equation is right ([bulk_block]), and the parity each sweep carries out of the bulk is
    read back from the candidate's bits above the bulk ([back]). *)

Open Scope nat_scope.

Definition Ser := nat -> bool.

Definition sh (f : Ser) : Ser := fun i => match i with O => false | S i => f i end.
Definition shn (k : nat) (f : Ser) : Ser := fun i => if Nat.ltb i k then false else f (i - k).
Definition xr (f g : Ser) : Ser := fun i => xorb (f i) (g i).
Definition dl (c : bool) : Ser := fun i => match i with O => c | S _ => false end.
Definition D (f : Ser) : Ser := xr f (sh f).

Fixpoint Dn (n : nat) (f : Ser) : Ser :=
  match n with
  | O => f
  | S n => D (Dn n f)
  end.

Fixpoint Q (c : bool) (f : Ser) (i : nat) : bool :=
  match i with
  | O => c
  | S i => xorb (Q c f i) (f i)
  end.

Fixpoint Rn (cs : list bool) (f : Ser) : Ser :=
  match cs with
  | [] => f
  | c :: cs => Rn cs (Q c f)
  end.

Fixpoint Cs (cs : list bool) : Ser :=
  match cs with
  | [] => fun _ => false
  | c :: cs => xr (shn (length cs) (dl c)) (D (Cs cs))
  end.

Lemma D_ext f g : (forall i, f i = g i) -> forall i, D f i = D g i.
Proof. intros H i. unfold D, xr, sh. rewrite H. destruct i; [|rewrite H]; reflexivity. Qed.

Lemma Dn_ext n : forall f g, (forall i, f i = g i) -> forall i, Dn n f i = Dn n g i.
Proof.
  induction n as [|n IH]; intros f g H; cbn [Dn]; [exact H|]. apply D_ext, IH, H.
Qed.

Lemma D_xr f g i : D (xr f g) i = xr (D f) (D g) i.
Proof.
  unfold D, xr, sh. destruct i.
  - destruct (f 0), (g 0); reflexivity.
  - destruct (f (S i)), (g (S i)), (f i), (g i); reflexivity.
Qed.

Lemma D_shn k f i : D (shn k f) i = shn k (D f) i.
Proof.
  unfold D, xr, sh, shn. destruct i as [|i].
  - destruct k; cbn; rewrite ?xorb_false_r; reflexivity.
  - destruct (Nat.ltb_spec (S i) k), (Nat.ltb_spec i k); try lia.
    + reflexivity.
    + replace (S i - k) with 0 by lia. reflexivity.
    + replace (S i - k) with (S (i - k)) by lia. reflexivity.
Qed.

Lemma Dn_xr n : forall f g i, Dn n (xr f g) i = xr (Dn n f) (Dn n g) i.
Proof.
  induction n as [|n IH]; intros f g i; cbn [Dn]; [reflexivity|].
  rewrite (D_ext _ _ (IH f g)). apply D_xr.
Qed.

Lemma Dn_add a b f : forall i, Dn (a + b) f i = Dn a (Dn b f) i.
Proof. induction a as [|a IH]; cbn [Dn Nat.add]; [reflexivity|apply D_ext, IH]. Qed.

Lemma Q_D c f i : D (Q c f) i = xr (sh f) (dl c) i.
Proof.
  unfold D, xr, sh, dl. destruct i; cbn [Q].
  - destruct c; reflexivity.
  - destruct (Q c f i), (f i); reflexivity.
Qed.

Lemma Dn_Rn cs : forall f i,
  Dn (length cs) (Rn cs f) i = xr (shn (length cs) f) (Cs cs) i.
Proof.
  induction cs as [|c cs IH]; intros f i; cbn [length Dn Rn Cs].
  - unfold xr, shn. cbn. now rewrite Nat.sub_0_r, xorb_false_r.
  - rewrite (D_ext _ _ (IH (Q c f))), D_xr. unfold xr at 1 2 3.
    rewrite D_shn. unfold shn at 1 2 3.
    destruct (Nat.ltb_spec i (length cs)), (Nat.ltb_spec i (S (length cs))); try lia.
    + reflexivity.
    + rewrite Q_D. unfold xr, sh, dl. replace (i - length cs) with 0 by lia.
      replace (i - S (length cs)) with 0 in * by lia. cbn.
      destruct c, (D (Cs cs) i); reflexivity.
    + rewrite Q_D. unfold xr, sh, dl.
      replace (i - length cs) with (S (i - S (length cs))) by lia.
      destruct (f _), (D (Cs cs) i); reflexivity.
Qed.

Lemma agree_of_D M g h :
  (forall i, i < M -> D g i = D h i) -> forall i, i < M -> g i = h i.
Proof.
  intros H i. induction i as [|i IH]; intro Hi.
  - specialize (H 0 Hi). unfold D, xr, sh in H. now rewrite !xorb_false_r in H.
  - specialize (H (S i) Hi). unfold D, xr, sh in H. rewrite IH in H by lia.
    destruct (g (S i)), (h (S i)), (h i); cbn in H; congruence.
Qed.

Lemma agree_of_Dn n M : forall g h,
  (forall i, i < M -> Dn n g i = Dn n h i) -> forall i, i < M -> g i = h i.
Proof.
  induction n as [|n IH]; intros g h H; cbn [Dn] in H; [exact H|].
  apply IH. apply agree_of_D, H.
Qed.

(* Lists and streams. *)
Definition ofL (l : list bool) : Ser := fun i => nth i l false.

Lemma Q_congr c f g : forall i, (forall j, j < i -> f j = g j) -> Q c f i = Q c g i.
Proof.
  induction i as [|i IH]; intro H; cbn [Q]; [reflexivity|].
  rewrite IH, (H i) by (intros; auto with arith). reflexivity.
Qed.

Lemma length_qs U : forall c, length (qs c U) = length U.
Proof. induction U as [|x U IH]; intro c; cbn [qs length]; [reflexivity|now rewrite IH]. Qed.

Lemma Q_cons c x z : forall i, Q c (ofL (x :: z)) (S i) = Q (xorb c x) (ofL z) i.
Proof.
  induction i as [|i IH]; [reflexivity|].
  change (xorb (Q c (ofL (x :: z)) (S i)) (ofL z i) = xorb (Q (xorb c x) (ofL z) i) (ofL z i)).
  now rewrite IH.
Qed.

Lemma qs_Q U : forall c i, i < length U -> nth i (qs c U) false = Q c (ofL U) i.
Proof.
  induction U as [|x U IH]; intros c i H; cbn [length] in H; [lia|].
  destruct i; [reflexivity|]. rewrite Q_cons. cbn [qs nth]. apply IH. lia.
Qed.

Lemma par_Q U : forall c, par c U = Q c (ofL U) (length U).
Proof.
  induction U as [|x U IH]; intro c; [reflexivity|].
  cbn [length par]. rewrite Q_cons. apply IH.
Qed.

Fixpoint rnL (cs U : list bool) : list bool :=
  match cs with
  | [] => U
  | c :: cs => rnL cs (qs c U)
  end.

(* The parity each sweep carries out of the bulk. *)
Fixpoint parsL (cs U : list bool) : list bool :=
  match cs with
  | [] => []
  | c :: cs => par c U :: parsL cs (qs c U)
  end.

Fixpoint parsS (m : nat) (cs : list bool) (f : Ser) : list bool :=
  match cs with
  | [] => []
  | c :: cs => Q c f m :: parsS m cs (Q c f)
  end.

Lemma rows_bridge m cs : forall U f, length U = m ->
  (forall i, i < m -> nth i U false = f i) ->
  length (rnL cs U) = m /\ (forall i, i < m -> nth i (rnL cs U) false = Rn cs f i) /\
  parsL cs U = parsS m cs f.
Proof.
  induction cs as [|c cs IH]; intros U f Hl H; cbn [rnL Rn parsL parsS].
  - auto.
  - assert (Hq : forall i, i < m -> nth i (qs c U) false = Q c f i).
    { intros i Hi. rewrite qs_Q by lia. apply Q_congr. intros j Hj. apply H. lia. }
    assert (Hp : par c U = Q c f m).
    { rewrite par_Q, Hl. apply Q_congr, H. }
    destruct (IH (qs c U) (Q c f)) as (h1 & h2 & h3); [now rewrite length_qs|exact Hq|].
    repeat split; [exact h1|exact h2|now rewrite Hp, h3].
Qed.

(* Reading the rows back. *)
Definition un (h : Ser) : Ser := fun i => xorb (h (S i)) (h i).

Fixpoint unn (n : nat) (h : Ser) : Ser :=
  match n with
  | O => h
  | S n => un (unn n h)
  end.

Definition shl (m : nat) (h : Ser) : Ser := fun i => h (m + i).

Fixpoint back (n : nat) (h : Ser) : list bool :=
  match n with
  | O => []
  | S n => back n (un h) ++ [h 0]
  end.

Lemma un_ext f g : (forall i, f i = g i) -> forall i, un f i = un g i.
Proof. intros H i. unfold un. now rewrite !H. Qed.

Lemma unn_ext n : forall f g, (forall i, f i = g i) -> forall i, unn n f i = unn n g i.
Proof. induction n as [|n IH]; intros f g H; cbn [unn]; [exact H|]. apply un_ext, IH, H. Qed.

Lemma un_Q c f i : un (Q c f) i = f i.
Proof. unfold un. cbn [Q]. destruct (Q c f i), (f i); reflexivity. Qed.

Lemma unn_un n : forall h i, unn n (un h) i = un (unn n h) i.
Proof.
  induction n as [|n IH]; intros h i; cbn [unn]; [reflexivity|]. apply un_ext, IH.
Qed.

Lemma unn_Rn cs : forall f i, unn (length cs) (Rn cs f) i = f i.
Proof.
  induction cs as [|c cs IH]; intros f i; cbn [length unn Rn]; [reflexivity|].
  rewrite (un_ext _ _ (IH (Q c f))). apply un_Q.
Qed.

Lemma unn_shl n m : forall h i, unn n (shl m h) i = unn n h (m + i).
Proof.
  induction n as [|n IH]; intros h i; cbn [unn]; [reflexivity|].
  unfold un. rewrite !IH. now rewrite Nat.add_succ_r.
Qed.

Lemma back_succ n : forall h, back (S n) h = unn n h 0 :: back n h.
Proof.
  induction n as [|n IH]; intro h; [reflexivity|].
  change (back (S n) (un h) ++ [h 0] = unn (S n) h 0 :: (back n (un h) ++ [h 0])).
  rewrite IH. cbn [app unn]. now rewrite unn_un.
Qed.

Lemma parsS_back m cs : forall f, parsS m cs f = back (length cs) (shl m (Rn cs f)).
Proof.
  induction cs as [|c cs IH]; intro f; cbn [parsS length Rn]; [reflexivity|].
  rewrite back_succ, IH. f_equal.
  rewrite unn_shl, unn_Rn. now rewrite Nat.add_0_r.
Qed.

Lemma back_congr n : forall h h', (forall i, i < n -> h i = h' i) -> back n h = back n h'.
Proof.
  induction n as [|n IH]; intros h h' H; cbn [back]; [reflexivity|].
  rewrite (H 0) by lia. f_equal. apply IH. intros i Hi. unfold un.
  now rewrite (H (S i)), (H i) by lia.
Qed.

Definition take (Y : Ser) (m : nat) : list bool := map Y (seq 0 m).

Lemma nth_ext_bool (l1 l2 : list bool) : length l1 = length l2 ->
  (forall i, i < length l1 -> nth i l1 false = nth i l2 false) -> l1 = l2.
Proof. intros H1 H2. apply (nth_ext _ _ false false H1 H2). Qed.

Lemma nth_take Y m i : i < m -> nth i (take Y m) false = Y i.
Proof.
  intro H. unfold take.
  rewrite (nth_indep _ false (Y 0)) by now rewrite length_map, length_seq.
  rewrite map_nth, seq_nth by lia. reflexivity.
Qed.

(* One checked equation gives the bulk after the sweeps [cs] and the parities. *)
Theorem bulk_block m U cs (Y : Ser) : length U = m ->
  (forall i, i < m + length cs ->
     Dn (length cs) Y i = xorb (shn (length cs) (ofL U) i) (Cs cs i)) ->
  rnL cs U = take Y m /\ parsL cs U = back (length cs) (shl m Y).
Proof.
  intros Hl Hc.
  destruct (rows_bridge m cs U (ofL U) Hl (fun i _ => eq_refl)) as (h1 & h2 & h3).
  assert (HY : forall i, i < m + length cs -> Y i = Rn cs (ofL U) i).
  { apply (agree_of_Dn (length cs)). intros i Hi. rewrite Dn_Rn. apply Hc, Hi. }
  split.
  - apply nth_ext_bool.
    + rewrite h1. unfold take. now rewrite length_map, length_seq.
    + intros i Hi. rewrite h1 in Hi. rewrite h2, nth_take, HY by lia. reflexivity.
  - rewrite h3, parsS_back. apply back_congr. intros i Hi. unfold shl.
    symmetry. apply HY. lia.
Qed.

(** ** The list program on a truncated state

    The left sweep runs from the near end, so what it does to the near part of the far
    list does not depend on the far end of it (the bulk, [rev (il U)]), and the right
    sweep leaves the bulk in state [false].  So [astep] on the full state is [astep] on
    the state without the bulk, with the prefix bit XORed by the parity of the bulk.  The
    same holds for a tail of the frozen word that the right sweep does not reach. *)

Definition addB (B : list bool) (a : AS) : AS :=
  match a with
  | T w p s r => T (w ++ B) p s r
  | T2 N Fa p s r => T2 N (Fa ++ B) p s r
  | EO W None p => EO (W ++ B) None p
  | EO W (Some Fa) p => EO W (Some (Fa ++ B)) p
  end.

Definition xorP (x : bool) (a : AS) : AS :=
  match a with
  | T w p s r => T w (xorb p x) s r
  | T2 N Fa p s r => T2 N Fa (xorb p x) s r
  | EO W Z p => EO W Z (xorb p x)
  end.

Definition addS (Sx : list bool) (a : AS) : AS :=
  match a with
  | T w p s r => T w p (s ++ Sx) r
  | T2 N Fa p s r => T2 N Fa p (s ++ Sx) r
  | EO W Z p => EO W Z p
  end.

Definition sOf (a : AS) : list bool :=
  match a with
  | T _ _ s _ => s
  | T2 _ _ _ s _ => s
  | EO _ _ _ => []
  end.

Definition hasS (a : AS) : bool := match a with EO _ _ _ => false | _ => true end.

Definition apB (B : list bool) (x : list bool * bool * option (list bool)) :=
  match x with (W, e, ro) => (W ++ B, e, ro) end.

Lemma rswL_acc xs : forall e W B, rswL e (W ++ B) xs = apB B (rswL e W xs).
Proof.
  induction xs as [|x xs IH]; intros e W B; cbn [rswL]; [reflexivity|].
  destruct (e && negb x); [reflexivity|]. apply (IH (xorb e x) (xorb e x :: W) B).
Qed.

Lemma rswL_stop xs : forall e W W' e' r ys,
  rswL e W xs = (W', e', Some r) -> rswL e W (xs ++ ys) = (W', e', Some (r ++ ys)).
Proof.
  induction xs as [|x xs IH]; intros e W W' e' r ys H; cbn [rswL app] in *; [discriminate|].
  destruct (e && negb x); [now inversion H|now apply IH].
Qed.

Lemma fs_none_B B p r x :
  fromSweep None p r (apB B x) = option_map (addB B) (fromSweep None p r x).
Proof. destruct x as [[W e] [r'|]]; [reflexivity|]. destruct e, r; reflexivity. Qed.

Lemma fs_some_B B Fa p r x :
  fromSweep (Some (Fa ++ B)) p r x = option_map (addB B) (fromSweep (Some Fa) p r x).
Proof. destruct x as [[W e] [r'|]]; [reflexivity|]. destruct e, r; reflexivity. Qed.

Lemma fs_xorP Z p x r y :
  fromSweep Z (xorb p x) r y = option_map (xorP x) (fromSweep Z p r y).
Proof.
  destruct y as [[W e] [r'|]]; [destruct Z; reflexivity|]. destruct Z, e, r; reflexivity.
Qed.

Lemma xorP_xorP x s : xorP x (xorP x s) = s.
Proof.
  destruct s; cbn [xorP]; now rewrite xorb_assoc, xorb_nilpotent, xorb_false_r.
Qed.

Lemma par_x U q : par q U = xorb (par false U) q.
Proof. destruct q; [apply (par_xorb U false true)|now rewrite xorb_false_r]. Qed.

(* A plain bounce without the bulk. *)
Lemma coreP_B wn U p t r :
  coreP (wn ++ rev (il U)) p t r =
  option_map (addB (rev (il (qs (par (par true wn) U) U))))
    (coreP wn (xorb p (par false U)) t r).
Proof.
  unfold coreP.
  assert (hC : par true (wn ++ rev (il U)) = par (par true wn) U)
    by now rewrite par_app, par_rev, par_il.
  assert (hp : xorb p (par (par true wn) U) = xorb (xorb p (par false U)) (par true wn)).
  { rewrite (par_x U (par true wn)). destruct p, (par false U), (par true wn); reflexivity. }
  rewrite (sx_rev (wn ++ rev (il U)) true), hC, rev_app_distr, rev_involutive.
  rewrite split_sweep, par_par, <- (sx_rev wn true), hp.
  change (false :: rev (il (qs (par (par true wn) U) U)))
    with ([false] ++ rev (il (qs (par (par true wn) U) U))).
  now rewrite rswL_acc, fs_none_B.
Qed.

(* A crossing bounce without the bulk.  If the near part has odd parity the far part is
   not swept. *)
Lemma coreO_B U On : forall N p t r, existsb id On = true ->
  coreO N (On ++ rev (il U)) p t r =
  if par true N
  then option_map (fun s => addB (rev (il U)) (xorP (par false U) s))
         (coreO N On (xorb p (par false U)) t r)
  else option_map (addB (rev (il (qs (par (par false On) U) U))))
         (coreO N On (xorb p (par false U)) t r).
Proof.
  induction On as [|a On IH]; intros N p t r H; [discriminate|].
  destruct a.
  - clear IH H. cbn [app coreO].
    destruct (par true N) eqn:hN.
    + change (false :: On ++ rev (il U)) with ((false :: On) ++ rev (il U)).
      rewrite fs_some_B, fs_xorP.
      destruct (fromSweep (Some (false :: On)) p r _); cbn [option_map]; [|reflexivity].
      now rewrite xorP_xorP.
    + change (true :: On ++ rev (il U)) with ((true :: On) ++ rev (il U)).
      set (c := par (par false (true :: On)) U).
      assert (hC : par false ((true :: On) ++ rev (il U)) = c)
        by (unfold c; now rewrite par_app, par_rev, par_il).
      assert (hs : rswL false [false] (rev (sx false ((true :: On) ++ rev (il U)))) =
                   apB (rev (il (qs c U))) (rswL false [false] (rev (sx false (true :: On))))).
      { rewrite sx_rev, hC, rev_app_distr, rev_involutive.
        pose proof (split_sweep U (rev (true :: On)) [] c) as E.
        rewrite !app_nil_r in E. rewrite E. unfold c at 2.
        rewrite par_par, <- (sx_rev (true :: On) false).
        change (false :: rev (il (qs c U))) with ([false] ++ rev (il (qs c U))).
        apply rswL_acc. }
      assert (hp : xorb p c = xorb (xorb p (par false U)) (par false (true :: On))).
      { unfold c. rewrite (par_x U (par false (true :: On))).
        destruct p, (par false U), (par false (true :: On)); reflexivity. }
      rewrite hs, hC, hp.
      destruct (rswL false [false] (rev (sx false (true :: On)))) as [[W1 e1] ro].
      cbn [apB]. destruct e1, ro; try reflexivity. apply fs_some_B.
  - cbn [app coreO existsb orb id] in *.
    rewrite (IH (N ++ [false]) p t r H), par_app. cbn [par]. now rewrite xorb_false_r.
Qed.

(* The tail of the frozen word. *)
Lemma endS_sOf W e r Z p b : endS W e r Z p = Some b -> sOf b = [].
Proof. destruct e, r, Z; cbn [endS]; intro H; inversion H; reflexivity. Qed.

Lemma fs_S Z p r e W xs Sx b :
  fromSweep Z p r (rswL e W xs) = Some b -> sOf b <> [] ->
  fromSweep Z p r (rswL e W (xs ++ Sx)) = Some (addS Sx b).
Proof.
  intros h hs. destruct (rswL e W xs) as [[W' e'] [r'|]] eqn:hR.
  - rewrite (rswL_stop _ _ _ _ _ _ Sx hR). cbn [fromSweep] in *.
    destruct Z; inversion h; reflexivity.
  - cbn [fromSweep] in h. apply endS_sOf in h. contradiction.
Qed.

Lemma coreP_S w p t r Sx b :
  coreP w p t r = Some b -> sOf b <> [] -> coreP w p (t ++ Sx) r = Some (addS Sx b).
Proof. unfold coreP. intros h hs. rewrite app_assoc. now apply fs_S. Qed.

Lemma coreO_S Fa : forall N p t r Sx b,
  coreO N Fa p t r = Some b -> sOf b <> [] -> coreO N Fa p (t ++ Sx) r = Some (addS Sx b).
Proof.
  induction Fa as [|a Fa IH]; intros N p t r Sx b h hs.
  - cbn [coreO] in *. destruct p; now apply coreP_S.
  - destruct a; [|now apply IH].
    cbn [coreO] in *. destruct (par true N).
    + rewrite app_assoc. now apply fs_S.
    + destruct (rswL false [false] (rev (sx false (true :: Fa)))) as [[W1 e1] ro].
      destruct e1, ro; try discriminate. rewrite app_assoc. now apply fs_S.
Qed.

(* A step that stops inside the frozen word does not see its tail. *)
Lemma astep_S st b Sx : hasS st = true -> astep st = Some b -> sOf b <> [] ->
  astep (addS Sx st) = Some (addS Sx b).
Proof.
  destruct st as [w p s r|N Fa p s r|W Z p]; cbn [hasS astep addS]; intros hk h hs.
  - now apply (coreP_S w p (true :: s)).
  - now apply (coreO_S Fa N p (true :: s)).
  - discriminate.
Qed.

(** ** A run on the truncated state

    [wrun] runs the list program on the state without the bulk.  At each step that sweeps
    the bulk it takes the parity of the bulk from an untrusted predictor [pred] (a
    function of the sweep constants so far) and records the constant [c] of the sweep and
    the parity [pw] the left sweep carries into the bulk.  [wrun_sound]: if the recorded
    parities are those of the true sweeps of [U] ([parsL cs U = pws], which [bulk_block]
    establishes), the run is a run of [arun] on the full state. *)

Definition far (a : AS) : list bool :=
  match a with
  | T w _ _ _ => w
  | T2 _ Fa _ _ _ => Fa
  | EO W None _ => W
  | EO _ (Some Fa) _ => Fa
  end.

Definition cross (a : AS) : bool :=
  match a with
  | T _ _ _ _ => false
  | T2 _ _ _ _ _ => true
  | EO _ None _ => false
  | EO _ (Some _) _ => true
  end.

Definition nearN (a : AS) : list bool :=
  match a with
  | T2 N _ _ _ _ => N
  | EO N (Some _) _ => N
  | _ => []
  end.

(* Does the step sweep the far list? *)
Definition swp (st : AS) : bool := negb (cross st) || negb (par true (nearN st)).
(* The parity the left sweep has when it leaves the window. *)
Definition pw (st : AS) : bool := par (negb (cross st)) (far st).
Definition okB (st : AS) : bool := negb (cross st) || existsb id (far st).

Lemma xorb_cancel p x : xorb (xorb p x) x = p.
Proof. destruct p, x; reflexivity. Qed.

Lemma astep_B st U : okB st = true ->
  astep (addB (rev (il U)) (xorP (par false U) st)) =
  if swp st then option_map (addB (rev (il (qs (par (pw st) U) U)))) (astep st)
  else option_map (fun s => addB (rev (il U)) (xorP (par false U) s)) (astep st).
Proof.
  destruct st as [w p s r|N Fa p s r|W [Fa|] p]; intro h;
    cbn [okB cross far negb orb] in h; cbn [addB xorP astep swp pw cross nearN far negb orb].
  - now rewrite coreP_B, xorb_cancel.
  - rewrite (coreO_B U Fa N _ _ _ h), xorb_cancel. destruct (par true N); reflexivity.
  - rewrite (coreO_B U Fa W _ _ _ h), xorb_cancel. destruct (par true W); reflexivity.
  - now rewrite coreP_B, xorb_cancel.
Qed.

Lemma coreO_x On : forall N p t r x, existsb id On = true -> par true N = true ->
  coreO N On (xorb p x) t r = option_map (xorP x) (coreO N On p t r).
Proof.
  induction On as [|a On IH]; intros N p t r x h hN; [discriminate|].
  destruct a; cbn [coreO].
  - rewrite hN. apply fs_xorP.
  - apply IH; [exact h|]. rewrite par_app. cbn [par]. now rewrite xorb_false_r.
Qed.

Lemma astep_x st x : swp st = false -> okB st = true ->
  astep (xorP x st) = option_map (xorP x) (astep st).
Proof.
  destruct st as [w p s r|N Fa p s r|W [Fa|] p]; intros hc h;
    cbn [swp okB cross far nearN negb orb] in *; try discriminate; cbn [xorP astep].
  - apply coreO_x; [exact h|]. now destruct (par true N).
  - apply coreO_x; [exact h|]. now destruct (par true W).
Qed.

Lemma okB_xorP x st : okB (xorP x st) = okB st.
Proof. destruct st as [| |W [|] p]; reflexivity. Qed.
Lemma swp_xorP x st : swp (xorP x st) = swp st.
Proof. destruct st as [| |W [|] p]; reflexivity. Qed.
Lemma pw_xorP x st : pw (xorP x st) = pw st.
Proof. destruct st as [| |W [|] p]; reflexivity. Qed.
Lemma hasS_addB B st : hasS (addB B st) = hasS st.
Proof. destruct st as [| |W [|] p]; reflexivity. Qed.
Lemma sOf_addB B st : sOf (addB B st) = sOf st.
Proof. destruct st as [| |W [|] p]; reflexivity. Qed.
Lemma addS_nil st : addS [] st = st.
Proof. destruct st; cbn [addS]; now rewrite ?app_nil_r. Qed.

Lemma lift_S G G' Sx (kz : bool) : (kz = true -> Sx = []) -> astep G = Some G' ->
  kz = true \/ (hasS G = true /\ sOf G' <> []) -> astep (addS Sx G) = Some (addS Sx G').
Proof.
  intros hS hG [hk|[h1 h2]].
  - now rewrite (hS hk), !addS_nil.
  - now apply astep_S.
Qed.

(* A step that sweeps the bulk, in the true coordinates. *)
Lemma step_sweep st st' U Sx x (kz : bool) : (kz = true -> Sx = []) ->
  okB st = true -> swp st = true -> x = par false U -> astep (xorP x st) = Some st' ->
  kz = true \/ (hasS st = true /\ sOf st' <> []) ->
  astep (addS Sx (addB (rev (il U)) st)) =
  Some (addS Sx (addB (rev (il (qs (par (pw st) U) U))) st')).
Proof.
  intros hS hok hsw hx ha hc.
  pose proof (astep_B (xorP x st) U) as h1. rewrite okB_xorP in h1. specialize (h1 hok).
  rewrite <- hx, xorP_xorP, swp_xorP, hsw, pw_xorP, ha in h1. cbn [option_map] in h1.
  apply (lift_S _ _ Sx kz hS h1). now rewrite hasS_addB, sOf_addB.
Qed.

(* A step that does not. *)
Lemma step_plain st st' U Sx (kz : bool) : (kz = true -> Sx = []) ->
  okB st = true -> swp st = false -> astep st = Some st' ->
  kz = true \/ (hasS st = true /\ sOf st' <> []) ->
  astep (addS Sx (addB (rev (il U)) st)) = Some (addS Sx (addB (rev (il U)) st')).
Proof.
  intros hS hok hsw ha hc.
  pose proof (astep_B (xorP (par false U) st) U) as h1. rewrite okB_xorP in h1.
  specialize (h1 hok).
  rewrite xorP_xorP, swp_xorP, hsw, (astep_x st _ hsw hok), ha in h1.
  cbn [option_map] in h1. rewrite xorP_xorP in h1.
  apply (lift_S _ _ Sx kz hS h1). now rewrite hasS_addB, sOf_addB.
Qed.

Lemma arun_front k : forall a,
  arun (S k) a = match astep a with Some b => arun k b | None => None end.
Proof.
  induction k as [|k IH]; intro a.
  - cbn [arun]. now destruct (astep a).
  - change (arun (S (S k)) a) with (match arun (S k) a with Some b => astep b | None => None end).
    rewrite IH. now destruct (astep a).
Qed.

Lemma arun_add a : forall b x,
  arun (a + b) x = match arun a x with Some y => arun b y | None => None end.
Proof.
  induction a as [|a IH]; intros b x; [reflexivity|].
  cbn [Nat.add]. rewrite !arun_front. destruct (astep x); [apply IH|reflexivity].
Qed.

(* The same step in a form that runs faster: the reversal is linear ([rev] is quadratic)
   and the parity carried along is the function, not an argument. *)
Fixpoint parT (ws : list bool) : bool :=
  match ws with
  | [] => true
  | a :: ws => if a then parF ws else parT ws
  end
with parF (ws : list bool) : bool :=
  match ws with
  | [] => false
  | a :: ws => if a then parT ws else parF ws
  end.

Lemma parTF ws : parT ws = par true ws /\ parF ws = par false ws.
Proof.
  induction ws as [|a ws [IH1 IH2]]; [now split|].
  destruct a; cbn [parT parF par xorb]; now split.
Qed.

Fixpoint sxT (ws acc : list bool) : list bool :=
  match ws with
  | [] => acc
  | a :: ws => if a then sxF ws (false :: acc) else sxT ws (true :: acc)
  end
with sxF (ws acc : list bool) : list bool :=
  match ws with
  | [] => acc
  | a :: ws => if a then sxT ws (true :: acc) else sxF ws (false :: acc)
  end.

Lemma sxTF ws : forall acc,
  sxT ws acc = rev (sx true ws) ++ acc /\ sxF ws acc = rev (sx false ws) ++ acc.
Proof.
  induction ws as [|a ws IH]; intro acc; [now split|].
  destruct a; cbn [sxT sxF sx rev xorb]; rewrite <- !app_assoc; cbn [app]; split; apply IH.
Qed.

Fixpoint rswT (W xs : list bool) : list bool * bool * option (list bool) :=
  match xs with
  | [] => (W, true, None)
  | x :: xs => if x then rswF (false :: W) xs else (W, true, Some xs)
  end
with rswF (W xs : list bool) : list bool * bool * option (list bool) :=
  match xs with
  | [] => (W, false, None)
  | x :: xs => if x then rswT (true :: W) xs else rswF (false :: W) xs
  end.

Lemma rswTF xs : forall W, rswT W xs = rswL true W xs /\ rswF W xs = rswL false W xs.
Proof.
  induction xs as [|x xs IH]; intro W; [now split|].
  destruct x; cbn [rswT rswF rswL andb negb xorb]; split; try reflexivity; apply IH.
Qed.

Definition corePf (w : list bool) (p : bool) (t : list bool) (r : bool) : option AS :=
  fromSweep None (xorb p (parT w)) r (rswF [false] (sxT w t)).

Fixpoint coreOf (N Fa : list bool) (p : bool) (t : list bool) (r : bool) : option AS :=
  match Fa with
  | [] => if p then corePf (N ++ [false]) false t r else corePf N true t r
  | false :: Fa => coreOf (N ++ [false]) Fa p t r
  | true :: Fa' =>
    if parT N then
      fromSweep (Some (false :: Fa')) p r (rswF [] (sxT N t))
    else
      match rswF [false] (sxF Fa []) with
      | (W1, false, None) =>
        fromSweep (Some W1) (xorb p (parF Fa)) r (rswF [] (sxT N t))
      | _ => None
      end
  end.

Definition astepf (a : AS) : option AS :=
  match a with
  | T w p s r => corePf w p (true :: s) r
  | T2 N Fa p s r => coreOf N Fa p (true :: s) r
  | EO W None p => corePf W p [] false
  | EO W (Some Fa) p => coreOf W Fa p [] false
  end.

Lemma corePf_eq w p t r : corePf w p t r = coreP w p t r.
Proof.
  unfold corePf, coreP.
  now rewrite (proj1 (parTF w)), (proj1 (sxTF w t)), (proj2 (rswTF _ _)).
Qed.

Lemma coreOf_eq Fa : forall N p t r, coreOf N Fa p t r = coreO N Fa p t r.
Proof.
  induction Fa as [|[|] Fa IH]; intros N p t r; cbn [coreOf coreO].
  - now rewrite !corePf_eq.
  - rewrite (proj1 (parTF N)), (proj2 (parTF (true :: Fa))), (proj1 (sxTF N t)).
    rewrite (proj2 (sxTF (true :: Fa) [])), !(proj2 (rswTF _ _)), app_nil_r. reflexivity.
  - apply IH.
Qed.

(* The parity the left sweep has when it leaves the window, computed faster. *)
Definition pwf (st : AS) : bool := if cross st then parF (far st) else parT (far st).

Lemma pwf_eq st : pwf st = pw st.
Proof.
  unfold pwf, pw. destruct (cross st); cbn [negb];
    [apply (proj2 (parTF _))|apply (proj1 (parTF _))].
Qed.

Lemma astepf_eq a : astepf a = astep a.
Proof. destruct a as [| |W [Fa|] p]; cbn [astepf astep]; auto using corePf_eq, coreOf_eq. Qed.

(* At most [n] list steps and [ns] sweeps of the bulk; stops early, before the step, when
   it cannot go on.  Gives the last state, the constants of the sweeps, the window
   parities and the number of list steps done.  [csr] is the constants so far, last
   first. *)
Fixpoint wrun (kz : bool) (pred : list bool -> bool) (n ns : nat) (st : AS)
    (csr : list bool) : AS * list bool * list bool * nat :=
  match n, ns with
  | O, _ => (st, [], [], O)
  | S _, O => (st, [], [], O)
  | S n, S ns' =>
    if okB st then
      if swp st then
        let x := pred csr in
        match astepf (xorP x st) with
        | None => (st, [], [], O)
        | Some st' =>
          if kz || (hasS st && negb (match sOf st' with [] => true | _ => false end)) then
            let c := xorb (pwf st) x in
            match wrun kz pred n ns' st' (c :: csr) with
            | (sf, cs, pws, cnt) => (sf, c :: cs, pwf st :: pws, S cnt)
            end
          else (st, [], [], O)
        end
      else
        match astepf st with
        | None => (st, [], [], O)
        | Some st' =>
          if kz || (hasS st && negb (match sOf st' with [] => true | _ => false end)) then
            match wrun kz pred n ns st' csr with
            | (sf, cs, pws, cnt) => (sf, cs, pws, S cnt)
            end
          else (st, [], [], O)
        end
    else (st, [], [], O)
  end.

Lemma cond_of (kz : bool) st st' :
  kz || (hasS st && negb (match sOf st' with [] => true | _ => false end)) = true ->
  kz = true \/ (hasS st = true /\ sOf st' <> []).
Proof.
  destruct kz; [now left|]. cbn [orb]. intro h. right.
  destruct (hasS st); [|discriminate]. split; [reflexivity|].
  destruct (sOf st'); [discriminate|discriminate].
Qed.

Theorem wrun_sound (kz : bool) pred Sx : (kz = true -> Sx = []) ->
  forall n ns st csr sf cs pws cnt U,
  wrun kz pred n ns st csr = (sf, cs, pws, cnt) -> parsL cs U = pws ->
  arun cnt (addS Sx (addB (rev (il U)) st)) = Some (addS Sx (addB (rev (il (rnL cs U))) sf)).
Proof.
  intros hS n. induction n as [|n IH]; intros ns st csr sf cs pws cnt U h hp.
  { cbn [wrun] in h. clear hp. inversion h; subst. reflexivity. }
  assert (stop : (st, @nil bool, @nil bool, O) = (sf, cs, pws, cnt) ->
    arun cnt (addS Sx (addB (rev (il U)) st)) = Some (addS Sx (addB (rev (il (rnL cs U))) sf))).
  { clear hp. intro e. inversion e; subst. reflexivity. }
  destruct ns as [|ns']; [exact (stop h)|].
  cbn [wrun] in h. rewrite !astepf_eq, ?pwf_eq in h.
  destruct (okB st) eqn:hok; [|exact (stop h)].
  destruct (swp st) eqn:hsw.
  - destruct (astep (xorP (pred csr) st)) as [st'|] eqn:ha; [|exact (stop h)].
    destruct (kz || _) eqn:hcond; [|exact (stop h)].
    destruct (wrun kz pred n ns' st' _) as [[[sf' cs'] pws'] cnt'] eqn:hw.
    clear stop. revert hp. inversion h; subst; clear h. intro hp.
    set (x := pred csr) in *. set (c := xorb (pw st) x) in *.
    cbn [parsL] in hp. injection hp as hp1 hp2.
    assert (hx : x = par false U).
    { rewrite par_x in hp1. unfold c in hp1.
      destruct (pw st), x, (par false U); cbn in hp1; congruence. }
    assert (hcq : par (pw st) U = c).
    { rewrite par_x, <- hx. unfold c. destruct (pw st), x; reflexivity. }
    pose proof (step_sweep st st' U Sx x kz hS hok hsw hx ha (cond_of _ _ _ hcond)) as hstep.
    rewrite hcq in hstep. rewrite arun_front, hstep.
    cbn [rnL]. apply (IH _ _ _ _ _ _ _ _ hw hp2).
  - destruct (astep st) as [st'|] eqn:ha; [|exact (stop h)].
    destruct (kz || _) eqn:hcond; [|exact (stop h)].
    destruct (wrun kz pred n (S ns') st' csr) as [[[sf' cs'] pws'] cnt'] eqn:hw.
    clear stop. revert hp. inversion h; subst; clear h. intro hp.
    pose proof (step_plain st st' U Sx kz hS hok hsw ha (cond_of _ _ _ hcond)) as hstep.
    rewrite arun_front, hstep. apply (IH _ _ _ _ _ _ _ _ hw hp).
Qed.

(** ** Blocks of 2^t sweeps

    [(1 + y)^(2^t) = 1 + y^(2^t)], so for [2^t] sweeps the equation of [bulk_block] is
    one shifted XOR. *)

Lemma shn_shn a b f i : shn a (shn b f) i = shn (a + b) f i.
Proof.
  unfold shn.
  destruct (Nat.ltb_spec i a), (Nat.ltb_spec i (a + b)), (Nat.ltb_spec (i - a) b);
    try lia; try reflexivity.
  f_equal. lia.
Qed.

Lemma Dn_pow2 t : forall f i, Dn (2 ^ t) f i = xr f (shn (2 ^ t) f) i.
Proof.
  induction t as [|t IH]; intros f i.
  - cbn [Nat.pow Dn]. unfold D, xr, sh, shn. destruct i; [reflexivity|].
    cbn. now rewrite Nat.sub_0_r.
  - replace (2 ^ S t) with (2 ^ t + 2 ^ t) by (cbn; lia).
    set (k := 2 ^ t) in *.
    rewrite Dn_add, IH. unfold xr, shn. rewrite !IH. unfold xr, shn.
    destruct (Nat.ltb_spec i k), (Nat.ltb_spec i (k + k)), (Nat.ltb_spec (i - k) k);
      try lia; rewrite ?xorb_false_r; try reflexivity.
    + destruct (f i), (f (i - k)); reflexivity.
    + replace (i - k - k) with (i - (k + k)) by lia.
      destruct (f i), (f (i - k)), (f (i - (k + k))); reflexivity.
Qed.

(* [Cs cs] has degree below [length cs]. *)
Lemma Cs_high cs : forall i, length cs <= i -> Cs cs i = false.
Proof.
  induction cs as [|c cs IH]; intros i H; cbn [Cs length] in *; [reflexivity|].
  unfold xr, shn, dl, D, xr, sh.
  destruct (Nat.ltb_spec i (length cs)); [lia|].
  destruct (i - length cs) eqn:E; [lia|].
  destruct i; [lia|]. rewrite !IH by lia. reflexivity.
Qed.

Lemma rnL_app a : forall b U, rnL (a ++ b) U = rnL b (rnL a U).
Proof. induction a as [|c a IH]; intros b U; cbn [rnL app]; [reflexivity|apply IH]. Qed.

Lemma parsL_app a : forall b U, parsL (a ++ b) U = parsL a U ++ parsL b (rnL a U).
Proof.
  induction a as [|c a IH]; intros b U; cbn [parsL rnL app]; [reflexivity|now rewrite IH].
Qed.

Lemma length_parsL cs : forall U, length (parsL cs U) = length cs.
Proof. induction cs as [|c cs IH]; intro U; cbn [parsL length]; [reflexivity|now rewrite IH]. Qed.

Lemma length_rnL cs : forall U, length (rnL cs U) = length U.
Proof.
  induction cs as [|c cs IH]; intro U; cbn [rnL]; [reflexivity|]. now rewrite IH, length_qs.
Qed.


Import Word.
From Coq Require Import BinNums.

(** ** Bits of word lists *)

Lemma ofL_nil i : ofL [] i = false.
Proof. now destruct i. Qed.

Lemma ofL_app a b i :
  ofL (a ++ b) i = if Nat.ltb i (length a) then ofL a i else ofL b (i - length a).
Proof.
  unfold ofL. destruct (Nat.ltb_spec i (length a)); [apply app_nth1|apply app_nth2]; lia.
Qed.

Lemma ofL_repeat k l i : ofL (repeat false k ++ l) i = shn k (ofL l) i.
Proof.
  rewrite ofL_app, repeat_length. unfold shn. destruct (Nat.ltb i k); [|reflexivity].
  unfold ofL. apply nth_repeat.
Qed.

Lemma flat_cons w ws : flat (w :: ws) = wbits w ++ flat ws.
Proof. reflexivity. Qed.

Lemma ofL_xorW a : forall b i,
  ofL (flat (xorW a b)) i = xorb (ofL (flat a) i) (ofL (flat b) i).
Proof.
  induction a as [|x a IH]; intros [|y b] i; cbn [xorW].
  - now rewrite ofL_nil.
  - change (flat []) with (@nil bool). now rewrite ofL_nil.
  - change (flat []) with (@nil bool). now rewrite ofL_nil, xorb_false_r.
  - rewrite !flat_cons, !ofL_app, !length_wbits.
    destruct (Nat.ltb i 32); [apply nth_wbits_lxor|apply IH].
Qed.

Lemma ofL_firstn_flat k X a i : firstn k X = a -> i < 32 * length a ->
  ofL (flat X) i = ofL (flat a) i.
Proof.
  intros <- H. rewrite <- (firstn_skipn k X) at 1. rewrite flat_app, ofL_app, length_flat.
  destruct (Nat.ltb_spec i (32 * length (firstn k X))); [reflexivity|lia].
Qed.

Fixpoint xorl (a b : list bool) : list bool :=
  match a, b with
  | x :: a, y :: b => xorb x y :: xorl a b
  | _, _ => []
  end.

Lemma length_xorl a : forall b, length a = length b -> length (xorl a b) = length a.
Proof.
  induction a as [|x a IH]; intros [|y b] H; cbn in *; try reflexivity; try discriminate.
  f_equal. apply IH. lia.
Qed.

Lemma ofL_xorl a : forall b i, length a = length b ->
  ofL (xorl a b) i = xorb (ofL a i) (ofL b i).
Proof.
  induction a as [|x a IH]; intros [|y b] i H; cbn in H; try discriminate.
  - cbn [xorl]. now rewrite !ofL_nil.
  - destruct i; [reflexivity|]. apply (IH b i). lia.
Qed.

(** ** The constants and the parities by halving *)

Lemma shn_false k i : shn k (fun _ => false) i = false.
Proof. unfold shn. now destruct (Nat.ltb i k). Qed.

Lemma shn_xr k f g i : shn k (xr f g) i = xr (shn k f) (shn k g) i.
Proof. unfold shn, xr. now destruct (Nat.ltb i k). Qed.

Lemma Cs_app a : forall b i,
  Cs (a ++ b) i = xorb (shn (length b) (Cs a) i) (Dn (length a) (Cs b) i).
Proof.
  induction a as [|c a IH]; intros b i.
  - cbn [app Cs length Dn]. now rewrite shn_false.
  - cbn [app Cs length Dn]. unfold xr at 1.
    rewrite (D_ext _ (xr (shn (length b) (Cs a)) (Dn (length a) (Cs b))) (IH b)).
    rewrite D_xr. unfold xr at 1. rewrite D_shn, shn_xr. unfold xr at 1.
    rewrite shn_shn, length_app, (Nat.add_comm (length b)).
    now rewrite xorb_assoc.
Qed.

Fixpoint CsF (t : nat) (cs : list bool) : list bool :=
  match t with
  | O => cs
  | S t =>
    let cb := CsF t (skipn (2 ^ t) cs) in cb ++ xorl (CsF t (firstn (2 ^ t) cs)) cb
  end.

Lemma CsF_spec t : forall cs, length cs = 2 ^ t ->
  length (CsF t cs) = 2 ^ t /\ forall i, ofL (CsF t cs) i = Cs cs i.
Proof.
  induction t as [|t IH]; intros cs H.
  - destruct cs as [|c [|]]; try discriminate. split; [reflexivity|].
    intro i. cbn [CsF Cs length]. unfold xr, D, xr, sh, shn, dl, ofL.
    destruct i as [|[|i]]; cbn; now rewrite ?xorb_false_r.
  - cbn [CsF]. set (h := 2 ^ t) in *.
    assert (Hh : length cs = h + h) by (rewrite H; cbn [Nat.pow]; lia).
    destruct (IH (firstn h cs)) as [a1 a2]. { rewrite length_firstn. lia. }
    destruct (IH (skipn h cs)) as [b1 b2]. { rewrite length_skipn. lia. }
    split.
    + rewrite length_app, length_xorl, a1, b1 by lia. cbn [Nat.pow]. lia.
    + intro i. transitivity (Cs (firstn h cs ++ skipn h cs) i); [|now rewrite firstn_skipn].
      rewrite Cs_app.
      rewrite length_firstn, length_skipn.
      replace (Nat.min h (length cs)) with h by lia.
      replace (length cs - h) with h by lia.
      unfold h at 6. rewrite Dn_pow2. fold h. unfold xr.
      rewrite ofL_app, b1. unfold shn.
      destruct (Nat.ltb_spec i h) as [Hi|Hi].
      * rewrite b2. now rewrite xorb_false_r.
      * rewrite ofL_xorl, a2, b2 by lia.
        rewrite (Cs_high (skipn h cs) i) by (rewrite length_skipn; lia). reflexivity.
Qed.

Lemma unn_add a : forall b h i, unn (a + b) h i = unn a (unn b h) i.
Proof.
  induction a as [|a IH]; intros b h i; [reflexivity|].
  cbn [Nat.add unn]. apply un_ext. intro j. apply IH.
Qed.

Lemma unn_pow2 t : forall h i, unn (2 ^ t) h i = xorb (h i) (h (i + 2 ^ t)).
Proof.
  induction t as [|t IH]; intros h i.
  - cbn [Nat.pow unn]. unfold un. rewrite Nat.add_1_r. apply xorb_comm.
  - replace (2 ^ S t) with (2 ^ t + 2 ^ t) by (cbn [Nat.pow]; lia).
    rewrite unn_add, IH, !IH. replace (i + 2 ^ t + 2 ^ t) with (i + (2 ^ t + 2 ^ t)) by lia.
    now destruct (h i), (h (i + 2 ^ t)), (h (i + (2 ^ t + 2 ^ t))).
Qed.

Lemma back_add a : forall b h, back (a + b) h = back a (unn b h) ++ back b h.
Proof.
  induction b as [|b IH]; intro h.
  - rewrite Nat.add_0_r. cbn [unn back]. now rewrite app_nil_r.
  - rewrite Nat.add_succ_r. cbn [back unn]. rewrite IH, <- app_assoc. f_equal.
    apply back_congr. intros i _. apply unn_un.
Qed.

Fixpoint backF (t : nat) (l : list bool) : list bool :=
  match t with
  | O => [hd false l]
  | S t =>
    backF t (xorl (firstn (2 ^ t) l) (skipn (2 ^ t) l)) ++ backF t (firstn (2 ^ t) l)
  end.

Lemma backF_spec t : forall l, length l = 2 ^ t -> backF t l = back (2 ^ t) (ofL l).
Proof.
  induction t as [|t IH]; intros l H.
  - destruct l as [|x [|]]; try discriminate. reflexivity.
  - cbn [backF]. set (h := 2 ^ t) in *.
    assert (Hh : length l = h + h) by (rewrite H; cbn [Nat.pow]; lia).
    replace (2 ^ S t) with (h + h) by (cbn [Nat.pow]; lia).
    rewrite back_add.
    assert (L1 : length (firstn h l) = h) by (rewrite length_firstn; lia).
    assert (L2 : length (skipn h l) = h) by (rewrite length_skipn; lia).
    rewrite !IH by (rewrite ?length_xorl; lia). fold h.
    assert (E : forall i, ofL l i = ofL (firstn h l ++ skipn h l) i) by (now rewrite firstn_skipn).
    f_equal; apply back_congr; intros i Hi.
    + rewrite ofL_xorl by lia. unfold h at 3. rewrite unn_pow2. fold h.
      rewrite !E, !ofL_app, L1.
      destruct (Nat.ltb_spec i h); [|lia]. destruct (Nat.ltb_spec (i + h) h); [lia|].
      now replace (i + h - h) with i by lia.
    + rewrite E, ofL_app, L1. destruct (Nat.ltb_spec i h); [reflexivity|lia].
Qed.

(** ** A block of [32 * 2^t] sweeps of a bulk held in words *)

Definition flushW (t : nat) (ws : list Uint63.int) (cs : list bool) : list Uint63.int * list bool :=
  let s := 2 ^ t in
  let a := packs s (CsF (t + 5) cs) ++ ws in
  let Y := runx (S (length a)) s (zerosW s) a in
  (firstn (length ws) Y, backF (t + 5) (flat (skipn (length ws) Y))).

Lemma take_ofL l m : m <= length l -> take (ofL l) m = firstn m l.
Proof.
  intro H. apply nth_ext_bool.
  - unfold take. rewrite length_map, length_seq, length_firstn. lia.
  - intros i Hi. unfold take in Hi. rewrite length_map, length_seq in Hi.
    rewrite nth_take by lia.
    rewrite <- (firstn_skipn m l) at 1. rewrite ofL_app, length_firstn.
    destruct (Nat.ltb_spec i (Nat.min m (length l))); [reflexivity|lia].
Qed.

Lemma firstn_flat n Y : n <= length Y -> firstn (32 * n) (flat Y) = flat (firstn n Y).
Proof.
  intro H. rewrite <- (firstn_skipn n Y) at 1. rewrite flat_app.
  replace (32 * n) with (length (flat (firstn n Y)) + 0) by (rewrite length_flat, length_firstn; lia).
  rewrite firstn_app_2. cbn [firstn]. apply app_nil_r.
Qed.

Theorem flushW_spec t ws cs : length cs = 32 * 2 ^ t ->
  rnL cs (flat ws) = flat (Datatypes.fst (flushW t ws cs)) /\
  parsL cs (flat ws) = snd (flushW t ws cs).
Proof.
  intro Hc. unfold flushW. cbn [Datatypes.fst snd].
  set (s := 2 ^ t) in *. set (n := length ws).
  assert (Hs : 0 < s) by (unfold s; apply Nat.neq_0_lt_0, Nat.pow_nonzero; lia).
  assert (HJ : length cs = 2 ^ (t + 5)) by (rewrite Nat.pow_add_r; fold s; cbn; lia).
  destruct (CsF_spec (t + 5) cs HJ) as [c1 c2].
  set (a := packs s (CsF (t + 5) cs) ++ ws).
  assert (La : length a = s + n) by (unfold a; now rewrite length_app, length_packs).
  destruct (runx_spec (S (length a)) s Hs (zerosW s) a (length_zerosW s)
    (Nat.lt_succ_diag_r _)) as [R1 R2].
  set (Y := runx (S (length a)) s (zerosW s) a) in *.
  assert (Fa : flat a = CsF (t + 5) cs ++ flat ws).
  { unfold a. rewrite flat_app, flat_packs; [reflexivity|]. rewrite c1, <- HJ. exact Hc. }
  assert (HY : forall i, i < 32 * n + length cs ->
    Dn (length cs) (ofL (flat Y)) i = xorb (shn (length cs) (ofL (flat ws)) i) (Cs cs i)).
  { intros i Hi. rewrite HJ at 1. rewrite Dn_pow2. unfold xr.
    pose proof (ofL_firstn_flat _ _ _ i R1) as E.
    rewrite ofL_xorW, flat_app, flat_zeros, ofL_repeat, Fa in E.
    rewrite <- HJ, Hc. rewrite E by lia.
    rewrite ofL_app, c1, <- HJ, Hc. unfold shn.
    destruct (Nat.ltb_spec i (32 * s)).
    - now rewrite c2.
    - rewrite (Cs_high cs i) by lia. now rewrite xorb_false_r. }
  destruct (bulk_block (32 * n) (flat ws) cs (ofL (flat Y)) (length_flat ws) HY) as [B1 B2].
  split.
  - rewrite B1, take_ofL by (rewrite length_flat; lia). apply firstn_flat. lia.
  - rewrite B2, HJ.
    assert (Lk : length (skipn n Y) = s) by (rewrite length_skipn; lia).
    rewrite backF_spec by (rewrite length_flat, Lk, Nat.pow_add_r; fold s; cbn; lia).
    apply back_congr. intros i Hi. unfold shl.
    rewrite <- (firstn_skipn n Y) at 1. rewrite flat_app, ofL_app, length_flat, length_firstn.
    replace (Nat.min n (length Y)) with n by lia.
    destruct (Nat.ltb_spec (32 * n + i) (32 * n)); [lia|].
    now replace (32 * n + i - 32 * n) with i by lia.
Qed.

(* One sweep, word by word. *)
Lemma qsw_spec w il : forall c k acc,
  qsw c w il k acc =
  (Uint63.lor acc (packn k (qs c (map (Uint63.bit w) il))), par c (map (Uint63.bit w) il)).
Proof.
  induction il as [|i il IH]; intros c k acc; cbn [qsw map qs par packn].
  - now rewrite Uint63.lor0_r.
  - now rewrite IH, Uint63.lorA.
Qed.

Fixpoint sweepW (c : bool) (ws : list Uint63.int) : list Uint63.int * bool :=
  match ws with
  | [] => ([], c)
  | w :: ws =>
    let (y, c1) := qsw c w idx32 zeroW zeroW in
    let (r, c') := sweepW c1 ws in (y :: r, c')
  end.

Lemma sweepW_spec ws : forall c,
  flat (Datatypes.fst (sweepW c ws)) = qs c (flat ws) /\ snd (sweepW c ws) = par c (flat ws).
Proof.
  induction ws as [|w ws IH]; intro c; [now split|].
  cbn [sweepW]. unfold zeroW. rewrite qsw_spec, Uint63.lor0. fold (wbits w). fold (pack (qs c (wbits w))).
  destruct (sweepW (par c (wbits w)) ws) as [r c'] eqn:E.
  specialize (IH (par c (wbits w))). rewrite E in IH. cbn [Datatypes.fst snd] in *.
  destruct IH as [I1 I2]. split.
  - rewrite !flat_cons, qs_app, I1.
    rewrite (wbits_pack (qs c (wbits w))); [reflexivity|].
    rewrite length_qs. apply length_wbits.
  - rewrite flat_cons, par_app. exact I2.
Qed.

(** ** Two bulks in a row *)

Lemma rnL_two cs : forall A B, rnL cs (A ++ B) = rnL cs A ++ rnL (parsL cs A) B.
Proof.
  induction cs as [|c cs IH]; intros A B; [reflexivity|].
  cbn [rnL parsL]. now rewrite qs_app, IH.
Qed.

Lemma parsL_two cs : forall A B, parsL cs (A ++ B) = parsL (parsL cs A) B.
Proof.
  induction cs as [|c cs IH]; intros A B; [reflexivity|].
  cbn [parsL]. now rewrite qs_app, par_app, IH.
Qed.

(* The run while there is no bulk: the step itself. *)
Fixpoint prun (kz : bool) (n : nat) (st : AS) : AS * nat :=
  match n with
  | O => (st, 0)
  | S n =>
    match astepf st with
    | None => (st, 0)
    | Some st' =>
      if kz || (hasS st && negb (match sOf st' with [] => true | _ => false end)) then
        let (sf, c) := prun kz n st' in (sf, S c)
      else (st, 0)
    end
  end.

Lemma prun_sound (kz : bool) Sx : (kz = true -> Sx = []) -> forall n st sf cnt,
  prun kz n st = (sf, cnt) -> arun cnt (addS Sx st) = Some (addS Sx sf).
Proof.
  intros hS n. induction n as [|n IH]; intros st sf cnt h; cbn [prun] in h.
  { inversion h; subst. reflexivity. }
  rewrite astepf_eq in h. destruct (astep st) as [st'|] eqn:ha.
  2:{ inversion h; subst. reflexivity. }
  destruct (kz || _) eqn:hc.
  2:{ inversion h; subst. reflexivity. }
  destruct (prun kz n st') as [sf' c] eqn:hp. inversion h; subst.
  rewrite arun_front, (lift_S _ _ Sx kz hS ha (cond_of _ _ _ hc)). apply IH, hp.
Qed.

Lemma rnL_nil cs : rnL cs [] = [].
Proof. induction cs as [|c cs IH]; [reflexivity|exact IH]. Qed.

Lemma addB_nil st : addB [] st = st.
Proof. destruct st as [| |W [Fa|] p]; cbn [addB]; now rewrite ?app_nil_r. Qed.

(** ** The packed state

    The far list is the window's far part, then a middle bulk, then a far bulk, each bulk
    a list of words (32 letters of [U] each) with sweeps put off: the constants of those
    sweeps and the parities claimed for them.  The frozen word is the window's part and
    a stack of words. *)

Record tier := mkT { tw : list Uint63.int; tc : list bool; tp : list bool }.

Definition cur (x : tier) : list bool := rnL (rev (tc x)) (flat (tw x)).
Definition good (x : tier) : Prop := parsL (rev (tc x)) (flat (tw x)) = rev (tp x).

Definition flushT (t : nat) (x : tier) : option tier :=
  let pc := rev' (tc x) in
  let pp := rev' (tp x) in
  let J := 32 * 2 ^ t in
  if Nat.eqb (length (firstn J pc)) J then
    let (ws', ps) := flushW t (tw x) (firstn J pc) in
    if eqbl ps (firstn J pp) then Some (mkT ws' (rev' (skipn J pc)) (rev' (skipn J pp)))
    else None
  else None.

Lemma flushT_sound t x x' : flushT t x = Some x' -> good x' -> good x /\ cur x' = cur x.
Proof.
  unfold flushT, rev', good, cur. rewrite <- !rev_alt.
  set (pc := rev (tc x)). set (pp := rev (tp x)). set (J := 32 * 2 ^ t).
  destruct (Nat.eqb_spec (length (firstn J pc)) J) as [HJ|]; [|discriminate].
  pose proof (flushW_spec t (tw x) (firstn J pc) HJ) as [F1 F2].
  destruct (flushW t (tw x) (firstn J pc)) as [ws' ps]. cbn [Datatypes.fst snd] in *.
  destruct (eqbl ps (firstn J pp)) eqn:E; [|discriminate].
  apply eqbl_eq in E. intro H. inversion H; subst x'; clear H. cbn [tw tc tp].
  rewrite !rev_involutive. intro G.
  rewrite <- (firstn_skipn J pc) at 1 3. rewrite parsL_app, rnL_app, F1, F2, G, E.
  split; [apply firstn_skipn|reflexivity].
Qed.

Definition sweepT (x : tier) : option tier :=
  match rev' (tc x), rev' (tp x) with
  | c :: pc, p :: pp =>
    let (ws', c') := sweepW c (tw x) in
    if Bool.eqb c' p then Some (mkT ws' (rev' pc) (rev' pp)) else None
  | _, _ => None
  end.

Lemma sweepT_sound x x' : sweepT x = Some x' -> good x' -> good x /\ cur x' = cur x.
Proof.
  unfold sweepT, rev', good, cur. rewrite <- !rev_alt.
  destruct (rev (tc x)) as [|c pc]; [discriminate|].
  destruct (rev (tp x)) as [|p pp]; [discriminate|].
  pose proof (sweepW_spec (tw x) c) as [F1 F2].
  destruct (sweepW c (tw x)) as [ws' c']. cbn [Datatypes.fst snd] in *.
  destruct (Bool.eqb c' p) eqn:E; [|discriminate]. apply eqb_prop in E.
  intro H. inversion H; subst x'; clear H. cbn [tw tc tp]. rewrite <- !rev_alt, !rev_involutive.
  intro G. cbn [parsL rnL]. rewrite <- F1, <- F2, G, E. now split.
Qed.

Record PS := mkPS { wst : AS; tA : tier; tB : tier; sK : list Uint63.int }.

Definition abs (ps : PS) : AS :=
  addS (flat (sK ps)) (addB (rev (il (cur (tA ps) ++ cur (tB ps)))) (wst ps)).

Definition Good (ps : PS) : Prop := good (tA ps) /\ good (tB ps).

(* [ps'] is reached from [ps], if the parities claimed in [ps'] hold. *)
Definition Reach (ps ps' : PS) : Prop :=
  Good ps' -> Good ps /\ exists d, arun d (abs ps) = Some (abs ps').

Lemma Reach_refl ps : Reach ps ps.
Proof. intro G. split; [exact G|]. now exists 0. Qed.

Lemma Reach_trans a b c : Reach a b -> Reach b c -> Reach a c.
Proof.
  intros H1 H2 G. destruct (H2 G) as [Gb [d2 E2]]. destruct (H1 Gb) as [Ga [d1 E1]].
  split; [exact Ga|]. exists (d1 + d2). now rewrite arun_add, E1.
Qed.

Lemma Reach_same ps ps' : (Good ps' -> Good ps) -> abs ps' = abs ps -> Reach ps ps'.
Proof. intros H E G. split; [auto|]. exists 0. cbn [arun]. now rewrite E. Qed.

(* Helpers on the window state. *)
Definition setFar (K : list bool) (a : AS) : AS :=
  match a with
  | T _ p s r => T K p s r
  | T2 N _ p s r => T2 N K p s r
  | EO _ None p => EO K None p
  | EO N (Some _) p => EO N (Some K) p
  end.

Definition setS (s' : list bool) (a : AS) : AS :=
  match a with
  | T w p _ r => T w p s' r
  | T2 N Fa p _ r => T2 N Fa p s' r
  | EO W Z p => EO W Z p
  end.

Lemma il_app a : forall b, il (a ++ b) = il a ++ il b.
Proof. induction a as [|x a IH]; intro b; cbn [il app]; [reflexivity|now rewrite IH]. Qed.

Lemma addB_setFar K Tl B0 st : addB (Tl ++ B0) (setFar K st) = addB B0 (setFar (K ++ Tl) st).
Proof. destruct st as [| |W [Fa|] p]; cbn [addB setFar]; now rewrite app_assoc. Qed.

Lemma setFar_far st : setFar (far st) st = st.
Proof. now destruct st as [| |W [Fa|] p]. Qed.

Lemma addS_app A Sx st : addS (A ++ Sx) st = addS Sx (addS A st).
Proof. destruct st; cbn [addS]; now rewrite ?app_assoc. Qed.

Lemma addS_addB Sx B st : addS Sx (addB B st) = addB B (addS Sx st).
Proof. now destruct st as [| |W [Fa|] p]. Qed.

Lemma addS_setS A s1 st : addS A (setS s1 st) = setS (s1 ++ A) st.
Proof. now destruct st. Qed.

Lemma setS_sOf st : setS (sOf st) st = st.
Proof. now destruct st. Qed.

Lemma app_inv_len {A} (a : list A) : forall c b d, a ++ b = c ++ d -> length b = length d ->
  a = c /\ b = d.
Proof.
  induction a as [|x a IH]; intros [|y c] b d H L; cbn in *.
  - now split.
  - subst b. cbn in L. rewrite length_app in L. lia.
  - subst d. cbn in L. rewrite length_app in L. lia.
  - inversion H; subst. destruct (IH c b d H2 L) as [-> ->]. now split.
Qed.

Lemma good_app x cs ps : length cs = length ps ->
  good (mkT (tw x) (rev_append cs (tc x)) (rev_append ps (tp x))) ->
  good x /\ parsL cs (cur x) = ps.
Proof.
  unfold good, cur. cbn [tw tc tp]. rewrite !rev_append_rev, !rev_app_distr, !rev_involutive.
  rewrite parsL_app. intros L H. apply app_inv_len in H; [exact H|]. now rewrite length_parsL.
Qed.

Lemma cur_app x cs ps :
  cur (mkT (tw x) (rev_append cs (tc x)) ps) = rnL cs (cur x).
Proof.
  unfold cur. cbn [tw tc]. now rewrite rev_append_rev, rev_app_distr, rev_involutive, rnL_app.
Qed.

(** ** The operations *)

Inductive cmd :=
| CRun (pred : list bool -> bool) (midf : list bool -> list bool) (n ns : nat)
| CPlain (n : nat)
| CFlush (mid : bool) (t : nat)
| CSweep (mid : bool)
| CToBulk (X : list Uint63.int)
| CFromBulk (k : nat)
| CMove (toFar : bool) (k : nat)
| CRefill (k : nat)
| CStash (k : nat).

Definition isnil {A} (l : list A) : bool := match l with [] => true | _ => false end.

Definition exec (c : cmd) (ps : PS) : option (PS * nat) :=
  match c with
  | CRun pred midf n ns =>
    match wrun (isnil (sK ps)) pred n ns (wst ps) (tc (tB ps)) with
    | (sf, cs, pws, cnt) =>
      let mids := midf cs in
      if Nat.eqb (length mids) (length cs) && Nat.eqb (length pws) (length cs) then
        Some (mkPS sf (mkT (tw (tA ps)) (rev_append cs (tc (tA ps))) (rev_append mids (tp (tA ps))))
                (mkT (tw (tB ps)) (rev_append mids (tc (tB ps))) (rev_append pws (tp (tB ps))))
                (sK ps), cnt)
      else None
    end
  | CPlain n =>
    match tw (tA ps), tw (tB ps) with
    | [], [] =>
      let (sf, cnt) := prun (isnil (sK ps)) n (wst ps) in
      Some (mkPS sf (tA ps) (tB ps) (sK ps), cnt)
    | _, _ => None
    end
  | CFlush mid t =>
    if mid then option_map (fun x => (mkPS (wst ps) (tA ps) x (sK ps), 0)) (flushT t (tB ps))
    else option_map (fun x => (mkPS (wst ps) x (tB ps) (sK ps), 0)) (flushT t (tA ps))
  | CSweep mid =>
    if mid then option_map (fun x => (mkPS (wst ps) (tA ps) x (sK ps), 0)) (sweepT (tB ps))
    else option_map (fun x => (mkPS (wst ps) x (tB ps) (sK ps), 0)) (sweepT (tA ps))
  | CToBulk X =>
    match tc (tB ps) with
    | [] =>
      let tail := rev' (il (flat X)) in
      let fr := far (wst ps) in
      let k := length fr - length tail in
      if eqbl (skipn k fr) tail then
        Some (mkPS (setFar (firstn k fr) (wst ps)) (tA ps)
                (mkT (tw (tB ps) ++ X) [] (tp (tB ps))) (sK ps), 0)
      else None
    | _ => None
    end
  | CFromBulk k =>
    match tc (tB ps) with
    | [] =>
      let n := length (tw (tB ps)) - k in
      Some (mkPS (setFar (far (wst ps) ++ rev' (il (flat (skipn n (tw (tB ps)))))) (wst ps))
              (tA ps) (mkT (firstn n (tw (tB ps))) [] (tp (tB ps))) (sK ps), 0)
    | _ => None
    end
  | CMove toFar k =>
    match tc (tA ps), tc (tB ps) with
    | [], [] =>
      if toFar then
        Some (mkPS (wst ps) (mkT (tw (tA ps) ++ firstn k (tw (tB ps))) [] (tp (tA ps)))
                (mkT (skipn k (tw (tB ps))) [] (tp (tB ps))) (sK ps), 0)
      else
        let n := length (tw (tA ps)) - k in
        Some (mkPS (wst ps) (mkT (firstn n (tw (tA ps))) [] (tp (tA ps)))
                (mkT (skipn n (tw (tA ps)) ++ tw (tB ps)) [] (tp (tB ps))) (sK ps), 0)
    | _, _ => None
    end
  | CRefill k =>
    Some (mkPS (addS (flat (firstn k (sK ps))) (wst ps)) (tA ps) (tB ps) (skipn k (sK ps)), 0)
  | CStash k =>
    let s := sOf (wst ps) in
    let n := length s - 32 * k in
    if Nat.eqb (length (skipn n s)) (32 * k) then
      Some (mkPS (setS (firstn n s) (wst ps)) (tA ps) (tB ps) (packs k (skipn n s) ++ sK ps), 0)
    else None
  end.

Lemma cur_nil ws p : cur (mkT ws [] p) = flat ws.
Proof. reflexivity. Qed.

Lemma good_nil ws ws' p : good (mkT ws [] p) -> good (mkT ws' [] p).
Proof. unfold good. cbn [tw tc tp rev parsL]. auto. Qed.

Lemma tier_eta x : mkT (tw x) (tc x) (tp x) = x.
Proof. now destruct x. Qed.

Lemma tier_reach st a b sk a' b' :
  (good a' -> good a /\ cur a' = cur a) -> (good b' -> good b /\ cur b' = cur b) ->
  Reach (mkPS st a b sk) (mkPS st a' b' sk).
Proof.
  intros Ha Hb [Ga Gb]. cbn [tA tB] in Ga, Gb.
  destruct (Ha Ga) as [Ga' Ea], (Hb Gb) as [Gb' Eb]. split; [now split|].
  exists 0. unfold abs. cbn [arun wst tA tB sK]. now rewrite Ea, Eb.
Qed.

Theorem exec_sound c ps ps' d : exec c ps = Some (ps', d) -> Reach ps ps'.
Proof.
  destruct ps as [st a b sk]. destruct c; cbn [exec wst tA tB sK].
  - (* run *)
    destruct (wrun (isnil sk) pred n ns st (tc b)) as [[[sf cs] pws] cnt] eqn:W.
    destruct (Nat.eqb_spec (length (midf cs)) (length cs)) as [L1|]; [|discriminate].
    destruct (Nat.eqb_spec (length pws) (length cs)) as [L2|]; [|discriminate].
    cbn [andb]. intro H. inversion H; subst ps' d; clear H. intros [Ga Gb].
    cbn [tA tB] in Ga, Gb.
    apply good_app in Ga; [|now symmetry]. apply good_app in Gb; [|lia].
    destruct Ga as [Ga Pa], Gb as [Gb Pb]. split; [now split|]. exists cnt.
    unfold abs. cbn [wst tA tB sK]. rewrite !cur_app.
    assert (Hk : isnil sk = true -> flat sk = []) by (destruct sk; [reflexivity|discriminate]).
    rewrite (wrun_sound _ _ _ Hk _ _ _ _ _ _ _ _ (cur a ++ cur b) W).
    + now rewrite rnL_two, Pa.
    + now rewrite parsL_two, Pa.
  - (* plain run *)
    destruct (tw a) eqn:Ea; [|discriminate]. destruct (tw b) eqn:Eb; [|discriminate].
    destruct (prun (isnil sk) n st) as [sf cnt] eqn:W.
    intro H. inversion H; subst ps' d; clear H. intro G. split; [exact G|]. exists cnt.
    unfold abs, cur. cbn [wst tA tB sK]. rewrite Ea, Eb.
    change (flat []) with (@nil bool). rewrite !rnL_nil. cbn [app il rev]. rewrite !addB_nil.
    refine (prun_sound (isnil sk) _ _ n st sf cnt W). destruct sk; [reflexivity|discriminate].
  - (* flush *)
    destruct mid.
    + destruct (flushT t b) as [x|] eqn:F; [|discriminate]. cbn [option_map].
      intro H. inversion H; subst ps' d; clear H.
      apply tier_reach; [auto|apply (flushT_sound _ _ _ F)].
    + destruct (flushT t a) as [x|] eqn:F; [|discriminate]. cbn [option_map].
      intro H. inversion H; subst ps' d; clear H.
      apply tier_reach; [apply (flushT_sound _ _ _ F)|auto].
  - (* one sweep *)
    destruct mid.
    + destruct (sweepT b) as [x|] eqn:F; [|discriminate]. cbn [option_map].
      intro H. inversion H; subst ps' d; clear H.
      apply tier_reach; [auto|apply (sweepT_sound _ _ F)].
    + destruct (sweepT a) as [x|] eqn:F; [|discriminate]. cbn [option_map].
      intro H. inversion H; subst ps' d; clear H.
      apply tier_reach; [apply (sweepT_sound _ _ F)|auto].
  - (* window to middle bulk *)
    destruct b as [bw bc bp]. cbn [tw tc tp]. destruct bc; [|discriminate].
    unfold rev'. rewrite <- !rev_alt.
    set (k := length (far st) - length (rev (il (flat X)))).
    destruct (eqbl _ _) eqn:E; [|discriminate]. apply eqbl_eq in E.
    intro H. inversion H; subst ps' d; clear H. apply Reach_same.
    + intros [Ga Gb]. split; [exact Ga|exact (good_nil _ _ _ Gb)].
    + unfold abs. cbn [wst tA tB sK]. rewrite !cur_nil.
      rewrite flat_app, app_assoc, il_app, rev_app_distr, addB_setFar, <- E, firstn_skipn.
      now rewrite setFar_far.
  - (* middle bulk to window *)
    destruct b as [bw bc bp]. cbn [tw tc tp]. destruct bc; [|discriminate].
    intro H. inversion H; subst ps' d; clear H. apply Reach_same.
    + intros [Ga Gb]. split; [exact Ga|exact (good_nil _ _ _ Gb)].
    + unfold abs. cbn [wst tA tB sK]. rewrite !cur_nil.
      rewrite <- addB_setFar, setFar_far. unfold rev'.
      rewrite <- rev_alt, <- rev_app_distr, <- il_app, <- app_assoc, <- flat_app.
      now rewrite firstn_skipn.
  - (* between the bulks *)
    destruct a as [aw ac ap], b as [bw bc bp]. cbn [tw tc tp].
    destruct ac; [|discriminate]. destruct bc; [|discriminate].
    destruct toFar; intro H; inversion H; subst ps' d; clear H; apply Reach_same.
    + intros [Ga Gb]. split; [exact (good_nil _ _ _ Ga)|exact (good_nil _ _ _ Gb)].
    + unfold abs. cbn [wst tA tB sK]. rewrite !cur_nil.
      now rewrite flat_app, <- app_assoc, <- flat_app, firstn_skipn.
    + intros [Ga Gb]. split; [exact (good_nil _ _ _ Ga)|exact (good_nil _ _ _ Gb)].
    + unfold abs. cbn [wst tA tB sK]. rewrite !cur_nil.
      now rewrite (flat_app (skipn _ _)), app_assoc, <- (flat_app (firstn _ aw)), firstn_skipn.
  - (* frozen word: unpack *)
    intro H. inversion H; subst ps' d; clear H. apply Reach_same; [auto|].
    unfold abs. cbn [wst tA tB sK].
    rewrite <- (firstn_skipn k sk) at 3.
    now rewrite flat_app, addS_app, (addS_addB (flat (firstn k sk))).
  - (* frozen word: pack *)
    destruct (Nat.eqb_spec (length (skipn (length (sOf st) - 32 * k) (sOf st))) (32 * k)) as [L|];
      [|discriminate].
    intro H. inversion H; subst ps' d; clear H. apply Reach_same; [auto|].
    unfold abs. cbn [wst tA tB sK].
    rewrite flat_app, flat_packs, addS_app by exact L.
    rewrite (addS_addB (skipn _ _)), addS_setS, firstn_skipn.
    now rewrite setS_sOf.
Qed.

(* The driver: an untrusted policy chooses the operations.  The fuel is binary. *)
Section Drive.
Context {X : Type} (pol : X -> PS -> nat -> option (cmd * X)).

Definition dstep (z : X * PS * nat) : (X * PS * nat) + option PS :=
  match z with
  | (x, ps, d) =>
    match pol x ps d with
    | None => inr (Some ps)
    | Some (c, x') =>
      match exec c ps with
      | None => inr None
      | Some (ps', d') => inl (x', ps', d')
      end
    end
  end.

Fixpoint dloop (p : positive) (z : X * PS * nat) : (X * PS * nat) + option PS :=
  match p with
  | xH => dstep z
  | xO p => match dloop p z with inl z' => dloop p z' | r => r end
  | xI p =>
    match dstep z with
    | inl z' => match dloop p z' with inl z'' => dloop p z'' | r => r end
    | r => r
    end
  end.

Definition zps (z : X * PS * nat) : PS := snd (Datatypes.fst z).

Definition dres (ps0 : PS) (r : (X * PS * nat) + option PS) : Prop :=
  match r with
  | inl z => Reach ps0 (zps z)
  | inr (Some ps) => Reach ps0 ps
  | inr None => True
  end.

Lemma dstep_sound ps0 z : Reach ps0 (zps z) -> dres ps0 (dstep z).
Proof.
  destruct z as [[x ps] d]. unfold zps, dstep. cbn [Datatypes.fst snd]. intro R.
  destruct (pol x ps d) as [[c x']|]; [|exact R].
  destruct (exec c ps) as [[ps' d']|] eqn:E; [|exact I].
  exact (Reach_trans _ _ _ R (exec_sound _ _ _ _ E)).
Qed.

Lemma dloop_sound ps0 p : forall z, Reach ps0 (zps z) -> dres ps0 (dloop p z).
Proof.
  induction p as [p IH|p IH|]; intros z R; cbn [dloop].
  - pose proof (dstep_sound ps0 z R) as H1. destruct (dstep z) as [z'|r]; [|exact H1].
    pose proof (IH z' H1) as H2. destruct (dloop p z') as [z''|r]; [|exact H2].
    exact (IH z'' H2).
  - pose proof (IH z R) as H1. destruct (dloop p z) as [z'|r]; [|exact H1]. exact (IH z' H1).
  - exact (dstep_sound ps0 z R).
Qed.

Definition drive (p : positive) (x : X) (ps : PS) : option PS :=
  match dloop p (x, ps, 0) with inr r => r | inl _ => None end.

Theorem drive_sound p x ps ps' : drive p x ps = Some ps' -> Reach ps ps'.
Proof.
  unfold drive. pose proof (dloop_sound ps p (x, ps, 0) (Reach_refl ps)) as H.
  destruct (dloop p (x, ps, 0)) as [z|[r|]]; try discriminate.
  intro E. inversion E; subst. exact H.
Qed.
End Drive.

(** ** The last stretch

    The list program stops at a crossing whose even bounce is blocked: the right sweep
    over the far part comes back to the lone 1 in state A.  From there the machine makes
    a few more passes over the whole word (A turns on the 1, a left sweep, the left end,
    the right sweep back), each followed by a few steps among the cells to the right of
    the turning point, until it halts there. *)

Inductive LR := LHalt | LTurn (stk rs : list Sym) | LFail.

(* The machine on the cells [rs] to the right, with the cells [stk] it has put behind
   it.  Stops at the halt or in A on a 1; fails if it needs a cell it does not have. *)
Fixpoint loc (f : nat) (stk rs : list Sym) (q : state) : LR :=
  match f with
  | O => LFail
  | S f =>
    match rs with
    | [] => LFail
    | s :: rs' =>
      match q, s with
      | A, 1%sym => LTurn stk rs'
      | _, _ =>
        match tm (q, s) with
        | None => LHalt
        | Some (w, R, q') => loc f (w :: stk) rs' q'
        | Some (w, L, q') =>
          match stk with
          | [] => LFail
          | x :: stk' => loc f stk' (x :: w :: rs') q'
          end
        end
      end
    end
  end.

Definition LRok (Lf Rt : side) (c : state * tape) (r : LR) : Prop :=
  match r with
  | LHalt => halts tm c
  | LTurn stk rs => c -->* (A, (stk *> Lf, 1%sym, rs *> Rt))
  | LFail => True
  end.

Lemma LRok_step Lf Rt c c' r : c -[ tm ]-> c' -> LRok Lf Rt c' r -> LRok Lf Rt c r.
Proof.
  intros Hs H. destruct r; cbn [LRok] in *.
  - eapply halts_evstep; [exact H|]. eapply evstep_step; [exact Hs|apply evstep_refl].
  - eapply evstep_step; [exact Hs|exact H].
  - exact I.
Qed.

Lemma lr_right (Lf Rt : side) q q' s w stk x rs : tm (q, s) = Some (w, R, q') ->
  (q, (stk *> Lf, s, (x :: rs) *> Rt)) -[ tm ]-> (q', ((w :: stk) *> Lf, x, rs *> Rt)).
Proof. intro H. exact (step_right H). Qed.

Lemma lr_left (Lf Rt : side) q q' s w stk x rs : tm (q, s) = Some (w, L, q') ->
  (q, ((x :: stk) *> Lf, s, rs *> Rt)) -[ tm ]-> (q', (stk *> Lf, x, (w :: rs) *> Rt)).
Proof. intro H. exact (step_left H). Qed.

Lemma loc_sound Lf Rt f : forall stk s rs q,
  LRok Lf Rt (q, (stk *> Lf, s, rs *> Rt)) (loc f stk (s :: rs) q).
Proof.
  induction f as [|f IH]; intros stk s rs q; [exact I|].
  cbn [loc].
  destruct q, s; try apply evstep_refl; cbv beta iota delta [tm];
    first
      [ destruct rs as [|x rs2];
        [destruct f; exact I|eapply LRok_step; [apply lr_right; reflexivity|apply IH]]
      | destruct stk as [|x stk2];
        [exact I|eapply LRok_step; [apply lr_left; reflexivity|apply IH]]
      | apply halted_halts; reflexivity ].
Qed.

Fixpoint cz (xs : list bool) : list Sym :=
  match xs with
  | [] => []
  | x :: xs => lt2 x ++ cz xs
  end.

Lemma zl2_cz xs : forall Sd, zl2 xs Sd = cz xs *> Sd.
Proof.
  induction xs as [|x xs IH]; intro Sd; cbn [zl2 cz]; [reflexivity|].
  rewrite IH. now destruct x.
Qed.

Fixpoint unlG (l : list Sym) : list bool :=
  match l with
  | a :: _ :: r => (match a with 0%sym => true | 1%sym => false end) :: unlG r
  | _ => []
  end.

Fixpoint eqbS (a b : list Sym) : bool :=
  match a, b with
  | [], [] => true
  | 0%sym :: a, 0%sym :: b => eqbS a b
  | 1%sym :: a, 1%sym :: b => eqbS a b
  | _, _ => false
  end.

Lemma eqbS_eq a : forall b, eqbS a b = true -> a = b.
Proof.
  induction a as [|x a IH]; intros [|y b] H; cbn in H; try reflexivity; try discriminate.
  - destruct x; discriminate.
  - destruct x, y; try discriminate; f_equal; auto.
Qed.

(* The pass over a word with a bulk behind it. *)
Lemma pass_bulk q wn U :
  rswL false [false] (rev (sx q (wn ++ rev (il U)))) =
  apB (rev (il (qs (par (par q wn) U) U)))
    (rswL false [false] (qs (par (par (par q wn) U) U) (rev wn))).
Proof.
  assert (hC : par q (wn ++ rev (il U)) = par (par q wn) U)
    by (now rewrite par_app, par_rev, par_il).
  rewrite sx_rev, hC, rev_app_distr, rev_involutive.
  pose proof (split_sweep U (rev wn) [] (par (par q wn) U)) as h.
  rewrite !app_nil_r in h. rewrite h.
  apply (rswL_acc _ false [false]).
Qed.

Definition passW (q : bool) (wn : list bool) (Aw Bw : list Uint63.int) (c : bool) :
    option (list bool * bool * list Uint63.int * list Uint63.int) :=
  let (A', cA) := sweepW c Aw in
  let (B', cB) := sweepW cA Bw in
  if Bool.eqb cB (par q wn) then
    match rswL false [false] (qs cB (rev' wn)) with
    | (Wn, e, None) => Some (Wn, e, A', B')
    | _ => None
    end
  else None.

Lemma passW_sound q wn Aw Bw c Wn e A' B' : passW q wn Aw Bw c = Some (Wn, e, A', B') ->
  rswL false [false] (rev (sx q (wn ++ rev (il (flat Aw ++ flat Bw))))) =
  (Wn ++ rev (il (flat A' ++ flat B')), e, None).
Proof.
  unfold passW, rev'. rewrite <- rev_alt.
  pose proof (sweepW_spec Aw c) as [a1 a2]. destruct (sweepW c Aw) as [A1 cA].
  pose proof (sweepW_spec Bw cA) as [b1 b2]. destruct (sweepW cA Bw) as [B1 cB].
  cbn [Datatypes.fst snd] in *.
  destruct (Bool.eqb cB (par q wn)) eqn:E; [|discriminate]. apply eqb_prop in E.
  destruct (rswL false [false] (qs cB (rev wn))) as [[W1 e1] [r1|]] eqn:R; [discriminate|].
  intro H. inversion H; subst W1 e1 A1 B1; clear H.
  set (U := flat Aw ++ flat Bw).
  assert (hp : par c U = par q wn) by (unfold U; rewrite par_app, <- a2, <- b2; exact E).
  assert (hc : par (par q wn) U = c) by (rewrite <- hp; apply par_par).
  rewrite pass_bulk, hc, hp, <- E, R. cbn [apB]. unfold U.
  now rewrite qs_app, a1, b1, <- a2.
Qed.

Definition pass2 (q : bool) (wn : list bool) (Aw Bw : list Uint63.int) :=
  match passW q wn Aw Bw false with
  | Some x => Some x
  | None => passW q wn Aw Bw true
  end.

Lemma pass2_sound q wn Aw Bw Wn e A' B' : pass2 q wn Aw Bw = Some (Wn, e, A', B') ->
  rswL false [false] (rev (sx q (wn ++ rev (il (flat Aw ++ flat Bw))))) =
  (Wn ++ rev (il (flat A' ++ flat B')), e, None).
Proof.
  unfold pass2. destruct (passW q wn Aw Bw false) as [x|] eqn:E.
  - intro H. inversion H; subst x. exact (passW_sound _ _ _ _ _ _ _ _ _ E).
  - apply passW_sound.
Qed.

Definition locF : nat := 4096.

Fixpoint tailRun (f : nat) (wn : list bool) (Aw Bw : list Uint63.int) (rs : list Sym) : bool :=
  match f with
  | O => false
  | S f =>
    match pass2 true wn Aw Bw with
    | None => false
    | Some (Wn, e, A', B') =>
      match loc locF [] (0%sym :: rs) (fst e) with
      | LHalt => true
      | LTurn stk rs' => eqbS (cz (unlG stk)) stk && tailRun f (unlG stk ++ Wn) A' B' rs'
      | LFail => false
      end
    end
  end.

Lemma tailRun_sound f : forall wn Aw Bw rs, tailRun f wn Aw Bw rs = true -> forall p Rt,
  halts tm (A, (zl2 (wn ++ rev (il (flat Aw ++ flat Bw))) (pre p), 1%sym, rs *> Rt)).
Proof.
  induction f as [|f IH]; intros wn Aw Bw rs H p Rt; cbn [tailRun] in H; [discriminate|].
  destruct (pass2 true wn Aw Bw) as [[[[Wn e] A'] B']|] eqn:hp; [|discriminate].
  apply pass2_sound in hp.
  set (W := wn ++ rev (il (flat Aw ++ flat Bw))) in *.
  set (p' := xorb p (par true W)).
  set (Lf := zl2 (Wn ++ rev (il (flat A' ++ flat B'))) (pre p')).
  assert (G : (A, (zl2 W (pre p), 1%sym, rs *> Rt)) -->* (fst e, (Lf, 0%sym, rs *> Rt))).
  { eapply evstep_step with (c' := zl2 W (pre p) <{{pst true}} [0]%sym *> rs *> Rt).
    { apply step_left. reflexivity. }
    eapply evstep_trans; [apply sweep2|].
    eapply evstep_trans; [apply lend|].
    eapply evstep_trans; [apply (rs_from _ false [false])|].
    rewrite hp. apply evstep_refl. }
  remember (loc locF [] (0%sym :: rs) (fst e)) as res eqn:ER.
  assert (hl : LRok Lf Rt (fst e, (Lf, 0%sym, rs *> Rt)) res)
    by (rewrite ER; apply (loc_sound Lf Rt locF [] 0%sym rs (fst e))).
  clear ER. destruct res as [|stk rs'|]; [| |discriminate].
  - eapply halts_evstep; [exact hl|exact G].
  - apply andb_true_iff in H. destruct H as [hz ht]. apply eqbS_eq in hz.
    eapply halts_evstep; [|eapply evstep_trans; [exact G|exact hl]].
    specialize (IH _ _ _ _ ht p' Rt).
    unfold Lf. rewrite <- hz, <- zl2_cz, <- zl2_app, app_assoc. exact IH.
Qed.

(* Blank letters at the near end of the far part belong to the near part. *)
Fixpoint strip (N Fa : list bool) : list bool * list bool :=
  match Fa with
  | false :: Fa' => strip (N ++ [false]) Fa'
  | _ => (N, Fa)
  end.

Lemma strip_cfg Fa : forall N Y X,
  let '(N', Fa') := strip N Fa in
  zl2 N ([1]%sym *> zl2 (Fa ++ Y) X) = zl2 N' ([1]%sym *> zl2 (Fa' ++ Y) X).
Proof.
  induction Fa as [|[|] Fa IH]; intros N Y X; cbn [strip]; try reflexivity.
  specialize (IH (N ++ [false]) Y X). destruct (strip (N ++ [false]) Fa) as [N' Fa'].
  rewrite <- IH, (zl2_app N [false]). reflexivity.
Qed.

Definition firstRun (ps : PS) : bool :=
  match wst ps, tc (tA ps), tc (tB ps) with
  | T2 Nn Fn _ s r, [], [] =>
    match strip Nn Fn with
    | (N, true :: On) =>
      negb (par true N) &&
      match pass2 false (true :: On) (tw (tA ps)) (tw (tB ps)) with
      | Some (Wn, true, A', B') =>
        tailRun 64 Wn A' B' (cz (rev (sx true N)) ++ lt2 true ++ cz s)
      | _ => false
      end
    | _ => false
    end
  | _, _, _ => false
  end.

Theorem tail_halts ps : firstRun ps = true -> halts tm (cfg (abs ps)).
Proof.
  destruct ps as [st [aw ac ap] [bw bc bp] sk]. unfold firstRun, abs, cur. cbn [wst tA tB sK tw tc].
  destruct st as [|Nn Fn p s r|]; try discriminate.
  destruct ac; [|discriminate]. destruct bc; [|discriminate].
  pose proof (strip_cfg Fn Nn (rev (il (flat aw ++ flat bw))) (pre p)) as HS.
  destruct (strip Nn Fn) as [N [|[|] On]]; try discriminate.
  intro H. apply andb_true_iff in H. destruct H as [hN H]. apply negb_true_iff in hN.
  destruct (pass2 false (true :: On) aw bw) as [[[[Wn [|]] A'] B']|] eqn:hp; try discriminate.
  apply pass2_sound in hp.
  cbn [rev rnL addB addS cfg]. rewrite HS. clear HS.
  set (Fa := (true :: On) ++ rev (il (flat aw ++ flat bw))) in *.
  set (R0 := zl2 (true :: s ++ flat sk) (rt r)).
  set (p' := xorb p (par false Fa)).
  eapply halts_evstep.
  { apply (tailRun_sound _ _ _ _ _ H p' (zl2 (flat sk) (rt r))). }
  eapply evstep_trans with (c' := zl2 N ([1]%sym *> zl2 Fa (pre p)) <{{pst true}} R0).
  { unfold R0. cbn [zl2 lt2 pst]. destruct (zl2 N _). execute. }
  eapply evstep_trans; [apply sweep2|]. rewrite hN. cbn [pst].
  eapply evstep_trans; [apply o_even|].
  eapply evstep_trans; [apply (sweep2 Fa (pre p) false)|].
  eapply evstep_trans; [apply lend|].
  eapply evstep_trans; [apply (rs_from _ false [false])|].
  rewrite hp. cbn [rswC fst].
  assert (E : zl2 (rev (sx true N)) R0 =
    (cz (rev (sx true N)) ++ lt2 true ++ cz s) *> zl2 (flat sk) (rt r)).
  { unfold R0. cbn [zl2]. rewrite zl2_app, (zl2_cz (rev (sx true N))), (zl2_cz s).
    now rewrite !Str_app_assoc. }
  rewrite E. apply evstep_refl.
Qed.

(** ** The policy

    Nothing below is trusted: a wrong choice or a wrong hint makes a check of [exec]
    fail.  The parities of a bulk before each of the next sweeps do not depend on the
    constants of those sweeps as long as the bulk is a multiple of the block length and
    fewer sweeps than a block are put off, so they are computed once per block, by the
    same [flushW] with constants zero. *)

Record Par := mkPar {
  pt0 : nat; pt1 : nat; pmuT : nat; ploX : nat; pmidX : nat; phiX : nat; pcrit : nat;
  psLo : nat; psHi : nat; pblk : nat; pD : nat }.

Record PX := mkPX {
  xLA : list bool; xpA : N; xHt : list bool; xhA : bool; xhB : bool; xreb : bool;
  xforce : bool; xlast : bool; xsNeed : nat; xstall : nat; xpB : nat; xtot : N }.

Definition hintsOf (t : nat) (ws : list Uint63.int) : list bool :=
  snd (flushW t ws (repeat false (32 * 2 ^ t))).

Definition flushStep (mid : bool) (p : nat) : cmd :=
  if Nat.leb 32 p then CFlush mid (Nat.log2 (Nat.div p 32)) else CSweep mid.

Fixpoint odds (l : list bool) : list bool :=
  match l with
  | _ :: u :: l => u :: odds l
  | _ => []
  end.

Fixpoint ilRun (acc : nat) (l : list bool) : nat :=
  match l with
  | false :: _ :: l => ilRun (S acc) l
  | _ => acc
  end.

Definition nop : cmd := CStash 0.

(* Move letters between the window and the middle bulk; [None] if nothing to do. *)
Definition retile (P : Par) (force : bool) (ps : PS) : option cmd :=
  let s1 := 2 ^ pt1 P in
  let unit := 64 * s1 in
  let fr := far (wst ps) in
  let f := length fr in
  let push (target : nat) :=
    let R := rev' fr in
    let q := Nat.min (Nat.div (f - target) unit) (Nat.div (ilRun 0 R) (32 * s1)) in
    if Nat.eqb q 0 then None
    else Some (CToBulk (packs (q * s1) (odds (firstn (q * unit) R)))) in
  if cross (wst ps) then
    if Nat.ltb f (ploX P) || force then
      let nB := length (tw (tB ps)) in
      let q := Nat.min (Nat.div nB s1) (Nat.max 1 (Nat.div (pmidX P + unit - f) unit)) in
      if Nat.eqb q 0 then None else Some (CFromBulk (q * s1))
    else if Nat.ltb (phiX P) f then push (pmidX P)
    else None
  else if Nat.leb (pmuT P + 2 * unit) f then push (pmuT P)
  else None.

Definition pol (P : Par) (target : N) (x : PX) (ps : PS) (d : nat) : option (cmd * PX) :=
  let s0 := 2 ^ pt0 P in
  let pB := length (tc (tB ps)) in
  let dS := if xlast x then pB - xpB x else 0 in
  let pA := (xpA x + N.of_nat dS)%N in
  let tot := (xtot x + N.of_nat d)%N in
  let LA := skipn dS (xLA x) in
  let stalled := xlast x && Nat.eqb d 0 && Nat.eqb dS 0 in
  let stall := if xlast x then (if stalled then S (xstall x) else 0) else xstall x in
  let force := xforce x || stalled in
  let sNeed := if stalled then length (sOf (wst ps)) + 2048 else xsNeed x in
  let mk LA' pA' H' hA' hB' reb' force' last' sNeed' :=
    mkPX LA' pA' H' hA' hB' reb' force' last' sNeed' stall pB tot in
  let tA' := N.log2 (pA / 32) in
  let fA := if N.leb 32 pA then CFlush false (N.to_nat tA') else CSweep false in
  let pA1 := (if N.leb 32 pA then pA - 32 * 2 ^ tA' else pA - 1)%N in
  if Nat.ltb 3 stall then Some (CToBulk [], x) (* give up: this fails *)
  else if N.eqb tot target then
    if Nat.ltb 0 pB then Some (flushStep true pB, mk LA pA (xHt x) (xhA x) false (xreb x) force false sNeed)
    else if N.ltb 0 pA then Some (fA, mk LA pA1 (xHt x) false false (xreb x) force false sNeed)
    else None
  else if (xhA x && isnil LA) || xreb x then
    if Nat.ltb 0 pB then Some (flushStep true pB, mk LA pA (xHt x) (xhA x) false true force false sNeed)
    else if N.ltb 0 pA then Some (fA, mk LA pA1 (xHt x) false false true force false sNeed)
    else
      let nA := length (tw (tA ps)) in
      let nB := length (tw (tB ps)) in
      let x2 := mk LA 0%N (xHt x) false false false force false sNeed in
      if Nat.leb (pD P + s0) nB then Some (CMove true (Nat.div (nB - pD P) s0 * s0), x2)
      else if Nat.ltb nB (pD P) && Nat.ltb 0 nA then
        Some (CMove false (Nat.min nA (Nat.div (pD P - nB + s0 - 1) s0 * s0)), x2)
      else Some (nop, x2)
  else if negb (xhA x) then
    Some (nop, mk (hintsOf (pt0 P) (tw (tA ps))) 0%N (xHt x) true false false force false sNeed)
  else
    let f := length (far (wst ps)) in
    let cr := cross (wst ps) in
    let al := Nat.eqb (Nat.modulo pB 32) 0 in
    let want := if cr then Nat.ltb f (ploX P) || Nat.ltb (phiX P) f
                else Nat.leb (pmuT P + 128 * 2 ^ pt1 P) f in
    let needB := Nat.leb (length (xHt x)) pB || force || negb (xhB x) || (al && want)
                 || (cr && Nat.ltb f (pcrit P)) || Nat.ltb (phiX P + pcrit P) f in
    if needB && Nat.ltb 0 pB then
      Some (flushStep true pB, mk LA pA (xHt x) true false false force false sNeed)
    else if Nat.eqb pB 0 && cr && N.eqb (N.modulo pA 32) 0 && N.ltb 0 pA
            && negb (isnil (tw (tA ps)))
            && Nat.ltb (length (tw (tB ps))) (Nat.div (pD P) 4) then
      (* the middle bulk runs low: bring words back from the far bulk *)
      Some (nop, mk LA pA (xHt x) true false true force false sNeed)
    else
      match (if Nat.eqb pB 0 then retile P force ps else None) with
      | Some c => Some (c, mk LA pA (xHt x) true false false false false sNeed)
      | None =>
        if negb (xhB x) || force then
          if force && cr && negb (isnil (tw (tA ps))) && isnil (tw (tB ps)) then
            Some (nop, mk LA pA (xHt x) true false true false false sNeed)
          else
            Some (nop, mk LA pA (xorl LA (hintsOf (pt1 P) (tw (tB ps)))) true true false false false sNeed)
        else
          let sl := length (sOf (wst ps)) in
          if hasS (wst ps) && Nat.ltb sl (Nat.max (psLo P) sNeed) && negb (isnil (sK ps)) then
            Some (CRefill 64, mk LA pA (xHt x) true true false false false sNeed)
          else if Nat.ltb (psHi P) sl then
            Some (CStash (Nat.div (sl - psLo P - Nat.div (psHi P - psLo P) 2) 32),
                  mk LA pA (xHt x) true true false false false 0)
          else
            let H := xHt x in
            let rem := (target - tot)%N in
            let n := if N.ltb rem (N.of_nat (pblk P)) then N.to_nat rem else pblk P in
            if isnil (tw (tA ps)) && isnil (tw (tB ps)) then
              Some (CPlain n, mk LA pA H true true false false true 0)
            else
              Some (CRun (fun csr => nth (length csr) H false) (fun cs => xorl cs LA) n
                      (Nat.min (length H - pB) (32 - Nat.modulo pB 32)),
                    mk LA pA H true true false false true 0)
      end.

Definition PS0 : PS := mkPS S0 (mkT [] [] []) (mkT [] [] []) [].
Definition PX0 : PX := mkPX [] 0%N [] false false false false false 0 0 0 0%N.

Lemma abs_PS0 : abs PS0 = S0.
Proof. reflexivity. Qed.

(** ** The run *)

Definition seg (P : Par) (n : N) (ps : PS) : option PS :=
  drive (pol P n) 1000000000%positive PX0 ps.

Lemma seg_sound P n ps ps' : seg P n ps = Some ps' -> Reach ps ps'.
Proof. apply drive_sound. Qed.

(* One evaluation gives the halt. *)
Definition finOK (o : option PS) : bool :=
  match o with
  | Some ps => isnil (tp (tA ps)) && isnil (tp (tB ps)) && firstRun ps
  | None => false
  end.

Theorem halts_of_seg P n : finOK (seg P n PS0) = true -> halts tm c0.
Proof.
  unfold finOK. destruct (seg P n PS0) as [ps|] eqn:E; [|discriminate].
  intro H. apply andb_true_iff in H. destruct H as [H F].
  apply andb_true_iff in H. destruct H as [HA HB].
  apply seg_sound in E.
  assert (G : Good ps).
  { destruct ps as [st [aw ac ap] [bw bc bp] sk]. cbn [tA tB tp] in HA, HB.
    destruct ap; [|discriminate]. destruct bp; [|discriminate].
    unfold firstRun in F. cbn [wst tA tB tc] in F.
    destruct st as [|N On p s r|]; try discriminate.
    destruct ac; [|discriminate]. destruct bc; [|discriminate].
    split; reflexivity. }
  destruct (E G) as [_ [d Ed]]. rewrite abs_PS0 in Ed.
  exact (halts_of_list_run d _ Ed (tail_halts _ F)).
Qed.

(* The parameters of the policy: block sizes of the two bulks, window and stash bounds. *)
Definition runPar : Par := mkPar 10 1 64 400 600 900 60 512 4096 300 4096.

Lemma halt : halts tm c0.
Proof.
  apply (halts_of_seg runPar 245194932%N).
  native_cast_no_check (eq_refl true).
Qed.
