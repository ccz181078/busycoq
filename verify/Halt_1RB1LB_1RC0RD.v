(** * 1RB1LB_1RC0RD_0LA1RE_0RF1LC_1LA0RB_---1LC halts

    The run is organised in levels.  At the start of a level the tape holds a binary
    counter word [b] with value [T] (least significant bit first).  The level first counts
    a long block of cells up through every value below 4^(2 + 2T); then an end phase eats
    the counter word and leaves a new one, which is, up to a fixed head and tail, the old
    word divided by 3.  The remainder of the division decides the class of the next level.
    The values grow like a power tower: about 4 million at level 2, a number with 17
    million bits at level 3.

    The file follows the machine through 14 levels.  The counter words are block words,
    literals and periods repeated a number of times; only a lower bound and a stride
    divisible by the remaining powers of 2 and 3 need to be evaluated.  The
    end phase of level 14 reaches the undefined transition (state F reading 0).

    Based on DennisKoshta's busycoq PR #66. The machine model is shared with Eqv_WordPairs.
    At the end of this file, one checked block transducer handles all levels. *)

From BusyCoq Require Import Individual62.
From BusyCoq Require Helper Eqv_WordPairs.
Require ZifyNat Lia PeanoNat String Bool NArith Arith ZArith.
From Coq Require Lists.List.

Import (notations) Coq.Strings.String.

Definition tm := Eval compute in (TM_from_str "1RB1LB_1RC0RD_0LA1RE_0RF1LC_1LA0RB_---1LC").

Import ZifyNat Lia Arith PeanoNat Bool NArith ZArith.
Import Individual62.
Import Coq.Lists.List ListNotations.

Module Words := Eqv_WordPairs.TM80.

(* At this layer only preservation of halting matters. An undefined
   transition discharges the continuation immediately. *)
Definition stops := iter_halts Words.f.

Lemma back c :
  match Words.f c with Some d => stops d | None => True end -> stops c.
Proof.
  unfold stops. destruct (Words.f c) eqn:E; intro H.
  - eapply iter_halts_S; eassumption.
  - now constructor.
Qed.

(* A digit is 10 or 11. A tick scans digits with a small control state, decodes
   the stack on return, and may restart at the root before reaching the next tick. *)
Definition dsym (d : bool) : list Sym := if d then [1; 1]%sym else [1; 0]%sym.

Fixpoint dsyms (ds : list bool) : list Sym :=
  match ds with
  | [] => []
  | d :: ds => dsym d ++ dsyms ds
  end.

Lemma dsyms_cons : forall d ds r,
  dsyms (d :: ds) *> r = dsym d *> (dsyms ds *> r).
Proof.
  intros d ds r. cbn [dsyms]. apply Str_app_assoc.
Qed.

Inductive St := Q0 | Q1 | Q2 | Q4 | Q5.

Definition hd (s : St) : Words.Head :=
  match s with
  | Q0 => Words.H0 | Q1 => Words.H1 | Q2 => Words.H2 | Q4 => Words.H4 | Q5 => Words.H5
  end.

Definition step1 (s : St) (d : bool) : option (St * list Words.Word) :=
  match s, d with
  | Q4, true  => Some (Q0, [Words.W1; Words.W1])
  | Q4, false => None
  | Q0, true  => Some (Q5, [Words.W1])
  | Q0, false => Some (Q4, [Words.W10])
  | Q5, true  => Some (Q2, [Words.W1; Words.W1])
  | Q5, false => Some (Q1, [Words.W1; Words.W1])
  | Q2, true  => Some (Q0, [Words.W1; Words.W1; Words.W1])
  | Q2, false => None
  | Q1, true  => Some (Q0, [Words.W1; Words.W10])
  | Q1, false => Some (Q0, [Words.W1; Words.W1; Words.W1])
  end.

Definition stopstk (s : St) : list Words.Word :=
  match s with Q2 => [Words.W1] | _ => [] end.

Inductive ScanRes := Fin (s : St) (p : list Words.Word) | Stop (p : list Words.Word) (rest : list bool).

Fixpoint scanr (s : St) (ds : list bool) : ScanRes :=
  match ds with
  | [] => Fin s []
  | d :: ds' =>
    match step1 s d with
    | Some (s1, p1) =>
      match scanr s1 ds' with
      | Fin s2 p2 => Fin s2 (p2 ++ p1)
      | Stop p2 rest => Stop (p2 ++ p1) rest
      end
    | None => Stop (stopstk s) ds'
    end
  end.

Lemma scanr_app : forall ds1 ds2 s,
  scanr s (ds1 ++ ds2) =
  match scanr s ds1 with
  | Fin s1 p1 =>
    match scanr s1 ds2 with
    | Fin s2 p2 => Fin s2 (p2 ++ p1)
    | Stop p2 rest => Stop (p2 ++ p1) rest
    end
  | Stop p rest => Stop p (rest ++ ds2)
  end.
Proof.
  induction ds1 as [| d ds1 IH]; intros ds2 s.
  - cbn. destruct (scanr s ds2); rewrite app_nil_r; reflexivity.
  - cbn [app scanr]. destruct (step1 s d) as [[s1 p1] |]; [| reflexivity].
    rewrite IH. destruct (scanr s1 ds1) as [s2 p2 | p2 rest]; [| reflexivity].
    destruct (scanr s2 ds2); rewrite app_assoc; reflexivity.
Qed.

Definition safe_end (s : St) : bool :=
  match s with Q0 | Q1 | Q5 => true | Q2 | Q4 => false end.

Lemma scanr_ones3 : forall t,
  scanr Q0 (repeat true (3 * t)) = Fin Q0 (repeat Words.W1 (6 * t)).
Proof.
  induction t as [| t IH].
  - reflexivity.
  - replace (3 * S t) with (S (S (S (3 * t)))) by lia.
    cbn [repeat scanr step1]. rewrite IH.
    replace (6 * S t) with (6 * t + 6) by lia.
    rewrite repeat_app, <- !app_assoc. reflexivity.
Qed.

Fixpoint dec2 (pend : bool) (l : list Words.Word) : list bool * bool :=
  match l with
  | [] => ([], pend)
  | Words.W10 :: l' => let (o, rt) := dec2 pend l' in (o ++ [true], rt)
  | Words.W1 :: l' =>
    if pend then let (o, rt) := dec2 false l' in (o ++ [false], rt)
    else dec2 true l'
  end.

Definition dec (l : list Words.Word) : list bool * bool := dec2 false l.

Inductive PassRes := PHalt | PNil (ds : list bool) | PRoot (T : list bool).

Definition finish (stk : list Words.Word) (tail : list bool) : PassRes :=
  match dec stk with
  | (o, false) => PNil (o ++ tail)
  | (o, true) => PRoot (true :: false :: o ++ tail)
  end.

Definition dpass (s : St) (l0 : list Words.Word) (ds : list bool) : PassRes :=
  match scanr s ds with
  | Stop p rest => finish (p ++ l0) (true :: rest)
  | Fin s' p => if safe_end s' then finish (p ++ l0) [true] else PHalt
  end.

Definition D0 : list bool := [true; true; false; true; true].

Lemma start : stops (Words.ret [] (dsyms D0 *> 0inf)) -> stops Words.cfg0.
Proof.
  intro H. do 21 (apply back; cbn [Words.cfg0 Words.f Str_app]). exact H.
Qed.

Definition done p := match p with
  | PHalt => True
  | PNil ds => stops (Words.ret [] (dsyms ds *> 0inf))
  | PRoot ds => stops (Words.run Words.H0 [] (dsyms ds *> 0inf))
  end.

Lemma decode l pend tail :
  (let '(o,b) := dec2 pend l in
    done (if b then PRoot (true :: false :: o ++ tail) else PNil (o ++ tail))) ->
  stops (Words.ret (if pend then Words.W1 :: l else l) (dsyms tail *> 0inf)).
Proof.
  revert pend tail. induction l as [|[] l IH]; intros [] tail; cbn [dec2]; intro H.
  - apply back. exact H.
  - exact H.
  - apply back. apply (IH false (false :: tail)).
    destruct (dec2 false l) as [o b]. now rewrite <- app_assoc in H.
  - exact (IH true tail H).
  - do 3 apply back. apply (IH true (true :: tail)).
    destruct (dec2 true l) as [o b]. now rewrite <- app_assoc in H.
  - apply back. apply (IH false (true :: tail)).
    destruct (dec2 false l) as [o b]. now rewrite <- app_assoc in H.
Qed.

Lemma finish_ok l tail : done (finish l tail) ->
  stops (Words.ret l (dsyms tail *> 0inf)).
Proof.
  intro H. apply (decode l false tail). unfold finish, dec in H.
  now destruct (dec2 false l) as [o []].
Qed.

Lemma pass_ok ds s l : done (dpass s l ds) ->
  stops (Words.run (hd s) l (dsyms ds *> 0inf)).
Proof.
  unfold dpass. revert s l. induction ds as [|d ds IH]; intros s l H.
  - destruct s; cbn [scanr safe_end app] in H; apply back.
    1,3: apply back.
    all: first [exact I | exact (finish_ok l [true] H)].
  - rewrite dsyms_cons. cbn [scanr] in H.
    destruct (step1 s d) as [[s' p]|] eqn:E.
    + enough (K : done (dpass s' (p ++ l) ds)).
      { specialize (IH s' (p ++ l) K). destruct s, d; inversion E; subst; do 2 apply back; exact IH. }
      unfold dpass. destruct (scanr s' ds); now rewrite <- app_assoc in H.
    + apply (finish_ok (stopstk s ++ l) (true :: ds)) in H.
      destruct s, d; try discriminate; do 2 apply back; exact H.
Qed.

Fixpoint rootloop (fuel : nat) (T : list bool) : option (list bool) :=
  match fuel with
  | O => None
  | S f =>
    match dpass Q0 [] T with
    | PHalt => None
    | PNil ds' => Some ds'
    | PRoot T' => rootloop f T'
    end
  end.

Definition tickF (fuel : nat) (ds : list bool) : option (list bool) :=
  match dpass Q4 [Words.W10] ds with
  | PHalt => None
  | PNil ds' => Some ds'
  | PRoot T => rootloop fuel T
  end.

Lemma root_ok k ds ds' : rootloop k ds = Some ds' ->
  done (PNil ds') -> done (PRoot ds).
Proof.
  revert ds. induction k as [|k IH]; intros ds; [discriminate|].
  cbn [rootloop]. intros E H. apply (pass_ok ds Q0 []).
  destruct (dpass Q0 [] ds); [discriminate|now injection E as ->|eauto].
Qed.

Lemma tick_ok k ds ds' : tickF k ds = Some ds' ->
  done (PNil ds') -> done (PNil ds).
Proof.
  unfold tickF. intros E H. apply back. apply (pass_ok ds Q4 [Words.W10]).
  destruct (dpass Q4 _ _); [discriminate|now injection E as ->|eapply root_ok; eassumption].
Qed.

Definition rep10 (k : nat) : list bool := concat (repeat [true; false] k).
Definition rep01 (k : nat) : list bool := concat (repeat [false; true] k).
Definition blocks (k : nat) : list Words.Word := concat (repeat [Words.W10; Words.W1; Words.W1] k).

Lemma concat_repeat_snoc {A : Type} (x : list A) : forall k,
  concat (repeat x (S k)) = concat (repeat x k) ++ x.
Proof.
  induction k as [| k IH]; cbn [repeat concat] in *.
  - rewrite !app_nil_r. reflexivity.
  - rewrite IH at 1. rewrite app_assoc. reflexivity.
Qed.

Lemma true_rep01 : forall k, true :: rep01 k = rep10 k ++ [true].
Proof.
  unfold rep01, rep10. induction k as [| k IH]; [reflexivity |].
  cbn [repeat concat app]. rewrite IH. reflexivity.
Qed.

Lemma scanr_rep10 : forall k, scanr Q4 (rep10 k) = Fin Q4 (blocks k).
Proof.
  unfold rep10, blocks. induction k as [| k IH]; [reflexivity |].
  cbn [repeat concat app scanr step1]. rewrite IH. rewrite <- app_assoc.
  exact (f_equal (Fin Q4) (eq_sym (concat_repeat_snoc [Words.W10; Words.W1; Words.W1] k))).
Qed.

Lemma scanr_rep10_app : forall k ds,
  scanr Q4 (rep10 k ++ ds) =
  match scanr Q4 ds with
  | Fin s p => Fin s (p ++ blocks k)
  | Stop p rest => Stop (p ++ blocks k) rest
  end.
Proof.
  intros k ds. rewrite scanr_app, scanr_rep10. reflexivity.
Qed.

Lemma dec2_app p pend l :
  dec2 pend (p ++ l) =
  (fst (dec2 (snd (dec2 pend p)) l) ++ fst (dec2 pend p),
   snd (dec2 (snd (dec2 pend p)) l)).
Proof.
  revert pend. induction p as [|[] p IH]; intro pend.
  - cbn. now destruct (dec2 pend l); cbn; rewrite app_nil_r.
  - destruct pend; [|apply (IH true)]. cbn [app dec2].
    rewrite IH. destruct (dec2 false p); cbn. now rewrite app_assoc.
  - cbn [app dec2]. rewrite IH. destruct (dec2 pend p); cbn. now rewrite app_assoc.
Qed.

Lemma dec2_blocks : forall k pend l,
  dec2 pend (blocks k ++ l) = (fst (dec2 pend l) ++ rep01 k, snd (dec2 pend l)).
Proof.
  intros k pend l. revert pend l. induction k as [| k IH]; intros pend l.
  - unfold rep01. cbn [blocks repeat concat app]. destruct (dec2 pend l); cbn.
    rewrite app_nil_r. reflexivity.
  - unfold blocks. cbn [repeat concat app]. fold (blocks k).
    unfold rep01. rewrite (concat_repeat_snoc _ k). fold (rep01 k).
    destruct pend; cbn [dec2]; rewrite IH; cbn; rewrite <- !app_assoc; reflexivity.
Qed.

Definition shiftR (k : nat) (x : PassRes) : PassRes :=
  match x with
  | PHalt => PHalt
  | PNil d => PNil (rep10 k ++ d)
  | PRoot (true :: false :: d) => PRoot (true :: false :: rep10 k ++ d)
  | PRoot T => PRoot T
  end.

Lemma finish_shift : forall p k tail,
  finish ((p ++ blocks k) ++ [Words.W10]) tail = shiftR k (finish (p ++ [Words.W10]) tail).
Proof.
  intros p k tail. unfold finish, dec. rewrite <- app_assoc.
  rewrite !(dec2_app p), dec2_blocks. destruct (dec2 false p) as [q pd].
  destruct pd; cbn [dec2 fst snd app shiftR];
    rewrite <- !app_assoc, (app_comm_cons (rep01 k) (q ++ tail) true), true_rep01,
      <- app_assoc; reflexivity.
Qed.

Theorem dpass_shift : forall k ds,
  dpass Q4 [Words.W10] (rep10 k ++ ds) = shiftR k (dpass Q4 [Words.W10] ds).
Proof.
  intros k ds. unfold dpass. rewrite scanr_rep10_app.
  destruct (scanr Q4 ds) as [s' p | p rest].
  - destruct (safe_end s'); [apply finish_shift | reflexivity].
  - apply finish_shift.
Qed.

Corollary dpass_shift_nil : forall k ds d,
  dpass Q4 [Words.W10] ds = PNil d ->
  dpass Q4 [Words.W10] (rep10 k ++ ds) = PNil (rep10 k ++ d).
Proof. intros k ds d H. rewrite dpass_shift, H. reflexivity. Qed.

Corollary dpass_shift_halt : forall k ds,
  dpass Q4 [Words.W10] ds = PHalt ->
  dpass Q4 [Words.W10] (rep10 k ++ ds) = PHalt.
Proof. intros k ds H. rewrite dpass_shift, H. reflexivity. Qed.

Corollary dpass_shift_root : forall k ds d,
  dpass Q4 [Words.W10] ds = PRoot (true :: false :: d) ->
  dpass Q4 [Words.W10] (rep10 k ++ ds) = PRoot (true :: false :: rep10 k ++ d).
Proof. intros k ds d H. rewrite dpass_shift, H. reflexivity. Qed.

Corollary tickF_shift_nil : forall fuel k ds d,
  dpass Q4 [Words.W10] ds = PNil d ->
  tickF fuel (rep10 k ++ ds) = Some (rep10 k ++ d).
Proof.
  intros fuel k ds d H. unfold tickF. rewrite (dpass_shift_nil k ds d H). reflexivity.
Qed.

Fixpoint tickN (fuel n : nat) (ds : list bool) : option (list bool) :=
  match n with
  | O => Some ds
  | S n' => match tickF fuel ds with Some d' => tickN fuel n' d' | None => None end
  end.

Theorem halt_from_ticks fuel n ds :
  tickN fuel n D0 = Some ds -> dpass Q4 [Words.W10] ds = PHalt -> halts tm c0.
Proof.
  intros E F. apply (Words.eqv_model true). apply start.
  enough (H : done (PNil ds)).
  { change (done (PNil D0)). revert E. generalize D0.
    induction n as [|n IH]; intros d; cbn [tickN].
    - now intros [= ->].
    - destruct (tickF fuel d) eqn:T; [|discriminate].
      intro E. eapply tick_ok; [exact T|now apply IH]. }
  apply back. apply (pass_ok ds Q4 [Words.W10]). rewrite F. exact I.
Qed.

Definition S12_7 : list bool :=
  [false; false; true] ++ rep10 12 ++ [true; true; true] ++ repeat false 7 ++ [true].

Lemma D0_to_S12_7 : tickN 3 27 D0 = Some S12_7.
Proof. vm_compute. reflexivity. Qed.

(* Counter bits are little endian. A bit occupies two cells at even offsets
   and one at odd offsets in the bit list. *)
Fixpoint encb (odd : bool) (b : list bool) : list bool :=
  match b with
  | [] => []
  | x :: b' => (if odd then [x] else [x; x]) ++ encb (negb odd) b'
  end.

Lemma encb_even2 : forall u x l,
  encb false (repeat x (2 * u) ++ l) = repeat x (3 * u) ++ encb false l.
Proof.
  induction u as [| u IH]; intros x l; [reflexivity |].
  replace (2 * S u) with (S (S (2 * u))) by lia.
  replace (3 * S u) with (S (S (S (3 * u)))) by lia.
  cbn [repeat app encb negb]. rewrite IH. reflexivity.
Qed.

Lemma repeat_snoc1 {A : Type} (x : A) : forall m, repeat x m ++ [x] = x :: repeat x m.
Proof. induction m as [| m IH]; [reflexivity | cbn; rewrite IH; reflexivity]. Qed.

Lemma dec2_W1s : forall m pend l,
  dec2 pend (repeat Words.W1 (2 * m) ++ l) =
  (fst (dec2 pend l) ++ repeat false m, snd (dec2 pend l)).
Proof.
  induction m as [| m IH]; intros pend l.
  - change (repeat Words.W1 (2 * 0) ++ l) with l.
    destruct (dec2 pend l); cbn. rewrite app_nil_r. reflexivity.
  - replace (2 * S m) with (S (S (2 * m))) by lia.
    destruct pend; cbn [repeat app dec2]; rewrite IH; cbn;
      rewrite <- app_assoc, repeat_snoc1; reflexivity.
Qed.

Lemma scan_1101 :
  scanr Q4 [true; true; false; true] =
  Fin Q0 [Words.W1; Words.W10; Words.W1; Words.W1; Words.W1; Words.W1; Words.W1].
Proof. reflexivity. Qed.

Theorem counter_inc_pass : forall t rest R,
  dpass Q4 [Words.W10]
    ([true; true; false; true] ++ encb false (repeat true t ++ false :: rest) ++ R) =
  PNil ([true; false; false; false; true] ++ encb false (repeat false t ++ true :: rest) ++ R).
Proof.
  intros t rest R.
  destruct (Nat.Even_or_Odd t) as [[u ->] | [u ->]].
  - rewrite !encb_even2. unfold dpass. rewrite <- !app_assoc.
    rewrite scanr_app, scan_1101.
    rewrite scanr_app, scanr_ones3.
    cbn [scanr step1 stopstk app encb negb].
    unfold finish, dec.
    replace (6 * u) with (2 * (3 * u)) by lia.
    cbn [dec2]. rewrite <- app_assoc, dec2_W1s. cbn.
    rewrite <- !app_assoc. reflexivity.
  - rewrite !repeat_app, <- !app_assoc, !encb_even2.
    unfold dpass. rewrite <- !app_assoc.
    rewrite scanr_app, scan_1101.
    rewrite scanr_app, scanr_ones3.
    cbn [scanr step1 stopstk app encb negb repeat].
    unfold finish, dec.
    replace (6 * u) with (2 * (3 * u)) by lia.
    cbn [dec2 app].
    rewrite <- app_assoc, dec2_W1s. cbn.
    rewrite <- !app_assoc. reflexivity.
Qed.

Lemma pass_0 : forall X,
  dpass Q4 [Words.W10] (false :: X) = PNil (true :: true :: X).
Proof. reflexivity. Qed.

Lemma rep10_S : forall k, rep10 (S k) = rep10 k ++ [true; false].
Proof. intro k. unfold rep10. apply concat_repeat_snoc. Qed.

Lemma tickN_add : forall f a b x,
  tickN f (a + b) x = match tickN f a x with Some y => tickN f b y | None => None end.
Proof.
  intros f a. induction a as [| a IH]; intros b x; [reflexivity |].
  cbn [tickN Nat.add]. destruct (tickF f x); [apply IH | reflexivity].
Qed.

Theorem counter_inc_tick2 : forall f k t rest R,
  tickN f 2 (rep10 k ++ [true; true; false; true] ++ encb false (repeat true t ++ false :: rest) ++ R) =
  Some (rep10 (S k) ++ [true; true; false; true] ++ encb false (repeat false t ++ true :: rest) ++ R).
Proof.
  intros f k t rest R. cbn [tickN].
  rewrite (tickF_shift_nil f k _ _ (counter_inc_pass t rest R)).
  replace (rep10 k ++ [true; false; false; false; true] ++ encb false (repeat false t ++ true :: rest) ++ R)
    with (rep10 (S k) ++ false :: ([false; true] ++ encb false (repeat false t ++ true :: rest) ++ R))
    by (rewrite rep10_S, <- app_assoc; reflexivity).
  rewrite (tickF_shift_nil f (S k) _ _ (pass_0 _)). reflexivity.
Qed.

Fixpoint incb (b : list bool) : list bool :=
  match b with
  | [] => []
  | true :: b' => false :: incb b'
  | false :: b' => true :: b'
  end.

Lemma split_first_false : forall b, In false b ->
  exists t rest, b = repeat true t ++ false :: rest.
Proof.
  induction b as [| x b IH]; intros H; [destruct H |].
  destruct x.
  - destruct H as [H | H]; [discriminate |].
    destruct (IH H) as [t [rest ->]]. exists (S t), rest. reflexivity.
  - exists O, b. reflexivity.
Qed.

Lemma incb_split : forall t rest,
  incb (repeat true t ++ false :: rest) = repeat false t ++ true :: rest.
Proof. induction t as [| t IH]; intros rest; [reflexivity | cbn; rewrite IH; reflexivity]. Qed.

Theorem counter_inc : forall f k b R, In false b ->
  tickN f 2 (rep10 k ++ [true; true; false; true] ++ encb false b ++ R) =
  Some (rep10 (S k) ++ [true; true; false; true] ++ encb false (incb b) ++ R).
Proof.
  intros f k b R Hb. destruct (split_first_false b Hb) as [t [rest ->]].
  rewrite incb_split. apply counter_inc_tick2.
Qed.

Theorem counter_run : forall f m k b R,
  (forall i, i < m -> In false (Nat.iter i incb b)) ->
  tickN f (2 * m) (rep10 k ++ [true; true; false; true] ++ encb false b ++ R) =
  Some (rep10 (k + m) ++ [true; true; false; true] ++ encb false (Nat.iter m incb b) ++ R).
Proof.
  intros f m. induction m as [| m IH]; intros k b R H.
  - rewrite Nat.add_0_r. reflexivity.
  - replace (2 * S m) with (2 + 2 * m) by lia.
    rewrite tickN_add, (counter_inc f k b R (H O ltac:(lia))).
    rewrite (IH (S k) (incb b) R).
    + rewrite <- Nat.iter_succ_r. replace (S k + m) with (k + S m) by lia. reflexivity.
    + intros i Hi. rewrite <- Nat.iter_succ_r. apply H. lia.
Qed.

Lemma encb_even2_nil : forall u x, encb false (repeat x (2 * u)) = repeat x (3 * u).
Proof. intros u x. rewrite <- (app_nil_r (repeat x (2 * u))), encb_even2. apply app_nil_r. Qed.

Lemma rep10_SS : forall j, rep10 (S (S j)) = [true; false; true; false] ++ rep10 j.
Proof. reflexivity. Qed.

Lemma scan_Q0_1010 :
  scanr Q0 [true; false; true; false] = Fin Q4 [Words.W10; Words.W1; Words.W10; Words.W1; Words.W1; Words.W1].
Proof. reflexivity. Qed.

Lemma rep01_false : forall j Y, rep01 j ++ false :: Y = false :: rep10 j ++ Y.
Proof.
  unfold rep01, rep10. induction j as [| j IH]; intros Y; [reflexivity |].
  cbn [repeat concat app]. rewrite IH. reflexivity.
Qed.

Ltac ovf_dec :=
  unfold finish, dec;
  repeat match goal with |- context [repeat ?w (6 * ?x)] => replace (6 * x) with (2 * (3 * x)) by lia end;
  rewrite <- !app_assoc; cbn [app dec2];
  repeat (first [rewrite dec2_W1s | rewrite dec2_blocks]; cbn [app dec2 fst snd]);
  cbn; rewrite <- !app_assoc; cbn.

Theorem counter_overflow_pass : forall h j t rest T,
  dpass Q4 [Words.W10]
    ([true; true; false; true] ++ encb false (repeat true (2 * h)) ++ rep10 (S j) ++
     [true; true; false; true] ++ encb false (repeat true t ++ false :: rest) ++ T) =
  PNil ([true; false; false; false; true] ++ encb false (repeat false (2 * h + 1) ++ [true]) ++
        rep10 j ++ [false; false; true] ++ encb false (repeat false t ++ true :: rest) ++ T).
Proof.
  intros h j t rest T.
  rewrite encb_even2_nil, repeat_app, <- app_assoc, encb_even2. cbn [encb negb app repeat].
  destruct (Nat.Even_or_Odd t) as [[u ->] | [u ->]].
  - rewrite !encb_even2. cbn [encb negb app].
    destruct j as [| j].
    + unfold dpass. cbn [rep10 repeat concat app]. rewrite <- !app_assoc. cbn [app].
      cbn [scanr step1]. rewrite scanr_app, scanr_ones3.
      cbn [scanr step1]. rewrite scanr_app, scanr_ones3.
      cbn [scanr step1 stopstk app].
      ovf_dec. reflexivity.
    + unfold dpass. rewrite rep10_SS. rewrite <- !app_assoc. cbn [app].
      cbn [scanr step1]. rewrite scanr_app, scanr_ones3.
      cbn [scanr step1]. rewrite scanr_app, scanr_rep10.
      cbn [scanr step1]. rewrite scanr_app, scanr_ones3.
      cbn [scanr step1 stopstk app].
      ovf_dec. rewrite rep01_false. reflexivity.
  - rewrite !repeat_app, <- !app_assoc, !encb_even2. cbn [encb negb app repeat].
    destruct j as [| j].
    + unfold dpass. cbn [rep10 repeat concat app]. rewrite <- !app_assoc. cbn [app].
      cbn [scanr step1]. rewrite scanr_app, scanr_ones3.
      cbn [scanr step1]. rewrite scanr_app, scanr_ones3.
      cbn [scanr step1 stopstk app].
      ovf_dec. reflexivity.
    + unfold dpass. rewrite rep10_SS. rewrite <- !app_assoc. cbn [app].
      cbn [scanr step1]. rewrite scanr_app, scanr_ones3.
      cbn [scanr step1]. rewrite scanr_app, scanr_rep10.
      cbn [scanr step1]. rewrite scanr_app, scanr_ones3.
      cbn [scanr step1 stopstk app].
      ovf_dec. rewrite rep01_false. reflexivity.
Qed.

Theorem counter_overflow_tick2 : forall f k h j b T, In false b ->
  tickN f 2 (rep10 k ++ [true; true; false; true] ++ encb false (repeat true (2 * h)) ++
             rep10 (S j) ++ [true; true; false; true] ++ encb false b ++ T) =
  Some (rep10 (S k) ++ [true; true; false; true] ++ encb false (repeat false (2 * h + 1) ++ [true]) ++
        rep10 j ++ [false; false; true] ++ encb false (incb b) ++ T).
Proof.
  intros f k h j b T Hb. destruct (split_first_false b Hb) as [t [rest ->]].
  rewrite incb_split. cbn [tickN].
  rewrite (tickF_shift_nil f k _ _ (counter_overflow_pass h j t rest T)).
  match goal with |- context [tickF f (rep10 k ++ [true; false; false; false; true] ++ ?Y)] =>
    replace (rep10 k ++ [true; false; false; false; true] ++ Y)
      with (rep10 (S k) ++ false :: ([false; true] ++ Y))
      by (rewrite rep10_S, <- app_assoc; reflexivity)
  end.
  rewrite (tickF_shift_nil f (S k) _ _ (pass_0 _)). reflexivity.
Qed.

Theorem overflow2_pass : forall h J X,
  dpass Q4 [Words.W10]
    ([true; true; false; true] ++ encb false (repeat true (2 * h)) ++ rep10 (S (S J)) ++ false :: X) =
  PNil ([true; false; false; false; true] ++ encb false (repeat false (2 * h + 1) ++ [true]) ++
        rep10 J ++ true :: true :: X).
Proof.
  intros h J X.
  rewrite encb_even2_nil, repeat_app, <- app_assoc, encb_even2. cbn [encb negb app repeat].
  unfold dpass. rewrite rep10_SS. rewrite <- !app_assoc. cbn [app].
  cbn [scanr step1]. rewrite scanr_app, scanr_ones3.
  cbn [scanr step1]. rewrite scanr_app, scanr_rep10.
  cbn [scanr step1 stopstk app].
  ovf_dec. rewrite (app_comm_cons (rep01 J) _ true), true_rep01, <- app_assoc. reflexivity.
Qed.

Theorem overflow2_tick2 : forall f k h J Y,
  tickN f 2 (rep10 k ++ [true; true; false; true] ++ encb false (repeat true (2 * h)) ++
             rep10 (S (S J)) ++ [false; false; true] ++ Y) =
  Some (rep10 (S k) ++ [true; true; false; true] ++ encb false (repeat false (2 * h + 1) ++ [true]) ++
        rep10 J ++ [true; true; false; true] ++ Y).
Proof.
  intros f k h J Y. cbn [tickN].
  change ([false; false; true] ++ Y) with (false :: ([false; true] ++ Y)).
  rewrite (tickF_shift_nil f k _ _ (overflow2_pass h J ([false; true] ++ Y))).
  match goal with |- context [tickF f (rep10 k ++ [true; false; false; false; true] ++ ?Z)] =>
    replace (rep10 k ++ [true; false; false; false; true] ++ Z)
      with (rep10 (S k) ++ false :: ([false; true] ++ Z))
      by (rewrite rep10_S, <- app_assoc; reflexivity)
  end.
  rewrite (tickF_shift_nil f (S k) _ _ (pass_0 _)). reflexivity.
Qed.

Fixpoint bval (b : list bool) : nat :=
  match b with [] => O | x :: b' => (if x then 1 else 0) + 2 * bval b' end.

Lemma incb_length : forall b, length (incb b) = length b.
Proof. induction b as [| [] b IH]; cbn; congruence. Qed.

Lemma incb_val : forall b, In false b -> bval (incb b) = S (bval b).
Proof.
  induction b as [| [] b IH]; intros H; [destruct H | |].
  - destruct H as [H | H]; [discriminate |]. cbn [incb bval]. rewrite (IH H). lia.
  - cbn. lia.
Qed.

Lemma bval_lt : forall b, bval b < 2 ^ length b.
Proof. induction b as [| [] b IH]; cbn [bval length]; rewrite ?Nat.pow_succ_r'; cbn; lia. Qed.

Lemma bval_full_in_false : forall b, S (bval b) < 2 ^ length b -> In false b.
Proof.
  induction b as [| x b IH]; intros H; [cbn in H; lia |].
  destruct x; [right | left; reflexivity].
  apply IH. cbn [bval length] in H. rewrite Nat.pow_succ_r' in H. lia.
Qed.

Lemma bval_all_ones : forall b, S (bval b) = 2 ^ length b -> b = repeat true (length b).
Proof.
  induction b as [| x b IH]; intros H; [reflexivity |].
  cbn [bval length] in H. rewrite Nat.pow_succ_r' in H.
  pose proof (bval_lt b).
  destruct x; cbn [repeat length]; [rewrite <- IH by lia; reflexivity | lia].
Qed.

Lemma iter_incb : forall m b, bval b + m < 2 ^ length b ->
  bval (Nat.iter m incb b) = bval b + m /\ length (Nat.iter m incb b) = length b /\
  (forall i, i < m -> In false (Nat.iter i incb b)).
Proof.
  induction m as [| m IH]; intros b H.
  - split; [cbn; lia | split; [reflexivity | intros i Hi; lia]].
  - destruct (IH b ltac:(lia)) as [Hv [Hl Hin]].
    assert (Hm : In false (Nat.iter m incb b)) by (apply bval_full_in_false; rewrite Hv, Hl; lia).
    rewrite Nat.iter_succ, incb_val, incb_length by exact Hm.
    repeat split; [lia | exact Hl |].
    intros i Hi. destruct (Nat.eq_dec i m) as [-> | Hne]; [exact Hm | apply Hin; lia].
Qed.

Lemma fill_low : forall h,
  let L := repeat false (2 * h + 1) ++ [true] in
  let m := 2 ^ (2 * h + 1) - 1 in
  Nat.iter m incb L = repeat true (2 * h + 2) /\ (forall i, i < m -> In false (Nat.iter i incb L)).
Proof.
  intros h L m.
  assert (HvL : bval L = 2 ^ (2 * h + 1)).
  { unfold L. generalize (2 * h + 1) as q. induction q as [| q IH]; [reflexivity |].
    cbn [repeat app bval]. rewrite IH, Nat.pow_succ_r'. lia. }
  assert (HlL : length L = 2 * h + 2) by (unfold L; rewrite length_app, repeat_length; cbn; lia).
  assert (Hp : 2 ^ (2 * h + 2) = 2 * 2 ^ (2 * h + 1)) by (rewrite <- Nat.pow_succ_r'; f_equal; lia).
  assert (Hpos : 2 ^ (2 * h + 1) >= 1) by (apply Nat.le_succ_l, Nat.neq_0_lt_0, Nat.pow_nonzero; lia).
  destruct (iter_incb m L) as [Hv [Hl Hin]]; [unfold m; rewrite HvL, HlL, Hp; lia |].
  split; [| exact Hin].
  rewrite (bval_all_ones _); rewrite Hl, HlL; [reflexivity |].
  rewrite Hv, HvL, Hp. unfold m. lia.
Qed.

(* A double cycle increments the upper counter, with two low-counter overflows.
   The level entry puts the tape into this form. *)
Definition Ptape (k n j : nat) (b R : list bool) : list bool :=
  rep10 k ++ [true; true; false; true] ++ encb false (repeat true n) ++ rep10 j ++
  [true; true; false; true] ++ encb false b ++ R.

Theorem double_cycle : forall f k h J b R, In false b ->
  tickN f (2 ^ (2 * h + 2) + 2 ^ (2 * h + 4)) (Ptape k (2 * h) (J + 3) b R) =
  Some (Ptape (k + 2 ^ (2 * h + 1) + 2 ^ (2 * h + 3)) (2 * h + 4) J (incb b) R).
Proof.
  intros f k h J b R Hb.
  set (N := 2 ^ (2 * h + 1)).
  assert (HN : N >= 1) by (apply Nat.le_succ_l, Nat.neq_0_lt_0, Nat.pow_nonzero; lia).
  assert (H2 : 2 ^ (2 * h + 2) = 2 * N) by (unfold N; rewrite <- Nat.pow_succ_r'; f_equal; lia).
  assert (H3 : 2 ^ (2 * h + 3) = 4 * N)
    by (unfold N; replace (2 * h + 3) with (S (S (2 * h + 1))) by lia; rewrite !Nat.pow_succ_r'; lia).
  assert (H4 : 2 ^ (2 * h + 4) = 8 * N)
    by (unfold N; replace (2 * h + 4) with (S (S (S (2 * h + 1)))) by lia; rewrite !Nat.pow_succ_r'; lia).
  destruct (fill_low h) as [Hf1 Hi1]. fold N in Hf1, Hi1.
  destruct (fill_low (S h)) as [Hf2 Hi2].
  replace (2 * S h + 1) with (2 * h + 3) in Hf2, Hi2 by lia.
  replace (2 * S h + 2) with (2 * h + 4) in Hf2 by lia.
  rewrite H3 in Hf2, Hi2.
  replace (2 ^ (2 * h + 2) + 2 ^ (2 * h + 4))
    with (2 + (2 * (N - 1) + (2 + 2 * (4 * N - 1)))) by lia.
  unfold Ptape.
  (* overflow #1 *)
  rewrite tickN_add. replace (J + 3) with (S (J + 2)) by lia.
  rewrite (counter_overflow_tick2 f k h (J + 2) b R Hb).
  (* fill the low counter *)
  rewrite tickN_add.
  rewrite (counter_run f (N - 1) (S k) (repeat false (2 * h + 1) ++ [true])
             (rep10 (J + 2) ++ [false; false; true] ++ encb false (incb b) ++ R) Hi1).
  rewrite Hf1.
  (* overflow #2 against the 001 gadget *)
  rewrite tickN_add. replace (J + 2) with (S (S J)) by lia.
  replace (2 * h + 2) with (2 * S h) by lia.
  rewrite (overflow2_tick2 f (S k + (N - 1)) (S h) J (encb false (incb b) ++ R)).
  replace (2 * S h + 1) with (2 * h + 3) by lia.
  rewrite (counter_run f (4 * N - 1) (S (S k + (N - 1))) (repeat false (2 * h + 3) ++ [true])
             (rep10 J ++ [true; true; false; true] ++ encb false (incb b) ++ R) Hi2).
  rewrite Hf2. rewrite H3.
  replace (S (S k + (N - 1)) + (4 * N - 1)) with (k + N + 4 * N) by lia.
  reflexivity.
Qed.

Ltac ent_dec :=
  unfold finish, dec;
  try rewrite <- !app_assoc; cbn [app dec2];
  repeat (first [rewrite dec2_W1s | rewrite dec2_blocks]; cbn [app dec2 fst snd]);
  cbn; try rewrite <- !app_assoc; cbn.

Definition Slev (M a : nat) (w : list bool) : list bool :=
  [false; false; true] ++ rep10 M ++ [true; true; true] ++ repeat false a ++ w.

Lemma entry_pass1 : forall J Z,
  dpass Q4 [Words.W10] ([true; true; false; true] ++ rep10 (S (S J)) ++ [true; true; true] ++ false :: Z) =
  PNil ([true; false; false; false; true; false; false; true] ++ rep10 (S J) ++ [false; false; true] ++ Z).
Proof.
  intros J Z. unfold dpass. rewrite rep10_SS. rewrite <- !app_assoc. cbn [app].
  cbn [scanr step1]. rewrite scanr_app, scanr_rep10.
  cbn [scanr step1 stopstk app].
  ovf_dec. rewrite rep01_false. reflexivity.
Qed.

Lemma entry_pass5 : forall J Z,
  dpass Q4 [Words.W10]
    ([true; false; true; false; true; true; false; true; true; true; true] ++ rep10 (S (S J)) ++
     [false; false; true] ++ Z) =
  PNil (rep10 3 ++ [false; false; true; false; false; false; false; false; true] ++ rep10 J ++
        [true; true; false; true] ++ Z).
Proof.
  intros J Z. unfold dpass. rewrite rep10_SS. rewrite <- !app_assoc. cbn [app].
  cbn [scanr step1]. rewrite scanr_app, scanr_rep10.
  cbn [scanr step1 stopstk app].
  ent_dec. rewrite (app_comm_cons (rep01 J) _ true), true_rep01, <- app_assoc. reflexivity.
Qed.

Lemma tick_after_pass f n x y (P : dpass Q4 [Words.W10] x = PNil y) :
  tickN f (S n) x = tickN f n y.
Proof. cbn [tickN]. unfold tickF at 1. rewrite P. reflexivity. Qed.

Lemma bval_repeat_false : forall n, bval (repeat false n) = O.
Proof. induction n as [| n IH]; cbn; [reflexivity | rewrite IH; reflexivity]. Qed.

Theorem level_entry : forall f J u w,
  tickN f 21 (Slev (S (S (S J))) (3 * u + 1) w) = Some (Ptape 10 4 J (repeat false (2 * u)) w).
Proof.
  intros f J u w.
  (* Of the first seven ticks, only the second and sixth scan the
     unknown repetition. The remaining head changes compute directly. *)
  replace (3 * u + 1) with (S (3 * u)) by lia.
  set (t := repeat false (3 * u) ++ w).
  etransitivity; [exact (tick_after_pass f 19 _ _ (entry_pass1 (S J) t))|].
  etransitivity; [exact (tick_after_pass f 15 _ _ (entry_pass5 J t))|].
  destruct (fill_low 1) as [Hf Hi]. cbn [Nat.mul Nat.add Nat.pow Nat.sub] in Hf, Hi.
  etransitivity; [exact (counter_run f 7 3 (repeat false 3 ++ [true])
                              (rep10 J ++ [true; true; false; true] ++ t) Hi)|].
  unfold t, Ptape.
  rewrite Hf. rewrite encb_even2_nil. reflexivity.
Qed.

Fixpoint kcyc (h T k : nat) : nat :=
  match T with
  | O => k
  | S T' => kcyc (h + 2) T' (k + 2 ^ (2 * h + 1) + 2 ^ (2 * h + 3))
  end.

Theorem double_cycles_exact : forall f T k h J b R, bval b + T < 2 ^ length b ->
  exists cnt,
    tickN f cnt (Ptape k (2 * h) (J + 3 * T) b R) =
    Some (Ptape (kcyc h T k) (2 * h + 4 * T) J (Nat.iter T incb b) R).
Proof.
  intros f T. induction T as [| T IH]; intros k h J b R H.
  - exists O. rewrite Nat.add_0_r, Nat.add_0_r. reflexivity.
  - assert (Hb : In false b) by (apply bval_full_in_false; lia).
    replace (J + 3 * S T) with ((J + 3 * T) + 3) by lia.
    destruct (IH (k + 2 ^ (2 * h + 1) + 2 ^ (2 * h + 3)) (h + 2) J (incb b) R) as [c2 Hc].
    { rewrite incb_val, incb_length by exact Hb. lia. }
    exists (2 ^ (2 * h + 2) + 2 ^ (2 * h + 4) + c2).
    rewrite tickN_add, (double_cycle f k h (J + 3 * T) b R Hb).
    replace (2 * h + 4) with (2 * (h + 2)) by lia.
    rewrite Hc. rewrite <- Nat.iter_succ_r.
    replace (2 * (h + 2) + 4 * T) with (2 * h + 4 * S T) by lia. reflexivity.
Qed.

Lemma kcyc_closed : forall T h k,
  3 * kcyc h T k + 2 ^ (2 * h + 1) = 3 * k + 2 ^ (2 * h + 1) * 16 ^ T.
Proof.
  induction T as [| T IH]; intros h k; [cbn; lia |].
  cbn [kcyc]. specialize (IH (h + 2) (k + 2 ^ (2 * h + 1) + 2 ^ (2 * h + 3))).
  set (P := 2 ^ (2 * h + 1)) in *.
  assert (E3 : 2 ^ (2 * h + 3) = 4 * P)
    by (unfold P; replace (2 * h + 3) with (S (S (2 * h + 1))) by lia; rewrite !Nat.pow_succ_r'; lia).
  assert (E5 : 2 ^ (2 * (h + 2) + 1) = 16 * P)
    by (unfold P; replace (2 * (h + 2) + 1) with (S (S (S (S (2 * h + 1))))) by lia;
        rewrite !Nat.pow_succ_r'; lia).
  rewrite E3, E5 in IH. rewrite E3. rewrite Nat.pow_succ_r'.
  set (Q := 16 ^ T) in *.
  replace (16 * P * Q) with (16 * (P * Q)) in IH by lia.
  replace (P * (16 * Q)) with (16 * (P * Q)) by lia.
  lia.
Qed.

Theorem level_bulk_exact : forall f je T u w, T < 2 ^ (2 * u) ->
  exists cnt b',
    tickN f cnt (Slev (je + 3 * T + 3) (3 * u + 1) w) =
      Some (Ptape (kcyc 2 T 10) (4 + 4 * T) je b' w) /\
    bval b' = T /\ length b' = 2 * u /\ 3 * kcyc 2 T 10 + 32 = 30 + 32 * 16 ^ T.
Proof.
  intros f je T u w HT.
  destruct (double_cycles_exact f T 10 2 je (repeat false (2 * u)) w) as [c Hc].
  { rewrite bval_repeat_false, repeat_length. lia. }
  destruct (iter_incb T (repeat false (2 * u))) as [Hv [Hl _]].
  { rewrite bval_repeat_false, repeat_length. lia. }
  exists (21 + c), (Nat.iter T incb (repeat false (2 * u))).
  split; [| split; [rewrite Hv, bval_repeat_false; lia |
                    split; [rewrite Hl, repeat_length; reflexivity | exact (kcyc_closed T 2 10)]]].
  replace (je + 3 * T + 3) with (S (S (S (je + 3 * T)))) by lia.
  rewrite tickN_add, level_entry. exact Hc.
Qed.

Lemma S12_7_Slev : S12_7 = Slev 12 7 [true].
Proof. reflexivity. Qed.

Definition c1101 : list bool := [true; true; false; true].

Theorem counter_fill : forall f k b R,
  tickN f (2 * (2 ^ length b - 1 - bval b)) (rep10 k ++ c1101 ++ encb false b ++ R) =
  Some (rep10 (k + (2 ^ length b - 1 - bval b)) ++ c1101 ++ encb false (repeat true (length b)) ++ R).
Proof.
  intros f k b R. pose proof (bval_lt b) as Hlt.
  remember (2 ^ length b - 1 - bval b) as m eqn:Em.
  assert (Hm : bval b + m < 2 ^ length b) by lia.
  destruct (iter_incb m b Hm) as [Hv [Hl Hin]].
  unfold c1101. rewrite (counter_run f m k b R Hin).
  assert (Nat.iter m incb b = repeat true (length b)) as ->.
  { rewrite <- Hl. apply bval_all_ones. rewrite Hv, Hl. lia. }
  reflexivity.
Qed.

Fixpoint parse (odd : bool) (cs : list bool) : list bool * list bool :=
  match cs with
  | [] => ([], [])
  | x :: cs1 =>
    if odd then let (b, rs) := parse false cs1 in (x :: b, rs)
    else match cs1 with
         | [] => ([], cs)
         | y :: cs2 => if Bool.eqb x y then let (b, rs) := parse true cs2 in (x :: b, rs) else ([], cs)
         end
  end.

Lemma parse_spec : forall n cs, length cs <= n -> forall odd b rs,
  parse odd cs = (b, rs) -> cs = encb odd b ++ rs.
Proof.
  induction n as [| n IH]; intros cs Hn odd b rs H.
  - destruct cs; [| cbn in Hn; lia]. cbn in H. injection H as <- <-. reflexivity.
  - destruct cs as [| x cs1]; [cbn in H; injection H as <- <-; reflexivity |].
    cbn [length] in Hn. destruct odd.
    + cbn [parse] in H. destruct (parse false cs1) as [b1 rs1] eqn:E. injection H as <- <-.
      cbn [encb negb app]. f_equal. apply (IH cs1); [lia | exact E].
    + cbn [parse] in H. destruct cs1 as [| y cs2]; [injection H as <- <-; reflexivity |].
      destruct (Bool.eqb x y) eqn:Exy; [| injection H as <- <-; reflexivity].
      apply Bool.eqb_prop in Exy. subst y.
      destruct (parse true cs2) as [b1 rs1] eqn:E. injection H as <- <-.
      cbn [encb negb app]. do 2 f_equal.
      apply (IH cs2); [cbn [length] in Hn; lia | exact E].
Qed.

(* (pre,x,post) denotes pre ++ x^(3t) ++ post for every hidden width t. *)

Definition haltS (pre post : list bool) : bool :=
  match scanr Q4 pre with
  | Fin Q0 _ => match scanr Q0 post with Fin s _ => negb (safe_end s) | Stop _ _ => false end
  | _ => false
  end.

Theorem haltS_sound : forall pre post, haltS pre post = true ->
  forall t, dpass Q4 [Words.W10] (pre ++ repeat true (3 * t) ++ post) = PHalt.
Proof.
  intros pre post H t. unfold haltS in H.
  destruct (scanr Q4 pre) as [s p0 |] eqn:E0; [| discriminate].
  destruct s; try discriminate.
  unfold dpass. rewrite scanr_app, E0. cbv beta iota.
  rewrite scanr_app, scanr_ones3. cbv beta iota.
  destruct (scanr Q0 post) as [s p2 | p2 rest] eqn:E2; [| discriminate].
  destruct (safe_end s); [discriminate | reflexivity].
Qed.

Lemma dpass_stop_app : forall pre p rest d Y,
  scanr Q4 pre = Stop p rest -> dpass Q4 [Words.W10] pre = PNil d ->
  dpass Q4 [Words.W10] (pre ++ Y) = PNil (d ++ Y).
Proof.
  intros pre p rest d Y Hs Hd. unfold dpass in *. rewrite scanr_app, Hs. rewrite Hs in Hd.
  unfold finish in *. destruct (dec (p ++ [Words.W10])) as [o []]; [discriminate |].
  injection Hd as <-. rewrite <- app_assoc. reflexivity.
Qed.

Fixpoint par (o : bool) (a : list bool) : bool :=
  match a with [] => o | _ :: a' => par (negb o) a' end.

Lemma par_len : forall a a' o, length a = length a' -> par o a = par o a'.
Proof.
  induction a as [| x a IH]; intros [| y a'] o H; try discriminate; [reflexivity |].
  cbn [par]. apply IH. cbn in H. lia.
Qed.

Lemma encb_app : forall a o l, encb o (a ++ l) = encb o a ++ encb (par o a) l.
Proof.
  induction a as [| x a IH]; intros o l; [reflexivity |].
  cbn [app encb par]. rewrite IH, app_assoc. reflexivity.
Qed.

Lemma encb_rep2 : forall t o x l, encb o (repeat x (2 * t) ++ l) = repeat x (3 * t) ++ encb o l.
Proof.
  induction t as [| t IH]; intros o x l; [reflexivity |].
  replace (2 * S t) with (S (S (2 * t))) by lia.
  replace (3 * S t) with (S (S (S (3 * t)))) by lia.
  destruct o; cbn [repeat app encb negb]; rewrite IH; reflexivity.
Qed.

Definition sst : Type := (list bool * bool * list bool)%type.

Definition conc (t : nat) (st : sst) : list bool :=
  let '(pre, x, post) := st in pre ++ repeat x (3 * t) ++ post.

Definition all1 (b : list bool) : bool := forallb (fun y => y) b.

Definition normS (pre : list bool) (x : bool) (post : list bool) : option sst :=
  match pre with
  | [true; true; false; true] => None
  | _ => match rev pre with
         | y :: r' => if Bool.eqb y x then Some (rev r', x, x :: post) else None
         | [] => None
         end
  end.

Lemma normS_eq : forall pre x post st', normS pre x post = Some st' ->
  forall t, conc t (pre, x, post) = conc t st'.
Proof.
  intros pre x post st' H t. unfold normS in H.
  assert (H' : match rev pre with
               | y :: r' => if Bool.eqb y x then Some (rev r', x, x :: post) else None
               | [] => None end = Some st').
  { destruct pre as [| [] [| [] [| [] [| [] [| ? ?]]]]]; try exact H; discriminate. }
  clear H. destruct (rev pre) as [| y r'] eqn:Er; [discriminate |].
  destruct (Bool.eqb y x) eqn:Ey; [| discriminate]. apply Bool.eqb_prop in Ey. subst y.
  injection H' as <-.
  assert (Hp : pre = rev r' ++ [x]).
  { rewrite <- (rev_involutive pre), Er. reflexivity. }
  unfold conc. rewrite Hp, <- app_assoc. cbn [app].
  change (x :: repeat x (3 * t) ++ post) with ((x :: repeat x (3 * t)) ++ post).
  rewrite <- (repeat_snoc1 x (3 * t)), <- app_assoc. reflexivity.
Qed.

Definition rootstk : list Words.Word :=
  [Words.W10; Words.W1; Words.W10; Words.W1; Words.W1; Words.W1].

Lemma finish_root_nil : forall p j tail e,
  finish (p ++ [Words.W10]) tail = PNil e ->
  finish ((p ++ blocks j) ++ rootstk) tail = PNil ([false; false; true] ++ rep10 j ++ e).
Proof.
  intros p j tail e. unfold finish, dec, rootstk. rewrite <- app_assoc.
  rewrite !(dec2_app p), dec2_blocks. destruct (dec2 false p) as [q pd].
  destruct pd; cbn [dec2 fst snd app]; intro H; [discriminate |].
  injection H as <-.
  rewrite <- !app_assoc. cbn [app].
  rewrite (app_comm_cons (rep01 j) (q ++ tail) true), true_rep01, <- app_assoc. reflexivity.
Qed.

Theorem dpass_root_prefix : forall j d e,
  dpass Q4 [Words.W10] d = PNil e ->
  dpass Q0 [] (rep10 (S (S j)) ++ d) = PNil ([false; false; true] ++ rep10 j ++ e).
Proof.
  intros j d e. unfold dpass.
  rewrite rep10_SS, <- app_assoc, scanr_app, scan_Q0_1010, scanr_rep10_app.
  fold rootstk.
  destruct (scanr Q4 d) as [s' p | p rest]; rewrite !app_nil_r.
  - destruct (safe_end s'); [apply finish_root_nil | discriminate].
  - apply finish_root_nil.
Qed.

Theorem level_end_tick : forall fuel j X d e,
  dpass Q4 [Words.W10] X = PRoot (true :: false :: d) ->
  dpass Q4 [Words.W10] d = PNil e ->
  tickF (S fuel) (rep10 (S j) ++ X) = Some ([false; false; true] ++ rep10 j ++ e).
Proof.
  intros fuel j X d e HX Hd. unfold tickF.
  rewrite (dpass_shift_root (S j) X d HX). cbn [rootloop].
  change (true :: false :: rep10 (S j) ++ d) with (rep10 (S (S j)) ++ d).
  rewrite (dpass_root_prefix j d e Hd). reflexivity.
Qed.

Corollary level_end_Slev : forall fuel j X d i a w,
  dpass Q4 [Words.W10] X = PRoot (true :: false :: d) ->
  dpass Q4 [Words.W10] d = PNil (rep10 i ++ [true; true; true] ++ repeat false a ++ w) ->
  tickF (S fuel) (rep10 (S j) ++ X) = Some (Slev (j + i) a w).
Proof.
  intros fuel j X d i a w HX Hd. rewrite (level_end_tick fuel j X d _ HX Hd).
  unfold Slev, rep10. rewrite repeat_app, concat_app, <- !app_assoc. reflexivity.
Qed.

Fixpoint bvalN (b : list bool) : N :=
  match b with [] => 0%N | x :: b' => ((if x then 1 else 0) + 2 * bvalN b')%N end.

Lemma bvalN_spec : forall b, N.to_nat (bvalN b) = bval b.
Proof.
  induction b as [| x b IH]; [reflexivity |].
  cbn [bvalN bval]. rewrite N2Nat.inj_add, N2Nat.inj_mul, IH. destruct x; reflexivity.
Qed.

(* An end-phase step adds A*4^t+B to the length of the external (10) prefix.
   An open step must be valid with an arbitrary unexamined suffix. *)

Lemma bval_app : forall a b, bval (a ++ b) = bval a + 2 ^ length a * bval b.
Proof.
  induction a as [| x a IH]; intro b.
  - cbn [app bval length]. rewrite Nat.pow_0_r. lia.
  - cbn [app bval length]. rewrite IH, Nat.pow_succ_r'. destruct x; cbv iota; ring.
Qed.

Lemma bval_ones : forall n, S (bval (repeat true n)) = 2 ^ n.
Proof.
  induction n as [| n IH]; [reflexivity |].
  cbn [repeat bval]. rewrite Nat.pow_succ_r'. lia.
Qed.

Lemma bval_neg : forall b, bval (map negb b) + bval b + 1 = 2 ^ length b.
Proof.
  induction b as [| x b IH]; [reflexivity |].
  cbn [map bval length]. rewrite Nat.pow_succ_r'. destruct x; cbn [negb]; cbv iota; lia.
Qed.

Lemma bval_inj : forall a b, length a = length b -> bval a = bval b -> a = b.
Proof.
  induction a as [| x a IH]; intros [| y b] Hl Hv; try discriminate; [reflexivity |].
  cbn [bval] in Hv. cbn [length] in Hl.
  assert (Hxy : x = y) by (destruct x, y; cbv iota in Hv; try reflexivity; lia).
  subst y. f_equal. apply IH; [lia |]. destruct x; cbv iota in Hv; lia.
Qed.

Lemma bvalZ : forall b, Z.of_nat (bval b) = Z.of_N (bvalN b).
Proof. intro b. rewrite <- bvalN_spec, N_nat_Z. reflexivity. Qed.

Definition pw4 (t : nat) : Z := (4 ^ Z.of_nat t)%Z.

Lemma pw4_pos : forall t, (1 <= pw4 t)%Z.
Proof.
  intro t. unfold pw4.
  assert (0 < 4 ^ Z.of_nat t)%Z by (apply Z.pow_pos_nonneg; lia). lia.
Qed.

Lemma pw2_2t : forall t, (2 ^ Z.of_nat (2 * t))%Z = pw4 t.
Proof.
  intro t. unfold pw4. rewrite Nat2Z.inj_mul. change (Z.of_nat 2) with 2%Z.
  rewrite Z.pow_mul_r by lia. reflexivity.
Qed.

Lemma pow2Z : forall n, Z.of_nat (2 ^ n) = (2 ^ Z.of_nat n)%Z.
Proof. intro n. rewrite Nat2Z.inj_pow. reflexivity. Qed.

Lemma pw4_add : forall a b, pw4 (a + b) = (pw4 a * pw4 b)%Z.
Proof. intros a b. unfold pw4. rewrite Nat2Z.inj_add, Z.pow_add_r by lia. reflexivity. Qed.

Lemma pw4_16 : forall T, pw4 (2 + 2 * T) = (16 * Z.of_nat (16 ^ T))%Z.
Proof.
  intro T. rewrite pw4_add. change (pw4 2) with 16%Z. unfold pw4.
  rewrite Nat2Z.inj_mul, Nat2Z.inj_pow. change (Z.of_nat 2) with 2%Z. change (Z.of_nat 16) with 16%Z.
  rewrite Z.pow_mul_r by lia. reflexivity.
Qed.

Lemma fill_delta_gen : forall blo mid bhi,
  Z.of_nat (2 ^ length (blo ++ mid ++ bhi) - 1 - bval (blo ++ mid ++ bhi)) =
  (2 ^ Z.of_nat (length blo) *
     (2 ^ Z.of_nat (length mid) * (2 ^ Z.of_nat (length bhi) - Z.of_nat (bval bhi)) - Z.of_nat (bval mid))
   - 1 - Z.of_nat (bval blo))%Z.
Proof.
  intros blo mid bhi. pose proof (bval_lt (blo ++ mid ++ bhi)) as Hlt.
  rewrite Nat2Z.inj_sub by lia. rewrite Nat2Z.inj_sub by lia.
  rewrite !length_app, !bval_app, !Nat.pow_add_r.
  repeat first [rewrite Nat2Z.inj_add | rewrite Nat2Z.inj_mul | rewrite pow2Z].
  change (Z.of_nat 1) with 1%Z. ring.
Qed.

Definition fillA (x : bool) (blo bhi : list bool) : Z :=
  (2 ^ Z.of_nat (length blo) * (2 ^ Z.of_nat (length bhi) - Z.of_N (bvalN bhi) - (if x then 1 else 0)))%Z.

Definition fillB (x : bool) (blo : list bool) : Z :=
  ((if x then 2 ^ Z.of_nat (length blo) else 0) - 1 - Z.of_N (bvalN blo))%Z.

Lemma fill_delta : forall x blo bhi t,
  Z.of_nat (2 ^ length (blo ++ repeat x (2 * t) ++ bhi) - 1 - bval (blo ++ repeat x (2 * t) ++ bhi)) =
  (fillA x blo bhi * pw4 t + fillB x blo)%Z.
Proof.
  intros x blo bhi t. rewrite fill_delta_gen, repeat_length, pw2_2t, (bvalZ blo), (bvalZ bhi).
  unfold fillA, fillB. destruct x; cbv iota.
  - pose proof (bval_ones (2 * t)) as Ho.
    assert (Hz : Z.of_nat (bval (repeat true (2 * t))) = (pw4 t - 1)%Z).
    { rewrite <- pw2_2t, <- pow2Z. lia. }
    rewrite Hz. ring.
  - rewrite bval_repeat_false. change (Z.of_nat O) with 0%Z. ring.
Qed.

Definition ReachA (A B : Z) (X Y : nat -> list bool) : Prop :=
  forall t k, exists n k', tickN 3 n (rep10 k ++ X t) = Some (rep10 k' ++ Y t) /\
    Z.of_nat k' = (Z.of_nat k + A * pw4 t + B)%Z.

Lemma reachA_refl : forall X, ReachA 0 0 X X.
Proof. intros X t k. exists O, k. split; [reflexivity | lia]. Qed.

Lemma reachA_trans : forall A1 B1 A2 B2 X Y Z0,
  ReachA A1 B1 X Y -> ReachA A2 B2 Y Z0 -> ReachA (A1 + A2) (B1 + B2) X Z0.
Proof.
  intros A1 B1 A2 B2 X Y Z0 H1 H2 t k.
  destruct (H1 t k) as [n1 [k1 [E1 D1]]]. destruct (H2 t k1) as [n2 [k2 [E2 D2]]].
  exists (n1 + n2), k2. split; [rewrite tickN_add, E1; exact E2 | lia].
Qed.

Lemma strip_reach : forall X : nat -> list bool, ReachA 0 1 (fun t => true :: false :: X t) X.
Proof.
  intros X t k. exists O, (S k). split; [| lia].
  cbn [tickN]. rewrite rep10_S, <- app_assoc. reflexivity.
Qed.

Lemma tick_reach : forall X Y : nat -> list bool,
  (forall t, dpass Q4 [Words.W10] (X t) = PNil (Y t)) -> ReachA 0 0 X Y.
Proof.
  intros X Y H t k. exists (S O), k. split; [| lia].
  cbn [tickN]. rewrite (tickF_shift_nil 3 k _ _ (H t)). reflexivity.
Qed.

Lemma eq_reach : forall X Y : nat -> list bool, (forall t, X t = Y t) -> ReachA 0 0 X Y.
Proof. intros X Y H t k. exists O, k. split; [rewrite H; reflexivity | lia]. Qed.

Definition tickG (pre post : list bool) : option (bool * bool * list bool * list bool) :=
  match scanr Q4 pre with
  | Fin Q0 p0 =>
    match scanr Q0 post with
    | Stop p2 rest =>
      let (q, pd) := dec2 false p2 in
      let (oL, rt) := dec2 pd (p0 ++ [Words.W10]) in
      Some (true, rt, oL, q ++ true :: rest)
    | Fin s p2 =>
      if safe_end s then
        let (q, pd) := dec2 false p2 in
        let (oL, rt) := dec2 pd (p0 ++ [Words.W10]) in
        Some (false, rt, oL, q ++ [true])
      else None
    end
  | _ => None
  end.

Definition pres (rt : bool) (l : list bool) : PassRes :=
  if rt then PRoot (true :: false :: l) else PNil l.

Theorem tickG_sound : forall pre post fr rt oa ob, tickG pre post = Some (fr, rt, oa, ob) ->
  forall t R, (fr = false -> R = []) ->
  dpass Q4 [Words.W10] (pre ++ repeat true (3 * t) ++ post ++ R) =
  pres rt (oa ++ repeat false (3 * t) ++ ob ++ R).
Proof.
  intros pre post fr rt oa ob H t R HR. unfold tickG in H.
  destruct (scanr Q4 pre) as [s p0 |] eqn:E0; [| discriminate].
  destruct s; try discriminate.
  unfold dpass. rewrite scanr_app, E0. cbv beta iota.
  rewrite scanr_app, scanr_ones3. cbv beta iota.
  replace (6 * t) with (2 * (3 * t)) by lia. rewrite scanr_app.
  destruct (scanr Q0 post) as [s p2 | p2 rest] eqn:E2; cbv beta iota.
  - destruct (safe_end s) eqn:Es; [| discriminate].
    destruct (dec2 false p2) as [q pd] eqn:Ep.
    destruct (dec2 pd (p0 ++ [Words.W10])) as [oL rt'] eqn:Ed.
    injection H as Hfr Hrt Hoa Hob. subst fr rt oa ob.
    specialize (HR eq_refl). subst R.
    cbn [scanr]. rewrite Es.
    unfold finish, dec. rewrite <- ?app_assoc. cbn [app].
    rewrite dec2_app, Ep. cbn [fst snd]. rewrite dec2_W1s, Ed. cbn [fst snd].
    rewrite ?app_nil_r.
    destruct rt'; cbv beta iota; cbn [pres]; rewrite <- ?app_assoc; cbn [app]; reflexivity.
  - destruct (dec2 false p2) as [q pd] eqn:Ep.
    destruct (dec2 pd (p0 ++ [Words.W10])) as [oL rt'] eqn:Ed.
    injection H as Hfr Hrt Hoa Hob. subst fr rt oa ob.
    unfold finish, dec. rewrite <- ?app_assoc. cbn [app].
    rewrite dec2_app, Ep. cbn [fst snd]. rewrite dec2_W1s, Ed. cbn [fst snd].
    destruct rt'; cbv beta iota; cbn [pres]; rewrite <- ?app_assoc; cbn [app]; reflexivity.
Qed.

Lemma fillZ_sound : forall blo bhi rs x t k, exists n,
  tickN 3 n (rep10 k ++ c1101 ++ encb false blo ++ repeat x (3 * t) ++ encb (par false blo) bhi ++ rs) =
  Some (rep10 (k + (2 ^ length (blo ++ repeat x (2 * t) ++ bhi) - 1 - bval (blo ++ repeat x (2 * t) ++ bhi))) ++
        c1101 ++ encb false (repeat true (length blo)) ++ repeat true (3 * t) ++
        encb (par false blo) (repeat true (length bhi)) ++ rs).
Proof.
  intros blo bhi rs x t k.
  exists (2 * (2 ^ length (blo ++ repeat x (2 * t) ++ bhi) - 1 - bval (blo ++ repeat x (2 * t) ++ bhi))).
  pose proof (counter_fill 3 k (blo ++ repeat x (2 * t) ++ bhi) rs) as H.
  assert (E1 : encb false (blo ++ repeat x (2 * t) ++ bhi) =
               encb false blo ++ repeat x (3 * t) ++ encb (par false blo) bhi)
    by (rewrite encb_app, encb_rep2; reflexivity).
  assert (E2 : repeat true (length (blo ++ repeat x (2 * t) ++ bhi)) =
               repeat true (length blo) ++ repeat true (2 * t) ++ repeat true (length bhi))
    by (rewrite !length_app, repeat_length, !repeat_app; reflexivity).
  rewrite E1, E2 in H. rewrite encb_app, encb_rep2 in H.
  rewrite (par_len (repeat true (length blo)) blo false (repeat_length _ _)) in H.
  rewrite <- !app_assoc in H. exact H.
Qed.

(* Read one counter across the unknown repeated middle. Its left bit
   string must be consumed entirely; its right end can have a suffix. *)
Definition across (pre post : list bool) :=
  match pre with
  | true :: true :: false :: true :: cs =>
    match parse false cs with
    | (lo,[]) => let '(hi,r) := parse (par false lo) post in Some (lo,hi,r)
    | _ => None end
  | _ => None end.

Lemma across_ok pre post lo hi r : across pre post = Some (lo,hi,r) ->
  pre = c1101 ++ encb false lo /\ post = encb (par false lo) hi ++ r.
Proof.
  destruct pre as [|[] [|[] [|[] [|[] cs]]]]; try discriminate.
  unfold across. destruct (parse false cs) as [a [|]] eqn:E; [|discriminate].
  destruct (parse (par false a) post) eqn:F. intros [= <- <- <-].
  pose proof (parse_spec _ cs (le_n _) _ _ _ E) as C. rewrite app_nil_r in C.
  split; [now rewrite C|now apply (parse_spec _ post (le_n _))].
Qed.

Definition gfill pre x post : option (sst * Z * Z) :=
  match across pre post with
  | Some (lo,hi,r) =>
    if all1 lo && x && all1 hi then None
    else Some ((c1101 ++ encb false (repeat true (length lo)), true,
                encb (par false lo) (repeat true (length hi)) ++ r),
               fillA x lo hi, fillB x lo)
  | None => None end.

Lemma gfill_sound : forall pre x post st' A B, gfill pre x post = Some (st', A, B) ->
  forall R, ReachA A B (fun t => conc t (pre, x, post) ++ R) (fun t => conc t st' ++ R).
Proof.
  intros pre x post st' A B H R t k. unfold gfill in H.
  destruct (across pre post) as [[[blo bhi] rs]|] eqn:E; [|discriminate].
  destruct (all1 blo && x && all1 bhi); [discriminate|]. injection H as <- <- <-.
  destruct (across_ok _ _ _ _ _ E) as [-> ->].
  destruct (fillZ_sound blo bhi (rs ++ R) x t k) as [n Hn].
  exists n. eexists. split.
  - unfold conc. unfold c1101 in *.
    rewrite <- ?app_assoc. cbn [app]. rewrite <- ?app_assoc.
    rewrite <- ?app_assoc in Hn. cbn [app] in Hn. rewrite <- ?app_assoc in Hn. exact Hn.
  - rewrite Nat2Z.inj_add, fill_delta. lia.
Qed.

Definition localPass pre :=
  match scanr Q4 pre, dpass Q4 [Words.W10] pre with
  | Stop _ _, PNil d => Some d
  | _, _ => None end.

Definition pop10 (pre : list bool) :=
  match pre with true :: false :: r => Some r | _ => None end.

Definition gstep (closed : bool) (st : sst) : option (sst * Z * Z) :=
  let '(pre,x,post) := st in
  match pop10 pre with
  | Some p => Some ((p,x,post),0%Z,1%Z)
  | None => match normS pre x post with
    | Some s => Some (s,0%Z,0%Z)
    | None => match gfill pre x post with
      | Some r => Some r
      | None => match localPass pre with
        | Some d => Some ((d,x,post),0%Z,0%Z)
        | None => if x then match tickG pre post with
          | Some (fr,false,a,b) =>
            if fr || closed then Some ((a,false,b),0%Z,0%Z) else None
          | _ => None end else None
        end
      end
    end
  end.

Lemma gstep_sound closed st st' A B : gstep closed st = Some (st',A,B) ->
  forall R, (closed = true -> R = []) ->
  ReachA A B (fun t => conc t st ++ R) (fun t => conc t st' ++ R).
Proof.
  destruct st as [[pre x] post]. unfold gstep. intros E R H.
  destruct (pop10 pre) as [p|] eqn:P.
  { injection E as <- <- <-. destruct pre as [|[] [|[] pre]]; try discriminate.
    injection P as <-. apply (strip_reach (fun t => conc t (pre,x,post) ++ R)). }
  destruct (normS pre x post) eqn:N.
  { injection E as <- <- <-. apply eq_reach. intro t. now rewrite (normS_eq _ _ _ _ N t). }
  destruct (gfill pre x post) eqn:F.
  { injection E as ->. exact (gfill_sound _ _ _ _ _ _ F R). }
  destruct (localPass pre) as [d|] eqn:L.
  { injection E as <- <- <-. apply tick_reach. intro t. unfold conc. rewrite <- !app_assoc.
    unfold localPass in L. destruct (scanr Q4 pre) eqn:S; [discriminate|].
    destruct (dpass Q4 _ _) eqn:D; try discriminate. injection L as <-.
    eapply dpass_stop_app; eassumption. }
  destruct x; [|discriminate].
  destruct (tickG pre post) as [[[[fr []] a] b]|] eqn:G; try discriminate.
  destruct (fr || closed) eqn:C; [|discriminate]. injection E as <- <- <-.
  apply tick_reach. intro t. unfold conc. rewrite <- !app_assoc.
  apply (tickG_sound _ _ _ _ _ _ G t R). intros ->. now apply H.
Qed.

(* Class 4 stops before the next fill would cross the open boundary. *)
Definition stopq (st : sst) :=
  let '(pre,_,post) := st in
  match across pre post with Some (_,_,[]) => true | _ => false end.

Fixpoint until (test : sst -> bool) closed fuel (st : sst) (A B : Z) :=
  match fuel with
  | O => (st,A,B)
  | S f =>
    if test st then (st,A,B) else
    match gstep closed st with
    | Some (s,a,b) => until test closed f s (A+a)%Z (B+b)%Z
    | None => (st,A,B)
    end
  end.

Lemma until_ok test closed fuel st A B s C D :
  until test closed fuel st A B = (s,C,D) ->
  forall R, (closed = true -> R = []) ->
  ReachA (C-A) (D-B) (fun t => conc t st ++ R) (fun t => conc t s ++ R).
Proof.
  revert st A B. induction fuel as [|f IH]; intros st A B E R H; cbn [until] in E.
  2: destruct (test st); [|destruct (gstep closed st) as [[[u a] b]|] eqn:G].
  all: try solve [injection E as <- <- <-; rewrite !Z.sub_diag; apply reachA_refl].
  replace (C-A)%Z with (a+(C-(A+a)))%Z by lia.
  replace (D-B)%Z with (b+(D-(B+b)))%Z by lia.
  eapply reachA_trans; [exact (gstep_sound _ _ _ _ _ G R H)|exact (IH _ _ _ E R H)].
Qed.

Definition grun := until (fun _ => false).
Definition grunO := until stopq false.
Definition grun_sound := until_ok (fun _ => false).

Fixpoint dm (m : N) (b : list bool) (r : N) : list bool * N :=
  match b with
  | [] => ([], r)
  | x :: b' =>
    let (o, r1) := dm m b' r in
    let v := (2 * r1 + (if x then 1 else 0))%N in
    if (m <=? v)%N then (true :: o, (v - m)%N) else (false :: o, v)
  end.

Lemma dm_cons : forall m x b r,
  dm m (x :: b) r =
  let (o, r1) := dm m b r in
  let v := (2 * r1 + (if x then 1 else 0))%N in
  if (m <=? v)%N then (true :: o, (v - m)%N) else (false :: o, v).
Proof. reflexivity. Qed.

Lemma dm_spec : forall m b r o r', (r < m)%N -> dm m b r = (o, r') ->
  (Z.of_N r * 2 ^ Z.of_nat (length b) + Z.of_nat (bval b) = Z.of_N m * Z.of_nat (bval o) + Z.of_N r')%Z /\
  length o = length b /\ (r' < m)%N.
Proof.
  intros m. induction b as [| x b IH]; intros r o r' Hr H.
  - cbn [dm] in H. injection H as <- <-. cbn [length bval].
    split; [| split; [reflexivity | exact Hr]].
    change (Z.of_nat O) with 0%Z. rewrite Z.pow_0_r. lia.
  - rewrite dm_cons in H. destruct (dm m b r) as [o1 r1] eqn:E.
    destruct (IH r o1 r1 Hr E) as [He [Hlen Hr1]].
    cbv zeta in H.
    remember (2 * r1 + (if x then 1 else 0))%N as v eqn:Ev.
    assert (Hv : Z.of_N v = (2 * Z.of_N r1 + Z.of_nat (if x then 1 else 0)%nat)%Z)
      by (subst v; destruct x; lia).
    assert (Hvm : (v < 2 * m)%N) by (subst v; destruct x; lia).
    clear Ev.
    assert (Hpw : (2 ^ Z.of_nat (length (x :: b)) = 2 * 2 ^ Z.of_nat (length b))%Z).
    { cbn [length]. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. reflexivity. }
    assert (Hb : Z.of_nat (bval (x :: b)) =
                 (Z.of_nat (if x then 1 else 0)%nat + 2 * Z.of_nat (bval b))%Z).
    { change (bval (x :: b)) with ((if x then 1 else 0) + 2 * bval b)%nat. lia. }
    destruct (m <=? v)%N eqn:Hc; [apply N.leb_le in Hc | apply N.leb_gt in Hc];
      injection H as <- <-; rewrite Hpw, Hb.
    + change (bval (true :: o1)) with (1 + 2 * bval o1)%nat.
      split; [lia | split; [cbn [length]; lia | lia]].
    + change (bval (false :: o1)) with (0 + 2 * bval o1)%nat.
      split; [lia | split; [cbn [length]; lia | lia]].
Qed.

Lemma dm_app : forall m a b r,
  dm m (a ++ b) r = let (ob, r1) := dm m b r in let (oa, r2) := dm m a r1 in (oa ++ ob, r2).
Proof.
  intros m. induction a as [| x a IH]; intros b r.
  - cbn [app dm]. destruct (dm m b r). reflexivity.
  - cbn [app dm]. rewrite IH. destruct (dm m b r) as [ob r1]. destruct (dm m a r1) as [oa r2].
    cbv zeta. destruct (m <=? _)%N; reflexivity.
Qed.

Lemma dm_app_eq : forall m a b r ob r1 oa r2,
  dm m b r = (ob, r1) -> dm m a r1 = (oa, r2) -> dm m (a ++ b) r = (oa ++ ob, r2).
Proof.
  intros m a b r ob r1 oa r2 H1 H2. rewrite dm_app, H1. cbv beta iota. rewrite H2. reflexivity.
Qed.

Definition rp (P : list bool) (q : nat) : list bool := concat (repeat P q).

Lemma rp_S : forall P q, rp P (S q) = P ++ rp P q.
Proof. reflexivity. Qed.

Lemma rp_add : forall P a b, rp P (a + b) = rp P a ++ rp P b.
Proof.
  intros P a b. induction a as [| a IH]; [reflexivity |].
  cbn [Nat.add]. rewrite !rp_S, IH, app_assoc. reflexivity.
Qed.

Lemma rp_mul : forall P a b, rp P (b * a) = rp (rp P a) b.
Proof.
  intros P a b. induction b as [| b IH]; [reflexivity |].
  cbn [Nat.mul]. rewrite rp_add, IH, rp_S. reflexivity.
Qed.

Lemma length_rp : forall P q, length (rp P q) = q * length P.
Proof.
  intros P q. induction q as [| q IH]; [reflexivity |].
  rewrite rp_S, length_app, IH. cbn [Nat.mul]. reflexivity.
Qed.

Lemma map_rp : forall (f : bool -> bool) P q, map f (rp P q) = rp (map f P) q.
Proof.
  intros f P q. induction q as [| q IH]; [reflexivity |].
  rewrite !rp_S, map_app, IH. reflexivity.
Qed.

Lemma dm_rp : forall m P r Po, dm m P r = (Po, r) -> forall q, dm m (rp P q) r = (rp Po q, r).
Proof.
  intros m P r Po H q. induction q as [| q IH]; [reflexivity |].
  change (rp P (S q)) with (P ++ rp P q). change (rp Po (S q)) with (Po ++ rp Po q).
  exact (dm_app_eq m P (rp P q) r (rp Po q) r Po r IH H).
Qed.

Lemma length_rep01 : forall n, length (rep01 n) = 2 * n.
Proof.
  induction n as [| n IH]; [reflexivity |].
  unfold rep01 in *. cbn [repeat concat app length]. lia.
Qed.

Lemma bval_rep01 : forall n, 3 * bval (rep01 n) + 2 = 2 * 2 ^ (2 * n).
Proof.
  induction n as [| n IH]; [reflexivity |].
  unfold rep01 in *. cbn [repeat concat app bval].
  replace (2 * S n) with (S (S (2 * n))) by lia. rewrite !Nat.pow_succ_r'. lia.
Qed.

Lemma bval_Zl : forall h Cc, 2 <= h ->
  3 * bval ([false; false; true; false] ++ rep01 (h - 2) ++ Cc) + 20 =
  2 * 2 ^ (2 * h) + 3 * (2 ^ (2 * h) * bval Cc).
Proof.
  intros h Cc Hh. rewrite !bval_app, length_rep01. cbn [length bval].
  pose proof (bval_rep01 (h - 2)) as Hr.
  replace (2 * h) with (4 + 2 * (h - 2)) by lia. rewrite Nat.pow_add_r. change (2 ^ 4) with 16.
  lia.
Qed.

Fixpoint leqb (a b : list bool) : bool :=
  match a, b with
  | [], [] => true
  | x :: a', y :: b' => Bool.eqb x y && leqb a' b'
  | _, _ => false
  end.

Lemma leqb_eq : forall a b, leqb a b = true -> a = b.
Proof.
  induction a as [| x a IH]; intros [| y b] H; try discriminate; [reflexivity |].
  cbn [leqb] in H. apply andb_prop in H. destruct H as [H1 H2].
  apply Bool.eqb_prop in H1. subst y. f_equal. exact (IH _ H2).
Qed.

Fixpoint lead0 (l : list bool) : nat * list bool :=
  match l with
  | false :: l' => let (z, r) := lead0 l' in (S z, r)
  | _ => (O, l)
  end.

Lemma lead0_spec : forall l z r, lead0 l = (z, r) -> l = repeat false z ++ r.
Proof.
  induction l as [| x l IH]; intros z r H.
  - cbn [lead0] in H. injection H as <- <-. reflexivity.
  - destruct x.
    + cbn [lead0] in H. injection H as <- <-. reflexivity.
    + cbn [lead0] in H. destruct (lead0 l) as [z1 r1] eqn:E. injection H as <- <-.
      cbn [repeat app]. f_equal. exact (IH _ _ eq_refl).
Qed.

Fixpoint zbits (z : Z) (n : nat) : list bool :=
  match n with O => [] | S n' => Z.odd z :: zbits (Z.div2 z) n' end.

Lemma tickN_comp : forall f a b x y z,
  tickN f a x = Some y -> tickN f b y = Some z -> tickN f (a + b) x = Some z.
Proof. intros f a b x y z H1 H2. rewrite tickN_add, H1. exact H2. Qed.

Definition endcert (fuel : nat) (st0 : sst) : option (Z * nat * nat * list bool) :=
  let '(st, aa, bb) := grun true fuel st0 0 0 in
  let '(pre, x, post) := st in
  if x && (bb =? 0)%Z && (0 <=? aa)%Z then
    match tickG pre post with
    | Some (fr, rt, oa, ob) =>
      if rt then
        match scanr Q4 oa with
        | Stop _ _ =>
          match dpass Q4 [Words.W10] oa with
          | PNil d =>
            if leqb d (rep10 (S O) ++ [true; true; true] ++ repeat false (length d - 5)) then
              let (z2, w') := lead0 ob in Some (aa, length d - 5, z2, w')
            else None
          | _ => None
          end
        | Fin _ _ => None
        end
      else None
    | None => None
    end
  else None.

Theorem endcert_sound : forall fuel st0 aa z1 z2 w',
  endcert fuel st0 = Some (aa, z1, z2, w') ->
  forall t k, (1 <= k)%nat -> exists n M',
    tickN 3 n (rep10 k ++ conc t st0) = Some (Slev M' (z1 + 3 * t + z2) w') /\
    Z.of_nat M' = (Z.of_nat k + aa * pw4 t)%Z.
Proof.
  intros fuel st0 aa z1 z2 w' H. unfold endcert in H.
  destruct (grun true fuel st0 0 0) as [[[[pre x] post] a] b] eqn:Eg.
  destruct (x && (b =? 0)%Z && (0 <=? a)%Z) eqn:Ec; [| discriminate].
  rewrite !andb_true_iff, Z.eqb_eq, Z.leb_le in Ec. destruct Ec as [[-> ->] Ea].
  destruct (tickG pre post) as [[[[fr rt] oa] ob] |] eqn:Et; [| discriminate].
  destruct rt; [| discriminate].
  destruct (scanr Q4 oa) as [s p | p rest] eqn:Es; [discriminate |].
  destruct (dpass Q4 [Words.W10] oa) as [| d | T] eqn:Ed; try discriminate.
  destruct (leqb d (rep10 (S O) ++ [true; true; true] ++ repeat false (length d - 5))) eqn:El;
    [| discriminate].
  destruct (lead0 ob) as [z2' w''] eqn:E0.
  injection H as <- Ez -> ->. rewrite Ez in El.
  apply leqb_eq in El. apply lead0_spec in E0.
  rewrite El in Ed. intros t k Hk.
  pose proof (grun_sound true fuel st0 0 0 _ _ _ Eg [] (fun _ => eq_refl)) as HR.
  destruct (HR t k) as [n [k' [E D]]]. cbv beta in E. rewrite !app_nil_r in E.
  replace (a - 0)%Z with a in D by lia.
  assert (Hp : (0 <= a * pw4 t)%Z) by (apply Z.mul_nonneg_nonneg; [lia | pose proof (pw4_pos t); lia]).
  destruct k' as [| j]; [lia |].
  exists (n + S O), (j + S O). split.
  - rewrite tickN_add, E. cbn [tickN].
    pose proof (tickG_sound pre post fr true oa ob Et t [] (fun _ => eq_refl)) as HX.
    rewrite !app_nil_r in HX.
    assert (Hd2 : dpass Q4 [Words.W10] (oa ++ repeat false (3 * t) ++ ob) =
                  PNil (rep10 (S O) ++ [true; true; true] ++ repeat false (z1 + 3 * t + z2) ++ w')).
    { rewrite (dpass_stop_app oa p rest _ _ Es Ed), E0.
      replace (z1 + 3 * t + z2) with (z1 + (3 * t + z2)) by lia.
      rewrite (@repeat_app _ false z1 (3 * t + z2)), (@repeat_app _ false (3 * t) z2).
      rewrite <- !app_assoc. reflexivity. }
    unfold conc. rewrite (level_end_Slev 2 j _ _ (S O) _ w' HX Hd2). reflexivity.
  - rewrite Nat2Z.inj_add. lia.
Qed.

Definition Lvl (je : nat) (b : list bool) (u : nat) (w : list bool) : Prop :=
  length b = 2 * u /\
  exists n, tickN 3 n D0 = Some (Slev (je + 3 * bval b + 3) (3 * u + 1) w).

(* Open runs can also move the cut, increasing the hidden width by sh.
   The carry equation in Emits lets us append their outputs directly. *)

Definition addpost (st : sst) (F : list bool) : sst :=
  let '(pre, x, post) := st in (pre, x, post ++ F).

Lemma conc_addpost : forall t st F, conc t (addpost st F) = conc t st ++ F.
Proof. intros t [[pre x] post] F. unfold addpost, conc. rewrite <- ?app_assoc. reflexivity. Qed.

Lemma conc_shift : forall t sh pre x post,
  conc t (pre, x, repeat x (3 * sh) ++ post) = conc (t + sh) (pre, x, post).
Proof.
  intros t sh pre x post. unfold conc. replace (3 * (t + sh)) with (3 * t + 3 * sh) by lia.
  rewrite repeat_app, <- ?app_assoc. reflexivity.
Qed.

Definition Run (st : sst) (F : list bool) (st' : sst) (sh : nat) (a : Z) : Prop :=
  forall t R k, exists n k',
    tickN 3 n (rep10 k ++ conc t st ++ F ++ R) = Some (rep10 k' ++ conc (t + sh) st' ++ R) /\
    Z.of_nat k' = (Z.of_nat k + a * pw4 t)%Z.

Lemma run_nil : forall st, Run st [] st 0 0.
Proof.
  intros st t R k. exists O, k. split; [rewrite Nat.add_0_r; reflexivity | lia].
Qed.

Lemma run_comp : forall st F1 st1 sh1 a1 F2 st2 sh2 a2,
  Run st F1 st1 sh1 a1 -> Run st1 F2 st2 sh2 a2 ->
  Run st (F1 ++ F2) st2 (sh1 + sh2) (a1 + pw4 sh1 * a2).
Proof.
  intros st F1 st1 sh1 a1 F2 st2 sh2 a2 H1 H2 t R k.
  destruct (H1 t (F2 ++ R) k) as [n1 [k1 [E1 D1]]].
  destruct (H2 (t + sh1) R k1) as [n2 [k2 [E2 D2]]].
  exists (n1 + n2), k2. split.
  - rewrite <- app_assoc. apply (tickN_comp 3 n1 n2 _ _ _ E1). rewrite Nat.add_assoc. exact E2.
  - rewrite pw4_add in D2. lia.
Qed.

Fixpoint leadx (x : bool) (l : list bool) : nat :=
  match l with y :: l' => if Bool.eqb x y then S (leadx x l') else O | [] => O end.

Lemma leadx_split : forall x n l, n <= leadx x l -> l = repeat x n ++ skipn n l.
Proof.
  intros x. induction n as [| n IH]; intros l H; [reflexivity |].
  destruct l as [| y l]; [cbn [leadx] in H; lia |].
  cbn [leadx] in H. destruct (Bool.eqb x y) eqn:E; [| lia].
  apply Bool.eqb_prop in E. subst y. cbn [repeat skipn app]. f_equal. apply IH. lia.
Qed.

Definition stripn (x : bool) (post : list bool) : nat := leadx x post / 3.

Definition strip (st : sst) : sst :=
  match st with (pre, x, post) => (pre, x, skipn (3 * stripn x post) post) end.

Definition stripsh (st : sst) : nat :=
  match st with (pre, x, post) => stripn x post end.

Lemma strip_spec : forall st t, conc t st = conc (t + stripsh st) (strip st).
Proof.
  intros [[pre x] post] t. cbv [strip stripsh].
  assert (Hl : 3 * stripn x post <= leadx x post) by (unfold stripn; apply Nat.Div0.mul_div_le; lia).
  rewrite <- conc_shift, <- (leadx_split x (3 * stripn x post) post Hl). reflexivity.
Qed.

Definition sst_eqb (s1 s2 : sst) : bool :=
  let '(p1, x1, q1) := s1 in let '(p2, x2, q2) := s2 in leqb p1 p2 && Bool.eqb x1 x2 && leqb q1 q2.

Lemma sst_eqb_eq : forall s1 s2, sst_eqb s1 s2 = true -> s1 = s2.
Proof.
  intros [[p1 x1] q1] [[p2 x2] q2] H. unfold sst_eqb in H.
  apply andb_prop in H. destruct H as [H H3]. apply andb_prop in H. destruct H as [H1 H2].
  apply leqb_eq in H1. apply leqb_eq in H3. apply Bool.eqb_prop in H2. subst. reflexivity.
Qed.

(* Local simulation with carry. Composition appends the bits, so repetition
   only needs the symbolic state and the carry to match at the two cuts. *)
Definition Emits st d f t e b :=
  exists sh v, Run st f t sh v /\
    (d + v = Z.of_nat (bval b) + pw4 sh * e)%Z /\ length b = 2 * sh.

Lemma emit_nil st d : Emits st d [] st d [].
Proof.
  exists O,0%Z. split; [apply run_nil|].
  change ((d+0 = 0+1*d)%Z /\ O=O). split; [ring|easy].
Qed.

Lemma emit_app st d f s i b g t e a :
  Emits st d f s i b -> Emits s i g t e a ->
  Emits st d (f ++ g) t e (b ++ a).
Proof.
  intros (h&v&R&V&L) (j&z&S0&Z0&M).
  exists (h+j),(v+pw4 h*z)%Z. split.
  - eapply run_comp; eassumption.
  - split; [|rewrite length_app; lia].
    rewrite bval_app, L, Nat2Z.inj_add, Nat2Z.inj_mul, pow2Z, pw2_2t, pw4_add.
    rewrite Z.add_assoc, V. rewrite <- (Z.add_assoc (Z.of_nat (bval b))).
    rewrite <- Z.mul_add_distr_l, Z0. ring.
Qed.

Lemma emit_rp st d f b n :
  Emits st d f st d b -> Emits st d (rp f n) st d (rp b n).
Proof.
  intro H. induction n.
  - apply emit_nil.
  - rewrite !rp_S. eapply emit_app; eassumption.
Qed.

(* A chunk moves the cut by sh and emits exactly 2*sh low bits.
   Pass its remaining carry directly to the next chunk. *)
Fixpoint emit n st (d:Z) : option (sst * Z * list bool) :=
  match n with
  | O => Some (st,d,[])
  | S n =>
    let '(s,a,b) := grun false 4 st 0 0 in
    let sh := stripsh s in
    let x := zbits (d+a) (2*sh) in
    let i := ((d+a) / pw4 sh)%Z in
    if (b =? 0)%Z && (Z.of_N (bvalN x) + pw4 sh * i =? d+a)%Z && (length x =? 2*sh)
    then match emit n (strip s) i with
         | Some (u,e,y) => Some (u,e,x++y)
         | None => None end
    else None
  end.

Lemma emit_ok n st d t e b : emit n st d = Some (t,e,b) -> Emits st d [] t e b.
Proof.
  revert st d b. induction n as [|n IH]; intros st d b; cbn [emit].
  - intros [= -> -> <-]. apply emit_nil.
  - destruct (grun false 4 st 0 0) as [[s a] z] eqn:G.
    destruct (_ && _)%bool eqn:D; [|discriminate].
    destruct (emit n _ _) as [[[u k] y]|] eqn:E; [|discriminate]. intros [= -> -> <-].
    rewrite !andb_true_iff, !Z.eqb_eq, Nat.eqb_eq in D. destruct D as [[-> V] L].
    refine (emit_app _ _ [] _ _ _ [] _ _ _ _ (IH _ _ _ E)).
    exists (stripsh s),a. split; [|split; [rewrite bvalZ; symmetry|]; assumption].
    intros j R k. destruct (grun_sound _ _ _ _ _ _ _ _ G R ltac:(discriminate) j k)
      as (m & k' & H & M).
    exists m,k'. split; [rewrite <- (strip_spec s j); exact H|lia].
Qed.

Lemma emit_input n st d f t e b :
  emit n (addpost st f) d = Some (t,e,b) -> Emits st d f t e b.
Proof.
  intro H. destruct (emit_ok _ _ _ _ _ _ H) as (sh & v & R & V).
  exists sh,v. split; [|exact V]. intros j w k.
  specialize (R j w k). now rewrite conc_addpost, <- app_assoc in R.
Qed.

Local Set Warnings "-abstract-large-number".
Definition st0 : sst := (c1101, true, []).

(* Class 4 is an open run too: filling the remaining bits emits
   their complement and returns to st0, with carry zero. *)
Definition fill4 je lo :=
  let '((pre,x,post),a,b) := grunO 6000 (c1101,true,rep10 je ++ c1101 ++ encb false lo) 0 0 in
  match x, across pre post with
  | false, Some (l,r,[]) =>
    let n := length l + length r in
    let v := (a + 2^Z.of_nat n - 2^Z.of_nat (length l) * Z.of_N (bvalN r))%Z in
    let bits := zbits v n in
    if Bool.eqb (par (par false l) r) (par false lo) && Nat.even n &&
       (b =? 1 + Z.of_N (bvalN l))%Z && (Z.of_N (bvalN bits) =? v)%Z && (length bits =? n)
    then Some bits else None
  | _,_ => None end.

Lemma fill4_ok je lo bits rest : fill4 je lo = Some bits -> Nat.Even (length rest) ->
  Emits st0 0%Z (rep10 je ++ c1101 ++ encb false (lo ++ rest)) st0 0%Z (bits ++ map negb rest).
Proof.
  unfold fill4. destruct (grunO _ _ _ _) as [[[[pre [|]] post] a] b] eqn:Eg; [discriminate|].
  destruct (across pre post) as [[[l r] [|]]|] eqn:E; try discriminate.
  destruct (across_ok _ _ _ _ _ E) as [-> P]. rewrite app_nil_r in P. subst post.
  set (bits' := zbits _ _). destruct (_ && _) eqn:D; [|discriminate]. intros [= <-] [v Hv].
  rewrite !andb_true_iff, !Nat.eqb_eq, !Z.eqb_eq, Bool.eqb_true_iff, Nat.even_spec in D.
  destruct D as [[[[Hp [s Hs]] ->] Hb] HL].
  exists (s+v), (Z.of_nat (bval (bits' ++ map negb rest))).
  split; [|split; [lia|rewrite length_app, HL, length_map; lia]].
  intros h w k.
  destruct (until_ok _ _ _ _ _ _ _ _ _ Eg (encb (par false lo) rest ++ w)
    ltac:(discriminate) h k) as (n & j & T & D).
  pose proof (counter_fill 3 j (l ++ repeat false (2*h) ++ r ++ rest) w) as P.
  set (u := 2 ^ length _ - 1 - bval _) in P.
  rewrite !length_app, repeat_length in P.
  replace (length l + (2*h+(length r + length rest))) with (2*(h+(s+v))) in P by lia.
  rewrite encb_even2_nil in P.
  exists (n+2*u), (j+u). split.
  - eapply tickN_comp.
    + unfold conc, st0 in *. rewrite (encb_app lo), <- ?app_assoc, ?app_nil_r.
      rewrite <- ?app_assoc in T. exact T.
    + unfold conc, st0. rewrite (encb_app l), encb_rep2, (encb_app r), Hp, <- ?app_assoc in P.
      now rewrite app_nil_r.
  - pose proof (f_equal Z.of_nat (bval_neg rest)) as Hn.
    rewrite !Nat2Z.inj_add, pow2Z in Hn. change (Z.of_nat 1) with 1%Z in Hn.
    rewrite Nat2Z.inj_add, D. unfold u. rewrite fill_delta. unfold fillA, fillB.
    rewrite bval_app, HL, Nat2Z.inj_add, Nat2Z.inj_mul, pow2Z, (bvalZ bits'), Hb.
    rewrite <- (bvalZ (r ++ rest)), bval_app, Nat2Z.inj_add, Nat2Z.inj_mul, pow2Z, (bvalZ r).
    rewrite length_app, !Nat2Z.inj_add, !Z.pow_add_r by lia.
    rewrite <- Hn. ring.
Qed.

Theorem stageB_top : forall h Cc (top : N) b' r M',
  (2 <= h)%nat -> (top < 3)%N ->
  dm 3 ([false; false; true; false] ++ rep01 (h - 2) ++ Cc) top = (b', r) ->
  (3 * Z.of_nat M' + 2 = 2 * pw4 h +
     3 * (pw4 h * (Z.of_nat (bval Cc) + Z.of_N top * 2 ^ Z.of_nat (length Cc))))%Z ->
  M' = (3 + N.to_nat r) + 3 * bval b' + 3 /\ length b' = 2 * h + length Cc /\ (r < 3)%N.
Proof.
  intros h Cc top b' r M' Hh Ht Hd HM.
  destruct (dm_spec 3 _ top b' r Ht Hd) as [He [Hlen Hr]].
  pose proof (bval_Zl h Cc Hh) as Hn.
  assert (HL : length ([false; false; true; false] ++ rep01 (h - 2) ++ Cc) = 2 * h + length Cc)
    by (rewrite !length_app, length_rep01; cbn [length]; lia).
  rewrite HL in He. rewrite Nat2Z.inj_add, Z.pow_add_r, pw2_2t in He by lia.
  assert (Hp : Z.of_nat (2 ^ (2 * h)) = pw4 h) by (rewrite pow2Z, pw2_2t; reflexivity).
  remember (2 ^ (2 * h))%nat as X eqn:EX in *. clear EX.
  apply (f_equal Z.of_nat) in Hn.
  repeat first [rewrite Nat2Z.inj_add in Hn | rewrite Nat2Z.inj_mul in Hn].
  rewrite Hp in Hn.
  remember (2 ^ Z.of_nat (length Cc))%Z as Y eqn:EY. clear EY.
  split; [| split; [| exact Hr]].
  - lia.
  - rewrite Hlen, HL. reflexivity.
Qed.

Lemma encb_rp : forall P o, par o P = o ->
  forall q l, encb o (rp P q ++ l) = rp (encb o P) q ++ encb o l.
Proof.
  intros P o Hp. induction q as [| q IH]; intro l; [reflexivity |].
  rewrite !rp_S, <- !app_assoc, (encb_app P), Hp, IH. reflexivity.
Qed.

Lemma rp_rot : forall (u v : list bool) n, rp (u ++ v) n ++ u = u ++ rp (v ++ u) n.
Proof.
  intros u v. induction n as [| n IH]; [cbn [rp repeat concat app]; rewrite app_nil_r; reflexivity |].
  rewrite !rp_S, <- !app_assoc, IH. reflexivity.
Qed.

Lemma rp_recut : forall P u0 v0 n c0 a' V',
  P = u0 ++ v0 -> rp P a' = u0 ++ V' ->
  rp P (c0 + n + a') = (rp P c0 ++ u0) ++ rp (v0 ++ u0) n ++ V'.
Proof.
  intros P u0 v0 n c0 a' V' HP Ha. rewrite !rp_add, Ha. subst P.
  rewrite <- !app_assoc. f_equal. rewrite (app_assoc (rp (u0 ++ v0) n)), rp_rot, <- app_assoc.
  reflexivity.
Qed.

Definition gsig (L : nat) (st : sst) : N :=
  match st with
  | (pre, x, post) =>
    fold_right (fun (y : bool) (acc : N) => (2 * acc + (if y then 1 else 0))%N) 1%N
               (pre ++ x :: firstn (leadx x post + L) post)
  end.

Lemma rp1_split : forall (P : list bool) k, rp P 1 = firstn k P ++ skipn k P.
Proof. intros P k. unfold rp. cbn [repeat concat]. rewrite app_nil_r, firstn_skipn. reflexivity. Qed.

Import Helper.
Local Open Scope bool_scope.
Local Open Scope nat_scope.

Theorem level_start : forall je b u w, Lvl je b u w -> exists n k,
  tickN 3 n D0 = Some (rep10 k ++ conc (2 + 2 * bval b) st0 ++ rep10 je ++ c1101 ++ encb false b ++ w) /\
  (3*Z.of_nat k + 2 = 2*pw4 (2+2*bval b))%Z.
Proof.
  intros je b u w [Hl [n0 H0]].
  assert (HT : bval b < 2 ^ (2 * u)) by (rewrite <- Hl; apply bval_lt).
  destruct (level_bulk_exact 3 je (bval b) u w HT) as [cnt [b' [Hb [Hv' [Hl' Hk]]]]].
  assert (Hbb : b' = b) by (apply bval_inj; lia). subst b'.
  exists (n0 + cnt), (kcyc 2 (bval b) 10).
  split; [|rewrite pw4_16; lia].
  apply (tickN_comp 3 n0 cnt _ _ _ H0). rewrite Hb. unfold Ptape, conc, st0.
  replace (4 + 4 * bval b) with (2 * (2 + 2 * bval b)) by lia. rewrite encb_even2_nil.
  rewrite app_nil_r, <- ?app_assoc. reflexivity.
Qed.

Definition stopped s :=
  let '(s',_,_) := grun true 6000 s 0%Z 0%Z in
  let '(a,x,b) := s' in x && haltS a b.

Theorem gate je b u w F c s sh v :
  Lvl je b u w ->
  rep10 je ++ c1101 ++ encb false b ++ w = F ++ c ->
  Run st0 F s sh v ->
  stopped (addpost s c) = true -> halts tm c0.
Proof.
  intros HL Hc HR. unfold stopped.
  destruct (grun true _ _ _ _) as [[[[pre x] post] a] d] eqn:E.
  rewrite Bool.andb_true_iff. intros [-> H].
  destruct (level_start je b u w HL) as (n0 & k0 & H0 & _). rewrite Hc in H0.
  destruct (HR (2 + 2 * bval b) c k0) as [n1 [k1 [H1 _]]].
  destruct (grun_sound _ _ _ _ _ _ _ _ E [] ltac:(auto) (2 + 2 * bval b + sh) k1)
    as [n2 [k2 [H2 _]]].
  rewrite !app_nil_r, conc_addpost in H2.
  eapply (halt_from_ticks 3 (n0 + (n1+n2))).
  - eapply tickN_comp; [exact H0|]. eapply tickN_comp; [exact H1|exact H2].
  - apply dpass_shift_halt. now apply haltS_sound.
Qed.

(* The true repetition count is small + stride*k. Only the lower bound small
   and the stride are inspected. The thunk witnesses the exact count in the
   soundness proof; the evaluator never calls it. *)
Record cnt := Count { small : N; stride : N; extra : unit -> N }.
Definition size q := N.to_nat (small q + stride q * extra q tt)%N.
Definition shrink q (c d : nat) :=
  let a := N.of_nat c in let b := N.of_nat d in
  let x := (small q - a)%N in
  if (a <=? small q)%N && (0 <? b)%N && (x mod b =? 0)%N && (stride q mod b =? 0)%N
  then Some (Count (x/b) (stride q/b) (extra q)) else None.

Inductive piece := One (b : list bool) | Many (p : list bool) (q : cnt).
Definition contents x :=
  match x with One a => a | Many p q => rp p (size q) end.

Fixpoint tape xs :=
  match xs with [] => [] | x::xs => contents x ++ tape xs end.

Definition put b xs :=
  match xs with One a :: ys => One (b ++ a) :: ys | _ => One b :: xs end.
(* The residue of a word is the affine map it applies to the remaining
   digits. Appending words composes maps; we discard a stride
   when its map is that of the empty word. *)
Section Residues.
Variable m : N.
Local Open Scope N_scope.

Definition code (b : list bool) :=
  (N.of_nat (bval b) mod m, 2^N.of_nat (length b) mod m).
Definition join (x y : N*N) :=
  ((fst x + snd x * fst y) mod m, (snd x * snd y) mod m).

Lemma join_code a b : join (code a) (code b) = code (a ++ b).
Proof.
  unfold join, code. cbn [fst snd].
  rewrite bval_app, length_app, !Nat2N.inj_add, Nat2N.inj_mul, Nat2N.inj_pow, N.pow_add_r.
  change (N.of_nat 2) with 2.
  f_equal.
  - rewrite N.Div0.add_mod at 1. now rewrite N.Div0.mod_mod, <- N.Div0.mul_mod, <- N.Div0.add_mod.
  - symmetry. apply N.Div0.mul_mod.
Qed.

Fixpoint power (x:N*N) (p:positive) : N*N :=
  match p with
  | xH => x
  | xO q => let r := power x q in join r r
  | xI q => let r := power x q in join x (join r r)
  end.
Definition many x n :=
  match n with N0 => code [] | Npos p => power x p end.

Lemma many_code a n : many (code a) n = code (rp a (N.to_nat n)).
Proof.
  destruct n as [|p]; [reflexivity|]. cbn [many N.to_nat].
  assert (twice:forall n, (2*n = n+n)%nat) by (intros; lia).
  induction p; cbn [power].
  - rewrite IHp, !join_code, Pos2Nat.inj_xI, twice, rp_S, rp_add. reflexivity.
  - rewrite IHp, join_code, Pos2Nat.inj_xO, twice, rp_add. reflexivity.
  - change (code a = code (a ++ [])). now rewrite app_nil_r.
Qed.

Lemma periodic p q :
  many (code p) (stride q) = code [] ->
  many (code p) (small q) = code (rp p (size q)).
Proof.
  unfold size. rewrite !many_code, N2Nat.inj_add, N2Nat.inj_mul, rp_add.
  intros E. rewrite Nat.mul_comm, rp_mul. generalize (N.to_nat (extra q tt)).
  induction n as [|n IH].
  - cbn [rp repeat concat]. now rewrite app_nil_r.
  - rewrite rp_S, <- !join_code, E, !join_code. exact IH.
Qed.

Fixpoint literal (l:list bool) :=
  match l with
  | [] => code []
  | b::l => join (code [b]) (literal l)
  end.

Lemma literal_ok l : literal l = code l.
Proof. induction l; [easy|]. cbn [literal]. now rewrite IHl, join_code. Qed.

Fixpoint residue xs : option (N*N) :=
  match xs with
  | [] => Some (code [])
  | One l :: xs => option_map (join (literal l)) (residue xs)
  | Many p q :: xs =>
    let x := literal p in
    let '(a,b) := many x (stride q) in
    if (a =? fst (code [])) && (b =? snd (code []))
    then option_map (join (many x (small q))) (residue xs)
    else None
  end.

Lemma residue_ok xs z : residue xs = Some z -> z = code (tape xs).
Proof.
  revert z. induction xs as [|[a|p q] xs IH]; intros z; cbn [residue].
  - now intros [= <-].
  - destruct (residue xs) as [u|] eqn:R; [|discriminate].
    intros [= <-]. rewrite (IH u eq_refl), literal_ok, join_code. reflexivity.
  - rewrite literal_ok. destruct (many _ _) as [v w] eqn:P.
    destruct (_ && _)%bool eqn:D; [|discriminate].
    rewrite andb_true_iff, !N.eqb_eq in D. destruct D as [-> ->].
    destruct (residue xs) as [u|] eqn:R; [|discriminate].
    intros [= <-]. rewrite (IH u eq_refl), (periodic p q P), join_code. reflexivity.
Qed.
End Residues.

(* Split off low bits lo. The high bits need only be known modulo m:
   the new repetition count is twice the value of the whole word. *)
Definition fresh m lo xs :=
  match residue m xs with
  | Some (z,_) =>
    let scale := (2^N.of_nat (length lo))%N in
    Some (Count (2 * (bvalN lo + scale * z)) (2 * scale * m)
                (fun _ => (N.of_nat (bval (tape xs)) / m)%N))
  | None => None end.
Definition grow m xs :=
  match xs with
  | [One a] => Some (Count (2*bvalN a) 0 (fun _ => 0%N))
  | One a :: Many p q :: ys =>
     match shrink q 6 1 with
     | Some q' => fresh m (a ++ rp p 6) (Many p q' :: ys)
     | None => None end
  | _ => None end.

Definition prefix q :=
  if (stride q =? 0)%N && (small q <=? 4)%N then One (rep01 (N.to_nat (small q)))
  else Many [false;true] q.

(* Long division reads blocks from the high end. If one period does not
   restore the remainder, peel off q mod 3 copies and try three at a time. *)
Fixpoint divide xs (r : N) : option (list piece * N) :=
  match xs with
  | [] => Some ([], r)
  | x :: ys =>
    match divide ys r with
    | None => None
    | Some (zs, t) =>
      match x with
      | One a => let '(b,u) := dm 3 a t in Some (put b zs, u)
      | Many p q =>
        let '(b,u) := dm 3 p t in
        if (u =? t)%N then Some (Many b q :: zs,t) else
        let j := N.to_nat (small q mod 3)%N in
        match shrink q j 3 with
        | None => None
        | Some q' =>
          let '(a,v) := dm 3 (rp p j) t in
          let '(c,w) := dm 3 (rp p 3) v in
          if (w =? v)%N then Some (Many c q' :: put a zs, v) else None end
      end
    end
  end.

Fixpoint cells o xs :=
  match xs with
  | [] => Some []
  | One a :: ys => option_map (cons (One (encb o a))) (cells (par o a) ys)
  | Many p q :: ys =>
    if Bool.eqb (par o p) o then option_map (cons (Many (encb o p) q)) (cells o ys)
    else None
  end.

(* Cycle discovery is a hint, not part of the trusted argument. Compare
   two advancing cursors one or more periods apart. process replays both
   pieces on finite inputs and checks equality of the full state and carry. *)
Record cursor := Cur { rounds : N; pos : N; frontier : N; state : sst }.

Definition next (q : cursor) : option cursor :=
  let '(s, _, b) := grun false 4 (state q) 0 0 in
  let p := (pos q + 3 * N.of_nat (stripsh s))%N in
  let s' := strip s in
  let '(_,x,post) := s' in
  let m := (p + N.of_nat (leadx x post))%N in
  if (b =? 0)%Z && (frontier q <? m)%N
  then Some (Cur (N.succ (rounds q)) p m s')
  else None.

Fixpoint lastCut fuel hi q : cursor :=
  match fuel with
  | O => q
  | S n => match next q with
    | Some q' => if (frontier q' <=? hi)%N then lastCut n hi q' else q
    | None => q end
  end.

Fixpoint seek fuel look lo hi span (left right : option cursor) : option (N * N * N) :=
  match fuel, left, right with
  | S fuel, Some a, Some b =>
      if (frontier a <? lo)%N then seek fuel look lo hi span (next a) right else
      if (hi <? frontier a)%N then None else
      match N.compare (frontier b) (frontier a + span) with
      | Lt => seek fuel look lo hi span left (next b)
      | Gt => seek fuel look lo hi span (next a) right
      | Eq =>
          if (gsig look (state a) =? gsig look (state b))%N
          then Some (rounds a, frontier a, rounds b - rounds a)%N
          else seek fuel look lo hi span (next a) right
      end
  | _, _, _ => None
  end.

Fixpoint find fuel look p lo hi ks start : option (N * N * N * N) :=
  match ks with
  | [] => None
  | k :: ks =>
      let span := (k * p)%N in
      match seek fuel look lo (hi - span)%N span start start with
      | Some (r, atpos, width) => Some (r, atpos, width, k)
      | None => find fuel look p lo hi ks start
      end
  end.

Definition discover st junction period n look depth :
    option (nat * nat * nat * nat * nat) :=
  let '(_, _, post) := st in
  let start := length post + length junction in
  let p := length period in
  let copies := Nat.min n (look / p + depth + 4) in
  let sample := addpost st (junction ++ rp period copies) in
  let width := start + copies * p in
  match find (width / 2) look (N.of_nat p) (N.of_nat (start + depth * p))
               (N.of_nat (width - look)) [1%N; 2%N; 4%N] (next (Cur 0 0 0 sample)) with
  | None => None
  | Some (r, atpos, w, k) =>
      let d := (atpos + N.of_nat look - N.of_nat start)%N in
      Some (N.to_nat r, N.to_nat w, N.to_nat k,
            N.to_nat (d / N.of_nat p)%N, N.to_nat (d mod N.of_nat p)%N)
  end.

(* A cut can land inside a period. Rotate it and leave the two partial
   periods attached to the literal pieces on either side. *)
Definition cut st a p q :=
  match discover st a p 24 36 1 with
  | None => None
  | Some (r,w,k,c,u) =>
    let j := N.to_nat ((small q - N.of_nat (c+1)) mod N.of_nat k)%N in
    let tail := skipn u p in
    let rot := tail ++ firstn u p in
    match shrink q (c+S j) k with
    | None => None
    | Some q' => Some (r,w,a ++ rp p c ++ firstn u p, rp rot k, q', rp rot j ++ tail)
    end
  end.

Definition process st carry a p q :=
  match cut st a p q with
  | Some (r,w,f,l,q',b) =>
    match emit r (addpost st f) carry with
    | Some (s,d,a') =>
      match emit w (addpost s l) d with
      | Some (t,e,p') =>
        if sst_eqb t s && (e =? d)%Z then Some (s,d,b,a',p',q') else None
      | None => None end
    | None => None end
  | None => None end.

Definition endCut st a w :=
  let '(_,_,post) := st in
  let sample := addpost st (a ++ firstn 160 w) in
  let '(_,_,bits) := sample in
  let q := lastCut (length bits) (N.of_nat (length post + length a - 96))
                   (Cur 0 0 0 sample) in
  (N.to_nat (rounds q), N.to_nat (frontier q) + 36 - length post).

Fixpoint sweep st carry (a : list bool) xs (w : list bool)
    : option (sst * Z * list bool * list piece) :=
  match xs with
  | [] =>
    let '(r,i) := endCut st a w in
    match emit r (addpost st (firstn i a)) carry with
    | Some (s,d,u) => Some (s,d,skipn i a ++ w,[One u])
    | None => None end
  | One b :: ys => sweep st carry (a ++ b) ys w
  | Many p q :: ys =>
    match process st carry a p q with
    | Some (s,d,b,u,v,q') =>
      match sweep s d b ys w with
      | Some (t,e,c,zs) => Some (t,e,c,One u :: Many v q' :: zs)
      | None => None end
    | None => None end
  end.

Definition invert x := match x with
  | One a => One (map negb a)
  | Many p q => Many (map negb p) q end.

Definition complete (s:sst) (d:Z) c (zs:list piece) :=
  match endcert 6000 (addpost s c) with
  | Some (ae,z1,z2,w') =>
     let la := (z1+z2-1)/3 in
     let a := zbits (d+ae) (2*la) in
     let top := Z.to_N ((d+ae)/pw4 la)%Z in
     if (0 <=? d)%Z && (Z.of_N (bvalN a) + Z.of_N top * pw4 la =? d + ae)%Z
        && (length a =? 2*la) && (z1+z2 =? 3*la+1)
     then Some (zs ++ [One a],top,w') else None
  | None => None end.

Definition isEven x := Nat.even (length (match x with One a => a | Many p _ => p end)).

Definition walk je xs w :=
  if je =? 4 then
    match xs with
    | One a :: ys =>
      match fill4 je a with
      | Some bits => if forallb isEven ys
                     then Some (st0,0%Z,w,One bits :: map invert ys) else None
      | None => None end
    | _ => None end
  else match cells false xs with
  | Some ys => sweep st0 0%Z (rep10 je ++ c1101) ys w
  | None => None end.

Definition lastPhase je xs w :=
  match walk je xs w with
  | Some (s,d,c,zs) => complete s d c zs
  | None => None end.

Definition advance m je xs w :=
  match grow m xs, lastPhase je xs w with
  | Some q, Some (ys,top,w') =>
    if (top <? 3)%N then
      match divide (One [false;false;true;false] :: prefix q :: ys) top with
      | Some (zs,r) => Some (3+N.to_nat r,zs,w')
      | None => None end
    else None
  | _,_ => None end.

Definition checkHalt je xs w :=
  match walk je xs w with
  | Some (s,_,c,_) => stopped (addpost s c)
  | None => false end.
Definition initial := [One [false;true;false;false]].

Lemma shrink_ok q c d r : shrink q c d = Some r -> size q = size r * d + c.
Proof.
  unfold shrink. destruct (_ && _)%bool eqn:H; [|discriminate].
  intros [= <-]. repeat rewrite Bool.andb_true_iff in H.
  destruct H as [[[A B] C] D]. rewrite N.leb_le in A; rewrite N.ltb_lt in B.
  rewrite N.eqb_eq in C,D.
  pose proof (N.div_mod (small q - N.of_nat c) (N.of_nat d) ltac:(lia)) as U.
  pose proof (N.div_mod (stride q) (N.of_nat d) ltac:(lia)) as V.
  rewrite C, N.add_0_r in U. rewrite D, N.add_0_r in V.
  apply Nat2N.inj. unfold size; rewrite Nat2N.inj_add, Nat2N.inj_mul, !N2Nat.id.
  cbn [small stride extra].
  rewrite N.mul_add_distr_r, (N.mul_comm _ (N.of_nat d)), <- U.
  rewrite <- N.mul_assoc, (N.mul_comm (extra q tt)), N.mul_assoc, (N.mul_comm (_ / _)%N (N.of_nat d)), <- V. lia.
Qed.

Lemma tape_put b xs : tape (put b xs) = b ++ tape xs.
Proof. destruct xs as [|[a|p q] xs]; cbn [put tape contents]; now rewrite ?app_assoc. Qed.
Lemma tape_app xs ys : tape (xs ++ ys) = tape xs ++ tape ys.
Proof. induction xs; cbn [app tape] in *; [easy|]. rewrite IHxs, app_assoc. reflexivity. Qed.

Lemma fresh_ok m lo xs q : fresh m lo xs = Some q -> size q = 2 * bval (lo ++ tape xs).
Proof.
  unfold fresh. destruct (residue m xs) as [[z b]|] eqn:E; [|discriminate].
  apply residue_ok in E. unfold code in E. injection E as -> ->.
  intros [= <-].
  rewrite bval_app.
  change (N.to_nat (2*(bvalN lo + 2^N.of_nat (length lo)*(N.of_nat (bval (tape xs)) mod m))
     + 2*2^N.of_nat (length lo)*m * (N.of_nat (bval (tape xs))/m)) = 2 * (bval lo + 2^length lo * bval (tape xs))).
  repeat first [rewrite N2Nat.inj_add|rewrite N2Nat.inj_mul|rewrite N2Nat.inj_pow|rewrite bvalN_spec|rewrite Nat2N.id].
  pose proof (N.Div0.div_mod (N.of_nat (bval (tape xs))) m) as D.
  apply (f_equal N.to_nat) in D.
  rewrite N2Nat.inj_add, N2Nat.inj_mul, Nat2N.id in D. remember (N.to_nat (N.of_nat (bval (tape xs)) / m)) as j.
  remember (N.to_nat (N.of_nat (bval (tape xs)) mod m)) as k. rewrite D. change (N.to_nat 2) with 2. ring.
Qed.

Lemma grow_ok m xs q : grow m xs = Some q -> size q = 2 * bval (tape xs).
Proof.
  destruct xs as [|[a|] [|[|p t] ys]]; cbn [grow]; try discriminate.
  { intros [= <-]. change (N.to_nat (2 * bvalN a + 0 * 0) = 2 * bval (a ++ [])).
    rewrite app_nil_r, N.add_0_r, N2Nat.inj_mul, bvalN_spec. reflexivity. }
  destruct (shrink t 6 1) as [v|] eqn:E; [|discriminate].
  intro H. apply fresh_ok in H. rewrite H. apply shrink_ok in E.
  cbn [tape contents]. rewrite E, Nat.mul_1_r, Nat.add_comm, rp_add.
  now rewrite !app_assoc.
Qed.

Lemma prefix_ok q : contents (prefix q) = rep01 (size q).
Proof.
  unfold prefix. destruct (_ && _)%bool eqn:D; [|reflexivity].
  apply Bool.andb_true_iff in D as [D _]. rewrite N.eqb_eq in D.
  unfold size. rewrite D, N.mul_0_l, N.add_0_r. reflexivity.
Qed.

Lemma divide_ok xs r ys t : divide xs r = Some (ys,t) ->
  dm 3 (tape xs) r = (tape ys,t).
Proof.
  revert ys t. induction xs as [|[a|p q] xs IH]; intros ys t; cbn [divide].
  - intros [= <- <-]; reflexivity.
  - destruct (divide xs r) as [[zs u]|] eqn:E; [|discriminate].
    destruct (dm 3 a u) as [b v] eqn:D. intros [= <- <-]. rewrite tape_put.
    exact (dm_app_eq _ _ _ _ _ _ _ _ (IH _ _ eq_refl) D).
  - destruct (divide xs r) as [[zs u]|] eqn:E; [|discriminate].
    specialize (IH _ _ eq_refl). destruct (dm 3 p u) as [b v] eqn:D.
    destruct (v =? u)%N eqn:U.
    + apply N.eqb_eq in U. subst v. intros [= <- <-].
      exact (dm_app_eq _ _ _ _ _ _ _ _ IH (dm_rp _ _ _ _ D (size q))).
    + remember (N.to_nat (small q mod 3)%N) as j.
      destruct (shrink q j 3) as [q'|] eqn:F; [|discriminate].
      destruct (dm 3 (rp p j) u) as [c w] eqn:D1.
      destruct (dm 3 (rp p 3) w) as [d x] eqn:D2.
      destruct (x =? w)%N eqn:X; [|discriminate]. apply N.eqb_eq in X; subst x.
      intros [= <- <-]. apply shrink_ok in F.
      change (dm 3 (rp p (size q) ++ tape xs) r = (rp d (size q') ++ tape (put c zs),w)).
      rewrite F, rp_add, rp_mul, <- app_assoc, tape_put.
      exact (dm_app_eq _ _ _ _ _ _ _ _ (dm_app_eq _ _ _ _ _ _ _ _ IH D1)
                                       (dm_rp _ _ _ _ D2 _)).
Qed.

Lemma cells_ok o xs ys : cells o xs = Some ys -> tape ys = encb o (tape xs).
Proof.
  revert o ys. induction xs as [|[a|p q] xs IH]; intros o ys; cbn [cells].
  - intros [= <-]. reflexivity.
  - destruct (cells (par o a) xs) eqn:E; [|discriminate]. intros [= <-].
    change (encb o a ++ tape l = encb o (a ++ tape xs)).
    rewrite encb_app, (IH _ _ E). reflexivity.
  - destruct (Bool.eqb (par o p) o) eqn:H; [|discriminate]. rewrite Bool.eqb_true_iff in H.
    destruct (cells o xs) eqn:E; [|discriminate]. intros [= <-].
    change (rp (encb o p) (size q) ++ tape l = encb o (rp p (size q) ++ tape xs)).
    rewrite (encb_rp _ _ H), (IH _ _ E). reflexivity.
Qed.

Lemma cut_ok st a p q r w f l q' b :
  cut st a p q = Some (r,w,f,l,q',b) ->
  a ++ rp p (size q) = f ++ rp l (size q') ++ b.
Proof.
  unfold cut. destruct (discover _ _ _ _ _ _) as [[[[[x y] k] c] u]|]; [|discriminate].
  remember (N.to_nat ((small q - N.of_nat (c+1)) mod N.of_nat k)%N) as j.
  destruct (shrink _ _ _) as [v|] eqn:D; [|discriminate].
  intros [= <- <- <- <- <- <-]. apply shrink_ok in D.
  replace (size q) with (c + size v * k + S j) by lia.
  rewrite (rp_recut p (firstn u p) (skipn u p) _ _ _ (rp (skipn u p ++ firstn u p) j ++ skipn u p)).
  - rewrite rp_mul. now rewrite <- !app_assoc.
  - now rewrite firstn_skipn.
  - rewrite <- Nat.add_1_r, rp_add, (rp1_split p u), !app_assoc.
    rewrite <- (rp_rot (firstn u p) (skipn u p) j), firstn_skipn. reflexivity.
Qed.

Lemma sweep_ok xs st d a w t e c zs :
  sweep st d a xs w = Some (t,e,c,zs) ->
  exists F, a ++ tape xs ++ w = F ++ c /\ Emits st d F t e (tape zs).
Proof.
  revert st d a zs. induction xs as [|[b|p q] xs IH]; intros st d a zs; cbn [sweep].
  - destruct (endCut st a w) as [r i].
    destruct (emit r _ _) as [[[s h] u]|] eqn:X; [|discriminate].
    intros [= <- <- <- <-]. exists (firstn i a). split.
    + rewrite (app_assoc (firstn i a)), firstn_skipn. reflexivity.
    + change (tape [One u]) with (u ++ []). rewrite app_nil_r.
      eapply emit_input; eauto.
  - intro E. destruct (IH _ _ _ _ E) as (F & H & R).
    exists F. split; [|auto]. rewrite <- H. change (a ++ (b ++ tape xs) ++ w = (a ++ b) ++ tape xs ++ w). now rewrite <- !app_assoc.
  - unfold process.
    destruct (cut st a p q) as [[[[[[r n] f] g] v] b]|] eqn:C; [|discriminate].
    destruct (emit r _ _) as [[[s i] h]|] eqn:X; [|discriminate].
    destruct (emit n _ _) as [[[s' k] j]|] eqn:Y; [|discriminate].
    destruct (_ && _)%bool eqn:D; [|discriminate].
    apply Bool.andb_true_iff in D as [D K]. apply sst_eqb_eq in D; apply Z.eqb_eq in K; subst s' k.
    destruct (sweep _ _ _ _ _) as [[[[z m] o] os]|] eqn:E; [|discriminate].
    intros [= <- <- <- <-]. destruct (IH _ _ _ _ E) as (F & H & R).
    exists (f ++ rp g (size v) ++ F). split.
    + change (a ++ (rp p (size q) ++ tape xs) ++ w = (f ++ rp g (size v) ++ F) ++ o).
      rewrite !app_assoc, (cut_ok _ _ _ _ _ _ _ _ _ _ C). now rewrite <- !app_assoc, H.
    + change (tape (One h :: Many j v :: os)) with (h ++ rp j (size v) ++ tape os).
      eapply emit_app; [eapply emit_input; eauto|].
      eapply emit_app; [apply emit_rp; eapply emit_input; eauto|exact R].
Qed.

Lemma invert_ok xs : tape (map invert xs) = map negb (tape xs).
Proof.
  induction xs as [|[a|p q] xs IH]; cbn [map invert tape contents]; [easy| |];
    now rewrite map_app, ?map_rp, IH.
Qed.

Lemma even_ok xs : forallb isEven xs = true -> Nat.Even (length (tape xs)).
Proof.
  induction xs as [|[a|p q] xs IH]; [intros; exists 0; easy| |];
    cbn [forallb tape contents]; rewrite andb_true_iff; unfold isEven; rewrite Nat.even_spec;
    intros [[j H] E]; destruct (IH E) as [k K]; rewrite length_app, ?length_rp.
  - exists (j+k). lia.
  - exists (size q*j+k). nia.
Qed.

Lemma walk_ok je xs w s d c zs : walk je xs w = Some (s,d,c,zs) ->
  exists F, rep10 je ++ c1101 ++ encb false (tape xs) ++ w = F ++ c /\
     Emits st0 0%Z F s d (tape zs).
Proof.
  unfold walk. destruct (je =? 4).
  - destruct xs as [|[a|] ys]; try discriminate.
    destruct (fill4 je a) as [bits|] eqn:F; [|discriminate].
    destruct (forallb isEven ys) eqn:E; [|discriminate]. intros [= <- <- <- <-].
    eexists. split; [rewrite !app_assoc; reflexivity|].
    cbn [tape contents]. rewrite invert_ok, <- ?app_assoc. exact (fill4_ok _ _ _ _ F (even_ok _ E)).
  - destruct (cells false xs) eqn:E; [|discriminate].
    intro H. apply sweep_ok in H. rewrite (cells_ok _ _ _ E), <- app_assoc in H. exact H.
Qed.

Lemma advance_ok m je xs u w ys j w' :
  Lvl je (tape xs) u w -> advance m je xs w = Some (j,ys,w') ->
  exists u', Lvl j (tape ys) u' w'.
Proof.
  intros L. unfold advance, lastPhase, complete.
  destruct (grow m xs) as [q|] eqn:G; [|discriminate].
  destruct (walk je xs w) as [[[[s d] c] zs]|] eqn:W; [|discriminate].
  destruct (endcert _ _) as [[[[ae z1] z2] v]|] eqn:E; [|discriminate].
  set (la := (z1+z2-1)/3). set (ab := zbits _ _). set (top := Z.to_N _).
  destruct (_ && _) eqn:H; [|discriminate].
  destruct (top <? 3)%N eqn:T; [|discriminate].
  destruct (divide _ _) as [[out r]|] eqn:D; [|discriminate]. intros [= <- <- <-].
  rewrite !andb_true_iff, Z.leb_le, Z.eqb_eq, !Nat.eqb_eq in H.
  destruct H as [[[Hd Hab] Hl] Hz].
  destruct (walk_ok _ _ _ _ _ _ _ W) as (F & Hc & sh & a & R & A & M).
  destruct (level_start _ _ _ _ L) as (n & k & B & K). rewrite Hc in B.
  set (h := 2+2*bval (tape xs)) in *.
  destruct (R h c k) as (n1 & k1 & B1 & K1).
  assert (Hk : 1 <= k1).
  { pose proof (pw4_pos h). pose proof (pw4_pos sh).
    assert (0<=pw4 sh*d)%Z by (apply Z.mul_nonneg_nonneg; lia).
    assert (0<=a*pw4 h)%Z by (apply Z.mul_nonneg_nonneg; lia).
    unfold h in K. rewrite pw4_16 in K. lia. }
  destruct (endcert_sound _ _ _ _ _ _ E (h+sh) k1 Hk) as (n2 & k2 & B2 & K2).
  rewrite conc_addpost in B2.
  apply divide_ok in D. apply N.ltb_lt in T. apply grow_ok in G.
  change (dm 3 ([false;false;true;false] ++ contents (prefix q) ++ tape (zs ++ [One ab])) top = (tape out,r)) in D.
  rewrite prefix_ok, G, tape_app in D.
  change (tape [One ab]) with (ab ++ []) in D. rewrite app_nil_r in D.
  replace (2*bval (tape xs)) with (h-2) in D by (unfold h; lia).
  destruct (stageB_top h _ top _ _ k2 ltac:(unfold h; lia) T D) as (P & Q & _).
  { rewrite length_app, M, Hl, <- Nat.mul_add_distr_l, pw2_2t, bval_app, M.
    rewrite Nat2Z.inj_add, Nat2Z.inj_mul, pow2Z, pw2_2t, (bvalZ ab), pw4_add.
    rewrite pw4_add in K2. rewrite Z.add_0_l in A.
    apply (f_equal (fun x => (pw4 h * pw4 sh * x)%Z)) in Hab. cbv beta in Hab.
    rewrite K2, K1, A. lia. }
  exists (h+sh+la). split; [rewrite Q, length_app; lia|].
  exists (n+(n1+n2)). eapply tickN_comp; [exact B|]. eapply tickN_comp; [exact B1|].
  rewrite P in B2. replace (3*(h+sh+la)+1) with (z1+3*(h+sh)+z2) by lia. exact B2.
Qed.

(* At each transition the new low block may cost a factor 3 in the
   stride. Start with one such factor per remaining transition. *)
Fixpoint solve n je xs w :=
  match n with
  | O => checkHalt je xs w
  | S k =>
    match advance (3^N.of_nat n)%N je xs w with
    | Some (j,ys,v) => solve k j ys v
    | None => false end
  end.

Theorem solve_ok n je xs u w : Lvl je (tape xs) u w -> solve n je xs w = true -> halts tm c0.
Proof.
  revert je xs u w. induction n as [|n IH]; intros je xs u w L; cbn [solve].
  - unfold checkHalt. destruct (walk _ _ _) as [[[[s d] c] zs]|] eqn:W; [|discriminate].
    destruct (walk_ok _ _ _ _ _ _ _ W) as (F & H & sh & z & R & _).
    intro E. eapply gate; eassumption.
  - destruct (advance _ _ _ _) as [[[j ys] v]|] eqn:A; [|discriminate].
    destruct (advance_ok _ _ _ _ _ _ _ _ L A) as [u' L']. exact (IH _ _ _ _ L').
Qed.

Theorem halt: halts tm c0.
Proof.
  eapply (solve_ok 13 3 initial 2 [true]).
  { split; [reflexivity|]. exists 27. rewrite D0_to_S12_7, S12_7_Slev. reflexivity. }
  native_check_eq.
Qed.
