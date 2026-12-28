(* A BB6 stack machine whose return map preserves a regular language.

   A configuration is a mode and two stacks of numbers. The local rules are
   parameters, so a machine and its variants only have to prove them. A return
   goes from [MB] with right stack [[0]] to the next such configuration. The left
   stack is then a word of bits, and two finite automata (BB6StackLadderData.v)
   give a set of words that is closed under the return. *)
From BusyCoq Require Import Individual62.
From BusyCoq Require Import BB6StackLadderData.
From Coq Require Import List PeanoNat Lia PArith FMapPositive Wf_nat.
Import ListNotations.
Close Scope sym.
Local Open Scope nat_scope.
Local Open Scope list_scope.
Local Open Scope bool_scope.

Module StackLadder.

Inductive mode := MB | MC | MD | ME.

Definition bump (l : list nat) :=
  match l with [] => [0] | a :: t => S a :: t end.

(* ---- words *)

Notation ones n := (repeat true n).
Notation zeros n := (repeat false n).

Fixpoint dec1 (u : list bool) : nat * list nat :=
  match u with
  | [] => (0, [])
  | false :: t => let (z, s) := dec1 t in (S z, s)
  | true :: t => let (z, s) := dec1 t in (0, 2 * z :: s)
  end.

(* A block [1 0^n] is the entry [2n]; a leading [0] is the entry [1]. *)
Definition dec (w : list bool) : list nat :=
  match w with
  | false :: t => 1 :: snd (dec1 t)
  | _ => snd (dec1 w)
  end.

Definition block (u : list bool) :=
  match u with false :: _ => False | _ => True end.

Lemma repeat_snoc {X} (x : X) n l : repeat x n ++ x :: l = x :: repeat x n ++ l.
Proof. induction n; cbn; congruence. Qed.

Lemma split_zeros u : exists n t, u = zeros n ++ t /\ block t.
Proof.
  induction u as [|[] u (n & t & e & h)].
  - exists 0, (@nil bool). easy.
  - exists 0, (true :: u). easy.
  - exists (S n), t. subst u. easy.
Qed.

Lemma dec1_block u : block u -> dec1 u = (0, dec u).
Proof.
  destruct u as [|[] u]; cbn; try easy.
  destruct (dec1 u). reflexivity.
Qed.

Lemma dec1_zeros n u : dec1 (zeros n ++ u) = (n + fst (dec1 u), snd (dec1 u)).
Proof.
  induction n as [|n IH]; cbn [repeat app dec1].
  - destruct (dec1 u). reflexivity.
  - rewrite IH. reflexivity.
Qed.

Lemma dec_block n t : block t -> dec (true :: zeros n ++ t) = 2 * n :: dec t.
Proof.
  intro h. unfold dec at 1. cbn [dec1].
  rewrite dec1_zeros, (dec1_block _ h). cbn [fst snd].
  now rewrite Nat.add_0_r.
Qed.

Lemma dec_lead t : block t -> dec (false :: t) = 1 :: dec t.
Proof. intro h. cbn [dec]. now rewrite (dec1_block _ h). Qed.

(* ---- the accumulator built by the forward half of a return *)

Fixpoint acc_stack (rv : list bool) : list nat :=
  match rv with
  | [] => [0]
  | true :: r => bump (bump (acc_stack r))
  | false :: r => 0 :: acc_stack r
  end.

Lemma acc_zeros n rv : acc_stack (zeros n ++ rv) = repeat 0 n ++ acc_stack rv.
Proof. induction n; cbn; congruence. Qed.

Lemma acc_cons rv : exists h t, acc_stack rv = h :: t.
Proof.
  induction rv as [|[] rv (h & t & e)]; cbn.
  - eauto.
  - rewrite e. cbn. eauto.
  - eauto.
Qed.

Lemma acc_ones n rv h t :
  acc_stack rv = h :: t -> acc_stack (ones n ++ rv) = 2 * n + h :: t.
Proof.
  intro e. induction n as [|n IH]; cbn [repeat app acc_stack]; [exact e|].
  rewrite IH. cbn [bump]. f_equal. lia.
Qed.

Lemma split_ones rv :
  exists v rest, rv = ones v ++ rest /\ (rest = [] \/ exists r, rest = false :: r).
Proof.
  induction rv as [|[] rv (v & rest & -> & h)].
  - exists 0, (@nil bool). auto.
  - exists (S v), rest. auto.
  - exists 0, (false :: ones v ++ rest). eauto.
Qed.

(* [jf p rv a] puts the parity word of [0 :: rev rv], ending with parity [p],
   in front of [a]. *)
Fixpoint jf (p : bool) (rv a : list bool) : list bool :=
  match rv with
  | [] => negb p :: a
  | x :: r => let q := if x then p else negb p in jf q r (q :: a)
  end.

Definition par (p : bool) (u : list bool) :=
  fold_right (fun (x q : bool) => if x then q else negb q) p u.

Fixpoint jw (p : bool) (u : list bool) : list bool :=
  match u with [] => [] | x :: t => par p (x :: t) :: jw p t end.

Fixpoint emit (m : bool) (u : list bool) : list bool :=
  match u with [] => [] | x :: t => m :: emit (if x then m else negb m) t end.

Definition emit_end (m : bool) (u : list bool) :=
  fold_left (fun (q x : bool) => if x then q else negb q) u m.

Lemma par_app p u v : par p (u ++ v) = par (par p v) u.
Proof. apply fold_right_app. Qed.

Lemma jw_app p u v : jw p (u ++ v) = jw (par p v) u ++ jw p v.
Proof.
  induction u as [|x u IH]; cbn [app jw]; [reflexivity|].
  rewrite IH. cbn [app]. f_equal. apply (par_app p (x :: u) v).
Qed.

Lemma jw_emit p u : jw p u = emit (par p u) u /\ emit_end (par p u) u = p.
Proof.
  induction u as [|x u [IH1 IH2]]; [easy|].
  assert (e : (if x then par p (x :: u) else negb (par p (x :: u))) = par p u).
  { unfold par. cbn [fold_right]. destruct x; [reflexivity|apply Bool.negb_involutive]. }
  split.
  - cbn [jw emit]. rewrite e, IH1. reflexivity.
  - unfold emit_end. cbn [fold_left]. rewrite e. exact IH2.
Qed.

Lemma jf_spec rv : forall p a,
  jf p rv a = negb (par p (rev rv)) :: jw p (rev rv) ++ a.
Proof.
  induction rv as [|x r IH]; intros p a; cbn [jf rev]; [reflexivity|].
  rewrite IH, par_app, jw_app, <- app_assoc.
  destruct x; reflexivity.
Qed.

Lemma jf_ones n : forall p r a, jf p (ones n ++ r) a = jf p r (repeat p n ++ a).
Proof.
  induction n as [|n IH]; intros p r a; cbn [repeat app jf]; [reflexivity|].
  rewrite IH, repeat_snoc. reflexivity.
Qed.

(* ---- the words [q] with [q] in 1(0|11)* *)

Inductive Alt : list bool -> Prop :=
  | Alt1 d : Alt (true :: zeros d)
  | Altc d q : Alt q -> Alt (true :: zeros d ++ true :: q).

Lemma Alt_head q : Alt q -> exists t, q = true :: t.
Proof. intros []; eauto. Qed.

Lemma Alt_snoc0 q : Alt q -> Alt (q ++ [false]).
Proof.
  induction 1 as [d|d q h IH].
  - cbn [app]. rewrite <- repeat_cons. apply (Alt1 (S d)).
  - cbn [app]. rewrite <- app_assoc. apply Altc, IH.
Qed.

Lemma Alt_snoc11 q : Alt q -> Alt (q ++ [true; true]).
Proof.
  induction 1 as [d|d q h IH].
  - apply (Altc d [true]), (Alt1 0).
  - cbn [app]. rewrite <- app_assoc. apply Altc, IH.
Qed.

Lemma Alt_tail q k : Alt q -> Alt (q ++ false :: ones (2 * k)).
Proof.
  intro h. change (false :: ones (2 * k)) with ([false] ++ ones (2 * k)).
  rewrite app_assoc. apply Alt_snoc0 in h.
  revert h. generalize (q ++ [false]). clear q.
  induction k as [|k IH]; intros q h.
  - now rewrite app_nil_r.
  - replace (2 * S k) with (2 + 2 * k) by lia.
    cbn [repeat plus]. change (true :: true :: ones (2 * k)) with ([true; true] ++ ones (2 * k)).
    rewrite app_assoc. apply IH, Alt_snoc11, h.
Qed.

(* ---- the words in (0|11)* *)

Inductive Zw : list bool -> Prop :=
  | Zw0 : Zw []
  | Zwf z : Zw z -> Zw (false :: z)
  | Zwt z : Zw z -> Zw (true :: true :: z).

Definition stop (s : list bool) :=
  s = [] \/ s = [true] \/ exists t, s = true :: false :: t.

Lemma Zw_decompose t : exists z s, t = z ++ s /\ Zw z /\ stop s.
Proof.
  remember (length t) as n eqn:e. assert (le : length t <= n) by lia. clear e.
  revert t le. induction n as [|n IH]; intros t le.
  - destruct t; [|cbn in le; lia]. exists (@nil bool), (@nil bool). unfold stop. repeat split; auto using Zw0.
  - destruct t as [|[] t].
    + exists (@nil bool), (@nil bool). unfold stop. repeat split; auto using Zw0.
    + destruct t as [|[] t].
      * exists (@nil bool), [true]. unfold stop. repeat split; auto using Zw0.
      * destruct (IH t) as (z & s & -> & hz & hs); [cbn in le; lia|].
        exists (true :: true :: z), s. auto using Zwt.
      * exists (@nil bool), (true :: false :: t). unfold stop. repeat split; eauto using Zw0.
    + destruct (IH t) as (z & s & -> & hz & hs); [cbn in le; lia|].
      exists (false :: z), s. auto using Zwf.
Qed.

Lemma Zw_split z : Zw z ->
  (exists k, z = ones (2 * k)) \/
  (exists z1 k, Zw z1 /\ z = z1 ++ false :: ones (2 * k)).
Proof.
  induction 1 as [|z h [(k & ->)|(z1 & k & h1 & ->)]|z h [(k & ->)|(z1 & k & h1 & ->)]].
  - left. now exists 0.
  - right. exists (@nil bool), k. auto using Zw0.
  - right. exists (false :: z1), k. auto using Zwf.
  - left. exists (S k). replace (2 * S k) with (S (S (2 * k))) by lia. reflexivity.
  - right. exists (true :: true :: z1), k. auto using Zwt.
Qed.

Lemma Alt_zero t : Alt (true :: t) -> Alt (true :: false :: t).
Proof.
  intro h. remember (true :: t) as q eqn:e.
  destruct h as [d|d q h]; injection e as <-.
  - apply (Alt1 (S d)).
  - apply (Altc (S d)), h.
Qed.

Lemma Zw_Alt z : Zw z -> Alt (true :: z).
Proof.
  induction 1 as [|z h IH|z h IH].
  - apply (Alt1 0).
  - apply Alt_zero, IH.
  - apply (Altc 0 (true :: z)), IH.
Qed.

(* ---- automata *)

Record dfa := Dfa {
  dnext : PositiveMap.t (positive * positive);
  dacc : list positive;
  dstart : positive;
  dsink : positive }.

Definition table (rows : list (positive * positive)) :=
  fst (fold_left
         (fun '(m, i) row => (PositiveMap.add i row m, Pos.succ i))
         rows (PositiveMap.empty _, 1%positive)).

Definition X := Dfa (table x_rows) x_accept x_start x_sink.
Definition Y := Dfa (table y_rows) y_accept y_start y_sink.

Definition delta (a : dfa) (q : positive) (x : bool) :=
  match PositiveMap.find q (dnext a) with
  | Some (l, r) => if x then r else l
  | None => q
  end.
Definition accepting a q := existsb (Pos.eqb q) (dacc a).
Definition drun a q w := fold_left (delta a) w q.

Definition sink_ok a :=
  Pos.eqb (delta a (dsink a) false) (dsink a) &&
  Pos.eqb (delta a (dsink a) true) (dsink a) &&
  negb (accepting a (dsink a)).

Lemma sink_dead a w : sink_ok a = true -> accepting a (drun a (dsink a) w) = false.
Proof.
  unfold sink_ok. rewrite !Bool.andb_true_iff, !Pos.eqb_eq, Bool.negb_true_iff.
  intros [[h0 h1] h2].
  replace (drun a (dsink a) w) with (dsink a); [exact h2|].
  unfold drun. induction w as [|[] w IH]; cbn [fold_left];
    rewrite ?h0, ?h1; auto.
Qed.

Lemma X_sink : sink_ok X = true.
Proof. vm_compute. reflexivity. Qed.
Lemma Y_sink : sink_ok Y = true.
Proof. vm_compute. reflexivity. Qed.

(* ---- closed sets of states *)

Section Closure.
  Variables (St : Type) (eqb : St -> St -> bool) (code : St -> positive).
  Variables (next : St -> list St) (ok : St -> bool).
  Hypothesis eqb_eq : forall a b, eqb a b = true -> a = b.

  Definition member (M : PositiveMap.t St) (s : St) :=
    match PositiveMap.find (code s) M with Some t => eqb t s | None => false end.

  Definition visit (a : PositiveMap.t St * list St) (s : St) :=
    let (M, todo) := a in
    if PositiveMap.mem (code s) M then a
    else (PositiveMap.add (code s) s M, s :: todo).

  Definition turn (a : PositiveMap.t St * list St) :=
    match a with
    | (_, []) => a
    | (M, s :: todo) => fold_left visit (next s) (M, todo)
    end.

  Definition explore (n : positive) (s : St) :=
    fst (Pos.iter turn (PositiveMap.add (code s) s (PositiveMap.empty _), [s]) n).

  Definition closed (M : PositiveMap.t St) :=
    forallb (fun '(_, s) => ok s && forallb (member M) (next s))
      (PositiveMap.elements M).

  Definition check (n : positive) (s : St) :=
    let M := explore n s in member M s && closed M.

  Lemma closed_ok M : closed M = true ->
    forall s, member M s = true ->
    ok s = true /\ forall t, In t (next s) -> member M t = true.
  Proof.
    unfold closed. rewrite forallb_forall. intros h s m.
    unfold member in m.
    destruct (PositiveMap.find (code s) M) as [t|] eqn:e; [|discriminate].
    apply eqb_eq in m. subst t.
    apply PositiveMap.elements_correct in e.
    specialize (h _ e). cbn in h. apply Bool.andb_true_iff in h.
    destruct h as [h1 h2]. split; [exact h1|]. now apply forallb_forall.
  Qed.

  Lemma check_ok n s : check n s = true ->
    exists M, member M s = true /\ closed M = true.
  Proof.
    unfold check. intro h. apply Bool.andb_true_iff in h. eauto.
  Qed.
End Closure.

Arguments member {St}.
Arguments closed {St}.
Arguments check {St}.

(* ---- reading the output word with the target automaton

   For the second automaton the output starts with [100], and an odd run of [1]
   after it turns the next [0] into [11]. *)

Inductive hs := HPass | HE0 | HE1 | HNeed0 | HFail.
Definition tst := (positive * hs)%type.

Definition tstep (e : dfa) (t : tst) (x : bool) : tst :=
  let (j, h) := t in
  match h with
  | HPass => (delta e j x, HPass)
  | HE0 => if x then (delta e j true, HE1) else (delta e j false, HPass)
  | HE1 => if x then (delta e j true, HE0)
           else (delta e (delta e j true) true, HE1)
  | HNeed0 => if x then (j, HFail) else (delta e j false, HE0)
  | HFail => (j, HFail)
  end.

Definition tfinal (e : dfa) (t : tst) :=
  let (j, h) := t in
  match h with HPass | HE0 | HE1 => accepting e j | _ => false end.

Definition trun e t w := fold_left (tstep e) w t.

Definition target (o : bool) := if o then Y else X.
Definition t0 (o : bool) : tst :=
  if o then (delta Y (delta Y (dstart Y) true) false, HNeed0)
  else (delta X (delta X (dstart X) false) true, HPass).

Definition htag (h : hs) : positive :=
  match h with HPass => 1 | HE0 => 2 | HE1 => 3 | HNeed0 => 4 | HFail => 5 end.
Definition heqb a b := Pos.eqb (htag a) (htag b).
Lemma heqb_eq a b : heqb a b = true -> a = b.
Proof. destruct a, b; easy. Qed.
Definition teqb (a b : tst) := Pos.eqb (fst a) (fst b) && heqb (snd a) (snd b).
Lemma teqb_eq a b : teqb a b = true -> a = b.
Proof.
  destruct a, b. unfold teqb. cbn. rewrite Bool.andb_true_iff, Pos.eqb_eq.
  intros [-> hq]. apply heqb_eq in hq. now subst.
Qed.

Definition mix (p j tag : positive) := ((p * 32768 + j) * 64 + tag)%positive.

(* source words of the first automaton: [0 u] *)
Definition xst := (positive * tst * bool)%type.
Definition xeqb (a b : xst) :=
  let '(p, t, m) := a in let '(q, u, n) := b in
  Pos.eqb p q && teqb t u && Bool.eqb m n.
Lemma xeqb_eq a b : xeqb a b = true -> a = b.
Proof.
  destruct a as [[p t] m], b as [[q u] n]. cbn.
  rewrite !Bool.andb_true_iff, Pos.eqb_eq, Bool.eqb_true_iff.
  intros [[-> hq] ->]. apply teqb_eq in hq. now subst.
Qed.
Definition xcode (s : xst) :=
  let '(p, (j, h), m) := s in mix p j (if m then 8 + htag h else htag h).
Definition xnext (o : bool) (s : xst) : list xst :=
  let '(p, t, m) := s in
  if Pos.eqb p (dsink X) then [] else
  [(delta X p false, tstep (target o) t m, negb m);
   (delta X p true, tstep (target o) t m, m)].
Definition xok (o : bool) (s : xst) :=
  let '(p, t, m) := s in
  if accepting X p && negb m
  then tfinal (target o) (trun (target o) t [false; false])
  else true.
Definition xinit (o : bool) : xst := (delta X (dstart X) false, t0 o, negb o).

(* source words of the second automaton: [q 0 1^2k 1 0 d] with [q] in 1(0|11)* *)
Inductive ym := Y1 | Y2 | Y3.
Definition yst := (ym * positive * tst * bool)%type.
Definition ymtag (y : ym) : positive := match y with Y1 => 1 | Y2 => 2 | Y3 => 3 end.
Definition yeqb (a b : yst) :=
  let '(y, p, t, m) := a in let '(z, q, u, n) := b in
  Pos.eqb (ymtag y) (ymtag z) && Pos.eqb p q && teqb t u && Bool.eqb m n.
Lemma yeqb_eq a b : yeqb a b = true -> a = b.
Proof.
  destruct a as [[[y p] t] m], b as [[[z q] u] n]. cbn.
  rewrite !Bool.andb_true_iff, !Pos.eqb_eq, Bool.eqb_true_iff.
  intros [[[hy ->] hq] ->]. apply teqb_eq in hq. subst.
  destruct y, z; easy.
Qed.
Definition ycode (s : yst) :=
  let '(y, p, (j, h), m) := s in
  let k := (if m then 8 + htag h else htag h)%positive in
  mix p j (match y with Y1 => k | Y2 => 16 + k | Y3 => 32 + k end)%positive.
Definition ynext (o : bool) (s : yst) : list yst :=
  let '(y, p, t, m) := s in
  let e := target o in
  if Pos.eqb p (dsink Y) then [] else
  match y with
  | Y1 =>
      (Y1, delta Y p false, tstep e t m, negb m) ::
      (Y1, delta Y (delta Y p true) true, tstep e (tstep e t m) m, m) ::
      (if m
       then [(Y2, delta Y (delta Y p false) true,
              tstep e (tstep e t true) true, false)]
       else [])
  | Y2 =>
      [(Y2, delta Y (delta Y p true) true, tstep e (tstep e t true) true, false);
       (Y3, delta Y p false, tstep e t true, false)]
  | Y3 =>
      [(Y3, delta Y p false, tstep e t false, false);
       (Y3, delta Y p true, tstep e t true, false)]
  end.
Definition yok (o : bool) (s : yst) :=
  let '(y, p, t, m) := s in
  match y with
  | Y3 => if accepting Y p then tfinal (target o) t else true
  | _ => true
  end.
Definition yinit (o : bool) : yst := (Y1, delta Y (dstart Y) true, t0 o, negb o).

(* states of the second automaton after [1 (0|11)*] *)
Definition enext (p : positive) : list positive :=
  if Pos.eqb p (dsink Y) then []
  else [delta Y p false; delta Y (delta Y p true) true].
Definition eok (p : positive) :=
  negb (accepting Y p) && negb (accepting Y (delta Y p true)).
Definition einit := delta Y (dstart Y) true.

Definition fuel : positive := 200000.

Lemma xcheck_false :
  check xeqb xcode (xnext false) (xok false) fuel (xinit false) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma xcheck_true :
  check xeqb xcode (xnext true) (xok true) fuel (xinit true) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma ycheck_false :
  check yeqb ycode (ynext false) (yok false) fuel (yinit false) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma ycheck_true :
  check yeqb ycode (ynext true) (yok true) fuel (yinit true) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma echeck : check Pos.eqb (fun p => p) enext eok fuel einit = true.
Proof. vm_compute. reflexivity. Qed.

(* ---- soundness of the checks *)

Lemma xsound o : forall u m t p M,
  closed xeqb xcode (xnext o) (xok o) M = true ->
  member xeqb xcode M (p, t, m) = true ->
  accepting X (drun X p u) = true ->
  emit_end m u = false ->
  tfinal (target o) (trun (target o) t (emit m u ++ [false; false])) = true.
Proof.
  induction u as [|x u IH]; intros m t p M hc hm ha he;
    destruct (closed_ok _ _ _ _ _ xeqb_eq _ hc _ hm) as [hok hn].
  - change (accepting X p = true) in ha. change (m = false) in he. subst m. cbn [emit app]. unfold xok in hok.
    rewrite ha in hok. exact hok.
  - destruct (Pos.eqb p (dsink X)) eqn:es.
    { apply Pos.eqb_eq in es. subst p. now rewrite (sink_dead _ _ X_sink) in ha. }
    cbn [emit app]. unfold trun. cbn [fold_left].
    apply (IH _ _ (delta X p x) M hc); [|exact ha|exact he].
    apply hn. unfold xnext. rewrite es.
    destruct x; cbn [In]; auto.
Qed.

Section Ysound.
  Variables (o : bool) (M : PositiveMap.t yst).
  Hypothesis hc : closed yeqb ycode (ynext o) (yok o) M = true.
  Notation e := (target o).
  Notation In_M s := (member yeqb ycode M s = true).

  Lemma dead_Y p w : p = dsink Y -> accepting Y (drun Y p w) = true -> False.
  Proof. intros -> h. now rewrite (sink_dead _ _ Y_sink) in h. Qed.

  Lemma ysound3 : forall w p t,
    In_M (Y3, p, t, false) -> accepting Y (drun Y p w) = true ->
    tfinal e (trun e t w) = true.
  Proof.
    induction w as [|x w IH]; intros p t hm ha;
      destruct (closed_ok _ _ _ _ _ yeqb_eq _ hc _ hm) as [hok hn].
    - change (accepting Y p = true) in ha. unfold yok in hok. rewrite ha in hok. exact hok.
    - destruct (Pos.eqb p (dsink Y)) eqn:es.
      { apply Pos.eqb_eq in es. destruct (dead_Y _ _ es ha). }
      unfold trun. cbn [fold_left]. apply (IH (delta Y p x)); [|exact ha].
      apply hn. unfold ynext. rewrite es. destruct x; cbn [In]; auto.
  Qed.

  Lemma ysound2 : forall k w p t,
    In_M (Y2, p, t, false) ->
    accepting Y (drun Y p (ones (2 * k) ++ false :: w)) = true ->
    tfinal e (trun e t (ones (2 * k) ++ true :: w)) = true.
  Proof.
    induction k as [|k IH]; intros w p t hm ha;
      destruct (closed_ok _ _ _ _ _ yeqb_eq _ hc _ hm) as [_ hn];
      (destruct (Pos.eqb p (dsink Y)) eqn:es;
       [apply Pos.eqb_eq in es; destruct (dead_Y _ _ es ha)|]).
    - cbn [Nat.mul Nat.add repeat app] in *. unfold trun. cbn [fold_left].
      apply (ysound3 w (delta Y p false)); [|exact ha].
      apply hn. unfold ynext. rewrite es. cbn [In]. auto.
    - replace (2 * S k) with (S (S (2 * k))) in * by lia.
      cbn [repeat app] in *. unfold trun. cbn [fold_left].
      apply (IH w (delta Y (delta Y p true) true)); [|exact ha].
      apply hn. unfold ynext. rewrite es. cbn [In]. auto.
  Qed.

  Lemma ysound1 : forall z, Zw z -> forall m p t k w,
    In_M (Y1, p, t, m) -> emit_end m z = true ->
    accepting Y (drun Y p (z ++ false :: ones (S (2 * k)) ++ false :: w)) = true ->
    tfinal e (trun e t (emit m z ++ ones (2 * k + 3) ++ w)) = true.
  Proof.
    induction 1 as [|z h IH|z h IH]; intros m p t k w hm he ha;
      destruct (closed_ok _ _ _ _ _ yeqb_eq _ hc _ hm) as [_ hn];
      (destruct (Pos.eqb p (dsink Y)) eqn:es;
       [apply Pos.eqb_eq in es; destruct (dead_Y _ _ es ha)|]).
    - change (m = true) in he. subst m. cbn [emit app repeat] in *.
      replace (ones (2 * k + 3) ++ w) with (true :: true :: ones (2 * k) ++ true :: w)
        by (rewrite repeat_snoc; replace (2 * k + 3) with (S (S (S (2 * k)))) by lia;
            reflexivity).
      unfold trun. cbn [fold_left app].
      apply (ysound2 k w (delta Y (delta Y p false) true)); [|exact ha].
      apply hn. unfold ynext. rewrite es. cbn [In]. auto.
    - cbn [emit app]. unfold trun. cbn [fold_left].
      apply (IH (negb m) (delta Y p false)); [|exact he|exact ha].
      apply hn. unfold ynext. rewrite es. cbn [In]. auto.
    - cbn [emit app]. unfold trun. cbn [fold_left].
      apply (IH m (delta Y (delta Y p true) true)); [|exact he|exact ha].
      apply hn. unfold ynext. rewrite es. cbn [In]. auto.
  Qed.
End Ysound.

Lemma excluded z : Zw z ->
  accepting Y (drun Y einit z) = false /\
  accepting Y (drun Y einit (z ++ [true])) = false.
Proof.
  intro hz. destruct (check_ok _ _ _ _ _ _ _ echeck) as (M & hm & hc).
  assert (h : forall w, Zw w -> forall p,
    member Pos.eqb (fun q => q) M p = true ->
    accepting Y (drun Y p w) = false /\
    accepting Y (drun Y p (w ++ [true])) = false).
  { clear z hz hm.
    assert (e : forall a b : positive, Pos.eqb a b = true -> a = b)
      by (intros a b; apply Pos.eqb_eq).
    induction 1 as [|w hw IH|w hw IH]; intros p hp;
      destruct (closed_ok _ _ _ _ _ e _ hc _ hp) as [hok hn].
    - unfold eok in hok. apply Bool.andb_true_iff in hok.
      rewrite !Bool.negb_true_iff in hok. exact hok.
    - destruct (Pos.eqb p (dsink Y)) eqn:es.
      { apply Pos.eqb_eq in es. subst p. split; apply (sink_dead _ _ Y_sink). }
      apply (IH (delta Y p false)). apply hn. unfold enext. rewrite es.
      cbn [In]. auto.
    - destruct (Pos.eqb p (dsink Y)) eqn:es.
      { apply Pos.eqb_eq in es. subst p. split; apply (sink_dead _ _ Y_sink). }
      apply (IH (delta Y (delta Y p true) true)). apply hn. unfold enext. rewrite es.
      cbn [In]. auto. }
  exact (h z hz einit hm).
Qed.

(* ---- the invariant on left stacks *)

Definition Inv (w : list bool) :=
  (exists u, w = false :: u /\ block u /\
             accepting X (drun X (dstart X) w) = true) \/
  (exists t, w = true :: false :: false :: t /\
             accepting Y (drun Y (dstart Y) w) = true).

(* ---- the machine *)

Section Machine.

Variable tm : TM.
Variable cfg : mode -> list nat -> list nat -> Q * tape.
Notation "c -->* d" := (c -[tm]->* d) (at level 40).
Notation "c -->+ d" := (c -[tm]->+ d) (at level 40).

Hypothesis B_even : forall L R k,
  cfg MB (2 * k :: L) R -->+ cfg MC L (repeat 0 k ++ bump (bump R)).
Hypothesis B_odd : forall L R k,
  cfg MB (S (2 * k) :: L) R -->+ cfg MB (bump L) (repeat 0 k ++ bump (bump R)).
Hypothesis C_nil : forall R, cfg MC [] R -->+ cfg MD [] (bump R).
Hypothesis C_zero : forall L R, cfg MC (0 :: L) R -->+ cfg MB L (bump (bump R)).
Hypothesis C_succ : forall L R a, cfg MC (S a :: L) R -->+ cfg ME (a :: L) (bump R).
Hypothesis D_nil : forall L, cfg MD L [] -->+ cfg ME (bump L) [].
Hypothesis D_nil_cons : forall R d, cfg MD [] (d :: R) -->+ cfg ME [S d] R.
Hypothesis D_cons : forall L R a d,
  cfg MD (a :: L) (d :: R) -->+ cfg ME (S (S (a + d)) :: L) R.
Hypothesis E_nil : forall L, cfg ME L [] -->+ cfg MB L [0].
Hypothesis E_zero : forall L R, cfg ME L (0 :: R) -->+ cfg MD (0 :: L) R.
Hypothesis E_one : forall L R, cfg ME L (1 :: R) -->+ cfg MB (0 :: L) (bump R).
Hypothesis E_two : forall L R d, cfg ME L (S (S d) :: R) -->+ cfg ME (0 :: L) (d :: R).

Ltac go h := eapply progress_trans; [apply h|].

(* [rule] runs the local rules, to reach the first word of the invariant. *)
Definition rule (s : mode * list nat * list nat)
  : option (mode * list nat * list nat) :=
  let '(m, ls, rs) := s in
  match m with
  | MB => match ls with
          | [] => None
          | a :: L' =>
              let R' := repeat 0 (Nat.div2 a) ++ bump (bump rs) in
              Some (if Nat.odd a then (MB, bump L', R') else (MC, L', R'))
          end
  | MC => match ls with
          | [] => Some (MD, [], bump rs)
          | 0 :: L' => Some (MB, L', bump (bump rs))
          | S a :: L' => Some (ME, a :: L', bump rs)
          end
  | MD => match rs with
          | [] => Some (ME, bump ls, [])
          | d :: R' => match ls with
                       | [] => Some (ME, [S d], R')
                       | a :: L' => Some (ME, S (S (a + d)) :: L', R')
                       end
          end
  | ME => match rs with
          | [] => Some (MB, ls, [0])
          | 0 :: R' => Some (MD, 0 :: ls, R')
          | 1 :: R' => Some (MB, 0 :: ls, bump R')
          | S (S d) :: R' => Some (ME, 0 :: ls, d :: R')
          end
  end.

Definition conf (s : mode * list nat * list nat) := let '(m, ls, rs) := s in cfg m ls rs.

Lemma rule_ok s s' : rule s = Some s' -> conf s -->+ conf s'.
Proof.
  destruct s as [[m ls] rs]. destruct m; cbn [rule].
  - destruct ls as [|a ls]; [discriminate|].
    pose proof (Nat.div2_odd a) as h.
    destruct (Nat.odd a); cbn [Nat.b2n] in h; intro e; inversion e; subst s'; cbn [conf].
    + replace a with (S (2 * Nat.div2 a)) at 1 by lia. apply B_odd.
    + replace a with (2 * Nat.div2 a) at 1 by lia. apply B_even.
  - destruct ls as [|[|a] ls]; intro e; inversion e; subst s'; cbn [conf]; auto.
  - destruct rs as [|d rs]; [|destruct ls as [|a ls]];
      intro e; inversion e; subst s'; cbn [conf]; auto.
  - destruct rs as [|[|[|d]] rs]; intro e; inversion e; subst s'; cbn [conf]; auto.
Qed.

Definition turn_rule (s : option (mode * list nat * list nat)) :=
  match s with Some s => rule s | None => None end.

Lemma iter_ok n s s' :
  Pos.iter turn_rule (Some s) n = Some s' -> conf s -->* conf s'.
Proof.
  revert s'. induction n as [|n IH] using Pos.peano_ind; intros s' h.
  - apply progress_evstep, rule_ok, h.
  - rewrite Pos.iter_succ in h.
    destruct (Pos.iter turn_rule (Some s) n) as [t|]; [|discriminate].
    eapply evstep_trans; [apply IH; reflexivity|].
    apply progress_evstep, rule_ok, h.
Qed.

Definition P (w : list bool) := cfg MB (dec w) [0].

Lemma B_zeros n : forall L h t,
  cfg MB (repeat 0 (2 * n) ++ L) (h :: t) -->* cfg MB L (4 * n + h :: t).
Proof.
  induction n as [|n IH]; intros L h t; [apply evstep_refl|].
  replace (2 * S n) with (S (S (2 * n))) by lia. cbn [repeat app].
  eapply evstep_trans; [apply progress_evstep, (B_even _ _ 0)|].
  cbn [repeat app bump].
  eapply evstep_trans; [apply progress_evstep, C_zero|].
  cbn [bump].
  replace (4 * S n + h) with (4 * n + S (S (S (S h)))) by lia.
  apply IH.
Qed.

Lemma E_sub v : forall d L R,
  cfg ME L (2 * v + d :: R) -->* cfg ME (repeat 0 v ++ L) (d :: R).
Proof.
  induction v as [|v IH]; intros d L R; [apply evstep_refl|].
  replace (2 * S v + d) with (S (S (2 * v + d))) by lia.
  eapply evstep_trans; [apply progress_evstep, E_two|].
  cbn [repeat app]. rewrite <- repeat_snoc. apply IH.
Qed.

Lemma E_pair v u L R :
  cfg ME L (2 * v :: 2 * u :: R) -->+
  cfg ME (2 * S u :: repeat 0 v ++ L) R.
Proof.
  eapply evstep_progress_trans.
  { replace (2 * v) with (2 * v + 0) by lia. apply E_sub. }
  go E_zero.
  replace (2 * S u) with (S (S (0 + 2 * u))) by lia. apply D_cons.
Qed.

Lemma E_last v L :
  cfg ME L [2 * v] -->+ cfg MB (1 :: repeat 0 v ++ L) [0].
Proof.
  eapply evstep_progress_trans.
  { replace (2 * v) with (2 * v + 0) by lia. apply E_sub. }
  go E_zero. go D_nil. apply E_nil.
Qed.

Lemma dec_zeros_word u v w : block w ->
  dec (true :: zeros u ++ false :: ones v ++ w) = 2 * S u :: repeat 0 v ++ dec w /\
  block (ones v ++ w).
Proof.
  intro h.
  assert (b : block (ones v ++ w)) by (destruct v; [exact h|exact I]).
  assert (d : dec (ones v ++ w) = repeat 0 v ++ dec w).
  { clear b. induction v as [|v IH]; [reflexivity|]. cbn [repeat app].
    assert (b : block (ones v ++ w)) by (destruct v; [exact h|exact I]).
    pose proof (dec_block 0 _ b) as db. cbn [repeat app Nat.mul Nat.add] in db.
    rewrite db, IH. reflexivity. }
  split; [|exact b].
  rewrite repeat_snoc.
  change (false :: zeros u ++ ones v ++ w) with (zeros (S u) ++ ones v ++ w).
  rewrite (dec_block _ _ b), d. reflexivity.
Qed.

Lemma return_ok rv : forall w, block w ->
  cfg ME (dec w) (acc_stack rv) -->+ P (jf true rv w).
Proof.
  induction rv as [rv IH] using (well_founded_induction
    (well_founded_ltof _ (@length bool))).
  intros w hw.
  destruct (split_ones rv) as (v & rest & -> & [->|(r & ->)]).
  - rewrite (acc_ones v [] 0 [] eq_refl), Nat.add_0_r, jf_ones.
    cbn [jf negb].
    assert (b : block (ones v ++ w)) by (destruct v; [exact hw|exact I]).
    unfold P. rewrite (dec_lead _ b).
    replace (dec (ones v ++ w)) with (repeat 0 v ++ dec w); [apply E_last|].
    clear IH b. induction v as [|v IHv]; [reflexivity|]. cbn [repeat app].
    assert (b : block (ones v ++ w)) by (destruct v; [exact hw|exact I]).
    pose proof (dec_block 0 _ b) as db. cbn [repeat app Nat.mul Nat.add] in db.
    rewrite db, IHv. reflexivity.
  - rewrite jf_ones. cbn [jf].
    destruct (split_ones r) as (u & rest & -> & [->|(r' & ->)]).
    + rewrite (acc_ones v (false :: ones u ++ []) 0 (acc_stack (ones u ++ []))
                 eq_refl).
      rewrite (acc_ones u [] 0 [] eq_refl), !Nat.add_0_r, jf_ones.
      cbn [jf negb].
      destruct (dec_zeros_word u v w hw) as [d _].
      unfold P. rewrite d.
      eapply progress_trans; [apply E_pair|apply E_nil].
    + destruct (acc_cons r') as (h & t & e).
      rewrite (acc_ones v (false :: ones u ++ false :: r') 0
                 (acc_stack (ones u ++ false :: r')) eq_refl).
      rewrite (acc_ones u (false :: r') 0 (acc_stack r') eq_refl),
        !Nat.add_0_r, jf_ones.
      cbn [jf negb].
      destruct (dec_zeros_word u v w hw) as [d b].
      eapply progress_trans; [apply E_pair|].
      rewrite <- d. apply IH; [|exact I].
      unfold ltof. rewrite !length_app. cbn [length].
      rewrite !length_app. cbn [length]. lia.
Qed.

Lemma dec_top v : dec (true :: zeros (S v)) = [S (S (2 * v))].
Proof.
  rewrite <- (app_nil_r (zeros (S v))), (dec_block _ [] I).
  cbn [dec snd dec1]. f_equal. lia.
Qed.

Lemma C_return rv :
  cfg MC [] (acc_stack rv) -->+ P (jf true (false :: rv) []).
Proof.
  cbn [jf negb].
  destruct (split_ones rv) as (v & rest & -> & [->|(r & ->)]).
  - rewrite (acc_ones v [] 0 [] eq_refl), Nat.add_0_r, jf_ones.
    cbn [jf negb app].
    go C_nil. cbn [bump]. go D_nil_cons.
    unfold P. rewrite <- repeat_cons.
    change (false :: zeros v) with (zeros (S v)). rewrite dec_top. apply E_nil.
  - rewrite (acc_ones v (false :: r) 0 (acc_stack r) eq_refl), Nat.add_0_r, jf_ones.
    cbn [jf negb]. go C_nil. cbn [bump]. go D_nil_cons.
    rewrite <- repeat_cons.
    change (false :: zeros v) with (zeros (S v)).
    rewrite <- dec_top. apply return_ok. exact I.
Qed.

Lemma forward_x n : forall u, length u <= n -> block u -> forall rv,
  cfg MB (bump (dec u)) (acc_stack rv) -->+
  cfg MC [] (acc_stack (true :: rev u ++ rv)).
Proof.
  induction n as [|n IH]; intros u le hu rv.
  - destruct u; [|cbn in le; lia]. apply (B_even [] _ 0).
  - destruct u as [|[] u]; [apply (B_even [] _ 0)| |destruct hu].
    destruct (split_zeros u) as (d & t & -> & ht).
    rewrite (dec_block _ _ ht). cbn [bump]. go B_odd.
    change (repeat 0 d ++ bump (bump (acc_stack rv)))
      with (repeat 0 d ++ acc_stack (true :: rv)).
    rewrite <- acc_zeros.
    replace (true :: rev (true :: zeros d ++ t) ++ rv)
      with (true :: rev t ++ zeros d ++ true :: rv).
    + apply IH; [|exact ht].
      cbn [length] in le. rewrite length_app in le. lia.
    + cbn [rev]. rewrite rev_app_distr, rev_repeat, <- !app_assoc. reflexivity.
Qed.

Lemma rule_x u : block u ->
  P (false :: u) -->+ P (jf true (false :: true :: rev u ++ [true]) []).
Proof.
  intro hu. unfold P at 1. rewrite (dec_lead _ hu).
  go (B_odd (dec u) [0] 0). cbn [repeat app].
  change (bump (bump [0])) with (acc_stack [true]).
  eapply progress_trans; [apply (forward_x (length u) u (Nat.le_refl _) hu)|].
  apply C_return.
Qed.

Lemma forward_y q : Alt q -> forall rv t,
  cfg MB (dec (q ++ true :: t)) (acc_stack rv) -->+
  cfg MC (dec (true :: t)) (acc_stack (rev q ++ rv)).
Proof.
  induction 1 as [d|d q hq IH]; intros rv t.
  - change ((true :: zeros d) ++ true :: t) with (true :: zeros d ++ true :: t).
    rewrite (dec_block d (true :: t) I).
    replace (acc_stack (rev (true :: zeros d) ++ rv))
      with (repeat 0 d ++ bump (bump (acc_stack rv))); [apply B_even|].
    cbn [rev]. rewrite rev_repeat, <- app_assoc, acc_zeros. reflexivity.
  - assert (e : (true :: zeros d ++ true :: q) ++ true :: t =
                true :: zeros d ++ true :: q ++ true :: t)
      by (cbn [app]; now rewrite <- app_assoc).
    rewrite e, (dec_block d (true :: q ++ true :: t) I).
    assert (b : block (q ++ true :: t))
      by (destruct (Alt_head _ hq) as [w ->]; exact I).
    pose proof (dec_block 0 _ b) as db. cbn [repeat app Nat.mul Nat.add] in db.
    rewrite db. go B_even. go C_zero.
    change (bump (bump (repeat 0 d ++ bump (bump (acc_stack rv)))))
      with (bump (bump (repeat 0 d ++ acc_stack (true :: rv)))).
    rewrite <- acc_zeros.
    change (bump (bump (acc_stack (zeros d ++ true :: rv))))
      with (acc_stack (true :: zeros d ++ true :: rv)).
    replace (rev (true :: zeros d ++ true :: q) ++ rv)
      with (rev q ++ true :: zeros d ++ true :: rv); [apply IH|].
    cbn [rev]. rewrite rev_app_distr. cbn [rev].
    rewrite rev_repeat, <- !app_assoc. reflexivity.
Qed.

Lemma rule_y q k w : Alt q ->
  P (q ++ false :: ones (2 * k) ++ true :: false :: w) -->+
  P (jf true (rev q) (ones (2 * k + 3) ++ w)).
Proof.
  intro hq. unfold P at 1.
  replace (q ++ false :: ones (2 * k) ++ true :: false :: w)
    with ((q ++ false :: ones (2 * k)) ++ true :: false :: w)
    by (rewrite <- app_assoc; reflexivity).
  change [0] with (acc_stack []).
  eapply progress_trans; [apply forward_y, Alt_tail, hq|].
  rewrite app_nil_r.
  assert (r : rev (q ++ false :: ones (2 * k)) = ones (2 * k) ++ false :: rev q)
    by (rewrite rev_app_distr; cbn [rev];
        rewrite rev_repeat, <- app_assoc; reflexivity).
  rewrite r. clear r.
  destruct (split_zeros w) as (m & t & -> & ht).
  change (true :: false :: zeros m ++ t) with (true :: zeros (S m) ++ t).
  rewrite (dec_block _ _ ht).
  replace (2 * S m) with (S (S (2 * m))) by lia.
  destruct (acc_cons (rev q)) as (h & tl & e).
  rewrite (acc_ones (2 * k) (false :: rev q) 0 (acc_stack (rev q)) eq_refl).
  rewrite e, Nat.add_0_r. go C_succ. cbn [bump].
  eapply evstep_progress_trans.
  { replace (S (2 * (2 * k))) with (2 * (2 * k) + 1) by lia. apply E_sub. }
  go E_one. cbn [bump]. rewrite <- repeat_snoc.
  eapply evstep_progress_trans; [apply B_zeros|].
  go (B_even (S (2 * m) :: dec t) (4 * k + S h :: tl) 0).
  cbn [repeat app bump]. go C_succ. cbn [bump].
  replace (2 * m :: dec t) with (dec (true :: zeros m ++ t))
    by apply (dec_block _ _ ht).
  replace (S (S (S (4 * k + S h))) :: tl)
    with (acc_stack (ones (2 * k + 2) ++ rev q))
    by (rewrite (acc_ones _ _ _ _ e); f_equal; lia).
  eapply progress_evstep_trans; [apply return_ok; exact I|].
  rewrite jf_ones, repeat_snoc.
  replace (2 * k + 3) with (S (2 * k + 2)) by lia.
  apply evstep_refl.
Qed.

(* odd runs of [1] after [100] are cleared before reading the second automaton *)
Definition pre m r := true :: false :: false :: ones m ++ r.

Lemma grow k r : P (pre (2 * k + 1) (false :: r)) -->+ P (pre (2 * k + 3) r).
Proof.
  replace (pre (2 * k + 1) (false :: r))
    with ([true; false] ++ false :: ones (2 * k) ++ true :: false :: r)
    by (unfold pre; rewrite repeat_snoc; replace (2 * k + 1) with (S (2 * k)) by lia;
        reflexivity).
  exact (rule_y [true; false] k r (Alt1 1)).
Qed.

Lemma pre_snoc m r : pre m (true :: r) = pre (S m) r.
Proof. unfold pre. now rewrite repeat_snoc. Qed.

Lemma run_pass e r : forall j, trun e (j, HPass) r = (drun e j r, HPass).
Proof. induction r as [|x r IH]; intro j; [reflexivity|]. apply IH. Qed.

Lemma run_fail e r : forall j, trun e (j, HFail) r = (j, HFail).
Proof. induction r as [|x r IH]; intro j; [reflexivity|]. apply IH. Qed.

Lemma normalise r : forall j (odd : bool) n,
  tfinal Y (trun Y (j, if odd then HE1 else HE0) r) = true ->
  exists r', P (pre (2 * n + Nat.b2n odd) r) -->* P (pre (2 * n + Nat.b2n odd) r') /\
             accepting Y (drun Y j r') = true.
Proof.
  induction r as [|x r IH]; intros j odd n h.
  - exists (@nil bool). split; [apply evstep_refl|]. destruct odd; exact h.
  - destruct odd, x; unfold trun in h; cbn [fold_left tstep] in h.
    + destruct (IH (delta Y j true) false (S n) h) as (r' & p & a).
      exists (true :: r'). split; [|exact a].
      rewrite !pre_snoc. cbn [Nat.b2n] in *.
      replace (S (2 * n + 1)) with (2 * S n + 0) by lia. exact p.
    + destruct (IH (delta Y (delta Y j true) true) true (S n) h) as (r' & p & a).
      exists (true :: true :: r'). split; [|exact a].
      rewrite !pre_snoc. cbn [Nat.b2n] in *.
      eapply evstep_trans; [apply progress_evstep, grow|].
      replace (S (S (2 * n + 1))) with (2 * S n + 1) by lia.
      replace (2 * n + 3) with (2 * S n + 1) by lia. exact p.
    + destruct (IH (delta Y j true) true n h) as (r' & p & a).
      exists (true :: r'). split; [|exact a].
      rewrite !pre_snoc. cbn [Nat.b2n] in *.
      replace (S (2 * n + 0)) with (2 * n + 1) by lia. exact p.
    + fold (trun Y (delta Y j false, HPass) r) in h. rewrite run_pass in h.
      exists (false :: r). split; [apply evstep_refl|exact h].
Qed.

Lemma target_ok o r :
  tfinal (target o) (trun (target o) (t0 o) r) = true ->
  exists w, P (o :: negb o :: r) -->* P w /\ Inv w.
Proof.
  destruct o; cbn [target t0 negb]; intro h.
  - destruct r as [|[] r]; [discriminate| |].
    + unfold trun in h. cbn [fold_left tstep] in h.
      fold (trun Y (delta Y (delta Y (dstart Y) true) false, HFail) r) in h.
      rewrite run_fail in h. discriminate.
    + destruct (normalise r _ false 0 h) as (r' & p & a).
      exists (pre 0 r'). split; [exact p|].
      right. exists r'. split; [reflexivity|exact a].
  - exists (false :: true :: r). split; [apply evstep_refl|].
    left. exists (true :: r). split; [reflexivity|]. split; [exact I|].
    unfold trun in h. fold (trun X (delta X (delta X (dstart X) false) true, HPass) r) in h.
    rewrite run_pass in h. exact h.
Qed.

Lemma next_x u : block u ->
  accepting X (drun X (dstart X) (false :: u)) = true ->
  exists w, P (false :: u) -->+ P w /\ Inv w.
Proof.
  intros hu ha.
  set (m0 := par false u).
  assert (im : jf true (false :: true :: rev u ++ [true]) [] =
               negb m0 :: negb (negb m0) :: emit m0 u ++ [false; false]).
  { rewrite jf_spec, app_nil_r, Bool.negb_involutive.
    assert (r : rev (false :: true :: rev u ++ [true]) = true :: u ++ [true; false]).
    { cbn [rev]. rewrite rev_app_distr, rev_involutive. cbn [rev app].
      rewrite <- app_assoc. reflexivity. }
    rewrite r. cbn [jw].
    change (par true (true :: u ++ [true; false])) with (par true (u ++ [true; false])).
    rewrite par_app, jw_app.
    change (par true [true; false]) with false.
    change (jw true [true; false]) with [false; false].
    destruct (jw_emit false u) as [e _]. rewrite e. reflexivity. }
  assert (s : exists w, P (negb m0 :: negb (negb m0) :: emit m0 u ++ [false; false])
                        -->* P w /\ Inv w).
  { apply target_ok.
    destruct (check_ok _ _ _ _ _ _ _ (if negb m0 as o return
      check xeqb xcode (xnext o) (xok o) fuel (xinit o) = true
      then xcheck_true else xcheck_false)) as (M & hm & hc).
    unfold xinit in hm. rewrite Bool.negb_involutive in hm.
    apply (xsound _ u m0 _ _ M hc hm); [exact ha|].
    apply (jw_emit false u). }
  destruct s as (w & p & i). exists w. split; [|exact i].
  eapply progress_evstep_trans; [apply rule_x, hu|]. rewrite im. exact p.
Qed.

Lemma next_y t :
  accepting Y (drun Y (dstart Y) (true :: false :: false :: t)) = true ->
  exists w, P (true :: false :: false :: t) -->+ P w /\ Inv w.
Proof.
  intro ha.
  destruct (Zw_decompose (false :: false :: t)) as (z & s & e & hz & hs).
  rewrite e in *.
  change (drun Y (dstart Y) (true :: z ++ s)) with (drun Y einit (z ++ s)) in ha.
  destruct (excluded z hz) as [n0 n1].
  destruct hs as [->|[->|(w & ->)]].
  - rewrite app_nil_r in ha. congruence.
  - congruence.
  - destruct (Zw_split z hz) as [(k & ->)|(z1 & k & h1 & ->)].
    { destruct k as [|k]; [discriminate e|].
      replace (2 * S k) with (S (S (2 * k))) in e by lia. discriminate e. }
    set (m0 := par true z1).
    assert (word : true :: (z1 ++ false :: ones (2 * k)) ++ true :: false :: w =
                   (true :: z1) ++ false :: ones (2 * k) ++ true :: false :: w)
      by (cbn [app]; now rewrite <- app_assoc).
    assert (im : jf true (rev (true :: z1)) (ones (2 * k + 3) ++ w) =
                 negb m0 :: negb (negb m0) :: emit m0 z1 ++ ones (2 * k + 3) ++ w).
    { rewrite jf_spec, rev_involutive, Bool.negb_involutive.
      cbn [jw app].
      change (par true (true :: z1)) with m0.
      destruct (jw_emit true z1) as [g _]. rewrite g. reflexivity. }
    assert (c : exists v,
      P (negb m0 :: negb (negb m0) :: emit m0 z1 ++ ones (2 * k + 3) ++ w) -->* P v /\
      Inv v).
    { apply target_ok.
      destruct (check_ok _ _ _ _ _ _ _ (if negb m0 as o return
        check yeqb ycode (ynext o) (yok o) fuel (yinit o) = true
        then ycheck_true else ycheck_false)) as (M & hm & hc).
      unfold yinit in hm. rewrite Bool.negb_involutive in hm.
      apply (ysound1 _ M hc z1 h1 m0 _ _ k w hm).
      - apply (jw_emit true z1).
      - rewrite <- app_assoc in ha. cbn [app] in ha.
        replace (ones (S (2 * k)) ++ false :: w)
          with (ones (2 * k) ++ true :: false :: w)
          by (rewrite repeat_snoc; reflexivity).
        exact ha. }
    destruct c as (v & p & i). exists v. split; [|exact i].
    rewrite word. eapply progress_evstep_trans; [apply rule_y, Zw_Alt, h1|].
    rewrite im. exact p.
Qed.

Lemma next_word w : Inv w -> exists w', P w -->+ P w' /\ Inv w'.
Proof.
  intros [(u & -> & hu & ha)|(t & -> & ha)].
  - now apply next_x.
  - now apply next_y.
Qed.

Lemma forever w : Inv w -> ~ halts tm (P w).
Proof.
  intro h. apply progress_nonhalt with (P := fun c => exists v, c = P v /\ Inv v).
  - intros c (v & -> & i).
    destruct (next_word v i) as (v' & p & i'). eauto.
  - eauto.
Qed.

(* ---- entering the invariant *)

Definition stack_word (L : list nat) : list bool :=
  match L with
  | 1 :: t => false :: concat (map (fun e => true :: zeros (Nat.div2 e)) t)
  | _ => []
  end.

Fixpoint list_eqb (a b : list nat) :=
  match a, b with
  | [], [] => true
  | x :: a', y :: b' => Nat.eqb x y && list_eqb a' b'
  | _, _ => false
  end.
Lemma list_eqb_eq a : forall b, list_eqb a b = true -> a = b.
Proof.
  induction a as [|x a IH]; intros [|y b]; cbn; try easy.
  rewrite Bool.andb_true_iff, Nat.eqb_eq. intros [-> h]. f_equal. auto.
Qed.

Definition start_ok (n : positive) (s : mode * list nat * list nat) :=
  match Pos.iter turn_rule (Some s) n with
  | Some (MB, ls, [0]) =>
      let w := stack_word ls in
      list_eqb (dec w) ls &&
      match w with
      | false :: u =>
          match u with false :: _ => false | _ => true end &&
          accepting X (drun X (dstart X) w)
      | _ => false
      end
  | _ => false
  end.

Theorem nonhalt_from s n :
  c0 -->* conf s -> start_ok n s = true -> ~ halts tm c0.
Proof.
  intros i h. unfold start_ok in h.
  destruct (Pos.iter turn_rule (Some s) n) as [[[m ls] rs]|] eqn:e; [|discriminate].
  destruct m; try discriminate.
  destruct rs as [|[|] [|]]; try discriminate.
  cbv zeta in h. apply Bool.andb_true_iff in h. destruct h as [hd hw].
  apply list_eqb_eq in hd.
  eapply multistep_nonhalt; [eapply evstep_trans; [exact i|exact (iter_ok _ _ _ e)]|].
  cbn [conf]. rewrite <- hd. apply forever.
  destruct (stack_word ls) as [|[] u]; try discriminate.
  apply Bool.andb_true_iff in hw. destruct hw as [b a].
  left. exists u. split; [reflexivity|]. split; [|exact a].
  destruct u as [|[] u]; easy.
Qed.

End Machine.
End StackLadder.
