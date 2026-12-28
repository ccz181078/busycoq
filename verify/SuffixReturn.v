(* BB(6), bbchallenge ID 151599, representative 403 of the 2026-12-25 list.
   A suffix of the active word suffices for an entire positive return.
   The rest of the word and any extra reserve blocks are arbitrary.
   Both finite runs are checked here, starting on the blank tape.

   Based on the argument and Lean reduction at
   https://github.com/BGGBacioiuC/bb6-151599-returns/tree/26e6bc8/loop
   and the earlier region analysis in busy-beaver-explorer PR #692.
   Developed with AI assistance. *)
From BusyCoq Require Import Individual62.
From Coq Require Import String List NArith Lia.
Import ListNotations.
Close Scope sym.
Local Open Scope nat_scope.

Module M151599.
Definition tm := Eval compute in
  (TM_from_str "1RB1RE_1RC0LD_1LB---_1RA1LD_1RA0RF_1RE0LC").

(* The nearest bit is first. A bit b represents the pair b1 in tape
   order. There are also two fixed pairs 11 at the far left. *)
Definition bits := list bool.
Fixpoint behind (x : bits) : side :=
  match x with
  | [] => S1 >> S1 >> S1 >> 0inf%sym
  | h :: t => (if h then S1 else S0) >> S1 >> behind t
  end.
Definition incoming q x (r : side) := (q : state) ;; behind x {{S1}} r.
Definition outgoing q x (r : side) := (S1 >> behind x) {{(q : state)}}> r.
Definition edge x := outgoing E x 0inf%sym.

(* A visit scans into the left word and comes out with the arbitrary
   right side restored. *)
Definition visit q p x y :=
  forall r, incoming q x r -[tm]->+ outgoing p y r.
Definition DE := visit D E.
Definition DB := visit D B.
Definition BE := visit B E.
Definition BB := visit B B.

Ltac raw count :=
  let k := eval compute in (Nat.pred count) in
  apply multistep_progress with (n:=k);
  apply multistep_c_spec; reflexivity.

Lemma seed : c0 -[tm]->+ edge [].
Proof. raw 9. Qed.

Lemma lowD x : DE (false :: x) (true :: x).
Proof. intro r. raw 3. Qed.

Lemma lowB x : BB (false :: x) (true :: x).
Proof. intro r. raw 3. Qed.

Lemma firstD : DE [] [true].
Proof. intro r. raw 17. Qed.

Lemma firstB : BE [true] [false; true].
Proof. intro r. raw 21. Qed.

(* Insert n ordinary steps followed by a previously justified visit. *)
Ltac call_visit n h r :=
  eapply progress_trans; [ | eapply progress_trans; [exact (h r) | ] ];
  [raw n | ].

Lemma backB x y (a : DE x y) : BE (true :: x) (false :: y).
Proof.
  intro r. call_visit 2 a (S1 >> S0 >> r). raw 2.
Qed.

Lemma backDE x u y (a : DB x u) (b : DE u y) :
  DE (true :: x) (true :: y).
Proof.
  intro r. call_visit 2 a (S1 >> S1 >> r).
  call_visit 1 b (S0 >> S1 >> r). raw 2.
Qed.

Lemma backBB x u y (a : DB x u) (b : DE u y) :
  BB (true :: x) (true :: y).
Proof.
  intro r. call_visit 2 a (S1 >> S0 >> r).
  call_visit 1 b (S0 >> S0 >> r). raw 2.
Qed.

Lemma back02 x u y (a : DE x u) (b : BE u y) :
  DE (true :: x) (false :: y).
Proof.
  intro r. call_visit 2 a (S1 >> S1 >> r).
  call_visit 3 b (S1 >> S0 >> r). raw 2.
Qed.

Lemma back030 x u v y (a : DE x u) (b : BB u v) (c : DE v y) :
  DB (true :: x) (true :: y).
Proof.
  intro r. call_visit 2 a (S1 >> S1 >> r).
  call_visit 3 b (S1 >> S0 >> r).
  call_visit 1 c (S0 >> S0 >> r). raw 2.
Qed.

Lemma back0310 x u v w y (a : DE x u) (b : BB u v) (c : DB v w) (d : DE w y) :
  DE (true :: x) (true :: y).
Proof.
  intro r. call_visit 2 a (S1 >> S1 >> r).
  call_visit 3 b (S1 >> S0 >> r).
  call_visit 1 c (S0 >> S0 >> r).
  call_visit 3 d (S0 >> S1 >> r). raw 2.
Qed.

(* Interfaces for the two recursive queries below. From a D visit
   (read) there can be an immediate exit to E, or a pathC. The second
   query (ask) produces one of pathB, pathG or pathE. These are only
   sufficient conditions. We do not assume that any query terminates. *)
Definition pathB x y := exists u, DE x u /\ BE u (false :: y).
Definition pathC x y := exists u, DB x u /\ DE u (false :: false :: y).
Definition pathG x y := pathC x y \/ exists u v, DE x u /\ BB u v /\ pathC v y.
Definition pathE x y := exists u v w, DE x u /\ BB u v /\ DE v w /\ pathB w y.

Lemma b0 {x y} (a : DE x y) : pathB (false :: x) y.
Proof. exists (true :: x). split; [apply lowD | exact (backB _ _ a)]. Qed.

Lemma a1b {x y} (b : pathB x y) : DE (true :: x) (false :: false :: y).
Proof. destruct b as [u [p q]]. exact (back02 _ _ _ p q). Qed.

Lemma a1g {x y} (g : pathG x y) : DE (true :: x) (true :: false :: false :: y).
Proof.
  destruct g as [[u [p q]]|[u [v [p [q [w [h i]]]]]]].
  - exact (backDE _ _ _ p q).
  - exact (back0310 _ _ _ _ _ p q h i).
Qed.

Lemma c1 {x y} (e : pathE x y) : pathC (true :: x) y.
Proof.
  destruct e as [u [v [w [p [q [h [z [i j]]]]]]]].
  eexists. split; [exact (back030 _ _ _ _ p q h) | exact (back02 _ _ _ i j)].
Qed.

Lemma e0 {x y} (c : pathC x y) : pathE (false :: x) (true :: true :: y).
Proof.
  destruct c as [u [p q]].
  do 3 eexists. split; [apply lowD|].
  split; [exact (backBB _ _ _ p q)|].
  split; [exact (a1b (b0 (lowD y))) | exact (b0 (lowD (true :: y)))].
Qed.

Lemma b1 {x y} (g : pathG x y) : pathB (true :: x) (true :: false :: y).
Proof.
  eexists. split; [exact (a1g g) | exact (backB _ _ (lowD _))].
Qed.

Lemma g1e {x y} (e : pathE x y) : pathG (true :: x) y.
Proof. left. exact (c1 e). Qed.

Lemma g1b {x y z} (b : pathB x y) (c : pathC y z) :
  pathG (true :: x) (true :: true :: z).
Proof.
  right. do 2 eexists. split; [exact (a1b b)|].
  split; [apply lowB | exact (c1 (e0 c))].
Qed.

Lemma e1 {x y z} (b : pathB x y) (a : DE y z) : pathE (true :: x) (true :: z).
Proof.
  do 3 eexists. split; [exact (a1b b)|].
  split; [apply lowB|].
  split; [exact (a1b (b0 a)) | exact (b0 (lowD _))].
Qed.

(* One round starts and ends with E just beyond the word. *)
Definition round (x y : bits) := exists u, DE (true :: x) u /\ y = true :: u.

Lemma round_progress x y (h : round x y) : edge x -[tm]->+ edge y.
Proof.
  destruct h as [u [a ->]].
  call_visit 5 a (S0 >> S1 >> 0inf%sym). raw 2.
Qed.

(* A reserve block is 0011 in tape order. The same number of blocks
   can be added to both ends of a round. *)
Definition block (x : bits) := true :: true :: false :: false :: x.
Fixpoint blocks (n : nat) (x : bits) :=
  match n with
  | 0 => x
  | S k => block (blocks k x)
  end.

Lemma lift_block {x y} (h : round x y) : round (block x) (block y).
Proof.
  destruct h as [u [a ->]].
  eexists. split; [exact (a1g (g1e (e1 (b0 (lowD _)) a))) | reflexivity].
Qed.

Lemma lift_blocks n {x y} (h : round x y) : round (blocks n x) (blocks n y).
Proof. induction n; [exact h|apply lift_block; assumption]. Qed.

Lemma round_keep {x y} (b : pathB x y) :
  round x (true :: false :: false :: y).
Proof. eexists. split; [exact (a1b b) | reflexivity]. Qed.

Lemma round_gain {x y} (g : pathG x y) : round x (block y).
Proof. eexists. split; [exact (a1g g) | reflexivity]. Qed.

Lemma round_spend {x y} (e : pathE x y) :
  round (block x) (true :: false :: false :: true :: false :: true :: true :: y).
Proof.
  eexists. split; [exact (a1b (b1 (g1b (b0 (lowD _)) (c1 e)))) | reflexivity].
Qed.

(* Executable queries. Ground is the known beginning of the word.
   Hole stands for an arbitrary uninspected higher prefix. Encountering
   it, or exhausting the recursion bound, makes the whole check fail. *)
Inductive word :=
| Ground
| Hole
| Lo (w : word)
| Hi (w : word).

Inductive rd := Ra (w : word) | Rc (w : word) | Rfail.
Inductive qu := Qb (w : word) | Qg (w : word) | Qe (w : word) | Qfail.

Fixpoint read (f : nat) (w : word) : rd :=
  match f with
  | 0 => Rfail
  | S k =>
    match w with
    | Ground => Ra (Hi Ground)
    | Hole => Rfail
    | Lo x => Ra (Hi x)
    | Hi x =>
      match ask k x with
      | Qb y => Ra (Lo (Lo y))
      | Qg y => Ra (Hi (Lo (Lo y)))
      | Qe y => Rc y
      | Qfail => Rfail
      end
    end
  end
with ask (f : nat) (w : word) : qu :=
  match f with
  | 0 => Qfail
  | S k =>
    match w with
    | Ground => Qb (Hi Ground)
    | Hole => Qfail
    | Lo x =>
      match read k x with
      | Ra y => Qb y
      | Rc y => Qe (Hi (Hi y))
      | Rfail => Qfail
      end
    | Hi x =>
      match ask k x with
      | Qe y => Qg y
      | Qg y => Qb (Hi (Lo y))
      | Qb y =>
        match read k y with
        | Ra z => Qe (Hi z)
        | Rc z => Qg (Hi (Hi z))
        | Rfail => Qfail
        end
      | Qfail => Qfail
      end
    end
  end.

Fixpoint plug (w : word) (t : bits) : bits :=
  match w with
  | Ground => []
  | Hole => t
  | Lo x => false :: plug x t
  | Hi x => true :: plug x t
  end.

Definition read_spec x t (r : rd) : Prop :=
  match r with
  | Ra y => DE x (plug y t)
  | Rc y => pathC x (plug y t)
  | Rfail => True
  end.

Definition ask_spec x t (q : qu) : Prop :=
  match q with
  | Qb y => pathB x (plug y t)
  | Qg y => pathG x (plug y t)
  | Qe y => pathE x (plug y t)
  | Qfail => True
  end.

Lemma queries_sound f t :
  (forall w, read_spec (plug w t) t (read f w)) /\
  (forall w, ask_spec (plug w t) t (ask f w)).
Proof.
  induction f as [|k [IHr IHq]].
  - split; intro; exact I.
  - split; intros [| |x|x]; cbn [read ask plug].
    + exact firstD.
    + exact I.
    + apply lowD.
    + specialize (IHq x). destruct (ask k x).
      * exact (a1b IHq).
      * exact (a1g IHq).
      * exact (c1 IHq).
      * exact I.
    + exists [true]. split; [exact firstD | exact firstB].
    + exact I.
    + specialize (IHr x). destruct (read k x).
      * exact (b0 IHr).
      * exact (e0 IHr).
      * exact I.
    + specialize (IHq x). destruct (ask k x) as [y|y|y|].
      * specialize (IHr y). destruct (read k y).
        -- exact (e1 IHq IHr).
        -- exact (g1b IHq IHr).
        -- exact I.
      * exact (b1 IHq).
      * exact (g1e IHq).
      * exact I.
Qed.

Inductive outcome := Done (w : word) (m : N) | Fail.
Definition depth := 128 * 64.

Definition advance (fuel : nat) (w : word) (m : N) : outcome :=
  match ask fuel w with
  | Qb y => Done (Hi (Lo (Lo y))) m
  | Qg y => Done y (N.succ m)
  | Qe y =>
    match m with
    | N0 => Fail
    | Npos _ => Done (Hi (Lo (Lo (Hi (Lo (Hi (Hi y))))))) (N.pred m)
    end
  | Qfail => Fail
  end.

(* The stored reserve is only a lower bound. Success means positive
   progress for every compatible configuration, including all possible
   fillings of the hole. No equality of the entire tape is needed. *)
Definition covers (w : word) (m : N) (c : state * tape) :=
  exists t k, (m <= N.of_nat k)%N /\ c = edge (blocks k (plug w t)).

Definition sound (fn : word -> N -> outcome) :=
  forall w m u n, fn w m = Done u n ->
  forall c, covers w m c -> exists d, c -[tm]->+ d /\ covers u n d.

Lemma lift_succ k x : blocks (S k) x = blocks k (block x).
Proof. induction k; [reflexivity|exact (f_equal block IHk)]. Qed.

Lemma advance_sound fuel : sound (advance fuel).
Proof.
  intros w m u n run c [t [k [enough ->]]].
  pose proof (proj2 (queries_sound fuel t) w) as q.
  unfold advance in run.
  destruct (ask fuel w) as [y|y|y|]; try discriminate.
  - inversion run; subst u n.
    eexists. split.
    + exact (round_progress _ _ (lift_blocks k (round_keep q))).
    + exists t,k. auto.
  - inversion run; subst u n.
    eexists. split.
    + exact (round_progress _ _ (lift_blocks k (round_gain q))).
    + exists t,(S k). split; [lia | now rewrite lift_succ].
  - destruct m as [|p]; [discriminate|].
    destruct k as [|k]; [lia|].
    inversion run; subst u n.
    rewrite lift_succ.
    eexists. split.
    + exact (round_progress _ _ (lift_blocks k (round_spend q))).
    + exists t,k. split; [lia | reflexivity].
Qed.

Definition move := advance depth.
Lemma move_sound : sound move.
Proof. apply advance_sound. Qed.

(* Forgetting digits at any time only enlarges the set of compatible
   tapes. This keeps both the stack and the memory used in the VM small. *)
Fixpoint clip (len : nat) (w : word) : word :=
  match len with
  | 0 => Hole
  | S k =>
    match w with
    | Ground => Ground
    | Hole => Hole
    | Lo x => Lo (clip k x)
    | Hi x => Hi (clip k x)
    end
  end.

Lemma clip_spec k w t : exists u, plug w t = plug (clip k w) u.
Proof.
  revert w. induction k as [|k IH]; intro w.
  - exists (plug w t). reflexivity.
  - destruct w as [| |x|x].
    + exists t. reflexivity.
    + exists t. reflexivity.
    + destruct (IH x) as [u h]. exists u. cbn. now rewrite h.
    + destruct (IH x) as [u h]. exists u. cbn. now rewrite h.
Qed.

Lemma weaken k w m n c :
  (n <= m)%N -> covers w m c -> covers (clip k w) n c.
Proof.
  intros le [t [i [enough ->]]]. destruct (clip_spec k w t) as [u h].
  exists u,i. split; [eapply N.le_trans; eassumption | now rewrite h].
Qed.

Definition trim (k : nat) (fn : word -> N -> outcome) (w : word) (m : N) :=
  match fn w m with
  | Done x n => Done (clip k x) n
  | Fail => Fail
  end.

Lemma trim_sound k fn : sound fn -> sound (trim k fn).
Proof.
  intros h w m y n run c in_c. unfold trim in run.
  destruct (fn w m) as [x i|] eqn:a; [|discriminate].
  inversion run; subst y n.
  destruct (h _ _ _ _ a c in_c) as [d [p v]].
  exists d. split; [exact p | exact (weaken k x i i d (N.le_refl i) v)].
Qed.

(* Run fn exactly k times followed by one call of last. *)
Fixpoint chain (fn last : word -> N -> outcome) (k : nat) (w : word) (m : N) :=
  match k with
  | 0 => last w m
  | S i =>
    match fn w m with
    | Done y n => chain fn last i y n
    | Fail => Fail
    end
  end.

Lemma chain_sound fn last k : sound fn -> sound last -> sound (chain fn last k).
Proof.
  intros a b. induction k as [|k IH].
  - exact b.
  - intros w m y n run c in_c. cbn [chain] in run.
    destruct (fn w m) as [x i|] eqn:h; [|discriminate].
    destruct (a _ _ _ _ h c in_c) as [d [p v]].
    destruct (IH _ _ _ _ run d v) as [e [q u]].
    exists e. split; [eapply progress_trans; eassumption | exact u].
Qed.

(* Each full chunk has 4,096 moves. The final batch has k+1 moves.
   At every chunk boundary retain at most 8,192 active bits. *)
Definition batch := chain move move.
Definition replay chunks k :=
  chain (trim depth (batch 4095)) (batch k) chunks.

Lemma batch_sound k : sound (batch k).
Proof. apply chain_sound; exact move_sound. Qed.

Lemma replay_sound chunks k : sound (replay chunks k).
Proof. apply chain_sound; [apply trim_sound|]; apply batch_sound. Qed.

Fixpoint equal (w v : word) : bool :=
  match w, v with
  | Ground, Ground | Hole, Hole => true
  | Lo x, Lo y | Hi x, Hi y => equal x y
  | _, _ => false
  end.

Lemma equal_sound a b : equal a b = true -> a = b.
Proof.
  revert b. induction a; destruct b; cbn; intro h; try discriminate;
    try reflexivity; f_equal; auto.
Qed.

(* Check the initial reserve, then discard all but three blocks and
   the chosen suffix. The second run must recover that very suffix,
   with 4,066,556 more blocks. *)
Definition check (start pass : word -> N -> outcome) (width : nat) : bool :=
  match start Ground 0%N with
  | Done w n =>
    let s := clip width w in
    match pass s 3%N with
    | Done y m => (N.eqb n 2940422 && N.eqb m 4066559 && equal (clip width y) s)%bool
    | Fail => false
    end
  | Fail => false
  end.

Lemma check_sound start pass width :
  sound start -> sound pass -> check start pass width = true -> ~ halts tm c0.
Proof.
  intros a b test. unfold check in test.
  destruct (start Ground 0%N) as [w n|] eqn:init; [|discriminate].
  set (s := clip width w) in *.
  destruct (pass s 3%N) as [v m|] eqn:loop; [|discriminate].
  apply Bool.andb_true_iff in test as [counts same].
  apply Bool.andb_true_iff in counts as [hn hm].
  apply N.eqb_eq in hn. apply N.eqb_eq in hm. subst n m.
  apply equal_sound in same.
  assert (initial : covers Ground 0 (edge [])).
  { exists ([] : bits),0. split; [apply N.le_refl | reflexivity]. }
  destruct (a _ _ _ _ init _ initial) as [d [adv out]].
  eapply multistep_nonhalt; [apply progress_evstep; exact seed|].
  eapply multistep_nonhalt; [apply progress_evstep; exact adv|].
  apply progress_nonhalt with (P:=covers s 3).
  - intros c h.
    destruct (b _ _ _ _ loop c h) as [e [p u]].
    exists e. split; [|exact p].
    rewrite <- same. eapply weaken; [|exact u]. now compute.
  - unfold s. eapply weaken; [|exact out]. now compute.
Qed.

(* 2,463 * 4,096 + 2,543 = 10,090,991 rounds from blank.
   3,410 * 4,096 + 2,299 = 13,969,659 rounds from the suffix. *)
Definition certificate :=
  check (replay 2463 2542) (replay 3410 2298) 3000.

Lemma criterion : certificate = true -> ~ halts tm c0.
Proof. exact (check_sound _ _ 3000 (replay_sound 2463 2542) (replay_sound 3410 2298)). Qed.

Theorem nonhalt : ~ halts tm c0.
Proof. apply criterion. vm_compute. reflexivity. Qed.

End M151599.

Print Assumptions M151599.nonhalt.
