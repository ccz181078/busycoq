(* BB6 #151599. Based on BGGBacioiuC's suffix-return proof, BusyCoq PR #166. *)
From BusyCoq Require Import Individual62.
From Coq Require Import String NArith Lia.
Close Scope sym.
Local Open Scope nat_scope.
Module M151599.

Definition tm := Eval compute in
  (TM_from_str "1RB1RE_1RC0LD_1LB---_1RA1LD_1RA0RF_1RE0LC").

(* Nearest pair first: Lo/Hi encode 01/11 in tape order. Base is the
   initial left boundary; Hole stands for any unexamined continuation. *)
Inductive word := Base | Hole | Lo (x : word) | Hi (x : word).
Scheme Equality for word.
Fixpoint tape_of (x : word) : side :=
  match x with
  | Lo u => S0 >> S1 >> tape_of u
  | Hi u => S1 >> S1 >> tape_of u
  | _ => S1 >> S1 >> S1 >> 0inf%sym
  end.
Definition edge x := (S1 >> tape_of x) {{E}}> 0inf%sym.

(* One visit enters in D with 1x and exits in p with y, restoring r. *)
Definition V p x y := forall r : side,
  D ;; tape_of (Hi x) {{S1}} r -[tm]->+ (S1 >> tape_of y) {{(p : state)}}> r.
Ltac raw count :=
  let k := eval compute in (Nat.pred count) in
  apply multistep_progress with (n:=k); apply multistep_c_spec; reflexivity.
Ltac visit n h :=
  eapply progress_trans; [raw n | eapply progress_trans; [apply h | ]].

(* Keep, Gain and Spend denote E:00y, E:100y and B:100y respectively.
   A second query on 0y is needed only after Keep under a high bit. *)
Inductive reply := Keep (x : word) | Gain (x : word) | Spend (x : word) | Unknown.
Fixpoint ask (n : nat) (w : word) : reply :=
  match n, w with
  | S _, Base | S _, Lo Base => Keep (Hi Base)
  | S _, Lo (Lo x) => Keep (Hi x)
  | S k, Lo (Hi x) =>
    match ask k x with
    | Keep y => Keep (Lo (Lo y)) | Gain y => Keep (Hi (Lo (Lo y)))
    | Spend y => Spend (Hi (Hi y)) | Unknown => Unknown end
  | S k, Hi x =>
    match ask k x with
    | Spend y => Gain (Hi y) | Gain y => Keep (Hi (Lo y)) | Unknown => Unknown
    | Keep y => match ask k (Lo y) with
              | Keep z => Spend z | Spend z => Gain (Hi z) | _ => Unknown end
    end
  | _, _ => Unknown end.

Fixpoint fill (w t : word) :=
  match w with
  | Base => Base | Hole => t | Lo x => Lo (fill x t) | Hi x => Hi (fill x t) end.

Definition spec x a t :=
  match a with
  | Keep y => V E x (Lo (Lo (fill y t)))
  | Gain y => V E x (Hi (Lo (Lo (fill y t))))
  | Spend y => V B x (Hi (Lo (Lo (fill y t))))
  | Unknown => True end.
Lemma query n t : forall x, spec (fill x t) (ask n x) t.
Proof.
  induction n as [|k ih]; [intro; exact I|].
  intros [| |[| |x|x]|x]; cbn [ask fill]; try exact I.
  - intro; raw 45.
  - intro; raw 31.
  - intro; raw 17.
  - specialize (ih x). destruct (ask k x); try exact I;
      intro; visit 10 ih; [raw 4|raw 4|raw 40].
  - pose proof (ih x) as q. destruct (ask k x) as [y|y|y|]; try exact I.
    + specialize (ih (Lo y)). destruct (ask k (Lo y)); try exact I;
        intro; visit 2 q; visit 7 ih; [raw 2|raw 22].
    + intro; visit 2 q; raw 12.
    + intro; visit 2 q; raw 20.
Qed.

(* A complete round lifts across any reserve of 1100 blocks. *)
Definition block x := Hi (Hi (Lo (Lo x))).
Fixpoint blocks (n : nat) x :=
  match n with O => x | S k => blocks k (block x) end.

Lemma lift k x y (a : V E x y) : edge (blocks k x) -[tm]->+ edge (blocks k (Hi y)).
Proof.
  revert x y a. induction k; intros x y a.
  - cbn [blocks]. visit 5 a. raw 2.
  - cbn [blocks]. unfold block. apply IHk. intro; visit 38 a; raw 26.
Qed.

Inductive result := Fail | Ok (w : word) (n : N).
Definition spent y := Hi (Lo (Lo (Hi (Lo (Hi (Hi (Hi y))))))).
Definition advance fuel w (n : N) :=
  match ask fuel w with
  | Keep y => Ok (Hi (Lo (Lo y))) n
  | Gain y => Ok y (N.succ n)
  | Spend y => match n with
            | 0%N => Fail
            | _ => Ok (spent y) (N.pred n) end
  | Unknown => Fail end.

(* The counter is a lower bound on the number of reserve blocks. *)
Definition covers w n c :=
  exists t k, (n <= N.of_nat k)%N /\ c = edge (blocks k (fill w t)).
Definition sound (f : word -> N -> result) :=
  forall w m y n, f w m = Ok y n ->
  forall c, covers w m c -> exists d, covers y n d /\ c -[tm]->+ d.

Lemma advance_ok fuel : sound (advance fuel).
Proof.
  intros w m z n h c (t&k&le&->). pose proof (query fuel t w) as q.
  unfold advance in h; destruct (ask fuel w) as [y|y|y|]; try discriminate.
  - inversion h; subst. eexists. split; [|exact (lift k _ _ q)]. exists t,k. auto.
  - inversion h; subst. eexists. split; [|exact (lift k _ _ q)].
    exists t,(S k). split; [lia | reflexivity].
  - destruct m,k; try discriminate; try lia. inversion h; subst.
    exists (edge (blocks k (spent (fill y t)))).
    split; [exists t,k; split; [lia|reflexivity]|]. cbn [blocks].
    unfold spent. apply lift. intro; visit 38 q; raw 74.
Qed.

Fixpoint clip (k : nat) (w : word) :=
  match k,w with
  | 0,_ => Hole | S i,Lo x => Lo (clip i x) | S i,Hi x => Hi (clip i x)
  | _,_ => w end.

Lemma forget k w m n c : (n <= m)%N -> covers w m c -> covers (clip k w) n c.
Proof.
  intros le (t&i&e&->).
  assert (h : exists u, fill w t = fill (clip k w) u).
  { clear e. revert w. induction k; intro w; [now exists (fill w t)|].
    destruct w; try (now exists t); destruct (IHk w) as [u h]; exists u; cbn; now rewrite h. }
  destruct h as [u h]. exists u,i. split; [lia | now rewrite h].
Qed.

Definition step (f : word -> N -> result) s :=
  match s with Fail => Fail | Ok w m => f w m end.
Definition run f k w m := Pos.iter (step f) (Ok w m) k.
Lemma run_ok f k (a : sound f) : sound (run f k).
Proof.
  induction k as [|k ih] using Pos.peano_ind; [exact a|].
  intros w m y n h c init. unfold run in h; rewrite Pos.iter_succ in h.
  destruct (Pos.iter (step f) (Ok w m) k) as [|x i] eqn:e; [discriminate|].
  destruct (ih _ _ _ _ e c init) as (d&v&p).
  destruct (a x i y n h d v) as (u&s&q).
  exists u. split; [exact s | eapply progress_trans; eassumption].
Qed.

(* Retain three blocks and the low k bits between the two runs. *)
Definition check (start loop : word -> N -> result) k :=
  match start Base 0%N with
  | Fail => false
  | Ok x n =>
    let s := clip k x in
    match loop s 3%N with
    | Fail => false
    | Ok y m => (N.leb 3 n && N.leb 3 m && word_beq (clip k y) s)%bool end
  end.
Lemma check_ok start loop k :
  sound start -> sound loop -> check start loop k = true -> ~ halts tm c0.
Proof.
  intros a b h. unfold check in h.
  destruct (start Base 0%N) as [|x n] eqn:init; [discriminate|].
  destruct (loop (clip k x) 3%N) as [|y m] eqn:pass; [discriminate|].
  rewrite !Bool.andb_true_iff, !N.leb_le in h. destruct h as [[hn hm] eq].
  apply internal_word_dec_bl in eq.
  assert (seed : covers Base 0 (edge Base)) by (exists Base,0; split; [lia | reflexivity]).
  destruct (a _ _ _ _ init _ seed) as (d&v&p).
  eapply multistep_nonhalt; [apply progress_evstep; eapply progress_trans; [|exact p]; raw 9|].
  apply progress_nonhalt with (P:=covers (clip k x) 3); [|exact (forget k _ _ _ _ hn v)].
  intros c u. destruct (b _ _ _ _ pass c u) as (z&r&t).
  exists z. split; [rewrite <- eq; exact (forget k _ _ _ _ hm r) | exact t].
Qed.

Definition move := advance (128*64).
Definition certificate := check (run move 10090991) (run move 13969659) 3000.
Lemma criterion : certificate = true -> ~ halts tm c0.
Proof.
  assert (a : sound move) by apply advance_ok.
  exact (check_ok _ _ _ (run_ok _ 10090991 a) (run_ok _ 13969659 a)).
Qed.

Theorem nonhalt : ~ halts tm c0.
Proof. apply criterion. vm_compute. reflexivity. Qed.

End M151599.
Print Assumptions M151599.nonhalt.
