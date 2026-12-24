(** * 1RB1LC_1LC1RD_1LA0LB_0RB1RE_1RF0RA_---0RC halts

    Write A(a, b) = 0^inf 1^a 0 C> 1^b 0^inf.  Blank tape reaches A(2, 9) ([start]), and A(a, b) reaches the
    next visit [op (a, b)] of Orbit.v, or halts when b = 3 ([op_step]; the rules are from the bbchallenge wiki,
    analysis by Racheline).  The orbit of [op] from (2, 9) reaches b = 3 after 79,859,656,218,974 visits
    (Orbit.v, [orbit_halts]), about 3.47*10^41 steps of the machine.

    Building: Orbit.v, then S00.v ... S15.v, then this file, with coqc -native-compiler yes -Q . BusyCoq from
    verify/.  The sixteen S files are independent and take about 130 to 250 core-hours in all (8 to 16 hours
    each); everything else takes a few minutes.

    Trust: Print Assumptions lists only the Uint63/PArray primitives of the standard library and their
    specifications; the S files end in native_cast_no_check, as in Bellv2.v.

    AI assistance: this proof was produced with the help of Claude (Anthropic). *)
From BusyCoq Require Import Individual62 ES_v3.
From BusyCoq.M_1RB1LC_1LC1RD_1LA0LB_0RB1RE_1RF0RA_HHH0RC Require Import Orbit.
From BusyCoq.M_1RB1LC_1LC1RD_1LA0LB_0RB1RE_1RF0RA_HHH0RC Require S00 S01 S02 S03 S04 S05 S06 S07 S08 S09 S10 S11 S12 S13 S14 S15.
Require Import Lia List String PeanoNat.
Import ListNotations.
Open Scope sym.
Definition tm := Eval compute in (TM_from_str "1RB1LC_1LC1RD_1LA0LB_0RB1RE_1RF0RA_---0RC"%string).
Notation "c -->* c'" := (c -[tm]->* c') (at level 40).
Notation "c -->+ c'" := (c -[tm]->+ c') (at level 40).
Definition A a b := 0inf <* [1]^^a <* [0] {{C}}> [1]^^b *> 0inf.
Definition A2 a j r := 0inf <* [1]^^a <* [0] {{C}}> [1;1]^^j *> [1]^^r *> 0inf.
Definition B l j r := 0inf <* [1]^^l {{B}}> [1;0]^^j *> [1]^^r *> 0inf.
Definition Cc l j r := 0inf <* [1]^^l <* [0] {{C}}> [0] *> [1;0]^^j *> [1]^^r *> 0inf.
Ltac u := unfold A, A2, B, Cc.

(* Pieces, by symbolic execution. B and Cc are the two inner loops; T and out lead back to a visit. *)
Lemma inB l r : A (3 + l) (5 + r) -->+ B l 3 (3 + r). Proof. u; es' l r. Qed.
Lemma stepB l j r : B (1 + l) j (4 + r) -->+ B l (1 + j) (3 + r). Proof. u; es' l j r. Qed.
Lemma A2_eq a j r : A2 a j r = A a (2 * j + r).
Proof.
  unfold A2, A. replace ([1; 1] ^^ j *> [1] ^^ r *> 0inf) with ([1] ^^ (2 * j + r) *> 0inf); [reflexivity|].
  induction j; [reflexivity|]. replace (2 * S j + r) with (S (S (2 * j + r))) by lia.
  cbn [lpow]. rewrite !Str_app_assoc, IHj. reflexivity.
Qed.
Ltac as2 j r := match goal with |- _ -->+ A ?a ?b => replace (A a b) with (A2 a j r) by (rewrite A2_eq; f_equal; lia) end.
Lemma T1 d c : B (2 + d) (3 + c) 3 -->+ A (d + 1) (2 * c + 13). Proof. as2 (c + 6)%nat 1%nat. u; es' c d. Qed.
Lemma T2 c : B 1 (3 + c) 3 -->+ A 4 (2 * c + 12). Proof. as2 (c + 6)%nat 0%nat. u; es' c. Qed.
Lemma T3 c : B 0 (3 + c) 3 -->+ A 1 (2 * c + 13). Proof. as2 (c + 6)%nat 1%nat. u; es' c. Qed.
Lemma inC j r : B 0 (2 + j) (4 + r) -->+ Cc 4 (1 + j) (3 + r). Proof. u; es' j r. Qed.
Lemma stepC l j r : Cc l (3 + j) (1 + r) -->+ Cc (4 + l) (1 + j) (1 + r). Proof. u; es' l j r. Qed.
Lemma out1 l s : Cc l 1 (3 + s) -->+ A (l + 4) (s + 2). Proof. u; es' l s. Qed.
Lemma out2 l s : Cc l 2 (4 + s) -->+ A (l + 5) (s + 4). Proof. u; es' l s. Qed.
Lemma out3 l : Cc l 2 3 -->+ A (l + 3) 9. Proof. u; es' l. Qed.
(* Visits too small for the loops. *)
Lemma s_b2 n : A (n + 4) 2 -->+ A (n + 1) 7. Proof. u; es' n. Qed.
Lemma s_ge d : A (d + 4) 4 -->+ A (d + 1) 11. Proof. u; es' d. Qed.
Lemma s_p1 : A 3 4 -->+ A 4 10. Proof. u; es'. Qed.
Lemma s_p2 : A 2 4 -->+ A 1 11. Proof. u; es'. Qed.
Lemma s_de s : A 2 (s + 5) -->+ A 8 (s + 2). Proof. u; es' s. Qed.
Lemma s_do s : A 1 (s + 5) -->+ A 5 (s + 4). Proof. u; es' s. Qed.
Lemma s_p3 : A 1 4 -->+ A 3 9. Proof. u; es'. Qed.
Lemma s_do3 s : A 3 (s + 7) -->+ A 9 (s + 4). Proof. u; es' s. Qed.
Lemma s_p33 : A 3 6 -->+ A 7 9. Proof. u; es'. Qed.
Lemma s_halt a : halts tm (A (2 + a) 3). Proof. u; es' a. Qed.
Lemma start : c0 -->* A 2 9. Proof. u. execute. Qed.

(* Chain with a lemma whose ends match up to arithmetic. *)
Ltac eq := f_equal; lia.
Ltac to H := match type of H with ?x -[_]->+ ?y => match goal with |- ?c -->+ ?d =>
  replace c with x by eq; first [replace d with y by eq; exact H | eapply progress_trans; [exact H|]] end end.

Lemma LB k : forall l r, A (3 + k + l) (5 + k + r) -->+ B l (3 + k) (3 + r).
Proof. induction k; intros l r; [apply inB|]. to (IHk (S l) (S r)). to (stepB l (3 + k) r). Qed.
Lemma LC k : forall l j r, Cc l (3 + j + 2 * k) (1 + r) -->+ Cc (4 + l + 4 * k) (1 + j) (1 + r).
Proof. induction k; intros l j r; [to (stepC l j r)|]. to (stepC l (2 + j + 2 * k) r). to (IHk (4 + l) j r). Qed.

Lemma R_ge c d : A (d + c + 5) (c + 5) -->+ A (d + 1) (2 * c + 13).
Proof. to (LB c (d + 2) 0). to (T1 d c). Qed.
Lemma R_p1 n : A (n + 4) (n + 5) -->+ A 4 (2 * n + 12).
Proof. to (LB n 1 0). to (T2 n). Qed.
Lemma R_p2 n : A (n + 3) (n + 5) -->+ A 1 (2 * n + 13).
Proof. to (LB n 0 0). to (T3 n). Qed.
Lemma R_de m s : A (2 * m + 4) (s + 2 * m + 7) -->+ A (4 * m + 12) (s + 2).
Proof. to (LB (2 * m + 1) 0 (1 + s)). to (inC (2 * m + 2) s). to (LC m 4 0 (2 + s)). to (out1 (4 * m + 8) s). Qed.
Lemma R_do m s : A (2 * m + 5) (s + 2 * m + 9) -->+ A (4 * m + 13) (s + 4).
Proof. to (LB (2 * m + 2) 0 (2 + s)). to (inC (2 * m + 3) (1 + s)). to (LC m 4 1 (3 + s)). to (out2 (4 * m + 8) s). Qed.
Lemma R_p3 m : A (2 * m + 5) (2 * m + 8) -->+ A (4 * m + 11) 9.
Proof. to (LB (2 * m + 2) 0 1). to (inC (2 * m + 3) 0). to (LC m 4 1 2). to (out3 (4 * m + 8)). Qed.

(* Visits that occur: where the rules below apply. *)
Definition dom (a b : nat) : Prop := 1 <= a /\ 2 <= b /\ (b = 2 -> 4 <= a) /\ (b = 3 -> 2 <= a).

Lemma op_step a b : dom a b ->
  match op (a, b) with Some (a', b') => dom a' b' /\ A a b -->+ A a' b' | None => halts tm (A a b) end.
Proof.
  unfold dom, op. intros (H1 & H2 & H3 & H4).
  destruct (Nat.eqb_spec b 3) as [->|]. { replace a with (2 + (a - 2)) by lia. apply s_halt. }
  destruct (Nat.eqb_spec b 2) as [->|]. { split; [lia|]. to (s_b2 (a - 4)). }
  destruct (Nat.leb_spec b a).
  { split; [lia|]. destruct (Nat.eq_dec b 4) as [->|]; [to (s_ge (a - 4))|to (R_ge (b - 5) (a - b))]. }
  destruct (Nat.eqb_spec b (a + 1)) as [->|].
  { split; [lia|]. destruct (Nat.eq_dec a 3) as [->|]; [apply s_p1|to (R_p1 (a - 4))]. }
  destruct (Nat.eqb_spec b (a + 2)) as [->|].
  { split; [lia|]. destruct (Nat.eq_dec a 2) as [->|]; [apply s_p2|to (R_p2 (a - 3))]. }
  destruct (Nat.even a) eqn:Ev.
  { apply Nat.even_spec in Ev as [m ->]. split; [lia|].
    destruct (Nat.eq_dec m 1) as [->|]; [to (s_de (b - 5))|to (R_de (m - 2) (b - 2 * m - 3))]. }
  assert (Od : Nat.Odd a) by (apply Nat.odd_spec; rewrite <- Nat.negb_even, Ev; reflexivity).
  destruct Od as [m ->]. destruct (Nat.eqb_spec b (2 * m + 1 + 3)) as [->|]; (split; [lia|]).
  - destruct m as [|[|m]]; [apply s_p3|apply s_p33|to (R_p3 m)].
  - destruct m as [|[|m]]; [to (s_do (b - 5))|to (s_do3 (b - 7))|to (R_do m (b - 2 * m - 9))].
Qed.

Lemma orbit k : forall a b, dom a b -> c0 -->* A a b -> forall a', opIter k (a, b) = Some (a', 3) -> halts tm c0.
Proof.
  induction k; intros a b D R a' H; pose proof (op_step a b D) as X; cbn [opIter] in H.
  - injection H as -> ->. exact (halts_evstep _ _ _ X R).
  - destruct (op (a, b)) as [[a1 b1]|]; [|discriminate]. destruct X as [D1 R1].
    exact (IHk a1 b1 D1 (evstep_trans _ _ _ _ R (progress_evstep _ _ _ R1)) a' H).
Qed.

Ltac nx H := match goal with i : nat |- _ => destruct i as [|i]; [exact H|] end.
Theorem halt : halts tm c0.
Proof.
  assert (S : forall i, i < 16 -> slice i = true).
  { intros i Hi. nx S00.ok. nx S01.ok. nx S02.ok. nx S03.ok. nx S04.ok. nx S05.ok. nx S06.ok. nx S07.ok.
    nx S08.ok. nx S09.ok. nx S10.ok. nx S11.ok. nx S12.ok. nx S13.ok. nx S14.ok. nx S15.ok. lia. }
  destruct (orbit_halts S) as (n & a & H). exact (orbit n 2 9 ltac:(unfold dom; lia) start a H).
Qed.

Print Assumptions halt.
