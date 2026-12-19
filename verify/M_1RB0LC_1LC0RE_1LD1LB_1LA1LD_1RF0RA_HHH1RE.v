(* BB(6) holdout 608:#133 / 797:#181: 1RB0LC_1LC0RE_1LD1LB_1LA1LD_1RF0RA_---1RE halts. *)

From Coq Require Import String Bool Lists.List PeanoNat NArith PArith ZifyNat Lia.
From BusyCoq Require Import Individual62.
Import ListNotations.

Set Default Goal Selector "!".

Definition tm : TM := TM_from_str "1RB0LC_1LC0RE_1LD1LB_1LA1LD_1RF0RA_---1RE".
Arguments tm _ : simpl never.

Module Internal.

Local Close Scope sym_scope.
Local Open Scope bool_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Local Infix "&&!" := andb (at level 40, left associativity).

Definition tm766 : TM := fun p =>
  match p with
  | (A, S0) => Some (S1, R, B)
  | (A, S1) => Some (S1, R, D)
  | (B, S0) => Some (S1, R, C)
  | (B, S1) => Some (S1, R, B)
  | (C, S0) => Some (S1, L, D)
  | (C, S1) => Some (S0, R, A)
  | (D, S0) => Some (S1, R, A)
  | (D, S1) => Some (S0, L, E)
  | (E, S0) => Some (S1, L, F)
  | (E, S1) => Some (S0, L, C)
  | (F, S0) => None
  | (F, S1) => Some (S1, L, E)
  end.

Local Notation "c -->* c'" := (c -[ tm766 ]->* c') (at level 40).

(* ========================================================================= *)
(* Preliminaries: TM Halting, Stream/Power Helpers, and Binary-N Bridge      *)
(* ========================================================================= *)

Lemma halted_halts (c : Q * tape) : halted tm766 c -> halts tm766 c.
Proof.
  intros H. exists 0, c. split; [constructor | exact H].
Qed.

Lemma ev_trans (c1 c2 c3 : Q * tape) : c1 -->* c2 -> c2 -->* c3 -> c1 -->* c3.
Proof.
  exact (@evstep_trans tm766 c1 c2 c3).
Qed.

Lemma evstep_halts (c c' : Q * tape) : c -->* c' -> halts tm766 c' -> halts tm766 c.
Proof.
  induction 1 as [c | c c1 c2 H1 _ IH]; [auto |].
  intros H2. apply IH in H2. destruct H2 as [n [ch [Hm Hh]]].
  exists (S n), ch. split; [econstructor; eauto | exact Hh].
Qed.

Lemma app_str {A : Type} (xs ys : list A) (s : Stream A) :
  (xs ++ ys) *> s = xs *> (ys *> s).
Proof.
  induction xs as [|x xs IH]; simpl; [reflexivity | rewrite IH; reflexivity].
Qed.

Lemma lpow_0 {A : Type} (u : list A) : u ^^ 0 = [].
Proof. reflexivity. Qed.

Lemma lpow_1 {A : Type} (u : list A) : u ^^ 1 = u.
Proof. simpl. apply app_nil_r. Qed.

Lemma lpow_add1 {A : Type} (u : list A) (n : nat) : u ^^ (n + 1) = u ++ u ^^ n.
Proof. replace (n + 1) with (S n) by lia. reflexivity. Qed.

Lemma str_lpow_S {A : Type} (u : list A) (n : nat) (s : Stream A) :
  (u ^^ (n + 1)) *> s = u *> ((u ^^ n) *> s).
Proof. rewrite lpow_add1, app_str. reflexivity. Qed.

Lemma lpow_add_eq {A : Type} (u : list A) (m n : nat) :
  u ^^ (m + n) = u ^^ m ++ u ^^ n.
Proof.
  induction m as [|m IH]; simpl; [reflexivity | rewrite IH, app_assoc; reflexivity].
Qed.

Lemma str_lpow_add {A : Type} (u : list A) (m n : nat) (s : Stream A) :
  (u ^^ (m + n)) *> s = (u ^^ m) *> ((u ^^ n) *> s).
Proof. rewrite lpow_add_eq, app_str. reflexivity. Qed.

Lemma pow_append_pow {A : Type} (u : list A) (m n : nat) (s : Stream A) :
  (u ^^ m) *> ((u ^^ n) *> s) = (u ^^ (m + n)) *> s.
Proof. symmetry. apply str_lpow_add. Qed.

Lemma str_lpow_comm {A : Type} (u : list A) (n : nat) (s : Stream A) :
  u *> ((u ^^ n) *> s) = (u ^^ n) *> (u *> s).
Proof.
  rewrite <- (lpow_1 u) at 1.
  rewrite pow_append_pow, Nat.add_comm, str_lpow_add, lpow_1.
  reflexivity.
Qed.

Lemma lpow_mul_eq {A : Type} (u : list A) (m n : nat) :
  (u ^^ m) ^^ n = u ^^ (m * n).
Proof.
  induction n as [|n IH]; simpl.
  - rewrite Nat.mul_0_r. reflexivity.
  - rewrite IH, <- lpow_add_eq. replace (m + m * n) with (m * S n) by lia. reflexivity.
Qed.

Lemma cons_zero_const0 : S0 >> const S0 = const S0.
Proof. rewrite <- const_unfold. reflexivity. Qed.

Lemma zeros_append_const0 (k : nat) : ([S0] ^^ k) *> const S0 = const S0.
Proof.
  induction k as [|k IH]; simpl; [reflexivity | rewrite IH, cons_zero_const0; reflexivity].
Qed.

Local Arguments lpow : simpl never.

Lemma N_eqb_eq_true (a b : N) : N.eqb a b = true -> a = b.
Proof. apply N.eqb_eq. Qed.

Lemma N_eqb_false_nat (a b : N) : N.eqb a b = false -> N.to_nat a <> N.to_nat b.
Proof. rewrite N.eqb_neq, N2Nat.inj_iff. auto. Qed.

Lemma N_leb_true_nat (a b : N) : N.leb a b = true -> N.to_nat a <= N.to_nat b.
Proof.
  rewrite N.leb_le. unfold N.le.
  rewrite N2Nat.inj_compare, <- Nat.compare_le_iff. auto.
Qed.

Lemma N_leb_false_nat (a b : N) : N.leb a b = false -> N.to_nat b < N.to_nat a.
Proof.
  rewrite N.leb_gt. unfold N.lt.
  rewrite N2Nat.inj_compare, Nat.compare_lt_iff. auto.
Qed.

Lemma N_div2_bounds (n : N) :
  2 * N.to_nat (N.div2 n) <= N.to_nat n /\ N.to_nat n <= 2 * N.to_nat (N.div2 n) + 1.
Proof.
  destruct n as [|[p|p|]]; simpl;
    try rewrite Pos2Nat.inj_xI; try rewrite Pos2Nat.inj_xO; lia.
Qed.

Lemma N_odd_true_nat (n : N) :
  N.odd n = true -> N.to_nat n = 2 * N.to_nat (N.div2 n) + 1.
Proof.
  destruct n as [|[p|p|]]; simpl; try discriminate; intros _;
    try rewrite Pos2Nat.inj_xI; lia.
Qed.

Lemma N_odd_false_nat (n : N) :
  N.odd n = false -> N.to_nat n = 2 * N.to_nat (N.div2 n).
Proof.
  destruct n as [|[p|p|]]; simpl; try discriminate; intros _;
    try rewrite Pos2Nat.inj_xO; lia.
Qed.

Lemma N_even_true_nat (n : N) :
  N.even n = true -> N.to_nat n = 2 * N.to_nat (N.div2 n).
Proof.
  destruct n as [|[p|p|]]; simpl; try discriminate; intros _;
    try rewrite Pos2Nat.inj_xO; lia.
Qed.

Lemma Nat_iter_comm {X : Type} (f : X -> X) (n : nat) (x : X) :
  f (Nat.iter n f x) = Nat.iter n f (f x).
Proof.
  induction n as [|n IH]; simpl; [reflexivity | rewrite IH; reflexivity].
Qed.

Ltac nat_norm :=
  repeat (
    rewrite N2Nat.inj_add in * ||
    rewrite N2Nat.inj_sub in * ||
    rewrite N2Nat.inj_mul in * ||
    rewrite N2Nat.inj_min in *
  );
  repeat match goal with
  | |- context [N.to_nat (Npos ?p)] => progress change (N.to_nat (Npos p)) with (Pos.to_nat p)
  | H : context [N.to_nat (Npos ?p)] |- _ => progress change (N.to_nat (Npos p)) with (Pos.to_nat p) in H
  end;
  repeat change (N.to_nat 0%N) with 0 in *;
  repeat change (Pos.to_nat 1%positive) with 1 in *;
  repeat change (Pos.to_nat 2%positive) with 2 in *;
  repeat change (Pos.to_nat 3%positive) with 3 in *;
  repeat change (Pos.to_nat 4%positive) with 4 in *;
  repeat change (Pos.to_nat 5%positive) with 5 in *;
  repeat change (0 + 1) with 1 in *.

Ltac nlia := nat_norm; lia.

(* ========================================================================= *)
(* Section 1: Modes, Binary-N Tokens, Words, and Canonical Encoding          *)
(* ========================================================================= *)

Inductive Mode : Type :=
  | mC | mB | mE | mHalt.

Inductive LTok : Type :=
  | LPair (z o c : N)
  | LMid (p c : N).

Inductive RTok : Type :=
  | RPair (z o c : N)
  | RMid (p c : N).

Definition State : Type := Mode * list LTok * list RTok.

Definition start : State := (mC, [], []).

Definition pWord (z o : nat) : list sym :=
  ([S0] ^^ z) ++ ([S1] ^^ (o + 1)).

Definition wZ : list sym := [S0; S0; S1].
Definition wT : list sym := [S0; S1; S1].

Definition wLM (p : nat) : list sym :=
  (wZ ^^ (2 * (p + 1))) ++ [S0; S1; S1; S0; S1].

Definition wRM (p : nat) : list sym :=
  (wT ^^ (2 * (p + 1) + 1)) ++ [S0; S1].

Local Arguments pWord : simpl never.
Local Arguments wLM : simpl never.
Local Arguments wRM : simpl never.

Fixpoint encL (ls : list LTok) : side :=
  match ls with
  | [] => const S0
  | LPair z o c :: ts => (pWord (N.to_nat z) (N.to_nat o) ^^ (N.to_nat c + 1)) *> encL ts
  | LMid p c :: ts => (wLM (N.to_nat p) ^^ (N.to_nat c + 1)) *> encL ts
  end.

Fixpoint encR (rs : list RTok) : side :=
  match rs with
  | [] => const S0
  | RPair z o c :: ts => (pWord (N.to_nat z) (N.to_nat o) ^^ (N.to_nat c + 1)) *> encR ts
  | RMid p c :: ts => (wRM (N.to_nat p) ^^ (N.to_nat c + 1)) *> encR ts
  end.

Definition cfgC (l r : side) : Q * tape := r {{A}}> l.
Definition cfgD (l r : side) : Q * tape := r {{B}}> l.
Definition cfgB (l r : side) : Q * tape := r <{{D}} l.
Definition cfgE (l r : side) : Q * tape := r <{{E}} l.
Definition cfgHalt (l r : side) : Q * tape := (S0 >> r) <{{F}} l.

Definition encode (s : State) : Q * tape :=
  let '(m, ls, rs) := s in
  match m with
  | mC => cfgC (encL ls) (encR rs)
  | mB => cfgB (encL ls) (encR rs)
  | mE => cfgE (encL ls) (encR rs)
  | mHalt => cfgHalt (encL ls) (encR rs)
  end.

Lemma encode_start : encode start = c0.
Proof. reflexivity. Qed.

Lemma pWord_2_0 : pWord 2 0 = wZ.
Proof. reflexivity. Qed.

Lemma pWord_1_1 : pWord 1 1 = wT.
Proof. reflexivity. Qed.

Lemma pWord_1_0 : pWord 1 0 = [S0; S1].
Proof. reflexivity. Qed.

Lemma pWord_0_0 : pWord 0 0 = [S1].
Proof. reflexivity. Qed.

Lemma pWord_0_1 : pWord 0 1 = [S1; S1].
Proof. reflexivity. Qed.

Lemma pWord_1_3 : pWord 1 3 = [S0; S1; S1; S1; S1].
Proof. reflexivity. Qed.

Lemma pWord_zero_eq (o : nat) : pWord 0 o = [S1] ^^ (o + 1).
Proof. reflexivity. Qed.

Lemma pWord_z_pos (z o : nat) : 1 <= z -> pWord z o = [S0] ++ pWord (z - 1) o.
Proof.
  intros Hz. unfold pWord.
  replace z with (1 + (z - 1)) at 1 by lia.
  rewrite lpow_add_eq, lpow_1, <- app_assoc. reflexivity.
Qed.

Lemma pWord_2_o_pos (o : nat) : 1 <= o -> pWord 2 o = wZ ++ pWord 0 (o - 1).
Proof.
  intros Ho. unfold pWord, wZ.
  replace (o + 1) with (1 + ((o - 1) + 1)) by lia.
  rewrite (lpow_add_eq [S1] 1 _), lpow_1. reflexivity.
Qed.

Lemma pWord_1_o_pos (o : nat) : 1 <= o -> pWord 1 o = [S0; S1] ++ pWord 0 (o - 1).
Proof.
  intros Ho. unfold pWord.
  replace (o + 1) with (1 + ((o - 1) + 1)) by lia.
  rewrite (lpow_add_eq [S1] 1 _), lpow_1. reflexivity.
Qed.

Lemma pWord_0_o_pos (o : nat) : 1 <= o -> pWord 0 o = [S1] ++ pWord 0 (o - 1).
Proof.
  intros Ho. unfold pWord. rewrite lpow_0; simpl app.
  replace (o + 1) with (1 + ((o - 1) + 1)) by lia.
  rewrite (lpow_add_eq [S1] 1 _), lpow_1. reflexivity.
Qed.

(* ========================================================================= *)
(* Section 2: Stack Primitives (Binary N) & Encoding Lemmas                  *)
(* ========================================================================= *)

Local Open Scope N_scope.

Definition decPairL (z o c : N) (ts : list LTok) : list LTok :=
  if N.eqb c 0 then ts else LPair z o (c - 1) :: ts.

Definition decMidL (p c : N) (ts : list LTok) : list LTok :=
  if N.eqb c 0 then ts else LMid p (c - 1) :: ts.

Definition decPairR (z o c : N) (ts : list RTok) : list RTok :=
  if N.eqb c 0 then ts else RPair z o (c - 1) :: ts.

Definition decMidR (p c : N) (ts : list RTok) : list RTok :=
  if N.eqb c 0 then ts else RMid p (c - 1) :: ts.

Definition pushLM (p k : N) (ls : list LTok) : list LTok :=
  if N.eqb k 0 then ls
  else
    let k' := k - 1 in
    match ls with
    | LMid p' c :: ts =>
      if N.eqb p p' then LMid p (c + k' + 1) :: ts
      else LMid p k' :: LMid p' c :: ts
    | ts => LMid p k' :: ts
    end.

Definition coalesceL (ls : list LTok) : list LTok :=
  match ls with
  | LPair z0 o0 ca :: LPair z1 o1 cb :: LPair z2 o2 cc :: rest =>
    if N.eqb z0 2 &&! N.eqb o0 0 &&! N.eqb z1 1 &&! N.eqb o1 1 &&!
       N.eqb cb 0 &&! N.eqb z2 1 &&! N.eqb o2 0 &&!
       N.leb 1 ca &&! N.odd ca then
      pushLM (N.div2 ca) 1 (decPairL 1 0 cc rest)
    else ls
  | _ => ls
  end.

Definition pushLPPre (z o k' : N) (ls : list LTok) : list LTok :=
  match ls with
  | LPair z' o' c :: ts =>
    if N.eqb z z' &&! N.eqb o o' then LPair z o (c + k' + 1) :: ts
    else LPair z o k' :: LPair z' o' c :: ts
  | ts => LPair z o k' :: ts
  end.

Definition pushLP (z o k : N) (ls : list LTok) : list LTok :=
  if N.eqb k 0 then ls else coalesceL (pushLPPre z o (k - 1) ls).

Definition normL (ls : list LTok) : list LTok :=
  match ls with
  | LMid p c :: ts =>
    LPair 2 0 (2 * p + 1) :: LPair 1 1 0 :: LPair 1 0 0 :: decMidL p c ts
  | _ => ls
  end.

Definition pushZerosL (k : N) (ls : list LTok) : list LTok :=
  if N.eqb k 0 then ls
  else
    match normL ls with
    | [] => []
    | LPair z o c :: ts => pushLP (z + k) o 1 (decPairL z o c ts)
    | LMid _ _ :: _ => ls
    end.

Definition pushOnesL (k : N) (ls : list LTok) : list LTok :=
  if N.eqb k 0 then ls
  else
    let k' := k - 1 in
    match ls with
    | [] => [LPair 0 k' 0]
    | LPair z o c :: ts =>
      if N.eqb z 0 then pushLP 0 (o + k' + 1) 1 (decPairL 0 o c ts)
      else LPair 0 k' 0 :: ls
    | _ => LPair 0 k' 0 :: ls
    end.

Definition push100RepL (k : N) (ls : list LTok) : list LTok :=
  if N.eqb k 0 then ls
  else pushOnesL 1 (pushLP 2 0 (k - 1) (pushZerosL 2 ls)).

Definition pushLMSem (p k : N) (ls : list LTok) : list LTok :=
  if N.eqb k 0 then ls
  else
    let k' := k - 1 in
    match ls with
    | LPair z _ _ :: _ =>
      if N.eqb z 0 then
        let cnt := 2 * p + 2 in
        let t0 := pushOnesL 1 ls in
        let t1 := pushZerosL 1 t0 in
        let t2 := pushOnesL 2 t1 in
        let t3 := pushZerosL 1 t2 in
        let first := pushLP 2 0 cnt t3 in
        pushLM p k' first
      else pushLM p k ls
    | _ => pushLM p k ls
    end.

Definition popBitL (ls : list LTok) : Sym * list LTok :=
  match normL ls with
  | [] => (S0, [])
  | LPair z o c :: ts =>
    if N.eqb z 0 then
      if N.eqb o 0 then (S1, decPairL 0 0 c ts)
      else (S1, pushLP 0 (o - 1) 1 (decPairL 0 o c ts))
    else (S0, pushLP (z - 1) o 1 (decPairL z o c ts))
  | LMid _ _ :: _ => (S0, [])
  end.

Definition pushRM (p k : N) (rs : list RTok) : list RTok :=
  if N.eqb k 0 then rs
  else
    let k' := k - 1 in
    match rs with
    | RMid p' c :: ts =>
      if N.eqb p p' then RMid p (c + k' + 1) :: ts
      else RMid p k' :: RMid p' c :: ts
    | ts => RMid p k' :: ts
    end.

Definition coalesceR (rs : list RTok) : list RTok :=
  match rs with
  | RPair z0 o0 ca :: RPair z1 o1 cb :: rest =>
    if N.eqb z0 1 &&! N.eqb o0 1 &&! N.eqb z1 1 &&! N.eqb o1 0 &&!
       N.leb 2 ca &&! N.even ca then
      pushRM (N.div2 ca - 1) 1 (decPairR 1 0 cb rest)
    else rs
  | _ => rs
  end.

Definition pushRPPre (z o k' : N) (rs : list RTok) : list RTok :=
  match rs with
  | RPair z' o' c :: ts =>
    if N.eqb z z' &&! N.eqb o o' then RPair z o (c + k' + 1) :: ts
    else RPair z o k' :: RPair z' o' c :: ts
  | ts => RPair z o k' :: ts
  end.

Definition pushRP (z o k : N) (rs : list RTok) : list RTok :=
  if N.eqb k 0 then rs else coalesceR (pushRPPre z o (k - 1) rs).

Definition normR (rs : list RTok) : list RTok :=
  match rs with
  | RMid p c :: ts =>
    RPair 1 1 (2 * p + 2) :: RPair 1 0 0 :: decMidR p c ts
  | _ => rs
  end.

Definition pushZerosR (k : N) (rs : list RTok) : list RTok :=
  if N.eqb k 0 then rs
  else
    match normR rs with
    | [] => []
    | RPair z o c :: ts => pushRP (z + k) o 1 (decPairR z o c ts)
    | RMid _ _ :: _ => rs
    end.

Definition pushOnesR (k : N) (rs : list RTok) : list RTok :=
  if N.eqb k 0 then rs
  else
    let k' := k - 1 in
    match rs with
    | [] => [RPair 0 k' 0]
    | RPair z o c :: ts =>
      if N.eqb z 0 then pushRP 0 (o + k' + 1) 1 (decPairR 0 o c ts)
      else RPair 0 k' 0 :: rs
    | _ => RPair 0 k' 0 :: rs
    end.

Definition push011RepR (k : N) (rs : list RTok) : list RTok :=
  if N.eqb k 0 then rs
  else pushRP 1 1 (k - 1) (pushZerosR 1 (pushOnesR 2 rs)).

Definition pushRMSem (p k : N) (rs : list RTok) : list RTok :=
  if N.eqb k 0 then rs
  else
    let k' := k - 1 in
    match rs with
    | RPair z _ _ :: _ =>
      if N.eqb z 0 then
        let cnt := 2 * p + 3 in
        let r0 := pushOnesR 1 rs in
        let r1 := pushZerosR 1 r0 in
        let first := push011RepR cnt r1 in
        pushRM p k' first
      else pushRM p k rs
    | _ => pushRM p k rs
    end.

Definition popBitR (rs : list RTok) : Sym * list RTok :=
  match normR rs with
  | [] => (S0, [])
  | RPair z o c :: ts =>
    if N.eqb z 0 then
      if N.eqb o 0 then (S1, decPairR 0 0 c ts)
      else (S1, pushRP 0 (o - 1) 1 (decPairR 0 o c ts))
    else (S0, pushRP (z - 1) o 1 (decPairR z o c ts))
  | RMid _ _ :: _ => (S0, [])
  end.

Local Open Scope nat_scope.

Lemma encL_decPairL (z o c : N) (ts : list LTok) :
  pWord (N.to_nat z) (N.to_nat o) *> encL (decPairL z o c ts) = encL (LPair z o c :: ts).
Proof.
  unfold decPairL. destruct (N.eqb c 0) eqn:Hc.
  - apply N_eqb_eq_true in Hc; subst c. cbn [encL]. rewrite lpow_1. reflexivity.
  - apply N_eqb_false_nat in Hc. cbn [encL]. nat_norm.
    replace (N.to_nat c - 1 + 1) with (N.to_nat c) by lia.
    symmetry. apply str_lpow_S.
Qed.

Lemma encL_decMidL (p c : N) (ts : list LTok) :
  wLM (N.to_nat p) *> encL (decMidL p c ts) = encL (LMid p c :: ts).
Proof.
  unfold decMidL. destruct (N.eqb c 0) eqn:Hc.
  - apply N_eqb_eq_true in Hc; subst c. cbn [encL]. rewrite lpow_1. reflexivity.
  - apply N_eqb_false_nat in Hc. cbn [encL]. nat_norm.
    replace (N.to_nat c - 1 + 1) with (N.to_nat c) by lia.
    symmetry. apply str_lpow_S.
Qed.

Lemma encR_decPairR (z o c : N) (ts : list RTok) :
  pWord (N.to_nat z) (N.to_nat o) *> encR (decPairR z o c ts) = encR (RPair z o c :: ts).
Proof.
  unfold decPairR. destruct (N.eqb c 0) eqn:Hc.
  - apply N_eqb_eq_true in Hc; subst c. cbn [encR]. rewrite lpow_1. reflexivity.
  - apply N_eqb_false_nat in Hc. cbn [encR]. nat_norm.
    replace (N.to_nat c - 1 + 1) with (N.to_nat c) by lia.
    symmetry. apply str_lpow_S.
Qed.

Lemma encR_decMidR (p c : N) (ts : list RTok) :
  wRM (N.to_nat p) *> encR (decMidR p c ts) = encR (RMid p c :: ts).
Proof.
  unfold decMidR. destruct (N.eqb c 0) eqn:Hc.
  - apply N_eqb_eq_true in Hc; subst c. cbn [encR]. rewrite lpow_1. reflexivity.
  - apply N_eqb_false_nat in Hc. cbn [encR]. nat_norm.
    replace (N.to_nat c - 1 + 1) with (N.to_nat c) by lia.
    symmetry. apply str_lpow_S.
Qed.

Lemma encL_pushLM (p k : N) (ls : list LTok) :
  encL (pushLM p k ls) = (wLM (N.to_nat p) ^^ N.to_nat k) *> encL ls.
Proof.
  unfold pushLM. destruct (N.eqb k 0) eqn:Hk.
  - apply N_eqb_eq_true in Hk; subst k. nat_norm. simpl. reflexivity.
  - apply N_eqb_false_nat in Hk.
    assert (Hk1 : N.to_nat (k - 1) + 1 = N.to_nat k) by nlia.
    destruct ls as [|[z' o' c | p' c] ts].
    + cbn [encL]. rewrite Hk1. reflexivity.
    + cbn [encL]. rewrite Hk1. reflexivity.
    + destruct (N.eqb p p') eqn:Hp.
      * apply N_eqb_eq_true in Hp; subst p'.
        cbn [encL]. rewrite pow_append_pow. f_equal. f_equal. nlia.
      * cbn [encL]. rewrite Hk1. reflexivity.
Qed.

Lemma encL_coalesceL (ls : list LTok) : encL (coalesceL ls) = encL ls.
Proof.
  unfold coalesceL.
  destruct ls as [|[z0 o0 ca | ? ?] [|[z1 o1 cb | ? ?] [|[z2 o2 cc | ? ?] rest]]];
    try reflexivity.
  destruct (N.eqb z0 2 &&! N.eqb o0 0 &&! N.eqb z1 1 &&! N.eqb o1 1 &&!
            N.eqb cb 0 &&! N.eqb z2 1 &&! N.eqb o2 0 &&!
            N.leb 1 ca &&! N.odd ca) eqn:Hcond; [| reflexivity].
  repeat (apply Bool.andb_true_iff in Hcond as [Hcond ?]).
  apply N_eqb_eq_true in Hcond; subst z0.
  match goal with
  | H1 : N.eqb o0 0 = true, H2 : N.eqb z1 1 = true, H3 : N.eqb o1 1 = true,
    H4 : N.eqb cb 0 = true, H5 : N.eqb z2 1 = true, H6 : N.eqb o2 0 = true,
    H7 : N.leb 1 ca = true, H8 : N.odd ca = true |- _ =>
    apply N_eqb_eq_true in H1; apply N_eqb_eq_true in H2; apply N_eqb_eq_true in H3;
    apply N_eqb_eq_true in H4; apply N_eqb_eq_true in H5; apply N_eqb_eq_true in H6;
    subst o0 z1 o1 cb z2 o2;
    apply N_leb_true_nat in H7; apply N_odd_true_nat in H8
  end.
  rewrite encL_pushLM.
  change (encL (LPair 2 0 ca :: LPair 1 1 0 :: LPair 1 0 cc :: rest))
    with ((pWord (N.to_nat 2) (N.to_nat 0) ^^ (N.to_nat ca + 1)) *>
          ((pWord (N.to_nat 1) (N.to_nat 1) ^^ (N.to_nat 0 + 1)) *>
           encL (LPair 1 0 cc :: rest))).
  rewrite <- (encL_decPairL 1 0 cc rest).
  nat_norm.
  rewrite !lpow_1, pWord_1_0, pWord_2_0, pWord_1_1.
  unfold wLM, wT. rewrite app_str.
  replace (2 * (N.to_nat (N.div2 ca) + 1)) with (N.to_nat ca + 1) by lia.
  reflexivity.
Qed.

Lemma encL_pushLP (z o k : N) (ls : list LTok) :
  encL (pushLP z o k ls) = (pWord (N.to_nat z) (N.to_nat o) ^^ N.to_nat k) *> encL ls.
Proof.
  unfold pushLP. destruct (N.eqb k 0) eqn:Hk.
  - apply N_eqb_eq_true in Hk; subst k. nat_norm. simpl. reflexivity.
  - apply N_eqb_false_nat in Hk. rewrite encL_coalesceL.
    assert (Hk1 : N.to_nat (k - 1) + 1 = N.to_nat k) by nlia.
    destruct ls as [|[z' o' c | p' c] ts]; cbn [pushLPPre].
    + cbn [encL]. rewrite Hk1. reflexivity.
    + destruct (N.eqb z z' &&! N.eqb o o') eqn:Heq.
      * apply Bool.andb_true_iff in Heq as [Hz Ho].
        apply N_eqb_eq_true in Hz; apply N_eqb_eq_true in Ho; subst z' o'.
        cbn [encL]. rewrite pow_append_pow. f_equal. f_equal. nlia.
      * cbn [encL]. rewrite Hk1. reflexivity.
    + cbn [encL]. rewrite Hk1. reflexivity.
Qed.

Lemma encL_normL (ls : list LTok) : encL (normL ls) = encL ls.
Proof.
  destruct ls as [|[z o c | p c] ts]; try reflexivity.
  cbn [normL]. rewrite <- encL_decMidL.
  cbn [encL]. nat_norm.
  rewrite pWord_2_0, pWord_1_1, pWord_1_0, !lpow_1.
  unfold wLM, wT. rewrite app_str.
  replace (2 * N.to_nat p + 1 + 1) with (2 * (N.to_nat p + 1)) by lia.
  reflexivity.
Qed.

Lemma normL_no_mid (ls : list LTok) (p c : N) (ts : list LTok) :
  normL ls <> LMid p c :: ts.
Proof.
  destruct ls as [|[? ? ? | ? ?] ?]; simpl; discriminate.
Qed.

Lemma encL_pushZerosL (k : N) (ls : list LTok) :
  encL (pushZerosL k ls) = ([S0] ^^ N.to_nat k) *> encL ls.
Proof.
  unfold pushZerosL. destruct (N.eqb k 0) eqn:Hk.
  - apply N_eqb_eq_true in Hk; subst k. nat_norm. simpl. reflexivity.
  - rewrite <- (encL_normL ls).
    destruct (normL ls) as [|[z o c | p c] ts] eqn:Hn.
    + cbn [encL]. symmetry. apply zeros_append_const0.
    + rewrite encL_pushLP. nat_norm. rewrite lpow_1, <- encL_decPairL.
      unfold pWord.
      replace (N.to_nat z + N.to_nat k) with (N.to_nat k + N.to_nat z) by lia.
      rewrite lpow_add_eq, <- app_assoc, app_str. reflexivity.
    + exfalso. exact (normL_no_mid ls p c ts Hn).
Qed.

Lemma encL_pushOnesL (k : N) (ls : list LTok) :
  encL (pushOnesL k ls) = ([S1] ^^ N.to_nat k) *> encL ls.
Proof.
  unfold pushOnesL. destruct (N.eqb k 0) eqn:Hk.
  - apply N_eqb_eq_true in Hk; subst k. nat_norm. simpl. reflexivity.
  - apply N_eqb_false_nat in Hk.
    assert (Hk1 : N.to_nat (k - 1) + 1 = N.to_nat k) by nlia.
    destruct ls as [|[z o c | p c] ts].
    + cbn [encL]. nat_norm. rewrite pWord_zero_eq, lpow_1.
      replace (N.to_nat k - 1 + 1) with (N.to_nat k) by lia. reflexivity.
    + destruct (N.eqb z 0) eqn:Hz.
      * apply N_eqb_eq_true in Hz; subst z.
        rewrite encL_pushLP. pose proof (encL_decPairL 0 o c ts) as Hd.
        nat_norm. rewrite lpow_1, <- Hd, !pWord_zero_eq, pow_append_pow.
        f_equal. f_equal. lia.
      * change (encL (LPair 0 (k - 1) 0 :: LPair z o c :: ts))
          with ((pWord (N.to_nat 0) (N.to_nat (k - 1)) ^^ (N.to_nat 0 + 1)) *> encL (LPair z o c :: ts)).
        nat_norm. rewrite pWord_zero_eq, lpow_1.
        replace (N.to_nat k - 1 + 1) with (N.to_nat k) by lia. reflexivity.
    + change (encL (LPair 0 (k - 1) 0 :: LMid p c :: ts))
        with ((pWord (N.to_nat 0) (N.to_nat (k - 1)) ^^ (N.to_nat 0 + 1)) *> encL (LMid p c :: ts)).
      nat_norm. rewrite pWord_zero_eq, lpow_1.
      replace (N.to_nat k - 1 + 1) with (N.to_nat k) by lia. reflexivity.
Qed.

Lemma word_100_pow (k : nat) (s : side) :
  ([S1; S0; S0] ^^ (k + 1)) *> s = [S1] *> ((wZ ^^ k) *> ([S0; S0] *> s)).
Proof.
  induction k as [|k IH].
  - reflexivity.
  - replace (S k) with (k + 1) by lia.
    rewrite str_lpow_S, IH, str_lpow_S. reflexivity.
Qed.

Lemma encL_push100RepL (k : N) (ls : list LTok) :
  encL (push100RepL k ls) = ([S1; S0; S0] ^^ N.to_nat k) *> encL ls.
Proof.
  unfold push100RepL. destruct (N.eqb k 0) eqn:Hk.
  - apply N_eqb_eq_true in Hk; subst k. nat_norm. simpl. reflexivity.
  - apply N_eqb_false_nat in Hk.
    rewrite encL_pushOnesL, encL_pushLP, encL_pushZerosL.
    nat_norm. rewrite pWord_2_0, lpow_1.
    replace (N.to_nat k) with ((N.to_nat k - 1) + 1) at 2 by lia.
    rewrite word_100_pow. reflexivity.
Qed.

Lemma encL_pushLMSem (p k : N) (ls : list LTok) :
  encL (pushLMSem p k ls) = (wLM (N.to_nat p) ^^ N.to_nat k) *> encL ls.
Proof.
  unfold pushLMSem. destruct (N.eqb k 0) eqn:Hk.
  - apply N_eqb_eq_true in Hk; subst k. nat_norm. simpl. reflexivity.
  - apply N_eqb_false_nat in Hk.
    destruct ls as [|[z o c | p' c'] ts]; try apply encL_pushLM.
    destruct (N.eqb z 0) eqn:Hz; [| apply encL_pushLM].
    rewrite encL_pushLM, encL_pushLP, encL_pushZerosL, encL_pushOnesL, encL_pushZerosL, encL_pushOnesL.
    nat_norm. rewrite pWord_2_0.
    replace (2 * N.to_nat p + 2) with (2 * (N.to_nat p + 1)) by lia.
    match goal with
    | |- _ *> ((wZ ^^ ?m) *> ?rest) = _ =>
      replace ((wZ ^^ m) *> rest) with ((wLM (N.to_nat p) ^^ 1) *> encL (LPair z o c :: ts))
        by (rewrite lpow_1; unfold wLM; cbn [lpow app Str_app]; rewrite app_str; reflexivity)
    end.
    rewrite pow_append_pow. f_equal. f_equal. lia.
Qed.

Lemma encL_popBitL (ls : list LTok) :
  encL ls = fst (popBitL ls) >> encL (snd (popBitL ls)).
Proof.
  rewrite <- (encL_normL ls). unfold popBitL.
  destruct (normL ls) as [|[z o c | p c] ts] eqn:Hn.
  - simpl. symmetry. exact cons_zero_const0.
  - destruct (N.eqb z 0) eqn:Hz.
    + apply N_eqb_eq_true in Hz; subst z.
      destruct (N.eqb o 0) eqn:Ho.
      * apply N_eqb_eq_true in Ho; subst o.
        cbn [fst]; cbn [snd]. rewrite <- encL_decPairL. reflexivity.
      * apply N_eqb_false_nat in Ho.
        cbn [fst]; cbn [snd].
        rewrite encL_pushLP, <- encL_decPairL. nat_norm. rewrite lpow_1.
        rewrite (pWord_0_o_pos (N.to_nat o) ltac:(lia)), app_str. reflexivity.
    + apply N_eqb_false_nat in Hz.
      cbn [fst]; cbn [snd].
      rewrite encL_pushLP, <- encL_decPairL. nat_norm. rewrite lpow_1.
      rewrite (pWord_z_pos (N.to_nat z) (N.to_nat o) ltac:(lia)), app_str. reflexivity.
  - exfalso. exact (normL_no_mid ls p c ts Hn).
Qed.

Lemma encR_pushRM (p k : N) (rs : list RTok) :
  encR (pushRM p k rs) = (wRM (N.to_nat p) ^^ N.to_nat k) *> encR rs.
Proof.
  unfold pushRM. destruct (N.eqb k 0) eqn:Hk.
  - apply N_eqb_eq_true in Hk; subst k. nat_norm. simpl. reflexivity.
  - apply N_eqb_false_nat in Hk.
    assert (Hk1 : N.to_nat (k - 1) + 1 = N.to_nat k) by nlia.
    destruct rs as [|[z' o' c | p' c] ts].
    + cbn [encR]. rewrite Hk1. reflexivity.
    + cbn [encR]. rewrite Hk1. reflexivity.
    + destruct (N.eqb p p') eqn:Hp.
      * apply N_eqb_eq_true in Hp; subst p'.
        cbn [encR]. rewrite pow_append_pow. f_equal. f_equal. nlia.
      * cbn [encR]. rewrite Hk1. reflexivity.
Qed.

Lemma encR_coalesceR (rs : list RTok) : encR (coalesceR rs) = encR rs.
Proof.
  unfold coalesceR.
  destruct rs as [|[z0 o0 ca | ? ?] [|[z1 o1 cb | ? ?] rest]]; try reflexivity.
  destruct (N.eqb z0 1 &&! N.eqb o0 1 &&! N.eqb z1 1 &&! N.eqb o1 0 &&!
            N.leb 2 ca &&! N.even ca) eqn:Hcond; [| reflexivity].
  repeat (apply Bool.andb_true_iff in Hcond as [Hcond ?]).
  apply N_eqb_eq_true in Hcond; subst z0.
  match goal with
  | H1 : N.eqb o0 1 = true, H2 : N.eqb z1 1 = true, H3 : N.eqb o1 0 = true,
    H4 : N.leb 2 ca = true, H5 : N.even ca = true |- _ =>
    apply N_eqb_eq_true in H1; apply N_eqb_eq_true in H2; apply N_eqb_eq_true in H3;
    subst o0 z1 o1;
    apply N_leb_true_nat in H4; apply N_even_true_nat in H5
  end.
  rewrite encR_pushRM.
  change (encR (RPair 1 1 ca :: RPair 1 0 cb :: rest))
    with ((pWord (N.to_nat 1) (N.to_nat 1) ^^ (N.to_nat ca + 1)) *>
          encR (RPair 1 0 cb :: rest)).
  rewrite <- (encR_decPairR 1 0 cb rest).
  nat_norm.
  rewrite lpow_1, pWord_1_0, pWord_1_1.
  unfold wRM. rewrite app_str.
  replace (2 * (N.to_nat (N.div2 ca) - 1 + 1) + 1) with (N.to_nat ca + 1) by lia.
  reflexivity.
Qed.

Lemma encR_pushRP (z o k : N) (rs : list RTok) :
  encR (pushRP z o k rs) = (pWord (N.to_nat z) (N.to_nat o) ^^ N.to_nat k) *> encR rs.
Proof.
  unfold pushRP. destruct (N.eqb k 0) eqn:Hk.
  - apply N_eqb_eq_true in Hk; subst k. nat_norm. simpl. reflexivity.
  - apply N_eqb_false_nat in Hk. rewrite encR_coalesceR.
    assert (Hk1 : N.to_nat (k - 1) + 1 = N.to_nat k) by nlia.
    destruct rs as [|[z' o' c | p' c] ts]; cbn [pushRPPre].
    + cbn [encR]. rewrite Hk1. reflexivity.
    + destruct (N.eqb z z' &&! N.eqb o o') eqn:Heq.
      * apply Bool.andb_true_iff in Heq as [Hz Ho].
        apply N_eqb_eq_true in Hz; apply N_eqb_eq_true in Ho; subst z' o'.
        cbn [encR]. rewrite pow_append_pow. f_equal. f_equal. nlia.
      * cbn [encR]. rewrite Hk1. reflexivity.
    + cbn [encR]. rewrite Hk1. reflexivity.
Qed.

Lemma encR_normR (rs : list RTok) : encR (normR rs) = encR rs.
Proof.
  destruct rs as [|[z o c | p c] ts]; try reflexivity.
  cbn [normR]. rewrite <- encR_decMidR.
  cbn [encR]. nat_norm.
  rewrite pWord_1_1, pWord_1_0, lpow_1.
  unfold wRM. rewrite app_str.
  replace (2 * N.to_nat p + 2 + 1) with (2 * (N.to_nat p + 1) + 1) by lia.
  reflexivity.
Qed.

Lemma normR_no_mid (rs : list RTok) (p c : N) (ts : list RTok) :
  normR rs <> RMid p c :: ts.
Proof.
  destruct rs as [|[? ? ? | ? ?] ?]; simpl; discriminate.
Qed.

Lemma encR_pushZerosR (k : N) (rs : list RTok) :
  encR (pushZerosR k rs) = ([S0] ^^ N.to_nat k) *> encR rs.
Proof.
  unfold pushZerosR. destruct (N.eqb k 0) eqn:Hk.
  - apply N_eqb_eq_true in Hk; subst k. nat_norm. simpl. reflexivity.
  - rewrite <- (encR_normR rs).
    destruct (normR rs) as [|[z o c | p c] ts] eqn:Hn.
    + cbn [encR]. symmetry. apply zeros_append_const0.
    + rewrite encR_pushRP, <- encR_decPairR. nat_norm. rewrite lpow_1.
      unfold pWord.
      replace (N.to_nat z + N.to_nat k) with (N.to_nat k + N.to_nat z) by lia.
      rewrite lpow_add_eq, <- app_assoc, app_str. reflexivity.
    + exfalso. exact (normR_no_mid rs p c ts Hn).
Qed.

Lemma encR_pushOnesR (k : N) (rs : list RTok) :
  encR (pushOnesR k rs) = ([S1] ^^ N.to_nat k) *> encR rs.
Proof.
  unfold pushOnesR. destruct (N.eqb k 0) eqn:Hk.
  - apply N_eqb_eq_true in Hk; subst k. nat_norm. simpl. reflexivity.
  - apply N_eqb_false_nat in Hk.
    destruct rs as [|[z o c | p c] ts].
    + cbn [encR]. nat_norm. rewrite pWord_zero_eq, lpow_1.
      replace (N.to_nat k - 1 + 1) with (N.to_nat k) by lia. reflexivity.
    + destruct (N.eqb z 0) eqn:Hz.
      * apply N_eqb_eq_true in Hz; subst z.
        rewrite encR_pushRP. pose proof (encR_decPairR 0 o c ts) as Hd.
        nat_norm. rewrite lpow_1, <- Hd, !pWord_zero_eq, pow_append_pow.
        f_equal. f_equal. lia.
      * change (encR (RPair 0 (k - 1) 0 :: RPair z o c :: ts))
          with ((pWord (N.to_nat 0) (N.to_nat (k - 1)) ^^ (N.to_nat 0 + 1)) *> encR (RPair z o c :: ts)).
        nat_norm. rewrite pWord_zero_eq, lpow_1.
        replace (N.to_nat k - 1 + 1) with (N.to_nat k) by lia. reflexivity.
    + change (encR (RPair 0 (k - 1) 0 :: RMid p c :: ts))
        with ((pWord (N.to_nat 0) (N.to_nat (k - 1)) ^^ (N.to_nat 0 + 1)) *> encR (RMid p c :: ts)).
      nat_norm. rewrite pWord_zero_eq, lpow_1.
      replace (N.to_nat k - 1 + 1) with (N.to_nat k) by lia. reflexivity.
Qed.

Lemma encR_push011RepR (k : N) (rs : list RTok) :
  encR (push011RepR k rs) = (wT ^^ N.to_nat k) *> encR rs.
Proof.
  unfold push011RepR. destruct (N.eqb k 0) eqn:Hk.
  - apply N_eqb_eq_true in Hk; subst k. nat_norm. simpl. reflexivity.
  - apply N_eqb_false_nat in Hk.
    rewrite encR_pushRP, encR_pushZerosR, encR_pushOnesR.
    nat_norm. rewrite pWord_1_1.
    replace (([S0] ^^ 1) *> (([S1] ^^ 2) *> encR rs)) with (wT *> encR rs) by reflexivity.
    rewrite <- str_lpow_comm, <- str_lpow_S.
    replace (N.to_nat k - 1 + 1) with (N.to_nat k) by lia.
    reflexivity.
Qed.

Lemma encR_pushRMSem (p k : N) (rs : list RTok) :
  encR (pushRMSem p k rs) = (wRM (N.to_nat p) ^^ N.to_nat k) *> encR rs.
Proof.
  unfold pushRMSem. destruct (N.eqb k 0) eqn:Hk.
  - apply N_eqb_eq_true in Hk; subst k. nat_norm. simpl. reflexivity.
  - apply N_eqb_false_nat in Hk.
    destruct rs as [|[z o c | p' c'] ts]; try apply encR_pushRM.
    destruct (N.eqb z 0) eqn:Hz; [| apply encR_pushRM].
    rewrite encR_pushRM, encR_push011RepR, encR_pushZerosR, encR_pushOnesR.
    nat_norm.
    replace (2 * N.to_nat p + 3) with (2 * (N.to_nat p + 1) + 1) by lia.
    match goal with
    | |- _ *> ((wT ^^ ?m) *> ?rest) = _ =>
      replace ((wT ^^ m) *> rest) with ((wRM (N.to_nat p) ^^ 1) *> encR (RPair z o c :: ts))
        by (rewrite lpow_1; unfold wRM; cbn [lpow app Str_app]; rewrite app_str; reflexivity)
    end.
    rewrite pow_append_pow. f_equal. f_equal. lia.
Qed.

Lemma encR_popBitR (rs : list RTok) :
  encR rs = fst (popBitR rs) >> encR (snd (popBitR rs)).
Proof.
  rewrite <- (encR_normR rs). unfold popBitR.
  destruct (normR rs) as [|[z o c | p c] ts] eqn:Hn.
  - simpl. symmetry. exact cons_zero_const0.
  - destruct (N.eqb z 0) eqn:Hz.
    + apply N_eqb_eq_true in Hz; subst z.
      destruct (N.eqb o 0) eqn:Ho.
      * apply N_eqb_eq_true in Ho; subst o.
        cbn [fst]; cbn [snd]. rewrite <- encR_decPairR. reflexivity.
      * apply N_eqb_false_nat in Ho.
        cbn [fst]; cbn [snd].
        rewrite encR_pushRP, <- encR_decPairR. nat_norm. rewrite lpow_1.
        rewrite (pWord_0_o_pos (N.to_nat o) ltac:(lia)), app_str. reflexivity.
    + apply N_eqb_false_nat in Hz.
      cbn [fst]; cbn [snd].
      rewrite encR_pushRP, <- encR_decPairR. nat_norm. rewrite lpow_1.
      rewrite (pWord_z_pos (N.to_nat z) (N.to_nat o) ltac:(lia)), app_str. reflexivity.
  - exfalso. exact (normR_no_mid rs p c ts Hn).
Qed.

(* ========================================================================= *)
(* Section 3: Structural RLE Sweeps & Base Macro Transitions (stepBase)      *)
(* ========================================================================= *)

Lemma step_c_001 (l r : side) :
  cfgC (wZ *> l) r -->* cfgC l (wT *> r).
Proof. unfold cfgC, wZ, wT; simpl Str_app; execute. Qed.

Lemma step_c_001_pow (k : nat) : forall (l r : side),
  cfgC ((wZ ^^ k) *> l) r -->* cfgC l ((wT ^^ k) *> r).
Proof.
  induction k as [|k IH]; intros l r.
  - apply evstep_refl.
  - replace (S k) with (k + 1) by lia.
    rewrite str_lpow_S.
    eapply ev_trans; [apply step_c_001 |].
    pose proof (IH l (wT *> r)) as H2.
    rewrite <- str_lpow_comm, <- str_lpow_S in H2.
    exact H2.
Qed.

Lemma step_c_10 (l r : side) :
  cfgC ([S1; S0] *> l) r -->* cfgC l ([S1; S1] *> r).
Proof. unfold cfgC; simpl Str_app; execute. Qed.

Lemma step_c_10_pow (k : nat) : forall (l r : side),
  cfgC ([S1] *> (([S0; S1] ^^ k) *> l)) r -->*
  cfgC ([S1] *> l) (([S1] ^^ (2 * k)) *> r).
Proof.
  induction k as [|k IH]; intros l r.
  - apply evstep_refl.
  - replace (S k) with (k + 1) by lia.
    rewrite str_lpow_S.
    change ([S1] *> ([S0; S1] *> (([S0; S1] ^^ k) *> l)))
      with ([S1; S0] *> ([S1] *> (([S0; S1] ^^ k) *> l))).
    eapply ev_trans; [apply step_c_10 |].
    pose proof (IH l ([S1; S1] *> r)) as H2.
    replace ([S1; S1] *> r) with (([S1] ^^ 2) *> r) in H2 by reflexivity.
    rewrite pow_append_pow in H2.
    replace (2 * k + 2) with (2 * (k + 1)) in H2 by lia.
    exact H2.
Qed.

Lemma step_d_one (l r : side) :
  cfgD ([S1] *> l) r -->* cfgD l ([S1] *> r).
Proof. unfold cfgD; simpl Str_app; execute. Qed.

Lemma step_d_ones (k : nat) : forall (l r : side),
  cfgD (([S1] ^^ k) *> l) r -->* cfgD l (([S1] ^^ k) *> r).
Proof.
  induction k as [|k IH]; intros l r.
  - apply evstep_refl.
  - replace (S k) with (k + 1) by lia.
    rewrite str_lpow_S.
    eapply ev_trans; [apply step_d_one |].
    pose proof (IH l ([S1] *> r)) as H2.
    rewrite <- str_lpow_comm, <- str_lpow_S in H2.
    exact H2.
Qed.

Lemma step_b_110 (l r : side) :
  cfgB l ([S1; S1; S0] *> r) -->* cfgB ([S1; S0; S0] *> l) r.
Proof. unfold cfgB; simpl Str_app; execute. Qed.

Lemma step_b_110_pow (k : nat) : forall (l r : side),
  cfgB l ([S1; S1] *> ((wT ^^ k) *> r)) -->*
  cfgB (([S1; S0; S0] ^^ k) *> l) ([S1; S1] *> r).
Proof.
  induction k as [|k IH]; intros l r.
  - apply evstep_refl.
  - replace (S k) with (k + 1) by lia.
    rewrite str_lpow_S.
    change ([S1; S1] *> (wT *> ((wT ^^ k) *> r)))
      with ([S1; S1; S0] *> ([S1; S1] *> ((wT ^^ k) *> r))).
    eapply ev_trans; [apply step_b_110 |].
    pose proof (IH ([S1; S0; S0] *> l) r) as H2.
    rewrite <- str_lpow_comm, <- str_lpow_S in H2.
    exact H2.
Qed.

Lemma step_e_01 (l r : side) :
  cfgE l ([S0; S1] *> r) -->* cfgE ([S1; S1] *> l) r.
Proof. unfold cfgE; simpl Str_app; execute. Qed.

Lemma step_e_01_pow (k : nat) : forall (l r : side),
  cfgE l (([S0; S1] ^^ k) *> r) -->* cfgE (([S1] ^^ (2 * k)) *> l) r.
Proof.
  induction k as [|k IH]; intros l r.
  - apply evstep_refl.
  - replace (S k) with (k + 1) by lia.
    rewrite str_lpow_S.
    eapply ev_trans; [apply step_e_01 |].
    pose proof (IH ([S1; S1] *> l) r) as H2.
    replace ([S1; S1] *> l) with (([S1] ^^ 2) *> l) in H2 by reflexivity.
    rewrite pow_append_pow in H2.
    replace (2 * k + 2) with (2 * (k + 1)) in H2 by lia.
    exact H2.
Qed.

Local Open Scope N_scope.

Fixpoint sweepCAfter1 (ts : list LTok) (rs : list RTok) : list LTok * list RTok :=
  match ts with
  | [] => ([], pushOnesR 2 rs)
  | LMid p c :: ts2 =>
    let ts2' := decMidL p c ts2 in
    let ls' := pushLP 1 0 1 (LPair 2 0 (2 * p) :: LPair 1 1 0 :: LPair 1 0 0 :: ts2') in
    (ls', pushOnesR 2 rs)
  | LPair z2 o2 c2 :: ts2 =>
    if N.eqb z2 0 then
      (pushLP 0 0 1 (LPair 0 o2 c2 :: ts2), rs)
    else if N.eqb z2 1 then
      if N.eqb o2 0 then
        sweepCAfter1 ts2 (pushOnesR (2 * (c2 + 1)) rs)
      else
        (pushLP 0 o2 1 (decPairL 1 o2 c2 ts2), pushOnesR 2 rs)
    else
      (pushLP (z2 - 1) o2 1 (decPairL z2 o2 c2 ts2), pushOnesR 2 rs)
  end.

Fixpoint sweepC (ls : list LTok) (rs : list RTok) : list LTok * list RTok :=
  match ls with
  | [] => ([], rs)
  | LMid p c :: ts =>
    (LPair 1 1 0 :: LPair 1 0 0 :: decMidL p c ts, push011RepR (2 * (p + 1)) rs)
  | LPair z o c :: ts =>
    if N.eqb z 0 &&! N.eqb o 0 &&! N.eqb c 0 then
      sweepCAfter1 ts rs
    else if N.eqb z 2 then
      if N.eqb o 0 then
        sweepC ts (push011RepR (c + 1) rs)
      else if N.eqb o 1 &&! N.eqb c 0 then
        sweepCAfter1 ts (push011RepR 1 rs)
      else
        (pushLP 0 (o - 1) 1 (decPairL 2 o c ts), push011RepR 1 rs)
    else
      (LPair z o c :: ts, rs)
  end.

Fixpoint sweepD (ls : list LTok) (rs : list RTok) : list LTok * list RTok :=
  match ls with
  | [] => ([], rs)
  | LMid p c :: ts => (LMid p c :: ts, rs)
  | LPair z o c :: ts =>
    if N.eqb z 0 then sweepD ts (pushOnesR ((o + 1) * (c + 1)) rs)
    else (LPair z o c :: ts, rs)
  end.

Fixpoint sweepBAfter11 (ts : list RTok) (ls : list LTok) : list LTok * list RTok :=
  match ts with
  | [] => (push100RepL 1 ls, [])
  | RMid p c :: ts2 =>
    (push100RepL (2 * (p + 1) + 2) ls, pushRP 0 0 1 (decMidR p c ts2))
  | RPair z2 o2 c2 :: ts2 =>
    if N.eqb z2 0 then
      (ls, pushRP 0 1 1 (RPair 0 o2 c2 :: ts2))
    else if N.eqb z2 1 then
      if N.eqb o2 1 then
        sweepBAfter11 ts2 (push100RepL (c2 + 1) ls)
      else
        (push100RepL 1 ls, pushRP 0 o2 1 (decPairR 1 o2 c2 ts2))
    else
      (push100RepL 1 ls, pushRP (z2 - 1) o2 1 (decPairR z2 o2 c2 ts2))
  end.

Definition sweepB (ls : list LTok) (rs : list RTok) : list LTok * list RTok :=
  match rs with
  | RPair z o c :: ts =>
    if N.eqb z 0 &&! N.eqb o 1 &&! N.eqb c 0 then sweepBAfter11 ts ls
    else (ls, rs)
  | _ => (ls, rs)
  end.

Fixpoint sweepE (ls : list LTok) (rs : list RTok) : list LTok * list RTok :=
  match rs with
  | [] => (ls, [])
  | RMid p c :: ts =>
    let ts' := decMidR p c ts in
    (pushOnesL 2 ls, pushRP 0 0 1 (RPair 1 1 (2 * p + 1) :: RPair 1 0 0 :: ts'))
  | RPair z o c :: ts =>
    if N.eqb z 1 then
      if N.eqb o 0 then sweepE (pushOnesL (2 * (c + 1)) ls) ts
      else (pushOnesL 2 ls, pushRP 0 (o - 1) 1 (decPairR 1 o c ts))
    else (ls, RPair z o c :: ts)
  end.

Definition stepBase (s : State) : option State :=
  let '(m, ls, rs) := s in
  match m with
  | mHalt => None
  | mC =>
    let '(L1, R1) := sweepC ls rs in
    let '(b1, L2) := popBitL L1 in
    match b1 with
    | S0 =>
      let R2 := pushOnesR 1 R1 in
      let '(L3, R3) := sweepD L2 R2 in
      let '(_, L4) := popBitL L3 in
      let '(b3, L5) := popBitL L4 in
      match b3 with
      | S0 => Some (mB, pushOnesL 1 L5, pushOnesR 1 R3)
      | S1 => Some (mC, L5, pushZerosR 1 (pushOnesR 1 R3))
      end
    | S1 =>
      let '(b2, L3) := popBitL L2 in
      match b2 with
      | S0 => Some (mC, L3, pushOnesR 2 R1)
      | S1 => Some (mE, pushZerosL 1 L3, pushOnesR 1 R1)
      end
    end
  | mB =>
    let '(L1, R1) := sweepB ls rs in
    let '(r1, Rt1) := popBitR R1 in
    match r1 with
    | S0 => Some (mC, L1, pushOnesR 1 Rt1)
    | S1 => Some (mE, pushZerosL 1 L1, Rt1)
    end
  | mE =>
    let '(L1, R1) := sweepE ls rs in
    let '(r1, Rt1) := popBitR R1 in
    let '(r2, Rt2) := popBitR Rt1 in
    match r1 with
    | S1 =>
      match r2 with
      | S0 => Some (mB, pushOnesL 1 (pushZerosL 1 L1), Rt2)
      | S1 => Some (mC, pushZerosL 1 L1, pushZerosR 1 Rt2)
      end
    | S0 =>
      match r2 with
      | S0 => Some (mHalt, pushOnesL 1 L1, Rt2)
      | S1 => Some (mE, pushOnesL 2 L1, Rt2)
      end
    end
  end.

Local Open Scope nat_scope.

Lemma sweepCAfter1_spec (ts : list LTok) : forall (rs : list RTok),
  let res := sweepCAfter1 ts rs in
  cfgC ([S1] *> encL ts) (encR rs) -->* cfgC (encL (fst res)) (encR (snd res)).
Proof.
  induction ts as [|[z2 o2 c2 | p c] ts2 IH]; intros rs.
  - cbn [sweepCAfter1]; cbn [fst]; cbn [snd]; cbn [encL].
    rewrite encR_pushOnesR. nat_norm.
    replace ([S1] *> const S0) with ([S1; S0] *> const S0)
      by (simpl; rewrite cons_zero_const0; reflexivity).
    replace ([S1] ^^ 2) with [S1; S1] by reflexivity.
    exact (step_c_10 (const S0) (encR rs)).
  - cbn [sweepCAfter1].
    destruct (N.eqb z2 0) eqn:Hz0.
    + apply N_eqb_eq_true in Hz0; subst z2.
      cbn [fst]; cbn [snd].
      rewrite encL_pushLP. nat_norm.
      rewrite pWord_0_0, lpow_1. apply evstep_refl.
    + apply N_eqb_false_nat in Hz0.
      destruct (N.eqb z2 1) eqn:Hz1.
      * apply N_eqb_eq_true in Hz1; subst z2.
        destruct (N.eqb o2 0) eqn:Ho0.
        -- apply N_eqb_eq_true in Ho0; subst o2.
           cbn [encL]. nat_norm. rewrite pWord_1_0.
           pose proof (step_c_10_pow (N.to_nat c2 + 1) (encL ts2) (encR rs)) as Hs.
           pose proof (encR_pushOnesR (2 * (c2 + 1)) rs) as Hpush.
           nat_norm. rewrite <- Hpush in Hs.
           exact (ev_trans _ _ _ Hs (IH (pushOnesR (2 * (c2 + 1)) rs))).
        -- apply N_eqb_false_nat in Ho0.
           cbn [fst]; cbn [snd].
           pose proof (encL_decPairL 1 o2 c2 ts2) as Hd.
           rewrite <- Hd, encL_pushLP, encR_pushOnesR. nat_norm.
           rewrite lpow_1, (pWord_z_pos 1 (N.to_nat o2) ltac:(lia)), app_str.
           simpl (1 - 1).
           replace ([S1] ^^ 2) with [S1; S1] by reflexivity.
           change ([S1] *> ([S0] *> (pWord 0 (N.to_nat o2) *> encL (decPairL 1 o2 c2 ts2))))
             with ([S1; S0] *> (pWord 0 (N.to_nat o2) *> encL (decPairL 1 o2 c2 ts2))).
           exact (step_c_10 _ (encR rs)).
      * apply N_eqb_false_nat in Hz1.
        cbn [fst]; cbn [snd].
        rewrite <- encL_decPairL, encL_pushLP, encR_pushOnesR. nat_norm.
        rewrite lpow_1, (pWord_z_pos (N.to_nat z2) (N.to_nat o2) ltac:(lia)), app_str.
        replace ([S1] ^^ 2) with [S1; S1] by reflexivity.
        change ([S1] *> ([S0] *> (pWord (N.to_nat z2 - 1) (N.to_nat o2) *> encL (decPairL z2 o2 c2 ts2))))
          with ([S1; S0] *> (pWord (N.to_nat z2 - 1) (N.to_nat o2) *> encL (decPairL z2 o2 c2 ts2))).
        exact (step_c_10 _ (encR rs)).
  - cbn [sweepCAfter1]; cbn [fst]; cbn [snd].
    rewrite <- encL_decMidL, encL_pushLP, encR_pushOnesR. nat_norm.
    rewrite pWord_1_0, lpow_1.
    replace ([S1] ^^ 2) with [S1; S1] by reflexivity.
    assert (Hmid : [S1] *> (wLM (N.to_nat p) *> encL (decMidL p c ts2)) =
      [S1; S0] *> ([S0; S1] *> encL (LPair 2 0 (2 * p) :: LPair 1 1 0 :: LPair 1 0 0 :: decMidL p c ts2))).
    { unfold wLM. replace (2 * (N.to_nat p + 1)) with (1 + (2 * N.to_nat p + 1)) by lia.
      rewrite app_str, str_lpow_add, lpow_1.
      cbn [encL]. nat_norm.
      rewrite pWord_2_0, pWord_1_1, pWord_1_0, !lpow_1. reflexivity. }
    rewrite Hmid. exact (step_c_10 _ (encR rs)).
Qed.

Lemma sweepC_spec (ls : list LTok) : forall (rs : list RTok),
  let res := sweepC ls rs in
  cfgC (encL ls) (encR rs) -->* cfgC (encL (fst res)) (encR (snd res)).
Proof.
  induction ls as [|[z o c | p c] ts IH]; intros rs.
  - apply evstep_refl.
  - cbn [sweepC].
    destruct (N.eqb z 0 &&! N.eqb o 0 &&! N.eqb c 0) eqn:H000.
    + repeat (apply Bool.andb_true_iff in H000 as [H000 ?]).
      apply N_eqb_eq_true in H000; subst z.
      match goal with H1 : N.eqb o 0 = true, H2 : N.eqb c 0 = true |- _ =>
        apply N_eqb_eq_true in H1; apply N_eqb_eq_true in H2; subst o c end.
      cbn [encL]. nat_norm. rewrite pWord_0_0, lpow_1.
      exact (sweepCAfter1_spec ts rs).
    + destruct (N.eqb z 2) eqn:Hz2; [| apply evstep_refl].
      apply N_eqb_eq_true in Hz2; subst z.
      destruct (N.eqb o 0) eqn:Ho0.
      * apply N_eqb_eq_true in Ho0; subst o.
        cbn [encL]. nat_norm. rewrite pWord_2_0.
        pose proof (step_c_001_pow (N.to_nat c + 1) (encL ts) (encR rs)) as Hs.
        pose proof (encR_push011RepR (c + 1) rs) as Hpush.
        nat_norm. rewrite <- Hpush in Hs.
        exact (ev_trans _ _ _ Hs (IH (push011RepR (c + 1) rs))).
      * apply N_eqb_false_nat in Ho0.
        destruct (N.eqb o 1 &&! N.eqb c 0) eqn:Ho1c0.
        -- apply Bool.andb_true_iff in Ho1c0 as [Ho1 Hc0].
           apply N_eqb_eq_true in Ho1; apply N_eqb_eq_true in Hc0; subst o c.
           cbn [encL]. nat_norm. rewrite lpow_1.
           replace (pWord 2 1 *> encL ts) with (wZ *> ([S1] *> encL ts)) by reflexivity.
           pose proof (step_c_001 ([S1] *> encL ts) (encR rs)) as Hs.
           pose proof (encR_push011RepR 1 rs) as Hpush.
           nat_norm. rewrite lpow_1 in Hpush. rewrite <- Hpush in Hs.
           exact (ev_trans _ _ _ Hs (sweepCAfter1_spec ts (push011RepR 1 rs))).
        -- cbn [fst]; cbn [snd].
           pose proof (encL_decPairL 2 o c ts) as Hd.
           rewrite <- Hd, encL_pushLP, encR_push011RepR. nat_norm.
           rewrite !lpow_1, (pWord_2_o_pos (N.to_nat o) ltac:(lia)), app_str.
           exact (step_c_001 _ (encR rs)).
  - cbn [sweepC]; cbn [fst]; cbn [snd].
    rewrite <- encL_decMidL, encR_push011RepR. nat_norm.
    assert (Hmid : wLM (N.to_nat p) *> encL (decMidL p c ts) =
      (wZ ^^ (2 * (N.to_nat p + 1))) *> encL (LPair 1 1 0 :: LPair 1 0 0 :: decMidL p c ts)).
    { unfold wLM. rewrite app_str. cbn [encL]. nat_norm.
      rewrite pWord_1_1, pWord_1_0, !lpow_1. reflexivity. }
    rewrite Hmid. exact (step_c_001_pow (2 * (N.to_nat p + 1)) _ (encR rs)).
Qed.

Lemma sweepD_spec (ls : list LTok) : forall (rs : list RTok),
  let res := sweepD ls rs in
  fst (popBitL (fst res)) = S0 /\
  cfgD (encL ls) (encR rs) -->* cfgD (encL (fst res)) (encR (snd res)).
Proof.
  induction ls as [|[z o c | p c] ts IH]; intros rs.
  - split; [reflexivity | apply evstep_refl].
  - cbn [sweepD]. destruct (N.eqb z 0) eqn:Hz0.
    + apply N_eqb_eq_true in Hz0; subst z.
      destruct (IH (pushOnesR ((o + 1) * (c + 1)) rs)) as [Hpop Hr2].
      split; [exact Hpop |].
      cbn [encL]. nat_norm. rewrite pWord_zero_eq, lpow_mul_eq.
      pose proof (step_d_ones ((N.to_nat o + 1) * (N.to_nat c + 1)) (encL ts) (encR rs)) as Hs.
      pose proof (encR_pushOnesR ((o + 1) * (c + 1)) rs) as Hpush.
      nat_norm. rewrite <- Hpush in Hs.
      exact (ev_trans _ _ _ Hs Hr2).
    + split; [| apply evstep_refl].
      cbn [fst]. unfold popBitL; cbn [normL]. rewrite Hz0. reflexivity.
  - cbn [sweepD]; split; [reflexivity | apply evstep_refl].
Qed.

Lemma sweepBAfter11_spec (ts : list RTok) : forall (ls : list LTok),
  let res := sweepBAfter11 ts ls in
  cfgB (encL ls) ([S1; S1] *> encR ts) -->* cfgB (encL (fst res)) (encR (snd res)).
Proof.
  induction ts as [|[z2 o2 c2 | p c] ts2 IH]; intros ls.
  - cbn [sweepBAfter11]; cbn [fst]; cbn [snd]; cbn [encR].
    rewrite encL_push100RepL. nat_norm. rewrite lpow_1.
    replace ([S1; S1] *> const S0) with ([S1; S1; S0] *> const S0)
      by (simpl; rewrite cons_zero_const0; reflexivity).
    exact (step_b_110 (encL ls) (const S0)).
  - cbn [sweepBAfter11].
    destruct (N.eqb z2 0) eqn:Hz0.
    + apply N_eqb_eq_true in Hz0; subst z2.
      cbn [fst]; cbn [snd].
      rewrite encR_pushRP. nat_norm.
      rewrite pWord_0_1, lpow_1. apply evstep_refl.
    + apply N_eqb_false_nat in Hz0.
      destruct (N.eqb z2 1) eqn:Hz1.
      * apply N_eqb_eq_true in Hz1; subst z2.
        destruct (N.eqb o2 1) eqn:Ho1.
        -- apply N_eqb_eq_true in Ho1; subst o2.
           cbn [encR]. nat_norm. rewrite pWord_1_1.
           pose proof (step_b_110_pow (N.to_nat c2 + 1) (encL ls) (encR ts2)) as Hs.
           pose proof (encL_push100RepL (c2 + 1) ls) as Hpush.
           nat_norm. rewrite <- Hpush in Hs.
           exact (ev_trans _ _ _ Hs (IH (push100RepL (c2 + 1) ls))).
        -- cbn [fst]; cbn [snd].
           pose proof (encR_decPairR 1 o2 c2 ts2) as Hd.
           rewrite <- Hd, encL_push100RepL, encR_pushRP. nat_norm.
           rewrite !lpow_1, (pWord_z_pos 1 (N.to_nat o2) ltac:(lia)), app_str.
           simpl (1 - 1).
           change ([S1; S1] *> ([S0] *> (pWord 0 (N.to_nat o2) *> encR (decPairR 1 o2 c2 ts2))))
             with ([S1; S1; S0] *> (pWord 0 (N.to_nat o2) *> encR (decPairR 1 o2 c2 ts2))).
           exact (step_b_110 (encL ls) _).
      * apply N_eqb_false_nat in Hz1.
        cbn [fst]; cbn [snd].
        rewrite <- encR_decPairR, encL_push100RepL, encR_pushRP. nat_norm.
        rewrite !lpow_1, (pWord_z_pos (N.to_nat z2) (N.to_nat o2) ltac:(lia)), app_str.
        change ([S1; S1] *> ([S0] *> (pWord (N.to_nat z2 - 1) (N.to_nat o2) *> encR (decPairR z2 o2 c2 ts2))))
          with ([S1; S1; S0] *> (pWord (N.to_nat z2 - 1) (N.to_nat o2) *> encR (decPairR z2 o2 c2 ts2))).
        exact (step_b_110 (encL ls) _).
  - cbn [sweepBAfter11]; cbn [fst]; cbn [snd].
    rewrite <- encR_decMidR, encL_push100RepL, encR_pushRP. nat_norm.
    rewrite pWord_0_0, lpow_1.
    replace (2 * (N.to_nat p + 1) + 2) with ((2 * (N.to_nat p + 1) + 1) + 1) by lia.
    unfold wRM at 1. rewrite app_str.
    pose proof (step_b_110_pow (2 * (N.to_nat p + 1) + 1) (encL ls) ([S0; S1] *> encR (decMidR p c ts2))) as H1.
    change ([S1; S1] *> ([S0; S1] *> encR (decMidR p c ts2)))
      with ([S1; S1; S0] *> ([S1] *> encR (decMidR p c ts2))) in H1.
    pose proof (step_b_110 (([S1; S0; S0] ^^ (2 * (N.to_nat p + 1) + 1)) *> encL ls)
      ([S1] *> encR (decMidR p c ts2))) as H2.
    rewrite <- str_lpow_S in H2.
    exact (ev_trans _ _ _ H1 H2).
Qed.

Lemma sweepB_spec (ls : list LTok) (rs : list RTok) :
  let res := sweepB ls rs in
  cfgB (encL ls) (encR rs) -->* cfgB (encL (fst res)) (encR (snd res)).
Proof.
  unfold sweepB. destruct rs as [|[z o c | p c] ts]; try apply evstep_refl.
  destruct (N.eqb z 0 &&! N.eqb o 1 &&! N.eqb c 0) eqn:H010; [| apply evstep_refl].
  repeat (apply Bool.andb_true_iff in H010 as [H010 ?]).
  apply N_eqb_eq_true in H010; subst z.
  match goal with H1 : N.eqb o 1 = true, H2 : N.eqb c 0 = true |- _ =>
    apply N_eqb_eq_true in H1; apply N_eqb_eq_true in H2; subst o c end.
  cbn [encR]. nat_norm. rewrite pWord_0_1, lpow_1.
  exact (sweepBAfter11_spec ts ls).
Qed.

Lemma sweepE_spec (ls : list LTok) (rs : list RTok) :
  let res := sweepE ls rs in
  cfgE (encL ls) (encR rs) -->* cfgE (encL (fst res)) (encR (snd res)).
Proof.
  revert ls. induction rs as [|[z o c | p c] ts IH]; intros ls.
  - apply evstep_refl.
  - cbn [sweepE]. destruct (N.eqb z 1) eqn:Hz1; [| apply evstep_refl].
    apply N_eqb_eq_true in Hz1; subst z.
    destruct (N.eqb o 0) eqn:Ho0.
    + apply N_eqb_eq_true in Ho0; subst o.
      cbn [encR]. nat_norm. rewrite pWord_1_0.
      pose proof (step_e_01_pow (N.to_nat c + 1) (encL ls) (encR ts)) as Hs.
      pose proof (encL_pushOnesL (2 * (c + 1)) ls) as Hpush.
      nat_norm. rewrite <- Hpush in Hs.
      exact (ev_trans _ _ _ Hs (IH (pushOnesL (2 * (c + 1)) ls))).
    + apply N_eqb_false_nat in Ho0.
      cbn [fst]; cbn [snd].
      pose proof (encR_decPairR 1 o c ts) as Hd.
      rewrite <- Hd, encL_pushOnesL, encR_pushRP. nat_norm.
      rewrite lpow_1, (pWord_1_o_pos (N.to_nat o) ltac:(lia)), app_str.
      replace ([S1] ^^ 2) with [S1; S1] by reflexivity.
      exact (step_e_01 (encL ls) _).
  - cbn [sweepE]; cbn [fst]; cbn [snd].
    rewrite <- encR_decMidR, encL_pushOnesL, encR_pushRP. nat_norm.
    rewrite pWord_0_0, lpow_1.
    replace ([S1] ^^ 2) with [S1; S1] by reflexivity.
    assert (Hrm : wRM (N.to_nat p) *> encR (decMidR p c ts) =
      [S0; S1] *> ([S1] *> encR (RPair 1 1 (2 * p + 1) :: RPair 1 0 0 :: decMidR p c ts))).
    { unfold wRM. replace (2 * (N.to_nat p + 1) + 1) with (1 + (2 * N.to_nat p + 2)) by lia.
      rewrite app_str, str_lpow_add, lpow_1.
      cbn [encR]. nat_norm.
      rewrite pWord_1_1, pWord_1_0, lpow_1.
      replace (2 * N.to_nat p + 1 + 1) with (2 * N.to_nat p + 2) by lia.
      reflexivity. }
    rewrite Hrm. exact (step_e_01 (encL ls) _).
Qed.

Lemma stepBase_spec (s : State) :
  match stepBase s with
  | Some s' => encode s -->* encode s'
  | None => halts tm766 (encode s)
  end.
Proof.
  destruct s as [[m ls] rs].
  destruct m.
  - (* mC *)
    cbn [stepBase].
    pose proof (sweepC_spec ls rs) as Hsw.
    destruct (sweepC ls rs) as [L1 R1]; cbn [fst] in Hsw; cbn [snd] in Hsw.
    pose proof (encL_popBitL L1) as Hp1.
    destruct (popBitL L1) as [b1 L2]; cbn [fst] in Hp1; cbn [snd] in Hp1.
    destruct b1.
    + (* b1 = S0 *)
      assert (Hs1 : cfgC (encL L1) (encR R1) -->* cfgD (encL L2) (encR (pushOnesR 1 R1))).
      { rewrite Hp1, encR_pushOnesR. nat_norm. unfold cfgC, cfgD; cbn [lpow app Str_app]; execute. }
      pose proof (sweepD_spec L2 (pushOnesR 1 R1)) as [Hpop0 HrD].
      destruct (sweepD L2 (pushOnesR 1 R1)) as [L3 R3]; cbn [fst] in Hpop0, HrD; cbn [snd] in HrD.
      pose proof (encL_popBitL L3) as Hp2.
      destruct (popBitL L3) as [b2 L4]; cbn [fst] in Hp2, Hpop0; cbn [snd] in Hp2.
      subst b2.
      pose proof (encL_popBitL L4) as Hp3.
      destruct (popBitL L4) as [b3 L5]; cbn [fst] in Hp3; cbn [snd] in Hp3.
      destruct b3.
      * (* b3 = S0 *)
        cbn [encode].
        assert (Hs2 : cfgD (encL L3) (encR R3) -->* cfgB (encL (pushOnesL 1 L5)) (encR (pushOnesR 1 R3))).
        { rewrite Hp2, Hp3, encL_pushOnesL, encR_pushOnesR. nat_norm.
          unfold cfgD, cfgB; cbn [lpow app Str_app]; execute. }
        exact (ev_trans _ _ _ (ev_trans _ _ _ Hsw Hs1) (ev_trans _ _ _ HrD Hs2)).
      * (* b3 = S1 *)
        cbn [encode].
        assert (Hs2 : cfgD (encL L3) (encR R3) -->* cfgC (encL L5) (encR (pushZerosR 1 (pushOnesR 1 R3)))).
        { rewrite Hp2, Hp3, encR_pushZerosR, encR_pushOnesR. nat_norm.
          unfold cfgD, cfgC; cbn [lpow app Str_app]; execute. }
        exact (ev_trans _ _ _ (ev_trans _ _ _ Hsw Hs1) (ev_trans _ _ _ HrD Hs2)).
    + (* b1 = S1 *)
      pose proof (encL_popBitL L2) as Hp2.
      destruct (popBitL L2) as [b2 L3]; cbn [fst] in Hp2; cbn [snd] in Hp2.
      destruct b2.
      * (* b2 = S0 *)
        cbn [encode].
        assert (Hs2 : cfgC (encL L1) (encR R1) -->* cfgC (encL L3) (encR (pushOnesR 2 R1))).
        { rewrite Hp1, Hp2, encR_pushOnesR. nat_norm.
          unfold cfgC; cbn [lpow app Str_app]; execute. }
        exact (ev_trans _ _ _ Hsw Hs2).
      * (* b2 = S1 *)
        cbn [encode].
        assert (Hs2 : cfgC (encL L1) (encR R1) -->* cfgE (encL (pushZerosL 1 L3)) (encR (pushOnesR 1 R1))).
        { rewrite Hp1, Hp2, encL_pushZerosL, encR_pushOnesR. nat_norm.
          unfold cfgC, cfgE; cbn [lpow app Str_app]; execute. }
        exact (ev_trans _ _ _ Hsw Hs2).
  - (* mB *)
    cbn [stepBase].
    pose proof (sweepB_spec ls rs) as Hsw.
    destruct (sweepB ls rs) as [L1 R1]; cbn [fst] in Hsw; cbn [snd] in Hsw.
    pose proof (encR_popBitR R1) as Hp1.
    destruct (popBitR R1) as [r1 Rt1]; cbn [fst] in Hp1; cbn [snd] in Hp1.
    destruct r1.
    + cbn [encode].
      assert (Hs1 : cfgB (encL L1) (encR R1) -->* cfgC (encL L1) (encR (pushOnesR 1 Rt1))).
      { rewrite Hp1, encR_pushOnesR. nat_norm. unfold cfgB, cfgC; cbn [lpow app Str_app]; execute. }
      exact (ev_trans _ _ _ Hsw Hs1).
    + cbn [encode].
      assert (Hs1 : cfgB (encL L1) (encR R1) -->* cfgE (encL (pushZerosL 1 L1)) (encR Rt1)).
      { rewrite Hp1, encL_pushZerosL. nat_norm. unfold cfgB, cfgE; cbn [lpow app Str_app]; execute. }
      exact (ev_trans _ _ _ Hsw Hs1).
  - (* mE *)
    cbn [stepBase].
    pose proof (sweepE_spec ls rs) as Hsw.
    destruct (sweepE ls rs) as [L1 R1]; cbn [fst] in Hsw; cbn [snd] in Hsw.
    pose proof (encR_popBitR R1) as Hp1.
    destruct (popBitR R1) as [r1 Rt1]; cbn [fst] in Hp1; cbn [snd] in Hp1.
    pose proof (encR_popBitR Rt1) as Hp2.
    destruct (popBitR Rt1) as [r2 Rt2]; cbn [fst] in Hp2; cbn [snd] in Hp2.
    destruct r1, r2.
    + (* S0, S0 -> mHalt *)
      cbn [encode].
      assert (Hs1 : cfgE (encL L1) (encR R1) -->* cfgHalt (encL (pushOnesL 1 L1)) (encR Rt2)).
      { rewrite Hp1, Hp2, encL_pushOnesL. nat_norm. unfold cfgE, cfgHalt; cbn [lpow app Str_app]; execute. }
      exact (ev_trans _ _ _ Hsw Hs1).
    + (* S0, S1 -> mE *)
      cbn [encode].
      assert (Hs1 : cfgE (encL L1) (encR R1) -->* cfgE (encL (pushOnesL 2 L1)) (encR Rt2)).
      { rewrite Hp1, Hp2, encL_pushOnesL. nat_norm. unfold cfgE; cbn [lpow app Str_app]; execute. }
      exact (ev_trans _ _ _ Hsw Hs1).
    + (* S1, S0 -> mB *)
      cbn [encode].
      assert (Hs1 : cfgE (encL L1) (encR R1) -->* cfgB (encL (pushOnesL 1 (pushZerosL 1 L1))) (encR Rt2)).
      { rewrite Hp1, Hp2, encL_pushOnesL, encL_pushZerosL. nat_norm.
        unfold cfgE, cfgB; cbn [lpow app Str_app]; execute. }
      exact (ev_trans _ _ _ Hsw Hs1).
    + (* S1, S1 -> mC *)
      cbn [encode].
      assert (Hs1 : cfgE (encL L1) (encR R1) -->* cfgC (encL (pushZerosL 1 L1)) (encR (pushZerosR 1 Rt2))).
      { rewrite Hp1, Hp2, encL_pushZerosL, encR_pushZerosR. nat_norm.
        unfold cfgE, cfgC; cbn [lpow app Str_app]; execute. }
      exact (ev_trans _ _ _ Hsw Hs1).
  - (* mHalt *)
    cbn [stepBase]; cbn [encode].
    apply halted_halts. reflexivity.
Qed.

(* ========================================================================= *)
(* Section 4: Super-Accelerator Macro Lemmas                                 *)
(* ========================================================================= *)

Local Open Scope nat_scope.

(* ---- 4.1 pair12_mB ---- *)

Lemma pair12_one (l r : side) :
  cfgB ([S1; S1] *> (wZ *> (wZ *> l))) ([S1; S1; S1; S1; S1] *> r) -->*
  cfgB ([S1; S1] *> l) ([S1; S1; S1; S1; S1] *> (wT *> (wT *> r))).
Proof. unfold cfgB, wZ, wT; cbn [Str_app]; execute. Qed.

Lemma pair12_pow (n : nat) : forall (l r : side),
  cfgB ([S1; S1] *> ((wZ ^^ (2 * n)) *> l)) ([S1; S1; S1; S1; S1] *> r) -->*
  cfgB ([S1; S1] *> l) ([S1; S1; S1; S1; S1] *> ((wT ^^ (2 * n)) *> r)).
Proof.
  induction n as [|n IH]; intros l r.
  - apply evstep_refl.
  - replace (2 * S n) with (2 + 2 * n) by lia.
    rewrite (str_lpow_add wZ 2 (2 * n) l).
    change ((wZ ^^ 2) *> ((wZ ^^ (2 * n)) *> l))
      with (wZ *> (wZ *> ((wZ ^^ (2 * n)) *> l))).
    pose proof (pair12_one ((wZ ^^ (2 * n)) *> l) r) as H1.
    pose proof (IH l (wT *> (wT *> r))) as H2.
    replace (wT *> (wT *> r)) with ((wT ^^ 2) *> r) in H2 by reflexivity.
    rewrite pow_append_pow in H2.
    replace (2 * n + 2) with (2 + 2 * n) in H2 by lia.
    exact (ev_trans _ _ _ H1 H2).
Qed.

(* ---- 4.2 down_D1 ---- *)

Lemma word_00_100_pow (k : nat) : forall (s : side),
  [S0; S0] *> (([S1; S0; S0] ^^ k) *> ([S1] *> s)) = (wZ ^^ (k + 1)) *> s.
Proof.
  induction k as [|k IH]; intros s.
  - reflexivity.
  - replace (S k) with (k + 1) by lia.
    rewrite str_lpow_S.
    change ([S0; S0] *> ([S1; S0; S0] *> (([S1; S0; S0] ^^ k) *> ([S1] *> s))))
      with (wZ *> ([S0; S0] *> (([S1; S0; S0] ^^ k) *> ([S1] *> s)))).
    rewrite IH, <- str_lpow_S. reflexivity.
Qed.

Lemma down_RM_pre (l rest : side) :
  cfgE ([S0; S1] *> l) ([S0; S1; S1; S0; S1; S1] *> rest) -->*
  cfgB ([S1] *> ([S0; S1; S1; S0; S1] *> l)) ([S1; S1] *> rest).
Proof. unfold cfgE, cfgB; cbn [Str_app]; execute. Qed.

Lemma down_RM_post (l r : side) :
  cfgB l ([S1; S1; S0; S1] *> r) -->*
  cfgE ([S0; S1] *> ([S0; S0] *> l)) r.
Proof. unfold cfgB, cfgE; cbn [Str_app]; execute. Qed.

Lemma down_RM_one (p : nat) (l r : side) :
  cfgE ([S0; S1] *> l) (wRM p *> r) -->*
  cfgE ([S0; S1] *> (wLM p *> l)) r.
Proof.
  assert (Hrm : wRM p *> r = [S0; S1; S1; S0; S1; S1] *> ((wT ^^ (2 * p + 1)) *> ([S0; S1] *> r))).
  { unfold wRM. replace (2 * (p + 1) + 1) with (2 + (2 * p + 1)) by lia.
    rewrite app_str, (str_lpow_add wT 2 (2 * p + 1)). reflexivity. }
  rewrite Hrm.
  pose proof (down_RM_pre l ((wT ^^ (2 * p + 1)) *> ([S0; S1] *> r))) as H1.
  pose proof (step_b_110_pow (2 * p + 1) ([S1] *> ([S0; S1; S1; S0; S1] *> l)) ([S0; S1] *> r)) as H2.
  change ([S1; S1] *> ([S0; S1] *> r)) with ([S1; S1; S0; S1] *> r) in H2.
  pose proof (down_RM_post (([S1; S0; S0] ^^ (2 * p + 1)) *> ([S1] *> ([S0; S1; S1; S0; S1] *> l))) r) as H3.
  assert (Hlm : [S0; S0] *> (([S1; S0; S0] ^^ (2 * p + 1)) *> ([S1] *> ([S0; S1; S1; S0; S1] *> l))) = wLM p *> l).
  { rewrite word_00_100_pow. unfold wLM. rewrite app_str.
    replace (2 * p + 1 + 1) with (2 * (p + 1)) by lia. reflexivity. }
  rewrite Hlm in H3.
  exact (ev_trans _ _ _ (ev_trans _ _ _ H1 H2) H3).
Qed.

Lemma down_RM_pow (p k : nat) : forall (l r : side),
  cfgE ([S0; S1] *> l) ((wRM p ^^ k) *> r) -->*
  cfgE ([S0; S1] *> ((wLM p ^^ k) *> l)) r.
Proof.
  induction k as [|k IH]; intros l r.
  - apply evstep_refl.
  - replace (S k) with (k + 1) by lia.
    rewrite str_lpow_S.
    pose proof (down_RM_one p l ((wRM p ^^ k) *> r)) as H1.
    pose proof (IH (wLM p *> l) r) as H2.
    rewrite <- str_lpow_comm, <- str_lpow_S in H2.
    exact (ev_trans _ _ _ H1 H2).
Qed.

(* ---- 4.3 carry_ripple ---- *)

Lemma carry_sub1 (k0 : nat) (r : side) :
  cfgB ([S1] *> const S0) ([S1; S1] *> ((wT ^^ k0) *> ([S0; S1] *> r))) -->*
  cfgE ([S0; S1] *> ((wZ ^^ (k0 + 1)) *> const S0)) r.
Proof.
  pose proof (step_b_110_pow k0 ([S1] *> const S0) ([S0; S1] *> r)) as H1.
  change ([S1; S1] *> ([S0; S1] *> r)) with ([S1; S1; S0; S1] *> r) in H1.
  pose proof (down_RM_post (([S1; S0; S0] ^^ k0) *> ([S1] *> const S0)) r) as H2.
  rewrite word_00_100_pow in H2.
  exact (ev_trans _ _ _ H1 H2).
Qed.

Lemma carry_sub2_pre (l rest : side) :
  cfgE l ([S0; S1; S1; S0; S1; S1] *> rest) -->*
  cfgB ([S1] *> ([S0; S1; S1] *> l)) ([S1; S1] *> rest).
Proof. unfold cfgE, cfgB; cbn [Str_app]; execute. Qed.

Lemma carry_sub2 (m : nat) (l r : side) :
  cfgE l ((wT ^^ (m + 2)) *> ([S0; S1] *> r)) -->*
  cfgE ([S0; S1] *> ((wZ ^^ (m + 1)) *> ([S0; S1; S1] *> l))) r.
Proof.
  replace (m + 2) with (2 + m) by lia.
  rewrite (str_lpow_add wT 2 m ([S0; S1] *> r)).
  change ((wT ^^ 2) *> ((wT ^^ m) *> ([S0; S1] *> r)))
    with ([S0; S1; S1; S0; S1; S1] *> ((wT ^^ m) *> ([S0; S1] *> r))).
  pose proof (carry_sub2_pre l ((wT ^^ m) *> ([S0; S1] *> r))) as H1.
  pose proof (step_b_110_pow m ([S1] *> ([S0; S1; S1] *> l)) ([S0; S1] *> r)) as H2.
  change ([S1; S1] *> ([S0; S1] *> r)) with ([S1; S1; S0; S1] *> r) in H2.
  pose proof (down_RM_post (([S1; S0; S0] ^^ m) *> ([S1] *> ([S0; S1; S1] *> l))) r) as H3.
  rewrite word_00_100_pow in H3.
  exact (ev_trans _ _ _ (ev_trans _ _ _ H1 H2) H3).
Qed.

Lemma carry_turn_e_111 (s r : side) :
  cfgE ([S0; S1] *> s) ([S1; S1; S1] *> r) -->*
  cfgC (wZ *> s) ([S0; S1] *> r).
Proof. unfold cfgE, cfgC, wZ; cbn [Str_app]; execute. Qed.

Lemma carry_c_011_to_d (l u : side) :
  cfgC ([S0; S1; S1] *> l) u -->*
  cfgD l ([S1; S1; S1] *> u).
Proof. unfold cfgC, cfgD; cbn [Str_app]; execute. Qed.

Lemma carry_sub3 (m : nat) : forall (l r : side),
  cfgE l ((wT ^^ (m + 1)) *> ([S0; S1; S1; S1; S1] *> r)) -->*
  cfgD l ([S1; S1; S1] *> ((wT ^^ (m + 1)) *> ([S0; S1] *> r))).
Proof.
  induction m as [|m' _]; intros l r.
  - simpl (0 + 1). rewrite !lpow_1.
    unfold cfgE, cfgD, wT; cbn [Str_app]; execute.
  - replace (S m' + 1) with (m' + 2) by lia.
    change ([S0; S1; S1; S1; S1] *> r) with ([S0; S1] *> ([S1; S1; S1] *> r)).
    pose proof (carry_sub2 m' l ([S1; S1; S1] *> r)) as H1.
    pose proof (carry_turn_e_111 ((wZ ^^ (m' + 1)) *> ([S0; S1; S1] *> l)) r) as H2.
    rewrite <- str_lpow_S in H2.
    replace (m' + 1 + 1) with (m' + 2) in H2 by lia.
    pose proof (step_c_001_pow (m' + 2) ([S0; S1; S1] *> l) ([S0; S1] *> r)) as H3.
    pose proof (carry_c_011_to_d l ((wT ^^ (m' + 2)) *> ([S0; S1] *> r))) as H4.
    exact (ev_trans _ _ _ (ev_trans _ _ _ (ev_trans _ _ _ H1 H2) H3) H4).
Qed.

Lemma carry_sub3_p140 (l r : side) :
  cfgE l ([S0; S1; S1; S1; S1; S1] *> r) -->*
  cfgD l ([S1; S1; S1] *> (wT *> r)).
Proof. unfold cfgE, cfgD, wT; cbn [Str_app]; execute. Qed.

Lemma carry_d_01_to_c (s r : side) :
  cfgD ([S0; S1] *> s) ([S1; S1; S1] *> r) -->*
  cfgC s ([S0; S1; S1; S1; S1] *> r).
Proof. unfold cfgD, cfgC; cbn [Str_app]; execute. Qed.

Lemma carry_sub4 (m : nat) (l r : side) :
  cfgD ([S0; S1] *> ((wZ ^^ (m + 1)) *> ([S0; S1; S1] *> l))) ([S1; S1; S1] *> r) -->*
  cfgD l ([S1; S1; S1] *> ((wT ^^ (m + 1)) *> ([S0; S1; S1; S1; S1] *> r))).
Proof.
  pose proof (carry_d_01_to_c ((wZ ^^ (m + 1)) *> ([S0; S1; S1] *> l)) r) as H1.
  pose proof (step_c_001_pow (m + 1) ([S0; S1; S1] *> l) ([S0; S1; S1; S1; S1] *> r)) as H2.
  pose proof (carry_c_011_to_d l ((wT ^^ (m + 1)) *> ([S0; S1; S1; S1; S1] *> r))) as H3.
  exact (ev_trans _ _ _ (ev_trans _ _ _ H1 H2) H3).
Qed.

Lemma carry_c_def_to_b (u : side) :
  cfgC (const S0) u -->*
  cfgB ([S1] *> const S0) ([S1; S1] *> u).
Proof. unfold cfgC, cfgB; cbn [Str_app]; execute. Qed.

Lemma carry_sub5 (k0 : nat) (r : side) :
  cfgD ([S0; S1] *> ((wZ ^^ (k0 + 1)) *> const S0)) ([S1; S1; S1] *> r) -->*
  cfgB ([S1] *> const S0) ([S1; S1] *> ((wT ^^ (k0 + 1)) *> ([S0; S1; S1; S1; S1] *> r))).
Proof.
  pose proof (carry_d_01_to_c ((wZ ^^ (k0 + 1)) *> const S0) r) as H1.
  pose proof (step_c_001_pow (k0 + 1) (const S0) ([S0; S1; S1; S1; S1] *> r)) as H2.
  pose proof (carry_c_def_to_b ((wT ^^ (k0 + 1)) *> ([S0; S1; S1; S1; S1] *> r))) as H3.
  exact (ev_trans _ _ _ (ev_trans _ _ _ H1 H2) H3).
Qed.

Lemma carry_base_r0 (k0 : nat) (r : side) :
  cfgB ([S1] *> const S0) ([S1; S1] *> ((wT ^^ k0) *> ([S0; S1; S1; S1; S1] *> r))) -->*
  cfgB ([S1] *> const S0) ([S1; S1] *> ((wT ^^ (k0 + 2)) *> ([S0; S1] *> r))).
Proof.
  change ([S0; S1; S1; S1; S1] *> r) with ([S0; S1] *> ([S1; S1; S1] *> r)).
  pose proof (carry_sub1 k0 ([S1; S1; S1] *> r)) as H1.
  pose proof (carry_turn_e_111 ((wZ ^^ (k0 + 1)) *> const S0) r) as H2.
  rewrite <- str_lpow_S in H2.
  replace (k0 + 1 + 1) with (k0 + 2) in H2 by lia.
  pose proof (step_c_001_pow (k0 + 2) (const S0) ([S0; S1] *> r)) as H3.
  pose proof (carry_c_def_to_b ((wT ^^ (k0 + 2)) *> ([S0; S1] *> r))) as H4.
  exact (ev_trans _ _ _ (ev_trans _ _ _ (ev_trans _ _ _ H1 H2) H3) H4).
Qed.

Fixpoint encMidD1 (ms : list nat) (r : side) : side :=
  match ms with
  | [] => r
  | m :: ms' => (wT ^^ (m + 2)) *> ([S0; S1] *> encMidD1 ms' r)
  end.

Fixpoint encMidD4Out (ms : list nat) (r : side) : side :=
  match ms with
  | [] => r
  | m :: ms' => (wT ^^ (m + 1)) *> ([S0; S1; S1; S1; S1] *> encMidD4Out ms' r)
  end.

Lemma carryMid_gen (rIn rOut : side)
    (Hbase : forall l, cfgE l rIn -->* cfgD l ([S1; S1; S1] *> rOut)) :
  forall (ms : list nat) (l : side),
    cfgE l (encMidD1 ms rIn) -->* cfgD l ([S1; S1; S1] *> encMidD4Out ms rOut).
Proof.
  induction ms as [|m ms IH]; intros l.
  - exact (Hbase l).
  - cbn [encMidD1 encMidD4Out].
    exact (ev_trans _ _ _
      (carry_sub2 m l (encMidD1 ms rIn))
      (ev_trans _ _ _
        (IH ([S0; S1] *> ((wZ ^^ (m + 1)) *> ([S0; S1; S1] *> l))))
        (carry_sub4 m l (encMidD4Out ms rOut)))).
Qed.

Lemma carry_ripple_spec (k0 : nat) (ms : list nat) (mr : nat) (r : side) :
  cfgB ([S1] *> const S0)
    ([S1; S1] *> ((wT ^^ k0) *> ([S0; S1] *> encMidD1 ms ((wT ^^ (mr + 1)) *> ([S0; S1; S1; S1; S1] *> r))))) -->*
  cfgB ([S1] *> const S0)
    ([S1; S1] *> ((wT ^^ (k0 + 1)) *> ([S0; S1; S1; S1; S1] *> encMidD4Out ms ((wT ^^ (mr + 1)) *> ([S0; S1] *> r))))).
Proof.
  exact (ev_trans _ _ _
    (ev_trans _ _ _
      (carry_sub1 k0 _)
      (carryMid_gen _ _ (fun l => carry_sub3 mr l r) ms _))
    (carry_sub5 k0 _)).
Qed.

Fixpoint encMidD1RepRev (revMs : list (N * N)) (r : side) : side :=
  match revMs with
  | [] => r
  | (m, cnt) :: rest =>
    encMidD1RepRev rest ((((wT ^^ (N.to_nat m + 2)) ++ [S0; S1]) ^^ N.to_nat cnt) *> r)
  end.

Fixpoint encMidD4OutRepRev (revMs : list (N * N)) (r : side) : side :=
  match revMs with
  | [] => r
  | (m, cnt) :: rest =>
    encMidD4OutRepRev rest ((((wT ^^ (N.to_nat m + 1)) ++ [S0; S1; S1; S1; S1]) ^^ N.to_nat cnt) *> r)
  end.

Lemma carryMidRep_one (m : nat) (rIn rOut : side)
    (Hnext : forall l, cfgE l rIn -->* cfgD l ([S1; S1; S1] *> rOut)) :
  forall (cnt : nat) (l : side),
    cfgE l ((((wT ^^ (m + 2)) ++ [S0; S1]) ^^ cnt) *> rIn) -->*
    cfgD l ([S1; S1; S1] *> ((((wT ^^ (m + 1)) ++ [S0; S1; S1; S1; S1]) ^^ cnt) *> rOut)).
Proof.
  induction cnt as [|cnt IH]; intros l.
  - exact (Hnext l).
  - replace (S cnt) with (cnt + 1) by lia.
    rewrite !str_lpow_S, !app_str.
    exact (ev_trans _ _ _
      (carry_sub2 m l ((((wT ^^ (m + 2)) ++ [S0; S1]) ^^ cnt) *> rIn))
      (ev_trans _ _ _
        (IH ([S0; S1] *> ((wZ ^^ (m + 1)) *> ([S0; S1; S1] *> l))))
        (carry_sub4 m l ((((wT ^^ (m + 1)) ++ [S0; S1; S1; S1; S1]) ^^ cnt) *> rOut)))).
Qed.

Lemma carryMidRepRev_gen (revMs : list (N * N)) : forall (rIn rOut : side),
  (forall l, cfgE l rIn -->* cfgD l ([S1; S1; S1] *> rOut)) ->
  forall l, cfgE l (encMidD1RepRev revMs rIn) -->* cfgD l ([S1; S1; S1] *> encMidD4OutRepRev revMs rOut).
Proof.
  induction revMs as [|[m cnt] rest IH]; intros rIn rOut Hbase l.
  - exact (Hbase l).
  - cbn [encMidD1RepRev encMidD4OutRepRev].
    exact (IH _ _ (carryMidRep_one (N.to_nat m) rIn rOut Hbase (N.to_nat cnt)) l).
Qed.

Lemma carry_ripple_rep_rev_spec (k0 : nat) (revMs : list (N * N)) (rIn rOut : side)
    (Hbase : forall l, cfgE l rIn -->* cfgD l ([S1; S1; S1] *> rOut)) :
  cfgB ([S1] *> const S0) ([S1; S1] *> ((wT ^^ k0) *> ([S0; S1] *> encMidD1RepRev revMs rIn))) -->*
  cfgB ([S1] *> const S0) ([S1; S1] *> ((wT ^^ (k0 + 1)) *> ([S0; S1; S1; S1; S1] *> encMidD4OutRepRev revMs rOut))).
Proof.
  exact (ev_trans _ _ _
    (ev_trans _ _ _
      (carry_sub1 k0 _)
      (carryMidRepRev_gen revMs rIn rOut Hbase _))
    (carry_sub5 k0 _)).
Qed.

(* ---- 4.4 up_U01 & up_C ---- *)

Lemma up_LM_step1 (l r : side) :
  cfgC ([S0; S0; S1; S1] *> (wZ *> (wZ *> l))) ([S0; S1; S1; S1] *> r) -->*
  cfgB ([S1; S1] *> l) ([S1; S1; S1; S1; S1] *> (wT *> ([S0; S1; S1; S1] *> r))).
Proof. unfold cfgC, cfgB, wZ, wT; cbn [Str_app]; execute. Qed.

Lemma up_LM_step3 (l s : side) :
  cfgB ([S1; S1; S0; S1; S1; S0; S1] *> l) ([S1; S1; S1; S1; S1] *> s) -->*
  cfgE ([S0; S1; S0; S0; S1; S1] *> l) (wT *> (wT *> s)).
Proof. unfold cfgB, cfgE, wT; cbn [Str_app]; execute. Qed.

Lemma up_LM_step5 (k : nat) (l r : side) :
  cfgE ([S0; S1] *> ((wZ ^^ k) *> ([S0; S1; S1] *> ([S0; S1; S0; S0; S1; S1] *> l)))) ([S1; S1] *> r) -->*
  cfgC ((wZ ^^ (k + 1)) *> ([S0; S1; S1; S0; S1; S0; S0; S1; S1] *> l)) ([S0] *> r).
Proof.
  rewrite str_lpow_S.
  change ([S0; S1; S1] *> ([S0; S1; S0; S0; S1; S1] *> l))
    with ([S0; S1; S1; S0; S1; S0; S0; S1; S1] *> l).
  unfold cfgE, cfgC, wZ; cbn [Str_app]; execute.
Qed.

Lemma up_LM_step7 (l u : side) :
  cfgC ([S0; S1; S1; S0; S1; S0; S0; S1; S1] *> l) u -->*
  cfgC ([S0; S0; S1; S1] *> l) ([S0; S1; S1; S1; S1] *> u).
Proof. unfold cfgC; cbn [Str_app]; execute. Qed.

Lemma up_LM_one (p : nat) (l r : side) :
  cfgC ([S0; S0; S1; S1] *> (wLM p *> l)) ([S0; S1; S1; S1] *> r) -->*
  cfgC ([S0; S0; S1; S1] *> l) ([S0; S1; S1; S1; S1] *> ((wT ^^ (2 * (p + 1) + 1)) *> ([S0] *> r))).
Proof.
  assert (Hlm : wLM p *> l = wZ *> (wZ *> ((wZ ^^ (2 * p)) *> ([S0; S1; S1; S0; S1] *> l)))).
  { unfold wLM. replace (2 * (p + 1)) with (2 + 2 * p) by lia.
    rewrite app_str, (str_lpow_add wZ 2 (2 * p)). reflexivity. }
  rewrite Hlm.
  pose proof (up_LM_step1 ((wZ ^^ (2 * p)) *> ([S0; S1; S1; S0; S1] *> l)) r) as H1.
  pose proof (pair12_pow p ([S0; S1; S1; S0; S1] *> l) (wT *> ([S0; S1; S1; S1] *> r))) as H2.
  rewrite <- str_lpow_comm, <- str_lpow_S in H2.
  change ([S1; S1] *> ([S0; S1; S1; S0; S1] *> l)) with ([S1; S1; S0; S1; S1; S0; S1] *> l) in H2.
  pose proof (up_LM_step3 l ((wT ^^ (2 * p + 1)) *> ([S0; S1; S1; S1] *> r))) as H3.
  assert (Hwt3 : wT *> (wT *> ((wT ^^ (2 * p + 1)) *> ([S0; S1; S1; S1] *> r))) =
                 (wT ^^ ((2 * p + 1) + 2)) *> ([S0; S1] *> ([S1; S1] *> r))).
  { replace ((2 * p + 1) + 2) with (2 + (2 * p + 1)) by lia.
    rewrite (str_lpow_add wT 2 (2 * p + 1)). reflexivity. }
  rewrite Hwt3 in H3.
  pose proof (carry_sub2 (2 * p + 1) ([S0; S1; S0; S0; S1; S1] *> l) ([S1; S1] *> r)) as H4.
  replace ((2 * p + 1) + 1) with (2 * p + 2) in H4 by lia.
  pose proof (up_LM_step5 (2 * p + 2) l r) as H5.
  replace ((2 * p + 2) + 1) with (2 * p + 3) in H5 by lia.
  pose proof (step_c_001_pow (2 * p + 3) ([S0; S1; S1; S0; S1; S0; S0; S1; S1] *> l) ([S0] *> r)) as H6.
  pose proof (up_LM_step7 l ((wT ^^ (2 * p + 3)) *> ([S0] *> r))) as H7.
  replace (2 * p + 3) with (2 * (p + 1) + 1) in H5, H6, H7 by lia.
  exact (ev_trans _ _ _
    (ev_trans _ _ _
      (ev_trans _ _ _
        (ev_trans _ _ _ (ev_trans _ _ _ (ev_trans _ _ _ H1 H2) H3) H4)
        H5)
      H6)
    H7).
Qed.

Lemma up_LM_one_ge3 (p : nat) (l r : side) :
  cfgC ([S0; S0; S1; S1] *> (wLM p *> l)) ([S0; S1; S1; S1; S1] *> r) -->*
  cfgC ([S0; S0; S1; S1] *> l) ([S0; S1; S1; S1; S1] *> (wRM p *> r)).
Proof.
  change ([S0; S1; S1; S1; S1] *> r) with ([S0; S1; S1; S1] *> ([S1] *> r)).
  pose proof (up_LM_one p l ([S1] *> r)) as H.
  assert (Hout : (wT ^^ (2 * (p + 1) + 1)) *> ([S0] *> ([S1] *> r)) = wRM p *> r).
  { unfold wRM. rewrite app_str. reflexivity. }
  rewrite Hout in H. exact H.
Qed.

Lemma up_LM_pow_ge3 (p k : nat) : forall (l r : side),
  cfgC ([S0; S0; S1; S1] *> ((wLM p ^^ k) *> l)) ([S0; S1; S1; S1; S1] *> r) -->*
  cfgC ([S0; S0; S1; S1] *> l) ([S0; S1; S1; S1; S1] *> ((wRM p ^^ k) *> r)).
Proof.
  induction k as [|k IH]; intros l r.
  - apply evstep_refl.
  - replace (S k) with (k + 1) by lia.
    rewrite str_lpow_S.
    pose proof (up_LM_one_ge3 p ((wLM p ^^ k) *> l) r) as H1.
    pose proof (IH l (wRM p *> r)) as H2.
    rewrite <- str_lpow_comm, <- str_lpow_S in H2.
    exact (ev_trans _ _ _ H1 H2).
Qed.

Lemma u0_odd_finish (l u : side) :
  cfgB ([S1; S1; S0; S0; S1; S0; S1; S1; S0; S1] *> l) ([S1; S1; S1; S1; S1] *> u) -->*
  cfgC ([S1; S0; S1] *> l) ([S0; S1; S1; S1; S1; S1] *> (wT *> (wT *> u))).
Proof. unfold cfgB, cfgC, wT; cbn [Str_app]; execute. Qed.

Lemma u0_to_u1 (p : nat) (l r : side) :
  cfgC ([S0; S0; S1; S1] *> (wZ *> (wLM p *> l))) ([S0; S1; S1; S1; S1] *> r) -->*
  cfgC ([S1; S0; S1] *> l) ([S0; S1; S1; S1; S1; S1] *> ((wT ^^ (2 * p + 3)) *> ([S0; S1; S1; S1; S1] *> r))).
Proof.
  assert (HL : wZ *> (wLM p *> l) = wZ *> (wZ *> ((wZ ^^ (2 * p)) *> ([S0; S0; S1; S0; S1; S1; S0; S1] *> l)))).
  { unfold wLM. replace (2 * (p + 1)) with (1 + (2 * p + 1)) by lia.
    rewrite app_str, (str_lpow_add wZ 1 (2 * p + 1)), lpow_1, str_lpow_S, str_lpow_comm.
    reflexivity. }
  rewrite HL.
  change ([S0; S1; S1; S1; S1] *> r) with ([S0; S1; S1; S1] *> ([S1] *> r)) at 1.
  pose proof (up_LM_step1 ((wZ ^^ (2 * p)) *> ([S0; S0; S1; S0; S1; S1; S0; S1] *> l)) ([S1] *> r)) as H1.
  pose proof (pair12_pow p ([S0; S0; S1; S0; S1; S1; S0; S1] *> l) (wT *> ([S0; S1; S1; S1] *> ([S1] *> r)))) as H2.
  rewrite <- str_lpow_comm, <- str_lpow_S in H2.
  change ([S0; S1; S1; S1] *> ([S1] *> r)) with ([S0; S1; S1; S1; S1] *> r) in H2.
  change ([S1; S1] *> ([S0; S0; S1; S0; S1; S1; S0; S1] *> l))
    with ([S1; S1; S0; S0; S1; S0; S1; S1; S0; S1] *> l) in H2.
  pose proof (u0_odd_finish l ((wT ^^ (2 * p + 1)) *> ([S0; S1; S1; S1; S1] *> r))) as H3.
  assert (Hwt3 : wT *> (wT *> ((wT ^^ (2 * p + 1)) *> ([S0; S1; S1; S1; S1] *> r))) =
                 (wT ^^ (2 * p + 3)) *> ([S0; S1; S1; S1; S1] *> r)).
  { replace (2 * p + 3) with (2 + (2 * p + 1)) by lia.
    rewrite (str_lpow_add wT 2 (2 * p + 1)). reflexivity. }
  rewrite Hwt3 in H3.
  exact (ev_trans _ _ _ (ev_trans _ _ _ H1 H2) H3).
Qed.

Lemma u1_to_u0_bridge (l r : side) :
  cfgC ([S1; S0; S1] *> (wZ *> (wZ *> l))) ([S0; S1; S1; S1; S1; S1] *> r) -->*
  cfgC ([S0; S0; S1; S1] *> l) ([S0; S1; S1; S1; S1] *> ([S0; S1; S1; S1; S1; S1] *> r)).
Proof. unfold cfgC, wZ; cbn [Str_app]; execute. Qed.

Lemma u0_odd_01101 (l u : side) :
  cfgC ([S0; S0; S1; S1; S0; S0; S1; S0; S1; S1; S0; S1] *> l) ([S0; S1; S1; S1; S1] *> u) -->*
  cfgC ([S1; S0; S1] *> l) ([S0; S1; S1; S1; S1; S1] *> (wT *> ([S0; S1; S1; S1; S1] *> u))).
Proof. unfold cfgC, wT; cbn [Str_app]; execute. Qed.

Lemma u0_tail_01101 (l u : side) :
  cfgC ([S0; S0; S1; S1; S0; S1; S1; S0; S1] *> l) ([S0; S1; S1; S1; S1] *> u) -->*
  cfgC ([S0; S0; S1; S1] *> l) ([S0; S1; S1; S1; S1] *> (wT *> ([S0; S1] *> u))).
Proof. unfold cfgC, wT; cbn [Str_app]; execute. Qed.

Lemma u1_to_u1 (p : nat) (l r : side) :
  cfgC ([S1; S0; S1] *> (wZ *> (wLM p *> l))) ([S0; S1; S1; S1; S1; S1] *> r) -->*
  cfgC ([S1; S0; S1] *> l)
    ([S0; S1; S1; S1; S1; S1] *> ((wT ^^ (2 * p + 1)) *> ([S0; S1; S1; S1; S1] *> ([S0; S1; S1; S1; S1; S1] *> r)))).
Proof.
  destruct p as [|p'].
  - assert (HL : wZ *> (wLM 0 *> l) = wZ *> (wZ *> ([S0; S0; S1; S0; S1; S1; S0; S1] *> l))).
    { unfold wLM, wZ; cbn [Nat.add Nat.mul lpow app Str_app]; reflexivity. }
    rewrite HL. simpl (2 * 0 + 1); rewrite lpow_1.
    exact (ev_trans _ _ _
      (u1_to_u0_bridge ([S0; S0; S1; S0; S1; S1; S0; S1] *> l) r)
      (u0_odd_01101 l ([S0; S1; S1; S1; S1; S1] *> r))).
  - replace (S p') with (p' + 1) by lia.
    assert (HL : wZ *> (wLM (p' + 1) *> l) = wZ *> (wZ *> (wZ *> (wLM p' *> l)))).
    { unfold wLM. replace (2 * (p' + 1 + 1)) with (2 + 2 * (p' + 1)) by lia.
      rewrite !app_str, (str_lpow_add wZ 2 (2 * (p' + 1))). reflexivity. }
    rewrite HL.
    pose proof (u1_to_u0_bridge (wZ *> (wLM p' *> l)) r) as H1.
    pose proof (u0_to_u1 p' l ([S0; S1; S1; S1; S1; S1] *> r)) as H2.
    replace (2 * p' + 3) with (2 * (p' + 1) + 1) in H2 by lia.
    exact (ev_trans _ _ _ H1 H2).
Qed.

Lemma u1_to_u0 (p : nat) (l r : side) :
  cfgC ([S1; S0; S1] *> (wLM p *> l)) ([S0; S1; S1; S1; S1; S1] *> r) -->*
  cfgC ([S0; S0; S1; S1] *> l)
    ([S0; S1; S1; S1; S1] *> ((wT ^^ (2 * p + 1)) *> ([S0; S1] *> ([S0; S1; S1; S1; S1; S1] *> r)))).
Proof.
  destruct p as [|p'].
  - assert (HL : wLM 0 *> l = wZ *> (wZ *> ([S0; S1; S1; S0; S1] *> l))).
    { unfold wLM, wZ; cbn [Nat.add Nat.mul lpow app Str_app]; reflexivity. }
    rewrite HL. simpl (2 * 0 + 1); rewrite lpow_1.
    exact (ev_trans _ _ _
      (u1_to_u0_bridge ([S0; S1; S1; S0; S1] *> l) r)
      (u0_tail_01101 l ([S0; S1; S1; S1; S1; S1] *> r))).
  - replace (S p') with (p' + 1) by lia.
    assert (HL : wLM (p' + 1) *> l = wZ *> (wZ *> (wLM p' *> l))).
    { unfold wLM. replace (2 * (p' + 1 + 1)) with (2 + 2 * (p' + 1)) by lia.
      rewrite !app_str, (str_lpow_add wZ 2 (2 * (p' + 1))). reflexivity. }
    rewrite HL.
    pose proof (u1_to_u0_bridge (wLM p' *> l) r) as H1.
    pose proof (up_LM_one_ge3 p' l ([S0; S1; S1; S1; S1; S1] *> r)) as H2.
    assert (Hrm : wRM p' *> ([S0; S1; S1; S1; S1; S1] *> r) =
                  (wT ^^ (2 * (p' + 1) + 1)) *> ([S0; S1] *> ([S0; S1; S1; S1; S1; S1] *> r))).
    { unfold wRM. rewrite app_str. reflexivity. }
    rewrite Hrm in H2.
    exact (ev_trans _ _ _ H1 H2).
Qed.

Lemma up_c_lm_one (p : nat) (l r : side) :
  cfgC (wLM p *> l) r -->*
  cfgC l ([S0; S1; S1; S1; S1] *> ((wT ^^ (2 * (p + 1))) *> r)).
Proof.
  assert (HL : wLM p *> l = (wZ ^^ (2 * (p + 1))) *> ([S0; S1; S1] *> ([S0; S1] *> l))).
  { unfold wLM. rewrite app_str. reflexivity. }
  rewrite HL.
  exact (ev_trans _ _ _
    (ev_trans _ _ _
      (step_c_001_pow (2 * (p + 1)) ([S0; S1; S1] *> ([S0; S1] *> l)) r)
      (carry_c_011_to_d ([S0; S1] *> l) ((wT ^^ (2 * (p + 1))) *> r)))
    (carry_d_01_to_c l ((wT ^^ (2 * (p + 1))) *> r))).
Qed.

(* ---- 4.5 tower_S ---- *)

Fixpoint pow2 (n : nat) : nat :=
  match n with
  | O => 1
  | S n' => 2 * pow2 n'
  end.

Lemma pow2_pos (n : nat) : 1 <= pow2 n.
Proof. induction n as [|n IH]; simpl; lia. Qed.

Fixpoint towerOk (p2 : nat) (xs : list nat) : bool :=
  match xs with
  | [] => true
  | x :: xs' => Nat.leb p2 x &&! towerOk (2 * p2) xs'
  end.

Fixpoint encTowerD4 (k0 : nat) (xs : list nat) (r : side) : side :=
  match xs with
  | [] => (wT ^^ k0) *> ([S0; S1; S1; S1; S1] *> r)
  | kn :: rest => encTowerD4 k0 rest ((wT ^^ kn) *> ([S0; S1; S1; S1; S1] *> r))
  end.

Fixpoint subTower (p2 : nat) (xs : list nat) : list nat :=
  match xs with
  | [] => []
  | x :: xs' => (x - (p2 - 1)) :: subTower (2 * p2) xs'
  end.

Fixpoint shiftTower (p2 : nat) (xs : list nat) : list nat :=
  match xs with
  | [] => []
  | x :: xs' => (x - p2) :: shiftTower (2 * p2) xs'
  end.

Fixpoint encTowerD1Aux (k0 : nat) (xs : list nat) (r : side) : side :=
  match xs with
  | [] => (wT ^^ k0) *> ([S0; S1] *> r)
  | x :: xs' => encTowerD1Aux k0 xs' ((wT ^^ x) *> ([S0; S1] *> r))
  end.

Definition encTowerOut (k0 : nat) (revDs : list nat) (r : side) : side :=
  encTowerD1Aux (k0 + 3 * pow2 (length revDs) - 1) (subTower 1 revDs) r.

Lemma towerOk_mono (xs : list nat) : forall (p1 p2 : nat),
  p1 <= p2 -> towerOk p2 xs = true -> towerOk p1 xs = true.
Proof.
  induction xs as [|x xs IH]; intros p1 p2 Hp Hok; [reflexivity |].
  cbn [towerOk] in Hok |- *.
  apply Bool.andb_true_iff in Hok as [Hx Hok].
  apply Nat.leb_le in Hx.
  apply Bool.andb_true_iff; split.
  - apply Nat.leb_le; lia.
  - exact (IH (2 * p1) (2 * p2) ltac:(lia) Hok).
Qed.

Lemma towerOk_shift (xs : list nat) : forall (p2 : nat),
  towerOk (2 * p2) xs = true -> towerOk p2 (shiftTower p2 xs) = true.
Proof.
  induction xs as [|x xs IH]; intros p2 Hok; [reflexivity |].
  cbn [towerOk shiftTower] in Hok |- *.
  apply Bool.andb_true_iff in Hok as [Hx Hok].
  apply Nat.leb_le in Hx.
  apply Bool.andb_true_iff; split.
  - apply Nat.leb_le; lia.
  - exact (IH (2 * p2) Hok).
Qed.

Lemma subTower_shift (xs : list nat) : forall (p2 : nat),
  subTower p2 (shiftTower p2 xs) = subTower (2 * p2) xs.
Proof.
  induction xs as [|x xs IH]; intros p2; [reflexivity |].
  cbn [subTower shiftTower]. f_equal; [lia | apply IH].
Qed.

Lemma shiftTower_len (xs : list nat) : forall (p2 : nat),
  length (shiftTower p2 xs) = length xs.
Proof.
  induction xs as [|x xs IH]; intros p2; simpl; [reflexivity | rewrite IH; reflexivity].
Qed.

Fixpoint revSubMinus2 (p2 : nat) (xs acc : list nat) : list nat :=
  match xs with
  | [] => acc
  | x :: xs' => revSubMinus2 (2 * p2) xs' ((x - (p2 - 1) - 2) :: acc)
  end.

Lemma encTowerD1Aux_eq_encMidD1 (xs : list nat) :
  forall (p2 : nat) (acc : list nat) (k0 : nat) (r : side),
    1 <= p2 ->
    towerOk (2 * p2) xs = true ->
    encTowerD1Aux k0 (subTower p2 xs) (encMidD1 acc r) =
      (wT ^^ k0) *> ([S0; S1] *> encMidD1 (revSubMinus2 p2 xs acc) r).
Proof.
  induction xs as [|x xs IH]; intros p2 acc k0 r Hp1 Hok; [reflexivity |].
  cbn [towerOk] in Hok. apply Bool.andb_true_iff in Hok as [Hx Hok].
  apply Nat.leb_le in Hx.
  cbn [subTower encTowerD1Aux revSubMinus2].
  assert (Hrw : (wT ^^ (x - (p2 - 1))) *> ([S0; S1] *> encMidD1 acc r) =
                encMidD1 ((x - (p2 - 1) - 2) :: acc) r).
  { cbn [encMidD1]. replace ((x - (p2 - 1) - 2) + 2) with (x - (p2 - 1)) by lia. reflexivity. }
  rewrite Hrw.
  exact (IH (2 * p2) ((x - (p2 - 1) - 2) :: acc) k0 r ltac:(lia) Hok).
Qed.

Lemma encMidD4Out_eq_encTowerD4 (xs : list nat) :
  forall (p2 : nat) (acc : list nat) (k0 : nat) (r : side),
    1 <= p2 ->
    towerOk (2 * p2) xs = true ->
    encTowerD4 k0 (shiftTower p2 xs) (encMidD4Out acc r) =
      (wT ^^ k0) *> ([S0; S1; S1; S1; S1] *> encMidD4Out (revSubMinus2 p2 xs acc) r).
Proof.
  induction xs as [|x xs IH]; intros p2 acc k0 r Hp1 Hok; [reflexivity |].
  cbn [towerOk] in Hok. apply Bool.andb_true_iff in Hok as [Hx Hok].
  apply Nat.leb_le in Hx.
  cbn [shiftTower encTowerD4 revSubMinus2].
  assert (Hrw : (wT ^^ (x - p2)) *> ([S0; S1; S1; S1; S1] *> encMidD4Out acc r) =
                encMidD4Out ((x - (p2 - 1) - 2) :: acc) r).
  { cbn [encMidD4Out]. replace ((x - (p2 - 1) - 2) + 1) with (x - p2) by lia. reflexivity. }
  rewrite Hrw.
  exact (IH (2 * p2) ((x - (p2 - 1) - 2) :: acc) k0 r ltac:(lia) Hok).
Qed.

Lemma tower_S_spec_aux (n : nat) : forall (revDs : list nat) (k0 : nat) (r : side),
  length revDs = n ->
  towerOk 1 revDs = true ->
  cfgB ([S1] *> const S0) ([S1; S1] *> encTowerD4 k0 revDs r) -->*
  cfgB ([S1] *> const S0) ([S1; S1] *> encTowerOut k0 revDs r).
Proof.
  induction n as [|n IH]; intros [|kn rest] k0 r Hlen Hok; try discriminate.
  - unfold encTowerOut. cbn [encTowerD4 encTowerD1Aux subTower length pow2].
    replace (k0 + 3 * 1 - 1) with (k0 + 2) by lia.
    exact (carry_base_r0 k0 r).
  - injection Hlen as Hlen'.
    cbn [towerOk] in Hok. apply Bool.andb_true_iff in Hok as [Hkn1 Hok2].
    apply Nat.leb_le in Hkn1.
    replace (2 * 1) with 2 in Hok2 by lia.
    cbn [encTowerD4].
    assert (Hok1 : towerOk 1 rest = true) by exact (towerOk_mono rest 1 2 ltac:(lia) Hok2).
    pose proof (IH rest k0 ((wT ^^ kn) *> ([S0; S1; S1; S1; S1] *> r)) Hlen' Hok1) as H1.
    unfold encTowerOut in H1.
    pose proof (encTowerD1Aux_eq_encMidD1 rest 1 []
      (k0 + 3 * pow2 (length rest) - 1) ((wT ^^ kn) *> ([S0; S1; S1; S1; S1] *> r)) ltac:(lia) Hok2) as Hmid.
    cbn [encMidD1] in Hmid. rewrite Hmid in H1.
    set (mr := kn - 1).
    assert (Hkn_eq : kn = mr + 1) by lia.
    rewrite Hkn_eq in H1 |- *.
    pose proof (carry_ripple_spec (k0 + 3 * pow2 (length rest) - 1) (revSubMinus2 1 rest []) mr r) as H2.
    pose proof (encMidD4Out_eq_encTowerD4 rest 1 []
      ((k0 + 3 * pow2 (length rest) - 1) + 1) ((wT ^^ (mr + 1)) *> ([S0; S1] *> r)) ltac:(lia) Hok2) as Hd4.
    cbn [encMidD4Out] in Hd4. rewrite <- Hd4 in H2.
    assert (Hok_sh : towerOk 1 (shiftTower 1 rest) = true) by exact (towerOk_shift rest 1 Hok2).
    assert (Hlen_sh : length (shiftTower 1 rest) = n) by (rewrite shiftTower_len; exact Hlen').
    pose proof (IH (shiftTower 1 rest) ((k0 + 3 * pow2 (length rest) - 1) + 1)
      ((wT ^^ (mr + 1)) *> ([S0; S1] *> r)) Hlen_sh Hok_sh) as H3.
    assert (Hout_eq : encTowerOut ((k0 + 3 * pow2 (length rest) - 1) + 1) (shiftTower 1 rest)
                        ((wT ^^ (mr + 1)) *> ([S0; S1] *> r)) =
                      encTowerOut k0 ((mr + 1) :: rest) r).
    { unfold encTowerOut. cbn [subTower length pow2].
      rewrite shiftTower_len, (subTower_shift rest 1).
      pose proof (pow2_pos (length rest)) as Hp_pos.
      replace ((k0 + 3 * pow2 (length rest) - 1 + 1) + 3 * pow2 (length rest) - 1)
        with (k0 + 3 * (2 * pow2 (length rest)) - 1) by lia.
      replace (mr + 1 - (1 - 1)) with (mr + 1) by lia.
      reflexivity. }
    rewrite Hout_eq in H3.
    exact (ev_trans _ _ _ (ev_trans _ _ _ H1 H2) H3).
Qed.

Lemma tower_S_spec (revDs : list nat) (k0 : nat) (r : side) (Hok : towerOk 1 revDs = true) :
  cfgB ([S1] *> const S0) ([S1; S1] *> encTowerD4 k0 revDs r) -->*
  cfgB ([S1] *> const S0) ([S1; S1] *> encTowerOut k0 revDs r).
Proof. exact (tower_S_spec_aux (length revDs) revDs k0 r eq_refl Hok). Qed.

(* ---- 4.6 odo_S ---- *)

Fixpoint decOne (xs : list nat) : list nat :=
  match xs with
  | [] => []
  | x :: xs' => (x - 1) :: decOne xs'
  end.

Fixpoint revDecTwo (xs acc : list nat) : list nat :=
  match xs with
  | [] => acc
  | x :: xs' => revDecTwo xs' ((x - 2) :: acc)
  end.

Lemma decOne_len (xs : list nat) : length (decOne xs) = length xs.
Proof. induction xs as [|x xs IH]; simpl; [reflexivity | rewrite IH; reflexivity]. Qed.

Lemma subTower_decOne (xs : list nat) : forall (p2 : nat),
  1 <= p2 -> subTower p2 (decOne xs) = shiftTower p2 xs.
Proof.
  induction xs as [|x xs IH]; intros p2 Hp; [reflexivity |].
  cbn [decOne subTower shiftTower]. f_equal; [lia | exact (IH (2 * p2) ltac:(lia))].
Qed.

Lemma encTowerD1Aux_eq_encMidD1_decOne (xs : list nat) :
  forall (p2 : nat) (acc : list nat) (k0 : nat) (r : side),
    1 <= p2 ->
    towerOk p2 (decOne xs) = true ->
    encTowerD1Aux k0 xs (encMidD1 acc r) =
      (wT ^^ k0) *> ([S0; S1] *> encMidD1 (revDecTwo xs acc) r).
Proof.
  induction xs as [|x xs IH]; intros p2 acc k0 r Hp Hok; [reflexivity |].
  cbn [decOne towerOk] in Hok. apply Bool.andb_true_iff in Hok as [Hx Hok].
  apply Nat.leb_le in Hx.
  cbn [encTowerD1Aux revDecTwo].
  assert (Hrw : (wT ^^ x) *> ([S0; S1] *> encMidD1 acc r) = encMidD1 ((x - 2) :: acc) r).
  { cbn [encMidD1]. replace ((x - 2) + 2) with x by lia. reflexivity. }
  rewrite Hrw.
  exact (IH (2 * p2) ((x - 2) :: acc) k0 r ltac:(lia) Hok).
Qed.

Lemma encTowerD4_decOne_eq_encMidD4Out (xs : list nat) :
  forall (p2 : nat) (acc : list nat) (k0 : nat) (r : side),
    1 <= p2 ->
    towerOk p2 (decOne xs) = true ->
    encTowerD4 k0 (decOne xs) (encMidD4Out acc r) =
      (wT ^^ k0) *> ([S0; S1; S1; S1; S1] *> encMidD4Out (revDecTwo xs acc) r).
Proof.
  induction xs as [|x xs IH]; intros p2 acc k0 r Hp Hok; [reflexivity |].
  cbn [decOne towerOk] in Hok. apply Bool.andb_true_iff in Hok as [Hx Hok].
  apply Nat.leb_le in Hx.
  cbn [decOne encTowerD4 revDecTwo].
  assert (Hrw : (wT ^^ (x - 1)) *> ([S0; S1; S1; S1; S1] *> encMidD4Out acc r) =
                encMidD4Out ((x - 2) :: acc) r).
  { cbn [encMidD4Out]. replace ((x - 2) + 1) with (x - 1) by lia. reflexivity. }
  rewrite Hrw.
  exact (IH (2 * p2) ((x - 2) :: acc) k0 r ltac:(lia) Hok).
Qed.

Lemma carry_tower_gen (xs : list nat) (k0 : nat) (rIn rOut : side)
    (Hok : towerOk 1 (decOne xs) = true)
    (Hbase : forall l, cfgE l rIn -->* cfgD l ([S1; S1; S1] *> rOut)) :
  cfgB ([S1] *> const S0) ([S1; S1] *> encTowerD1Aux k0 xs rIn) -->*
  cfgB ([S1] *> const S0) ([S1; S1] *> encTowerD1Aux (k0 + 3 * pow2 (length xs)) (shiftTower 1 xs) rOut).
Proof.
  pose proof (encTowerD1Aux_eq_encMidD1_decOne xs 1 [] k0 rIn ltac:(lia) Hok) as Hin.
  cbn [encMidD1] in Hin. rewrite Hin.
  assert (H1 : cfgB ([S1] *> const S0) ([S1; S1] *> ((wT ^^ k0) *> ([S0; S1] *> encMidD1 (revDecTwo xs []) rIn))) -->*
               cfgB ([S1] *> const S0) ([S1; S1] *> ((wT ^^ (k0 + 1)) *> ([S0; S1; S1; S1; S1] *> encMidD4Out (revDecTwo xs []) rOut)))).
  { exact (ev_trans _ _ _
      (ev_trans _ _ _ (carry_sub1 k0 _) (carryMid_gen rIn rOut Hbase (revDecTwo xs []) _))
      (carry_sub5 k0 _)). }
  pose proof (encTowerD4_decOne_eq_encMidD4Out xs 1 [] (k0 + 1) rOut ltac:(lia) Hok) as Hmid.
  cbn [encMidD4Out] in Hmid. rewrite <- Hmid in H1.
  pose proof (tower_S_spec (decOne xs) (k0 + 1) rOut Hok) as H2.
  unfold encTowerOut in H2.
  rewrite decOne_len, (subTower_decOne xs 1 ltac:(lia)) in H2.
  pose proof (pow2_pos (length xs)) as Hp_pos.
  replace (k0 + 1 + 3 * pow2 (length xs) - 1) with (k0 + 3 * pow2 (length xs)) in H2 by lia.
  exact (ev_trans _ _ _ H1 H2).
Qed.

Inductive OdoItem : Type :=
  | OdoD1 (k : N)
  | OdoD4 (k : N)
  | OdoD5D1 (k : N)
  | OdoD5D4 (k : N).

Definition odo_carries (it : OdoItem) : nat :=
  match it with
  | OdoD1 _ => 0
  | OdoD4 _ => 1
  | OdoD5D1 _ => 1
  | OdoD5D4 _ => 2
  end.

Definition odo_keff (it : OdoItem) : nat :=
  match it with
  | OdoD1 k => N.to_nat k
  | OdoD4 k => N.to_nat k
  | OdoD5D1 k => N.to_nat k + 1
  | OdoD5D4 k => N.to_nat k + 1
  end.

Definition odo_encIn (it : OdoItem) (r : side) : side :=
  match it with
  | OdoD1 k => (wT ^^ N.to_nat k) *> ([S0; S1] *> r)
  | OdoD4 k => (wT ^^ N.to_nat k) *> ([S0; S1; S1; S1; S1] *> r)
  | OdoD5D1 k => [S0; S1; S1; S1; S1; S1] *> ((wT ^^ N.to_nat k) *> ([S0; S1] *> r))
  | OdoD5D4 k => [S0; S1; S1; S1; S1; S1] *> ((wT ^^ N.to_nat k) *> ([S0; S1; S1; S1; S1] *> r))
  end.

Fixpoint encOdoIn (k0 : nat) (xs : list OdoItem) (r : side) : side :=
  match xs with
  | [] => (wT ^^ k0) *> ([S0; S1; S1; S1; S1] *> r)
  | it :: rest => encOdoIn k0 rest (odo_encIn it r)
  end.

Fixpoint odoAcc (acc : nat) (xs : list OdoItem) : nat :=
  match xs with
  | [] => acc
  | it :: rest => odoAcc (2 * acc + odo_carries it) rest
  end.

Fixpoint subOdo (acc : nat) (xs : list OdoItem) : list nat :=
  match xs with
  | [] => []
  | it :: rest => (odo_keff it - acc) :: subOdo (2 * acc + odo_carries it) rest
  end.

Fixpoint odoOk (slack acc : nat) (xs : list OdoItem) : bool :=
  match xs with
  | [] => true
  | it :: rest =>
    Nat.leb (1 + acc + slack) (odo_keff it) &&!
    odoOk (2 * slack) (2 * acc + odo_carries it) rest
  end.

Lemma subOdo_len (xs : list OdoItem) : forall (acc : nat),
  length (subOdo acc xs) = length xs.
Proof.
  induction xs as [|it rest IH]; intros acc; simpl; [reflexivity | rewrite IH; reflexivity].
Qed.

Lemma odoAcc_add (xs : list OdoItem) : forall (acc c : nat),
  odoAcc (acc + c) xs = odoAcc acc xs + c * pow2 (length xs).
Proof.
  induction xs as [|it rest IH]; intros acc c; cbn [odoAcc length pow2].
  - lia.
  - replace (2 * (acc + c) + odo_carries it) with ((2 * acc + odo_carries it) + 2 * c) by lia.
    rewrite IH. nia.
Qed.

Lemma shiftTower_subOdo (xs : list OdoItem) : forall (p2 acc : nat),
  shiftTower p2 (subOdo acc xs) = subOdo (acc + p2) xs.
Proof.
  induction xs as [|it rest IH]; intros p2 acc; [reflexivity |].
  cbn [subOdo shiftTower]. f_equal; [lia |].
  rewrite IH. f_equal. lia.
Qed.

Lemma odoOk_mono (xs : list OdoItem) : forall (s1 s2 acc : nat),
  s1 <= s2 -> odoOk s2 acc xs = true -> odoOk s1 acc xs = true.
Proof.
  induction xs as [|it rest IH]; intros s1 s2 acc Hs Hok; [reflexivity |].
  cbn [odoOk] in Hok |- *.
  apply Bool.andb_true_iff in Hok as [Hk Hok].
  apply Nat.leb_le in Hk.
  apply Bool.andb_true_iff; split.
  - apply Nat.leb_le; lia.
  - exact (IH (2 * s1) (2 * s2) (2 * acc + odo_carries it) ltac:(lia) Hok).
Qed.

Lemma odoOk_shift (xs : list OdoItem) : forall (s a c : nat),
  odoOk s (a + c) xs = odoOk (s + c) a xs.
Proof.
  induction xs as [|it rest IH]; intros s a c; [reflexivity |].
  cbn [odoOk].
  replace (1 + (a + c) + s) with (1 + a + (s + c)) by lia.
  replace (2 * (a + c) + odo_carries it) with ((2 * a + odo_carries it) + 2 * c) by lia.
  replace (2 * (s + c)) with (2 * s + 2 * c) by lia.
  rewrite IH. reflexivity.
Qed.

Lemma towerOk_decOne_subOdo (xs : list OdoItem) : forall (p2 acc : nat),
  odoOk p2 acc xs = true -> towerOk p2 (decOne (subOdo acc xs)) = true.
Proof.
  induction xs as [|it rest IH]; intros p2 acc Hok; [reflexivity |].
  cbn [odoOk] in Hok. apply Bool.andb_true_iff in Hok as [Hk Hok].
  apply Nat.leb_le in Hk.
  cbn [subOdo decOne towerOk].
  apply Bool.andb_true_iff; split.
  - apply Nat.leb_le; lia.
  - exact (IH (2 * p2) (2 * acc + odo_carries it) Hok).
Qed.

Lemma wt_cons_pow (k : nat) (r : side) :
  wT *> ((wT ^^ k) *> r) = (wT ^^ (k + 1)) *> r.
Proof. symmetry. apply str_lpow_S. Qed.

Lemma odo_S_spec (revItems : list OdoItem) : forall (k0 : nat) (r : side),
  odoOk 0 0 revItems = true ->
  cfgB ([S1] *> const S0) ([S1; S1] *> encOdoIn k0 revItems r) -->*
  cfgB ([S1] *> const S0) ([S1; S1] *> encTowerD1Aux (k0 + 2 + 3 * odoAcc 0 revItems) (subOdo 0 revItems) r).
Proof.
  induction revItems as [|it rest IH]; intros k0 r Hok.
  - cbn [encOdoIn odoAcc subOdo encTowerD1Aux].
    replace (k0 + 2 + 3 * 0) with (k0 + 2) by lia.
    exact (carry_base_r0 k0 r).
  - cbn [odoOk] in Hok. apply Bool.andb_true_iff in Hok as [Hkeff Hrest].
    apply Nat.leb_le in Hkeff.
    simpl (2 * 0) in Hrest; simpl (0 + odo_carries it) in Hrest.
    replace (odo_carries it) with (0 + odo_carries it) in Hrest by lia.
    rewrite odoOk_shift in Hrest. simpl (0 + odo_carries it) in Hrest.
    assert (Hrest0 : odoOk 0 0 rest = true) by exact (odoOk_mono rest 0 (odo_carries it) 0 ltac:(lia) Hrest).
    cbn [encOdoIn odoAcc subOdo encTowerD1Aux].
    replace (odo_keff it - 0) with (odo_keff it) by lia.
    simpl (2 * 0).
    destruct it as [k | k | k | k]; cbn [odo_encIn odo_carries odo_keff] in Hkeff, Hrest |- *; simpl (0 + _) in *.
    + exact (IH k0 ((wT ^^ N.to_nat k) *> ([S0; S1] *> r)) Hrest0).
    + pose proof (IH k0 ((wT ^^ N.to_nat k) *> ([S0; S1; S1; S1; S1] *> r)) Hrest0) as H1.
      set (mr := N.to_nat k - 1).
      assert (Hk_eq : N.to_nat k = mr + 1) by lia.
      rewrite Hk_eq in H1 |- *.
      pose proof (towerOk_decOne_subOdo rest 1 0 Hrest) as Ht.
      pose proof (carry_tower_gen (subOdo 0 rest) (k0 + 2 + 3 * odoAcc 0 rest)
        ((wT ^^ (mr + 1)) *> ([S0; S1; S1; S1; S1] *> r)) ((wT ^^ (mr + 1)) *> ([S0; S1] *> r))
        Ht (fun l => carry_sub3 mr l r)) as H2.
      rewrite subOdo_len, (shiftTower_subOdo rest 1 0) in H2. simpl (0 + 1) in H2.
      assert (Hacc : k0 + 2 + 3 * odoAcc 0 rest + 3 * pow2 (length rest) = k0 + 2 + 3 * odoAcc 1 rest).
      { pose proof (odoAcc_add rest 0 1) as Ha. simpl (0 + 1) in Ha. lia. }
      rewrite Hacc in H2.
      exact (ev_trans _ _ _ H1 H2).
    + pose proof (IH k0 ([S0; S1; S1; S1; S1; S1] *> ((wT ^^ N.to_nat k) *> ([S0; S1] *> r))) Hrest0) as H1.
      pose proof (towerOk_decOne_subOdo rest 1 0 Hrest) as Ht.
      pose proof (carry_tower_gen (subOdo 0 rest) (k0 + 2 + 3 * odoAcc 0 rest)
        ([S0; S1; S1; S1; S1; S1] *> ((wT ^^ N.to_nat k) *> ([S0; S1] *> r)))
        (wT *> ((wT ^^ N.to_nat k) *> ([S0; S1] *> r)))
        Ht (fun l => carry_sub3_p140 l ((wT ^^ N.to_nat k) *> ([S0; S1] *> r)))) as H2.
      rewrite subOdo_len, (shiftTower_subOdo rest 1 0), wt_cons_pow in H2. simpl (0 + 1) in H2.
      assert (Hacc : k0 + 2 + 3 * odoAcc 0 rest + 3 * pow2 (length rest) = k0 + 2 + 3 * odoAcc 1 rest).
      { pose proof (odoAcc_add rest 0 1) as Ha. simpl (0 + 1) in Ha. lia. }
      rewrite Hacc in H2.
      exact (ev_trans _ _ _ H1 H2).
    + pose proof (IH k0 ([S0; S1; S1; S1; S1; S1] *> ((wT ^^ N.to_nat k) *> ([S0; S1; S1; S1; S1] *> r))) Hrest0) as H1.
      assert (Hrest1 : odoOk 1 0 rest = true) by exact (odoOk_mono rest 1 2 0 ltac:(lia) Hrest).
      pose proof (towerOk_decOne_subOdo rest 1 0 Hrest1) as Ht1.
      pose proof (carry_tower_gen (subOdo 0 rest) (k0 + 2 + 3 * odoAcc 0 rest)
        ([S0; S1; S1; S1; S1; S1] *> ((wT ^^ N.to_nat k) *> ([S0; S1; S1; S1; S1] *> r)))
        (wT *> ((wT ^^ N.to_nat k) *> ([S0; S1; S1; S1; S1] *> r)))
        Ht1 (fun l => carry_sub3_p140 l ((wT ^^ N.to_nat k) *> ([S0; S1; S1; S1; S1] *> r)))) as H2.
      rewrite subOdo_len, (shiftTower_subOdo rest 1 0), wt_cons_pow in H2. simpl (0 + 1) in H2.
      assert (Hrest1' : odoOk 1 1 rest = true).
      { pose proof (odoOk_shift rest 1 0 1) as Hs. simpl (0 + 1) in Hs. simpl (1 + 1) in Hs.
        rewrite Hs; exact Hrest. }
      pose proof (towerOk_decOne_subOdo rest 1 1 Hrest1') as Ht2.
      pose proof (carry_tower_gen (subOdo 1 rest)
        (k0 + 2 + 3 * odoAcc 0 rest + 3 * pow2 (length rest))
        ((wT ^^ (N.to_nat k + 1)) *> ([S0; S1; S1; S1; S1] *> r))
        ((wT ^^ (N.to_nat k + 1)) *> ([S0; S1] *> r))
        Ht2 (fun l => carry_sub3 (N.to_nat k) l r)) as H3.
      rewrite subOdo_len, (shiftTower_subOdo rest 1 1) in H3. simpl (1 + 1) in H3.
      assert (Hacc : k0 + 2 + 3 * odoAcc 0 rest + 3 * pow2 (length rest) + 3 * pow2 (length rest) =
                     k0 + 2 + 3 * odoAcc 2 rest).
      { pose proof (odoAcc_add rest 0 2) as Ha. simpl (0 + 2) in Ha. lia. }
      rewrite Hacc in H3.
      exact (ev_trans _ _ _ (ev_trans _ _ _ H1 H2) H3).
Qed.

Lemma odo_S_d5_spec (revItems : list OdoItem) (k0 : nat) (r : side)
    (Hok : odoOk 1 0 revItems = true) :
  cfgB ([S1] *> const S0) ([S1; S1] *> encOdoIn k0 revItems ([S0; S1; S1; S1; S1; S1] *> r)) -->*
  cfgB ([S1] *> const S0) ([S1; S1] *> encTowerD1Aux (k0 + 2 + 3 * odoAcc 1 revItems) (subOdo 1 revItems) (wT *> r)).
Proof.
  pose proof (odo_S_spec revItems k0 ([S0; S1; S1; S1; S1; S1] *> r)
    (odoOk_mono revItems 0 1 0 ltac:(lia) Hok)) as H1.
  pose proof (towerOk_decOne_subOdo revItems 1 0 Hok) as Ht.
  pose proof (carry_tower_gen (subOdo 0 revItems) (k0 + 2 + 3 * odoAcc 0 revItems)
    ([S0; S1; S1; S1; S1; S1] *> r) (wT *> r) Ht (fun l => carry_sub3_p140 l r)) as H2.
  rewrite subOdo_len, (shiftTower_subOdo revItems 1 0) in H2. simpl (0 + 1) in H2.
  assert (Hacc : k0 + 2 + 3 * odoAcc 0 revItems + 3 * pow2 (length revItems) =
                 k0 + 2 + 3 * odoAcc 1 revItems).
  { pose proof (odoAcc_add revItems 0 1) as Ha. simpl (0 + 1) in Ha. lia. }
  rewrite Hacc in H2.
  exact (ev_trans _ _ _ H1 H2).
Qed.

(* ========================================================================= *)
(* Section 5: Executable Super-Accelerator Dispatchers & Soundness           *)
(* ========================================================================= *)

Local Open Scope N_scope.

Definition pushD1R (k : N) (rs : list RTok) : list RTok :=
  if N.eqb k 0 then pushZerosR 1 (pushOnesR 1 rs)
  else
    let k' := k - 1 in
    match rs with
    | RPair z o c :: ts =>
      if N.eqb z 0 then
        push011RepR k (pushZerosR 1 (pushOnesR 1 rs))
      else if N.eqb z 1 &&! N.eqb o 0 then
        if N.leb 2 k' &&! N.even k' then RMid (N.div2 k' - 1) 0 :: RPair 1 0 c :: ts
        else RPair 1 1 k' :: RPair 1 0 (c + 1) :: ts
      else
        if N.leb 2 k' &&! N.even k' then RMid (N.div2 k' - 1) 0 :: rs
        else RPair 1 1 k' :: RPair 1 0 0 :: rs
    | _ =>
      if N.leb 2 k' &&! N.even k' then pushRM (N.div2 k' - 1) 1 rs
      else RPair 1 1 k' :: RPair 1 0 0 :: rs
    end.

Definition pushD4R (k : N) (rs : list RTok) : list RTok :=
  if N.eqb k 0 then pushZerosR 1 (pushOnesR 4 rs)
  else
    let k' := k - 1 in
    match rs with
    | RPair z o c :: ts =>
      if N.eqb z 0 then
        push011RepR k (pushZerosR 1 (pushOnesR 4 rs))
      else if N.eqb z 1 &&! N.eqb o 3 then
        RPair 1 1 k' :: RPair 1 3 (c + 1) :: ts
      else
        RPair 1 1 k' :: RPair 1 3 0 :: rs
    | _ => RPair 1 1 k' :: RPair 1 3 0 :: rs
    end.

Definition tryPair12MB (ls : list LTok) (rs : list RTok) : option State :=
  match normL ls with
  | LPair z1 o1 c1 :: lRest =>
    if N.eqb z1 0 &&! N.eqb o1 1 &&! N.eqb c1 0 then
      match normL lRest with
      | LPair z2 o2 c :: lt =>
        if N.eqb z2 2 &&! N.eqb o2 0 &&! N.leb 1 c then
          match normR rs with
          | RPair zr or_ cr :: rt =>
            if N.eqb zr 0 &&! N.leb 4 or_ then
              let n := N.div2 (c + 1) in
              let rem := if N.odd (c + 1) then 1 else 0 in
              let lA := pushLP 2 0 rem lt in
              let rA := decPairR 0 or_ cr rt in
              let rB := pushOnesR (or_ - 4) rA in
              let rC := push011RepR (2 * n) rB in
              Some (mB, pushOnesL 2 lA, pushOnesR 5 rC)
            else None
          | _ => None
          end
        else None
      | _ => None
      end
    else None
  | _ => None
  end.

Definition isDownD1Top (rs : list RTok) : bool :=
  match rs with
  | RMid _ _ :: _ => true
  | RPair z0 o0 c0 :: RPair z1 o1 _ :: _ =>
    N.eqb z0 1 &&! N.eqb o0 1 &&! N.eqb z1 1 &&! N.eqb o1 0 &&! N.odd c0
  | _ => false
  end.

Fixpoint consumeDownD1 (rt : list RTok) (lCur : list LTok) {struct rt} : list RTok * list LTok :=
  match rt with
  | RMid p c :: rt' => consumeDownD1 rt' (pushLMSem p (c + 1) lCur)
  | RPair z0 o0 c0 :: rt1 =>
    match rt1 with
    | RPair z1 o1 c1 :: rt' =>
      if N.eqb z0 1 &&! N.eqb o0 1 &&! N.eqb z1 1 &&! N.eqb o1 0 &&! N.odd c0 then
        let k := N.div2 c0 in
        let lNext :=
          if N.eqb k 0 then
            pushLP 2 0 1 (pushZerosL 1 (pushOnesL 2 (pushZerosL 1 (pushOnesL 1 lCur))))
          else
            pushLP 2 0 1 (pushLMSem (k - 1) 1 lCur) in
        if N.eqb c1 0 then consumeDownD1 rt' lNext
        else (RPair 1 0 (c1 - 1) :: rt', lNext)
      else (rt, lCur)
    | _ => (rt, lCur)
    end
  | [] => ([], lCur)
  end.

Definition tryDownD1 (ls : list LTok) (rs : list RTok) : option State :=
  if isDownD1Top rs then
    match normL ls with
    | LPair z ol cl :: lt =>
      if N.eqb z 1 then
        let l0 := pushOnesL ol (decPairL 1 ol cl lt) in
        let '(rRem, lEnd) := consumeDownD1 rs l0 in
        Some (mE, pushZerosL 1 (pushOnesL 1 lEnd), rRem)
      else None
    | _ => None
    end
  else None.

Definition hasU01Top (ls : list LTok) : bool :=
  match ls with
  | LMid _ _ :: _ => true
  | LPair z o c :: LMid _ _ :: _ => N.eqb z 2 &&! N.eqb o 0 &&! N.eqb c 0
  | _ => false
  end.

Fixpoint consumeUpU01 (isU1 : bool) (ls : list LTok) (rCur : list RTok) {struct ls}
    : bool * list LTok * list RTok :=
  match ls with
  | LMid p c :: lt =>
    if isU1 then
      let k := 2 * p + 1 in
      let r1 := pushD1R k (pushZerosR 1 (pushOnesR 5 rCur)) in
      consumeUpU01 false lt (pushRMSem p c r1)
    else
      consumeUpU01 false lt (pushRMSem p (c + 1) rCur)
  | LPair z o c0 :: lt1 =>
    match lt1 with
    | LMid p c :: lt =>
      if N.eqb z 2 &&! N.eqb o 0 &&! N.eqb c0 0 then
        if isU1 then
          let k := 2 * p + 1 in
          let r1 := pushD4R k (pushZerosR 1 (pushOnesR 5 rCur)) in
          if N.eqb c 0 then consumeUpU01 true lt r1
          else
            let r2 := pushD1R k (pushZerosR 1 (pushOnesR 5 r1)) in
            consumeUpU01 false lt (pushRMSem p (c - 1) r2)
        else
          let k := 2 * p + 3 in
          let r1 := pushD4R k rCur in
          if N.eqb c 0 then consumeUpU01 true lt r1
          else
            let k2 := 2 * p + 1 in
            let r2 := pushD1R k2 (pushZerosR 1 (pushOnesR 5 r1)) in
            consumeUpU01 false lt (pushRMSem p (c - 1) r2)
      else (isU1, ls, rCur)
    | _ => (isU1, ls, rCur)
    end
  | [] => (isU1, [], rCur)
  end.

Definition finishU01 (res : bool * list LTok * list RTok) : State :=
  let '(isU1, lRem, rEnd) := res in
  if isU1 then
    (mC, pushOnesL 1 (pushZerosL 1 (pushOnesL 1 lRem)), pushZerosR 1 (pushOnesR 5 rEnd))
  else
    (mC, pushZerosL 2 (pushOnesL 2 lRem), pushZerosR 1 (pushOnesR 4 rEnd)).

Definition tryUpU01 (ls : list LTok) (rs : list RTok) : option State :=
  match ls with
  | LPair z1 o1 c1 :: lRest =>
    if N.eqb z1 2 &&! N.eqb o1 1 &&! N.eqb c1 0 then
      match normR rs with
      | RPair zr or_ cr :: rt =>
        if N.eqb zr 1 then
          if N.eqb or_ 2 then
            match lRest with
            | LMid p0 c0 :: lt =>
              let cnt := 2 * (p0 + 1) + 1 in
              let r0 := pushZerosR 1 (decPairR 1 2 cr rt) in
              let r1 := pushRMSem p0 c0 (push011RepR cnt r0) in
              Some (finishU01 (consumeUpU01 false lt r1))
            | _ => None
            end
          else if N.leb 3 or_ then
            if hasU01Top lRest then
              let r0 := pushOnesR (or_ - 3) (decPairR 1 or_ cr rt) in
              Some (finishU01 (consumeUpU01 false lRest r0))
            else None
          else None
        else None
      | _ => None
      end
    else if N.eqb z1 0 &&! N.eqb o1 0 &&! N.eqb c1 0 then
      match lRest with
      | LPair z2 o2 c2 :: lRest2 =>
        if N.eqb z2 1 &&! N.eqb o2 0 &&! N.eqb c2 0 then
          match normR rs with
          | RPair zr or_ cr :: rt =>
            if N.eqb zr 1 &&! N.leb 4 or_ &&! hasU01Top lRest2 then
              let r0 := pushOnesR (or_ - 4) (decPairR 1 or_ cr rt) in
              Some (finishU01 (consumeUpU01 true lRest2 r0))
            else None
          | _ => None
          end
        else None
      | _ => None
      end
    else None
  | _ => None
  end.

Definition hasUpCTop (ls : list LTok) : bool :=
  match ls with
  | LMid _ _ :: _ => true
  | LPair z o _ :: LMid _ _ :: _ => N.eqb z 2 &&! N.eqb o 0
  | _ => false
  end.

Definition pushUpCLMFast (cntm1 n : N) (r : list RTok) : list RTok :=
  N.iter n (fun acc => RPair 1 3 0 :: RPair 1 1 cntm1 :: acc) r.

Definition pushUpCLM (cntm1 n : N) (r : list RTok) : list RTok :=
  if N.eqb n 0 then r
  else
    let n' := n - 1 in
    let needSlow :=
      match r with
      | RPair z o _ :: _ => N.eqb z 0 || (N.eqb z 1 &&! N.eqb o 1)
      | _ => false
      end in
    if needSlow then
      let r3 := pushZerosR 1 (pushOnesR 4 (push011RepR (cntm1 + 1) r)) in
      pushUpCLMFast cntm1 n' r3
    else
      pushUpCLMFast cntm1 n' (RPair 1 3 0 :: RPair 1 1 cntm1 :: r).

Fixpoint consumeUpC (ls : list LTok) (rs : list RTok) : list LTok * list RTok :=
  match ls with
  | LPair z o c :: lt =>
    if N.eqb z 2 &&! N.eqb o 0 then consumeUpC lt (push011RepR (c + 1) rs)
    else (ls, rs)
  | LMid p c :: lt =>
    consumeUpC lt (pushUpCLM (2 * p + 1) (c + 1) rs)
  | [] => ([], rs)
  end.

Definition tryUpC (ls : list LTok) (rs : list RTok) : option State :=
  if hasUpCTop ls then
    let '(lRem, rEnd) := consumeUpC ls rs in
    Some (mC, lRem, rEnd)
  else None.

Definition peelDigitR (rs : list RTok) : option (bool * N * list RTok) :=
  match rs with
  | RMid p c :: rt => Some (false, 2 * p + 2, decMidR p c rt)
  | RPair z0 o0 c0 :: RPair z1 o1 c1 :: rt =>
    if N.eqb z0 1 &&! N.eqb o0 1 &&! N.eqb z1 1 then
      if N.eqb o1 0 then Some (false, c0, decPairR 1 0 c1 rt)
      else if N.leb 3 o1 then Some (true, c0, pushOnesR (o1 - 3) (decPairR 1 o1 c1 rt))
      else None
    else None
  | _ => None
  end.

Fixpoint scanOdoAux (fuel : nat) (lim : N) (revItems : list OdoItem) (cur : list RTok)
    : list OdoItem * bool * list RTok :=
  match fuel with
  | O => (revItems, false, cur)
  | S fuel' =>
    if N.leb 1 lim then
      let isD5 :=
        match cur with
        | RPair z o _ :: _ => N.eqb z 1 &&! N.leb 4 o
        | _ => false
        end in
      if isD5 then
        match cur with
        | RPair _ o0 c0 :: rt =>
          let cur1 := pushOnesR (o0 - 4) (decPairR 1 o0 c0 rt) in
          match peelDigitR cur1 with
          | Some (true, km, cur2) =>
            if N.leb 2 lim then
              let k := km + 1 in
              let lim' := N.min (N.div2 (lim - 2)) k in
              scanOdoAux fuel' lim' (OdoD5D4 k :: revItems) cur2
            else (revItems, true, cur1)
          | Some (false, km, cur2) =>
            let k := km + 1 in
            let lim' := N.min (N.div2 (lim - 1)) k in
            scanOdoAux fuel' lim' (OdoD5D1 k :: revItems) cur2
          | None => (revItems, true, cur1)
          end
        | _ => (revItems, false, cur)
        end
      else
        match peelDigitR cur with
        | Some (true, km, cur1) =>
          let k := km + 1 in
          let lim' := N.min (N.div2 (lim - 1)) km in
          scanOdoAux fuel' lim' (OdoD4 k :: revItems) cur1
        | Some (false, km, cur1) =>
          let k := km + 1 in
          let lim' := N.min (N.div2 lim) km in
          scanOdoAux fuel' lim' (OdoD1 k :: revItems) cur1
        | None => (revItems, false, cur)
        end
    else (revItems, false, cur)
  end.

Definition odo_fuel : nat := Eval vm_compute in (Nat.pow 2 9 - 1)%nat.

Definition scanOdoFirst (cur : list RTok) : list OdoItem * bool * list RTok :=
  let isD5 :=
    match cur with
    | RPair z o _ :: _ => N.eqb z 1 &&! N.leb 4 o
    | _ => false
    end in
  if isD5 then
    match cur with
    | RPair _ o0 c0 :: rt =>
      let cur1 := pushOnesR (o0 - 4) (decPairR 1 o0 c0 rt) in
      match peelDigitR cur1 with
      | Some (true, km, cur2) =>
        let k := km + 1 in scanOdoAux odo_fuel k [OdoD5D4 k] cur2
      | Some (false, km, cur2) =>
        let k := km + 1 in scanOdoAux odo_fuel k [OdoD5D1 k] cur2
      | None => ([], true, cur1)
      end
    | _ => ([], false, cur)
    end
  else
    match peelDigitR cur with
    | Some (true, km, cur1) =>
      let k := km + 1 in scanOdoAux odo_fuel km [OdoD4 k] cur1
    | Some (false, km, cur1) =>
      let k := km + 1 in scanOdoAux odo_fuel km [OdoD1 k] cur1
    | None => ([], false, cur)
    end.

Fixpoint buildOdoOutR (acc : N) (xs : list OdoItem) (r : list RTok) : N * list RTok :=
  match xs with
  | [] => (acc, r)
  | it :: rest =>
    match it with
    | OdoD1 k => buildOdoOutR (2 * acc) rest (pushD1R (k - acc) r)
    | OdoD4 k => buildOdoOutR (2 * acc + 1) rest (pushD1R (k - acc) r)
    | OdoD5D1 k => buildOdoOutR (2 * acc + 1) rest (pushD1R (k + 1 - acc) r)
    | OdoD5D4 k => buildOdoOutR (2 * acc + 2) rest (pushD1R (k + 1 - acc) r)
    end
  end.

Fixpoint scanCarryAux (acc : list (N * N)) (rs : list RTok) {struct rs}
    : option (list (N * N) * option N * list RTok) :=
  match rs with
  | RMid p c :: rt => scanCarryAux ((2 * p + 1, c + 1) :: acc) rt
  | RPair z0 o0 c0 :: rt =>
    if N.eqb z0 1 &&! N.leb 4 o0 then
      Some (acc, None, pushOnesR (o0 - 4) (decPairR 1 o0 c0 rt))
    else
      match rt with
      | RPair z1 o1 c1 :: rt' =>
        if N.eqb z0 1 &&! N.eqb o0 1 &&! N.eqb z1 1 &&! N.leb 3 o1 then
          Some (acc, Some c0, pushOnesR (o1 - 3) (decPairR 1 o1 c1 rt'))
        else if N.eqb z0 1 &&! N.eqb o0 1 &&! N.leb 1 c0 &&!
                N.eqb z1 1 &&! N.eqb o1 0 &&! N.eqb c1 0 then
          scanCarryAux ((c0 - 1, 1) :: acc) rt'
        else None
      | _ => None
      end
  | [] => None
  end.

Definition pushD4RRep (k n : N) (r : list RTok) : list RTok :=
  N.iter n (pushD4R k) r.

Fixpoint buildCarryOutRev (revMs : list (N * N)) (r : list RTok) : list RTok :=
  match revMs with
  | [] => r
  | (m, cnt) :: rest => buildCarryOutRev rest (pushD4RRep (m + 1) cnt r)
  end.

Definition isStartL (ls : list LTok) : bool :=
  match ls with
  | [LPair z o c] => N.eqb z 0 &&! N.eqb o 0 &&! N.eqb c 0
  | _ => false
  end.

Definition tryMBHub (ls : list LTok) (rs : list RTok) : option State :=
  if isStartL ls then
    match normR rs with
    | RPair z0 o0 c0 :: rBody =>
      if N.eqb z0 0 &&! N.eqb o0 1 &&! N.eqb c0 0 then
        match peelDigitR rBody with
        | None => None
        | Some (true, km0, rAfter0) =>
          let k0 := km0 + 1 in
          match scanOdoFirst rAfter0 with
          | (revItems, false, rTail) =>
            let '(accFinal, rSub) := buildOdoOutR 0 revItems rTail in
            let k0New := k0 + 2 + 3 * accFinal in
            Some (mB, [LPair 0 0 0], pushOnesR 2 (pushD1R k0New rSub))
          | (revItems, true, rTail) =>
            let rWt := push011RepR 1 rTail in
            let '(accFinal, rSub) := buildOdoOutR 1 revItems rWt in
            let k0New := k0 + 2 + 3 * accFinal in
            Some (mB, [LPair 0 0 0], pushOnesR 2 (pushD1R k0New rSub))
          end
        | Some (false, km0, rAfter0) =>
          let k0 := km0 + 1 in
          match scanCarryAux [] rAfter0 with
          | None => None
          | Some (revMs, omr, rTail) =>
            let r1 :=
              match omr with
              | Some mr => pushD1R (mr + 1) rTail
              | None => push011RepR 1 rTail
              end in
            let r2 := buildCarryOutRev revMs r1 in
            Some (mB, [LPair 0 0 0], pushOnesR 2 (pushD4R (k0 + 1) r2))
          end
        end
      else None
    | _ => None
    end
  else None.

Local Open Scope nat_scope.

(* ---- Section 5 Soundness Proofs ---- *)

Lemma N_mul2_simpl (x : N) :
  N.to_nat (match x with 0%N => 0%N | N.pos q => N.pos q~0 end) = 2 * N.to_nat x.
Proof. change (match x with 0%N => 0%N | N.pos q => N.pos q~0 end) with (2 * x)%N. nlia. Qed.

Ltac nat_norm ::=
  repeat (
    rewrite N2Nat.inj_add in * ||
    rewrite N2Nat.inj_sub in * ||
    rewrite N2Nat.inj_mul in * ||
    rewrite N2Nat.inj_min in * ||
    rewrite N_mul2_simpl in *
  );
  repeat match goal with
  | |- context [N.to_nat (Npos ?p)] => progress change (N.to_nat (Npos p)) with (Pos.to_nat p)
  | H : context [N.to_nat (Npos ?p)] |- _ => progress change (N.to_nat (Npos p)) with (Pos.to_nat p) in H
  end;
  repeat change (N.to_nat 0%N) with 0 in *;
  repeat change (Pos.to_nat 1%positive) with 1 in *;
  repeat change (Pos.to_nat 2%positive) with 2 in *;
  repeat change (Pos.to_nat 3%positive) with 3 in *;
  repeat change (Pos.to_nat 4%positive) with 4 in *;
  repeat change (Pos.to_nat 5%positive) with 5 in *;
  repeat change (0 + 1) with 1 in *.

Lemma encR_pushD1R_mid_helper (k' : N) :
  N.leb 2 k' = true -> N.even k' = true ->
  2 * (N.to_nat (N.div2 k' - 1) + 1) + 1 = N.to_nat k' + 1.
Proof.
  intros H1 H2. apply N_leb_true_nat in H1. apply N_even_true_nat in H2. nlia.
Qed.

Lemma encR_pushD1R (k : N) (rs : list RTok) :
  encR (pushD1R k rs) = (wT ^^ N.to_nat k) *> ([S0; S1] *> encR rs).
Proof.
  unfold pushD1R. destruct (N.eqb k 0) eqn:Hk.
  - apply N_eqb_eq_true in Hk; subst k.
    rewrite encR_pushZerosR, encR_pushOnesR. nat_norm. reflexivity.
  - apply N_eqb_false_nat in Hk.
    assert (Hk1 : N.to_nat (k - 1) + 1 = N.to_nat k) by nlia.
    destruct rs as [|[z o c | pm cm] ts].
    + destruct (N.leb 2 (k - 1) &&! N.even (k - 1)) eqn:Hmid.
      * apply Bool.andb_true_iff in Hmid as [Hle Hev].
        rewrite encR_pushRM. pose proof (encR_pushD1R_mid_helper (k - 1) Hle Hev) as Hp.
        nat_norm. rewrite lpow_1. unfold wRM. rewrite Hp, Hk1, app_str. reflexivity.
      * cbn [encR]. nat_norm. rewrite pWord_1_1, pWord_1_0, lpow_1, Hk1. reflexivity.
    + destruct (N.eqb z 0) eqn:Hz0.
      * rewrite encR_push011RepR, encR_pushZerosR, encR_pushOnesR. nat_norm. reflexivity.
      * destruct (N.eqb z 1 &&! N.eqb o 0) eqn:Hz1o0.
        -- apply Bool.andb_true_iff in Hz1o0 as [Hz1 Ho0].
           apply N_eqb_eq_true in Hz1; apply N_eqb_eq_true in Ho0; subst z o.
           destruct (N.leb 2 (k - 1) &&! N.even (k - 1)) eqn:Hmid.
           ++ apply Bool.andb_true_iff in Hmid as [Hle Hev].
              change (encR (RMid (N.div2 (k - 1) - 1) 0 :: RPair 1 0 c :: ts))
                with ((wRM (N.to_nat (N.div2 (k - 1) - 1)) ^^ (N.to_nat 0 + 1)) *> encR (RPair 1 0 c :: ts)).
              pose proof (encR_pushD1R_mid_helper (k - 1) Hle Hev) as Hp.
              nat_norm. rewrite lpow_1. unfold wRM. rewrite Hp, Hk1, app_str. reflexivity.
           ++ cbn [encR]. nat_norm. rewrite pWord_1_1, pWord_1_0, Hk1.
              replace (N.to_nat c + 1 + 1) with ((N.to_nat c + 1) + 1) by lia.
              rewrite (str_lpow_S [S0; S1] (N.to_nat c + 1)). reflexivity.
        -- destruct (N.leb 2 (k - 1) &&! N.even (k - 1)) eqn:Hmid.
           ++ apply Bool.andb_true_iff in Hmid as [Hle Hev].
              change (encR (RMid (N.div2 (k - 1) - 1) 0 :: RPair z o c :: ts))
                with ((wRM (N.to_nat (N.div2 (k - 1) - 1)) ^^ (N.to_nat 0 + 1)) *> encR (RPair z o c :: ts)).
              pose proof (encR_pushD1R_mid_helper (k - 1) Hle Hev) as Hp.
              nat_norm. rewrite lpow_1. unfold wRM. rewrite Hp, Hk1, app_str. reflexivity.
           ++ change (encR (RPair 1 1 (k - 1) :: RPair 1 0 0 :: RPair z o c :: ts))
                with ((pWord (N.to_nat 1) (N.to_nat 1) ^^ (N.to_nat (k - 1) + 1)) *>
                      ((pWord (N.to_nat 1) (N.to_nat 0) ^^ (N.to_nat 0 + 1)) *> encR (RPair z o c :: ts))).
              nat_norm. rewrite pWord_1_1, pWord_1_0, lpow_1, Hk1. reflexivity.
    + destruct (N.leb 2 (k - 1) &&! N.even (k - 1)) eqn:Hmid.
      * apply Bool.andb_true_iff in Hmid as [Hle Hev].
        rewrite encR_pushRM. pose proof (encR_pushD1R_mid_helper (k - 1) Hle Hev) as Hp.
        nat_norm. rewrite lpow_1. unfold wRM. rewrite Hp, Hk1, app_str. reflexivity.
      * change (encR (RPair 1 1 (k - 1) :: RPair 1 0 0 :: RMid pm cm :: ts))
          with ((pWord (N.to_nat 1) (N.to_nat 1) ^^ (N.to_nat (k - 1) + 1)) *>
                ((pWord (N.to_nat 1) (N.to_nat 0) ^^ (N.to_nat 0 + 1)) *> encR (RMid pm cm :: ts))).
        nat_norm. rewrite pWord_1_1, pWord_1_0, lpow_1, Hk1. reflexivity.
Qed.

Lemma encR_pushD4R (k : N) (rs : list RTok) :
  encR (pushD4R k rs) = (wT ^^ N.to_nat k) *> ([S0; S1; S1; S1; S1] *> encR rs).
Proof.
  unfold pushD4R. destruct (N.eqb k 0) eqn:Hk.
  - apply N_eqb_eq_true in Hk; subst k.
    rewrite encR_pushZerosR, encR_pushOnesR. nat_norm. reflexivity.
  - apply N_eqb_false_nat in Hk.
    assert (Hk1 : N.to_nat (k - 1) + 1 = N.to_nat k) by nlia.
    destruct rs as [|[z o c | pm cm] ts].
    + cbn [encR]. nat_norm. rewrite pWord_1_1, pWord_1_3, lpow_1, Hk1. reflexivity.
    + destruct (N.eqb z 0) eqn:Hz0.
      * rewrite encR_push011RepR, encR_pushZerosR, encR_pushOnesR. nat_norm. reflexivity.
      * destruct (N.eqb z 1 &&! N.eqb o 3) eqn:Hz1o3.
        -- apply Bool.andb_true_iff in Hz1o3 as [Hz1 Ho3].
           apply N_eqb_eq_true in Hz1; apply N_eqb_eq_true in Ho3; subst z o.
           cbn [encR]. nat_norm. rewrite pWord_1_1, pWord_1_3, Hk1.
           replace (N.to_nat c + 1 + 1) with ((N.to_nat c + 1) + 1) by lia.
           rewrite (str_lpow_S [S0; S1; S1; S1; S1] (N.to_nat c + 1)). reflexivity.
        -- change (encR (RPair 1 1 (k - 1) :: RPair 1 3 0 :: RPair z o c :: ts))
             with ((pWord (N.to_nat 1) (N.to_nat 1) ^^ (N.to_nat (k - 1) + 1)) *>
                   ((pWord (N.to_nat 1) (N.to_nat 3) ^^ (N.to_nat 0 + 1)) *> encR (RPair z o c :: ts))).
           nat_norm. rewrite pWord_1_1, pWord_1_3, lpow_1, Hk1. reflexivity.
    + change (encR (RPair 1 1 (k - 1) :: RPair 1 3 0 :: RMid pm cm :: ts))
        with ((pWord (N.to_nat 1) (N.to_nat 1) ^^ (N.to_nat (k - 1) + 1)) *>
              ((pWord (N.to_nat 1) (N.to_nat 3) ^^ (N.to_nat 0 + 1)) *> encR (RMid pm cm :: ts))).
      nat_norm. rewrite pWord_1_1, pWord_1_3, lpow_1, Hk1. reflexivity.
Qed.

Lemma N_div2_odd_decomp (x : N) :
  N.to_nat x = 2 * N.to_nat (N.div2 x) + N.to_nat (if N.odd x then 1%N else 0%N).
Proof.
  destruct (N.odd x) eqn:Ho;
    [apply N_odd_true_nat in Ho | apply N_odd_false_nat in Ho]; nlia.
Qed.

Lemma pWord_0_ge (k o : nat) (s : side) :
  k <= o + 1 -> pWord 0 o *> s = ([S1] ^^ k) *> (([S1] ^^ (o + 1 - k)) *> s).
Proof.
  intros Hle. rewrite pWord_zero_eq.
  replace (o + 1) with (k + (o + 1 - k)) at 1 by lia.
  apply str_lpow_add.
Qed.

Lemma pWord_1_ge (k o : nat) (s : side) :
  k <= o + 1 -> pWord 1 o *> s = ([S0] ++ ([S1] ^^ k)) *> (([S1] ^^ (o + 1 - k)) *> s).
Proof.
  intros Hle. unfold pWord. rewrite lpow_1.
  replace (o + 1) with (k + (o + 1 - k)) at 1 by lia.
  rewrite (lpow_add_eq [S1] k), app_assoc, app_str. reflexivity.
Qed.

Lemma encR_pair1_ge3 (o c1 : N) (rt : list RTok) :
  N.leb 3 o = true ->
  encR (RPair 1 o c1 :: rt) = [S0; S1; S1; S1; S1] *> encR (pushOnesR (o - 3) (decPairR 1 o c1 rt)).
Proof.
  intros Ho. apply N_leb_true_nat in Ho.
  rewrite <- (encR_decPairR 1 o c1 rt), encR_pushOnesR. nat_norm.
  rewrite (pWord_1_ge 4 (N.to_nat o) _ ltac:(lia)).
  replace (N.to_nat o + 1 - 4) with (N.to_nat o - 3) by lia.
  reflexivity.
Qed.

Lemma encR_pair1_ge4 (o c0 : N) (rt : list RTok) :
  N.leb 4 o = true ->
  encR (RPair 1 o c0 :: rt) = [S0; S1; S1; S1; S1; S1] *> encR (pushOnesR (o - 4) (decPairR 1 o c0 rt)).
Proof.
  intros Ho. apply N_leb_true_nat in Ho.
  rewrite <- (encR_decPairR 1 o c0 rt), encR_pushOnesR. nat_norm.
  rewrite (pWord_1_ge 5 (N.to_nat o) _ ltac:(lia)).
  replace (N.to_nat o + 1 - 5) with (N.to_nat o - 4) by lia.
  reflexivity.
Qed.

Lemma tryPair12MB_sound (ls : list LTok) (rs : list RTok) (s' : State) :
  tryPair12MB ls rs = Some s' -> encode (mB, ls, rs) -->* encode s'.
Proof.
  unfold tryPair12MB.
  destruct (normL ls) as [|[z1 o1 c1 | ? ?] lRest] eqn:HL1; try discriminate.
  destruct (N.eqb z1 0 &&! N.eqb o1 1 &&! N.eqb c1 0) eqn:Hc1; [| discriminate].
  repeat (apply Bool.andb_true_iff in Hc1 as [Hc1 ?]).
  apply N_eqb_eq_true in Hc1; subst z1.
  match goal with H1 : N.eqb o1 1 = true, H2 : N.eqb c1 0 = true |- _ =>
    apply N_eqb_eq_true in H1; apply N_eqb_eq_true in H2; subst o1 c1 end.
  destruct (normL lRest) as [|[z2 o2 c | ? ?] lt] eqn:HL2; try discriminate.
  destruct (N.eqb z2 2 &&! N.eqb o2 0 &&! N.leb 1 c) eqn:Hc2; [| discriminate].
  repeat (apply Bool.andb_true_iff in Hc2 as [Hc2 ?]).
  apply N_eqb_eq_true in Hc2; subst z2.
  match goal with H1 : N.eqb o2 0 = true, H2 : N.leb 1 c = true |- _ =>
    apply N_eqb_eq_true in H1; apply N_leb_true_nat in H2; subst o2 end.
  destruct (normR rs) as [|[zr or_ cr | ? ?] rt] eqn:HR1; try discriminate.
  destruct (N.eqb zr 0 &&! N.leb 4 or_) eqn:Hr; [| discriminate].
  apply Bool.andb_true_iff in Hr as [Hzr Hor].
  apply N_eqb_eq_true in Hzr; apply N_leb_true_nat in Hor; subst zr.
  intros Hsome; injection Hsome as <-.
  cbn [encode].
  set (n := N.div2 (c + 1)%N).
  set (rem := if N.odd (c + 1)%N then 1%N else 0%N).
  assert (HL_enc : encL ls = [S1; S1] *> ((wZ ^^ (2 * N.to_nat n)) *> encL (pushLP 2 0 rem lt))).
  { rewrite <- (encL_normL ls), HL1.
    change (encL (LPair 0 1 0 :: lRest))
      with ((pWord (N.to_nat 0) (N.to_nat 1) ^^ (N.to_nat 0 + 1)) *> encL lRest).
    rewrite <- (encL_normL lRest), HL2.
    change (encL (LPair 2 0 c :: lt))
      with ((pWord (N.to_nat 2) (N.to_nat 0) ^^ (N.to_nat c + 1)) *> encL lt).
    rewrite encL_pushLP. nat_norm.
    rewrite pWord_0_1, pWord_2_0, lpow_1, pow_append_pow.
    pose proof (N_div2_odd_decomp (c + 1)%N) as Hdiv.
    fold n rem in Hdiv. nat_norm. rewrite <- Hdiv. reflexivity. }
  assert (HR_enc : encR rs = [S1; S1; S1; S1; S1] *> encR (pushOnesR (or_ - 4) (decPairR 0 or_ cr rt))).
  { rewrite <- (encR_normR rs), HR1, <- (encR_decPairR 0 or_ cr rt), encR_pushOnesR.
    nat_norm. rewrite (pWord_0_ge 5 (N.to_nat or_) _ ltac:(lia)).
    replace (N.to_nat or_ + 1 - 5) with (N.to_nat or_ - 4) by lia.
    reflexivity. }
  rewrite HL_enc, encL_pushOnesL, (encR_pushOnesR 5), encR_push011RepR, HR_enc.
  nat_norm.
  exact (pair12_pow (N.to_nat n) _ _).
Qed.

Lemma encL_down_even_d1 (k : N) (lCur : list LTok) :
  encL (if N.eqb k 0 then
          pushLP 2 0 1 (pushZerosL 1 (pushOnesL 2 (pushZerosL 1 (pushOnesL 1 lCur))))
        else
          pushLP 2 0 1 (pushLMSem (k - 1) 1 lCur)) =
  (wZ ^^ (2 * N.to_nat k + 1)) *> ([S0; S1; S1] *> ([S0; S1] *> encL lCur)).
Proof.
  destruct (N.eqb k 0) eqn:Hk.
  - apply N_eqb_eq_true in Hk; subst k.
    rewrite encL_pushLP, encL_pushZerosL, encL_pushOnesL, encL_pushZerosL, encL_pushOnesL.
    nat_norm. rewrite pWord_2_0, lpow_1. reflexivity.
  - apply N_eqb_false_nat in Hk.
    rewrite encL_pushLP, encL_pushLMSem. nat_norm.
    rewrite pWord_2_0, !lpow_1. unfold wLM. rewrite !app_str.
    replace (2 * (N.to_nat k - 1 + 1)) with (2 * N.to_nat k) by lia.
    rewrite <- str_lpow_S. reflexivity.
Qed.

Lemma consumeDownD1_spec_aux (n : nat) : forall (rt : list RTok) (lCur : list LTok),
  length rt <= n ->
  let res := consumeDownD1 rt lCur in
  cfgE ([S0; S1] *> encL lCur) (encR rt) -->*
  cfgE ([S0; S1] *> encL (snd res)) (encR (fst res)).
Proof.
  induction n as [|n IH]; intros rt lCur Hlen.
  - destruct rt; [apply evstep_refl | simpl in Hlen; lia].
  - destruct rt as [|[z0 o0 c0 | p c] rt1].
    + apply evstep_refl.
    + destruct rt1 as [|[z1 o1 c1 | ? ?] rt']; try apply evstep_refl.
      cbn [consumeDownD1].
      destruct (N.eqb z0 1 &&! N.eqb o0 1 &&! N.eqb z1 1 &&! N.eqb o1 0 &&! N.odd c0) eqn:Hcond;
        [| apply evstep_refl].
      repeat (apply Bool.andb_true_iff in Hcond as [Hcond ?]).
      apply N_eqb_eq_true in Hcond; subst z0.
      match goal with
      | H1 : N.eqb o0 1 = true, H2 : N.eqb z1 1 = true, H3 : N.eqb o1 0 = true, H4 : N.odd c0 = true |- _ =>
        apply N_eqb_eq_true in H1; apply N_eqb_eq_true in H2; apply N_eqb_eq_true in H3;
        subst o0 z1 o1; apply N_odd_true_nat in H4
      end.
      set (k := N.div2 c0).
      set (lNext := if N.eqb k 0 then
                      pushLP 2 0 1 (pushZerosL 1 (pushOnesL 2 (pushZerosL 1 (pushOnesL 1 lCur))))
                    else
                      pushLP 2 0 1 (pushLMSem (k - 1) 1 lCur)).
      assert (HR_enc : encR (RPair 1 1 c0 :: RPair 1 0 c1 :: rt') =
                       (wT ^^ (2 * N.to_nat k + 2)) *> ([S0; S1] *> encR (decPairR 1 0 c1 rt'))).
      { change (encR (RPair 1 1 c0 :: RPair 1 0 c1 :: rt'))
          with ((pWord (N.to_nat 1) (N.to_nat 1) ^^ (N.to_nat c0 + 1)) *> encR (RPair 1 0 c1 :: rt')).
        rewrite <- (encR_decPairR 1 0 c1 rt'). nat_norm.
        rewrite pWord_1_1, pWord_1_0.
        replace (N.to_nat c0 + 1) with (2 * N.to_nat k + 2) by (unfold k; lia).
        reflexivity. }
      pose proof (carry_sub2 (2 * N.to_nat k) ([S0; S1] *> encL lCur) (encR (decPairR 1 0 c1 rt'))) as Hstep.
      rewrite <- (encL_down_even_d1 k lCur) in Hstep. fold lNext in Hstep.
      rewrite HR_enc.
      unfold decPairR in Hstep |- *.
      destruct (N.eqb c1 0) eqn:Hc1.
      * exact (ev_trans _ _ _ Hstep (IH rt' lNext ltac:(simpl in Hlen; lia))).
      * cbn [fst snd]. exact Hstep.
    + cbn [consumeDownD1 encR].
      pose proof (down_RM_pow (N.to_nat p) (N.to_nat c + 1) (encL lCur) (encR rt1)) as H1.
      pose proof (encL_pushLMSem p (c + 1) lCur) as Hp.
      nat_norm. rewrite <- Hp in H1.
      exact (ev_trans _ _ _ H1 (IH rt1 (pushLMSem p (c + 1) lCur) ltac:(simpl in Hlen; lia))).
Qed.

Lemma consumeDownD1_spec (rt : list RTok) (lCur : list LTok) :
  let res := consumeDownD1 rt lCur in
  cfgE ([S0; S1] *> encL lCur) (encR rt) -->*
  cfgE ([S0; S1] *> encL (snd res)) (encR (fst res)).
Proof. exact (consumeDownD1_spec_aux (length rt) rt lCur (Nat.le_refl _)). Qed.

Lemma tryDownD1_sound (ls : list LTok) (rs : list RTok) (s' : State) :
  tryDownD1 ls rs = Some s' -> encode (mE, ls, rs) -->* encode s'.
Proof.
  unfold tryDownD1.
  destruct (isDownD1Top rs); [| discriminate].
  destruct (normL ls) as [|[z ol cl | ? ?] lt] eqn:HL; try discriminate.
  destruct (N.eqb z 1) eqn:Hz; [| discriminate].
  apply N_eqb_eq_true in Hz; subst z.
  pose proof (consumeDownD1_spec rs (pushOnesL ol (decPairL 1 ol cl lt))) as Hcd.
  destruct (consumeDownD1 rs (pushOnesL ol (decPairL 1 ol cl lt))) as [rRem lEnd].
  cbn [fst snd] in Hcd.
  intros Hsome; injection Hsome as <-.
  cbn [encode].
  assert (HL_enc : encL ls = [S0; S1] *> encL (pushOnesL ol (decPairL 1 ol cl lt))).
  { rewrite <- (encL_normL ls), HL, <- (encL_decPairL 1 ol cl lt), encL_pushOnesL.
    nat_norm. rewrite (pWord_1_ge 1 (N.to_nat ol) _ ltac:(lia)).
    replace (N.to_nat ol + 1 - 1) with (N.to_nat ol) by lia.
    reflexivity. }
  rewrite encL_pushZerosL, (encL_pushOnesL 1), HL_enc. nat_norm.
  exact Hcd.
Qed.

Definition encU01 (isU1 : bool) (ls : list LTok) (rs : list RTok) : Q * tape :=
  if isU1 then cfgC ([S1; S0; S1] *> encL ls) ([S0; S1; S1; S1; S1; S1] *> encR rs)
  else cfgC ([S0; S0; S1; S1] *> encL ls) ([S0; S1; S1; S1; S1] *> encR rs).

Lemma consumeUpU01_spec_aux (n : nat) : forall (ls : list LTok) (isU1 : bool) (rs : list RTok),
  length ls <= n ->
  let res := consumeUpU01 isU1 ls rs in
  encU01 isU1 ls rs -->* encU01 (fst (fst res)) (snd (fst res)) (snd res).
Proof.
  induction n as [|n IH]; intros ls isU1 rs Hlen.
  - destruct ls; [apply evstep_refl | simpl in Hlen; lia].
  - destruct ls as [|[z o c0 | p c] lt1].
    + apply evstep_refl.
    + destruct lt1 as [|[? ? ? | p c] lt]; try apply evstep_refl.
      cbn [consumeUpU01].
      destruct (N.eqb z 2 &&! N.eqb o 0 &&! N.eqb c0 0) eqn:Hcond; [| apply evstep_refl].
      repeat (apply Bool.andb_true_iff in Hcond as [Hcond ?]).
      apply N_eqb_eq_true in Hcond; subst z.
      match goal with H1 : N.eqb o 0 = true, H2 : N.eqb c0 0 = true |- _ =>
        apply N_eqb_eq_true in H1; apply N_eqb_eq_true in H2; subst o c0 end.
      assert (Hlen' : length lt <= n) by (simpl in Hlen; lia).
      destruct isU1.
      * cbn [encU01 encL]. nat_norm. rewrite pWord_2_0, lpow_1, str_lpow_S.
        set (r1 := pushD4R (2 * p + 1) (pushZerosR 1 (pushOnesR 5 rs))).
        pose proof (u1_to_u1 (N.to_nat p) ((wLM (N.to_nat p) ^^ N.to_nat c) *> encL lt) (encR rs)) as H1.
        assert (Hr1 : encR r1 = (wT ^^ (2 * N.to_nat p + 1)) *> ([S0; S1; S1; S1; S1] *> ([S0; S1; S1; S1; S1; S1] *> encR rs))).
        { unfold r1. rewrite encR_pushD4R, encR_pushZerosR, encR_pushOnesR. nat_norm. reflexivity. }
        rewrite <- Hr1 in H1.
        destruct (N.eqb c 0) eqn:Hc.
        -- apply N_eqb_eq_true in Hc; subst c. nat_norm.
           exact (ev_trans _ _ _ H1 (IH lt true r1 Hlen')).
        -- apply N_eqb_false_nat in Hc.
           replace (N.to_nat c) with ((N.to_nat c - 1) + 1) in H1 |- * by lia.
           rewrite str_lpow_S in H1 |- *.
           set (r2 := pushD1R (2 * p + 1) (pushZerosR 1 (pushOnesR 5 r1))).
           pose proof (u1_to_u0 (N.to_nat p) ((wLM (N.to_nat p) ^^ (N.to_nat c - 1)) *> encL lt) (encR r1)) as H2.
           assert (Hr2 : encR r2 = (wT ^^ (2 * N.to_nat p + 1)) *> ([S0; S1] *> ([S0; S1; S1; S1; S1; S1] *> encR r1))).
           { unfold r2. rewrite encR_pushD1R, encR_pushZerosR, encR_pushOnesR. nat_norm. reflexivity. }
           rewrite <- Hr2 in H2.
           pose proof (up_LM_pow_ge3 (N.to_nat p) (N.to_nat c - 1) (encL lt) (encR r2)) as H3.
           pose proof (encR_pushRMSem p (c - 1) r2) as Hpush.
           nat_norm. rewrite <- Hpush in H3.
           exact (ev_trans _ _ _ (ev_trans _ _ _ (ev_trans _ _ _ H1 H2) H3)
             (IH lt false (pushRMSem p (c - 1) r2) Hlen')).
      * cbn [encU01 encL]. nat_norm. rewrite pWord_2_0, lpow_1, str_lpow_S.
        set (r1 := pushD4R (2 * p + 3) rs).
        pose proof (u0_to_u1 (N.to_nat p) ((wLM (N.to_nat p) ^^ N.to_nat c) *> encL lt) (encR rs)) as H1.
        assert (Hr1 : encR r1 = (wT ^^ (2 * N.to_nat p + 3)) *> ([S0; S1; S1; S1; S1] *> encR rs)).
        { unfold r1. rewrite encR_pushD4R. nat_norm. reflexivity. }
        rewrite <- Hr1 in H1.
        destruct (N.eqb c 0) eqn:Hc.
        -- apply N_eqb_eq_true in Hc; subst c. nat_norm.
           exact (ev_trans _ _ _ H1 (IH lt true r1 Hlen')).
        -- apply N_eqb_false_nat in Hc.
           replace (N.to_nat c) with ((N.to_nat c - 1) + 1) in H1 |- * by lia.
           rewrite str_lpow_S in H1 |- *.
           set (r2 := pushD1R (2 * p + 1) (pushZerosR 1 (pushOnesR 5 r1))).
           pose proof (u1_to_u0 (N.to_nat p) ((wLM (N.to_nat p) ^^ (N.to_nat c - 1)) *> encL lt) (encR r1)) as H2.
           assert (Hr2 : encR r2 = (wT ^^ (2 * N.to_nat p + 1)) *> ([S0; S1] *> ([S0; S1; S1; S1; S1; S1] *> encR r1))).
           { unfold r2. rewrite encR_pushD1R, encR_pushZerosR, encR_pushOnesR. nat_norm. reflexivity. }
           rewrite <- Hr2 in H2.
           pose proof (up_LM_pow_ge3 (N.to_nat p) (N.to_nat c - 1) (encL lt) (encR r2)) as H3.
           pose proof (encR_pushRMSem p (c - 1) r2) as Hpush.
           nat_norm. rewrite <- Hpush in H3.
           exact (ev_trans _ _ _ (ev_trans _ _ _ (ev_trans _ _ _ H1 H2) H3)
             (IH lt false (pushRMSem p (c - 1) r2) Hlen')).
    + cbn [consumeUpU01].
      assert (Hlen' : length lt1 <= n) by (simpl in Hlen; lia).
      destruct isU1.
      * cbn [encU01 encL]. rewrite str_lpow_S.
        set (r1 := pushD1R (2 * p + 1) (pushZerosR 1 (pushOnesR 5 rs))).
        pose proof (u1_to_u0 (N.to_nat p) ((wLM (N.to_nat p) ^^ N.to_nat c) *> encL lt1) (encR rs)) as H1.
        assert (Hr1 : encR r1 = (wT ^^ (2 * N.to_nat p + 1)) *> ([S0; S1] *> ([S0; S1; S1; S1; S1; S1] *> encR rs))).
        { unfold r1. rewrite encR_pushD1R, encR_pushZerosR, encR_pushOnesR. nat_norm. reflexivity. }
        rewrite <- Hr1 in H1.
        pose proof (up_LM_pow_ge3 (N.to_nat p) (N.to_nat c) (encL lt1) (encR r1)) as H2.
        rewrite <- encR_pushRMSem in H2.
        exact (ev_trans _ _ _ (ev_trans _ _ _ H1 H2) (IH lt1 false (pushRMSem p c r1) Hlen')).
      * cbn [encU01 encL].
        pose proof (up_LM_pow_ge3 (N.to_nat p) (N.to_nat c + 1) (encL lt1) (encR rs)) as H1.
        pose proof (encR_pushRMSem p (c + 1) rs) as Hpush.
        nat_norm. rewrite <- Hpush in H1.
        exact (ev_trans _ _ _ H1 (IH lt1 false (pushRMSem p (c + 1) rs) Hlen')).
Qed.

Lemma consumeUpU01_spec (ls : list LTok) (isU1 : bool) (rs : list RTok) :
  let res := consumeUpU01 isU1 ls rs in
  encU01 isU1 ls rs -->* encU01 (fst (fst res)) (snd (fst res)) (snd res).
Proof. exact (consumeUpU01_spec_aux (length ls) ls isU1 rs (Nat.le_refl _)). Qed.

Lemma encode_finishU01 (res : bool * list LTok * list RTok) :
  encode (finishU01 res) = encU01 (fst (fst res)) (snd (fst res)) (snd res).
Proof.
  destruct res as [[isU1 lRem] rEnd]; cbn [fst snd finishU01].
  destruct isU1; cbn [encode encU01].
  - rewrite encL_pushOnesL, encL_pushZerosL, encL_pushOnesL, encR_pushZerosR, encR_pushOnesR.
    nat_norm. reflexivity.
  - rewrite encL_pushZerosL, encL_pushOnesL, encR_pushZerosR, encR_pushOnesR.
    nat_norm. reflexivity.
Qed.

Lemma tryUpU01_sound (ls : list LTok) (rs : list RTok) (s' : State) :
  tryUpU01 ls rs = Some s' -> encode (mC, ls, rs) -->* encode s'.
Proof.
  unfold tryUpU01.
  destruct ls as [|[z1 o1 c1 | ? ?] lRest]; try discriminate.
  destruct (N.eqb z1 2 &&! N.eqb o1 1 &&! N.eqb c1 0) eqn:Hc1.
  - repeat (apply Bool.andb_true_iff in Hc1 as [Hc1 ?]).
    apply N_eqb_eq_true in Hc1; subst z1.
    match goal with H1 : N.eqb o1 1 = true, H2 : N.eqb c1 0 = true |- _ =>
      apply N_eqb_eq_true in H1; apply N_eqb_eq_true in H2; subst o1 c1 end.
    destruct (normR rs) as [|[zr or_ cr | ? ?] rt] eqn:HR; try discriminate.
    destruct (N.eqb zr 1) eqn:Hzr; [| discriminate].
    apply N_eqb_eq_true in Hzr; subst zr.
    destruct (N.eqb or_ 2) eqn:Hor2.
    + apply N_eqb_eq_true in Hor2; subst or_.
      destruct lRest as [|[? ? ? | p0 c0] lt]; try discriminate.
      intros Hsome; injection Hsome as <-.
      rewrite encode_finishU01. cbn [encode].
      set (rAfter := decPairR 1 2 cr rt).
      set (r1 := pushRMSem p0 c0 (push011RepR (2 * (p0 + 1) + 1) (pushZerosR 1 rAfter))).
      assert (HL_enc : encL (LPair 2 1 0 :: LMid p0 c0 :: lt) =
                       [S0; S0; S1; S1] *> (wLM (N.to_nat p0) *> ((wLM (N.to_nat p0) ^^ N.to_nat c0) *> encL lt))).
      { cbn [encL]. nat_norm. rewrite lpow_1, str_lpow_S. reflexivity. }
      assert (HR_enc : encR rs = [S0; S1; S1; S1] *> encR rAfter).
      { rewrite <- (encR_normR rs), HR, <- (encR_decPairR 1 2 cr rt). reflexivity. }
      rewrite HL_enc, HR_enc.
      pose proof (up_LM_one (N.to_nat p0) ((wLM (N.to_nat p0) ^^ N.to_nat c0) *> encL lt) (encR rAfter)) as H1.
      pose proof (up_LM_pow_ge3 (N.to_nat p0) (N.to_nat c0) (encL lt)
        ((wT ^^ (2 * (N.to_nat p0 + 1) + 1)) *> ([S0] *> encR rAfter))) as H2.
      assert (Hr1_enc : encR r1 = (wRM (N.to_nat p0) ^^ N.to_nat c0) *>
                                  ((wT ^^ (2 * (N.to_nat p0 + 1) + 1)) *> ([S0] *> encR rAfter))).
      { unfold r1. rewrite encR_pushRMSem, encR_push011RepR, encR_pushZerosR. nat_norm. reflexivity. }
      rewrite <- Hr1_enc in H2.
      exact (ev_trans _ _ _ (ev_trans _ _ _ H1 H2) (consumeUpU01_spec lt false r1)).
    + destruct (N.leb 3 or_) eqn:Hor3; [| discriminate].
      destruct (hasU01Top lRest); [| discriminate].
      intros Hsome; injection Hsome as <-.
      rewrite encode_finishU01. cbn [encode].
      assert (HL_enc : encL (LPair 2 1 0 :: lRest) = [S0; S0; S1; S1] *> encL lRest).
      { cbn [encL]. nat_norm. rewrite lpow_1. reflexivity. }
      assert (HR_enc : encR rs = [S0; S1; S1; S1; S1] *> encR (pushOnesR (or_ - 3) (decPairR 1 or_ cr rt))).
      { rewrite <- (encR_normR rs), HR. exact (encR_pair1_ge3 or_ cr rt Hor3). }
      rewrite HL_enc, HR_enc.
      exact (consumeUpU01_spec lRest false _).
  - destruct (N.eqb z1 0 &&! N.eqb o1 0 &&! N.eqb c1 0) eqn:Hc0; [| discriminate].
    repeat (apply Bool.andb_true_iff in Hc0 as [Hc0 ?]).
    apply N_eqb_eq_true in Hc0; subst z1.
    match goal with H1 : N.eqb o1 0 = true, H2 : N.eqb c1 0 = true |- _ =>
      apply N_eqb_eq_true in H1; apply N_eqb_eq_true in H2; subst o1 c1 end.
    destruct lRest as [|[z2 o2 c2 | ? ?] lRest2]; try discriminate.
    destruct (N.eqb z2 1 &&! N.eqb o2 0 &&! N.eqb c2 0) eqn:Hc2; [| discriminate].
    repeat (apply Bool.andb_true_iff in Hc2 as [Hc2 ?]).
    apply N_eqb_eq_true in Hc2; subst z2.
    match goal with H1 : N.eqb o2 0 = true, H2 : N.eqb c2 0 = true |- _ =>
      apply N_eqb_eq_true in H1; apply N_eqb_eq_true in H2; subst o2 c2 end.
    destruct (normR rs) as [|[zr or_ cr | ? ?] rt] eqn:HR; try discriminate.
    destruct (N.eqb zr 1 &&! N.leb 4 or_ &&! hasU01Top lRest2) eqn:Hr4; [| discriminate].
    repeat (apply Bool.andb_true_iff in Hr4 as [Hr4 ?]).
    apply N_eqb_eq_true in Hr4; subst zr.
    match goal with H1 : N.leb 4 or_ = true |- _ => rename H1 into Hor4 end.
    intros Hsome; injection Hsome as <-.
    rewrite encode_finishU01. cbn [encode].
    assert (HL_enc : encL (LPair 0 0 0 :: LPair 1 0 0 :: lRest2) = [S1; S0; S1] *> encL lRest2).
    { cbn [encL]. nat_norm. rewrite pWord_0_0, pWord_1_0, !lpow_1. reflexivity. }
    assert (HR_enc : encR rs = [S0; S1; S1; S1; S1; S1] *> encR (pushOnesR (or_ - 4) (decPairR 1 or_ cr rt))).
    { rewrite <- (encR_normR rs), HR. exact (encR_pair1_ge4 or_ cr rt Hor4). }
    rewrite HL_enc, HR_enc.
    exact (consumeUpU01_spec lRest2 true _).
Qed.

Lemma Nat_iter_S_r {X : Type} (f : X -> X) (n : nat) (x : X) :
  Nat.iter (S n) f x = Nat.iter n f (f x).
Proof. cbn [Nat.iter]. apply Nat_iter_comm. Qed.

Lemma pushUpCLMFast_spec_nat (p : nat) (cntm1 : N)
    (Hcnt : N.to_nat cntm1 + 1 = 2 * (p + 1)) :
  forall (m : nat) (l : side) (rs : list RTok),
    cfgC ((wLM p ^^ m) *> l) (encR rs) -->*
    cfgC l (encR (Nat.iter m (fun acc => RPair 1 3 0 :: RPair 1 1 cntm1 :: acc) rs)).
Proof.
  induction m as [|m IH]; intros l rs.
  - apply evstep_refl.
  - rewrite Nat_iter_S_r.
    replace (S m) with (m + 1) by lia.
    rewrite str_lpow_S.
    pose proof (up_c_lm_one p ((wLM p ^^ m) *> l) (encR rs)) as H1.
    assert (Hr : [S0; S1; S1; S1; S1] *> ((wT ^^ (2 * (p + 1))) *> encR rs) =
                 encR (RPair 1 3 0 :: RPair 1 1 cntm1 :: rs)).
    { change (encR (RPair 1 3 0 :: RPair 1 1 cntm1 :: rs))
        with ((pWord (N.to_nat 1) (N.to_nat 3) ^^ (N.to_nat 0 + 1)) *>
              ((pWord (N.to_nat 1) (N.to_nat 1) ^^ (N.to_nat cntm1 + 1)) *> encR rs)).
      nat_norm. rewrite pWord_1_3, pWord_1_1, lpow_1, Hcnt. reflexivity. }
    rewrite Hr in H1.
    exact (ev_trans _ _ _ H1 (IH l (RPair 1 3 0 :: RPair 1 1 cntm1 :: rs))).
Qed.

Lemma pushUpCLMFast_spec (p n : N) (l : side) (rs : list RTok) :
  cfgC ((wLM (N.to_nat p) ^^ N.to_nat n) *> l) (encR rs) -->*
  cfgC l (encR (pushUpCLMFast (2 * p + 1) n rs)).
Proof.
  unfold pushUpCLMFast. rewrite N2Nat.inj_iter.
  apply pushUpCLMFast_spec_nat. nlia.
Qed.

Lemma pushUpCLM_spec (p n : N) (l : side) (rs : list RTok) :
  cfgC ((wLM (N.to_nat p) ^^ N.to_nat n) *> l) (encR rs) -->*
  cfgC l (encR (pushUpCLM (2 * p + 1) n rs)).
Proof.
  unfold pushUpCLM. destruct (N.eqb n 0) eqn:Hn.
  - apply N_eqb_eq_true in Hn; subst n. nat_norm. apply evstep_refl.
  - apply N_eqb_false_nat in Hn.
    set (needSlow := match rs with
                     | RPair z o _ :: _ => N.eqb z 0 || (N.eqb z 1 &&! N.eqb o 1)
                     | _ => false
                     end).
    destruct needSlow.
    + replace (N.to_nat n) with (N.to_nat (n - 1) + 1) by nlia.
      rewrite str_lpow_S.
      pose proof (up_c_lm_one (N.to_nat p) ((wLM (N.to_nat p) ^^ N.to_nat (n - 1)) *> l) (encR rs)) as H1.
      assert (Hr : [S0; S1; S1; S1; S1] *> ((wT ^^ (2 * (N.to_nat p + 1))) *> encR rs) =
                   encR (pushZerosR 1 (pushOnesR 4 (push011RepR (2 * p + 1 + 1) rs)))).
      { rewrite encR_pushZerosR, encR_pushOnesR, encR_push011RepR. nat_norm.
        replace (2 * N.to_nat p + 1 + 1) with (2 * (N.to_nat p + 1)) by lia.
        reflexivity. }
      rewrite Hr in H1.
      exact (ev_trans _ _ _ H1 (pushUpCLMFast_spec p (n - 1) l _)).
    + pose proof (pushUpCLMFast_spec p n l rs) as Hf.
      unfold pushUpCLMFast in Hf |- *.
      rewrite !N2Nat.inj_iter in Hf |- *.
      replace (N.to_nat n) with (S (N.to_nat (n - 1))) in Hf |- * by nlia.
      rewrite Nat_iter_S_r in Hf.
      exact Hf.
Qed.

Lemma consumeUpC_spec (ls : list LTok) : forall (rs : list RTok),
  let res := consumeUpC ls rs in
  cfgC (encL ls) (encR rs) -->* cfgC (encL (fst res)) (encR (snd res)).
Proof.
  induction ls as [|[z o c | p c] lt IH]; intros rs.
  - apply evstep_refl.
  - cbn [consumeUpC]. destruct (N.eqb z 2 &&! N.eqb o 0) eqn:H20; [| apply evstep_refl].
    apply Bool.andb_true_iff in H20 as [Hz Ho].
    apply N_eqb_eq_true in Hz; apply N_eqb_eq_true in Ho; subst z o.
    cbn [encL]. nat_norm. rewrite pWord_2_0.
    pose proof (step_c_001_pow (N.to_nat c + 1) (encL lt) (encR rs)) as H1.
    pose proof (encR_push011RepR (c + 1) rs) as Hpush.
    nat_norm. rewrite <- Hpush in H1.
    exact (ev_trans _ _ _ H1 (IH (push011RepR (c + 1) rs))).
  - cbn [consumeUpC encL].
    pose proof (pushUpCLM_spec p (c + 1) (encL lt) rs) as H1.
    nat_norm. try rewrite Nat.add_0_r in *.
    exact (ev_trans _ _ _ H1 (IH (pushUpCLM (2 * p + 1) (c + 1) rs))).
Qed.

Lemma tryUpC_sound (ls : list LTok) (rs : list RTok) (s' : State) :
  tryUpC ls rs = Some s' -> encode (mC, ls, rs) -->* encode s'.
Proof.
  unfold tryUpC. destruct (hasUpCTop ls); [| discriminate].
  pose proof (consumeUpC_spec ls rs) as Hcu.
  destruct (consumeUpC ls rs) as [lRem rEnd]; cbn [fst snd] in Hcu.
  intros Hsome; injection Hsome as <-.
  exact Hcu.
Qed.

Lemma peelDigitR_sound (rs : list RTok) (isD4 : bool) (km1 : N) (rRest : list RTok) :
  peelDigitR rs = Some (isD4, km1, rRest) ->
  encR rs = (wT ^^ (N.to_nat km1 + 1)) *>
            ((if isD4 then [S0; S1; S1; S1; S1] else [S0; S1]) *> encR rRest).
Proof.
  unfold peelDigitR.
  destruct rs as [|[z0 o0 c0 | p c] [|[z1 o1 c1 | ? ?] rt]]; try discriminate.
  - destruct (N.eqb z0 1 &&! N.eqb o0 1 &&! N.eqb z1 1) eqn:Hz; [| discriminate].
    repeat (apply Bool.andb_true_iff in Hz as [Hz ?]).
    apply N_eqb_eq_true in Hz; subst z0.
    match goal with H1 : N.eqb o0 1 = true, H2 : N.eqb z1 1 = true |- _ =>
      apply N_eqb_eq_true in H1; apply N_eqb_eq_true in H2; subst o0 z1 end.
    destruct (N.eqb o1 0) eqn:Ho1.
    + apply N_eqb_eq_true in Ho1; subst o1.
      intros Hsome; injection Hsome as <- <- <-.
      change (encR (RPair 1 1 c0 :: RPair 1 0 c1 :: rt))
        with ((pWord (N.to_nat 1) (N.to_nat 1) ^^ (N.to_nat c0 + 1)) *> encR (RPair 1 0 c1 :: rt)).
      rewrite <- (encR_decPairR 1 0 c1 rt). nat_norm.
      rewrite pWord_1_1, pWord_1_0. reflexivity.
    + destruct (N.leb 3 o1) eqn:Ho3; [| discriminate].
      intros Hsome; injection Hsome as <- <- <-.
      change (encR (RPair 1 1 c0 :: RPair 1 o1 c1 :: rt))
        with ((pWord (N.to_nat 1) (N.to_nat 1) ^^ (N.to_nat c0 + 1)) *> encR (RPair 1 o1 c1 :: rt)).
      rewrite (encR_pair1_ge3 o1 c1 rt Ho3). nat_norm.
      rewrite pWord_1_1. reflexivity.
  - intros Hsome; inversion Hsome; subst; clear Hsome.
    rewrite <- (encR_decMidR p c []). nat_norm.
    unfold wRM. rewrite app_str.
    replace (2 * (N.to_nat p + 1) + 1) with (2 * N.to_nat p + 2 + 1) by lia.
    reflexivity.
  - intros Hsome; inversion Hsome; subst; clear Hsome.
    rewrite <- (encR_decMidR p c (RPair z1 o1 c1 :: rt)). nat_norm.
    unfold wRM. rewrite app_str.
    replace (2 * (N.to_nat p + 1) + 1) with (2 * N.to_nat p + 2 + 1) by lia.
    reflexivity.
  - intros Hsome; inversion Hsome; subst; clear Hsome.
    rewrite <- (encR_decMidR p c (RMid _ _ :: rt)). nat_norm.
    unfold wRM. rewrite app_str.
    replace (2 * (N.to_nat p + 1) + 1) with (2 * N.to_nat p + 2 + 1) by lia.
    reflexivity.
Qed.

Lemma odoOk_step_aux (lim lim' : nat) (it : OdoItem) (revItems : list OdoItem)
    (Hok : odoOk lim 0 revItems = true)
    (H1 : 2 * lim' + odo_carries it <= lim)
    (H2 : 1 + lim' <= odo_keff it) :
  odoOk lim' 0 (it :: revItems) = true.
Proof.
  cbn [odoOk]. simpl (1 + 0 + lim'); simpl (2 * 0 + odo_carries it).
  apply Bool.andb_true_iff; split.
  - apply Nat.leb_le; exact H2.
  - replace (odo_carries it) with (0 + odo_carries it) by lia.
    rewrite odoOk_shift.
    exact (odoOk_mono revItems (2 * lim' + odo_carries it) lim 0 H1 Hok).
Qed.

Lemma scanOdoAux_spec (fuel : nat) :
  forall (lim : N) (k0 : nat) (revItems : list OdoItem) (cur : list RTok),
    odoOk (N.to_nat lim) 0 revItems = true ->
    let res := scanOdoAux fuel lim revItems cur in
    odoOk (if snd (fst res) then 1 else 0) 0 (fst (fst res)) = true /\
    encOdoIn k0 revItems (encR cur) =
      encOdoIn k0 (fst (fst res))
        (if snd (fst res) then [S0; S1; S1; S1; S1; S1] *> encR (snd res) else encR (snd res)).
Proof.
  induction fuel as [|fuel IH]; intros lim k0 revItems cur Hok.
  - cbn [scanOdoAux fst snd]. split; [exact (odoOk_mono revItems 0 (N.to_nat lim) 0 ltac:(lia) Hok) | reflexivity].
  - cbn [scanOdoAux]. destruct (N.leb 1 lim) eqn:Hlim1.
    + apply N_leb_true_nat in Hlim1. nat_norm.
      set (isD5 := match cur with RPair z o _ :: _ => N.eqb z 1 &&! N.leb 4 o | _ => false end).
      destruct isD5 eqn:Hd5.
      * destruct cur as [|[z0 o0 c0 | ? ?] rt]; try discriminate.
        unfold isD5 in Hd5. apply Bool.andb_true_iff in Hd5 as [Hz0 Ho0].
        apply N_eqb_eq_true in Hz0; subst z0.
        pose proof (encR_pair1_ge4 o0 c0 rt Ho0) as Hd5_enc.
        set (cur1 := pushOnesR (o0 - 4) (decPairR 1 o0 c0 rt)).
        fold cur1 in Hd5_enc.
        destruct (peelDigitR cur1) as [[[isD4 km] cur2] |] eqn:Hp.
        -- pose proof (peelDigitR_sound cur1 isD4 km cur2 Hp) as Hp_enc.
           destruct isD4.
           ++ destruct (N.leb 2 lim) eqn:Hlim2.
              ** apply N_leb_true_nat in Hlim2.
                 set (k := (km + 1)%N).
                 set (lim' := N.min (N.div2 (lim - 2)) k).
                 pose proof (N_div2_bounds (lim - 2)) as Hb.
                 assert (Hok' : odoOk (N.to_nat lim') 0 (OdoD5D4 k :: revItems) = true).
                 { apply (odoOk_step_aux (N.to_nat lim) (N.to_nat lim') (OdoD5D4 k) revItems Hok);
                     unfold lim', k; cbn [odo_carries odo_keff]; nlia. }
                 destruct (IH lim' k0 (OdoD5D4 k :: revItems) cur2 Hok') as [Hok_res Henc_res].
                 split; [exact Hok_res |].
                 rewrite <- Henc_res. cbn [encOdoIn odo_encIn].
                 unfold k. nat_norm. rewrite Hd5_enc, Hp_enc. reflexivity.
              ** cbn [fst snd]. split; [exact (odoOk_mono revItems 1 (N.to_nat lim) 0 Hlim1 Hok) |].
                 rewrite Hd5_enc. reflexivity.
           ++ set (k := (km + 1)%N).
              set (lim' := N.min (N.div2 (lim - 1)) k).
              pose proof (N_div2_bounds (lim - 1)) as Hb.
              assert (Hok' : odoOk (N.to_nat lim') 0 (OdoD5D1 k :: revItems) = true).
              { apply (odoOk_step_aux (N.to_nat lim) (N.to_nat lim') (OdoD5D1 k) revItems Hok);
                  unfold lim', k; cbn [odo_carries odo_keff]; nlia. }
              destruct (IH lim' k0 (OdoD5D1 k :: revItems) cur2 Hok') as [Hok_res Henc_res].
              split; [exact Hok_res |].
              rewrite <- Henc_res. cbn [encOdoIn odo_encIn].
              unfold k. nat_norm. rewrite Hd5_enc, Hp_enc. reflexivity.
        -- cbn [fst snd]. split; [exact (odoOk_mono revItems 1 (N.to_nat lim) 0 Hlim1 Hok) |].
           rewrite Hd5_enc. reflexivity.
      * destruct (peelDigitR cur) as [[[isD4 km] cur1] |] eqn:Hp.
        -- pose proof (peelDigitR_sound cur isD4 km cur1 Hp) as Hp_enc.
           destruct isD4.
           ++ set (k := (km + 1)%N).
              set (lim' := N.min (N.div2 (lim - 1)) km).
              pose proof (N_div2_bounds (lim - 1)) as Hb.
              assert (Hok' : odoOk (N.to_nat lim') 0 (OdoD4 k :: revItems) = true).
              { apply (odoOk_step_aux (N.to_nat lim) (N.to_nat lim') (OdoD4 k) revItems Hok);
                  unfold lim', k; cbn [odo_carries odo_keff]; nlia. }
              destruct (IH lim' k0 (OdoD4 k :: revItems) cur1 Hok') as [Hok_res Henc_res].
              split; [exact Hok_res |].
              rewrite <- Henc_res. cbn [encOdoIn odo_encIn].
              unfold k. nat_norm. rewrite Hp_enc. reflexivity.
           ++ set (k := (km + 1)%N).
              set (lim' := N.min (N.div2 lim) km).
              pose proof (N_div2_bounds lim) as Hb.
              assert (Hok' : odoOk (N.to_nat lim') 0 (OdoD1 k :: revItems) = true).
              { apply (odoOk_step_aux (N.to_nat lim) (N.to_nat lim') (OdoD1 k) revItems Hok);
                  unfold lim', k; cbn [odo_carries odo_keff]; nlia. }
              destruct (IH lim' k0 (OdoD1 k :: revItems) cur1 Hok') as [Hok_res Henc_res].
              split; [exact Hok_res |].
              rewrite <- Henc_res. cbn [encOdoIn odo_encIn].
              unfold k. nat_norm. rewrite Hp_enc. reflexivity.
        -- cbn [fst snd]. split; [exact (odoOk_mono revItems 0 (N.to_nat lim) 0 ltac:(lia) Hok) | reflexivity].
    + cbn [fst snd]. split; [exact (odoOk_mono revItems 0 (N.to_nat lim) 0 ltac:(lia) Hok) | reflexivity].
Qed.

Lemma scanOdoFirst_spec (k0 : nat) (cur : list RTok) :
  let res := scanOdoFirst cur in
  odoOk (if snd (fst res) then 1 else 0) 0 (fst (fst res)) = true /\
  encOdoIn k0 [] (encR cur) =
    encOdoIn k0 (fst (fst res))
      (if snd (fst res) then [S0; S1; S1; S1; S1; S1] *> encR (snd res) else encR (snd res)).
Proof.
  unfold scanOdoFirst.
  set (isD5 := match cur with RPair z o _ :: _ => N.eqb z 1 &&! N.leb 4 o | _ => false end).
  destruct isD5 eqn:Hd5.
  - destruct cur as [|[z0 o0 c0 | ? ?] rt]; try discriminate.
    unfold isD5 in Hd5. apply Bool.andb_true_iff in Hd5 as [Hz0 Ho0].
    apply N_eqb_eq_true in Hz0; subst z0.
    pose proof (encR_pair1_ge4 o0 c0 rt Ho0) as Hd5_enc.
    set (cur1 := pushOnesR (o0 - 4) (decPairR 1 o0 c0 rt)).
    fold cur1 in Hd5_enc.
    destruct (peelDigitR cur1) as [[[isD4 km] cur2] |] eqn:Hp.
    + pose proof (peelDigitR_sound cur1 isD4 km cur2 Hp) as Hp_enc.
      destruct isD4.
      * assert (Hok0 : odoOk (N.to_nat (km + 1)) 0 [OdoD5D4 (km + 1)] = true).
        { cbn [odoOk odo_keff]. rewrite Bool.andb_true_r. apply Nat.leb_le. nlia. }
        destruct (scanOdoAux_spec odo_fuel (km + 1) k0 [OdoD5D4 (km + 1)] cur2 Hok0) as [Hr1 Hr2].
        split; [exact Hr1 |].
        rewrite <- Hr2. cbn [encOdoIn odo_encIn]. nat_norm. rewrite Hd5_enc, Hp_enc. reflexivity.
      * assert (Hok0 : odoOk (N.to_nat (km + 1)) 0 [OdoD5D1 (km + 1)] = true).
        { cbn [odoOk odo_keff]. rewrite Bool.andb_true_r. apply Nat.leb_le. nlia. }
        destruct (scanOdoAux_spec odo_fuel (km + 1) k0 [OdoD5D1 (km + 1)] cur2 Hok0) as [Hr1 Hr2].
        split; [exact Hr1 |].
        rewrite <- Hr2. cbn [encOdoIn odo_encIn]. nat_norm. rewrite Hd5_enc, Hp_enc. reflexivity.
    + cbn [fst snd odoOk encOdoIn]. split; [reflexivity | rewrite Hd5_enc; reflexivity].
  - destruct (peelDigitR cur) as [[[isD4 km] cur1] |] eqn:Hp.
    + pose proof (peelDigitR_sound cur isD4 km cur1 Hp) as Hp_enc.
      destruct isD4.
      * assert (Hok0 : odoOk (N.to_nat km) 0 [OdoD4 (km + 1)] = true).
        { cbn [odoOk odo_keff]. rewrite Bool.andb_true_r. apply Nat.leb_le. nlia. }
        destruct (scanOdoAux_spec odo_fuel km k0 [OdoD4 (km + 1)] cur1 Hok0) as [Hr1 Hr2].
        split; [exact Hr1 |].
        rewrite <- Hr2. cbn [encOdoIn odo_encIn]. nat_norm. rewrite Hp_enc. reflexivity.
      * assert (Hok0 : odoOk (N.to_nat km) 0 [OdoD1 (km + 1)] = true).
        { cbn [odoOk odo_keff]. rewrite Bool.andb_true_r. apply Nat.leb_le. nlia. }
        destruct (scanOdoAux_spec odo_fuel km k0 [OdoD1 (km + 1)] cur1 Hok0) as [Hr1 Hr2].
        split; [exact Hr1 |].
        rewrite <- Hr2. cbn [encOdoIn odo_encIn]. nat_norm. rewrite Hp_enc. reflexivity.
    + cbn [fst snd odoOk]. split; [reflexivity | reflexivity].
Qed.

Lemma buildOdoOutR_spec (xs : list OdoItem) :
  forall (acc : N) (k0 : N) (rs : list RTok),
    N.to_nat (fst (buildOdoOutR acc xs rs)) = odoAcc (N.to_nat acc) xs /\
    encR (pushD1R k0 (snd (buildOdoOutR acc xs rs))) =
      encTowerD1Aux (N.to_nat k0) (subOdo (N.to_nat acc) xs) (encR rs).
Proof.
  induction xs as [|it rest IH]; intros acc k0 rs.
  - cbn [buildOdoOutR odoAcc subOdo encTowerD1Aux fst snd].
    rewrite encR_pushD1R. split; reflexivity.
  - destruct it as [k | k | k | k]; cbn [buildOdoOutR odoAcc subOdo odo_carries odo_keff encTowerD1Aux].
    + destruct (IH (2 * acc)%N k0 (pushD1R (k - acc) rs)) as [H1 H2].
      nat_norm. rewrite Nat.add_0_r.
      split; [exact H1 | rewrite H2, encR_pushD1R; nat_norm; reflexivity].
    + destruct (IH (2 * acc + 1)%N k0 (pushD1R (k - acc) rs)) as [H1 H2].
      nat_norm.
      split; [exact H1 | rewrite H2, encR_pushD1R; nat_norm; reflexivity].
    + destruct (IH (2 * acc + 1)%N k0 (pushD1R (k + 1 - acc) rs)) as [H1 H2].
      nat_norm.
      split; [exact H1 | rewrite H2, encR_pushD1R; nat_norm; reflexivity].
    + destruct (IH (2 * acc + 2)%N k0 (pushD1R (k + 1 - acc) rs)) as [H1 H2].
      nat_norm.
      split; [exact H1 | rewrite H2, encR_pushD1R; nat_norm; reflexivity].
Qed.

Lemma wRM_eq_midD1 (p : nat) : wRM p = (wT ^^ ((2 * p + 1) + 2)) ++ [S0; S1].
Proof.
  unfold wRM. replace ((2 * p + 1) + 2) with (2 * (p + 1) + 1) by lia. reflexivity.
Qed.

Lemma scanCarryAux_sound_aux (n : nat) :
  forall (acc : list (N * N)) (rs : list RTok) (revMs : list (N * N)) (omr : option N) (rTail : list RTok),
    length rs <= n ->
    scanCarryAux acc rs = Some (revMs, omr, rTail) ->
    encMidD1RepRev acc (encR rs) =
    encMidD1RepRev revMs
      (match omr with
       | Some mr => (wT ^^ (N.to_nat mr + 1)) *> ([S0; S1; S1; S1; S1] *> encR rTail)
       | None => [S0; S1; S1; S1; S1; S1] *> encR rTail
       end).
Proof.
  induction n as [|n IH]; intros acc rs revMs omr rTail Hlen Hsc.
  - destruct rs; [discriminate | simpl in Hlen; lia].
  - destruct rs as [|[z0 o0 c0 | p c] rt]; [discriminate | |].
    + cbn [scanCarryAux] in Hsc.
      destruct (N.eqb z0 1 &&! N.leb 4 o0) eqn:H14.
      * apply Bool.andb_true_iff in H14 as [Hz0 Ho0].
        apply N_eqb_eq_true in Hz0; subst z0.
        injection Hsc as <- <- <-.
        rewrite (encR_pair1_ge4 o0 c0 rt Ho0). reflexivity.
      * destruct rt as [|[z1 o1 c1 | ? ?] rt']; try discriminate.
        destruct (N.eqb z0 1 &&! N.eqb o0 1 &&! N.eqb z1 1 &&! N.leb 3 o1) eqn:H13.
        -- repeat (apply Bool.andb_true_iff in H13 as [H13 ?]).
           apply N_eqb_eq_true in H13; subst z0.
           match goal with H1 : N.eqb o0 1 = true, H2 : N.eqb z1 1 = true, H3 : N.leb 3 o1 = true |- _ =>
             apply N_eqb_eq_true in H1; apply N_eqb_eq_true in H2; subst o0 z1; rename H3 into Ho1 end.
           injection Hsc as <- <- <-.
           change (encR (RPair 1 1 c0 :: RPair 1 o1 c1 :: rt'))
             with ((pWord (N.to_nat 1) (N.to_nat 1) ^^ (N.to_nat c0 + 1)) *> encR (RPair 1 o1 c1 :: rt')).
           rewrite (encR_pair1_ge3 o1 c1 rt' Ho1). nat_norm. rewrite pWord_1_1. reflexivity.
        -- destruct (N.eqb z0 1 &&! N.eqb o0 1 &&! N.leb 1 c0 &&!
                     N.eqb z1 1 &&! N.eqb o1 0 &&! N.eqb c1 0) eqn:H10; [| discriminate].
           repeat (apply Bool.andb_true_iff in H10 as [H10 ?]).
           apply N_eqb_eq_true in H10; subst z0.
           match goal with
           | H1 : N.eqb o0 1 = true, H2 : N.leb 1 c0 = true, H3 : N.eqb z1 1 = true,
             H4 : N.eqb o1 0 = true, H5 : N.eqb c1 0 = true |- _ =>
             apply N_eqb_eq_true in H1; apply N_leb_true_nat in H2; apply N_eqb_eq_true in H3;
             apply N_eqb_eq_true in H4; apply N_eqb_eq_true in H5; subst o0 z1 o1 c1; rename H2 into Hc0
           end.
           rewrite <- (IH ((c0 - 1, 1)%N :: acc) rt' revMs omr rTail ltac:(simpl in Hlen; lia) Hsc).
           cbn [encMidD1RepRev encR]. nat_norm.
           rewrite pWord_1_1, pWord_1_0, !lpow_1, app_str.
           replace (N.to_nat c0 - 1 + 2) with (N.to_nat c0 + 1) by lia.
           reflexivity.
    + cbn [scanCarryAux] in Hsc.
      rewrite <- (IH ((2 * p + 1, c + 1)%N :: acc) rt revMs omr rTail ltac:(simpl in Hlen; lia) Hsc).
      cbn [encMidD1RepRev encR]. nat_norm.
      rewrite wRM_eq_midD1. reflexivity.
Qed.

Lemma scanCarryAux_sound (acc : list (N * N)) (rs : list RTok)
    (revMs : list (N * N)) (omr : option N) (rTail : list RTok) :
  scanCarryAux acc rs = Some (revMs, omr, rTail) ->
  encMidD1RepRev acc (encR rs) =
  encMidD1RepRev revMs
    (match omr with
     | Some mr => (wT ^^ (N.to_nat mr + 1)) *> ([S0; S1; S1; S1; S1] *> encR rTail)
     | None => [S0; S1; S1; S1; S1; S1] *> encR rTail
     end).
Proof. exact (scanCarryAux_sound_aux (length rs) acc rs revMs omr rTail (Nat.le_refl _)). Qed.

Lemma encR_pushD4RRep_nat (k : N) : forall (m : nat) (rs : list RTok),
  encR (Nat.iter m (pushD4R k) rs) = (((wT ^^ N.to_nat k) ++ [S0; S1; S1; S1; S1]) ^^ m) *> encR rs.
Proof.
  induction m as [|m IH]; intros rs.
  - reflexivity.
  - change (Nat.iter (S m) (pushD4R k) rs) with (pushD4R k (Nat.iter m (pushD4R k) rs)).
    rewrite encR_pushD4R, IH, <- app_str, <- str_lpow_S.
    replace (m + 1) with (S m) by lia. reflexivity.
Qed.

Lemma encR_pushD4RRep (k n : N) (rs : list RTok) :
  encR (pushD4RRep k n rs) = (((wT ^^ N.to_nat k) ++ [S0; S1; S1; S1; S1]) ^^ N.to_nat n) *> encR rs.
Proof.
  unfold pushD4RRep. rewrite N2Nat.inj_iter. apply encR_pushD4RRep_nat.
Qed.

Lemma buildCarryOutRev_enc (revMs : list (N * N)) : forall (rs : list RTok),
  encR (buildCarryOutRev revMs rs) = encMidD4OutRepRev revMs (encR rs).
Proof.
  induction revMs as [|[m cnt] rest IH]; intros rs; [reflexivity |].
  cbn [buildCarryOutRev encMidD4OutRepRev].
  rewrite IH, encR_pushD4RRep. nat_norm. reflexivity.
Qed.

Lemma isStartL_eq (ls : list LTok) : isStartL ls = true -> ls = [LPair 0 0 0].
Proof.
  destruct ls as [|[z o c | ? ?] [| ? ?]]; simpl; try discriminate.
  intros H. repeat (apply Bool.andb_true_iff in H as [H ?]).
  apply N_eqb_eq_true in H; subst z.
  match goal with H1 : N.eqb o 0 = true, H2 : N.eqb c 0 = true |- _ =>
    apply N_eqb_eq_true in H1; apply N_eqb_eq_true in H2; subst o c end.
  reflexivity.
Qed.

Lemma tryMBHub_sound (ls : list LTok) (rs : list RTok) (s' : State) :
  tryMBHub ls rs = Some s' -> encode (mB, ls, rs) -->* encode s'.
Proof.
  unfold tryMBHub; cbv zeta. destruct (isStartL ls) eqn:HL; [| discriminate].
  apply isStartL_eq in HL; subst ls.
  assert (HL1 : encL [LPair 0 0 0] = [S1] *> const S0).
  { cbn [encL]. nat_norm. rewrite pWord_0_0, lpow_1. reflexivity. }
  destruct (normR rs) as [|[z0 o0 c0 | ? ?] rBody] eqn:HR; try discriminate.
  destruct (N.eqb z0 0 &&! N.eqb o0 1 &&! N.eqb c0 0) eqn:H010; [| discriminate].
  repeat (apply Bool.andb_true_iff in H010 as [H010 ?]).
  apply N_eqb_eq_true in H010; subst z0.
  match goal with H1 : N.eqb o0 1 = true, H2 : N.eqb c0 0 = true |- _ =>
    apply N_eqb_eq_true in H1; apply N_eqb_eq_true in H2; subst o0 c0 end.
  assert (HR_top : encR rs = [S1; S1] *> encR rBody).
  { rewrite <- (encR_normR rs), HR. cbn [encR]. nat_norm. rewrite pWord_0_1, lpow_1. reflexivity. }
  destruct (peelDigitR rBody) as [[[isD4 km0] rAfter0] |] eqn:Hp0; [| discriminate].
  pose proof (peelDigitR_sound rBody isD4 km0 rAfter0 Hp0) as Hp0_enc.
  destruct isD4.
  - pose proof (scanOdoFirst_spec (N.to_nat km0 + 1) rAfter0) as [Hok Henc_in].
    destruct (scanOdoFirst rAfter0) as [[revItems hasD5] rTail].
    cbn [fst snd] in Hok, Henc_in.
    assert (HR_in : encR rBody =
                    encOdoIn (N.to_nat km0 + 1) revItems
                      (if hasD5 then [S0; S1; S1; S1; S1; S1] *> encR rTail else encR rTail)).
    { rewrite <- Henc_in. cbn [encOdoIn]. exact Hp0_enc. }
    destruct hasD5.
    + pose proof (buildOdoOutR_spec revItems 1 (km0 + 1 + 2 + 3 * fst (buildOdoOutR 1 revItems (push011RepR 1 rTail)))%N
        (push011RepR 1 rTail)) as [Hacc_eq Hsub_enc].
      destruct (buildOdoOutR 1 revItems (push011RepR 1 rTail)) as [accFinal rSub].
      cbn [fst snd] in Hacc_eq, Hsub_enc.
      intros Hsome; inversion Hsome; subst s'; clear Hsome.
      unfold encode; cbv beta iota.
      rewrite encR_push011RepR in Hsub_enc.
      nat_norm. rewrite lpow_1 in Hsub_enc.
      rewrite HL1, HR_top, HR_in, encR_pushOnesR. nat_norm.
      change (match accFinal with 0%N => 0%N | N.pos q => N.pos (q + q~0) end) with (3 * accFinal)%N.
      rewrite Hsub_enc, Hacc_eq.
      exact (odo_S_d5_spec revItems (N.to_nat km0 + 1) (encR rTail) Hok).
    + pose proof (buildOdoOutR_spec revItems 0 (km0 + 1 + 2 + 3 * fst (buildOdoOutR 0 revItems rTail))%N
        rTail) as [Hacc_eq Hsub_enc].
      destruct (buildOdoOutR 0 revItems rTail) as [accFinal rSub].
      cbn [fst snd] in Hacc_eq, Hsub_enc.
      intros Hsome; inversion Hsome; subst s'; clear Hsome.
      unfold encode; cbv beta iota.
      rewrite HL1, HR_top, HR_in, encR_pushOnesR. nat_norm.
      change (match accFinal with 0%N => 0%N | N.pos q => N.pos (q + q~0) end) with (3 * accFinal)%N.
      rewrite Hsub_enc, Hacc_eq.
      exact (odo_S_spec revItems (N.to_nat km0 + 1) (encR rTail) Hok).
  - destruct (scanCarryAux [] rAfter0) as [[[revMs omr] rTail] |] eqn:Hsc; [| discriminate].
    pose proof (scanCarryAux_sound [] rAfter0 revMs omr rTail Hsc) as Hsc_enc.
    cbn [encMidD1RepRev] in Hsc_enc.
    destruct omr as [mr |]; intros Hsome; inversion Hsome; subst s'; clear Hsome; unfold encode; cbv beta iota.
    + rewrite HL1, HR_top, Hp0_enc, Hsc_enc, encR_pushOnesR, encR_pushD4R, buildCarryOutRev_enc, encR_pushD1R.
      nat_norm.
      exact (carry_ripple_rep_rev_spec (N.to_nat km0 + 1) revMs _ _ (fun l => carry_sub3 (N.to_nat mr) l (encR rTail))).
    + rewrite HL1, HR_top, Hp0_enc, Hsc_enc, encR_pushOnesR, encR_pushD4R, buildCarryOutRev_enc, encR_push011RepR.
      nat_norm. rewrite lpow_1.
      exact (carry_ripple_rep_rev_spec (N.to_nat km0 + 1) revMs _ _ (fun l => carry_sub3_p140 l (encR rTail))).
Qed.

(* ========================================================================= *)
(* Section 6: Top-Level Stepper, Binary-Exponentiation Runner & Halt Proof   *)
(* ========================================================================= *)

Definition stepFast (s : State) : option State :=
  let '(m, ls, rs) := s in
  match m with
  | mHalt => None
  | mC =>
    match tryUpU01 ls rs with
    | Some res => Some res
    | None =>
      match tryUpC ls rs with
      | Some res => Some res
      | None => stepBase (mC, ls, rs)
      end
    end
  | mE =>
    match tryDownD1 ls rs with
    | Some res => Some res
    | None => stepBase (mE, ls, rs)
    end
  | mB =>
    match tryMBHub ls rs with
    | Some res => Some res
    | None =>
      match tryPair12MB ls rs with
      | Some res => Some res
      | None => stepBase (mB, ls, rs)
      end
    end
  end.

Lemma stepFast_spec (s : State) :
  match stepFast s with
  | Some s' => encode s -->* encode s'
  | None => halts tm766 (encode s)
  end.
Proof.
  destruct s as [[m ls] rs].
  destruct m; cbn [stepFast].
  - destruct (tryUpU01 ls rs) as [res |] eqn:Hu01; [exact (tryUpU01_sound ls rs res Hu01) |].
    destruct (tryUpC ls rs) as [res |] eqn:Huc; [exact (tryUpC_sound ls rs res Huc) |].
    exact (stepBase_spec (mC, ls, rs)).
  - destruct (tryMBHub ls rs) as [res |] eqn:Hhub; [exact (tryMBHub_sound ls rs res Hhub) |].
    destruct (tryPair12MB ls rs) as [res |] eqn:Hp12; [exact (tryPair12MB_sound ls rs res Hp12) |].
    exact (stepBase_spec (mB, ls, rs)).
  - destruct (tryDownD1 ls rs) as [res |] eqn:Hd1; [exact (tryDownD1_sound ls rs res Hd1) |].
    exact (stepBase_spec (mE, ls, rs)).
  - exact (stepBase_spec (mHalt, ls, rs)).
Qed.

Fixpoint runPow (k : nat) (s : State) : option State :=
  match k with
  | O => stepFast s
  | S k' =>
    match runPow k' s with
    | Some s1 => runPow k' s1
    | None => None
    end
  end.

Lemma runPow_spec (k : nat) : forall (s : State),
  match runPow k s with
  | Some s' => encode s -->* encode s'
  | None => halts tm766 (encode s)
  end.
Proof.
  induction k as [|k IH]; intros s; cbn [runPow].
  - exact (stepFast_spec s).
  - pose proof (IH s) as IH1.
    destruct (runPow k s) as [s1 |]; [| exact IH1].
    pose proof (IH s1) as IH2.
    destruct (runPow k s1) as [s2 |].
    + exact (ev_trans _ _ _ IH1 IH2).
    + exact (evstep_halts _ _ IH1 IH2).
Qed.



Fixpoint runBits (k : nat) (bs : list bool) (s : State) : option State :=
  match bs with
  | [] => Some s
  | false :: bs' => runBits (S k) bs' s
  | true :: bs' =>
    match runPow k s with
    | Some s1 => runBits (S k) bs' s1
    | None => None
    end
  end.

Lemma runBits_spec (bs : list bool) : forall (k : nat) (s : State),
  match runBits k bs s with
  | Some s' => encode s -->* encode s'
  | None => halts tm766 (encode s)
  end.
Proof.
  induction bs as [|b bs IH]; intros k s; cbn [runBits].
  - apply evstep_refl.
  - destruct b.
    + pose proof (runPow_spec k s) as H1.
      destruct (runPow k s) as [s1 |]; [| exact H1].
      pose proof (IH (S k) s1) as H2.
      destruct (runBits (S k) bs s1) as [s2 |].
      * exact (ev_trans _ _ _ H1 H2).
      * exact (evstep_halts _ _ H1 H2).
    + exact (IH (S k) s).
Qed.

Definition beqMode (a b : Mode) : bool :=
  match a, b with
  | mC, mC | mB, mB | mE, mE | mHalt, mHalt => true
  | _, _ => false
  end.

Lemma beqMode_eq (a b : Mode) : beqMode a b = true -> a = b.
Proof. destruct a, b; simpl; intro H; try reflexivity; discriminate H. Qed.

Definition beqLTok (a b : LTok) : bool :=
  match a, b with
  | LPair z1 o1 c1, LPair z2 o2 c2 => N.eqb z1 z2 &&! N.eqb o1 o2 &&! N.eqb c1 c2
  | LMid p1 c1, LMid p2 c2 => N.eqb p1 p2 &&! N.eqb c1 c2
  | _, _ => false
  end.

Lemma beqLTok_eq (a b : LTok) : beqLTok a b = true -> a = b.
Proof.
  destruct a as [z1 o1 c1 | p1 c1], b as [z2 o2 c2 | p2 c2]; cbn [beqLTok];
    intro H; try discriminate H.
  - apply Bool.andb_true_iff in H as [H1 Hc].
    apply Bool.andb_true_iff in H1 as [Hz Ho].
    apply N_eqb_eq_true in Hz; apply N_eqb_eq_true in Ho; apply N_eqb_eq_true in Hc.
    subst; reflexivity.
  - apply Bool.andb_true_iff in H as [Hp Hc].
    apply N_eqb_eq_true in Hp; apply N_eqb_eq_true in Hc.
    subst; reflexivity.
Qed.

Fixpoint beqLToks (xs ys : list LTok) : bool :=
  match xs, ys with
  | [], [] => true
  | x :: xs', y :: ys' => beqLTok x y &&! beqLToks xs' ys'
  | _, _ => false
  end.

Lemma beqLToks_eq (xs : list LTok) : forall (ys : list LTok), beqLToks xs ys = true -> xs = ys.
Proof.
  induction xs as [|x xs IH]; intros [|y ys] H; cbn [beqLToks] in H; try reflexivity; try discriminate H.
  apply Bool.andb_true_iff in H as [H1 H2].
  f_equal; [exact (beqLTok_eq x y H1) | exact (IH ys H2)].
Qed.

Definition beqRTok (a b : RTok) : bool :=
  match a, b with
  | RPair z1 o1 c1, RPair z2 o2 c2 => N.eqb z1 z2 &&! N.eqb o1 o2 &&! N.eqb c1 c2
  | RMid p1 c1, RMid p2 c2 => N.eqb p1 p2 &&! N.eqb c1 c2
  | _, _ => false
  end.

Lemma beqRTok_eq (a b : RTok) : beqRTok a b = true -> a = b.
Proof.
  destruct a as [z1 o1 c1 | p1 c1], b as [z2 o2 c2 | p2 c2]; cbn [beqRTok];
    intro H; try discriminate H.
  - apply Bool.andb_true_iff in H as [H1 Hc].
    apply Bool.andb_true_iff in H1 as [Hz Ho].
    apply N_eqb_eq_true in Hz; apply N_eqb_eq_true in Ho; apply N_eqb_eq_true in Hc.
    subst; reflexivity.
  - apply Bool.andb_true_iff in H as [Hp Hc].
    apply N_eqb_eq_true in Hp; apply N_eqb_eq_true in Hc.
    subst; reflexivity.
Qed.

Fixpoint beqRToks (xs ys : list RTok) : bool :=
  match xs, ys with
  | [], [] => true
  | x :: xs', y :: ys' => beqRTok x y &&! beqRToks xs' ys'
  | _, _ => false
  end.

Lemma beqRToks_eq (xs : list RTok) : forall (ys : list RTok), beqRToks xs ys = true -> xs = ys.
Proof.
  induction xs as [|x xs IH]; intros [|y ys] H; cbn [beqRToks] in H; try reflexivity; try discriminate H.
  apply Bool.andb_true_iff in H as [H1 H2].
  f_equal; [exact (beqRTok_eq x y H1) | exact (IH ys H2)].
Qed.

Definition beqState (a b : State) : bool :=
  let '(ma, la, ra) := a in
  let '(mb, lb, rb) := b in
  beqMode ma mb &&! beqLToks la lb &&! beqRToks ra rb.

Lemma beqState_eq (a b : State) : beqState a b = true -> a = b.
Proof.
  destruct a as [[ma la] ra], b as [[mb lb] rb]; cbn [beqState]; intro H.
  apply Bool.andb_true_iff in H as [H1 Hr].
  apply Bool.andb_true_iff in H1 as [Hm Hl].
  apply beqMode_eq in Hm; apply beqLToks_eq in Hl; apply beqRToks_eq in Hr.
  subst; reflexivity.
Qed.

Definition checkSeg (bs : list bool) (s0 s1 : State) : bool :=
  match runBits 0%nat bs s0 with
  | Some s' => beqState s' s1
  | None => false
  end.

Lemma checkSeg_spec (bs : list bool) (s0 s1 : State) :
  checkSeg bs s0 s1 = true -> encode s0 -->* encode s1.
Proof.
  unfold checkSeg.
  pose proof (runBits_spec bs 0%nat s0) as Hr.
  destruct (runBits 0%nat bs s0) as [s' |]; intro H; [| discriminate H].
  apply beqState_eq in H; subst s'. exact Hr.
Qed.

(* ========================================================================= *)
(* Section 7: E1 Conjugation Between Target Machine and Anchor Machine       *)
(* ========================================================================= *)

Definition cp_0 : State := (mB, [LPair 0 0 0], []).

Definition perm766To181 (q : Q) : Q :=
  match q with
  | A => C
  | B => D
  | C => A
  | D => B
  | E => E
  | F => F
  end.

Definition flipDir (d : dir) : dir :=
  match d with
  | L => R
  | R => L
  end.

Definition flipTape181 (t : tape) : tape :=
  let '(l, s, r) := t in (r, s, l).

Definition conj181 (c : Q * tape) : Q * tape :=
  let '(q, t) := c in (perm766To181 q, flipTape181 t).

Lemma tm_conj181_trans (q : Q) (s : Sym) :
  tm (perm766To181 q, s) =
  match tm766 (q, s) with
  | None => None
  | Some (s', d, q') => Some (s', flipDir d, perm766To181 q')
  end.
Proof.
  destruct q, s; unfold tm; vm_compute; reflexivity.
Qed.

Lemma step_conj181 (c c' : Q * tape) :
  c -[ tm766 ]-> c' -> conj181 c -[ tm ]-> conj181 c'.
Proof.
  intros H; inversion H; subst; cbn [conj181 flipTape181].
  - pose proof (tm_conj181_trans q s) as Ht. rewrite H0 in Ht.
    unfold move_left, flipTape181.
    exact (step_right Ht).
  - pose proof (tm_conj181_trans q s) as Ht. rewrite H0 in Ht.
    unfold move_right, flipTape181.
    exact (step_left Ht).
Qed.

Lemma multistep_conj181 (n : nat) (c c' : Q * tape) :
  c -[ tm766 ]->> n / c' -> conj181 c -[ tm ]->> n / conj181 c'.
Proof.
  induction 1 as [c | n c c1 c2 H1 _ IH].
  - constructor.
  - econstructor; [exact (step_conj181 _ _ H1) | exact IH].
Qed.

Lemma halted_conj181 (c : Q * tape) :
  halted tm766 c -> halted tm (conj181 c).
Proof.
  destruct c as [q [[l s] r]]; cbn [halted conj181 flipTape181].
  intro H. rewrite tm_conj181_trans, H. reflexivity.
Qed.

Lemma step_init_181 : c0 -[ tm ]-> conj181 (encode cp_0).
Proof.
  assert (Ht : tm (A, S0) = Some (S1, R, B)) by (unfold tm; vm_compute; reflexivity).
  pose proof (@step_right tm A B S0 S1 (const S0) (const S0) Ht) as Hstep.
  cbn [move_right] in Hstep.
  replace (conj181 (encode cp_0)) with (B, (const S0 << S1, hd (const S0), tl (const S0))).
  - exact Hstep.
  - unfold cp_0, encode, cfgB, encL, encR, conj181, perm766To181, flipTape181.
    cbn [N.to_nat]. rewrite pWord_0_0, lpow_1.
    change ([S1] *> const S0) with (S1 >> const S0).
    reflexivity.
Qed.

Lemma tm181_is_halt_of_cp0 : halts tm766 (encode cp_0) -> halts tm c0.
Proof.
  intros [n [ch [Hm Hh]]].
  exists (S n), (conj181 ch).
  split.
  - econstructor; [exact step_init_181 | exact (multistep_conj181 n _ _ Hm)].
  - exact (halted_conj181 ch Hh).
Qed.

(* ========================================================================= *)
(* Section 8: Relativized Left-Stack Encoding (encLWith) & Cone Semantics    *)
(* ========================================================================= *)

Local Open Scope nat_scope.

Inductive ConeCmd : Type :=
  | CSteps (bs : list bool)
  | CBatch (n : N).

Fixpoint encLWith (ls : list LTok) (l_H : side) : side :=
  match ls with
  | [] => l_H
  | LPair z o c :: ts => (pWord (N.to_nat z) (N.to_nat o) ^^ (N.to_nat c + 1)) *> encLWith ts l_H
  | LMid p c :: ts => (wLM (N.to_nat p) ^^ (N.to_nat c + 1)) *> encLWith ts l_H
  end.

Lemma encLWith_const0 (ls : list LTok) : encLWith ls (const S0) = encL ls.
Proof.
  induction ls as [|[z o c | p c] ts IH]; cbn [encLWith encL]; try reflexivity; rewrite IH; reflexivity.
Qed.

Lemma encLWith_app (l1 l2 : list LTok) (l_H : side) :
  encLWith (l1 ++ l2) l_H = encLWith l1 (encLWith l2 l_H).
Proof.
  induction l1 as [|[z o c | p c] ts IH]; cbn [app encLWith]; try reflexivity; rewrite IH; reflexivity.
Qed.

Lemma encL_app_eq (l1 l2 : list LTok) :
  encL (l1 ++ l2) = encLWith l1 (encL l2).
Proof.
  rewrite <- (encLWith_const0 (l1 ++ l2)), encLWith_app, encLWith_const0. reflexivity.
Qed.

Definition encodeCone (s : State) (l_H : side) : Q * tape :=
  let '(m, ls, rs) := s in
  match m with
  | mC => cfgC (encLWith ls l_H) (encR rs)
  | mB => cfgB (encLWith ls l_H) (encR rs)
  | mE => cfgE (encLWith ls l_H) (encR rs)
  | mHalt => cfgHalt (encLWith ls l_H) (encR rs)
  end.

(* ========================================================================= *)
(* Section 9: Relativized Stack Lemmas & Relativized Stepper Soundness       *)
(* ========================================================================= *)

Lemma encLWith_decPairL (z o c : N) (ts : list LTok) (l_H : side) :
  pWord (N.to_nat z) (N.to_nat o) *> encLWith (decPairL z o c ts) l_H = encLWith (LPair z o c :: ts) l_H.
Proof.
  unfold decPairL. destruct (N.eqb c 0) eqn:Hc.
  - apply N_eqb_eq_true in Hc; subst c. cbn [encLWith]. rewrite lpow_1. reflexivity.
  - apply N_eqb_false_nat in Hc. cbn [encLWith]. nat_norm.
    replace (N.to_nat c - 1 + 1) with (N.to_nat c) by lia.
    symmetry. apply str_lpow_S.
Qed.

Lemma encLWith_decMidL (p c : N) (ts : list LTok) (l_H : side) :
  wLM (N.to_nat p) *> encLWith (decMidL p c ts) l_H = encLWith (LMid p c :: ts) l_H.
Proof.
  unfold decMidL. destruct (N.eqb c 0) eqn:Hc.
  - apply N_eqb_eq_true in Hc; subst c. cbn [encLWith]. rewrite lpow_1. reflexivity.
  - apply N_eqb_false_nat in Hc. cbn [encLWith]. nat_norm.
    replace (N.to_nat c - 1 + 1) with (N.to_nat c) by lia.
    symmetry. apply str_lpow_S.
Qed.

Lemma encLWith_pushLM (p k : N) (ls : list LTok) (l_H : side) :
  encLWith (pushLM p k ls) l_H = (wLM (N.to_nat p) ^^ N.to_nat k) *> encLWith ls l_H.
Proof.
  unfold pushLM. destruct (N.eqb k 0) eqn:Hk.
  - apply N_eqb_eq_true in Hk; subst k. nat_norm. simpl. reflexivity.
  - apply N_eqb_false_nat in Hk.
    assert (Hk1 : N.to_nat (k - 1) + 1 = N.to_nat k) by nlia.
    destruct ls as [|[z' o' c | p' c] ts].
    + cbn [encLWith]. rewrite Hk1. reflexivity.
    + cbn [encLWith]. rewrite Hk1. reflexivity.
    + destruct (N.eqb p p') eqn:Hp.
      * apply N_eqb_eq_true in Hp; subst p'.
        cbn [encLWith]. rewrite pow_append_pow. f_equal. f_equal. nlia.
      * cbn [encLWith]. rewrite Hk1. reflexivity.
Qed.

Lemma encLWith_coalesceL (ls : list LTok) (l_H : side) :
  encLWith (coalesceL ls) l_H = encLWith ls l_H.
Proof.
  unfold coalesceL.
  destruct ls as [|[z0 o0 ca | ? ?] [|[z1 o1 cb | ? ?] [|[z2 o2 cc | ? ?] rest]]];
    try reflexivity.
  destruct (N.eqb z0 2 &&! N.eqb o0 0 &&! N.eqb z1 1 &&! N.eqb o1 1 &&!
            N.eqb cb 0 &&! N.eqb z2 1 &&! N.eqb o2 0 &&!
            N.leb 1 ca &&! N.odd ca) eqn:Hcond; [| reflexivity].
  repeat (apply Bool.andb_true_iff in Hcond as [Hcond ?]).
  apply N_eqb_eq_true in Hcond; subst z0.
  match goal with
  | H1 : N.eqb o0 0 = true, H2 : N.eqb z1 1 = true, H3 : N.eqb o1 1 = true,
    H4 : N.eqb cb 0 = true, H5 : N.eqb z2 1 = true, H6 : N.eqb o2 0 = true,
    H7 : N.leb 1 ca = true, H8 : N.odd ca = true |- _ =>
    apply N_eqb_eq_true in H1; apply N_eqb_eq_true in H2; apply N_eqb_eq_true in H3;
    apply N_eqb_eq_true in H4; apply N_eqb_eq_true in H5; apply N_eqb_eq_true in H6;
    subst o0 z1 o1 cb z2 o2;
    apply N_leb_true_nat in H7; apply N_odd_true_nat in H8
  end.
  rewrite encLWith_pushLM.
  change (encLWith (LPair 2 0 ca :: LPair 1 1 0 :: LPair 1 0 cc :: rest) l_H)
    with ((pWord (N.to_nat 2) (N.to_nat 0) ^^ (N.to_nat ca + 1)) *>
          ((pWord (N.to_nat 1) (N.to_nat 1) ^^ (N.to_nat 0 + 1)) *>
           encLWith (LPair 1 0 cc :: rest) l_H)).
  rewrite <- (encLWith_decPairL 1 0 cc rest l_H).
  nat_norm.
  rewrite !lpow_1, pWord_1_0, pWord_2_0, pWord_1_1.
  unfold wLM, wT. rewrite app_str.
  replace (2 * (N.to_nat (N.div2 ca) + 1)) with (N.to_nat ca + 1) by lia.
  reflexivity.
Qed.

Lemma encLWith_pushLP (z o k : N) (ls : list LTok) (l_H : side) :
  encLWith (pushLP z o k ls) l_H = (pWord (N.to_nat z) (N.to_nat o) ^^ N.to_nat k) *> encLWith ls l_H.
Proof.
  unfold pushLP. destruct (N.eqb k 0) eqn:Hk.
  - apply N_eqb_eq_true in Hk; subst k. nat_norm. simpl. reflexivity.
  - apply N_eqb_false_nat in Hk. rewrite encLWith_coalesceL.
    assert (Hk1 : N.to_nat (k - 1) + 1 = N.to_nat k) by nlia.
    destruct ls as [|[z' o' c | p' c] ts]; cbn [pushLPPre].
    + cbn [encLWith]. rewrite Hk1. reflexivity.
    + destruct (N.eqb z z' &&! N.eqb o o') eqn:Heq.
      * apply Bool.andb_true_iff in Heq as [Hz Ho].
        apply N_eqb_eq_true in Hz; apply N_eqb_eq_true in Ho; subst z' o'.
        cbn [encLWith]. rewrite pow_append_pow. f_equal. f_equal. nlia.
      * cbn [encLWith]. rewrite Hk1. reflexivity.
    + cbn [encLWith]. rewrite Hk1. reflexivity.
Qed.

Lemma encLWith_normL (ls : list LTok) (l_H : side) :
  encLWith (normL ls) l_H = encLWith ls l_H.
Proof.
  destruct ls as [|[z o c | p c] ts]; try reflexivity.
  cbn [normL].
  change (encLWith (LPair 2 0 (2 * p + 1) :: LPair 1 1 0 :: LPair 1 0 0 :: decMidL p c ts) l_H)
    with ((pWord (N.to_nat 2) (N.to_nat 0) ^^ (N.to_nat (2 * p + 1) + 1)) *>
          ((pWord (N.to_nat 1) (N.to_nat 1) ^^ (N.to_nat 0 + 1)) *>
           ((pWord (N.to_nat 1) (N.to_nat 0) ^^ (N.to_nat 0 + 1)) *> encLWith (decMidL p c ts) l_H))).
  rewrite <- (encLWith_decMidL p c ts l_H).
  nat_norm. rewrite pWord_2_0, pWord_1_1, pWord_1_0, !lpow_1.
  unfold wLM, wT. rewrite app_str.
  replace (2 * N.to_nat p + 1 + 1) with (2 * (N.to_nat p + 1)) by lia.
  reflexivity.
Qed.

Lemma normL_ne_nil (ls : list LTok) : ls <> [] -> normL ls <> [].
Proof.
  destruct ls as [|[z o c | p c] ts]; intros Hne; [contradiction | discriminate | discriminate].
Qed.

Lemma pushLM_pos_ne_nil (p k : N) (ls : list LTok) : k <> 0%N -> pushLM p k ls <> [].
Proof.
  intros Hk. unfold pushLM.
  destruct (N.eqb k 0) eqn:Heq; [apply N_eqb_eq_true in Heq; contradiction |].
  destruct ls as [|[z' o' c | p' c] ts]; try discriminate.
  destruct (N.eqb p p'); discriminate.
Qed.

Lemma coalesceL_ne_nil (ls : list LTok) : ls <> [] -> coalesceL ls <> [].
Proof.
  intros Hne. unfold coalesceL.
  destruct ls as [|[z0 o0 ca | ? ?] [|[z1 o1 cb | ? ?] [|[z2 o2 cc | ? ?] rest]]];
    try exact Hne.
  destruct (N.eqb z0 2 &&! N.eqb o0 0 &&! N.eqb z1 1 &&! N.eqb o1 1 &&!
            N.eqb cb 0 &&! N.eqb z2 1 &&! N.eqb o2 0 &&!
            N.leb 1 ca &&! N.odd ca); [| discriminate].
  apply pushLM_pos_ne_nil; discriminate.
Qed.

Lemma pushLP_pos_ne_nil (z o k : N) (ls : list LTok) : k <> 0%N -> pushLP z o k ls <> [].
Proof.
  intros Hk. unfold pushLP.
  destruct (N.eqb k 0) eqn:Heq; [apply N_eqb_eq_true in Heq; contradiction |].
  apply coalesceL_ne_nil.
  destruct ls as [|[z' o' c | p' c] ts]; cbn [pushLPPre]; try discriminate.
  destruct (N.eqb z z' &&! N.eqb o o'); discriminate.
Qed.

Lemma pushOnesL_pos_ne_nil (k : N) (ls : list LTok) : k <> 0%N -> pushOnesL k ls <> [].
Proof.
  intros Hk. unfold pushOnesL.
  destruct (N.eqb k 0) eqn:Heq; [apply N_eqb_eq_true in Heq; contradiction |].
  destruct ls as [|[z o c | p c] ts]; try discriminate.
  destruct (N.eqb z 0); [apply pushLP_pos_ne_nil; discriminate | discriminate].
Qed.

Lemma pushZerosL_ne_nil (k : N) (ls : list LTok) : ls <> [] -> pushZerosL k ls <> [].
Proof.
  intros Hne. unfold pushZerosL.
  destruct (N.eqb k 0); [exact Hne |].
  destruct (normL ls) as [|[z o c | p c] ts] eqn:Hn.
  - exfalso. exact (normL_ne_nil ls Hne Hn).
  - apply pushLP_pos_ne_nil; discriminate.
  - exact Hne.
Qed.

Lemma encLWith_pushZerosL (k : N) (ls : list LTok) (Hne : ls <> []) (l_H : side) :
  encLWith (pushZerosL k ls) l_H = ([S0] ^^ N.to_nat k) *> encLWith ls l_H.
Proof.
  unfold pushZerosL. destruct (N.eqb k 0) eqn:Hk.
  - apply N_eqb_eq_true in Hk; subst k. nat_norm. simpl. reflexivity.
  - rewrite <- (encLWith_normL ls l_H).
    destruct (normL ls) as [|[z o c | p c] ts] eqn:Hn.
    + exfalso. exact (normL_ne_nil ls Hne Hn).
    + rewrite encLWith_pushLP, <- (encLWith_decPairL z o c ts l_H). nat_norm.
      rewrite lpow_1. unfold pWord.
      replace (N.to_nat z + N.to_nat k) with (N.to_nat k + N.to_nat z) by lia.
      rewrite lpow_add_eq, <- app_assoc, app_str. reflexivity.
    + exfalso. exact (normL_no_mid ls p c ts Hn).
Qed.

Lemma encLWith_pushOnesL (k : N) (ls : list LTok) (l_H : side) :
  encLWith (pushOnesL k ls) l_H = ([S1] ^^ N.to_nat k) *> encLWith ls l_H.
Proof.
  unfold pushOnesL. destruct (N.eqb k 0) eqn:Hk.
  - apply N_eqb_eq_true in Hk; subst k. nat_norm. simpl. reflexivity.
  - apply N_eqb_false_nat in Hk.
    assert (Hk1 : N.to_nat (k - 1) + 1 = N.to_nat k) by nlia.
    destruct ls as [|[z o c | p c] ts].
    + cbn [encLWith]. nat_norm. rewrite pWord_zero_eq, lpow_1, Hk1. reflexivity.
    + destruct (N.eqb z 0) eqn:Hz.
      * apply N_eqb_eq_true in Hz; subst z.
        rewrite encLWith_pushLP, <- (encLWith_decPairL 0 o c ts l_H). nat_norm.
        rewrite lpow_1, !pWord_zero_eq, pow_append_pow.
        f_equal. f_equal. lia.
      * cbn [encLWith]. nat_norm. rewrite pWord_zero_eq, lpow_1, Hk1. reflexivity.
    + cbn [encLWith]. nat_norm. rewrite pWord_zero_eq, lpow_1, Hk1. reflexivity.
Qed.

Lemma push100RepL_ne_nil (k : N) (ls : list LTok) : ls <> [] -> push100RepL k ls <> [].
Proof.
  intros Hne. unfold push100RepL.
  destruct (N.eqb k 0); [exact Hne | apply pushOnesL_pos_ne_nil; discriminate].
Qed.

Lemma encLWith_push100RepL (k : N) (ls : list LTok) (Hne : ls <> []) (l_H : side) :
  encLWith (push100RepL k ls) l_H = ([S1; S0; S0] ^^ N.to_nat k) *> encLWith ls l_H.
Proof.
  unfold push100RepL. destruct (N.eqb k 0) eqn:Hk.
  - apply N_eqb_eq_true in Hk; subst k. nat_norm. simpl. reflexivity.
  - apply N_eqb_false_nat in Hk.
    rewrite encLWith_pushOnesL, encLWith_pushLP, (encLWith_pushZerosL 2 ls Hne l_H).
    nat_norm. rewrite pWord_2_0.
    pose proof (word_100_pow (N.to_nat k - 1) (encLWith ls l_H)) as Hw.
    replace (N.to_nat k - 1 + 1) with (N.to_nat k) in Hw by lia.
    rewrite lpow_1. change ([S0] ^^ 2) with [S0; S0].
    symmetry; exact Hw.
Qed.

Lemma encLWith_pushLMSem (p k : N) (ls : list LTok) (l_H : side) :
  encLWith (pushLMSem p k ls) l_H = (wLM (N.to_nat p) ^^ N.to_nat k) *> encLWith ls l_H.
Proof.
  unfold pushLMSem. destruct (N.eqb k 0) eqn:Hk.
  - apply N_eqb_eq_true in Hk; subst k. nat_norm. simpl. reflexivity.
  - apply N_eqb_false_nat in Hk.
    destruct ls as [|[z o c | p' c'] ts]; [apply encLWith_pushLM | | apply encLWith_pushLM].
    destruct (N.eqb z 0) eqn:Hz; [| apply encLWith_pushLM].
    assert (H0 : pushOnesL 1 (LPair z o c :: ts) <> []) by (apply pushOnesL_pos_ne_nil; discriminate).
    assert (H1 : pushZerosL 1 (pushOnesL 1 (LPair z o c :: ts)) <> []) by (apply pushZerosL_ne_nil; exact H0).
    assert (H2 : pushOnesL 2 (pushZerosL 1 (pushOnesL 1 (LPair z o c :: ts))) <> [])
      by (apply pushOnesL_pos_ne_nil; discriminate).
    rewrite encLWith_pushLM, encLWith_pushLP,
            (encLWith_pushZerosL 1 _ H2 l_H), encLWith_pushOnesL,
            (encLWith_pushZerosL 1 _ H0 l_H), encLWith_pushOnesL.
    nat_norm. rewrite pWord_2_0.
    assert (Hw1 : (wZ ^^ (2 * N.to_nat p + 2)) *>
                  (([S0] ^^ 1) *> (([S1] ^^ 2) *> (([S0] ^^ 1) *> (([S1] ^^ 1) *> encLWith (LPair z o c :: ts) l_H)))) =
                  wLM (N.to_nat p) *> encLWith (LPair z o c :: ts) l_H).
    { unfold wLM. replace (2 * (N.to_nat p + 1)) with (2 * N.to_nat p + 2) by lia.
      rewrite app_str. reflexivity. }
    rewrite Hw1, <- str_lpow_comm, <- str_lpow_S.
    replace (N.to_nat k - 1 + 1) with (N.to_nat k) by lia.
    reflexivity.
Qed.

Lemma encLWith_popBitL (ls : list LTok) (Hne : ls <> []) (l_H : side) :
  encLWith ls l_H = fst (popBitL ls) >> encLWith (snd (popBitL ls)) l_H.
Proof.
  rewrite <- (encLWith_normL ls l_H).
  unfold popBitL.
  destruct (normL ls) as [|[z o c | p c] ts] eqn:Hn.
  - exfalso. exact (normL_ne_nil ls Hne Hn).
  - destruct (N.eqb z 0) eqn:Hz.
    + apply N_eqb_eq_true in Hz; subst z.
      destruct (N.eqb o 0) eqn:Ho.
      * apply N_eqb_eq_true in Ho; subst o. cbn [fst snd].
        rewrite <- (encLWith_decPairL 0 0 c ts l_H). nat_norm.
        rewrite pWord_0_0. reflexivity.
      * apply N_eqb_false_nat in Ho. cbn [fst snd].
        rewrite encLWith_pushLP, <- (encLWith_decPairL 0 o c ts l_H). nat_norm.
        rewrite lpow_1, (pWord_0_o_pos (N.to_nat o) ltac:(lia)), app_str. reflexivity.
    + apply N_eqb_false_nat in Hz. cbn [fst snd].
      rewrite encLWith_pushLP, <- (encLWith_decPairL z o c ts l_H). nat_norm.
      rewrite lpow_1, (pWord_z_pos (N.to_nat z) (N.to_nat o) ltac:(lia)), app_str. reflexivity.
  - exfalso. exact (normL_no_mid ls p c ts Hn).
Qed.

(* ---- Relativized Accelerator Soundness ---- *)

Lemma tryPair12MB_cone_sound (ls : list LTok) (rs : list RTok) (s' : State) (l_H : side) :
  tryPair12MB ls rs = Some s' -> encodeCone (mB, ls, rs) l_H -->* encodeCone s' l_H.
Proof.
  unfold tryPair12MB.
  destruct (normL ls) as [|[z1 o1 c1 | ? ?] lRest] eqn:HL1; try discriminate.
  destruct (N.eqb z1 0 &&! N.eqb o1 1 &&! N.eqb c1 0) eqn:Hc1; [| discriminate].
  repeat (apply Bool.andb_true_iff in Hc1 as [Hc1 ?]).
  apply N_eqb_eq_true in Hc1; subst z1.
  match goal with H1 : N.eqb o1 1 = true, H2 : N.eqb c1 0 = true |- _ =>
    apply N_eqb_eq_true in H1; apply N_eqb_eq_true in H2; subst o1 c1 end.
  destruct (normL lRest) as [|[z2 o2 c | ? ?] lt] eqn:HL2; try discriminate.
  destruct (N.eqb z2 2 &&! N.eqb o2 0 &&! N.leb 1 c) eqn:Hc2; [| discriminate].
  repeat (apply Bool.andb_true_iff in Hc2 as [Hc2 ?]).
  apply N_eqb_eq_true in Hc2; subst z2.
  match goal with H1 : N.eqb o2 0 = true, H2 : N.leb 1 c = true |- _ =>
    apply N_eqb_eq_true in H1; apply N_leb_true_nat in H2; subst o2 end.
  destruct (normR rs) as [|[zr or_ cr | ? ?] rt] eqn:HR1; try discriminate.
  destruct (N.eqb zr 0 &&! N.leb 4 or_) eqn:Hr; [| discriminate].
  apply Bool.andb_true_iff in Hr as [Hzr Hor].
  apply N_eqb_eq_true in Hzr; apply N_leb_true_nat in Hor; subst zr.
  intros Hsome; injection Hsome as <-.
  cbn [encodeCone].
  set (n := N.div2 (c + 1)%N).
  set (rem := if N.odd (c + 1)%N then 1%N else 0%N).
  assert (HL_enc : encLWith ls l_H = [S1; S1] *> ((wZ ^^ (2 * N.to_nat n)) *> encLWith (pushLP 2 0 rem lt) l_H)).
  { rewrite <- (encLWith_normL ls l_H), HL1.
    change (encLWith (LPair 0 1 0 :: lRest) l_H)
      with ((pWord (N.to_nat 0) (N.to_nat 1) ^^ (N.to_nat 0 + 1)) *> encLWith lRest l_H).
    rewrite <- (encLWith_normL lRest l_H), HL2.
    change (encLWith (LPair 2 0 c :: lt) l_H)
      with ((pWord (N.to_nat 2) (N.to_nat 0) ^^ (N.to_nat c + 1)) *> encLWith lt l_H).
    rewrite encLWith_pushLP. nat_norm.
    rewrite pWord_0_1, pWord_2_0, lpow_1, pow_append_pow.
    pose proof (N_div2_odd_decomp (c + 1)%N) as Hdiv.
    fold n rem in Hdiv. nat_norm. rewrite <- Hdiv. reflexivity. }
  assert (HR_enc : encR rs = [S1; S1; S1; S1; S1] *> encR (pushOnesR (or_ - 4) (decPairR 0 or_ cr rt))).
  { rewrite <- (encR_normR rs), HR1, <- (encR_decPairR 0 or_ cr rt), encR_pushOnesR.
    nat_norm. rewrite (pWord_0_ge 5 (N.to_nat or_) _ ltac:(lia)).
    replace (N.to_nat or_ + 1 - 5) with (N.to_nat or_ - 4) by lia.
    reflexivity. }
  rewrite HL_enc, encLWith_pushOnesL, (encR_pushOnesR 5), encR_push011RepR, HR_enc.
  nat_norm.
  exact (pair12_pow (N.to_nat n) _ _).
Qed.

Lemma encLWith_down_even_d1 (k : N) (lCur : list LTok) (l_H : side) :
  encLWith (if N.eqb k 0 then
              pushLP 2 0 1 (pushZerosL 1 (pushOnesL 2 (pushZerosL 1 (pushOnesL 1 lCur))))
            else
              pushLP 2 0 1 (pushLMSem (k - 1) 1 lCur)) l_H =
  (wZ ^^ (2 * N.to_nat k + 1)) *> ([S0; S1; S1] *> ([S0; S1] *> encLWith lCur l_H)).
Proof.
  destruct (N.eqb k 0) eqn:Hk.
  - apply N_eqb_eq_true in Hk; subst k.
    assert (H0 : pushOnesL 1 lCur <> []) by (apply pushOnesL_pos_ne_nil; discriminate).
    assert (H2 : pushOnesL 2 (pushZerosL 1 (pushOnesL 1 lCur)) <> [])
      by (apply pushOnesL_pos_ne_nil; discriminate).
    rewrite encLWith_pushLP, (encLWith_pushZerosL 1 _ H2 l_H), encLWith_pushOnesL,
            (encLWith_pushZerosL 1 _ H0 l_H), encLWith_pushOnesL.
    nat_norm. rewrite pWord_2_0, lpow_1. reflexivity.
  - apply N_eqb_false_nat in Hk.
    rewrite encLWith_pushLP, encLWith_pushLMSem. nat_norm.
    rewrite pWord_2_0, !lpow_1. unfold wLM. rewrite !app_str.
    replace (2 * (N.to_nat k - 1 + 1)) with (2 * N.to_nat k) by lia.
    rewrite <- str_lpow_S. reflexivity.
Qed.

Lemma consumeDownD1_cone_spec_aux (n : nat) : forall (rt : list RTok) (lCur : list LTok) (l_H : side),
  length rt <= n ->
  let res := consumeDownD1 rt lCur in
  cfgE ([S0; S1] *> encLWith lCur l_H) (encR rt) -->*
  cfgE ([S0; S1] *> encLWith (snd res) l_H) (encR (fst res)).
Proof.
  induction n as [|n IH]; intros rt lCur l_H Hlen.
  - destruct rt; [apply evstep_refl | simpl in Hlen; lia].
  - destruct rt as [|[z0 o0 c0 | p c] rt1].
    + apply evstep_refl.
    + destruct rt1 as [|[z1 o1 c1 | ? ?] rt']; try apply evstep_refl.
      cbn [consumeDownD1].
      destruct (N.eqb z0 1 &&! N.eqb o0 1 &&! N.eqb z1 1 &&! N.eqb o1 0 &&! N.odd c0) eqn:Hcond;
        [| apply evstep_refl].
      repeat (apply Bool.andb_true_iff in Hcond as [Hcond ?]).
      apply N_eqb_eq_true in Hcond; subst z0.
      match goal with
      | H1 : N.eqb o0 1 = true, H2 : N.eqb z1 1 = true, H3 : N.eqb o1 0 = true, H4 : N.odd c0 = true |- _ =>
        apply N_eqb_eq_true in H1; apply N_eqb_eq_true in H2; apply N_eqb_eq_true in H3;
        subst o0 z1 o1; apply N_odd_true_nat in H4
      end.
      set (k := N.div2 c0).
      set (lNext := if N.eqb k 0 then
                      pushLP 2 0 1 (pushZerosL 1 (pushOnesL 2 (pushZerosL 1 (pushOnesL 1 lCur))))
                    else
                      pushLP 2 0 1 (pushLMSem (k - 1) 1 lCur)).
      assert (HR_enc : encR (RPair 1 1 c0 :: RPair 1 0 c1 :: rt') =
                       (wT ^^ (2 * N.to_nat k + 2)) *> ([S0; S1] *> encR (decPairR 1 0 c1 rt'))).
      { change (encR (RPair 1 1 c0 :: RPair 1 0 c1 :: rt'))
          with ((pWord (N.to_nat 1) (N.to_nat 1) ^^ (N.to_nat c0 + 1)) *> encR (RPair 1 0 c1 :: rt')).
        rewrite <- (encR_decPairR 1 0 c1 rt'). nat_norm.
        rewrite pWord_1_1, pWord_1_0.
        replace (N.to_nat c0 + 1) with (2 * N.to_nat k + 2) by (unfold k; lia).
        reflexivity. }
      pose proof (carry_sub2 (2 * N.to_nat k) ([S0; S1] *> encLWith lCur l_H) (encR (decPairR 1 0 c1 rt'))) as Hstep.
      rewrite <- (encLWith_down_even_d1 k lCur l_H) in Hstep. fold lNext in Hstep.
      rewrite HR_enc.
      unfold decPairR in Hstep |- *.
      destruct (N.eqb c1 0) eqn:Hc1.
      * exact (ev_trans _ _ _ Hstep (IH rt' lNext l_H ltac:(simpl in Hlen; lia))).
      * cbn [fst snd]. exact Hstep.
    + cbn [consumeDownD1 encR].
      pose proof (down_RM_pow (N.to_nat p) (N.to_nat c + 1) (encLWith lCur l_H) (encR rt1)) as H1.
      pose proof (encLWith_pushLMSem p (c + 1) lCur l_H) as Hp.
      nat_norm. rewrite <- Hp in H1.
      exact (ev_trans _ _ _ H1 (IH rt1 (pushLMSem p (c + 1) lCur) l_H ltac:(simpl in Hlen; lia))).
Qed.

Lemma consumeDownD1_cone_spec (rt : list RTok) (lCur : list LTok) (l_H : side) :
  let res := consumeDownD1 rt lCur in
  cfgE ([S0; S1] *> encLWith lCur l_H) (encR rt) -->*
  cfgE ([S0; S1] *> encLWith (snd res) l_H) (encR (fst res)).
Proof. exact (consumeDownD1_cone_spec_aux (length rt) rt lCur l_H (Nat.le_refl _)). Qed.

Lemma tryDownD1_cone_sound (ls : list LTok) (rs : list RTok) (s' : State) (l_H : side) :
  tryDownD1 ls rs = Some s' -> encodeCone (mE, ls, rs) l_H -->* encodeCone s' l_H.
Proof.
  unfold tryDownD1.
  destruct (isDownD1Top rs); [| discriminate].
  destruct (normL ls) as [|[z ol cl | ? ?] lt] eqn:HL; try discriminate.
  destruct (N.eqb z 1) eqn:Hz; [| discriminate].
  apply N_eqb_eq_true in Hz; subst z.
  pose proof (consumeDownD1_cone_spec rs (pushOnesL ol (decPairL 1 ol cl lt)) l_H) as Hcd.
  destruct (consumeDownD1 rs (pushOnesL ol (decPairL 1 ol cl lt))) as [rRem lEnd].
  cbn [fst snd] in Hcd.
  intros Hsome; injection Hsome as <-.
  cbn [encodeCone].
  assert (HL_enc : encLWith ls l_H = [S0; S1] *> encLWith (pushOnesL ol (decPairL 1 ol cl lt)) l_H).
  { rewrite <- (encLWith_normL ls l_H), HL, <- (encLWith_decPairL 1 ol cl lt l_H), encLWith_pushOnesL.
    nat_norm. rewrite (pWord_1_ge 1 (N.to_nat ol) _ ltac:(lia)).
    replace (N.to_nat ol + 1 - 1) with (N.to_nat ol) by lia.
    reflexivity. }
  assert (Hne : pushOnesL 1 lEnd <> []) by (apply pushOnesL_pos_ne_nil; discriminate).
  rewrite (encLWith_pushZerosL 1 _ Hne l_H), (encLWith_pushOnesL 1), HL_enc. nat_norm.
  exact Hcd.
Qed.

Definition encU01Cone (isU1 : bool) (ls : list LTok) (rs : list RTok) (l_H : side) : Q * tape :=
  if isU1 then cfgC ([S1; S0; S1] *> encLWith ls l_H) ([S0; S1; S1; S1; S1; S1] *> encR rs)
  else cfgC ([S0; S0; S1; S1] *> encLWith ls l_H) ([S0; S1; S1; S1; S1] *> encR rs).

Lemma consumeUpU01_cone_spec_aux (n : nat) : forall (ls : list LTok) (isU1 : bool) (rs : list RTok) (l_H : side),
  length ls <= n ->
  let res := consumeUpU01 isU1 ls rs in
  encU01Cone isU1 ls rs l_H -->* encU01Cone (fst (fst res)) (snd (fst res)) (snd res) l_H.
Proof.
  induction n as [|n IH]; intros ls isU1 rs l_H Hlen.
  - destruct ls; [apply evstep_refl | simpl in Hlen; lia].
  - destruct ls as [|[z o c0 | p c] lt1].
    + apply evstep_refl.
    + destruct lt1 as [|[? ? ? | p c] lt]; try apply evstep_refl.
      cbn [consumeUpU01].
      destruct (N.eqb z 2 &&! N.eqb o 0 &&! N.eqb c0 0) eqn:Hcond; [| apply evstep_refl].
      repeat (apply Bool.andb_true_iff in Hcond as [Hcond ?]).
      apply N_eqb_eq_true in Hcond; subst z.
      match goal with H1 : N.eqb o 0 = true, H2 : N.eqb c0 0 = true |- _ =>
        apply N_eqb_eq_true in H1; apply N_eqb_eq_true in H2; subst o c0 end.
      assert (Hlen' : length lt <= n) by (simpl in Hlen; lia).
      destruct isU1.
      * cbn [encU01Cone encLWith]. nat_norm. rewrite pWord_2_0, lpow_1, str_lpow_S.
        set (r1 := pushD4R (2 * p + 1) (pushZerosR 1 (pushOnesR 5 rs))).
        pose proof (u1_to_u1 (N.to_nat p) ((wLM (N.to_nat p) ^^ N.to_nat c) *> encLWith lt l_H) (encR rs)) as H1.
        assert (Hr1 : encR r1 = (wT ^^ (2 * N.to_nat p + 1)) *> ([S0; S1; S1; S1; S1] *> ([S0; S1; S1; S1; S1; S1] *> encR rs))).
        { unfold r1. rewrite encR_pushD4R, encR_pushZerosR, encR_pushOnesR. nat_norm. reflexivity. }
        rewrite <- Hr1 in H1.
        destruct (N.eqb c 0) eqn:Hc.
        -- apply N_eqb_eq_true in Hc; subst c. nat_norm.
           exact (ev_trans _ _ _ H1 (IH lt true r1 l_H Hlen')).
        -- apply N_eqb_false_nat in Hc.
           replace (N.to_nat c) with ((N.to_nat c - 1) + 1) in H1 |- * by lia.
           rewrite str_lpow_S in H1 |- *.
           set (r2 := pushD1R (2 * p + 1) (pushZerosR 1 (pushOnesR 5 r1))).
           pose proof (u1_to_u0 (N.to_nat p) ((wLM (N.to_nat p) ^^ (N.to_nat c - 1)) *> encLWith lt l_H) (encR r1)) as H2.
           assert (Hr2 : encR r2 = (wT ^^ (2 * N.to_nat p + 1)) *> ([S0; S1] *> ([S0; S1; S1; S1; S1; S1] *> encR r1))).
           { unfold r2. rewrite encR_pushD1R, encR_pushZerosR, encR_pushOnesR. nat_norm. reflexivity. }
           rewrite <- Hr2 in H2.
           pose proof (up_LM_pow_ge3 (N.to_nat p) (N.to_nat c - 1) (encLWith lt l_H) (encR r2)) as H3.
           pose proof (encR_pushRMSem p (c - 1) r2) as Hpush.
           nat_norm. rewrite <- Hpush in H3.
           exact (ev_trans _ _ _ (ev_trans _ _ _ (ev_trans _ _ _ H1 H2) H3)
             (IH lt false (pushRMSem p (c - 1) r2) l_H Hlen')).
      * cbn [encU01Cone encLWith]. nat_norm. rewrite pWord_2_0, lpow_1, str_lpow_S.
        set (r1 := pushD4R (2 * p + 3) rs).
        pose proof (u0_to_u1 (N.to_nat p) ((wLM (N.to_nat p) ^^ N.to_nat c) *> encLWith lt l_H) (encR rs)) as H1.
        assert (Hr1 : encR r1 = (wT ^^ (2 * N.to_nat p + 3)) *> ([S0; S1; S1; S1; S1] *> encR rs)).
        { unfold r1. rewrite encR_pushD4R. nat_norm. reflexivity. }
        rewrite <- Hr1 in H1.
        destruct (N.eqb c 0) eqn:Hc.
        -- apply N_eqb_eq_true in Hc; subst c. nat_norm.
           exact (ev_trans _ _ _ H1 (IH lt true r1 l_H Hlen')).
        -- apply N_eqb_false_nat in Hc.
           replace (N.to_nat c) with ((N.to_nat c - 1) + 1) in H1 |- * by lia.
           rewrite str_lpow_S in H1 |- *.
           set (r2 := pushD1R (2 * p + 1) (pushZerosR 1 (pushOnesR 5 r1))).
           pose proof (u1_to_u0 (N.to_nat p) ((wLM (N.to_nat p) ^^ (N.to_nat c - 1)) *> encLWith lt l_H) (encR r1)) as H2.
           assert (Hr2 : encR r2 = (wT ^^ (2 * N.to_nat p + 1)) *> ([S0; S1] *> ([S0; S1; S1; S1; S1; S1] *> encR r1))).
           { unfold r2. rewrite encR_pushD1R, encR_pushZerosR, encR_pushOnesR. nat_norm. reflexivity. }
           rewrite <- Hr2 in H2.
           pose proof (up_LM_pow_ge3 (N.to_nat p) (N.to_nat c - 1) (encLWith lt l_H) (encR r2)) as H3.
           pose proof (encR_pushRMSem p (c - 1) r2) as Hpush.
           nat_norm. rewrite <- Hpush in H3.
           exact (ev_trans _ _ _ (ev_trans _ _ _ (ev_trans _ _ _ H1 H2) H3)
             (IH lt false (pushRMSem p (c - 1) r2) l_H Hlen')).
    + cbn [consumeUpU01].
      assert (Hlen' : length lt1 <= n) by (simpl in Hlen; lia).
      destruct isU1.
      * cbn [encU01Cone encLWith]. rewrite str_lpow_S.
        set (r1 := pushD1R (2 * p + 1) (pushZerosR 1 (pushOnesR 5 rs))).
        pose proof (u1_to_u0 (N.to_nat p) ((wLM (N.to_nat p) ^^ N.to_nat c) *> encLWith lt1 l_H) (encR rs)) as H1.
        assert (Hr1 : encR r1 = (wT ^^ (2 * N.to_nat p + 1)) *> ([S0; S1] *> ([S0; S1; S1; S1; S1; S1] *> encR rs))).
        { unfold r1. rewrite encR_pushD1R, encR_pushZerosR, encR_pushOnesR. nat_norm. reflexivity. }
        rewrite <- Hr1 in H1.
        pose proof (up_LM_pow_ge3 (N.to_nat p) (N.to_nat c) (encLWith lt1 l_H) (encR r1)) as H2.
        rewrite <- encR_pushRMSem in H2.
        exact (ev_trans _ _ _ (ev_trans _ _ _ H1 H2) (IH lt1 false (pushRMSem p c r1) l_H Hlen')).
      * cbn [encU01Cone encLWith].
        pose proof (up_LM_pow_ge3 (N.to_nat p) (N.to_nat c + 1) (encLWith lt1 l_H) (encR rs)) as H1.
        pose proof (encR_pushRMSem p (c + 1) rs) as Hpush.
        nat_norm. rewrite <- Hpush in H1.
        exact (ev_trans _ _ _ H1 (IH lt1 false (pushRMSem p (c + 1) rs) l_H Hlen')).
Qed.

Lemma consumeUpU01_cone_spec (ls : list LTok) (isU1 : bool) (rs : list RTok) (l_H : side) :
  let res := consumeUpU01 isU1 ls rs in
  encU01Cone isU1 ls rs l_H -->* encU01Cone (fst (fst res)) (snd (fst res)) (snd res) l_H.
Proof. exact (consumeUpU01_cone_spec_aux (length ls) ls isU1 rs l_H (Nat.le_refl _)). Qed.

Lemma encodeCone_finishU01 (res : bool * list LTok * list RTok) (l_H : side) :
  encodeCone (finishU01 res) l_H = encU01Cone (fst (fst res)) (snd (fst res)) (snd res) l_H.
Proof.
  destruct res as [[isU1 lRem] rEnd]; cbn [fst snd finishU01].
  destruct isU1; cbn [encodeCone encU01Cone].
  - assert (Hne : pushOnesL 1 lRem <> []) by (apply pushOnesL_pos_ne_nil; discriminate).
    rewrite encLWith_pushOnesL, (encLWith_pushZerosL 1 _ Hne l_H), encLWith_pushOnesL,
            encR_pushZerosR, encR_pushOnesR.
    nat_norm. reflexivity.
  - assert (Hne : pushOnesL 2 lRem <> []) by (apply pushOnesL_pos_ne_nil; discriminate).
    rewrite (encLWith_pushZerosL 2 _ Hne l_H), encLWith_pushOnesL, encR_pushZerosR, encR_pushOnesR.
    nat_norm. reflexivity.
Qed.

Lemma tryUpU01_cone_sound (ls : list LTok) (rs : list RTok) (s' : State) (l_H : side) :
  tryUpU01 ls rs = Some s' -> encodeCone (mC, ls, rs) l_H -->* encodeCone s' l_H.
Proof.
  unfold tryUpU01.
  destruct ls as [|[z1 o1 c1 | ? ?] lRest]; try discriminate.
  destruct (N.eqb z1 2 &&! N.eqb o1 1 &&! N.eqb c1 0) eqn:Hc1.
  - repeat (apply Bool.andb_true_iff in Hc1 as [Hc1 ?]).
    apply N_eqb_eq_true in Hc1; subst z1.
    match goal with H1 : N.eqb o1 1 = true, H2 : N.eqb c1 0 = true |- _ =>
      apply N_eqb_eq_true in H1; apply N_eqb_eq_true in H2; subst o1 c1 end.
    destruct (normR rs) as [|[zr or_ cr | ? ?] rt] eqn:HR; try discriminate.
    destruct (N.eqb zr 1) eqn:Hzr; [| discriminate].
    apply N_eqb_eq_true in Hzr; subst zr.
    destruct (N.eqb or_ 2) eqn:Hor2.
    + apply N_eqb_eq_true in Hor2; subst or_.
      destruct lRest as [|[? ? ? | p0 c0] lt]; try discriminate.
      intros Hsome; injection Hsome as <-.
      rewrite encodeCone_finishU01. cbn [encodeCone].
      set (rAfter := decPairR 1 2 cr rt).
      set (r1 := pushRMSem p0 c0 (push011RepR (2 * (p0 + 1) + 1) (pushZerosR 1 rAfter))).
      assert (HL_enc : encLWith (LPair 2 1 0 :: LMid p0 c0 :: lt) l_H =
                       [S0; S0; S1; S1] *> (wLM (N.to_nat p0) *> ((wLM (N.to_nat p0) ^^ N.to_nat c0) *> encLWith lt l_H))).
      { cbn [encLWith]. nat_norm. rewrite lpow_1, str_lpow_S. reflexivity. }
      assert (HR_enc : encR rs = [S0; S1; S1; S1] *> encR rAfter).
      { rewrite <- (encR_normR rs), HR, <- (encR_decPairR 1 2 cr rt). reflexivity. }
      rewrite HL_enc, HR_enc.
      pose proof (up_LM_one (N.to_nat p0) ((wLM (N.to_nat p0) ^^ N.to_nat c0) *> encLWith lt l_H) (encR rAfter)) as H1.
      pose proof (up_LM_pow_ge3 (N.to_nat p0) (N.to_nat c0) (encLWith lt l_H)
        ((wT ^^ (2 * (N.to_nat p0 + 1) + 1)) *> ([S0] *> encR rAfter))) as H2.
      assert (Hr1_enc : encR r1 = (wRM (N.to_nat p0) ^^ N.to_nat c0) *>
                                  ((wT ^^ (2 * (N.to_nat p0 + 1) + 1)) *> ([S0] *> encR rAfter))).
      { unfold r1. rewrite encR_pushRMSem, encR_push011RepR, encR_pushZerosR. nat_norm. reflexivity. }
      rewrite <- Hr1_enc in H2.
      exact (ev_trans _ _ _ (ev_trans _ _ _ H1 H2) (consumeUpU01_cone_spec lt false r1 l_H)).
    + destruct (N.leb 3 or_) eqn:Hor3; [| discriminate].
      destruct (hasU01Top lRest); [| discriminate].
      intros Hsome; injection Hsome as <-.
      rewrite encodeCone_finishU01. cbn [encodeCone].
      assert (HL_enc : encLWith (LPair 2 1 0 :: lRest) l_H = [S0; S0; S1; S1] *> encLWith lRest l_H).
      { cbn [encLWith]. nat_norm. rewrite lpow_1. reflexivity. }
      assert (HR_enc : encR rs = [S0; S1; S1; S1; S1] *> encR (pushOnesR (or_ - 3) (decPairR 1 or_ cr rt))).
      { rewrite <- (encR_normR rs), HR. exact (encR_pair1_ge3 or_ cr rt Hor3). }
      rewrite HL_enc, HR_enc.
      exact (consumeUpU01_cone_spec lRest false _ l_H).
  - destruct (N.eqb z1 0 &&! N.eqb o1 0 &&! N.eqb c1 0) eqn:Hc0; [| discriminate].
    repeat (apply Bool.andb_true_iff in Hc0 as [Hc0 ?]).
    apply N_eqb_eq_true in Hc0; subst z1.
    match goal with H1 : N.eqb o1 0 = true, H2 : N.eqb c1 0 = true |- _ =>
      apply N_eqb_eq_true in H1; apply N_eqb_eq_true in H2; subst o1 c1 end.
    destruct lRest as [|[z2 o2 c2 | ? ?] lRest2]; try discriminate.
    destruct (N.eqb z2 1 &&! N.eqb o2 0 &&! N.eqb c2 0) eqn:Hc2; [| discriminate].
    repeat (apply Bool.andb_true_iff in Hc2 as [Hc2 ?]).
    apply N_eqb_eq_true in Hc2; subst z2.
    match goal with H1 : N.eqb o2 0 = true, H2 : N.eqb c2 0 = true |- _ =>
      apply N_eqb_eq_true in H1; apply N_eqb_eq_true in H2; subst o2 c2 end.
    destruct (normR rs) as [|[zr or_ cr | ? ?] rt] eqn:HR; try discriminate.
    destruct (N.eqb zr 1 &&! N.leb 4 or_ &&! hasU01Top lRest2) eqn:Hr4; [| discriminate].
    repeat (apply Bool.andb_true_iff in Hr4 as [Hr4 ?]).
    apply N_eqb_eq_true in Hr4; subst zr.
    match goal with H1 : N.leb 4 or_ = true |- _ => rename H1 into Hor4 end.
    intros Hsome; injection Hsome as <-.
    rewrite encodeCone_finishU01. cbn [encodeCone].
    assert (HL_enc : encLWith (LPair 0 0 0 :: LPair 1 0 0 :: lRest2) l_H = [S1; S0; S1] *> encLWith lRest2 l_H).
    { cbn [encLWith]. nat_norm. rewrite pWord_0_0, pWord_1_0, !lpow_1. reflexivity. }
    assert (HR_enc : encR rs = [S0; S1; S1; S1; S1; S1] *> encR (pushOnesR (or_ - 4) (decPairR 1 or_ cr rt))).
    { rewrite <- (encR_normR rs), HR. exact (encR_pair1_ge4 or_ cr rt Hor4). }
    rewrite HL_enc, HR_enc.
    exact (consumeUpU01_cone_spec lRest2 true _ l_H).
Qed.

Lemma consumeUpC_cone_spec (ls : list LTok) : forall (rs : list RTok) (l_H : side),
  let res := consumeUpC ls rs in
  cfgC (encLWith ls l_H) (encR rs) -->* cfgC (encLWith (fst res) l_H) (encR (snd res)).
Proof.
  induction ls as [|[z o c | p c] lt IH]; intros rs l_H.
  - apply evstep_refl.
  - cbn [consumeUpC]. destruct (N.eqb z 2 &&! N.eqb o 0) eqn:H20; [| apply evstep_refl].
    apply Bool.andb_true_iff in H20 as [Hz Ho].
    apply N_eqb_eq_true in Hz; apply N_eqb_eq_true in Ho; subst z o.
    cbn [encLWith]. nat_norm. rewrite pWord_2_0.
    pose proof (step_c_001_pow (N.to_nat c + 1) (encLWith lt l_H) (encR rs)) as H1.
    pose proof (encR_push011RepR (c + 1) rs) as Hpush.
    nat_norm. rewrite <- Hpush in H1.
    exact (ev_trans _ _ _ H1 (IH (push011RepR (c + 1) rs) l_H)).
  - cbn [consumeUpC encLWith].
    pose proof (pushUpCLM_spec p (c + 1) (encLWith lt l_H) rs) as H1.
    nat_norm.
    exact (ev_trans _ _ _ H1 (IH (pushUpCLM (2 * p + 1) (c + 1) rs) l_H)).
Qed.

Lemma tryUpC_cone_sound (ls : list LTok) (rs : list RTok) (s' : State) (l_H : side) :
  tryUpC ls rs = Some s' -> encodeCone (mC, ls, rs) l_H -->* encodeCone s' l_H.
Proof.
  unfold tryUpC. destruct (hasUpCTop ls); [| discriminate].
  pose proof (consumeUpC_cone_spec ls rs l_H) as Hcu.
  destruct (consumeUpC ls rs) as [lRem rEnd]; cbn [fst snd] in Hcu.
  intros Hsome; injection Hsome as <-.
  exact Hcu.
Qed.

(* ---- Relativized stepBaseCone ---- *)

Local Open Scope N_scope.

Fixpoint canSweepCAfter1 (ts : list LTok) : bool :=
  match ts with
  | [] => false
  | LPair z o _ :: rest =>
    if N.eqb z 1 &&! N.eqb o 0 then canSweepCAfter1 rest else true
  | LMid _ _ :: _ => true
  end.

Fixpoint canSweepC (ls : list LTok) : bool :=
  match ls with
  | [] => false
  | LPair z o c :: rest =>
    if N.eqb z 2 &&! N.eqb o 0 then canSweepC rest
    else if (N.eqb z 0 &&! N.eqb o 0 &&! N.eqb c 0) ||
            (N.eqb z 2 &&! N.eqb o 1 &&! N.eqb c 0) then
      canSweepCAfter1 rest
    else true
  | LMid _ _ :: _ => true
  end.

Definition nonEmptyL (ls : list LTok) : bool :=
  match ls with
  | [] => false
  | _ :: _ => true
  end.

Definition canStepBaseCone (s : State) : bool :=
  let '(m, ls, rs) := s in
  match m with
  | mHalt => false
  | mB => nonEmptyL ls
  | mE => nonEmptyL ls
  | mC =>
    canSweepC ls &&!
    let '(L1, R1) := sweepC ls rs in
    nonEmptyL L1 &&!
    let '(b1, L2) := popBitL L1 in
    match b1 with
    | S0 =>
      let '(L3, _) := sweepD L2 (pushOnesR 1 R1) in
      nonEmptyL L3 &&! nonEmptyL (snd (popBitL L3))
    | S1 =>
      nonEmptyL L2 &&!
      let '(b2, L3) := popBitL L2 in
      match b2 with
      | S0 => true
      | S1 => nonEmptyL L3
      end
    end
  end.

Definition stepBaseCone (s : State) : option State :=
  if canStepBaseCone s then stepBase s else None.

Local Open Scope nat_scope.

Lemma nonEmptyL_eq_true (ls : list LTok) : nonEmptyL ls = true -> ls <> [].
Proof. destruct ls; simpl; [discriminate | intros _ H; discriminate H]. Qed.

Lemma sweepCAfter1_cone_spec (ts : list LTok) :
  canSweepCAfter1 ts = true ->
  forall (rs : list RTok) (l_H : side),
    let res := sweepCAfter1 ts rs in
    cfgC ([S1] *> encLWith ts l_H) (encR rs) -->* cfgC (encLWith (fst res) l_H) (encR (snd res)).
Proof.
  induction ts as [|[z2 o2 c2 | p c] ts2 IH]; intros Hc rs l_H.
  - discriminate Hc.
  - cbn [sweepCAfter1]. cbn [canSweepCAfter1] in Hc.
    destruct (N.eqb z2 0) eqn:Hz0.
    + apply N_eqb_eq_true in Hz0; subst z2.
      cbn [fst snd]. rewrite encLWith_pushLP. nat_norm.
      rewrite pWord_0_0, lpow_1. apply evstep_refl.
    + apply N_eqb_false_nat in Hz0.
      destruct (N.eqb z2 1) eqn:Hz1.
      * apply N_eqb_eq_true in Hz1; subst z2.
        destruct (N.eqb o2 0) eqn:Ho0.
        -- apply N_eqb_eq_true in Ho0; subst o2.
           cbn [N.eqb andb] in Hc.
           cbn [encLWith]. nat_norm. rewrite pWord_1_0.
           pose proof (step_c_10_pow (N.to_nat c2 + 1) (encLWith ts2 l_H) (encR rs)) as Hs.
           pose proof (encR_pushOnesR (2 * (c2 + 1)) rs) as Hpush.
           nat_norm. rewrite <- Hpush in Hs.
           exact (ev_trans _ _ _ Hs (IH Hc (pushOnesR (2 * (c2 + 1)) rs) l_H)).
        -- apply N_eqb_false_nat in Ho0.
           cbn [fst snd].
           rewrite <- (encLWith_decPairL 1 o2 c2 ts2 l_H), encLWith_pushLP, encR_pushOnesR.
           nat_norm. rewrite lpow_1, (pWord_z_pos 1 (N.to_nat o2) ltac:(lia)), app_str.
           simpl (1 - 1). replace ([S1] ^^ 2) with [S1; S1] by reflexivity.
           change ([S1] *> ([S0] *> (pWord 0 (N.to_nat o2) *> encLWith (decPairL 1 o2 c2 ts2) l_H)))
             with ([S1; S0] *> (pWord 0 (N.to_nat o2) *> encLWith (decPairL 1 o2 c2 ts2) l_H)).
           exact (step_c_10 _ (encR rs)).
      * apply N_eqb_false_nat in Hz1.
        cbn [fst snd].
        rewrite <- (encLWith_decPairL z2 o2 c2 ts2 l_H), encLWith_pushLP, encR_pushOnesR.
        nat_norm. rewrite lpow_1, (pWord_z_pos (N.to_nat z2) (N.to_nat o2) ltac:(lia)), app_str.
        replace ([S1] ^^ 2) with [S1; S1] by reflexivity.
        change ([S1] *> ([S0] *> (pWord (N.to_nat z2 - 1) (N.to_nat o2) *> encLWith (decPairL z2 o2 c2 ts2) l_H)))
          with ([S1; S0] *> (pWord (N.to_nat z2 - 1) (N.to_nat o2) *> encLWith (decPairL z2 o2 c2 ts2) l_H)).
        exact (step_c_10 _ (encR rs)).
  - cbn [sweepCAfter1 fst snd].
    rewrite <- (encLWith_decMidL p c ts2 l_H), encLWith_pushLP, encR_pushOnesR. nat_norm.
    rewrite pWord_1_0, lpow_1.
    replace ([S1] ^^ 2) with [S1; S1] by reflexivity.
    assert (Hmid : [S1] *> (wLM (N.to_nat p) *> encLWith (decMidL p c ts2) l_H) =
      [S1; S0] *> ([S0; S1] *> encLWith (LPair 2 0 (2 * p) :: LPair 1 1 0 :: LPair 1 0 0 :: decMidL p c ts2) l_H)).
    { unfold wLM. replace (2 * (N.to_nat p + 1)) with (1 + (2 * N.to_nat p + 1)) by lia.
      rewrite app_str, str_lpow_add, lpow_1.
      cbn [encLWith]. nat_norm.
      rewrite pWord_2_0, pWord_1_1, pWord_1_0, !lpow_1. reflexivity. }
    rewrite Hmid. exact (step_c_10 _ (encR rs)).
Qed.

Lemma sweepC_cone_spec (ls : list LTok) :
  canSweepC ls = true ->
  forall (rs : list RTok) (l_H : side),
    let res := sweepC ls rs in
    cfgC (encLWith ls l_H) (encR rs) -->* cfgC (encLWith (fst res) l_H) (encR (snd res)).
Proof.
  induction ls as [|[z o c | p c] ts IH]; intros Hc rs l_H.
  - discriminate Hc.
  - cbn [sweepC]. cbn [canSweepC] in Hc.
    destruct (N.eqb z 0 &&! N.eqb o 0 &&! N.eqb c 0) eqn:H000.
    + repeat (apply Bool.andb_true_iff in H000 as [H000 ?]).
      apply N_eqb_eq_true in H000; subst z.
      match goal with H1 : N.eqb o 0 = true, H2 : N.eqb c 0 = true |- _ =>
        apply N_eqb_eq_true in H1; apply N_eqb_eq_true in H2; subst o c end.
      cbn [N.eqb andb orb] in Hc.
      cbn [encLWith]. nat_norm. rewrite pWord_0_0, lpow_1.
      exact (sweepCAfter1_cone_spec ts Hc rs l_H).
    + destruct (N.eqb z 2) eqn:Hz2; [| apply evstep_refl].
      apply N_eqb_eq_true in Hz2; subst z.
      destruct (N.eqb o 0) eqn:Ho0.
      * apply N_eqb_eq_true in Ho0; subst o.
        cbn [N.eqb andb] in Hc.
        cbn [encLWith]. nat_norm. rewrite pWord_2_0.
        pose proof (step_c_001_pow (N.to_nat c + 1) (encLWith ts l_H) (encR rs)) as Hs.
        pose proof (encR_push011RepR (c + 1) rs) as Hpush.
        nat_norm. rewrite <- Hpush in Hs.
        exact (ev_trans _ _ _ Hs (IH Hc (push011RepR (c + 1) rs) l_H)).
      * apply N_eqb_false_nat in Ho0.
        destruct (N.eqb o 1 &&! N.eqb c 0) eqn:Ho1c0.
        -- apply Bool.andb_true_iff in Ho1c0 as [Ho1 Hc0].
           apply N_eqb_eq_true in Ho1; apply N_eqb_eq_true in Hc0; subst o c.
           cbn [N.eqb andb orb] in Hc.
           cbn [encLWith]. nat_norm. rewrite lpow_1.
           replace (pWord 2 1 *> encLWith ts l_H) with (wZ *> ([S1] *> encLWith ts l_H)) by reflexivity.
           pose proof (step_c_001 ([S1] *> encLWith ts l_H) (encR rs)) as Hs.
           pose proof (encR_push011RepR 1 rs) as Hpush.
           nat_norm. rewrite lpow_1 in Hpush. rewrite <- Hpush in Hs.
           exact (ev_trans _ _ _ Hs (sweepCAfter1_cone_spec ts Hc (push011RepR 1 rs) l_H)).
        -- cbn [fst snd].
           rewrite <- (encLWith_decPairL 2 o c ts l_H), encLWith_pushLP, encR_push011RepR. nat_norm.
           rewrite !lpow_1, (pWord_2_o_pos (N.to_nat o) ltac:(lia)), app_str.
           exact (step_c_001 _ (encR rs)).
  - cbn [sweepC fst snd].
    rewrite <- (encLWith_decMidL p c ts l_H), encR_push011RepR. nat_norm.
    assert (Hmid : wLM (N.to_nat p) *> encLWith (decMidL p c ts) l_H =
      (wZ ^^ (2 * (N.to_nat p + 1))) *> encLWith (LPair 1 1 0 :: LPair 1 0 0 :: decMidL p c ts) l_H).
    { unfold wLM. rewrite app_str. cbn [encLWith]. nat_norm.
      rewrite pWord_1_1, pWord_1_0, !lpow_1. reflexivity. }
    rewrite Hmid. exact (step_c_001_pow (2 * (N.to_nat p + 1)) _ (encR rs)).
Qed.

Lemma sweepD_cone_spec (ls : list LTok) : forall (rs : list RTok) (l_H : side),
  let res := sweepD ls rs in
  fst (popBitL (fst res)) = S0 /\
  cfgD (encLWith ls l_H) (encR rs) -->* cfgD (encLWith (fst res) l_H) (encR (snd res)).
Proof.
  induction ls as [|[z o c | p c] ts IH]; intros rs l_H.
  - split; [reflexivity | apply evstep_refl].
  - cbn [sweepD]. destruct (N.eqb z 0) eqn:Hz0.
    + apply N_eqb_eq_true in Hz0; subst z.
      destruct (IH (pushOnesR ((o + 1) * (c + 1)) rs) l_H) as [Hpop Hr2].
      split; [exact Hpop |].
      cbn [encLWith]. nat_norm. rewrite pWord_zero_eq, lpow_mul_eq.
      pose proof (step_d_ones ((N.to_nat o + 1) * (N.to_nat c + 1)) (encLWith ts l_H) (encR rs)) as Hs.
      pose proof (encR_pushOnesR ((o + 1) * (c + 1)) rs) as Hpush.
      nat_norm. rewrite <- Hpush in Hs.
      exact (ev_trans _ _ _ Hs Hr2).
    + split; [| apply evstep_refl].
      cbn [fst]. unfold popBitL; cbn [normL]. rewrite Hz0. reflexivity.
  - cbn [sweepD]; split; [reflexivity | apply evstep_refl].
Qed.

Lemma sweepBAfter11_cone_spec (ts : list RTok) : forall (ls : list LTok) (l_H : side),
  ls <> [] ->
  let res := sweepBAfter11 ts ls in
  fst res <> [] /\
  cfgB (encLWith ls l_H) ([S1; S1] *> encR ts) -->* cfgB (encLWith (fst res) l_H) (encR (snd res)).
Proof.
  induction ts as [|[z2 o2 c2 | p c] ts2 IH]; intros ls l_H Hne.
  - cbn [sweepBAfter11 fst snd encR].
    split; [apply push100RepL_ne_nil; exact Hne |].
    rewrite (encLWith_push100RepL 1 ls Hne l_H). nat_norm. rewrite lpow_1.
    replace ([S1; S1] *> const S0) with ([S1; S1; S0] *> const S0)
      by (simpl; rewrite cons_zero_const0; reflexivity).
    exact (step_b_110 (encLWith ls l_H) (const S0)).
  - cbn [sweepBAfter11].
    destruct (N.eqb z2 0) eqn:Hz0.
    + apply N_eqb_eq_true in Hz0; subst z2.
      cbn [fst snd]. split; [exact Hne |].
      rewrite encR_pushRP. nat_norm. rewrite pWord_0_1, lpow_1. apply evstep_refl.
    + apply N_eqb_false_nat in Hz0.
      destruct (N.eqb z2 1) eqn:Hz1.
      * apply N_eqb_eq_true in Hz1; subst z2.
        destruct (N.eqb o2 1) eqn:Ho1.
        -- apply N_eqb_eq_true in Ho1; subst o2.
           assert (Hne1 : push100RepL (c2 + 1) ls <> []) by (apply push100RepL_ne_nil; exact Hne).
           destruct (IH (push100RepL (c2 + 1) ls) l_H Hne1) as [Hne2 Hr2].
           split; [exact Hne2 |].
           cbn [encR]. nat_norm. rewrite pWord_1_1.
           pose proof (step_b_110_pow (N.to_nat c2 + 1) (encLWith ls l_H) (encR ts2)) as Hs.
           pose proof (encLWith_push100RepL (c2 + 1) ls Hne l_H) as Hpush.
           nat_norm. rewrite <- Hpush in Hs.
           exact (ev_trans _ _ _ Hs Hr2).
        -- cbn [fst snd].
           split; [apply push100RepL_ne_nil; exact Hne |].
           rewrite <- (encR_decPairR 1 o2 c2 ts2), (encLWith_push100RepL 1 ls Hne l_H), encR_pushRP.
           nat_norm. rewrite !lpow_1, (pWord_z_pos 1 (N.to_nat o2) ltac:(lia)), app_str.
           simpl (1 - 1).
           change ([S1; S1] *> ([S0] *> (pWord 0 (N.to_nat o2) *> encR (decPairR 1 o2 c2 ts2))))
             with ([S1; S1; S0] *> (pWord 0 (N.to_nat o2) *> encR (decPairR 1 o2 c2 ts2))).
           exact (step_b_110 (encLWith ls l_H) _).
      * apply N_eqb_false_nat in Hz1.
        cbn [fst snd].
        split; [apply push100RepL_ne_nil; exact Hne |].
        rewrite <- (encR_decPairR z2 o2 c2 ts2), (encLWith_push100RepL 1 ls Hne l_H), encR_pushRP.
        nat_norm. rewrite !lpow_1, (pWord_z_pos (N.to_nat z2) (N.to_nat o2) ltac:(lia)), app_str.
        change ([S1; S1] *> ([S0] *> (pWord (N.to_nat z2 - 1) (N.to_nat o2) *> encR (decPairR z2 o2 c2 ts2))))
          with ([S1; S1; S0] *> (pWord (N.to_nat z2 - 1) (N.to_nat o2) *> encR (decPairR z2 o2 c2 ts2))).
        exact (step_b_110 (encLWith ls l_H) _).
  - cbn [sweepBAfter11 fst snd].
    split; [apply push100RepL_ne_nil; exact Hne |].
    rewrite <- (encR_decMidR p c ts2), (encLWith_push100RepL _ ls Hne l_H), encR_pushRP. nat_norm.
    rewrite pWord_0_0, lpow_1.
    replace (2 * (N.to_nat p + 1) + 2) with ((2 * (N.to_nat p + 1) + 1) + 1) by lia.
    unfold wRM at 1. rewrite app_str.
    pose proof (step_b_110_pow (2 * (N.to_nat p + 1) + 1) (encLWith ls l_H) ([S0; S1] *> encR (decMidR p c ts2))) as H1.
    change ([S1; S1] *> ([S0; S1] *> encR (decMidR p c ts2)))
      with ([S1; S1; S0] *> ([S1] *> encR (decMidR p c ts2))) in H1.
    pose proof (step_b_110 (([S1; S0; S0] ^^ (2 * (N.to_nat p + 1) + 1)) *> encLWith ls l_H)
      ([S1] *> encR (decMidR p c ts2))) as H2.
    rewrite <- str_lpow_S in H2.
    exact (ev_trans _ _ _ H1 H2).
Qed.

Lemma sweepB_cone_spec (ls : list LTok) (Hne : ls <> []) (rs : list RTok) (l_H : side) :
  let res := sweepB ls rs in
  fst res <> [] /\
  cfgB (encLWith ls l_H) (encR rs) -->* cfgB (encLWith (fst res) l_H) (encR (snd res)).
Proof.
  unfold sweepB. destruct rs as [|[z o c | p c] ts];
    try (split; [exact Hne | apply evstep_refl]).
  destruct (N.eqb z 0 &&! N.eqb o 1 &&! N.eqb c 0) eqn:H010;
    [| split; [exact Hne | apply evstep_refl]].
  repeat (apply Bool.andb_true_iff in H010 as [H010 ?]).
  apply N_eqb_eq_true in H010; subst z.
  match goal with H1 : N.eqb o 1 = true, H2 : N.eqb c 0 = true |- _ =>
    apply N_eqb_eq_true in H1; apply N_eqb_eq_true in H2; subst o c end.
  cbn [encR]. nat_norm. rewrite pWord_0_1, lpow_1.
  exact (sweepBAfter11_cone_spec ts ls l_H Hne).
Qed.

Lemma sweepE_cone_spec (rs : list RTok) : forall (ls : list LTok) (l_H : side),
  ls <> [] ->
  let res := sweepE ls rs in
  fst res <> [] /\
  cfgE (encLWith ls l_H) (encR rs) -->* cfgE (encLWith (fst res) l_H) (encR (snd res)).
Proof.
  induction rs as [|[z o c | p c] ts IH]; intros ls l_H Hne.
  - split; [exact Hne | apply evstep_refl].
  - cbn [sweepE]. destruct (N.eqb z 1) eqn:Hz1; [| split; [exact Hne | apply evstep_refl]].
    apply N_eqb_eq_true in Hz1; subst z.
    destruct (N.eqb o 0) eqn:Ho0.
    + apply N_eqb_eq_true in Ho0; subst o.
      assert (Hne1 : pushOnesL (2 * (c + 1)) ls <> []).
      { apply pushOnesL_pos_ne_nil. intro H0. assert (N.to_nat (2 * (c + 1)) = 0) by (rewrite H0; reflexivity). nlia. }
      destruct (IH (pushOnesL (2 * (c + 1)) ls) l_H Hne1) as [Hne2 Hr2].
      split; [exact Hne2 |].
      cbn [encR]. nat_norm. rewrite pWord_1_0.
      pose proof (step_e_01_pow (N.to_nat c + 1) (encLWith ls l_H) (encR ts)) as Hs.
      pose proof (encLWith_pushOnesL (2 * (c + 1)) ls l_H) as Hpush.
      nat_norm. rewrite <- Hpush in Hs.
      exact (ev_trans _ _ _ Hs Hr2).
    + apply N_eqb_false_nat in Ho0.
      cbn [fst snd].
      split; [apply pushOnesL_pos_ne_nil; discriminate |].
      rewrite <- (encR_decPairR 1 o c ts), encLWith_pushOnesL, encR_pushRP. nat_norm.
      rewrite lpow_1, (pWord_1_o_pos (N.to_nat o) ltac:(lia)), app_str.
      replace ([S1] ^^ 2) with [S1; S1] by reflexivity.
      exact (step_e_01 (encLWith ls l_H) _).
  - cbn [sweepE fst snd].
    split; [apply pushOnesL_pos_ne_nil; discriminate |].
    rewrite <- (encR_decMidR p c ts), encLWith_pushOnesL, encR_pushRP. nat_norm.
    rewrite pWord_0_0, lpow_1.
    replace ([S1] ^^ 2) with [S1; S1] by reflexivity.
    assert (Hrm : wRM (N.to_nat p) *> encR (decMidR p c ts) =
      [S0; S1] *> ([S1] *> encR (RPair 1 1 (2 * p + 1) :: RPair 1 0 0 :: decMidR p c ts))).
    { unfold wRM. replace (2 * (N.to_nat p + 1) + 1) with (1 + (2 * N.to_nat p + 2)) by lia.
      rewrite app_str, str_lpow_add, lpow_1.
      cbn [encR]. nat_norm.
      rewrite pWord_1_1, pWord_1_0, lpow_1.
      replace (2 * N.to_nat p + 1 + 1) with (2 * N.to_nat p + 2) by lia.
      reflexivity. }
    rewrite Hrm. exact (step_e_01 (encLWith ls l_H) _).
Qed.

Lemma stepBaseCone_sound (s s' : State) (l_H : side) :
  stepBaseCone s = Some s' -> encodeCone s l_H -->* encodeCone s' l_H.
Proof.
  unfold stepBaseCone. destruct (canStepBaseCone s) eqn:Hcan; [| discriminate].
  destruct s as [[m ls] rs].
  destruct m.
  - (* mC *)
    cbn [canStepBaseCone] in Hcan. cbn [stepBase].
    apply Bool.andb_true_iff in Hcan as [Hsw_ok Hcan1].
    pose proof (sweepC_cone_spec ls Hsw_ok rs l_H) as Hsw.
    destruct (sweepC ls rs) as [L1 R1]; cbn [fst snd] in Hsw.
    apply Bool.andb_true_iff in Hcan1 as [HL1_ne Hcan2].
    pose proof (encLWith_popBitL L1 (nonEmptyL_eq_true L1 HL1_ne) l_H) as Hp1.
    destruct (popBitL L1) as [b1 L2]; cbn [fst snd] in Hp1.
    destruct b1.
    + (* b1 = S0 *)
      assert (Hs1 : cfgC (encLWith L1 l_H) (encR R1) -->* cfgD (encLWith L2 l_H) (encR (pushOnesR 1 R1))).
      { rewrite Hp1, encR_pushOnesR. nat_norm. unfold cfgC, cfgD; cbn [lpow app Str_app]; execute. }
      pose proof (sweepD_cone_spec L2 (pushOnesR 1 R1) l_H) as [Hpop0 HrD].
      destruct (sweepD L2 (pushOnesR 1 R1)) as [L3 R3]; cbn [fst snd] in Hpop0, HrD.
      apply Bool.andb_true_iff in Hcan2 as [HL3_ne HL4_ne].
      pose proof (encLWith_popBitL L3 (nonEmptyL_eq_true L3 HL3_ne) l_H) as Hp2.
      destruct (popBitL L3) as [b2 L4]; cbn [fst snd] in Hp2, Hpop0, HL4_ne.
      subst b2.
      pose proof (encLWith_popBitL L4 (nonEmptyL_eq_true L4 HL4_ne) l_H) as Hp3.
      destruct (popBitL L4) as [b3 L5]; cbn [fst snd] in Hp3.
      destruct b3; intros Hsome; injection Hsome as <-; cbn [encodeCone].
      * assert (Hs2 : cfgD (encLWith L3 l_H) (encR R3) -->* cfgB (encLWith (pushOnesL 1 L5) l_H) (encR (pushOnesR 1 R3))).
        { rewrite Hp2, Hp3, encLWith_pushOnesL, encR_pushOnesR. nat_norm.
          unfold cfgD, cfgB; cbn [lpow app Str_app]; execute. }
        exact (ev_trans _ _ _ (ev_trans _ _ _ Hsw Hs1) (ev_trans _ _ _ HrD Hs2)).
      * assert (Hs2 : cfgD (encLWith L3 l_H) (encR R3) -->* cfgC (encLWith L5 l_H) (encR (pushZerosR 1 (pushOnesR 1 R3)))).
        { rewrite Hp2, Hp3, encR_pushZerosR, encR_pushOnesR. nat_norm.
          unfold cfgD, cfgC; cbn [lpow app Str_app]; execute. }
        exact (ev_trans _ _ _ (ev_trans _ _ _ Hsw Hs1) (ev_trans _ _ _ HrD Hs2)).
    + (* b1 = S1 *)
      apply Bool.andb_true_iff in Hcan2 as [HL2_ne Hcan3].
      pose proof (encLWith_popBitL L2 (nonEmptyL_eq_true L2 HL2_ne) l_H) as Hp2.
      destruct (popBitL L2) as [b2 L3]; cbn [fst snd] in Hp2.
      destruct b2; intros Hsome; injection Hsome as <-; cbn [encodeCone].
      * assert (Hs2 : cfgC (encLWith L1 l_H) (encR R1) -->* cfgC (encLWith L3 l_H) (encR (pushOnesR 2 R1))).
        { rewrite Hp1, Hp2, encR_pushOnesR. nat_norm.
          unfold cfgC; cbn [lpow app Str_app]; execute. }
        exact (ev_trans _ _ _ Hsw Hs2).
      * assert (Hs2 : cfgC (encLWith L1 l_H) (encR R1) -->* cfgE (encLWith (pushZerosL 1 L3) l_H) (encR (pushOnesR 1 R1))).
        { rewrite Hp1, Hp2, (encLWith_pushZerosL 1 L3 (nonEmptyL_eq_true L3 Hcan3) l_H), encR_pushOnesR. nat_norm.
          unfold cfgC, cfgE; cbn [lpow app Str_app]; execute. }
        exact (ev_trans _ _ _ Hsw Hs2).
  - (* mB *)
    cbn [canStepBaseCone] in Hcan. cbn [stepBase].
    pose proof (sweepB_cone_spec ls (nonEmptyL_eq_true ls Hcan) rs l_H) as [HL1_ne Hsw].
    destruct (sweepB ls rs) as [L1 R1]; cbn [fst snd] in HL1_ne, Hsw.
    pose proof (encR_popBitR R1) as Hp1.
    destruct (popBitR R1) as [r1 Rt1]; cbn [fst snd] in Hp1.
    destruct r1; intros Hsome; injection Hsome as <-; cbn [encodeCone].
    + assert (Hs1 : cfgB (encLWith L1 l_H) (encR R1) -->* cfgC (encLWith L1 l_H) (encR (pushOnesR 1 Rt1))).
      { rewrite Hp1, encR_pushOnesR. nat_norm. unfold cfgB, cfgC; cbn [lpow app Str_app]; execute. }
      exact (ev_trans _ _ _ Hsw Hs1).
    + assert (Hs1 : cfgB (encLWith L1 l_H) (encR R1) -->* cfgE (encLWith (pushZerosL 1 L1) l_H) (encR Rt1)).
      { rewrite Hp1, (encLWith_pushZerosL 1 L1 HL1_ne l_H). nat_norm. unfold cfgB, cfgE; cbn [lpow app Str_app]; execute. }
      exact (ev_trans _ _ _ Hsw Hs1).
  - (* mE *)
    cbn [canStepBaseCone] in Hcan. cbn [stepBase].
    pose proof (sweepE_cone_spec rs ls l_H (nonEmptyL_eq_true ls Hcan)) as [HL1_ne Hsw].
    destruct (sweepE ls rs) as [L1 R1]; cbn [fst snd] in HL1_ne, Hsw.
    pose proof (encR_popBitR R1) as Hp1.
    destruct (popBitR R1) as [r1 Rt1]; cbn [fst snd] in Hp1.
    pose proof (encR_popBitR Rt1) as Hp2.
    destruct (popBitR Rt1) as [r2 Rt2]; cbn [fst snd] in Hp2.
    destruct r1, r2; intros Hsome; injection Hsome as <-; cbn [encodeCone].
    + assert (Hs1 : cfgE (encLWith L1 l_H) (encR R1) -->* cfgHalt (encLWith (pushOnesL 1 L1) l_H) (encR Rt2)).
      { rewrite Hp1, Hp2, encLWith_pushOnesL. nat_norm. unfold cfgE, cfgHalt; cbn [lpow app Str_app]; execute. }
      exact (ev_trans _ _ _ Hsw Hs1).
    + assert (Hs1 : cfgE (encLWith L1 l_H) (encR R1) -->* cfgE (encLWith (pushOnesL 2 L1) l_H) (encR Rt2)).
      { rewrite Hp1, Hp2, encLWith_pushOnesL. nat_norm. unfold cfgE; cbn [lpow app Str_app]; execute. }
      exact (ev_trans _ _ _ Hsw Hs1).
    + assert (Hs1 : cfgE (encLWith L1 l_H) (encR R1) -->* cfgB (encLWith (pushOnesL 1 (pushZerosL 1 L1)) l_H) (encR Rt2)).
      { rewrite Hp1, Hp2, encLWith_pushOnesL, (encLWith_pushZerosL 1 L1 HL1_ne l_H). nat_norm.
        unfold cfgE, cfgB; cbn [lpow app Str_app]; execute. }
      exact (ev_trans _ _ _ Hsw Hs1).
    + assert (Hs1 : cfgE (encLWith L1 l_H) (encR R1) -->* cfgC (encLWith (pushZerosL 1 L1) l_H) (encR (pushZerosR 1 Rt2))).
      { rewrite Hp1, Hp2, (encLWith_pushZerosL 1 L1 HL1_ne l_H), encR_pushZerosR. nat_norm.
        unfold cfgE, cfgC; cbn [lpow app Str_app]; execute. }
      exact (ev_trans _ _ _ Hsw Hs1).
  - (* mHalt *)
    discriminate Hcan.
Qed.

(* ---- Cone Odometer Encodings & Helpers ---- *)

Fixpoint encConeD4 (xs : list nat) (r : side) : side :=
  match xs with
  | [] => [S0; S1; S1; S1; S1] *> r
  | kn :: rest => encConeD4 rest ((wT ^^ kn) *> ([S0; S1; S1; S1; S1] *> r))
  end.

Fixpoint encConeD1 (xs : list nat) (r : side) : side :=
  match xs with
  | [] => r
  | x :: xs' => encConeD1 xs' ((wT ^^ x) *> ([S0; S1] *> r))
  end.

Fixpoint encConeOdoIn (xs : list OdoItem) (r : side) : side :=
  match xs with
  | [] => [S0; S1; S1; S1; S1] *> r
  | it :: rest => encConeOdoIn rest (odo_encIn it r)
  end.

Lemma encOdoIn_zero_eq (xs : list OdoItem) : forall (r : side),
  encOdoIn 0 xs r = encConeOdoIn xs r.
Proof.
  induction xs as [|it rest IH]; intros r; [reflexivity | exact (IH (odo_encIn it r))].
Qed.

Lemma buildOdoOutR_cone_spec (xs : list OdoItem) :
  forall (acc : N) (rs : list RTok),
    N.to_nat (fst (buildOdoOutR acc xs rs)) = odoAcc (N.to_nat acc) xs /\
    encR (snd (buildOdoOutR acc xs rs)) = encConeD1 (subOdo (N.to_nat acc) xs) (encR rs).
Proof.
  induction xs as [|it rest IH]; intros acc rs.
  - cbn [buildOdoOutR odoAcc subOdo encConeD1 fst snd]. split; reflexivity.
  - destruct it as [k | k | k | k]; cbn [buildOdoOutR odoAcc subOdo odo_carries odo_keff encConeD1].
    + destruct (IH (2 * acc)%N (pushD1R (k - acc) rs)) as [H1 H2].
      nat_norm. rewrite Nat.add_0_r.
      split; [exact H1 | rewrite H2, encR_pushD1R; nat_norm; reflexivity].
    + destruct (IH (2 * acc + 1)%N (pushD1R (k - acc) rs)) as [H1 H2].
      nat_norm.
      split; [exact H1 | rewrite H2, encR_pushD1R; nat_norm; reflexivity].
    + destruct (IH (2 * acc + 1)%N (pushD1R (k + 1 - acc) rs)) as [H1 H2].
      nat_norm.
      split; [exact H1 | rewrite H2, encR_pushD1R; nat_norm; reflexivity].
    + destruct (IH (2 * acc + 2)%N (pushD1R (k + 1 - acc) rs)) as [H1 H2].
      nat_norm.
      split; [exact H1 | rewrite H2, encR_pushD1R; nat_norm; reflexivity].
Qed.

Lemma encConeD1_eq_encMidD1 (xs : list nat) :
  forall (p2 : nat) (acc : list nat) (r : side),
    1 <= p2 ->
    towerOk (2 * p2) xs = true ->
    encConeD1 (subTower p2 xs) (encMidD1 acc r) = encMidD1 (revSubMinus2 p2 xs acc) r.
Proof.
  induction xs as [|x xs IH]; intros p2 acc r Hp1 Hok; [reflexivity |].
  cbn [towerOk] in Hok. apply Bool.andb_true_iff in Hok as [Hx Hok].
  apply Nat.leb_le in Hx.
  cbn [subTower encConeD1 revSubMinus2].
  assert (Hrw : (wT ^^ (x - (p2 - 1))) *> ([S0; S1] *> encMidD1 acc r) =
                encMidD1 ((x - (p2 - 1) - 2) :: acc) r).
  { cbn [encMidD1]. replace ((x - (p2 - 1) - 2) + 2) with (x - (p2 - 1)) by lia. reflexivity. }
  rewrite Hrw.
  exact (IH (2 * p2) ((x - (p2 - 1) - 2) :: acc) r ltac:(lia) Hok).
Qed.

Lemma encMidD4Out_eq_encConeD4 (xs : list nat) :
  forall (p2 : nat) (acc : list nat) (r : side),
    1 <= p2 ->
    towerOk (2 * p2) xs = true ->
    encConeD4 (shiftTower p2 xs) (encMidD4Out acc r) =
      [S0; S1; S1; S1; S1] *> encMidD4Out (revSubMinus2 p2 xs acc) r.
Proof.
  induction xs as [|x xs IH]; intros p2 acc r Hp1 Hok; [reflexivity |].
  cbn [towerOk] in Hok. apply Bool.andb_true_iff in Hok as [Hx Hok].
  apply Nat.leb_le in Hx.
  cbn [shiftTower encConeD4 revSubMinus2].
  assert (Hrw : (wT ^^ (x - p2)) *> ([S0; S1; S1; S1; S1] *> encMidD4Out acc r) =
                encMidD4Out ((x - (p2 - 1) - 2) :: acc) r).
  { cbn [encMidD4Out]. replace ((x - (p2 - 1) - 2) + 1) with (x - p2) by lia. reflexivity. }
  rewrite Hrw.
  exact (IH (2 * p2) ((x - (p2 - 1) - 2) :: acc) r ltac:(lia) Hok).
Qed.

Lemma encConeD1_eq_encMidD1_decOne (xs : list nat) :
  forall (p2 : nat) (acc : list nat) (r : side),
    1 <= p2 ->
    towerOk p2 (decOne xs) = true ->
    encConeD1 xs (encMidD1 acc r) = encMidD1 (revDecTwo xs acc) r.
Proof.
  induction xs as [|x xs IH]; intros p2 acc r Hp Hok; [reflexivity |].
  cbn [decOne towerOk] in Hok. apply Bool.andb_true_iff in Hok as [Hx Hok].
  apply Nat.leb_le in Hx.
  cbn [encConeD1 revDecTwo].
  assert (Hrw : (wT ^^ x) *> ([S0; S1] *> encMidD1 acc r) = encMidD1 ((x - 2) :: acc) r).
  { cbn [encMidD1]. replace ((x - 2) + 2) with x by lia. reflexivity. }
  rewrite Hrw.
  exact (IH (2 * p2) ((x - 2) :: acc) r ltac:(lia) Hok).
Qed.

Lemma encConeD4_decOne_eq_encMidD4Out (xs : list nat) :
  forall (p2 : nat) (acc : list nat) (r : side),
    1 <= p2 ->
    towerOk p2 (decOne xs) = true ->
    encConeD4 (decOne xs) (encMidD4Out acc r) =
      [S0; S1; S1; S1; S1] *> encMidD4Out (revDecTwo xs acc) r.
Proof.
  induction xs as [|x xs IH]; intros p2 acc r Hp Hok; [reflexivity |].
  cbn [decOne towerOk] in Hok. apply Bool.andb_true_iff in Hok as [Hx Hok].
  apply Nat.leb_le in Hx.
  cbn [decOne encConeD4 revDecTwo].
  assert (Hrw : (wT ^^ (x - 1)) *> ([S0; S1; S1; S1; S1] *> encMidD4Out acc r) =
                encMidD4Out ((x - 2) :: acc) r).
  { cbn [encMidD4Out]. replace ((x - 2) + 1) with (x - 1) by lia. reflexivity. }
  rewrite Hrw.
  exact (IH (2 * p2) ((x - 2) :: acc) r ltac:(lia) Hok).
Qed.

Definition isConeOdoL (ls : list LTok) : option bool :=
  match ls with
  | [] => Some false
  | [LPair z o c] =>
    if N.eqb z 2 &&! N.eqb o 1 &&! N.eqb c 0 then Some true else None
  | _ => None
  end.

Lemma isConeOdoL_enc (ls : list LTok) (isU0 : bool) (l_H : side) :
  isConeOdoL ls = Some isU0 ->
  encLWith ls l_H = (if isU0 then [S0; S0; S1; S1] *> l_H else l_H).
Proof.
  unfold isConeOdoL.
  destruct ls as [|[z o c | ? ?] [|? ?]]; intro H; try discriminate H.
  - injection H as <-. reflexivity.
  - destruct (N.eqb z 2 &&! N.eqb o 1 &&! N.eqb c 0) eqn:Hcond; [| discriminate H].
    repeat (apply Bool.andb_true_iff in Hcond as [Hcond ?]).
    apply N_eqb_eq_true in Hcond; subst z.
    match goal with H1 : N.eqb o 1 = true, H2 : N.eqb c 0 = true |- _ =>
      apply N_eqb_eq_true in H1; apply N_eqb_eq_true in H2; subst o c end.
    injection H as <-. cbn [encLWith]. nat_norm. rewrite lpow_1. reflexivity.
Qed.

(* ========================================================================= *)
(* Section 10: Closed-Form N-Shuttle Helpers (Binary N)                      *)
(* ========================================================================= *)

Local Open Scope N_scope.

Definition repFalseWH (p c : N) (acc : list (bool * N)) : list (bool * N) :=
  N.iter c (fun xs => (false, p) :: xs) acc.

Fixpoint parseLWHBody (ls : list LTok) : option (list (bool * N)) :=
  match ls with
  | [] => Some []
  | LMid p c :: rest =>
    match parseLWHBody rest with
    | Some tail => Some ((false, p) :: repFalseWH p c tail)
    | None => None
    end
  | LPair z o c0 :: LMid p c :: rest =>
    if N.eqb z 2 &&! N.eqb o 0 &&! N.eqb c0 0 then
      match parseLWHBody rest with
      | Some tail => Some ((true, p) :: repFalseWH p c tail)
      | None => None
      end
    else None
  | _ => None
  end.

Definition parseLWH (ls : list LTok) : option (list (bool * N)) :=
  match ls with
  | LPair z o c :: body =>
    if N.eqb z 1 &&! N.eqb o 0 &&! N.eqb c 0 then parseLWHBody body else None
  | _ => None
  end.

Definition pushOneWH (odd : bool) (p : N) (acc : list LTok) : list LTok :=
  let acc1 :=
    match acc with
    | LMid p' c :: ts =>
      if N.eqb p p' then LMid p (c + 1) :: ts
      else LMid p 0 :: LMid p' c :: ts
    | _ => LMid p 0 :: acc
    end in
  if odd then LPair 2 0 0 :: acc1 else acc1.

Fixpoint buildLWHBody (items : list (bool * N)) : list LTok :=
  match items with
  | [] => []
  | (odd, p) :: rest => pushOneWH odd p (buildLWHBody rest)
  end.

Definition buildLWH (items : list (bool * N)) : list LTok :=
  LPair 1 0 0 :: buildLWHBody items.

Fixpoint lastOddFalse (items : list (bool * N)) : bool :=
  match items with
  | [] => false
  | [(odd, _)] => negb odd
  | _ :: rest => lastOddFalse rest
  end.

Fixpoint calcPassUC (acc : N) (odds : list bool) : list bool * list N * N :=
  match odds with
  | [] => ([], [], acc)
  | odd :: rest =>
    let keffOff := if odd then 3 else 2 in
    let oddOut := negb (N.odd (acc + keffOff)) in
    let targetOff := if oddOut then 4 else 3 in
    let d := N.div2 (acc + targetOff - keffOff) in
    let acc' := 2 * acc + 1 in
    let '(oddsRest, dsRest, accEnd) := calcPassUC acc' rest in
    (oddOut :: oddsRest, d :: dsRest, accEnd)
  end.

Fixpoint calcPassU01 (isU1 : bool) (acc : N) (odds : list bool) : list bool * list N * N :=
  match odds with
  | [] => ([], [], acc)
  | odd :: rest =>
    let off := if isU1 then 1 else 3 in
    let hd5 := if odd then 1 else 0 in
    let keffOff := off + hd5 in
    let carries := if odd then 2 else 0 in
    let oddOut := negb (N.odd (acc + keffOff)) in
    let targetOff := if oddOut then 4 else 3 in
    let d := N.div2 (acc + targetOff - keffOff) in
    let acc' := 2 * acc + carries in
    let '(oddsRest, dsRest, accEnd) := calcPassU01 odd acc' rest in
    (oddOut :: oddsRest, d :: dsRest, accEnd)
  end.

Definition beqBool (a b : bool) : bool :=
  match a, b with
  | true, true | false, false => true
  | _, _ => false
  end.

Fixpoint beqBools (xs ys : list bool) : bool :=
  match xs, ys with
  | [], [] => true
  | a :: xs', b :: ys' => beqBool a b &&! beqBools xs' ys'
  | _, _ => false
  end.

Fixpoint zipAddN (xs ys : list N) : list N :=
  match xs, ys with
  | x :: xs', y :: ys' => (x + y) :: zipAddN xs' ys'
  | _, _ => []
  end.

Definition calcShuttle1 (cOdd : bool) (odds0 : list bool) : option (list N * N) :=
  if cOdd then
    let '(odds1, d1, acc1) := calcPassU01 true 1 odds0 in
    let '(odds2, d2, acc2) := calcPassUC 0 odds1 in
    if beqBools odds2 odds0 then
      Some (zipAddN d1 d2, 2 * (acc1 + 1) + 2 * (acc2 + 1))
    else None
  else
    let '(odds1, d1, acc1) := calcPassU01 false 0 odds0 in
    if beqBools odds1 odds0 then
      Some (d1, 2 * (acc1 + 1))
    else None.

Fixpoint checkWHBounds (n : N) (items : list (bool * N)) (ds : list N) : bool :=
  match items, ds with
  | [], [] => true
  | (_, p) :: items', d :: ds' =>
    (N.eqb d 0 || N.leb (1 + n * d) p) &&! checkWHBounds n items' ds'
  | _, _ => false
  end.

Fixpoint applyWHDeltas (n : N) (items : list (bool * N)) (ds : list N) : list (bool * N) :=
  match items, ds with
  | (odd, p) :: items', d :: ds' => (odd, p - n * d) :: applyWHDeltas n items' ds'
  | _, _ => []
  end.

Local Open Scope nat_scope.

Definition encWHItem (odd : bool) (p : N) (l : side) : side :=
  if odd then wZ *> (wLM (N.to_nat p) *> l) else wLM (N.to_nat p) *> l.

Fixpoint encWHBody (items : list (bool * N)) (l : side) : side :=
  match items with
  | [] => l
  | (odd, p) :: rest => encWHItem odd p (encWHBody rest l)
  end.

Lemma encLWith_pushOneWH (odd : bool) (p : N) (acc : list LTok) (l_H : side) :
  encLWith (pushOneWH odd p acc) l_H = encWHItem odd p (encLWith acc l_H).
Proof.
  assert (Hacc1 : encLWith
    (match acc with
     | LMid p' c :: ts => if N.eqb p p' then LMid p (c + 1) :: ts else LMid p 0 :: LMid p' c :: ts
     | _ => LMid p 0 :: acc
     end) l_H = wLM (N.to_nat p) *> encLWith acc l_H).
  { destruct acc as [|[z' o' c | p' c] ts].
    - cbn [encLWith]. nat_norm. rewrite lpow_1. reflexivity.
    - cbn [encLWith]. nat_norm. rewrite lpow_1. reflexivity.
    - destruct (N.eqb p p') eqn:Hp.
      + apply N_eqb_eq_true in Hp; subst p'.
        cbn [encLWith]. nat_norm.
        replace (N.to_nat c + 1 + 1) with ((N.to_nat c + 1) + 1) by lia.
        rewrite str_lpow_S. reflexivity.
      + cbn [encLWith]. nat_norm. rewrite lpow_1. reflexivity. }
  unfold pushOneWH, encWHItem. destruct odd.
  - cbn [encLWith]. nat_norm. rewrite pWord_2_0, lpow_1, Hacc1. reflexivity.
  - exact Hacc1.
Qed.

Lemma encLWith_buildLWHBody (items : list (bool * N)) (l_H : side) :
  encLWith (buildLWHBody items) l_H = encWHBody items l_H.
Proof.
  induction items as [|[odd p] rest IH]; cbn [buildLWHBody encWHBody]; [reflexivity |].
  rewrite encLWith_pushOneWH, IH. reflexivity.
Qed.

Lemma encLWith_buildLWH (items : list (bool * N)) (l_H : side) :
  encLWith (buildLWH items) l_H = [S0; S1] *> encWHBody items l_H.
Proof.
  unfold buildLWH. cbn [encLWith]. nat_norm.
  rewrite pWord_1_0, lpow_1, encLWith_buildLWHBody. reflexivity.
Qed.

Lemma encWHBody_repFalseWH_nat (p : N) (m : nat) (tail : list (bool * N)) (l_H : side) :
  encWHBody (Nat.iter m (fun xs => (false, p) :: xs) tail) l_H =
  (wLM (N.to_nat p) ^^ m) *> encWHBody tail l_H.
Proof.
  induction m as [|m IH]; [reflexivity |].
  change (Nat.iter (S m) (fun xs => (false, p) :: xs) tail)
    with ((false, p) :: Nat.iter m (fun xs => (false, p) :: xs) tail).
  cbn [encWHBody encWHItem].
  rewrite IH, <- str_lpow_S. replace (m + 1) with (S m) by lia. reflexivity.
Qed.

Lemma encWHBody_repFalseWH (p c : N) (tail : list (bool * N)) (l_H : side) :
  encWHBody (repFalseWH p c tail) l_H = (wLM (N.to_nat p) ^^ N.to_nat c) *> encWHBody tail l_H.
Proof.
  unfold repFalseWH. rewrite N2Nat.inj_iter. apply encWHBody_repFalseWH_nat.
Qed.

Lemma parseLWHBody_enc_aux (n : nat) : forall (body : list LTok) (items : list (bool * N)) (l_H : side),
  length body <= n ->
  parseLWHBody body = Some items ->
  encLWith body l_H = encWHBody items l_H.
Proof.
  induction n as [|n IH]; intros body items l_H Hlen Hp.
  - destruct body; [injection Hp as <-; reflexivity | simpl in Hlen; lia].
  - destruct body as [|[z o c0 | p c] rest].
    + injection Hp as <-. reflexivity.
    + destruct rest as [|[? ? ? | p c] rest2]; try discriminate Hp.
      cbn [parseLWHBody] in Hp.
      destruct (N.eqb z 2 &&! N.eqb o 0 &&! N.eqb c0 0) eqn:Hcond; [| discriminate Hp].
      repeat (apply Bool.andb_true_iff in Hcond as [Hcond ?]).
      apply N_eqb_eq_true in Hcond; subst z.
      match goal with H1 : N.eqb o 0 = true, H2 : N.eqb c0 0 = true |- _ =>
        apply N_eqb_eq_true in H1; apply N_eqb_eq_true in H2; subst o c0 end.
      destruct (parseLWHBody rest2) as [tail |] eqn:Hpr; [| discriminate Hp].
      injection Hp as <-.
      cbn [encLWith encWHBody encWHItem]. nat_norm.
      rewrite pWord_2_0, lpow_1, str_lpow_S, encWHBody_repFalseWH, (IH rest2 tail l_H ltac:(simpl in Hlen; lia) Hpr).
      reflexivity.
    + cbn [parseLWHBody] in Hp.
      destruct (parseLWHBody rest) as [tail |] eqn:Hpr; [| discriminate Hp].
      injection Hp as <-.
      cbn [encLWith encWHBody encWHItem].
      rewrite str_lpow_S, encWHBody_repFalseWH, (IH rest tail l_H ltac:(simpl in Hlen; lia) Hpr).
      reflexivity.
Qed.

Lemma parseLWHBody_enc (body : list LTok) (items : list (bool * N)) (l_H : side) :
  parseLWHBody body = Some items -> encLWith body l_H = encWHBody items l_H.
Proof. exact (parseLWHBody_enc_aux (length body) body items l_H (Nat.le_refl _)). Qed.

Lemma parseLWH_enc (ls : list LTok) (items : list (bool * N)) (l_H : side) :
  parseLWH ls = Some items -> encLWith ls l_H = [S0; S1] *> encWHBody items l_H.
Proof.
  unfold parseLWH. destruct ls as [|[z o c | ? ?] body]; intro H; try discriminate H.
  destruct (N.eqb z 1 &&! N.eqb o 0 &&! N.eqb c 0) eqn:Hcond; [| discriminate H].
  repeat (apply Bool.andb_true_iff in Hcond as [Hcond ?]).
  apply N_eqb_eq_true in Hcond; subst z.
  match goal with H1 : N.eqb o 0 = true, H2 : N.eqb c 0 = true |- _ =>
    apply N_eqb_eq_true in H1; apply N_eqb_eq_true in H2; subst o c end.
  cbn [encLWith]. nat_norm. rewrite pWord_1_0, lpow_1.
  rewrite (parseLWHBody_enc body items l_H H). reflexivity.
Qed.

Lemma beqBool_eq (a b : bool) : beqBool a b = true -> a = b.
Proof. destruct a, b; simpl; intro H; try reflexivity; discriminate H. Qed.

Lemma beqBools_eq (xs : list bool) : forall (ys : list bool), beqBools xs ys = true -> xs = ys.
Proof.
  induction xs as [|a xs IH]; intros [|b ys] H; cbn [beqBools] in H; try reflexivity; try discriminate H.
  apply Bool.andb_true_iff in H as [H1 H2].
  f_equal; [exact (beqBool_eq a b H1) | exact (IH ys H2)].
Qed.

Lemma word_1_100_pow (d : nat) (s : side) :
  [S1] *> (([S1; S0; S0] ^^ d) *> ([S1] *> s)) = [S1; S1] *> ((wZ ^^ d) *> s).
Proof.
  destruct d as [|d'].
  - reflexivity.
  - replace (S d') with (d' + 1) by lia.
    rewrite str_lpow_S.
    change ([S1] *> ([S1; S0; S0] *> (([S1; S0; S0] ^^ d') *> ([S1] *> s))))
      with ([S1; S1] *> ([S0; S0] *> (([S1; S0; S0] ^^ d') *> ([S1] *> s)))).
    rewrite word_00_100_pow. reflexivity.
Qed.

Lemma shuttle_turn_def (u : side) :
  cfgB ([S1; S0; S0; S1; S0; S0] *> u) (const S0) -->*
  cfgB ([S1] *> u) ([S1; S1; S1; S1; S1] *> ([S1] *> const S0)).
Proof.
  unfold cfgB; cbn [Str_app].
  replace (const S0) with (S0 >> S0 >> S0 >> const S0) at 1
    by (rewrite !cons_zero_const0; reflexivity).
  execute.
Qed.

Lemma shuttle_entry_gen (d : nat) (l0 : side) :
  cfgE ([S0; S1] *> l0) ((wT ^^ (d + 3)) *> const S0) -->*
  cfgB ([S1; S1] *> ((wZ ^^ d) *> ([S0; S1; S1; S0; S1] *> l0)))
       ([S1; S1; S1; S1; S1] *> ([S1] *> const S0)).
Proof.
  replace (d + 3) with (2 + (d + 1)) by lia.
  rewrite (str_lpow_add wT 2 (d + 1)).
  change ((wT ^^ 2) *> ((wT ^^ (d + 1)) *> const S0))
    with ([S0; S1; S1; S0; S1; S1] *> ((wT ^^ (d + 1)) *> const S0)).
  pose proof (carry_sub2_pre ([S0; S1] *> l0) ((wT ^^ (d + 1)) *> const S0)) as H1.
  change ([S0; S1; S1] *> ([S0; S1] *> l0)) with ([S0; S1; S1; S0; S1] *> l0) in H1.
  pose proof (step_b_110_pow (d + 1) ([S1] *> ([S0; S1; S1; S0; S1] *> l0)) (const S0)) as H2.
  replace ([S1; S1] *> const S0) with ([S1; S1; S0] *> const S0) in H2
    by (simpl; rewrite cons_zero_const0; reflexivity).
  pose proof (step_b_110 (([S1; S0; S0] ^^ (d + 1)) *> ([S1] *> ([S0; S1; S1; S0; S1] *> l0))) (const S0)) as H3.
  rewrite (str_lpow_S [S1; S0; S0] d) in H2, H3.
  change ([S1; S0; S0] *> ([S1; S0; S0] *> (([S1; S0; S0] ^^ d) *> ([S1] *> ([S0; S1; S1; S0; S1] *> l0)))))
    with ([S1; S0; S0; S1; S0; S0] *> (([S1; S0; S0] ^^ d) *> ([S1] *> ([S0; S1; S1; S0; S1] *> l0)))) in H3.
  pose proof (shuttle_turn_def (([S1; S0; S0] ^^ d) *> ([S1] *> ([S0; S1; S1; S0; S1] *> l0)))) as H4.
  rewrite word_1_100_pow in H4.
  exact (ev_trans _ _ _ (ev_trans _ _ _ (ev_trans _ _ _ H1 H2) H3) H4).
Qed.

Lemma turn_b_111_def (s : side) :
  cfgB s ([S1; S1; S1] *> const S0) -->* cfgC ([S0; S0] *> s) (const S0).
Proof.
  unfold cfgB, cfgC; cbn [Str_app].
  replace (const S0) with (S0 >> const S0) at 1
    by (rewrite cons_zero_const0; reflexivity).
  execute.
Qed.

Lemma bottom_e_1_def (k : nat) (u : side) :
  cfgE u ((wT ^^ (k + 2)) *> ([S1] *> const S0)) -->*
  cfgC ((wZ ^^ (k + 1)) *> ([S0; S1; S1] *> u)) (const S0).
Proof.
  replace (k + 2) with (2 + k) by lia.
  rewrite (str_lpow_add wT 2 k).
  change ((wT ^^ 2) *> ((wT ^^ k) *> ([S1] *> const S0)))
    with ([S0; S1; S1; S0; S1; S1] *> ((wT ^^ k) *> ([S1] *> const S0))).
  pose proof (carry_sub2_pre u ((wT ^^ k) *> ([S1] *> const S0))) as H1.
  pose proof (step_b_110_pow k ([S1] *> ([S0; S1; S1] *> u)) ([S1] *> const S0)) as H2.
  change ([S1; S1] *> ([S1] *> const S0)) with ([S1; S1; S1] *> const S0) in H2.
  pose proof (turn_b_111_def (([S1; S0; S0] ^^ k) *> ([S1] *> ([S0; S1; S1] *> u)))) as H3.
  rewrite word_00_100_pow in H3.
  exact (ev_trans _ _ _ (ev_trans _ _ _ H1 H2) H3).
Qed.

Lemma shuttle_even_bot (m : nat) (l0 : side) :
  cfgE ([S0; S1] *> l0) ((wT ^^ (2 * m + 3)) *> const S0) -->*
  cfgC ([S0; S0; S1; S1] *> l0) ([S0; S1; S1; S1; S1] *> ((wT ^^ (2 * m + 1)) *> const S0)).
Proof.
  pose proof (shuttle_entry_gen (2 * m) l0) as H1.
  pose proof (pair12_pow m ([S0; S1; S1; S0; S1] *> l0) ([S1] *> const S0)) as H2.
  change ([S1; S1] *> ([S0; S1; S1; S0; S1] *> l0)) with ([S1; S1; S0; S1; S1; S0; S1] *> l0) in H2.
  pose proof (up_LM_step3 l0 ((wT ^^ (2 * m)) *> ([S1] *> const S0))) as H3.
  assert (Hwt : wT *> (wT *> ((wT ^^ (2 * m)) *> ([S1] *> const S0))) = (wT ^^ (2 * m + 2)) *> ([S1] *> const S0)).
  { replace (2 * m + 2) with (2 + 2 * m) by lia. rewrite (str_lpow_add wT 2 (2 * m)). reflexivity. }
  rewrite Hwt in H3.
  pose proof (bottom_e_1_def (2 * m) ([S0; S1; S0; S0; S1; S1] *> l0)) as H4.
  change ([S0; S1; S1] *> ([S0; S1; S0; S0; S1; S1] *> l0))
    with ([S0; S1; S1; S0; S1; S0; S0; S1; S1] *> l0) in H4.
  pose proof (step_c_001_pow (2 * m + 1) ([S0; S1; S1; S0; S1; S0; S0; S1; S1] *> l0) (const S0)) as H5.
  pose proof (up_LM_step7 l0 ((wT ^^ (2 * m + 1)) *> const S0)) as H6.
  exact (ev_trans _ _ _ (ev_trans _ _ _ (ev_trans _ _ _ (ev_trans _ _ _ (ev_trans _ _ _ H1 H2) H3) H4) H5) H6).
Qed.

Lemma shuttle_odd_bot1 (m : nat) (l0 : side) :
  cfgE ([S0; S1] *> l0) ((wT ^^ (2 * m + 4)) *> const S0) -->*
  cfgC ([S1; S0; S1] *> l0) ([S0; S1; S1; S1; S1; S1] *> ((wT ^^ (2 * m + 2)) *> ([S1] *> const S0))).
Proof.
  replace (2 * m + 4) with ((2 * m + 1) + 3) by lia.
  pose proof (shuttle_entry_gen (2 * m + 1) l0) as H1.
  rewrite str_lpow_S, str_lpow_comm in H1.
  pose proof (pair12_pow m (wZ *> ([S0; S1; S1; S0; S1] *> l0)) ([S1] *> const S0)) as H2.
  change ([S1; S1] *> (wZ *> ([S0; S1; S1; S0; S1] *> l0)))
    with ([S1; S1; S0; S0; S1; S0; S1; S1; S0; S1] *> l0) in H2.
  pose proof (u0_odd_finish l0 ((wT ^^ (2 * m)) *> ([S1] *> const S0))) as H3.
  assert (Hwt : wT *> (wT *> ((wT ^^ (2 * m)) *> ([S1] *> const S0))) = (wT ^^ (2 * m + 2)) *> ([S1] *> const S0)).
  { replace (2 * m + 2) with (2 + 2 * m) by lia. rewrite (str_lpow_add wT 2 (2 * m)). reflexivity. }
  rewrite Hwt in H3.
  exact (ev_trans _ _ _ (ev_trans _ _ _ H1 H2) H3).
Qed.

Lemma shuttle_odd_bot2 (m : nat) (l1 : side) :
  cfgE ([S0; S1] *> l1) (wT *> ((wT ^^ (2 * m + 2)) *> ([S1] *> const S0))) -->*
  cfgC l1 ([S0; S1; S1; S1; S1] *> ((wT ^^ (2 * m + 2)) *> const S0)).
Proof.
  rewrite wt_cons_pow.
  replace (2 * m + 2 + 1) with ((2 * m + 1) + 2) by lia.
  pose proof (bottom_e_1_def (2 * m + 1) ([S0; S1] *> l1)) as H1.
  assert (HL1 : (wZ ^^ (2 * m + 1 + 1)) *> ([S0; S1; S1] *> ([S0; S1] *> l1)) = wLM m *> l1).
  { unfold wLM. replace (2 * (m + 1)) with (2 * m + 1 + 1) by lia. rewrite app_str. reflexivity. }
  rewrite HL1 in H1.
  pose proof (up_c_lm_one m l1 (const S0)) as H2.
  replace (2 * (m + 1)) with (2 * m + 2) in H2 by lia.
  exact (ev_trans _ _ _ H1 H2).
Qed.

Fixpoint whOdoUC (items : list (bool * N)) : list OdoItem :=
  match items with
  | [] => []
  | (odd, p) :: rest => OdoD4 (2 * p + (if odd then 3 else 2))%N :: whOdoUC rest
  end.

Fixpoint whOdoU01 (isU1 : bool) (items : list (bool * N)) : list OdoItem :=
  match items with
  | [] => []
  | (odd, p) :: rest =>
    let k := (2 * p + (if isU1 then 1 else 3))%N in
    (if odd then OdoD5D4 k else OdoD1 k) :: whOdoU01 odd rest
  end.

Fixpoint whTargetXs (items : list (bool * N)) : list nat :=
  match items with
  | [] => []
  | (oddOut, p') :: rest => (2 * N.to_nat p' + (if oddOut then 4 else 3)) :: whTargetXs rest
  end.

Lemma up_wh_uc_spec (items : list (bool * N)) : forall (l_H r : side),
  cfgC (encWHBody items l_H) ([S0; S1; S1; S1; S1] *> r) -->*
  cfgC l_H (encConeOdoIn (whOdoUC items) r).
Proof.
  induction items as [|[odd p] rest IH]; intros l_H r; [apply evstep_refl |].
  destruct odd; cbn [encWHBody encWHItem whOdoUC encConeOdoIn odo_encIn].
  - pose proof (step_c_001 (wLM (N.to_nat p) *> encWHBody rest l_H) ([S0; S1; S1; S1; S1] *> r)) as H0.
    pose proof (up_c_lm_one (N.to_nat p) (encWHBody rest l_H) (wT *> ([S0; S1; S1; S1; S1] *> r))) as H1.
    assert (Hwt : (wT ^^ (2 * (N.to_nat p + 1))) *> (wT *> ([S0; S1; S1; S1; S1] *> r)) =
                  (wT ^^ N.to_nat (2 * p + 3)%N) *> ([S0; S1; S1; S1; S1] *> r)).
    { rewrite <- str_lpow_comm, <- str_lpow_S. f_equal. f_equal. nlia. }
    rewrite Hwt in H1.
    exact (ev_trans _ _ _ (ev_trans _ _ _ H0 H1) (IH l_H _)).
  - pose proof (up_c_lm_one (N.to_nat p) (encWHBody rest l_H) ([S0; S1; S1; S1; S1] *> r)) as H1.
    replace (2 * (N.to_nat p + 1)) with (N.to_nat (2 * p + 2)%N) in H1 by nlia.
    exact (ev_trans _ _ _ H1 (IH l_H _)).
Qed.

Lemma up_wh_u01_spec (items : list (bool * N)) : forall (isU1 : bool) (l_H r : side),
  lastOddFalse items = true ->
  cfgC (if isU1 then [S1; S0; S1] *> encWHBody items l_H else [S0; S0; S1; S1] *> encWHBody items l_H)
       (if isU1 then [S0; S1; S1; S1; S1; S1] *> r else [S0; S1; S1; S1; S1] *> r) -->*
  cfgC ([S0; S0; S1; S1] *> l_H)
       (encConeOdoIn (whOdoU01 isU1 items) (if isU1 then [S0; S1; S1; S1; S1; S1] *> r else r)).
Proof.
  induction items as [|[odd p] rest IH]; intros isU1 l_H r Hlast; [discriminate Hlast |].
  destruct rest as [|t2 rest'].
  - cbn [lastOddFalse] in Hlast. destruct odd; [discriminate Hlast |].
    destruct isU1; cbn [encWHBody encWHItem whOdoU01 encConeOdoIn odo_encIn].
    + pose proof (u1_to_u0 (N.to_nat p) l_H r) as H1.
      replace (2 * N.to_nat p + 1) with (N.to_nat (2 * p + 1)%N) in H1 by nlia.
      exact H1.
    + pose proof (up_LM_one_ge3 (N.to_nat p) l_H r) as H1.
      assert (Hrm : wRM (N.to_nat p) *> r = (wT ^^ N.to_nat (2 * p + 3)%N) *> ([S0; S1] *> r)).
      { unfold wRM. rewrite app_str. f_equal. f_equal. nlia. }
      rewrite Hrm in H1. exact H1.
  - change (lastOddFalse (t2 :: rest') = true) in Hlast.
    destruct isU1, odd; cbn [encWHBody encWHItem whOdoU01 encConeOdoIn odo_encIn].
    + pose proof (u1_to_u1 (N.to_nat p) (encWHBody (t2 :: rest') l_H) r) as H1.
      replace (2 * N.to_nat p + 1) with (N.to_nat (2 * p + 1)%N) in H1 by nlia.
      exact (ev_trans _ _ _ H1 (IH true l_H _ Hlast)).
    + pose proof (u1_to_u0 (N.to_nat p) (encWHBody (t2 :: rest') l_H) r) as H1.
      replace (2 * N.to_nat p + 1) with (N.to_nat (2 * p + 1)%N) in H1 by nlia.
      exact (ev_trans _ _ _ H1 (IH false l_H _ Hlast)).
    + pose proof (u0_to_u1 (N.to_nat p) (encWHBody (t2 :: rest') l_H) r) as H1.
      replace (2 * N.to_nat p + 3) with (N.to_nat (2 * p + 3)%N) in H1 by nlia.
      exact (ev_trans _ _ _ H1 (IH true l_H _ Hlast)).
    + pose proof (up_LM_one_ge3 (N.to_nat p) (encWHBody (t2 :: rest') l_H) r) as H1.
      assert (Hrm : wRM (N.to_nat p) *> r = (wT ^^ N.to_nat (2 * p + 3)%N) *> ([S0; S1] *> r)).
      { unfold wRM. rewrite app_str. f_equal. f_equal. nlia. }
      rewrite Hrm in H1.
      exact (ev_trans _ _ _ H1 (IH false l_H _ Hlast)).
Qed.

Lemma down_wh_item_spec (oddOut : bool) (p' : N) (l r : side) :
  cfgE ([S0; S1] *> l) ((wT ^^ (2 * N.to_nat p' + (if oddOut then 4 else 3))) *> ([S0; S1] *> r)) -->*
  cfgE ([S0; S1] *> encWHItem oddOut p' l) r.
Proof.
  destruct oddOut; cbn [encWHItem].
  - replace (2 * N.to_nat p' + 4) with ((2 * N.to_nat p' + 2) + 2) by lia.
    pose proof (carry_sub2 (2 * N.to_nat p' + 2) ([S0; S1] *> l) r) as H1.
    assert (HL : (wZ ^^ (2 * N.to_nat p' + 2 + 1)) *> ([S0; S1; S1] *> ([S0; S1] *> l)) =
                 wZ *> (wLM (N.to_nat p') *> l)).
    { replace (2 * N.to_nat p' + 2 + 1) with (1 + 2 * (N.to_nat p' + 1)) by lia.
      rewrite (str_lpow_add wZ 1 (2 * (N.to_nat p' + 1))), lpow_1.
      unfold wLM. rewrite app_str. reflexivity. }
    rewrite HL in H1. exact H1.
  - assert (Hrm : (wT ^^ (2 * N.to_nat p' + 3)) *> ([S0; S1] *> r) = wRM (N.to_nat p') *> r).
    { unfold wRM. replace (2 * (N.to_nat p' + 1) + 1) with (2 * N.to_nat p' + 3) by lia.
      rewrite app_str. reflexivity. }
    rewrite Hrm. exact (down_RM_one (N.to_nat p') l r).
Qed.

Lemma down_wh_list_spec (itemsOut : list (bool * N)) : forall (l_H r : side),
  cfgE ([S0; S1] *> l_H) (encConeD1 (whTargetXs itemsOut) r) -->*
  cfgE ([S0; S1] *> encWHBody itemsOut l_H) r.
Proof.
  induction itemsOut as [|[oddOut p'] rest IH]; intros l_H r; [apply evstep_refl |].
  cbn [whTargetXs encConeD1 encWHBody].
  exact (ev_trans _ _ _ (IH l_H _) (down_wh_item_spec oddOut p' (encWHBody rest l_H) r)).
Qed.

Fixpoint zipWH (os : list bool) (items : list (bool * N)) (ds : list N) : list (bool * N) :=
  match os, items, ds with
  | o' :: os', (_, p) :: items', d :: ds' => (o', (p - d)%N) :: zipWH os' items' ds'
  | _, _, _ => []
  end.

Fixpoint leWH (items : list (bool * N)) (ds : list N) : Prop :=
  match items, ds with
  | [], [] => True
  | (_, p) :: items', d :: ds' => N.to_nat d <= N.to_nat p /\ leWH items' ds'
  | _, _ => False
  end.

Lemma calcPass_step_arith (acc keffOff p : N) :
  1 <= N.to_nat keffOff -> N.to_nat keffOff <= 4 ->
  let oddOut := negb (N.odd (acc + keffOff)%N) in
  let targetOff : N := if oddOut then 4%N else 3%N in
  let d := N.div2 (acc + targetOff - keffOff)%N in
  N.to_nat d <= N.to_nat p ->
  1 + N.to_nat acc <= 2 * N.to_nat p + N.to_nat keffOff /\
  2 * N.to_nat p + N.to_nat keffOff - N.to_nat acc =
    2 * N.to_nat (p - d)%N + N.to_nat targetOff.
Proof.
  intros Hk1 Hk4. cbv zeta.
  destruct (N.odd (acc + keffOff)%N) eqn:Hodd; simpl negb.
  - apply N_odd_true_nat in Hodd. intros Hdp.
    pose proof (N_div2_bounds (acc + 3 - keffOff)%N) as Hb.
    nat_norm. lia.
  - apply N_odd_false_nat in Hodd. intros Hdp.
    pose proof (N_div2_bounds (acc + 4 - keffOff)%N) as Hb.
    nat_norm. lia.
Qed.

Lemma calcPassUC_spec (items : list (bool * N)) : forall (acc : N),
  let res := calcPassUC acc (List.map fst items) in
  length (fst (fst res)) = length items /\
  length (snd (fst res)) = length items /\
  (leWH items (snd (fst res)) ->
    odoOk 0 (N.to_nat acc) (whOdoUC items) = true /\
    odoAcc (N.to_nat acc) (whOdoUC items) = N.to_nat (snd res) /\
    subOdo (N.to_nat acc) (whOdoUC items) = whTargetXs (zipWH (fst (fst res)) items (snd (fst res)))).
Proof.
  induction items as [|[odd p] rest IH]; intros acc.
  - cbn [List.map calcPassUC fst snd length whOdoUC odoOk odoAcc subOdo zipWH whTargetXs].
    repeat split; auto.
  - cbn [List.map calcPassUC].
    set (keffOff := if odd then 3%N else 2%N).
    set (oddOut := negb (N.odd (acc + keffOff)%N)).
    set (targetOff := if oddOut then 4%N else 3%N).
    set (d := N.div2 (acc + targetOff - keffOff)%N).
    set (acc' := (2 * acc + 1)%N).
    pose proof (IH acc') as Hrec.
    destruct (calcPassUC acc' (List.map fst rest)) as [[osRest dsRest] accEnd] eqn:Heq.
    cbn [fst snd] in Hrec |- *.
    destruct Hrec as [Hlen1 [Hlen2 Hprop]].
    split; [simpl; lia | split; [simpl; lia |]].
    intros [Hdp HleRest].
    destruct (Hprop HleRest) as [HokRest [HaccEnd HsubRest]].
    assert (Hk1 : 1 <= N.to_nat keffOff) by (unfold keffOff; destruct odd; nat_norm; lia).
    assert (Hk4 : N.to_nat keffOff <= 4) by (unfold keffOff; destruct odd; nat_norm; lia).
    destruct (calcPass_step_arith acc keffOff p Hk1 Hk4 Hdp) as [Hkeff Hsub0].
    fold oddOut targetOff d in Hkeff, Hsub0.
    split; [| split].
    + cbn [whOdoUC odoOk odo_keff odo_carries].
      apply Bool.andb_true_iff; split.
      * apply Nat.leb_le. unfold keffOff in Hkeff; destruct odd; nlia.
      * replace (2 * N.to_nat acc + 1) with (N.to_nat acc') by (unfold acc'; nlia).
        exact HokRest.
    + cbn [whOdoUC odoAcc odo_carries].
      replace (2 * N.to_nat acc + 1) with (N.to_nat acc') by (unfold acc'; nlia).
      exact HaccEnd.
    + cbn [whOdoUC subOdo odo_keff odo_carries zipWH whTargetXs].
      f_equal.
      * unfold d, targetOff, oddOut, keffOff in *.
        destruct odd; destruct (N.odd _); cbn [negb] in *; nlia.
      * replace (2 * N.to_nat acc + 1) with (N.to_nat acc') by (unfold acc'; nlia).
        exact HsubRest.
Qed.

Lemma calcPassU01_spec (items : list (bool * N)) : forall (isU1 : bool) (acc : N),
  let res := calcPassU01 isU1 acc (List.map fst items) in
  length (fst (fst res)) = length items /\
  length (snd (fst res)) = length items /\
  (leWH items (snd (fst res)) ->
    odoOk 0 (N.to_nat acc) (whOdoU01 isU1 items) = true /\
    odoAcc (N.to_nat acc) (whOdoU01 isU1 items) = N.to_nat (snd res) /\
    subOdo (N.to_nat acc) (whOdoU01 isU1 items) = whTargetXs (zipWH (fst (fst res)) items (snd (fst res)))).
Proof.
  induction items as [|[odd p] rest IH]; intros isU1 acc.
  - cbn [List.map calcPassU01 fst snd length whOdoU01 odoOk odoAcc subOdo zipWH whTargetXs].
    repeat split; auto.
  - set (off := if isU1 then 1%N else 3%N).
    set (hd5 := if odd then 1%N else 0%N).
    set (keffOff := (off + hd5)%N).
    set (carries := if odd then 2%N else 0%N).
    set (oddOut := negb (N.odd (acc + keffOff)%N)).
    set (targetOff := if oddOut then 4%N else 3%N).
    set (d := N.div2 (acc + targetOff - keffOff)%N).
    set (acc' := (2 * acc + carries)%N).
    assert (Hres : calcPassU01 isU1 acc (List.map fst ((odd, p) :: rest)) =
                   let '(osRest, dsRest, accEnd) := calcPassU01 odd acc' (List.map fst rest) in
                   (oddOut :: osRest, d :: dsRest, accEnd)) by reflexivity.
    cbv zeta. rewrite Hres.
    pose proof (IH odd acc') as Hrec.
    destruct (calcPassU01 odd acc' (List.map fst rest)) as [[osRest dsRest] accEnd] eqn:Heq.
    cbn [fst snd] in Hrec |- *.
    destruct Hrec as [Hlen1 [Hlen2 Hprop]].
    assert (Hcar : odo_carries (if odd then OdoD5D4 (2 * p + off)%N else OdoD1 (2 * p + off)%N) = N.to_nat carries).
    { unfold carries; destruct odd; reflexivity. }
    assert (Hkeff_eq : odo_keff (if odd then OdoD5D4 (2 * p + off)%N else OdoD1 (2 * p + off)%N) =
                       2 * N.to_nat p + N.to_nat keffOff).
    { unfold keffOff, off, hd5; destruct isU1, odd; cbn [odo_keff]; nlia. }
    assert (Hacc'_eq : 2 * N.to_nat acc + N.to_nat carries = N.to_nat acc') by (unfold acc'; nlia).
    split; [simpl; lia | split; [simpl; lia |]].
    intros [Hdp HleRest].
    destruct (Hprop HleRest) as [HokRest [HaccEnd HsubRest]].
    assert (Hk1 : 1 <= N.to_nat keffOff) by (unfold keffOff, off, hd5; destruct isU1, odd; nlia).
    assert (Hk4 : N.to_nat keffOff <= 4) by (unfold keffOff, off, hd5; destruct isU1, odd; nlia).
    destruct (calcPass_step_arith acc keffOff p Hk1 Hk4 Hdp) as [Hkeff Hsub0].
    fold oddOut targetOff d in Hkeff, Hsub0.
    split; [| split].
    + cbn [whOdoU01 odoOk]. fold off. rewrite Hkeff_eq, Hcar, Hacc'_eq.
      apply Bool.andb_true_iff; split; [apply Nat.leb_le; lia | exact HokRest].
    + cbn [whOdoU01 odoAcc]. fold off. rewrite Hcar, Hacc'_eq. exact HaccEnd.
    + cbn [whOdoU01 subOdo zipWH whTargetXs]. fold off. rewrite Hkeff_eq, Hcar, Hacc'_eq.
      f_equal; [unfold d, targetOff, oddOut in *; destruct (N.odd _); cbn [negb] in *; nlia | exact HsubRest].
Qed.

Lemma zipWH_map_fst (os : list bool) : forall (items : list (bool * N)) (ds : list N),
  length os = length items -> length ds = length items ->
  List.map fst (zipWH os items ds) = os.
Proof.
  induction os as [|o' os IH]; intros [|[? ?] items] [|d ds] H1 H2; try discriminate; try reflexivity.
  cbn [zipWH List.map fst]. f_equal. exact (IH items ds ltac:(simpl in H1; lia) ltac:(simpl in H2; lia)).
Qed.

Lemma zipWH_eq_apply1 (items : list (bool * N)) : forall (ds : list N),
  length ds = length items ->
  zipWH (List.map fst items) items ds = applyWHDeltas 1%N items ds.
Proof.
  induction items as [|[odd p] items IH]; intros [|d ds] Hlen; try discriminate; try reflexivity.
  cbn [List.map fst zipWH applyWHDeltas].
  f_equal; [f_equal; rewrite N.mul_1_l; reflexivity | exact (IH ds ltac:(simpl in Hlen; lia))].
Qed.

Lemma zipWH_zipWH_eq_apply1 (os1 : list bool) : forall (items : list (bool * N)) (d1 d2 : list N),
  length os1 = length items -> length d1 = length items -> length d2 = length items ->
  zipWH (List.map fst items) (zipWH os1 items d1) d2 = applyWHDeltas 1%N items (zipAddN d1 d2).
Proof.
  induction os1 as [|o1 os1 IH]; intros [|[odd p] items] [|x1 d1] [|x2 d2] H1 H2 H3;
    try discriminate; try reflexivity.
  cbn [List.map fst zipWH zipAddN applyWHDeltas].
  f_equal.
  - f_equal. rewrite N.mul_1_l, N.sub_add_distr. reflexivity.
  - exact (IH items d1 d2 ltac:(simpl in H1; lia) ltac:(simpl in H2; lia) ltac:(simpl in H3; lia)).
Qed.

Lemma leWH_of_check1 (items : list (bool * N)) : forall (ds : list N),
  checkWHBounds 1%N items ds = true -> leWH items ds /\ length ds = length items.
Proof.
  induction items as [|[odd p] items IH]; intros [|d ds] H; cbn [checkWHBounds] in H;
    try discriminate H; [split; [exact I | reflexivity] |].
  apply Bool.andb_true_iff in H as [H1 H2].
  destruct (IH ds H2) as [Hle Hlen].
  split; [split; [| exact Hle] | simpl; lia].
  apply Bool.orb_true_iff in H1 as [Hd0 | Hble].
  - apply N_eqb_eq_true in Hd0; subst d. nlia.
  - apply N_leb_true_nat in Hble. nlia.
Qed.

Lemma leWH_split_zipAdd (os1 : list bool) : forall (items : list (bool * N)) (d1 d2 : list N),
  length os1 = length items -> length d1 = length items -> length d2 = length items ->
  leWH items (zipAddN d1 d2) ->
  leWH items d1 /\ leWH (zipWH os1 items d1) d2.
Proof.
  induction os1 as [|o1 os1 IH]; intros [|[odd p] items] [|x1 d1] [|x2 d2] H1 H2 H3 Hle;
    try discriminate; [split; exact I |].
  cbn [zipAddN leWH] in Hle. destruct Hle as [Hx Hrest].
  destruct (IH items d1 d2 ltac:(simpl in H1; lia) ltac:(simpl in H2; lia) ltac:(simpl in H3; lia) Hrest)
    as [Hr1 Hr2].
  cbn [leWH zipWH]. nat_norm.
  repeat split; [lia | exact Hr1 | lia | exact Hr2].
Qed.

Lemma checkWHBounds_step (n : N) (Hn : 1 <= N.to_nat n) (items : list (bool * N)) :
  forall (ds : list N),
    checkWHBounds (n + 1)%N items ds = true ->
    checkWHBounds 1%N items ds = true /\
    checkWHBounds n (applyWHDeltas 1%N items ds) ds = true /\
    applyWHDeltas n (applyWHDeltas 1%N items ds) ds = applyWHDeltas (n + 1)%N items ds /\
    List.map fst (applyWHDeltas 1%N items ds) = List.map fst items.
Proof.
  induction items as [|[odd p] items IH]; intros [|d ds] H; cbn [checkWHBounds] in H;
    try discriminate H; [repeat split |].
  apply Bool.andb_true_iff in H as [H1 H2].
  destruct (IH ds H2) as [Hc1 [Hcn [Happ Hmap]]].
  cbn [applyWHDeltas checkWHBounds List.map fst].
  assert (Hsub : (p - 1 * d - n * d = p - (n + 1) * d)%N) by lia.
  repeat split.
  - apply Bool.andb_true_iff; split; [| exact Hc1].
    apply Bool.orb_true_iff in H1 as [Hd0 | Hble]; apply Bool.orb_true_iff; [left; exact Hd0 | right].
    apply N.leb_le in Hble. apply N.leb_le. nia.
  - apply Bool.andb_true_iff; split; [| exact Hcn].
    apply Bool.orb_true_iff in H1 as [Hd0 | Hble]; apply Bool.orb_true_iff; [left; exact Hd0 | right].
    apply N.leb_le in Hble. apply N.leb_le. nia.
  - rewrite Hsub, Happ. reflexivity.
  - rewrite Hmap. reflexivity.
Qed.

Lemma lastOddFalse_of_map_fst (xs : list (bool * N)) : forall (ys : list (bool * N)),
  List.map fst xs = List.map fst ys -> lastOddFalse xs = lastOddFalse ys.
Proof.
  induction xs as [|[ox px] xs IH]; intros [|[oy py] ys] H; try discriminate H; [reflexivity |].
  injection H as Hhd Htl. subst oy.
  destruct xs as [|x2 xs2], ys as [|y2 ys2]; try discriminate Htl; [reflexivity |].
  exact (IH (y2 :: ys2) Htl).
Qed.

(* ========================================================================= *)
(* Section 11: Exact Schedule-Indexed Upper-Stack Bridge (SchedGood)         *)
(* ========================================================================= *)

Inductive SchedOp : Type :=
  | S_uc (k : N)
  | S_u0 (k : N)
  | S_repU0UC (n k : N).

Definition StepUCRel (P : side -> Prop) (l_H : side) : Prop :=
  forall r, halts tm766 (cfgC l_H ([S0; S1; S1; S1; S1] *> r)) \/
    exists l_H', cfgC l_H ([S0; S1; S1; S1; S1] *> r) -->* cfgE ([S0; S1] *> l_H') r /\ P l_H'.

Definition StepU0Rel (P : side -> Prop) (l_H : side) : Prop :=
  forall r, halts tm766 (cfgC ([S0; S0; S1; S1] *> l_H) ([S0; S1; S1; S1; S1] *> r)) \/
    exists l_H', cfgC ([S0; S0; S1; S1] *> l_H) ([S0; S1; S1; S1; S1] *> r) -->* cfgE ([S0; S1] *> l_H') r /\ P l_H'.

Fixpoint StepUCIter (k : nat) (P : side -> Prop) (l_H : side) : Prop :=
  match k with
  | O => P l_H
  | S k' => StepUCRel (StepUCIter k' P) l_H
  end.

Fixpoint StepU0UCIter (n k : nat) (P : side -> Prop) (l_H : side) : Prop :=
  match n with
  | O => P l_H
  | S n' => StepU0Rel (StepUCIter k (StepU0UCIter n' k P)) l_H
  end.

Fixpoint SchedGood (ops : list SchedOp) (l_H : side) : Prop :=
  match ops with
  | [] => True
  | S_uc k :: rest => StepUCIter (N.to_nat k) (SchedGood rest) l_H
  | S_u0 k :: rest => StepU0Rel (StepUCIter (N.to_nat k) (SchedGood rest)) l_H
  | S_repU0UC n k :: rest => StepU0UCIter (N.to_nat n) (N.to_nat k) (SchedGood rest) l_H
  end.

Lemma stepUCRel_mono (P Q : side -> Prop) (HPQ : forall l, P l -> Q l) (l_H : side) :
  StepUCRel P l_H -> StepUCRel Q l_H.
Proof.
  intros H r. destruct (H r) as [Hh | [l' [Hr Hp]]]; [left; exact Hh | right; exists l'; split; [exact Hr | exact (HPQ l' Hp)]].
Qed.

Lemma stepU0Rel_mono (P Q : side -> Prop) (HPQ : forall l, P l -> Q l) (l_H : side) :
  StepU0Rel P l_H -> StepU0Rel Q l_H.
Proof.
  intros H r. destruct (H r) as [Hh | [l' [Hr Hp]]]; [left; exact Hh | right; exists l'; split; [exact Hr | exact (HPQ l' Hp)]].
Qed.

Lemma stepUCIter_mono (k : nat) : forall (P Q : side -> Prop),
  (forall l, P l -> Q l) -> forall l_H, StepUCIter k P l_H -> StepUCIter k Q l_H.
Proof.
  induction k as [|k IH]; intros P Q HPQ l_H H; [exact (HPQ l_H H) |].
  exact (stepUCRel_mono _ _ (fun l => IH P Q HPQ l) l_H H).
Qed.

Lemma stepUCIter_add (a : nat) : forall (b : nat) (P : side -> Prop) (l_H : side),
  StepUCIter (a + b) P l_H -> StepUCIter a (StepUCIter b P) l_H.
Proof.
  induction a as [|a IH]; intros b P l_H H; [exact H |].
  cbn [Nat.add StepUCIter] in H |- *.
  exact (stepUCRel_mono _ _ (fun l => IH b P l) l_H H).
Qed.

Lemma tower_sched_spec_aux (n : nat) :
  forall (revDs : list nat) (r : side) (P : side -> Prop) (l_H : side),
    length revDs = n ->
    towerOk 1 revDs = true ->
    StepUCIter (pow2 n) P l_H ->
    halts tm766 (cfgC l_H (encConeD4 revDs r)) \/
    exists l_H',
      cfgC l_H (encConeD4 revDs r) -->* cfgE ([S0; S1] *> l_H') (encConeD1 (subTower 1 revDs) r) /\
      P l_H'.
Proof.
  induction n as [|n IH]; intros [|kn rest] r P l_H Hlen Hok Hg; try discriminate Hlen.
  - cbn [encConeD4 encConeD1 subTower pow2 StepUCIter] in Hg |- *. exact (Hg r).
  - injection Hlen as Hlen'.
    cbn [towerOk] in Hok. apply Bool.andb_true_iff in Hok as [Hkn1 Hok2].
    apply Nat.leb_le in Hkn1. replace (2 * 1) with 2 in Hok2 by lia.
    cbn [encConeD4].
    assert (Hok1 : towerOk 1 rest = true) by exact (towerOk_mono rest 1 2 ltac:(lia) Hok2).
    replace (pow2 (S n)) with (pow2 n + pow2 n) in Hg by (cbn [pow2]; lia).
    apply stepUCIter_add in Hg.
    destruct (IH rest ((wT ^^ kn) *> ([S0; S1; S1; S1; S1] *> r)) _ l_H Hlen' Hok1 Hg)
      as [Hh1 | [l_H1 [Hr1 Hg1]]]; [left; exact Hh1 |].
    pose proof (encConeD1_eq_encMidD1 rest 1 [] ((wT ^^ kn) *> ([S0; S1; S1; S1; S1] *> r)) ltac:(lia) Hok2) as Hmid.
    cbn [encMidD1] in Hmid. rewrite Hmid in Hr1.
    set (mr := kn - 1).
    assert (Hkn_eq : kn = mr + 1) by lia.
    rewrite Hkn_eq in Hr1 |- *.
    assert (Hcarry : cfgE ([S0; S1] *> l_H1)
                       (encMidD1 (revSubMinus2 1 rest []) ((wT ^^ (mr + 1)) *> ([S0; S1; S1; S1; S1] *> r))) -->*
                     cfgC l_H1
                       ([S0; S1; S1; S1; S1] *> encMidD4Out (revSubMinus2 1 rest []) ((wT ^^ (mr + 1)) *> ([S0; S1] *> r)))).
    { exact (ev_trans _ _ _
        (carryMid_gen _ _ (fun l => carry_sub3 mr l r) (revSubMinus2 1 rest []) ([S0; S1] *> l_H1))
        (carry_d_01_to_c l_H1 _)). }
    pose proof (encMidD4Out_eq_encConeD4 rest 1 [] ((wT ^^ (mr + 1)) *> ([S0; S1] *> r)) ltac:(lia) Hok2) as Hd4.
    cbn [encMidD4Out] in Hd4. rewrite <- Hd4 in Hcarry.
    assert (Hok_sh : towerOk 1 (shiftTower 1 rest) = true) by exact (towerOk_shift rest 1 Hok2).
    assert (Hlen_sh : length (shiftTower 1 rest) = n) by (rewrite shiftTower_len; exact Hlen').
    destruct (IH (shiftTower 1 rest) ((wT ^^ (mr + 1)) *> ([S0; S1] *> r)) P l_H1 Hlen_sh Hok_sh Hg1)
      as [Hh2 | [l_H2 [Hr2 Hg2]]].
    + left. exact (evstep_halts _ _ (ev_trans _ _ _ Hr1 Hcarry) Hh2).
    + right. exists l_H2. split; [| exact Hg2].
      assert (Hout : encConeD1 (subTower 1 (shiftTower 1 rest)) ((wT ^^ (mr + 1)) *> ([S0; S1] *> r)) =
                     encConeD1 (subTower 1 ((mr + 1) :: rest)) r).
      { cbn [subTower encConeD1]. rewrite (subTower_shift rest 1).
        replace (mr + 1 - (1 - 1)) with (mr + 1) by lia. reflexivity. }
      rewrite Hout in Hr2.
      exact (ev_trans _ _ _ (ev_trans _ _ _ Hr1 Hcarry) Hr2).
Qed.

Lemma carry_sched_gen (xs : list nat) (rIn rOut : side)
    (Hok : towerOk 1 (decOne xs) = true)
    (Hbase : forall l, cfgE l rIn -->* cfgD l ([S1; S1; S1] *> rOut))
    (P : side -> Prop) (l_H : side)
    (Hg : StepUCIter (pow2 (length xs)) P l_H) :
  halts tm766 (cfgE ([S0; S1] *> l_H) (encConeD1 xs rIn)) \/
  exists l_H',
    cfgE ([S0; S1] *> l_H) (encConeD1 xs rIn) -->*
      cfgE ([S0; S1] *> l_H') (encConeD1 (shiftTower 1 xs) rOut) /\
    P l_H'.
Proof.
  pose proof (encConeD1_eq_encMidD1_decOne xs 1 [] rIn ltac:(lia) Hok) as Hin.
  cbn [encMidD1] in Hin. rewrite Hin.
  assert (H1 : cfgE ([S0; S1] *> l_H) (encMidD1 (revDecTwo xs []) rIn) -->*
               cfgC l_H ([S0; S1; S1; S1; S1] *> encMidD4Out (revDecTwo xs []) rOut)).
  { exact (ev_trans _ _ _ (carryMid_gen rIn rOut Hbase (revDecTwo xs []) ([S0; S1] *> l_H)) (carry_d_01_to_c l_H _)). }
  pose proof (encConeD4_decOne_eq_encMidD4Out xs 1 [] rOut ltac:(lia) Hok) as Hmid.
  cbn [encMidD4Out] in Hmid. rewrite <- Hmid in H1.
  assert (Hg' : StepUCIter (pow2 (length (decOne xs))) P l_H) by (rewrite decOne_len; exact Hg).
  destruct (tower_sched_spec_aux (length (decOne xs)) (decOne xs) rOut P l_H eq_refl Hok Hg')
    as [Hh | [l_H' [Hr2 Hp']]].
  - left. exact (evstep_halts _ _ H1 Hh).
  - right. exists l_H'. rewrite (subTower_decOne xs 1 ltac:(lia)) in Hr2.
    split; [exact (ev_trans _ _ _ H1 Hr2) | exact Hp'].
Qed.

Lemma odo_sched_spec (isU0 : bool) (revItems : list OdoItem) :
  forall (r : side) (P : side -> Prop) (l_H : side),
    odoOk 0 0 revItems = true ->
    (if isU0 then StepU0Rel (StepUCIter (odoAcc 0 revItems) P) l_H
     else StepUCRel (StepUCIter (odoAcc 0 revItems) P) l_H) ->
    let c_in := cfgC (if isU0 then [S0; S0; S1; S1] *> l_H else l_H) (encConeOdoIn revItems r) in
    halts tm766 c_in \/
    exists l_H', c_in -->* cfgE ([S0; S1] *> l_H') (encConeD1 (subOdo 0 revItems) r) /\ P l_H'.
Proof.
  induction revItems as [|it rest IH]; intros r P l_H Hok Hg.
  - cbn [encConeOdoIn odoAcc subOdo encConeD1 StepUCIter] in Hg |- *.
    destruct isU0; exact (Hg r).
  - cbn [odoOk] in Hok. apply Bool.andb_true_iff in Hok as [Hkeff Hrest].
    apply Nat.leb_le in Hkeff. simpl (2 * 0) in Hrest; simpl (0 + odo_carries it) in Hrest.
    replace (odo_carries it) with (0 + odo_carries it) in Hrest by lia.
    rewrite odoOk_shift in Hrest. simpl (0 + odo_carries it) in Hrest.
    assert (Hrest0 : odoOk 0 0 rest = true) by exact (odoOk_mono rest 0 (odo_carries it) 0 ltac:(lia) Hrest).
    cbn [encConeOdoIn odoAcc subOdo encConeD1] in Hg |- *.
    replace (odo_keff it - 0) with (odo_keff it) by lia.
    simpl (2 * 0) in Hg |- *.
    destruct it as [k | k | k | k]; cbn [odo_encIn odo_carries odo_keff] in Hkeff, Hrest, Hg |- *; simpl (0 + _) in *.
    + exact (IH ((wT ^^ N.to_nat k) *> ([S0; S1] *> r)) P l_H Hrest0 Hg).
    + assert (Hacc1 : odoAcc 1 rest = odoAcc 0 rest + pow2 (length rest)).
      { pose proof (odoAcc_add rest 0 1) as Ha. simpl (0 + 1) in Ha. lia. }
      rewrite Hacc1 in Hg.
      assert (Hg_sp : if isU0 then StepU0Rel (StepUCIter (odoAcc 0 rest) (StepUCIter (pow2 (length rest)) P)) l_H
                      else StepUCRel (StepUCIter (odoAcc 0 rest) (StepUCIter (pow2 (length rest)) P)) l_H).
      { destruct isU0; [exact (stepU0Rel_mono _ _ (fun l => stepUCIter_add _ _ _ l) _ Hg)
                       | exact (stepUCRel_mono _ _ (fun l => stepUCIter_add _ _ _ l) _ Hg)]. }
      destruct (IH ((wT ^^ N.to_nat k) *> ([S0; S1; S1; S1; S1] *> r)) _ l_H Hrest0 Hg_sp)
        as [Hh1 | [l_H1 [Hr1 Hg1]]]; [left; exact Hh1 |].
      set (mr := N.to_nat k - 1).
      assert (Hk_eq : N.to_nat k = mr + 1) by lia.
      rewrite Hk_eq in Hr1 |- *.
      pose proof (towerOk_decOne_subOdo rest 1 0 Hrest) as Ht.
      assert (Hg1' : StepUCIter (pow2 (length (subOdo 0 rest))) P l_H1) by (rewrite subOdo_len; exact Hg1).
      destruct (carry_sched_gen (subOdo 0 rest)
        ((wT ^^ (mr + 1)) *> ([S0; S1; S1; S1; S1] *> r))
        ((wT ^^ (mr + 1)) *> ([S0; S1] *> r))
        Ht (fun l => carry_sub3 mr l r) P l_H1 Hg1') as [Hh2 | [l_H2 [Hr2 Hp2]]].
      * left. exact (evstep_halts _ _ Hr1 Hh2).
      * right. exists l_H2. rewrite (shiftTower_subOdo rest 1 0) in Hr2. simpl (0 + 1) in Hr2.
        split; [exact (ev_trans _ _ _ Hr1 Hr2) | exact Hp2].
    + assert (Hacc1 : odoAcc 1 rest = odoAcc 0 rest + pow2 (length rest)).
      { pose proof (odoAcc_add rest 0 1) as Ha. simpl (0 + 1) in Ha. lia. }
      rewrite Hacc1 in Hg.
      assert (Hg_sp : if isU0 then StepU0Rel (StepUCIter (odoAcc 0 rest) (StepUCIter (pow2 (length rest)) P)) l_H
                      else StepUCRel (StepUCIter (odoAcc 0 rest) (StepUCIter (pow2 (length rest)) P)) l_H).
      { destruct isU0; [exact (stepU0Rel_mono _ _ (fun l => stepUCIter_add _ _ _ l) _ Hg)
                       | exact (stepUCRel_mono _ _ (fun l => stepUCIter_add _ _ _ l) _ Hg)]. }
      destruct (IH ([S0; S1; S1; S1; S1; S1] *> ((wT ^^ N.to_nat k) *> ([S0; S1] *> r))) _ l_H Hrest0 Hg_sp)
        as [Hh1 | [l_H1 [Hr1 Hg1]]]; [left; exact Hh1 |].
      pose proof (towerOk_decOne_subOdo rest 1 0 Hrest) as Ht.
      assert (Hg1' : StepUCIter (pow2 (length (subOdo 0 rest))) P l_H1) by (rewrite subOdo_len; exact Hg1).
      destruct (carry_sched_gen (subOdo 0 rest)
        ([S0; S1; S1; S1; S1; S1] *> ((wT ^^ N.to_nat k) *> ([S0; S1] *> r)))
        (wT *> ((wT ^^ N.to_nat k) *> ([S0; S1] *> r)))
        Ht (fun l => carry_sub3_p140 l ((wT ^^ N.to_nat k) *> ([S0; S1] *> r))) P l_H1 Hg1')
        as [Hh2 | [l_H2 [Hr2 Hp2]]].
      * left. exact (evstep_halts _ _ Hr1 Hh2).
      * right. exists l_H2. rewrite (shiftTower_subOdo rest 1 0), wt_cons_pow in Hr2. simpl (0 + 1) in Hr2.
        split; [exact (ev_trans _ _ _ Hr1 Hr2) | exact Hp2].
    + assert (Hacc2 : odoAcc 2 rest = odoAcc 0 rest + (pow2 (length rest) + pow2 (length rest))).
      { pose proof (odoAcc_add rest 0 2) as Ha. simpl (0 + 2) in Ha. lia. }
      rewrite Hacc2 in Hg.
      assert (Hg_sp : if isU0 then StepU0Rel (StepUCIter (odoAcc 0 rest)
                          (StepUCIter (pow2 (length rest)) (StepUCIter (pow2 (length rest)) P))) l_H
                      else StepUCRel (StepUCIter (odoAcc 0 rest)
                          (StepUCIter (pow2 (length rest)) (StepUCIter (pow2 (length rest)) P))) l_H).
      { destruct isU0;
          [exact (stepU0Rel_mono _ _ (fun _ h => stepUCIter_mono _ _ _ (fun l => stepUCIter_add _ _ _ l) _ (stepUCIter_add _ _ _ _ h)) _ Hg)
          | exact (stepUCRel_mono _ _ (fun _ h => stepUCIter_mono _ _ _ (fun l => stepUCIter_add _ _ _ l) _ (stepUCIter_add _ _ _ _ h)) _ Hg)]. }
      destruct (IH ([S0; S1; S1; S1; S1; S1] *> ((wT ^^ N.to_nat k) *> ([S0; S1; S1; S1; S1] *> r))) _ l_H Hrest0 Hg_sp)
        as [Hh1 | [l_H1 [Hr1 Hg1]]]; [left; exact Hh1 |].
      assert (Hrest1 : odoOk 1 0 rest = true) by exact (odoOk_mono rest 1 2 0 ltac:(lia) Hrest).
      pose proof (towerOk_decOne_subOdo rest 1 0 Hrest1) as Ht1.
      assert (Hg1' : StepUCIter (pow2 (length (subOdo 0 rest))) (StepUCIter (pow2 (length rest)) P) l_H1)
        by (rewrite subOdo_len; exact Hg1).
      destruct (carry_sched_gen (subOdo 0 rest)
        ([S0; S1; S1; S1; S1; S1] *> ((wT ^^ N.to_nat k) *> ([S0; S1; S1; S1; S1] *> r)))
        (wT *> ((wT ^^ N.to_nat k) *> ([S0; S1; S1; S1; S1] *> r)))
        Ht1 (fun l => carry_sub3_p140 l ((wT ^^ N.to_nat k) *> ([S0; S1; S1; S1; S1] *> r))) _ l_H1 Hg1')
        as [Hh2 | [l_H2 [Hr2 Hg2]]].
      * left. exact (evstep_halts _ _ Hr1 Hh2).
      * rewrite (shiftTower_subOdo rest 1 0), wt_cons_pow in Hr2. simpl (0 + 1) in Hr2.
        assert (Hrest1' : odoOk 1 1 rest = true).
        { pose proof (odoOk_shift rest 1 0 1) as Hs. simpl (0 + 1) in Hs. simpl (1 + 1) in Hs.
          rewrite Hs; exact Hrest. }
        pose proof (towerOk_decOne_subOdo rest 1 1 Hrest1') as Ht2.
        assert (Hg2' : StepUCIter (pow2 (length (subOdo 1 rest))) P l_H2) by (rewrite subOdo_len; exact Hg2).
        destruct (carry_sched_gen (subOdo 1 rest)
          ((wT ^^ (N.to_nat k + 1)) *> ([S0; S1; S1; S1; S1] *> r))
          ((wT ^^ (N.to_nat k + 1)) *> ([S0; S1] *> r))
          Ht2 (fun l => carry_sub3 (N.to_nat k) l r) P l_H2 Hg2') as [Hh3 | [l_H3 [Hr3 Hp3]]].
        -- left. exact (evstep_halts _ _ (ev_trans _ _ _ Hr1 Hr2) Hh3).
        -- right. exists l_H3. rewrite (shiftTower_subOdo rest 1 1) in Hr3. simpl (1 + 1) in Hr3.
           split; [exact (ev_trans _ _ _ (ev_trans _ _ _ Hr1 Hr2) Hr3) | exact Hp3].
Qed.

Lemma odo_sched_d5_spec (isU0 : bool) (revItems : list OdoItem) (r : side)
    (Hok : odoOk 1 0 revItems = true)
    (P : side -> Prop) (l_H : side)
    (Hg : if isU0 then StepU0Rel (StepUCIter (odoAcc 1 revItems) P) l_H
          else StepUCRel (StepUCIter (odoAcc 1 revItems) P) l_H) :
  let c_in := cfgC (if isU0 then [S0; S0; S1; S1] *> l_H else l_H)
                   (encConeOdoIn revItems ([S0; S1; S1; S1; S1; S1] *> r)) in
  halts tm766 c_in \/
  exists l_H', c_in -->* cfgE ([S0; S1] *> l_H') (encConeD1 (subOdo 1 revItems) (wT *> r)) /\ P l_H'.
Proof.
  assert (Hacc1 : odoAcc 1 revItems = odoAcc 0 revItems + pow2 (length revItems)).
  { pose proof (odoAcc_add revItems 0 1) as Ha. simpl (0 + 1) in Ha. lia. }
  rewrite Hacc1 in Hg.
  assert (Hg_sp : if isU0 then StepU0Rel (StepUCIter (odoAcc 0 revItems) (StepUCIter (pow2 (length revItems)) P)) l_H
                  else StepUCRel (StepUCIter (odoAcc 0 revItems) (StepUCIter (pow2 (length revItems)) P)) l_H).
  { destruct isU0; [exact (stepU0Rel_mono _ _ (fun l => stepUCIter_add _ _ _ l) _ Hg)
                   | exact (stepUCRel_mono _ _ (fun l => stepUCIter_add _ _ _ l) _ Hg)]. }
  destruct (odo_sched_spec isU0 revItems ([S0; S1; S1; S1; S1; S1] *> r) _ l_H
    (odoOk_mono revItems 0 1 0 ltac:(lia) Hok) Hg_sp) as [Hh1 | [l_H1 [Hr1 Hg1]]]; [left; exact Hh1 |].
  pose proof (towerOk_decOne_subOdo revItems 1 0 Hok) as Ht.
  assert (Hg1' : StepUCIter (pow2 (length (subOdo 0 revItems))) P l_H1) by (rewrite subOdo_len; exact Hg1).
  destruct (carry_sched_gen (subOdo 0 revItems) ([S0; S1; S1; S1; S1; S1] *> r) (wT *> r)
    Ht (fun l => carry_sub3_p140 l r) P l_H1 Hg1') as [Hh2 | [l_H2 [Hr2 Hp2]]].
  - left. exact (evstep_halts _ _ Hr1 Hh2).
  - right. exists l_H2. rewrite (shiftTower_subOdo revItems 1 0) in Hr2. simpl (0 + 1) in Hr2.
    split; [exact (ev_trans _ _ _ Hr1 Hr2) | exact Hp2].
Qed.

Definition SchedState : Type := State * list SchedOp.

Definition SchedReaches (cs1 cs2 : SchedState) : Prop :=
  forall l_H, SchedGood (snd cs1) l_H ->
    halts tm766 (encodeCone (fst cs1) l_H) \/
    exists l_H', encodeCone (fst cs1) l_H -->* encodeCone (fst cs2) l_H' /\ SchedGood (snd cs2) l_H'.

Definition SchedHalts (cs : SchedState) : Prop :=
  forall l_H, SchedGood (snd cs) l_H -> halts tm766 (encodeCone (fst cs) l_H).

Lemma schedHalts_of_reaches (cs1 cs2 : SchedState) :
  SchedReaches cs1 cs2 -> SchedHalts cs2 -> SchedHalts cs1.
Proof.
  intros Hr Hh l_H Hg.
  destruct (Hr l_H Hg) as [H1 | [l_H' [Hreach Hg']]]; [exact H1 |].
  exact (evstep_halts _ _ Hreach (Hh l_H' Hg')).
Qed.

Lemma SchedReaches_refl (cs : SchedState) : SchedReaches cs cs.
Proof. intros l_H Hg. right. exists l_H. split; [apply evstep_refl | exact Hg]. Qed.

Lemma SchedReaches_trans (cs1 cs2 cs3 : SchedState) :
  SchedReaches cs1 cs2 -> SchedReaches cs2 cs3 -> SchedReaches cs1 cs3.
Proof.
  intros H12 H23 l_H Hg1.
  destruct (H12 l_H Hg1) as [Hh | [l2 [Hr12 Hg2]]]; [left; exact Hh |].
  destruct (H23 l2 Hg2) as [Hh2 | [l3 [Hr23 Hg3]]].
  - left. exact (evstep_halts _ _ Hr12 Hh2).
  - right. exists l3. split; [exact (ev_trans _ _ _ Hr12 Hr23) | exact Hg3].
Qed.

Local Open Scope N_scope.

Definition consumeOdoSched (isU0 : bool) (accFinal : N) (sched : list SchedOp) : option (list SchedOp) :=
  match isU0, sched with
  | false, S_uc k :: rest => if N.eqb k (accFinal + 1) then Some rest else None
  | true, S_u0 k :: rest => if N.eqb k accFinal then Some rest else None
  | _, _ => None
  end.

Definition trySchedOdo (ls : list LTok) (rs : list RTok) (sched : list SchedOp) : option SchedState :=
  match isConeOdoL ls with
  | None => None
  | Some isU0 =>
    match rs with
    | RPair z0 o0 c0 :: rt =>
      if N.eqb z0 1 &&! N.leb 3 o0 then
        let rAfter0 := pushOnesR (o0 - 3) (decPairR 1 o0 c0 rt) in
        match scanOdoAux 256%nat (N.shiftl 1 300) [] rAfter0 with
        | (revItems, false, rTail) =>
          let '(accFinal, rSub) := buildOdoOutR 0 revItems rTail in
          match consumeOdoSched isU0 accFinal sched with
          | Some sched' => Some ((mE, [LPair 1 0 0], rSub), sched')
          | None => None
          end
        | (revItems, true, rTail) =>
          let '(accFinal, rSub) := buildOdoOutR 1 revItems (push011RepR 1 rTail) in
          match consumeOdoSched isU0 accFinal sched with
          | Some sched' => Some ((mE, [LPair 1 0 0], rSub), sched')
          | None => None
          end
        end
      else None
    | _ => None
    end
  end.

Local Open Scope nat_scope.

Lemma consumeOdoSched_spec (isU0 : bool) (accFinal : N) (sched sched' : list SchedOp) (l_H : side) :
  consumeOdoSched isU0 accFinal sched = Some sched' ->
  SchedGood sched l_H ->
  if isU0 then StepU0Rel (StepUCIter (N.to_nat accFinal) (SchedGood sched')) l_H
  else StepUCRel (StepUCIter (N.to_nat accFinal) (SchedGood sched')) l_H.
Proof.
  destruct isU0, sched as [|[k | k | n k] rest]; intros H Hg; try discriminate H; cbn [consumeOdoSched] in H.
  - destruct (N.eqb k accFinal) eqn:Hk; [| discriminate H].
    apply N_eqb_eq_true in Hk; subst k. injection H as <-. exact Hg.
  - destruct (N.eqb k (accFinal + 1)%N) eqn:Hk; [| discriminate H].
    apply N_eqb_eq_true in Hk; subst k. injection H as <-.
    cbn [SchedGood] in Hg. replace (N.to_nat (accFinal + 1)%N) with (S (N.to_nat accFinal)) in Hg by nlia.
    exact Hg.
Qed.

Lemma trySchedOdo_sound (ls : list LTok) (rs : list RTok) (sched : list SchedOp) (cs' : SchedState) :
  trySchedOdo ls rs sched = Some cs' -> SchedReaches ((mC, ls, rs), sched) cs'.
Proof.
  unfold trySchedOdo.
  destruct (isConeOdoL ls) as [isU0 |] eqn:HL; [| discriminate].
  destruct rs as [|[z0 o0 c0 | ? ?] rt]; try discriminate.
  destruct (N.eqb z0 1 &&! N.leb 3 o0) eqn:Hcond; [| discriminate].
  apply Bool.andb_true_iff in Hcond as [Hz0 Ho0].
  apply N_eqb_eq_true in Hz0; subst z0.
  set (rAfter0 := pushOnesR (o0 - 3) (decPairR 1 o0 c0 rt)).
  assert (HR_top : encR (RPair 1 o0 c0 :: rt) = [S0; S1; S1; S1; S1] *> encR rAfter0)
    by exact (encR_pair1_ge3 o0 c0 rt Ho0).
  pose proof (scanOdoAux_spec 256%nat (N.shiftl 1 300) 0 [] rAfter0 eq_refl) as Hso.
  destruct (scanOdoAux 256%nat (N.shiftl 1 300) [] rAfter0) as [[revItems hasD5] rTail].
  cbn [fst snd] in Hso. destruct Hso as [Hok Henc_in].
  rewrite !encOdoIn_zero_eq in Henc_in. cbn [encConeOdoIn] in Henc_in.
  assert (HL_out : forall l', encLWith [LPair 1 0 0] l' = [S0; S1] *> l').
  { intros l'. cbn [encLWith]. nat_norm. rewrite pWord_1_0, lpow_1. reflexivity. }
  destruct hasD5.
  - pose proof (buildOdoOutR_cone_spec revItems 1%N (push011RepR 1 rTail)) as Hb.
    destruct (buildOdoOutR 1%N revItems (push011RepR 1 rTail)) as [accFinal rSub].
    cbn [fst snd] in Hb. destruct Hb as [Hacc Hsub].
    rewrite encR_push011RepR in Hsub. nat_norm. rewrite lpow_1 in Hsub.
    destruct (consumeOdoSched isU0 accFinal sched) as [sched' |] eqn:Hcs; [| discriminate].
    intros Hsome; injection Hsome as <-.
    intros l_H Hg. cbn [fst snd encodeCone].
    rewrite (isConeOdoL_enc ls isU0 l_H HL), HR_top, Henc_in.
    pose proof (consumeOdoSched_spec isU0 accFinal sched sched' l_H Hcs Hg) as Hg0.
    rewrite Hacc in Hg0.
    destruct (odo_sched_d5_spec isU0 revItems (encR rTail) Hok (SchedGood sched') l_H Hg0)
      as [Hh | [l_H' [Hr Hg']]]; [left; exact Hh |].
    right. exists l_H'. rewrite (HL_out l_H'), Hsub. split; [exact Hr | exact Hg'].
  - pose proof (buildOdoOutR_cone_spec revItems 0%N rTail) as Hb.
    destruct (buildOdoOutR 0%N revItems rTail) as [accFinal rSub].
    cbn [fst snd] in Hb. destruct Hb as [Hacc Hsub].
    nat_norm.
    destruct (consumeOdoSched isU0 accFinal sched) as [sched' |] eqn:Hcs; [| discriminate].
    intros Hsome; injection Hsome as <-.
    intros l_H Hg. cbn [fst snd encodeCone].
    rewrite (isConeOdoL_enc ls isU0 l_H HL), HR_top, Henc_in.
    pose proof (consumeOdoSched_spec isU0 accFinal sched sched' l_H Hcs Hg) as Hg0.
    rewrite Hacc in Hg0.
    destruct (odo_sched_spec isU0 revItems (encR rTail) (SchedGood sched') l_H Hok Hg0)
      as [Hh | [l_H' [Hr Hg']]]; [left; exact Hh |].
    right. exists l_H'. rewrite (HL_out l_H'), Hsub. split; [exact Hr | exact Hg'].
Qed.

Definition stepSchedCone (cs : SchedState) : option SchedState :=
  let '(s, sched) := cs in
  let '(m, ls, rs) := s in
  match m with
  | mHalt => None
  | mC =>
    match trySchedOdo ls rs sched with
    | Some cs' => Some cs'
    | None =>
      match tryUpU01 ls rs with
      | Some s' => Some (s', sched)
      | None =>
        match tryUpC ls rs with
        | Some s' => Some (s', sched)
        | None =>
          match stepBaseCone (mC, ls, rs) with
          | Some s' => Some (s', sched)
          | None => None
          end
        end
      end
    end
  | mE =>
    match tryDownD1 ls rs with
    | Some s' => Some (s', sched)
    | None =>
      match stepBaseCone (mE, ls, rs) with
      | Some s' => Some (s', sched)
      | None => None
      end
    end
  | mB =>
    match tryPair12MB ls rs with
    | Some s' => Some (s', sched)
    | None =>
      match stepBaseCone (mB, ls, rs) with
      | Some s' => Some (s', sched)
      | None => None
      end
    end
  end.

Lemma stepSchedCone_sound (cs cs' : SchedState) :
  stepSchedCone cs = Some cs' -> SchedReaches cs cs'.
Proof.
  destruct cs as [[[m ls] rs] sched].
  destruct m; cbn [stepSchedCone]; intro H; try discriminate H.
  - destruct (trySchedOdo ls rs sched) as [cs_odo |] eqn:Hodo.
    + injection H as <-. exact (trySchedOdo_sound ls rs sched cs_odo Hodo).
    + destruct (tryUpU01 ls rs) as [s_u01 |] eqn:Hu01.
      * injection H as <-. intros l_H Hg. right. exists l_H.
        split; [exact (tryUpU01_cone_sound ls rs s_u01 l_H Hu01) | exact Hg].
      * destruct (tryUpC ls rs) as [s_uc |] eqn:Huc.
        -- injection H as <-. intros l_H Hg. right. exists l_H.
           split; [exact (tryUpC_cone_sound ls rs s_uc l_H Huc) | exact Hg].
        -- destruct (stepBaseCone (mC, ls, rs)) as [s_sb |] eqn:Hsb; [| discriminate H].
           injection H as <-. intros l_H Hg. right. exists l_H.
           split; [exact (stepBaseCone_sound (mC, ls, rs) s_sb l_H Hsb) | exact Hg].
  - destruct (tryPair12MB ls rs) as [s_p12 |] eqn:Hp12.
    + injection H as <-. intros l_H Hg. right. exists l_H.
      split; [exact (tryPair12MB_cone_sound ls rs s_p12 l_H Hp12) | exact Hg].
    + destruct (stepBaseCone (mB, ls, rs)) as [s_sb |] eqn:Hsb; [| discriminate H].
      injection H as <-. intros l_H Hg. right. exists l_H.
      split; [exact (stepBaseCone_sound (mB, ls, rs) s_sb l_H Hsb) | exact Hg].
  - destruct (tryDownD1 ls rs) as [s_d1 |] eqn:Hd1.
    + injection H as <-. intros l_H Hg. right. exists l_H.
      split; [exact (tryDownD1_cone_sound ls rs s_d1 l_H Hd1) | exact Hg].
    + destruct (stepBaseCone (mE, ls, rs)) as [s_sb |] eqn:Hsb; [| discriminate H].
      injection H as <-. intros l_H Hg. right. exists l_H.
      split; [exact (stepBaseCone_sound (mE, ls, rs) s_sb l_H Hsb) | exact Hg].
Qed.

Lemma pass_uc_sched_spec (items : list (bool * N)) (r : side) (P : side -> Prop) (l_H : side) :
  let res := calcPassUC 0%N (List.map fst items) in
  leWH items (snd (fst res)) ->
  StepUCIter (N.to_nat (snd res) + 1) P l_H ->
  halts tm766 (cfgC (encWHBody items l_H) ([S0; S1; S1; S1; S1] *> r)) \/
  exists l_H',
    cfgC (encWHBody items l_H) ([S0; S1; S1; S1; S1] *> r) -->*
      cfgE ([S0; S1] *> encWHBody (zipWH (fst (fst res)) items (snd (fst res))) l_H') r /\
    P l_H'.
Proof.
  intros res Hle Hg.
  destruct (calcPassUC_spec items 0%N) as [_ [_ Hprop]].
  destruct (Hprop Hle) as [Hok [Hacc Hsub]].
  pose proof (up_wh_uc_spec items l_H r) as Hup.
  assert (Hg' : StepUCRel (StepUCIter (odoAcc 0 (whOdoUC items)) P) l_H).
  { nat_norm. unfold res in Hg. rewrite Hacc. replace (N.to_nat (snd (calcPassUC 0%N (List.map fst items))) + 1)
      with (S (N.to_nat (snd (calcPassUC 0%N (List.map fst items))))) in Hg by lia. exact Hg. }
  destruct (odo_sched_spec false (whOdoUC items) r P l_H Hok Hg') as [Hh | [l_H' [Hodo Hp']]].
  - left. exact (evstep_halts _ _ Hup Hh).
  - right. exists l_H'. nat_norm. rewrite Hsub in Hodo.
    split; [exact (ev_trans _ _ _ (ev_trans _ _ _ Hup Hodo) (down_wh_list_spec _ l_H' r)) | exact Hp'].
Qed.

Lemma pass_u0_sched_spec (items : list (bool * N)) (r : side) (Hlast : lastOddFalse items = true)
    (P : side -> Prop) (l_H : side) :
  let res := calcPassU01 false 0%N (List.map fst items) in
  leWH items (snd (fst res)) ->
  StepU0Rel (StepUCIter (N.to_nat (snd res)) P) l_H ->
  halts tm766 (cfgC ([S0; S0; S1; S1] *> encWHBody items l_H) ([S0; S1; S1; S1; S1] *> r)) \/
  exists l_H',
    cfgC ([S0; S0; S1; S1] *> encWHBody items l_H) ([S0; S1; S1; S1; S1] *> r) -->*
      cfgE ([S0; S1] *> encWHBody (zipWH (fst (fst res)) items (snd (fst res))) l_H') r /\
    P l_H'.
Proof.
  intros res Hle Hg.
  destruct (calcPassU01_spec items false 0%N) as [_ [_ Hprop]].
  destruct (Hprop Hle) as [Hok [Hacc Hsub]].
  pose proof (up_wh_u01_spec items false l_H r Hlast) as Hup.
  assert (Hg' : StepU0Rel (StepUCIter (odoAcc 0 (whOdoU01 false items)) P) l_H) by (nat_norm; rewrite Hacc; exact Hg).
  destruct (odo_sched_spec true (whOdoU01 false items) r P l_H Hok Hg') as [Hh | [l_H' [Hodo Hp']]].
  - left. exact (evstep_halts _ _ Hup Hh).
  - right. exists l_H'. nat_norm. rewrite Hsub in Hodo.
    split; [exact (ev_trans _ _ _ (ev_trans _ _ _ Hup Hodo) (down_wh_list_spec _ l_H' r)) | exact Hp'].
Qed.

Lemma pass_u1_sched_spec (items : list (bool * N)) (r : side) (Hlast : lastOddFalse items = true)
    (P : side -> Prop) (l_H : side) :
  let res := calcPassU01 true 1%N (List.map fst items) in
  leWH items (snd (fst res)) ->
  StepU0Rel (StepUCIter (N.to_nat (snd res)) P) l_H ->
  halts tm766 (cfgC ([S1; S0; S1] *> encWHBody items l_H) ([S0; S1; S1; S1; S1; S1] *> r)) \/
  exists l_H',
    cfgC ([S1; S0; S1] *> encWHBody items l_H) ([S0; S1; S1; S1; S1; S1] *> r) -->*
      cfgE ([S0; S1] *> encWHBody (zipWH (fst (fst res)) items (snd (fst res))) l_H') (wT *> r) /\
    P l_H'.
Proof.
  intros res Hle Hg.
  destruct (calcPassU01_spec items true 1%N) as [_ [_ Hprop]].
  destruct (Hprop Hle) as [Hok01 [Hacc Hsub]].
  nat_norm.
  assert (Hok10 : odoOk 1 0 (whOdoU01 true items) = true).
  { pose proof (odoOk_shift (whOdoU01 true items) 0 0 1) as Hs. simpl (0 + 1) in Hs.
    rewrite <- Hs. exact Hok01. }
  pose proof (up_wh_u01_spec items true l_H r Hlast) as Hup.
  assert (Hg' : StepU0Rel (StepUCIter (odoAcc 1 (whOdoU01 true items)) P) l_H) by (rewrite Hacc; exact Hg).
  destruct (odo_sched_d5_spec true (whOdoU01 true items) r Hok10 P l_H Hg') as [Hh | [l_H' [Hodo Hp']]].
  - left. exact (evstep_halts _ _ Hup Hh).
  - right. exists l_H'. rewrite Hsub in Hodo.
    split; [exact (ev_trans _ _ _ (ev_trans _ _ _ Hup Hodo) (down_wh_list_spec _ l_H' (wT *> r))) | exact Hp'].
Qed.

Lemma one_shuttle_sched_spec (items : list (bool * N)) (c k1 : N) (deltas : list N) (costB1 : N)
    (Hc : 2 <= N.to_nat c)
    (Hlast : lastOddFalse items = true)
    (Hcs : calcShuttle1 (N.odd c) (List.map fst items) = Some (deltas, costB1))
    (Hbounds : checkWHBounds 1%N items deltas = true)
    (Hk1 : costB1 = (2 * (k1 + 1))%N)
    (P : side -> Prop) (l_H : side)
    (Hg : StepU0Rel (StepUCIter (N.to_nat k1) P) l_H) :
  halts tm766 (cfgE ([S0; S1] *> encWHBody items l_H) ((wT ^^ (N.to_nat c + 1)) *> const S0)) \/
  exists l_H',
    cfgE ([S0; S1] *> encWHBody items l_H) ((wT ^^ (N.to_nat c + 1)) *> const S0) -->*
      cfgE ([S0; S1] *> encWHBody (applyWHDeltas 1%N items deltas) l_H')
           ((wT ^^ (N.to_nat c - 2 + 1)) *> const S0) /\
    P l_H'.
Proof.
  destruct (leWH_of_check1 items deltas Hbounds) as [Hle Hlen_d].
  destruct (N.odd c) eqn:Hodd.
  - apply N_odd_true_nat in Hodd.
    unfold calcShuttle1 in Hcs; cbv iota in Hcs.
    pose proof (calcPassU01_spec items true 1%N) as Hp1_props.
    destruct (calcPassU01 true 1%N (List.map fst items)) as [[odds1 d1] acc1] eqn:Hp1.
    cbn [fst snd] in Hp1_props. destruct Hp1_props as [Hlen_o1 [Hlen_d1 _]].
    set (items1 := zipWH odds1 items d1).
    assert (Hmap1 : List.map fst items1 = odds1) by exact (zipWH_map_fst odds1 items d1 Hlen_o1 Hlen_d1).
    pose proof (calcPassUC_spec items1 0%N) as Hp2_props.
    rewrite Hmap1 in Hp2_props.
    destruct (calcPassUC 0%N odds1) as [[odds2 d2] acc2] eqn:Hp2.
    cbn [fst snd] in Hp2_props. destruct Hp2_props as [_ [Hlen_d2_raw _]].
    assert (Hlen_i1 : length items1 = length items).
    { rewrite <- (List.length_map fst items1), Hmap1. exact Hlen_o1. }
    assert (Hlen_d2 : length d2 = length items) by lia.
    destruct (beqBools odds2 (List.map fst items)) eqn:Hbeq; [| discriminate Hcs].
    injection Hcs as <- <-.
    apply beqBools_eq in Hbeq.
    set (m := (N.to_nat c - 3) / 2).
    assert (Hc_eq : N.to_nat c = 2 * m + 3).
    { pose proof (Nat.div_mod (N.to_nat c - 3) 2 ltac:(lia)). unfold m; lia. }
    destruct (leWH_split_zipAdd odds1 items d1 d2 Hlen_o1 Hlen_d1 Hlen_d2 Hle) as [Hle1 Hle2].
    pose proof (shuttle_odd_bot1 m (encWHBody items l_H)) as Hbot1.
    replace (N.to_nat c + 1) with (2 * m + 4) by lia.
    assert (Hkeq : N.to_nat k1 = N.to_nat acc1 + (N.to_nat acc2 + 1)).
    { assert (Htmp : N.to_nat (2 * (acc1 + 1) + 2 * (acc2 + 1))%N = N.to_nat (2 * (k1 + 1))%N)
        by exact (f_equal N.to_nat Hk1). nlia. }
    rewrite Hkeq in Hg.
    assert (Hg_sp : StepU0Rel (StepUCIter (N.to_nat acc1) (StepUCIter (N.to_nat acc2 + 1) P)) l_H)
      by exact (stepU0Rel_mono _ _ (fun l => stepUCIter_add _ _ _ l) _ Hg).
    pose proof (pass_u1_sched_spec items ((wT ^^ (2 * m + 2)) *> ([S1] *> const S0)) Hlast
      (StepUCIter (N.to_nat acc2 + 1) P) l_H) as Hpass1.
    cbn [fst snd] in Hpass1. rewrite Hp1 in Hpass1. cbn [fst snd] in Hpass1.
    destruct (Hpass1 Hle1 Hg_sp) as [Hh1 | [l_H1 [Hr1 Hg1]]].
    + left. exact (evstep_halts _ _ Hbot1 Hh1).
    + fold items1 in Hr1.
      pose proof (shuttle_odd_bot2 m (encWHBody items1 l_H1)) as Hbot2.
      pose proof (pass_uc_sched_spec items1 ((wT ^^ (2 * m + 2)) *> const S0) P l_H1) as Hpass2.
      cbn [fst snd] in Hpass2. rewrite Hmap1, Hp2 in Hpass2. cbn [fst snd] in Hpass2.
      destruct (Hpass2 Hle2 Hg1) as [Hh2 | [l_H2 [Hr2 Hp2']]].
      * left. exact (evstep_halts _ _ (ev_trans _ _ _ (ev_trans _ _ _ Hbot1 Hr1) Hbot2) Hh2).
      * right. exists l_H2.
        unfold items1 in Hr2.
        rewrite Hbeq, (zipWH_zipWH_eq_apply1 odds1 items d1 d2 Hlen_o1 Hlen_d1 Hlen_d2) in Hr2.
        replace (N.to_nat c - 2 + 1) with (2 * m + 2) by lia.
        split; [exact (ev_trans _ _ _ (ev_trans _ _ _ (ev_trans _ _ _ Hbot1 Hr1) Hbot2) Hr2) | exact Hp2'].
  - apply N_odd_false_nat in Hodd.
    unfold calcShuttle1 in Hcs; cbv iota in Hcs.
    destruct (calcPassU01 false 0%N (List.map fst items)) as [[odds1 d1] acc1] eqn:Hp1.
    destruct (beqBools odds1 (List.map fst items)) eqn:Hbeq; [| discriminate Hcs].
    injection Hcs as <- <-.
    apply beqBools_eq in Hbeq.
    set (m := (N.to_nat c - 2) / 2).
    assert (Hc_eq : N.to_nat c = 2 * m + 2).
    { pose proof (Nat.div_mod (N.to_nat c - 2) 2 ltac:(lia)). unfold m; lia. }
    pose proof (shuttle_even_bot m (encWHBody items l_H)) as Hbot.
    replace (N.to_nat c + 1) with (2 * m + 3) by lia.
    assert (Hkeq : N.to_nat k1 = N.to_nat acc1).
    { assert (Htmp : N.to_nat (2 * (acc1 + 1))%N = N.to_nat (2 * (k1 + 1))%N)
        by exact (f_equal N.to_nat Hk1). nlia. }
    rewrite Hkeq in Hg.
    pose proof (pass_u0_sched_spec items ((wT ^^ (2 * m + 1)) *> const S0) Hlast P l_H) as Hpass.
    cbn [fst snd] in Hpass. rewrite Hp1 in Hpass. cbn [fst snd] in Hpass.
    destruct (Hpass Hle Hg) as [Hh | [l_H' [Hr_pass Hp']]].
    + left. exact (evstep_halts _ _ Hbot Hh).
    + right. exists l_H'.
      rewrite Hbeq, (zipWH_eq_apply1 items d1 Hlen_d) in Hr_pass.
      replace (N.to_nat c - 2 + 1) with (2 * m + 1) by lia.
      split; [exact (ev_trans _ _ _ Hbot Hr_pass) | exact Hp'].
Qed.

Lemma batch_sched_loop_nat (n : nat) :
  forall (items : list (bool * N)) (c k1 : N) (deltas : list N) (costB1 : N) (P : side -> Prop) (l_H : side),
    1 <= n ->
    2 * n <= N.to_nat c ->
    lastOddFalse items = true ->
    calcShuttle1 (N.odd c) (List.map fst items) = Some (deltas, costB1) ->
    checkWHBounds (N.of_nat n) items deltas = true ->
    costB1 = (2 * (k1 + 1))%N ->
    StepU0UCIter n (N.to_nat k1) P l_H ->
    halts tm766 (cfgE ([S0; S1] *> encWHBody items l_H) ((wT ^^ (N.to_nat c + 1)) *> const S0)) \/
    exists l_H',
      cfgE ([S0; S1] *> encWHBody items l_H) ((wT ^^ (N.to_nat c + 1)) *> const S0) -->*
        cfgE ([S0; S1] *> encWHBody (applyWHDeltas (N.of_nat n) items deltas) l_H')
             ((wT ^^ (N.to_nat c - 2 * n + 1)) *> const S0) /\
      P l_H'.
Proof.
  induction n as [|n IH]; intros items c k1 deltas costB1 P l_H Hn Hc Hlast Hcs Hb Hk1 Hg; [lia |].
  destruct n as [|n'].
  - replace (2 * 1) with 2 in Hc |- * by lia.
    change (N.of_nat 1) with 1%N in Hb |- *.
    exact (one_shuttle_sched_spec items c k1 deltas costB1 Hc Hlast Hcs Hb Hk1 P l_H Hg).
  - assert (Hm1 : 1 <= N.to_nat (N.of_nat (S n'))) by (rewrite Nat2N.id; lia).
    replace (N.of_nat (S (S n'))) with (N.of_nat (S n') + 1)%N in Hb |- * by lia.
    destruct (checkWHBounds_step (N.of_nat (S n')) Hm1 items deltas Hb) as [Hb1 [Hbm [Happ Hmap]]].
    assert (Hc2 : 2 <= N.to_nat c) by lia.
    cbn [StepU0UCIter] in Hg.
    destruct (one_shuttle_sched_spec items c k1 deltas costB1 Hc2 Hlast Hcs Hb1 Hk1 _ l_H Hg)
      as [Hh1 | [l_H1 [Hr1 Hg1]]]; [left; exact Hh1 |].
    assert (Hpar : N.odd (c - 2)%N = N.odd c).
    { destruct (N.odd c) eqn:Ho; [apply N_odd_true_nat in Ho | apply N_odd_false_nat in Ho];
      destruct (N.odd (c - 2)%N) eqn:Ho2; [reflexivity | apply N_odd_false_nat in Ho2 | apply N_odd_true_nat in Ho2 | reflexivity];
      nlia. }
    assert (Hcs' : calcShuttle1 (N.odd (c - 2)%N) (List.map fst (applyWHDeltas 1%N items deltas)) = Some (deltas, costB1))
      by (rewrite Hpar, Hmap; exact Hcs).
    assert (Hlast' : lastOddFalse (applyWHDeltas 1%N items deltas) = true)
      by (rewrite (lastOddFalse_of_map_fst _ _ Hmap); exact Hlast).
    assert (Hcm : 2 * S n' <= N.to_nat (c - 2)%N) by nlia.
    destruct (IH (applyWHDeltas 1%N items deltas) (c - 2)%N k1 deltas costB1 P l_H1
      ltac:(lia) Hcm Hlast' Hcs' Hbm Hk1 Hg1) as [Hh2 | [l_H2 [Hr2 Hp2]]].
    + left.
      replace (N.to_nat (c - 2)%N + 1) with (N.to_nat c - 2 + 1) in Hh2 by nlia.
      exact (evstep_halts _ _ Hr1 Hh2).
    + right. exists l_H2.
      rewrite Happ in Hr2.
      replace (N.to_nat (c - 2)%N + 1) with (N.to_nat c - 2 + 1) in Hr2 by nlia.
      replace (N.to_nat (c - 2)%N - 2 * S n' + 1) with (N.to_nat c - 2 * S (S n') + 1) in Hr2 by nlia.
      split; [exact (ev_trans _ _ _ Hr1 Hr2) | exact Hp2].
Qed.

Local Open Scope N_scope.

Definition trySchedBatch (n : N) (cs : SchedState) : option SchedState :=
  if N.leb 1 n then
    match cs with
    | ((mE, ls, [RPair z o c]), S_repU0UC n' k1 :: rest) =>
      if N.eqb z 1 &&! N.eqb o 1 &&! N.eqb n' n &&! N.leb (2 * n) c then
        match parseLWH ls with
        | None => None
        | Some items =>
          if lastOddFalse items then
            match calcShuttle1 (N.odd c) (List.map fst items) with
            | None => None
            | Some (deltas, costB1) =>
              if checkWHBounds n items deltas &&! N.eqb costB1 (2 * (k1 + 1)) then
                Some ((mE, buildLWH (applyWHDeltas n items deltas), [RPair 1 1 (c - 2 * n)]), rest)
              else None
            end
          else None
        end
      else None
    | _ => None
    end
  else None.

Local Open Scope nat_scope.

Lemma trySchedBatch_sound (n : N) (cs cs' : SchedState) :
  trySchedBatch n cs = Some cs' -> SchedReaches cs cs'.
Proof.
  unfold trySchedBatch.
  destruct (N.leb 1 n) eqn:Hn; [| discriminate].
  apply N_leb_true_nat in Hn.
  destruct cs as [[[m ls] rs] sched].
  destruct m; try discriminate.
  destruct rs as [|[z o c | ? ?] [|? ?]]; try discriminate.
  destruct sched as [|[? | ? | n' k1] rest]; try discriminate.
  destruct (N.eqb z 1 &&! N.eqb o 1 &&! N.eqb n' n &&! N.leb (2 * n) c) eqn:Hcond; [| discriminate].
  repeat (apply Bool.andb_true_iff in Hcond as [Hcond ?]).
  apply N_eqb_eq_true in Hcond; subst z.
  match goal with H1 : N.eqb o 1 = true, H2 : N.eqb n' n = true, H3 : N.leb (2 * n) c = true |- _ =>
    apply N_eqb_eq_true in H1; apply N_eqb_eq_true in H2; apply N_leb_true_nat in H3;
    subst o n'; rename H3 into Hc end.
  destruct (parseLWH ls) as [items |] eqn:Hp; [| discriminate].
  destruct (lastOddFalse items) eqn:Hlast; [| discriminate].
  destruct (calcShuttle1 (N.odd c) (List.map fst items)) as [[deltas costB1] |] eqn:Hcs; [| discriminate].
  destruct (checkWHBounds n items deltas &&! N.eqb costB1 (2 * (k1 + 1))) eqn:Hchk; [| discriminate].
  apply Bool.andb_true_iff in Hchk as [Hb Hcost].
  apply N_eqb_eq_true in Hcost.
  intros Hsome; injection Hsome as <-.
  intros l_H Hg. cbn [fst snd encodeCone].
  rewrite (parseLWH_enc ls items l_H Hp).
  assert (HR_in : encR [RPair 1 1 c] = (wT ^^ (N.to_nat c + 1)) *> const S0).
  { cbn [encR]. nat_norm. rewrite pWord_1_1. reflexivity. }
  rewrite HR_in.
  assert (Hn_id : N.of_nat (N.to_nat n) = n) by apply N2Nat.id.
  cbn [SchedGood] in Hg.
  rewrite <- Hn_id in Hb.
  destruct (batch_sched_loop_nat (N.to_nat n) items c k1 deltas costB1 (SchedGood rest) l_H
    ltac:(nlia) ltac:(nlia) Hlast Hcs Hb Hcost Hg) as [Hh | [l_H' [Hr Hg']]].
  - left. exact Hh.
  - right. exists l_H'. rewrite Hn_id in Hr.
    rewrite encLWith_buildLWH.
    assert (HR_out : encR [RPair 1 1 (c - 2 * n)%N] = (wT ^^ (N.to_nat c - 2 * N.to_nat n + 1)) *> const S0).
    { cbn [encR]. nat_norm. rewrite pWord_1_1. reflexivity. }
    rewrite <- HR_out in Hr. split; [exact Hr | exact Hg'].
Qed.

Fixpoint runSchedPow (k : nat) (cs : SchedState) : option SchedState :=
  match k with
  | O => stepSchedCone cs
  | S k' =>
    match runSchedPow k' cs with
    | Some cs1 => runSchedPow k' cs1
    | None => None
    end
  end.

Lemma runSchedPow_sound (k : nat) : forall (cs cs' : SchedState),
  runSchedPow k cs = Some cs' -> SchedReaches cs cs'.
Proof.
  induction k as [|k IH]; intros cs cs' H; cbn [runSchedPow] in H.
  - exact (stepSchedCone_sound cs cs' H).
  - destruct (runSchedPow k cs) as [cs1 |] eqn:Hr1; [| discriminate H].
    exact (SchedReaches_trans cs cs1 cs' (IH cs cs1 Hr1) (IH cs1 cs' H)).
Qed.

Fixpoint runSchedBits (k : nat) (bs : list bool) (cs : SchedState) : option SchedState :=
  match bs with
  | [] => Some cs
  | false :: bs' => runSchedBits (S k) bs' cs
  | true :: bs' =>
    match runSchedPow k cs with
    | Some cs1 => runSchedBits (S k) bs' cs1
    | None => None
    end
  end.

Lemma runSchedBits_sound (bs : list bool) : forall (k : nat) (cs cs' : SchedState),
  runSchedBits k bs cs = Some cs' -> SchedReaches cs cs'.
Proof.
  induction bs as [|b bs IH]; intros k cs cs' H; cbn [runSchedBits] in H.
  - injection H as <-. exact (SchedReaches_refl cs).
  - destruct b.
    + destruct (runSchedPow k cs) as [cs1 |] eqn:Hr1; [| discriminate H].
      exact (SchedReaches_trans cs cs1 cs' (runSchedPow_sound k cs cs1 Hr1) (IH (S k) cs1 cs' H)).
    + exact (IH (S k) cs cs' H).
Qed.

Fixpoint runSchedCmds (cmds : list ConeCmd) (cs : SchedState) : option SchedState :=
  match cmds with
  | [] => Some cs
  | CSteps bs :: rest =>
    match runSchedBits 0%nat bs cs with
    | Some cs1 => runSchedCmds rest cs1
    | None => None
    end
  | CBatch n :: rest =>
    match trySchedBatch n cs with
    | Some cs1 => runSchedCmds rest cs1
    | None => None
    end
  end.

Lemma runSchedCmds_sound (cmds : list ConeCmd) : forall (cs cs' : SchedState),
  runSchedCmds cmds cs = Some cs' -> SchedReaches cs cs'.
Proof.
  induction cmds as [|[bs | n] rest IH]; intros cs cs' H; cbn [runSchedCmds] in H.
  - injection H as <-. exact (SchedReaches_refl cs).
  - destruct (runSchedBits 0%nat bs cs) as [cs1 |] eqn:Hr1; [| discriminate H].
    exact (SchedReaches_trans cs cs1 cs' (runSchedBits_sound bs 0%nat cs cs1 Hr1) (IH cs1 cs' H)).
  - destruct (trySchedBatch n cs) as [cs1 |] eqn:Hb; [| discriminate H].
    exact (SchedReaches_trans cs cs1 cs' (trySchedBatch_sound n cs cs1 Hb) (IH cs1 cs' H)).
Qed.

Definition checkSchedHalt (cmds : list ConeCmd) (s0 : State) (sched : list SchedOp) : bool :=
  match runSchedCmds cmds (s0, sched) with
  | Some ((mHalt, _, _), _) => true
  | _ => false
  end.

Lemma checkSchedHalt_spec (cmds : list ConeCmd) (s0 : State) (sched : list SchedOp) :
  checkSchedHalt cmds s0 sched = true -> SchedHalts (s0, sched).
Proof.
  unfold checkSchedHalt.
  destruct (runSchedCmds cmds (s0, sched)) as [[[[m ls] rs] sched'] |] eqn:Hrc; intro H;
    try discriminate H.
  destruct m; try discriminate H.
  apply (schedHalts_of_reaches (s0, sched) ((mHalt, ls, rs), sched') (runSchedCmds_sound cmds _ _ Hrc)).
  intros l_H _. cbn [fst encodeCone]. apply halted_halts. reflexivity.
Qed.

(* ========================================================================= *)
(* Part 1: Initial Checkpoints (cp_0 -> cp_28075 -> cp_p2_1)                 *)
(* ========================================================================= *)

Local Open Scope N_scope.

Definition cp_H_28075 : list LTok :=
  [LMid 0x40337ba879 0; LMid 0x2f1d9133ba 0; LPair 2 0 0x12ef7829c].

Definition cp_L_low : list LTok :=
  [LPair 1 0 0; LPair 2 0 0; LMid 77 0; LPair 2 0 0; LMid 226 0; LMid 4338 0; LMid 2721 0; LMid 2156 0; LMid 6436 0; LMid 1956 0; LMid 1892 0; LMid 0x2bb27 0; LPair 2 0 0; LMid 0x387d9 0; LMid 0x5bc4 0; LPair 2 0 0; LMid 0x127b4 0; LMid 0x3240ef 0; LMid 0x42f22b 0; LMid 0x2247e9 0; LPair 2 0 0; LMid 0x3f2e57 0; LPair 2 0 0; LMid 0x840351 0; LMid 0x33b1fa5 0; LMid 0x21e12d3 0; LMid 0x10a6720f 0; LPair 2 0 0; LMid 0x90d2a36 0; LMid 0xcc27ade 0] ++ [LMid 0x4acef1d 0; LPair 2 0 0; LMid 0x998b89e 0; LMid 0xc5345245 0; LMid 0x685a0a3b 0; LMid 0x44f3635f 0; LMid 0x1e474309f 0; LPair 2 0 0; LMid 0x2372914c4 0; LMid 0x86e984d8b 0; LMid 0x6f4082b6e 0; LMid 0x36f29abb78 0].

Definition cp_28075 : State :=
  (mE, cp_L_low ++ cp_H_28075, [RPair 1 1 692]).

Definition p1_cp_1 : State :=
  (mB, [LPair 0 0 0; LPair 1 1 0; LPair 1 0 0; LPair 2 0 0; LMid 176 0; LMid 541 0; LPair 2 0 477], [RPair 0 1 0; RPair 1 1 85; RPair 2 1 0; RPair 1 1 25; RPair 1 0 0; RPair 1 1 116; RMid 0 0; RPair 1 1 42]).

Definition p1_cp_2 : State :=
  (mE, [LPair 1 0 0; LMid 152 0; LPair 2 1 0; LMid 351 0; LMid 79 0; LPair 2 0 0; LMid 241 0; LMid 4676 0; LMid 3077 0; LMid 2868 0; LMid 7860 0; LMid 4804 0; LMid 7588 0; LMid 0x43c4 0; LMid 3716 0; LPair 2 0 1540], [RPair 0 1 0]).

Definition p1_cp_3 : State :=
  (mB, [LPair 0 1 0; LPair 2 0 247; LPair 1 1 0; LPair 1 0 0; LMid 351 0; LMid 79 0; LPair 2 0 0; LMid 241 0; LMid 4618 0; LMid 3019 0; LMid 2752 0; LMid 7628 0; LMid 4340 0; LMid 6660 0; LMid 0x3c84 0; LMid 0x3a29 0; LMid 0x3243 0; LPair 2 0 0; LMid 0x5c72 0; LMid 0x39f3b 0; LMid 0x1d784 0; LPair 2 0 0x601c], [RPair 0 5 0]).

Definition p1_cp_4 : State :=
  (mB, [LPair 0 0 0; LPair 1 1 0; LPair 1 0 0; LPair 2 1 0; LMid 351 0; LMid 79 0; LPair 2 0 0; LMid 241 0; LMid 4560 0; LMid 2961 0; LMid 2636 0; LMid 7396 0; LMid 3876 0; LMid 5732 0; LMid 0x3544 0; LMid 0x2ba9 0; LMid 5443 0; LPair 2 0 0; LMid 8818 0; LMid 0x32b01 0; LMid 0x4ae5f 0; LMid 0x2a8eb 0; LPair 2 0 0; LMid 0x5c1e2 0; LMid 0x3b761b 0; LMid 0x194dc4 0; LPair 2 0 0x6019c], [RPair 0 1 0; RPair 1 1 188; RPair 1 2 0]).

Definition p1_cp_5 : State :=
  (mC, [LPair 2 1 0; LPair 2 0 0x2f1b0a9], [RPair 1 3 0; RMid 0x2c16764 0; RMid 0xa1fcf4 0; RMid 0x1782c22 0; RPair 1 4 0; RPair 1 1 0x1d11972; RPair 1 3 0; RPair 1 4 0; RPair 1 1 0xe2e584; RPair 1 3 0; RMid 0x3b6a1e 0; RMid 0x3db789 0; RPair 1 4 0; RPair 1 1 0x5aa8a; RPair 1 3 0; RMid 0x133669 0; RMid 0x3669ca 0; RPair 1 4 0; RPair 1 1 0x677b2; RPair 1 3 0; RMid 0x165e5 0; RMid 0x40cdc 0; RMid 0x2de38 0; RMid 7465 0; RMid 0x2e04 0; RMid 4804 0; RMid 3412 0; RMid 7164 0; RMid 2520 0; RMid 2903 0] ++ [RMid 4501 0; RPair 1 4 0; RPair 1 1 484; RPair 1 3 0; RMid 79 0; RMid 351 0; RPair 1 1 132]).

Definition p1_cp_6 : State :=
  (mC, [LPair 2 1 0], [RPair 1 1 0x1801a4f9; RPair 1 3 0; RMid 0xde18859 0; RMid 0x12194457 0; RPair 1 4 0; RPair 1 1 0x48cc9c6; RPair 1 3 0; RMid 0x466fbf3 0; RPair 1 4 0; RPair 1 1 0x174b4f9e; RPair 1 3 0; RMid 0x11f2b0db 0; RMid 0x2c43239 0; RMid 0x38e2f88 0; RPair 1 4 0; RPair 1 1 0x15b1686; RPair 1 3 0; RPair 1 4 0; RPair 1 1 0xa7e440; RPair 1 3 0; RMid 0x2ca9cd 0; RMid 0x48231d 0; RMid 0x34d998 0; RPair 1 4 0; RPair 1 1 0x4e7b2; RPair 1 3 0; RMid 0x101e5 0; RMid 0x3dadc 0; RMid 0x2c538 0; RMid 4265 0] ++ [RMid 0x27c4 0; RMid 4004 0; RMid 3012 0; RMid 6964 0; RMid 2420 0; RMid 2853 0; RMid 4451 0; RPair 1 4 0; RPair 1 1 484; RPair 1 3 0; RMid 79 0; RMid 351 0; RPair 1 1 82]).

Definition p1_cp_7 : State :=
  (mE, [LPair 2 0 0; LMid 351 0; LMid 79 0; LPair 2 0 0; LMid 241 0; LMid 4396 0; LMid 2797 0; LMid 2308 0; LMid 6740 0; LMid 2564 0; LMid 3108 0; LMid 8388 0; LMid 681 0; LMid 0x2a938 0; LMid 0x3a2dc 0; LMid 0x91e5 0; LPair 2 0 0; LMid 0x193d8 0; LMid 0x331961 0; LMid 0x44a2e5 0; LMid 0x25a95d 0; LPair 2 0 0; LMid 0x45f13f 0; LPair 2 0 0; LMid 0x91894b 0; LMid 0x3562b99 0; LMid 0x2542a91 0; LMid 0x1112a18b 0; LPair 2 0 0; LMid 0x9e5892e 0] ++ [LMid 0xe7338f8 0; LMid 0x80e6b27 0; LPair 2 0 0; LMid 0x105bb0b2 0; LMid 0xd2ba4297 0; LMid 0x12a20969 0; LMid 0xf5e39d6 0; LMid 0x8f8054fb 0; LPair 2 0 0; LMid 0xa925d1dc 0; LMid 0x2525d2caf 0; LMid 0x112d7fad2 0; LMid 0x2802bd698 0; LPair 2 0 0x600693634], [RPair 0 2 0; RPair 1 1 26; RPair 1 2 0]).

Definition cp_L_p2_1 : list LTok :=
  [LPair 1 0 0; LPair 2 0 0; LMid 77 0; LPair 2 0 0; LMid 102 0; LMid 4090 0; LMid 2349 0; LMid 1412 0; LMid 4948 0; LMid 0x2a860 0; LMid 0x35a66 0; LMid 183 0; LPair 2 0 0; LMid 0x71c2 0; LMid 0x30d48d 0; LMid 0x4019e5 0; LMid 0x1c975d 0; LPair 2 0 0; LMid 0x33cd3f 0; LPair 2 0 0; LMid 0x6d40a3 0; LMid 0x30d9a49 0; LMid 0x1c30899 0; LMid 0xff05d9b 0; LPair 2 0 0; LMid 0x7a1014e 0; LPair 2 0 0; LMid 0xa2902f1 0; LPair 2 0 0; LMid 0xb17ce04c 0] ++ [LMid 0x19b78907a 0; LMid 0x11971238e 0; LMid 0x633286adc 0; LMid 0x27d286654 0; LMid 0x2e04db3144 0].

Definition cp_H_p2_1_tail : list LTok :=
  [LMid 0x284458f18b 0; LMid 0x1209096dc2 0; LPair 2 0 0; LMid 0x1f6deb8bf0 0; LMid 0x18f6a86e3c8 0; LMid 0xdde072bbcb 0; LMid 0xfe9547a981 0; LMid 0x1da3accfc8e 0; LPair 2 0 0; LMid 0x2762daf2700 0; LMid 0x57608b5cec5 0; LMid 0x306392db369 0; LPair 2 0 0; LMid 0x53dee4e5748 0; LMid 0x75b4db8def6 0; LPair 2 0 0; LMid 0xf12ca3d806 0; LMid 0xc56aad5df70 0; LPair 2 0 0; LMid 0x15463d2bfa0b 0; LPair 2 0 0; LMid 0x18d5b846a32b 0; LMid 0x61bcfe8e4fa3 0; LMid 0xd27195f01a9e 0; LPair 2 0 0xcd154c660dc9].

Definition cp_H_p2_1 : list LTok :=
  LMid 0x2e57fc9411 0 :: cp_H_p2_1_tail.

Definition cp_p2_1 : State :=
  (mE, cp_L_p2_1 ++ cp_H_p2_1, [RPair 1 1 568]).

Definition p1_cp_8 : State :=
  (mB, [LPair 0 0 0], [RPair 0 1 0; RMid 0x214926c60c3 0; RMid 0xc7a6242044 0; RMid 0x1890814 0; RMid 0xbba8000004 0; RMid 0x1203b57ef19 0; RMid 0x1b097f97d96 0; RPair 1 1 0x600949b163; RPair 1 0 0; RMid 0x1a54661422 0; RMid 0x2c6a0744bb 0; RMid 0x306ad3bda9 0; RMid 0x2f0e46c610 0; RMid 0x301de30ba 0; RMid 0x675835017 0; RPair 1 1 0x2753d2c4b; RPair 1 0 0; RMid 0x1662ef14f 0; RMid 0x5d0c3b7 0; RMid 0x48c8ba67 0; RMid 0xb56baa41 0; RPair 1 1 0x368c96f; RPair 1 0 0; RMid 0xbac529 0; RMid 0xac965ca 0; RPair 1 1 0x10213f8f; RPair 1 0 0; RMid 0x10282cd7 0; RMid 0x1def037 0; RMid 0x31b8e3d 0] ++ [RPair 1 1 0xe8753d; RPair 1 0 0; RPair 1 1 0x6e9431; RPair 1 0 0; RMid 0x1e55c9 0; RMid 0x40f91b 0; RMid 0x31444d 0; RPair 1 1 0x152fd; RPair 1 0 0; RPair 1 1 0x392b; RPair 1 0 0; RPair 1 1 0x6d0ab; RPair 1 3 0; RPair 1 1 0x55eb0; RPair 1 3 0; RPair 1 1 0x2da1; RPair 1 0 0; RPair 1 1 3717; RPair 1 3 0; RPair 1 1 5145; RPair 1 3 0; RPair 1 1 8478; RPair 1 3 0; RPair 1 1 355; RPair 1 0 0; RPair 1 1 157; RPair 1 0 0; RPair 1 1 642]).

Definition p1_cp_9 : State :=
  (mB, [LPair 0 0 0], [RPair 0 1 0; RMid 0x9034aa031b3 0; RMid 0x30118e01094 0; RMid 0x8fedb5677c 0; RMid 0x8ab3ab1af07 0; RPair 1 1 0xdad070ac01b; RPair 1 0 0; RMid 0x3d283c937cb 0; RMid 0x5dc2e039107 0; RPair 1 1 0x55280ac1023; RPair 1 0 0; RMid 0x1f3c4206d16 0; RMid 0x10b59f161c5 0; RMid 0xe442c797ed 0; RMid 0x1929bb151ea 0; RPair 1 1 0x420d0185e3; RPair 1 0 0; RMid 0x12d5540942 0; RMid 0x28aa7e3f4b 0; RMid 0x2e8b0f3af1 0; RMid 0x2e1e6484b4 0; RMid 0x289ed100c 0; RMid 0x6398abfb8 0; RMid 0x11ca24dfc 0; RMid 0x19d1125c2 0; RPair 1 1 0x1649255e3; RPair 1 0 0; RPair 1 1 0x151e5089; RPair 1 0 0; RPair 1 1 0xfa827cf] ++ [RPair 1 0 0; RMid 0x1009e6e7 0; RMid 0x1cfcd3f 0; RMid 0x313fcad 0; RPair 1 1 0xe0e3ad; RPair 1 0 0; RPair 1 1 0x6acb91; RPair 1 0 0; RMid 0x1d63a1 0; RMid 0x408007 0; RMid 0x3107af 0; RPair 1 1 0x11687; RPair 1 0 0; RMid 3447 0; RMid 0x360c6 0; RMid 0x2ab90 0; RMid 5356 0; RMid 1616 0; RMid 2451 0; RMid 4158 0; RPair 1 1 275; RPair 1 0 0; RPair 1 1 157; RPair 1 0 0; RPair 1 1 602]).

Lemma p1_sub_0 : encode cp_0 -->* encode p1_cp_1.
Proof.
  apply (checkSeg_spec [false; true; false; true; true; false; true; true; false; false; true] cp_0 p1_cp_1).
  vm_cast_no_check (eq_refl true).
Qed.

Lemma p1_sub_1 : encode p1_cp_1 -->* encode p1_cp_2.
Proof.
  apply (checkSeg_spec [false; true; false; true; true; false; true; true; false; false; true] p1_cp_1 p1_cp_2).
  vm_cast_no_check (eq_refl true).
Qed.

Lemma p1_sub_2 : encode p1_cp_2 -->* encode p1_cp_3.
Proof.
  apply (checkSeg_spec [false; true; false; true; true; false; true; true; false; false; true] p1_cp_2 p1_cp_3).
  vm_cast_no_check (eq_refl true).
Qed.

Lemma p1_sub_3 : encode p1_cp_3 -->* encode p1_cp_4.
Proof.
  apply (checkSeg_spec [false; true; false; true; true; false; true; true; false; false; true] p1_cp_3 p1_cp_4).
  vm_cast_no_check (eq_refl true).
Qed.

Lemma p1_sub_4 : encode p1_cp_4 -->* encode p1_cp_5.
Proof.
  apply (checkSeg_spec [false; true; false; true; true; false; true; true; false; false; true] p1_cp_4 p1_cp_5).
  vm_cast_no_check (eq_refl true).
Qed.

Lemma p1_sub_5 : encode p1_cp_5 -->* encode p1_cp_6.
Proof.
  apply (checkSeg_spec [false; true; false; true; true; false; true; true; false; false; true] p1_cp_5 p1_cp_6).
  vm_cast_no_check (eq_refl true).
Qed.

Lemma p1_sub_6 : encode p1_cp_6 -->* encode p1_cp_7.
Proof.
  apply (checkSeg_spec [false; true; false; true; true; false; true; true; false; false; true] p1_cp_6 p1_cp_7).
  vm_cast_no_check (eq_refl true).
Qed.

Lemma p1_sub_7 : encode p1_cp_7 -->* encode cp_28075.
Proof.
  apply (checkSeg_spec [false; false; false; true; true; false; true; true; false; false; true] p1_cp_7 cp_28075).
  vm_cast_no_check (eq_refl true).
Qed.

Lemma p1_sub_8 : encode cp_28075 -->* encode p1_cp_8.
Proof.
  apply (checkSeg_spec [false; false; false; false; false; false; false; false; false; false; true] cp_28075 p1_cp_8).
  vm_cast_no_check (eq_refl true).
Qed.

Lemma p1_sub_9 : encode p1_cp_8 -->* encode p1_cp_9.
Proof.
  apply (checkSeg_spec [false; false; false; false; false; false; false; false; false; false; true] p1_cp_8 p1_cp_9).
  vm_cast_no_check (eq_refl true).
Qed.

Lemma p1_sub_10 : encode p1_cp_9 -->* encode cp_p2_1.
Proof.
  apply (checkSeg_spec [false; true; false; true; true; true; false; false; true; true] p1_cp_9 cp_p2_1).
  vm_cast_no_check (eq_refl true).
Qed.

Lemma shard_1 : encode cp_0 -->* encode cp_28075.
Proof.
  eapply ev_trans; [exact p1_sub_0 |].
  eapply ev_trans; [exact p1_sub_1 |].
  eapply ev_trans; [exact p1_sub_2 |].
  eapply ev_trans; [exact p1_sub_3 |].
  eapply ev_trans; [exact p1_sub_4 |].
  eapply ev_trans; [exact p1_sub_5 |].
  eapply ev_trans; [exact p1_sub_6 |].
  exact p1_sub_7.
Qed.

Lemma shard_1_p2_1 : encode cp_0 -->* encode cp_p2_1.
Proof.
  eapply ev_trans; [exact shard_1 |].
  eapply ev_trans; [exact p1_sub_8 |].
  eapply ev_trans; [exact p1_sub_9 |].
  exact p1_sub_10.
Qed.

(* ========================================================================= *)
(* Part 2: Schedule-Indexed Causal-Cone Shuttle Verification                 *)
(* ========================================================================= *)

Local Open Scope N_scope.

Definition p2_cp_1_state : State :=
  (mE, [LPair 1 0 0; LPair 2 0 0; LMid 77 0; LPair 2 0 0; LMid 102 0; LMid 4090 0; LMid 2349 0; LMid 1412 0; LMid 4948 0; LMid 0x2a860 0; LMid 0x35a66 0; LMid 183 0; LPair 2 0 0; LMid 0x71c2 0; LMid 0x30d48d 0; LMid 0x4019e5 0; LMid 0x1c975d 0; LPair 2 0 0; LMid 0x33cd3f 0; LPair 2 0 0; LMid 0x6d40a3 0; LMid 0x30d9a49 0; LMid 0x1c30899 0; LMid 0xff05d9b 0; LPair 2 0 0; LMid 0x7a1014e 0; LPair 2 0 0; LMid 0xa2902f1 0; LPair 2 0 0; LMid 0xb17ce04c 0] ++ [LMid 0x19b78907a 0; LMid 0x11971238e 0; LMid 0x633286adc 0; LMid 0x27d286654 0; LMid 0x2e04db3144 0], [RPair 1 1 568]).

Definition p2_sched : list SchedOp :=
  [
  S_u0 67252672; S_uc 16777216; S_uc 8388608; S_uc 4194304; S_uc 131072; S_uc 131072;
  S_uc 131072; S_uc 65536; S_u0 78272; S_uc 131072; S_uc 262144; S_uc 524288;
  S_u0 25375168; S_repU0UC 48 25375168; S_u0 25375168; S_u0 16986560; S_uc 4194304;
  S_uc 4194304; S_u0 2306496; S_u0 6500800; S_uc 2097152; S_u0 4403648;
  S_repU0UC 230 4403648; S_uc 4194304; S_uc 2097152; S_repU0UC 79 6500800;
  S_u0 2306496; S_uc 524288; S_uc 524288; S_uc 524288; S_uc 262144; S_u0 995776;
  S_uc 524288; S_repU0UC 1845 2044352; S_u0 1520064; S_uc 524288; S_u0 1520064;
  S_uc 262144; S_uc 262144; S_u0 78272; S_u0 143808; S_uc 131072;
  S_repU0UC 163488 12736; S_uc 131072; S_uc 65536; S_repU0UC 223058 78272;
  S_uc 65536; S_uc 32768; S_repU0UC 156151 111040; S_u0 29120; S_uc 8192; S_uc 2048;
  S_uc 1024; S_uc 512; S_uc 128; S_uc 64; S_uc 64; S_uc 64; S_uc 32; S_u0 1088;
  S_uc 8192; S_uc 8192; S_repU0UC 113906 27648; S_u0 11264; S_uc 4096; S_uc 1024;
  S_uc 512; S_uc 512; S_uc 512; S_uc 256; S_u0 768; S_uc 256; S_uc 2048;
  S_repU0UC 35778 6656; S_u0 4608; S_uc 512; S_uc 512; S_uc 512; S_uc 256; S_u0 256;
  S_u0 768; S_uc 512; S_repU0UC 867885 1280; S_u0 768; S_uc 512; S_u0 256; S_uc 256;
  S_uc 128; S_uc 128; S_uc 128; S_uc 64; S_u0 192; S_uc 64; S_repU0UC 1974238 256;
  S_u0 128; S_uc 128
].

Definition p2_all_cmds : list ConeCmd :=
  [CSteps [true; false; false; true; false; false; false; true]; CBatch 48;
   CSteps [false; false; false; false; false; false; false; true]; CBatch 230;
   CSteps [false; false; true; true; true]; CBatch 79;
   CSteps [false; false; false; true; true; true]; CBatch 1845;
   CSteps [false; false; true; false; true; true; true]; CBatch 163488;
   CSteps [true; false; true; true; true]; CBatch 223058;
   CSteps [false; false; true; true; true]; CBatch 156151;
   CSteps [true; true; true; false; false; true; true]; CBatch 113906;
   CSteps [true; true; true; true; false; false; true]; CBatch 35778;
   CSteps [true; true; true; false; true; false; true]; CBatch 867885;
   CSteps [false; true; false; false; true; false; true]; CBatch 1974238;
   CSteps [false; false; true; true]].

Local Open Scope nat_scope.

Lemma shard_2_sched_halts : SchedHalts (p2_cp_1_state, p2_sched).
Proof.
  apply (checkSchedHalt_spec p2_all_cmds p2_cp_1_state p2_sched).
  vm_cast_no_check (eq_refl true).
Qed.

(* ========================================================================= *)
(* Part 3A: Symbolic WTok Potential, Exit Specs, Macro-Steps, and MasterInv  *)
(* ========================================================================= *)

Local Open Scope nat_scope.

Definition hR (q : Q) (r l : side) : Q * tape := r {{q}}> l.
Definition hL (q : Q) (r l : side) : Q * tape := r <{{q}} l.

Lemma strong_ind (P : nat -> Prop)
    (Hstep : forall n, (forall m, m < n -> P m) -> P n) : forall n, P n.
Proof.
  assert (H : forall n m, m < n -> P m).
  { induction n as [|n IH]; intros m Hm; [lia |].
    apply Hstep. intros k Hk. apply IH. lia. }
  intros n. apply (H (S n) n). lia.
Qed.

Lemma even_or_odd_decomp (n : nat) :
  (exists m, n = 2 * m) \/ (exists m, n = 2 * m + 1).
Proof.
  induction n as [|n [[m ->] | [m ->]]].
  - left; exists 0; lia.
  - right; exists m; lia.
  - left; exists (S m); lia.
Qed.

Lemma mod3_cases (n : nat) : n mod 3 = 0 \/ n mod 3 = 1 \/ n mod 3 = 2.
Proof.
  pose proof (Nat.mod_upper_bound n 3 ltac:(lia)). lia.
Qed.

(* ---- 3.1 Basic List & Stream Helpers ---- *)

Fixpoint ones (k : nat) : list Sym :=
  match k with
  | O => []
  | S k' => S1 :: ones k'
  end.

Definition w01 (n : nat) : list Sym := S0 :: ones n.
Definition pmWord (k : nat) : list Sym := S0 :: (ones (2 * (k + 1)) ++ [S0; S1]).
Definition hmWord (k : nat) : list Sym := ones (2 * (k + 1)) ++ [S0; S1].

Lemma ones_zero : ones 0 = [].
Proof. reflexivity. Qed.

Lemma ones_succ (k : nat) : ones (S k) = S1 :: ones k.
Proof. reflexivity. Qed.

Lemma ones_add (a b : nat) : ones (a + b) = ones a ++ ones b.
Proof.
  induction a as [|a IH]; simpl; [reflexivity | rewrite IH; reflexivity].
Qed.

Lemma ones_append_add (a b : nat) (s : side) :
  ones (a + b) *> s = ones a *> (ones b *> s).
Proof. rewrite ones_add, app_str. reflexivity. Qed.

Lemma w01_add (a b : nat) (s : side) :
  w01 (a + b) *> s = (S0 :: ones a) *> (ones b *> s).
Proof. unfold w01. rewrite ones_add. cbn [Str_app]. rewrite app_str. reflexivity. Qed.

Lemma ones_prepend_w01 (a b : nat) (s : side) :
  [S0; S1] *> (ones a *> (ones b *> s)) = w01 (1 + a + b) *> s.
Proof.
  rewrite <- ones_append_add.
  change ([S0; S1] *> (ones (a + b) *> s)) with (S0 >> (ones 1 *> (ones (a + b) *> s))).
  rewrite <- ones_append_add, Nat.add_assoc. reflexivity.
Qed.

Lemma w01_merge_tail (a b c : nat) (s : side) :
  [S0; S1] *> (ones a *> (ones b *> (w01 c *> s))) = w01 (1 + a + b) *> (w01 c *> s).
Proof. apply ones_prepend_w01. Qed.

Lemma w01_2_eq_wT : w01 2 = wT.
Proof. reflexivity. Qed.

(* ---- 3.2 Universal 8-Constructor Weight System (WTok) ---- *)

Inductive WTok : Type :=
  | W_z
  | W_pm (k : nat)
  | W_hm (k : nat)
  | W_z1
  | W_b0
  | W_b1
  | W_p01
  | W_p11.

Definition tokBits (t : WTok) : list Sym :=
  match t with
  | W_z => wZ
  | W_pm k => pmWord k
  | W_hm k => hmWord k
  | W_z1 => [S0; S0; S1; S1]
  | W_b0 => [S0]
  | W_b1 => [S1]
  | W_p01 => [S0; S1]
  | W_p11 => [S1; S1]
  end.

Definition tokWt (t : WTok) : nat :=
  match t with
  | W_z => 0
  | W_pm k => 3 * (k + 1)
  | W_hm k => 3 * (k + 1) + 4
  | W_z1 => 4
  | W_b0 => 4
  | W_b1 => 5
  | W_p01 => 8
  | W_p11 => 8
  end.

Fixpoint encToks (ts : list WTok) : side :=
  match ts with
  | [] => const S0
  | t :: rest => tokBits t *> encToks rest
  end.

Fixpoint wt (ts : list WTok) : nat :=
  match ts with
  | [] => 0
  | t :: rest => tokWt t + wt rest
  end.

Fixpoint repZ (a : nat) (ts : list WTok) : list WTok :=
  match a with
  | O => ts
  | S a' => W_z :: repZ a' ts
  end.

Lemma encToks_z_pow (a : nat) (ts : list WTok) :
  encToks (repZ a ts) = (wZ ^^ a) *> encToks ts.
Proof.
  induction a as [|a IH]; [reflexivity |].
  cbn [repZ encToks tokBits]. rewrite IH, <- str_lpow_S.
  replace (a + 1) with (S a) by lia. reflexivity.
Qed.

Lemma wt_z_pow (a : nat) (ts : list WTok) :
  wt (repZ a ts) = wt ts.
Proof.
  induction a as [|a IH]; [reflexivity | cbn [repZ wt tokWt]; exact IH].
Qed.

Lemma encToks_z_pow_nil (a : nat) :
  encToks (repZ a []) = (wZ ^^ a) *> const S0.
Proof. exact (encToks_z_pow a []). Qed.

Lemma wt_z_pow_nil (a : nat) :
  wt (repZ a []) = 0.
Proof. exact (wt_z_pow a []). Qed.

Fixpoint stripZ (ts : list WTok) : nat * list WTok :=
  match ts with
  | W_z :: rest => let '(a, rs) := stripZ rest in (S a, rs)
  | _ => (0, ts)
  end.

Lemma stripZ_spec (ts : list WTok) :
  encToks ts = (wZ ^^ fst (stripZ ts)) *> encToks (snd (stripZ ts)) /\
  wt ts = wt (snd (stripZ ts)) /\
  (forall t rest, snd (stripZ ts) = t :: rest -> t <> W_z).
Proof.
  induction ts as [|t rest IH].
  - repeat split; [intros t' r' H; discriminate H].
  - destruct t; try (repeat split; intros t' r' H Hc; injection H as <- <-; discriminate Hc).
    cbn [stripZ]. destruct (stripZ rest) as [a rs] eqn:Hs.
    cbn [fst snd] in IH |- *. destruct IH as [He [Hw Hnz]].
    repeat split.
    + cbn [encToks tokBits]. rewrite He, <- str_lpow_S.
      replace (a + 1) with (S a) by lia. reflexivity.
    + cbn [wt tokWt]. exact Hw.
    + exact Hnz.
Qed.

(* ---- 3.3 Budgets & Unified Exit Specification (GoodExit, Exits) ---- *)

Definition bud01 (n : nat) : nat :=
  match n mod 3 with
  | 0 => 4
  | 1 => 3
  | _ => 0
  end.

Definition bud13 (k : nat) : nat :=
  match k mod 3 with
  | 0 => 7
  | 1 => 4
  | _ => 8
  end.

Definition bud2 (k : nat) : nat := 8 + bud01 k.

Definition budRet1 (k : nat) : nat :=
  match k with
  | 0 => 0
  | 1 => 4
  | 2 => 3
  | _ =>
    match k mod 3 with
    | 0 => 1
    | 1 => 4
    | _ => 3
    end
  end.

Inductive Tag2 : Type := T2_lt | T2_pm | T2_st | T2_any.
Inductive Tag3 : Type := T3_lt | T3_st | T3_any.
Inductive Tag4 : Type := T4_lt | T4_any.

Definition rank2 (t : Tag2) : nat :=
  match t with T2_lt => 0 | T2_pm => 1 | T2_st => 2 | T2_any => 3 end.

Definition rank3 (t : Tag3) : nat :=
  match t with T3_lt => 0 | T3_st => 1 | T3_any => 2 end.

Definition rank4 (t : Tag4) : nat :=
  match t with T4_lt => 0 | T4_any => 1 end.

Definition joinPM (t : Tag2) : Tag2 :=
  match t with T2_lt => T2_pm | T2_pm => T2_pm | T2_st => T2_st | T2_any => T2_any end.

Definition toTag3 (t : Tag2) : Tag3 :=
  match t with T2_lt => T3_lt | T2_pm => T3_st | T2_st => T3_st | T2_any => T3_any end.

Definition SafeTailPM (B : nat) (l : side) : Prop :=
  (exists ts : list WTok, l = encToks ts /\ wt ts + 1 <= B) \/
  (exists (a j : nat) (ts : list WTok), l = (wZ ^^ a) *> (pmWord j *> encToks ts) /\ 3 * (j + 1) + wt ts <= B).

Definition SafeTail (B : nat) (l : side) : Prop :=
  SafeTailPM B l \/
  (exists (a : nat) (ts : list WTok), l = (wZ ^^ a) *> ([S0; S0] *> encToks ts) /\ 8 + wt ts <= B) \/
  (exists (a : nat) (ts : list WTok), l = (wZ ^^ a) *> ([S0; S1] *> encToks ts) /\ 8 + wt ts <= B) \/
  (exists (a : nat) (ts : list WTok), l = (wZ ^^ a) *> ([S0; S1; S1] *> encToks ts) /\ 12 + wt ts <= B).

Definition Sat2 (B : nat) (t : Tag2) (l : side) : Prop :=
  match t with
  | T2_lt => exists ts : list WTok, l = encToks ts /\ wt ts + 1 <= B
  | T2_pm => SafeTailPM B l
  | T2_st => SafeTail B l
  | T2_any => exists ts : list WTok, l = encToks ts /\ wt ts <= B
  end.

Definition Sat3 (B : nat) (t : Tag3) (l : side) : Prop :=
  match t with
  | T3_lt => exists ts : list WTok, l = S1 >> encToks ts /\ 4 + wt ts + 1 <= B
  | T3_st => exists l', l = S1 >> l' /\ 4 <= B /\ SafeTail (B - 4) l'
  | T3_any => exists ts : list WTok, l = S1 >> encToks ts /\ 4 + wt ts <= B
  end.

Definition Sat4 (B : nat) (t : Tag4) (l : side) : Prop :=
  match t with
  | T4_lt => exists (j : nat) (ts : list WTok), l = ones (2 * j) *> ([S0; S1] *> encToks ts) /\ 3 * (j + 1) + wt ts + 1 <= B
  | T4_any => exists (j : nat) (ts : list WTok), l = ones (2 * j) *> ([S0; S1] *> encToks ts) /\ 3 * (j + 1) + wt ts <= B
  end.

Definition Sat5 (B : nat) (l : side) : Prop :=
  exists (j : nat) (ts : list WTok), l = ones (2 * j + 1) *> ([S0; S1] *> encToks ts) /\ 3 * j + 6 + wt ts + 1 <= B.

Definition GoodExit (B : nat) (t2 : Tag2) (t3 : Tag3) (t4 : Tag4) (qL : Q) (l : side) : Prop :=
  (qL = C /\ Sat2 B t2 l) \/
  (qL = D /\ Sat3 B t3 l) \/
  (qL = E /\ Sat4 B t4 l) \/
  (qL = F /\ Sat5 B l).

Definition Exits (B : nat) (t2 : Tag2) (t3 : Tag3) (t4 : Tag4) (c : Q * tape) (r : side) : Prop :=
  halts tm766 c \/
  exists qL l', c -->* hL qL r l' /\ GoodExit B t2 t3 t4 qL l'.

(* ---- 3.4 Monotonicity & Composition Lemmas ---- *)

Lemma safeTailPM_to_toks (B : nat) (l : side) :
  SafeTailPM B l -> exists ts, l = encToks ts /\ wt ts <= B.
Proof.
  intros [[ts [-> Hw]] | [a [j [ts [-> Hw]]]]].
  - exists ts. split; [reflexivity | lia].
  - exists (repZ a (W_pm j :: ts)). split.
    + rewrite encToks_z_pow. reflexivity.
    + rewrite wt_z_pow. cbn [wt tokWt]. exact Hw.
Qed.

Lemma safeTail_to_toks (B : nat) (l : side) :
  SafeTail B l -> exists ts, l = encToks ts /\ wt ts <= B.
Proof.
  intros [Hpm | [[a [ts [-> Hw]]] | [[a [ts [-> Hw]]] | [a [ts [-> Hw]]]]]].
  - exact (safeTailPM_to_toks B l Hpm).
  - exists (repZ a (W_b0 :: W_b0 :: ts)). split.
    + rewrite encToks_z_pow. reflexivity.
    + rewrite wt_z_pow. cbn [wt tokWt]. lia.
  - exists (repZ a (W_p01 :: ts)). split.
    + rewrite encToks_z_pow. reflexivity.
    + rewrite wt_z_pow. cbn [wt tokWt]. exact Hw.
  - exists (repZ a (W_b0 :: W_p11 :: ts)). split.
    + rewrite encToks_z_pow. reflexivity.
    + rewrite wt_z_pow. cbn [wt tokWt]. lia.
Qed.

Lemma safeTailPM_mono (B1 B2 : nat) (HB : B1 <= B2) (l : side) :
  SafeTailPM B1 l -> SafeTailPM B2 l.
Proof.
  intros [[ts [-> Hw]] | [a [j [ts [-> Hw]]]]].
  - left. exists ts. split; [reflexivity | lia].
  - right. exists a, j, ts. split; [reflexivity | lia].
Qed.

Lemma safeTail_mono (B1 B2 : nat) (HB : B1 <= B2) (l : side) :
  SafeTail B1 l -> SafeTail B2 l.
Proof.
  intros [Hpm | [[a [ts [-> Hw]]] | [[a [ts [-> Hw]]] | [a [ts [-> Hw]]]]]].
  - left. exact (safeTailPM_mono B1 B2 HB l Hpm).
  - right; left. exists a, ts. split; [reflexivity | lia].
  - right; right; left. exists a, ts. split; [reflexivity | lia].
  - right; right; right. exists a, ts. split; [reflexivity | lia].
Qed.

Lemma safeTailPM_prepend_z (B : nat) (l : side) :
  SafeTailPM B l -> SafeTailPM B (wZ *> l).
Proof.
  intros [[ts [-> Hw]] | [a [j [ts [-> Hw]]]]].
  - left. exists (W_z :: ts). split; [reflexivity | cbn [wt tokWt]; lia].
  - right. exists (a + 1), j, ts. split; [rewrite str_lpow_S; reflexivity | exact Hw].
Qed.

Lemma safeTail_prepend_z (B : nat) (l : side) :
  SafeTail B l -> SafeTail B (wZ *> l).
Proof.
  intros [Hpm | [[a [ts [-> Hw]]] | [[a [ts [-> Hw]]] | [a [ts [-> Hw]]]]]].
  - left. exact (safeTailPM_prepend_z B l Hpm).
  - right; left. exists (a + 1), ts. split; [rewrite str_lpow_S; reflexivity | exact Hw].
  - right; right; left. exists (a + 1), ts. split; [rewrite str_lpow_S; reflexivity | exact Hw].
  - right; right; right. exists (a + 1), ts. split; [rewrite str_lpow_S; reflexivity | exact Hw].
Qed.

Lemma sat2_mono (B1 B2 : nat) (HB : B1 <= B2) (t1 t2 : Tag2) (Ht : rank2 t1 <= rank2 t2) (l : side) :
  Sat2 B1 t1 l -> Sat2 B2 t2 l.
Proof.
  destruct t1, t2; cbn [rank2] in Ht; try lia; intros H; cbn [Sat2] in H |- *.
  - destruct H as [ts [-> Hw]]. exists ts. split; [reflexivity | lia].
  - destruct H as [ts [-> Hw]]. left. exists ts. split; [reflexivity | lia].
  - destruct H as [ts [-> Hw]]. left; left. exists ts. split; [reflexivity | lia].
  - destruct H as [ts [-> Hw]]. exists ts. split; [reflexivity | lia].
  - exact (safeTailPM_mono B1 B2 HB l H).
  - left. exact (safeTailPM_mono B1 B2 HB l H).
  - destruct (safeTailPM_to_toks B1 l H) as [ts [-> Hw]]. exists ts. split; [reflexivity | lia].
  - exact (safeTail_mono B1 B2 HB l H).
  - destruct (safeTail_to_toks B1 l H) as [ts [-> Hw]]. exists ts. split; [reflexivity | lia].
  - destruct H as [ts [-> Hw]]. exists ts. split; [reflexivity | lia].
Qed.

Lemma sat2_of_lt (B1 B2 : nat) (HB : B1 < B2) (t1 t2 : Tag2) (l : side) :
  Sat2 B1 t1 l -> Sat2 B2 t2 l.
Proof.
  intros H.
  assert (H1 : Sat2 B1 T2_any l) by (apply (sat2_mono B1 B1 (Nat.le_refl _) t1 T2_any); [destruct t1; simpl; lia | exact H]).
  destruct H1 as [ts [-> Hw]].
  apply (sat2_mono B2 B2 (Nat.le_refl _) T2_lt t2); [destruct t2; simpl; lia |].
  exists ts. split; [reflexivity | lia].
Qed.

Lemma sat3_mono (B1 B2 : nat) (HB : B1 <= B2) (t1 t2 : Tag3) (Ht : rank3 t1 <= rank3 t2) (l : side) :
  Sat3 B1 t1 l -> Sat3 B2 t2 l.
Proof.
  destruct t1, t2; cbn [rank3] in Ht; try lia; intros H; cbn [Sat3] in H |- *.
  - destruct H as [ts [-> Hw]]. exists ts. split; [reflexivity | lia].
  - destruct H as [ts [-> Hw]]. exists (encToks ts). split; [reflexivity | split; [lia | left; left; exists ts; split; [reflexivity | lia]]].
  - destruct H as [ts [-> Hw]]. exists ts. split; [reflexivity | lia].
  - destruct H as [l' [-> [H4 Hst]]]. exists l'. split; [reflexivity | split; [lia | exact (safeTail_mono (B1 - 4) (B2 - 4) ltac:(lia) l' Hst)]].
  - destruct H as [l' [-> [H4 Hst]]]. destruct (safeTail_to_toks _ l' Hst) as [ts [-> Hw]]. exists ts. split; [reflexivity | lia].
  - destruct H as [ts [-> Hw]]. exists ts. split; [reflexivity | lia].
Qed.

Lemma sat3_of_lt (B1 B2 : nat) (HB : B1 < B2) (t1 t2 : Tag3) (l : side) :
  Sat3 B1 t1 l -> Sat3 B2 t2 l.
Proof.
  intros H.
  assert (H1 : Sat3 B1 T3_any l) by (apply (sat3_mono B1 B1 (Nat.le_refl _) t1 T3_any); [destruct t1; simpl; lia | exact H]).
  destruct H1 as [ts [-> Hw]].
  apply (sat3_mono B2 B2 (Nat.le_refl _) T3_lt t2); [destruct t2; simpl; lia |].
  exists ts. split; [reflexivity | lia].
Qed.

Lemma sat4_mono (B1 B2 : nat) (HB : B1 <= B2) (t1 t2 : Tag4) (Ht : rank4 t1 <= rank4 t2) (l : side) :
  Sat4 B1 t1 l -> Sat4 B2 t2 l.
Proof.
  destruct t1, t2; cbn [rank4] in Ht; try lia; intros [j [ts [-> Hw]]]; exists j, ts; (split; [reflexivity | lia]).
Qed.

Lemma sat4_of_lt (B1 B2 : nat) (HB : B1 < B2) (t1 t2 : Tag4) (l : side) :
  Sat4 B1 t1 l -> Sat4 B2 t2 l.
Proof.
  intros H.
  assert (H1 : Sat4 B1 T4_any l) by (apply (sat4_mono B1 B1 (Nat.le_refl _) t1 T4_any); [destruct t1; simpl; lia | exact H]).
  destruct H1 as [j [ts [-> Hw]]].
  apply (sat4_mono B2 B2 (Nat.le_refl _) T4_lt t2); [destruct t2; simpl; lia |].
  exists j, ts. split; [reflexivity | lia].
Qed.

Lemma sat5_mono (B1 B2 : nat) (HB : B1 <= B2) (l : side) :
  Sat5 B1 l -> Sat5 B2 l.
Proof. intros [j [ts [-> Hw]]]. exists j, ts. split; [reflexivity | lia]. Qed.

Lemma goodExit_mono (B1 B2 : nat) (HB : B1 <= B2)
    (t2 t2' : Tag2) (H2 : rank2 t2 <= rank2 t2')
    (t3 t3' : Tag3) (H3 : rank3 t3 <= rank3 t3')
    (t4 t4' : Tag4) (H4 : rank4 t4 <= rank4 t4')
    (qL : Q) (l : side) :
  GoodExit B1 t2 t3 t4 qL l -> GoodExit B2 t2' t3' t4' qL l.
Proof.
  intros [[-> Hs] | [[-> Hs] | [[-> Hs] | [-> Hs]]]].
  - left. split; [reflexivity | exact (sat2_mono B1 B2 HB t2 t2' H2 l Hs)].
  - right; left. split; [reflexivity | exact (sat3_mono B1 B2 HB t3 t3' H3 l Hs)].
  - right; right; left. split; [reflexivity | exact (sat4_mono B1 B2 HB t4 t4' H4 l Hs)].
  - right; right; right. split; [reflexivity | exact (sat5_mono B1 B2 HB l Hs)].
Qed.

Lemma goodExit_of_lt (B1 B2 : nat) (HB : B1 < B2)
    (t2 t2' : Tag2) (t3 t3' : Tag3) (t4 t4' : Tag4) (qL : Q) (l : side) :
  GoodExit B1 t2 t3 t4 qL l -> GoodExit B2 t2' t3' t4' qL l.
Proof.
  intros [[-> Hs] | [[-> Hs] | [[-> Hs] | [-> Hs]]]].
  - left. split; [reflexivity | exact (sat2_of_lt B1 B2 HB t2 t2' l Hs)].
  - right; left. split; [reflexivity | exact (sat3_of_lt B1 B2 HB t3 t3' l Hs)].
  - right; right; left. split; [reflexivity | exact (sat4_of_lt B1 B2 HB t4 t4' l Hs)].
  - right; right; right. split; [reflexivity | exact (sat5_mono B1 B2 ltac:(lia) l Hs)].
Qed.

Lemma Exits_of_ev (B : nat) (t2 : Tag2) (t3 : Tag3) (t4 : Tag4) (c1 c2 : Q * tape) (r : side) :
  c1 -->* c2 -> Exits B t2 t3 t4 c2 r -> Exits B t2 t3 t4 c1 r.
Proof.
  intros Hr [Hh | [qL [l' [Hr' Hg]]]].
  - left. exact (evstep_halts _ _ Hr Hh).
  - right. exists qL, l'. split; [exact (ev_trans _ _ _ Hr Hr') | exact Hg].
Qed.

Lemma Exits_of_exit (B : nat) (t2 : Tag2) (t3 : Tag3) (t4 : Tag4) (c : Q * tape) (r l' : side) (qL : Q) :
  c -->* hL qL r l' -> GoodExit B t2 t3 t4 qL l' -> Exits B t2 t3 t4 c r.
Proof. intros Hr Hg. right. exists qL, l'. split; [exact Hr | exact Hg]. Qed.

Lemma Exits_mono (B1 B2 : nat) (HB : B1 <= B2)
    (t2 t2' : Tag2) (H2 : rank2 t2 <= rank2 t2')
    (t3 t3' : Tag3) (H3 : rank3 t3 <= rank3 t3')
    (t4 t4' : Tag4) (H4 : rank4 t4 <= rank4 t4')
    (c : Q * tape) (r : side) :
  Exits B1 t2 t3 t4 c r -> Exits B2 t2' t3' t4' c r.
Proof.
  intros [Hh | [qL [l' [Hr Hg]]]].
  - left. exact Hh.
  - right. exists qL, l'. split; [exact Hr | exact (goodExit_mono B1 B2 HB t2 t2' H2 t3 t3' H3 t4 t4' H4 qL l' Hg)].
Qed.

Class Tag2Le (a b : Tag2) : Prop := tag2_le : rank2 a <= rank2 b.
#[export] Instance tag2_le_refl (a : Tag2) : Tag2Le a a := Nat.le_refl _.
#[export] Instance tag2_le_lt (b : Tag2) : Tag2Le T2_lt b.
Proof. unfold Tag2Le; destruct b; simpl; lia. Qed.
#[export] Instance tag2_le_any (a : Tag2) : Tag2Le a T2_any.
Proof. unfold Tag2Le; destruct a; simpl; lia. Qed.
#[export] Instance tag2_le_pm_st : Tag2Le T2_pm T2_st.
Proof. unfold Tag2Le; simpl; lia. Qed.
#[export] Instance tag2_le_pm_joinPM (a : Tag2) : Tag2Le T2_pm (joinPM a).
Proof. unfold Tag2Le; destruct a; simpl; lia. Qed.
#[export] Instance tag2_le_self_joinPM (a : Tag2) : Tag2Le a (joinPM a).
Proof. unfold Tag2Le; destruct a; simpl; lia. Qed.

Class Tag3Le (a b : Tag3) : Prop := tag3_le : rank3 a <= rank3 b.
#[export] Instance tag3_le_refl (a : Tag3) : Tag3Le a a := Nat.le_refl _.
#[export] Instance tag3_le_lt (b : Tag3) : Tag3Le T3_lt b.
Proof. unfold Tag3Le; destruct b; simpl; lia. Qed.
#[export] Instance tag3_le_any (a : Tag3) : Tag3Le a T3_any.
Proof. unfold Tag3Le; destruct a; simpl; lia. Qed.

Class Tag4Le (a b : Tag4) : Prop := tag4_le : rank4 a <= rank4 b.
#[export] Instance tag4_le_refl (a : Tag4) : Tag4Le a a := Nat.le_refl _.
#[export] Instance tag4_le_lt (b : Tag4) : Tag4Le T4_lt b.
Proof. unfold Tag4Le; destruct b; simpl; lia. Qed.
#[export] Instance tag4_le_any (a : Tag4) : Tag4Le a T4_any.
Proof. unfold Tag4Le; destruct a; simpl; lia. Qed.

Lemma goodExit_mono' (B1 B2 : nat) {t2 t2' : Tag2} {t3 t3' : Tag3} {t4 t4' : Tag4} {qL : Q} {l : side}
    (H : GoodExit B1 t2 t3 t4 qL l) (HB : B1 <= B2)
    {H2 : Tag2Le t2 t2'} {H3 : Tag3Le t3 t3'} {H4 : Tag4Le t4 t4'} :
  GoodExit B2 t2' t3' t4' qL l.
Proof. exact (goodExit_mono B1 B2 HB t2 t2' H2 t3 t3' H3 t4 t4' H4 qL l H). Qed.

Lemma Exits_mono' (B1 B2 : nat) {t2 t2' : Tag2} {t3 t3' : Tag3} {t4 t4' : Tag4} {c : Q * tape} {r : side}
    (H : Exits B1 t2 t3 t4 c r) (HB : B1 <= B2)
    {H2 : Tag2Le t2 t2'} {H3 : Tag3Le t3 t3'} {H4 : Tag4Le t4 t4'} :
  Exits B2 t2' t3' t4' c r.
Proof. exact (Exits_mono B1 B2 HB t2 t2' H2 t3 t3' H3 t4 t4' H4 c r H). Qed.

Lemma Exits_of_lt (B1 B2 : nat) (HB : B1 < B2)
    (t2 t2' : Tag2) (t3 t3' : Tag3) (t4 t4' : Tag4) (c : Q * tape) (r : side) :
  Exits B1 t2 t3 t4 c r -> Exits B2 t2' t3' t4' c r.
Proof.
  intros [Hh | [qL [l' [Hr Hg]]]].
  - left. exact Hh.
  - right. exists qL, l'. split; [exact Hr | exact (goodExit_of_lt B1 B2 HB t2 t2' t3 t3' t4 t4' qL l' Hg)].
Qed.

Lemma Exits_bind' (B1 B2 : nat) (t2 t2' : Tag2) (t3 t3' : Tag3) (t4 t4' : Tag4)
    (c : Q * tape) (r1 r2 : side) :
  Exits B1 t2 t3 t4 c r1 ->
  (forall qL l', GoodExit B1 t2 t3 t4 qL l' -> Exits B2 t2' t3' t4' (hL qL r1 l') r2) ->
  Exits B2 t2' t3' t4' c r2.
Proof.
  intros [Hh | [qL [l' [Hr Hg]]]] Hk.
  - left. exact Hh.
  - exact (Exits_of_ev _ _ _ _ _ _ _ Hr (Hk qL l' Hg)).
Qed.

(* ---- 3.5 Exact TM Macro-Step Lemmas for tm766 ---- *)

Lemma step_m0_z (l r : side) :
  hR A r (wZ *> l) -->* hR A (wT *> r) l.
Proof. exact (step_c_001 l r). Qed.

Lemma step_m0_z_pow (a : nat) (l r : side) :
  hR A r ((wZ ^^ a) *> l) -->* hR A ((wT ^^ a) *> r) l.
Proof. exact (step_c_001_pow a l r). Qed.

Lemma step_m0_nil (r : side) :
  hR A r (const S0) -->* hL C r (wZ *> const S0).
Proof.
  unfold hR, hL, wZ; cbn [Str_app].
  replace (const S0) with (S0 >> S0 >> S0 >> const S0) at 1
    by (rewrite !cons_zero_const0; reflexivity).
  execute.
Qed.

Lemma step_m1_one (l r : side) :
  hR B r (S1 >> l) -->* hR B (S1 >> r) l.
Proof. unfold hR; execute. Qed.

Lemma step_m1_ones (k : nat) : forall (l r : side),
  hR B r (ones k *> l) -->* hR B (ones k *> r) l.
Proof.
  induction k as [|k IH]; intros l r; [apply evstep_refl |].
  cbn [ones Str_app].
  eapply ev_trans; [exact (step_m1_one (ones k *> l) r) |].
  pose proof (IH l (S1 >> r)) as H2.
  assert (Hr : ones k *> (S1 >> r) = S1 >> (ones k *> r)).
  { change (S1 >> r) with (ones 1 *> r).
    rewrite <- ones_append_add, Nat.add_comm. reflexivity. }
  rewrite Hr in H2. exact H2.
Qed.

Lemma step_m1_zero (l r : side) :
  hR B r (S0 >> l) -->* hR C (S1 >> r) l.
Proof. unfold hR; execute. Qed.

Lemma step_m2_zero (l r : side) :
  hR C r (S0 >> l) -->* hL D r (S1 >> l).
Proof. unfold hR, hL; execute. Qed.

Lemma step_m2_one (l r : side) :
  hR C r (S1 >> l) -->* hR A (S0 >> r) l.
Proof. unfold hR; execute. Qed.

Lemma step_m3_zero (l r : side) :
  hR D r (S0 >> l) -->* hR A (S1 >> r) l.
Proof. unfold hR; execute. Qed.

Lemma step_m3_one (l r : side) :
  hR D r (S1 >> l) -->* hL E r (S0 >> l).
Proof. unfold hR, hL; execute. Qed.

Lemma step_m0_zero (l r : side) :
  hR A r (S0 >> l) -->* hR B (S1 >> r) l.
Proof. unfold hR; execute. Qed.

Lemma step_m0_one (l r : side) :
  hR A r (S1 >> l) -->* hR D (S1 >> r) l.
Proof. unfold hR; execute. Qed.

(* 5.2 Ret01(n) transitions *)

Lemma ret01_q5_halts (n : nat) (l r : side) :
  halts tm766 (hL F (w01 n *> r) l).
Proof.
  apply halted_halts. reflexivity.
Qed.

Lemma ret01_0_q2 (l r : side) :
  hL C (w01 0 *> r) l -->* hL D r (S1 >> l).
Proof. unfold hL, w01; cbn [ones Str_app]; execute. Qed.

Lemma ret01_1_q2 (l r : side) :
  hL C (w01 1 *> r) l -->* hL E r ([S0; S1] *> l).
Proof. unfold hL, w01; cbn [ones Str_app]; execute. Qed.

Lemma ret01_2_q2 (l r : side) :
  hL C (w01 2 *> r) l -->* hL C r (wZ *> l).
Proof. unfold hL, w01, wZ; cbn [ones Str_app]; execute. Qed.

Lemma ret01_ge3_q2 (n : nat) (l r : side) :
  hL C (w01 (n + 3) *> r) l -->* hR A (wT *> (w01 n *> r)) l.
Proof.
  replace (n + 3) with (3 + n) by lia.
  rewrite w01_add. unfold hL, hR, wT, w01; cbn [ones Str_app]; execute.
Qed.

Lemma ret01_q3 (n : nat) (l r : side) :
  hL D (w01 n *> r) (S1 >> l) -->* hR D (ones (n + 2) *> r) l.
Proof.
  replace (n + 2) with (2 + n) by lia.
  rewrite ones_append_add. unfold hL, hR, w01; cbn [ones Str_app]; execute.
Qed.

Lemma ret01_0_q4 (l r : side) :
  hL E (w01 0 *> r) l -->* hL F r (S1 >> l).
Proof. unfold hL, w01; cbn [ones Str_app]; execute. Qed.

Lemma ret01_1_q4 (l r : side) :
  hL E (w01 1 *> r) l -->* hL E r ([S1; S1] *> l).
Proof. unfold hL, w01; cbn [ones Str_app]; execute. Qed.

Lemma ret01_2_q4 (l r : side) :
  hL E (w01 2 *> r) l -->* hL C r ([S0; S1; S1] *> l).
Proof. unfold hL, w01; cbn [ones Str_app]; execute. Qed.

Lemma ret01_ge3_q4 (n j : nat) (l r : side) :
  hL E (w01 (n + 3) *> r) (ones (2 * j) *> ([S0; S1] *> l)) -->*
  hR A (w01 (2 * j + 4) *> (w01 n *> r)) l.
Proof.
  replace (n + 3) with (3 + n) by lia. rewrite w01_add.
  assert (H1 : hL E ((S0 :: ones 3) *> (ones n *> r)) (ones (2 * j) *> ([S0; S1] *> l)) -->*
               hR B (ones 3 *> (w01 n *> r)) (ones (2 * j) *> ([S0; S1] *> l))).
  { unfold hL, hR, w01; cbn [ones Str_app]; execute. }
  pose proof (step_m1_ones (2 * j) ([S0; S1] *> l) (ones 3 *> (w01 n *> r))) as H2.
  assert (H3 : hR B (ones (2 * j) *> (ones 3 *> (w01 n *> r))) ([S0; S1] *> l) -->*
               hR A ([S0; S1] *> (ones (2 * j) *> (ones 3 *> (w01 n *> r)))) l).
  { unfold hR; cbn [Str_app]; execute. }
  rewrite w01_merge_tail in H3.
  replace (1 + 2 * j + 3) with (2 * j + 4) in H3 by lia.
  exact (ev_trans _ _ _ (ev_trans _ _ _ H1 H2) H3).
Qed.

(* 5.3 Ret1(k) transitions *)

Lemma ret1_q2 (k : nat) (l r : side) :
  hL C (ones (k + 1) *> r) l -->* hR A (w01 k *> r) l.
Proof.
  replace (k + 1) with (S k) by lia.
  unfold hL, hR, w01; cbn [ones Str_app]; execute.
Qed.

Lemma ret1_1_q3 (l r : side) :
  hL D (ones 1 *> r) (S1 >> l) -->* hL E r ([S0; S1] *> l).
Proof. unfold hL; cbn [ones Str_app]; execute. Qed.

Lemma ret1_2_q3 (l r : side) :
  hL D (ones 2 *> r) (S1 >> l) -->* hL C r (wZ *> l).
Proof. unfold hL, wZ; cbn [ones Str_app]; execute. Qed.

Lemma ret1_ge3_q3 (k : nat) (l r : side) :
  hL D (ones (k + 3) *> r) (S1 >> l) -->* hR A (wT *> (w01 k *> r)) l.
Proof.
  replace (k + 3) with (3 + k) by lia. rewrite ones_append_add.
  unfold hL, hR, wT, w01; cbn [ones Str_app]; execute.
Qed.

Lemma ret1_1_q4 (l r : side) :
  hL E (ones 1 *> r) l -->* hL C r (S0 >> l).
Proof. unfold hL; cbn [ones Str_app]; execute. Qed.

Lemma ret1_ge2_q4 (k j : nat) (l r : side) :
  hL E (ones (k + 2) *> r) (ones (2 * j) *> ([S0; S1] *> l)) -->*
  hR A (w01 (2 * j + 2) *> (w01 k *> r)) l.
Proof.
  replace (k + 2) with (2 + k) by lia. rewrite ones_append_add.
  assert (H1 : hL E (ones 2 *> (ones k *> r)) (ones (2 * j) *> ([S0; S1] *> l)) -->*
               hR B (ones 1 *> (w01 k *> r)) (ones (2 * j) *> ([S0; S1] *> l))).
  { unfold hL, hR, w01; cbn [ones Str_app]; execute. }
  pose proof (step_m1_ones (2 * j) ([S0; S1] *> l) (ones 1 *> (w01 k *> r))) as H2.
  assert (H3 : hR B (ones (2 * j) *> (ones 1 *> (w01 k *> r))) ([S0; S1] *> l) -->*
               hR A ([S0; S1] *> (ones (2 * j) *> (ones 1 *> (w01 k *> r)))) l).
  { unfold hR; cbn [Str_app]; execute. }
  rewrite w01_merge_tail in H3.
  replace (1 + 2 * j + 1) with (2 * j + 2) in H3 by lia.
  exact (ev_trans _ _ _ (ev_trans _ _ _ H1 H2) H3).
Qed.

Lemma ret1_1_q5 (l r : side) :
  hL F (ones 1 *> r) l -->* hL E r (S1 >> l).
Proof. unfold hL; cbn [ones Str_app]; execute. Qed.

Lemma ret1_2_q5 (l r : side) :
  hL F (ones 2 *> r) l -->* hL C r ([S0; S1] *> l).
Proof. unfold hL; cbn [ones Str_app]; execute. Qed.

Lemma ret1_ge3_q5 (k j : nat) (l r : side) :
  hL F (ones (k + 3) *> r) (ones (2 * j + 1) *> ([S0; S1] *> l)) -->*
  hR A (w01 (2 * j + 4) *> (w01 k *> r)) l.
Proof.
  replace (k + 3) with (3 + k) by lia. rewrite ones_append_add.
  assert (H1 : hL F (ones 3 *> (ones k *> r)) (ones (2 * j + 1) *> ([S0; S1] *> l)) -->*
               hR B (ones 2 *> (w01 k *> r)) (ones (2 * j + 1) *> ([S0; S1] *> l))).
  { unfold hL, hR, w01; cbn [ones Str_app]; execute. }
  pose proof (step_m1_ones (2 * j + 1) ([S0; S1] *> l) (ones 2 *> (w01 k *> r))) as H2.
  assert (H3 : hR B (ones (2 * j + 1) *> (ones 2 *> (w01 k *> r))) ([S0; S1] *> l) -->*
               hR A ([S0; S1] *> (ones (2 * j + 1) *> (ones 2 *> (w01 k *> r)))) l).
  { unfold hR; cbn [Str_app]; execute. }
  rewrite w01_merge_tail in H3.
  replace (1 + (2 * j + 1) + 2) with (2 * j + 4) in H3 by lia.
  exact (ev_trans _ _ _ (ev_trans _ _ _ H1 H2) H3).
Qed.

(* 5.4 M0, M1, M2, M3 token macro-step lemmas *)

Lemma step_m0_pm (m : nat) (l r : side) :
  hR A r (pmWord m *> l) -->* hR A (w01 (2 * m + 4) *> r) l.
Proof.
  unfold pmWord. cbn [Str_app]. rewrite app_str.
  pose proof (step_m0_zero (ones (2 * (m + 1)) *> ([S0; S1] *> l)) r) as H1.
  pose proof (step_m1_ones (2 * (m + 1)) ([S0; S1] *> l) (ones 1 *> r)) as H2.
  assert (H3 : hR B (ones (2 * (m + 1)) *> (ones 1 *> r)) ([S0; S1] *> l) -->*
               hR A ([S0; S1] *> (ones (2 * (m + 1)) *> (ones 1 *> r))) l).
  { unfold hR; cbn [Str_app]; execute. }
  rewrite ones_prepend_w01 in H3.
  replace (1 + 2 * (m + 1) + 1) with (2 * m + 4) in H3 by lia.
  exact (ev_trans _ _ _ (ev_trans _ _ _ H1 H2) H3).
Qed.

Lemma step_m0_hm (m : nat) (l r : side) :
  hR A r (hmWord m *> l) -->* hL C r ([S0; S0] *> (ones (2 * m) *> ([S0; S1] *> l))).
Proof.
  unfold hmWord. replace (2 * (m + 1)) with (2 + 2 * m) by lia.
  rewrite ones_add, <- app_assoc, !app_str.
  unfold hR, hL; cbn [ones Str_app]; execute.
Qed.

Lemma step_m0_z1 (l r : side) :
  hR A r ([S0; S0; S1; S1] *> l) -->* hR D (ones 1 *> (wT *> r)) l.
Proof. unfold hR, wT; cbn [ones Str_app]; execute. Qed.

Lemma step_m0_p01 (l r : side) :
  hR A r ([S0; S1] *> l) -->* hR B (ones 2 *> r) l.
Proof. unfold hR; cbn [ones Str_app]; execute. Qed.

Lemma step_m0_p11 (l r : side) :
  hR A r ([S1; S1] *> l) -->* hL C r ([S0; S0] *> l).
Proof. unfold hR, hL; cbn [Str_app]; execute. Qed.

Lemma step_m0_00 (l r : side) :
  hR A r ([S0; S0] *> l) -->* hR C (ones 2 *> r) l.
Proof. unfold hR; cbn [ones Str_app]; execute. Qed.

Lemma step_m0_011 (l r : side) :
  hR A r ([S0; S1; S1] *> l) -->* hR B (ones 3 *> r) l.
Proof. unfold hR; cbn [ones Str_app]; execute. Qed.

Lemma step_m1_1_z (l r : side) :
  hR B (ones 1 *> r) (wZ *> l) -->* hL C r ([S0; S0; S1; S1] *> l).
Proof. unfold hR, hL, wZ; cbn [ones Str_app]; execute. Qed.

Lemma step_m1_ge2_z (k : nat) (l r : side) :
  hR B (ones (k + 2) *> r) (wZ *> l) -->* hR D (ones 1 *> (wT *> (w01 k *> r))) l.
Proof.
  replace (k + 2) with (2 + k) by lia. rewrite ones_append_add.
  unfold hR, wZ, wT, w01; cbn [ones Str_app]; execute.
Qed.

Lemma step_m1_1_z1 (l r : side) :
  hR B (ones 1 *> r) ([S0; S0; S1; S1] *> l) -->* hL C r ([S0; S0; S1; S1; S1] *> l).
Proof. unfold hR, hL; cbn [ones Str_app]; execute. Qed.

Lemma step_m1_2_z1 (l r : side) :
  hR B (ones 2 *> r) ([S0; S0; S1; S1] *> l) -->* hL D r ([S1; S0; S0; S1; S0; S0] *> l).
Proof. unfold hR, hL; cbn [ones Str_app]; execute. Qed.

Lemma step_m1_3_z1 (l r : side) :
  hR B (ones 3 *> r) ([S0; S0; S1; S1] *> l) -->* hL E r ([S0; S1; S0; S0; S1; S0; S0] *> l).
Proof. unfold hR, hL; cbn [ones Str_app]; execute. Qed.

Lemma step_m1_4_z1 (l r : side) :
  hR B (ones 4 *> r) ([S0; S0; S1; S1] *> l) -->* hL C r ([S0; S0; S1; S0; S0; S1; S0; S0] *> l).
Proof. unfold hR, hL; cbn [ones Str_app]; execute. Qed.

Lemma step_m1_ge5_z1 (k : nat) (l r : side) :
  hR B (ones (k + 5) *> r) ([S0; S0; S1; S1] *> l) -->*
  hR C (ones 2 *> (wT *> (wT *> (w01 k *> r)))) l.
Proof.
  replace (k + 5) with (5 + k) by lia. rewrite ones_append_add.
  unfold hR, wT, w01; cbn [ones Str_app]; execute.
Qed.

Lemma step_m1_pm0 (k : nat) (l r : side) :
  hR B (ones (k + 1) *> r) (pmWord 0 *> l) -->* hR D (ones 3 *> (w01 (k + 2) *> r)) l.
Proof.
  replace (k + 1) with (1 + k) by lia. rewrite ones_append_add.
  replace (k + 2) with (2 + k) by lia. rewrite w01_add.
  unfold hR, pmWord; cbn [Nat.add Nat.mul ones app Str_app]; execute.
Qed.

Lemma step_m1_1_pm1 (l r : side) :
  hR B (ones 1 *> r) (pmWord 1 *> l) -->* hL C r ([S0; S0; S1; S0; S0; S1; S0; S1] *> l).
Proof. unfold hR, hL, pmWord; cbn [Nat.add Nat.mul ones app Str_app]; execute. Qed.

Lemma step_m1_ge2_pm1 (k : nat) (l r : side) :
  hR B (ones (k + 2) *> r) (pmWord 1 *> l) -->*
  hR B (ones 2 *> (wT *> (wT *> (w01 k *> r)))) l.
Proof.
  replace (k + 2) with (2 + k) by lia. rewrite ones_append_add.
  unfold hR, pmWord, wT, w01; cbn [Nat.add Nat.mul ones app Str_app]; execute.
Qed.

Lemma step_m1_1_016 (l r : side) :
  hR B (ones 1 *> r) ([S0; S1; S1; S1; S1; S1; S1] *> l) -->*
  hL C r ([S0; S0; S1; S0; S0; S1; S1; S1] *> l).
Proof. unfold hR, hL; cbn [ones Str_app]; execute. Qed.

Lemma step_m1_2_016 (l r : side) :
  hR B (ones 2 *> r) ([S0; S1; S1; S1; S1; S1; S1] *> l) -->*
  hL D r ([S1; S0; S0; S1; S0; S0; S1; S0; S0] *> l).
Proof. unfold hR, hL; cbn [ones Str_app]; execute. Qed.

Lemma step_m1_3_016 (l r : side) :
  hR B (ones 3 *> r) ([S0; S1; S1; S1; S1; S1; S1] *> l) -->*
  hL E r ([S0; S1; S0; S0; S1; S0; S0; S1; S0; S0] *> l).
Proof. unfold hR, hL; cbn [ones Str_app]; execute. Qed.

Lemma step_m1_4_016 (l r : side) :
  hR B (ones 4 *> r) ([S0; S1; S1; S1; S1; S1; S1] *> l) -->*
  hL C r ([S0; S0; S1; S0; S0; S1; S0; S0; S1; S0; S0] *> l).
Proof. unfold hR, hL; cbn [ones Str_app]; execute. Qed.

Lemma step_m1_ge5_016 (k : nat) (l r : side) :
  hR B (ones (k + 5) *> r) ([S0; S1; S1; S1; S1; S1; S1] *> l) -->*
  hR C (ones 2 *> (wT *> (wT *> (wT *> (w01 k *> r))))) l.
Proof.
  replace (k + 5) with (5 + k) by lia. rewrite ones_append_add.
  unfold hR, wT, w01; cbn [ones Str_app]; execute.
Qed.

Lemma step_m1_hm (k m : nat) (l r : side) :
  hR B (ones k *> r) (hmWord m *> l) -->* hR A (w01 (k + 2 * m + 3) *> r) l.
Proof.
  unfold hmWord. rewrite app_str.
  pose proof (step_m1_ones (2 * (m + 1)) ([S0; S1] *> l) (ones k *> r)) as H1.
  assert (H2 : hR B (ones (2 * (m + 1)) *> (ones k *> r)) ([S0; S1] *> l) -->*
               hR A ([S0; S1] *> (ones (2 * (m + 1)) *> (ones k *> r))) l).
  { unfold hR; cbn [Str_app]; execute. }
  rewrite ones_prepend_w01 in H2.
  replace (1 + 2 * (m + 1) + k) with (k + 2 * m + 3) in H2 by lia.
  exact (ev_trans _ _ _ H1 H2).
Qed.

Lemma step_m1_p01 (k : nat) (l r : side) :
  hR B (ones k *> r) ([S0; S1] *> l) -->* hR A (w01 (k + 1) *> r) l.
Proof.
  assert (H1 : hR B (ones k *> r) ([S0; S1] *> l) -->*
               hR A ([S0; S1] *> (ones 0 *> (ones k *> r))) l).
  { unfold hR; cbn [ones Str_app]; execute. }
  rewrite ones_prepend_w01 in H1.
  replace (1 + 0 + k) with (k + 1) in H1 by lia.
  exact H1.
Qed.

(* M3(k) concrete lemmas *)

Lemma step_m3_z (k : nat) (l r : side) :
  hR D (ones k *> r) (wZ *> l) -->* hR B (ones (k + 3) *> r) l.
Proof.
  replace (k + 3) with (3 + k) by lia. rewrite ones_append_add.
  unfold hR, wZ; cbn [ones Str_app]; execute.
Qed.

Lemma step_m3_z1 (k : nat) (l r : side) :
  hR D (ones k *> r) ([S0; S0; S1; S1] *> l) -->* hR B (ones (k + 4) *> r) l.
Proof.
  replace (k + 4) with (4 + k) by lia. rewrite ones_append_add.
  unfold hR; cbn [ones Str_app]; execute.
Qed.

Lemma step_m3_1_pm0 (l r : side) :
  hR D (ones 1 *> r) (pmWord 0 *> l) -->* hL E r ([S0; S1; S0; S0; S1; S1] *> l).
Proof. unfold hR, hL, pmWord; cbn [Nat.add Nat.mul ones app Str_app]; execute. Qed.

Lemma step_m3_2_pm0 (l r : side) :
  hR D (ones 2 *> r) (pmWord 0 *> l) -->* hL C r ([S0; S0; S1; S0; S0; S1; S1] *> l).
Proof. unfold hR, hL, pmWord; cbn [Nat.add Nat.mul ones app Str_app]; execute. Qed.

Lemma step_m3_ge3_pm0 (k : nat) (l r : side) :
  hR D (ones (k + 3) *> r) (pmWord 0 *> l) -->*
  hR D (ones 1 *> (wT *> (wT *> (w01 k *> r)))) l.
Proof.
  replace (k + 3) with (3 + k) by lia. rewrite ones_append_add.
  unfold hR, pmWord, wT, w01; cbn [Nat.add Nat.mul ones app Str_app]; execute.
Qed.

Lemma step_m3_pm1 (k : nat) (l r : side) :
  hR D (ones (k + 1) *> r) (pmWord 1 *> l) -->*
  hR D (ones 3 *> (wT *> (w01 (k + 1) *> r))) l.
Proof.
  replace (k + 1) with (1 + k) by lia. rewrite ones_append_add, w01_add.
  unfold hR, pmWord, wT; cbn [Nat.add Nat.mul ones app Str_app]; execute.
Qed.

Lemma step_m3_1_016 (l r : side) :
  hR D (ones 1 *> r) ([S0; S1; S1; S1; S1; S1; S1] *> l) -->*
  hL E r ([S0; S1; S0; S0; S1; S0; S0; S1] *> l).
Proof. unfold hR, hL; cbn [ones Str_app]; execute. Qed.

Lemma step_m3_2_016 (l r : side) :
  hR D (ones 2 *> r) ([S0; S1; S1; S1; S1; S1; S1] *> l) -->*
  hL C r ([S0; S0; S1; S0; S0; S1; S0; S0; S1] *> l).
Proof. unfold hR, hL; cbn [ones Str_app]; execute. Qed.

Lemma step_m3_ge3_016 (k : nat) (l r : side) :
  hR D (ones (k + 3) *> r) ([S0; S1; S1; S1; S1; S1; S1] *> l) -->*
  hR A (wT *> (wT *> (wT *> (w01 k *> r)))) l.
Proof.
  replace (k + 3) with (3 + k) by lia. rewrite ones_append_add.
  unfold hR, wT, w01; cbn [ones Str_app]; execute.
Qed.

Lemma step_m3_p01 (k : nat) (l r : side) :
  hR D (ones k *> r) ([S0; S1] *> l) -->* hR D (ones (k + 2) *> r) l.
Proof.
  replace (k + 2) with (2 + k) by lia. rewrite ones_append_add.
  unfold hR; cbn [ones Str_app]; execute.
Qed.

Lemma step_m3_1_11 (l r : side) :
  hR D (ones 1 *> r) ([S1; S1] *> l) -->* hL C r (wZ *> l).
Proof. unfold hR, hL, wZ; cbn [ones Str_app]; execute. Qed.

Lemma step_m3_ge2_11 (k : nat) (l r : side) :
  hR D (ones (k + 2) *> r) ([S1; S1] *> l) -->* hR A (wT *> (w01 k *> r)) l.
Proof.
  replace (k + 2) with (2 + k) by lia. rewrite ones_append_add.
  unfold hR, wT, w01; cbn [ones Str_app]; execute.
Qed.

Lemma step_m3_1_b1 (l r : side) :
  hR D (ones 1 *> r) (S1 >> l) -->* hL C r ([S0; S0] *> l).
Proof. unfold hR, hL; cbn [ones Str_app]; execute. Qed.

Lemma step_m3_ge2_b1 (k : nat) (l r : side) :
  hR D (ones (k + 2) *> r) (S1 >> l) -->* hR C (ones 2 *> (w01 k *> r)) l.
Proof.
  replace (k + 2) with (2 + k) by lia. rewrite ones_append_add.
  unfold hR, w01; cbn [ones Str_app]; execute.
Qed.

(* 5.5 Nil (const S0) lemmas *)

Lemma ret01_2_q2_pow (a : nat) : forall (l r : side),
  hL C ((wT ^^ a) *> r) l -->* hL C r ((wZ ^^ a) *> l).
Proof.
  induction a as [|a IH]; intros l r; [apply evstep_refl |].
  replace (S a) with (a + 1) by lia. rewrite str_lpow_S.
  pose proof (ret01_2_q2 l ((wT ^^ a) *> r)) as H1.
  pose proof (IH (wZ *> l) r) as H2.
  rewrite <- str_lpow_comm, <- str_lpow_S in H2.
  exact (ev_trans _ _ _ H1 H2).
Qed.

Lemma bud01_add3 (n : nat) : bud01 (n + 3) = bud01 n.
Proof. unfold bud01. rewrite Nat.Div0.add_mod. simpl (3 mod 3). rewrite Nat.add_0_r, Nat.Div0.mod_mod. reflexivity. Qed.

Lemma bud01_of_mod0 (n : nat) : n mod 3 = 0 -> bud01 n = 4.
Proof. unfold bud01; intros ->; reflexivity. Qed.

Lemma bud01_of_mod1 (n : nat) : n mod 3 = 1 -> bud01 n = 3.
Proof. unfold bud01; intros ->; reflexivity. Qed.

Lemma bud01_of_mod2 (n : nat) : n mod 3 = 2 -> bud01 n = 0.
Proof. unfold bud01; intros ->; reflexivity. Qed.

Lemma bud01_le4 (n : nat) : bud01 n <= 4.
Proof.
  destruct (mod3_cases n) as [H | [H | H]]; unfold bud01; rewrite H; lia.
Qed.

Lemma bud13_of_mod0 (k : nat) : k mod 3 = 0 -> bud13 k = 7.
Proof. unfold bud13; intros ->; reflexivity. Qed.

Lemma bud13_of_mod1 (k : nat) : k mod 3 = 1 -> bud13 k = 4.
Proof. unfold bud13; intros ->; reflexivity. Qed.

Lemma bud13_of_mod2 (k : nat) : k mod 3 = 2 -> bud13 k = 8.
Proof. unfold bud13; intros ->; reflexivity. Qed.

Lemma bud13_bounds (k : nat) : 4 <= bud13 k /\ bud13 k <= 8.
Proof.
  destruct (mod3_cases k) as [H | [H | H]]; unfold bud13; rewrite H; lia.
Qed.

Lemma budRet1_le4 (k : nat) : budRet1 k <= 4.
Proof.
  destruct k as [|[|[|k']]]; try (simpl; lia).
  unfold budRet1. destruct (mod3_cases (S (S (S k')))) as [H | [H | H]]; rewrite H; lia.
Qed.

Lemma budRet1_eq_of_ge3 (k : nat) : 3 <= k ->
  budRet1 k = match k mod 3 with 0 => 1 | 1 => 4 | _ => 3 end.
Proof.
  destruct k as [|[|[|k']]]; intro H; try lia; reflexivity.
Qed.

Lemma step_ret01_q2_default : forall (n c : nat) (r : side),
  Exits (bud01 n) T2_any T3_any T4_any (hL C (w01 n *> r) ((wZ ^^ c) *> const S0)) r.
Proof.
  refine (strong_ind _ _). intros n IH c r.
  destruct n as [|[|[|n']]].
  - eapply Exits_of_exit; [exact (ret01_0_q2 _ r) |].
    right; left. split; [reflexivity |].
    exists (repZ c []). split; [rewrite encToks_z_pow_nil; reflexivity | rewrite wt_z_pow_nil; unfold bud01; cbn; lia].
  - eapply Exits_of_exit; [exact (ret01_1_q2 _ r) |].
    right; right; left. split; [reflexivity |].
    exists 0, (repZ c []). split; [rewrite encToks_z_pow_nil; reflexivity | rewrite wt_z_pow_nil; unfold bud01; cbn; lia].
  - eapply Exits_of_exit; [exact (ret01_2_q2 _ r) |].
    left. split; [reflexivity |].
    exists (repZ (c + 1) []). split; [rewrite encToks_z_pow_nil, str_lpow_S; reflexivity | rewrite wt_z_pow_nil; unfold bud01; cbn; lia].
  - replace (S (S (S n'))) with (n' + 3) by lia.
    pose proof (ret01_ge3_q2 n' ((wZ ^^ c) *> const S0) r) as H1.
    pose proof (step_m0_z_pow c (const S0) (wT *> (w01 n' *> r))) as H2.
    rewrite <- str_lpow_comm, <- str_lpow_S in H2.
    pose proof (step_m0_nil ((wT ^^ (c + 1)) *> (w01 n' *> r))) as H3.
    pose proof (ret01_2_q2_pow (c + 1) (wZ *> const S0) (w01 n' *> r)) as H4.
    rewrite <- str_lpow_comm, <- str_lpow_S in H4.
    replace (c + 1 + 1) with (c + 2) in H4 by lia.
    pose proof (IH n' ltac:(lia) (c + 2) r) as Hih.
    rewrite bud01_add3.
    exact (Exits_of_ev _ _ _ _ _ _ _ (ev_trans _ _ _ (ev_trans _ _ _ (ev_trans _ _ _ H1 H2) H3) H4) Hih).
Qed.

Lemma exits_m2_default (k : nat) (Hk : 1 <= k) (r : side) :
  Exits (bud2 k) T2_lt T3_lt T4_lt (hR C (ones k *> r) (const S0)) r.
Proof.
  assert (Hs : hR C (ones k *> r) (const S0) -->* hL D (ones k *> r) (S1 >> const S0)).
  { rewrite <- cons_zero_const0 at 1. exact (step_m2_zero (const S0) (ones k *> r)). }
  destruct k as [|[|[|k']]]; [lia | | |].
  - eapply Exits_of_exit; [exact (ev_trans _ _ _ Hs (ret1_1_q3 (const S0) r)) |].
    right; right; left. split; [reflexivity |]. exists 0, (@nil WTok). split; [reflexivity | unfold bud2, bud01; cbn; lia].
  - eapply Exits_of_exit; [exact (ev_trans _ _ _ Hs (ret1_2_q3 (const S0) r)) |].
    left. split; [reflexivity |]. exists [W_z]. split; [reflexivity | unfold bud2, bud01; cbn; lia].
  - replace (S (S (S k'))) with (k' + 3) in Hs |- * by lia.
    pose proof (ret1_ge3_q3 k' (const S0) r) as H1.
    pose proof (step_m0_nil (wT *> (w01 k' *> r))) as H2.
    pose proof (ret01_2_q2 (wZ *> const S0) (w01 k' *> r)) as H3.
    change (wZ *> (wZ *> const S0)) with ((wZ ^^ 2) *> const S0) in H3.
    pose proof (step_ret01_q2_default k' 2 r) as H4.
    assert (Hlt : bud01 k' < bud2 (k' + 3)) by (unfold bud2; rewrite bud01_add3; lia).
    exact (Exits_of_ev _ _ _ _ _ _ _ (ev_trans _ _ _ (ev_trans _ _ _ (ev_trans _ _ _ Hs H1) H2) H3)
            (Exits_of_lt _ _ Hlt _ _ _ _ _ _ _ _ H4)).
Qed.

Lemma exits_m1_default (k : nat) (Hk : 1 <= k) (r : side) :
  Exits (bud13 k) T2_lt T3_lt T4_lt (hR B (ones k *> r) (const S0)) r.
Proof.
  assert (Hs : hR B (ones k *> r) (const S0) -->* hR C (ones (k + 1) *> r) (const S0)).
  { rewrite <- cons_zero_const0 at 1.
    replace (k + 1) with (S k) by lia. exact (step_m1_zero (const S0) (ones k *> r)). }
  assert (Hs2 : hR C (ones (k + 1) *> r) (const S0) -->* hL D (ones (k + 1) *> r) (S1 >> const S0)).
  { rewrite <- cons_zero_const0 at 1. exact (step_m2_zero (const S0) (ones (k + 1) *> r)). }
  destruct k as [|[|k']]; [lia | |].
  - simpl (1 + 1) in Hs, Hs2.
    eapply Exits_of_exit; [exact (ev_trans _ _ _ (ev_trans _ _ _ Hs Hs2) (ret1_2_q3 (const S0) r)) |].
    left. split; [reflexivity |]. exists [W_z]. split; [reflexivity | unfold bud13; cbn; lia].
  - replace (S (S k')) with (k' + 2) in Hs, Hs2 |- * by lia.
    replace (k' + 2 + 1) with (k' + 3) in Hs, Hs2 by lia.
    pose proof (ret1_ge3_q3 k' (const S0) r) as H1.
    pose proof (step_m0_nil (wT *> (w01 k' *> r))) as H2.
    pose proof (ret01_2_q2 (wZ *> const S0) (w01 k' *> r)) as H3.
    change (wZ *> (wZ *> const S0)) with ((wZ ^^ 2) *> const S0) in H3.
    pose proof (step_ret01_q2_default k' 2 r) as H4.
    assert (Hlt : bud01 k' < bud13 (k' + 2)).
    { unfold bud01, bud13. destruct (mod3_cases k') as [Hm | [Hm | Hm]].
      - rewrite Hm. replace ((k' + 2) mod 3) with 2 by (rewrite Nat.Div0.add_mod, Hm; reflexivity). lia.
      - rewrite Hm. replace ((k' + 2) mod 3) with 0 by (rewrite Nat.Div0.add_mod, Hm; reflexivity). lia.
      - rewrite Hm. replace ((k' + 2) mod 3) with 1 by (rewrite Nat.Div0.add_mod, Hm; reflexivity). lia. }
    exact (Exits_of_ev _ _ _ _ _ _ _
            (ev_trans _ _ _ (ev_trans _ _ _ (ev_trans _ _ _ (ev_trans _ _ _ Hs Hs2) H1) H2) H3)
            (Exits_of_lt _ _ Hlt _ _ _ _ _ _ _ _ H4)).
Qed.

Lemma exits_m3_default (k : nat) (Hk : 1 <= k) (r : side) :
  Exits (bud13 k) T2_lt T3_lt T4_lt (hR D (ones k *> r) (const S0)) r.
Proof.
  assert (Hs : hR D (ones k *> r) (const S0) -->* hR A (ones (k + 1) *> r) (const S0)).
  { rewrite <- cons_zero_const0 at 1.
    replace (k + 1) with (S k) by lia. exact (step_m3_zero (const S0) (ones k *> r)). }
  pose proof (step_m0_nil (ones (k + 1) *> r)) as Hnil.
  pose proof (ret1_q2 k (wZ *> const S0) r) as Hr1.
  pose proof (step_m0_z (const S0) (w01 k *> r)) as Hm0.
  pose proof (step_m0_nil (wT *> (w01 k *> r))) as Hnil2.
  pose proof (ret01_2_q2 (wZ *> const S0) (w01 k *> r)) as Hr2.
  change (wZ *> (wZ *> const S0)) with ((wZ ^^ 2) *> const S0) in Hr2.
  pose proof (step_ret01_q2_default k 2 r) as H4.
  assert (Hlt : bud01 k < bud13 k).
  { unfold bud01, bud13. destruct (mod3_cases k) as [Hm | [Hm | Hm]]; rewrite Hm; lia. }
  exact (Exits_of_ev _ _ _ _ _ _ _
          (ev_trans _ _ _ (ev_trans _ _ _ (ev_trans _ _ _ (ev_trans _ _ _ (ev_trans _ _ _ Hs Hnil) Hr1) Hm0) Hnil2) Hr2)
          (Exits_of_lt _ _ Hlt _ _ _ _ _ _ _ _ H4)).
Qed.

(* 5.6 Extra M2(k) and wZ^a stripping macro lemmas *)

Lemma step_m2_1_z (l r : side) :
  hR C (ones 1 *> r) (wZ *> l) -->* hL E r ([S0; S1; S0; S1] *> l).
Proof. unfold hR, hL, wZ; cbn [ones Str_app]; execute. Qed.

Lemma step_m2_2_z (l r : side) :
  hR C (ones 2 *> r) (wZ *> l) -->* hL C r ([S0; S0; S1; S0; S1] *> l).
Proof. unfold hR, hL, wZ; cbn [ones Str_app]; execute. Qed.

Lemma step_m2_ge3_z (k : nat) (l r : side) :
  hR C (ones (k + 3) *> r) (wZ *> l) -->* hR B (ones 2 *> (wT *> (w01 k *> r))) l.
Proof.
  replace (k + 3) with (3 + k) by lia. rewrite ones_append_add.
  unfold hR, wZ, wT, w01; cbn [ones Str_app]; execute.
Qed.

Lemma step_m2_1_z1 (l r : side) :
  hR C (ones 1 *> r) ([S0; S0; S1; S1] *> l) -->* hL E r ([S0; S1; S0; S1; S1] *> l).
Proof. unfold hR, hL; cbn [ones Str_app]; execute. Qed.

Lemma step_m2_2_z1 (l r : side) :
  hR C (ones 2 *> r) ([S0; S0; S1; S1] *> l) -->* hL C r ([S0; S0; S1; S0; S1; S1] *> l).
Proof. unfold hR, hL; cbn [ones Str_app]; execute. Qed.

Lemma step_m2_ge3_z1 (k : nat) (l r : side) :
  hR C (ones (k + 3) *> r) ([S0; S0; S1; S1] *> l) -->* hR B (ones 3 *> (wT *> (w01 k *> r))) l.
Proof.
  replace (k + 3) with (3 + k) by lia. rewrite ones_append_add.
  unfold hR, wT, w01; cbn [ones Str_app]; execute.
Qed.

Lemma step_m2_hm0 (k : nat) (l r : side) :
  hR C (ones k *> r) (hmWord 0 *> l) -->* hR D (ones 3 *> (w01 k *> r)) l.
Proof. unfold hR, hmWord, w01; cbn [Nat.add Nat.mul ones app Str_app]; execute. Qed.

Lemma step_m3_z2 (k : nat) (l r : side) :
  hR D (ones (k + 1) *> r) ((wZ ^^ 2) *> l) -->* hR D (ones 1 *> (wT *> (w01 (k + 2) *> r))) l.
Proof.
  change ((wZ ^^ 2) *> l) with (wZ *> (wZ *> l)).
  pose proof (step_m3_z (k + 1) (wZ *> l) r) as H1.
  replace (k + 1 + 3) with ((k + 2) + 2) in H1 by lia.
  exact (ev_trans _ _ _ H1 (step_m1_ge2_z (k + 2) l r)).
Qed.

Lemma step_m3_z_even (m : nat) : forall (k : nat) (l r : side),
  hR D (ones (k + 1) *> r) ((wZ ^^ (2 * (m + 1))) *> l) -->*
  hR D (ones 1 *> ((wT ^^ (2 * m + 1)) *> (w01 (k + 2) *> r))) l.
Proof.
  induction m as [|m IH]; intros k l r.
  - simpl (2 * (0 + 1)); simpl (2 * 0 + 1); rewrite lpow_1.
    exact (step_m3_z2 k l r).
  - replace (2 * (S m + 1)) with (2 + 2 * (m + 1)) by lia.
    rewrite (str_lpow_add wZ 2 (2 * (m + 1))).
    pose proof (step_m3_z2 k ((wZ ^^ (2 * (m + 1))) *> l) r) as H1.
    pose proof (IH 0 l (wT *> (w01 (k + 2) *> r))) as H2.
    change (w01 (0 + 2)) with wT in H2.
    rewrite <- str_lpow_comm, <- str_lpow_S, <- str_lpow_comm, <- str_lpow_S in H2.
    replace (2 * m + 1 + 1 + 1) with (2 * S m + 1) in H2 by lia.
    exact (ev_trans _ _ _ H1 H2).
Qed.

Lemma step_m3_z_odd (m k : nat) (l r : side) :
  hR D (ones (k + 1) *> r) ((wZ ^^ (2 * (m + 1) + 1)) *> l) -->*
  hR B (ones 4 *> ((wT ^^ (2 * m + 1)) *> (w01 (k + 2) *> r))) l.
Proof.
  rewrite (str_lpow_add wZ (2 * (m + 1)) 1), lpow_1.
  pose proof (step_m3_z_even m k (wZ *> l) r) as H1.
  pose proof (step_m3_z 1 l ((wT ^^ (2 * m + 1)) *> (w01 (k + 2) *> r))) as H2.
  exact (ev_trans _ _ _ H1 H2).
Qed.

Lemma step_m1_z_odd (m k : nat) (l r : side) :
  hR B (ones (k + 2) *> r) ((wZ ^^ (2 * m + 1)) *> l) -->*
  hR D (ones 1 *> ((wT ^^ (2 * m + 1)) *> (w01 k *> r))) l.
Proof.
  destruct m as [|m'].
  - simpl (2 * 0 + 1); rewrite !lpow_1. exact (step_m1_ge2_z k l r).
  - replace (2 * S m' + 1) with (1 + 2 * (m' + 1)) by lia.
    rewrite (str_lpow_add wZ 1 (2 * (m' + 1))), lpow_1.
    pose proof (step_m1_ge2_z k ((wZ ^^ (2 * (m' + 1))) *> l) r) as H1.
    pose proof (step_m3_z_even m' 0 l (wT *> (w01 k *> r))) as H2.
    change (w01 (0 + 2)) with wT in H2.
    rewrite <- str_lpow_comm, <- str_lpow_S, <- str_lpow_comm, <- str_lpow_S in H2.
    replace (2 * m' + 1 + 1 + 1) with (1 + 2 * (m' + 1)) in H2 by lia.
    exact (ev_trans _ _ _ H1 H2).
Qed.

Lemma step_m1_z_even (m k : nat) (l r : side) :
  hR B (ones (k + 2) *> r) ((wZ ^^ (2 * (m + 1))) *> l) -->*
  hR B (ones 4 *> ((wT ^^ (2 * m + 1)) *> (w01 k *> r))) l.
Proof.
  replace (2 * (m + 1)) with ((2 * m + 1) + 1) by lia.
  rewrite (str_lpow_add wZ (2 * m + 1) 1), lpow_1.
  pose proof (step_m1_z_odd m k (wZ *> l) r) as H1.
  pose proof (step_m3_z 1 l ((wT ^^ (2 * m + 1)) *> (w01 k *> r))) as H2.
  exact (ev_trans _ _ _ H1 H2).
Qed.

(* ---- 3.6 Small Word & Token Helpers ---- *)

Lemma pmWord_ge2_split (m : nat) (l : side) :
  pmWord (m + 2) *> l = [S0; S1; S1; S1; S1; S1; S1] *> (ones (2 * m) *> ([S0; S1] *> l)).
Proof.
  unfold pmWord. replace (2 * (m + 2 + 1)) with (6 + 2 * m) by lia.
  rewrite ones_add. cbn [ones app Str_app]. rewrite !app_str. reflexivity.
Qed.

Lemma hmWord_split (m : nat) (l : side) :
  hmWord m *> l = [S1; S1] *> (ones (2 * m) *> ([S0; S1] *> l)).
Proof.
  unfold hmWord. replace (2 * (m + 1)) with (2 + 2 * m) by lia.
  rewrite ones_add. cbn [ones app Str_app]. rewrite !app_str. reflexivity.
Qed.

Lemma toks_of_ones_2m_01 (m : nat) (ts : list WTok) :
  exists ts', ones (2 * m) *> ([S0; S1] *> encToks ts) = encToks ts' /\
              wt ts' <= (match m with 0 => 8 | _ => 3 * m + 4 end) + wt ts.
Proof.
  destruct m as [|m'].
  - exists (W_p01 :: ts). split; [reflexivity | cbn [wt tokWt]; lia].
  - exists (W_hm m' :: ts). split.
    + cbn [encToks tokBits]. unfold hmWord. rewrite app_str.
      replace (2 * (m' + 1)) with (2 * S m') by lia. reflexivity.
    + cbn [wt tokWt]. lia.
Qed.

Lemma toks_00_ones_2m_01 (m : nat) (ts : list WTok) :
  exists ts', [S0; S0] *> (ones (2 * m) *> ([S0; S1] *> encToks ts)) = encToks ts' /\
              wt ts' <= 3 * m + 4 + wt ts.
Proof.
  destruct m as [|m'].
  - exists (W_b0 :: W_z :: ts). split; [reflexivity | cbn [wt tokWt]; lia].
  - exists (W_b0 :: W_pm m' :: ts). split.
    + cbn [encToks tokBits]. unfold pmWord. cbn [Str_app]. rewrite app_str.
      replace (2 * (m' + 1)) with (2 * S m') by lia. reflexivity.
    + cbn [wt tokWt]. lia.
Qed.

(* ---- 3.7 Master Strong Induction Structure (MasterInv P) ---- *)

Record MasterInv (P : nat) : Prop := mkMasterInv {
  mi_m0 : forall ts r, wt ts <= P -> Exits P T2_any T3_st T4_any (hR A r (encToks ts)) r;
  mi_m0_pm : forall l r, SafeTailPM P l -> Exits P T2_pm T3_lt T4_any (hR A r l) r;
  mi_m0_st : forall l r, SafeTail P l -> Exits P T2_st T3_st T4_any (hR A r l) r;
  mi_m1_1 : forall ts r, wt ts + 4 <= P -> Exits P T2_any T3_lt T4_lt (hR B (ones 1 *> r) (encToks ts)) r;
  mi_m1_r2 : forall k ts r, k mod 3 = 2 -> wt ts + 8 <= P -> Exits P T2_lt T3_st T4_lt (hR B (ones k *> r) (encToks ts)) r;
  mi_m1_r0 : forall k ts r, 1 <= k -> k mod 3 = 0 -> wt ts + 7 <= P -> Exits P T2_lt T3_lt T4_any (hR B (ones k *> r) (encToks ts)) r;
  mi_m1_r1 : forall k ts r, 4 <= k -> k mod 3 = 1 -> wt ts + 4 <= P -> Exits P T2_st T3_lt T4_any (hR B (ones k *> r) (encToks ts)) r;
  mi_m2_2 : forall ts r, wt ts + 8 <= P -> Exits P T2_st T3_lt T4_lt (hR C (ones 2 *> r) (encToks ts)) r;
  mi_m2_any : forall k ts r, 1 <= k -> wt ts + bud2 k <= P -> Exits P T2_any T3_any T4_any (hR C (ones k *> r) (encToks ts)) r;
  mi_m3_r1 : forall k ts r, k mod 3 = 1 -> wt ts + 4 <= P -> Exits P T2_st T3_st T4_any (hR D (ones k *> r) (encToks ts)) r;
  mi_m3_r2 : forall k ts r, k mod 3 = 2 -> wt ts + 8 <= P -> Exits P T2_lt T3_st T4_lt (hR D (ones k *> r) (encToks ts)) r;
  mi_m3_r0 : forall k ts r, 1 <= k -> k mod 3 = 0 -> wt ts + 7 <= P -> Exits P T2_lt T3_lt T4_any (hR D (ones k *> r) (encToks ts)) r;
  mi_m3_4_st : forall l' r, 4 <= P -> SafeTail (P - 4) l' -> Exits P T2_pm T3_lt T4_any (hR D (ones 4 *> r) l') r;
  mi_ret01_any : forall n B qL l r, B + bud01 n <= P -> GoodExit B T2_any T3_any T4_any qL l ->
    Exits P T2_any T3_any T4_any (hL qL (w01 n *> r) l) r;
  mi_ret01_r1 : forall n B qL l r, n mod 3 = 1 -> B + 3 <= P -> GoodExit B T2_any T3_any T4_any qL l ->
    Exits P T2_lt T3_lt T4_any (hL qL (w01 n *> r) l) r;
  mi_ret01_2_t : forall t2 qL l r, GoodExit P t2 T3_st T4_any qL l ->
    Exits P (joinPM t2) T3_lt T4_any (hL qL (w01 2 *> r) l) r;
  mi_ret1_any : forall k B qL l r, 1 <= k -> B + budRet1 k <= P -> GoodExit B T2_any T3_any T4_any qL l ->
    Exits P T2_any T3_any T4_any (hL qL (ones k *> r) l) r
}.

Lemma MasterInv_m1_any (P : nat) (H : MasterInv P) (k : nat) (Hk : 1 <= k)
    (ts : list WTok) (r : side) (Hw : wt ts + bud13 k <= P) :
  Exits P T2_any T3_any T4_any (hR B (ones k *> r) (encToks ts)) r.
Proof.
  destruct (mod3_cases k) as [Hm | [Hm | Hm]].
  - rewrite (bud13_of_mod0 k Hm) in Hw.
    exact (Exits_mono' P P (mi_m1_r0 P H k ts r Hk Hm Hw) (Nat.le_refl _)).
  - rewrite (bud13_of_mod1 k Hm) in Hw.
    destruct k as [|[|k'']]; [lia | |].
    + exact (Exits_mono' P P (mi_m1_1 P H ts r Hw) (Nat.le_refl _)).
    + assert (Hge4 : 4 <= S (S k'')).
      { destruct k'' as [|[|k3]]; try (simpl in Hm; lia); lia. }
      exact (Exits_mono' P P (mi_m1_r1 P H (S (S k'')) ts r Hge4 Hm Hw) (Nat.le_refl _)).
  - rewrite (bud13_of_mod2 k Hm) in Hw.
    exact (Exits_mono' P P (mi_m1_r2 P H k ts r Hm Hw) (Nat.le_refl _)).
Qed.

Lemma MasterInv_m3_any (P : nat) (H : MasterInv P) (k : nat) (Hk : 1 <= k)
    (ts : list WTok) (r : side) (Hw : wt ts + bud13 k <= P) :
  Exits P T2_any T3_any T4_any (hR D (ones k *> r) (encToks ts)) r.
Proof.
  destruct (mod3_cases k) as [Hm | [Hm | Hm]].
  - rewrite (bud13_of_mod0 k Hm) in Hw.
    exact (Exits_mono' P P (mi_m3_r0 P H k ts r Hk Hm Hw) (Nat.le_refl _)).
  - rewrite (bud13_of_mod1 k Hm) in Hw.
    exact (Exits_mono' P P (mi_m3_r1 P H k ts r Hm Hw) (Nat.le_refl _)).
  - rewrite (bud13_of_mod2 k Hm) in Hw.
    exact (Exits_mono' P P (mi_m3_r2 P H k ts r Hm Hw) (Nat.le_refl _)).
Qed.

Lemma MasterInv_ret01_2_t_pow (P : nat) (H : MasterInv P) (a : nat) :
  forall (t2 : Tag2) (qL : Q) (l r : side),
    1 <= a -> GoodExit P t2 T3_st T4_any qL l ->
    Exits P (joinPM t2) T3_lt T4_any (hL qL ((wT ^^ a) *> r) l) r.
Proof.
  induction a as [|a IH]; intros t2 qL l r Ha Hg; [lia |].
  destruct a as [|a'].
  - rewrite lpow_1. exact (mi_ret01_2_t P H t2 qL l r Hg).
  - replace (S (S a')) with (S a' + 1) by lia. rewrite str_lpow_S.
    eapply Exits_bind'; [exact (mi_ret01_2_t P H t2 qL l ((wT ^^ S a') *> r) Hg) |].
    intros qL' l' Hg'.
    assert (Hjp : joinPM (joinPM t2) = joinPM t2) by (destruct t2; reflexivity).
    assert (Hg'' : GoodExit P (joinPM t2) T3_st T4_any qL' l')
      by exact (goodExit_mono' P P Hg' (Nat.le_refl _)).
    pose proof (IH (joinPM t2) qL' l' r ltac:(lia) Hg'') as Hrec.
    rewrite Hjp in Hrec. exact Hrec.
Qed.

(* ========================================================================= *)
(* Part 3B: Mutual Induction Layers 1-7                                      *)
(* ========================================================================= *)

Local Open Scope nat_scope.

Lemma goodExit_to_any (B : nat) (t2 : Tag2) (t3 : Tag3) (t4 : Tag4) (qL : Q) (l : side) :
  GoodExit B t2 t3 t4 qL l -> GoodExit B T2_any T3_any T4_any qL l.
Proof.
  apply goodExit_mono; try lia; [destruct t2 | destruct t3 | destruct t4]; simpl; lia.
Qed.

Lemma wT_pow_2 (r : side) : (wT ^^ 2) *> r = wT *> (wT *> r).
Proof. reflexivity. Qed.

Lemma wT_pow_3 (r : side) : (wT ^^ 3) *> r = wT *> (wT *> (wT *> r)).
Proof. reflexivity. Qed.

Lemma mod3_add_const (x c : nat) : (x + c) mod 3 = (x mod 3 + c mod 3) mod 3.
Proof. apply Nat.Div0.add_mod. Qed.

Ltac mod3_lia :=
  repeat match goal with
  | H : context [?x mod 3] |- _ =>
    match goal with
    | _ : x = 3 * (x / 3) + x mod 3 /\ x mod 3 < 3 |- _ => fail 1
    | _ =>
      assert (x = 3 * (x / 3) + x mod 3 /\ x mod 3 < 3)
        by (split; [apply Nat.div_mod; lia | apply Nat.mod_upper_bound; lia])
    end
  | |- context [?x mod 3] =>
    match goal with
    | _ : x = 3 * (x / 3) + x mod 3 /\ x mod 3 < 3 |- _ => fail 1
    | _ =>
      assert (x = 3 * (x / 3) + x mod 3 /\ x mod 3 < 3)
        by (split; [apply Nat.div_mod; lia | apply Nat.mod_upper_bound; lia])
    end
  end;
  lia.

(* ---- Layer 1: ret01_s_r0, ret01_s_r1, ret01_s_2, ret01_s_2_pow ---- *)

Lemma layer1_ret01_s_r0 (P : nat) (IH : forall P', P' < P -> MasterInv P') :
  forall (n B : nat) (t2 : Tag2) (qL : Q) (l r : side),
    n mod 3 = 0 -> B + 4 <= P -> GoodExit B t2 T3_lt T4_any qL l ->
    Exits P T2_lt (toTag3 t2) T4_lt (hL qL (w01 n *> r) l) r.
Proof.
  refine (strong_ind _ _). intros n ih B t2 qL l r Hmod HB Hg.
  destruct Hg as [[-> Hs2] | [[-> Hs3] | [[-> Hs4] | [-> Hs5]]]].
  - (* qL = C *)
    destruct n as [|[|[|n']]]; [| simpl in Hmod; lia | simpl in Hmod; lia |].
    + eapply Exits_of_exit; [exact (ret01_0_q2 l r) |].
      right; left; split; [reflexivity |].
      destruct t2; cbn [Sat2 Sat3 toTag3] in Hs2 |- *.
      * destruct Hs2 as [ts [-> Hw]]. exists ts. split; [reflexivity | lia].
      * exists l. split; [reflexivity | split; [lia | left; exact (safeTailPM_mono B (P - 4) ltac:(lia) l Hs2)]].
      * exists l. split; [reflexivity | split; [lia | exact (safeTail_mono B (P - 4) ltac:(lia) l Hs2)]].
      * destruct Hs2 as [ts [-> Hw]]. exists ts. split; [reflexivity | lia].
    + replace (S (S (S n'))) with (n' + 3) in Hmod |- * by lia.
      assert (Hm' : n' mod 3 = 0).
      { destruct (mod3_cases n') as [H | [H | H]]; [exact H | mod3_lia | mod3_lia]. }
      pose proof (ret01_ge3_q2 n' l r) as Hstep.
      destruct t2; cbn [Sat2] in Hs2.
      * destruct Hs2 as [ts [-> Hw]].
        pose proof (mi_m0 (B - 1) (IH (B - 1) ltac:(lia)) ts (wT *> (w01 n' *> r)) ltac:(lia)) as Hm0.
        eapply Exits_bind'; [exact (Exits_of_ev _ _ _ _ _ _ _ Hstep Hm0) |].
        intros q1 l1 Hg1.
        eapply Exits_bind'; [exact (mi_ret01_2_t (B - 1) (IH (B - 1) ltac:(lia)) T2_any q1 l1 (w01 n' *> r) Hg1) |].
        intros q2 l2 Hg2.
        exact (ih n' ltac:(lia) B T2_lt q2 l2 r Hm' HB (goodExit_of_lt (B - 1) B ltac:(lia) _ _ _ _ _ _ _ _ Hg2)).
      * pose proof (mi_m0_pm B (IH B ltac:(lia)) l (wT *> (w01 n' *> r)) Hs2) as Hm0.
        eapply Exits_bind'; [exact (Exits_of_ev _ _ _ _ _ _ _ Hstep Hm0) |].
        intros q1 l1 Hg1.
        assert (Hg1' : GoodExit B T2_pm T3_st T4_any q1 l1)
          by exact (goodExit_mono' B B Hg1 (Nat.le_refl _)).
        eapply Exits_bind'; [exact (mi_ret01_2_t B (IH B ltac:(lia)) T2_pm q1 l1 (w01 n' *> r) Hg1') |].
        intros q2 l2 Hg2.
        exact (ih n' ltac:(lia) B T2_pm q2 l2 r Hm' HB Hg2).
      * pose proof (mi_m0_st B (IH B ltac:(lia)) l (wT *> (w01 n' *> r)) Hs2) as Hm0.
        eapply Exits_bind'; [exact (Exits_of_ev _ _ _ _ _ _ _ Hstep Hm0) |].
        intros q1 l1 Hg1.
        eapply Exits_bind'; [exact (mi_ret01_2_t B (IH B ltac:(lia)) T2_st q1 l1 (w01 n' *> r) Hg1) |].
        intros q2 l2 Hg2.
        exact (ih n' ltac:(lia) B T2_st q2 l2 r Hm' HB Hg2).
      * destruct Hs2 as [ts [-> Hw]].
        pose proof (mi_m0 B (IH B ltac:(lia)) ts (wT *> (w01 n' *> r)) Hw) as Hm0.
        eapply Exits_bind'; [exact (Exits_of_ev _ _ _ _ _ _ _ Hstep Hm0) |].
        intros q1 l1 Hg1.
        eapply Exits_bind'; [exact (mi_ret01_2_t B (IH B ltac:(lia)) T2_any q1 l1 (w01 n' *> r) Hg1) |].
        intros q2 l2 Hg2.
        exact (ih n' ltac:(lia) B T2_any q2 l2 r Hm' HB Hg2).
  - (* qL = D *)
    destruct Hs3 as [ts [-> Hw]].
    pose proof (ret01_q3 n (encToks ts) r) as Hstep.
    assert (Hm2 : (n + 2) mod 3 = 2) by mod3_lia.
    pose proof (mi_m3_r2 (P - 1) (IH (P - 1) ltac:(lia)) (n + 2) ts r Hm2 ltac:(lia)) as Hcall.
    exact (Exits_of_ev _ _ _ _ _ _ _ Hstep (Exits_of_lt (P - 1) P ltac:(lia) _ _ _ _ _ _ _ _ Hcall)).
  - (* qL = E *)
    destruct Hs4 as [j [ts [-> Hw]]].
    destruct n as [|[|[|n']]]; [| simpl in Hmod; lia | simpl in Hmod; lia |].
    + eapply Exits_of_exit; [exact (ret01_0_q4 _ r) |].
      right; right; right; split; [reflexivity |].
      exists j, ts. split; [| lia].
      replace (2 * j + 1) with (1 + 2 * j) by lia. rewrite ones_append_add. reflexivity.
    + replace (S (S (S n'))) with (n' + 3) in Hmod |- * by lia.
      assert (Hm' : n' mod 3 = 0).
      { destruct (mod3_cases n') as [H | [H | H]]; [exact H | mod3_lia | mod3_lia]. }
      pose proof (ret01_ge3_q4 n' j (encToks ts) r) as Hstep.
      destruct j as [|j'].
      * pose proof (mi_m0 (B - 3) (IH (B - 3) ltac:(lia)) ts (w01 4 *> (w01 n' *> r)) ltac:(lia)) as Hm0.
        eapply Exits_bind'; [exact (Exits_of_ev _ _ _ _ _ _ _ Hstep Hm0) |].
        intros q1 l1 Hg1.
        eapply Exits_bind'; [exact (mi_ret01_r1 B (IH B ltac:(lia)) 4 (B - 3) q1 l1 (w01 n' *> r) eq_refl ltac:(lia) (goodExit_to_any _ _ _ _ _ _ Hg1)) |].
        intros q2 l2 Hg2.
        exact (Exits_mono' P P (ih n' ltac:(lia) B T2_lt q2 l2 r Hm' HB Hg2) (Nat.le_refl _)).
      * assert (HltB : B - 3 * (S j' + 1) + bud01 (2 * S j' + 4) < B).
        { pose proof (bud01_le4 (2 * S j' + 4)). lia. }
        pose proof (mi_m0 (B - 3 * (S j' + 1)) (IH (B - 3 * (S j' + 1)) ltac:(lia)) ts
          (w01 (2 * S j' + 4) *> (w01 n' *> r)) ltac:(lia)) as Hm0.
        eapply Exits_bind'; [exact (Exits_of_ev _ _ _ _ _ _ _ Hstep Hm0) |].
        intros q1 l1 Hg1.
        eapply Exits_bind'; [exact (mi_ret01_any (B - 3 * (S j' + 1) + bud01 (2 * S j' + 4))
          (IH (B - 3 * (S j' + 1) + bud01 (2 * S j' + 4)) ltac:(lia)) (2 * S j' + 4) (B - 3 * (S j' + 1))
          q1 l1 (w01 n' *> r) (Nat.le_refl _) (goodExit_to_any _ _ _ _ _ _ Hg1)) |].
        intros q2 l2 Hg2.
        exact (Exits_mono' P P (ih n' ltac:(lia) B T2_lt q2 l2 r Hm' HB (goodExit_of_lt _ B HltB _ _ _ _ _ _ _ _ Hg2)) (Nat.le_refl _)).
  - (* qL = F *)
    left. exact (ret01_q5_halts n l r).
Qed.

Lemma layer1_ret01_s_r1 (P : nat) (IH : forall P', P' < P -> MasterInv P') :
  forall (n B : nat) (t2 : Tag2) (qL : Q) (l r : side),
    n mod 3 = 1 -> B + 3 <= P -> GoodExit B t2 T3_lt T4_any qL l ->
    Exits P T2_lt T3_lt T4_any (hL qL (w01 n *> r) l) r.
Proof.
  refine (strong_ind _ _). intros n ih B t2 qL l r Hmod HB Hg.
  destruct Hg as [[-> Hs2] | [[-> Hs3] | [[-> Hs4] | [-> Hs5]]]].
  - assert (Htok : Sat2 B T2_any l)
      by (apply (sat2_mono B B (Nat.le_refl _) t2 T2_any); [destruct t2; simpl; lia | exact Hs2]).
    destruct Htok as [ts [-> Hw]].
    destruct n as [|[|[|n']]]; [simpl in Hmod; lia | | simpl in Hmod; lia |].
    + eapply Exits_of_exit; [exact (ret01_1_q2 _ r) |].
      right; right; left; split; [reflexivity |]. exists 0, ts. split; [reflexivity | lia].
    + replace (S (S (S n'))) with (n' + 3) in Hmod |- * by lia.
      assert (Hm' : n' mod 3 = 1).
      { destruct (mod3_cases n') as [H | [H | H]]; [mod3_lia | exact H | mod3_lia]. }
      pose proof (ret01_ge3_q2 n' (encToks ts) r) as Hstep.
      pose proof (mi_m0 B (IH B ltac:(lia)) ts (wT *> (w01 n' *> r)) Hw) as Hm0.
      eapply Exits_bind'; [exact (Exits_of_ev _ _ _ _ _ _ _ Hstep Hm0) |].
      intros q1 l1 Hg1.
      eapply Exits_bind'; [exact (mi_ret01_2_t B (IH B ltac:(lia)) T2_any q1 l1 (w01 n' *> r) Hg1) |].
      intros q2 l2 Hg2.
      exact (ih n' ltac:(lia) B T2_any q2 l2 r Hm' HB Hg2).
  - destruct Hs3 as [ts [-> Hw]].
    pose proof (ret01_q3 n (encToks ts) r) as Hstep.
    assert (Hm0 : (n + 2) mod 3 = 0) by mod3_lia.
    pose proof (mi_m3_r0 (P - 1) (IH (P - 1) ltac:(lia)) (n + 2) ts r ltac:(lia) Hm0 ltac:(lia)) as Hcall.
    exact (Exits_of_ev _ _ _ _ _ _ _ Hstep (Exits_of_lt (P - 1) P ltac:(lia) _ _ _ _ _ _ _ _ Hcall)).
  - destruct Hs4 as [j [ts [-> Hw]]].
    destruct n as [|[|[|n']]]; [simpl in Hmod; lia | | simpl in Hmod; lia |].
    + eapply Exits_of_exit; [exact (ret01_1_q4 _ r) |].
      right; right; left; split; [reflexivity |].
      exists (j + 1), ts. split; [| lia].
      replace (2 * (j + 1)) with (2 + 2 * j) by lia. rewrite ones_append_add. reflexivity.
    + replace (S (S (S n'))) with (n' + 3) in Hmod |- * by lia.
      assert (Hm' : n' mod 3 = 1).
      { destruct (mod3_cases n') as [H | [H | H]]; [mod3_lia | exact H | mod3_lia]. }
      pose proof (ret01_ge3_q4 n' j (encToks ts) r) as Hstep.
      destruct j as [|j'].
      * pose proof (mi_m0 (B - 3) (IH (B - 3) ltac:(lia)) ts (w01 4 *> (w01 n' *> r)) ltac:(lia)) as Hm0.
        eapply Exits_bind'; [exact (Exits_of_ev _ _ _ _ _ _ _ Hstep Hm0) |].
        intros q1 l1 Hg1.
        eapply Exits_bind'; [exact (mi_ret01_r1 B (IH B ltac:(lia)) 4 (B - 3) q1 l1 (w01 n' *> r) eq_refl ltac:(lia) (goodExit_to_any _ _ _ _ _ _ Hg1)) |].
        intros q2 l2 Hg2.
        exact (ih n' ltac:(lia) B T2_lt q2 l2 r Hm' HB Hg2).
      * assert (HltB : B - 3 * (S j' + 1) + bud01 (2 * S j' + 4) < B).
        { pose proof (bud01_le4 (2 * S j' + 4)). lia. }
        pose proof (mi_m0 (B - 3 * (S j' + 1)) (IH (B - 3 * (S j' + 1)) ltac:(lia)) ts
          (w01 (2 * S j' + 4) *> (w01 n' *> r)) ltac:(lia)) as Hm0.
        eapply Exits_bind'; [exact (Exits_of_ev _ _ _ _ _ _ _ Hstep Hm0) |].
        intros q1 l1 Hg1.
        eapply Exits_bind'; [exact (mi_ret01_any (B - 3 * (S j' + 1) + bud01 (2 * S j' + 4))
          (IH (B - 3 * (S j' + 1) + bud01 (2 * S j' + 4)) ltac:(lia)) (2 * S j' + 4) (B - 3 * (S j' + 1))
          q1 l1 (w01 n' *> r) (Nat.le_refl _) (goodExit_to_any _ _ _ _ _ _ Hg1)) |].
        intros q2 l2 Hg2.
        exact (ih n' ltac:(lia) B T2_lt q2 l2 r Hm' HB (goodExit_of_lt _ B HltB _ _ _ _ _ _ _ _ Hg2)).
  - left. exact (ret01_q5_halts n l r).
Qed.

Lemma layer1_ret01_s_2 (P : nat) (IH : forall P', P' < P -> MasterInv P')
    (t2 : Tag2) (qL : Q) (l r : side) (Hg : GoodExit P t2 T3_lt T4_any qL l) :
  Exits P (joinPM t2) T3_lt T4_lt (hL qL (w01 2 *> r) l) r.
Proof.
  destruct Hg as [[-> Hs2] | [[-> Hs3] | [[-> Hs4] | [-> Hs5]]]].
  - eapply Exits_of_exit; [exact (ret01_2_q2 l r) |].
    left; split; [reflexivity |].
    destruct t2; cbn [Sat2 joinPM] in Hs2 |- *.
    + destruct Hs2 as [ts [-> Hw]]. left. exists (W_z :: ts). split; [reflexivity | cbn [wt tokWt]; lia].
    + exact (safeTailPM_prepend_z P l Hs2).
    + exact (safeTail_prepend_z P l Hs2).
    + destruct Hs2 as [ts [-> Hw]]. exists (W_z :: ts). split; [reflexivity | cbn [wt tokWt]; lia].
  - destruct Hs3 as [ts [-> Hw]].
    pose proof (ret01_q3 2 (encToks ts) r) as Hstep.
    pose proof (mi_m3_r1 (P - 1) (IH (P - 1) ltac:(lia)) 4 ts r eq_refl ltac:(lia)) as Hcall.
    exact (Exits_of_ev _ _ _ _ _ _ _ Hstep (Exits_of_lt (P - 1) P ltac:(lia) _ _ _ _ _ _ _ _ Hcall)).
  - destruct Hs4 as [j [ts [-> Hw]]].
    eapply Exits_of_exit; [exact (ret01_2_q4 _ r) |].
    left; split; [reflexivity |].
    assert (Heq : [S0; S1; S1] *> (ones (2 * j) *> ([S0; S1] *> encToks ts)) = (wZ ^^ 0) *> (pmWord j *> encToks ts)).
    { rewrite lpow_0. unfold pmWord. replace (2 * (j + 1)) with (2 + 2 * j) by lia.
      rewrite ones_add. cbn [ones app Str_app]. rewrite !app_str. reflexivity. }
    assert (Hpm : SafeTailPM P ([S0; S1; S1] *> (ones (2 * j) *> ([S0; S1] *> encToks ts)))).
    { right. exists 0, j, ts. split; [exact Heq | exact Hw]. }
    apply (sat2_mono P P (Nat.le_refl _) T2_pm (joinPM t2)); [destruct t2; simpl; lia | exact Hpm].
  - left. exact (ret01_q5_halts 2 l r).
Qed.

Lemma layer1_ret01_s_2_pow (P : nat) (IH : forall P', P' < P -> MasterInv P') (a : nat) :
  forall (t2 : Tag2) (qL : Q) (l r : side),
    1 <= a -> GoodExit P t2 T3_lt T4_any qL l ->
    Exits P (joinPM t2) T3_lt T4_lt (hL qL ((wT ^^ a) *> r) l) r.
Proof.
  induction a as [|a IH_a]; intros t2 qL l r Ha Hg; [lia |].
  destruct a as [|a'].
  - rewrite lpow_1. exact (layer1_ret01_s_2 P IH t2 qL l r Hg).
  - replace (S (S a')) with (S a' + 1) by lia. rewrite str_lpow_S.
    eapply Exits_bind'; [exact (layer1_ret01_s_2 P IH t2 qL l ((wT ^^ S a') *> r) Hg) |].
    intros q1 l1 Hg1.
    assert (Hjp : joinPM (joinPM t2) = joinPM t2) by (destruct t2; reflexivity).
    assert (Hg1' : GoodExit P (joinPM t2) T3_lt T4_any q1 l1)
      by exact (goodExit_mono' P P Hg1 (Nat.le_refl _)).
    pose proof (IH_a (joinPM t2) q1 l1 r ltac:(lia) Hg1') as Hrec.
    rewrite Hjp in Hrec. exact Hrec.
Qed.

(* ---- Layer 2: M2(k) for k = 1, 2, 3m, 3m+1 ---- *)

Lemma layer2_m2_strict_0 (P : nat) (IH : forall P', P' < P -> MasterInv P')
    (k : nat) (Hk : 1 <= k) (rem : list WTok) (r : side) (Hrem : wt rem + bud01 k < P) :
  Exits P T2_lt T3_lt T4_lt (hR C (ones k *> r) (S0 >> encToks rem)) r.
Proof.
  pose proof (step_m2_zero (encToks rem) (ones k *> r)) as Hs.
  destruct k as [|[|[|k']]]; [lia | | |].
  - eapply Exits_of_exit; [exact (ev_trans _ _ _ Hs (ret1_1_q3 (encToks rem) r)) |].
    right; right; left; split; [reflexivity |]. exists 0, rem. split; [reflexivity | unfold bud01 in Hrem; simpl in Hrem; lia].
  - eapply Exits_of_exit; [exact (ev_trans _ _ _ Hs (ret1_2_q3 (encToks rem) r)) |].
    left; split; [reflexivity |]. exists (W_z :: rem). split; [reflexivity | cbn [wt tokWt]; unfold bud01 in Hrem; simpl in Hrem; lia].
  - replace (S (S (S k'))) with (k' + 3) in Hs, Hrem |- * by lia.
    pose proof (ret1_ge3_q3 k' (encToks rem) r) as H1.
    rewrite bud01_add3 in Hrem.
    pose proof (mi_m0 (wt rem) (IH (wt rem) ltac:(lia)) rem (wT *> (w01 k' *> r)) (Nat.le_refl _)) as Hm0.
    eapply Exits_bind'; [exact (Exits_of_ev _ _ _ _ _ _ _ (ev_trans _ _ _ Hs H1) Hm0) |].
    intros q1 l1 Hg1.
    eapply Exits_bind'; [exact (mi_ret01_2_t (wt rem) (IH (wt rem) ltac:(lia)) T2_any q1 l1 (w01 k' *> r) Hg1) |].
    intros q2 l2 Hg2.
    pose proof (mi_ret01_any _ (IH _ Hrem) k' (wt rem) q2 l2 r (Nat.le_refl _) (goodExit_to_any _ _ _ _ _ _ Hg2)) as Hrk.
    exact (Exits_of_lt _ P Hrem _ _ _ _ _ _ _ _ Hrk).
Qed.

Lemma layer2_m2_strict_1 (P : nat) (IH : forall P', P' < P -> MasterInv P')
    (k : nat) (Hk : 1 <= k) (rem : list WTok) (r : side) (Hrem : wt rem + bud01 k < P) :
  Exits P T2_lt T3_lt T4_lt (hR C (ones k *> r) (S1 >> encToks rem)) r.
Proof.
  pose proof (step_m2_one (encToks rem) (ones k *> r)) as Hs.
  pose proof (mi_m0 (wt rem) (IH (wt rem) ltac:(lia)) rem (w01 k *> r) (Nat.le_refl _)) as Hm0.
  eapply Exits_bind'; [exact (Exits_of_ev _ _ _ _ _ _ _ Hs Hm0) |].
  intros q1 l1 Hg1.
  pose proof (mi_ret01_any _ (IH _ Hrem) k (wt rem) q1 l1 r (Nat.le_refl _) (goodExit_to_any _ _ _ _ _ _ Hg1)) as Hrk.
  exact (Exits_of_lt _ P Hrem _ _ _ _ _ _ _ _ Hrk).
Qed.

Lemma layer2_m2_common_other (P : nat) (IH : forall P', P' < P -> MasterInv P')
    (k : nat) (Hk : 1 <= k) (t : WTok) (ts : list WTok) (r : side)
    (Hne : t <> W_z /\ t <> W_z1) (Hw : tokWt t + wt ts + bud2 k <= P) :
  Exits P T2_lt T3_lt T4_lt (hR C (ones k *> r) (tokBits t *> encToks ts)) r.
Proof.
  unfold bud2 in Hw.
  destruct Hne as [Hne1 Hne2].
  destruct t as [| m | m | | | | |];
    [exfalso; apply Hne1; reflexivity | | | exfalso; apply Hne2; reflexivity | | | |].
  - exact (layer2_m2_strict_0 P IH k Hk (W_hm m :: ts) r ltac:(cbn [wt tokWt] in Hw |- *; lia)).
  - destruct m as [|m'].
    + pose proof (step_m2_hm0 k (encToks ts) r) as Hs.
      cbn [tokWt] in Hw.
      assert (HP1 : wt ts + 7 < P) by lia.
      assert (HP2 : wt ts + 7 + bud01 k < P) by lia.
      pose proof (mi_m3_r0 _ (IH _ HP1) 3 ts (w01 k *> r) ltac:(lia) eq_refl (Nat.le_refl _)) as Hm3.
      eapply Exits_bind'; [exact (Exits_of_ev _ _ _ _ _ _ _ Hs Hm3) |].
      intros q1 l1 Hg1.
      pose proof (mi_ret01_any _ (IH _ HP2) k (wt ts + 7) q1 l1 r (Nat.le_refl _) (goodExit_to_any _ _ _ _ _ _ Hg1)) as Hrk.
      exact (Exits_of_lt _ P HP2 _ _ _ _ _ _ _ _ Hrk).
    + cbn [tokBits].
      assert (Heq1 : hmWord (S m') *> encToks ts = S1 >> encToks (W_b1 :: W_hm m' :: ts)).
      { cbn [encToks tokBits]. unfold hmWord. replace (2 * (S m' + 1)) with (2 + 2 * (m' + 1)) by lia.
        rewrite ones_add. cbn [ones app Str_app]. rewrite !app_str. reflexivity. }
      rewrite Heq1.
      exact (layer2_m2_strict_1 P IH k Hk (W_b1 :: W_hm m' :: ts) r ltac:(cbn [wt tokWt] in Hw |- *; lia)).
  - exact (layer2_m2_strict_0 P IH k Hk ts r ltac:(cbn [tokWt] in Hw; lia)).
  - exact (layer2_m2_strict_1 P IH k Hk ts r ltac:(cbn [tokWt] in Hw; lia)).
  - exact (layer2_m2_strict_0 P IH k Hk (W_b1 :: ts) r ltac:(cbn [wt tokWt] in Hw |- *; lia)).
  - exact (layer2_m2_strict_1 P IH k Hk (W_b1 :: ts) r ltac:(cbn [wt tokWt] in Hw |- *; lia)).
Qed.

Lemma layer2_m2_1 (P : nat) (IH : forall P', P' < P -> MasterInv P')
    (ts : list WTok) (r : side) (Hw : wt ts + 11 <= P) :
  Exits P T2_lt T3_lt T4_any (hR C (ones 1 *> r) (encToks ts)) r.
Proof.
  destruct ts as [|t rest].
  - exact (Exits_mono' (bud2 1) P (exits_m2_default 1 ltac:(lia) r) ltac:(unfold bud2, bud01; simpl in *; lia)).
  - destruct t.
    2, 3, 5, 6, 7, 8:
      match goal with
      | |- context [encToks (?tok :: _)] =>
        exact (Exits_mono' P P (layer2_m2_common_other P IH 1 ltac:(lia) tok rest r ltac:(split; discriminate) ltac:(unfold bud2; rewrite (bud01_of_mod1 1 eq_refl); cbn [wt] in Hw; lia)) (Nat.le_refl _))
      end.
    + eapply Exits_of_exit; [exact (step_m2_1_z (encToks rest) r) |].
      right; right; left; split; [reflexivity |]. exists 0, (W_p01 :: rest). split; [reflexivity | cbn [wt tokWt] in Hw |- *; lia].
    + eapply Exits_of_exit; [exact (step_m2_1_z1 (encToks rest) r) |].
      right; right; left; split; [reflexivity |]. exists 0, (W_b0 :: W_p11 :: rest). split; [reflexivity | cbn [wt tokWt] in Hw |- *; lia].
Qed.

Lemma layer2_m2_2 (P : nat) (IH : forall P', P' < P -> MasterInv P')
    (ts : list WTok) (r : side) (Hw : wt ts + 8 <= P) :
  Exits P T2_st T3_lt T4_lt (hR C (ones 2 *> r) (encToks ts)) r.
Proof.
  destruct ts as [|t rest].
  - exact (Exits_mono' (bud2 2) P (exits_m2_default 2 ltac:(lia) r) ltac:(unfold bud2, bud01; simpl in *; lia)).
  - destruct t.
    2, 3, 5, 6, 7, 8:
      match goal with
      | |- context [encToks (?tok :: _)] =>
        exact (Exits_mono' P P (layer2_m2_common_other P IH 2 ltac:(lia) tok rest r ltac:(split; discriminate) ltac:(unfold bud2; rewrite (bud01_of_mod2 2 eq_refl); cbn [wt] in Hw; lia)) (Nat.le_refl _))
      end.
    + eapply Exits_of_exit; [exact (step_m2_2_z (encToks rest) r) |].
      left; split; [reflexivity |]. right; right; left. exists 1, rest. split; [rewrite lpow_1; reflexivity | cbn [wt tokWt] in Hw |- *; lia].
    + eapply Exits_of_exit; [exact (step_m2_2_z1 (encToks rest) r) |].
      left; split; [reflexivity |]. right; right; right. exists 1, rest. split; [rewrite lpow_1; reflexivity | cbn [wt tokWt] in Hw |- *; lia].
Qed.

Lemma layer2_m2_r0 (P : nat) (IH : forall P', P' < P -> MasterInv P')
    (k : nat) (Hk : 3 <= k) (Hmod : k mod 3 = 0) (ts : list WTok) (r : side) (Hw : wt ts + 12 <= P) :
  Exits P T2_lt T3_st T4_lt (hR C (ones k *> r) (encToks ts)) r.
Proof.
  destruct ts as [|t rest].
  - exact (Exits_mono' (bud2 k) P (exits_m2_default k ltac:(lia) r) ltac:(unfold bud2; rewrite (bud01_of_mod0 k Hmod); cbn [wt] in Hw; lia)).
  - set (k' := k - 3). assert (Hk_eq : k = k' + 3) by lia. rewrite Hk_eq in Hmod |- *.
    assert (Hm' : k' mod 3 = 0).
    { destruct (mod3_cases k') as [H | [H | H]]; [exact H | mod3_lia | mod3_lia]. }
    destruct t.
    2, 3, 5, 6, 7, 8:
      match goal with
      | |- context [encToks (?tok :: _)] =>
        exact (Exits_mono' P P (layer2_m2_common_other P IH (k' + 3) ltac:(lia) tok rest r ltac:(split; discriminate)
                  ltac:(unfold bud2; rewrite (bud01_of_mod0 _ Hmod); cbn [wt] in Hw; lia)) (Nat.le_refl _))
      end.
    + pose proof (step_m2_ge3_z k' (encToks rest) r) as Hs.
      pose proof (mi_m1_r2 (P - 4) (IH (P - 4) ltac:(lia)) 2 rest (wT *> (w01 k' *> r)) eq_refl ltac:(cbn [wt tokWt] in Hw; lia)) as Hm1.
      eapply Exits_bind'; [exact (Exits_of_ev _ _ _ _ _ _ _ Hs Hm1) |].
      intros q1 l1 Hg1.
      assert (Hg1' : GoodExit (P - 4) T2_lt T3_st T4_any q1 l1)
        by exact (goodExit_mono' _ _ Hg1 (Nat.le_refl _)).
      eapply Exits_bind'; [exact (mi_ret01_2_t (P - 4) (IH (P - 4) ltac:(lia)) T2_lt q1 l1 (w01 k' *> r) Hg1') |].
      intros q2 l2 Hg2.
      exact (layer1_ret01_s_r0 P IH k' (P - 4) T2_pm q2 l2 r Hm' ltac:(lia) Hg2).
    + pose proof (step_m2_ge3_z1 k' (encToks rest) r) as Hs.
      cbn [wt tokWt] in Hw.
      assert (HP1 : wt rest + 7 < P) by lia.
      assert (HP2 : wt rest + 11 < P) by lia.
      pose proof (mi_m1_r0 _ (IH _ HP1) 3 rest (wT *> (w01 k' *> r)) ltac:(lia) eq_refl (Nat.le_refl _)) as Hm1.
      eapply Exits_bind'; [exact (Exits_of_ev _ _ _ _ _ _ _ Hs Hm1) |].
      intros q1 l1 Hg1.
      assert (Hg1' : GoodExit (wt rest + 7) T2_lt T3_st T4_any q1 l1)
        by exact (goodExit_mono' _ _ Hg1 (Nat.le_refl _)).
      eapply Exits_bind'; [exact (mi_ret01_2_t _ (IH _ HP1) T2_lt q1 l1 (w01 k' *> r) Hg1') |].
      intros q2 l2 Hg2.
      pose proof (mi_ret01_any _ (IH _ HP2) k' (wt rest + 7) q2 l2 r ltac:(rewrite (bud01_of_mod0 _ Hm'); lia) (goodExit_to_any _ _ _ _ _ _ Hg2)) as Hrk.
      exact (Exits_of_lt _ P HP2 _ _ _ _ _ _ _ _ Hrk).
Qed.

Lemma layer2_m2_r1 (P : nat) (IH : forall P', P' < P -> MasterInv P')
    (k : nat) (Hk : 4 <= k) (Hmod : k mod 3 = 1) (ts : list WTok) (r : side) (Hw : wt ts + 11 <= P) :
  Exits P T2_lt T3_lt T4_any (hR C (ones k *> r) (encToks ts)) r.
Proof.
  destruct ts as [|t rest].
  - exact (Exits_mono' (bud2 k) P (exits_m2_default k ltac:(lia) r) ltac:(unfold bud2; rewrite (bud01_of_mod1 k Hmod); cbn [wt] in Hw; lia)).
  - set (k' := k - 3). assert (Hk_eq : k = k' + 3) by lia. rewrite Hk_eq in Hmod |- *.
    assert (Hm' : k' mod 3 = 1).
    { destruct (mod3_cases k') as [H | [H | H]]; [mod3_lia | exact H | mod3_lia]. }
    destruct t.
    2, 3, 5, 6, 7, 8:
      match goal with
      | |- context [encToks (?tok :: _)] =>
        exact (Exits_mono' P P (layer2_m2_common_other P IH (k' + 3) ltac:(lia) tok rest r ltac:(split; discriminate)
                  ltac:(unfold bud2; rewrite (bud01_of_mod1 _ Hmod); cbn [wt] in Hw; lia)) (Nat.le_refl _))
      end.
    + pose proof (step_m2_ge3_z k' (encToks rest) r) as Hs.
      pose proof (mi_m1_r2 (P - 3) (IH (P - 3) ltac:(lia)) 2 rest (wT *> (w01 k' *> r)) eq_refl ltac:(cbn [wt tokWt] in Hw; lia)) as Hm1.
      eapply Exits_bind'; [exact (Exits_of_ev _ _ _ _ _ _ _ Hs Hm1) |].
      intros q1 l1 Hg1.
      assert (Hg1' : GoodExit (P - 3) T2_lt T3_st T4_any q1 l1)
        by exact (goodExit_mono' _ _ Hg1 (Nat.le_refl _)).
      eapply Exits_bind'; [exact (mi_ret01_2_t (P - 3) (IH (P - 3) ltac:(lia)) T2_lt q1 l1 (w01 k' *> r) Hg1') |].
      intros q2 l2 Hg2.
      exact (layer1_ret01_s_r1 P IH k' (P - 3) T2_pm q2 l2 r Hm' ltac:(lia) Hg2).
    + pose proof (step_m2_ge3_z1 k' (encToks rest) r) as Hs.
      cbn [wt tokWt] in Hw.
      assert (HP1 : wt rest + 7 < P) by lia.
      assert (HP2 : wt rest + 10 < P) by lia.
      pose proof (mi_m1_r0 _ (IH _ HP1) 3 rest (wT *> (w01 k' *> r)) ltac:(lia) eq_refl (Nat.le_refl _)) as Hm1.
      eapply Exits_bind'; [exact (Exits_of_ev _ _ _ _ _ _ _ Hs Hm1) |].
      intros q1 l1 Hg1.
      assert (Hg1' : GoodExit (wt rest + 7) T2_lt T3_st T4_any q1 l1)
        by exact (goodExit_mono' _ _ Hg1 (Nat.le_refl _)).
      eapply Exits_bind'; [exact (mi_ret01_2_t _ (IH _ HP1) T2_lt q1 l1 (w01 k' *> r) Hg1') |].
      intros q2 l2 Hg2.
      pose proof (mi_ret01_any _ (IH _ HP2) k' (wt rest + 7) q2 l2 r ltac:(rewrite (bud01_of_mod1 _ Hm'); lia) (goodExit_to_any _ _ _ _ _ _ Hg2)) as Hrk.
      exact (Exits_of_lt _ P HP2 _ _ _ _ _ _ _ _ Hrk).
Qed.

(* ---- Layer 3: M3_nz(k) for k mod 3 = 2 and k mod 3 = 0 ---- *)

Lemma m3_common_strict (P : nat) (IH : forall P', P' < P -> MasterInv P')
    (k : nat) (Hk : 1 <= k) (t : WTok) (ts : list WTok) (r : side)
    (Hne : t <> W_z /\ t <> W_z1 /\ t <> W_pm 0 /\ t <> W_pm 1)
    (Hw : tokWt t + wt ts + bud13 k <= P) :
  Exits P T2_lt T3_lt T4_lt (hR D (ones k *> r) (tokBits t *> encToks ts)) r.
Proof.
  pose proof (bud13_bounds k) as Hb.
  destruct Hne as [Hne1 [Hne2 [Hne3 Hne4]]].
  destruct t as [| m | m | | | | |];
    [exfalso; apply Hne1; reflexivity | | | exfalso; apply Hne2; reflexivity | | | |].
  - destruct m as [|[|m']].
    + exfalso; apply Hne3; reflexivity.
    + exfalso; apply Hne4; reflexivity.
    + cbn [tokBits]. replace (S (S m')) with (m' + 2) in Hw |- * by lia.
      rewrite pmWord_ge2_split.
      destruct (toks_of_ones_2m_01 m' ts) as [ts' [Hts' Hwt']].
      assert (Hwt_b : wt ts' <= 3 * m' + 8 + wt ts) by (destruct m'; lia).
      cbn [tokWt] in Hw.
      destruct k as [|[|[|k']]]; [lia | | |].
      * pose proof (step_m3_1_016 (ones (2 * m') *> ([S0; S1] *> encToks ts)) r) as Hs.
        rewrite Hts' in Hs |- *.
        eapply Exits_of_exit; [exact Hs |].
        right; right; left; split; [reflexivity |].
        exists 0, (W_z :: W_z :: ts'). split; [reflexivity | cbn [wt tokWt]; unfold bud13 in Hw; simpl in Hw; lia].
      * pose proof (step_m3_2_016 (ones (2 * m') *> ([S0; S1] *> encToks ts)) r) as Hs.
        rewrite Hts' in Hs |- *.
        eapply Exits_of_exit; [exact Hs |].
        left; split; [reflexivity |].
        exists (W_z :: W_z :: W_z :: ts'). split; [reflexivity | cbn [wt tokWt]; unfold bud13 in Hw; simpl in Hw; lia].
      * replace (S (S (S k'))) with (k' + 3) in Hw, Hb |- * by lia.
        pose proof (step_m3_ge3_016 k' (ones (2 * m') *> ([S0; S1] *> encToks ts)) r) as Hs.
        rewrite Hts' in Hs |- *.
        assert (Hdrop : bud01 k' < bud13 (k' + 3)).
        { destruct (mod3_cases k') as [Hm | [Hm | Hm]]; unfold bud01, bud13; rewrite Hm.
          - replace ((k' + 3) mod 3) with 0 by mod3_lia; lia.
          - replace ((k' + 3) mod 3) with 1 by mod3_lia; lia.
          - replace ((k' + 3) mod 3) with 2 by mod3_lia; lia. }
        assert (HP1 : wt ts' < P) by lia.
        assert (HP2 : wt ts' + bud01 k' < P) by lia.
        pose proof (mi_m0 _ (IH _ HP1) ts' (wT *> (wT *> (wT *> (w01 k' *> r)))) (Nat.le_refl _)) as Hm0.
        eapply Exits_bind'; [exact (Exits_of_ev _ _ _ _ _ _ _ Hs Hm0) |].
        intros q1 l1 Hg1.
        pose proof (MasterInv_ret01_2_t_pow _ (IH _ HP1) 3 T2_any q1 l1 (w01 k' *> r) ltac:(lia) Hg1) as Hrt.
        rewrite wT_pow_3 in Hrt.
        eapply Exits_bind'; [exact Hrt |].
        intros q2 l2 Hg2.
        pose proof (mi_ret01_any _ (IH _ HP2) k' (wt ts') q2 l2 r (Nat.le_refl _) (goodExit_to_any _ _ _ _ _ _ Hg2)) as Hrk.
        exact (Exits_of_lt _ P HP2 _ _ _ _ _ _ _ _ Hrk).
  - cbn [tokBits]. rewrite hmWord_split.
    destruct (toks_of_ones_2m_01 m ts) as [ts' [Hts' Hwt']].
    assert (Hwt_b : wt ts' <= 3 * m + 8 + wt ts) by (destruct m; lia).
    cbn [tokWt] in Hw.
    destruct k as [|[|k']]; [lia | |].
    + pose proof (step_m3_1_11 (ones (2 * m) *> ([S0; S1] *> encToks ts)) r) as Hs.
      rewrite Hts' in Hs |- *.
      eapply Exits_of_exit; [exact Hs |].
      left; split; [reflexivity |]. exists (W_z :: ts'). split; [reflexivity | cbn [wt tokWt]; unfold bud13 in Hw; simpl in Hw; lia].
    + replace (S (S k')) with (k' + 2) in Hw, Hb |- * by lia.
      pose proof (step_m3_ge2_11 k' (ones (2 * m) *> ([S0; S1] *> encToks ts)) r) as Hs.
      rewrite Hts' in Hs |- *.
      assert (Hdrop : bud01 k' + 4 <= bud13 (k' + 2)).
      { destruct (mod3_cases k') as [Hm | [Hm | Hm]]; unfold bud01, bud13; rewrite Hm.
        - replace ((k' + 2) mod 3) with 2 by mod3_lia; lia.
        - replace ((k' + 2) mod 3) with 0 by mod3_lia; lia.
        - replace ((k' + 2) mod 3) with 1 by mod3_lia; lia. }
      assert (HP1 : wt ts' < P) by lia.
      assert (HP2 : wt ts' + bud01 k' < P) by lia.
      pose proof (mi_m0 _ (IH _ HP1) ts' (wT *> (w01 k' *> r)) (Nat.le_refl _)) as Hm0.
      eapply Exits_bind'; [exact (Exits_of_ev _ _ _ _ _ _ _ Hs Hm0) |].
      intros q1 l1 Hg1.
      eapply Exits_bind'; [exact (mi_ret01_2_t _ (IH _ HP1) T2_any q1 l1 (w01 k' *> r) Hg1) |].
      intros q2 l2 Hg2.
      pose proof (mi_ret01_any _ (IH _ HP2) k' (wt ts') q2 l2 r (Nat.le_refl _) (goodExit_to_any _ _ _ _ _ _ Hg2)) as Hrk.
      exact (Exits_of_lt _ P HP2 _ _ _ _ _ _ _ _ Hrk).
  - cbn [tokBits]. pose proof (step_m3_zero (encToks ts) (ones k *> r)) as Hs.
    replace (S1 >> (ones k *> r)) with (ones (k + 1) *> r) in Hs by (replace (k + 1) with (S k) by lia; reflexivity).
    pose proof (budRet1_le4 (k + 1)). cbn [tokWt] in Hw.
    assert (HP2 : wt ts + budRet1 (k + 1) < P) by lia.
    pose proof (mi_m0 (wt ts) (IH (wt ts) ltac:(lia)) ts (ones (k + 1) *> r) (Nat.le_refl _)) as Hm0.
    eapply Exits_bind'; [exact (Exits_of_ev _ _ _ _ _ _ _ Hs Hm0) |].
    intros q1 l1 Hg1.
    pose proof (mi_ret1_any _ (IH _ HP2) (k + 1) (wt ts) q1 l1 r ltac:(lia) (Nat.le_refl _) (goodExit_to_any _ _ _ _ _ _ Hg1)) as Hr.
    exact (Exits_of_lt _ P HP2 _ _ _ _ _ _ _ _ Hr).
  - cbn [tokBits tokWt] in Hw |- *.
    destruct k as [|[|k']]; [lia | |].
    + eapply Exits_of_exit; [exact (step_m3_1_b1 (encToks ts) r) |].
      left; split; [reflexivity |]. exists (W_b0 :: W_b0 :: ts). split; [reflexivity | cbn [wt tokWt]; unfold bud13 in Hw; simpl in Hw; lia].
    + replace (S (S k')) with (k' + 2) in Hw, Hb |- * by lia.
      pose proof (step_m3_ge2_b1 k' (encToks ts) r) as Hs.
      assert (Hdrop : bud01 k' + 4 <= bud13 (k' + 2)).
      { destruct (mod3_cases k') as [Hm | [Hm | Hm]]; unfold bud01, bud13; rewrite Hm.
        - replace ((k' + 2) mod 3) with 2 by mod3_lia; lia.
        - replace ((k' + 2) mod 3) with 0 by mod3_lia; lia.
        - replace ((k' + 2) mod 3) with 1 by mod3_lia; lia. }
      assert (HP1 : wt ts + 8 < P) by lia.
      assert (HP2 : wt ts + 8 + bud01 k' < P) by lia.
      pose proof (mi_m2_2 _ (IH _ HP1) ts (w01 k' *> r) (Nat.le_refl _)) as Hm2.
      eapply Exits_bind'; [exact (Exits_of_ev _ _ _ _ _ _ _ Hs Hm2) |].
      intros q1 l1 Hg1.
      pose proof (mi_ret01_any _ (IH _ HP2) k' (wt ts + 8) q1 l1 r (Nat.le_refl _) (goodExit_to_any _ _ _ _ _ _ Hg1)) as Hr.
      exact (Exits_of_lt _ P HP2 _ _ _ _ _ _ _ _ Hr).
  - cbn [tokBits tokWt] in Hw |- *.
    pose proof (step_m3_p01 k (encToks ts) r) as Hs.
    pose proof (bud13_bounds (k + 2)).
    assert (HP1 : wt ts + bud13 (k + 2) < P) by lia.
    pose proof (MasterInv_m3_any _ (IH _ HP1) (k + 2) ltac:(lia) ts r (Nat.le_refl _)) as Hm3.
    exact (Exits_of_ev _ _ _ _ _ _ _ Hs (Exits_of_lt _ P HP1 _ _ _ _ _ _ _ _ Hm3)).
  - cbn [tokBits tokWt] in Hw |- *.
    destruct k as [|[|k']]; [lia | |].
    + eapply Exits_of_exit; [exact (step_m3_1_11 (encToks ts) r) |].
      left; split; [reflexivity |]. exists (W_z :: ts). split; [reflexivity | cbn [wt tokWt]; lia].
    + replace (S (S k')) with (k' + 2) in Hw, Hb |- * by lia.
      pose proof (step_m3_ge2_11 k' (encToks ts) r) as Hs.
      pose proof (bud01_le4 k').
      assert (HP2 : wt ts + bud01 k' < P) by lia.
      pose proof (mi_m0 (wt ts) (IH (wt ts) ltac:(lia)) ts (wT *> (w01 k' *> r)) (Nat.le_refl _)) as Hm0.
      eapply Exits_bind'; [exact (Exits_of_ev _ _ _ _ _ _ _ Hs Hm0) |].
      intros q1 l1 Hg1.
      eapply Exits_bind'; [exact (mi_ret01_2_t (wt ts) (IH (wt ts) ltac:(lia)) T2_any q1 l1 (w01 k' *> r) Hg1) |].
      intros q2 l2 Hg2.
      pose proof (mi_ret01_any _ (IH _ HP2) k' (wt ts) q2 l2 r (Nat.le_refl _) (goodExit_to_any _ _ _ _ _ _ Hg2)) as Hr.
      exact (Exits_of_lt _ P HP2 _ _ _ _ _ _ _ _ Hr).
Qed.

Lemma layer3_m3_nz_r20 (P : nat) (IH : forall P', P' < P -> MasterInv P')
    (k : nat) (Hk : 1 <= k) (Hm : k mod 3 = 2 \/ k mod 3 = 0)
    (ts : list WTok) (Hnz : forall t rest, ts = t :: rest -> t <> W_z)
    (r : side) (Hw : wt ts + bud13 k <= P) :
  Exits P T2_lt T3_lt T4_lt (hR D (ones k *> r) (encToks ts)) r.
Proof.
  assert (Hb7 : 7 <= bud13 k).
  { destruct Hm as [H2 | H0]; [rewrite (bud13_of_mod2 k H2) | rewrite (bud13_of_mod0 k H0)]; lia. }
  destruct ts as [|t rest].
  - exact (Exits_mono' (bud13 k) P (exits_m3_default k Hk r) ltac:(cbn [wt] in Hw; lia)).
  - destruct t as [| m | m | | | | |].
    + exfalso. exact (Hnz W_z rest eq_refl eq_refl).
    + destruct m as [|[|m']].
      * destruct k as [|[|[|k']]]; [lia | destruct Hm; simpl in *; lia | |].
        -- eapply Exits_of_exit; [exact (step_m3_2_pm0 (encToks rest) r) |].
           left; split; [reflexivity |]. exists (W_z :: W_z1 :: rest). split; [reflexivity | cbn [wt tokWt] in Hw |- *; unfold bud13 in Hw; simpl in Hw; lia].
        -- replace (S (S (S k'))) with (k' + 3) in Hm, Hw, Hb7 |- * by lia.
           pose proof (step_m3_ge3_pm0 k' (encToks rest) r) as Hs.
           assert (HP2 : wt rest + 4 + bud01 k' < P).
           { assert (H1 : 4 + bud01 k' < 3 + bud13 (k' + 3)).
             { destruct Hm as [H2 | H0].
               - rewrite (bud13_of_mod2 _ H2).
                 assert (Hk' : k' mod 3 = 2) by (destruct (mod3_cases k') as [H|[H|H]]; [mod3_lia | mod3_lia | exact H]).
                 rewrite (bud01_of_mod2 _ Hk'); lia.
               - rewrite (bud13_of_mod0 _ H0).
                 assert (Hk' : k' mod 3 = 0) by (destruct (mod3_cases k') as [H|[H|H]]; [exact H | mod3_lia | mod3_lia]).
                 rewrite (bud01_of_mod0 _ Hk'); lia. }
             cbn [wt tokWt] in Hw; lia. }
           pose proof (mi_m3_r1 (wt rest + 4) (IH (wt rest + 4) ltac:(lia)) 1 rest
             (wT *> (wT *> (w01 k' *> r))) eq_refl (Nat.le_refl _)) as Hm3.
           eapply Exits_bind'; [exact (Exits_of_ev _ _ _ _ _ _ _ Hs Hm3) |].
           intros q1 l1 Hg1.
           pose proof (MasterInv_ret01_2_t_pow _ (IH (wt rest + 4) ltac:(lia)) 2 T2_st q1 l1 (w01 k' *> r) ltac:(lia) Hg1) as Hrt.
           rewrite wT_pow_2 in Hrt.
           eapply Exits_bind'; [exact Hrt |].
           intros q2 l2 Hg2.
           pose proof (mi_ret01_any _ (IH _ HP2) k' (wt rest + 4) q2 l2 r (Nat.le_refl _) (goodExit_to_any _ _ _ _ _ _ Hg2)) as Hr.
           exact (Exits_of_lt _ P HP2 _ _ _ _ _ _ _ _ Hr).
      * set (k' := k - 1). assert (Hk_eq : k = k' + 1) by lia. rewrite Hk_eq in Hw, Hb7 |- *.
        pose proof (step_m3_pm1 k' (encToks rest) r) as Hs.
        pose proof (bud01_le4 (k' + 1)). cbn [wt tokWt] in Hw.
        assert (HP2 : wt rest + 7 + bud01 (k' + 1) < P) by lia.
        pose proof (mi_m3_r0 (wt rest + 7) (IH (wt rest + 7) ltac:(lia)) 3 rest
          (wT *> (w01 (k' + 1) *> r)) ltac:(lia) eq_refl (Nat.le_refl _)) as Hm3.
        eapply Exits_bind'; [exact (Exits_of_ev _ _ _ _ _ _ _ Hs Hm3) |].
        intros q1 l1 Hg1.
        assert (Hg1' : GoodExit (wt rest + 7) T2_lt T3_st T4_any q1 l1)
          by exact (goodExit_mono' _ _ Hg1 (Nat.le_refl _)).
        eapply Exits_bind'; [exact (mi_ret01_2_t _ (IH (wt rest + 7) ltac:(lia)) T2_lt q1 l1 (w01 (k' + 1) *> r) Hg1') |].
        intros q2 l2 Hg2.
        pose proof (mi_ret01_any _ (IH _ HP2) (k' + 1) (wt rest + 7) q2 l2 r (Nat.le_refl _) (goodExit_to_any _ _ _ _ _ _ Hg2)) as Hr.
        exact (Exits_of_lt _ P HP2 _ _ _ _ _ _ _ _ Hr).
      * exact (m3_common_strict P IH k Hk (W_pm (S (S m'))) rest r ltac:(repeat split; discriminate) Hw).
    + exact (m3_common_strict P IH k Hk (W_hm m) rest r ltac:(repeat split; discriminate) Hw).
    + pose proof (step_m3_z1 k (encToks rest) r) as Hs.
      assert (HP1 : wt rest + bud13 (k + 4) < P).
      { assert (H1 : bud13 (k + 4) < 4 + bud13 k).
        { destruct Hm as [H2 | H0].
          - rewrite (bud13_of_mod2 k H2), (bud13_of_mod0 (k + 4) ltac:(mod3_lia)); lia.
          - rewrite (bud13_of_mod0 k H0), (bud13_of_mod1 (k + 4) ltac:(mod3_lia)); lia. }
        cbn [wt tokWt] in Hw; lia. }
      pose proof (MasterInv_m1_any _ (IH _ HP1) (k + 4) ltac:(lia) rest r (Nat.le_refl _)) as Hm1.
      exact (Exits_of_ev _ _ _ _ _ _ _ Hs (Exits_of_lt _ P HP1 _ _ _ _ _ _ _ _ Hm1)).
    + exact (m3_common_strict P IH k Hk W_b0 rest r ltac:(repeat split; discriminate) Hw).
    + exact (m3_common_strict P IH k Hk W_b1 rest r ltac:(repeat split; discriminate) Hw).
    + exact (m3_common_strict P IH k Hk W_p01 rest r ltac:(repeat split; discriminate) Hw).
    + exact (m3_common_strict P IH k Hk W_p11 rest r ltac:(repeat split; discriminate) Hw).
Qed.

(* ---- Layer 4: M1_nz(k) for k mod 3 = 2 and k mod 3 = 0 ---- *)

Lemma m1_common_strict (P : nat) (IH : forall P', P' < P -> MasterInv P')
    (k : nat) (Hk : 1 <= k) (t : WTok) (ts : list WTok) (r : side)
    (Hne : t <> W_z /\ t <> W_z1 /\ t <> W_pm 0 /\ t <> W_b0)
    (Hw : tokWt t + wt ts + bud13 k <= P) :
  Exits P T2_lt T3_lt T4_lt (hR B (ones k *> r) (tokBits t *> encToks ts)) r.
Proof.
  pose proof (bud13_bounds k) as Hb.
  destruct Hne as [Hne1 [Hne2 [Hne3 Hne4]]].
  destruct t as [| m | m | | | | |];
    [exfalso; apply Hne1; reflexivity | | | exfalso; apply Hne2; reflexivity | exfalso; apply Hne4; reflexivity | | |].
  - destruct m as [|[|m']].
    + exfalso; apply Hne3; reflexivity.
    + cbn [tokBits tokWt] in Hw |- *.
      destruct k as [|[|k']]; [lia | |].
      * eapply Exits_of_exit; [exact (step_m1_1_pm1 (encToks ts) r) |].
        left; split; [reflexivity |]. exists (W_z :: W_z :: W_p01 :: ts). split; [reflexivity | cbn [wt tokWt]; unfold bud13 in Hw; simpl in Hw; lia].
      * replace (S (S k')) with (k' + 2) in Hw, Hb |- * by lia.
        pose proof (step_m1_ge2_pm1 k' (encToks ts) r) as Hs.
        assert (Hdrop : 8 + bud01 k' < 6 + bud13 (k' + 2)).
        { destruct (mod3_cases k') as [Hm | [Hm | Hm]]; unfold bud01, bud13; rewrite Hm.
          - replace ((k' + 2) mod 3) with 2 by mod3_lia; lia.
          - replace ((k' + 2) mod 3) with 0 by mod3_lia; lia.
          - replace ((k' + 2) mod 3) with 1 by mod3_lia; lia. }
        assert (HP1 : wt ts + 8 < P) by lia.
        assert (HP2 : wt ts + 8 + bud01 k' < P) by lia.
        pose proof (mi_m1_r2 _ (IH _ HP1) 2 ts (wT *> (wT *> (w01 k' *> r))) eq_refl (Nat.le_refl _)) as Hm1.
        eapply Exits_bind'; [exact (Exits_of_ev _ _ _ _ _ _ _ Hs Hm1) |].
        intros q1 l1 Hg1.
        assert (Hg1' : GoodExit (wt ts + 8) T2_lt T3_st T4_any q1 l1)
          by exact (goodExit_mono' _ _ Hg1 (Nat.le_refl _)).
        pose proof (MasterInv_ret01_2_t_pow _ (IH _ HP1) 2 T2_lt q1 l1 (w01 k' *> r) ltac:(lia) Hg1') as Hrt.
        rewrite wT_pow_2 in Hrt.
        eapply Exits_bind'; [exact Hrt |].
        intros q2 l2 Hg2.
        pose proof (mi_ret01_any _ (IH _ HP2) k' (wt ts + 8) q2 l2 r (Nat.le_refl _) (goodExit_to_any _ _ _ _ _ _ Hg2)) as Hr.
        exact (Exits_of_lt _ P HP2 _ _ _ _ _ _ _ _ Hr).
    + cbn [tokBits]. replace (S (S m')) with (m' + 2) in Hw |- * by lia.
      rewrite pmWord_ge2_split. cbn [tokWt] in Hw.
      destruct k as [|[|[|[|[|k']]]]]; [lia | | | | |].
      * eapply Exits_of_exit; [exact (step_m1_1_016 (ones (2 * m') *> ([S0; S1] *> encToks ts)) r) |].
        left; split; [reflexivity |]. exists (W_z :: W_z :: W_hm m' :: ts).
        split; [cbn [encToks tokBits]; rewrite hmWord_split; reflexivity | cbn [wt tokWt]; unfold bud13 in Hw; simpl in Hw; lia].
      * destruct (toks_00_ones_2m_01 m' ts) as [ts' [Hts' Hwt']].
        eapply Exits_of_exit; [exact (step_m1_2_016 (ones (2 * m') *> ([S0; S1] *> encToks ts)) r) |].
        right; left; split; [reflexivity |]. exists (W_z :: W_z :: ts').
        split; [cbn [encToks tokBits]; rewrite <- Hts'; reflexivity | cbn [wt tokWt]; unfold bud13 in Hw; simpl in Hw; lia].
      * destruct (toks_00_ones_2m_01 m' ts) as [ts' [Hts' Hwt']].
        eapply Exits_of_exit; [exact (step_m1_3_016 (ones (2 * m') *> ([S0; S1] *> encToks ts)) r) |].
        right; right; left; split; [reflexivity |]. exists 0, (W_z :: W_z :: ts').
        split; [cbn [encToks tokBits ones]; rewrite <- Hts'; reflexivity | cbn [wt tokWt]; unfold bud13 in Hw; simpl in Hw; lia].
      * destruct (toks_00_ones_2m_01 m' ts) as [ts' [Hts' Hwt']].
        eapply Exits_of_exit; [exact (step_m1_4_016 (ones (2 * m') *> ([S0; S1] *> encToks ts)) r) |].
        left; split; [reflexivity |]. exists (W_z :: W_z :: W_z :: ts').
        split; [cbn [encToks tokBits]; rewrite <- Hts'; reflexivity | cbn [wt tokWt]; unfold bud13 in Hw; simpl in Hw; lia].
      * replace (S (S (S (S (S k'))))) with (k' + 5) in Hw, Hb |- * by lia.
        pose proof (step_m1_ge5_016 k' (ones (2 * m') *> ([S0; S1] *> encToks ts)) r) as Hs.
        assert (Hdrop : bud01 k' + 4 <= bud13 (k' + 5)).
        { destruct (mod3_cases k') as [Hm | [Hm | Hm]]; unfold bud01, bud13; rewrite Hm.
          - replace ((k' + 5) mod 3) with 2 by mod3_lia; lia.
          - replace ((k' + 5) mod 3) with 0 by mod3_lia; lia.
          - replace ((k' + 5) mod 3) with 1 by mod3_lia; lia. }
        destruct m' as [|m''].
        -- cbn [Nat.mul ones Str_app] in Hs |- *.
           assert (Hstep2 : hR C (ones 2 *> (wT *> (wT *> (wT *> (w01 k' *> r))))) ([S0; S1] *> encToks ts) -->*
                            hL C (wT *> (wT *> (wT *> (w01 k' *> r)))) (wZ *> (S1 >> encToks ts))).
           { exact (ev_trans _ _ _ (step_m2_zero (S1 >> encToks ts) _) (ret1_2_q3 (S1 >> encToks ts) _)). }
           pose proof (ret01_2_q2_pow 3 (wZ *> (S1 >> encToks ts)) (w01 k' *> r)) as Htw3.
           rewrite wT_pow_3 in Htw3.
           assert (HP2 : wt ts + 5 + bud01 k' < P) by lia.
           assert (Hg2 : GoodExit (wt ts + 5) T2_any T3_any T4_any C ((wZ ^^ 3) *> (wZ *> (S1 >> encToks ts)))).
           { left; split; [reflexivity |]. exists (W_z :: W_z :: W_z :: W_z :: W_b1 :: ts).
             split; [reflexivity | cbn [wt tokWt]; lia]. }
           pose proof (mi_ret01_any _ (IH _ HP2) k' (wt ts + 5) C _ r (Nat.le_refl _) Hg2) as Hr.
           exact (Exits_of_ev _ _ _ _ _ _ _ (ev_trans _ _ _ (ev_trans _ _ _ Hs Hstep2) Htw3)
                   (Exits_of_lt _ P HP2 _ _ _ _ _ _ _ _ Hr)).
        -- assert (Hhm : ones (2 * S m'') *> ([S0; S1] *> encToks ts) = encToks (W_hm m'' :: ts)).
           { cbn [encToks tokBits]. unfold hmWord. rewrite app_str.
             replace (2 * (m'' + 1)) with (2 * S m'') by lia. reflexivity. }
           rewrite Hhm in Hs |- *.
           assert (HP1 : wt (W_hm m'' :: ts) + 8 < P) by (cbn [wt tokWt]; lia).
           assert (HP2 : wt (W_hm m'' :: ts) + 8 + bud01 k' < P) by (cbn [wt tokWt]; lia).
           pose proof (mi_m2_2 _ (IH _ HP1) (W_hm m'' :: ts) (wT *> (wT *> (wT *> (w01 k' *> r)))) (Nat.le_refl _)) as Hm2.
           eapply Exits_bind'; [exact (Exits_of_ev _ _ _ _ _ _ _ Hs Hm2) |].
           intros q1 l1 Hg1.
           assert (Hg1' : GoodExit (wt (W_hm m'' :: ts) + 8) T2_st T3_st T4_any q1 l1)
             by exact (goodExit_mono' _ _ Hg1 (Nat.le_refl _)).
           pose proof (MasterInv_ret01_2_t_pow _ (IH _ HP1) 3 T2_st q1 l1 (w01 k' *> r) ltac:(lia) Hg1') as Hrt.
           rewrite wT_pow_3 in Hrt.
           eapply Exits_bind'; [exact Hrt |].
           intros q2 l2 Hg2.
           pose proof (mi_ret01_any _ (IH _ HP2) k' (wt (W_hm m'' :: ts) + 8) q2 l2 r (Nat.le_refl _) (goodExit_to_any _ _ _ _ _ _ Hg2)) as Hr.
           exact (Exits_of_lt _ P HP2 _ _ _ _ _ _ _ _ Hr).
  - cbn [tokBits tokWt] in Hw |- *.
    pose proof (step_m1_hm k m (encToks ts) r) as Hs.
    pose proof (bud01_le4 (k + 2 * m + 3)).
    assert (HP2 : wt ts + bud01 (k + 2 * m + 3) < P) by lia.
    pose proof (mi_m0 (wt ts) (IH (wt ts) ltac:(lia)) ts (w01 (k + 2 * m + 3) *> r) (Nat.le_refl _)) as Hm0.
    eapply Exits_bind'; [exact (Exits_of_ev _ _ _ _ _ _ _ Hs Hm0) |].
    intros q1 l1 Hg1.
    pose proof (mi_ret01_any _ (IH _ HP2) (k + 2 * m + 3) (wt ts) q1 l1 r (Nat.le_refl _) (goodExit_to_any _ _ _ _ _ _ Hg1)) as Hr.
    exact (Exits_of_lt _ P HP2 _ _ _ _ _ _ _ _ Hr).
  - cbn [tokBits tokWt] in Hw |- *.
    pose proof (step_m1_one (encToks ts) (ones k *> r)) as Hs.
    replace (S1 >> (ones k *> r)) with (ones (k + 1) *> r) in Hs by (replace (k + 1) with (S k) by lia; reflexivity).
    pose proof (bud13_bounds (k + 1)).
    assert (HP1 : wt ts + bud13 (k + 1) < P) by lia.
    pose proof (MasterInv_m1_any _ (IH _ HP1) (k + 1) ltac:(lia) ts r (Nat.le_refl _)) as Hm1.
    exact (Exits_of_ev _ _ _ _ _ _ _ Hs (Exits_of_lt _ P HP1 _ _ _ _ _ _ _ _ Hm1)).
  - cbn [tokBits tokWt] in Hw |- *.
    pose proof (step_m1_p01 k (encToks ts) r) as Hs.
    pose proof (bud01_le4 (k + 1)).
    assert (HP2 : wt ts + bud01 (k + 1) < P) by lia.
    pose proof (mi_m0 (wt ts) (IH (wt ts) ltac:(lia)) ts (w01 (k + 1) *> r) (Nat.le_refl _)) as Hm0.
    eapply Exits_bind'; [exact (Exits_of_ev _ _ _ _ _ _ _ Hs Hm0) |].
    intros q1 l1 Hg1.
    pose proof (mi_ret01_any _ (IH _ HP2) (k + 1) (wt ts) q1 l1 r (Nat.le_refl _) (goodExit_to_any _ _ _ _ _ _ Hg1)) as Hr.
    exact (Exits_of_lt _ P HP2 _ _ _ _ _ _ _ _ Hr).
  - cbn [tokBits tokWt] in Hw |- *.
    pose proof (step_m1_ones 2 (encToks ts) (ones k *> r)) as Hs.
    rewrite <- ones_append_add in Hs. replace (2 + k) with (k + 2) in Hs by lia.
    pose proof (bud13_bounds (k + 2)).
    assert (HP1 : wt ts + bud13 (k + 2) < P) by lia.
    pose proof (MasterInv_m1_any _ (IH _ HP1) (k + 2) ltac:(lia) ts r (Nat.le_refl _)) as Hm1.
    exact (Exits_of_ev _ _ _ _ _ _ _ Hs (Exits_of_lt _ P HP1 _ _ _ _ _ _ _ _ Hm1)).
Qed.

Lemma layer4_m1_nz_r2 (P : nat) (IH : forall P', P' < P -> MasterInv P')
    (k : nat) (Hmod : k mod 3 = 2)
    (ts : list WTok) (Hnz : forall t rest, ts = t :: rest -> t <> W_z)
    (r : side) (Hw : wt ts + 8 <= P) :
  Exits P T2_lt T3_st T4_lt (hR B (ones k *> r) (encToks ts)) r.
Proof.
  assert (Hk1 : 1 <= k) by (destruct k; [simpl in Hmod; lia | lia]).
  destruct ts as [|t rest].
  - exact (Exits_mono' (bud13 k) P (exits_m1_default k Hk1 r) ltac:(rewrite (bud13_of_mod2 k Hmod); cbn [wt] in Hw; lia)).
  - destruct t as [| m | m | | | | |].
    + exfalso. exact (Hnz W_z rest eq_refl eq_refl).
    + destruct m as [|m'].
      * set (k' := k - 1). assert (Hk_eq : k = k' + 1) by lia. rewrite Hk_eq in Hmod |- *.
        pose proof (step_m1_pm0 k' (encToks rest) r) as Hs.
        pose proof (mi_m3_r0 (P - 4) (IH (P - 4) ltac:(lia)) 3 rest (w01 (k' + 2) *> r) ltac:(lia) eq_refl ltac:(cbn [wt tokWt] in Hw; lia)) as Hm3.
        eapply Exits_bind'; [exact (Exits_of_ev _ _ _ _ _ _ _ Hs Hm3) |].
        intros q1 l1 Hg1.
        assert (Hk'2 : (k' + 2) mod 3 = 0).
        { destruct (mod3_cases k') as [H|[H|H]]; [mod3_lia | mod3_lia | mod3_lia]. }
        exact (Exits_mono' P P (layer1_ret01_s_r0 P IH (k' + 2) (P - 4) T2_lt q1 l1 r Hk'2 ltac:(lia) Hg1) (Nat.le_refl _)).
      * exact (Exits_mono' P P (m1_common_strict P IH k Hk1 (W_pm (S m')) rest r ltac:(repeat split; discriminate)
                  ltac:(rewrite (bud13_of_mod2 k Hmod); exact Hw)) (Nat.le_refl _)).
    + exact (Exits_mono' P P (m1_common_strict P IH k Hk1 (W_hm m) rest r ltac:(repeat split; discriminate)
                ltac:(rewrite (bud13_of_mod2 k Hmod); exact Hw)) (Nat.le_refl _)).
    + destruct k as [|[|[|[|[|k']]]]]; try (simpl in Hmod; lia).
      * eapply Exits_of_exit; [exact (step_m1_2_z1 (encToks rest) r) |].
        right; left; split; [reflexivity |].
        exists ([S0; S0; S1; S0; S0] *> encToks rest). split; [reflexivity | split; [cbn [wt tokWt] in Hw; lia |]].
        right; left. exists 1, rest. split; [rewrite lpow_1; reflexivity | cbn [wt tokWt] in Hw; lia].
      * replace (S (S (S (S (S k'))))) with (k' + 5) in Hmod |- * by lia.
        assert (Hk'0 : k' mod 3 = 0) by (destruct (mod3_cases k') as [H|[H|H]]; [exact H | mod3_lia | mod3_lia]).
        pose proof (step_m1_ge5_z1 k' (encToks rest) r) as Hs.
        pose proof (mi_m2_2 (P - 4) (IH (P - 4) ltac:(lia)) rest (wT *> (wT *> (w01 k' *> r))) ltac:(cbn [wt tokWt] in Hw; lia)) as Hm2.
        eapply Exits_bind'; [exact (Exits_of_ev _ _ _ _ _ _ _ Hs Hm2) |].
        intros q1 l1 Hg1.
        assert (Hg1' : GoodExit (P - 4) T2_st T3_st T4_any q1 l1)
          by exact (goodExit_mono' _ _ Hg1 (Nat.le_refl _)).
        pose proof (MasterInv_ret01_2_t_pow (P - 4) (IH (P - 4) ltac:(lia)) 2 T2_st q1 l1 (w01 k' *> r) ltac:(lia) Hg1') as Hrt.
        rewrite wT_pow_2 in Hrt.
        eapply Exits_bind'; [exact Hrt |].
        intros q2 l2 Hg2.
        exact (layer1_ret01_s_r0 P IH k' (P - 4) T2_st q2 l2 r Hk'0 ltac:(lia) Hg2).
    + pose proof (step_m1_zero (encToks rest) (ones k *> r)) as Hs.
      replace (S1 >> (ones k *> r)) with (ones (k + 1) *> r) in Hs by (replace (k + 1) with (S k) by lia; reflexivity).
      assert (Hk1m : (k + 1) mod 3 = 0) by mod3_lia.
      assert (Hk1g : 3 <= k + 1) by (destruct k as [|[|k']]; [simpl in Hmod; lia | simpl in Hmod; lia | lia]).
      exact (Exits_of_ev _ _ _ _ _ _ _ Hs (layer2_m2_r0 P IH (k + 1) Hk1g Hk1m rest r ltac:(cbn [wt tokWt] in Hw; lia))).
    + exact (Exits_mono' P P (m1_common_strict P IH k Hk1 W_b1 rest r ltac:(repeat split; discriminate)
                ltac:(rewrite (bud13_of_mod2 k Hmod); exact Hw)) (Nat.le_refl _)).
    + exact (Exits_mono' P P (m1_common_strict P IH k Hk1 W_p01 rest r ltac:(repeat split; discriminate)
                ltac:(rewrite (bud13_of_mod2 k Hmod); exact Hw)) (Nat.le_refl _)).
    + exact (Exits_mono' P P (m1_common_strict P IH k Hk1 W_p11 rest r ltac:(repeat split; discriminate)
                ltac:(rewrite (bud13_of_mod2 k Hmod); exact Hw)) (Nat.le_refl _)).
Qed.

Lemma layer4_m1_nz_r0 (P : nat) (IH : forall P', P' < P -> MasterInv P')
    (k : nat) (Hk : 1 <= k) (Hmod : k mod 3 = 0)
    (ts : list WTok) (Hnz : forall t rest, ts = t :: rest -> t <> W_z)
    (r : side) (Hw : wt ts + 7 <= P) :
  Exits P T2_lt T3_lt T4_any (hR B (ones k *> r) (encToks ts)) r.
Proof.
  destruct ts as [|t rest].
  - exact (Exits_mono' (bud13 k) P (exits_m1_default k Hk r) ltac:(rewrite (bud13_of_mod0 k Hmod); cbn [wt] in Hw; lia)).
  - destruct t as [| m | m | | | | |].
    + exfalso. exact (Hnz W_z rest eq_refl eq_refl).
    + destruct m as [|m'].
      * set (k' := k - 1). assert (Hk_eq : k = k' + 1) by lia. rewrite Hk_eq in Hmod |- *.
        pose proof (step_m1_pm0 k' (encToks rest) r) as Hs.
        pose proof (mi_m3_r0 (P - 3) (IH (P - 3) ltac:(lia)) 3 rest (w01 (k' + 2) *> r) ltac:(lia) eq_refl ltac:(cbn [wt tokWt] in Hw; lia)) as Hm3.
        eapply Exits_bind'; [exact (Exits_of_ev _ _ _ _ _ _ _ Hs Hm3) |].
        intros q1 l1 Hg1.
        assert (Hk'2 : (k' + 2) mod 3 = 1) by (destruct (mod3_cases k') as [H|[H|H]]; mod3_lia).
        exact (layer1_ret01_s_r1 P IH (k' + 2) (P - 3) T2_lt q1 l1 r Hk'2 ltac:(lia) Hg1).
      * exact (Exits_mono' P P (m1_common_strict P IH k Hk (W_pm (S m')) rest r ltac:(repeat split; discriminate)
                  ltac:(rewrite (bud13_of_mod0 k Hmod); exact Hw)) (Nat.le_refl _)).
    + exact (Exits_mono' P P (m1_common_strict P IH k Hk (W_hm m) rest r ltac:(repeat split; discriminate)
                ltac:(rewrite (bud13_of_mod0 k Hmod); exact Hw)) (Nat.le_refl _)).
    + destruct k as [|[|[|[|[|k']]]]]; try (simpl in Hmod; lia).
      * eapply Exits_of_exit; [exact (step_m1_3_z1 (encToks rest) r) |].
        right; right; left; split; [reflexivity |]. exists 0, (W_z :: W_b0 :: W_b0 :: rest).
        split; [reflexivity | cbn [wt tokWt] in Hw |- *; lia].
      * replace (S (S (S (S (S k'))))) with (k' + 5) in Hmod |- * by lia.
        assert (Hk'1 : k' mod 3 = 1) by (destruct (mod3_cases k') as [H|[H|H]]; [mod3_lia | exact H | mod3_lia]).
        pose proof (step_m1_ge5_z1 k' (encToks rest) r) as Hs.
        pose proof (mi_m2_2 (P - 3) (IH (P - 3) ltac:(lia)) rest (wT *> (wT *> (w01 k' *> r))) ltac:(cbn [wt tokWt] in Hw; lia)) as Hm2.
        eapply Exits_bind'; [exact (Exits_of_ev _ _ _ _ _ _ _ Hs Hm2) |].
        intros q1 l1 Hg1.
        assert (Hg1' : GoodExit (P - 3) T2_st T3_st T4_any q1 l1)
          by exact (goodExit_mono' _ _ Hg1 (Nat.le_refl _)).
        pose proof (MasterInv_ret01_2_t_pow (P - 3) (IH (P - 3) ltac:(lia)) 2 T2_st q1 l1 (w01 k' *> r) ltac:(lia) Hg1') as Hrt.
        rewrite wT_pow_2 in Hrt.
        eapply Exits_bind'; [exact Hrt |].
        intros q2 l2 Hg2.
        exact (layer1_ret01_s_r1 P IH k' (P - 3) T2_st q2 l2 r Hk'1 ltac:(lia) Hg2).
    + pose proof (step_m1_zero (encToks rest) (ones k *> r)) as Hs.
      replace (S1 >> (ones k *> r)) with (ones (k + 1) *> r) in Hs by (replace (k + 1) with (S k) by lia; reflexivity).
      assert (Hk1m : (k + 1) mod 3 = 1) by mod3_lia.
      assert (Hk1g : 4 <= k + 1) by (destruct k as [|[|[|k']]]; try (simpl in Hmod; lia); lia).
      exact (Exits_of_ev _ _ _ _ _ _ _ Hs (layer2_m2_r1 P IH (k + 1) Hk1g Hk1m rest r ltac:(cbn [wt tokWt] in Hw; lia))).
    + exact (Exits_mono' P P (m1_common_strict P IH k Hk W_b1 rest r ltac:(repeat split; discriminate)
                ltac:(rewrite (bud13_of_mod0 k Hmod); exact Hw)) (Nat.le_refl _)).
    + exact (Exits_mono' P P (m1_common_strict P IH k Hk W_p01 rest r ltac:(repeat split; discriminate)
                ltac:(rewrite (bud13_of_mod0 k Hmod); exact Hw)) (Nat.le_refl _)).
    + exact (Exits_mono' P P (m1_common_strict P IH k Hk W_p11 rest r ltac:(repeat split; discriminate)
                ltac:(rewrite (bud13_of_mod0 k Hmod); exact Hw)) (Nat.le_refl _)).
Qed.

(* ---- Layer 5: Full M1(3m+2), M1(3m), M3(3m+2), M3(3m) ---- *)

Lemma layer5_m1_r2 (P : nat) (IH : forall P', P' < P -> MasterInv P')
    (k : nat) (Hmod : k mod 3 = 2) (ts : list WTok) (r : side) (Hw : wt ts + 8 <= P) :
  Exits P T2_lt T3_st T4_lt (hR B (ones k *> r) (encToks ts)) r.
Proof.
  destruct (stripZ_spec ts) as [Hstrip [Hwt Hnz]].
  set (a := fst (stripZ ts)) in *. set (rest := snd (stripZ ts)) in *.
  rewrite Hstrip. rewrite Hwt in Hw.
  destruct a as [|a'].
  - exact (layer4_m1_nz_r2 P IH k Hmod rest Hnz r Hw).
  - assert (Hk2 : 2 <= k) by (destruct k as [|[|k']]; [simpl in Hmod; lia | simpl in Hmod; lia | lia]).
    set (k' := k - 2). assert (Hk_eq : k = k' + 2) by lia. rewrite Hk_eq in Hmod |- *.
    assert (Hk'0 : k' mod 3 = 0) by (destruct (mod3_cases k') as [H|[H|H]]; [exact H | mod3_lia | mod3_lia]).
    destruct (even_or_odd_decomp a') as [[m Hm] | [m Hm]].
    + replace (S a') with (2 * m + 1) by lia.
      pose proof (step_m1_z_odd m k' (encToks rest) r) as Hs.
      pose proof (mi_m3_r1 (P - 4) (IH (P - 4) ltac:(lia)) 1 rest ((wT ^^ (2 * m + 1)) *> (w01 k' *> r)) eq_refl ltac:(lia)) as Hm3.
      eapply Exits_bind'; [exact (Exits_of_ev _ _ _ _ _ _ _ Hs Hm3) |].
      intros q1 l1 Hg1.
      eapply Exits_bind'; [exact (MasterInv_ret01_2_t_pow (P - 4) (IH (P - 4) ltac:(lia)) (2 * m + 1) T2_st q1 l1 (w01 k' *> r) ltac:(lia) Hg1) |].
      intros q2 l2 Hg2.
      exact (layer1_ret01_s_r0 P IH k' (P - 4) T2_st q2 l2 r Hk'0 ltac:(lia) Hg2).
    + replace (S a') with (2 * (m + 1)) by lia.
      pose proof (step_m1_z_even m k' (encToks rest) r) as Hs.
      pose proof (mi_m1_r1 (P - 4) (IH (P - 4) ltac:(lia)) 4 rest ((wT ^^ (2 * m + 1)) *> (w01 k' *> r)) ltac:(lia) eq_refl ltac:(lia)) as Hm1.
      eapply Exits_bind'; [exact (Exits_of_ev _ _ _ _ _ _ _ Hs Hm1) |].
      intros q1 l1 Hg1.
      assert (Hg1' : GoodExit (P - 4) T2_st T3_st T4_any q1 l1)
        by exact (goodExit_mono' _ _ Hg1 (Nat.le_refl _)).
      eapply Exits_bind'; [exact (MasterInv_ret01_2_t_pow (P - 4) (IH (P - 4) ltac:(lia)) (2 * m + 1) T2_st q1 l1 (w01 k' *> r) ltac:(lia) Hg1') |].
      intros q2 l2 Hg2.
      exact (layer1_ret01_s_r0 P IH k' (P - 4) T2_st q2 l2 r Hk'0 ltac:(lia) Hg2).
Qed.

Lemma layer5_m1_r0 (P : nat) (IH : forall P', P' < P -> MasterInv P')
    (k : nat) (Hk : 1 <= k) (Hmod : k mod 3 = 0) (ts : list WTok) (r : side) (Hw : wt ts + 7 <= P) :
  Exits P T2_lt T3_lt T4_any (hR B (ones k *> r) (encToks ts)) r.
Proof.
  destruct (stripZ_spec ts) as [Hstrip [Hwt Hnz]].
  set (a := fst (stripZ ts)) in *. set (rest := snd (stripZ ts)) in *.
  rewrite Hstrip. rewrite Hwt in Hw.
  destruct a as [|a'].
  - exact (layer4_m1_nz_r0 P IH k Hk Hmod rest Hnz r Hw).
  - assert (Hk2 : 2 <= k) by (destruct k as [|[|k']]; [lia | simpl in Hmod; lia | lia]).
    set (k' := k - 2). assert (Hk_eq : k = k' + 2) by lia. rewrite Hk_eq in Hmod |- *.
    assert (Hk'1 : k' mod 3 = 1) by (destruct (mod3_cases k') as [H|[H|H]]; [mod3_lia | exact H | mod3_lia]).
    destruct (even_or_odd_decomp a') as [[m Hm] | [m Hm]].
    + replace (S a') with (2 * m + 1) by lia.
      pose proof (step_m1_z_odd m k' (encToks rest) r) as Hs.
      pose proof (mi_m3_r1 (P - 3) (IH (P - 3) ltac:(lia)) 1 rest ((wT ^^ (2 * m + 1)) *> (w01 k' *> r)) eq_refl ltac:(lia)) as Hm3.
      eapply Exits_bind'; [exact (Exits_of_ev _ _ _ _ _ _ _ Hs Hm3) |].
      intros q1 l1 Hg1.
      eapply Exits_bind'; [exact (MasterInv_ret01_2_t_pow (P - 3) (IH (P - 3) ltac:(lia)) (2 * m + 1) T2_st q1 l1 (w01 k' *> r) ltac:(lia) Hg1) |].
      intros q2 l2 Hg2.
      exact (layer1_ret01_s_r1 P IH k' (P - 3) T2_st q2 l2 r Hk'1 ltac:(lia) Hg2).
    + replace (S a') with (2 * (m + 1)) by lia.
      pose proof (step_m1_z_even m k' (encToks rest) r) as Hs.
      pose proof (mi_m1_r1 (P - 3) (IH (P - 3) ltac:(lia)) 4 rest ((wT ^^ (2 * m + 1)) *> (w01 k' *> r)) ltac:(lia) eq_refl ltac:(lia)) as Hm1.
      eapply Exits_bind'; [exact (Exits_of_ev _ _ _ _ _ _ _ Hs Hm1) |].
      intros q1 l1 Hg1.
      assert (Hg1' : GoodExit (P - 3) T2_st T3_st T4_any q1 l1)
        by exact (goodExit_mono' _ _ Hg1 (Nat.le_refl _)).
      eapply Exits_bind'; [exact (MasterInv_ret01_2_t_pow (P - 3) (IH (P - 3) ltac:(lia)) (2 * m + 1) T2_st q1 l1 (w01 k' *> r) ltac:(lia) Hg1') |].
      intros q2 l2 Hg2.
      exact (layer1_ret01_s_r1 P IH k' (P - 3) T2_st q2 l2 r Hk'1 ltac:(lia) Hg2).
Qed.

Lemma layer5_m3_r2 (P : nat) (IH : forall P', P' < P -> MasterInv P')
    (k : nat) (Hmod : k mod 3 = 2) (ts : list WTok) (r : side) (Hw : wt ts + 8 <= P) :
  Exits P T2_lt T3_st T4_lt (hR D (ones k *> r) (encToks ts)) r.
Proof.
  destruct (stripZ_spec ts) as [Hstrip [Hwt Hnz]].
  set (a := fst (stripZ ts)) in *. set (rest := snd (stripZ ts)) in *.
  rewrite Hstrip. rewrite Hwt in Hw.
  assert (Hk1 : 1 <= k) by (destruct k; [simpl in Hmod; lia | lia]).
  destruct a as [|[|a']].
  - exact (Exits_mono' P P (layer3_m3_nz_r20 P IH k Hk1 (or_introl Hmod) rest Hnz r ltac:(rewrite (bud13_of_mod2 k Hmod); exact Hw)) (Nat.le_refl _)).
  - rewrite lpow_1.
    pose proof (step_m3_z k (encToks rest) r) as Hs.
    exact (Exits_of_ev _ _ _ _ _ _ _ Hs (layer4_m1_nz_r2 P IH (k + 3) ltac:(mod3_lia) rest Hnz r Hw)).
  - set (k' := k - 1). assert (Hk_eq : k = k' + 1) by lia. rewrite Hk_eq in Hmod |- *.
    assert (Hk'2 : (k' + 2) mod 3 = 0) by (destruct (mod3_cases k') as [H|[H|H]]; mod3_lia).
    destruct (even_or_odd_decomp a') as [[m Hm] | [m Hm]].
    + replace (S (S a')) with (2 * (m + 1)) by lia.
      pose proof (step_m3_z_even m k' (encToks rest) r) as Hs.
      pose proof (mi_m3_r1 (P - 4) (IH (P - 4) ltac:(lia)) 1 rest ((wT ^^ (2 * m + 1)) *> (w01 (k' + 2) *> r)) eq_refl ltac:(lia)) as Hm3.
      eapply Exits_bind'; [exact (Exits_of_ev _ _ _ _ _ _ _ Hs Hm3) |].
      intros q1 l1 Hg1.
      eapply Exits_bind'; [exact (MasterInv_ret01_2_t_pow (P - 4) (IH (P - 4) ltac:(lia)) (2 * m + 1) T2_st q1 l1 (w01 (k' + 2) *> r) ltac:(lia) Hg1) |].
      intros q2 l2 Hg2.
      exact (layer1_ret01_s_r0 P IH (k' + 2) (P - 4) T2_st q2 l2 r Hk'2 ltac:(lia) Hg2).
    + replace (S (S a')) with (2 * (m + 1) + 1) by lia.
      pose proof (step_m3_z_odd m k' (encToks rest) r) as Hs.
      pose proof (mi_m1_r1 (P - 4) (IH (P - 4) ltac:(lia)) 4 rest ((wT ^^ (2 * m + 1)) *> (w01 (k' + 2) *> r)) ltac:(lia) eq_refl ltac:(lia)) as Hm1.
      eapply Exits_bind'; [exact (Exits_of_ev _ _ _ _ _ _ _ Hs Hm1) |].
      intros q1 l1 Hg1.
      assert (Hg1' : GoodExit (P - 4) T2_st T3_st T4_any q1 l1)
        by exact (goodExit_mono' _ _ Hg1 (Nat.le_refl _)).
      eapply Exits_bind'; [exact (MasterInv_ret01_2_t_pow (P - 4) (IH (P - 4) ltac:(lia)) (2 * m + 1) T2_st q1 l1 (w01 (k' + 2) *> r) ltac:(lia) Hg1') |].
      intros q2 l2 Hg2.
      exact (layer1_ret01_s_r0 P IH (k' + 2) (P - 4) T2_st q2 l2 r Hk'2 ltac:(lia) Hg2).
Qed.

Lemma layer5_m3_r0 (P : nat) (IH : forall P', P' < P -> MasterInv P')
    (k : nat) (Hk : 1 <= k) (Hmod : k mod 3 = 0) (ts : list WTok) (r : side) (Hw : wt ts + 7 <= P) :
  Exits P T2_lt T3_lt T4_any (hR D (ones k *> r) (encToks ts)) r.
Proof.
  destruct (stripZ_spec ts) as [Hstrip [Hwt Hnz]].
  set (a := fst (stripZ ts)) in *. set (rest := snd (stripZ ts)) in *.
  rewrite Hstrip. rewrite Hwt in Hw.
  destruct a as [|[|a']].
  - exact (Exits_mono' P P (layer3_m3_nz_r20 P IH k Hk (or_intror Hmod) rest Hnz r ltac:(rewrite (bud13_of_mod0 k Hmod); exact Hw)) (Nat.le_refl _)).
  - rewrite lpow_1.
    pose proof (step_m3_z k (encToks rest) r) as Hs.
    exact (Exits_of_ev _ _ _ _ _ _ _ Hs (layer4_m1_nz_r0 P IH (k + 3) ltac:(lia) ltac:(mod3_lia) rest Hnz r Hw)).
  - set (k' := k - 1). assert (Hk_eq : k = k' + 1) by lia. rewrite Hk_eq in Hmod |- *.
    assert (Hk'2 : (k' + 2) mod 3 = 1) by (destruct (mod3_cases k') as [H|[H|H]]; mod3_lia).
    destruct (even_or_odd_decomp a') as [[m Hm] | [m Hm]].
    + replace (S (S a')) with (2 * (m + 1)) by lia.
      pose proof (step_m3_z_even m k' (encToks rest) r) as Hs.
      pose proof (mi_m3_r1 (P - 3) (IH (P - 3) ltac:(lia)) 1 rest ((wT ^^ (2 * m + 1)) *> (w01 (k' + 2) *> r)) eq_refl ltac:(lia)) as Hm3.
      eapply Exits_bind'; [exact (Exits_of_ev _ _ _ _ _ _ _ Hs Hm3) |].
      intros q1 l1 Hg1.
      eapply Exits_bind'; [exact (MasterInv_ret01_2_t_pow (P - 3) (IH (P - 3) ltac:(lia)) (2 * m + 1) T2_st q1 l1 (w01 (k' + 2) *> r) ltac:(lia) Hg1) |].
      intros q2 l2 Hg2.
      exact (layer1_ret01_s_r1 P IH (k' + 2) (P - 3) T2_st q2 l2 r Hk'2 ltac:(lia) Hg2).
    + replace (S (S a')) with (2 * (m + 1) + 1) by lia.
      pose proof (step_m3_z_odd m k' (encToks rest) r) as Hs.
      pose proof (mi_m1_r1 (P - 3) (IH (P - 3) ltac:(lia)) 4 rest ((wT ^^ (2 * m + 1)) *> (w01 (k' + 2) *> r)) ltac:(lia) eq_refl ltac:(lia)) as Hm1.
      eapply Exits_bind'; [exact (Exits_of_ev _ _ _ _ _ _ _ Hs Hm1) |].
      intros q1 l1 Hg1.
      assert (Hg1' : GoodExit (P - 3) T2_st T3_st T4_any q1 l1)
        by exact (goodExit_mono' _ _ Hg1 (Nat.le_refl _)).
      eapply Exits_bind'; [exact (MasterInv_ret01_2_t_pow (P - 3) (IH (P - 3) ltac:(lia)) (2 * m + 1) T2_st q1 l1 (w01 (k' + 2) *> r) ltac:(lia) Hg1') |].
      intros q2 l2 Hg2.
      exact (layer1_ret01_s_r1 P IH (k' + 2) (P - 3) T2_st q2 l2 r Hk'2 ltac:(lia) Hg2).
Qed.

(* ---- Layer 6: ret01_f_r0, ret01_f_r1, and ret1_any ---- *)

Lemma layer6_ret01_f_r0 (P : nat) (IH : forall P', P' < P -> MasterInv P')
    (n B : nat) (Hmod : n mod 3 = 0) (HB : B + 4 <= P)
    (qL : Q) (l r : side) (Hg : GoodExit B T2_any T3_any T4_any qL l) :
  Exits P T2_lt T3_any T4_lt (hL qL (w01 n *> r) l) r.
Proof.
  destruct Hg as [[-> Hs2] | [[-> Hs3] | [[-> Hs4] | [-> Hs5]]]].
  - exact (layer1_ret01_s_r0 P IH n B T2_any C l r Hmod HB (or_introl (conj eq_refl Hs2))).
  - destruct Hs3 as [ts [-> Hw]].
    exact (Exits_of_ev _ _ _ _ _ _ _ (ret01_q3 n _ r)
            (Exits_mono' P P (layer5_m3_r2 P IH (n + 2) ltac:(mod3_lia) ts r ltac:(lia)) (Nat.le_refl _))).
  - exact (layer1_ret01_s_r0 P IH n B T2_any E l r Hmod HB (or_intror (or_intror (or_introl (conj eq_refl Hs4))))).
  - left. exact (ret01_q5_halts n l r).
Qed.

Lemma layer6_ret01_f_r1 (P : nat) (IH : forall P', P' < P -> MasterInv P')
    (n B : nat) (Hmod : n mod 3 = 1) (HB : B + 3 <= P)
    (qL : Q) (l r : side) (Hg : GoodExit B T2_any T3_any T4_any qL l) :
  Exits P T2_lt T3_lt T4_any (hL qL (w01 n *> r) l) r.
Proof.
  destruct Hg as [[-> Hs2] | [[-> Hs3] | [[-> Hs4] | [-> Hs5]]]].
  - exact (layer1_ret01_s_r1 P IH n B T2_any C l r Hmod HB (or_introl (conj eq_refl Hs2))).
  - destruct Hs3 as [ts [-> Hw]].
    exact (Exits_of_ev _ _ _ _ _ _ _ (ret01_q3 n _ r)
            (layer5_m3_r0 P IH (n + 2) ltac:(lia) ltac:(mod3_lia) ts r ltac:(lia))).
  - exact (layer1_ret01_s_r1 P IH n B T2_any E l r Hmod HB (or_intror (or_intror (or_introl (conj eq_refl Hs4))))).
  - left. exact (ret01_q5_halts n l r).
Qed.

Lemma layer6_ret1_any (P : nat) (IH : forall P', P' < P -> MasterInv P')
    (k B : nat) (Hk : 1 <= k) (HB : B + budRet1 k <= P)
    (qL : Q) (l r : side) (Hg : GoodExit B T2_any T3_any T4_any qL l) :
  Exits P T2_any T3_any T4_any (hL qL (ones k *> r) l) r.
Proof.
  destruct Hg as [[-> Hs2] | [[-> Hs3] | [[-> Hs4] | [-> Hs5]]]].
  - destruct Hs2 as [ts [-> Hw]].
    set (k' := k - 1). assert (Hk_eq : k = k' + 1) by lia. rewrite Hk_eq in HB |- *.
    pose proof (ret1_q2 k' (encToks ts) r) as Hs.
    assert (Hbr_ge : bud01 k' <= budRet1 (k' + 1)).
    { destruct k' as [|[|k'']]; [unfold bud01, budRet1; simpl; lia | unfold bud01, budRet1; simpl; lia |].
      rewrite (budRet1_eq_of_ge3 (S (S k'') + 1) ltac:(lia)). unfold bud01.
      destruct (mod3_cases k'') as [Hm | [Hm | Hm]].
      - replace (S (S k'') mod 3) with 2 by mod3_lia.
        replace ((S (S k'') + 1) mod 3) with 0 by mod3_lia. simpl; lia.
      - replace (S (S k'') mod 3) with 0 by mod3_lia.
        replace ((S (S k'') + 1) mod 3) with 1 by mod3_lia. simpl; lia.
      - replace (S (S k'') mod 3) with 1 by mod3_lia.
        replace ((S (S k'') + 1) mod 3) with 2 by mod3_lia. simpl; lia. }
    assert (Hbr_pos : 1 <= budRet1 (k' + 1)).
    { destruct k' as [|[|k'']]; [unfold budRet1; simpl; lia | unfold budRet1; simpl; lia |].
      rewrite (budRet1_eq_of_ge3 (S (S k'') + 1) ltac:(lia)).
      destruct (mod3_cases (S (S k'') + 1)) as [Hm | [Hm | Hm]]; rewrite Hm; simpl; lia. }
    pose proof (mi_m0 B (IH B ltac:(lia)) ts (w01 k' *> r) Hw) as Hm0.
    eapply Exits_bind'; [exact (Exits_of_ev _ _ _ _ _ _ _ Hs Hm0) |].
    intros q1 l1 Hg1.
    pose proof (goodExit_to_any _ _ _ _ _ _ Hg1) as Hg1'.
    destruct (mod3_cases k') as [Hm | [Hm | Hm]].
    + rewrite (bud01_of_mod0 k' Hm) in Hbr_ge.
      exact (Exits_mono' P P (layer6_ret01_f_r0 P IH k' B Hm ltac:(lia) q1 l1 r Hg1') (Nat.le_refl _)).
    + rewrite (bud01_of_mod1 k' Hm) in Hbr_ge.
      exact (Exits_mono' P P (layer6_ret01_f_r1 P IH k' B Hm ltac:(lia) q1 l1 r Hg1') (Nat.le_refl _)).
    + assert (HP1 : B < P) by lia.
      exact (Exits_of_lt B P HP1 _ _ _ _ _ _ _ _
              (mi_ret01_any B (IH B HP1) k' B q1 l1 r ltac:(rewrite (bud01_of_mod2 k' Hm); lia) Hg1')).
  - destruct Hs3 as [ts [-> Hw]].
    destruct k as [|[|[|k']]]; [lia | | |].
    + eapply Exits_of_exit; [exact (ret1_1_q3 _ r) |].
      right; right; left; split; [reflexivity |]. exists 0, ts. split; [reflexivity | unfold budRet1 in HB; lia].
    + eapply Exits_of_exit; [exact (ret1_2_q3 _ r) |].
      left; split; [reflexivity |]. exists (W_z :: ts). split; [reflexivity | cbn [wt tokWt]; unfold budRet1 in HB; lia].
    + replace (S (S (S k'))) with (k' + 3) in HB |- * by lia.
      pose proof (ret1_ge3_q3 k' (encToks ts) r) as Hs.
      assert (HP1 : wt ts < P) by lia.
      assert (HP2_le : wt ts + bud01 k' <= P).
      { rewrite (budRet1_eq_of_ge3 (k' + 3) ltac:(lia)) in HB. pose proof (bud01_le4 k'). lia. }
      assert (HP2_or : wt ts + bud01 k' < P \/ (wt ts + bud01 k' = P /\ (k' mod 3 = 0 \/ k' mod 3 = 1))).
      { destruct (mod3_cases k') as [Hm | [Hm | Hm]].
        - destruct (Nat.lt_ge_cases (wt ts + bud01 k') P); [left; lia | right; split; [lia | left; exact Hm]].
        - destruct (Nat.lt_ge_cases (wt ts + bud01 k') P); [left; lia | right; split; [lia | right; exact Hm]].
        - rewrite (bud01_of_mod2 k' Hm). left; lia. }
      pose proof (mi_m0 (wt ts) (IH (wt ts) HP1) ts (wT *> (w01 k' *> r)) (Nat.le_refl _)) as Hm0.
      eapply Exits_bind'; [exact (Exits_of_ev _ _ _ _ _ _ _ Hs Hm0) |].
      intros q1 l1 Hg1.
      eapply Exits_bind'; [exact (mi_ret01_2_t (wt ts) (IH (wt ts) HP1) T2_any q1 l1 (w01 k' *> r) Hg1) |].
      intros q2 l2 Hg2.
      pose proof (goodExit_to_any _ _ _ _ _ _ Hg2) as Hg2'.
      destruct HP2_or as [Hlt | [Heq [Hmod0 | Hm1]]].
      * exact (Exits_of_lt _ P Hlt _ _ _ _ _ _ _ _
                (mi_ret01_any _ (IH _ Hlt) k' (wt ts) q2 l2 r (Nat.le_refl _) Hg2')).
      * rewrite (bud01_of_mod0 k' Hmod0) in Heq.
        exact (Exits_mono' P P (layer6_ret01_f_r0 P IH k' (wt ts) Hmod0 ltac:(lia) q2 l2 r Hg2') (Nat.le_refl _)).
      * rewrite (bud01_of_mod1 k' Hm1) in Heq.
        exact (Exits_mono' P P (layer6_ret01_f_r1 P IH k' (wt ts) Hm1 ltac:(lia) q2 l2 r Hg2') (Nat.le_refl _)).
  - destruct Hs4 as [j [ts [-> Hw]]].
    destruct k as [|[|k']]; [lia | |].
    + eapply Exits_of_exit; [exact (ret1_1_q4 _ r) |].
      left; split; [reflexivity |].
      destruct j as [|j'].
      * exists (W_z :: ts). split; [reflexivity | cbn [wt tokWt]; unfold budRet1 in HB; lia].
      * exists (W_pm j' :: ts). split.
        -- cbn [encToks tokBits]. unfold pmWord. cbn [Str_app]. rewrite app_str.
           replace (2 * (j' + 1)) with (2 * S j') by lia. reflexivity.
        -- cbn [wt tokWt]; unfold budRet1 in HB; lia.
    + replace (S (S k')) with (k' + 2) in HB |- * by lia.
      pose proof (ret1_ge2_q4 k' j (encToks ts) r) as Hs.
      assert (H1 : bud01 (2 * j + 2) <= 3 * (j + 1) - 1).
      { destruct j as [|j']; [unfold bud01; simpl; lia | pose proof (bud01_le4 (2 * S j' + 2)); lia]. }
      assert (Htot : wt ts + bud01 (2 * j + 2) + bud01 k' < P).
      { assert (Hstep2 : bud01 (2 * j + 2) + bud01 k' < 3 * (j + 1) + budRet1 (k' + 2)).
        { destruct k' as [|k''].
          - destruct j as [|[|j'']]; [unfold bud01, budRet1; simpl; lia | unfold bud01, budRet1; simpl; lia |].
            pose proof (bud01_le4 (2 * S (S j'') + 2)).
            change (bud01 0) with 4. change (budRet1 (0 + 2)) with 3. lia.
          - rewrite (budRet1_eq_of_ge3 (S k'' + 2) ltac:(lia)).
            destruct j as [|[|j'']].
            + unfold bud01; simpl (2 * 0 + 2); simpl (2 mod 3).
              destruct (mod3_cases k'') as [Hm | [Hm | Hm]].
              * replace (S k'' mod 3) with 1 by mod3_lia. replace ((S k'' + 2) mod 3) with 0 by mod3_lia. simpl; lia.
              * replace (S k'' mod 3) with 2 by mod3_lia. replace ((S k'' + 2) mod 3) with 1 by mod3_lia. simpl; lia.
              * replace (S k'' mod 3) with 0 by mod3_lia. replace ((S k'' + 2) mod 3) with 2 by mod3_lia. simpl; lia.
            + unfold bud01; simpl (2 * 1 + 2); simpl (4 mod 3).
              destruct (mod3_cases k'') as [Hm | [Hm | Hm]].
              * replace (S k'' mod 3) with 1 by mod3_lia. replace ((S k'' + 2) mod 3) with 0 by mod3_lia. simpl; lia.
              * replace (S k'' mod 3) with 2 by mod3_lia. replace ((S k'' + 2) mod 3) with 1 by mod3_lia. simpl; lia.
              * replace (S k'' mod 3) with 0 by mod3_lia. replace ((S k'' + 2) mod 3) with 2 by mod3_lia. simpl; lia.
            + pose proof (bud01_le4 (2 * S (S j'') + 2)). pose proof (bud01_le4 (S k'')). lia. }
        lia. }
      pose proof (mi_m0 (wt ts) (IH (wt ts) ltac:(lia)) ts (w01 (2 * j + 2) *> (w01 k' *> r)) (Nat.le_refl _)) as Hm0.
      eapply Exits_bind'; [exact (Exits_of_ev _ _ _ _ _ _ _ Hs Hm0) |].
      intros q1 l1 Hg1.
      eapply Exits_bind'; [exact (mi_ret01_any (wt ts + bud01 (2 * j + 2)) (IH (wt ts + bud01 (2 * j + 2)) ltac:(lia)) (2 * j + 2) (wt ts) q1 l1 (w01 k' *> r) (Nat.le_refl _) (goodExit_to_any _ _ _ _ _ _ Hg1)) |].
      intros q2 l2 Hg2.
      exact (Exits_of_lt _ P Htot _ _ _ _ _ _ _ _
              (mi_ret01_any _ (IH _ Htot) k' (wt ts + bud01 (2 * j + 2)) q2 l2 r (Nat.le_refl _) Hg2)).
  - destruct Hs5 as [j [ts [-> Hw]]].
    destruct k as [|[|[|k']]]; [lia | | |].
    + eapply Exits_of_exit; [exact (ret1_1_q5 _ r) |].
      right; right; left; split; [reflexivity |]. exists (j + 1), ts. split; [| unfold budRet1 in HB; lia].
      replace (2 * (j + 1)) with (1 + (2 * j + 1)) by lia. rewrite (ones_append_add 1 (2 * j + 1)). reflexivity.
    + eapply Exits_of_exit; [exact (ret1_2_q5 _ r) |].
      left; split; [reflexivity |]. exists (W_pm j :: ts). split; [| cbn [wt tokWt]; unfold budRet1 in HB; lia].
      cbn [encToks tokBits]. unfold pmWord.
      replace (2 * (j + 1)) with (1 + (2 * j + 1)) by lia.
      rewrite (ones_add 1 (2 * j + 1)). cbn [ones app Str_app]. rewrite !app_str. reflexivity.
    + replace (S (S (S k'))) with (k' + 3) in HB |- * by lia.
      pose proof (ret1_ge3_q5 k' j (encToks ts) r) as Hs.
      assert (Htot : wt ts + bud01 (2 * j + 4) + bud01 k' < P).
      { assert (Hstep : bud01 (2 * j + 4) + bud01 k' <= 3 * j + 6 + budRet1 (k' + 3)).
        { rewrite (budRet1_eq_of_ge3 (k' + 3) ltac:(lia)).
          destruct j as [|j'].
          - unfold bud01; simpl (2 * 0 + 4); simpl (4 mod 3).
            destruct (mod3_cases k') as [Hm | [Hm | Hm]]; rewrite Hm.
            + replace ((k' + 3) mod 3) with 0 by mod3_lia; simpl; lia.
            + replace ((k' + 3) mod 3) with 1 by mod3_lia; simpl; lia.
            + replace ((k' + 3) mod 3) with 2 by mod3_lia; simpl; lia.
          - pose proof (bud01_le4 (2 * S j' + 4)). pose proof (bud01_le4 k'). lia. }
        lia. }
      pose proof (mi_m0 (wt ts) (IH (wt ts) ltac:(lia)) ts (w01 (2 * j + 4) *> (w01 k' *> r)) (Nat.le_refl _)) as Hm0.
      eapply Exits_bind'; [exact (Exits_of_ev _ _ _ _ _ _ _ Hs Hm0) |].
      intros q1 l1 Hg1.
      eapply Exits_bind'; [exact (mi_ret01_any (wt ts + bud01 (2 * j + 4)) (IH (wt ts + bud01 (2 * j + 4)) ltac:(lia)) (2 * j + 4) (wt ts) q1 l1 (w01 k' *> r) (Nat.le_refl _) (goodExit_to_any _ _ _ _ _ _ Hg1)) |].
      intros q2 l2 Hg2.
      exact (Exits_of_lt _ P Htot _ _ _ _ _ _ _ _
              (mi_ret01_any _ (IH _ Htot) k' (wt ts + bud01 (2 * j + 4)) q2 l2 r (Nat.le_refl _) Hg2)).
Qed.

(* ---- Layer 7: m3_nz_r1, m1_nz_1, m0_pm, ret01_s_r2_pm ---- *)

Lemma layer7_m3_nz_r1 (P : nat) (IH : forall P', P' < P -> MasterInv P')
    (k : nat) (Hmod : k mod 3 = 1)
    (ts : list WTok) (Hnz : forall t rest, ts = t :: rest -> t <> W_z)
    (r : side) (Hw : wt ts + 4 <= P) :
  Exits P T2_lt T3_st T4_any (hR D (ones k *> r) (encToks ts)) r.
Proof.
  assert (Hk1 : 1 <= k) by (destruct k; [simpl in Hmod; lia | lia]).
  destruct ts as [|t rest].
  - exact (Exits_mono' (bud13 k) P (exits_m3_default k Hk1 r) ltac:(rewrite (bud13_of_mod1 k Hmod); cbn [wt] in Hw; lia)).
  - destruct t as [| m | m | | | | |].
    + exfalso. exact (Hnz W_z rest eq_refl eq_refl).
    + destruct m as [|[|m']].
      * destruct k as [|[|[|[|k']]]]; try (simpl in Hmod; lia).
        -- eapply Exits_of_exit; [exact (step_m3_1_pm0 (encToks rest) r) |].
           right; right; left; split; [reflexivity |]. exists 0, (W_z1 :: rest). split; [reflexivity | cbn [wt tokWt] in Hw |- *; lia].
        -- replace (S (S (S (S k')))) with (S k' + 3) in Hmod |- * by lia.
           assert (Hk'1 : S k' mod 3 = 1) by (destruct (mod3_cases (S k')) as [H|[H|H]]; [mod3_lia | exact H | mod3_lia]).
           pose proof (step_m3_ge3_pm0 (S k') (encToks rest) r) as Hs.
           pose proof (mi_m3_r1 (P - 3) (IH (P - 3) ltac:(lia)) 1 rest
             (wT *> (wT *> (w01 (S k') *> r))) eq_refl ltac:(cbn [wt tokWt] in Hw; lia)) as Hm3.
           eapply Exits_bind'; [exact (Exits_of_ev _ _ _ _ _ _ _ Hs Hm3) |].
           intros q1 l1 Hg1.
           pose proof (MasterInv_ret01_2_t_pow (P - 3) (IH (P - 3) ltac:(lia)) 2 T2_st q1 l1 (w01 (S k') *> r) ltac:(lia) Hg1) as Hrt.
           rewrite wT_pow_2 in Hrt.
           eapply Exits_bind'; [exact Hrt |].
           intros q2 l2 Hg2.
           exact (Exits_mono' P P (layer1_ret01_s_r1 P IH (S k') (P - 3) T2_st q2 l2 r Hk'1 ltac:(lia) Hg2) (Nat.le_refl _)).
      * set (k' := k - 1). assert (Hk_eq : k = k' + 1) by lia. rewrite Hk_eq in Hmod |- *.
        pose proof (step_m3_pm1 k' (encToks rest) r) as Hs.
        pose proof (mi_m3_r0 (P - 3) (IH (P - 3) ltac:(lia)) 3 rest
          (wT *> (w01 (k' + 1) *> r)) ltac:(lia) eq_refl ltac:(cbn [wt tokWt] in Hw; lia)) as Hm3.
        eapply Exits_bind'; [exact (Exits_of_ev _ _ _ _ _ _ _ Hs Hm3) |].
        intros q1 l1 Hg1.
        assert (Hg1' : GoodExit (P - 3) T2_lt T3_st T4_any q1 l1)
          by exact (goodExit_mono' _ _ Hg1 (Nat.le_refl _)).
        eapply Exits_bind'; [exact (mi_ret01_2_t (P - 3) (IH (P - 3) ltac:(lia)) T2_lt q1 l1 (w01 (k' + 1) *> r) Hg1') |].
        intros q2 l2 Hg2.
        exact (Exits_mono' P P (layer1_ret01_s_r1 P IH (k' + 1) (P - 3) T2_pm q2 l2 r Hmod ltac:(lia) Hg2) (Nat.le_refl _)).
      * exact (Exits_mono' P P (m3_common_strict P IH k Hk1 (W_pm (S (S m'))) rest r ltac:(repeat split; discriminate)
                  ltac:(rewrite (bud13_of_mod1 k Hmod); exact Hw)) (Nat.le_refl _)).
    + exact (Exits_mono' P P (m3_common_strict P IH k Hk1 (W_hm m) rest r ltac:(repeat split; discriminate)
                ltac:(rewrite (bud13_of_mod1 k Hmod); exact Hw)) (Nat.le_refl _)).
    + pose proof (step_m3_z1 k (encToks rest) r) as Hs.
      exact (Exits_of_ev _ _ _ _ _ _ _ Hs
              (Exits_mono' P P (layer5_m1_r2 P IH (k + 4) ltac:(mod3_lia) rest r ltac:(cbn [wt tokWt] in Hw; lia)) (Nat.le_refl _))).
    + exact (Exits_mono' P P (m3_common_strict P IH k Hk1 W_b0 rest r ltac:(repeat split; discriminate)
                ltac:(rewrite (bud13_of_mod1 k Hmod); exact Hw)) (Nat.le_refl _)).
    + exact (Exits_mono' P P (m3_common_strict P IH k Hk1 W_b1 rest r ltac:(repeat split; discriminate)
                ltac:(rewrite (bud13_of_mod1 k Hmod); exact Hw)) (Nat.le_refl _)).
    + exact (Exits_mono' P P (m3_common_strict P IH k Hk1 W_p01 rest r ltac:(repeat split; discriminate)
                ltac:(rewrite (bud13_of_mod1 k Hmod); exact Hw)) (Nat.le_refl _)).
    + exact (Exits_mono' P P (m3_common_strict P IH k Hk1 W_p11 rest r ltac:(repeat split; discriminate)
                ltac:(rewrite (bud13_of_mod1 k Hmod); exact Hw)) (Nat.le_refl _)).
Qed.

Lemma layer7_m1_nz_1 (P : nat) (IH : forall P', P' < P -> MasterInv P')
    (ts : list WTok) (Hnz : forall t rest, ts = t :: rest -> t <> W_z)
    (r : side) (Hw : wt ts + 4 <= P) :
  Exits P T2_any T3_lt T4_lt (hR B (ones 1 *> r) (encToks ts)) r.
Proof.
  destruct ts as [|t rest].
  - exact (Exits_mono' (bud13 1) P (exits_m1_default 1 ltac:(lia) r) ltac:(unfold bud13; simpl in *; lia)).
  - destruct t as [| m | m | | | | |].
    + exfalso. exact (Hnz W_z rest eq_refl eq_refl).
    + destruct m as [|m'].
      * pose proof (step_m1_pm0 0 (encToks rest) r) as Hs.
        pose proof (layer5_m3_r0 P IH 3 ltac:(lia) eq_refl rest (w01 2 *> r) ltac:(cbn [wt tokWt] in Hw; lia)) as Hm3.
        eapply Exits_bind'; [exact (Exits_of_ev _ _ _ _ _ _ _ Hs Hm3) |].
        intros q1 l1 Hg1.
        exact (Exits_mono' P P (layer1_ret01_s_2 P IH T2_lt q1 l1 r Hg1) (Nat.le_refl _)).
      * exact (Exits_mono' P P (m1_common_strict P IH 1 ltac:(lia) (W_pm (S m')) rest r ltac:(repeat split; discriminate)
                  ltac:(rewrite (bud13_of_mod1 1 eq_refl); exact Hw)) (Nat.le_refl _)).
    + exact (Exits_mono' P P (m1_common_strict P IH 1 ltac:(lia) (W_hm m) rest r ltac:(repeat split; discriminate)
                ltac:(rewrite (bud13_of_mod1 1 eq_refl); exact Hw)) (Nat.le_refl _)).
    + eapply Exits_of_exit; [exact (step_m1_1_z1 (encToks rest) r) |].
      left; split; [reflexivity |]. exists (W_z :: W_p11 :: rest). split; [reflexivity | cbn [wt tokWt] in Hw |- *; lia].
    + pose proof (step_m1_zero (encToks rest) (ones 1 *> r)) as Hs.
      exact (Exits_of_ev _ _ _ _ _ _ _ Hs
              (Exits_mono' P P (layer2_m2_2 P IH rest r ltac:(cbn [wt tokWt] in Hw; lia)) (Nat.le_refl _))).
    + exact (Exits_mono' P P (m1_common_strict P IH 1 ltac:(lia) W_b1 rest r ltac:(repeat split; discriminate)
                ltac:(rewrite (bud13_of_mod1 1 eq_refl); exact Hw)) (Nat.le_refl _)).
    + exact (Exits_mono' P P (m1_common_strict P IH 1 ltac:(lia) W_p01 rest r ltac:(repeat split; discriminate)
                ltac:(rewrite (bud13_of_mod1 1 eq_refl); exact Hw)) (Nat.le_refl _)).
    + exact (Exits_mono' P P (m1_common_strict P IH 1 ltac:(lia) W_p11 rest r ltac:(repeat split; discriminate)
                ltac:(rewrite (bud13_of_mod1 1 eq_refl); exact Hw)) (Nat.le_refl _)).
Qed.

Lemma layer7_m0_pm (P : nat) (IH : forall P', P' < P -> MasterInv P')
    (l r : side) (Hpm : SafeTailPM P l) :
  Exits P T2_pm T3_lt T4_any (hR A r l) r.
Proof.
  destruct Hpm as [[ts [-> Hw]] | [a [j [ts [-> Hw]]]]].
  - exact (Exits_of_lt (P - 1) P ltac:(lia) _ _ _ _ _ _ _ _
            (mi_m0 (P - 1) (IH (P - 1) ltac:(lia)) ts r ltac:(lia))).
  - pose proof (step_m0_z_pow a (pmWord j *> encToks ts) r) as Hsz.
    pose proof (step_m0_pm j (encToks ts) ((wT ^^ a) *> r)) as Hspm.
    assert (Hbase : Exits P T2_lt T3_lt T4_any (hR A (w01 (2 * j + 4) *> ((wT ^^ a) *> r)) (encToks ts)) ((wT ^^ a) *> r)).
    { destruct j as [|j'].
      - pose proof (mi_m0 (P - 3) (IH (P - 3) ltac:(lia)) ts (w01 4 *> ((wT ^^ a) *> r)) ltac:(lia)) as Hm0.
        eapply Exits_bind'; [exact Hm0 |]. intros q1 l1 Hg1.
        exact (layer6_ret01_f_r1 P IH 4 (P - 3) eq_refl ltac:(lia) q1 l1 ((wT ^^ a) *> r) (goodExit_to_any _ _ _ _ _ _ Hg1)).
      - assert (HP2 : wt ts + bud01 (2 * S j' + 4) < P) by (pose proof (bud01_le4 (2 * S j' + 4)); lia).
        pose proof (mi_m0 (wt ts) (IH (wt ts) ltac:(lia)) ts (w01 (2 * S j' + 4) *> ((wT ^^ a) *> r)) (Nat.le_refl _)) as Hm0.
        eapply Exits_bind'; [exact Hm0 |]. intros q1 l1 Hg1.
        exact (Exits_of_lt _ P HP2 _ _ _ _ _ _ _ _
                (mi_ret01_any _ (IH _ HP2) (2 * S j' + 4) (wt ts) q1 l1 ((wT ^^ a) *> r) (Nat.le_refl _) (goodExit_to_any _ _ _ _ _ _ Hg1))). }
    destruct a as [|a'].
    + rewrite lpow_0 in Hspm, Hbase |- *; cbn [Str_app] in Hspm, Hbase |- *.
      exact (Exits_mono' P P (Exits_of_ev _ _ _ _ _ _ _ Hspm Hbase) (Nat.le_refl _)).
    + eapply Exits_bind'; [exact (Exits_of_ev _ _ _ _ _ _ _ (ev_trans _ _ _ Hsz Hspm) Hbase) |].
      intros q1 l1 Hg1.
      exact (Exits_mono' P P (layer1_ret01_s_2_pow P IH (S a') T2_lt q1 l1 r ltac:(lia) Hg1) (Nat.le_refl _)).
Qed.

Lemma layer7_ret01_s_r2_pm (P : nat) (IH : forall P', P' < P -> MasterInv P') :
  forall (n : nat) (qL : Q) (l r : side),
    n mod 3 = 2 -> GoodExit P T2_pm T3_lt T4_any qL l ->
    Exits P T2_pm T3_lt T4_any (hL qL (w01 n *> r) l) r.
Proof.
  refine (strong_ind _ _). intros n ih qL l r Hmod Hg.
  destruct Hg as [[-> Hs2] | [[-> Hs3] | [[-> Hs4] | [-> Hs5]]]].
  - destruct n as [|[|[|n']]]; [simpl in Hmod; lia | simpl in Hmod; lia | |].
    + exact (Exits_mono' P P (layer1_ret01_s_2 P IH T2_pm C l r (or_introl (conj eq_refl Hs2))) (Nat.le_refl _)).
    + replace (S (S (S n'))) with (n' + 3) in Hmod |- * by lia.
      assert (Hm' : n' mod 3 = 2) by (destruct (mod3_cases n') as [H|[H|H]]; [mod3_lia | mod3_lia | exact H]).
      pose proof (ret01_ge3_q2 n' l r) as Hs.
      pose proof (layer7_m0_pm P IH l (wT *> (w01 n' *> r)) Hs2) as Hm0.
      eapply Exits_bind'; [exact (Exits_of_ev _ _ _ _ _ _ _ Hs Hm0) |].
      intros q1 l1 Hg1.
      eapply Exits_bind'; [exact (layer1_ret01_s_2 P IH T2_pm q1 l1 (w01 n' *> r) Hg1) |].
      intros q2 l2 Hg2.
      exact (ih n' ltac:(lia) q2 l2 r Hm'
              (goodExit_mono' P P Hg2 (Nat.le_refl _))).
  - destruct Hs3 as [ts [-> Hw]].
    pose proof (ret01_q3 n (encToks ts) r) as Hs.
    pose proof (mi_m3_r1 (P - 1) (IH (P - 1) ltac:(lia)) (n + 2) ts r ltac:(mod3_lia) ltac:(lia)) as Hcall.
    exact (Exits_of_ev _ _ _ _ _ _ _ Hs (Exits_of_lt (P - 1) P ltac:(lia) _ _ _ _ _ _ _ _ Hcall)).
  - destruct Hs4 as [j [ts [-> Hw]]].
    destruct n as [|[|[|n']]]; [simpl in Hmod; lia | simpl in Hmod; lia | |].
    + exact (Exits_mono' P P (layer1_ret01_s_2 P IH T2_pm E _ r (or_intror (or_intror (or_introl (conj eq_refl (ex_intro _ j (ex_intro _ ts (conj eq_refl Hw)))))))) (Nat.le_refl _)).
    + replace (S (S (S n'))) with (n' + 3) in Hmod |- * by lia.
      assert (Hm' : n' mod 3 = 2) by (destruct (mod3_cases n') as [H|[H|H]]; [mod3_lia | mod3_lia | exact H]).
      pose proof (ret01_ge3_q4 n' j (encToks ts) r) as Hs.
      destruct j as [|j'].
      * pose proof (mi_m0 (P - 3) (IH (P - 3) ltac:(lia)) ts (w01 4 *> (w01 n' *> r)) ltac:(lia)) as Hm0.
        eapply Exits_bind'; [exact (Exits_of_ev _ _ _ _ _ _ _ Hs Hm0) |].
        intros q1 l1 Hg1.
        eapply Exits_bind'; [exact (layer6_ret01_f_r1 P IH 4 (P - 3) eq_refl ltac:(lia) q1 l1 (w01 n' *> r) (goodExit_to_any _ _ _ _ _ _ Hg1)) |].
        intros q2 l2 Hg2.
        exact (ih n' ltac:(lia) q2 l2 r Hm'
                (goodExit_mono' P P Hg2 (Nat.le_refl _))).
      * assert (HP2 : wt ts + bud01 (2 * S j' + 4) < P) by (pose proof (bud01_le4 (2 * S j' + 4)); lia).
        pose proof (mi_m0 (wt ts) (IH (wt ts) ltac:(lia)) ts (w01 (2 * S j' + 4) *> (w01 n' *> r)) (Nat.le_refl _)) as Hm0.
        eapply Exits_bind'; [exact (Exits_of_ev _ _ _ _ _ _ _ Hs Hm0) |].
        intros q1 l1 Hg1.
        eapply Exits_bind'; [exact (mi_ret01_any _ (IH _ HP2) (2 * S j' + 4) (wt ts) q1 l1 (w01 n' *> r) (Nat.le_refl _) (goodExit_to_any _ _ _ _ _ _ Hg1)) |].
        intros q2 l2 Hg2.
        exact (ih n' ltac:(lia) q2 l2 r Hm' (goodExit_of_lt _ P HP2 _ _ _ _ _ _ _ _ Hg2)).
  - left. exact (ret01_q5_halts n l r).
Qed.

(* ========================================================================= *)
(* Part 3C: Layers 8-13, Master Theorem, SafeM & Schedule Budget Bridge      *)
(* ========================================================================= *)

Local Open Scope nat_scope.

(* ---- Layer 8: m1_1, m3_4_st, ret01_t_2, ret01_t_2_pow ---- *)

Lemma layer8_m1_1 (P : nat) (IH : forall P', P' < P -> MasterInv P')
    (ts : list WTok) (r : side) (Hw : wt ts + 4 <= P) :
  Exits P T2_any T3_lt T4_lt (hR B (ones 1 *> r) (encToks ts)) r.
Proof.
  destruct ts as [|t rest].
  - exact (Exits_mono' (bud13 1) P (exits_m1_default 1 ltac:(lia) r) ltac:(unfold bud13; simpl in *; lia)).
  - destruct t as [| m | m | | | | |].
    2, 3, 4, 5, 6, 7, 8:
      match goal with
      | |- context [encToks (?tok :: _)] =>
        exact (layer7_m1_nz_1 P IH (tok :: rest) ltac:(intros t' r' H; injection H as <- <-; discriminate) r Hw)
      end.
    + eapply Exits_of_exit; [exact (step_m1_1_z (encToks rest) r) |].
      left; split; [reflexivity |]. exists (W_z1 :: rest). split; [reflexivity | cbn [wt tokWt] in Hw |- *; lia].
Qed.

Lemma layer8_m3_4_st (P : nat) (IH : forall P', P' < P -> MasterInv P')
    (l' r : side) (H4 : 4 <= P) (Hst : SafeTail (P - 4) l') :
  Exits P T2_pm T3_lt T4_any (hR D (ones 4 *> r) l') r.
Proof.
  destruct Hst as [Hpm | [[a [ts [-> Hw]]] | [[a [ts [-> Hw]]] | [a [ts [-> Hw]]]]]].
  - destruct Hpm as [[ts [-> Hw]] | [a [j [ts [-> Hw]]]]].
    + exact (Exits_of_lt (P - 1) P ltac:(lia) _ _ _ _ _ _ _ _
              (mi_m3_r1 (P - 1) (IH (P - 1) ltac:(lia)) 4 ts r eq_refl ltac:(lia))).
    + destruct a as [|[|a']].
      * rewrite lpow_0; cbn [Str_app].
        destruct j as [|[|j'']].
        -- pose proof (step_m3_ge3_pm0 1 (encToks ts) r) as Hs.
           pose proof (mi_m3_r1 (P - 3) (IH (P - 3) ltac:(lia)) 1 ts (wT *> (wT *> (w01 1 *> r))) eq_refl ltac:(lia)) as Hm3.
           eapply Exits_bind'; [exact (Exits_of_ev _ _ _ _ _ _ _ Hs Hm3) |].
           intros q1 l1 Hg1.
           pose proof (MasterInv_ret01_2_t_pow (P - 3) (IH (P - 3) ltac:(lia)) 2 T2_st q1 l1 (w01 1 *> r) ltac:(lia) Hg1) as Hrt.
           rewrite wT_pow_2 in Hrt.
           eapply Exits_bind'; [exact Hrt |].
           intros q2 l2 Hg2.
           exact (Exits_mono' P P (layer1_ret01_s_r1 P IH 1 (P - 3) T2_st q2 l2 r eq_refl ltac:(lia) Hg2) (Nat.le_refl _)).
        -- pose proof (step_m3_pm1 3 (encToks ts) r) as Hs.
           pose proof (mi_m3_r0 (P - 3) (IH (P - 3) ltac:(lia)) 3 ts (wT *> (w01 4 *> r)) ltac:(lia) eq_refl ltac:(lia)) as Hm3.
           eapply Exits_bind'; [exact (Exits_of_ev _ _ _ _ _ _ _ Hs Hm3) |].
           intros q1 l1 Hg1.
           assert (Hg1' : GoodExit (P - 3) T2_lt T3_st T4_any q1 l1)
             by exact (goodExit_mono' _ _ Hg1 (Nat.le_refl _)).
           eapply Exits_bind'; [exact (mi_ret01_2_t (P - 3) (IH (P - 3) ltac:(lia)) T2_lt q1 l1 (w01 4 *> r) Hg1') |].
           intros q2 l2 Hg2.
           exact (Exits_mono' P P (layer1_ret01_s_r1 P IH 4 (P - 3) T2_pm q2 l2 r eq_refl ltac:(lia) Hg2) (Nat.le_refl _)).
        -- exact (Exits_mono' P P (m3_common_strict P IH 4 ltac:(lia) (W_pm (S (S j''))) ts r ltac:(repeat split; discriminate)
                     ltac:(cbn [tokWt]; unfold bud13; simpl; lia)) (Nat.le_refl _)).
      * rewrite lpow_1.
        pose proof (step_m3_z 4 (pmWord j *> encToks ts) r) as Hs.
        destruct j as [|j'].
        -- pose proof (step_m1_pm0 6 (encToks ts) r) as Hs2.
           pose proof (layer5_m3_r0 P IH 3 ltac:(lia) eq_refl ts (w01 8 *> r) ltac:(lia)) as Hm3.
           eapply Exits_bind'; [exact (Exits_of_ev _ _ _ _ _ _ _ (ev_trans _ _ _ Hs Hs2) Hm3) |].
           intros q1 l1 Hg1.
           exact (layer7_ret01_s_r2_pm P IH 8 q1 l1 r eq_refl
                   (goodExit_mono' P P Hg1 (Nat.le_refl _))).
        -- exact (Exits_of_ev _ _ _ _ _ _ _ Hs
                   (Exits_mono' P P (m1_common_strict P IH 7 ltac:(lia) (W_pm (S j')) ts r ltac:(repeat split; discriminate)
                       ltac:(cbn [tokWt]; unfold bud13; simpl; lia)) (Nat.le_refl _))).
      * destruct (even_or_odd_decomp a') as [[m Hm] | [m Hm]].
        -- replace (S (S a')) with (2 * (m + 1)) by lia.
           pose proof (step_m3_z_even m 3 (pmWord j *> encToks ts) r) as Hs.
           assert (Hm3_1 : Exits P T2_lt T3_lt T4_any
                             (hR D (ones 1 *> ((wT ^^ (2 * m + 1)) *> (w01 5 *> r))) (pmWord j *> encToks ts))
                             ((wT ^^ (2 * m + 1)) *> (w01 5 *> r))).
           { destruct j as [|[|j'']].
             - eapply Exits_of_exit; [exact (step_m3_1_pm0 (encToks ts) _) |].
               right; right; left; split; [reflexivity |].
               exists 0, (W_z1 :: ts). split; [reflexivity | cbn [wt tokWt]; lia].
             - pose proof (step_m3_pm1 0 (encToks ts) ((wT ^^ (2 * m + 1)) *> (w01 5 *> r))) as Hs1.
               pose proof (mi_m3_r0 (P - 3) (IH (P - 3) ltac:(lia)) 3 ts
                 (wT *> (w01 1 *> ((wT ^^ (2 * m + 1)) *> (w01 5 *> r)))) ltac:(lia) eq_refl ltac:(lia)) as Hm3.
               eapply Exits_bind'; [exact (Exits_of_ev _ _ _ _ _ _ _ Hs1 Hm3) |].
               intros q1 l1 Hg1.
               assert (Hg1' : GoodExit (P - 3) T2_lt T3_st T4_any q1 l1)
                 by exact (goodExit_mono' _ _ Hg1 (Nat.le_refl _)).
               eapply Exits_bind'; [exact (mi_ret01_2_t (P - 3) (IH (P - 3) ltac:(lia)) T2_lt q1 l1 (w01 1 *> ((wT ^^ (2 * m + 1)) *> (w01 5 *> r))) Hg1') |].
               intros q2 l2 Hg2.
               exact (layer1_ret01_s_r1 P IH 1 (P - 3) T2_pm q2 l2 ((wT ^^ (2 * m + 1)) *> (w01 5 *> r)) eq_refl ltac:(lia) Hg2).
             - exact (Exits_mono' P P (m3_common_strict P IH 1 ltac:(lia) (W_pm (S (S j''))) ts _ ltac:(repeat split; discriminate)
                         ltac:(cbn [tokWt]; unfold bud13; simpl; lia)) (Nat.le_refl _)). }
           eapply Exits_bind'; [exact (Exits_of_ev _ _ _ _ _ _ _ Hs Hm3_1) |].
           intros q1 l1 Hg1.
           eapply Exits_bind'; [exact (layer1_ret01_s_2_pow P IH (2 * m + 1) T2_lt q1 l1 (w01 5 *> r) ltac:(lia) Hg1) |].
           intros q2 l2 Hg2.
           exact (layer7_ret01_s_r2_pm P IH 5 q2 l2 r eq_refl
                   (goodExit_mono' P P Hg2 (Nat.le_refl _))).
        -- replace (S (S a')) with (2 * (m + 1) + 1) by lia.
           pose proof (step_m3_z_odd m 3 (pmWord j *> encToks ts) r) as Hs.
           assert (Hm1_4 : Exits P T2_pm T3_lt T4_any
                             (hR B (ones 4 *> ((wT ^^ (2 * m + 1)) *> (w01 5 *> r))) (pmWord j *> encToks ts))
                             ((wT ^^ (2 * m + 1)) *> (w01 5 *> r))).
           { destruct j as [|j'].
             - pose proof (step_m1_pm0 3 (encToks ts) ((wT ^^ (2 * m + 1)) *> (w01 5 *> r))) as Hs1.
               pose proof (layer5_m3_r0 P IH 3 ltac:(lia) eq_refl ts (w01 5 *> ((wT ^^ (2 * m + 1)) *> (w01 5 *> r))) ltac:(lia)) as Hm3.
               eapply Exits_bind'; [exact (Exits_of_ev _ _ _ _ _ _ _ Hs1 Hm3) |].
               intros q1 l1 Hg1.
               exact (layer7_ret01_s_r2_pm P IH 5 q1 l1 ((wT ^^ (2 * m + 1)) *> (w01 5 *> r)) eq_refl
                       (goodExit_mono' P P Hg1 (Nat.le_refl _))).
             - exact (Exits_mono' P P (m1_common_strict P IH 4 ltac:(lia) (W_pm (S j')) ts _ ltac:(repeat split; discriminate)
                         ltac:(cbn [tokWt]; unfold bud13; simpl; lia)) (Nat.le_refl _)). }
           eapply Exits_bind'; [exact (Exits_of_ev _ _ _ _ _ _ _ Hs Hm1_4) |].
           intros q1 l1 Hg1.
           eapply Exits_bind'; [exact (layer1_ret01_s_2_pow P IH (2 * m + 1) T2_pm q1 l1 (w01 5 *> r) ltac:(lia) Hg1) |].
           intros q2 l2 Hg2.
           exact (layer7_ret01_s_r2_pm P IH 5 q2 l2 r eq_refl
                   (goodExit_mono' P P Hg2 (Nat.le_refl _))).
  - change ([S0; S0] *> encToks ts) with (encToks (W_b0 :: W_b0 :: ts)).
    destruct a as [|[|a']].
    + rewrite lpow_0; cbn [Str_app].
      exact (Exits_mono' P P (m3_common_strict P IH 4 ltac:(lia) W_b0 (W_b0 :: ts) r ltac:(repeat split; discriminate)
                ltac:(cbn [wt tokWt]; unfold bud13; simpl; lia)) (Nat.le_refl _)).
    + rewrite lpow_1.
      pose proof (step_m3_z 4 (encToks (W_b0 :: W_b0 :: ts)) r) as Hs.
      pose proof (step_m1_zero (encToks (W_b0 :: ts)) (ones 7 *> r)) as Hs2.
      exact (Exits_of_ev _ _ _ _ _ _ _ (ev_trans _ _ _ Hs Hs2)
              (Exits_mono' P P (layer2_m2_strict_0 P IH 8 ltac:(lia) ts r ltac:(rewrite (bud01_of_mod2 8 eq_refl); lia)) (Nat.le_refl _))).
    + destruct (even_or_odd_decomp a') as [[m Hm] | [m Hm]].
      * replace (S (S a')) with (2 * (m + 1)) by lia.
        pose proof (step_m3_z_even m 3 (encToks (W_b0 :: W_b0 :: ts)) r) as Hs.
        pose proof (m3_common_strict P IH 1 ltac:(lia) W_b0 (W_b0 :: ts) ((wT ^^ (2 * m + 1)) *> (w01 5 *> r))
          ltac:(repeat split; discriminate) ltac:(cbn [wt tokWt]; unfold bud13; simpl; lia)) as Hm3.
        eapply Exits_bind'; [exact (Exits_of_ev _ _ _ _ _ _ _ Hs Hm3) |].
        intros q1 l1 Hg1.
        eapply Exits_bind'; [exact (layer1_ret01_s_2_pow P IH (2 * m + 1) T2_lt q1 l1 (w01 5 *> r) ltac:(lia)
          (goodExit_mono' P P Hg1 (Nat.le_refl _))) |].
        intros q2 l2 Hg2.
        exact (layer7_ret01_s_r2_pm P IH 5 q2 l2 r eq_refl
                (goodExit_mono' P P Hg2 (Nat.le_refl _))).
      * replace (S (S a')) with (2 * (m + 1) + 1) by lia.
        pose proof (step_m3_z_odd m 3 (encToks (W_b0 :: W_b0 :: ts)) r) as Hs.
        pose proof (step_m1_zero (encToks (W_b0 :: ts)) (ones 4 *> ((wT ^^ (2 * m + 1)) *> (w01 5 *> r)))) as Hs2.
        pose proof (layer2_m2_strict_0 P IH 5 ltac:(lia) ts ((wT ^^ (2 * m + 1)) *> (w01 5 *> r))
          ltac:(rewrite (bud01_of_mod2 5 eq_refl); lia)) as Hm2.
        eapply Exits_bind'; [exact (Exits_of_ev _ _ _ _ _ _ _ (ev_trans _ _ _ Hs Hs2) Hm2) |].
        intros q1 l1 Hg1.
        eapply Exits_bind'; [exact (layer1_ret01_s_2_pow P IH (2 * m + 1) T2_lt q1 l1 (w01 5 *> r) ltac:(lia)
          (goodExit_mono' P P Hg1 (Nat.le_refl _))) |].
        intros q2 l2 Hg2.
        exact (layer7_ret01_s_r2_pm P IH 5 q2 l2 r eq_refl
                (goodExit_mono' P P Hg2 (Nat.le_refl _))).
  - change ([S0; S1] *> encToks ts) with (encToks (W_p01 :: ts)).
    destruct a as [|[|a']].
    + rewrite lpow_0; cbn [Str_app].
      exact (Exits_mono' P P (m3_common_strict P IH 4 ltac:(lia) W_p01 ts r ltac:(repeat split; discriminate)
                ltac:(cbn [tokWt]; unfold bud13; simpl; lia)) (Nat.le_refl _)).
    + rewrite lpow_1.
      pose proof (step_m3_z 4 (encToks (W_p01 :: ts)) r) as Hs.
      exact (Exits_of_ev _ _ _ _ _ _ _ Hs
              (Exits_mono' P P (m1_common_strict P IH 7 ltac:(lia) W_p01 ts r ltac:(repeat split; discriminate)
                  ltac:(cbn [tokWt]; unfold bud13; simpl; lia)) (Nat.le_refl _))).
    + destruct (even_or_odd_decomp a') as [[m Hm] | [m Hm]].
      * replace (S (S a')) with (2 * (m + 1)) by lia.
        pose proof (step_m3_z_even m 3 (encToks (W_p01 :: ts)) r) as Hs.
        pose proof (m3_common_strict P IH 1 ltac:(lia) W_p01 ts ((wT ^^ (2 * m + 1)) *> (w01 5 *> r))
          ltac:(repeat split; discriminate) ltac:(cbn [tokWt]; unfold bud13; simpl; lia)) as Hm3.
        eapply Exits_bind'; [exact (Exits_of_ev _ _ _ _ _ _ _ Hs Hm3) |].
        intros q1 l1 Hg1.
        eapply Exits_bind'; [exact (layer1_ret01_s_2_pow P IH (2 * m + 1) T2_lt q1 l1 (w01 5 *> r) ltac:(lia)
          (goodExit_mono' P P Hg1 (Nat.le_refl _))) |].
        intros q2 l2 Hg2.
        exact (layer7_ret01_s_r2_pm P IH 5 q2 l2 r eq_refl
                (goodExit_mono' P P Hg2 (Nat.le_refl _))).
      * replace (S (S a')) with (2 * (m + 1) + 1) by lia.
        pose proof (step_m3_z_odd m 3 (encToks (W_p01 :: ts)) r) as Hs.
        pose proof (m1_common_strict P IH 4 ltac:(lia) W_p01 ts ((wT ^^ (2 * m + 1)) *> (w01 5 *> r))
          ltac:(repeat split; discriminate) ltac:(cbn [tokWt]; unfold bud13; simpl; lia)) as Hm1.
        eapply Exits_bind'; [exact (Exits_of_ev _ _ _ _ _ _ _ Hs Hm1) |].
        intros q1 l1 Hg1.
        eapply Exits_bind'; [exact (layer1_ret01_s_2_pow P IH (2 * m + 1) T2_lt q1 l1 (w01 5 *> r) ltac:(lia)
          (goodExit_mono' P P Hg1 (Nat.le_refl _))) |].
        intros q2 l2 Hg2.
        exact (layer7_ret01_s_r2_pm P IH 5 q2 l2 r eq_refl
                (goodExit_mono' P P Hg2 (Nat.le_refl _))).
  - change ([S0; S1; S1] *> encToks ts) with (encToks (W_b0 :: W_p11 :: ts)).
    destruct a as [|[|a']].
    + rewrite lpow_0; cbn [Str_app].
      exact (Exits_mono' P P (m3_common_strict P IH 4 ltac:(lia) W_b0 (W_p11 :: ts) r ltac:(repeat split; discriminate)
                ltac:(cbn [wt tokWt]; unfold bud13; simpl; lia)) (Nat.le_refl _)).
    + rewrite lpow_1.
      pose proof (step_m3_z 4 (encToks (W_b0 :: W_p11 :: ts)) r) as Hs.
      pose proof (step_m1_zero (encToks (W_p11 :: ts)) (ones 7 *> r)) as Hs2.
      exact (Exits_of_ev _ _ _ _ _ _ _ (ev_trans _ _ _ Hs Hs2)
              (Exits_mono' P P (layer2_m2_strict_1 P IH 8 ltac:(lia) (W_b1 :: ts) r ltac:(rewrite (bud01_of_mod2 8 eq_refl); cbn [wt tokWt]; lia)) (Nat.le_refl _))).
    + destruct (even_or_odd_decomp a') as [[m Hm] | [m Hm]].
      * replace (S (S a')) with (2 * (m + 1)) by lia.
        pose proof (step_m3_z_even m 3 (encToks (W_b0 :: W_p11 :: ts)) r) as Hs.
        pose proof (m3_common_strict P IH 1 ltac:(lia) W_b0 (W_p11 :: ts) ((wT ^^ (2 * m + 1)) *> (w01 5 *> r))
          ltac:(repeat split; discriminate) ltac:(cbn [wt tokWt]; unfold bud13; simpl; lia)) as Hm3.
        eapply Exits_bind'; [exact (Exits_of_ev _ _ _ _ _ _ _ Hs Hm3) |].
        intros q1 l1 Hg1.
        eapply Exits_bind'; [exact (layer1_ret01_s_2_pow P IH (2 * m + 1) T2_lt q1 l1 (w01 5 *> r) ltac:(lia)
          (goodExit_mono' P P Hg1 (Nat.le_refl _))) |].
        intros q2 l2 Hg2.
        exact (layer7_ret01_s_r2_pm P IH 5 q2 l2 r eq_refl
                (goodExit_mono' P P Hg2 (Nat.le_refl _))).
      * replace (S (S a')) with (2 * (m + 1) + 1) by lia.
        pose proof (step_m3_z_odd m 3 (encToks (W_b0 :: W_p11 :: ts)) r) as Hs.
        pose proof (step_m1_zero (encToks (W_p11 :: ts)) (ones 4 *> ((wT ^^ (2 * m + 1)) *> (w01 5 *> r)))) as Hs2.
        pose proof (layer2_m2_strict_1 P IH 5 ltac:(lia) (W_b1 :: ts) ((wT ^^ (2 * m + 1)) *> (w01 5 *> r))
          ltac:(rewrite (bud01_of_mod2 5 eq_refl); cbn [wt tokWt]; lia)) as Hm2.
        eapply Exits_bind'; [exact (Exits_of_ev _ _ _ _ _ _ _ (ev_trans _ _ _ Hs Hs2) Hm2) |].
        intros q1 l1 Hg1.
        eapply Exits_bind'; [exact (layer1_ret01_s_2_pow P IH (2 * m + 1) T2_lt q1 l1 (w01 5 *> r) ltac:(lia)
          (goodExit_mono' P P Hg1 (Nat.le_refl _))) |].
        intros q2 l2 Hg2.
        exact (layer7_ret01_s_r2_pm P IH 5 q2 l2 r eq_refl
                (goodExit_mono' P P Hg2 (Nat.le_refl _))).
Qed.

Lemma layer8_ret01_t_2 (P : nat) (IH : forall P', P' < P -> MasterInv P')
    (t2 : Tag2) (qL : Q) (l r : side) (Hg : GoodExit P t2 T3_st T4_any qL l) :
  Exits P (joinPM t2) T3_lt T4_any (hL qL (w01 2 *> r) l) r.
Proof.
  destruct Hg as [[-> Hs2] | [[-> Hs3] | [[-> Hs4] | [-> Hs5]]]].
  - exact (Exits_mono' P P (layer1_ret01_s_2 P IH t2 C l r (or_introl (conj eq_refl Hs2))) (Nat.le_refl _)).
  - destruct Hs3 as [l' [-> [H4 Hst]]].
    exact (Exits_of_ev _ _ _ _ _ _ _ (ret01_q3 2 l' r)
            (Exits_mono' P P (layer8_m3_4_st P IH l' r H4 Hst) (Nat.le_refl _))).
  - exact (Exits_mono' P P (layer1_ret01_s_2 P IH t2 E l r (or_intror (or_intror (or_introl (conj eq_refl Hs4))))) (Nat.le_refl _)).
  - left. exact (ret01_q5_halts 2 l r).
Qed.

Lemma layer8_ret01_t_2_pow (P : nat) (IH : forall P', P' < P -> MasterInv P')
    (a : nat) (Ha : 1 <= a) (t2 : Tag2) (qL : Q) (l r : side)
    (Hg : GoodExit P t2 T3_st T4_any qL l) :
  Exits P (joinPM t2) T3_lt T4_any (hL qL ((wT ^^ a) *> r) l) r.
Proof.
  destruct a as [|[|a']]; [lia | |].
  - rewrite lpow_1. exact (layer8_ret01_t_2 P IH t2 qL l r Hg).
  - replace (S (S a')) with (S a' + 1) by lia. rewrite str_lpow_S.
    eapply Exits_bind'; [exact (layer8_ret01_t_2 P IH t2 qL l ((wT ^^ S a') *> r) Hg) |].
    intros q1 l1 Hg1.
    assert (Hjp : joinPM (joinPM t2) = joinPM t2) by (destruct t2; reflexivity).
    pose proof (layer1_ret01_s_2_pow P IH (S a') (joinPM t2) q1 l1 r ltac:(lia) Hg1) as Hrec.
    rewrite Hjp in Hrec.
    exact (Exits_mono' P P Hrec (Nat.le_refl _)).
Qed.

(* ---- Layer 9: m0_st, ret01_s_r2_st, m2_r2_ge5, m2_any ---- *)

Lemma layer9_m0_st (P : nat) (IH : forall P', P' < P -> MasterInv P')
    (l r : side) (Hst : SafeTail P l) :
  Exits P T2_st T3_st T4_any (hR A r l) r.
Proof.
  destruct Hst as [Hpm | [[a [ts [-> Hw]]] | [[a [ts [-> Hw]]] | [a [ts [-> Hw]]]]]].
  - exact (Exits_mono' P P (layer7_m0_pm P IH l r Hpm) (Nat.le_refl _)).
  - pose proof (step_m0_z_pow a ([S0; S0] *> encToks ts) r) as Hsz.
    pose proof (step_m0_00 (encToks ts) ((wT ^^ a) *> r)) as Hs0.
    pose proof (layer2_m2_2 P IH ts ((wT ^^ a) *> r) ltac:(lia)) as Hm2.
    destruct a as [|a'].
    + rewrite lpow_0 in Hs0, Hm2 |- *; cbn [Str_app] in Hs0, Hm2 |- *.
      exact (Exits_mono' P P (Exits_of_ev _ _ _ _ _ _ _ Hs0 Hm2) (Nat.le_refl _)).
    + eapply Exits_bind'; [exact (Exits_of_ev _ _ _ _ _ _ _ (ev_trans _ _ _ Hsz Hs0) Hm2) |].
      intros q1 l1 Hg1.
      exact (Exits_mono' P P (layer1_ret01_s_2_pow P IH (S a') T2_st q1 l1 r ltac:(lia)
                (goodExit_mono' P P Hg1 (Nat.le_refl _))) (Nat.le_refl _)).
  - pose proof (step_m0_z_pow a ([S0; S1] *> encToks ts) r) as Hsz.
    pose proof (step_m0_p01 (encToks ts) ((wT ^^ a) *> r)) as Hs0.
    pose proof (layer5_m1_r2 P IH 2 eq_refl ts ((wT ^^ a) *> r) ltac:(lia)) as Hm1.
    destruct a as [|a'].
    + rewrite lpow_0 in Hs0, Hm1 |- *; cbn [Str_app] in Hs0, Hm1 |- *.
      exact (Exits_mono' P P (Exits_of_ev _ _ _ _ _ _ _ Hs0 Hm1) (Nat.le_refl _)).
    + eapply Exits_bind'; [exact (Exits_of_ev _ _ _ _ _ _ _ (ev_trans _ _ _ Hsz Hs0) Hm1) |].
      intros q1 l1 Hg1.
      exact (Exits_mono' P P (layer8_ret01_t_2_pow P IH (S a') ltac:(lia) T2_lt q1 l1 r
                (goodExit_mono' P P Hg1 (Nat.le_refl _))) (Nat.le_refl _)).
  - pose proof (step_m0_z_pow a ([S0; S1; S1] *> encToks ts) r) as Hsz.
    pose proof (step_m0_011 (encToks ts) ((wT ^^ a) *> r)) as Hs0.
    assert (HP1 : wt ts + 7 < P) by lia.
    pose proof (mi_m1_r0 (wt ts + 7) (IH (wt ts + 7) HP1) 3 ts ((wT ^^ a) *> r) ltac:(lia) eq_refl (Nat.le_refl _)) as Hm1.
    destruct a as [|a'].
    + rewrite lpow_0 in Hs0, Hm1 |- *; cbn [Str_app] in Hs0, Hm1 |- *.
      exact (Exits_of_ev _ _ _ _ _ _ _ Hs0 (Exits_of_lt _ P HP1 _ _ _ _ _ _ _ _ Hm1)).
    + eapply Exits_bind'; [exact (Exits_of_ev _ _ _ _ _ _ _ (ev_trans _ _ _ Hsz Hs0)
        (Exits_of_lt _ P HP1 _ T2_lt _ T3_lt _ T4_any _ _ Hm1)) |].
      intros q1 l1 Hg1.
      exact (Exits_mono' P P (layer1_ret01_s_2_pow P IH (S a') T2_lt q1 l1 r ltac:(lia) Hg1) (Nat.le_refl _)).
Qed.

Lemma layer9_ret01_s_r2_st (P : nat) (IH : forall P', P' < P -> MasterInv P') :
  forall (n : nat) (qL : Q) (l r : side),
    n mod 3 = 2 -> GoodExit P T2_st T3_lt T4_any qL l ->
    Exits P T2_st T3_lt T4_any (hL qL (w01 n *> r) l) r.
Proof.
  refine (strong_ind _ _). intros n ih qL l r Hmod Hg.
  destruct Hg as [[-> Hs2] | [[-> Hs3] | [[-> Hs4] | [-> Hs5]]]].
  - destruct n as [|[|[|n']]]; [simpl in Hmod; lia | simpl in Hmod; lia | |].
    + exact (Exits_mono' P P (layer1_ret01_s_2 P IH T2_st C l r (or_introl (conj eq_refl Hs2))) (Nat.le_refl _)).
    + replace (S (S (S n'))) with (n' + 3) in Hmod |- * by lia.
      assert (Hm' : n' mod 3 = 2) by (destruct (mod3_cases n') as [H|[H|H]]; [mod3_lia | mod3_lia | exact H]).
      pose proof (ret01_ge3_q2 n' l r) as Hs.
      pose proof (layer9_m0_st P IH l (wT *> (w01 n' *> r)) Hs2) as Hm0.
      eapply Exits_bind'; [exact (Exits_of_ev _ _ _ _ _ _ _ Hs Hm0) |].
      intros q1 l1 Hg1.
      eapply Exits_bind'; [exact (layer8_ret01_t_2 P IH T2_st q1 l1 (w01 n' *> r) Hg1) |].
      intros q2 l2 Hg2.
      exact (ih n' ltac:(lia) q2 l2 r Hm' Hg2).
  - exact (Exits_mono' P P (layer7_ret01_s_r2_pm P IH n D l r Hmod (or_intror (or_introl (conj eq_refl Hs3)))) (Nat.le_refl _)).
  - exact (Exits_mono' P P (layer7_ret01_s_r2_pm P IH n E l r Hmod (or_intror (or_intror (or_introl (conj eq_refl Hs4))))) (Nat.le_refl _)).
  - left. exact (ret01_q5_halts n l r).
Qed.

Lemma layer9_m2_r2_ge5 (P : nat) (IH : forall P', P' < P -> MasterInv P')
    (k : nat) (Hk : 5 <= k) (Hmod : k mod 3 = 2) (ts : list WTok) (r : side)
    (Hw : wt ts + 8 <= P) :
  Exits P T2_pm T3_lt T4_any (hR C (ones k *> r) (encToks ts)) r.
Proof.
  destruct ts as [|t rest].
  - exact (Exits_mono' (bud2 k) P (exits_m2_default k ltac:(lia) r) ltac:(unfold bud2; rewrite (bud01_of_mod2 k Hmod); cbn [wt] in Hw; lia)).
  - set (k' := k - 3).
    assert (Hk_eq : k = k' + 3) by (unfold k'; lia).
    rewrite Hk_eq in Hmod |- *.
    assert (Hm' : k' mod 3 = 2) by (destruct (mod3_cases k') as [H|[H|H]]; [mod3_lia | mod3_lia | exact H]).
    destruct t as [| m | m | | | | |].
    2, 3, 5, 6, 7, 8:
      match goal with
      | |- context [encToks (?tok :: _)] =>
        exact (Exits_mono' P P (layer2_m2_common_other P IH (k' + 3) ltac:(lia) tok rest r ltac:(split; discriminate)
                  ltac:(unfold bud2; rewrite (bud01_of_mod2 (k' + 3) Hmod); cbn [wt] in Hw; lia)) (Nat.le_refl _))
      end.
    + pose proof (step_m2_ge3_z k' (encToks rest) r) as Hs.
      pose proof (layer5_m1_r2 P IH 2 eq_refl rest (wT *> (w01 k' *> r)) ltac:(cbn [wt tokWt] in Hw; lia)) as Hm1.
      eapply Exits_bind'; [exact (Exits_of_ev _ _ _ _ _ _ _ Hs Hm1) |].
      intros q1 l1 Hg1.
      eapply Exits_bind'; [exact (layer8_ret01_t_2 P IH T2_lt q1 l1 (w01 k' *> r)
        (goodExit_mono' P P Hg1 (Nat.le_refl _))) |].
      intros q2 l2 Hg2.
      exact (layer7_ret01_s_r2_pm P IH k' q2 l2 r Hm' Hg2).
    + pose proof (step_m2_ge3_z1 k' (encToks rest) r) as Hs.
      assert (HP1 : wt rest + 7 < P) by (cbn [wt tokWt] in Hw; lia).
      pose proof (mi_m1_r0 (wt rest + 7) (IH (wt rest + 7) HP1) 3 rest (wT *> (w01 k' *> r)) ltac:(lia) eq_refl (Nat.le_refl _)) as Hm1.
      eapply Exits_bind'; [exact (Exits_of_ev _ _ _ _ _ _ _ Hs Hm1) |].
      intros q1 l1 Hg1.
      eapply Exits_bind'; [exact (mi_ret01_2_t (wt rest + 7) (IH (wt rest + 7) HP1) T2_lt q1 l1 (w01 k' *> r)
        (goodExit_mono' _ _ Hg1 (Nat.le_refl _))) |].
      intros q2 l2 Hg2.
      pose proof (mi_ret01_any (wt rest + 7) (IH (wt rest + 7) HP1) k' (wt rest + 7) q2 l2 r
        ltac:(rewrite (bud01_of_mod2 k' Hm'); lia) (goodExit_to_any _ _ _ _ _ _ Hg2)) as Hrk.
      exact (Exits_of_lt _ P HP1 _ _ _ _ _ _ _ _ Hrk).
Qed.

Lemma layer9_m2_any (P : nat) (IH : forall P', P' < P -> MasterInv P')
    (k : nat) (Hk : 1 <= k) (ts : list WTok) (r : side) (Hw : wt ts + bud2 k <= P) :
  Exits P T2_any T3_any T4_any (hR C (ones k *> r) (encToks ts)) r.
Proof.
  destruct k as [|[|[|k']]]; [lia | | |].
  - exact (Exits_mono' P P (layer2_m2_1 P IH ts r ltac:(unfold bud2, bud01 in Hw; simpl in Hw; lia)) (Nat.le_refl _)).
  - exact (Exits_mono' P P (layer2_m2_2 P IH ts r ltac:(unfold bud2, bud01 in Hw; simpl in Hw; lia)) (Nat.le_refl _)).
  - destruct (mod3_cases (S (S (S k')))) as [Hm | [Hm | Hm]].
    + exact (Exits_mono' P P (layer2_m2_r0 P IH (S (S (S k'))) ltac:(lia) Hm ts r
                ltac:(unfold bud2 in Hw; rewrite (bud01_of_mod0 _ Hm) in Hw; exact Hw)) (Nat.le_refl _)).
    + assert (Hge4 : 4 <= S (S (S k'))).
      { destruct k'; [simpl in Hm; lia | lia]. }
      exact (Exits_mono' P P (layer2_m2_r1 P IH (S (S (S k'))) Hge4 Hm ts r
                ltac:(unfold bud2 in Hw; rewrite (bud01_of_mod1 _ Hm) in Hw; exact Hw)) (Nat.le_refl _)).
    + assert (Hge5 : 5 <= S (S (S k'))).
      { destruct k' as [|[|k'']]; try (simpl in Hm; lia); lia. }
      exact (Exits_mono' P P (layer9_m2_r2_ge5 P IH (S (S (S k'))) Hge5 Hm ts r
                ltac:(unfold bud2 in Hw; rewrite (bud01_of_mod2 _ Hm) in Hw; exact Hw)) (Nat.le_refl _)).
Qed.

(* ---- Layer 10: m1_nz_r1_ge4 ---- *)

Lemma layer10_m1_nz_r1_ge4 (P : nat) (IH : forall P', P' < P -> MasterInv P')
    (k : nat) (Hk : 4 <= k) (Hmod : k mod 3 = 1)
    (ts : list WTok) (Hnz : forall t rest, ts = t :: rest -> t <> W_z)
    (r : side) (Hw : wt ts + 4 <= P) :
  Exits P T2_st T3_lt T4_any (hR B (ones k *> r) (encToks ts)) r.
Proof.
  destruct ts as [|t rest].
  - exact (Exits_mono' (bud13 k) P (exits_m1_default k ltac:(lia) r) ltac:(rewrite (bud13_of_mod1 k Hmod); cbn [wt] in Hw; lia)).
  - destruct t as [| m | m | | | | |].
    + exfalso. exact (Hnz W_z rest eq_refl eq_refl).
    + destruct m as [|m'].
      * set (k' := k - 1).
        assert (Hk_eq : k = k' + 1) by (unfold k'; lia).
        rewrite Hk_eq in Hmod |- *.
        assert (Hm2 : (k' + 2) mod 3 = 2) by (destruct (mod3_cases k') as [H|[H|H]]; [mod3_lia | mod3_lia | mod3_lia]).
        pose proof (step_m1_pm0 k' (encToks rest) r) as Hs.
        pose proof (layer5_m3_r0 P IH 3 ltac:(lia) eq_refl rest (w01 (k' + 2) *> r) ltac:(cbn [wt tokWt] in Hw; lia)) as Hm3.
        eapply Exits_bind'; [exact (Exits_of_ev _ _ _ _ _ _ _ Hs Hm3) |].
        intros q1 l1 Hg1.
        exact (Exits_mono' P P (layer7_ret01_s_r2_pm P IH (k' + 2) q1 l1 r Hm2
                  (goodExit_mono' P P Hg1 (Nat.le_refl _))) (Nat.le_refl _)).
      * exact (Exits_mono' P P (m1_common_strict P IH k ltac:(lia) (W_pm (S m')) rest r ltac:(repeat split; discriminate)
                  ltac:(rewrite (bud13_of_mod1 k Hmod); exact Hw)) (Nat.le_refl _)).
    + exact (Exits_mono' P P (m1_common_strict P IH k ltac:(lia) (W_hm m) rest r ltac:(repeat split; discriminate)
                ltac:(rewrite (bud13_of_mod1 k Hmod); exact Hw)) (Nat.le_refl _)).
    + destruct k as [|[|[|[|[|k']]]]]; try lia.
      * eapply Exits_of_exit; [exact (step_m1_4_z1 (encToks rest) r) |].
        left; split; [reflexivity |]. right; left.
        exists 2, rest. split; [reflexivity | cbn [wt tokWt] in Hw; lia].
      * replace (S (S (S (S (S k'))))) with (k' + 5) in Hmod |- * by lia.
        assert (Hm' : k' mod 3 = 2) by (destruct (mod3_cases k') as [H|[H|H]]; [mod3_lia | mod3_lia | exact H]).
        pose proof (step_m1_ge5_z1 k' (encToks rest) r) as Hs.
        pose proof (layer2_m2_2 P IH rest (wT *> (wT *> (w01 k' *> r))) ltac:(cbn [wt tokWt] in Hw; lia)) as Hm2.
        eapply Exits_bind'; [exact (Exits_of_ev _ _ _ _ _ _ _ Hs Hm2) |].
        intros q1 l1 Hg1.
        pose proof (layer1_ret01_s_2_pow P IH 2 T2_st q1 l1 (w01 k' *> r) ltac:(lia)
          (goodExit_mono' P P Hg1 (Nat.le_refl _))) as Hrt.
        rewrite wT_pow_2 in Hrt.
        eapply Exits_bind'; [exact Hrt |].
        intros q2 l2 Hg2.
        exact (layer9_ret01_s_r2_st P IH k' q2 l2 r Hm'
                (goodExit_mono' P P Hg2 (Nat.le_refl _))).
    + pose proof (step_m1_zero (encToks rest) (ones k *> r)) as Hs.
      change (S1 >> (ones k *> r)) with (ones (S k) *> r) in Hs.
      assert (Hm1 : S k mod 3 = 2) by mod3_lia.
      exact (Exits_of_ev _ _ _ _ _ _ _ Hs
              (Exits_mono' P P (layer9_m2_r2_ge5 P IH (S k) ltac:(lia) Hm1 rest r ltac:(cbn [wt tokWt] in Hw; lia)) (Nat.le_refl _))).
    + exact (Exits_mono' P P (m1_common_strict P IH k ltac:(lia) W_b1 rest r ltac:(repeat split; discriminate)
                ltac:(rewrite (bud13_of_mod1 k Hmod); exact Hw)) (Nat.le_refl _)).
    + exact (Exits_mono' P P (m1_common_strict P IH k ltac:(lia) W_p01 rest r ltac:(repeat split; discriminate)
                ltac:(rewrite (bud13_of_mod1 k Hmod); exact Hw)) (Nat.le_refl _)).
    + exact (Exits_mono' P P (m1_common_strict P IH k ltac:(lia) W_p11 rest r ltac:(repeat split; discriminate)
                ltac:(rewrite (bud13_of_mod1 k Hmod); exact Hw)) (Nat.le_refl _)).
Qed.

(* ---- Layer 11: Full M1(3m+4) and Full M3(3m+1) ---- *)

Lemma layer11_m1_r1_ge4 (P : nat) (IH : forall P', P' < P -> MasterInv P')
    (k : nat) (Hk : 4 <= k) (Hmod : k mod 3 = 1) (ts : list WTok) (r : side) (Hw : wt ts + 4 <= P) :
  Exits P T2_st T3_lt T4_any (hR B (ones k *> r) (encToks ts)) r.
Proof.
  destruct (stripZ_spec ts) as [Hstrip [Hwt Hnz]].
  set (a := fst (stripZ ts)) in *.
  set (rest := snd (stripZ ts)) in *.
  rewrite Hstrip; rewrite Hwt in Hw.
  destruct a as [|a'].
  - rewrite lpow_0; cbn [Str_app]. exact (layer10_m1_nz_r1_ge4 P IH k Hk Hmod rest Hnz r Hw).
  - set (k' := k - 2).
    assert (Hk_eq : k = k' + 2) by (unfold k'; lia).
    rewrite Hk_eq in Hmod |- *.
    assert (Hm' : k' mod 3 = 2) by (destruct (mod3_cases k') as [H|[H|H]]; [mod3_lia | mod3_lia | exact H]).
    destruct (even_or_odd_decomp a') as [[m Hm] | [m Hm]].
    + replace (S a') with (2 * m + 1) by lia.
      pose proof (step_m1_z_odd m k' (encToks rest) r) as Hs.
      pose proof (layer7_m3_nz_r1 P IH 1 eq_refl rest Hnz ((wT ^^ (2 * m + 1)) *> (w01 k' *> r)) Hw) as Hm3.
      eapply Exits_bind'; [exact (Exits_of_ev _ _ _ _ _ _ _ Hs Hm3) |].
      intros q1 l1 Hg1.
      eapply Exits_bind'; [exact (layer8_ret01_t_2_pow P IH (2 * m + 1) ltac:(lia) T2_lt q1 l1 (w01 k' *> r) Hg1) |].
      intros q2 l2 Hg2.
      exact (Exits_mono' P P (layer7_ret01_s_r2_pm P IH k' q2 l2 r Hm' Hg2) (Nat.le_refl _)).
    + replace (S a') with (2 * (m + 1)) by lia.
      pose proof (step_m1_z_even m k' (encToks rest) r) as Hs.
      pose proof (layer10_m1_nz_r1_ge4 P IH 4 ltac:(lia) eq_refl rest Hnz ((wT ^^ (2 * m + 1)) *> (w01 k' *> r)) Hw) as Hm1.
      eapply Exits_bind'; [exact (Exits_of_ev _ _ _ _ _ _ _ Hs Hm1) |].
      intros q1 l1 Hg1.
      eapply Exits_bind'; [exact (layer1_ret01_s_2_pow P IH (2 * m + 1) T2_st q1 l1 (w01 k' *> r) ltac:(lia) Hg1) |].
      intros q2 l2 Hg2.
      exact (layer9_ret01_s_r2_st P IH k' q2 l2 r Hm'
              (goodExit_mono' P P Hg2 (Nat.le_refl _))).
Qed.

Lemma layer11_m3_r1 (P : nat) (IH : forall P', P' < P -> MasterInv P')
    (k : nat) (Hmod : k mod 3 = 1) (ts : list WTok) (r : side) (Hw : wt ts + 4 <= P) :
  Exits P T2_st T3_st T4_any (hR D (ones k *> r) (encToks ts)) r.
Proof.
  destruct (stripZ_spec ts) as [Hstrip [Hwt Hnz]].
  set (a := fst (stripZ ts)) in *.
  set (rest := snd (stripZ ts)) in *.
  rewrite Hstrip; rewrite Hwt in Hw.
  destruct a as [|[|a']].
  - rewrite lpow_0; cbn [Str_app].
    exact (Exits_mono' P P (layer7_m3_nz_r1 P IH k Hmod rest Hnz r Hw) (Nat.le_refl _)).
  - rewrite lpow_1.
    assert (Hk1 : 1 <= k) by (destruct k; [simpl in Hmod; lia | lia]).
    pose proof (step_m3_z k (encToks rest) r) as Hs.
    exact (Exits_of_ev _ _ _ _ _ _ _ Hs
            (Exits_mono' P P (layer10_m1_nz_r1_ge4 P IH (k + 3) ltac:(lia) ltac:(mod3_lia) rest Hnz r Hw) (Nat.le_refl _))).
  - assert (Hk1 : 1 <= k) by (destruct k; [simpl in Hmod; lia | lia]).
    set (k' := k - 1).
    assert (Hk_eq : k = k' + 1) by (unfold k'; lia).
    rewrite Hk_eq in Hmod |- *.
    assert (Hm2 : (k' + 2) mod 3 = 2) by (destruct (mod3_cases k') as [H|[H|H]]; [mod3_lia | mod3_lia | mod3_lia]).
    destruct (even_or_odd_decomp a') as [[m Hm] | [m Hm]].
    + replace (S (S a')) with (2 * (m + 1)) by lia.
      pose proof (step_m3_z_even m k' (encToks rest) r) as Hs.
      pose proof (layer7_m3_nz_r1 P IH 1 eq_refl rest Hnz ((wT ^^ (2 * m + 1)) *> (w01 (k' + 2) *> r)) Hw) as Hm3.
      eapply Exits_bind'; [exact (Exits_of_ev _ _ _ _ _ _ _ Hs Hm3) |].
      intros q1 l1 Hg1.
      eapply Exits_bind'; [exact (layer8_ret01_t_2_pow P IH (2 * m + 1) ltac:(lia) T2_lt q1 l1 (w01 (k' + 2) *> r) Hg1) |].
      intros q2 l2 Hg2.
      exact (Exits_mono' P P (layer7_ret01_s_r2_pm P IH (k' + 2) q2 l2 r Hm2 Hg2) (Nat.le_refl _)).
    + replace (S (S a')) with (2 * (m + 1) + 1) by lia.
      pose proof (step_m3_z_odd m k' (encToks rest) r) as Hs.
      pose proof (layer10_m1_nz_r1_ge4 P IH 4 ltac:(lia) eq_refl rest Hnz ((wT ^^ (2 * m + 1)) *> (w01 (k' + 2) *> r)) Hw) as Hm1.
      eapply Exits_bind'; [exact (Exits_of_ev _ _ _ _ _ _ _ Hs Hm1) |].
      intros q1 l1 Hg1.
      eapply Exits_bind'; [exact (layer1_ret01_s_2_pow P IH (2 * m + 1) T2_st q1 l1 (w01 (k' + 2) *> r) ltac:(lia) Hg1) |].
      intros q2 l2 Hg2.
      exact (Exits_mono' P P (layer9_ret01_s_r2_st P IH (k' + 2) q2 l2 r Hm2
                (goodExit_mono' P P Hg2 (Nat.le_refl _))) (Nat.le_refl _)).
Qed.

(* ---- Layers 12 & 13: M0_nz, Full M0, ret01_any, and master_theorem ---- *)

Lemma layer12_m0_nz (P : nat) (IH : forall P', P' < P -> MasterInv P')
    (ts : list WTok) (Hnz : forall t rest, ts = t :: rest -> t <> W_z)
    (r : side) (Hw : wt ts <= P) :
  Exits P T2_any T3_st T4_any (hR A r (encToks ts)) r.
Proof.
  destruct ts as [|t rest].
  - eapply Exits_of_exit; [exact (step_m0_nil r) |].
    left; split; [reflexivity |]. exists [W_z]. split; [reflexivity | cbn [wt tokWt]; lia].
  - destruct t as [| m | m | | | | |].
    + exfalso. exact (Hnz W_z rest eq_refl eq_refl).
    + assert (Hpm : SafeTailPM P (pmWord m *> encToks rest)).
      { right. exists 0, m, rest. split; [rewrite lpow_0; reflexivity | cbn [wt tokWt] in Hw; lia]. }
      exact (Exits_mono' P P (layer7_m0_pm P IH _ r Hpm) (Nat.le_refl _)).
    + pose proof (step_m0_hm m (encToks rest) r) as Hs.
      destruct (toks_00_ones_2m_01 m rest) as [ts' [Hts' Hwt']].
      rewrite Hts' in Hs.
      eapply Exits_of_exit; [exact Hs |].
      left; split; [reflexivity |]. exists ts'. split; [reflexivity | cbn [wt tokWt] in Hw; lia].
    + pose proof (step_m0_z1 (encToks rest) r) as Hs.
      pose proof (layer11_m3_r1 P IH 1 eq_refl rest (wT *> r) ltac:(cbn [wt tokWt] in Hw; lia)) as Hm3.
      eapply Exits_bind'; [exact (Exits_of_ev _ _ _ _ _ _ _ Hs Hm3) |].
      intros q1 l1 Hg1.
      exact (Exits_mono' P P (layer8_ret01_t_2 P IH T2_st q1 l1 r Hg1) (Nat.le_refl _)).
    + pose proof (step_m0_zero (encToks rest) r) as Hs.
      exact (Exits_of_ev _ _ _ _ _ _ _ Hs
              (Exits_mono' P P (layer8_m1_1 P IH rest r ltac:(cbn [wt tokWt] in Hw; lia)) (Nat.le_refl _))).
    + pose proof (step_m0_one (encToks rest) r) as Hs.
      assert (HP1 : wt rest + 4 < P) by (cbn [wt tokWt] in Hw; lia).
      exact (Exits_of_ev _ _ _ _ _ _ _ Hs
              (Exits_of_lt _ P HP1 _ _ _ _ _ _ _ _
                (mi_m3_r1 (wt rest + 4) (IH (wt rest + 4) HP1) 1 rest r eq_refl (Nat.le_refl _)))).
    + pose proof (step_m0_p01 (encToks rest) r) as Hs.
      exact (Exits_of_ev _ _ _ _ _ _ _ Hs
              (Exits_mono' P P (layer5_m1_r2 P IH 2 eq_refl rest r ltac:(cbn [wt tokWt] in Hw; lia)) (Nat.le_refl _))).
    + eapply Exits_of_exit; [exact (step_m0_p11 (encToks rest) r) |].
      left; split; [reflexivity |]. exists (W_b0 :: W_b0 :: rest). split; [reflexivity | cbn [wt tokWt] in Hw |- *; lia].
Qed.

Lemma layer13_m0 (P : nat) (IH : forall P', P' < P -> MasterInv P')
    (ts : list WTok) (r : side) (Hw : wt ts <= P) :
  Exits P T2_any T3_st T4_any (hR A r (encToks ts)) r.
Proof.
  destruct (stripZ_spec ts) as [Hstrip [Hwt Hnz]].
  set (a := fst (stripZ ts)) in *.
  set (rest := snd (stripZ ts)) in *.
  rewrite Hstrip; rewrite Hwt in Hw.
  destruct a as [|a'].
  - rewrite lpow_0; cbn [Str_app]. exact (layer12_m0_nz P IH rest Hnz r Hw).
  - pose proof (step_m0_z_pow (S a') (encToks rest) r) as Hsz.
    pose proof (layer12_m0_nz P IH rest Hnz ((wT ^^ S a') *> r) Hw) as Hm0.
    eapply Exits_bind'; [exact (Exits_of_ev _ _ _ _ _ _ _ Hsz Hm0) |].
    intros q1 l1 Hg1.
    exact (Exits_mono' P P (layer8_ret01_t_2_pow P IH (S a') ltac:(lia) T2_any q1 l1 r Hg1) (Nat.le_refl _)).
Qed.

Lemma layer13_ret01_s_r2_any (P : nat) (IH : forall P', P' < P -> MasterInv P') :
  forall (n : nat) (qL : Q) (l r : side),
    n mod 3 = 2 -> GoodExit P T2_any T3_lt T4_any qL l ->
    Exits P T2_any T3_lt T4_any (hL qL (w01 n *> r) l) r.
Proof.
  refine (strong_ind _ _). intros n ih qL l r Hmod Hg.
  destruct Hg as [[-> Hs2] | [[-> Hs3] | [[-> Hs4] | [-> Hs5]]]].
  - destruct n as [|[|[|n']]]; [simpl in Hmod; lia | simpl in Hmod; lia | |].
    + exact (Exits_mono' P P (layer1_ret01_s_2 P IH T2_any C l r (or_introl (conj eq_refl Hs2))) (Nat.le_refl _)).
    + replace (S (S (S n'))) with (n' + 3) in Hmod |- * by lia.
      assert (Hm' : n' mod 3 = 2) by (destruct (mod3_cases n') as [H|[H|H]]; [mod3_lia | mod3_lia | exact H]).
      destruct Hs2 as [ts [-> Hw]].
      pose proof (ret01_ge3_q2 n' (encToks ts) r) as Hs.
      pose proof (layer13_m0 P IH ts (wT *> (w01 n' *> r)) Hw) as Hm0.
      eapply Exits_bind'; [exact (Exits_of_ev _ _ _ _ _ _ _ Hs Hm0) |].
      intros q1 l1 Hg1.
      eapply Exits_bind'; [exact (layer8_ret01_t_2 P IH T2_any q1 l1 (w01 n' *> r) Hg1) |].
      intros q2 l2 Hg2.
      exact (ih n' ltac:(lia) q2 l2 r Hm' Hg2).
  - exact (Exits_mono' P P (layer7_ret01_s_r2_pm P IH n D l r Hmod (or_intror (or_introl (conj eq_refl Hs3)))) (Nat.le_refl _)).
  - exact (Exits_mono' P P (layer7_ret01_s_r2_pm P IH n E l r Hmod (or_intror (or_intror (or_introl (conj eq_refl Hs4))))) (Nat.le_refl _)).
  - left. exact (ret01_q5_halts n l r).
Qed.

Lemma layer13_ret01_any (P : nat) (IH : forall P', P' < P -> MasterInv P')
    (n B : nat) (qL : Q) (l r : side)
    (HB : B + bud01 n <= P) (Hg : GoodExit B T2_any T3_any T4_any qL l) :
  Exits P T2_any T3_any T4_any (hL qL (w01 n *> r) l) r.
Proof.
  destruct (mod3_cases n) as [Hm | [Hm | Hm]].
  - rewrite (bud01_of_mod0 n Hm) in HB.
    exact (Exits_mono' P P (layer6_ret01_f_r0 P IH n B Hm HB qL l r Hg) (Nat.le_refl _)).
  - rewrite (bud01_of_mod1 n Hm) in HB.
    exact (Exits_mono' P P (layer6_ret01_f_r1 P IH n B Hm HB qL l r Hg) (Nat.le_refl _)).
  - rewrite (bud01_of_mod2 n Hm) in HB.
    pose proof (goodExit_mono' B P Hg ltac:(lia)) as HgP.
    destruct HgP as [[-> Hs2] | [[-> Hs3] | [[-> Hs4] | [-> Hs5]]]].
    + exact (Exits_mono' P P (layer13_ret01_s_r2_any P IH n C l r Hm (or_introl (conj eq_refl Hs2))) (Nat.le_refl _)).
    + destruct Hs3 as [ts [-> Hw]].
      exact (Exits_of_ev _ _ _ _ _ _ _ (ret01_q3 n (encToks ts) r)
              (Exits_mono' P P (layer11_m3_r1 P IH (n + 2) ltac:(mod3_lia) ts r ltac:(lia)) (Nat.le_refl _))).
    + exact (Exits_mono' P P (layer13_ret01_s_r2_any P IH n E l r Hm (or_intror (or_intror (or_introl (conj eq_refl Hs4))))) (Nat.le_refl _)).
    + left. exact (ret01_q5_halts n l r).
Qed.

Theorem master_theorem (P : nat) : MasterInv P.
Proof.
  refine (strong_ind _ _ P). intros P' IH.
  exact (mkMasterInv P'
    (layer13_m0 P' IH)
    (layer7_m0_pm P' IH)
    (layer9_m0_st P' IH)
    (layer8_m1_1 P' IH)
    (fun k ts r Hm Hw => layer5_m1_r2 P' IH k Hm ts r Hw)
    (fun k ts r Hk Hm Hw => layer5_m1_r0 P' IH k Hk Hm ts r Hw)
    (fun k ts r Hk Hm Hw => layer11_m1_r1_ge4 P' IH k Hk Hm ts r Hw)
    (layer2_m2_2 P' IH)
    (fun k ts r Hk Hw => layer9_m2_any P' IH k Hk ts r Hw)
    (fun k ts r Hm Hw => layer11_m3_r1 P' IH k Hm ts r Hw)
    (fun k ts r Hm Hw => layer5_m3_r2 P' IH k Hm ts r Hw)
    (fun k ts r Hk Hm Hw => layer5_m3_r0 P' IH k Hk Hm ts r Hw)
    (layer8_m3_4_st P' IH)
    (layer13_ret01_any P' IH)
    (fun n B qL l r Hm HB Hg => layer6_ret01_f_r1 P' IH n B Hm HB qL l r Hg)
    (layer8_ret01_t_2 P' IH)
    (fun k B qL l r Hk HB Hg => layer6_ret1_any P' IH k B Hk HB qL l r Hg)).
Qed.

(* ---- Section 20: sweep_wT_pow, SafeM, stepUC_safeM, stepU0_safeM ---- *)

Definition SafeM (M : nat) (l : side) : Prop :=
  exists (B w : nat) (ts : list WTok),
    M + 2 * w <= B /\ l = (wZ ^^ B) *> encToks ts /\ wt ts <= w.

Lemma pm_prepend_helper (j : nat) (ts : list WTok) :
  [S0; S1; S1] *> (ones (2 * j) *> ([S0; S1] *> encToks ts)) = encToks (W_pm j :: ts).
Proof.
  cbn [encToks tokBits]. unfold pmWord.
  replace (2 * (j + 1)) with (2 + 2 * j) by lia.
  rewrite ones_add. cbn [ones app Str_app]. rewrite !app_str. reflexivity.
Qed.

Lemma sweep_wT_pow : forall (w B : nat) (qL : Q) (l r : side),
  2 * w + 2 <= B -> GoodExit w T2_any T3_st T4_any qL l ->
  halts tm766 (hL qL ((wT ^^ B) *> r) l) \/
  exists l', hL qL ((wT ^^ B) *> r) l -->* hL C r l' /\ SafeM (B - 2 * w - 2) l'.
Proof.
  refine (strong_ind _ _). intros w ih B qL l r HB Hg.
  destruct Hg as [[-> Hs2] | [[-> Hs3] | [[-> Hs4] | [-> Hs5]]]].
  - destruct Hs2 as [ts [-> Hw]].
    right. exists ((wZ ^^ B) *> encToks ts). split; [exact (ret01_2_q2_pow B _ r) |].
    exists B, w, ts. repeat split; [lia | exact Hw].
  - set (B1 := B - 1).
    assert (HB_eq : B = B1 + 1) by (unfold B1; lia).
    rewrite HB_eq, str_lpow_S.
    pose proof (mi_ret01_2_t w (master_theorem w) T2_any D l ((wT ^^ B1) *> r) (or_intror (or_introl (conj eq_refl Hs3)))) as H1.
    destruct H1 as [Hh | [q1 [l1 [Hr1 Hg1]]]]; [left; exact Hh |].
    destruct Hg1 as [[-> Hs2'] | [[-> Hs3'] | [[-> Hs4'] | [-> Hs5']]]].
    + destruct Hs2' as [ts [-> Hw]].
      right. exists ((wZ ^^ B1) *> encToks ts).
      split; [exact (ev_trans _ _ _ Hr1 (ret01_2_q2_pow B1 _ r)) |].
      exists B1, w, ts. repeat split; [lia | exact Hw].
    + destruct Hs3' as [ts [-> Hw]].
      set (B2 := B1 - 1).
      assert (HB1_eq : B1 = B2 + 1) by (unfold B2; lia).
      rewrite HB1_eq, str_lpow_S in Hr1 |- *.
      pose proof (ret01_q3 2 (encToks ts) ((wT ^^ B2) *> r)) as Hstep2.
      pose proof (mi_m3_r1 (w - 1) (master_theorem (w - 1)) 4 ts ((wT ^^ B2) *> r) eq_refl ltac:(lia)) as Hm3.
      destruct (Exits_of_ev _ _ _ _ _ _ _ (ev_trans _ _ _ Hr1 Hstep2) Hm3) as [Hh2 | [q2 [l2 [Hr2 Hg2]]]]; [left; exact Hh2 |].
      assert (Hg2' : GoodExit (w - 1) T2_any T3_st T4_any q2 l2)
        by exact (goodExit_mono' _ _ Hg2 (Nat.le_refl _)).
      destruct (ih (w - 1) ltac:(lia) B2 q2 l2 r ltac:(lia) Hg2') as [Hh3 | [l' [Hr3 HsM]]].
      * left. exact (evstep_halts _ _ Hr2 Hh3).
      * right. exists l'. split; [exact (ev_trans _ _ _ Hr2 Hr3) |].
        destruct HsM as [Bf [wf [tsf [HM [Hlf Hwf]]]]].
        exists Bf, wf, tsf. repeat split; [lia | exact Hlf | exact Hwf].
    + destruct Hs4' as [j [ts [-> Hw]]].
      set (B2 := B1 - 1).
      assert (HB1_eq : B1 = B2 + 1) by (unfold B2; lia).
      rewrite HB1_eq, str_lpow_S in Hr1 |- *.
      pose proof (ret01_2_q4 (ones (2 * j) *> ([S0; S1] *> encToks ts)) ((wT ^^ B2) *> r)) as Hstep2.
      rewrite pm_prepend_helper in Hstep2.
      right. exists ((wZ ^^ B2) *> encToks (W_pm j :: ts)).
      split; [exact (ev_trans _ _ _ (ev_trans _ _ _ Hr1 Hstep2) (ret01_2_q2_pow B2 _ r)) |].
      exists B2, w, (W_pm j :: ts). repeat split; [lia | cbn [wt tokWt]; lia].
    + set (B2 := B1 - 1).
      assert (HB1_eq : B1 = B2 + 1) by (unfold B2; lia).
      rewrite HB1_eq, str_lpow_S in Hr1 |- *.
      left. exact (evstep_halts _ _ Hr1 (ret01_q5_halts 2 l1 ((wT ^^ B2) *> r))).
  - destruct Hs4 as [j [ts [-> Hw]]].
    set (B1 := B - 1).
    assert (HB_eq : B = B1 + 1) by (unfold B1; lia).
    rewrite HB_eq, str_lpow_S.
    pose proof (ret01_2_q4 (ones (2 * j) *> ([S0; S1] *> encToks ts)) ((wT ^^ B1) *> r)) as Hstep1.
    rewrite pm_prepend_helper in Hstep1.
    right. exists ((wZ ^^ B1) *> encToks (W_pm j :: ts)).
    split; [exact (ev_trans _ _ _ Hstep1 (ret01_2_q2_pow B1 _ r)) |].
    exists B1, w, (W_pm j :: ts). repeat split; [lia | cbn [wt tokWt]; lia].
  - set (B1 := B - 1).
    assert (HB_eq : B = B1 + 1) by (unfold B1; lia).
    rewrite HB_eq, str_lpow_S.
    left. exact (ret01_q5_halts 2 l ((wT ^^ B1) *> r)).
Qed.

Lemma cross_wF_safeM (M : nat) (HM : 1 <= M) (l : side) (Hs : SafeM (M + 1) l) (r : side) :
  halts tm766 (hL C ([S0; S1; S1; S1; S1] *> r) l) \/
  exists l', hL C ([S0; S1; S1; S1; S1] *> r) l -->* cfgE ([S0; S1] *> l') r /\ SafeM M l'.
Proof.
  destruct Hs as [B [w [ts [HBw [-> Hwt]]]]].
  pose proof (ret01_ge3_q2 1 ((wZ ^^ B) *> encToks ts) r) as H1.
  pose proof (step_m0_z_pow B (encToks ts) (wT *> (w01 1 *> r))) as H2.
  rewrite <- str_lpow_comm, <- str_lpow_S in H2.
  pose proof (mi_m0 w (master_theorem w) ts ((wT ^^ (B + 1)) *> (w01 1 *> r)) Hwt) as Hm0.
  destruct (Exits_of_ev _ _ _ _ _ _ _ (ev_trans _ _ _ H1 H2) Hm0) as [Hh | [q1 [l1 [Hr1 Hg1]]]]; [left; exact Hh |].
  destruct (sweep_wT_pow w (B + 1) q1 l1 (w01 1 *> r) ltac:(lia) Hg1) as [Hh2 | [l' [Hr2 Hs']]].
  - left. exact (evstep_halts _ _ Hr1 Hh2).
  - pose proof (ret01_1_q2 l' r) as H3.
    right. exists l'. split; [exact (ev_trans _ _ _ (ev_trans _ _ _ Hr1 Hr2) H3) |].
    destruct Hs' as [Bf [wf [tsf [HMf [Hlf Hwf]]]]].
    exists Bf, wf, tsf. repeat split; [lia | exact Hlf | exact Hwf].
Qed.

Lemma stepUC_safeM (M : nat) (HM : 2 <= M) (l : side) (Hs : SafeM (M + 3) l) (r : side) :
  halts tm766 (cfgC l ([S0; S1; S1; S1; S1] *> r)) \/
  exists l', cfgC l ([S0; S1; S1; S1; S1] *> r) -->* cfgE ([S0; S1] *> l') r /\ SafeM M l'.
Proof.
  destruct Hs as [B [w [ts [HBw [-> Hwt]]]]].
  pose proof (step_m0_z_pow B (encToks ts) ([S0; S1; S1; S1; S1] *> r)) as H1.
  pose proof (mi_m0 w (master_theorem w) ts ((wT ^^ B) *> ([S0; S1; S1; S1; S1] *> r)) Hwt) as Hm0.
  destruct (Exits_of_ev _ _ _ _ _ _ _ H1 Hm0) as [Hh | [q1 [l1 [Hr1 Hg1]]]]; [left; exact Hh |].
  destruct (sweep_wT_pow w B q1 l1 ([S0; S1; S1; S1; S1] *> r) ltac:(lia) Hg1) as [Hh2 | [l2 [Hr2 Hs2]]].
  - left. exact (evstep_halts _ _ Hr1 Hh2).
  - assert (Hs2' : SafeM (M + 1) l2).
    { destruct Hs2 as [B2 [w2 [ts2 [H2 [Hl2 Hw2]]]]].
      exists B2, w2, ts2. repeat split; [lia | exact Hl2 | exact Hw2]. }
    destruct (cross_wF_safeM M ltac:(lia) l2 Hs2' r) as [Hh3 | [l' [Hr3 Hs']]].
    + left. exact (evstep_halts _ _ (ev_trans _ _ _ Hr1 Hr2) Hh3).
    + right. exists l'. split; [exact (ev_trans _ _ _ (ev_trans _ _ _ Hr1 Hr2) Hr3) | exact Hs'].
Qed.

Lemma stepU0_safeM (M : nat) (HM : 2 <= M) (l : side) (Hs : SafeM (M + 12) l) (r : side) :
  halts tm766 (cfgC ([S0; S0; S1; S1] *> l) ([S0; S1; S1; S1; S1] *> r)) \/
  exists l', cfgC ([S0; S0; S1; S1] *> l) ([S0; S1; S1; S1; S1] *> r) -->* cfgE ([S0; S1] *> l') r /\ SafeM M l'.
Proof.
  destruct Hs as [B [w [ts [HBw [-> Hwt]]]]].
  pose proof (step_m0_z1 ((wZ ^^ B) *> encToks ts) ([S0; S1; S1; S1; S1] *> r)) as H1.
  set (B' := B - 2).
  assert (HB_eq : B = B' + 2) by (unfold B'; lia).
  rewrite HB_eq in H1, HBw |- *.
  destruct (even_or_odd_decomp B') as [[m Hm] | [m Hm]].
  - replace (B' + 2) with (2 * (m + 1)) in H1, HBw |- * by lia.
    pose proof (step_m3_z_even m 0 (encToks ts) (wT *> ([S0; S1; S1; S1; S1] *> r))) as H2.
    change (w01 (0 + 2)) with wT in H2.
    rewrite <- str_lpow_comm, <- str_lpow_S, <- str_lpow_comm, <- str_lpow_S in H2.
    replace (2 * m + 1 + 1 + 1) with (2 * m + 3) in H2 by lia.
    pose proof (mi_m3_r1 (w + 4) (master_theorem (w + 4)) 1 ts
      ((wT ^^ (2 * m + 3)) *> ([S0; S1; S1; S1; S1] *> r)) eq_refl ltac:(lia)) as Hm3.
    destruct (Exits_of_ev _ _ _ _ _ _ _ (ev_trans _ _ _ H1 H2) Hm3) as [Hh | [q1 [l1 [Hr1 Hg1]]]]; [left; exact Hh |].
    assert (Hg1' : GoodExit (w + 4) T2_any T3_st T4_any q1 l1)
      by exact (goodExit_mono' _ _ Hg1 (Nat.le_refl _)).
    destruct (sweep_wT_pow (w + 4) (2 * m + 3) q1 l1 ([S0; S1; S1; S1; S1] *> r) ltac:(lia) Hg1') as [Hh2 | [l2 [Hr2 Hs2]]].
    + left. exact (evstep_halts _ _ Hr1 Hh2).
    + assert (Hs2' : SafeM (M + 1) l2).
      { destruct Hs2 as [B2 [w2 [ts2 [H2' [Hl2 Hw2]]]]].
        exists B2, w2, ts2. repeat split; [lia | exact Hl2 | exact Hw2]. }
      destruct (cross_wF_safeM M ltac:(lia) l2 Hs2' r) as [Hh3 | [l' [Hr3 Hs']]].
      * left. exact (evstep_halts _ _ (ev_trans _ _ _ Hr1 Hr2) Hh3).
      * right. exists l'. split; [exact (ev_trans _ _ _ (ev_trans _ _ _ Hr1 Hr2) Hr3) | exact Hs'].
  - replace (B' + 2) with (2 * (m + 1) + 1) in H1, HBw |- * by lia.
    pose proof (step_m3_z_odd m 0 (encToks ts) (wT *> ([S0; S1; S1; S1; S1] *> r))) as H2.
    change (w01 (0 + 2)) with wT in H2.
    rewrite <- str_lpow_comm, <- str_lpow_S, <- str_lpow_comm, <- str_lpow_S in H2.
    replace (2 * m + 1 + 1 + 1) with (2 * m + 3) in H2 by lia.
    pose proof (mi_m1_r1 (w + 4) (master_theorem (w + 4)) 4 ts
      ((wT ^^ (2 * m + 3)) *> ([S0; S1; S1; S1; S1] *> r)) ltac:(lia) eq_refl ltac:(lia)) as Hm1.
    destruct (Exits_of_ev _ _ _ _ _ _ _ (ev_trans _ _ _ H1 H2) Hm1) as [Hh | [q1 [l1 [Hr1 Hg1]]]]; [left; exact Hh |].
    assert (Hg1' : GoodExit (w + 4) T2_any T3_st T4_any q1 l1)
      by exact (goodExit_mono' _ _ Hg1 (Nat.le_refl _)).
    destruct (sweep_wT_pow (w + 4) (2 * m + 3) q1 l1 ([S0; S1; S1; S1; S1] *> r) ltac:(lia) Hg1') as [Hh2 | [l2 [Hr2 Hs2]]].
    + left. exact (evstep_halts _ _ Hr1 Hh2).
    + assert (Hs2' : SafeM (M + 1) l2).
      { destruct Hs2 as [B2 [w2 [ts2 [H2' [Hl2 Hw2]]]]].
        exists B2, w2, ts2. repeat split; [lia | exact Hl2 | exact Hw2]. }
      destruct (cross_wF_safeM M ltac:(lia) l2 Hs2' r) as [Hh3 | [l' [Hr3 Hs']]].
      * left. exact (evstep_halts _ _ (ev_trans _ _ _ Hr1 Hr2) Hh3).
      * right. exists l'. split; [exact (ev_trans _ _ _ (ev_trans _ _ _ Hr1 Hr2) Hr3) | exact Hs'].
Qed.

(* ---- Section 21: Schedule Budget Bridge ---- *)

Fixpoint schedCostN (ops : list SchedOp) : N :=
  match ops with
  | [] => 0%N
  | S_uc k :: rest => (3 * k + schedCostN rest)%N
  | S_u0 k :: rest => (12 + 3 * k + schedCostN rest)%N
  | S_repU0UC n k :: rest => (n * (12 + 3 * k) + schedCostN rest)%N
  end.

Lemma stepUCIter_safeM (k : nat) :
  forall (M : nat) (P : side -> Prop) (l : side),
    2 <= M -> (forall l', SafeM M l' -> P l') -> SafeM (M + 3 * k) l -> StepUCIter k P l.
Proof.
  induction k as [|k IH]; intros M P l HM HP Hs.
  - cbn [StepUCIter]. apply HP.
    destruct Hs as [B [w [ts [HBw [Hl Hwt]]]]]. exists B, w, ts. repeat split; [lia | exact Hl | exact Hwt].
  - cbn [StepUCIter]. intros r.
    assert (Hs' : SafeM ((M + 3 * k) + 3) l).
    { destruct Hs as [B [w [ts [HBw [Hl Hwt]]]]]. exists B, w, ts. repeat split; [lia | exact Hl | exact Hwt]. }
    destruct (stepUC_safeM (M + 3 * k) ltac:(lia) l Hs' r) as [Hh | [l' [Hr Hsl']]].
    + left. exact Hh.
    + right. exists l'. split; [exact Hr | exact (IH M P l' HM HP Hsl')].
Qed.

Lemma stepU0UCIter_safeM (n : nat) :
  forall (k M : nat) (P : side -> Prop) (l : side),
    2 <= M -> (forall l', SafeM M l' -> P l') -> SafeM (M + n * (12 + 3 * k)) l -> StepU0UCIter n k P l.
Proof.
  induction n as [|n IH]; intros k M P l HM HP Hs.
  - cbn [StepU0UCIter]. apply HP.
    destruct Hs as [B [w [ts [HBw [Hl Hwt]]]]]. exists B, w, ts. repeat split; [lia | exact Hl | exact Hwt].
  - cbn [StepU0UCIter]. intros r.
    assert (Hs' : SafeM ((M + n * (12 + 3 * k) + 3 * k) + 12) l).
    { destruct Hs as [B [w [ts [HBw [Hl Hwt]]]]]. exists B, w, ts.
      repeat split; [cbn [Nat.mul] in HBw; lia | exact Hl | exact Hwt]. }
    destruct (stepU0_safeM (M + n * (12 + 3 * k) + 3 * k) ltac:(lia) l Hs' r) as [Hh | [l' [Hr Hsl']]].
    + left. exact Hh.
    + right. exists l'. split; [exact Hr |].
      exact (stepUCIter_safeM k (M + n * (12 + 3 * k)) (StepU0UCIter n k P) l' ltac:(lia)
              (fun l'' Hs'' => IH k M P l'' HM HP Hs'') Hsl').
Qed.

Lemma schedGood_of_safeM (ops : list SchedOp) :
  forall (M : nat) (l : side),
    2 <= M -> SafeM (M + N.to_nat (schedCostN ops)) l -> SchedGood ops l.
Proof.
  induction ops as [|op rest IH]; intros M l HM Hs.
  - exact I.
  - destruct op as [k | k | n k]; cbn [SchedGood schedCostN] in Hs |- *.
    + assert (Hs' : SafeM ((M + N.to_nat (schedCostN rest)) + 3 * N.to_nat k) l).
      { destruct Hs as [B [w [ts [HBw [Hl Hwt]]]]]. exists B, w, ts.
        repeat split; [nlia | exact Hl | exact Hwt]. }
      exact (stepUCIter_safeM (N.to_nat k) (M + N.to_nat (schedCostN rest)) (SchedGood rest) l ltac:(lia)
              (fun l' Hsl' => IH M l' HM Hsl') Hs').
    + intros r.
      assert (Hs' : SafeM ((M + N.to_nat (schedCostN rest) + 3 * N.to_nat k) + 12) l).
      { destruct Hs as [B [w [ts [HBw [Hl Hwt]]]]]. exists B, w, ts.
        repeat split; [nlia | exact Hl | exact Hwt]. }
      destruct (stepU0_safeM (M + N.to_nat (schedCostN rest) + 3 * N.to_nat k) ltac:(lia) l Hs' r)
        as [Hh | [l' [Hr Hsl']]].
      * left. exact Hh.
      * right. exists l'. split; [exact Hr |].
        exact (stepUCIter_safeM (N.to_nat k) (M + N.to_nat (schedCostN rest)) (SchedGood rest) l' ltac:(lia)
                (fun l'' Hsl'' => IH M l'' HM Hsl'') Hsl').
    + assert (Hs' : SafeM ((M + N.to_nat (schedCostN rest)) + N.to_nat n * (12 + 3 * N.to_nat k)) l).
      { destruct Hs as [B [w [ts [HBw [Hl Hwt]]]]]. exists B, w, ts.
        repeat split; [rewrite !N2Nat.inj_add, !N2Nat.inj_mul in HBw;
                       change (N.to_nat 12) with 12 in HBw; change (N.to_nat 3) with 3 in HBw; lia
                     | exact Hl | exact Hwt]. }
      exact (stepU0UCIter_safeM (N.to_nat n) (N.to_nat k) (M + N.to_nat (schedCostN rest)) (SchedGood rest) l ltac:(lia)
              (fun l' Hsl' => IH M l' HM Hsl') Hs').
Qed.

Fixpoint lToksWTokOk (L : list LTok) : option N :=
  match L with
  | [] => Some 0%N
  | LPair z o _ :: ts =>
    if N.eqb z 2%N &&! N.eqb o 0%N then lToksWTokOk ts else None
  | LMid _ c :: ts =>
    if N.eqb c 0%N then
      match lToksWTokOk ts with
      | Some w => Some (w + 3)%N
      | None => None
      end
    else None
  end.

Lemma wLM_pow_one_append (p : nat) (s : side) :
  (wLM p ^^ 1) *> s = (wZ ^^ (2 * (p + 1))) *> (pmWord 0 *> s).
Proof.
  rewrite lpow_1. unfold wLM, pmWord. rewrite app_str. reflexivity.
Qed.

Lemma encL_of_lToksWTokOk (L : list LTok) :
  forall (w : N), lToksWTokOk L = Some w ->
    exists ts : list WTok, encL L = encToks ts /\ wt ts <= N.to_nat w.
Proof.
  induction L as [|t ts IH]; intros w H; cbn [lToksWTokOk] in H.
  - injection H as <-. exists (@nil WTok). split; [reflexivity | cbn [wt]; lia].
  - destruct t as [z o c | p c].
    + destruct (N.eqb z 2%N &&! N.eqb o 0%N) eqn:Hzo; [| discriminate H].
      apply Bool.andb_true_iff in Hzo as [Hz Ho].
      apply N_eqb_eq_true in Hz; apply N_eqb_eq_true in Ho; subst z o.
      destruct (IH w H) as [ts' [Hts' Hw']].
      exists (repZ (N.to_nat c + 1) ts'). split.
      * rewrite encToks_z_pow, <- Hts'. cbn [encL].
        change (N.to_nat 2%N) with 2. change (N.to_nat 0%N) with 0.
        rewrite pWord_2_0. reflexivity.
      * rewrite wt_z_pow. exact Hw'.
    + destruct (N.eqb c 0%N) eqn:Hc; [| discriminate H].
      apply N_eqb_eq_true in Hc; subst c.
      destruct (lToksWTokOk ts) as [w' |] eqn:Hopt; [| discriminate H].
      injection H as <-.
      destruct (IH w' eq_refl) as [ts' [Hts' Hw']].
      exists (repZ (2 * (N.to_nat p + 1)) (W_pm 0 :: ts')). split.
      * rewrite encToks_z_pow. cbn [encToks tokBits encL].
        change (N.to_nat 0%N + 1) with 1.
        rewrite <- Hts'. exact (wLM_pow_one_append (N.to_nat p) (encL ts)).
      * rewrite wt_z_pow. cbn [wt tokWt]. nlia.
Qed.

Lemma safeM_of_mid_head (M p w_tail : N) (tail : list LTok)
    (Htail : lToksWTokOk tail = Some w_tail)
    (HB : N.leb (M + 2 * (w_tail + 3)) (2 * (p + 1)) = true) :
  SafeM (N.to_nat M) (encL (LMid p 0%N :: tail)).
Proof.
  apply N_leb_true_nat in HB.
  destruct (encL_of_lToksWTokOk tail w_tail Htail) as [ts' [Hts' Hw']].
  exists (2 * (N.to_nat p + 1)), (N.to_nat w_tail + 3), (W_pm 0 :: ts').
  repeat split.
  - nlia.
  - cbn [encToks tokBits encL]. change (N.to_nat 0%N + 1) with 1. rewrite <- Hts'.
    exact (wLM_pow_one_append (N.to_nat p) (encL tail)).
  - cbn [wt tokWt]. lia.
Qed.

(* ========================================================================= *)
(* Part 4: Main Halting Assembly                                             *)
(* ========================================================================= *)

Lemma encL_append_eq_sched (L1 L2 : list LTok) :
  encL (L1 ++ L2) = encLWith L1 (encL L2).
Proof.
  rewrite <- encLWith_const0, encLWith_app, encLWith_const0. reflexivity.
Qed.

Lemma schedGood_p2_1 : SchedGood p2_sched (encL cp_H_p2_1).
Proof.
  apply (schedGood_of_safeM p2_sched 2 (encL cp_H_p2_1) ltac:(lia)).
  replace (2 + N.to_nat (schedCostN p2_sched)) with (N.to_nat (2 + schedCostN p2_sched)%N) by nlia.
  unfold cp_H_p2_1.
  apply (safeM_of_mid_head (2 + schedCostN p2_sched)%N 0x2e57fc9411%N 54%N cp_H_p2_1_tail).
  - vm_cast_no_check (eq_refl (Some 54%N)).
  - vm_cast_no_check (eq_refl true).
Qed.

Lemma halt_internal : halts tm c0.
Proof.
  assert (Heq : encode cp_p2_1 = encodeCone p2_cp_1_state (encL cp_H_p2_1)).
  { unfold cp_p2_1, cp_L_p2_1, p2_cp_1_state, encode, encodeCone.
    rewrite encL_append_eq_sched. reflexivity. }
  assert (Hp2 : halts tm766 (encode cp_p2_1)).
  { rewrite Heq. exact (shard_2_sched_halts (encL cp_H_p2_1) schedGood_p2_1). }
  exact (tm181_is_halt_of_cp0 (evstep_halts _ _ shard_1_p2_1 Hp2)).
Qed.

End Internal.

Theorem halt : halts tm c0.
Proof. exact Internal.halt_internal. Qed.
