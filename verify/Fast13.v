(* Timeout row 13, permanent line 448.  This is an arithmetic refinement of
   M448 in S2RunShared (Fractal Geometry Explorer's Chaotic Bell accelerator,
   adapted from Alex Havrilla). Packed follows that evaluator, including its
   fuel parameters. The proof relates every compressed state, not just the
   blank seed. Only the packed run is evaluated at the concrete exponent. *)

From Coq Require Import ZArith NArith Zify Lia.
From Coq Require Uint63 ZifyUint63.
From BusyCoq Require BigUint.
Module U := BigUint.

(* A count is either zero or represented by its predecessor.  This makes
   splits by zero/default agree definitionally with patterns on binary N. *)
Module P.
Import Uint63 ZifyUint63.
Inductive t := O | I (p : U.BigUint).
Definition pos p := Pos.of_succ_nat (U.to_nat p).
Definition val x := match x with O => N0 | I p => Npos (pos p) end.
Definition un x := match x with O => U.BigUintNil | I p => U.succ p end.
Definition wrap x := match U.pred x with None => O | Some p => I p end.
Definition of_nat n := wrap (U.of_nat n).

Lemma pos_ok p : Pos.to_nat (pos p) = S (U.to_nat p).
Proof. apply SuccNat2Pos.id_succ. Qed.
Lemma un_ok x : N.to_nat (val x) = U.to_nat (un x).
Proof. destruct x; [reflexivity|]. cbn [val un N.to_nat]. rewrite U.inj_succ. apply pos_ok. Qed.
Lemma wrap_ok x : N.to_nat (val (wrap x)) = U.to_nat x.
Proof. unfold wrap. pose proof (U.inj_pred x). destruct (U.pred x); rewrite un_ok; cbn [un]; [rewrite U.inj_succ|]; auto. Qed.

Definition add x y := wrap (U.add (un x) (un y)).
Definition sub x y := wrap (U.sub (un x) (un y)).
Definition pred x := match x with O => O | I p => wrap p end.
Definition div x y := wrap (U.div (un x) (un y)).
Definition two := U.BigUintCons 2%uint63 U.BigUintNil.
Definition div2 x := wrap (fst (U.divmodc (un x) 2%uint63)).
Definition odd x := negb (Uint63.eqb (snd (U.divmodc (un x) 2%uint63)) 0%uint63).
Definition even x := negb (odd x).
Definition mul2 x := wrap (U.mulc (un x) 2%uint63).
Definition leb x y := U.leb (un x) (un y).
Definition ltb x y := U.ltb (un x) (un y).
Definition eqb x y :=
  match x, y with
  | O, O => true | O, I _ | I _, O => false
  | I p, I q => if U.leb p q then U.leb q p else false
  end.

Lemma add_ok x y : val (add x y) = (val x + val y)%N.
Proof. apply N2Nat.inj; unfold add. rewrite wrap_ok, U.inj_add, N2Nat.inj_add, !un_ok. auto. Qed.
Lemma sub_ok x y : val (sub x y) = (val x - val y)%N.
Proof. apply N2Nat.inj; unfold sub. rewrite wrap_ok, U.inj_sub, N2Nat.inj_sub, !un_ok. auto. Qed.
Lemma pred_ok x : val (pred x) = N.pred (val x).
Proof. destruct x; [reflexivity|]. apply N2Nat.inj. cbn [pred]. rewrite wrap_ok,N2Nat.inj_pred,un_ok. cbn [un]. rewrite U.inj_succ. auto. Qed.
Lemma div_ok x y : val (div x y) = (val x / val y)%N.
Proof. apply N2Nat.inj; unfold div. rewrite wrap_ok, U.inj_div, N2Nat.inj_div, !un_ok. auto. Qed.
Lemma leb_ok x y : leb x y = N.leb (val x) (val y).
Proof.
  unfold leb. pose proof (un_ok x). pose proof (un_ok y).
  pose proof (U.toZ_ge0 (un x)). pose proof (U.toZ_ge0 (un y)).
  unfold U.to_nat in *. destruct (U.leb_spec (un x) (un y)), (N.leb_spec0 (val x) (val y)); auto; lia.
Qed.
Lemma ltb_ok x y : ltb x y = N.ltb (val x) (val y).
Proof.
  unfold ltb. pose proof (un_ok x). pose proof (un_ok y).
  pose proof (U.toZ_ge0 (un x)). pose proof (U.toZ_ge0 (un y)).
  unfold U.to_nat in *. destruct (U.ltb_spec (un x) (un y)), (N.ltb_spec0 (val x) (val y)); auto; lia.
Qed.
Lemma eqb_ok x y : eqb x y = N.eqb (val x) (val y).
Proof.
  destruct x as [|p], y as [|q]; try reflexivity.
  cbn [eqb val]. pose proof (pos_ok p). pose proof (pos_ok q).
  pose proof (U.toZ_ge0 p). pose proof (U.toZ_ge0 q).
  unfold U.to_nat in *. destruct (U.leb_spec p q), (U.leb_spec q p),
    (N.eqb_spec (Npos (pos p)) (Npos (pos q))); auto; lia.
Qed.
Local Open Scope uint63.
(* BigUint.mulc accepts factors up to 511. A factor below 2^17
   is two such factors in radix 256. Larger arguments use the library. *)
Definition times (a b:U.BigUint) :=
  match a with
  | U.BigUintCons v U.BigUintNil =>
    if v <=? 131071 then
      if v <=? 511 then U.mulc b v
      else U.add (U.mulc b (v mod 256)) (U.mulc (U.mulc b (v / 256)) 256)
    else U.mul a b
  | _ => U.mul a b
  end.
Lemma times_ok a b : U.toZ (times a b) = (U.toZ a * U.toZ b)%Z.
Proof.
  unfold times. destruct a as [|v [|w t]]; try apply U.mul_spec.
  destruct (v <=? 131071) eqn:E; [|apply U.mul_spec].
  cbn [U.toZ]. rewrite U.mask_spec. rewrite (Z.mod_small (to_Z v) (2^54)) by lia.
  destruct (v <=? 511) eqn:F.
  - rewrite U.mulc_spec by lia. ring.
  - pose proof (Z.mod_pos_bound (to_Z v) 256 ltac:(lia)).
    pose proof (Z.div_mod (to_Z v) 256 ltac:(lia)).
    assert (L : (v mod 256 <=? 511) = true).
    { apply Uint63.leb_spec. rewrite Uint63.mod_spec. change ((to_Z v mod 256) <= 511)%Z. lia. }
    assert (Hdiv : (v / 256 <=? 511) = true).
    { apply Uint63.leb_spec. rewrite Uint63.div_spec. change ((to_Z v / 256) <= 511)%Z. lia. }
    rewrite U.add_spec. rewrite !U.mulc_spec by (auto || reflexivity).
    rewrite Uint63.mod_spec, Uint63.div_spec.
    assert (V : to_Z 256 = 256%Z) by reflexivity. rewrite V. nia.
Qed.
Definition mul x y := wrap (times (un x) (un y)).
Definition modulo x y := sub x (mul (div x y) y).
Lemma mul_ok x y : val (mul x y) = (val x * val y)%N.
Proof.
  apply N2Nat.inj. unfold mul. rewrite wrap_ok,N2Nat.inj_mul,!un_ok.
  unfold U.to_nat. rewrite times_ok, Z2Nat.inj_mul by apply U.toZ_ge0. auto.
Qed.
Lemma modulo_ok x y : val (modulo x y) = (val x mod val y)%N.
Proof.
  unfold modulo. rewrite sub_ok,mul_ok,div_ok.
  destruct (val y) eqn:E; [rewrite N.mul_0_r,N.sub_0_r; destruct (val x); reflexivity|].
  rewrite N.mul_comm. symmetry. apply N.Div0.mod_eq.
Qed.
Lemma div2_ok x : val (div2 x) = N.div2 (val x).
Proof.
  change (val (div x (of_nat 2)) = N.div2 (val x)). rewrite div_ok.
  change ((val x / 2)%N = N.div2 (val x)). symmetry. apply N.div2_div.
Qed.
Lemma mul2_ok x : val (mul2 x) = (2 * val x)%N.
Proof. change (val (mul (of_nat 2) x) = (val (of_nat 2) * val x)%N). apply mul_ok. Qed.
Lemma odd_ok x : odd x = N.eqb ((val x mod 2)%N) 1.
Proof.
  unfold odd. pose proof (U.divmodc_spec (un x) 2 eq_refl eq_refl).
  destruct (U.divmodc (un x) 2) as [q r]. cbn [snd].
  pose proof (un_ok x). unfold U.to_nat in *. pose proof (U.toZ_ge0 (un x)).
  destruct H as [_ H]. change (to_Z r = (U.toZ (un x) mod 2)%Z) in H.
  pose proof (N.mod_lt (val x) 2 ltac:(discriminate)).
  pose proof (N.div_mod (val x) 2 ltac:(discriminate)).
  pose proof (Z.mod_pos_bound (U.toZ (un x)) 2 ltac:(lia)).
  pose proof (Z.div_mod (U.toZ (un x)) 2 ltac:(lia)).
  assert (Hn : U.toZ (un x) = Z.of_N (val x)) by lia.
  rewrite Hn in H. change (to_Z r = Z.of_N (val x) mod Z.of_N 2)%Z in H.
  rewrite <- N2Z.inj_mod in H.
  destruct (Uint63.eqb_spec r 0), (N.eqb_spec (val x mod 2)%N 1); auto; lia.
Qed.
Lemma even_ok x : even x = N.eqb ((val x mod 2)%N) 0.
Proof.
  pose proof (N.mod_lt (val x) 2 ltac:(discriminate)).
  unfold even. rewrite odd_ok.
  remember (val x mod 2)%N as r.
  assert (Hr : (r = 0 \/ r = 1)%N) by lia.
  destruct Hr as [-> | ->]; reflexivity.
Qed.
End P.

From BusyCoq Require Import Individual62 S2RunShared.
Require Import List PArith String ZifyNat.
Import ListNotations M448.
Open Scope list_scope.
Open Scope sym_scope.

Module Packed.
Declare Scope packed_scope.
Delimit Scope packed_scope with pn.
Bind Scope packed_scope with P.t.
Local Infix "+" := P.add : packed_scope.
Local Infix "*" := P.mul : packed_scope.
Local Infix "/" := P.div : packed_scope.
Local Infix "-" := P.sub : packed_scope.
Local Infix "mod" := P.modulo (at level 40, no associativity) : packed_scope.
Local Notation "0" := P.O : packed_scope.
Local Notation "1" := (P.I U.BigUintNil) : packed_scope.
Local Notation "2" := (P.of_nat 2%nat) : packed_scope.
Local Notation "3" := (P.of_nat 3%nat) : packed_scope.
Local Notation "4" := (P.of_nat 4%nat) : packed_scope.
Local Notation "5" := (P.of_nat 5%nat) : packed_scope.
Local Notation "6" := (P.of_nat 6%nat) : packed_scope.
Local Notation "7" := (P.of_nat 7%nat) : packed_scope.
Local Notation "8" := (P.of_nat 8%nat) : packed_scope.
Local Notation "9" := (P.of_nat 9%nat) : packed_scope.

Definition mod2_1 := P.odd.
Definition mod2_0 := P.even.
Definition mul2 := P.mul2.

Definition capDiv (cnt k0 step_h : P.t) : P.t :=
  let half := P.div2 k0 in
  if P.leb (step_h * cnt) half then cnt
  else if P.ltb half step_h then 0%pn
  else if P.eqb step_h 1 then half
  else (half / step_h)%pn.

Definition Digits := list (P.t * P.t).

Fixpoint beqDigits (xs ys : Digits) : bool :=
  match xs, ys with
  | [], [] => true
  | (n1, k1) :: xs', (n2, k2) :: ys' =>
    if P.eqb n1 n2 then if P.eqb k1 k2 then beqDigits xs' ys' else false else false
  | _, _ => false
  end.

Definition pushD (n k : P.t) (ds : Digits) : Digits :=
  if P.eqb k 0 then ds
  else
    match ds with
    | (m, j) :: rest =>
      if P.eqb n m then (m, (k + j)%pn) :: rest
      else (n, k) :: ds
    | [] => [(n, k)]
    end.

Fixpoint pushDRevAux (xs acc : Digits) : Digits :=
  match xs with
  | [] => acc
  | (n, k) :: xs' => pushDRevAux xs' (pushD n k acc)
  end.

Fixpoint popDList (xs : Digits) : option (P.t * Digits) :=
  match xs with
  | [] => None
  | (_, P.O) :: rest => popDList rest
  | (n, P.I pk) :: rest => Some (n, pushD n (P.pred (P.I pk)) rest)
  end.

Inductive SymWord :=
| SW_raw (w : list Sym)
| SW_D (n : P.t)
| SW_S (n : P.t)
| SW_PL (n : P.t)
| SW_DEF (a k : P.t)
| SW_DF (ds : Digits)
| SW_DB (ds : Digits).

Definition sw_isEmpty (w : SymWord) : bool :=
  match w with
  | SW_raw [] => true
  | _ => false
  end.

Definition sw_beq (w v : SymWord) : bool :=
  match w, v with
  | SW_raw lw, SW_raw lv => beqListSym lw lv
  | SW_D n, SW_D m => P.eqb n m
  | SW_S n, SW_S m => P.eqb n m
  | SW_PL n, SW_PL m => P.eqb n m
  | SW_DEF a1 k1, SW_DEF a2 k2 => if P.eqb a1 a2 then P.eqb k1 k2 else false
  | SW_DF d1, SW_DF d2 => beqDigits d1 d2
  | SW_DB d1, SW_DB d2 => beqDigits d1 d2
  | _, _ => false
  end.

Definition Runs := list (SymWord * P.t).

Definition runs_push (w : SymWord) (n : P.t) (xs : Runs) : Runs :=
  if sw_isEmpty w then xs
  else if P.eqb n 0 then xs
  else
    match xs with
    | (v, m) :: ys =>
      if sw_beq w v then (w, (n + m)%pn) :: ys
      else (w, n) :: xs
    | [] => [(w, n)]
    end.

Definition pushPL (n kp : P.t) (xs : Runs) : Runs :=
  if P.eqb kp 0 then xs
  else
    match xs with
    | (SW_PL m, j) :: ys =>
      if P.eqb n m then (SW_PL m, (kp + j)%pn) :: ys
      else (SW_PL n, kp) :: xs
    | _ => (SW_PL n, kp) :: xs
    end.

Definition pushDEF1 (a k : P.t) (xs : Runs) : Runs :=
  match xs with
  | (SW_DEF a' k', j) :: ys =>
    if (if P.eqb a a' then P.eqb k k' else false) then (SW_DEF a' k', (1 + j)%pn) :: ys
    else (SW_DEF a k, 1%pn) :: xs
  | _ => (SW_DEF a k, 1%pn) :: xs
  end.

Definition pushS1 (n : P.t) (xs : Runs) : Runs :=
  match xs with
  | (SW_S m, j) :: ys =>
    if P.eqb n m then (SW_S m, (1 + j)%pn) :: ys
    else (SW_S n, 1%pn) :: xs
  | _ => (SW_S n, 1%pn) :: xs
  end.

Fixpoint put (xs ys : Runs) : Runs :=
  match xs with
  | [] => ys
  | (w, n) :: xs' => runs_push w n (put xs' ys)
  end.

Definition unpackDFHead (xs : Runs) : Runs :=
  match xs with
  | (SW_DF ds, P.O) :: rest => rest
  | (SW_DF ds, P.I pk) :: rest =>
    let k' := P.pred (P.I pk) in
    let rest1 := if P.eqb k' 0 then rest else (SW_DF ds, k') :: rest in
    match ds with
    | [] => rest1
    | (n, kd) :: ds' =>
      let rest2 := match ds' with [] => rest1 | _ :: _ => (SW_DF ds', 1%pn) :: rest1 end in
      runs_push (SW_D n) kd rest2
    end
  | _ => xs
  end.

Definition unpackDHead (xs : Runs) : Runs :=
  match xs with
  | (SW_DF ds, k) :: rest => unpackDFHead ((SW_DF ds, k) :: rest)
  | (SW_DB ds, P.O) :: rest => rest
  | (SW_DB ds, P.I pk) :: rest =>
    let k' := P.pred (P.I pk) in
    let rest1 := if P.eqb k' 0 then rest else (SW_DB ds, k') :: rest in
    match pushDRevAux ds [] with
    | [] => rest1
    | (n, kd) :: ds' =>
      let rest2 := match ds' with [] => rest1 | _ :: _ => (SW_DF ds', 1%pn) :: rest1 end in
      runs_push (SW_D n) kd rest2
    end
  | _ => xs
  end.

Fixpoint runs_pop (xs : Runs) : Sym * Runs :=
  match xs with
  | [] => (0, [])
  | (_, P.O) :: xs' => runs_pop xs'
  | (SW_raw [], P.I _) :: xs' => runs_pop xs'
  | (SW_raw (b :: rest), P.I p) :: xs' =>
    let n := P.pred (P.I p) in
    (b, runs_push (SW_raw rest) 1 (runs_push (SW_raw (b :: rest)) n xs'))
  | (SW_D k, P.I p) :: xs' =>
    let n := P.pred (P.I p) in
    (1, runs_push (SW_raw [1; 1]) k (runs_push (SW_raw [0; 0]) 1 (runs_push (SW_D k) n xs')))
  | (SW_S k, P.I p) :: xs' =>
    let n := P.pred (P.I p) in
    (1, runs_push (SW_raw [0; 1]) (1 + k)%pn (runs_push (SW_S k) n xs'))
  | (SW_PL k, P.I p) :: xs' =>
    let n := P.pred (P.I p) in
    (1, runs_push (SW_raw [0]) 1 (runs_push (SW_raw [1; 0]) (k + 3)%pn
          (runs_push (SW_raw [1; 1]) k (runs_push (SW_S 0) 2 (runs_push (SW_PL k) n xs')))))
  | (SW_DEF P.O P.O, P.I p) :: xs' =>
    let n := P.pred (P.I p) in
    (0, runs_push (SW_raw [1]) 1 (runs_push (SW_S 0) 1 (runs_push (SW_DEF 0 0) n xs')))
  | (SW_DEF P.O (P.I pk), P.I p) :: xs' =>
    let n := P.pred (P.I p) in
    let k := P.pred (P.I pk) in
    (1, runs_push (SW_raw [1]) k (runs_push (SW_raw [0; 1]) 1 (runs_push (SW_S 0) 1 (runs_push (SW_DEF 0 (P.I pk)) n xs'))))
  | (SW_DEF (P.I pa) k, P.I p) :: xs' =>
    let n := P.pred (P.I p) in
    let a := P.pred (P.I pa) in
    (1, runs_push (SW_raw [0]) 1 (runs_push (SW_raw [1; 0]) a (runs_push (SW_raw [1]) k
          (runs_push (SW_raw [0; 1]) 1 (runs_push (SW_S 0) 1 (runs_push (SW_DEF (P.I pa) k) n xs'))))))
  | (SW_DF ds, P.I p) :: xs' =>
    match popDList ds with
    | None => runs_pop xs'
    | Some (k, ds') =>
      let n := P.pred (P.I p) in
      let xs1 := if P.eqb n 0 then xs' else (SW_DF ds, n) :: xs' in
      let xs2 := match ds' with [] => xs1 | _ :: _ => (SW_DF ds', 1%pn) :: xs1 end in
      (1, runs_push (SW_raw [1; 1]) k (runs_push (SW_raw [0; 0]) 1 xs2))
    end
  | (SW_DB ds, P.I p) :: xs' =>
    match popDList (pushDRevAux ds []) with
    | None => runs_pop xs'
    | Some (k, ds') =>
      let n := P.pred (P.I p) in
      let xs1 := if P.eqb n 0 then xs' else (SW_DB ds, n) :: xs' in
      let xs2 := match ds' with [] => xs1 | _ :: _ => (SW_DF ds', 1%pn) :: xs1 end in
      (1, runs_push (SW_raw [1; 1]) k (runs_push (SW_raw [0; 0]) 1 xs2))
    end
  end.

Fixpoint runs_remove (w : list Sym) (xs : Runs) : option Runs :=
  match w with
  | [] => Some xs
  | b :: w' =>
    let '(c, ys) := runs_pop xs in
    if sym_eqb b c then runs_remove w' ys else None
  end.

Definition sw_all_zero (w : SymWord) : bool :=
  match w with
  | SW_raw lw => all_zero_word lw
  | _ => false
  end.

Fixpoint runs_zeros (xs : Runs) : bool :=
  match xs with
  | [] => true
  | (w, _) :: xs' => if sw_all_zero w then runs_zeros xs' else false
  end.

Fixpoint runs_popStrict (xs : Runs) : option (Sym * Runs) :=
  match xs with
  | [] => None
  | (_, P.O) :: xs' => runs_popStrict xs'
  | (SW_raw [], P.I _) :: xs' => runs_popStrict xs'
  | (SW_raw (b :: rest), P.I p) :: xs' =>
    let n := P.pred (P.I p) in
    Some (b, runs_push (SW_raw rest) 1 (runs_push (SW_raw (b :: rest)) n xs'))
  | (SW_D k, P.I p) :: xs' =>
    let n := P.pred (P.I p) in
    Some (1, runs_push (SW_raw [1; 1]) k (runs_push (SW_raw [0; 0]) 1 (runs_push (SW_D k) n xs')))
  | (SW_S k, P.I p) :: xs' =>
    let n := P.pred (P.I p) in
    Some (1, runs_push (SW_raw [0; 1]) (1 + k)%pn (runs_push (SW_S k) n xs'))
  | (SW_PL k, P.I p) :: xs' =>
    let n := P.pred (P.I p) in
    Some (1, runs_push (SW_raw [0]) 1 (runs_push (SW_raw [1; 0]) (k + 3)%pn
          (runs_push (SW_raw [1; 1]) k (runs_push (SW_S 0) 2 (runs_push (SW_PL k) n xs')))))
  | (SW_DEF P.O P.O, P.I p) :: xs' =>
    let n := P.pred (P.I p) in
    Some (0, runs_push (SW_raw [1]) 1 (runs_push (SW_S 0) 1 (runs_push (SW_DEF 0 0) n xs')))
  | (SW_DEF P.O (P.I pk), P.I p) :: xs' =>
    let n := P.pred (P.I p) in
    let k := P.pred (P.I pk) in
    Some (1, runs_push (SW_raw [1]) k (runs_push (SW_raw [0; 1]) 1 (runs_push (SW_S 0) 1 (runs_push (SW_DEF 0 (P.I pk)) n xs'))))
  | (SW_DEF (P.I pa) k, P.I p) :: xs' =>
    let n := P.pred (P.I p) in
    let a := P.pred (P.I pa) in
    Some (1, runs_push (SW_raw [0]) 1 (runs_push (SW_raw [1; 0]) a (runs_push (SW_raw [1]) k
          (runs_push (SW_raw [0; 1]) 1 (runs_push (SW_S 0) 1 (runs_push (SW_DEF (P.I pa) k) n xs'))))))
  | (SW_DF ds, P.I p) :: xs' =>
    match popDList ds with
    | None => runs_popStrict xs'
    | Some (k, ds') =>
      let n := P.pred (P.I p) in
      let xs1 := if P.eqb n 0 then xs' else (SW_DF ds, n) :: xs' in
      let xs2 := match ds' with [] => xs1 | _ :: _ => (SW_DF ds', 1%pn) :: xs1 end in
      Some (1, runs_push (SW_raw [1; 1]) k (runs_push (SW_raw [0; 0]) 1 xs2))
    end
  | (SW_DB ds, P.I p) :: xs' =>
    match popDList (pushDRevAux ds []) with
    | None => runs_popStrict xs'
    | Some (k, ds') =>
      let n := P.pred (P.I p) in
      let xs1 := if P.eqb n 0 then xs' else (SW_DB ds, n) :: xs' in
      let xs2 := match ds' with [] => xs1 | _ :: _ => (SW_DF ds', 1%pn) :: xs1 end in
      Some (1, runs_push (SW_raw [1; 1]) k (runs_push (SW_raw [0; 0]) 1 xs2))
    end
  end.

Fixpoint runs_removeStrict (w : list Sym) (xs : Runs) : option Runs :=
  match w with
  | [] => Some xs
  | b :: w' =>
    match runs_popStrict xs with
    | Some (c, ys) => if sym_eqb b c then runs_removeStrict w' ys else None
    | None => None
    end
  end.

Fixpoint splitOnesAux (p : P.t) (w : list Sym) : P.t * list Sym :=
  match w with
  | [] => (p, [])
  | b :: rest =>
    if sym_eqb b 1 then splitOnesAux (p + 1)%pn rest
    else (p, b :: rest)
  end.

Fixpoint takeOnesAux (acc : P.t) (xs : Runs) : P.t * Runs :=
  match xs with
  | [] => (acc, [])
  | (_, P.O) :: xs' => takeOnesAux acc xs'
  | (SW_raw [], P.I _) :: xs' => takeOnesAux acc xs'
  | (SW_raw w, P.I pk) :: xs' =>
    let '(p, tail) := splitOnesAux 0 w in
    if P.eqb p 0 then (acc, xs)
    else
      match tail with
      | [] => takeOnesAux (acc + p * P.I pk)%pn xs'
      | _ :: _ =>
        let k := P.pred (P.I pk) in
        ((acc + p)%pn, runs_push (SW_raw tail) 1 (runs_push (SW_raw w) k xs'))
      end
  | (SW_D n, P.I pk) :: xs' =>
    let k := P.pred (P.I pk) in
    ((acc + (2 * n + 1))%pn, runs_push (SW_raw [0; 0]) 1 (runs_push (SW_D n) k xs'))
  | (SW_S n, P.I pk) :: xs' =>
    let k := P.pred (P.I pk) in
    ((acc + 1)%pn, runs_push (SW_raw [0; 1]) (1 + n)%pn (runs_push (SW_S n) k xs'))
  | (SW_PL _, P.I _) :: _ => (acc, xs)
  | (SW_DEF _ _, P.I _) :: _ => (acc, xs)
  | (SW_DF ds, P.I pk) :: xs' =>
    match popDList ds with
    | None => takeOnesAux acc xs'
    | Some (n, ds') =>
      let k := P.pred (P.I pk) in
      let xs1 := if P.eqb k 0 then xs' else (SW_DF ds, k) :: xs' in
      let xs2 := match ds' with [] => xs1 | _ :: _ => (SW_DF ds', 1%pn) :: xs1 end in
      ((acc + (2 * n + 1))%pn, runs_push (SW_raw [0; 0]) 1 xs2)
    end
  | (SW_DB ds, P.I pk) :: xs' =>
    match popDList (pushDRevAux ds []) with
    | None => takeOnesAux acc xs'
    | Some (n, ds') =>
      let k := P.pred (P.I pk) in
      let xs1 := if P.eqb k 0 then xs' else (SW_DB ds, k) :: xs' in
      let xs2 := match ds' with [] => xs1 | _ :: _ => (SW_DF ds', 1%pn) :: xs1 end in
      ((acc + (2 * n + 1))%pn, runs_push (SW_raw [0; 0]) 1 xs2)
    end
  end.

Definition takeOnes (xs : Runs) : P.t * Runs := takeOnesAux 0 xs.

Definition take111 (xs : Runs) : P.t * Runs :=
  let '(c1, ys) := takeOnes xs in
  let q := (c1 / 3)%pn in
  let rem := (c1 mod 3)%pn in
  let ys' :=
    if P.eqb rem 2 then runs_push (SW_raw [1; 1]) 1 ys
    else if P.eqb rem 1 then runs_push (SW_raw [1]) 1 ys
    else ys in
  (q, ys').

Definition take11 (xs : Runs) : P.t * Runs :=
  let '(c1, ys) := takeOnes xs in
  let q := (P.div2 c1) in
  let ys' := if (mod2_1 c1) then runs_push (SW_raw [1]) 1 ys else ys in
  (q, ys').

Fixpoint take10Fuel (fuel : nat) (acc : P.t) (xs : Runs) : P.t * Runs :=
  match fuel with
  | O => (acc, xs)
  | S fuel' =>
    match xs with
    | (SW_raw w, k) :: rest =>
      if beqListSym w [1; 0] then take10Fuel fuel' (acc + k)%pn rest
      else
        match runs_remove [1; 0] xs with
        | Some ys => take10Fuel fuel' (acc + 1)%pn ys
        | None => (acc, xs)
        end
    | _ => (acc, xs)
    end
  end.

Definition take10 (xs : Runs) : P.t * Runs := take10Fuel 64 0 xs.

Definition peelZeroTen (xs : Runs) : option (P.t * Runs) :=
  match xs with
  | (SW_raw w1, k1) :: (SW_raw w2, k2) :: rest =>
    if beqListSym w1 [0] then
      if P.eqb k1 1 then
        if beqListSym w2 [1; 0] then Some (k2, runs_push (SW_raw [0]) 1 rest)
        else None
      else None
    else None
  | _ => None
  end.

Fixpoint take01Fuel (fuel : nat) (acc : P.t) (xs : Runs) : P.t * Runs :=
  match fuel with
  | O => (acc, xs)
  | S fuel' =>
    match xs with
    | (SW_raw w, k) :: rest =>
      if beqListSym w [0; 1] then take01Fuel fuel' (acc + k)%pn rest
      else if beqListSym w [0; 1; 0; 1] then take01Fuel fuel' (acc + mul2 k)%pn rest
      else
        match peelZeroTen xs with
        | Some (k2, ys) => take01Fuel fuel' (acc + k2)%pn ys
        | None =>
          match runs_remove [0; 1] xs with
          | Some ys => take01Fuel fuel' (acc + 1)%pn ys
          | None => (acc, xs)
          end
        end
    | _ => (acc, xs)
    end
  end.

Definition take01 (xs : Runs) : P.t * Runs := take01Fuel 64 0 xs.

Fixpoint take0101StrictFuel (fuel : nat) (acc : P.t) (xs : Runs) : P.t * Runs :=
  match fuel with
  | O => (acc, xs)
  | S fuel' =>
    match xs with
    | (SW_raw w, k) :: rest =>
      if beqListSym w [0; 1; 0; 1] then take0101StrictFuel fuel' (acc + k)%pn rest
      else if (if beqListSym w [0; 1] then P.leb 2 k else false) then
        let q := (P.div2 k) in
        let rest' := if (mod2_1 k) then runs_push (SW_raw [0; 1]) 1 rest else rest in
        take0101StrictFuel fuel' (acc + q)%pn rest'
      else
        match runs_removeStrict [0; 1; 0; 1] xs with
        | Some ys => take0101StrictFuel fuel' (acc + 1)%pn ys
        | None => (acc, xs)
        end
    | _ => (acc, xs)
    end
  end.

Definition take0101Strict (xs : Runs) : P.t * Runs := take0101StrictFuel 64 0 xs.

Definition takeD (xs : Runs) : option (P.t * Runs) :=
  let xs0 := unpackDHead xs in
  match xs0 with
  | (SW_D n, P.I pk) :: rest => Some (n, runs_push (SW_D n) (P.pred (P.I pk)) rest)
  | (SW_raw (b :: _), P.I _) :: _ =>
    if sym_eqb b 1 then
      let '(c1, ys) := takeOnes xs0 in
      if (mod2_1 c1) then
        match runs_remove [0; 0] ys with
        | Some zs => Some ((P.div2 c1), zs)
        | None => None
        end
      else None
    else None
  | _ => None
  end.

Definition takeDStrict (xs : Runs) : option (P.t * Runs) :=
  match xs with
  | (SW_D n, P.I pk) :: rest => Some (n, runs_push (SW_D n) (P.pred (P.I pk)) rest)
  | (SW_raw (b :: _), P.I _) :: _ =>
    if sym_eqb b 1 then
      let '(c1, ys) := takeOnes xs in
      if (mod2_1 c1) then
        match runs_removeStrict [0; 0] ys with
        | Some zs => Some ((P.div2 c1), zs)
        | None => None
        end
      else None
    else None
  | _ => None
  end.

Definition takeS (xs : Runs) : option (P.t * Runs) :=
  match xs with
  | (SW_S n, P.I pk) :: rest => Some (n, runs_push (SW_S n) (P.pred (P.I pk)) rest)
  | (SW_raw _, _) :: _ =>
    match runs_remove [1; 0; 1] xs with
    | Some ys =>
      let '(k01, zs) := take01 ys in
      Some (k01, zs)
    | None => None
    end
  | _ => None
  end.

Record RTape := MkRTape {
  r_raw   : Runs;
  d_front : Digits;
  d_back  : Digits;
  r_tail  : Runs
}.

Definition hasD (rt : RTape) : bool :=
  match d_front rt, d_back rt with
  | [], [] => false
  | _, _ => true
  end.

Definition flushDBack (db : Digits) (rt : Runs) : Runs :=
  match db with
  | [] => rt
  | [(n0, k0)] => runs_push (SW_D n0) k0 rt
  | [(n1, k1); (n0, k0)] => runs_push (SW_D n0) k0 (runs_push (SW_D n1) k1 rt)
  | _ => (SW_DB db, 1%pn) :: rt
  end.

Definition flushDFront (df : Digits) (rt : Runs) : Runs :=
  match df with
  | [] => rt
  | [(n0, k0)] => runs_push (SW_D n0) k0 rt
  | [(n1, k1); (n2, k2)] => runs_push (SW_D n1) k1 (runs_push (SW_D n2) k2 rt)
  | (n1, k1) :: (n2, k2) :: rest =>
    runs_push (SW_D n1) k1 (runs_push (SW_D n2) k2 ((SW_DF rest, 1%pn) :: rt))
  end.

Definition flushDToTail (df db : Digits) (rt : Runs) : Runs :=
  flushDFront df (flushDBack db rt).

Definition flushAllToTail (rt : RTape) : RTape :=
  MkRTape [] [] [] (put (r_raw rt) (flushDToTail (d_front rt) (d_back rt) (r_tail rt))).

Fixpoint absorbRawD (rr : Runs) (df : Digits) : Runs * Digits :=
  match rr with
  | (SW_D n, k) :: rest =>
    match absorbRawD rest df with
    | ([], df') => ([], pushD n k df')
    | (rr', df') => ((SW_D n, k) :: rr', df')
    end
  | _ => (rr, df)
  end.

Fixpoint leLen (n : nat) (ds : Digits) : bool :=
  match ds with
  | [] => true
  | _ :: xs =>
    match n with
    | O => false
    | S n' => leLen n' xs
    end
  end.

Fixpoint appendDigits (xs ys : Digits) : Digits :=
  match xs with
  | [] => ys
  | (n, k) :: xs' => pushD n k (appendDigits xs' ys)
  end.

Fixpoint absorbTailFast (df db : Digits) (rt : Runs) : Digits * Digits * Runs :=
  match rt with
  | (SW_D n, k) :: rest => absorbTailFast df (pushD n k db) rest
  | (SW_DF df2, k) :: rest =>
    if P.eqb k 1 then
      match df, db with
      | [], [] => absorbTailFast df2 [] rest
      | _, _ =>
        if andb (leLen 16 df) (leLen 16 db) then
          let df' := appendDigits df (appendDigits (pushDRevAux db []) df2) in
          absorbTailFast df' [] rest
        else (df, db, (SW_DF df2, 1%pn) :: rest)
      end
    else (df, db, rt)
  | (SW_DB db2, k) :: rest =>
    if P.eqb k 1 then
      match db with
      | [] => absorbTailFast df db2 rest
      | _ :: _ =>
        if andb (leLen 16 df) (leLen 16 db) then
          let df' := appendDigits df (pushDRevAux db []) in
          absorbTailFast df' db2 rest
        else (df, db, (SW_DB db2, 1%pn) :: rest)
      end
    else (df, db, rt)
  | _ => (df, db, rt)
  end.

Definition cleanTailZeros (rt : Runs) : Runs :=
  match rt with
  | (w, _) :: _ => if sw_all_zero w then if runs_zeros rt then [] else rt else rt
  | [] => []
  end.

Definition normRTape (rt : RTape) : RTape :=
  let '(rr1, df1) := absorbRawD (r_raw rt) (d_front rt) in
  let '(df2, db2, rt1) :=
    match rr1 with
    | [] => absorbTailFast df1 (d_back rt) (r_tail rt)
    | _ :: _ => (df1, d_back rt, r_tail rt)
    end in
  let rt2 := cleanTailZeros rt1 in
  match df2, db2, rr1 with
  | [], [], _ :: _ =>
    let rt3 := put rr1 rt2 in
    let '(df4, db4, rt4) := absorbTailFast [] [] rt3 in
    MkRTape [] df4 db4 (cleanTailZeros rt4)
  | _, _, _ => MkRTape rr1 df2 db2 rt2
  end.

Fixpoint splitHalfAux (fast slow acc : Digits) : Digits * Digits :=
  match fast, slow with
  | _ :: _ :: fast', x :: slow' => splitHalfAux fast' slow' (x :: acc)
  | _, _ => (rev_append acc [], rev_append slow [])
  end.

Definition popDFrontOneAux (df db : Digits) : option (P.t * Digits * Digits) :=
  match popDList df with
  | Some (n, df') => Some (n, df', db)
  | None =>
    match db with
    | [] => None
    | _ :: _ =>
      let '(keep, rev_slow) := splitHalfAux db db [] in
      match popDList rev_slow with
      | Some (n, df') => Some (n, df', keep)
      | None =>
        match popDList (rev_append keep []) with
        | Some (n, df') => Some (n, df', [])
        | None => None
        end
      end
    end
  end.

Definition popDBackOneAux (df db : Digits) : option (P.t * Digits * Digits) :=
  match popDList db with
  | Some (n, db') => Some (n, df, db')
  | None =>
    match df with
    | [] => None
    | _ :: _ =>
      let '(keep, rev_slow) := splitHalfAux df df [] in
      match popDList rev_slow with
      | Some (n, db') => Some (n, keep, db')
      | None =>
        match popDList (rev_append keep []) with
        | Some (n, db') => Some (n, [], db')
        | None => None
        end
      end
    end
  end.

Fixpoint sweepDFront (l : Runs) (df : Digits) : Runs :=
  match df with
  | [] => l
  | (n, k) :: xs => sweepDFront (runs_push (SW_S n) k l) xs
  end.

Definition sweepDBack (l : Runs) (db : Digits) : Runs :=
  sweepDFront l (rev_append db []).

Definition sweepRight (l : Runs) (df db : Digits) : Runs :=
  sweepDBack (sweepDFront l df) db.

Definition popBitRTapeNoNorm (rt : RTape) : Sym * RTape :=
  match runs_popStrict (r_raw rt) with
  | Some (b, rr') => (b, MkRTape rr' (d_front rt) (d_back rt) (r_tail rt))
  | None =>
    match popDFrontOneAux (d_front rt) (d_back rt) with
    | Some (n, df', db') =>
      (1, MkRTape (runs_push (SW_raw [1; 1]) n [(SW_raw [0; 0], 1%pn)]) df' db' (r_tail rt))
    | None =>
      let '(b, rt') := runs_pop (r_tail rt) in
      (b, MkRTape [] [] [] rt')
    end
  end.

Definition popBitRTape (rt : RTape) : Sym * RTape :=
  popBitRTapeNoNorm (normRTape rt).

Fixpoint peekFirstBitRuns (xs : Runs) : option Sym :=
  match xs with
  | [] => None
  | (_, P.O) :: xs' => peekFirstBitRuns xs'
  | (SW_raw [], P.I _) :: xs' => peekFirstBitRuns xs'
  | (SW_raw (b :: _), P.I _) :: _ => Some b
  | (SW_DEF P.O P.O, P.I _) :: _ => Some 0
  | (SW_DF [], P.I _) :: xs' => peekFirstBitRuns xs'
  | (SW_DB [], P.I _) :: xs' => peekFirstBitRuns xs'
  | (_, P.I _) :: _ => Some 1
  end.

Fixpoint takeBitsRTapeAux (pat : list Sym) (rt : RTape) : option RTape :=
  match pat with
  | [] => Some rt
  | b :: rest =>
    let '(c, rt') := popBitRTapeNoNorm rt in
    if sym_eqb b c then takeBitsRTapeAux rest rt' else None
  end.

Definition takeBitsRTape (pat : list Sym) (rt : RTape) : option RTape :=
  match pat with
  | [] => Some rt
  | b :: _ =>
    match r_raw rt with
    | [] =>
      if hasD rt then
        if sym_eqb b 1 then takeBitsRTapeAux pat rt else None
      else
        match runs_remove pat (r_tail rt) with
        | Some rtail' => Some (MkRTape [] [] [] rtail')
        | None => None
        end
    | _ :: _ =>
      match peekFirstBitRuns (r_raw rt) with
      | Some c => if sym_eqb b c then takeBitsRTapeAux pat rt else None
      | None => takeBitsRTapeAux pat rt
      end
    end
  end.

Definition takeDRTape (rt0 : RTape) : option (P.t * RTape) :=
  let rt := normRTape rt0 in
  match r_raw rt with
  | _ :: _ =>
    match takeDStrict (r_raw rt) with
    | Some (n, rr') => Some (n, MkRTape rr' (d_front rt) (d_back rt) (r_tail rt))
    | None => None
    end
  | [] =>
    match popDFrontOneAux (d_front rt) (d_back rt) with
    | Some (n, df', db') => Some (n, MkRTape [] df' db' (r_tail rt))
    | None =>
      match takeD (r_tail rt) with
      | Some (n, rtail') => Some (n, MkRTape [] [] [] rtail')
      | None => None
      end
    end
  end.

Fixpoint peelRawD (fuel : nat) (xs : Runs) : Runs :=
  match fuel with
  | O => xs
  | S fuel' =>
    match xs with
    | (SW_raw _, _) :: _ =>
      match takeD xs with
      | Some (n, ys) => runs_push (SW_D n) 1 (peelRawD fuel' ys)
      | None => xs
      end
    | _ => xs
    end
  end.

Definition normImmTail (xs : Runs) : Runs :=
  match xs with
  | (SW_raw w, k) :: rest =>
    if (if beqListSym w [1; 0] then P.eqb k 1 else false) then
      match rest with
      | (SW_raw _, _) :: _ => runs_push (SW_raw [1; 0]) 1 (peelRawD 4 rest)
      | (SW_DF _, _) :: _ => runs_push (SW_raw [1; 0]) 1 (unpackDHead rest)
      | (SW_DB _, _) :: _ => runs_push (SW_raw [1; 0]) 1 (unpackDHead rest)
      | _ => xs
      end
    else xs
  | _ => xs
  end.

Record FastState := MkFastState {
  fs_L    : Runs;
  fs_R    : RTape;
  fs_mode : FMode
}.

Definition rawStep (l : Runs) (rt : RTape) (q : Q) (d : dir) : option FastState :=
  let '(b, l', rt') :=
    match d with
    | L => let '(b, l') := runs_pop l in (b, l', rt)
    | R => let '(b, rt') := popBitRTape rt in (b, l, rt')
    end in
  match src_tm (q, b) with
  | Some (b', L, q') =>
    Some (MkFastState l' (MkRTape (runs_push (SW_raw [b']) 1 (r_raw rt')) (d_front rt') (d_back rt') (r_tail rt')) (RAW q' L))
  | Some (b', R, q') =>
    Some (MkFastState (runs_push (SW_raw [b']) 1 l') rt' (RAW q' R))
  | None => None
  end.

Definition toRawAndStep (l : Runs) (rt : RTape) (m : FMode) : option FastState :=
  match m with
  | MR => rawStep l (MkRTape (runs_push (SW_raw [0; 1; 0; 0]) 1 (r_raw rt)) (d_front rt) (d_back rt) (r_tail rt)) A R
  | ML => rawStep l (MkRTape (runs_push (SW_raw [1]) 1 (r_raw rt)) (d_front rt) (d_back rt) (r_tail rt)) B L
  | MJ => rawStep l (MkRTape (runs_push (SW_raw [1; 0; 0]) 1 (r_raw rt)) (d_front rt) (d_back rt) (r_tail rt)) C L
  | RAW q d => rawStep l rt q d
  end.

Definition stepRawA0Scan (l : Runs) (rt : RTape) : option FastState :=
  match takeBitsRTape [0; 1; 1; 1] rt with
  | Some rt1 =>
    match r_raw rt1 with
    | [] =>
      if negb (hasD rt1) then
        let '(k, rtail') := take11 (r_tail rt1) in
        Some (MkFastState (runs_push (SW_raw [1; 0]) (k + 1)%pn l) (MkRTape [(SW_raw [0; 1], 1%pn)] [] [] rtail') (RAW A R))
      else
        Some (MkFastState (runs_push (SW_raw [1; 0]) 1 l) (MkRTape [(SW_raw [0; 1], 1%pn)] (d_front rt1) (d_back rt1) (r_tail rt1)) (RAW A R))
    | _ :: _ =>
      let '(k, rr') := take11 (r_raw rt1) in
      Some (MkFastState (runs_push (SW_raw [1; 0]) (k + 1)%pn l) (MkRTape (runs_push (SW_raw [0; 1]) 1 rr') (d_front rt1) (d_back rt1) (r_tail rt1)) (RAW A R))
    end
  | None =>
    match takeBitsRTape [0; 1; 0; 1; 0; 1] rt with
    | Some rt1 =>
      match r_raw rt1 with
      | [] =>
        if negb (hasD rt1) then
          let '(k, rtail') := take0101Strict (r_tail rt1) in
          Some (MkFastState (runs_push (SW_raw [1; 1; 0; 1]) (k + 1)%pn l) (MkRTape [(SW_raw [0; 1], 1%pn)] [] [] rtail') (RAW A R))
        else
          Some (MkFastState (runs_push (SW_raw [1; 1; 0; 1]) 1 l) (MkRTape [(SW_raw [0; 1], 1%pn)] (d_front rt1) (d_back rt1) (r_tail rt1)) (RAW A R))
      | _ :: _ =>
        let '(k, rr') := take0101Strict (r_raw rt1) in
        Some (MkFastState (runs_push (SW_raw [1; 1; 0; 1]) (k + 1)%pn l) (MkRTape (runs_push (SW_raw [0; 1]) 1 rr') (d_front rt1) (d_back rt1) (r_tail rt1)) (RAW A R))
      end
    | None => rawStep l rt A R
    end
  end.

Definition stepRaw (l : Runs) (rt : RTape) (q : Q) (d : dir) : option FastState :=
  match q, d with
  | A, R =>
    match takeBitsRTape [0; 1; 0; 0] rt with
    | Some rt' => Some (MkFastState l rt' MR)
    | None =>
      match r_raw rt with
      | (SW_raw w, k) :: rr' =>
        if beqListSym w [1] then
          Some (MkFastState (runs_push (SW_raw [1]) k l) (MkRTape rr' (d_front rt) (d_back rt) (r_tail rt)) (RAW A R))
        else stepRawA0Scan l rt
      | [] =>
        if negb (hasD rt) then
          match r_tail rt with
          | (SW_raw w, k) :: rtail' =>
            if beqListSym w [1] then
              Some (MkFastState (runs_push (SW_raw [1]) k l) (MkRTape [] [] [] rtail') (RAW A R))
            else stepRawA0Scan l rt
          | _ => stepRawA0Scan l rt
          end
        else stepRawA0Scan l rt
      | _ => stepRawA0Scan l rt
      end
    end
  | B, L =>
    match takeBitsRTape [1] rt with
    | Some rt' => Some (MkFastState l rt' ML)
    | None =>
      let '(k, l') := take01 l in
      if P.eqb k 0 then rawStep l rt B L
      else Some (MkFastState l' (MkRTape (runs_push (SW_raw [1; 1]) k (r_raw rt)) (d_front rt) (d_back rt) (r_tail rt)) (RAW B L))
    end
  | C, L =>
    match takeBitsRTape [1; 0; 0] rt with
    | Some rt' => Some (MkFastState l rt' MJ)
    | None =>
      let '(k, l') := take10 l in
      if P.eqb k 0 then rawStep l rt C L
      else Some (MkFastState l' (MkRTape (runs_push (SW_raw [1; 1]) k (r_raw rt)) (d_front rt) (d_back rt) (r_tail rt)) (RAW C L))
    end
  | _, _ => rawStep l rt q d
  end.

Definition doCallsDSlow (df db : Digits) (rtail : Runs) (h : P.t) (allowDefect : bool)
    : option (P.t * Digits * Digits * Runs) :=
  let rtail1 := normImmTail (cleanTailZeros rtail) in
  match rtail1 with
  | [] => Some (h, df, pushD 0 (mul2 h) db, [])
  | (SW_raw w1, k1) :: (SW_D dn, kd) :: rest =>
    if (if beqListSym w1 [1; 0] then P.eqb k1 1 else false) then
      if P.eqb dn 0 then
        if P.leb 2 kd then
          match popDBackOneAux df db with
          | Some (j, df1, db1) =>
            let avail := (P.div2 kd) in
            let hd := if P.leb h avail then h else avail in
            let rem := (kd - mul2 hd)%pn in
            Some (hd, df1, pushD 3 hd (pushD j 1 db1),
                  runs_push (SW_raw [1; 0]) 1 (runs_push (SW_D 0) rem rest))
          | None => None
          end
        else if (if allowDefect then P.eqb kd 1 else false) then
          match takeD rest with
          | Some (m, rest') =>
            match popDBackOneAux df db with
            | Some (j, df1, db1) =>
              Some (1%pn, df1, pushD (m + 3)%pn 1 (pushD j 1 db1),
                    runs_push (SW_raw [1; 0]) 1 rest')
            | None => None
            end
          | None => None
          end
        else None
      else if P.eqb dn 1 then
        if (if allowDefect then P.ltb 0 kd else false) then
          let afterD1 := runs_push (SW_D 1) (kd - 1)%pn rest in
          match takeD afterD1 with
          | Some (m, rest') =>
            Some (1%pn, df, pushD (m + 1)%pn 1 (pushD 0 2 db),
                  runs_push (SW_raw [1; 0]) 1 rest')
          | None => None
          end
        else None
      else None
    else None
  | _ => None
  end.

Definition doCallsD (df db : Digits) (rtail : Runs) (h : P.t) (allowDefect : bool)
    : option (P.t * Digits * Digits * Runs) :=
  if P.eqb h 0 then None
  else
    match rtail with
    | [] => Some (h, df, pushD 0 (mul2 h) db, [])
    | (SW_raw w1, k1) :: (SW_D dn, kd) :: rest =>
      if (if beqListSym w1 [1; 0] then if P.eqb k1 1 then if P.eqb dn 0 then P.leb 2 kd else false else false else false) then
        match popDBackOneAux df db with
        | Some (j, df1, db1) =>
          let avail := (P.div2 kd) in
          let hd := if P.leb h avail then h else avail in
          let rem := (kd - mul2 hd)%pn in
          let rtail' :=
            if P.eqb rem 0 then runs_push (SW_raw [1; 0]) 1 (unpackDFHead rest)
            else (SW_raw [1; 0], 1%pn) :: (SW_D 0, rem) :: rest in
          Some (hd, df1, pushD 3 hd (pushD j 1 db1), rtail')
        | None => None
        end
      else doCallsDSlow df db rtail h allowDefect
    | _ => doCallsDSlow df db rtail h allowDefect
    end.

Fixpoint doCallsDUpto (fuel : nat) (done : P.t) (df db : Digits) (rtail : Runs) (req : P.t)
    : P.t * Digits * Digits * Runs :=
  match fuel with
  | O => (done, df, db, rtail)
  | S fuel' =>
    if P.eqb req 0 then (done, df, db, rtail)
    else
      match doCallsD df db rtail req true with
      | Some (hd, df', db', rtail') =>
        let done' := (done + hd)%pn in
        if P.eqb hd req then (done', df', db', rtail')
        else doCallsDUpto fuel' done' df' db' rtail' (req - hd)%pn
      | None => (done, df, db, rtail)
      end
  end.

Definition stepMR_D (l : Runs) (df db : Digits) (rtail : Runs) : FastState :=
  let doOne (_ : unit) :=
    match doCallsD df db rtail 1 true with
    | Some (hd, df', db', rtail') =>
      if P.eqb hd 1 then MkFastState l (MkRTape [] df' db' rtail') ML
      else MkFastState (sweepRight l df db) (MkRTape [] [] [] rtail) MR
    | None => MkFastState (sweepRight l df db) (MkRTape [] [] [] rtail) MR
    end in
  match l with
  | (SW_raw _, _) :: _ =>
    let '(b1, l1) := take10 l in
    if P.eqb b1 0 then doOne tt
    else
      let '(c111, l2) := take111 l1 in
      if P.eqb c111 0 then doOne tt
      else
        let '(hd, df', db', rtail') := doCallsDUpto 16 0 df db rtail (c111 + 1)%pn in
        if P.eqb hd 0 then MkFastState (sweepRight l df db) (MkRTape [] [] [] rtail) MR
        else
          let used := (hd - 1)%pn in
          let rem := (c111 - used)%pn in
          let l' := runs_push (SW_raw [1; 0]) b1 (runs_push (SW_raw [1; 1; 1]) rem l2) in
          MkFastState l' (MkRTape [] df' db' rtail') ML
  | _ => doOne tt
  end.

Definition trySweepMR_a0 (m : P.t) (l : Runs) : option Runs :=
  match l with
  | (SW_DEF la lk, P.I pcl) :: lrest =>
    if (if P.leb 1 la then P.leb 3 lk else false) then
      let cl := P.pred (P.I pcl) in
      let l0 := if P.eqb cl 0 then lrest else (SW_DEF la lk, cl) :: lrest in
      Some (pushS1 (m + 3)%pn (pushDEF1 la (lk - 3)%pn l0))
    else None
  | (SW_PL pln, P.I pcl) :: lrest =>
    if P.leb 1 pln then
      let cl := P.pred (P.I pcl) in
      let l0 := if P.eqb cl 0 then lrest else (SW_PL pln, cl) :: lrest in
      Some (pushS1 (m + 3)%pn (pushDEF1 (pln + 4)%pn (2 * pln - 2)%pn l0))
    else None
  | (SW_S sn, k1) :: (SW_DEF la lk, P.I pcl) :: lrest =>
    if (if P.eqb k1 1 then if P.leb 1 la then P.leb 3 lk else false else false) then
      let cl := P.pred (P.I pcl) in
      let l0 := if P.eqb cl 0 then lrest else (SW_DEF la lk, cl) :: lrest in
      Some (pushS1 (m + 3)%pn (pushS1 sn (pushDEF1 la (lk - 3)%pn l0)))
    else None
  | (SW_S sn, k1) :: (SW_PL pln, P.I pcl) :: lrest =>
    if (if P.eqb k1 1 then P.leb 1 pln else false) then
      let cl := P.pred (P.I pcl) in
      let l0 := if P.eqb cl 0 then lrest else (SW_PL pln, cl) :: lrest in
      Some (pushS1 (m + 3)%pn (pushS1 sn (pushDEF1 (pln + 4)%pn (2 * pln - 2)%pn l0)))
    else None
  | _ => None
  end.

Fixpoint sweepMRDigits (ds : Digits) (prog hasPend : bool) (pendN : P.t) (l : Runs)
    : bool * Runs * Digits :=
  match ds with
  | [] => if hasPend then (prog, l, [(pendN, 1%pn)]) else (prog, l, [])
  | (nd, P.O) :: rest => sweepMRDigits rest prog hasPend pendN l
  | (nd, P.I pkd) :: rest =>
    let kd := P.I pkd in
    if negb hasPend then
      if P.leb 2 nd then
        if P.eqb kd 1 then sweepMRDigits rest prog true nd l
        else
          let kp := (P.div2 kd) in
          let n := (nd - 2)%pn in
          sweepMRDigits rest true ((mod2_1 kd)) nd (pushPL n kp l)
      else (prog, l, (nd, kd) :: rest)
    else
      let l1 := pushDEF1 (nd + 2)%pn (2 * (pendN - 2) + 1)%pn l in
      let kd0 := P.pred kd in
      if P.eqb kd0 0 then sweepMRDigits rest true false 0%pn l1
      else if P.leb 2 nd then
        if P.eqb kd0 1 then sweepMRDigits rest true true nd l1
        else
          let kp := (P.div2 kd0) in
          let n := (nd - 2)%pn in
          sweepMRDigits rest true ((mod2_1 kd0)) nd (pushPL n kp l1)
      else (true, l1, (nd, kd0) :: rest)
  end.

Definition sweepMRTailStepOne (prog : bool) (l rt : Runs) : bool * bool * Runs * Runs :=
  let rt0 := unpackDHead rt in
  match rt0 with
  | (SW_D _, P.O) :: rest => (true, prog, l, rest)
  | (SW_D nd, P.I pkd) :: rest =>
    let kd := P.I pkd in
    if P.leb 2 nd then
      if P.leb 2 kd then
        let kp := (P.div2 kd) in
        let n := (nd - 2)%pn in
        let rest' := if (mod2_1 kd) then (SW_D nd, 1%pn) :: rest else rest in
        (true, true, pushPL n kp l, rest')
      else
        let rest0 := unpackDHead rest in
        match rest0 with
        | (SW_D m, P.I pkm) :: rest2 =>
          let km := P.pred (P.I pkm) in
          let rest' := if P.eqb km 0 then rest2 else (SW_D m, km) :: rest2 in
          (true, true, pushDEF1 (m + 2)%pn (2 * (nd - 2) + 1)%pn l, rest')
        | _ => (false, prog, l, (SW_D nd, kd) :: rest0)
        end
    else if (if P.eqb nd 0 then P.leb kd 3 else false) then
      if P.leb 2 kd then
        match trySweepMR_a0 0 l with
        | Some l' =>
          let kd2 := (kd - 2)%pn in
          let rest' := if P.eqb kd2 0 then rest else (SW_D 0, kd2) :: rest in
          (true, true, l', rest')
        | None => (false, prog, l, rt0)
        end
      else
        let rest0 := unpackDHead rest in
        match rest0 with
        | (SW_D m, P.I pkm) :: rest2 =>
          match trySweepMR_a0 m l with
          | Some l' =>
            let km := P.pred (P.I pkm) in
            let rest' := if P.eqb km 0 then rest2 else (SW_D m, km) :: rest2 in
            (true, true, l', rest')
          | None => (false, prog, l, (SW_D 0, kd) :: rest0)
          end
        | _ => (false, prog, l, (SW_D 0, kd) :: rest0)
        end
    else (false, prog, l, rt0)
  | _ => (false, prog, l, rt0)
  end.

Definition sweepMRTailOne (prog : bool) (l rt : Runs) : bool * bool * Runs * Runs :=
  match rt with
  | (SW_DF ds, k) :: rest =>
    if P.eqb k 1 then
      let '(prog', l', dsrem) := sweepMRDigits ds prog false 0%pn l in
      match dsrem with
      | [] => (true, prog', l', rest)
      | (nd, kd) :: ds' =>
        let rt' :=
          match ds' with
          | [] => runs_push (SW_D nd) kd rest
          | _ :: _ => (SW_D nd, kd) :: (SW_DF ds', 1%pn) :: rest
          end in
        (true, prog', l', rt')
      end
    else sweepMRTailStepOne prog l rt
  | _ => sweepMRTailStepOne prog l rt
  end.

Fixpoint sweepMRTailPow (k : nat) (prog : bool) (l rt : Runs) : bool * bool * Runs * Runs :=
  match k with
  | O => sweepMRTailOne prog l rt
  | S k' =>
    let '(c1, p1, l1, r1) := sweepMRTailPow k' prog l rt in
    if c1 then sweepMRTailPow k' p1 l1 r1 else (false, p1, l1, r1)
  end.

Definition stepMR_imm (l rt1 : Runs) : option FastState :=
  match takeD rt1 with
  | None =>
    let '(k0, rt2) := take10 rt1 in
    let k10 := (1 + k0)%pn in
    if (if P.leb 2 k10 then (mod2_0 k10) else false) then
      match takeD rt2 with
      | Some (dn, rt3) =>
        if P.eqb k10 2 then
          if P.eqb dn 0 then Some (MkFastState (pushDEF1 0 2 l) (MkRTape [] [] [] rt3) MR)
          else Some (MkFastState (pushS1 (dn - 1)%pn (runs_push (SW_S 0) 2 l)) (MkRTape [] [] [] rt3) MR)
        else
          let kp := (P.div2 k10) in
          let l' := runs_push (SW_raw [1; 0]) dn (runs_push (SW_raw [1; 1; 0; 1]) kp (runs_push (SW_S 0) 1 l)) in
          Some (MkFastState l' (MkRTape [] [] [] rt3) MR)
      | None => None
      end
    else None
  | Some (a, rt2) =>
    match takeD rt2 with
    | Some (m, rt3) =>
      if (if P.leb 2 a then P.eqb m a else false) then
        let rt3u := unpackDHead rt3 in
        let '(tot, rt4) :=
          match rt3u with
          | (SW_D a', kex) :: rt3' => if P.eqb a' a then ((2 + kex)%pn, rt3') else (2%pn, rt3u)
          | _ => (2%pn, rt3u)
          end in
        let kp := (P.div2 tot) in
        let n := (a - 2)%pn in
        let rt5 := if (mod2_1 tot) then runs_push (SW_D a) 1 rt4 else rt4 in
        Some (MkFastState (pushPL n kp l) (MkRTape [] [] [] (runs_push (SW_raw [1; 0]) 1 rt5)) MR)
      else if P.eqb a 0 then
        Some (MkFastState l (MkRTape [] [((m + 3)%pn, 1%pn)] [] (runs_push (SW_raw [1; 0]) 1 (unpackDFHead rt3))) ML)
      else if P.eqb a 1 then
        Some (MkFastState l (MkRTape [] (pushD 0 2 [((m + 1)%pn, 1%pn)]) [] (runs_push (SW_raw [1; 0]) 1 (unpackDFHead rt3))) ML)
      else
        Some (MkFastState (pushDEF1 (m + 2)%pn (2 * (a - 2) + 1)%pn l)
                (MkRTape [] [] [] (runs_push (SW_raw [1; 0]) 1 (unpackDFHead rt3))) MR)
    | None =>
      match runs_remove [0; 0] rt2 with
      | Some rt3 =>
        if P.eqb a 0 then Some (MkFastState (pushDEF1 1 0 l) (MkRTape [] [] [] rt3) MR)
        else Some (MkFastState (pushDEF1 1 (2 * a)%pn l) (MkRTape [] [] [] rt3) MR)
      | None =>
        let '(c1, rt3) := takeOnes rt2 in
        if (mod2_1 c1) then
          match runs_remove [0] rt3 with
          | Some rt4 =>
            let mv := (P.div2 c1) in
            if P.eqb a 0 then
              Some (MkFastState l (MkRTape [] [] [] (runs_push (SW_D (mv + 3)%pn) 1 (runs_push (SW_raw [1]) 1 rt4))) ML)
            else if P.eqb a 1 then
              Some (MkFastState l (MkRTape [] [] [] (runs_push (SW_D 0) 2 (runs_push (SW_D (mv + 1)%pn) 1 (runs_push (SW_raw [1]) 1 rt4)))) ML)
            else
              Some (MkFastState (pushDEF1 (mv + 2)%pn (2 * (a - 2) + 1)%pn l)
                      (MkRTape [] [] [] (runs_push (SW_raw [1]) 1 rt4)) MR)
          | None => None
          end
        else None
      end
    end
  end.

Definition stepMR_tailNoImm (l rt : Runs) : option FastState :=
  match runs_remove [0; 0; 0] rt with
  | Some rt1 => Some (MkFastState l (MkRTape [] [(0%pn, 2%pn)] [] rt1) ML)
  | None =>
    let '(c1, rt1) := takeOnes rt in
    if P.eqb c1 0 then None
    else if (mod2_0 c1) then
      match runs_remove [0; 0] rt1 with
      | Some rt2 =>
        let h := (P.div2 c1) in
        Some (MkFastState l (MkRTape [] [(h, 1%pn)] [] (runs_push (SW_raw [1; 0]) 1 rt2)) ML)
      | None => None
      end
    else
      match runs_remove [0; 0] rt1 with
      | Some rt2 =>
        let n := (P.div2 c1) in
        Some (MkFastState (pushS1 n l) (MkRTape [] [] [] rt2) MR)
      | None => None
      end
  end.

Definition stepMR_tailRest (l rt : Runs) : option FastState :=
  match runs_remove [1; 0] rt with
  | Some rt1 =>
    match stepMR_imm l rt1 with
    | Some s' => Some s'
    | None => stepMR_tailNoImm l rt
    end
  | None => stepMR_tailNoImm l rt
  end.

Definition stepMR_tail (l rt : Runs) : option FastState :=
  match rt with
  | [] => Some (MkFastState l (MkRTape [] [(0%pn, 2%pn)] [] []) ML)
  | (SW_raw w, k) :: rest =>
    if (if beqListSym w [1; 0] then P.eqb k 1 else false) then
      let '(_, prog, l', rest') := sweepMRTailPow 12 false l rest in
      let rt' := runs_push (SW_raw [1; 0]) 1 rest' in
      if prog then Some (MkFastState l' (MkRTape [] [] [] rt') MR)
      else
        match stepMR_tailRest l' rt' with
        | Some s' => Some s'
        | None => toRawAndStep l' (MkRTape [] [] [] rt') MR
        end
    else
      match stepMR_tailRest l rt with
      | Some s' => Some s'
      | None => toRawAndStep l (MkRTape [] [] [] rt) MR
      end
  | _ =>
    match stepMR_tailRest l rt with
    | Some s' => Some s'
    | None => toRawAndStep l (MkRTape [] [] [] rt) MR
    end
  end.

Definition stepMR (l : Runs) (rt : RTape) : option FastState :=
  match r_raw rt with
  | [] =>
    if hasD rt then Some (stepMR_D l (d_front rt) (d_back rt) (r_tail rt))
    else stepMR_tail l (r_tail rt)
  | [(SW_raw w, k)] =>
    if (if beqListSym w [1] then P.eqb k 1 else false) then
      match popDFrontOneAux (d_front rt) (d_back rt) with
      | Some (n, df', db') =>
        let rtail' := runs_push (SW_raw [1; 0]) 1 (flushDToTail df' db' (r_tail rt)) in
        Some (MkFastState l (MkRTape [] [((n + 1)%pn, 1%pn)] [] rtail') ML)
      | None =>
        let rt1 := flushAllToTail rt in
        stepMR_tail l (r_tail rt1)
      end
    else
      let rt1 := flushAllToTail rt in
      stepMR_tail l (r_tail rt1)
  | _ =>
    let rt1 := flushAllToTail rt in
    stepMR_tail l (r_tail rt1)
  end.

Definition hasDLists (df db : Digits) : bool :=
  match df, db with
  | [], [] => false
  | _, _ => true
  end.

Definition availPLCount (cnt step_h : P.t) (df db : Digits) (rtail : Runs) : P.t :=
  match rtail with
  | [] => cnt
  | (SW_raw w, k1) :: (SW_D dn, k0) :: _ =>
    if (if beqListSym w [1; 0] then if P.eqb k1 1 then P.eqb dn 0 else false else false) then
      if hasDLists df db then capDiv cnt k0 step_h else 0%pn
    else
      match normImmTail (cleanTailZeros rtail) with
      | [] => cnt
      | (SW_raw w', k1') :: (SW_D dn', k0') :: _ =>
        if (if beqListSym w' [1; 0] then if P.eqb k1' 1 then if P.eqb dn' 0 then hasDLists df db else false else false else false) then
          capDiv cnt k0' step_h
        else 0%pn
      | _ => 0%pn
      end
  | _ =>
    match normImmTail (cleanTailZeros rtail) with
    | [] => cnt
    | (SW_raw w', k1') :: (SW_D dn', k0') :: _ =>
      if (if beqListSym w' [1; 0] then if P.eqb k1' 1 then if P.eqb dn' 0 then hasDLists df db else false else false else false) then
        capDiv cnt k0' step_h
      else 0%pn
    | _ => 0%pn
    end
  end.

Definition unfoldPL1 (pl_n cnt : P.t) (lrest : Runs) : Runs :=
  runs_push (SW_raw [1; 0]) (pl_n + 4)%pn
    (runs_push (SW_raw [1; 1]) pl_n
      (runs_push (SW_S 0) 2 (runs_push (SW_PL pl_n) cnt lrest))).

Definition unfoldDEF1 (a k cnt : P.t) (lrest : Runs) : Runs :=
  runs_push (SW_raw [1; 0]) a
    (runs_push (SW_raw [1]) k
      (runs_push (SW_raw [0; 1]) 1
        (runs_push (SW_S 0) 1 (runs_push (SW_DEF a k) cnt lrest)))).

Inductive DefSweepRes :=
| DSR_done (isMJ' : bool) (df' db' : Digits) (rtail' : Runs)
| DSR_toMR (l' : Runs) (df' db' : Digits) (rtail' : Runs)
| DSR_fail.

Definition handleDefInSweep (a k : P.t) (isMJ : bool) (df db : Digits) (rtail lBase : Runs)
    : DefSweepRes :=
  if P.eqb a 0 then
    if (if negb isMJ then P.eqb k 2 else false) then
      match popDFrontOneAux df db with
      | Some (dn, df', db') => DSR_toMR (pushDEF1 (dn + 1)%pn 0 lBase) df' db' rtail
      | None => DSR_fail
      end
    else DSR_fail
  else if negb isMJ then
    let req := (k / 3)%pn in
    let rem := (k mod 3)%pn in
    if P.eqb req 0 then
      if P.eqb rem 0 then DSR_done false (pushD (a + 1)%pn 1 df) db rtail
      else if P.eqb rem 1 then DSR_done false (pushD 0 1 (pushD a 1 df)) db rtail
      else DSR_done false (pushD 0 2 (pushD (a - 1)%pn 1 df)) db rtail
    else
      let '(hd, df', db', rtail') := doCallsDUpto 4 0 df db rtail req in
      if P.eqb hd req then
        if P.eqb rem 0 then DSR_done false (pushD (a + 1)%pn 1 df') db' rtail'
        else if P.eqb rem 1 then DSR_done false (pushD 0 1 (pushD a 1 df')) db' rtail'
        else DSR_done false (pushD 0 2 (pushD (a - 1)%pn 1 df')) db' rtail'
      else
        DSR_toMR (pushDEF1 a (k - 3 * (hd + 1))%pn lBase) df' db' rtail'
  else
    if P.eqb k 0 then DSR_fail
    else if P.eqb k 1 then DSR_done false (pushD 0 1 (pushD (a + 1)%pn 1 df)) db rtail
    else if P.eqb k 2 then DSR_done false (pushD 0 2 (pushD a 1 df)) db rtail
    else
      let req := (k / 3)%pn in
      let rem := (k mod 3)%pn in
      let '(hd, df', db', rtail') := doCallsDUpto 4 0 df db rtail req in
      if P.eqb hd req then
        if P.eqb rem 0 then DSR_done false (pushD (a + 2)%pn 1 df') db' rtail'
        else if P.eqb rem 1 then DSR_done false (pushD 0 1 (pushD (a + 1)%pn 1 df')) db' rtail'
        else DSR_done false (pushD 0 2 (pushD a 1 df')) db' rtail'
      else
        DSR_toMR (pushDEF1 (a + 1)%pn (k - 3 - 3 * hd)%pn lBase) df' db' rtail'.

Inductive SweepLeftState :=
| SLS_cont (prog isMJ : bool) (l : Runs) (df db : Digits) (rtail : Runs)
| SLS_stop (prog : bool) (l : Runs) (df db : Digits) (rtail : Runs) (m : FMode).

Definition sweepLeftOne (prog isMJ : bool) (l : Runs) (df db : Digits) (rtail : Runs)
    : SweepLeftState :=
  match l with
  | (_, P.O) :: rest => SLS_cont prog isMJ rest df db rtail
  | (SW_S sn, P.I pk) :: rest =>
    let k1 := P.I pk in
    if negb isMJ then
      SLS_cont true false rest (pushD sn k1 df) db rtail
    else
      let k := P.pred k1 in
      SLS_cont true false rest (pushD sn k (pushD (sn + 1)%pn 1 df)) db rtail
  | (SW_PL pl_n, P.I pcnt) :: lrest =>
    let cnt1 := P.I pcnt in
    let cnt := P.pred cnt1 in
    let tryDef (_ : unit) :=
      let lBase := if P.eqb cnt 0 then lrest else (SW_PL pl_n, cnt) :: lrest in
      match handleDefInSweep (pl_n + 4)%pn (2 * pl_n + 1)%pn isMJ df db rtail lBase with
      | DSR_done isMJ' df' db' rtail' =>
        SLS_cont true isMJ' lBase df' db' rtail'
      | DSR_toMR l' df' db' rtail' => SLS_stop true l' df' db' rtail' MR
      | DSR_fail => SLS_stop prog l df db rtail (if isMJ then MJ else ML)
      end in
    if (if P.leb 1 pl_n then P.eqb ((pl_n - 1) mod 3) 0 else false) then
      let n := ((pl_n - 1) / 3)%pn in
      let step_h := (1 + n * 2)%pn in
      let mc := availPLCount cnt1 step_h df db rtail in
      if (if P.eqb mc 0 then true else P.ltb cnt1 mc) then tryDef tt
      else
        let req := (step_h * mc)%pn in
        match doCallsD df db rtail req false with
        | Some (hd, df', db', rtail') =>
          if P.eqb hd req then
            let rem := (cnt1 - mc)%pn in
            let l' := if P.eqb rem 0 then lrest else (SW_PL pl_n, rem) :: lrest in
            let d6 := (6 + n * 3)%pn in
            let df'' :=
              if negb isMJ then pushD d6 mc df'
              else pushD d6 (mc - 1)%pn (pushD (7 + n * 3)%pn 1 df') in
            SLS_cont true false l' df'' db' rtail'
          else tryDef tt
        | None => tryDef tt
        end
    else tryDef tt
  | (SW_DEF a k, P.I pcnt) :: lrest =>
    let cnt := P.pred (P.I pcnt) in
    let lBase := if P.eqb cnt 0 then lrest else (SW_DEF a k, cnt) :: lrest in
    match handleDefInSweep a k isMJ df db rtail lBase with
    | DSR_done isMJ' df' db' rtail' =>
      SLS_cont true isMJ' lBase df' db' rtail'
    | DSR_toMR l' df' db' rtail' => SLS_stop true l' df' db' rtail' MR
    | DSR_fail => SLS_stop prog l df db rtail (if isMJ then MJ else ML)
    end
  | _ => SLS_stop prog l df db rtail (if isMJ then MJ else ML)
  end.

Fixpoint sweepLeftPow (k : nat) (st : SweepLeftState) : SweepLeftState :=
  match st with
  | SLS_stop _ _ _ _ _ _ => st
  | SLS_cont prog isMJ l df db rtail =>
    match k with
    | O => sweepLeftOne prog isMJ l df db rtail
    | S k' => sweepLeftPow k' (sweepLeftPow k' st)
    end
  end.

Definition sweepLeftRun (k : nat) (prog isMJ : bool) (l : Runs) (df db : Digits) (rtail : Runs)
    : bool * Runs * Digits * Digits * Runs * FMode :=
  match sweepLeftPow k (SLS_cont prog isMJ l df db rtail) with
  | SLS_cont p m l' df' db' rt' => (p, l', df', db', rt', if m then MJ else ML)
  | SLS_stop p l' df' db' rt' m' => (p, l', df', db', rt', m')
  end.

Definition sweepLeftBlankDef1 (a k : P.t) (isMJ : bool) (df db : Digits)
    : bool * Digits * Digits :=
  let req := (k / 3)%pn in
  let rem := (k mod 3)%pn in
  let db' := pushD 0 (mul2 req) db in
  if negb isMJ then
    if P.eqb rem 0 then (false, pushD (a + 1)%pn 1 df, db')
    else if P.eqb rem 1 then (false, pushD 0 1 (pushD a 1 df), db')
    else (false, pushD 0 2 (pushD (a - 1)%pn 1 df), db')
  else
    if P.eqb rem 0 then (false, pushD (a + 2)%pn 1 df, db')
    else if P.eqb rem 1 then (false, pushD 0 1 (pushD (a + 1)%pn 1 df), db')
    else (false, pushD 0 2 (pushD a 1 df), db').

Definition sweepLeftBlankDefLoop (p : U.BigUint) (a k : P.t) (isMJ : bool) (df db : Digits)
    : bool * Digits * Digits :=
  Pos.iter
    (fun '(m, f, b) => sweepLeftBlankDef1 a k m f b)
    (isMJ, df, db)
    (P.pos p).

Fixpoint sweepLeftBlank (l : Runs) (prog isMJ : bool) (df db : Digits)
    : bool * Runs * Digits * Digits * bool :=
  match l with
  | [] => (prog, [], df, db, isMJ)
  | (_, P.O) :: rest => sweepLeftBlank rest prog isMJ df db
  | (SW_S sn, P.I pc) :: rest =>
    let cnt1 := P.I pc in
    if negb isMJ then sweepLeftBlank rest true false (pushD sn cnt1 df) db
    else sweepLeftBlank rest true false (pushD sn (P.pred cnt1) (pushD (sn + 1)%pn 1 df)) db
  | (SW_PL pl_n, P.I pc) :: rest =>
    let cnt1 := P.I pc in
    if (if P.leb 1 pl_n then P.eqb ((pl_n - 1) mod 3) 0 else false) then
      let n := ((pl_n - 1) / 3)%pn in
      let step_h := (1 + n * 2)%pn in
      let req := (step_h * cnt1)%pn in
      let d6 := (6 + n * 3)%pn in
      let df'' :=
        if negb isMJ then pushD d6 cnt1 df
        else pushD d6 (P.pred cnt1) (pushD (7 + n * 3)%pn 1 df) in
      sweepLeftBlank rest true false df'' (pushD 0 (mul2 req) db)
    else
      let '(isMJ', df', db') := sweepLeftBlankDefLoop pc (pl_n + 4)%pn (2 * pl_n + 1)%pn isMJ df db in
      sweepLeftBlank rest true isMJ' df' db'
  | (SW_DEF a k, P.I pc) :: rest =>
    if P.leb 1 a then
      if P.leb 1 k then
        let '(isMJ', df', db') := sweepLeftBlankDefLoop pc a k isMJ df db in
        sweepLeftBlank rest true isMJ' df' db'
      else if negb isMJ then
        let '(isMJ', df', db') := sweepLeftBlankDef1 a k false df db in
        let c := P.pred (P.I pc) in
        if P.eqb c 0 then sweepLeftBlank rest true isMJ' df' db'
        else (true, (SW_DEF a k, c) :: rest, df', db', isMJ')
      else (prog, l, df, db, isMJ)
    else (prog, l, df, db, isMJ)
  | _ => (prog, l, df, db, isMJ)
  end.

Definition sweepLeftFinish (prog : bool) (l' : Runs) (df' db' : Digits) (rtail' : Runs) (m' : FMode)
    : option FastState :=
  if prog then Some (MkFastState l' (MkRTape [] df' db' rtail') m')
  else
    match l' with
    | (SW_PL pl_n, P.I pcnt) :: lrest =>
      Some (MkFastState (unfoldPL1 pl_n (P.pred (P.I pcnt)) lrest) (MkRTape [] df' db' rtail') m')
    | (SW_DEF a k, P.I pcnt) :: lrest =>
      Some (MkFastState (unfoldDEF1 a k (P.pred (P.I pcnt)) lrest) (MkRTape [] df' db' rtail') m')
    | _ => None
    end.

Definition sweepLeftSuperBody (fuel : nat) (isMJ : bool) (l : Runs) (rt : RTape) : option FastState :=
  let rt1 := match r_raw rt with [] => rt | _ :: _ => flushAllToTail rt end in
  match r_tail rt1 with
  | [] =>
    let '(prog1, l1, df1, db1, isMJ1) := sweepLeftBlank l false isMJ (d_front rt1) (d_back rt1) in
    match l1 with
    | (SW_S _, _) :: _ | (SW_PL _, _) :: _ | (SW_DEF _ _, _) :: _ =>
      let '(prog2, l', df', db', rtail', m') := sweepLeftRun fuel prog1 isMJ1 l1 df1 db1 [] in
      sweepLeftFinish prog2 l' df' db' rtail' m'
    | _ => sweepLeftFinish prog1 l1 df1 db1 [] (if isMJ1 then MJ else ML)
    end
  | _ :: _ =>
    let '(prog2, l', df', db', rtail', m') :=
      sweepLeftRun fuel false isMJ l (d_front rt1) (d_back rt1) (r_tail rt1) in
    sweepLeftFinish prog2 l' df' db' rtail' m'
  end.

Definition sweepLeftSuper (isMJ : bool) (l : Runs) (rt : RTape) : option FastState :=
  match l with
  | (SW_S _, _) :: _ | (SW_PL _, _) :: _ | (SW_DEF _ _, _) :: _ =>
    sweepLeftSuperBody 12 isMJ l rt
  | _ => None
  end.

Definition stepML_raw (l : Runs) (rt : RTape) : option FastState :=
  let '(b1, l1) := take10 l in
  if P.eqb b1 0 then None
  else
    let '(c111, l2) := take111 l1 in
    if negb (P.eqb c111 0) then
      match r_raw rt with
      | [] =>
        let '(hd, df', db', rtail') := doCallsDUpto 16 0 (d_front rt) (d_back rt) (r_tail rt) c111 in
        if negb (P.eqb hd 0) then
          let l' := runs_push (SW_raw [1; 0]) b1 (runs_push (SW_raw [1; 1; 1]) (c111 - hd)%pn l2) in
          Some (MkFastState l' (MkRTape [] df' db' rtail') ML)
        else
          let l' := runs_push (SW_raw [1; 0]) b1 (runs_push (SW_raw [1; 1; 1]) (c111 - 1)%pn l2) in
          Some (MkFastState l' rt MR)
      | _ :: _ =>
        let l' := runs_push (SW_raw [1; 0]) b1 (runs_push (SW_raw [1; 1; 1]) (c111 - 1)%pn l2) in
        Some (MkFastState l' rt MR)
      end
    else
      match runs_remove [1; 1] l1 with
      | Some l2 =>
        if runs_zeros l2 then
          let l' := runs_push (SW_raw [1; 0]) 2 (runs_push (SW_raw [1; 1]) b1 []) in
          Some (MkFastState l' (MkRTape (runs_push (SW_raw [1]) 1 (r_raw rt)) (d_front rt) (d_back rt) (r_tail rt)) MR)
        else None
      | None =>
        match runs_remove [1] l1 with
        | Some l2 =>
          if runs_zeros l2 then
            match takeDRTape rt with
            | Some (dn, rt') =>
              let l' := runs_push (SW_raw [1; 0]) (dn + 2)%pn (runs_push (SW_raw [1; 1]) (b1 - 1)%pn []) in
              Some (MkFastState l' (MkRTape (runs_push (SW_raw [1; 0]) 1 (r_raw rt')) (d_front rt') (d_back rt') (r_tail rt')) MR)
            | None => None
            end
          else None
        | None => None
        end
      end.

Definition stepML_col (l : Runs) (rt : RTape) : option FastState :=
  match runs_remove [0; 0; 1; 1; 0; 1] l with
  | Some l' =>
    match takeDRTape rt with
    | Some (dn, rt') =>
      let rt1 := match r_raw rt' with [] => rt' | _ :: _ => flushAllToTail rt' end in
      Some (MkFastState l' (MkRTape [] (pushD (dn + 3)%pn 1 (d_front rt1)) (d_back rt1) (r_tail rt1)) ML)
    | None =>
      Some (MkFastState l' (MkRTape (runs_push (SW_raw [1; 1; 1; 1; 1; 1]) 1 (r_raw rt)) (d_front rt) (d_back rt) (r_tail rt)) ML)
    end
  | None => toRawAndStep l rt ML
  end.

Definition stepML_afterZero1 (l : Runs) (rt : RTape) : option FastState :=
  match takeS l with
  | Some (sn, l') =>
    let rt1 := match r_raw rt with [] => rt | _ :: _ => flushAllToTail rt end in
    Some (MkFastState l' (MkRTape [] (pushD sn 1 (d_front rt1)) (d_back rt1) (r_tail rt1)) ML)
  | None =>
    match runs_remove [1; 1] l with
    | Some l' =>
      match takeDRTape rt with
      | Some (dn, rt') => Some (MkFastState (runs_push (SW_raw [1; 0]) (dn + 1)%pn l') rt' MR)
      | None => stepML_col l rt
      end
    | None => stepML_col l rt
    end
  end.

Definition stepML_tailRest (l : Runs) (rt : RTape) : option FastState :=
  match runs_remove [1] l with
  | Some l1 =>
    if runs_zeros l1 then Some (MkFastState [] rt MJ)
    else stepML_afterZero1 l rt
  | None => stepML_afterZero1 l rt
  end.

Definition stepML_tail (l : Runs) (rt : RTape) : option FastState :=
  if runs_zeros l then
    match takeDRTape rt with
    | Some (a, rt1) =>
      match takeDRTape rt1 with
      | Some (b, rt2) =>
        let l' := runs_push (SW_raw [1; 0]) (b + 2)%pn (runs_push (SW_raw [1; 1]) a []) in
        Some (MkFastState l' (MkRTape (runs_push (SW_raw [1; 0]) 1 (r_raw rt2)) (d_front rt2) (d_back rt2) (r_tail rt2)) MR)
      | None =>
        match takeBitsRTape [1; 0] rt1 with
        | Some rt2 =>
          let l' :=
            if P.eqb a 0 then [(SW_S 0, 1%pn)]
            else runs_push (SW_raw [1; 0]) 2 (runs_push (SW_raw [1; 1]) a []) in
          Some (MkFastState l' (MkRTape (runs_push (SW_raw [1]) 1 (r_raw rt2)) (d_front rt2) (d_back rt2) (r_tail rt2)) MR)
        | None => stepML_tailRest l rt
        end
      end
    | None => stepML_tailRest l rt
    end
  else stepML_tailRest l rt.

Definition stepML (l : Runs) (rt : RTape) : option FastState :=
  match sweepLeftSuper false l rt with
  | Some s' => Some s'
  | None =>
    match l with
    | (SW_raw _, _) :: _ =>
      match stepML_raw l rt with
      | Some s' => Some s'
      | None => stepML_tail l rt
      end
    | _ => stepML_tail l rt
    end
  end.

Definition take10IfRaw (l : Runs) : P.t * Runs :=
  match l with
  | (SW_raw _, _) :: _ => take10 l
  | _ => (0%pn, l)
  end.

Definition stepMJ_turn (l : Runs) (rt : RTape) : option FastState :=
  let '(b, l1) := take10IfRaw l in
  let '(c111, l2) := take111 l1 in
  if P.eqb c111 0 then toRawAndStep l rt MJ
  else
    let b1 := (b + 1)%pn in
    match r_raw rt with
    | [] =>
      let '(hd, df', db', rtail') := doCallsDUpto 16 0 (d_front rt) (d_back rt) (r_tail rt) c111 in
      if negb (P.eqb hd 0) then
        let l' := runs_push (SW_raw [1; 0]) b1 (runs_push (SW_raw [1; 1; 1]) (c111 - hd)%pn l2) in
        Some (MkFastState l' (MkRTape [] df' db' rtail') ML)
      else
        let l' := runs_push (SW_raw [1; 0]) b1 (runs_push (SW_raw [1; 1; 1]) (c111 - 1)%pn l2) in
        Some (MkFastState l' rt MR)
    | _ :: _ =>
      let l' := runs_push (SW_raw [1; 0]) b1 (runs_push (SW_raw [1; 1; 1]) (c111 - 1)%pn l2) in
      Some (MkFastState l' rt MR)
    end.

Definition stepMJ_afterZero (l : Runs) (rt : RTape) : option FastState :=
  match takeS l with
  | Some (sn, l') =>
    let rt1 := match r_raw rt with [] => rt | _ :: _ => flushAllToTail rt end in
    Some (MkFastState l' (MkRTape [] (pushD (sn + 1)%pn 1 (d_front rt1)) (d_back rt1) (r_tail rt1)) ML)
  | None => stepMJ_turn l rt
  end.

Definition stepMJ (l : Runs) (rt : RTape) : option FastState :=
  match sweepLeftSuper true l rt with
  | Some s' => Some s'
  | None =>
    if runs_zeros l then
      match takeDRTape rt with
      | Some (n, rt1) =>
        let l' := runs_push (SW_raw [1; 0]) 2 (runs_push (SW_raw [1; 1]) (n + 1)%pn []) in
        Some (MkFastState l' (MkRTape (runs_push (SW_raw [1]) 1 (r_raw rt1)) (d_front rt1) (d_back rt1) (r_tail rt1)) MR)
      | None => stepMJ_afterZero l rt
      end
    else stepMJ_afterZero l rt
  end.

Definition stepFast (s : FastState) : option FastState :=
  let rt := normRTape (fs_R s) in
  let l := fs_L s in
  match fs_mode s with
  | RAW q d => stepRaw l rt q d
  | MR => stepMR l rt
  | ML => stepML l rt
  | MJ => stepMJ l rt
  end.

Fixpoint run_pow (k : nat) (s : FastState) : option FastState :=
  match k with
  | O => stepFast s
  | S k' =>
    match run_pow k' s with
    | Some s1 => run_pow k' s1
    | None => None
    end
  end.

Definition initFastC : FastState := MkFastState [] (MkRTape [] [] [] []) (RAW C R).
Definition is_none {A} (o : option A) : bool := match o with None => true | Some _ => false end.
End Packed.

(* Each function commutes with decoding. In matching branches solve13
   proves that the scrutinees agree before splitting on the packed one. *)
Module Refine.
Module B := Packed.
Definition both {A B C D} (f:A->C) (g:B->D) (p:A*B) :=
  match p with (x,y) => (f x,g y) end.
Definition ds : B.Digits -> Digits := map (both P.val P.val).
Definition sw w :=
  match w with
  | B.SW_raw l => SW_raw l
  | B.SW_D n => SW_D (P.val n)
  | B.SW_S n => SW_S (P.val n)
  | B.SW_PL n => SW_PL (P.val n)
  | B.SW_DEF a k => SW_DEF (P.val a) (P.val k)
  | B.SW_DF d => SW_DF (ds d)
  | B.SW_DB d => SW_DB (ds d)
  end.
Definition rs : B.Runs -> Runs := map (both sw P.val).
Definition rt r := MkRTape (rs (B.r_raw r)) (ds (B.d_front r)) (ds (B.d_back r)) (rs (B.r_tail r)).
Definition fs s := MkFastState (rs (B.fs_L s)) (rt (B.fs_R s)) (B.fs_mode s).
Definition defres v :=
  match v with
  | B.DSR_done m d e t => DSR_done m (ds d) (ds e) (rs t)
  | B.DSR_toMR l d e t => DSR_toMR (rs l) (ds d) (ds e) (rs t)
  | B.DSR_fail => DSR_fail
  end.
Definition sls v :=
  match v with
  | B.SLS_cont p m l d e t => SLS_cont p m (rs l) (ds d) (ds e) (rs t)
  | B.SLS_stop p l d e t m => SLS_stop p (rs l) (ds d) (ds e) (rs t) m
  end.

Ltac decoder ty :=
  lazymatch ty with
  | P.t => constr:(P.val)
  | U.BigUint => constr:(P.pos)
  | B.Digits => constr:(ds)
  | B.Runs => constr:(rs)
  | B.SymWord => constr:(sw)
  | B.RTape => constr:(rt)
  | B.FastState => constr:(fs)
  | B.DefSweepRes => constr:(defres)
  | B.SweepLeftState => constr:(sls)
  | list Sym => constr:(@id (list Sym))
  | option Sym => constr:(@id (option Sym))
  | option ?A => let f := decoder A in constr:(option_map f)
  | list ?A => let f := decoder A in constr:(map f)
  | (?A * ?B)%type => let f := decoder A in let g := decoder B in constr:(both f g)
  | _ => constr:(@id ty)
  end.

Lemma mod2_1_ref x : B.mod2_1 x = mod2_1 (P.val x).
Proof. rewrite mod2_1_eq. apply P.odd_ok. Qed.
Lemma mod2_0_ref x : B.mod2_0 x = mod2_0 (P.val x).
Proof. rewrite mod2_0_eq. apply P.even_ok. Qed.
Lemma mul2_ref x : P.val (B.mul2 x) = mul2 (P.val x).
Proof. apply P.mul2_ok. Qed.

Ltac topcase term :=
  lazymatch term with
  | match ?a with _ => _ end => constr:(a)
  | ?f (match ?a with _ => _ end) => constr:(a)
  end.

Ltac norm13 := cbn [id map option_map both ds rs sw rt fs sls defres P.val B.r_raw B.d_front B.d_back B.r_tail B.fs_mode B.fs_R B.fs_L r_raw d_front d_back r_tail fs_mode fs_R fs_L].
Ltac solve13 :=
  norm13;
  first [ reflexivity
  | progress autorewrite with ref13; solve13
  | match goal with
    | IH: forall _, _ |- _ => progress rewrite IH; solve13
    | IH: _ = _ |- _ => progress rewrite IH; solve13
    end
  | lazymatch goal with
    | |- ?x = ?y =>
      let a := topcase x in let b := topcase y in
      let ty := type of a in
      let d := decoder ty in
      let e := fresh "rel" in
      assert (e : d a = b) by solve13;
      try rewrite <- e; clear e; destruct a; solve13
    end
  | progress f_equal; solve13 | match goal with |- ?G => idtac G; fail 20 end ].
Lemma rt_mk a b c d : rt (B.MkRTape a b c d) = MkRTape (rs a) (ds b) (ds c) (rs d).
Proof. reflexivity. Qed.
Lemma fs_mk a b c : fs (B.MkFastState a b c) = MkFastState (rs a) (rt b) c.
Proof. reflexivity. Qed.
Create HintDb ref13.
#[local] Hint Rewrite rt_mk fs_mk P.add_ok P.sub_ok P.mul_ok P.modulo_ok P.leb_ok P.eqb_ok P.ltb_ok P.div_ok P.div2_ok P.pred_ok mod2_1_ref mod2_0_ref mul2_ref : ref13.

Lemma capDiv_ref z_cnt z_k0 z_step_h :
  P.val (B.capDiv z_cnt z_k0 z_step_h) = capDiv (P.val z_cnt) (P.val z_k0) (P.val z_step_h).
Proof. unfold B.capDiv, capDiv; solve13. Qed.
#[local] Hint Rewrite capDiv_ref : ref13.

Lemma beqDigits_ref z_xs z_ys :
  B.beqDigits z_xs z_ys = beqDigits (ds z_xs) (ds z_ys).
Proof. revert z_ys. induction z_xs; intros; norm13; cbn [B.beqDigits beqDigits]; solve13. Qed.
#[local] Hint Rewrite beqDigits_ref : ref13.

Lemma pushD_ref z_n z_k z_ds :
  ds (B.pushD z_n z_k z_ds) = pushD (P.val z_n) (P.val z_k) (ds z_ds).
Proof. unfold B.pushD, pushD; solve13. Qed.
#[local] Hint Rewrite pushD_ref : ref13.

Lemma pushDRevAux_ref z_xs z_acc :
  ds (B.pushDRevAux z_xs z_acc) = pushDRevAux (ds z_xs) (ds z_acc).
Proof. revert z_acc. induction z_xs; intros; norm13; cbn [B.pushDRevAux pushDRevAux]; solve13. Qed.
#[local] Hint Rewrite pushDRevAux_ref : ref13.

Lemma popDList_ref z_xs :
  (option_map (both P.val ds)) (B.popDList z_xs) = popDList (ds z_xs).
Proof. induction z_xs; intros; norm13; cbn [B.popDList popDList]; solve13. Qed.
#[local] Hint Rewrite popDList_ref : ref13.

Lemma sw_isEmpty_ref z_w :
  B.sw_isEmpty z_w = sw_isEmpty (sw z_w).
Proof. unfold B.sw_isEmpty, sw_isEmpty; solve13. Qed.
#[local] Hint Rewrite sw_isEmpty_ref : ref13.

Lemma sw_beq_ref z_w z_v :
  B.sw_beq z_w z_v = sw_beq (sw z_w) (sw z_v).
Proof. unfold B.sw_beq, sw_beq; solve13. Qed.
#[local] Hint Rewrite sw_beq_ref : ref13.

Lemma runs_push_ref z_w z_n z_xs :
  rs (B.runs_push z_w z_n z_xs) = runs_push (sw z_w) (P.val z_n) (rs z_xs).
Proof. unfold B.runs_push, runs_push; solve13. Qed.
#[local] Hint Rewrite runs_push_ref : ref13.

Lemma pushPL_ref z_n z_kp z_xs :
  rs (B.pushPL z_n z_kp z_xs) = pushPL (P.val z_n) (P.val z_kp) (rs z_xs).
Proof. unfold B.pushPL, pushPL; solve13. Qed.
#[local] Hint Rewrite pushPL_ref : ref13.

Lemma pushDEF1_ref z_a z_k z_xs :
  rs (B.pushDEF1 z_a z_k z_xs) = pushDEF1 (P.val z_a) (P.val z_k) (rs z_xs).
Proof. unfold B.pushDEF1, pushDEF1; solve13. Qed.
#[local] Hint Rewrite pushDEF1_ref : ref13.

Lemma pushS1_ref z_n z_xs :
  rs (B.pushS1 z_n z_xs) = pushS1 (P.val z_n) (rs z_xs).
Proof. unfold B.pushS1, pushS1; solve13. Qed.
#[local] Hint Rewrite pushS1_ref : ref13.

Lemma put_ref z_xs z_ys :
  rs (B.put z_xs z_ys) = put (rs z_xs) (rs z_ys).
Proof. revert z_ys. induction z_xs; intros; norm13; cbn [B.put put]; solve13. Qed.
#[local] Hint Rewrite put_ref : ref13.

Lemma unpackDFHead_ref z_xs :
  rs (B.unpackDFHead z_xs) = unpackDFHead (rs z_xs).
Proof. unfold B.unpackDFHead, unpackDFHead; solve13. Qed.
#[local] Hint Rewrite unpackDFHead_ref : ref13.

Lemma unpackDHead_ref z_xs :
  rs (B.unpackDHead z_xs) = unpackDHead (rs z_xs).
Proof. unfold B.unpackDHead, unpackDHead; solve13. Qed.
#[local] Hint Rewrite unpackDHead_ref : ref13.

Lemma runs_pop_ref z_xs :
  (both id rs) (B.runs_pop z_xs) = runs_pop (rs z_xs).
Proof. induction z_xs; intros; norm13; cbn [B.runs_pop runs_pop]; solve13. Qed.
#[local] Hint Rewrite runs_pop_ref : ref13.

Lemma runs_remove_ref z_w z_xs :
  (option_map rs) (B.runs_remove z_w z_xs) = runs_remove z_w (rs z_xs).
Proof. revert z_xs. induction z_w; intros; norm13; cbn [B.runs_remove runs_remove]; solve13. Qed.
#[local] Hint Rewrite runs_remove_ref : ref13.

Lemma sw_all_zero_ref z_w :
  B.sw_all_zero z_w = sw_all_zero (sw z_w).
Proof. unfold B.sw_all_zero, sw_all_zero; solve13. Qed.
#[local] Hint Rewrite sw_all_zero_ref : ref13.

Lemma runs_zeros_ref z_xs :
  B.runs_zeros z_xs = runs_zeros (rs z_xs).
Proof. induction z_xs; intros; norm13; cbn [B.runs_zeros runs_zeros]; solve13. Qed.
#[local] Hint Rewrite runs_zeros_ref : ref13.

Lemma runs_popStrict_ref z_xs :
  (option_map (both id rs)) (B.runs_popStrict z_xs) = runs_popStrict (rs z_xs).
Proof. induction z_xs; intros; norm13; cbn [B.runs_popStrict runs_popStrict]; solve13. Qed.
#[local] Hint Rewrite runs_popStrict_ref : ref13.

Lemma runs_removeStrict_ref z_w z_xs :
  (option_map rs) (B.runs_removeStrict z_w z_xs) = runs_removeStrict z_w (rs z_xs).
Proof. revert z_xs. induction z_w; intros; norm13; cbn [B.runs_removeStrict runs_removeStrict]; solve13. Qed.
#[local] Hint Rewrite runs_removeStrict_ref : ref13.

Lemma splitOnesAux_ref z_p z_w :
  (both P.val id) (B.splitOnesAux z_p z_w) = splitOnesAux (P.val z_p) z_w.
Proof. revert z_p. induction z_w; intros; norm13; cbn [B.splitOnesAux splitOnesAux]; solve13. Qed.
#[local] Hint Rewrite splitOnesAux_ref : ref13.

Lemma takeOnesAux_ref z_acc z_xs :
  (both P.val rs) (B.takeOnesAux z_acc z_xs) = takeOnesAux (P.val z_acc) (rs z_xs).
Proof. revert z_acc. induction z_xs; intros; norm13; cbn [B.takeOnesAux takeOnesAux]; solve13. Qed.
#[local] Hint Rewrite takeOnesAux_ref : ref13.

Lemma takeOnes_ref z_xs :
  (both P.val rs) (B.takeOnes z_xs) = takeOnes (rs z_xs).
Proof. unfold B.takeOnes, takeOnes; solve13. Qed.
#[local] Hint Rewrite takeOnes_ref : ref13.

Lemma take111_ref z_xs :
  (both P.val rs) (B.take111 z_xs) = take111 (rs z_xs).
Proof. unfold B.take111, take111; solve13. Qed.
#[local] Hint Rewrite take111_ref : ref13.

Lemma take11_ref z_xs :
  (both P.val rs) (B.take11 z_xs) = take11 (rs z_xs).
Proof. unfold B.take11, take11; solve13. Qed.
#[local] Hint Rewrite take11_ref : ref13.

Lemma take10Fuel_ref z_fuel z_acc z_xs :
  (both P.val rs) (B.take10Fuel z_fuel z_acc z_xs) = take10Fuel z_fuel (P.val z_acc) (rs z_xs).
Proof. revert z_acc z_xs. induction z_fuel; intros; norm13; cbn [B.take10Fuel take10Fuel]; solve13. Qed.
#[local] Hint Rewrite take10Fuel_ref : ref13.

Lemma take10_ref z_xs :
  (both P.val rs) (B.take10 z_xs) = take10 (rs z_xs).
Proof. unfold B.take10, take10; solve13. Qed.
#[local] Hint Rewrite take10_ref : ref13.

Lemma peelZeroTen_ref z_xs :
  (option_map (both P.val rs)) (B.peelZeroTen z_xs) = peelZeroTen (rs z_xs).
Proof. unfold B.peelZeroTen, peelZeroTen; solve13. Qed.
#[local] Hint Rewrite peelZeroTen_ref : ref13.

Lemma take01Fuel_ref z_fuel z_acc z_xs :
  (both P.val rs) (B.take01Fuel z_fuel z_acc z_xs) = take01Fuel z_fuel (P.val z_acc) (rs z_xs).
Proof. revert z_acc z_xs. induction z_fuel; intros; norm13; cbn [B.take01Fuel take01Fuel]; solve13. Qed.
#[local] Hint Rewrite take01Fuel_ref : ref13.

Lemma take01_ref z_xs :
  (both P.val rs) (B.take01 z_xs) = take01 (rs z_xs).
Proof. unfold B.take01, take01; solve13. Qed.
#[local] Hint Rewrite take01_ref : ref13.

Lemma take0101StrictFuel_ref z_fuel z_acc z_xs :
  (both P.val rs) (B.take0101StrictFuel z_fuel z_acc z_xs) = take0101StrictFuel z_fuel (P.val z_acc) (rs z_xs).
Proof. revert z_acc z_xs. induction z_fuel; intros; norm13; cbn [B.take0101StrictFuel take0101StrictFuel]; solve13. Qed.
#[local] Hint Rewrite take0101StrictFuel_ref : ref13.

Lemma take0101Strict_ref z_xs :
  (both P.val rs) (B.take0101Strict z_xs) = take0101Strict (rs z_xs).
Proof. unfold B.take0101Strict, take0101Strict; solve13. Qed.
#[local] Hint Rewrite take0101Strict_ref : ref13.

Lemma takeD_ref z_xs :
  (option_map (both P.val rs)) (B.takeD z_xs) = takeD (rs z_xs).
Proof. unfold B.takeD, takeD; solve13. Qed.
#[local] Hint Rewrite takeD_ref : ref13.

Lemma takeDStrict_ref z_xs :
  (option_map (both P.val rs)) (B.takeDStrict z_xs) = takeDStrict (rs z_xs).
Proof. unfold B.takeDStrict, takeDStrict; solve13. Qed.
#[local] Hint Rewrite takeDStrict_ref : ref13.

Lemma takeS_ref z_xs :
  (option_map (both P.val rs)) (B.takeS z_xs) = takeS (rs z_xs).
Proof. unfold B.takeS, takeS; solve13. Qed.
#[local] Hint Rewrite takeS_ref : ref13.

Lemma hasD_ref z_rt :
  B.hasD z_rt = hasD (rt z_rt).
Proof. unfold B.hasD, hasD; solve13. Qed.
#[local] Hint Rewrite hasD_ref : ref13.

Lemma flushDBack_ref z_db z_rt :
  rs (B.flushDBack z_db z_rt) = flushDBack (ds z_db) (rs z_rt).
Proof. unfold B.flushDBack, flushDBack; solve13. Qed.
#[local] Hint Rewrite flushDBack_ref : ref13.

Lemma flushDFront_ref z_df z_rt :
  rs (B.flushDFront z_df z_rt) = flushDFront (ds z_df) (rs z_rt).
Proof. unfold B.flushDFront, flushDFront; solve13. Qed.
#[local] Hint Rewrite flushDFront_ref : ref13.

Lemma flushDToTail_ref z_df z_db z_rt :
  rs (B.flushDToTail z_df z_db z_rt) = flushDToTail (ds z_df) (ds z_db) (rs z_rt).
Proof. unfold B.flushDToTail, flushDToTail; solve13. Qed.
#[local] Hint Rewrite flushDToTail_ref : ref13.

Lemma flushAllToTail_ref z_rt :
  rt (B.flushAllToTail z_rt) = flushAllToTail (rt z_rt).
Proof. unfold B.flushAllToTail, flushAllToTail; solve13. Qed.
#[local] Hint Rewrite flushAllToTail_ref : ref13.

Lemma ds_rev d : ds (rev_append d []) = rev_append (ds d) [].
Proof. rewrite !rev_append_rev, !app_nil_r. unfold ds. rewrite map_rev. reflexivity. Qed.
#[local] Hint Rewrite ds_rev : ref13.

Lemma absorbRawD_ref z_rr z_df :
  (both rs ds) (B.absorbRawD z_rr z_df) = absorbRawD (rs z_rr) (ds z_df).
Proof. revert z_df. induction z_rr; intros; norm13; cbn [B.absorbRawD absorbRawD]; solve13. Qed.
#[local] Hint Rewrite absorbRawD_ref : ref13.

Lemma leLen_ref z_n z_ds :
  B.leLen z_n z_ds = leLen z_n (ds z_ds).
Proof. revert z_ds. induction z_n; intros; norm13; cbn [B.leLen leLen]; solve13. Qed.
#[local] Hint Rewrite leLen_ref : ref13.

Lemma appendDigits_ref z_xs z_ys :
  ds (B.appendDigits z_xs z_ys) = appendDigits (ds z_xs) (ds z_ys).
Proof. revert z_ys. induction z_xs; intros; norm13; cbn [B.appendDigits appendDigits]; solve13. Qed.
#[local] Hint Rewrite appendDigits_ref : ref13.

Lemma absorbTailFast_ref z_df z_db z_rt :
  (both (both ds ds) rs) (B.absorbTailFast z_df z_db z_rt) = absorbTailFast (ds z_df) (ds z_db) (rs z_rt).
Proof. revert z_df z_db. induction z_rt; intros; norm13; cbn [B.absorbTailFast absorbTailFast]; solve13. Qed.
#[local] Hint Rewrite absorbTailFast_ref : ref13.

Lemma cleanTailZeros_ref z_rt :
  rs (B.cleanTailZeros z_rt) = cleanTailZeros (rs z_rt).
Proof. unfold B.cleanTailZeros, cleanTailZeros; solve13. Qed.
#[local] Hint Rewrite cleanTailZeros_ref : ref13.

Lemma normRTape_ref z_rt :
  rt (B.normRTape z_rt) = normRTape (rt z_rt).
Proof. unfold B.normRTape, normRTape; solve13. Qed.
#[local] Hint Rewrite normRTape_ref : ref13.

Lemma splitHalfAux_ref z_fast z_slow z_acc :
  (both ds ds) (B.splitHalfAux z_fast z_slow z_acc) = splitHalfAux (ds z_fast) (ds z_slow) (ds z_acc).
Proof. revert z_fast z_slow z_acc. fix IH 1. intros [|x [|y xs]] [|z zs] acc; norm13; cbn [B.splitHalfAux splitHalfAux]; solve13. Qed.
#[local] Hint Rewrite splitHalfAux_ref : ref13.

Lemma popDFrontOneAux_ref z_df z_db :
  (option_map (both (both P.val ds) ds)) (B.popDFrontOneAux z_df z_db) = popDFrontOneAux (ds z_df) (ds z_db).
Proof. unfold B.popDFrontOneAux, popDFrontOneAux; solve13. Qed.
#[local] Hint Rewrite popDFrontOneAux_ref : ref13.

Lemma popDBackOneAux_ref z_df z_db :
  (option_map (both (both P.val ds) ds)) (B.popDBackOneAux z_df z_db) = popDBackOneAux (ds z_df) (ds z_db).
Proof. unfold B.popDBackOneAux, popDBackOneAux; solve13. Qed.
#[local] Hint Rewrite popDBackOneAux_ref : ref13.

Lemma sweepDFront_ref z_l z_df :
  rs (B.sweepDFront z_l z_df) = sweepDFront (rs z_l) (ds z_df).
Proof. revert z_l. induction z_df; intros; norm13; cbn [B.sweepDFront sweepDFront]; solve13. Qed.
#[local] Hint Rewrite sweepDFront_ref : ref13.

Lemma sweepDBack_ref z_l z_db :
  rs (B.sweepDBack z_l z_db) = sweepDBack (rs z_l) (ds z_db).
Proof. unfold B.sweepDBack, sweepDBack; solve13. Qed.
#[local] Hint Rewrite sweepDBack_ref : ref13.

Lemma sweepRight_ref z_l z_df z_db :
  rs (B.sweepRight z_l z_df z_db) = sweepRight (rs z_l) (ds z_df) (ds z_db).
Proof. unfold B.sweepRight, sweepRight; solve13. Qed.
#[local] Hint Rewrite sweepRight_ref : ref13.

Lemma popBitRTapeNoNorm_ref z_rt :
  (both id rt) (B.popBitRTapeNoNorm z_rt) = popBitRTapeNoNorm (rt z_rt).
Proof. unfold B.popBitRTapeNoNorm, popBitRTapeNoNorm; solve13. Qed.
#[local] Hint Rewrite popBitRTapeNoNorm_ref : ref13.

Lemma popBitRTape_ref z_rt :
  (both id rt) (B.popBitRTape z_rt) = popBitRTape (rt z_rt).
Proof. unfold B.popBitRTape, popBitRTape; solve13. Qed.
#[local] Hint Rewrite popBitRTape_ref : ref13.

Lemma peekFirstBitRuns_ref z_xs :
  B.peekFirstBitRuns z_xs = peekFirstBitRuns (rs z_xs).
Proof. induction z_xs; intros; norm13; cbn [B.peekFirstBitRuns peekFirstBitRuns]; solve13. Qed.
#[local] Hint Rewrite peekFirstBitRuns_ref : ref13.

Lemma takeBitsRTapeAux_ref z_pat z_rt :
  (option_map rt) (B.takeBitsRTapeAux z_pat z_rt) = takeBitsRTapeAux z_pat (rt z_rt).
Proof. revert z_rt. induction z_pat; intros; norm13; cbn [B.takeBitsRTapeAux takeBitsRTapeAux]; solve13. Qed.
#[local] Hint Rewrite takeBitsRTapeAux_ref : ref13.

Lemma takeBitsRTape_ref z_pat z_rt :
  (option_map rt) (B.takeBitsRTape z_pat z_rt) = takeBitsRTape z_pat (rt z_rt).
Proof. unfold B.takeBitsRTape, takeBitsRTape; solve13. Qed.
#[local] Hint Rewrite takeBitsRTape_ref : ref13.

Lemma takeDRTape_ref z_rt0 :
  (option_map (both P.val rt)) (B.takeDRTape z_rt0) = takeDRTape (rt z_rt0).
Proof. unfold B.takeDRTape, takeDRTape. rewrite <- normRTape_ref. generalize (B.normRTape z_rt0). intros. solve13. Qed.
#[local] Hint Rewrite takeDRTape_ref : ref13.

Lemma peelRawD_ref z_fuel z_xs :
  rs (B.peelRawD z_fuel z_xs) = peelRawD z_fuel (rs z_xs).
Proof. revert z_xs. induction z_fuel; intros; norm13; cbn [B.peelRawD peelRawD]; solve13. Qed.
#[local] Hint Rewrite peelRawD_ref : ref13.

Lemma normImmTail_ref z_xs :
  rs (B.normImmTail z_xs) = normImmTail (rs z_xs).
Proof. unfold B.normImmTail, normImmTail; solve13. Qed.
#[local] Hint Rewrite normImmTail_ref : ref13.

Lemma rawStep_ref z_l z_rt z_q z_d :
  (option_map fs) (B.rawStep z_l z_rt z_q z_d) = rawStep (rs z_l) (rt z_rt) z_q z_d.
Proof. destruct z_d; unfold B.rawStep,rawStep.
  - rewrite <- runs_pop_ref. destruct (B.runs_pop z_l) as [s l]. cbn [both id]. unfold id.
    destruct (src_tm (z_q,s)) as [[[b d] q]|]; [destruct d|]; solve13.
  - rewrite <- popBitRTape_ref. destruct (B.popBitRTape z_rt) as [s r]. cbn [both id]. unfold id.
    destruct (src_tm (z_q,s)) as [[[b d] q]|]; [destruct d|]; solve13. Qed.
#[local] Hint Rewrite rawStep_ref : ref13.

Lemma toRawAndStep_ref z_l z_rt z_m :
  (option_map fs) (B.toRawAndStep z_l z_rt z_m) = toRawAndStep (rs z_l) (rt z_rt) z_m.
Proof. unfold B.toRawAndStep, toRawAndStep; solve13. Qed.
#[local] Hint Rewrite toRawAndStep_ref : ref13.

Lemma stepRawA0Scan_ref z_l z_rt :
  (option_map fs) (B.stepRawA0Scan z_l z_rt) = stepRawA0Scan (rs z_l) (rt z_rt).
Proof. unfold B.stepRawA0Scan, stepRawA0Scan; solve13. Qed.
#[local] Hint Rewrite stepRawA0Scan_ref : ref13.

Lemma stepRaw_ref z_l z_rt z_q z_d :
  (option_map fs) (B.stepRaw z_l z_rt z_q z_d) = stepRaw (rs z_l) (rt z_rt) z_q z_d.
Proof. unfold B.stepRaw, stepRaw; solve13. Qed.
#[local] Hint Rewrite stepRaw_ref : ref13.

Lemma decode_cond {A B} (f:A->B) (b:bool) (x y:A) :
  f (if b then x else y) = if b then f x else f y.
Proof. destruct b; reflexivity. Qed.
#[local] Hint Rewrite (decode_cond P.val) (decode_cond ds) (decode_cond rs)
   (decode_cond rt) (decode_cond fs) : ref13.
Ltac solve13n :=
  norm13; try unfold id;
  first [ reflexivity
  | match goal with
    | IH: forall _, _ |- _ => progress rewrite IH; solve13n
    | IH: _ = _ |- _ => progress rewrite IH; solve13n
    end
  | lazymatch goal with
    | |- ?x = ?y =>
      let a := topcase x in let b := topcase y in
      let ty := type of a in
      let d := decoder ty in
      let e := fresh "rel" in
      assert (e : d a = b) by solve13n;
      try rewrite <- e; clear e; destruct a; solve13n
    end
  | progress autorewrite with ref13; solve13n
  | progress f_equal; solve13n | match goal with |- ?G => idtac G; fail 20 end ].

Lemma doCallsDSlow_ref z_df z_db z_rtail z_h z_allowDefect :
  (option_map (both (both (both P.val ds) ds) rs)) (B.doCallsDSlow z_df z_db z_rtail z_h z_allowDefect) = doCallsDSlow (ds z_df) (ds z_db) (rs z_rtail) (P.val z_h) z_allowDefect.
Proof. unfold B.doCallsDSlow, doCallsDSlow; solve13n. Qed.
#[local] Hint Rewrite doCallsDSlow_ref : ref13.

Lemma doCallsD_ref z_df z_db z_rtail z_h z_allowDefect :
  (option_map (both (both (both P.val ds) ds) rs)) (B.doCallsD z_df z_db z_rtail z_h z_allowDefect) = doCallsD (ds z_df) (ds z_db) (rs z_rtail) (P.val z_h) z_allowDefect.
Proof. unfold B.doCallsD, doCallsD; solve13n. Qed.
#[local] Hint Rewrite doCallsD_ref : ref13.

Lemma doCallsDUpto_ref z_fuel z_done z_df z_db z_rtail z_req :
  (both (both (both P.val ds) ds) rs) (B.doCallsDUpto z_fuel z_done z_df z_db z_rtail z_req) = doCallsDUpto z_fuel (P.val z_done) (ds z_df) (ds z_db) (rs z_rtail) (P.val z_req).
Proof. revert z_done z_df z_db z_rtail z_req. induction z_fuel; intros; norm13; cbn [B.doCallsDUpto doCallsDUpto]; solve13n. Qed.
#[local] Hint Rewrite doCallsDUpto_ref : ref13.

Lemma stepMR_D_ref z_l z_df z_db z_rtail :
  fs (B.stepMR_D z_l z_df z_db z_rtail) = stepMR_D (rs z_l) (ds z_df) (ds z_db) (rs z_rtail).
Proof. unfold B.stepMR_D, stepMR_D; solve13n. Qed.
#[local] Hint Rewrite stepMR_D_ref : ref13.

Lemma trySweepMR_a0_ref z_m z_l :
  (option_map rs) (B.trySweepMR_a0 z_m z_l) = trySweepMR_a0 (P.val z_m) (rs z_l).
Proof. unfold B.trySweepMR_a0, trySweepMR_a0; solve13n. Qed.
#[local] Hint Rewrite trySweepMR_a0_ref : ref13.

Lemma sweepMRDigits_ref z_ds z_prog z_hasPend z_pendN z_l :
  (both (both id rs) ds) (B.sweepMRDigits z_ds z_prog z_hasPend z_pendN z_l) = sweepMRDigits (ds z_ds) z_prog z_hasPend (P.val z_pendN) (rs z_l).
Proof. revert z_prog z_hasPend z_pendN z_l. induction z_ds; intros; norm13; cbn [B.sweepMRDigits sweepMRDigits]; solve13n. Qed.
#[local] Hint Rewrite sweepMRDigits_ref : ref13.

Lemma sweepMRTailStepOne_ref z_prog z_l z_rt :
  (both (both (both id id) rs) rs) (B.sweepMRTailStepOne z_prog z_l z_rt) = sweepMRTailStepOne z_prog (rs z_l) (rs z_rt).
Proof. unfold B.sweepMRTailStepOne, sweepMRTailStepOne; solve13n. Qed.
#[local] Hint Rewrite sweepMRTailStepOne_ref : ref13.

Lemma sweepMRTailOne_ref z_prog z_l z_rt :
  (both (both (both id id) rs) rs) (B.sweepMRTailOne z_prog z_l z_rt) = sweepMRTailOne z_prog (rs z_l) (rs z_rt).
Proof. unfold B.sweepMRTailOne, sweepMRTailOne; solve13n. Qed.
#[local] Hint Rewrite sweepMRTailOne_ref : ref13.

Lemma sweepMRTailPow_ref z_k z_prog z_l z_rt :
  (both (both (both id id) rs) rs) (B.sweepMRTailPow z_k z_prog z_l z_rt) = sweepMRTailPow z_k z_prog (rs z_l) (rs z_rt).
Proof. revert z_prog z_l z_rt. induction z_k; intros; norm13; cbn [B.sweepMRTailPow sweepMRTailPow]; solve13n. Qed.
#[local] Hint Rewrite sweepMRTailPow_ref : ref13.

Lemma flush_r_tail t : rs (B.r_tail (B.flushAllToTail t)) = r_tail (flushAllToTail (rt t)).
Proof. rewrite <- flushAllToTail_ref. reflexivity. Qed.
#[local] Hint Rewrite flush_r_tail : ref13.
Lemma flush_r_raw t : rs (B.r_raw (B.flushAllToTail t)) = r_raw (flushAllToTail (rt t)).
Proof. rewrite <- flushAllToTail_ref. reflexivity. Qed.
#[local] Hint Rewrite flush_r_raw : ref13.
Lemma flush_d_front t : ds (B.d_front (B.flushAllToTail t)) = d_front (flushAllToTail (rt t)).
Proof. rewrite <- flushAllToTail_ref. reflexivity. Qed.
#[local] Hint Rewrite flush_d_front : ref13.
Lemma flush_d_back t : ds (B.d_back (B.flushAllToTail t)) = d_back (flushAllToTail (rt t)).
Proof. rewrite <- flushAllToTail_ref. reflexivity. Qed.
#[local] Hint Rewrite flush_d_back : ref13.

Lemma stepMR_imm_ref z_l z_rt1 :
  (option_map fs) (B.stepMR_imm z_l z_rt1) = stepMR_imm (rs z_l) (rs z_rt1).
Proof. unfold B.stepMR_imm, stepMR_imm; solve13n. Qed.
#[local] Hint Rewrite stepMR_imm_ref : ref13.

Lemma stepMR_tailNoImm_ref z_l z_rt :
  (option_map fs) (B.stepMR_tailNoImm z_l z_rt) = stepMR_tailNoImm (rs z_l) (rs z_rt).
Proof. unfold B.stepMR_tailNoImm, stepMR_tailNoImm; solve13n. Qed.
#[local] Hint Rewrite stepMR_tailNoImm_ref : ref13.

Lemma stepMR_tailRest_ref z_l z_rt :
  (option_map fs) (B.stepMR_tailRest z_l z_rt) = stepMR_tailRest (rs z_l) (rs z_rt).
Proof. unfold B.stepMR_tailRest, stepMR_tailRest; solve13n. Qed.
#[local] Hint Rewrite stepMR_tailRest_ref : ref13.

Lemma stepMR_tail_ref z_l z_rt :
  (option_map fs) (B.stepMR_tail z_l z_rt) = stepMR_tail (rs z_l) (rs z_rt).
Proof. unfold B.stepMR_tail, stepMR_tail; solve13n. Qed.
#[local] Hint Rewrite stepMR_tail_ref : ref13.

Lemma stepMR_ref z_l z_rt :
  (option_map fs) (B.stepMR z_l z_rt) = stepMR (rs z_l) (rt z_rt).
Proof. unfold B.stepMR, stepMR; solve13n. Qed.
#[local] Hint Rewrite stepMR_ref : ref13.

Lemma hasDLists_ref z_df z_db :
  B.hasDLists z_df z_db = hasDLists (ds z_df) (ds z_db).
Proof. unfold B.hasDLists, hasDLists; solve13n. Qed.
#[local] Hint Rewrite hasDLists_ref : ref13.

Lemma availPLCount_ref z_cnt z_step_h z_df z_db z_rtail :
  P.val (B.availPLCount z_cnt z_step_h z_df z_db z_rtail) = availPLCount (P.val z_cnt) (P.val z_step_h) (ds z_df) (ds z_db) (rs z_rtail).
Proof. unfold B.availPLCount, availPLCount; solve13n. Qed.
#[local] Hint Rewrite availPLCount_ref : ref13.

Lemma unfoldPL1_ref z_pl_n z_cnt z_lrest :
  rs (B.unfoldPL1 z_pl_n z_cnt z_lrest) = unfoldPL1 (P.val z_pl_n) (P.val z_cnt) (rs z_lrest).
Proof. unfold B.unfoldPL1, unfoldPL1; solve13n. Qed.
#[local] Hint Rewrite unfoldPL1_ref : ref13.

Lemma unfoldDEF1_ref z_a z_k z_cnt z_lrest :
  rs (B.unfoldDEF1 z_a z_k z_cnt z_lrest) = unfoldDEF1 (P.val z_a) (P.val z_k) (P.val z_cnt) (rs z_lrest).
Proof. unfold B.unfoldDEF1, unfoldDEF1; solve13n. Qed.
#[local] Hint Rewrite unfoldDEF1_ref : ref13.

Lemma handleDefInSweep_ref z_a z_k z_isMJ z_df z_db z_rtail z_lBase :
  defres (B.handleDefInSweep z_a z_k z_isMJ z_df z_db z_rtail z_lBase) = handleDefInSweep (P.val z_a) (P.val z_k) z_isMJ (ds z_df) (ds z_db) (rs z_rtail) (rs z_lBase).
Proof. unfold B.handleDefInSweep, handleDefInSweep; solve13n. Qed.
#[local] Hint Rewrite handleDefInSweep_ref : ref13.

Lemma sweepLeftOne_ref z_prog z_isMJ z_l z_df z_db z_rtail :
  sls (B.sweepLeftOne z_prog z_isMJ z_l z_df z_db z_rtail) = sweepLeftOne z_prog z_isMJ (rs z_l) (ds z_df) (ds z_db) (rs z_rtail).
Proof. unfold B.sweepLeftOne, sweepLeftOne; solve13n. Qed.
#[local] Hint Rewrite sweepLeftOne_ref : ref13.

Lemma sweepLeftPow_ref z_k z_st :
  sls (B.sweepLeftPow z_k z_st) = sweepLeftPow z_k (sls z_st).
Proof. revert z_st. induction z_k; intros; norm13; cbn [B.sweepLeftPow sweepLeftPow]; solve13n. Qed.
#[local] Hint Rewrite sweepLeftPow_ref : ref13.

Lemma sweepLeftRun_ref z_k z_prog z_isMJ z_l z_df z_db z_rtail :
  (both (both (both (both (both id rs) ds) ds) rs) id) (B.sweepLeftRun z_k z_prog z_isMJ z_l z_df z_db z_rtail) = sweepLeftRun z_k z_prog z_isMJ (rs z_l) (ds z_df) (ds z_db) (rs z_rtail).
Proof. unfold B.sweepLeftRun, sweepLeftRun; solve13n. Qed.
#[local] Hint Rewrite sweepLeftRun_ref : ref13.

Lemma sweepLeftBlankDef1_ref z_a z_k z_isMJ z_df z_db :
  (both (both id ds) ds) (B.sweepLeftBlankDef1 z_a z_k z_isMJ z_df z_db) = sweepLeftBlankDef1 (P.val z_a) (P.val z_k) z_isMJ (ds z_df) (ds z_db).
Proof. unfold B.sweepLeftBlankDef1, sweepLeftBlankDef1; solve13n. Qed.
#[local] Hint Rewrite sweepLeftBlankDef1_ref : ref13.

Lemma iter_ref {A B} (d:A->B) f g x p :
   (forall z, d (f z) = g (d z)) ->
   d (Pos.iter f x p) = Pos.iter g (d x) p.
Proof.
   intro H. rewrite !Pos2Nat.inj_iter.
   induction (Pos.to_nat p) as [|n IH]; [reflexivity|].
   change (d (f (Nat.iter n f x)) = g (Nat.iter n g (d x))). rewrite H. f_equal. exact IH.
Qed.

Lemma sweepLeftBlankDefLoop_ref z_p z_a z_k z_isMJ z_df z_db :
  (both (both id ds) ds) (B.sweepLeftBlankDefLoop z_p z_a z_k z_isMJ z_df z_db) = sweepLeftBlankDefLoop (P.pos z_p) (P.val z_a) (P.val z_k) z_isMJ (ds z_df) (ds z_db).
Proof. unfold B.sweepLeftBlankDefLoop,sweepLeftBlankDefLoop. refine (iter_ref (both (both (@id bool) ds) ds) (fun x => let '(m,d,e) := x in B.sweepLeftBlankDef1 z_a z_k m d e) (fun x => let '(m,d,e) := x in sweepLeftBlankDef1 (P.val z_a) (P.val z_k) m d e) (z_isMJ,z_df,z_db) (P.pos z_p) _). intros [[m d] e]. exact (sweepLeftBlankDef1_ref z_a z_k m d e). Qed.
#[local] Hint Rewrite sweepLeftBlankDefLoop_ref : ref13.

Lemma sweepLeftBlank_ref z_l z_prog z_isMJ z_df z_db :
  (both (both (both (both id rs) ds) ds) id) (B.sweepLeftBlank z_l z_prog z_isMJ z_df z_db) = sweepLeftBlank (rs z_l) z_prog z_isMJ (ds z_df) (ds z_db).
Proof. revert z_prog z_isMJ z_df z_db. induction z_l; intros; norm13; cbn [B.sweepLeftBlank sweepLeftBlank]; solve13n. Qed.
#[local] Hint Rewrite sweepLeftBlank_ref : ref13.

Lemma sweepLeftFinish_ref z_prog z_l' z_df' z_db' z_rtail' z_m' :
  (option_map fs) (B.sweepLeftFinish z_prog z_l' z_df' z_db' z_rtail' z_m') = sweepLeftFinish z_prog (rs z_l') (ds z_df') (ds z_db') (rs z_rtail') z_m'.
Proof. unfold B.sweepLeftFinish, sweepLeftFinish; solve13n. Qed.
#[local] Hint Rewrite sweepLeftFinish_ref : ref13.

Lemma sweepLeftSuperBody_ref z_fuel z_isMJ z_l z_rt :
  (option_map fs) (B.sweepLeftSuperBody z_fuel z_isMJ z_l z_rt) = sweepLeftSuperBody z_fuel z_isMJ (rs z_l) (rt z_rt).
Proof. unfold B.sweepLeftSuperBody,sweepLeftSuperBody. destruct z_rt as [[|a l] df db t]; solve13n. Qed.
#[local] Hint Rewrite sweepLeftSuperBody_ref : ref13.

Lemma sweepLeftSuper_ref z_isMJ z_l z_rt :
  (option_map fs) (B.sweepLeftSuper z_isMJ z_l z_rt) = sweepLeftSuper z_isMJ (rs z_l) (rt z_rt).
Proof. unfold B.sweepLeftSuper, sweepLeftSuper; solve13n. Qed.
#[local] Hint Rewrite sweepLeftSuper_ref : ref13.

Lemma if_flush_r_tail t :
  rs (B.r_tail (match B.r_raw t with [] => t | _ :: _ => B.flushAllToTail t end)) =
  r_tail (match rs (B.r_raw t) with [] => rt t | _ :: _ => flushAllToTail (rt t) end).
Proof. destruct (B.r_raw t); [reflexivity|]. apply flush_r_tail. Qed.
#[local] Hint Rewrite if_flush_r_tail : ref13.
Lemma if_flush_d_front t :
  ds (B.d_front (match B.r_raw t with [] => t | _ :: _ => B.flushAllToTail t end)) =
  d_front (match rs (B.r_raw t) with [] => rt t | _ :: _ => flushAllToTail (rt t) end).
Proof. destruct (B.r_raw t); [reflexivity|]. apply flush_d_front. Qed.
#[local] Hint Rewrite if_flush_d_front : ref13.
Lemma if_flush_d_back t :
  ds (B.d_back (match B.r_raw t with [] => t | _ :: _ => B.flushAllToTail t end)) =
  d_back (match rs (B.r_raw t) with [] => rt t | _ :: _ => flushAllToTail (rt t) end).
Proof. destruct (B.r_raw t); [reflexivity|]. apply flush_d_back. Qed.
#[local] Hint Rewrite if_flush_d_back : ref13.

Lemma stepML_raw_ref z_l z_rt :
  (option_map fs) (B.stepML_raw z_l z_rt) = stepML_raw (rs z_l) (rt z_rt).
Proof. unfold B.stepML_raw, stepML_raw; solve13n. Qed.
#[local] Hint Rewrite stepML_raw_ref : ref13.

Lemma stepML_col_ref z_l z_rt :
  (option_map fs) (B.stepML_col z_l z_rt) = stepML_col (rs z_l) (rt z_rt).
Proof. unfold B.stepML_col, stepML_col; solve13n. Qed.
#[local] Hint Rewrite stepML_col_ref : ref13.

Lemma stepML_afterZero1_ref z_l z_rt :
  (option_map fs) (B.stepML_afterZero1 z_l z_rt) = stepML_afterZero1 (rs z_l) (rt z_rt).
Proof. unfold B.stepML_afterZero1, stepML_afterZero1; solve13n. Qed.
#[local] Hint Rewrite stepML_afterZero1_ref : ref13.

Lemma stepML_tailRest_ref z_l z_rt :
  (option_map fs) (B.stepML_tailRest z_l z_rt) = stepML_tailRest (rs z_l) (rt z_rt).
Proof. unfold B.stepML_tailRest, stepML_tailRest; solve13n. Qed.
#[local] Hint Rewrite stepML_tailRest_ref : ref13.

Lemma stepML_tail_ref z_l z_rt :
  (option_map fs) (B.stepML_tail z_l z_rt) = stepML_tail (rs z_l) (rt z_rt).
Proof. unfold B.stepML_tail, stepML_tail; solve13n. Qed.
#[local] Hint Rewrite stepML_tail_ref : ref13.

Lemma stepML_ref z_l z_rt :
  (option_map fs) (B.stepML z_l z_rt) = stepML (rs z_l) (rt z_rt).
Proof. unfold B.stepML, stepML; solve13n. Qed.
#[local] Hint Rewrite stepML_ref : ref13.

Lemma take10IfRaw_ref z_l :
  (both P.val rs) (B.take10IfRaw z_l) = take10IfRaw (rs z_l).
Proof. unfold B.take10IfRaw, take10IfRaw; solve13n. Qed.
#[local] Hint Rewrite take10IfRaw_ref : ref13.

Lemma stepMJ_turn_ref z_l z_rt :
  (option_map fs) (B.stepMJ_turn z_l z_rt) = stepMJ_turn (rs z_l) (rt z_rt).
Proof. unfold B.stepMJ_turn, stepMJ_turn; solve13n. Qed.
#[local] Hint Rewrite stepMJ_turn_ref : ref13.

Lemma stepMJ_afterZero_ref z_l z_rt :
  (option_map fs) (B.stepMJ_afterZero z_l z_rt) = stepMJ_afterZero (rs z_l) (rt z_rt).
Proof. unfold B.stepMJ_afterZero, stepMJ_afterZero; solve13n. Qed.
#[local] Hint Rewrite stepMJ_afterZero_ref : ref13.

Lemma stepMJ_ref z_l z_rt :
  (option_map fs) (B.stepMJ z_l z_rt) = stepMJ (rs z_l) (rt z_rt).
Proof. unfold B.stepMJ, stepMJ; solve13n. Qed.
#[local] Hint Rewrite stepMJ_ref : ref13.

Lemma stepFast_ref z_s :
  (option_map fs) (B.stepFast z_s) = stepFast (fs z_s).
Proof. unfold B.stepFast, stepFast; solve13n. Qed.
#[local] Hint Rewrite stepFast_ref : ref13.

Lemma run_pow_ref z_k z_s :
  (option_map fs) (B.run_pow z_k z_s) = run_pow z_k (fs z_s).
Proof. revert z_s. induction z_k; intros; norm13; cbn [B.run_pow run_pow]; solve13n. Qed.
#[local] Hint Rewrite run_pow_ref : ref13.
End Refine.

Module TM13.
Definition tm : TM := TM_from_str "1RB1RD_1LC0RE_1LD1LC_1RA0LB_0RD0RF_0LC---".

Definition permState (q : Q) : Q :=
  match q with
  | A => C | B => D | C => A | D => B | E => E | F => F
  end.

Lemma perm_src : Perm (flip src_tm) tm permState.
Proof.
  split.
  - intros q s H. destruct q, s; cbv in H |- *; try discriminate; reflexivity.
  - intros q s s' d q' H. destruct q, s; cbv in H |- *; inversion H; subst; reflexivity.
Qed.

Lemma halts_iso : halts src_tm (C;; tape0) -> halts tm c0.
Proof.
  intros H.
  apply flip_halts in H.
  change (flip_conf (C;; tape0)) with (C;; tape0) in H.
  exact (perm_halts _ _ _ _ _ perm_src H).
Qed.

Definition packed_check (k : nat) := is_none (Packed.run_pow k Packed.initFastC).
Lemma agree k : packed_check k = check_start k C.
Proof.
  unfold packed_check, check_start.
  change (is_none (Packed.run_pow k Packed.initFastC) =
          is_none (run_pow k (Refine.fs Packed.initFastC))).
  rewrite <- Refine.run_pow_ref. destruct (Packed.run_pow k Packed.initFastC); reflexivity.
Qed.

Lemma check_spec k : packed_check k = true -> halts tm c0.
Proof. rewrite agree. intro H. exact (halts_iso (check_start_sound k C H)). Qed.

Lemma run_ok : packed_check 19 = true.
Proof. native_check_eq. Qed.

Theorem halt : halts tm c0.
Proof. exact (check_spec 19 run_ok). Qed.
End TM13.

Print Assumptions TM13.halt.
