(** BB(6) holdout 1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_0LD0RE does not halt.

    Half-tapes are read from the head to the right.  A visit starts in B on the first
    cell of a half-tape S and ends in C one cell to the left, the left side untouched
    and S replaced by V(S).  With D = 1100, o = 0110, i = 0010 the visits obey
      V(01 S) = 00 S,  V(000 S) = 011 S,  V(i S) = o V(S),  V(D S) = D V(V(S)),
      V(00110 S) = 01100 V(S),  V(0011100 S) = 0110110 V(S),
      V(1101100 S) = D V(110 V(S)).
    At the top level the left side is 111 and a round sends U to 0 V(U).

    A word over {D,o,i} represents a half-tape: o and i are themselves, and D t
    represents D X when t represents V(X).  If T represents S then
    V(110 S) = D L and V^(a-3)(L) is represented by Phi_a(T), where Phi_a reads T with
    a counter a (D: 2a-2, o: 2a, i: floor((a-1)/2), writing D, D, and i or o by the
    parity of a) and appends the binary digits of the final counter ([access]).
    From the blank tape the machine runs through P^j 0011100 X_e with X_(e+1) = L_e
    and V(X_e) represented by T_e = Phi_4^e(oo).  The reading of T_e must keep the
    counter at least 3, and at least 7 before an i.  This is checked for e < 25 by
    computation and proved for e >= 25 by an invariant on words ([closure]). *)

From Coq Require Import ZArith QArith Qpower Lqa Lia List Bool PeanoNat.
Import ListNotations.
Set Default Goal Selector "!".

Module Words473.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).

Inductive letter := LD | Lo | Li.

Local Open Scope Z_scope.

Definition stepa (a : Z) (c : letter) : Z :=
  match c with LD => 2 * a - 2 | Lo => 2 * a | Li => (a - 1) / 2 end.
Definition rw (a : Z) (c : letter) : bool :=
  match c with Li => negb (Z.even a) | _ => false end.
Definition stepo (a : Z) (c : letter) : letter :=
  match c with Li => if Z.even a then Li else Lo | _ => LD end.
Definition okc (a : Z) (c : letter) : Prop :=
  match c with Li => 7 <= a | _ => 3 <= a end.

Fixpoint legal (a : Z) (T : list letter) : Prop :=
  match T with [] => 3 <= a | c :: t => okc a c /\ legal (stepa a c) t end.
Fixpoint legalb (a : Z) (T : list letter) : bool :=
  match T with
  | [] => 3 <=? a
  | c :: t => (match c with Li => 7 <=? a | _ => 3 <=? a end) && legalb (stepa a c) t
  end.
Fixpoint out (a : Z) (T : list letter) : list letter :=
  match T with [] => [] | c :: t => stepo a c :: out (stepa a c) t end.
Fixpoint fin (a : Z) (T : list letter) : Z :=
  match T with [] => a | c :: t => fin (stepa a c) t end.
Fixpoint cnt (a : Z) (T : list letter) : nat :=
  match T with
  | [] => O
  | c :: t => if rw a c then S (cnt (stepa a c) t) else cnt (stepa a c) t
  end.

Fixpoint bitsP (p : positive) : list letter :=
  match p with xH => [] | xO p => Lo :: bitsP p | xI p => Li :: bitsP p end.
Definition bits (a : Z) : list letter :=
  match a with Zpos p => bitsP p | _ => [] end.

Definition Phi (T : list letter) : list letter := out 4 T ++ bits (fin 4 T).

Lemma legalb_ok T : forall a, legalb a T = true -> legal a T.
Proof.
  induction T as [|c t IH]; intros a H; simpl in *.
  - lia.
  - apply andb_true_iff in H. destruct H as [H1 H2]. split; [|auto].
    destruct c; simpl; lia.
Qed.

Lemma legal_app T1 : forall a T2,
  legal a T1 -> legal (fin a T1) T2 -> legal a (T1 ++ T2).
Proof.
  induction T1 as [|c t IH]; intros a T2 H1 H2; simpl in *.
  - exact H2.
  - destruct H1. split; auto.
Qed.

Lemma out_app T1 : forall a T2, out a (T1 ++ T2) = out a T1 ++ out (fin a T1) T2.
Proof. induction T1 as [|c t IH]; intros; simpl; [reflexivity | now rewrite IH]. Qed.

Lemma fin_app T1 : forall a T2, fin a (T1 ++ T2) = fin (fin a T1) T2.
Proof. induction T1 as [|c t IH]; intros; simpl; [reflexivity | now rewrite IH]. Qed.

Lemma cnt_app T1 : forall a T2, (cnt (fin a T1) T2 <= cnt a (T1 ++ T2))%nat.
Proof.
  induction T1 as [|c t IH]; intros; simpl; [lia|].
  specialize (IH (stepa a c) T2). destruct (rw a c); lia.
Qed.

(** ** The height of a word and the rational lower bound *)

Definition hs (c : letter) : Z := match c with Li => -1 | _ => 1 end.
Fixpoint hsum (T : list letter) : Z :=
  match T with [] => 0 | c :: t => hs c + hsum t end.

Lemma hsum_app T1 T2 : hsum (T1 ++ T2) = hsum T1 + hsum T2.
Proof. induction T1 as [|c t IH]; cbn [hsum app]; lia. Qed.

Lemma hsum_out T : forall a, hsum (out a T) = hsum T + 2 * Z.of_nat (cnt a T).
Proof.
  induction T as [|c t IH]; intros a; cbn [hsum out cnt]; [reflexivity|].
  rewrite IH. unfold rw, stepo. destruct c; [cbn [hs]; lia | cbn [hs]; lia |].
  destruct (Z.even a); cbn [negb hs]; lia.
Qed.

Local Open Scope Q_scope.

Definition xs (x : Q) (c : letter) : Q :=
  match c with LD => 2 * x | Lo => 2 * x - 2 | Li => (1 # 2) * x - 2 end.
Fixpoint xrun (x : Q) (T : list letter) : Q :=
  match T with [] => x | c :: t => xrun (xs x c) t end.

Lemma xrun_app T1 : forall x T2, xrun x (T1 ++ T2) = xrun (xrun x T1) T2.
Proof. induction T1 as [|c t IH]; intros; simpl; [reflexivity | now rewrite IH]. Qed.

(** [xrun y T == s * y - k] with [(s, k) = aff T]. *)
Fixpoint aff (T : list letter) : Q * Q :=
  match T with
  | [] => (1, 0)
  | c :: t =>
    let '(s, k) := aff t in
    match c with
    | LD => (Qred (2 * s), k)
    | Lo => (Qred (2 * s), Qred (2 * s + k))
    | Li => (Qred ((1 # 2) * s), Qred (2 * s + k))
    end
  end.

Lemma aff_ok T : forall y, xrun y T == fst (aff T) * y - snd (aff T).
Proof.
  induction T as [|c t IH]; intros y; cbn [xrun aff].
  - cbn [fst snd]. ring.
  - rewrite IH. destruct (aff t) as [s k].
    destruct c; cbn [fst snd xs]; rewrite ?Qred_correct; ring.
Qed.

Lemma aff_pos T : 0 < fst (aff T).
Proof.
  induction T as [|c t IH]; cbn [aff]; [reflexivity|].
  destruct (aff t) as [s k]. cbn [fst] in IH.
  destruct c; cbn [fst]; rewrite Qred_correct; lra.
Qed.

Lemma xrun_eq T x y : x == y -> xrun x T == xrun y T.
Proof. intro H. rewrite !aff_ok, H. reflexivity. Qed.

Lemma xrun_le T x y : x <= y -> xrun x T <= xrun y T.
Proof.
  intro H. rewrite !aff_ok. pose proof (aff_pos T) as P.
  assert (fst (aff T) * x <= fst (aff T) * y) by (apply Qmult_le_l; assumption).
  lra.
Qed.

Lemma xs_pos x c : 0 < xs x c -> 0 < x.
Proof. destruct c; simpl; lra. Qed.

Lemma xrun_pos T : forall x, 0 < xrun x T -> 0 < x.
Proof.
  induction T as [|c t IH]; intros x H; simpl in *; [exact H|].
  apply (xs_pos x c). auto.
Qed.

Definition pw (e : Z) : Q := 2 ^ e.

Lemma pw_up e : pw (e + 1) == 2 * pw e.
Proof. unfold pw. rewrite Qpower_plus by discriminate. change (2 ^ 1) with 2. ring. Qed.

Lemma pw_down e : pw (e + -1) == (1 # 2) * pw e.
Proof. unfold pw. rewrite Qpower_plus by discriminate. change (2 ^ (-1)) with (1 # 2). ring. Qed.

Lemma pw_Z k : (0 <= k)%Z -> pw k == inject_Z (2 ^ k).
Proof. intro H. unfold pw. rewrite Zpower_Qpower by assumption. reflexivity. Qed.

Fixpoint p4 (n : nat) : Q := match n with O => 1 | S n => 4 * p4 n end.

Lemma p4_pos n : 0 < p4 n.
Proof. induction n; simpl; lra. Qed.

Lemma p4_mono n m : (n <= m)%nat -> p4 n <= p4 m.
Proof.
  induction 1 as [|m H IH]; [lra|]. simpl. pose proof (p4_pos m). lra.
Qed.


(** ** Injection of integer halvings *)

Lemma inj_lin (a q c : Z) : a = (2 * q + c)%Z -> inject_Z a == 2 * inject_Z q + inject_Z c.
Proof. intros ->. rewrite inject_Z_plus, inject_Z_mult. reflexivity. Qed.

Lemma even_true a : Z.even a = true -> exists k, a = (2 * k)%Z.
Proof. intro H. apply Z.even_spec in H. exact H. Qed.

Lemma even_false a : Z.even a = false -> exists k, a = (2 * k + 1)%Z.
Proof. intro H. apply Z.odd_spec. rewrite <- Z.negb_even, H. reflexivity. Qed.

Lemma inj_D a : inject_Z (2 * a - 2) == 2 * inject_Z a - 2.
Proof. unfold Z.sub. rewrite inject_Z_plus, inject_Z_mult. reflexivity. Qed.

Lemma inj_o a : inject_Z (2 * a) == 2 * inject_Z a.
Proof. rewrite inject_Z_mult. reflexivity. Qed.

(** ** The invariant of one reading

    [m] is the scale 2^e, [B * m] the leading part of the counter, [y] the lower bound
    run on the output, and [f] is 4^(number of i rewritten to o). *)

Definition J (B : Q) (a : Z) (x m y f : Q) : Prop :=
  5 * x + 2 <= inject_Z a /\
  x + 2 <= inject_Z a - B * m /\
  inject_Z a < (B + 1) * m /\
  f * (x + inject_Z a - B * m - 2) <= 2 * y /\
  1 <= f.

Lemma J_eq B a x m y f m' f' : m == m' -> f == f' -> J B a x m y f -> J B a x m' y f'.
Proof. intros Hm Hf H. unfold J in *. rewrite <- Hm, <- Hf. exact H. Qed.

Lemma J_step B a x m y f c m' :
  m' == (match c with Li => (1 # 2) * m | _ => 2 * m end) ->
  J B a x m y f -> 0 < xs x c ->
  okc a c /\ J B (stepa a c) (xs x c) m' (xs y (stepo a c)) (if rw a c then 4 * f else f).
Proof.
  intros Hm [H1 [H2 [H3 [H4 H5]]]] Hp. unfold J.
  destruct c; cbn [xs stepa stepo rw okc] in *.
  - split.
    + assert (H : inject_Z 2 < inject_Z a) by (change (inject_Z 2) with 2; lra).
      rewrite <- Zlt_Qlt in H. lia.
    + rewrite inj_D, Hm. set (A := inject_Z a) in *.
      set (z := x + A - B * m - 2) in *.
      assert (E : 2 * x + (2 * A - 2) - B * (2 * m) - 2 == 2 * z) by (unfold z; ring).
      rewrite E. repeat split; try lra.
  - split.
    + assert (H : inject_Z 2 < inject_Z a) by (change (inject_Z 2) with 2; lra).
      rewrite <- Zlt_Qlt in H. lia.
    + rewrite inj_o, Hm. set (A := inject_Z a) in *.
      set (z := x + A - B * m - 2) in *.
      assert (E : 2 * x - 2 + 2 * A - B * (2 * m) - 2 == 2 * z) by (unfold z; ring).
      rewrite E. repeat split; try lra.
  - split.
    + assert (H : inject_Z 22 < inject_Z a) by (change (inject_Z 22) with 22; lra).
      rewrite <- Zlt_Qlt in H. lia.
    + destruct (Z.even a) eqn:Ev; cbn [negb xs].
      * destruct (even_true a Ev) as [k Hk].
        assert (HA : inject_Z a == 2 * inject_Z ((a - 1) / 2) + inject_Z 2)
          by (apply inj_lin; lia).
        change (inject_Z 2) with 2 in HA.
        rewrite HA in H1, H2, H3, H4. rewrite Hm.
        set (A' := inject_Z ((a - 1) / 2)) in *.
        set (z := x + (2 * A' + 2) - B * m - 2) in *.
        assert (E : (1 # 2) * x - 2 + A' - B * ((1 # 2) * m) - 2 == (1 # 2) * z - 4)
          by (unfold z; ring).
        rewrite E. repeat split; try lra.
      * destruct (even_false a Ev) as [k Hk].
        assert (HA : inject_Z a == 2 * inject_Z ((a - 1) / 2) + inject_Z 1)
          by (apply inj_lin; lia).
        change (inject_Z 1) with 1 in HA.
        rewrite HA in H1, H2, H3, H4. rewrite Hm.
        set (A' := inject_Z ((a - 1) / 2)) in *.
        set (z := x + (2 * A' + 1) - B * m - 2) in *.
        assert (E : (1 # 2) * x - 2 + A' - B * ((1 # 2) * m) - 2 == (1 # 2) * z - (7 # 2))
          by (unfold z; ring).
        rewrite E. repeat split; try lra.
Qed.

Lemma J_run B U : forall a x e y f,
  J B a x (pw e) y f -> 0 < xrun x U ->
  legal a U /\
  J B (fin a U) (xrun x U) (pw (e + hsum U)) (xrun y (out a U)) (f * p4 (cnt a U)).
Proof.
  induction U as [|c t IH]; intros a x e y f HJ Hp; cbn [xrun legal fin out cnt hsum] in *.
  - split.
    + destruct HJ as [H1 _].
      assert (H : inject_Z 2 < inject_Z a) by (change (inject_Z 2) with 2; lra).
      rewrite <- Zlt_Qlt in H. lia.
    + rewrite Z.add_0_r. apply (J_eq B a x (pw e) y f); [reflexivity | cbn [p4]; ring | exact HJ].
  - pose proof (xrun_pos t _ Hp) as Hp1.
    destruct (J_step B a x (pw e) y f c (pw (e + hs c))) as [Hok HJ']; [ | exact HJ | exact Hp1 | ].
    { destruct c; cbn [hs]; [apply pw_up | apply pw_up | apply pw_down]. }
    destruct (IH _ _ _ _ _ HJ' Hp) as [Hleg HJ''].
    split; [split; assumption|].
    rewrite Z.add_assoc. eapply J_eq; [reflexivity | | exact HJ''].
    destruct (rw a c); cbn [p4]; ring.
Qed.


(** ** Rewritings forced by the residue of the counter

    [knows s v a]: a = -[s] modulo 2^v.  [lbK] counts the i read at an odd counter
    that this knowledge forces. *)

Fixpoint lbK (s : bool) (v : nat) (T : list letter) : nat :=
  match T with
  | [] => O
  | LD :: t => lbK false 1 t
  | Lo :: t => if s then lbK false 1 t else lbK false (S v) t
  | Li :: t =>
    match v with
    | O => lbK false O t
    | S v' => if s then S (lbK true v' t) else lbK true v' t
    end
  end.

Definition knows (s : bool) (v : nat) (a : Z) : Prop :=
  exists t, a = (2 ^ Z.of_nat v * t - (if s then 1 else 0))%Z.

Lemma knows_0 s a : knows s 0 a.
Proof. exists (a + (if s then 1 else 0))%Z. change (2 ^ Z.of_nat 0)%Z with 1%Z. lia. Qed.

Lemma lbK_ok T : forall s v a, knows s v a -> (lbK s v T <= cnt a T)%nat.
Proof.
  induction T as [|c t IH]; intros s v a Hk; cbn [lbK cnt]; [lia|].
  destruct c; cbn [rw stepa].
  - apply IH. exists (a - 1)%Z. change (2 ^ Z.of_nat 1)%Z with 2%Z. lia.
  - destruct s.
    + apply IH. exists a. change (2 ^ Z.of_nat 1)%Z with 2%Z. lia.
    + apply IH. destruct Hk as [u Hu]. exists u.
      rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. lia.
  - destruct v as [|v'].
    + specialize (IH false O ((a - 1) / 2)%Z (knows_0 _ _)).
      destruct (negb (Z.even a)); lia.
    + destruct Hk as [u Hu].
      rewrite Nat2Z.inj_succ, Z.pow_succ_r in Hu by lia.
      set (w := (2 ^ Z.of_nat v' * u)%Z) in *.
      assert (Hw : (2 * 2 ^ Z.of_nat v' * u = 2 * w)%Z) by (unfold w; ring).
      rewrite Hw in Hu. clear Hw.
      assert (Hn : knows true v' ((a - 1) / 2)%Z).
      { exists u. fold w. destruct s; lia. }
      specialize (IH true v' _ Hn).
      destruct s.
      * assert (Ev : Z.even a = false).
        { destruct (Z.even a) eqn:E; [|reflexivity].
          destruct (even_true a E) as [q Hq]. lia. }
        rewrite Ev. cbn [negb]. lia.
      * destruct (negb (Z.even a)); lia.
Qed.

(** ** Binary digits *)

Fixpoint lowbits (k : nat) (r : Z) : list letter :=
  match k with
  | O => []
  | S k => (if Z.even r then Lo else Li) :: lowbits k (r / 2)
  end.

Lemma bits_step n : (2 <= n)%Z -> bits n = (if Z.even n then Lo else Li) :: bits (n / 2).
Proof.
  intro H. destruct n as [|p|p]; try lia.
  destruct p as [p|p|]; try lia.
  - replace (Z.pos p~1 / 2)%Z with (Z.pos p) by (rewrite Pos2Z.inj_xI; lia). reflexivity.
  - replace (Z.pos p~0 / 2)%Z with (Z.pos p) by (rewrite Pos2Z.inj_xO; lia). reflexivity.
Qed.

Lemma bits_split k : forall r b,
  (0 <= r < 2 ^ Z.of_nat k)%Z -> (1 <= b)%Z ->
  bits (b * 2 ^ Z.of_nat k + r) = lowbits k r ++ bits b.
Proof.
  induction k as [|k IH]; intros r b Hr Hb.
  - change (2 ^ Z.of_nat 0)%Z with 1%Z in *. replace (b * 1 + r)%Z with b by lia. reflexivity.
  - rewrite Nat2Z.inj_succ, Z.pow_succ_r in * by lia.
    assert (HP : (0 < 2 ^ Z.of_nat k)%Z) by (apply Z.pow_pos_nonneg; lia).
    set (P := (2 ^ Z.of_nat k)%Z) in *.
    set (w := (b * P)%Z).
    assert (Hw : (1 <= w)%Z) by (unfold w; nia).
    replace (b * (2 * P) + r)%Z with (r + 2 * w)%Z by (unfold w; ring).
    rewrite bits_step by lia.
    rewrite Z.even_add_mul_2. cbn [lowbits app]. f_equal.
    replace ((r + 2 * w) / 2)%Z with (w + r / 2)%Z by lia.
    unfold w. apply IH; lia.
Qed.

Lemma low_h k : forall r, (- Z.of_nat k <= hsum (lowbits k r))%Z.
Proof.
  induction k as [|k IH]; intros r; cbn [lowbits hsum]; [lia|].
  specialize (IH (r / 2)%Z). rewrite Nat2Z.inj_succ.
  destruct (Z.even r); cbn [hs]; lia.
Qed.

Definition M : Q := 17592186044416.   (* 2^44 *)

Lemma low_y k : forall u y,
  (0 <= u < 2 ^ Z.of_nat k)%Z -> (M + 4) * inject_Z u + M <= y -> M <= xrun y (lowbits k u).
Proof.
  unfold M.
  induction k as [|k IH]; intros u y Hu Hy; cbn [lowbits xrun].
  - change (2 ^ Z.of_nat 0)%Z with 1%Z in Hu. replace u with 0%Z in Hy by lia.
    change (inject_Z 0) with 0 in Hy. lra.
  - rewrite Nat2Z.inj_succ, Z.pow_succ_r in Hu by lia.
    assert (H0 : inject_Z 0 <= inject_Z (u / 2)) by (rewrite <- Zle_Qle; lia).
    change (inject_Z 0) with 0 in H0.
    apply IH; [lia|].
    destruct (Z.even u) eqn:Ev.
    + destruct (even_true u Ev) as [q Hq].
      assert (HA : inject_Z u == 2 * inject_Z (u / 2) + inject_Z 0) by (apply inj_lin; lia).
      change (inject_Z 0) with 0 in HA. rewrite HA in Hy. cbn [xs]. lra.
    + destruct (even_false u Ev) as [q Hq].
      assert (HA : inject_Z u == 2 * inject_Z (u / 2) + inject_Z 1) by (apply inj_lin; lia).
      change (inject_Z 1) with 1 in HA. rewrite HA in Hy. cbn [xs]. lra.
Qed.


(** ** Closure of the invariant under [Phi] *)

Section Closure.

Variables (Qw tau : list letter) (aQ bb xQz : Z) (x0 : Q).

Hypothesis HQout : out 4 Qw = Qw.
Hypothesis HQfin : fin 4 Qw = aQ.
Hypothesis HQleg : legal 4 Qw.
Hypothesis HQh : hsum Qw = 464%Z.
Hypothesis HQx : xrun x0 Qw == inject_Z xQz.
Hypothesis HaQ : aQ = (bb * 2 ^ 80 + xQz + 2)%Z.
Hypothesis HxQ : (0 < xQz /\ xQz + 2 < 2 ^ 80)%Z.
Hypothesis Hbb : (4 <= bb)%Z.
Hypothesis Htau : tau = bits bb.
Hypothesis Htauh : hsum tau = (-40)%Z.
Hypothesis Htaux : forall y, M <= y -> 4 <= xrun y tau.
Hypothesis Htauc : (28 <= lbK false 0 tau)%nat.

Definition Inv (T : list letter) : Prop :=
  exists U0, T = Qw ++ U0 ++ tau /\ 4 <= xrun x0 T /\ (384 <= hsum T)%Z.

Theorem closure T : Inv T -> legal 4 T /\ Inv (Phi T).
Proof.
  intros [U0 [HT [Hx Hh]]].
  assert (Hc : (28 <= cnt aQ (U0 ++ tau))%nat).
  { pose proof (cnt_app U0 aQ tau). pose proof (lbK_ok tau false O (fin aQ U0) (knows_0 _ _)). lia. }
  set (U := U0 ++ tau) in *. subst T.
  rewrite xrun_app in Hx. rewrite (xrun_eq U _ _ HQx) in Hx.
  rewrite hsum_app, HQh in Hh.
  set (B := inject_Z bb).
  set (xq := inject_Z xQz) in *.
  assert (HJ0 : J B aQ xq (pw 80) xq 1).
  { unfold J. rewrite (pw_Z 80) by lia. rewrite HaQ.
    rewrite !inject_Z_plus, inject_Z_mult. fold B xq. change (inject_Z 2) with 2.
    set (P := inject_Z (2 ^ 80)).
    assert (Hx1 : 0 < xq) by (unfold xq; change 0 with (inject_Z 0); rewrite <- Zlt_Qlt; lia).
    assert (Hx2 : xq + 2 < P).
    { unfold xq, P. change 2 with (inject_Z 2). rewrite <- inject_Z_plus, <- Zlt_Qlt. lia. }
    assert (HB : 4 <= B) by (unfold B; change 4 with (inject_Z 4); rewrite <- Zle_Qle; lia).
    assert (HBP : 4 * P <= B * P) by (apply Qmult_le_r; lra).
    repeat split; lra. }
  destruct (J_run B U aQ xq 80 xq 1 HJ0) as [HlegU HJ1]; [lra|].
  set (A := fin aQ U) in *. set (xe := xrun xq U) in *.
  set (ye := xrun xq (out aQ U)) in *. set (c := cnt aQ U) in *.
  set (k := (80 + hsum U)%Z) in *.
  assert (Hk : (0 <= k)%Z) by lia.
  destruct HJ1 as [J1 [J2 [J3 [J4 J5]]]].
  rewrite (pw_Z k Hk) in J2, J3, J4.
  set (P := (2 ^ k)%Z) in *.
  assert (HA1 : (bb * P + 6 <= A)%Z).
  { rewrite Zle_Qle, inject_Z_plus, inject_Z_mult. fold B. change (inject_Z 6) with 6. lra. }
  assert (HA2 : (A < (bb + 1) * P)%Z).
  { rewrite Zlt_Qlt, inject_Z_mult, inject_Z_plus. fold B. change (inject_Z 1) with 1. lra. }
  set (r := (A - bb * P)%Z).
  assert (Hr : inject_Z r == inject_Z A - B * inject_Z P).
  { unfold r, Z.sub. rewrite inject_Z_plus, inject_Z_opp, inject_Z_mult. fold B. ring. }
  set (kn := Z.to_nat k).
  assert (Hkn : Z.of_nat kn = k) by (unfold kn; lia).
  assert (Hbits : bits A = lowbits kn r ++ tau).
  { rewrite Htau. replace A with (bb * 2 ^ Z.of_nat kn + r)%Z by (rewrite Hkn; unfold r, P; lia).
    apply bits_split; [rewrite Hkn; fold P; unfold r; lia | lia]. }
  split.
  - apply legal_app; [exact HQleg | rewrite HQfin; exact HlegU].
  - unfold Phi. rewrite out_app, fin_app, HQout, HQfin. fold A. rewrite Hbits.
    exists (out aQ U ++ lowbits kn r). split; [|split].
    + rewrite <- !app_assoc. reflexivity.
    + rewrite <- !app_assoc, !xrun_app. apply Htaux.
      apply low_y; [rewrite Hkn; fold P; unfold r; lia|].
      rewrite (xrun_eq (out aQ U) _ _ HQx). fold xq ye.
      assert (H3 : 1 * p4 c * (xe + inject_Z A - B * inject_Z P - 2)
                   == p4 c * (xe + inject_Z r - 2)) by (rewrite Hr; ring).
      rewrite H3 in J4. clear H3.
      set (rq := inject_Z r) in *.
      assert (Hr6 : 6 <= rq).
      { unfold rq. change 6 with (inject_Z 6). rewrite <- Zle_Qle. unfold r. lia. }
      assert (Hp : p4 28 <= p4 c) by (apply p4_mono; exact Hc).
      pose proof (p4_pos c) as Hpc.
      assert (H1 : p4 28 * (rq + 2) <= p4 c * (rq + 2)) by (apply Qmult_le_r; lra).
      assert (H2 : p4 c * (rq + 2) <= p4 c * (xe + rq - 2)) by (apply Qmult_le_l; lra).
      assert (H4 : p4 28 == 72057594037927936) by reflexivity.
      rewrite H4 in H1. unfold M. lra.
    + rewrite <- !app_assoc, !hsum_app, HQh, hsum_out, Htauh. fold c.
      pose proof (low_h kn r). lia.
Qed.

End Closure.


(** ** The words T_e = Phi^e(oo) and the constants of the invariant *)

Fixpoint Tn (n : nat) : list letter :=
  match n with O => [Lo; Lo] | S n => Phi (Tn n) end.

Lemma Tn_S n : Tn (S n) = Phi (Tn n).
Proof. reflexivity. Qed.

Definition Qw : list letter := Eval vm_compute in firstn 1296 (Tn 24).
Definition aQ : Z := Eval vm_compute in fin 4 Qw.
Definition bb : Z := Eval vm_compute in Z.shiftr (aQ - 2) 80.
Definition xQz : Z := Eval vm_compute in (aQ - 2 - bb * 2 ^ 80)%Z.
Definition tau : list letter := Eval vm_compute in bits bb.
Definition x0 : Q := 2 - inject_Z bb / inject_Z (2 ^ 384).
Definition U25 : list letter := Eval vm_compute in firstn 1246 (skipn 1296 (Tn 25)).

Lemma Q_out : out 4 Qw = Qw.
Proof. vm_compute. reflexivity. Qed.
Lemma Q_fin : fin 4 Qw = aQ.
Proof. vm_compute. reflexivity. Qed.
Lemma Q_leg : legal 4 Qw.
Proof. apply legalb_ok. vm_compute. reflexivity. Qed.
Lemma Q_h : hsum Qw = 464%Z.
Proof. vm_compute. reflexivity. Qed.
Lemma Q_x : xrun x0 Qw == inject_Z xQz.
Proof. vm_compute. reflexivity. Qed.
Lemma a_Q : aQ = (bb * 2 ^ 80 + xQz + 2)%Z.
Proof. vm_compute. reflexivity. Qed.
Lemma x_Q : (0 < xQz /\ xQz + 2 < 2 ^ 80)%Z.
Proof. split; vm_compute; reflexivity. Qed.
Lemma b_4 : (4 <= bb)%Z.
Proof. apply Z.leb_le. vm_compute. reflexivity. Qed.
Lemma tau_bits : tau = bits bb.
Proof. vm_compute. reflexivity. Qed.
Lemma tau_h : hsum tau = (-40)%Z.
Proof. vm_compute. reflexivity. Qed.
Lemma tau_x : forall y, M <= y -> 4 <= xrun y tau.
Proof.
  intros y Hy. rewrite aff_ok.
  assert (Hs : fst (aff tau) == 1 # 1099511627776) by (vm_compute; reflexivity).
  assert (Hk : snd (aff tau) == 71193441353517 # 17592186044416) by (vm_compute; reflexivity).
  rewrite Hs, Hk. unfold M in Hy. lra.
Qed.
Lemma tau_c : (28 <= lbK false 0 tau)%nat.
Proof. apply Nat.leb_le. vm_compute. reflexivity. Qed.

Definition Good := Inv Qw tau x0.

Lemma Good_closed T : Good T -> legal 4 T /\ Good (Phi T).
Proof.
  exact (closure Qw tau aQ bb xQz x0 Q_out Q_fin Q_leg Q_h Q_x a_Q x_Q b_4
           tau_bits tau_h tau_x tau_c T).
Qed.

Lemma Good_25 : Good (Tn 25).
Proof.
  exists U25. split; [vm_compute; reflexivity | split].
  - apply Qle_bool_iff. vm_compute. reflexivity.
  - apply Z.leb_le. vm_compute. reflexivity.
Qed.

Lemma legal_small n : (n < 25)%nat -> legal 4 (Tn n).
Proof.
  assert (H : forallb (fun n => legalb 4 (Tn n)) (seq 0 25) = true) by (vm_compute; reflexivity).
  rewrite forallb_forall in H. intro Hn. apply legalb_ok, H, in_seq. lia.
Qed.

Lemma Good_from m : Good (Tn (25 + m)).
Proof.
  induction m as [|m IH].
  - rewrite Nat.add_0_r. exact Good_25.
  - rewrite Nat.add_succ_r, Tn_S. apply Good_closed. exact IH.
Qed.

Theorem legal_all n : legal 4 (Tn n).
Proof.
  destruct (Nat.lt_ge_cases n 25) as [H|H]; [apply legal_small; exact H|].
  replace n with (25 + (n - 25))%nat by lia. apply Good_closed, Good_from.
Qed.

End Words473.

(** * The machine *)

From BusyCoq Require Import Individual62.
From Coq Require Import String.
Import Words473.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).

Definition tm := Eval compute in (TM_from_str "1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_0LD0RE"%string).

Notation "c -->* c'" := (c -[ tm ]->* c') (at level 40).
Notation "c -->+ c'" := (c -[ tm ]->+ c') (at level 40).

(** ** Visits *)

Definition visit (s s' : side) : Prop := forall l, l {{B}}> s -->+ l <{{C}} s'.

Ltac sub H := eapply evstep_trans; [apply progress_evstep; apply H |].

Lemma v01 s : visit (0 >> 1 >> s) (0 >> 0 >> s).
Proof. intro l. execute. Qed.

Lemma v000 s : visit (0 >> 0 >> 0 >> s) (0 >> 1 >> 1 >> s).
Proof. intro l. execute. Qed.

Lemma v0010 s s' : visit s s' -> visit (0 >> 0 >> 1 >> 0 >> s) (0 >> 1 >> 1 >> 0 >> s').
Proof. intros H l. start_progress. sub H. execute. Qed.

Lemma v1100 s s1 s2 : visit s s1 -> visit s1 s2 ->
  visit (1 >> 1 >> 0 >> 0 >> s) (1 >> 1 >> 0 >> 0 >> s2).
Proof. intros H1 H2 l. start_progress. sub H1. execute. sub H2. execute. Qed.

Lemma v00110 s s' : visit s s' ->
  visit (0 >> 0 >> 1 >> 1 >> 0 >> s) (0 >> 1 >> 1 >> 0 >> 0 >> s').
Proof. intros H l. start_progress. sub H. execute. Qed.

Lemma v0011100 s s' : visit s s' ->
  visit (0 >> 0 >> 1 >> 1 >> 1 >> 0 >> 0 >> s) (0 >> 1 >> 1 >> 0 >> 1 >> 1 >> 0 >> s').
Proof. intros H l. start_progress. sub H. execute. Qed.

Lemma v1101100 s s1 s2 : visit s s1 -> visit (1 >> 1 >> 0 >> s1) s2 ->
  visit (1 >> 1 >> 0 >> 1 >> 1 >> 0 >> 0 >> s) (1 >> 1 >> 0 >> 0 >> s2).
Proof.
  intros H1 H2 l. start_progress. sub H1.
  mid (l << 0 << 1 << 1 << 1 {{B}}> 1 >> 1 >> 0 >> s1); [execute|].
  sub H2. execute.
Qed.

(** ** The top level: the left side is 111 and a round puts 0 in front of the visit *)

Definition top (u : side) : Q * tape := const 0 <* [1; 1; 1] {{B}}> u.

Lemma round u y : visit u y -> top u -->+ top (0 >> y).
Proof. intro H. unfold top. eapply progress_evstep_trans; [apply H|]. execute. Qed.

(** ** Words representing half-tapes *)

Definition oS (s : side) : side := 0 >> 1 >> 1 >> 0 >> s.
Definition iS (s : side) : side := 0 >> 0 >> 1 >> 0 >> s.
Definition dS (s : side) : side := 1 >> 1 >> 0 >> 0 >> s.

Inductive rep : list letter -> side -> Prop :=
  | rep_nil : rep [] (const 0)
  | rep_o t x : rep t x -> rep (Lo :: t) (oS x)
  | rep_i t x : rep t x -> rep (Li :: t) (iS x)
  | rep_D t x y : visit x y -> rep t y -> rep (LD :: t) (dS x).

Inductive visits : nat -> side -> side -> Prop :=
  | visits_0 s : visits O s s
  | visits_S n s s1 s2 : visit s s1 -> visits n s1 s2 -> visits (S n) s s2.

Lemma visits_app n : forall m s s1 s2,
  visits n s s1 -> visits m s1 s2 -> visits (n + m) s s2.
Proof.
  induction n as [|n IH]; intros m s s1 s2 H1 H2; inversion H1; subst.
  - exact H2.
  - cbn [Nat.add]. eapply visits_S; [eassumption|]. eapply IH; eassumption.
Qed.

Lemma visits_split n : forall m s s2,
  visits (n + m) s s2 -> exists s1, visits n s s1 /\ visits m s1 s2.
Proof.
  induction n as [|n IH]; intros m s s2 H.
  - exists s. split; [constructor | exact H].
  - cbn [Nat.add] in H. inversion H; subst.
    destruct (IH _ _ _ H2) as [s3 [Ha Hb]].
    exists s3. split; [econstructor; eassumption | exact Hb].
Qed.

Lemma visits_1 s s' : visits 1 s s' -> visit s s'.
Proof. intro H. inversion H; subst. inversion H2; subst. assumption. Qed.

Lemma visits_D n : forall s s', visits (2 * n) s s' -> visits n (dS s) (dS s').
Proof.
  induction n as [|n IH]; intros s s' H.
  - inversion H; subst. constructor.
  - replace (2 * S n)%nat with (S (S (2 * n))) in H by lia.
    inversion H; subst. inversion H2; subst.
    econstructor; [exact (v1100 _ _ _ H1 H3) | apply IH; assumption].
Qed.

Lemma visits_o n : forall z z', visits n z z' -> visits (2 * n) (oS z) (oS z').
Proof.
  induction n as [|n IH]; intros z z' H; inversion H; subst.
  - constructor.
  - replace (2 * S n)%nat with (S (S (2 * n))) by lia.
    econstructor; [apply v01|].
    econstructor; [apply v0010; eassumption|]. apply IH. assumption.
Qed.

Lemma visits_o1 n z z' : visits n z z' -> visits (2 * n + 1) (oS z) (iS z').
Proof.
  intro H. eapply visits_app; [apply visits_o; exact H|].
  econstructor; [apply v01 | constructor].
Qed.

Lemma visit_eq s1 s1' s2 : s1 = s1' -> visit s1' s2 -> visit s1 s2.
Proof. intros ->. auto. Qed.

Lemma eps_o : visit (const 0) (oS (const 0)).
Proof.
  apply (visit_eq _ (0 >> 0 >> 0 >> 0 >> const 0)).
  - rewrite <- !const_unfold. reflexivity.
  - apply v000.
Qed.

Lemma rep_nil_inv s : rep [] s -> s = const 0.
Proof. intro H. inversion H; subst. reflexivity. Qed.

Lemma rep_o_inv t s : rep (Lo :: t) s -> exists x, s = oS x /\ rep t x.
Proof. intro H. inversion H; subst. eauto. Qed.

Lemma rep_i_inv t s : rep (Li :: t) s -> exists x, s = iS x /\ rep t x.
Proof. intro H. inversion H; subst. eauto. Qed.

Lemma rep_D_inv t s : rep (LD :: t) s -> exists x y, s = dS x /\ visit x y /\ rep t y.
Proof. intro H. inversion H; subst. eauto. Qed.

(** The binary counter: V^k of the blank half-tape is the digit word of k+1. *)
Lemma counter_succ p : forall s,
  rep (bitsP p) s -> exists s', visit s s' /\ rep (bitsP (Pos.succ p)) s'.
Proof.
  induction p as [p IH|p IH|]; intros s H; cbn [bitsP Pos.succ] in *.
  - apply rep_i_inv in H. destruct H as [x [-> Hx]].
    destruct (IH _ Hx) as [s' [Hv Hr]].
    exists (oS s'). split; [apply v0010; exact Hv | constructor; exact Hr].
  - apply rep_o_inv in H. destruct H as [x [-> Hx]].
    exists (iS x). split; [apply v01 | constructor; assumption].
  - apply rep_nil_inv in H. subst s.
    exists (oS (const 0)). split; [apply eps_o | repeat constructor].
Qed.

Lemma counter n : forall a s, (1 <= a)%Z ->
  rep (bits a) s -> exists s', visits n s s' /\ rep (bits (a + Z.of_nat n)) s'.
Proof.
  induction n as [|n IH]; intros a s Ha H.
  - exists s. split; [constructor|]. rewrite Z.add_0_r. exact H.
  - destruct a as [|p|p]; try lia. cbn [bits] in H.
    destruct (counter_succ p s H) as [s1 [Hv Hr]].
    destruct (IH (Z.pos (Pos.succ p)) s1) as [s2 [Hn Hr2]]; [lia | exact Hr |].
    exists s2. split; [econstructor; eassumption|].
    replace (Z.pos p + Z.of_nat (S n))%Z with (Z.pos (Pos.succ p) + Z.of_nat n)%Z by lia.
    exact Hr2.
Qed.

(** ** The access lemma *)

Lemma access T : forall a s, legal a T -> rep T s ->
  exists h l,
    visit (0 >> 0 >> 1 >> s) (oS h) /\ visit h l /\ visit (1 >> 1 >> 0 >> s) (dS l) /\
    exists s', visits (Z.to_nat (a - 3)) l s' /\ rep (out a T ++ bits (fin a T)) s'.
Proof.
  induction T as [|c t IH]; intros a s Hl Hr; cbn [legal out fin] in *.
  - apply rep_nil_inv in Hr. subst s.
    exists (oS (const 0)), (iS (const 0)). repeat split.
    + apply (visit_eq _ (0 >> 0 >> 1 >> 0 >> const 0)).
      * rewrite (const_unfold _ 0) at 1. reflexivity.
      * apply v0010, eps_o.
    + apply v01.
    + apply (visit_eq _ (1 >> 1 >> 0 >> 0 >> const 0)).
      * rewrite (const_unfold _ 0) at 1. reflexivity.
      * exact (v1100 _ _ _ eps_o (v01 _)).
    + destruct (counter (Z.to_nat (a - 3)) 3%Z (iS (const 0))) as [s' [Hn Hs]];
        [lia | repeat constructor |].
      exists s'. split; [exact Hn|].
      replace (3 + Z.of_nat (Z.to_nat (a - 3)))%Z with a in Hs by lia. exact Hs.
  - destruct Hl as [Hok Hl]. destruct c; cbn [okc stepa stepo] in *.
    + (* D *)
      apply rep_D_inv in Hr. destruct Hr as [x [y [-> [Hxy Hy]]]].
      destruct (IH _ _ Hl Hy) as [h [l [_ [_ [V3 [s' [Vn Rn]]]]]]].
      replace (Z.to_nat (2 * a - 2 - 3)) with (2 * Z.to_nat (a - 3) + 1)%nat in Vn by lia.
      apply visits_split in Vn. destruct Vn as [s2 [Va Vb]]. apply visits_1 in Vb.
      exists (1 >> 1 >> 0 >> y), (dS l). repeat split.
      * exact (v0011100 _ _ Hxy).
      * exact V3.
      * exact (v1101100 _ _ _ Hxy V3).
      * exists (dS s2). split; [apply visits_D; exact Va|].
        cbn [app]. econstructor; eassumption.
    + (* o *)
      apply rep_o_inv in Hr. destruct Hr as [x [-> Hx]].
      destruct (IH _ _ Hl Hx) as [h [l [_ [_ [V3 [s' [Vn Rn]]]]]]].
      replace (Z.to_nat (2 * a - 3)) with (2 + (2 * Z.to_nat (a - 3) + 1))%nat in Vn by lia.
      apply visits_split in Vn. destruct Vn as [m [V2 Vn]].
      apply visits_split in Vn. destruct Vn as [s2 [Va Vb]]. apply visits_1 in Vb.
      assert (Vm : visit (dS l) (dS m)) by (apply visits_1, (visits_D 1); exact V2).
      exists (dS l), (dS m). repeat split.
      * exact (v0010 _ _ V3).
      * exact Vm.
      * exact (v1100 _ _ _ V3 Vm).
      * exists (dS s2). split; [apply visits_D; exact Va|].
        cbn [app]. econstructor; eassumption.
    + (* i *)
      apply rep_i_inv in Hr. destruct Hr as [x [-> Hx]].
      destruct (IH _ _ Hl Hx) as [h [l [V1 [V2 [_ [s' [Vn Rn]]]]]]].
      exists (0 >> 0 >> 0 >> x), (0 >> 1 >> 1 >> x). repeat split.
      * exact (v0010 _ _ (v01 _)).
      * apply v000.
      * exact (v1100 _ _ _ (v01 _) (v000 _)).
      * assert (Vh : visits (S (Z.to_nat ((a - 1) / 2 - 3))) h s')
          by (econstructor; eassumption).
        destruct (Z.even a) eqn:Ev.
        -- destruct (even_true a Ev) as [q Hq].
           exists (iS s'). split; [|cbn [app]; constructor; exact Rn].
           replace (Z.to_nat (a - 3))
             with (S (S (2 * S (Z.to_nat ((a - 1) / 2 - 3)) + 1))) by lia.
           econstructor; [apply v01|]. econstructor; [exact V1|].
           apply visits_o1. exact Vh.
        -- destruct (even_false a Ev) as [q Hq].
           exists (oS s'). split; [|cbn [app]; constructor; exact Rn].
           replace (Z.to_nat (a - 3))
             with (S (S (2 * S (Z.to_nat ((a - 1) / 2 - 3))))) by lia.
           econstructor; [apply v01|]. econstructor; [exact V1|].
           apply visits_o. exact Vh.
Qed.

(** ** Epochs *)

Definition Pw : list Sym := [0; 0; 1; 1; 0].
Definition Gw : list Sym := [0; 0; 1; 1; 1; 0; 0].

Lemma visitP j : forall u y, visit u y -> visit (Pw ^^ j *> u) ([0; 1; 1; 0; 0] ^^ j *> y).
Proof.
  induction j as [|j IH]; intros u y H; [exact H|].
  cbn [lpow]. rewrite !Str_app_assoc. apply v00110, IH, H.
Qed.

Lemma P_rot j : forall y, 0 >> [0; 1; 1; 0; 0] ^^ j *> y = Pw ^^ j *> 0 >> y.
Proof.
  induction j as [|j IH]; intros y; [reflexivity|].
  cbn [lpow]. rewrite !Str_app_assoc, <- IH. reflexivity.
Qed.

Lemma roundP j u y : visit u y -> top (Pw ^^ j *> u) -[ tm ]->+ top (Pw ^^ j *> 0 >> y).
Proof. intro H. rewrite <- P_rot. apply round, visitP, H. Qed.

(** Four rounds: P^j G x, P^(j+1) 110 s, P^(j+1) 0 D l, P^(j+1) 000100 l, P^(j+1) G l. *)
Lemma epoch j x s l : visit x s -> visit (1 >> 1 >> 0 >> s) (dS l) ->
  top (Pw ^^ j *> Gw *> x) -[ tm ]->+ top (Pw ^^ (S j) *> Gw *> l).
Proof.
  intros Hx Hs.
  replace (Pw ^^ (S j) *> Gw *> l) with (Pw ^^ j *> Pw *> Gw *> l)
    by (rewrite lpow_shift'; cbn [lpow]; rewrite Str_app_assoc; reflexivity).
  eapply progress_trans; [exact (roundP j _ _ (v0011100 _ _ Hx))|].
  eapply progress_trans; [exact (roundP j (Pw *> 1 >> 1 >> 0 >> s) _ (v00110 _ _ Hs))|].
  eapply progress_trans;
    [exact (roundP j (Pw *> 0 >> 1 >> 1 >> 0 >> 0 >> l) _ (v00110 _ _ (v01 _)))|].
  exact (roundP j (Pw *> 0 >> 0 >> 0 >> 1 >> 0 >> 0 >> l) _ (v00110 _ _ (v000 _))).
Qed.

Lemma start :
  c0 -[ tm ]->* const 0 <* [1; 1; 1] {{B}}> [0; 0; 1; 1; 1; 0; 0; 0; 0; 1; 0] *> const 0.
Proof. solve_init. Qed.

Theorem nonhalt : ~ halts tm c0.
Proof.
  apply (multistep_nonhalt tm c0 (top (Pw ^^ 0 *> Gw *> iS (const 0)))); [exact start|].
  apply progress_nonhalt with
    (P := fun c => exists j x s n,
            c = top (Pw ^^ j *> Gw *> x) /\ visit x s /\ rep (Tn n) s).
  - intros c [j [x [s [n [-> [Hx Hr]]]]]].
    destruct (access (Tn n) 4%Z s (legal_all n) Hr) as [h [l [_ [_ [V3 [s' [Vn Rn]]]]]]].
    change (Z.to_nat (4 - 3)) with 1%nat in Vn. apply visits_1 in Vn.
    exists (top (Pw ^^ (S j) *> Gw *> l)). split.
    + exists (S j), l, s', (S n). repeat split; [exact Vn | exact Rn].
    + exact (epoch j x s l Hx V3).
  - exists O, (iS (const 0)), (oS (oS (const 0))), O. repeat split.
    + exact (v0010 _ _ eps_o).
    + repeat constructor.
Qed.

Print Assumptions nonhalt.
