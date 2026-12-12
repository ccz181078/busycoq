(* Long56, adapting FireflySentinel's PRs #152--155.
   Both directions implement the same seven visits, on words read
   away from the head: D = 1100 doubles, o = 0110 and i = 0010 count
   in binary. A D in the representation also owes one visit to its
   suffix. In four rounds a fixed front F grows a copy of P = 00110.
   The two fronts give different initial carries (4 and 256002). *)

From Coq Require Import String Bool List Streams PeanoNat NArith ZArith Lia.
From BusyCoq Require Import Individual62.
Import ListNotations.
Local Close Scope sym_scope.
Set Default Goal Selector "!".

(* Words and the carry *)

Inductive Letter := Ld | Lo | Li.

Local Open Scope Z_scope.

Definition carry (a : Z) (t : Letter) : Z :=
  match t with Ld => 2 * a - 2 | Lo => 2 * a | Li => (a - 1) / 2 end.

Definition okc (a : Z) (c : Letter) : Prop :=
  match c with Li => 7 <= a | _ => 3 <= a end.

Fixpoint legal (a : Z) (T : list Letter) : Prop :=
  match T with [] => 3 <= a | c :: t => okc a c /\ legal (carry a c) t end.
Fixpoint legalb (a : Z) (T : list Letter) : bool :=
  match T with
  | [] => 3 <=? a
  | c :: t => (match c with Li => 7 <=? a | _ => 3 <=? a end) && legalb (carry a c) t
  end.

Definition mark (a : Z) (t : Letter) : Letter :=
  match t with Li => if Z.odd a then Lo else Li | _ => Ld end.

Fixpoint lastA (a : Z) (w : list Letter) : Z :=
  match w with [] => a | t :: w => lastA (carry a t) w end.

Fixpoint paint (a : Z) (w : list Letter) : list Letter :=
  match w with [] => [] | t :: w => mark a t :: paint (carry a t) w end.

Fixpoint safeb (a : Z) (w : list Letter) : bool :=
  (7 <=? a) && match w with [] => true | t :: w => safeb (carry a t) w end.

Definition turn (a : Z) (t : Letter) : nat :=
  match t with Li => if Z.odd a then 1%nat else 0%nat | _ => 0%nat end.

Fixpoint turns (a : Z) (w : list Letter) : nat :=
  match w with [] => 0%nat | t :: w => (turn a t + turns (carry a t) w)%nat end.

Fixpoint bitsP (p : positive) : list Letter :=
  match p with xH => [] | xO q => Lo :: bitsP q | xI q => Li :: bitsP q end.

(* Binary digits of a, lowest first, without the leading one. *)
Definition bitsZ (a : Z) : list Letter :=
  match a with Zpos p => bitsP p | _ => [] end.

Fixpoint low (k : nat) (r : Z) : list Letter :=
  match k with O => [] | S k => (if Z.odd r then Li else Lo) :: low k (r / 2) end.

Record St := mkSt { sq : Z; sp : Z; sx : Z }.

Definition stp (s : St) (t : Letter) : St :=
  match t with
  | Ld => mkSt (sq s) (2 * sp s) (2 * sx s)
  | Lo => mkSt (sq s) (2 * sp s) (2 * sx s - 2 * sq s)
  | Li => mkSt (2 * sq s) (sp s) (sx s - 4 * sq s)
  end.

Fixpoint run (s : St) (w : list Letter) : St :=
  match w with [] => s | t :: w => run (stp s t) w end.

Ltac sm := cbn [stp sq sp sx run lastA carry paint mark turns turn low safeb app].
Ltac sma := cbn [stp sq sp sx run lastA carry paint mark turns turn low safeb app] in *.

Lemma odd_cases a : (Z.odd a = true /\ a = 2 * (a / 2) + 1) \/ (Z.odd a = false /\ a = 2 * (a / 2)).
Proof.
  pose proof (Z.div2_odd a) as H. rewrite Z.div2_div in H.
  destruct (Z.odd a); unfold Z.b2z in H; [left|right]; split; auto; lia.
Qed.

Lemma safeb_nil a : safeb a [] = true <-> 7 <= a.
Proof. sm. rewrite andb_true_r. apply Z.leb_le. Qed.

Lemma safeb_cons a t w : safeb a (t :: w) = true <-> 7 <= a /\ safeb (carry a t) w = true.
Proof. sm. rewrite andb_true_iff, Z.leb_le. tauto. Qed.

Lemma lastA_app a u v : lastA a (u ++ v) = lastA (lastA a u) v.
Proof. revert a; induction u as [|t u IH]; intro a; sm; auto. Qed.

Lemma paint_app a u v : paint a (u ++ v) = paint a u ++ paint (lastA a u) v.
Proof. revert a; induction u as [|t u IH]; intro a; sm; [auto | rewrite IH; auto]. Qed.

Lemma turns_app a u v : turns a (u ++ v) = (turns a u + turns (lastA a u) v)%nat.
Proof. revert a; induction u as [|t u IH]; intro a; sm; [auto | rewrite IH; lia]. Qed.

Lemma legalb_ok T : forall a, legalb a T = true -> legal a T.
Proof.
  induction T as [|c t IH]; intros a H; simpl in *.
  - lia.
  - apply andb_true_iff in H. destruct H as [H1 H2]. split; [|auto].
    destruct c; simpl; lia.
Qed.

Lemma legal_app T1 : forall a T2,
  legal a T1 -> legal (lastA a T1) T2 -> legal a (T1 ++ T2).
Proof.
  induction T1 as [|c t IH]; intros a T2 H1 H2; simpl in *.
  - exact H2.
  - destruct H1. split; auto.
Qed.

Lemma safeb_legal w : forall a, safeb a w = true -> legal a w.
Proof.
  induction w as [|t w IH]; intros a H.
  - apply safeb_nil in H. simpl. lia.
  - apply safeb_cons in H as [Ha H]. split; [destruct t; simpl; lia|auto].
Qed.

Lemma run_app s u v : run s (u ++ v) = run (run s u) v.
Proof. revert s; induction u as [|t u IH]; intro s; sm; auto. Qed.

Lemma stp_q_pos s t : 0 < sq s -> 0 < sq (stp s t).
Proof. destruct t; sm; lia. Qed.

Lemma run_q_pos w : forall s, 0 < sq s -> 0 < sq (run s w).
Proof. induction w as [|t w IH]; intros s H; sm; [exact H | apply IH, stp_q_pos, H]. Qed.

Lemma x_pos_back w : forall s, 0 < sq s -> 0 < sx (run s w) -> 0 < sx s.
Proof.
  induction w as [|t w IH]; intros s Hq Hx; sma; [exact Hx|].
  assert (H1 : 0 < sx (stp s t)) by (apply IH; [apply stp_q_pos, Hq | exact Hx]).
  destruct t; sma; lia.
Qed.

Lemma half_bounds a : a - 2 <= 2 * ((a - 1) / 2) <= a - 1.
Proof. lia. Qed.

Lemma safe_of_bal w : forall a s, 0 < sq s -> 0 < sx (run s w) -> 7 <= a ->
  5 * sx s + 2 * sq s <= a * sq s -> safeb a w = true.
Proof.
  induction w as [|t w IH]; intros a s Hq Hx Ha Hb.
  - apply safeb_nil; exact Ha.
  - apply safeb_cons. split; [exact Ha|].
    sma.
    assert (Hx1 : 0 < sx (stp s t)) by (apply (x_pos_back w); [apply stp_q_pos, Hq | exact Hx]).
    apply (IH _ (stp s t)); [apply stp_q_pos, Hq | exact Hx | |].
    + destruct t; sma; try lia.
      assert (22 * sq s < a * sq s) by lia.
      assert (22 < a) by nia.
      pose proof (half_bounds a). lia.
    + destruct t; sma; try lia.
      pose proof (half_bounds a) as Hh. set (a' := (a - 1) / 2) in *. clearbody a'. nia.
Qed.

Section Balance.
Variable bconst : Z.

Lemma lower w : forall a s, 0 < sq s -> safeb a w = true ->
  bconst * sp s + sx s + 2 * sq s <= a * sq s ->
  bconst * sp (run s w) + sx (run s w) + 2 * sq (run s w) <= lastA a w * sq (run s w).
Proof.
  induction w as [|t w IH]; intros a s Hq Hs Hb; sm; [exact Hb|].
  apply safeb_cons in Hs. destruct Hs as [Ha Hs].
  apply IH; [apply stp_q_pos, Hq | exact Hs |].
  destruct t; sma;
    first [lia | pose proof (half_bounds a) as Hh; set (a' := (a - 1) / 2) in *; clearbody a'; nia].
Qed.

Lemma upper w : forall a s, 0 < sq s -> safeb a w = true ->
  a * sq s < (bconst + 1) * sp s ->
  lastA a w * sq (run s w) < (bconst + 1) * sp (run s w).
Proof.
  induction w as [|t w IH]; intros a s Hq Hs Hb; sm; [exact Hb|].
  apply safeb_cons in Hs. destruct Hs as [Ha Hs].
  apply IH; [apply stp_q_pos, Hq | exact Hs |].
  destruct t; sma;
    first [lia | pose proof (half_bounds a) as Hh; set (a' := (a - 1) / 2) in *; clearbody a'; nia].
Qed.

(* Old word read from s, painted word read from u; f = 2^(turns so far). *)
Lemma amplify w : forall a s u f, 0 < sq u -> 1 <= f -> safeb a w = true ->
  sq s = f * sq u -> sp u = f * sp s ->
  f * (sx s + a * sq s - bconst * sp s - 2 * sq s) <= 2 * sx u ->
  sq (run s w) = f * 2 ^ Z.of_nat (turns a w) * sq (run u (paint a w)) /\
  sp (run u (paint a w)) = f * 2 ^ Z.of_nat (turns a w) * sp (run s w) /\
  f * 2 ^ Z.of_nat (turns a w) *
    (sx (run s w) + lastA a w * sq (run s w) - bconst * sp (run s w) - 2 * sq (run s w))
    <= 2 * sx (run u (paint a w)).
Proof.
  induction w as [|t w IH]; intros a s u f Hu Hf Hs Hq Hp Hb.
  - sm. change (2 ^ Z.of_nat 0) with 1. rewrite Z.mul_1_r. auto.
  - apply safeb_cons in Hs. destruct Hs as [Ha Hs].
    assert (Hfq : sq u <= f * sq s) by (rewrite Hq; nia).
    destruct t.
    + cbn [turns turn paint mark run lastA carry Nat.add].
      apply (IH _ (stp s Ld) (stp u Ld) f); sm; first [exact Hs | lia].
    + cbn [turns turn paint mark run lastA carry Nat.add].
      apply (IH _ (stp s Lo) (stp u Ld) f); sm; first [exact Hs | lia].
    + cbn [turns turn paint mark run lastA carry].
      destruct (odd_cases a) as [[Ho Ea] | [Ho Ea]]; rewrite Ho.
      * replace (f * 2 ^ Z.of_nat (1 + turns ((a - 1) / 2) w))
          with ((2 * f) * 2 ^ Z.of_nat (turns ((a - 1) / 2) w))
          by (rewrite Nat2Z.inj_add, Z.pow_add_r by lia; change (2 ^ Z.of_nat 1) with 2; ring).
        assert (Ec : (a - 1) / 2 = a / 2) by lia.
        apply (IH _ (stp s Li) (stp u Lo) (2 * f)); sm;
          first [exact Hs | lia | rewrite Ec; set (c := a / 2) in *; clearbody c; subst a; nia].
      * cbn [Nat.add].
        assert (Ec : (a - 1) / 2 = a / 2 - 1) by lia.
        apply (IH _ (stp s Li) (stp u Li) f); sm;
          first [exact Hs | lia | rewrite Ec; set (c := a / 2) in *; clearbody c; subst a; nia].
Qed.
End Balance.

Lemma bitsZ_double x : 0 < x -> bitsZ (2 * x) = Lo :: bitsZ x.
Proof. destruct x; try lia. reflexivity. Qed.

Lemma bitsZ_sdouble x : 0 < x -> bitsZ (2 * x + 1) = Li :: bitsZ x.
Proof. destruct x; try lia. reflexivity. Qed.

Lemma split_bits k : forall c r, 0 < c -> 0 <= r < 2 ^ Z.of_nat k ->
  bitsZ (c * 2 ^ Z.of_nat k + r) = low k r ++ bitsZ c.
Proof.
  induction k as [|k IH]; intros c r Hc Hr.
  - change (2 ^ Z.of_nat 0) with 1 in *. replace (c * 1 + r) with c by lia. reflexivity.
  - rewrite Nat2Z.inj_succ, Z.pow_succ_r in * by lia.
    set (P := 2 ^ Z.of_nat k) in *.
    assert (HP : 0 < P) by (apply Z.pow_pos_nonneg; lia).
    assert (Hpos : 0 < c * P + r / 2) by nia.
    cbn [low].
    destruct (odd_cases r) as [[Ho Er] | [Ho Er]]; rewrite Ho.
    + replace (c * (2 * P) + r) with (2 * (c * P + r / 2) + 1) by lia.
      rewrite bitsZ_sdouble by exact Hpos. rewrite IH by lia. reflexivity.
    + replace (c * (2 * P) + r) with (2 * (c * P + r / 2)) by lia.
      rewrite bitsZ_double by exact Hpos. rewrite IH by lia. reflexivity.
Qed.
Lemma bal_low M (Hm : 4 <= M) k : forall u s, 0 < sq s -> 0 <= u ->
  ((M+4) * u + M) * sq s <= sx s -> M * sq (run s (low k u)) <= sx (run s (low k u)).
Proof.
  induction k as [|k IH]; intros u s Hq Hu Hb.
  - sm. nia.
  - cbn [low run].
    destruct (odd_cases u) as [[Ho Eu] | [Ho Eu]]; rewrite Ho.
    + apply IH; [apply stp_q_pos, Hq | lia |]. sm.
      set (c := u / 2) in *. clearbody c. subst u. nia.
    + apply IH; [apply stp_q_pos, Hq | lia |]. sm.
      set (c := u / 2) in *. assert (0 <= c) by lia. clearbody c. subst u. nia.
Qed.

Lemma scale_low k : forall u s j, 0 <= j -> sp s = 2 ^ (Z.of_nat k + j) * sq s ->
  exists j', j <= j' /\ sp (run s (low k u)) = 2 ^ j' * sq (run s (low k u)).
Proof.
  induction k as [|k IH]; intros u s j Hj Hp.
  - exists j. sma. change (Z.of_nat 0 + j) with j in Hp. split; [lia|exact Hp].
  - cbn [low run].
    replace (Z.of_nat (S k) + j) with (Z.succ (Z.of_nat k + j)) in Hp by lia.
    rewrite Z.pow_succ_r in Hp by lia.
    destruct (Z.odd u).
    + apply (IH _ _ j); [lia|]. sm. lia.
    + assert (E : sp (stp s Lo) = 2 ^ (Z.of_nat k + (j+2)) * sq (stp s Lo)).
      { sm.
        replace (Z.of_nat k + (j + 2)) with (Z.succ (Z.succ (Z.of_nat k + j))) by lia.
        rewrite !Z.pow_succ_r by lia. lia. }
      destruct (IH (u/2) (stp s Lo) (j+2) ltac:(lia) E) as [j' [Hj' H]].
      exists j'. split; [lia|exact H].
Qed.

(* From a = -[s] modulo 2^v, count the forced odd visits to i. *)
Fixpoint lbK (s : bool) (v : nat) (T : list Letter) : nat :=
  match T with
  | [] => O
  | Ld :: t => lbK false 1 t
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

Lemma lbK_ok T : forall s v a, knows s v a -> (lbK s v T <= turns a T)%nat.
Proof.
  induction T as [|c t IH]; intros s v a Hk; cbn [lbK turns]; [lia|].
  destruct c; cbn [turn carry].
  - apply IH. exists (a - 1)%Z. change (2 ^ Z.of_nat 1)%Z with 2%Z. lia.
  - destruct s.
    + apply IH. exists a. change (2 ^ Z.of_nat 1)%Z with 2%Z. lia.
    + apply IH. destruct Hk as [u Hu]. exists u.
      rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. lia.
  - destruct v as [|v'].
    + specialize (IH false O ((a - 1) / 2)%Z (knows_0 _ _)).
      destruct (Z.odd a); lia.
    + destruct Hk as [u Hu].
      rewrite Nat2Z.inj_succ, Z.pow_succ_r in Hu by lia.
      set (w := (2 ^ Z.of_nat v' * u)%Z) in *.
      assert (Hw : (2 * 2 ^ Z.of_nat v' * u = 2 * w)%Z) by (unfold w; ring).
      rewrite Hw in Hu. clear Hw.
      assert (Hn : knows true v' ((a - 1) / 2)%Z).
      { exists u. fold w. destruct s; lia. }
      specialize (IH true v' _ Hn).
      destruct s.
      * destruct (odd_cases a) as [[E _]|[_ E]]; [rewrite E|]; lia.
      * destruct (Z.odd a); lia.
Qed.

(* Applying the same suffix at a different scale preserves the comparison. *)
Lemma transfer w p q : forall s t, sq s = q * sq t -> sp s = p * sp t ->
  q * sx t <= sx s ->
  sq (run s w) = q * sq (run t w) /\ sp (run s w) = p * sp (run t w) /\
  q * sx (run t w) <= sx (run s w).
Proof.
  induction w as [|c w IH]; intros s t Hq Hp Hx; sm; [auto|].
  apply IH; destruct c; sm; rewrite ?Hq, ?Hp; first [ring | nia].
Qed.

Definition balanced s :=
  (exists k:nat, sp s = 2 ^ Z.of_nat k * sq s) /\ 4 * sq s <= sx s.
Definition start M := mkSt 1 1 M.

Lemma append_tau M tau d s j :
  let v := run (start M) tau in
  sq v = 2^d * sp v -> 4 * sq v <= sx v ->
  0 <= d <= j -> 0 < sq s -> M * sq s <= sx s -> sp s = 2^j * sq s ->
  balanced (run s tau).
Proof.
  intros v E B Hj Hq Hb Hp.
  destruct (transfer tau (sp s) (sq s) s (start M) ltac:(unfold start; sm; lia)
    ltac:(unfold start; sm; lia) ltac:(unfold start; sm; nia)) as [Q [P X]]. fold v in Q,P,X.
  split; [|rewrite Q; eapply Z.le_trans; [|exact X]; nia]. exists (Z.to_nat (j-d)).
  rewrite Z2Nat.id by lia. rewrite Q,P,E,Hp.
  replace j with ((j-d)+d) at 1 by lia.
  rewrite Z.pow_add_r by lia. ring.
Qed.

Definition next a T := paint a T ++ bitsZ (lastA a T).
Definition Inv s tau T :=
  (exists mid, T = mid ++ tau) /\ balanced (run s T).

Section Invariant.
Variables a0 bconst M d : Z.
Variable s0 : St.
Let tau := bitsZ bconst.
Let L := Z.of_nat (lbK false 0 tau).
Let vt := run (start M) tau.

(* Each odd i gains a factor four. The guaranteed L such gains pay
   for the low digits of the residue and the scale loss d of tau. *)
Definition bounds :=
  0 < sq s0 /\ 0 < bconst /\ 7 <= a0 /\
  5 * sx s0 + 2 * sq s0 <= a0 * sq s0 /\
  a0 * sq s0 = bconst * sp s0 + sx s0 + 2 * sq s0 /\
  a0 * sq s0 < (bconst + 1) * sp s0 /\
  4 <= M /\ 2 * (M+4) <= 2^(2*L) /\ 0 <= d <= 2*L /\
  sq vt = 2^d * sp vt /\ 4 * sq vt <= sx vt.

Lemma closure (valid : bounds) T : Inv s0 tau T -> legal a0 T /\ Inv s0 tau (next a0 T).
Proof.
  destruct valid as (Hq0 & Hb & Ha & Hinit & E & Hup0 & HM & HF & Hd & Ed & Bd).
  intros [[mid ET] [[K Hp] Hx]].
  assert (Hqe : 0 < sq (run s0 T)) by (apply run_q_pos, Hq0).
  assert (Hsafe : safeb a0 T = true) by (apply (safe_of_bal T a0 s0); lia).
  split; [apply safeb_legal, Hsafe|].
  pose proof (lower bconst T a0 s0 Hq0 Hsafe ltac:(lia)) as Hlow.
  pose proof (upper bconst T a0 s0 Hq0 Hsafe Hup0) as Hup.
  set (A := lastA a0 T) in *.
  set (PK := 2 ^ Z.of_nat K) in *.
  assert (HPK : 0 < PK) by (apply Z.pow_pos_nonneg; lia).
  set (r := A - bconst * PK).
  assert (Hr : 6 <= r < PK).
  { unfold r. rewrite Hp in Hlow, Hup. set (q := sq (run s0 T)) in *. clearbody q.
    set (x := sx (run s0 T)) in *. clearbody x. split; nia. }
  (* the painted word *)
  pose proof (amplify bconst T a0 s0 s0 1 Hq0 ltac:(lia) Hsafe
      ltac:(lia) ltac:(lia) ltac:(lia)) as Hamp. fold A in Hamp.
  rewrite !Z.mul_1_l in Hamp.
  set (c := turns a0 T) in *.
  assert (Hc : L <= Z.of_nat c).
  { unfold L, c. rewrite ET, turns_app.
    pose proof (lbK_ok tau false O (lastA a0 mid) (knows_0 _ _)). lia. }
  set (Fv := 2 ^ Z.of_nat c).
  assert (HFv : 2*(M+4) <= Fv * Fv).
  { unfold Fv. rewrite <- Z.pow_add_r by lia.
    eapply Z.le_trans; [exact HF|apply Z.pow_le_mono_r; lia]. }
  set (ue := run s0 (paint a0 T)) in *.
  assert (Hque : 0 < sq ue) by (apply run_q_pos, Hq0).
  destruct Hamp as [Hq' [Hp' Hamp]].
  assert (Hbal : ((M+4) * r + M) * sq ue <= sx ue).
  { assert (E1 : (r + 2) * sq (run s0 T) <=
      sx (run s0 T) + A * sq (run s0 T) - bconst * sp (run s0 T) - 2 * sq (run s0 T)).
    { rewrite Hp. unfold r. nia. }
    assert (Fpos : 0 < Fv) by (unfold Fv; apply Z.pow_pos_nonneg; lia).
    apply (Z.mul_le_mono_nonneg_l _ _ Fv ltac:(lia)) in E1.
    rewrite Hq' in E1,Hamp.
    apply (Z.mul_le_mono_nonneg_r _ _ ((r+2)*sq ue) ltac:(nia)) in HFv.
    assert (B0 : 0 <= (M+8)*sq ue) by (apply Z.mul_nonneg_nonneg; lia).
    clear - E1 Hamp HFv B0. ring_simplify in HFv. ring_simplify in E1.
    ring_simplify in Hamp. ring_simplify in B0. ring_simplify. lia. }
  assert (Ebits : bitsZ A = low K r ++ tau).
  { replace A with (bconst*PK+r) by (unfold r; lia).
    unfold PK. rewrite split_bits by lia. reflexivity. }
  unfold next. fold A. rewrite Ebits.
  split.
  - exists (paint a0 T ++ low K r). rewrite app_assoc. reflexivity.
  - rewrite !run_app. fold ue.
    set (u1 := run ue (low K r)).
    assert (Hq1 : 0 < sq u1) by (apply run_q_pos, Hque).
    assert (Hsc : sp ue = 2 ^ (Z.of_nat K + 2 * Z.of_nat c) * sq ue).
    { rewrite Hp', Hp, Hq'. rewrite Z.pow_add_r by lia.
      replace (2 * Z.of_nat c) with (Z.of_nat c + Z.of_nat c) by lia.
      rewrite Z.pow_add_r by lia. fold Fv. fold PK. ring. }
    destruct (scale_low K r ue (2 * Z.of_nat c) ltac:(lia) Hsc) as [j' [Hj' Hs1]].
    fold u1 in Hs1.
    eapply (append_tau M tau d _ j'); [exact Ed|exact Bd|lia|exact Hq1| |exact Hs1].
    apply bal_low; [exact HM|exact Hque|lia|exact Hbal].
Qed.
End Invariant.

(* Check a finite prefix of the orbit, then strip the part Q that
   paint leaves fixed. Only its exit carry and the suffix now matter. *)
Fixpoint warm a n T :=
  match n with O => true | S k => andb (legalb a T) (warm a k (next a T)) end.
Fixpoint after a n T :=
  match n with O => T | S k => after a k (next a T) end.

Definition Safe a T := forall n, legal a (after a n T).

Lemma safe_step a T : Safe a T -> legal a T /\ Safe a (next a T).
Proof. intro H. split; [apply (H O)|intro n; apply (H (S n))]. Qed.

Lemma warm_ok a n : forall T, warm a n T = true -> Safe a (after a n T) -> Safe a T.
Proof.
  induction n as [|n IH]; intros T H L; [exact L|].
  apply andb_true_iff in H as [H H']. intros [|m].
  - apply legalb_ok,H.
  - apply (IH _ H' L m).
Qed.

Lemma fixed a Q b M d s :
  legal a Q -> paint a Q = Q -> bounds (lastA a Q) b M d s ->
  forall u, Inv s (bitsZ b) u -> Safe a (Q ++ u).
Proof.
  intros L P H u I n. revert u I.
  induction n as [|n IH]; intros u I;
    destruct (closure _ _ _ _ _ H u I) as [Lu Hu].
  - apply legal_app; auto.
  - cbn [after]. unfold next at 1. rewrite paint_app, lastA_app, P, <- app_assoc.
    apply IH, Hu.
Qed.

Definition seed a k := mkSt 1 (2^k) ((a-2) mod 2^k).
Definition high a k := (a-2)/2^k.

(* Arguments: warm-up epochs, fixed prefix length, scale exponent
   there, required balance before tau, scale loss of tau, initial
   exponent after the entire word. No word is supplied as data. *)
Ltac certify n prefix k M d height :=
  match goal with |- Safe ?a ?T =>
    apply (warm_ok a n T); [vm_compute; reflexivity |];
    let W := eval vm_compute in (after a n T) in
    let Q := eval vm_compute in (firstn prefix W) in
    let U := eval vm_compute in (skipn prefix W) in
    let A := eval vm_compute in (lastA a Q) in
    let b := eval vm_compute in (high A k) in
    let s := eval vm_compute in (seed A k) in
    let m := eval vm_compute in (List.length U - List.length (bitsZ b))%nat in
    let mid := eval vm_compute in (firstn m U) in
    let E := fresh in
    assert (E : after a n T = Q ++ U) by (vm_compute; reflexivity);
    rewrite E; clear E;
    apply (fixed a Q b M d s);
    [ apply legalb_ok; vm_compute; reflexivity
    | vm_compute; reflexivity
    | unfold bounds; repeat apply conj;
      first [apply Z.leb_le | apply Z.ltb_lt | apply Z.eqb_eq]; vm_compute; reflexivity
    | split; [exists mid; vm_compute; reflexivity|];
      split; [exists height; vm_compute; reflexivity | apply Z.leb_le; vm_compute; reflexivity] ]
  end.

Lemma short_ok : Safe 4 [Lo;Lo].
Proof. certify 25%nat 1296%nat 80 (2^44) 40 358%nat. Qed.

Local Close Scope Z_scope.

(* Tapes *)

Notation cD := [S1; S1; S0; S0].
Notation cO := [S0; S1; S1; S0].
Notation cI := [S0; S0; S1; S0].
Notation cP := [S0; S0; S1; S1; S0].
Notation blank := (const S0).

Definition cells (t : Letter) : list Sym :=
  match t with Ld => cD | Lo => cO | Li => cI end.

Fixpoint enc (w : list Letter) (X : side) : side :=
  match w with [] => X | t :: w => cells t *> enc w X end.

Fixpoint encl (w : list Letter) : list Sym :=
  match w with [] => [] | t :: w => cells t ++ encl w end.

Lemma enc_encl w X : enc w X = encl w *> X.
Proof.
  induction w as [|t w IH]; cbn [enc encl]; [reflexivity|].
  rewrite IH, Str_app_assoc. reflexivity.
Qed.

Lemma blank_cons : S0 >> blank = blank.
Proof. symmetry. apply const_unfold. Qed.

Lemma rep0_blank n : repeat S0 n *> blank = blank.
Proof. induction n as [|n IH]; cbn [repeat Str_app]; [reflexivity | rewrite IH; apply blank_cons]. Qed.

Fixpoint repP (m : nat) (X : side) : side :=
  match m with O => X | S m => cP *> repP m X end.

Lemma repP_shift m X : repP m (cP *> X) = repP (S m) X.
Proof. induction m as [|m IH]; [reflexivity|]. cbn [repP] in *. rewrite IH. reflexivity. Qed.

Fixpoint repP' (m : nat) (X : side) : side :=
  match m with O => X | S m => [S0; S1; S1; S0; S0] *> repP' m X end.

Lemma cons_rep m Y : S0 >> repP' m Y = repP m (S0 >> Y).
Proof. induction m as [|m IH]; cbn [repP repP' Str_app]; [reflexivity | rewrite <- IH; reflexivity]. Qed.

(* The batched evaluator of the visit rules *)

Definition seqb (a b : Sym) : bool :=
  match a, b with S0, S0 | S1, S1 => true | _, _ => false end.

Fixpoint strip (p c : list Sym) : option (list Sym) :=
  match p with
  | [] => Some c
  | a :: p' => match c with [] => None | b :: c' => if seqb a b then strip p' c' else None end
  end.

Lemma strip_ok p : forall c r, strip p c = Some r -> c = p ++ r.
Proof.
  induction p as [|a p IH]; intros c r H; cbn [strip] in H.
  - inversion H. reflexivity.
  - destruct c as [|b c]; [discriminate|].
    destruct a, b; cbn [seqb] in H; try discriminate; rewrite (IH _ _ H); reflexivity.
Qed.

Definition isnil (c : list Sym) : bool := match c with [] => true | _ => false end.
Definition is110 (c : list Sym) : bool := match c with [S1; S1; S0] => true | _ => false end.

Lemma is110_ok c : is110 c = true -> c = [S1; S1; S0].
Proof.
  destruct c as [|a [|b [|d [|e c]]]]; try discriminate;
    destruct a; try discriminate; destruct b; try discriminate; destruct d; try discriminate.
  reflexivity.
Qed.

Local Open Scope N_scope.
Local Open Scope bool_scope.

Definition ev_step (N1 N2 : N) (rec : N -> list Sym -> N -> option (list Sym * N))
    (n : N) (c : list Sym) (k : N) : option (list Sym * N) :=
  if n =? 0 then Some (c, k) else
  if isnil c then
    (if (k + n <=? N1) || ((N1 <? k) && (k + n <=? N1 + 1 + N2)) then Some ([], k + n) else None)
  else if is110 c then
    (if (k =? N1) && (0 <? N1) then rec (n - 1) cD (N1 + 1) else None)
  else match strip cD c with
  | Some r =>
    match rec (2 * n) r k with Some (r', k') => Some (cD ++ r', k') | None => None end
  | None => match strip [S1; S1; S0; S1; S1; S0; S0] c with
  | Some r =>
    match rec 1 r k with
    | Some (s1, k1) =>
      match rec 1 ([S1; S1; S0] ++ s1) k1 with
      | Some (s2, k2) => rec (n - 1) (cD ++ s2) k2
      | None => None
      end
    | None => None
    end
  | None => match strip cO c with
  | Some r =>
    match rec (n / 2) r k with
    | Some (r', k') => Some ((if n mod 2 =? 1 then cI else cO) ++ r', k')
    | None => None
    end
  | None => match strip [S0; S1] c with
  | Some r => rec (n - 1) ([S0; S0] ++ r) k
  | None => match strip [S0; S0; S0] c with
  | Some r => rec (n - 1) ([S0; S1; S1] ++ r) k
  | None => match strip cI c with
  | Some r =>
    match rec ((n + 1) / 2) r k with
    | Some (r', k') => Some ((if n mod 2 =? 1 then cO else cI) ++ r', k')
    | None => None
    end
  | None => match strip cP c with
  | Some r =>
    match rec 1 r k with
    | Some (s1, k1) => rec (n - 1) ([S0; S1; S1; S0; S0] ++ s1) k1
    | None => None
    end
  | None => match strip [S0; S0; S1; S1; S1; S0; S0] c with
  | Some r =>
    match rec 1 r k with
    | Some (s1, k1) => rec (n - 1) ([S0; S1; S1; S0; S1; S1; S0] ++ s1) k1
    | None => None
    end
  | None => None
  end end end end end end end end.

Fixpoint ev (N1 N2 : N) (fuel : nat) (n : N) (c : list Sym) (k : N) : option (list Sym * N) :=
  match fuel with
  | O => None
  | S fuel => ev_step N1 N2 (ev N1 N2 fuel) n c k
  end.

(* One round: a visit, then a new blank cell at the head. *)
Definition evR (N1 N2 : N) (x : list Sym * N) : option (list Sym * N) :=
  match ev N1 N2 1000 1 (fst x) (snd x) with
  | Some y => Some (S0 :: fst y, snd y)
  | None => None
  end.

Fixpoint evRn (N1 N2 : N) (j : nat) (x : list Sym * N) : option (list Sym * N) :=
  match j with
  | O => Some x
  | S j => match evR N1 N2 x with Some y => evRn N1 N2 j y | None => None end
  end.

Local Close Scope N_scope.

(* Extract both the 90-cell front and the counter after 44 rounds.
   base_run checks the split by re-encoding, including all padding. *)
Definition base_in : list Sym := [S0; S0; S1; S1; S1] ++ repeat S0 604.
Definition entry := Eval vm_compute in
  match evRn 0 0 44 (base_in, 1%N) with
  | Some (xs,_) => skipn (11*5) xs
  | None => []
  end.
Fixpoint decode (xs : list Sym) : list Letter :=
  match xs with
  | S1 :: S1 :: S0 :: S0 :: ys => Ld :: decode ys
  | S0 :: S1 :: S1 :: S0 :: ys => Lo :: decode ys
  | S0 :: S0 :: S1 :: S0 :: ys => Li :: decode ys
  | _ => []
  end.
Definition Fc := Eval vm_compute in firstn 90 entry.
Definition W12 := Eval vm_compute in decode (skipn 90 entry).

Lemma front_run : evRn 2047 253952 4 (Fc, 0%N) = Some (cP ++ Fc, 256000%N).
Proof. vm_compute. reflexivity. Qed.

Definition base_pre : list Sym := concat (repeat cP 11) ++ Fc ++ encl W12.
Definition base_out : list Sym := base_pre ++ repeat S0 128.

Lemma base_run : evRn 0 0 44 (base_in, 1%N) = Some (base_out, 1%N).
Proof. vm_compute. reflexivity. Qed.

(* The word after 2047 visits *)

Fixpoint padv (p : Z) (w : list Letter) : list Letter :=
  match w with
  | [] => bitsZ (p + 1)
  | Ld :: w => Ld :: padv (2 * p + 1) w
  | Lo :: w => (if Z.odd p then Li else Lo) :: padv (p / 2) w
  | Li :: w => (if Z.odd p then Lo else Li) :: padv ((p + 1) / 2) w
  end.

Definition T12 : list Letter := Eval vm_compute in padv 2047 W12.
Lemma long_ok : Safe 256002 T12.
Proof. certify 5%nat 80%nat 9%Z 13%Z 0%Z 60%nat. Qed.

(* A visit works in opposite directions in the two pairs. Only these
   local rules and the interpretation of a round depend on the machine. *)
Section Visits.
Variable tm : TM.
Variable Visit : side -> side -> Prop.
Variable top : side -> Q * tape.
Hypothesis r1 : forall X, Visit ([S0; S1] *> X) ([S0; S0] *> X).
Hypothesis r2 : forall X, Visit ([S0; S0; S0] *> X) ([S0; S1; S1] *> X).
Hypothesis r3 : forall X Y, Visit X Y -> Visit ([S0; S0; S1; S0] *> X) ([S0; S1; S1; S0] *> Y).
Hypothesis r4 : forall X Y Z, Visit X Y -> Visit Y Z -> Visit ([S1; S1; S0; S0] *> X) ([S1; S1; S0; S0] *> Z).
Hypothesis r5 : forall X Y, Visit X Y -> Visit ([S0; S0; S1; S1; S0] *> X) ([S0; S1; S1; S0; S0] *> Y).
Hypothesis r6 : forall X Y, Visit X Y ->
  Visit ([S0; S0; S1; S1; S1; S0; S0] *> X) ([S0; S1; S1; S0; S1; S1; S0] *> Y).
Hypothesis r7 : forall X Y Z, Visit X Y -> Visit ([S1; S1; S0] *> Y) Z ->
  Visit ([S1; S1; S0; S1; S1; S0; S0] *> X) ([S1; S1; S0; S0] *> Z).
Hypothesis round_top : forall X Y, Visit X Y -> top X -[tm]->+ top (S0 >> Y).

Inductive VisitN : nat -> side -> side -> Prop :=
| VN0 X : VisitN 0 X X
| VNS n X Y Z : Visit X Y -> VisitN n Y Z -> VisitN (S n) X Z.

Lemma VN_trans a b X Y Z : VisitN a X Y -> VisitN b Y Z -> VisitN (a + b) X Z.
Proof. intros H1 H2. induction H1; cbn [Nat.add]; [exact H2 | econstructor; eauto]. Qed.

Lemma VN_one X Y : Visit X Y -> VisitN 1 X Y.
Proof. intro H. econstructor; [exact H | constructor]. Qed.

Lemma VN_snoc n X Y Z : VisitN n X Y -> Visit Y Z -> VisitN (S n) X Z.
Proof.
  intros H1 H2. replace (S n) with (n + 1) by lia.
  eapply VN_trans; [exact H1 | apply VN_one, H2].
Qed.

Lemma VN_Sinv n X Z : VisitN (S n) X Z -> exists Y, Visit X Y /\ VisitN n Y Z.
Proof. intro H. inversion H; subst. eauto. Qed.

Lemma VN_0inv X Z : VisitN 0 X Z -> Z = X.
Proof. intro H. inversion H; subst. reflexivity. Qed.

Lemma VN_1inv X Z : VisitN 1 X Z -> Visit X Z.
Proof.
  intro H. apply VN_Sinv in H. destruct H as [Y [H1 H2]].
  apply VN_0inv in H2. subst. exact H1.
Qed.

Lemma VN_split a : forall b X Z, VisitN (a + b) X Z -> exists Y, VisitN a X Y /\ VisitN b Y Z.
Proof.
  induction a as [|a IH]; intros b X Z H; cbn [Nat.add] in H.
  - exists X. split; [constructor | exact H].
  - apply VN_Sinv in H. destruct H as [Y [H1 H2]]. destruct (IH _ _ _ H2) as [Y' [H3 H4]].
    exists Y'. split; [econstructor; eauto | exact H4].
Qed.

Lemma VN_seq n : forall X Z, VisitN n X Z ->
  exists f : nat -> side, f 0 = X /\ f n = Z /\ forall j, j < n -> Visit (f j) (f (S j)).
Proof.
  induction n as [|n IH]; intros X Z H.
  - apply VN_0inv in H. subst. exists (fun _ : nat => X). repeat split; auto. intros; lia.
  - apply VN_Sinv in H. destruct H as [Y [H1 H2]]. destruct (IH _ _ H2) as [f [F0 [Fn Fs]]].
    exists (fun j : nat => match j with O => X | S j => f j end). repeat split; auto.
    intros [|j] Hj; [rewrite F0; exact H1 | apply Fs; lia].
Qed.

(* Doublers and digits *)

Lemma v_o X : Visit (cO *> X) (cI *> X).
Proof. exact (r1 ([S1; S0] *> X)). Qed.

Lemma vn_dbl n : forall X Y, VisitN (2 * n) X Y -> VisitN n (cD *> X) (cD *> Y).
Proof.
  induction n as [|n IH]; intros X Y H.
  - apply VN_0inv in H. subst. constructor.
  - replace (2 * S n) with (S (S (2 * n))) in H by lia.
    apply VN_Sinv in H. destruct H as [X1 [H1 H]]. apply VN_Sinv in H. destruct H as [X2 [H2 H]].
    econstructor; [exact (r4 _ _ _ H1 H2) | apply IH, H].
Qed.

Lemma vn_o_even k X Y : VisitN k X Y -> VisitN (2 * k) (cO *> X) (cO *> Y).
Proof.
  intro H. induction H as [X | n X X1 Y H1 H IH]; [constructor|].
  replace (2 * S n) with (S (S (2 * n))) by lia.
  econstructor; [apply v_o|]. econstructor; [apply (r3 _ _ H1) | exact IH].
Qed.

Lemma vn_i_even k X Y : VisitN k X Y -> VisitN (2 * k) (cI *> X) (cI *> Y).
Proof.
  intro H. induction H as [X | n X X1 Y H1 H IH]; [constructor|].
  replace (2 * S n) with (S (S (2 * n))) by lia.
  econstructor; [apply (r3 _ _ H1)|]. econstructor; [apply v_o | exact IH].
Qed.

Lemma vn_o_odd k X Y : VisitN k X Y -> VisitN (S (2 * k)) (cO *> X) (cI *> Y).
Proof. intro H. eapply VN_snoc; [apply vn_o_even, H | apply v_o]. Qed.

Lemma vn_i_odd k X Y : VisitN (S k) X Y -> VisitN (S (2 * k)) (cI *> X) (cO *> Y).
Proof.
  intro H. apply VN_Sinv in H. destruct H as [X1 [H1 H]].
  econstructor; [apply (r3 _ _ H1) | apply vn_o_even, H].
Qed.

(* Blank tape counts in binary. *)

Lemma v_blank : Visit blank (cO *> blank).
Proof.
  pose proof (r2 blank) as H.
  replace ([S0; S0; S0] *> blank) with blank in H
    by (cbn [Str_app]; rewrite !blank_cons; reflexivity).
  replace ([S0; S1; S1] *> blank) with (cO *> blank) in H
    by (cbn [Str_app]; rewrite !blank_cons; reflexivity).
  exact H.
Qed.

Lemma v_succ p : Visit (enc (bitsP p) blank) (enc (bitsP (Pos.succ p)) blank).
Proof.
  induction p as [p IH | p IH |]; cbn [Pos.succ bitsP enc cells].
  - exact (r3 _ _ IH).
  - exact (v_o _).
  - exact v_blank.
Qed.

Lemma vn_bits n : forall a : Z, (1 <= a)%Z ->
  VisitN n (enc (bitsZ a) blank) (enc (bitsZ (a + Z.of_nat n)) blank).
Proof.
  induction n as [|n IH]; intros a Ha.
  - replace (a + Z.of_nat 0)%Z with a by lia. constructor.
  - replace (a + Z.of_nat (S n))%Z with ((a + 1) + Z.of_nat n)%Z by lia.
    econstructor; [| apply IH; lia].
    destruct a as [|p|p]; try lia.
    replace (Z.pos p + 1)%Z with (Z.pos (Pos.succ p)) by lia.
    apply v_succ.
Qed.

(* T represents X: a doubler stands in front of a tape that still owes one visit. *)
Inductive Rep : list Letter -> side -> Prop :=
| Rep_nil : Rep [] blank
| Rep_o t X : Rep t X -> Rep (Lo :: t) (cO *> X)
| Rep_i t X : Rep t X -> Rep (Li :: t) (cI *> X)
| Rep_d t X Y : Visit X Y -> Rep t Y -> Rep (Ld :: t) (cD *> X).

Lemma Rep_inv_nil X : Rep [] X -> X = blank.
Proof. intro H. inversion H; subst. reflexivity. Qed.

Lemma Rep_inv_o t X : Rep (Lo :: t) X -> exists X0, X = cO *> X0 /\ Rep t X0.
Proof. intro H. inversion H; subst. eauto. Qed.

Lemma Rep_inv_i t X : Rep (Li :: t) X -> exists X0, X = cI *> X0 /\ Rep t X0.
Proof. intro H. inversion H; subst. eauto. Qed.

Lemma Rep_inv_d t X : Rep (Ld :: t) X -> exists X0 Y0, X = cD *> X0 /\ Visit X0 Y0 /\ Rep t Y0.
Proof. intro H. inversion H; subst. eauto. Qed.

Lemma Rep_bitsP p : Rep (bitsP p) (enc (bitsP p) blank).
Proof. induction p; cbn [bitsP enc cells]; constructor; auto. Qed.

Lemma Rep_bits a : Rep (bitsZ a) (enc (bitsZ a) blank).
Proof. destruct a; cbn [bitsZ enc]; try constructor; apply Rep_bitsP. Qed.

(* The visit lemma. *)
Lemma visit_main T : forall (a : Z) X, Rep T X -> legal a T ->
  exists H Lt R', Visit ([S0; S0; S1] *> X) (cO *> H) /\ Visit H Lt /\
    Visit ([S1; S1; S0] *> X) (cD *> Lt) /\
    VisitN (Z.to_nat (a - 3)) Lt R' /\ Rep (paint a T ++ bitsZ (lastA a T)) R'.
Proof.
  induction T as [|t T IH]; intros a X HR Hs.
  - apply Rep_inv_nil in HR. subst X. cbn [legal] in Hs.
    exists (cO *> blank), (cI *> blank), (enc (bitsZ a) blank).
    split; [|split; [|split; [|split]]].
    + pose proof (r3 _ _ v_blank) as H.
      replace (cI *> blank) with ([S0; S0; S1] *> blank) in H
        by (cbn [Str_app]; rewrite !blank_cons; reflexivity).
      exact H.
    + apply v_o.
    + pose proof (r4 _ _ _ v_blank (v_o blank)) as H.
      replace (cD *> blank) with ([S1; S1; S0] *> blank) in H
        by (cbn [Str_app]; rewrite !blank_cons; reflexivity).
      exact H.
    + pose proof (vn_bits (Z.to_nat (a - 3)) 3 ltac:(lia)) as H.
      replace (3 + Z.of_nat (Z.to_nat (a - 3)))%Z with a in H by lia.
      exact H.
    + apply Rep_bits.
  - cbn [legal] in Hs. destruct Hs as [Ha Hs]. destruct t; cbn [okc] in Ha.
    + destruct (Rep_inv_d _ _ HR) as [X0 [Y0 [-> [HV HR']]]].
      destruct (IH _ _ HR' Hs) as [H0 [L0 [R0 [I1 [I2 [I3 [I4 I5]]]]]]].
      cbn [carry] in I4.
      replace (Z.to_nat (2 * a - 2 - 3)) with (2 * Z.to_nat (a - 3) + 1) in I4 by lia.
      apply VN_split in I4. destruct I4 as [M [I4 I6]]. apply VN_1inv in I6.
      exists ([S1; S1; S0] *> Y0), (cD *> L0), (cD *> M).
      split; [|split; [|split; [|split]]].
      * exact (r6 _ _ HV).
      * exact I3.
      * exact (r7 _ _ _ HV I3).
      * apply vn_dbl, I4.
      * cbn [paint mark lastA app]. apply (Rep_d _ _ _ I6 I5).
    + destruct (Rep_inv_o _ _ HR) as [X0 [-> HR']].
      destruct (IH _ _ HR' Hs) as [H0 [L0 [R0 [I1 [I2 [I3 [I4 I5]]]]]]].
      cbn [carry] in I4.
      replace (Z.to_nat (2 * a - 3)) with (2 + (2 * Z.to_nat (a - 3) + 1)) in I4 by lia.
      apply VN_split in I4. destruct I4 as [M2 [J I4]].
      apply VN_split in I4. destruct I4 as [M [I4 I6]]. apply VN_1inv in I6.
      apply VN_Sinv in J. destruct J as [M1 [J1 J]]. apply VN_1inv in J.
      exists (cD *> L0), (cD *> M2), (cD *> M).
      split; [|split; [|split; [|split]]].
      * exact (r3 _ _ I3).
      * exact (r4 _ _ _ J1 J).
      * exact (r4 _ _ _ I3 (r4 _ _ _ J1 J)).
      * apply vn_dbl, I4.
      * cbn [paint mark lastA app]. apply (Rep_d _ _ _ I6 I5).
    + destruct (Rep_inv_i _ _ HR) as [X0 [-> HR']].
      destruct (IH _ _ HR' Hs) as [H0 [L0 [R0 [I1 [I2 [I3 [I4 I5]]]]]]].
      cbn [carry] in I4.
      pose proof (r1 ([S1] *> X0)) as W1.
      assert (K : VisitN (S (Z.to_nat ((a - 1) / 2 - 3))) H0 R0) by (econstructor; eauto).
      destruct (odd_cases a) as [[Ho Ea] | [Ho Ea]].
      * exists ([S0; S0; S0] *> X0), ([S0; S1; S1] *> X0), (cO *> R0).
        split; [|split; [|split; [|split]]].
        -- exact (r3 _ _ (r1 ([S0] *> X0))).
        -- exact (r2 X0).
        -- exact (r4 _ _ _ (r1 ([S0] *> X0)) (r2 X0)).
        -- replace (Z.to_nat (a - 3)) with (S (S (2 * S (Z.to_nat ((a - 1) / 2 - 3))))) by lia.
           econstructor; [exact W1|]. econstructor; [exact I1|]. apply vn_o_even, K.
        -- cbn [paint mark lastA app]. rewrite Ho. apply (Rep_o _ _ I5).
      * exists ([S0; S0; S0] *> X0), ([S0; S1; S1] *> X0), (cI *> R0).
        split; [|split; [|split; [|split]]].
        -- exact (r3 _ _ (r1 ([S0] *> X0))).
        -- exact (r2 X0).
        -- exact (r4 _ _ _ (r1 ([S0] *> X0)) (r2 X0)).
        -- replace (Z.to_nat (a - 3)) with (S (S (S (2 * S (Z.to_nat ((a - 1) / 2 - 3)))))) by lia.
           econstructor; [exact W1|]. econstructor; [exact I1|]. apply vn_o_odd, K.
        -- cbn [paint mark lastA app]. rewrite Ho. apply (Rep_i _ _ I5).
Qed.

(* p visits of a plain word. *)
Lemma padv_ok w : forall p : Z, (0 <= p)%Z ->
  exists Y, VisitN (Z.to_nat p) (enc w blank) Y /\ Rep (padv p w) Y.
Proof.
  induction w as [|t w IH]; intros p Hp.
  - exists (enc (bitsZ (p + 1)) blank). split; [|apply Rep_bits].
    pose proof (vn_bits (Z.to_nat p) 1 ltac:(lia)) as H.
    replace (1 + Z.of_nat (Z.to_nat p))%Z with (p + 1)%Z in H by lia.
    exact H.
  - destruct t; cbn [padv enc cells].
    + destruct (IH (2 * p + 1)%Z ltac:(lia)) as [Y [H1 H2]].
      replace (Z.to_nat (2 * p + 1)) with (2 * Z.to_nat p + 1) in H1 by lia.
      apply VN_split in H1. destruct H1 as [M [H1 H3]]. apply VN_1inv in H3.
      exists (cD *> M). split; [apply vn_dbl, H1 | apply (Rep_d _ _ _ H3 H2)].
    + destruct (IH (p / 2)%Z ltac:(lia)) as [Y [H1 H2]].
      destruct (odd_cases p) as [[Ho Ea] | [Ho Ea]]; rewrite Ho.
      * exists (cI *> Y). split; [|apply (Rep_i _ _ H2)].
        replace (Z.to_nat p) with (S (2 * Z.to_nat (p / 2))) by lia. apply vn_o_odd, H1.
      * exists (cO *> Y). split; [|apply (Rep_o _ _ H2)].
        replace (Z.to_nat p) with (2 * Z.to_nat (p / 2)) by lia. apply vn_o_even, H1.
    + destruct (IH ((p + 1) / 2)%Z ltac:(lia)) as [Y [H1 H2]].
      destruct (odd_cases p) as [[Ho Ea] | [Ho Ea]]; rewrite Ho.
      * exists (cO *> Y). split; [|apply (Rep_o _ _ H2)].
        replace (Z.to_nat p) with (S (2 * Z.to_nat (p / 2))) by lia. apply vn_i_odd.
        replace (S (Z.to_nat (p / 2))) with (Z.to_nat ((p + 1) / 2)) by lia. exact H1.
      * exists (cI *> Y). split; [|apply (Rep_i _ _ H2)].
        replace (Z.to_nat p) with (2 * Z.to_nat ((p + 1) / 2)) by lia. apply vn_i_even, H1.
Qed.

(* Soundness of the evaluator on a chain of tapes *)

Record Chain (N1 N2 : N) (T : N -> side) : Prop := {
  c_lo : forall k, (k < N1)%N -> Visit (T k) (T (k + 1)%N);
  c_mid : (0 < N1)%N -> Visit ([S1; S1; S0] *> T N1) (cD *> T (N1 + 1)%N);
  c_hi : forall k, (N1 < k)%N -> (k < N1 + 1 + N2)%N -> Visit (T k) (T (k + 1)%N)
}.

Section Eval.

Variables N1 N2 : N.
Variable T : N -> side.
Hypothesis HT : Chain N1 N2 T.

Lemma chain_run n : forall k, ((k + n <= N1) \/ (N1 < k /\ k + n <= N1 + 1 + N2))%N ->
  VisitN (N.to_nat n) (T k) (T (k + n)%N).
Proof.
  induction n as [|n IH] using N.peano_ind; intros k Hc.
  - rewrite N.add_0_r. constructor.
  - rewrite N2Nat.inj_succ. replace (k + N.succ n)%N with ((k + 1) + n)%N by lia.
    econstructor; [| apply IH; lia].
    destruct Hc as [Hc | [Hc1 Hc2]]; [apply (c_lo _ _ _ HT); lia | apply (c_hi _ _ _ HT); lia].
Qed.

Lemma ev_step_sound rec :
  (forall n c k c' k', rec n c k = Some (c', k') ->
     VisitN (N.to_nat n) (c *> T k) (c' *> T k')) ->
  forall n c k c' k', ev_step N1 N2 rec n c k = Some (c', k') ->
     VisitN (N.to_nat n) (c *> T k) (c' *> T k').
Proof.
  intros Hrec n c k c' k' H. unfold ev_step in H.
  destruct (N.eqb_spec n 0) as [->|Hn].
  { inversion H; subst. constructor. }
  assert (En : N.to_nat n = S (N.to_nat (n - 1))) by lia.
  destruct (isnil c) eqn:Enil.
  { destruct c; [|discriminate].
    destruct ((k + n <=? N1) || ((N1 <? k) && (k + n <=? N1 + 1 + N2)))%N eqn:E; [|discriminate].
    inversion H; subst. cbn [Str_app]. apply chain_run.
    apply orb_prop in E. destruct E as [E|E]; [left; apply N.leb_le, E|right].
    apply andb_prop in E. destruct E as [E1 E2]. apply N.ltb_lt in E1. apply N.leb_le in E2. auto. }
  destruct (is110 c) eqn:E110.
  { apply is110_ok in E110. subst c.
    destruct ((k =? N1) && (0 <? N1))%N eqn:E; [|discriminate].
    apply andb_prop in E. destruct E as [E1 E2]. apply N.eqb_eq in E1. apply N.ltb_lt in E2. subst k.
    rewrite En. econstructor; [apply (c_mid _ _ _ HT E2) | apply (Hrec _ _ _ _ _ H)]. }
  destruct (strip cD c) as [r|] eqn:P1.
  { apply strip_ok in P1. subst c.
    destruct (rec (2 * n)%N r k) as [[r' k'']|] eqn:E; [|discriminate].
    inversion H; subst. apply Hrec in E.
    replace (N.to_nat (2 * n)) with (2 * N.to_nat n) in E by lia.
    exact (vn_dbl _ _ _ E). }
  destruct (strip [S1; S1; S0; S1; S1; S0; S0] c) as [r|] eqn:P2.
  { apply strip_ok in P2. subst c.
    destruct (rec 1%N r k) as [[s1 k1]|] eqn:E1; [|discriminate].
    destruct (rec 1%N ([S1; S1; S0] ++ s1) k1) as [[s2 k2]|] eqn:E2; [|discriminate].
    apply Hrec in E1. apply Hrec in E2. apply Hrec in H.
    apply VN_1inv in E1. apply VN_1inv in E2.
    rewrite En. econstructor; [exact (r7 _ _ _ E1 E2) | exact H]. }
  destruct (strip cO c) as [r|] eqn:P3.
  { apply strip_ok in P3. subst c.
    destruct (rec (n / 2)%N r k) as [[r' k'']|] eqn:E; [|discriminate].
    apply Hrec in E.
    destruct (N.eqb_spec (n mod 2) 1) as [Em|Em]; inversion H; subst.
    - replace (N.to_nat n) with (S (2 * N.to_nat (n / 2))) by lia. exact (vn_o_odd _ _ _ E).
    - replace (N.to_nat n) with (2 * N.to_nat (n / 2)) by lia. exact (vn_o_even _ _ _ E). }
  destruct (strip [S0; S1] c) as [r|] eqn:P4.
  { apply strip_ok in P4. subst c. apply Hrec in H.
    rewrite En. econstructor; [exact (r1 _) | exact H]. }
  destruct (strip [S0; S0; S0] c) as [r|] eqn:P5.
  { apply strip_ok in P5. subst c. apply Hrec in H.
    rewrite En. econstructor; [exact (r2 _) | exact H]. }
  destruct (strip cI c) as [r|] eqn:P6.
  { apply strip_ok in P6. subst c.
    destruct (rec ((n + 1) / 2)%N r k) as [[r' k'']|] eqn:E; [|discriminate].
    apply Hrec in E.
    destruct (N.eqb_spec (n mod 2) 1) as [Em|Em]; inversion H; subst.
    - replace (N.to_nat n) with (S (2 * N.to_nat (n / 2))) by lia. apply vn_i_odd.
      replace (S (N.to_nat (n / 2))) with (N.to_nat ((n + 1) / 2)) by lia. exact E.
    - replace (N.to_nat n) with (2 * N.to_nat ((n + 1) / 2)) by lia. exact (vn_i_even _ _ _ E). }
  destruct (strip cP c) as [r|] eqn:P7.
  { apply strip_ok in P7. subst c.
    destruct (rec 1%N r k) as [[s1 k1]|] eqn:E1; [|discriminate].
    apply Hrec in E1. apply Hrec in H. apply VN_1inv in E1.
    rewrite En. econstructor; [exact (r5 _ _ E1) | exact H]. }
  destruct (strip [S0; S0; S1; S1; S1; S0; S0] c) as [r|] eqn:P8; [|discriminate].
  apply strip_ok in P8. subst c.
  destruct (rec 1%N r k) as [[s1 k1]|] eqn:E1; [|discriminate].
  apply Hrec in E1. apply Hrec in H. apply VN_1inv in E1.
  rewrite En. econstructor; [exact (r6 _ _ E1) | exact H].
Qed.

Lemma ev_sound fuel : forall n c k c' k', ev N1 N2 fuel n c k = Some (c', k') ->
  VisitN (N.to_nat n) (c *> T k) (c' *> T k').
Proof.
  induction fuel as [|fuel IH]; intros n c k c' k' H; cbn [ev] in H; [discriminate|].
  exact (ev_step_sound _ IH _ _ _ _ _ H).
Qed.

Lemma visit_rep m : forall X Y, Visit X Y -> Visit (repP m X) (repP' m Y).
Proof. induction m as [|m IH]; intros X Y H; cbn [repP repP']; [exact H | exact (r5 _ _ (IH _ _ H))]. Qed.

Lemma reach_evR m x y : evR N1 N2 x = Some y ->
  top (repP m (fst x *> T (snd x))) -[tm]->+ top (repP m (fst y *> T (snd y))).
Proof.
  unfold evR. destruct (ev N1 N2 1000 1 (fst x) (snd x)) as [z|] eqn:E; [|discriminate].
  intro H. inversion H; subst. cbn [fst snd].
  destruct z as [c' k']. apply ev_sound in E. apply VN_1inv in E. cbn [fst snd].
  pose proof (round_top _ _ (visit_rep m _ _ E)) as R.
  rewrite cons_rep in R. exact R.
Qed.

Lemma reach_evRn m : forall j x z, evRn N1 N2 (S j) x = Some z ->
  top (repP m (fst x *> T (snd x))) -[tm]->+ top (repP m (fst z *> T (snd z))).
Proof.
  induction j as [|j IH]; intros x z H; cbn [evRn] in H;
    destruct (evR N1 N2 x) as [y|] eqn:E; try discriminate.
  - inversion H; subst. apply reach_evR, E.
  - eapply progress_trans; [apply reach_evR, E | apply IH, H].
Qed.

End Eval.

(* Four rounds *)

Definition Epoch (N1 N2 : N) (B0 B1 : side) : Prop :=
  exists X Lt, VisitN (N.to_nat N1) B0 X /\ Visit ([S1; S1; S0] *> X) (cD *> Lt) /\
    VisitN (N.to_nat N2) Lt B1.

Lemma epoch N1 N2 (F0 : list Sym) :
  evRn N1 N2 4 (F0, 0%N) = Some (cP ++ F0, (N1 + 1 + N2)%N) ->
  forall m B0 B1, Epoch N1 N2 B0 B1 ->
  top (repP m (F0 *> B0)) -[tm]->+ top (repP (S m) (F0 *> B1)).
Proof.
  intros Hrun m B0 B1 [X [Lt [E1 [E2 E3]]]].
  apply VN_seq in E1. destruct E1 as [f1 [F10 [F1n F1s]]].
  apply VN_seq in E3. destruct E3 as [f2 [F20 [F2n F2s]]].
  set (T := fun k : N => if (k <=? N1)%N then f1 (N.to_nat k) else f2 (N.to_nat (k - (N1 + 1)))).
  assert (HT : Chain N1 N2 T).
  { constructor.
    - intros k Hk. unfold T.
      destruct (N.leb_spec k N1); [|lia]. destruct (N.leb_spec (k + 1) N1); [|lia].
      replace (N.to_nat (k + 1)) with (S (N.to_nat k)) by lia. apply F1s. lia.
    - intros _. unfold T.
      destruct (N.leb_spec N1 N1); [|lia]. destruct (N.leb_spec (N1 + 1) N1); [lia|].
      replace (N.to_nat (N1 + 1 - (N1 + 1))) with 0 by lia. rewrite F1n, F20. exact E2.
    - intros k Hk1 Hk2. unfold T.
      destruct (N.leb_spec k N1); [lia|]. destruct (N.leb_spec (k + 1) N1); [lia|].
      replace (N.to_nat (k + 1 - (N1 + 1))) with (S (N.to_nat (k - (N1 + 1)))) by lia.
      apply F2s. lia. }
  pose proof (reach_evRn N1 N2 T HT m 3 _ _ Hrun) as R. cbn [fst snd] in R.
  assert (T0 : T 0%N = B0).
  { unfold T. destruct (N.leb_spec 0 N1); [|lia]. exact F10. }
  assert (Tend : T (N1 + 1 + N2)%N = B1).
  { unfold T. destruct (N.leb_spec (N1 + 1 + N2) N1); [lia|].
    replace (N1 + 1 + N2 - (N1 + 1))%N with N2 by lia. exact F2n. }
  rewrite T0, Tend, Str_app_assoc, repP_shift in R. exact R.
Qed.

(* After a front consumes N1 ordinary visits, the marked visit on 110
   produces D. Of the a-3 visits after it, leave N1 for the next epoch. *)
Lemma forever N1 N2 F0 (a : Z) m0 B0 :
  evRn N1 N2 4 (F0, 0%N) = Some (cP ++ F0, (N1 + 1 + N2)%N) ->
  Z.to_nat (a-3) = N.to_nat N2 + N.to_nat N1 ->
  c0 -[tm]->* top (repP m0 (F0 *> B0)) ->
  (exists X T, VisitN (N.to_nat N1) B0 X /\ Rep T X /\ Safe a T) ->
  ~halts tm c0.
Proof.
  intros Hrun E Hstart [X0 [T0 H0]].
  eapply multistep_nonhalt; [exact Hstart|].
  apply progress_nonhalt with (P := fun c => exists m B T X,
    c = top (repP m (F0 *> B)) /\ VisitN (N.to_nat N1) B X /\ Rep T X /\ Safe a T).
  - intros c [m [B [T [X [-> [HV [HR HG]]]]]]].
    destruct (safe_step a T HG) as [Hs HG'].
    destruct (visit_main T a X HR Hs) as [H [Lt [R' [_ [_ [I3 [I4 I5]]]]]]].
    rewrite E in I4. apply VN_split in I4. destruct I4 as [B1 [I4 I6]].
    exists (top (repP (S m) (F0 *> B1))). split.
    + exists (S m), B1, (paint a T ++ bitsZ (lastA a T)), R'. split; [reflexivity|]. split; [exact I6|]. eauto.
    + apply (epoch N1 N2 F0 Hrun). exists X, Lt. auto.
  - exists m0, B0, T0, X0. auto.
Qed.

Definition G := [S0; S0; S1; S1; S1; S0; S0].
Lemma short_front : evRn 1 0 4 (G, 0%N) = Some (cP ++ G, 2%N).
Proof. vm_compute. reflexivity. Qed.

Lemma small_nonhalt :
  c0 -[tm]->* top (G *> cI *> blank) -> ~halts tm c0.
Proof.
  intro H0.
  apply (forever 1 0 G 4%Z 0 (cI *> blank) short_front eq_refl); [exact H0|].
  exists (cO *> cO *> blank), [Lo;Lo]. split.
  - apply VN_one, r3, v_blank.
  - split; [repeat constructor|exact short_ok].
Qed.

Lemma chain_blank : Chain 0 0 (fun _ => blank).
Proof. constructor; intros; lia. Qed.

Hypothesis hstart : c0 -[tm]->* top ([S0; S0; S1; S1; S1] *> blank).

Lemma base_reach : c0 -[tm]->* top (repP 11 (Fc *> enc W12 blank)).
Proof.
  eapply evstep_trans; [exact hstart|].
  apply progress_evstep.
  pose proof (reach_evRn 0 0 (fun _ => blank) chain_blank 0 43 _ _ base_run) as R.
  cbn [fst snd repP] in R.
  replace (base_in *> blank) with ([S0; S0; S1; S1; S1] *> blank) in R
    by (unfold base_in; rewrite Str_app_assoc, rep0_blank; reflexivity).
  replace (base_out *> blank) with (repP 11 (Fc *> enc W12 blank)) in R.
  - exact R.
  - rewrite enc_encl. unfold base_out. rewrite Str_app_assoc, rep0_blank. reflexivity.
Qed.

Lemma large_nonhalt : ~halts tm c0.
Proof.
  apply (forever 2047 253952 Fc 256002%Z 11 (enc W12 blank) front_run);
    [lia|exact base_reach|].
  destruct (padv_ok W12 2047%Z ltac:(lia)) as [Y [HV HR]].
  exists Y, T12. split; [exact HV|]. split; [exact HR|exact long_ok].
Qed.
End Visits.

(* Instantiate the seven rules, round and blank entry on the actual tables. *)
Local Open Scope sym_scope.

Ltac use_visit H := eapply evstep_trans; [apply progress_evstep; apply H|].

Ltac short_machine t :=
  apply (small_nonhalt t
    (fun X Y => forall l, l {{B}}> X -[t]->+ l <{{C}} Y)
    (fun X => const 0 <* [1;1;1] {{B}}> X));
  [ intros X l; execute
  | intros X l; execute
  | intros X Y H l; start_progress; use_visit H; execute
  | intros X Y Z H K l; start_progress; use_visit H; execute; use_visit K; execute
  | intros X Y H l; start_progress; use_visit H; execute
  | intros X Y H l; start_progress; use_visit H; execute
  | intros X Y Z H K l; start_progress; use_visit H;
    mid (l << 0 << 1 << 1 << 1 {{B}}> 1 >> 1 >> 0 >> Y);
    [execute|use_visit K; execute]
  | intros X Y H; eapply progress_evstep_trans; [apply H|]; execute
  | solve_init ].

Ltac left_visit X q r w H :=
  eapply evstep_trans with (c' := X <{{q}} w *> r); [execute|];
  eapply evstep_trans; [apply H|].

Ltac long_machine t q :=
  apply (large_nonhalt t
    (fun X Y => forall r, X <{{q}} r -[t]->* Y {{B}}> r)
    (fun X => X <{{q}} [1;1;1] *> blank));
  [ intros X r; execute
  | intros X r; execute
  | intros X Y H r; left_visit X q r [1;1;0;1] H; execute
  | intros X Y Z H K r; left_visit X q r [1;1;0;0] H;
    left_visit Y q r [1;1;1;0] K; execute
  | intros X Y H r; left_visit X q r [1;1;1;0;1] H; execute
  | intros X Y H r; left_visit X q r [1;1;0;1;1;0;1] H; execute
  | intros X Y Z H K r; left_visit X q r [1;1;0;1;1;0;0] H;
    eapply evstep_trans with (c' := ([1;1;0] *> Y) <{{q}} [1;1;1;0] *> r);
    [destruct Y as [y Y]; destruct y; execute | eapply evstep_trans; [apply K|]; execute]
  | intros X Y H; eapply evstep_progress_trans; [apply H|]; start_progress
  | solve_init ].

Module TM1.
Definition tm := Eval compute in (TM_from_str "1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_0LD0RE").
Theorem nonhalt: ~halts tm c0.
Proof. short_machine tm. Qed.
End TM1.

Module TM2.
Definition tm := Eval compute in (TM_from_str "1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_1RB0RE").
Theorem nonhalt: ~halts tm c0.
Proof. short_machine tm. Qed.
End TM2.

Module TM3.
Definition tm := Eval compute in (TM_from_str "1RB---_0LC0RB_1RA1LD_1LE1LF_1LB0LF_0RC0LA").
Theorem nonhalt: ~halts tm c0.
Proof. long_machine tm E. Qed.
End TM3.

Module TM4.
Definition tm := Eval compute in (TM_from_str "1RB---_0LC0RB_1RA1LD_0RD1LE_1LF0LA_1LB0LE").
Theorem nonhalt: ~halts tm c0.
Proof. long_machine tm F. Qed.
End TM4.
