(** * The bounds of logarithms that FibStack3Read.v needs, computed on machine words *)
From BusyCoq Require Import FibBig FibStack3 GoldenLog FibStack3Read.
From Coq Require Import ZArith Lia List Bool.
Import ListNotations.
Open Scope Z_scope.
Open Scope list_scope.

(* bounds of 2^n log_φ z by repeated squaring, for z 2^Q between lo and hi and 2^Q / φ between i1 and i2 *)
Fixpoint lg n Q i1 i2 lo hi : option (Z*Z) :=
  let b := (bp2 Q + i2 <=? lo)%B in
  let l := if b then bsr Q (lo * i1)%B else lo in
  let h := if b then (bsr Q (hi * i2) + $1)%B else hi in
  let r := if b then 1 else 0 in
  match n with
  | 0%nat => if ((bp2 Q <=? l) && (h <=? bp2 (Q+1)))%B then Some (r, r+2) else None
  | S n' => match lg n' (Q-1) (bsr 1 i1) (bsr 1 i2 + $1)%B (bsr (Q+1) (l*l))%B (bsr (Q+1) (h*h) + $1)%B with
    | Some (a,b) => let r := if r =? 0 then 0 else Z.shiftl 1 (Z.of_nat n) in Some (r+a, r+b) | None => None end
  end%bool.
Section Lg.
Variables (Q i1 i2 : Z) (A B : Zφ).
Hypothesis (HQ : 0 <= Q) (I1 : 0 <= i1) (I2 : 0 <= i2) (NA : nn A) (NB : nn B)
  (F1 : (#i1 * φ <= #(2^Q))%O) (F2 : (#(2^Q) <= #i2 * φ)%O).
Lemma norm_lo lo : 0 <= lo -> (#lo * B <= A * #(2^Q))%O -> (#(Z.shiftr (lo*i1) Q) * (B * φ) <= A * #(2^Q))%O.
Proof.
  intros H G. pose proof (shr_0 (lo*i1) Q ltac:(nia)). apply (can_ofz (2^Q)); [lia|].
  apply (ole_trans _ (#(lo * i1) * (B * φ))%O).
  - replace (#(Z.shiftr (lo*i1) Q) * (B*φ) * #(2^Q))%O with (#(Z.shiftr (lo*i1) Q * 2^Q) * (B*φ))%O by (rewrite
    ofz_mul; ring).
    apply ole_mul; [nn; nia|nn|apply ole_ofz, shr_lo; lia|apply ole_refl].
  - rewrite ofz_mul. replace (#lo * #i1 * (B * φ))%O with (#lo * B * (#i1 * φ))%O by ring.
    apply ole_mul; [nn|nn|exact G|exact F1].
Qed.
Lemma norm_hi hi : 0 <= hi -> (A * #(2^Q) <= #hi * B)%O -> (A * #(2^Q) <= #(Z.shiftr (hi*i2) Q + 1) * (B * φ))%O.
Proof.
  intros H G. pose proof (shr_0 (hi*i2) Q ltac:(nia)). apply (can_ofz (2^Q)); [lia|].
  apply (ole_trans _ (#(hi * i2) * (B * φ))%O).
  - rewrite ofz_mul. replace (#hi * #i2 * (B * φ))%O with (#hi * B * (#i2 * φ))%O by ring.
    apply ole_mul; [nn|nn|exact G|exact F2].
  - replace (#(Z.shiftr (hi*i2) Q + 1) * (B*φ) * #(2^Q))%O with (#((Z.shiftr (hi*i2) Q + 1) * 2^Q) * (B*φ))%O by
    (rewrite ofz_mul; ring).
    apply ole_mul; [nn; nia|nn|apply ole_ofz, shr_hi; lia|apply ole_refl].
Qed.
End Lg.
Lemma pow_S Q : 1 <= Q -> 2^Q * 2^Q = 2^(Q+1) * 2^(Q-1) /\ 2^Q = 2 * 2^(Q-1).
Proof. intro H. rewrite <-!Z.pow_add_r by lia. split; [f_equal; lia|]. rewrite <-(Z.pow_succ_r 2 (Q-1)) by lia.
  f_equal; lia. Qed.
Lemma sq_lo Q A B lo : 1 <= Q -> 0 <= lo -> nn A -> nn B -> (#lo * B <= A * #(2^Q))%O ->
  (#(Z.shiftr (lo*lo) (Q+1)) * (B*B) <= A*A * #(2^(Q-1)))%O.
Proof.
  intros HQ H NA NB G. destruct (pow_S Q HQ) as [E _]. pose proof (shr_0 (lo*lo) (Q+1) ltac:(nia)).
  apply (can_ofz (2^(Q+1))); [lia|].
  apply (ole_trans _ (#(lo*lo) * (B*B))%O).
  - replace (#(Z.shiftr (lo*lo) (Q+1)) * (B*B) * #(2^(Q+1)))%O with (#(Z.shiftr (lo*lo) (Q+1) * 2^(Q+1)) * (B*B))%O by
    (rewrite ofz_mul; ring).
    apply ole_mul; [nn; nia|nn|apply ole_ofz, shr_lo; lia|apply ole_refl].
  - replace (#(lo*lo) * (B*B))%O with (#lo * B * (#lo * B))%O by (rewrite ofz_mul; ring).
    replace (A*A * #(2^(Q-1)) * #(2^(Q+1)))%O with (A * #(2^Q) * (A * #(2^Q)))%O
      by (transitivity (A*A*#(2^Q*2^Q))%O; [rewrite ofz_mul; ring|rewrite E, ofz_mul; ring]).
    apply ole_mul; nn.
Qed.
Lemma sq_hi Q A B hi : 1 <= Q -> 0 <= hi -> nn A -> nn B -> (A * #(2^Q) <= #hi * B)%O ->
  (A*A * #(2^(Q-1)) <= #(Z.shiftr (hi*hi) (Q+1) + 1) * (B*B))%O.
Proof.
  intros HQ H NA NB G. destruct (pow_S Q HQ) as [E _]. pose proof (shr_0 (hi*hi) (Q+1) ltac:(nia)).
  apply (can_ofz (2^(Q+1))); [lia|].
  apply (ole_trans _ (#(hi*hi) * (B*B))%O).
  - replace (#(hi*hi) * (B*B))%O with (#hi * B * (#hi * B))%O by (rewrite ofz_mul; ring).
    replace (A*A * #(2^(Q-1)) * #(2^(Q+1)))%O with (A * #(2^Q) * (A * #(2^Q)))%O
      by (transitivity (A*A*#(2^Q*2^Q))%O; [rewrite ofz_mul; ring|rewrite E, ofz_mul; ring]).
    apply ole_mul; nn.
  - replace (#(Z.shiftr (hi*hi) (Q+1) + 1) * (B*B) * #(2^(Q+1)))%O with (#((Z.shiftr (hi*hi) (Q+1) + 1) * 2^(Q+1)) *
    (B*B))%O by (rewrite ofz_mul; ring).
    apply ole_mul; [nn; nia|nn|apply ole_ofz, shr_hi; lia|apply ole_refl].
Qed.

Lemma pw_sq X k : pw (X*X) k = pw X (k+k).
Proof. rewrite pw_dist, pw_add. reflexivity. Qed.
Lemma lg_spec n : forall Q i1 i2 lo hi A B r1 r2, Z.of_nat n <= Q -> 0 <= val i1 -> 0 <= val i2 -> 0 <= val lo ->
  0 <= val hi ->
  nn A -> nn B -> (#(val i1) * φ <= #(2^Q))%O -> (#(2^Q) <= #(val i2) * φ)%O ->
  (#(val lo) * B <= A * #(2^Q))%O -> (A * #(2^Q) <= #(val hi) * B)%O ->
  lg n Q i1 i2 lo hi = Some (r1,r2) -> 0 <= r1 /\ 0 <= r2 /\ Lo (2^n) A B r1 /\ Hi (2^n) A B r2.
Proof.
  assert (K : forall Q i1 i2 lo hi A B (b:bool), 0 <= Q -> 0 <= val i1 -> 0 <= val i2 -> 0 <= val lo -> 0 <= val hi ->
    nn A -> nn B -> (#(val i1) * φ <= #(2^Q))%O -> (#(2^Q) <= #(val i2) * φ)%O ->
    (#(val lo) * B <= A * #(2^Q))%O -> (A * #(2^Q) <= #(val hi) * B)%O ->
    let l := val (if b then bsr Q (lo * i1)%B else lo) in let h := val (if b then bsr Q (hi * i2) + $1 else hi)%B in
    let B' := (B * pw φ (if b then 1 else 0))%O in
    0 <= l /\ 0 <= h /\ nn B' /\ (#l * B' <= A * #(2^Q))%O /\ (A * #(2^Q) <= #h * B')%O).
  { intros Q i1 i2 lo hi A B b HQ I1 I2 Hl Hh NA NB F1 F2 G1 G2. destruct b; cbn [pw]; vals.
    - replace (B * (φ * #1))%O with (B * φ)%O by ring. pose proof (shr_0 (val lo*val i1) Q ltac:(nia)).
      pose proof (shr_0 (val hi*val i2) Q ltac:(nia)).
      repeat split; [lia|lia|nn|apply norm_lo; assumption|apply norm_hi; assumption].
    - replace (B * #1)%O with B by ring. auto. }
  induction n as [|n IH]; intros Q i1 i2 lo hi A B r1 r2 HQ I1 I2 Hl Hh NA NB F1 F2 G1 G2 E;
    cbn [lg] in E; destruct (K Q i1 i2 lo hi A B (bp2 Q + i2 <=? lo)%B) as (L & H & N & K1 & K2); try assumption;
      try lia;
    set (b := (bp2 Q + i2 <=? lo)%B) in *; clearbody b;
    set (l := if b then _ else lo) in *; set (h := if b then _ else hi) in *; clearbody l h.
  - destruct (_ && _)%bool eqn:C in E; [|discriminate]. apply andb_prop in C as [C1 C2]. injection E as <- <-.
    vals. rewrite Z.leb_le, Z.shiftl_mul_pow2 in C1, C2 by lia. rewrite Z.pow_add_r in C2 by lia.
    split; [destruct b; lia|]. split; [destruct b; lia|]. unfold Lo, Hi. cbn [Nat.pow pw].
    split; apply (can_ofz (2^Q)); try lia.
    + eapply ole_trans; [|eapply ole_trans; [exact K1|] ].
      * replace (pw φ (Z.to_nat (if b then 1 else 0)) * (B * #1) * #(2^Q))%O with (#(2^Q) * (B * pw φ (if b then
        1 else 0)))%O by (destruct b; [change (Z.to_nat 1) with 1%nat|change (Z.to_nat 0) with 0%nat]; cbn [pw];
        ring).
        apply ole_mul; [nn|nn|apply ole_ofz; lia|apply ole_refl].
      * replace (A * #1 * #(2^Q))%O with (A * #(2^Q))%O by ring. apply ole_refl.
    + eapply ole_trans; [|eapply ole_trans; [exact K2|] ].
      * replace (A * #1 * #(2^Q))%O with (A * #(2^Q))%O by ring. apply ole_refl.
      * replace (pw φ (Z.to_nat ((if b then 1 else 0) + 2)) * (B * #1) * #(2^Q))%O with (φ * φ * #(2^Q) * (B * pw φ
        (if b then 1 else 0)))%O by (destruct b; [change (Z.to_nat (1+2)) with 3%nat|change (Z.to_nat (0+2)) with
        2%nat]; cbn [pw]; ring).
        apply ole_mul; [nn|nn| |apply ole_refl]. apply (ole_trans _ #(2 * 2^Q)); [apply ole_ofz; lia|]. rewrite ofz_mul.
        apply ole_mul; [nn|nn|exists 1%nat; split; cbn; lia|apply ole_refl].
  - destruct (lg n _ _ _ _ _) as [ [a c]|] eqn:E' in E; [|discriminate].
    set (t := if (if b then 1 else 0) =? 0 then 0 else Z.shiftl 1 (Z.of_nat (S n))) in E. injection E as <- <-.
    destruct (pow_S Q ltac:(lia)) as [_ P2].
    eapply (IH _ _ _ _ _ (A*A)%O (B * pw φ (if b then 1 else 0) * (B * pw φ (if b then 1 else 0)))%O) in
      E' as (P & P' & S1 & S2);
      rewrite ?badd_ok, ?bsr_ok in *; vals;
      [|lia|apply shr_0; lia|pose proof (shr_0 _ 1 I2); lia|apply shr_0; nia
       |pose proof (shr_0 _ (Q+1) (Z.square_nonneg (val h))); lia|nn|nn| | | |].
    + set (s := (if b then 1 else 0)%nat) in *.
      assert (Ht : 0 <= t /\ (Z.to_nat t = s * 2^(S n))%nat).
      { unfold t, s. destruct b; cbn [Z.eqb]; [|split; reflexivity]. rewrite Z.shiftl_mul_pow2 by lia.
        rewrite Nat.mul_1_l, Z.mul_1_l. split; [lia|]. apply Nat2Z.inj. rewrite Z2Nat.id by lia.
        now rewrite Nat2Z.inj_pow. }
      destruct Ht as [T0 T]. split; [lia|]. split; [lia|]. unfold Lo, Hi in *.
      rewrite !Z2Nat.inj_add, !pw_add, T by assumption.
      rewrite !pw_sq, !pw_dist, <-!pw_mul in S1, S2. replace (2^n + 2^n)%nat with (2^S n)%nat in * by (cbn; lia).
      split; [by_le S1|by_le S2].
    + apply (can_ofz 2); [lia|]. pose proof (shr_lo (val i1) 1 ltac:(lia)) as X. pose proof (shr_0 (val i1) 1 I1).
      apply (ole_trans _ (#(val i1) * φ)%O).
      * replace (#(Z.shiftr (val i1) 1) * φ * #2)%O with (#(Z.shiftr (val i1) 1 * 2^1) * φ)%O by (rewrite ofz_mul;
        change (2^1) with 2; ring).
        apply ole_mul; [nn|nn|apply ole_ofz; lia|apply ole_refl].
      * rewrite <-ofz_mul, Z.mul_comm, <-P2. exact F1.
    + apply (can_ofz 2); [lia|]. pose proof (shr_hi (val i2) 1 ltac:(lia)) as X. pose proof (shr_0 (val i2) 1 I2).
      apply (ole_trans _ (#(val i2) * φ)%O).
      * rewrite <-ofz_mul, Z.mul_comm, <-P2. exact F2.
      * replace (#(Z.shiftr (val i2) 1 + 1) * φ * #2)%O with (#((Z.shiftr (val i2) 1 + 1) * 2^1) * φ)%O by (rewrite
        ofz_mul; change (2^1) with 2; ring).
        apply ole_mul; [nn|nn|apply ole_ofz; lia|apply ole_refl].
    + apply sq_lo; try assumption; lia.
    + apply sq_hi; try assumption; lia.
Qed.

(** ** Computing the logarithms *)
Lemma nn_strict x y N : nn y -> (x * y)%O = #N -> 0 < N -> nn x.
Proof.
  intros Hy E HN. destruct (nn_total x) as [K|K]; [exact K|exfalso]. pose proof (nn_mul _ _ K Hy) as X.
  replace (-x*y)%O with (#(-N)) in X by (rewrite ofz_opp, <-E; ring). apply nn_ofz in X. lia.
Qed.
(* a bound for 2^Q / φ *)
Definition inv Q := (Z.sqrt (Z.shiftl 5 (2*Q)) - Z.shiftl 1 Q) / 2.
Definition inv_ok Q i := let a := bp2 Q in let b := (i + $1)%B in
  (($0 <=? i) && (i <=? a) && (b <=? a) && ($0 <? a*a - a*i - i*i) && ($0 <? b*b + a*b - a*a))%B.
Lemma inv_1 a i : 0 <= i <= a -> 0 < a*a - a*i - i*i -> (#i * φ <= #a)%O.
Proof. intros H N. apply (nn_strict _ (a-i,i) _ ltac:(apply co_nn; split; cbn; lia)) with (2:=N).
  unfold ofz, omul, osub, oadd, oopp. cbn [fst snd]. f_equal; ring. Qed.
Lemma inv_2 a b : 0 <= b <= a -> 0 < b*b + a*b - a*a -> (#a <= #b * φ)%O.
Proof. intros H N. apply (nn_strict _ (a-b,b) _ ltac:(apply co_nn; split; cbn; lia)) with (2:=N).
  unfold ofz, omul, osub, oadd, oopp. cbn [fst snd]. f_equal; ring. Qed.
Lemma s5_ge u t : 0 <= u -> 0 <= t -> 0 < 5*(u*u) - t*t -> (#t <= s5 * #u)%O.
Proof.
  intros Hu Ht N. apply (nn_strict _ (s5 * #u + #t)%O _ ltac:(apply nn_add;
    [apply nn_s5a, Hu|apply nn_ofz, Ht])) with (2:=N).
  unfold ofz, omul, osub, oadd, oopp, s5. cbn [fst snd]. f_equal; ring.
Qed.
Lemma s5_le u t : 0 <= u -> 0 <= t -> 0 < t*t - 5*(u*u) -> (s5 * #u <= #t)%O.
Proof.
  intros Hu Ht N. apply (nn_strict _ (s5 * #u + #t)%O _ ltac:(apply nn_add;
    [apply nn_s5a, Hu|apply nn_ofz, Ht])) with (2:=N).
  unfold ofz, omul, osub, oadd, oopp, s5. cbn [fst snd]. f_equal; ring.
Qed.
Definition isq (r:bool) := if r then s5 else #1.
Lemma nn_isq r u : 0 <= u -> nn (isq r * #u)%O.
Proof. intro H. destruct r; [now apply nn_s5a|]. replace (isq false * #u)%O with (#u) by (cbn [isq]; ring).
  now apply nn_ofz. Qed.
(* (√5) a / 2^s: approximations with Q bits *)
Definition start (r:bool) Q a s := Z.shiftr (if r then Z.sqrt (Z.shiftl (5*(a*a)) (2*Q)) else Z.shiftl a Q) s.
Definition st_ok (r:bool) Q a s l :=
  let u := bz (Z.shiftl a Q) in let t := bz (Z.shiftl l s) in let t' := bz (Z.shiftl (l+1) s) in
    (0 <=? l) && (0 <=? a) &&
  (if r then let v := ($5*(u*u))%B in (($0 <? v - t*t) && ($0 <? t'*t' - v))%B else ((t <=? u) && (u <=? t'))%B).
Lemma st_1 r Q a s l : 0 <= Q -> 0 <= s -> st_ok r Q a s l = true -> 0 <= l /\ 0 <= a /\
  (#l * #(2^s) <= isq r * #a * #(2^Q))%O /\ (isq r * #a * #(2^Q) <= #(l+1) * #(2^s))%O.
Proof.
  intros HQ Hs K. unfold st_ok in K. cbv zeta in K. vals. rewrite !Z.shiftl_mul_pow2 in K by assumption.
  rewrite !andb_true_iff, !Z.leb_le in K. destruct K as [ [K1 K2] K]. split; [exact K1|]. split; [exact K2|].
  pose proof (Z.pow_pos_nonneg 2 Q ltac:(lia) HQ). pose proof (Z.pow_pos_nonneg 2 s ltac:(lia) Hs).
  replace (isq r * #a * #(2^Q))%O with (isq r * #(a*2^Q))%O by (rewrite ofz_mul; ring). rewrite <-!ofz_mul.
  destruct r; cbn [isq].
  - rewrite andb_true_iff, !Z.ltb_lt in K. split; [apply s5_ge|apply s5_le]; try nia; apply K.
  - rewrite andb_true_iff, !Z.leb_le in K. replace (#1 * #(a*2^Q))%O with (#(a*2^Q)) by ring. rewrite !ole_ofz. exact K.
Qed.
(* 2^P times the logarithm of (√5) a, with n squarings; t bounds that of 2 *)
Definition lga P n (r:bool) a s (t:Z*Z) : option (Z*Z) := let Q := Z.of_nat n + 40 in let i := inv Q in let l :=
  start r Q a s in
  if (Z.of_nat n <=? P) && (0 <=? s) && inv_ok Q (bz i) && st_ok r Q a s l then
  match lg n Q (bz i) (bz (i+1)) (bz l) (bz (l+1)) with Some (r1,r2) => Some (Z.shiftl r1 (P - Z.of_nat n) + s * fst
    t, Z.shiftl r2 (P - Z.of_nat n) + s * snd t) | None => None end else None.
Lemma lga_ok P n r a s t r1 r2 : s = 0 \/ (0 <= fst t /\ 0 <= snd t /\ Lw P #2 (fst t) /\ Uw P #2 (snd t)) ->
  lga P n r a s t = Some (r1,r2) ->
  0 <= r1 /\ 0 <= r2 /\ Lw P (isq r * #a)%O r1 /\ Uw P (isq r * #a)%O r2.
Proof.
  intros T K. unfold lga in K. destruct (_ && inv_ok _ _ && _) eqn:C; [|discriminate].
  rewrite !andb_true_iff, !Z.leb_le in C. destruct C as [ [ [C1 C2] C3] C4].
  set (Q := Z.of_nat n + 40) in *. set (i := inv Q) in *. set (l := start r Q a s) in *. clearbody i l.
  apply st_1 in C4 as (S1 & S2 & S3 & S4); [|lia|exact C2].
  unfold inv_ok in C3. cbv zeta in C3. vals. rewrite Z.shiftl_mul_pow2, Z.mul_1_l, !andb_true_iff, !Z.leb_le,
    !Z.ltb_lt in C3 by lia. destruct C3 as [ [ [ [I1 I2] I3] I4] I5].
  destruct (lg _ _ _ _ _ _) as [ [q1 q2]|] eqn:L; [|discriminate].
  assert (K' := f_equal (fun o => match o with Some x => x | None => (0,0) end) K). cbn beta iota in K'.
  apply pair_equal_spec in K' as [<- <-]. clear K.
  apply lg_spec with (A := (isq r * #a)%O) (B := #(2^s)) in L; rewrite ?bz_ok; try assumption; try lia;
    [|now apply nn_isq|apply nn_ofz; lia|apply inv_1; [lia|exact I4]|apply inv_2; [lia|exact I5] ].
  destruct L as (L1 & L2 & L3 & L4). rewrite !Z.shiftl_mul_pow2 by lia. set (d := 2^(P - Z.of_nat n)).
  assert (Hd : 0 < d) by (apply Z.pow_pos_nonneg; lia).
  assert (NA := nn_isq r a S2).
  assert (Ed : (2^Z.to_nat P = 2^n * Z.to_nat d)%nat).
  { unfold d. replace (Z.to_nat P) with (n + Z.to_nat (P - Z.of_nat n))%nat by lia. rewrite Nat.pow_add_r. f_equal.
    apply Nat2Z.inj. rewrite Z2Nat.id by lia. rewrite Nat2Z.inj_pow, Z2Nat.id by lia. reflexivity. }
  assert (exists u1 u2, u1 = s * fst t /\ u2 = s * snd t /\ 0 <= u1 /\ 0 <= u2 /\ Lw P #(2^s) u1 /\
    Uw P #(2^s) u2) as (u1 & u2 & <- & <- & U1 & U2 & U3 & U4).
  { exists (s * fst t), (s * snd t). split; [reflexivity|]. split; [reflexivity|].
    destruct T as [->|(T1 & T2 & T3 & T4)].
    - change (2^0) with 1. split; [lia|]. split; [lia|]. unfold Lw, Uw. rewrite pw_1. split; apply ole_refl.
    - split; [nia|]. split; [nia|]. split; [now apply Lw_pow|now apply Uw_pow]. }
  split; [nia|]. split; [nia|]. unfold Lw, Uw, Lo, Hi in *.
  rewrite !Z2Nat.inj_add, !Z2Nat.inj_mul, !pw_add, !(pw_mul φ) by nia. rewrite !Ed, !pw_mul in *.
  apply (ole_pw _ _ (Z.to_nat d)) in L3; [|nn]. apply (ole_pw _ _ (Z.to_nat d)) in L4; [|now apply nn_pw].
  rewrite (pw_dist (pw φ (Z.to_nat q1))) in L3. rewrite (pw_dist (pw φ (Z.to_nat q2))) in L4. split.
  - eapply ole_trans; [|exact L3]. apply ole_mul; [nn|nn|apply ole_refl|exact U3].
  - eapply ole_trans; [exact L4|]. apply ole_mul; [nn|nn|apply ole_refl|exact U4].
Qed.
Definition mkCon u P n lo hi : option Con := let D := Z.shiftl 1 P in let k := Z.log2 lo + 1 in
  match lga P (Z.to_nat P) false 2 0 (0,0) with None => None | Some t =>
  match lga P n false 3 1 t, lga P n false 7 2 t, lga P n true lo k t, lga P n true hi k t with
  | Some (h1,h2), Some (s1,s2), Some (b1,_), Some (_,b2) =>
    if (0 <=? P) && (0 <? lo) && (lo <=? hi) then Some {| cu := u; cP := P; cD := D; t1 := fst t; t2 := snd t; h1 := h1;
      h2 :=
      h2; s1 := s1; s2 := s2; b1 := b1 - 3*D; b2 := b2 - 3*D |} else None
  | _, _, _, _ => None end end.
Lemma mkCon_ok {R:Reader} u P n lo hi C : (u = true -> up = true) -> mkCon u P n lo hi = Some C -> Ok C lo hi.
Proof.
  unfold mkCon. intros U K. destruct (lga P (Z.to_nat P) false 2 0 (0,0)) as [ [u1 u2]|] eqn:E0; [|discriminate].
  set (k := Z.log2 lo + 1) in *. clearbody k.
  apply lga_ok in E0 as (A1 & A2 & A3 & A4); [|now left]. replace (isq false * #2)%O with (#2) in * by reflexivity.
  assert (T : forall s, s = 0 \/ (0 <= fst (u1,u2) /\ 0 <= snd (u1,u2) /\ Lw P #2 (fst (u1,u2)) /\
    Uw P #2 (snd (u1,u2)))) by (intros; right; auto).
  destruct (lga P n false 3 1 _) as [ [h1 h2]|] eqn:E1; [|discriminate].
  apply lga_ok in E1 as (B1 & B2 & B3 & B4); [|apply T]. replace (isq false * #3)%O with (#3) in * by reflexivity.
  destruct (lga P n false 7 2 _) as [ [s1 s2]|] eqn:E2; [|discriminate].
  apply lga_ok in E2 as (C1 & C2 & C3 & C4); [|apply T]. replace (isq false * #7)%O with (#7) in * by reflexivity.
  destruct (lga P n true lo k _) as [ [b1 z1]|] eqn:E3; [|discriminate].
  apply lga_ok in E3 as (D1 & _ & D3 & _); [|apply T]. cbn [isq] in *.
  destruct (lga P n true hi k _) as [ [z2 b2]|] eqn:E4; [|discriminate].
  apply lga_ok in E4 as (_ & F2 & _ & F4); [|apply T]. cbn [isq] in *.
  destruct (_ && _) eqn:Q; [|discriminate]. rewrite !andb_true_iff, !Z.leb_le, Z.ltb_lt in Q.
  destruct Q as [ [Q1 Q2] Q3]. assert (K' := f_equal (fun o => match o with Some x => x | None => C end) K).
  cbn beta iota in K'. subst C. clear K.
  constructor; cbn [cu cP cD t1 t2 FibStack3Read.h1 FibStack3Read.h2 FibStack3Read.s1 FibStack3Read.s2 FibStack3Read.b1
    FibStack3Read.b2 fst snd]; try assumption; [apply Z.shiftl_1_l|..]; rewrite Z.sub_add; assumption.
Qed.
