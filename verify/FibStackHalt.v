(* Two halting Fibonacci counters. Based on BusyCoq PR #171.
   Tape and Rounds give a queue machine. The writer bounds all block
   lengths using one fixed interval. Logs separates the comparisons for
   every level at once. Only a parity bit and a height bound are needed
   until the last few pairs. TM2 starts the same dynamics in state C. *)
From Coq Require Import ZArith Lia Bool List String.
From Coq Require Uint63 ZifyUint63.
From BusyCoq Require BigUint Individual62 ES_v3 FastRev.
Import ListNotations.
Open Scope list_scope.

Module Numbers.
Import BigUint Uint63 ZifyUint63 List Bool.
Local Open Scope uint63_scope.

(* Accumulate one row of a base 2^54 product in one pass. *)
Definition limb r := match r with BigUintNil=>0 | BigUintCons x _=>x land mask end.
Definition limbs r := match r with BigUintNil=>BigUintNil | BigUintCons _ r=>r end.
Fixpoint mac a b c d :=
  match a with
  | BigUintNil => inc d c
  | BigUintCons x r =>
    let '(hi,lo) := Uint63.mulc (x land mask) b in
    let z := (lo land mask) + c + limb d in
    BigUintCons (z land mask) (mac r b ((hi<<9)+(lo>>wB')+(z>>wB')) (limbs d))
  end.
Fixpoint product a b :=
  match a with
  | BigUintNil => BigUintNil
  | BigUintCons x a => mac b (x land mask) 0 (BigUintCons 0 (product a b))
  end.

Lemma mac_ok a b : (to_Z b<2^54)%Z -> forall c d, (to_Z c<2^54)%Z ->
  toZ (mac a b c d) = (toZ a * to_Z b + to_Z c + toZ d)%Z.
Proof.
  intro B. induction a as [|x a IH]; intros c d C; cbn [mac toZ].
  - rewrite inc_spec by lia. lia.
  - pose proof (Uint63.mulc_spec (x land mask) b) as M.
    destruct (Uint63.mulc (x land mask) b) as [h l]. cbn [fst snd] in M.
    assert (L:(to_Z (limb d)<2^54 /\ toZ d=to_Z (limb d)+toZ (limbs d)*2^54)%Z)
      by (destruct d; cbn [limb limbs toZ]; rewrite ?mask_spec; lia).
    assert (J:(to_Z (x land mask)*to_Z b <= (2^54-1)*(2^54-1))%Z)
      by (apply Z.mul_le_mono_nonneg; rewrite ?mask_spec; lia).
    set (z:=(l land mask) + c + limb d).
    assert (Z0:(to_Z z=to_Z l mod 2^54+to_Z c+to_Z (limb d))%Z)
      by (unfold z; rewrite !Uint63.add_spec, mask_spec; lia).
    assert (K:(to_Z ((h<<9)+(l>>wB')+(z>>wB'))=to_Z h*512+to_Z l/2^54+to_Z z/2^54)%Z).
    { rewrite !Uint63.add_spec, !lsr_spec, lsl_spec. change (to_Z wB') with 54%Z.
      change (2^to_Z 9)%Z with 512%Z. lia. }
    cbn [toZ]. rewrite IH, K, mask_spec by lia. rewrite mask_spec. nia.
Qed.
Lemma product_ok a b : toZ (product a b)=(toZ a*toZ b)%Z.
Proof.
  induction a; [reflexivity|]. cbn [product toZ]. rewrite mac_ok by (rewrite ?mask_spec; lia).
  cbn [toZ]. change (to_Z (0 land mask)) with 0%Z. change (to_Z 0) with 0%Z. rewrite IHa. ring.
Qed.

(* whole words *)
Fixpoint shlw n (a:BigUint) := match n with O => a | S n => BigUintCons 0 (shlw n a) end.
Fixpoint shrw n (a:BigUint) := match n, a with O, _ => a | S n, BigUintNil => BigUintNil | S n, BigUintCons _ a =>
  shrw n a end.
Definition wz (n:nat) : Z := (54 * Z.of_nat n)%Z.
Lemma wz_S n : (2^wz (S n) = 2^54 * 2^wz n)%Z.
Proof. unfold wz. rewrite <-Z.pow_add_r by lia. f_equal. lia. Qed.
Lemma shlw_ok n a : toZ (shlw n a) = (toZ a * 2^wz n)%Z.
Proof. induction n as [|n IH]; [cbn [shlw]; change (wz 0) with 0%Z; lia|]. cbn [shlw toZ]. rewrite IH, wz_S.
  change (to_Z (0 land mask)) with 0%Z. ring. Qed.
Lemma cons_div a0 a : ((to_Z (a0 land mask) + toZ a * 2^54) / 2^54 = toZ a)%Z.
Proof. rewrite mask_spec, Z.div_add, Z.div_small by (try apply Z.mod_pos_bound; lia). lia. Qed.
Lemma shrw_ok n : forall a, toZ (shrw n a) = (toZ a / 2^wz n)%Z.
Proof.
  induction n as [|n IH]; intro a; [cbn [shrw]; change (2^wz 0)%Z with 1%Z; now rewrite Z.div_1_r|].
  destruct a as [|a0 a]; [cbn [shrw toZ]; symmetry; apply Zdiv_0_l|].
  cbn [shrw toZ]. rewrite IH, wz_S, <-Z.div_div, cons_div by (try apply Z.pow_pos_nonneg; unfold wz; lia). reflexivity.
Qed.
Local Close Scope uint63_scope.
Local Open Scope Z_scope.

Inductive BZ := Bp (a:BigUint) | Bn (a:BigUint).
Definition val x := match x with Bp a => toZ a | Bn a => - toZ a end.
Definition bsub a b := match subge a b with Some c => Bp c | None => Bn (BigUint.sub b a) end.
Definition badd x y := match x, y with Bp a, Bp b => Bp (BigUint.add a b) | Bn a, Bn b => Bn (BigUint.add a b) | Bp a,
  Bn b => bsub a b | Bn a, Bp b => bsub b a end.
Definition bopp x := match x with Bp a => Bn a | Bn a => Bp a end.
Fixpoint trim a := match a with BigUintNil => a | BigUintCons a0 a => Cons_simpl a0 (trim a) end.
Lemma trim_ok a : toZ (trim a) = toZ a.
Proof. induction a as [|a0 a IH]; [reflexivity|]. cbn [trim]. rewrite Cons_simpl_spec. cbn [toZ]. now rewrite IH. Qed.
Definition bmul x y := match x, y with Bp a, Bp b | Bn a, Bn b => Bp (trim (product a b)) | Bp a, Bn b | Bn a, Bp b => Bn
  (trim (product a b)) end.
Definition bleb x y := match x, y with Bp a, Bp b => BigUint.leb a b | Bn a, Bn b => BigUint.leb b a | Bn a, Bp b =>
  true | Bp a, Bn b => if is0 a then is0 b else false end.
Definition bshl n x := match x with Bp a => Bp (shlw n a) | Bn a => Bn (shlw n a) end.
Definition bz z := match z with Z.neg p => Bn (ofZ (Z.pos p)) | _ => Bp (ofZ z) end.
Lemma bsub_ok a b : val (bsub a b) = toZ a - toZ b.
Proof. unfold bsub. pose proof (subge_spec a b) as S. destruct (subge a b) as [c|]; cbn [val]; [lia|].
  rewrite BigUint.sub_spec. lia. Qed.
Lemma badd_ok x y : val (badd x y) = val x + val y.
Proof. destruct x, y; cbn [badd val]; rewrite ?bsub_ok, ?BigUint.add_spec; lia. Qed.
Lemma bopp_ok x : val (bopp x) = - val x.
Proof. destruct x; cbn [bopp val]; lia. Qed.
Lemma bmul_ok x y : val (bmul x y) = val x * val y.
Proof. destruct x, y; cbn [bmul val]; rewrite trim_ok, product_ok; ring. Qed.
Lemma bleb_ok x y : bleb x y = (val x <=? val y).
Proof.
  destruct x as [a|a], y as [b|b]; cbn [bleb val]; pose proof (toZ_ge0 a); pose proof (toZ_ge0 b).
  - destruct (BigUint.leb_spec a b); symmetry; [apply Z.leb_le|apply Z.leb_gt]; lia.
  - destruct (is0_spec a); [destruct (is0_spec b)|]; symmetry; [apply Z.leb_le|apply Z.leb_gt|apply Z.leb_gt]; lia.
  - symmetry; apply Z.leb_le; lia.
  - destruct (BigUint.leb_spec b a); symmetry; [apply Z.leb_le|apply Z.leb_gt]; lia.
Qed.
Lemma bshl_ok n x : val (bshl n x) = 2^wz n * val x.
Proof. destruct x; cbn [bshl val]; rewrite shlw_ok; ring. Qed.
Lemma bz_ok z : val (bz z) = z.
Proof. destruct z; cbn [bz val]; rewrite ofZ_spec; lia. Qed.
(* Parity and halving. *)
Definition bodd x := match x with Bp (BigUintCons a _) | Bn (BigUintCons a _) => negb (is_even a) | _ => false end.
Lemma odd_limb a : negb (is_even a) = Z.odd (to_Z (a land mask)%uint63).
Proof.
  pose proof (is_even_spec a) as E. rewrite mask_spec, <-Z.bit0_odd, Z.mod_pow2_bits_low, Z.bit0_odd, Zodd_mod by lia.
  destruct (is_even a); rewrite E; reflexivity.
Qed.
Lemma bodd_ok x : bodd x = Z.odd (val x).
Proof.
  destruct x as [ [|a b]|[|a b] ]; try reflexivity; cbn [bodd val toZ];
    rewrite ?Z.odd_opp, odd_limb, Z.odd_add, Z.odd_mul, andb_false_r, xorb_false_r; reflexivity.
Qed.
(* For a nonnegative shift, round the shift count UP to a whole
   number of limbs. A one-limb multiplication supplies the missing bits. *)
Definition bsr n x :=
  match x with
  | Bp a => if 0 <=? n then
      let r := (-n) mod 54 in
      Bp (shrw (Z.to_nat ((n+r)/54)) (product (ofZ (2^r)) a))
    else bz (Z.shiftr (val x) n)
  | _ => bz (Z.shiftr (val x) n) end.
Lemma bsr_ok n x : val (bsr n x) = Z.shiftr (val x) n.
Proof.
  destruct x as [a|a]; cbn [bsr]; [|apply bz_ok].
  destruct (Z.leb_spec 0 n) as [N|N]; [|apply bz_ok]. cbn [val].
  set (r:=(-n) mod 54). assert (R:0<=r) by (unfold r; lia).
  rewrite Z.shiftr_div_pow2,shrw_ok,product_ok,ofZ_spec by (try apply Z.pow_pos_nonneg; lia).
  replace (wz _) with (n+r) by (unfold wz,r; lia).
  rewrite Z.pow_add_r, Z.mul_comm, Z.div_mul_cancel_r by (try apply Z.pow_pos_nonneg; lia).
  reflexivity.
Qed.
Definition bhalf := bsr 1.
Lemma bhalf_ok x : val (bhalf x) = val x / 2.
Proof. unfold bhalf; rewrite bsr_ok, Z.shiftr_div_pow2 by lia. reflexivity. Qed.
(* 2^Q *)
Definition bp2 Q := if 0 <=? Q then bshl (Z.to_nat (Q / 54)) (bz (2^(Q mod 54))) else bz (Z.shiftl 1 Q).
Lemma bp2_ok Q : val (bp2 Q) = Z.shiftl 1 Q.
Proof.
  unfold bp2. destruct (Z.leb_spec 0 Q) as [Hn|Hn]; [|apply bz_ok].
  rewrite bshl_ok, bz_ok, Z.shiftl_mul_pow2, Z.mul_1_l by exact Hn.
  pose proof (Z.div_mod Q 54 ltac:(lia)) as D. pose proof (Z.mod_pos_bound Q 54 ltac:(lia)) as M.
  pose proof (Z.div_pos Q 54 Hn ltac:(lia)).
  rewrite <-Z.pow_add_r by (unfold wz; lia). f_equal. unfold wz. lia.
Qed.
Declare Scope B_scope.
Delimit Scope B_scope with B.
Bind Scope B_scope with BZ.
Infix "+" := badd : B_scope.
Infix "*" := bmul : B_scope.
Notation "- x" := (bopp x) : B_scope.
Infix "<=?" := bleb : B_scope.
Definition bmin x y := badd x (bopp y).
Infix "-" := bmin : B_scope.
Definition bltb x y := negb (bleb y x).
Infix "<?" := bltb : B_scope.
Definition beqb x y := if bleb x y then bleb y x else false.
Infix "=?" := beqb : B_scope.
Lemma bmin_ok x y : val (x - y)%B = val x - val y.
Proof. unfold bmin. rewrite badd_ok, bopp_ok. lia. Qed.
Lemma bltb_ok x y : (x <? y)%B = (val x <? val y).
Proof. unfold bltb. rewrite bleb_ok, Z.leb_antisym. now destruct (_ <? _). Qed.
Lemma beqb_ok x y : (x =? y)%B = (val x =? val y).
Proof. unfold beqb. rewrite !bleb_ok. destruct (Z.leb_spec (val x) (val y)), (Z.leb_spec (val y) (val x)); symmetry;
  [apply Z.eqb_eq|apply Z.eqb_neq|apply Z.eqb_neq|apply Z.eqb_neq]; lia. Qed.
(* Conversion after a product: shift by a limb instead of multiplying. *)
Fixpoint unpack x :=
  match x with
  | BigUintNil => 0
  | BigUintCons a x => Uint63.to_Z (Uint63.land a BigUint.mask) + Z_lsl (unpack x) 54
  end.
Lemma unpack_ok x : unpack x = toZ x.
Proof. induction x; cbn [unpack toZ]; auto. now rewrite Z_lsl_spec,IHx. Qed.
Definition times x y :=
  match (bz x*bz y)%B with Bp a=>unpack a | Bn a=> -unpack a end.
Lemma times_ok x y : times x y = x*y.
Proof.
  transitivity (val (bz x*bz y)%B); [|now rewrite bmul_ok,!bz_ok].
  unfold times. destruct (bz x*bz y)%B; now rewrite unpack_ok.
Qed.

Global Opaque badd bmul bopp bleb bshl bz val bmin bltb beqb bodd bhalf bsr bp2.
Notation "$ z" := (bz z) (at level 5, z at level 4, format "$ z") : B_scope.
Ltac vals := repeat progress rewrite ?bleb_ok, ?bltb_ok, ?beqb_ok, ?badd_ok, ?bmin_ok, ?bmul_ok, ?bopp_ok, ?bshl_ok,
  ?bz_ok,
  ?bodd_ok, ?bhalf_ok, ?bsr_ok, ?bp2_ok in *.
End Numbers.

Module TM1.
Section Table.
Import Individual62.
Definition tm := Eval compute in (TM_from_str "1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LA---"%string).
End Table.

Module Tape.
Import Individual62 ES_v3 List Bool.
(* Tape rules from PR #171. The counter level m has capacity F_(m+3)-2.
   The front of the queue is read while new blocks are appended at the back. *)

Notation "c -->* c'" := (c -[ tm ]->* c') (at level 40).

(* Words are written from the head outwards on both sides. *)
Notation P n X := ([1;0;1;0;0]^^n *> X).
Notation S_ X := ([1;0;0;0] *> X).
Notation T X := ([1;0;1] *> X).
Notation Dl n L := ([0;1;0;0;0]^^n *> L).
Notation El n L := ([0;0;0;1;0]^^n *> L).
Notation Ml L := ([1;0;1;1;1;0;0;0] *> L).
Notation Ew L := ([1;0;0;0] *> L).
(* the head at a word of the chain, at a word of the converted stack, after the pass *)
Notation LT L X := (L {{B}}> [0;0;0;0;1;0;1] *> X).
Notation PT L X := (L {{D}}> [0;1;0;0;0] *> X).
Notation S11 L X := ([1;1;0] *> L {{D}}> [0;1;0;0;0] *> X).
Notation CV L X := (L {{A}}> [1;0;0] *> X).

(* the head goes right over X and comes back with X' *)
Definition Trip (X X':side) :=
  (exists Z, X' = 1 >> Z) /\ forall L, [0;0;0] *> L {{A}}> X -->* L {{B}}> [1;0;0] *> X'.

Tactic Notation "trip" ident(Z) ident(H) := intros [[Z ->] H].
Local Ltac es_v3_TL ::= constr:(N.to_nat 2000).
Ltac natcst n := lazymatch n with O => idtac | S ?n => natcst n end.
Local Ltac es_v3_pre ::= repeat match goal with
  | |- context[?w ^^ (S ?n)] => natcst n; let t := eval cbv in (w ^^ (S n)) in change (w ^^ (S n)) with t
  | |- context[_ ^^ (S ?n)] => is_var n; replace (S n) with (n+1) by (rewrite Nat.add_comm; reflexivity) end.
Ltac by_trip H := eapply evstep_trans; [|eapply evstep_trans; [apply H|]].

Lemma P_add a b Y : P a (P b Y) = P (a+b) Y.
Proof. apply lpow_add'. Qed.
Ltac fit H := let h := fresh "h" in pose proof H as h; cbn [Nat.add] in h; rewrite ?P_add in h; follow h; clear h.
Ltac evstep_to c := eapply evstep_trans with (c':=c).
Ltac fin := try change (list_sum []) with O; rewrite ?P_add; finish.

Lemma zeros k : 0inf = [0]^^k *> 0inf.
Proof. symmetry. apply lpow_all0. solve_const0_eq. Qed.
(* only k blank cells to the right are visited, and j of them are blank again at the end *)
Ltac pad k j Y := rewrite (zeros j) at 3 4; rewrite (zeros k) at 1 2; cbn [lpow List.app]; generalize 0inf as Y; intro Y.

Lemma trip_S X X' : Trip X X' -> Trip (S_ X) (S_ X').
Proof.
  trip Z H. split; [eexists; reflexivity|intro L].
  by_trip (H ([1;0;1;1] *> L)); [es' & L X|es' & L Z].
Qed.
Lemma trip_P1 X X' : Trip X X' -> Trip (P 1 X) (P 1 X').
Proof.
  trip Z H. split; [eexists; reflexivity|intro L].
  by_trip (H ([0;1;0;1;1] *> L)); [es' & L X|es' & L Z].
Qed.
Lemma trip_P n X X' : Trip X X' -> Trip (P n X) (P n X').
Proof. intro H. induction n; [exact H|exact (trip_P1 _ _ IHn)]. Qed.

(* the stack: blocks r, last block N *)
Fixpoint Yt r N : side := match r with [] => P N (1 >> 0inf) | n::r => P n (S_ (Yt r N)) end.
(* the stack while its first block is being used up *)
Definition V r N := T (Streams.tl (Yt r N)).
Definition pos := Forall (le 1).
Notation sum := list_sum.

Lemma trip_Y r N : Trip (Yt r N) (Yt r (S N)).
Proof.
  induction r as [|n r IH]; cbn [Yt].
  - replace (S N) with (N+1) by lia. rewrite <-lpow_add'. apply trip_P.
    split; [eexists; reflexivity|intro L; pad 7 2 Y; es' & L Y].
  - apply trip_P, trip_S, IH.
Qed.
Lemma Yt_pos r N : pos r -> 1 <= N -> exists Y, Yt r N = P 1 Y /\ V r N = T ([0;1;0;0] *> Y).
Proof.
  intros H HN. unfold V. destruct r as [|[|a] r]; cbn [Yt].
  - destruct N; [lia|]. eexists; split; reflexivity.
  - inversion H; lia.
  - eexists; split; reflexivity.
Qed.
Lemma trip_T w Y : Trip (T (P (S w) Y)) (P 1 (T (P w Y))).
Proof. split; [eexists; reflexivity|intro L; es' w & L Y]. Qed.
Lemma trip_TS1 Y : Trip (T (S_ (P 1 Y))) (P 1 (T ([0;1;0;0] *> Y))).
Proof. split; [eexists; reflexivity|intro L; es' & L Y]. Qed.
Lemma trip_TS r N : pos r -> 1 <= N -> Trip (T (S_ (Yt r N))) (P 1 (V r N)).
Proof. intros H HN. destruct (Yt_pos r N H HN) as (Y & -> & ->). apply trip_TS1. Qed.

(* one left word *)
Lemma pop X X' L : Trip X X' -> PT (El 1 L) X -->* PT L (P 1 X').
Proof. trip Z H. by_trip (H ([0;1;0;1;1;1;0] *> L)); [es' & L X|es' & L Z]. Qed.
Lemma zig X X' L : Trip X X' -> LT (Dl 1 L) X -->* LT L (P 1 X').
Proof. trip Z H. by_trip (H ([0;1;0;1;1;1;0;0;0] *> L)); [es' & L X|es' & L Z]. Qed.
Lemma mark L X : LT (Ml L) X -->* LT L (P 1 (T X)).
Proof. es' & L X. Qed.
Lemma zigE X X' L : Trip X X' -> LT (Ew (Dl 1 L)) X -->* LT L (P 1 (S_ X')).
Proof. trip Z H. by_trip (H ([0;1;0;0;0;1;0;1;1;1;0;0;0] *> L)); [es' & L X|es' & L Z]. Qed.

Lemma pops (Y:nat->side) n : (forall k, Trip (Y k) (Y (S k))) ->
  forall i k L, PT (El n L) (P i (Y k)) -->* PT L (P (i+n) (Y (n+k))).
Proof.
  intro H. induction n; intros; [fin|].
  fit (pop _ _ (El n L) (trip_P i _ _ (H k))). fit (IHn (1+i) (S k) L). fin.
Qed.
Lemma zigs (Y:nat->side) n : (forall k, Trip (Y k) (Y (S k))) ->
  forall i k L, LT (Dl n L) (P i (Y k)) -->* LT L (P (i+n) (Y (n+k))).
Proof.
  intro H. induction n; intros; [fin|].
  fit (zig _ _ (Dl n L) (trip_P i _ _ (H k))). fit (IHn (1+i) (S k) L). fin.
Qed.
(* a zigzag that moves the marker T over n words, of the first or of the second block *)
Lemma zigT n : forall i w L Y, LT (Dl n L) (P i (T (P (n+w) Y))) -->* LT L (P (i+2*n) (T (P w Y))).
Proof.
  induction n; intros; [fin|].
  fit (zig _ _ (Dl n L) (trip_P i _ _ (trip_T (n+w) Y))). fit (IHn (1+(i+1)) w L Y). fin.
Qed.
Lemma zigST n : forall i k w L Y,
  LT (Dl n L) (P i (S_ (P k (T (P (n+w) Y))))) -->* LT L (P (i+n) (S_ (P (k+n) (T (P w Y))))).
Proof.
  induction n; intros; [fin|].
  fit (zig _ _ (Dl n L) (trip_P i _ _ (trip_S _ _ (trip_P k _ _ (trip_T (n+w) Y))))).
  fit (IHn (1+i) (k+1) w L Y). fin.
Qed.
Lemma popY n i r N L : PT (El n L) (P i (S_ (Yt r N))) -->* PT L (P (i+n) (S_ (Yt r (n+N)))).
Proof. apply (pops (fun k => S_ (Yt r k))). intro k. apply trip_S, trip_Y. Qed.
Lemma zigY n i r N L : LT (Dl n L) (P i (S_ (Yt r N))) -->* LT L (P (i+n) (S_ (Yt r (n+N)))).
Proof. apply (zigs (fun k => S_ (Yt r k))). intro k. apply trip_S, trip_Y. Qed.

(* the levels 0, 1, 3, 6, 11, 19, 32, .. and the chain of finished levels *)
Fixpoint v m := match m with O => 0 | S m' => match m' with O => 1 | S n => v m' + v n + 2 end end%nat.
Lemma v_SS m : v (S (S m)) = v (S m) + v m + 2. Proof. reflexivity. Qed.
Lemma v_le m : v m <= v (S m). Proof. destruct m; [cbn; lia|rewrite v_SS; lia]. Qed.
Fixpoint rest m : side := match m with
  | O => [1;0;1;1] *> 0inf
  | S m' => match m' with O => [1;0;1;1;1;0;1;1] *> 0inf | S n => Ml (Dl (v n) (rest n)) end end.
Lemma rest_SS m : rest (S (S m)) = Ml (Dl (v m) (rest m)). Proof. reflexivity. Qed.
Ltac vlia := repeat match goal with
  | |- context[v (S (S ?m))] => rewrite (v_SS m) in *
  | H : context[v (S (S ?m))] |- _ => rewrite (v_SS m) in *
  end; lia.

Lemma cross n W W' L : Trip W W' -> S11 (Dl 1 L) (P (S n) (T W)) -->* S11 (Dl (S n) (Ml L)) W'.
Proof.
  trip Z H. by_trip (H ([0;1;0] *> El (S n) ([0;0;1;0;1;1;1;0;0;0] *> L))); [es' n & L W|es' n & L Z].
Qed.
Lemma pass0 W W' : Trip W W' -> LT (rest 1) W -->* S11 (Dl 1 (rest 0)) W'.
Proof.
  trip Z H. unfold rest.
  by_trip (H ([0;1;0;0;0;0;1;0;0;0;1;0;1;1] *> 0inf)); es.
Qed.
Lemma pass1 W W' : Trip W W' -> LT (rest 2) (P 1 W) -->* S11 (Dl 2 (rest 1)) W'.
Proof.
  trip Z H. unfold rest, v.
  eapply evstep_trans; [|eapply evstep_trans; [apply (H ([0;1;0;0;0;0;1;0;0;0;0;1;0;0;0;1;0;1;1;1;0;1;1] *> 0inf))|]]; es.
Qed.
Global Opaque v rest.
(* the pass over the finished levels *)
Lemma pass m : forall x y U U', v m + 1 <= x -> y + 2 * v (S m) + 1 = x + v (S (S m)) -> Trip U U' ->
  LT (rest (S m)) (P x U) -->* S11 (Dl (S (v m)) (rest m)) (P y U').
Proof.
  enough (H : forall m, (forall x y U U', v m + 1 <= x -> y + 2 * v (S m) + 1 = x + v (S (S m)) -> Trip U U' ->
     LT (rest (S m)) (P x U) -->* S11 (Dl (S (v m)) (rest m)) (P y U')) /\
     (forall x y U U', v (S m) + 1 <= x -> y + 2 * v (S (S m)) + 1 = x + v (S (S (S m))) -> Trip U U' ->
     LT (rest (S (S m))) (P x U) -->* S11 (Dl (S (v (S m))) (rest (S m))) (P y U'))) by apply (H m).
  clear m. induction m as [|m [IH1 IH2]]; split; try exact IH2; intros x y U U' Hx Hy H.
  - replace y with x by (change (v 2) with (3)%nat in Hy; change (v 1) with (1)%nat in Hy; lia).
    apply pass0, trip_P, H.
  - change (v 3) with (6)%nat in Hy; change (v 2) with (3)%nat in Hy; change (v 1) with (1)%nat in Hx.
    replace x with (1+y) by lia. apply pass1, trip_P, H.
  - pose proof (v_le m). rewrite rest_SS.
    follow (mark (Dl (v (S m)) (rest (S m))) (P x U)).
    replace x with (v (S m) + S y) by vlia.
    fit (zigT (v (S m)) 1 (S y) (rest (S m)) U).
    fit (IH1 (1+2*v (S m)) (v (S (S m))) _ _ ltac:(vlia) ltac:(vlia) (trip_T y U)).
    fit (cross (v (S (S m))) _ _ (Dl (v m) (rest m)) (trip_P y _ _ H)). rewrite rest_SS. fin.
Qed.

(* the same from the start of a round, with something left of the counter *)
Lemma up_pass m w U U' : Trip U U' ->
  LT (Ml (Dl (v m) (rest m))) (P (v m + S w) U) -->* S11 (Dl (S (v (S m))) (rest (S m))) (P w U').
Proof.
  intro H. destruct m as [|m].
  - apply pass1, trip_P, H.
  - pose proof (v_le m). follow (mark (Dl (v (S m)) (rest (S m))) (P (v (S m) + S w) U)).
    fit (zigT (v (S m)) 1 (S w) (rest (S m)) U).
    fit (pass m (1+2*v (S m)) (v (S (S m))) _ _ ltac:(vlia) ltac:(vlia) (trip_T w U)).
    fit (cross (v (S (S m))) _ _ (Dl (v m) (rest m)) (trip_P w _ _ H)). rewrite rest_SS. fin.
Qed.

(* the conversion: the stack is rebuilt with one more last block *)
Lemma sep X X' L : Trip X X' -> PT ([0;0;1;0;0;0;0;1;0;0] *> L) X -->* PT (0>>L) (P 1 (S_ X')).
Proof. trip Z H. by_trip (H ([0;1;0;0;0;1;0;1;1;1;0;0] *> L)); [es' & L X|es' & L Z]. Qed.
Lemma crossA a : forall L Y, CV L (P a Y) -->* CV (El a L) Y.
Proof.
  induction a; intros; [finish|].
  evstep_to (CV ([0;0;0;1;0] *> L) (P a Y)); [|follow IHa; rewrite lpow_shift'; finish].
  change (P (S a) Y) with ([1;0;1;0;0] *> P a Y). generalize (P a Y) as Z; intro Z. es' & L Z.
Qed.
Lemma conv1 a L Y : CV L (P a (S_ (P 1 Y))) -->* CV ([0;0;1;0] *> El a L) (P 1 Y).
Proof. follow (crossA a L (S_ (P 1 Y))). generalize (El a L) as K; intro K. es' & K Y. Qed.
Lemma sum_cons a r : sum (a::r) = a + sum r. Proof. reflexivity. Qed.
Lemma conv_end K : CV K (P 4 (1>>0inf)) -->* PT K (P 4 (S_ (P 3 (1>>0inf)))).
Proof. pad 23 2 Y. es' & K Y. Qed.

Lemma conv r : forall N L, pos r -> 4 <= N ->
  CV (0>>L) (Yt r N) -->* PT (0>>L) (Yt (r++[N]) (N - 1 + sum r)).
Proof.
  induction r as [|a r IH]; intros N L Hr HN; cbn [Yt List.app]; rewrite ?sum_cons.
  - replace N with (4+(N-4)) by lia. generalize (N-4) as b; intro b.
    evstep_to (PT (El b (0>>L)) (P 4 (S_ (Yt [] 3)))).
    { rewrite <-(Nat.add_comm b 4), <-lpow_add'. follow (crossA b (0>>L) (P 4 (1>>0inf))).
      exact (conv_end (El b (0>>L))). }
    fit (popY b 4 [] 3 (0>>L)). cbn [Yt]. fin.
  - inversion Hr as [|? ? Ha Hr']; subst. destruct a as [|a]; [lia|].
    evstep_to (CV (0>>[0;1;0] *> El (S a) (0>>L)) (Yt r N)).
    { destruct (Yt_pos r N Hr' ltac:(lia)) as (Y & -> & _). apply conv1. }
    follow (IH N ([0;1;0] *> El (S a) (0>>L)) Hr' HN).
    assert (exists K, El a (0>>L) = 0>>K) as [K HK] by (destruct a; eexists; reflexivity).
    evstep_to (PT (0>>K) (P 1 (S_ (Yt (r++[N]) (S (N-1+sum r)))))).
    { change ([0;0;1;0;0;0;0;1;0] *> El a (0>>L) {{D}}> [0;1;0;0;0] *> Yt (r++[N]) (N-1+sum r)
        -->* PT (0>>K) (P 1 (S_ (Yt (r++[N]) (S (N-1+sum r)))))).
      rewrite HK. apply (sep _ _ K), trip_Y. }
    rewrite <-HK. fit (popY a 1 (r++[N]) (S (N-1+sum r)) (0>>L)). fin.
Qed.

(* Once the head has read the leading 1 of the next block, both
   entrances to a scan go through the same configuration. *)
Definition block_in (first:bool) L Y :=
  if first then ([0;0;0] *> L {{A}}> T Y)
  else ([1;0;1;1;0;0;1;0] *> L {{B}}> Y).
Definition frame (first:bool) L := if first then [1;1] *> L else [1;1;1;0] *> L.
Definition leave (first:bool) (L:side) Y :=
  if first then (L {{B}}> [1;0;0] *> S_ Y) else PT L (S_ Y).

Lemma low1 d n L Y : block_in d L ([0;1;0;0] *> P n (S_ (P 1 Y))) -->*
  block_in false (El (S n) (frame d L)) ([0;1;0;0] *> Y).
Proof. destruct d; unfold block_in,frame; es' n & L Y. Qed.
Lemma low1_end d n L : block_in d L ([0;1;0;0] *> P n (1>>0inf)) -->*
  PT (El n (frame d L)) (P 3 (1>>0inf)).
Proof. destruct d; unfold block_in,frame; pad 14 2 Y; es' n & L Y. Qed.
Lemma low_pop d L Y : PT (frame d L) (P 1 Y) -->* leave d L (P 1 Y).
Proof. destruct d; unfold frame,leave; es' & L Y. Qed.

Lemma low_stack r : forall d N L, pos r -> 1 <= N ->
  block_in d L (Streams.tl (Yt r N)) -->* leave d L (Yt r (2*N+1+sum r)).
Proof.
  induction r as [|a r IH]; intros d N L Hr HN; cbn [Yt]; rewrite ?sum_cons.
  - destruct N as [|n]; [lia|]. follow (low1_end d n L).
    fit (pops (Yt []) n (trip_Y []) 0 3 (frame d L)). cbn [Yt]. rewrite P_add.
    replace (2*S n+1+sum []) with (S (n+(n+2))) by (change (sum []) with O; lia).
    replace (n+(n+3)) with (S (n+(n+2))) by lia.
    apply (low_pop d L (P (n+(n+2)) (1>>0inf))).
  - inversion Hr as [|? ? Ha Hr']; subst. destruct a as [|a]; [lia|].
    evstep_to (block_in false (El (S a) (frame d L)) (Streams.tl (Yt r N))).
    { destruct (Yt_pos r N Hr' HN) as (Y & -> & _). apply low1. }
    follow (IH false N (El (S a) (frame d L)) Hr' HN).
    fit (popY (S a) 0 r (2*N+1+sum r) (frame d L)).
    replace (2*N+1+(S a+sum r)) with (S a+(2*N+1+sum r)) by lia.
    apply (low_pop d L (P a (S_ (Yt r (S a+(2*N+1+sum r)))))).
Qed.
Lemma trip_V r N : pos r -> 1 <= N -> Trip (V r N) (S_ (Yt r (2*N+1+sum r))).
Proof. intros; split; [eexists; reflexivity|intro L; apply (low_stack r true); assumption]. Qed.

(* a round starts here: level m, counter j, blocks r, last block N *)
Definition X m j r N := LT (Ml (Dl (v m) (rest m))) (P j (S_ (Yt r N))).

Lemma X_of_PT L W : PT ([0;0] *> Ml L) W -->* LT (Ml L) W.
Proof. es' & L W. Qed.
Lemma s11 e L Y : S11 (Dl 1 L) (P (S e) Y) -->* CV ([0;0] *> Ml L) (P (S e) Y).
Proof. es' e & L Y. Qed.
Lemma finish_ m e r N : pos r -> 4 <= N ->
  S11 (Dl (S (v m)) (rest m)) (P (S e) (S_ (Yt r N))) -->* X m (S e) (r++[N]) (N + e + sum r).
Proof.
  intros Hr HN. follow (s11 e (Dl (v m) (rest m)) (S_ (Yt r N))).
  follow (conv (S e::r) N (0>>Ml (Dl (v m) (rest m))) ltac:(constructor; [lia|exact Hr]) HN).
  follow (X_of_PT (Dl (v m) (rest m)) (Yt ((S e::r)++[N]) (N - 1 + sum (S e::r)))).
  unfold X. cbn [Yt List.app]; rewrite ?sum_cons. fin.
Qed.
Lemma pos_app r N : pos r -> pos (r ++ [S N]).
Proof. intro H. apply Forall_app; split; [exact H|constructor; [lia|constructor]]. Qed.
Lemma sum_snoc r N : sum (r ++ [N]) = sum r + N.
Proof. rewrite list_sum_app, sum_cons. change (sum []) with O. lia. Qed.
Ltac slia := rewrite ?sum_snoc, ?sum_cons, ?sum_snoc in *; vlia.
Ltac done_ := unfold X; cbn [Yt List.app]; rewrite ?P_add; apply evstep_refl'; repeat (f_equal; try slia).

(* the counter is at least two above its level: one level up *)
Lemma up m e r N : pos r -> 3 <= N ->
  X m (v m + S (S e)) r N -->* X (S m) (S e) (r++[S N]) (S N + e + sum r).
Proof.
  intros Hr HN. follow (up_pass m (S e) _ _ (trip_S _ _ (trip_Y r N))).
  apply finish_; [exact Hr|lia].
Qed.
Lemma split_D n k L : Dl (n+k) L = Dl n (Dl k L).
Proof. symmetry. apply lpow_add'. Qed.
(* a zigzag over the marker in front of the stack *)
Lemma T_zig n r N i L : pos r -> 1 <= N ->
  LT (Dl (S (S n)) L) (P i (T (S_ (Yt r N)))) -->* LT L (P (i+3+n) (S_ (Yt r (2*N+1+sum r+n)))).
Proof.
  intros Hr HN. fit (zig _ _ (Dl (S n) L) (trip_P i _ _ (trip_TS r N Hr HN))).
  fit (zig _ _ (Dl n L) (trip_P (1+(i+1)) _ _ (trip_V r N Hr HN))).
  fit (zigY n (1+(1+(i+1))) r (2*N+1+sum r) L). fin.
Qed.
(* at least two below its level: two levels down *)
Lemma down m j q r N : pos r -> 1 <= N -> v (S (S m)) = j + S (S q) ->
  X (S (S m)) j r N -->* X m (v (S (S m)) + j + 2) r (2*N + sum r + q + 1).
Proof.
  intros Hr HN Hq. unfold X at 1. rewrite Hq at 1. rewrite split_D.
  fit (mark (Dl j (Dl (S (S q)) (rest (S (S m))))) (P j (S_ (Yt r N)))).
  replace (P j (S_ (Yt r N))) with (P (j+O) (S_ (Yt r N))) by (f_equal; f_equal; lia).
  fit (zigT j 1 0 (Dl (S (S q)) (rest (S (S m)))) (S_ (Yt r N))).
  fit (T_zig q r N (1+2*j) (rest (S (S m))) Hr HN). rewrite rest_SS. done_.
Qed.
(* one below: two levels down and one up *)
Lemma below m j e r N : pos r -> 2 <= N -> v (S (S m)) = S j -> 2 * v (S (S m)) + 1 = v m + S (S e) ->
  X (S (S m)) j r N -->* X (S m) (S e) (r ++ [2*N+1+sum r]) (2*N + 1 + sum r + e + sum r).
Proof.
  intros Hr HN Hj He. unfold X at 1. rewrite Hj at 1. replace (S j) with (j+1) by lia. rewrite split_D.
  fit (mark (Dl j (Dl 1 (rest (S (S m))))) (P j (S_ (Yt r N)))).
  replace (P j (S_ (Yt r N))) with (P (j+O) (S_ (Yt r N))) by (f_equal; f_equal; lia).
  fit (zigT j 1 0 (Dl 1 (rest (S (S m)))) (S_ (Yt r N))).
  fit (zig _ _ (rest (S (S m))) (trip_P (1+2*j) _ _ (trip_TS r N Hr ltac:(lia)))).
  rewrite rest_SS. replace (S (1+2*j+1)) with (v m + S (S e)) by lia.
  fit (up_pass m (S e) _ _ (trip_V r N Hr ltac:(lia))).
  apply finish_; [exact Hr|lia].
Qed.
(* at its level: one level down, and the first block joins the counter *)
Lemma eat0 n L X' Z : Trip X' (1>>Z) ->
  S11 (Dl 1 L) (P (S n) (T ([0;1;0;0] *> X'))) -->* PT (El (S n) ([0;0] *> Ml L)) (P 1 (1>>Z)).
Proof.
  intros [_ H]. by_trip (H ([0;1;0;1;1;1;0] *> El (S n) ([0;0] *> Ml L))).
  - es' n & L X'.
  - generalize (El (S n) ([0;0] *> Ml L)) as K; intro K. es' & K Z.
Qed.
Lemma eat m a r N : pos r -> 1 <= a -> 1 <= N ->
  X (S m) (v (S m)) (a::r) N -->* X m (v (S (S m)) + 1 + a) r (N + v (S (S m)) + 2).
Proof.
  intros Hr Ha HN. destruct a as [|a]; [lia|]. pose proof (v_le m). unfold X at 1. cbn [Yt].
  follow (mark (Dl (v (S m)) (rest (S m))) (P (v (S m)) (S_ (Yt (S a::r) N)))).
  replace (P (v (S m)) (S_ (Yt (S a::r) N))) with (P (v (S m)+O) (S_ (Yt (S a::r) N))) by (f_equal; f_equal; lia).
  fit (zigT (v (S m)) 1 0 (rest (S m)) (S_ (Yt (S a::r) N))).
  fit (pass m (1+2*v (S m)) (v (S (S m))) _ _ ltac:(vlia) ltac:(vlia) (trip_TS (S a::r) N ltac:(constructor; assumption) HN)).
  pose proof (trip_P a _ _ (trip_S _ _ (trip_Y r N))) as Ht. destruct (Ht) as [[Z HZ] _]. rewrite HZ in Ht.
  replace (v (S (S m)) + 1) with (S (v (S (S m)))) by lia.
  follow (eat0 (v (S (S m))) (Dl (v m) (rest m)) _ Z Ht). rewrite <-HZ.
  fit (popY (S (v (S (S m)))) (1+a) r (S N) ([0;0] *> Ml (Dl (v m) (rest m)))).
  follow (X_of_PT (Dl (v m) (rest m)) (P (1 + a + S (v (S (S m)))) (S_ (Yt r (S (v (S (S m))) + S N))))). done_.
Qed.

(* a used-up counter in front of a first block a *)
Lemma used0 r N m Z : v m <> 0%nat -> 3 <= N -> pos r -> Yt r (S N) = 1>>Z ->
  S11 (Dl (S (v m)) (rest m)) (S_ (Yt r (S N))) -->* LT (Dl (v m) (rest m)) (P 1 (S_ (T (Yt (r++[S N]) (N + sum r))))).
Proof.
  intros Hm HN Hr HZ. destruct (v m) as [|w]; [lia|].
  set (K := Dl (S w) (rest m)).
  evstep_to (CV (0>>[0;1;0;0;0;1;0;1;1;1;0;0;0] *> K) (Yt r (S N))).
  { rewrite HZ. change (Dl (S (S w)) (rest m)) with (Dl 1 (0>>Streams.tl K)). change K with (0>>Streams.tl K) at 2.
    generalize (Streams.tl K) as L; intro L. es' & L Z. }
  follow (conv r (S N) ([0;1;0;0;0;1;0;1;1;1;0;0;0] *> K) Hr ltac:(lia)).
  replace (S N - 1 + sum r) with (N + sum r) by lia.
  destruct (Yt_pos (r++[S N]) (N+sum r) (pos_app r N Hr) ltac:(lia)) as (Y & -> & _).
  generalize K as L; intro L. es' & L Y.
Qed.
Lemma v_pos m : v (S m) <> 0%nat.
Proof. induction m; [discriminate|vlia]. Qed.
Lemma used m a r N : pos r -> 1 <= a -> 3 <= N ->
  X m (v m + 1) (a::r) N -->*
  LT (Dl (v (S m)) (rest (S m))) (P 1 (S_ (T (P a (S_ (Yt (r++[S N]) (N + a + sum r))))))).
Proof.
  intros Hr Ha HN. assert (Hr' : pos (a::r)) by (constructor; assumption).
  follow (up_pass m O _ _ (trip_S _ _ (trip_Y (a::r) N))).
  destruct (Yt_pos (a::r) (S N) Hr' ltac:(lia)) as (Y & HY & _).
  follow (used0 (a::r) N (S m) _ (v_pos m) HN Hr' HY). cbn [Yt List.app]. rewrite sum_cons. done_.
Qed.

(* a small first block: one level down, the first block grows by one, and there is a new last block *)
Lemma bump m a q r N : pos r -> 1 <= a -> 3 <= N -> v (S (S m)) = a + S (S q) ->
  X (S m) (v (S m) + 1) (a::r) N -->*
  X m (v (S (S m)) + 1) (S a::r++[S N]) (3*N + 3*sum r + a + v (S (S m))).
Proof.
  intros Hr Ha HN Hq. pose proof (pos_app r N Hr) as Hr2.
  follow (used (S m) a r N Hr Ha HN). set (N2 := N + a + sum r). assert (HN2 : 1 <= N2) by lia.
  rewrite Hq at 1. rewrite split_D. set (L := rest (S (S m))).
  replace (P a (S_ (Yt (r++[S N]) N2))) with (P (a+O) (S_ (Yt (r++[S N]) N2))) by (f_equal; f_equal; lia).
  follow (zigST a 1 O O (Dl (S (S q)) L) (S_ (Yt (r++[S N]) N2))).
  fit (zig _ _ (Dl (S q) L) (trip_P (1+a) _ _ (trip_S _ _ (trip_P (O+a) _ _ (trip_TS (r++[S N]) N2 Hr2 HN2))))).
  fit (zig _ _ (Dl q L) (trip_P (1+(1+a)) _ _ (trip_S _ _ (trip_P (a+1) _ _ (trip_V (r++[S N]) N2 Hr2 HN2))))).
  fit (zigY q (1+(1+(1+a))) (a+1::r++[S N]) (2*N2+1+sum (r++[S N])) L).
  unfold L, N2. rewrite rest_SS. done_.
Qed.

(* zigzags over n1 words, the end of a block and n2 + 1 more words *)
Lemma zigs2 (Y:nat->side) n1 n2 i L : (forall k, Trip (Y k) (Y (S k))) ->
  LT (Dl n1 (Ew (Dl (S n2) L))) (P i (Y O)) -->* LT L (P (S n2) (S_ (P (i+n1) (Y (n1+n2+1))))).
Proof.
  intro H. fit (zigs Y n1 H i O (Ew (Dl (S n2) L))).
  fit (zigE _ _ (Dl n2 L) (trip_P (i+n1) _ _ (H (n1+O)))).
  fit (zigs (fun k => S_ (P (i+n1) (Y (S (n1+O)+k)))) n2 (fun k => trip_S _ _ (trip_P _ _ _ (eq_rect_r (fun x => Trip _ (Y x)) (H _) (Nat.add_succ_r _ _)))) 1 O L).
  done_.
Qed.
(* the right tape while the marker T moves through a block k, after n trips *)
Definition W k r N n := if n <=? k then P n (T (P (k-n) (S_ (Yt r N)))) else
  if n =? S k then P (S k) (V r N) else P (S k) (S_ (Yt r (2*N+1+sum r+(n-k-2)))).
Lemma trip_W k r N n : pos r -> 1 <= N -> Trip (W k r N n) (W k r N (S n)).
Proof.
  intros Hr HN. unfold W.
  destruct (Nat.leb_spec n k), (Nat.leb_spec (S n) k), (Nat.eqb_spec (S n) (S k)), (Nat.eqb_spec n (S k)); try lia.
  - replace (k-n) with (S (k-S n)) by lia. rewrite <-(Nat.add_1_r n), <-(P_add n 1). apply trip_P, trip_T.
  - replace (k-n) with O by lia. replace (S k) with (n+1) by lia. rewrite <-(P_add n 1). apply trip_P, trip_TS; assumption.
  - replace (S n-k-2) with O by lia. rewrite Nat.add_0_r. apply trip_P, trip_V; assumption.
  - replace (2*N+1+sum r+(S n-k-2)) with (S (2*N+1+sum r+(n-k-2))) by lia. apply trip_P, trip_S, trip_Y.
Qed.
(* the conversion of a block with the marker in it *)
Lemma convT Y Y' k L : Trip Y Y' ->
  CV (0>>[0;1;0] *> L) (P (S k) (T Y)) -->* S11 (Dl (S k) ([1;0] *> L)) Y'.
Proof.
  trip Z H. follow (crossA (S k) (0>>[0;1;0] *> L) (T Y)).
  change (El (S k) (0>>[0;1;0] *> L)) with ([0;0;0;1;0] *> El k (0>>[0;1;0] *> L)).
  by_trip (H ([0;1;0] *> El (S k) (0>>[0;1;0] *> L))).
  - change (El (S k) (0>>[0;1;0] *> L)) with ([0;0;0;1;0] *> El k (0>>[0;1;0] *> L)).
    generalize (El k (0>>[0;1;0] *> L)) as K; intro K. es' & K Y.
  - es' k & L Z.
Qed.
Lemma conv1' k L Y : (exists Z, Y = P 1 Z) -> CV (0>>L) (P (S k) (S_ Y)) -->* CV (0>>[0;1;0] *> El (S k) (0>>L)) Y.
Proof. intros [Z ->]. apply conv1. Qed.

Lemma rot n L : [1;0] *> El n ([0;0] *> L) = Ew (Dl n L).
Proof. induction n as [|n IH]; [reflexivity|]. change ([1;0;0;0;0] *> [1;0] *> El n ([0;0] *> L) = [1;0;0;0;0] *> Ew (Dl n L)). rewrite IH. reflexivity. Qed.

(* a pass over the levels up to m when the marker is c words deep in a block that goes on for k+1 more words *)
Lemma cut m c e k r N : pos r -> 3 <= N ->
  S11 (Dl (S (v m)) (rest m)) (P (S e) (S_ (P (S c) (T (P (S k) (S_ (Yt r N))))))) -->*
  LT (Dl c (Ew (Dl (S e) (Ml (Dl (v m) (rest m)))))) (P 1 (W (S k) (r++[S N]) (N + S k + sum r) O)).
Proof.
  intros Hr HN. set (R := Dl (v m) (rest m)).
  follow (s11 e R (S_ (P (S c) (T (P (S k) (S_ (Yt r N))))))).
  follow (conv1' e (0>>Ml R) (P (S c) (T (P (S k) (S_ (Yt r N))))) (ex_intro _ _ eq_refl)).
  follow (convT _ _ c (El (S e) ([0;0] *> Ml R)) (trip_P (S k) _ _ (trip_S _ _ (trip_Y r N)))).
  rewrite rot. change (Dl (S c) (Ew (Dl (S e) (Ml R)))) with (Dl 1 (Dl c (Ew (Dl (S e) (Ml R))))).
  follow (s11 k (Dl c (Ew (Dl (S e) (Ml R)))) (S_ (Yt r (S N)))).
  follow (conv (S k::r) (S N) (0>>Ml (Dl c (Ew (Dl (S e) (Ml R))))) ltac:(constructor; [lia|exact Hr]) ltac:(lia)).
  replace (S N - 1) with N by lia.
  follow (X_of_PT (Dl c (Ew (Dl (S e) (Ml R)))) (Yt ((S k::r)++[S N]) (N + sum (S k::r)))).
  follow (mark (Dl c (Ew (Dl (S e) (Ml R)))) (Yt ((S k::r)++[S N]) (N + sum (S k::r)))).
  unfold W. cbn [Nat.leb]. done_.
Qed.

Notation r3 a r N := ((r ++ [S N]) ++ [S (N + a + sum r)]).
Definition N3 m a r N := N + a + sum r + (a - v (S m) - 1) + sum (r ++ [S N]).

(* a hard round cuts the first block a in two; W shows the right part after the zigzags up to level m *)
Lemma hard_trips m a r N : pos r -> 3 <= N -> v (S m) + 2 <= a ->
  X m (v m + 1) (a::r) N -->* LT (Ml (Dl (v m) (rest m)))
    (P (v m + 2) (S_ (P (v (S m) + 1) (W (a - v (S m) - 1) (r3 a r N) (N3 m a r N) (v (S m) + v m + 2))))).
Proof.
  intros Hr HN Ha. pose proof (pos_app r N Hr) as Hr2. pose proof (v_le m).
  follow (used m a r N Hr ltac:(lia) HN). set (N2 := N + a + sum r).
  destruct (Nat.le_exists_sub _ _ Ha) as (k & Hk & _).
  replace (P a (S_ (Yt (r++[S N]) N2))) with (P (v (S m) + (k+2)) (S_ (Yt (r++[S N]) N2))) by (f_equal; f_equal; lia).
  fit (zigST (v (S m)) 1 O (k+2) (rest (S m)) (S_ (Yt (r++[S N]) N2))).
  replace (k+2) with (S (S k)) by lia.
  fit (pass m (1+v (S m)) (S (S (v m))) _ _ ltac:(lia) ltac:(vlia) (trip_S _ _ (trip_P (O+v (S m)) _ _ (trip_T (S k) (S_ (Yt (r++[S N]) N2)))))).
  replace (v (S m)+1) with (S (v (S m))) by lia.
  follow (cut m (v (S m)) (S (v m)) k (r++[S N]) N2 Hr2 ltac:(lia)).
  fit (zigs2 _ (v (S m)) (S (v m)) 1 (Ml (Dl (v m) (rest m))) (fun n => trip_W (S k) (r3 a r N) (N2 + S k + sum (r++[S N])) n (pos_app _ _ Hr2) ltac:(lia))).
  unfold N3. fold N2. replace (a - v (S m) - 1) with (S k) by lia. done_.
Qed.
Lemma W_end k r N n : k + 2 <= n -> W k r N n = P (S k) (S_ (Yt r (2*N+1+sum r+(n-k-2)))).
Proof. intro H. unfold W. destruct (Nat.leb_spec n k), (Nat.eqb_spec n (S k)); try lia; reflexivity. Qed.
Lemma W_in k r N n : n <= k -> W k r N n = P n (T (P (k-n) (S_ (Yt r N)))).
Proof. intro H. unfold W. destruct (Nat.leb_spec n k); [reflexivity|lia]. Qed.

(* a first block between v (m+1) + 2 and v (m+3) - 3 *)
Lemma mid m a r N : pos r -> 3 <= N -> v (S m) + 2 <= a -> a + 3 <= v (S (S (S m))) ->
  X m (v m + 1) (a::r) N -->* X m (v m + 2) (S a::r3 a r N) (6*N + 6*sum r + 4*a + v m + 4).
Proof.
  intros Hr HN Ha Ha2. follow (hard_trips m a r N Hr HN Ha). rewrite W_end by vlia. unfold N3. done_.
Qed.

(* a first block b + 1 + z beyond the next level b = v (m+3) *)
Notation N4 m z a r N := (N3 m a r N + (z+1) + sum (r3 a r N)).
Lemma far m z a r N : pos r -> 3 <= N -> a = v (S (S (S m))) + 1 + z ->
  X m (v m + 1) (a::r) N -->* LT (Ml (Dl (v (S m)) (rest (S m))))
    (P 1 (S_ (P (v (S (S (S m)))) (W (z+1) (r3 a r N ++ [S (N3 m a r N)]) (N4 m z a r N) (v (S (S (S m)))))))).
Proof.
  intros Hr HN Ha. pose proof (pos_app _ (N + a + sum r) (pos_app r N Hr)) as Hr3.
  follow (hard_trips m a r N Hr HN ltac:(vlia)). rewrite W_in by vlia. set (N' := N3 m a r N).
  assert (HN' : 3 <= N') by (unfold N', N3; lia).
  destruct (v (S (S (S m)))) as [|c] eqn:Hc; [vlia|].
  replace (a - v (S m) - 1 - (v (S m) + v m + 2)) with (S (z+1)) by vlia. rewrite ?P_add.
  replace (v (S m) + 1 + (v (S m) + v m + 2)) with c by vlia.
  fit (up_pass m 1 _ _ (trip_S _ _ (trip_P c _ _ (trip_T (z+1) (S_ (Yt (r3 a r N) N')))))).
  replace (c+1) with (S c) by lia. replace (z+1) with (S z) by lia.
  follow (cut (S m) c O z (r3 a r N) N' Hr3 HN').
  fit (zigs2 _ c O 1 (Ml (Dl (v (S m)) (rest (S m)))) (fun n => trip_W (S z) (r3 a r N ++ [S N']) (N' + S z + sum (r3 a r N)) n (pos_app _ _ Hr3) ltac:(lia))).
  done_.
Qed.
(* a first block between v (m+3) + 1 and 2 v (m+3) - 2 *)
Lemma upper m z a r N : pos r -> 3 <= N -> a = v (S (S (S m))) + 1 + z -> z + 3 <= v (S (S (S m))) ->
  X m (v m + 1) (a::r) N -->* X (S m) 1 (S a::r3 a r N ++ [S (N3 m a r N)])
    (2*N4 m z a r N + 1 + sum (r3 a r N ++ [S (N3 m a r N)]) + (v (S (S (S m))) - z - 3)).
Proof.
  intros Hr HN Ha Hz. follow (far m z a r N Hr HN Ha). rewrite W_end by lia. done_.
Qed.

(* a trip that meets the marker in a block that is being used up halts *)
Lemma trip_halts k L Y : halts tm ([0;0;0] *> L {{A}}> T ([0;1;0;0] *> P (S k) (T (1>>Y)))).
Proof.
  eapply halts_evstep with (c' := [1;0;1;0;1;1] *> [0;1;0;1;1]^^(S k) *> [0;1;0;1;1;0;0] *> L {{F}}> 1>>Y).
  - apply halted_halts. reflexivity.
  - es' k & L Y.
Qed.
Lemma trips_halt i : forall k L Y, halts tm ([0;0;0] *> L {{A}}> P i (T ([0;1;0;0] *> P (S k) (T (1>>Y))))).
Proof.
  induction i as [|i IH]; intros; [apply trip_halts|].
  eapply halts_evstep; [apply (IH k ([0;1;0;1;1] *> L) Y)|].
  change (P (S i) ?X) with (P 1 (P i X)). generalize (P i (T ([0;1;0;0] *> P (S k) (T (1>>Y))))) as Z; intro Z. es' & L Z.
Qed.

(* a first block of at least 2 v (m+3), at a level of at least 1 *)
Lemma fatal m z r N : pos r -> 3 <= N ->
  halts tm (X (S m) (v (S m) + 1) (2 * v (S (S (S (S m)))) + z :: r) N).
Proof.
  intros Hr HN. set (b := v (S (S (S (S m))))). pose proof (v_pos m).
  assert (Hq : exists q, v (S (S m)) = S (S (S q))) by (exists (v (S (S m)) - 3); vlia).
  assert (Hb : 6 <= b) by (unfold b; vlia). destruct Hq as [q Hq].
  eapply halts_evstep; [|apply (far (S m) (b - 1 + z) _ r N Hr HN); fold b; lia].
  fold b. rewrite W_in by lia. rewrite P_add.
  replace (b - 1 + z + 1 - b) with z by lia. replace (b + b) with (1 + S (2*b-2)) by lia. rewrite <-P_add.
  generalize (2*b-2) as c; intro c.
  match goal with |- context[P z (S_ ?Y)] => assert (HZ : exists Z, P z (S_ Y) = 1>>Z) by (destruct z; eexists; reflexivity) end.
  destruct HZ as [Z ->]. rewrite Hq. generalize (rest (S (S m))) as L; intro L.
  apply halts_evstep with (c' := LT (Dl 1 (Dl q L)) (P 5 (T ([0;1;0;0] *> P (S c) (T (1>>Z)))))).
  - eapply halts_evstep; [apply (trips_halt 5 c ([0;1;0;1;1;1;0;0;0] *> Dl q L) Z)|].
    generalize (P 5 (T ([0;1;0;0] *> P (S c) (T (1>>Z))))) as K; intro K. generalize (Dl q L) as M; intro M. es' & M K.
  - fit (mark (Dl (S (S (S q))) L) (P 1 (S_ (P 1 (P (S c) (T (1>>Z))))))).
    fit (zig _ _ (Dl (S (S q)) L) (trip_P 1 _ _ (trip_T O (S_ (P 1 (P (S c) (T (1>>Z)))))))).
    follow (zig _ _ (Dl (S q) L) (trip_P 3 _ _ (trip_TS1 (P (S c) (T (1>>Z)))))). fin.
Qed.

Ltac solve_pos := unfold pos in *; repeat match goal with
  | |- Forall _ [] => constructor | |- Forall _ (_::_) => constructor
  | |- Forall _ (_++_) => apply Forall_app; split | H : ?P |- ?P => exact H end; try lia.
(* the first round starts of the runs from blank tape in states A and C *)
Ltac enter q fuel := unfold X; with_strategy transparent [v rest] cbv [v rest Nat.add Yt lpow Str_app List.app];
  match goal with |- _ -->* ?x => change (cconfig_to_config ([],[],0%sym,q) -->* x) end;
  repeat rewrite Str_cons_def; repeat rewrite <-Str_app_assoc; repeat rewrite simpl_directed_head_r;
  repeat rewrite l_const0_app_nil; repeat rewrite config_to_cconfig;
  apply cconfig_evstep_dec_spec with (n:=N.to_nat fuel); vm_compute; reflexivity.
Ltac mirror ren H := let Hd := fresh in intro Hd; refine (perm_halts (flip tm) _ ren _ (0inf {{0}} 0inf)%sym _ (flip_halts _ _ (H Hd)));
  split; intros q s; destruct q, s; cbv; intros; try congruence; match goal with H : _ = _ |- _ => injection H as <- <- <-; reflexivity end.
End Tape.

Module Rounds.
Import Individual62 Tape List Bool.
(* Exact prefix, then the writer only. A long climb writes equal-parity
   pairs of approximate sizes 3 B and 4 B, multiplying B by eight. *)
Open Scope Z_scope.
Open Scope list_scope.

(* The rounds on integers *)
Definition V m := Z.of_nat (v (Z.to_nat m)).
Notation sm := (fold_right Z.add 0).
Notation pz := (Forall (Z.le 0)).
Lemma V_rec m : 0 <= m -> V (m+2) = V (m+1) + V m + 2.
Proof. intro H. unfold V. replace (Z.to_nat (m+2)) with (S (S (Z.to_nat m))) by lia.
  replace (Z.to_nat (m+1)) with (S (Z.to_nat m)) by lia. rewrite v_SS. lia. Qed.
Lemma V_ge m : 0 <= V m. Proof. unfold V. lia. Qed.
Lemma sm_nat r : pz r -> list_sum (map Z.to_nat r) = Z.to_nat (sm r) /\ 0 <= sm r.
Proof. induction 1 as [|a r Ha Hr IH]; [split; reflexivity|]. cbn [map fold_right]. rewrite sum_cons.
  destruct IH as [-> ?]. lia. Qed.
Lemma sm_app r s : sm (r++s) = sm r + sm s.
Proof. induction r; cbn [fold_right List.app]; lia. Qed.
Lemma V_rec1 m : 0 <= m -> V (m+3) = V (m+2) + V (m+1) + 2.
Proof. intro Hm. pose proof (V_rec (m+1) ltac:(lia)) as H. replace (m+1+2) with (m+3) in H by lia.
  replace (m+1+1) with (m+2) in H by lia. exact H. Qed.
Lemma V_S m : 0 <= m -> V m <= V (m+1).
Proof. intro H. unfold V. pose proof (v_le (Z.to_nat m)). replace (Z.to_nat (m+1)) with (S (Z.to_nat m)) by lia. lia.
  Qed.
Ltac pzs := repeat first [assumption | apply Forall_nil | apply Forall_cons | apply Forall_app; split]; try lia.

Definition stop m j r N := halts tm (X m j r N).
Definition DM m j r N := let R:=map Z.to_nat r in
  pos R -> (3<=Z.to_nat N)%nat -> stop (Z.to_nat m) (Z.to_nat j) R (Z.to_nat N).
Definition DT m j r := DM m j r (sm r+j-1).

Lemma advance m j r N i m' j' r' N' :
  X m i r N -[tm]->* X m' j' r' N' -> j=i ->
  stop m' j' r' N' -> stop m j r N.
Proof. intros A -> B. exact (halts_evstep _ _ _ B A). Qed.
Lemma stop_eq m j r N m' j' r' N' :
  stop m' j' r' N' -> m=m' -> j=j' -> r=r' -> N=N' -> stop m j r N.
Proof. now intros A -> -> -> ->. Qed.
Lemma sm_pz l : pz l -> 0 <= sm l. Proof. intro H. apply (sm_nat l H). Qed.

Ltac ar := unfold Tape.N3; rewrite ?list_sum_app, ?sum_cons, ?list_sum_app, ?sum_cons; change (list_sum []) with O;
  cbn [fold_right]; vlia.
Ltac nos m r Hr :=
  let P:=fresh in let N:=fresh in
  pose proof (sm_nat r Hr) as P;
  unfold DT,DM in *; cbv zeta in *; cbn [map fold_right] in *;
  unfold V in *;
  try replace (Z.to_nat (m+4)) with (S (S (S (S (Z.to_nat m))))) in * by lia;
  try replace (Z.to_nat (m+3)) with (S (S (S (Z.to_nat m)))) in * by lia;
  try replace (Z.to_nat (m+2)) with (S (S (Z.to_nat m))) in * by lia;
  try replace (Z.to_nat (m+1)) with (S (Z.to_nat m)) in * by lia;
  let L:=fresh in intros L N; try (lazymatch type of L with pos (_::_) => inversion L; subst end).
Ltac stepby R := eapply advance; [apply R; try assumption; try (solve_pos; fail); try ar|ar|].
Ltac ustep :=
  match goal with |- stop ?m ?j ?r ?n =>
    stepby (up m (j-v m-2)%nat r n) end.
Ltac endby G :=
  eapply stop_eq; [apply G|..]; rewrite ?map_app, ?sm_app; cbn [map fold_right]; cbn [List.app]; repeat (rewrite <-app_assoc; cbn [List.app]);
    try (solve_pos;fail); try ar; repeat (f_equal; try ar).

Section Round.
Variables (m:Z) (r:list Z).
Hypothesis (Hm:0<=m) (Hr:pz r).
Lemma t_up j : V m + 2 <= j -> DT (m+1) (j - V m - 1) (r ++ [sm r + j]) -> DT m j r.
Proof. intros J G. nos m r Hr. ustep. endby G. Qed.
Lemma t_climb j : 2<=m -> 1<=j<V m ->
  DT m (j+2) (r++[3*sm r+j+V m-2; 4*sm r+2*j+V (m+1)-1]) -> DT m j r.
Proof.
  intros M J G. destruct (Z.eq_dec (V m) (j+1)); nos m r Hr;
    replace (Z.to_nat m) with (S(S(Z.to_nat (m-2)))) in * by lia.
  - stepby (below (Z.to_nat (m-2)) (Z.to_nat j) (2*v(S(S(Z.to_nat (m-2))))-v(Z.to_nat (m-2))-1)%nat).
    ustep. endby G.
  - stepby (down (Z.to_nat (m-2)) (Z.to_nat j) (v(S(S(Z.to_nat (m-2))))-Z.to_nat j-2)%nat).
    ustep. ustep. endby G.
Qed.
Lemma t_eat a : 1<=m -> 0 <= a -> let b := a + sm r + V m + V (m+1) + 2 in let c := sm r + b + a + V m + 2 in
  DT (m+1) (a+1) (r ++ [b; c]) -> DT m (V m) (a::r).
Proof.
  intros M A. cbv zeta. intro G. nos m r Hr.
  replace (Z.to_nat m) with (S (Z.to_nat (m-1))) in * by lia. stepby eat. ustep. ustep. endby G.
Qed.
Lemma t_bump a : 1<=m -> 0 <= a -> a + 2 <= V (m+1) -> let s := a + sm r in let b := s + V m + 1 in let c :=
  3 * (s + V m) + 3 * sm r + a + V (m+1) + 1 in
  let d := s + 1 + b + c + V m + 2 in DT (m+1) 1 (a+1 :: r ++ [b; c; d]) -> DT m (V m + 1) (a::r).
Proof.
  intros M A I. cbv zeta. intro G. nos m r Hr.
  replace (Z.to_nat m) with (S (Z.to_nat (m-1))) in * by lia.
  stepby (bump (Z.to_nat (m-1)) (Z.to_nat a) (v(S(S(Z.to_nat (m-1))))-Z.to_nat a-2)%nat). ustep. ustep. endby G.
Qed.
Lemma t_mid a : V (m+1) + 2 <= a -> a + 3 <= V (m+3) -> let s := a + sm r in let b := s + V m + 1 in let c :=
  2 * s + V m + 1 in
  let d := 6 * (s + V m) + 6 * sm r + 4 * a + V m + 5 in DT (m+1) 1 (a+1 :: r ++ [b; c; d]) -> DT m (V m + 1) (a::r).
Proof.
  intros A I. cbv zeta. intro G. nos m r Hr. stepby mid. ustep. endby G.
Qed.
End Round.
Lemma t_upper m r a : 1 <= m -> pz r -> V (m+3) + 1 <= a -> a + 2 <= 2 * V (m+3) -> 3 <= V (m+1) -> let s :=
  a + sm r in let w := V m in let b := s + w + 1 in let c := 2 * s + w + 1 in
  let d := 4 * s + 2 * w + 1 - V (m+1) in
  let N := 24 * s - 2 * a + 12 * w + 6 - 3 * V (m+1) in
  let t := s + 1 + b + c + d in
  let y := 2 * N + t + V (m+1) - 1 in let z := 2 * N + 2 * t + V (m+1) + w + 3 in
  DT (m+1) 3 (a+1 :: r ++ [b; c; d; y; z]) -> DT m (V m + 1) (a::r).
Proof.
  intros H Hr L U W. cbv zeta. intro G. nos m r Hr.
  replace (Z.to_nat m) with (S (Z.to_nat (m-1))) in * by lia.
  stepby (upper (S (Z.to_nat (m-1))) (Z.to_nat a - v(S(S(S(S(Z.to_nat (m-1))))))-1)%nat (Z.to_nat a)).
  stepby (down (Z.to_nat (m-1)) 1 (v(S(S(Z.to_nat (m-1))))-3)%nat).
  ustep. ustep. endby G. solve_pos; vlia.
Qed.
Open Scope Z_scope.
Open Scope list_scope.

(* Reading only depends on the front, even when new blocks are created. *)
Definition RD m j l := forall z N, pos (map Z.to_nat l++z) -> (3<=N)%nat ->
  stop (Z.to_nat m) (Z.to_nat j) (map Z.to_nat l++z) N.
Ltac front m l Hl :=
  let z:=fresh "z" in let n:=fresh "n" in intros z n;
  nos m l Hl; cbn [List.app] in *;
  repeat match goal with L:pos (_::_) |- _ => inversion L; clear L; subst end;
  try match goal with P : Forall _ (_++_) |- _ => apply Forall_app in P as [? ?] end;
  try match goal with P : pos (_++_) |- _ => apply Forall_app in P as [? ?] end.
Ltac doneR G :=
  cbn [List.app]; repeat (rewrite <-app_assoc; cbn [List.app]);
  match goal with |- stop _ _ ?r ?n =>
    lazymatch r with
    | _::(_++?z) => specialize (G z n)
    | _++?z => specialize (G z n) end
  end; cbn [map List.app] in G; eapply stop_eq; [apply G|..];
    try solve [solve_pos; ar | ar | f_equal; lia | reflexivity].

Lemma r_up m x l : 0<=m -> 0<=x -> pz l -> V m+2<=x ->
  RD (m+1) (x-V m-1) l -> RD m x l.
Proof. intros M J L X G. front m l L. ustep. doneR G. Qed.

Section Read.
Variables (m:Z) (l:list Z).
Hypothesis (Hm:0<=m) (Hl:pz l).
Lemma r_turn x : 1<=x -> x+1<=V (m+2) -> RD (m+2) (x+2) l -> RD (m+2) x l.
Proof.
  intros I J G. destruct (Z.eq_dec (V (m+2)) (x+1)); front m l Hl.
  - stepby (below (Z.to_nat m) (Z.to_nat x) (2*v(S(S(Z.to_nat m)))-v(Z.to_nat m)-1)%nat).
    ustep. doneR G.
  - stepby (down (Z.to_nat m) (Z.to_nat x) (v(S(S(Z.to_nat m)))-Z.to_nat x-2)%nat).
    ustep. ustep. doneR G.
Qed.
(* below its level the counter climbs to the level or one more *)
Lemma r_climb x : 1 <= x <= V (m+2) -> RD (m+2) (if eqb (Z.odd x) (Z.odd (V (m+2))) then V (m+2) else
  V (m+2) + 1) l -> RD (m+2) x l.
Proof.
  intros H G. remember (Z.to_nat (V (m+2) - x)) as k eqn:Ek. revert x H G Ek.
  induction k as [k IH] using (well_founded_induction Wf_nat.lt_wf). intros x H G ->.
  destruct (Z.eq_dec x (V (m+2))) as [E|E]; [rewrite E in *; now rewrite eqb_reflx in G|].
  assert (P : Z.odd (x+2) = Z.odd x) by (rewrite Z.odd_add; cbn; apply xorb_false_r).
  apply r_turn; [lia|lia|]. destruct (Z.eq_dec (x+1) (V (m+2))) as [E'|E'].
  - rewrite <-E', Z.odd_add in G. replace (eqb _ _) with false in G by (now destruct (Z.odd x)). replace (x+2) with (x+1+1) by lia. exact G.
  - apply (IH (Z.to_nat (V (m+2) - (x+2)))); [lia|lia| |reflexivity]. now rewrite P.
Qed.

Variable a:Z.
Hypothesis Ha : 0<=a.
Lemma r_eats : RD (m+2) (a+1) l -> RD (m+1) (V (m+1)) (a::l).
Proof.
  intro G. front m l Hl. stepby eat. ustep. ustep. doneR G.
Qed.
Definition ok_size m a := a + 2 <= V (m+1) \/ (V (m+1) + 2 <= a /\ a + 3 <= V (m+3)) \/
  (V (m+3) + 1 <= a /\ a + 2 <= 2 * V (m+3)).
Lemma r_zero : ok_size (m+1) a -> RD (m+2) 1 (a+1::l) -> RD (m+1) (V (m+1) + 1) (a::l).
Proof.
  unfold ok_size. replace (m+1+1) with (m+2) by lia. replace (m+1+3) with (m+4) by lia.
  intros [A|[A|A] ] G; unfold RD in G; front m l Hl.
  - stepby (bump (Z.to_nat m) (Z.to_nat a) (v(S(S(Z.to_nat m)))-Z.to_nat a-2)%nat). ustep. ustep. doneR G.
  - stepby mid. ustep. doneR G.
  - stepby (upper (S (Z.to_nat m)) (Z.to_nat a - v(S(S(S(S(Z.to_nat m)))))-1)%nat
        (Z.to_nat a)). doneR G.
Qed.
Lemma r_fatal : 2*V (m+4)<=a -> RD (m+1) (V (m+1)+1) (a::l).
Proof.
  intros A. front m l Hl. unfold stop.
  replace (Z.to_nat a) with (2*v(S(S(S(S(Z.to_nat m)))))+
    (Z.to_nat a-2*v(S(S(S(S(Z.to_nat m)))))))%nat by lia.
  replace (Z.to_nat (Z.of_nat (v(S(Z.to_nat m)))+1)) with (v(S(Z.to_nat m))+1)%nat by lia.
  apply fatal; solve_pos.
Qed.
End Read.
End Rounds.

Module Initial.
Import Individual62 Tape Rounds List Bool.
Open Scope nat_scope.
Theorem haltA : stop 1 3 [4;4;12;26] 48 -> halts tm c0.
Proof. intro H. eapply halts_evstep with (c':=X 0 4 [4;4;12] 25); [|enter A 60000%N].
  exact (halts_evstep _ _ _ H (up 0 2 [4;4;12] 25 ltac:(solve_pos) ltac:(lia))). Qed.
Theorem haltC : stop 1 1 [4;4;12] 20 -> halts tm (C;; 0inf {{0}} 0inf)%sym.
Proof. intro H. eapply halts_evstep with (c':=X 0 2 [4;4] 11); [|enter C 15000%N].
  exact (halts_evstep _ _ _ H (up 0 0 [4;4] 11 ltac:(solve_pos) ltac:(lia))). Qed.
End Initial.

Module Writer.
Import FastRev Numbers Rounds List Bool.
Open Scope Z_scope.
Open Scope list_scope.
Definition pv m := negb (m mod 3 =? 0).
Lemma pv_V m : 0 <= m -> Z.odd (V m) = pv m.
Proof.
  intro H. enough (Z.odd (V m) = pv m /\ Z.odd (V (m+1)) = pv (m+1)) by tauto.
  revert m H. apply natlike_ind; [split; reflexivity|]. intros m M [U W].
  replace (Z.succ m) with (m+1) by lia. split; [exact W|].
  replace (m+1+1) with (m+2) by lia. rewrite V_rec,!Z.odd_add,U,W by lia.
  unfold pv. repeat match goal with |- context[?a =? ?b] => destruct (Z.eqb_spec a b) end;
    try reflexivity; lia.
Qed.
Lemma r_climb' m x l : 2 <= m -> pz l -> 1 <= x <= V m -> RD m (if eqb (Z.odd x) (pv m) then V m else V m + 1) l ->
  RD m x l.
Proof. intros H Hl Hx G. rewrite <-pv_V in G by lia. replace m with (m-2+2) in * by lia.
  apply r_climb; try assumption; lia. Qed.
Lemma r_eats' m a l : 1 <= m -> 0 <= a -> pz l -> RD (m+1) (a+1) l -> RD m (V m) (a::l).
Proof. intros H Ha Hl G. replace m with (m-1+1) at 1 2 by lia. apply r_eats; try assumption; try lia.
  now replace (m-1+2) with (m+1) by lia. Qed.
Lemma r_zero' m a l : 1 <= m -> 0 <= a -> pz l -> ok_size m a -> RD (m+1) 1 (a+1::l) -> RD m (V m + 1) (a::l).
Proof.
  intros H Ha Hl O G. pose proof (r_zero (m-1) l ltac:(lia) Hl a) as R. replace (m-1+1) with m in R by lia.
  replace (m-1+2) with (m+1) in R by lia.
  apply R; try assumption; lia.
Qed.

Inductive fac := F1 | F3 | F7.
Definition fz f : Z := match f with F1 => 1 | F3 => 3 | F7 => 7 end.
Definition Bl lo hi f i a := fz f * 2^i * lo <= a <= fz f * 2^i * hi.
(* k pairs of blocks *)
Fixpoint Cl lo hi q i k l := match k with O => l = [] | S k => exists a b l', l = a::b::l' /\ Bl lo hi F3 i a /\ Bl lo hi F1 (i+2) b /\
  Z.odd a = q /\ Z.odd b = q /\ Cl lo hi q (i+3) k l' end.
(* Reading the whole queue: single blocks, and climbs of k pairs *)
Inductive seg := One (f:fac) (i:Z) (q:bool) | Clm (i k:Z) (q:bool).
Fixpoint Bs lo hi (g:list seg) l := match g with [] => l = []
  | One f i q::g => exists b l', l = b::l' /\ Bl lo hi f i b /\ Z.odd b = q /\ Bs lo hi g l'
  | Clm i k q::g => exists l1 l2, l = l1++l2 /\ Cl lo hi q i (Z.to_nat k) l1 /\ Bs lo hi g l2 end.
Lemma some_inj {A} (a b:A) : Some a = Some b -> a = b. Proof. congruence. Qed.
(* the segments on machine words *)
Inductive segB := OneB (f:fac) (i:BZ) (q:bool) | ClmB (i k:BZ) (q:bool).
Definition vg (x:segB) := match x with OneB f i q => One f (val i) q | ClmB i k q => Clm (val i) (val k) q end.
Definition xst := (Z*BZ*BZ*BZ*list BZ*BZ)%type.
Definition XI (t:xst) := let '(m,v0,v1,j,r,T0) := t in
  val v0 = V m /\ val v1 = V (m+1) /\ 0 <= m /\ 1 <= val j /\ val T0 = sm (map val r) /\ pz (map val r).
Definition XD (t:xst) := let '(m,_,_,j,r,_) := t in DT m (val j) (map val r).
(* Only small resets occur in the exact prefix. *)
Definition xstep (t:xst) : option xst := let '(m,v0,v1,j,r,T0) := t in let w1 := (v0+v1+$2)%B in
  if (v0+$2 <=? j)%B then Some (m+1,v1,w1,(j-v0-$1)%B,r++[(T0+j)%B],($2*T0+j)%B) else
  if (j <? v0)%B then if 2 <=? m then let b := ($3*T0+j+v0-$2)%B in let c := ($4*T0+$2*j+v1-$1)%B in
    Some (m,v0,v1,(j+$2)%B,r++[b;c],(T0+b+ c)%B) else None else
  match r with [] => None | a::r => let R := (T0 - a)%B in
  if (j =? v0)%B then if 1 <=? m then let b := (T0+v0+v1+$2)%B in let c := (R+b+a+v0+$2)%B in
    Some (m+1,v1,w1,(a+$1)%B,r++[b;c],(R+b+ c)%B) else None else
  let b := (T0+v0+$1)%B in
  if (1 <=? m) && (a+$2 <=? v1)%B then let c := ($3*(T0+v0)+$3*R+a+v1+$1)%B in let d := (T0+$1+b+ c+v0+$2)%B in
    Some (m+1,v1,w1,($1)%B,(a+$1)%B::r++[b;c;d],(T0+$1+b+ c+d)%B) else
  None end.
Ltac view := repeat (progress (cbn [map]; rewrite ?map_app)); vals.
Lemma xstep_ok t t' : XI t -> xstep t = Some t' -> XI t' /\ (XD t' -> XD t).
Proof.
  destruct t as [ [ [ [ [m v0] v1] j] r] T0]. unfold XI, XD. intros (E0 & E1 & Hm & Hj & ES & Hr) K.
  unfold xstep in K. cbv zeta in K.
  pose proof (V_ge m) as W0. pose proof (V_ge (m+1)) as W1. pose proof (V_rec m Hm) as W2.
  pose proof (V_S m Hm) as W4. pose proof (sm_pz _ Hr) as Sr. rewrite <-E0, <-E1 in *.
  assert (W2' : (val v0) + (val v1) + 2 = V (m+1+1)) by (replace (m+1+1) with (m+2) by lia; lia).
  Ltac endx := split; [cbn [fold_right]; rewrite sm_app; cbn [fold_right]; repeat (split; [lia|]); pzs; lia|].
  Ltac unwrap K t' ES := apply some_inj in K; subst t'; view; rewrite ES; endx.
  destruct (v0+$2 <=? j)%B eqn:Q1; vals.
  - apply Z.leb_le in Q1. unwrap K t' ES. rewrite E0. apply t_up; auto; lia.
  - apply Z.leb_gt in Q1. destruct (val j <? val v0) eqn:Q2.
    + destruct (2<=?m) eqn:M in K; [|discriminate].
      apply Z.ltb_lt in Q2. apply Z.leb_le in M. unwrap K t' ES.
      rewrite E0,E1. apply t_climb; auto; lia.
    + apply Z.ltb_ge in Q2. destruct r as [|a r]; [discriminate|].
      cbn [map fold_right] in ES, Sr, Hr. apply Forall_cons_iff in Hr as [Ha HR].
      pose proof (sm_pz _ HR). vals.
      destruct (val j =? val v0) eqn:Q3.
      * apply Z.eqb_eq in Q3. destruct (1<=?m) eqn:M in K; [|discriminate]. apply Z.leb_le in M.
        unwrap K t' ES. replace (val a+sm (map val r)-val a) with (sm (map val r)) by lia.
        rewrite Q3,E0,E1; apply t_eat; auto.
      * apply Z.eqb_neq in Q3. assert (Ej:val j=val v0+1) by lia.
        destruct ((1<=?m)&&_) eqn:Q in K; [|discriminate].
        rewrite andb_true_iff, !Z.leb_le in Q. unwrap K t' ES.
        replace (val a+sm (map val r)-val a) with (sm (map val r)) by lia.
        rewrite Ej,E0,E1. apply t_bump; auto; lia.
Qed.
(* Many rounds, with the new blocks known only by approximate size *)
(* level m, V m, V (m+1), j, the old blocks, then e, lo, hi and s: the sum is between 2^e lo and 2^e hi with
   parity s; then the new blocks, last one first *)
Definition pst := (Z*BZ*BZ*BZ*list BZ*BZ*BZ*BZ*bool*list segB)%type.
(* A fixed interval for the entire run. For successive shifted Fibonacci
   capacities A,B, twice (A+B) minus (B+(A+B)) is A. This pays for
   all lower-order corrections without widening any previous block. *)
Definition spare u v := 64*(u+v+4).
Definition PI (t:pst) r := let '(m,v0,v1,j,L,e,lo,hi,s,g) := t in
  val v0 = V m /\ val v1 = V (m+1) /\ 0 <= m /\ 1 <= val j /\ 0 <= val e /\ 0 < val lo /\
  2^val e * val lo + spare (val v0) (val v1) <= sm r <= 2^val e * val hi - spare (val v0) (val v1) /\ Z.odd (sm r) = s /\ pz r /\
  exists l, r = map val L ++ l /\ Bs (val lo) (val hi) (rev (map vg g)) l.
Definition nwt := (fac*Z*bool)%type.
Definition near S d (x:nwt) b := let '(f,i,q) := x in 0 <= i /\ fz f * 2^i * S - d <= b <= fz f * 2^i * S + d /\
  Z.odd b = q /\ 0 <= b.
Lemma Bs_app lo hi g' l' : forall g l, Bs lo hi g l -> Bs lo hi g' l' -> Bs lo hi (g++g') (l++l').
Proof.
  induction g as [|[f i q|i k q] g IH]; intros l K K'; cbn [Bs List.app] in *; [subst l; exact K'|..].
  - destruct K as (b & l1 & -> & K1 & K2 & K). exists b, (l1++l'). auto.
  - destruct K as (l1 & l2 & -> & K1 & K). exists l1, (l2++l'). rewrite app_assoc. auto.
Qed.
Definition ones e (nw:list nwt) := map (fun x => let '(f,i,q) := x in OneB f (e+$i)%B q) nw.
Definition push (t:pst) m v0 v1 j L nw de s' : option pst :=
  let '(_,_,_,_,_,e,lo,hi,_,g) := t in
  Some (m,v0,v1,j,L,(e+$de)%B,lo,hi,s',rev_append (ones e nw) g).
Definition PD (t:pst) := forall r, PI t r -> let '(m,_,_,j,_,_,_,_,_,_) := t in DT m (val j) r.
Lemma push_ok m1 u0 u1 j1 L1 e lo hi s1 g m v0 v1 j L nw de s' t' r l nb j' Y : let t :=
  (m1,u0,u1,j1,L1,e,lo,hi,s1,g) in
  push t m v0 v1 j L nw de s' = Some t' -> PD t' -> PI t r -> Bs (val lo) (val hi) (rev (map vg g)) l ->
    r = map val L1 ++ l ->
  Y = map val L ++ l ++ nb -> j' = val j -> val v0 = V m -> val v1 = V (m+1) -> 0 <= m -> 1 <= val j -> 0 <= de ->
    pz (map val L) ->
  let d := spare (val u0) (val u1) in let w := spare (val v0) (val v1) in
  Forall2 (near (sm r) d) nw nb -> 2^de * (sm r-d)+w <= sm Y <= 2^de * (sm r+d)-w -> Z.odd (sm Y) = s' ->
    DT m j' Y.
Proof.
  intros t K G (E0' & E1' & _ & _ & P1 & P2 & P3 & _ & P4 & _) Hl Er -> -> V0' V1' Hm Hj Hde HL d w N Sm Hs. subst t.
  unfold push in K. apply some_inj in K. subst t'.
  refine (G (map val L ++ l ++ nb) _); clear G.
  unfold PI in *. vals. fold d in P3. fold w.
  pose proof (Z.pow_pos_nonneg 2 (val e) ltac:(lia) P1) as E0. set (S := sm r) in *.
  rewrite rev_append_rev, map_app, map_rev, rev_app_distr, rev_involutive.
  assert (F : forall x, 0 <= x -> 2^(val e+x) = 2^val e * 2^x) by (intros; apply Z.pow_add_r; lia).
  assert (G : forall x, 1 <= x -> x * (2^val e * val lo) <= x*(S-d) /\
    x*(S+d) <= x * (2^val e * val hi)).
  { intros x Hx; split; apply Z.mul_le_mono_nonneg_l; lia. }
  assert (D:0<=d) by (unfold d,spare; rewrite E0',E1'; pose proof (V_ge m1); pose proof (V_ge (m1+1)); lia).
  assert (Zn : pz nb /\ Bs (val lo) (val hi) (map vg (ones e nw)) nb).
  { clear -N F G P1 D. induction N as [|[ [f i] q] b nw nb X _ IH]; [repeat split; constructor|].
    destruct X as (X0 & X1 & X2 & X3). destruct IH as [I1 I2]. split; [now constructor|].
    cbn [ones map vg Bs]. vals. exists b, nb. split; [reflexivity|]. split; [|split; [exact X2|exact I2] ]. unfold Bl.
    rewrite F by exact X0. pose proof (Z.pow_pos_nonneg 2 i ltac:(lia) X0).
    assert (P:1<=fz f*2^i) by (destruct f; cbn [fz]; lia).
    specialize (G _ P). pose proof (Z.mul_le_mono_nonneg_r 1 _ d D P). lia. }
  destruct Zn as [Z1 Z2]. rewrite Er in P4. apply Forall_app in P4 as [_ P4].
  do 4 (split; [assumption|]). split; [lia|]. split; [exact P2|].
  split. { rewrite F by exact Hde. pose proof (Z.pow_pos_nonneg 2 de ltac:(lia) Hde).
  specialize (G (2^de) ltac:(lia)). lia. }
  split; [exact Hs|]. split; [pzs|]. exists (l++nb). split; [reflexivity|].
  now apply Bs_app.
Qed.

Definition pstep (t:pst) : option pst := let '(m,v0,v1,j,L,e,lo,hi,s,g) := t in
  let o := bodd in let w1 := (v0+v1+$2)%B in let v3 := (v1+w1+$2)%B in
  if (v0+$2 <=? j)%B then
    if (j <=? $8*(v0+$2))%B then push t (m+1) v1 w1 (j-v0-$1)%B L [(F1,0,xorb s (o j))] 1 (o j) else None else
  if (j <? v0)%B then let k := bhalf (v0+$1-j)%B in let q := negb (o v1) in
    if (2 <=? m) && ($1 <=? k)%B && eqb (xorb s (o (j+v0)%B)) q then
      Some (m,v0,v1,(j+$2*k)%B,L,(e+$3*k)%B,lo,hi,s,ClmB e k q::g) else None else
  match L with [] => None | a::L =>
  if (j =? v0)%B then if (1 <=? m) && ($0 <=? a)%B && (a <=? $8*(v0+$2))%B then push t (m+1) v1 w1 (a+$1)%B L [(F1,0,xorb s (o (v0+v1)%B));
    (F1,1,o v1)] 2 (o (a+v0)%B) else None else
  if (1 <=? m) && ($0 <=? a)%B && (a+$2 <=? v1)%B then push t (m+1) v1 w1 ($1)%B ((a+$1)%B::L) [(F1,0,xorb s (o
    (v0+$1)%B)); (F3,1,o (v0+v1+$1)%B); (F1,3,o (v0+v1+$1)%B)] 4 (o v0) else
  if (v1+$2 <=? a)%B && (a+$3 <=? v3)%B then push t (m+1) v1 w1 ($1)%B ((a+$1)%B::L) [(F1,0,xorb s (o (v0+$1)%B));
    (F1,1,o (v0+$1)%B); (F3,2,o (v0+$1)%B)] 4 (o v0) else
  if (1 <=? m) && (v3+$1 <=? a)%B && (a+$2 <=? $2*v3)%B && ($3 <=? v1)%B then
    push t (m+1) v1 w1 ($3)%B ((a+$1)%B::L) [(F1,0,xorb s (o (v0+$1)%B)); (F1,1,o (v0+$1)%B); (F1,2,o (v1+$1)%B);
      (F7,3,true); (F1,6,o (v0+v1+$1)%B)] 7 (o v0) else None end.
(* k rounds of a climb *)
Lemma climb_n lo hi q m : 2<=m -> q=negb (Z.odd (V (m+1))) ->
  forall n e r j, 0<=e -> 1<=j -> j+2*Z.of_nat n<=V m+1 -> pz r ->
  2^e*lo+spare (V m) (V (m+1))<=sm r -> sm r+spare (V m) (V (m+1))<=2^e*hi -> Z.odd (sm r+j+V m)=q ->
  exists l, Cl lo hi q e n l /\ pz l /\ 2^(e+3*Z.of_nat n)*lo+spare (V m) (V (m+1))<=sm (r++l) /\
    sm (r++l)+spare (V m) (V (m+1))<=2^(e+3*Z.of_nat n)*hi /\ Z.odd (sm (r++l))=Z.odd (sm r) /\
    (DT m (j+2*Z.of_nat n) (r++l) -> DT m j r).
Proof.
  unfold spare. intros M Q. induction n as [|n IH]; intros e r j E J N R A B P.
  - exists []. rewrite app_nil_r. change (Z.of_nat 0) with 0. rewrite Z.mul_0_r, !Z.add_0_r.
    repeat split; auto.
  - pose proof (V_ge (m-1)). pose proof (V_rec (m-1) ltac:(lia)) as W.
    replace (m-1+1) with m in W by lia. replace (m-1+2) with (m+1) in W by lia.
    pose proof (V_S (m-1) ltac:(lia)) as U. rewrite Z.sub_simpl_r in U.
    pose proof (sm_pz r R).
    pose proof (t_climb m r ltac:(lia) R j M ltac:(lia)) as T.
    set (b:=3*sm r+j+V m-2) in *. set (c:=4*sm r+2*j+V (m+1)-1) in *.
    assert (Ob: Z.odd b=q) by (rewrite <-P; unfold b; rewrite !Z.odd_sub,!Z.odd_add,Z.odd_mul;
      now destruct (Z.odd (sm r)),(Z.odd j),(Z.odd (V m))).
    assert (Oc: Z.odd c=q) by (rewrite Q; unfold c; rewrite Z.odd_sub,!Z.odd_add,!Z.odd_mul;
      now destruct (Z.odd (V (m+1)))).
    assert (Os:Z.odd (sm (r++[b;c]))=Z.odd (sm r)) by
      (rewrite sm_app; cbn [fold_right]; rewrite !Z.odd_add,Ob,Oc; now destruct q,(Z.odd (sm r))).
    assert (L:2^(e+3)=2^e*8) by (rewrite Z.pow_add_r by lia; reflexivity).
    assert (K:2^(e+2)=2^e*4) by (rewrite Z.pow_add_r by lia; reflexivity).
    destruct (IH (e+3) (r++[b;c]) (j+2) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(pzs;lia)
      ltac:(rewrite L,sm_app;cbn [fold_right];lia) ltac:(rewrite L,sm_app;cbn [fold_right];lia))
      as (l & X & Y & A' & B' & O' & T').
    { rewrite <-P,!Z.odd_add,Os. now destruct (Z.odd j). }
    rewrite <-app_assoc in *. cbn [List.app] in *. exists (b::c::l).
    replace (e+3*Z.of_nat (S n)) with (e+3+3*Z.of_nat n) by lia.
    split.
    + exists b,c,l. unfold Bl; cbn [fz]. rewrite K. repeat split; auto; lia.
    + split; [pzs;lia|]. rewrite O',Os. repeat split; auto.
      intro G. apply T,T'. now replace (j+2+2*Z.of_nat n) with (j+2*Z.of_nat (S n)) by lia.
Qed.
Open Scope Z_scope.
Open Scope list_scope.
Ltac lets := try match goal with x := _ : list Z |- _ => unfold x end.
Ltac par := subst; lets; cbn [map fold_right List.app]; rewrite ?sm_app;
  repeat progress rewrite ?Z.odd_sub, ?Z.odd_add, ?Z.odd_mul;
  repeat match goal with |- context[Z.odd (val ?x)] => destruct (Z.odd (val x)) | |- context[Z.odd (sm ?x)] =>
    destruct (Z.odd (sm x))
  | |- context[Z.odd (V ?x)] => destruct (Z.odd (V x)) end; vm_compute; reflexivity.
Ltac nears := repeat (apply Forall2_cons || apply Forall2_nil); (split; [lia|split; [cbn [fz]; lia|split;
  [par|lia] ] ]).
Ltac sums := rewrite ?sm_app; cbn [fold_right List.app]; rewrite ?sm_app; cbn [fold_right].
Lemma pstep_ok t t' : pstep t = Some t' -> PD t' -> PD t.
Proof.
  destruct t as [ [ [ [ [ [ [ [ [m v0] v1] j] L] e] lo] hi] s] g]. intros K G r HP.
  pose proof HP as (E0 & E1 & Hm & Hj & He & Hlo & Hs & Ps & Hr & l & Er & Hl).
  pose proof (V_ge m) as W0. pose proof (V_ge (m+1)) as W1. pose proof (V_rec m Hm) as W2.
  pose proof (V_rec1 m Hm) as W3.
  pose proof (V_S m Hm) as W4. rewrite <-E0, <-E1 in *.
  assert (W2' : val v0 + val v1 + 2 = V (m+1+1)) by (replace (m+1+1) with (m+2) by lia; lia).
  Ltac use K G HP Hl Er := eapply push_ok; [exact K|exact G|exact HP|exact Hl|exact Er|lets; view;
    rewrite <-?app_assoc; reflexivity|now vals|..];
    unfold spare in *; vals; try assumption; try reflexivity; try lia.
  unfold pstep in K. cbv zeta in K.
  destruct (v0+$2 <=? j)%B eqn:Q1; [|destruct (j <? v0)%B eqn:Q2; [|destruct L as [|a L];
    [discriminate|idtac] ] ]; vals.
  - apply Z.leb_le in Q1. destruct (_ <=? _)%Z eqn:J in K; [|discriminate]. apply Z.leb_le in J. rewrite Er in Hr. apply Forall_app in Hr as [HL Hr'].
    assert (Hr : pz r) by (rewrite Er; now apply Forall_app).
    apply (t_up m r Hm Hr (val j)); [lia|]. rewrite <-E0. rewrite Er at 1. rewrite <-app_assoc.
    use K G HP Hl Er; rewrite ?app_assoc, <-?Er; [nears|sums; lia|sums; par].
  - (* a climb *)
    apply Z.ltb_lt in Q2. destruct (_ && _ && _) eqn:Q; [|discriminate]. vals. rewrite !andb_true_iff, !Z.leb_le in Q.
    destruct Q as [ [M2 K1] K2]. apply eqb_prop in K2. apply some_inj in K. subst t'.
    set (kb := bhalf _) in *. assert (Ek : val kb = (val v0+1-val j)/2) by (unfold kb; now vals).
    set (k := (val v0+1-val j)/2) in *.
    pose proof (Z.div_mod (val v0+1-val j) 2 ltac:(lia)) as D1.
    pose proof (Z.mod_pos_bound (val v0+1-val j) 2 ltac:(lia)) as D2. fold k in D1.
    unfold PD, PI in G. vals. rewrite Ek in G. rewrite E0,E1 in Hs.
    clearbody k.
    destruct (climb_n (val lo) (val hi) (negb (Z.odd (val v1))) m M2 ltac:(now rewrite E1)
      (Z.to_nat k) (val e) r (val j) He Hj ltac:(lia) Hr ltac:(lia) ltac:(lia)) as (l' & L1 & L2 & L3 & L4 & L5 & L6).
    { rewrite <-K2, <-E0, <-Ps, <-Z.add_assoc, (Z.odd_add (sm r)). reflexivity. }
    rewrite Z2Nat.id in * by lia. rewrite <-E0,<-E1 in L3,L4. apply L6. subst r. rewrite <-app_assoc in *.
    apply G.
    + do 4 (split; [try assumption; lia|]). split; [lia|]. split; [exact Hlo|]. split; [lia|].
      split; [|split; [rewrite app_assoc; apply Forall_app; split; assumption|] ].
      { now rewrite L5. }
      exists (l++l'). split; [reflexivity|]. cbn [map vg rev]. vals. rewrite Ek.
      apply Bs_app; [assumption|].
      exists l', []. rewrite app_nil_r. repeat split. exact L1.
  - assert (Er' := Er); cbn [map List.app] in Er'; set (R := map val L++l) in *;
    assert (HR : pz R) by (rewrite Er' in Hr; now inversion Hr);
    assert (SR : sm r = val a + sm R) by (rewrite Er'; reflexivity);
    pose proof (sm_pz R HR); assert (HL : pz (map val L)) by (unfold R in HR; now apply Forall_app in HR).
    destruct (val j =? val v0) eqn:Q3.
    + (* a block is eaten *)
      apply Z.eqb_eq in Q3. destruct (_ && _ && _) eqn:Q; [|discriminate]. vals. rewrite !andb_true_iff, !Z.leb_le in Q.
      destruct Q as [[M1 Ha] U].
      rewrite Er', Q3, E0. apply t_eat; try assumption.
      rewrite <-E0,<-E1. use K G HP Hl Er; fold R; [nears|sums; lia|sums; par].
    + (* a block is reset *)
      apply Z.leb_gt in Q1. apply Z.ltb_ge in Q2. apply Z.eqb_neq in Q3. assert (Ej : val j = val v0+1) by lia.
      assert (Ha : 0 <= val a) by (rewrite Er' in Hr; now inversion Hr).
      assert (HL' : pz (map val ((a+$1)%B::L))) by (view; constructor; [lia|exact HL]). rewrite Er', Ej.
      destruct ((1 <=? m) && _ && _) eqn:Q; [|destruct ((_ + 2 <=? _) && _) eqn:Q';
        [|destruct ((1 <=? m) && _ && _ && _) eqn:Q''; [|discriminate] ] ].
        all: vals; rewrite !andb_true_iff, !Z.leb_le in *; rewrite E0.
        * apply t_bump; try assumption; try lia. rewrite <-E0,<-E1. use K G HP Hl Er; fold R; [nears|sums; lia|sums; par].
        * apply t_mid; try assumption; try lia. rewrite <-E0. use K G HP Hl Er; fold R; [nears|sums; lia|sums; par].
        * apply t_upper; try assumption; try lia. rewrite <-E0,<-E1. use K G HP Hl Er; fold R; [nears|sums; lia|sums; par].
Qed.

Fixpoint itn {A} (f:A -> option A) n x := match n with O => Some x | S n => match f x with Some y => itn f n y | None => None end end.
Lemma xiter n : forall t t', XI t -> itn xstep n t = Some t' -> XI t' /\ (XD t' -> XD t).
Proof.
  induction n as [|n IH]; intros t t' I K; cbn [itn] in K; [apply some_inj in K; subst; auto|].
  destruct (xstep t) as [t1|] eqn:E; [|discriminate].
  destruct (xstep_ok _ _ I E) as [I1 G1]. destruct (IH _ _ I1 K) as [I2 G2]. auto.
Qed.
Lemma piter n : forall t t', itn pstep n t = Some t' -> PD t' -> PD t.
Proof.
  induction n as [|n IH]; intros t t' K; cbn [itn] in K; [apply some_inj in K; now subst|].
  destruct (pstep t) as [t1|] eqn:E; [|discriminate].
  intro G. apply (pstep_ok _ _ E). now apply (IH _ t').
Qed.

(* The writer can run until all the old blocks have been read. Any
   suffix beyond the fatal block is irrelevant, even if it keeps growing. *)
Lemma Bs_front lo hi b : forall a l, Bs lo hi (a++b) l ->
  exists u v, l=u++v /\ Bs lo hi a u.
Proof.
  induction a as [|[f i q|i k q] a IH]; intros l P; cbn [List.app Bs] in *.
  - now exists [],l.
  - destruct P as (x & r & -> & X & Q & R).
    destruct (IH _ R) as (u & v & -> & U). exists (x::u),v. split; [reflexivity|]. now exists x,u.
  - destruct P as (x & r & -> & X & R).
    destruct (IH _ R) as (u & v & -> & U). exists (x++u),v. split; [apply app_assoc|]. now exists x,u.
Qed.
End Writer.

Module Logs.
Import Numbers List Bool.
(* Integer logarithm bounds. At each squaring remove 0 or 2 bits of
   exponent and round outwards. Only the last interval needs testing. *)
Open Scope Z_scope.

Fixpoint bits n q r l h : option Z :=
  match n with
  | O => if ((bp2 q <=? l) && (h <=? bp2 (q+2)))%B then Some r else None
  | S n =>
    let b := if (bp2 (q+1) <=? l)%B then 2 else 0 in
    (* The interval is narrow: only l*l is a full-size square. *)
    let v := (l*l)%B in let shr := bsr (q+1+b) in
    bits n (q-1) (2*r+b) (shr v) (shr (v+(h-l)*(h+l))+$1)%B
  end.

Lemma sq_bound x l h q r b :
  0 < q -> 0 <= r -> 0 <= b -> 0 <= l ->
  l * 2^r <= x * 2^q <= h * 2^r ->
  let sq y := Z.shiftr (y*y) (q+1+b) in
  0 <= sq l /\ sq l * 2^(2*r+b) <= x*x * 2^(q-1) <= (sq h+1)*2^(2*r+b).
Proof.
  intros Q R B L [A C] sq.
  assert (T : 0 < 2^(q+1+b)) by lia.
  split; [unfold sq; apply Z.shiftr_nonneg; nia|].
  assert (E : 2^(q-1) * 2^(q+1+b) = 2^q * 2^q * 2^b).
  { rewrite <-!Z.pow_add_r by lia. f_equal; lia. }
  assert (F : 2^(2*r+b) = 2^r * 2^r * 2^b).
  { rewrite <-!Z.pow_add_r by lia. f_equal; lia. }
  assert (N : 0 <= l * 2^r) by nia.
  split; apply (Z.mul_le_mono_pos_r _ _ _ T); rewrite ?Z.mul_assoc, <-?Z.mul_assoc.
  - eapply Z.le_trans with (l*l * 2^(2*r+b)).
    + rewrite (Z.mul_comm (2^(2*r+b))), Z.mul_assoc.
      apply Z.mul_le_mono_nonneg_r; [lia|]. unfold sq. rewrite Z.shiftr_div_pow2 by lia.
      rewrite Z.mul_comm. apply Z.mul_div_le; lia.
    + rewrite E, F.
      replace (l*l*(2^r*2^r*2^b)) with ((l*2^r)*(l*2^r)*2^b) by ring.
      replace (x*(x*(2^q*2^q*2^b))) with ((x*2^q)*(x*2^q)*2^b) by ring.
      apply Z.mul_le_mono_nonneg_r; [lia|]. apply Z.mul_le_mono_nonneg; lia.
  - eapply Z.le_trans with (h*h * 2^(2*r+b)).
    + rewrite E, F.
      replace (h*h*(2^r*2^r*2^b)) with ((h*2^r)*(h*2^r)*2^b) by ring.
      replace (x*(x*(2^q*2^q*2^b))) with ((x*2^q)*(x*2^q)*2^b) by ring.
      apply Z.mul_le_mono_nonneg_r; [lia|]. apply Z.mul_le_mono_nonneg; lia.
    + rewrite (Z.mul_comm (2^(2*r+b))), Z.mul_assoc.
      apply Z.mul_le_mono_nonneg_r; [lia|]. unfold sq. rewrite Z.shiftr_div_pow2 by lia.
      pose proof (Z.mul_succ_div_gt (h*h) _ T). nia.
Qed.

Definition logs n x y :=
  let r:=Z.log2 x in let q:=Z.of_nat n + 40 in
  let init z:=Z.shiftr (Z.shiftl z q) r in
  bits n q r (bz (init x)) (bz (1+init y)).

Definition band D x r := 0<=r /\ 2^r <= x^D <= 2^(r+2).

Lemma bits_ok n : forall q r l h y u,
  Z.of_nat n <= q -> 0 <= r -> 0 <= val l ->
  val l * 2^r <= y * 2^q <= val h * 2^r ->
  bits n q r l h = Some u -> band (2^Z.of_nat n) y u.
Proof.
  induction n as [|n IH]; intros q r l h y u Q R L K H; cbn [bits] in H.
  - destruct (_ && _)%bool eqn:E; [|discriminate]. injection H as <-.
    vals. rewrite andb_true_iff, !Z.leb_le, !Z.shiftl_mul_pow2, !Z.mul_1_l in E by lia.
    unfold band. change (2^Z.of_nat 0) with 1. rewrite Z.pow_1_r. split; [assumption|].
    split; apply (Z.mul_le_mono_pos_r _ _ (2^q) ltac:(lia)).
    + rewrite Z.mul_comm. eapply Z.le_trans; [|apply K]. apply Z.mul_le_mono_nonneg_r; lia.
    + eapply Z.le_trans; [apply K|]. replace (2^(r+2)*2^q) with (2^(q+2)*2^r) by
        (rewrite <-!Z.pow_add_r by lia; f_equal; lia). apply Z.mul_le_mono_nonneg_r; lia.
  - cbv zeta in H. destruct (_ <=? _)%B; rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia;
    unfold band; rewrite Z.pow_mul_r by lia; change (y^2) with (y*(y*1)); rewrite Z.mul_1_r;
    (eapply IH; [| | | |exact H]); try lia; vals;
    replace (val l*val l+(val h-val l)*(val h+val l)) with (val h*val h) by ring.
    all: first [apply (proj1 (sq_bound y _ _ q r 2 ltac:(lia) R ltac:(lia) L K)) |
                apply (proj2 (sq_bound y _ _ q r 2 ltac:(lia) R ltac:(lia) L K)) |
                apply (proj1 (sq_bound y _ _ q r 0 ltac:(lia) R ltac:(lia) L K)) |
                apply (proj2 (sq_bound y _ _ q r 0 ltac:(lia) R ltac:(lia) L K))].
Qed.
Lemma logs_ok n x y r : 0<x -> logs n x y = Some r ->
  forall z, x<=z<=y -> band (2^Z.of_nat n) z r.
Proof.
  intros X H z R. unfold logs in H. cbv zeta in H.
  pose proof (Z.log2_nonneg x). set (q:=Z.of_nat n+40) in *.
  assert (Q:0<2^q) by (unfold q;lia).
  assert (D:0<2^Z.log2 x) by lia.
  eapply (bits_ok n q (Z.log2 x)); [unfold q;lia|lia| | |exact H];
    rewrite !bz_ok,!Z.shiftr_div_pow2,!Z.shiftl_mul_pow2 by (unfold q;lia).
  - apply Z.div_pos; nia.
  - pose proof (Z.mul_div_le (x*2^q) _ D).
    pose proof (Z.mul_succ_div_gt (y*2^q) _ D). nia.
Qed.
Import Writer Rounds.
(* One rational approximation certifies separation from every comparison
   boundary. No assumption about the distribution of the logarithms. *)
Open Scope Z_scope.

Definition F h := V h+2.
Lemma Fpos h : 0<F h. Proof. unfold F. pose proof (V_ge h). lia. Qed.
Lemma Fstep h : 0<=h -> F (h+2) = F h + F (h+1).
Proof. unfold F; intro H; rewrite V_rec by exact H; lia. Qed.

(* Every pair is a nonnegative linear combination of the first two. *)
Definition tight w a x y := a*x <= y*2^w <= (a+1)*x.
Lemma ratios H w a : 0<=H ->
  tight w a (F H) (F (H+1)) -> tight w a (F (H+1)) (F (H+2)) ->
  forall h, H<=h -> tight w a (F h) (F (h+1)).
Proof.
  intros H0 A B h E. replace h with (H+(h-H)) by lia. assert (J:0<=h-H) by lia.
  generalize (h-H) J.
  enough (forall k, 0<=k -> tight w a (F (H+k)) (F (H+k+1)) /\
                            tight w a (F (H+k+1)) (F (H+k+2))) by firstorder.
  apply natlike_ind; [now rewrite Z.add_0_r|].
  intros k K [L R]. replace (H+Z.succ k) with (H+k+1) by lia. set (i:=H+k) in *.
  replace (i+1+1) with (i+2) by lia. split; [exact R|].
  rewrite (Fstep (i+1)) by (unfold i; lia). replace (i+1+1) with (i+2) by lia.
  rewrite (Fstep i) in * by (unfold i; lia). unfold tight in *. nia.
Qed.

Section Log.
Variable D : Z.
Hypothesis HD : 0 < D.
Definition lg x := Z.log2 (x^D).
Lemma mono x y : 0<=x<=y -> lg x <= lg y.
Proof. intros. apply Z.log2_le_mono, Z.pow_le_mono_l; lia. Qed.
Lemma lower x y : 0<=y -> lg x < lg y -> x < y.
Proof. intros. destruct (Z.lt_ge_cases x y); auto. pose proof (mono y x ltac:(lia)); lia. Qed.
Lemma prod x y : 0<x -> 0<y -> lg x + lg y <= lg (x*y) <= lg x + lg y + 1.
Proof.
  intros. unfold lg. rewrite Z.pow_mul_l. pose proof (Z.pow_pos_nonneg x D ltac:(lia) ltac:(lia)).
  pose proof (Z.pow_pos_nonneg y D ltac:(lia) ltac:(lia)).
  pose proof (Z.log2_mul_below (x^D) (y^D) ltac:(lia) ltac:(lia)).
  pose proof (Z.log2_mul_above (x^D) (y^D) ltac:(lia) ltac:(lia)). lia.
Qed.
Lemma shift x k : 0<x -> 0<=k -> lg (x*2^k) = lg x+k*D.
Proof. intros. unfold lg. rewrite Z.pow_mul_l, <- Z.pow_mul_r, Z.log2_mul_pow2 by nia. lia. Qed.
Lemma logged x a : band D x a -> a <= lg x <= a+2.
Proof.
  intros [A [L U] ]. apply Z.log2_le_mono in L,U. rewrite Z.log2_pow2 in L,U by lia. exact (conj L U).
Qed.

Lemma slope a w t x y : 0<x -> 0<y -> 0<a -> 0<=w ->
  band D a t -> band D (a+1) t -> tight w a x y ->
  t-w*D-1 <= lg y - lg x <= t-w*D+3.
Proof.
  intros X Y A W L U [G K]. apply logged in L,U.
  pose proof (prod _ _ A X). pose proof (prod (a+1) x ltac:(lia) X).
  pose proof (mono (a*x) (y*2^w) ltac:(nia)).
  pose proof (mono (y*2^w) ((a+1)*x) ltac:(nia)).
  rewrite (shift y w Y W) in *. lia.
Qed.
End Log.

Lemma lift_log d x r : 0<d -> band d x r ->
  r*d <= lg (d*d) x <= (r+2)*d.
Proof.
  intros D [R [L U] ]. unfold lg. rewrite Z.pow_mul_r by lia.
  assert (A: (2^r)^d <= (x^d)^d) by (apply Z.pow_le_mono_l; lia).
  assert (B: (x^d)^d <= (2^(r+2))^d) by (apply Z.pow_le_mono_l; lia).
  clear L U. rename A into L, B into U.
  apply Z.log2_le_mono in L,U. rewrite <- !Z.pow_mul_r in L,U by lia. rewrite Z.log2_pow2 in L,U by nia. rewrite <- Z.pow_mul_r by lia. lia.
Qed.

(* Subtractive Euclid, used only for guessing a fraction. *)
Fixpoint approx fuel x y a b p q : BZ*BZ :=
  match fuel with
  | O => if (x <=? y)%B then (a,b) else (p,q)
  | S n => if (x <=? y)%B then approx n x (y-x) a b (p+a) (q+b)
           else approx n (x-y) y (a+p) (b+q) p q
  end%B.

Fixpoint fs n a b : BZ*BZ :=
  match n with O => (a,b) | S k => fs k b (a+b)%B end.
Definition fits w a x y :=
  (a*x <=? y * bp2 w)%B && (y * bp2 w <=? (a+$1)*x)%B.
Record scale := Scale { unit : Z; rate : Z; bias : fac -> Z }.
Definition cap E := 2*(E+100000).

Definition cut n b := Z.land b (Z.ones n).
Definition check_gap n b q err :=
  let r := cut n (times q b) in (err <? r) && (err+r <? Z.shiftl 1 n).
(* D scales logarithms. We guess the growth rate from the golden ratio,
   but certify it just by bounding two successive Fibonacci ratios. *)
Definition make (n fuel:nat) H E lo hi : option scale :=
  let d := Z.shiftl 1 (Z.of_nat n) in
  let u := Z.of_nat (n+n) in let D := Z.shiftl 1 u in
  let w := u+40 in let a := Z.shiftr (Z.sqrt (Z.shiftl 5 (2*w)) + Z.shiftl 1 w) 1 in
  let '(x,y) := fs (Z.to_nat H) ($2)%B ($3)%B in
  if fits w (bz a) x y && fits w (bz a) y (x+y)%B && (0 <? a) &&
     (20 <? lo) && (lo <=? hi) && (0 <=? E) && (cap E <=? d) then
  match logs (n+n) a (a+1), logs n (val x) (val x),
        logs n (lo-20) (hi+20), logs n (3*(lo-20)) (3*(hi+20)),
        logs n (7*(lo-20)) (7*(hi+20)) with
  | Some t, Some r, Some b, Some c, Some e =>
    let T := t - times w D in
    let o z := Z.shiftl (z-r) (Z.of_nat n) + times H T in
    let B := o b in let C := o c in let U := o e in
    let '(p,q) := approx fuel (bz D) (bz T) ($1)%B ($0)%B ($0)%B ($1)%B in
    let err := times (val q) (6*d) + times (cap E) (Z.abs (times (val q) T - times (val p) D)) in
    if (0 <? val q) && (69*D <=? 100*T) && (1000*T <=? 695*D) &&
       (0 <=? B) && (B+D <=? C) && (C <=? B+2*D) && (C <=? U) && (U <=? B+3*D) &&
       (times E D + U + 2*d <? times (cap E) (T-1)) &&
       check_gap u B (val q) err && check_gap u C (val q) err && check_gap u U (val q) err
    then Some (Scale D T (fun f => match f with F1 => B | F3 => C | F7 => U end))
    else None
  | _,_,_,_,_ => None end else None.

(* If q*T is almost a multiple of D, a whole rectangle of possible
   (exponent,level) reduces to checking the single residue q*b mod D. *)
Lemma separated D d b K T p q m i :
  0 < D -> 0 <= d -> 0 < q -> 0 <= m <= K ->
  let err := q*(6*d)+K*Z.abs(q*T-p*D) in
  err < q*b mod D -> err+q*b mod D < D ->
  b+i*D+6*d < m*T \/ m*T+6*d < b+i*D.
Proof.
  intros PD Hd Q M err L U.
  assert (G : -(K*Z.abs(q*T-p*D)) <= m*(q*T-p*D) <= K*Z.abs(q*T-p*D)).
  { apply Z.abs_le. rewrite Z.abs_mul, (Z.abs_eq m) by lia.
    apply Z.mul_le_mono_nonneg_r; lia. }
  set (j:=q*b/D+q*i-m*p).
  assert (J: q*(b+i*D-m*T) + m*(q*T-p*D) = q*b mod D + j*D).
  { unfold j. rewrite (Z.mod_eq (q*b) D) by lia. ring. }
  destruct (Z_lt_ge_dec (b+i*D+6*d) (m*T)); [auto|].
  right. apply (Z.mul_lt_mono_pos_l _ _ _ Q).
  apply Z.ge_le in g. apply (Z.mul_le_mono_pos_l _ _ _ Q) in g.
  unfold err in *. destruct (Z_le_gt_dec 0 j).
  - assert (0<=j*D) by nia. nia.
  - assert (j*D <= -D) by nia. nia.
Qed.

Definition sep H C a y := forall m c, H<=m -> 0<=c<=1 ->
  if y <? m*rate C+c*unit C then a+10 <= F m*2^c else F m*2^c+10 <= a.
Record sound H E lo hi C : Prop := {
  baseH : 2<=H;
  dpos : 0<unit C;
  tbound : 69*unit C<=100*rate C /\ 1000*rate C<=695*unit C;
  biases : 0<=bias C F1 /\ bias C F1+unit C<=bias C F3 /\
      bias C F3<=bias C F1+2*unit C /\ bias C F3<=bias C F7 /\ bias C F7<=bias C F1+3*unit C;
  sep_all : forall f i a, 0<=i<=E -> Bl lo hi f i a -> sep H C a (bias C f + i * unit C)
}.

Lemma fib_bound H D T d r :
  0<=H -> 0<d -> r*d <= lg D (F H) <= (r+2)*d ->
  (forall m, H<=m -> T-1 <= lg D (F (m+1))-lg D (F m) <= T+3) ->
  forall m, H<=m ->
  r*d+(m-H)*(T-1) <= lg D (F m) <= r*d+2*d+(m-H)*(T+3).
Proof.
  intros PH Pd B G m M. replace m with (H+(m-H)) by lia. assert (J:0<=m-H) by lia.
  generalize (m-H) J. apply natlike_ind.
  - rewrite Z.add_0_r. nia.
  - intros i I IH. replace (H+Z.succ i) with (H+i+1) by lia.
    specialize (G (H+i) ltac:(lia)). nia.
Qed.

Lemma compare_ok H E lo hi C d r T D p q f b :
  2<=H -> 0<d -> D=d*d -> T=rate C -> D=unit C -> 20 < lo <= hi ->
  0<=E -> cap E<=d -> 1<=T -> 0<q ->
  times E D + bias C f + 2*d < times (cap E) (T-1) ->
  (let err := q*(6*d)+cap E*Z.abs(q*T-p*D) in
   err < q*bias C f mod D /\ err+q*bias C f mod D < D) ->
  bias C f = (b-r)*d+H*T ->
  (forall z, fz f*(lo-20)<=z<=fz f*(hi+20) -> band d z b) ->
  (forall m, H<=m ->
    r*d+(m-H)*(T-1) <= lg D (F m) <= r*d+2*d+(m-H)*(T+3)) ->
  forall i a, 0<=i<=E -> Bl lo hi f i a -> sep H C a (bias C f + i*unit C).
Proof.
  intros PH Pd DD TT U W PE K PT Q top [G J] off logb LM i a I [A B] m c M Mc.
  rewrite !times_ok in top. rewrite <- U, <- TT in *. assert (PD : 0<D) by nia.
  assert (PF:1<=fz f) by (destruct f; cbn; lia).
  assert (Pi : 1<=2^i) by lia.
  assert (hl : 0<fz f*(lo-20)) by nia.
  assert (hh : fz f*(lo-20) <= fz f*(hi+20)) by nia.
  specialize (LM m M).
  clear TT U.
  assert (tiny: (bias C f+i*D+2*d < m*(T-1)+c*D) \/
                (m<=cap E /\ m*T+c*D+6*d < bias C f+i*D)).
  { destruct (Z_lt_ge_dec (cap E) m).
    - left. assert (cap E*(T-1)<=m*(T-1)) by (apply Z.mul_le_mono_nonneg_r; lia).
      assert (i*D<=E*D) by (apply Z.mul_le_mono_nonneg_r; lia).
      assert (0<=c*D) by (apply Z.mul_nonneg_nonneg; lia). lia.
    - destruct (separated D d (bias C f) (cap E) T p q m (i-c) PD ltac:(lia) Q ltac:(lia) G J);
      [left|right]; nia. }
  destruct (Z.ltb_spec (bias C f+i*D) (m*T+c*D)).
  - assert (J1: lg D (fz f*(hi+20)*2^i)<lg D (F m*2^c)).
    { rewrite !shift by (try apply Fpos; lia).
      pose proof (lift_log d _ b Pd (logb (fz f*(hi+20)) ltac:(lia))) as Lg.
      rewrite <- DD in Lg. nia. }
    apply lower in J1; [clear - J1 PF Pi B; nia|apply Z.mul_nonneg_nonneg; [pose proof (Fpos m); lia|lia] ].
  - assert (J1: lg D (F m*2^c)<lg D (fz f*(lo-20)*2^i)).
    { rewrite !shift by (try apply Fpos; lia).
      pose proof (lift_log d _ b Pd (logb (fz f*(lo-20)) ltac:(lia))) as Lg.
      rewrite <- DD in Lg. nia. }
    apply lower in J1; [clear - J1 PF Pi A; nia|clear - hl Pi; nia].
Qed.
Open Scope Z_scope.

Lemma fs_ok H x y : 0 <= H -> fs (Z.to_nat H) ($2)%B ($3)%B = (x,y) ->
  val x = F H /\ val y = F (H+1).
Proof.
  assert (I:forall n i a b, 0<=i -> val a = F i -> val b = F (i+1) ->
    fs n a b = (x,y) -> val x=F (i+Z.of_nat n) /\ val y=F (i+Z.of_nat n+1)).
  { induction n; intros i a b M A B K.
    - injection K as <- <-; rewrite Z.add_0_r; auto.
    - rewrite Nat2Z.inj_succ. replace (i+Z.succ (Z.of_nat n)) with (i+1+Z.of_nat n) by lia.
      eapply IHn; [lia|exact B| |exact K]. rewrite badd_ok,A,B.
      replace (i+1+1) with (i+2) by lia. now rewrite Fstep. }
  intros M K. specialize (I _ 0 _ _ ltac:(lia) ltac:(rewrite bz_ok; reflexivity)
    ltac:(rewrite bz_ok; reflexivity) K). now rewrite Z.add_0_l,Z2Nat.id in I by lia.
Qed.
Lemma fits_ok w a x y : 0<=w -> fits w (bz a) x y = true -> tight w a (val x) (val y).
Proof. unfold fits,tight. intros W K. vals. rewrite andb_true_iff,!Z.leb_le,
  Z.shiftl_mul_pow2,Z.mul_1_l in K by lia. exact K. Qed.

Lemma make_ok n fuel H E lo hi C : 2<=H ->
  make n fuel H E lo hi = Some C -> sound H E lo hi C.
Proof.
  intros PH K. unfold make in K. cbv zeta in K.
  set (u:=Z.of_nat (n+n)) in *.
  set (d:=Z.shiftl 1 (Z.of_nat n)) in *.
  set (D:=Z.shiftl 1 u) in *.
  set (w:=u+40) in *. set (a:=Z.shiftr _ _) in K.
  destruct (fs _ _ _) as [x y] eqn:XY.
  destruct (_ && _)%bool eqn:A; [|discriminate].
  destruct (logs _ _ _) as [t|] eqn:G; [|discriminate].
  destruct (logs n (val x) _) as [r|] eqn:R; [|discriminate].
  destruct (logs n (lo-20) _) as [b|] eqn:L1; [|discriminate].
  destruct (logs n (3*_) _) as [c|] eqn:L3; [|discriminate].
  destruct (logs n (7*_) _) as [e|] eqn:L7; try discriminate.
  set (T:=t-times w D) in *.
  destruct (approx _ _ _ _ _ _ _) as [p q] eqn:Guess. clear Guess.
  set (B:=Z.shiftl (b-r) _+_) in *.
  set (Y:=Z.shiftl (c-r) _+_) in *.
  set (U:=Z.shiftl (e-r) _+_) in *.
  destruct (_ && _)%bool eqn:J in K; [|discriminate]. injection K as <-.
  apply fs_ok in XY as [X Y1]; [|lia].
  rewrite !andb_true_iff, !Z.ltb_lt,!Z.leb_le in A.
  destruct A as ((((((A1 & A2) & Pa) & Pl) & Plh) & PE) & K).
  assert (Pw:0<=w) by (unfold w,u; lia).
  apply fits_ok in A1,A2; try lia.
  rewrite badd_ok,X,Y1,<- Fstep in A2 by lia. rewrite X,Y1 in A1.
  specialize (ratios H w a ltac:(lia) A1 A2) as W.
  assert (Ed:d=2^Z.of_nat n) by (unfold d; rewrite Z.shiftl_mul_pow2 by lia; ring).
  assert (ED:D=2^u) by (unfold D; rewrite Z.shiftl_mul_pow2 by lia; ring).
  assert (DD:D=d*d) by (rewrite ED,Ed; unfold u; rewrite Nat2Z.inj_add,Z.pow_add_r by lia; auto).
  assert (Pd:0<d) by (rewrite Ed; lia). assert (PD:0<D) by nia.
  specialize (logs_ok _ _ _ _ Pa G) as GG. fold u in GG. rewrite <- ED in GG.
  rewrite X in R.
  pose proof (lift_log d (F H) r Pd ltac:(rewrite Ed; exact (logs_ok _ _ _ _ (Fpos H) R (F H) ltac:(lia)))) as LL.
  rewrite <- DD in LL.
  assert (LM := fib_bound H D T d r ltac:(lia) Pd LL).
  specialize (LM ltac:(intros m M; unfold T; rewrite times_ok;
    apply (slope D PD a w t); eauto using Fpos; apply GG; lia)).
  unfold check_gap,cut in J. rewrite !andb_true_iff,!Z.ltb_lt,!Z.leb_le in J.
  rewrite !times_ok,!Z.land_ones,<-ED in J by (unfold u; lia).
  fold D in J.
  destruct J as (((((((((((Q & X1) & X2) & X3) & X4) & X5) & X6) & X7) & X8) & K1) & K3) & K7).
  constructor; try (cbn [unit rate bias]; tauto).
  intro f. apply (compare_ok H E lo hi _ d r T D (val p) (val q) f
    (match f with F1=>b | F3=>c | F7=>e end)); cbn [unit rate bias]; try assumption; try reflexivity.
  - lia.
  - lia.
  - rewrite !times_ok. destruct f; lia.
  - destruct f; assumption.
  - destruct f; unfold B,Y,U; rewrite Z.shiftl_mul_pow2,times_ok,<-Ed by lia; reflexivity.
  - rewrite Ed. destruct f; cbn [fz]; try rewrite !Z.mul_1_l; eapply logs_ok; eauto; lia.
Qed.
End Logs.

Module Reader.
Import Numbers Rounds Writer Logs List Bool.
Open Scope Z_scope.

(* The tag is invariant under carries. Eating a block just XORs its parity. *)
Definition high h t := xorb (Z.odd (h/3)) t.
Definition state h t l := RD h (if high h t then V h+1 else V h) l.
Definition tag h x := xorb (Z.odd ((h-1)/3)) (negb (Z.odd x)).
Definition skip h t := if high h t then if pv (h+1) then 1 else 2 else 0.

Lemma phase h : Z.odd (h/3) = xorb (Z.odd ((h-1)/3)) (negb (pv h)).
Proof.
  unfold pv. destruct (Z.eqb_spec (h mod 3) 0).
  - replace (h/3) with ((h-1)/3+1) by lia. now rewrite Z.odd_add.
  - replace ((h-1)/3) with (h/3) by lia. now destruct (Z.odd (h/3)).
Qed.
Lemma tag_up h x : 0<=h -> tag (h+1) (x-V h-1) = tag h x.
Proof.
  intros. unfold tag. rewrite Z.add_simpl_r, !Z.odd_sub,pv_V,phase by lia.
  now destruct (Z.odd ((h-1)/3)),(pv h),(Z.odd x).
Qed.
Lemma close h x l : 2<=h -> pz l -> 1<=x<=V h+1 -> state h (tag h x) l -> RD h x l.
Proof.
  intros H L X G. unfold state,high,tag in G. rewrite phase in G.
  destruct (Z.eq_dec x (V h+1)) as [->|].
  - rewrite Z.odd_add,pv_V in G by lia. now destruct (Z.odd ((h-1)/3)), (pv h).
  - apply r_climb'; try lia; try assumption. now destruct (Z.odd ((h-1)/3)), (pv h),(Z.odd x).
Qed.

(* In both the parity transition and the two-step bound, it is enough
   to split on the low bits of the quotients; lia handles the carries. *)
Local Ltac split_phase h t :=
  assert (E:forall x y,Zeq_bool x y=(x=?y)) by (intros; symmetry; apply Z.eqb_compare);
  unfold skip,high,pv; cbv zeta; destruct t; rewrite !Zodd_mod,!E;
    destruct (Z.eqb_spec ((h/3) mod 2) 1), (Z.eqb_spec ((h+1) mod 3) 0);
    cbn [negb xorb Z.b2z];
    repeat match goal with
    | |- context[?a =? ?b] => destruct (Z.eqb_spec a b); cbn [negb xorb Z.b2z]
    end; try reflexivity; lia.
Lemma skip_tag h t a : let d:=skip h t in tag (h+d+1) (a+d+1)=xorb t (Z.odd a).
Proof. unfold tag. split_phase h t. Qed.
Lemma high_one h : high h (tag h 1) = negb (pv h).
Proof. unfold high,tag. rewrite phase. now destruct (Z.odd ((h-1)/3)), (pv h). Qed.

Section Read.
Variables (H : Z) (C : scale).
Hypotheses (H2:2<=H) (T:0<rate C).
Local Notation D := (unit C).
Local Notation t0 := (rate C).

Lemma small h y a : H<=h -> sep H C a y -> y < (h+3)*t0+D ->
  forall i, 0<=i<=1 -> ok_size (h+i) (a+i).
Proof.
  intros M S Y i I. specialize (S (h+i+3) 1 ltac:(lia) ltac:(lia)) as U.
  specialize (S (h+i+1) 0 ltac:(lia) ltac:(lia)) as X.
  specialize (S (h+i+3) 0 ltac:(lia) ltac:(lia)).
  unfold ok_size,F in *. change (2^1) with 2 in *. change (2^0) with 1 in *.
  (* Avoid multiplying arbitrary values of i. *)
  assert (y < (h+i+3)*t0+1*D) by (destruct (Z.eq_dec i 0); [subst|replace i with 1 by lia]; lia).
  destruct (Z.ltb_spec y ((h+i+3)*t0+1*D)); [|lia].
  destruct (_ <? _) in S; destruct (_ <? _) in X; lia.
Qed.

Lemma start h t y a l : H<=h -> 0<=a -> pz l -> sep H C a y ->
  (high h t = true -> (h+3)*t0+D<=y -> state h t (a::l)) /\
  ((high h t = false \/ y < (h+3)*t0+D) ->
   RD (h+skip h t+1) (a+skip h t+1) l -> state h t (a::l)).
Proof.
  intros M A L S. unfold state,skip. destruct (high h t); [|split; [congruence|] ].
  - split.
    + intros _ Y. specialize (S (h+3) 1 ltac:(lia) ltac:(lia)).
      destruct (Z.ltb_spec y ((h+3)*t0+1*D)); [lia|].
      unfold F in S. change (2^1) with 2 in S. replace h with (h-1+1) at 1 2 by lia.
      apply r_fatal; try assumption; try lia. replace (h-1+4) with (h+3) by lia. lia.
    + intros [Y|Y] R; [discriminate|].
      pose proof (small _ _ _ M S Y 0 ltac:(lia)) as X. rewrite !Z.add_0_r in X.
      pose proof (small _ _ _ M S Y 1 ltac:(lia)) as X1.
      apply r_zero'; try assumption; try lia.
      apply close; try (pzs;fail); try lia; [pose proof (V_ge (h+1)); lia|].
      unfold state. rewrite high_one. destruct (pv (h+1)) eqn:N.
      * apply r_eats'; assumption || lia.
      * apply r_zero'; try assumption; try lia.
        apply close; try (pzs;fail); try lia; [pose proof (V_ge (h+1+1)); lia|].
        unfold state. rewrite high_one.
        assert (P:pv (h+1+1)=true) by (unfold pv in *; apply negb_true_iff,Z.eqb_neq; apply negb_false_iff,Z.eqb_eq in N; lia).
        rewrite P. apply r_eats'; try assumption; try lia.
        now replace (h+1+1) with (h+2) by lia; replace (a+1+1) with (a+2) by lia.
  - intros _ R. rewrite !Z.add_0_r in R. apply r_eats'; auto; lia.
Qed.

(* Carries telescope: x+F(m+1)-m is unchanged on the ascent. *)
Lemma ascend l : pz l -> forall h x, 2<=h -> 1<=x ->
  exists k, h<=k /\
    (forall i, h<=i -> (k<=i <-> x+F (h+1)-h <= F (i+2)-i-1)) /\
    (state k (tag h x) l -> RD h x l).
Proof.
  intros L h x. remember (Z.to_nat x) as n eqn:P. revert h x P.
  induction n as [n IH] using (well_founded_induction Wf_nat.lt_wf).
  intros h x -> M X. pose proof (Fstep h ltac:(lia)) as F0.
  destruct (Z_le_gt_dec x (V h+1)).
  - exists h. split; [lia|]. split; [|apply close; auto; lia].
    intros i I. split; [intros _|tauto].
    assert (J:0<=i-h) by lia. replace i with (h+(i-h)) at 1 2 by lia.
    generalize (i-h) J. apply natlike_ind.
    + rewrite Z.add_0_r. unfold F in *. lia.
    + intros k K IHk. replace (h+Z.succ k+2) with (h+k+1+2) by lia.
      pose proof (Fpos (h+k+1)). rewrite Fstep by lia. replace (h+k+1+1) with (h+k+2) by lia. lia.
  - pose proof (V_ge h). specialize (IH (Z.to_nat (x-V h-1)) ltac:(lia)
      (h+1) (x-V h-1) eq_refl ltac:(lia) ltac:(lia)) as (k & J & P & R).
    exists k. split; [lia|]. split.
    + intros i I. destruct (Z.eq_dec i h) as [->|].
      * unfold F in *; lia.
      * specialize (P i ltac:(lia)). replace (h+1+1) with (h+2) in P by lia. unfold F in *; lia.
    + rewrite tag_up in R by lia. intros G. apply r_up; try assumption; auto; lia.
Qed.

Lemma Fdiff i j : 2<=i -> i<=j -> F i-i<=F j-j.
Proof.
  intros I J. assert (N:0<=j-i) by lia. replace j with (i+(j-i)) by lia.
  generalize (j-i) N. apply natlike_ind; [rewrite Z.add_0_r; lia|].
  intros k K IH. replace (i+Z.succ k) with (i+k-1+2) by lia.
  rewrite Fstep by lia. pose proof (Fpos (i+k-1)). rewrite Z.sub_simpl_r. lia.
Qed.

Definition land_at b y :=
  if y <? (b+1)*t0 then b+1 else
  if y <? (b+3)*t0 then b+2 else
  if y <? (b+3)*t0+D then b+3 else b+4.
Definition crosses b y k :=
  b+1 <= k /\ y < (k+2)*t0 /\ (k=b+1 \/ (k-1)*t0<=y) /\
  (y < (b+5)*t0 -> k=land_at b y).
Lemma exact_level h b a y k :
  H<=h -> h<=b<=h+2 -> sep H C a y -> b+1<=k ->
  (forall i, b+1<=i -> (k<=i <-> a+F (b+2)-h <= F (i+2)-i-1)) ->
  crosses b y k.
Proof.
  intros M B S J G. assert (S0: forall i, h<=i ->
    if y <? i*t0 then a+10<=F i else F i+10<=a).
  { intros i I. specialize (S i 0 ltac:(lia) ltac:(lia)). change (2^0) with 1 in S.
    rewrite Z.mul_0_l,Z.add_0_r in S. destruct (y <? i*t0); lia. }
  split; [lia|]. split.
  - pose proof (G k J). pose proof (Fpos (b+2)). specialize (S0 (k+2) ltac:(lia)).
    destruct (Z.ltb_spec y ((k+2)*t0)); lia.
  - split.
    + destruct (Z.eq_dec k (b+1)); [auto|]. right.
      specialize (G (k-1) ltac:(lia)). specialize (S0 (k-1) ltac:(lia)).
      pose proof (Fdiff (b+2) k ltac:(lia) ltac:(lia)).
      rewrite (Fstep (k-1)),Z.sub_simpl_r in G by lia. destruct (Z.ltb_spec y ((k-1)*t0)); lia.
    + intros U. unfold land_at.
      pose proof (G (b+1) ltac:(lia)) as A. pose proof (G (b+2) ltac:(lia)) as B2.
      pose proof (G (b+3) ltac:(lia)) as X. specialize (G (b+4) ltac:(lia)).
      pose proof (S0 (b+1) ltac:(lia)) as V1. pose proof (S0 (b+3) ltac:(lia)) as V3.
      specialize (S0 (b+5) ltac:(lia)). specialize (S (b+3) 1 ltac:(lia) ltac:(lia)).
      change (2^1) with 2 in S. rewrite Z.mul_1_l in S.
      rewrite (Fstep (b+1)) in A by lia. rewrite (Fstep (b+2)) in B2 by lia.
      rewrite (Fstep (b+3)) in X by lia. rewrite (Fstep (b+4)) in G by lia.
      replace (b+1+1) with (b+2) in * by lia. replace (b+2+1) with (b+3) in * by lia.
      replace (b+3+1) with (b+4) in * by lia. replace (b+4+1) with (b+5) in * by lia.
      pose proof (Fstep (b+2) ltac:(lia)) as P.
      replace (b+2+1) with (b+3) in P by lia. replace (b+2+2) with (b+4) in P by lia.
      pose proof (Fpos (b+3)). destruct (Z.ltb_spec y ((b+5)*t0)); [|lia].
      repeat destruct (_ <? _); lia.
Qed.

Lemma read h t y a l : H<=h -> 0<=a -> pz l -> sep H C a y ->
  state h t (a::l) \/
  exists k, crosses (h+skip h t) y k /\
            (state k (xorb t (Z.odd a)) l -> state h t (a::l)).
Proof.
  intros M A L S. destruct (start _ t _ _ _ M A L S) as [F1 N].
  destruct (high h t) eqn:P; [destruct (Z_lt_ge_dec y ((h+3)*t0+D))|];
    try (left; apply F1; lia || assumption). all: right; specialize (N ltac:(auto)).
  all: assert (B:0<=skip h t<=2) by (unfold skip; destruct (high h t),(pv (h+1)); lia);
    destruct (ascend _ L (h+skip h t+1) (a+skip h t+1) ltac:(lia) ltac:(lia)) as (k & J & G & R);
    exists k; rewrite skip_tag in R; split; [|auto];
    eapply exact_level; [exact M|lia|exact S|exact J|];
    intros i I; specialize (G i I); replace (h+skip h t+1+1) with (h+skip h t+2) in G by lia; lia.
Qed.
End Read.
Open Scope Z_scope.

Definition cost h t := h + Z.b2z (high h t).
Lemma skip_one h t : cost (h+skip h t+1) (negb t)<=cost h t+3 /\
                     cost (h+skip h t+1) t<=cost h t+3.
Proof. unfold cost,skip. destruct (high h t),(pv (h+1)); lia. Qed.
Lemma skip_pair h t : let i:=h+skip h t+1 in cost (i+skip i t+1) t <= cost h t+4.
Proof. unfold cost. split_phase h t. Qed.

Section Bound.
Variables (H E lo hi:Z) (C:scale).
Hypothesis S : sound H E lo hi C.
Local Notation D := (unit C).
Local Notation T := (rate C).
Local Notation B := (bias C F1).
Local Notation Y := (fun (f:fac) i => bias C f+i*D).

(* Height costs at most 0.695 per level in log2 scale. Charge in
   hundredths: 3 levels per single, 4 per even pair, 6 per odd pair.
   An even pair therefore costs 278 while its exponent advances by 300. *)
Definition room g h t := 100*(cost h t*T) <= 100*B+g*D.
Definition stride (q:bool) : Z := if q then 417 else 278.
Definition bill g i k q := Z.max (g + stride q*k) (100*i+500+Z.max 300 (stride q)*k).
Definition fee g i := Z.max (g+209) (100*i+500).
Local Ltac facts := destruct S as [PH PD [PT PU] [B0 [B1 [B2 [B3 B4] ] ] ] ZS].
Lemma bound h t i a f l g :
  H<=h -> 0<=i<=E -> Bl lo hi f i a -> pz (a::l) -> room g h t ->
  (forall k, H<=k -> room (fee g i) k (xorb t (Z.odd a)) -> state k (xorb t (Z.odd a)) l) ->
  state h t (a::l).
Proof.
  intros M I A L U R. inversion L; subst. facts.
  destruct (read H C PH ltac:(lia) h t _ a l M ltac:(lia) ltac:(assumption) (ZS f i a I A))
    as [G|(k & (J & _ & W & _) & G)]; [exact G|]. apply G,R.
  - unfold skip in J; destruct (high h t),(pv (h+1)); lia.
  - unfold room in *. unfold fee.
    destruct W as [->|W].
    + pose proof (skip_one h t). destruct (Z.odd a); rewrite ?xorb_false_r,?xorb_true_r; nia.
    + assert (Y f i <= B+3*D+i*D) by (destruct f; lia).
      assert (cost k (xorb t (Z.odd a))<=k+1) by (unfold cost; lia). nia.
Qed.

Lemma pair h t i a b l g q :
  H<=h -> 0<=i -> i+2<=E -> Bl lo hi F3 i a -> Bl lo hi F1 (i+2) b ->
  Z.odd a=q -> Z.odd b=q -> pz (a::b::l) -> room g h t ->
  (forall k, H<=k -> room (bill g i 1 q) k t -> B+(i+2)*D < (k+2)*T -> state k t l) ->
  state h t (a::b::l).
Proof.
  intros M I I' A A' Pa Pb L U R. apply Forall_cons_iff in L as [LA L']. apply Forall_cons_iff in L' as [LB LL]. assert (L':pz (b::l)) by pzs. facts.
  destruct (read H C PH ltac:(lia) h t _ a (b::l) M ltac:(lia) ltac:(assumption)
    (ZS F3 i a ltac:(lia) A)) as [G|(j & (J & _ & W & _) & G)]; [exact G|].
  apply G. rewrite Pa. assert (J0:H<=j) by (unfold skip in J; destruct (high h t),(pv (h+1)); lia).
  destruct (read H C PH ltac:(lia) j (xorb t q) _ b l J0 ltac:(lia) ltac:(assumption)
    (ZS F1 (i+2) b ltac:(lia) A')) as [G'|(k & (K & KL & W' & _) & G')]; [exact G'|].
  apply G'. rewrite Pb,xorb_assoc,xorb_nilpotent,xorb_false_r. apply R; [| |exact KL].
  - unfold skip in K; destruct (high j (xorb t q)),(pv (j+1)); lia.
  - unfold room in *. pose proof (skip_one h t) as X.
    pose proof (skip_one j (xorb t q)) as X'.
    pose proof (skip_pair h t) as Z. cbv zeta in Z.
    assert (Z1: cost j (xorb t q)<=j+1) by (unfold cost; lia).
    assert (Z2: cost k t<=k+1) by (unfold cost; lia).
    unfold bill,stride. destruct W' as [->|W'].
    + destruct W as [->|W].
      * destruct q; rewrite ?xorb_false_r,?xorb_true_r in *; try rewrite negb_involutive in *; nia.
      * destruct q; rewrite ?xorb_false_r,?xorb_true_r in *; try rewrite negb_involutive in *; nia.
    + destruct q; nia.
Qed.

Lemma more g g' h t : room g h t -> g<=g' -> room g' h t.
Proof.
  unfold room. intros U V. eapply Z.le_trans; [exact U|].
  apply Z.add_le_mono_l,Z.mul_le_mono_nonneg_r; [facts|]; lia.
Qed.
Lemma climbs q t l n : forall h g i r, H<=h -> 0<=i -> i+3*Z.of_nat n<=E ->
  Cl lo hi q i n r -> pz (r++l) -> room g h t ->
  (forall k, H<=k -> room (bill g i (Z.of_nat n) q) k t ->
    (k=h /\ Z.of_nat n=0 \/ B+(i+3*Z.of_nat n-1)*D < (k+2)*T) -> state k t l) ->
  state h t (r++l).
Proof.
  induction n; intros h g i r M I J A P U R.
  - cbn [Cl] in A. subst. apply R; auto.
    eapply more; [exact U|]. unfold bill; rewrite !Z.mul_0_r; lia.
  - rewrite Nat2Z.inj_succ in J,R. destruct A as (a & b & r' & -> & A & A' & Pa & Pb & K).
    eapply pair; [exact M|exact I|lia|exact A|exact A'|exact Pa|exact Pb|exact P|exact U|].
    intros j M' U' L. eapply (IHn j _ (i+3) r'); [exact M'|lia|lia|exact K| |exact U'|].
    + now inversion P; subst; match goal with H:pz (b::_) |- _ => inversion H end.
    + intros k Mk Uk Lk. apply R; [assumption| |].
      * eapply more; [exact Uk|]. unfold bill,stride. destruct q; lia.
      * right. destruct Lk as [ [-> Lk]|Lk].
        -- replace (i+3*Z.succ (Z.of_nat n)-1) with (i+2) by lia. assumption.
        -- replace (i+3*Z.succ (Z.of_nat n)) with (i+3+3*Z.of_nat n) by lia. assumption.
Qed.
End Bound.
End Reader.

Module Run.
Import Numbers Rounds Writer Logs Reader BigUint FastRev List Bool.
Open Scope Z_scope.

(* The forward fold carries only an upper bound and one parity bit. *)
Definition mx a b := if (a <=? b)%B then b else a.
Lemma mx_ok a b : val (mx a b) = Z.max (val a) (val b).
Proof. unfold mx. rewrite bleb_ok. destruct (Z.leb_spec (val a) (val b)); lia. Qed.

Fixpoint scan (E:BZ) xs (g:BZ) t : option (BZ*bool) :=
  match xs with
  | [] => Some (g,t)
  | OneB _ i q::ys => if (($0<=?i) && (i<=?E))%B then
      scan E ys (mx (g+$209)%B ($100*i+$500)%B) (xorb t q) else None
  | ClmB i k q::ys => if (($0<=?i) && ($0<=?k) && (i+$3*k<=?E))%B then
      scan E ys (mx (g+$(stride q)*k)%B ($100*i+$500+$(Z.max 300 (stride q))*k)%B) t
      else None
  end.
Section Run.
Variables (H:Z) (E:BZ) (lo hi:Z) (C:scale).
Hypothesis S:sound H (val E) lo hi C.
Local Notation D := (unit C).
Local Notation T := (rate C).
Local Notation B := (bias C F1).
Lemma scan_ok ys u z : forall xs g t h l, scan E xs g t = Some (u,z) ->
  H<=h -> room C (val g) h t -> pz l -> Bs lo hi (map vg xs ++ ys) l ->
  (forall m r, H<=m -> room C (val u) m z -> pz r -> Bs lo hi ys r -> state m z r) -> state h t l.
Proof.
  induction xs as [| [f i q|i k q] xs IH]; intros g t h l G M U P A R; cbn [map vg List.app Bs] in A.
  - injection G as -> ->. eauto.
  - cbn [scan] in G. destruct (_ && _)%bool eqn:I; [|discriminate].
    vals. rewrite andb_true_iff,!Z.leb_le in I. destruct A as (a & r & -> & W & Pa & V).
    eapply (bound _ _ _ _ _ S); [exact M|exact I|exact W|exact P|exact U|].
    intros j X Y. rewrite Pa. inversion P; subst. eapply IH; [eassumption|exact X| |assumption|exact V|exact R].
    rewrite mx_ok. vals. exact Y.
  - cbn [scan] in G. destruct (_ && _)%bool eqn:I; [|discriminate].
    vals. rewrite !andb_true_iff,!Z.leb_le in I. destruct A as (r & tail & -> & X & Y).
    eapply (climbs _ _ _ _ _ S q t tail (Z.to_nat (val k)) h (val g) (val i) r);
      [exact M|lia|lia|exact X|exact P|exact U|].
    intros j J V _. apply Forall_app in P as [_ P]. eapply IH; [exact G|exact J| |exact P|exact Y|exact R].
    rewrite mx_ok. vals. rewrite Z2Nat.id in V by lia. exact V.
Qed.
End Run.

(* The small exact tail. *)
Fixpoint play C E w h t :=
  match w with
  | One f i q::r =>
    let y:= bias C f + times i (unit C) in
    let at_level m := times m (rate C) in
    let b:=h+skip h t in
    if (0<=?i)&&(i<=?E) then
    if high h t && (at_level (h+3) + unit C <=? y) then true else
    if y <? at_level (b+5) then
      let j:= if y <? at_level (b+1) then b+1 else
              if y <? at_level (b+3) then b+2 else
              if y <? at_level (b+3)+unit C then b+3 else b+4 in play C E r j (xorb t q)
    else false else false
  | _ => false
  end.
Fixpoint zone C E w t h n :=
  match n with O => true | S k => play C E w h t && zone C E w t (h+1) k end.

Fixpoint pairs (n:nat) i q r :=
  match n with O=>r | S k=>One F3 i q :: One F1 (i+2) q :: pairs k (i+3) q r end.

Lemma split_tail lo hi q ys m : forall n i l r, Cl lo hi q i (n+m) l -> Bs lo hi ys r ->
  exists x y, l++r=x++y /\ Cl lo hi q i n x /\ Bs lo hi (pairs m (i+3*Z.of_nat n) q ys) y.
Proof.
  induction n; intros i l r X Y.
  - exists [],(l++r). split; [now simpl|]. split; [reflexivity|].
    replace (i+3*Z.of_nat 0) with i by lia. cbn [Nat.add] in X.
    revert i l X. induction m; intros i l X; [now cbn [Cl] in X; subst|].
    destruct X as (a & b & l' & -> & A & B & P & Q & X).
    cbn [pairs Bs List.app]. exists a,(b::l'++r). repeat split; auto; try apply A.
    exists b,(l'++r). repeat split; auto; try apply B.
  - destruct X as (a & b & l' & -> & A & B & P & Q & X).
    destruct (IHn _ _ _ X Y) as (x & y & K & J & R).
    exists (a::b::x),y. split; [now cbn; rewrite K|]. split.
    + exists a,b,x. repeat split; auto; apply A || apply B.
    + replace (i+3*Z.of_nat (S n)) with (i+3+3*Z.of_nat n) by lia; exact R.
Qed.

Section Endgame.
Variables (H E lo hi:Z) (C:scale).
Hypothesis S:sound H E lo hi C.
Local Notation D := (unit C).
Local Notation T := (rate C).
Local Notation B := (bias C F1).
Lemma play_ok w : forall h t l, H<=h -> pz l -> Bs lo hi w l -> play C E w h t = true -> state h t l.
Proof.
  destruct S as [PH PD [PT PU] _ ZS].
  induction w as [| [f i q|i k q] w IH]; intros h t l M L A P; try discriminate.
  destruct A as (a & r & -> & W & Q & U). cbn [play] in P. cbv zeta in P. rewrite !times_ok in P.
  destruct (_ && _)%bool eqn:J in P; [|discriminate].
  rewrite andb_true_iff,!Z.leb_le in J. apply Forall_cons_iff in L as [La L].
  specialize (ZS f i a J W) as Sep.
  destruct (_ && _)%bool eqn:G in P.
  - rewrite andb_true_iff,Z.leb_le in G. exact (proj1 (start H C PH ltac:(lia) h t _ a r M La L Sep) (proj1 G) (proj2 G)).
  - destruct (_ <? _)%Z eqn:K in P; [|discriminate]. apply Z.ltb_lt in K.
    destruct (read H C PH ltac:(lia) h t _ a r M La L Sep) as [F|(k & (J1 & _ & _ & R) & F)]; auto.
    apply F,IH; [unfold skip in J1; destruct (high h t),(pv (h+1)); lia|exact L|exact U|].
    rewrite Q,(R K); exact P.
Qed.

Lemma zone_ok n w t h l : forall x, H<=h -> pz l -> Bs lo hi w l ->
  x<=h<x+Z.of_nat n -> zone C E w t x n=true -> state h t l.
Proof.
  induction n; intros x M L A I Z; [lia|].
  cbn [zone] in Z. apply andb_true_iff in Z as [G K].
  destruct (Z.eq_dec h x) as [->|]; [eapply play_ok;eauto|].
  eapply (IHn (x+1)); auto; lia.
Qed.

(* Cut the last climb n pairs before its end. The two bounds on height
   leave only 12 possible offsets from floor ((B+j*D)/T). *)
Definition last i (k:Z) g t q n ys :=
  let m:=k-Z.of_nat n in let j:=i+3*m in
  if (0<=?i)&&(0<?m)&&(j<=?E)&&(bill g i m q<=?100*j+500) then
    zone C E (pairs n j q ys) t ((B+times j D)/T-3) 12
  else false.

Lemma last_ok i k g t q n ys h l : last i k g t q n ys=true ->
  H<=h -> room C g h t -> pz l -> Bs lo hi (Clm i k q :: ys) l -> state h t l.
Proof.
  intros G M U L (x & y & -> & A & R).
  unfold last in G. cbv zeta in G. set (m:=k-Z.of_nat n) in *.
  destruct (_ && _)%bool eqn:K in G; [|discriminate].
  rewrite !andb_true_iff,!Z.leb_le,Z.ltb_lt in K.
  destruct K as [ [ [I P] J] V]. rewrite times_ok in G.
  replace (Z.to_nat k) with (Z.to_nat m + n)%nat in A by (unfold m in *; lia).
  destruct (split_tail _ _ _ _ _ _ _ _ _ A R) as (r & s & X & W & Y).
  rewrite Z2Nat.id in Y by lia. rewrite X in L |- *.
  eapply (climbs _ _ _ _ _ S q t s _ h g i r);
    [exact M|lia| |exact W|exact L|exact U|].
  - lia.
  - intros a N F Z. rewrite Z2Nat.id in F,Z by lia.
    destruct Z as [ [Z1 Z2]|Z]; [lia|]. apply Forall_app in L as [_ L].
    eapply zone_ok; [exact N|exact L|exact Y| |exact G].
    apply (more H E lo hi C S) with (g':=100*(i+3*m)+500) in F; try assumption.
    unfold room,cost in F. destruct S as [PH PD [PT PU] _ _].
    set (j:=i+3*m) in *. set (y0:=B+j*D) in *.
    assert (T0:0<T) by lia. pose proof (Z.div_mod y0 T ltac:(lia)).
    pose proof (Z.mod_pos_bound y0 T T0).
    change (Z.of_nat 12) with 12. unfold y0 in *.
    set (b:=(B+j*D)/T) in *. destruct (high a t); cbn [Z.b2z] in F; nia.
Qed.
End Endgame.

Definition finish E C H x g n :=
  match g with
  | a::b::c::d::e::ClmB i k q::xs =>
    match scan E (fast_rev xs) (bz (100*(H+1))) (tag H (val x)) with
    | Some (u,z) => last (val E) C (val i) (val k) (val u) z q n (map vg [e;d;c;b;a])
    | None => false end
  | _=>false end.
Lemma finish_ok E C H x g n lo hi l :
  sound H (val E) lo hi C -> 1<=val x<=V H ->
  pz l -> Bs lo hi (rev (map vg g)) l -> finish E C H x g n=true -> RD H (val x) l.
Proof.
  intros S X L A G.
  destruct g as [|a [|b [|c [|d [|e [| [|i k q] xs] ] ] ] ] ]; try discriminate.
  unfold finish in G. rewrite fast_rev_spec in G.
  destruct (scan _ _ _ _) as [ [u z]|] eqn:P in G; [|discriminate].
  rewrite <-map_rev in A. cbn [rev] in A. rewrite <-!app_assoc in A. cbn [List.app] in A.
  rewrite map_app in A. apply close; [exact (baseH _ _ _ _ _ S)|exact L|lia|].
  eapply (scan_ok _ _ _ _ _ S _ _ _ _ _ _ _ _ P); [lia| |exact L|exact A|].
  - rewrite bz_ok. unfold room,cost. destruct S as [PH PD [PT PU] [B0 _] _].
    destruct (high H (tag H (val x))); cbn [Z.b2z]; nia.
  - intros m r M U R Y. exact (last_ok _ _ _ _ _ S _ _ _ _ _ _ _ m r G M U R Y).
Qed.

(* Exact and symbolic run lengths, dispensable final segments, log
   precision, Euclid budget, exact pairs. All guesses are checked. *)
Record config := Conf { px:N; pp:N; drop:N; prec:N; steps:N; window:nat }.
Definition top (g:list segB) := match g with OneB _ i _::_ => (i+$1)%B | _ => ($0)%B end.
Definition test A (t:xst) :=
  match itn xstep (N.to_nat (px A)) t with None => false | Some (m,v0,v1,j,r,s) =>
  let d := ($64*(v0+v1+$4))%B in if (d <? s)%B then
  match itn pstep (N.to_nat (pp A)) (m,v0,v1,j,r,($0)%B,(s-d)%B,(s+d)%B,bodd s,[]) with
  | Some (h,v,_,x,[],_,lo,hi,_,gs) =>
    if (2 <=? h) && (x <=? v)%B then
      let g := skipn (N.to_nat (drop A)) gs in
      match make (N.to_nat (prec A)) (N.to_nat (steps A)) h (val (top g)) (val lo) (val hi) with
      | Some C => finish (top g) C h x g (window A)
      | None => false end
    else false
  | _ => false end else false end.
Theorem test_ok A t : XI t -> test A t = true -> XD t.
Proof.
  intros I K. unfold test in K. destruct (itn xstep _ t) as [ [ [ [ [ [m v0] v1] j] r] s]|] eqn:E1; [|discriminate].
  apply xiter in E1 as [I1 G1]; [|exact I]. apply G1. clear I G1. destruct I1 as (E0 & E1 & Hm & Hj & Es & Hr).
  cbv zeta in K. destruct (_ <? s)%B eqn:S0; [|discriminate]. vals. apply Z.ltb_lt in S0.
  destruct (itn pstep _ _) as [ [ [ [ [ [ [ [ [ [h v] v'] x] L] e] lo] hi] s'] gs]|] eqn:E2; [|discriminate].
  destruct L; [|discriminate]. destruct ((_ <=? h) && _) eqn:M; [|discriminate].
  rewrite andb_true_iff,bleb_ok,!Z.leb_le in M. destruct M as [M U].
  set (n := N.to_nat (drop A)) in *. set (g := skipn n gs) in *.
  destruct (make _ _ _ _ _ _) as [C|] eqn:E4; [|discriminate]. apply make_ok in E4; [|exact M].
  refine (piter _ _ _ E2 _ (map val r) _).
  - intros r' (F0 & _ & _ & Fj & _ & _ & _ & _ & Fr & l & Er & B). subst r'.
    rewrite F0 in U. rewrite <- (firstn_skipn n gs),map_app,rev_app_distr in B.
    apply Bs_front in B as (u & z & -> & B). cbn [map List.app] in Fr |- *.
    apply Forall_app in Fr as [P _].
    pose proof (finish_ok _ _ _ _ _ _ _ _ _ E4 (conj Fj U) P B K) as G.
    unfold DT,DM. rewrite map_app. apply G.
  - pose proof (sm_pz (map val r) Hr). unfold PI,spare. vals. rewrite <-Es. change (2^0) with 1.
    do 5 (split; [assumption || lia|]). split; [lia|]. split; [lia|].
    split; [reflexivity|]. split; [exact Hr|]. exists []. split; [now rewrite app_nil_r|reflexivity].
Qed.

Lemma check A j r : 1 <= j -> pz r ->
  test A (1,$1,$3,$j,map bz r,$(sm r))%B = true -> DT 1 j r.
Proof.
  intros J R K. assert (Er : map val (map bz r) = r)
    by (rewrite map_map; rewrite <-(map_id r) at 2; apply map_ext, bz_ok).
  apply test_ok in K.
  - unfold XD in K. now rewrite Er, bz_ok in K.
  - unfold XI. rewrite Er,!bz_ok. repeat split; auto; lia.
Qed.
End Run.

Import Individual62 Tape Numbers Rounds Initial Writer Run List Bool.
Open Scope Z_scope.
Theorem halt : halts tm c0.
Proof.
  apply haltA. apply (check (Conf 320 2794 881 870 4408 50) 3 [4;4;12;26]);
    [lia|repeat constructor; lia|native_check_eq|cbn; repeat constructor|cbn; lia].
Qed.
End TM1.

Module TM2.
Import Individual62 TM1.Tape TM1.Rounds TM1.Initial TM1.Run List Bool.
Open Scope Z_scope.
Definition tm := Eval compute in (TM_from_str "1RB1LF_1RC1LD_1LB1LE_1LE0LD_0LA0RE_1RD---"%string).
Lemma start : stop 1 1 [4;4;12]%nat 20 -> halts tm c0.
Proof. mirror (fun q => match q with A => D | B => E | C => A | D => B | E => C | F => F end) haltC. Qed.
Theorem halt : halts tm c0.
Proof.
  apply start. apply (check (Conf 4400 37711 1074 12960 84788 52) 1 [4;4;12]);
    [lia|repeat constructor; lia|native_check_eq|cbn; repeat constructor|cbn; lia].
Qed.
End TM2.
Print Assumptions TM1.halt.
Print Assumptions TM2.halt.
