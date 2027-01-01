(** Rows of size at most 55 in one machine word. *)
From Coq Require Import NArith ZArith Uint63 PArray List Bool Lia. Import ListNotations.
From Halt1RB1LE Require Import El RowPoly RowTree RowTreeOk RowStep RowRead RowOk Mach Words Rows Prog Rep.
Open Scope N_scope.
Definition RS (n p : int) (c : list el) := nn n <= 55 /\ exists xs, size xs = nn n /\ pol xs = nn p /\ c = cs xs.
Lemma RS_lt n p c : RS n p c -> nn p < 2 ^ nn n. Proof. intros (_ & xs & <- & <- & _). apply pol_lt. Qed.
Lemma RS_0 n p c : RS n p c -> nn n = 0 -> c = []. Proof. intros (_ & xs & h & _ & ->) e. rewrite e in h. destruct xs. reflexivity. cbn [size] in h. lia. Qed.
Lemma RS00 : RS 0 0 []. Proof. split. discriminate. exists []. auto. Qed.
Lemma nn_mask32 x : nn (x land RowTree.mask)%uint63 = low (nn x) 32. Proof. exact (nn_mask x 32 eq_refl). Qed.
Lemma ofi_ok n p : nn p < 2 ^ nn n -> nn n <= 62 -> V (ofi n p) (nn n) (nn p) /\ Full (ofi n p).
Proof.
  intros h hn. unfold ofi. set (t := Nd _ _). assert (w : wf 1 t /\ val 1 t = nn p).
  { unfold t. cbn [wf val lo hi lf]. rewrite nn_mask32, nn_shr. change (nn 32) with 32. change (sz 0) with 32. split; [split|]. apply low_lt. eapply shr_lt. exact h. lia. apply low_add. }
  destruct w as [w e]. rewrite <- e in *. apply norw_ok. exact w. exact h. assert (62 <= 2 ^ 44) by discriminate. lia.
Qed.
Lemma ofi_rc n p c : RS n p c -> RC (ofi n p) c.
Proof. intros k. assert (l := RS_lt _ _ _ k). destruct k as (h & xs & e1 & e2 & ->). exists xs. split; [|reflexivity]. apply Rep_V. rewrite e1, e2. apply ofi_ok; [exact l|lia]. Qed.
Lemma lt_pow32 x y : x < 2 ^ 32 -> y < 2 ^ 31 -> x ^^ (y << 32) < 2 ^ 63.
Proof. intros. apply xor_lt. eapply lt_le. exact H. lia. eapply shl_lt. exact H0. lia. Qed.
Lemma toi_ok r n v : V r n v -> n <= 55 -> nn (toi r) = v.
Proof.
  intros (_ & <- & w & l & _) hn. unfold toi. destruct (refit_ok 1 (rd r) (rP r) w) as [a b]. eapply lt_le. exact l. change (sz 1) with 64. lia.
  cbv zeta. set (t := refit _ _ _) in *. destruct a as [a0 a1]. cbn [val] in b. change (sz 0) with 32 in b. rewrite <- b in l |- *.
  rewrite nn_xor. f_equal. refine (nn_shl' _ 32%uint63 31 _ _); [|discriminate].
  assert (q : (nn (lf (lo t)) ^^ (nn (lf (hi t)) << 32)) >> 32 = nn (lf (hi t))). { apply N.bits_inj. intros j. rewrite tb_shr, N.lxor_spec, tb_shl. rewrite (pow_tb _ 32 _ a0) by lia. destruct (N.leb_spec 32 (j + 32)); [|lia]. rewrite xorb_false_l. cbn [andb]. f_equal. lia. }
  rewrite <- q. eapply shr_lt. exact l. lia.
Qed.
Lemma toi_rs r c : RC r c -> nn (rn r) <= 55 -> RS (rn r) (toi r) c.
Proof. intros (xs & h & ->) hn. split. exact hn. exists xs. assert (k := h). apply Rep_V in k. destruct h as (e & _). rewrite <- e in *. split. reflexivity. split; [|reflexivity]. symmetry. eapply toi_ok. exact k. exact hn. Qed.

Lemma nn1shl s : nn s < 63 -> nn (1 << s)%uint63 = 2 ^ nn s. Proof. intros. rewrite (nn_shl' 1 s 1); [|reflexivity|lia]. apply one_shl. Qed.
Lemma RS_app a b x y c d : RS a x c -> RS b y d -> nn a + nn b <= 55 -> RS (a + b) ((x << b) lxor y) (c ++ d).
Proof.
  intros ha hb h. assert (l := RS_lt _ _ _ ha). assert (63 < 2 ^ 63) by reflexivity. assert (e : nn (a + b)%uint63 = nn a + nn b) by (apply nn_add; lia). split. lia.
  destruct ha as (_ & xs & a1 & a2 & ->), hb as (_ & ys & b1 & b2 & ->). exists (xs ++ ys). rewrite size_app, pol_app, nn_xor, (nn_shl' _ _ (nn a)) by (assumption || lia). rewrite a1, a2, b1, b2, e. split. reflexivity. split. reflexivity. symmetry. apply cs_app.
Qed.
(** The first counter. *)
Lemma take_rs n p t c : RS n p c -> nn t < nn n -> nn (p >> t)%uint63 = 1 -> exists c', c = ctrI (n - 1 - t) :: c' /\ RS t (p lxor (1 << t)) c'.
Proof.
  intros (hn & xs & e1 & e2 & ->) ht h1. rewrite nn_shr in h1.
  assert (hb : N.testbit (pol xs) (nn t) = true). { rewrite e2. replace (nn t) with (0 + nn t) by lia. rewrite <- tb_shr, h1. reflexivity. }
  destruct (pol_cut xs _ hb) as (a & b & -> & s1 & p1 & p2 & s2). rewrite e2, h1 in p1. destruct (pol_one a p1) as [k ->]. lia. exists (cs b). split.
  - rewrite cs_app. change (ctrI ?a :: ?b) with ([ctrI a] ++ b). rewrite ctr_cs, sub_n by exact ht. cbn [size] in s2. do 3 f_equal. lia.
  - split. lia. exists b. split. exact s1. split; [|reflexivity]. rewrite p2, e2, nn_xor, nn1shl by lia. rewrite <- (low_add (nn p) (nn t)) at 2. rewrite h1, one_shl. xx.
Qed.

(** ** Dividing by [(1 + x)^c] *)
Lemma R_up X a b : a <= b -> R b ((X << a) ^^ (X >> (b - a))) = (X << a) ^^ (X >> (2 * b - a)).
Proof.
  intros. unfold R. rewrite shr_xor, shr_shr. replace ((X << a) >> b) with (X >> (b - a)). replace (b - a + b) with (2 * b - a) by lia. xx.
  apply N.bits_inj. intros j. rewrite !tb_shr, tb_shl. destruct (N.leb_spec a (j + b)); [|lia]. cbn [andb]. f_equal. lia.
Qed.
Lemma nn_R y s : nn (y lxor (y >> s))%uint63 = R (nn s) (nn y). Proof. rewrite nn_xor, nn_shr. reflexivity. Qed.
Lemma R_up0 X a : R a (X ^^ (X << a)) = (X << a) ^^ (X >> a).
Proof. rewrite N.lxor_comm. replace X with (X >> (a - a)) at 2 by (rewrite N.sub_diag; apply N.shiftr_0_r). rewrite R_up by lia. do 2 f_equal. lia. Qed.
Lemma shr_big X a k : X < 2 ^ k -> k <= a -> X >> a = 0. Proof. intros. apply N.bits_inj. intros j. rewrite tb_shr, N.bits_0. apply (pow_tb _ k); [assumption|lia]. Qed.
Definition e8 (y : int) : int := (let y := y lxor (y >> 8) in let y := y lxor (y >> 16) in y lxor (y >> 32))%uint63.
Definition e4 (y : int) : int := (let y := y lxor (y >> 4) in let y := y lxor (y >> 8) in let y := y lxor (y >> 16) in y lxor (y >> 32))%uint63.
Definition e2 (y : int) : int := (let y := y lxor (y >> 2) in let y := y lxor (y >> 4) in let y := y lxor (y >> 8) in let y := y lxor (y >> 16) in y lxor (y >> 32))%uint63.
Definition e1 (y : int) : int := (let y := y lxor (y >> 1) in let y := y lxor (y >> 2) in let y := y lxor (y >> 4) in let y := y lxor (y >> 8) in let y := y lxor (y >> 16) in y lxor (y >> 32))%uint63.
Lemma st8 y X : nn y = X ^^ (X << 8) -> X < 2 ^ 55 -> nn (e8 y) = X << 8.
Proof.
  intros e l. unfold e8. cbv zeta. rewrite !nn_R, e. change (nn 8) with 8. change (nn 16) with 16. change (nn 32) with 32. rewrite R_up0.
  change (X >> 8) with (X >> (16 - 8)). rewrite R_up by lia. change (2 * 16 - 8) with (32 - 8). rewrite R_up by lia. rewrite (shr_big X (2 * 32 - 8) 55 l) by lia. apply N.lxor_0_r.
Qed.
Lemma st4 y X : nn y = X ^^ (X << 4) -> X < 2 ^ 59 -> nn (e4 y) = X << 4.
Proof.
  intros e l. unfold e4. cbv zeta. rewrite !nn_R, e. change (nn 4) with 4. change (nn 8) with 8. change (nn 16) with 16. change (nn 32) with 32. rewrite R_up0.
  change (X >> 4) with (X >> (8 - 4)). rewrite R_up by lia. change (2 * 8 - 4) with (16 - 4). rewrite R_up by lia. change (2 * 16 - 4) with (32 - 4). rewrite R_up by lia. rewrite (shr_big X (2 * 32 - 4) 59 l) by lia. apply N.lxor_0_r.
Qed.
Lemma st2 y X : nn y = X ^^ (X << 2) -> X < 2 ^ 61 -> nn (e2 y) = X << 2.
Proof.
  intros e l. unfold e2. cbv zeta. rewrite !nn_R, e. change (nn 2) with 2. change (nn 4) with 4. change (nn 8) with 8. change (nn 16) with 16. change (nn 32) with 32. rewrite R_up0.
  change (X >> 2) with (X >> (4 - 2)). rewrite R_up by lia. change (2 * 4 - 2) with (8 - 2). rewrite R_up by lia. change (2 * 8 - 2) with (16 - 2). rewrite R_up by lia. change (2 * 16 - 2) with (32 - 2). rewrite R_up by lia. rewrite (shr_big X (2 * 32 - 2) 61 l) by lia. apply N.lxor_0_r.
Qed.
Lemma st1 y X : nn y = X ^^ (X << 1) -> X < 2 ^ 62 -> nn (e1 y) = X << 1.
Proof.
  intros e l. unfold e1. cbv zeta. rewrite !nn_R, e. change (nn 1) with 1. change (nn 2) with 2. change (nn 4) with 4. change (nn 8) with 8. change (nn 16) with 16. change (nn 32) with 32. rewrite R_up0.
  change (X >> 1) with (X >> (2 - 1)). rewrite R_up by lia. change (2 * 2 - 1) with (4 - 1). rewrite R_up by lia. change (2 * 4 - 1) with (8 - 1). rewrite R_up by lia. change (2 * 8 - 1) with (16 - 1). rewrite R_up by lia. change (2 * 16 - 1) with (32 - 1). rewrite R_up by lia. rewrite (shr_big X (2 * 32 - 1) 62 l) by lia. apply N.lxor_0_r.
Qed.
Lemma D_part k r P s : D (2 ^ k + r) P << s = (D r P << s) ^^ ((D r P << s) << (2 ^ k)).
Proof. rewrite D_add, D_pow, shl_xor, !shl_shl. f_equal. f_equal. lia. Qed.
Lemma upto8 c : nn c <= 8 -> In c [0; 1; 2; 3; 4; 5; 6; 7; 8]%uint63.
Proof.
  intros h. assert (e : forall k, nn c = nn k -> c = k) by (intros; apply nn_inj; assumption). assert (q : nn c = 0 \/ nn c = 1 \/ nn c = 2 \/ nn c = 3 \/ nn c = 4 \/ nn c = 5 \/ nn c = 6 \/ nn c = 7 \/ nn c = 8) by lia.
  repeat destruct q as [q|q]; [rewrite (e 0%uint63 q)|rewrite (e 1%uint63 q)|rewrite (e 2%uint63 q)|rewrite (e 3%uint63 q)|rewrite (e 4%uint63 q)|rewrite (e 5%uint63 q)|rewrite (e 6%uint63 q)|rewrite (e 7%uint63 q)|rewrite (e 8%uint63 q)]; cbn; tauto.
Qed.
Lemma div8_e c S : div8 c S = (let S := if c land 8 =? 0 then S else e8 S in let S := if c land 4 =? 0 then S else e4 S in let S := if c land 2 =? 0 then S else e2 S in if c land 1 =? 0 then S else e1 S)%uint63.
Proof. reflexivity. Qed.
Lemma div8_ok c S P : nn c <= 8 -> P < 2 ^ 55 -> nn S = D (nn c) P -> nn (div8 c S >> c)%uint63 = P.
Proof.
  intros hc hP e. rewrite nn_shr. assert (G : nn (div8 c S) = P << nn c).
  { assert (b : forall r s k, 55 + r + s <= k -> D r P << s < 2 ^ k) by (intros; eapply shl_lt; [apply D_lt; exact hP|lia]).
    rewrite <- (N.shiftl_0_r (D _ P)) in e. apply upto8 in hc. rewrite div8_e. cbv zeta. cbn [In] in hc.
    repeat (destruct hc as [<-|hc]); [..|destruct hc];
    repeat match goal with |- context [if ?x then _ else _] => let y := eval vm_compute in x in change x with y; cbv iota end.
    - exact e.
    - change (nn 1) with (2 ^ 0 + 0) in e. rewrite D_part in e. refine (eq_trans (st1 _ _ e _) _); [apply b; vm_compute; discriminate|]. rewrite shl_shl. reflexivity.
    - change (nn 2) with (2 ^ 1 + 0) in e. rewrite D_part in e. refine (eq_trans (st2 _ _ e _) _); [apply b; vm_compute; discriminate|]. rewrite shl_shl. reflexivity.
    - change (nn 3) with (2 ^ 1 + 1) in e. rewrite D_part in e. apply st2 in e; [|apply b; vm_compute; discriminate]. rewrite shl_shl in e. change 1 with (2 ^ 0 + 0) in e at 1. rewrite D_part in e.
      apply st1 in e; [|apply b; vm_compute; discriminate]. rewrite shl_shl in e. exact e.
    - change (nn 4) with (2 ^ 2 + 0) in e. rewrite D_part in e. refine (eq_trans (st4 _ _ e _) _); [apply b; vm_compute; discriminate|]. rewrite shl_shl. reflexivity.
    - change (nn 5) with (2 ^ 2 + 1) in e. rewrite D_part in e. apply st4 in e; [|apply b; vm_compute; discriminate]. rewrite shl_shl in e. change 1 with (2 ^ 0 + 0) in e at 1. rewrite D_part in e.
      apply st1 in e; [|apply b; vm_compute; discriminate]. rewrite shl_shl in e. exact e.
    - change (nn 6) with (2 ^ 2 + 2) in e. rewrite D_part in e. apply st4 in e; [|apply b; vm_compute; discriminate]. rewrite shl_shl in e. change 2 with (2 ^ 1 + 0) in e at 1. rewrite D_part in e.
      apply st2 in e; [|apply b; vm_compute; discriminate]. rewrite shl_shl in e. exact e.
    - change (nn 7) with (2 ^ 2 + 3) in e. rewrite D_part in e. apply st4 in e; [|apply b; vm_compute; discriminate]. rewrite shl_shl in e. change 3 with (2 ^ 1 + 1) in e at 1. rewrite D_part in e.
      apply st2 in e; [|apply b; vm_compute; discriminate]. rewrite shl_shl in e. change 1 with (2 ^ 0 + 0) in e at 1. rewrite D_part in e.
      apply st1 in e; [|apply b; vm_compute; discriminate]. rewrite shl_shl in e. exact e.
    - change (nn 8) with (2 ^ 3 + 0) in e. rewrite D_part in e. refine (eq_trans (st8 _ _ e _) _); [apply b; vm_compute; discriminate|]. rewrite shl_shl. reflexivity. }
  rewrite G. apply N.bits_inj. intros j. rewrite tb_shr, tb_shl. destruct (N.leb_spec (nn c) (j + nn c)); [|lia]. cbn [andb]. f_equal. lia.
Qed.
