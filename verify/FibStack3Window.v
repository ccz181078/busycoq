(** * The last blocks before a fatal one, read from every possible level and parity *)
From BusyCoq Require Import FibBig FibStack3 FibStack3Hard FibStack3Laws GoldenLog FibStack3Read FibStack3Log
  FibStack3Run FibStack3Exact FibStack3Events FibStack3Bound.
From Coq Require Import ZArith Lia List Bool.
Import ListNotations.
Ltac Zify.zify_post_hook ::= idtac.
Open Scope Z_scope.
Open Scope list_scope.
Notation NL := (map Z.to_nat).
Notation pvZ := FibStack3Read.pv.

(** ** The reader for halting states with a known parity *)
Section Reader.
Variable Dead : nat*nat*list nat*nat -> Prop.
Hypothesis R : Rules Dead.
Variable κ : bool.
Definition RP m x l := Z.odd (m + x + V (m+1) + sm l) = κ -> DeadAt Dead (Z.to_nat m) (Z.to_nat x) (NL l).
Lemma p_step d ds m x l m1 x1 l1 : GZ d ds m x l m1 x1 l1 -> 0 <= m -> 0 <= x -> pz l -> 0 <= m1 -> 0 <= x1 -> pz l1 ->
  RP m1 x1 l1 -> RP m x l.
Proof.
  intros G Hm Hx Hl Hm1 Hx1 Hl1 K P. assert (M : Mid (Z.to_nat m) (Z.to_nat x) (NL l) (Z.to_nat m1) (Z.to_nat x1) (NL
      l1)).
  { apply (Go_mid true). exists d, ds. split; [discriminate|exact G]. }
  apply (Mid_dead Dead R _ _ _ _ _ _ M), K. rewrite <-P. destruct M as [M _].
  apply (f_equal Z.of_nat) in M. rewrite !Nat2Z.inj_mod, !Nat2Z.inj_add, !vVS, !(list_sum_len) in M by assumption.
  pose proof (V_ge (m+1)). pose proof (V_ge (m1+1)). rewrite !Z2Nat.id in M by assumption.
  change (Z.of_nat 2) with 2 in M. rewrite !Zmod_odd in M.
  destruct (Z.odd (m + _ + _ + _)), (Z.odd (m1 + _ + _ + _)); congruence.
Qed.
#[export] Instance par_reader : Reader.
Proof.
  refine {| up := true; RD := RP |}.
  - intros m x l Hm Hl H. pose proof (V_ge m). apply (p_step _ _ _ _ _ _ _ _ (e_up m x l Hm H)); try assumption; lia.
  - intros m l x Hm Hl H1 H2. pose proof (e_turns (m+2) x l 1 ltac:(lia) H1 ltac:(lia) ltac:(lia)) as G.
    apply (p_step _ _ _ _ _ _ _ _ G); try assumption; lia.
  - intros m a l Hm Ha Hl. pose proof (e_eat (m+1) a l ltac:(lia) Ha) as G. replace (m+1+1) with (m+2) in G by lia.
    pose proof (V_ge (m+1)). apply (p_step _ _ _ _ _ _ _ _ G); try assumption; try lia. now constructor.
  - intros m a l Hm Ha Hl O K. pose proof (e_zero (m+1) a l ltac:(lia) Ha ltac:(unfold evok, ok_size in *; intuition
      lia)) as G.
    replace (m+1+1) with (m+2) in G by lia. pose proof (V_ge (m+1)).
    apply (p_step _ _ _ _ _ _ _ _ G); try (constructor; [lia|assumption]); try lia; [destruct (_ <? _); lia|].
    destruct (_ <? a); [apply (K 3)|apply (K 1)]; auto.
Defined.
#[export] Instance par_fatals : Fatals par_reader.
Proof.
  intros m a l Hm Ha Hl H _ z N. apply (ru_fatal R). cbn [map List.app]. pose proof (V_ge (m+1)). pose proof (V_ge
      (m+4)).
  replace (Z.to_nat (V (m+1) + 1)) with (v (Z.to_nat (m+1)) + 1)%nat by (rewrite vV; lia).
  replace (Z.to_nat (m+1)) with (S (Z.to_nat m)) by lia.
  replace (Z.to_nat a) with (2 * v (S (S (S (S (Z.to_nat m))))) + (Z.to_nat a - 2 * v (S (S (S (S (Z.to_nat
      m)))))))%nat.
  - apply fatal_.
  - replace (S (S (S (S (Z.to_nat m))))) with (Z.to_nat (m+4)) by lia. rewrite vV. lia.
Qed.
End Reader.

(** ** Sets of states *)
Section Win.
Variables (C : Con) (e : Z).
(* the block at level l with parity p: halt, or level and parity after it *)
Fixpoint wz n l p q (i:Z*Z) : option (option (Z*bool)) := match n with O => None | S n =>
  if eqb p (pvZ l) then Some (Some (l+1, negb q))
  else if fine C e l i then wz n (l+1) true (negb q) i
  else if cD C * (l+3) + t2 C + e <=? fst i then Some None else None end.
Definition wadd (s:Z*bool) (Y:list (Z*bool)) := if existsb (fun t => (fst t =? fst s) && eqb (snd t) (snd s)) Y then Y
    else s :: Y.
(* a block, and up to the level that fits, for all states *)
Fixpoint wstep q i (Y:list (Z*bool)) := match Y with [] => Some [] | s::Y => match wstep q i Y with None => None |
    Some T =>
  match wz 3 (fst s) (snd s) q i with None => None | Some None => Some T | Some (Some (m,p)) =>
    match ups C e m p i with None => None | Some t => Some (wadd t T) end end end end.
Fixpoint wclm (I:fac -> Z -> Z*Z) q r k Y := match k with O => Some Y | Datatypes.S k => match wstep q (I F3 r) Y with
    None => None
  | Some Y => match wstep q (I F1 (r+2)) Y with None => None | Some Y => wclm I q (r+3) k Y end end end.
Fixpoint wrun (I:fac -> Z -> Z*Z) u (g:list seg) Y := match g with [] => Some Y
  | One f i q :: g => if u <=? i then match wstep q (I f (i-u)) Y with None => None | Some Y => wrun I u g Y end else
      None
  | Clm i k q :: g => if u <=? i then match wclm I q (i-u) (Z.to_nat k) Y with None => None | Some Y => wrun I u g Y end
    else None end.
(* the check at the end: every state of the right parity halts at the block of size i *)
Definition wend κ (i:Z*Z) Y := forallb (fun s:Z*bool => negb (eqb (xorb (xorb (Z.odd (fst s)) (snd s)) (pvZ (fst s +
    1))) κ) ||
  match wz 1 (fst s) (snd s) false i with Some None => true | _ => false end) Y.
Fixpoint wstart a n := match n with O => [] | S n => (a,true) :: (a,false) :: wstart (a+1) n end.

Context {Rr : Reader} {Ff : Fatals Rr}.
Variable (E : Z).
Hypothesis (HE : 0 <= E <= cP C) (He : e = 2^(cP C - E)) (HD : cD C = 2^cP C) (T1 : 0 <= t1 C) (T2 : 0 <= t2 C)
  (L1 : Lw (cP C) #2 (t1 C)) (L2 : Uw (cP C) #2 (t2 C)) (U1 : up = true).
Notation Sz := (Sz C).
Let HU : cu C = true -> up = true := fun _ => U1.
(* from every counter that fits the state, z levels higher *)
Variable z : Z.
Definition Rdz (L:list Z) (s:Z*bool) := 2*E + 40 <= fst s + 3*z -> forall x, 1 <= x <= V (fst s + 3*z) + 1 ->
  Z.odd x = snd s -> RD (fst s + 3*z) x L.
Lemma fits_climb m x l : 2 <= m -> pz l -> 1 <= x <= V m + 1 ->
  RD m (if eqb (Z.odd x) (pvZ m) then V m else V m + 1) l -> RD m x l.
Proof.
  intros H Hl Hx G. destruct (Z.eq_dec x (V m + 1)) as [->|N]; [|apply (r_climb' C E HE); try assumption; lia].
  rewrite <-(pv_V C E HE) in G by lia. rewrite Z.odd_add in G. now destruct (Z.odd (V m)).
Qed.
Lemma wz_ok i b (Ib : Sz (sh C z i) b) n : forall l p q x c r, 2*E + 40 <= l + 3*z -> 1 <= x <= V (l+3*z) + 1 -> Z.odd
    x = p ->
  Z.odd (b+c) = q -> 0 <= c -> c + Z.of_nat n <= 6 -> wz n l p q i = Some r -> match r with
  | None => forall L, pz L -> RD (l+3*z) x (b+c::L)
  | Some (m',p') => exists c', c' = c + (m' - l) /\ 1 <= c' <= c + Z.of_nat n /\ Z.odd (b+c') = p' /\ l < m' /\
    forall L, pz L -> RD (m'+3*z) (b+c') L -> RD (l+3*z) x (b+c::L) end.
Proof.
  pose proof (proj1 Ib) as B. induction n as [|n IH]; intros l p q x c r Hl Hx Hp Hq Hc Hn H; [discriminate|]. cbn
      [wz] in H.
  set (l0 := l + 3*z) in *. assert (Q0 : pvZ l = pvZ l0) by (unfold l0; now rewrite pv_shift).
  assert (Q1 : Z.odd (b + (c+1)) = negb q) by (rewrite Z.add_assoc, Z.odd_add, Hq; apply xorb_true_r).
  destruct (eqb p (pvZ l)) eqn:Q; rewrite Q0 in Q.
  - apply some_inj in H. subst r. exists (c+1). repeat split; try lia; [exact Q1|]. intros L HL G.
    replace (l+1+3*z) with (l0+1) in G by (unfold l0; ring).
    assert (pz (b+c::L)) by (constructor; [lia|exact HL]). apply fits_climb; try assumption; try lia.
    rewrite Hp, Q. apply (r_eats' C E); try assumption; try lia. now replace (b+c+1) with (b+(c+1)) by lia.
  - assert (Cl : forall L, pz L -> RD l0 (V l0 + 1) (b+c::L) -> RD l0 x (b+c::L)).
    { intros L HL G. apply fits_climb; try assumption; [lia|constructor; [lia|exact HL]|]. now rewrite Hp, Q. }
    destruct (fine C e l i) eqn:F.
    + rewrite <-(fine_shift C E e HE z) in F. fold l0 in F.
      pose proof (V_ge (l0+1)). assert (V3 : 3 <= V (l0+1)).
      { pose proof (V_rec1 (l0-2) ltac:(lia)) as R1. replace (l0-2+3) with (l0+1) in R1 by ring.
        pose proof (V_pos (l0-2) ltac:(lia)). pose proof (V_ge (l0-2+2)). lia. }
      assert (EQ : l+1+3*z = l0+1) by (unfold l0; ring).
      pose proof (fun x (X : 1 <= x <= 3) O => IH (l+1) true (negb q) x (c+1) r ltac:(rewrite EQ; lia) ltac:(rewrite
          EQ; lia)
        O Q1 ltac:(lia) ltac:(lia) H) as K. rewrite EQ in K. clear IH.
      assert (Z0 : forall L, pz L -> (forall x', x' = 1 \/ x' = 3 -> RD (l0+1) x' (b+(c+1)::L)) -> RD l0 x (b+c::L)).
      { intros L HL G. apply Cl; [exact HL|]. apply (r_zero' C E); try assumption; try lia.
        - apply (fine_sound C e E HE He HD T1 L1 HU l0 _ b c Ib); try assumption; lia.
        - now replace (b+c+1) with (b+(c+1)) by lia. }
      destruct r as [ [m' p']|].
      * destruct (K 1 ltac:(lia) eq_refl) as (c' & E' & H1 & H2 & H3 & H4).
        destruct (K 3 ltac:(lia) eq_refl) as (c1 & E1 & _ & _ & _ & H5). rewrite E1, <-E' in H5.
        exists c'. repeat split; try lia; [exact H2|]. intros L HL G. apply Z0; [exact HL|]. intros x' [->| ->]; auto.
      * intros L HL. apply Z0; [exact HL|]. intros x' [->| ->]; [apply (K 1)|apply (K 3)]; try lia; auto.
    + destruct (_ <=? _) eqn:F' in H; [|discriminate]. apply some_inj in H. subst r. apply Z.leb_le in F'.
      intros L HL. apply Cl; [exact HL|].
      pose proof (c_gt2 C e E HE He HD T2 L2 _ _ (l0+3) Ib ltac:(lia) ltac:(unfold sh, l0; cbn [fst]; lia)).
      replace l0 with (l0-1+1) by lia. apply (r_fatal (l0-1)); try assumption; try lia.
      replace (l0-1+4) with (l0+3) by lia. lia.
Qed.
Lemma wadd_in s Y t : t = s \/ In t Y -> In t (wadd s Y).
Proof.
  unfold wadd. destruct (existsb _ Y) eqn:K; [|intros [->|H]; [now left|now right] ]. intros [->|H]; [|exact H].
  apply existsb_exists in K as ([a p] & H & K). apply andb_true_iff in K as [K1 K2]. apply Z.eqb_eq in K1.
  apply eqb_prop in K2. destruct s as [a' p']. cbn [fst snd] in *. now subst.
Qed.
Lemma wstep_ok i b q c L (Ib : Sz (sh C z i) b) : pz L -> 0 <= c <= 3 -> Z.odd (b+c) = q -> forall Y T, wstep q i Y =
    Some T ->
  (forall t, In t T -> Rdz L t) -> forall s, In s Y -> Rdz (b+c::L) s.
Proof.
  intros HL Hc Hq. induction Y as [|s0 Y IH]; intros T K G s Hs; [destruct Hs|]. cbn [wstep] in K.
  destruct (wstep q i Y) as [T'|]; [|discriminate].
  destruct (wz 3 (fst s0) (snd s0) q i) as [r|] eqn:W; [|discriminate].
  assert (Gs : (forall t, In t T' -> Rdz L t) /\ (s = s0 -> Rdz (b+c::L) s)).
  { destruct r as [ [m p]|].
    - destruct (ups C e m p i) as [ [l p1]|] eqn:U; [|discriminate]. apply some_inj in K. subst T.
      split; [intros t Ht; apply G, wadd_in; now right|]. intros -> Hl x Hx Hp.
      destruct (wz_ok i b Ib 3 _ _ _ x c _ Hl Hx Hp Hq ltac:(lia) ltac:(lia) W) as (c' & _ & C1 & C2 & C3 & C4).
      apply C4; [exact HL|]. pose proof (ups_shift C E e HE z m p i) as U'. rewrite U in U'. cbn [shr] in U'.
      destruct (ups_sound C e E HE He HD T1 T2 L1 L2 (m+3*z) _ _ b c' _ _ Ib ltac:(lia) ltac:(lia) C2 U') as (x' & X1
          & X2 & X3 & X4).
      apply X4; [exact HL|]. apply (G (l,p1)); [apply wadd_in; now left| |cbn [fst]; lia|exact X2]. cbn [fst]. lia.
    - apply some_inj in K. subst T. split; [exact G|]. intros -> Hl x Hx Hp.
      exact (wz_ok i b Ib 3 _ _ _ x c _ Hl Hx Hp Hq ltac:(lia) ltac:(lia) W L HL). }
  destruct Gs as [G1 G2]. destruct Hs as [<-|Hs]; [now apply G2|exact (IH T' eq_refl G1 s Hs)].
Qed.
Lemma wstep1 i b q L (Ib : Sz (sh C z i) b) : pz L -> Z.odd b = q -> forall Y T, wstep q i Y = Some T ->
  (forall t, In t T -> Rdz L t) -> forall s, In s Y -> Rdz (b::L) s.
Proof. intros HL Hq Y T K G s Hs. rewrite <-(Z.add_0_r b). apply (wstep_ok i b q 0 L Ib HL) with (Y:=Y) (T:=T); try
    assumption;
  [lia|now rewrite Z.add_0_r]. Qed.
(* through segments of known sizes *)
Variables (lo hi u : Z) (I : fac -> Z -> Z*Z).
Hypothesis HI : forall f r a, 0 <= r -> Bl lo hi f (u+r) a -> Sz (sh C z (I f r)) a.
Lemma wclm_ok L q : pz L -> forall k r l Y T, 0 <= r -> Cl lo hi q (u+r) k l -> wclm I q r k Y = Some T ->
  (forall t, In t T -> Rdz L t) -> pz l /\ forall s, In s Y -> Rdz (l++L) s.
Proof.
  intros HL. induction k as [|k IH]; intros r l Y T Hr B K G; cbn [wclm Cl] in *.
  { subst l. apply some_inj in K. subst T. split; [constructor|exact G]. }
  destruct B as (a & b & l' & -> & B1 & B2 & B3 & B4 & B5).
  destruct (wstep q (I F3 r) Y) as [S1|] eqn:K1; [|discriminate].
  destruct (wstep q (I F1 (r+2)) S1) as [S2|] eqn:K2; [|discriminate].
  destruct (IH (r+3) l' S2 T ltac:(lia) ltac:(now replace (u+(r+3)) with (u+r+3) by ring) K G) as [P G2].
  pose proof (HI F3 r a Hr B1) as I1. pose proof (HI F1 (r+2) b ltac:(lia) ltac:(now replace (u+(r+2)) with (u+r+2) by
      ring)) as I2.
  assert (P' : pz (l'++L)) by (apply Forall_app; now split). pose proof (proj1 I1). pose proof (proj1 I2).
  split; [repeat (constructor; [lia|]); exact P|]. cbn [List.app].
  apply (wstep1 _ a q (b::l'++L) I1 ltac:(constructor; [lia|exact P']) B3 Y S1 K1).
  exact (wstep1 _ b q _ I2 P' B4 S1 S2 K2 G2).
Qed.
Lemma wrun_ok L : pz L -> forall g l Y T, Bs lo hi g l -> wrun I u g Y = Some T -> (forall t, In t T -> Rdz L t) ->
  pz l /\ forall s, In s Y -> Rdz (l++L) s.
Proof.
  intros HL. induction g as [|[f i q|i k q] g IH]; intros l Y T B K G; cbn [wrun Bs] in *.
  - subst l. apply some_inj in K. subst T. split; [constructor|exact G].
  - destruct B as (b & l' & -> & B1 & B2 & B3). destruct (Z.leb_spec u i) as [Hu|]; [|discriminate].
    destruct (wstep _ _ Y) as [S1|] eqn:K1; [|discriminate]. destruct (IH l' S1 T B3 K G) as [P G2].
    pose proof (HI f (i-u) b ltac:(lia) ltac:(now replace (u+(i-u)) with i by ring)) as I1. pose proof (proj1 I1).
    split; [constructor; [lia|exact P]|]. cbn [List.app].
    apply (wstep1 _ b q _ I1) with (Y:=Y) (T:=S1); try assumption. apply Forall_app; now split.
  - destruct B as (l1 & l2 & -> & B1 & B3). destruct (Z.leb_spec u i) as [Hu|]; [|discriminate].
    destruct (wclm _ _ _ _ Y) as [S1|] eqn:K1; [|discriminate]. destruct (IH l2 S1 T B3 K G) as [P G2].
    destruct (wclm_ok (l2++L) q ltac:(apply Forall_app; now split) (Z.to_nat k) (i-u) l1 Y S1 ltac:(lia)
      ltac:(now replace (u+(i-u)) with i by ring) K1 G2) as [P1 G1].
    split; [apply Forall_app; now split|]. now rewrite <-app_assoc.
Qed.
End Win.
Lemma wstart_in l p n : forall a, a <= l < a + Z.of_nat n -> In (l,p) (wstart a n).
Proof.
  induction n as [|n IH]; intros a H; [lia|]. cbn [wstart]. destruct (Z.eq_dec l a) as [->|N].
  - destruct p; [now left|right; now left].
  - right. right. apply IH. lia.
Qed.
