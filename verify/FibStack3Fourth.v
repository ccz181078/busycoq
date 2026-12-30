(** * The segments behind the known blocks: which kind follows which, the bound for the level, and the end *)
From BusyCoq Require Import FibBig FibStack3 FibStack3Hard FibStack3Laws GoldenLog FibStack3Read FibStack3Log
  FibStack3Run FibStack3Exact FibStack3Events FibStack3Bound FibStack3Window FibStack3End.
From Coq Require Import ZArith Lia List Bool.
Import ListNotations.
Ltac Zify.zify_post_hook ::= idtac.
Open Scope Z_scope.
Open Scope list_scope.

(** ** Neighbours *)
(* the ratios p/q with the kind of block before and behind *)
Definition tgs : list (Z*Z*nat*nat) := [(2,1,0%nat,0%nat); (6,1,0%nat,1%nat); (4,3,1%nat,0%nat); (8,7,2%nat,0%nat);
    (4,1,1%nat,1%nat)].
(* the kind of the next size, which is right behind f 2^e *)
Definition nxt t f e f' e' : option nat := if (e' <=? e+10) && (e <=? e'+10) then
  match find (fun r:Z*Z*nat*nat => let '(p,q,t0,_) := r in (t0 =? t)%nat && (p * fz f * 2^(Z.max 0 (e-e')) =?
    q * fz f' * 2^(Z.max 0 (e'-e)))) tgs with Some r => Some (snd r) | None => None end else None.
Fixpoint chk t f e (g:list seg) := match g with [] => true
  | One f' e' _ :: g => match nxt t f e f' e' with Some t' => chk t' f' e' g | None => false end
  | Clm e' k _ :: g => if k <=? 0 then chk t f e g else
    match nxt t f e F3 e' with Some 1%nat => chk 0%nat F1 (e'+3*k-1) g | _ => false end end.
Section Chain.
Variables lo hi : Z.
Hypothesis (Hlo : 0 < lo) (Hr : 100 * hi <= 101 * lo).
Lemma nxt_ok t f e f' e' t' a b : 0 <= e -> 0 <= e' -> Bl lo hi f e a -> Bl lo hi f' e' b -> nxt t f e f' e' = Some t'
    ->
  Tg t (Z.to_nat a) (Z.to_nat b) t' /\ t' <> 2%nat.
Proof.
  intros He He' [A1 A2] [B1 B2] K. unfold nxt in K. destruct (_ && _); [|discriminate].
  destruct (find _ tgs) as [ [ [ [p q] t0] t1]|] eqn:F; [|discriminate]. apply find_some in F as [F1 F2].
  apply some_inj in K. cbn [snd] in K. subst t1. apply andb_true_iff in F2 as [F2 F3]. apply Nat.eqb_eq in F2. subst t0.
  apply Z.eqb_eq in F3. set (c := 2^(Z.min e e')).
  assert (E1 : 2^e = 2^(Z.max 0 (e-e')) * c) by (unfold c; rewrite <-Z.pow_add_r by lia; f_equal; lia).
  assert (E2 : 2^e' = 2^(Z.max 0 (e'-e)) * c) by (unfold c; rewrite <-Z.pow_add_r by lia; f_equal; lia).
  assert (Hc : 0 < c) by (apply Z.pow_pos_nonneg; lia).
  pose proof (Z.pow_pos_nonneg 2 (Z.max 0 (e-e')) ltac:(lia) ltac:(lia)) as P1.
  assert (f0 : 0 < fz f) by (destruct f; cbn; lia).
  assert (pq : 0 < p /\ 0 < q) by (cbn [tgs In] in F1; destruct F1 as [F1|[F1|[F1|[F1|[F1|[] ] ] ] ] ]; injection F1;
      lia).
  set (X := p * (fz f * 2^e)). assert (EX : X = q * (fz f' * 2^e')) by (unfold X; rewrite E1, E2;
    transitivity (p * fz f * 2^(Z.max 0 (e-e')) * c); [ring|rewrite F3; ring]).
  assert (X0 : 0 < X) by (unfold X; rewrite E1; repeat apply Z.mul_pos_pos; lia).
  assert (A3 : X * lo <= p * a) by (unfold X; rewrite <-Z.mul_assoc; apply Z.mul_le_mono_nonneg_l; lia).
  assert (A4 : p * a <= X * hi) by (unfold X; rewrite <-Z.mul_assoc; apply Z.mul_le_mono_nonneg_l; lia).
  assert (B3 : X * lo <= q * b) by (rewrite EX, <-Z.mul_assoc; apply Z.mul_le_mono_nonneg_l; lia).
  assert (B4 : q * b <= X * hi) by (rewrite EX, <-Z.mul_assoc; apply Z.mul_le_mono_nonneg_l; lia).
  pose proof (Z.mul_le_mono_nonneg_l _ _ X ltac:(lia) Hr) as H1. pose proof (Z.mul_pos_pos _ _ X0 Hlo).
  assert (H2 : 99 * (p * a) <= 100 * (q * b)) by lia. assert (H3 : 100 * (q * b) <= 101 * (p * a)) by lia.
  assert (a0 : 0 < a) by (apply Z.mul_pos_cancel_l with p; lia). assert (b0 : 0 < b) by (apply Z.mul_pos_cancel_l with
      q; lia).
  clear - F1 H2 H3 a0 b0. unfold Tg, Near.
  cbn [tgs In] in F1; destruct F1 as [F1|[F1|[F1|[F1|[F1|[] ] ] ] ] ]; injection F1 as <- <- <- <-; lia.
Qed.
Lemma nxt43 e : nxt 1 F3 e F1 (e+2) = Some 0%nat.
Proof. unfold nxt. rewrite (proj2 (Z.leb_le (e+2) (e+10))), (proj2 (Z.leb_le e (e+2+10))) by lia. cbn [andb].
  replace (e-(e+2)) with (-2) by ring. replace (e+2-e) with 2 by ring. reflexivity. Qed.
Lemma nxt6 e : nxt 0 F1 (e+2) F3 (e+3) = Some 1%nat.
Proof. unfold nxt. rewrite (proj2 (Z.leb_le (e+3) (e+2+10))), (proj2 (Z.leb_le (e+2) (e+3+10))) by lia. cbn [andb].
  replace (e+2-(e+3)) with (-1) by ring. replace (e+3-(e+2)) with 1 by ring. reflexivity. Qed.
Lemma chain_cl q l2 k : forall e t f0 e0 a l, 0 <= e0 -> 0 <= e -> Bl lo hi f0 e0 a -> nxt t f0 e0 F3 e = Some 1%nat ->
  Cl lo hi q e (S k) l -> (forall b, Bl lo hi F1 (e + 3 * Z.of_nat k + 2) b -> Tn 0 (Z.to_nat b) l2) ->
  Tn t (Z.to_nat a) (NL l ++ l2).
Proof.
  induction k as [|k IH]; intros e t f0 e0 a l H0 He Ha K (c & d & l' & -> & B1 & B2 & _ & _ & B5) H2;
    pose proof (nxt_ok _ _ _ _ _ _ _ _ H0 He Ha B1 K) as [n1 m1];
    pose proof (nxt_ok _ _ _ _ (e+2) _ _ _ He ltac:(lia) B1 B2 (nxt43 e)) as [n2 m2]; cbn [map List.app Tn];
    (exists 1%nat; split; [exact n1|split; [now intro|] ]; exists 0%nat; split; [exact n2|split; [now intro|] ]).
  - cbn [Cl] in B5. subst l'. apply H2. now replace (e + 3 * Z.of_nat 0 + 2) with (e+2) by lia.
  - apply (IH (e+3) 0%nat F1 (e+2) d l'); try assumption; try lia; [exact (nxt6 e)|]. intros b Hb. apply H2.
    now replace (e + 3 * Z.of_nat (S k) + 2) with (e + 3 + 3 * Z.of_nat k + 2) by lia.
Qed.
Lemma chain_bs : forall g t f e a l, 0 <= e -> segs_ok g = true -> Bl lo hi f e a -> chk t f e g = true -> Bs lo hi g
    l ->
  Tn t (Z.to_nat a) (NL l).
Proof.
  induction g as [|[f' e' q|e' k q] g IH]; intros t f e a l He S Ha K B; cbn [chk Bs segs_ok] in *.
  - subst l. exact Logic.I.
  - destruct B as (b & l' & -> & B1 & _ & B3). apply andb_true_iff in S as [S0 S]. apply Z.leb_le in S0.
    destruct (nxt t f e f' e') as [t'|] eqn:N; [|discriminate]. pose proof (nxt_ok _ _ _ _ _ _ _ _ He S0 Ha B1 N) as
        [n1 m1].
    exists t'. split; [exact n1|]. split; [intro; contradiction|]. exact (IH _ _ _ _ _ S0 S B1 K B3).
  - destruct B as (l1 & l2 & -> & B1 & B3). apply andb_true_iff in S as [S0 S]. apply Z.leb_le in S0.
    destruct (Z.leb_spec k 0) as [k0|k0].
    + replace (Z.to_nat k) with O in B1 by lia. cbn [Cl] in B1. subst l1. exact (IH _ _ _ _ _ He S Ha K B3).
    + destruct (nxt t f e F3 e') as [ [|[|] ]|] eqn:N; try discriminate. rewrite map_app.
      apply (chain_cl q (NL l2) (Z.to_nat (k-1)) e' t f e a l1); try assumption.
      { now replace (Datatypes.S (Z.to_nat (k-1))) with (Z.to_nat k) by lia. }
      intros b Hb. apply (IH 0%nat F1 (e'+3*k-1) b l2); try assumption; [lia|].
      now replace (e'+3*k-1) with (e' + 3 * Z.of_nat (Z.to_nat (k-1)) + 2) by lia.
Qed.
End Chain.

(** ** The bound for the level along the segments *)
Lemma grow X h : (75 <= X -> 4 * (8 * X) + 20 <= v h -> 4 * X + 20 <= v (h-4) /\ 4 * (3 * X) + 20 <= v (h-2) /\ 7 <=
    h)%nat.
Proof.
  intros HX H. destruct (Nat.le_gt_cases h 7) as [c|c].
  { pose proof (v_mono h 7 c) as K. change (v 7) with 53%nat in K. lia. }
  replace h with (S (S (S (S (S (S (S (h-7)))))))) in * by lia. set (n := (h-7)%nat) in *. clearbody n. clear c.
  replace (S (S (S (S (S (S (S n)))))) - 4)%nat with (S (S (S n))) by lia.
  replace (S (S (S (S (S (S (S n)))))) - 2)%nat with (S (S (S (S (S n))))) by lia.
  pose proof (v_SS n). pose proof (v_SS (S n)). pose proof (v_SS (S (S n))). pose proof (v_SS (S (S (S n)))).
  pose proof (v_SS (S (S (S (S n))))). pose proof (v_SS (S (S (S (S (S n)))))). pose proof (v_mono n (S n)
      ltac:(lia)). lia.
Qed.
Section Bound.
Variables lo hi : Z.
Hypothesis (Hlo : 0 < lo) (Hhi : 100 <= hi) (Hle : lo <= hi).
Definition HB e g := Hb (Z.to_nat (2^e * hi)) g.
Lemma pow_hi e : 0 <= e -> 100 <= 2^e * hi.
Proof. intro H. pose proof (Z.pow_pos_nonneg 2 e ltac:(lia) H). nia. Qed.
Lemma HB_down e g : 0 <= e -> HB (e+3) g -> HB e (g-4) /\ Hb (Z.to_nat (3 * 2^e * hi)) (g-2) /\ (7 <= g)%nat.
Proof.
  unfold HB, Hb. intros He H. pose proof (pow_hi e He) as P. rewrite Z.pow_add_r in H by lia. change (2^3) with 8 in H.
  destruct (grow (Z.to_nat (2^e*hi)) (g-5) ltac:(lia)) as (H1 & H2 & H3).
  { replace (8 * Z.to_nat (2^e*hi))%nat with (Z.to_nat (2^e*8*hi)) by lia. exact H. }
  replace (g-4-5)%nat with (g-5-4)%nat by lia. replace (g-2-5)%nat with (g-5-2)%nat by lia. split; [exact H1|].
  split; [|lia]. replace (Z.to_nat (3*2^e*hi)) with (3 * Z.to_nat (2^e*hi))%nat by lia. exact H2.
Qed.
Lemma HB_downs k : forall e g, 0 <= e -> HB (e + 3 * Z.of_nat k) g -> HB e (g - 4*k).
Proof.
  induction k as [|k IH]; intros e g He H.
  - replace (e + 3 * Z.of_nat 0) with e in H by lia. now replace (g - 4*0)%nat with g by lia.
  - replace (e + 3 * Z.of_nat (S k)) with (e + 3 * Z.of_nat k + 3) in H by lia. apply HB_down in H as [H _]; [|lia].
    replace (g - 4 * S k)%nat with (g - 4 - 4*k)%nat by lia. now apply IH.
Qed.
Lemma Bl_hi f i a c : 0 <= i -> fz f <= c -> Bl lo hi f i a -> 0 < a /\ a <= c * 2^i * hi.
Proof.
  intros Hi Hc [B1 B2]. pose proof (Z.pow_pos_nonneg 2 i ltac:(lia) Hi). assert (0 < fz f) by (destruct f; cbn; lia).
  split; [nia|]. eapply Z.le_trans; [exact B2|]. apply Z.mul_le_mono_nonneg_r; [lia|]. apply Z.mul_le_mono_nonneg_r;
      lia.
Qed.
Lemma even_nat a : 0 <= a -> Z.odd a = false -> (Z.to_nat a mod 2 = 0)%nat.
Proof. intros H O. apply Nat2Z.inj. rewrite Nat2Z.inj_mod, Z2Nat.id by exact H. change (Z.of_nat 2) with 2.
  now rewrite Zmod_odd, O. Qed.
(* an even climb *)
Lemma cl_grs k : forall i l g g', 0 <= i -> Cl lo hi false i k l -> HB (i + 3 * Z.of_nat k) g' -> (g + 4*k <= g')%nat ->
  Grs g (NL l) g'.
Proof.
  induction k as [|k IH]; intros i l g g' Hi B H Hg; cbn [Cl] in B.
  { subst l. cbn [map Grs]. lia. }
  destruct B as (a & b & l' & -> & B1 & B2 & B3 & B4 & B5).
  replace (i + 3 * Z.of_nat (S k)) with (i + 3 + 3 * Z.of_nat k) in H by lia. pose proof (HB_downs k (i+3) g'
      ltac:(lia) H) as H2.
  destruct (HB_down _ _ Hi H2) as (H3 & H4 & H5). set (g2 := (g' - 4*k)%nat) in *.
  destruct (Bl_hi F3 i a 3 Hi ltac:(cbn; lia) B1) as [a0 a1]. destruct (Bl_hi F1 (i+2) b 1 ltac:(lia) ltac:(cbn; lia)
      B2) as [b0 b1].
  cbn [map Grs]. exists (g2-2)%nat. split; [split; [left; split; [apply even_nat; [lia|exact B3]|lia]|] |].
  - refine (Hb_mono _ _ _ _ _ (le_n _) H4). lia.
  - exists g2. split; [split; [left; split; [apply even_nat; [lia|exact B4]|lia]|] |].
    + refine (Hb_mono _ _ _ _ _ (le_n _) H2). pose proof (pow_hi i Hi). rewrite Z.pow_add_r in * by lia. change (2^2)
        with 4 in *. change (2^3) with 8. lia.
    + apply (IH (i+3)); try assumption; lia.
Qed.
(* the bound after segments; h e bounds 2^e hi *)
Variable h : Z -> option Z.
Hypothesis Hh : forall e y, 0 <= e -> h e = Some y -> HB e (Z.to_nat y).
Fixpoint gsegs g (s:list seg) : option Z := match s with [] => Some g
  | One f e _ :: s => match h (e+3) with Some y => gsegs (Z.max (g+3) y) s | None => None end
  | Clm e k q :: s => if negb q && (0 <=? k) then match h (e+3*k) with Some y => gsegs (Z.max (g+4*k) y) s | None =>
      None end
    else None end.
Lemma gsegs_ok : forall s g g' l, 0 <= g -> segs_ok s = true -> gsegs g s = Some g' -> Bs lo hi s l ->
  0 <= g' /\ Grs (Z.to_nat g) (NL l) (Z.to_nat g').
Proof.
  induction s as [|[f e q|e k q] s IH]; intros g g' l Hg S K B; cbn [gsegs Bs segs_ok] in *.
  - apply some_inj in K. subst g' l. split; [exact Hg|]. cbn [map Grs]. lia.
  - destruct B as (b & l' & -> & B1 & _ & B3). apply andb_true_iff in S as [S0 S]. apply Z.leb_le in S0.
    destruct (h (e+3)) as [y|] eqn:Y; [|discriminate]. apply Hh in Y; [|lia].
    destruct (IH (Z.max (g+3) y) _ _ ltac:(lia) S K B3) as [G1 G2]. split; [exact G1|]. cbn [map Grs].
    exists (Z.to_nat (Z.max (g+3) y)). split; [split; [right; lia|]|exact G2].
    refine (Hb_mono _ _ _ _ _ _ Y); [|lia]. destruct (Bl_hi f e b 7 S0 ltac:(destruct f; cbn; lia) B1) as [b0 b1].
    pose proof (pow_hi e S0). rewrite Z.pow_add_r by lia. change (2^3) with 8. lia.
  - destruct B as (l1 & l2 & -> & B1 & B3). apply andb_true_iff in S as [S0 S]. apply Z.leb_le in S0.
    destruct (negb q && _) eqn:Q; [|discriminate]. apply andb_true_iff in Q as [Q k0]. apply negb_true_iff in Q. subst
        q.
    apply Z.leb_le in k0. destruct (h (e+3*k)) as [y|] eqn:Y; [|discriminate]. apply Hh in Y; [|lia].
    destruct (IH (Z.max (g+4*k) y) _ _ ltac:(lia) S K B3) as [G1 G2]. split; [exact G1|]. rewrite map_app.
    refine (Grs_trans _ _ _ _ _ _ G2). apply (cl_grs (Z.to_nat k) e); try assumption; [|lia].
    replace (e + 3 * Z.of_nat (Z.to_nat k)) with (e + 3*k) by lia. refine (Hb_mono _ _ _ _ (le_n _) _ Y). lia.
Qed.
End Bound.

Section Hbound.
Context {Rr : Reader}.
Variables (C : Con) (lo hi E : Z).
Hypothesis (OK : Ok C lo hi) (HE : 0 <= E <= cP C) (Hhi : 100 <= hi).
Notation ee := (2^(cP C - E)).
(* the first level above f 2^(u+r) hi, counted from 3z *)
Definition top d f r := (snd (sint C d f r) + 2^(cP C - E)) / cD C + 1.
Lemma top_ok u z d f r a : 0 <= u -> 0 <= r -> Shift C u z d -> Bl lo hi f (u+r) a -> 2*E + 40 <= top d f r + 3*z ->
  a + 10 <= V (top d f r + 3*z).
Proof.
  intros Hu Hr Sh B Hl. pose proof (sint_Sz C lo hi u z d f r a OK Hu Hr Sh B) as S.
  apply (c_lt C ee E HE eq_refl (oD _ _ _ OK) _ _ _ S Hl). unfold sh, top. cbn [snd].
  assert (D0 : 0 < cD C) by (rewrite (oD _ _ _ OK); apply Z.pow_pos_nonneg; [lia|apply (oP _ _ _ OK)]).
  pose proof (Z.mul_div_le (snd (sint C d f r) + ee) (cD C) D0). pose proof (Z.mod_pos_bound (snd (sint C d f r) + ee)
      (cD C) D0).
  pose proof (Z.div_mod (snd (sint C d f r) + ee) (cD C) ltac:(lia)). lia.
Qed.
Lemma top_Hb u z d r a l : 0 <= u -> 0 <= r -> Shift C u z d -> l = top d F1 r + 3*z -> 2*E + 40 <= l -> 0 <= a ->
  4 * a + 10 <= 2^(u+r) * hi -> Hb (Z.to_nat a) (Z.to_nat (l + 5)).
Proof.
  intros Hu Hr Sh -> Hl Ha H. pose proof (Z.pow_pos_nonneg 2 (u+r) ltac:(lia) ltac:(lia)).
  pose proof (olh _ _ _ OK). pose proof (olo _ _ _ OK).
  pose proof (top_ok u z d F1 r (2^(u+r)*hi) Hu Hr Sh ltac:(unfold Bl; cbn [fz]; nia) Hl) as K. unfold Hb, V in *.
  replace (Z.to_nat (top d F1 r + 3*z + 5) - 5)%nat with (Z.to_nat (top d F1 r + 3*z)) by lia. lia.
Qed.
End Hbound.
