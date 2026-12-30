(** * A bound for the level while blocks are read that are known only up to one percent *)
From BusyCoq Require Import FibStack3 FibStack3Hard FibStack3Laws.
Require Import Lia Arith ZArith ZifyNat List Bool.
Import ListNotations.
Ltac Zify.zify_post_hook ::= Z.to_euclidean_division_equations.
Local Open Scope nat_scope.

(** ** One block, whatever its size *)
Section Far.
Variable Dead : nat*nat*list nat*nat -> Prop.
Hypothesis H : Rules Dead.

(* a block far below the level *)
Lemma far_read M a x y : 1 <= x -> x <= v (S (S M)) + 1 -> a + 10 <= v (S (S M)) -> let z := zc (S (S M)) (x mod 2) in
  Mid (S (S M)) x (a :: y) (S (S M) + 1 + z) (a+1+z) y.
Proof.
  intros hx hx' ha z. subst z. assert (hv : forall M, 3 <= v (S (S M))) by (intro; apply (v_mono 2); lia).
  assert (hb : forall k i, S M <= k -> i <= 3 -> ~ Bad (S k) (a+i)).
  { intros k i hk hi. pose proof (v_mono (S (S M)) (S k) ltac:(lia)). pose proof (v_SS k). pose proof (v_SS (S k)).
    pose proof (v_SS (S (S k))). unfold Bad. lia. }
  destruct (Mid_climb M x a y hx hx') as [ [p g]|[p g] ].
  { rewrite zc_eq by exact p. eapply Mid_lvl; [|eapply Mid_ctr; [|exact g] ]; lia. }
  rewrite (zc_succ _ _ p). pose proof (pv_next (S (S M))) as pn. pose proof (pv_cases (S (S M))) as pc.
  pose proof (Mid_trans _ _ _ _ _ _ _ _ _ g (Go_mid true _ _ _ _ _ _ (Go_zero true (S M) a y
    ltac:(specialize (hb (S M) 0); rewrite Nat.add_0_r in hb; apply hb; lia) ltac:(discriminate)))) as g2.
  set (x1 := if v (S (S (S M))) <? a then 3 else 1) in g2.
  assert (h1 : x1 = 1 \/ x1 = 3) by (unfold x1; destruct (_ <? _); auto). clearbody x1.
  destruct (Mid_climb (S M) x1 (a+1) y ltac:(lia) ltac:(specialize (hv (S M)); lia)) as [ [q k]|[q k] ].
  { rewrite zc_eq by lia. eapply Mid_lvl; [|eapply Mid_ctr; [|exact (Mid_trans _ _ _ _ _ _ _ _ _ g2 k)] ]; lia. }
  replace (x1 mod 2) with 1 in q by lia. rewrite (zc_succ _ _ q).
  pose proof (Mid_trans _ _ _ _ _ _ _ _ _ (Mid_trans _ _ _ _ _ _ _ _ _ g2 k) (Go_mid true _ _ _ _ _ _
    (Go_zero true (S (S M)) (a+1) y ltac:(apply hb; lia) ltac:(discriminate)))) as g3.
  set (x2 := if v (S (S (S (S M)))) <? a+1 then 3 else 1) in g3.
  assert (h2 : x2 = 1 \/ x2 = 3) by (unfold x2; destruct (_ <? _); auto). clearbody x2.
  destruct (Mid_climb (S (S M)) x2 (a+1+1) y ltac:(lia) ltac:(specialize (hv (S (S M))); lia)) as [ [r k2]|[r k2] ].
  - rewrite zc_eq by lia. eapply Mid_lvl; [|eapply Mid_ctr; [|exact (Mid_trans _ _ _ _ _ _ _ _ _ g3 k2)] ]; lia.
  - exfalso. pose proof (pv_next _ q). lia.
Qed.

(* the counter goes up until it fits *)
Lemma ups_all y : forall x l, 1 <= x -> exists l' x', Mid l x y l' x' y /\ l <= l' /\ 1 <= x' /\ x' <= v l' + 1 /\
  (l' = l /\ x' = x \/ v (l'-1) + 2 <= x) /\ x + v (S l) <= x' + v (S l').
Proof.
  induction x as [x IH] using (well_founded_induction Wf_nat.lt_wf). intros l hx.
  destruct (Nat.le_gt_cases (v l + 2) x) as [h|h].
  - destruct (IH (x - v l - 1) ltac:(lia) (S l) ltac:(lia)) as (l' & x' & g & h1 & h2 & h3 & h4 & h5).
    exists l', x'. split; [exact (Mid_trans _ _ _ _ _ _ _ _ _ (Go_mid true _ _ _ _ _ _ (Go_up true l x y h)) g)|].
    split; [lia|]. split; [lia|]. split; [lia|]. pose proof (v_SS l). split; [|lia]. right.
    destruct h4 as [ [-> _]|h4]; [cbn [Nat.sub]; rewrite Nat.sub_0_r; exact h|lia].
  - exists l, x. split; [apply (Go_mid true), Go_refl|]. repeat split; lia.
Qed.
End Far.

(** ** Sizes and levels *)
(* 4 a fits five levels below g *)
Definition Hb a g := 4 * a + 20 <= v (g - 5).
Lemma not_far a l g : Hb a g -> v l < 4 * a + 20 -> l + 6 <= g.
Proof.
  unfold Hb. intros h h1. destruct (Nat.le_gt_cases (l+6) g) as [|c]; [assumption|].
  pose proof (v_mono (g-5) l ltac:(lia)). lia.
Qed.
Lemma Hb_mono a b g g' : a <= b -> g <= g' -> Hb b g -> Hb a g'.
Proof. unfold Hb. intros h h1 h2. pose proof (v_mono (g-5) (g'-5) ltac:(lia)). lia. Qed.

(* what the parity does to the growth of the level *)
Definition ps l x := if (l mod 3 =? 0) && (x mod 2 =? 1) || (l mod 3 =? 2) && (x mod 2 =? 0) then 1 else 0.
Lemma ps_le l x : ps l x <= 1. Proof. unfold ps. destruct (_ || _); lia. Qed.
Lemma ps_cases l x : ps l x = 1 /\ (l mod 3 = 0 /\ x mod 2 = 1 \/ l mod 3 = 2 /\ x mod 2 = 0) \/
  ps l x = 0 /\ ~ (l mod 3 = 0 /\ x mod 2 = 1 \/ l mod 3 = 2 /\ x mod 2 = 0).
Proof.
  unfold ps. destruct (Nat.eqb_spec (l mod 3) 0), (Nat.eqb_spec (x mod 2) 1), (Nat.eqb_spec (l mod 3) 2),
    (Nat.eqb_spec (x mod 2) 0); cbn [andb orb]; tauto || lia.
Qed.
Lemma zc_cases l p : p <= 1 -> zc l p = 0 /\ (l mod 3 = 0 <-> p = 0) \/
  zc l p = 1 /\ ~ (l mod 3 = 0 <-> p = 0) /\ l mod 3 <> 2 \/ zc l p = 2 /\ l mod 3 = 2 /\ p = 0.
Proof.
  intro hp. unfold zc. pose proof (pv_cases l) as [h1 [_ h2] ]. pose proof (pv_cases (S l)) as [h3 [_ h4] ].
  destruct (Nat.eqb_spec p (pv l)), (Nat.eqb_spec (pv (S l)) 1); lia.
Qed.
Lemma ps_step l x a : let z := zc l (x mod 2) in l+1+z + ps (l+1+z) (a+1+z) <= l + ps l x + 3 /\
  (a mod 2 = 0 -> l+1+z + ps (l+1+z) (a+1+z) <= l + ps l x + 2).
Proof.
  cbv zeta. pose proof (zc_cases l (x mod 2) ltac:(lia)) as hz. set (z := zc _ _) in *. clearbody z.
  pose proof (ps_cases l x) as h1. pose proof (ps_cases (l+1+z) (a+1+z)) as h2.
  set (p := ps l x) in *. set (q := ps (l+1+z) (a+1+z)) in *. clearbody p q.
  destruct hz as [ [-> _]|[ (-> & n & n2)|(-> & n & n2)] ].
  - clear - h1 h2. assert (q <= 1) by (destruct h2 as [ [-> _]|[-> _] ]; lia). lia.
  - split; [clear - h2; destruct h2 as [ [-> _]|[-> _] ]; lia|]. intro ha.
    destruct h1 as [ [-> _]|[-> h1] ]; [clear - h2; destruct h2 as [ [-> _]|[-> _] ]; lia|].
    destruct h2 as [ [-> h2]|[-> _] ]; [exfalso|lia]. assert (hl : l mod 3 = 1).
    { clear - h1 n n2. pose proof (Nat.mod_upper_bound l 3 ltac:(lia)). pose proof (Nat.mod_upper_bound x 2 ltac:(lia)).
      destruct (l mod 3) as [|[|[|r] ] ], (x mod 2) as [|[|q] ]; lia. }
    clear - h2 hl ha. lia.
  - destruct h1 as [ [-> _]|[-> h1] ]; [|exfalso; apply h1; right; split; assumption].
    split; [clear - h2; destruct h2 as [ [-> _]|[-> _] ]; lia|]. intro ha.
    destruct h2 as [ [-> h2]|[-> _] ]; [exfalso|lia]. clear - h2 ha n. lia.
Qed.

(* the level l, with x that fits it, is bounded by g; j was added to the next block *)
Record J g l x j : Prop := { j_low : 46 <= l; j_x1 : 1 <= x; j_x2 : x <= v l + 1; j_3 : j <= 3;
  j_le : l + ps l x + (if j =? 0 then 0 else 2) <= g }.
Lemma J_mono g g' l x j : J g l x j -> g <= g' -> J g' l x j.
Proof. intros [h1 h2 h3 h4 h5] k. constructor; lia. Qed.
(* the bound after a block a, from the bound before it: 2 more for an even block, 3 more for an odd one *)
Definition Gr g g' a := (a mod 2 = 0 /\ g + 2 <= g' \/ g + 3 <= g') /\ Hb a g'.

(* After a block of kind t is used up it is at most cb t / 100 times v of the new level, so that the next block is at
  most cn t' / 100 times v.  Hence only a block of 7 times the total (kind 2) can be as large as 2 v (l+3) - 1. *)
Definition cb t := match t with 0 => 130 | 1 => 193 | _ => 226 end.
Definition cn t := match t with 0 => 263 | 1 => 797 | _ => 1871 end.
(* a is none of the sizes 2 v k - 1, also after small additions *)
Definition Far a := forall k i, i <= 8 -> a + i + 1 <> 2 * v k.
Lemma Tg_next t a b t' V : Tg t a b t' -> 100 * a <= cb t * V -> 100 * b <= cn t' * V.
Proof. unfold Tg, Near. intros [h|[h|[h|[h|[h|h] ] ] ] ]; destruct h as (-> & h & ->); cbn [cb cn]; lia. Qed.
Lemma Tg_t t a b t' : Tg t a b t' -> t <= 2 /\ t' <= 2. Proof. unfold Tg. lia. Qed.
Lemma Rat_pos a b : Rat a b -> 1 <= a -> 1 <= b /\ a <= 2 * b. Proof. unfold Rat, Near. lia. Qed.

(* how far the counter goes up from T, and what remains of it *)
Lemma ups_case T m l x : 40 <= m -> m <= l -> x <= v l + 1 -> T + v (S m) <= x + v (S l) ->
  T <= v l + 1 \/ (1000*100 * T <= (1618*100+11) * v l /\ (1618*100+3) * v m <= 1000*100 * v l) \/
  (1000*100 * T <= (2000*100+20) * v l /\ (2618*100+2) * v m <= 1000*100 * v l) \/
  (1000*100 * T <= (2236*100+20) * v l /\ (4236*100) * v m <= 1000*100 * v l) \/
  (1000*100 * T <= (2382*100+10) * v l /\ (685*1000+400) * v m <= 1000*100 * v l) \/ (1108*1000+900) * v m <= 1000*100
      * v l.
Proof.
  intros hm hl hx h. destruct (levels m hm) as (l1 & l2 & l3). pose proof (v_SS m) as e1.
  pose proof (v_SS (S m)) as e2. pose proof (v_SS (S (S m))) as e3. pose proof (v_SS (S (S (S m)))) as e4.
  assert (c : l = m \/ l = S m \/ l = S (S m) \/ l = S (S (S m)) \/ l = S (S (S (S m))) \/ S (S (S (S (S m)))) <= l)
      by lia.
  destruct c as [->|[->|[->|[->|[->|c] ] ] ] ].
  - left. lia.
  - right; left. lia.
  - right; right; left. lia.
  - right; right; right; left. lia.
  - right; right; right; right; left. lia.
  - right; right; right; right; right. pose proof (v_mono _ _ c). lia.
Qed.
Lemma after1 t l m l' x a T : t <= 2 -> 40 <= l -> S l <= m -> 100 * a <= cn t * v l -> a <= T -> m <= l' ->
  x <= v l' + 1 -> T + v (S m) <= x + v (S l') -> 100 * a <= cb t * v l'.
Proof.
  intros ht hl hm h hT hl' hx hu. destruct (levels l hl) as (b & l2 & _). pose proof (v_mono _ _ hm).
  pose proof (v_mono _ _ hl'). pose proof (ups_case T m l' x ltac:(lia) hl' hx hu) as u. clear hu.
  assert (c : t = 0 \/ t = 1 \/ t = 2) by lia. destruct c as [->|[->| ->] ]; cbn [cb cn] in *; lia.
Qed.
Lemma after2 t t' l m l' x a b T : Tg t a b t' -> 40 <= l -> S l <= m -> 100 * a <= cn t * v l -> a + b <= T ->
  m <= l' -> x <= v l' + 1 -> T + v (S m) <= x + v (S l') -> 100 * b <= cb t' * v l'.
Proof.
  intros r hl hm h hT hl' hx hu. destruct (levels l hl) as (b0 & l2 & _). pose proof (v_mono _ _ hm).
  pose proof (v_mono _ _ hl'). pose proof (ups_case T m l' x ltac:(lia) hl' hx hu) as u. clear hu.
  unfold Tg, Near in r. destruct r as [r|[r|[r|[r|[r|r] ] ] ] ]; destruct r as (-> & r & ->); cbn [cb cn] in *; lia.
Qed.

(** ** One step and all steps *)
(* the bound along a list of blocks *)
Fixpoint Grs g l g' := match l with [] => g <= g' | a :: l => exists g1, Gr g g1 a /\ Grs g1 l g' end.
(* the blocks w behind a, which is of kind t *)
Fixpoint Tn t a w := match w with [] => True | c :: w => exists t', Tg t a c t' /\ (t' = 2 -> Far c) /\ Tn t' c w end.
Section Steps.
Variable Dead : nat*nat*list nat*nat -> Prop.
Hypothesis H : Rules Dead.
Notation DeadAt := (DeadAt Dead).

Lemma stepJ g g' l x j a b t t' : J g l x j -> Gr g g' a -> Tg t a b t' -> 100 * a <= cn t * v l -> (t = 2 -> Far a) ->
  1 <= a -> DeadAt l x [a+j; b] \/
  (exists l' x' j', Mid l x [a+j; b] l' x' [b+j'] /\ J g' l' x' j' /\ a <= v (S (S l')) /\ 100 * a <= cb t * v l') \/
  exists l' x', Mid l x [a+j; b] l' x' [] /\ (forall g2, Hb b g2 -> J g2 l' x' 0) /\ a + b <= v (S (S l')) /\
    100 * b <= cb t' * v l'.
Proof.
  intros [h1 h2 h3 h4 h5] [g1 g2] r hn hf ha. destruct (Rat_pos _ _ (Tg_rat _ _ _ _ r) ha) as [hb hab].
  destruct (Tg_t _ _ _ _ r) as [ht _]. assert (cb1 : 100 <= cb t) by (destruct t as [|[|t] ]; cbn [cb]; lia).
  destruct l as [|[|M] ]; [lia..|]. pose proof (zc_le (S (S M)) (x mod 2)) as z2.
  pose proof (ps_le (S (S M)) x) as p0.
  destruct (Nat.le_gt_cases (a + j + 10) (v (S (S M)))) as [far|far].
  - pose proof (far_read M (a+j) x [b] h2 h3 far) as k. pose proof (ps_step (S (S M)) x (a+j)) as st. cbv zeta in *.
    set (z := zc _ _) in *. clearbody z. pose proof (v_mono (S (S M)) (S (S M) + 1 + z) ltac:(lia)) as v1.
    pose proof (v_mono (S (S M) + 1 + z) (S (S (S (S M) + 1 + z))) ltac:(lia)).
    right; left. exists (S (S M) + 1 + z), (a+j+1+z), 0. rewrite Nat.add_0_r. split; [exact k|].
    split; [|split; [lia|] ].
    + pose proof (ps_le (S (S M) + 1 + z) (a+j+1+z)). constructor; try lia. cbn [Nat.eqb].
      destruct (Nat.eqb_spec j 0) as [->|]; [rewrite !Nat.add_0_r in *|]; lia.
    + pose proof (Nat.mul_le_mono_r _ _ (v (S (S M) + 1 + z)) cb1). lia.
  - pose proof (v_big (S (S M)) ltac:(lia)) as big. pose proof (not_far a (S (S M)) g' g2 ltac:(lia)) as n1.
    assert (hne : forall k i, 5 + M <= k -> i <= 3 -> a + j + i + 1 <> 2 * v k).
    { intros k i hk hi e. assert (c : t = 2 \/ t <= 1) by lia. destruct c as [c|c].
      - apply (hf c k (j+i)); lia.
      - destruct (levels (S (S M)) ltac:(lia)) as (_ & l2 & _). pose proof (v_SS (S (S M))). pose proof (v_SS (S (S (S
          M)))).
        pose proof (v_mono _ _ hk) as m1. change (5+M) with (S (S (S (S (S M))))) in m1.
        assert (cn t <= 797) by (destruct t as [|[|t] ]; cbn [cn]; lia).
        pose proof (Nat.mul_le_mono_r _ _ (v (S (S M))) H2). lia. }
    destruct (read1 Dead H M (a+j) b x ltac:(lia) h2 h3 ltac:(exists a, b, j, 0; repeat split; try lia; exact (Tg_rat
        _ _ _ _ r))
      hb hne) as [d|[(c & j' & c1 & c3 & hj' & k)|(c & c1 & c3 & k)] ]; [left; exact d|right; left|right; right];
      set (z := zc _ _) in *; clearbody z.
    + destruct (ups_all [b+j'] (a+j+c) (S (S M) + 1 + z) ltac:(lia)) as (l' & x' & k' & q1 & q2 & q3 & q4 & q5).
      pose proof (v_SS l'). exists l', x', j'. split; [exact (Mid_trans _ _ _ _ _ _ _ _ _ k k')|].
      split; [|split; [lia|exact (after1 t (S (S M)) (S (S M) + 1 + z) l' x' a (a+j+c) ht ltac:(lia) ltac:(lia) hn
          ltac:(lia) q1 q3 q5)] ].
      pose proof (ps_le l' x'). constructor; try lia. assert (l' + 3 <= g'); [|destruct (j' =? 0); lia].
      destruct q4 as [ [-> _]|q4]; [lia|]. pose proof (not_far a (l'-1) g' g2 ltac:(lia)). lia.
    + destruct (ups_all [] (a+j+b+c) (S (S M) + 1 + z) ltac:(lia)) as (l' & x' & k' & q1 & q2 & q3 & q4 & q5).
      pose proof (v_SS l'). exists l', x'. split; [exact (Mid_trans _ _ _ _ _ _ _ _ _ k k')|].
      split; [|split; [lia|exact (after2 t t' (S (S M)) (S (S M) + 1 + z) l' x' a b (a+j+b+c) r ltac:(lia) ltac:(lia)
          hn ltac:(lia) q1 q3 q5)] ].
      intros g3 hg3. pose proof (ps_le l' x'). constructor; try lia. cbn [Nat.eqb].
      pose proof (not_far b (S (S M)) g3 hg3 ltac:(lia)).
      destruct q4 as [ [-> _]|q4]; [lia|]. pose proof (not_far b (l'-1) g3 hg3 ltac:(lia)). lia.
Qed.

Lemma DeadAt_app m x l : DeadAt m x l -> forall y, DeadAt m x (l ++ y).
Proof. intros h y z N. rewrite <-app_assoc. apply h. Qed.
Lemma last_d (q:list nat) b f : last (b :: q) f = last q b.
Proof. revert b f. induction q as [|c q IH]; intros b f; [reflexivity|]. change (last (b::c::q) f) with (last (c::q)
    f). now rewrite !IH. Qed.

(* Reading any number of blocks: the machine halts, or comes to the last block y, or uses it up too *)
Lemma traverse y n : forall q, length q <= n -> forall f t g g' l x j, J g l x j -> Grs g (f :: q) g' -> 1 <= f ->
  100 * f <= cn t * v l -> (t = 2 -> Far f) -> Tn t f (q ++ [y]) -> DeadAt l x ((f+j) :: q ++ [y]) \/
  (exists l' x' j', Mid l x ((f+j) :: q ++ [y]) l' x' [y+j'] /\ J g' l' x' j' /\ last q f <= v (S (S l'))) \/
  exists l' x', Mid l x ((f+j) :: q ++ [y]) l' x' [] /\ (forall g2, Hb y g2 -> J g2 l' x' 0) /\ last q f + y <= v (S
      (S l')).
Proof.
  induction n as [|n IH]; intros q hq f t g g' l x j h (g1 & hg & hg1) h1 hn hf hc;
    (destruct q as [|b q]; [destruct hc as (t' & r & _ & _); cbn [app last];
      destruct (stepJ g g1 l x j f y t t' h hg r hn hf h1) as [d|[(l' & x' & j' & k & h' & e & _)|(l' & x' & k & h' &
          e & _)] ];
      [left; exact d|right; left; exists l', x', j'; split; [exact k|split; [exact (J_mono _ _ _ _ _ h' hg1)|exact e] ]|
       right; right; exists l', x'; auto]|]); [cbn [length] in hq; lia|].
  destruct hg1 as (g2 & hg2 & hg3), hc as (t' & r & hf' & hc). cbn [app]. rewrite last_d. cbn [length] in hq.
  destruct (Rat_pos _ _ (Tg_rat _ _ _ _ r) h1) as [b1 ab].
  destruct (stepJ g g1 l x j f b t t' h hg r hn hf h1) as [d|[(l' & x' & j' & k & h' & e & s)|(l' & x' & k & h' & e &
      s)] ].
  - left. exact (DeadAt_app _ _ _ d (q ++ [y])).
  - pose proof (Mid_app _ _ _ _ _ _ k (q ++ [y])) as k'. cbn [app] in k'.
    destruct (IH q ltac:(lia) b t' g1 g' l' x' j' h' ltac:(exists g2; auto) b1 (Tg_next _ _ _ _ _ r s) hf' hc)
      as [d|[(l2 & x2 & j2 & k2 & h2 & e2)|(l2 & x2 & k2 & h2 & e2)] ].
    + left. exact (Mid_dead _ H _ _ _ _ _ _ k' d).
    + right; left. exists l2, x2, j2. split; [exact (Mid_trans _ _ _ _ _ _ _ _ _ k' k2)|auto].
    + right; right. exists l2, x2. split; [exact (Mid_trans _ _ _ _ _ _ _ _ _ k' k2)|auto].
  - pose proof (Mid_app _ _ _ _ _ _ k (q ++ [y])) as k'. cbn [app] in k'. specialize (h' g2 (proj2 hg2)).
    destruct q as [|c q].
    + right; left. exists l', x', 0. rewrite Nat.add_0_r. split; [exact k'|]. split; [exact (J_mono _ _ _ _ _ h'
        hg3)|cbn [last]; lia].
    + destruct hc as (t2 & r2 & hf2 & hc'). cbn [length app] in *. rewrite last_d.
      destruct (Rat_pos _ _ (Tg_rat _ _ _ _ r2) b1) as [c1 _].
      destruct (IH q ltac:(lia) c t2 g2 g' l' x' 0 h' hg3 c1 (Tg_next _ _ _ _ _ r2 s) hf2 hc')
        as [d|[(l2 & x2 & j2 & k2 & h2 & e2)|(l2 & x2 & k2 & h2 & e2)] ]; rewrite Nat.add_0_r in *.
      * left. exact (Mid_dead _ H _ _ _ _ _ _ k' d).
      * right; left. exists l2, x2, j2. split; [exact (Mid_trans _ _ _ _ _ _ _ _ _ k' k2)|auto].
      * right; right. exists l2, x2. split; [exact (Mid_trans _ _ _ _ _ _ _ _ _ k' k2)|auto].
Qed.
End Steps.

(** ** Neighbours and the bound along the queue *)
Lemma Tn_app y : forall w t a, Tn t a (w ++ y) -> Tn t a w.
Proof. induction w as [|c w IH]; intros t a h; [exact I|]. destruct h as (t' & h1 & h2 & h3). exists t'. auto. Qed.
Lemma Tn_pos w : forall t a, Tn t a w -> 1 <= a -> forall c, In c w -> 1 <= c.
Proof.
  induction w as [|d w IH]; intros t a h ha c hc; [destruct hc|]. destruct h as (t' & h1 & _ & h3).
  destruct (Rat_pos _ _ (Tg_rat _ _ _ _ h1) ha) as [hd _]. destruct hc as [->|hc]; [exact hd|exact (IH _ _ h3 hd c hc)].
Qed.
(* the last block of a chain is half of the total, so that more blocks can follow *)
Lemma Ch_tn (Pr : nat -> Prop) St w' : (forall c, Pr c -> Far c) -> (forall d, Half d St -> Tn 0 d w') ->
  forall w t b, Ch Pr t b w St -> Tn t b (w ++ w').
Proof.
  intros hP k. induction w as [|c w IH]; intros t b h; cbn [app].
  - destruct h as [-> h]. exact (k b h).
  - destruct h as (t' & h1 & h2 & h3). exists t'. auto.
Qed.
Lemma Grs_left g0 g g' l : g0 <= g -> Grs g l g' -> Grs g0 l g'.
Proof. destruct l as [|a l]; cbn [Grs]; [lia|]. intros h (g1 & [k1 k2] & k3). exists g1. split; [split; [lia|exact
    k2]|exact k3]. Qed.
Lemma Grs_trans g1 g' l' : forall l g, Grs g l g1 -> Grs g1 l' g' -> Grs g (l ++ l') g'.
Proof.
  induction l as [|a l IH]; intros g h k; [exact (Grs_left _ _ _ _ h k)|]. destruct h as (g2 & h1 & h2). exists g2.
      auto.
Qed.
Lemma Grs_right g g' g2 l : Grs g l g' -> g' <= g2 -> Grs g l g2.
Proof. intros h k. rewrite <-(app_nil_r l). exact (Grs_trans g' g2 [] l g h k). Qed.
Lemma v_4 h a : 4 * a + 20 <= v h -> 4 * (4 * a) + 20 <= v (3 + h).
Proof.
  intro k. assert (6 <= h) by (destruct (Nat.le_gt_cases 6 h) as [|c]; [assumption|]; pose proof (v_mono h 5
      ltac:(lia)) as c';
    change (v 5) with 19 in c'; lia).
  replace h with (S (h-1)) in * by lia. pose proof (v_SS (h-1)) as e1. pose proof (v_SS (S (h-1))) as e2.
  pose proof (v_SS (S (S (h-1)))) as e3. pose proof (v_mono 5 (h-1) ltac:(lia)) as c'. change (v 5) with 19 in c'.
  replace (h-1) with (S (h-2)) in * by lia. pose proof (v_SS (h-2)) as e4.
  replace (h-2) with (S (h-3)) in * by lia. pose proof (v_SS (h-3)). pose proof (v_mono (h-3) (S (h-3)) ltac:(lia)).
  change (3 + S (S (S (h-3)))) with (S (S (S (S (S (S (h-3))))))) in *. lia.
Qed.
(* blocks that grow by a factor of at most 4 *)
Lemma Gw_grs w : forall A g, Gw A w -> Hb A (g+3) -> Grs g w (g + 3 * length w).
Proof.
  induction w as [|c w IH]; intros A g h hg; cbn [Grs length]; [lia|]. destruct h as [h1 h2]. exists (g+3).
  split; [split; [lia|exact (Hb_mono _ _ _ _ h1 (le_n _) hg)]|].
  replace (g + 3 * S (length w)) with (g + 3 + 3 * length w) by lia. apply (IH (4*A)); [exact h2|].
  unfold Hb in *. assert (6 <= g + 3) by (destruct (Nat.le_gt_cases 6 (g+3)) as [|c0]; [assumption|]; replace (g+3-5)
      with 0 in hg by lia; change (v 0) with 0 in hg; lia).
  replace (g+3+3-5) with (3 + (g+3-5)) by lia. apply v_4, hg.
Qed.
