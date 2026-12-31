(** * The rounds of FibStack3.v on Z, and how they read blocks known only up to a factor *)
From BusyCoq Require Import FibStack3 GoldenLog.
From Coq Require Import ZArith Lia List Bool.
Import ListNotations.
Open Scope Z_scope.
Open Scope list_scope.

(** ** The rounds on integers *)
Export FibStackHalt.TM1.Rounds(V, V_rec, V_ge, sm_nat, sm_app, sm_pz, V_rec1, V_S).
Export FibStackHalt.TM1.Writer(pv, pv_V, fac(..), fz, Bl, Cl, seg(..), Bs, Bs_app, some_inj).
(* what is shown of a state: a property that goes back over a round, for some also true at the fatal states *)
Class Goal := { Shown : nat*nat*list nat*nat -> Prop; back : forall s t, Next s t -> Shown t -> Shown s }.
Class Fat (G:Goal) := fat : forall s, Fatal s -> Shown s.
Definition DM {G:Goal} m j r N := Shown (Z.to_nat m, Z.to_nat j, map Z.to_nat r, Z.to_nat N).
Notation sm := (fold_right Z.add 0).
Notation pz := (Forall (Z.le 0)).
Lemma z_eq a b c d a' b' c' d' : a = a' -> b = b' -> c = c' -> d = d' -> (a:nat,b:nat,c:list nat,d:nat) = (a',b',c',d').
Proof. congruence. Qed.
Lemma Next_eq s t s' t' : Next s t -> s' = s -> t' = t -> Next s' t'.
Proof. now intros H -> ->. Qed.
Section Rules.
Context {Gl : Goal}.
Variables (m j a N : Z) (r : list Z).
Hypothesis (Hm : 0 <= m) (Hj : 0 <= j) (Ha : 0 <= a) (HN : 0 <= N) (Hr : pz r).
Let E := proj1 (sm_nat r Hr). Let E0 := proj2 (sm_nat r Hr).
Let V0 := V_ge m. Let V1 := V_ge (m+1). Let R0 := V_rec m Hm. Let R1 := V_rec1 m Hm.
Let N0 : v (Z.to_nat m) = Z.to_nat (V m). Proof. unfold V. now rewrite Nat2Z.id. Qed.
Let N1 : v (S (Z.to_nat m)) = Z.to_nat (V (m+1)). Proof. unfold V. rewrite Nat2Z.id. f_equal. lia. Qed.
Let N2 : v (S (S (Z.to_nat m))) = Z.to_nat (V (m+2)). Proof. unfold V. rewrite Nat2Z.id. f_equal. lia. Qed.
Let N3' : v (S (S (S (Z.to_nat m)))) = Z.to_nat (V (m+3)). Proof. unfold V. rewrite Nat2Z.id. f_equal. lia. Qed.
Ltac go G rule := unfold DM in *; eapply back; [|exact G];
  eapply Next_eq; [apply rule|..];
  cbn [map]; rewrite ?map_app, ?sm_app in *; cbn [map fold_right] in *; try (apply z_eq);
  rewrite ?N0, ?N1, ?N2, ?N3', ?list_sum_app, ?E in *; unfold FibStackHalt.TM1.Tape.N3;
    rewrite ?N0, ?N1, ?N2, ?N3', ?list_sum_app, ?E in *; rewrite <-?app_assoc; cbn [List.app]; rewrite ?sum_cons;
    change (list_sum []) with 0%nat; try lia; try solve [repeat (f_equal; try lia)].
Lemma z_up : V m + 2 <= j -> DM (m+1) (j - V m - 1) (r++[N+1]) (N + j - V m - 1 + sm r) -> DM m j r N.
Proof.
  intros H G. go G (n_up (Z.to_nat m) (Z.to_nat (j - V m - 2)) (map Z.to_nat r) (Z.to_nat N)).
Qed.
(* from m+2 the level goes to m or m+1 *)
Lemma z_down : j + 2 <= V (m+2) -> DM m (V (m+2) + j + 2) r (2*N + sm r + V (m+2) - j - 1) -> DM (m+2) j r N.
Proof.
  intros H G. replace (Z.to_nat (m+2)) with (S (S (Z.to_nat m))) in * by lia.
  go G (n_down (Z.to_nat m) (Z.to_nat j) (Z.to_nat (V (m+2) - j - 2)) (map Z.to_nat r) (Z.to_nat N)).
Qed.
Lemma z_below : V (m+2) = j + 1 -> DM (m+1) (2 * V (m+2) - V m) (r++[2*N+1+sm r]) (2*N + 2 * sm r + 2 * V (m+2) - V m)
  -> DM (m+2) j r N.
Proof.
  intros H G. go G (n_below (Z.to_nat m) (Z.to_nat j) (Z.to_nat (2*V (m+2) - V m - 1)) (map Z.to_nat r) (Z.to_nat N)).
Qed.
Lemma z_eat : DM m (V (m+2) + 1 + a) r (N + V (m+2) + 2) -> DM (m+1) (V (m+1)) (a::r) N.
Proof. intro G. go G (n_eat (Z.to_nat m) (Z.to_nat a) (map Z.to_nat r) (Z.to_nat N)). Qed.
Lemma z_bump : a + 2 <= V (m+2) -> DM m (V (m+2) + 1) (a+1::r++[N+1]) (3*N + 3*sm r + a + V (m+2)) ->
  DM (m+1) (V (m+1) + 1) (a::r) N.
Proof. intros H G. go G (n_bump (Z.to_nat m) (Z.to_nat a) (Z.to_nat (V (m+2) - a - 2)) (map Z.to_nat r) (Z.to_nat N)).
  Qed.
Lemma z_mid : V (m+1) + 2 <= a -> a + 3 <= V (m+3) -> DM m (V m + 2) (a+1::r++[N+1;N+a+sm r+1]) (6*N + 6*sm r + 4*a +
  V m + 4) -> DM m (V m + 1) (a::r) N.
Proof. intros H H' G. go G (n_mid (Z.to_nat m) (Z.to_nat a) (map Z.to_nat r) (Z.to_nat N)). Qed.
Lemma z_upper : V (m+3) + 1 <= a -> a + 2 <= 2 * V (m+3) ->
  DM (m+1) 1 (a+1::r++[N+1; N+a+sm r+1; 2*N+2*sm r+2*a+1-V (m+1)])
    (2*(4*N + 4*sm r + 4*a + 2 - V (m+3) - V (m+1)) + 1 + (sm r + 4*N + 3*sm r + 3*a + 3 - V (m+1)) + 2 * V (m+3) - a
      - 2) -> DM m (V m + 1) (a::r) N.
Proof. intros H H' G. go G (n_upper (Z.to_nat m) (Z.to_nat (a - V (m+3) - 1)) (Z.to_nat a) (map Z.to_nat r) (Z.to_nat
  N)). Qed.
End Rules.

(** ** What the counter does with the blocks in front, whatever is behind them *)
Definition RG {G:Goal} m x l := forall z N, pz z -> 0 <= N -> DM m x (l++z) N.
Lemma V_pos m : 0 <= m -> 1 <= V (m+1).
Proof. intro H. unfold V. replace (Z.to_nat (m+1)) with (S (Z.to_nat m)) by lia. pose proof (v_pos (Z.to_nat m)). lia.
  Qed.
Ltac pzs := repeat first [assumption | apply Forall_nil | apply Forall_cons | apply Forall_app; split]; try lia.
Lemma RG_eq {G:Goal} m x l m' x' : m = m' -> x = x' -> RG m x l -> RG m' x' l. Proof. now intros -> ->. Qed.
Section One.
Context {Gl : Goal}.
Variables (m x a : Z) (l : list Z).
Hypothesis (Hm : 0 <= m) (Hx : 0 <= x) (Ha : 0 <= a) (Hl : pz l).
Let V0 := V_ge m. Let R0 := V_rec m Hm. Let R1 := V_rec1 m Hm. Let S0 := V_S m Hm. Let V1 := V_ge (m+1).
Ltac go rule := intros z N Hz HN; pose proof (proj2 (sm_nat (l++z) ltac:(pzs))); cbn [List.app]; apply rule; pzs;
  repeat (rewrite <-?app_assoc; cbn [List.app]);
  match goal with G : RG ?m ?x _ |- DM ?m ?x (?a::?l++?z++?w) ?N => apply (G (z++w) N) | G : RG ?m ?x _ |- DM ?m ?x
    (?l++?z++?w) ?N => apply (G (z++w) N)
   | G : RG ?m ?x _ |- DM ?m ?x (?l++?z) ?N => apply (G z N) end; pzs.
Lemma g_up : V m + 2 <= x -> RG (m+1) (x - V m - 1) l -> RG m x l.
Proof. intros H G. go z_up. Qed.
Lemma g_down : x + 2 <= V (m+2) -> RG m (V (m+2) + x + 2) l -> RG (m+2) x l.
Proof. intros H G. go z_down. Qed.
Lemma g_below : V (m+2) = x + 1 -> RG (m+1) (2 * V (m+2) - V m) l -> RG (m+2) x l.
Proof. intros H G. go z_below. Qed.
Lemma g_eat : RG m (V (m+2) + 1 + a) l -> RG (m+1) (V (m+1)) (a::l).
Proof. intros G. go z_eat. Qed.
Lemma g_bump : a + 2 <= V (m+2) -> RG m (V (m+2) + 1) (a+1::l) -> RG (m+1) (V (m+1) + 1) (a::l).
Proof. intros H G. go z_bump. Qed.
Lemma g_mid : V (m+1) + 2 <= a -> a + 3 <= V (m+3) -> RG m (V m + 2) (a+1::l) -> RG m (V m + 1) (a::l).
Proof. intros H H' G. go z_mid. Qed.
Lemma g_upper : V (m+3) + 1 <= a -> a + 2 <= 2 * V (m+3) -> RG (m+1) 1 (a+1::l) -> RG m (V m + 1) (a::l).
Proof. intros H H' G. go z_upper. Qed.
End One.
Ltac vs m Hm := pose proof (V_ge m); pose proof (V_rec m Hm); pose proof (V_rec1 m Hm); pose proof (V_S m Hm);
  replace (m+1+1) with (m+2) in * by lia; replace (m+1+2) with (m+3) in * by lia; replace (m+1+3) with (m+4) in
    * by lia.
(* the sizes at which a reset block is known to go on; u: also the large ones *)
Definition ok_size (u:bool) m a := a + 2 <= V (m+1) \/ (V (m+1) + 2 <= a /\ a + 3 <= V (m+3)) \/ (u = true /\
  V (m+3) + 1 <= a /\ a + 2 <= 2 * V (m+3)).
Section Many.
Context {Gl : Goal}.
Variables (m a : Z) (l : list Z).
Hypothesis (Hm : 0 <= m) (Ha : 0 <= a) (Hl : pz l).
Ltac ap r := apply r; try lia; try (pzs; fail).
Ltac up := ap g_up; try (vs m Hm; lia); try replace (m+1+1) with (m+2) by lia.
Ltac end_ G := eapply RG_eq; [| |exact G]; vs m Hm; lia.
Lemma g_turn x : 1 <= x -> x + 1 <= V (m+2) -> RG (m+2) (x+2) l -> RG (m+2) x l.
Proof.
  intros H H' G. vs m Hm. destruct (Z.eq_dec (x+1) (V (m+2))) as [E|E].
  - ap g_below. up. end_ G.
  - ap g_down. up. up. end_ G.
Qed.
Lemma g_eats : RG (m+2) (a+1) l -> RG (m+1) (V (m+1)) (a::l).
Proof. intro G. ap g_eat. pose proof (V_ge (m+2)). up. up. end_ G. Qed.
Lemma g_zero : ok_size true (m+1) a -> RG (m+2) 1 (a+1::l) -> RG (m+1) (V (m+1) + 1) (a::l).
Proof.
  intros O G. vs m Hm. unfold ok_size in O. replace (m+1+1) with (m+2) in O by lia.
  replace (m+1+3) with (m+4) in O by lia. destruct O as [O|O]; [|destruct O as [O|O] ].
  - ap g_bump. up. up. end_ G.
  - ap g_mid; try (vs m Hm; lia). up. end_ G.
  - ap g_upper; try (vs m Hm; lia). end_ G.
Qed.
End Many.

(* four moves are all that a reader needs; where the counter is 1 or 3 after a reset block depends on its size *)
Class Reader := { up : bool; RD : Z -> Z -> list Z -> Prop;
  r_up m x l : 0 <= m -> pz l -> V m + 2 <= x -> RD (m+1) (x - V m - 1) l -> RD m x l;
  r_turn m l x : 0 <= m -> pz l -> 1 <= x -> x + 1 <= V (m+2) -> RD (m+2) (x+2) l -> RD (m+2) x l;
  r_eats m a l : 0 <= m -> 0 <= a -> pz l -> RD (m+2) (a+1) l -> RD (m+1) (V (m+1)) (a::l);
  r_zero m a l : 0 <= m -> 0 <= a -> pz l -> ok_size up (m+1) a -> (forall x, x = 1 \/ x = 3 -> RD (m+2) x (a+1::l)) ->
    RD (m+1) (V (m+1) + 1) (a::l) }.
Class Fatals (R:Reader) := r_fatal : forall m a l, 0 <= m -> 0 <= a -> pz l -> 2 * V (m+4) <= a ->
  RD (m+1) (V (m+1) + 1) (a::l).
#[export] Instance goal_reader (G:Goal) : Reader := {| up := true; RD := RG; r_up := g_up;
  r_turn m l x Hm Hl := g_turn m l Hm Hl x;
  r_eats := g_eats; r_zero m a l Hm Ha Hl O K := g_zero m a l Hm Ha Hl O (K 1 (or_introl eq_refl)) |}.
Section Climb.
Context {Rr : Reader}.
Variables (m : Z) (l : list Z).
Hypothesis (Hm : 0 <= m) (Hl : pz l).
(* below its level the counter climbs to the level or one more *)
Lemma r_climb x : 1 <= x <= V (m+2) -> RD (m+2) (if eqb (Z.odd x) (Z.odd (V (m+2))) then V (m+2) else
  V (m+2) + 1) l -> RD (m+2) x l.
Proof.
  intros H G. remember (Z.to_nat (V (m+2) - x)) as k eqn:Ek. revert x H G Ek.
  induction k as [k IH] using (well_founded_induction Wf_nat.lt_wf). intros x H G ->.
  destruct (Z.eq_dec x (V (m+2))) as [E|E]; [rewrite E in *; now rewrite eqb_reflx in G|].
  assert (P : Z.odd (x+2) = Z.odd x) by (rewrite Z.odd_add; cbn; apply xorb_false_r).
  apply r_turn; [exact Hm|exact Hl|lia|lia|]. destruct (Z.eq_dec (x+1) (V (m+2))) as [E'|E'].
  - rewrite <-E', Z.odd_add in G. replace (eqb _ _) with false in G by (now destruct (Z.odd x)).
    replace (x+2) with (x+1+1) by lia. exact G.
  - apply (IH (Z.to_nat (V (m+2) - (x+2)))); [lia|lia| |reflexivity]. now rewrite P.
Qed.
End Climb.

(** ** Sizes *)
Open Scope O_scope. Open Scope Z_scope.
Lemma V_φ l : 0 <= l -> snd (pw φ (Z.to_nat (l+3))) = V l + 2.
Proof.
  intro H. unfold V. replace (Z.to_nat (l+3)) with (S (S (S (Z.to_nat l)))) by lia. generalize (Z.to_nat l) as n.
  clear. intro n.
  enough (G : snd (pw φ (S (S (S n)))) = Z.of_nat (v n) + 2 /\ snd (pw φ (S (S (S (S n))))) = Z.of_nat (v (S n)) + 2)
    by apply G.
  induction n as [|n [IH1 IH2] ]; [split; reflexivity|]. split; [exact IH2|]. rewrite v_SS.
  set (x := pw φ (S (S (S n)))) in *. change (pw φ (S (S (S (S (S n)))))) with (φ * (φ * x))%O.
  change (pw φ (S (S (S (S n))))) with (φ * x)%O in IH2. destruct x as [p q]. unfold omul in *. cbn [fst snd] in *. lia.
Qed.
Lemma two_φ k : (#(2 ^ Z.of_nat k) <= pw φ (2*k))%O.
Proof.
  rewrite pw_mul, <-pw_ofz. apply ole_pw; [nn|]. exists 1%nat. split; cbn; lia.
Qed.
Lemma nn_s5a z : 0 <= z -> nn (s5 * #z)%O.
Proof. intro H. apply nn_mul; [exists 3%nat; split; cbn; lia|apply nn_ofz, H]. Qed.
Section Size.
Variables (P E : Z).
Let D := 2^P. Let e := 2^(P-E). Let Dn := (2^Z.to_nat P)%nat.
Definition Lw A r := (pw φ (Z.to_nat r) <= pw A Dn)%O.
Definition Uw A r := (pw A Dn <= pw φ (Z.to_nat r))%O.
Hypothesis (HE : 0 <= E <= P).
Lemma lev_big c l : 1 <= c -> 2*E + 40 <= l -> (#(200 * Z.of_nat (2^Z.to_nat E)) <= #c * pw φ (Z.to_nat (l+3)))%O.
Proof.
  intros Hc H. apply (ole_trans _ (#1 * #(2 ^ Z.of_nat (Z.to_nat E + 8)))%O).
  - rewrite <-ofz_mul. apply ole_ofz. rewrite Nat2Z.inj_add, Z.pow_add_r, Nat2Z.inj_pow by lia.
    change (Z.of_nat 2) with 2. lia.
  - apply ole_mul; [nn|nn|now apply ole_ofz|]. eapply ole_trans; [apply two_φ|apply ole_φ; lia].
Qed.
Lemma Dn_eq : Dn = (2^Z.to_nat E * 2^Z.to_nat (P-E))%nat.
Proof. unfold Dn. rewrite <-Nat.pow_add_r. f_equal. lia. Qed.
Lemma toD : Z.to_nat D = Dn. Proof. unfold D, Dn. rewrite <-(Z2Nat.id P) at 1 by lia. rewrite <-(Nat2Z.id (2 ^ _)).
  f_equal. now rewrite Nat2Z.inj_pow. Qed.
Lemma toe : Z.to_nat e = (2^Z.to_nat (P-E))%nat. Proof. unfold e. rewrite <-(Z2Nat.id (P-E)) at 1 by lia.
  rewrite <-(Nat2Z.id (2 ^ _)). f_equal. now rewrite Nat2Z.inj_pow. Qed.
Variables (c T l a x : Z).
Hypothesis (Hc : c = 1 \/ c = 2) (HT : 0 <= T) (Hl : 2*E + 40 <= l) (Ha : 0 < a).
Lemma lvl_pw : pw (#c * pw φ (Z.to_nat (l+3))) Dn = (pw #c Dn * pw φ (Z.to_nat ((l+3)*D)))%O.
Proof. rewrite pw_dist, <-pw_mul, Z2Nat.inj_mul, toD; [reflexivity|lia|unfold D; lia]. Qed.
Let k := Z.to_nat (l+3).
Lemma D_e : 0 < e <= D. Proof. unfold D, e. split; [lia|]. apply Z.pow_le_mono_r; lia. Qed.
Let Vk : snd (pw φ k) = V l + 2. Proof. apply V_φ. lia. Qed.
Let nk : (2 <= k)%nat. Proof. unfold k. lia. Qed.
Let pow_pos n : (1 <= 2^n)%nat. Proof. apply Nat.neq_0_lt_0, Nat.pow_nonzero; lia. Qed.
Lemma lt_lev : Uw (s5 * #a) x -> x + e <= (l+3)*D + T -> Lw #c T -> a + 10 <= c * V l.
Proof.
  intros U H L. pose proof D_e. destruct (Z.le_gt_cases (a+10) (c * V l)) as [|G]; [assumption|exfalso].
  apply (below c k (2^Z.to_nat E) (2^Z.to_nat (P-E)) ltac:(lia) ltac:(apply pow_pos) (lev_big c l ltac:(lia) Hl)
    ltac:(apply pow_pos) (s5 * #a)%O); rewrite <-?Dn_eq.
  - unfold k. rewrite lvl_pw, <-toe. apply (ole_trans _ (pw φ (Z.to_nat x) * pw φ (Z.to_nat e))%O).
    + apply ole_mul; [apply nn_pw, nn_s5a; lia|nn|exact U|apply ole_refl].
    + rewrite <-pw_add. apply (ole_trans _ (pw φ (Z.to_nat T + Z.to_nat ((l+3)*D)))); [apply ole_φ; nia|].
      rewrite pw_add. apply ole_mul; [nn|nn|exact L|apply ole_refl].
  - destruct (near k nk) as [_ B]. rewrite Vk in B. unfold ole in *.
    replace (s5 * #a - (#c * pw φ k - #40))%O with (#c * (s5 * #(V l + 2) + #1 - pw φ k) + s5 * #(a - c*(V l + 2) +
      13) + (#(2-c) + (51,-26)))%O.
    + repeat apply nn_add; [apply nn_mul; [apply nn_ofz; lia|exact B]|apply nn_s5a; nia|apply nn_ofz;
      lia|exists 8%nat; split; cbn; lia].
    + replace (51,-26) with (#38 - s5 * #13)%O by reflexivity. repeat (rewrite ?ofz_add, ?ofz_sub, ?ofz_mul). ring.
Qed.
Lemma gt_lev : Lw (s5 * #a) x -> (l+3)*D + T + e <= x -> Uw #c T -> c * V l + 10 <= a.
Proof.
  intros U H L. pose proof D_e. destruct (Z.le_gt_cases (c * V l + 10) a) as [|G]; [assumption|exfalso].
  apply (above c k (2^Z.to_nat E) (2^Z.to_nat (P-E)) ltac:(lia) ltac:(apply pow_pos) (lev_big c l ltac:(lia) Hl)
    ltac:(apply pow_pos) (s5 * #a)%O); rewrite <-?Dn_eq.
  - apply nn_s5a. lia.
  - unfold k. rewrite lvl_pw, <-toe. apply (ole_trans _ (pw φ (Z.to_nat x))); [|exact U].
    apply (ole_trans _ (pw φ (Z.to_nat T + Z.to_nat ((l+3)*D) + Z.to_nat e))); [|apply ole_φ; nia].
    rewrite !pw_add. apply ole_mul; [nn|nn| |apply ole_refl]. apply ole_mul; [nn|nn|exact L|apply ole_refl].
  - destruct (near k nk) as [B _]. rewrite Vk in B. unfold ole in *.
    replace (#c * pw φ k + #40 - s5 * #a)%O with (#c * (pw φ k + #1 - s5 * #(V l + 2)) + s5 * #(c*(V l + 2) + 7 - a) +
      (#(2-c) + (45,-14)))%O.
    + repeat apply nn_add; [apply nn_mul; [apply nn_ofz; lia|exact B]|apply nn_s5a; nia|apply nn_ofz;
      lia|exists 8%nat; split; cbn; lia].
    + replace (45,-14) with (#38 - s5 * #7)%O by reflexivity. repeat (rewrite ?ofz_add, ?ofz_sub, ?ofz_mul). ring.
Qed.
End Size.

(** ** Reading one block, by intervals for its size *)
(* the precision 2^P, and bounds for the logarithms of 2, 3, 7 and of the common factor of the blocks *)
(* cu: large blocks may be reset *)
Record Con := { cu : bool; cP : Z; cD : Z; t1 : Z; t2 : Z; h1 : Z; h2 : Z; s1 : Z; s2 : Z; b1 : Z; b2 : Z }.
Ltac cases H := repeat match type of H with (if ?b then _ else _) = _ => let Q := fresh "Q" in destruct b eqn:Q;
  [|] end;
  rewrite ?andb_true_iff, ?orb_true_iff, ?Z.leb_le in *.
Section Read.
Context {Rr : Reader}.
Variable (C : Con) (e : Z).
(* the counter x = a + c goes up until it fits its level: new level and parity; i is an interval for the size of a *)
Definition ups m p (i:Z*Z) : option (Z*bool) :=
  let (i1,i2) := i in let M := cD C * m in let M2 := M + 2 * cD C in
  if i2 + e <=? M then Some (m, p)
  else if (M + e <=? i1) && (i2 + e <=? M2) then Some (m+1, negb (xorb p (pv m)))
  else if (M2 + e <=? i1) && (i2 + e <=? M2 + t1 C) then Some (m+2, xorb p (pv (m+2)))
  else if (M2 + t2 C + e <=? i1) && (i2 + e <=? M2 + 2 * cD C) then Some (m+3, negb p)
  else None.
(* the size is away from the exact ones and below the fatal ones *)
Definition fine l (i:Z*Z) :=
  let (i1,i2) := i in let M := cD C * (l+1) in let M2 := M + 2 * cD C in
  (i2 + e <=? M) || ((M + e <=? i1) && (i2 + e <=? M2)) || (cu C && (M2 + e <=? i1) && (i2 + e <=? M2 + t1 C)).
(* the block of parity q is met at level l by a counter of parity p: level and parity after it *)
Fixpoint zeros n l p q i :=
  match n with O => None | S n =>
    if eqb p (pv l) then Some (l+1, negb q)
    else if fine l i then zeros n (l+1) true (negb q) i else None end.
Definition rd m p i q k := match ups m p i with Some (l,p) => zeros 3 l p q k | None => None end.

Variable (E : Z).
Hypothesis (HE : 0 <= E <= cP C) (He : e = 2^(cP C - E)) (HD : cD C = 2^cP C) (T1 : 0 <= t1 C) (T2 : 0 <= t2 C)
  (L1 : Lw (cP C) #2 (t1 C)) (L2 : Uw (cP C) #2 (t2 C)) (HU : cu C = true -> up = true).
Definition Sz (i:Z*Z) a := 0 < a /\ Lw (cP C) (s5 * #a) (fst i + 3 * cD C) /\ Uw (cP C) (s5 * #a) (snd i + 3 * cD C).
Lemma L0 : Lw (cP C) #1 0 /\ Uw (cP C) #1 0.
Proof. unfold Lw, Uw. rewrite pw_1. split; apply ole_refl. Qed.
Section Cmp.
Variables (i : Z*Z) (a l : Z).
Hypothesis (Ia : Sz i a) (Hl : 2*E + 40 <= l).
Lemma c_lt : snd i + e <= cD C * l -> a + 10 <= V l.
Proof. intro H. pose proof (lt_lev (cP C) E HE 1 0 l a (snd i + 3 * cD C) ltac:(lia) ltac:(lia) Hl ltac:(apply Ia)
  ltac:(apply Ia)) as X. rewrite <-HD, <-He in X. specialize (X ltac:(lia) (proj1 L0)). lia. Qed.
Lemma c_gt : cD C * l + e <= fst i -> V l + 10 <= a.
Proof. intro H. pose proof (gt_lev (cP C) E HE 1 0 l a (fst i + 3 * cD C) ltac:(lia) ltac:(lia) Hl ltac:(apply Ia)
  ltac:(apply Ia)) as X. rewrite <-HD, <-He in X. specialize (X ltac:(lia) (proj2 L0)). lia. Qed.
Lemma c_lt2 : snd i + e <= cD C * l + t1 C -> a + 10 <= 2 * V l.
Proof. intro H. pose proof (lt_lev (cP C) E HE 2 (t1 C) l a (snd i + 3 * cD C) ltac:(lia) ltac:(lia) Hl ltac:(apply
  Ia) ltac:(apply Ia)) as X. rewrite <-HD, <-He in X. exact (X ltac:(lia) L1). Qed.
Lemma c_gt2 : cD C * l + t2 C + e <= fst i -> 2 * V l + 10 <= a.
Proof. intro H. pose proof (gt_lev (cP C) E HE 2 (t2 C) l a (fst i + 3 * cD C) ltac:(lia) ltac:(lia) Hl ltac:(apply
  Ia) ltac:(apply Ia)) as X. rewrite <-HD, <-He in X. exact (X ltac:(lia) L2). Qed.
End Cmp.
Lemma r_climb' m x l : 2 <= m -> pz l -> 1 <= x <= V m -> RD m (if eqb (Z.odd x) (pv m) then V m else V m + 1) l ->
  RD m x l.
Proof. intros H Hl Hx G. rewrite <-pv_V in G by lia. replace m with (m-2+2) in * by lia.
  apply r_climb; try assumption; lia. Qed.
Lemma r_eats' m a l : 1 <= m -> 0 <= a -> pz l -> RD (m+1) (a+1) l -> RD m (V m) (a::l).
Proof. intros H Ha Hl G. replace m with (m-1+1) at 1 2 by lia. apply r_eats; try assumption; try lia.
  now replace (m-1+2) with (m+1) by lia. Qed.
Lemma r_zero' m a l : 1 <= m -> 0 <= a -> pz l -> ok_size up m a ->
  (forall x, x = 1 \/ x = 3 -> RD (m+1) x (a+1::l)) -> RD m (V m + 1) (a::l).
Proof.
  intros H Ha Hl O G. pose proof (r_zero (m-1) a l) as R. replace (m-1+1) with m in R by lia.
  replace (m-1+2) with (m+1) in R by lia.
  apply R; try assumption; lia.
Qed.

Lemma ups_sound m p i a c l p' : Sz i a -> 2*E + 40 <= m -> 1 <= c <= 6 -> Z.odd (a+c) = p -> ups m p i = Some (l,p') ->
  exists x, 1 <= x <= V l /\ Z.odd x = p' /\ m <= l /\ forall L, pz L -> RD l x L -> RD m (a+c) L.
Proof.
  intros I Hm Hc Hp H. destruct i as [i1 i2]. unfold ups in H. pose proof (proj1 I) as A.
  pose proof (V_rec m ltac:(lia)) as R0. pose proof (V_rec1 m ltac:(lia)) as R1.
  pose proof (V_rec (m+2) ltac:(lia)) as R2.
  replace (m+2+1) with (m+3) in R2 by lia. replace (m+2+2) with (m+4) in R2 by lia. pose proof (V_ge m).
  pose proof (V_ge (m+1)).
  pose proof (pv_V m ltac:(lia)) as P0. pose proof (pv_V (m+2) ltac:(lia)) as P2.
  cases H; try discriminate; injection H as <- <-.
  - pose proof (c_lt _ _ _ I Hm Q). exists (a+c). repeat split; try lia; auto.
  - pose proof (c_gt _ _ _ I Hm (proj1 Q0)). pose proof (c_lt _ _ (m+2) I ltac:(lia) ltac:(cbn; lia)).
    exists (a + c - V m - 1). repeat split; try lia; [rewrite <-P0, <-Hp; clear; rewrite !Z.odd_sub;
      destruct (Z.odd (a+c)), (Z.odd (V m)); reflexivity|].
    intros L HL G. apply r_up; try assumption; try lia.
  - pose proof (c_gt _ _ (m+2) I ltac:(lia) ltac:(cbn; lia)). pose proof (c_lt2 _ _ (m+2) I ltac:(lia) ltac:(cbn; lia)).
    exists (a + c - V m - 1 - V (m+1) - 1). repeat split; try lia.
    + replace (a + c - V m - 1 - V (m+1) - 1) with (a + c - V (m+2)) by lia. rewrite <-P2, <-Hp, Z.odd_sub. reflexivity.
    + intros L HL G. apply r_up; try assumption; try lia. apply r_up; try assumption; try lia.
      now replace (m+1+1) with (m+2) by lia.
  - pose proof (c_gt2 _ _ (m+2) I ltac:(lia) ltac:(cbn; lia)). pose proof (c_lt _ _ (m+4) I ltac:(lia) ltac:(cbn; lia)).
    exists (a + c - V m - 1 - V (m+1) - 1 - V (m+2) - 1). repeat split; try lia.
    + replace (a + c - V m - 1 - V (m+1) - 1 - V (m+2) - 1) with (a + c - 2 * V (m+2) - 1) by lia.
      rewrite <-Hp, !Z.odd_sub, Z.odd_mul. destruct (Z.odd (a+c)); reflexivity.
    + intros L HL G. apply r_up; try assumption; try lia. apply r_up; try assumption; try lia.
      replace (m+1+1) with (m+2) by lia.
      apply r_up; try assumption; try lia. now replace (m+2+1) with (m+3) by lia.
Qed.
Lemma fine_sound l i a c : Sz i a -> 2*E + 40 <= l -> 0 <= c <= 6 -> fine l i = true -> ok_size up l (a+c).
Proof.
  intros I Hl Hc H. destruct i as [i1 i2]. unfold fine in H. unfold ok_size.
  rewrite !orb_true_iff, !andb_true_iff, !Z.leb_le in H.
    destruct H as [H|H]; [destruct H as [H|H]|destruct H as [ [U H'] H] ].
  - pose proof (c_lt _ _ (l+1) I ltac:(lia) H). lia.
  - pose proof (c_gt _ _ (l+1) I ltac:(lia) (proj1 H)). pose proof (c_lt _ _ (l+3) I ltac:(lia) ltac:(cbn; lia)). lia.
  - pose proof (c_gt _ _ (l+3) I ltac:(lia) ltac:(cbn; lia)). pose proof (HU U).
    pose proof (c_lt2 _ _ (l+3) I ltac:(lia) ltac:(cbn; lia)). right. right. split; [assumption|lia].
Qed.
Lemma zeros_sound k b : Sz k b -> forall n l p q x c m' p', 2*E + 40 <= l -> 1 <= x <= V l -> Z.odd x = p ->
  Z.odd (b+c) = q -> 0 <= c -> c + Z.of_nat n <= 6 ->
  zeros n l p q k = Some (m',p') -> exists c', c' = c + (m' - l) /\ 1 <= c' <= c + Z.of_nat n /\ Z.odd (b+c') = p' /\ l
    < m' /\
    forall L, pz L -> RD m' (b+c') L -> RD l x (b+c::L).
Proof.
  intros I. pose proof (proj1 I) as B. induction n as [|n IH]; intros l p q x c m' p' Hl Hx Hp Hq Hc Hn H;
    [discriminate|]. cbn [zeros] in H.
  assert (Q1 : Z.odd (b + (c+1)) = negb q) by (rewrite Z.add_assoc, Z.odd_add, Hq; apply xorb_true_r).
  destruct (eqb p (pv l)) eqn:Q.
  - injection H as <- <-. exists (c+1). repeat split; try lia; try exact Q1. intros L HL G.
    assert (pz (b+c::L)) by (constructor; [lia|exact HL]).
    apply r_climb'; try assumption; try lia. rewrite Hp, Q. apply r_eats'; try assumption; try lia.
    now replace (b+c+1) with (b+(c+1)) by lia.
  - destruct (fine l k) eqn:F; [|discriminate].
    pose proof (V_rec (l-2) ltac:(lia)) as R0. pose proof (V_pos (l-3) ltac:(lia)) as R1.
      pose proof (V_pos (l-2) ltac:(lia)) as R2.
    replace (l-2+2) with l in R0 by lia. replace (l-3+1) with (l-2) in R1 by lia.
    pose proof (V_S l ltac:(lia)) as M. pose proof (fun x X O => IH (l+1) true (negb q) x (c+1) m' p' ltac:(lia) X O Q1
      ltac:(lia) ltac:(lia) H) as IH'.
    destruct (IH' 1 ltac:(lia) eq_refl) as (c' & E' & H1 & H2 & H3 & H4).
    destruct (IH' 3 ltac:(lia) eq_refl) as (c1 & E1 & _ & _ & _ & H5). rewrite E1, <-E' in H5.
    exists c'. repeat split; try lia; try exact H2.
    intros L HL G. assert (pz (b+c::L)) by (constructor; [lia|exact HL]). apply r_climb'; try assumption; try lia.
    rewrite Hp, Q. apply r_zero'; try assumption; try lia; [apply (fine_sound l k); try assumption; lia|].
    replace (b+c+1) with (b+(c+1)) by lia. intros x' [->| ->]; [apply H4|apply H5]; assumption.
Qed.
(* one block *)
Lemma rd_sound m p i q k a b c m' p' : Sz i a -> Sz k b -> 2*E + 40 <= m -> 1 <= c <= 3 -> Z.odd (a+c) = p ->
  Z.odd b = q -> rd m p i q k = Some (m',p') ->
  exists c', 1 <= c' <= 3 /\ Z.odd (b+c') = p' /\ m < m' /\ forall L, pz L -> RD m' (b+c') L -> RD m (a+c) (b::L).
Proof.
  intros Ia Ib Hm Hc Hp Hq H. unfold rd in H. destruct (ups m p i) as [ [l p1]|] eqn:U; [|discriminate].
  apply (ups_sound _ _ _ a c) in U; try assumption; try lia. destruct U as (x & X1 & X2 & X3 & X4).
  apply (zeros_sound k b Ib 3 _ _ _ x 0) in H; try assumption; try lia; [|now rewrite Z.add_0_r].
  destruct H as (c' & _ & H1 & H2 & H3 & H4). exists c'. repeat split; try lia; try exact H2. intros L HL G.
  pose proof (proj1 Ib). rewrite Z.add_0_r in H4.
  apply X4; [constructor; [lia|exact HL]|apply H4; assumption].
Qed.
End Read.

(** ** Blocks f 2^i B, for the numbers B between lo and hi *)
Definition iv C f i := match f with
  | F1 => (b1 C + i * t1 C, b2 C + i * t2 C)
  | F3 => (b1 C + i * t1 C + h1 C, b2 C + i * t2 C + h2 C)
  | F7 => (b1 C + i * t1 C + s1 C, b2 C + i * t2 C + s2 C) end.
Section Log.
Variable P : Z.
Lemma Lw_mul A B r s : nn A -> nn B -> 0 <= r -> 0 <= s -> Lw P A r -> Lw P B s -> Lw P (A*B)%O (r+s).
Proof. unfold Lw. intros. rewrite Z2Nat.inj_add, pw_add, pw_dist by assumption. apply ole_mul; nn. Qed.
Lemma Uw_mul A B r s : nn A -> nn B -> 0 <= r -> 0 <= s -> Uw P A r -> Uw P B s -> Uw P (A*B)%O (r+s).
Proof. unfold Uw. intros. rewrite Z2Nat.inj_add, pw_add, pw_dist by assumption. apply ole_mul; nn. Qed.
Lemma Lw_pow r i : 0 <= r -> 0 <= i -> Lw P #2 r -> Lw P #(2^i) (i*r).
Proof.
  intros Hr Hi H. pattern i. apply natlike_ind; [| |exact Hi]; clear i Hi; [unfold Lw; change (2^0) with 1;
    rewrite pw_1; apply ole_refl|].
  intros i Hi IH. rewrite Z.pow_succ_r, ofz_mul by lia. replace (Z.succ i * r) with (r + i*r) by lia.
  apply Lw_mul; try nn; try assumption; lia.
Qed.
Lemma Uw_pow r i : 0 <= r -> 0 <= i -> Uw P #2 r -> Uw P #(2^i) (i*r).
Proof.
  intros Hr Hi H. pattern i. apply natlike_ind; [| |exact Hi]; clear i Hi; [unfold Uw; change (2^0) with 1;
    rewrite pw_1; apply ole_refl|].
  intros i Hi IH. rewrite Z.pow_succ_r, ofz_mul by lia. replace (Z.succ i * r) with (r + i*r) by lia.
  apply Uw_mul; try nn; try assumption; lia.
Qed.
Lemma Lw_mono A B r : nn A -> (A <= B)%O -> Lw P A r -> Lw P B r.
Proof. unfold Lw. intros N H G. eapply ole_trans; [exact G|]. now apply ole_pw. Qed.
Lemma Uw_mono A B r : nn A -> (A <= B)%O -> Uw P B r -> Uw P A r.
Proof. unfold Uw. intros N H G. eapply ole_trans; [|exact G]. now apply ole_pw. Qed.
End Log.
(* the constants are right for lo and hi *)
Record Ok {R:Reader} C lo hi := {
  oP : 0 <= cP C; oD : cD C = 2^cP C; olo : 0 < lo; olh : lo <= hi;
  ot1 : 0 <= t1 C; oL1 : Lw (cP C) #2 (t1 C); ot2 : 0 <= t2 C; oL2 : Uw (cP C) #2 (t2 C);
  oh1 : 0 <= h1 C; oL3 : Lw (cP C) #3 (h1 C); oh2 : 0 <= h2 C; oL4 : Uw (cP C) #3 (h2 C);
  os1 : 0 <= s1 C; oL5 : Lw (cP C) #7 (s1 C); os2 : 0 <= s2 C; oL6 : Uw (cP C) #7 (s2 C);
  ob1 : 0 <= b1 C + 3 * cD C; oL7 : Lw (cP C) (s5 * #lo) (b1 C + 3 * cD C);
  ob2 : 0 <= b2 C + 3 * cD C; oL8 : Uw (cP C) (s5 * #hi) (b2 C + 3 * cD C);
  oU : cu C = true -> up = true }.
Section Seg.
Context {Rr : Reader}.
Variables (C : Con) (lo hi : Z).
Hypothesis (H : Ok C lo hi).
Notation Bl := (Bl lo hi).
Notation Cl := (Cl lo hi).
Lemma iv_Sz f i a : 0 <= i -> Bl f i a -> Sz C (iv C f i) a.
Proof.
  intros Hi [A1 A2]. destruct H as [G1 G2 G3 G4 G5 G6 G7 G8 G9 G10 G11 G12 G13 G14 G15 G16 G17 G18 G19 G20 G21].
  pose proof (Z.pow_pos_nonneg 2 i ltac:(lia) Hi) as P2.
  assert (Hf : 1 <= fz f) by (destruct f; cbn; lia).
  assert (Q : 0 < fz f * 2^i) by nia. assert (Q1 : 0 < fz f * 2^i * lo) by nia.
  assert (Q2 : 0 < fz f * 2^i * hi) by nia.
  set (L := fst (match f with F1 => (0,0) | F3 => (h1 C, h2 C) | F7 => (s1 C, s2 C) end)).
  set (U := snd (match f with F1 => (0,0) | F3 => (h1 C, h2 C) | F7 => (s1 C, s2 C) end)).
  assert (X : 0 <= L /\ 0 <= U /\ Lw (cP C) #(fz f) L /\ Uw (cP C) #(fz f) U).
  { unfold L, U. destruct f; cbn [fz fst snd]; auto. split; [lia|]. split; [lia|]. apply (L0 C). }
  destruct X as (X1 & X2 & X3 & X4). pose proof (Lw_pow _ _ i G5 Hi G6) as Y1. pose proof (Uw_pow _ _ i G7 Hi G8) as Y2.
  split; [lia|]. split.
  - replace (fst (iv C f i) + 3 * cD C) with (b1 C + 3 * cD C + i * t1 C + L) by (destruct f; cbn; lia).
    apply (Lw_mono _ (s5 * #lo * #(2^i) * #(fz f))%O).
    + repeat apply nn_mul; try (nn; fail). exists 3%nat; split; cbn; lia.
    + unfold ole. replace (s5 * #a - s5 * #lo * #(2 ^ i) * #(fz f))%O with (s5 * #(a - fz f * 2^i * lo))%O by (rewrite
      ofz_sub, !ofz_mul; ring). apply nn_s5a. lia.
    + apply Lw_mul; try assumption; try nia; [|nn|]; [|apply Lw_mul; try assumption; try nia; [apply nn_s5a;
      lia|nn] ]. apply nn_mul; [apply nn_s5a; lia|nn].
  - replace (snd (iv C f i) + 3 * cD C) with (b2 C + 3 * cD C + i * t2 C + U) by (destruct f; cbn; lia).
    apply (Uw_mono _ _ (s5 * #hi * #(2^i) * #(fz f))%O).
    + apply nn_s5a. lia.
    + unfold ole. replace (s5 * #hi * #(2 ^ i) * #(fz f) - s5 * #a)%O with (s5 * #(fz f * 2^i * hi - a))%O by (rewrite
      ofz_sub, !ofz_mul; ring). apply nn_s5a. lia.
    + apply Uw_mul; try assumption; try nia; [|nn|]; [|apply Uw_mul; try assumption; try nia; [apply nn_s5a;
      lia|nn] ]. apply nn_mul; [apply nn_s5a; lia|nn].
Qed.

(** ** Reading the queue: the state is level and parity of the counter, and the last block read *)
Variables (E e : Z).
Hypothesis (HE : 0 <= E <= cP C) (He : e = 2^(cP C - E)).
Variable (G0 : Z).
Hypothesis (HG : 2*E + 40 <= G0).
Definition RS := (Z * bool * fac * Z)%type.
Definition lev (s:RS) := fst (fst (fst s)).
Definition Rdy (s:RS) L := let '(m,p,f,i) := s in forall a c, 1 <= c <= 3 -> Z.odd (a+c) = p -> Bl f i a ->
  RD m (a+c) L.
Definition good (s:RS) := let '(m,p,f,i) := s in G0 <= m /\ 0 <= i.
(* from s the blocks with the property B lead to s' *)
Definition Go s (B:list Z -> Prop) s' := good s' /\ forall l L, B l -> pz L -> Rdy s' L -> pz l /\ Rdy s (l++L).
Lemma Go_trans s B s' B' s'' (B'':list Z -> Prop) : (forall l, B'' l -> exists l1 l2, l = l1 ++ l2 /\ B l1 /\
  B' l2) -> Go s B s' -> Go s' B' s'' -> Go s B'' s''.
Proof.
  intros S [G1 G2] [K1 K2]. split; [exact K1|]. intros l L Hl HL R. destruct (S l Hl) as (l1 & l2 & -> & A1 & A2).
  destruct (K2 l2 L A2 HL R) as [Z2 R2]. destruct (G2 l1 (l2++L) A1 ltac:(pzs) R2) as [Z1 R1]. rewrite <-app_assoc.
  split; [pzs|exact R1].
Qed.
Definition rdOne (s:RS) f i q : option RS := let '(m,p,f0,i0) := s in
  match rd C e m p (iv C f0 i0) q (iv C f i) with Some (m',p') => Some (m',p',f,i) | None => None end.
Lemma ups_ge m p i l p' : ups C e m p i = Some (l,p') -> m <= l.
Proof. destruct i. unfold ups. intro G. cases G; try discriminate; injection G as <- <-; lia. Qed.
Lemma zeros_ge n : forall l p q i m' p', zeros C e n l p q i = Some (m',p') -> l < m'.
Proof. induction n; intros l p q i m' p' G; [discriminate|]. cbn [zeros] in G.
  cases G; [injection G as <- <-; lia| |discriminate]. apply IHn in G. lia. Qed.
Definition OneB f i q l := exists b, l = [b] /\ Bl f i b /\ Z.odd b = q.
Lemma one_Go s f i q s' : good s -> 0 <= i -> rdOne s f i q = Some s' -> Go s (OneB f i q) s' /\ lev s < lev s'.
Proof.
  destruct s as [ [ [m p] f0] i0]. intros [G1 G2] Hi R. unfold rdOne in R.
  destruct (rd _ _ _ _ _ _ _) as [ [m' p']|] eqn:Q; [|discriminate]. injection R as <-.
  assert (M : m < m'). { unfold rd in Q. destruct (ups C e m p (iv C f0 i0)) as [ [l p1]|] eqn:U; [|discriminate].
  apply ups_ge in U. apply zeros_ge in Q. lia. }
  split; [|exact M]. split; [split; [lia|exact Hi]|]. intros l L (b & -> & Hb & Hq) HL R.
  assert (B0 : 0 < b) by (apply (iv_Sz f i b Hi Hb)). split; [pzs|]. intros a c Hc Hp Ha.
  destruct (rd_sound C e E HE He (oD _ _ _ H) (ot1 _ _ _ H) (ot2 _ _ _ H) (oL1 _ _ _ H) (oL2 _ _ _ H) (oU _ _ _ H) m p
    (iv C f0 i0)
    q (iv C f i) a b c m' p'
    ltac:(apply iv_Sz; assumption) ltac:(apply iv_Sz; assumption) ltac:(lia) Hc Hp Hq Q) as (c' & C1 & C2 & C3 & C4).
  cbn [List.app]. apply C4; [exact HL|]. apply R; assumption.
Qed.

Lemma Cl_split q j : forall i k l, Cl q i (j+k) l -> exists l1 l2, l = l1 ++ l2 /\ Cl q i j l1 /\
  Cl q (i + 3 * Z.of_nat j) k l2.
Proof.
  induction j as [|j IH]; intros i k l G; [exists [], l; rewrite Z.add_0_r; repeat split; exact G|].
  destruct G as (a & b & l' & -> & A1 & A2 & A3 & A4 & G). destruct (IH _ _ _ G) as (l1 & l2 & -> & B1 & B2).
  exists (a::b::l1), l2. split; [reflexivity|]. split; [exists a, b, l1; auto 10|].
  replace (i + 3 * Z.of_nat (S j)) with (i + 3 + 3 * Z.of_nat j) by lia. exact B2.
Qed.
Definition rdPair s i q := match rdOne s F3 i q with Some s => rdOne s F1 (i+2) q | None => None end.
Lemma pair_Go s i q s' : good s -> 0 <= i -> rdPair s i q = Some s' -> Go s (Cl q i 1) s' /\ lev s < lev s'.
Proof.
  intros G Hi R. unfold rdPair in R. destruct (rdOne s F3 i q) as [s1|] eqn:Q; [|discriminate].
  apply one_Go in Q as [Q M]; [|exact G|exact Hi]. apply one_Go in R as [R M']; [|apply Q|lia]. split; [|lia].
  apply (Go_trans _ _ _ _ _ _) with (2:=Q) (3:=R). intros l (a & b & l' & -> & A1 & A2 & A3 & A4 & ->).
  exists [a], [b]. repeat split; [exists a|exists b]; auto.
Qed.
Lemma Go_refl s q i : good s -> Go s (Cl q i 0) s.
Proof. intro G. split; [exact G|]. intros l L -> HL R. split; [pzs|exact R]. Qed.
Lemma Go_Cl s q i j s' k s'' : Go s (Cl q i j) s' -> Go s' (Cl q (i + 3 * Z.of_nat j) k) s'' -> Go s (Cl q i (j+k)) s''.
Proof. intros A B. eapply Go_trans; [|exact A|exact B]. intros l Hl. now apply Cl_split. Qed.
End Seg.

(** ** Many pairs of blocks at once *)
Lemma pv_shift m u : pv (m + 3*u) = pv m.
Proof. unfold pv. now rewrite Z.mul_comm, Z.mod_add by lia. Qed.
Lemma pv_3' m : pv m = false -> pv (m+1) = true.
Proof. unfold pv. rewrite !negb_true_iff, negb_false_iff, !Z.eqb_neq, Z.eqb_eq. intros A C.
  pose proof (Z.div_mod m 3 ltac:(lia)). pose proof (Z.div_mod (m+1) 3 ltac:(lia)). lia. Qed.
Lemma pv_3'' m : pv (m+1) = false -> pv (m+2) = true.
Proof. intro H. replace (m+2) with (m+1+1) by lia. now apply pv_3'. Qed.
Ltac bools := rewrite ?andb_true_iff, ?orb_true_iff, ?andb_false_iff, ?orb_false_iff, ?Z.leb_le, ?Z.leb_gt, ?Z.eqb_eq,
  ?Z.eqb_neq, ?Z.ltb_lt, ?Z.ltb_ge in *.

Section Big.
Context {Rr : Reader}.
Variables (C : Con) (lo hi E e G0 : Z).
Hypothesis (H : Ok C lo hi) (HE : 0 <= E <= cP C) (He : e = 2^(cP C - E)) (HG : 2*E + 40 <= G0).
Hypothesis (B12 : b1 C <= b2 C) (T12 : t1 C <= t2 C) (H12 : h1 C <= h2 C) (H22 : h2 C <= 2 * t2 C).
Notation D := (cD C).
Notation Go' := (Go lo hi G0).
Notation Cl' := (Cl lo hi).
Lemma e_pos : 0 < e. Proof. subst e. apply Z.pow_pos_nonneg; lia. Qed.
Lemma D_pos : 0 < D. Proof. rewrite (oD _ _ _ H). apply Z.pow_pos_nonneg; [lia|apply (oP _ _ _ H)]. Qed.

(** *** Blocks below the counter's level *)
Definition far m p q := if eqb p (pv m) then (m+1, negb q) else if pv (m+1) then (m+2, q) else (m+3, negb q).
Lemma far_rd m p i0 q i : snd i0 + e <= D * m -> snd i + e <= D * m -> rd C e m p i0 q i = Some (far m p q).
Proof.
  intros A B. pose proof D_pos. destruct i0 as [i1 i2], i as [j1 j2]. cbn [snd] in *. unfold rd, ups, far.
  replace (i2 + e <=? D * m) with true by (symmetry; bools; lia). cbn [zeros]. destruct (eqb p (pv m)); [reflexivity|].
  assert (F : forall x, 0 <= x -> fine C e (m+x) (j1,j2) = true) by (intros x Hx; unfold fine; bools; left; left; nia).
  rewrite <-(Z.add_0_r m) at 1. rewrite F by lia.
  destruct (pv (m+1)) eqn:Q; cbn [eqb]; [now rewrite negb_involutive, <-Z.add_assoc|].
  rewrite F by lia. replace (m+1+1) with (m+2) by lia. rewrite (pv_3'' _ Q). cbn [eqb].
  now rewrite negb_involutive, <-Z.add_assoc.
Qed.
Fixpoint farN n m p q := match n with O => (m,p) | S n => let (m,p) := far m p q in farN n m p q end.
Lemma far_ge m p q : m < fst (far m p q). Proof. unfold far. destruct (eqb p (pv m)), (pv (m+1)); cbn; lia. Qed.
Lemma farN_ge n q : forall m p, m <= fst (farN n m p q).
Proof. induction n as [|n IH]; intros m p; cbn [farN]; [cbn; lia|]. pose proof (far_ge m p q).
  destruct (far m p q) as [m1 p1]. cbn [fst] in *. specialize (IH m1 p1). lia. Qed.
Lemma farN_shift n q u : forall m p, farN n (m+3*u) p q = (fst (farN n m p q) + 3*u, snd (farN n m p q)).
Proof.
  induction n as [|n IH]; intros m p; [reflexivity|]. cbn [farN].
  replace (far (m+3*u) p q) with (fst (far m p q) + 3*u, snd (far m p q)); [destruct (far m p q); apply IH|].
  unfold far. replace (m+3*u+1) with (m+1+3*u) by lia. rewrite !pv_shift.
  destruct (eqb p (pv m)), (pv (m+1)); cbn [fst snd]; f_equal; lia.
Qed.
Lemma farN_add a q : forall b m p, farN (a+b) m p q = let (m,p) := farN a m p q in farN b m p q.
Proof. induction a as [|a IH]; intros b m p; [reflexivity|]. cbn [farN Nat.add]. destruct (far m p q). apply IH. Qed.
Lemma far_pairs q M : forall n m p i, G0 <= m -> 1 <= i -> M <= m -> snd (iv C F1 (i + 3 * Z.of_nat n)) + e <= D * M ->
  let (m',p') := farN (2*n) m p q in Go' (m,p,F1,i-1) (Cl' q i n) (m',p',F1,i+3*Z.of_nat n-1).
Proof.
  pose proof D_pos. pose proof (ot2 _ _ _ H). induction n as [|n IH]; intros m p i Hm Hi HM B.
  - cbn [Nat.mul farN]. replace (i + 3 * Z.of_nat 0 - 1) with (i-1) by lia. apply Go_refl. split; lia.
  - replace (2 * S n)%nat with (2 + 2*n)%nat by lia. rewrite farN_add. cbn [farN].
    pose proof (far_ge m p q) as M1. pose proof (far_rd m p (iv C F1 (i-1)) q (iv C F3 i)) as R1.
    destruct (far m p q) as [m1 p1] eqn:F1'. cbn [fst] in M1.
    pose proof (far_ge m1 p1 q) as M2. pose proof (far_rd m1 p1 (iv C F3 i) q (iv C F1 (i+2))) as R2.
    destruct (far m1 p1 q) as [m2 p2] eqn:F2'. cbn [fst] in M2.
    cbn [iv snd] in *. assert (D * M <= D * m) by nia. assert (D * M <= D * m1) by nia.
    specialize (R1 ltac:(nia) ltac:(nia)). specialize (R2 ltac:(nia) ltac:(nia)).
    specialize (IH m2 p2 (i+3) ltac:(lia) ltac:(lia) ltac:(lia)).
    replace (i + 3 + 3 * Z.of_nat n) with (i + 3 * Z.of_nat (S n)) in IH by lia. specialize (IH B).
    destruct (farN (2*n) m2 p2 q) as [m' p']. change (S n) with (1+n)%nat at 1.
    eapply (Go_Cl C lo hi E); [|replace (i + 3 * Z.of_nat 1) with (i+3) by lia; exact IH].
    replace (i+3-1) with (i+2) by lia. eapply (pair_Go C lo hi H E e HE He G0 HG); [split; lia|lia|].
    unfold rdPair, rdOne, iv. rewrite R1, R2. reflexivity.
Qed.
Lemma far_jump q m p g : farN 12 (m mod 3) p q = (m mod 3 + g, p) -> g mod 3 = 0 -> 0 <= g -> G0 <= m ->
  forall J i, 1 <= i -> (1 <= J)%nat ->
  snd (iv C F1 (i+18)) + e <= D * m -> snd (iv C F1 (i + 18 * Z.of_nat J)) + e <= D * (m + g * (Z.of_nat J - 1)) ->
  Go' (m,p,F1,i-1) (Cl' q i (6*J)) (m + g * Z.of_nat J, p, F1, i + 18 * Z.of_nat J - 1).
Proof.
  intros F G Hg Hm J i Hi HJ B1 BJ. pose proof D_pos. cbn [iv snd] in *.
  assert (P : forall j, farN 12 (m + g * j) p q = (m + g * (j+1), p)).
  { intro j. pose proof (Z.div_mod m 3 ltac:(lia)). pose proof (Z.div_mod g 3 ltac:(lia)).
    replace (m + g*j) with (m mod 3 + 3 * (m/3 + g/3*j)) by nia. rewrite farN_shift, F. cbn [fst snd]. f_equal. nia. }
  assert (K : forall j, (j <= J)%nat -> Go' (m,p,F1,i-1) (Cl' q i (6*j)) (m + g * Z.of_nat j, p, F1, i + 18 * Z.of_nat
    j - 1)); [|apply K; lia].
  induction j as [|j IH]; intro Hj.
  - replace (i + 18 * Z.of_nat 0 - 1) with (i-1) by lia. replace (m + g * Z.of_nat 0) with m by lia. apply Go_refl.
    split; lia.
  - specialize (IH ltac:(lia)). replace (6 * S j)%nat with (6*j+6)%nat by lia. eapply (Go_Cl C lo hi E); [exact IH|].
    replace (i + 3 * Z.of_nat (6*j)) with (i + 18 * Z.of_nat j) by lia.
    pose proof (far_pairs q (m + g * Z.of_nat j) 6 (m + g * Z.of_nat j) p (i + 18 * Z.of_nat j) ltac:(nia) ltac:(lia)
      ltac:(lia)) as X.
    change (2*6)%nat with 12%nat in X. rewrite P in X.
    replace (i + 18 * Z.of_nat (S j) - 1) with (i + 18 * Z.of_nat j + 3 * Z.of_nat 6 - 1) by lia.
    replace (m + g * Z.of_nat (S j)) with (m + g * (Z.of_nat j + 1)) by lia. apply X. cbn [iv snd].
    destruct (Z.eq_dec (Z.of_nat J) 1) as [E1|E1]; [replace (Z.of_nat j) with 0 by lia; lia|].
    set (y := Z.of_nat j) in *. set (n := Z.of_nat J) in *. assert (0 <= y <= n-1) by lia. set (T := t2 C) in *.
    set (b := b2 C) in *.
    assert (Q1 : (n-1) * (b + (i + 18*y + 3 * Z.of_nat 6) * T + e) <= (n-1) * (D * (m + g*y))); [|nia].
    assert (Q2 : (n-1-y) * (b + (i+18)*T + e) <= (n-1-y) * (D*m)) by (apply Z.mul_le_mono_nonneg_l; lia).
    assert (Q3 : y * (b + (i+18*n)*T + e) <= y * (D * (m + g * (n-1)))) by (apply Z.mul_le_mono_nonneg_l; lia).
    replace (Z.of_nat 6) with 6 by reflexivity. nia.
Qed.
End Big.

(** ** A table for the level and parity as a function of the size of the block *)
Definition cell := (Z*Z*Z*bool)%type.
Definition cl (c:cell) := let '(a,b,l,p) := c in a.
Definition ch (c:cell) := let '(a,b,l,p) := c in b.
Definition clv (c:cell) := let '(a,b,l,p) := c in l.
Definition cp (c:cell) := let '(a,b,l,p) := c in p.
Fixpoint chain a cs b := match cs with [] => a = b | c::cs => cl c = a /\ chain (ch c) cs b end.
Section Tab.
Context {Rr : Reader}.
Variables (C : Con) (lo hi E e G0 : Z).
Hypothesis (H : Ok C lo hi) (HE : 0 <= E <= cP C) (He : e = 2^(cP C - E)) (HG : 2*E + 40 <= G0).
Hypothesis (B12 : b1 C <= b2 C) (T12 : t1 C <= t2 C) (H12 : h1 C <= h2 C) (H22 : h2 C <= 2 * t2 C).
Notation D := (cD C).
Notation Go' := (Go lo hi G0).
Notation Cl' := (Cl lo hi).
Definition sh u (i:Z*Z) := (fst i + 3*u*D, snd i + 3*u*D).
Let e0 : 0 < e := e_pos C E e HE He.
Let D0 : 0 < D. Proof. rewrite (oD _ _ _ H). apply Z.pow_pos_nonneg; [lia|apply (oP _ _ _ H)]. Qed.
Definition shr u (r:option (Z*bool)) := match r with Some (m,p) => Some (m+3*u,p) | None => None end.
Lemma leb_eq a b c d : a - b = c - d -> (a <=? b) = (c <=? d).
Proof. intro K. apply eq_true_iff_eq. rewrite !Z.leb_le. lia. Qed.
Lemma ups_shift u m p i : ups C e (m+3*u) p (sh u i) = shr u (ups C e m p i).
Proof.
  destruct i as [i1 i2]. unfold ups, sh. cbn [fst snd]. replace (m+3*u+2) with (m+2+3*u) by lia. rewrite !pv_shift.
  rewrite (leb_eq (i2+3*u*D+e) (D*(m+3*u)) (i2+e) (D*m)) by ring.
  rewrite (leb_eq (D*(m+3*u)+e) (i1+3*u*D) (D*m+e) i1) by ring.
  rewrite (leb_eq (i2+3*u*D+e) (D*(m+3*u)+2*D) (i2+e) (D*m+2*D)) by ring.
  rewrite (leb_eq (D*(m+3*u)+2*D+e) (i1+3*u*D) (D*m+2*D+e) i1) by ring.
  rewrite (leb_eq (i2+3*u*D+e) (D*(m+3*u)+2*D+t1 C) (i2+e) (D*m+2*D+t1 C)) by ring.
  rewrite (leb_eq (D*(m+3*u)+2*D+t2 C+e) (i1+3*u*D) (D*m+2*D+t2 C+e) i1) by ring.
  rewrite (leb_eq (i2+3*u*D+e) (D*(m+3*u)+2*D+2*D) (i2+e) (D*m+2*D+2*D)) by ring.
  repeat match goal with |- context[if ?b then _ else _] => destruct b end; cbn [shr]; try reflexivity; do 2 f_equal;
    lia.
Qed.
Lemma fine_shift u m i : fine C e (m+3*u) (sh u i) = fine C e m i.
Proof.
  destruct i as [i1 i2]. unfold fine, sh. cbn [fst snd].
    repeat first [apply leb_eq; ring | apply f_equal2 | reflexivity].
Qed.

Variables (cs : list cell) (c0 g : Z).
Definition fit y1 y2 l p (c:cell) := (y2 <? cl c + g) || (ch c - g <? y1) || ((clv c =? l) && eqb (cp c) p).
Definition okat y1 y2 l p := forallb (fit y1 y2 l p) cs && forallb (fit (y1-6*D) (y2-6*D) (l-6) p) cs.
Definition okcell (c:cell) := let '(a,b,l,p) := c in let y1 := a+g in let y2 := b-g in (a <=? b) &&
  match rd C e l p (y1-t1 C, y2-t2 C) false (y1+h1 C, y2+h2 C) with None => false | Some (l,p) =>
  match rd C e l p (y1+h1 C, y2+h2 C) false (y1+2*t1 C, y2+2*t2 C) with None => false | Some (l,p) => okat (y1+3*t1 C)
    (y2+3*t2 C) l p end end.
Hypothesis (Tb : forallb okcell cs = true) (Ch : chain c0 cs (c0+6*D)) (Hg : 0 < g) (T6 : 3 * t2 C <= 6*D).
Definition NS y1 y2 x := forall j, y2 + g <= x + j*D \/ x + j*D + g <= y1.
Section Run.
Variables (i v : Z) (k : nat) (S0 : RS).
Hypothesis (Hi : 1 <= i) (HS : good G0 S0).
Let y n := iv C F1 (i + 3 * Z.of_nat n).
Hypothesis (N : forall n, (n <= k)%nat -> forall c, In c cs -> NS (fst (y n)) (snd (y n)) (cl c)).
End Run.

(** *** The jump, with a good fraction p/q near 3 log 2 to see that no size comes near the end of a cell *)
Notation P := (cP C).
(* q, how far q times 3 log 2 is from an integer, and the q-fold cell ends, computed when needed *)
Definition row := (Z*Z*(unit -> list Z))%type.
Definition tst A B s x := let a := A - x in let f := Z.shiftl (Z.shiftr a P) P in
  (s <? a - f) && (s <? f + D - (B - x)).
Fixpoint upd A B s (fl:list bool) (qs:list Z) : list bool := match fl, qs with b::fl, x::qs => (if b then true else
  tst A B s x) :: upd A B s fl qs | _, _ => [] end.
Fixpoint covers n k y1 y2 (fl:list bool) (rs:list row) {struct rs} := if forallb (fun b => b) fl then true else
  match n, rs with
  | S n, (q,d,qs)::rs => if q <? k then covers (S n) k y1 y2 fl rs else
    covers n k y1 y2 (upd (q*y1) (q*y2) (q*g+k*d) fl (qs tt)) rs
  | _, _ => false end.
(* sizes y1..y2 are within the cell c *)
Definition fitc y1 y2 c := (cl c + g <=? y1) && (y2 + g <=? ch c).
(* the cell of the sizes y1..y2, with its number of turns *)
Definition find v y1 y2 := let z := Z.shiftr (y1 - c0 - 3*v*D) P / 6 in let s := 3*(2*z+v)*D in
  match List.find (fitc (y1-s) (y2-s)) cs with Some c => Some (z,c) | None => None end.
Definition only v y1 y2 z (c:cell) := let s := 3*(2*z+v)*D in forallb (fit (y1-s) (y2-s) (clv c) (cp c)) cs.
Definition facb f := match f with F1 => true | _ => false end.
Definition jump v (rs:list row) (s:RS) i k y1 y2 z1 z2 : option RS := let '(m,p,f,i0) := s in
  match find v y1 y2 with None => None | Some (z,c) =>
  if facb f && (i0 =? i-1) && (m =? clv c + 3*(2*z+v)) && eqb p (cp c) then
  match find v z1 z2 with None => None | Some (z',c') =>
  if only v z1 z2 z' c' && covers 6 k y1 y2 (map (fun _ => false) cs) rs then
    Some (clv c' + 3*(2*z'+v), cp c', F1, i + 3*k - 1) else None end else None end.
End Tab.
