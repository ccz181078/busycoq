(* 1RB0RE_1LC0RA_1RF0RD_---1LE_0LB1LE_1LE1RC never halts. *)

From BusyCoq Require Import Individual62.
From Coq Require Import Lia ZifyNat ZifyN NArith PArith PeanoNat Lists.Streams List String Bool.
From BusyCoq Require Import PR67Common.
Import ListNotations.

Set Default Goal Selector "!".

Open Scope list_scope.
Open Scope nat_scope.

Definition tm := Eval compute in (TM_from_str "1RB0RE_1LC0RA_1RF0RD_---1LE_0LB1LE_1LE1RC").

Definition tm_aux : TM := fun '(q, s) =>
  match q, s with
  | C, S0 => Some (S1, R, E)
  | _, _ => port_tm (q, s)
  end.
Local Arguments tm _ : simpl never.
Local Arguments tm_aux _ : simpl never.
Definition perm_q (q : Q) : Q :=
  match q with
  | A => B
  | B => C
  | C => F
  | D => D
  | E => E
  | F => A
  end.

Definition mirror_cfg (c : Q * tape) : Q * tape :=
  let '(q, (l, s, r)) := c in (perm_q q, (r, s, l)).

Lemma step_mirror (c1 c2 : Q * tape) :
  c1 -[ tm_aux ]-> c2 -> mirror_cfg c1 -[ tm ]-> mirror_cfg c2.
Proof.
  intro H.
  inversion H as [q q' s s' l r Htr | q q' s s' l r Htr]; subst;
    destruct q, s; inversion Htr; subst; simpl;
    first [ apply @step_left; reflexivity | apply @step_right; reflexivity ].
Qed.

Lemma progress_mirror (c1 c2 : Q * tape) :
  c1 -[ tm_aux ]->+ c2 -> mirror_cfg c1 -[ tm ]->+ mirror_cfg c2.
Proof.
  induction 1 as [c1 c2 H | c1 c2 c3 H _ IH].
  - exact (progress_base (step_mirror c1 c2 H)).
  - exact (progress_step (step_mirror c1 c2 H) IH).
Qed.

(* At C0 both machines write 1 and move right; the port machine enters D,
   while the auxiliary machine enters E. D0 has no successor in the
   port machine, and D1 has the same transition as E1. Thus the two runs
   can differ by D/E for one step but agree at all shared port endpoints. *)
Inductive port_match : Q * tape -> Q * tape -> Prop :=
| match_same c : port_match c c
| match_DE t : port_match (D, t) (E, t).

Lemma step_port_match {a b a'} :
  a -[ port_tm ]-> b -> port_match a a' ->
  exists b', port_match b b' /\ a' -[ tm_aux ]-> b'.
Proof.
  intros H Hmatch.
  inversion Hmatch; subst;
    inversion H as [q q' s s' l r Htr | q q' s s' l r Htr]; subst;
    try destruct q; destruct s; inversion Htr; subst;
    first
      [ eexists; split; [apply match_same | first [apply @step_left; reflexivity | apply @step_right; reflexivity]]
      | eexists; split; [apply match_DE | apply @step_right; reflexivity] ].
Qed.

Lemma progress_port_match {a b a'} :
  a -[ port_tm ]->+ b -> port_match a a' ->
  exists b', port_match b b' /\ a' -[ tm_aux ]->+ b'.
Proof.
  intros H. revert a'.
  induction H as [a b H | a b c H _ IH]; intros a' Ha.
  - destruct (step_port_match H Ha) as [b' [Hb Hstep]].
    exists b'. split; [exact Hb | exact (progress_base Hstep)].
  - destruct (step_port_match H Ha) as [b' [Hb Hstep]].
    destruct (IH b' Hb) as [c' [Hc Hsteps]].
    exists c'. split; [exact Hc | exact (progress_step Hstep Hsteps)].
Qed.

Open Scope N_scope.
Definition start : State := stA 4 0 3.

Definition encode (s : State) : Q * tape :=
  mirror_cfg (encode_F s).

Theorem init_reaches_start : c0 -[ tm ]->+ encode start.
Proof.
  unfold c0, tape0, start, encode, encode_F, F_cfg, mirror_cfg, perm_q.
  cbn [N.to_nat Pos.to_nat Pos.iter_op Nat.add lpow Str_app Streams.hd Streams.tl].
  run_plus.
Qed.

Lemma orbitPlus_sound_mirror {s1 s2} (h : OrbitPlus next s1 s2) :
  encode s1 -[ tm ]->+ encode s2.
Proof.
  apply progress_mirror.
  destruct (progress_port_match (orbitPlus_sound h) (match_same _)) as [c [Hc Hp]].
  inversion Hc; subst; [assumption |].
  destruct s2; discriminate.
Qed.

Ltac check_N :=
  (apply N.leb_le; vm_compute; reflexivity) || (vm_compute; reflexivity).

Theorem era0 : OrbitPlus next start (cfg_D1 30 0 0).
Proof.
  apply (iterOpt_S_plus next 15).
  vm_compute. reflexivity.
Qed.

Theorem era1 : OrbitPlus next (cfg_D1 30 0 0) (cfg_D1 126 0 0).
Proof.
  apply (era_yE2_ge3_step 30 2 3 20 1 3 6 126); check_N.
Qed.

Theorem era2 : OrbitPlus next (cfg_D1 126 0 0) (cfg_D1 316 0 0).
Proof.
  apply (era_mid_v1_ge_a1_step 126 4 5 112 2 3 4 77 316); check_N.
Qed.

Theorem era3 : OrbitPlus next (cfg_D1 316 0 0) (cfg_D1 16382 0 0).
Proof.
  apply (era_yE2_ge3_step 316 5 37 176 9 10 2147 16382); check_N.
Qed.

Theorem era4 : OrbitPlus next (cfg_D1 16382 0 0) (cfg_D1 32766 0 0).
Proof.
  apply (era_yE2_ge3_step 16382 11 12 16354 4 11 189 32766); check_N.
Qed.

Theorem era5 : OrbitPlus next (cfg_D1 32766 0 0) (cfg_D1 65492 0 0).
Proof.
  apply (era_y1_v1_ge_a1_step 32766 12 13 32736 5 188 16371 65492); check_N.
Qed.

Definition cfg_Tower (M k : N) : State :=
  cfg_D1 (12 * 2 ^ (2 * M - 3) + 2 * k * 2 ^ M - 2) 0 0.

Definition TowerInv (M k : N) : Prop :=
  128 <= M /\ 4 <= k /\ 3 * M <= k * k /\ 4 * (k * k) <= 2 ^ (M - 2).

Theorem era6 : OrbitPlus next (cfg_D1 65492 0 0) (cfg_Tower 128 9216).
Proof.
  unfold cfg_Tower.
  apply (era_mid_ge3_step 65492 12 16376 10 253 115
    (6 * 2 ^ 253 - 12 * 2 ^ 114 + 113)
    (6 * 2 ^ 114 + 2)
    137
    (3 * 2 ^ 253 - 8 * 2 ^ 137 - 174224571863520493293247799005065324265214)
    (12 * 2 ^ (2 * 128 - 3) + 2 * 9216 * 2 ^ 128 - 2)); check_N.
Qed.

Theorem start_reaches_tower : OrbitPlus next start (cfg_Tower 128 9216).
Proof.
  exact (oplus_trans
    (oplus_trans
      (oplus_trans
        (oplus_trans
          (oplus_trans (oplus_trans era0 era1) era2)
          era3)
        era4)
      era5)
    era6).
Qed.

Theorem tower_inv_init : TowerInv 128 9216.
Proof.
  unfold TowerInv. repeat split; check_N.
Qed.

Lemma four_mul_assoc (a b c : N) :
  4 * (a * (b * c)) = 2 * (a * b) * (c * 2).
Proof. nia. Qed.

Theorem tower_step_core
    (M k K2 P KP P2 n k0 kz z E y Qv r R QR KZR kv ma m_rem2 M' g k' a0 A_next : N)
    (hM : 128 <= M) (hk : 4 <= k) (h3M : 3 * M <= k * k) (h4k2 : 4 * (k * k) <= 2 ^ (M - 2))
    (hK2_def : K2 = k * k)
    (hP_def : P = 2 ^ (M - 2))
    (hKP_def : KP = k * P)
    (hP2_def : P2 = P * P)
    (hn_def : n = 2 * M - 3)
    (hk0_def : k0 = 4 * P2 + 4 * KP + 2 * M - 2)
    (hkz_def : kz = 4 * P2 - 4 * KP - 2 * M - 1)
    (hz_def : z = 2 * kz)
    (hE_def : E = 4 * P + 2 * k - 3)
    (hy_def : y = 2 * P - 2 * K2 + k + 4 * M - 1)
    (hQ_def : Qv = 2 ^ (y - 1))
    (hr_def : r = E - 1 - y)
    (hR_def : R = 2 ^ r)
    (hQR_def : QR = Qv * R)
    (hKZR_def : KZR = (2 * kz - 1) * R)
    (hkv_def : kv = 6 * Qv + kz - 3)
    (hma_def : ma = 24 * QR - 12 * Qv - kz + y + 3)
    (hm_rem2_def : m_rem2 = 12 * QR - KZR + kz + E)
    (hM'_def : M' = 2 * P + k)
    (hg_def : g = 2 * K2 - 4 * M - 1)
    (hk'_def : k' = (z - 1) * 2 ^ (g - 1))
    (hA_def : a0 = 12 * 2 ^ (2 * M - 3) + 2 * k * 2 ^ M - 2)
    (hAnext_def : A_next = 12 * 2 ^ (2 * M' - 3) + 2 * k' * 2 ^ M' - 2) :
  OrbitPlus next (cfg_D1 a0 0 0) (cfg_D1 A_next 0 0) /\ TowerInv M' k'.
Proof.
  assert (hK2_ge_3M : 3 * M <= K2) by (rewrite hK2_def; exact h3M).
  assert (hK2_ge_4k : 4 * k <= K2) by (clear - hk hK2_def; nia).
  assert (hP_ge_4K2 : 4 * K2 <= P) by (rewrite hK2_def, hP_def; exact h4k2).
  assert (hP_lin : 2 * (M - 2) + 6 <= P).
  { rewrite hP_def. apply pow2_ge_two_mul. clear - hM; lia. }
  assert (hP_pos : 1 <= P) by (clear - hP_lin; lia).
  assert (hKP_ge_4P : 4 * P <= KP) by (clear - hk hKP_def; nia).
  assert (hP_ge_16k : 16 * k <= P) by (clear - hK2_ge_4k hP_ge_4K2; lia).
  assert (hP2_ge_16KP : 16 * KP <= P2) by (clear - hP_ge_16k hKP_def hP2_def; nia).
  assert (h2M : 2 ^ M = 4 * P).
  { replace M with ((M - 2) + 2) at 1 by (clear - hM; lia).
    rewrite pow2_add, <- hP_def. change (2 ^ 2) with 4. clear; lia. }
  assert (h2k2M : 2 * k * 2 ^ M = 8 * KP) by (rewrite h2M, hKP_def; clear; nia).
  assert (h2M3 : 2 ^ (2 * M - 3) = 2 * P2).
  { replace (2 * M - 3) with ((M - 2) + (M - 2) + 1) by (clear - hM; lia).
    rewrite !pow2_add, <- hP_def, <- hP2_def. change (2 ^ 1) with 2. clear; lia. }
  assert (hy_ge_P : P + 4 * M - 1 <= y) by (clear - hM hk hP_ge_4K2 hy_def; lia).
  assert (hy_le_E : y + 1 <= E) by (clear - hM hk hK2_ge_3M hP_ge_4K2 hE_def hy_def; lia).
  assert (hQR : 2 ^ E = 4 * QR).
  { replace E with ((y - 1) + r + 2) at 1 by (clear - hM hy_ge_P hy_le_E hr_def; lia).
    rewrite !pow2_add, <- hQ_def, <- hR_def, <- hQR_def. change (2 ^ 2) with 4. clear; nia. }
  assert (hQ_ge_16P2 : 16 * P2 <= Qv).
  { assert (hy_exp : (M - 2) + (M - 2) + 4 <= y - 1) by (clear - hM hP_lin hy_ge_P; lia).
    pose proof (pow2_mono hy_exp) as hmono.
    rewrite !pow2_add, <- hP_def, <- hP2_def, <- hQ_def in hmono.
    change (2 ^ 4) with 16 in hmono. clear - hmono; nia. }
  assert (hQ_pos : 1 <= Qv) by (clear - hP_pos hKP_ge_4P hP2_ge_16KP hQ_ge_16P2; lia).
  assert (hR_ge : 2 * r + 6 <= R).
  { rewrite hR_def. apply pow2_ge_two_mul.
    clear - hM hk hK2_ge_3M hP_ge_4K2 hE_def hy_def hr_def; lia. }
  assert (hQR_ge_2Q : 2 * Qv <= QR) by (clear - hR_ge hQR_def; nia).
  assert (hQR_ge_R : R <= QR) by (clear - hQ_pos hQR_def; nia).
  assert (hkz_pos : 1 <= kz) by (clear - hM hP_lin hKP_ge_4P hP2_ge_16KP hkz_def; lia).
  assert (hkz_ge_E : E + 2 <= kz)
    by (clear - hM hk hP_lin hP_ge_16k hKP_ge_4P hP2_ge_16KP hkz_def hE_def; lia).
  assert (h2kz_le_6Q : 2 * kz - 1 <= 6 * Qv) by (clear - hkz_def hQ_ge_16P2; lia).
  assert (hKZR_ge : 2 * kz - 1 <= KZR)
    by (generalize (2 * kz - 1) hKZR_def; clear - hR_ge; intros; nia).
  assert (h6QR_ge_KZR : KZR <= 6 * QR)
    by (generalize (2 * kz - 1) h2kz_le_6Q hKZR_def; clear - hQR_def; intros; nia).
  assert (hkv5 : 2 * kv + 5 = 12 * Qv + (2 * kz - 1))
    by (clear - hQ_pos hkz_pos hkv_def; lia).
  assert (hkvR : (2 * kv + 5) * R = 12 * QR + KZR)
    by (rewrite hkv5, hQR_def, hKZR_def; generalize (2 * kz - 1); clear; intros; nia).
  split.
  - apply (era_mid_ge3_step a0 n k0 z E y ma kv r m_rem2 A_next).
    + rewrite hA_def, hn_def, h2M3, h2k2M.
      clear - hM hP_lin hKP_ge_4P hP2_ge_16KP hk0_def; lia.
    + clear - hM hk0_def; lia.
    + rewrite hn_def, h2M3.
      clear - hM hP_lin hKP_ge_4P hP2_ge_16KP hk0_def hkz_def hz_def; lia.
    + clear - hk hP_pos hE_def; lia.
    + pose proof (sq_sub3_add2 (4 * P + 2 * k) ltac:(clear - hk; lia)) as hA_sq.
      replace ((4 * P + 2 * k) - 3) with E in hA_sq by (clear - hE_def; lia).
      replace ((4 * P + 2 * k) + 2) with (E + 5) in hA_sq by (clear - hk hE_def; lia).
      assert (hsq : (4 * P + 2 * k) * (4 * P + 2 * k) = 16 * P2 + 16 * KP + 4 * K2)
        by (clear - hK2_def hKP_def hP2_def; nia).
      rewrite hsq in hA_sq.
      generalize (E * (E + 5)) hA_sq; clear - hM hP_ge_4K2 hk0_def hy_def; intros; lia.
    + clear - hM hy_ge_P; lia.
    + clear - hy_le_E; lia.
    + rewrite hQR, <- hQ_def.
      clear - hQR_ge_2Q hQ_pos hkz_pos h2kz_le_6Q hma_def hkv_def; lia.
    + rewrite <- hQ_def.
      clear - hQ_pos hz_def hkv_def; lia.
    + rewrite <- hR_def.
      assert (h2kvR : 2 * (2 * kv + 5) * R = 2 * (12 * QR + KZR)) by (clear - hkvR; lia).
      rewrite h2kvR, hkv5.
      clear - hQR_ge_2Q hQR_ge_R hR_ge hKZR_ge h6QR_ge_KZR hkz_pos h2kz_le_6Q
              hy_le_E hr_def hma_def hm_rem2_def; lia.
    + rewrite <- hR_def, hkvR.
      clear - h6QR_ge_KZR hkz_pos hKZR_ge hkz_ge_E hm_rem2_def; lia.
    + rewrite hAnext_def, <- hR_def, hkvR.
      replace (4 * (12 * QR + KZR - 4) + 14) with (12 * (4 * QR) + 4 * KZR - 2)
        by (clear - hR_ge hQR_ge_R; lia).
      rewrite <- hQR.
      assert (hE_M' : E = 2 * M' - 3) by (clear - hk hE_def hM'_def; lia).
      assert (hr_split : r = (g - 1) + (M' - 1))
        by (clear - hM hk hK2_ge_3M hP_ge_4K2 hE_def hy_def hr_def hM'_def hg_def; lia).
      assert (h4R : 4 * KZR = 2 * k' * 2 ^ M').
      { assert (hpowM' : 2 ^ M' = 2 ^ (M' - 1) * 2).
        { replace M' with ((M' - 1) + 1) at 1 by (clear - hk hM'_def; lia). apply pow2_succ. }
        assert (hpowR : R = 2 ^ (g - 1) * 2 ^ (M' - 1)).
        { rewrite hR_def, hr_split, pow2_add. reflexivity. }
        rewrite hKZR_def, hpowR, hk'_def, hz_def, hpowM'.
        exact (four_mul_assoc (2 * kz - 1) (2 ^ (g - 1)) (2 ^ (M' - 1))). }
      rewrite hE_M', h4R. reflexivity.
  - unfold TowerInv.
    assert (hg_ge : M <= g - 1) by (clear - hM hK2_ge_3M hg_def; lia).
    assert (h2g_ge_M' : M' <= 2 ^ (g - 1)).
    { pose proof (pow2_mono hg_ge) as h1. rewrite h2M in h1.
      clear - hP_ge_16k hM'_def h1; lia. }
    assert (hz1_ge : 3 <= z - 1) by (clear - hk hP_pos hkz_ge_E hE_def hz_def; lia).
    assert (hk'_ge_3M' : 3 * M' <= k')
      by (generalize (z - 1) (2 ^ (g - 1)) hz1_ge h2g_ge_M' hk'_def; clear; intros; nia).
    assert (hk'_sq : 3 * M' <= k' * k')
      by (clear - hk hM'_def hk'_ge_3M'; nia).
    split; [clear - hM hP_lin hM'_def; lia |].
    split; [clear - hk hM'_def hk'_ge_3M'; lia |].
    split; [exact hk'_sq |].
    assert (hz_lt : z - 1 <= 2 ^ (2 * M - 1)).
    { replace (2 * M - 1) with ((2 * M - 3) + 2) by (clear - hM; lia).
      rewrite pow2_add, h2M3. change (2 ^ 2) with 4. clear - hkz_def hz_def; lia. }
    assert (hk'_le : k' <= 2 ^ (2 * K2 - 2)).
    { assert (h1 : k' <= 2 ^ (2 * M - 1) * 2 ^ (g - 1))
        by (generalize (z - 1) (2 ^ (2 * M - 1)) (2 ^ (g - 1)) hz_lt hk'_def; clear; intros; nia).
      rewrite <- pow2_add in h1.
      assert (hexp : (2 * M - 1) + (g - 1) <= 2 * K2 - 2)
        by (clear - hM hK2_ge_3M hg_def; lia).
      exact (N.le_trans _ _ _ h1 (pow2_mono hexp)). }
    assert (h4k'2 : 4 * (k' * k') <= 2 ^ (4 * K2 - 2)).
    { assert (h2 : 4 * (k' * k') <= 2 ^ 2 * (2 ^ (2 * K2 - 2) * 2 ^ (2 * K2 - 2)))
        by (change (2 ^ 2) with 4; generalize (2 ^ (2 * K2 - 2)) hk'_le; clear; intros; nia).
      rewrite <- !pow2_add in h2.
      replace (2 + ((2 * K2 - 2) + (2 * K2 - 2))) with (4 * K2 - 2) in h2
        by (clear - hM hK2_ge_3M; lia).
      exact h2. }
    assert (hexp_M' : 4 * K2 - 2 <= M' - 2) by (clear - hP_ge_4K2 hk hM'_def; lia).
    exact (N.le_trans _ _ _ h4k'2 (pow2_mono hexp_M')).
Qed.

Theorem tower_step (M k : N) (hinv : TowerInv M k) :
  exists M' k' : N, OrbitPlus next (cfg_Tower M k) (cfg_Tower M' k') /\ TowerInv M' k'.
Proof.
  destruct hinv as [hM [hk [h3M h4k2]]].
  unfold cfg_Tower.
  set (K2 := k * k).
  set (P := 2 ^ (M - 2)).
  set (KP := k * P).
  set (P2 := P * P).
  set (n := 2 * M - 3).
  set (k0 := 4 * P2 + 4 * KP + 2 * M - 2).
  set (kz := 4 * P2 - 4 * KP - 2 * M - 1).
  set (z := 2 * kz).
  set (E := 4 * P + 2 * k - 3).
  set (y := 2 * P - 2 * K2 + k + 4 * M - 1).
  set (Qv := 2 ^ (y - 1)).
  set (r := E - 1 - y).
  set (R := 2 ^ r).
  set (QR := Qv * R).
  set (KZR := (2 * kz - 1) * R).
  set (kv := 6 * Qv + kz - 3).
  set (ma := 24 * QR - 12 * Qv - kz + y + 3).
  set (m_rem2 := 12 * QR - KZR + kz + E).
  set (M' := 2 * P + k).
  set (g := 2 * K2 - 4 * M - 1).
  set (k' := (z - 1) * 2 ^ (g - 1)).
  set (a0 := 12 * 2 ^ (2 * M - 3) + 2 * k * 2 ^ M - 2).
  set (A_next := 12 * 2 ^ (2 * M' - 3) + 2 * k' * 2 ^ M' - 2).
  exists M', k'.
  exact (tower_step_core
    M k K2 P KP P2 n k0 kz z E y Qv r R QR KZR kv ma m_rem2 M' g k' a0 A_next
    hM hk h3M h4k2
    eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl
    eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl
    eq_refl eq_refl eq_refl).
Qed.

Theorem init_reaches_tower : c0 -[ tm ]->+ encode (cfg_Tower 128 9216).
Proof.
  exact (ptrans init_reaches_start (orbitPlus_sound_mirror start_reaches_tower)).
Qed.

Lemma nonhalt : ~ halts tm c0.
Proof.
  eapply multistep_nonhalt.
  - exact (progress_evstep tm _ _ init_reaches_tower).
  - apply (progress_nonhalt_cond tm (N * N) (128, 9216)
             (fun '(M, k) => encode (cfg_Tower M k))
             (fun '(M, k) => TowerInv M k)).
    + intros [M k] hinv.
      destruct (tower_step M k hinv) as [M' [k' [hstep hinv']]].
      exists (M', k').
      exact (conj (orbitPlus_sound_mirror hstep) hinv').
    + exact tower_inv_init.
Qed.
