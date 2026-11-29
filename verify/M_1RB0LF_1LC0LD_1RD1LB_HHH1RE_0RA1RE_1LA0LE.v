(* 1RB0LF_1LC0LD_1RD1LB_---1RE_0RA1RE_1LA0LE (BB(6) holdout #56) never halts. *)

From BusyCoq Require Import Individual62.
From Coq Require Import Bool List Lists.Streams Lia ZifyNat ZifyN NArith PArith PeanoNat String.
From BusyCoq Require Import PR67Common.
Set Default Goal Selector "!".
Open Scope N_scope.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).

Definition tm := Eval compute in (TM_from_str "1RB0LF_1LC0LD_1RD1LB_---1RE_0RA1RE_1LA0LE").
Arguments tm _ : simpl never.

Definition start : State := stA 5 0 2.
Definition encode := encode_F.

Lemma init_to_E : c0 -[ tm ]->+ E_cfg 0 4.
Proof. unfold c0, tape0, E_cfg; run_plus. Qed.

Lemma init_reaches_start : c0 -[ tm ]->+ encode start.
Proof.
  exact (ptrans init_to_E (ptrans (step_E_b3_to_F 0 1) (step_F_b2_k0 2))).
Qed.

Lemma pow2_ge_four_mul (n : N) (hn : 6 <= n) : 4 * n + 16 <= 2 ^ n.
Proof.
  replace n with ((n - 6) + 6) by lia.
  generalize (n - 6); clear n hn; intros d.
  induction d as [| d ih] using N_ind_add1.
  - vm_compute; discriminate.
  - replace (d + 1 + 6) with ((d + 6) + 1) by lia.
    rewrite pow2_succ; lia.
Qed.

Lemma sq_add (a b : N) :
  (a + b) * (a + b) = a * a + 2 * (a * b) + b * b.
Proof. nia. Qed.

Lemma sq_sub (X Y : N) (h : Y <= X) :
  (X - Y) * (X - Y) + 2 * (X * Y) = X * X + Y * Y.
Proof.
  replace X with ((X - Y) + Y) by lia.
  generalize (X - Y); intros d; clear; nia.
Qed.

Lemma mul_coef (c1 c2 x y : N) :
  (c1 * x) * (c2 * y) = (c1 * c2) * (x * y).
Proof. nia. Qed.

Ltac N_decide := vm_compute; try reflexivity; discriminate.

Lemma era1 : OrbitPlus next start (cfg_D1 62 0 0).
Proof. apply (iterOpt_S_plus next 34). vm_compute. reflexivity. Qed.

Lemma era2 : OrbitPlus next (cfg_D1 62 0 0) (cfg_D1 120 0 0).
Proof.
  apply (era_y1_v1_ge_a1_step 62 3 4 50 2 20 28 120); N_decide.
Qed.

Lemma era3 : OrbitPlus next (cfg_D1 120 0 0) (cfg_D1 256 0 0).
Proof.
  apply (era_y1_v1_ge_a1_step 120 4 2 118 1 8 62 256); N_decide.
Qed.

Lemma era4 : OrbitPlus next (cfg_D1 256 0 0) (cfg_D1 516 0 0).
Proof.
  apply (era_mid_v1_ge_a1_step 256 5 7 236 3 2 39 127 516); N_decide.
Qed.

Lemma era5 : OrbitPlus next (cfg_D1 516 0 0) (cfg_D1 1016 0 0).
Proof.
  apply (era_mid_v1_ge_a1_step 516 6 10 486 4 2 87 252 1016); N_decide.
Qed.

Lemma era6 : OrbitPlus next (cfg_D1 1016 0 0) (cfg_D1 2108 0 0).
Proof.
  apply (era_mid_v1_ge_a1_step 1016 7 5 1008 2 3 4 525 2108); N_decide.
Qed.

Lemma era7 : OrbitPlus next (cfg_D1 2108 0 0) (cfg_D1 17222 0 0).
Proof.
  apply (era_mid_ge3_step 2108 8 40 1962 10 5 4979 1074 1 2826 17222); N_decide.
Qed.

Lemma era8 : OrbitPlus next (cfg_D1 17222 0 0) (cfg_D1 8534636888062 0 0).
Proof.
  apply (era_mid_ge3_step 17222 11 432 15514 39 6 3298534875196 7946 27 1164875669103 8534636888062); N_decide.
Qed.

Definition A10_gen (p0_exp s_exp : N) : N :=
  12 * 2 ^ (p0_exp + p0_exp + 1) + 2 * (522912268114 * 2 ^ s_exp) * 2 ^ (p0_exp + 2) - 2.

Lemma era9_core (p0_exp s_exp y91 r9 E9 y9 Q R QR kv ma m_rem2 A_next : N)
    (hp0 : p0_exp = 1438155) (hs : s_exp = 736251) (hy91 : y91 = 701901)
    (hr9 : r9 = s_exp + (p0_exp + 2))
    (hE9 : E9 = p0_exp + p0_exp + 1)
    (hy9 : y9 = y91 + 1)
    (hQ : Q = 2 ^ y91)
    (hR : R = 2 ^ r9)
    (hQR_def : QR = Q * R)
    (hkv : kv = 6 * Q + 130728067026)
    (hma : ma = 24 * QR - 12 * Q - 130727365124)
    (hm_rem2 : m_rem2 = 12 * QR - 261456134057 * R + 130730943340)
    (hAnext : A_next = A10_gen p0_exp s_exp) :
  OrbitPlus next (cfg_D1 8534636888062 0 0) (cfg_D1 A_next 0 0).
Proof.
  assert (hQR : 2 ^ E9 = 4 * QR).
  { assert (hsub : E9 = y91 + r9 + 2) by (clear - hp0 hs hy91 hr9 hE9; lia).
    rewrite hsub, !pow2_add, <- hQ, <- hR.
    change (2 ^ 2) with 4. clear - hQR_def; nia. }
  assert (hQ_ge : 261456134058 <= Q).
  { assert (h1 : 2 ^ 39 <= Q) by (rewrite hQ; apply pow2_mono; clear - hy91; lia).
    assert (h2 : 261456134058 <= 2 ^ 39) by N_decide.
    clear - h1 h2; lia. }
  assert (hR_ge : 2 <= R).
  { assert (h1 : 2 ^ 1 <= R) by (rewrite hR; apply pow2_mono; clear - hp0 hs hr9; lia).
    change (2 ^ 1) with 2 in h1; exact h1. }
  assert (hQR_ge : 2 * Q <= QR) by (clear - hQR_def hR_ge; nia).
  assert (h6QR_ge : 261456134057 * R <= 6 * QR) by (clear - hQR_def hQ_ge; nia).
  assert (hkv5 : 2 * kv + 5 = 12 * Q + 261456134057) by (clear - hkv; lia).
  assert (hkvR : (2 * kv + 5) * R = 12 * QR + 261456134057 * R) by (clear - hkv5 hQR_def; nia).
  apply (era_mid_ge3_step 8534636888062 39 2068295188520 261456134058 E9 y9
           ma kv r9 m_rem2 A_next).
  - N_decide.
  - N_decide.
  - N_decide.
  - clear - hp0 hE9; lia.
  - rewrite hE9, hp0, hy9, hy91. N_decide.
  - clear - hy91 hy9; lia.
  - clear - hp0 hy91 hE9 hy9; lia.
  - replace (y9 - 1) with y91 by (clear - hy9; lia).
    rewrite hQR, <- hQ.
    clear - hy91 hy9 hQ_ge hQR_ge hkv hma; lia.
  - replace (y9 - 1) with y91 by (clear - hy9; lia).
    rewrite <- hQ. clear - hkv; lia.
  - rewrite <- hR.
    assert (h2kvR : 2 * (2 * kv + 5) * R = 2 * (12 * QR + 261456134057 * R))
      by (clear - hkvR; lia).
    rewrite h2kvR, hkv5.
    clear - hp0 hs hr9 hQ_ge hR_ge hQR_ge h6QR_ge hma hm_rem2; lia.
  - rewrite <- hR, hkvR.
    clear - hp0 hs hr9 hR_ge h6QR_ge hm_rem2; lia.
  - rewrite hAnext; unfold A10_gen.
    rewrite <- hR, hkvR.
    assert (hE9_pow : 2 ^ (p0_exp + p0_exp + 1) = 4 * QR) by (rewrite <- hE9; exact hQR).
    assert (hpow_r9 : 2 ^ s_exp * 2 ^ (p0_exp + 2) = R)
      by (rewrite <- pow2_add, <- hr9; symmetry; exact hR).
    assert (hR_split : 2 * (522912268114 * 2 ^ s_exp) * 2 ^ (p0_exp + 2) = 4 * (261456134057 * R))
      by (clear - hpow_r9; nia).
    rewrite hE9_pow, hR_split.
    clear - hQ_ge hR_ge hQR_ge; lia.
Qed.

Lemma era9_gen (p0_exp s_exp y91 : N)
    (hp0 : p0_exp = 1438155) (hs : s_exp = 736251) (hy91 : y91 = 701901) :
  OrbitPlus next (cfg_D1 8534636888062 0 0) (cfg_D1 (A10_gen p0_exp s_exp) 0 0).
Proof.
  eapply era9_core; [exact hp0 | exact hs | exact hy91 | reflexivity ..].
Qed.

Definition A_SubTower (M K : N) : N :=
  12 * 2 ^ (2 * M - 3) + 4 * K - 2.

Definition cfg_SubTower (M K : N) : State :=
  cfg_D1 (A_SubTower M K) 0 0.

Definition SubTowerInv (M K : N) : Prop :=
  128 <= M /\ 2 <= K /\ 4 * K + 4 * M + 4 <= 2 ^ (M - 2).

Lemma era10_hy0_poly (P0 S D0 SD0 D02 P02 P0S X Y E : N)
    (hD02 : D02 = D0 * D0)
    (hSD0 : SD0 = S * D0)
    (hP0S : P0S = P0 * S)
    (hP02 : P02 = P0 * P0)
    (hS2 : S * S = 4 * (P0 * D0))
    (hX : X = 4 * P0 + 1045824536228 * S)
    (hY : Y = 546874480288255642233992 * D0)
    (hsub : Y + 3 <= X)
    (hE : E = X - (Y + 3)) :
  E * (E + 5) + 4 * P0 + 1143869499444786969588937946514124352 * SD0 + 1045824536228 * S + 6 =
    16 * P02 + 8366596289824 * P0S
    + 299071697190549708990652141928051192420480256064 * D02
    + 546874480288255642233992 * D0.
Proof.
  pose proof (sq_sub3_add2 (X - Y) ltac:(clear - hsub; lia)) as h1.
  replace ((X - Y) - 3) with E in h1 by (clear - hsub hE; lia).
  replace ((X - Y) + 2) with (E + 5) in h1 by (clear - hsub hE; lia).
  pose proof (sq_sub X Y ltac:(clear - hsub; lia)) as h2.
  assert (hXY : X * Y = 2187497921153022568935968 * (P0 * D0)
                        + 571934749722393484794468973257062176 * SD0).
  { rewrite hX, hY, N.mul_add_distr_r,
            (mul_coef 4 546874480288255642233992 P0 D0),
            (mul_coef 1045824536228 546874480288255642233992 S D0), <- hSD0.
    clear; lia. }
  assert (hXX : X * X = 16 * P02 + 8366596289824 * P0S
                        + 1093748960576511284467984 * (4 * (P0 * D0))).
  { rewrite hX, (sq_add (4 * P0) (1045824536228 * S)),
            (mul_coef 4 4 P0 P0), (mul_coef 4 1045824536228 P0 S),
            (mul_coef 1045824536228 1045824536228 S S),
            <- hP02, <- hP0S, hS2.
    clear; lia. }
  assert (hYY : Y * Y = 299071697190549708990652141928051192420480256064 * D02).
  { rewrite hY, (mul_coef 546874480288255642233992 546874480288255642233992 D0 D0), <- hD02.
    clear; lia. }
  rewrite hXY, hXX, hYY in h2.
  set (sqXY := (X - Y) * (X - Y)) in h1, h2; clearbody sqXY.
  set (EE5 := E * (E + 5)) in h1 |- *; clearbody EE5.
  set (P0D0 := P0 * D0) in h2; clearbody P0D0.
  clear - hX hY hsub hE h1 h2; lia.
Qed.

Lemma era10_step_core
    (a0 n D0 D02 S SD0 P0 P0S P02 k0 kz z E y Q r R QR KZR kv ma m_rem2 M11 A_next : N)
    (hD0 : 522912268115 <= D0)
    (hD02 : D0 <= D02)
    (hS : 522912268115 * D0 <= S)
    (hSD0 : 522912268115 * D02 <= SD0)
    (hSD0_S : S <= SD0)
    (hP0 : 571934749722393484794468973257062177 * SD0 <= P0)
    (hP0S : P0 <= P0S)
    (hP02 : 522912268115 * P0S <= P02)
    (hn : n = 2876311)
    (h2n : 2 ^ n = 2 * P02)
    (hA_def : a0 = 12 * (2 * P02) + 4183298144912 * P0S - 2)
    (hk0_def : k0 = 4 * P02 + 2091649072456 * P0S + 2876312)
    (hkz_def : kz = 4 * P02 - 2091649072456 * P0S - 2876315)
    (hz_def : z = 2 * kz)
    (hE_def : E = 4 * P0 + 1045824536228 * S - (546874480288255642233992 * D0 + 3))
    (hy_def : y = 2 * P0 + 571934749722393484794468973257062176 * SD0
      - 149535848595274854495326070964025596210240128032 * D02
      + 522912268114 * S - 273437240144127821116996 * D0 + 5752627)
    (hy_le_E : y + 1 <= E)
    (hy0_poly : E * (E + 5) + 4 * P0 + 1143869499444786969588937946514124352 * SD0
      + 1045824536228 * S + 6 =
      16 * P02 + 8366596289824 * P0S
      + 299071697190549708990652141928051192420480256064 * D02
      + 546874480288255642233992 * D0)
    (hQ_def : 2 ^ (y - 1) = Q)
    (hR_def : 2 ^ r = R)
    (hE_pow : 2 ^ E = 4 * QR)
    (hQ_ge : 16 * P02 <= Q)
    (_hR_ge : 2 * r + 6 <= R)
    (hQR_ge : 2 * Q <= QR)
    (hKZR_ge : 2 * kz - 1 <= KZR)
    (h6QR_ge : KZR <= 6 * QR)
    (hr_def : r = E - 1 - y)
    (hkv_def : kv = 6 * Q + kz - 3)
    (hma_def : ma = 24 * QR - 12 * Q - kz + y + 3)
    (hm_rem2_def : m_rem2 = 12 * QR - KZR + kz + E)
    (hkvR : (2 * kv + 5) * R = 12 * QR + KZR)
    (_hM11_def : M11 = 2 * P0 + 522912268114 * S - 273437240144127821116996 * D0)
    (hAnext_def : A_next = 12 * (4 * QR) + 4 * KZR - 2) :
  OrbitPlus next (cfg_D1 a0 0 0) (cfg_D1 A_next 0 0).
Proof.
  assert (hkz_ge : 3 <= kz) by (clear - hD0 hS hSD0_S hP0 hP0S hP02 hkz_def; lia).
  assert (hkz_le_Q : kz <= Q) by (clear - hkz_def hQ_ge; lia).
  assert (hE_le_2kz : E + 4 <= 2 * kz) by (clear - hD0 hS hSD0_S hP0 hP0S hP02 hkz_def hE_def; lia).
  assert (hkv5 : 2 * kv + 5 = 12 * Q + (2 * kz - 1)) by (clear - hkz_ge hkv_def; lia).
  apply (era_mid_ge3_step a0 n k0 z E y ma kv r m_rem2 A_next).
  - rewrite h2n. clear - hD0 hS hSD0_S hP0 hP0S hP02 hn hA_def hk0_def; lia.
  - clear - hk0_def; lia.
  - rewrite h2n. clear - hD0 hS hSD0_S hP0 hP0S hP02 hk0_def hkz_def hz_def; lia.
  - clear - hy_le_E; lia.
  - set (EE5 := E * (E + 5)) in hy0_poly |- *; clearbody EE5.
    clear - hD0 hD02 hS hSD0 hSD0_S hP0 hk0_def hy_def hy0_poly; lia.
  - clear - hD0 hD02 hS hSD0 hSD0_S hP0 hy_def; lia.
  - clear - hy_le_E; lia.
  - rewrite hE_pow, hQ_def.
    clear - hkz_ge hkz_le_Q hy_le_E hQ_ge hQR_ge hkv_def hma_def; lia.
  - rewrite hQ_def. clear - hkz_ge hz_def hkv_def; lia.
  - rewrite hR_def.
    assert (h2kvR : 2 * (2 * kv + 5) * R = 2 * (12 * QR + KZR)) by (clear - hkvR; lia).
    rewrite h2kvR, hkv5.
    clear - hkz_ge hkz_le_Q hE_le_2kz hy_le_E hQ_ge hQR_ge hKZR_ge h6QR_ge hr_def hma_def hm_rem2_def; lia.
  - rewrite hR_def, hkvR.
    clear - hkz_ge hE_le_2kz hKZR_ge h6QR_ge hm_rem2_def; lia.
  - rewrite hR_def, hkvR.
    clear - hkz_ge hQ_ge hQR_ge hKZR_ge hAnext_def; lia.
Qed.

Lemma era10_full_core
    (p0_exp s_exp d_exp D0 D02 S SD0 P0 P0S P02 Q R QR k0 kz z E y r KZR kv ma m_rem2 M11 : N)
    (hp0 : p0_exp = 1438155) (hs : s_exp = 736251) (hd : d_exp = 34345)
    (hD0_def : D0 = 2 ^ d_exp)
    (hD02_def : D02 = D0 * D0)
    (hS_def : S = 2 ^ s_exp)
    (hSD0_def : SD0 = S * D0)
    (hP0_def : P0 = 2 ^ p0_exp)
    (hP0S_def : P0S = P0 * S)
    (hP02_def : P02 = P0 * P0)
    (hk0_def : k0 = 4 * P02 + 2091649072456 * P0S + 2876312)
    (hkz_def : kz = 4 * P02 - 2091649072456 * P0S - 2876315)
    (hz_def : z = 2 * kz)
    (hE_def : E = 4 * P0 + 1045824536228 * S - (546874480288255642233992 * D0 + 3))
    (hy_def : y = 2 * P0 + 571934749722393484794468973257062176 * SD0
      - 149535848595274854495326070964025596210240128032 * D02
      + 522912268114 * S - 273437240144127821116996 * D0 + 5752627)
    (hQ_def : Q = 2 ^ (y - 1))
    (hr_def : r = E - 1 - y)
    (hR_def : R = 2 ^ r)
    (hQR_def : QR = Q * R)
    (hKZR_def : KZR = (2 * kz - 1) * R)
    (hkv_def : kv = 6 * Q + kz - 3)
    (hma_def : ma = 24 * QR - 12 * Q - kz + y + 3)
    (hm_rem2_def : m_rem2 = 12 * QR - KZR + kz + E)
    (hM11_def : M11 = 2 * P0 + 522912268114 * S - 273437240144127821116996 * D0) :
  OrbitPlus next (cfg_D1 (A10_gen p0_exp s_exp) 0 0) (cfg_SubTower M11 KZR)
  /\ SubTowerInv M11 KZR.
Proof.
  assert (h2_40 : 522912268115 <= 2 ^ 40) by N_decide.
  assert (h2_120 : 571934749722393484794468973257062177 <= 2 ^ 120) by N_decide.
  assert (hD0 : 522912268115 <= D0).
  { assert (h1 : 2 ^ 40 <= D0) by (rewrite hD0_def; apply pow2_mono; clear - hd; lia).
    clear - h2_40 h1; lia. }
  assert (hD02 : D0 <= D02) by (clear - hD0 hD02_def; nia).
  assert (hS : 522912268115 * D0 <= S).
  { assert (h1 : 2 ^ (40 + d_exp) <= S)
      by (rewrite hS_def; apply pow2_mono; clear - hs hd; lia).
    rewrite pow2_add, <- hD0_def in h1. clear - h1 h2_40; nia. }
  assert (hSD0 : 522912268115 * D02 <= SD0) by (clear - hSD0_def hD02_def hS; nia).
  assert (hSD0_S : S <= SD0) by (clear - hSD0_def hD0; nia).
  assert (hP0 : 571934749722393484794468973257062177 * SD0 <= P0).
  { assert (h1 : 2 ^ (120 + (s_exp + d_exp)) <= P0)
      by (rewrite hP0_def; apply pow2_mono; clear - hp0 hs hd; lia).
    rewrite !pow2_add, <- hS_def, <- hD0_def in h1.
    clear - h1 hSD0_def h2_120; nia. }
  assert (hP0S : P0 <= P0S) by (clear - hP0S_def hD0 hS; nia).
  assert (hP02 : 522912268115 * P0S <= P02) by (clear - hP02_def hP0S_def hP0 hSD0_S; nia).
  assert (hS2 : S * S = 4 * (P0 * D0)).
  { rewrite hS_def, hP0_def, hD0_def, <- !pow2_add.
    change 4 with (2 ^ 2); rewrite <- pow2_add.
    f_equal. clear - hp0 hs hd; lia. }
  assert (h2n : 2 ^ (p0_exp + p0_exp + 1) = 2 * P02).
  { rewrite !pow2_add, <- hP0_def; change (2 ^ 1) with 2.
    clear - hP02_def; nia. }
  assert (h2k2M : 2 * (522912268114 * 2 ^ s_exp) * 2 ^ (p0_exp + 2) = 4183298144912 * P0S).
  { rewrite pow2_add, <- hS_def, <- hP0_def; change (2 ^ 2) with 4.
    clear - hP0S_def; nia. }
  assert (hA_eq : A10_gen p0_exp s_exp = 12 * (2 * P02) + 4183298144912 * P0S - 2).
  { unfold A10_gen; rewrite h2n, h2k2M; reflexivity. }
  assert (hy_le_E : y + 1 <= E) by (clear - hD0 hD02 hS hSD0 hSD0_S hP0 hE_def hy_def; lia).
  assert (hy_pos : 2 <= y) by (clear - hD0 hD02 hS hSD0 hSD0_S hP0 hy_def; lia).
  assert (hE_pow : 2 ^ E = 4 * QR).
  { assert (hsub : E = (y - 1) + r + 2) by (clear - hy_le_E hy_pos hr_def; lia).
    rewrite hsub, !pow2_add, <- hQ_def, <- hR_def; change (2 ^ 2) with 4.
    clear - hQR_def; nia. }
  assert (hQ_ge : 16 * P02 <= Q).
  { assert (hy_exp : p0_exp + p0_exp + 4 <= y - 1)
      by (clear - hp0 hD0 hD02 hS hSD0 hSD0_S hP0 hy_def; lia).
    pose proof (pow2_mono hy_exp) as hmono.
    rewrite !pow2_add, <- hP0_def, <- hQ_def in hmono; change (2 ^ 4) with 16 in hmono.
    clear - hmono hP02_def; nia. }
  assert (hr_ge5 : 5 <= r)
    by (clear - hD0 hD02 hS hSD0 hSD0_S hP0 hE_def hy_def hr_def; lia).
  assert (hR_ge : 2 * r + 6 <= R).
  { rewrite hR_def; exact (pow2_ge_two_mul r hr_ge5). }
  assert (hQR_ge : 2 * Q <= QR) by (clear - hQR_def hR_ge; nia).
  assert (hkz_ge : 3 <= kz) by (clear - hD0 hS hSD0_S hP0 hP0S hP02 hkz_def; lia).
  assert (hkz_le_Q : kz <= Q) by (clear - hkz_def hQ_ge; lia).
  assert (hKZR_ge : 2 * kz - 1 <= KZR) by (clear - hKZR_def hR_ge; nia).
  assert (h6QR_ge : KZR <= 6 * QR)
    by (clear - hkz_le_Q hQR_def hKZR_def hkz_ge; nia).
  assert (hkv5 : 2 * kv + 5 = 12 * Q + (2 * kz - 1)) by (clear - hkz_ge hkv_def; lia).
  assert (hkvR : (2 * kv + 5) * R = 12 * QR + KZR)
    by (clear - hkv5 hQR_def hKZR_def; nia).
  assert (hAnext_eq : A_SubTower M11 KZR = 12 * (4 * QR) + 4 * KZR - 2).
  { unfold A_SubTower.
    replace (2 * M11 - 3) with E by (clear - hD0 hS hSD0_S hP0 hE_def hM11_def; lia).
    rewrite hE_pow; reflexivity. }
  pose proof (era10_hy0_poly P0 S D0 SD0 D02 P02 P0S
                (4 * P0 + 1045824536228 * S) (546874480288255642233992 * D0) E
                hD02_def hSD0_def hP0S_def hP02_def hS2 eq_refl eq_refl
                ltac:(clear - hD0 hS hSD0_S hP0; lia) hE_def) as hy0_poly.
  split.
  - unfold cfg_SubTower.
    exact (era10_step_core
             (A10_gen p0_exp s_exp) (p0_exp + p0_exp + 1)
             D0 D02 S SD0 P0 P0S P02 k0 kz z E y Q r R QR KZR kv ma m_rem2 M11
             (A_SubTower M11 KZR)
             hD0 hD02 hS hSD0 hSD0_S hP0 hP0S hP02
             ltac:(clear - hp0; lia) h2n hA_eq hk0_def hkz_def hz_def hE_def hy_def hy_le_E hy0_poly
             (eq_sym hQ_def) (eq_sym hR_def) hE_pow hQ_ge hR_ge hQR_ge hKZR_ge h6QR_ge
             hr_def hkv_def hma_def hm_rem2_def hkvR hM11_def hAnext_eq).
  - assert (hM11_ge : 128 <= M11) by (clear - hD0 hS hSD0_S hP0 hM11_def; lia).
    assert (hKZR_ge2 : 2 <= KZR) by (clear - hkz_ge hKZR_ge; lia).
    split; [exact hM11_ge | split; [exact hKZR_ge2 |]].
    assert (hpow_kz : 2 ^ (p0_exp + p0_exp + 3) = 8 * P02).
    { rewrite !pow2_add, <- hP0_def; change (2 ^ 3) with 8; clear - hP02_def; nia. }
    assert (hkz_le : 2 * kz - 1 <= 2 ^ (p0_exp + p0_exp + 3)).
    { rewrite hpow_kz; clear - hkz_def hkz_ge; lia. }
    assert (h4K11_le : 4 * KZR <= 2 ^ (M11 - 3)).
    { assert (h2 : 4 * KZR <= 2 ^ (2 + (p0_exp + p0_exp + 3) + r)).
      { do 2 rewrite pow2_add. rewrite <- hR_def; change (2 ^ 2) with 4.
        clear - hKZR_def hkz_le; nia. }
      assert (hexp : 2 + (p0_exp + p0_exp + 3) + r <= M11 - 3)
        by (clear - hp0 hD0 hD02 hS hSD0 hSD0_S hP0 hE_def hy_def hr_def hM11_def; lia).
      exact (N.le_trans _ _ _ h2 (pow2_mono hexp)). }
    assert (h4M11_le : 4 * M11 + 4 <= 2 ^ (M11 - 3)).
    { pose proof (pow2_ge_four_mul (M11 - 3) ltac:(clear - hM11_ge; lia)) as h1.
      clear - hM11_ge h1; lia. }
    assert (hpow_succ : 2 ^ (M11 - 2) = 2 ^ (M11 - 3) * 2).
    { replace (M11 - 2) with ((M11 - 3) + 1) by (clear - hM11_ge; lia).
      exact (pow2_succ (M11 - 3)). }
    clear - h4K11_le h4M11_le hpow_succ; lia.
Qed.

Lemma era10_gen (p0_exp s_exp d_exp : N)
    (hp0 : p0_exp = 1438155) (hs : s_exp = 736251) (hd : d_exp = 34345) :
  exists M11 K11,
    OrbitPlus next (cfg_D1 (A10_gen p0_exp s_exp) 0 0) (cfg_SubTower M11 K11)
    /\ SubTowerInv M11 K11.
Proof.
  eexists _, _.
  eapply era10_full_core; [exact hp0 | exact hs | exact hd | reflexivity ..].
Qed.

Lemma sub_tower_step_core
    (M K P P2 n k0 kz z E y Q r R QR KZR kv ma m_rem2 M' K' a0 A_next : N)
    (hM : 128 <= M) (hK : 2 <= K) (hP_bound : 4 * K + 4 * M + 4 <= 2 ^ (M - 2))
    (hP_def : P = 2 ^ (M - 2))
    (hP2_def : P2 = P * P)
    (hn_def : n = 2 * M - 3)
    (hk0_def : k0 = 4 * P2 + 2 * K + 2 * M - 2)
    (hkz_def : kz = 4 * P2 - 2 * K - 2 * M - 1)
    (hz_def : z = 2 * kz)
    (hE_def : E = 4 * P - 3)
    (hy_def : y = 2 * P + 4 * K + 4 * M - 1)
    (hQ_def : Q = 2 ^ (y - 1))
    (hr_def : r = E - 1 - y)
    (hR_def : R = 2 ^ r)
    (hQR_def : QR = Q * R)
    (hKZR_def : KZR = (2 * kz - 1) * R)
    (hkv_def : kv = 6 * Q + kz - 3)
    (hma_def : ma = 24 * QR - 12 * Q - kz + y + 3)
    (hm_rem2_def : m_rem2 = 12 * QR - KZR + kz + E)
    (hM'_def : M' = 2 * P)
    (hK'_def : K' = KZR)
    (hA_def : a0 = A_SubTower M K)
    (hAnext_def : A_next = A_SubTower M' K') :
  OrbitPlus next (cfg_D1 a0 0 0) (cfg_D1 A_next 0 0) /\ SubTowerInv M' K'.
Proof.
  assert (hP_ge : 4 * K + 4 * M + 4 <= P) by (rewrite hP_def; exact hP_bound).
  assert (hP2_ge_16P : 16 * P <= P2) by (clear - hM hK hP_ge hP2_def; nia).
  assert (h2M3 : 2 ^ (2 * M - 3) = 2 * P2).
  { assert (hsub : 2 * M - 3 = (M - 2) + (M - 2) + 1) by (clear - hM; lia).
    rewrite hsub, !pow2_add, <- hP_def; change (2 ^ 1) with 2.
    clear - hP2_def; nia. }
  assert (hy_le_E : y + 1 <= E) by (clear - hM hK hP_ge hE_def hy_def; lia).
  assert (hy_pos : 2 <= y) by (clear - hM hK hP_ge hy_def; lia).
  assert (hQR : 2 ^ E = 4 * QR).
  { assert (hsub : E = (y - 1) + r + 2) by (clear - hy_le_E hy_pos hr_def; lia).
    rewrite hsub, !pow2_add, <- hQ_def, <- hR_def; change (2 ^ 2) with 4.
    clear - hQR_def; nia. }
  assert (hQ_ge_16P2 : 16 * P2 <= Q).
  { assert (hy_exp : (M - 2) + (M - 2) + 4 <= y - 1)
      by (clear - hM hK hP_ge hy_def; lia).
    pose proof (pow2_mono hy_exp) as hmono.
    rewrite !pow2_add, <- hP_def, <- hQ_def in hmono; change (2 ^ 4) with 16 in hmono.
    clear - hmono hP2_def; nia. }
  assert (hr_ge5 : 5 <= r) by (clear - hM hK hP_ge hE_def hy_def hr_def; lia).
  assert (hR_ge : 2 * r + 6 <= R) by (rewrite hR_def; exact (pow2_ge_two_mul r hr_ge5)).
  assert (hQR_ge_2Q : 2 * Q <= QR) by (clear - hQR_def hR_ge; nia).
  assert (hkz_ge : 3 <= kz) by (clear - hM hK hP_ge hP2_ge_16P hkz_def; lia).
  assert (hkz_le_Q : kz <= Q) by (clear - hkz_def hQ_ge_16P2; lia).
  assert (hE_le_2kz : E + 4 <= 2 * kz) by (clear - hM hK hP_ge hP2_ge_16P hkz_def hE_def; lia).
  assert (hKZR_ge : 2 * kz - 1 <= KZR) by (clear - hKZR_def hR_ge; nia).
  assert (h6QR_ge_KZR : KZR <= 6 * QR)
    by (clear - hkz_le_Q hkz_ge hQR_def hKZR_def; nia).
  assert (hkv5 : 2 * kv + 5 = 12 * Q + (2 * kz - 1)) by (clear - hkz_ge hkv_def; lia).
  assert (hkvR : (2 * kv + 5) * R = 12 * QR + KZR)
    by (clear - hkv5 hQR_def hKZR_def; nia).
  split.
  - apply (era_mid_ge3_step a0 n k0 z E y ma kv r m_rem2 A_next).
    + rewrite hA_def; unfold A_SubTower.
      rewrite hn_def, h2M3.
      clear - hM hK hP_ge hP2_ge_16P hk0_def; lia.
    + clear - hM hK hk0_def; lia.
    + rewrite hn_def, h2M3.
      clear - hM hK hP_ge hP2_ge_16P hk0_def hkz_def hz_def; lia.
    + clear - hy_le_E; lia.
    + pose proof (sq_sub3_add2 (4 * P) ltac:(clear - hM hK hP_ge; lia)) as hA_sq.
      replace (4 * P - 3) with E in hA_sq by exact hE_def.
      replace (4 * P + 2) with (E + 5) in hA_sq by (clear - hM hK hP_ge hE_def; lia).
      rewrite (mul_coef 4 4 P P), <- hP2_def in hA_sq.
      set (EE5 := E * (E + 5)) in hA_sq |- *; clearbody EE5.
      clear - hM hK hP_ge hk0_def hy_def hA_sq; lia.
    + exact hy_pos.
    + clear - hy_le_E; lia.
    + rewrite hQR, <- hQ_def.
      clear - hkz_ge hkz_le_Q hy_pos hQ_ge_16P2 hQR_ge_2Q hkv_def hma_def; lia.
    + rewrite <- hQ_def. clear - hkz_ge hz_def hkv_def; lia.
    + rewrite <- hR_def.
      assert (h2kvR : 2 * (2 * kv + 5) * R = 2 * (12 * QR + KZR)) by (clear - hkvR; lia).
      rewrite h2kvR, hkv5.
      clear - hkz_ge hkz_le_Q hE_le_2kz hy_le_E hQ_ge_16P2 hQR_ge_2Q hKZR_ge h6QR_ge_KZR hr_def hma_def hm_rem2_def; lia.
    + rewrite <- hR_def, hkvR.
      clear - hkz_ge hE_le_2kz hKZR_ge h6QR_ge_KZR hm_rem2_def; lia.
    + rewrite hAnext_def; unfold A_SubTower.
      rewrite <- hR_def, hkvR, hK'_def.
      replace (4 * (12 * QR + KZR - 4) + 14) with (12 * (4 * QR) + 4 * KZR - 2)
        by (clear - hkz_ge hKZR_ge; lia).
      rewrite <- hQR.
      replace E with (2 * M' - 3) by (clear - hM hK hP_ge hE_def hM'_def; lia).
      reflexivity.
  - assert (hM'_ge : 128 <= M') by (clear - hM hK hP_ge hM'_def; lia).
    assert (hK'_ge : 2 <= K') by (clear - hkz_ge hKZR_ge hK'_def; lia).
    split; [exact hM'_ge | split; [exact hK'_ge |]].
    assert (hkz_le : 2 * kz - 1 <= 2 ^ (2 * M - 1)).
    { assert (hsub : 2 * M - 1 = (M - 2) + (M - 2) + 3) by (clear - hM; lia).
      rewrite hsub, !pow2_add, <- hP_def; change (2 ^ 3) with 8.
      assert (h8P2 : (P * P) * 8 = 8 * P2) by (clear - hP2_def; nia).
      rewrite h8P2. clear - hkz_def hkz_ge; lia. }
    assert (h4K'_le : 4 * K' <= 2 ^ (M' - 3)).
    { assert (h2 : 4 * K' <= 2 ^ (2 + (2 * M - 1) + r)).
      { do 2 rewrite pow2_add. rewrite <- hR_def; change (2 ^ 2) with 4.
        clear - hK'_def hKZR_def hkz_le; nia. }
      assert (hexp : 2 + (2 * M - 1) + r <= M' - 3)
        by (clear - hM hK hP_ge hE_def hy_def hr_def hM'_def; lia).
      exact (N.le_trans _ _ _ h2 (pow2_mono hexp)). }
    assert (h4M'_le : 4 * M' + 4 <= 2 ^ (M' - 3)).
    { pose proof (pow2_ge_four_mul (M' - 3) ltac:(clear - hM'_ge; lia)) as h1.
      clear - hM'_ge h1; lia. }
    assert (hpow_succ : 2 ^ (M' - 2) = 2 ^ (M' - 3) * 2).
    { replace (M' - 2) with ((M' - 3) + 1) by (clear - hM'_ge; lia).
      exact (pow2_succ (M' - 3)). }
    clear - h4K'_le h4M'_le hpow_succ; lia.
Qed.

Lemma sub_tower_step (M K : N) (hinv : SubTowerInv M K) :
  exists M' K',
    OrbitPlus next (cfg_SubTower M K) (cfg_SubTower M' K') /\ SubTowerInv M' K'.
Proof.
  destruct hinv as [hM [hK hP_bound]].
  unfold cfg_SubTower.
  eexists _, _.
  eapply sub_tower_step_core;
    [exact hM | exact hK | exact hP_bound | reflexivity ..].
Qed.

Lemma start_reaches_sub_tower :
  exists M11 K11,
    OrbitPlus next start (cfg_SubTower M11 K11) /\ SubTowerInv M11 K11.
Proof.
  pose proof (oplus_trans era1 era2) as h12.
  pose proof (oplus_trans h12 era3) as h3.
  pose proof (oplus_trans h3 era4) as h4.
  pose proof (oplus_trans h4 era5) as h5.
  pose proof (oplus_trans h5 era6) as h6.
  pose proof (oplus_trans h6 era7) as h7.
  pose proof (oplus_trans h7 era8) as h8.
  pose proof (era9_gen 1438155 736251 701901 eq_refl eq_refl eq_refl) as h9.
  pose proof (oplus_trans h8 h9) as h89.
  destruct (era10_gen 1438155 736251 34345 eq_refl eq_refl eq_refl) as [M11 [K11 [h10 hinv11]]].
  exists M11, K11.
  exact (conj (oplus_trans h89 h10) hinv11).
Qed.

Definition InSubTowerSystem (cfg : Q * tape) : Prop :=
  exists M K : N, cfg = encode (cfg_SubTower M K) /\ SubTowerInv M K.

Lemma nonhalt : ~ halts tm c0.
Proof.
  destruct start_reaches_sub_tower as [M11 [K11 [hreach hinv]]].
  eapply multistep_nonhalt.
  - apply progress_evstep.
    exact (ptrans init_reaches_start (orbitPlus_sound hreach)).
  - eapply (progress_nonhalt tm InSubTowerSystem).
    + intros cfg [M [K [-> hMK]]].
      destruct (sub_tower_step M K hMK) as [M' [K' [hstep hMK']]].
      exists (encode (cfg_SubTower M' K')).
      split.
      * exists M', K'. exact (conj eq_refl hMK').
      * exact (orbitPlus_sound hstep).
    + exists M11, K11. exact (conj eq_refl hinv).
Qed.
