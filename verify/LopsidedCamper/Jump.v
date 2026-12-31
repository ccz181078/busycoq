From Coq Require Import ZArith Lia Uint63 PArray.
From BusyCoq.LopsidedCamper Require Import Rules273 Fast Affine Headers Word.
Local Open Scope array_scope.
Local Open Scope Z_scope.
Local Notation U := Uint63.to_Z.

Definition gain h x v :=
  (((h land 2)-1)*(v<<13)+((h>>28)-16384)*x)%uint63.
Definition skip h x v :=
  (wid h*x-(1024<<bits) <=? gain h x v-(512<<bits))%uint63.
Definition quot h x v := PrimInt63.divs (gain h x v) (wid h).
Definition hit (t:array int) h x v :=
  t.[(off h+(gain h x v-quot h x v*wid h))%uint63].
Definition nx t h x v := (x+(hit t h x v land 63))%uint63.
Definition nv t h x v := (((quot h x v<<7)+hit t h x v)>>6)%uint63.

Lemma div_margin w g x :
  1 <= w <= 2187 -> 8388608 <= g < w*x-8388608 ->
  8388608/w <= g/w /\ 8388608/w <= x-g/w.
Proof.
  intros W G. split; [apply Z.div_le_mono; lia|].
  pose proof (Z.mul_div_le g w ltac:(lia)).
  pose proof (Z.mul_div_le 8388608 w ltac:(lia)).
  apply Z.mul_le_mono_pos_l with (p:=w); lia.
Qed.

Local Opaque check verify coord iter.
Lemma jump_ok p t i s x v : verify p t = true ->
  coord s (U x) (U v) -> 33554432 <= U x -> U x+42 < 562949953421312 ->
  let h := p.[i] in skip h x v = false ->
  exists s', iter 7 s = Some s' /\
    coord s' (U (nx t h x v)) (U (nv t h x v)) /\
    U (nx t h x v) <= U x+42.
Proof.
  intros OK C X Y h T.
  destruct (verify_ok p t OK i) as [W [S H]]. fold h in W,S,H.
  pose proof (limits _ _ _ C) as V.
  set (g:=sign h*(U v*8192)+bias h*U x).
  assert (R : rep (gain h x v) g).
  { unfold gain, g, sign, bias. apply plus; [apply times; [wrap|apply shift]|wrap]. }
  assert (G : (U (wid h)-16384)*U x <= g <= 16384*U x).
  { unfold g. destruct S as [[-> [B B']]|[-> [B B']]];
      apply Z.mul_le_mono_nonneg_r with (p:=U x) in B, B'; lia. }
  destruct (guard _ _ _ _ _ ltac:(split; [exact X|lia]) W G
     (times _ _ _ _ (rep_eq _ _ eq_refl) (rep_eq _ _ eq_refl)) R T) as [I F].
  apply exact_u in R; [|lia].
  set (j:=quot h x v).
  assert (Q : U j=g/U (wid h)) by (unfold j, quot; rewrite div_small, R; lia).
  destruct (div_margin _ _ _ W I) as [A B]. rewrite <- Q in A,B.
  set (m:=g mod U (wid h)).
  assert (M:0 <= m < U (wid h)) by (apply Z.mod_pos_bound; lia).
  assert (E : g = U (wid h)*U j + m) by (rewrite Q; apply Z.div_mod; lia).
  specialize (H m M). unfold row in H.
  assert (L : entry t h m = hit t h x v).
  { unfold entry, hit. fold j.
    assert (Z : U (gain h x v-j*wid h)%uint63 = g-U j*U (wid h)) by fit.
    replace m with (U (gain h x v-j*wid h)%uint63) by lia.
    rewrite of_to_Z. reflexivity. }
  rewrite L in H.
  assert (P : coord s (U j+(U x-U j)+0) (U v)) by (replace (U j+(U x-U j)+0) with (U x) by lia; exact C).
  assert (D : den 7*U v = 2*sign h*(U (wid h)-bias h)*U j+
    2*sign h*(0-bias h)*(U x-U j)+2*sign h*m).
  { change (den 7) with 16384. unfold g in E. destruct S as [[R1 _]|[R1 _]]; rewrite R1 in E |- *; clear -E; lia. }
  destruct (check_sound _ _ _ _ _ A B _ _ _ _ _ _ H P D) as (s'&z&O&U'&B'&K).
  set (f:=hit t h x v) in *.
  replace (U j+(U x-U j)+U (f land 63)%uint63) with (U x+U (f land 63)%uint63) in U' by lia.
  pose proof (bound (f land 63)%uint63).
  assert (D' : U (nx t h x v) = U x+U (f land 63)%uint63) by (unfold nx; fit).
  exists s'. rewrite D'. split; [exact O|]. split; [|lia].
  pose proof (limits _ _ _ U').
  unfold nv. fold f j. rewrite (unpack j f z ltac:(lia) ltac:(lia) K). exact U'.
Qed.
