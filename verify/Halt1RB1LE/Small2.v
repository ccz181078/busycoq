(** One small row reads at most three letters. *)
From Coq Require Import NArith ZArith Uint63 PArray List Bool Lia. Import ListNotations.
From Halt1RB1LE Require Import El RowPoly RowTree RowTreeOk RowStep RowRead RowOk Mach Words Rows Prog Rep Small.
Open Scope N_scope.
Lemma fo m a : a < 2 ^ (2 * m) -> Cg m a (low (a ^^ (a >> m)) m).
Proof. intros h. replace (low (a ^^ (a >> m)) m) with (fold a m). apply Cg_fold. unfold fold. bits. all: try (rewrite (pow_tb a (2 * m) (n + m) h) by lia); reflexivity || lia. Qed.
Lemma fo2 m a : Cg m (low a (2 * m)) (low (a ^^ (a >> m)) m).
Proof. replace (low (a ^^ (a >> m)) m) with (fold (low a (2 * m)) m). apply Cg_fold. unfold fold. bits. Qed.
Lemma q_ok P : let q := (P lxor (P >> 32))%uint63 in let q := (q lxor (q >> 16))%uint63 in let q := ((q lxor (q >> 8)) land 255)%uint63 in Cg 8 (nn P) (nn q) /\ nn q < 2 ^ 8.
Proof.
  cbv zeta. set (a := (P lxor (P >> 32))%uint63). set (b := (a lxor (a >> 16))%uint63). assert (e : nn ((b lxor (b >> 8)) land 255)%uint63 = low (nn b ^^ (nn b >> 8)) 8).
  { change (nn b >> 8) with (nn b >> nn 8). rewrite <- nn_shr, <- nn_xor. exact (nn_mask _ 8 eq_refl). } rewrite e. split; [|apply low_lt].
  assert (ea : nn a = nn P ^^ (nn P >> 32)) by (unfold a; rewrite nn_xor, nn_shr; reflexivity).
  assert (eb : nn b = nn a ^^ (nn a >> 16)) by (unfold b; rewrite nn_xor, nn_shr; reflexivity).
  apply Cg_trans with (low (nn b) 16); [|exact (fo2 8 _)]. rewrite eb. apply (Cg_half 8). change (2 * 8) with 16.
  apply Cg_trans with (low (nn a) 32); [|exact (fo2 16 _)]. rewrite ea. apply (Cg_half 16). change (2 * 16) with 32. apply fo. assert (h := nn_lt P). eapply lt_le. exact h. discriminate.
Qed.
Section S. Variable tab : array int. Hypothesis tabok : SpI 3 (u8 tab).
Lemma small_ok c n P l a : RS n P a -> nn n <= 47 -> nn c <= 8 -> nn l < 2 ^ nn c -> let '(sm o n' P') := small tab c n P l in
  nn o < 2 ^ nn c /\ nn n' <= nn n + nn c /\ exists a', RS n' P' a' /\ Rd a (text (lets (nn c) (nn l))) (text (lets (nn c) (nn o))) a'.
Proof.
  intros h hn hc hl. unfold small. destruct (eqb_nn n 0) as [e|e].
  - split. exact hl. split. change (nn 0) with 0. lia. exists []. split. apply RS00. rewrite (RS_0 _ _ _ h e). apply Rd_nil.
  - assert (q := q_ok P). cbv zeta in q |- *. set (Q := (_ land 255)%uint63) in *. destruct q as [q1 q2]. assert (k := tabok c Q n l hc q2 hl). destruct (u8 tab c Q n l) as [o A B E Z]. cbn [SpR] in k.
    change (2 ^ 3) with 8 in k. destruct k as [k1 k2 k3 k4 k5 k6]. destruct h as (_ & xs & g1 & g2 & ->). rewrite <- g1 in *. rewrite <- g2 in q1. destruct (k6 xs q1 eq_refl) as (r1 & r2 & r3). set (ys := snd _) in *.
    assert (p63 : 1000 < 2 ^ 63) by reflexivity. set (n' := (n + E - Z)%uint63). assert (en : nn n' = size ys) by (unfold n'; rewrite nn_sub; rewrite nn_add; lia).
    split. exact k1. split. lia. exists (cs ys). assert (hr := rows_rd (lets (nn c) (nn l)) xs). rewrite r1 in hr. split; [|exact hr]. split. lia. exists ys. split. symmetry. exact en. split; [|reflexivity].
    symmetry. apply div8_ok. exact hc. eapply lt_le. apply pol_lt. lia. assert (lp := pol_lt xs). rewrite g2 in lp, r3. rewrite !nn_xor, (nn_shl' P E (size xs)), (nn_shl' B n' (nn c)), en by (assumption || lia). symmetry. exact r3.
Qed.
End S.
