(* A shared counter proof for PRs #131 and #141 (fractal-geometry-explorer). *)
From BusyCoq Require Import Individual62 BinaryCounter_v2 SimplTape ES_v2.
Require Import ZifyNat Lia PeanoNat String.

Module SOC23Pairs.
Open Scope sym.
Definition tm_a := Eval compute in (TM_from_str "1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_0RB---").
Definition tm_b := Eval compute in (TM_from_str "1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_1RC---").
Definition tm_c := Eval compute in (TM_from_str "1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0RB---").
Definition tm_d := Eval compute in (TM_from_str "1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RC---").
(* Within each pair only F0 differs. Across pairs only the left return head
   and the seed matter to the common counter model. *)
Inductive Table := SOC0 | SOC1 | F030 | F031.
Definition machine i := match i with SOC0 => tm_a | SOC1 => tm_b | F030 => tm_c | F031 => tm_d end.
Definition left_q i := match i with SOC0 | SOC1 => A | _ => D end.
Definition left_word i : list Sym := match i with SOC0 | SOC1 => [1;1] | _ => [0;1] end.
Notation ld0 := <[1;0].
Notation ld1 := <[1;1].
Notation ldh := (0inf <* <[1]).
Notation rd0 := [0;0;0].
Notation rd1 := [1;0;0].
Notation "c -[ b ]=> c'" := (c -[machine b]->+ c') (at level 40).
Notation "l <|[ b ] r" := (l <{{left_q b}} left_word b *> r) (at level 30).
Notation "l |> r" := (l <* [0;1] {{B}}> r) (at level 30).
Ltac arith := repeat rewrite Nat.pow_add_r in *; cbn [Nat.pow] in *; nia.

Lemma raw_LInc b : forall l r n,
    l <* ld0 <* ld1^^n <|[b] r -[b]=> l <* ld1 <* ld0^^n <* [0;1] {{B}}> r.
Proof. intros; destruct b; es. Qed.

Lemma raw_RInc b : forall l r n,
    l <* [0;1] {{B}}> rd1^^n *> [0] *> r -[b]=> l <|[b] rd0^^n *> [1] *> r.
Proof. intros; destruct b; es. Qed.

Lemma raw_LOv b : forall r n,
    ldh <* ld1^^n <|[b] r -[b]=> ldh <* ld0^^n <* [0;1] {{B}}> [1] *> r.
Proof. intros; destruct b; es. Qed.

Lemma raw_R1 b : forall l r n,
    l <* [0;1] {{B}}> rd1^^(n*2) *> [1;1;0;0] *> r -[b]=>
    l <* ld1 <* ld0^^(n*3) <* [0;1] {{B}}> [1;0] *> r.
Proof. intros; destruct b; es. Qed.

Lemma raw_R2 b : forall l r n,
    l <* [0;1] {{B}}> rd1^^(n*2+1) *> [1;1;0;0] *> r -[b]=>
    l <* ld1 <* ld0^^(n*3+2) <* [0;1] {{B}}> [0] *> r.
Proof. intros; destruct b; es. Qed.

Lemma raw_R3 b : forall l r n,
    l <* [0;1] {{B}}> rd1^^(n*2) *> [1;0;1;0;0;0;0;0] *> r -[b]=>
    l <* ld1 <* ld0^^(n*3+2) <* [0;1] {{B}}> [0;0] *> r.
Proof. intros; destruct b; es. Qed.

Lemma raw_R4 b : forall l r n t,
    l <* [0;1] {{B}}> rd1^^(n*2) *> [1;0;1;0;0;1;0;0] *> rd1^^t *> [0] *> r -[b]=>
    l <* ld1 <* ld0^^(n*3+1) <* [0;1] {{B}}> [1;0;0;0] *> rd0^^t *> [1] *> r.
Proof. intros; destruct b; es. Qed.

Lemma raw_R5 b : forall l r n,
    l <* [0;1] {{B}}> rd1^^(n*2+1) *> [1;0;1;0;0] *> r -[b]=>
    l <* ld0 <* ld1^^(n*3+3) <* [0;1] {{B}}> r.
Proof. intros; destruct b; es. Qed.

Section Rules.
Variable b : Table.
Notation "c -->* c'" := (c -[machine b]->* c') (at level 40).
Notation "c -->+ c'" := (c -[machine b]->+ c') (at level 40).

Definition LC len n := BinDec ld0 ld1 len n ldh.
Definition RC n := BinInc rd1 n.
Definition RS pad len n m := BinDec2 [0] [1] [0;0] len n (pad *> rd1 *> RC m).
Definition RS0 := RS [].
Definition RS1 := RS [0].
Ltac follow_rule H := intros; epose proof H as HX; cbn [Str_app] in *;
  repeat rewrite <-(const_unfold _ 0) in *; follow10 HX;
  repeat (simpl_rotate || simpl_tape); finish.
Ltac solve_rule H := intros; unfold LC,RS0,RS1,RS,RC;
  rw_Bin; try solve[solve_pow2_lt]; follow_rule H.

Lemma LC_Inc len n r: 1+n<2^len -> LC len (1+n) <|[b] r -->+ LC len n |> r.
Proof. intros; apply LBinDec_spec; try lia; follow_rule (raw_LInc b). Qed.
Lemma RC_Inc n l: l |> RC n -->+ l <|[b] RC (1+n).
Proof. apply RBinInc_spec; follow_rule (raw_RInc b). Qed.
Lemma RS_Inc pad len n m l: 1+n<2^(len+1) -> l |> RS pad len (1+n) m -->+ l <|[b] RS pad len n m.
Proof. intros; apply RBinDec2_spec; try lia; follow_rule (raw_RInc b). Qed.
Lemma LC_Ov len m i:
  LC len 0 <|[b] RC ((m*2+1)*2^i) -->+ LC len (2^len-1) |> RS0 i ((2^i-1)*2) m.
Proof. solve_rule (raw_LOv b). Qed.
Lemma RS0_Ov_0 len k a i m: k<2^len ->
  LC len k |> RS0 (a*2) 0 ((m*2+1)*2^i) -->+
  LC (len+1+a*3) ((k*2+1)*2^(a*3)-1) |> RS1 i ((2^i-1)*2) m.
Proof. solve_rule (raw_R1 b). Qed.
Lemma RS0_Ov_0_blank len k a: k<2^len ->
  LC len k |> RS0 (a*2) 0 0 -->+ LC (len+1+a*3) ((k*2+1)*2^(a*3)-1) |> RC 1.
Proof. epose proof ((raw_R1 b) _ 0inf a) as H; solve_rule H. Qed.
Lemma RS0_Ov_1 len k a i m: k<2^len ->
  LC len k |> RS0 (a*2+1) 0 ((m*2+1)*2^i) -->+
  LC (len+1+(a*3+2)) ((k*2+1)*2^(a*3+2)-1) |> RS0 i ((2^i-1)*2+1) m.
Proof. solve_rule (raw_R2 b). Qed.
Lemma RS0_Ov_1_blank len k a: k<2^len ->
  LC len k |> RS0 (a*2+1) 0 0 -->+ LC (len+1+(a*3+2)) ((k*2+1)*2^(a*3+2)-1) |> RC 0.
Proof. epose proof ((raw_R2 b) _ 0inf a) as H; solve_rule H. Qed.
Lemma RS1_Ov_0_even len k a i m: k<2^len ->
  LC len k |> RS1 (a*2) 0 ((m*2+1)*2^i*2) -->+
  LC (len+1+(a*3+2)) ((k*2+1)*2^(a*3+2)-1) |> RS1 i ((2^i-1)*2+1) m.
Proof. solve_rule (raw_R3 b). Qed.
Lemma RS1_Ov_0_blank len k a: k<2^len ->
  LC len k |> RS1 (a*2) 0 0 -->+ LC (len+1+(a*3+2)) ((k*2+1)*2^(a*3+2)-1) |> RC 0.
Proof. epose proof ((raw_R3 b) _ 0inf a) as H; solve_rule H. Qed.
Lemma RS1_Ov_0_odd len k a i m: k<2^len ->
  LC len k |> RS1 (a*2) 0 ((m*2+1)*2^(i+1)-1) -->+
  LC (len+1+(a*3+1)) ((k*2+1)*2^(a*3+1)-1) |> RS0 (i+1) ((2^(i+1)-1)*2) m.
Proof.
  intros; unfold LC,RS0,RS1,RS,RC; rw_Bin; try solve[solve_pow2_lt].
  replace (i+1) with (S i) by lia. cbn [lpow]. rewrite Str_app_assoc.
  unfold BinaryCounter.d0; cbn [length List.repeat].
  follow_rule (raw_R4 b).
Qed.
Lemma RS1_Ov_1 len k a m: k<2^len ->
  LC len k |> RS1 (a*2+1) 0 m -->+
  LC (len+1+(a*3+3)) ((k*2+1)*2^(a*3+3)) |> RC m.
Proof. solve_rule (raw_R5 b). Qed.
End Rules.

(* At a left return the right counter is ordinary; at a shifted right
   return the extra one-cell pad selects the second overflow phase. *)
Inductive Config := cfgL (len k n:nat) | cfgS (pad:bool) (len k h n m:nat).
Notation cfgS0 := (cfgS false).
Notation cfgS1 := (cfgS true).
Definition to_config b x := match x with
| cfgL len k n => LC len k <|[b] RC n
| cfgS p len k h n m => LC len k |> RS (if p then [0] else []) h n m
end.
Close Scope sym.
Definition P x := match x with
| cfgL len k n => 1<=len /\ k<2^len /\ 2<=k+n<2^len*2
| cfgS _ len k h n m => 1<=len /\ n+m<=k<2^len /\ n<2^(h+1)
end.
(* The only configurations without a proved successor. *)
(* Factor a positive integer into an odd part and a power of two. *)
Lemma split_pos n : 0<n -> exists m i, n=(m*2+1)*2^i.
Proof.
  induction n as [n IH] using strong_induction; intro Hn.
  destruct (Nat.Even_or_Odd n) as [[a Ha]|[a Ha]].
  - destruct (IH a ltac:(lia) ltac:(lia)) as (m&i&Hi).
    exists m, (S i). rewrite Nat.pow_succ_r', Ha, Hi. lia.
  - exists a, 0. cbn. lia.
Qed.

Lemma append_bounds len k s: k<2^len ->
  k*2<=(k*2+1)*2^s-1<2^(len+1+s) /\
  (k*2+1)*2^s-1+k*2+2<2^(len+1+s)*2.
Proof. intros; arith. Qed.

Definition corner x := match x with
| cfgL len 0 n => n = 2^len
| _ => False
end.
Ltac split_pos_as n x i :=
  destruct (split_pos n ltac:(lia)) as (x&i&?).
Ltac forward y run :=
  right; exists y; split; [cbn [P]|intro b; cbn [to_config]; run].
Ltac forward_L len k m run :=
  forward (cfgL len k (S m)) ltac:(eapply progress_trans; [run|apply RC_Inc]).

(* At every nonterminal anchor the four machines reach the same next anchor. *)
Lemma common_step x : P x ->
  corner x \/ exists y, P y /\ forall b, to_config b x -[machine b]->+ to_config b y.
Proof.
  destruct x as [len [|k] m|p len k h [|n] m]; cbn [P]; intro H.
  - destruct (Nat.eq_dec m (2^len)) as [E|E]; [now left|].
    split_pos_as m x i. subst m.
    forward (cfgS0 len (2^len-1) i ((2^i-1)*2) x) ltac:(apply LC_Ov).
    pose proof (split_bound_v3 x i len ltac:(lia) E). arith.
  - forward_L len k m ltac:(apply LC_Inc; lia). lia.
  - destruct p.
    + destruct (Nat.Even_or_Odd h) as [[a Ha]|[a Ha]].
      * replace h with (a*2) in * by lia.
        destruct (Nat.eq_dec m 0) as [->|Hm].
        -- forward_L (len+1+(a*3+2)) ((k*2+1)*2^(a*3+2)-1) 0 ltac:(apply RS1_Ov_0_blank; lia).
          pose proof (append_bounds len k (a*3+2) ltac:(lia)); arith.
        -- destruct (Nat.Even_or_Odd m) as [[c Hc]|[c Hc]].
          ++ split_pos_as c x i.
             replace m with ((x*2+1)*2^i*2) by lia.
              forward (cfgS1 (len+1+(a*3+2)) ((k*2+1)*2^(a*3+2)-1) i ((2^i-1)*2+1) x) ltac:(apply RS1_Ov_0_even; lia).
             pose proof (append_bounds len k (a*3+2) ltac:(lia)).
             pose proof (split_bound_v2 x i); arith.
          ++ split_pos_as (c+1) x i.
             replace m with ((x*2+1)*2^(i+1)-1) by arith.
              forward (cfgS0 (len+1+(a*3+1)) ((k*2+1)*2^(a*3+1)-1) (i+1) ((2^(i+1)-1)*2) x) ltac:(apply RS1_Ov_0_odd; lia).
             pose proof (append_bounds len k (a*3+1) ltac:(lia)).
             pose proof (split_bound_v2 x (i+1)); arith.
      * replace h with (a*2+1) in * by lia.
        forward_L (len+1+(a*3+3)) ((k*2+1)*2^(a*3+3)) m ltac:(apply RS1_Ov_1; lia).
        pose proof (append_bounds len k (a*3+3) ltac:(lia)); arith.
    + destruct (Nat.Even_or_Odd h) as [[a Ha]|[a Ha]].
      * replace h with (a*2) in * by lia.
        destruct (Nat.eq_dec m 0) as [->|Hm].
        -- forward_L (len+1+a*3) ((k*2+1)*2^(a*3)-1) 1 ltac:(apply RS0_Ov_0_blank; lia).
          pose proof (append_bounds len k (a*3) ltac:(lia)); lia.
        -- split_pos_as m x i. subst m.
          forward (cfgS1 (len+1+a*3) ((k*2+1)*2^(a*3)-1) i ((2^i-1)*2) x) ltac:(apply RS0_Ov_0; lia).
          pose proof (append_bounds len k (a*3) ltac:(lia)).
          pose proof (split_bound_v2 x i); arith.
      * replace h with (a*2+1) in * by lia.
        destruct (Nat.eq_dec m 0) as [->|Hm].
        -- forward_L (len+1+(a*3+2)) ((k*2+1)*2^(a*3+2)-1) 0 ltac:(apply RS0_Ov_1_blank; lia).
          pose proof (append_bounds len k (a*3+2) ltac:(lia)); arith.
        -- split_pos_as m x i. subst m.
          forward (cfgS0 (len+1+(a*3+2)) ((k*2+1)*2^(a*3+2)-1) i ((2^i-1)*2+1) x) ltac:(apply RS0_Ov_1; lia).
          pose proof (append_bounds len k (a*3+2) ltac:(lia)).
          pose proof (split_bound_v2 x i); arith.
  - destruct k as [|k]; [lia|].
    forward (cfgS p len k h n m)
      ltac:(eapply progress_evstep_trans; [apply RS_Inc; lia|apply progress_evstep, LC_Inc; lia]).
    lia.
Qed.

Open Scope sym.
Section Corner.
Variable b : Table.
Notation "c -->* c'" := (c -[machine b]->* c') (at level 40).
Notation "c -->+ c'" := (c -[machine b]->+ c') (at level 40).

Lemma E1 l r : l |> [1;1] *> r -->+ (l <* [0;1]) |> r.
Proof. destruct b; es. Qed.
Lemma Hend n m :
  halts (machine b) ((ldh <* ld0 <* ld1^^n) |> rd1^^m *> [1;0;1;1] *> 0inf).
Proof. destruct b; esx. Qed.

(* Subtract j from both counters without underflowing either. *)
Lemma drain len bound (rt : nat -> side)
  (dec : forall i l, 1+i < bound -> l |> rt (1+i) -->+ l <|[b] rt i) j :
  forall k n, j<=k -> j<=n -> k<2^len -> n<bound ->
    LC len k |> rt n -->* LC len (k-j) |> rt (n-j).
Proof.
  induction j as [|j IH]; intros k n Hk Hn K N.
  - rewrite !Nat.sub_0_r. apply evstep_refl.
  - destruct k as [|k], n as [|n]; try lia.
    eapply evstep_trans; [|apply IH; lia].
    apply progress_evstep. eapply progress_trans; [apply dec|apply LC_Inc]; lia.
Qed.
Lemma drain_RS h len j k n : j<=k -> j<=n -> k<2^len -> n<2^(h+1) ->
  LC len k |> RS0 h n 0 -->* LC len (k-j) |> RS0 h (n-j) 0.
Proof. apply (drain len (2^(h+1)) (fun n => RS0 h n 0)); intros; now apply RS_Inc. Qed.

Definition count_tail (c:sym) := [c;0;1;1] *> 0inf.
Definition RD len v r := BinDec rd0 rd1 len v r.
Lemma RD_Inc len n l r: 1+n<2^len -> l |> RD len (1+n) r -->+ l <|[b] RD len n r.
Proof.
  intros H. unfold RD. apply RBinDec_spec; [|lia].
  intros l' r' n'. exact (raw_RInc b l' ([0;0] *> r') n').
Qed.
Lemma drain_RD h len r j k n : j<=k -> j<=n -> k<2^len -> n<2^h ->
  LC len k |> RD h n r -->* LC len (k-j) |> RD h (n-j) r.
Proof. apply (drain len (2^h) (fun n => RD h n r)); intros; now apply RD_Inc. Qed.

(* Full countdown and a carry into the marker cost exactly 2^h left units. *)
Lemma marker_carry h len k : 2^h<=k<2^len ->
  LC len k |> RD h (2^h-1) (count_tail 0) -->*
  LC len (k-2^h) |> RD h (2^h-1) (count_tail 1).
Proof.
  intros H. eapply evstep_trans; [apply (drain_RD h len _ (2^h-1)); arith|].
  rewrite Nat.sub_diag. replace (k-(2^h-1)) with (1+(k-2^h)) by arith.
  unfold RD, count_tail. rewrite BinDec_O, BinDec_full.
  apply progress_evstep. eapply progress_trans.
  - apply (raw_RInc b _ ([0;1;1] *> 0inf) h).
  - apply LC_Inc; arith.
Qed.

(* The second left overflow re-aligns the shifted right digits. *)
Lemma shifted_full l :
  RS0 (S l) ((2^l-1)*2) 0 = [1] *> RD l (2^l-1) (count_tail 0).
Proof.
  unfold RS0, RS. rewrite BinDec2_mul2. cbn [Str_app].
  replace (S l) with (1+l) by lia.
  replace (2^l-1) with ((0+1)*2^l-1) at 1 by lia.
  rewrite BinDec_mulpow2sub1' by arith. rewrite BinDec_O.
  unfold RC, RD, count_tail. rewrite BinInc_O, BinDec_full.
  cbn. do 2 rewrite <-(const_unfold _ 0). reflexivity.
Qed.

Theorem corner_halts len : 1 <= len -> halts (machine b) (to_config b (cfgL len 0 (2^len))).
Proof.
  intros Hlen. destruct len as [|l]; [lia|]. cbn [to_config].
  eapply halts_evstep; [|apply progress_evstep; replace (2^S l) with ((0*2+1)*2^(S l)) by lia; apply LC_Ov].
  eapply halts_evstep; [|apply (drain_RS (S l) (S l) (2^S l-1)); arith].
  rewrite Nat.sub_diag.
  replace ((2^S l-1)*2-(2^S l-1)) with (1+((2^l-1)*2)) by arith.
  eapply halts_evstep; [|apply progress_evstep, RS_Inc; arith].
  rewrite shifted_full.
  eapply halts_evstep; [|apply progress_evstep; unfold LC; rewrite BinDec_O; apply raw_LOv].
  eapply halts_evstep; [|apply progress_evstep, E1].
  replace (ld0 *> ld0^^S l *> ldh) with (LC (S (S l)) (2^S (S l)-1))
    by (unfold LC; rewrite BinDec_full; reflexivity).
  eapply halts_evstep; [|apply marker_carry; arith].
  eapply halts_evstep; [|apply (drain_RD l (S (S l)) _ (2^l-1)); arith].
  rewrite Nat.sub_diag. replace (2^S (S l)-1-2^l-(2^l-1)) with (2^S l) by arith.
  unfold RD, LC; rewrite BinDec_O.
  replace (S (S l)) with (1+S l) by lia. replace (2^S l) with (1*2^S l) by lia.
  rewrite BinDec_mulpow2 by arith.
  change (BinDec ld0 ld1 1 1 ldh) with (BinDec ld0 ld1 1 (2^1-1) ldh).
  rewrite BinDec_full. exact (Hend (S l) l).
Qed.
End Corner.

(* The two starts are reached after 37 and 35 original steps, respectively. *)
Definition init i :=
  match i with SOC0 | SOC1 => cfgL 2 3 2 | _ => cfgL 1 1 2 end.
Lemma seed b : c0 -[machine b]->* to_config b (init b).
Proof. destruct b; cbn [init to_config LC RC left_q left_word]; esx. Qed.


Lemma agreement b b' x : P x -> halts (machine b) (to_config b x) ->
  halts (machine b') (to_config b' x).
Proof.
  intros HP [t Ht]. revert x HP Ht.
  induction t as [t IH] using strong_induction; intros x HP Ht.
  destruct (common_step x HP) as [HC|(y&Hy&Hr)].
  - destruct x as [len [|k] n|p len k h n m];
      cbn [corner P] in *; try contradiction.
    subst n. exact (corner_halts b' len (proj1 HP)).
  - destruct (progress_multistep _ _ _ (Hr b)) as [n Hn].
    pose proof (within_halt _ _ _ _ _ Ht Hn) as Hle.
    eapply halts_evstep; [|apply progress_evstep, Hr].
    eapply IH; [|exact Hy|eapply preceeds_halt; eassumption]. lia.
Qed.

Lemma from_seed b b' : init b = init b' -> halts (machine b) c0 -> halts (machine b') c0.
Proof.
  rewrite (halts_evstep_iff _ _ _ (seed b)), (halts_evstep_iff _ _ _ (seed b')).
  intros <-. apply agreement. destruct b; cbn; lia.
Qed.
Theorem eqv_141 : halts tm_a c0 <-> halts tm_b c0.
Proof. split; [apply (from_seed SOC0 SOC1)|apply (from_seed SOC1 SOC0)]; reflexivity. Qed.
Theorem eqv_131 : halts tm_c c0 <-> halts tm_d c0.
Proof. split; [apply (from_seed F030 F031)|apply (from_seed F031 F030)]; reflexivity. Qed.
End SOC23Pairs.

Print Assumptions SOC23Pairs.eqv_141.
Print Assumptions SOC23Pairs.eqv_131.
