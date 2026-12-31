From BusyCoq Require Import Individual62.
(* 8002 = 1RB1RE_0RC---_1RD0RD_1LE0LF_1RA0LD_1LC1RB : exact reduction to an abstract machine
   (not a non-halting proof).  The abstract machine works on run-length configurations
   (L, q, R) and mirrors an external run-length simulator: one abstract step applies the
   first matching macro rule (FE AW AC II IC IA IB J0e J0z J0o I1J I1o I1e HI I1W CI C0 HC C3 CJ ER
   BM BB BI B2 B1 BJ B2g1), otherwise one ordinary TM step.  Main results:
     reduction        : halts tm c0 <-> iter_halts astep INIT
     reduction_orbit  : halts tm c0 <-> exists n, orbit n = None
   where None (HALT) is produced only by HC, HI or a raw halting TM step.
   The same holds for 95029 = 1RB0RB_1LC0LF_1RD0LB_1RE1RC_0RA---_1LA1RE, which is 8002 with
   renamed states (reduction95029, reduction95029_orbit). *)
Require Import Lia.
Require Import ZArith.
Require Import String.

Definition tm := Eval compute in (TM_from_str "1RB1RE_0RC---_1RD0RD_1LE0LF_1RA0LD_1LC1RB").

Notation "c --> c'" := (c -[ tm ]-> c')   (at level 40).
Notation "c -->* c'" := (c -[ tm ]->* c') (at level 40).
Notation "c -->+ c'" := (c -[ tm ]->+ c') (at level 40).

Open Scope list.

(* ---------- helpers ---------- *)

Lemma pow2 (w: list Sym) k (X: Stream Sym): w^^(2*k) *> X = (w++w)^^k *> X.
Proof.
  induction k; [reflexivity|].
  replace (2*S k) with (S (S (2*k))) by lia.
  cbn[lpow]. rewrite !Str_app_assoc, IHk. reflexivity.
Qed.

Lemma rot11 n (X: Stream Sym): [1;1]^^n *> 1 >> X = 1 >> [1;1]^^n *> X.
Proof. symmetry. apply lpow_shift21e. Qed.

Lemma lpow_plus (w: list Sym) a b (X: Stream Sym): w^^(a+b) *> X = w^^a *> w^^b *> X.
Proof. rewrite lpow_add, Str_app_assoc. reflexivity. Qed.

Lemma lpow_Sr (w: list Sym) a (X: Stream Sym): w^^(S a) *> X = w^^a *> w *> X.
Proof. cbn[lpow]. rewrite Str_app_assoc, lpow_shift'. reflexivity. Qed.

Lemma rot01 m (X: Stream Sym): 0 >> [1;0]^^m *> X = [0;1]^^m *> 0 >> X.
Proof. induction m; [reflexivity|]. cbn[lpow]. rewrite !Str_app_assoc. cbn. rewrite IHm. reflexivity. Qed.

Lemma sh4 k (r: Stream Sym): [1;0;1;0]^^k *> 1>>0>>1>>0>> r = 1>>0>>1>>0>> [1;0;1;0]^^k *> r.
Proof. change (1>>0>>1>>0>>r) with ([1;0;1;0] *> r). rewrite lpow_shift'. reflexivity. Qed.

Lemma prog_eq c1 c2 c1' c2': c1' -->+ c2' -> c1 = c1' -> c2 = c2' -> c1 -->+ c2.
Proof. intros H -> ->. exact H. Qed.

(* symbolic execution: es3 rotates [1;1] blocks, esN/esS also apply shift rules *)
Ltac es3 := repeat (rewrite lpow_add || rewrite Str_app_assoc); repeat rewrite pow2;
  es; repeat (rewrite ?rot11; er); try finish.
Ltac exec_shift := execute; lazymatch goal with
  | |- _ -[ _ ]->* _ => use_shift_rule | |- _ -[ _ ]->+ _ => use_shift_rule end.
Ltac esN := intros; unfold_config; st; repeat exec_shift.
Ltac esS := repeat (rewrite lpow_add || rewrite Str_app_assoc); repeat rewrite pow2;
  intros; unfold_config; st; repeat (simpl_rotate; exec_shift).

(* a head in state q, facing u, that steps left over one w (writing w') sweeps over w^^m *)
Lemma sweep q u w w': (forall l r, l <* w {{q}}> u *> r -->+ l {{q}}> u *> w' *> r) ->
  forall m l r, l <* w^^m {{q}}> u *> r -->* l {{q}}> u *> w'^^m *> r.
Proof.
  intros H m. induction m; intros l r; [finish|].
  cbn[lpow]. rewrite !Str_app_assoc. follow100 H. follow IHm. rewrite lpow_shift'. finish.
Qed.

Lemma sweep1 q u w w': (forall l r, l <* w {{q}}> u *> r -->+ l {{q}}> u *> w' *> r) ->
  forall m l r, l <* w^^(S m) {{q}}> u *> r -->+ l {{q}}> u *> w'^^(S m) *> r.
Proof.
  intros H m l r. cbn[lpow]. rewrite !Str_app_assoc. follow10 H.
  follow (sweep q u w w' H). rewrite lpow_shift'. finish.
Qed.

(* ---------- macro rules (l, r, R arbitrary) ---------- *)

(* FE : F on 0 eats the 1s to its left, 3 steps each *)
Lemma FE1 l r: l <* [1] {{F}}> [0] *> r -->+ l {{F}}> [0] *> [0] *> r.
Proof. execute. Qed.

(* AW : F> 0000 eats (0101) blocks to its left, 14 steps each *)
Lemma AW_c m l r: [0;1]^^(2*(S m)) *> l {{F}}> [0;0;0;0] *> r -->+ l {{F}}> [0]^^4 *> [1;0]^^(2*(S m)) *> r.
Proof. rewrite !pow2. apply (sweep1 F [0;0;0;0] [0;1;0;1] [1;0;1;0]). execute. Qed.

Lemma AC_c c l r: [0;0;0] *> l {{F}}> [0;0;0] *> [1;0]^^c *> r -->+ l {{E}}> [0;1]^^3 *> [1;0]^^c *> r.
Proof. es3. Qed.

(* II : the inner counter loop *)
Lemma II1_c n i r l R: [1]^^(S (S n)) *> l {{F}}> [1;0] *> [0;1]^^i *> [1;0]^^(S (S r)) *> R -->+ [1]^^n *> l {{F}}> [1;0] *> [0;1]^^(i+3) *> [1;0]^^r *> R.
Proof. es3. Qed.

Lemma II_c m: forall n i r l R, [1]^^(n+2*(S m)) *> l {{F}}> [1;0] *> [0;1]^^i *> [1;0]^^(r+2*(S m)) *> R -->+ [1]^^n *> l {{F}}> [1;0] *> [0;1]^^(i+3*(S m)) *> [1;0]^^r *> R.
Proof.
  induction m; intros n i r l R.
  - replace (n+2*1) with (S (S n)) by lia. replace (r+2*1) with (S (S r)) by lia.
    replace (i+3*1) with (i+3) by lia. apply II1_c.
  - replace (n+2*S (S m)) with (S (S (n+2*S m))) by lia.
    replace (r+2*S (S m)) with (S (S (r+2*S m))) by lia.
    replace (i+3*S (S m)) with (i+3+3*S m) by lia.
    follow11 II1_c. apply IHm.
Qed.

Lemma IC_c i r l R: [0;0] *> l {{F}}> [1;0] *> [0;1]^^i *> [1;0]^^(S (S r)) *> R -->+ l {{E}}> [0;1]^^(S (i+3)) *> [1;0]^^r *> R.
Proof. es3. Qed.
Lemma IA_c i r l R: [1]^^1 *> l {{F}}> [1;0] *> [0;1]^^i *> [1;0]^^(S (S r)) *> R -->+ l <{{F}} [0;0] *> [1;0]^^(i+2) *> [1]^^1 *> [1;0]^^r *> R.
Proof. es3. Qed.
Lemma IB_c n i l r: [1]^^n *> l {{F}}> [1;0] *> [0;1]^^i *> [1;0]^^0 *> [0] *> r -->+ [1;0]^^(S i) *> [1]^^(S n) *> l {{D}}> r.
Proof. es3. Qed.
Lemma J0e_c n k l r: [1]^^(S n) *> l {{F}}> [1;0] *> [0;1]^^(2*k) *> [1;0]^^0 *> [1;1;0] *> r -->+ [1]^^n *> l {{F}}> [1;0] *> [0;1]^^(S (S (2*k))) *> [1;0]^^0 *> r.
Proof. replace (S n) with (n+1) by lia. replace (S (S (2*k))) with (2*k+2) by lia. es3. Qed.
Lemma J0z_c k l r: [1]^^0 *> l {{F}}> [1;0] *> [0;1]^^(2*k) *> [1;0]^^0 *> [1;1;0] *> r -->+ l <{{F}} [0;0] *> [1;0]^^(S (2*k)) *> [1]^^1 *> r.
Proof. replace (S (2*k)) with (2*k+1) by lia. es3. Qed.

(* J0o / I1e : a first phase (any l), then FE over the 1s *)
Lemma J0p0 l n r: l <* [1]^^n {{F}}> [1;0] *> [0;1] *> [1;1;0] *> r -->+ l <* [1]^^n <* [1] {{F}}> [0;0;0;1;0;1] *> r.
Proof. esS. Qed.
Lemma J0pS l n k r: l <* [1]^^n {{F}}> [1;0] *> [0;1;0;1] *> [0;1;0;1]^^k *> [0;1] *> [1;1;0] *> r -->+ l <* [1]^^n <* [1] {{F}}> [0;0;0;1;0;1] *> [0;1;0;1]^^k *> [0;1;0;1] *> r.
Proof. esN. Qed.
Lemma I1p0 l n r: l <* [1]^^n {{F}}> [1;0] *> [1;0] *> [0]^^8 *> r -->+ l <* [1]^^n <* [1] {{F}}> [0;0;0;1;0;1;0;1;0;1;0] *> r.
Proof. esS. Qed.
Lemma I1pS l n k r: l <* [1]^^n {{F}}> [1;0] *> [0;1;0;1] *> [0;1;0;1]^^k *> [1;0] *> [0]^^8 *> r -->+ l <* [1]^^n <* [1] {{F}}> [0;0;0;1;0;1] *> [0;1;0;1]^^k *> [0;1;0;1;0;1;0;1;0] *> r.
Proof. esN. Qed.

Ltac FEs n := eapply evstep_trans; [apply (sweep F [0] [1] [0] FE1 (S n))|]; apply evstep_refl'.

Lemma J0o_c n k r: [1]^^n *> const 0 {{F}}> [1;0] *> [0;1]^^(2*k+1) *> [1;0]^^0 *> [1;1;0] *> r -->+ const 0 {{F}}> [0;0;0] *> [0]^^(S n) *> [1;0]^^(2*k+1) *> [1]^^1 *> r.
Proof.
  destruct k as [|k].
  - follow10 (J0p0 (const 0) n r). FEs n. cbn. rewrite !lpow_shift1. reflexivity.
  - replace (2*S k+1) with (2*(S k)+1) by lia. rewrite lpow_plus, pow2. cbn[app lpow].
    follow10 (J0pS (const 0) n k r). FEs n.
    replace (S (S (2*k))) with (2*k+2) by lia. rewrite lpow_plus, pow2. cbn.
    rewrite !lpow_shift1, (lpow_rotate [1;0;1] 0). reflexivity.
Qed.

Lemma I1e_c n k r: [1]^^n *> const 0 {{F}}> [1;0] *> [0;1]^^(2*k) *> [1;0]^^1 *> [0;0;0;0;0;0;0;0] *> r -->+ const 0 {{F}}> [0;0;0] *> [0]^^(S n) *> [1;0]^^(2*k+4) *> r.
Proof.
  destruct k as [|k].
  - follow10 (I1p0 (const 0) n r). FEs n. cbn. rewrite !lpow_shift1. reflexivity.
  - rewrite pow2. cbn[app lpow].
    follow10 (I1pS (const 0) n k r). FEs n.
    replace (2*S k+4) with (2*(3+k)) by lia. rewrite pow2, lpow_plus. cbn.
    rewrite !lpow_shift1, (lpow_rotate [1;0;1] 0). cbn. rewrite !sh4. reflexivity.
Qed.

(* I1o : sweep over the (1010) blocks *)
Lemma I1o_A l n k r: l <* [1]^^n {{F}}> [1;0] *> [0;1]^^(2*k+1) *> [1;0] *> [0]^^8 *> r -->+ l <* [1]^^n <* [1;0;1] <* [1;0;1;0]^^k {{F}}> [0;0;0;1;0;1;0;1;0;1;0] *> r.
Proof. esS. Qed.
Lemma I1o_C l n r: l <* [1]^^n <* [1;0;1] {{F}}> [0;0;0;1;0;1;0;1;0;1;0] *> r -->+ l <* [1]^^(2+n) <* [1;0]^^1 {{D}}> [0;0;1;0;1;0;1;0;1;0] *> r.
Proof. esS. Qed.

Lemma I1o_c n k l r: [1]^^n *> l {{F}}> [1;0] *> [0;1]^^(2*k+1) *> [1;0]^^1 *> [0;0;0;0;0;0;0;0] *> r -->+ [1;0]^^1 *> [1]^^(S (S n)) *> l {{D}}> [0]^^2 *> [1;0]^^(2*k+1+3) *> r.
Proof.
  follow10 (I1o_A l n k r).
  eapply evstep_trans. 1: apply (sweep F [0;0;0] [1;0;1;0] [1;0;1;0] ltac:(execute) k
    ([1;0;1] *> [1]^^n *> l) ([1;0;1;0;1;0;1;0] *> r)).
  change ([1;0;1;0;1;0;1;0] *> r) with ([1;0;1;0] *> [1;0;1;0] *> r).
  rewrite !lpow_shift'. apply progress_evstep.
  eapply prog_eq. 1: apply (I1o_C l n ([1;0;1;0]^^k *> r)). 1: reflexivity.
  replace (2*k+1+3) with (2*(2+k)) by lia. rewrite pow2, lpow_plus. reflexivity.
Qed.

Lemma I1J_c n i l r: [1]^^n *> l {{F}}> [1;0] *> [0;1]^^i *> [1;0]^^1 *> [1] *> r -->+ [1;0]^^(S (S i)) *> [1]^^(S n) *> l {{D}}> r.
Proof. es3. Qed.
Lemma HI_c n i l r: halts tm ([1]^^n *> l {{F}}> [1;0] *> [0;1]^^i *> [1;0]^^1 *> [0;0;1] *> r).
Proof. esx. Qed.
Lemma I1W_c n i l r: [1]^^n *> l {{F}}> [1;0] *> [0;1]^^i *> [1;0]^^1 *> r -->+ [0;1]^^i *> [0]^^1 *> [1]^^(S n) *> l {{E}}> [0;1]^^1 *> r.
Proof. es3. Qed.

(* state E *)
Lemma CI_c x y l R: l {{E}}> [0;1]^^(S (S x)) *> [1;0]^^(S y) *> R -->+ [1]^^(2*x) *> l {{F}}> [1;0] *> [0;1]^^2 *> [1;0]^^y *> R.
Proof. es3. Qed.
Lemma C0_c x l r: l {{E}}> [0;1]^^(S x) *> [1;0]^^0 *> [0;0;0;0] *> r -->+ [1;0]^^1 *> [1]^^(2*x+4) *> l {{D}}> r.
Proof. es3. Qed.
Lemma HC_c x l r: halts tm (l {{E}}> [0;1]^^(S x) *> [1;0]^^0 *> [0;0;1] *> r).
Proof. esx. Qed.
Lemma C3_c x l r: l {{E}}> [0;1]^^(S x) *> [1;0]^^0 *> [0;0;0;1;0;1;0] *> r -->+ [1;0]^^2 *> [1]^^(2*x+4) *> l {{D}}> [0]^^1 *> r.
Proof. es3. Qed.
Lemma CJ_c x l r: l {{E}}> [0;1]^^(S x) *> [1;0]^^0 *> [1] *> r -->+ [1]^^(2*x) *> l {{F}}> [1;0] *> [0;1]^^0 *> [1;0]^^0 *> [0]^^1 *> r.
Proof. es3. Qed.
Lemma ER_c x l r: l {{E}}> [0;1]^^(S x) *> r -->+ [1]^^(2*(S x)) *> l {{E}}> r.
Proof. es3. Qed.

(* state D *)
Lemma BM_c a b c l r: [1;0]^^b *> [1]^^(S a) *> l {{D}}> [1;0]^^(S c) *> r -->+ [1;0]^^(b + S c) *> [1]^^(S a) *> l {{D}}> r.
Proof. rewrite Nat.add_comm. es3. Qed.
Lemma BI_c a b l r: [1;0]^^b *> [1]^^(a+3) *> l {{D}}> [0] *> r -->+ [1]^^a *> l {{F}}> [1;0] *> [0;1]^^(S b) *> [1;0]^^0 *> r.
Proof. es3. Qed.

Lemma BB_c m: forall a b l r, [1;0]^^b *> [1]^^(a+2*(S m)+1) *> l {{D}}> [0]^^(2*(S m)) *> r -->+ [1;0]^^(b+2*(S m)) *> [1]^^(a+1) *> l {{D}}> r.
Proof.
  assert (BB1: forall a b l r, [1;0]^^b *> [1]^^(a+3) *> l {{D}}> [0;0] *> r -->+ [1;0]^^(b+2) *> [1]^^(a+1) *> l {{D}}> r).
  { intros. follow11 (BI_c a b l ([0] *> r)).
    replace (b+2) with (S (S b)) by lia. replace (a+1) with (S a) by lia. apply (IB_c a (S b) l r). }
  induction m; intros a b l r.
  - replace (a+2*1+1) with (a+3) by lia. apply BB1.
  - replace (a+2*S (S m)+1) with (a+2*S m+3) by lia.
    replace (2*S (S m)) with (2+2*S m) by lia. rewrite (lpow_plus [0] 2).
    follow11 BB1. replace (b+(2+2*S m)) with (b+2+2*S m) by lia. apply IHm.
Qed.

Lemma B2_c b l r: [1;0]^^b *> [1]^^2 *> l {{D}}> [0;0] *> r -->+ l <{{F}} [0;0] *> [1;0]^^(S b) *> r.
Proof. es3. Qed.
Lemma B1_c b l r: [1;0]^^b *> [1]^^1 *> [0;0] *> l {{D}}> [0] *> r -->+ l {{E}}> [0;1]^^(S (S b)) *> [1;0]^^0 *> r.
Proof. es3. Qed.
Lemma BJ_c a b l r: [1;0]^^b *> [1]^^(S a) *> l {{D}}> [1;1;0;1;0] *> r -->+ [1;0]^^(b+2) *> [1]^^(S a) *> l {{D}}> [0]^^1 *> r.
Proof. es3. Qed.
Lemma B2g1_c b l r: [1;0]^^b *> [1]^^2 *> l {{D}}> [0;1] *> r -->+ l <{{F}} [0;0] *> [1;0]^^b *> [1]^^2 *> r.
Proof. es3. Qed.

(* from the blank tape to A 8 *)
Lemma init_c: c0 -->* const 0 {{F}}> [0;0;0] *> [1;0]^^8 *> const 0.
Proof. es. Qed.

(* ========== run-length sides ========== *)

Inductive tok := TZ (n:nat) | TO (n:nat) | TP (n:nat).

Definition tw (t:tok) : list Sym :=
  match t with TZ n => [0]^^n | TO n => [1]^^n | TP n => [1;0]^^n end.

(* a side is read away from the head and followed by blank *)
Fixpoint den (s: list tok) : Stream Sym :=
  match s with [] => const 0 | t :: s' => tw t *> den s' end.

Lemma zeros_const n: [0]^^n *> const 0 = const 0.
Proof. apply lpow_all0. cbn. rewrite <- const_unfold. reflexivity. Qed.

Definition cz n s :=
  match n with
  | O => s
  | _ => match s with [] => [] | TZ k :: s' => TZ (n+k) :: s' | _ => TZ n :: s end
  end.

Definition cp n s :=
  match n with
  | O => s
  | _ => match s with TP k :: s' => TP (n+k) :: s' | _ => TP n :: s end
  end.

Definition o1 m s := match m with O => s | _ => TO m :: s end.

Definition co n s :=
  match n with
  | O => s
  | S n' => match s with
    | TO k :: s' => TO (n+k) :: s'
    | [] => o1 n' [TP 1]
    | TZ (S k) :: s' => o1 n' (cp 1 (cz k s'))
    | _ => TO n :: s
    end
  end.

Definition c01 n s := match n with O => s | S n' => cz 1 (cp n' (co 1 s)) end.

Definition sym_tok (a:Sym) s := match a with S0 => cz 1 s | S1 => co 1 s end.

Lemma den_cz n s: den (cz n s) = [0]^^n *> den s.
Proof.
  destruct n as [|n]; [reflexivity|].
  destruct s as [|[k|k|k] s]; cbn [cz den tw]; try reflexivity.
  - symmetry. apply zeros_const.
  - rewrite lpow_plus. reflexivity.
Qed.

Lemma den_cp n s: den (cp n s) = [1;0]^^n *> den s.
Proof.
  destruct n as [|n]; [reflexivity|].
  destruct s as [|[k|k|k] s]; cbn [cp den tw]; try reflexivity. apply lpow_plus.
Qed.

Lemma den_o1 m s: den (o1 m s) = [1]^^m *> den s.
Proof. destruct m; reflexivity. Qed.

Lemma den_co n s: den (co n s) = [1]^^n *> den s.
Proof.
  destruct n as [|n]; [reflexivity|].
  destruct s as [|[[|k]|k|k] s]; cbn [co]; try reflexivity.
  - rewrite den_o1. cbn [den tw]. rewrite (lpow_Sr [1] n). f_equal. cbn.
    rewrite <- const_unfold. reflexivity.
  - rewrite den_o1, den_cp, den_cz. cbn [den tw]. rewrite (lpow_Sr [1] n). reflexivity.
  - cbn [den tw]. rewrite lpow_plus. reflexivity.
Qed.

Lemma den_c01 n s: den (c01 n s) = [0;1]^^n *> den s.
Proof.
  destruct n as [|n]; [reflexivity|].
  cbn [c01]. rewrite den_cz, den_cp, den_co, (lpow_Sr [0;1] n).
  change ([0]^^1 *> [1;0]^^n *> [1]^^1 *> den s) with (0 >> [1;0]^^n *> [1]^^1 *> den s).
  rewrite rot01. reflexivity.
Qed.

Lemma den_sym_tok a s: den (sym_tok a s) = a >> den s.
Proof. destruct a; cbn [sym_tok]; [rewrite den_cz | rewrite den_co]; reflexivity. Qed.

(* reading *)

Fixpoint pop (s: list tok) : Sym * list tok :=
  match s with
  | [] => (S0, [])
  | TZ 0 :: s' | TO 0 :: s' | TP 0 :: s' => pop s'
  | TZ (S g) :: s' => (S0, cz g s')
  | TO (S m) :: s' => (S1, co m s')
  | TP (S c) :: s' => (S1, cz 1 (cp c s'))
  end.

Lemma pop_spec s: den s = fst (pop s) >> den (snd (pop s)).
Proof.
  induction s as [|[[|g]|[|m]|[|c]] s IH]; cbn [pop fst snd]; try exact IH.
  - apply const_unfold.
  - rewrite den_cz. reflexivity.
  - rewrite den_co. reflexivity.
  - rewrite den_cz, den_cp. reflexivity.
Qed.

Definition symeq (a b: Sym) := match a, b with S0, S0 | S1, S1 => true | _, _ => false end.

Fixpoint pre (w: list Sym) (s: list tok) : option (list tok) :=
  match w with
  | [] => Some s
  | a :: w' => let (b, s1) := pop s in if symeq a b then pre w' s1 else None
  end.

Lemma pre_spec w: forall s s', pre w s = Some s' -> den s = w *> den s'.
Proof.
  induction w as [|a w IH]; intros s s' H; cbn in H.
  - inversion H. reflexivity.
  - rewrite pop_spec. destruct (pop s) as [b s1].
    destruct a, b; cbn in H; try discriminate; cbn; f_equal; apply IH, H.
Qed.

Fixpoint take10 (s: list tok) : nat * list tok :=
  match s with
  | TP c :: s' => let (k, s'') := take10 s' in (c + k, s'')
  | _ => (0%nat, s)
  end.

Lemma take10_spec s: den s = [1;0]^^(fst (take10 s)) *> den (snd (take10 s)).
Proof.
  induction s as [|[g|m|c] s IH]; try reflexivity.
  cbn [take10]. destruct (take10 s) as [k s'']. cbn in *.
  rewrite IH, lpow_plus. reflexivity.
Qed.

Fixpoint ones (s: list tok) : nat * list tok :=
  match s with
  | TO m :: s' => let (k, s'') := ones s' in (m + k, s'')
  | TP 0 :: s' => ones s'
  | TP (S c) :: s' => (1%nat, cz 1 (cp c s'))
  | _ => (0%nat, s)
  end.

Lemma ones_spec s: den s = [1]^^(fst (ones s)) *> den (snd (ones s)).
Proof.
  induction s as [|[g|m|[|c]] s IH]; try reflexivity; try exact IH.
  - cbn [ones]. destruct (ones s) as [k s'']. cbn in *.
    rewrite IH, lpow_plus. reflexivity.
  - cbn [ones fst snd]. rewrite den_cz, den_cp. reflexivity.
Qed.

Fixpoint take01 (fuel: nat) (s: list tok) : nat * list tok :=
  match fuel with
  | O => (0%nat, s)
  | S f =>
    match s with
    | TZ 1 :: TP c :: s' => let (k, s'') := take01 f (cz 1 s') in (c + k, s'')
    | TZ 1 :: TO (S m) :: s' => let (k, s'') := take01 f (co m s') in (S k, s'')
    | _ => (0%nat, s)
    end
  end.

Lemma take01_spec fuel: forall s, den s = [0;1]^^(fst (take01 fuel s)) *> den (snd (take01 fuel s)).
Proof.
  induction fuel as [|f IH]; intro s; [reflexivity|].
  cbn [take01].
  destruct s as [|[[|[|g]]|m|c] s]; try reflexivity.
  destruct s as [|[g|[|m]|c] s]; try reflexivity.
  - pose proof (IH (co m s)) as H. destruct (take01 f (co m s)) as [k s'']. cbn [fst snd] in *.
    rewrite den_co in H. cbn. do 2 f_equal. exact H.
  - pose proof (IH (cz 1 s)) as H. destruct (take01 f (cz 1 s)) as [k s'']. cbn [fst snd] in *.
    rewrite den_cz in H. cbn [den tw]. rewrite lpow_plus.
    change ([0]^^1 *> [1;0]^^c *> den s) with (0 >> [1;0]^^c *> den s).
    rewrite rot01. f_equal. exact H.
Qed.

Definition t01 (s: list tok) := take01 (S (List.length s)) s.

Lemma t01_spec s: den s = [0;1]^^(fst (t01 s)) *> den (snd (t01 s)).
Proof. apply take01_spec. Qed.

Fixpoint zcnt (s: list tok) : option nat :=
  match s with
  | [] => None
  | TZ g :: s' => match zcnt s' with None => None | Some m => Some (g+m) end
  | _ => Some 0%nat
  end.

Definition isnil (s: list tok) := match s with [] => true | _ => false end.

(* ========== abstract configurations ========== *)

Record cfg := mk { cl : list tok; cq : Q; cr : list tok }.

(* head reads the first cell of cr; cl is read leftwards *)
Definition eval (c: cfg) : Q * tape := den (cl c) {{cq c}}> den (cr c).

Definition encC x y R L := mk L E (c01 (S x) (cp y R)).
Definition encI n i r R L := mk (co n L) F (cp 1 (c01 i (cp r R))).
Definition encB a b R L := mk (cp b (co a L)) D R.
Definition encA c R l := let (h, l1) := pop l in mk l1 F (sym_tok h (cz 2 (cp c R))).

Lemma eval_encC x y R L: eval (encC x y R L) = den L {{E}}> [0;1]^^(S x) *> [1;0]^^y *> den R.
Proof. unfold encC, eval. cbn [cl cq cr]. rewrite den_c01, den_cp. reflexivity. Qed.

Lemma eval_encI n i r R L: eval (encI n i r R L) = [1]^^n *> den L {{F}}> [1;0]^^1 *> [0;1]^^i *> [1;0]^^r *> den R.
Proof. unfold encI, eval. cbn [cl cq cr]. rewrite den_co, den_cp, den_c01, den_cp. reflexivity. Qed.

Lemma eval_encB a b R L: eval (encB a b R L) = [1;0]^^b *> [1]^^a *> den L {{D}}> den R.
Proof. unfold encB, eval. cbn [cl cq cr]. rewrite den_cp, den_co. reflexivity. Qed.

Lemma eval_encA c R l: eval (encA c R l) = den l <{{F}} [0]^^2 *> [1;0]^^c *> den R.
Proof.
  unfold encA. pose proof (pop_spec l) as H. destruct (pop l) as [h l1]. cbn [fst snd] in H.
  unfold eval. cbn [cl cq cr]. rewrite den_sym_tok, den_cz, den_cp, H. reflexivity.
Qed.

(* result of one rule: None = rule does not apply, Some None = HALT, Some (Some c') = new config *)
Definition spec (c: cfg) (o: option (option cfg)) : Prop :=
  match o with
  | None => True
  | Some None => halts tm (eval c)
  | Some (Some c') => eval c -->+ eval c'
  end.

Definition orr (x y: option (option cfg)) := match x with Some _ => x | None => y end.

Lemma orr_spec c x y: spec c x -> spec c y -> spec c (orr x y).
Proof. destruct x; cbn; auto. Qed.

Lemma div2_le n: 2 * Nat.div2 n <= n.
Proof. pose proof (Nat.div2_odd n). destruct (Nat.odd n); cbn in H; lia. Qed.

Lemma odd_half i: Nat.odd i = true -> i = 2 * Nat.div2 i + 1.
Proof. intro H. pose proof (Nat.div2_odd i) as E. rewrite H in E. cbn in E. lia. Qed.

Lemma even_half i: Nat.odd i = false -> i = 2 * Nat.div2 i.
Proof. intro H. pose proof (Nat.div2_odd i) as E. rewrite H in E. cbn in E. lia. Qed.

Lemma isnil_true s: isnil s = true -> s = [].
Proof. destruct s; cbn; congruence. Qed.

(* case on [pre w s]; in the Some branch, H : den s = w *> den s' *)
Tactic Notation "case_pre" constr(e) "as" ident(s') ident(H) :=
  destruct e as [s'|] eqn:H; [apply pre_spec in H|].

(* ---------- state F, I-shape:  I n i r R = [1]^^n *> l {{F}}> [1;0] *> [0;1]^^i *> [1;0]^^r *> R ---------- *)

Definition rI (n:nat) Lr i r Rr : option (option cfg) :=
  match r with
  | S (S r') =>
    match n with
    | O => match pre [0;0] Lr with Some L2 => Some (Some (encC (i+3) r' Rr L2)) | None => None end  (* IC *)
    | S O => Some (Some (encA (i+2) (co 1 (cp r' Rr)) Lr))                                          (* IA *)
    | S (S _) =>                                                                                    (* II *)
      match Nat.min (Nat.div2 n) (Nat.div2 r) with
      | O => None
      | S m' => Some (Some (encI (n - 2*(S m')) (i + 3*(S m')) (r - 2*(S m')) Rr Lr))
      end
    end
  | O =>
    match pre [0] Rr with
    | Some R1 => Some (Some (encB (S n) (S i) R1 Lr))                                               (* IB *)
    | None =>
      match pre [1;1;0] Rr with
      | None => None
      | Some rr =>
        if Nat.odd i then
          (if isnil Lr then Some (Some (encA 0 (cz (S n) (cp i (co 1 rr))) Lr)) else None)          (* J0o *)
        else match n with
          | S n' => Some (Some (encI n' (S (S i)) 0 rr Lr))                                         (* J0e *)
          | O => Some (Some (encA (S i) (co 1 rr) Lr))                                              (* J0z *)
          end
      end
    end
  | S O =>
    match pre [1] Rr with
    | Some rr => Some (Some (encB (S n) (S (S i)) rr Lr))                                           (* I1J *)
    | None =>
      match (match pre [0;0;0;0;0;0;0;0] Rr with
             | Some R8 =>
               if Nat.odd i then Some (Some (encB (S (S n)) 1 (cz 2 (cp (i+3) R8)) Lr))             (* I1o *)
               else if isnil Lr then Some (Some (encA 0 (cz (S n) (cp (i+4) R8)) Lr))               (* I1e *)
               else None
             | None => None
             end) with
      | Some x => Some x
      | None =>
        match pre [0;0;1] Rr with
        | Some _ => Some None                                                                       (* HI *)
        | None => Some (Some (mk (c01 i (cz 1 (co (S n) Lr))) E (c01 1 Rr)))                        (* I1W *)
        end
      end
    end
  end.

Lemma rI_ok L R n Lr i r Rr:
  den L = [1]^^n *> den Lr ->
  den R = [1;0] *> [0;1]^^i *> [1;0]^^r *> den Rr ->
  spec (mk L F R) (rI n Lr i r Rr).
Proof.
  intros HL HR. unfold spec, rI.
  assert (Ev: eval (mk L F R) = [1]^^n *> den Lr {{F}}> [1;0] *> [0;1]^^i *> [1;0]^^r *> den Rr)
    by (unfold eval; cbn [cl cq cr]; rewrite HL, HR; reflexivity).
  rewrite Ev. clear Ev HL HR.
  destruct r as [|[|r']].
  - (* r = 0 *)
    case_pre (pre [0] Rr) as R1 H1. { rewrite eval_encB, H1. apply IB_c. }
    case_pre (pre [1;1;0] Rr) as rr H2; [rewrite H2|exact I].
    destruct (Nat.odd i) eqn:Ho.
    + destruct (isnil Lr) eqn:Hn; [|exact I].
      apply isnil_true in Hn. subst Lr.
      rewrite eval_encA, den_cz, den_cp, den_co, (odd_half i Ho).
      eapply prog_eq. 1: apply (J0o_c n (Nat.div2 i) (den rr)). all: reflexivity.
    + rewrite (even_half i Ho).
      destruct n as [|n'].
      * rewrite eval_encA, den_co. apply J0z_c.
      * rewrite eval_encI. apply J0e_c.
  - (* r = 1 *)
    case_pre (pre [1] Rr) as rr H1. { rewrite eval_encB, H1. apply I1J_c. }
    case_pre (pre [0;0;0;0;0;0;0;0] Rr) as R8 H8.
    1: destruct (Nat.odd i) eqn:Ho; [|destruct (isnil Lr) eqn:Hn].
    1: { rewrite eval_encB, den_cz, den_cp, H8, (odd_half i Ho). apply I1o_c. }
    1: { apply isnil_true in Hn. subst Lr.
         rewrite eval_encA, den_cz, den_cp, H8, (even_half i Ho).
         eapply prog_eq. 1: apply (I1e_c n (Nat.div2 i) (den R8)). all: reflexivity. }
    (* neither I1o nor I1e: HI or I1W *)
    all: case_pre (pre [0;0;1] Rr) as r3 H3; [rewrite H3; apply HI_c|].
    all: unfold eval; cbn [cl cq cr]; rewrite den_c01, den_cz, den_co, den_c01; apply I1W_c.
  - (* r >= 2 *)
    destruct n as [|[|n0]].
    + case_pre (pre [0;0] Lr) as L2 H2; [|exact I].
      rewrite eval_encC, H2. apply IC_c.
    + rewrite eval_encA, den_co, den_cp. apply IA_c.
    + destruct (Nat.min (Nat.div2 (S (S n0))) (Nat.div2 (S (S r')))) as [|m'] eqn:Em; [exact I|].
      pose proof (div2_le (S (S n0))). pose proof (div2_le (S (S r'))).
      rewrite eval_encI.
      eapply prog_eq. 1: apply (II_c m' (S (S n0) - 2*(S m')) i (S (S r') - 2*(S m'))).
      2: reflexivity.
      replace (S (S n0) - 2 * S m' + 2 * S m') with (S (S n0)) by lia.
      replace (S (S r') - 2 * S m' + 2 * S m') with (S (S r')) by lia. reflexivity.
Qed.

(* ---------- state F ---------- *)

Definition rFE L R :=                                                                               (* FE *)
  match pop R with
  | (S0, _) => match pop L with
    | (S1, _) => match ones L with (S m, Lr) => Some (Some (mk Lr F (cz (S m) R))) | _ => None end
    | _ => None end
  | _ => None
  end.

Lemma rFE_ok L R: spec (mk L F R) (rFE L R).
Proof.
  unfold rFE, spec. pose proof (pop_spec R) as HR.
  destruct (pop R) as [[|] R1]; [|exact I].
  destruct (pop L) as [[|] L1]; [exact I|].
  pose proof (ones_spec L) as HL. destruct (ones L) as [[|m] Lr]; [exact I|].
  cbn [fst snd] in HR, HL.
  unfold eval. cbn [cl cq cr]. rewrite den_cz, HL, HR, lpow_shift1.
  apply (sweep1 F [0] [1] [0] FE1).
Qed.

Definition rAW L R :=                                                                               (* AW *)
  match pre [0;0;0;0] R with
  | Some R4 => match pre [0;1;0;1] L with
    | Some _ => let (j, Lr) := t01 L in
      match Nat.div2 j with
      | S m => Some (Some (mk (c01 (j - 2*(S m)) Lr) F (cz 4 (cp (2*(S m)) R4))))
      | O => None
      end
    | None => None end
  | None => None
  end.

Lemma rAW_ok L R: spec (mk L F R) (rAW L R).
Proof.
  unfold rAW, spec.
  case_pre (pre [0;0;0;0] R) as R4 H4; [|exact I].
  destruct (pre [0;1;0;1] L) as [L4|]; [|exact I].
  pose proof (t01_spec L) as HL. destruct (t01 L) as [j Lr]. cbn [fst snd] in HL.
  pose proof (div2_le j).
  destruct (Nat.div2 j) as [|m] eqn:Ej; [exact I|].
  unfold eval. cbn [cl cq cr]. rewrite den_c01, den_cz, den_cp, HL, H4.
  replace j with (2*(S m) + (j - 2*(S m))) at 1 by lia.
  rewrite lpow_plus. apply AW_c.
Qed.

Definition rAC L R :=                                                                               (* AC *)
  match pre [0;0;0] R with
  | Some R3 => let (c, Rr) := take10 R3 in
    match pre [0;0;0] L with
    | Some L3 => Some (Some (encC 2 c Rr L3))
    | None => None
    end
  | None => None
  end.

Lemma rAC_ok L R: spec (mk L F R) (rAC L R).
Proof.
  unfold rAC, spec.
  case_pre (pre [0;0;0] R) as R3 H3; [|exact I].
  pose proof (take10_spec R3) as HT. destruct (take10 R3) as [c Rr]. cbn [fst snd] in HT.
  case_pre (pre [0;0;0] L) as L3 HL; [|exact I].
  rewrite eval_encC. unfold eval. cbn [cl cq cr]. rewrite H3, HT, HL. apply AC_c.
Qed.

Definition rIs L R :=
  match pre [1;0] R with
  | Some R2 =>
    let (n, Lr) := ones L in
    let (i, R2b) := t01 R2 in
    let (r, Rr) := take10 R2b in
    rI n Lr i r Rr
  | None => None
  end.

Lemma rIs_ok L R: spec (mk L F R) (rIs L R).
Proof.
  unfold rIs.
  case_pre (pre [1;0] R) as R2 H2; [|exact I].
  pose proof (ones_spec L) as HL. destruct (ones L) as [n Lr]. cbn [fst snd] in HL.
  pose proof (t01_spec R2) as HI. destruct (t01 R2) as [i R2b]. cbn [fst snd] in HI.
  pose proof (take10_spec R2b) as HT. destruct (take10 R2b) as [r Rr]. cbn [fst snd] in HT.
  apply rI_ok; auto. rewrite H2, HI, HT. reflexivity.
Qed.

Definition mF L R := orr (rFE L R) (orr (rAW L R) (orr (rAC L R) (rIs L R))).

Lemma mF_ok L R: spec (mk L F R) (mF L R).
Proof. unfold mF. repeat apply orr_spec; auto using rFE_ok, rAW_ok, rAC_ok, rIs_ok. Qed.

(* ---------- state E:  Cnt x y R = l {{E}}> [0;1]^^(S x) *> [1;0]^^y *> R ---------- *)

Definition rE2 L x y Rr r1 :=
  match y with
  | S y' => match x with S x' => Some (Some (encI (2*x') 2 y' Rr L)) | O => None end              (* CI *)
  | O =>
    match pre [0;0;0;0] Rr with
    | Some R4 => Some (Some (encB (2*x+4) 1 R4 L))                                                  (* C0 *)
    | None =>
    match pre [0;0;1] Rr with
    | Some _ => Some None                                                                           (* HC *)
    | None =>
    match pre [0;0;0;1;0;1;0] Rr with
    | Some r => Some (Some (encB (2*x+4) 2 (cz 1 r) L))                                             (* C3 *)
    | None =>
    match pre [1] Rr with
    | Some r => Some (Some (encI (2*x) 0 0 (cz 1 r) L))                                             (* CJ *)
    | None => Some (Some (mk (co (2*(S x)) L) E r1))                                                (* ER *)
    end end end end
  end.

Definition rE L R :=
  match pre [0;1] R with
  | None => None
  | Some _ =>
    let (k, r1) := t01 R in
    match k with
    | O => None
    | S x => let (y, Rr) := take10 r1 in rE2 L x y Rr r1
    end
  end.

Lemma rE_ok L R: spec (mk L E R) (rE L R).
Proof.
  unfold rE.
  destruct (pre [0;1] R) as [R2|]; [|exact I].
  pose proof (t01_spec R) as HR. destruct (t01 R) as [k r1]. cbn [fst snd] in HR.
  destruct k as [|x]; [exact I|].
  pose proof (take10_spec r1) as HT. destruct (take10 r1) as [y Rr]. cbn [fst snd] in HT.
  unfold spec, rE2.
  assert (Ev: eval (mk L E R) = den L {{E}}> [0;1]^^(S x) *> den r1)
    by (unfold eval; cbn [cl cq cr]; rewrite HR; reflexivity).
  rewrite Ev, HT. clear Ev HR.
  destruct y as [|y'].
  - case_pre (pre [0;0;0;0] Rr) as R4 H4. { rewrite eval_encB, H4. apply C0_c. }
    case_pre (pre [0;0;1] Rr) as R3 H3. { rewrite H3. apply HC_c. }
    case_pre (pre [0;0;0;1;0;1;0] Rr) as R7 H7. { rewrite eval_encB, den_cz, H7. apply C3_c. }
    case_pre (pre [1] Rr) as R1 H1. { rewrite eval_encI, den_cz, H1. apply CJ_c. }
    rewrite <- HT. unfold eval. cbn [cl cq cr]. rewrite den_co. apply ER_c.
  - destruct x as [|x']; [exact I|].
    rewrite eval_encI. apply CI_c.
Qed.

(* ---------- state D:  Bnc a b R = [1;0]^^b *> [1]^^a *> l {{D}}> R ---------- *)

Definition readD L : nat * nat * list tok :=
  let (b0, l1) := take10 L in
  let (a0, Lr0) := ones l1 in
  match a0, b0 with
  | O, S b' => (1%nat, b', cz 1 Lr0)
  | _, _ => (a0, b0, Lr0)
  end.

Lemma readD_spec L: let '(a, b, Lr) := readD L in den L = [1;0]^^b *> [1]^^a *> den Lr.
Proof.
  unfold readD.
  pose proof (take10_spec L) as HT. destruct (take10 L) as [b0 l1]. cbn [fst snd] in HT.
  pose proof (ones_spec l1) as HO. destruct (ones l1) as [a0 Lr0]. cbn [fst snd] in HO.
  rewrite HT, HO.
  destruct a0 as [|a]; destruct b0 as [|b']; try reflexivity.
  rewrite den_cz, (lpow_Sr [1;0] b'). reflexivity.
Qed.

Definition rBM (a b: nat) Lr R :=                                                                   (* BM *)
  match a with
  | O => None
  | S _ => match R with TP (S c) :: R' => Some (Some (encB a (b + S c) R' Lr)) | _ => None end
  end.

Definition rBB (a b: nat) Lr R :=                                                                   (* BB *)
  if 3 <=? a then
    let mm := match zcnt R with
              | None => Nat.div2 (a-1)
              | Some z => Nat.min (Nat.div2 (a-1)) (Nat.div2 z)
              end in
    match mm with
    | S m => match pre ([0]^^(2*(S m))) R with
      | Some R' => Some (Some (encB (a - 2*(S m)) (b + 2*(S m)) R' Lr))
      | None => None end
    | O => None
    end
  else None.

Definition rBI (a b: nat) Lr R :=                                                                   (* BI *)
  if 3 <=? a then
    match pre [0] R with Some R1 => Some (Some (encI (a-3) (S b) 0 R1 Lr)) | None => None end
  else None.

Definition rB2 (a b: nat) Lr R :=                                                                   (* B2 *)
  match a with
  | S (S O) => match pre [0;0] R with Some R2 => Some (Some (encA (S b) R2 Lr)) | None => None end
  | _ => None
  end.

Definition rB1 (a b: nat) Lr R :=                                                                   (* B1 *)
  match a with
  | S O => match pre [0] R, pre [0;0] Lr with
    | Some R1, Some L2 => Some (Some (encC (S b) 0 R1 L2))
    | _, _ => None end
  | _ => None
  end.

Definition rBJ (a b: nat) Lr R :=                                                                   (* BJ *)
  match a with
  | O => None
  | S _ => match pre [1;1;0;1;0] R with Some r => Some (Some (encB a (b+2) (cz 1 r) Lr)) | None => None end
  end.

Definition rB2g1 (a b: nat) Lr R :=                                                                 (* B2g1 *)
  match a with
  | S (S O) => match pre [0;1] R with Some r => Some (Some (encA b (co 2 r) Lr)) | None => None end
  | _ => None
  end.

Definition rD a b Lr R :=
  orr (rBM a b Lr R) (orr (rBB a b Lr R) (orr (rBI a b Lr R) (orr (rB2 a b Lr R)
  (orr (rB1 a b Lr R) (orr (rBJ a b Lr R) (rB2g1 a b Lr R)))))).

Lemma rD_ok L R a b Lr: den L = [1;0]^^b *> [1]^^a *> den Lr -> spec (mk L D R) (rD a b Lr R).
Proof.
  intro HL.
  assert (Ev: eval (mk L D R) = [1;0]^^b *> [1]^^a *> den Lr {{D}}> den R)
    by (unfold eval; cbn [cl cq cr]; rewrite HL; reflexivity).
  unfold rD. repeat apply orr_spec; unfold spec; rewrite ?Ev.
  - (* BM *)
    unfold rBM. destruct a as [|a']; [exact I|].
    destruct R as [|[g|m|[|c]] R']; try exact I.
    rewrite eval_encB. apply BM_c.
  - (* BB *)
    unfold rBB. destruct (3 <=? a) eqn:Ha; [|exact I]. apply Nat.leb_le in Ha.
    match goal with |- context [match ?mm with O => _ | S _ => _ end] =>
      assert (Hm: mm <= Nat.div2 (a-1)) by (destruct (zcnt R); lia);
      destruct mm as [|m] eqn:Emm end; [exact I|].
    case_pre (pre ([0]^^(2*(S m))) R) as R' HP; [|exact I].
    pose proof (div2_le (a-1)).
    rewrite eval_encB, HP.
    eapply prog_eq. 1: apply (BB_c m (a - 2*(S m) - 1) b (den Lr) (den R')).
    + replace (a - 2 * S m - 1 + 2 * S m + 1) with a by lia. reflexivity.
    + replace (a - 2 * S m - 1 + 1) with (a - 2 * S m) by lia. reflexivity.
  - (* BI *)
    unfold rBI. destruct (3 <=? a) eqn:Ha; [|exact I]. apply Nat.leb_le in Ha.
    case_pre (pre [0] R) as R1 H1; [|exact I].
    rewrite eval_encI, H1.
    replace a with (a-3+3) at 1 by lia. apply BI_c.
  - (* B2 *)
    unfold rB2. destruct a as [|[|[|a']]]; try exact I.
    case_pre (pre [0;0] R) as R2 H2; [|exact I].
    rewrite eval_encA, H2. apply B2_c.
  - (* B1 *)
    unfold rB1. destruct a as [|[|a']]; try exact I.
    case_pre (pre [0] R) as R1 H1; [|exact I].
    case_pre (pre [0;0] Lr) as L2 H2; [|exact I].
    rewrite eval_encC, H1, H2. apply B1_c.
  - (* BJ *)
    unfold rBJ. destruct a as [|a']; [exact I|].
    case_pre (pre [1;1;0;1;0] R) as r H5; [|exact I].
    rewrite eval_encB, den_cz, H5. apply BJ_c.
  - (* B2g1 *)
    unfold rB2g1. destruct a as [|[|[|a']]]; try exact I.
    case_pre (pre [0;1] R) as r H2; [|exact I].
    rewrite eval_encA, den_co, H2. apply B2g1_c.
Qed.

Definition mD L R := let '(a, b, Lr) := readD L in rD a b Lr R.

Lemma mD_ok L R: spec (mk L D R) (mD L R).
Proof. unfold mD. pose proof (readD_spec L) as H. destruct (readD L) as [[a b] Lr]. apply rD_ok, H. Qed.

(* ---------- one ordinary TM step (fallback) ---------- *)

Definition tstep (c: cfg) : option cfg :=
  let (s, R1) := pop (cr c) in
  match tm (cq c, s) with
  | None => None
  | Some (w, d, q') =>
    match d with
    | TM.R => Some (mk (sym_tok w (cl c)) q' R1)
    | TM.L => let (h, L1) := pop (cl c) in Some (mk L1 q' (sym_tok h (sym_tok w R1)))
    end
  end.

Lemma tstep_spec c: match tstep c with Some c' => eval c -->+ eval c' | None => halts tm (eval c) end.
Proof.
  destruct c as [Lc q Rc]. unfold tstep, eval. cbn [cl cq cr].
  pose proof (pop_spec Rc) as HR. destruct (pop Rc) as [s R1]. cbn [fst snd] in HR.
  rewrite HR. destruct (tm (q, s)) as [[[w [|]] q']|] eqn:Et.
  - pose proof (pop_spec Lc) as HL. destruct (pop Lc) as [h L1]. cbn [fst snd] in HL.
    apply progress_base. cbn [cl cq cr]. rewrite !den_sym_tok, HL. exact (step_left Et).
  - apply progress_base. cbn [cl cq cr]. rewrite den_sym_tok. exact (step_right Et).
  - apply halted_halts. exact Et.
Qed.

(* ---------- the abstract step ---------- *)

Definition macro (c: cfg) : option (option cfg) :=
  match cq c with
  | F => mF (cl c) (cr c)
  | E => rE (cl c) (cr c)
  | D => mD (cl c) (cr c)
  | _ => None
  end.

Definition astep (c: cfg) : option cfg :=
  match macro c with
  | Some x => x
  | None => tstep c
  end.

Lemma astep_spec c: match astep c with Some c' => eval c -->+ eval c' | None => halts tm (eval c) end.
Proof.
  unfold astep.
  assert (H: spec c (macro c)).
  { destruct c as [L [] R]; try exact I; [apply mD_ok | apply rE_ok | apply mF_ok]. }
  destruct (macro c) as [[c'|]|]; [exact H | exact H | apply tstep_spec].
Qed.

(* ---------- reduction ---------- *)

Definition INIT := mk [] F [TZ 3; TP 8].   (* A 8 with blank sides, reached at t = 119 *)

Lemma reduction_from c i: c -->* eval i -> (halts tm c <-> iter_halts astep i).
Proof.
  intro H. rewrite (halts_evstep_iff _ _ _ H).
  apply halts_iff with (P := fun _ => True); [|exact I].
  intros c' _. pose proof (astep_spec c'). destruct (astep c'); auto.
Qed.

Theorem reduction: halts tm c0 <-> iter_halts astep INIT.
Proof. apply reduction_from, init_c. Qed.

Fixpoint orb (x: cfg) (n: nat) : option cfg :=
  match n with
  | O => Some x
  | S n0 => match orb x n0 with Some h => astep h | None => None end
  end.

Definition orbit n := orb INIT n.

Lemma orb_shift x y: astep x = Some y -> forall m, orb y m = orb x (S m).
Proof.
  intros Hx m. induction m; cbn; [rewrite Hx|rewrite IHm]; reflexivity.
Qed.

Lemma iter_halts_orb x: iter_halts astep x <-> exists n, orb x n = None.
Proof.
  split.
  - induction 1 as [x Hx|x y Hx _ [n IH]].
    + exists 1%nat. exact Hx.
    + exists (S n). rewrite <- (orb_shift x y Hx). exact IH.
  - intros [n Hn]. gen x. induction n; intros x Hn; [discriminate|].
    destruct (astep x) as [y|] eqn:Ex; [|apply iter_halts_O, Ex].
    apply iter_halts_S with y; [exact Ex|]. apply IHn. rewrite (orb_shift x y Ex). exact Hn.
Qed.

Theorem reduction_orbit: halts tm c0 <-> exists n, orbit n = None.
Proof. rewrite reduction. apply iter_halts_orb. Qed.

(* ---------- 95029 = 1RB0RB_1LC0LF_1RD0LB_1RE1RC_0RA---_1LA1RE is 8002 with renamed states,
   started in 8002-state C ---------- *)

Definition tm95029 := Eval compute in (TM_from_str "1RB0RB_1LC0LF_1RD0LB_1RE1RC_0RA---_1LA1RE").

Definition s95029 (q: Q) : Q :=
  match q with A => C | B => D | C => E | D => A | E => B | F => F end.

Lemma perm95029: Perm tm95029 tm s95029.
Proof.
  split.
  - intros q s H. destruct q, s; cbn in *; congruence.
  - intros q s s' d q' H. destruct q, s; cbn in *; inversion H; reflexivity.
Qed.

Lemma init95029: const 0 {{C}}> const 0 -->* const 0 {{F}}> [0;0;0] *> [1;0]^^6 *> const 0.
Proof. es. Qed.

Definition INIT95029 := mk [] F [TZ 3; TP 6].   (* A 6, reached at t = 69 *)

Theorem reduction95029: halts tm95029 c0 <-> iter_halts astep INIT95029.
Proof.
  rewrite <- (reduction_from _ INIT95029 init95029).
  split; [apply (perm_halts _ _ _ A tape0 perm95029) | apply (perm_halts' _ _ _ A tape0 perm95029)].
Qed.

Theorem reduction95029_orbit: halts tm95029 c0 <-> exists n, orb INIT95029 n = None.
Proof. rewrite reduction95029. apply iter_halts_orb. Qed.

(* ---------- sanity check: the first blank top anchors A k of both orbits ---------- *)

Definition anchor (c: cfg) : option nat :=
  match c with
  | mk [] F [TZ 3; TP k] => Some k
  | _ => None
  end.

Fixpoint anchors (fuel: nat) (c: cfg) : list nat :=
  match fuel with
  | O => []
  | S f => match astep c with
    | None => []
    | Some c' => match anchor c' with Some k => k :: anchors f c' | None => anchors f c' end
    end
  end.

Example anchors_8002: anchors 400 INIT = [42; 66; 78; 330; 402; 456; 598; 1416; 3614; 5094; 5834].
Proof. vm_compute. reflexivity. Qed.

Example anchors_95029: anchors 300 INIT95029 = [40; 57; 146; 398; 453; 1192; 3390; 4982; 5778; 6176].
Proof. vm_compute. reflexivity. Qed.

Print Assumptions reduction.
Print Assumptions reduction_orbit.
Print Assumptions reduction95029.
Print Assumptions reduction95029_orbit.
