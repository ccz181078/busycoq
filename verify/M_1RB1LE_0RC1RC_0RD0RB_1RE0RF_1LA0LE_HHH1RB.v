(** BB(6) holdout 1RB1LE_0RC1RC_0RD0RB_1RE0RF_1LA0LE_---1RB does not halt.
    Single-file BusyCoq proof: canonical list-sym TM bridge, flat non-recursive
    symbolic RLE runner + 5 kernel-checked macros, specialized frames & unified
    guardTail_complete, small-step block machine laws, Bellman-Ford potential &
    single-clause ClA invariant with return continuations, and a
    persistent-continuation evaluator (zero stored certificate data). *)

From BusyCoq Require Import Individual62.
From Coq Require Import NArith Lia String Bool List.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope N_scope.
Local Set Default Goal Selector "!".

Definition tm :=
  Eval compute in (TM_from_str "1RB1LE_0RC1RC_0RD0RB_1RE0RF_1LA0LE_---1RB"%string).

Local Notation "c --> c'" := (c -[ tm ]-> c') (at level 40).
Local Notation "c -->* c'" := (c -[ tm ]->* c') (at level 40).
Local Notation "c -->+ c'" := (c -[ tm ]->+ c') (at level 40).

(* ================================================================== *)
(* 1. Arithmetic Tactics & Canonical list sym TM Bridge                *)
(* ================================================================== *)

Lemma some_inj {A} {x y : A} : Some x = Some y -> x = y.
Proof. congruence. Qed.

Ltac inv H :=
  match type of H with
  | Some _ = Some ?v => is_var v; apply some_inj in H; subst v
  | Some ?v = Some _ => is_var v; apply some_inj in H; subst v
  | _ => inversion H; subst
  end.

Definition obind {A B} (o : option A) (k : A -> option B) : option B :=
  match o with
  | Some x => k x
  | None => None
  end.

Local Notation "'let?' x ':=' e 'in' k" := (obind e (fun x => k))
  (at level 200, x pattern, right associativity).

Local Notation "'when' b ';' k" := (if b then k else None)
  (at level 200, right associativity).

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Ltac add_dm a d :=
  let _ := type of a in
  pose proof (N.div_mod a d ltac:(discriminate));
  pose proof (N.mod_upper_bound a d ltac:(discriminate));
  let q := fresh "q" in
  let r := fresh "r" in
  set (q := a / d) in *;
  set (r := a mod d) in *;
  clearbody q r.

Ltac qlia :=
  first
    [ lia
    | repeat match goal with x := _ : N |- _ => progress (unfold x in *) end;
      repeat match goal with
      | |- context [?a mod ?d] => add_dm a d
      | |- context [?a / ?d] => add_dm a d
      end;
      first
        [ lia
        | repeat match goal with
          | _ : context [?a mod ?d] |- _ => add_dm a d
          | _ : context [?a / ?d] |- _ => add_dm a d
          end;
          lia ] ].

Ltac nlia :=
  match goal with
  | |- @eq N _ _ => qlia
  | |- ?x = ?x => reflexivity
  | _ => progress f_equal; nlia
  end.

Definition GEven (G : N) : Prop := 14 <= G /\ G mod 2 = 0.
Definition g_okb (G : N) : bool := (14 <=? G) && (G mod 2 =? 0).

Lemma g_okb_iff G : g_okb G = true <-> GEven G.
Proof. unfold g_okb, GEven; now rewrite andb_true_iff, N.leb_le, N.eqb_eq. Qed.

Ltac btrue :=
  first
    [ assumption
    | unfold g_okb; repeat (apply andb_true_intro; split);
      first [ apply N.leb_le; qlia | apply N.ltb_lt; qlia | apply N.eqb_eq; qlia ] ].

Ltac bfalse :=
  unfold g_okb;
  first
    [ apply andb_false_iff; first [ right; bfalse | left; bfalse ]
    | apply N.leb_gt; qlia
    | apply N.ltb_ge; qlia
    | apply N.eqb_neq; qlia ].

Ltac beq_f x := replace x with false by (symmetry; bfalse).
Ltac beq_t x := replace x with true by (symmetry; btrue).

(* Resolve one conditional on the left of an interaction equation. *)
Ltac ic_step :=
  match goal with
  | |- ?lhs = _ =>
      match lhs with
      | context [if ?b then _ else _] =>
          first [ beq_t b | beq_f b ]; cbv beta iota zeta
      end
  end.

(* Turn boolean guard equations into arithmetic hypotheses. *)
Ltac splb :=
  repeat match goal with
  | H : (_ && _) = true |- _ => apply andb_prop in H; destruct H
  | H : negb _ = true |- _ => apply negb_true_iff in H
  | H : (_ <=? _) = true |- _ => apply N.leb_le in H
  | H : (_ <? _) = true |- _ => apply N.ltb_lt in H
  | H : (_ =? _) = true |- _ => apply N.eqb_eq in H
  | H : (_ =? _) = false |- _ => apply N.eqb_neq in H
  | H : Bool.eqb _ _ = true |- _ => apply eqb_prop in H
  end.

Ltac inv_bind H x He :=
  let o := lazymatch type of H with obind ?o _ = Some _ => o
           | (match ?o with Some _ => _ | None => None end) = Some _ => o end in
  destruct o as [x|] eqn:He; [ cbn [obind] in H | discriminate ].

Ltac inv_when H :=
  lazymatch type of H with
  | (if ?b then _ else None) = Some _ =>
      let Hb := fresh "Hguard" in destruct b eqn:Hb; [ splb | discriminate ]
  end.

(* Expose the lower bound and parity checked by g_okb. *)
Ltac splg := unfold g_okb in *; splb.

Fixpoint list_eqb {A} (eqb : A -> A -> bool) (xs ys : list A) : bool :=
  match xs, ys with
  | [], [] => true
  | x :: xs', y :: ys' => eqb x y && list_eqb eqb xs' ys'
  | _, _ => false
  end.

Lemma list_eqb_eq {A} (eqb : A -> A -> bool) :
  (forall x y, eqb x y = true -> x = y) ->
  forall xs ys, list_eqb eqb xs ys = true -> xs = ys.
Proof.
  intro Heq.
  induction xs as [|x xs IH]; destruct ys as [|y ys]; cbn; try discriminate; auto.
  intro H; splb; f_equal; [ apply Heq | apply IH ]; assumption.
Qed.

(* Canonical list sym building blocks via BusyCoq's lpow *)

Definition lp {A} (xs : list A) (n : N) : list A := lpow xs (N.to_nat n).
Arguments lp {A} _ _ : simpl never.

(* r1 and r0 repeat raw tape ones and zeros, while rA repeats [S1; S0].
   A gap of length v is rP v = 0^v 1, so rP 0 is the singleton [S1].
   RZ k and c_zeros_even count zero-length gaps using r1 k on the right,
   while L0 k counts raw zeros using r0 k on the left. The names c_0_0,
   c_1_0_0 and c_2_nil refer to gap lengths. *)
Local Notation r1 k := (lp [S1] k).
Local Notation r0 k := (lp [S0] k).
Local Notation rA k := (lp [S1; S0] k).
Local Notation rP v := (r0 v ++ r1 1).

Lemma lp_0 {A} (xs : list A) : lp xs 0 = [].
Proof. reflexivity. Qed.

Lemma lp_1 {A} (xs : list A) : lp xs 1 = xs.
Proof. unfold lp; cbn; apply app_nil_r. Qed.

Lemma lp_add {A} (xs : list A) a b : lp xs (a + b) = lp xs a ++ lp xs b.
Proof. unfold lp; rewrite N2Nat.inj_add, lpow_add; reflexivity. Qed.

Lemma lp_add_app {A} (xs : list A) a b l :
  lp xs a ++ lp xs b ++ l = lp xs (a + b) ++ l.
Proof. rewrite app_assoc, <- lp_add; reflexivity. Qed.

Lemma lp_pair_1 : rA 1 = r1 1 ++ r0 1.
Proof. reflexivity. Qed.

Lemma lp_pair_S m : rA (m + 1) = r1 1 ++ r0 1 ++ rA m.
Proof. rewrite N.add_comm, lp_add, lp_pair_1, <- app_assoc; reflexivity. Qed.

Lemma lp_pair_pos m : 1 <= m -> rA m = r1 1 ++ r0 1 ++ rA (m - 1).
Proof. intro Hm; rewrite <- lp_pair_S; f_equal; lia. Qed.

Ltac sym_eq_step :=
  repeat (rewrite <- app_assoc
       || rewrite app_nil_r
       || rewrite lp_0
       || rewrite lp_add_app
       || rewrite <- lp_add
       || cbn [app]).

Ltac sym_eq :=
  match goal with
  | |- ?A = ?B =>
      tryif has_evar A then fail "sym_eq: evar"
      else tryif has_evar B then fail "sym_eq: evar"
      else idtac
  end;
  sym_eq_step;
  first [ nlia | rewrite ?lp_pair_1; sym_eq_step; nlia ].

(* In transitivity tactics, p denotes -->+ and e denotes -->*.
   step uses apply and try qlia, while t uses refine. *)
Ltac pstep H := eapply progress_trans; [ apply H; try qlia | ].
Ltac epstep H := eapply evstep_progress_trans; [ apply H; try qlia | ].
Ltac pestep H := eapply progress_evstep_trans; [ apply H; try qlia | ].
Local Tactic Notation "pt" uconstr(t) := eapply progress_trans; [ refine t | ].
Local Tactic Notation "pet" uconstr(t) := eapply progress_evstep_trans; [ refine t | ].
Local Tactic Notation "et" uconstr(t) := eapply evstep_trans; [ refine t | ].
Local Tactic Notation "etp" uconstr(t) :=
  eapply evstep_trans; [ apply progress_evstep; refine t | ].

Lemma progress_conv {c1 c2 c1' c2'} :
  c1' -->+ c2' -> c1 = c1' -> c2' = c2 -> c1 -->+ c2.
Proof. intros H -> <-; exact H. Qed.

Local Tactic Notation "pt_eq" uconstr(t) :=
  eapply progress_trans; [ eapply (progress_conv t); [ f_equal; sym_eq | reflexivity ] | ].
Local Tactic Notation "pet_eq" uconstr(t) :=
  eapply progress_evstep_trans; [ eapply (progress_conv t); [ f_equal; sym_eq | reflexivity ] | ].

Definition cfgC (L R : list sym) : Q * tape :=
  (const S0 <* L) {{C}}> (R *> const S0).

Definition cfgE (U D : list sym) : Q * tape :=
  E;; (const S0 <* U) {{S0}} (D *> const S0).

Ltac cstep :=
  unfold c0, tape0, cfgC, cfgE in *;
  cbn;
  unfold lp;
  cbn;
  rewrite ?Str_app_assoc;
  start_progress.

Lemma c0_to_init : c0 -->+ cfgC (r0 1 ++ r1 1) [].
Proof. cstep. Qed.

Lemma c_nil L : cfgC L [] -->+ cfgE L (r1 2).
Proof. cstep. Qed.

Lemma c_0_nil L : cfgC L (r1 1) -->+ cfgC (r0 2 ++ L) [].
Proof. cstep. Qed.

Lemma c_0_0 L R : cfgC L (r1 2 ++ R) -->+ cfgC (rA 1 ++ L) R.
Proof. cstep. Qed.

Lemma c_1_0_nil L : cfgC L (rP 1 ++ r1 1) -->+ cfgC (r0 1 ++ rA 1 ++ r0 1 ++ L) [].
Proof. cstep. Qed.

Lemma c_1_0_0 L R : cfgC L (rP 1 ++ r1 2 ++ R) -->+ cfgC (r1 2 ++ r0 2 ++ L) R.
Proof. cstep. Qed.

Lemma c_2_nil L : cfgC L (rP 2) -->+ cfgE L [].
Proof. cstep. Qed.

Lemma e_nil D : cfgE [] D -->+ cfgC (r1 2) D.
Proof. cstep. Qed.

Lemma e_0 U D : cfgE (r0 1 ++ U) D -->+ cfgC (r1 2 ++ U) D.
Proof. cstep. Qed.

Lemma c_0_pos L k R :
  1 <= k -> cfgC L (r1 1 ++ rP k ++ R) -->+ cfgC (r0 2 ++ L) (rP (k - 1) ++ R).
Proof.
  intro; replace k with (1 + (k - 1)) at 1 by qlia.
  rewrite lp_add; cstep.
Qed.

Lemma c_1_0_pos L k R :
  1 <= k ->
  cfgC L (rP 1 ++ r1 1 ++ rP k ++ R) -->+ cfgC (r0 1 ++ rA 1 ++ r0 1 ++ L) (rP (k - 1) ++ R).
Proof.
  intro; replace k with (1 + (k - 1)) at 1 by qlia.
  rewrite lp_add; cstep.
Qed.

Lemma c_2_cons L k R : cfgC L (rP 2 ++ rP k ++ R) -->+ cfgE L (rP (k + 2) ++ R).
Proof.
  replace (k + 2) with (2 + k) by qlia; rewrite lp_add; cstep.
Qed.

Lemma c_2_0 L R : cfgC L (rP 2 ++ r1 1 ++ R) -->+ cfgE L (rP 2 ++ R).
Proof.
  replace (rP 2 ++ r1 1 ++ R) with (rP 2 ++ rP 0 ++ R) by sym_eq; apply c_2_cons.
Qed.

Lemma c_ge3 L k R :
  3 <= k -> cfgC L (rP k ++ R) -->+ cfgE L (r1 2 ++ rP (k - 3) ++ R).
Proof.
  intro; replace k with (3 + (k - 3)) at 1 by qlia.
  rewrite lp_add; cstep.
Qed.

Lemma e_sweep_ones m l r :
  E;; (l <* ([S1] ^^ m)) {{S1}} r -->+
  E;; Streams.tl l {{Streams.hd l}} ([S0] ^^ m *> S0 >> r).
Proof.
  revert r; induction m as [|m IH]; intro r; cbn [lpow app Str_app].
  - apply progress_base; eapply step_left; reflexivity.
  - eapply progress_step; [ eapply step_left; reflexivity | ].
    cbn [move_left Streams.hd Streams.tl].
    rewrite <- lpow_shift1; exact (IH (S0 >> r)).
Qed.

Lemma e_pos_0 k U D :
  1 <= k -> cfgE (r1 k ++ r0 1 ++ U) D -->+ cfgE U (rP (k - 1) ++ r1 1 ++ D).
Proof.
  intro; unfold cfgE, lp.
  replace (N.to_nat k) with (S (N.to_nat (k - 1))) by qlia.
  cbn [lpow app Str_app]; rewrite !Str_app_assoc; cbn [Str_app].
  eapply progress_step; [ eapply step_left; reflexivity | ].
  cbn [move_left Streams.hd Streams.tl].
  destruct (N.to_nat (k - 1)) as [|m]; cbn [lpow app Str_app]; [ start_progress | ].
  eapply progress_step; [ eapply step_left; reflexivity | ].
  cbn [move_left Streams.hd Streams.tl].
  rewrite <- lpow_shift1.
  exact (e_sweep_ones m (const S0 <* U << S0) (S1 >> S1 >> (D *> const S0))).
Qed.

Lemma e_pos_nil k D :
  1 <= k -> cfgE (r1 k) D -->+ cfgC (r1 2) (rP (k - 1) ++ r1 1 ++ D).
Proof.
  intro Hk.
  replace (cfgE (r1 k) D) with (cfgE (r1 k ++ r0 1 ++ []) D).
  - pstep e_pos_0; apply e_nil.
  - unfold cfgE; rewrite lp_1, app_nil_r, Str_app_assoc; cbn [Str_app].
    rewrite <- const_unfold; reflexivity.
Qed.

Lemma c_zeros_even q L R : cfgC L (r1 (2 * q) ++ R) -->* cfgC (rA q ++ L) R.
Proof.
  revert L; induction q as [|q IH] using N.peano_ind; intro L.
  - apply evstep_refl'; f_equal; sym_eq.
  - replace (r1 (2 * N.succ q) ++ R) with (r1 2 ++ r1 (2 * q) ++ R) by sym_eq.
    etp (c_0_0 L _); et (IH (rA 1 ++ L)).
    apply evstep_refl'; f_equal; sym_eq.
Qed.

Lemma c_zeros_even_pos q L R : 1 <= q -> cfgC L (r1 (2 * q) ++ R) -->+ cfgC (rA q ++ L) R.
Proof.
  intro Hq; replace (r1 (2 * q) ++ R) with (r1 2 ++ r1 (2 * (q - 1)) ++ R) by sym_eq.
  pestep c_0_0; et (c_zeros_even (q - 1) (rA 1 ++ L) R); apply evstep_refl'; f_equal; sym_eq.
Qed.

Lemma e_repA q U D : cfgE (rA q ++ U) D -->* cfgE U (r1 (2 * q) ++ D).
Proof.
  revert D; induction q as [|q IH] using N.peano_ind; intro D.
  - apply evstep_refl'; f_equal; sym_eq.
  - replace (rA (N.succ q) ++ U) with (r1 1 ++ r0 1 ++ rA q ++ U)
      by (replace (N.succ q) with (q + 1) by qlia; rewrite lp_pair_S; sym_eq).
    etp (e_pos_0 1 _ D ltac:(qlia)); et (IH (rP 0 ++ r1 1 ++ D)).
    apply evstep_refl'; f_equal; sym_eq.
Qed.

Lemma e_repA_pos q U D : 1 <= q -> cfgE (rA q ++ U) D -->+ cfgE U (r1 (2 * q) ++ D).
Proof.
  intro Hq; rewrite (lp_pair_pos q Hq), <- !app_assoc.
  pestep e_pos_0; et (e_repA (q - 1) U _); apply evstep_refl'; f_equal; sym_eq.
Qed.

(* Frame-free tape-reduction relation *)

Definition ReqDesc (R R' : list sym) : Prop :=
  forall L, exists L', cfgC L R -->+ cfgC L' R'.

(* ================================================================== *)
(* 2. Flat Non-Recursive Symbolic RLE Runner & 5 Macros                *)
(* ================================================================== *)

(* RZ counts consecutive zero gaps, each encoded by rP 0 = [S1]. *)
Inductive LTok :=
| L1 (v : N)
| L0 (k : N)
| LA (m : N).

Inductive RTok :=
| RZ (k : N)
| RN (s : bool) (c : N).

Local Notation RP v := (RN false v).
Local Notation RS c := (RN true c).

Definition rtok_eqb (x y : RTok) : bool :=
  match x, y with
  | RZ u, RZ v => u =? v
  | RN s1 u, RN s2 v => Bool.eqb s1 s2 && (u =? v)
  | _, _ => false
  end.

Lemma rtok_eqb_eq x y : rtok_eqb x y = true -> x = y.
Proof.
  destruct x as [u|s1 u], y as [v|s2 v]; cbn; intro H; splb; congruence.
Qed.

Ltac inv_rtok_eq :=
  match goal with
  | H : list_eqb rtok_eqb _ _ = true |- _ => apply (list_eqb_eq _ rtok_eqb_eq) in H; subst
  end.

Definition decLt (t : LTok) : list sym :=
  match t with
  | L1 v => r1 v
  | L0 k => r0 k
  | LA m => rA m
  end.

Fixpoint decL (L : list LTok) : list sym :=
  match L with
  | [] => []
  | t :: ts => decLt t ++ decL ts
  end.

Definition rnVal (n : N) (s : bool) (v : N) : N := if s then v + n else v.

Lemma rnVal_ge n s v : v <= rnVal n s v.
Proof. destruct s; cbn; lia. Qed.

Lemma rnVal_sub n s v k : k <= v -> rnVal n s v - k = rnVal n s (v - k).
Proof. destruct s; cbn; lia. Qed.

Lemma rnVal_add n s v k : rnVal n s v + k = rnVal n s (v + k).
Proof. destruct s; cbn; lia. Qed.

Definition decRt (n : N) (t : RTok) : list sym :=
  match t with
  | RZ k => r1 k
  | RN s v => rP (rnVal n s v)
  end.

Fixpoint decR (n : N) (R : list RTok) : list sym :=
  match R with
  | [] => []
  | t :: ts => decRt n t ++ decR n ts
  end.

Lemma decL_app Ls1 Ls2 : decL (Ls1 ++ Ls2) = decL Ls1 ++ decL Ls2.
Proof.
  induction Ls1 as [|t ts IH]; [ reflexivity | ].
  cbn [app decL]; rewrite IH, app_assoc; reflexivity.
Qed.

Lemma decR_app n R1 R2 : decR n (R1 ++ R2) = decR n R1 ++ decR n R2.
Proof.
  induction R1 as [|t ts IH]; [ reflexivity | ].
  cbn [app decR]; rewrite IH, app_assoc; reflexivity.
Qed.

Definition lCons (t : LTok) (L : list LTok) : list LTok :=
  match t with
  | L1 v => if v =? 0 then L else match L with L1 u :: r => L1 (v + u) :: r | _ => t :: L end
  | L0 k => if k =? 0 then L else match L with L0 j :: r => L0 (k + j) :: r | _ => t :: L end
  | LA m => if m =? 0 then L else match L with LA j :: r => LA (m + j) :: r | _ => t :: L end
  end.

Definition rCons (t : RTok) (R : list RTok) : list RTok :=
  match t with
  | RZ k => if k =? 0 then R else match R with RZ j :: r => RZ (k + j) :: r | _ => t :: R end
  | RN s v =>
      if negb s && (v =? 0) then
        match R with RZ j :: r => RZ (j + 1) :: r | _ => RZ 1 :: R end
      else t :: R
  end.

Arguments lCons _ _ : simpl never.
Arguments rCons _ _ : simpl never.

Lemma decL_lCons t L : decL (lCons t L) = decL (t :: L).
Proof.
  destruct t as [v|k|m]; unfold lCons;
    destruct (_ =? 0) eqn:H0; splb; try (subst; cbn [decL decLt]; sym_eq);
    destruct L as [|[?|?|?] r]; cbn [decL decLt]; try reflexivity; sym_eq.
Qed.

Lemma decR_rCons n t R : decR n (rCons t R) = decR n (t :: R).
Proof.
  destruct t as [k|[|] v]; unfold rCons; try reflexivity; cbn [negb andb];
    destruct (_ =? 0) eqn:H0; splb; subst;
    destruct R as [|[?|? ?] r]; cbn [decR decRt rnVal]; try reflexivity; sym_eq.
Qed.

Ltac tok_norm :=
  repeat (rewrite decL_app
       || rewrite decR_app
       || rewrite decL_lCons
       || rewrite decR_rCons
       || cbn [decL decLt decR decRt rnVal]);
  sym_eq.

Ltac use_prog H := eapply (progress_conv H); f_equal; tok_norm.

Inductive SymState :=
| STC (L : list LTok) (R : list RTok)
| STE (L : list LTok) (R : list RTok).

Definition symConsumeOne (allowEnd : bool) (Ls : list LTok) (Rs : list RTok)
    : option SymState :=
  match Rs with
  | [] => when allowEnd; Some (STC Ls [])
  | RN s v :: rest => when 1 <=? v; Some (STC Ls (rCons (RN s (v - 1)) rest))
  | _ => None
  end.

Definition symStepC (allowEnd : bool) (Ls : list LTok) (Rs : list RTok) : option SymState :=
  match Rs with
  | [] => when allowEnd; Some (STE Ls [RZ 2])
  | RZ k :: rest =>
      when negb (k =? 0);
      if k mod 2 =? 0 then Some (STC (lCons (LA (k / 2)) Ls) rest)
      else if k =? 1 then symConsumeOne allowEnd (lCons (L0 2) Ls) rest
      else Some (STC (lCons (LA (k / 2)) Ls) (RZ 1 :: rest))
  | RN s v :: rest =>
      if 3 <=? v then Some (STE Ls (rCons (RZ 2) (rCons (RN s (v - 3)) rest)))
      else when negb s;
      if v =? 1 then
        match rest with
        | RZ k :: r2 =>
            if k =? 1 then
              symConsumeOne allowEnd (lCons (L0 1) (lCons (LA 1) (lCons (L0 1) Ls))) r2
            else when 2 <=? k;
              Some (STC (lCons (L1 2) (lCons (L0 2) Ls)) (rCons (RZ (k - 2)) r2))
        | _ => None
        end
      else when v =? 2;
        match rest with
        | [] => when allowEnd; Some (STE Ls [])
        | RZ k :: r2 =>
            when 1 <=? k; Some (STE Ls (RP 2 :: rCons (RZ (k - 1)) r2))
        | RN s2 v2 :: r2 => Some (STE Ls (RN s2 (v2 + 2) :: r2))
        end
  end.

Definition symStepE (allowEnd : bool) (Ls : list LTok) (Rs : list RTok) : option SymState :=
  match Ls with
  | [] => when allowEnd; Some (STC [L1 2] Rs)
  | L0 z :: r =>
      when 1 <=? z; Some (STC (lCons (L1 2) (lCons (L0 (z - 1)) r)) Rs)
  | LA m :: r =>
      when 1 <=? m; Some (STE r (rCons (RZ (2 * m)) Rs))
  | L1 v :: r =>
      when negb (v =? 0);
      match r with
      | [] => when allowEnd; Some (STC [L1 2] (rCons (RP (v - 1)) (rCons (RZ 1) Rs)))
      | L0 z :: r' =>
          when 1 <=? z;
          Some (STE (lCons (L0 (z - 1)) r') (rCons (RP (v - 1)) (rCons (RZ 1) Rs)))
      | LA m :: r' =>
          when 1 <=? m;
          Some (STE (lCons (LA (m - 1)) r') (rCons (RP v) (rCons (RZ 1) Rs)))
      | L1 _ :: _ => None
      end
  end.

Definition symStep (allowEnd : bool) (st : option SymState) : option SymState :=
  let? state := st in
  match state with
  | STC Ls Rs => symStepC allowEnd Ls Rs
  | STE Ls Rs => symStepE allowEnd Ls Rs
  end.

Definition symRun (allowEnd : bool) (sw : positive) (L : list LTok) (R : list RTok)
    : option SymState :=
  Pos.iter (symStep allowEnd) (Some (STC L R)) sw.

Definition stCfg (n : N) (Lt W : list sym) (st : SymState) : Q * tape :=
  match st with
  | STC Ls Rs => cfgC (decL Ls ++ Lt) (decR n Rs ++ W)
  | STE Ls Rs => cfgE (decL Ls ++ Lt) (decR n Rs ++ W)
  end.

Definition symRel (allowEnd : bool) (st1 st2 : option SymState) : Prop :=
  match st1, st2 with
  | _, None => True
  | None, Some _ => False
  | Some s1, Some s2 =>
      forall n Lt W,
        (allowEnd = true -> Lt = [] /\ W = []) -> stCfg n Lt W s1 -->+ stCfg n Lt W s2
  end.

Lemma symRel_when ae s (b : bool) k :
  (b = true -> symRel ae s k) -> symRel ae s (when b; k).
Proof. destruct b; intro H; [ exact (H eq_refl) | destruct s; exact I ]. Qed.

Ltac sym_when H := apply symRel_when; intro H; splb.

Lemma symConsumeOne_sound ae Li Lo prefix R :
  (forall n Lt, cfgC (decL Li ++ Lt) (decR n prefix) -->+ cfgC (decL Lo ++ Lt) []) ->
  (forall n Lt k W, 1 <= k ->
     cfgC (decL Li ++ Lt) (decR n prefix ++ rP k ++ W) -->+
     cfgC (decL Lo ++ Lt) (rP (k - 1) ++ W)) ->
  symRel ae (Some (STC Li (prefix ++ R))) (symConsumeOne ae Lo R).
Proof.
  intros Hnil Hpos; destruct R as [|[|s v] rest]; cbn [symConsumeOne]; try exact I.
  - sym_when Hae.
    intros n Lt W HW; destruct (HW Hae) as [_ ->]; cbn [stCfg].
    use_prog (Hnil n Lt).
  - sym_when Hv.
    intros n Lt W _; cbn [stCfg]; rewrite decR_app, decR_rCons.
    cbn [decR decRt]; rewrite <- rnVal_sub by lia.
    use_prog (Hpos n Lt (rnVal n s v) (decR n rest ++ W)
                (N.le_trans _ _ _ Hv (rnVal_ge n s v))).
Qed.

Lemma symStepC_sound allowEnd L R :
  symRel allowEnd (Some (STC L R)) (symStepC allowEnd L R).
Proof.
  destruct R as [|[k|s v] rest]; cbn [symStepC].
  - sym_when Hae.
    intros n Lt W HW; destruct (HW Hae) as [_ ->]; apply c_nil.
  - sym_when Hk0.
    destruct (k mod 2 =? 0) eqn:Hmod; splb.
    + intros n Lt W _; cbn [stCfg].
      use_prog (c_zeros_even_pos (k / 2) (decL L ++ Lt) (decR n rest ++ W) ltac:(qlia)).
    + destruct (k =? 1) eqn:Hk1; splb.
      * subst k; apply (symConsumeOne_sound _ _ _ [RZ 1] rest).
        -- intros n Lt; use_prog (c_0_nil (decL L ++ Lt)).
        -- intros n Lt k W Hk; use_prog (c_0_pos (decL L ++ Lt) k W Hk).
      * intros n Lt W _; cbn [stCfg].
        use_prog (c_zeros_even_pos (k / 2) (decL L ++ Lt)
                    (r1 1 ++ decR n rest ++ W) ltac:(qlia)).
  - destruct (3 <=? v) eqn:Hv3.
    + splb.
      intros n Lt W _; cbn [stCfg decR decRt].
      repeat (rewrite decR_rCons || cbn [decR decRt]); rewrite <- rnVal_sub by lia.
      use_prog (c_ge3 (decL L ++ Lt) (rnVal n s v) (decR n rest ++ W)
                  (N.le_trans _ _ _ Hv3 (rnVal_ge n s v))).
    + sym_when Hs; subst s.
      destruct (v =? 1) eqn:Hv1.
      * splb; subst v.
        destruct rest as [|[k|? ?] r2]; try exact I.
        destruct (k =? 1) eqn:Hk1; splb.
        -- subst k; apply (symConsumeOne_sound _ _ _ [RP 1; RZ 1] r2).
           ++ intros n Lt; use_prog (c_1_0_nil (decL L ++ Lt)).
           ++ intros n Lt k W Hk; use_prog (c_1_0_pos (decL L ++ Lt) k W Hk).
        -- sym_when Hk2.
           intros n Lt W _; cbn [stCfg].
           use_prog (c_1_0_0 (decL L ++ Lt) (r1 (k - 2) ++ decR n r2 ++ W)).
      * sym_when Hv2; subst v.
        destruct rest as [|[k|s2 v2] r2].
        -- sym_when Hae.
           intros n Lt W HW; destruct (HW Hae) as [_ ->]; cbn [stCfg].
           use_prog (c_2_nil (decL L ++ Lt)).
        -- sym_when Hk1.
           intros n Lt W _; cbn [stCfg].
           use_prog (c_2_0 (decL L ++ Lt) (r1 (k - 1) ++ decR n r2 ++ W)).
        -- intros n Lt W _; cbn [stCfg decR decRt]; rewrite <- rnVal_add.
           use_prog (c_2_cons (decL L ++ Lt) (rnVal n s2 v2) (decR n r2 ++ W)).
Qed.

Lemma symStepE_sound allowEnd L R :
  symRel allowEnd (Some (STE L R)) (symStepE allowEnd L R).
Proof.
  destruct L as [|[v|z|m] r]; cbn [symStepE].
  - sym_when Hae.
    intros n Lt W HW; destruct (HW Hae) as [-> _]; apply e_nil.
  - sym_when Hv.
    destruct r as [|[|z|m] r']; try exact I.
    + sym_when Hae.
      intros n Lt W HW; destruct (HW Hae) as [-> _]; cbn [stCfg].
      use_prog (e_pos_nil v (decR n R ++ W) ltac:(lia)).
    + sym_when Hz.
      intros n Lt W _; cbn [stCfg].
      use_prog (e_pos_0 v (r0 (z - 1) ++ decL r' ++ Lt) (decR n R ++ W) ltac:(lia)).
    + sym_when Hm.
      intros n Lt W _; cbn [stCfg decL decLt]; rewrite (lp_pair_pos m Hm).
      use_prog (e_pos_0 (v + 1) (rA (m - 1) ++ decL r' ++ Lt) (decR n R ++ W) ltac:(lia)).
  - sym_when Hz.
    intros n Lt W _; cbn [stCfg].
    use_prog (e_0 (r0 (z - 1) ++ decL r ++ Lt) (decR n R ++ W)).
  - sym_when Hm.
    intros n Lt W _; cbn [stCfg].
    use_prog (e_repA_pos m (decL r ++ Lt) (decR n R ++ W) Hm).
Qed.

Lemma symStep_sound allowEnd st : symRel allowEnd st (symStep allowEnd st).
Proof.
  destruct st as [[L R | L R]|]; [ apply symStepC_sound | apply symStepE_sound | exact I ].
Qed.

Lemma symRun_sound allowEnd sw Li Ri Le Re :
  symRun allowEnd sw Li Ri = Some (STC Le Re) ->
  forall n Lt W,
    (allowEnd = true -> Lt = [] /\ W = []) ->
    cfgC (decL Li ++ Lt) (decR n Ri ++ W) -->+ cfgC (decL Le ++ Lt) (decR n Re ++ W).
Proof.
  intro H.
  assert (Htr : forall x y z, symRel allowEnd x y -> symRel allowEnd y z -> symRel allowEnd x z).
  { intros [s1|] [s2|] [s3|]; cbn [symRel]; try tauto.
    intros H1 H2 n Lt W HW; pt (H1 n Lt W HW); exact (H2 n Lt W HW). }
  assert (Hiter : forall x, symRel allowEnd x (Pos.iter (symStep allowEnd) x sw)).
  { clear H; induction sw as [p IH|p IH|]; intro x; cbn [Pos.iter].
    - eapply Htr; [ eapply Htr; apply IH | apply symStep_sound ].
    - eapply Htr; apply IH.
    - apply symStep_sound. }
  pose proof (Hiter (Some (STC Li Ri))) as Hr; unfold symRun in H; rewrite H in Hr; exact Hr.
Qed.

(* Macro checkers & 5 kernel-checked macros *)

Definition P0T : list RTok := [RP 1; RZ 19; RP 2; RZ 92].
Definition P0 : list sym := rP 1 ++ r1 19 ++ rP 2 ++ r1 92.

Lemma decR_P0T n : decR n P0T = P0.
Proof. unfold P0T, P0; tok_norm. Qed.

Definition checkReq (ae : bool) (sw : positive) (Li : list LTok) (Ri Re : list RTok) : bool :=
  match symRun ae sw Li Ri with
  | Some (STC _ Ro) => list_eqb rtok_eqb Ro Re
  | _ => false
  end.

Lemma checkReq_sound ae sw Li Ri Re :
  checkReq ae sw Li Ri Re = true ->
  exists Lo,
    forall n Lt W,
      (ae = true -> Lt = [] /\ W = []) ->
      cfgC (decL Li ++ Lt) (decR n Ri ++ W) -->+ cfgC (decL Lo ++ Lt) (decR n Re ++ W).
Proof.
  unfold checkReq; destruct (symRun ae sw Li Ri) as [[Lo Ro | Lo Ro]|] eqn:Hr; try discriminate.
  intro H; inv_rtok_eq.
  exists Lo; exact (symRun_sound ae sw Li Ri Lo Re Hr).
Qed.

Lemma checkReq_desc sw Ri Re :
  checkReq false sw [] Ri Re = true ->
  forall n W, ReqDesc (decR n Ri ++ W) (decR n Re ++ W).
Proof.
  intro H; destruct (checkReq_sound false sw [] Ri Re H) as [Lo Hs].
  intros n W L; exists (decL Lo ++ L); exact (Hs n L W ltac:(discriminate)).
Qed.

Definition checkZZ (sw : positive) (Ri Re : list RTok) : bool :=
  match symRun false sw [L0 2] Ri with
  | Some (STC [L1 v] Ro) => (v =? 2) && list_eqb rtok_eqb Ro Re
  | _ => false
  end.

Lemma checkZZ_sound sw Ri Re :
  checkZZ sw Ri Re = true ->
  forall n W T, cfgC (r0 2 ++ T) (decR n Ri ++ W) -->+ cfgC (r1 2 ++ T) (decR n Re ++ W).
Proof.
  unfold checkZZ.
  destruct (symRun false sw [L0 2] Ri) as [[Lo Ro | Lo Ro]|] eqn:Hr; try discriminate.
  destruct Lo as [|[v| | ] [|head tail]]; try discriminate.
  intro H; splb; inv_rtok_eq.
  intros n W T; pose proof (symRun_sound false sw [L0 2] Ri [L1 2] Re Hr n T W ltac:(discriminate))
    as Hs; cbn [decL decLt] in Hs; exact Hs.
Qed.

Definition R_wrap1 : list RTok := [RP 1; RZ 15; RP 2; RZ 3; RP 92; RZ 1; RP 2].

(* Counters and values shared by the symbolic macros and the certificate. *)
Definition base_z : N := 55.
Definition base_value : N := 646.
Definition blank_z : N := 3407.
Definition blank_value : N := 10702.

(* Check the two call frames and the return that rebuilds P0 for p0_stage1_ev. *)
Definition checkP0Stages (sw1 sw2 sw3 : positive) : bool :=
  match symRun false sw1 [] R_wrap1 with
  | Some (STC (LA a1 :: L0 z1 :: T1) Ro1) =>
      list_eqb rtok_eqb Ro1 [RP 1] && (1 <=? a1) && (2 <=? z1) &&
      let left := lCons (L1 2) (lCons (L0 (z1 - 1)) T1) in
      let right := [RZ (2 * (a1 - 1)); RP 284; RZ 1; RP 2] in
      match symRun false sw2 left right with
      | Some (STC (L0 z2 :: LA a2 :: L0 z3 :: T2) Ro2) =>
          list_eqb rtok_eqb Ro2 [RP 1] && (z2 =? 1) && (a2 =? 1) && (z3 =? 1) &&
          checkReq false sw3 (lCons (L1 2) T2) [RZ 2; RS 671; RZ 1; RP 2]
            (P0T ++ [RP base_z; RZ 1; RP 2; RZ base_value; RS 3; RZ 1; RP 2])
      | _ => false
      end
  | _ => false
  end.

Lemma macro_blank :
  checkReq true 61086%positive [L0 1; L1 1] []
    (P0T ++ [RP blank_z; RZ 1; RP 2; RZ blank_value]) = true.
Proof. vm_check_eq. Qed.

Lemma macro_p0_1 :
  checkZZ 23%positive [RP 1; RZ 3; RS 16] [RP 3; RZ 1; RP 2; RZ 10; RS 3] = true.
Proof. vm_check_eq. Qed.

Lemma macro_p0_2 :
  checkZZ 122%positive
    [RP 1; RZ 5; RP 2; RZ 10; RS 43]
    [RP 3; RZ 7; RP 2; RZ 10; RP 2; RZ 33; RS 3] = true.
Proof. vm_check_eq. Qed.

Lemma macro_p0_3 :
  checkReq false 480%positive []
    [RP 1; RZ 11; RP 2; RZ 10; RP 2; RZ 33; RS 109]
    (P0T ++ [RS 3]) = true.
Proof. vm_check_eq. Qed.

Lemma macro_p0_stages : checkP0Stages 282%positive 889%positive 2903%positive = true.
Proof. vm_check_eq. Qed.

(* ================================================================== *)
(* 3. Specialized Frames, Phi, Paired Guards & guardTail_complete      *)
(* ================================================================== *)

Definition F (p k : N) (L : list sym) : list sym :=
  r1 (p + 1) ++ r0 1 ++ rA k ++ r0 1 ++ L.

Lemma eDrain_frame p k L D :
  cfgE (F p k L) D -->+ cfgC (r1 2 ++ L) (r1 (2 * k) ++ rP p ++ r1 1 ++ D).
Proof.
  unfold F; pstep e_pos_0; replace (p + 1 - 1) with p by qlia.
  epstep e_repA; apply e_0.
Qed.

Definition CScanAllA (R : list sym) (q : N) (D : list sym) : Prop :=
  forall L, cfgC L R -->+ cfgE (rA q ++ L) D.

Lemma cScanAllA_0 R D : (forall L, cfgC L R -->+ cfgE L D) -> CScanAllA R 0 D.
Proof. intros H L; rewrite lp_0; exact (H L). Qed.

Definition PhiStep (R R' : list sym) : Prop :=
  exists q D, CScanAllA R q D /\ R' = r1 (2 * q) ++ D.

Inductive PhiStepNat : nat -> list sym -> list sym -> Prop :=
| PSN_0 R : PhiStepNat 0%nat R R
| PSN_S n R1 R2 R3 : PhiStep R1 R2 -> PhiStepNat n R2 R3 -> PhiStepNat (S n) R1 R3.

Definition PhiStepN (m : N) (R R' : list sym) : Prop := PhiStepNat (N.to_nat m) R R'.

Lemma phiStep_1 {R1 R2} : PhiStep R1 R2 -> PhiStepN 1 R1 R2.
Proof. intro; econstructor; [ eauto | constructor ]. Qed.

Lemma phiStepN_0_inv R R' : PhiStepN 0 R R' -> R = R'.
Proof. intro H; inversion H; reflexivity. Qed.

Lemma phiStepN_1_inv R R' : PhiStepN 1 R R' -> PhiStep R R'.
Proof.
  intro H; inversion H as [|? ? R1 ? Hp H0]; subst.
  apply phiStepN_0_inv in H0; now subst R1.
Qed.

Lemma phiStepN_succ_inv n R R' :
  PhiStepN (1 + n) R R' -> exists R1, PhiStep R R1 /\ PhiStepN n R1 R'.
Proof.
  unfold PhiStepN; rewrite N2Nat.inj_add.
  intro H; inversion H; subst; eauto.
Qed.

Lemma phiStepN_add a b R1 R2 R3 :
  PhiStepN a R1 R2 -> PhiStepN b R2 R3 -> PhiStepN (a + b) R1 R3.
Proof.
  unfold PhiStepN; rewrite N2Nat.inj_add.
  induction 1; intro Hb; [ exact Hb | econstructor; eauto ].
Qed.

Lemma phiStepN_split a b R1 R3 :
  PhiStepN (a + b) R1 R3 -> exists R2, PhiStepN a R1 R2 /\ PhiStepN b R2 R3.
Proof.
  unfold PhiStepN; rewrite N2Nat.inj_add; revert R1.
  induction (N.to_nat a) as [|k IH]; intros R1 H.
  - exists R1; split; [ constructor | exact H ].
  - inversion H as [|? ? R2 ? Hp Hr]; subst.
    destruct (IH R2 Hr) as (Rm & Ha & Hb).
    exists Rm; split; [ econstructor; eauto | exact Hb ].
Qed.

Lemma cScanAllA_even_pad m R q D :
  CScanAllA R q D -> CScanAllA (r1 (2 * m) ++ R) (q + m) D.
Proof.
  intros HR L; epstep c_zeros_even.
  replace (rA (q + m) ++ L) with (rA q ++ rA m ++ L) by sym_eq; exact (HR (rA m ++ L)).
Qed.

Lemma phiStep_even_pad m R R' :
  PhiStep R R' -> PhiStep (r1 (2 * m) ++ R) (r1 (2 * m) ++ R').
Proof.
  intros (q & D & Hc & ->).
  exists (q + m), D; split; [ exact (cScanAllA_even_pad m R q D Hc) | sym_eq ].
Qed.

Lemma phiStepN_even_pad n m R R' :
  PhiStepN n R R' -> PhiStepN n (r1 (2 * m) ++ R) (r1 (2 * m) ++ R').
Proof.
  unfold PhiStepN; induction 1; [ constructor | ].
  econstructor; [ apply phiStep_even_pad; eauto | exact IHPhiStepNat ].
Qed.

Lemma phiStepN_shift d (f : N -> list sym) m :
  (forall k, PhiStep (f (k + 1)) (r1 (2 * d) ++ f k)) ->
  PhiStepN m (f m) (r1 (2 * (d * m)) ++ f 0).
Proof.
  intro Hs; induction m as [|m IH] using N.peano_ind.
  - rewrite !N.mul_0_r, lp_0; constructor.
  - replace (N.succ m) with (1 + m) by qlia.
    eapply phiStepN_add.
    + replace (1 + m) with (m + 1) by qlia; apply phiStep_1, Hs.
    + replace (r1 (2 * (d * (1 + m))) ++ f 0)
        with (r1 (2 * d) ++ r1 (2 * (d * m)) ++ f 0) by sym_eq.
      exact (phiStepN_even_pad m d _ _ IH).
Qed.

Lemma phiStepN_counter m q r W :
  PhiStepN m (r1 (2 * q) ++ rP (r + 3 * m) ++ W) (r1 (2 * q + 2 * m) ++ rP r ++ W).
Proof.
  replace (r1 (2 * q + 2 * m) ++ rP r ++ W)
    with (r1 (2 * q) ++ r1 (2 * (1 * m)) ++ rP (r + 3 * 0) ++ W) by sym_eq.
  apply phiStepN_even_pad, (phiStepN_shift 1 (fun k => rP (r + 3 * k) ++ W) m).
  intro k; exists 0, (r1 2 ++ rP (r + 3 * k) ++ W); split; [ | sym_eq ].
  apply cScanAllA_0; intro L.
  replace (r + 3 * k) with (r + 3 * (k + 1) - 3) by qlia; apply c_ge3; qlia.
Qed.

Lemma phiStep_two_0 q W :
  PhiStep (r1 (2 * q) ++ rP 2 ++ r1 1 ++ W) (r1 (2 * q) ++ rP 2 ++ W).
Proof.
  apply phiStep_even_pad.
  exists 0, (rP 2 ++ W); split; [ exact (cScanAllA_0 _ _ (fun L => c_2_0 L W)) | sym_eq ].
Qed.

Lemma phiStepN_two_zeros m q r W :
  PhiStepN m (r1 (2 * q) ++ rP 2 ++ r1 (r + m) ++ W) (r1 (2 * q) ++ rP 2 ++ r1 r ++ W).
Proof.
  replace (rP 2 ++ r1 r ++ W)
    with (r1 (2 * (0 * m)) ++ rP 2 ++ r1 (r + 0) ++ W) by sym_eq.
  apply phiStepN_even_pad, (phiStepN_shift 0 (fun k => rP 2 ++ r1 (r + k) ++ W) m).
  intro k; exists 0, (rP 2 ++ r1 (r + k) ++ W); split; [ | sym_eq ].
  apply cScanAllA_0; intro L; use_prog (c_2_0 L (r1 (r + k) ++ W)).
Qed.

Lemma phiStep_two_pos q k W :
  PhiStep (r1 (2 * q) ++ rP 2 ++ rP k ++ W) (r1 (2 * q) ++ rP (k + 2) ++ W).
Proof.
  apply phiStep_even_pad.
  exists 0, (rP (k + 2) ++ W); split;
    [ exact (cScanAllA_0 _ _ (fun L => c_2_cons L k W)) | sym_eq ].
Qed.

Definition guardL (b : N) (T : list sym) : list sym :=
  r1 2 ++ r0 1 ++ rA b ++ r1 2 ++ r0 2 ++ T.

Definition guardTail (b : N) (T : list sym) : list sym :=
  if b =? 0 then r1 1 ++ r0 2 ++ r1 2 ++ T
  else r0 1 ++ rA (b - 1) ++ r1 2 ++ r0 2 ++ r1 2 ++ T.

Lemma eDrain_guard p k L D :
  cfgE (r1 (p + 1) ++ r0 1 ++ rA k ++ r1 2 ++ r0 2 ++ L) D -->+
  cfgC (r1 2 ++ L) (rP 1 ++ r1 (2 * k + 1) ++ rP p ++ r1 1 ++ D).
Proof.
  pstep e_pos_0; epstep e_repA.
  replace (r1 2 ++ r0 2 ++ L) with (r1 2 ++ r0 1 ++ r0 1 ++ L) by sym_eq.
  pstep e_pos_0; pestep e_0; apply evstep_refl'; f_equal; sym_eq.
Qed.

Lemma e_guardL b q T D :
  cfgE (rA q ++ guardL b T) D -->+
  cfgC (r1 2 ++ T) (rP 1 ++ r1 (2 * b + 1) ++ rP 1 ++ r1 (2 * q + 1) ++ D).
Proof. epstep e_repA; unfold guardL; use_prog (eDrain_guard 1 b T (r1 (2 * q) ++ D)). Qed.

Lemma guard_pair_sweep b T R R1 R2 :
  PhiStep R R1 ->
  PhiStep R1 R2 ->
  cfgC (guardL (b + 1) T) R -->+ cfgC (guardL b (r1 2 ++ T)) (r1 2 ++ R2).
Proof.
  intros (q1 & D1 & Hc1 & ->) (q2 & D2 & Hc2 & ->).
  pt (Hc1 (guardL (b + 1) T)); pstep e_guardL.
  pt_eq (c_1_0_0 (r1 2 ++ T) (r1 (2 * b) ++ r1 1 ++ rP 1 ++ r1 1 ++ r1 (2 * q1) ++ D1)).
  epstep c_zeros_even; pstep c_0_pos; change (1 - 1) with 0.
  replace (rP 0 ++ r1 1 ++ r1 (2 * q1) ++ D1)
    with (r1 (2 * 1) ++ r1 (2 * q1) ++ D1) by sym_eq.
  pt (cScanAllA_even_pad 1 _ _ _ Hc2 _); epstep e_repA.
  replace (r0 2 ++ rA b ++ r1 2 ++ r0 2 ++ r1 2 ++ T)
    with (r0 1 ++ r0 1 ++ rA b ++ r1 2 ++ r0 2 ++ r1 2 ++ T) by sym_eq.
  pestep e_0; apply evstep_refl'; f_equal; unfold guardL; sym_eq.
Qed.

Lemma guard_pairs j b T R R' :
  PhiStepN (2 * j) R R' ->
  cfgC (guardL (b + j) T) R -->* cfgC (guardL b (r1 (2 * j) ++ T)) (r1 (2 * j) ++ R').
Proof.
  revert b T R R'; induction j as [|j IH] using N.peano_ind; intros b T R R' H.
  - apply phiStepN_0_inv in H; subst R'; apply evstep_refl'; f_equal; unfold guardL; sym_eq.
  - replace (2 * N.succ j) with (1 + (1 + 2 * j)) in H by lia.
    destruct (phiStepN_succ_inv (1 + 2 * j) R R' H) as (R1 & Hp1 & H2).
    destruct (phiStepN_succ_inv (2 * j) R1 R' H2) as (R2 & Hp2 & Hrest).
    replace (b + N.succ j) with ((b + j) + 1) by qlia.
    etp (guard_pair_sweep (b + j) T R R1 R2 Hp1 Hp2).
    et (IH b (r1 2 ++ T) (r1 2 ++ R2) (r1 2 ++ R') (phiStepN_even_pad (2 * j) 1 R2 R' Hrest)).
    apply evstep_refl'; f_equal; unfold guardL; sym_eq.
Qed.

Lemma guardTail0_complete T R R' :
  PhiStep R R' ->
  cfgC (r1 2 ++ guardTail 0 T) R -->+ cfgC (r1 4 ++ T) (rP 2 ++ r1 1 ++ R').
Proof.
  intros (q & D & Hc & ->); unfold guardTail; cbn [N.eqb].
  pt (Hc _); epstep e_repA.
  replace (r1 2 ++ r1 1 ++ r0 2 ++ r1 2 ++ T) with (r1 3 ++ r0 1 ++ r0 1 ++ r1 2 ++ T) by sym_eq.
  pstep e_pos_0; pestep e_0; apply evstep_refl'; f_equal; sym_eq.
Qed.

Lemma guard_complete b T R R' :
  PhiStepN (2 * b + 3) R R' ->
  cfgC (guardL b T) R -->+ cfgC (r1 (2 * b + 4) ++ T) (rP 2 ++ r1 (2 * b + 3) ++ R').
Proof.
  intro H; destruct (phiStepN_split (2 * b) 3 R R' H) as (Rm & H1 & H2).
  destruct (phiStepN_succ_inv 2 Rm R' H2) as (R1 & Hp1 & Hs1).
  destruct (phiStepN_succ_inv 1 R1 R' Hs1) as (R2 & Hp2 & Hp3).
  apply phiStepN_1_inv in Hp3.
  destruct Hp1 as (q1 & D1 & Hc1 & ->), Hp2 as (q2 & D2 & Hc2 & ->).
  replace b with (0 + b) at 1 by qlia.
  epstep (guard_pairs b 0 T R Rm H1).
  pt (cScanAllA_even_pad b _ _ _ Hc1 _); pstep e_guardL.
  pt_eq (c_1_0_pos (r1 2 ++ r1 (2 * b) ++ T) 1 (r1 1 ++ r1 (2 * b) ++ r1 (2 * q1) ++ D1)
           (N.le_refl 1)).
  change (1 - 1) with 0.
  replace (rP 0 ++ r1 1 ++ r1 (2 * b) ++ r1 (2 * q1) ++ D1)
    with (r1 (2 * (b + 1)) ++ r1 (2 * q1) ++ D1) by sym_eq.
  pt (cScanAllA_even_pad (b + 1) _ _ _ Hc2 _); epstep e_repA; pstep e_0.
  pose proof (guardTail0_complete (r1 (2 * b) ++ T) _ _
                (phiStep_even_pad (b + 1) _ _ Hp3)) as Htail.
  unfold guardTail in Htail; cbn [N.eqb] in Htail; pet_eq Htail.
  apply evstep_refl'; f_equal; sym_eq.
Qed.

Lemma guardTail_complete b' T R R' :
  PhiStepN (2 * b' + 1) R R' ->
  cfgC (r1 2 ++ guardTail b' T) R -->+ cfgC (r1 (2 * b' + 4) ++ T) (rP 2 ++ r1 (2 * b' + 1) ++ R').
Proof.
  intro H; unfold guardTail; destruct (b' =? 0) eqn:Hb; splb.
  - subst b'; exact (guardTail0_complete T R R' (phiStepN_1_inv R R' H)).
  - replace (2 * b' + 1) with (2 * (b' - 1) + 3) in H by qlia.
    pose proof (guard_complete (b' - 1) (r1 2 ++ T) R R' H) as Hguard.
    unfold guardL in Hguard; pet_eq Hguard.
    apply evstep_refl'; f_equal; sym_eq.
Qed.

Lemma odd_gap_birth_pos b z L W :
  cfgC L (rP 1 ++ r1 (2 * b + 3) ++ rP (z + 4) ++ W) -->+ cfgC (guardL b L) (r1 2 ++ rP z ++ W).
Proof.
  pt_eq (c_1_0_0 L (r1 (2 * b) ++ r1 1 ++ rP (z + 4) ++ W)).
  epstep c_zeros_even; pstep c_0_pos; pstep c_ge3.
  unfold guardL; use_prog (e_0 (r0 1 ++ rA b ++ r1 2 ++ r0 2 ++ L) (r1 2 ++ rP z ++ W)).
Qed.

Lemma boundary_common b q T R_after :
  cfgC (guardL b T) (r1 (2 * q) ++ rP 4 ++ R_after) -->+
  cfgC (rA (q + 2) ++ r0 1 ++ guardTail b T) (rP 1 ++ R_after).
Proof.
  epstep c_zeros_even; pstep c_ge3; change (4 - 3) with 1; pstep e_guardL.
  unfold guardTail; destruct (b =? 0) eqn:Hb; splb;
  [ subst b;
    pet_eq (c_1_0_pos (r1 2 ++ T) 1 (r1 (2 * q + 3) ++ rP 1 ++ R_after) (N.le_refl 1))
  | pt_eq (c_1_0_0 (r1 2 ++ T)
             (r1 (2 * (b - 1)) ++ r1 1 ++ rP 1 ++ r1 (2 * q + 3) ++ rP 1 ++ R_after));
    epstep c_zeros_even; pestep c_0_pos ].
  all: change (1 - 1) with 0;
    replace (rP 0 ++ r1 (2 * q + 3) ++ rP 1 ++ R_after)
      with (r1 (2 * (q + 2)) ++ rP 1 ++ R_after) by sym_eq;
    et (c_zeros_even _ _ _); apply evstep_refl'; f_equal; sym_eq.
Qed.

Lemma c_1_even_zeros_W h L W D :
  1 <= h ->
  CScanAllA W 0 D ->
  cfgC L (rP 1 ++ r1 (2 * h) ++ W) -->+ cfgC (r1 2 ++ L) (rP 1 ++ r1 (2 * h - 1) ++ D).
Proof.
  intros Hh HW.
  pt_eq (c_1_0_0 L (r1 (2 * (h - 1)) ++ W)).
  epstep c_zeros_even; pt (HW _); rewrite lp_0; cbn [app]; epstep e_repA.
  replace (r1 2 ++ r0 2 ++ L) with (r1 2 ++ r0 1 ++ r0 1 ++ L) by sym_eq.
  pstep e_pos_0; pestep e_0; apply evstep_refl'; f_equal; sym_eq.
Qed.

Lemma boundary_two_sweep_eps0 b q h T W D :
  1 <= h ->
  CScanAllA W 0 D ->
  cfgC (guardL b T) (r1 (2 * q) ++ rP 4 ++ r1 (2 * h) ++ W) -->+
  cfgC (F 2 (q + 1) (guardTail b T)) (rP 1 ++ r1 (2 * h - 1) ++ D).
Proof.
  intros Hh HW; pstep boundary_common; pet (c_1_even_zeros_W h _ W D Hh HW).
  apply evstep_refl'; f_equal; unfold F.
  rewrite (lp_pair_pos (q + 2) ltac:(lia)); sym_eq.
Qed.

Lemma boundary_two_sweep_eps1 b q h T W D :
  1 <= h ->
  CScanAllA W 0 D ->
  cfgC (guardL b T) (r1 (2 * q) ++ rP 4 ++ r1 1 ++ rP 2 ++ r1 (2 * h) ++ W) -->+
  cfgC (F 1 1 (rA (q + 2) ++ r0 1 ++ guardTail b T)) (rP 1 ++ r1 (2 * h - 1) ++ D).
Proof.
  intros Hh HW; pstep boundary_common; pstep c_1_0_pos; change (2 - 1) with 1.
  pet (c_1_even_zeros_W h _ W D Hh HW); apply evstep_refl.
Qed.

Lemma c_odd_two_ge3 a L W :
  cfgC L (rP 1 ++ r1 (2 * a + 3) ++ rP 2 ++ W) -->+
  cfgC (r0 2 ++ rA a ++ r1 2 ++ r0 2 ++ L) (rP 1 ++ W).
Proof.
  pt_eq (c_1_0_0 L (r1 (2 * a) ++ r1 1 ++ rP 2 ++ W)).
  epstep c_zeros_even; pestep c_0_pos; apply evstep_refl.
Qed.

Lemma fused_counter2_d4 a W V :
  (forall T, cfgC (r0 2 ++ T) (rP 1 ++ W) -->+ cfgC (r1 2 ++ T) (rP 3 ++ r1 1 ++ V)) ->
  forall L,
    cfgC L (rP 1 ++ r1 (2 * a + 5) ++ rP 2 ++ W) -->+
    cfgC (r1 2 ++ L) (rP 1 ++ r1 (2 * a + 1) ++ rP 2 ++ r1 5 ++ V).
Proof.
  intros Hchild L; replace (2 * a + 5) with (2 * (a + 1) + 3) by qlia.
  pstep c_odd_two_ge3; pt (Hchild _); pstep c_ge3; change (3 - 3) with 0.
  rewrite lp_pair_S; use_prog (eDrain_guard 2 a L (r1 4 ++ V)).
Qed.

Lemma p0_reconstruct a n W :
  ReqDesc (rP 1 ++ r1 (2 * a + 9) ++ rP 2 ++ r1 3 ++ rP (n + 162) ++ W)
          (P0 ++ rP (n + 3) ++ W).
Proof.
  pose proof (checkZZ_sound _ _ _ macro_p0_1) as H1.
  pose proof (checkZZ_sound _ _ _ macro_p0_2) as H2.
  pose proof (checkReq_desc _ _ _ macro_p0_3) as H3.
  intro L.
  assert (Hpre : exists L1,
    cfgC (r1 2 ++ r1 2 ++ L)
         (rP 1 ++ r1 (2 * a + 1) ++ rP 2 ++ r1 11 ++ rP 2 ++ r1 10 ++ rP 2 ++ r1 33 ++
          rP (109 + n) ++ W) -->+
    cfgC L1
         (rP 1 ++ r1 11 ++ rP 2 ++ r1 10 ++ rP 2 ++ r1 33 ++ rP (109 + n) ++ W)).
  { destruct (N.eq_dec a 0) as [-> | Ha].
    - eexists; rewrite N.mul_0_r, N.add_0_l; pestep c_1_0_pos; apply evstep_refl.
    - eexists; replace (2 * a + 1) with (2 * (a - 1) + 3) by qlia; apply c_odd_two_ge3. }
  destruct Hpre as [L1 Hpre], (H3 n W L1) as [L2 Hs3].
  rewrite decR_app, decR_P0T in Hs3; exists L2.
  replace (2 * a + 9) with (2 * (a + 2) + 5) by qlia.
  eapply progress_trans;
    [ apply (fused_counter2_d4 (a + 2) _ (decR (n + 146) [RP 2; RZ 10; RS 3] ++ W)) | ].
  - intro T0; use_prog (H1 (n + 146) W T0).
  - replace (2 * (a + 2) + 1) with (2 * a + 5) by qlia.
    eapply progress_trans;
      [ apply (fused_counter2_d4 a _
          (r1 6 ++ decR (n + 106) [RP 2; RZ 10; RP 2; RZ 33; RS 3] ++ W)) | ].
    + intro T0; use_prog (H2 (n + 106) W T0).
    + eapply progress_trans.
      * eapply (progress_conv Hpre); [ f_equal; tok_norm | reflexivity ].
      * use_prog Hs3.
Qed.

(* ================================================================== *)
(* 4. Block Machine, retCfg & Small-Step iCall_sound                   *)
(* ================================================================== *)

Inductive Item :=
| B (z H : N)
| J (l : N).

Definition base_first : Item := B base_z base_value.
Definition base_second_value : N := 2536.
Definition base_items : list Item := [base_first; B 179 base_second_value].
Definition base_cutoff : N := 3678.
Definition blank_item : Item := B blank_z blank_value.

Fixpoint encI (xs : list Item) : list sym :=
  match xs with
  | [] => []
  | B z H :: rest => rP z ++ r1 1 ++ rP 2 ++ r1 H ++ encI rest
  | J l :: rest => rP 2 ++ r1 l ++ encI rest
  end.

Lemma encI_app xs ys : encI (xs ++ ys) = encI xs ++ encI ys.
Proof.
  induction xs as [|[z H|l] xs IH]; [ reflexivity | | ];
    cbn [app encI]; rewrite IH, <- !app_assoc; reflexivity.
Qed.

Definition encF (W : list Item) : list sym := P0 ++ encI W.

Definition itemOk (it : Item) : Prop :=
  match it with J l => 1 <= l | B z _ => 3 <= z end.

Definition hdOk (W : list Item) : Prop :=
  match W with [] => True | it :: _ => itemOk it end.

Definition itD (W : list Item) : list sym :=
  match W with
  | [] => r1 2
  | J l :: rest => rP 2 ++ r1 (l - 1) ++ encI rest
  | B z H :: rest => r1 2 ++ rP (z - 3) ++ r1 1 ++ rP 2 ++ r1 H ++ encI rest
  end.

Local Notation callR G W := (rP 1 ++ r1 (G - 1) ++ itD W).
Local Notation retR g W := (rP 2 ++ r1 g ++ encI W).

Definition retCfg (G g : N) (t : list Item) (L : list sym) : Q * tape :=
  cfgC (r1 (G + 2) ++ L) (rP 2 ++ r1 (g + 1) ++ encI t).

Lemma retCfg_drain G g t p k L0 :
  retCfg G g t (F p k L0) -->+
  cfgC (r1 2 ++ L0) (r1 (2 * k) ++ rP (p + (G + 2)) ++ r1 1 ++ retR g t).
Proof.
  unfold retCfg, F.
  pt_eq (c_2_0 (r1 (p + (G + 2) + 1) ++ r0 1 ++ rA k ++ r0 1 ++ L0) (r1 g ++ encI t)).
  apply eDrain_frame.
Qed.

Lemma cScan_encI W : hdOk W -> CScanAllA (encI W) 0 (itD W).
Proof.
  destruct W as [|[z H|l] rest]; intro Hv; cbn [hdOk itemOk] in Hv;
    apply cScanAllA_0; intro L; cbn [encI itD].
  - apply c_nil.
  - apply c_ge3; qlia.
  - replace (rP 2 ++ r1 l ++ encI rest) with (rP 2 ++ r1 1 ++ r1 (l - 1) ++ encI rest) by sym_eq.
    apply c_2_0.
Qed.

Lemma c_1_even_encI G L W :
  g_okb G = true -> hdOk W ->
  cfgC L (rP 1 ++ r1 G ++ encI W) -->+ cfgC (r1 2 ++ L) (callR G W).
Proof.
  intros HG Hv; apply g_okb_iff in HG as [HG14 HGe].
  pet_eq (c_1_even_zeros_W (G / 2) L (encI W) (itD W) ltac:(qlia) (cScan_encI W Hv)).
  apply evstep_refl'; f_equal; sym_eq.
Qed.

Lemma jump_launch a h W' D' L :
  1 <= a ->
  1 <= h ->
  CScanAllA W' 0 D' ->
  cfgC L (rP 1 ++ r1 (2 * a + 3) ++ rP 2 ++ r1 (2 * h) ++ W') -->+
  cfgC (F 1 0 (rA a ++ r1 2 ++ r0 2 ++ L)) (rP 1 ++ r1 (2 * h - 1) ++ D') /\
  forall g' t',
    retCfg (2 * h) g' t' (F 1 0 (rA a ++ r1 2 ++ r0 2 ++ L)) -->+
    cfgC (r1 2 ++ L)
         (rP 1 ++ r1 (2 * (a - 1) + 1) ++ rP 2 ++ r1 3 ++ rP (2 * h) ++ r1 1 ++ retR g' t').
Proof.
  intros Ha Hh HW'; split.
  - pstep c_odd_two_ge3; pet (c_1_even_zeros_W h _ W' D' Hh HW').
    apply evstep_refl'; f_equal; unfold F; sym_eq.
  - intros g' t'; pt (retCfg_drain (2 * h) g' t' 1 0 _).
    rewrite N.mul_0_r, lp_0; cbn [app]; pstep c_ge3.
    replace (1 + (2 * h + 2) - 3) with (2 * h) by qlia.
    rewrite (lp_pair_pos a Ha).
    use_prog (eDrain_guard 2 (a - 1) L (r1 2 ++ rP (2 * h) ++ r1 1 ++ retR g' t')).
Qed.

Lemma jump_call a Gn rest :
  5 <= a ->
  162 <= Gn ->
  Gn mod 2 = 0 ->
  hdOk rest ->
  forall L,
    exists Lf,
      cfgC L (rP 1 ++ r1 (2 * a + 3) ++ rP 2 ++ r1 Gn ++ encI rest) -->+
      cfgC Lf (callR Gn rest) /\
      forall go t,
        exists L', retCfg Gn go t Lf -->+ cfgC L' (encF (B (Gn - 159) go :: t)).
Proof.
  intros Ha Hge Heven Hv L.
  assert (Heq : 2 * (Gn / 2) = Gn) by qlia.
  pose proof (jump_launch a (Gn / 2) _ _ L ltac:(lia) ltac:(qlia) (cScan_encI rest Hv))
    as [Hla Hret].
  rewrite Heq in Hla, Hret.
  eexists; split; [ exact Hla | intros go t ].
  destruct (p0_reconstruct (a - 5) (Gn - 162) (r1 1 ++ retR go t) (r1 2 ++ L)) as (L' & Hr).
  exists L'; pt (Hret go t).
  unfold encF; cbn [encI].
  use_prog Hr.
Qed.

Lemma p0_stage0 W L :
  hdOk W ->
  exists Lf,
    cfgC L (encF W) -->+ cfgC Lf (callR 92 W) /\
    forall g1 t1,
      exists L', retCfg 92 g1 t1 Lf -->+ cfgC L' (decR 0 R_wrap1 ++ r1 g1 ++ encI t1).
Proof.
  intro Hv.
  destruct (jump_launch 8 46 (encI W) (itD W) L ltac:(lia) ltac:(lia) (cScan_encI W Hv))
    as [Hla Hrt].
  exists (F 1 0 (rA 8 ++ r1 2 ++ r0 2 ++ L)); split.
  - unfold encF, P0; rewrite <- !app_assoc; exact Hla.
  - intros g1 t1; exists (r1 2 ++ L); pet (Hrt g1 t1).
    apply evstep_refl'; f_equal; unfold R_wrap1; cbn [decR decRt rnVal]; sym_eq.
Qed.

Lemma birth_pairs b j rem L W :
  cfgC L (rP 1 ++ r1 (2 * (b + j) + 3) ++ rP (rem + 6 * j + 4) ++ W) -->+
  cfgC (guardL b (r1 (2 * j) ++ L)) (r1 (2 * (1 + 3 * j)) ++ rP rem ++ W).
Proof.
  pet (odd_gap_birth_pos (b + j) (rem + 6 * j) L W).
  replace (r1 2 ++ rP (rem + 6 * j) ++ W)
    with (r1 (2 * 1) ++ rP (rem + 3 * (2 * j)) ++ W) by sym_eq.
  et (guard_pairs j b L _ _ (phiStepN_counter (2 * j) 1 rem W)).
  apply evstep_refl'; f_equal; sym_eq.
Qed.

Lemma e2_0_launch b' j h L rest :
  1 <= h ->
  hdOk rest ->
  cfgC L (callR (2 * (b' + j + 1) + 2) (B (6 * j + 9) (2 * h) :: rest)) -->+
  cfgC (F 2 (3 + 3 * j) (guardTail b' (r1 (2 * (j + 1)) ++ L))) (callR (2 * h) rest).
Proof.
  intros Hh Hv; cbn [itD].
  pt_eq (birth_pairs (b' + 1) j 2 L (r1 1 ++ rP 2 ++ r1 (2 * h) ++ encI rest)).
  pt (guard_pair_sweep b' (r1 (2 * j) ++ L) _ _ _
        (phiStep_two_0 (1 + 3 * j) _)
        (phiStep_two_pos (1 + 3 * j) 2 _)).
  replace (guardL b' (r1 2 ++ r1 (2 * j) ++ L))
    with (guardL b' (r1 (2 * (j + 1)) ++ L)) by (unfold guardL; sym_eq).
  replace (r1 2 ++ r1 (2 * (1 + 3 * j)) ++ rP (2 + 2) ++ r1 (2 * h) ++ encI rest)
    with (r1 (2 * (2 + 3 * j)) ++ rP 4 ++ r1 (2 * h) ++ encI rest) by sym_eq.
  replace (3 + 3 * j) with (2 + 3 * j + 1) by qlia.
  exact (boundary_two_sweep_eps0 b' (2 + 3 * j) h _ _ _ Hh (cScan_encI rest Hv)).
Qed.

Definition F_x5 k j L := F 1 1 (rA (3 * j + 3) ++ r0 1 ++ guardTail k (r1 (2 * j) ++ L)).

Lemma e2_2_x5_launch k j h L rest :
  1 <= h ->
  hdOk rest ->
  cfgC L (callR (2 * (k + j) + 2) (B (6 * j + 11) (2 * h) :: rest)) -->+
  cfgC (F_x5 k j L) (callR (2 * h) rest).
Proof.
  intros Hh Hv; cbn [itD].
  pt_eq (birth_pairs k j 4 L (r1 1 ++ rP 2 ++ r1 (2 * h) ++ encI rest)).
  unfold F_x5.
  use_prog (boundary_two_sweep_eps1 k (1 + 3 * j) h (r1 (2 * j) ++ L) _ _
              Hh (cScan_encI rest Hv)).
Qed.

Lemma e2_2_x5_after_ret k j h L g' t' :
  retCfg (2 * h) g' t' (F_x5 k j L) -->+
  cfgC (r1 2 ++ guardTail k (r1 (2 * j) ++ L))
       (r1 (2 * (2 + 3 * j)) ++ rP 2 ++ r1 5 ++ rP (2 * h) ++ r1 1 ++ retR g' t').
Proof.
  unfold F_x5.
  pt (retCfg_drain (2 * h) g' t' 1 1 _); pstep c_0_0; pstep c_ge3.
  replace (1 + (2 * h + 2) - 3) with (2 * h) by qlia.
  replace (rA 1 ++ r1 2 ++ rA (3 * j + 3) ++ r0 1 ++ guardTail k (r1 (2 * j) ++ L))
    with (r1 1 ++ r0 1 ++ r1 2 ++ rA (3 * j + 3) ++ r0 1 ++ guardTail k (r1 (2 * j) ++ L))
    by sym_eq.
  pstep e_pos_0.
  replace (r1 2 ++ rA (3 * j + 3) ++ r0 1 ++ guardTail k (r1 (2 * j) ++ L))
    with (r1 3 ++ r0 1 ++ rA (3 * j + 2) ++ r0 1 ++ guardTail k (r1 (2 * j) ++ L))
    by (rewrite (lp_pair_pos (3 * j + 3) ltac:(lia)); sym_eq).
  pstep e_pos_0; epstep e_repA; pestep e_0; apply evstep_refl'; f_equal; sym_eq.
Qed.

(* Single-item interaction & small-step soundness *)

Inductive OpenMode :=
| MRet (go : N) (Q : list Item) (a : N)
| MReset
| MOver.

Inductive CallInteractRes :=
| ILocal (go : N) (t : list Item)
| IOpen (md : OpenMode) (Gn : N).

Definition OpenCont (G Gn : N) (md : OpenMode) (Lf L : list sym) : Prop :=
  match md with
  | MRet go Q a =>
      forall g' t', retCfg Gn g' t' Lf -->+ retCfg G go (Q ++ B a g' :: t') L
  | MReset =>
      forall g' t', exists L', retCfg Gn g' t' Lf -->+ cfgC L' (encF (B (Gn - 159) g' :: t'))
  | MOver => True
  end.

(* The resumed block must have a counter of at least 3. *)
Definition e2_mode (go z H : N) : OpenMode :=
  if go + 3 <=? z + H then MRet go [] (z + H - go) else MOver.

Definition mkE2 (go z H : N) : CallInteractRes := IOpen (e2_mode go z H) H.

(* All rules require g_okb G. The block guards are tested in table order.
   Rule      Guard                                Result
   Reset-J   l >= 163, odd                        Open reset at l - 1
   Reset-B3  z = 3, H >= 162, even                Open reset at H
   E1        z >= 3G + 13                         Return 3G + 4 with B (z - 3G - 10) H
   x5        z = 3G + 5, g_okb H                  Open H, resume at 3G - 2 with [J 4; B H g']
   E5        7 <= z < 3G + 10, z mod 3 = 1, rr <= H
                                                  Return G + 2m + 4 with J (H - rr)
   E20       9 <= z <= 3G - 3, z mod 6 = 3, g_okb H
                                                  Open H, resume at go = 3G - 4 with the block
   E22       11 <= z <= 3G - 13, z mod 6 = 5, g_okb H
                                                  Open H, resume at go = 3G - 12 with the block
   Here m = (z - 7) / 3 and rr = G + 1 - m. E20 and E22 resume with
   [B (z + H - go) g'] when z + H >= go + 3, and overflow otherwise. *)
Definition iCall (G : N) (it : Item) : option CallInteractRes :=
  when g_okb G;
  match it with
  | J l =>
      when (163 <=? l) && (l mod 2 =? 1); Some (IOpen MReset (l - 1))
  | B z H =>
      if z =? 3 then
        when (162 <=? H) && (H mod 2 =? 0); Some (IOpen MReset H)
      else if 3 * G + 13 <=? z then
        Some (ILocal (3 * G + 4) [B (z - 3 * G - 10) H])
      else if z =? 3 * G + 5 then
        when g_okb H; Some (IOpen (MRet (3 * G - 2) [J 4] H) H)
      else if (7 <=? z) && (z <? 3 * G + 10) && (z mod 3 =? 1) then
        let m := (z - 7) / 3 in
        let rr := G + 1 - m in
        when rr <=? H; Some (ILocal (G + 2 * m + 4) [J (H - rr)])
      else if (9 <=? z) && (z <=? 3 * G - 3) && (z mod 6 =? 3) then
        when g_okb H; Some (mkE2 (3 * G - 4) z H)
      else when (11 <=? z) && (z <=? 3 * G - 13) && (z mod 6 =? 5);
        when g_okb H; Some (mkE2 (3 * G - 12) z H)
  end.

Ltac solve_icall := unfold iCall; repeat ic_step; nlia.

Lemma call_nil G L : g_okb G = true -> cfgC L (callR G []) -->+ retCfg G (3 * G + 4) [] L.
Proof.
  intro HG; splg; set (b := (G - 2) / 2); cbn [itD].
  replace (rP 1 ++ r1 (G - 1) ++ r1 2) with (rP 1 ++ r1 2 ++ r1 (2 * b) ++ r1 1)
    by (unfold b; sym_eq).
  pstep c_1_0_0; epstep c_zeros_even; pstep c_0_nil; pstep c_nil.
  pt_eq (e_0 (r0 1 ++ rA b ++ r1 2 ++ r0 2 ++ L) (r1 2)).
  assert (Hnil : PhiStep [] (r1 2))
    by (exists 0, (r1 2); split; [ exact (cScanAllA_0 _ _ c_nil) | sym_eq ]).
  pose proof (phiStepN_even_pad (2 * b + 3) 1 [] _
                (phiStepN_shift 1 (fun _ => []) (2 * b + 3) (fun _ => Hnil))) as Hphi.
  replace (r1 2) with (r1 (2 * 1) ++ []) at 1 by sym_eq.
  pet (guard_complete b L _ _ Hphi); apply evstep_refl'; unfold retCfg; cbn [encI]; f_equal;
    unfold b; sym_eq.
Qed.

Lemma call_J4 G He Hout W' :
  g_okb G = true ->
  162 <= He ->
  ReqDesc (callR G (J 4 :: B He Hout :: W')) (encF (B (He - 159) Hout :: W')).
Proof.
  intros HG HHe; splg.
  pose proof (p0_reconstruct ((G - 10) / 2) (He - 162) (r1 1 ++ rP 2 ++ r1 Hout ++ encI W')) as Hp.
  replace (callR G (J 4 :: B He Hout :: W'))
    with (rP 1 ++ r1 (2 * ((G - 10) / 2) + 9) ++ rP 2 ++ r1 3 ++
          rP (He - 162 + 162) ++ r1 1 ++ rP 2 ++ r1 Hout ++ encI W')
    by (cbn [itD encI]; sym_eq).
  replace (encF (B (He - 159) Hout :: W'))
    with (P0 ++ rP (He - 162 + 3) ++ r1 1 ++ rP 2 ++ r1 Hout ++ encI W')
    by (unfold encF; cbn [encI]; sym_eq).
  exact Hp.
Qed.

Lemma call_birth G z H rest L :
  g_okb G = true -> 7 <= z ->
  cfgC L (callR G (B z H :: rest)) -->+
  cfgC (guardL ((G - 2) / 2) L) (r1 2 ++ rP (z - 7) ++ r1 1 ++ rP 2 ++ r1 H ++ encI rest).
Proof.
  intros HG Hz; splg.
  cbn [itD]; use_prog (odd_gap_birth_pos ((G - 2) / 2) (z - 7) L
                         (r1 1 ++ rP 2 ++ r1 H ++ encI rest)).
Qed.

Lemma call_E1 G z H rest L :
  g_okb G = true -> 3 * G + 13 <= z ->
  cfgC L (callR G (B z H :: rest)) -->+ retCfg G (3 * G + 4) (B (z - 3 * G - 10) H :: rest) L.
Proof.
  intros HG Hz; pt (call_birth G z H rest L HG ltac:(lia)); splg.
  set (b := (G - 2) / 2).
  pose proof (phiStepN_counter (2 * b + 3) 1 (z - 3 * G - 10)
                (r1 1 ++ rP 2 ++ r1 H ++ encI rest)) as Hp.
  replace (r1 (2 * 1) ++ rP (z - 3 * G - 10 + 3 * (2 * b + 3)) ++
           r1 1 ++ rP 2 ++ r1 H ++ encI rest)
    with (r1 2 ++ rP (z - 7) ++ r1 1 ++ rP 2 ++ r1 H ++ encI rest)
    in Hp by (unfold b; sym_eq).
  pet (guard_complete b L _ _ Hp); apply evstep_refl'; unfold retCfg; cbn [encI app];
    f_equal; unfold b; sym_eq.
Qed.

Lemma call_E5 G z H rest L :
  let m := (z - 7) / 3 in
  let rr := G + 1 - m in
  g_okb G = true -> 7 <= z -> z < 3 * G + 10 -> z mod 3 = 1 -> rr <= H ->
  cfgC L (callR G (B z H :: rest)) -->+ retCfg G (G + 2 * m + 4) (J (H - rr) :: rest) L.
Proof.
  intros m rr HG Hz Hlt Hmod HH; pt (call_birth G z H rest L HG Hz).
  splg; set (b := (G - 2) / 2).
  assert (Hphi : PhiStepN (2 * b + 3)
    (r1 2 ++ rP (z - 7) ++ r1 1 ++ rP 2 ++ r1 H ++ encI rest)
    (r1 (2 * m + 4) ++ rP 2 ++ r1 (H - rr) ++ encI rest)).
  { replace (2 * b + 3) with (m + rr) by (unfold b, m, rr; qlia).
    eapply phiStepN_add.
    - pose proof (phiStepN_counter m 1 0
                    (r1 1 ++ rP 2 ++ r1 H ++ encI rest)) as Hc1.
      replace (r1 (2 * 1) ++ rP (0 + 3 * m) ++ r1 1 ++ rP 2 ++ r1 H ++ encI rest)
        with (r1 2 ++ rP (z - 7) ++ r1 1 ++ rP 2 ++ r1 H ++ encI rest)
        in Hc1 by (unfold m; sym_eq); exact Hc1.
    - pose proof (phiStepN_two_zeros rr (m + 2) (H - rr) (encI rest)) as Hc2.
      replace (r1 (2 * (m + 2)) ++ rP 2 ++ r1 (H - rr + rr) ++ encI rest)
        with (r1 (2 * 1 + 2 * m) ++ rP 0 ++ r1 1 ++ rP 2 ++ r1 H ++ encI rest)
        in Hc2 by (unfold m, rr; sym_eq).
      replace (2 * (m + 2)) with (2 * m + 4) in Hc2 by qlia; exact Hc2. }
  pet (guard_complete b L _ _ Hphi).
  apply evstep_refl'; unfold retCfg; cbn [encI app]; f_equal; unfold b, m; sym_eq.
Qed.

Lemma call_x5 G H rest L :
  g_okb G = true -> g_okb H = true -> hdOk rest ->
  exists Lf,
    cfgC L (callR G (B (3 * G + 5) H :: rest)) -->+ cfgC Lf (callR H rest) /\
    forall g' t', retCfg H g' t' Lf -->+ retCfg G (3 * G - 2) (J 4 :: B H g' :: t') L.
Proof.
  intros HG HH Hv; splg.
  set (j := (G - 2) / 2); set (h := H / 2).
  assert (HG' : G = 2 * (0 + j) + 2) by (unfold j; qlia).
  assert (HH' : H = 2 * h) by (unfold h; qlia).
  clearbody j h; subst G H.
  replace (3 * (2 * (0 + j) + 2) + 5) with (6 * j + 11) by qlia.
  exists (F_x5 0 j L).
  split; [ exact (e2_2_x5_launch 0 j h L rest ltac:(qlia) Hv) | ].
  intros g' t'; pt (e2_2_x5_after_ret 0 j h L g' t').
  pose proof (phiStep_two_0 (2 + 3 * j) (r1 4 ++ rP (2 * h) ++ r1 1 ++ retR g' t')) as Hphi.
  pose proof (guardTail_complete 0 (r1 (2 * j) ++ L) _ _ (phiStep_1 Hphi)) as Hguard.
  pet_eq Hguard.
  apply evstep_refl'; unfold retCfg; cbn [encI app]; f_equal; sym_eq.
Qed.

Lemma call_E20 G z H rest L :
  g_okb G = true -> g_okb H = true -> 9 <= z -> z <= 3 * G - 3 -> z mod 6 = 3 ->
  hdOk rest ->
  exists Lf,
    cfgC L (callR G (B z H :: rest)) -->+ cfgC Lf (callR H rest) /\
    OpenCont G H (e2_mode (3 * G - 4) z H) Lf L.
Proof.
  intros HG HH Hz Hle Hmod Hv; splg.
  set (j := (z - 9) / 6); set (b' := (G - 2) / 2 - j - 1); set (h := H / 2).
  assert (HG' : G = 2 * (b' + j + 1) + 2) by (unfold b', j; qlia).
  assert (Hz' : z = 6 * j + 9) by (unfold j; qlia).
  assert (HH' : H = 2 * h) by (unfold h; qlia).
  set (a := z + H - (3 * G - 4)) in *.
  clearbody j b' h; subst G z H.
  exists (F 2 (3 + 3 * j) (guardTail b' (r1 (2 * (j + 1)) ++ L))).
  split; [ exact (e2_0_launch b' j h L rest ltac:(qlia) Hv) | ].
  unfold e2_mode; destruct (3 * (2 * (b' + j + 1) + 2) - 4 + 3 <=? 6 * j + 9 + 2 * h) eqn:Ha;
    [ splb | exact I ].
  intros g' t'; pt (retCfg_drain (2 * h) g' t' 2 (3 + 3 * j) _).
  pose proof (phiStepN_counter (2 * b' + 1) (3 + 3 * j) a (r1 1 ++ retR g' t')) as Hp.
  replace (a + 3 * (2 * b' + 1))
    with (2 + (2 * h + 2)) in Hp by qlia.
  pet (guardTail_complete b' (r1 (2 * (j + 1)) ++ L) _ _ Hp).
  apply evstep_refl'; unfold retCfg; cbn [encI app]; f_equal; sym_eq.
Qed.

Lemma call_E22 G z H rest L :
  g_okb G = true -> g_okb H = true -> 11 <= z -> z <= 3 * G - 13 -> z mod 6 = 5 ->
  hdOk rest ->
  exists Lf,
    cfgC L (callR G (B z H :: rest)) -->+ cfgC Lf (callR H rest) /\
    OpenCont G H (e2_mode (3 * G - 12) z H) Lf L.
Proof.
  intros HG HH Hz Hle Hmod Hv; splg.
  set (j := (z - 11) / 6); set (k := (G - 2) / 2 - j); set (h := H / 2).
  assert (HG' : G = 2 * (k + j) + 2) by (unfold k, j; qlia).
  assert (Hz' : z = 6 * j + 11) by (unfold j; qlia).
  assert (HH' : H = 2 * h) by (unfold h; qlia).
  set (a := z + H - (3 * G - 12)) in *.
  clearbody j k h; subst G z H.
  exists (F_x5 k j L).
  split; [ exact (e2_2_x5_launch k j h L rest ltac:(qlia) Hv) | ].
  unfold e2_mode; destruct (3 * (2 * (k + j) + 2) - 12 + 3 <=? 6 * j + 11 + 2 * h) eqn:Ha;
    [ splb | exact I ].
  intros g' t'; pt (e2_2_x5_after_ret k j h L g' t').
  assert (Hphi : PhiStepN (2 * k + 1)
    (r1 (2 * (2 + 3 * j)) ++ rP 2 ++ r1 5 ++ rP (2 * h) ++ r1 1 ++ retR g' t')
    (r1 (2 * (2 + 3 * j) + 2 * (2 * k - 5)) ++ rP a ++ r1 1 ++ retR g' t')).
  { replace (2 * k + 1) with (5 + (1 + (2 * k - 5))) by qlia.
    eapply phiStepN_add;
      [ exact (phiStepN_two_zeros 5 (2 + 3 * j) 0
                 (rP (2 * h) ++ r1 1 ++ retR g' t'))
      | ].
    eapply phiStepN_add;
      [ replace (r1 (2 * (2 + 3 * j)) ++ rP 2 ++ r1 0 ++
                 rP (2 * h) ++ r1 1 ++ retR g' t')
          with (r1 (2 * (2 + 3 * j)) ++ rP 2 ++
                rP (2 * h) ++ r1 1 ++ retR g' t') by sym_eq;
        apply phiStep_1, phiStep_two_pos
      | ].
    pose proof (phiStepN_counter (2 * k - 5) (2 + 3 * j) a (r1 1 ++ retR g' t')) as Hpc.
    replace (a + 3 * (2 * k - 5))
      with (2 * h + 2) in Hpc by qlia; exact Hpc. }
  pet (guardTail_complete k (r1 (2 * j) ++ L) _ _ Hphi).
  apply evstep_refl'; unfold retCfg; cbn [encI app]; f_equal; sym_eq.
Qed.

Lemma iCall_sound G it cres :
  iCall G it = Some cres ->
  g_okb G = true /\
  itemOk it /\
  match cres with
  | ILocal go t =>
      forall rest L, cfgC L (callR G (it :: rest)) -->+ retCfg G go (t ++ rest) L
  | IOpen md Gn =>
      g_okb Gn = true /\
      forall rest L, hdOk rest ->
        exists Lf,
          cfgC L (callR G (it :: rest)) -->+ cfgC Lf (callR Gn rest) /\
          OpenCont G Gn md Lf L
  end.
Proof.
  unfold iCall, mkE2; intro Hic; inv_when Hic.
  split; [ reflexivity | ].
  destruct it as [z H | l].
  - destruct (z =? 3) eqn:Hz3.
    { splb; subst z.
      inv_when Hic.
      inv Hic; splg; split; [ cbn [itemOk]; lia | ].
      split; [ btrue | intros rest L Hv ].
      replace (callR G (B 3 H :: rest))
        with (rP 1 ++ r1 (2 * (G / 2) + 3) ++ rP 2 ++ r1 H ++ encI rest)
        by (cbn [itD]; sym_eq).
      apply jump_call; try assumption; qlia.
    }
    destruct (3 * G + 13 <=? z) eqn:HE1.
    { inv Hic; splb; split; [ cbn [itemOk]; lia | intros; apply call_E1; assumption ]. }
    destruct (z =? 3 * G + 5) eqn:Hx5.
    { inv_when Hic.
      inv Hic; splb; subst z.
      split; [ cbn [itemOk]; lia | ].
      split; [ assumption | intros rest L; apply call_x5; assumption ]. }
    destruct ((7 <=? z) && (z <? 3 * G + 10) && (z mod 3 =? 1)) eqn:HE5.
    { cbv zeta in Hic; inv_when Hic.
      inv Hic; splb; split; [ cbn [itemOk]; lia | intros; apply call_E5; assumption ]. }
    destruct ((9 <=? z) && (z <=? 3 * G - 3) && (z mod 6 =? 3)) eqn:HE20.
    { inv_when Hic.
      inv Hic; splb; split; [ cbn [itemOk]; lia | ].
      split; [ assumption | intros rest L; apply call_E20; assumption ]. }
    inv_when Hic; inv_when Hic.
    inv Hic; split; [ cbn [itemOk]; lia | ].
    split; [ assumption | intros rest L; apply call_E22; assumption ].
  - inv_when Hic.
    inv Hic; splg; split; [ cbn [itemOk]; lia | ].
    split; [ btrue | intros rest L Hv ].
    replace (callR G (J l :: rest))
      with (rP 1 ++ r1 (2 * ((G - 4) / 2) + 3) ++ rP 2 ++ r1 (l - 1) ++ encI rest)
      by (cbn [itD]; sym_eq).
    apply jump_call; try assumption; qlia.
Qed.

(* ================================================================== *)
(* 5. Bellman-Ford Potential, Return Continuations & call_step          *)
(* ================================================================== *)

(* The potential credits the residues lost in a block interaction. *)
Definition phi (z H : N) : N :=
  (if H mod 3 =? 0 then 8 else 0) + (if z mod 3 =? 1 then 8 else 0).

Lemma phi_le_16 z H : phi z H <= 16.
Proof. unfold phi; destruct (H mod 3 =? 0), (z mod 3 =? 1); lia. Qed.

Lemma phi_E1 z z' H : phi z H <= 8 + phi z' H.
Proof. unfold phi; destruct (H mod 3 =? 0), (z mod 3 =? 1), (z' mod 3 =? 1); lia. Qed.

Definition NormalRet (G go : N) : Prop :=
  go = 3 * G + 4 \/ go = 3 * G - 4 \/ go = 3 * G - 12.

Lemma phi_E2 g z H e g' :
  (z mod 3 = 0 /\ e = 4 \/ z mod 3 = 2 /\ e = 12) ->
  NormalRet H g' ->
  e <= 3 * g ->
  3 * g - e <= z + H ->
  12 <= 3 * H ->
  3 * H + 4 - g' + phi z H <= e + 4 + phi (z + H - (3 * g - e)) g'.
Proof.
  intros [[Hz ->] | [Hz ->]] [-> | [-> | ->]] Hg Ha HH; unfold phi;
    beq_f (z mod 3 =? 1);
    try (beq_t ((3 * H - 12) mod 3 =? 0));
    try (replace ((z + H - (3 * g - 4)) mod 3 =? 1) with (H mod 3 =? 0)
         by (destruct (H mod 3 =? 0) eqn:Hm; splb; symmetry; [ btrue | bfalse ]));
    repeat match goal with |- context [if ?b then _ else _] => destruct b end;
    lia.
Qed.

Definition isRst (W : list Item) : bool :=
  match W with
  | J _ :: _ => true
  | B z _ :: _ => z =? 3
  | _ => false
  end.

Definition GMod8 (G : N) : Prop := 92 <= G /\ G mod 8 = 2.

Definition GOk (G : N) (W : list Item) : Prop :=
  if isRst W then GEven G else GMod8 G.

Definition RetKind (G g_out : N) (tail : list Item) : Prop :=
  if isRst tail then g_out mod 2 = 0 /\ G + 4 <= g_out
  else NormalRet G g_out.

Definition StepsTo (P : Q * tape -> Prop) (c : Q * tape) : Prop :=
  exists c', P c' /\ c -->+ c'.

Section Invariant.

Variable M : N.
Hypothesis HM : 500 <= M.

Definition RstOk (G : N) (r : list Item) : Prop :=
  if isRst r then GEven G /\ 162 <= G
  else GMod8 G /\ M + 159 <= G.

Definition TailB (g z H : N) (r : list Item) : Prop :=
  if isRst r then GEven H /\ M + 3 * g + 2 * z <= 3 * H
  else GMod8 H /\ M + 3 * g + 2 * z <= H + phi z H.

(* Tail bounds each item against the call or return value immediately before it. *)
Fixpoint Tail (prev_g : N) (W : list Item) : Prop :=
  match W with
  | [] => True
  | J l :: rest =>
      if l =? 4 then
        match rest with
        | B He Hout :: r2 =>
            He mod 8 = 2 /\ M + 159 <= He /\ TailB 92 (He - 159) Hout r2 /\ Tail Hout r2
        | _ => False
        end
      else RstOk (l - 1) rest /\ Tail (l - 1) rest
  | B z H :: rest =>
      if z =? 3 then RstOk H rest /\ Tail H rest
      else z mod 8 = 3 /\ 7 <= z /\ TailB prev_g z H rest /\ Tail H rest
  end.

Definition ClA (W : list Item) : Prop :=
  match W with
  | B x _ :: _ => M <= x /\ Tail 92 W
  | _ => False
  end.

(* Split on the next item being a reset and unpack its bounds. *)
Ltac destruct_rst H :=
  unfold GOk, TailB, RstOk, GEven, GMod8 in *;
  match type of H with
  | context [isRst ?r] => destruct (isRst r)
  end;
  destruct H as ((? & ?) & ?) || destruct H as (? & ?).

Lemma tail_hdOk prev_g W : Tail prev_g W -> hdOk W.
Proof.
  intro Ht; destruct W as [|[z H|l] rest]; cbn [hdOk itemOk Tail] in *; [ exact I | | ].
  - destruct (z =? 3) eqn:Hz; splb; qlia.
  - destruct (l =? 4) eqn:Hl; splb; [ qlia | destruct Ht as [Hr _]; destruct_rst Hr; qlia ].
Qed.

Lemma tail_of_prev_g_shrink g1 g2 W : g2 <= g1 -> Tail g1 W -> Tail g2 W.
Proof.
  clear HM; intros Hdrop Ht; destruct W as [|[z H|l] rest]; [ exact I | | exact Ht ].
  cbn [Tail] in *; destruct (z =? 3); [ exact Ht | ].
  destruct Ht as (Hz8 & Hz7 & HH & Htr); repeat split; try assumption.
  destruct_rst HH; repeat split; try assumption; qlia.
Qed.

Lemma tailB_of_ret G g_out tail :
  G mod 8 = 2 ->
  M + 159 <= G ->
  RetKind G g_out tail ->
  TailB 92 (G - 159) g_out tail.
Proof.
  intros HG8 HGge Hrk; unfold TailB, RetKind, NormalRet, GEven, GMod8 in *.
  destruct (isRst tail); [ destruct Hrk | destruct Hrk as [-> | [-> | ->]] ]; repeat split; qlia.
Qed.

Lemma clA_of_sub G g_out tail :
  G mod 8 = 2 ->
  M + 159 <= G ->
  TailB 92 (G - 159) g_out tail ->
  Tail g_out tail ->
  ClA (B (G - 159) g_out :: tail).
Proof.
  intros HG8 HGge HB Htail; split; [ qlia | ].
  cbn [Tail]; beq_f (G - 159 =? 3); repeat split; try assumption; qlia.
Qed.

Lemma clA_of_bounce G g_out tail :
  G mod 8 = 2 ->
  M + 159 <= G ->
  RetKind G g_out tail ->
  Tail g_out tail ->
  ClA (B (G - 159) g_out :: tail).
Proof.
  intros HG8 HGge Hrk Htail; apply clA_of_sub; try assumption.
  exact (tailB_of_ret G g_out tail HG8 HGge Hrk).
Qed.

Definition CanRet (P : Q * tape -> Prop) (G : N) (L : list sym) : Prop :=
  forall go t, RetKind G go t -> Tail go t -> StepsTo P (retCfg G go t L).

(* The invariant follows fresh P0 configurations and calls with a proved continuation. *)
Inductive Mode : Q * tape -> Prop :=
| MFresh L W : ClA W -> Mode (cfgC L (encF W))
| MCall L G W :
    GOk G W -> Tail G W -> (isRst W = false -> CanRet Mode G L) ->
    Mode (cfgC L (callR G W)).

Lemma canRet_bounce G L :
  G mod 8 = 2 -> M + 159 <= G ->
  (forall go t, exists L', retCfg G go t L -->+ cfgC L' (encF (B (G - 159) go :: t))) ->
  CanRet Mode G L.
Proof.
  intros HG8 HGge Hret go t Hkind Htail; destruct (Hret go t) as [L' Hstep].
  eexists; split; [ apply MFresh; eapply clA_of_bounce; eassumption | exact Hstep ].
Qed.

Lemma canRet_progress {P G L go t c} :
  c -->+ retCfg G go t L -> CanRet P G L -> RetKind G go t -> Tail go t ->
  StepsTo P c.
Proof.
  intros Hstep Hret Hkind Htail; destruct (Hret go t Hkind Htail) as (c' & HP & Hr).
  exists c'; split; [ exact HP | pt Hstep; exact Hr ].
Qed.

Lemma call_step_reset L G it rest Gn :
  iCall G it = Some (IOpen MReset Gn) ->
  RstOk Gn rest ->
  Tail Gn rest ->
  StepsTo Mode (cfgC L (callR G (it :: rest))).
Proof.
  intros Hic HGc Htr.
  destruct (iCall_sound _ _ _ Hic) as (_ & _ & _ & Hstep).
  destruct (Hstep rest L (tail_hdOk Gn rest Htr)) as (Lf & Hla & Hret).
  exists (cfgC Lf (callR Gn rest)); split; [ | exact Hla ].
  apply MCall; [ destruct_rst HGc; split; assumption | exact Htr | ].
  intro Hnr; unfold RstOk, GMod8 in HGc; rewrite Hnr in HGc.
  destruct HGc as ((_ & HG8) & HGge).
  apply canRet_bounce; assumption.
Qed.

Lemma call_step_open L G z H rest md go Q a :
  TailB G z H rest ->
  Tail H rest ->
  CanRet Mode G L ->
  iCall G (B z H) = Some (IOpen md H) ->
  (isRst rest = false ->
     md = MRet go Q a /\
     forall g' t', RetKind H g' t' -> Tail g' t' ->
       RetKind G go (Q ++ B a g' :: t') /\ Tail go (Q ++ B a g' :: t')) ->
  StepsTo Mode (cfgC L (callR G (B z H :: rest))).
Proof.
  intros HHc Htr Hcontinue Hic Hnext.
  destruct (iCall_sound _ _ _ Hic) as (_ & _ & _ & Hstep).
  destruct (Hstep rest L (tail_hdOk H rest Htr)) as (Lf & Hla & Hret).
  exists (cfgC Lf (callR H rest)); split; [ | exact Hla ].
  apply MCall; [ destruct_rst HHc; split; assumption | exact Htr | ].
  intro Hnr; destruct (Hnext Hnr) as [-> Hinv].
  intros g' t' Hrk Htl; destruct (Hinv g' t' Hrk Htl) as [Hkind Htail].
  exact (canRet_progress (Hret g' t') Hcontinue Hkind Htail).
Qed.

Lemma call_step_E2 L G z H rest e :
  GMod8 G ->
  z mod 8 = 3 ->
  TailB G z H rest ->
  Tail H rest ->
  CanRet Mode G L ->
  (z mod 3 = 0 /\ e = 4 \/ z mod 3 = 2 /\ e = 12) ->
  iCall G (B z H) = Some (mkE2 (3 * G - e) z H) ->
  StepsTo Mode (cfgC L (callR G (B z H :: rest))).
Proof.
  intros [HG92 HG8] Hz8 HHc Htr Hcontinue He Hic.
  unfold mkE2 in Hic.
  eapply (call_step_open L G z H rest _ (3 * G - e) [] (z + H - (3 * G - e)));
    try eassumption.
  intro Hnr; unfold TailB, GMod8 in HHc; rewrite Hnr in HHc.
  destruct HHc as ((HH92 & HH8) & HHphi); pose proof (phi_le_16 z H).
  split; [ unfold e2_mode; beq_t (3 * G - e + 3 <=? z + H); reflexivity | intros g' t' Hrk Htl ].
  assert (Hne3 : (z + H - (3 * G - e) =? 3) = false) by bfalse.
  split.
  - unfold RetKind; cbn [app isRst]; rewrite Hne3.
    destruct He as [[_ ->] | [_ ->]]; unfold NormalRet; auto.
  - cbn [app Tail]; rewrite Hne3; repeat split; try exact Htl; try qlia.
    unfold TailB, RetKind, NormalRet, GEven, GMod8 in *; destruct (isRst t').
    + destruct Hrk; repeat split; try assumption; qlia.
    + pose proof (phi_E2 G z H e g' He Hrk ltac:(qlia) ltac:(qlia) ltac:(qlia)).
      destruct Hrk as [-> | [-> | ->]]; repeat split; qlia.
Qed.

Lemma call_step_B L G z H rest :
  GMod8 G ->
  z mod 8 = 3 ->
  7 <= z ->
  TailB G z H rest ->
  Tail H rest ->
  CanRet Mode G L ->
  StepsTo Mode (cfgC L (callR G (B z H :: rest))).
Proof.
  intros HG Hz8 Hz7 HHc Htr Hcontinue; pose proof HG as [HG92 HG8].
  assert (HH14 : GEven H) by (destruct_rst HHc; split; qlia).
  destruct HH14 as [HH14 HHeven].
  destruct (N.le_gt_cases (3 * G + 13) z) as [HE1 | HnoE1].
  { assert (Hic : iCall G (B z H) = Some (ILocal (3 * G + 4) [B (z - 3 * G - 10) H]))
      by solve_icall.
    destruct (iCall_sound _ _ _ Hic) as (_ & _ & Hstep).
    destruct (N.eq_dec z (3 * G + 13)) as [Hx13 | Hnx13].
    - apply (canRet_progress (Hstep rest L) Hcontinue);
         cbn [app]; replace (z - 3 * G - 10) with 3 by qlia.
      + cbn [RetKind isRst N.eqb Pos.eqb]; split; qlia.
      + cbn [Tail N.eqb Pos.eqb]; split; [ | exact Htr ].
        destruct_rst HHc; repeat split; try assumption; try qlia;
          pose proof (phi_le_16 z H); qlia.
    - assert (Hne3 : (z - 3 * G - 10 =? 3) = false) by bfalse.
      apply (canRet_progress (Hstep rest L) Hcontinue); cbn [app].
      + unfold RetKind; cbn [isRst]; rewrite Hne3; left; reflexivity.
      + cbn [Tail]; rewrite Hne3; repeat split; try assumption; try qlia.
        destruct_rst HHc; repeat split; try assumption;
          [ qlia | pose proof (phi_E1 z (z - 3 * G - 10) H); qlia ]. }
  destruct (N.eq_dec z (3 * G + 5)) as [Hx5 | Hnx5].
  { eapply (call_step_open L G z H rest _ (3 * G - 2) [J 4] H); try eassumption.
    - solve_icall.
    - intro Hnr; split; [ reflexivity | intros g' t' Hrk Htl ].
      split; [ cbn [RetKind isRst]; split; qlia | ].
      cbn [Tail N.eqb Pos.eqb]; unfold TailB, GMod8 in HHc; rewrite Hnr in HHc.
      destruct HHc as ((_ & HH8) & HHphi); pose proof (phi_le_16 z H).
      repeat split; try assumption; try qlia; apply tailB_of_ret; try assumption; qlia. }
  destruct (N.eq_dec (z mod 3) 1) as [Hz31 | Hnz31].
  { set (m := (z - 7) / 3); set (rr := G + 1 - m).
    assert (Hrr : 7 <= rr /\ z + 11 <= 3 * G) by (unfold rr, m; qlia).
    assert (HHrr : rr <= H /\ RstOk (H - rr - 1) rest)
      by (destruct_rst HHc; [ | pose proof (phi_le_16 z H) ]; unfold rr, m in *;
          repeat split; qlia).
    destruct HHrr as [HHge Hlr].
    assert (Hic : iCall G (B z H) = Some (ILocal (G + 2 * m + 4) [J (H - rr)]))
      by (unfold m, rr; solve_icall).
    destruct (iCall_sound _ _ _ Hic) as (_ & _ & Hstep).
    apply (canRet_progress (Hstep rest L) Hcontinue); cbn [app].
    { cbn [RetKind isRst]; split; unfold m; qlia. }
    cbn [Tail]; replace (H - rr =? 4) with false by (symmetry; destruct_rst Hlr; bfalse).
    split;
      [ exact Hlr
      | exact (tail_of_prev_g_shrink H (H - rr - 1) rest ltac:(qlia) Htr) ]. }
  destruct (N.eq_dec (z mod 3) 0) as [Hz30 | Hnz30].
  - eapply (call_step_E2 L G z H rest 4); try eassumption.
    + left; auto.
    + solve_icall.
  - eapply (call_step_E2 L G z H rest 12); try eassumption.
    + right; split; qlia.
    + solve_icall.
Qed.

Lemma call_step L G W :
  GOk G W ->
  Tail G W ->
  (isRst W = false -> CanRet Mode G L) ->
  StepsTo Mode (cfgC L (callR G W)).
Proof.
  intros HG Ht Hcontinue.
  destruct W as [|[z H|l] rest].
  - change (GMod8 G) in HG; destruct HG as [HG92 HG8].
    apply (canRet_progress (call_nil G L ltac:(btrue)) (Hcontinue eq_refl));
      [ left; reflexivity | exact I ].
  - unfold GOk in HG; cbn [isRst Tail] in HG, Ht, Hcontinue.
    destruct (z =? 3) eqn:Hz3; splb.
    + subst z.
      destruct HG as [HG14 HGe], Ht as [HHc Htr].
      eapply call_step_reset; try eassumption.
      destruct_rst HHc; solve_icall.
    + destruct Ht as (Hz8 & Hz7 & HHc & Htr).
      apply call_step_B; [ assumption .. | exact (Hcontinue eq_refl) ].
  - change (GEven G) in HG; destruct HG as [HG14 HGe].
    cbn [Tail] in Ht; destruct (l =? 4) eqn:Hl4; splb.
    + subst l.
      destruct rest as [|[He Hout|] rest2]; try contradiction.
      destruct Ht as (HHe8 & HHege & HHout & Htr2).
      destruct (call_J4 G He Hout rest2 ltac:(btrue) ltac:(qlia) L) as (L' & Hgo).
      exists (cfgC L' (encF (B (He - 159) Hout :: rest2))); split; [ | exact Hgo ].
      apply MFresh, clA_of_sub; assumption.
    + destruct Ht as [Hlc Htr].
      eapply call_step_reset; try eassumption.
      destruct_rst Hlc; solve_icall.
Qed.

End Invariant.

Arguments MFresh {M} _ _ _.
Arguments MCall {M} _ _ _ _ _ _.
Arguments tail_of_prev_g_shrink {M} _ _ _ _ _.
Arguments canRet_bounce {M} _ _ _ _ _ _.

(* ================================================================== *)
(* 6. Persistent Continuation Evaluator & Single-Clause ClA Closure    *)
(* ================================================================== *)

Inductive Ev :=
| EEmpty
| EP0_1 (G1 : N)
| EOver (G : N) (* CallSem uses False, so no return continuation can be invoked. *)
| EPush (p : Ev) (a G : N). (* A call at G feeds B a go into p on return go. *)

Definition CallSem (L0 R : list sym) (G : N)
    (P : Prop) (Lret : list sym) (Rret : N -> list sym) : Prop :=
  g_okb G = true /\
  forall W L, hdOk W -> exists Lf,
    cfgC (L0 ++ L) (R ++ encI W) -->+ cfgC Lf (callR G W) /\
    (P -> forall go t, exists L',
       retCfg G go t Lf -->+ cfgC (Lret ++ L') (Rret go ++ encI t)).

Definition PrefixStep (Ls1 Rs1 Ls2 Rs2 : list sym) : Prop :=
  forall W L, exists L', cfgC (Ls1 ++ L) (Rs1 ++ encI W) -->+ cfgC (Ls2 ++ L') (Rs2 ++ encI W).

Lemma callSem_pre L1 R1 L2 R2 G P Lret Rret :
  PrefixStep L1 R1 L2 R2 ->
  CallSem L2 R2 G P Lret Rret -> CallSem L1 R1 G P Lret Rret.
Proof.
  intros Hpre [HG Hcall]; split; [ exact HG | intros W L Hv ].
  destruct (Hpre W L) as (L' & Hs), (Hcall W L' Hv) as (Lf & Ha & Hr).
  exists Lf; split; [ pt Hs; exact Ha | exact Hr ].
Qed.

Lemma callSem_nil L0 R G Lret Rret :
  CallSem L0 R G True Lret Rret ->
  forall L, exists L', cfgC (L0 ++ L) R -->+ cfgC (Lret ++ L') (Rret (3 * G + 4)).
Proof.
  intros (HG & Hcall) L.
  destruct (Hcall [] L I) as (Lf & Hla & Hret), (Hret I (3 * G + 4) []) as (L' & Hrt).
  exists L'; rewrite app_nil_r in Hla, Hrt; pt Hla; pt (call_nil G Lf HG); exact Hrt.
Qed.

Fixpoint EvSem (e : Ev) (L0 R : list sym) : Prop :=
  match e with
  | EEmpty =>
      forall W L, exists L', cfgC (L0 ++ L) (R ++ encI W) -->* cfgC L' (encF W)
  | EP0_1 G1 =>
      exists L2 R2,
        (G1 = 280 -> forall G2, g_okb G2 = true -> 668 <= G2 ->
           CallSem L2 (R2 ++ r1 G2) G2 True []
             (fun g3 => encF [base_first] ++ encI [B (G2 - 665) g3])) /\
        CallSem L0 R G1 (G1 = 280) L2 (fun g2 => R2 ++ r1 g2)
  | EOver G => CallSem L0 R G False [] (fun _ => [])
  | EPush p a G =>
      exists Lp Rp, EvSem p Lp Rp /\
        CallSem L0 R G True Lp (fun go => Rp ++ encI [B a go])
  end.

Lemma evSem_empty : EvSem EEmpty [] P0.
Proof. intros W L; exists L; apply evstep_refl. Qed.

Lemma evSem_pre e L1 R1 L2 R2 :
  PrefixStep L1 R1 L2 R2 ->
  EvSem e L2 R2 ->
  EvSem e L1 R1.
Proof.
  intros H1 H2; destruct e as [|G1|G|p a G]; cbn [EvSem] in *.
  - intros W L; destruct (H1 W L) as (L' & Hs1), (H2 W L') as (L'' & Hs2).
    exists L''; etp Hs1; exact Hs2.
  - destruct H2 as (La & Ra & Hst2 & Hcall).
    exists La, Ra; split; [ exact Hst2 | eapply callSem_pre; eassumption ].
  - eapply callSem_pre; eassumption.
  - destruct H2 as (Lp & Rp & Hp & Hcall).
    exists Lp, Rp; split; [ exact Hp | eapply callSem_pre; eassumption ].
Qed.

Lemma p0_stage1_ev (sw1 sw2 sw3 : positive) G1 :
  checkP0Stages sw1 sw2 sw3 = true ->
  g_okb G1 = true ->
  EvSem (EP0_1 G1) [] (decR 0 R_wrap1 ++ r1 G1).
Proof.
  intro Hc; unfold checkP0Stages in Hc.
  destruct (symRun false sw1 [] R_wrap1) as [[Ls1 Rs1 | Ls1 Rs1]|] eqn:Hr1;
    try discriminate.
  destruct Ls1 as [|[| |a1] [|[|z1| ] T1]]; try discriminate.
  splb; inv_rtok_eq.
  destruct (symRun false sw2 (lCons (L1 2) (lCons (L0 (z1 - 1)) T1))
              [RZ (2 * (a1 - 1)); RP 284; RZ 1; RP 2])
    as [[Ls2 Rs2 | Ls2 Rs2]|] eqn:Hr2; try discriminate.
  destruct Ls2 as [|[|z2| ] [|[| |a2] [|[|z3| ] T2]]]; try discriminate.
  splb; inv_rtok_eq.
  intro HG1.
  exists (decL (lCons (L1 2) (lCons (L0 (z1 - 1)) T1))),
         (decR 0 [RZ (2 * (a1 - 1)); RP 284; RZ 1; RP 2]); split.
  - intros _ G2 HG2 H668; split; [ exact HG2 | intros W2 L2 Hv2 ].
    exists (F 1 1 (decL T2 ++ L2)); split.
    + pose proof (symRun_sound false sw2 _ _ _ _ Hr2 0 L2 (r1 G2 ++ encI W2)
                    ltac:(discriminate)) as Hs2.
      rewrite <- app_assoc; pt Hs2.
      cbn [decR decRt rnVal]; rewrite app_nil_r.
      pet (c_1_even_encI G2 _ W2 HG2 Hv2); apply evstep_refl.
    + intros _ g3 t3.
      destruct (checkReq_sound false sw3 _ _ _ ltac:(eassumption)) as [Lo3 Hcont].
      exists (decL Lo3 ++ L2); pt (retCfg_drain G2 g3 t3 1 1 _).
      pose proof (Hcont (G2 - 668) L2 (r1 g3 ++ encI t3) ltac:(discriminate)) as Hs3.
      rewrite decL_lCons, decR_app, decR_P0T in Hs3.
      unfold encF; cbn [base_first encI app].
      use_prog Hs3.
  - split; [ exact HG1 | intros W L Hv ]; set (Ltail1 := decL (lCons (L0 (z1 - 1)) T1) ++ L).
    exists (F 2 (a1 - 1) Ltail1); split.
    + pose proof (symRun_sound false sw1 _ _ _ _ Hr1 0 L (r1 G1 ++ encI W)
                    ltac:(discriminate)) as Hs1.
      change (decL [] ++ L) with L in Hs1; cbn [app]; rewrite <- app_assoc; pt Hs1.
      replace (decL (LA a1 :: L0 z1 :: T1) ++ L) with (rA a1 ++ r0 1 ++ Ltail1)
        by (unfold Ltail1; rewrite decL_lCons; cbn [decL decLt]; sym_eq).
      cbn [decR decRt rnVal]; rewrite app_nil_r.
      pet (c_1_even_encI G1 _ W HG1 Hv).
      apply evstep_refl'; f_equal; unfold F; rewrite (lp_pair_pos a1 ltac:(lia)); sym_eq.
    + intros -> g2 t2; exists L; pet (retCfg_drain 280 g2 t2 2 (a1 - 1) Ltail1).
      apply evstep_refl'; f_equal.
      * unfold Ltail1; tok_norm.
      * cbn [decR decRt rnVal]; rewrite !app_nil_r, <- !app_assoc; reflexivity.
Qed.

(* A head prefix absorbs cutoff cf from any leading counter at least cf + 3. *)
Definition UHead (cf : N) (L0 R : list sym) : Prop :=
  forall x H W L,
    cf + 3 <= x ->
    exists L', cfgC L (encF (B x H :: W)) -->+ cfgC (L0 ++ L') (R ++ encI (B (x - cf) H :: W)).

(* Cache the head cutoff u_cf, its call frame, and the three normal returns. *)
Record UEntry := mkU {
  u_cf : N;
  u_p : Ev;
  u_a : N;
  u_G : N;
  u_p4 : Ev;
  u_m4 : option Ev;
  u_m12 : option Ev
}.

Definition u_M (u : UEntry) : N := u.(u_cf) + 7.

Definition retEntry (u : UEntry) (Rp : list sym) (go : N) : list sym :=
  Rp ++ encI [B u.(u_a) go].

Definition e5_m (uA uB : UEntry) : N :=
  (uA.(u_a) - uB.(u_cf) - 7) / 3.

Definition e5_ret (uA uB : UEntry) : N :=
  uB.(u_G) + 2 * e5_m uA uB + 4.

Definition USemAt (u : UEntry) (Lp Rp : list sym) : Prop :=
  exists L0 R,
    UHead u.(u_cf) L0 R /\
    EvSem u.(u_p) Lp Rp /\
    CallSem L0 R u.(u_G) True Lp (retEntry u Rp) /\
    EvSem u.(u_p4) Lp (retEntry u Rp (3 * u.(u_G) + 4)) /\
    (forall e, u.(u_m4) = Some e -> EvSem e Lp (retEntry u Rp (3 * u.(u_G) - 4))) /\
    (forall e, u.(u_m12) = Some e -> EvSem e Lp (retEntry u Rp (3 * u.(u_G) - 12))).

Definition USem u := exists Lp Rp, USemAt u Lp Rp.

Lemma uHead_base : UHead base_cutoff [] (encF base_items).
Proof.
  intros x H W L Hx; unfold base_cutoff in Hx.
  assert (H0 : iCall 92 (B x H) = Some (ILocal 280 [B (x - 286) H]))
    by solve_icall.
  assert (H1 : iCall 280 (B (x - 286) H) = Some (ILocal 844 [B (x - 1136) H]))
    by solve_icall.
  assert (H2 : iCall 844 (B (x - 1136) H) =
               Some (ILocal base_second_value [B (x - base_cutoff) H]))
    by (unfold base_cutoff, base_second_value; solve_icall).
  destruct (iCall_sound _ _ _ H0) as (_ & Hv0 & Hc0).
  destruct (iCall_sound _ _ _ H1) as (_ & Hv1 & Hc1).
  destruct (iCall_sound _ _ _ H2) as (_ & Hv2 & Hc2).
  destruct (p0_stage0 (B x H :: W) L Hv0) as (Lf0 & Ha0 & Hr0),
    (Hr0 280 (B (x - 286) H :: W)) as (L1 & Hs0).
  destruct (p0_stage1_ev _ _ _ 280 macro_p0_stages ltac:(btrue)) as (L2 & R2 & Hst2 & _ & Hst1).
  destruct (Hst1 (B (x - 286) H :: W) L1 Hv1) as (Lf1 & Ha1 & Hr1),
    (Hr1 eq_refl 844 (B (x - 1136) H :: W)) as (L1' & Hs1).
  destruct (Hst2 eq_refl 844 ltac:(btrue) ltac:(lia)) as (_ & Hst2c).
  destruct (Hst2c (B (x - 1136) H :: W) L1' Hv2) as (Lf2 & Ha2 & Hr2),
    (Hr2 I base_second_value (B (x - base_cutoff) H :: W)) as (L' & Hs2).
  exists L'; cbn [app]; pt Ha0; pt (Hc0 W Lf0); pt Hs0.
  change ([] ++ L1) with L1 in Ha1; rewrite <- app_assoc in Ha1; pt Ha1; pt (Hc1 W Lf1); pt Hs1.
  pt Ha2; pt (Hc2 W Lf2); pet Hs2.
  apply evstep_refl'; f_equal; unfold encF; rewrite <- !app_assoc, <- !encI_app; reflexivity.
Qed.

Fixpoint foldM {A B} (f : A -> B -> option A) (xs : list B) (a : A) : option A :=
  match xs with
  | [] => Some a
  | x :: xs' => let? a' := f a x in foldM f xs' a'
  end.

Lemma foldM_sound step
    (Hstep : forall e L R it e', EvSem e L R -> step e it = Some e' ->
       EvSem e' L (R ++ encI [it]))
    xs e L R e' :
  EvSem e L R -> foldM step xs e = Some e' -> EvSem e' L (R ++ encI xs).
Proof.
  revert e R; induction xs as [|x xs IH]; intros e R He Hfold; cbn [foldM] in Hfold.
  - inv Hfold; now rewrite app_nil_r.
  - inv_bind Hfold e1 Hx.
    pose proof (IH e1 (R ++ encI [x]) (Hstep _ _ _ _ _ He Hx) Hfold) as Hs.
    now rewrite <- app_assoc, <- encI_app in Hs.
Qed.

Definition applyCall (step : Ev -> Item -> option Ev)
    (onGo : N -> option Ev) (G : N) (it : Item) : option Ev :=
  let? cres := iCall G it in
  match cres with
  | ILocal go t => let? p := onGo go in foldM step t p
  | IOpen (MRet go Q a) Gn =>
      let? p := onGo go in
      let? p' := foldM step Q p in
      Some (EPush p' a Gn)
  | IOpen MReset Gn => Some (EPush EEmpty (Gn - 159) Gn)
  | IOpen MOver Gn => Some (EOver Gn)
  end.

Definition lookupU (step : Ev -> Item -> option Ev) (u : UEntry) (go : N) : option Ev :=
  let g3 := 3 * u.(u_G) in
  if go =? g3 + 4 then Some u.(u_p4)
  else if go =? g3 - 4 then u.(u_m4)
  else if go =? g3 - 12 then u.(u_m12)
  else step u.(u_p) (B u.(u_a) go).

Definition findU (us : list UEntry) (it : Item) : option (UEntry * Item) :=
  match it with
  | B x H =>
      let? u := find (fun u => u.(u_cf) + 3 <=? x) us in
      Some (u, B (x - u.(u_cf)) H)
  | J _ => None
  end.

Lemma findU_some us it u it' :
  findU us it = Some (u, it') ->
  exists x H, it = B x H /\ it' = B (x - u.(u_cf)) H /\ In u us /\ u.(u_cf) + 3 <= x.
Proof.
  destruct it as [x H|l]; intro Hft; [ | discriminate ].
  unfold findU in Hft; inv_bind Hft found Hfind; injection Hft as Hu Hit; subst found it'.
  apply find_some in Hfind as [Hin Hx]; splb.
  exists x, H; repeat split; assumption.
Qed.

Fixpoint feed (fuel : nat) (us : list UEntry) (e : Ev) (it : Item) : option Ev :=
  match fuel with
  | O => None
  | S f =>
      let step := feed f us in
      match e with
      | EEmpty =>
          match findU us it with
          | Some (u, it') => applyCall step (lookupU step u) u.(u_G) it'
          | None =>
              applyCall step (fun g1 => when g_okb g1; Some (EP0_1 g1)) 92 it
          end
      | EP0_1 G1 =>
          (* The first rebuilt block is below the cached head thresholds. *)
          applyCall step
            (fun g2 =>
              when (G1 =? 280) && (668 <=? g2) && g_okb g2;
              let? e55 := feed f [] EEmpty base_first in
              Some (EPush e55 (g2 - 665) g2))
            G1 it
      | EOver G => applyCall step (fun _ => None) G it
      | EPush p a G => applyCall step (fun go => feed f us p (B a go)) G it
      end
  end.

Lemma applyCall_sound step
    (Hsound : forall e L R it e', EvSem e L R -> step e it = Some e' ->
       EvSem e' L (R ++ encI [it]))
    onGo (Lgo : list sym) (Rgo : N -> list sym) G it L0 R e' :
  (forall go p, onGo go = Some p -> EvSem p Lgo (Rgo go)) ->
  (forall W L, itemOk it -> exists Lf,
     cfgC (L0 ++ L) (R ++ encI W) -->+ cfgC Lf (callR G (it :: W)) /\
     forall go p, onGo go = Some p ->
       forall t, exists L', retCfg G go t Lf -->+ cfgC (Lgo ++ L') (Rgo go ++ encI t)) ->
  applyCall step onGo G it = Some e' ->
  EvSem e' L0 R.
Proof.
  intros Hon Hstep Hic; unfold applyCall in Hic.
  pose proof (foldM_sound step Hsound) as HfeedL.
  inv_bind Hic cres Hc.
  destruct (iCall_sound _ _ _ Hc) as (_ & Hhv & Hcs).
  destruct cres as [go t | md Gn].
  - inv_bind Hic p0 Ho.
    eapply (evSem_pre _ L0 R Lgo (Rgo go ++ encI t));
      [ | exact (HfeedL t p0 Lgo (Rgo go) e' (Hon go p0 Ho) Hic) ].
    intros W L; destruct (Hstep W L Hhv) as (Lf & Hla & Hret).
    destruct (Hret go p0 Ho (t ++ W)) as (L' & Hr).
    exists L'; pt Hla; pt (Hcs W Lf); rewrite <- app_assoc, <- encI_app; exact Hr.
  - destruct Hcs as [HGn Hcs]; destruct md as [go Q' a' | |].
    + inv_bind Hic p0 Ho.
      inv_bind Hic p' Hfl; inv Hic.
      exists Lgo, (Rgo go ++ encI Q').
      split; [ exact (HfeedL Q' p0 Lgo (Rgo go) p' (Hon go p0 Ho) Hfl) | ].
      split; [ exact HGn | ].
      intros W L Hv; destruct (Hstep W L Hhv) as (Lf1 & Hla1 & Hret1).
      destruct (Hcs W Lf1 Hv) as (Lf2 & Hla2 & Hret2).
      exists Lf2; split; [ pt Hla1; exact Hla2 | ].
      intros _ g' t'; destruct (Hret1 go p0 Ho (Q' ++ B a' g' :: t')) as (L' & Hr1).
      exists L'; pt (Hret2 g' t'); cbn beta; rewrite <- !app_assoc, <- !encI_app; exact Hr1.
    + inv Hic; exists (@nil sym), P0.
      split; [ exact evSem_empty | split; [ exact HGn | ] ].
      intros W L Hv; destruct (Hstep W L Hhv) as (Lf1 & Hla1 & _).
      destruct (Hcs W Lf1 Hv) as (Lf2 & Hla2 & Hret2).
      exists Lf2; split; [ pt Hla1; exact Hla2 | ].
      intros _ go t; destruct (Hret2 go t) as (L' & Hr).
      exists L'; unfold encF in Hr; rewrite <- app_assoc, <- encI_app; exact Hr.
    + inv Hic; split; [ exact HGn | ].
      intros W L Hv; destruct (Hstep W L Hhv) as (Lf1 & Hla1 & _).
      destruct (Hcs W Lf1 Hv) as (Lf2 & Hla2 & _).
      exists Lf2; split; [ pt Hla1; exact Hla2 | contradiction ].
Qed.

Lemma feed_sound fuel :
  forall us, Forall USem us ->
  forall e L0 R it e',
    EvSem e L0 R ->
    feed fuel us e it = Some e' ->
    EvSem e' L0 (R ++ encI [it]).
Proof.
  induction fuel as [|f IH]; intros us Hus e L0 R it e' He Hf; [ discriminate | ].
  cbn [feed] in Hf.
  pose proof (applyCall_sound (feed f us) (IH us Hus)) as Happly.
  destruct e as [|G1|G|p a G]; cbn [EvSem] in He.
  - destruct (findU us it) as [[u it']|] eqn:Hft.
    + destruct (findU_some _ _ _ _ Hft) as (x & H & -> & -> & Hin & Hx).
      destruct (proj1 (Forall_forall _ _) Hus u Hin)
        as (Lp & Rp & L0u & Ru & Hhd & Hp & (_ & Hcall) & Hp4 & Hm4 & Hm12).
      eapply (Happly (lookupU (feed f us) u) Lp (retEntry u Rp)); [ | | exact Hf ].
      * intros go p0; unfold lookupU; cbv zeta.
        destruct (go =? 3 * u.(u_G) + 4) eqn:H1; intro Ho;
          [ splb; subst go; inv Ho; exact Hp4 | ].
        destruct (go =? 3 * u.(u_G) - 4) eqn:H2;
          [ splb; subst go; exact (Hm4 _ Ho) | ].
        destruct (go =? 3 * u.(u_G) - 12) eqn:H3;
          [ splb; subst go; exact (Hm12 _ Ho) | ].
        exact (IH us Hus _ _ _ _ _ Hp Ho).
      * intros W L Hv.
        destruct (He (B x H :: W) L) as (L1 & Hs1), (Hhd x H W L1 Hx) as (L2 & Hs2),
          (Hcall (B (x - u.(u_cf)) H :: W) L2 Hv) as (Lf & Hs3 & Hret).
        exists Lf; split; [ rewrite <- app_assoc, <- encI_app; epstep Hs1; pt Hs2; exact Hs3 | ].
        intros go _ _ t; exact (Hret I go t).
    + eapply (Happly _ [] (fun g1 => decR 0 R_wrap1 ++ r1 g1) 92 it);
        [ | | exact Hf ].
      * intros g1 p0 Ho; cbv beta in Ho; inv_when Ho; inv Ho.
        apply (p0_stage1_ev _ _ _ g1 macro_p0_stages); assumption.
      * intros W L Hv; destruct (He (it :: W) L) as (L1 & Hs1),
          (p0_stage0 (it :: W) L1 Hv) as (Lf & Hs2 & Hret).
        exists Lf; split; [ rewrite <- app_assoc, <- encI_app; epstep Hs1; exact Hs2 | ].
        intros g1 _ _ t; exact (Hret g1 t).
  - destruct He as (L2 & R2 & Hst2 & _ & Hcall).
    eapply (Happly _ L2 (fun g2 => R2 ++ r1 g2)); [ | | exact Hf ].
    + intros g2 p0 Ho; cbv beta in Ho; inv_when Ho.
      inv_bind Ho e55 H55; inv Ho; subst G1.
      exists (@nil sym), (encF [base_first]); split.
      * exact (IH [] (Forall_nil _) _ _ _ _ _ evSem_empty H55).
      * apply Hst2; auto.
    + intros W L Hv; destruct (Hcall (it :: W) L Hv) as (Lf & Hla & Hret).
      exists Lf; split; [ rewrite <- app_assoc, <- encI_app; exact Hla | ].
      intros g2 p0 Ho t; cbv beta in Ho; inv_when Ho.
      subst G1; exact (Hret eq_refl g2 t).
  - destruct He as [_ He]; eapply (Happly (fun _ => None) [] (fun _ => []));
      [ intros ? ? H; discriminate | | exact Hf ].
    intros W L Hv; destruct (He (it :: W) L Hv) as (Lf & Hs & _).
    exists Lf; split; [ rewrite <- app_assoc, <- encI_app; exact Hs | intros ? ? H; discriminate ].
  - destruct He as (Lp & Rp & Hp & _ & Hcall).
    eapply (Happly _ Lp (fun go => Rp ++ encI [B a go])); [ | | exact Hf ].
    + intros go p0 Ho; exact (IH us Hus _ _ _ _ _ Hp Ho).
    + intros W L Hv; destruct (Hcall (it :: W) L Hv) as (Lf & Hla & Hret).
      exists Lf; split; [ rewrite <- app_assoc, <- encI_app; exact Hla | ].
      intros go _ _ t; exact (Hret I go t).
Qed.

Fixpoint runWaves (n fuel : nat) (us : list UEntry) (cf : option N) (e : Ev)
    : option (list UEntry * Ev) :=
  match n with
  | O => Some (us, e)
  | S n' =>
      match e with
      | EPush p a G =>
          let? e_p4 := feed fuel us p (B a (3 * G + 4)) in
          let '(us', cf') :=
            match cf with
            | Some c =>
                let e_m4 := feed fuel us p (B a (3 * G - 4)) in
                let e_m12 := feed fuel us p (B a (3 * G - 12)) in
                (mkU c p a G e_p4 e_m4 e_m12 :: us, Some (c + 3 * G + 10))
            | None => (us, None)
            end in
          runWaves n' fuel us' cf' e_p4
      | _ => None
      end
  end.

Lemma runWaves_sound n fuel :
  forall us cf e L0 R us' e',
    Forall USem us ->
    EvSem e L0 R ->
    match cf with Some c => UHead c L0 R | None => True end ->
    runWaves n fuel us cf e = Some (us', e') ->
    exists L' R',
      Forall USem us' /\ EvSem e' L' R' /\
      forall L, exists L1, cfgC (L0 ++ L) R -->* cfgC (L' ++ L1) R'.
Proof.
  induction n as [|n IH]; intros us cf e L0 R us' e' Hus He Hhd Hr; cbn [runWaves] in Hr.
  - inv Hr; exists L0, R; repeat split;
      [ exact Hus | exact He | intro L; exists L; apply evstep_refl ].
  - destruct e as [| | |p a G]; try discriminate.
    inv_bind Hr e_p4 Hp4.
    destruct He as (Lp & Rp & Hp & Hsem).
    pose proof Hsem as [HG Hcall].
    pose proof (feed_sound fuel us Hus _ _ _ _ _ Hp Hp4) as He4.
    set (R_next := Rp ++ encI [B a (3 * G + 4)]) in *.
    pose proof (callSem_nil _ _ _ _ _ Hsem) as Hstep.
    assert (Hrec : exists L' R',
      Forall USem us' /\ EvSem e' L' R' /\
      forall L, exists L1, cfgC (Lp ++ L) R_next -->* cfgC (L' ++ L1) R').
    { destruct cf as [c|]; [ | exact (IH us None e_p4 Lp R_next us' e' Hus He4 I Hr) ].
      assert (Hu : USem (mkU c p a G e_p4
                           (feed fuel us p (B a (3 * G - 4)))
                           (feed fuel us p (B a (3 * G - 12))))).
      { exists Lp, Rp, L0, R.
        refine (conj Hhd (conj Hp (conj Hsem (conj He4 (conj _ _))))).
        - intros e4 H4; exact (feed_sound fuel us Hus _ _ _ _ _ Hp H4).
        - intros e12 H12; exact (feed_sound fuel us Hus _ _ _ _ _ Hp H12). }
      apply (IH _ (Some (c + 3 * G + 10)) e_p4 Lp R_next us' e' (Forall_cons _ Hu Hus) He4);
        [ | exact Hr ].
      intros x H W L Hx.
      assert (HE1 : iCall G (B (x - c) H) = Some (ILocal (3 * G + 4) [B (x - c - 3 * G - 10) H]))
        by (splg; solve_icall).
      destruct (iCall_sound _ _ _ HE1) as (_ & Hhv & Hcs).
      destruct (Hhd x H W L ltac:(qlia)) as (L1 & Hs1),
        (Hcall (B (x - c) H :: W) L1 Hhv) as (Lf & Hs2 & Hret),
        (Hret I (3 * G + 4) (B (x - c - 3 * G - 10) H :: W)) as (L' & Hs3).
      exists L'; pt Hs1; pt Hs2; pt (Hcs W Lf).
      unfold R_next.
      replace (x - (c + 3 * G + 10)) with (x - c - 3 * G - 10) by qlia; exact Hs3. }
    destruct Hrec as (L' & R' & Hus' & He' & Hreq).
    exists L', R'; repeat split; [ exact Hus' | exact He' | intro L ].
    destruct (Hstep L) as (L1 & Hs1), (Hreq L1) as (L2 & Hs2).
    exists L2; etp Hs1; exact Hs2.
Qed.

(* Single-clause ClA barrier closure & main theorem *)

(* The EPush supplies the entry CallSem for dispatching J l_b into Gb. *)
Definition barrierOK (uA uB : UEntry) (nb_ev : Ev) : bool :=
  match uA.(u_p), nb_ev with
  | EEmpty, EPush _ _ _ =>
      let cfA := uA.(u_cf) in
      let cfB := uB.(u_cf) in
      let aA := uA.(u_a) in
      let GA := uA.(u_G) in
      let GB := uB.(u_G) in
      let c_k := GB + 1 - e5_m uA uB - 4 in
      let M := u_M uA in
      let head_ok := (500 <=? M) && (GA mod 8 =? 2) && (cfA mod 8 =? 0) && (c_k mod 8 =? 3) in
      let tail_ok := 3 * GA + 16 <=? 3 * 92 + 2 * cfA in
      let lb_ok := (c_k + 163 <=? GA) && (M + c_k + 164 <=? 3 * GA - 12) in
      let e5_ok := (cfB + 7 <=? aA) && (aA - cfB <? 3 * GB + 10) && ((aA - cfB) mod 3 =? 1) in
      head_ok && tail_ok && lb_ok && e5_ok
  | _, _ => false
  end.

Definition clauseAOK (M z H : N) : bool :=
  (M <=? z) && (z mod 8 =? 3) && (H mod 8 =? 2) &&
  (M + 3 * 92 + 2 * z <=? H + phi z H).

Lemma ret_to_lb M GA c_k go t :
  500 <= M -> GA mod 8 = 2 -> c_k mod 8 = 3 ->
  c_k + 163 <= GA -> M + c_k + 164 <= 3 * GA - 12 ->
  RetKind GA go t ->
  let l_b := go - c_k - 4 in
  163 <= l_b /\ l_b mod 2 = 1 /\ GOk (l_b - 1) t /\ (isRst t = false -> M + 159 <= l_b - 1).
Proof.
  unfold RetKind, NormalRet, GOk, GEven, GMod8.
  destruct (isRst t); intros HM HGA Hck Hc Hm Hr; cbv zeta.
  - destruct Hr; repeat split; try discriminate; qlia.
  - destruct Hr as [-> | [-> | ->]]; repeat split; intros; qlia.
Qed.

Lemma fresh_step uA uB nb_ev LpB RpB L W :
  USem uA ->
  USemAt uB LpB RpB ->
  EvSem nb_ev LpB (retEntry uB RpB (e5_ret uA uB)) ->
  barrierOK uA uB nb_ev = true ->
  ClA (u_M uA) W ->
  StepsTo (Mode (u_M uA)) (cfgC L (encF W)).
Proof.
  intros HuA HuB Hnb Hbar HA.
  destruct uA as [cfA [| | | ] aA GA ? ? ?], uB as [cfB pB aB GB ? ? ?],
    nb_ev as [| | |p_b a_b Gb]; try discriminate.
  destruct HuA as (LpA & RpA & L0A & RA & HhdA & HpA & (_ & HcallA) & _).
  destruct HuB as (L0B & RB & HhdB & _ & (HGB & HcallB) & _).
  destruct Hnb as (Lpn & Rpn & _ & HGb & HnbC).
  unfold barrierOK, u_M, e5_ret, e5_m, retEntry in *; cbn [u_cf u_p u_a u_G] in *.
  cbv zeta in Hbar; splb.
  set (m := (aA - cfB - 7) / 3) in *.
  set (c_k := GB + 1 - m - 4) in *.
  set (M := cfA + 7) in *.
  destruct W as [|[x h1 | ] rest]; try contradiction.
  destruct HA as [HxM Ht]; cbn [Tail] in Ht.
  destruct (x =? 3) eqn:Hx3; splb; [ lia | ].
  destruct Ht as (Hx8 & _ & HH1c & Htr).
  assert (Hxr3 : (x - cfA =? 3) = false) by bfalse.
  edestruct (HhdA x h1 rest L) as (L1 & Hs1); [ unfold M in *; qlia | ].
  edestruct (HcallA (B (x - cfA) h1 :: rest) L1) as (LfA & Hs2 & HretA);
    [ cbn [hdOk itemOk]; unfold M in *; qlia | ].
  exists (cfgC LfA (callR GA (B (x - cfA) h1 :: rest))); split; [ | pt Hs1; exact Hs2 ].
  apply MCall.
  + unfold GOk; cbn [isRst]; rewrite Hxr3; split; [ lia | assumption ].
  + cbn [Tail]; rewrite Hxr3; repeat split; try assumption; try qlia.
    unfold TailB, GEven, GMod8 in HH1c |- *.
    destruct (isRst rest), HH1c as ((HHge & HHmod) & HHbound); repeat split;
      try assumption; [ qlia | pose proof (phi_le_16 x h1); qlia ].
  + intros _ go t Hrk Htl.
    set (l_b := go - c_k - 4).
    edestruct (ret_to_lb M GA c_k go t) as (Hlbge & Hlbo & HlbG & HlbB);
      [ assumption .. | ].
    fold l_b in Hlbge, Hlbo, HlbG, HlbB.
    assert (HE5ic : iCall GB (B (aA - cfB) go) = Some (ILocal (GB + 2 * m + 4) [J l_b]))
      by (unfold l_b, c_k, m; solve_icall).
    assert (HJic : iCall Gb (J l_b) = Some (IOpen MReset (l_b - 1)))
      by solve_icall.
    destruct (iCall_sound _ _ _ HE5ic) as (_ & HhvB & HcsB).
    destruct (iCall_sound _ _ _ HJic) as (_ & HhvJ & _ & HcsJ).
    assert (HtOk : hdOk t) by (eapply tail_hdOk; eassumption).
    destruct (HretA I go t) as (Lret & Hr1),
      (HpA (B aA go :: t) Lret) as (Lstart & Hr2),
      (HhdB aA go t Lstart ltac:(qlia)) as (L3 & Hprep),
      (HcallB (B (aA - cfB) go :: t) L3 HhvB) as (LfB & HsB & HretB),
      (HretB I (GB + 2 * m + 4) (J l_b :: t)) as (L2 & Hs3),
      (HnbC (J l_b :: t) L2 HhvJ) as (LfN & Hs4 & _),
      (HcsJ t LfN HtOk) as (Lf2 & Hs5 & Hret2).
    exists (cfgC Lf2 (callR (l_b - 1) t)); split.
    * apply MCall.
      -- exact HlbG.
      -- exact (tail_of_prev_g_shrink go (l_b - 1) t ltac:(unfold l_b; lia) Htl).
      -- intro Hnr; unfold GOk in HlbG; rewrite Hnr in HlbG.
         apply canRet_bounce;
           [ assumption | exact (proj2 HlbG) | exact (HlbB Hnr) | exact Hret2 ].
    * rewrite <- app_assoc, <- encI_app in Hr1.
      pt Hr1; epstep Hr2; pt Hprep; pt HsB; pt (HcsB t LfB); pt Hs3; pt Hs4; exact Hs5.
Qed.

Lemma barrier_nonhalt uA uB nb_ev LpB RpB L0 z0 H0 {start} :
  USem uA ->
  USemAt uB LpB RpB ->
  EvSem nb_ev LpB (retEntry uB RpB (e5_ret uA uB)) ->
  barrierOK uA uB nb_ev = true ->
  clauseAOK (u_M uA) z0 H0 = true ->
  start -->* cfgC L0 (encF [B z0 H0]) ->
  ~ halts tm start.
Proof.
  intros HuA HuB Hnb Hbar HclA Hinit.
  set (M := u_M uA) in *.
  assert (HM : 500 <= M).
  { unfold barrierOK in Hbar; destruct (u_p uA), nb_ev; try discriminate.
    cbv zeta in Hbar; splb; assumption. }
  eapply multistep_nonhalt; [ exact Hinit | ].
  eapply progress_nonhalt with (P := Mode M).
  - intros c Hm.
    destruct Hm as [L W HA | L G W HG Ht Hcontinue].
    + exact (fresh_step uA uB nb_ev LpB RpB L W HuA HuB Hnb Hbar HA).
    + exact (call_step M HM L G W HG Ht Hcontinue).
  - apply MFresh; unfold clauseAOK in HclA; splb; split; [ assumption | ].
    cbn [Tail]; beq_f (z0 =? 3); unfold TailB, GMod8; cbn [isRst].
    pose proof (phi_le_16 z0 H0).
    repeat split; try exact I; try qlia; assumption.
Qed.

Definition run_cert_gen_from (initial : list Item) (K waves fuel : nat) : option bool :=
  let? e1 := foldM (feed fuel []) base_items EEmpty in
  let? entries := runWaves K fuel [] (Some base_cutoff) e1 in
  let '(us, _) := entries in
  match us with
  | uA :: uB :: _ =>
      let? nb_ev := feed fuel us uB.(u_p)
        (B uB.(u_a) (e5_ret uA uB)) in
      let? ew := foldM (feed fuel us) initial EEmpty in
      let? wave := runWaves waves fuel us None ew in
      let '(_, e) := wave in
      match e with
      | EPush EEmpty aW GW =>
          Some (barrierOK uA uB nb_ev && clauseAOK (u_M uA) aW (3 * GW + 4))
      | _ => None
      end
  | _ => None
  end.

Definition run_cert_gen := run_cert_gen_from [blank_item].

Lemma init_to_blank : exists L, c0 -->+ cfgC L (encF [blank_item]).
Proof.
  destruct (checkReq_sound _ _ _ _ _ macro_blank) as [Lo Hs].
  pose proof (Hs 0 [] [] (fun _ => conj eq_refl eq_refl)) as H'.
  rewrite decR_app, decR_P0T, !app_nil_r in H'.
  exists (decL Lo); pt c0_to_init.
  unfold encF; cbn [blank_item encI]; use_prog H'.
Qed.

Lemma run_cert_sound_from initial start K waves fuel :
  (exists L, start -->* cfgC L (encF initial)) ->
  run_cert_gen_from initial K waves fuel = Some true -> ~ halts tm start.
Proof.
  unfold run_cert_gen_from; intros Hinit Hchk.
  inv_bind Hchk e1 Hf1.
  inv_bind Hchk entries Hbu; destruct entries as [us eK].
  pose proof (foldM_sound (feed fuel []) (feed_sound fuel [] (Forall_nil _))
                base_items EEmpty [] P0 e1 evSem_empty Hf1) as He1.
  destruct (runWaves_sound K fuel [] (Some _) e1 [] _ _ _ (Forall_nil _) He1 uHead_base Hbu)
    as (_ & _ & Hus & _ & _).
  destruct us as [|uA [|uB us_rest]]; try discriminate.
  inversion Hus as [|? ? HuA Hus1]; subst.
  inversion Hus1 as [|? ? HuB _]; subst.
  inv_bind Hchk nb_ev HfeedNb.
  inv_bind Hchk ew Hfw.
  inv_bind Hchk wave Hch; destruct wave as [usW eW].
  destruct eW as [| | |[| | |] aW GW]; try discriminate.
  inv Hchk; splb.
  pose proof (foldM_sound _ (feed_sound fuel _ Hus)
                initial EEmpty [] P0 ew evSem_empty Hfw) as Hew.
  destruct (runWaves_sound waves fuel _ None ew [] _ _ _ Hus Hew I Hch)
    as (Lw & Rw & _ & (LpW & RpW & HpW & HcallW) & Hreq).
  destruct Hinit as [L1 Hs0], (Hreq L1) as [L2 Hs1],
    (callSem_nil _ _ _ _ _ HcallW L2) as [L3 Hs2],
    (HpW [B aW (3 * GW + 4)] L3) as [L0 Hs3].
  destruct HuB as (LpB & RpB & HuB).
  pose proof HuB as (_ & _ & _ & HpB & _).
  pose proof (feed_sound fuel _ Hus _ _ _ _ _ HpB HfeedNb) as Hnb.
  eapply (barrier_nonhalt uA uB nb_ev LpB RpB L0 aW (3 * GW + 4) HuA HuB Hnb);
    [ assumption | assumption | ].
  et Hs0; et Hs1; etp Hs2; exact Hs3.
Qed.

Lemma run_cert_sound K waves fuel :
  run_cert_gen K waves fuel = Some true -> ~ halts tm c0.
Proof.
  apply run_cert_sound_from.
  destruct init_to_blank as [L H].
  exists L; apply progress_evstep; exact H.
Qed.

Definition cert_cache_waves : nat := 389%nat.
Definition cert_waves : nat := 396%nat.
Definition cert_fuel : nat := 200%nat.

Lemma cert_ok : run_cert_gen cert_cache_waves cert_waves cert_fuel = Some true.
Proof. vm_check_eq. Qed.

Theorem nonhalt : ~ halts tm c0.
Proof. exact (run_cert_sound cert_cache_waves cert_waves cert_fuel cert_ok). Qed.

Print Assumptions nonhalt.
