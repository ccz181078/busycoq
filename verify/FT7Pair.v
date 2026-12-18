(* Fractal type 7, machines 22 and 21. Based on ddwalias's BusyCoq PR #158.
   Both blank starts reach the same call system. The cache and the two
   paths to its inductive invariant are computed, not stored as traces. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import NArith Lia String Bool List.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope N_scope.
Local Set Default Goal Selector "!".

Module TM22.
Definition tm := Eval compute in (TM_from_str "1RB1LE_0RC1RC_0RD0RB_1RE0RF_1LA0LE_---1RB").

Local Notation "c --> c'" := (c -[ tm ]-> c') (at level 40).
Local Notation "c -->* c'" := (c -[ tm ]->* c') (at level 40).
Local Notation "c -->+ c'" := (c -[ tm ]->+ c') (at level 40).

(* Arithmetic and tape notation. *)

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
(* Canonical list sym building blocks via BusyCoq's lpow *)

Definition lp {A} (xs : list A) (n : N) : list A := lpow xs (N.to_nat n).
Arguments lp {A} _ _ : simpl never.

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

Lemma c_1_0_0 L R : cfgC L (rP 1 ++ r1 2 ++ R) -->+ cfgC (r1 2 ++ r0 2 ++ L) R.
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

Lemma e_pos_0 k U D :
  1 <= k -> cfgE (r1 k ++ r0 1 ++ U) D -->+ cfgE U (rP (k - 1) ++ r1 1 ++ D).
Proof.
  intro; unfold cfgE, lp; rewrite !Str_app_assoc.
  replace (N.to_nat k) with (1+N.to_nat (k-1))%nat by lia.
  generalize (N.to_nat (k-1)) (const S0 <* U) (D *> const S0).
  change (N.to_nat 1) with 1%nat.
  intros n l r; es' n & l r.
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

Lemma c_zeros_even q L R : cfgC L (r1 (2*q) ++ R) -->* cfgC (rA q ++ L) R.
Proof.
  unfold cfgC, lp; rewrite !Str_app_assoc, N.mul_comm, N2Nat.inj_mul.
  generalize (N.to_nat q) (const S0 <* L) (R *> const S0).
  change (N.to_nat 2) with 2%nat.
  intros n l r; es' n & l r.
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

(* One stack alphabet for both sides.  Omission of a symbol at either
   end is a failed match on an open segment, a blank on the whole tape.
   The two long runs reversed by C and E are stored in one cell each. *)
Inductive Tok := Z0 | Ones (k : N) | Alt (k : N).
Definition word t :=
  match t with Z0 => r0 1 | Ones k => r1 k | Alt k => rA k end.
Fixpoint dec ts :=
  match ts with [] => [] | t::r => word t ++ dec r end.
Definition zeros k := repeat Z0 (N.to_nat k).
Definition push t r :=
  match t, r with
  | Ones 0, _ | Alt 0, _ => r
  | Ones k, Ones n::u => Ones (k+n)::u
  | Alt k, Alt n::u => Alt (k+n)::u
  | _, _ => t::r
  end.

Lemma dec_app x y : dec (x ++ y) = dec x ++ dec y.
Proof. induction x; cbn [dec app]; [reflexivity | now rewrite IHx, app_assoc]. Qed.

Lemma dec_zeros k : dec (zeros k) = r0 k.
Proof.
  unfold zeros, lp; induction (N.to_nat k); cbn [dec repeat lpow word]; now f_equal.
Qed.

Lemma dec_push t r : dec (push t r) = word t ++ dec r.
Proof.
  destruct t as [|[|k]|[|k]], r as [|[] u]; cbn [push dec word]; try reflexivity;
    rewrite lp_add, app_assoc; reflexivity.
Qed.

Ltac tok_norm :=
  repeat (rewrite dec_app || rewrite dec_push || rewrite dec_zeros || cbn [dec word]);
  sym_eq.
Ltac use_prog H := eapply (progress_conv H); f_equal; tok_norm.

Inductive Scan := SC (l r : list Tok) | SE (l r : list Tok).
Definition read0 (blank : bool) l r :=
  match r with
  | Z0::s => Some (SC l s)
  | [] => when blank; Some (SC l [])
  | _ => None
  end.
Definition scan (blank : bool) (st : option Scan) :=
  let? s := st in
  match s with
  | SC l [] => when blank; Some (SE l [Ones 2])
  | SC l (Ones k::r) =>
      if k =? 1 then read0 blank (Z0::Z0::l) r
      else when 2 <=? k; Some (SC (push (Alt (k/2)) l) (push (Ones (k mod 2)) r))
  | SC l (Z0::Ones k::r) =>
      if k =? 2 then read0 blank (Z0::Alt 1::Z0::l) r
      else when 3 <=? k; Some (SC (Ones 2::Z0::Z0::l) (push (Ones (k-3)) r))
  | SC l (Z0::Z0::Ones k::r) =>
      when 1 <=? k; Some (SE l (Z0::Z0::push (Ones (k-1)) r))
  | SC l (Z0::Z0::Z0::r) => Some (SE l (push (Ones 2) r))
  | SE [] r => when blank; Some (SC [Ones 2] r)
  | SE (Z0::l) r => Some (SC (push (Ones 2) l) r)
  | SE (Alt k::l) r => when 1 <=? k; Some (SE l (push (Ones (2*k)) r))
  | SE (Ones k::l) r =>
      when 1 <=? k;
      let r' := push (Ones 2) r in
      match l with
      | [] => when blank; Some (SC [Ones 2] (zeros (k-1) ++ r'))
      | Z0::t => Some (SE t (zeros (k-1) ++ r'))
      | Alt m::t => when 1 <=? m; Some (SE (push (Alt (m-1)) t) (zeros k ++ r'))
      | _ => None
      end
  | _ => None
  end.

Definition atScan L R s :=
  match s with
  | SC l r => cfgC (dec l ++ L) (dec r ++ R)
  | SE l r => cfgE (dec l ++ L) (dec r ++ R)
  end.

Lemma scan_ok b L R s t :
  (b = true -> L = [] /\ R = []) ->
  scan b (Some s) = Some t -> atScan L R s -->+ atScan L R t.
Proof.
  intro Hb.
  Ltac go :=
    let Hs := fresh in cbn [scan obind read0]; intro Hs;
    repeat match type of Hs with
    | (if ?b then _ else _) = _ => destruct b eqn:?; try discriminate
    end; try discriminate; inv Hs; splb;
    try match goal with HH : true = true -> _ |- _ => destruct (HH eq_refl) as [-> ->] end;
    cbn [atScan]; repeat (rewrite dec_app || rewrite dec_push || rewrite dec_zeros || cbn [dec word]);
    rewrite ?app_nil_r, <- ?app_assoc.
  destruct s as [l [|[|k|] r] | [|[|k|m] l] r]; try discriminate.
  - go; apply c_nil.
  - destruct r as [|[|k|] u]; try discriminate.
    + destruct u as [|[|v|] u]; try discriminate.
      * go; cstep.
      * go; replace v with (1+(v-1)) at 1 by lia; rewrite lp_add; cstep.
    + destruct (k =? 2) eqn:Hk.
      * apply N.eqb_eq in Hk; subst k; destruct u as [|[] u]; try discriminate; go; cstep.
      * cbn [scan obind]; rewrite Hk; go.
        use_prog (c_1_0_0 (dec l ++ L) (r1 (k-3) ++ dec u ++ R)).
  - destruct (k =? 1) eqn:Hk.
    + apply N.eqb_eq in Hk; subst k; destruct r as [|[] u]; try discriminate; go; cstep.
    + cbn [scan obind]; rewrite Hk; go.
      use_prog (c_zeros_even_pos (k/2) (dec l ++ L) (r1 (k mod 2) ++ dec r ++ R) ltac:(qlia)).
  - go; apply e_nil.
  - go; apply e_0.
  - destruct l as [|[|v|m] u]; try discriminate.
    + go; use_prog (e_pos_nil k (dec r) ltac:(lia)).
    + go; use_prog (e_pos_0 k (dec u ++ L) (dec r ++ R) ltac:(lia)).
    + go.
    + go; rewrite (lp_pair_pos m ltac:(lia)).
      use_prog (e_pos_0 (k+1) (rA (m-1) ++ dec u ++ L) (dec r ++ R) ltac:(lia)).
  - go; apply e_repA_pos; assumption.
Qed.

Definition run b n l r := Pos.iter (scan b) (Some (SC l r)) n.
Lemma run_ok b n l r l' r' :
  run b n l r = Some (SC l' r') ->
  forall L R, (b = true -> L=[] /\ R=[]) ->
    cfgC (dec l ++ L) (dec r ++ R) -->+ cfgC (dec l' ++ L) (dec r' ++ R).
Proof.
  intros H L R Hb.
  pose (rel x y := match x, y with
    | _, None => True | None, _ => False
    | Some s, Some t => atScan L R s -->+ atScan L R t end).
  assert (tr : forall x y z, rel x y -> rel y z -> rel x z).
  { intros [x|] [y|] [z|]; unfold rel; try tauto; apply progress_trans. }
  assert (step : forall x, rel x (scan b x)).
  { intros [s|]; [destruct (scan b (Some s)) eqn:E | ]; try exact I.
    eapply scan_ok; eauto. }
  assert (it : forall x, rel x (Pos.iter (scan b) x n)).
  { clear H; induction n; intro x; cbn [Pos.iter].
    - eapply tr; [eapply tr; apply IHn|apply step].
    - eapply tr; apply IHn.
    - apply step. }
  specialize (it (Some (SC l r))); unfold run in H; rewrite H in it; exact it.
Qed.

(* Finite scans have arbitrary external tapes. A residual left stack
   is obtained from the computation itself, not supplied as a trace. *)
Definition leftover s := match s with Some (SC l _) => l | _ => [] end.

Lemma segment n l r l' r' :
  run false n l r = Some (SC l' r') -> forall L R,
    cfgC (dec l ++ L) (dec r ++ R) -->+ cfgC (dec l' ++ L) (dec r' ++ R).
Proof. intros H L R; apply (run_ok _ _ _ _ _ _ H); discriminate. Qed.

Definition P0T := [Z0; Ones 20; Z0; Z0; Ones 93].
Definition P0 : list sym := rP 1 ++ r1 19 ++ rP 2 ++ r1 92.
Definition base_z : N := 55.
Definition base_value : N := 646.
Definition R_wrap1 := [Z0; Ones 16; Z0; Z0; Ones 4] ++ zeros 92 ++ [Ones 2; Z0; Z0; Ones 1].
Definition R_wrap2 := [Ones 36] ++ zeros 284 ++ [Ones 2; Z0; Z0; Ones 1].
Definition startB z h := zeros z ++ [Ones 2; Z0; Z0; Ones (1+h)].

(* The left frame drives a sequence of right excursions in pairs. *)

Definition F (p k : N) (L : list sym) : list sym :=
  r1 (p + 1) ++ r0 1 ++ rA k ++ r0 1 ++ L.

Lemma eDrain_frame p k L D :
  cfgE (F p k L) D -->+ cfgC (r1 2 ++ L) (r1 (2 * k) ++ rP p ++ r1 1 ++ D).
Proof.
  unfold F; pstep e_pos_0; replace (p + 1 - 1) with p by qlia.
  epstep e_repA; apply e_0.
Qed.

(* A signal is one complete right excursion, including the return across
   every pair 11. No intermediate turning point is part of its interface. *)
Definition PhiStep (R R' : list sym) :=
  forall L, cfgC L R -->+ cfgE L R'.

Fixpoint PhiStepNat (n : nat) (R R' : list sym) : Prop :=
  match n with
  | O => R = R'
  | S k => exists U, PhiStep R U /\ PhiStepNat k U R'
  end.
Definition PhiStepN (n : N) := PhiStepNat (N.to_nat n).

Lemma phiStep_1 {R R'} : PhiStep R R' -> PhiStepN 1 R R'.
Proof. intro H; exists R'; split; [exact H | reflexivity]. Qed.

Lemma phiStepN_add a b R U V :
  PhiStepN a R U -> PhiStepN b U V -> PhiStepN (a+b) R V.
Proof.
  unfold PhiStepN; rewrite N2Nat.inj_add; revert R.
  induction (N.to_nat a); cbn [Nat.add PhiStepNat].
  - intros ? ->; trivial.
  - intros ? (X & H & HX) HU; exists X; auto.
Qed.

Lemma phiStep_even_pad m R R' :
  PhiStep R R' -> PhiStep (r1 (2*m) ++ R) (r1 (2*m) ++ R').
Proof. intros H L; epstep c_zeros_even; pet (H _); apply e_repA. Qed.

Lemma phiStepN_even_pad n m R R' :
  PhiStepN n R R' -> PhiStepN n (r1 (2*m) ++ R) (r1 (2*m) ++ R').
Proof.
  unfold PhiStepN; revert R; induction (N.to_nat n); cbn [PhiStepNat].
  - intros ? ->; reflexivity.
  - intros ? (X & H & HX); eexists; split; [apply phiStep_even_pad, H | auto].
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
  intros k L; use_prog (c_ge3 L (r + 3*(k+1)) W ltac:(lia)).
Qed.

Lemma phiStep_two_0 q W :
  PhiStep (r1 (2 * q) ++ rP 2 ++ r1 1 ++ W) (r1 (2 * q) ++ rP 2 ++ W).
Proof. apply phiStep_even_pad; intro; apply c_2_0. Qed.

Lemma phiStepN_two_zeros m q r W :
  PhiStepN m (r1 (2 * q) ++ rP 2 ++ r1 (r + m) ++ W) (r1 (2 * q) ++ rP 2 ++ r1 r ++ W).
Proof.
  replace (rP 2 ++ r1 r ++ W)
    with (r1 (2 * (0 * m)) ++ rP 2 ++ r1 (r + 0) ++ W) by sym_eq.
  apply phiStepN_even_pad, (phiStepN_shift 0 (fun k => rP 2 ++ r1 (r + k) ++ W) m).
  intros k L; use_prog (c_2_0 L (r1 (r+k) ++ W)).
Qed.

Lemma phiStep_two_pos q k W :
  PhiStep (r1 (2 * q) ++ rP 2 ++ rP k ++ W) (r1 (2 * q) ++ rP (k + 2) ++ W).
Proof. apply phiStep_even_pad; intro; apply c_2_cons. Qed.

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

Lemma guard_one b T R U :
  PhiStep R U ->
  cfgC (guardL b T) R -->+ cfgC (r0 1 ++ guardTail b T) (r1 2 ++ U).
Proof.
  intro H; pt (H _); unfold guardL, guardTail; pt (eDrain_guard 1 b T U).
  destruct (b =? 0) eqn:Hb; splb.
  - subst b; use_prog (c_1_0_pos (r1 2 ++ T) 1 (r1 1 ++ U) (N.le_refl 1)).
  - pt_eq (c_1_0_0 (r1 2 ++ T) (r1 (2*(b-1)) ++ r1 1 ++ rP 1 ++ r1 1 ++ U)).
    epstep c_zeros_even; use_prog (c_0_pos (rA (b-1) ++ r1 2 ++ r0 2 ++ r1 2 ++ T) 1 (r1 1 ++ U) (N.le_refl 1)).
Qed.

Lemma guard_two b T R U V :
  PhiStep R U -> PhiStep U V ->
  cfgC (guardL b T) R -->+ cfgC (r1 2 ++ guardTail b T) (r1 2 ++ V).
Proof. intros H K; pt (guard_one b T _ _ H); pt (phiStep_even_pad 1 _ _ K _); apply e_0. Qed.

Lemma guard_succ b T :
  r1 2 ++ guardTail (b+1) T = guardL b (r1 2 ++ T).
Proof. unfold guardL, guardTail; beq_f (b+1 =? 0); sym_eq. Qed.

Lemma guard_pair_sweep b T R R1 R2 :
  PhiStep R R1 ->
  PhiStep R1 R2 ->
  cfgC (guardL (b + 1) T) R -->+ cfgC (guardL b (r1 2 ++ T)) (r1 2 ++ R2).
Proof.
  intros H K; rewrite <- guard_succ; eapply guard_two; eassumption.
Qed.

Lemma phi_two n R V :
  PhiStepN (2+n) R V ->
  exists U W, PhiStep R U /\ PhiStep U W /\ PhiStepN n W V.
Proof.
  unfold PhiStepN; rewrite N2Nat.inj_add; intros (U & H & W & K & Hrest); exists U,W; auto.
Qed.

Lemma guard_pairs j b T R R' :
  PhiStepN (2 * j) R R' ->
  cfgC (guardL (b + j) T) R -->* cfgC (guardL b (r1 (2 * j) ++ T)) (r1 (2 * j) ++ R').
Proof.
  revert b T R R'; induction j as [|j IH] using N.peano_ind; intros b T R R' H.
  - change (R = R') in H; subst R'; apply evstep_refl'; f_equal; unfold guardL; sym_eq.
  - replace (2 * N.succ j) with (2 + 2*j) in H by lia.
    destruct (phi_two _ _ _ H) as (R1 & R2 & Hp1 & Hp2 & Hrest).
    replace (b + N.succ j) with ((b + j) + 1) by qlia.
    etp (guard_pair_sweep (b + j) T R R1 R2 Hp1 Hp2).
    et (IH b (r1 2 ++ T) (r1 2 ++ R2) (r1 2 ++ R') (phiStepN_even_pad (2 * j) 1 R2 R' Hrest)).
    apply evstep_refl'; f_equal; unfold guardL; sym_eq.
Qed.

Lemma guardTail_complete b T R R' :
  PhiStepN (2*b+1) R R' ->
  cfgC (r1 2 ++ guardTail b T) R -->+ cfgC (r1 (2*b+4) ++ T) (rP 2 ++ r1 (2*b+1) ++ R').
Proof.
  revert T R R'; induction b as [|b IH] using N.peano_ind; intros T R R' H.
  - change (exists U, PhiStep R U /\ U=R') in H; destruct H as (U & Hp & ->).
    pt (Hp _); unfold guardTail; cbn [N.eqb].
    pt_eq (e_pos_0 3 (r0 1 ++ r1 2 ++ T) R' ltac:(lia)).
    use_prog (e_0 (r1 2 ++ T) (rP 2 ++ r1 1 ++ R')).
  - replace (2*N.succ b+1) with (2+(2*b+1)) in H by lia.
    destruct (phi_two _ _ _ H) as (U & W & Hp & Hq & Hrest).
    replace (N.succ b) with (b+1) by lia; rewrite guard_succ.
    pt (guard_two b (r1 2 ++ T) _ _ _ Hp Hq).
    use_prog (IH (r1 2 ++ T) (r1 2 ++ W) (r1 2 ++ R') (phiStepN_even_pad _ 1 _ _ Hrest)).
Qed.

Lemma guard_complete b T R R' :
  PhiStepN (2 * b + 3) R R' ->
  cfgC (guardL b T) R -->+ cfgC (r1 (2 * b + 4) ++ T) (rP 2 ++ r1 (2 * b + 3) ++ R').
Proof.
  intro H; replace (2*b+3) with (2+(2*b+1)) in H by lia.
  destruct (phi_two _ _ _ H) as (U & W & Hp & Hq & Hrest).
  pt (guard_two b T _ _ _ Hp Hq).
  use_prog (guardTail_complete b T _ _ (phiStepN_even_pad _ 1 _ _ Hrest)).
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
  pt (guard_one b T _ _ (phiStep_even_pad q _ _ (fun L => c_ge3 L 4 R_after ltac:(lia)))).
  use_prog (c_zeros_even_pos (q+2) (r0 1 ++ guardTail b T) (rP 1 ++ R_after) ltac:(lia)).
Qed.

Lemma c_1_even_zeros_W h L W D :
  1 <= h ->
  PhiStep W D ->
  cfgC L (rP 1 ++ r1 (2 * h) ++ W) -->+ cfgC (r1 2 ++ L) (rP 1 ++ r1 (2 * h - 1) ++ D).
Proof.
  intros Hh HW.
  pt_eq (c_1_0_0 L (r1 (2 * (h - 1)) ++ W)).
  epstep c_zeros_even; pt (HW _); epstep e_repA.
  replace (r1 2 ++ r0 2 ++ L) with (r1 2 ++ r0 1 ++ r0 1 ++ L) by sym_eq.
  pstep e_pos_0; pestep e_0; apply evstep_refl'; f_equal; sym_eq.
Qed.

Lemma boundary_two_sweep_eps0 b q h T W D :
  1 <= h ->
  PhiStep W D ->
  cfgC (guardL b T) (r1 (2 * q) ++ rP 4 ++ r1 (2 * h) ++ W) -->+
  cfgC (F 2 (q + 1) (guardTail b T)) (rP 1 ++ r1 (2 * h - 1) ++ D).
Proof.
  intros Hh HW; pstep boundary_common; pet (c_1_even_zeros_W h _ W D Hh HW).
  apply evstep_refl'; f_equal; unfold F.
  rewrite (lp_pair_pos (q + 2) ltac:(lia)); sym_eq.
Qed.

Lemma boundary_two_sweep_eps1 b q h T W D :
  1 <= h ->
  PhiStep W D ->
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
  destruct Hpre as [L1 Hpre].
  set (r := [Z0; Ones 12; Z0; Z0; Ones 11; Z0; Z0; Ones 34] ++ zeros 109).
  set (t := leftover (run false 480 [] r)).
  pose proof (segment 480 [] r t (P0T ++ zeros 3) ltac:(vm_check_eq) L1 (rP n ++ W)) as Hs3.
  exists (dec t ++ L1).
  replace (2 * a + 9) with (2 * (a + 2) + 5) by qlia.
  eapply progress_trans; [ apply (fused_counter2_d4 (a+2) _
    (rP 2 ++ r1 10 ++ rP (n+149) ++ W)) | ].
  - intro T; use_prog (segment 23 [Z0;Z0] ([Z0; Ones 4] ++ zeros 16)
      [Ones 2] [Z0; Z0; Z0; Ones 2; Z0; Z0; Ones 11; Z0; Z0; Z0]
      ltac:(vm_check_eq) T (rP (n+146) ++ W)).
  - replace (2 * (a+2) + 1) with (2*a+5) by qlia.
    eapply progress_trans; [ apply (fused_counter2_d4 a _
      (r1 6 ++ rP 2 ++ r1 10 ++ rP 2 ++ r1 33 ++ rP (n+109) ++ W)) | ].
    + intro T; use_prog (segment 122 [Z0;Z0] ([Z0; Ones 6; Z0; Z0; Ones 11] ++ zeros 43)
        [Ones 2] [Z0; Z0; Z0; Ones 8; Z0; Z0; Ones 11; Z0; Z0; Ones 34; Z0; Z0; Z0]
        ltac:(vm_check_eq) T (rP (n+106) ++ W)).
    + pt_eq Hpre; unfold P0; unfold P0T, r in Hs3.
      use_prog Hs3.
Qed.

(* B z h encodes 0^z 11 00 1^(h+1); J l encodes 00 1^(l+1). *)

Inductive Item :=
| B (z H : N)
| J (l : N).

Definition base_first : Item := B base_z base_value.
Definition base_second_value : N := 2536.
Definition base_items : list Item := [base_first; B 179 base_second_value].
Definition base_cutoff : N := 3678.

Fixpoint encI (xs : list Item) : list sym :=
  match xs with
  | [] => []
  | B z H :: rest => rP z ++ r1 1 ++ rP 2 ++ r1 H ++ encI rest
  | J l :: rest => rP 2 ++ r1 l ++ encI rest
  end.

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

Lemma cScan_encI W : hdOk W -> PhiStep (encI W) (itD W).
Proof.
  destruct W as [|[z H|l] rest]; intro Hv; cbn [hdOk itemOk] in Hv;
    intro L; cbn [encI itD].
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
  PhiStep W' D' ->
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
      exists L', retCfg 92 g1 t1 Lf -->+ cfgC L' (dec R_wrap1 ++ r1 g1 ++ encI t1).
Proof.
  intro Hv.
  destruct (jump_launch 8 46 (encI W) (itD W) L ltac:(lia) ltac:(lia) (cScan_encI W Hv))
    as [Hla Hrt].
  exists (F 1 0 (rA 8 ++ r1 2 ++ r0 2 ++ L)); split.
  - unfold encF, P0; rewrite <- !app_assoc; exact Hla.
  - intros g1 t1; exists (r1 2 ++ L); pet (Hrt g1 t1).
    apply evstep_refl'; f_equal; unfold R_wrap1; tok_norm.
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
  assert (Hnil : PhiStep [] (r1 2)) by exact c_nil.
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
  set (w := r1 1 ++ retR g' t').
  pose proof (phiStepN_counter (2*k-5) (2+3*j) a w) as Hp.
  replace (a + 3*(2*k-5)) with (2*h+2) in Hp by qlia.
  pose proof (phiStepN_two_zeros 5 (2+3*j) 0 (rP (2*h) ++ w)) as Hfive.
  pose proof (phiStep_1 (phiStep_two_pos (2+3*j) (2*h) w)) as Hone.
  pose proof (phiStepN_add _ _ _ _ _ Hfive (phiStepN_add _ _ _ _ _ Hone Hp)) as Hphi.
  replace (5+(1+(2*k-5))) with (2*k+1) in Hphi by qlia.
  unfold w in Hphi.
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
  unfold iCall, mkE2; intro Hic; inv_when Hic; split; [reflexivity|].
  destruct it as [z H|l];
    repeat match type of Hic with
    | (if ?b then _ else _) = _ => destruct b eqn:?; cbv zeta in Hic; try discriminate
    end; inv Hic; splb; subst.
  all: split; [cbn [itemOk]; lia | ].
  all: try solve [intros; apply call_E1; assumption
                 | intros; apply call_E5; assumption].
  all: split; [assumption || (splg; btrue) | intros rest L Hv].
  all: try solve [apply call_x5; assumption | apply call_E20; assumption | apply call_E22; assumption].
  - splg; replace (callR G (B 3 H :: rest))
      with (rP 1 ++ r1 (2 * (G / 2) + 3) ++ rP 2 ++ r1 H ++ encI rest)
      by (cbn [itD]; sym_eq).
    apply jump_call; try assumption; qlia.
  - splg; replace (callR G (J l :: rest))
      with (rP 1 ++ r1 (2 * ((G - 4) / 2) + 3) ++ rP 2 ++ r1 (l - 1) ++ encI rest)
      by (cbn [itD]; sym_eq).
    apply jump_call; try assumption; qlia.
Qed.

(* Two residue tests supply the slack needed to bound nested returns. *)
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

(* The finite path into the invariant: evaluate each block against a
   stack of pending calls. Cache returns +4, -4 and -12 relative to 3G. *)

Inductive Ev :=
| EEmpty
| EP0_1 (G1 : N)
| EOver (G : N) (* No return is needed beyond this point. *)
| EPush (p : Ev) (a G : N). (* A call at G feeds B a go into p on return go. *)

(* All assertions start at the current TM configuration. A continuation
   may resume at any point already known to lead to its return frame. *)
Definition Ready W c := exists L, c -->* cfgC L (encF W).

Definition Call G (K : N -> list Item -> Q * tape -> Prop) W c :=
  g_okb G = true /\
  (hdOk W -> exists L, c -->+ cfgC L (callR G W) /\
    forall g t d, d -->* retCfg G g t L -> K g t d).

Fixpoint EvSem (e : Ev) W c : Prop :=
  match e with
  | EEmpty => Ready W c
  | EPush p a G => Call G (fun g t => EvSem p (B a g :: t)) W c
  | EOver G => Call G (fun _ _ _ => True) W c
  | EP0_1 G => Call G (fun h t d =>
      G = 280 -> 668 <= h -> g_okb h = true ->
      Call h (fun g r => Ready (base_first :: B (h-665) g :: r)) t d) W c
  end.

Lemma launch W c :
  Ready W c ->
  Call 92 (fun g t d => g_okb g = true -> EvSem (EP0_1 g) t d) W c.
Proof.
  intros (L0 & H0); split; [reflexivity | intro Hv].
  destruct (p0_stage0 W L0 Hv) as (Lf & Hlaunch & Hr).
  exists Lf; split; [epstep H0; exact Hlaunch | ].
  intros G1 W1 c1 H1 HG1; split; [exact HG1 | intro Hv1].
  destruct (Hr G1 W1) as (L & HR).
  set (t := skipn 2 (leftover (run false 282 [] R_wrap1))).
  set (u := skipn 3 (leftover (run false 889 (Ones 2::t) R_wrap2))).
  assert (Hstage1 : run false 282 [] R_wrap1 =
    Some (SC (Alt 19::Z0::t) [Z0;Ones 1])) by vm_check_eq.
  assert (Hstage2 : run false 889 (Ones 2::t) R_wrap2 =
    Some (SC (Z0::Alt 1::Z0::u) [Z0;Ones 1])) by vm_check_eq.
  exists (F 2 18 (dec t ++ L)); split.
  - epstep H1; pt HR; pt (segment _ _ _ _ _ Hstage1 L (r1 G1 ++ encI W1)).
    cbn [dec word]; rewrite app_nil_r; pet (c_1_even_encI G1 _ W1 HG1 Hv1).
    apply evstep_refl'; f_equal; unfold F; rewrite (lp_pair_pos 19 ltac:(lia)); sym_eq.
  - intros G2 W2 c2 H2 -> H668 HG2; split; [exact HG2 | intro Hv2].
    exists (F 1 1 (dec u ++ L)); split.
    + epstep H2; pt (retCfg_drain 280 G2 W2 2 18 _).
      pose proof (segment _ _ _ _ _ Hstage2 L (r1 G2 ++ encI W2)) as Hs2.
      unfold R_wrap2 in Hs2.
      eapply progress_trans; [eapply (progress_conv Hs2); [f_equal; tok_norm | reflexivity] | ].
      unfold F; cbn [dec word]; rewrite app_nil_r, <- !app_assoc; apply c_1_even_encI; assumption.
    + intros g3 t3 c3 H3.
      set (r := [Ones 2] ++ zeros 671).
      set (v := leftover (run false 2903 (Ones 2::u) r)).
      pose proof (segment 2903 (Ones 2::u) r v (P0T ++ startB 55 646 ++ zeros 3)
        ltac:(vm_check_eq) L (rP (G2-668) ++ r1 1 ++ retR g3 t3)) as Hs.
      exists (dec v ++ L); et H3; etp (retCfg_drain G2 g3 t3 1 1 _); apply progress_evstep.
      unfold r, P0T, startB in Hs; unfold encF, P0; cbn [base_first encI app base_z base_value].
      use_prog Hs.
Qed.

(* The same pending call can close a wave at the right edge, or
   consume 3G+10 zeros from the next block without reaching the edge. *)
Lemma pop_nil {G K c} : Call G K [] c -> K (3*G+4) [] c.
Proof.
  intros [HG H]; destruct (H I) as (L & Hs & Hr).
  apply Hr; etp Hs; apply progress_evstep, call_nil, HG.
Qed.

Lemma pop {G K x h W c} :
  Call G K (B x h :: W) c -> 3*G+13 <= x ->
  K (3*G+4) (B (x-3*G-10) h :: W) c.
Proof.
  intros [HG H] Hx; destruct (H ltac:(cbn [hdOk itemOk]; lia)) as (L & Hs & Hr).
  apply Hr; etp Hs; apply progress_evstep, call_E1; assumption.
Qed.

Lemma seed x h W c :
  base_cutoff + 3 <= x -> Ready (B x h :: W) c ->
  Ready (base_items ++ B (x - base_cutoff) h :: W) c.
Proof.
  unfold base_cutoff; intros Hx H.
  pose proof (pop (launch _ _ H) ltac:(lia) eq_refl) as H1.
  pose proof (pop H1 ltac:(lia) eq_refl ltac:(lia) eq_refl) as H2.
  replace (x - 3678) with (x-3*92-10-3*280-10-3*844-10) by lia.
  exact (pop H2 ltac:(lia)).
Qed.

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

Definition e5_m (uA uB : UEntry) : N :=
  (uA.(u_a) - uB.(u_cf) - 7) / 3.

Definition e5_ret (uA uB : UEntry) : N :=
  uB.(u_G) + 2 * e5_m uA uB + 4.

Definition Feed e it e' :=
  forall t c, EvSem e (it :: t) c -> EvSem e' t c.
Definition Sound (step : Ev -> Item -> option Ev) :=
  forall e it e', step e it = Some e' -> Feed e it e'.

Definition Head k e :=
  forall x h W c, k+3 <= x -> Ready (B x h :: W) c -> EvSem e (B (x-k) h :: W) c.

Definition USem u :=
  Head u.(u_cf) (EPush u.(u_p) u.(u_a) u.(u_G)) /\
  let f g := Feed u.(u_p) (B u.(u_a) g) in
  let x := 3*u.(u_G) in
  f (x+4) u.(u_p4) /\
  (forall e, u.(u_m4) = Some e -> f (x-4) e) /\
  (forall e, u.(u_m12) = Some e -> f (x-12) e).

Fixpoint foldM {A B} (f : A -> B -> option A) (xs : list B) (a : A) : option A :=
  match xs with
  | [] => Some a
  | x :: xs' => let? a' := f a x in foldM f xs' a'
  end.

Lemma foldM_sound step (Hs : Sound step) xs e e' :
  foldM step xs e = Some e' ->
  forall W c, EvSem e (xs ++ W) c -> EvSem e' W c.
Proof.
  revert e; induction xs as [|x xs IH]; intros e H W c He; cbn [foldM] in H.
  - inv H; exact He.
  - inv_bind H p Hp; exact (IH p H W c (Hs _ _ _ Hp _ _ He)).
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

Lemma applyCall_sound step (Hs : Sound step) onGo G it e' (K : N -> list Item -> Q * tape -> Prop) :
  applyCall step onGo G it = Some e' ->
  (forall g p, onGo g = Some p -> forall t c, K g t c -> EvSem p t c) ->
  forall W c, Call G K (it::W) c -> EvSem e' W c.
Proof.
  unfold applyCall; intros H Hon W c [_ Hc].
  inv_bind H a Ha; destruct (iCall_sound _ _ _ Ha) as (_ & Hv & Hs1).
  destruct (Hc Hv) as (L & Hlaunch & Hr).
  destruct a as [go t|md Gn].
  - inv_bind H p Hp; apply (foldM_sound _ Hs _ _ _ H).
    apply (Hon _ _ Hp), Hr; etp Hlaunch; apply progress_evstep, Hs1.
  - destruct Hs1 as [HG Hnext]; destruct md as [go Q' a| |].
    + inv_bind H p Hp; inv_bind H q Hq; inv H; split; [exact HG | intro Hv'].
      destruct (Hnext W L Hv') as (L' & Hl & Hr').
      exists L'; split; [pt Hlaunch; exact Hl|].
      intros g t d Hd; apply (foldM_sound _ Hs _ _ _ Hq), (Hon _ _ Hp), Hr.
      et Hd; apply progress_evstep, Hr'.
    + inv H; split; [exact HG | intro Hv'].
      destruct (Hnext W L Hv') as (L' & Hl & Hr').
      exists L'; split; [pt Hlaunch; exact Hl|].
      intros g t d Hd; destruct (Hr' g t) as (T & HH).
      exists T; et Hd; apply progress_evstep, HH.
    + inv H; split; [exact HG | intro Hv'].
      destruct (Hnext W L Hv') as (L' & Hl & _).
      exists L'; split; [pt Hlaunch; exact Hl | auto].
Qed.

Lemma feed_sound fuel : forall us, Forall USem us -> Sound (feed fuel us).
Proof.
  induction fuel as [|f IH]; intros us Hu e it e' H W c He; [ discriminate | ].
  cbn [feed] in H.
  pose proof (applyCall_sound _ (IH us Hu)) as applyH.
  destruct e as [|G1|G|p a G].
  - destruct (findU us it) as [[u it']|] eqn:Hu'.
    + destruct (findU_some _ _ _ _ Hu') as (x & h & -> & -> & Hin & Hx).
      destruct (proj1 (Forall_forall _ _) Hu u Hin) as (Hhead & Hp & H4 & H12).
      eapply (applyH _ _ _ _ _ H); [ | exact (Hhead x h W c Hx He) ].
      intros g p; unfold lookupU; cbv zeta.
      destruct (g =? 3*u.(u_G)+4) eqn:H1; intro Ho.
      * splb; subst g; inv Ho; exact Hp.
      * destruct (g =? 3*u.(u_G)-4) eqn:H2; [splb; subst g; exact (H4 _ Ho)|].
        destruct (g =? 3*u.(u_G)-12) eqn:H3; [splb; subst g; exact (H12 _ Ho)|].
        exact (IH _ Hu _ _ _ Ho).
    + eapply (applyH _ _ _ _ _ H); [ | exact (launch _ _ He) ].
      intros g p Ho t d Hr; cbv beta in Ho; inv_when Ho; inv Ho; apply Hr; assumption.
  - eapply (applyH _ _ _ _ _ H); [ | exact He ].
    intros g p Ho t d Hr; cbv beta in Ho; inv_when Ho.
    inv_bind Ho e55 H55; inv Ho; destruct (Hr ltac:(assumption) ltac:(assumption) ltac:(assumption)) as [Hg Hcall].
    split; [exact Hg|intro Hv]; destruct (Hcall Hv) as (L & Hs & Hret).
    exists L; split; [exact Hs|].
    intros g' t' d' Hd; exact (IH [] (Forall_nil _) _ _ _ H55 _ _ (Hret _ _ _ Hd)).
  - eapply (applyH _ _ _ _ _ H); [intros ? ? Hbad; discriminate | exact He].
  - eapply (applyH _ _ _ _ _ H); [ | exact He ].
    intros g q Hq; exact (IH _ Hu _ _ _ Hq).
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

Definition Waves cf e c :=
  match cf with Some k => Head k e | None => EvSem e [] c end.

Lemma runWaves_sound n fuel c :
  forall us cf e us' e', Forall USem us -> Waves cf e c ->
    runWaves n fuel us cf e = Some (us',e') -> Forall USem us' /\ (cf = None -> EvSem e' [] c).
Proof.
  induction n as [|n IH]; intros us cf e us' e' Hu He H; cbn [runWaves] in H.
  - inv H; split; [exact Hu|intros ->; exact He].
  - destruct e as [| | |p a G]; try discriminate.
    inv_bind H q Hq.
    pose proof (feed_sound fuel _ Hu) as Hs.
    pose proof (Hs _ _ _ Hq) as H4.
    destruct cf as [k|]; cbn [Waves] in He.
    + split; [ | discriminate].
      refine (proj1 (IH _ (Some (k+3*G+10)) q _ _ _ _ H)).
      * constructor; [ | exact Hu].
        exact (conj He (conj H4 (conj (Hs _ _) (Hs _ _)))).
      * intros x h W d Hx Hd.
        replace (x-(k+3*G+10)) with (x-k-3*G-10) by lia.
        exact (H4 _ _ (pop (He x h W d ltac:(lia) Hd) ltac:(lia))).
    + exact (IH us None q _ _ Hu (H4 _ _ (pop_nil He)) H).
Qed.

(* The two final cache entries handle a fresh P0 head and its return. *)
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

(* After the leading call, one E5 interaction leaves a reset J.
   The ordinary call invariant handles that reset, including its return. *)
Lemma fresh_step uA uB e L W :
  USem uA -> USem uB ->
  Feed uB.(u_p) (B uB.(u_a) (e5_ret uA uB)) e ->
  barrierOK uA uB e = true -> ClA (u_M uA) W ->
  StepsTo (Mode (u_M uA)) (cfgC L (encF W)).
Proof.
  intros [HhdA _] [HhdB _] Hnb Hbar HA.
  destruct uA as [cfA [| | | ] aA GA ? ? ?], uB as [cfB pB aB GB ? ? ?],
    e as [| | |p_b a_b Gb]; try discriminate.
  unfold barrierOK, u_M, e5_ret, e5_m in *; cbn [u_cf u_p u_a u_G] in *.
  cbv zeta in Hbar; splb.
  set (m := (aA - cfB - 7) / 3) in *.
  set (c_k := GB + 1 - m - 4) in *.
  set (M := cfA + 7) in *.
  destruct W as [|[x h1 | ] rest]; try contradiction.
  destruct HA as [HxM Ht]; cbn [Tail] in Ht.
  destruct (x =? 3) eqn:Hx3; splb; [ lia | ].
  destruct Ht as (Hx8 & _ & HH1c & Htr).
  assert (Hxr3 : (x - cfA =? 3) = false) by bfalse.
  destruct (HhdA x h1 rest (cfgC L (encF (B x h1::rest))) ltac:(unfold M in *; lia)
    ltac:(exists L; apply evstep_refl)) as [_ HcallA].
  destruct (HcallA ltac:(cbn [hdOk itemOk]; unfold M in *; lia)) as (LfA & Hs & HretA).
  eexists; split; [ | exact Hs ].
  apply MCall.
  + unfold GOk; cbn [isRst]; rewrite Hxr3; split; [ lia | assumption ].
  + cbn [Tail]; rewrite Hxr3; repeat split; try assumption; try qlia.
    unfold TailB, GEven, GMod8 in HH1c |- *.
    destruct (isRst rest), HH1c as ((HHge & HHmod) & HHbound); repeat split;
      try assumption; [ qlia | pose proof (phi_le_16 x h1); qlia ].
  + intros _ go t Hrk Htl.
    set (l_b := go - c_k - 4).
    assert (Hlb : 163 <= l_b /\ RstOk M (l_b - 1) t).
    { unfold RetKind, NormalRet, RstOk, GEven, GMod8, l_b in *.
      destruct (isRst t); [destruct Hrk | destruct Hrk as [->|[->| ->]]];
        repeat split; qlia. }
    destruct (HhdB aA go t _ ltac:(lia) (HretA go t _ ltac:(apply evstep_refl)))
      as [HGB HcallB].
    destruct (HcallB ltac:(cbn [hdOk itemOk]; lia)) as (LfB & HsB & HretB).
    assert (HE5 : iCall GB (B (aA-cfB) go) = Some (ILocal (GB+2*m+4) [J l_b]))
      by (unfold l_b, c_k, m; solve_icall).
    destruct (iCall_sound _ _ _ HE5) as (_ & _ & Hstep).
    destruct (Hnb (J l_b::t) _ (HretB _ _ _
      ltac:(etp HsB; apply progress_evstep; exact (Hstep t LfB)))) as [HGb Hn].
    destruct (Hn ltac:(cbn [hdOk itemOk]; lia)) as (Lf & HsN & _).
    eexists; split; [ | exact HsN ]; apply MCall.
    * apply g_okb_iff; assumption.
    * cbn [Tail]; beq_f (l_b =? 4); split; [exact (proj2 Hlb)|].
      eapply tail_of_prev_g_shrink; [ | exact Htl ]; unfold l_b; lia.
    * discriminate.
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

Lemma run_cert_sound_from initial start K waves fuel :
  (exists L, start -->* cfgC L (encF initial)) ->
  run_cert_gen_from initial K waves fuel = Some true -> ~ halts tm start.
Proof.
  unfold run_cert_gen_from; intros Hinit Hchk.
  inv_bind Hchk e1 Hf1.
  inv_bind Hchk entries Hbu; destruct entries as [us eK].
  assert (He1 : Head base_cutoff e1).
  { intros x h W c Hx Hc.
    exact (foldM_sound _ (feed_sound fuel [] (Forall_nil _)) _ _ _ Hf1 _ _ (seed x h W c Hx Hc)). }
  destruct (runWaves_sound K fuel start [] (Some _) e1 _ _ (Forall_nil _) He1 Hbu) as [Hus _].
  destruct us as [|uA [|uB us_rest]]; try discriminate.
  inversion Hus as [|? ? HuA Hus1]; subst.
  inversion Hus1 as [|? ? HuB _]; subst.
  inv_bind Hchk nb_ev HfeedNb.
  inv_bind Hchk ew Hfw.
  inv_bind Hchk wave Hch; destruct wave as [usW eW].
  destruct eW as [| | |[| | |] aW GW]; try discriminate.
  apply some_inj in Hchk; apply andb_prop in Hchk as [Hbar HclA].
  pose proof (feed_sound fuel _ Hus) as Hs.
  pose proof (foldM_sound _ Hs _ _ _ Hfw [] start) as Hew.
  rewrite app_nil_r in Hew.
  destruct (runWaves_sound waves fuel start _ None ew _ _ Hus (Hew Hinit) Hch) as [_ Hlast].
  destruct (pop_nil (Hlast eq_refl)) as [L0 Hr].
  set (M := u_M uA) in *.
  assert (HM : 500 <= M).
  { unfold barrierOK in Hbar; destruct (u_p uA), nb_ev; try discriminate.
    cbv zeta in Hbar; splb; assumption. }
  eapply multistep_nonhalt; [exact Hr|].
  eapply progress_nonhalt with (P := Mode M).
  - intros c [L W HA|L G W HG Ht Hcontinue].
    + exact (fresh_step uA uB nb_ev L W HuA HuB (Hs _ _ _ HfeedNb) Hbar HA).
    + exact (call_step M HM L G W HG Ht Hcontinue).
  - apply MFresh; unfold clauseAOK in HclA; splb; split; [assumption|].
    cbn [Tail]; beq_f (aW =? 3); unfold TailB, GMod8; cbn [isRst].
    pose proof (phi_le_16 aW (3*GW+4)).
    repeat split; try exact I; try qlia; assumption.
Qed.

(* Closed prefixes: the only two calls in which reading a blank is allowed. *)
Fixpoint tokens (w : list Item) :=
  match w with
  | [] => []
  | B z h :: t => startB z h ++ tokens t
  | J l :: t => [Z0;Z0;Ones (1+l)] ++ tokens t
  end.

Lemma dec_tokens w : dec (P0T ++ tokens w) = encF w.
Proof.
  unfold encF; rewrite dec_app; f_equal.
  induction w as [|[z h|l] w IH]; [reflexivity| |];
    cbn [tokens encI]; rewrite dec_app, IH; unfold startB; tok_norm.
Qed.

Lemma init_prefix c l n w :
  c -->+ cfgC (dec l) [] ->
  run true n l [] = Some (SC (leftover (run true n l [])) (P0T ++ tokens w)) ->
  exists L, c -->* cfgC L (encF w).
Proof.
  intros H Hn; pose proof (run_ok _ _ _ _ _ _ Hn [] [] (fun _ => conj eq_refl eq_refl)) as Hr.
  rewrite !app_nil_r, dec_tokens in Hr; eexists; etp H; apply progress_evstep; exact Hr.
Qed.

Lemma nonhalt_from start l n w waves :
  start -->+ cfgC (dec l) [] ->
  run true n l [] = Some (SC (leftover (run true n l [])) (P0T ++ tokens w)) ->
  run_cert_gen_from w 389%nat waves 200%nat = Some true ->
  ~halts tm start.
Proof. intros H Hn; exact (run_cert_sound_from _ _ _ _ _ (init_prefix _ _ _ _ H Hn)). Qed.

Theorem nonhalt: ~halts tm c0.
Proof.
  apply (nonhalt_from _ [Z0; Ones 1] 61086 [B 3407 10702] 396%nat);
    [exact c0_to_init | vm_check_eq | vm_check_eq].
Qed.
End TM22.

Module TM21.
Import TM22.
Definition tm := Eval compute in (TM_from_str "1RB0RA_1LC1RA_0LD1LD_0LE0LC_1LA0LF_---1LC").

(* Reflect the target and rename its states back to those in TM22.tm. *)
Definition unrename (q : Q) : Q :=
  match q with
  | A => E | BB62.B => A | C => BB62.B | D => C | E => D | F => F
  end.

Lemma reflected_table : Perm (flip tm) TM22.tm unrename.
Proof.
  split.
  - intros [] [] H; discriminate || reflexivity.
  - intros [] [] s d q H; inversion H; reflexivity.
Qed.

Theorem nonhalt: ~halts tm c0.
Proof.
  intro H.
  refine (nonhalt_from (E;; tape0) [Ones 2] 312144
    [TM22.B 4077 12696; TM22.B 14721 69982] 392%nat _ _ _
    (perm_halts (flip tm) TM22.tm unrename A tape0 reflected_table (flip_halts tm c0 H))).
  - cbn [dec word]; cstep.
  - vm_check_eq.
  - vm_check_eq.
Qed.
End TM21.
