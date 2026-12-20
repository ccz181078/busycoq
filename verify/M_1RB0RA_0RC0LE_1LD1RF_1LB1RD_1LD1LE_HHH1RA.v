(* Nonhalting for 1RB0RA_0RC0LE_1LD1RF_1LB1RD_1LD1LE_---1RA.
   The root invariant and excursion bounds are adapted from BusyCoq PR #53. *)

From Coq Require Import Lia ZifyNat ZifyBool PeanoNat Bool String Lists.Streams List.
From BusyCoq Require Import Individual62.
From BusyCoq Require ES_v3.
Import ListNotations.

Open Scope list_scope.
Open Scope sym_scope.
Open Scope bool_scope.
Open Scope nat_scope.

Set Default Goal Selector "!".

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).

Definition tm := Eval compute in (TM_from_str "1RB0RA_0RC0LE_1LD1RF_1LB1RD_1LD1LE_---1RA").

Definition headNat (ds : list nat) : nat :=
  match ds with
  | [] => 0
  | d :: _ => d
  end.

Definition isDrainRstDs (ds : list nat) : bool :=
  match ds with
  | [d] => 8 <=? d
  | [d; 0] => 8 <=? d
  | _ => false
  end.

(* At D>, k and c describe the two live runs. The left stack consists
   of segments (z,m): z empty blocks, an optional positive-length block,
   and a frame. The final z_l empty blocks face blank tape. The right
   stack holds the lengths of digit runs. See actual and legal below. *)
Record SegState := mkSeg {
  st_b : bool;
  st_segs : list (nat * nat);
  st_zl : nat;
  st_cp1 : nat;
  st_kb : nat;
  st_mrg : nat;
  st_ds : list nat
}.

Definition normSeg (z m : nat) : nat * nat :=
  if m =? 0 then (z + 1, 0) else (z, m).

Definition pushSeg (has_p5 : bool) (z_new m_rem : nat) (rest : list (nat * nat)) (zl : nat)
    : list (nat * nat) * nat :=
  if has_p5 then (normSeg z_new m_rem :: rest, zl) else ([], z_new).

(* Only a drain can fail. Its local precondition does not depend on the
   margin or on the validity of any deeper substack. *)
Definition canPop (ds : list nat) : bool :=
  if isDrainRstDs ds then true
  else match ds with
       | [] => true
       | [d] => d <=? 2
       | d :: x :: _ => (3 <=? d) && (1 <=? x)
       end.

Definition drainPopStep (has_p5 : bool) (phiWp1 m_rem : nat) (rest : list (nat * nat)) (zl : nat)
    (ds : list nat) : SegState :=
  if isDrainRstDs ds then
    let p := pushSeg has_p5 (phiWp1 + 2) m_rem rest zl in
    let m_rst := headNat ds - 7 in
    if m_rst =? 1 then
      mkSeg false (fst p) (snd p) 2 1 0 [3; 1]
    else
      mkSeg true (normSeg 0 (m_rst - 2) :: fst p) (snd p) 3 0 8 [1]
  else
    let p := pushSeg has_p5 (phiWp1 + 2) m_rem rest zl in
    match ds with
    | d :: d2 :: ds2 =>
        if (d2 =? 1) && (List.length ds2 =? 0) && (25 <=? d) then
          mkSeg true (normSeg 0 (d - 11) :: fst p) (snd p) 5 0 12 [2]
        else
          mkSeg true (normSeg 0 (d - 3) :: fst p) (snd p) (d2 - 1) 0 (2 * d2) ds2
    | [] =>
        let q := pushSeg has_p5 (phiWp1 + 1) m_rem rest zl in
        mkSeg false (fst q) (snd q) 1 1 0 []
    | [d] =>
        match d with
        | 0 => mkSeg true (fst p) (snd p) 2 2 6 []
        | 1 =>
            let q := pushSeg has_p5 (phiWp1 + 3) m_rem rest zl in
            mkSeg true (fst q) (snd q) 2 0 6 []
        | _ => mkSeg false (fst p) (snd p) 1 1 0 [0]
        end
    end.

Definition stepGuards (s : SegState) : bool :=
  match st_b s with
  | false => true
  | true =>
      match st_segs s with
      | [] => canPop (st_ds s)
      | (_, 0) :: _ => true
      | (z_0, S m') :: _ =>
          let m0 := S m' in
          if m0 mod 2 =? 1 then
            if st_kb s + m' <=? st_mrg s then true
            else canPop (st_ds s)
          else
            if st_kb s + m0 <=? st_mrg s then true
            else canPop (st_ds s)
      end
  end.

Definition stepSegs (s : SegState) : SegState :=
  match st_b s with
  | false =>
      let c := st_cp1 s in
      let k := st_kb s in
      match st_segs s with
      | [] =>
          let cz := c + st_zl s in
          let kz := k + 2 * st_zl s in
          mkSeg true [] 0 (kz + 2) 0 (2 * kz + 6) (cz :: st_ds s)
      | (z_0, 0) :: rest =>
          let cz := c + z_0 in
          let kz := k + 2 * z_0 in
          mkSeg true rest (st_zl s) (cz + 3) (kz + 3) (2 * cz + 8) (st_ds s)
      | (z_0, S m') :: rest =>
          let m0 := S m' in
          let cz := c + z_0 in
          let kz := k + 2 * z_0 in
          if m0 =? 1 then
            mkSeg false rest (st_zl s) (kz + 4) 1 0 ((cz + 1) :: st_ds s)
          else if (m0 mod 2 =? 0) && (m0 <=? 2 * kz + 10) then
            mkSeg false rest (st_zl s) (kz + 4) (m0 + 1) 0 (cz :: st_ds s)
          else if (m0 mod 2 =? 1) && (m0 <=? 2 * kz + 11) then
            mkSeg false rest (st_zl s) (m0 - 1) 1 0 ((kz + 2) :: cz :: st_ds s)
          else
            mkSeg true (normSeg 0 (m0 - 4) :: rest) (st_zl s) (kz + 2) 0 (2 * kz + 6) (cz :: st_ds s)
      end
  | true =>
      match st_segs s with
      | [] => drainPopStep false (st_cp1 s + st_zl s) 0 [] (st_zl s) (st_ds s)
      | (z_0, 0) :: rest =>
          mkSeg false rest (st_zl s) (st_cp1 s + z_0 + 1) (st_kb s + 2 * z_0 + 3) 0 (st_ds s)
      | (z_0, S m') :: rest =>
          let m0 := S m' in
          if m0 mod 2 =? 1 then
            if st_kb s + m' <=? st_mrg s then
              mkSeg false rest (st_zl s) (st_kb s + m' + 2 * z_0 + 4) 1 0 ((st_cp1 s + z_0) :: st_ds s)
            else
              drainPopStep true (st_cp1 s + z_0) (st_kb s + m0 - (st_mrg s + 2)) rest (st_zl s) (st_ds s)
          else
            if st_kb s + m0 <=? st_mrg s then
              mkSeg false rest (st_zl s) (st_cp1 s + z_0 + 2) (st_kb s + m0 + 2 * z_0 + 5) 0 (st_ds s)
            else
              drainPopStep true (st_cp1 s + z_0) (st_kb s + m0 - (st_mrg s + 2)) rest (st_zl s) (st_ds s)
      end
  end.

Fixpoint iterGuards (n : nat) (s : SegState) : bool :=
  match n with
  | 0 => true
  | S n' => stepGuards s && iterGuards n' (stepSegs s)
  end.

Fixpoint iterStep (n : nat) (s : SegState) : SegState :=
  match n with
  | 0 => s
  | S n' => iterStep n' (stepSegs s)
  end.

Lemma if_pos_b {A : Type} {c : bool} {t e : A} :
  c = true -> (if c then t else e) = t.
Proof. intro Hc; rewrite Hc; reflexivity. Qed.

Lemma if_neg_b {A : Type} {c : bool} {t e : A} :
  c = false -> (if c then t else e) = e.
Proof. intro Hc; rewrite Hc; reflexivity. Qed.

Ltac find_top_if term :=
  lazymatch term with
  | if ?c then _ else _ => c
  | ?f ?a =>
      lazymatch f with
      | context [if _ then _ else _] => find_top_if f
      | _ => find_top_if a
      end
  end.
Ltac rw_if_pos tac :=
  let g := match goal with |- ?G => G end in
  let c := find_top_if g in
  rewrite (@if_pos_b _ c _ _ ltac:(tac)).

Ltac rw_if_neg tac :=
  let g := match goal with |- ?G => G end in
  let c := find_top_if g in
  rewrite (@if_neg_b _ c _ _ ltac:(tac)).

(* The initial prefix ends at the first root used below. *)
Example hg28_check : iterGuards 28 (mkSeg true [] 0 3 0 8 [1]) = true :=
  ltac:(vm_compute; reflexivity).

Example hs28_check : iterStep 28 (mkSeg true [] 0 3 0 8 [1]) = mkSeg false [(56, 223)] 489 10 21 0 [] :=
  ltac:(vm_compute; reflexivity).

(* A finite budget avoids having to prove termination of each excursion. *)

Lemma nat_strong_ind (P : nat -> Prop) (IH : forall n, (forall m, m < n -> P m) -> P n) :
  forall n, P n.
Proof. exact (well_founded_induction Nat.lt_wf_0 P IH). Qed.

(* Reach P, or run without a failed guard for the whole budget. *)
Fixpoint ChainLeadsUpTo (n : nat) (s : SegState) (P : SegState -> Prop) : Prop :=
  match n with
  | 0 => True
  | S m => P s \/ (stepGuards s = true /\ ChainLeadsUpTo m (stepSegs s) P)
  end.

Definition ChainLeads s P := forall n, ChainLeadsUpTo n s P.
Definition ChainAdvances s P := stepGuards s = true /\ ChainLeads (stepSegs s) P.

Lemma chainLeadsUpTo_here {N s} {P : SegState -> Prop} (Hp : P s) : ChainLeadsUpTo N s P.
Proof. destruct N; [exact I | now left]. Qed.

Lemma chainLeadsUpTo_mono {M N} (Hle : M <= N) {s P} (H : ChainLeadsUpTo N s P) :
  ChainLeadsUpTo M s P.
Proof.
  revert N s Hle H. induction M; intros [|n] s Hle H; try exact I; [lia|].
  destruct H as [H|[G H]]; [now left|right; split; [exact G|]].
  eapply IHM; [|exact H]. lia.
Qed.

Lemma chainLeadsUpTo_trans {N s P Q} (H1 : ChainLeadsUpTo N s P)
    (H2 : forall m s', m <= N -> P s' -> ChainLeadsUpTo m s' Q) :
  ChainLeadsUpTo N s Q.
Proof.
  revert s H1 H2. induction N; intros s H H2; [exact I|].
  destruct H as [H|[G H]]; [now apply H2|right; split; [exact G|]].
  apply (IHN _ H). intros m s' Le. apply H2; lia.
Qed.

Lemma chainLeadsUpTo_imp {N s P} {Q : SegState -> Prop}
    (H : ChainLeadsUpTo N s P) (Himp : forall s', P s' -> Q s') : ChainLeadsUpTo N s Q.
Proof. eapply chainLeadsUpTo_trans; [exact H|]. intros; apply chainLeadsUpTo_here; auto. Qed.

Lemma chainLeadsUpTo_step {N s P}
    (Hg : stepGuards s = true)
    (Hnext : forall m, m < N -> ChainLeadsUpTo m (stepSegs s) P) :
  ChainLeadsUpTo N s P.
Proof. destruct N; [exact I|]. right; split; [exact Hg|apply Hnext; lia]. Qed.

Lemma chainLeadsUpTo_step1 {N s P}
    (Hg : stepGuards s = true) (Hnext : ChainLeadsUpTo N (stepSegs s) P) :
  ChainLeadsUpTo N s P.
Proof. apply (chainLeadsUpTo_step Hg). intros. eapply chainLeadsUpTo_mono; [|exact Hnext]. lia. Qed.

Lemma iterGuards_of_advances {P : SegState -> Prop}
    (Hadv : forall s, P s -> ChainAdvances s P) :
    forall fuel s, P s -> iterGuards fuel s = true.
Proof.
  assert (run : forall n s, ChainLeadsUpTo n s P -> iterGuards n s = true).
  { induction n; intros s H; [reflexivity|].
    assert (step : stepGuards s = true /\ ChainLeadsUpTo n (stepSegs s) P).
    { destruct H as [H|H]; [destruct (Hadv s H); auto|exact H]. }
    destruct step as [G E]. cbn [iterGuards]. now rewrite G, (IHn _ E). }
  intros; apply run; now apply chainLeadsUpTo_here.
Qed.

Lemma leads_advances {s} {P: SegState -> Prop} (not_here : ~ P s) (L : ChainLeads s P) : ChainAdvances s P.
Proof.
  assert (H : forall n, stepGuards s = true /\ ChainLeadsUpTo n (stepSegs s) P).
  { intro n. destruct (L (S n)); [contradiction|assumption]. }
  exact (conj (proj1 (H 0)) (fun n => proj2 (H n))).
Qed.

#[local] Opaque ChainLeadsUpTo.

(* Segment Validity and Standalone Arithmetic Lemmas *)

Definition ValidSegs40 (segs : list (nat * nat)) (zl : nat) : Prop :=
  (forall p, In p segs -> 40 <= fst p) /\ 230 <= zl.

Definition ValidTail40 (segs : list (nat * nat)) (zl : nat) : Prop :=
  match segs with
  | [] => 230 <= zl
  | _ :: rest => ValidSegs40 rest zl
  end.

Definition fzOf (segs : list (nat * nat)) (zl : nat) : nat :=
  match segs with
  | [] => zl
  | (z, _) :: _ => z
  end.

Lemma fzOf_ge_40 {segs : list (nat * nat)} {zl : nat} (Hv : ValidSegs40 segs zl) :
  40 <= fzOf segs zl.
Proof.
  destruct Hv as [Hall Hzl].
  destruct segs as [|[z m] rest]; [cbn [fzOf]; lia |].
  exact (Hall (z, m) (or_introl eq_refl)).
Qed.

Lemma validTail40_of_validSegs40 {segs : list (nat * nat)} {zl : nat}
    (Hv : ValidSegs40 segs zl) : ValidTail40 segs zl.
Proof.
  destruct Hv as [Hall Hzl].
  destruct segs as [|p rest]; [exact Hzl |].
  split; [intros q Hq; exact (Hall q (or_intror Hq)) | exact Hzl].
Qed.

Lemma validSegs40_tail {p : nat * nat} {rest : list (nat * nat)} {zl : nat}
    (Hv : ValidSegs40 (p :: rest) zl) : ValidSegs40 rest zl.
Proof. exact (validTail40_of_validSegs40 Hv). Qed.

Lemma normSeg_fst_ge (z m : nat) : z <= fst (normSeg z m).
Proof. unfold normSeg; destruct (m =? 0); cbn [fst]; lia. Qed.

Lemma validSegs40_pushSeg (hp : bool) {z m : nat} {rest : list (nat * nat)} {zl : nat}
    (Hz : 40 <= z) (Hv : hp = true -> ValidSegs40 rest zl) (Hzl : hp = false -> 230 <= z) :
  ValidSegs40 (fst (pushSeg hp z m rest zl)) (snd (pushSeg hp z m rest zl)).
Proof.
  destruct hp; cbn [pushSeg fst snd].
  - destruct (Hv eq_refl) as [Hall Hzl'].
    split; [| exact Hzl'].
    intros q [<- | Hq].
    + pose proof (normSeg_fst_ge z m); lia.
    + exact (Hall q Hq).
  - split; [intros _ [] | exact (Hzl eq_refl)].
Qed.

Lemma validTail40_pushSeg (hp : bool) {z m : nat} {rest : list (nat * nat)} {zl : nat}
    (Hv : hp = true -> ValidSegs40 rest zl) (Hzl : hp = false -> 230 <= z) :
  ValidTail40 (fst (pushSeg hp z m rest zl)) (snd (pushSeg hp z m rest zl)).
Proof. destruct hp; [exact (Hv eq_refl) | exact (Hzl eq_refl)]. Qed.

Lemma fzOf_pushSeg_ge (hp : bool) (z m : nat) (rest : list (nat * nat)) (zl : nat) :
  z <= fzOf (fst (pushSeg hp z m rest zl)) (snd (pushSeg hp z m rest zl)).
Proof.
  destruct hp; cbn [pushSeg fst snd fzOf].
  - unfold normSeg; destruct (m =? 0); lia.
  - lia.
Qed.

(* Write kz = k+2z, cz = c+z, where z is the first empty run.
   On return without a new digit, phi >= odw. With a new digit y,
   we have y >= ox and y+phi >= oxw. The joint bound is used when
   the pop leaves the next digit decremented (R11). *)
Definition ox (kz cz : nat) : nat := Nat.min (cz-3) ((27*cz+kz+31)/30).

Definition odw (kz cz : nat) : nat := ox kz cz - 1.
Definition oxw (kz cz : nat) : nat := Nat.max 107 (cz + kz / 20 + 36).

Lemma ox_bounds_relaxed {c k fz : nat}
    (Hc : 1 <= c) (Hk1 : 1 <= k) (Hkc : k <= 2 * c + 3)
    (Hfz : 35 <= fz) (Hcz : 42 <= c + fz) (Hkz : 73 <= k + 2 * fz) :
  39 <= ox (k + 2 * fz) (c + fz) /\ ox (k + 2 * fz) (c + fz) + 3 <= c + fz.
Proof. unfold ox; lia. Qed.

(* R10 has at least phi+2 empty blocks. With phi >= 38 the joint
   return bound pays both target inequalities, regardless of y alone. *)
Lemma restart {C x y phi z tx txw : nat}
    (H : tx <= x) (A : 30*tx <= C+27*x+900)
    (B : 20*txw <= Nat.max 2140 (C+20*x+800))
    (P : 38 <= phi) (Y : C+36 <= y+phi) (Z : phi+2 <= z) :
  tx <= ox (y+2+2*z) (x+1+z) /\ txw <= oxw (y+2+2*z) (x+1+z).
Proof. unfold ox, oxw; lia. Qed.

(* If the pop can reduce x instead of taking R9, there is at least
   one unit of slack. All other costs are covered by C growing by 38. *)
Lemma pop_slack {K C x tx y : nat}
    (D : 81 <= K) (T : 21 <= tx) (B : tx <= x)
    (A : 120*tx+10 <= 4*C+111*x) (L : ox K C <= y) (U : y <= 2*x+4) :
  tx <= x-1.
Proof. unfold ox in L; lia. Qed.

(* Pre-Pop Bounce Predicate & R9/R10/R11 Pop Dispatcher *)

Inductive IsBounce : nat -> list nat -> SegState -> Prop :=
| IsBounce_nil (zl cp1 kb mrg : nat) (ds : list nat) :
    230 <= cp1 + zl ->
    IsBounce (cp1 + zl) ds (mkSeg true [] zl cp1 kb mrg ds)
| IsBounce_cons (z_0 m zl cp1 kb mrg : nat) (rest : list (nat * nat)) (ds : list nat) :
    ValidSegs40 rest zl ->
    16 <= cp1 + z_0 ->
    (if S m mod 2 =? 1 then mrg < kb + m else mrg < kb + S m) ->
    IsBounce (cp1 + z_0) ds (mkSeg true ((z_0, S m) :: rest) zl cp1 kb mrg ds).

Lemma isBounce_step {phi : nat} {ds : list nat} {s : SegState}
    (Hb : IsBounce phi ds s) (Hg_pop : canPop ds = true) :
  stepGuards s = true /\ 16 <= phi /\
    exists hp m_rem rest zl,
      (hp = true -> ValidSegs40 rest zl) /\
      (hp = false -> 230 <= phi) /\
      stepSegs s = drainPopStep hp phi m_rem rest zl ds.
Proof.
  destruct Hb as [zl cp1 kb mrg ds Hphi | z_0 m zl cp1 kb mrg rest ds Hv Hphi Hnm].
  - split; [exact Hg_pop | split; [lia |]].
    exists false, 0, (@nil (nat * nat)), zl.
    split; [discriminate | split; [intros _; exact Hphi | reflexivity]].
  - split; [| split; [exact Hphi |]].
    + cbn [stepGuards st_b st_segs st_cp1 st_kb st_mrg st_ds].
      destruct (S m mod 2 =? 1); rw_if_neg ltac:(lia); exact Hg_pop.
    + exists true, (kb + S m - (mrg + 2)), rest, zl.
      split; [intros _; exact Hv | split; [discriminate |]].
      cbn [stepSegs st_b st_segs st_zl st_cp1 st_kb st_mrg st_ds].
      destruct (S m mod 2 =? 1); rw_if_neg ltac:(lia); reflexivity.
Qed.

Lemma drain_heads_step hp phi m p zl x y ds :
  2 <= x -> 4 <= y ->
  drainPopStep hp phi m p zl (y :: x :: ds) =
    let q := pushSeg hp (phi+2) m p zl in
    mkSeg true ((0,y-3) :: fst q) (snd q) (x-1) 0 (2*x) ds.
Proof.
  intros Hx Hy.
  assert (R : isDrainRstDs (y :: x :: ds) = false)
    by (destruct x; [lia|reflexivity]).
  unfold drainPopStep. rewrite R.
  rw_if_neg ltac:(lia).
  unfold normSeg. rw_if_neg ltac:(lia). reflexivity.
Qed.

Lemma drain_heads_guard_large x y ds :
  1 <= x -> 3 <= y ->
  canPop (y :: x :: ds) = true.
Proof.
  intros Hx Hy.
  assert (R : isDrainRstDs (y :: x :: ds) = false)
    by (destruct x; [lia|reflexivity]).
  unfold canPop. rewrite R; lia.
Qed.

Lemma bounce_pair {N phi x y ds s} {P : SegState -> Prop}
    (Hb : IsBounce phi (y :: x :: ds) s)
    (Hphi : 38 <= phi) (Hx : 2 <= x) (Hy : 4 <= y)
    (Hnext : forall m, m < N -> forall p zl, ValidSegs40 p zl ->
      phi+2 <= fzOf p zl ->
      ChainLeadsUpTo m (mkSeg true ((0,y-3) :: p) zl (x-1) 0 (2*x) ds) P) :
  ChainLeadsUpTo N s P.
Proof.
  destruct (isBounce_step Hb (drain_heads_guard_large x y ds ltac:(lia) ltac:(lia)))
    as (Hs & _ & hp & r & p & zl & Hv & Hb0 & E).
  apply (chainLeadsUpTo_step Hs). intros m Hm.
  rewrite E, drain_heads_step by assumption.
  apply Hnext; [exact Hm| |apply fzOf_pushSeg_ge].
  apply (validSegs40_pushSeg hp (z := phi+2) (m := r)); [lia|exact Hv|].
  intros H; specialize (Hb0 H); lia.
Qed.

Lemma drain_checked_leads {N s t P}
    (E : (stepGuards s, stepSegs s) = (true,t)) (H : ChainLeadsUpTo N t P) :
  ChainLeadsUpTo N s P.
Proof.
  injection E as G T; apply (chainLeadsUpTo_step1 G); now rewrite T.
Qed.

Ltac eval_empty_drain :=
  cbn [stepGuards stepSegs st_b st_segs st_zl st_cp1 st_kb st_mrg st_ds].

Lemma amega_pop_step {N x y phi : nat} {S_ds : list nat} {sb : SegState} {P : SegState -> Prop}
    (Hb : IsBounce phi (y :: x :: S_ds) sb)
    (Hphi38 : 38 <= phi) (Hy : 19 <= y) (Hx : 2 <= x)
    (Hr9 : 2 * x + 5 <= y -> forall m, m < N -> forall p1 p2, ValidSegs40 p1 p2 -> phi + 2 <= fzOf p1 p2 ->
      ChainLeadsUpTo m (mkSeg true ((0, y - 3) :: p1) p2 (x - 1) 0 (2 * x) S_ds) P)
    (Hr10 : y <= 2 * x + 3 -> y mod 2 = 1 -> forall m, m < N -> forall p1 p2, ValidSegs40 p1 p2 -> phi + 2 <= fzOf p1 p2 ->
      ChainLeadsUpTo m (mkSeg false p1 p2 (x + 1) (y + 2) 0 S_ds) P)
    (Hr11 : y <= 2 * x + 4 -> y mod 2 = 0 -> forall m, m < N -> forall p1 p2, ValidSegs40 p1 p2 -> phi + 2 <= fzOf p1 p2 ->
      ChainLeadsUpTo m (mkSeg false p1 p2 y 1 0 ((x - 1) :: S_ds)) P) :
  ChainLeadsUpTo N sb P.
Proof.
  apply (bounce_pair Hb Hphi38 Hx ltac:(lia)).
  intros m Hm p zl V F.
  destruct (Nat.leb_spec0 (2*x+5) y) as [L|L].
  - exact (Hr9 L m Hm p zl V F).
  - replace (y-3) with (S (y-4)) by lia.
    destruct (y mod 2 =? 1) eqn:E.
    + eapply drain_checked_leads; [|exact (Hr10 ltac:(lia) ltac:(lia) m Hm p zl V F)].
      eval_empty_drain. do 2 (rw_if_neg ltac:(lia); rw_if_pos ltac:(lia)). f_equal; f_equal; lia.
    + eapply drain_checked_leads; [|exact (Hr11 ltac:(lia) ltac:(lia) m Hm p zl V F)].
      eval_empty_drain. repeat rw_if_pos ltac:(lia). f_equal; f_equal; [lia|f_equal; lia].
Qed.

Lemma isBounce_r9 {x y : nat} {p1 : list (nat * nat)} {p2 : nat} {S_ds : list nat}
    (Hx : 19 <= x) (Hbig : 2 * x + 5 <= y) (Hvp : ValidSegs40 p1 p2) :
  IsBounce (x - 1) S_ds (mkSeg true ((0, y - 3) :: p1) p2 (x - 1) 0 (2 * x) S_ds).
Proof.
  replace (y - 3) with (S (y - 4)) by lia.
  replace (x - 1) with ((x - 1) + 0) at 1 by lia.
  apply (IsBounce_cons 0 (y - 4) p2 (x - 1) 0 (2 * x) p1 S_ds Hvp ltac:(lia)).
  destruct (S (y - 4) mod 2 =? 1); lia.
Qed.

(* A high excursion also needs a larger return when the new digit is small.
   The three uses of lo are 38 (internal), 65 (ordinary), and 90 (high). *)
Definition height lo y phi :=
  if 65 <? lo then (53 <= y /\ lo <= phi) \/ 100 <= phi else lo <= phi.

Lemma height_mono lo1 lo2 y phi (H : height lo2 y phi) (L : lo1 <= lo2) :
  height lo1 y phi.
Proof. unfold height in *; destruct (65 <? lo1) eqn:?, (65 <? lo2) eqn:?; lia. Qed.

Definition ExitAt (lo tx tdw txw : nat) (S_ds : list nat) (s : SegState) : Prop :=
  (exists phi, tdw <= phi /\ IsBounce phi S_ds s) \/
  (exists y phi, tx <= y /\ height lo y phi /\ txw <= y + phi /\ IsBounce phi (y :: S_ds) s).

Definition ExitBounds := ExitAt 38.

Lemma exitBounds_mono {lo1 lo2 tx1 tdw1 txw1 tx2 tdw2 txw2 : nat} {S_ds : list nat} {s : SegState}
    (He : ExitAt lo2 tx2 tdw2 txw2 S_ds s)
    (H1 : tx1 <= tx2) (H2 : tdw1 <= tdw2) (H3 : txw1 <= txw2) (Hl : lo1 <= lo2) :
  ExitAt lo1 tx1 tdw1 txw1 S_ds s.
Proof.
  destruct He as [[phi [Hp Hb]] | [y [phi [Hy [Hp38 [Hyw Hb]]]]]].
  - left; exists phi; split; [lia | exact Hb].
  - right; exists y, phi; split; [lia | split; [exact (height_mono _ _ _ _ Hp38 Hl) | split; [lia | exact Hb]]].
Qed.

(* The excursion and the loop underneath a pending digit use the same
   return conditions. The internal loop may request only height 38. *)

Definition FBound (N lo : nat) : Prop :=
  forall S_ds segs zl c k,
    ValidTail40 segs zl ->
    1 <= c -> 1 <= k -> k <= 2 * c + 3 ->
    35 <= fzOf segs zl ->
    42 <= c + fzOf segs zl ->
    73 <= k + 2 * fzOf segs zl ->
    (lo <= 65 \/ (53 <= c + fzOf segs zl /\ 95 <= k + 2 * fzOf segs zl)) ->
    ChainLeadsUpTo N (mkSeg false segs zl c k 0 S_ds)
      (ExitAt lo (ox (k + 2 * fzOf segs zl) (c + fzOf segs zl))
        (odw (k + 2 * fzOf segs zl) (c + fzOf segs zl))
        (oxw (k + 2 * fzOf segs zl) (c + fzOf segs zl)) S_ds).

Definition LoopBound (N lo : nat) : Prop :=
  forall S_ds segs zl c k x tx txw,
    ValidSegs40 segs zl ->
    2 <= c -> 1 <= k -> k <= 2 * c + 3 ->
    21 <= tx -> tx <= x ->
    30 * tx <= (c + fzOf segs zl) + 27 * x + 900 ->
    120 * tx + 10 <= 4 * (c + fzOf segs zl) + 111 * x ->
    10 * txw + 40 <= 9 * (c + fzOf segs zl) + 10 * x ->
    20 * txw <= Nat.max 2140 ((c + fzOf segs zl) + 20 * x + 800) ->
    (lo <= 38 \/ 109 <= c + fzOf segs zl) ->
    ChainLeadsUpTo N (mkSeg false segs zl c k 0 (x :: S_ds))
      (ExitAt lo tx (tx - 1) txw S_ds).

Definition Bundled N := (forall lo, lo <= 90 -> FBound N lo) /\ (forall lo, lo <= 90 -> LoopBound N lo).

(* After two ordinary steps the two aggregate counters have only grown.
   On a pop the same fact follows from the joint bound on y+phi. *)
Lemma next_full {N lo} (F : FBound N lo) {ds p z c k K C}
    (V : ValidSegs40 p z) (Hc : 1 <= c) (Hk : 1 <= k) (B : k <= 2*c+3)
    (HK : K <= k+2*fzOf p z) (HC : C <= c+fzOf p z)
    (A : 53 <= c+fzOf p z) (D : 95 <= k+2*fzOf p z) :
  ChainLeadsUpTo N (mkSeg false p z c k 0 ds)
    (ExitAt lo (ox K C) (odw K C) (oxw K C) ds).
Proof.
  pose proof (fzOf_ge_40 V) as Z.
  eapply chainLeadsUpTo_imp.
  - apply F; [now apply validTail40_of_validSegs40|..]; lia.
  - intros s H. eapply exitBounds_mono; [exact H|..]; unfold odw, ox, oxw; lia.
Qed.

(* The worst entrance to the inner loop is R11: it spends one digit
   but brings y+phi+2 >= K+37 into the new first segment. *)
Lemma next_loop {N lo} (L : LoopBound N lo) {ds p z c k x K C}
    (V : ValidSegs40 p z) (Hc : 2 <= c) (Hk : 1 <= k) (B : k <= 2*c+3)
    (A : 42 <= C) (D : 73 <= K) (X : C-1 <= x) (G : K+37 <= c+fzOf p z) :
  ChainLeadsUpTo N (mkSeg false p z c k 0 (x::ds))
    (ExitAt lo (ox K C) (odw K C) (oxw K C) ds).
Proof. apply L; [exact V|..]; unfold ox, oxw; lia. Qed.

(* A first segment either returns to the same stack, pushes one
   sufficiently large digit, bounces or enters the short odd loop.
   Only the last case needs the actual length of the segment. *)
Definition continues n P ds c0 k0 :=
  forall c k p z, ValidSegs40 p z -> c0 <= c -> k0 <= k -> k <= 2*c+3 ->
  ChainLeadsUpTo n (mkSeg false p z c k 0 ds) P.

Lemma head_cases {segs zl c k ds N P} (V : ValidTail40 segs zl) (hk : k <= 2*c+3) :
  let C := c + fzOf segs zl in let K := k + 2*fzOf segs zl in
  14 <= K ->
  continues N P ds (C+40) (K+41) ->
  (forall phi s, C+40 <= phi -> IsBounce phi ds s -> ChainLeadsUpTo N s P) ->
  (forall d, C <= d -> continues N P (d::ds) (K+4) 1) ->
  (forall s, (forall a p, segs <> (a,0)::p) -> IsBounce (K+2) (C::ds) s -> ChainLeadsUpTo N s P) ->
  (forall z m rest, segs = (z,S m)::rest -> ValidSegs40 rest zl ->
     2 <= m -> S m mod 2 = 1 -> S m <= 2*K+11 ->
     ChainLeadsUpTo N (mkSeg false rest zl m 1 0 ((K+2)::C::ds)) P) ->
  ChainLeadsUpTo N (stepSegs (mkSeg false segs zl c k 0 ds)) P.
Proof.
  intros C K hK keep back push top loop.
  cbn [stepSegs st_b st_segs st_zl st_cp1 st_kb st_mrg st_ds].
  destruct segs as [|[z [|m]] rest]; unfold K,C in *; cbn [ValidTail40 fzOf] in *.
  - apply top; [discriminate|]. rewrite <- Nat.add_0_r at 1. apply IsBounce_nil; lia.
  - pose proof (fzOf_ge_40 V) as G.
    destruct rest as [|[a [|b]] p]; cbn [fzOf] in G.
    + pose proof (proj2 V). eapply back; [|apply IsBounce_nil]; lia.
    + apply chainLeadsUpTo_step1; [reflexivity|]. eval_empty_drain.
      apply keep; [exact (validSegs40_tail V)|lia|lia|lia].
    + pose proof (validSegs40_tail V) as T.
      destruct (S b mod 2 =? 1) eqn:E;
        [destruct (k+2*z+3+b <=? 2*(c+z)+8) eqn:M
        |destruct (k+2*z+3+S b <=? 2*(c+z)+8) eqn:M].
      all: try (eapply back; [|apply IsBounce_cons; [exact T|lia|rewrite E;lia]]; lia).
      all: apply chainLeadsUpTo_step1; eval_empty_drain; rewrite E,M; try reflexivity.
      * apply push; [lia|exact T|lia|lia|lia].
      * apply keep; [exact T|lia|lia|lia].
  - destruct (S m =? 1) eqn:E.
    + apply push; [lia|exact V|lia|lia|lia].
    + destruct ((S m mod 2 =? 0) && (S m <=? 2*(k+2*z)+10)) eqn:A.
      * apply push; [lia|exact V|lia|lia|lia].
      * destruct ((S m mod 2 =? 1) && (S m <=? 2*(k+2*z)+11)) eqn:B.
        -- replace (S m-1) with m by lia. apply (loop z m rest eq_refl V); lia.
        -- assert (L : 2*(k+2*z)+12 <= S m)
             by (destruct (S m mod 2 =? 0) eqn:?; destruct (S m mod 2 =? 1) eqn:?; cbn [andb] in *; lia).
           replace (normSeg 0 (S m-4)) with (0,S (m-4))
             by (unfold normSeg; rw_if_neg ltac:(lia); f_equal; lia).
           apply top; [discriminate|]. rewrite <- Nat.add_0_r at 1.
           apply IsBounce_cons; [exact V|lia|]. destruct (S (m-4) mod 2 =? 1); lia.
Qed.

Lemma excursion_full (N : nat) : Bundled N.
Proof.
  revert N; apply (nat_strong_ind Bundled); intros N IH.
  cbv delta [Bundled FBound LoopBound] in IH.
  assert (HFB : forall lo, lo <= 90 -> FBound N lo).
  { intros lo Hlo S_ds segs zl c k Hvt Hc Hk1 Hkc Hfz35 Hcz42 Hkz73 Hhigh.
    destruct (ox_bounds_relaxed Hc Hk1 Hkc Hfz35 Hcz42 Hkz73) as [Hox39 Hox_cz3].
    apply chainLeadsUpTo_step; [reflexivity | intros m1 Hm1].
    apply (head_cases Hvt Hkc); [lia| | | | |].
    - intros a b p z V A B U. pose proof (fzOf_ge_40 V).
      apply (next_full (proj1 (IH m1 Hm1) lo Hlo)); [exact V|..]; lia.
    - intros phi s H B. apply chainLeadsUpTo_here; left.
      exists phi. split; [unfold odw; lia|exact B].
    - intros d D a b p z V A B U. pose proof (fzOf_ge_40 V).
      apply (next_loop (proj2 (IH m1 Hm1) lo Hlo)); [exact V|..]; lia.
    - intros s _ B. apply chainLeadsUpTo_here; right.
      exists (c + fzOf segs zl), (k + 2 * fzOf segs zl + 2).
      repeat split; [lia|unfold height; destruct (65 <? lo) eqn:?; lia|unfold oxw; lia|exact B].
    - intros z_0 m' rest -> Hv_rest Hm Ho L. cbn [fzOf] in *.
      pose proof (fzOf_ge_40 Hv_rest).
      refine (chainLeadsUpTo_trans (proj2 (IH m1 Hm1) 38 ltac:(lia)
        ((c + z_0) :: S_ds) rest zl m' 1 (k + 2 * z_0 + 2)
        (Nat.max (lo+1) (Nat.max 66 ((k+2*z_0)/20 + 37)))
        (k + 2 * z_0 + 35) Hv_rest _ _ _ _ _ _ _ _ _ _) _); try lia.
      intros m2 s_mid Hm2 [[phi1 [Hphi1 Hb1]] | [y1 [phi1 [Hy1_tx1 [Hphi1_38 [Hyw1 Hb1]]]]]].
      + apply chainLeadsUpTo_here; right.
        exists (c + z_0), phi1.
        split; [lia | split; [unfold height; destruct (65 <? lo) eqn:?; lia | split; [unfold oxw; lia | exact Hb1]]].
      + change (38 <= phi1) in Hphi1_38.
        apply (amega_pop_step Hb1 Hphi1_38 ltac:(lia) ltac:(lia)).
        * intros Hbig m3 _ p1 p2 Hvp _.
          apply chainLeadsUpTo_here; left.
          exists (c + z_0 - 1); split; [unfold odw; lia | exact (isBounce_r9 (x := c + z_0) ltac:(lia) Hbig Hvp)].
        * intros Hy1_le _ m3 Hm3 p1 p2 Hvp Hfzp.
          apply (next_full (proj1 (IH m3 ltac:(lia)) lo Hlo)); [assumption|..]; lia.
        * intros Hy1_le _ m3 Hm3 p1 p2 Hvp Hfzp.
          apply (next_loop (proj2 (IH m3 ltac:(lia)) lo Hlo)); [assumption|..]; lia. }
  split; [exact HFB |].
  intros lo Hlo S_ds segs zl c k x tx txw Hv Hc Hk1 Hkc Htx21 Htx_x Hi1 Hi2 Hi3 Hi4 Hcz.
  pose proof (fzOf_ge_40 Hv) as Hfz40.
  pose proof (proj1 (ox_bounds_relaxed (c := c) (fz := fzOf segs zl) ltac:(lia) Hk1 Hkc ltac:(lia) ltac:(lia) ltac:(lia))) as Hox39.
  apply (chainLeadsUpTo_trans (HFB 65 ltac:(lia) (x :: S_ds) segs zl c k
    (validTail40_of_validSegs40 Hv) ltac:(lia) Hk1 Hkc ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))).
  intros m1 s_mid Hm1 [[phi [Hphi_odw Hb]] | [y [phi [Hy_ox [Hphi38 [Hyw Hb]]]]]].
  - apply chainLeadsUpTo_here; right.
    exists x, phi.
    unfold odw, ox in Hphi_odw.
    split; [exact Htx_x | split; [unfold height; destruct (65 <? lo) eqn:?; lia | split; [lia | exact Hb]]].
  - change (65 <= phi) in Hphi38. apply (amega_pop_step Hb ltac:(lia) ltac:(lia) ltac:(lia)).
    + intros Hbig m3 _ p1 p2 Hvp _.
      apply chainLeadsUpTo_here; left.
      exists (x - 1); split; [lia | exact (isBounce_r9 (x := x) ltac:(lia) Hbig Hvp)].
    + intros Hy_le _ m2 Hm2 p1 p2 Hvp Hfzp.
      unfold oxw in Hyw.
      destruct (restart (y:=y) (phi:=phi) Htx_x Hi1 Hi4 ltac:(lia) ltac:(lia) Hfzp) as [T W].
      eapply chainLeadsUpTo_imp.
      * apply (proj1 (IH m2 ltac:(lia)) lo Hlo); [now apply validTail40_of_validSegs40|..]; lia.
      * intros s E. eapply exitBounds_mono; [exact E|exact T|unfold odw; lia|exact W|lia].
    + intros Hy_le _ m2 Hm2 p1 p2 Hvp Hfzp.
      pose proof (pop_slack (K:=k+2*fzOf segs zl) ltac:(lia) Htx21 Htx_x Hi2 Hy_ox Hy_le) as T.
      unfold oxw in Hyw.
      apply (proj2 (IH m2 ltac:(lia)) lo Hlo); [exact Hvp|..]; lia.
Qed.

Definition excursion N ds segs zl c k Hv Hc Hk Hkc Hz Hcz Hkz :=
  proj1 (excursion_full N) 38 ltac:(lia) ds segs zl c k Hv Hc Hk Hkc Hz Hcz Hkz ltac:(lia).

Definition loop_bound N := proj2 (excursion_full N) 38 ltac:(lia).

Lemma chainLeads_trans {s : SegState} {P Q : SegState -> Prop}
    (H1 : ChainLeads s P) (H2 : forall s', P s' -> ChainLeads s' Q) :
  ChainLeads s Q.
Proof.
  intro N; exact (chainLeadsUpTo_trans (H1 N) (fun m s' _ Hp => H2 s' Hp m)).
Qed.

Lemma fbound_force_r9 {N x d3 : nat} {ds3 : list nat} {segs : list (nat * nat)} {zl c k : nat}
    {P : SegState -> Prop}
    (Hx19 : 19 <= x)
    (Hv : ValidSegs40 segs zl)
    (Hc : 1 <= c) (Hk1 : 1 <= k) (Hkc : k <= 2 * c + 3)
    (Hcz42 : 42 <= c + fzOf segs zl)
    (Hox : 2 * x + 5 <= ox (k + 2 * fzOf segs zl) (c + fzOf segs zl))
    (Hcont1 : forall m phi, m <= N -> 2 * x + 4 <= phi -> forall s',
      IsBounce phi (x :: d3 :: ds3) s' -> ChainLeadsUpTo m s' P)
    (Hcont2 : forall m, m < N -> forall s',
      IsBounce (x - 1) (d3 :: ds3) s' -> ChainLeadsUpTo m s' P) :
  ChainLeadsUpTo N (mkSeg false segs zl c k 0 (x :: d3 :: ds3)) P.
Proof.
  pose proof (fzOf_ge_40 Hv) as Hfz40.
  pose proof (excursion N (x :: d3 :: ds3) segs zl c k
    (validTail40_of_validSegs40 Hv) Hc Hk1 Hkc
    ltac:(lia) Hcz42 ltac:(lia)) as Hfb.
  apply (chainLeadsUpTo_trans Hfb).
  intros m1 s_mid Hm1 [[phi [Hphi_odw Hb]] | [y [phi [Hy_ox [Hphi38 [_ Hb]]]]]].
  - assert (Hphi_ge : 2 * x + 4 <= phi) by (unfold odw in Hphi_odw; lia).
    exact (Hcont1 m1 phi Hm1 Hphi_ge s_mid Hb).
  - apply (amega_pop_step Hb Hphi38 ltac:(lia) ltac:(lia)).
    + intros Hbig m2 Hm2 p1 p2 Hvp ?.
      exact (Hcont2 m2 ltac:(lia) _ (isBounce_r9 (x := x) (y := y) Hx19 Hbig Hvp)).
    + intros Hle; exfalso; lia.
    + intros Hle; exfalso; lia.
Qed.

Lemma arith_boost_cz {c fz : nat} (Hfz : 40 <= fz) (Hcz : 109 <= c + fz) :
  99 <= ox (1 + 2 * fz) (c + fz).
Proof. unfold ox; lia. Qed.

Lemma fbound_k1_boost {N d2 : nat} {ds2 : list nat} {segs : list (nat * nat)} {zl c1 : nat}
    (Hv : ValidSegs40 segs zl) (Hc1 : 2 <= c1) :
  ChainLeadsUpTo N (mkSeg false segs zl c1 1 0 (d2 :: ds2)) (ExitBounds 39 38 107 (d2 :: ds2)).
Proof.
  pose proof (fzOf_ge_40 Hv) as Hfz.
  pose proof (proj1 (ox_bounds_relaxed (c:=c1) (k:=1) (fz:=fzOf segs zl)
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))) as Hox.
  eapply chainLeadsUpTo_imp.
  - exact (excursion N (d2::ds2) segs zl c1 1
      (validTail40_of_validSegs40 Hv) ltac:(lia) ltac:(lia) ltac:(lia)
      ltac:(lia) ltac:(lia) ltac:(lia)).
  - intros ? E. eapply exitBounds_mono; [exact E|exact Hox|unfold odw; lia| |lia].

    apply Nat.le_max_l.
Qed.

Lemma short_loop {N x1 d3 : nat} {ds3 : list nat} {segs : list (nat * nat)} {zl c1 : nat}
    {P : SegState -> Prop}
    (Hx21 : 21 <= x1)
    (Hx_hi : x1 <= 48)
    (Hv : ValidSegs40 segs zl) (Hc1 : 2 <= c1)
    (H_top : forall m z phi, m <= N -> (z = x1 \/ z = x1 - 1) -> 38 <= phi -> forall s',
      IsBounce phi (z :: d3 :: ds3) s' -> ChainLeadsUpTo m s' P)
    (Hbounce : forall m phi s, x1-2 <= phi ->
      IsBounce phi (d3::ds3) s -> ChainLeadsUpTo m s P)
    (H_r10 : forall m c' k' p1 p2, m < N -> c' = x1 + 1 -> 41 <= k' -> k' <= 2 * c' + 3 ->
      ValidSegs40 p1 p2 -> ChainLeadsUpTo m (mkSeg false p1 p2 c' k' 0 (d3 :: ds3)) P) :
  ChainLeadsUpTo N (mkSeg false segs zl c1 1 0 (x1 :: d3 :: ds3)) P.
Proof.
  pose proof (fbound_k1_boost (N := N) (d2:=x1) (ds2:=d3::ds3) Hv Hc1) as Hb.
  apply (chainLeadsUpTo_trans Hb).
  intros m1 s_mid Hm1 [[phi [Hphi38 Hsb]] | [y1 [phi1 [Hy1_39 [Hphi1_38 [Hyw1 Hsb]]]]]].
  - exact (H_top m1 x1 phi Hm1 (or_introl eq_refl) Hphi38 s_mid Hsb).
  - apply (amega_pop_step Hsb Hphi1_38 ltac:(lia) ltac:(lia)).
    + intros Hbig m2 Hm2 p1 p2 Hvp ?.
      exact (Hbounce m2 (x1-1) _ ltac:(lia) (isBounce_r9 (x := x1) (y := y1) ltac:(lia) Hbig Hvp)).
    + intros ? ? m2 Hm2 p1 p2 Hvp ?.
      exact (H_r10 m2 (x1 + 1) (y1 + 2) p1 p2 ltac:(lia) eq_refl ltac:(lia) ltac:(lia) Hvp).
    + intros Hy1_le ? m2 Hm2 p1 p2 Hvp Hfzp.
      pose proof (fzOf_ge_40 Hvp) as Hfp.
      pose proof (arith_boost_cz (c := y1) Hfp ltac:(lia)) as Hox99.
      apply (fbound_force_r9 (x := x1 - 1) (d3 := d3) (ds3 := ds3) (c := y1) (k := 1) ltac:(lia)
        Hvp ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
      * intros m3 phi2 Hm3 Hphi2 s' Hb2.
        exact (H_top m3 (x1 - 1) phi2 ltac:(lia) (or_intror eq_refl) ltac:(lia) s' Hb2).
      * intros m3 Hm3 s' Hb2.
        replace (x1 - 1 - 1) with (x1 - 2) in Hb2 by lia.
        exact (Hbounce m3 (x1-2) s' ltac:(lia) Hb2).
Qed.

Definition Root0A (s : SegState) : Prop :=
  st_ds s = [] /\ st_cp1 s = 1 /\ st_kb s = 1 /\
  exists z1 m0 m1 rest,
    st_segs s = (8, m0) :: (z1, m1) :: rest /\
    (m0 = 1 \/ m0 = 2) /\ 36 <= z1 /\ ValidSegs40 rest (st_zl s).

Definition Root0B (s : SegState) : Prop :=
  (st_ds s = [] \/ st_ds s = [0]) /\
  ValidTail40 (st_segs s) (st_zl s) /\
  1 <= st_cp1 s /\ 1 <= st_kb s /\ st_kb s <= 2 * st_cp1 s + 3 /\
  7 <= fzOf (st_segs s) (st_zl s) /\ 8 <= st_cp1 s + fzOf (st_segs s) (st_zl s) /\
  (st_cp1 s + fzOf (st_segs s) (st_zl s) = 8 -> exists m0 rest,
    st_segs s = (7, m0) :: rest /\ st_cp1 s = 1 /\ st_kb s = 1 /\ st_ds s = [0] /\ 44 <= fzOf rest (st_zl s)) /\
  (fzOf (st_segs s) (st_zl s) < 39 ->
    (st_cp1 s = 1 /\ st_kb s = 1) \/ (st_cp1 s = 2 /\ st_kb s = 5 /\ 20 <= fzOf (st_segs s) (st_zl s))) /\
  (forall z_0 m0 rest, st_segs s = (z_0, m0) :: rest -> st_cp1 s + fzOf (st_segs s) (st_zl s) = 9 ->
    3 <= m0 -> m0 mod 2 = 1 ->
      53 <= (m0 - 1) + fzOf rest (st_zl s) /\ 95 <= 1 + 2 * fzOf rest (st_zl s)).

Definition Root0 (s : SegState) : Prop := Root0A s \/ Root0B s.

Definition Root1 (s : SegState) : Prop :=
  st_ds s = [1] /\
  ValidTail40 (st_segs s) (st_zl s) /\
  5 <= st_cp1 s /\ 1 <= st_kb s /\ st_kb s <= 2 * st_cp1 s + 3 /\
  20 <= fzOf (st_segs s) (st_zl s) /\ 45 <= st_kb s + 2 * fzOf (st_segs s) (st_zl s) /\
  (st_cp1 s + fzOf (st_segs s) (st_zl s) = 25 -> exists m0 rest,
    st_segs s = (20, m0) :: rest /\ st_cp1 s = 5 /\ st_kb s = 5 /\ 6 <= m0 /\
    (m0 mod 2 = 1 -> 102 <= (m0 - 1) + fzOf rest (st_zl s) /\ 185 <= 1 + 2 * fzOf rest (st_zl s))).

Definition Root31A (s : SegState) : Prop :=
  st_ds s = [3; 1] /\ ValidTail40 (st_segs s) (st_zl s) /\
  st_cp1 s = 2 /\ st_kb s = 1 /\
  (fzOf (st_segs s) (st_zl s) = 18 \/ fzOf (st_segs s) (st_zl s) = 19 \/ exists rest, st_segs s = (20, 0) :: rest).

Definition Root31B (s : SegState) : Prop :=
  st_ds s = [3; 1] /\
  ValidTail40 (st_segs s) (st_zl s) /\
  2 <= st_cp1 s /\ 1 <= st_kb s /\ st_kb s <= 2 * st_cp1 s + 3 /\
  21 <= fzOf (st_segs s) (st_zl s) /\ 25 <= st_cp1 s + fzOf (st_segs s) (st_zl s) /\ 43 <= st_kb s + 2 * fzOf (st_segs s) (st_zl s) /\
  (forall z_0 m0 rest, st_segs s = (z_0, m0) :: rest -> (st_cp1 s + z_0) mod 2 = 0 -> 3 <= m0 -> m0 mod 2 = 1 ->
    (st_cp1 s = 4 /\ st_kb s = 1 /\ z_0 = 22) \/ 47 <= st_kb s + 2 * z_0).

Definition Root31 (s : SegState) : Prop := Root31A s \/ Root31B s.

Definition RootD (s : SegState) : Prop :=
  (exists d, 8 <= d /\ (st_ds s = [d] \/ st_ds s = [d; 0])) /\
  ValidTail40 (st_segs s) (st_zl s) /\
  1 <= st_cp1 s /\ 1 <= st_kb s /\ st_kb s <= 2 * st_cp1 s + 3 /\
  35 <= fzOf (st_segs s) (st_zl s) /\ 42 <= st_cp1 s + fzOf (st_segs s) (st_zl s) /\ 73 <= st_kb s + 2 * fzOf (st_segs s) (st_zl s).

Definition RootD1 (s : SegState) : Prop :=
  (exists d, 25 <= d /\ st_ds s = [d; 1]) /\
  ValidTail40 (st_segs s) (st_zl s) /\
  2 <= st_cp1 s /\ 1 <= st_kb s /\ st_kb s <= 2 * st_cp1 s + 3 /\
  40 <= fzOf (st_segs s) (st_zl s) /\ 62 <= st_cp1 s + fzOf (st_segs s) (st_zl s) /\ 81 <= st_kb s + 2 * fzOf (st_segs s) (st_zl s).

Definition RootInv (s : SegState) : Prop :=
  st_b s = false /\ st_mrg s = 0 /\ (Root0 s \/ Root1 s \/ Root31 s \/ RootD s \/ RootD1 s).

Lemma rootInv_of_0A {z1 m0 m1 zl : nat} {rest : list (nat * nat)}
    (Hm0 : m0 = 1 \/ m0 = 2) (Hz1 : 36 <= z1) (Hv : ValidSegs40 rest zl) :
  RootInv (mkSeg false ((8, m0) :: (z1, m1) :: rest) zl 1 1 0 []).
Proof.
  refine (conj eq_refl (conj eq_refl (or_introl (or_introl _)))).
  refine (conj eq_refl (conj eq_refl (conj eq_refl _))).
  exists z1, m0, m1, rest; exact (conj eq_refl (conj Hm0 (conj Hz1 Hv))).
Qed.

Lemma rootInv_of_0B {segs : list (nat * nat)} {zl c k : nat} {ds : list nat}
    (Hds : ds = [] \/ ds = [0]) (Hvt : ValidTail40 segs zl)
    (Hc : 1 <= c) (Hk : 1 <= k) (Hkc : k <= 2 * c + 3)
    (Hfz : 7 <= fzOf segs zl) (Hcz : 8 <= c + fzOf segs zl)
    (H8 : c + fzOf segs zl = 8 -> exists m0 rest,
      segs = (7, m0) :: rest /\ c = 1 /\ k = 1 /\ ds = [0] /\ 44 <= fzOf rest zl)
    (H39 : fzOf segs zl < 39 -> (c = 1 /\ k = 1) \/ (c = 2 /\ k = 5 /\ 20 <= fzOf segs zl))
    (H9 : forall z_0 m0 rest, segs = (z_0, m0) :: rest -> c + fzOf segs zl = 9 ->
      3 <= m0 -> m0 mod 2 = 1 ->
        53 <= (m0 - 1) + fzOf rest zl /\ 95 <= 1 + 2 * fzOf rest zl) :
  RootInv (mkSeg false segs zl c k 0 ds).
Proof.
  exact (conj eq_refl (conj eq_refl (or_introl (or_intror
    (conj Hds (conj Hvt (conj Hc (conj Hk (conj Hkc (conj Hfz (conj Hcz (conj H8 (conj H39 H9))))))))))))).
Qed.

Lemma rootInv_of_1 {segs : list (nat * nat)} {zl c k : nat}
    (Hvt : ValidTail40 segs zl)
    (Hc : 5 <= c) (Hk : 1 <= k) (Hkc : k <= 2 * c + 3)
    (Hfz : 20 <= fzOf segs zl) (Hkz : 45 <= k + 2 * fzOf segs zl)
    (H25 : c + fzOf segs zl = 25 -> exists m0 rest,
      segs = (20, m0) :: rest /\ c = 5 /\ k = 5 /\ 6 <= m0 /\
      (m0 mod 2 = 1 -> 102 <= (m0 - 1) + fzOf rest zl /\ 185 <= 1 + 2 * fzOf rest zl)) :
  RootInv (mkSeg false segs zl c k 0 [1]).
Proof.
  exact (conj eq_refl (conj eq_refl (or_intror (or_introl
    (conj eq_refl (conj Hvt (conj Hc (conj Hk (conj Hkc (conj Hfz (conj Hkz H25))))))))))).
Qed.

Lemma rootInv_of_31A {segs : list (nat * nat)} {zl : nat}
    (Hvt : ValidTail40 segs zl)
    (Hfz : fzOf segs zl = 18 \/ fzOf segs zl = 19 \/ exists rest, segs = (20, 0) :: rest) :
  RootInv (mkSeg false segs zl 2 1 0 [3; 1]).
Proof.
  exact (conj eq_refl (conj eq_refl (or_intror (or_intror (or_introl (or_introl
    (conj eq_refl (conj Hvt (conj eq_refl (conj eq_refl Hfz)))))))))).
Qed.

Lemma rootInv_of_31B {segs : list (nat * nat)} {zl c k : nat} {ds : list nat}
    (Hds : ds = [3; 1]) (Hvt : ValidTail40 segs zl)
    (Hc : 2 <= c) (Hk : 1 <= k) (Hkc : k <= 2 * c + 3)
    (Hfz : 21 <= fzOf segs zl) (Hcz : 25 <= c + fzOf segs zl) (Hkz : 43 <= k + 2 * fzOf segs zl)
    (Hod : forall z_0 m0 rest, segs = (z_0, m0) :: rest -> (c + z_0) mod 2 = 0 -> 3 <= m0 -> m0 mod 2 = 1 ->
      (c = 4 /\ k = 1 /\ z_0 = 22) \/ 47 <= k + 2 * z_0) :
  RootInv (mkSeg false segs zl c k 0 ds).
Proof.
  exact (conj eq_refl (conj eq_refl (or_intror (or_intror (or_introl (or_intror
    (conj Hds (conj Hvt (conj Hc (conj Hk (conj Hkc (conj Hfz (conj Hcz (conj Hkz Hod)))))))))))))).
Qed.

Lemma rootInv_of_D {segs : list (nat * nat)} {zl c k d : nat} {ds : list nat}
    (Hd : 8 <= d) (Hds : ds = [d] \/ ds = [d; 0]) (Hvt : ValidTail40 segs zl)
    (Hc : 1 <= c) (Hk : 1 <= k) (Hkc : k <= 2 * c + 3)
    (Hfz : 35 <= fzOf segs zl) (Hcz : 42 <= c + fzOf segs zl) (Hkz : 73 <= k + 2 * fzOf segs zl) :
  RootInv (mkSeg false segs zl c k 0 ds).
Proof.
  refine (conj eq_refl (conj eq_refl (or_intror (or_intror (or_intror (or_introl _)))))).
  refine (conj _ (conj Hvt (conj Hc (conj Hk (conj Hkc (conj Hfz (conj Hcz Hkz))))))).
  exists d; exact (conj Hd Hds).
Qed.

Lemma rootInv_of_D1 {segs : list (nat * nat)} {zl c k d : nat}
    (Hd : 25 <= d) (Hvt : ValidTail40 segs zl)
    (Hc : 2 <= c) (Hk : 1 <= k) (Hkc : k <= 2 * c + 3)
    (Hfz : 40 <= fzOf segs zl) (Hcz : 62 <= c + fzOf segs zl) (Hkz : 81 <= k + 2 * fzOf segs zl) :
  RootInv (mkSeg false segs zl c k 0 [d; 1]).
Proof.
  refine (conj eq_refl (conj eq_refl (or_intror (or_intror (or_intror (or_intror _)))))).
  refine (conj _ (conj Hvt (conj Hc (conj Hk (conj Hkc (conj Hfz (conj Hcz Hkz))))))).
  exists d; exact (conj Hd eq_refl).
Qed.

Arguments chainLeadsUpTo_here {N s P} & _.
Arguments rootInv_of_0B {segs zl c k ds} & _ _ _ _ _ _ _ _ _ _.
Arguments rootInv_of_1 {segs zl c k} & _ _ _ _ _ _ _.
Arguments rootInv_of_31A {segs zl} & _ _.
Arguments rootInv_of_31B {segs zl c k ds} & _ _ _ _ _ _ _ _ _.
Arguments rootInv_of_D {segs zl c k d ds} & _ _ _ _ _ _ _ _ _.
Arguments rootInv_of_D1 {segs zl c k d} & _ _ _ _ _ _ _ _.

#[local] Arguments or_introl {A B} & _.
#[local] Arguments or_intror {A B} & _.
#[local] Arguments conj {A B} & _ _.
(* Drain-Pop Closure Lemmas (`IsBounce phi ds s -> ChainLeadsUpTo N s RootInv`) *)

(* The empty drain stack has a single return rule. Only the budget test
   and first-segment parity choose the route to it or to a root. *)
Lemma empty_pop_root {hp phi m rest zl}
    (Hphi : 8 <= phi)
    (Hv : hp = true -> ValidSegs40 rest zl)
    (Hz : hp = false -> 230 <= phi) :
  RootInv (drainPopStep hp phi m rest zl []).
Proof.
  set (p := pushSeg hp (phi + 1) m rest zl).
  change (RootInv (mkSeg false (fst p) (snd p) 1 1 0 [])).
  pose proof (fzOf_pushSeg_ge hp (phi + 1) m rest zl) as Hfz.
  apply (rootInv_of_0B (or_introl eq_refl)
    (validTail40_pushSeg hp (z := phi+1) (m := m) Hv ltac:(intros E; specialize (Hz E); lia)));
    try lia; left; auto.
Qed.

Lemma drain_root0_large {segs zl c k ds}
    (Hds : ds = [] \/ ds = [0]) (Hv : ValidSegs40 segs zl) (Hc : 1 <= c)
    (Hk : 1 <= k) (Hrel : k <= 2*c+3) :
  RootInv (mkSeg false segs zl c k 0 ds).
Proof.
  pose proof (fzOf_ge_40 Hv).
  apply (rootInv_of_0B Hds (validTail40_of_validSegs40 Hv) Hc Hk Hrel);
    lia.
Qed.

Lemma short_drain_cases {N segs zl c k margin ds}
    (Hds : ds = [] \/ ds = [0])
    (Hv : ValidTail40 segs zl) (Hphi : 8 <= c + fzOf segs zl)
    (Hbudget : k <= margin <= 2*c+2)
    (Hpop : forall hp x m rest zl',
      8 <= x -> (hp = true -> ValidSegs40 rest zl') -> (hp = false -> 230 <= x) ->
      ChainLeadsUpTo N (drainPopStep hp x m rest zl' ds) RootInv) :
  ChainLeadsUpTo N (mkSeg true segs zl c k margin ds) RootInv.
Proof.
  assert (pop_ok : canPop ds = true) by (destruct Hds as [-> | ->]; reflexivity).
  destruct segs as [|[z [|m]] rest]; cbn [ValidTail40 fzOf] in Hv, Hphi.
  - eapply drain_checked_leads; [eval_empty_drain; rewrite pop_ok; reflexivity|].
    apply Hpop; [exact Hphi|discriminate|lia].
  - eapply drain_checked_leads.
    { eval_empty_drain; reflexivity. }
    apply chainLeadsUpTo_here, (drain_root0_large Hds Hv); lia.
  - pose proof (fzOf_ge_40 Hv) as Hrest.
    destruct (S m mod 2 =? 1) eqn:parity.
    + destruct (k + m <=? margin) eqn:E.
      * eapply drain_checked_leads.
        { eval_empty_drain; rewrite parity, E; reflexivity. }
        apply chainLeadsUpTo_here.
        assert (Hd : (c+z)::ds = [c+z] \/ (c+z)::ds = [c+z;0])
          by (destruct Hds as [-> | ->]; auto).
        apply (rootInv_of_D Hphi Hd (validTail40_of_validSegs40 Hv)); lia.
      * eapply drain_checked_leads.
        { eval_empty_drain; rewrite parity, E, pop_ok; reflexivity. }
        apply Hpop; [exact Hphi|now intros _|discriminate].
    + destruct (k + S m <=? margin) eqn:E.
      * eapply drain_checked_leads; [eval_empty_drain; rewrite parity, E; reflexivity|].
        apply chainLeadsUpTo_here, (drain_root0_large Hds Hv); lia.
      * eapply drain_checked_leads.
        { eval_empty_drain; rewrite parity, E, pop_ok; reflexivity. }
        apply Hpop; [exact Hphi|now intros _|discriminate].
Qed.

Lemma empty_drain_to_root {N segs zl c k margin}
    (Hv : ValidTail40 segs zl) (Hphi : 8 <= c + fzOf segs zl)
    (Hbudget : k <= margin <= 2*c+2) :
  ChainLeadsUpTo N (mkSeg true segs zl c k margin []) RootInv.
Proof.
  apply (short_drain_cases (or_introl eq_refl) Hv Hphi Hbudget).
  intros. apply chainLeadsUpTo_here, empty_pop_root; assumption.
Qed.

Lemma short_drain_to_root {N segs zl c k margin ds}
    (Hds : ds = [] \/ ds = [0])
    (Hv : ValidTail40 segs zl) (Hphi : 8 <= c + fzOf segs zl)
    (Hbudget : k <= margin <= 2*c+2) :
  ChainLeadsUpTo N (mkSeg true segs zl c k margin ds) RootInv.
Proof.
  apply (short_drain_cases Hds Hv Hphi Hbudget).
  intros hp phi m rest zl' Hp Hvalid Hz.
  destruct Hds as [-> | ->].
  - apply chainLeadsUpTo_here, empty_pop_root; assumption.
  - set (p := pushSeg hp (phi+2) m rest zl').
    change (ChainLeadsUpTo N (mkSeg true (fst p) (snd p) 2 2 6 []) RootInv).
    pose proof (fzOf_pushSeg_ge hp (phi+2) m rest zl') as Hfz; fold p in Hfz.
    apply empty_drain_to_root; [|lia|lia].
    apply (validTail40_pushSeg hp Hvalid); intros E; specialize (Hz E); lia.
Qed.

Lemma bounce_nil_leads {N phi : nat} {s : SegState}
    (Hb : IsBounce phi [] s) (Hphi : 9 <= phi) :
  ChainLeadsUpTo N s RootInv.
Proof.
  assert (Hg : canPop [] = true) by reflexivity.
  destruct (isBounce_step Hb Hg) as (G & _ & hp & m & rest & zl & Hv & Hz & E).
  apply (chainLeadsUpTo_step1 G); rewrite E.
  apply chainLeadsUpTo_here, empty_pop_root; auto; lia.
Qed.

Lemma bounce_bit_leads {N phi : nat} {s : SegState} (b : bool)
    (Hb : IsBounce phi [if b then 1 else 0] s)
    (Hphi : 24 <= phi) :
  ChainLeadsUpTo N s RootInv.
Proof.
  assert (Hg : canPop [if b then 1 else 0] = true)
    by (destruct b; reflexivity).
  destruct (isBounce_step Hb Hg) as (G & _ & hp & m & rest & zl & Hv & Hz & E).
  apply (chainLeadsUpTo_step1 G); rewrite E.
  set (a := if b then 3 else 2).
  set (k := if b then 0 else 2).
  set (p := pushSeg hp (phi+a) m rest zl).
  replace (drainPopStep hp phi m rest zl [if b then 1 else 0]) with
    (mkSeg true (fst p) (snd p) 2 k 6 []) by (destruct b; reflexivity).
  pose proof (fzOf_pushSeg_ge hp (phi+a) m rest zl) as Hfz; fold p in Hfz.
  apply empty_drain_to_root;
    [apply (validTail40_pushSeg hp Hv); intros Eh; specialize (Hz Eh); destruct b; cbv [a]; lia
    |destruct b; cbv [a] in *; lia|destruct b; cbv [k]; lia].
Qed.

Lemma bounce_zero_leads {N phi : nat} {s : SegState}
    (Hb : IsBounce phi [0] s) (Hphi : 38 <= phi) :
  ChainLeadsUpTo N s RootInv.
Proof. exact (bounce_bit_leads false Hb ltac:(lia)). Qed.

Lemma bounce_one_leads {N phi : nat} {s : SegState}
    (Hb : IsBounce phi [1] s) (Hphi : 24 <= phi) :
  ChainLeadsUpTo N s RootInv.
Proof. exact (bounce_bit_leads true Hb Hphi). Qed.

(* A pair of leading digits is decoded by the same rule regardless of
   why the guard permits the pop. *)
Lemma pop_past_margin z m zl c k margin p ds (H : margin < k+m) :
  let s := mkSeg true ((z,S m) :: p) zl c k margin ds in
  (stepGuards s, stepSegs s) =
    (canPop ds, drainPopStep true (c+z) (k+S m-(margin+2)) p zl ds).
Proof.
  cbn [stepGuards stepSegs st_b st_segs st_zl st_cp1 st_kb st_mrg st_ds].
  destruct (S m mod 2 =? 1); repeat rw_if_neg ltac:(lia); reflexivity.
Qed.

Lemma second_pop_large {x y p zl ds} (Hx : 2 <= x) (Hy : 2*x+5 <= y) :
  let s := mkSeg true ((0,y-3) :: p) zl (x-1) 0 (2*x) ds in
  (stepGuards s, stepSegs s) =
    (canPop ds, drainPopStep true (x-1) (y-2*x-5) p zl ds).
Proof.
  pose proof (pop_past_margin 0 (y-4) zl (x-1) 0 (2*x) p ds ltac:(lia)) as E.
  replace (S (y-4)) with (y-3) in E by lia.
  rewrite Nat.add_0_r in E.
  replace (0+(y-3)-(2*x+2)) with (y-2*x-5) in E by lia.
  exact E.
Qed.

Lemma bounce_31_leads {N phi : nat} {s : SegState}
    (Hb : IsBounce phi [3; 1] s) (Hphi : 18 <= phi) :
  ChainLeadsUpTo N s RootInv.
Proof.
  assert (Hg_pop : canPop [3; 1] = true)
    by reflexivity.
  destruct (isBounce_step Hb Hg_pop) as [Hg_s [_ [hp [m_rem [rest [zl [Hv_rest [Hzl_false Hstep]]]]]]]].
  apply (chainLeadsUpTo_step Hg_s); intros m1 ?.
  rewrite Hstep.
  set (p := pushSeg hp (phi + 2) m_rem rest zl).
  change (drainPopStep hp phi m_rem rest zl [3; 1]) with (mkSeg true ((1, 0) :: fst p) (snd p) 0 0 2 []).
  assert (Hvt : ValidTail40 (fst p) (snd p))
    by (apply (validTail40_pushSeg hp (z := phi + 2) (m := m_rem) Hv_rest); intro Hf; pose proof (Hzl_false Hf); lia).
  pose proof (fzOf_pushSeg_ge hp (phi + 2) m_rem rest zl) as Hfzp; fold p in Hfzp.
  apply chainLeadsUpTo_step1; [reflexivity | cbn [stepSegs st_b st_segs st_zl st_cp1 st_kb st_ds]].
  apply chainLeadsUpTo_here.
  exact (rootInv_of_0B (or_introl eq_refl) Hvt ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
    (fun H => ltac:(lia)) (fun _ => or_intror (conj eq_refl (conj eq_refl ltac:(lia))))
    (fun _ _ _ _ Hcz9 => ltac:(lia))).
Qed.

Lemma return31 {N cz phi : nat} {s : SegState}
    (Hb : IsBounce phi [cz; 3; 1] s)
    (Hcz : 20 <= cz) (Hphi : 34 <= phi)
    (Hlarge : 22 <= cz -> 38 <= phi)
    (Heven : 22 <= cz -> cz mod 2 = 0 -> 45 <= phi /\ 71 <= cz + phi) :
  ChainLeadsUpTo N s RootInv.
Proof.
  destruct (isBounce_step Hb (drain_heads_guard_large 3 cz [1] ltac:(lia) ltac:(lia)))
    as (G & _ & hp & m & rest & zl & Hv & Hz & E).
  apply (chainLeadsUpTo_step1 G).
  rewrite E, drain_heads_step by lia.
  set (p := pushSeg hp (phi + 2) m rest zl).
  eapply drain_checked_leads.
  { exact (second_pop_large (x:=3) (y:=cz) (p:=fst p) (zl:=snd p) (ds:=[1])
      ltac:(lia) ltac:(lia)). }
  replace (cz-2*3-5) with (cz-11) by lia.
  change (ChainLeadsUpTo N (mkSeg true (normSeg 5 (cz-11) :: fst p) (snd p) 2 0 6 []) RootInv).
  replace (normSeg 5 (cz-11)) with (5,S (cz-12))
    by (unfold normSeg; rw_if_neg ltac:(lia); f_equal; lia).
  eapply drain_checked_leads.
  { exact (pop_past_margin 5 (cz-12) (snd p) 2 0 6 (fst p) [] ltac:(lia)). }
  change (ChainLeadsUpTo N (mkSeg false (normSeg 8 (0+S (cz-12)-(6+2)) :: fst p) (snd p) 1 1 0 []) RootInv).
  replace (normSeg 8 (0+S (cz-12)-(6+2))) with (8,cz-19)
    by (unfold normSeg; rw_if_neg ltac:(lia); f_equal; lia).
  apply chainLeadsUpTo_here.
  pose proof (fzOf_pushSeg_ge hp (phi+2) m rest zl) as Hfz. fold p in Hfz.
  destruct (Nat.lt_ge_cases phi 38) as [H|H].
  - assert (T : cz - 19 = 1 \/ cz - 19 = 2) by lia.
    destruct hp.
    + pose proof (normSeg_fst_ge (phi+2) m) as Hnf.
      unfold p; cbn [pushSeg fst snd].
      destruct (normSeg (phi+2) m) as [z1 m1]; cbn [fst] in Hnf.
      exact (rootInv_of_0A (z1:=z1) (m1:=m1) T ltac:(lia) (Hv eq_refl)).
    + specialize (Hz eq_refl); lia.
  - assert (V : ValidSegs40 (fst p) (snd p)).
    { unfold p. apply (validSegs40_pushSeg hp (z:=phi+2) (m:=m)); [lia|exact Hv|].
      intro Hp. specialize (Hz Hp); lia. }
    clearbody p.
    refine (rootInv_of_0B (or_introl eq_refl) V ltac:(lia) ltac:(lia) ltac:(lia)
      (ltac:(cbn [fzOf]; lia)) (ltac:(cbn [fzOf]; lia))
      (fun H => ltac:(cbn [fzOf] in H; lia)) (fun _ => or_introl (conj eq_refl eq_refl)) _).
    intros z n r Hr _ Hn Ho. inversion Hr; subst.
    specialize (Heven ltac:(lia) ltac:(lia)). lia.
Qed.

Lemma bounce_d1_leads {N d phi : nat} {s : SegState}
    (Hb : IsBounce phi [d; 1] s) (Hd25 : 25 <= d) (Hphi42 : 42 <= phi) :
  ChainLeadsUpTo N s RootInv.
Proof.
  destruct (isBounce_step Hb (drain_heads_guard_large 1 d [] ltac:(lia) ltac:(lia)))
    as (G & _ & hp & m & r & z & V & F & E).
  apply (chainLeadsUpTo_step1 G). rewrite E.
  set (p := pushSeg hp (phi+2) m r z).
  assert (W : ValidSegs40 (fst p) (snd p)).
  { apply (validSegs40_pushSeg hp (z:=phi+2) (m:=m) ltac:(lia) V).
    intro D. specialize (F D); lia. }
  pose proof (fzOf_pushSeg_ge hp (phi+2) m r z) as H. fold p in H.
  unfold drainPopStep. cbn [isDrainRstDs Nat.eqb List.length andb].
  rw_if_pos ltac:(lia).
  replace (normSeg 0 (d-11)) with (0,S (d-12))
    by (unfold normSeg; rw_if_neg ltac:(lia); f_equal; lia).
  eapply drain_checked_leads.
  { exact (pop_past_margin 0 (d-12) (snd p) 5 0 12 (fst p) [2] ltac:(lia)). }
  change (ChainLeadsUpTo N (mkSeg false (normSeg 7 (0+S (d-12)-(12+2))::fst p) (snd p) 1 1 0 [0]) RootInv).
  replace (0+S (d-12)-(12+2)) with (d-25) by lia.
  apply chainLeadsUpTo_here.
  unfold normSeg at 1. destruct (d-25 =? 0) eqn:B;
    refine (rootInv_of_0B (or_intror eq_refl) W _ _ _ _ _ _ _ _); cbn [fzOf]; try lia.
  - intros a b q D. inversion D; lia.
  - intro. exists (d-25), (fst p); repeat split; lia.
Qed.

Lemma bounce_d_leads {N d phi : nat} {ds : list nat} {s : SegState}
    (Hb : IsBounce phi ds s)
    (Hds : ds = [d] \/ ds = [d; 0])
    (Hcases : (d = 8 /\ (phi = 16 \/ phi = 17 \/ 38 <= phi)) \/
              (d = 9 /\ 19 <= phi) \/
              (10 <= d /\ d <= 18 /\ 19 <= phi /\ (12 <= d -> d mod 2 = 0 -> 23 <= phi)) \/
              (d = 19 /\ 37 <= phi) \/
              (20 <= d /\ 38 <= phi)) :
  ChainLeadsUpTo N s RootInv.
Proof.
  assert (R : isDrainRstDs ds = true) by (destruct Hds as [-> | ->]; unfold isDrainRstDs; lia).
  assert (D : headNat ds = d) by (destruct Hds as [-> | ->]; reflexivity).
  destruct (isBounce_step Hb ltac:(unfold canPop; now rewrite R))
    as (G & _ & hp & m & r & z & V & F & E).
  apply (chainLeadsUpTo_step1 G). rewrite E.
  unfold drainPopStep. rewrite R,D.
  set (p := pushSeg hp (phi+2) m r z).
  assert (T : ValidTail40 (fst p) (snd p)).
  { apply (validTail40_pushSeg hp (z:=phi+2) (m:=m) V). intro A; specialize (F A); lia. }
  pose proof (fzOf_pushSeg_ge hp (phi+2) m r z) as H. fold p in H.
  destruct Hcases as [[-> P]|[[-> P]|[(L & U & P & Q)|[[-> P]|[L P]]]]].
  - change (8-7 =? 1) with true; cbv iota. apply chainLeadsUpTo_here.
    destruct P as [->|[->|P]].
    + apply (rootInv_of_31A T). destruct hp; [|specialize (F eq_refl); lia].
      destruct m; [right; left|left]; reflexivity.
    + apply (rootInv_of_31A T). destruct hp; [|specialize (F eq_refl); lia].
      destruct m; [right; right; exists r|right; left]; reflexivity.
    + apply (rootInv_of_31B eq_refl T); try lia.
      intros a b q J. rewrite J in H. cbn [fzOf] in H. lia.
  - apply chainLeadsUpTo_step1; [reflexivity|].
    change (ChainLeadsUpTo N (mkSeg false (fst p) (snd p) 5 5 0 [1]) RootInv).
    apply chainLeadsUpTo_here, (rootInv_of_1 T); lia.
  - rw_if_neg ltac:(lia).
    replace (normSeg 0 (d-7-2)) with (0,S (d-10))
      by (unfold normSeg; rw_if_neg ltac:(lia); f_equal; lia).
    destruct (S (d-10) mod 2 =? 1) eqn:A;
      eapply drain_checked_leads; try (eval_empty_drain; rewrite A; repeat rw_if_pos ltac:(lia); reflexivity).
    + apply chainLeadsUpTo_here, (rootInv_of_31B eq_refl T); try lia.
      intros a b q J. rewrite J in H. cbn [fzOf] in H. lia.
    + apply chainLeadsUpTo_here, (rootInv_of_1 T); lia.
  - do 2 (apply chainLeadsUpTo_step1; [reflexivity|]).
    change (ChainLeadsUpTo N (mkSeg false (fst p) (snd p) 10 17 0 []) RootInv).
    apply chainLeadsUpTo_here, (rootInv_of_0B (or_introl eq_refl) T); intros; lia.
  - rw_if_neg ltac:(lia).
    replace (normSeg 0 (d-7-2)) with (0,S (d-10))
      by (unfold normSeg; rw_if_neg ltac:(lia); f_equal; lia).
    eapply drain_checked_leads.
    { exact (pop_past_margin 0 (d-10) (snd p) 3 0 8 (fst p) [1] ltac:(lia)). }
    change (ChainLeadsUpTo N (mkSeg true (normSeg 6 (0+S (d-10)-(8+2))::fst p) (snd p) 2 0 6 []) RootInv).
    replace (normSeg 6 (0+S (d-10)-(8+2))) with (6,d-19)
      by (unfold normSeg; rw_if_neg ltac:(lia); f_equal; lia).
    apply empty_drain_to_root; [|cbn [fzOf];lia|lia].
    apply (validSegs40_pushSeg hp (z:=phi+2) (m:=m) ltac:(lia) V).
    intro A; specialize (F A); lia.
Qed.

(* RootD, RootD1, and Root1 Advancement Closures *)

Arguments bounce_nil_leads {N phi s} & _ _.
Arguments bounce_zero_leads {N phi s} & _ _.
Arguments bounce_one_leads {N phi s} & _ _.
Arguments bounce_31_leads {N phi s} & _ _.
Arguments bounce_d1_leads {N d phi s} & _ _ _.
Arguments bounce_d_leads {N d phi ds s} & _ _ _.

Lemma chainAdvances_trans {s : SegState} {P Q : SegState -> Prop}
    (H1 : ChainAdvances s P) (H2 : forall s', P s' -> ChainLeads s' Q) :
  ChainAdvances s Q.
Proof.
  exact (conj (proj1 H1) (chainLeads_trans (proj2 H1) H2)).
Qed.
Arguments chainAdvances_trans {s P Q} & _ _.

Lemma fbound_advances {S_ds : list nat} {segs : list (nat * nat)} {zl c k : nat}
    (Hvt : ValidTail40 segs zl)
    (Hc : 1 <= c) (Hk1 : 1 <= k) (Hkc : k <= 2 * c + 3)
    (Hfz35 : 35 <= fzOf segs zl) (Hcz42 : 42 <= c + fzOf segs zl)
    (Hkz73 : 73 <= k + 2 * fzOf segs zl) :
  ChainAdvances (mkSeg false segs zl c k 0 S_ds)
    (ExitAt 65 (ox (k + 2 * fzOf segs zl) (c + fzOf segs zl))
      (odw (k + 2 * fzOf segs zl) (c + fzOf segs zl))
      (oxw (k + 2 * fzOf segs zl) (c + fzOf segs zl)) S_ds).
Proof.
  apply leads_advances.
  - intros [[phi [_ H]] | [y [phi [_ [_ [_ H]]]]]]; inversion H.
  - intro n. exact (proj1 (excursion_full n) 65 ltac:(lia) S_ds segs zl c k
      Hvt Hc Hk1 Hkc Hfz35 Hcz42 Hkz73 ltac:(lia)).
Qed.
Arguments fbound_advances {S_ds segs zl c k} & _ _ _ _ _ _ _.

Lemma ox_ge_of_c {c k fz : nat}
    (Hc : 2 <= c) (Hk1 : 1 <= k) (Hkc : k <= 2 * c + 3) (Hfz : 40 <= fz) :
  c + 38 - (c + 13) / 10 <= ox (k + 2 * fz) (c + fz) /\
  c + 37 - (c + 13) / 10 <= odw (k + 2 * fz) (c + fz).
Proof. unfold odw, ox; lia. Qed.

Lemma ox_ge57_of_cz62 {c k fz : nat}
    (Hc : 2 <= c) (Hk1 : 1 <= k) (Hkc : k <= 2 * c + 3) (Hfz : 40 <= fz)
    (Hcz : 62 <= c + fz) (Hkz : 81 <= k + 2 * fz) :
  57 <= ox (k + 2 * fz) (c + fz) /\ 56 <= odw (k + 2 * fz) (c + fz).
Proof. unfold odw, ox; lia. Qed.

Lemma r9_pop_step {N x y phi : nat} {S_ds : list nat} {sb : SegState} {P : SegState -> Prop}
    (Hb : IsBounce phi (y :: x :: S_ds) sb)
    (Hphi38 : 38 <= phi) (Hx19 : 19 <= x) (Hbig : 2 * x + 5 <= y)
    (Hcont : forall m, m < N -> forall p1 p2, ValidSegs40 p1 p2 -> phi + 2 <= fzOf p1 p2 ->
      ChainLeadsUpTo m (mkSeg true ((0, y - 3) :: p1) p2 (x - 1) 0 (2 * x) S_ds) P) :
  ChainLeadsUpTo N sb P.
Proof.
  exact (bounce_pair Hb Hphi38 ltac:(lia) ltac:(lia) Hcont).
Qed.

Lemma bounce_r9_zero_leads {N d y : nat} {p1 : list (nat * nat)} {p2 : nat}
    (Hd8 : 8 <= d) (Hbig : 2 * d + 5 <= y) (Hvp : ValidSegs40 p1 p2) :
  ChainLeadsUpTo N (mkSeg true ((0, y - 3) :: p1) p2 (d - 1) 0 (2 * d) [0]) RootInv.
Proof.
  pose proof (second_pop_large (x := d) (y := y) (p := p1) (zl := p2) (ds := [0]) ltac:(lia) Hbig) as Pair.
  injection Pair as G E.
  assert (Hp : canPop [0] = true)
    by reflexivity.
  apply (chainLeadsUpTo_step1 (eq_trans G Hp)). rewrite E.
  change (ChainLeadsUpTo N (mkSeg true (normSeg (d-1+2) (y-2*d-5) :: p1) p2 2 2 6 []) RootInv).
  apply empty_drain_to_root; [exact Hvp| |lia].
  pose proof (normSeg_fst_ge (d-1+2) (y-2*d-5)) as L.
  destruct (normSeg (d-1+2) (y-2*d-5)) as [z w].
  cbn [fzOf fst] in L |- *; lia.
Qed.
Arguments bounce_r9_zero_leads {N d y p1 p2} & _ _ _.

Lemma bounce_y_8_ge46_leads {N y phi : nat} {s : SegState}
    (Hb : IsBounce phi [y; 8] s) (Hy28 : 28 <= y) (Hphi46 : 46 <= phi) :
  ChainLeadsUpTo N s RootInv.
Proof.
  apply (bounce_pair Hb ltac:(lia) ltac:(lia) ltac:(lia)).
  - intros m _ p zl Hvp Hfzp.
    pose proof (second_pop_large (x := 8) (y := y) (p := p) (zl := zl) (ds := []) ltac:(lia) ltac:(lia)) as Pair.
    injection Pair as G E.
    apply (chainLeadsUpTo_step1 (eq_trans G eq_refl)).
    rewrite E. apply chainLeadsUpTo_here.
    replace (y-16-5) with (y-21) by lia.
    change (RootInv (mkSeg false (normSeg 8 (y-21) :: p) zl 1 1 0 [])).
    assert (En : normSeg 8 (y-21) = (8,y-21))
      by (unfold normSeg; rw_if_neg ltac:(lia); reflexivity).
    rewrite En.
  refine (rootInv_of_0B (or_introl eq_refl) Hvp ltac:(lia) ltac:(lia) ltac:(lia)
    (ltac:(cbn [fzOf]; lia)) (ltac:(cbn [fzOf]; lia))
    (fun H => ltac:(cbn [fzOf] in H; lia)) (fun _ => or_introl (conj eq_refl eq_refl)) _).
  intros z_0 m0 r Hseg ? ? ?; inversion Hseg; subst.
  lia.
Qed.

Arguments bounce_y_8_ge46_leads {N y phi s} & _ _ _.

Lemma rootD_advances {s : SegState} (Hb0 : st_b s = false) (Hm0_z : st_mrg s = 0) (Hr : RootD s) :
  ChainAdvances s RootInv.
Proof.
  destruct s as [b segs zl c k mrg ds]; cbn [st_b st_mrg] in Hb0, Hm0_z; subst b mrg.
  destruct Hr as [[d [Hd Hds]] [Hvt [Hc [Hk [Hkc [Hz [Hcz Hkz]]]]]]].
  cbn [st_segs st_zl st_cp1 st_kb st_ds] in *.
  destruct (ox_bounds_relaxed (c:=c) (k:=k) (fz:=fzOf segs zl) Hc Hk Hkc Hz Hcz Hkz) as [Hox _].
  apply (chainAdvances_trans (fbound_advances (S_ds:=ds)
    Hvt Hc Hk Hkc Hz Hcz Hkz)).
  intros s' [[phi [Hphi Hb]] | [y [phi [Hy [Hphi [_ Hb]]]]]] N.
  - apply (bounce_d_leads (d:=d) Hb Hds). unfold odw in Hphi. lia.
  - change (65 <= phi) in Hphi.
    assert (E : exists tl, ds = d :: tl /\ (tl = [] \/ tl = [0])).
    { destruct Hds as [-> | ->]; [exists ([] : list nat)|exists [0]]; auto. }
    destruct E as [tl [-> Htl]].
    destruct (list_eq_dec Nat.eq_dec (d::tl) [8]) as [E8|E8].
    { rewrite E8 in Hb.
      exact (bounce_y_8_ge46_leads Hb ltac:(lia) ltac:(lia)). }
    apply (amega_pop_step Hb ltac:(lia) ltac:(lia) ltac:(lia)).
    + intros Hbig ? ? p z Hv ?. destruct Htl as [-> | ->].
      * assert (9 <= d) by (destruct (Nat.eq_dec d 8) as [-> | ?]; [congruence | lia]).
        pose proof (second_pop_large (x:=d) (y:=y) (p:=p) (zl:=z) (ds:=[]) ltac:(lia) Hbig) as B.
        injection B as G R. apply (chainLeadsUpTo_step1 (eq_trans G eq_refl)).
        rewrite R. apply chainLeadsUpTo_here, empty_pop_root; [lia|now intros _|discriminate].
      * exact (bounce_r9_zero_leads (d:=d) (y:=y) Hd Hbig Hv).
    + intros ? ? ? ? p z Hv Hz'.
      exact (chainLeadsUpTo_here (rootInv_of_0B Htl (validTail40_of_validSegs40 Hv)
        ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
        (fun H => ltac:(lia)) (fun H => ltac:(lia)) (fun _ _ _ _ H => ltac:(lia)))).
    + intros ? ? ? ? p z Hv Hz'.
      apply chainLeadsUpTo_here.
      eapply (rootInv_of_D (d:=d-1)); [lia|destruct Htl as [-> | ->]; auto|
        exact (validTail40_of_validSegs40 Hv)|lia|lia|lia|lia|lia|lia].
Qed.

Lemma exitBounds_d1_leads {N d tx tdw txw : nat} {s : SegState}
    (Hex : ExitBounds tx tdw txw [d; 1] s)
    (Hd25 : 25 <= d) (Htx : 43 <= tx) (Htdw : 42 <= tdw)
    (H25_tx : d = 25 -> 57 <= tx) :
  ChainLeadsUpTo N s RootInv.
Proof.
  destruct Hex as [[phi [Hphi Hb]] | [y [phi [Hy [Hphi38 [_ Hb]]]]]].
  - exact (bounce_d1_leads (d := d) Hb Hd25 ltac:(lia)).
  - destruct (Nat.eq_dec d 25) as [-> | Hd26].
    + pose proof (H25_tx eq_refl) as H57.
      apply (r9_pop_step Hb Hphi38 ltac:(lia) ltac:(lia)).
      intros ? ? p1 p2 Hvp ?.
      exact (bounce_one_leads (isBounce_r9 (x := 25) (y := y) ltac:(lia) ltac:(lia) Hvp) ltac:(lia)).
    + apply (amega_pop_step Hb Hphi38 ltac:(lia) ltac:(lia)).
      * intros Hbig ? ? p1 p2 Hvp ?.
        exact (bounce_one_leads (isBounce_r9 (x := d) (y := y) ltac:(lia) Hbig Hvp) ltac:(lia)).
      * intros ? ? ? ? p1 p2 Hvp ?.
        pose proof (fzOf_ge_40 Hvp) as Hfp.
        exact (chainLeadsUpTo_here (rootInv_of_1 (validTail40_of_validSegs40 Hvp)
          ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
          (fun H => ltac:(lia)))).
      * intros ? ? ? ? p1 p2 Hvp ?.
        pose proof (fzOf_ge_40 Hvp) as Hfp.
        exact (chainLeadsUpTo_here (rootInv_of_D1 (d := d - 1) ltac:(lia) (validTail40_of_validSegs40 Hvp)
          ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))).
Qed.
Arguments exitBounds_d1_leads {N d tx tdw txw s} & _ _ _ _ _.

Lemma rootD1_advances {s : SegState} (Hb0 : st_b s = false) (Hm0_z : st_mrg s = 0) (Hr : RootD1 s) :
  ChainAdvances s RootInv.
Proof.
  destruct s as [b segs zl c k mrg ds]; cbn [st_b st_mrg] in Hb0, Hm0_z; subst b mrg.
  destruct Hr as [[d [Hd25 Hds]] [Hvt [Hc [Hk1 [Hkc [Hfz40 [Hcz62 Hkz81]]]]]]].
  cbn [st_segs st_zl st_cp1 st_kb st_ds] in *; subst ds.
  destruct (ox_ge57_of_cz62 (c := c) (k := k) (fz := fzOf segs zl)
    Hc Hk1 Hkc Hfz40 Hcz62 Hkz81) as [Hox Hodw].
  eapply chainAdvances_trans.
  - exact (fbound_advances (c := c) (k := k)
      Hvt ltac:(lia) Hk1 Hkc ltac:(lia) ltac:(lia) ltac:(lia)).
  - intros ? Hex ?. exact (exitBounds_d1_leads (exitBounds_mono (lo1:=38) Hex (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) ltac:(lia)) Hd25 ltac:(lia) ltac:(lia) (fun _ => Hox)).
Qed.

Lemma ox_ge_lin {c k fz : nat}
    (Hc : 2 <= c) (Hk1 : 1 <= k) (Hkc : k <= 2 * c + 3) (Hfz : 40 <= fz) :
  9 * c + 367 <= 10 * ox (k + 2 * fz) (c + fz) /\
  9 * c + 357 <= 10 * odw (k + 2 * fz) (c + fz).
Proof.
  pose proof (ox_ge_of_c Hc Hk1 Hkc Hfz) as H.
  lia.
Qed.

Lemma stack_47_25_1_leads {N zl c : nat} {segs : list (nat * nat)}
    (Hv : ValidSegs40 segs zl) (Hc : 6 <= c)
    (Hcz : 102 <= c + fzOf segs zl) (Hkz : 185 <= 1 + 2 * fzOf segs zl) :
  ChainLeadsUpTo N (mkSeg false segs zl c 1 0 [47;25;1]) RootInv.
Proof.

  apply (fbound_force_r9 (x:=47) (d3:=25) (ds3:=[1]) (c:=c) (k:=1)
    ltac:(lia) Hv ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(unfold ox; lia)).
  - intros ? ? ? ? ? Hb. apply (amega_pop_step Hb ltac:(lia) ltac:(lia) ltac:(lia)).
    + intros; lia.
    + intros ? ? ? ? p z V F. apply chainLeadsUpTo_here.
      eapply rootInv_of_1; [exact (validTail40_of_validSegs40 V)|lia|lia|lia|lia|lia|intros;lia].
    + intros; lia.
  - intros ? ? ? Hb. exact (bounce_d1_leads Hb ltac:(lia) ltac:(lia)).
Qed.
Arguments stack_47_25_1_leads {N zl c segs} & _ _ _ _.

Definition backTo ds c k := forall n, continues n RootInv ds c k.

Lemma root1_advances {s : SegState} (Hb0 : st_b s = false) (Hm0_z : st_mrg s = 0) (Hr : Root1 s) :
  ChainAdvances s RootInv.
Proof.
  destruct s as [b segs zl c k mrg ds]; cbn [st_b st_mrg] in Hb0, Hm0_z; subst b mrg.
  destruct Hr as [Hds [Hvt [Hc5 [Hk1 [Hkc [Hfz20 [Hkz45 H25]]]]]]].
  cbn [st_segs st_zl st_cp1 st_kb st_ds] in *; subst ds.
  split; [reflexivity|intro N]. apply (head_cases Hvt Hkc); [lia| | | | |].
  - intros a b p q V Ha Hb H. pose proof (fzOf_ge_40 V).
    apply chainLeadsUpTo_here, (rootInv_of_1 (validTail40_of_validSegs40 V)); lia.
  - intros phi u L B. apply (bounce_one_leads B); lia.
  - intros d Hd a b p q V Ha Hb H. pose proof (fzOf_ge_40 V).
    apply chainLeadsUpTo_here, (rootInv_of_D1 (d:=d) ltac:(lia) (validTail40_of_validSegs40 V)); lia.
  - intros u _ B. apply (bounce_d1_leads B); lia.
  - intros z m rest -> V Hm Ho L. cbn [fzOf] in *.
    destruct (Nat.eq_dec (c+z) 25) as [E|E].
    + destruct (H25 E) as (m' & p & F & -> & -> & G & D). inversion F; subst.
      specialize (D Ho). apply stack_47_25_1_leads; [exact V|lia|lia|lia].
    + refine (chainLeadsUpTo_trans (loop_bound N [c+z;1] rest zl m 1 (k+2*z+2) 43 0 V _ _ _ _ _ _ _ _ _ _) _); try lia.
      intros i s _ H. apply (exitBounds_d1_leads H); lia.
Qed.

(* Returns with the two digits [3;1]. *)
Lemma bounce_19_31_leads {N phi : nat} {s : SegState}
    (Hb : IsBounce phi [19; 3; 1] s) (Hphi38 : 38 <= phi) :
  ChainLeadsUpTo N s RootInv.
Proof.
  destruct (isBounce_step Hb eq_refl) as (G & _ & hp & m & r & z & V & F & E).
  apply (chainLeadsUpTo_step1 G). rewrite E.
  set (p := pushSeg hp (phi+2) m r z).
  assert (W : ValidSegs40 (fst p) (snd p)).
  { apply (validSegs40_pushSeg hp (z:=phi+2) (m:=m) ltac:(lia) V).
    intro D. specialize (F D); lia. }
  change (ChainLeadsUpTo N (mkSeg true ((0,16)::fst p) (snd p) 2 0 6 [1]) RootInv).
  do 2 (apply chainLeadsUpTo_step1; [reflexivity|]).
  change (ChainLeadsUpTo N (mkSeg false ((9,0)::fst p) (snd p) 1 1 0 []) RootInv).
  apply chainLeadsUpTo_here, (rootInv_of_0B (segs:=(9,0)::fst p) (zl:=snd p) (or_introl eq_refl) W);
    cbn [fzOf]; intros; lia.
Qed.
Arguments bounce_19_31_leads {N phi s} & _ _.

Lemma back31 : backTo [3;1] 2 1.
Proof.
  intros n c k p z V Hc Hk B. pose proof (fzOf_ge_40 V) as F.
  apply chainLeadsUpTo_here, (rootInv_of_31B eq_refl (validTail40_of_validSegs40 V)); try lia.
  intros a m q E. subst p. cbn [fzOf] in F. lia.
Qed.

Lemma pop31 {n x y phi s} (B : IsBounce phi [y;x;3;1] s)
    (L : 38 <= phi) (X : 19 <= x) (Y : 38 <= y)
    (more : y <= 2*x+4 -> backTo [x-1;3;1] 38 1) :
    ChainLeadsUpTo n s RootInv.
Proof.
  apply (amega_pop_step B L ltac:(lia) ltac:(lia)).
  - intros G i _ p q V _. apply (bounce_31_leads (isBounce_r9 X G V)); lia.
  - intros G _ i _ p q V _. apply back31; [exact V|lia|lia|lia].
  - intros G _ i _ p q V _. apply (more G); [exact V|lia|lia|lia].
Qed.

Lemma high31 x : 19 <= x -> backTo [x;3;1] 38 1.
Proof.
  induction x using nat_strong_ind. intros X n c k p z V Hc Hk B.
  pose proof (fzOf_ge_40 V) as F.
  destruct (ox_ge_lin (c:=c) ltac:(lia) Hk B F) as [O R].
  refine (chainLeadsUpTo_trans (excursion n [x;3;1] p z c k
    (validTail40_of_validSegs40 V) _ Hk B _ _ _) _); try lia.
  intros i t _ [[phi [L A]]|(y & phi & Y & L & _ & A)].
  - destruct (Nat.eq_dec x 19) as [->|G].
    + apply (bounce_19_31_leads A); lia.
    + apply (return31 A); lia.
  - apply (pop31 A L X); [lia|]. intro G. apply H; lia.
Qed.

Lemma root31_front {segs zl c k} (V : ValidTail40 segs zl) (hk : k <= 2*c+3) :
  let C := c + fzOf segs zl in let K := k + 2*fzOf segs zl in
  20 <= C -> 37 <= K ->
  ((forall a p, segs <> (a,0)::p) -> C <= 21 \/ (25 <= C /\ 43 <= K)) ->
  (forall a m p, segs = (a,S m)::p -> 2 <= m -> S m mod 2 = 1 ->
     22 <= C -> C mod 2 = 0 -> 45 <= K /\ 71 <= C+K) ->
  ChainAdvances (mkSeg false segs zl c k 0 [3;1]) RootInv.
Proof.
  intros C K X Y G E.
  split; [reflexivity|intro n]. apply (head_cases V hk); fold C K; [lia| | | | |].
  - intros u v p q T. intros. apply back31; [exact T|lia|lia|lia].
  - intros phi s L B. apply (bounce_31_leads B); lia.
  - intros d D u v p q T. intros. apply high31; [lia|exact T|lia|lia|lia].
  - intros s H B. specialize (G H). apply (return31 B); lia.
  - intros a m p D T M P U.
    assert (S : forall b r, segs <> (b,0)::r) by (rewrite D; discriminate).
    specialize (G S). specialize (E a m p D M P).
    destruct (Nat.leb_spec0 (K+2) 48).
    + apply (short_loop (x1:=K+2) (d3:=C) (ds3:=[3;1]) (c1:=m) ltac:(lia) ltac:(lia) T M).
      * intros i y phi _ A L s B. apply (pop31 B L ltac:(lia)); [lia|].
        intro. apply high31; lia.
      * intros i phi s H B. apply (return31 B); lia.
      * intros i u v q r _ R H I W. apply high31; [lia|exact W|lia|lia|lia].
    + pose proof (fzOf_ge_40 T) as F.
      refine (chainLeadsUpTo_trans (loop_bound n [C;3;1] p zl m 1 (K+2) 46 0 T _ _ _ _ _ _ _ _ _ _) _); try lia.
      intros i s _ [[phi [H B]]|(y & phi & A & L & _ & B)].
      * apply (return31 B); lia.
      * apply (pop31 B L ltac:(lia)); [lia|]. intro. apply high31; lia.
Qed.

Lemma root31_advances {s : SegState}
    (Hb : st_b s = false) (Hmrg : st_mrg s = 0) (Hr : Root31 s) :
  ChainAdvances s RootInv.
Proof.
  destruct s as [b segs zl c k r ds]; cbn [st_b st_mrg] in Hb,Hmrg; subst b r.
  destruct Hr as [(D & V & Hc & Hk & G) | (D & V & Hc & Hk & B & Z & L & R & E)];
    cbn [st_segs st_zl st_cp1 st_kb st_ds] in *; subst ds.
  - subst c k. apply (root31_front (c:=2) (k:=1) V ltac:(lia)).
    all: destruct G as [G|[G|[p ->]]]; cbn [fzOf] in *; try lia.
    + intros H; exfalso; exact (H 20 p eq_refl).
    + intros a m r H. discriminate.
  - apply (root31_front V B); try lia.
    intros a m p D M P H He.
    destruct (E a (S m) p D ltac:(subst segs; exact He) ltac:(lia) P)
      as [[-> [-> ->]]|T]; subst segs; cbn [fzOf] in *; lia.
Qed.

(* Returns with no digit or a single zero digit. *)
Lemma bounce_0_leads {N phi : nat} {ds : list nat} {s : SegState}
    (Hb : IsBounce phi ds s) (Hds : ds = [] \/ ds = [0]) (Hphi : 38 <= phi) :
  ChainLeadsUpTo N s RootInv.
Proof.
  destruct Hds as [-> | ->]; [exact (bounce_nil_leads Hb ltac:(lia)) | exact (bounce_zero_leads Hb Hphi)].
Qed.
Arguments bounce_0_leads {N phi ds s} & _ _ _.

Lemma bounce_odd_pair_root {N phi x y ds s}
    (Hb : IsBounce phi (y :: x :: ds) s)
    (Hphi : 38 <= phi) (Hx : 2 <= x) (Hy : 4 <= y)
    (Hodd : y mod 2 = 1) (Hsmall : y <= 2*x+3)
    (Hds : ds = [] \/ ds = [0]) :
  ChainLeadsUpTo N s RootInv.
Proof.
  apply (bounce_pair Hb Hphi Hx Hy).
  - intros m _ p zl Hv _.
    assert (Hlen : y-3 = S (y-4)) by lia.
    eapply drain_checked_leads.
    { rewrite Hlen.
      cbn [stepGuards stepSegs st_b st_segs st_zl st_cp1 st_kb st_mrg st_ds].
      replace (S (y-4) mod 2 =? 1) with false by lia.
      replace (0+S (y-4) <=? 2*x) with true by lia.
      replace (x-1+0+2) with (x+1) by lia.
      replace (0+S (y-4)+2*0+5) with (y+2) by lia.
      reflexivity. }
    apply chainLeadsUpTo_here, (drain_root0_large Hds Hv); lia.
Qed.

Lemma pop_17_8_0_leads {N phi : nat} {s : SegState}
    (Hb : IsBounce phi [17; 8; 0] s) (Hphi38 : 38 <= phi) :
  ChainLeadsUpTo N s RootInv.
Proof.
  exact (bounce_odd_pair_root Hb Hphi38
    ltac:(lia) ltac:(lia) eq_refl ltac:(lia) (or_intror eq_refl)).
Qed.
Arguments pop_17_8_0_leads {N phi s} & _ _.

Lemma pop_y_17_8_0_leads {N y phi : nat} {s : SegState}
    (Hb : IsBounce phi [y; 17; 8; 0] s) (Hy43 : 43 <= y) (Hphi38 : 38 <= phi) :
  ChainLeadsUpTo N s RootInv.
Proof.
  apply (bounce_pair Hb Hphi38 ltac:(lia) ltac:(lia)).
  - intros m _ p zl Hv _.
    assert (Hbc : IsBounce 16 [8; 0] (mkSeg true ((0, y-3) :: p) zl 16 0 34 [8; 0])).
    { replace (y-3) with (S (y-4)) by lia.
      exact (IsBounce_cons 0 (y-4) zl 16 0 34 p [8;0] Hv
        ltac:(lia) ltac:(destruct (S (y-4) mod 2 =? 1); lia)). }
    exact (bounce_d_leads (d := 8) Hbc (or_intror eq_refl) (or_introl (conj eq_refl (or_introl eq_refl)))).
Qed.
Arguments pop_y_17_8_0_leads {N y phi s} & _ _ _.

Lemma pop_19_9_leads {N phi : nat} {ds : list nat} {s : SegState}
    (Hb : IsBounce phi (19 :: 9 :: ds) s) (Hds : ds = [] \/ ds = [0]) (Hphi38 : 38 <= phi) :
  ChainLeadsUpTo N s RootInv.
Proof.
  exact (bounce_odd_pair_root Hb Hphi38 ltac:(lia) ltac:(lia) eq_refl ltac:(lia) Hds).
Qed.
Arguments pop_19_9_leads {N phi ds s} & _ _ _.

Lemma pop_y_19_9_leads {N y phi : nat} {ds : list nat} {s : SegState}
    (Hb : IsBounce phi (y :: 19 :: 9 :: ds) s)
    (Hds : ds = [] \/ ds = [0])
    (Hy49 : 49 <= y)
    (Hphi_cases : (53 <= y /\ 90 <= phi) \/ 100 <= phi) :
  ChainLeadsUpTo N s RootInv.
Proof.
  apply (r9_pop_step Hb ltac:(lia) ltac:(lia) ltac:(lia)).
  intros m1 ? p0_1 p0_2 Hvp0 Hfzp0.
  pose proof (second_pop_large (x := 19) (y := y) (p := p0_1) (zl := p0_2) (ds := 9 :: ds)
    ltac:(lia) ltac:(lia)) as Pair.
  injection Pair as G E.
  assert (Hp : canPop (9 :: ds) = true)
    by (destruct Hds as [-> | ->]; reflexivity).
  apply (chainLeadsUpTo_step1 (eq_trans G Hp)). rewrite E.
  replace (y-38-5) with (y-43) by lia.
  assert (D : drainPopStep true 18 (y-43) p0_1 p0_2 (9 :: ds) =
              mkSeg true ((1,0) :: normSeg 20 (y-43) :: p0_1) p0_2 3 0 8 [1])
    by (destruct Hds as [-> | ->]; reflexivity).
  rewrite D.
  assert (En : normSeg 20 (y-43) = (20,y-43))
    by (unfold normSeg; rw_if_neg ltac:(lia); reflexivity).
  rewrite En.
  assert (Hg3 : stepGuards (mkSeg true ((1, 0) :: (20, y - 43) :: p0_1) p0_2 3 0 8 [1]) = true) by reflexivity.
  assert (Hs3 : stepSegs (mkSeg true ((1, 0) :: (20, y - 43) :: p0_1) p0_2 3 0 8 [1]) =
                mkSeg false ((20, y - 43) :: p0_1) p0_2 5 5 0 [1]) by reflexivity.
  apply (chainLeadsUpTo_step1 Hg3); rewrite Hs3; apply chainLeadsUpTo_here.
  refine (rootInv_of_1 Hvp0 ltac:(lia) ltac:(lia) ltac:(lia)
    (ltac:(cbn [fzOf]; lia)) (ltac:(cbn [fzOf]; lia))
    _).
  intros _; exists (y - 43), p0_1.
  repeat split; try reflexivity; intros; lia.
Qed.
Arguments pop_y_19_9_leads {N y phi ds s} & _ _ _ _.

Lemma pop_y_d_leads {N d y phi : nat} {ds : list nat} {s : SegState}
    (Hb : IsBounce phi (y :: d :: ds) s)
    (Hd10 : 10 <= d) (Hds : ds = [] \/ ds = [0])
    (Hy20 : 20 <= y) (Hphi38 : 38 <= phi) :
  ChainLeadsUpTo N s RootInv.
Proof.
  apply (bounce_pair Hb Hphi38 ltac:(lia) ltac:(lia)).
  intros m _ p zl Hvp Hfzp.
  apply (short_drain_to_root Hds); [exact Hvp|cbn [fzOf]; lia|lia].
Qed.
Arguments pop_y_d_leads {N d y phi ds s} & _ _ _ _ _.

Lemma arith_root0_c8 {m' fz : nat} (Hm'2 : 2 <= m') (Hm'_hi : m' <= 40) (Hfz44 : 44 <= fz) :
  43 <= ox (1 + 2 * fz) (m' + fz) /\ 42 <= odw (1 + 2 * fz) (m' + fz).
Proof. unfold odw, ox; lia. Qed.

Lemma root0A_advances {s : SegState}
    (Hb0 : st_b s = false) (Hmrg : st_mrg s = 0) (Hr : Root0A s) :
  ChainAdvances s RootInv.
Proof.
  destruct s as [b segs zl cp1 kb mrg ds]; cbn [st_b st_mrg] in Hb0, Hmrg; subst b mrg.
  destruct Hr as [Hds [Hc [Hk [z1 [m0 [m1 [rest [Hsegs [Hm0 [Hz1 Hv]]]]]]]]]].
  cbn [st_segs st_zl st_cp1 st_kb st_ds] in *; subst ds cp1 kb segs.
  destruct Hm0 as [-> | ->]; split; try reflexivity.
  all: intro N; cbn [stepSegs st_b st_segs st_zl st_cp1 st_kb st_ds Nat.eqb];
       apply chainLeadsUpTo_here;
       refine (rootInv_of_D _ (or_introl eq_refl) _ _ _ _ _ _ _); first [exact Hv|cbn [fzOf]; lia].
Qed.

Lemma root0B_advances {s : SegState}
    (Hb0 : st_b s = false) (Hmrg : st_mrg s = 0) (Hr : Root0B s) :
  ChainAdvances s RootInv.
Proof.
  destruct s as [b segs zl c k mrg ds]; cbn [st_b st_mrg] in Hb0, Hmrg; subst b mrg.
  destruct Hr as [Hds [Hvt [Hc [Hk1 [Hkc [Hfz7 [Hcz8 [H8 [H39 H9]]]]]]]]].
  cbn [st_segs st_zl st_cp1 st_kb st_ds] in *.
  assert (push : forall d, d::ds = [d] \/ d::ds = [d;0])
    by (destruct Hds as [->| ->]; auto).
  assert (Z : 39 <= fzOf segs zl \/
      (c=1 /\ k=1) \/ (c=2 /\ k=5 /\ 20 <= fzOf segs zl)) by (destruct (Nat.ltb_spec0 (fzOf segs zl) 39); [right; auto|left; lia]).
  clear H39.
  split; [reflexivity|intro n]. apply (head_cases Hvt Hkc); [lia| | | | |].
  - intros u v p q V L M B. apply chainLeadsUpTo_here, (drain_root0_large Hds V); lia.
  - intros phi s H B. apply (bounce_0_leads B Hds); lia.
  - intros d D u v p q V A B R. pose proof (fzOf_ge_40 V).
    apply chainLeadsUpTo_here, (rootInv_of_D (d:=d) ltac:(lia) (push d)
      (validTail40_of_validSegs40 V)); lia.
  - intros s _ B. apply (bounce_d_leads B (push _)); lia.
  - intros z m p -> V M P U. cbn [fzOf] in *.
    pose proof (fzOf_ge_40 V) as F.
    destruct (Nat.eq_dec (c+z) 8) as [E|E].
    + destruct (H8 E) as (m' & r & D & -> & -> & -> & G).
      inversion D; subst z m' r. cbn [fzOf] in *.
      destruct (arith_root0_c8 M ltac:(lia) G) as [O R].
      refine (chainLeadsUpTo_trans (excursion n [17;8;0] p zl m 1
        (validTail40_of_validSegs40 V) _ _ _ _ _ _) _); try lia.
      intros i s _ [[phi [L B]]|(y & phi & A & L & _ & B)].
      * apply (pop_17_8_0_leads B); lia.
      * apply (pop_y_17_8_0_leads B); [lia|exact L].
    + clear H8. destruct (Nat.eq_dec (c+z) 9) as [G|G].
      * assert (c=1 /\ k=1 /\ z=8) as [-> [-> ->]] by lia.
        destruct (H9 8 (S m) p eq_refl G ltac:(lia) P) as [F1 F2].

        refine (chainLeadsUpTo_trans (proj1 (excursion_full n) 90 ltac:(lia)
          (19::9::ds) p zl m 1 (validTail40_of_validSegs40 V) _ _ _ _ _ _ _) _); try lia.
        intros i s _ [[phi [L B]]|(y & phi & A & L & _ & B)].
        -- unfold odw, ox in L. apply (pop_19_9_leads B Hds); lia.
        -- unfold ox in A. apply (pop_y_19_9_leads B Hds); [lia|exact L].
      * assert (D : 10 <= c+z) by lia.
        set (x:=k+2*z+2).
        assert (X : 21 <= x) by (unfold x; lia).
        destruct (Nat.leb_spec0 x 48).
        -- apply (short_loop (x1:=x) (d3:=c+z) (ds3:=ds) (c1:=m) X ltac:(lia) V M).
           ++ intros i y phi _ A L s B. apply (pop_y_d_leads B D Hds); [lia|exact L].
           ++ intros i phi s L B. apply (bounce_d_leads B (push _)); unfold x in *; lia.
           ++ intros i u v r q _ A H I T. pose proof (fzOf_ge_40 T).
              apply chainLeadsUpTo_here, (rootInv_of_D (d:=c+z) ltac:(lia) (push _)
                (validTail40_of_validSegs40 T)); lia.
        -- refine (chainLeadsUpTo_trans (loop_bound n ((c+z)::ds) p zl m 1 x 39 0 V
             _ _ _ _ _ _ _ _ _ _) _); try lia.
           intros i s _ [[phi [L B]]|(y & phi & A & L & _ & B)].
           ++ apply (bounce_d_leads B (push _)); lia.
           ++ apply (pop_y_d_leads B D Hds); [lia|exact L].
Qed.

Lemma root0_advances {s : SegState}
    (Hb0 : st_b s = false) (Hmrg : st_mrg s = 0) (Hr : Root0 s) :
  ChainAdvances s RootInv.
Proof.
  destruct Hr as [Ha | Hb]; [exact (root0A_advances Hb0 Hmrg Ha) | exact (root0B_advances Hb0 Hmrg Hb)].
Qed.

(* Every return starts at least one new segment transition. *)

Lemma root_advances : forall s, RootInv s -> ChainAdvances s RootInv.
Proof.
  intros s [Hb [Hmrg [H0 | [H1 | [H31 | [HD | HD1]]]]]].
  - exact (root0_advances Hb Hmrg H0).
  - exact (root1_advances Hb Hmrg H1).
  - exact (root31_advances Hb Hmrg H31).
  - exact (rootD_advances Hb Hmrg HD).
  - exact (rootD1_advances Hb Hmrg HD1).
Qed.

Lemma safe_seg s : RootInv s -> forall n, iterGuards n s = true.
Proof. intros H f. exact (iterGuards_of_advances root_advances f s H). Qed.

Lemma entry : RootInv (iterStep 28 (mkSeg true [] 0 3 0 8 [1])).
Proof. rewrite hs28_check.
  refine (rootInv_of_0B (or_introl eq_refl) (conj (fun _ H => False_ind _ H) ltac:(lia))
    ltac:(lia) ltac:(lia) ltac:(lia) (ltac:(cbn [fzOf]; lia)) (ltac:(cbn [fzOf]; lia))
    (fun H => ltac:(cbn [fzOf] in H; lia)) (fun H => ltac:(cbn [fzOf] in H; lia))
    (fun _ _ _ _ Hcz9 => ltac:(cbn [fzOf] in Hcz9; lia))).
Qed.

Set Default Goal Selector "1".
Import ES_v3.

Notation "c -->* c'" := (c -[ tm ]->* c') (at level 40).
Notation "c -->+ c'" := (c -[ tm ]->+ c') (at level 40).

(* Concrete simulation. Every segment step starts and ends at the same
   directed head. All auxiliary heads disappear within that step. *)
Definition block n (l : side) := ([0]^^n *> [1;1;0] *> l)%sym.
Definition frame (l : side) := ([1;0;1;1;0] *> l)%sym.
Definition zz (l : side) := ([0;0] *> l)%sym.
Definition digit n (r : side) := ([0] *> [1]^^(2+n) *> r)%sym.

Definition hub (l : side) (k c : nat) (r : side) :=
  ((l <* [0] <* [1]^^(4+k)) {{D}}> ([0] *> [1]^^(1+c) *> r))%sym.
Definition cross (l : side) (k : nat) (r : side) :=
  ((l <* [1;1;0]) {{D}}> (digit k r))%sym.
Definition pop (l r : side) :=
  (l {{B}}> ([0;1;1;1;1;1;1;1;0;1;1] *> r))%sym.

Ltac expose := unfold hub, cross, pop, digit, zz, frame, block.

Lemma merge0 l k c r :
  hub (block 0 l) k c r -->+ hub l (2+k) (1+c) r.
Proof. expose. es' k c & l r. Qed.
Lemma merge5 l k c r :
  hub (frame l) k c r -->+ hub l (3+k) (2+c) r.
Proof. expose. es' k c & l r. Qed.
Lemma merge1 l k c r :
  hub (block 1 l) k c r -->+ cross l (2+k) (digit c r).
Proof. expose. es' k c & l r. Qed.
Lemma try_step l k c r :
  hub (zz l) k (1+c) r -->+ hub (block k l) 0 c r.
Proof. expose. es' k c & l r. Qed.
Lemma try_zero l r : hub (zz l) 0 0 r -->+ hub l 2 0 r.
Proof. expose. es' & l r. Qed.
Lemma try_pop l r : hub (zz l) 2 0 r -->+ pop l r.
Proof. expose. es' & l r. Qed.

Lemma cross0 l k r : cross (block 0 l) k r -->+ hub l 0 (2+k) r.
Proof. expose. es' k & l r. Qed.
Lemma cross5 l k r : cross (frame l) k r -->+ hub l 1 (3+k) r.
Proof. expose. es' k & l r. Qed.
Lemma cross1 l k r : cross (block 1 l) k r -->+ cross l 0 (digit (1+k) r).
Proof. expose. es' k & l r. Qed.
Lemma cross2 l k r : cross (zz l) k r -->+ hub l 0 (1+k) r.
Proof. expose. es' k & l r. Qed.

Lemma pop_nil l : pop l 0inf -->+ hub (block 0 l) 1 2 0inf.
Proof. expose. es' & l. Qed.
Lemma pop_0 l : pop l (digit 0 0inf) -->+ hub (block 0 (block 0 l)) 2 2 0inf.
Proof. expose. es' & l. Qed.
Lemma pop_1 l : pop l (digit 1 0inf) -->+ hub (block 0 (block 0 (block 0 l))) 0 2 0inf.
Proof. expose. es' & l. Qed.
Lemma pop_2 l : pop l (digit 2 0inf) -->+ hub (block 0 (block 0 l)) 1 2 (digit 0 0inf).
Proof. expose. es' & l. Qed.
Definition pad l := frame (block 0 (block 0 l)).
Lemma pop_long l d : pop l (digit (8+d) 0inf) -->+ hub (block (3+d) (pad l)) 1 2 0inf.
Proof. unfold pad. expose. es' d & l. Qed.
Lemma pop_long0 l d : pop l (digit (8+d) (digit 0 0inf)) -->+ hub (block (3+d) (pad l)) 1 2 0inf.
Proof. unfold pad. expose. es' d & l. Qed.
Lemma pop_pair l d j r : pop l (digit (3+d) (digit (1+j) r)) -->+ hub (block d (pad l)) 0 j r.
Proof. unfold pad. expose. es' d j & l r. Qed.
Lemma first_hub : c0 -->+ hub 0inf 0 3 (digit 1 0inf).
Proof. expose. esx. Qed.

Lemma ptrans {c1 c2 c3 : Q * tape} : c1 -->+ c2 -> c2 -->+ c3 -> c1 -->+ c3.
Proof. apply progress_trans. Qed.

Lemma pe_trans {c1 c2 c3 : Q * tape} : c1 -->+ c2 -> c2 -->* c3 -> c1 -->+ c3.
Proof. apply progress_evstep_trans. Qed.

Lemma ep_trans {c1 c2 c3 : Q * tape} : c1 -->* c2 -> c2 -->+ c3 -> c1 -->+ c3.
Proof. apply evstep_progress_trans. Qed.

Lemma etrans {c1 c2 c3 : Q * tape} : c1 -->* c2 -> c2 -->* c3 -> c1 -->* c3.
Proof. apply evstep_trans. Qed.

Lemma pev {c1 c2 : Q * tape} : c1 -->+ c2 -> c1 -->* c2.
Proof. apply progress_evstep. Qed.

Definition zeros n (l : side) := ([0]^^n *> l)%sym.
Fixpoint pile z (l : side) := match z with 0 => l | S y => block 0 (pile y l) end.
Lemma pile_snoc n l : pile n (block 0 l) = pile (S n) l.
Proof. induction n; [reflexivity|]. cbn [pile]. now rewrite IHn. Qed.

Lemma strip0 l z k c r :
  hub (pile z l) k c r -->* hub l (k+2*z) (c+z) r.
Proof.
  revert k c. induction z; intros.
  - replace (k+2*0) with k by lia. replace (c+0) with c by lia. apply evstep_refl'; reflexivity.
  - cbn [pile]. eapply etrans; [apply pev,merge0|].
    replace (k+2*S z) with (2+k+2*z) by lia. replace (c+S z) with (1+c+z) by lia. apply IHz.
Qed.

(* Crossing a pair of zeros consumes one unit of slack. The newly
   created block is itself crossed at a strictly smaller budget. *)
Lemma slide c n k l r : k mod 2 = 0 -> k+2*n <= 2*c+2 ->
  hub (zeros (2*n) l) k c r -->* hub l (k+2*n) c r.
Proof.
  revert n k l. induction c as [|c IH]; intros n; induction n as [|n J]; intros k l E V.
  - rewrite Nat.add_0_r. apply evstep_refl'; reflexivity.
  - assert (k=0 /\ n=0) as [-> ->] by lia. apply pev, try_zero.
  - rewrite Nat.add_0_r. apply evstep_refl'; reflexivity.
  - replace (2*S n) with (2+2*n) by lia.
    eapply etrans; [apply pev; exact (try_step (zeros (2*n) l) k c r)|].
    set (b := zeros (2*n) l).
    assert (R : hub (block k b) 0 c r -->* hub (block 0 b) k c r).
    { replace k with (2*(k/2)) at 1 2 by lia.
      exact (IH (k/2) 0 (block 0 b) eq_refl ltac:(lia)). }
    eapply etrans; [exact R|]. eapply etrans; [apply pev,merge0|].
    replace (k+(2+2*n)) with (2+k+2*n) by lia. apply J; lia.
Qed.

Lemma drain c l r : hub (zz l) (2*c+2) c r -->+ pop (pile c l) r.
Proof.
  revert l. induction c as [|c IH]; intro l.
  - apply try_pop.
  - eapply ptrans; [apply try_step|].
    change (block (2*S c+2) l) with (zeros (2*S c+2) (block 0 l)).
    rewrite <- (pile_snoc c l). unfold zeros. rewrite lpow_add, Str_app_assoc.
    eapply ep_trans; [eapply (slide c (S c) 0 _ r); lia|].
    replace (0+2*S c) with (2*c+2) by lia. apply IH.
Qed.

Lemma reset_8 l : hub (block 3 (pad l)) 1 2 0inf -->+
  hub (block 0 (block 0 l)) 1 3 (digit 3 (digit 1 0inf)).
Proof. unfold pad. expose. es' & l. Qed.
Lemma reset_9 l d : hub (block (4+d) (pad l)) 1 2 0inf -->+
  hub (block d (pad l)) 0 3 (digit 1 0inf).
Proof. unfold pad. expose. es' d & l. Qed.
Lemma pop_25 l d : pop l (digit (25+d) (digit 1 0inf)) -->+
  hub (block (14+d) (pad l)) 0 5 (digit 2 0inf).
Proof. unfold pad. expose. es' d & l. Qed.

Fixpoint leftSide (ss:list (nat * nat)) z :=
  match ss with
  | [] => pile z 0inf
  | (i,m)::rest => pile i (match m with 0 => frame (leftSide rest z) | S _ => block m (frame (leftSide rest z)) end)
  end.
Fixpoint rightSide (ds:list nat) :=
  match ds with [] => 0inf | d::r => digit d (rightSide r) end.

Definition actual s :=
  hub (leftSide (st_segs s) (st_zl s)) (st_kb s)
      (if st_b s then st_cp1 s else 1+st_cp1 s) (rightSide (st_ds s)).
Definition legal s :=
  if st_b s then st_kb s mod 2 = 0 /\ st_kb s <= st_mrg s /\ st_mrg s = 2*st_cp1 s+2
  else st_kb s mod 2 = 1 /\ st_kb s <= 2*st_cp1 s+3.
Definition moves a s := a -->+ actual s /\ legal s.

Lemma then_move a b s : a -->+ b -> moves b s -> moves a s.
Proof. intros A [B C]. split; [eapply ptrans; eauto|auto]. Qed.
Lemma pre_move a b s : a -->* b -> moves b s -> moves a s.
Proof. intros A [B C]. split; [eapply ep_trans; eauto|auto]. Qed.
Lemma left_norm z m ss a :
  leftSide (normSeg z m :: ss) a = pile z (block m (frame (leftSide ss a))).
Proof. destruct m; cbn [normSeg Nat.eqb leftSide]; [rewrite (pile_snoc z), Nat.add_1_r|]; reflexivity. Qed.

Definition below (hp:bool) m ss a : side :=
  if hp then block m (frame (leftSide ss a)) else 0inf.
Lemma left_push hp z m ss a :
  leftSide (fst (pushSeg hp z m ss a)) (snd (pushSeg hp z m ss a)) =
    pile z (below hp m ss a).
Proof. destruct hp; [apply left_norm|reflexivity]. Qed.
Lemma pile_more n z l : pile (z+n) l = pile n (pile z l).
Proof. rewrite Nat.add_comm. induction n; [reflexivity |]. cbn [Nat.add pile]. now rewrite IHn. Qed.

Ltac show_move := split; [unfold actual; cbn [st_segs st_kb st_zl st_b st_cp1 st_ds]
  |cbn [legal st_b st_kb st_cp1 st_mrg]; repeat split; lia].
Ltac show_pop := show_move; rewrite ?left_norm, left_push, pile_more.

Lemma pop_ok hp z m ss a ds :
  canPop ds = true ->
  moves (pop (pile z (below hp m ss a)) (rightSide ds)) (drainPopStep hp z m ss a ds).
Proof.
  unfold canPop, drainPopStep.
  destruct (isDrainRstDs ds) eqn:D.
  - intros _. assert (R: exists n, headNat ds = 8+n /\
         pop (pile z (below hp m ss a)) (rightSide ds) -->+
         hub (block (3+n) (pad (pile z (below hp m ss a)))) 1 2 0inf).
    { destruct ds as [|d [|[|d2] [|d3 ds]]]; cbn [isDrainRstDs] in D; try discriminate;
      apply Nat.leb_le in D; replace d with (8+(d-8)) by lia; eexists;
      (split; [reflexivity|first [apply pop_long|apply pop_long0]]). }
    destruct R as [[|n] [R H]]; (eapply then_move; [exact H|]); rewrite R.
    + change (8+0-7 =? 1) with true. show_pop. apply reset_8.
    + change (8+S n-7 =? 1) with false. show_pop. replace (8+S n-7-2) with n by lia. apply reset_9.
  - destruct ds as [|d [|j ds]].
    + intros _. show_pop. apply pop_nil.
    + destruct d as [|[|[|d]]]; try discriminate; intros _; show_pop;
        first [apply pop_0|apply pop_1|apply pop_2].
    + rewrite Bool.andb_true_iff, !Nat.leb_le. intros [A B].
      destruct ((j =? 1) && (List.length ds =? 0) && (25 <=? d)) eqn:E.
      * rewrite !Bool.andb_true_iff, !Nat.eqb_eq, Nat.leb_le in E.
        destruct E as [[-> H] D1]. destruct ds; [|discriminate].
        replace d with (25+(d-25)) by lia. show_pop. apply pop_25.
      * replace d with (3+(d-3)) by lia. replace j with (1+(j-1)) by lia.
        show_pop. replace (3+(d-3)-3) with (d-3) by lia. replace (1+(j-1)-1) with (j-1) by lia. apply pop_pair.
Qed.

Lemma slide_even m k c l r : k mod 2 = 0 -> m mod 2 = 0 -> k+m <= 2*c+2 ->
  hub (block m (frame l)) k c r -->+ hub l (k+m+5) (c+3) r.
Proof.
  intros K M B. replace m with (2*(m/2)) by lia.
  eapply ep_trans; [exact (slide c (m/2) k (block 0 (frame l)) r K ltac:(lia))|].
  eapply ptrans; [apply merge0|].
  replace (k+2*(m/2)+5) with (3+(2+(k+2*(m/2)))) by lia.
  replace (c+3) with (2+(1+c)) by lia. apply merge5.
Qed.
Lemma slide_odd m k c l r : k mod 2 = 0 -> m mod 2 = 1 -> k+(m-1) <= 2*c+2 ->
  hub (block m (frame l)) k c r -->+ hub l 1 (k+m+4) (digit c r).
Proof.
  intros K M B. replace m with (2*(m/2)+1) by lia.
  unfold block at 1. rewrite lpow_add, Str_app_assoc.
  eapply ep_trans; [exact (slide c (m/2) k (block 1 (frame l)) r K ltac:(lia))|].
  eapply ptrans; [apply merge1|].
  replace (k+(2*(m/2)+1)+4) with (3+(2+(k+2*(m/2)))) by lia. apply cross5.
Qed.

Lemma exhaust k c l r : k mod 2 = 0 -> k <= 2*c+2 ->
  hub (zeros (2*c+2-k) (zz l)) k c r -->+ pop (pile c l) r.
Proof.
  intros K B. set (n:=(2*c+2-k)/2).
  replace (2*c+2-k) with (2*n) by (unfold n;lia).
  eapply ep_trans; [apply slide; unfold n; lia|].
  replace (k+2*n) with (2*c+2) by (unfold n;lia). apply drain.
Qed.
Lemma exhaust_block k c m l r : k mod 2 = 0 -> k <= 2*c+2 -> 2*c+4 <= k+m ->
  hub (block m l) k c r -->+ pop (pile c (block (k+m-(2*c+4)) l)) r.
Proof.
  intros K B M. unfold block at 1.
  replace m with ((2*c+2-k)+(2+(k+m-(2*c+4)))) at 1 by lia.
  rewrite lpow_add, Str_app_assoc. apply exhaust; auto.
Qed.

Lemma exhaust_blank k c r : k mod 2 = 0 -> k <= 2*c+2 ->
  hub 0inf k c r -->+ pop (pile c 0inf) r.
Proof.
  intros K B. pose proof (exhaust k c 0inf r K B) as A.
  assert (E: forall n, zeros n (zz 0inf) = 0inf).
  { induction n.
    - change (0%sym >> 0%sym >> 0inf = 0inf). now rewrite <- !const_unfold.
    - change (0%sym >> zeros n (zz 0inf) = 0inf). now rewrite IHn, <- const_unfold. }
  now rewrite E in A.
Qed.

Lemma moves_even ss a c k u ds :
  let s := mkSeg true ss a c k u ds in
  legal s -> stepGuards s = true -> moves (actual s) (stepSegs s).
Proof.
  cbv beta iota zeta delta [actual stepGuards stepSegs legal st_b st_kb st_mrg st_cp1 st_segs st_zl st_ds].
  intros [K [B U]]. subst u. destruct ss as [|[z [|m]] ss].
  - intro P. cbn [leftSide]. eapply pre_move; [apply strip0|].
    eapply then_move; [apply exhaust_blank;lia|]. exact (pop_ok false _ 0 [] a _ P).
  - intros _. cbn [leftSide]. eapply pre_move; [apply strip0|].
    show_move. replace (c+z+1) with (1+(c+z)) by lia.
    replace (k+2*z+3) with (3+(k+2*z)) by lia. apply merge5.
  - cbn [leftSide]. destruct (S m mod 2 =? 1) eqn:M.
    + apply Nat.eqb_eq in M. destruct (k+m <=? 2*c+2) eqn:H.
      * apply Nat.leb_le in H. intros _. eapply pre_move; [apply strip0|]. show_move.
        replace (1+(k+m+2*z+4)) with (k+2*z+S m+4) by lia. apply slide_odd; lia.
      * apply Nat.leb_gt in H. intro P. eapply pre_move; [apply strip0|].
        eapply then_move; [apply exhaust_block;lia|].
        replace (k+2*z+S m-(2*(c+z)+4)) with (k+S m-(2*c+2+2)) by lia.
        exact (pop_ok true _ (k+S m-(2*c+2+2)) ss a _ P).
    + apply Nat.eqb_neq in M. destruct (k+S m <=? 2*c+2) eqn:H.
      * apply Nat.leb_le in H. intros _. eapply pre_move; [apply strip0|]. show_move.
        replace (k+S m+2*z+5) with (k+2*z+S m+5) by lia.
        replace (1+(c+z+2)) with (c+z+3) by lia. apply slide_even; lia.
      * apply Nat.leb_gt in H. intro P. eapply pre_move; [apply strip0|].
        eapply then_move; [apply exhaust_block;lia|].
        replace (k+2*z+S m-(2*(c+z)+4)) with (k+S m-(2*c+2+2)) by lia.
        exact (pop_ok true _ (k+S m-(2*c+2+2)) ss a _ P).
Qed.

Lemma odd_start k c l r : k mod 2 = 1 -> k <= 2*c+3 ->
  hub (zz l) k (1+c) r -->+ cross l (k+1) (digit c r).
Proof.
  intros K B. eapply ptrans; [apply try_step|].
  replace k with (2*(k/2)+1) at 1 by lia.
  unfold block. rewrite lpow_add, Str_app_assoc.
  eapply ep_trans; [exact (slide c (k/2) 0 (block 1 l) r eq_refl ltac:(lia))|].
  replace (k+1) with (2+(0+2*(k/2))) by lia. apply merge1.
Qed.

Definition fromOdd ss a c k m ds :=
  if (m mod 2 =? 0) && (m <=? 2*k+10) then
    mkSeg false ss a (k+4) (m+1) 0 (c::ds)
  else if (m mod 2 =? 1) && (m <=? 2*k+11) then
    mkSeg false ss a (m-1) 1 0 ((k+2)::c::ds)
  else mkSeg true (normSeg 0 (m-4)::ss) a (k+2) 0 (2*k+6) (c::ds).

Lemma afterOdd ss a c k m ds :
  let s := fromOdd ss a c k (4+m) ds in
  hub (block m (frame (leftSide ss a))) 0 (k+2) (digit c (rightSide ds)) -->* actual s /\ legal s.
Proof.
  unfold fromOdd.
  destruct (((4+m) mod 2 =? 0) && (4+m <=? 2*k+10)) eqn:E.
  - rewrite Bool.andb_true_iff, Nat.eqb_eq, Nat.leb_le in E.
    show_move. apply pev. replace (4+m+1) with (0+m+5) by lia. replace (1+(k+4)) with (k+2+3) by lia.
    apply slide_even;lia.
  - destruct (((4+m) mod 2 =? 1) && (4+m <=? 2*k+11)) eqn:O.
    + rewrite Bool.andb_true_iff, Nat.eqb_eq, Nat.leb_le in O.
      show_move. apply pev. replace (1+(4+m-1)) with (0+m+4) by lia. apply slide_odd; lia.
    + rewrite Bool.andb_false_iff, Nat.eqb_neq, Nat.leb_gt in E,O.
      show_move. rewrite left_norm. replace (4+m-4) with m by lia. apply evstep_refl';reflexivity.
Qed.

Lemma fromOdd_ok ss a c k n ds : k mod 2 = 1 -> k <= 2*c+3 ->
  moves (hub (block (2+n) (frame (leftSide ss a))) k (1+c) (rightSide ds))
        (fromOdd ss a c k (2+n) ds).
Proof.
  intros K B. eapply then_move; [exact (odd_start _ _ (block n (frame (leftSide ss a))) _ K B)|].
  destruct n as [|[|n]].
  - unfold fromOdd. rewrite (proj2 (Nat.leb_le (2+0) (2*k+10)) ltac:(lia)).
    change ((2+0) mod 2 =? 0) with true. cbn [andb]. show_move.
    eapply ptrans; [apply cross0|].
    replace (1+(k+4)) with (2+(2+(k+1))) by lia. apply merge5.
  - unfold fromOdd. rewrite (proj2 (Nat.leb_le (2+1) (2*k+11)) ltac:(lia)).
    change ((2+1) mod 2 =? 0) with false. change ((2+1) mod 2 =? 1) with true.
    cbn [andb]. show_move. eapply ptrans; [apply cross1|].
    replace (1+(k+1)) with (k+2) by lia. apply cross5.
  - destruct (afterOdd ss a c k n ds) as [A L]. split; [|exact L].
    eapply pe_trans; [apply cross2|].
    replace (1+(k+1)) with (k+2) by lia. exact A.
Qed.

Lemma moves_odd ss a c k u ds :
  let s := mkSeg false ss a c k u ds in legal s -> moves (actual s) (stepSegs s).
Proof.
  cbv beta iota zeta delta [actual stepSegs legal st_b st_kb st_mrg st_cp1 st_segs st_zl st_ds].
  intros [K B]. destruct ss as [|[z [|[|m]]] ss]; cbn [leftSide];
    (eapply pre_move; [apply strip0|]).
  - show_move. assert (E: zz 0inf = 0inf) by (change (0%sym >> 0%sym >> 0inf = 0inf); now rewrite <- !const_unfold).
    replace (1+c+a) with (1+(c+a)) by lia. rewrite <- E at 1.
    eapply ptrans; [exact (odd_start (k+2*a) (c+a) 0inf _ ltac:(lia) ltac:(lia))|].
    rewrite <- E at 1. replace (k+2*a+2) with (1+(k+2*a+1)) by lia. apply cross2.
  - show_move. replace (c+z+3) with (2+(1+c+z)) by lia.
    replace (k+2*z+3) with (3+(k+2*z)) by lia. apply merge5.
  - change (1 =? 1) with true. show_move. eapply ptrans; [apply merge1 |].
    replace (1+c+z) with (c+z+1) by lia.
    replace (1+(k+2*z+4)) with (3+(2+(k+2*z))) by lia. apply cross5.
  - change (S (S m) =? 1) with false.
    replace (1+c+z) with (1+(c+z)) by lia.
    apply (fromOdd_ok ss a (c+z) (k+2*z) m ds); lia.
Qed.

Definition Safe s := forall n, iterGuards n s = true.
Lemma before s n : iterGuards n s = true -> Safe (iterStep n s) -> Safe s.
Proof.
  revert s. induction n; intros s A H; [exact H|].
  cbn [iterGuards] in A. apply andb_true_iff in A as [A B].
  intros [|i]; [reflexivity|]. cbn [iterGuards]. rewrite A. exact (IHn _ B H i).
Qed.
Definition start := mkSeg true [] 0 3 0 8 [1].

Theorem nonhalt: ~halts tm c0.
Proof.
  apply (multistep_nonhalt tm c0 (actual start) (pev first_hub)).
  apply (progress_nonhalt_cond tm SegState start actual (fun s => legal s /\ Safe s)).
  - intros s [K H]. exists (stepSegs s).
    assert (M : moves (actual s) (stepSegs s)).
    { destruct s as [[|] ss a c k u ds].
      - apply moves_even; [exact K|]. specialize (H 1). cbn [iterGuards] in H.
        now rewrite Bool.andb_true_r in H.
      - apply moves_odd. exact K. }
    destruct M as [R L]. split; [exact R|]. split; [exact L|].
    intro n. specialize (H (S n)). cbn [iterGuards] in H. now apply andb_true_iff in H as [_ H].
  - split; [repeat split; cbn; lia|].
    eapply before; [exact hg28_check|]. exact (safe_seg _ entry).
Qed.
