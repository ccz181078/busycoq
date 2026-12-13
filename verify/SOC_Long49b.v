(* SOC20. A full round inserts 10 before a single 01B> ... <D10 service. *)
From BusyCoq Require Import Individual62 Longitudinal DivModCases.
From BusyCoq Require Helper.
Require Import String List PeanoNat Wf_nat ZifyNat Lia.
Require NArith.
Open Scope list.
Local Unset Lia Cache.

(* Proof outline:
   - Summarize the tape as normal digits followed by a port (Good).
   - Scan the digits with two pending counts. Budget, structure, price
     and phase bounds reduce closure to a contract at the port (Limits).
   - Check the small widths directly, using just two initial parities.
   - At larger widths, peel a bounded prefix before the pure P/Q loops.
     The checker propagates affine increments in both independent inputs;
     coefficients, rather than sampled points, certify every inequality. *)
Module SOC20.
Definition tm := Eval compute in (TM_from_str "1RB0RD_1LC1RE_1LD0LC_0LE0LC_0RA0RF_1RA---").
Notation hR := (B,<[0;1]).
Notation hL := (D,[1;0]).
Notation h := [(hR,hL)].
Notation bp := [1;0].
Notation bq := [0;1;0].
Notation t := [1;0;1;0].
Notation d0 := [0;1;0;1;0].
Notation d1 := [1;1;0;1;0].
Notation a0 := [0;1;0;0;1;0;1;0].
Notation a1 := [1;1;0;0;1;0;1;0].
Notation u0 := ([1;0;0;1;0;1] *> 0inf).
Notation run k := (sideRLs tm (h^^k)).
Notation seg k j := (segRLs tm (h^^k) (h^^j)).
Notation ha := [((A,<[0;1]),hL)].
Notation e0 := [0;0;1;0].
Notation e1 := [0;1;1;0].
Notation xb0 := [0;1;0;0;0;1;0].
Notation xb1 := [1;1;0;0;0;1;0].
Notation xb2 := [0;1;0;0;1;1;0].
Notation xb3 := [1;1;0;0;1;1;0].
Open Scope nat.
Definition start := t^^5 *> a1 *> d1 *> t *> d1 *> d0 *> d1 *> [S1] *> 0inf.
Definition ready r := 0inf {{{ (hL,L) }}} r.

Lemma init: c0 -[tm]->* ready start.
Proof. unfold start, ready. esx. Qed.

Lemma round r r': run 1 (bp *> r) r' -> ready r -[tm]->+ ready r'.
Proof.
  intros H. unfold ready.
  eapply progress_trans; [|exact (sideRLs_1 _ _ _ _ _ H 0inf)]. esx.
Qed.

Ltac small := apply BoundedConfig.segRLs_c_spec with (T:=100); vm_compute; reflexivity.
Lemma by_rounds (Good : side -> Prop):
  Good start ->
  (forall r, Good r -> exists s, run 1 (bp *> r) s /\ Good s) ->
  ~halts tm c0.
Proof.
  intros H K. eapply multistep_nonhalt; [apply init|].
  eapply progress_nonhalt_cond with (P:=Good); [|exact H].
  intros r Hr. destruct (K r Hr) as (s & U & V).
  exists s. split; [apply round|]; assumption.
Qed.

(* n phases, b calls to the right per wrap. *)
Definition gear u v n b (w:nat -> list Sym) :=
  forall i p q j, i<n -> j<n -> i+p=j+q*n ->
    segRLs tm (u^^p) (v^^(q*b)) (w i) (w j).

Lemma gear_one u v n b w :
  (forall i, i<n -> if Nat.eqb (S i) n then segRLs tm u (v^^b) (w i) (w 0)
                     else segRLs tm u [] (w i) (w (S i))) ->
  gear u v n b w.
Proof.
  intros step i p. revert i. induction p; intros i q j H K E.
  - destruct q; [replace i with j by lia; constructor|nia].
  - specialize (step i H). destruct (Nat.eqb_spec (S i) n).
    + destruct q; [nia|]. rewrite Nat.mul_succ_l, Nat.add_comm, lpow_add.
      eapply segRLs_trans; [exact step|]. apply IHp; nia.
    + apply (segRLs_trans step). apply IHp; lia.
Qed.

Definition pair_digit n (w z:nat -> list Sym) i := w (i mod n) ++ z (i/n).
Lemma gear_pair u v r n m b w z :
  gear u v n 1 w -> gear v r m b z ->
  gear u r (n*m) b (pair_digit n w z).
Proof.
  intros W Z i p q j H K E.
  assert (n<>0) by nia.
  pose proof (Nat.div_mod i n ltac:(lia)). pose proof (Nat.div_mod j n ltac:(lia)).
  pose proof (Nat.mod_upper_bound i n ltac:(lia)).
  pose proof (Nat.mod_upper_bound j n ltac:(lia)).
  assert (T:i/n<=j/n+q*m).
  { rewrite <- Nat.div_add by lia. apply Nat.Div0.div_le_mono; nia. }
  eapply segRLs_concat.
  - eapply W with (q:=j/n+q*m-i/n); nia.
  - rewrite Nat.mul_1_r. apply Z; nia.
Qed.

Definition dig i := if Nat.even i then d0 else d1.
Definition relay i := if Nat.even i then a0 else a1.
Definition eb i := if Nat.even i then e0 else e1.
Definition xb i := match i with 0 => xb0 | 1 => xb1 | 2 => xb2 | _ => xb3 end.
Definition base (b:bool) := if b then d0 else bp.
Definition mult (b:bool) := if b then 2 else 1.

Ltac check_gear :=
  apply gear_one; intros i H;
  repeat (destruct i as [|i]; [first [lia|small]|]; try lia).
Lemma gD : gear h h 2 1 dig. Proof. check_gear. Qed.
Lemma gN : gear h h 2 2 relay. Proof. check_gear. Qed.
Lemma gE : gear ha ha 2 1 eb. Proof. check_gear. Qed.
Lemma gX : gear h ha 4 1 xb. Proof. check_gear. Qed.
Lemma gL (b:bool) : gear ha h 1 (mult b) (fun _=>base b).
Proof. destruct b; check_gear. Qed.

Fixpoint Y m b :=
  match m with
  | 0 => fun _ : nat => base b
  | S k => pair_digit 2 eb (Y k b)
  end.
Definition M m b := pair_digit 4 xb (Y m b).
Lemma gY m b : gear ha h (2^m) (mult b) (Y m b).
Proof. induction m; [apply gL|exact (gear_pair _ _ _ _ _ _ _ _ gE IHm)]. Qed.
Lemma gM m b : gear h h (4*2^m) (mult b) (M m b).
Proof. exact (gear_pair _ _ _ _ _ _ _ _ gX (gY m b)). Qed.

(* An arbitrary left context is available in sideRL.  Choose one that
   halts after the return, never reading beyond the fixed 10. *)
Local Close Scope nat_scope.
Definition testL := 0inf <* <[0;0;0;0;0;1;0;1;0;1;1;1].
Definition testEnd (r:side) := (0inf <* <[0;1;0;1;0;1;1;0;0;1;1;0]) {{F}}> [1;0] *> r.
Open Scope nat.
Lemma observe r : testL {{{(hL,L)}}} r -[tm]->* testEnd r.
Proof. unfold testL, testEnd. esx. Qed.

Lemma unique_end x y z : x -[tm]->* y -> x -[tm]->* z ->
  halted tm y -> halted tm z -> y=z.
Proof.
  intros H. induction H; intros J T U; inversion J; subst; auto;
    try solve [exfalso; eapply halted_no_step; [exact T|eassumption] |
               exfalso; eapply halted_no_step; [exact U|eassumption]].
  deterministic. auto.
Qed.
Lemma unique_one x y z : run 1 x y -> run 1 x z -> y=z.
Proof.
  intros H K.
  assert (testEnd y = testEnd z).
  { eapply unique_end.
    - eapply progress_evstep. eapply progress_evstep_trans;
        [exact (sideRLs_1 _ _ _ _ _ H testL)|apply observe].
    - eapply progress_evstep. eapply progress_evstep_trans;
        [exact (sideRLs_1 _ _ _ _ _ K testL)|apply observe].
    - reflexivity.
    - reflexivity. }
  now injection H0.
Qed.

Notation lift := segRLs_sideRLs_concat.
Lemma chain {k j x y z} : run k x y -> run j y z -> run (k+j) x z.
Proof. apply sideRLs_trans_add. Qed.
Lemma cancel {p r x y} : run 1 r x -> run (1+p) r y -> run p x y.
Proof.
  intros H K. rewrite lpow_add in K.
  destruct (sideRLs_split K) as (w & I & J).
  now rewrite (unique_one _ _ _ H I).
Qed.
Lemma skip_zero p r y : run (1+p) (S0 >> r) y -> run p (S1 >> r) y.
Proof. apply cancel. econstructor; [intro; esx|constructor]. Qed.

Lemma turns u v n b w i p : gear u v n b w -> i<n ->
  segRLs tm (u^^p) (v^^((i+p)/n*b)) (w i) (w ((i+p) mod n)).
Proof.
  intros G H. apply G; [lia|apply Nat.mod_upper_bound; lia|].
  pose proof (Nat.div_mod (i+p) n ltac:(lia)). lia.
Qed.

Lemma twice k : seg k (k*2) t t.
Proof. induction k; [constructor|]. rewrite Nat.mul_succ_l, Nat.add_comm.
  eapply segRLs_trans_add with (n1:=1) (n1':=2) (w3:=t); [small|assumption].
Qed.
Lemma digit k : seg k (k/2) d0 (dig (k mod 2)).
Proof.
  pose proof (turns _ _ _ _ _ 0 k gD ltac:(lia)) as L.
  rewrite Nat.mul_1_r in L. exact L.
Qed.
Lemma middle k : seg k (k/2*2) a0 (relay (k mod 2)).
Proof. exact (turns _ _ _ _ _ 0 k gN ltac:(lia)). Qed.
Lemma first1 k : seg (1+k) (1+k*2) [1;0;1;1]%sym t.
Proof. eapply segRLs_trans_add with (w3:=t); [small|apply twice]. Qed.
Lemma put0 : seg 1 2 (bp++d0) (d0++bp).
Proof. small. Qed.
Lemma puta : seg 1 2 (bp++a0) (a0++bp).
Proof. small. Qed.
Lemma putb : seg 1 0 (bp++a1) (t++t++bp).
Proof. small. Qed.
Lemma take1 : seg 2 0 (bq++d1) (d0++bq).
Proof. small. Qed.
Lemma takeb : seg 4 0 (bq++a1) (d0++t++bp).
Proof. small. Qed.

Lemma takea : seg 2 2 (bq++a0) (xb0++bp++bp).
Proof. small. Qed.
Notation insP k x := (run k (bp *> x)).
Notation insQ k x := (run k (bq *> x)).
(* Direct forms for the pure-end calculation. *)
Lemma PT k x y : insP (k*2) x y -> insP k (t *> x) (t *> y).
Proof. intro H. exact (lift (twice k) H). Qed.

Lemma P1 k x y : insQ (1+k*2) x y -> insP (1+k) (d1 *> x) (t *> y).
Proof. intro H. exact (lift (first1 k) H). Qed.

Lemma P0 k x y z : run 2 x y -> insP (k/2) y z ->
  insP (1+k) (d0 *> x) (dig (k mod 2) *> z).
Proof. intros H K. exact (chain (lift put0 H) (lift (digit k) K)). Qed.

Lemma Q1 k x y : insQ (k/2) x y -> insQ (2+k) (d1 *> x) (dig (k mod 2) *> y).
Proof. intro H. exact (chain (lift take1 (sideRLseq_O tm x)) (lift (digit k) H)). Qed.

Lemma Q0 k x y : run (k/2*2) x y -> insQ k (d0 *> x) (relay (k mod 2) *> y).
Proof. intro H. exact (lift (middle k) H). Qed.

Local Close Scope nat_scope.
Notation x3 := ([1] *> 0inf).
Notation x4 := ([0;1;0;1] *> 0inf).
Notation x5 := ([1;1;0;1] *> 0inf).
Open Scope nat.

Ltac edge :=
  eapply sideRLs_c_spec with (T:=200);
  [vm_compute; reflexivity|st; reflexivity].

Fixpoint cap i :=
  match i with O => u0 | S j => bp *> d0 *> d0 *> cap j end.
Lemma cap_inc i : run 1 (cap i) (d0 *> cap i).
Proof.
  induction i as [|i IH].
  - cbn [cap]. edge.
  - exact (lift put0 (lift (digit 2) IH)).
Qed.

(* A at level 0 starts at 3, R_i at level i+1 starts at 1. *)
Inductive Num : nat -> nat -> side -> Prop :=
| NA3 : Num 0 3 x3
| NA4 : Num 0 4 x4
| NA5 : Num 0 5 x5
| NU i : Num (S i) 1 (cap i)
| NE i n x : Num i n x -> Num i (n*2) (d0 *> x)
| NO i n x : Num i n x -> Num i (1+n*2) (d1 *> x).

Lemma num_one i n x : Num i n x -> exists y, run 1 x y /\ Num i (1+n) y.
Proof.
  intro H. induction H.
  - exists x4. split; [edge|constructor].
  - exists x5. split; [edge|constructor].
  - exists (d0 *> x3). split; [edge|exact (NE _ _ _ NA3)].
  - exists (d0 *> cap i). split; [apply cap_inc|exact (NE _ _ _ (NU i))].
  - exists (d1 *> x). split; [exact (lift (digit 1) (sideRLseq_O tm x))|now apply NO].
  - destruct IHNum as (y & K & V).
    exists (d0 *> y). split; [|exact (NE _ _ _ V)].
    eapply lift; [|exact K]. small.
Qed.
Lemma num_add i n x k : Num i n x -> exists y, run k x y /\ Num i (k+n) y.
Proof.
  intro H. induction k.
  - exists x. split; [constructor|assumption].
  - destruct IHk as (u & I & J), (num_one _ _ _ J) as (v & K & M).
    exists v. split; [eapply sideRLs_trans_S; eassumption|exact M].
Qed.

Definition last3 i := match i with O => x3 | S j => d1 *> cap j end.
Definition last4 i := match i with O => x4 | S j => d0 *> d0 *> cap j end.
Definition last5 i := match i with O => x5 | S j => d1 *> d0 *> cap j end.

(* At a pure end only 1..5 need inspection; the other values have a
   leading binary digit, determined even when Num has several levels. *)
Definition bottom i n (x:side) :=
  match n with
  | O => False
  | 1 => match i with O => False | S j => x = cap j end
  | 2 => match i with O => False | S j => x = d0 *> cap j end
  | 3 => x = last3 i
  | 4 => x = last4 i
  | 5 => x = last5 i
  | _ => True
  end.
Lemma below6 i n x : Num i n x -> bottom i n x.
Proof.
  intro H. induction H; try reflexivity;
    destruct n as [|[|[|n]]], i; cbn in *; subst; auto; contradiction.
Qed.
Lemma even_tail i m x : 3<=m -> Num i (m*2) x ->
  exists u, x=d0 *> u /\ Num i m u.
Proof.
  intros H N. inversion N; subst; try lia.
  eexists. split; [reflexivity|]. replace m with n by lia. assumption.
Qed.
Lemma odd_tail i m x : 3<=m -> Num i (1+m*2) x ->
  exists u, x=d1 *> u /\ Num i m u.
Proof.
  intros H N. inversion N; subst; try lia.
  eexists. split; [reflexivity|]. replace m with n by lia. assumption.
Qed.

Lemma last3_num i : Num i 3 (last3 i).
Proof. destruct i; [exact NA3|exact (NO _ _ _ (NU i))]. Qed.
Lemma last4_num i : Num i 4 (last4 i).
Proof. destruct i; [exact NA4|exact (NE _ _ _ (NE _ _ _ (NU i)))]. Qed.
Lemma Bcap i : bp *> cap i = t *> last4 i.
Proof. destruct i; reflexivity. Qed.
Lemma Ccap i : bq *> cap i = d0 *> last4 i.
Proof. destruct i; reflexivity. Qed.

(* Two exceptional services.  Keep the intermediate tape of Omega local. *)
Local Close Scope nat_scope.
Notation head110 := [1;1;0].
Notation head100 := [1;0;0].
Notation head0100 := [0;1;0;0].
Notation hr k := (sideRLs tm (ha^^k)).
Inductive Aux : bool -> side -> side -> Prop :=
| Gamma x y : run 1 (head110 *> x) (0 >> y) -> Aux false x (0 >> y)
| Omega x y z : run 1 (head110 *> x) (0 >> y) -> run 1 y z -> Aux true x z.
Open Scope nat.
Lemma leadE : seg 1 0 (head110++e0) (bq++e1).
Proof. small. Qed.
Lemma leadI : seg 1 1 head100 bq.
Proof. small. Qed.
Lemma leadH : segRLs tm ha h head0100 e0.
Proof. small. Qed.
Lemma aux_zero s x y : Aux s x y ->
  exists z, Aux s (e0 *> x) z /\ hr 1 z (e0 *> y).
Proof.
  intros U. destruct U as [x y H|x y z H K].
  - eexists. split.
    + exact (Gamma _ _ (lift leadE (sideRLseq_O tm x))).
    + exact (lift leadH H).
  - eexists. split.
    + exact (Omega _ _ _ (lift leadE (sideRLseq_O tm x)) (lift leadI H)).
    + exact (lift leadH K).
Qed.

Lemma Ezero k : segRLs tm (ha^^(k*2)) (ha^^k) e0 e0.
Proof. rewrite lpow_mul. apply segRLs_wall''. small. Qed.
Lemma aux_zeros s k x y : Aux s x y ->
  exists z, Aux s (e0^^k *> x) z /\ hr (2^k-1) z (e0^^k *> y).
Proof.
  intros H. induction k as [|k [u [K W]]].
  - exists y. split; [assumption|constructor].
  - destruct (aux_zero _ _ _ K) as (z & H1 & H2).
    exists z. split; [exact H1|].
    replace (2^S k-1) with (1+(2^k-1)*2) by
      (pose proof (Nat.pow_nonzero 2 k); cbn [Nat.pow]; lia).
    exact (sideRLs_trans_add _ _ _ _ _ _ _ H2 (lift (Ezero _) W)).
Qed.

Lemma Xzero k : segRLs tm (h^^(k*4)) (ha^^k) xb0 xb0.
Proof. rewrite lpow_mul. apply segRLs_wall''. small. Qed.
Lemma EXzero m k : segRLs tm (h^^(k*2^m*4)) (ha^^k) (xb0++e0^^m) (xb0++e0^^m).
Proof.
  eapply segRLs_concat; [apply Xzero|].
  induction m; [rewrite Nat.pow_0_r, Nat.mul_1_r; apply segRLs_nil|].
  replace (k*2^S m) with (k*2^m*2) by (cbn [Nat.pow]; nia).
  exact (segRLs_concat (Ezero _) IHm).
Qed.

(* Each endpoint uses only a fixed segment computation. *)
Definition OpenAux s k x y := exists z, Aux s x z /\ hr k z y.

Lemma omega_base (b:bool) x y : run (3+Nat.b2n b) x y ->
  OpenAux true 0 (base b *> x) (base b *> bp *> y).
Proof.
  destruct b; intro H.
  - change (run (2+2) x y) in H. rewrite lpow_add in H.
    destruct (sideRLs_split H) as (z & I & J).
    eexists. split; [|constructor].
    exact (Omega _ _ _ (lift (ltac:(small) : seg 1 2 (head110++d0) (bq++d0)) I)
                         (lift put0 J)).
  - change (run (1+2) x y) in H. rewrite lpow_add in H.
    destruct (sideRLs_split H) as (z & I & J).
    eexists. split; [|constructor].
    exact (Omega _ _ _ (lift (ltac:(small) : seg 1 1 d1 d0) I)
                         (lift (twice 1) J)).
Qed.
Lemma gamma_base x y : run 1 x y -> OpenAux false 0 (bp *> x) (d0 *> y).
Proof.
  intro H. exists (d0 *> y). split; [|constructor].
  exact (Gamma _ _ (lift (ltac:(small):seg 1 1 d1 d0) H)).
Qed.
Lemma gamma_extra x y : run 4 x y ->
  OpenAux false 1 (d0 *> x) (e0 *> bp *> bp *> y).
Proof.
  intro H. change (run (2+2) x y) in H. rewrite lpow_add in H.
  destruct (sideRLs_split H) as (z & I & J).
  exists (bq *> d0 *> z). split.
  - exact (Gamma _ _ (lift (ltac:(small):seg 1 2 (head110++d0) (bq++d0)) I)).
  - exact (lift (ltac:(small):segRLs tm ha (h^^2) (bq++d0) (e0++t)) J).
Qed.

Lemma omega_one x y : hr 1 x y -> OpenAux true 1 (e1 *> x) (d0 *> S1 >> y).
Proof.
  intro H. exists (bq *> S1 >> bp *> y). split.
  - exact (Omega _ _ _
      (lift (ltac:(small):segRLs tm h ha (head110++e1) (bq++e0)) H)
      (lift (ltac:(small):seg 1 0 (bp++e0) (bq++S1::bp)) (sideRLseq_O tm y))).
  - exact (lift (ltac:(small):segRLs tm ha [] (bq++S1::bp) (d0++[S1])) (sideRLseq_O tm y)).
Qed.
Lemma gamma_one x y : hr 1 x y -> OpenAux false 3 (e1 *> x) (e0 *> bp *> S0 >> y).
Proof.
  intro H. exists (bq *> e0 *> y). split.
  - exact (Gamma _ _ (lift (ltac:(small):segRLs tm h ha (head110++e1) (bq++e0)) H)).
  - exact (lift (ltac:(small):segRLs tm (ha^^3) [] (bq++e0) (e0++bp++[S0])) (sideRLseq_O tm y)).
Qed.

(* An insertion followed by X2 is exactly a suspended Aux. *)
Local Close Scope nat_scope.
Notation cc := [0;1;0;0;1;0].
Notation bx := [1;0;0;1;0;0].
Notation uc := [0;0;0;1;0].
Notation vc := [0;0;1;1;0].
Notation s11 := [1;0;1;1].
Notation z11 := [0;1;0;1;1].
Open Scope nat.
Lemma through_C : seg 2 1 (cc++[S0]) xb0.
Proof. small. Qed.
Lemma through_B : seg 1 1 bx cc.
Proof. small. Qed.
Definition mask2 (s:bool) := if s then bp else bq.
Lemma enter_aux s x y : Aux s x y ->
  run (2+Nat.b2n s) (mask2 s *> xb2 *> x) (xb0 *> y).
Proof.
  intros U. destruct U as [x y H|x y z H K].
  - exact (lift through_C H).
  - exact (chain (lift through_B H) (lift through_C K)).
Qed.

Lemma aux_run s m k x y : OpenAux s k x y ->
  run (2+Nat.b2n s+(2^m-1)*4+k*2^m*4)
    (mask2 s *> xb2 *> e0^^m *> x) (xb0 *> e0^^m *> y).
Proof.
  intros (u & H & I).
  destruct (aux_zeros _ m _ _ H) as (z & K & L).
  exact (chain (chain (enter_aux _ _ _ K) (lift (Xzero _) L))
               (lift (EXzero _ _) I)).
Qed.

(* A recipe consumes the current budget and forwards a possibly changed
   insertion to the rest of the tape. The ordinary calls q precede it. *)
Inductive Mode := P | Qm | Plain.
Definition mask (s:Mode) := match s with P => bp | Qm => bq | Plain => [] end.
Inductive Shape := Twice | Digit | Relay | Box (m:nat) (b:bool).
Definition radix l :=
  match l with Twice => 1 | Box m _ => 4*2^m | _ => 2 end.
Definition output l :=
  match l with Digit => 1 | Box _ b => mult b | _ => 2 end.
Definition encode l :=
  match l with Twice => fun _ : nat => t | Digit => dig | Relay => relay | Box m b => M m b end.
Lemma normal l : gear h h (radix l) (output l) (encode l).
Proof. destruct l; [cbn [radix output encode]; check_gear|apply gD|apply gN|apply gM]. Qed.

Inductive Code :=
| Done (s:Mode)
| Pay (n:nat) (c:Code)
| Extra (c:Code)
| Emit (l:Shape) (c:Code)
| Short (c:Code).

Fixpoint acts c (p:nat) (x z:side) : Prop :=
  match c with
  | Done s => run p (mask s *> x) z
  | Pay n u => exists k, p=n+k /\ acts u k x z
  | Extra u => acts u (1+p) x z
  | Emit l u => exists y, z=encode l (p mod radix l) *> y /\ acts u (p/radix l*output l) x y
  | Short u => exists k y, p=1+k /\ z=t *> y /\ acts u (1+k*2) x y
  end.
Definition Real (w:list Sym) q c :=
  forall p x y z, run q x y -> acts c p y z -> run p (w *> x) z.

Lemma done s : Real (mask s) 0 (Done s).
Proof. intros p x y z H K. inversion H; subst. exact K. Qed.
Lemma emit l w q c : Real w q c -> Real (encode l 0 ++ w) q (Emit l c).
Proof.
  intros U p x y z H (r & -> & K). rewrite Str_app_assoc.
  exact (lift (turns _ _ _ _ _ 0 p (normal l) ltac:(destruct l;cbn;lia)) (U _ _ _ _ H K)).
Qed.
Lemma short w q c : Real w q c -> Real (s11++w) q (Short c).
Proof.
  intros U p x y z H (k & r & -> & -> & K).
  exact (lift (first1 k) (U _ _ _ _ H K)).
Qed.
Lemma extra w q c : Real (S0::w) q c -> Real (S1::w) q (Extra c).
Proof. intros U p x y z H K. exact (skip_zero p _ _ (U _ _ _ _ H K)). Qed.

Lemma pay {w v a b c n} : seg n a w v -> Real v b c -> Real w (a+b) (Pay n c).
Proof.
  intros F G p x y z H (k & -> & K). rewrite lpow_add in H.
  destruct (sideRLs_split H) as (r & R & L).
  exact (chain (lift F R) (G _ _ _ _ L K)).
Qed.
Lemma pay0 {w v b c n} : seg n 0 w v -> Real v b c -> Real w b (Pay n c).
Proof. apply (@pay w v 0 b c n). Qed.

Lemma Y0 m b v : Y (S m) b (v*2) = e0 ++ Y m b v.
Proof.
  cbn [Y]. unfold pair_digit.
  rewrite Nat.Div0.mod_mul, Nat.div_mul by lia. reflexivity.
Qed.
Lemma Y1 m b v : Y (S m) b (1+v*2) = e1 ++ Y m b v.
Proof.
  cbn [Y]. unfold pair_digit.
  rewrite Nat.Div0.mod_add, Nat.div_add by lia. reflexivity.
Qed.
Lemma Ynil m b : Y m b 0 = e0^^m ++ base b.
Proof. induction m; [reflexivity|]. change (Y (S m) b 0) with (Y (S m) b (0*2)). now rewrite Y0, IHm. Qed.
Lemma Mnil m b : M m b 0 = xb0 ++ e0^^m ++ base b.
Proof. unfold M, pair_digit. rewrite Nat.Div0.div_0_l, Ynil by lia. reflexivity. Qed.
Lemma Ysplit m b v k :
  Y (k+S m) b ((1+v*2)*2^k) = e0^^k ++ e1 ++ Y m b v.
Proof.
  induction k; [rewrite Nat.pow_0_r, Nat.mul_1_r; apply Y1|].
  replace ((1+v*2)*2^S k) with ((1+v*2)*2^k*2) by (cbn [Nat.pow]; nia).
  rewrite Nat.add_succ_l, Y0, IHk. reflexivity.
Qed.

Lemma Ycarry m b v x y : v<2^m ->
  run ((1+v)/2^m*mult b) x y ->
  hr 1 (Y m b v *> x) (Y m b ((1+v) mod 2^m) *> y).
Proof.
  intros H K. rewrite (Nat.add_comm 1 v) in *.
  exact (lift (turns _ _ _ _ _ v 1 (gY m b) H) K).
Qed.

Definition delay (s:bool) m k := 2+Nat.b2n s+(2^m-1)*4+k*2^m*4.
Definition src s m b v := mask2 s ++ xb2 ++ Y m b v.
Lemma resume s k n (v w:list Sym) q a c :
  (forall x y, run a x y -> OpenAux s n (w *> x) (v *> y)) ->
  Real (xb0 ++ e0^^k ++ v) q c ->
  Real (mask2 s ++ xb2 ++ e0^^k ++ w) (a+q) (Pay (delay s k n) c).
Proof.
  intros F G p x y z H (i & -> & K). rewrite lpow_add in H.
  destruct (sideRLs_split H) as (r & R & L).
  specialize (G _ _ _ _ L K). rewrite !Str_app_assoc in G. repeat rewrite Str_app_assoc.
  exact (chain (aux_run _ _ _ _ _ (F _ _ R)) G).
Qed.
Lemma omega_nil m b :
  Real (src true m b 0) (3+Nat.b2n b)
       (Pay (delay true m 0) (Emit (Box m b) (Done P))).
Proof.
  unfold src. rewrite Ynil.
  pose proof (emit (Box m b) _ _ _ (done P)) as F.
  cbn [encode mask] in F. rewrite Mnil, <- !app_assoc in F.
  pose proof (resume true m 0 (base b++bp) (base b) 0 (3+Nat.b2n b) _ ltac:(intros; rewrite Str_app_assoc; apply omega_base; assumption) F) as K.
  now rewrite Nat.add_0_r in K.
Qed.
Lemma gamma_nil m :
  Real (src false m false 0) 1 (Pay (delay false m 0) (Emit (Box m true) (Done Plain))).
Proof.
  unfold src. rewrite Ynil.
  pose proof (emit (Box m true) _ _ _ (done Plain)) as F.
  cbn [encode mask] in F. rewrite app_nil_r, Mnil in F.
  exact (resume false m 0 d0 bp _ _ _ gamma_base F).
Qed.
Lemma gamma_more m :
  Real (src false m true 0) 4 (Pay (delay false m 1) (Emit (Box (S m) false) (Done P))).
Proof.
  unfold src. rewrite Ynil.
  pose proof (emit (Box (S m) false) _ _ _ (done P)) as F.
  cbn [encode mask] in F. rewrite Mnil in F. change (e0^^(S m)) with (e0 ++ e0^^m) in F. rewrite <- lpow_shift, <- !app_assoc in F.
  exact (resume false m 1 (e0++bp++bp) d0 _ _ _ gamma_extra F).
Qed.

Definition push m v := (1+v) mod 2^m.
Definition carry m b v := (1+v)/2^m*mult b.
Definition special (s:bool) k c :=
  if s then Pay (delay true k 1) (Emit (Box k true) (Extra c))
  else Pay (delay false k 3) (Emit (Box (S k) false) c).

Lemma nonzero s k m b v q c : v<2^m ->
  Real (S0::Y m b (push m v)) q c ->
  Real (src s (k+S m) b ((1+v*2)*2^k)) (carry m b v+q) (special s k c).
Proof.
  intros H T. unfold src. rewrite Ysplit. destruct s.
  - apply (resume true k 1 (d0++S1::Y m b (push m v))).
    + intros x y K. apply omega_one. exact (Ycarry _ _ _ _ _ H K).
    + pose proof (emit (Box k true) _ _ _ (extra _ _ _ T)) as U.
      cbn [encode] in U. now rewrite Mnil, <- !app_assoc in U.
  - apply (resume false k 3 (e0++bp++S0::Y m b (push m v))).
    + intros x y K. apply gamma_one. exact (Ycarry _ _ _ _ _ H K).
    + pose proof (emit (Box (S k) false) _ _ _ T) as U.
      cbn [encode] in U. rewrite Mnil in U.
      change (e0^^(S k)) with (e0 ++ e0^^k) in U.
      now rewrite <- lpow_shift, <- !app_assoc in U.
Qed.

(* The parser has five states.  Induction over the same derivation can
   be used for both the service equations and the bounds on the budget. *)
Inductive Stage := Lead | Low | High | Mid (s:bool).
Definition pref st :=
  match st with Lead => [S0] | Low => uc | High => vc | Mid s => mask2 s ++ xb2 end.
Definition bare (b:bool) := if b then Pay 1 (Emit Twice (Done P)) else Done Qm.
Definition last_low (b:bool) := Pay 2 (Emit (if b then Relay else Digit) (Done P)).
Definition last_mid (s b:bool) m :=
  if s then Pay (delay true m 0) (Emit (Box m b) (Done P))
  else if b then Pay (delay false m 1) (Emit (Box (S m) false) (Done P))
  else Pay (delay false m 0) (Emit (Box m true) (Done Plain)).
Definition last_out (s b:bool) :=
  if s then 3+Nat.b2n b else if b then 4 else 1.

Inductive Parse (b:bool) : Stage -> nat -> nat -> nat -> Code -> Prop :=
| Zbase : Parse b Lead 0 0 0 (bare b)
| Zleft m v q c : Parse b Low m v q c -> Parse b Lead (S m) (v*2) q c
| Zright m v q c : Parse b High m v q c -> Parse b Lead (S m) (1+v*2) q c
| Vstep m v q c : Parse b Lead m v q c -> Parse b High m v q (Pay 1 (Short c))
| Ubase : Parse b Low 0 0 2 (last_low b)
| Uleft m v q c : Parse b Lead m v q c ->
    Parse b Low (S m) (v*2) q (Pay 4 (Emit Relay (Extra c)))
| Uright m v q c : Parse b (Mid true) m v q c ->
    Parse b Low (S m) (1+v*2) q (Pay 1 c)
| Mbase s m : Parse b (Mid s) m 0 (last_out s b) (last_mid s b m)
| Mstep s k m v q c : v<2^m -> Parse b Lead m (push m v) q c ->
    Parse b (Mid s) (k+S m) ((1+v*2)*2^k) (carry m b v+q) (special s k c).

Lemma parse_sound b st m v q c : Parse b st m v q c ->
  Real (pref st ++ Y m b v) q c.
Proof.
  intros U. induction U.
  - destruct b; [|exact (done Qm)].
    refine (pay0 _ (emit Twice _ _ _ (done P))). small.
  - rewrite Y0. exact IHU.
  - rewrite Y1. exact IHU.
  - refine (pay0 _ (short _ _ _ IHU)).
    change (seg 1 0 (vc++Y m b v) ((s11++[S0])++Y m b v)).
    eapply segRLs_concat; [|constructor]. small.
  - destruct b; [refine (@pay _ _ 2 0 _ _ _ (emit Relay _ _ _ (done P)))|
                 refine (@pay _ _ 2 0 _ _ _ (emit Digit _ _ _ (done P)))]; small.
  - rewrite Y0. refine (pay0 _ (emit Relay _ _ _ (extra _ _ _ IHU))).
    change (seg 4 0 ((uc++e0)++Y m b v) ((a0++[S1])++Y m b v)).
    eapply segRLs_concat; [|constructor]. small.
  - rewrite Y1. refine (pay0 _ IHU).
    change (seg 1 0 ((uc++e1)++Y m b v) ((bp++xb2)++Y m b v)).
    eapply segRLs_concat; [|constructor]. small.
  - destruct s; [apply omega_nil|]. destruct b; [apply gamma_more|apply gamma_nil].
  - destruct s; [exact (nonzero true k _ _ _ _ _ H IHU)|exact (nonzero false k _ _ _ _ _ H IHU)].
Qed.

Lemma split_high m v : 0<v<2^m ->
  exists k n u, m=k+S n /\ v=(1+u*2)*2^k /\ u<2^n.
Proof.
  revert v. induction m; intros v H; cbn [Nat.pow] in H; [lia|].
  destruct (mod2 v); subst v.
  - destruct (IHm a ltac:(lia)) as (k & n & u & E & G & L).
    exists (S k),n,u. cbn [Nat.pow]. repeat split; nia.
  - exists 0,m,a. cbn [Nat.pow]. repeat split; lia.
Qed.

Lemma parse_total b m st v : v<2^m -> exists q c, Parse b st m v q c.
Proof.
  revert st v. induction m as [m H0] using lt_wf_ind. intros st v H.
  assert (Z : exists q c, Parse b Lead m v q c).
  { destruct m as [|m].
    - replace v with 0 by (cbn in H;lia). do 2 eexists. constructor.
    - cbn [Nat.pow] in H. destruct (mod2 v); subst v.
      + destruct (H0 m ltac:(lia) Low a ltac:(lia)) as (q & c & K).
        eauto using Zleft.
      + destruct (H0 m ltac:(lia) High a ltac:(lia)) as (q & c & K).
        eauto using Zright. }
  destruct st as [| | |s]; [exact Z| |destruct Z as (q & c & K); eauto using Vstep|].
  - destruct m as [|m].
    + replace v with 0 by (cbn in H;lia). do 2 eexists. constructor.
    + cbn [Nat.pow] in H. destruct (mod2 v); subst v.
      * destruct (H0 m ltac:(lia) Lead a ltac:(lia)) as (q & c & K).
        eauto using Uleft.
      * destruct (H0 m ltac:(lia) (Mid true) a ltac:(lia)) as (q & c & K).
        eauto using Uright.
  - destruct (Nat.eq_dec v 0) as [E|E]; [subst; do 2 eexists; apply Mbase|].
    destruct (split_high m v ltac:(lia)) as (k & n & u & -> & -> & T).
    destruct (H0 n ltac:(lia) Lead (push n u) ltac:(apply Nat.mod_upper_bound;lia))
      as (q & c & K). do 2 eexists. eapply Mstep; eassumption.
Qed.

Definition entry s i :=
  match i with 0 => Lead | 1 => Low | 2 => Mid s | _ => High end.
Definition front (s:bool) i c :=
  match i with
  | 0 => if s then Pay 3 (Emit Relay (Extra c)) else Pay 6 (Emit (Box 0 false) c)
  | 2 => c
  | _ => if s then Short c else Pay 2 (Emit Digit c)
  end.

Lemma enter_short (s:bool) w q c : Real w q c ->
  Real ((if s then s11 else z11) ++ w) q (front s 1 c).
Proof.
  intro U. destruct s; [apply short; assumption|].
  refine (pay0 _ (emit Digit _ _ _ U)).
  eapply segRLs_concat; [|constructor]. small.
Qed.
Lemma enter_box s i b m v q c : i<4 -> Parse b (entry s i) m v q c ->
  Real (mask2 s ++ xb i ++ Y m b v) q (front s i c).
Proof.
  intros H K. apply parse_sound in K. destruct i as [|[|[|i]]].
  - destruct s.
    + refine (pay0 _ (emit Relay _ _ _ (extra _ _ _ K))).
      change (seg 3 0 ((bp++xb0)++Y m b v) ((a0++[S1])++Y m b v)).
      eapply segRLs_concat; [|constructor]. small.
    + refine (pay0 _ (emit (Box 0 false) _ _ _ K)).
      change (seg 6 0 ((bq++xb0)++Y m b v) ((xb0++bp++[S0])++Y m b v)).
      eapply segRLs_concat; [|constructor]. small.
  - destruct s; [exact (enter_short true _ _ _ K)|exact (enter_short false _ _ _ K)].
  - destruct s; exact K.
  - destruct s; [exact (enter_short true _ _ _ K)|exact (enter_short false _ _ _ K)].
Qed.

Inductive Rule : bool -> Shape -> nat -> nat -> Code -> Prop :=
| RPT : Rule true Twice 0 0 (Emit Twice (Done P))
| RQT : Rule false Twice 0 0 (Emit Digit (Done P))
| RPD0 : Rule true Digit 0 2 (Pay 1 (Emit Digit (Done P)))
| RPD1 : Rule true Digit 1 0 (Short (Done Qm))
| RQD0 : Rule false Digit 0 0 (Emit Relay (Done Plain))
| RQD1 : Rule false Digit 1 0 (Pay 2 (Emit Digit (Done Qm)))
| RPN0 : Rule true Relay 0 2 (Pay 1 (Emit Relay (Done P)))
| RPN1 : Rule true Relay 1 0 (Pay 1 (Emit Twice (Emit Twice (Done P))))
| RQN0 : Rule false Relay 0 2 (Pay 2 (Emit (Box 0 false) (Done P)))
| RQN1 : Rule false Relay 1 0 (Pay 4 (Emit Digit (Emit Twice (Done P))))
| RM s m b i q c :
    Parse b (entry s (i mod 4)) m (i/4) q c ->
    Rule s (Box m b) i q (front s (i mod 4) c).

Theorem rule_sound s l i q c : Rule s l i q c ->
  Real (mask2 s ++ encode l i) q c.
Proof.
  intro U. destruct U.
  - exact (emit Twice _ _ _ (done P)).
  - exact (emit Digit _ _ _ (done P)).
  - exact (pay put0 (emit Digit _ _ _ (done P))).
  - exact (short _ _ _ (done Qm)).
  - exact (emit Relay _ _ _ (done Plain)).
  - exact (pay take1 (emit Digit _ _ _ (done Qm))).
  - exact (pay puta (emit Relay _ _ _ (done P))).
  - exact (pay putb (emit Twice _ _ _ (emit Twice _ _ _ (done P)))).
  - exact (pay takea (emit (Box 0 false) _ _ _ (done P))).
  - exact (pay takeb (emit Digit _ _ _ (emit Twice _ _ _ (done P)))).
  - apply enter_box; [lia|assumption].
Qed.

Theorem rule_total s l i : i<radix l -> exists q c, Rule s l i q c.
Proof.
  destruct l; cbn [radix]; intro H.
  - destruct s, i; try lia; do 2 eexists; constructor.
  - destruct s, i as [|[|i]]; try lia; do 2 eexists; constructor.
  - destruct s, i as [|[|i]]; try lia; do 2 eexists; constructor.
  - destruct (parse_total b m (entry s (i mod 4)) (i/4) ltac:(lia)) as (q & c & K).
    do 2 eexists. exact (RM s m b i q c K).
Qed.

Module Import Budget.
Definition flag s := match s with Qm => 1 | _ => 0 end.
Definition reserve l n :=
  match l with
  | Twice => (1+n)/2
  | Digit => 1+n*2
  | Relay => 1+n
  | Box m b => 4*2^m-1 + (if b then 2*2^m else 4*2^m)*n
  end.

Fixpoint owed c :=
  match c with
  | Done s => flag s
  | Pay n u => n+owed u
  | Extra u => owed u-1
  | Short u => (2+owed u)/2
  | Emit l u => reserve l (owed u)
  end.

Definition bound st n :=
  match st with
  | Lead => 2*n-1
  | Low | High => 4*n-1
  | Mid true => 8*n-2
  | Mid false => 16*n-3
  end.

Lemma box_bound b st m v q c : Parse b st m v q c ->
  owed c <= bound st (2^m).
Proof.
  intro U. induction U; cbn [owed bound reserve] in *.
  - destruct b; cbn; lia.
  - rewrite Nat.pow_succ_r'; lia.
  - rewrite Nat.pow_succ_r'; lia.
  - pose proof (Nat.pow_nonzero 2 m). lia.
  - destruct b; cbn; lia.
  - pose proof (Nat.pow_nonzero 2 m). rewrite Nat.pow_succ_r'. lia.
  - pose proof (Nat.pow_nonzero 2 m). rewrite Nat.pow_succ_r'. lia.
  - pose proof (Nat.pow_nonzero 2 m).
    destruct s,b; cbn [bound last_mid delay owed reserve flag Nat.b2n];
      unfold delay; cbn [Nat.b2n]; rewrite ?Nat.pow_succ_r'; nia.
  - pose proof (Nat.pow_nonzero 2 k).
    rewrite Nat.pow_add_r, Nat.pow_succ_r'.
    destruct s; cbn [bound special delay owed reserve Nat.b2n];
      unfold delay; cbn [Nat.b2n]; rewrite ?Nat.pow_succ_r'; nia.
Qed.

Definition need (s:bool) l i :=
  match l with
  | Twice => if s then 0 else 1
  | Box m _ => if s then
      if Nat.even i then 8*2^m-2 else 2*2^m
    else 16*2^m-3
  | _ => if s then (if Nat.even i then 2 else 1)
         else (match l,i with Digit,0 => 1 | _,_ => 5 end)
  end.
Lemma rule_bound s l i q c : Rule s l i q c -> owed c <= need s l i.
Proof.
  intro R. destruct R; try solve [reflexivity | cbn; lia].
  apply box_bound in H. pose proof (Nat.pow_nonzero 2 m).
  assert (E:Nat.even i = Nat.even (i mod 4)).
  { replace i with (i mod 4 + i/4*4) at 1 by lia.
    rewrite Nat.even_add, Nat.even_mul. destruct (Nat.even (i mod 4)), (Nat.even (i/4)); reflexivity. }
  cbn [need]. rewrite E. assert (i mod 4<4) by lia.
  destruct (i mod 4) as [|[|[|[|j]]]]; destruct s;
    cbn [bound entry front owed reserve Nat.even] in *; lia.
Qed.
Definition Letter := (Shape*nat)%type.
Definition valid (x:Letter) := snd x < radix (fst x).
Fixpoint tape_of (w:list Letter) (x:side) :=
  match w with [] => x | (l,i)::u => encode l i *> tape_of u x end.
Fixpoint factor f (w:list Letter) : nat :=
  match w with [] => 1 | (l,_)::u => f l * factor f u end.

Record Result := result { written : list Letter; mode : Mode; remain : nat }.
Definition prepend l i r := result ((l,i)::written r) (mode r) (remain r).
Fixpoint execute c p :=
  match c with
  | Done s => result [] s p
  | Pay n u => execute u (p-n)
  | Extra u => execute u (1+p)
  | Emit l u => prepend l (p mod radix l) (execute u (p/radix l*output l))
  | Short u => prepend Twice 0 (execute u (p*2-1))
  end.

Definition Enough c p r :=
  Forall valid (written r) /\
  flag (mode r) < remain r /\
  (p-owed c)*factor output (written r) <=
       (remain r-flag (mode r))*factor radix (written r) /\
  forall x y, run (remain r) (mask (mode r) *> x) y ->
    acts c p x (tape_of (written r) y).

Lemma positive l : 0<radix l /\ 0<output l.
Proof.
  destruct l; cbn [radix output]; try lia.
  pose proof (Nat.pow_nonzero 2 m). destruct b; cbn [mult]; lia.
Qed.
Lemma rounded l n p : reserve l n < p ->
  let q := p/radix l*output l in
  n<q /\ (p-reserve l n)*output l <= (q-n)*radix l.
Proof.
  intros H. cbn zeta. destruct (positive l) as (R & O).
  assert (M:(radix l-1)*output l + n*radix l <= reserve l n*output l).
  { destruct l; cbn [reserve output radix]; try lia. destruct b; cbn [mult]; nia. }
  pose proof (Nat.div_mod p (radix l) ltac:(lia)).
  pose proof (Nat.mod_upper_bound p (radix l) ltac:(lia)).
  assert (D:n*radix l < p/radix l*output l*radix l) by nia.
  split; [nia|]. rewrite Nat.mul_sub_distr_r. nia.
Qed.

Lemma execute_ok c p : owed c < p -> Enough c p (execute c p).
Proof.
  revert p. induction c as [s|n c IH|c IH|l c IH|c IH];
    intros p H; cbn [owed] in H; cbn [execute].
  - unfold Enough. cbn [mode written remain factor tape_of acts owed]. auto.
  - destruct (IH (p-n) ltac:(lia)) as (A & B & L & K).
    split; [exact A|]. split; [exact B|]. split.
    + cbn [owed]. rewrite Nat.sub_add_distr. exact L.
    + intros. exists (p-n). split; [lia|auto].
  - destruct (IH (1+p) ltac:(lia)) as (A & B & L & K).
    split; [exact A|]. split; [exact B|]. split; [cbn [owed]; nia|exact K].
  - destruct (rounded _ _ _ H) as (U & V). cbn zeta in U,V.
    destruct (IH _ U) as (A & B & L & K).
    unfold Enough. cbn [prepend written mode remain factor tape_of owed].
    split; [constructor; [unfold valid; cbn [fst snd]; apply Nat.mod_upper_bound; destruct (positive l); lia|exact A]|].
    split; [exact B|]. split.
    + apply Nat.mul_le_mono_l with (p:=radix l) in L. nia.
    + intros. eexists. split; [reflexivity|auto].
  - destruct (IH (p*2-1) ltac:(lia)) as (A & B & L & K).
    unfold Enough. cbn [prepend written mode remain factor tape_of owed].
    split; [constructor; [exact Nat.lt_0_1|exact A]|]. split; [exact B|]. split.
    + cbn [output radix]. nia.
    + intros. exists (p-1). eexists. split; [lia|]. split; [reflexivity|].
      replace (1+(p-1)*2) with (p*2-1) by lia. auto.
Qed.

(* Forward interface: the old letter is consumed before the rest of the
   word, and the remaining calls are made after the q ordinary calls. *)
Theorem rewrite_spec s l i q c p :
  Rule s l i q c -> need s l i < p ->
  let r := execute c p in
  Forall valid (written r) /\ flag (mode r) < remain r /\
  (p-need s l i)*factor output (written r) <=
       (remain r-flag (mode r))*factor radix (written r) /\
  forall x y z, run q x y -> run (remain r) (mask (mode r) *> y) z ->
    run p (mask2 s *> encode l i *> x) (tape_of (written r) z).
Proof.
  intros U H r. pose proof (rule_bound _ _ _ _ _ U) as B.
  destruct (execute_ok c p ltac:(lia)) as (A & D & L & K).
  split; [exact A|]. split; [exact D|]. split.
  - eapply Nat.le_trans; [|exact L]. apply Nat.mul_le_mono_r; lia.
  - intros x y z X Y. rewrite <- Str_app_assoc.
    exact (rule_sound _ _ _ _ _ U p x y _ X (K _ _ Y)).
Qed.

(* A single insertion is harmless on a normal tape, even before proving
   that the budget at the left edge suffices to normalize in one round. *)
Inductive Normal : side -> Prop :=
| BaseNum i n x : Num i n x -> Normal x
| ConsWord l i x : i<radix l -> Normal x -> Normal (encode l i *> x).

Lemma normal_word w x : Forall valid w -> Normal x -> Normal (tape_of w x).
Proof.
  induction 1 as [|[l i] w H F IH]; intro; [assumption|].
  apply ConsWord; auto.
Qed.
Lemma normal_add x : Normal x -> forall p, exists y, run p x y /\ Normal y.
Proof.
  induction 1; intro p.
  - destruct (num_add _ _ _ p H) as (y & K & V).
    exists y. split; [exact K|eapply BaseNum; exact V].
  - destruct (IHNormal ((i+p)/radix l*output l)) as (y & K & V).
    eexists. split; [exact (lift (turns _ _ _ _ _ i p (normal l) H) K)|].
    apply ConsWord; [apply Nat.mod_upper_bound; lia|exact V].
Qed.
Definition settles x := exists p y, run p x y /\ Normal y.
Lemma already x : Normal x -> settles x.
Proof. intro F. exists 0,x. split; [constructor|exact F]. Qed.
Lemma later x p y : run p x y -> Normal y -> forall n,
  p<=n -> exists z, run n x z /\ Normal z.
Proof.
  intros I H n L. destruct (normal_add _ H (n-p)) as (z & K & Z).
  exists z. split; [replace n with (p+(n-p)) by lia; exact (chain I K)|exact Z].
Qed.
Lemma returns x : settles x -> forall k, exists z, run k x z.
Proof.
  intros (p & y & I & H) k.
  destruct (later _ _ _ I H (k+p) ltac:(lia)) as (z & K & _).
  rewrite lpow_add in K. destruct (sideRLs_split K) as (a & L & _). eauto.
Qed.

Fixpoint exit_mode c :=
  match c with
  | Done s => s
  | Pay _ u | Extra u | Emit _ u | Short u => exit_mode u
  end.
Lemma can_send c n : exists k, forall p, k<=p ->
  mode (execute c p) = exit_mode c /\ n<=remain (execute c p).
Proof.
  induction c as [s|a c [k IH]|c [k IH]|l c [k IH]|c [k IH]].
  - exists n. auto.
  - exists (a+k). intros p H. apply IH. lia.
  - exists k. intros p H. apply IH. lia.
  - exists (radix l*k). intros p H. apply IH.
    destruct (positive l) as (R & O).
    assert (k<=p/radix l) by (apply Nat.div_le_lower_bound; lia).
    nia.
  - exists (k+1). intros p H. apply IH. lia.
Qed.

Lemma reach w q c x y : Real w q c -> run q x y ->
  settles (mask (exit_mode c) *> y) -> settles (w *> x).
Proof.
  intros U H (n & z & I & Z).
  destruct (can_send c n) as (k & K).
  set (p:=k+owed c+1).
  destruct (K p ltac:(unfold p;lia)) as (E & L).
  destruct (execute_ok c p ltac:(unfold p;lia)) as (V & _ & _ & B).
  destruct (later _ _ _ I Z _ L) as (a & J & X).
  exists p,(tape_of (written (execute c p)) a). split.
  - apply (U _ _ _ _ H). apply B. rewrite E. exact J.
  - now apply normal_word.
Qed.

Lemma word_ready l i x q c (s:bool) : Rule s l i q c ->
  forall y, run q x y -> settles (mask (exit_mode c) *> y) ->
  settles (mask2 s *> encode l i *> x).
Proof.
  intros R y H U. rewrite <- Str_app_assoc. exact (reach _ _ _ _ _ (rule_sound _ _ _ _ _ R) H U).
Qed.
Lemma putD1 s x : settles (bq *> x) -> settles (mask2 s *> d1 *> x).
Proof.
  destruct s; [exact (word_ready _ _ _ _ _ _ RPD1 _ (sideRLseq_O tm x))
              |exact (word_ready _ _ _ _ _ _ RQD1 _ (sideRLseq_O tm x))].
Qed.
Lemma putD0 x y : run 2 x y -> settles (bp *> y) -> settles (bp *> d0 *> x).
Proof. apply (word_ready _ _ _ _ _ _ RPD0). Qed.

Lemma at_cap s i : settles (mask2 s *> cap i).
Proof.
  apply already. destruct s; unfold mask2; [rewrite Bcap|rewrite Ccap].
  - exact (ConsWord Twice 0 _ Nat.lt_0_1 (BaseNum _ _ _ (last4_num i))).
  - exact (BaseNum _ _ _ (NE _ _ _ (last4_num i))).
Qed.

Lemma at_A s j x : Num 0 j x -> 3<=j<=5 -> settles (mask2 s *> x).
Proof.
  intros H K. apply below6 in H. destruct j as [|[|[|[|[|[|j]]]]]]; try lia;
    cbn [bottom last3 last4 last5] in H; subst x; destruct s; unfold mask2.
  - exists 1,(t *> x4). split; [edge|exact (ConsWord Twice 0 _ Nat.lt_0_1 (BaseNum _ _ _ NA4))].
  - exact (already _ (BaseNum _ _ _ NA4)).
  - exact (already _ (BaseNum _ _ _ (NU 0))).
  - exists 2,(a0 *> x4). split; [edge|exact (ConsWord Relay 0 _ ltac:(cbn;lia) (BaseNum _ _ _ NA4))].
  - exists 5,(t *> M 0 false 1 *> x3). split; [edge|].
    apply (ConsWord Twice 0); [cbn;lia|].
    exact (ConsWord (Box 0 false) 1 _ ltac:(cbn;lia) (BaseNum _ _ _ NA3)).
  - exists 18,(d0 *> M 0 false 0 *> x3). split; [edge|].
    apply (ConsWord Digit 0); [cbn;lia|].
    exact (ConsWord (Box 0 false) 0 _ ltac:(cbn;lia) (BaseNum _ _ _ NA3)).
Qed.

Lemma Qnum i n x : Num i n x -> settles (bq *> x).
Proof.
  intro H. induction H.
  - exact (at_A false _ _ NA3 ltac:(lia)).
  - exact (at_A false _ _ NA4 ltac:(lia)).
  - exact (at_A false _ _ NA5 ltac:(lia)).
  - apply (at_cap false).
  - exact (already _ (ConsWord Relay 0 _ ltac:(cbn;lia) (BaseNum _ _ _ H))).
  - now apply (putD1 false).
Qed.
Lemma Pnum i n x : Num i n x -> settles (bp *> x).
Proof.
  revert i x. induction n as [n IH] using lt_wf_ind.
  intros i x H. inversion H as [ | | |j |j m u V |j m u V]; subst.
  - exact (at_A true _ _ NA3 ltac:(lia)).
  - exact (at_A true _ _ NA4 ltac:(lia)).
  - exact (at_A true _ _ NA5 ltac:(lia)).
  - apply (at_cap true).
  - destruct (num_add _ _ _ 2 V) as (y & I & J).
    pose proof (below6 _ _ _ V) as K.
    destruct m as [|[|[|m]]].
    + contradiction.
    + apply (putD0 _ _ I). apply below6 in J. destruct i; [contradiction|].
      change (y=last3 (S i)) in J. subst y. apply (putD1 true), (at_cap false).
    + destruct i; [contradiction|]. cbn [bottom] in K. subst u.
      exact (already _ (BaseNum _ _ _ (NU (S i)))).
    + apply (putD0 _ _ I). eapply IH; [|exact J]. lia.
  - apply (putD1 true). eapply Qnum; exact V.
Qed.

Lemma unique_run p x y z : run p x y -> run p x z -> y=z.
Proof.
  revert x. induction p; intros x H K.
  - inversion H; inversion K; congruence.
  - change (run (1+p) x y) in H. rewrite lpow_add in H.
    destruct (sideRLs_split H) as (u & I & J).
    exact (IHp _ J (cancel I K)).
Qed.

Lemma before_insert x : Normal x -> forall k, exists y,
  run k x y /\ Normal y /\ forall s, settles (mask2 s *> y).
Proof.
  induction 1; intro k.
  - destruct (num_add _ _ _ k H) as (y & J & T).
    exists y. split; [exact J|]. split; [exact (BaseNum _ _ _ T)|].
    intros []; [exact (Pnum _ _ _ T)|exact (Qnum _ _ _ T)].
  - destruct (IHNormal ((i+k)/radix l*output l)) as (y & J & T & _).
    assert (B:(i+k) mod radix l < radix l) by (apply Nat.mod_upper_bound;lia).
    eexists. split; [exact (lift (turns _ _ _ _ _ i k (normal l) H) J)|].
    split; [apply ConsWord; assumption|]. intro s.
    destruct (rule_total s _ _ B) as (q & c & K).
    destruct (IHNormal ((i+k)/radix l*output l + q)) as (u & L & V & W).
    rewrite lpow_add in L. destruct (sideRLs_split L) as (z & F & G).
    assert (z=y) by (eapply unique_run; eassumption). subst z.
    apply (word_ready _ _ _ _ _ _ K _ G).
    destruct (exit_mode c); [apply (W true)|apply (W false)|exact (already _ V)].
Qed.

Theorem insertion_settles x s : Normal x -> settles (mask2 s *> x).
Proof.
  intro H. destruct (before_insert x H 0) as (y & I & _ & F).
  inversion I; subst. apply F.
Qed.

End Budget.

Module Import Prices.

Definition alpha s := match s with P => 1 | Qm => 4 | Plain => 8 end.
Definition active (s:bool) := if s then P else Qm.
Definition scale s := alpha (active s).

(* mass/den = weight of the emitted word times the multiplier of its exit. *)
Fixpoint den c :=
  match c with
  | Done _ => 1
  | Pay _ u | Extra u => den u
  | Emit l u => output l * den u
  | Short u => 2 * den u
  end.
Fixpoint mass c :=
  match c with
  | Done s => alpha s
  | Emit l u => radix l * mass u
  | Pay _ u | Extra u | Short u => mass u
  end.

Definition target (b:bool) st n :=
  match st with
  | Lead | Mid true => if b then 2*n else 4*n
  | Low | High => if b then n else 2*n
  | Mid false => if b then 8*n else 16*n
  end.

Lemma parse_mass b st m v q c : Parse b st m v q c ->
  exists j, mass c * 4^j = target b st (2^m) * den c.
Proof.
  induction 1; try destruct IHParse as [j E].
  - destruct b; [exists 1|exists 0]; reflexivity.
  - exists (S j). destruct b; cbn [target] in *; rewrite !Nat.pow_succ_r'; nia.
  - exists (S j). destruct b; cbn [target] in *; rewrite !Nat.pow_succ_r'; nia.
  - exists j. destruct b; cbn [mass den target] in *; nia.
  - destruct b; exists 0; reflexivity.
  - exists j. destruct b; cbn [mass den target radix output] in *; rewrite Nat.pow_succ_r'; nia.
  - exists j. destruct b; cbn [mass den target] in *; rewrite Nat.pow_succ_r'; nia.
  - exists 0. destruct s,b; cbn [last_mid mass den alpha target radix output mult];
      rewrite ?Nat.pow_succ_r'; nia.
  - exists j. apply (f_equal (Nat.mul (2^k))) in E.
    destruct s,b; cbn [special mass den target radix output mult] in *;
      rewrite Nat.pow_add_r, !Nat.pow_succ_r'; nia.
Qed.

Lemma rule_mass s l i q c : Rule s l i q c ->
  exists j, mass c * output l * 4^j = scale s * radix l * den c.
Proof.
  destruct 1; try solve [exists 0; reflexivity | exists 1; reflexivity].
  destruct (parse_mass _ _ _ _ _ _ H) as [j E].
  destruct (i mod 4) as [|[|[|k]]]; destruct s,b;
    cbn [entry target scale active alpha front mass den radix output mult] in *;
    first [exists j; nia | exists (S j); rewrite Nat.pow_succ_r'; nia].
Qed.

Lemma mass_bound b st m v q c : Parse b st m v q c ->
  mass c <= target b st (2^m) * den c.
Proof.
  intro U. destruct (parse_mass _ _ _ _ _ _ U) as [j E].
  pose proof (Nat.pow_nonzero 4 j). nia.
Qed.

Definition density (b:bool) := if b then 24 else 20.
Definition tax l :=
  match l with
  | Twice => 0 | Digit => 4 | Relay => 6
  | Box m b => density b * 2^m - 6
  end.

(* 8K = (gross + 7*q*mass - refund) / den. *)
Fixpoint gross c :=
  match c with
  | Done s => 56*flag s
  | Pay _ u | Short u => gross u
  | Extra u => gross u + 56*den u
  | Emit l u => 8*tax l*output l*den u + radix l*gross u
  end.
Fixpoint refund c :=
  match c with
  | Done _ => 0
  | Pay n u => refund u + 56*n*den u
  | Extra u => refund u
  | Emit l u => radix l*refund u
  | Short u => refund u + 56*den u
  end.
Definition charge c q := gross c + 7*q*mass c.

Lemma parse_zero b st m v q c : Parse b st m v q c -> v=0 ->
  (st=Lead \/ st=Low) -> charge c q <= refund c + 56*den c.
Proof.
  induction 1; intros E F; try solve [destruct F; discriminate | lia].
  - destruct b; cbn; lia.
  - apply IHParse; [lia|auto].
  - destruct b; cbn; lia.
  - specialize (IHParse ltac:(lia) (or_introl eq_refl)).
    unfold charge in *. cbn [gross den mass refund radix output tax]. nia.
Qed.

Definition energy b n v := density b*n+28*v.
Definition bill b st n v q c :=
  match st with
  | Lead => charge c q <= refund c + (56+energy b n v)*den c
  | Low | High => charge c q + 48*den c <=
      refund c + ((if b then 12 else 10)*n+14*v)*den c
  | Mid true => charge c q <= refund c + (8+energy b n v)*den c
  | Mid false => charge c q <= refund c + (64+4*energy b n v)*den c
  end.

Lemma carry_cases b m v : v<2^m ->
  (carry m b v=0 /\ push m v=1+v) \/
  (carry m b v=mult b /\ push m v=0 /\ 1+v=2^m).
Proof.
  unfold carry,push. intros H. destruct (Nat.eq_dec (1+v) (2^m)) as [E|E].
  - right. rewrite E, Nat.div_same, Nat.Div0.mod_same; lia.
  - left. rewrite Nat.div_small, Nat.mod_small; lia.
Qed.

Lemma carry_bill b m v q c : v<2^m -> Parse b Lead m (push m v) q c ->
  bill b Lead (2^m) (push m v) q c ->
  charge c (carry m b v+q) <= refund c + (84+energy b (2^m) v)*den c.
Proof.
  intros H U K. destruct (carry_cases b m v H) as [(-> & E)|(-> & E & D)].
  - rewrite E in K. cbn [bill] in K. unfold charge,energy in *. nia.
  - pose proof (parse_zero _ _ _ _ _ _ U E (or_introl eq_refl)) as Z.
    apply mass_bound in U. unfold charge,energy in *.
    destruct b; cbn [target mult density] in *; nia.
Qed.

Lemma parse_bill b st m v q c : Parse b st m v q c ->
  bill b st (2^m) v q c.
Proof.
  induction 1; cbn [bill] in *.
  - destruct b; cbn; lia.
  - destruct b; unfold energy; cbn [density] in *; rewrite Nat.pow_succ_r'; nia.
  - destruct b; unfold energy; cbn [density] in *; rewrite Nat.pow_succ_r'; nia.
  - unfold energy,charge in *. destruct b; cbn [gross refund mass den density] in *; nia.
  - destruct b; cbn; lia.
  - unfold energy,charge in *. rewrite Nat.pow_succ_r'.
    destruct b; cbn [gross refund mass den density tax radix output] in *; nia.
  - unfold energy,charge in *. rewrite Nat.pow_succ_r'.
    destruct b; cbn [gross refund mass den density] in *; nia.
  - pose proof (Nat.pow_nonzero 2 m). unfold energy,charge.
    destruct s,b; cbn [bill last_out last_mid gross refund mass den density tax radix output
      flag alpha mult Nat.b2n]; unfold delay; cbn [Nat.b2n]; rewrite ?Nat.pow_succ_r'; nia.
  - pose proof (carry_bill _ _ _ _ _ H H0 IHParse) as L.
    apply (Nat.mul_le_mono_l _ _ (2^k)) in L.
    pose proof (Nat.pow_nonzero 2 k). rewrite Nat.pow_add_r, Nat.pow_succ_r'.
    unfold charge,energy in L. destruct s; cbn [bill special]; unfold charge,energy;
      cbn [gross refund mass den tax radix output mult density]; unfold delay;
      cbn [Nat.b2n]; rewrite ?Nat.pow_succ_r'; nia.
Qed.

Theorem rule_price s l i q c : Rule s l i q c ->
  charge c q <= refund c + (56*flag (active s)+scale s*(tax l+7*i))*den c.
Proof.
  destruct 1; [cbn;lia..|].
  apply parse_bill in H. pose proof (Nat.pow_nonzero 2 m).
  assert (I : i = 4*(i/4)+i mod 4) by lia.
  assert (J : i mod 4 < 4) by lia.
  set (v := i/4) in *. set (j := i mod 4) in *. clearbody v j. subst i.
  destruct j as [|[|[|[|j]]]]; try lia; destruct s,b;
    cbn [entry bill] in H; unfold charge,energy,scale in *;
    cbn [active flag alpha density front gross refund mass den tax
      radix output mult Nat.pow] in *; nia.
Qed.

Fixpoint full (w:list Letter) :=
  match w with
  | [] => 0
  | (l,i)::u => (tax l+7*i)*output l*factor output u + radix l*full u
  end.

Lemma execute_factor c p :
  let r := execute c p in
  factor output (written r) = den c /\
  alpha (mode r) * factor radix (written r) = mass c /\
  mode r = exit_mode c.
Proof.
  revert p. induction c as [s|n c IH|c IH|l c IH|c IH]; intro p;
    cbn [execute den mass exit_mode prepend written mode factor output radix].
  - auto using Nat.mul_1_r.
  - apply IH.
  - apply IH.
  - destruct (IH (p/radix l*output l)) as (A & B & D).
    rewrite A, <- B. split; [reflexivity|split; [nia|exact D]].
  - destruct (IH (p*2-1)) as (A & B & D). rewrite A, Nat.mul_1_l. auto.
Qed.

(* Exact cancellation of a remainder against the new letter's phase. *)
Lemma execute_bill c p : owed c < p ->
  let r := execute c p in
  8*full (written r) + 56*(remain r + flag (mode r))*factor radix (written r)
    + refund c = 56*p*den c + gross c.
Proof.
  revert p. induction c as [s|n c IH|c IH|l c IH|c IH];
    intros p H; cbn [owed] in H;
    cbn [execute prepend written mode remain full factor gross refund den tax radix].
  - lia.
  - specialize (IH (p-n) ltac:(lia)). nia.
  - specialize (IH (1+p) ltac:(lia)). nia.
  - destruct (rounded _ _ _ H) as (K & _).
    specialize (IH _ K). apply (f_equal (Nat.mul (radix l))) in IH.
    destruct (positive l).
    rewrite (proj1 (execute_factor c _)).
    pose proof (f_equal (fun x => x*output l*den c)
      (Nat.div_mod p (radix l) ltac:(lia))). cbn beta in *. nia.
  - specialize (IH (p*2-1) ltac:(lia)). nia.
Qed.

Theorem local_price s l i q c p : Rule s l i q c -> need s l i < p ->
  let r := execute c p in
  8*full (written r) +
    (56*(remain r+flag (mode r))+7*q*alpha (mode r))*factor radix (written r)
  <= (56*(p+flag (active s))+scale s*(tax l+7*i))*factor output (written r).
Proof.
  intros R H. cbn zeta.
  destruct (execute_factor c p) as (A & B & _).
  pose proof (execute_bill c p (Nat.le_lt_trans _ _ _ (rule_bound _ _ _ _ _ R) H)).
  apply rule_price in R. unfold charge in R. rewrite A.
  rewrite Nat.mul_add_distr_r, <- Nat.mul_assoc, <- Nat.mul_assoc, B. nia.
Qed.

End Prices.

Module Import Structure.

Definition zbox m b :=
  match m,b with 0,_ => 4 | 1,false => 9 | _,_ => 8*2^m end.
Definition unitZ (after:bool) l :=
  match l with
  | Twice => 0 | Digit => 1 | Relay => if after then 0 else 2
  | Box m b => zbox m b
  end.
Definition hold (extra:bool) s :=
  match s with Qm => 1 | P => Nat.b2n extra | Plain => 0 end.

Fixpoint fee (extra:bool) c :=
  match c with
  | Done s => hold extra s
  | Pay _ u | Extra u | Short u => fee extra u
  | Emit l u => unitZ false l*output l*den u + radix l*fee extra u
  end.

Lemma zbox_le m b : zbox m b <= 8*2^m.
Proof. destruct m as [|[|m]],b; cbn [zbox Nat.pow]; lia. Qed.

Definition capZ (extra:bool) st :=
  match st with
  | Lead => if extra then 3 else 2
  | Low | High => if extra then 6 else 4
  | Mid true => if extra then 12 else 8
  | Mid false => 16
  end.

Lemma bare_fee e b m v q c : Parse b Lead m v q c -> m=0 ->
  fee e c <= den c.
Proof. intros H E. subst. inversion H; subst. destruct b,e; cbn; lia. Qed.

Lemma parse_fee e b st m v q c : Parse b st m v q c ->
  (e=true -> b=false) -> fee e c <= capZ e st*2^m*den c.
Proof.
  intros U B. induction U; cbn [fee den unitZ radix output] in *.
  - destruct b,e; cbn; lia.
  - rewrite Nat.pow_succ_r'. destruct e; cbn [capZ] in *; nia.
  - rewrite Nat.pow_succ_r'. destruct e; cbn [capZ] in *; nia.
  - destruct e; cbn [capZ] in *; nia.
  - destruct b,e; cbn; lia.
  - pose proof (Nat.pow_nonzero 2 m).
    rewrite Nat.pow_succ_r'. destruct e; cbn [capZ] in *; nia.
  - rewrite Nat.pow_succ_r'. destruct e; cbn [capZ] in *; nia.
  - pose proof (zbox_le m b). pose proof (zbox_le m true).
    pose proof (zbox_le (S m) false).
    destruct s,b,e; try discriminate (B eq_refl);
      cbn [fee last_mid den output radix mult unitZ hold Nat.b2n capZ];
      rewrite ?Nat.pow_succ_r' in *; nia.
  - pose proof (zbox_le k true). pose proof (zbox_le (S k) false).
    assert (L:fee e c <= (4*2^m-2)*den c).
    { destruct m as [|m].
      - apply (bare_fee e) in U; [cbn [Nat.pow]; nia|reflexivity].
      - pose proof (Nat.pow_nonzero 2 m). rewrite Nat.pow_succ_r' in *.
        destruct e; cbn [capZ] in *; nia. }
    pose proof (Nat.pow_nonzero 2 m).
    apply (Nat.mul_le_mono_l _ _ (2^k)) in L.
    apply (Nat.mul_le_mono_l _ _ (2^k)) in IHU.
    rewrite Nat.pow_add_r. destruct s,e;
      cbn [special fee den output radix mult unitZ capZ] in *;
      rewrite ?Nat.pow_succ_r' in *; nia.
Qed.

Definition tight (e:bool) st z d f :=
  match st with
  | Lead => 2*(f+d) <= z*d
  | Low | High => f <= z*d
  | Mid true => f <= (if e then 2 else 1)*z*d
  | Mid false => f <= (1+2*z)*d
  end.

Lemma tiny e b st v q c : Parse b st 0 v q c -> (e=true -> b=false) ->
  fee e c <=
    match st with
    | Lead | High => 1
    | Low => 3
    | Mid true => if e then 8 else 4
    | Mid false => 9
    end * den c.
Proof.
  intros U B. inversion U; subst; try lia.
  all: try match goal with H: Parse _ Lead 0 _ _ _ |- _ => inversion H; subst end.
  all: repeat match goal with s:bool |- _ => destruct s end; cbn in *; lia.
Qed.

Lemma tight_fee e b st m v q c : Parse b st m v q c -> (e=true -> b=false) ->
  tight e st (zbox m b) (den c) (fee e c).
Proof.
  intros U B. destruct (Nat.eq_dec m 0) as [->|M].
  - pose proof (tiny _ _ _ _ _ _ U B).
    destruct st as [| | |[]],e; cbn [zbox tight] in *; lia.
  - destruct (Nat.eq_dec (zbox m b) (8*2^m)) as [->|Z].
    + pose proof (parse_fee _ _ _ _ _ _ _ U B).
      pose proof (Nat.pow_nonzero 2 m).
      destruct st as [| | |[]],e; cbn [tight capZ] in *; nia.
    + assert (m=1 /\ b=false).
      { destruct m as [|[|m]],b; cbn [zbox] in *; intuition. }
      destruct H as [-> ->]. inversion U; subst.
      all: try match goal with H:Parse _ Lead ?m _ _ _ |- _ =>
        is_var m; assert (m=0) by lia; subst m end.
      all: try match goal with H:?k+S 0=1 |- _ => assert (k=0) by lia; subst k end.
      all: try match goal with
        | H:Parse _ _ 0 _ _ _ |- _ => pose proof (tiny _ _ _ _ _ _ H B)
        | H:Parse _ Lead 1 _ _ _ |- _ => pose proof (parse_fee _ _ _ _ _ _ _ H B)
        end.
      all: repeat match goal with s:bool |- _ => destruct s end;
        cbn [Nat.add capZ tight zbox fee special den unitZ hold radix output mult last_mid Nat.pow Nat.b2n] in *; nia.
Qed.

Definition slot l := match l with Digit | Box _ false => true | _ => false end.
Definition debit (s:bool) l i := match s,l,i with true,Digit,0 => 1 | _,_,_ => 0 end.
Definition heated (s:bool) i := andb s (Nat.even i).
Definition zmin (s:bool) l i := unitZ (andb s (negb (Nat.even i))) l.

Lemma even4 i : Nat.even i = Nat.even (i mod 4).
Proof.
  replace i with (i mod 4 + i/4*4) at 1 by lia.
  rewrite Nat.even_add, Nat.even_mul. destruct (Nat.even (i mod 4)), (Nat.even (i/4)); reflexivity.
Qed.

Theorem rule_fee s l i q c : Rule s l i q c ->
  let z := zmin s l i in
  fee false c <= (flag (active s)+scale s*z)*den c /\
  2*fee (slot l) c <= (2*(flag (active s)+debit s l i)
    +(if heated s i then 4 else 1)*scale s*z)*den c.
Proof.
  destruct 1; [cbn;lia..|].
  pose proof (tight_fee false _ _ _ _ _ _ H ltac:(discriminate)).
  pose proof (tight_fee (negb b) _ _ _ _ _ _ H ltac:(destruct b;auto)).
  unfold zmin,heated,scale. rewrite even4.
  assert (i mod 4<4) by lia.
  destruct (i mod 4) as [|[|[|[|k]]]]; try lia; destruct s,b;
    cbn [entry front active alpha flag debit tight slot negb andb Nat.even
         unitZ radix output den mult fee] in *;
    change (zbox 0 false) with 4 in *; split; nia.
Qed.

Definition freeN (s:bool) l i := match s,l,i with true,Relay,1 => 1 | _,_,_ => 0 end.

Lemma zbox_ge m b : 4*2^m <= zbox m b.
Proof. destruct m as [|[|m]],b; cbn [zbox Nat.pow]; lia. Qed.

Theorem rule_need s l i q c : Rule s l i q c ->
  need s l i <= flag (active s) + freeN s l i +
    (if heated s i then 2 else 1)*scale s*zmin s l i.
Proof.
  destruct 1; [cbn;lia..|]. pose proof (zbox_ge m b).
  unfold scale,heated,zmin. destruct s,(Nat.even i) eqn:E;
    cbn [need freeN active alpha flag unitZ andb]; rewrite ?E; lia.
Qed.

Definition isT l := match l with Twice => true | _ => false end.
Fixpoint structure after (w:list Letter) :=
  match w with
  | [] => 0
  | (l,_)::u => unitZ after l*output l*factor output u +
                 radix l*structure (isT l) u
  end.

Lemma execute_fee e c p after :
  let r := execute c p in
  structure after (written r)+hold e (mode r)*factor radix (written r) <= fee e c.
Proof.
  revert p after. induction c as [s|n c IH|c IH|l c IH|c IH]; intros p a;
    cbn [execute prepend mode written structure factor fee radix unitZ isT].
  - lia.
  - apply IH.
  - apply IH.
  - specialize (IH (p/radix l*output l) (isT l)).
    rewrite (proj1 (execute_factor c _)).
    assert (unitZ a l <= unitZ false l) by (destruct l,a;cbn [unitZ]; lia).
    apply (Nat.mul_le_mono_l _ _ (radix l)) in IH.
    apply (Nat.mul_le_mono_r _ _ (output l * den c)) in H. nia.
  - specialize (IH (p*2-1) true). nia.
Qed.

Lemma zero_out b st m v q c : Parse b st m v q c -> v=0 ->
  (st=Lead \/ st=Low) -> q<=2.
Proof.
  induction 1; intros E F; try solve [destruct F; discriminate | lia].
  all: apply IHParse; [lia|auto].
Qed.

Lemma parse_out b st m v q c : Parse b st m v q c -> q <= 3+Nat.b2n b.
Proof.
  induction 1; auto; try lia.
  - destruct s,b; cbn; lia.
  - destruct (carry_cases b m v H) as [(-> & _)|(-> & E & _)].
    + lia.
    + pose proof (zero_out _ _ _ _ _ _ H0 E (or_introl eq_refl)).
      destruct b; cbn [mult Nat.b2n]; lia.
Qed.

Theorem rule_flux s l i q c : Rule s l i q c ->
  7*q*radix l <= (tax l+7*i+24*zmin s l i)*output l.
Proof.
  destruct 1; [cbn;lia..|].
  apply parse_out in H. pose proof (zbox_ge m b).
  destruct b; unfold zmin; cbn [tax density radix output mult Nat.b2n unitZ] in *; nia.
Qed.

Lemma den_pos c : 0<den c.
Proof.
  induction c; cbn [den]; try lia. destruct (positive l). nia.
Qed.

Lemma same_lead b m v q c : Parse b Lead m v q c ->
  mass c = target b Lead (2^m)*den c ->
  b=false /\ m=0 /\ v=0 /\ q=0 /\ c=Done Qm.
Proof.
  intros U E. inversion U; subst.
  { destruct b; [cbn in E; lia|auto]. }
  all: match goal with H:Parse _ _ ?m _ _ _ |- _ =>
    apply mass_bound in H; pose proof (Nat.pow_nonzero 2 m)
    end; pose proof (den_pos c);
    destruct b; cbn [target] in *; rewrite Nat.pow_succ_r' in E; nia.
Qed.

Inductive Same : bool -> Shape -> nat -> nat -> Mode -> Prop :=
| ST s : Same s Twice 0 0 P
| SD : Same true Digit 0 2 P
| SD1 s : Same s Digit 1 0 Qm
| SN s : Same s Relay 0 2 P
| SM0 s : Same s (Box 0 false) 0 0 Qm
| SMP m b : Same true (Box m b) 2 (3+Nat.b2n b) P
| SMQ m : Same false (Box m true) 2 4 P
| SMC s k : Same s (Box (S k) false) (2+4*2^k) 1 Qm.

Lemma same_mid s b m v q c : Parse b (Mid s) m v q c ->
  mass c = target b (Mid s) (2^m)*den c -> exit_mode c <> Plain ->
  Same s (Box m b) (4*v+2) q (exit_mode c).
Proof.
  intros U E D. inversion U; subst.
  - destruct s,b; try constructor. contradiction.
  - assert (K: mass c1 = target b Lead (2^m0)*den c1).
    { pose proof (Nat.pow_nonzero 2 k).
      apply (Nat.mul_cancel_l _ _ (2^k) ltac:(lia)).
      destruct s,b; cbn [target special mass den radix output mult] in *;
        rewrite Nat.pow_add_r, !Nat.pow_succ_r' in E; nia. }
    destruct (same_lead _ _ _ _ _ H1 K) as (-> & -> & _ & -> & ->).
    replace v0 with 0 by (cbn in H0;lia).
    replace (k+1) with (S k) by lia.
    replace (4*((1+0*2)*2^k)+2) with (2+4*2^k) by lia.
    destruct s; apply SMC.
Qed.

Theorem rule_same s l i q c : Rule s l i q c ->
  mass c * output l = scale s * radix l * den c -> exit_mode c <> Plain ->
  Same s l i q (exit_mode c).
Proof.
  destruct 1; intros E D; [first [constructor|contradiction|cbn in E;lia]..|].
  assert (I:i = 4*(i/4)+i mod 4) by lia.
  assert (J:i mod 4<4) by lia.
  set (v:=i/4) in *. set (j:=i mod 4) in *. clearbody v j. subst i.
  destruct j as [|[|[|[|j]]]]; try lia; cbn [entry] in H.
  - assert (K:mass c = target b Lead (2^m)*den c).
    { destruct s,b; unfold scale in E;
        cbn [front active alpha target mass den output radix mult Nat.pow] in *; nia. }
    destruct (same_lead _ _ _ _ _ H K) as (-> & -> & -> & -> & ->).
    destruct s; apply SM0.
  - apply mass_bound in H. pose proof (den_pos c). pose proof (Nat.pow_nonzero 2 m).
    destruct s,b; unfold scale in E;
      cbn [front active alpha target mass den output radix mult] in *; nia.
  - apply (same_mid _ _ _ _ _ _ H); [|exact D].
    destruct s,b; unfold scale in E;
      cbn [front active alpha target mass den output radix mult] in *; nia.
  - apply mass_bound in H. pose proof (den_pos c). pose proof (Nat.pow_nonzero 2 m).
    destruct s,b; unfold scale in E;
      cbn [front active alpha target mass den output radix mult] in *; nia.
Qed.

Theorem same_flux s l i q u : Same s l i q u ->
  28*(q+flag u)*radix l <=
   (4*(tax l+7*i)+28*flag (active s)
       +(if heated s i then 96 else 17)*zmin s l i)*output l.
Proof.
  destruct 1; [try destruct s; cbn;lia..| | |].
  - pose proof (zbox_ge m b).
    unfold heated,zmin. destruct b;
      cbn [andb Nat.even unitZ active flag density tax radix output mult Nat.b2n] in *; lia.
  - destruct m as [|[|m]]; unfold heated,zmin;
      cbn [andb Nat.even unitZ active flag density tax radix output mult zbox Nat.pow]; lia.
  - unfold heated,zmin. assert (Nat.even (2+4*2^k) = true).
    { rewrite Nat.even_add, Nat.even_mul. reflexivity. }
    rewrite H. destruct k,s;
      cbn [andb unitZ active flag density tax radix output mult zbox Nat.pow]; lia.
Qed.

End Structure.

Module Import Phase.
Definition marked l := negb (slot l).
Definition admits (a e:bool) s :=
  a=true -> match s with P => e=true | Qm => e=false | Plain => True end.

(* a: the previous letter obliges us to start with T or an odd phase.
   e: parity expected of the budget, if obliged. *)
Fixpoint fits c a e : Prop :=
  match c with
  | Done s => admits a e s
  | Pay n u => fits u a (Bool.eqb e (Nat.even n))
  | Extra u => fits u a (negb e)
  | Emit l u => (a=true -> isT l=true \/ e=false) /\ fits u (marked l) true
  | Short u => fits u true false
  end.

Lemma delay_even s m k : Nat.even (delay s m k)=negb s.
Proof.
  unfold delay. rewrite !Nat.even_add, !Nat.even_mul.
  destruct s,(Nat.even (2^m-1)),(Nat.even k),(Nat.even (2^m)); reflexivity.
Qed.

Definition parity st := match st with Mid s => s | _ => false end.
Lemma parse_fits b st m v q c : Parse b st m v q c ->
  forall a e, (a=true -> e=parity st) -> fits c a e.
Proof.
  induction 1; intros a e K; cbn [parity] in K.
  - destruct b; cbn [bare fits marked slot]; unfold admits; auto.
  - apply IHParse. exact K.
  - apply IHParse. exact K.
  - apply IHParse. reflexivity.
  - destruct b,a,e; cbn; unfold admits; intuition congruence.
  - cbn [fits]. split; [intro E; rewrite (K E); auto|].
    apply IHParse. reflexivity.
  - apply IHParse. intro E. rewrite (K E). reflexivity.
  - destruct s,b; cbn [last_mid fits]; rewrite delay_even;
      unfold admits; split; intros E; try rewrite (K E); cbn in *; intuition congruence.
  - destruct s; cbn [special fits]; rewrite delay_even;
      (split; [intro E; rewrite (K E); auto|apply IHParse; cbn; intuition]).
Qed.

Lemma rule_fits s l i q c : Rule s l i q c -> forall a, fits c a s.
Proof.
  destruct 1; intro a; [destruct a; cbn; unfold admits; intuition congruence..|].
  pose proof (parse_fits _ _ _ _ _ _ H) as F.
  destruct (i mod 4) as [|[|[|j]]],s; cbn [front entry fits];
    try split; auto; apply F; cbn; intuition.
Qed.

Fixpoint clean (w:list Letter) a (finish:bool -> Prop) :=
  match w with
  | [] => finish a
  | (l,i)::u => (a=true -> isT l=true \/ Nat.even i=false) /\ clean u (marked l) finish
  end.

Lemma even_rem p l : isT l=true \/ Nat.even (p mod radix l) = Nat.even p.
Proof.
  destruct (positive l) as (R & D).
  rewrite (Nat.div_mod p (radix l) ltac:(lia)) at 2.
  rewrite Nat.even_add, Nat.even_mul.
  destruct l; [left;reflexivity|right..]; cbn [radix]; rewrite ?Nat.even_mul;
    cbn [Nat.even]; destruct (Nat.even (p mod _)); reflexivity.
Qed.

Lemma marked_out l p : marked l=true -> Nat.even (p*output l)=true.
Proof.
  rewrite Nat.even_mul. destruct l; try destruct b;
    destruct (Nat.even p); cbn; congruence.
Qed.

Lemma execute_fits c p a e : fits c a e -> owed c < p ->
  (a=true -> Nat.even p=e) ->
  let r := execute c p in
  clean (written r) a (fun b => admits b (Nat.even (remain r)) (mode r)).
Proof.
  revert p a e. induction c as [s|n c IH|c IH|l c IH|c IH]; intros p a e F H K;
    cbn [fits owed] in F,H; cbn [execute written prepend clean mode remain].
  - unfold admits in *. intro A. rewrite (K A). exact (F A).
  - apply (IH _ _ _ F); [lia|].
    intro A. rewrite <- (K A), Nat.even_sub by lia. reflexivity.
  - apply (IH _ _ _ F); [lia|].
    intro A. rewrite <- (K A), Nat.even_add. destruct (Nat.even p); reflexivity.
  - destruct F as (T & F). split.
    + intro A. destruct (even_rem p l) as [L|L]; [auto|]. rewrite L, (K A). auto.
    + apply (IH _ _ _ F); [exact (proj1 (rounded _ _ _ H))|apply marked_out].
  - split; [auto|]. apply (IH _ _ _ F); [lia|].
    intro. rewrite Nat.even_sub, Nat.even_mul by lia. destruct (Nat.even p); reflexivity.
Qed.

Theorem rule_clean s l i q c p a : Rule s l i q c ->
  need s l i < p -> (a=true -> Nat.even p=s) ->
  let r := execute c p in
  clean (written r) a (fun b => admits b (Nat.even (remain r)) (mode r)).
Proof.
  intros U H. apply (execute_fits _ _ _ _ (rule_fits _ _ _ _ _ U a)).
  exact (Nat.le_lt_trans _ _ _ (rule_bound _ _ _ _ _ U) H).
Qed.

Lemma parse_even st m v q c : Parse true st m v q c -> Nat.even q=true.
Proof.
  induction 1; auto.
  - destruct s; reflexivity.
  - unfold carry. rewrite Nat.even_add, Nat.even_mul, IHParse.
    destruct (Nat.even ((1+v)/2^m)); reflexivity.
Qed.

Lemma rule_even s l i q c : Rule s l i q c -> marked l=true ->
  forall n, Nat.even (n*output l + q)=true.
Proof.
  intros R A n. rewrite Nat.even_add, (marked_out l n A).
  assert (Nat.even q=true).
  { destruct R; try reflexivity. destruct b; [eapply parse_even;exact H|discriminate]. }
  now rewrite H.
Qed.

Lemma same_to_P s l i q : Same s l i q P ->
  (heated s i=false \/ l=Twice) -> marked l=true.
Proof. intros U H. inversion U; subst; try reflexivity; destruct H; discriminate. Qed.

(* A bound on all cuts, including both ends.  x/y is the incoming
   weight divided by the cap. *)
Fixpoint narrow (w:list Letter) x y :=
  x<=y /\
  match w with
  | [] => True
  | (l,_)::u => narrow u (x*radix l) (y*output l)
  end.

Lemma parse_narrow b st m v q c : Parse b st m v q c ->
  forall p x y, x<=y -> x*target b st (2^m)<=y ->
  narrow (written (execute c p)) x y.
Proof.
  induction 1; intros p x y L M;
    cbn [execute written prepend narrow radix output].
  - destruct b; cbn; intuition lia.
  - apply IHParse; [assumption|]. rewrite Nat.pow_succ_r' in M.
    destruct b; cbn [target] in *; nia.
  - apply IHParse; [assumption|]. rewrite Nat.pow_succ_r' in M.
    destruct b; cbn [target] in *; nia.
  - split; [assumption|]. apply IHParse; destruct b; cbn [target] in *; nia.
  - destruct b; cbn in M |- *; intuition lia.
  - split; [assumption|]. rewrite Nat.pow_succ_r' in M.
    apply IHParse; destruct b; cbn [target] in *; nia.
  - apply IHParse; [assumption|]. rewrite Nat.pow_succ_r' in M.
    destruct b; cbn [target] in *; nia.
  - destruct s,b;
      cbn [last_mid execute written prepend narrow radix output mult target] in *;
      rewrite ?Nat.pow_succ_r'; repeat split; nia.
  - pose proof (Nat.pow_nonzero 2 m).
    rewrite Nat.pow_add_r, Nat.pow_succ_r' in M.
    destruct s,b; cbn [special execute written prepend narrow radix output mult target] in *;
      rewrite ?Nat.pow_succ_r'; (split; [assumption|apply IHParse; nia]).
Qed.

Lemma rule_narrow s l i q c : Rule s l i q c ->
  forall p x y, x*scale s<=y -> x*scale s*radix l<=y*output l ->
  narrow (written (execute c p)) x y.
Proof.
  destruct 1; intros p x y L M; [cbn in L,M |- *; intuition lia..|].
  pose proof (parse_narrow _ _ _ _ _ _ H) as F.
  destruct (i mod 4) as [|[|[|k]]],s,b; unfold scale in *;
    cbn [entry active alpha output front execute prepend written narrow radix mult Nat.pow] in *;
    try split; try lia; apply F; cbn [target]; nia.
Qed.

(* In the prefix where the relative weight has not fallen, the incoming
   P can only follow a marked letter. *)
Definition cold s l i := heated s i=false \/ l=Twice.

Lemma cold_adjust s l i a n :
  (s=true -> a=true) -> (a=true -> Nat.even n=true) ->
  (a=true -> isT l=true \/ Nat.even i=false) ->
  cold s l ((i+n) mod radix l).
Proof.
  intros L M F. destruct s; [|left; reflexivity].
  specialize (L eq_refl). destruct (even_rem (i+n) l) as [E|E].
  - destruct l; [right;reflexivity|discriminate..].
  - destruct (F L) as [K|K].
    + destruct l; [right;reflexivity|discriminate..].
    + left. unfold heated. rewrite E, Nat.even_add, K, (M L). reflexivity.
Qed.

End Phase.

Module Import Scan.
Definition service s p q x z :=
  exists y, run q x y /\ run p (mask s *> y) z.
Definition phase l i q := (i+q) mod radix l.
Definition passed l i q := (i+q)/radix l*output l.

Inductive Step : Mode -> nat -> nat -> Letter -> list Letter -> Mode -> nat -> nat -> Prop :=
| read_word s p q l i h0 c : i<radix l ->
    Rule s l (phase l i q) h0 c -> need s l (phase l i q)<p ->
    Step (active s) p q (l,i) (written (execute c p)) (mode (execute c p))
         (remain (execute c p)) (passed l i q + h0).

Inductive Walk : Mode -> nat -> nat -> list Letter -> list Letter -> Mode -> nat -> nat -> Prop :=
| stay s p q : Walk s p q [] [] s p q
| next s p q l i w u r j xs ys t1 p1 q1 :
    Step s p q (l,i) w u r j -> Walk u r j xs ys t1 p1 q1 ->
    Walk s p q ((l,i)::xs) (w++ys) t1 p1 q1.

Lemma step_sound s p q l i w u r j : Step s p q (l,i) w u r j ->
  forall x y, service u r j x y ->
  service s p q (encode l i *> x) (tape_of w y).
Proof.
  intros U x y (z & F & G). inversion U as [s0 p0 q0 l0 i0 h0 c H R M]; subst.
  rewrite lpow_add in F. destruct (sideRLs_split F) as (a & I & J).
  destruct (rewrite_spec _ _ _ _ _ _ R M) as (_ & _ & _ & T).
  eexists. split; [exact (lift (turns _ _ _ _ _ i q (normal l) H) I)|].
  destruct s0; exact (T a z y J G).
Qed.

Lemma tape_cat w v x : tape_of (w++v) x = tape_of w (tape_of v x).
Proof. induction w as [|[l i] w IH]; cbn; [reflexivity|now rewrite IH]. Qed.

Theorem walk_sound s p q xs ys u r j : Walk s p q xs ys u r j ->
  forall x y, service u r j x y ->
  service s p q (tape_of xs x) (tape_of ys y).
Proof.
  induction 1; intros x y K; [exact K|].
  rewrite tape_cat. exact (step_sound _ _ _ _ _ _ _ _ _ H _ _ (IHWalk _ _ K)).
Qed.

Lemma cat_factor f w u : factor f (w++u) = factor f w*factor f u.
Proof.
  induction w as [|[l i] w IH]; cbn [app factor]; [lia|]. rewrite IH. nia.
Qed.
Lemma cat_full w u :
  full (w++u) = full w*factor output u + factor radix w*full u.
Proof.
  induction w as [|[l i] w IH]; cbn [app full factor]; [lia|].
  rewrite cat_factor, IH. nia.
Qed.

Lemma step_ratio s p q x w u r j : Step s p q x w u r j ->
  exists k, alpha u * factor radix w * output (fst x) * 4^k =
    alpha s * radix (fst x) * factor output w.
Proof.
  destruct 1. destruct (execute_factor c p) as (A & B & _).
  rewrite B, A. exact (rule_mass _ _ _ _ _ H0).
Qed.

Theorem walk_ratio s p q xs ys u r j : Walk s p q xs ys u r j ->
  exists k, alpha u*factor radix ys*factor output xs*4^k =
    alpha s*factor radix xs*factor output ys.
Proof.
  induction 1; [exists 0;nia|].
  destruct (step_ratio _ _ _ _ _ _ _ _ H) as (a & A).
  destruct IHWalk as (b & B).
  exists (a+b). cbn [fst] in A. cbn [factor]. rewrite !cat_factor, Nat.pow_add_r.
  apply (f_equal (Nat.mul (factor radix xs*factor output ys))) in A.
  apply (f_equal (Nat.mul (factor radix w*output l*4^a))) in B. nia.
Qed.

Lemma step_le s p q l i w u r j : Step s p q (l,i) w u r j ->
  alpha u*factor radix w*output l <= alpha s*radix l*factor output w.
Proof.
  intro U. destruct (step_ratio _ _ _ _ _ _ _ _ U) as (a & A).
  cbn [fst] in A. pose proof (Nat.pow_nonzero 4 a). nia.
Qed.

Definition bills s p q := 56*(p+flag s)+7*q*alpha s.
Definition spent w s p q := 8*full w + bills s p q * factor radix w.

Lemma step_price s p q l i w u r j : Step s p q (l,i) w u r j ->
  spent w u r j <= (bills s p q+alpha s*(tax l+7*i))*factor output w.
Proof.
  intro U. pose proof (step_le _ _ _ _ _ _ _ _ _ U) as M.
  inversion U as [s0 p0 q0 l0 i0 h0 c H R L]; subst.
  pose proof (local_price _ _ _ _ _ _ R L) as A. cbn zeta in A.
  pose proof (Nat.div_mod (i+q) (radix l) ltac:(lia)) as B.
  apply (f_equal (Nat.mul (alpha (active s0)*factor output (written (execute c p))))) in B.
  apply (Nat.mul_le_mono_l _ _ ((i+q)/radix l)) in M.
  unfold scale,phase in A. unfold spent,bills,passed. nia.
Qed.

Theorem walk_price s p q xs ys u r j : Walk s p q xs ys u r j ->
  spent ys u r j * factor output xs <=
  (bills s p q * factor output xs + alpha s * full xs) * factor output ys.
Proof.
  induction 1; [unfold spent; cbn [full factor]; nia|].
  pose proof (step_price _ _ _ _ _ _ _ _ _ H) as A.
  pose proof (step_le _ _ _ _ _ _ _ _ _ H) as B.
  apply (Nat.mul_le_mono_r _ _ (factor output xs * factor output ys * output l)) in A.
  apply (Nat.mul_le_mono_r _ _ (full xs * factor output ys)) in B.
  apply (Nat.mul_le_mono_r _ _ (factor radix w * output l)) in IHWalk.
  unfold spent in *. cbn [full factor]. rewrite cat_full, !cat_factor. nia.
Qed.

Lemma cat_clean w v a f :
  clean (w++v) a f <-> clean w a (fun b => clean v b f).
Proof.
  revert a. induction w as [|[l i] w IH]; intros; cbn; [tauto|].
  rewrite IH. tauto.
Qed.

Lemma clean_impl w a f (g:bool -> Prop) :
  clean w a f -> (forall b, f b -> g b) -> clean w a g.
Proof.
  revert a. induction w as [|[l i] w IH]; cbn [clean]; intros a K L; [auto|].
  destruct K. split; [assumption|]. eauto.
Qed.

Theorem walk_clean s p q xs ys u r j : Walk s p q xs ys u r j ->
  forall a, admits a (Nat.even p) s ->
    clean ys a (fun b => admits b (Nat.even r) u).
Proof.
  induction 1; intros a F; [exact F|].
  apply cat_clean. inversion H as [s0 p0 q0 l0 i0 h0 c V R L]; subst.
  eapply clean_impl; [eapply rule_clean; [exact R|exact L|destruct s0;exact F]|].
  exact IHWalk.
Qed.

Lemma cat_narrow w v x y : narrow w x y ->
  narrow v (x*factor radix w) (y*factor output w) -> narrow (w++v) x y.
Proof.
  revert x y. induction w as [|[l i] w IH]; intros x y (L & N) K; cbn [factor] in K.
  - now rewrite !Nat.mul_1_r in K.
  - split; [assumption|]. apply IH; [assumption|]. now rewrite <- !Nat.mul_assoc.
Qed.

Lemma first_cut w x y : narrow w x y -> x<=y.
Proof. destruct w; intros [L _]; exact L. Qed.

Theorem walk_narrow s p q xs ys u r j : Walk s p q xs ys u r j ->
  forall x y a b, 0<b -> x*b*alpha s<=a*y -> narrow xs a b -> narrow ys x y.
Proof.
  induction 1; intros x y a b B L N.
  - destruct N as [F _]. split; [destruct s; cbn [alpha] in *; nia|auto].
  - destruct N as (D & V). pose proof (first_cut _ _ _ V) as F.
    apply cat_narrow.
    + inversion H as [s0 p0 q0 l0 i0 h0 c W R K]; subst.
      eapply rule_narrow; [exact R| |]; unfold scale.
      * nia.
      * apply (Nat.mul_le_mono_r _ _ (radix l)) in L.
        apply (Nat.mul_le_mono_r _ _ y) in F. nia.
    + refine (IHWalk _ _ (a*radix l) (b*output l) ltac:(destruct (positive l); nia) _ V).
      pose proof (step_le _ _ _ _ _ _ _ _ _ H) as A.
      apply (Nat.mul_le_mono_l _ _ (x*b)) in A.
      apply (Nat.mul_le_mono_r _ _ (radix l*factor output w)) in L. nia.
Qed.

End Scan.

Module Import Funds.
(* k is the reciprocal old weight.  The output weight is 1/(k*r*alpha s).
   The last 8 units reserve 1/(12r) for all later free N's combined. *)
(* A strict reserve when the final normalized denominator is 8*4.
   Without this bit of slack the P entrance would allow 22 calls. *)
Definition margin k r x y := x<=y /\ (k=8 -> r=4 -> x<y).
Definition funds C s p k r v Z :=
  margin k r (alpha s*((C*r+8)*k*v + 96*r*Z) + 96*flag s*v) (96*p*v).
Definition debit_ok s k r g z h0 k' :=
  margin k' (r*g) (96*g*h0 + 8*alpha s*k) (96*g*(alpha s*r*z+flag s) + 8*alpha s*k*g).

Lemma spend C s p k r v z Z x y k' g h0 :
  0<C -> 0<k' -> 0<r -> 0<v -> 0<x -> 0<y -> 0<g -> k*y=k'*x ->
  funds C s p k r (y*v) (z*y*v+x*Z) ->
  debit_ok s k r g z h0 k' ->
  h0<p /\ margin k' (r*g) (alpha s*x*((C*(r*g)+8)*k'*v+96*(r*g)*Z))
        (96*g*(p-h0)*y*v).
Proof.
  unfold funds,debit_ok. intros A K R V X Y G D [F _] [H H1].
  apply (Nat.mul_le_mono_r _ _ g) in F.
  apply (Nat.mul_le_mono_r _ _ (y*v)) in H.
  apply (f_equal (Nat.mul (alpha s*(C*(r*g)+8)*v))) in D.
  assert (0<alpha s) by (destruct s; cbn; lia).
  set (N := alpha s*x*((C*(r*g)+8)*k'*v+96*(r*g)*Z)).
  assert (L : N+96*g*h0*y*v <= 96*g*p*y*v) by (unfold N; lia).
  assert (0<N).
  { unfold N. apply Nat.mul_pos_pos; [nia|].
    apply Nat.add_pos_l. repeat apply Nat.mul_pos_pos; lia. }
  split.
  - assert (p<=h0 \/ h0<p) as [T|T] by lia; [|exact T].
    apply (Nat.mul_le_mono_r _ _ (96*g*y*v)) in T. lia.
  - rewrite Nat.mul_sub_distr_l, !Nat.mul_sub_distr_r. split; [lia|].
    intros I J. specialize (H1 I J).
    apply (proj1 (Nat.mul_lt_mono_pos_r _ _ _ (Nat.mul_pos_pos _ _ Y V))) in H1.
    unfold N in *. lia.
Qed.

Lemma replenish C s p k r v Z x y g h0 u p' d f :
  0<y -> 0<g -> 0<f -> 0<d -> flag u<p' ->
  margin k r (alpha s*x*((C*r+8)*k*v+96*r*Z)) (96*g*(p-h0)*y*v) ->
  alpha u*f*y*g = alpha s*x*d ->
  (p-h0)*d <= (p'-flag u)*f -> funds C u p' k r v Z.
Proof.
  intros Y G F D L [A A1] M H. unfold funds.
  apply (Nat.mul_le_mono_r _ _ d) in A.
  apply (f_equal (Nat.mul ((C*r+8)*k*v+96*r*Z))) in M.
  apply (Nat.mul_le_mono_r _ _ (96*g*y*v)) in H.
  assert (G1 : 0<f*y*g) by (repeat apply Nat.mul_pos_pos; assumption).
  split.
  - apply (proj2 (Nat.mul_le_mono_pos_r _ _ _ G1)).
    replace p' with (p'-flag u+flag u) by lia. lia.
  - intros I J. specialize (A1 I J).
    apply (proj1 (Nat.mul_lt_mono_pos_r _ _ _ D)) in A1.
    apply (proj2 (Nat.mul_lt_mono_pos_r _ _ _ G1)).
    replace p' with (p'-flag u+flag u) by lia. lia.
Qed.

Definition toll (strict:bool) prev l :=
  (if strict then 1 else 2)*unitZ (isT prev) l.

Inductive Layout : bool -> Shape -> nat -> list Letter -> nat -> Prop :=
| finish strict prev k : 8<=k -> Layout strict prev k [] 0
| item strict rest prev k k' l i xs Z :
    i<radix l -> 8<=k -> (isT prev=true -> 16<=k) ->
    k*output l=k'*radix l ->
    (isT prev=true \/ (strict=true /\ marked prev=true) ->
       isT l=true \/ Nat.even i=false) ->
    (rest=true -> strict=true) ->
    Layout rest l k' xs Z ->
    Layout strict prev k ((l,i)::xs)
      (toll strict prev l*output l*factor output xs+radix l*Z).

Definition linked strict prev s q r :=
  (r=1 \/ 4<=r) /\
  (isT prev=true -> s=true) /\
  (marked prev=true -> Nat.even q=true) /\
  (r=1 -> strict=true -> s=true -> marked prev=true).

Lemma T_marked l : isT l=true -> marked l=true.
Proof. destruct l; [reflexivity|discriminate..]. Qed.
Lemma T_out s l i h0 c : Rule s l i h0 c -> isT l=true -> exit_mode c=P.
Proof. destruct 1; [reflexivity|reflexivity|discriminate..]. Qed.
Lemma min_unit s l i : zmin s l i<=unitZ false l.
Proof.
  unfold zmin. destruct l; cbn [unitZ]; try lia. destruct (andb _ _); lia.
Qed.

Lemma after_phase prev s q r strict l i :
  linked strict prev s q r ->
  (isT prev=true \/ (strict=true /\ marked prev=true) ->
     isT l=true \/ Nat.even i=false) ->
  (isT prev=true -> s=true /\ (isT l=true \/ Nat.even (phase l i q)=false)) /\
  (r=1 -> strict=true -> cold s l (phase l i q)).
Proof.
  intros (_ & T & E & B) F. split.
  - intro K. split; [auto|].
    unfold phase. destruct (even_rem (i+q) l) as [A|A]; [auto|].
    rewrite A, Nat.even_add, (E (T_marked _ K)).
    destruct (F (or_introl K)) as [L|L]; [auto|rewrite L;auto].
  - intros R S. apply (cold_adjust _ _ _ (marked prev)); auto.
Qed.

Lemma basic_charge strict prev s r l i h0 c :
  Rule s l i h0 c -> (r=1 \/ 4<=r) ->
  (r=1 -> strict=true -> cold s l i) ->
  isT prev=false \/ l<>Relay ->
  need s l i <= flag (active s)+scale s*r*toll strict prev l.
Proof.
  intros U D B W. unfold toll.
  assert (unitZ (isT prev) l = unitZ false l) as ->.
  { destruct W as [->|W]; [reflexivity|]. destruct l; congruence || reflexivity. }
  pose proof (rule_need _ _ _ _ _ U).
  destruct (Nat.eq_dec (freeN s l i) 0) as [F|F].
  - rewrite F in H. pose proof (min_unit s l i).
    assert (l=Twice \/ (if heated s i then 2 else 1) <= r*(if strict then 1 else 2)).
    { destruct strict.
      - destruct D as [->|D]; [destruct (B eq_refl eq_refl) as [->|K];auto|].
        all: destruct (heated s i); auto; right; lia.
      - right. destruct (heated s i); lia. }
    destruct H1 as [->|L]; [cbn [need]; destruct s; cbn; lia|].
    apply (Nat.mul_le_mono_r _ _ (scale s*unitZ false l)) in L.
    apply (Nat.mul_le_mono_l _ _ ((if heated s i then 2 else 1)*scale s)) in H0. lia.
  - destruct l,s,i as [|[|i]]; try solve [contradiction F;reflexivity].
    destruct strict; cbn; lia.
Qed.

Lemma strict_charge strict prev s l i h0 c :
  Rule s l i h0 c -> l<>Twice -> isT prev=false \/ l<>Relay ->
  need s l i < flag (active s)+scale s*4*toll strict prev l.
Proof.
  intros U V W. unfold toll.
  assert (unitZ (isT prev) l = unitZ false l) as ->.
  { destruct W as [->|W]; [reflexivity|]. destruct l; congruence || reflexivity. }
  assert (0<unitZ false l) as J.
  { destruct l; try contradiction; cbn [unitZ]; try lia.
    pose proof (zbox_ge m b). pose proof (Nat.pow_nonzero 2 m). lia. }
  pose proof (rule_need _ _ _ _ _ U).
  assert (freeN s l i <= 1) by (destruct s,l,i as [|[|i]];cbn [freeN];lia).
  pose proof (min_unit s l i). destruct (heated s i),s,strict;
    unfold scale in *; cbn [alpha active] in *; lia.
Qed.

Lemma can_pay strict prev s r l i h0 c k g k' :
  Rule s l i h0 c -> (r=1 \/ 4<=r) ->
  (r=1 -> strict=true -> cold s l i) ->
  (isT prev=true -> s=true /\ (isT l=true \/ Nat.even i=false)) ->
  (isT prev=true -> 16<=k) -> 1<=g ->
  mass c*output l*g=scale s*radix l*den c ->
  8<=k -> k*output l=k'*radix l ->
  debit_ok (active s) k r g (toll strict prev l) (need s l i) k'.
Proof.
  intros R D B T K G M J A. unfold debit_ok.
  assert ((isT prev=false \/ l<>Relay) \/ (isT prev=true /\ l=Relay)) as [F|[F ->]].
  { destruct (isT prev),l; intuition discriminate. }
  - pose proof (basic_charge _ _ _ _ _ _ _ _ R D B F).
    unfold scale in H. apply (Nat.mul_le_mono_l _ _ (96*g)) in H.
    assert (0<alpha (active s)*k) by (destruct s; cbn [active alpha]; lia).
    split; [nia|]. intros I E. destruct (Nat.eq_dec g 1) as [->|N].
    + rewrite Nat.mul_1_r in E. subst r.
      assert (l<>Twice) by (intro;subst;cbn [radix output] in A;lia).
      pose proof (strict_charge strict prev _ _ _ _ _ R H1 F). unfold scale in *. lia.
    + nia.
  - destruct (T F) as (-> & [L|L]); [discriminate|].
    inversion R; subst; [discriminate|].
    cbn in M. specialize (K F). unfold toll. rewrite F. cbn [radix output] in A.
    split; [destruct strict; cbn [need active flag alpha unitZ Nat.even]; nia|lia].
Qed.

Lemma stay_linked strict rest s r l i h0 c g u n :
  Rule s l i h0 c -> (r=1 \/ 4<=r) ->
  (r=1 -> strict=true -> cold s l i) -> (rest=true -> strict=true) ->
  (g=1 \/ 4<=g) -> mass c*output l*g=scale s*radix l*den c ->
  exit_mode c=active u -> linked rest l u (n*output l+h0) (r*g).
Proof.
  intros R D B V G M E. unfold linked. repeat split.
  - destruct D,G; [left|right..]; nia.
  - intro T. rewrite (T_out _ _ _ _ _ R T) in E. destruct u; [reflexivity|discriminate].
  - intro A. exact (rule_even _ _ _ _ _ R A n).
  - intros L S U. subst u. assert (r=1 /\ g=1) as [-> ->] by nia.
    rewrite Nat.mul_1_r in M.
    pose proof (rule_same _ _ _ _ _ R M ltac:(rewrite E;discriminate)) as I.
    rewrite E in I. eapply same_to_P; [exact I|exact (B eq_refl (V S))].
Qed.

Lemma factor_pos f : (forall l, 0<f l) -> forall w, 0<factor f w.
Proof.
  intros F w. induction w as [|[l i] w IH]; cbn [factor]; [lia|].
  apply Nat.mul_pos_pos; auto.
Qed.
Lemma layout_bound strict prev k w Z : Layout strict prev k w Z -> 8<=k.
Proof. destruct 1; assumption. Qed.

Definition complete C xs s p q k r :=
  exists vs ws ys u p' q', xs=vs++ws /\ Walk (active s) p q vs ys u p' q' /\
    (u=Plain \/ (ws=[] /\ exists k' r',
       k*factor output vs=k'*factor radix vs /\
       k*r*scale s*factor output ys=k'*r'*alpha u*factor radix ys /\
       funds C u p' k' r' 1 0)).

Lemma four_gap j : 4^j=1 \/ 4<=4^j.
Proof. destruct j; [left;reflexivity|]. pose proof (Nat.pow_nonzero 4 j).
  right. rewrite Nat.pow_succ_r'; lia. Qed.

Lemma denom_shift s l c g k k' p :
  k*output l=k'*radix l -> mass c*output l*g=scale s*radix l*den c ->
  let r:=execute c p in
  k'*g*alpha (mode r)*factor radix (written r)=k*scale s*factor output (written r).
Proof.
  intros K M r. unfold r.
  destruct (execute_factor c p) as (A & B & _).
  rewrite A, <- Nat.mul_assoc, B.
  pose proof (positive l). apply (Nat.mul_cancel_r _ _ (output l) ltac:(lia)).
  apply (f_equal (Nat.mul k')) in M. apply (f_equal (Nat.mul (scale s*den c))) in K. lia.
Qed.

Lemma extend C xs s p q k r l i w t1 p1 q1 k1 g :
  Step (active s) p q (l,i) w (active t1) p1 q1 ->
  k*output l=k1*radix l ->
  k1*g*scale t1*factor radix w=k*scale s*factor output w ->
  complete C xs t1 p1 q1 k1 (r*g) -> complete C ((l,i)::xs) s p q k r.
Proof.
  intros A B D (vs & ws & ys & u & p' & q' & -> & U & K).
  exists ((l,i)::vs),ws,(w++ys),u,p',q'. split; [reflexivity|].
  split; [eapply next; eassumption|].
  destruct K as [->|(-> & k' & r' & L & M & F)]; [auto|].
  right. split; [reflexivity|]. exists k',r'. cbn [factor].
  rewrite !cat_factor. split.
  - apply (f_equal (Nat.mul (factor output vs))) in B.
    apply (f_equal (Nat.mul (radix l))) in L. lia.
  - split; [|exact F].
    apply (f_equal (Nat.mul (r*factor output ys))) in D.
    apply (f_equal (Nat.mul (factor radix w))) in M. lia.
Qed.

Theorem funded_scan C strict prev k xs Z : Layout strict prev k xs Z ->
  forall s p q r, 0<C -> linked strict prev s q r ->
  funds C (active s) p k r (factor output xs) Z -> complete C xs s p q k r.
Proof.
  induction 1 as [strict prev k A|strict rest prev k k' l i xs Z I B T K F V X IH];
    intros s p q r A0 L W.
  - exists (@nil Letter),(@nil Letter),(@nil Letter),(active s),p,q. split; [reflexivity|]. split; [constructor|].
    right. split; [reflexivity|]. exists k,r. auto.
  - destruct (positive l) as [J O].
    destruct (rule_total s l (phase l i q) ltac:(apply Nat.mod_upper_bound;lia))
      as (h0 & c & U).
    destruct (rule_mass _ _ _ _ _ U) as [j M].
    destruct (after_phase _ _ _ _ _ _ _ L F) as (Y & D).
    pose proof (proj1 L) as R. pose proof (four_gap j) as G.
    pose proof (can_pay _ _ _ _ _ _ _ _ _ (4^j) k' U R D Y T ltac:(lia) M B K) as E.
    pose proof (layout_bound _ _ _ _ _ X).
    pose proof (factor_pos output (fun l => proj2 (positive l)) xs).
    destruct (spend C (active s) p k r (factor output xs) (toll strict prev l) Z (radix l)
      (output l) k' (4^j) _ A0 ltac:(lia) ltac:(lia)
      ltac:(lia) J O ltac:(lia) K W E) as (Hpay & S).
    pose proof (read_word s p q l i _ _ I U Hpay) as A.
    pose proof (denom_shift s l c (4^j) k k' p K M) as N. cbn zeta in N.
    destruct (rewrite_spec _ _ _ _ _ _ U Hpay) as (_ & P0 & P1 & _).
    destruct (execute_factor c p) as (J1 & J2 & J3).
    pose proof M as M0. rewrite <- J1, <- J2 in M.
    pose proof (factor_pos radix (fun l => proj1 (positive l)) (written (execute c p))) as X0.
    pose proof (replenish _ _ _ _ _ _ _ _ _ (4^j) _ _ _ _ _ O ltac:(lia) X0 (factor_pos output (fun l => proj2 (positive l)) (written (execute c p))) P0 S M P1) as Z0.
    destruct (mode (execute c p)) as [| |] eqn:U0.
    + refine (extend _ _ _ _ _ _ _ _ _ _ true _ _ _ _ A K N (IH true _ _ _ A0 _ Z0)).
      exact (stay_linked _ _ _ _ _ _ _ _ _ true _ U R D V G M0 (eq_sym J3)).
    + refine (extend _ _ _ _ _ _ _ _ _ _ false _ _ _ _ A K N (IH false _ _ _ A0 _ Z0)).
      exact (stay_linked _ _ _ _ _ _ _ _ _ false _ U R D V G M0 (eq_sym J3)).
    + exists [(l,i)],xs,(written (execute c p)++[]),Plain, (remain (execute c p)),
        (passed l i q+h0). split; [reflexivity|].
      split; [eapply next; [exact A|constructor]|auto].
Qed.

Definition dyadic k := exists j, k=2^j.
Lemma cut k l : dyadic k -> 8*radix l <= k*output l ->
  exists k', dyadic k' /\ 8<=k' /\ k*output l=k'*radix l.
Proof.
  assert (dyadic (radix l) /\ dyadic (output l)) as [[a X] [b Y]].
  { destruct l; cbn [radix output].
    - split; [exists 0|exists 1]; reflexivity.
    - split; [exists 1|exists 0]; reflexivity.
    - split; exists 1; reflexivity.
    - split; [exists (2+m);rewrite Nat.pow_add_r;reflexivity|].
      destruct b; [exists 1|exists 0]; reflexivity. }
  intros [d ->] K. rewrite X,Y,<- Nat.pow_add_r in *.
  assert (a<=d+b) by (apply Nat.pow_le_mono_r_iff with (a:=2); lia).
  exists (2^(d+b-a)). split; [eexists; reflexivity|].
  assert (2^(d+b) = 2^(d+b-a)*2^a) as E by (rewrite <- Nat.pow_add_r; f_equal; lia).
  pose proof (Nat.pow_nonzero 2 a). split; [nia|exact E].
Qed.

Lemma cancel_narrow w x y z : 0<z -> narrow w (x*z) (y*z) -> narrow w x y.
Proof.
  revert x y. induction w as [|[l i] w IH]; intros x y Z (L & M); split; try lia; try nia.
  apply IH; [assumption|].
  replace (x*radix l*z) with (x*z*radix l) by nia.
  replace (y*output l*z) with (y*z*output l) by nia. assumption.
Qed.

Definition wide k l := 8<=k /\ (isT l=true -> 16<=k) /\ dyadic k.
Lemma cut_tail k l i xs : dyadic k -> narrow ((l,i)::xs) 8 k ->
  exists k', k*output l=k'*radix l /\ wide k' l /\ narrow xs 8 k'.
Proof.
  intros D (A & B).
  destruct (cut k l D (first_cut _ _ _ B)) as (k' & F & L & E).
  exists k'. split; [exact E|]. split.
  - split; [exact L|]. split; [|exact F]. destruct l; cbn [output radix] in E; try discriminate;lia.
  - rewrite E in B. apply (cancel_narrow _ _ _ (radix l)); [apply positive|exact B].
Qed.

Fixpoint loose prev (xs:list Letter) :=
  match xs with
  | [] => True
  | (l,i)::w => (isT prev=true -> isT l=true \/ Nat.even i=false) /\ loose l w
  end.
Fixpoint final prev (xs:list Letter) :=
  match xs with [] => prev | (l,_)::w => final l w end.

Lemma start_scan C xs strict Z : Layout strict Twice 32 xs Z ->
  0<C -> (C+8)*factor output xs+3*Z<=96*factor output xs ->
  complete C xs true 32 0 32 1.
Proof.
  intros U A K. eapply funded_scan; [exact U|assumption| |].
  - unfold linked. cbn. intuition.
  - unfold funds. change (alpha (active true)) with 1. change (flag (active true)) with 0. split; lia.
Qed.

Definition header : list Letter := repeat (Twice,0) 5.

Lemma pass_T n p : 0<p ->
  Walk P p 0 (repeat (Twice,0) n) (repeat (Twice,0) n) P (p*2^n) 0.
Proof.
  revert p. induction n; intros p H.
  - rewrite Nat.pow_0_r, Nat.mul_1_r. constructor.
  - cbn [repeat]. rewrite Nat.pow_succ_r', Nat.mul_assoc.
    refine (next _ _ _ _ _ [(Twice,0)] P (p*2) 0 _ _ _ _ _ _ (IHn (p*2) ltac:(lia))).
    replace (p*2) with (p/radix Twice*output Twice) by (cbn [radix output]; now rewrite Nat.div_1_r).
    exact (read_word true p 0 Twice 0 0 _ Nat.lt_0_1 RPT H).
Qed.

Lemma walk_cat s p q xs ys u p' q' vs ws v r j :
  Walk s p q xs ys u p' q' -> Walk u p' q' vs ws v r j ->
  Walk s p q (xs++vs) (ys++ws) v r j.
Proof.
  induction 1; intro K; [exact K|].
  cbn [app]. rewrite <- app_assoc. eapply next; eauto.
Qed.
Lemma enter xs ys u p q : Walk P 32 0 xs ys u p q ->
  Walk P 1 0 (header++xs) (header++ys) u p q.
Proof. exact (walk_cat _ _ _ _ _ _ _ _ _ _ _ _ _ (pass_T 5 1 Nat.lt_0_1)). Qed.

Definition seed : list Letter := [(Relay,1); (Digit,1); (Twice,0)].
Lemma seed_num : exists x, Num 0 29 x /\ start=tape_of (header++seed) x.
Proof.
  eexists. split; [exact (NO _ _ _ (NE _ _ _ (NO _ _ _ NA3)))|reflexivity].
Qed.

Theorem body_sound xs ys u p q x y :
  Walk P 32 0 xs ys u p q -> service u p q x y ->
  run 1 (bp *> tape_of (header++xs) x) (tape_of (header++ys) y).
Proof.
  intros A B. destruct (walk_sound _ _ _ _ _ _ _ _ (enter _ _ _ _ _ A) x y B)
    as (z & L & R). inversion L; subst. exact R.
Qed.

End Funds.

Module Import Ledger.

Local Notation num := (factor radix).
Local Notation deno := (factor output).

Definition admissible strict prev l i :=
  isT prev=true \/ (strict=true /\ marked prev=true) ->
    isT l=true \/ Nat.even i=false.
Definition rate (strict:bool) := if strict then 1 else 4.
Definition zrate strict prev l := rate strict * unitZ (isT prev) l.

(* A single change of tariff: after the clean prefix, count Z fourfold. *)
Inductive Band : bool -> Shape -> list Letter -> bool -> nat -> Prop :=
| stop a prev : Band a prev [] a 0
| more a b d prev l i xs Z : admissible a prev l i ->
    (b=true -> a=true) -> Band b l xs d Z ->
    Band a prev ((l,i)::xs) d
      (zrate a prev l*output l*deno xs+radix l*Z).

Definition track a prev s q r :=
  (r=1 \/ 4<=r) /\
  (isT prev=true -> s=P) /\
  (marked prev=true -> Nat.even q=true) /\
  (r=1 -> a=true -> s=P -> marked prev=true).

Definition reserveZ a prev s := hold (andb a (slot prev)) s.
Definition ratio s l w u g :=
  alpha u*num w*output l*g=alpha s*radix l*deno w.

Lemma at_entry a prev s q r :
  track a prev (active s) q r -> linked a prev s q r.
Proof.
  unfold track,linked. destruct s; cbn [active]; intuition congruence.
Qed.

Lemma advance a b prev s p q l i w u p' q' r g :
  Step s p q (l,i) w u p' q' -> track a prev s q r ->
  admissible a prev l i -> (b=true -> a=true) ->
  (g=1 \/ 4<=g) -> ratio s l w u g -> track b l u q' (r*g).
Proof.
  intros U L A B G M.
  inversion U as [t p0 q0 f n h0 c V R K]; subst.
  destruct (execute_factor c p) as (X & Y & E).
  unfold ratio in M. rewrite Y, X in M. rewrite E.
  destruct (after_phase _ _ _ _ _ _ _ (at_entry _ _ _ _ _ L) A) as (_ & F).
  destruct L as (D & _). unfold track. repeat split.
  - destruct D,G; [left|right..]; nia.
  - exact (T_out _ _ _ _ _ R).
  - intro J. exact (rule_even _ _ _ _ _ R J _).
  - intros I S H. assert (r=1 /\ g=1) as [-> ->] by nia.
    rewrite Nat.mul_1_r in M.
    pose proof (rule_same _ _ _ _ _ R M ltac:(congruence)) as Z.
    rewrite H in Z. exact (same_to_P _ _ _ _ Z (F eq_refl (B S))).
Qed.

Lemma tariff a prev s q r l i : track a prev (active s) q r ->
  admissible a prev l i -> zmin s l (phase l i q) <= unitZ (isT prev) l.
Proof.
  intros L A. destruct (after_phase _ _ _ _ _ _ _ (at_entry _ _ _ _ _ L) A) as (T & _).
  destruct (isT prev) eqn:E; [|apply min_unit].
  destruct (T eq_refl) as (-> & [H|H]).
  - destruct l; try discriminate. reflexivity.
  - unfold zmin. rewrite H. reflexivity.
Qed.

Lemma opening a prev s q r l i : track a prev (active s) q r ->
  admissible a prev l i ->
  flag (active s) + (if a then debit s l (phase l i q) else 0) <= reserveZ a prev (active s).
Proof.
  intros L A. destruct a,s; unfold reserveZ;
    cbn [active flag hold andb debit]; try lia.
  destruct (slot prev) eqn:E; [destruct (phase l i q),l;cbn;lia|].
  assert (marked prev=true) as M by (unfold marked; now rewrite E).
  destruct (cold_adjust true l i (marked prev) q ltac:(auto)
    (proj1 (proj2 (proj2 L))) ltac:(intro;apply A;auto)) as [H| ->]; [|reflexivity].
  change (Nat.even (phase l i q)=false) in H.
  destruct (phase l i q),l; cbn; try lia; discriminate.
Qed.

Lemma step_fee a b prev s p q l i w u p' q' r after :
  Step s p q (l,i) w u p' q' -> track a prev s q r ->
  admissible a prev l i -> (b=true -> a=true) ->
  2*(structure after w+reserveZ b l u*num w) <=
    (2*reserveZ a prev s+r*alpha s*zrate a prev l)*deno w.
Proof.
  intros U L A B. inversion U as [t p0 q0 f n h0 c V R K]; subst.
  pose proof (tariff _ _ _ _ _ _ _ L A) as T.
  pose proof (opening _ _ _ _ _ _ _ L A) as O.
  pose proof (execute_fee (andb a (slot l)) c p after) as W.
  cbn zeta in W. rewrite (proj1 (execute_factor c p)).
  assert (reserveZ b l (mode (execute c p)) <= hold (andb a (slot l)) (mode (execute c p))).
  { unfold reserveZ. destruct a,b; try discriminate (B eq_refl); try reflexivity.
    destruct (mode (execute c p)),(slot l); cbn;lia. }
  apply (Nat.mul_le_mono_r _ _ (num (written (execute c p)))) in H.
  destruct (rule_fee _ _ _ _ _ R) as (D & F).
  destruct (after_phase _ _ _ _ _ _ _ (at_entry _ _ _ _ _ L) A) as (_ & C).
  assert (Y : (if a then (if heated t (phase l i q) then 4 else 1) else 2)
    * zmin t l (phase l i q) <= r*zrate a prev l).
  { unfold zrate. destruct L as [J _]. destruct a; cbn [rate].
    - destruct J as [->|J].
      + destruct (C eq_refl eq_refl) as [->| ->]; [lia|cbn [zmin unitZ];lia].
      + destruct (heated _ _); nia.
    - nia. }
  apply (Nat.mul_le_mono_r _ _ (alpha (active t)*den c)) in Y.
  apply (Nat.mul_le_mono_r _ _ (den c)) in O.
  unfold scale in D,F. destruct a; cbn [andb] in *; lia.
Qed.

Lemma band_decrease a prev xs d Z : Band a prev xs d Z -> d=true -> a=true.
Proof. induction 1; auto. Qed.

Definition flow (fine:bool) s q := if fine then q+flag s else q.
Definition coeff (fine d:bool) := if fine then (if d then 17 else 24) else 96.

Lemma convert l i q h0 : i<radix l ->
  28*(passed l i q+h0)*radix l + 28*phase l i q*output l =
  28*(i+q)*output l + 28*h0*radix l.
Proof.
  intro V. unfold passed,phase.
  pose proof (f_equal (Nat.mul (output l)) (Nat.div_mod (i+q) (radix l) ltac:(lia))). lia.
Qed.

Lemma step_flux fine a d prev s p q l i w u p' q' r g :
  Step s p q (l,i) w u p' q' -> track a prev s q r ->
  admissible a prev l i -> (d=true -> a=true) ->
  ratio s l w u g -> (fine=true -> r*g=1 /\ u<>Plain) ->
  28*flow fine u q'*radix l <=
    (28*flow fine s q+4*(tax l+7*i)+coeff fine d*zrate a prev l)*output l.
Proof.
  intros U L A B M F. inversion U as [t p0 q0 f n h0 c V R K]; subst.
  pose proof (tariff _ _ _ _ _ _ _ L A) as T.
  pose proof (convert l i q h0 V) as J.
  destruct fine; cbn [flow coeff].
  - destruct (F eq_refl) as [E D]. assert (r=1 /\ g=1) as [-> ->] by (destruct r,g;nia).
    destruct (execute_factor c p) as (X & Y & H).
    unfold ratio in M. rewrite Y, X, Nat.mul_1_r in M. rewrite H in D |- *.
    pose proof (same_flux _ _ _ _ _ (rule_same _ _ _ _ _ R M D)) as G.
    destruct (after_phase _ _ _ _ _ _ _ (at_entry _ _ _ _ _ L) A) as (_ & C).
    assert ((if heated t (phase l i q) then 96 else 17)*zmin t l (phase l i q)
      <= (if d then 17 else 24)*zrate a prev l) as Z.
    { unfold zrate. destruct a; cbn [rate].
      - destruct (C eq_refl eq_refl) as [->| ->]; destruct d; cbn [zmin unitZ]; lia.
      - destruct d; [discriminate (B eq_refl)|]. destruct (heated _ _); lia. }
    apply (Nat.mul_le_mono_r _ _ (output l)) in Z. lia.
  - pose proof (rule_flux _ _ _ _ _ R).
    assert (zmin t l (phase l i q) <= zrate a prev l) as Z by
      (unfold zrate; destruct a; cbn [rate];lia).
    apply (Nat.mul_le_mono_r _ _ (output l)) in Z. lia.
Qed.

Lemma cat_structure prev w v :
  structure (isT prev) (w++v) = structure (isT prev) w*deno v +
    num w*structure (isT (final prev w)) v.
Proof.
  revert prev. induction w as [|[l i] w IH]; intro prev;
    cbn [app structure factor final]; [lia|]. rewrite IH, cat_factor. lia.
Qed.

Lemma walk_active s p q xs ys u p' q' :
  Walk s p q xs ys u p' q' -> u<>Plain -> s<>Plain.
Proof. destruct 1; [auto|]. destruct H. destruct s; discriminate. Qed.

Definition Summary s q r a prev xs ys u j R d Z :=
  r<=R /\ track d (final prev xs) u j R /\
  R*alpha u*num ys*deno xs = r*alpha s*num xs*deno ys /\
  (forall f, 2*(structure (isT f) ys+reserveZ d (final prev xs) u*num ys)*deno xs
    <= (2*reserveZ a prev s*deno xs + r*alpha s*Z)*deno ys) /\
  forall fine, (fine=true -> R=1 /\ u<>Plain) ->
    28*flow fine u j*num xs <= 28*flow fine s q*deno xs+4*full xs+coeff fine d*Z.

Theorem walk_ledger s p q xs ys u p' j : Walk s p q xs ys u p' j ->
  forall a prev r d Z, track a prev s q r -> Band a prev xs d Z ->
  exists R, Summary s q r a prev xs ys u j R d Z.
Proof.
  induction 1 as [s p q|s p q l i w t m n xs ys u p' j U W IH];
    intros a prev r d Z L I.
  - inversion I; subst. exists r. unfold Summary. cbn [factor structure full final].
    split; [lia|]. split; [exact L|]. split; [lia|]. split; intros; lia.
  - inversion I as [|a0 b d0 prev0 l0 i0 xs0 z A B D]; subst.
    destruct (step_ratio _ _ _ _ _ _ _ _ U) as [k M].
    pose proof (four_gap k) as G.
    pose proof (advance _ _ _ _ _ _ _ _ _ _ _ _ _ _ U L A B G M) as L1.
    destruct (IH _ _ _ _ _ L1 D) as (R & J & E & H & Y & F).
    exists R. unfold Summary. cbn [final factor full]. rewrite !cat_factor.
    cbn [fst] in M. split; [nia|]. split; [exact E|]. split.
    + apply (f_equal (Nat.mul (num w*output l))) in H.
      apply (f_equal (Nat.mul (r*num xs*deno ys))) in M. lia.
    + split.
      * intro f. rewrite cat_structure.
        pose proof (step_fee a b prev s p q l i w t m n r (isT f) U L A B) as P0.
        specialize (Y (final f w)).
        apply (Nat.mul_le_mono_r _ _ (output l*deno xs*deno ys)) in P0.
        apply (Nat.mul_le_mono_r _ _ (num w*output l)) in Y.
        apply (f_equal (Nat.mul (r*z*deno ys))) in M. lia.
      * intros fine K. specialize (F fine K).
        pose proof (step_flux fine a d prev s p q l i w t m n r (4^k) U L A
          (fun V => B (band_decrease _ _ _ _ _ D V)) M) as T.
        assert (fine=true -> r*4^k=1 /\ t<>Plain) as S.
        { intro V. destruct (K V) as (-> & X). split; [destruct L as [Q _];nia|].
          exact (walk_active _ _ _ _ _ _ _ _ W X). }
        specialize (T S). apply (Nat.mul_le_mono_r _ _ (deno xs)) in T.
        apply (Nat.mul_le_mono_r _ _ (radix l)) in F. lia.
Qed.

Lemma strict32 C p : 64<=C -> funds C P p 8 4 1 0 -> 23<=p.
Proof.
  intros A [_ H]. specialize (H eq_refl eq_refl). cbn [alpha flag] in H. lia.
Qed.

Lemma initial_track a : track a Twice P 0 1.
Proof. unfold track. cbn. intuition. Qed.

Lemma band_layout a prev xs d Z : Band a prev xs d Z ->
  forall k, wide k prev -> narrow xs 8 k -> Forall valid xs ->
    exists z, Layout a prev k xs z /\ z<=Z.
Proof.
  induction 1; intros k (K & L & D) N V.
  - exists 0. split; [constructor|];lia.
  - destruct (cut_tail _ _ _ _ D N) as (j & E & T & C).
    inversion V as [|? ? A B]; subst.
    destruct (IHBand j T C B) as (z & X & F).
    eexists. split.
    + eapply item; [exact A|exact K|exact L|exact E|exact H|exact H0|exact X].
    + apply (Nat.mul_le_mono_l _ _ (radix l)) in F.
      unfold zrate,toll. destruct a; cbn [rate]; lia.
Qed.

Definition limit (d:bool) := if d then 8 else 5.
Definition floorC (d:bool) := if d then 64 else 73.
Definition Body d xs :=
  Forall valid xs /\ narrow xs 8 32 /\
  (d=false -> 64*num xs<=32*deno xs) /\
  exists a Z, Band a Twice xs d Z /\ Z<=limit d*deno xs.

Theorem scan_complete d xs : Body d xs -> complete (floorC d) xs true 32 0 32 1.
Proof.
  intros (V & N & _ & a & Z & U & L).
  assert (wide 32 Twice) as W by
    (unfold wide,dyadic; split; [lia|split; [lia|exists 5;reflexivity]]).
  destruct (band_layout _ _ _ _ _ U 32 W N V) as (z & F & B).
  eapply start_scan; [exact F| |]; destruct d; cbn [limit floorC] in *; lia.
Qed.

Lemma band_loose xs : forall prev, loose prev xs ->
  Band false prev xs false (4*structure (isT prev) xs).
Proof.
  induction xs as [|[l i] xs IH]; intros prev V; [constructor|].
  destruct V as (A & B). specialize (IH l B).
  cbn [structure]. replace (4*(unitZ (isT prev) l*output l*deno xs+
      radix l*structure (isT l) xs)) with
    (zrate false prev l*output l*deno xs+radix l*(4*structure (isT l) xs))
    by (unfold zrate; cbn [rate];lia).
  apply more with (b:=false); [unfold admissible; intuition discriminate|auto|exact IH].
Qed.

Lemma band_join xs ys d Z : forall prev b,
  clean xs (marked prev) (fun _ => True) ->
  Band b (final prev xs) ys d Z ->
  exists a, Band a prev (xs++ys) d (structure (isT prev) xs*deno ys+num xs*Z).
Proof.
  induction xs as [|[l i] xs IH]; intros prev b C Y.
  - exists b. cbn [app structure factor]. rewrite Nat.mul_1_l, Nat.mul_0_l, Nat.add_0_l. exact Y.
  - destruct C as [C F]. destruct (IH l b F Y) as [e K].
    exists true. cbn [app structure factor].
    pose proof (more true e d prev l i _ _ ltac:(unfold admissible;
      intros [T|[_ T]]; apply C; auto using T_marked) ltac:(auto) K) as M.
    rewrite cat_factor in M. unfold zrate in M. cbn [rate] in M.
    match type of M with Band _ _ _ _ ?z =>
      match goal with |- Band _ _ _ _ ?v => replace v with z by lia end end. exact M.
Qed.

Lemma clean_body xs d : Forall valid xs -> narrow xs 8 32 ->
  (d=false -> 64*num xs<=32*deno xs) ->
  clean xs true (fun _ => True) -> structure true xs<=limit d*deno xs -> Body d xs.
Proof.
  intros V N D C S. split; [exact V|]. split; [exact N|]. split; [exact D|].
  destruct (band_join xs [] d 0 Twice d C (stop d _)) as (a & L).
  cbn [factor isT] in L. rewrite app_nil_r, Nat.mul_0_r, Nat.mul_1_r, Nat.add_0_r in L.
  exists a,(structure true xs). auto.
Qed.

Definition energy2 xs t0 := 2*full xs+7*t0*num xs <= 512*deno xs.
Lemma seed_body : Body true seed /\ energy2 seed 32.
Proof. split; [apply clean_body|]; unfold seed; [repeat constructor; cbn; intuition lia..|unfold energy2; vm_compute;lia]. Qed.

Definition saved ys u p q t0 :=
  16*full ys+(112*(p+flag u)+7*alpha u*(t0+2*q))*num ys<=4096*deno ys.

Lemma incoming_energy xs ys u p q t0 :
  Walk P 32 0 xs ys u p q -> energy2 xs t0 -> saved ys u p q t0.
Proof.
  intros W E. unfold saved, energy2 in *.
  pose proof (walk_price _ _ _ _ _ _ _ _ W) as H.
  destruct (walk_ratio _ _ _ _ _ _ _ _ W) as [k M].
  assert (K: alpha u*num ys*deno xs <= num xs*deno ys).
  { cbn [alpha] in M. pose proof (Nat.pow_nonzero 4 k). nia. }
  apply (Nat.mul_le_mono_r _ _ t0) in K.
  apply (Nat.mul_le_mono_r _ _ (deno ys)) in E.
  apply (proj2 (Nat.mul_le_mono_pos_r _ _ _
    (factor_pos output (fun l => proj2 (positive l)) xs))).
  unfold spent,bills in H. cbn [alpha flag] in H. lia.
Qed.

Lemma end_cut xs : forall k prev, wide k prev -> narrow xs 8 k ->
  exists j, wide j (final prev xs) /\ k*deno xs=j*num xs.
Proof.
  induction xs as [|[l i] xs IH]; intros k prev A N.
  - exists k. auto.
  - destruct (cut_tail _ _ _ _ (proj2 (proj2 A)) N) as (b & E & F & L).
    destruct (IH b l F L) as (j & J & K).
    exists j. split; [exact J|]. cbn [factor].
    apply (f_equal (Nat.mul (deno xs))) in E. apply (f_equal (Nat.mul (radix l))) in K. lia.
Qed.

Lemma op xs : 0<deno xs.
Proof. apply factor_pos. intro. apply positive. Qed.
Lemma np xs : 0<num xs.
Proof. apply factor_pos. intro. apply positive. Qed.
Lemma ap s : 0<alpha s.
Proof. destruct s;cbn;lia. Qed.

Lemma reciprocal xs ys u k r R :
  32*deno xs=k*num xs -> 32*deno ys=k*r*alpha u*num ys ->
  R*alpha u*num ys*deno xs=num xs*deno ys -> R=r.
Proof.
  intros X Y M.
  assert (0<32*alpha u*num ys*deno xs)
    by (repeat apply Nat.mul_pos_pos; auto using np,op,ap;lia).
  apply (Nat.mul_cancel_r _ _ (32*alpha u*num ys*deno xs) ltac:(lia)).
  apply (f_equal (Nat.mul (r*alpha u*num ys))) in X.
  apply (f_equal (Nat.mul (num xs))) in Y. lia.
Qed.

Lemma flux_cap d xs u j k r Z t0 :
  Z<=limit d*deno xs -> 32*deno xs=k*num xs -> energy2 xs t0 ->
  u<>Plain ->
  (forall fine, (fine=true -> r=1 /\ u<>Plain) ->
    28*flow fine u j*num xs <= 28*flow fine P 0*deno xs+4*full xs+coeff fine d*Z) ->
  t0+2*j<=4*k /\ (r=1 -> 56*(t0+2*j+2*flag u)<=145*k).
Proof.
  intros L K E A F. unfold energy2 in E. split.
  - specialize (F false ltac:(discriminate)).
    apply (proj2 (Nat.mul_le_mono_pos_r _ _ _ (np xs))).
    destruct d; cbn [flow coeff limit] in *; lia.
  - intro I. specialize (F true ltac:(auto)).
    apply (proj2 (Nat.mul_le_mono_pos_r _ _ _ (np xs))).
    destruct d; cbn [flow coeff limit flag] in *; lia.
Qed.

Record Arrival d xs ys u p q k r : Prop := {
  old_end : wide k (final Twice xs);
  copy_end : d=false -> 64<=k;
  new_end : 32*deno ys=k*r*alpha u*num ys;
  mode_info : track d (final Twice xs) u q r;
  stored : 2*(structure true ys+reserveZ d (final Twice xs) u*num ys)
               <= limit d*deno ys;
  call_cap : 7*p<=8*k*r*alpha u;
  tail_cap : forall t0, energy2 xs t0 ->
       t0+2*q<=4*k /\ (r=1 -> 56*(t0+2*q+2*flag u)<=145*k)
}.

Lemma call_limit xs ys u p q k r t0 :
  Walk P 32 0 xs ys u p q -> 32*deno ys=k*r*alpha u*num ys ->
  energy2 xs t0 -> 7*p<=8*k*r*alpha u.
Proof.
  intros W M E. pose proof (incoming_energy _ _ _ _ _ _ W E).
  unfold saved in H. apply (proj2 (Nat.mul_le_mono_pos_r _ _ _ (np ys))). lia.
Qed.

Theorem at_end d xs ys u p q k r t0 :
  Body d xs -> Walk P 32 0 xs ys u p q -> u<>Plain ->
  32*deno xs=k*num xs -> 32*deno ys=k*r*alpha u*num ys ->
  energy2 xs t0 -> Arrival d xs ys u p q k r.
Proof.
  intros (_ & N & C & a & Z & B & L) W A X Y E.
  destruct (walk_ledger _ _ _ _ _ _ _ _ W _ _ _ _ _ (initial_track a) B)
    as (R & _ & G & M & H & F).
  change (R*alpha u*num ys*deno xs = 1*1*num xs*deno ys) in M.
  replace R with r in * by (symmetry; apply (reciprocal xs ys u k r R); auto; lia).
  constructor.
  - destruct (end_cut xs 32 Twice ltac:(unfold wide,dyadic; split;
      [lia|split; [lia|exists 5;reflexivity]]) N) as (v & D & J).
    assert (v=k) by (pose proof (np xs);nia). now subst.
  - intro I. specialize (C I). pose proof (np xs). nia.
  - exact Y.
  - exact G.
  - specialize (H Twice). apply (proj2 (Nat.mul_le_mono_pos_r _ _ _ (op xs))).
    apply (Nat.mul_le_mono_r _ _ (deno ys)) in L.
    destruct a; cbn [reserveZ hold slot isT alpha andb Nat.b2n] in H; lia.
  - exact (call_limit _ _ _ _ _ _ _ _ W Y E).
  - intros. eapply flux_cap; eauto.
Qed.

End Ledger.

Module Import Ordinary.
Local Notation num := (factor radix).
Local Notation deno := (factor output).

Lemma final_cat prev xs ys :
  final prev (xs++ys) = final (final prev xs) ys.
Proof. revert prev. induction xs as [|[l i] xs IH]; [reflexivity|intro; apply IH]. Qed.

Lemma last_parse b st m v q c : Parse b st m v q c ->
  exit_mode c=Plain -> forall p prev, isT (final prev (written (execute c p)))=false.
Proof.
  induction 1; intros E p prev; cbn [execute written prepend final].
  - destruct b; discriminate.
  - now apply IHParse.
  - now apply IHParse.
  - now apply IHParse.
  - discriminate.
  - now apply IHParse.
  - now apply IHParse.
  - destruct s,b; try discriminate; reflexivity.
  - destruct s; cbn [special execute written prepend final]; apply IHParse; exact E.
Qed.

Lemma last_rule s l i q c : Rule s l i q c ->
  exit_mode c=Plain -> forall p prev, isT (final prev (written (execute c p)))=false.
Proof.
  destruct 1; [try discriminate..|]; intros E p prev; [reflexivity|].
  destruct (i mod 4) as [|[|[|j]]],s;
    cbn [front execute written prepend final] in *;
    (eapply last_parse; [exact H|exact E]).
Qed.

Lemma plain_empty p q xs ys u r j :
  Walk Plain p q xs ys u r j -> xs=[] /\ ys=[].
Proof.
  inversion 1 as [|a b c l i w d e f vs ws t0 p1 q1 R V]; subst; [auto|].
  inversion R; destruct s;discriminate.
Qed.

Lemma last_walk s p q xs ys u r j : Walk s p q xs ys u r j ->
  s<>Plain -> u=Plain ->
  forall prev, isT (final prev ys)=false /\ isT (final prev xs)=false.
Proof.
  induction 1; intros A E prev; [contradiction|].
  rewrite final_cat. cbn [final]. destruct u.
  - specialize (IHWalk ltac:(discriminate) E).
    exact (conj (proj1 (IHWalk (final prev w))) (proj2 (IHWalk l))).
  - specialize (IHWalk ltac:(discriminate) E).
    exact (conj (proj1 (IHWalk (final prev w))) (proj2 (IHWalk l))).
  - destruct (plain_empty _ _ _ _ _ _ _ H0) as [-> ->].
    cbn [final]. inversion H as [t p0 q0 l0 i0 h0 c V R K]; subst.
    destruct (execute_factor c p) as (_ & _ & M).
    split.
    + eapply last_rule; [exact R|congruence].
    + destruct (isT l) eqn:D; [pose proof (T_out _ _ _ _ _ R D);congruence|reflexivity].
Qed.

Lemma valid_walk s p q xs ys u r j : Walk s p q xs ys u r j -> Forall valid ys.
Proof.
  induction 1; [constructor|]. apply Forall_app. split; [|assumption].
  destruct H. exact (proj1 (rewrite_spec _ _ _ _ _ _ H1 H2)).
Qed.

Inductive Copy : nat -> list Letter -> list Letter -> nat -> Prop :=
| Cnil n : Copy n [] [] n
| Ccons n l i xs ys j : i<radix l ->
    Copy (passed l i n) xs ys j ->
    Copy n ((l,i)::xs) ((l,phase l i n)::ys) j.

Lemma copy_all xs : Forall valid xs -> forall p, exists ys j, Copy p xs ys j.
Proof.
  induction 1 as [|[l i] xs H V IH]; intro p.
  - eexists; eexists; constructor.
  - destruct (IH (passed l i p)) as (ys & j & U).
    eexists; exists j. exact (Ccons p l i _ _ j H U).
Qed.

Lemma copy_sound n xs ys j : Copy n xs ys j -> forall x y, run j x y ->
  run n (tape_of xs x) (tape_of ys y).
Proof.
  induction 1; intros x y K; [exact K|].
  exact (lift (turns _ _ _ _ _ _ _ (normal l) H) (IHCopy _ _ K)).
Qed.

Lemma copy_valid n xs ys j : Copy n xs ys j -> Forall valid ys.
Proof.
  induction 1; constructor; auto. unfold valid,phase; cbn [fst snd].
  apply Nat.mod_upper_bound; lia.
Qed.

Lemma copy_factor n xs ys j : Copy n xs ys j ->
  forall f, factor f ys=factor f xs.
Proof. induction 1; intro f; [reflexivity|cbn [factor];now rewrite IHCopy]. Qed.
Lemma copy_width n xs ys j : Copy n xs ys j ->
  forall x y, narrow xs x y -> narrow ys x y.
Proof.
  induction 1; intros x y A; [exact A|]. split; [apply A|]. apply IHCopy; apply A.
Qed.
Lemma copy_Z n xs ys j : Copy n xs ys j ->
  forall a, structure a ys=structure a xs.
Proof.
  induction 1; intro a; [reflexivity|].
  cbn [structure]. rewrite IHCopy, (copy_factor _ _ _ _ H0). reflexivity.
Qed.

Lemma copy_E n xs ys j : Copy n xs ys j ->
  full ys+7*j*num xs=full xs+7*n*deno xs.
Proof.
  induction 1; cbn [factor full]; [lia|].
  rewrite (copy_factor _ _ _ _ H0). pose proof (convert _ _ n 0 H).
  apply (f_equal (Nat.mul (deno xs))) in H1.
  apply (f_equal (Nat.mul (radix l))) in IHCopy. lia.
Qed.

Lemma copy_loose n xs ys j : Copy n xs ys j ->
  forall prev, loose prev xs -> (isT prev=true -> Nat.even n=true) -> loose prev ys.
Proof.
  induction 1; intros prev F K; [exact I|].
  destruct F as [F T]. split.
  - intro E. unfold phase. destruct (even_rem (i+n) l) as [V|V]; [auto|].
    rewrite V, Nat.even_add, (K E). destruct (F E) as [J|J]; [auto|rewrite J;auto].
  - apply IHCopy; [exact T|]. intro E. apply marked_out, T_marked, E.
Qed.

Lemma band_tail a prev xs d Z : Band a prev xs d Z ->
  loose prev xs /\ structure (isT prev) xs<=Z.
Proof.
  induction 1; [split; [exact I|reflexivity]|].
  destruct IHBand as [X F]. split; [split;[intro;apply H;auto|exact X]|].
  apply (Nat.mul_le_mono_l _ _ (radix l)) in F.
  cbn [structure]. unfold zrate. destruct a;cbn [rate];lia.
Qed.

Lemma split_band xs vs : forall a prev d Z, Band a prev (xs++vs) d Z ->
  exists b U V, Band a prev xs b U /\ Band b (final prev xs) vs d V /\
                Z=U*deno vs+num xs*V.
Proof.
  induction xs as [|[l i] xs IH]; intros a prev d Z H.
  - exists a,0,Z. split; [constructor|]. split; [exact H|]. cbn [factor]; lia.
  - inversion H as [|a0 b d0 prev0 l0 i0 w z A B D]; subst.
    destruct (IH _ _ _ _ D) as (e & U & V & X & Y & ->).
    exists e, (zrate a prev l*output l*deno xs+radix l*U), V.
    split; [eapply more; eassumption|]. split; [exact Y|].
    rewrite cat_factor. cbn [factor]. lia.
Qed.

Lemma split_width xs vs x y : narrow (xs++vs) x y ->
  narrow xs x y /\ narrow vs (x*num xs) (y*deno xs).
Proof.
  revert x y. induction xs as [|[l i] xs IH]; intros x y N.
  - cbn [factor]. rewrite !Nat.mul_1_r. split; [split;[eapply first_cut;exact N|auto]|exact N].
  - destruct N as (A & B). destruct (IH _ _ B) as (X & Y).
    split; [split;assumption|]. cbn [factor]. rewrite !Nat.mul_assoc. exact Y.
Qed.

Lemma shrink xs : forall x y a b, narrow xs x y -> 0<y ->
    a*y<=x*b -> narrow xs a b.
Proof.
  induction xs as [|[l i] xs IH]; intros x y a b [L N] Y V;
    split; try nia.
  destruct (positive l).
  eapply IH; [exact N|nia|].
  apply (Nat.mul_le_mono_l _ _ (radix l * output l)) in V. lia.
Qed.

Lemma last_cut xs : forall x y, narrow xs x y -> x*num xs<=y*deno xs.
Proof.
  induction xs as [|[l i] xs IH]; intros x y [L N]; cbn [factor]; [lia|].
  rewrite !Nat.mul_assoc. apply IH. exact N.
Qed.

Lemma plain_drop xs ys p q : Walk P 32 0 xs ys Plain p q ->
  8*num ys*deno xs <= num xs*deno ys.
Proof.
  intros W. destruct (walk_ratio _ _ _ _ _ _ _ _ W) as (j & M).
  cbn [alpha] in M. pose proof (Nat.pow_nonzero 4 j). nia.
Qed.

Lemma copied_width xs vs ys p q ws j :
  narrow (xs++vs) 8 32 -> Walk P 32 0 xs ys Plain p q ->
  Copy (q+p) vs ws j ->
  narrow (ys++ws) 8 32 /\ 64*num (ys++ws)<=32*deno (ys++ws).
Proof.
  intros N W C. destruct (split_width _ _ _ _ N) as (X & V).
  pose proof (plain_drop _ _ _ _ W) as D.
  split.
  - apply cat_narrow.
    + exact (walk_narrow _ _ _ _ _ _ _ _ W 8 32 8 32 ltac:(lia) ltac:(cbn;lia) X).
    + eapply copy_width; [exact C|]. eapply shrink; [exact V|pose proof (op xs);lia|lia].
  - rewrite !cat_factor, !(copy_factor _ _ _ _ C).
    pose proof (last_cut _ _ _ V) as K.
    apply (proj2 (Nat.mul_le_mono_pos_r _ _ _ (op xs))).
    apply (Nat.mul_le_mono_r _ _ (num vs)) in D.
    apply (Nat.mul_le_mono_r _ _ (deno ys)) in K. lia.
Qed.

Lemma plain_price xs vs ys U V :
  2*structure true ys*deno xs <= U*deno ys ->
  8*num ys*deno xs <= num xs*deno ys ->
  U*deno vs+num xs*V <= 8*deno xs*deno vs ->
  structure false vs <= V ->
  structure true ys*deno vs+num ys*(4*structure false vs) <= 4*deno ys*deno vs.
Proof.
  intros Y D Z B. apply (proj2 (Nat.mul_le_mono_pos_r _ _ _ (op xs))).
  apply (Nat.mul_le_mono_r _ _ (deno vs)) in Y.
  apply (Nat.mul_le_mono_r _ _ V) in D.
  apply (Nat.mul_le_mono_r _ _ (deno ys)) in Z.
  apply (Nat.mul_le_mono_r _ _ (num ys*deno xs)) in B. lia.
Qed.

Theorem absorbed_body d xs vs ys p q ws j :
  Body d (xs++vs) -> Walk P 32 0 xs ys Plain p q ->
  Copy (q+p) vs ws j -> Body false (ys++ws).
Proof.
  intros (_ & N & _ & a & Z & B & L) W C.
  destruct (copied_width _ _ _ _ _ _ _ N W C) as [K D].
  split; [apply Forall_app; split; eauto using valid_walk,copy_valid|].
  split; [exact K|]. split; [auto|].
  destruct (last_walk _ _ _ _ _ _ _ _ W ltac:(discriminate) eq_refl Twice) as [Ty Tx].
  destruct (split_band _ _ _ _ _ _ B) as (b & U & V & X & Y & ->).
  destruct (band_tail _ _ _ _ _ Y) as (A & T).
  assert (loose (final Twice ys) ws) as H.
  { eapply copy_loose; [exact C| |congruence].
    destruct vs as [|[l i] vs]; [exact I|]. split; [congruence|apply A]. }
  pose proof (walk_clean _ _ _ _ _ _ _ _ W true ltac:(intro;reflexivity)) as E.
  destruct (band_join _ _ _ _ Twice false (clean_impl _ _ _ (fun _ => True) E (fun _ _ => I))
    (band_loose _ _ H)) as [c M].
  exists c. eexists. split; [exact M|].
  rewrite Ty, (copy_Z _ _ _ _ C), cat_factor, (copy_factor _ _ _ _ C).
  rewrite Tx in T. rewrite cat_factor in L.
  destruct (walk_ledger _ _ _ _ _ _ _ _ W _ _ _ _ _ (initial_track a) X)
    as (r & _ & _ & _ & S & _).
  specialize (S Twice).
  assert (F: 2*structure true ys*deno xs<=U*deno ys).
  { destruct a; cbn [reserveZ isT slot hold andb alpha Nat.b2n] in S; lia. }
  assert (G:U*deno vs+num xs*V<=8*deno xs*deno vs)
    by (destruct d;cbn [limit] in L;lia).
  pose proof (plain_price _ _ _ _ _ F (plain_drop _ _ _ _ W) G T).
  cbn [isT limit]. lia.
Qed.

Theorem absorbed_energy xs vs ys p q ws j t0 :
  energy2 (xs++vs) t0 -> Walk P 32 0 xs ys Plain p q ->
  Copy (q+p) vs ws j -> energy2 (ys++ws) (t0+2*j).
Proof.
  intros E W C. unfold energy2 in *.
  rewrite cat_full, !cat_factor in E |- *.
  rewrite !(copy_factor _ _ _ _ C).
  pose proof (walk_price _ _ _ _ _ _ _ _ W) as H.
  unfold spent,bills in H. cbn [alpha flag] in H.
  pose proof (copy_E _ _ _ _ C) as J.
  pose proof (plain_drop _ _ _ _ W) as D.
  apply (Nat.mul_le_mono_r _ _ (deno ys)) in E.
  apply (Nat.mul_le_mono_r _ _ (deno vs)) in H.
  apply (Nat.mul_le_mono_r _ _ (2*full vs+7*t0*num vs)) in D.
  apply (f_equal (Nat.mul (deno xs*num ys))) in J.
  apply (proj2 (Nat.mul_le_mono_pos_r _ _ _ (op xs))). lia.
Qed.

Definition tape xs x := tape_of (header++xs) x.

Theorem absorbed_run xs vs ys p q ws j x y :
  Walk P 32 0 xs ys Plain p q -> Copy (q+p) vs ws j ->
  run j x y -> run 1 (bp *> tape (xs++vs) x) (tape (ys++ws) y).
Proof.
  intros W C H. unfold tape. rewrite !app_assoc, !tape_cat.
  rewrite <- (tape_cat header xs), <- (tape_cat header ys).
  apply (body_sound _ _ _ _ _ _ _ W).
  pose proof (copy_sound _ _ _ _ C _ _ H) as K.
  rewrite lpow_add in K. destruct (sideRLs_split K) as (z & A & B).
  exists z. split; [exact A|exact B].
Qed.

End Ordinary.

Module Import Ports.
Local Notation num := (factor radix).
Local Notation deno := (factor output).
Local Notation smallO := ([S0;S1] *> 0inf).
Local Notation O3 := ([S1;S1;S0;S0;S1] *> 0inf).

Lemma settles_O : settles smallO.
Proof.
  exists 8,(M 0 false 0 *> x3). split; [edge|].
  exact (ConsWord (Box 0 false) 0 _ ltac:(cbn;lia) (BaseNum _ _ _ NA3)).
Qed.

Lemma G_at_A : settles (bp *> d0 *> t *> O3).
Proof.
  exists 5,(d0 *> t *> t *> t *> M 0 false 3 *> x3).
  split.
  { eapply sideRLs_c_spec with (T:=1500); [vm_compute; reflexivity|st;reflexivity]. }
  apply (ConsWord Digit 0); [cbn;lia|].
  do 3 (apply (ConsWord Twice 0); [cbn;lia|]).
  exact (ConsWord (Box 0 false) 3 _ ltac:(cbn;lia) (BaseNum _ _ _ NA3)).
Qed.

Lemma G_base d x y : Num d 6 x -> insP 5 x y -> settles (bp *> y).
Proof.
  intros A B. destruct (even_tail d 3 x ltac:(lia) A) as (z & -> & U).
  destruct (num_add _ _ _ 2 U) as (v & I & N).
  change (Num d 5 v) in N. apply below6 in N. change (v=last5 d) in N. subst v.
  destruct d as [|d].
  - assert (H:insP 2 (last5 0) (t *> O3)) by (cbn [last5]; edge).
    rewrite (unique_run _ _ _ _ B (P0 4 _ _ _ I H)). exact G_at_A.
  - destruct (num_add _ _ _ 2 (NU d)) as (w & J & K).
    pose proof (Q0 3 _ _ J) as L.
    rewrite (unique_run _ _ _ _ B (P0 4 _ _ _ I (P1 1 _ _ L))).
    apply (insertion_settles _ true). apply (ConsWord Digit 0); [cbn;lia|].
    apply (ConsWord Twice 0); [cbn;lia|]. apply (ConsWord Relay 1); [cbn;lia|].
    exact (BaseNum _ _ _ K).
Qed.

Inductive Kind := W | Oth | Put (s:bool) (m:nat) | Nest.

Inductive Port : Kind -> nat -> nat -> side -> Prop :=
| Root d j x : Num d j x -> Port W d j x
| Offset j x : run j smallO x -> Port Oth 0 j x
| Push s m d j x y : Num d m x -> run j (mask2 s *> x) y -> Port (Put s m) d j y
| Nested d j x y z : Num d 6 x -> insP 5 x y -> insP j y z -> Port Nest d j z.

Lemma extend_run n x y : settles x -> run n x y ->
  forall k, exists z, run k y z /\ run (n+k) x z.
Proof.
  intros A B k. destruct (returns _ A (n+k)) as [z U].
  exists z. split; [|exact U]. rewrite lpow_add in U.
  destruct (sideRLs_split U) as (w & I & J).
  rewrite (unique_run _ _ _ _ B I). exact J.
Qed.

Lemma port_add l d j x : Port l d j x -> forall k,
  exists y, run k x y /\ Port l d (j+k) y.
Proof.
  destruct 1; intros k.
  - destruct (num_add _ _ _ k H) as (y & I & U).
    rewrite Nat.add_comm. exists y. split; [exact I|now apply Root].
  - destruct (extend_run _ _ _ settles_O H k) as (y & I & U).
    exists y. split; [exact I|now apply Offset].
  - destruct (extend_run _ _ _ (insertion_settles _ s (BaseNum _ _ _ H)) H0 k)
      as (z & I & U).
    exists z. split; [exact I|eapply Push; eassumption].
  - destruct (extend_run _ _ _ (G_base _ _ _ H H0) H1 k) as (w & I & U).
    exists w. split; [exact I|eapply Nested; eassumption].
Qed.

Definition legal l j :=
  match l with
  | W | Oth => 4<=j
  | Put true m => ((m=6 \/ m=8) /\ 3<=j) \/ ((m=10 \/ m=12 \/ m=14) /\ 5<=j)
  | Put false m => ((m=4 \/ m=6) /\ 3<=j) \/ (m=5 /\ 9<=j)
  | Nest => 5<=j
  end.

Lemma legal_add l j k : legal l j -> legal l (j+k).
Proof. destruct l as [| |[] m|]; cbn [legal]; lia. Qed.

Definition basic l j := match l with W => j-13 | _ => j end.
Lemma basic_add l j k : basic l (j+k)<=basic l j+k.
Proof. destruct l; cbn [basic];lia. Qed.

Definition high l :=
  match l with Put true m => 10<=m | Nest => True | _ => False end.
Definition sensitive l :=
  match l with Put false _ | Oth => True | _ => False end.
Definition guard l j prev k :=
  (k=8 -> prev=Digit \/ prev=Box 0 false) /\
  (high l -> k=8) /\
  (l=Put true 8 -> k=16 -> prev=Digit) /\
  (l=Put false 5 -> 16<=k) /\
  (sensitive l -> marked prev=true -> Nat.even j=false).

Definition Safe fresh0 xs l j :=
  Body fresh0 xs /\ legal l j /\ energy2 xs (2*basic l j) /\
  (fresh0=true ->
     (forall k, 32*deno xs=k*num xs -> guard l j (final Twice xs) k) /\
     (l=W -> marked (final Twice xs)=true -> Nat.even j=true -> energy2 xs (2*j-13))).

Inductive Good : side -> Prop :=
| good d xs l v j x : Safe d xs l j -> Port l v j x -> Good (tape xs x).

Theorem initial : Good start.
Proof.
  destruct seed_num as (x & U & ->). eapply good with (d:=true) (l:=W) (j:=29) (v:=0).
  - destruct seed_body as [B E]. split; [exact B|]. split; [cbn;lia|].
    split; [exact E|]. intro. split.
    + intros k K. change (32*4=k*4) in K. unfold guard. cbn [high sensitive].
      intuition discriminate || lia.
    + discriminate 3.
  - now apply Root.
Qed.

Lemma energy_le xs j k : energy2 xs k -> j<=k -> energy2 xs j.
Proof. unfold energy2. intros U H. apply (Nat.mul_le_mono_r _ _ (num xs)) in H. lia. Qed.

Theorem absorbed d xs vs l j v x ys p q :
  Safe d (xs++vs) l j -> Port l v j x -> Walk P 32 0 xs ys Plain p q ->
  exists z, run 1 (bp *> tape (xs++vs) x) z /\ Good z.
Proof.
  intros (B & L & E & _) X W.
  destruct (proj1 (Forall_app _ _ _) (proj1 B)) as [_ V].
  destruct (copy_all _ V (q+p)) as (ws & n & C).
  destruct (port_add _ _ _ _ X n) as (y & I & Y).
  eexists. split; [exact (absorbed_run _ _ _ _ _ _ _ _ _ W C I)|].
  eapply good with (d:=false); [|exact Y].
  split; [exact (absorbed_body _ _ _ _ _ _ _ _ B W C)|].
  split; [now apply legal_add|]. split; [|discriminate].
  eapply energy_le; [exact (absorbed_energy _ _ _ _ _ _ _ _ E W C)|].
  pose proof (basic_add l j n). lia.
Qed.

End Ports.

Module Import Bounds.
Local Notation num := (factor radix).
Local Notation deno := (factor output).

Definition hot l j u := u=P /\ sensitive l /\ Nat.even j=true.
Definition costly l j u K := hot l j u \/
  (u=P /\ l=W /\ Nat.even j=true /\ 145*K<56*(2*j-13)).

(* K is the inverse weight after all contractions, before scaling by
   alpha. z counts spare structure in units of 1/64 of the new weight. *)
Record Limits l j u p K z : Prop := {
  index_ok : legal l j;
  live : u<>Plain;
  width : dyadic K;
  least : 8<=K;
  index_cap : 112*basic l j<=145*K;
  at8 : K=8 -> u=Qm /\ basic l j<=9 /\ l<>Put false 5;
  at16 : K=16 -> ~high l /\ (u=P -> l<>Put true 8);
  upper_p : 7*p<=8*K*alpha u;
  saved_unit : (hot l j u \/ (u=P /\ high l)) -> 64<=z;
  low_index : 32<=K -> 2*basic l j<=K ->
    2*K*alpha u+3*flag u<=3*p /\
    (K=32 -> u=P -> 23<=p) /\ (K=32 -> hot l j u -> l<>Put false 5);
  other : (K<32 \/ K<2*basic l j) ->
    (K=32 -> ~high l) /\ 3*K*alpha u+4*flag u<=4*p /\
    (costly l j u K -> 64<=K /\ 27*K<=32*p /\ 3*K<=z)
}.

Lemma paid d k r u p : 8<=k -> (r=1 \/ 4<=r) ->
  funds (floorC d) u p k r 1 0 ->
  2*(k*r)*alpha u+3*flag u<=3*p /\
  (k*r=32 -> u=P -> 23<=p) /\
  (r=1 -> 3*(k*r)*alpha u+4*flag u<=4*p) /\
  (r=1 -> d=false -> u=P -> 27*(k*r)<=32*p).
Proof.
  intros A R F. pose proof (proj1 F) as I. split.
  - destruct d; cbn [floorC] in I; lia.
  - split.
    + intros J ->. destruct R as [->|R].
      * destruct d; cbn [floorC flag alpha] in I; lia.
      * assert (k=8 /\ r=4) as [-> ->] by nia.
        eapply strict32; [|exact F]. destruct d; cbn; lia.
    + split; intros ->.
      * destruct d; cbn [floorC] in I; lia.
      * intros -> ->. cbn [floorC flag alpha] in I. lia.
Qed.

Lemma extend_guard l j h k q : guard l j h k ->
  (marked h=true -> Nat.even q=true) -> guard l (j+q) h k.
Proof.
  intros (A & B & C & D & E) F. unfold guard. repeat split; auto.
  intros U V. rewrite Nat.even_add, (F V), (E U V). reflexivity.
Qed.

Lemma exact_width xs ys u p q k r :
  Walk P 32 0 xs ys u p q -> dyadic k ->
  32*deno xs=k*num xs -> 32*deno ys=k*r*alpha u*num ys -> dyadic (k*r).
Proof.
  intros W [i D] X Y. destruct (walk_ratio _ _ _ _ _ _ _ _ W) as [m M].
  assert (4^m=r) as R.
  { apply (reciprocal xs ys u k r _ X Y). cbn [alpha] in M. lia. }
  exists (i+2*m). rewrite Nat.pow_add_r,Nat.pow_mul_r,D,<-R. reflexivity.
Qed.

Lemma allowance d h k r l j u ys :
  8<=k -> (r=1 \/ 4<=r) -> (d=false -> 64<=k) ->
  (d=true -> guard l j h k) ->
  32*deno ys=k*r*alpha u*num ys ->
  2*(structure true ys+reserveZ d h u*num ys)<=limit d*deno ys ->
  exists z, 64*structure true ys+(64*flag u+z)*num ys<=256*deno ys /\
    ((hot l j u \/ (u=P /\ high l)) -> 64<=z) /\
    (d=false -> 3*(k*r)<=z).
Proof.
  intros A R C G Y S. destruct d.
  - destruct (G eq_refl) as (B & T & _ & _ & E).
    destruct u.
    + exists (64*Nat.b2n (slot h)). cbn [reserveZ hold flag limit andb] in *. split; [lia|]. split; [|discriminate].
      intros [[_ [H I]]|[_ H]].
      * destruct (slot h) eqn:V; [reflexivity|].
        specialize (E H ltac:(unfold marked;now rewrite V)). congruence.
      * destruct (B (T H)) as [->| ->]; reflexivity.
    + exists 0. cbn [reserveZ hold flag limit] in *. unfold hot. intuition discriminate || lia.
    + exists 0. cbn [reserveZ hold flag limit] in *. unfold hot. intuition discriminate || lia.
  - exists (3*(k*r)). specialize (C eq_refl).
    split; [|split; intros; nia].
    destruct u; cbn [reserveZ hold flag limit andb Nat.b2n alpha] in *; lia.
Qed.

Lemma restrictions d h k r l j u :
  8<=k -> (r=1 \/ 4<=r) -> (d=false -> 64<=k) ->
  (d=true -> guard l j h k) ->
  (r=1 -> d=true -> u=P -> marked h=true) -> u<>Plain ->
  (r=1 -> 56*(2*basic l j+2*flag u)<=145*k) ->
  (k*r=8 -> u=Qm /\ basic l j<=9 /\ l<>Put false 5) /\
  (k*r=16 -> ~high l /\ (u=P -> l<>Put true 8)) /\
  (k*r=32 -> hot l j u -> l<>Put false 5).
Proof.
  intros A R C G M U H.
  destruct d; [|specialize (C eq_refl);intuition nia].
  destruct (G eq_refl) as (B & L & D & F & E).
  split.
  - intro I. assert (k=8 /\ r=1) as [-> ->] by nia.
    specialize (H eq_refl).
    assert (u=Qm) as ->.
    { destruct u; [|reflexivity|contradiction].
      specialize (M eq_refl eq_refl eq_refl).
      destruct (B eq_refl) as [->| ->]; discriminate. }
    cbn [flag] in H. split; [reflexivity|]. split; [lia|]. intro. specialize (F H0). lia.
  - split.
    + intro I. assert (k=16 /\ r=1) as [-> ->] by nia.
      split; [intro;specialize (L H0);lia|].
      intros J V. specialize (M eq_refl eq_refl J).
      rewrite (D V eq_refl) in M. discriminate.
    + intros I [J [V O]] N. specialize (F N).
      assert (r=1) by nia. specialize (E V (M H0 eq_refl J)). congruence.
Qed.

Lemma expensive d xs ys k r l j u p q :
  Safe d xs l j -> 32*deno xs=k*num xs ->
  Arrival d xs ys u p q k r -> r=1 ->
  costly l (j+q) u (k*r) -> d=false /\ u=P.
Proof.
  intros (_ & _ & _ & G) X [V C Y (_ & _ & E & M) S0a P0a A] I H.
  destruct d; [|unfold costly,hot in H; intuition].
  destruct (G eq_refl) as [D B].
  assert (u=P) as U by (unfold costly,hot in *; intuition).
  specialize (M I eq_refl U). specialize (E M).
  unfold costly, hot in H. rewrite Nat.even_add, E in H.
  destruct (Nat.even j) eqn:J; cbn [Bool.eqb] in H;
    destruct H as [[_ [S O]]|[_ [L [O F]]]]; try discriminate.
  - destruct (D _ X) as (_ & _ & _ & _ & N). specialize (N S M). congruence.
  - destruct (A _ (B L M eq_refl)) as [_ V0]. specialize (V0 I). subst. lia.
Qed.

Record Ready ys l j u p K z : Prop := {
  bounds : Limits l j u p K z;
  written_ok : Forall valid ys;
  inside : narrow ys 8 32;
  aligned : clean ys true (fun b => admits b (Nat.even p) u);
  weight : 32*deno ys=K*alpha u*num ys;
  credit : 64*structure true ys+(64*flag u+z)*num ys<=256*deno ys;
  energy : saved ys u p 0 (2*basic l j)
}.

Theorem entry d xs ys k r l j u p q :
  Safe d xs l j -> Walk P 32 0 xs ys u p q -> u<>Plain ->
  32*deno xs=k*num xs -> 32*deno ys=k*r*alpha u*num ys ->
  funds (floorC d) u p k r 1 0 -> exists z, Ready ys l (j+q) u p (k*r) z.
Proof.
  intros S B U X Y F. destruct S as (V & L & E & G).
  pose proof (at_end _ _ _ _ _ _ _ _ _ V B U X Y E) as A.
  pose proof (expensive _ _ _ _ _ _ _ _ _ _ (conj V (conj L (conj E G))) X A) as T.
  destruct A as [(H & _ & D) C _ (R & _ & M & N) Z Q J].
  assert (d=true -> guard l (j+q) (final Twice xs) k) as I.
  { intros O. eapply extend_guard; [exact (proj1 (G O) _ X)|exact M]. }
  destruct (allowance _ _ _ _ _ _ _ _ H R C I Y Z) as (z & Z0 & Z1 & Z2).
  exists z. constructor.
  - destruct (J _ E) as [J0 J1]. pose proof (basic_add l j q).
    assert (r=1 -> 56*(2*basic l (j+q)+2*flag u)<=145*k) as J2 by lia.
    destruct (restrictions _ _ _ _ _ _ _ H R C I N U J2) as (D8 & D16 & D32).
    destruct (paid _ _ _ _ _ H R F) as (A & A32 & A1 & A2).
    constructor; auto using legal_add.
    + exact (exact_width _ _ _ _ _ _ _ B D X Y).
    + nia.
    + nia.
    + lia.
    + intros O. assert (r=1) as R1 by nia. split.
      * intros K HH. destruct d; [|specialize (C eq_refl);nia].
        destruct (I eq_refl) as (_ & W & _). specialize (W HH). nia.
      * split; [auto|]. intro M0. destruct (T R1 M0) as [J3 J4].
        specialize (C J3). specialize (Z2 J3). specialize (A2 R1 J3 J4). nia.
  - exact (valid_walk _ _ _ _ _ _ _ _ B).
  - eapply walk_narrow; [exact B| | |exact (proj1 (proj2 V))]; cbn;lia.
  - eapply walk_clean; [exact B|]. intro. reflexivity.
  - exact Y.
  - exact Z0.
  - pose proof (incoming_energy _ _ _ _ _ _ B E) as J0.
    pose proof (Nat.mul_le_mono_r _ _ (alpha u*num ys) (basic_add l j q)).
    unfold saved in *. lia.
Qed.

Definition PortClosure :=
  forall ys l j u p K z v x, Ready ys l j u p K z -> Port l v j x ->
    exists y, run p (mask u *> x) y /\ Good (tape ys y).

Theorem reduce : PortClosure -> ~halts tm c0.
Proof.
  intro H. apply (by_rounds Good initial).
  intros s [d xs l v j x S X].
  destruct (scan_complete _ _ (proj1 S)) as (vs & ws & ys & u & p & q & -> & B & E).
  change (Walk P 32 0 vs ys u p q) in B.
  assert (u=Plain \/ u<>Plain) as [->|U] by (destruct u;auto;right;discriminate).
  - exact (absorbed _ _ _ _ _ _ _ _ _ _ S X B).
  - destruct E as [E|(-> & k & r & M & N & F)]; [contradiction|].
    rewrite app_nil_r in S |- *.
    change (32*deno ys=k*r*alpha u*num ys) in N.
    destruct (entry _ _ _ _ _ _ _ _ _ _ S B U M N F) as [z R].
    destruct (port_add _ _ _ _ X q) as (w & G & T).
    destruct (H _ _ _ _ _ _ _ _ _ R T) as (y & I & J).
    exists (tape ys y). split; [|exact J].
    eapply body_sound; [exact B|exists w;auto].
Qed.

End Bounds.

Module Import Terminal.
Local Notation num := (factor radix).
Local Notation deno := (factor output).

(* No reference to the input prefix. t0 pays the doubled port price;
   d=false means the exceptional copied output, with empty loose tail. *)
Definition endpoint d w l i t0 prev b :=
  clean w (marked prev) (fun _ => True) /\
  (d=true ->
    (forall k, b*deno w=k*num w -> guard l i (final prev w) k) /\
    (l=W -> marked (final prev w)=true -> Nat.even i=true -> 2*i-13<=t0)).

Record Return l j u p K z d w b i t0 : Prop := {
  well : Forall valid w;
  cuts : narrow w 8 (K*alpha u);
  far : d=false -> 64*num w<=K*alpha u*deno w;
  priced : 64*structure false w <=
    (64*flag u+z+2*(limit d-4)*K*alpha u)*deno w;
  value : 16*full w+56*t0*num w <=
    (112*(p+flag u)+14*alpha u*basic l j)*deno w;
  minimum : legal b i;
  payable : 2*basic b i<=t0;
  finish : forall prev, admits (marked prev) (Nat.even p) u ->
    endpoint d w b i t0 prev (K*alpha u)
}.

Definition Served l j u p K z x :=
  exists d w b v i y t0, run p (mask u *> x) (tape_of w y) /\
    Port b v i y /\ Return l j u p K z d w b i t0.

Lemma clean_last xs f : forall prev,
  clean xs (marked prev) f -> f (marked (final prev xs)).
Proof.
  induction xs as [|[l i] xs IH]; intros prev E; [exact E|apply IH, E].
Qed.

Lemma clean_join xs w : forall prev,
  clean xs (marked prev) (fun _ => True) ->
  clean w (marked (final prev xs)) (fun _ => True) ->
  clean (xs++w) (marked prev) (fun _ => True).
Proof.
  induction xs as [|[l i] xs IH]; intros prev E H; [exact H|].
  split; [apply E|]. apply IH; [apply E|exact H].
Qed.

Lemma discount w a : structure a w<=structure false w.
Proof.
  destruct w as [|[l i] w]; [reflexivity|]. cbn [structure].
  apply Nat.add_le_mono_r. do 2 apply Nat.mul_le_mono_r.
  destruct l,a; cbn [unitZ];lia.
Qed.

Lemma join_Z xs w d u K z :
  32*deno xs=K*alpha u*num xs ->
  64*structure true xs+(64*flag u+z)*num xs<=256*deno xs ->
  64*structure false w <= (64*flag u+z+2*(limit d-4)*K*alpha u)*deno w ->
  structure true (xs++w)<=limit d*deno (xs++w).
Proof.
  intros Y C F. rewrite cat_factor, (cat_structure Twice).
  pose proof (discount w (isT (final Twice xs))) as D.
  apply (Nat.mul_le_mono_r _ _ (num xs)) in D,F.
  apply (Nat.mul_le_mono_r _ _ (deno w)) in C.
  apply (f_equal (Nat.mul (deno w))) in Y.
  destruct d; cbn [isT limit] in *; lia.
Qed.

Lemma join_E xs w u p j t0 :
  saved xs u p 0 (2*j) ->
  16*full w+56*t0*num w <= (112*(p+flag u)+14*alpha u*j)*deno w ->
  energy2 (xs++w) t0.
Proof.
  unfold saved, energy2. rewrite cat_full,!cat_factor. intros H I.
  apply (Nat.mul_le_mono_r _ _ (deno w)) in H.
  apply (Nat.mul_le_mono_r _ _ (num xs)) in I. lia.
Qed.

Lemma glue xs l j u p K z d w b i t0 :
  Ready xs l j u p K z -> Return l j u p K z d w b i t0 ->
  Safe d (xs++w) b i.
Proof.
  intros [_ V N C Y D E] [A R F Z B L H M].
  destruct (M _ (clean_last _ _ Twice C)) as [J G].
  pose proof (join_E _ _ _ _ _ _ E B) as T.
  split.
  - apply clean_body.
    + apply Forall_app;auto.
    + apply cat_narrow; [exact N|]. rewrite Y.
      eapply shrink; [exact R| |lia]. pose proof (first_cut _ _ _ R). lia.
    + intro O. rewrite !cat_factor. specialize (F O).
      apply (Nat.mul_le_mono_r _ _ (num xs)) in F.
      apply (f_equal (Nat.mul (deno w))) in Y. lia.
    + apply (clean_join xs w Twice); [|exact J].
      eapply clean_impl; [exact C|auto].
    + exact (join_Z _ _ _ _ _ _ Y D Z).
  - split; [exact L|]. split; [exact (energy_le _ _ _ T H)|].
    intro O. destruct (G O) as [G1 G2]. rewrite final_cat. split.
    + intros k Q. apply G1. rewrite !cat_factor in Q.
      apply (Nat.mul_cancel_r _ _ (num xs) ltac:(pose proof (np xs);lia)).
      apply (f_equal (Nat.mul (deno w))) in Y. lia.
    + intros. eapply energy_le; [exact T|auto].
Qed.

Theorem local_reduction :
  (forall l v j x u p K z, Limits l j u p K z -> Port l v j x ->
      Served l j u p K z x) -> ~halts tm c0.
Proof.
  intros H. apply reduce. intros xs l j u p K z v x A X.
  destruct (H _ _ _ _ _ _ _ _ (bounds _ _ _ _ _ _ _ A) X)
    as (d & w & b & v' & i & y & t0 & I & R & T).
  eexists. split; [exact I|]. unfold tape. rewrite <- tape_cat, <- app_assoc.
  eapply good; [exact (glue _ _ _ _ _ _ _ _ _ _ _ _ A T)|exact R].
Qed.

Lemma copy_clean n w w' q : Copy n w w' q -> forall a,
  clean w a (fun _ => True) -> (a=true -> Nat.even n=true) ->
  clean w' a (fun _ => True).
Proof.
  induction 1; intros a E N; [exact I|]. destruct E as [E F]. split.
  - intro A. unfold phase. destruct (even_rem (i+n) l) as [V|V]; [auto|].
    rewrite V, Nat.even_add, (N A). destruct (E A) as [J|J]; [auto|rewrite J;auto].
  - apply IHCopy; [exact F|]. apply marked_out.
Qed.

Lemma copy_last n w w' q : Copy n w w' q ->
  forall prev, final prev w'=final prev w /\
    (marked (final prev w)=true -> (marked prev=true -> Nat.even n=true) -> Nat.even q=true).
Proof.
  induction 1; intros prev.
  - cbn. auto.
  - destruct (IHCopy l) as [U V]. split; [exact U|].
    intros J _. apply V; [exact J|apply marked_out].
Qed.

Lemma more_return l j u p K z d w b i t0 n w' q :
  Return l j u p K z d w b i t0 ->
  Copy n w w' q -> Nat.even n=true ->
  Return l j u (p+n) K z d w' b (i+q) (t0+2*q).
Proof.
  intros [A R F Z B L H M] C N. constructor.
  - exact (copy_valid _ _ _ _ C).
  - exact (copy_width _ _ _ _ C _ _ R).
  - rewrite !(copy_factor _ _ _ _ C). exact F.
  - rewrite (copy_factor _ _ _ _ C),(copy_Z _ _ _ _ C). exact Z.
  - rewrite !(copy_factor _ _ _ _ C). pose proof (copy_E _ _ _ _ C). lia.
  - now apply legal_add.
  - pose proof (basic_add b i q). lia.
  - intros prev O. rewrite Nat.even_add, N in O.
    assert (admits (marked prev) (Nat.even p) u) as P0'.
    { destruct (Nat.even p); exact O. }
    destruct (M _ P0') as [S T].
    destruct (copy_last _ _ _ _ C prev) as [G Q].
    assert (marked (final prev w)=true -> Nat.even q=true) as V by auto.
    split; [eapply copy_clean; eauto|].
    rewrite G, !(copy_factor _ _ _ _ C). intro D. destruct (T D) as [I J]. split.
    + intros k U. apply extend_guard;auto.
    + intros X W Y. rewrite Nat.even_add, (V W) in Y.
      destruct (Nat.even i); [specialize (J X W eq_refl);lia|discriminate].
Qed.

Theorem more_calls l j u p K z x : Served l j u p K z x ->
  forall n, Nat.even n=true -> Served l j u (p+n) K z x.
Proof.
  intros (d & w & b & v & i & y & t0 & I & Y & T) n N.
  destruct (copy_all _ (well _ _ _ _ _ _ _ _ _ _ _ T) n) as (w' & q & C).
  destruct (port_add _ _ _ _ Y q) as (y1 & J & V).
  exists d, w', b, v. exists (i+q), y1, (t0+2*q).
  split; [exact (chain I (copy_sound _ _ _ _ C _ _ J))|].
  split; [exact V|eapply more_return; eauto].
Qed.

End Terminal.

Module Import Unpack.

(* The two base cases share the service S(h), from 01. or N0 R(1). *)
Local Notation smallO := ([S0;S1] *> 0inf).
Definition seedS d := match d with 0 => smallO | S a => a0 *> cap a end.

Lemma S_Q6 a : run 2 (seedS (S a)) (bq *> d0 *> last3 (S a)).
Proof.
  destruct (num_add _ _ _ 2 (NU a)) as (v & I & E).
  apply below6 in E. change (v=last3 (S a)) in E. subst v. exact (lift (middle 2) I).
Qed.

Lemma P5 d k y : run (1+k*2) (seedS d) y ->
  insP (1+k) (last5 d) (t *> y).
Proof. destruct d; intro I; [exact (lift (first1 k) I)|exact (P1 k _ _ I)]. Qed.

Lemma Q5 d k y : run (k/2) (seedS d) y ->
  insQ (2+k) (last5 d) (dig (k mod 2) *> y).
Proof.
  destruct d; intro I; [|exact (Q1 k _ _ I)].
  assert (insQ 2 x5 (d0 *> smallO)) as A by edge.
  exact (chain A (lift (digit k) I)).
Qed.

Lemma W4 d k : exists y, insP k (last4 d) y /\ Num (S d) (k+1) y.
Proof. pose proof (num_add _ _ _ k (NU d)) as E. destruct d; exact E. Qed.

Lemma R1 d k : exists y, insP k (cap d) (t *> y) /\ Num d (k*2+4) y.
Proof.
  destruct (num_add _ _ _ (k*2) (last4_num d)) as (y & I & Y).
  exists y. split; [rewrite Bcap;exact (lift (twice _) I)|exact Y].
Qed.

Lemma Q_R1 d k : exists y, insQ k (cap d) y /\ Num d (k+8) y.
Proof. rewrite Ccap. exact (num_add _ _ _ k (NE _ _ _ (last4_num d))). Qed.

Lemma num_digit d i n x : i<2 -> Num d n x -> Num d (i+n*2) (dig i *> x).
Proof.
  destruct i as [|[|i]]; intros U N; [exact (NE _ _ _ N)|exact (NO _ _ _ N)|lia].
Qed.

Lemma Q_R3 d k : exists y, insQ (2+k) (last3 (S d)) y /\ Num d (2+k+14) y.
Proof.
  destruct (Q_R1 d (k/2)) as (y & I & Y).
  eexists. split; [exact (Q1 k _ _ I)|].
  replace (2+k+14) with (k mod 2+(k/2+8)*2) by lia. apply num_digit;auto;lia.
Qed.

Lemma P_R3 d k : exists y, insP (1+k) (last3 (S d)) (t *> y) /\ Num d (k*2+9) y.
Proof.
  destruct (Q_R1 d (1+k*2)) as (y & I & Y).
  exists y. split; [exact (P1 k _ _ I)|]. replace (k*2+9) with (1+k*2+8) by lia. exact Y.
Qed.

Lemma zero_add k : 1<=k -> exists y, run k 0inf y /\ Num 0 (k+2) y.
Proof.
  destruct k as [|k]; [lia|]. intros _.
  destruct (num_add _ _ _ k NA3) as (y & I & Y).
  exists y. split; [exact (chain (ltac:(edge):run 1 0inf x3) I)|].
  replace (S k+2) with (k+3) by lia. exact Y.
Qed.

Lemma Q_even d m k x : 2<=k -> Num d (m*2) x ->
  exists y, insQ k x (relay (k mod 2) *> y) /\ Num d (k/2*2+m) y.
Proof.
  intros K X. inversion X as [| | | |a b w U|]; subst;try lia.
  - assert (m=2) as -> by lia.
    destruct (num_add _ _ _ ((k-2)/2*2) NA4) as (v & J & V).
    exists v. split; [|replace (k/2*2+2) with ((k-2)/2*2+4) by lia; exact V].
    replace k with (2+(k-2)) at 1 by lia.
    replace (k mod 2) with ((k-2) mod 2) by lia.
    exact (chain (ltac:(edge):insQ 2 x4 (a0 *> x4)) (lift (middle _) J)).
  - assert (b=m) as -> by lia. destruct (num_add _ _ _ (k/2*2) U) as (y & I & Y).
    exists y. split; [exact (Q0 k _ _ I)|exact Y].
Qed.

Lemma P9 d k : exists y, insP (2+k) (d1 *> last4 d) (t *> a1 *> y) /\
  Num d ((2+k)*2) y.
Proof.
  destruct (Q_even d 2 (1+(1+k)*2) _ ltac:(lia) (last4_num d)) as (y & I & Y).
  replace ((1+(1+k)*2) mod 2) with 1 in I by lia.
  exists y. split; [exact (P1 _ _ _ I)|].
  replace ((2+k)*2) with ((1+(1+k)*2)/2*2+2) by lia. exact Y.
Qed.

Definition offset d := match d with 0 => 1 | S _ => 6 end.
Lemma P7 d k : exists y, insP (2+k) (d1 *> last3 d) (t *> d1 *> y) /\
  Num (Nat.pred d) (2+k+offset d) y.
Proof.
  assert (exists z, insQ (1+(1+k)*2) (last3 d) z /\
    Num (Nat.pred d) (1+(2+k+offset d)*2) z) as (z & I & Y).
  { destruct d as [|d].
    - replace (1+(2+k+offset 0)*2) with (1+(1+k)*2+4) by (cbn [offset];lia).
      exact (num_add _ _ _ _ NA4).
    - replace (1+(2+k+offset (S d))*2) with (2+(1+k*2)+14) by (cbn [offset];lia).
      replace (1+(1+k)*2) with (2+(1+k*2)) by lia. exact (Q_R3 d _). }
  destruct (odd_tail _ (2+k+offset d) _ ltac:(unfold offset;destruct d;lia) Y) as (y & -> & V).
  exists y. split; [exact (P1 _ _ _ I)|exact V].
Qed.

Lemma S_view d k : exists y, run k (seedS (S d)) (relay (k mod 2) *> y) /\
  Num (S d) (k/2*2+1) y.
Proof.
  destruct (num_add _ _ _ (k/2*2) (NU d)) as (y & I & Y).
  exists y. split; [exact (lift (middle k) I)|exact Y].
Qed.

Lemma O_view k : exists y, run (4+k) smallO (M 0 false (k mod 4) *> y) /\
  (if Nat.eqb (k/4) 0 then y=0inf else Num 0 (k/4+2) y).
Proof.
  assert (run 4 smallO (M 0 false 0 *> 0inf)) as E by edge.
  assert (exists y, run (k/4) 0inf y /\
    (if Nat.eqb (k/4) 0 then y=0inf else Num 0 (k/4+2) y)) as (y & I & Y).
  { destruct (k/4); [exists 0inf; split; [constructor|reflexivity]|].
    apply zero_add. lia. }
  exists y. split; [|exact Y].
  eapply chain; [exact E|]. eapply lift; [|exact I].
  pose proof (turns _ _ _ _ _ 0 k (gM 0 false) ltac:(cbn;lia)) as T.
  change (seg k (k/4*1) (M 0 false 0) (M 0 false (k mod 4))) in T.
  now rewrite Nat.mul_1_r in T.
Qed.

Local Notation O1 := ([S1;S1] *> 0inf).
Local Notation O3 := ([S1;S1;S0;S0;S1] *> 0inf).
Local Notation O5 := (M 0 false 1 *> 0inf).
Local Notation O7 := (M 0 false 3 *> 0inf).
Lemma to1 : run 1 smallO O1. Proof. edge. Qed.
Lemma to3 : run 3 smallO O3. Proof. edge. Qed.
Lemma to5 : run 5 smallO O5. Proof. edge. Qed.
Lemma P_O1 k : exists y, insP (1+k) O1 (t *> y) /\ Num 0 (k*2+3) y.
Proof.
  destruct (num_add _ _ _ (k*2) NA3) as (y & I & V).
  exists y. split; [|exact V]. eapply chain; [|exact (lift (twice _) I)]. edge.
Qed.

Lemma P_O3 k : exists y, insP (2+k) O3 (t *> t *> y) /\ Num 0 (k*2*2+6) y.
Proof.
  destruct (num_add _ _ _ (k*2*2) (NE _ _ _ NA3)) as (y & I & V).
  exists y. split; [|exact V]. eapply chain; [|exact (lift (twice _) (lift (twice _) I))]. edge.
Qed.

Lemma P_O5 k : exists y, insP (1+k) O5 (t *> y) /\ Num 1 (k*2+1) y.
Proof.
  destruct (num_add _ _ _ (k*2) (NU 0)) as (y & I & V).
  exists y. split; [|exact V]. eapply chain; [|exact (lift (twice _) I)]. edge.
Qed.

Lemma Q_O3 k : exists y, insQ (6+k) O3 (dig (k mod 2) *> t *> y) /\
  Num 0 (k/2*2+4) y.
Proof.
  destruct (num_add _ _ _ (k/2*2) NA4) as (y & I & V).
  exists y. split; [|exact V]. eapply chain; [|exact (lift (digit k) (lift (twice _) I))]. edge.
Qed.

Lemma P_O7 k : exists y, insP (4+k) O7 (t *> t *> y) /\
  run (11+k*2*2) smallO y.
Proof.
  assert (run 11 smallO (M 0 false 3 *> x3)) as U by edge.
  destruct (extend_run _ _ _ settles_O U (k*2*2)) as (y & I & V).
  exists y. split; [|exact V]. eapply chain; [|exact (lift (twice _) (lift (twice _) I))].
  edge.
Qed.

Lemma P_R7 d k : 1<=k -> exists y, insP (1+k) (a1 *> d1 *> last3 (S d)) (t *> t *> t *> y) /\
  Num d (1+(k*2*2+6)*2) y.
Proof.
  intro K. assert (2<=k*2*2) as H by lia.
  destruct (P7 (S d) (k*2*2-2)) as (y & I & V).
  replace (2+(k*2*2-2)) with (k*2*2) in * by lia.
  eexists. split; [|exact (NO _ _ _ V)].
  eapply chain; [|exact (lift (twice _) (PT _ _ _ I))].
  exact (lift putb (sideRLseq_O tm _)).
Qed.

Definition mid3 d := match d with 0 => O3 | S a => a1 *> last3 (S a) end.
Definition mid7 d := match d with 0 => O7 | S a => a1 *> d1 *> last3 (S a) end.

Lemma to_mid d : run 3 (seedS d) (mid3 d) /\ run 4 (mid3 d) (mid7 d).
Proof.
  destruct d as [|a].
  - split; [exact to3|edge].
  - assert (run 2 (cap a) (last3 (S a))) as A.
    { destruct (num_add _ _ _ 2 (NU a)) as (v & I & E).
      apply below6 in E. change (v=last3 (S a)) in E. now subst v. }
    split; [exact (lift (middle 3) A)|].
    assert (seg 4 4 a1 a1) as B by small.
    assert (seg 4 2 d1 d1) as C by small. exact (lift B (lift C A)).
Qed.

Lemma base6 d x y : Num d 6 x -> insP 5 x y -> y=d0 *> t *> mid3 d.
Proof.
  intros X I. destruct (even_tail d 3 x ltac:(lia) X) as (v & -> & U).
  destruct (num_add _ _ _ 2 U) as (z & J & V). apply below6 in V.
  change (z=last5 d) in V. subst z.
  exact (unique_run _ _ _ _ I (P0 4 _ _ _ J (P5 d 1 _ (proj1 (to_mid d))))).
Qed.

Lemma G_open d k y : insP (k/2*2) (mid7 d) y ->
  insP (1+k) (d0 *> t *> mid3 d) (dig (k mod 2) *> t *> y).
Proof. intro I. exact (P0 k _ _ _ (lift (twice 2) (proj2 (to_mid d))) (PT _ _ _ I)). Qed.

Lemma G_view d k x : Port Nest d (5+k) x ->
  exists y, x=dig (k mod 2) *> t *> t *> t *> y /\
    match d with
    | O => Port Oth 0 (11+k/2*8) y
    | S a => exists w, y=t *> w /\ Num a (37+k/2*16) w
    end.
Proof.
  intros H. inversion H; subst. rename y into prev.
  rewrite (base6 _ _ _ H0 H1) in H2.
  replace (5+k) with (1+(4+k)) in H2 by lia.
  destruct d as [|a].
  - destruct (P_O7 (k/2*2)) as (y & I & V).
    replace (4+k/2*2) with ((4+k)/2*2) in I by lia.
    rewrite (unique_run _ _ _ _ H2 (G_open 0 (4+k) _ I)).
    replace ((4+k) mod 2) with (k mod 2) by lia.
    exists y. split; [reflexivity|]. apply Offset.
    replace (11+k/2*8) with (11+k/2*2*2*2) by lia. exact V.
  - destruct (P_R7 a (3+k/2*2) ltac:(lia)) as (y & I & V).
    replace (1+(3+k/2*2)) with ((4+k)/2*2) in I by lia.
    rewrite (unique_run _ _ _ _ H2 (G_open (S a) (4+k) _ I)).
    replace ((4+k) mod 2) with (k mod 2) by lia.
    exists (t *> y). split; [reflexivity|]. exists y. split; [reflexivity|].
    replace (37+k/2*16) with (1+((3+k/2*2)*2*2+6)*2) by lia. exact V.
Qed.

Lemma P_even d m k x : 3<=m -> Num d (m*2) x ->
  exists y, insP (1+k) x (dig (k mod 2) *> y) /\ Port (Put true (m+2)) d (k/2) y.
Proof.
  intros L X. destruct (even_tail _ _ _ L X) as (w & -> & V).
  destruct (num_add _ _ _ 2 V) as (v & I & Y).
  destruct (returns _ (Pnum _ _ _ Y) (k/2)) as [y J].
  exists y. split; [exact (P0 k _ _ _ I J)|].
  replace (m+2) with (2+m) by lia. eapply Push; eassumption.
Qed.

Lemma on_empty d m x k : Port (Put true m) d 0 x ->
  (exists y, insP k x (t *> y) /\ Num d (k*2+m) y) /\
  (exists y, insQ k x y /\ Num d (k+m*2) y).
Proof.
  intros Z. inversion Z as [| |s m' d' j a b X R|]; subst.
  rewrite (unique_run _ _ _ _ R (sideRLseq_O tm _)).
  split.
  - destruct (num_add _ _ _ (k*2) X) as (y & I & V).
    exists y. split; [exact (lift (twice _) I)|exact V].
  - exact (num_add _ _ _ k (NE _ _ _ X)).
Qed.

End Unpack.

Module Import Service.

(* Unlike a body scan, an expansion at the tip need not leave credit
   for another letter. Check just the instructions actually executed. *)
Fixpoint fits_at c p :=
  match c with
  | Done _ => true
  | Pay n u => (n<=?p) && fits_at u (p-n)
  | Extra u => fits_at u (1+p)
  | Emit l u => fits_at u (p/radix l*output l)
  | Short u => (1<=?p) && fits_at u (p*2-1)
  end%bool.

Lemma pay_exact c : forall p, fits_at c p=true ->
  let r := execute c p in forall x y,
  run (remain r) (mask (mode r) *> x) y -> acts c p x (tape_of (written r) y).
Proof.
  induction c; intros p H; cbn [fits_at execute] in *; intros x y A.
  - exact A.
  - apply Bool.andb_true_iff in H as [L V]. apply Nat.leb_le in L.
    exists (p-n). split; [lia|]. now apply IHc.
  - now apply IHc.
  - eexists. split; [reflexivity|]. now apply IHc.
  - apply Bool.andb_true_iff in H as [L V]. apply Nat.leb_le in L.
    exists (p-1). eexists. split; [lia|]. split; [reflexivity|].
    replace (1+(p-1)*2) with (p*2-1) by lia. now apply IHc.
Qed.

Definition instructions (s:bool) l i :=
  match l,i with
  | Twice,_ => (0,Emit (if s then Twice else Digit) (Done P))
  | Digit,0 => if s then (2,Pay 1 (Emit Digit (Done P))) else (0,Emit Relay (Done Plain))
  | Digit,_ => (0,if s then Short (Done Qm) else Pay 2 (Emit Digit (Done Qm)))
  | Relay,0 => if s then (2,Pay 1 (Emit Relay (Done P))) else (2,Pay 2 (Emit (Box 0 false) (Done P)))
  | Relay,_ => (0,if s then Pay 1 (Emit Twice (Emit Twice (Done P)))
                     else Pay 4 (Emit Digit (Emit Twice (Done P))))
  | Box _ _,_ =>
    match i with
    | 0 => (0,front s 0 (bare false))
    | 1 => (2,front s 1 (last_low false))
    | 2 => (last_out s false,last_mid s false 0)
    | _ => (0,front s 3 (Pay 1 (Short (bare false))))
    end
  end.

Definition simple l := match l with Box 0 false => true | Box _ _ => false | _ => true end.

Lemma decode s l i : simple l=true -> i<radix l ->
  Rule s l i (fst (instructions s l i)) (snd (instructions s l i)).
Proof.
  destruct l as [| | |[|m] []];try discriminate; cbn [radix];intros _ I;
    destruct i as [|[|[|[|i]]]]; try lia; destruct s;
    cbn [instructions fst snd]; try solve [constructor].
  all: first [apply RM with (c:=bare false); constructor
             |apply RM with (c:=last_low false); constructor
             |apply RM with (c:=Pay 1 (Short (bare false))); constructor;constructor
             |apply RM with (c:=last_mid true false 0); constructor
             |apply RM with (c:=last_mid false false 0); constructor].
Qed.

Record Pass := pass { outw:list Letter; nextu:Mode; nextp:nat; nextq:nat }.

Definition send s p q l i :=
  if ((i <? radix l) && simple l)%bool then
    match s with
    | Plain => Some (pass [(l,phase l i (q+p))] Plain (passed l i (q+p)) 0)
    | _ =>
      let b := match s with P => true | _ => false end in
      let '(n,c) := instructions b l (phase l i q) in
      if fits_at c p then
        let a := execute c p in
        Some (pass (written a) (mode a) (remain a) (passed l i q+n))
      else None
    end
  else None.

Lemma plain_service p q x y : service Plain p q x y <-> run (q+p) x y.
Proof.
  split; [intros (z & A & B); exact (chain A B)|].
  rewrite lpow_add. apply sideRLs_split.
Qed.

Lemma sent s p q l i a : send s p q l i=Some a ->
  forall x y, service (nextu a) (nextp a) (nextq a) x y ->
    service s p q (encode l i *> x) (tape_of (outw a) y).
Proof.
  unfold send. destruct ((i <? radix l) && simple l)%bool eqn:F; [|discriminate].
  apply Bool.andb_true_iff in F as [V B]. apply Nat.ltb_lt in V.
  destruct s.
  3: { inversion 1;subst. intros x y S. apply plain_service in S. apply plain_service.
       exact (lift (turns _ _ _ _ _ i (q+p) (normal l) V) S). }
  all: cbn beta iota; match goal with |- context [instructions ?b _ _] =>
      pose proof (decode b l (phase l i q) B (Nat.mod_upper_bound (i+q) (radix l) ltac:(lia))) as R;
      destruct (instructions b l (phase l i q)) as [n c] eqn:E end;
    cbn [fst snd] in R; destruct (fits_at c p) eqn:A; [|discriminate];
    inversion 1;subst; intros x y (z & G & T); cbn [nextq] in G;
    rewrite lpow_add in G; destruct (sideRLs_split G) as (w & I & J);
    eexists;split; [exact (lift (turns _ _ _ _ _ i q (normal l) V) I)|];
    pose proof (rule_sound _ _ _ _ _ R p _ _ _ J (pay_exact _ _ A _ _ T)) as H1';
    rewrite Str_app_assoc in H1'; exact H1'.
Qed.

Fixpoint sweep w s p q :=
  match w with
  | [] => Some (pass [] s p q)
  | (l,i)::v =>
    match send s p q l i with
    | None => None
    | Some a =>
      match sweep v (nextu a) (nextp a) (nextq a) with
      | None => None
      | Some b => Some (pass (outw a++outw b) (nextu b) (nextp b) (nextq b))
      end
    end
  end.

Lemma sweep_sound w : forall s p q a, sweep w s p q=Some a ->
  forall x y, service (nextu a) (nextp a) (nextq a) x y ->
    service s p q (tape_of w x) (tape_of (outw a) y).
Proof.
  induction w as [|[l i] w IH]; intros s p q a E.
  - inversion E;subst. auto.
  - cbn [sweep] in E. destruct (send s p q l i) as [b|] eqn:I;[|discriminate].
    destruct (sweep w _ _ _) as [c|] eqn:J; inversion E;subst.
    intros x y T. cbn [outw]. rewrite tape_cat.
    exact (sent _ _ _ _ _ _ I _ _ (IH _ _ _ _ J _ _ T)).
Qed.

(* Temporary roots: the auxiliary tail and the virtual A(2). *)
Inductive View : Kind -> nat -> nat -> side -> Prop :=
| ordinary l d j x : Port l d j x -> View l d j x
| auxiliary d j x : run j (seedS d) x -> View Oth d j x
| empty : View W 0 2 0inf.

Lemma open_tail d j x : View Oth d j x -> run j (seedS d) x.
Proof. inversion 1;subst; [inversion H0;subst|];auto. Qed.

Lemma open_num d j x : View W d j x -> Num d j x \/ (d=0 /\ j=2 /\ x=0inf).
Proof. intros V. inversion V;subst; [inversion H;subst|];auto. Qed.

Lemma open_push s m d j x : View (Put s m) d j x ->
  exists y, Num d m y /\ run j (mask2 s *> y) x.
Proof. intros V. inversion V;subst; inversion H;subst; eauto. Qed.

Lemma base_ready d : settles (seedS d).
Proof.
  destruct d as [|a]; [exact settles_O|].
  apply already. apply (ConsWord Relay 0); [cbn;lia|]. exact (BaseNum _ _ _ (NU a)).
Qed.

Lemma feed l d j x : View l d j x -> forall q, exists y, run q x y /\ View l d (j+q) y.
Proof.
  destruct 1;intro q.
  - destruct (port_add _ _ _ _ H q) as (y & I & Y). exists y. auto using ordinary.
  - destruct (extend_run _ _ _ (base_ready d) H q) as (y & I & Y).
    exists y. auto using auxiliary.
  - destruct q; [exists 0inf;split;[constructor|exact empty]|].
    destruct (zero_add (S q) ltac:(lia)) as (y & I & Y).
    exists y. rewrite Nat.add_comm. auto using ordinary,Root.
Qed.

(* Two successive descents suffice. No dependence on the absolute R level. *)
Inductive Layer := A0 | R0 | Deep | Pos | Any.
Definition level a d :=
  match a with A0 => d=0 | R0 => d=1 | Deep => 2<=d | Pos => 1<=d | Any => True end.
Definition down a :=
  match a with R0 => A0 | Deep => Pos | _ => Any end.
Inductive Reply :=
| Miss
| Finish (w:list Letter) (b:Kind) (i:nat)
| Continue (w:list Letter) (a:Layer) (b:Kind) (i:nat) (u:Mode) (p:nat).

Definition reflects u p x r :=
  match r with
  | Miss => True
  | Finish w b i => exists d y, run p (mask u *> x) (tape_of w y) /\ Port b d i y
  | Continue w a b i s n =>
    exists d y, level a d /\ View b d i y /\
    forall z, run n (mask s *> y) z -> run p (mask u *> x) (tape_of w z)
  end.

Definition correct a l j u p r :=
  forall d x, level a d -> View l d j x -> reflects u p x r.

Definition read u p w a b i :=
  match sweep w u p 0 with
  | None => Miss
  | Some r => Continue (outw r) a b (i+nextq r) (nextu r) (nextp r)
  end.

Lemma read_ok u p w a b i d x :
  level a d -> View b d i x -> reflects u p (tape_of w x) (read u p w a b i).
Proof.
  intros A V. unfold read. destruct (sweep w u p 0) as [r|] eqn:E;[|exact I].
  destruct (feed _ _ _ _ V (nextq r)) as (y & J & Y).
  exists d,y. split;[exact A|]. split; [exact Y|].
  intros z Z. destruct (sweep_sound _ _ _ _ _ E x z (ex_intro _ y (conj J Z)))
    as (t0 & H & F).
  rewrite (unique_run 0 _ _ _ (sideRLseq_O tm _) H). exact F.
Qed.

Lemma seal u p x w b i d y :
  run p (mask u *> x) (tape_of w y) -> Port b d i y -> reflects u p x (Finish w b i).
Proof. intros;exists d,y;auto. Qed.

Definition opens d l j w e b i :=
  forall x, View l d j x -> exists y, x=tape_of w y /\ View b e i y.
Lemma use_view d l j w e b i a u p x :
  opens d l j w e b i -> level a e -> View l d j x ->
  reflects u p x (read u p w a b i).
Proof. intros H A X. destruct (H _ X) as (y & -> & Y). eapply read_ok; eauto. Qed.

Lemma at5 s d j x : View (Put s 5) d j x -> run j (mask2 s *> last5 d) x.
Proof.
  intro V. destruct (open_push _ _ _ _ _ V) as (y & Y & I).
  apply below6 in Y. change (y=last5 d) in Y. now subst y.
Qed.

Lemma spread5 d k : opens d (Put true 5) (1+k) [(Twice,0)] d Oth (1+k*2).
Proof.
  intros x V. destruct (returns _ (base_ready d) (1+k*2)) as [y I].
  exists y. split; [|now apply auxiliary].
  exact (unique_run _ _ _ _ (at5 _ _ _ _ V) (P5 _ _ _ I)).
Qed.

Lemma split5 d k : opens d (Put false 5) (2+k) [(Digit,k mod 2)] d Oth (k/2).
Proof.
  intros x V. destruct (returns _ (base_ready d) (k/2)) as [y I].
  exists y. split; [|now apply auxiliary].
  exact (unique_run _ _ _ _ (at5 _ _ _ _ V) (Q5 _ _ _ I)).
Qed.

Lemma spread7 d k : opens d (Put true 7) (2+k) [(Twice,0);(Digit,1)]
  (Nat.pred d) W (2+k+offset d).
Proof.
  intros x V. destruct (open_push _ _ _ _ _ V) as (y & Y & I).
  destruct (odd_tail d 3 _ ltac:(lia) Y) as (w & -> & U).
  apply below6 in U. change (w=last3 d) in U. subst w.
  destruct (P7 d k) as (v & F & G).
  exists v. split; [exact (unique_run _ _ _ _ I F)|auto using ordinary,Root].
Qed.

Lemma spread9 d k : opens d (Put true 9) (2+k) [(Twice,0);(Relay,1)] d W ((2+k)*2).
Proof.
  intros x V. destruct (open_push _ _ _ _ _ V) as (y & Y & I).
  destruct (odd_tail d 4 _ ltac:(lia) Y) as (w & -> & U).
  apply below6 in U. change (w=last4 d) in U. subst w.
  destruct (P9 d k) as (v & F & G).
  exists v. split; [exact (unique_run _ _ _ _ I F)|auto using ordinary,Root].
Qed.

Lemma spread_even d m k : 3<=m ->
  opens d (Put true (m*2)) (1+k) [(Digit,k mod 2)] d (Put true (m+2)) (k/2).
Proof.
  intros L x V. destruct (open_push _ _ _ _ _ V) as (y & Y & I).
  destruct (P_even _ _ k _ L Y) as (v & F & G).
  exists v. split; [exact (unique_run _ _ _ _ I F)|auto using ordinary].
Qed.

Lemma split_even d m k : 2<=k ->
  opens d (Put false (m*2)) k [(Relay,k mod 2)] d W (k/2*2+m).
Proof.
  intros K x V. destruct (open_push _ _ _ _ _ V) as (y & Y & I).
  destruct (Q_even _ _ _ _ K Y) as (v & F & G).
  exists v. split; [exact (unique_run _ _ _ _ I F)|auto using ordinary,Root].
Qed.

Lemma spread_O k : opens 0 Oth (4+k) [(Box 0 false,k mod 4)] 0 W (k/4+2).
Proof.
  intros x V. destruct (O_view k) as (v & F & G).
  exists v. split; [exact (unique_run _ _ _ _ (open_tail _ _ _ V) F)|].
  destruct (k/4); cbn [Nat.eqb] in G; [subst;exact empty|auto using ordinary,Root].
Qed.

Lemma spread_S d k : opens (S d) Oth k [(Relay,k mod 2)] (S d) W (k/2*2+1).
Proof.
  intros x V. destruct (S_view d k) as (v & F & G).
  exists v. split; [exact (unique_run _ _ _ _ (open_tail _ _ _ V) F)|auto using ordinary,Root].
Qed.

Definition triangles := [(Twice,0);(Twice,0);(Twice,0)].
Lemma nest_O k : opens 0 Nest (5+k) ((Digit,k mod 2)::triangles) 0 Oth (11+k/2*8).
Proof.
  intros x V. inversion V;subst. destruct (G_view _ _ _ H) as (v & -> & G).
  exists v. auto using ordinary.
Qed.
Lemma nest_R d k : opens (S d) Nest (5+k)
  ((Digit,k mod 2)::(Twice,0)::triangles) d W (37+k/2*16).
Proof.
  intros x V. inversion V;subst. destruct (G_view _ _ _ H) as (v & -> & y & -> & G).
  exists y. auto using ordinary,Root.
Qed.

End Service.

Module Import Peel.

Definition which a (base upper : Reply) :=
  match a with A0 => base | Any => Miss | _ => upper end.

Lemma choose a l j u p b c :
  (forall x, View l 0 j x -> reflects u p x b) ->
  (forall d x, level a (S d) -> level (down a) d ->
    View l (S d) j x -> reflects u p x c) ->
  correct a l j u p (which a b c).
Proof.
  intros F G d x A X. destruct a; [cbn in A;subst;auto| | | |exact I].
  all: destruct d; cbn in A; [lia|now apply (G d x A ltac:(cbn;lia))].
Qed.

Definition plain_tail a w j :=
  which a (Finish w Oth j)
    (if 2<=?j then Finish w (Put false 6) (j-2) else Miss).

Lemma tail_result a d w i y u p x :
  level a d -> View Oth d i y -> run p (mask u *> x) (tape_of w y) ->
  reflects u p x (plain_tail a w i).
Proof.
  intros A V J. apply open_tail in V. unfold plain_tail.
  destruct a; [cbn in A;subst;exact (seal _ _ _ _ _ _ _ _ J (Offset _ _ V))| | | |exact I].
  all: destruct d;cbn in A;[lia|];cbn [which];
    destruct i as [|[|i]];try exact I;
    destruct (sideRLs_split (ltac:(rewrite <- lpow_add; exact V):
      sideRLs tm (h^^2 ++ h^^i) (seedS (S d)) y)) as (z & L & R);
    rewrite (unique_run _ _ _ _ L (S_Q6 d)) in R;
    eapply seal;[exact J|];
    replace (S (S i)-2) with i by lia;
    exact (Push false 6 _ _ _ _ (NE _ _ _ (last3_num (S d))) R).
Qed.

Definition keep_view l i := Finish [] l i.
Definition keep_at a l i :=
  match l with
  | Oth => plain_tail a [] i
  | W => if 2<?i then keep_view W i else Miss
  | Put true m =>
    match m,i with
    | 5, S k => plain_tail a [(Twice,0)] (1+k*2)
    | 7, S (S k) => which a (Finish [(Twice,0)] W (1+(2+k+1)*2))
        (Finish [(Twice,0);(Digit,1)] W (2+k+6))
    | 9, S (S k) => Finish [(Twice,0);(Relay,1)] W ((2+k)*2)
    | _,_ => keep_view l i
    end
  | _ => keep_view l i
  end.

Lemma under_view a l i u p x d y :
  level a d -> View l d i y -> run p (mask u *> x) y ->
  reflects u p x (keep_at a l i).
Proof.
  intros A V I. destruct l as [| |s m|].
  - cbn [keep_at]. destruct (2<?i) eqn:H; [|exact Logic.I].
    apply Nat.ltb_lt in H. destruct (open_num _ _ _ V) as [Y|(_ & E & _)]; [|lia].
    exists d,y. auto using Root.
  - exact (tail_result _ _ [] _ _ _ _ _ A V I).
  - assert (reflects u p x (keep_view (Put s m) i)).
    { inversion V;subst. exists d,y;auto. }
    destruct s; [|exact H].
    destruct m as [|[|[|[|[|[|[|[|[|[|m]]]]]]]]]]; try exact H;
      destruct i as [|[|k]];try exact H.
    + destruct (spread5 d 0 _ V) as (z & -> & Z). exact (tail_result _ _ [(Twice,0)] _ _ _ _ _ A Z I).
    + destruct (spread5 d (S k) _ V) as (z & -> & Z). exact (tail_result _ _ [(Twice,0)] _ _ _ _ _ A Z I).
    + destruct (spread7 d k _ V) as (z & -> & Z).
      destruct (open_num _ _ _ Z) as [Y|(_ & E & _)];[|destruct d;cbn [offset] in E;lia].
      destruct a; cbn in A; [subst d| | | |exact Logic.I].
      { exists 0,(d1 *> z). split; [exact I|exact (Root _ _ _ (NO _ _ _ Y))]. }
      all: destruct d; [lia|]; exists d,z;split;[exact I|exact (Root _ _ _ Y)].
    + destruct (spread9 d k _ V) as (z & -> & Z).
      destruct (open_num _ _ _ Z) as [Y|(_ & E & _)];[|lia].
      exists d,z. split; [exact I|now apply Root].
  - inversion V;subst. exists d,y;auto.
Qed.

Lemma ordinary_end a l j p : correct a l j Plain p (keep_at a l (j+p)).
Proof.
  intros d x A X. destruct (feed _ _ _ _ X p) as (y & J & V).
  exact (under_view _ _ _ Plain p x _ _ A V J).
Qed.

Definition split_Q a m j u p :=
  match j with
  | S (S k) =>
    if m=?5 then read u p [(Digit,k mod 2)] a Oth (k/2)
    else if m mod 2=?0 then read u p [(Relay,j mod 2)] a W (j/2*2+m/2)
    else Miss
  | _ => Miss
  end.
Lemma split_Q_ok a m j u p : correct a (Put false m) j u p (split_Q a m j u p).
Proof.
  destruct j as [|[|k]];try solve [intros d x _ _;exact I].
  unfold split_Q. destruct (m=?5) eqn:M.
  - apply Nat.eqb_eq in M;subst. intros d x A X. exact (use_view _ _ _ _ _ _ _ _ _ _ _ (split5 d k) A X).
  - destruct (m mod 2=?0) eqn:H; [|intros d x _ _;exact I].
    apply Nat.eqb_eq in H. intros d x A X. replace m with (m/2*2) in X by lia.
    exact (use_view _ _ _ _ _ _ _ _ _ _ _ (split_even d (m/2) (2+k) ltac:(lia)) A X).
Qed.

Definition unfold_G a j u p :=
  match j with
  | S (S (S (S (S k)))) => which a
      (read u p ((Digit,k mod 2)::triangles) A0 Oth (11+k/2*8))
      (read u p ((Digit,k mod 2)::(Twice,0)::triangles) (down a) W (37+k/2*16))
  | _ => Miss end.
Lemma unfold_G_ok a j u p : correct a Nest j u p (unfold_G a j u p).
Proof.
  destruct j as [|[|[|[|[|k]]]]]; try solve [intros d x _ _;exact I].
  apply choose.
  - intros x V. exact (use_view _ _ _ _ _ _ _ A0 _ _ _ (nest_O k) eq_refl V).
  - intros d x _ A X. exact (use_view _ _ _ _ _ _ _ _ _ _ _ (nest_R d k) A X).
Qed.

Definition empty_P m u p :=
  match u with
  | P => Finish [(Twice,0)] W (p*2+m)
  | Qm => Finish [] W (p+m*2)
  | _ => Miss end.
Lemma empty_P_ok a m u p : correct a (Put true m) 0 u p (empty_P m u p).
Proof.
  intros d x A V. inversion V; subst.
  destruct (on_empty _ _ _ p H) as [(y & I & U) (z & J & T)].
  destruct u; [exists d,y|exists d,z|exact Logic.I];split;auto using Root.
Qed.

Definition start_P a m k u p :=
  if m mod 2=?0 then
    if 6<=?m then read u p [(Digit,k mod 2)] a (Put true (m/2+2)) (k/2)
    else Miss
  else if m=?5 then read u p [(Twice,0)] a Oth (1+k*2)
  else match k with
       | 0 => Miss
       | S _ =>
         if m=?7 then which a
            (read u p [(Twice,0);(Digit,1)] A0 W (1+k+1))
            (read u p [(Twice,0);(Digit,1)] (down a) W (1+k+6))
         else if m=?9 then read u p [(Twice,0);(Relay,1)] a W ((1+k)*2)
         else Miss
       end.

Lemma start_P_ok a m k u p :
   correct a (Put true m) (1+k) u p (start_P a m k u p).
Proof.
  unfold start_P. destruct (m mod 2=?0) eqn:E.
  - destruct (6<=?m) eqn:M;[|intros d x _ _;exact I].
    apply Nat.eqb_eq in E. apply Nat.leb_le in M. intros d x A X.
    replace m with (m/2*2) in X by lia.
    exact (use_view _ _ _ _ _ _ _ _ _ _ _ (spread_even d (m/2) k ltac:(lia)) A X).
  - destruct (m=?5) eqn:M.
    + apply Nat.eqb_eq in M;subst. intros d x A X.
      exact (use_view _ _ _ _ _ _ _ _ _ _ _ (spread5 d k) A X).
    + destruct k; [intros d x _ _;exact I|].
      destruct (m=?7) eqn:N.
      * apply Nat.eqb_eq in N;subst. apply choose.
        -- intros x X. exact (use_view _ _ _ _ _ _ _ A0 _ _ _ (spread7 0 k) eq_refl X).
        -- intros d x _ D X. exact (use_view _ _ _ _ _ _ _ _ _ _ _ (spread7 (S d) k) D X).
      * destruct (m=?9) eqn:L; [|intros d x _ _;exact I].
        apply Nat.eqb_eq in L;subst. intros d x A X.
        exact (use_view _ _ _ _ _ _ _ _ _ _ _ (spread9 d k) A X).
Qed.

Definition at_A_tail j u p :=
  match j,u,p with
  | 1,P,S k => Finish [(Twice,0)] W (k*2+3)
  | 3,P,S (S k) => Finish [(Twice,0);(Twice,0)] W (k*2*2+6)
  | 3,Qm,S (S (S (S (S (S k))))) => Finish [(Digit,k mod 2);(Twice,0)] W (k/2*2+4)
  | 5,P,S k => Finish [(Twice,0)] W (k*2+1)
  | _,_,_ => Miss end.
Lemma at_A_tail_ok j u p x : View Oth 0 j x -> reflects u p x (at_A_tail j u p).
Proof.
  intros H. apply open_tail in H.
  destruct j as [|[|[|[|[|[|j]]]]]];destruct u; try exact I.
  - destruct p as [|k];[exact I|]. rewrite (unique_run _ _ _ _ H to1).
    destruct (P_O1 k) as (y & J & N). exists 0,y. split;[exact J|now apply Root].
  - destruct p as [|[|k]]; try exact I. rewrite (unique_run _ _ _ _ H to3).
    destruct (P_O3 k) as (y & J & N). exists 0,y. split;[exact J|now apply Root].
  - destruct p as [|[|[|[|[|[|k]]]]]];try exact I. rewrite (unique_run _ _ _ _ H to3).
    destruct (Q_O3 k) as (y & J & N). exists 0,y. split;[exact J|now apply Root].
  - destruct p as [|k];[exact I|]. rewrite (unique_run _ _ _ _ H to5).
    destruct (P_O5 k) as (y & J & N). exists 1,y. split;[exact J|now apply Root].
Qed.

Definition peel_tail a j u p :=
  which a
    (if ((4<=?j) && negb ((j=?5) && match u with P => true | _ => false end))%bool
     then read u p [(Box 0 false,(j-4) mod 4)] A0 W ((j-4)/4+2)
     else at_A_tail j u p)
    (read u p [(Relay,j mod 2)] a W (j/2*2+1)).
Lemma peel_tail_ok a j u p : correct a Oth j u p (peel_tail a j u p).
Proof.
  apply choose.
  - intros x X. destruct (_ && _)%bool eqn:E; [|now apply at_A_tail_ok].
    apply Bool.andb_true_iff in E as [E _]. apply Nat.leb_le in E.
    replace j with (4+(j-4)) in X by lia.
    exact (use_view _ _ _ _ _ _ _ A0 _ _ _ (spread_O _) eq_refl X).
  - intros d x A _ X. exact (use_view _ _ _ _ _ _ _ _ _ _ _ (spread_S _ _) A X).
Qed.

Definition peel a l j u p r :=
  match l with
  | W => Miss
  | Oth => peel_tail a j u p
  | Nest => unfold_G a j u p
  | Put false m => split_Q a m j u p
  | Put true m =>
    if ((m=?6) && (j=?5) && (r=?8) && match u with P=>true | _=>false end)%bool
    then Finish [] Nest p
    else match j with 0 => empty_P m u p | S k => start_P a m k u p end
  end.

Theorem peel_ok a l j u p r : correct a l j u p (peel a l j u p r).
Proof.
  destruct l as [| |[] m|];[intros d x A V; exact I|apply peel_tail_ok| |apply split_Q_ok|apply unfold_G_ok].
  cbn [peel]. destruct (_ && _)%bool eqn:H.
  - repeat rewrite Bool.andb_true_iff in H.
    destruct H as [[[M J] _] U]. apply Nat.eqb_eq in M,J. subst.
    destruct u;try discriminate. intros d x A V.
    destruct (open_push _ _ _ _ _ V) as (y & N & F).
    destruct (returns _ (G_base _ _ _ N F) p) as [z R].
    exists d,z. split;[exact R|exact (Nested _ _ _ _ _ N F R)].
  - destruct j;[apply empty_P_ok|apply start_P_ok].
Qed.

End Peel.

Module Import Digits.

Lemma roll8 d n x : Num d 8 x -> exists y, insQ n x y /\ Port (Put false 4) d (2+n) y.
Proof.
  intro X. destruct (even_tail d 4 _ ltac:(lia) X) as (w & -> & W).
  apply below6 in W. change (w=last4 d) in W. subst.
  destruct (Q_even d 2 2 _ ltac:(lia) (last4_num d)) as (z & I & Z).
  apply below6 in Z. change (z=last4 d) in Z. subst.
  destruct (returns _ (Qnum _ _ _ X) n) as (y & J).
  exists y. split; [exact J|]. exact (Push false 4 _ _ _ _ (last4_num d) (chain I J)).
Qed.

Lemma roll10 d n x : Num d 10 x -> exists y, insQ n x y /\ Port (Put false 6) d (2+n) y.
Proof.
  intro X. destruct (even_tail d 5 _ ltac:(lia) X) as (w & -> & W).
  apply below6 in W. change (w=last5 d) in W. subst.
  destruct (Q_even d 3 2 _ ltac:(lia) (NE _ _ _ (last3_num d))) as (z & I & Z).
  apply below6 in Z. change (z=last5 d) in Z. subst.
  destruct (returns _ (Qnum _ _ _ X) n) as (y & J).
  exists y. split; [exact J|]. exact (Push false 6 _ _ _ _ (NE _ _ _ (last3_num d)) (chain I J)).
Qed.

Lemma freeze s d j x n : Num d j x -> reflects (active s) n x (Finish [] (Put s j) n).
Proof.
  intro X. destruct (returns _ (insertion_settles _ s (BaseNum _ _ _ X)) n) as (y & I).
  exists d,y. split; [destruct s; exact I|exact (Push s j _ _ _ _ X I)].
Qed.

Definition passE a m k :=
  Continue [(Digit,k mod 2)] a W (2+m) P (k/2).

Lemma passE_ok a m k d x : 3<=m -> level a d -> Num d (m*2) x ->
  reflects P (1+k) x (passE a m k).
Proof.
  intros H A X. destruct (even_tail _ _ _ H X) as (w & -> & V).
  destruct (num_add _ _ _ 2 V) as (v & I & Y).
  exists d,v. split;[exact A|]. split; [now apply ordinary,Root|].
  intros z J. exact (P0 _ _ _ _ I J).
Qed.

Definition passO (s:bool) a m k :=
  Continue (if s then [(Twice,0)] else [(Digit,k mod 2)]) a W m Qm
    (if s then 1+k*2 else k/2).
Lemma passO_ok s a m k d x : 3<=m -> level a d -> Num d (1+m*2) x ->
  reflects (active s) ((if s then 1 else 2)+k) x (passO s a m k).
Proof.
  intros H A X. destruct (odd_tail _ _ _ H X) as (w & -> & V).
  exists d,w. split;[exact A|]. split; [now apply ordinary,Root|].
  intros z J. destruct s; [exact (P1 k _ _ J)|exact (Q1 k _ _ J)].
Qed.

Definition flush m k := Finish [(Relay,k mod 2)] W (k/2*2+m).
Definition trim n p :=
  if n=?6 then Finish [] (Put false 6) p else
  if n=?8 then Finish [] (Put false 4) (2+p) else
  if n=?10 then Finish [] (Put false 6) (2+p) else flush (n/2) p.

Lemma flush_ok d n x p : n mod 2=0 -> Num d n x -> 2<=p ->
  reflects Qm p x (flush (n/2) p).
Proof.
  intros E X H. replace n with (n/2*2) in X by lia.
  destruct (Q_even _ _ _ _ H X) as (y & I & V).
  exists d,y. split;[exact I|now apply Root].
Qed.
Lemma trim_ok d n x p : n mod 2=0 -> Num d n x -> 2<=p -> reflects Qm p x (trim n p).
Proof.
  intros E X H. unfold trim.
  destruct (n=?6) eqn:K;[apply Nat.eqb_eq in K; subst; exact (freeze false _ _ _ p X)|].
  destruct (n=?8) eqn:L; [apply Nat.eqb_eq in L;subst; exists d;now apply roll8|].
  destruct (n=?10) eqn:M; [apply Nat.eqb_eq in M;subst;exists d;now apply roll10|].
  exact (flush_ok _ _ _ _ E X H).
Qed.

Definition roll a n u p r (digit:bool) :=
  match u,p with
  | P,S k =>
    if n mod 2=?0 then
      if ((r<=?8) || ((r=?16) && (n<=?8) && digit))%bool
      then Finish [] (Put true n) p else passE a (n/2) k
    else passO true a (n/2) k
  | Qm,S (S k) =>
    if n mod 2=?0 then if r=?16 then trim n p else flush (n/2) p
    else passO false a (n/2) k
  | _,_ => Miss end.

Lemma roll_ok a n u p r b d x : 6<=n -> level a d -> Num d n x ->
  reflects u p x (roll a n u p r b).
Proof.
  intros L A X. destruct u,p as [|k]; try exact I.
  - unfold roll. destruct (n mod 2=?0) eqn:E.
    + apply Nat.eqb_eq in E. destruct (_ || _)%bool; [exact (freeze true _ _ _ _ X)|].
      apply (passE_ok a (n/2) k d x ltac:(lia) A). now replace (n/2*2) with n by lia.
    + apply Nat.eqb_neq in E. apply (passO_ok true a (n/2) k d x ltac:(lia) A).
      now replace (1+n/2*2) with n by lia.
  - destruct k; [exact I|]. unfold roll. destruct (n mod 2=?0) eqn:E.
    + apply Nat.eqb_eq in E. destruct (r=?16); [eapply trim_ok|eapply flush_ok]; eauto;lia.
    + apply Nat.eqb_neq in E. apply (passO_ok false a (n/2) k d x ltac:(lia) A).
      now replace (1+n/2*2) with n by lia.
Qed.

Definition smallP a n p :=
  match n,p with
  | 1,_ => Finish [(Twice,0)] W (p*2+4)
  | 3,S k => which a Miss (Finish [(Twice,0)] W (k*2+9))
  | 4,_ => Finish [] W (p+1)
  | 5,S k => plain_tail a [(Twice,0)] (1+k*2)
  | _,_ => Miss end.
Lemma smallP_ok a d n x p : level a d -> Num d n x ->
  reflects P p x (smallP a n p).
Proof.
  intros A V. apply below6 in V.
  destruct n as [|[|[|[|[|[|n]]]]]]; try exact I; cbn [bottom] in V.
  - destruct d;[contradiction|]. subst x. destruct (R1 d p) as (y & J & Y).
    exists d,y. split;[exact J|now apply Root].
  - destruct p;[exact I|]. subst x. destruct d.
    + destruct a;cbn in A; try lia; exact I.
    + destruct (P_R3 d p) as (y & J & Y).
      destruct a;cbn in A; try lia; try exact I; exists d,y; (split;[exact J|now apply Root]).
  - subst x. destruct (W4 d p) as (y & J & Y). exists (S d),y. split;[exact J|now apply Root].
  - destruct p;[exact I|]. subst x.
    destruct (returns _ (base_ready d) (1+p*2)) as (y & J).
    exact (tail_result _ _ [(Twice,0)] _ _ P _ _ A (auxiliary _ _ _ J) (P5 _ _ _ J)).
Qed.

Definition smallQ a n p :=
  match n with
  | 2 => which a (Finish [] Oth p) Miss
  | 3 => which a (Finish [] W (p+4)) (if 2<=?p then Finish [] W (p+14) else Miss)
  | 4 | 5 => Finish [] (Put false n) p
  | _ => Miss end.
Lemma smallQ_ok a d n x p : level a d -> View W d n x ->
  reflects Qm p x (smallQ a n p).
Proof.
  intros A V. destruct (open_num _ _ _ V) as [X|(-> & -> & ->)].
  - destruct n as [|[|[|[|[|[|n]]]]]]; try exact I;
      try exact (freeze false _ _ _ p X); apply below6 in X.
    + destruct d;[contradiction|]. destruct a;cbn in A;try lia;exact I.
    + change (x=last3 d) in X. subst. destruct d.
      * destruct (num_add _ _ _ p NA4) as (y & J & Y).
        destruct a;cbn in A; try lia;try exact I. exists 0,y. split; [exact J|now apply Root].
      * destruct a;cbn in A;try lia;try exact I;
          destruct p as [|[|k]];try exact I;
          destruct (Q_R3 d k) as (y & J & Y); exists d,y;(split;[exact J|now apply Root]).
  - destruct a;cbn in A; try lia; try exact I.
    destruct (returns _ settles_O p) as [y J]. exists 0,y.
    split;[unfold mask; st; exact J|now apply Offset].
Qed.

Definition step_at a l j u p r b :=
  match u,l with
  | Plain,_ => keep_at a l (j+p)
  | P,W => if j<?6 then smallP a j p else roll a j P p r b
  | Qm,W => if j<?6 then smallQ a j p else roll a j Qm p r b
  | _,_ => peel a l j u p r
  end.

Theorem step_at_ok a l j u p r b : correct a l j u p (step_at a l j u p r b).
Proof.
  destruct u; [| |apply ordinary_end];
    destruct l; try apply peel_ok; cbn [step_at];intros d x A X;
    destruct (j<?6) eqn:E; try exact (smallQ_ok _ _ _ _ _ A X);
    destruct (open_num _ _ _ X) as [Y|(_ & -> & _)];try discriminate;try exact I;
    try exact (smallP_ok _ _ _ _ _ A Y);
    apply Nat.ltb_ge in E; eapply roll_ok;eauto.
Qed.

Record Answer := answer { words:list Letter; dest:Kind; idx:nat }.
Definition next_width r w := r*factor output w /factor radix w.
Definition lastD w b :=
  match w with [] => b | _ => match final Twice w with Digit => true | _ => false end end.

Fixpoint resolve fuel a l j u p r b :=
  match fuel with
  | 0 => None
  | S f => match step_at a l j u p r b with
    | Miss => None
    | Finish w c i => Some (answer w c i)
    | Continue w a' l' j' u' p' =>
      match resolve f a' l' j' u' p' (next_width r w) (lastD w b) with
      | None => None
      | Some v => Some (answer (w++words v) (dest v) (idx v))
      end
    end
  end.

Lemma resolve_ok f : forall a l j u p r b v, resolve f a l j u p r b=Some v ->
  correct a l j u p (Finish (words v) (dest v) (idx v)).
Proof.
  induction f; [discriminate|]. intros a l j u p r b v E d x A V.
  pose proof (step_at_ok _ _ _ u p r b d x A V) as H. cbn [resolve] in E.
  destruct (step_at _ _ _ _ _ _ _) as [|w c i|w e k i s n];[discriminate|inversion E; exact H |].
  destruct (resolve f _ _ _ _ _ _ _) as [v'|] eqn:J;inversion E;subst.
  destruct H as (d' & y & L & Y & F).
  destruct (IHf _ _ _ _ _ _ _ _ J _ _ L Y) as (h0 & z & I & Z).
  exists h0,z. split;[cbn [words]; rewrite tape_cat;now apply F|exact Z].
Qed.

Definition solve a l j u p K := resolve 24 a l j u p (K*alpha u) false.
Lemma solve_ok a l j u p K v z d x : solve a l j u p K=Some v ->
  level a d -> Port l d j x ->
  (exists fresh t0, Return l j u p K z fresh (words v) (dest v) (idx v) t0) ->
  Served l j u p K z x.
Proof.
  intros E A X (f & t0 & T).
  destruct (resolve_ok _ _ _ _ _ _ _ _ _ E d x A (ordinary _ _ _ _ X)) as (e & y & I & Y).
  exists f,(words v),(dest v),e. exists (idx v),y,t0. auto.
Qed.

End Digits.

Module Import Range.

Definition kinds := [W;Oth;Put true 6;Put true 8;Put true 10;Put true 12;Put true 14;
                     Nest;Put false 4;Put false 5;Put false 6].
Definition highb l :=
  match l with Nest => true | Put true m => 10<=?m | _ => false end.
Definition sens l := match l with Put false _ | Oth => true | _ => false end.
Definition lower l :=
  match l with W|Oth => 4 | Put false 5 => 9 | _ => if highb l then 5 else 3 end.
Definition upper_index l K := 145*K/112 + match l with W=>13 | _=>0 end.
Definition isp u := match u with P => true | _ => false end.
Definition isW l := match l with W => true | _ => false end.
Definition is5 l := match l with Put false 5 => true | _ => false end.
Definition is8 l := match l with Put true 8 => true | _ => false end.
Definition heated_in l j u := (isp u && sens l && Nat.even j)%bool.
Definition rich l j u K := (heated_in l j u ||
  (isp u && isW l && Nat.even j && (145*K<?56*(2*j-13))))%bool.
Definition light l j K := ((32<=?K) && (2*basic l j<=?K))%bool.
Definition possible l j u K :=
  (negb ((K=?8) && (isp u || (9<?basic l j) || is5 l)) &&
   negb ((K=?16) && (highb l || (isp u && is8 l))) &&
   if light l j K then negb ((K=?32) && heated_in l j u && is5 l)
   else negb ((K=?32) && highb l) && (negb (rich l j u K) || (64<=?K)))%bool.
Definition low l j u K :=
  if light l j K then
    if ((K=?32) && isp u)%bool then 23 else (2*K*alpha u+2)/3+flag u
  else if rich l j u K then 27*K/32 else 3*K*alpha u/4+flag u.
Definition bonus l j u K :=
  if (negb (light l j K) && rich l j u K)%bool then 3*K
  else if (heated_in l j u || (isp u && highb l))%bool then 64 else 0.

Lemma hot_ref l j u : heated_in l j u=true <-> hot l j u.
Proof.
  unfold heated_in,hot. rewrite !Bool.andb_true_iff.
  destruct l as [| |[] m|],u; cbn [isp sens sensitive];intuition discriminate.
Qed.
Lemma rich_ref l j u K : rich l j u K=true <-> costly l j u K.
Proof.
  unfold rich,costly. rewrite Bool.orb_true_iff,hot_ref,!Bool.andb_true_iff,Nat.ltb_lt.
  destruct l,u; cbn [isp isW];intuition discriminate.
Qed.
Lemma high_ref l : highb l=true <-> high l.
Proof. destruct l as [| |[] m|];cbn [highb high];try apply Nat.leb_le;intuition discriminate. Qed.

Definition Check := Layer -> Kind -> nat -> Mode -> nat -> nat -> nat -> bool.
Definition pair (f:Check) a l j u p K z :=
  if f a l j u p K z then f a l j u (S p) K z else false.
Definition trio (f:Check) l j u K :=
  if possible l j u K then
    let p:=low l j u K in let z:=bonus l j u K in
    if pair f A0 l j u p K z then
      match l with Oth => true | _ =>
        if pair f R0 l j u p K z then pair f Deep l j u p K z else false end
    else false
  else true.
Fixpoint range (n:nat) (f:nat -> bool) :=
  match n with O => true | S k => if f k then range k f else false end.
Definition block (f:Check) K l :=
  range (S (upper_index l K)-lower l) (fun i =>
    let j := lower l+i in if trio f l j P K then trio f l j Qm K else false).
Definition group (f:Check) K := forallb (block f K) kinds.
Definition small (f:Check) := forallb (group f) [8;16;32;64;128;256].

Lemma isp_ref u : isp u=true <-> u=P.
Proof. destruct u;cbn;intuition discriminate. Qed.
Lemma at5_ref l : is5 l=true <-> l=Put false 5.
Proof. destruct l as [| |[] [|[|[|[|[|[|n]]]]]]|];cbn;intuition discriminate. Qed.
Lemma at8_ref l : is8 l=true <-> l=Put true 8.
Proof. destruct l as [| |[] [|[|[|[|[|[|[|[|[|n]]]]]]]]]|];cbn;intuition discriminate. Qed.

Lemma eligible l j u p K z : Limits l j u p K z ->
  possible l j u K=true /\ low l j u K<=p /\ bonus l j u K<=z.
Proof.
  intros [_ _ _ _ _ A B _ H L E].
  assert ((if (heated_in l j u || (isp u && highb l))%bool then 64 else 0)<=z) as S.
  { destruct (_ || _)%bool eqn:J; [apply H|lia].
    now rewrite Bool.orb_true_iff, Bool.andb_true_iff, hot_ref, isp_ref, high_ref in J. }
  assert (negb ((K=?8) && (isp u || (9<?basic l j) || is5 l))=true) as A8.
  { apply Bool.negb_true_iff,Bool.not_true_is_false.
    rewrite Bool.andb_true_iff, !Bool.orb_true_iff, Nat.eqb_eq, isp_ref, Nat.ltb_lt, at5_ref.
    intros [I J]. specialize (A I). intuition congruence || lia. }
  assert (negb ((K=?16) && (highb l || (isp u && is8 l)))=true) as B16.
  { apply Bool.negb_true_iff,Bool.not_true_is_false.
    rewrite Bool.andb_true_iff,Bool.orb_true_iff,Bool.andb_true_iff,Nat.eqb_eq,high_ref,isp_ref,at8_ref.
    intros [I J]. specialize (B I). tauto. }
  unfold possible,low,bonus. rewrite A8,B16.
  destruct (light l j K) eqn:T.
  - unfold light in T. rewrite Bool.andb_true_iff,!Nat.leb_le in T.
    destruct (L (proj1 T) (proj2 T)) as (F & G & D).
    cbn [andb negb]. split.
    + apply Bool.negb_true_iff,Bool.not_true_is_false.
      rewrite !Bool.andb_true_iff,Nat.eqb_eq,hot_ref,at5_ref. tauto.
    + split;[|exact S]. destruct ((K=?32) && isp u)%bool eqn:J.
      2: { pose proof (Nat.div_mod (2*K*alpha u+2) 3 ltac:(lia)). lia. }
      rewrite Bool.andb_true_iff,Nat.eqb_eq,isp_ref in J. tauto.
  - unfold light in T. rewrite Bool.andb_false_iff,!Nat.leb_gt in T.
    destruct (E T) as (F & G & D).
    assert (negb ((K=?32) && highb l)=true) as R.
    { apply Bool.negb_true_iff,Bool.not_true_is_false.
      rewrite Bool.andb_true_iff,Nat.eqb_eq,high_ref. tauto. }
    rewrite R. destruct (rich l j u K) eqn:J;cbn [andb orb negb].
    + apply rich_ref in J. specialize (D J). rewrite Nat.leb_le. pose proof (Nat.div_mod (27*K) 32 ltac:(lia)). lia.
    + split; [reflexivity|]. split; [|exact S]. pose proof (Nat.div_mod (3*K*alpha u) 4 ltac:(lia)). lia.
Qed.

Lemma legal_bounds l j K : legal l j -> 112*basic l j<=145*K ->
  In l kinds /\ lower l<=j<=upper_index l K.
Proof.
  destruct l as [| |s m|]; try destruct s;
    cbn [basic legal]; intros V U; unfold upper_index; pose proof (Nat.div_mod (145*K) 112 ltac:(lia));
    pose proof (Nat.mod_upper_bound (145*K) 112 ltac:(lia)).
  all: repeat match goal with
    | E : _ \/ _ |- _ => destruct E as [E|E]
    | E : _ /\ _ |- _ => destruct E
    end.
  all: subst; split; [simpl;tauto|cbn [lower highb Nat.leb]; lia].
Qed.

Lemma widths K : dyadic K -> 8<=K -> K<=256 -> In K [8;16;32;64;128;256].
Proof.
  intros [m ->] A B.
  assert (m<9).
  { destruct (Nat.le_gt_cases 9 m) as [l|l];[|lia].
    pose proof (Nat.pow_le_mono_r 2 9 m ltac:(lia) l). change (512<=2^m) in H. lia. }
  do 9 (destruct m; [try solve [cbn in *; intuition lia]|]); lia.
Qed.
Lemma in_range f n : range n f=true -> forall i, i<n -> f i=true.
Proof.
  induction n;[lia|]. cbn [range]. destruct (f n) eqn:H;[|discriminate].
  intros U i J. destruct (Nat.eq_dec i n);[now subst|apply IHn;auto;lia].
Qed.

Lemma increase l j u p K z x w : Served l j u p K z x -> z<=w -> Served l j u p K w x.
Proof.
  intros (d & v & b & a & i & y & t0 & I & N & T) L.
  exists d,v,b,a. exists i,y,t0. split;[exact I|]. split;[exact N|].
  destruct T. constructor;auto.
  eapply Nat.le_trans;[eassumption|]. apply Nat.mul_le_mono_r;lia.
Qed.

Definition Verified (f:Check) := forall a l j u p K z, f a l j u p K z=true ->
  forall v x, level a v -> Port l v j x -> Served l j u p K z x.

Lemma pair_ok f : Verified f -> forall a l j u p K z,
  pair f a l j u p K z=true -> forall v x, level a v -> Port l v j x ->
  forall m, p<=m -> Served l j u m K z x.
Proof.
  intros H a l j u p K z. unfold pair.
  destruct (f a l j u p K z) eqn:I;[|discriminate].
  intros J v x A V m L.
  destruct (mod2 (m-p)) as [n E|n E].
  - replace m with (p+n*2) by lia.
    eapply more_calls; [exact (H _ _ _ _ _ _ _ I v x A V)|]. rewrite Nat.even_mul. now destruct (Nat.even n).
  - replace m with (S p+n*2) by lia.
    eapply more_calls; [exact (H _ _ _ _ _ _ _ J v x A V)|].
    rewrite Nat.even_mul. now destruct (Nat.even n).
Qed.

Lemma trio_ok f : Verified f -> forall l j u p K z d x,
  Limits l j u p K z -> Port l d j x -> trio f l j u K=true ->
  Served l j u p K z x.
Proof.
  intros H l j u p K z d x L X G.
  destruct (eligible _ _ _ _ _ _ L) as (B & I & SB).
  unfold trio in G. rewrite B in G. cbn zeta in G.
  destruct (pair f A0 _ _ _ _ _ _) eqn:F; [|discriminate].
  eapply increase; [|exact SB].
  destruct d as [|[|d]].
  { exact (pair_ok _ H _ _ _ _ _ _ _ F _ _ eq_refl X _ I). }
  all: destruct l;try solve [inversion X];destruct (pair f R0 _ _ _ _ _ _) eqn:N;try discriminate;
       first [exact (pair_ok _ H _ _ _ _ _ _ _ N 1 x eq_refl X _ I)
             |exact (pair_ok _ H _ _ _ _ _ _ _ G (S (S d)) x ltac:(cbn;lia) X _ I)].
Qed.

Theorem small_ok f : Verified f -> small f=true ->
  forall l d j x u p K z, K<=256 -> Limits l j u p K z -> Port l d j x ->
  Served l j u p K z x.
Proof.
  intros H T l d j x u p K z B L X.
  destruct (legal_bounds _ _ _ (index_ok _ _ _ _ _ _ L) (index_cap _ _ _ _ _ _ L)) as [V M].
  pose proof (widths _ (width _ _ _ _ _ _ L) (least _ _ _ _ _ _ L) B) as W0.
  unfold small in T. rewrite forallb_forall in T. specialize (T K W0).
  unfold group in T. rewrite forallb_forall in T. specialize (T l V).
  unfold block in T. pose proof (in_range _ _ T (j-lower l) ltac:(lia)) as E. cbn beta zeta in E.
  replace (lower l+(j-lower l)) with j in E by lia.
  eapply trio_ok;[exact H|exact L|exact X|].
  destruct (trio f l j P K) eqn:I; [|discriminate].
  destruct u;auto. exact (False_rect _ (live _ _ _ _ _ _ L eq_refl)).
Qed.

End Range.

Import NArith Helper.
Open Scope list.
Open Scope nat.
Module Import TipCheck.

Local Notation num := (factor radix).
Local Notation deno := (factor output).

Definition allowed b :=
  match b with
  | Put true m => match m with 6|8|10|12|14=>true|_=>false end
  | Put false m => match m with 4|5|6=>true|_=>false end
  | _ => true end.
Definition legalb b i := (allowed b && (lower b<=?i))%bool.
Lemma legalb_ok b i : legalb b i=true -> legal b i.
Proof.
  unfold legalb. rewrite Bool.andb_true_iff,Nat.leb_le.
  destruct b as [| |[] m|];cbn [legal];try solve [intros [_ I];exact I].
  all: do 15 (destruct m as [|m];[cbn [allowed lower highb Nat.leb];intros [E I];first [discriminate|lia]|]).
  all: intros [E _];discriminate.
Qed.

Definition risk u p :=
  match u with P => Nat.even p | Qm => negb (Nat.even p) | _ => true end.
Fixpoint shifted (w:list Letter) (a:bool) :=
  match w with [] => a | (l,_)::v => shifted v (marked l) end.
Fixpoint alignedb w (a:bool) :=
  match w with
  | [] => true
  | (l,i)::v => ((i<?radix l) && (negb a || isT l || negb (Nat.even i)) &&
                       alignedb v (marked l))%bool end.

Lemma admit_risk u p prev : admits (marked prev) (Nat.even p) u ->
  marked prev=true -> risk u p=true.
Proof. intros H E. specialize (H E). destruct u;cbn [risk]; now rewrite ?H. Qed.

Lemma alignedb_ok w : forall a, alignedb w a=true ->
  Forall valid w /\ forall prev, (marked prev=true -> a=true) ->
    clean w (marked prev) (fun _=>True) /\
    (marked (final prev w)=true -> shifted w a=true).
Proof.
  induction w as [|[l i] v IH];intros a E.
  - split;[constructor|]. cbn;auto.
  - cbn [alignedb] in E.
    rewrite !Bool.andb_true_iff,Nat.ltb_lt,!Bool.orb_true_iff,!Bool.negb_true_iff in E.
    destruct E as [[V C] E]. destruct (IH _ E) as [A H].
    split;[constructor;assumption|]. intros h M.
    destruct (H l ltac:(auto)) as [B F]. split;[|exact F]. split; [|exact B].
    intro T. specialize (M T). intuition congruence.
Qed.

Definition charge b i (m:bool) :=
  match b with
  | W => if (m && Nat.even i)%bool then 2*i-13 else 2*(i-13)
  | _ => 2*i end.
Definition fresh_tip b i m := negb (sens b && m && Nat.even i).
Definition checks b last k :=
  ((negb (k=?8) || match last with Digit | Box 0 false => true | _ => false end) &&
   (negb (highb b) || (k=?8)) &&
   (negb (is8 b && (k=?16)) || match last with Digit => true | _ => false end) &&
   (negb (is5 b) || (16<=?k)))%bool.

Lemma shape_ok b w k : checks b (final Relay w) k=true ->
  forall prev, (k=8 -> final prev w=Digit \/ final prev w=Box 0 false) /\
    (high b -> k=8) /\ (b=Put true 8 -> k=16 -> final prev w=Digit) /\
    (b=Put false 5 -> 16<=k).
Proof.
  unfold checks. rewrite !Bool.andb_true_iff, !Bool.orb_true_iff.
  repeat rewrite Bool.negb_true_iff. intros [[[B H] L] F] prev.
  split.
  - intros ->. destruct B as [E|E]; [discriminate|].
    destruct w as [|[l i] w]; [discriminate|]. cbn [final] in *.
    destruct (final l w) as [| | |[|n] []];try discriminate;auto.
  - split.
    + intros J. apply high_ref in J. destruct H as [E|E];[congruence|now apply Nat.eqb_eq].
    + split.
      * intros -> ->. destruct L as [E|E]; [discriminate|].
        destruct w as [|[l i] w];[discriminate|]. cbn [final] in *.
        destruct (final l w);congruence.
      * intros ->. destruct F as [E|E]; [discriminate|now apply Nat.leb_le].
Qed.

Lemma endpoint_ok w b i a r :
  alignedb w a=true -> checks b (final Relay w) (next_width r w)=true ->
  forall prev, (marked prev=true -> a=true) ->
  let m:=shifted w a in endpoint (fresh_tip b i m) w b i (charge b i m) prev r.
Proof.
  intros A C prev H m. destruct (proj2 (alignedb_ok _ _ A) prev H) as [B V].
  split;[exact B|]. intro F. split.
  - intros k E. unfold next_width in C. rewrite E, Nat.div_mul in C by (pose proof (np w);lia).
    destruct (shape_ok _ _ _ C prev) as (L & D & P & Q).
    unfold guard. repeat split; auto.
    intros S T. assert (sens b=true) as U by (destruct b as [| |[] n|];cbn in *;tauto).
    unfold fresh_tip,m in F. rewrite U,(V T) in F. now destruct (Nat.even i).
  - intros -> T E. unfold m,charge. rewrite (V T),E. reflexivity.
Qed.

Fixpoint narrowb (w:list Letter) x y :=
  ((x<=?y) && match w with
     | [] => true
     | (l,_)::v => narrowb v (x*radix l) (y*output l)
     end)%bool.
Lemma narrowb_ok w : forall x y, narrowb w x y=true -> narrow w x y.
Proof.
  induction w as [|[l i] v IH];intros x y E;cbn [narrowb] in E;
    rewrite Bool.andb_true_iff,Nat.leb_le in E;split;[apply E|auto|apply E|apply IH,E].
Qed.

Local Notation nn := N.of_nat.
Definition costs l j u p K z d w t0 :=
  let c:=nn (deno w) in let f:=nn (num w) in
  ((d || (64*f<=? nn K*nn (alpha u)*c)) &&
   (64*nn (structure false w) <=?
       (64*nn (flag u)+nn z+2*nn ((limit d-4)%nat)*nn K*nn (alpha u))*c) &&
   (16*nn (full w)+56*nn t0*f <=?
       (112*(nn p+nn (flag u))+14*nn (alpha u)*nn (basic l j))*c))%N%bool.

Definition check_out l j u p K z (v:Answer) :=
  let w:=words v in let b:=dest v in let i:=idx v in let r:=K*alpha u in
  let m:=shifted w (risk u p) in
  (legalb b i && alignedb w (risk u p) && narrowb w 8 r &&
   checks b (final Relay w) (next_width r w) &&
   costs l j u p K z (fresh_tip b i m) w (charge b i m))%bool.

Definition test : Check := fun a l j u p K z =>
  match solve a l j u p K with
  | None => false
  | Some v => check_out l j u p K z v end.

Lemma check_out_ok l j u p K z v : check_out l j u p K z v=true ->
  exists d t0, Return l j u p K z d (words v) (dest v) (idx v) t0.
Proof.
  destruct v as [w b i]. unfold check_out. cbn [words dest idx].
  rewrite !Bool.andb_true_iff. intros [[[[B A] N] C] E].
  set (m:=shifted w (risk u p)) in *.
  exists (fresh_tip b i m),(charge b i m).
  unfold costs in E. rewrite !Bool.andb_true_iff,Bool.orb_true_iff,!N.leb_le in E.
  destruct E as [[F G] H].
  constructor.
  - apply (proj1 (alignedb_ok _ _ A)).
  - apply narrowb_ok,N.
  - intro D. destruct F;[congruence|lia].
  - lia.
  - lia.
  - apply legalb_ok,B.
  - destruct b; cbn [charge basic];try lia. destruct (_ && _)%bool;lia.
  - intros prev I. exact (endpoint_ok _ _ _ _ _ A C _ (admit_risk _ _ _ I)).
Qed.

Theorem test_ok : Verified test.
Proof.
  intros a l j u p K z H v x A V. unfold test in H.
  destruct (solve a l j u p K) as [b|] eqn:E;[|discriminate].
  exact (solve_ok _ _ _ _ _ _ _ _ _ _ E A V (check_out_ok _ _ _ _ _ _ _ H)).
Qed.

End TipCheck.

Module Import Finite.

(* The kernel checks both minimal parities on each admissible input.
   No generated tapes or transition traces. *)
Lemma checked : Range.small test=true.
Proof. vm_check_eq. Qed.

Theorem finite l d j x u p K z :
  K<=256 -> Limits l j u p K z -> Port l d j x -> Served l j u p K z x.
Proof. exact (small_ok _ test_ok checked _ _ _ _ _ _ _ _). Qed.

Theorem remaining :
  (forall l d j x u p K z, 512<=K -> Limits l j u p K z -> Port l d j x ->
    Served l j u p K z x) -> ~halts tm c0.
Proof.
  intro H. apply local_reduction. intros l d j x u p K z L X.
  destruct (Nat.le_gt_cases K 256) as [V|V]; [eapply finite;eauto|].
  apply H with (d:=d);[|exact L|exact X].
  destruct (width _ _ _ _ _ _ L) as [m E]. subst K.
  assert (B:9<=m).
  { destruct (Nat.le_gt_cases m 8) as [A|A];[|lia].
    pose proof (Nat.pow_le_mono_r 2 m 8 ltac:(lia) A). change (2^m<=256) in H0. lia. }
  exact (Nat.pow_le_mono_r 2 9 m ltac:(lia) B).
Qed.

End Finite.

Module Import Trail.

(* The P0 and Q1 loops are the same binary transducer after changing
   offsets: (n-4,p+1) or (n+1,p+2). *)
Definition skip (s:bool) := if s then 1 else 2.
Definition debt (s:bool) := if s then 3 else 10.
Definition floor (s:bool) := if s then 5 else 3.
Definition prior (s:bool) n := if s then n*2-4 else 1+n*2.

Inductive Line (s:bool) : nat -> nat -> nat -> Prop :=
| none n : Line s n n 1
| extend n m h : floor s<=n -> Line s n m h -> Line s (prior s n) m (2*h).

Lemma size s n m h : Line s n m h -> floor s<=n ->
  floor s<=m /\ 1<=h /\ dyadic h /\
  (1<h -> if s then Nat.even n=true else Nat.even n=false) /\
  (if s then n-4=h*(m-4) else n+1=h*(m+1)).
Proof.
  induction 1;intro L.
  - split; [exact L|]. split; [lia|]. split; [exists 0; reflexivity|]. destruct s;lia.
  - destruct (IHLine H) as (M & A & [i ->] & _ & B).
    split; [exact M|]. split; [lia|]. split; [exists (S i);reflexivity|].
    destruct s;cbn [floor prior] in *; split;try lia.
    + intro. rewrite Nat.even_sub,Nat.even_mul by lia. now destruct (Nat.even n).
    + intro. rewrite Nat.even_add,Nat.even_mul. now destruct (Nat.even n).
Qed.

Lemma one s d n x k : floor s<=n -> Num d (prior s n) x ->
  exists y, Num d n y /\ forall z, run (k/2) (mask2 s *> y) z ->
    run (skip s+k) (mask2 s *> x) (dig (k mod 2) *> z).
Proof.
  destruct s; cbn [prior floor]; intros L X.
  - replace (n*2-4) with ((n-2)*2) in X by lia.
    destruct (even_tail d (n-2) _ ltac:(lia) X) as (w & -> & N).
    destruct (num_add _ _ _ 2 N) as (y & I & Y).
    replace (2+(n-2)) with n in Y by lia.
    exists y. split; [exact Y|]. intros. eapply P0;eauto.
  - destruct (odd_tail _ _ _ L X) as (w & -> & N).
    exists w. split;[exact N|]. intros. now apply Q1.
Qed.

Inductive Chain : list Letter -> nat -> Prop :=
| nilD : Chain [] 1
| moreD i w h : i<2 -> Chain w h -> Chain ((Digit,i)::w) (2*h).

Record Travel s d p x m h y w v : Prop := {
  result_num : Num d m y;
  digits : Chain w h;
  count : h*(v+skip s)<=p+skip s<h*(v+skip s+1);
  price : full w+h*(7*v+debt s)=7*p+debt s;
  phases : forall a, admits a (Nat.even p) (active s) ->
      clean w a (fun b => admits b (Nat.even v) (active s));
  perform : forall z, run v (mask2 s *> y) z ->
      run p (mask2 s *> x) (tape_of w z)
}.

Lemma metrics w h : Chain w h ->
  Forall valid w /\ factor radix w=h /\ factor output w=1 /\
  (forall a, structure a w+1=h) /\
  (forall prev, (h=1 /\ final prev w=prev) \/ (2<=h /\ final prev w=Digit)) /\
  forall x y, x*h<=y -> narrow w x y.
Proof.
  induction 1.
  - split;[constructor|]. split;[reflexivity|]. split;[reflexivity|].
    split; [reflexivity|]. split; [intro;left;auto|]. intros x y E. split;[lia|auto].
  - destruct IHChain as (V & R & O & T & B & N).
    split;[constructor;assumption|]. cbn [factor radix output].
    rewrite R,O. split;[reflexivity|]. split;[reflexivity|]. split.
    + intros a. cbn [structure unitZ output radix isT]. rewrite O.
      specialize (T false). lia.
    + assert (1<=h /\ final Digit w=Digit) as [U F] by (specialize (B Digit);intuition lia).
      split;[intro;right;split;[lia|exact F]|].
      intros x y E;split;[nia|];apply N;cbn [output radix];lia.
Qed.

Lemma phase_bit s p a : admits a (Nat.even (skip s+p)) (active s) ->
  a=true -> Nat.even (p mod 2)=false.
Proof.
  intros E A. specialize (E A). rewrite Nat.even_add in E.
  destruct (even_rem p Digit) as [U|U];[discriminate|].
  change (Nat.even (p mod 2)=Nat.even p) in U. rewrite U.
  destruct s,(Nat.even p);auto;discriminate.
Qed.

Theorem travel s n m h : Line s n m h ->
  forall d x p, Num d n x -> h*skip s<=p+skip s ->
    exists y w v, Travel s d p x m h y w v.
Proof.
  induction 1 as [n|n m h L U IH];intros d x p X T.
  - exists x,(@nil Letter),p. constructor;[exact X|constructor|lia|cbn [full];lia| |].
    + intros a A. exact A.
    + auto.
  - destruct (size _ _ _ _ U L) as (_ & H & _).
    assert (skip s<=p) by (destruct s;cbn [skip] in *;lia).
    assert (exists k,p=skip s+k) as [k ->] by (exists (p-skip s);lia).
    destruct (one _ _ _ _ k L X) as (z & V & G).
    destruct (IH d z (k/2) V ltac:(lia)) as (y & w & v & [Y D C F A I]).
    exists y,((Digit,k mod 2)::w),v. constructor.
    + exact Y.
    + apply moreD;[lia|exact D].
    + lia.
    + destruct (metrics _ _ D) as (_ & _ & O & _).
      cbn [full tax output radix]. rewrite O.
      destruct s;cbn [skip debt] in *;lia.
    + intros a B. split;[intro;right;eapply phase_bit;eauto|].
      apply A. intro J. discriminate.
    + intros. apply G,I;assumption.
Qed.

Lemma Q_stop n : 3<=n -> exists m h, Line false n m h /\
  (m<=5 \/ Nat.even m=true).
Proof.
  induction n as [n IH] using lt_wf_ind. intro L.
  destruct (Nat.le_gt_cases n 5); [exists n,1;split;[constructor|auto]|].
  destruct (mod2 n) as [a ->|a ->].
  - eexists. exists 1. split; [constructor|].
    right. rewrite Nat.even_mul. now destruct (Nat.even a).
  - destruct (IH a ltac:(lia) ltac:(lia)) as (m & h & D & E).
    exists m,(2*h). split; [exact (extend false a _ _ ltac:(cbn;lia) D)|exact E].
Qed.

Lemma between r k : dyadic r -> 2^k<r -> 2^(1+k)<=r.
Proof.
  intros [n ->] L. apply Nat.pow_le_mono_r;[lia|].
  destruct (Nat.le_gt_cases n k);[|lia]. pose proof (Nat.pow_le_mono_r 2 n k ltac:(lia) H). lia.
Qed.

Definition Pcut n r :=
  8<=r /\ (r=8 -> 7<=n) /\
  (Nat.even n=true -> r=8 \/ (r=16 /\ n<=8)).

Lemma P_stop n k : 5<=n -> dyadic k -> 8<=k -> (k=8 -> 7<=n) ->
  exists m h r, Line true n m h /\ k=h*r /\ dyadic r /\ Pcut m r.
Proof.
  intros L [i ->]. revert n L. induction i as [|i IH];intros n L K F; [cbn in K;lia|].
  rewrite Nat.pow_succ_r' in K,F|-*.
  destruct (mod2 n) as [a E|a E].
  - destruct (Nat.le_gt_cases (2^i) 4) as [A|A].
    { exists n,1,(2*2^i). split;[constructor|]. split;[lia|]. split;[exists (S i);reflexivity|].
      unfold Pcut. intuition lia. }
    assert (8<=2^i) as B by (apply (between _ 2);[exists i;reflexivity|exact A]).
    destruct (Nat.eq_dec (2^i) 8);[destruct (Nat.le_gt_cases n 8)|].
    { exists n,1,(2*2^i). split;[constructor|]. split;[lia|]. split;[exists (S i);reflexivity|].
      unfold Pcut. intuition lia. }
    all: destruct (IH (a+2) ltac:(lia) B ltac:(lia)) as (m & h & r & T & U & M & C);
      exists m,(2*h),r; split;
      [replace n with (prior true (a+2)) by (cbn [prior];lia);
       exact (extend true (a+2) _ _ ltac:(cbn;lia) T)|split;[lia|auto]].
  - exists n,1,(2*2^i). split;[constructor|]. split;[lia|]. split;[exists (S i);reflexivity|].
    unfold Pcut. split;[exact K|]. split;[exact F|].
    rewrite E,Nat.even_add,Nat.even_mul. destruct (Nat.even a);discriminate.
Qed.

(* Inverse widths k before and r after a run. The last clause isolates
   the one tight exit into Q5; the direct Q entrance has k>=256. *)
Definition Qstart n p k :=
  dyadic k /\ 16<=k /\ 6*(n+1)<2*k+15 /\ 9*k<16*(p+5) /\
  (k<64 -> 3*k=8*(n+1) -> 3*k<=4*(p+3)).

Lemma divide_width k h : dyadic k -> dyadic h -> h<=k ->
  exists r, k=h*r /\ dyadic r.
Proof.
  intros [i ->] [j ->] E. assert (j<=i).
  { destruct (Nat.le_gt_cases j i);[lia|].
    pose proof (Nat.pow_lt_mono_r 2 i j ltac:(lia) H). lia. }
  exists (2^(i-j)). split;[rewrite <- Nat.pow_add_r;f_equal;lia|exists (i-j);reflexivity].
Qed.

Lemma Q_sizes n p k m h : Qstart n p k -> 3<=n -> Line false n m h ->
  exists r, k=h*r /\ dyadic r /\ 16<=r /\ (r=16 -> 6<=m -> h=1 /\ m=6).
Proof.
  intros (D & A & B & _) N L.
  destruct (size _ _ _ _ L N) as (M & H & E & _ & U).
  change (3<=m) in M. change (n+1=h*(m+1)) in U.
  destruct (divide_width _ _ D E ltac:(nia)) as (r & R & F).
  exists r. split;[exact R|]. split;[exact F|]. split.
  - apply (between _ 3 F). change (8<r). nia.
  - intros -> V. nia.
Qed.

Lemma Q_budget n p k m h r v :
  Qstart n p k -> n+1=h*(m+1) -> k=h*r -> 1<=h -> dyadic r -> 16<=r ->
  p+2<h*(v+3) -> 3<=v /\ (m=5 -> 9<=v).
Proof.
  intros (_ & _ & B & C & F) U R H D L V. split;[nia|].
  intros ->. destruct (Nat.eq_dec r 16) as [->|J].
  - specialize (F ltac:(nia) ltac:(nia)). nia.
  - assert (32<=r) by (apply (between _ 4 D);change (16<r);lia). nia.
Qed.

Theorem Q_run n p k d x : 3<=n -> Qstart n p k -> Num d n x ->
  exists m h r y w v, Line false n m h /\ k=h*r /\ dyadic r /\ 16<=r /\
    (r=16 -> 6<=m -> h=1 /\ m=6) /\ (m<=5 \/ Nat.even m=true) /\
    3<=v /\ (m=5 -> 9<=v) /\ Travel false d p x m h y w v.
Proof.
  intros N Q X. destruct (Q_stop _ N) as (m & h & L & E).
  destruct (Q_sizes _ _ _ _ _ Q N L) as (r & R & D & A & F).
  destruct (size _ _ _ _ L N) as (_ & H & _ & _ & U).
  assert (h*2<=p+2) by (destruct Q as (_ & _ & _ & C & _); nia).
  destruct (travel _ _ _ _ L _ _ _ X H0) as (y & w & v & T).
  destruct (count _ _ _ _ _ _ _ _ _ T) as [_ V]. cbn [skip] in V.
  replace (v+2+1) with (v+3) in V by lia.
  destruct (Q_budget n p k m h r v Q U R H D A V) as [B G].
  exists m,h,r,y,w,v. repeat (split;[assumption|]). exact T.
Qed.

Definition Pstart n p k :=
  dyadic k /\ 64<=k /\ 3*(n-4)<4*k /\ 9*k<16*p /\
  (Nat.even n=true -> 3*k<=4*(n-4) -> 3*k<=4*(p+1)).

Lemma P_budget n p k m h r v :
  Pstart n p k -> 5<=m -> 1<=h -> (1<h -> Nat.even n=true) ->
  n-4=h*(m-4) -> k=h*r -> Pcut m r -> dyadic r -> p+1<h*(v+2) ->
  3<=v /\ (10<=m -> 5<=v) /\ (r=8 -> m<=14) /\
  (7<=m -> m mod 2=1 -> Qstart (m/2) (2*v-1) (2*r)).
Proof.
  intros (_ & K & B & A & C) M H E U R (G & J & F) D V.
  assert (9*r<16*(v+2)) as L.
  { apply (proj2 (Nat.mul_lt_mono_pos_l h _ _ H)). lia. }
  assert (3*(m-4)<4*r) as T.
  { apply (proj2 (Nat.mul_lt_mono_pos_l h _ _ H)). lia. }
  assert (r<64 -> 3*r<=4*(m-4) -> 3*r<=4*(v+1)) as Z.
  { intros O I. assert (1<h) as W.
    { destruct (Nat.eq_dec h 1);[subst h;lia|lia]. }
    apply (Nat.mul_le_mono_l _ _ h) in I. specialize (C (E W) ltac:(lia)).
    destruct D as [[|[|a]] Y]; [cbn in Y;lia|cbn in Y;lia|].
    rewrite !Nat.pow_succ_r' in Y.
    assert (3*2^a<v+2) as T0.
    { apply (proj2 (Nat.mul_lt_mono_pos_l h _ _ H)).
      apply (f_equal (Nat.mul h)) in Y. lia. }
    lia. }
  assert (3<=v) as Y by lia.
  split;[exact Y|]. split.
  - intro N. destruct (Nat.eq_dec r 8) as [->|W].
    + specialize (Z ltac:(lia) ltac:(lia)). lia.
    + assert (16<=r) by (apply (between _ 3 D);change (8<r);lia). lia.
  - split;[lia|]. intros W O. unfold Qstart.
    split; [destruct D as [b ->];exists (S b);reflexivity|].
    split;[lia|]. split;[lia|]. split;[lia|].
    intros. specialize (Z ltac:(lia) ltac:(lia)). lia.
Qed.

Theorem P_run n p k d x : 5<=n -> Pstart n p k -> Num d n x ->
  exists m h r y w v, Line true n m h /\ k=h*r /\ dyadic r /\ Pcut m r /\
    3<=v /\ (10<=m -> 5<=v) /\ (r=8 -> m<=14) /\
    (7<=m -> m mod 2=1 -> Qstart (m/2) (2*v-1) (2*r)) /\
    Travel true d p x m h y w v.
Proof.
  intros N S0p X. pose proof S0p as (D & K & B & A & C).
  destruct (P_stop _ _ N D ltac:(lia) ltac:(lia)) as (m & h & r & L & R & F & U).
  destruct (size _ _ _ _ L N) as (M & H & _ & E & O).
  assert (h*1<=p+1) by (destruct U as [G _];nia).
  destruct (travel _ _ _ _ L _ _ _ X H0) as (y & w & v & T).
  destruct (count _ _ _ _ _ _ _ _ _ T) as [_ V]. cbn [skip] in V.
  replace (v+1+1) with (v+2) in V by lia.
  destruct (P_budget _ _ _ _ _ _ _ S0p M H E O R U F V) as (Y & Z & J & G).
  exists m,h,r,y,w,v. repeat (split;[assumption|]). exact T.
Qed.

End Trail.

Module Import Pure.
Local Notation num := (factor radix).
Local Notation deno := (factor output).

(* A non-copied output, from a cut of inverse weight k. *)
Record Ended prev k w b i t0 : Prop := {
  regular : Forall valid w;
  space : narrow w 8 k;
  tip : endpoint true w b i t0 prev k;
  index : legal b i;
  bill : 2*basic b i<=t0
}.

Lemma append_end prev k w r z b i t0 :
  Forall valid w -> narrow w 8 k -> clean w (marked prev) (fun _=>True) ->
  k*deno w=r*num w -> Ended (final prev w) r z b i t0 ->
  Ended prev k (w++z) b i t0.
Proof.
  intros V N C R [A D [B E] L T]. constructor;auto.
  - apply Forall_app;auto.
  - apply cat_narrow;[exact N|]. rewrite R.
    eapply shrink;[exact D|pose proof (first_cut _ _ _ D);lia|lia].
  - split;[now apply clean_join|]. intro U. rewrite final_cat.
    destruct (E U) as [F G]. split;[|exact G].
    intros j J. apply F. rewrite !cat_factor in J.
    apply (Nat.mul_cancel_r _ _ (num w) ltac:(pose proof (np w);lia)).
    apply (f_equal (Nat.mul (deno z))) in R. lia.
Qed.

Definition qprice n p := 112*(p+1)+56*(n-13).
Definition value w t0 := 16*full w+56*t0*num w.

Definition ExitQ prev r m v x :=
  exists w b i t0 d y, insQ v x (tape_of w y) /\ Port b d i y /\
    Ended prev r w b i t0 /\
    value w t0<=qprice m v*deno w /\
    structure (isT prev) w<=2*deno w /\
    (r=16 \/ isT prev=true -> structure (isT prev) w=0).

Lemma bare_Q prev r m v x b d i y :
  16<=r -> 3<=v -> (marked prev=true -> Nat.even v=false) ->
  (b=W /\ (i=v+4 \/ i=v+14) \/ (b=Put false 4 \/ b=Put false 5 \/ b=Put false 6) /\
    i=v /\ (b=Put false 5 -> 9<=v)) ->
  insQ v x y -> Port b d i y -> ExitQ prev r m v x.
Proof.
  intros A V E H I J. exists (@nil Letter),b,i,(2*v+2),d,y.
  split;[exact I|]. split;[exact J|].
  split;[|unfold value,qprice;cbn [structure factor full];lia].
  constructor.
  - constructor.
  - split;auto;lia.
  - split;[exact Logic.I|]. intro. split.
    + intros k K. cbn [factor] in K. unfold guard.
      destruct H as [[-> _]|[[->|[->| ->]] [-> _]]];cbn [sensitive high];intuition discriminate || lia.
    + intros -> M O. specialize (E M).
      destruct H as [[_ [->| ->]]|[[T|[T|T]] _]];try discriminate;
        rewrite Nat.even_add,E in O;discriminate.
  - destruct H as [[-> O]|[[->|[->| ->]] [-> T]]];cbn [legal];try specialize (T eq_refl);lia.
  - destruct H as [[-> O]|[_ [-> T]]];[cbn [basic];lia|destruct b;cbn [basic];lia].
Qed.

Lemma write_N prev r m v d x : 32<=r -> 6<=m -> 3<=v ->
  (marked prev=true -> Nat.even v=false) -> Nat.even m=true ->
  Num d m x -> ExitQ prev r m v x.
Proof.
  intros A M V E B X.
  apply Nat.even_spec in B. destruct B as [j ->].
  replace (2*j) with (j*2) in X by lia.
  destruct (Q_even d j v x ltac:(lia) X) as (y & I & Y).
  exists [(Relay,v mod 2)],W,(v/2*2+j),(2*(v/2*2+j)-13),d,y.
  split;[exact I|]. split;[exact (Root _ _ _ Y)|]. split.
  - constructor.
    + constructor;[unfold valid;cbn [fst snd radix];lia|constructor].
    + cbn [narrow radix output]. intuition lia.
    + split.
      * split;[|exact Logic.I]. intro H. right.
        destruct (even_rem v Digit) as [U|U];[discriminate|]. exact (eq_trans U (E H)).
      * intro. split; [|lia]. intros k K.
        unfold guard. cbn [final high sensitive factor radix output] in *. intuition discriminate || lia.
    + cbn [legal];lia.
    + cbn [basic];lia.
  - unfold value,qprice. cbn [full factor tax structure radix output unitZ].
    destruct (isT prev);lia.
Qed.

Lemma end_Q prev r m v d x : dyadic r -> 16<=r -> (r=16 -> 6<=m -> m=6) ->
  3<=m -> (m<=5 \/ Nat.even m=true) -> 3<=v -> (m=5 -> 9<=v) ->
  (marked prev=true -> Nat.even v=false) ->
  Num d m x -> ExitQ prev r m v x.
Proof.
  intros D R J M B V F E X.
  destruct (Nat.eq_dec m 3) as [->|L].
  { apply below6 in X. change (x=last3 d) in X. subst x.
    destruct d.
    - destruct (num_add _ _ _ v NA4) as (y & I & Y).
      eapply bare_Q with (b:=W) (i:=v+4); [exact R|exact V|exact E|auto|exact I|exact (Root _ _ _ Y)].
    - replace v with (2+(v-2)) in * by lia.
      destruct (Q_R3 d (v-2)) as (y & I & Y).
      eapply bare_Q with (b:=W) (i:=2+(v-2)+14); [exact R|exact V|exact E|auto|exact I|exact (Root _ _ _ Y)]. }
  assert ((r=16 \/ m<=5) \/ (16<r /\ 6<=m)) as [G|G] by lia.
  2: { eapply write_N;[apply (between r 4 D);change (16<r);lia|lia|exact V|exact E|intuition lia|exact X]. }
  assert (m=4 \/ m=5 \/ m=6) as U by lia;
    destruct (returns _ (Qnum _ _ _ X) v) as (y & I);
    eapply bare_Q with (b:=Put false m) (i:=v); [exact R|exact V|exact E| |exact I|exact (Push false _ _ _ _ _ X I)];
    right; destruct U as [->|[->| ->]];intuition discriminate || lia.
Qed.

Lemma qcost n m p v h w ws t0 :
  1<=h -> n+1=h*(m+1) -> factor radix w=h -> deno w=1 ->
  full w+h*(7*v+10)=7*p+10 ->
  value ws t0<=qprice m v*deno ws ->
  value (w++ws) t0<=qprice n p*deno w*deno ws.
Proof.
  intros A B R D F Z. rewrite D.
  assert (h*(m-13)<=n-13) by nia.
  unfold value,qprice in *. rewrite cat_full,cat_factor,R.
  apply (Nat.mul_le_mono_l _ _ h) in Z.
  apply (Nat.mul_le_mono_r _ _ (deno ws)) in H.
  apply (f_equal (Nat.mul (deno ws))) in F.
  pose proof (Nat.mul_le_mono_r _ _ (deno ws) A).
  lia.
Qed.

Definition Qstruct a k w :=
  let z:=structure (isT a) w in
  32*z<=3*k*deno w /\ (k=16 -> z=0) /\
  (isT a=true -> 32<=k -> 64*(z+2*deno w)<=7*k*deno w).

Lemma qstructure a w ws h k r :
  Chain w h -> k=h*r -> dyadic r -> 16<=r ->
  structure (isT (final a w)) ws<=2*deno ws ->
  (r=16 \/ isT (final a w)=true -> structure (isT (final a w)) ws=0) ->
  Qstruct a k (w++ws).
Proof.
  intros D -> U R L H. destruct (metrics _ _ D) as (_ & X & Y & Z & F & _).
  unfold Qstruct. rewrite cat_factor,cat_structure,X,Y. cbn zeta.
  specialize (Z (isT a)).
  assert (1<=h) by lia.
  apply (f_equal (Nat.mul (deno ws))) in Z.
  destruct (Nat.eq_dec r 16) as [->|A].
  - specialize (H (or_introl eq_refl)). rewrite H. split;[lia|]. split.
    + intro. replace h with 1 in * by lia. lia.
    + intros _ T. assert (2<=h) by lia.
      apply (Nat.mul_le_mono_r _ _ (deno ws)) in H1. lia.
  - assert (32<=r) as B by (apply (between r 4 U);change (16<r);lia).
    assert (32<=h*r) by nia.
    apply (Nat.mul_le_mono_l _ _ h) in L,B.
    apply (Nat.mul_le_mono_r _ _ (deno ws)) in B,H0.
    split;[lia|]. split;[lia|]. intros T _.
    destruct (F a) as [[I J]|[W _]].
    + specialize (H ltac:(right;now rewrite J)). rewrite H. lia.
    + apply (Nat.mul_le_mono_r _ _ (deno ws)) in W. lia.
Qed.

Definition Output u p prev k x budget (fee:list Letter->Prop) :=
  exists w b i t0 e y, run p (mask u *> x) (tape_of w y) /\ Port b e i y /\
    Ended prev k w b i t0 /\ value w t0<=budget*deno w /\ fee w.

Theorem pure_Q prev n p k d x :
  3<=n -> Qstart n p k -> Num d n x -> admits (marked prev) (Nat.even p) Qm ->
  Output Qm p prev k x (qprice n p) (Qstruct prev k).
Proof.
  intros N Q X A.
  destruct (Q_run _ _ _ _ _ N Q X) as
      (m & h & r & y & w & v & L & R & D & U & J & B & V & H & [Y C _ F P I]).
  destruct (size _ _ _ _ L N) as (M & Z & _ & _ & G).
  destruct (metrics _ _ C) as (Ok & W & O & _ & _ & Cut).
  specialize (P _ A).
  destruct (end_Q (final prev w) r m v d y D U ltac:(intros;apply J;auto) M B V H
    (clean_last _ _ prev P) Y) as (ws & b & i & t0 & e & j & S0q & T & E & K & S & J0).
  exists (w++ws),b,i,t0,e,j.
  split;[rewrite tape_cat;exact (I _ S0q)|]. split;[exact T|]. split.
  - eapply append_end with (r:=r);[exact Ok|apply Cut;nia| |rewrite W,O;lia|exact E].
    eapply clean_impl;[exact P|auto].
  - split.
    + rewrite cat_factor,Nat.mul_assoc. exact (qcost n m p v h w ws t0 Z G W O F K).
    + exact (qstructure prev w ws h k r C R D U S J0).
Qed.

Definition pprice n p := 112*p+14*(n-27).
Definition Pexit a r w :=
  let z:=structure (isT a) w in
  (r=8 -> z=0) /\ (16<=r -> 64*(z+deno w)<=7*r*deno w).

Lemma P_empty prev r w : 8<=r -> structure (isT prev) w=0 -> Pexit prev r w.
Proof.
  intros R E. unfold Pexit. rewrite E. split; auto.
  intro H. apply (Nat.mul_le_mono_r _ _ (deno w)) in H. lia.
Qed.

Lemma P4 prev n p k d x : n=4 -> 64<=k -> 9*k<16*p -> Num d n x ->
  Output P p prev k x (pprice n p) (Pexit prev k).
Proof.
  intros -> K A X. apply below6 in X. change (x=last4 d) in X. subst.
  destruct (W4 d p) as (y & I & V).
  exists (@nil Letter),W,(p+1),(2*p),(S d),y.
  split;[exact I|]. split;[now apply Root|]. split.
  - constructor.
    + constructor.
    + split;[lia|auto].
    + split;[exact Logic.I|]. intro. split;[|lia].
      intros j J. unfold guard;cbn [high sensitive factor] in *. intuition discriminate || lia.
    + cbn [legal];lia.
    + cbn [basic];lia.
  - split;[unfold value,pprice;cbn [factor full];lia|apply P_empty;[lia|reflexivity]].
Qed.

Lemma even_P prev r m v d x :
  prev=Digit -> Pcut m r -> (r=8 -> m<=14) ->
  5<=m -> Nat.even m=true -> 3<=v -> (10<=m -> 5<=v) -> Num d m x ->
  Output P v prev r x (pprice m v) (Pexit prev r).
Proof.
  intros -> [R [T C]] L M B V H X.
  destruct (returns _ (Pnum _ _ _ X) v) as (y & I).
  exists (@nil Letter),(Put true m),v,(2*v),d,y.
  split;[exact I|]. split;[exact (Push true _ _ _ _ _ X I)|].
  specialize (C B). apply Nat.even_spec in B. destruct B as [j ->].
  split.
  - constructor.
    + constructor.
    + split;[lia|auto].
    + split;[exact Logic.I|]. intro. split; [|discriminate].
      intros h0 E. unfold guard. cbn [high sensitive final factor marked slot negb] in *.
      intuition discriminate || lia.
    + cbn [legal];lia.
    + cbn [basic];lia.
  - split;[unfold value,pprice;cbn [factor full];lia|apply P_empty;[lia|reflexivity]].
Qed.

Lemma S_end d j x : run (2+j) (seedS d) x ->
  Port Oth d (2+j) x \/ Port (Put false 6) d j x.
Proof.
  destruct d; [intro;left;now apply Offset|].
  rewrite lpow_add. intro J. destruct (sideRLs_split J) as (z & A & B).
  rewrite (unique_run _ _ _ _ A (S_Q6 d)) in B.
  right. exact (Push false _ _ _ _ _ (NE _ _ _ (last3_num (S d))) B).
Qed.

Lemma five_P prev r v d x : 8<=r -> 3<=v -> Num d 5 x ->
  Output P v prev r x (pprice 5 v) (Pexit prev r).
Proof.
  intros R V X. apply below6 in X. change (x=last5 d) in X. subst.
  destruct v as [|[|[|v]]];try lia.
  destruct (returns _ (Service.base_ready d) (1+(2+v)*2)) as (y & I).
  pose proof (P5 _ _ _ I) as F.
  replace (1+(2+v)*2) with (2+(3+v*2)) in I by lia.
  destruct (S_end _ _ _ I) as [T|T].
  1: exists [(Twice,0)],Oth,(2+(3+v*2)),(2*(2+(3+v*2))),d,y.
  2: exists [(Twice,0)],(Put false 6),(3+v*2),(2*(3+v*2)),d,y.
  all: split;[exact F|];split;[exact T|];split.
  all: try solve [split;[unfold value,pprice;cbn [factor full tax radix output];lia|
     apply P_empty;[lia|reflexivity]]].
  all: constructor;try solve [constructor;[exact Nat.lt_0_1|constructor]|cbn [narrow output radix legal basic];intuition lia].
  all: split;[split;[intro;left;reflexivity|exact Logic.I]|intro; split;[|discriminate]].
  all: intros j J; unfold guard;cbn [high sensitive final factor output radix] in *;
    rewrite !Nat.even_add,Nat.even_mul; destruct (Nat.even v); intuition discriminate || lia.
Qed.

Lemma odd_P prev r n v d x : 8<=r -> 3<=v -> 3<=n ->
  Qstart n (2*v-1) (2*r) -> Num d (1+n*2) x ->
  Output P v prev r x (pprice (1+n*2) v) (Pexit prev r).
Proof.
  intros R V N Q X.
  destruct (odd_tail _ _ _ N X) as (y & -> & Y).
  assert (A:admits (marked Twice) (Nat.even (2*v-1)) Qm).
  { intros _. rewrite Nat.even_sub,Nat.even_mul by lia. reflexivity. }
  destruct (pure_Q Twice _ _ _ _ _ N Q Y A) as (w & b & i & t0 & e & z & I & J & E & B & F).
  exists ((Twice,0)::w),b,i,t0,e,z. split.
  - destruct v;[lia|]. replace (2*S v-1) with (1+v*2) in I by lia. exact (P1 v _ _ I).
  - split;[exact J|]. split.
    + change (Ended prev r ([(Twice,0)]++w) b i t0).
      eapply append_end with (r:=2*r);[| | | |exact E].
      * constructor;[exact Nat.lt_0_1|constructor].
      * cbn [narrow radix output]. intuition lia.
      * split;[intro;left;reflexivity|exact Logic.I].
      * cbn [factor radix output];lia.
    + split.
      * unfold value,pprice. cbn [full factor tax radix output].
        unfold value,qprice in B.
        assert (1+n*2-27=2*(n-13)) as L by lia. rewrite L.
        assert (2*v-1+1=2*v) as H by lia. rewrite H in B. lia.
      * unfold Pexit. cbn [structure factor unitZ radix output].
        destruct F as (_ & Z & S). split.
        -- intro. rewrite (Z ltac:(lia)). lia.
        -- intros G. specialize (S eq_refl ltac:(lia)). lia.
Qed.

Definition Pstruct prev k n w :=
  let z:=structure (isT prev) w+deno w in
  64*z<=7*k*deno w \/
    (64*z<=8*k*deno w /\ Nat.even n=true /\ 3*k<=8*(n-4)).

Lemma pstructure a w ws n m h k r :
  Chain w h -> n-4=h*(m-4) -> k=h*r -> 64<=k -> dyadic r -> Pcut m r ->
  (1<h -> Nat.even n=true) -> Pexit (final a w) r ws ->
  Pstruct a k n (w++ws).
Proof.
  intros D Q R K U (L & M & _) E [A B].
  destruct (metrics _ _ D) as (_ & X & Y & Z & _).
  unfold Pstruct. rewrite cat_factor,cat_structure,X,Y. cbn zeta.
  specialize (Z (isT a)). apply (f_equal (Nat.mul (deno ws))) in Z.
  apply (f_equal (Nat.mul (deno ws))) in R as R'.
  destruct (Nat.eq_dec r 8) as [->|F].
  - right. rewrite (A eq_refl). split;[lia|]. specialize (M eq_refl).
    split;[apply E;lia|]. nia.
  - assert (16<=r) as J by (apply (between r 3 U);change (8<r);lia).
    specialize (B J). apply (Nat.mul_le_mono_l _ _ h) in B. left;lia.
Qed.

Lemma pcost n m p v h w ws t0 :
  1<=h -> n-4=h*(m-4) -> num w=h -> deno w=1 ->
  full w+h*(7*v+3)=7*p+3 ->
  value ws t0<=pprice m v*deno ws ->
  value (w++ws) t0<=pprice n p*deno (w++ws).
Proof.
  intros A B R D F Z.
  assert (h*(m-27)<=n-27) by nia.
  unfold value,pprice in *. rewrite cat_full,!cat_factor,R,D.
  apply (Nat.mul_le_mono_l _ _ h) in Z.
  apply (Nat.mul_le_mono_r _ _ (deno ws)) in H.
  apply (f_equal (Nat.mul (deno ws))) in F.
  pose proof (Nat.mul_le_mono_r _ _ (deno ws) A). lia.
Qed.

Theorem pure_P prev n p k d x :
  4<=n -> Pstart n p k -> Num d n x -> admits (marked prev) (Nat.even p) P ->
  Output P p prev k x (pprice n p) (Pstruct prev k n).
Proof.
  intros N Q X A. pose proof Q as (_ & K & _ & V & _).
  destruct (Nat.eq_dec n 4) as [W4|Ne].
  { destruct (P4 prev _ _ _ _ _ W4 K V X) as (w & b & i & t0 & e & y & I & Y & T & B & [_ J]).
    exists w,b,i,t0,e,y. split;[exact I|]. split;[exact Y|].
    split;[exact T|]. split;[exact B|]. left. apply J;lia. }
  destruct (P_run n p k d x ltac:(lia) Q X) as
    (m & h & r & y & w & v & L & R & D & U & M & T & B & J & [Y C _ F A1 I]).
  destruct (size _ _ _ _ L ltac:(cbn [floor];lia)) as (G & H & _ & E & O).
  change (5<=m) in G. change (n-4=h*(m-4)) in O.
  destruct (metrics _ _ C) as (Ok & W & Den & _ & Last & Cut).
  pose proof (proj1 U) as R0.
  assert (Output P v (final prev w) r y (pprice m v) (Pexit (final prev w) r)) as Z.
  { destruct (mod2 m) as [j ->|j ->].
    - assert (Nat.even (j*2)=true) by (rewrite Nat.even_mul;now destruct (Nat.even j)).
      destruct (Last prev) as [[J0 _]|[_ J0]].
      + destruct (proj2 (proj2 U) H0) as [S0'|[S0' _]]; nia.
      + exact (even_P _ _ _ _ _ _ J0 U B G H0 M T Y).
    - destruct (Nat.eq_dec j 2) as [->|P2].
      + exact (five_P _ _ _ _ _ R0 M Y).
      + specialize (J ltac:(lia) ltac:(lia)). replace ((1+j*2)/2) with j in J by lia.
        exact (odd_P _ _ j _ _ _ R0 M ltac:(lia) J Y). }
  destruct Z as (ws & b & i & t0 & e & z & Run & Port0 & End0 & Bill & Fee).
  exists (w++ws),b,i,t0,e,z.
  split;[rewrite tape_cat;exact (I _ Run)|]. split;[exact Port0|]. split.
  - eapply append_end with (r:=r);[exact Ok|apply Cut;nia| |rewrite W,Den;lia|exact End0].
    eapply clean_impl;[exact (A1 _ A)|auto].
  - split.
    + exact (pcost n m p v h w ws t0 H O W Den F Bill).
    + exact (pstructure prev w ws n m h k r C O R K D U E Fee).
Qed.

End Pure.

Module Import Bridge.
Local Notation num := (factor radix).
Local Notation deno := (factor output).

(* When the prefix is empty we cannot look at the actual predecessor.
   Relay/Digit model the strongest possible parity constraint without
   assuming a discount on the next letter. *)
Definition worst u p := if risk u p then Relay else Digit.

Lemma predecessor u p : isT (worst u p)=false /\ marked (worst u p)=risk u p.
Proof. unfold worst. destruct (risk u p); split;reflexivity. Qed.

Lemma weaker w b i t0 prev a r :
  16<r -> (marked prev=true -> marked a=true) ->
  endpoint true w b i t0 a r -> endpoint true w b i t0 prev r.
Proof.
  intros R H [C E]. split.
  - destruct w as [|[l j] w]; [exact I|]. split;[intro;apply C;auto|apply C].
  - destruct w as [|[l j] w]; [|exact E].
    cbn [factor final] in *. intros T. destruct (E T) as [F G].
    split;[|auto]. intros k V. destruct (F k V) as (_ & N & _ & Q & M).
    unfold guard. repeat split;auto;lia.
Qed.

Definition allocation l j u p := 112*(p+flag u)+14*alpha u*basic l j.
Definition purse u K z := 64*flag u+z+8*K*alpha u.

Lemma to_return l j u p K z w b i t0 : 16<K*alpha u ->
  Ended (worst u p) (K*alpha u) w b i t0 ->
  value w t0<=allocation l j u p*deno w ->
  64*structure false w<=purse u K z*deno w ->
  Return l j u p K z true w b i t0.
Proof.
  intros R [V S T B I] F J. constructor;auto;try discriminate.
  intros prev A. eapply weaker;[exact R| |exact T].
  rewrite (proj2 (predecessor _ _)). exact (admit_risk _ _ _ A).
Qed.

Definition tight n r := Nat.even n=true /\ 3*r<=8*(n-4).
Definition fitsZ u K z w s n r :=
  let fact:=64*flag u+z in
  match s with
  | P => 64*structure false w<=(fact+K*alpha u)*deno w+64*num w /\
         (tight n r -> 64*structure false w<=fact*deno w+64*num w)
  | Qm => 64*structure false w<=(fact+2*K*alpha u)*deno w
  | Plain => False end.

Definition term_fee a s n r :=
  match s with
  | P => Pstruct a r n
  | Qm => Qstruct a r
  | Plain => fun _=>False end.

Lemma pay_struct u p K z w s n r ws :
  K*alpha u*deno w=r*num w ->
  fitsZ u K z w s n r ->
  term_fee (final (worst u p) w) s n r ws ->
  64*structure false (w++ws)<=purse u K z*deno (w++ws).
Proof.
  intros E L T. rewrite <- (proj1 (predecessor u p)),cat_structure,cat_factor.
  rewrite (proj1 (predecessor u p)). unfold purse.
  apply (f_equal (Nat.mul (deno ws))) in E.
  destruct s;[| |contradiction].
  - destruct L as [A B]. destruct T as [H|[H C]].
    + apply (Nat.mul_le_mono_r _ _ (deno ws)) in A.
      apply (Nat.mul_le_mono_r _ _ (num w)) in H. lia.
    + specialize (B C). apply (Nat.mul_le_mono_r _ _ (deno ws)) in B.
      apply (Nat.mul_le_mono_r _ _ (num w)) in H. lia.
  - destruct T as [H _]. cbn [fitsZ] in L.
    apply (Nat.mul_le_mono_r _ _ (deno ws)) in L.
    apply (Nat.mul_le_mono_r _ _ (num w)) in H. lia.
Qed.

Lemma pay_full w ws t0 b c :
  16*full w+b*num w<=c*deno w -> value ws t0<=b*deno ws ->
  value (w++ws) t0<=c*deno (w++ws).
Proof.
  unfold value. rewrite cat_full,!cat_factor. intros A B.
  apply (Nat.mul_le_mono_r _ _ (deno ws)) in A.
  apply (Nat.mul_le_mono_r _ _ (num w)) in B. lia.
Qed.

Definition entrance s n v r :=
  match s with
  | P => 4<=n /\ Pstart n v r
  | Qm => 3<=n /\ Qstart n v r
  | Plain => False end.
Definition term_price s n v :=
  match s with P => pprice n v | _ => qprice n v end.

Record Prefix l j u p K z w s n v r : Prop := {
  regular_prefix : Forall valid w;
  narrow_prefix : narrow w 8 (K*alpha u);
  clean_prefix : clean w (risk u p) (fun b => admits b (Nat.even v) s);
  local_weight : K*alpha u*deno w=r*num w;
  feeZ : fitsZ u K z w s n r;
  feeE : 16*full w+term_price s n v*num w<=allocation l j u p*deno w;
  shape : entrance s n v r
}.

Lemma finish_at s n v r a d y : entrance s n v r ->
  admits (marked a) (Nat.even v) s -> View W d n y ->
  Output s v a r y (term_price s n v) (term_fee a s n r).
Proof.
  intros E A V. destruct (open_num _ _ _ V) as [Y|(_ & -> & _)].
  - destruct s;[eapply pure_P|eapply pure_Q|contradiction];destruct E;eassumption.
  - destruct s;cbn [entrance] in E;intuition lia.
Qed.

Theorem join l j u p K z w s n v r a x :
  16<K*alpha u -> Prefix l j u p K z w s n v r ->
  reflects u p x (Continue w a W n s v) -> Served l j u p K z x.
Proof.
  intros L [V N C R S B E] (d & y & _ & Y & F).
  rewrite <- (proj2 (predecessor u p)) in C.
  destruct (finish_at s n v r _ _ _ E (clean_last _ _ (worst u p) C) Y)
    as (ws & b & i & t0 & e & t1 & J & P0' & M & D & G).
  exists true,(w++ws),b,e. exists i,t1,t0.
  split;[rewrite tape_cat;exact (F _ J)|]. split;[exact P0'|].
  apply to_return;[exact L| |exact (pay_full _ _ _ _ _ B D)|].
  - eapply append_end;[exact V|exact N| |exact R|exact M].
    eapply clean_impl;[exact C|auto].
  - exact (pay_struct _ _ _ _ _ _ _ _ _ R S G).
Qed.

(* For large widths we stop as soon as the tail is a pure number.
   Never take the special K=8 cut to G here. *)
Definition halt_prefix l j u :=
  match l,u with W,P => 4<=?j | W,Qm => 3<=?j | _,_ => false end.
Definition prefix_add w r :=
  match r with
  | Finish ws b i => Finish (w++ws) b i
  | Continue ws a b i s v => Continue (w++ws) a b i s v
  | Miss => Miss end.
Fixpoint front_steps f a l j u p :=
  match f with
  | 0 => Miss
  | S g =>
    if halt_prefix l j u then Continue [] a l j u p else
    match step_at a l j u p 0 false with
    | Continue w e b i s v => prefix_add w (front_steps g e b i s v)
    | r => r end
  end.

Lemma front_steps_ok f : forall a l j u p, correct a l j u p (front_steps f a l j u p).
Proof.
  induction f; intros a l j u p d x A V;[exact I|].
  cbn [front_steps]. destruct (halt_prefix l j u).
  - exists d,x. auto.
  - pose proof (step_at_ok _ _ _ u p 0 false d x A V) as H.
    destruct (step_at _ _ _ _ _ _ _) as [| |w e b i s v];try exact H.
    destruct H as (k & y & L & Y & F).
    pose proof (IHf _ _ _ s v _ _ L Y) as Z.
    destruct (front_steps _ _ _ _ _ _) as [|ws t1 h0|ws a' t1 h0 u' p'];[exact I| |].
    + destruct Z as (k' & z & U & T).
      exists k',z. split;[rewrite tape_cat;exact (F _ U)|exact T].
    + destruct Z as (k' & z & U & T & J).
      exists k',z. split;[exact U|]. split;[exact T|]. intros t2 G.
      rewrite tape_cat. exact (F _ (J _ G)).
Qed.

Definition certified l j u p K z a :=
  match front_steps 8 a l j u p with
  | Finish w b i => exists d t0, Return l j u p K z d w b i t0
  | Continue w _ W n s v => exists r, Prefix l j u p K z w s n v r
  | _ => False
  end.

Definition tag d := match d with 0 => A0 | 1 => R0 | _ => Deep end.

Theorem by_prefix :
  (forall l j u p K z a, 512<=K -> Limits l j u p K z ->
    (a=A0 \/ (l<>Oth /\ (a=R0 \/ a=Deep))) -> certified l j u p K z a) ->
  ~halts tm c0.
Proof.
  intro H. apply remaining. intros l d j x u p K z B L X.
  assert (level (tag d) d) as A by (destruct d as [|[|d]];cbn;lia).
  specialize (H _ _ _ _ _ _ (tag d) B L).
  assert (tag d=A0 \/ (l<>Oth /\ (tag d=R0 \/ tag d=Deep))) as I.
  { destruct d as [|[|d]];[now left| |];(right;split;[intro;subst;inversion X|cbn;auto]). }
  specialize (H I). unfold certified in H.
  pose proof (front_steps_ok 8 _ _ _ u p d x A (ordinary _ _ _ _ X)) as F.
  destruct (front_steps _ _ _ _ _ _) as [|w b i|w e b n s v];[contradiction| |].
  - destruct H as (f & t0 & R). destruct F as (c & y & J & Y).
    exists f,w,b,c. exists i,y,t0. auto.
  - destruct b;try contradiction. destruct H as [r R].
    exact (join l j u p K z w s n v r e x ltac:(pose proof (ap u);nia) R F).
Qed.

End Bridge.

Module Import Affine.

(* Keep the two independent increments, not just three sampled values.
   Quotients are allowed only if the increments preserve the remainder. *)
Record Lin := line { base0:nat; dx:nat; dy:nat }.
Definition plus f g := line (base0 f+base0 g) (dx f+dx g) (dy f+dy g).
Definition add f n := line (base0 f+n) (dx f) (dy f).
Definition drop f n := line (base0 f-n) (dx f) (dy f).
Definition times f n := line (base0 f*n) (dx f*n) (dy f*n).
Definition divby f n := line (base0 f/n) (dx f/n) (dy f/n).
Definition fixed f := ((dx f=?0) && (dy f=?0))%bool.
Definition same f n := ((dx f mod n=?0) && (dy f mod n=?0))%bool.
Definition val x y f := base0 f+dx f*x+dy f*y.

Section Laws.
Variables x y:nat.
Local Notation V := (val x y).
Lemma base_le f : base0 f<=V f.
Proof. unfold val;lia. Qed.
Lemma constant f : fixed f=true -> V f=base0 f.
Proof. unfold fixed,val. rewrite Bool.andb_true_iff,!Nat.eqb_eq. intros [-> ->]. lia. Qed.
Lemma vplus f g : V (plus f g)=V f+V g.
Proof. unfold val,plus;cbn;lia. Qed.
Lemma vadd f n : V (add f n)=V f+n.
Proof. unfold val,add;cbn;lia. Qed.
Lemma vdrop f n : n<=base0 f -> V (drop f n)=V f-n.
Proof. unfold val,drop;cbn;lia. Qed.
Lemma vtimes f n : V (times f n)=V f*n.
Proof. unfold val,times;cbn;lia. Qed.
Lemma vdiv f n : n<>0 -> same f n=true ->
  V f mod n=base0 f mod n /\ V (divby f n)=V f/n.
Proof.
  unfold same. rewrite Bool.andb_true_iff,!Nat.eqb_eq.
  intros N [H G]. pose proof (Nat.div_mod (dx f) n N) as A.
  pose proof (Nat.div_mod (dy f) n N) as B. rewrite H in A. rewrite G in B.
  set (c:=dx f/n*x+dy f/n*y).
  assert (V f=base0 f+c*n) as E.
  { unfold val,c. apply (f_equal (fun t=>t*x)) in A.
    apply (f_equal (fun t=>t*y)) in B. cbn beta in *. lia. }
  rewrite E,Nat.div_add,Nat.Div0.mod_add by auto. unfold c,val,divby;cbn. split;lia.
Qed.
Lemma veven f : same f 2=true -> Nat.even (V f)=Nat.even (base0 f).
Proof.
  intros H. destruct (vdiv f 2 ltac:(discriminate) H) as [E _].
  destruct (even_rem (V f) Digit) as [B|B];[discriminate|].
  destruct (even_rem (base0 f) Digit) as [A|A];[discriminate|].
  cbn [radix] in A,B. congruence.
Qed.
End Laws.

Record Flow := flow { word:list Letter; target:Mode; left:Lin; carry:nat }.
Definition lead l i r :=
  match r with
  | None => None
  | Some g => Some (flow ((l,i)::word g) (target g) (left g) (carry g)) end.
Fixpoint program c p q :=
  match c with
  | Done s => Some (flow [] s p q)
  | Pay n u => if n<=?base0 p then program u (drop p n) q else None
  | Extra u => program u (add p 1) q
  | Emit l u => if same p (radix l)
    then lead l (base0 p mod radix l) (program u (times (divby p (radix l)) (output l)) q)
    else None
  | Short u => if 1<=?base0 p
    then lead Twice 0 (program u (drop (times p 2) 1) q) else None
  end.
Definition signal s p q l i :=
  if ((i <? radix l) && simple l)%bool then
    match s with
    | Plain =>
      let f:=add p (i+q) in
      if same f (radix l)
      then Some (flow [(l,base0 f mod radix l)] Plain (times (divby f (radix l)) (output l)) 0)
      else None
    | _ =>
      let '(n,c):=instructions (isp s) l (phase l i q) in program c p (passed l i q+n)
    end
  else None.
Fixpoint scan w s p q :=
  match w with
  | [] => Some (flow [] s p q)
  | (l,i)::v =>
    match signal s p q l i with
    | Some a =>
      match scan v (target a) (left a) (carry a) with
      | Some b => Some (flow (word a++word b) (target b) (left b) (carry b))
      | None => None end
    | None => None end
  end.

Section Sound.
Variables x y:nat.
Local Notation V := (val x y).
Definition proj a := pass (word a) (target a) (V (left a)) (carry a).
Lemma program_ok c : forall p q g, program c p q=Some g ->
  fits_at c (V p)=true /\
  let r:=execute c (V p) in pass (written r) (mode r) (remain r) q=proj g.
Proof.
  induction c; intros p q t0 H; cbn [program] in H;cbn [fits_at execute].
  - inversion H;auto.
  - destruct (n<=?base0 p) eqn:E;[|discriminate]. apply Nat.leb_le in E.
    rewrite (proj2 (Nat.leb_le n (V p)) (Nat.le_trans _ _ _ E (base_le x y p))).
    rewrite <-vdrop by auto. exact (IHc _ _ _ H).
  - rewrite Nat.add_comm,<-vadd. exact (IHc _ _ _ H).
  - destruct (same p (radix l)) eqn:E;[|discriminate].
    destruct (vdiv x y p (radix l) ltac:(pose proof (Budget.positive l);lia) E) as [M D].
    destruct (program _ _ _) as [t1|] eqn:F;[|discriminate].
    inversion H;subst. destruct (IHc _ _ _ F) as [A B].
    rewrite M,<-D,<-vtimes,A. split;[auto|].
    unfold proj in *. cbn [prepend written mode remain word target left carry].
    injection B as B1 B2 B3 B4. now rewrite B1,B2,B3,B4.
  - destruct (1<=?base0 p) eqn:E;[|discriminate]. apply Nat.leb_le in E.
    rewrite (proj2 (Nat.leb_le 1 (V p)) (Nat.le_trans _ _ _ E (base_le x y p))).
    destruct (program _ _ _) as [t1|] eqn:F;[|discriminate].
    inversion H;subst. destruct (IHc _ _ _ F) as [A B].
    rewrite <-vtimes,<-vdrop by (cbn [base0 times];lia).
    rewrite A. split;[auto|]. unfold proj in *. cbn [prepend written mode remain word target left carry].
    injection B as B1 B2 B3 B4. now rewrite B1,B2,B3,B4.
Qed.

Lemma signal_ok s p q l i g : signal s p q l i=Some g ->
  send s (V p) q l i=Some (proj g).
Proof.
  unfold signal,send. destruct (_ && _)%bool; [|discriminate]. destruct s.
  3: { destruct (same _ _) eqn:H;[|discriminate]. inversion 1;subst.
    destruct (vdiv x y (add p (i+q)) (radix l) ltac:(pose proof (Budget.positive l);lia) H) as [M D].
    unfold phase,passed,proj. cbn [word target left carry]. rewrite vadd in M,D. replace (i+(q+V p)) with (V p+(i+q)) by lia.
    now rewrite vtimes,D,M. }
  all: cbn [isp];destruct (instructions _ _ _) as [n c];intro H;
    destruct (program_ok _ _ _ _ H) as [A B];now rewrite A,B.
Qed.

Lemma scan_ok w : forall s p q g, scan w s p q=Some g -> sweep w s (V p) q=Some (proj g).
Proof.
  induction w as [|[l i] w IH];intros s p q g E;cbn [scan] in E;cbn [sweep].
  - now inversion E.
  - destruct (signal _ _ _ _ _) as [a|] eqn:S;[|discriminate].
    destruct (scan _ _ _ _) as [b|] eqn:B;[|discriminate].
    inversion E;subst. rewrite (signal_ok _ _ _ _ _ _ S).
    cbn [nextu nextp nextq proj]. now rewrite (IH _ _ _ _ B).
Qed.
End Sound.

Inductive Form :=
| Fail
| EndAt (w:list Letter) (b:Kind) (i:Lin)
| More (w:list Letter) (a:Layer) (b:Kind) (i:Lin) (s:Mode) (p:Lin).
Definition select a b c := match a with A0=>b | Any=>Fail | _=>c end.
Definition take u p w a b i :=
  match scan w u p 0 with
  | None => Fail
  | Some g => More (word g) a b (add i (carry g)) (target g) (left g)
  end.
Definition halt_at a w j := select a (EndAt w Oth j)
  (if 2<=?base0 j then EndAt w (Put false 6) (drop j 2) else Fail).
Definition stay a l j :=
  match l with
  | Oth => halt_at a [] j
  | W => if 2<?base0 j then EndAt [] W j else Fail
  | Put true m =>
    if 2<=?base0 j then
    match m with
    | 5 => halt_at a [(Twice,0)] (add (times (drop j 1) 2) 1)
    | 7 => select a (EndAt [(Twice,0)] W (add (times j 2) 3))
        (EndAt [(Twice,0);(Digit,1)] W (add j 6))
    | 9 => EndAt [(Twice,0);(Relay,1)] W (times j 2)
    | _ => EndAt [] l j end else Fail
  | _ => EndAt [] l j end.

Section Cases.
Variables x y:nat.
Local Notation V := (val x y).
Definition spec f r :=
  match f with
  | Fail => True
  | EndAt w b i => r=Finish w b (V i)
  | More w a b i s p => r=Continue w a b (V i) s (V p) end.

Lemma select_ok a b c r s : spec b r -> spec c s ->
  spec (select a b c) (which a r s).
Proof. destruct a;cbn [select which spec];auto. Qed.
Lemma take_ok u p w a b i : spec (take u p w a b i) (read u (V p) w a b (V i)).
Proof.
  unfold take,read. destruct (scan _ _ _ _) as [g|] eqn:E;[|exact I].
  rewrite (scan_ok x y _ _ _ _ _ E). cbn [spec]. now rewrite vadd.
Qed.
Lemma halt_at_ok a w j : spec (halt_at a w j) (plain_tail a w (V j)).
Proof.
  unfold halt_at,plain_tail. apply select_ok;[reflexivity|].
  destruct (2<=?base0 j) eqn:E;[|exact I]. apply Nat.leb_le in E.
  rewrite (proj2 (Nat.leb_le 2 (V j)) (Nat.le_trans _ _ _ E (base_le x y j))).
  cbn [spec]. now rewrite vdrop.
Qed.
Lemma stay_ok a l j : spec (stay a l j) (keep_at a l (V j)).
Proof.
  destruct l as [| |[] m|];[|apply halt_at_ok| |reflexivity|reflexivity].
  - cbn [stay keep_at]. destruct (2<?base0 j) eqn:E;[|exact I].
    apply Nat.ltb_lt in E. rewrite (proj2 (Nat.ltb_lt 2 (V j)) (Nat.le_trans _ _ _ E (base_le x y j))).
    reflexivity.
  - cbn [stay keep_at]. destruct (2<=?base0 j) eqn:E;[|exact I].
    apply Nat.leb_le in E. pose proof (base_le x y j).
    destruct (V j) as [|[|k]] eqn:D;try lia.
    destruct m as [|[|[|[|[|[|[|[|[|[|m]]]]]]]]]];try solve [cbn [spec keep_view];now rewrite D].
    + replace (1+S k*2) with (V (add (times (drop j 1) 2) 1))
        by (rewrite vadd,vtimes,vdrop;lia). apply halt_at_ok.
    + apply select_ok;cbn [spec];rewrite vadd,?vtimes;f_equal;lia.
    + cbn [spec]. now rewrite vtimes,D.
Qed.
End Cases.

Definition opening a m j u p :=
  if base0 j=?0 then
    if fixed j then
      match u with P => EndAt [(Twice,0)] W (add (times p 2) m)
      | Qm => EndAt [] W (add p (m*2)) | _ => Fail end
    else Fail
  else
    let k:=drop j 1 in
    if m mod 2=?0 then
      if ((6<=?m) && same k 2)%bool then
        take u p [(Digit,base0 k mod 2)] a (Put true (m/2+2)) (divby k 2)
      else Fail
    else if m=?5 then take u p [(Twice,0)] a Oth (add (times k 2) 1)
    else if 2<=?base0 j then
      if m=?7 then select a
          (take u p [(Twice,0);(Digit,1)] A0 W (add j 1))
          (take u p [(Twice,0);(Digit,1)] (down a) W (add j 6))
      else if m=?9 then take u p [(Twice,0);(Relay,1)] a W (times j 2)
      else Fail
    else Fail.
Definition dividing a m j u p :=
  if ((2<=?base0 j) && same j 2)%bool then
    let k:=drop j 2 in
    if m=?5 then take u p [(Digit,base0 k mod 2)] a Oth (divby k 2)
    else if m mod 2=?0 then take u p [(Relay,base0 j mod 2)] a W (add (times (divby j 2) 2) (m/2))
    else Fail
  else Fail.
Definition nesting a j u p :=
  if ((5<=?base0 j) && same j 2)%bool then
    let k:=drop j 5 in select a
      (take u p ((Digit,base0 k mod 2)::triangles) A0 Oth (add (times (divby k 2) 8) 11))
      (take u p ((Digit,base0 k mod 2)::(Twice,0)::triangles) (down a) W
        (add (times (divby k 2) 16) 37))
  else Fail.

Section Openings.
Variables x y:nat.
Local Notation V := (val x y).
Local Notation S0 := (spec x y).
Lemma use_take u p w a b i k : k=V i ->
  S0 (take u p w a b i) (read u (V p) w a b k).
Proof. intros ->. apply take_ok. Qed.

Lemma opening_ok a m j u p : S0 (opening a m j u p)
  (match V j with 0=>empty_P m u (V p) | S k=>start_P a m k u (V p) end).
Proof.
  unfold opening. destruct (base0 j=?0) eqn:E.
  - destruct (fixed j) eqn:F;[|exact I]. apply Nat.eqb_eq in E.
    rewrite (constant _ _ _ F),E. destruct u;cbn [spec empty_P];try exact I;now rewrite vadd,?vtimes.
  - apply Nat.eqb_neq in E. pose proof (base_le x y j) as B.
    replace (V j) with (S (V (drop j 1))) by (rewrite vdrop;lia).
    cbn beta iota. unfold start_P. destruct (m mod 2=?0).
    + destruct (6<=?m);[|exact I]. cbn [andb].
      destruct (same (drop j 1) 2) eqn:H;[|exact I].
      destruct (vdiv x y (drop j 1) 2 ltac:(lia) H) as [M D].
      rewrite M,<-D. apply take_ok.
    + destruct (m=?5).
      * apply use_take. rewrite vadd,vtimes;lia.
      * destruct (2<=?base0 j) eqn:H;[|exact I]. apply Nat.leb_le in H.
        rewrite vdrop by lia. destruct (V j-1) eqn:G;[lia|].
        destruct (m=?7);[apply select_ok|destruct (m=?9);[|exact I]];
          apply use_take;rewrite ?vadd,?vtimes;lia.
Qed.

Lemma dividing_ok a m j u p :
  S0 (dividing a m j u p) (split_Q a m (V j) u (V p)).
Proof.
  unfold dividing. destruct (_ && _)%bool eqn:E;[|exact I].
  apply Bool.andb_true_iff in E as [L H]. apply Nat.leb_le in L.
  pose proof (base_le x y j).
  destruct (vdiv x y (drop j 2) 2 ltac:(lia) H) as [M D].
  destruct (vdiv x y j 2 ltac:(lia) H) as [M' D'].
  rewrite vdrop in M,D by lia.
  destruct (V j) as [|[|k]] eqn:J;try lia. unfold split_Q.
  replace (S (S k)-2) with k in M,D by lia.
  destruct (m=?5).
  - rewrite M,<-D. apply take_ok.
  - destruct (m mod 2=?0);[|exact I].
    rewrite M',<-D'. apply use_take. now rewrite vadd,vtimes.
Qed.

Lemma nesting_ok a j u p : S0 (nesting a j u p) (unfold_G a (V j) u (V p)).
Proof.
  unfold nesting. destruct (_ && _)%bool eqn:E;[|exact I].
  apply Bool.andb_true_iff in E as [L H]. apply Nat.leb_le in L.
  pose proof (base_le x y j).
  destruct (vdiv x y (drop j 5) 2 ltac:(lia) H) as [M D].
  rewrite vdrop in M,D by lia.
  destruct (V j) as [|[|[|[|[|k]]]]];try lia. unfold unfold_G.
  replace (S (S (S (S (S k))))-5) with k in M,D by lia.
  rewrite M,<-D. apply select_ok;apply use_take;rewrite vadd,vtimes;lia.
Qed.
End Openings.

Definition tiny j u p :=
  if 6<=?base0 p then
    match j,u with
    | 1,P => EndAt [(Twice,0)] W (add (times (drop p 1) 2) 3)
    | 3,P => EndAt [(Twice,0);(Twice,0)] W (add (times (drop p 2) 4) 6)
    | 3,Qm =>
      let k:=drop p 6 in
      if same k 2 then EndAt [(Digit,base0 k mod 2);(Twice,0)] W (add (times (divby k 2) 2) 4)
      else Fail
    | 5,P => EndAt [(Twice,0)] W (add (times (drop p 1) 2) 1)
    | _,_ => Fail end
  else Fail.

Definition endA j u p :=
  if fixed j then
    if ((4<=?base0 j) && negb ((base0 j=?5) && isp u))%bool
    then take u p [(Box 0 false,(base0 j-4) mod 4)] A0 W (line ((base0 j-4)/4+2) 0 0)
    else tiny (base0 j) u p
  else if ((6<=?base0 j) && same j 4)%bool
    then take u p [(Box 0 false,(base0 j-4) mod 4)] A0 W (add (divby (drop j 4) 4) 2)
    else Fail.
Definition tail a j u p :=
  select a (endA j u p)
    (if same j 2 then take u p [(Relay,base0 j mod 2)] a W (add (times (divby j 2) 2) 1)
     else Fail).
Definition tinyW a j u p :=
  if (fixed j && (1<=?base0 p))%bool then
    match u,base0 j with
    | P,1 => EndAt [(Twice,0)] W (add (times p 2) 4)
    | P,3 => select a Fail (EndAt [(Twice,0)] W (add (times (drop p 1) 2) 9))
    | Qm,2 => select a (EndAt [] Oth p) Fail
    | _,_ => Fail end
  else Fail.

Section Edges.
Variables x y:nat.
Local Notation V := (val x y).
Local Notation test := (spec x y).
Lemma tiny_ok j u p : test (tiny j u p) (at_A_tail j u (V p)).
Proof.
  unfold tiny. destruct (6<=?base0 p) eqn:L;[|exact I]. apply Nat.leb_le in L.
  pose proof (base_le x y p).
  destruct (V p) as [|[|[|[|[|[|k]]]]]] eqn:E;try lia.
  destruct j as [|[|[|[|[|[|j]]]]]],u;try exact I;
    try solve [cbn [spec at_A_tail];rewrite vadd,vtimes,vdrop;f_equal;lia].
  destruct (same (drop p 6) 2) eqn:H0;[|exact I].
  destruct (vdiv x y (drop p 6) 2 ltac:(lia) H0) as [M D].
  replace (V (drop p 6)) with k in M,D by (rewrite vdrop;lia).
  cbn [spec at_A_tail]. now rewrite M,vadd,vtimes,D.
Qed.

Lemma tail_ok a j u p : test (tail a j u p) (peel_tail a (V j) u (V p)).
Proof.
  unfold tail,peel_tail. apply select_ok.
  - unfold endA. destruct (fixed j) eqn:F.
    + rewrite (constant x y _ F). unfold isp.
      destruct (_ && _)%bool;[|apply tiny_ok]. apply use_take. unfold val;cbn [dx dy base0];lia.
    + destruct (_ && _)%bool eqn:E;[|exact I].
      apply Bool.andb_true_iff in E as [L H]. apply Nat.leb_le in L.
      pose proof (base_le x y j).
      rewrite (proj2 (Nat.leb_le 4 (V j)) ltac:(lia)),(proj2 (Nat.eqb_neq (V j) 5) ltac:(lia)).
      destruct (vdiv x y (drop j 4) 4 ltac:(lia) H) as [M D].
      rewrite vdrop in M,D by lia. rewrite M,<-D. apply use_take. now rewrite vadd.
  - destruct (same j 2) eqn:H;[|exact I].
    destruct (vdiv x y j 2 ltac:(lia) H) as [M D].
    rewrite M,<-D. apply use_take. now rewrite vadd,vtimes.
Qed.
Lemma tinyW_ok a j u p : test (tinyW a j u p) (step_at a W (V j) u (V p) 0 false).
Proof.
  unfold tinyW. destruct (_ && _)%bool eqn:E;[|exact I].
  apply Bool.andb_true_iff in E as [F L]. apply Nat.leb_le in L.
  rewrite (constant x y _ F). pose proof (base_le x y p).
  destruct (base0 j) as [|[|[|[|j0]]]],u;try exact I.
  - cbn [spec step_at smallP Nat.ltb Nat.leb]. now rewrite vadd,vtimes.
  - apply select_ok;[reflexivity|exact I].
  - destruct (V p) eqn:D;[lia|]. apply select_ok;[exact I|].
    cbn [spec]. rewrite vadd,vtimes,vdrop;f_equal;lia.
Qed.
End Edges.

Definition move a l j u p :=
  match u with
  | Plain => stay a l (plus j p)
  | _ =>
    match l with
    | W => tinyW a j u p
    | Oth => tail a j u p
    | Put true m => opening a m j u p
    | Put false m => dividing a m j u p
    | Nest => nesting a j u p end
  end.

Lemma move_ok x y a l j u p :
  spec x y (move a l j u p) (step_at a l (val x y j) u (val x y p) 0 false).
Proof.
  destruct u.
  3: { cbn [step_at move]. rewrite <-vplus. apply stay_ok. }
  all: destruct l as [| |[] m|];[apply tinyW_ok|apply tail_ok| |apply dividing_ok|apply nesting_ok];
    cbn [step_at move peel];destruct (m=?6), (val x y j=?5);apply opening_ok.
Qed.

Definition attach w a :=
  match a with
  | Fail => Fail
  | EndAt ws b i => EndAt (w++ws) b i
  | More ws e b i s v => More (w++ws) e b i s v end.
Fixpoint run_front f a l j u p :=
  match f with
  | 0 => Fail
  | S g =>
    if halt_prefix l (base0 j) u then More [] a l j u p else
    if match l,u with W,Plain=>true | W,_=>fixed j | _,_=>true end then
      match move a l j u p with
      | More w e b i s v => attach w (run_front g e b i s v)
      | r => r end
    else Fail
  end.

Lemma attach_ok x y w c r : spec x y c r -> spec x y (attach w c) (prefix_add w r).
Proof. destruct c;cbn [spec attach];[auto|intros ->|intros ->];reflexivity. Qed.
Lemma run_front_ok x y f : forall a l j u p,
  spec x y (run_front f a l j u p) (front_steps f a l (val x y j) u (val x y p)).
Proof.
  induction f as [|f IH];intros a l j u p;[exact I|].
  cbn [run_front front_steps]. destruct (halt_prefix l (base0 j) u) eqn:H.
  - assert (halt_prefix l (val x y j) u=true) as B.
    { pose proof (base_le x y j). destruct l,u;try discriminate;
        cbn [halt_prefix] in *;apply Nat.leb_le in H;apply Nat.leb_le;lia. }
    rewrite B. reflexivity.
  - destruct (match l,u with W,Plain=>true | W,_=>fixed j | _,_=>true end) eqn:F;[|exact I].
    assert (halt_prefix l (val x y j) u=false) as B.
    { destruct l,u;try reflexivity;now rewrite (constant x y _ F). }
    rewrite B. pose proof (move_ok x y a l j u p) as T.
    destruct (move _ _ _ _ _);[exact I| |];cbn [spec] in T;rewrite T;[reflexivity|].
    apply attach_ok,IH.
Qed.

End Affine.

Module Import Scale.

Local Notation num := (factor radix).
Local Notation deno := (factor output).

(* Clear denominators once. X is the unit of weight, Y is the credit
   already present and L is the price of the initial calls. *)
Definition X u w := alpha u*deno w.
Definition Y u w := flag u*deno w.

Lemma scale_tail w : forall k, dyadic k -> narrow w 8 k ->
  exists r, dyadic r /\ k*deno w=r*num w.
Proof.
  induction w as [|[l i] w IH];intros k D N;[exists k;auto|].
  destruct (cut_tail _ _ _ _ D N) as (k' & E & (_ & _ & H) & T).
  destruct (IH _ H T) as (r & F & G). exists r. split;[exact F|].
  cbn [factor]. rewrite Nat.mul_assoc,E. apply (f_equal (Nat.mul (radix l))) in G. lia.
Qed.

Lemma zoom l j u p K z w : Limits l j u p K z -> 512<=K ->
  narrow w 1 (8*alpha u) ->
  narrow w 8 (K*alpha u) /\ 64*num w<=K*X u w /\
  exists r, dyadic r /\ K*X u w=r*num w.
Proof.
  intros H B N. pose proof (ap u).
  assert (64*(8*alpha u)<=K*alpha u) as I by nia.
  assert (narrow w 8 (K*alpha u)) as G by (eapply shrink;[exact N|lia|lia]).
  split;[exact G|]. unfold X. split.
  - pose proof (last_cut _ _ _ N). apply (Nat.mul_le_mono_r _ _ (deno w)) in I. lia.
  - rewrite Nat.mul_assoc. apply scale_tail;[|exact G].
    destruct (width _ _ _ _ _ _ H) as [i ->].
    assert (dyadic (alpha u)) as [h ->] by
      (destruct u;[exists 0|exists 2|exists 3];reflexivity).
    exists (i+h). now rewrite Nat.pow_add_r.
Qed.

Record Margins l j u p K z w : Prop := {
  large : 512*X u w<=K*X u w;
  index : 112*basic l j*X u w<=145*K*X u w;
  baseline : 2*K*X u w+3*Y u w<=3*p*deno w;
  credit : hot l j u -> 64*X u w<=z*deno w;
  strong : K*X u w<2*basic l j*X u w ->
    3*K*X u w+4*Y u w<=4*p*deno w /\
    (hot l j u -> 27*K*X u w+32*Y u w<=32*p*deno w)
}.

Lemma margins l j u p K z w : Limits l j u p K z -> 512<=K ->
  Margins l j u p K z w.
Proof.
  intros H B. assert (0<X u w) as G by (unfold X;pose proof (ap u);pose proof (op w);nia).
  constructor.
  - now apply Nat.mul_le_mono_r.
  - apply Nat.mul_le_mono_r. exact (index_cap _ _ _ _ _ _ H).
  - assert (2*K*alpha u+3*flag u<=3*p).
    { destruct (Nat.le_gt_cases (2*basic l j) K).
      - apply (low_index _ _ _ _ _ _ H);lia.
      - destruct (other _ _ _ _ _ _ H ltac:(lia)) as (_ & M & _). lia. }
    apply (Nat.mul_le_mono_r _ _ (deno w)) in H0. unfold X,Y. lia.
  - intro A. pose proof (saved_unit _ _ _ _ _ _ H (or_introl A)).
    destruct A as [-> _]. unfold X. cbn [alpha]. apply Nat.mul_le_mono_r with (p:=deno w) in H0. lia.
  - intro M. apply Nat.mul_lt_mono_pos_r in M;[|lia].
    destruct (other _ _ _ _ _ _ H ltac:(lia)) as (_ & P1 & P2).
    apply (Nat.mul_le_mono_r _ _ (deno w)) in P1. unfold X,Y. split;[lia|].
    intros A. destruct (P2 (or_introl A)) as (_ & J & _).
    destruct A as [-> _]. cbn [alpha flag]. apply (Nat.mul_le_mono_r _ _ (deno w)) in J. lia.
Qed.

Definition bonusP l j u p w n v :=
  Nat.even n=false \/
  4*n*num w<=basic l j*X u w+16*num w \/
  (hot l j u /\ structure false w<=Y u w+num w+X u w) \/
  (structure false w<=Y u w+num w /\ p*deno w<=Y u w+(v+1)*num w).

Definition conditions l j u p w s n v :=
  alpha s*num w<=8*X u w /\
  p*deno w+flag s*num w<=Y u w+v*num w+24*X u w /\
  match s with
  | P => 4<=n /\ n*num w<=(basic l j+9)*X u w+4*num w /\
         structure false w<=Y u w+num w+8*X u w /\ bonusP l j u p w n v
  | Qm => 3<=n /\ 4*(n+1)*num w<=(basic l j+18)*X u w /\
          structure false w<=Y u w+8*X u w
  | Plain => False end.

Lemma Pconditions l j u p K z w n v r :
  Margins l j u p K z w -> conditions l j u p w P n v ->
  dyadic r -> K*X u w=r*num w ->
  fitsZ u K z w P n r /\ entrance P n v r.
Proof.
  intros [B I L H U] (A & D & J & M & S0 & F) R E.
  cbn [alpha flag] in A,D. pose proof (np w) as N.
  assert (64<=r) by (apply Nat.mul_le_mono_pos_r with (p:=num w);lia).
  assert (3*(n-4)<4*r) by (apply Nat.mul_lt_mono_pos_r with (p:=num w);nia).
  assert (9*r<16*v) by (apply Nat.mul_lt_mono_pos_r with (p:=num w);lia).
  assert (tight n r -> structure false w<=Y u w+num w \/
    hot l j u /\ structure false w<=Y u w+num w+X u w) as Z.
  { intros [C T]. apply (Nat.mul_le_mono_r _ _ (num w)) in T.
    unfold bonusP in F. destruct F as [F|[F|[F|[F G]]]];try congruence;auto;nia. }
  split.
  - cbn [fitsZ]. split.
    + unfold X,Y in B,S0. lia.
    + intros T. destruct (Z T) as [G|[A1 A2]].
      * unfold Y in G. lia.
      * specialize (H A1). unfold Y in A2. lia.
  - split;[exact J|]. unfold Pstart. repeat split;auto.
    intros C T. apply (Nat.mul_le_mono_r _ _ (num w)) in T.
    assert (K*X u w<2*basic l j*X u w) as U1 by nia.
    destruct (U U1) as [V W0]. apply Nat.mul_le_mono_pos_r with (p:=num w);[auto|].
    destruct F as [F|[F|[[F G]|[F G]]]];[congruence|nia|specialize (W0 F);lia|lia].
Qed.

Lemma Qconditions l j u p K z w n v r :
  Margins l j u p K z w -> conditions l j u p w Qm n v ->
  dyadic r -> K*X u w=r*num w ->
  fitsZ u K z w Qm n r /\ entrance Qm n v r.
Proof.
  intros [B I L H U] (A & D & J & M & F) R E.
  cbn [alpha flag] in A,D. pose proof (np w).
  assert (256<=r) by (apply Nat.mul_le_mono_pos_r with (p:=num w);lia).
  split;[cbn [fitsZ];unfold X,Y in B,F;lia|].
  split;[auto|]. unfold Qstart. repeat split;try assumption;try lia;
    apply Nat.mul_lt_mono_pos_r with (p:=num w);lia.
Qed.

Lemma clean_shift w : forall a (g:bool->Prop),
  alignedb w a=true -> g (shifted w a) -> clean w a g.
Proof.
  induction w as [|[l i] w IH];intros a g B H;[exact H|].
  cbn [alignedb] in B.
  rewrite !Bool.andb_true_iff,!Bool.orb_true_iff,!Bool.negb_true_iff in B.
  destruct B as [[_ T] E]. split;[intuition congruence|]. now apply IH.
Qed.

Lemma continue l j u p K z w s n v :
  Limits l j u p K z -> 512<=K ->
  alignedb w (risk u p)=true -> narrow w 1 (8*alpha u) ->
  admits (shifted w (risk u p)) (Nat.even v) s ->
  conditions l j u p w s n v ->
  16*full w+term_price s n v*num w<=allocation l j u p*deno w ->
  exists r, Prefix l j u p K z w s n v r.
Proof.
  intros L B V N C D F.
  destruct (zoom _ _ _ _ _ _ _ L B N) as (T & _ & r & R & E).
  pose proof (margins _ _ _ _ _ _ w L B) as A.
  assert (fitsZ u K z w s n r /\ entrance s n v r) as [G I].
  { destruct s.
    - exact (Pconditions _ _ _ _ _ _ _ _ _ _ A D R E).
    - exact (Qconditions _ _ _ _ _ _ _ _ _ _ A D R E).
    - destruct D as (_ & _ & []). }
  exists r. constructor;auto.
  - exact (proj1 (alignedb_ok _ _ V)).
  - now apply clean_shift.
  - unfold X in E. lia.
Qed.

Definition offset b i m :=
  match b with W => if (m && Nat.even i)%bool then 13 else 26 | _ => 0 end.

Lemma end_price w b i m k :
  16*full w<=k ->
  16*full w+112*i*num w<=k+56*offset b i m*num w ->
  16*full w+56*charge b i m*num w<=k.
Proof.
  assert (charge b i m=2*i-offset b i m).
  { destruct b;cbn [charge offset];try lia. destruct (_ && _)%bool;lia. }
  rewrite H. intros. destruct (Nat.le_gt_cases (2*i) (offset b i m)).
  - replace (2*i-offset b i m) with 0 by lia. lia.
  - assert (2*i-offset b i m+offset b i m=2*i) as T by lia.
    apply (f_equal (Nat.mul (num w))) in T. lia.
Qed.

Lemma complete l j u p K z w b i :
  Limits l j u p K z -> 512<=K ->
  alignedb w (risk u p)=true -> narrow w 1 (8*alpha u) ->
  legalb b i=true -> highb b=false ->
  structure false w<=Y u w+9*X u w ->
  16*full w+56*charge b i (shifted w (risk u p))*num w<=allocation l j u p*deno w ->
  exists d t0, Return l j u p K z d w b i t0.
Proof.
  intros L B A N M H G I.
  destruct (zoom _ _ _ _ _ _ _ L B N) as (T & F & r & R & E).
  pose proof (np w).
  assert (64<=r) by (apply Nat.mul_le_mono_pos_r with (p:=num w);lia).
  unfold X in E,F. rewrite Nat.mul_assoc in E,F.
  set (m:=shifted w (risk u p)) in *.
  exists (fresh_tip b i m),(charge b i m). constructor.
  - exact (proj1 (alignedb_ok _ _ A)).
  - exact T.
  - auto.
  - pose proof (large _ _ _ _ _ _ _ (margins _ _ _ _ _ _ w L B)).
    unfold X,Y in *. destruct (fresh_tip b i m);cbn [limit];lia.
  - exact I.
  - apply legalb_ok,M.
  - destruct b;cbn [charge basic];try lia. destruct (_ && _)%bool;lia.
  - intros prev J. refine (endpoint_ok _ _ _ _ _ A _ _ (admit_risk _ _ _ J)).
    unfold checks,next_width. rewrite E,Nat.div_mul by lia.
    rewrite H,(proj2 (Nat.eqb_neq r 8) ltac:(lia)),(proj2 (Nat.eqb_neq r 16) ltac:(lia)),
      (proj2 (Nat.leb_le 16 r) ltac:(lia)). now destruct (is8 b),(is5 b).
Qed.

End Scale.

Module Import Cert.

Local Notation num := (factor radix).
Local Notation deno := (factor output).

(* Common positive linear expressions in x,y. Use N only in the checker,
   so large products of coefficients do not allocate unary numerals. *)
Record Triple := triple { b0:N; b1:N; b2:N }.
Local Notation nn := N.of_nat.
Definition lit n := triple (nn n) 0 0.
Definition var f := triple (nn (base0 f)) (nn (dx f)) (nn (dy f)).
Definition sum a b := triple (b0 a+b0 b) (b1 a+b1 b) (b2 a+b2 b).
Definition mul a (n:nat) := let k:=nn n in triple (b0 a*k) (b1 a*k) (b2 a*k).
Definition leq a b := ((b0 a<=?b0 b)%N && (b1 a<=?b1 b)%N && (b2 a<=?b2 b)%N)%bool.
Section Linear.
Variables x y:nat.
Definition eval a := N.to_nat (b0 a)+N.to_nat (b1 a)*x+N.to_nat (b2 a)*y.
Lemma lit_ok n : eval (lit n)=n.
Proof. unfold eval,lit;cbn. lia. Qed.
Lemma var_ok f : eval (var f)=val x y f.
Proof. unfold eval,var,val;cbn. lia. Qed.
Lemma sum_ok a b : eval (sum a b)=eval a+eval b.
Proof. unfold eval,sum;cbn [b0 b1 b2]. rewrite !N2Nat.inj_add. lia. Qed.
Lemma mul_ok a n : eval (mul a n)=eval a*n.
Proof. unfold eval,mul;cbn [b0 b1 b2]. rewrite !N2Nat.inj_mul. lia. Qed.
Lemma leq_ok a b : leq a b=true -> eval a<=eval b.
Proof.
  unfold leq,eval. rewrite !Bool.andb_true_iff,!N.leb_le. intros [[B C] D].
  apply Nat.add_le_mono;[apply Nat.add_le_mono;[lia|]|];apply Nat.mul_le_mono_r;lia.
Qed.
End Linear.

Definition budget j u p w :=
  sum (mul (mul (sum (var p) (lit (flag u))) 112) (deno w))
      (mul (mul (var j) 14) (X u w)).
Definition effective l j := match l with W=>drop j 13 | _=>j end.
Definition credit0 w := mul (lit (full w)) 16.
Definition end_test t0 u p w b i m :=
  let k:=budget t0 u p w in let f:=credit0 w in
  (same i 2 && legalb b (base0 i) && negb (highb b) &&
   (structure false w<=?Y u w+9*X u w) &&
   leq f k && leq (sum f (mul (mul (var i) 112) (num w)))
        (sum k (mul (mul (lit (offset b (base0 i) m)) 56) (num w))))%bool.

Section Tests.
Variables x y:nat.
Local Notation V := (val x y).
Lemma effective_ok l j : (fixed j || (13<=?base0 j))%bool=true ->
  V (effective l j)=basic l (V j).
Proof.
  destruct l;try reflexivity. cbn [effective basic].
  rewrite Bool.orb_true_iff,Nat.leb_le. intros [A|A];[|now apply vdrop].
  rewrite (constant x y (drop j 13) A),(constant x y j A). reflexivity.
Qed.

Lemma budget_ok l j u p w : (fixed j || (13<=?base0 j))%bool=true ->
  eval x y (budget (effective l j) u p w)=allocation l (V j) u (V p)*deno w.
Proof.
  intro A. unfold budget,allocation,X. rewrite !sum_ok,!mul_ok,sum_ok,lit_ok,!var_ok,effective_ok by auto.
  unfold X. lia.
Qed.
Lemma credit0_ok w : eval x y (credit0 w)=16*full w.
Proof. unfold credit0. rewrite mul_ok,lit_ok. lia. Qed.

Lemma end_ok l j u p K z w b i :
  Limits l (V j) u (V p) K z -> 512<=K ->
  (fixed j || (13<=?base0 j))%bool=true ->
  alignedb w (risk u (V p))=true -> narrow w 1 (8*alpha u) ->
  end_test (effective l j) u p w b i (shifted w (risk u (V p)))=true ->
  exists d t0, Return l (V j) u (V p) K z d w b (V i) t0.
Proof.
  intros L B T A N. unfold end_test.
  rewrite !Bool.andb_true_iff,Bool.negb_true_iff,Nat.leb_le.
  intros [[[[[E G] H] F] D] C]. apply complete;auto.
  - unfold legalb in *. rewrite Bool.andb_true_iff,Nat.leb_le in *.
    pose proof (base_le x y i). intuition lia.
  - apply (leq_ok x y) in C,D.
    rewrite credit0_ok,budget_ok in D by auto.
    rewrite !sum_ok,credit0_ok,budget_ok,!mul_ok,var_ok,lit_ok in C by auto.
    apply end_price;[exact D|]. unfold offset in *. rewrite (veven x y _ E). lia.
Qed.
End Tests.

Definition tail_test j u p w s n v :=
  let k:=budget j u p w in
  let f:=sum (credit0 w) (mul (mul (sum (var v) (lit (flag s))) 112) (num w)) in
  let a:=match s with P=>14 | _=>56 end in
  let b:=match s with P=>27 | _=>13 end in
  (leq f k &&
   leq (sum f (mul (mul (var n) a) (num w))) (sum k (mul (mul (lit b) a) (num w))))%bool.

Lemma tail_ok x y l j u p w s n v :
  (fixed j || (13<=?base0 j))%bool=true -> s<>Plain ->
  tail_test (effective l j) u p w s n v=true ->
  16*full w+term_price s (val x y n) (val x y v)*num w<=
    allocation l (val x y j) u (val x y p)*deno w.
Proof.
  intros B S. unfold tail_test. rewrite Bool.andb_true_iff. intros [D C].
  apply (leq_ok x y) in C,D.
  rewrite !sum_ok,credit0_ok,budget_ok,!mul_ok,sum_ok,var_ok,lit_ok in D by auto.
  rewrite !sum_ok,credit0_ok,budget_ok,!mul_ok,sum_ok,!var_ok,!lit_ok in C by auto.
  destruct s;[| |contradiction];unfold term_price,flag in *;cbn beta iota in *.
  all: unfold pprice || unfold qprice.
  all: rewrite Nat.mul_add_distr_r, Nat.mul_sub_distr_l,Nat.mul_sub_distr_r;lia.
Qed.

Definition bonus_test hot0 j u p w n v :=
  (negb (Nat.even (base0 n)) ||
   leq (mul (mul (var n) 4) (num w)) (sum (mul (var j) (X u w)) (lit (16*num w))) ||
   (hot0 && (structure false w<=?Y u w+num w+X u w)) ||
   ((structure false w<=?Y u w+num w) &&
    leq (mul (var p) (deno w)) (sum (lit (Y u w)) (mul (sum (var v) (lit 1)) (num w)))))%bool.

Definition cond_test hot0 j u p w s n v :=
  ((alpha s*num w<=?8*X u w) &&
   leq (sum (mul (var p) (deno w)) (lit (flag s*num w)))
       (sum (lit (Y u w+24*X u w)) (mul (var v) (num w))) &&
   match s with
   | P => (4<=?base0 n) &&
       leq (mul (var n) (num w)) (sum (mul (sum (var j) (lit 9)) (X u w)) (lit (4*num w))) &&
       (structure false w<=?Y u w+num w+8*X u w) && bonus_test hot0 j u p w n v
   | Qm => (3<=?base0 n) &&
       leq (mul (mul (sum (var n) (lit 1)) 4) (num w)) (mul (sum (var j) (lit 18)) (X u w)) &&
       (structure false w<=?Y u w+8*X u w)
   | Plain => false end)%bool.

Section Checks.
Variables x y:nat.
Local Notation V := (val x y).
Local Ltac reduce_bound E B :=
  apply (leq_ok x y) in E;
  repeat first [rewrite sum_ok in E|rewrite mul_ok in E|rewrite lit_ok in E|rewrite var_ok in E];
  try rewrite effective_ok in E by exact B.

Lemma bonus_ok l j u p w n v :
  (fixed j || (13<=?base0 j))%bool=true -> same j 2=true -> same n 2=true ->
  bonus_test (heated_in l (base0 j) u) (effective l j) u p w n v=true ->
  bonusP l (V j) u (V p) w (V n) (V v).
Proof.
  intros B J E. unfold bonus_test,bonusP.
  rewrite !Bool.orb_true_iff,!Bool.andb_true_iff,!Nat.leb_le,Bool.negb_true_iff,hot_ref.
  intros [[[H|H]|[H F]]|[H F]].
  - left. now rewrite (veven x y _ E).
  - right;left. reduce_bound H B. lia.
  - right;right;left. unfold hot in *. now rewrite (veven x y _ J).
  - right;right;right. reduce_bound F B. auto.
Qed.

Lemma cond_ok l j u p w s n v :
  (fixed j || (13<=?base0 j))%bool=true -> same j 2=true -> same n 2=true ->
  cond_test (heated_in l (base0 j) u) (effective l j) u p w s n v=true ->
  s<>Plain /\ conditions l (V j) u (V p) w s (V n) (V v).
Proof.
  intros B J E. unfold cond_test. rewrite !Bool.andb_true_iff,Nat.leb_le.
  intros [[A D] H]. reduce_bound D B. destruct s;[| |discriminate];
    split;[discriminate| |discriminate|];split;[exact A| |exact A|];split;[lia| |lia|];
    rewrite !Bool.andb_true_iff,!Nat.leb_le in H;pose proof (base_le x y n).
  - destruct H as [[[I L] G] F]. reduce_bound L B. split;[lia|]. split;[lia|].
    split;[auto|]. now apply bonus_ok.
  - destruct H as [[I L] G]. reduce_bound L B. split;[lia|]. split;lia.
Qed.

Definition aligned u p m := (negb m || (same p 2 && risk u (base0 p)))%bool.
Lemma aligned_ok u p m : aligned u p m=true -> admits m (Nat.even (V p)) u.
Proof.
  unfold aligned,admits. rewrite Bool.orb_true_iff,Bool.negb_true_iff,Bool.andb_true_iff.
  intros [D|[H F]] M;[congruence|].
  rewrite (veven x y _ H). destruct u;cbn [risk] in *;auto. now apply Bool.negb_true_iff.
Qed.
End Checks.

Definition standard w u p :=
  (alignedb w (risk u (base0 p)) && narrowb w 1 (8*alpha u))%bool.
Definition verify a l j u p :=
  let b:=effective l j in let hot0:=heated_in l (base0 j) u in
  match run_front 8 a l j u p with
  | EndAt w g i =>
    (standard w u p && end_test b u p w g i (shifted w (risk u (base0 p))))%bool
  | More w _ W n s v =>
    (standard w u p && same n 2 && aligned s v (shifted w (risk u (base0 p))) &&
     cond_test hot0 b u p w s n v && tail_test b u p w s n v)%bool
  | _ => false end.

Theorem verified x y a l j u p K z :
  512<=K -> Limits l (val x y j) u (val x y p) K z ->
  (fixed j || (13<=?base0 j))%bool=true -> same j 2=true -> same p 2=true ->
  verify a l j u p=true -> certified l (val x y j) u (val x y p) K z a.
Proof.
  intros B L J C P0'. unfold verify,certified,standard.
  assert (risk u (base0 p)=risk u (val x y p)) as R by (unfold risk;now rewrite (veven x y _ P0')).
  pose proof (run_front_ok x y 8 a l j u p) as S.
  destruct (run_front _ _ _ _ _ _) as [|w b i|w g b n s v];[discriminate| |];
    cbn [spec] in S;rewrite S,R.
  - rewrite !Bool.andb_true_iff. intros [[H M] D].
    exact (end_ok x y _ _ _ _ _ _ _ _ _ L B J H (narrowb_ok _ _ _ M) D).
  - destruct b;try discriminate. rewrite !Bool.andb_true_iff.
    intros [[[[[H M] T] F] A] D].
    destruct (cond_ok x y _ _ _ _ _ _ _ _ J C T A) as [E I].
    apply continue;auto.
    + now apply narrowb_ok.
    + now apply aligned_ok.
    + now apply tail_ok.
Qed.

Definition axis j := line j 0 (if 64<=?j then 32 else 0).
Definition stride p := line (128+p) 16 0.
Definition cases l j u p :=
  if verify A0 l j u p then
    match l with Oth=>true | _=>
      if verify R0 l j u p then verify Deep l j u p else false end
  else false.
Definition family l := range (96-lower l) (fun i =>
  let j:=axis (lower l+i) in range 16 (fun q =>
  let p:=stride q in if cases l j P p then cases l j Qm p else false)).

End Cert.

Lemma unbounded : forallb family kinds=true.
Proof. vm_check_eq. Qed.

Lemma axes l j : lower l<=j ->
  exists q y, lower l<=q<96 /\ forall x, j=val x y (axis q).
Proof.
  intro M. assert (lower l<64) by
    (unfold lower;destruct l as [| |[] [|[|[|[|[|[|m]]]]]]|];try (destruct (highb _));cbn;lia).
  destruct (Nat.le_gt_cases 64 j).
  - exists (64+(j-64) mod 32),((j-64)/32).
    pose proof (Nat.mod_upper_bound (j-64) 32 ltac:(lia)).
    pose proof (Nat.div_mod (j-64) 32 ltac:(lia)).
    split;[lia|]. intro. unfold axis,val. rewrite (proj2 (Nat.leb_le 64 (64+(j-64) mod 32)) ltac:(lia)).
    cbn [base0 dx dy]. lia.
  - exists j,0. split;[lia|]. intro. unfold axis,val;cbn [base0 dx dy]. lia.
Qed.

Lemma strides p : 128<=p -> exists i x, i<16 /\ forall y, p=val x y (stride i).
Proof.
  intro L. exists ((p-128) mod 16),((p-128)/16).
  split;[apply Nat.mod_upper_bound;lia|]. intro. unfold stride,val;cbn [base0 dx dy].
  pose proof (Nat.div_mod (p-128) 16 ltac:(lia)). lia.
Qed.

Lemma pick a l j u p :
  (a=A0 \/ l<>Oth /\ (a=R0 \/ a=Deep)) ->
  cases l j u p=true -> verify a l j u p=true.
Proof.
  intros R. unfold cases. destruct (verify A0 _ _ _ _) eqn:E;[|discriminate].
  destruct R as [->|[D C]];[auto|]. destruct l;try contradiction;
   destruct (verify R0 _ _ _ _) eqn:F;try discriminate;destruct C as [->| ->];auto.
Qed.

Lemma get_case a l q u i : family l=true -> lower l<=q<96 -> i<16 -> u<>Plain ->
  (a=A0 \/ l<>Oth /\ (a=R0 \/ a=Deep)) ->
  verify a l (axis q) u (stride i)=true.
Proof.
  intros T J U D C. apply pick;[exact C|]. unfold family in T.
  pose proof (in_range _ _ T (q-lower l) ltac:(lia)) as R.
  cbn beta zeta in R. replace (lower l+(q-lower l)) with q in R by lia.
  pose proof (in_range _ _ R i U) as E. cbn beta zeta in E.
  destruct (cases _ _ _ _) eqn:G;[|discriminate].
  destruct u;auto;contradiction.
Qed.

Lemma big p K l j u z : 512<=K -> Limits l j u p K z -> 128<=p.
Proof.
  intros B H. pose proof (ap u).
  destruct (Nat.le_gt_cases (2*basic l j) K).
  - destruct (low_index _ _ _ _ _ _ H ltac:(lia) H1). nia.
  - destruct (other _ _ _ _ _ _ H ltac:(lia)) as (_ & F & _). nia.
Qed.

Theorem nonhalt: ~halts tm c0.
Proof.
  apply by_prefix. intros l j u p K z a B L R.
  destruct (legal_bounds _ _ _ (index_ok _ _ _ _ _ _ L) (index_cap _ _ _ _ _ _ L))
    as [I [J _]].
  destruct (axes _ _ J) as (q & y & A & E).
  destruct (strides _ (big _ _ _ _ _ _ B L)) as (i & x & G & F).
  pose proof (get_case _ _ _ _ _ (proj1 (forallb_forall family kinds) unbounded l I) A G (live _ _ _ _ _ _ L) R) as T.
  rewrite (E x),(F y) in L |- *. apply verified;[exact B|exact L| | |reflexivity|exact T].
  - unfold axis. destruct (64<=?q) eqn:M;[|reflexivity].
    apply Nat.leb_le in M. apply Bool.orb_true_iff. right. apply Nat.leb_le. cbn [base0];lia.
  - unfold axis. destruct (64<=?q);reflexivity.
Qed.

End SOC20.
