(** The 78 final even pairs before the sevenfold word.  All admissible
    incoming cursor positions give a halt.  The head at the start of the
    window is a parameter; the scale is certified separately. *)
From BusyCoq Require Import Individual62 WordRunBase WordRunCursor WordRunPacked WordRunBlocks.
From Coq Require Import ZArith List Bool Lia.
Import ListNotations.
Local Close Scope sym_scope.
Local Open Scope Z_scope.

Module Tail.

(* p,c represent F_(e+3),F_(e+4). The common unit U is never evaluated. *)
Record frame := Fr { p : Z; c : Z; idx : Z; flag : bool }.
Definition next s := Fr (c s) (p s + c s) (idx s + 1) (flag s).
Fixpoint shift (k : nat) (s : frame) :=
  match k with O => s | S j => next (shift j s) end.
Definition setf (s : frame) (b : bool) := Fr (p s) (c s) (idx s) b.
Definition before a b := 100001*a <? 99999*b.
Definition safe a p d :=
  before a p || (before p a && before a (2*p)) ||
  (before (2*p) a && before a d) || (before d a && before a (2*d)).
Definition choice a p c : option nat :=
  if before a c then Some 1%nat else
  if before c a && before a (p+2*c) then Some 2%nat else
  if before (p+2*c) a && before a (2*p+4*c) then Some 3%nat else None.
Definition parity h := Z.odd (h / 3).
Definition out (s : frame) (r : bool) (j : nat) :=
  let t := shift j s in
  let m := xorb (xorb r (parity (idx t))) (parity (idx s)) in
  if m then setf (next t) true else setf t false.
Definition test (s : frame) (a : Z) (r : bool) (k : frame -> bool) :=
  match choice a (p s) (c s) with
  | None => false
  | Some j => k (out s r j)
  end.
Fixpoint one (fuel : nat) (s : frame) (a : Z) (r : bool) (k : frame -> bool) :=
  if flag s then
    match fuel with
    | O => false
    | S n =>
        let d := p s + c s in
        if before (2*d) a then true else
        if safe a (p s) d then
          if idx s mod 3 =? 0 then one n (next s) a (negb r) k
          else test (setf s false) a (negb r) k
        else false
    end
  else test s a r k.
Fixpoint run (l : list (Z*bool)) (s : frame) : bool :=
  match l with
  | [] => false
  | (a,r) :: l => one 2 s a r (run l)
  end.

Section Proof.
Variable U : Z.
Hypothesis HU : 32 <= U.
Definition box (x a : Z) := 99999*a*U <= x <= 100001*a*U.
Definition good s e :=
  21000 <= e /\ idx s mod 6 = e mod 6 /\
  box (zb e+2) (p s) /\ box (zb (e+1)+2) (c s).
Definition fits (t : Z*bool) (x : Z) :=
  1 <= x /\ Z.odd x = snd t /\ box x (fst t).
Lemma gap a b x y : before a b = true -> box x a -> box y b -> x+32 <= y.
Proof.
  unfold before,box. rewrite Z.ltb_lt. intros H X Y.
  assert ((100001*a+1)*U <= 99999*b*U).
  { apply Z.mul_le_mono_nonneg_r; lia. }
  lia.
Qed.
Lemma bsum x y a b : box x a -> box y b -> box (x+y) (a+b).
Proof. unfold box. intros. rewrite !Z.mul_add_distr_l,!Z.mul_add_distr_r. lia. Qed.
Lemma bdouble x a : box x a -> box (2*x) (2*a).
Proof.
  intro T. replace (2*x) with (x+x) by lia. replace (2*a) with (a+a) by lia.
  exact (bsum _ _ _ _ T T).
Qed.
Lemma gd s e : good s e -> box (zb (e+2)+2) (p s+c s).
Proof.
  intros (H & _ & P & C). pose proof (bsum _ _ _ _ P C) as A.
  pose proof (zb_SS (e+1) ltac:(lia)) as F.
  replace (e+1-1) with e in F by lia. replace (e+1+1) with (e+2) in F by lia.
  replace (zb (e+2)+2) with (zb e+2+(zb (e+1)+2)) by lia. exact A.
Qed.
Lemma next_good s e : good s e -> good (next s) (e+1).
Proof.
  intro A. pose proof (gd _ _ A) as D. destruct A as (H&M&P&C).
  unfold good. cbn [next idx c p]. replace (e+1+1) with (e+2) by lia.
  split; [lia|]. split; [rewrite <- Zplus_mod_idemp_l,M,Zplus_mod_idemp_l; reflexivity|].
  exact (conj C D).
Qed.
Lemma shift_good s e j : good s e -> good (shift j s) (e+Z.of_nat j).
Proof.
  intro A. induction j; [now rewrite Z.add_0_r|].
  rewrite Nat2Z.inj_succ. replace (e+Z.succ (Z.of_nat j)) with (e+Z.of_nat j+1) by lia.
  exact (next_good _ _ IHj).
Qed.
Lemma set_good s e b : good s e -> good (setf s b) e.
Proof. exact (fun H => H). Qed.
Lemma par_good s e : good s e -> parity (idx s) = Z.odd (zpz e).
Proof.
  intros (H&M&_). rewrite zpz_odd by lia. unfold parity.
  assert (E : (idx s / 3) mod 2 = (e / 3) mod 2)
    by (Z.to_euclidean_division_equations; lia).
  rewrite (Zmod_odd (idx s / 3)), (Zmod_odd (e / 3)) in E.
  destruct (Z.odd (idx s / 3)), (Z.odd (e / 3)); congruence.
Qed.
Lemma choose_ok s e a x v j : good s e ->
  box v a -> v <= x <= v+2 -> choice a (p s) (c s) = Some j ->
  (1 <= j <= 4)%nat /\ x+2 <= zpz (e+Z.of_nat j) - zpz e /\
  zpz (e+Z.of_nat j-1) - zpz e < x+1.
Proof.
  intros A V X. pose proof (gd _ _ A) as D. pose proof (gd _ _ (next_good _ _ A)) as D'.
  destruct A as (H&M&P&C). cbn [p c next] in D'.
  replace (e+1+2) with (e+3) in D' by lia.
  pose proof (bsum _ _ _ _ C D) as Y.
  pose proof (bsum _ _ _ _ Y D') as Z3.
  replace (c s+(p s+c s)) with (p s+2*c s) in Y by lia.
  replace (c s+(p s+c s)+(c s+(p s+c s))) with (2*p s+4*c s) in Z3 by lia.
  pose proof (zpz_S e ltac:(lia)) as E1.
  pose proof (zpz_S (e+1) ltac:(lia)) as E2.
  pose proof (zpz_S (e+2) ltac:(lia)) as E3.
  replace (e+1+1) with (e+2) in E2 by lia.
  replace (e+2+1) with (e+3) in E3 by lia.
  assert (0 <= v).
  { unfold box in V. destruct (Z_lt_ge_dec a 0) as [N|N].
    - assert (100001*a*U < 99999*a*U) by (apply Z.mul_lt_mono_pos_r;lia). lia.
    - assert (0 <= 99999*a*U) by (apply Z.mul_nonneg_nonneg;lia). lia. }
  unfold choice.
  destruct (before a (c s)) eqn:T.
  - intro E. injection E as <-. change (Z.of_nat 1) with 1.
    pose proof (gap _ _ _ _ T V C). replace (e+1-1) with e by lia. lia.
  - destruct (before (c s) a && before a (p s+2*c s))%bool eqn:B.
    + intro E. injection E as <-. change (Z.of_nat 2) with 2.
      apply andb_true_iff in B as [L R].
      pose proof (gap _ _ _ _ L C V). pose proof (gap _ _ _ _ R V Y).
      replace (e+2-1) with (e+1) by lia. lia.
    + destruct (before (p s+2*c s) a && before a (2*p s+4*c s))%bool eqn:B3;
        [|discriminate].
      intro E. injection E as <-. change (Z.of_nat 3) with 3.
      apply andb_true_iff in B3 as [L R].
      pose proof (gap _ _ _ _ L Y V). pose proof (gap _ _ _ _ R V Z3).
      replace (e+3-1) with (e+2) by lia. lia.
Qed.
Lemma safe_ok s e a x v : good s e -> box v a -> v <= x <= v+2 ->
  safe a (p s) (p s+c s) = true -> xpre e x.
Proof.
  intros A V X. pose proof (gd _ _ A) as D. destruct A as (He&_&P&_).
  pose proof (bdouble _ _ D) as D2. pose proof (bdouble _ _ P) as P2.
  unfold safe,xpre. rewrite !orb_true_iff, !andb_true_iff.
  intros [[[L|[L R]]|[L R]]|[L R]].
  - pose proof (gap _ _ _ _ L V P). lia.
  - pose proof (gap _ _ _ _ L P V). pose proof (gap _ _ _ _ R V P2). lia.
  - pose proof (gap _ _ _ _ L P2 V). pose proof (gap _ _ _ _ R V D).
    pose proof (zb_SS (e+1) ltac:(lia)) as F.
    replace (e+1-1) with e in F by lia. replace (e+1+1) with (e+2) in F by lia. lia.
  - pose proof (gap _ _ _ _ L D V). pose proof (gap _ _ _ _ R V D2). lia.
Qed.
End Proof.

Fixpoint suffix (n : nat) (u : Z) : list (Z*bool) :=
  match n with
  | O => [(u,true);(2*u,false);(4*u,false);(56*u,true)]
  | S k => (3*u,false)::(4*u,false)::suffix k (8*u)
  end.
Definition word := suffix 78 1000000000.
Definition entry anchor j f := setf (shift j anchor) f.
Definition tag (s : frame) :=
  Z.odd (idx s / 3 + Z.b2z (flag s) + Z.b2z (flag s && (idx s mod 3 =? 0))).
Definition accept anchor cls j f :=
  negb (Bool.eqb (tag (entry anchor j f)) cls) || run word (entry anchor j f).
End Tail.

(* The read head at the start of the last window, relative to the scale:
   [anchor] holds the two Fibonacci numbers there, [cls] the parity of the
   queue sum and [seq lo cnt] the possible offsets of the head. *)
Module Type Data.
  (* exact computation up to level [lv], letters up to level [target],
     then the input queue is consumed, ending at level [e0] *)
  Parameter lv target e0 : Z.
  Parameter e0_big : 21980 <= e0.
  Parameter e0_even : Z.odd (e0 / 3) = false.
  Parameter cls : bool.
  Parameter anchor : Tail.frame.
  Parameter lo cnt : nat.
  Parameter offsets : (lo <= 5 /\ 24 <= lo + cnt)%nat.
  Parameter range : 29000000 <= Tail.p anchor <= 35200000 /\ 47000000 <= Tail.c anchor <= 56940000.
  Parameter window_ok :
    forallb (fun j => Tail.accept anchor cls j false && Tail.accept anchor cls j true) (seq lo cnt) = true.
End Data.

Module WindowM (M : Machine) (D : Data).
Module B := BlocksM M.
Import M D B.

Module T.
Import Tail.
Section Proof.
Variable U : Z.
Hypothesis HU : 32 <= U.

Local Notation box := (Tail.box U).
Local Notation good := (Tail.good U).
Local Notation fits := (Tail.fits U).
Local Notation gap := (Tail.gap U HU).
Local Notation bsum := (Tail.bsum U).
Local Notation bdouble := (Tail.bdouble U).
Local Notation gd := (Tail.gd U).
Local Notation next_good := (Tail.next_good U).
Local Notation shift_good := (Tail.shift_good U).
Local Notation set_good := (Tail.set_good U).
Local Notation par_good := (Tail.par_good U).
Local Notation choose_ok := (Tail.choose_ok U HU).
Local Notation safe_ok := (Tail.safe_ok U HU).

Definition kont (k : frame -> bool) ws :=
  forall s e, good s e -> Cur tm G e (flag s) ws -> k s = true -> halts tm c0.
Lemma test_ok s e a r x v ws k : good s e -> flag s = false -> posz ws ->
  box v a -> 1 <= v -> v <= x <= v+2 -> Z.odd x = r ->
  Cur tm G e false (x::ws) -> kont k ws -> test s a r k = true -> halts tm c0.
Proof.
  intros A _ W V P X R CU K. unfold test.
  destruct (choice a (p s) (c s)) as [j|] eqn:T; [|discriminate].
  destruct (choose_ok _ _ _ _ _ _ A V X T) as (J&HI&LO).
  pose proof (pop_step tm G machine_rules e x ws j (proj1 A) W ltac:(lia) J HI LO CU) as U1.
  cbv zeta in U1. pose proof (shift_good _ _ j A) as A1.
  unfold out. rewrite (par_good _ _ A1), (par_good _ _ A).
  rewrite Z.odd_sub, Z.odd_add, R in U1.
  destruct (xorb _ _) eqn:M.
  - intro OK. eapply K; [apply set_good,next_good,A1|exact U1|exact OK].
  - change (Z.b2z false) with 0 in U1. rewrite Z.add_0_r in U1.
    intro OK. eapply K; [apply set_good,A1|exact U1|exact OK].
Qed.
Lemma one_ok n s e a r x v ws k : good s e -> posz ws ->
  box v a -> 1 <= v -> v <= x -> x + Z.of_nat n <= v+2 -> Z.odd x = r ->
  Cur tm G e (flag s) (x::ws) -> kont k ws -> one n s a r k = true -> halts tm c0.
Proof.
  revert s e r x. induction n as [|n IH]; intros s e r x A W V P L H R CU K;
    cbn [one]; destruct (flag s) eqn:B.
  - discriminate.
  - exact (test_ok s e a r x v ws k A B W V P ltac:(lia) R CU K).
  -
  pose proof (proj1 A) as He.
  destruct (before (2*(p s+c s)) a) eqn:S.
  + intros _. pose proof (gap _ _ _ _ S (bdouble _ _ (gd _ _ A)) V).
    destruct CU as (J&PJ&CJ). eapply halts_evstep; [|exact CJ].
    apply Z_H; [exact machine_rules|lia|apply posz_app;assumption|lia].
  + destruct (safe a (p s) (p s+c s)) eqn:Sf; [|discriminate].
    pose proof (safe_ok s e a x v A V ltac:(lia) Sf) as PRE.
    destruct (compare_step tm G machine_rules e x ws He W ltac:(lia) PRE CU) as [C1 C2].
    assert (M3 : idx s mod 3 = e mod 3)
      by (pose proof (proj1 (proj2 A)); Z.to_euclidean_division_equations;lia).
    assert (R1 : Z.odd (x+1) = negb r).
    { rewrite Z.odd_add,R. destruct r;reflexivity. }
    destruct (Z.eqb_spec (idx s mod 3) 0).
    * eapply (IH (next s) (e+1) (negb r) (x+1)); [apply next_good,A|exact W|exact V|exact P|lia|lia|exact R1| |exact K].
      cbn [flag next]. rewrite B. apply C2. lia.
    * eapply (test_ok (setf s false) e a (negb r) (x+1) v ws k); [apply set_good,A|reflexivity|exact W|exact V|exact P|lia|exact R1|apply C1;lia|exact K].
  - exact (test_ok s e a r x v ws k A B W V P ltac:(lia) R CU K).
Qed.

Lemma run_ok l ws : Forall2 fits l ws -> kont (run l) ws.
Proof.
  induction 1 as [|[a r] v l ws F H IH]; intros s e A C; [discriminate|].
  assert (W : posz ws).
  { clear F IH C. induction H; [apply posz_nil|apply posz_cons; [apply H|apply IHForall2]]. }
  destruct F as (P & R & V). cbn [fst snd] in V,R. cbn [run].
  eapply (one_ok 2 s e a r v v ws (run l)); [exact A|exact W|exact V|exact P|lia|lia|exact R|exact C|exact IH].
Qed.
End Proof.

Theorem tail_halts U base j f ws :
  32 <= U -> good U anchor base -> (5 <= j < 24)%nat ->
  tag (entry anchor j f) = cls -> Forall2 (fits U) word ws ->
  Cur tm G (base + Z.of_nat j) f ws -> halts tm c0.
Proof.
  intros HU A J T W C. pose proof window_ok as Z0.
  rewrite forallb_forall in Z0. pose proof offsets as O.
  specialize (Z0 j (proj2 (in_seq cnt lo j) ltac:(lia))).
  apply andb_true_iff in Z0.
  assert (K : accept anchor cls j f = true) by (destruct f;apply Z0).
  unfold accept in K. rewrite T, Bool.eqb_reflx in K. cbn [negb orb] in K.
  eapply (run_ok U HU _ _ W (entry anchor j f) (base + Z.of_nat j)).
  - apply set_good,shift_good,A.
  - exact C.
  - exact K.
Qed.
End T.

Module Join.
Import Bounds Cursor Guard Travel Blocks.

Definition window U B e w :=
  32<=U /\ Tail.good U anchor e /\ Tail.box U (8*B) 1000000000 /\
  Forall2 (Tail.fits U) Tail.word w.
Lemma fits_pos U l w : Forall2 (Tail.fits U) l w -> posz w.
Proof.
  induction 1;[constructor|]. apply posz_cons; [apply H|exact IHForall2].
Qed.
Lemma first U B e w : window U B e w -> nice (8*B) w.
Proof.
  intros (H&_&S&F).
  change (Forall2 (Tail.fits U) ((3000000000,false)::(4000000000,false)::Tail.suffix 77 8000000000) w) in F.
  inversion F as [|v a l ws A R];subst. exists a,ws,(4*(8*B)).
  split;[reflexivity|]. split;[|apply (fits_pos _ _ _ R)].
  destruct A as (_&_&A). change (Tail.box U a 3000000000) in A.
  unfold Tail.box in *. unfold packet,zoom. lia.
Qed.
Lemma bounds U B e w : window U B e w ->
  21000<=e /\ 100000<=B /\
  28000*(8*B)<=1000000*fib e<=35300*(8*B) /\
  46000*(8*B)<=1000000*fib (e+1)<=57000*(8*B).
Proof.
  intros (H&(E&_&P&C)&S&_). change (Tail.box U (fib e) (Tail.p anchor)) in P.
  change (Tail.box U (fib (e+1)) (Tail.c anchor)) in C.
  pose proof range as (A&D).
  assert (29000000*U<=Tail.p anchor*U<=35200000*U) by nia.
  assert (47000000*U<=Tail.c anchor*U<=56940000*U) by nia.
  unfold Tail.box in *. rewrite <-!Z.mul_assoc in P,C. lia.
Qed.
Lemma f5 e : 0<=e -> fib (e+5)=5*fib (e+1)+3*fib e.
Proof.
  intro E. replace (e+5) with (e+1+4) by lia. rewrite f4 by lia.
  replace (e+1+1) with (e+2) by lia. rewrite fstep by lia. lia.
Qed.
Lemma lengthen e : 8<=e -> 14*fib e<=fib (e+6).
Proof. intro E. rewrite f6 by lia. pose proof (ratio e E). pose proof (fpos e). lia. Qed.
Lemma left_gap U B e w a v : window U B e w -> pair B false a v -> ~near v.
Proof.
  intros G (_&V&_) (i&I&L). pose proof (bounds _ _ _ _ G) as (E&F&P&C).
  pose proof (f5 e ltac:(lia)). pose proof (f6 e ltac:(lia)). unfold packet in V.
  destruct (Z_le_gt_dec i (e+5)).
  - pose proof (fle i (e+5) ltac:(lia)). lia.
  - pose proof (fle (e+6) i ltac:(lia)). lia.
Qed.
Lemma upper U B e w : window U B e w -> 1024*(8*B)<fib (e+24).
Proof.
  intro G. pose proof (bounds _ _ _ _ G) as (E&F&P&C).
  pose proof (lengthen e ltac:(lia)).
  pose proof (lengthen (e+6) ltac:(lia)).
  pose proof (lengthen (e+6+6) ltac:(lia)).
  pose proof (lengthen (e+6+6+6) ltac:(lia)).
  replace (e+24) with (e+6+6+6+6) by lia. lia.
Qed.
Lemma prefix e : 0<=e -> zpz e=fib (e+2)-e-5.
Proof.
  intro E. revert e E. apply natlike_ind; [reflexivity|].
  intros e E IHe. unfold Z.succ. rewrite zpz_S by lia. rewrite IHe by lia.
  replace (e+1+2) with (e+3) by lia. rewrite f3,fstep by lia. unfold fib. lia.
Qed.
Lemma price_range e f : 8<=e -> 0<=price e f<=3*fib e.
Proof.
  intro E. pose proof (pstep e ltac:(lia)) as A.
  pose proof (prefix e ltac:(lia)). rewrite fstep in H by lia.
  pose proof (ratio e E). pose proof (fpos e). pose proof (zb_nonneg e).
  assert (P:0<=zpz (e-1)) by (unfold zpz;lia).
  unfold price. destruct f;lia.
Qed.

Lemma idx_shift s j : Tail.idx (Tail.shift j s)=Tail.idx s+Z.of_nat j.
Proof.
  induction j;[cbn;lia|]. cbn [Tail.shift Tail.next Tail.idx]. rewrite IHj. lia.
Qed.
Lemma odd_mod2 x y : x mod 2=y mod 2 -> Z.odd x=Z.odd y.
Proof. rewrite !Zmod_odd. destruct (Z.odd x),(Z.odd y);lia. Qed.
Lemma tag_ok U B e w j f : window U B e w ->
  Z.odd (price (e+Z.of_nat j) f)=cls -> Tail.tag (Tail.entry anchor j f)=cls.
Proof.
  intros (_&(E&M&_)&_) O. rewrite <-O.
  pose proof (price_mod (e+Z.of_nat j) f ltac:(lia)) as H.
  unfold Tail.tag,Tail.entry. cbn [Tail.flag Tail.idx Tail.setf].
  rewrite idx_shift. unfold dlt in H.
  assert (N:(Tail.idx anchor+Z.of_nat j) mod 3=(e+Z.of_nat j) mod 3)
    by (Z.to_euclidean_division_equations;lia).
  assert (K:((Tail.idx anchor+Z.of_nat j)/3) mod 2=((e+Z.of_nat j)/3) mod 2)
    by (Z.to_euclidean_division_equations;lia).
  rewrite N. apply odd_mod2. rewrite H.
  Z.to_euclidean_division_equations. lia.
Qed.
Lemma after_pair U B e w a v t :
  window U B e w -> pair B false a v ->
  at_head t (8*B) w -> cap 0 (wt t) (8*B) -> inc t=0 ->
  a+v<=mass t -> Z.odd (mass t)=cls -> halts tm c0.
Proof.
  intros G A L K I M S.
  pose proof (bounds _ _ _ _ G) as (E&F&P&C).
  pose proof (upper _ _ _ _ G) as Y. pose proof G as (HU&Good&Sc&Fits).
  destruct t as [k f u]. cbn [inc] in I. subst u.
  change (cap 0 (fib k) (8*B)) in K. destruct K as (_&_&_&K).
  change (400^0) with 1 in K. change (421^0) with 1 in K.
  unfold mass in S,M. cbn [layer flag inc] in S,M. rewrite Z.add_0_r in M,S.
  destruct w as [|x xs];[contradiction|].
  destruct L as (J&_&L). cbn [layer flag inc] in J,L. rewrite Z.add_0_r in L.
  pose proof (price_range k f ltac:(lia)) as T0.
  assert (D:e+5<=k<e+24).
  { split.
    - destruct (Z_le_gt_dec k (e+4)) as [R|R]; [|lia].
      pose proof (fle k (e+4) ltac:(lia)). pose proof (f4 e ltac:(lia)).
      destruct A as (A&V&_). unfold packet in A,V. lia.
    - destruct (Z_le_gt_dec (e+24) k) as [R|R]; [|lia].
      pose proof (fle (e+24) k ltac:(lia)). lia. }
  set (j:=Z.to_nat (k-e)). assert (R:e+Z.of_nat j=k) by (unfold j;lia).
  eapply (T.tail_halts U e j f (x::xs) HU Good ltac:(lia)).
  - eapply (tag_ok U B e (x::xs)); [|rewrite R;exact S].
    unfold window;tauto.
  - exact Fits.
  - rewrite R; exact L.
Qed.
Lemma last_pair U B e w a v s :
  window U B e w -> pair B false a v -> at_head s B (a::v::w) ->
  cap 0 (wt s) B -> Z.odd (mass s)=cls -> halts tm c0.
Proof.
  intros G Q C H S. destruct (first _ _ _ _ G) as (x&xs&D&->&X&P).
  pose proof (left_gap _ _ _ _ _ _ G Q) as Gap.
  destruct Q as (A&V&R&F). pose proof (size _ _ _ A). pose proof (size _ _ _ V). pose proof (size _ _ _ X).
  pose proof (posz_cons x xs ltac:(lia) P) as L.
  cbn [at_head] in C. pose proof C as (E&(J&K&_)&_).
  destruct (move s B (4*B) a v (x::xs) A ltac:(lia) (adjacent _ _ _ _ _ A V) L C)
    as [Y|(u&U'&L1)];[exact Y|].
  destruct (move u (4*B) (8*B) v x xs V ltac:(lia) (adjacent _ _ _ _ _ V X) P U')
    as [Y|(t&T&L2)];[exact Y|].
  pose proof (pair_cap s u t a v B 0 false ltac:(lia) ltac:(lia) R F H L1 L2) as K0.
  destruct (plus _ _ _ _ L1) as (i&I&I'). destruct (plus _ _ _ _ L2) as (j&J0&J1).
  eapply (after_pair U B e _ a v t G (conj A (conj V (conj R F))) T K0).
  - destruct (Z.eq_dec (inc t) 0) as [N|N];[assumption|exfalso;apply Gap,(cleared _ _ _ _ L2 N)].
  - pose proof (price_range (layer s) (flag s) ltac:(lia)). unfold mass in *. lia.
  - replace (mass t) with (mass s+a+v+2*(i+j)) by lia.
    rewrite Z.odd_add_mul_2,!Z.odd_add,S,R,F,!xorb_false_r. reflexivity.
Qed.

Theorem whole U B e w a v xs C n s :
  window U B e w -> pair B false a v -> flow C n xs B 0 ->
  at_head s C (xs++a::v::w) -> cap n (wt s) C ->
  Z.odd (mass s+sumz xs)=cls -> halts tm c0.
Proof.
  intros G A F R K J. pose proof A as (V&W&_). pose proof (size _ _ _ W).
  assert (M:nice B (a::v::w)).
  { exists a,(v::w),(4*B). split; [reflexivity|]. split; [exact V|].
    apply posz_cons;[lia|]. apply (fits_pos _ _ _ (proj2 (proj2 (proj2 G)))). }
  destruct (proj2 (F _ M) _ R K) as [Stop|(t&T&D&(i&I&E))]; [assumption|].
  apply (last_pair U B e w a v t G A T D). rewrite E,Z.odd_add_mul_2. exact J.
Qed.

End Join.

End WindowM.
