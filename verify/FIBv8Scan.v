(* From the tape to a stack of integer pairs; the long-history bound. *)
From Coq Require List String Lia PeanoNat NArith ZArith QArith Lqa Morphisms Qabs.
From BusyCoq Require Individual62 Helper.

Module Machine27.
Import Individual62.
Import List String Lia PeanoNat.
Import ListNotations.
Definition machine27 := Eval compute in (TM_from_str "1RB0LF_1LC0RB_0LD1LA_0RA1LE_0LA0RA_1LA---").
Local Notation "c -->* c'" := (c -[machine27]->* c') (at level 40).
Local Notation "c -->+ c'" := (c -[machine27]->+ c') (at level 40).

(* Digit k is the bit word 1^k 0. V borrows the preceding zero;
   W leaves the left context alone and returns digit 1 followed by y. *)
Definition one x := [1;0] *> x.
Definition two x := [1;1;0] *> x.
Definition three x := [1;1;1;0] *> x.
Definition sep x := [0;1;0] *> x.
Definition V x y := forall l, l <* [0] {{A}}> [0;1] *> x -->* l <{{A}} [1;0] *> y.
Definition W x y := forall l, l {{A}}> [0;1] *> x -->* l <{{A}} [1;0;0] *> y.

Lemma stop1 t : V (one (0 >> t)) (sep (1 >> t)).
Proof. unfold V,one,sep; intro; esx. Qed.
Lemma stop2 t : V (two (0 >> t)) (three (1 >> t)).
Proof. unfold V,two,three; intro; esx. Qed.

Local Ltac sweep h :=
  let t := type of h in
  lazymatch t with
  | ?c -->* _ => mid c; [esx|follow h; esx]
  end.
Lemma v1 x y : V x y -> V (one x) (one y).
Proof. unfold V,one; intros H l; sweep (H (l <* <[0;1])). Qed.
Lemma v2 x y : V x y -> W (two x) (1 >> y).
Proof. unfold V,W,two; intros H l; sweep (H (l <* <[1;0])). Qed.
Lemma v3 {x y} : V x y -> V (three x) (sep (1 >> y)).
Proof. unfold V,three,sep; intros H l; sweep (H (l <* <[0;1;0;0])). Qed.
Lemma w1 x y : W x y -> W (one x) (one y).
Proof. unfold W,one; intros H l; sweep (H (l <* <[1;0])). Qed.
Lemma w2 x y : W x y -> V (two x) (sep (one y)).
Proof. unfold V,W,two,sep,one; intros H l; sweep (H (l <* <[0;1;0;0])). Qed.
Lemma w3 {x y} : W x y -> V (three x) (three (one y)).
Proof. unfold V,W,three,one; intros H l; sweep (H (l <* <[0;1;0;0;0])). Qed.

Definition X x := 0inf {{A}}> [0;1] *> x.
Definition ones n x := [1;0]^^n *> x.
Definition twos n x := [1;1;0]^^n *> x.
Definition P n x := two (ones n x).
Definition root x := X (P 1 x).
Lemma init : c0 -->* root (P 15 (three (twos 6 (one 0inf)))).
Proof. unfold root,X,P,three,twos,one,two,ones; esx. Qed.

Lemma vs {x y} n : V x y -> V (ones n x) (ones n y).
Proof. induction n; [auto|exact (fun H => v1 _ _ (IHn H))]. Qed.
Lemma ws {x y} n : W x y -> W (ones n x) (ones n y).
Proof. induction n; [auto|exact (fun H => w1 _ _ (IHn H))]. Qed.

Lemma rootV x y n : V x y -> X (P (S n) x) -->+ root (P n y).
Proof.
  intro H. unfold root, X, P.
  follow (v2 _ _ (vs (S n) H) 0inf).
  change (0inf <{{A}} [1;0;0;1;1;0] *> ones n y -->+
          0inf {{A}}> [0;1;1;1;0;1;0;1;1;0] *> ones n y).
  esx.
Qed.
Lemma rootW x y n : W x y -> X (P n x) -->+ X (P (2+n) (one y)).
Proof.
  intro H. unfold X,P.
  pose proof (w2 _ _ (ws n H) 0inf) as K.
  cbn [Str_app] in K.
  rewrite <-const_unfold in K. follow K.
  change (0inf <{{A}} [1;0;0;1;0;1;0] *> ones n y -->+
          0inf {{A}}> [0;1;1;1;0;1;0;1;0] *> ones n (one y)).
  replace (ones n (one y)) with (one (ones n y))
    by (unfold ones,one; rewrite <- !Str_app_assoc, lpow_shift; reflexivity).
  esx.
Qed.

(* The W output is a whole digit 1 and the suffix y, not merely y. *)
Inductive Delay : side -> nat -> side -> Prop :=
| now x y : V x y -> Delay x 0 y
| wait x y d t : W x y -> Delay (one y) d t -> Delay x (S d) t.

Lemma delay_one {x d t} : Delay x d t -> Delay (one x) d (one t).
Proof. induction 1; [apply now,v1|eapply wait; [apply w1|]]; eassumption. Qed.

Lemma delayed {x d t} : Delay x d t -> forall a,
  X (P (S a) x) -->+ root (P (d*2+a) t).
Proof.
  induction 1; intro a.
  - now apply rootV.
  - eapply progress_trans; [apply rootW; exact H|].
    replace (S d*2+a) with (d*2+(2+a)) by lia. apply IHDelay.
Qed.

Lemma round x d g t : Delay x d (ones g t) ->
  root x -->+ root (P (d*2+g) t).
Proof.
  intro H. replace (d*2+g) with (d*2+0+g) by lia.
  unfold P at 1; unfold ones. rewrite lpow_add, Str_app_assoc.
  exact (delayed H 0).
Qed.

Lemma delay_ones x d t n : Delay x d t -> Delay (ones n x) d (ones n t).
Proof. intro H. induction n; [exact H|exact (delay_one IHn)]. Qed.

(* u is the residue after removing the leading ones. A 3 charges one
   plus the delay of its suffix. No intermediate syntax tree is needed. *)
Inductive Fee : side -> nat -> side -> Prop :=
| free v : Fee (sep v) 0 v
| paid t n z : Delay t n z -> Fee (three t) (S n) (1 >> z).

Lemma pay {u c v} : Fee u c v -> forall b d t,
  Delay (P b (sep v)) d t -> Delay (P (c+b) u) (c+d) (ones c t).
Proof.
  destruct 1; [auto|]. induction H; intros b m r Ht.
  - eapply wait; [exact (v2 _ _ (v1 _ _ (vs b (v3 H))))|].
    exact (delay_one Ht).
  - eapply wait; [exact (v2 _ _ (v1 _ _ (vs (S d+b) (w3 H))))|].
    exact (delay_one (IHDelay b m r Ht)).
Qed.

Lemma twos_succ n v : twos (S n) v = twos n (two v).
Proof. unfold twos, two. rewrite <- Str_app_assoc, lpow_shift. reflexivity. Qed.

Lemma pair k v : W (P (2+k) (sep v)) (P k (sep (two v))).
Proof.
  replace (2+k) with (S (k+1)) by lia.
  change (W (two (one (ones (k+1) (sep v)))) (P k (sep (two v)))).
  unfold ones at 1. rewrite lpow_add, Str_app_assoc.
  exact (v2 _ _ (v1 _ _ (vs k (stop1 (one v))))).
Qed.

Lemma evenP k v :
  Delay (P (k*2) (sep v)) k (ones k (three (twos (S k) v))).
Proof.
  revert v. induction k; intro v.
  - apply now. exact (stop2 (one v)).
  - rewrite twos_succ. eapply wait; [apply pair|]. exact (delay_one (IHk (two v))).
Qed.

Lemma oddP k v d t : Delay (twos (S k) v) d t ->
  Delay (P (1+k*2) (sep v)) (S k+d) (ones (3+k) t).
Proof.
  revert v. induction k; intros v H.
  - eapply wait; [exact (v2 _ _ (stop1 (one v)))|].
    exact (delay_ones _ _ _ 3 H).
  - rewrite twos_succ in H. eapply wait; [apply pair|].
    exact (delay_one (IHk _ H)).
Qed.

Lemma ones_add n m t : ones n (ones m t) = ones (n+m) t.
Proof. unfold ones; rewrite lpow_add,Str_app_assoc; reflexivity. Qed.

Lemma twos_wait x d y n : Delay x (S d) y ->
  Delay (twos (n*2) x) (S d) (ones (n*3) y).
Proof.
  induction n; intro H; [exact H|].
  specialize (IHn H). inversion IHn as [|u v k z H1 H2]; subst.
  eapply wait; [exact (v2 _ _ (w2 _ _ H1))|].
  exact (delay_ones _ _ _ 3 H2).
Qed.

Lemma twos_now x y n : V x (sep y) ->
  V (twos (n*2) x) (sep (ones (n*3) y)).
Proof.
  intro H. induction n; [exact H|]. exact (w2 _ _ (v2 _ _ IHn)).
Qed.

Inductive Link : side -> nat -> side -> Prop :=
| live t : Link t 1 t
| lifted t z : V t z -> Link t 0 (1 >> z).

Lemma twos_add m n t : twos (m+n) t = twos m (twos n t).
Proof. unfold twos; rewrite lpow_add,Str_app_assoc; reflexivity. Qed.

(* The two exits. n counts pairs beyond the first one or two digits. *)
Lemma wrapped v s y e g t n : Link v s y -> Delay y (S e) (ones g t) ->
  exists z, V (twos (n*2+(2-s)) v) (sep z) /\
    Delay z (S e-s) (ones (n*3+(1-s)+g) t).
Proof.
  rewrite twos_add. destruct 1 as [x|x a K]; intro H.
  - inversion H; subst. eexists; split; [apply twos_now,w2; eassumption|].
    rewrite Nat.add_0_r, <- ones_add. replace (S e-1) with e by lia.
    apply delay_ones; assumption.
  - eexists; split; [apply twos_now,w2,v2; eassumption|].
    rewrite <- Nat.add_assoc, <- ones_add. simpl Nat.sub.
    apply delay_ones. exact (delay_one H).
Qed.

Lemma straight v s y e g t n : Link v s y -> Delay y (S e) (ones g t) ->
  Delay (twos (n*2+(1+s)) v) (S e+(1-s)) (ones (n*3+(1+s*2)+g) t).
Proof.
  rewrite twos_add, <- Nat.add_assoc, <- ones_add. destruct 1 as [x|x a K]; intro H.
  - rewrite Nat.add_0_r. apply twos_wait. exact (twos_wait _ _ _ 1 H).
  - rewrite Nat.add_1_r. apply twos_wait. eapply wait; [apply v2; eassumption|].
    exact (delay_one H).
Qed.

(* Pay the old fee, then test the low bit. *)
Lemma low_even u c v k : Fee u c v ->
  Delay (P (c+k*2) u) (c+k) (ones (c+k) (three (twos (S k) v))).
Proof. intro H. rewrite <- ones_add. exact (pay H _ _ _ (evenP k v)). Qed.
Lemma low_odd {u c v} k d g t : Fee u c v -> Delay (twos (S k) v) d (ones g t) ->
  Delay (P (c+(1+k*2)) u) (c+(S k+d)) (ones (c+(3+k+g)) t).
Proof.
  intros F H. pose proof (pay F _ _ _ (oddP k v _ _ H)) as K.
  rewrite !ones_add in K. now rewrite <-Nat.add_assoc in K.
Qed.

Lemma wrap_head {u c v} k l z d m t :
  l<=1 -> Fee u c v -> V (twos (S k) v) (sep z) -> Delay z d (ones m t) ->
  exists a b, Delay (P (c+(l+k*2)) u) (c+k+l) (ones (c+k+3*l) a) /\
              Fee a (1-l) b /\ Delay b d (ones (2*(1-l)+m) t).
Proof.
  intros L F V0 H. destruct l as [|[|]]; [| |lia].
  - rewrite !Nat.add_0_r. eexists; eexists; split; [apply low_even; exact F|].
    split; [apply paid, now; exact V0|exact (delay_ones _ _ _ 2 H)].
  - replace (c+k+1) with (c+(S k+0)) by lia.
    replace (c+k+3*1) with (c+(3+k+0)) by lia.
    exists (sep z), z. split.
    + apply (low_odd _ _ _ _ F). exact (now _ _ V0).
    + split; [apply free|exact H].
Qed.

(* The physical blank suffix represents an infinite constant stack. *)
Definition bitend := one 0inf.
Definition a := P 10 (sep bitend).
Definition tail3 := three (twos 6 bitend).
Lemma vb : V bitend (sep bitend).
Proof.
  pose proof (stop1 0inf) as K. unfold bitend,one,sep in *.
  cbn [Str_app] in *. repeat rewrite <-const_unfold in *. exact K.
Qed.
Lemma va : V (ones 12 0inf) (ones 11 (sep bitend)).
Proof. exact (vs 11 vb). Qed.
Lemma fee3 : Fee tail3 1 (ones 12 0inf).
Proof. exact (paid _ _ _ (now _ _ (twos_now _ _ 3 vb))). Qed.
Lemma da : Delay a 5 (ones 5 tail3).
Proof. exact (evenP 5 bitend). Qed.
End Machine27.

Module Star27.
Import Individual62 ZArith.
Local Open Scope Z_scope.
Inductive col := C (d g c:Z).
Definition tape := Stream col.
Definition A := C 13 11 3.
Definition blank := const A.
Definition base := C 296822059 670817815 3 >> blank.

Definition drive r := match r with C d _ _ >> _ => 2*d end.
End Star27.

Module Sweep.
Import Individual62 Star27 Lia ZArith List ListNotations.
Local Open Scope Z_scope.

Definition gap r := match r with C _ g c >> _ => g-c end.
Definition dim r := match r with C d _ _ >> _ => d end.
Inductive event := Call (x v:Z) (saved:tape).

(* The same four transitions with two thresholds: [lowG] for a call
   and [twice] for the half-integral virtual input at a merge. *)
Section Rules.
Variables lowG twice floorX extra : Z.
Variables (bd bg bc : Z) (beginning:tape) (mass:Z).

Inductive Run : Z -> Z -> tape -> tape -> Prop :=
| D d g c e h p t x v n u :
    lowG <= x+g-c -> x+g-c=8*n ->
    Run (6*n) 0 (C e h p >> t) u ->
    Run x v (C d g c >> C e h p >> t) (C (4*n+c+v) (4*n+c+v) e >> u)
| M d g c e h p t x v n :
    lowG <= x+g-c -> x+g-c=8*n+2 ->
    2*twice <= 3*(x+g-c)+4*(h-p) ->
    Run x v (C d g c >> C e h p >> t)
      (C (4*n+1+c+v+e) (4*n+1+c+v+h+6*n+4) p >> t)
| W d g c e h p t x v n l :
    lowG <= x+g-c -> x+g-c=8*n+4+2*l -> 0<=l<=1 -> 3<e ->
    Run x v (C d g c >> C e h p >> t)
      (C (4*n+2+c+v+2*l) (4*n+2+c+v+6*l) (1-2*l) >>
       C (e-2) (h+6*n+4-4*l) p >> t)
| Rw d g c e h p t x v n l u :
    lowG <= x+g-c -> x+g-c=8*n+4+2*l -> 0<=l<=1 -> e=3 ->
    Run (6*n+4-4*l) 2 (C e h p >> t) u ->
    Run x v (C d g c >> C e h p >> t)
      (C (4*n+2+c+v+2*l) (4*n+c+v+6*l) (e-2*l) >> u).

Definition Round r t := Run (drive r) 0 r t.

(* Forget residues after each step. Only the sign of the last virtual input
   and a uniform bound on the rounding errors matter here. *)
Inductive View (x d g c e h p:Z) (t:tape) : tape -> Prop :=
| join a b : 0<=2*a-(x+g+c+2*e)<=4 ->
    10<=4*b-(2*(x+g+c)+3*(x+g-c)+4*h)<=18 ->
    2*twice<=3*(x+g-c)+4*(h-p) ->
    View x d g c e h p t (C a b p >> t)
| stop a b k w : 0<=2*a-(x+g+c)<=6 -> 0<=2*b-(x+g+c)<=14 ->
    -1<=k<=1 -> -18<=4*(w-h)-3*(x+g-c)<=4 ->
    View x d g c e h p t (C a b k >> C (e-2) w p >> t)
| pass a b k y v s : 0<=2*a-(x+g+c)<=6 -> -4<=2*b-(x+g+c)<=14 ->
    e-2<=k<=e -> -18<=4*y-3*(x+g-c)<=4 -> 0<=v<=2 ->
    Run y v (C e h p >> t) s ->
    View x d g c e h p t (C a b k >> s).

Lemma view {x v d g c e h p t r} :
  Run x v (C d g c >> C e h p >> t) r -> 0<=v<=2 ->
  View x d g c e h p t r.
Proof.
  inversion 1; subst; intro V.
  - eapply pass; [| | | | |eassumption]; lia.
  - apply join; lia.
  - apply stop; lia.
  - eapply pass; [| | | | |eassumption]; lia.
Qed.

Lemma third {x v d g c e h p t r} :
  Run x v (C d g c >> C e h p >> t) r -> 0<=v<=2 -> 2<=e ->
  2*dim r<=x+g+c+2*e+6.
Proof. intros K V E. destruct (view K V); cbn [dim]; lia. Qed.

Let rest := const (C bd bg bc).
Hypotheses (size : 24<=lowG<=1000000) (half : 47<=twice) (ratio : 2*lowG-1<=twice<=2*lowG)
           (slack : 11<=extra<=42) (minimal : 18<=floorX).
Hypotheses (tail : 3<=bd /\ -1<=bc /\ bd mod 2=1 /\ bg mod 2=1 /\ bc mod 2=1)
           (ends : 4*(bg-bc)+4<lowG)
           (input : floorX <= 6*((lowG+1)/8)).

Inductive Fin : tape -> Prop :=
| fin_bare : Fin rest
| fin_cons d g c r : 3<=d -> -1<=c ->
   d mod 2=1 -> g mod 2=1 -> c mod 2=1 -> Fin r -> Fin (C d g c >> r).

Lemma tail_fin d g c r : Fin (C d g c >> r) ->
  3<=d /\ -1<=c /\ d mod 2=1 /\ g mod 2=1 /\ c mod 2=1 /\ Fin r.
Proof.
  inversion 1; subst; [|tauto].
  unfold rest in *. match goal with E: const _ = _ |- _ =>
    rewrite const_unfold in E; injection E as <- <- <- <- end.
  repeat split; first [apply fin_bare|lia].
Qed.

Lemma run_fin x v r t : Run x v r t -> (v=0 \/ v=2) -> Fin r -> Fin t.
Proof.
  induction 1; intros V F;
    destruct (tail_fin _ _ _ _ F) as (? & ? & ? & ? & ? & K);
    destruct (tail_fin _ _ _ _ K) as (? & ? & ? & ? & ? & U);
    apply fin_cons; try lia; first [exact U|apply IHRun; auto|apply fin_cons; auto; lia].
Qed.

(* A failure of the numerical proof, not a halting rule of the TM.
   At M the virtual call is tested but does not recurse. *)
Inductive Bad : Z -> tape -> Prop :=
| low x d g c t : x+g-c<lowG -> Bad x (C d g c >> t)
| ghost x d g c e h p t n :
    lowG<=x+g-c -> x+g-c=8*n+2 ->
    3*(x+g-c)+4*(h-p)<(2*twice) -> Bad x (C d g c >> C e h p >> t)
| downD x d g c t n :
    lowG<=x+g-c -> x+g-c=8*n -> Bad (6*n) t -> Bad x (C d g c >> t)
| downR x d g c e h p t n l :
    lowG<=x+g-c -> x+g-c=8*n+4+2*l -> 0<=l<=1 -> e=3 ->
    Bad (6*n+4-4*l) (C e h p >> t) -> Bad x (C d g c >> C e h p >> t).

Definition test x r := Bad x r \/ forall v, exists u, Run x v r u.

Lemma test_cons x d g c e h p t :
  (x+g-c) mod 2=0 -> 3<=e ->
  (forall y, y mod 2=0 -> 18<=y /\ lowG<=x+g-c -> 4*y<=3*(x+g-c)+4 -> test y (C e h p >> t)) ->
  test x (C d g c >> C e h p >> t).
Proof.
  intros P E H. destruct (Z_lt_ge_dec (x+g-c) lowG) as [L|L].
  { left. apply low. exact L. }
  set (n:=(x+g-c)/8).
  assert (x+g-c=8*n \/ x+g-c=8*n+2 \/ exists l, x+g-c=8*n+4+2*l /\ 0<=l<=1)
    as [K|[K|(l & K & Q)]] by
    (destruct (Z_lt_ge_dec ((x+g-c) mod 8) 4); [lia|right; right;
       exists ((x+g-c) mod 8 / 2 - 2); lia]).
  - destruct (H (6*n) ltac:(lia) ltac:(lia) ltac:(lia)) as [B|A].
    + left. eapply downD; eauto; lia.
    + destruct (A 0) as (u & F). right. intro v. eexists. eapply D; eauto; lia.
  - destruct (Z_lt_ge_dec (3*(x+g-c)+4*(h-p)) (2*twice)).
    + left. eapply ghost; eauto; lia.
    + right. intro v. eexists. apply (M _ _ _ _ _ _ _ _ _ n); lia.
  - destruct (Z.eq_dec e 3).
    + destruct (H (6*n+4-4*l) ltac:(lia) ltac:(lia) ltac:(lia)) as [B|A].
      * left. apply (downR _ _ _ _ _ _ _ _ n l); auto; lia.
      * destruct (A 2) as (u & F). right. intro v. eexists.
        apply (Rw _ _ _ _ _ _ _ _ _ n l u); auto; lia.
    + right. intro v. eexists. apply (W _ _ _ _ _ _ _ _ _ n l); lia.
Qed.

Lemma test_bare x : x mod 2=0 -> test x rest.
Proof.
  remember (Z.to_nat x) as k eqn:E. revert x E.
  induction k as [k IH] using lt_wf_ind. intros x E P.
  unfold rest. rewrite const_unfold, const_unfold.
  apply test_cons; [lia|lia|].
  intros y Y L U. rewrite <-const_unfold. apply (IH (Z.to_nat y)); lia.
Qed.

Lemma test_fin r : Fin r -> forall x, x mod 2=0 -> test x r.
Proof.
  induction 1 as [|d g c [[e h p] t] D C0 I J K F IH]; intros x P.
  - now apply test_bare.
  - destruct (tail_fin _ _ _ _ F) as (E & _).
    apply test_cons; [lia|exact E|]. intros y Y _ _. exact (IH y Y).
Qed.

Inductive Past : tape -> Prop :=
| start : Past beginning
| more r t : Past r -> Round r t -> Past t.

Hypothesis first_fin : Fin beginning.
Lemma past_fin r : Past r -> Fin r.
Proof.
  induction 1; [exact first_fin|].
  eapply run_fin; [exact H0|auto|assumption].
Qed.

(* The mass of one starred row is 2g-d-c-6. It vanishes on the constant tail.
   Adjacent lower bounds can be carried along without computing a sum. *)
CoInductive Bound : Z -> Z -> tape -> Prop :=
| mass_row a m d g c r :
    d mod 2=1 -> c mod 2=1 -> 3<=d -> d-2<=g -> -1<=c -> d<=g+c -> a+1<=2*d ->
    2*d+3*a+2*c<=2*m+extra ->
    Bound c (m-(2*g-d-c-6)) r -> Bound a m (C d g c >> r).

Lemma tail_mass a m d g c r : Bound a m (C d g c >> r) ->
  d mod 2=1 /\ c mod 2=1 /\ 3<=d /\ d-2<=g /\ -1<=c /\ d<=g+c /\ a+1<=2*d /\
  2*d+3*a+2*c<=2*m+extra /\ Bound c (m-(2*g-d-c-6)) r.
Proof. intro B. clear - B. inversion B; subst. tauto. Qed.

Hypotheses (small : Bound bc 0 rest) (root_mass : Bound 0 mass beginning).

(* The additive error depends only on the last exit, not on the depth. *)
Lemma run_mass x v r t : Run x v r t -> 18<=x -> (v=0 \/ v=2) ->
  forall a m b, Bound a m r -> b<=dim r ->
  exists k, (k=3 \/ k=11) /\ Bound b (m+2*x+dim r+v+k) t.
Proof.
  induction 1; intros X V a m b B L; cbn [dim] in *;
    destruct (tail_mass _ _ _ _ _ _ B) as (O1 & O2 & D0 & G & C0 & GC & A0 & I & F);
    destruct (tail_mass _ _ _ _ _ _ F) as (O3 & O4 & E & Y & P & YP & A1 & J & T).
  - destruct (IHRun ltac:(lia) ltac:(lia) _ _ e F (Z.le_refl _)) as (k & K & U).
    exists k. split; [assumption|]. apply mass_row; [lia..|].
    applys_eq U; cbn [dim]; lia.
  - exists 11. split; [auto|]. apply mass_row; [lia..|]. applys_eq T; lia.
  - assert (E5:5<=e) by lia.
    exists 3. split; [auto|]. apply mass_row; [lia..|].
    apply mass_row; [lia..|]. applys_eq T; lia.
  - destruct (IHRun ltac:(lia) ltac:(lia) _ _ (e-2*l) F ltac:(cbn [dim]; lia)) as (k & K & U).
    exists k. split; [assumption|]. apply mass_row; [lia..|].
    applys_eq U; cbn [dim]; lia.
Qed.

Definition cap r := match r with C d g _ >> _ => 5001*(d+g) end.
Lemma front r t m : Round r t -> Bound 0 m r -> 100000000<=dim r ->
  100000000<=dim t /\ cap r+1000*(5*dim r+11)<=cap t.
Proof.
  unfold Round. remember (drive r) as x. remember 0 as v.
  intros T. destruct T; subst x v; cbn [drive dim cap] in *; intros K Hn;
    destruct (tail_mass _ _ _ _ _ _ K) as (_ & _ & _ & _ & _ & _ & _ & _ & L);
    apply tail_mass in K; apply tail_mass in L; split; lia.
Qed.

Definition bounds m d g c e h p f :=
  1000000 <= 2*d+g-c /\
  2100000 <= 6*d+3*g+3*c-2*e /\
  8500000 <= 30*d+15*g+21*c+12*e-4*h-4*p-8*f /\
  35000000 <= 154*d+157*g+55*c+52*e+68*h-4*p-32*m.
Definition safe m r :=
  match r with C d g c >> C e h p >> t => bounds m d g c e h p (dim t) end.

Lemma keep {r s m} k :
  Round r s -> 100000000<=dim r -> 1000*m<=cap r ->
  Bound 0 m r -> safe m r -> k<=11 -> safe (m+5*dim r+k) s.
Proof.
  destruct r as [[d g c] [[e h p] [[f i q] [[j l w] t]]]].
  unfold Round. cbn [drive dim cap safe]. unfold bounds.
  intros H F L B I K.
  do 4 match type of B with Bound _ _ (_ >> _) =>
      let G:=fresh in apply tail_mass in B; destruct B as (G & ? & ? & ? & ? & ? & ? & ? & B)
  end.
  destruct (view H ltac:(lia)).
  3: match goal with
     | T : Run _ _ _ _ |- _ => destruct (view T ltac:(lia))
     end.
  5: match goal with
     | T : Run _ _ (C f i q >> _) _ |- _ =>
       pose proof (third T ltac:(lia) ltac:(lia))
     end.
  all: cbn [safe dim]; unfold bounds; repeat split; lia.
Qed.

Hypothesis first_safe :
  100000000<=dim beginning /\ 1000*mass<=cap beginning /\ safe mass beginning.

Lemma past_safe r : Past r ->
  100000000<=dim r /\ exists m, Bound 0 m r /\ 1000*m<=cap r /\ safe m r.
Proof.
  induction 1 as [|r t H [A [m [B [F I]]]] T].
  - split; [apply first_safe|]. exists mass. intuition.
  - destruct (front r t m T B A) as [Y K]. split; [exact Y|].
    assert (X: drive r=2*dim r) by (destruct r as [[d g c] u]; reflexivity).
    destruct (run_mass _ _ _ _ T ltac:(lia) ltac:(lia) _ _ 0 B ltac:(lia)) as (k & L & U).
    exists (m+5*dim r+k). split; [applys_eq U; lia|].
    split; [lia|]. apply (keep k T A F B I). lia.
Qed.

Theorem root_guard d g c t : Past (C d g c >> t) -> 1000000<=2*d+g-c.
Proof.
  intro H. destruct (past_safe _ H) as (_ & m & _ & _ & I).
  destruct t as [[e h p] t]. exact (proj1 I).
Qed.

(* Newest call first. The stored source is the last actual output,
   before any W shifts by its left neighbour. *)
Inductive Log : list event -> tape -> Prop :=
| seed : Log [] rest
| fire h r t x v :
    Log h r -> floorX<=x -> x mod 2=0 -> (v=0 \/ v=2) ->
    Run x v r t -> Log (Call x v r :: h) t.

Lemma rebase x v d g c t u a b :
  Run x v (C d g c >> t) u -> Run (x+b) v (C a (g-b) c >> t) u.
Proof.
  inversion 1; subst.
  - eapply D; [| |eassumption]; lia.
  - apply M; lia.
  - apply W; lia.
  - eapply Rw; [| | | |eassumption]; lia.
Qed.

Lemma log_mass h r : Log h r ->
  exists a m, Bound a m r /\ -1<=a.
Proof.
  induction 1 as [|h r t x v L [a [m [B F]]] X E V R0].
  - exists bc,0. split; [exact small|lia].
  - destruct (run_mass _ _ _ _ R0 ltac:(lia) V a m (-1) B)
      as (k & _ & K).
    + destruct r as [[d g c] t0]. apply tail_mass in B. cbn [dim]. lia.
    + eauto 6 using Z.le_refl.
Qed.

(* Live carries unscaled integer inputs. Need includes the M endpoint,
   with all inputs multiplied by two to represent its possible half. *)
Inductive Live : Z -> tape -> Prop :=
| primary r : Past r -> Live (drive r) r
| viaD x d g c t n : Live x (C d g c >> t) ->
    lowG<=x+g-c -> x+g-c=8*n -> Live (6*n) t
| viaR x d g c e h p t n l : Live x (C d g c >> C e h p >> t) ->
    lowG<=x+g-c -> x+g-c=8*n+4+2*l -> 0<=l<=1 -> e=3 ->
    Live (6*n+4-4*l) (C e h p >> t).

Inductive Need : Z -> tape -> Prop :=
| askD x d g c t n : Live x (C d g c >> t) ->
    lowG<=x+g-c -> x+g-c=8*n -> Need (12*n) t
| askR x d g c e h p t n l : Live x (C d g c >> C e h p >> t) ->
    lowG<=x+g-c -> x+g-c=8*n+4+2*l -> 0<=l<=1 -> e=3 ->
    Need (12*n+8-8*l) (C e h p >> t)
| askM x d g c t n : Live x (C d g c >> t) ->
    lowG<=x+g-c -> x+g-c=8*n+2 -> Need (12*n+3) t.

Lemma needs x r : Need x r -> 2*floorX<=x.
Proof. destruct 1; lia. Qed.

Lemma coverage {x t} : Live x t -> (Past t /\ x=drive t) \/ Need (2*x) t.
Proof.
  destruct 1; [auto|right|right].
  - replace (2*(6*n)) with (12*n) by lia. eapply askD; eassumption.
  - replace (2*(6*n+4-4*l)) with (12*n+8-8*l) by lia. eapply askR; eassumption.
Qed.

Lemma steps (H:forall x r, Need x r -> twice<=x+2*gap r) r :
  Past r -> exists t, Round r t /\ Past t.
Proof.
  intros P. assert (~Bad (drive r) r).
  { intro B. assert (L:Live (drive r) r) by (apply primary; assumption).
    generalize dependent (drive r). clear P. intros x B0 L0. induction B0.
    - destruct (coverage L0) as [[T X]|T].
      + pose proof (root_guard _ _ _ _ T). cbn [drive] in X. lia.
      + specialize (H _ _ T). cbn [gap] in H. lia.
    - specialize (H _ _ (askM _ _ _ _ _ n L0 H0 H1)). cbn [gap] in H. lia.
    - apply IHB0. eapply viaD; eassumption.
    - apply IHB0. eapply viaR; eassumption. }
  assert (E : drive r mod 2=0) by (destruct r as [[d g c] t]; cbn [drive]; lia).
  destruct (test_fin _ (past_fin _ P) _ E) as [B|T]; [tauto|].
  destruct (T 0) as [t R]. exists t. split; [exact R|exact (more _ _ P R)].
Qed.
Record sound : Prop := {
  mass_step : forall x v r t, Run x v r t -> 18<=x -> (v=0 \/ v=2) ->
    forall a m b, Bound a m r -> b<=dim r ->
    exists k, (k=3 \/ k=11) /\ Bound b (m+2*x+dim r+v+k) t;
  mass_log : forall h r, Log h r -> exists a m, Bound a m r /\ -1<=a;
  mass_tail : forall a m d g c r, Bound a m (C d g c >> r) ->
    d mod 2=1 /\ c mod 2=1 /\ 3<=d /\ d-2<=g /\ -1<=c /\ d<=g+c /\ a+1<=2*d /\
    2*d+3*a+2*c<=2*m+extra /\ Bound c (m-(2*g-d-c-6)) r;
  guard : forall d g c t, Past (C d g c >> t) -> 1000000<=2*d+g-c;
  capped : forall r, Past r ->
    100000000<=dim r /\ exists m, Bound 0 m r /\ 1000*m<=cap r /\ safe m r;
  reached : forall r, Past r -> Fin r;
  peels : forall d g c r, Fin (C d g c >> r) ->
    3<=d /\ -1<=c /\ d mod 2=1 /\ g mod 2=1 /\ c mod 2=1 /\ Fin r;
  sent : forall x r, Need x r -> 2*floorX<=x;
  progress : (forall x r, Need x r -> twice<=x+2*gap r) ->
    forall r, Past r -> exists t, Round r t /\ Past t
}.
Lemma apply_all : sound.
Proof.
  constructor; [exact run_mass|exact log_mass|exact tail_mass|exact root_guard|
    exact past_safe|exact past_fin|exact tail_fin|exact needs|exact steps].
Qed.
End Rules.

Arguments view {_ _ _ _ _ _ _ _ _ _ _ _}.
Arguments third {_ _ _ _ _ _ _ _ _ _ _ _}.
Arguments D {_ _}.
Arguments M {_ _}.
Arguments W {_ _}.
Arguments Rw {_ _}.
Arguments fin_cons {_ _ _}.
Arguments fin_bare {_ _ _}.
Arguments mass_row {_}.
Arguments start {_ _ _}.
Arguments more {_ _ _}.
Arguments seed {_ _ _ _ _ _}.
Arguments fire {_ _ _ _ _ _}.
Arguments primary {_ _ _}.
Arguments viaD {_ _ _}.
Arguments viaR {_ _ _}.
Arguments askD {_ _ _}.
Arguments askR {_ _ _}.
Arguments askM {_ _ _}.
Arguments mass_step {_ _ _ _ _ _ _ _}.
Arguments mass_log {_ _ _ _ _ _ _ _}.
Arguments mass_tail {_ _ _ _ _ _ _ _}.
Arguments guard {_ _ _ _ _ _ _ _}.
Arguments capped {_ _ _ _ _ _ _ _}.
Arguments reached {_ _ _ _ _ _ _ _}.
Arguments peels {_ _ _ _ _ _ _ _}.
Arguments sent {_ _ _ _ _ _ _ _}.
Arguments progress {_ _ _ _ _ _ _ _}.
(* One write gives both the lower bound for the next saved row and
   the bound on the amount chargeable to this row. *)
Lemma write_bound {low twice start extra d g c main h r x v t}
    (OK:sound low twice start extra d g c main) :
  Log low twice start d g c h r -> Run low twice x v r t -> 0<=v ->
  x+dim r<=2*dim t /\ low-2<=2*dim t.
Proof.
  intros H S V. destruct (mass_log OK _ _ H) as (i & m & B & _).
  destruct S; apply (mass_tail OK) in B;
    destruct B as (_&_&_&_&F&G&_&_&B); apply (mass_tail OK) in B;
    cbn [dim]; lia.
Qed.
End Sweep.

Module Clock27.
Import Individual62 Lia ZArith Star27.
Export Sweep.
Local Open Scope Z_scope.
Notation Run := (Sweep.Run 150 300).
Notation Round := (Sweep.Round 150 300).
Notation Fin := (Sweep.Fin 13 11 3).
Notation Bound := (Sweep.Bound 42).
Notation Past := (Sweep.Past 150 300 base).
Notation Log := (Sweep.Log 150 300 108 13 11 3).
Notation Live := (Sweep.Live 150 300 base).
Notation Need := (Sweep.Need 150 300 base).
Lemma blank_mass : Bound 3 0 blank.
Proof.
  cofix IH. unfold blank. rewrite const_unfold. unfold A at 1.
  apply mass_row; [lia..|exact IH].
Qed.
Lemma correct : sound 150 300 108 42 13 11 3 base.
Proof.
  apply (apply_all _ _ _ _ _ _ _ _ 1044813562); try lia.
  - apply fin_cons; [lia..|apply fin_bare].
  - exact blank_mass.
  - apply mass_row; [lia..|exact blank_mass].
  - unfold base, blank. rewrite const_unfold, const_unfold. unfold A, cap, safe, bounds, dim.
    repeat split; lia.
Qed.
Notation run_mass := (mass_step correct).
Notation tail_mass := (mass_tail correct).
Notation log_mass := (mass_log correct).
Notation past_safe := (capped correct).
Notation root_guard := (guard correct).
Notation needs := (sent correct).
Notation rebase := (Sweep.rebase 150 300 13 11 3).
End Clock27.

Module Physical.
Import Individual62 Machine27 Lia ZArith.

(* Zero delay is permitted precisely when the preceding Link was lifted. *)
Lemma wrap {v s y e g t} n : Link v s y -> s<=e -> Delay y e (ones g t) ->
  exists z, V (twos (n*2+(2-s)) v) (sep z) /\
    Delay z (e-s) (ones (n*3+(1-s)+g) t).
Proof.
  intros L S H. destruct e; [|eapply wrapped; eassumption].
  rewrite twos_add. destruct L as [|x a K]; [lia|].
  eexists; split; [apply twos_now,w2,v2; exact K|].
  rewrite <- Nat.add_assoc, <- ones_add. apply delay_ones. exact (delay_one H).
Qed.
Lemma pass {v s y} e g t n : Link v s y -> s<=e -> Delay y e (ones g t) ->
  Delay (twos (n*2+(1+s)) v) (e+(1-s)) (ones (n*3+(1+s*2)+g) t).
Proof.
  intros L S H. destruct e; [|eapply straight; eassumption].
  rewrite twos_add, <- Nat.add_assoc, <- ones_add.
  destruct L as [|x a K]; [lia|]. rewrite Nat.add_1_r. apply twos_wait.
  eapply wait; [apply v2; exact K|]. exact (delay_one H).
Qed.

Import Star27.
Local Open Scope Z_scope.
Local Notation z := Z.of_nat.

CoInductive Tail : side -> nat -> nat -> Star27.tape -> Prop :=
| link u c s v y e h t p q r a b f :
    Fee u c v -> Link v s y -> (s<=e)%nat ->
    Delay y e (ones h t) -> Tail t p q r ->
    a=2*z e+3-2*z s -> b=2*z h+1+2*z q-2*z s -> f=2*z p+1-2*z q ->
    Tail u c s (C a b f >> r).
Inductive View (i:nat) (y:side) : Star27.tape -> Prop :=
| view d g t c s r a b f :
    (i<=d)%nat -> Delay y d (ones g t) -> Tail t c s r ->
    a=2*z d+3-2*z i -> b=2*z g+1+2*z s-2*z i -> f=2*z c+1-2*z s ->
    View i y (C a b f >> r).
Inductive Input (x:Z) : Star27.tape -> side -> Prop :=
| input u c s r a b f n :
    Tail u c s r -> f=2*z c+1-2*z s -> x+b-f=2*(z n-z c)+4*z s ->
    Input x (C a b f >> r) (P n u).

Lemma attach32 u c v s y r :
  Fee u c v -> Link v s y -> View s y r -> Tail u c s r.
Proof. intros F L K. destruct K. econstructor; eassumption. Qed.

Lemma input1 u c s r a b f n x :
  Tail u c s r -> f=2*z c+1-2*z s -> (1<=n)%nat -> x+b-f=2*(z n-1-z c)+4*z s ->
  Input x (C a b f >> r) (S1 >> ones n u).
Proof.
  intros K E N Z0. destruct n; [lia|]. change (Input x (C a b f >> r) (Machine27.P n u)).
  eapply input; [exact K|exact E|lia].
Qed.

Lemma implements32 x v r t : Sweep.Run 24 47 x v r t ->
  forall i w, (i<=1)%nat -> v=2-2*z i -> Input x r w -> View i w t.
Proof.
  induction 1; intros i w I G N;
    inversion N as [U k s rs a b f B T K Z0]; subst w rs a b f;
    inversion T as [U0 k0 s0 lft y m j last p0 q rest a0 b0 f0 F L J Y R E Hh P0]; subst U0 k0 s0 rest;
    assert (S0:(s<=1)%nat) by (inversion L; lia).
  3,4: set (u0:=Z.to_nat n); set (k0:=(u0*2+(1-s))%nat); set (l0:=Z.to_nat l);
    destruct (wrap u0 L J Y) as (z0 & A & A0);
    replace (u0*2+(2-s))%nat with (S k0) in A by (unfold k0; lia);
    destruct (wrap_head k0 l0 _ _ _ _ ltac:(unfold l0; lia) F A A0)
      as (a1 & a2 & A1 & F1 & D1);
    replace B with (k+(l0+k0*2))%nat by (unfold k0,l0,u0; lia).
  - set (u0:=Z.to_nat (n-z s)).
    pose proof (pass _ _ _ u0 L J Y) as A.
    replace (u0*2+(1+s))%nat with (S (u0*2+s)) in A by lia.
    replace B with (k+(u0*2+s)*2)%nat by (unfold u0; lia).
    eapply view; [|exact (low_even _ _ _ _ F)| | | | ]; try (unfold u0; lia).
    eapply attach32; [apply paid; exact A|apply live|].
    eapply IHRun; [lia|reflexivity|]. eapply input1; [exact R|exact P0|lia|unfold u0; lia].
    all: unfold u0; lia.
  - set (u0:=Z.to_nat (n-z s)).
    pose proof (pass _ _ _ u0 L J Y) as A.
    replace (u0*2+(1+s))%nat with (S (u0*2+s)) in A by lia.
    replace B with (k+(1+(u0*2+s)*2))%nat by (unfold u0; lia).
    eapply view; [|exact (low_odd _ _ _ _ F A)|exact R| | | ]; unfold u0; lia.
  - eapply view; [|exact A1| | | | ]; try (unfold k0,l0,u0; lia).
    eapply link; [exact F1|apply live| |exact D1|exact R| | | ]; unfold l0,u0; lia.
    all: unfold k0,l0,u0; lia.
  - replace (m-s)%nat with O in D1 by lia.
    inversion D1 as [w0 w1 A2|]; subst w0 w1.
    eapply view; [|exact A1| | | | ]; try (unfold k0,l0,u0; lia).
    eapply attach32; [exact F1|apply lifted; exact A2|].
    eapply IHRun; [lia|reflexivity|]. eapply input1; [exact R|exact P0| | ]; unfold l0,u0; lia.
    all: unfold k0,l0,u0; lia.
Qed.

Lemma round32 {r t w} : Sweep.Round 24 47 r t -> View 1 w r ->
  exists y, View 1 y t /\ root w -[Machine27.machine27]->+ root y.
Proof.
  intros H A. destruct A as [d g u c s rs a b f N K T D G F].
  eexists; split; [|exact (round _ _ _ _ K)].
  eapply implements32; [exact H|lia|reflexivity|].
  eapply input; [exact T|exact F|cbn [drive]; lia].
Qed.

Fixpoint sweep (fuel:nat) (x v:Z) (r:Star27.tape) : option Star27.tape :=
  match fuel, r with
  | O, _ => None
  | S m, C d g c >> C e h p >> t =>
    let z:=x+g-c in let n:=z/8 in let k:=z mod 8 in
    if z <? 24 then None else
    if k =? 0 then
      option_map (fun u => C (4*n+c+v) (4*n+c+v) e >> u)
        (sweep m (6*n) 0 (C e h p >> t)) else
    if k =? 2 then
      if 94 <=? 3*z+4*(h-p) then Some (C (4*n+1+c+v+e) (4*n+1+c+v+h+6*n+4) p >> t) else None else
    let l:=(k-4)/2 in
    if k =? 4+2*l then
      if 3 <? e then Some (C (4*n+2+c+v+2*l) (4*n+2+c+v+6*l) (1-2*l) >>
          C (e-2) (h+6*n+4-4*l) p >> t) else
      if 3 =? e then
        option_map (fun u => C (4*n+2+c+v+2*l) (4*n+c+v+6*l) (e-2*l) >> u)
          (sweep m (6*n+4-4*l) 2 (C e h p >> t))
      else None
    else None
  end.

Lemma spec m x v r t : sweep m x v r=Some t -> Sweep.Run 24 47 x v r t.
Proof.
  revert x v r t. induction m as [|m IH]; [discriminate|].
  intros x v [[d g c] [[e h p] r]] t. cbn [sweep].
  set (z:=x+g-c). set (n:=z/8). set (k:=z mod 8).
  destruct (z <? 24) eqn:N; [discriminate|apply Z.ltb_ge in N].
  assert (D:z=8*n+k /\ 0<=k<8) by (unfold n,k; lia).
  destruct (k =? 0) eqn:K.
  - apply Z.eqb_eq in K. destruct (sweep _ _ _ _) eqn:E; [|discriminate].
    intros [= <-]. eapply Sweep.D with (n:=n); [exact N|unfold z in *; lia|eapply IH; exact E].
  - destruct (k =? 2) eqn:M.
    + destruct (94 <=? 3*z+4*(h-p)) eqn:B; [|discriminate].
      apply Z.leb_le in B. apply Z.eqb_eq in M. intros [= <-].
      apply Sweep.M with (n:=n); [exact N|unfold z in *; lia|exact B].
    + set (l:=(k-4)/2). destruct (k =? 4+2*l) eqn:L; [apply Z.eqb_eq in L|discriminate].
      assert (G:0<=l<=1) by lia. unfold z in N,D.
      destruct (3 <? e) eqn:A.
      * apply Z.ltb_lt in A. intros [= <-]. apply Sweep.W with (n:=n) (l:=l); lia.
      * destruct (3 =? e) eqn:B; [apply Z.eqb_eq in B|discriminate].
        destruct (sweep _ _ _ _) eqn:E; [|discriminate].
        intros [= <-]. eapply Sweep.Rw with (n:=n) (l:=l); try lia. eapply IH; exact E.
Qed.

Fixpoint replay (depth fuel:nat) (r:Star27.tape) : option Star27.tape :=
  match fuel with
  | O => Some r
  | S m => match sweep depth (drive r) 0 r with
           | Some t => replay depth m t
           | None => None
           end
  end.
Definition Prefix (depth:nat) (good:Star27.tape -> Prop) r :=
  exists n t, replay depth n r=Some t /\ good t.
Theorem begin_run depth steps w st finish (good:Star27.tape -> Prop) :
  View 1 w st -> replay depth steps st=Some finish -> good finish ->
  (forall r, good r -> exists t, Sweep.Round 24 47 r t /\ good t) ->
  ~halts Machine27.machine27 (root w).
Proof.
  intros V S G H. apply (progress_nonhalt Machine27.machine27
    (fun z => exists r x, Prefix depth good r /\ View 1 x r /\ z=root x)).
  - intros z0 (r & x & (n & u & R & Q) & K & ->).
    assert (T:exists t, Sweep.Round 24 47 r t /\ Prefix depth good t).
    { destruct n as [|n]; cbn [replay] in R.
      - injection R as ->. destruct (H _ Q) as (t & E & F).
        exists t. split; [exact E|exists O,t; auto].
      - destruct (sweep _ _ _ _) eqn:E; [|discriminate].
        eexists. split; [eapply spec; exact E|exists n,u; auto]. }
    destruct T as (t & L & U). destruct (round32 L K) as (y & N & M).
    exists (root y). split; [exists t,y;auto|exact M].
  - exists st,w. split; [exists steps,finish;auto|auto].
Qed.
End Physical.

Module Raw27.
Import Individual62 Machine27 Physical Star27 Clock27 Lia ZArith.
Local Open Scope Z_scope.
Definition start0 := C 17 17 1 >> C 11 33 3 >> blank.
Lemma tail_ok : Tail tail3 1 0 blank.
Proof.
  cofix IH. unfold blank. rewrite const_unfold.
  eapply link; [apply fee3|apply lifted; exact va|lia|exact da|exact IH|reflexivity..].
Qed.
Lemma start_ok : Physical.View 1 (P 15 tail3) start0.
Proof.
  unfold start0. eapply Physical.view with (s:=1%nat) (c:=1%nat); [|exact (low_even _ _ _ 7 fee3)| |reflexivity..].
  1: lia.
  eapply link with (h:=17%nat); [|apply live| |exact (delay_ones _ _ _ 12 da)|exact tail_ok|reflexivity..].
  2: lia.
  exact (paid _ _ _ (now _ _ (twos_now _ _ 3 (w2 _ _ (v2 _ _ va))))).
Qed.

Lemma launch : replay 3 24 start0 = Some base.
Proof. vm_compute. reflexivity. Qed.
Lemma relax x v r t : Run x v r t -> Sweep.Run 24 47 x v r t.
Proof.
  induction 1.
  - eapply Sweep.D; [| |eassumption]; lia.
  - eapply Sweep.M; [|eassumption|]; lia.
  - apply Sweep.W; lia.
  - eapply Sweep.Rw; [| | | |eassumption]; lia.
Qed.
Theorem from_needs :
  (forall x r, Need x r -> 300 <= x+2*gap r) -> ~halts machine27 c0.
Proof.
  intro K. eapply multistep_nonhalt; [exact init|].
  apply (begin_run _ _ _ _ _ Past start_ok launch start).
  intros r H. destruct (progress correct K r H) as [t [R T]].
  exists t. split; [now apply relax|exact T].
Qed.
End Raw27.

Module Series27.
Import Lia QArith Lqa Morphisms.
Local Open Scope Q_scope.

Definition ser := nat -> Q.
Definition constant (x:Q) : ser := fun i => match i with O => x | _ => 0 end.
Definition add (p q:ser) : ser := fun i => p i + q i.
Definition opp (p:ser) : ser := fun i => - p i.
Definition scale (x:Q) (p:ser) : ser := fun i => x*p i.
Definition delay (p:ser) : ser := fun i => match i with O => 0 | S n => p n end.
Definition tail (p:ser) : ser := fun i => p (S i).
Fixpoint mul (p q:ser) (i:nat) : Q :=
  match i with
  | O => p O * q O
  | S n => p O * q (S n) + mul (tail p) q n
  end.

Definition prefix n (p q:ser) := forall i, (i<n)%nat -> p i=q i.
Definition guarded (f:ser -> ser) := forall n p q, prefix n p q -> prefix (S n) (f p) (f q).

Lemma mul_prefix n p p' q q' : prefix n p p' -> prefix n q q' ->
  prefix n (mul p q) (mul p' q').
Proof.
  revert p p'. induction n; intros p p' A B i I; [lia|].
  destruct i; cbn [mul]; rewrite (A O ltac:(lia)), (B _ I); [reflexivity|].
  f_equal. apply IHn; unfold prefix, tail; intros; [apply A|apply B|]; lia.
Qed.

Fixpoint approx (f:ser -> ser) n :=
  match n with O => constant 0 | S i => f (approx f i) end.
Definition fixed f : ser := fun i => approx f (S i) i.

Lemma determined f n : guarded f -> forall k, (n<=k)%nat ->
  prefix n (approx f n) (approx f k).
Proof.
  intro G. induction n; intros k K; [intros i I; lia|].
  destruct k; [lia|]. apply G, IHn. lia.
Qed.
Lemma unfold_fixed f : guarded f -> forall i, fixed f i=f (fixed f) i.
Proof.
  intros G i. unfold fixed at 1. apply (G i (approx f i) (fixed f)); [|lia].
  intros j J. unfold fixed.
  symmetry. apply (determined f (S j) G i); lia.
Qed.

Definition one := constant 1.
Definition sub p q := add p (opp q).
Definition H_of a := delay (sub (constant (3#2)) a).
Definition Astep a :=
  add (constant (3#4)) (delay (scale (1#2) (mul a (sub one (H_of a))))).
Definition a := fixed Astep.
Definition H := H_of a.
Definition C := add (sub one (delay one)) (delay H).
Definition I := sub (sub (constant 11) (scale 13 H)) (scale 3 C).
Definition Jstep p j :=
  add (scale 4 (mul a p)) (delay (scale 2 (mul (mul a (sub one H)) j))).
Definition baselineJ p := fixed (Jstep p).
Definition J := baselineJ I.

Lemma Aguard : guarded Astep.
Proof.
  intros n p q P [|i] E; [reflexivity|].
  unfold Astep, add, scale. cbn [delay]. f_equal. f_equal.
  apply (mul_prefix n); [assumption| |lia].
  intros [|j] K; [reflexivity|]. unfold H_of, sub, add, opp. cbn [delay].
  rewrite (P j ltac:(lia)). reflexivity.
Qed.
Lemma Jguard p0 : guarded (Jstep p0).
Proof.
  intros n p q P [|i] E; [reflexivity|].
  unfold Jstep, add, scale. cbn [delay]. f_equal. f_equal.
  apply (mul_prefix n); [intros k _; reflexivity|assumption|lia].
Qed.

Definition same (p q:ser) := forall i, p i == q i.
Infix "≡" := same (at level 70).
#[global] Instance same_equiv : Equivalence same.
Proof.
  split; red; unfold same; intros; [reflexivity|symmetry; auto|].
  etransitivity; eauto.
Qed.
#[global] Instance add_respects : Proper (same ==> same ==> same) add.
Proof. intros p q A r s B i. unfold add. now rewrite (A i), (B i). Qed.
#[global] Instance opp_respects : Proper (same ==> same) opp.
Proof. intros p q A i. unfold opp. now rewrite (A i). Qed.
#[global] Instance mul_respects : Proper (same ==> same ==> same) mul.
Proof.
  intros p q A r s B i. revert p q A. induction i; intros; cbn [mul];
    rewrite (A O),(B _); [reflexivity|]. apply Qplus_comp; [reflexivity|].
  apply IHi. intros j. apply A.
Qed.
#[global] Instance delay_respects : Proper (same ==> same) delay.
Proof. intros p q A [|i]; [reflexivity|apply A]. Qed.
#[global] Instance const_respects : Proper (Qeq ==> same) constant.
Proof. intros x y A [|i]; [exact A|reflexivity]. Qed.

Lemma split_r p q i :
  mul p q (S i) == p (S i)*q O + mul p (tail q) i.
Proof.
  revert p. induction i; intros p; cbn [mul]; [unfold tail; ring|].
  rewrite (IHi (tail p)). unfold tail. ring.
Qed.

Lemma comm p q : mul p q ≡ mul q p.
Proof.
  intros i. revert p q. induction i; intros; [cbn [mul]; ring|].
  rewrite (split_r q p). cbn [mul]. rewrite (IHi (tail p) q). ring.
Qed.

Lemma dist_r p q r : mul (add p q) r ≡ add (mul p r) (mul q r).
Proof.
  intro i. revert p q. induction i; intros; unfold add at 2; cbn [mul]; [unfold add; ring|].
  change (tail (add p q)) with (add (tail p) (tail q)).
  rewrite (IHi (tail p) (tail q)). unfold add. ring.
Qed.
Lemma scaled {x p q} : mul (scale x p) q ≡ scale x (mul p q).
Proof.
  intro i. revert p. induction i; intros; unfold scale at 2; cbn [mul]; [unfold scale; ring|].
  change (tail (scale x p)) with (scale x (tail p)).
  rewrite (IHi (tail p)). unfold scale. ring.
Qed.

Lemma assoc p q r : mul p (mul q r) ≡ mul (mul p q) r.
Proof.
  intro i. revert p. induction i; intros; [cbn [mul]; ring|].
  assert (U: tail (mul p q) ≡ add (scale (p O) (tail q)) (mul (tail p) q)) by (intros k; reflexivity).
  cbn [mul]. rewrite (IHi (tail p)), (mul_respects _ _ U _ _ (reflexivity r) i),
    (dist_r _ _ _ i). unfold add. rewrite (scaled i). unfold scale, tail. ring.
Qed.

Definition zero := constant 0.
Definition L := delay one.
Lemma zero_mul p : mul (fun _ => 0) p ≡ (fun _ => 0).
Proof.
  intros i. induction i; [reflexivity|]. cbn [mul]. unfold tail. rewrite IHi. ring.
Qed.
Lemma const_mul x p : mul (constant x) p ≡ scale x p.
Proof.
  intros [|i]; [reflexivity|].
  change (x*p (S i)+mul (fun _ => 0) p i == x*p (S i)).
  rewrite (zero_mul p i). ring.
Qed.
Lemma delay_mul p : mul L p ≡ delay p.
Proof.
  intros [|i]; [reflexivity|].
  change (0*p (S i)+mul (constant 1) p i == p i).
  rewrite (const_mul 1 p i). unfold scale. ring.
Qed.

Lemma ser_ring : @ring_theory (nat -> Q) zero one add mul sub opp same.
Proof.
  constructor; try exact comm; try exact assoc; try exact dist_r.
  - intros p [|i]; unfold zero,add; cbn [constant]; ring.
  - intros p q i; unfold add; ring.
  - intros p q r i; unfold add; ring.
  - intros p i; unfold one; rewrite (const_mul 1 p i); unfold scale; ring.
  - intros p q i; reflexivity.
  - intros p [|i]; unfold zero,add,opp; cbn [constant]; ring.
Qed.
Lemma embedding : ring_morph zero one add mul sub opp same
  0 1 Qplus Qmult Qminus Qopp Qeq_bool constant.
Proof.
  constructor; try reflexivity.
  - intros x y [|i]; reflexivity.
  - intros x y [|i]; reflexivity.
  - intros x y i; rewrite (const_mul x _ i). destruct i; unfold scale; cbn [constant]; ring.
  - intros x [|i]; reflexivity.
  - intros x y E. apply const_respects, Qeq_bool_eq. assumption.
Qed.
Ltac ser_const t :=
  match t with
  | constant ?x => Qcst x
  | _ => NotConstant
  end.
Add Ring SeriesRing : ser_ring (morphism embedding, constants [ser_const]).
Definition ser_ring' : @ring_theory ser zero one add mul sub opp same := ser_ring.
Add Ring SeriesRing' : ser_ring' (morphism embedding, constants [ser_const]).

Declare Scope fps_scope.
Delimit Scope fps_scope with fps.
Infix "+" := add : fps_scope.
Infix "-" := sub : fps_scope.
Infix "*" := mul : fps_scope.
Notation "- p" := (opp p) : fps_scope.
Local Open Scope fps_scope.

Lemma Arec : a ≡ constant (3#4) + L*(constant (1#2)*(a*(one-H))).
Proof.
  rewrite (delay_mul _), (const_mul _ _). intro i.
  unfold a at 1. rewrite (unfold_fixed _ Aguard i). reflexivity.
Qed.

#[global] Instance sub_respects : Proper (same ==> same ==> same) sub.
Proof. unfold sub; intros x y X s t T. now rewrite X,T. Qed.

Lemma Hrec : H ≡ L*a*C.
Proof.
  assert (D : H ≡ L*(constant (3#2)-a)) by (rewrite delay_mul; reflexivity).
  assert (E : C ≡ one-L+L*H) by (rewrite delay_mul; reflexivity).
  rewrite D at 1. rewrite E.
  transitivity (L*a*(one-L+L*H) + constant 2*L*
    ((constant (3#4) + L*(constant (1#2)*(a*(one-H)))) - a)).
  - ring.
  - rewrite <- Arec. ring.
Qed.

Lemma baselineJ_ok P : (baselineJ P) ≡ a*(P+(baselineJ P)).
Proof.
  assert (R: (baselineJ P) ≡ constant 4*(a*P) + L*(constant 2*((a*(one-H))*(baselineJ P)))).
  { rewrite (const_mul _ _), delay_mul, (const_mul _ _).
    intro i. unfold baselineJ at 1. rewrite (unfold_fixed _ (Jguard P) i). reflexivity. }
  transitivity (constant (1#4)*(constant 4*(a*P) + L*(constant 2*((a*(one-H))*(baselineJ P))))
    + constant (3#4)*(baselineJ P)).
  - rewrite <- R. ring.
  - transitivity (a*P+a*(baselineJ P)); [rewrite Arec at 4|]; ring.
Qed.

Lemma Jrec : J ≡ a*(I+J).
Proof. apply baselineJ_ok. Qed.

End Series27.

Module Transfer27.
Import QArith Lqa.
Import Series27.
Local Open Scope Q_scope.
Local Open Scope fps_scope.
Local Notation c := constant.

Lemma plus_c x y : c (x+y) ≡ c x + c y.
Proof. intros [|i]; reflexivity. Qed.
Lemma minus_c x y : c (x-y) ≡ c x - c y.
Proof. intros [|i]; reflexivity. Qed.
Lemma times_c x y : c (x*y) ≡ c x * c y.
Proof. rewrite const_mul. intros [|i]; unfold scale; cbn [constant]; ring. Qed.
Ltac liftq := repeat first [rewrite plus_c | rewrite minus_c | rewrite times_c].

Definition V := L*(one-H).
Definition source x d v P := c x + H*c d + V*c v + L*P.
Definition project P d g f := a*(P+c g-H*c d-C*c f).
Definition unpaid gain k U := c gain + H*c (2*k) + U.
Definition tailP P w := P+(one-H)*c w.
Definition tau (l:Q) := (1-(11#2)*l)%Q.
Definition EW l := c (tau l)+c 2*H+a*(c (5*l)-H*c l-C*c (1-2*l)).
Definition ER l := c (tau l)+L*a*(c (5*l-2)-H*c l+C*c (2*l))+c 2*V.
Definition EM := c (5#2)*a.

Lemma initial P : project P 13 11 3 - J ≡ a*(P-J).
Proof.
  unfold project.
  transitivity (a*(P+I) - a*(I+J)).
  - rewrite <- Jrec. unfold I. rewrite <- !const_mul. ring.
  - ring.
Qed.

Lemma project_head x d v g f P :
  project (source x d v P) d g f ≡
    c ((3#4)*(x+g-f)) + L*a*tailP P ((1#2)*(x+g-f)+f+v).
Proof.
  unfold project,source,tailP,V. liftq.
  assert (E:C ≡ one-L+L*H) by (rewrite delay_mul; reflexivity).
  rewrite E.
  transitivity (a*(c x + c g - c f) + L*a*(P+(one-H)*(c f+c v))); [ring|].
  rewrite Arec at 1. ring.
Qed.

(* w already includes the extra v=0 or 2 carried in by the parent.
   e,g here are the saved values, k counts unabsorbed waits. *)
Lemma direct gain k y e w P :
  source (gain+y) e 0 (project P w w (e-2*k)) ≡
  unpaid gain k (c y+L*a*tailP P w).
Proof. unfold source,project,unpaid,tailP. liftq. rewrite Hrec. ring. Qed.

Lemma return2 gain k y e w P l :
  source (gain+y+tau l) e 2 (project P (w+l) (w+5*l-2) (e-2*k-2*l)) ≡
  unpaid gain k (c y+L*a*tailP P w) + ER l.
Proof. unfold source,project,unpaid,tailP,ER. liftq. rewrite Hrec. ring. Qed.

Lemma waiting gain k y w P l :
  unpaid (gain+y+tau l) (k+1) (project P (w+l) (w+5*l) (1-2*l)) ≡
  unpaid gain k (c y) + a*tailP P w + EW l.
Proof. unfold project,unpaid,tailP,EW. liftq. ring. Qed.

Definition endpoint T gain k y := unpaid gain k (c y)+T+c (5#2).
Lemma merging gain k y w P e g f :
  project P (w+e-2*k) (w+g+gain+y+(5#2)) f ≡
  project (endpoint (tailP P w) gain k y) e g f.
Proof. unfold project,endpoint,unpaid,tailP. liftq. ring. Qed.

Definition diff b := one-b*L.

Section Charge.
Variable baseJ : ser.
Definition cut b B lag base T E :=
  b*(B+lag*base-baseJ)+lag*(a*T+E).
Lemma wait_cut B lag base T l E :
  B+lag*(base+a*T+EW l+E)-baseJ ≡ cut one B lag base T (EW l+E).
Proof. unfold cut. ring. Qed.
Definition prior B lag base T := B+lag*(base+L*a*T)-baseJ.

Lemma cut_lower b B lag base T E :
  cut b B lag base T E ≡ b*prior B lag base T+lag*(diff b*a*T+E).
Proof. unfold cut, prior, diff. ring. Qed.

End Charge.

Lemma cut_shift b B lag base T E i :
  (cut J b B lag base T E) i ==
  (prior J B lag base T (S i) -
    (diff b*(B+lag*base-J))%fps (S i)+(lag*E)%fps i)%Q.
Proof.
  assert (K : L*cut J b B lag base T E ≡
    prior J B lag base T - diff b*(B+lag*base-J) + L*(lag*E)).
  { unfold diff,cut,prior. ring. }
  rewrite !delay_mul in K.
  exact (K (S i)).
Qed.

(* Delete the first position, so the old history B is empty. *)
Definition fee b (E:ser) k i := (E i+(diff b*(J-c 24-H*c (2*k)))%fps (S i))%Q.
Lemma cut_empty b x k T E i :
  cut J b zero one (c x+H*c (2*k)) T E i ==
  (prior J zero one (c x+H*c (2*k))%fps T (S i)+
    b i*(x-24)+fee b E k i)%Q.
Proof.
  rewrite cut_shift. unfold fee.
  assert (K : diff b*(zero+one*(c x+H*c (2*k))-J) ≡
    c (x-24) - L*(c (x-24)*b) - diff b*(J-c 24-H*c (2*k))).
  { unfold diff. liftq. ring. }
  rewrite (K (S i)). unfold sub,add,opp.
  rewrite (delay_mul _ (S i)), (const_mul 1 E i).
  change (delay (c (x-24)*b) (S i)) with ((c (x-24)*b) i).
  rewrite (const_mul _ b i). unfold scale. cbn [constant]. ring.
Qed.

Lemma fee_linear b E k i :
  fee b E k i == (E i+(diff b*(J-c 24))%fps (S i) -
    2*k*(diff b*H)%fps (S i))%Q.
Proof.
  assert (K: diff b*(J-c 24-H*c (2*k)) ≡ diff b*(J-c 24)-c (2*k)*(diff b*H)) by ring.
  rewrite (const_mul (2*k) (diff b*H)) in K.
  unfold fee. rewrite (K (S i)). unfold sub, add, opp, scale. ring.
Qed.

Definition stub x k := c x+H*c (2*k).
Definition charge b x d v i :=
  ((diff b i)*x+(diff b*H)%fps i*d+(diff b*V)%fps i*v)%Q.

Lemma charge_source b x d v P i :
  (diff b*source x d v P)%fps (S i) ==
    (charge b x d v (S i)+(diff b*P)%fps i)%Q.
Proof.
  assert (K:diff b*source x d v P ≡
    c x*diff b+c d*(diff b*H)+c v*(diff b*V)+L*(diff b*P))
    by (unfold source; ring).
  rewrite !const_mul,delay_mul in K.
  rewrite (K (S i)). unfold add,scale,charge. cbn [delay]. ring.
Qed.

Lemma charge_stub b x k i : (diff b*stub x k)%fps i ==
  (diff b i*x+(diff b*H)%fps i*(2*k))%Q.
Proof.
  assert (K:diff b*stub x k ≡ c x*diff b+c (2*k)*(diff b*H))
    by (unfold stub; ring).
  rewrite !const_mul in K.
  rewrite (K i). unfold add,scale. ring.
Qed.

Lemma at_shift {b B lag base T E P} :
  B+lag*base ≡ P -> forall i,
  cut J b B lag base T E i ==
  (prior J B lag base T (S i) + (diff b*J)%fps (S i) -
   (diff b*P)%fps (S i)+(lag*E)%fps i)%Q.
Proof.
  intros A i. rewrite cut_shift.
  assert (K:diff b*(B+lag*base-J) ≡ diff b*P-diff b*J) by (rewrite A; ring).
  rewrite (K (S i)). unfold sub,add,opp. ring.
Qed.

End Transfer27.

Module Birth27.
Import Lia ZArith QArith Lqa.
Local Open Scope Z_scope.
(* Corrected input X=x-24. On a fresh direct chain 8|X, X'=3X/4. *)
Inductive Age : Z -> Z -> Prop :=
| reset m : 8193<=2*m -> Age 0 (2*m)
| direct i k : Age i (8*k) -> Age (i+1) (6*k).

Lemma triple_odd i : 0<=i -> exists u, 3^i=2*u+1.
Proof.
  intro I. rewrite <- (Z2Nat.id i I). induction (Z.to_nat i) as [|n IH].
  - exists 0. reflexivity.
  - destruct IH as [u U]. exists (3*u+1). rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. lia.
Qed.

Lemma multiples {i x} : Age i x ->
  0<=i /\ exists k, 1<=k /\ x=2*3^i*k /\ 8193<=2*4^i*k.
Proof.
  induction 1 as [m M|i k H [I (a & A & B & C)]].
  - split; [lia|]. exists m. rewrite !Z.pow_0_r. lia.
  - destruct (triple_odd i I) as [u U].
    assert (P:exists b, a=4*b).
    { exists ((2*u+1)*k-u*(u+1)*a).
      assert (F: (2*u+1)*a=4*k) by (rewrite <-U; lia).
      pose proof (f_equal (Z.mul (2*u+1)) F). lia. }
    destruct P as [b ->]. split; [lia|]. exists b.
    rewrite !Z.pow_add_r by lia. rewrite !Z.pow_1_r. lia.
Qed.

Lemma levels {i x} : Age i x ->
   (i=0 /\ 8194<=x) \/ (i=1 /\ 6150<=x) \/ (i=2 /\ 4626<=x) \/
   (i=3 /\ 3510<=x) \/ (i=4 /\ 2754<=x) \/
   (i=5 /\ 2430<=x /\ (x mod 8=6 \/ 2916<=x)) \/
   (6<=i /\ 2916<=x).
Proof.
  intro H. destruct (multiples H) as (I & k & K & X & Y).
  destruct (Z_lt_ge_dec i 7).
  - assert (i=0 \/ i=1 \/ i=2 \/ i=3 \/ i=4 \/ i=5 \/ i=6) by lia.
    repeat match goal with P:_ \/ _ |- _ => destruct P end; subst i; try lia;
      destruct (Z.eq_dec k 5) as [->|NE]; try lia;
      subst x; do 5 right; left; repeat split; try lia; left; reflexivity.
  - assert (3^7<=3^i) by (apply Z.pow_le_mono_r; lia). nia.
Qed.

Lemma xmin {i x} : Age i x -> 2430<=x.
Proof. intro H. pose proof (levels H). lia. Qed.

Local Open Scope Q_scope.
Local Notation q := inject_Z.

(* Rounded down after each direct call. From age six, 3X suffices. *)
Definition floorY (i:Z) (x:Q) :=
  if Z.eqb i 0 then 6200 else if Z.eqb i 1 then 4650+x*(1#2) else
  if Z.eqb i 2 then 3487+x else if Z.eqb i 3 then 2615+3*x*(1#2) else
  if Z.eqb i 4 then 1961+2*x else if Z.eqb i 5 then 1470+5*x*(1#2) else 3*x.

Lemma floor_next i x y y' :
  (0<=i)%Z -> 0<=x -> floorY i x<=y -> 3*(y+x*(1#2))<=4*y' ->
  floorY (i+1) (3*x*(1#4))<=y'.
Proof.
  unfold floorY. intro I.
  assert (i=0%Z \/ i=1%Z \/ i=2%Z \/ i=3%Z \/ i=4%Z \/ i=5%Z \/ (6<=i)%Z) by lia.
  repeat match goal with P:_ \/ _ |- _ => destruct P end; try subst i;
    cbn [Z.eqb Z.add Pos.add Pos.eqb Pos.succ]; try (intros; lra).
  repeat match goal with
  | |- context [Z.eqb ?a ?b] => rewrite (proj2 (Z.eqb_neq a b) ltac:(lia))
  end. intros. lra.
Qed.

Lemma envelope {i x y} : Age i x -> floorY i (q x)<=y ->
  2430<=q x /\ 6200<=y /\ 8150<=y+q x*(1#4) /\
  ((x mod 8=6)%Z \/ 2754<=q x).
Proof.
  intro H. destruct (levels H) as
    [(-> & A)|[(-> & A)|[(-> & A)|[(-> & A)|[(-> & A)|[(-> & A & B)|(I & A)]]]]]].
  all: rewrite Zle_Qle in A.
  7: unfold floorY; repeat match goal with
     | |- context [Z.eqb ?a ?b] => rewrite (proj2 (Z.eqb_neq a b) ltac:(lia))
     end.
  6: destruct B as [B|B]; [|rewrite Zle_Qle in B].
  all: cbn [floorY Z.eqb Pos.eqb]; intro K; unfold inject_Z in *; repeat split; try lra;
    first [left; assumption|right; lra].
Qed.

Lemma restart {i x y} :
  Age i x -> floorY i (q x)<=y ->
  8193 <= (3#4)*(y+q x*(1#2))+(3#4)*q x+23 /\
  ((x mod 8=2)%Z -> 8193 <= (3#4)*(y+q x*(1#2))+(9#16)*q x+29).
Proof.
  intros H K. destruct (envelope H K) as (A & B & C & D).
  split; [lra|]. intro P. destruct D; [lia|lra].
Qed.

Definition span x y := 2430<=x /\ 6200<=y /\ 8150<=y+x*(1#4).
Definition q2 x y z := z+(1#2)*y-(1#8)*x.
Definition q3 x y z w := w+(1#2)*z-(1#8)*y-(1#8)*x.
Definition bed x y z := 6250<=z /\ 8400<=q2 x y z.
Definition ready x y z w := bed x y z /\
  6270+(3#32)*x<=w /\ 8450<=q3 x y z w.
Definition low3 x y w := (2967#3125)*x+(23#40)*y<=w.
Definition low4 x y z u := (667#500)*x+(2967#3125)*y+(23#40)*z<=u.

Local Ltac affine :=
  unfold ready, bed, span, low3, low4, q2, q3 in *;
  repeat match goal with H:_ /\ _ |- _ => destruct H end;
  repeat split; lra.

Lemma advance_ready {x y z w} : span x y -> bed x y z -> low3 x y w ->
  ready ((3#4)*x) ((3#4)*(y+(1#2)*x)) ((3#4)*q2 x y z)
    ((3#4)*(w+(1#2)*z-(1#8)*y-(1#16)*x)).
Proof. intros. affine. Qed.

Lemma wait_once {x y w y' z'} : span x y -> low3 x y w ->
  y<=y' -> w-5<=z' -> bed x y' z'.
Proof. intros. affine. Qed.

Lemma merge_once {x y z w u y' z' w'} :
  span x y -> bed x y z -> low3 x y w -> low4 x y z u ->
  (3#4)*(y+(1#2)*x)<=y' -> y'<=z+(3#8)*x+(3#4)*y+40 ->
  w-(3#32)*x+(3#8)*y-10<=z' -> u-(19#200)*x-(47#500)*y-10<=w' ->
  ready ((3#4)*x) y' z' w'.
Proof. intros. affine. Qed.

Lemma merge_twice {x y z u z' w'} :
  span x y -> bed x y z -> low4 x y z u ->
  (3#4)*q2 x y z<=z' -> u-(47#200)*x-(47#500)*y+(3#8)*z-30<=w' ->
  ready ((3#4)*x) ((3#4)*(y+(1#2)*x)) z' w'.
Proof. intros. affine. Qed.

Lemma repeated {x y z w} :
  8193<=x -> 6200<=y -> bed x y z -> low3 x y w -> ready x y z w.
Proof. intros. affine. Qed.

End Birth27.

Module Low27.
Import ZArith QArith Lqa.
Import Series27 Transfer27 Birth27.
Local Open Scope Q_scope.

Inductive Prepay : ser -> Prop :=
| none : Prepay zero
| later0 : Prepay (ER 0)
| later1 : Prepay (ER 1).
Inductive Wait : ser -> Prop :=
| early0 e : Prepay e -> Wait (add (EW 0) e)
| early1 e : Prepay e -> Wait (add (EW 1) e).
Inductive Delete : ser -> ser -> Prop :=
| pause e : Wait e -> Delete one e
| absorb : Delete a EM.

Local Notation "'c0' x" := (x O) (at level 10).
Local Notation "'c1' x" := (x 1%nat) (at level 10).
Local Notation "'c2' x" := (x 2%nat) (at level 10).
Local Notation "'c3' x" := (x 3%nat) (at level 10).
Local Notation "'c4' x" := (x 4%nat) (at level 10).

Lemma wait_coeff E : Wait E ->
  -(9#2)<=c0 E /\ (15#8)<=c1 E /\ -(27#8)<=c2 E /\
  -(17#8)<=q2 (c0 E) (c1 E) (c2 E).
Proof. destruct 1 as [e []|e []]; repeat split; vm_compute; discriminate. Qed.

Ltac coefficient t :=
  let v := eval vm_compute in (Qred t) in
  let U := fresh in assert (U:t==v) by (vm_compute; reflexivity); rewrite U; clear U.

Ltac fees :=
  cbv zeta; intros; unfold q2; rewrite !fee_linear;
  repeat match goal with
  | |- context [mul (diff ?b) ?p ?i] => coefficient (mul (diff b) p i)
  | |- context [EM ?i] => coefficient (EM i)
  end.

Lemma fee_bounds {b E k} : Delete b E -> 0<=k<=5 ->
  let f := fee b E k in
  1<=c0 f /\ 0<=c1 f /\ -5<=c2 f /\ -3<=q2 (c0 f) (c1 f) (c2 f).
Proof.
  destruct 1.
  - destruct (wait_coeff _ H0) as (A & B & D & F). unfold q2 in F.
    fees. repeat split; lra.
  - fees. repeat split; lra.
Qed.
Lemma reset_fee E : Wait E -> 23<=fee one E 0 O.
Proof. intro K. destruct (wait_coeff _ K) as (A & _). rewrite fee_linear. coefficient (mul (diff one) (sub J (constant 24)) 1%nat). lra. Qed.
Lemma absorb_fee : 29<=fee a EM 0 O.
Proof. vm_compute. discriminate. Qed.

Definition fresh x k T := prior J zero one (add (constant x) (mul H (constant (2*k)))) T.
Definition after b x k T E := cut J b zero one (add (constant x) (mul H (constant (2*k)))) T E.

Lemma fresh_x x k T : fresh x k T O == x-24.
Proof.
  unfold fresh,prior,zero,one,sub,add,opp. cbn [mul constant].
  coefficient (H O). coefficient (L O). coefficient (J O). ring.
Qed.

Lemma after_eq b x k T E i :
  after b x k T E i == fresh x k T (S i)+b i*(x-24)+fee b E k i.
Proof. apply cut_empty. Qed.

Lemma after_low b E x k T : Delete b E -> 0<=k<=5 -> 24<=x ->
  let r := fresh x k T in let s := after b x k T E in
  ready (c0 r) (c1 r) (c2 r) (c3 r) ->
  6200<=c1 s /\ bed (c0 s) (c1 s) (c2 s).
Proof.
  intros D K X. destruct (fee_bounds D K) as (A & B & F & G).
  cbv zeta. unfold ready,bed,q2,q3 in *. rewrite fresh_x.
  rewrite !after_eq.
  intros [[U V] [Y Z]]. destruct D;
    match goal with
    | |- context [one O] => coefficient (one O); coefficient (one 1%nat); coefficient (one 2%nat)
    | _ => coefficient (a O); coefficient (a 1%nat); coefficient (a 2%nat)
    end; repeat split; lra.
Qed.

Definition restart_ok (s:ser) :=
  8193<=c0 s /\ 6200<=c1 s /\ bed (c0 s) (c1 s) (c2 s).

Lemma restart_again {b E x k T} :
  Delete b E -> 0<=k<=5 ->
  let r := fresh x k T in
  restart_ok r -> low3 (c0 r) (c1 r) (c3 r) ->
  restart_ok (after b x k T E).
Proof.
  intros D K r [X [Y Z]] W. pose proof (repeated X Y Z W) as R.
  unfold r in X. rewrite fresh_x in X. split.
  - rewrite after_eq. pose proof (proj1 (fee_bounds D K)).
    unfold r in Y. destruct D; [coefficient (one O)|coefficient (a O)]; lra.
  - apply after_low; auto; lra.
Qed.

Lemma first_restart b E x T i m y :
  Delete b E -> Age i m -> floorY i (inject_Z m)<=y ->
  (b=a -> (m mod 8=2)%Z) ->
  let r := fresh x 0 T in
  c0 r == (3#4)*inject_Z m -> (3#4)*(y+(1#2)*inject_Z m)<=c1 r ->
  ready (c0 r) (c1 r) (c2 r) (c3 r) -> restart_ok (after b x 0 T E).
Proof.
  cbv zeta. intros D G F M X Y R. rewrite fresh_x in X.
  destruct (restart G F) as [A B]. split.
  - rewrite after_eq. destruct D.
    + coefficient (one O). pose proof (reset_fee _ H0). lra.
    + coefficient (a O). specialize (B (M eq_refl)). pose proof absorb_fee. lra.
  - destruct (envelope G F) as [U _]. apply after_low; auto; split || idtac; lra.
Qed.

Ltac short :=
  unfold charge;
  repeat match goal with
  | |- context [mul (diff ?b) ?p ?i] => coefficient (mul (diff b) p i)
  | |- context [diff ?b ?i] => coefficient (diff b i)
  | |- context [EM ?i] => coefficient (EM i)
  end.

Definition above1 X Y v k := source (X+24) 13 v (stub (Y+18-v) k).
Definition above2 X Y Z v u d k :=
  source (X+24) 13 v (source (Y+18-v) d u
    (stub (Z+(129#4)-(3#4)*d+(3#4)*v-u) k)).

Lemma wait_short {B base} T E X Y v k :
  Wait E -> 0<=v<=2 -> 0<=k ->
  same (add B (mul L base)) (above1 X Y v k) ->
  prior J B L base T 3%nat -5 <= cut J one B L base T E 2%nat.
Proof.
  intros W V K P. destruct (wait_coeff _ W) as (_ & F & _).
  rewrite (at_shift P), (delay_mul E 2%nat). cbn [delay].
  unfold above1. rewrite charge_source, charge_stub. short. lra.
Qed.

Lemma once_short B base T X Y v k :
  0<=X -> 0<=Y -> 0<=v<=2 -> 0<=k<=X*(1#4)+17 ->
  same (add B (mul L base)) (above1 X Y v k) ->
  let r := prior J B L base T in let s := cut J a B L base T EM in
  c1 s<=c2 r+(3#8)*X+(3#4)*Y+40 /\
  c3 r-(3#32)*X+(3#8)*Y-10<=c2 s /\
  c4 r-(19#200)*X-(47#500)*Y-10<=c3 s.
Proof.
  cbv zeta. intros A D V0 K P. rewrite !(at_shift P).
  rewrite !(delay_mul EM _). cbn [delay]. unfold above1.
  rewrite !charge_source,!charge_stub. short. repeat split; lra.
Qed.

Lemma twice_short B base T X Y Z v u d k :
  0<=X -> 0<=Y -> 0<=v<=2 -> 0<=u<=2 -> 0<=k ->
  X*(1#2)+19<=d<=X*(1#2)+34 ->
  same (add B (mul (mul L L) base)) (above2 X Y Z v u d k) ->
  prior J B (mul L L) base T 4%nat-(47#200)*X-(47#500)*Y+(3#8)*Z-30 <=
  cut J a B (mul L L) base T EM 3%nat.
Proof.
  intros A D V0 V1 K G P.
  rewrite (at_shift P). unfold above2.
  rewrite !charge_source,charge_stub. coefficient (mul (mul L L) EM 3%nat).
  short. lra.
Qed.

End Low27.

Module Cone27.
Import QArith Lqa Lia.
Import Series27 Transfer27 Birth27 Low27.
Local Open Scope Q_scope.

Definition pos (p:ser) := forall i, 0<=p i.
Lemma qplus x y : 0<=x -> 0<=y -> 0<=x+y.
Proof. intros; lra. Qed.
Lemma transfer p q : same p q -> pos p -> pos q.
Proof. intros A P i. rewrite <- (A i). apply P. Qed.
Lemma plus_pos p q : pos p -> pos q -> pos (add p q).
Proof. intros P Q0 i. unfold add. apply qplus; auto. Qed.
Lemma mul_pos p q : pos p -> pos q -> pos (mul p q).
Proof.
  intros P R i. revert p P. induction i; intros; cbn [mul].
  - apply Qmult_le_0_compat; auto.
  - apply qplus; [apply Qmult_le_0_compat; auto|].
    apply IHi. intros j. apply P.
Qed.
Lemma pos_tail p : pos p -> pos (tail p).
Proof. intros P i. apply P. Qed.
Lemma basic {p q} : 1<=p O -> pos p -> pos q -> forall i, q i<=mul p q i.
Proof.
  intros A P R i. pose proof (R i).
  assert (q i<=p O*q i) by nra.
  destruct i; cbn [mul]; auto. pose proof (mul_pos _ _ (pos_tail _ P) R i). lra.
Qed.
Lemma const_pos x : 0<=x -> pos (constant x).
Proof. intros X [|i]; [assumption|apply Qle_refl]. Qed.
Lemma lag_pos : pos L.
Proof. intros [|i]; [apply Qle_refl|apply (const_pos 1 ltac:(lra))]. Qed.

Fixpoint rise (n:nat) : Q :=
  match n with O => 9#4
  | S i => (if Nat.ltb i 6 then 127#100 else 151#100) * rise i end.
(* [j] weights is .92 * beta_(j+1). *)
Definition weights : ser := fun j => (23#25)*
  (match j with
   | O => 0 | 1%nat => 5#8 | 2%nat => 129#125 | 3%nat => 29#20
   | 4%nat => 37#20 | S (S (S (S (S k)))) => rise k
   end).

Lemma weights_pos : pos weights.
Proof.
  intros [|[|[|[|[|j]]]]]; try (vm_compute; discriminate).
  unfold weights. apply Qmult_le_0_compat; [lra|].
  induction j as [|j H0]; [cbn; lra|]. cbn [rise].
  apply Qmult_le_0_compat; [destruct (Nat.ltb j 6); lra|assumption].
Qed.

Local Open Scope fps_scope.
Definition test := one-L*weights.
Fixpoint power (u:nat) : ser :=
  match u with O => one | S j => power j*a end.
Definition Pass p := forall u, pos (test*(power u*p)).
Lemma pass_eq p q : p ≡ q -> Pass p -> Pass q.
Proof. intros E P u. eapply transfer; [|apply (P u)]; [rewrite E; reflexivity]. Qed.
Lemma pass_add p q : Pass p -> Pass q -> Pass (p+q).
Proof.
  intros P Q0 u. eapply transfer; [|apply plus_pos; [apply (P u)|apply (Q0 u)]].
  ring.
Qed.
Lemma pass_mul p q : Pass p -> pos q -> Pass (p*q).
Proof.
  intros P Q0 u. eapply transfer; [|apply mul_pos; [apply (P u)|exact Q0]]. ring.
Qed.
Lemma pass_a p : Pass p -> Pass (a*p).
Proof. intros P u. eapply transfer; [|apply (P (S u))]. cbn [power]. ring. Qed.

Lemma test0 p : Pass p -> pos (test*p).
Proof. intro P. eapply transfer; [|exact (P O)]. cbn [power]. ring. Qed.

Lemma step_pos p : Pass p -> forall i, (weights*p)%fps i<=p (S i).
Proof.
  intros P i. assert (K:test*p ≡ p-L*(weights*p)) by (unfold test; ring).
  rewrite delay_mul in K.
  pose proof (test0 _ P (S i)) as B. rewrite (K _) in B.
  unfold sub,add,opp in B. cbn [delay] in B. lra.
Qed.

Lemma pos_limited p q i : pos p -> (forall j, (j<=i)%nat -> 0<=q j) ->
  0<=(p*q)%fps i.
Proof.
  revert p. induction i; intros p P H0; cbn [mul].
  - apply Qmult_le_0_compat; auto.
  - apply qplus.
    + apply Qmult_le_0_compat; auto.
    + apply IHi; [now apply pos_tail|intros; apply H0; lia].
Qed.
Lemma pass_pos p : Pass p -> pos p.
Proof.
  intros P i. induction i using lt_wf_ind. destruct i.
  - pose proof (test0 _ P O) as B.
    change (0<= (1-0*weights O)%Q * p O)%Q in B. lra.
  - eapply Qle_trans; [|apply (step_pos _ P i)].
    apply pos_limited; [apply weights_pos|intros; apply H0; lia].
Qed.

Local Close Scope fps_scope.

Lemma pass_low p : Pass p ->
  low3 (p O) (p 1%nat) (p 3%nat) /\ low4 (p O) (p 1%nat) (p 2%nat) (p 4%nat).
Proof.
  intro P. pose proof (step_pos _ P 2%nat). pose proof (step_pos _ P 3%nat).
  unfold low3,low4. cbn [mul] in *. unfold tail,weights in *. split; lra.
Qed.

Definition deficit (f:ser) : ser := fun i => if Qle_bool 0 (f i) then 0 else -f i.
Lemma fill r f : Pass r -> 1<=r O ->
  exists t, Pass t /\ pos (add f t).
Proof.
  intros R K.
  assert (E:forall i, 0<=deficit f i /\ 0<=f i+deficit f i).
  { intro i. unfold deficit. destruct (Qle_bool 0 (f i)) eqn:B.
    - apply Qle_bool_iff in B. split; lra.
    - assert (~ 0<=f i) by (intro U; apply Qle_bool_iff in U; congruence).
      split; lra. }
  assert (D:pos (deficit f)) by (intro i; exact (proj1 (E i))).
  exists (mul r (deficit f)). split; [now apply pass_mul|].
  intro i. unfold add. pose proof (basic K (pass_pos r R) D i). specialize (E i). lra.
Qed.

Definition bottom (p:ser) := bed (p O) (p 1%nat) (p 2%nat).
Definition born (i x:Z) (p:ser) :=
  Age i x /\ p O == inject_Z x /\ floorY i (inject_Z x)<=p 1%nat /\ bottom p.

Lemma proj2_eq p :
  mul a p 2%nat == (3#4)*q2 (p O) (p 1%nat) (p 2%nat).
Proof.
  cbn [mul]. unfold tail,q2.
  coefficient (a O). coefficient (a 1%nat). coefficient (a 2%nat). ring.
Qed.

Lemma bottom_more p d : Pass d -> bottom p -> bottom (add p d).
Proof.
  intros P [A B]. pose proof (pass_pos _ P 2%nat).
  pose proof (pass_pos _ (pass_a _ P) 2%nat) as G. rewrite proj2_eq in G.
  unfold bottom,bed,add,q2 in *. split; lra.
Qed.

Lemma restart_more p d : Pass d -> restart_ok p -> restart_ok (add p d).
Proof.
  intros P [A [B D]]. split; [|split; [|now apply bottom_more]]; unfold add;
    pose proof (pass_pos _ P O); pose proof (pass_pos _ P 1%nat); lra.
Qed.
Lemma born_more i x p d : Pass d -> d O == 0 -> born i x p -> born i x (add p d).
Proof.
  intros P K [A [B [D G]]]. split; [assumption|]. split; [|split; [|now apply bottom_more]];
    unfold add; pose proof (pass_pos _ P 1%nat); lra.
Qed.

Local Open Scope fps_scope.

Theorem extend B lag T r :
  pos lag -> r ≡ B+lag*T-J -> Pass r -> 1<=r O ->
  exists u d, pos u /\ Pass d /\ d O == 0 /\
    B+lag*(constant (T O)+L*u)-J ≡ r+d.
Proof.
  intros A E P R.
  destruct (fill _ (tail T) P R) as (t & Pt & U).
  exists (tail T+t), (t*(lag*L)). split; [exact U|]. split.
  - apply pass_mul; [exact Pt|exact (mul_pos _ _ A lag_pos)].
  - split.
    + cbn [mul]. change (t O*(lag O*0) == 0)%Q. ring.
    + assert (F:T ≡ constant (T O)+L*tail T).
      { rewrite delay_mul. intros [|i]; unfold add; cbn [delay constant]; unfold tail; ring. }
      rewrite E. rewrite F at 3. ring.
Qed.

End Cone27.

Module Window27.
Import Lia ZArith QArith Lqa.
Import Series27 Transfer27 Birth27 Low27 Cone27.
Local Open Scope Q_scope.
Local Notation "'xx' p" := (p O) (at level 10).
Local Notation "'yy' p" := (p 1%nat) (at level 10).
Local Notation "'zz' p" := (p 2%nat) (at level 10).
Local Notation "'ww' p" := (p 3%nat) (at level 10).
Local Notation "'uu' p" := (p 4%nat) (at level 10).

Fixpoint lag n := match n with O => one | S O => L | S j => mul L (lag j) end.
Lemma lag_mul n f i :
  mul (lag n) f i == if Nat.ltb i n then 0 else f (i-n)%nat.
Proof.
  revert i. induction n; intros i.
  - rewrite Nat.sub_0_r. change (mul (constant 1) f i == f i).
    rewrite (const_mul 1 f i). unfold scale. ring.
  - destruct n; [rewrite (delay_mul _ i); destruct i; [reflexivity|cbn; rewrite Nat.sub_0_r; reflexivity]|].
    change (lag (S (S n))) with (mul L (lag (S n))).
    rewrite <- (assoc L _ _ i), (delay_mul _ i).
    destruct i; [reflexivity|apply IHn].
Qed.

Lemma cut_front b B base T E n : Delete b E -> 74<=xx T ->
  let p := prior J B (lag n) base T in let s := cut J b B (lag n) base T E in
  (forall j, (j<n)%nat -> s j == mul b p j) /\ mul b p n<=s n.
Proof.
  cbv zeta. intros D K. split.
  - intros j N. rewrite (cut_lower _ _ _ _ _ _ _ j). unfold add at 1.
    rewrite lag_mul, (proj2 (Nat.ltb_lt _ _) N). ring.
  - rewrite (cut_lower _ _ _ _ _ _ _ n). unfold add at 1.
    rewrite lag_mul,Nat.ltb_irrefl,Nat.sub_diag. unfold add at 1.
    cbn [mul]. destruct D.
    + destruct (wait_coeff _ H0) as (A & _).
      coefficient (diff one O). coefficient (a O). lra.
    + coefficient (diff a O). coefficient (a O). coefficient (EM O). lra.
Qed.

Definition Hist n B base (p:ser) :=
  match n with
  | 1%nat => exists v k, 0<=v<=2 /\ 0<=k<=xx p*(1#4)+17 /\
      same (add B (mul L base)) (above1 (xx p) (yy p) v k)
  | 2%nat => exists v t d k, 0<=v<=2 /\ 0<=t<=2 /\ 0<=k /\
      xx p*(1#2)+19<=d<=xx p*(1#2)+34 /\
      same (add B (mul (mul L L) base)) (above2 (xx p) (yy p) (zz p) v t d k)
  | _ => True end.

Lemma range_of {i m p} : born i m p -> span (xx p) (yy p).
Proof.
  intros [G [U [F D]]]. destruct (envelope G F) as (A & B & K & _).
  unfold span. repeat split; lra.
Qed.

Lemma wait_irregular n B base T E i m :
  Wait E -> 74<=xx T -> (0<n)%nat ->
  let p := prior J B (lag n) base T in
  Hist n B base p -> Pass p -> born i m p ->
  born i m (cut J one B (lag n) base T E).
Proof.
  intros W F N p U R G. set (s:=cut J _ _ _ _ _ _).
  destruct (cut_front _ B base _ _ n (pause _ W) F) as [A D]. fold p s in A,D.
  assert (H1 : mul one p ≡ p) by ring.
  assert (K: forall j, (j<=n)%nat -> p j<=s j).
  { intros j J0. rewrite <- (H1 j). destruct (Nat.eq_dec j n); [subst; assumption|].
    rewrite (A j ltac:(lia)). apply Qle_refl. }
  assert (Q:xx s==xx p) by (rewrite (A _ N); apply H1).
  pose proof (range_of G) as V0.
  destruct G as (L0 & X & Y & Z). pose proof (K 1%nat N).
  split; [assumption|]. split; [lra|]. split; [lra|].
  destruct (Nat.eq_dec n 1).
  - subst n. destruct U as (v & k & V1 & [J0 _] & P).
    pose proof (wait_short T _ _ _ _ _ W V1 J0 P) as Y2.
    change (ww p-5<=zz s) in Y2.
    pose proof (wait_once V0 (proj1 (pass_low _ R)) H0 Y2).
    unfold bottom,bed,q2 in *. split; lra.
  - pose proof (K 2%nat ltac:(lia)). unfold bottom,bed,q2 in *. split; lra.
Qed.
Lemma proj1_eq (p:ser) : mul a p 1%nat == (3#4)*(yy p+(1#2)*xx p).
Proof.
  cbn [mul]. unfold tail. coefficient (a O). coefficient (a 1%nat). ring.
Qed.
Lemma proj3_eq (p:ser) :
  mul a p 3%nat == (3#4)*(ww p+(1#2)*zz p-(1#8)*yy p-(1#16)*xx p).
Proof.
  cbn [mul]. unfold tail.
  coefficient (a O). coefficient (a 1%nat). coefficient (a 2%nat). coefficient (a 3%nat).
  ring.
Qed.

Definition lifted (p s:ser) :=
  xx s == (3#4)*xx p /\ (3#4)*(yy p+(1#2)*xx p)<=yy s /\
  ready (xx s) (yy s) (zz s) (ww s).

Lemma lift_long p (s:ser) :
  span (xx p) (yy p) -> bottom p -> low3 (xx p) (yy p) (ww p) ->
  (forall j, (j<3)%nat -> s j == mul a p j) ->
  mul a p 3%nat<=ww s -> lifted p s.
Proof.
  intros R G F A W. pose proof (advance_ready R G F).
  unfold lifted,ready,bed,q2,q3. rewrite (A O ltac:(lia)), (A 1%nat ltac:(lia)), (A 2%nat ltac:(lia)),
    proj1_eq,proj2_eq. rewrite proj3_eq in W. cbn [mul]. coefficient (a O).
  unfold ready,bed,q2,q3 in *. repeat split; lra.
Qed.

Lemma no_cut i m p : born i m p -> Pass p -> lifted p (mul a p).
Proof.
  intros R P. apply lift_long; try reflexivity.
  - exact (range_of R).
  - exact (proj2 (proj2 (proj2 R))).
  - exact (proj1 (pass_low _ P)).
  - apply Qle_refl.
Qed.

Lemma merge_irregular n B base T i m :
  74<=xx T -> (0<n)%nat ->
  let p := prior J B (lag n) base T in
  Hist n B base p -> Pass p -> born i m p ->
  lifted p (cut J a B (lag n) base T EM).
Proof.
  intros F N p U R G. set (s:=cut J _ _ _ _ _ _).
  destruct (cut_front _ B base _ _ n absorb F) as [A D]. fold p s in A,D.
  pose proof (range_of G) as V0. destruct G as (L0 & X & Y & Z).
  destruct (pass_low _ R) as [H3 H4].
  assert (K: forall j, (j<=n)%nat -> mul a p j<=s j).
  { intros j J0. destruct (Nat.eq_dec j n); [subst; assumption|].
    rewrite (A j ltac:(lia)). apply Qle_refl. }
  assert (Z0:xx s == (3#4)*xx p).
  { rewrite (A O N). reflexivity. }
  pose proof (K 1%nat N) as Z1. rewrite proj1_eq in Z1.
  destruct (Nat.eq_dec n 1) as [E1|E1].
  - subst n. destruct U as (v & k & V1 & J0 & P).
    destruct (once_short B base T (xx p) (yy p) v k
      (pass_pos _ R O) (pass_pos _ R 1%nat) V1 J0 P) as [G1 [G2 G3]].
    pose proof (merge_once V0 Z H3 H4 Z1 G1 G2 G3) as M.
    unfold lifted,ready,bed,q2,q3. rewrite Z0. exact (conj (Qeq_refl _) (conj Z1 M)).
  - pose proof (K 2%nat ltac:(lia)) as Z2. rewrite proj2_eq in Z2.
    destruct (Nat.eq_dec n 2) as [E2|E2].
    + subst n. destruct U as (v & t & d & k & V1 & V2 & J0 & K0 & P).
      pose proof (twice_short B base T _ _ _ _ _ _ _
        (pass_pos _ R O) (pass_pos _ R 1%nat) V1 V2 J0 K0 P) as F2.
      pose proof (merge_twice V0 Z H4 Z2 F2) as M.
      split; [assumption|]. split; [assumption|].
      unfold ready,bed,q2,q3. rewrite Z0, (A 1%nat ltac:(lia)), proj1_eq. exact M.
    + apply lift_long; auto; [intros; apply A|apply K]; lia.
Qed.

End Window27.

Module Replay27.
Import Individual62.
Import Lia ZArith QArith Lqa List.
Import Star27 Clock27 Series27 Transfer27 Birth27 Low27 Cone27 Window27 ListNotations.
Local Open Scope Q_scope.
Local Notation q := inject_Z.

Lemma first {x v t} : Run x v blank t -> (0<=v<=2)%Z ->
  (x+14<=2*dim t<=x+44)%Z.
Proof.
  unfold blank. rewrite const_unfold, const_unfold. unfold A.
  intros F V0. inversion F; subst; cbn [dim]; lia.
Qed.

Local Open Scope fps_scope.
Fixpoint replay h P :=
  match h with
  | [] => P
  | Call x v t :: h' => replay h' (source (q x) (q (dim t)) (q v) P)
  end.
Definition bill h := replay h zero.
Lemma lag_step n : lag (S n) ≡ lag n * L.
Proof. destruct n; [change (L ≡ one*L); ring|apply comm]. Qed.
Lemma replay_formula h P :
  replay h P ≡ bill h + lag (length h)*P.
Proof.
  unfold bill. induction h as [|[x v t] h IH] in P |- *; cbn [length replay].
  - change (P ≡ zero+one*P). ring.
  - rewrite (IH (source _ _ _ P)), (IH (source _ _ _ zero)), lag_step.
    unfold source. ring.
Qed.

Lemma measured baseJ h X k T :
  prior baseJ (bill h) (lag (length h)) (stub X k) T ≡
  replay h (stub X k + L*a*T)-baseJ.
Proof. rewrite replay_formula. reflexivity. Qed.

Lemma measured0 h X k :
  bill h + lag (length h)*stub X k ≡ replay h (stub X k).
Proof. symmetry. apply replay_formula. Qed.
Local Close Scope fps_scope.
Lemma source0 x d v P : source x d v P O == x.
Proof.
  unfold source,add. cbn [mul constant].
  coefficient (H O). coefficient (V O). coefficient (L O). ring.
Qed.
Lemma source1 x d v P : source x d v P 1%nat == (3#4)*d+v+P O.
Proof.
  unfold source,add. rewrite (delay_mul _ 1%nat).
  cbn [mul constant delay]. unfold tail.
  coefficient (H O). coefficient (V O). coefficient (H 1%nat). coefficient (V 1%nat). ring.
Qed.
Lemma source2 x d v P : source x d v P 2%nat == -(3#8)*d-(3#4)*v+P 1%nat.
Proof.
  unfold source,add. rewrite (delay_mul _ 2%nat).
  cbn [mul constant delay]. unfold tail. cbn [constant].
  coefficient (H 2%nat). coefficient (V 2%nat). ring.
Qed.
Lemma terminal0 {X k T} : add (stub X k) (mul (mul L a) T) O == X.
Proof.
  unfold stub,add. cbn [mul constant].
  coefficient (H O). coefficient (L O). ring.
Qed.

Lemma pair p x v y P :
  same p (sub (source x 13 v P) J) -> P O == y ->
  p O == x-24 /\ p 1%nat == y-18+v.
Proof.
  intros E F. rewrite (E O), (E 1%nat). unfold sub,add,opp.
  rewrite source0,source1. coefficient (J O). coefficient (J 1%nat). split; lra.
Qed.

Lemma triple p x v y d t z P :
  same p (sub (source x 13 v (source y d t P)) J) -> P O == z ->
  p O == x-24 /\ p 1%nat == y-18+v /\
  p 2%nat == z-(129#4)+(3#4)*d-(3#4)*v+t.
Proof.
  intros E F. destruct (pair _ _ _ y _ E (source0 _ _ _ _)) as [G B].
  split; [exact G|]. split; [exact B|]. rewrite (E 2%nat).
  unfold sub,add,opp. rewrite source2,source1. coefficient (J 2%nat). lra.
Qed.

Lemma hist1 B p x v X k T :
  0<=v<=2 -> 0<=k -> 4*k<=x+44 ->
  same (add B (mul L (stub X k))) (source x 13 v (stub X k)) ->
  same p (sub (source x 13 v (add (stub X k) (mul (mul L a) T))) J) ->
  Hist 1 B (stub X k) p.
Proof.
  intros V0 K D R E. destruct (pair _ _ _ X _ E (terminal0)) as [U Y].
  exists v,k. split; [assumption|]. split; [split; lra|]. rewrite R.
  unfold above1,source,stub.
  assert (A1:p O+24==x) by lra.
  assert (A2:p 1%nat+18-v==X) by lra. now rewrite A1,A2.
Qed.

Lemma hist2 B p x v y d t X k T :
  0<=v<=2 -> 0<=t<=2 -> 0<=k -> x+14<=2*d<=x+44 ->
  same (add B (mul (mul L L) (stub X k))) (source x 13 v (source y d t (stub X k))) ->
  same p (sub (source x 13 v (source y d t (add (stub X k) (mul (mul L a) T)))) J) ->
  Hist 2 B (stub X k) p.
Proof.
  intros V0 V1 K D R E. destruct (triple _ _ _ _ _ _ X _ E (terminal0)) as (U & Y & Z0).
  exists v,t,d,k. repeat split; try lra.
  rewrite R. unfold above2,source,stub.
  assert (A1:p O+24==x) by lra.
  assert (A2:p 1%nat+18-v==y) by lra.
  assert (A3:p 2%nat+(129#4)-(3#4)*d+(3#4)*v-t==X) by lra.
  now rewrite A1,A2,A3.
Qed.

Lemma lifted_first {x v t} : Run x v blank t -> (v=0 \/ v=2)%Z ->
  0<=q v<=2 /\ q x+14<=2*q (dim t)<=q x+44.
Proof.
  intros K V0. destruct (first K ltac:(lia)) as [A B].
  rewrite Zle_Qle,inject_Z_plus,inject_Z_mult in A,B.
  destruct V0 as [->| ->]; unfold inject_Z in *; repeat split; lra.
Qed.

Theorem remembered {h t} X k T : Log h t -> 0<=k -> 2*k<=q (dim t) ->
  Hist (length h) (bill h) (stub X k) (prior J (bill h) (lag (length h)) (stub X k) T).
Proof.
  intros R G K. pose proof (measured0 h X k) as A. pose proof (measured J h X k T) as P.
  destruct R as [|h r t y u R Y E U H1]; [constructor|].
  destruct R as [|h s r x v R N D V0 H2].
  - destruct (lifted_first H1 U).
    eapply hist1 with (x:=q y) (v:=q u) (T:=T); [assumption|assumption|lra|exact A|exact P].
  - destruct R; [|constructor].
    destruct (lifted_first H2 V0).
    eapply hist2 with (x:=q x) (v:=q v) (y:=q y) (d:=q (dim r)) (t:=q u) (T:=T);
      [assumption| |assumption|assumption|exact A|exact P].
    destruct U as [->| ->]; unfold inject_Z; split; lra.
Qed.

End Replay27.

Module Entry27.
Import Individual62.
Import Lia ZArith QArith Lqa List.
Import Star27 Clock27 Series27 Transfer27 Birth27 Low27 Cone27 Window27 Replay27 ListNotations.
Local Open Scope Q_scope.
Local Notation q := inject_Z.

Definition known p := Pass p /\ exists i m, born i m p.
Definition opening p s := Pass s /\ lifted p s.

Lemma minimum p : known p -> 2430<=p O /\ 6200<=p 1%nat.
Proof.
  intros [_ (i & m & R)]. destruct (range_of R) as (A & B & _). auto.
Qed.
Lemma lift_min p s : known p -> opening p s -> 3645#2 <= s O.
Proof. intros K [_ [E U]]. destruct (minimum _ K). lra. Qed.

Lemma start p : known p -> opening p (mul a p).
Proof.
  intros [R (i & m & G)]. split; [apply pass_a|eapply no_cut]; eauto.
Qed.
Lemma continued p s i k : born i (8*k) p -> lifted p s -> born (i+1) (6*k) s.
Proof.
  intros (G & E & F & B) (U & V0 & W).
  destruct (multiples G) as [I0 _]. pose proof (xmin G) as A.
  assert (N: q 0<=q (8*k)) by (rewrite <- Zle_Qle; lia).
  assert (K: q (6*k) == 3*q (8*k)*(1#4)).
  { rewrite !inject_Z_mult. unfold inject_Z. ring. }
  split; [apply Birth27.direct; assumption|]. split; [lra|]. split.
  - pose proof (floor_next i _ _ (s 1%nat) I0 N F ltac:(lra)) as D.
    unfold floorY in *. repeat match goal with
    | |- context [if ?e then _ else _] => destruct e end; lra.
  - exact (proj1 W).
Qed.
Lemma take_D p s x n :
  known p -> opening p s -> p O == q (x-24) -> (x+11-3=8*n)%Z ->
  known s.
Proof.
  intros [_ (i & m & G)] [R D] E K. split; [exact R|].
  assert (m=x-24)%Z by (apply inject_Z_injective; rewrite <- (proj1 (proj2 G)); exact E).
  replace m with (8*(n-4))%Z in G by lia.
  do 2 eexists. eapply continued; eassumption.
Qed.
Lemma take_reset p x :
  Pass p -> restart_ok p -> p O == q (x-24) -> (x mod 2=0)%Z -> known p.
Proof.
  intros D (A & B & G) E K. split; [exact D|].
  assert (8193<=x-24)%Z by (rewrite Zle_Qle; rewrite <- E; exact A).
  exists 0%Z, (x-24)%Z. split.
  - replace (x-24)%Z with (2*(x/2-12))%Z by lia. apply reset; lia.
  - split; [exact E|]. split; assumption.
Qed.

Lemma first_change p b E X T x :
  known p -> p O == q (x-24) -> opening p (fresh X 0 T) ->
  Delete b E -> (b=a -> ((x+11-3) mod 8=2)%Z) ->
  restart_ok (after b X 0 T E).
Proof.
  intros [_ (i & m & G & P & D & B)] U [_ [A [F R]]] H0 K.
  assert (m=x-24)%Z by (apply inject_Z_injective; rewrite <- P; exact U).
  eapply first_restart; [exact H0|exact G|exact D| | | |exact R]; [intros; lia|lra|lra].
Qed.

Lemma next_change b E X k T :
  Delete b E -> 0<=k<=5 -> Pass (fresh X k T) -> restart_ok (fresh X k T) ->
  restart_ok (after b X k T E).
Proof. intros D K P R. exact (restart_again D K R (proj1 (pass_low _ P))). Qed.

Lemma known_eq p s : same p s -> known p -> known s.
Proof.
  intros E [P (i & m & G & U & Y & B)]. split; [eapply pass_eq; eauto|].
  exists i,m. split; [exact G|]. unfold bottom,bed,q2 in *.
  rewrite <- (E O), <- (E 1%nat), <- (E 2%nat). auto.
Qed.

Local Open Scope fps_scope.
Theorem feed {h T} :
  known (replay h T-J) ->
  exists S, pos S /\ known (replay h (constant (T O)+L*S)-J).
Proof.
  intro K.
  set (p:=replay h T-J) in *.
  destruct (minimum _ K) as [F _]. destruct K as [P (i & m & G)].
  assert (A:pos (lag (length h))).
  { generalize (length h). intro n. induction n.
    - apply const_pos; lra.
    - eapply transfer; [symmetry; apply lag_step|now apply mul_pos; [|apply lag_pos]]. }
  destruct (extend (bill h) _ T p A ltac:(unfold p; rewrite replay_formula; reflexivity)
    P ltac:(lra)) as (S & d & U & Q0 & E & J0).
  exists S. split; [exact U|].
  eapply known_eq with (p:=p+d).
  - symmetry. rewrite replay_formula. exact J0.
  - split; [apply pass_add; assumption|]. exists i,m. now apply born_more.
Qed.

Theorem nonempty {h t b E} X k T :
  Log h t -> h<>[] -> 0<=k -> (2*k<=q (dim t))%Q -> 74<=T O -> Delete b E ->
  let p := prior J (bill h) (lag (length h)) (stub X k) T in
  let s := cut J b (bill h) (lag (length h)) (stub X k) T E in
  known p -> Pass s ->
  ((b=one /\ known s) \/ (b=a /\ opening p s)).
Proof.
  intros D K A F G R p s [P (i & m & Y)] S.
  pose proof (remembered X _ T D A F) as H0.
  assert (N:(0<length h)%nat) by (destruct h; cbn; easy || lia).
  destruct R.
  - left. split; [reflexivity|]. split; [assumption|].
    exists i,m. eapply wait_irregular; eassumption.
  - right. split; [reflexivity|]. split; [assumption|].
    eapply merge_irregular; eassumption.
Qed.

End Entry27.

Module Safety27.
Import Individual62.
Import Lia ZArith QArith Lqa List.
Import Machine27 Star27 Clock27 Series27 Transfer27 Birth27 Low27 Cone27
  Window27 Replay27 Entry27 ListNotations.
Local Open Scope Z_scope.

Lemma initial_bounds {x v t} : Run x v blank t -> (v=0 \/ v=2) ->
  x+14<=2*dim t<=x+44 /\ gap t>=0 /\ 8*dim (Streams.tl t)<=3*x+200.
Proof.
  intros R K. split; [exact (first R ltac:(lia))|].
  unfold blank in R. rewrite const_unfold in R. unfold A at 1 in R.
  rewrite const_unfold in R. unfold A at 1 in R.
  inversion R; subst; cbn [gap dim Streams.tl]; try lia.
  - match goal with H:Run _ _ _ u |- _ =>
      change (Run (6*n) 0 (A >> const A) u) in H; rewrite <-const_unfold in H;
      pose proof (first H ltac:(lia))
    end. lia.
  - rewrite const_unfold. unfold A at 1. cbn [dim]. lia.
Qed.
Lemma after_two {x v y u r t} :
  108<=x -> Run x v blank r -> (v=0 \/ v=2) ->
  Run y u r t -> 108<=y -> (u=0 \/ u=2) ->
  240<=x+8*gap t.
Proof.
  intros X A0 F B Y U. destruct (initial_bounds A0 F) as (D0 & _ & K).
  pose proof (run_mass _ _ _ _ A0 ltac:(lia)
    ltac:(lia) _ _ 0 blank_mass ltac:(change (0<=13); lia)) as [k [_ G]].
  destruct r as [[d g c] [[e h p] t0]].
  apply tail_mass in G. cbn [dim Streams.tl] in *.
  inversion B; subst; cbn [gap]; lia.
Qed.

Local Open Scope Q_scope.
Local Notation q := inject_Z.
Definition budget h z := exists T, T O == q z*(1#2) /\ known (sub (replay h T) J).

Lemma two_input {x v y u r z} :
  Run x v blank r -> (v=0 \/ v=2)%Z -> (u=0 \/ u=2)%Z ->
  budget [Call y u r;Call x v blank] z ->
  (2454<=x /\ 2*x-10<=5*z)%Z.
Proof.
  intros R F K [T [U B]]. destruct (lifted_first R F) as (V0 & _ & W).
  destruct (minimum _ B) as [M _]. destruct B as [P _].
  pose proof (step_pos _ P 1%nat) as N. cbn [mul] in N. unfold tail,weights in N.
  destruct (triple _ (q x) (q v) (q y) (q (dim r)) (q u) _ T
    (reflexivity (sub (replay [Call y u r;Call x v blank] T) J)) U) as (X & _ & Z0).
  assert (0<=q u<=2) by (destruct K as [->| ->]; unfold inject_Z; split; lra).
  split; rewrite Zle_Qle; [|replace (2*x-10)%Z with (2*x+(-10))%Z by lia;
    rewrite inject_Z_plus,!inject_Z_mult]; unfold inject_Z in *; lra.
Qed.

Lemma one_input {x v z} :
  (v=0 \/ v=2)%Z -> budget [Call x v blank] z -> (300<=z)%Z.
Proof.
  intros K [T [U B]]. destruct (minimum _ B) as [_ M].
  destruct (pair _ (q x) (q v) _ T
    (reflexivity (sub (replay [Call x v blank] T) J)) U) as [_ Y].
  rewrite Zle_Qle. destruct K as [->| ->]; unfold inject_Z in *; lra.
Qed.

Local Close Scope Q_scope.
Definition enough h z :=
  match h with [] => 284<=z | _ => budget h z end.

Lemma short_history {h t z} :
  Log h t -> (length h<=2)%nat -> enough h z -> 300<=z+2*gap t.
Proof.
  intros A0 N B. destruct A0 as [|h r t y u A0 Y E U H1].
  - change (300<=z+2*8). cbn [enough] in B. lia.
  - destruct A0 as [|h s r x v A0 X D V0 H2].
    + destruct (initial_bounds H1 U) as (_ & F & _).
      pose proof (one_input U B). lia.
    + destruct A0; [|cbn in N; lia].
      pose proof (after_two X H2 V0 H1 Y U).
      pose proof (two_input H2 V0 U B). lia.
Qed.

(* Only saved histories matter. Translation changes the next charge
   and the left two entries, never the older calls or the fee. *)
Inductive supplied z : tape -> Prop :=
| cover h d g c t gain k :
    Log h (Star27.C d g c >> t) -> 0<=gain ->
    enough h (z+2*gain) ->
    supplied z (Star27.C (d-2*k) (g+gain) c >> t).

Definition long_safe :=
  forall h t z, Log h t -> (3<=length h)%nat -> 216<=z ->
  budget h z -> gap t<42 -> 300<=z+2*gap t.

Theorem by_pressure :
  (forall z t, Need z t -> supplied z t) ->
  long_safe -> ~halts machine27 c0.
Proof.
  intros P G. apply Raw27.from_needs. intros z t N.
  pose proof (needs _ _ N) as A0.
  destruct (P _ _ N) as [h d g c t gain k R F K].
  cbn [gap].
  destruct (le_dec (length h) 2) as [B|B].
  - pose proof (short_history R B K) as U. cbn [gap] in U. lia.
  - destruct (Z_le_gt_dec 42 (g-c)); [lia|].
    pose proof (G _ _ (z+2*gain) R ltac:(lia) ltac:(lia)
      ltac:(destruct h; [cbn in B; lia|exact K]) ltac:(cbn [gap];lia)) as U.
    cbn [gap] in U. lia.
Qed.

End Safety27.

Module HNorm27.
(* Finite-prefix estimates for formal power series. The cutoff n counts
   terms, so that norm w 0 p = 0 and the last retained index is n-1. *)
Import Lia QArith Lqa Qabs Morphisms List.
Import Series27 ListNotations.
Local Open Scope Q_scope.

Fixpoint norm (w : Q) (n : nat) (p : ser) : Q :=
  match n with
  | O => 0
  | S k => Qabs (p O) + w * norm w k (tail p)
  end.

#[global] Instance norm_proper w n : Proper (same ==> Qeq) (norm w n).
Proof.
  intros p q E. revert p q E. induction n; intros; [reflexivity|].
  cbn [norm]. rewrite (E O), (IHn (tail p) (tail q)); [reflexivity|].
  intro i. apply E.
Qed.

Lemma mul_le_l u x y : 0 <= u -> x <= y -> u*x <= u*y.
Proof. intros. rewrite (Qmult_comm u x), (Qmult_comm u y). now apply Qmult_le_compat_r. Qed.

Section Weight.
Variable w : Q.
Hypothesis W : 0 <= w.

Lemma norm_pos n p : 0 <= norm w n p.
Proof.
  revert p. induction n; intros; [apply Qle_refl|].
  cbn [norm]. pose proof (Qabs_nonneg (p O)).
  pose proof (Qmult_le_0_compat _ _ W (IHn (tail p))). lra.
Qed.

Lemma norm_mono n p : norm w n p <= norm w (S n) p.
Proof.
  revert p. induction n; intros; [apply (norm_pos 1%nat p)|].
  cbn [norm]. apply Qplus_le_compat; [apply Qle_refl|].
  apply mul_le_l; [assumption|apply IHn].
Qed.

Lemma norm_add n p q : norm w n (add p q) <= norm w n p + norm w n q.
Proof.
  revert p q. induction n; intros; [apply Qle_refl|].
  cbn [norm]. change (tail (add p q)) with (add (tail p) (tail q)).
  pose proof (mul_le_l _ _ _ W (IHn (tail p) (tail q))).
  unfold add at 1. pose proof (Qabs_triangle (p O) (q O)). lra.
Qed.

Lemma norm_scale n x p : norm w n (scale x p) == Qabs x * norm w n p.
Proof.
  revert p. induction n; intros; [cbn [norm]; ring|].
  cbn [norm]. change (tail (scale x p)) with (scale x (tail p)).
  rewrite (IHn (tail p)). unfold scale at 1. rewrite Qabs_Qmult. ring.
Qed.

Lemma norm_delay n p : norm w (S n) (delay p) == w * norm w n p.
Proof. cbn [norm]. change (0 + w * norm w n p == w * norm w n p). ring. Qed.

Lemma decomp p q : same (mul p q)
  (add (scale (p O) q) (delay (mul (tail p) q))).
Proof. intros [|i]; [unfold add,scale; cbn [mul delay]; ring|reflexivity]. Qed.

Lemma norm_mul n p q : norm w n (mul p q) <= norm w n p * norm w n q.
Proof.
  revert p. induction n; intros; [apply Qle_refl|].
  rewrite (decomp p q). eapply Qle_trans; [apply norm_add|].
  rewrite norm_scale, norm_delay.
  assert (T : norm w n (mul (tail p) q) <= norm w n (tail p) * norm w (S n) q).
  { eapply Qle_trans; [apply IHn|]. apply mul_le_l; [apply norm_pos|apply norm_mono]. }
  eapply Qle_trans; [apply Qplus_le_compat; [apply Qle_refl |apply mul_le_l; [exact W|apply T]]|].
  apply Qle_lteq. right. cbn [norm]. ring.
Qed.

End Weight.

Lemma norm_weight w n p : 0 <= w <= 1 -> norm w n p <= norm 1 n p.
Proof.
  intros W. revert p. induction n; intros; [apply Qle_refl|].
  cbn [norm]. apply Qplus_le_compat; [apply Qle_refl|].
  apply Qmult_le_compat_nonneg; [exact W|].
  split; [apply norm_pos; lra|apply IHn].
Qed.

Lemma norm_single n p : Qabs (p n) <= norm 1 (S n) p.
Proof.
  revert p. induction n; intros p.
  - cbn [norm]. lra.
  - pose proof (IHn (tail p)) as T. unfold tail at 1 in T.
    change (Qabs (p (S n)) <= Qabs (p O) + 1 * norm 1 (S n) (tail p)).
    pose proof (Qabs_nonneg (p O)). lra.
Qed.

(* Certificate arithmetic on finite polynomials, closed under each
   algebraic operation. Only the sums are reduced to keep sizes small. *)
Definition poly (p : list Q) : ser := fun i => nth i p 0.
Fixpoint psum (p q : list Q) : list Q :=
  match p, q with
  | [], _ => q
  | _, [] => p
  | x :: xs, y :: ys => Qred (x+y) :: psum xs ys
  end.
Fixpoint pprod (p q : list Q) : list Q :=
  match p with
  | [] => []
  | x :: xs => psum (map (Qmult x) q) (0 :: pprod xs q)
  end.
Definition pneg (p : list Q) := map Qopp p.
Definition pdiff p q := psum p (pneg q).

Lemma pnil : same (poly []) zero.
Proof. intros [|i]; reflexivity. Qed.

Lemma pcons x p : same (poly (x::p)) (add (constant x) (delay (poly p))).
Proof. intros [|i]; unfold add; cbn [delay constant poly nth]; unfold poly; cbn [nth]; ring. Qed.
Lemma pshift p : same (poly (0::p)) (delay (poly p)).
Proof. intros [|i]; reflexivity. Qed.
Lemma psingle x : same (poly [x]) (constant x).
Proof. intros [|[|i]]; reflexivity. Qed.

Lemma psum_ok p q : same (poly (psum p q)) (add (poly p) (poly q)).
Proof.
  revert q. induction p as [|x xs IH]; intros [|y ys]; cbn [psum].
  all: try (rewrite pnil; ring).
  intros [|i]; [apply Qred_correct|apply IH].
Qed.

Lemma pneg_ok p : same (poly (pneg p)) (opp (poly p)).
Proof.
  induction p as [|x xs IH]; intros [|i]; try reflexivity. apply IH.
Qed.

Lemma pdiff_ok p q : same (poly (pdiff p q)) (sub (poly p) (poly q)).
Proof. unfold pdiff. rewrite psum_ok, pneg_ok. reflexivity. Qed.

Lemma pscale x q : same (poly (map (Qmult x) q)) (scale x (poly q)).
Proof.
  induction q as [|y ys IH].
  - intros [|i]; change (0 == x * 0); ring.
  - intros [|i]; [reflexivity|apply IH].
Qed.

Lemma pprod_ok p q : same (poly (pprod p q)) (mul (poly p) (poly q)).
Proof.
  induction p as [|x xs IH]; cbn [pprod].
  - rewrite pnil. ring.
  - rewrite psum_ok, pscale, pshift, IH. symmetry. apply decomp.
Qed.

Fixpoint pnorm (w : Q) (p : list Q) : Q :=
  match p with
  | [] => 0
  | x :: xs => Qabs x + w * pnorm w xs
  end.
Lemma poly_bound w p n : 0 <= w -> norm w n (poly p) <= pnorm w p.
Proof.
  intro W. revert p. induction n as [|n IH]; intros p.
  - change (0 <= pnorm w p). induction p as [|x xs IH]; [apply Qle_refl|].
    cbn [pnorm]. pose proof (Qabs_nonneg x).
    pose proof (Qmult_le_0_compat _ _ W IH). lra.
  - destruct p as [|x xs].
    + change (0 + w * norm w n (tail (poly [])) <= 0).
      assert (E : same (tail (poly [])) (poly [])) by (intros [|i]; reflexivity).
      rewrite E. pose proof (mul_le_l _ _ _ W (IH [])). cbn [pnorm] in *. lra.
    + change (Qabs x + w * norm w n (poly xs) <= Qabs x + w * pnorm w xs).
      apply Qplus_le_compat; [apply Qle_refl|apply mul_le_l; auto].
Qed.
End HNorm27.

Module HCert27.
(* Small rational certificates; all numeric checks concern finite
   polynomials. No coefficient of the infinite fixed point is evaluated. *)
Import Lia QArith Lqa Qabs List.
Import Series27 HNorm27 ListNotations.
Local Open Scope Q_scope.

Definition millionths := map (fun z : Z => (z # 1000000)).
Definition p := millionths
  ([-250000; -125000; -93750; -109375; -78125; -58594; -58105;
    -45166; -33691; -31189; -25070; -18517; -16380; -13380;
    -9736; -8278; -6815; -4852; -3950; -3261; -2243; -1722;
    -1418; -918; -633; -515; -287; -142; -109; -18;
    51; 49; 76; 104; 92; 92; 100; 87; 78; 78]%Z).
Definition b1 := millionths
  ([500000; 250000; 500000; 343750; 171875; 273438; 218750; 104980; 146240]%Z).
Definition b := 1 :: b1.
Definition u := [1;-1].
Definition u2 := pprod u u.
Definition v := psum [1#2] [0;1#4].
Definition pa := psum [1] (pprod u2 p).
Definition pr := pdiff (psum [-(1#4)]
    (pprod (0 :: v) p))
    (pdiff p (pprod [0;0;1#2] (pprod u2 (pprod p p)))).
Definition pk := pdiff (pprod b (psum v (0 :: pprod u2 p))) b1.
Definition pm := pprod [0;1#2] (pprod b u2).

Ltac check := vm_compute; discriminate.

Lemma pb_norm n : norm 1 n (poly b) <= 4.
Proof. eapply Qle_trans; [apply poly_bound; lra|check]. Qed.
Lemma pr_norm n : norm 1 n (poly pr) <= 3#20000.
Proof. eapply Qle_trans; [apply poly_bound; lra|check]. Qed.
Lemma pk_norm n : norm 1 n (poly pk) <= 1#4.
Proof. eapply Qle_trans; [apply poly_bound; lra|check]. Qed.
Lemma pm_norm n : norm 1 n (poly pm) <= 3.
Proof. eapply Qle_trans; [apply poly_bound; lra|check]. Qed.
Lemma pa_norm n : norm 1 n (poly pa) <= 7#5.
Proof. eapply Qle_trans; [apply poly_bound; lra|check]. Qed.
Lemma pa_56 n : norm (5#6) n (poly pa) <= 299#250.
Proof. eapply Qle_trans; [apply poly_bound; lra|check]. Qed.
Lemma u2_norm n : norm 1 n (poly u2) <= 4.
Proof. eapply Qle_trans; [apply poly_bound; lra|check]. Qed.

Lemma ptail n : -(1#8) <= poly p (S n) <= 1#100.
Proof.
  unfold poly. change (-(1#8) <= nth n (tl p) 0 <= 1#100).
  assert (T : Forall (fun x => -(1#8) <= x <= 1#100) (tl p)).
  { vm_compute. repeat constructor; discriminate. }
  generalize (tl p) T. clear T. intros l E. destruct (lt_dec n (length l)) as [A|A].
  - rewrite Forall_forall in E. apply E, nth_In. exact A.
  - rewrite nth_overflow by lia. lra.
Qed.

Local Open Scope fps_scope.
Lemma poly_b : poly b ≡ one + L * poly b1.
Proof. unfold b. rewrite pcons, delay_mul. reflexivity. Qed.
Lemma poly_u2 : poly u2 ≡ (one-L)*(one-L).
Proof.
  assert (U : poly u ≡ one-L) by (intros [|[|[|i]]]; reflexivity).
  unfold u2. now rewrite pprod_ok, U.
Qed.
Lemma poly_v : poly v ≡ constant (1#2) + L * constant (1#4).
Proof. unfold v. rewrite psum_ok, pshift, !psingle, delay_mul. reflexivity. Qed.
Lemma poly_pa : poly pa ≡ one + poly u2 * poly p.
Proof. unfold pa. rewrite psum_ok, pprod_ok, psingle. reflexivity. Qed.
Lemma poly_pr : poly pr ≡ constant (-(1#4)) + L * poly v * poly p -
    (poly p - L*L*constant (1#2) * (poly u2 * (poly p * poly p))).
Proof.
  unfold pr. rewrite !pdiff_ok, psum_ok, !pprod_ok, !pshift, !psingle.
  rewrite <- (assoc L L), !delay_mul. reflexivity.
Qed.
Lemma poly_pk : poly pk ≡ poly b * (poly v + L * (poly u2 * poly p)) - poly b1.
Proof. unfold pk. rewrite pdiff_ok, pprod_ok, psum_ok, pshift, pprod_ok, delay_mul. reflexivity. Qed.
Lemma poly_pm : poly pm ≡ L * constant (1#2) * (poly b * poly u2).
Proof. unfold pm. rewrite !pprod_ok, pshift, psingle, delay_mul. reflexivity. Qed.
End HCert27.

Module HAlg27.
(* Remove both powers of the pole before estimating coefficients.
   t=(a-1)/(1-L)^2 satisfies a small quadratic equation; in particular,
   no analytic arguments at the boundary of a disk are needed. *)
Import Lia QArith Lqa Qabs.
Import Series27 HNorm27 HCert27.
Local Open Scope Q_scope.
Local Open Scope fps_scope.

Definition U := one - L.
Definition D := one - constant (1#2) * L + constant (3#4) * L * L.
Definition tstep x := (a-one) + delay ((constant 2 - L) * x).
Definition t := fixed tstep.

Lemma tguard : guarded tstep.
Proof.
  intros n p q P [|i] E; [reflexivity|].
  unfold tstep, add. cbn [delay]. f_equal. apply (mul_prefix n);
    [intros k _; reflexivity|assumption|lia].
Qed.

Lemma unpole : a ≡ one + U*U*t.
Proof.
  assert (T : t ≡ (a-one) + L*((constant 2 - L) * t)).
  { rewrite delay_mul. intro i. unfold t at 1.
    rewrite (unfold_fixed _ tguard i). reflexivity. }
  unfold U. transitivity (one + t - L*((constant 2-L)*t)); [rewrite T at 1|]; ring.
Qed.

Lemma cancel_U x y : U * x ≡ U * y -> x ≡ y.
Proof.
  unfold U. intros E.
  assert (A : forall z, (one-L)*z ≡ z - delay z)
    by (intro z; rewrite <- delay_mul; ring).
  rewrite !A in E. intro i. induction i as [|i IH].
  - specialize (E O). unfold sub, add, opp in E. cbn [delay] in E. lra.
  - specialize (E (S i)). unfold sub, add, opp in E. cbn [delay] in E. lra.
Qed.

Lemma quadratic : D*a ≡ constant (3#4) + constant (1#2)*L*L*a*a.
Proof.
  assert (HH : H ≡ L * (constant (3#2)-a)) by (rewrite delay_mul; reflexivity).
  pose proof Arec as A. rewrite HH in A. unfold D.
  transitivity (a - L*(constant (1#2)*(a*(one-L*(constant (3#2)-a)))) +
    constant (1#2)*L*L*a*a); [ring|rewrite A at 1; ring].
Qed.

Lemma tquad : t ≡ constant (-(1#4)) + L * poly v * t +
  constant (1#2)*L*L*poly u2*t*t.
Proof.
  apply cancel_U, cancel_U. rewrite poly_v, poly_u2.
  pose proof quadratic as A. rewrite unpole in A.
  transitivity (U * (U * t) - (D*(one+U*U*t)) +
    (constant (3#4) + constant (1#2)*L*L*(one+U*U*t)*(one+U*U*t))).
  - rewrite A. ring.
  - unfold D, U. change (-(1#4))%Q with (-1#4)%Q. ring.
Qed.

Definition err := t - poly p.
Lemma err_equation : err ≡ poly b * poly pr +
  delay ((poly pk + poly pm * err) * err).
Proof.
  rewrite <- delay_mul, poly_pr, poly_pk, poly_pm.
  unfold err. transitivity
    (t - poly p + poly b * ((constant (-(1#4)) + L * poly v * t +
      constant (1#2)*L*L*poly u2*t*t)-t)).
  - rewrite <- tquad. ring.
  - rewrite poly_b. ring.
Qed.

Lemma a_approx : a ≡ poly pa + poly u2 * err.
Proof. rewrite unpole, poly_pa, poly_u2. unfold err,U. ring. Qed.

Definition B := constant 4*D - constant 2*L*L*(one+a).

Lemma B_a : B*a ≡ constant 3 - constant 2*L*L*a.
Proof.
  unfold B. transitivity (constant 4*(D*a)-constant 2*L*L*(one+a)*a);
    [ring|rewrite quadratic; ring].
Qed.

Lemma B_den : B*(one-a) ≡ U*U.
Proof.
  transitivity (B - B*a); [ring|]. rewrite B_a. unfold B,D,U. ring.
Qed.

(* Remove the same double pole for either constant tail.
   The parameters below denote constant series, so the coefficients
   can be normalized in the series ring before plugging in numbers. *)
Lemma numerator d g f P :
  P ≡ g-H*d-C*f ->
  U*U*baselineJ P ≡ constant 3*(g-f)+(constant 3*f-constant (3#2)*d)*L
   -constant (3#2)*f*L*L+((f+constant 2*(d-g))*L*L-d*L)*a.
Proof.
  intro W.
  assert (E : (one-a)*baselineJ P ≡ a*P).
  { transitivity (baselineJ P - a*baselineJ P); [ring|rewrite baselineJ_ok at 1; ring]. }
  assert (CC:C ≡ one-L+L*H) by (rewrite delay_mul; reflexivity).
  assert (HH:H ≡ L*(constant (3#2)-a)) by (rewrite delay_mul; reflexivity).
  rewrite <- B_den, <- (assoc B), E, (assoc B), B_a, W, CC, HH.
  match goal with |- _ ≡ ?r => transitivity (r +
    constant 4*(d*L+f*L*L)*(D*a-(constant (3#4)+constant (1#2)*L*L*a*a))) end.
  - unfold D. ring.
  - rewrite quadratic. ring.
Qed.

Lemma J_num : U*U*J ≡ constant 24 - constant (21#2)*L - constant (9#2)*L*L +
    (constant 7*L*L - constant 13*L)*a.
Proof.
  unfold J. rewrite (numerator (constant 13) (constant 11) (constant 3)) by
    (unfold I; rewrite <- !const_mul; ring). ring.
Qed.

Definition qnat n := inject_Z (Z.of_nat n).
Definition affine : ser := fun n => (3*qnat n + (43#2))%Q.

Local Close Scope fps_scope.
Lemma qnat_step n : qnat (S n) == qnat n + 1.
Proof.
  unfold qnat. rewrite Nat2Z.inj_succ, <- Z.add_1_r, inject_Z_plus. reflexivity.
Qed.
Local Open Scope fps_scope.

Lemma affine_eq : U*U*affine ≡ constant (43#2) - constant (37#2)*L.
Proof.
  transitivity (affine - delay affine - delay affine + delay (delay affine)).
  - rewrite <- !delay_mul. unfold U. ring.
  - rewrite (comm _ L), delay_mul. intros [|[|i]]; try reflexivity.
    unfold sub, add, opp. cbn [delay constant]. unfold affine.
    rewrite !qnat_step. ring.
Qed.

Lemma J_formula : J ≡ affine + constant (5#2) +
    constant 7 * delay (delay t) - constant 13 * delay t.
Proof.
  apply cancel_U, cancel_U. rewrite <- !delay_mul.
  rewrite (assoc U U), (assoc U U), J_num, unpole.
  transitivity (U*U*affine + U*U*constant (5#2) +
    U*U*(constant 7 * (L * (L*t)) - constant 13 * (L*t))).
  - rewrite affine_eq. unfold U. ring.
  - ring.
Qed.
End HAlg27.

Module H27.
(* Uniform bounds for kernels a, H, J. All cutoffs are arbitrary. *)
Import Lia QArith Lqa Qabs.
Import Series27 HNorm27 HCert27 HAlg27.
Local Open Scope Q_scope.

Lemma product n p q x y :
  norm 1 n p <= x -> norm 1 n q <= y ->
  norm 1 n (mul p q) <= x*y.
Proof.
  intros P Q. eapply Qle_trans; [apply norm_mul; lra|].
  apply Qmult_le_compat_nonneg; split; try assumption; apply norm_pos; lra.
Qed.

(* A single error bootstrap, valid also at n=0: the nonlinear terms
   appear under one delay, so we only invoke the shorter-cutoff result. *)
Lemma err_norm n : norm 1 n err <= 1#1000.
Proof.
  induction n as [|n IH]; [cbn [norm]; lra|].
  rewrite err_equation.
  eapply Qle_trans; [apply norm_add; lra|]. rewrite norm_delay.
  assert (T : norm 1 n (add (poly pk) (mul (poly pm) err)) <= (1#4) + 3*(1#1000)).
  { eapply Qle_trans; [apply norm_add; lra|].
    apply Qplus_le_compat; [apply pk_norm|]. apply product; [apply pm_norm|exact IH]. }
  pose proof (product _ _ _ _ _ T IH) as A.
  pose proof (product _ _ _ _ _ (pb_norm (S n)) (pr_norm (S n))) as B.
  lra.
Qed.

Lemma a_bound w n : 0 <= w <= 1 ->
  norm w n a <= norm w n (poly pa) + (4#1000).
Proof.
  intros W. rewrite a_approx. eapply Qle_trans; [apply norm_add; lra|].
  apply Qplus_le_compat; [apply Qle_refl|].
  eapply Qle_trans; [apply norm_weight; exact W|].
  exact (product _ _ _ _ _ (u2_norm n) (err_norm n)).
Qed.

Lemma a_norm n : norm 1 n a <= 3#2.
Proof.
  eapply Qle_trans; [apply a_bound; lra|]. pose proof (pa_norm n). lra.
Qed.
Lemma a_norm_56 n : norm (5#6) n a <= 6#5.
Proof.
  eapply Qle_trans; [apply a_bound; lra|]. pose proof (pa_56 n). lra.
Qed.

Lemma a0 : a O == 3#4.
Proof. reflexivity. Qed.

Lemma H_tail : same (tail (tail H)) (scale (-1) (tail a)).
Proof.
  intro i. change (0 + - a (S i) == -1 * a (S i)). ring.
Qed.

Lemma H_eq n : norm 1 (S n) H == norm 1 n a.
Proof.
  unfold H, H_of. rewrite norm_delay. destruct n as [|n]; [reflexivity|].
  change (1*(Qabs ((3#2)+ - a O) + 1*norm 1 n (tail (tail H))) ==
    Qabs (a O) + 1*norm 1 n (tail a)).
  rewrite H_tail, norm_scale, a0.
  assert (E : Qabs ((3#2)+ -(3#4)) == 3#4) by reflexivity.
  rewrite E. change (Qabs (-1)) with 1. change (Qabs (3#4)) with (3#4). ring.
Qed.

Lemma H_norm n : norm 1 n H <= 3#2.
Proof. destruct n; [cbn [norm]; lra|]. rewrite H_eq. apply a_norm. Qed.

Lemma H_bound n : Qabs (H n) <= 3#4.
Proof.
  destruct n as [|[|n]]; [change (0 <= 3#4); lra|apply Qle_lteq; right; reflexivity|].
  pose proof (norm_single n (tail (tail H))) as E.
  change (Qabs (H (S (S n))) <= norm 1 (S n) (tail (tail H))) in E.
  pose proof (H_norm (S (S (S n)))) as N.
  change (0 + 1*(Qabs (H 1%nat)+1*norm 1 (S n) (tail (tail H))) <= 3#2) in N.
  assert (Qabs (H 1%nat) == 3#4) by reflexivity. lra.
Qed.

Lemma t0 : t O == -(1#4).
Proof. reflexivity. Qed.
Lemma t_tail n : -(13#100) <= t (S n) <= 2#100.
Proof.
  pose proof (Qle_trans _ _ _ (norm_single (S n) err) (err_norm (S (S n)))) as E.
  apply Qabs_Qle_condition in E. unfold err, sub, add, opp in E.
  pose proof (ptail n). lra.
Qed.
Lemma t_all n : -(1#4) <= t n <= 2#100.
Proof. destruct n; [rewrite t0|pose proof (t_tail n)]; lra. Qed.

Lemma J0 : J O == 24.
Proof. reflexivity. Qed.
Lemma J1 : J (S O) == 111#4.
Proof. reflexivity. Qed.

Lemma J_rest n : J (S (S n)) == 3 * qnat (S (S n)) + (43#2) + 7*t n - 13*t (S n).
Proof.
  pose proof J_formula as E. rewrite !const_mul in E.
  rewrite (E (S (S n))). unfold sub, add, opp, scale, affine.
  cbn [delay constant]. ring.
Qed.

Lemma qnat_pos n : 0 <= qnat n.
Proof.
  induction n; [apply Qle_refl|rewrite qnat_step; lra].
Qed.

Lemma J_slope n :
  3*inject_Z (Z.of_nat n) + 19 <= J n <= 3*inject_Z (Z.of_nat n) + 25.
Proof.
  destruct n as [|[|n]].
  - rewrite J0. change (3*0 + 19 <= 24 <= 3*0 + 25). lra.
  - rewrite J1. change (3*1 + 19 <= 111#4 <= 3*1 + 25). lra.
  - rewrite J_rest. unfold qnat.
    pose proof (t_tail n). pose proof (t_all n). lra.
Qed.

Lemma J_bound n : 0 <= J n <= 24 + 4 * inject_Z (Z.of_nat n).
Proof.
  destruct n as [|n]; [rewrite J0; change (0 <= 24 <= 24+4*0); lra|].
  pose proof (J_slope (S n)) as E.
  fold (qnat (S n)) in E |- *. rewrite qnat_step in E |- *. pose proof (qnat_pos n). lra.
Qed.

End H27.

Module Qr27.
(* Charge the full history in one use of the u=0 projection. *)
Import Lia ZArith QArith Lqa Qabs List.
Import Star27 Clock27 Series27 Transfer27 Cone27 Window27 Replay27 Entry27
  Safety27 HNorm27 H27 ListNotations.
Local Open Scope Q_scope.
Local Notation q := inject_Z.

Definition beta := delay weights.
Definition B := mul (sub beta one) H.
Fixpoint billQR (k:nat) (h:list event) : Q :=
  match h with
  | [] => 0
  | Call x v t :: l => beta k * q x + B k * q (dim t) + billQR (S k) l
  end.
Definition cost (i:nat) :=
  24 + 4*q (Z.of_nat i)+(if Nat.ltb i 2 then 0 else 3).
Definition err (n:nat) :=
  match n with
  | O => -2454
  | 1%nat => -6216
  | _ => 5 + mul beta cost n
  end.

Local Open Scope fps_scope.

(* The history is newest-first. Separate the fee term before applying
   beta-1, so its error can be bounded once for every coefficient. *)
Fixpoint charges h :=
  match h with
  | [] => zero
  | Call x v t :: l =>
      charges l + lag (length l)*(constant (q x)+H*constant (q (dim t)))
  end.
Fixpoint fees h :=
  match h with
  | [] => zero
  | Call x v t :: l => fees l + lag (length l)*constant (q v)
  end.

Lemma replay_charges h T : replay h T ≡ charges h + V*fees h + lag (length h)*T.
Proof.
  induction h as [|[x v t] h IH] in T|-*; cbn [replay charges fees length].
  - change (T ≡ zero+V*zero+one*T). ring.
  - rewrite IH, lag_step. unfold source. ring.
Qed.

Lemma bill_step x v t h :
  (beta-one)*charges (Call x v t::h) ≡
  (beta-one)*charges h +
    lag (length h)*(constant (q x)*(beta-one) + constant (q (dim t))*B).
Proof. cbn [charges]. unfold B. ring. Qed.

Local Close Scope fps_scope.

Lemma charges_eq k h :
  mul (sub beta one) (charges h) (length h + k)%nat == billQR (S k) h.
Proof.
  induction h as [|[x v t] h IH] in k|-*; cbn [length billQR].
  - assert (E : same (mul (sub beta one) zero) zero) by ring.
    cbn [charges]. rewrite (E _). destruct k; reflexivity.
  - rewrite (bill_step _ v _ _ _). unfold add at 1.
    rewrite lag_mul, (proj2 (Nat.ltb_ge (S (length h) + k)%nat (length h)) ltac:(lia)).
    replace (S (length h) + k - length h)%nat with (S k) by lia.
    replace (S (length h) + k)%nat with (length h + S k)%nat by lia.
    rewrite IH. unfold add at 1. rewrite (const_mul _ _ _), (const_mul _ _ _). unfold scale.
    assert (E : sub beta one (S k) == beta (S k)).
    { change (beta (S k)+ -0 == beta (S k)). ring. }
    rewrite E. ring.
Qed.

Lemma charges_last h :
  mul (sub beta one) (charges h) (length h) == billQR 1%nat h.
Proof. pose proof (charges_eq O h) as E. now rewrite Nat.add_0_r in E. Qed.

Lemma fees_bound {g m x0 d s c h t} : Sweep.Log g m x0 d s c h t -> forall i, 0 <= fees h i <= 2.
Proof.
  induction 1 as [|h r t x v A IH X D V0 R]; intros i.
  - destruct i; change (0<=0<=2); lra.
  - cbn [fees]. unfold add. rewrite lag_mul.
    destruct (Nat.ltb i (length h)) eqn:G; [specialize (IH i); lra|].
    apply Nat.ltb_ge in G.
    assert (E : forall l j, (length l <= j)%nat -> fees l j == 0).
    { clear. induction l as [|[y u s] l IH]; intros j K.
      - destruct j; reflexivity.
      - cbn [length] in K. cbn [fees]. unfold add at 1.
        rewrite (IH j ltac:(lia)), lag_mul, (proj2 (Nat.ltb_ge j (length l)) ltac:(lia)).
        destruct (j-length l)%nat eqn:F; [lia|]. cbn [constant]. ring. }
    rewrite E by lia. destruct (i - length h)%nat; [|cbn [constant]; lra].
    cbn [constant]. destruct V0 as [->| ->]; unfold inject_Z; lra.
Qed.

Lemma conv_abs p s n : (forall i, 0 <= s i <= 2) ->
  Qabs (mul p s n) <= norm 1 (S n) p * 2.
Proof.
  intro A. assert (E:forall i, Qabs (s i) <= 2) by
    (intro i; apply Qabs_Qle_condition; specialize (A i); lra).
  induction n in p|-*; cbn [mul norm].
  - rewrite Qabs_Qmult. pose proof (mul_le_l _ _ _ (Qabs_nonneg (p O)) (E O)). lra.
  - eapply Qle_trans; [apply Qabs_triangle|].
    rewrite Qabs_Qmult. pose proof (mul_le_l _ _ _ (Qabs_nonneg (p O)) (E (S n))).
    specialize (IHn (tail p)). cbn [norm] in IHn. lra.
Qed.

Lemma v_fees h :
  same (mul V (fees h)) (delay (sub (fees h) (mul H (fees h)))).
Proof. unfold V. rewrite <- delay_mul. ring. Qed.

Lemma beta_pos : pos beta.
Proof. intros [|i]; [apply Qle_refl|apply weights_pos]. Qed.

Section HistoryBound.
Variables g m x0 d s c : Z.
Variables J0 price : ser.
Hypothesis surcharge : forall i, J0 i+(if Nat.ltb i 2 then 0 else 3)<=price i.

Definition residual h := sub (mul V (fees h)) J0.
Lemma residual_bounds {h t} : Sweep.Log g m x0 d s c h t -> forall n,
  0<=add (residual h) price n /\ residual h n<=5-J0 n.
Proof.
  intro A. pose proof (fees_bound A) as F.
  intros n. pose proof (surcharge n) as N0. unfold residual, sub, add, opp. rewrite (v_fees _ n).
  destruct n as [|[|n]]; cbn [delay Nat.ltb Nat.leb] in N0|-*.
  - lra.
  - unfold sub, add, opp. cbn [mul]. specialize (F O).
    assert (H O == 0) as E by reflexivity. rewrite E. lra.
  - pose proof (conv_abs H _ (S n) F) as M. apply Qabs_Qle_condition in M.
    pose proof (H_norm (S (S n))). specialize (F (S n)).
    unfold sub,add,opp. lra.
Qed.

Lemma bound_res {h t} : Sweep.Log g m x0 d s c h t -> forall n,
  sub (residual h) (mul beta (residual h)) n <= 5-J0 n+mul beta price n.
Proof.
  intro A. pose proof (residual_bounds A) as R.
  assert (P : pos (add (residual h) price)) by (intro i; apply R).
  pose proof (mul_pos _ _ beta_pos P) as M.
  assert (E : same (mul beta (add (residual h) price))
    (add (mul beta (residual h)) (mul beta price))) by ring.
  intro n. specialize (M n). rewrite (E n) in M. specialize (R n).
  unfold sub,add,opp in M|-*. lra.
Qed.

Local Open Scope fps_scope.
Lemma test_expansion {h T} :
  test*(replay h T - J0) ≡
   lag (length h)*((one-beta)*T) + (residual h - beta*residual h)
   - (beta-one)*charges h.
Proof.
  assert (E : test ≡ one-beta) by (unfold test, beta; rewrite delay_mul; reflexivity).
  rewrite E, replay_charges. unfold residual. ring.
Qed.
Local Close Scope fps_scope.

Lemma history_bound {h t} T u : Sweep.Log g m x0 d s c h t ->
    0<=mul test (sub (replay h T) J0) (length h) + u*beta (length h) ->
    billQR 1%nat h <= T O + (5-J0 (length h) + mul beta price (length h)) + u*beta (length h).
Proof.
  intros A F.
  rewrite (test_expansion _) in F.
  unfold sub at 1 in F. unfold add at 1 in F. unfold opp at 1 in F.
  rewrite charges_last in F. unfold add at 1 in F.
  rewrite lag_mul, Nat.ltb_irrefl, Nat.sub_diag in F.
  assert (W : mul (sub one beta) T O == T O).
  { change ((1 + -0)*T O == T O). ring. }
  rewrite W in F. pose proof (bound_res A (length h)). lra.
Qed.

End HistoryBound.

Arguments history_bound {g m x0 d s c} J0 price _ {h t} T u _ _.

Lemma whole_bill {h t z} : Log h t -> budget h z ->
    billQR 1%nat h <= q z*(1#2) + (5 + mul beta cost (length h)).
Proof.
  intros A [T [U [P _]]]. pose proof (test0 _ P (length h)) as F.
  assert (N:forall i, J i+(if Nat.ltb i 2 then 0 else 3)<=cost i)
    by (intro i; unfold cost; pose proof (J_bound i); lra).
  pose proof (history_bound J cost N T 0 A ltac:(lra)).
  pose proof (J_bound (length h)). lra.
Qed.

Theorem charged {h t z} : Log h t -> budget h z ->
    billQR 1%nat h <= q z*(1#2) + err (length h).
Proof.
  intros A R. destruct A as [|h r t x v A X D V0 K].
  - destruct R as [T [U G]]. destruct (minimum _ G) as [M _].
    change (2430 <= T O + -J O) in M. rewrite J0 in M.
    change (0 <= q z*(1#2) + -2454). lra.
  - destruct A as [|h s r y u A Y E W L].
    + change (budget [Call x v blank] z) in R. destruct R as [T [U G]]. destruct (minimum _ G) as [_ M].
      destruct (pair _ (q x) (q v) _ T
        (reflexivity (sub (replay [Call x v blank] T) J)) U) as [_ Z0].
      assert (F : q v <= 2) by (destruct V0 as [->| ->]; unfold inject_Z; lra).
      change (beta 1%nat * q x + B 1%nat * 13 + 0 <= q z*(1#2) + -6216).
      assert (Z1 : beta 1%nat == 0) by reflexivity. rewrite Z1.
      assert (B 1%nat == -(3#4)) by reflexivity. rewrite H0. lra.
    + exact (whole_bill (fire _ _ _ _ _ (fire _ _ _ _ _ A Y E W L) X D V0 K) R).
Qed.

(* A common lower ratio for all indices, including 5 -> 6. *)
Lemma beta_ratio n :
  (152#125) * beta n <= beta (S n).
Proof.
  destruct n as [|[|[|[|[|[|n]]]]]]; [vm_compute; discriminate ..|].
  change ((152#125) * ((23#25) * rise n) <= (23#25) * rise (S n)).
  pose proof (beta_pos (6+n)%nat) as P.
  change (0 <= (23#25)*rise n) in P.
  cbn [rise]. destruct (Nat.ltb n 6); lra.
Qed.

Lemma beta_upper n : (3 <= n)%nat -> beta (S n) <= (151#100) * beta n.
Proof.
  destruct n as [|[|[|[|[|[|n]]]]]]; intro N; try lia; [vm_compute; discriminate ..|].
  change ((23#25) * rise (S n) <= (151#100) * ((23#25) * rise n)).
  pose proof (beta_pos (6+n)%nat) as P.
  change (0 <= (23#25)*rise n) in P.
  cbn [rise]. destruct (Nat.ltb n 6); lra.
Qed.

Lemma beta_mono i j : (i <= j)%nat -> beta i <= beta j.
Proof.
  induction 1 as [|j A IH]; [apply Qle_refl|].
  pose proof (beta_ratio j). pose proof (beta_pos j). lra.
Qed.

Definition shiftcost (i:nat) : ser := fun n => cost (i+n)%nat.
Lemma cost_shift_bound n i :
  mul (shiftcost i) beta n <= (257 + (113#5)*q (Z.of_nat i))*beta n.
Proof.
  induction n as [|n IH] in i|-*.
  - cbn [mul]. assert (beta O == 0) as E by reflexivity. rewrite E. lra.
  - cbn [mul]. assert (E : same (tail (shiftcost i)) (shiftcost (S i))).
    { intro j. unfold tail, shiftcost. now rewrite Nat.add_succ_r. }
    rewrite (mul_respects _ _ E _ _ (reflexivity beta) n).
    specialize (IH (S i)). rewrite Nat2Z.inj_succ, <-Z.add_1_r, inject_Z_plus in IH.
    change (q 1) with 1 in IH.
    assert (P : 0 <= q (Z.of_nat i)) by (change (q 0 <= q (Z.of_nat i)); rewrite <- Zle_Qle; lia).
    assert (C : shiftcost i O <= 27+4*q (Z.of_nat i)).
    { unfold shiftcost, cost. rewrite Nat.add_0_r. destruct (Nat.ltb i 2); lra. }
    pose proof (beta_pos (S n)) as N. pose proof (beta_pos n).
    pose proof (Qmult_le_compat_r _ _ _ C N).
    pose proof (beta_ratio n) as A.
    pose proof (Qmult_le_compat_r _ _ _ A P).
    pose proof (Qmult_le_0_compat _ _ (beta_pos n) P). lra.
Qed.

Theorem cost_upper n : (2<=n)%nat -> err n <= 260 * beta n.
Proof.
  destruct n as [|[|[|[|[|n]]]]]; intro N; try lia; [vm_compute; discriminate ..|].
  set (k:=S (S (S (S (S n))))).
  change (5 + mul beta cost k <= 260 * beta k).
  rewrite (comm beta cost k).
  pose proof (cost_shift_bound k O) as C.
  change (mul cost beta k <= (257+(113#5)*0)*beta k) in C.
  pose proof (beta_mono 5%nat k ltac:(unfold k; lia)).
  assert (beta 5%nat == 851#500) as E by reflexivity. rewrite E in H0. lra.
Qed.

Definition Bsmall : ser := fun k =>
  nth k [0; -(3#4); 3#8; 27#80; 22479#50000; 596193#800000;
    1408791#1600000; 6642057#6400000; 17820201#12800000; 448029021#256000000] 0.

Lemma B_small k : (k <= 9)%nat -> B k == Bsmall k.
Proof.
  destruct k as [|[|[|[|[|[|[|[|[|[|k]]]]]]]]]]; intro K; try lia;
    vm_compute; reflexivity.
Qed.

Lemma norm_conv p s n y : 0 <= y ->
  (forall i, (i<=n)%nat -> Qabs (s i) <= y) ->
  Qabs (mul p s n) <= norm 1 (S n) p * y.
Proof.
  intros Y A. induction n in A, p|-*.
  - cbn [mul norm]. rewrite Qabs_Qmult.
    pose proof (mul_le_l _ _ _ (Qabs_nonneg (p O)) (A O (le_n O))). lra.
  - change (Qabs (p O * s (S n) + mul (tail p) s n) <=
      (Qabs (p O) + 1 * norm 1 (S n) (tail p))*y).
    eapply Qle_trans; [apply Qabs_triangle|]. rewrite Qabs_Qmult.
    pose proof (mul_le_l _ _ _ (Qabs_nonneg (p O)) (A _ (le_n _))).
    specialize (IHn (tail p) ltac:(intros; apply A; lia)). lra.
Qed.

Definition tail5 := tail (tail (tail (tail (tail H)))).
Lemma tail5_norm n : norm 1 n tail5 <= 15#64.
Proof.
  pose proof (H_norm (5+n)%nat) as N.
  change (Qabs (H O) + 1*(Qabs (H 1%nat) + 1*(Qabs (H 2%nat) +
      1*(Qabs (H 3%nat) + 1*(Qabs (H 4%nat) + 1*norm 1 n tail5)))) <= 3#2) in N.
  assert (Qabs (H O) == 0) as A0 by reflexivity.
  assert (Qabs (H 1%nat) == 3#4) as A1 by reflexivity.
  assert (Qabs (H 2%nat) == 3#8) as A2 by reflexivity.
  assert (Qabs (H 3%nat) == 3#32) as A3 by reflexivity.
  assert (Qabs (H 4%nat) == 3#64) as A4 by reflexivity.
  rewrite A0,A1,A2,A3,A4 in N. lra.
Qed.

Lemma tail5_bound n : (4 <= n)%nat ->
  -(15#64)*beta n <= mul tail5 (sub beta one) n.
Proof.
  intro N.
  assert (P : forall i, (i <= n)%nat -> Qabs (sub beta one i) <= beta n).
  { intros [|i] K.
    - change (1 <= beta n). eapply Qle_trans; [|apply (beta_mono 4%nat n N)].
      vm_compute. discriminate.
    - apply Qabs_Qle_condition.
      change (- beta n <= beta (S i) + -0 <= beta n).
      pose proof (beta_mono _ _ K). pose proof (beta_pos (S i)). lra. }
  pose proof (norm_conv tail5 _ _ _ (beta_pos n) P) as A.
  apply Qabs_Qle_condition in A.
  pose proof (Qmult_le_compat_r _ _ _ (tail5_norm (S n)) (beta_pos n)). lra.
Qed.

Lemma head5 n : B (5+n)%nat ==
    (3#4)*beta (4+n)%nat - (3#8)*beta (3+n)%nat +
    (3#32)*beta (2+n)%nat + (3#64)*beta (1+n)%nat +
    mul tail5 (sub beta one) n.
Proof.
  unfold B. rewrite (comm _ _ _).
  change (H O*(beta (5+n)%nat + -0) +
    (H 1%nat*(beta (4+n)%nat + -0) +
    (H 2%nat*(beta (3+n)%nat + -0) +
    (H 3%nat*(beta (2+n)%nat + -0) +
    (H 4%nat*(beta (1+n)%nat + -0) +
      mul tail5 (sub beta one) n)))) ==
    (3#4)*beta (4+n)%nat - (3#8)*beta (3+n)%nat +
    (3#32)*beta (2+n)%nat + (3#64)*beta (1+n)%nat +
    mul tail5 (sub beta one) n).
  assert (H O == 0) as A0 by reflexivity.
  assert (H 1%nat == 3#4) as A1 by reflexivity.
  assert (H 2%nat == -(3#8)) as A2 by reflexivity.
  assert (H 3%nat == 3#32) as A3 by reflexivity.
  assert (H 4%nat == 3#64) as A4 by reflexivity.
  rewrite A0,A1,A2,A3,A4. ring.
Qed.

Lemma B_large n : (4 <= n)%nat -> beta (5+n)%nat * (1#5) <= B (5+n)%nat.
Proof.
  intro N. rewrite head5. pose proof (tail5_bound _ N).
  pose proof (beta_ratio n). pose proof (beta_ratio (1+n)%nat).
  pose proof (beta_ratio (2+n)%nat). pose proof (beta_ratio (3+n)%nat).
  pose proof (beta_pos n).
  pose proof (beta_upper (4+n)%nat ltac:(lia)).
  cbn [Nat.add] in *. lra.
Qed.

Theorem B_bound k : (2 <= k)%nat -> beta k*(1#5) <= B k.
Proof.
  intro K. destruct (le_dec k 9) as [S0|L].
  - rewrite B_small by assumption.
    destruct k as [|[|[|[|[|[|[|[|[|[|k]]]]]]]]]]; try lia; vm_compute; discriminate.
  - replace k with (5+(k-5))%nat by lia. apply B_large. lia.
Qed.

End Qr27.

Module Frame27.
Import Individual62.
Import ZArith Lia List.
Import Star27 Clock27 ListNotations.
Local Open Scope Z_scope.

(* State immediately before a call. The doubled input [fz] includes
   a possible half integer at the M endpoint. *)
Record frame := F {
  fd : Z; fg : Z; fc : Z; fe : Z; fh : Z; fp : Z;
  ff : Z; fm : Z; fz : Z
}.
Definition get r m z :=
  match r with C d g c >> C e h p >> t => F d g c e h p (dim t) m z end.
Definition pad := F 0 0 0 13 11 3 13 0 0.
Definition X r := fm r-2*fg r+fd r+fc r+6.
Definition Y r := X r-2*fh r+fe r+fp r+6.
Definition w4 r := fz r+2*(fg r+fc r).
Definition a8 r := 3*(fz r+2*(fg r-fc r)).
Definition v16 r := a8 r+8*(fh r+fp r).

Definition positive r :=
  0<=fd r /\ 0<=fg r /\ -1<=fc r /\ 0<=fe r /\
  0<=fh r /\ -1<=fp r /\ 0<=ff r /\ 0<=fm r /\ 0<=fz r.
Definition static r :=
  fd r<=fg r+2 /\ fe r<=fh r+2 /\ fc r<=2*fe r /\
  2*fe r+3*fc r+2*fp r<=2*X r+42 /\
  2*ff r+3*fp r<=2*Y r+44.
Definition common r s :=
  fm s<=fm r+fd r+fz r+13 /\
  w4 r<=4*fd s /\
  4*(fc s+fd s)<=4*(fe r+fp r)+w4 r+16 /\
  fp r+fp s<=Y r+24 /\
  16*fe s<=16*X r+a8 r+544 /\
  64*ff s<=64*Y r+3*(8*fh r+a8 r)+2304.
Inductive mode := Stop | Join | Plain | Merge.
Definition direct r s :=
  4*fd s<=w4 r+12 /\ w4 r<=4*fg s+8 /\ fe r-2<=fc s<=fe r.
Definition detail m r s :=
  match m with
  | Stop =>
      4*fd s<=w4 r+52 /\ w4 r<=4*fg s /\ fc s<=3 /\
      fe s<=fe r+13 /\ 8*fh r+a8 r<=8*fh s+40
  | Join =>
      4*fd s<=w4 r+4*fe r+8 /\
      2*w4 r+8*fh r+a8 r+16<=8*fg s /\
      fc s=fp r /\ fe s=ff r
  | Plain =>
      direct r s /\ 16*fe s<=v16 r+64 /\ v16 r<=16*fh s+80 /\ fp s<=ff r
  | Merge =>
      direct r s /\ v16 r+16*ff r-48<=16*fe s<=v16 r+16*ff r+48 /\
      3*(8*(fh r-fp r)+a8 r)<=32*(fh s-fe s+5)
  end.

Ltac expose :=
  unfold positive,static,common,detail,direct,v16,a8,w4,Y,X;
  cbn [get dim fd fg fc fe fh fp ff fm fz].
Lemma padded : positive pad /\ static pad /\ common pad pad /\ detail Stop pad pad.
Proof. vm_compute. repeat split; congruence. Qed.
Lemma to_blank z : common pad (get blank 0 z) /\ detail Stop pad (get blank 0 z).
Proof. unfold blank. rewrite const_unfold,const_unfold,const_unfold.
  unfold A,pad. expose. repeat split; lia.
Qed.
(* The tighter mass budget (11) also controls the new third row. *)
Definition tight r s :=
  64*ff s+32*fp s <= 64*Y r+3*(8*(fh r-fp r)+a8 r)+1408.

Lemma basic {r a m z e0} : Sweep.Bound e0 a m r -> e0<=42 -> 0<=m -> 0<=z ->
  positive (get r m z) /\ static (get r m z).
Proof.
  destruct r as [[d g c] [[e h p] [[f i l] t]]]. intros B E0 M0 Z0.
  do 3 match type of B with Sweep.Bound _ _ _ (_ >> _) =>
    let G:=fresh in apply Sweep.tail_mass in B; destruct B as (? & ? & G & ? & ? & ? & ? & ? & B)
  end. expose. repeat split; lia.
Qed.

Lemma run_val {x v r t L D} : Sweep.Run L D x v r t -> L<=x+gap r.
Proof. destruct 1; cbn [gap]; lia. Qed.
Lemma local_rows {r s x v a m L D slack} gate k z :
  Sweep.Run L D x v r s -> 0<=v<=2 -> Sweep.Bound slack a m r -> k<=13 ->
  (24<=L /\ 47<=D /\ slack<=42 /\ 2*gate+4<=L) ->
  let u:=get r m (2*x) in let w:=get s (m+2*x+dim r+k) z in
  (common u w /\ (slack<=11 -> tight u w)) /\ (exists b, detail b u w) /\ (gap s<gate -> direct u w).
Proof.
  destruct r as [[d g c] [[e h p] [[f i l] [[j b q] t]]]].
  intros H V B K (Lo&D0&Sl&G0). pose proof (run_val H) as U. cbn [gap] in U.
  do 4 match type of B with Sweep.Bound _ _ _ (_ >> _) =>
    let G:=fresh in apply Sweep.tail_mass in B; destruct B as (? & ? & G & ? & ? & ? & ? & ? & B)
  end.
  destruct (view H V).
  3: match goal with
     | T : Sweep.Run _ _ _ _ (C e h p >> _) _ |- _ => destruct (view T ltac:(lia))
     end.
  5: match goal with
     | T : Sweep.Run _ _ _ _ (C f i l >> _) _ |- _ =>
       pose proof (third T ltac:(lia) ltac:(lia))
     end.
  all: cbn zeta; split; [unfold tight; expose; repeat split; lia|split].
  1: exists Join. 3: exists Stop. 5: exists Merge. 7,9: exists Plain.
  all: expose; cbn [gap]; repeat split; lia.
Qed.

End Frame27.

Module LP27.
Import ZArith Lia List.
Import ListNotations.

(* A small Farkas-certificate checker over unbounded integers. The
   coefficient vectors may have arbitrary length; no truncation. *)
Local Open Scope Z_scope.

Definition point := nat -> Z.
Definition form := list (nat * Z).
Definition single (i:nat) : form := [(i,1)].
Definition times (k:Z) (u:form) : form := map (fun t => (fst t,k*snd t)) u.
Definition minus (u v:form) : form := u ++ times (-1) v.
Fixpoint val (a:point) (u:form) : Z :=
  match u with
  | [] => 0
  | (i,q)::l => q*a i+val a l
  end.
Definition valid a u := 0<=val a u.
Definition holds a := Forall (valid a).

Lemma val_one a i : val a (single i)=a i.
Proof. change (1*a i+0=a i). lia. Qed.
Lemma val_app a u v : val a (u++v)=val a u+val a v.
Proof. induction u as [|[i x] u IH]; cbn [val app]; lia. Qed.
Lemma val_times a k u : val a (times k u)=k*val a u.
Proof.
  unfold times. induction u as [|[i x] u IH]; cbn [map fst snd val]; [ring|].
  rewrite IH. ring.
Qed.
Lemma val_minus a u v : val a (minus u v)=val a u-val a v.
Proof. unfold minus. rewrite val_app,val_times. ring. Qed.

Fixpoint credit (i:nat) (q:Z) (l:list Z) : list Z :=
  match i,l with
  | O,[] => [q]
  | O,h::t => (h+q)::t
  | S j,[] => 0::credit j q []
  | S j,h::t => h::credit j q t
  end.
Fixpoint value (a:point) (l:list Z) : Z :=
  match l with [] => 0 | h::t => h*a O+value (fun i => a (S i)) t end.
Lemma credit_ok i q l a : value a (credit i q l)=q*a i+value a l.
Proof.
  induction i in l,a|-*; destruct l; cbn [credit value]; try rewrite IHi; cbn [value]; ring.
Qed.
Fixpoint deposit k (u:form) l :=
  match u with
  | [] => l
  | (i,q)::r => credit i (k*q) (deposit k r l)
  end.
Lemma deposit_ok a k u l : value a (deposit k u l)=k*val a u+value a l.
Proof.
  induction u as [|[i x] r IH]; cbn [val deposit]; [ring|].
  rewrite credit_ok,IH. ring.
Qed.
Definition cert := list (nat * positive).
Fixpoint deduct (rows:list form) (c:cert) l :=
  match c with
  | [] => l
  | (i,m)::t => deposit (Z.neg m) (nth i rows []) (deduct rows t l)
  end.
Lemma deduct_ok a rows c l : holds a rows -> value a (deduct rows c l)<=value a l.
Proof.
  intro V. induction c as [|[i m] c IH]; cbn [deduct]; [lia|].
  rewrite deposit_ok. assert (valid a (nth i rows [])).
  { destruct (lt_dec i (length rows)).
    - unfold holds in V. rewrite Forall_forall in V. apply V,nth_In. assumption.
    - rewrite nth_overflow by lia. apply Z.le_refl. }
  unfold valid in *. assert (Z.neg m < 0) by reflexivity. nia.
Qed.
(* Two bit sets select the inequalities and the slack coordinates.
   Eliminate the other coordinates over the integers. The entries
   at 100 and 101+i track a multiplier of the goal and of row i.
   Only the final residual test has to be proved correct. *)
Module Basis.
Definition bit (m:N) i := N.testbit m (N.of_nat i).
Fixpoint sparse (m:N) (i:nat) (v:list Z) : form :=
  match v with
  | []=>[]
  | z::t=>let a:=sparse m (S i) t in
          if (Z.eqb z 0 || bit m i)%bool then a else ((99-i)%nat,z)::a
  end.
Definition init m r n := rev_append (sparse m O (deposit 1 r [])) (single n).

Fixpoint plus (a b:form) : form :=
  match a with
  | []=>b
  | (i,x)::r=>
    let fix step b :=
      match b with
      | []=>a
      | (j,y)::s=>
        match Nat.compare i j with
        | Lt=>(i,x)::plus r b
        | Gt=>(j,y)::step s
        | Eq=>let z:=x+y in let t:=plus r s in if z =? 0 then t else (i,z)::t
        end
      end in step b
  end.
Definition zap x y r s :=
  let '(_,(u,v)):=Z.ggcd x y in plus (times v r) (times (-u) s).
Fixpoint put (bs:list form) a :=
  match bs,a with
  | (((j,y)::s) as q)::t, (i,x)::r=>
    match Nat.compare i j with
    | Lt=>a::bs
    | Eq=>q::put t (zap x y r s)
    | Gt=>q::put t a
    end
  | _,_=>a::bs
  end.
Fixpoint reduce (bs:list form) (a:form) :=
  match bs,a with
  | ((j,y)::s)::t,(i,x)::r=>
    if Nat.eqb i j then reduce t (zap x y r s) else reduce t a
  | _,_=>a
  end.
Definition build (rows:list form) (m:N*N) target :=
  let step a i:=if bit (fst m) i then
    put a (init (snd m) (nth i rows []) (101+i)%nat) else a in
  let pivots:=fold_left step (seq 0 (length rows)) [] in
  let residual:=reduce pivots (init (snd m) target 100%nat) in
  match residual with
  | (_,d)::l=>(Z.to_pos (Z.abs d),map (fun p=>((fst p-101)%nat,Z.to_pos (Z.abs (snd p)))) l)
  | _=>(1%positive,[])
  end.
End Basis.
Definition check (rows:list form) (bits:N*N) (u:form) :=
  let '(q,c):=Basis.build rows bits u in
  forallb (Z.leb 0) (deduct rows c (deposit (Z.pos q) u [])).
Lemma value_ok {a l} : (forall i,0<=a i) -> forallb (Z.leb 0) l=true -> 0<=value a l.
Proof.
  induction l as [|h t IH] in a|-*; intros A B; cbn [value]; [lia|].
  cbn [forallb] in B. apply andb_prop in B as [B C]. apply Z.leb_le in B.
  apply Z.add_nonneg_nonneg; [apply Z.mul_nonneg_nonneg; auto|now apply IH].
Qed.
Lemma sound {a rows c u} : check rows c u=true ->
  (forall i,0<=a i) -> holds a rows -> valid a u.
Proof.
  unfold check. destruct (Basis.build rows c u) as [q p].
  intros K A V. pose proof (value_ok A K).
  pose proof (deduct_ok a rows p (deposit (Z.pos q) u []) V).
  rewrite deposit_ok in *. cbn [value] in *. unfold valid. nia.
Qed.

End LP27.

Module Rows27.
Import ZArith Lia List.
Import Frame27 LP27 ListNotations.
Local Open Scope Z_scope.

(* A frame and a birth marker at each index. Marker 0 means older
   history, marker (S i) means birth at index i. *)
Definition env (r:nat->frame) (u:nat->Z) : point := fun i =>
  let k := (i / 10)%nat in let f := r k in
  match (i mod 10)%nat with
  | 0%nat => fd f | 1%nat => fg f | 2%nat => fc f+1
  | 3%nat => fe f | 4%nat => fh f | 5%nat => fp f+1
  | 6%nat => ff f | 7%nat => fm f | 8%nat => fz f
  | _ => u k
  end.
Definition total (u:nat->Z) :=
  u 0%nat+u 1%nat+u 2%nat+u 3%nat+u 4%nat+u 5%nat+u 6%nat+u 7%nat.
Definition col i j := single (j+i*10)%nat.
Definition mark i := col i 9.
Definition unit := mark 0 ++ mark 1 ++ mark 2 ++ mark 3 ++
                   mark 4 ++ mark 5 ++ mark 6 ++ mark 7.
Definition d i:=col i 0.
Definition g i:=col i 1.
Definition c i:=minus (col i 2) unit.
Definition e i:=col i 3.
Definition h i:=col i 4.
Definition p i:=minus (col i 5) unit.
Definition f i:=col i 6.
Definition m i:=col i 7.
Definition z i:=col i 8.
Definition Xr i:=m i++times (-2) (g i)++d i++c i++times 6 unit.
Definition Yr i:=Xr i++times (-2) (h i)++e i++p i++times 6 unit.
Definition w i:=z i++times 2 (g i++c i).
Definition a i:=times 3 (z i++times 2 (minus (g i) (c i))).
Definition v i:=a i++times 8 (h i++p i).

Definition fixed i :=
 [minus (g i) (d i)++times 2 unit;
  minus (h i) (e i)++times 2 unit;
  minus (times 2 (e i)) (c i);
  times 2 (Xr i)++times (-2) (e i)++times (-3) (c i)++times (-2) (p i)++times 42 unit;
  times 2 (Yr i)++times (-2) (f i)++times (-3) (p i)++times 44 unit].
Definition usual i :=
  let j:=S i in
 [minus (m i++d i++z i++times 13 unit) (m j);
  minus (times 4 (d j)) (w i);
  times 4 (e i++p i)++w i++times (-4) (c j++d j)++times 16 unit;
  minus (Yr i) (p i++p j)++times 24 unit;
  times 16 (minus (Xr i) (e j))++a i++times 544 unit;
  times 64 (minus (Yr i) (f j))++times 3 (times 8 (h i)++a i)++times 2304 unit].
Definition deep i :=
  let j:=S i in
 [minus (w i) (times 4 (d j))++times 12 unit;
  minus (times 4 (g j)) (w i)++times 8 unit;
  minus (c j) (e i)++times 2 unit;
  minus (e i) (c j)].
Definition branch i b :=
  let j:=S i in
  match b with
  | Stop =>
    [minus (w i) (times 4 (d j))++times 52 unit;
     minus (times 4 (g j)) (w i);
     minus (times 3 unit) (c j);
     minus (e i) (e j)++times 13 unit;
     times 8 (minus (h j) (h i))++times (-1) (a i)++times 40 unit]
  | Join =>
    [w i++times 4 (minus (e i) (d j))++times 8 unit;
     times 8 (minus (g j) (h i))++times (-2) (w i)++times (-1) (a i)++times (-16) unit;
     minus (c j) (p i);minus (p i) (c j);minus (e j) (f i);minus (f i) (e j)]
  | Plain =>
    deep i++
    [minus (v i) (times 16 (e j))++times 64 unit;
     minus (times 16 (h j)) (v i)++times 80 unit;
     minus (f i) (p j)]
  | Merge =>
    deep i++
    [minus (times 16 (minus (e j) (f i))) (v i)++times 48 unit;
     v i++times 16 (minus (f i) (e j))++times 48 unit;
     times 32 (minus (h j) (e j))++times (-3) (times 8 (minus (h i) (p i))++a i)++times 160 unit]
  end.

Lemma env_pos r u :
  (forall i, positive (r i)) -> (forall i,0<=u i) -> forall i,0<=env r u i.
Proof.
  intros P U i. specialize (P (i/10)%nat). unfold positive in P.
  unfold env. destruct (i mod 10)%nat as [|[|[|[|[|[|[|[|[|j]]]]]]]]]; [lia..|apply U].
Qed.
Lemma val_col r u i j : (j<10)%nat ->
  val (env r u) (col i j)=
  match j with
  | 0%nat => fd (r i) | 1%nat => fg (r i) | 2%nat => fc (r i)+1
  | 3%nat => fe (r i) | 4%nat => fh (r i) | 5%nat => fp (r i)+1
  | 6%nat => ff (r i) | 7%nat => fm (r i) | 8%nat => fz (r i)
  | _ => u i end.
Proof.
  intros K. unfold col. rewrite val_one. unfold env.
  rewrite Nat.div_add,Nat.Div0.mod_add,Nat.div_small,Nat.mod_small by lia. reflexivity.
Qed.
Lemma val_mark r u i : val (env r u) (mark i)=u i.
Proof. unfold mark. rewrite val_col by lia. reflexivity. Qed.
Lemma val_unit r u : val (env r u) unit=total u.
Proof. unfold unit,total. rewrite !val_app,!val_mark. lia. Qed.

Lemma val_d r u i : val (env r u) (d i)=fd (r i).
Proof. unfold d. rewrite val_col by lia. reflexivity. Qed.
Lemma val_m r u i : val (env r u) (m i)=fm (r i).
Proof. unfold m. rewrite val_col by lia. reflexivity. Qed.
Lemma val_z r u i : val (env r u) (z i)=fz (r i).
Proof. unfold z. rewrite val_col by lia. reflexivity. Qed.

Section Decode.
Variables (r:nat->frame) (u:nat->Z).
Hypothesis T : total u=1.

Ltac decode :=
  unfold valid,Yr,Xr,v,a,w,d,g,c,e,h,p,f,m,z;
  repeat first [rewrite val_app|rewrite val_times|rewrite val_minus|
                rewrite val_unit|rewrite val_col by lia];
  cbn beta iota; lia.
Lemma fixed_ok i : static (r i) -> holds (env r u) (fixed i).
Proof.
  unfold static,Y,X,fixed. intro K. unfold holds. repeat apply Forall_cons; [decode..|apply Forall_nil].
Qed.
Lemma usual_ok i : common (r i) (r (S i)) -> holds (env r u) (usual i).
Proof.
  unfold common,Y,X,a8,w4,usual. intro K. unfold holds. repeat apply Forall_cons; [decode..|apply Forall_nil].
Qed.
Lemma deep_ok i : direct (r i) (r (S i)) -> holds (env r u) (deep i).
Proof.
  unfold direct,w4,deep. intro K. unfold holds. repeat apply Forall_cons; [decode..|apply Forall_nil].
Qed.
Lemma branch_ok i b : detail b (r i) (r (S i)) -> holds (env r u) (branch i b).
Proof.
  destruct b; unfold detail,direct,v16,a8,w4,branch,deep,holds; intro K;
    cbn [app]; repeat apply Forall_cons; try apply Forall_nil; decode.
Qed.
End Decode.

End Rows27.

Module Dual27.
Import ZArith Lia List.
Import Frame27 LP27 Rows27 ListNotations.
Local Open Scope Z_scope.

(* Integer roundings; their order compared to the actual kernels is
   checked separately, before using the theorem below. *)
Definition za (i:nat) := nth i
  [0;0;287500;474720;667000;851000;1035000;1314450;1669351;2120076] 0.
Definition db (i:nat) := nth i
  [0;-750000;375000;337500;449580;745241;880494;1037821;1392203;1750113] 0.
Definition mc (i:nat) := nth i
  [0;0;115000;189888;266800;340400;414000;525780;667740;848030;1076998] 0.
Definition er (i:nat) := nth i
  [-2454000000;-6216000000;18800000;43886560;83725320;138855400;
   210779160;305500520;428876752;588919292] 0.
Definition birth i := if (i <? 7)%nat then mark (S i) else [].
Fixpoint prior k i :=
  match i with
  | O => []
  | S j => times (za k) (z j) ++ times (db k) (d j) ++
           times (-er k) (birth j) ++ prior (S k) j
  end.
Definition testrow i :=
  times 500000 (z i) ++ times (er O) (birth i) ++
  times (-mc (S i)) (m O) ++ times (-1) (prior 1 i).
Fixpoint debt (r:nat->frame) (u:nat->Z) k i :=
  match i with
  | O => 0
  | S j => za k*fz (r j)+db k*fd (r j)-er k*u (S j)+debt r u (S k) j
  end.
Definition pressure r u i :=
  mc (S i)*fm (r O)+debt r u 1 i<=500000*fz (r i)+er O*u (S i).
Definition cutoff (u:nat->Z) := forall i, (7<=i)%nat -> u (S i)=0.
Lemma val_birth r u i : cutoff u -> val (env r u) (birth i)=u (S i).
Proof.
  intros A. unfold birth. destruct (i <? 7)%nat eqn:B; [apply val_mark|].
  symmetry. apply A. now apply Nat.ltb_ge.
Qed.
Lemma val_prior r u k i : cutoff u -> val (env r u) (prior k i)=debt r u k i.
Proof.
  intros A. induction i in k|-*; cbn [prior debt]; [reflexivity|].
  rewrite !val_app,!val_times,val_z,val_d,val_birth,IHi by assumption. ring.
Qed.
Lemma testrow_ok r u i : cutoff u -> pressure r u i -> valid (env r u) (testrow i).
Proof.
  unfold pressure,valid,testrow. intros A B.
  rewrite !val_app,!val_times,val_z,val_m,val_birth,val_prior by assumption. lia.
Qed.

Definition base_rows :=
  [minus (m O) (times 4920 (mark O))] ++
  flat_map fixed (seq 0 10) ++
  flat_map usual (seq 0 9) ++
  map testrow (seq 0 10) ++ deep 8.
Fixpoint additional (i:nat) (l:list mode) :=
  match l with
  | [] => []
  | b::t => branch i b ++ additional (Nat.pred i) t
  end.
Definition rows l := base_rows ++ additional 7 l.
Definition target :=
  (z 9 ++ times 2 (minus (g 9) (c 9)) ++ times (-300) unit).

Definition solved l := exists c, check (rows l) c target=true.

Section Witness.
Variables (r:nat->frame) (u:nat->Z) (b:nat->mode).
Hypothesis (T:total u=1) (K:cutoff u)
           (A:4920*u O<=fm (r O))
           (F:forall i,(i<=9)%nat -> static (r i))
           (C:forall i,(i<9)%nat -> common (r i) (r (S i)))
           (P:forall i,(i<=9)%nat -> pressure r u i)
           (D:direct (r 8%nat) (r 9%nat))
           (B:forall i,(i<8)%nat -> detail (b i) (r i) (r (S i))).
Lemma base_ok : holds (env r u) base_rows.
Proof.
  unfold holds,base_rows. repeat rewrite Forall_app. repeat split.
  - constructor; [unfold valid|constructor]. rewrite val_minus,val_times,val_mark,val_m. lia.
  - rewrite Forall_forall. intros l H. apply in_flat_map in H as (i & L & J).
    apply in_seq in L. pose proof (fixed_ok r u T i (F i ltac:(lia))) as G.
    unfold holds in G. rewrite Forall_forall in G. auto.
  - rewrite Forall_forall. intros l H. apply in_flat_map in H as (i & L & J).
    apply in_seq in L. pose proof (usual_ok r u T i (C i ltac:(lia))) as G.
    unfold holds in G. rewrite Forall_forall in G. auto.
  - apply Forall_map. rewrite Forall_forall. intros i H. apply in_seq in H.
    apply testrow_ok; [exact K|apply P; lia].
  - apply deep_ok; assumption.
Qed.

Fixpoint follows (i:nat) (l:list mode) : Prop :=
  match l with
  | [] => True
  | a::t => a=b i /\ follows (Nat.pred i) t
  end.
Lemma more_ok i l : (i<8)%nat -> follows i l -> holds (env r u) (additional i l).
Proof.
  induction l as [|a l IH] in i|-*; cbn [additional follows]; intros I G; [constructor|].
  destruct G as [-> H]. unfold holds. rewrite Forall_app. split.
  - apply branch_ok; [assumption|now apply B].
  - apply IH; [lia|exact H].
Qed.
Theorem combine : (exists l,follows 7 l /\ solved l) ->
  (forall i, positive (r i)) -> (forall i,0<=u i) ->
  300<=fz (r 9%nat)+2*(fg (r 9%nat)-fc (r 9%nat)).
Proof.
  intros [l [L [k V]]] E U.
  assert (H:holds (env r u) (rows l)).
  { unfold rows,holds. rewrite Forall_app. split; [exact base_ok|apply more_ok; [lia|exact L]]. }
  pose proof (sound V (env_pos r u E U) H) as G.
  unfold valid,target,g,c in G.
  rewrite !val_app,val_times,val_times,val_minus,val_minus,
    val_unit,val_z,!val_col in G by lia. cbn beta iota in G. lia.
Qed.
End Witness.

End Dual27.

Module Cover27.
Import Frame27 Dual27 LP27 List ListNotations NArith.
(* A leaf selects a dual basis for all completions of a suffix.
   Reading the modes backwards avoids splitting any earlier than needed. *)
Inductive tree := leaf (m s:N) | fork (a b c d:tree).
Fixpoint verify (t:tree) (f:list mode -> N*N -> bool) :=
  match t with
  | leaf m s => f [] (m,s)
  | fork a b c d =>
    let run k h := verify k (fun l=>f (h::l)) in
    (run a Stop && run b Join && run c Plain && run d Merge)%bool
  end.
Lemma cover t f : verify t f=true ->
  forall b i, exists l, follows b i l /\ exists u,f l u=true.
Proof.
  induction t as [m s | a A c C d D e E] in f|-*; cbn [verify].
  - intros H b i. exists []. split; [exact I|eauto].
  - rewrite !Bool.andb_true_iff. intros [[[Ha Hc] Hd] He] b i.
    destruct (b i) eqn:B;
      [destruct (A _ Ha b (Nat.pred i)) as [l [L H]]
      |destruct (C _ Hc b (Nat.pred i)) as [l [L H]]
      |destruct (D _ Hd b (Nat.pred i)) as [l [L H]]
      |destruct (E _ He b (Nat.pred i)) as [l [L H]]];
      exists (b i::l); (split; [split; [reflexivity|exact L]|rewrite B; exact H]).
Qed.
End Cover27.

Module Witness27.
Import Frame27 LP27 Dual27 Cover27 NArith.
Definition hints := (fork
    (leaf 6438366977902902757346322016803291137 314665741005479715838100865)
    (fork
      (leaf 1299777206873830028345573130631943618561 316917826066163219335803569537)
      (leaf 490276708413641938789052262259815578113 44164162508298959223786753)
      (leaf 1808871529274337561683330465039204956673 44164161643607577365581057)
      (leaf 3850565730795017030893782512504203200513 44163940287182275300558081))
    (leaf 14403350357657388300226724223315935233 317227353576994697445222122881)
    (fork
      (leaf 2577165310823143926809369119273829531649 309787536428939256196760961)
      (leaf 960824067948705954483744420692199438849 605348353523681843219713)
      (fork
        (leaf 335713602526426836988419462907899190771713 309787278457971922783438209)
        (leaf 128821923438496251355020914150086718081025 309787278458249004007556353)
        (fork
          (leaf 42977177566123077551488605089594180759013377 38685921375608772464215425)
          (leaf 61096533039929208853693626934132231641971201 38685921375573609564867969)
          (leaf 125211175485704740483282135577252974774155265 605053205635816057210113)
          (leaf 143330530959510871784871957930471785977300993 605053205617948980675841))
        (leaf 989055747014628687146270015672286190454785 309787278530025140248642945))
      (leaf 7681400814637241136808885742668985629185 605126997098118319967489))).
Theorem all_modes b : exists l,follows b 7 l /\ solved l.
Proof.
  apply (cover hints (fun l c=>check (rows l) c target)).
  Helper.native_check_eq.
Qed.
End Witness27.

Module Trace27.
Import Individual62.
Import ZArith Lia List QArith Lqa.
Import Star27 Clock27 Safety27 Qr27 Frame27 Dual27 ListNotations.
Local Open Scope Z_scope.

(* The latest input is still pending; all earlier inputs have already
   been charged and all earlier scans have already returned. *)
Inductive Trace : list event -> tape -> Z -> Prop :=
| start : Trace [] blank 0
| step h r t x v m k :
    Trace h r m -> 108<=x -> 2<=dim r -> (v=0 \/ v=2) ->
    Run x v r t -> budget h (2*x) -> (h=[] -> 2454<=x) ->
    3<=k<=13 -> Bound 0 (m+2*x+dim r+k) t ->
    Trace (Call x v r::h) t (m+2*x+dim r+k).

Lemma trace_ok {h t m} : Trace h t m -> 0<=m /\ exists a, Bound a m t.
Proof.
  induction 1.
  - split; [lia|exists 3; apply blank_mass].
  - split; [lia|exists 0; assumption].
Qed.
Lemma trace_mass {h t m} : Trace h t m -> h<>[] -> 4920<=m.
Proof.
  induction 1 as [|h r t x v m k D IH X R V H A E K B]; [congruence|].
  intros _. destruct h; [|specialize (IH ltac:(discriminate)); lia].
  specialize (E eq_refl). inversion D; subst. change (dim blank) with 13 in *. lia.
Qed.

Local Open Scope Q_scope.
Local Notation q := inject_Z.

Lemma earlier {h r x v z} : budget (Call x v r::h) z -> budget h (2*x).
Proof.
  intros [T [_ K]].
  exists (Transfer27.source (q x) (q (dim r)) (q v) T).
  split; [|exact K]. rewrite Replay27.source0,inject_Z_mult. change (q x==2*q x*(1#2)). ring.
Qed.
Lemma starts x : budget [] (2*x) -> (2454<=x)%Z.
Proof.
  intro K. pose proof (charged seed K) as E.
  change (0<=q (2*x)*(1#2)+ -2454) in E. rewrite inject_Z_mult in E.
  rewrite Zle_Qle. unfold inject_Z in *. lra.
Qed.
Lemma logs {h t z} : Log h t -> budget h z -> exists m, Trace h t m.
Proof.
  induction 1 as [|h r t x v L IH X D V R] in z|-*; intros K; [exists 0%Z;constructor|].
  pose proof (earlier K) as P.
  destruct (IH _ P) as [m U]. destruct (trace_ok U) as [_ [a H]].
  assert (G:(2<=dim r)%Z).
  { destruct r as [[d g c] s]. apply tail_mass in H. cbn [dim]. lia. }
  destruct (run_mass _ _ _ _ R ltac:(lia) ltac:(lia) a m 0 H ltac:(lia)) as (k & A & B0).
  exists (m+2*x+dim r+(v+k))%Z. apply step; try assumption; [intros ->;now apply starts|lia|].
  replace (m+2*x+dim r+(v+k))%Z with (m+2*x+dim r+v+k)%Z by lia. exact B0.
Qed.

(* Every old call can pay its own mass increment using just 1/5 of
   beta. The oldest one has enough left over to pay for the whole
   convolution error, with room independent of the history length. *)
Lemma contribution k x d m b :
  (2<=k)%nat -> (108<=x)%Z -> (2<=d)%Z -> (0<=m)%Z -> (b<=13)%Z ->
  beta k*(1#5)*q (m+2*x+d+b) <=
    beta k*q x+B k*q d+beta (S k)*(1#5)*q m.
Proof.
  intros K X D M U.
  pose proof (B_bound k K) as F. pose proof (beta_pos k) as P.
  pose proof (beta_mono k (S k) ltac:(lia)) as G.
  assert (A : (1#5)*q (m+2*x+d+b)<=q x+(1#5)*q d+(1#5)*q m).
  { rewrite !inject_Z_plus,inject_Z_mult. rewrite Zle_Qle in X,U.
    unfold inject_Z in *. lra. }
  assert (L:0<=q m) by (change (q 0<=q m);now rewrite <- Zle_Qle).
  assert (R:0<=q d) by (change (q 0<=q d);rewrite <- Zle_Qle;lia).
  nra.
Qed.
Lemma first_contribution k x d b :
  (2<=k)%nat -> (2454<=x)%Z -> (2<=d)%Z -> (b<=13)%Z ->
  beta k*(1#5)*q (0+2*x+d+b)+260*beta k <= beta k*q x+B k*q d+0.
Proof.
  intros K X D U. pose proof (B_bound k K) as F. pose proof (beta_pos k) as P.
  assert (A : (1#5)*q (0+2*x+d+b)+260<=q x+(1#5)*q d).
  { rewrite !inject_Z_plus,inject_Z_mult. rewrite Zle_Qle in X,U.
    unfold inject_Z in *. lra. }
  assert (R:0<=q d) by (change (q 0<=q d);rewrite <- Zle_Qle;lia).
  nra.
Qed.
Lemma old_charge {h t m} k : Trace h t m -> h<>[] -> (2<=k)%nat ->
  beta k*(1#5)*q m+260*beta (Nat.pred (k+length h)) <= billQR k h.
Proof.
  induction 1 as [|h r t x v m b D IH X R V H A E K U] in k|-*; [congruence|].
  intros _ L. cbn [length billQR]. rewrite Nat.add_succ_r. cbn [Nat.pred].
  destruct h.
  - inversion D; subst. cbn [length billQR]. rewrite Nat.add_0_r. apply first_contribution; auto; lia.
  - specialize (IH (S k) ltac:(discriminate) ltac:(lia)). rewrite Nat.add_succ_l in IH.
    cbn [Nat.pred] in IH.
    pose proof (contribution k x (dim r) m b L X R (proj1 (trace_ok D)) ltac:(lia)).
    lra.
Qed.
End Trace27.

Module Slice27.
Import Individual62.
Import ZArith Lia List QArith Lqa.
Import Star27 Clock27 Safety27 Qr27 Frame27 Dual27 Trace27 ListNotations.
Local Open Scope Z_scope.

Definition flag (k i:nat) : Z := if Nat.eqb k i then 1 else 0.
Definition marks (n:nat) (h:list event) := flag (S n-length h).
Lemma flag_at k : flag k k=1.
Proof. unfold flag. now rewrite Nat.eqb_refl. Qed.
Lemma flag_off k i : k<>i -> flag k i=0.
Proof. intro G. unfold flag. apply Nat.eqb_neq in G. now rewrite G. Qed.
Lemma marks_succ n e h : marks (S n) (e::h)=marks n h.
Proof. reflexivity. Qed.

(* The older part to the left of index zero is represented by [Trace].
   Short histories have [pad] before the first call. *)
Inductive Slice (r:nat->frame) : nat -> list event -> tape -> Z -> Z -> Prop :=
| fresh n z :
    (forall j,(j<n)%nat -> r j=pad) ->
    r n=get blank 0 z -> 0<=z -> budget [] z ->
    Slice r n [] blank 0 z
| old h t m z :
    h<>[] -> Trace h t m -> Log h t -> budget h z -> 0<=z ->
    r O=get t m z ->
    Slice r O h t m z
| advance n h s t x v m k z :
    Slice r n h s m (2*x) -> 0<=x -> 2<=dim s ->
    Trace (Call x v s::h) t k -> Log (Call x v s::h) t ->
    budget (Call x v s::h) z -> 0<=z ->
    r (S n)=get t k z ->
    common (r n) (r (S n)) ->
    (exists b, detail b (r n) (r (S n))) ->
    (gap t<42 -> direct (r n) (r (S n))) ->
    Slice r (S n) (Call x v s::h) t k z.

Lemma last {r n h t m z} : Slice r n h t m z ->
  Trace h t m /\ Log h t /\ budget h z /\ 0<=z /\ r n=get t m z.
Proof. destruct 1; repeat split; first [assumption|constructor]. Qed.
Lemma build n h t m z : Trace h t m -> Log h t -> budget h z -> 0<=z ->
  forall tail:nat->frame, exists r, Slice r n h t m z /\ forall i,(n<i)%nat -> r i=tail i.
Proof.
  induction n as [|n IH] in h,t,m,z|-*; intros U D E Z tl.
  - exists (fun i=>match i with O=>get t m z | _=>tl i end). split.
    + destruct h; [inversion U; subst; apply fresh; simpl; auto;lia|apply old; auto;discriminate].
    + intros [|i]; [lia|reflexivity].
  - destruct U as [|h s t x v m k U X G V R P A K B0].
    + exists (fun i=>if Nat.ltb i (S n) then pad else
                          if Nat.eqb i (S n) then get blank 0 z else tl i).
      split.
      * apply fresh; auto.
        -- intros j J. apply Nat.ltb_lt in J. now rewrite J.
        -- now rewrite Nat.ltb_irrefl,Nat.eqb_refl.
      * intros i I. rewrite (proj2 (Nat.ltb_ge i (S n)) ltac:(lia)). rewrite (proj2 (Nat.eqb_neq i (S n)) ltac:(lia)). reflexivity.
    + assert (L: Log h s) by (inversion D; subst; assumption).
      destruct (IH _ _ _ _ U L P ltac:(lia)
        (fun i => if Nat.eqb i (S n) then get t (m+2*x+dim s+k) z else tl i))
        as (r & W & T).
      pose proof (T (S n) ltac:(lia)) as F0. rewrite Nat.eqb_refl in F0.
      pose proof (last W) as (_ & _ & _ & _ & F1).
      destruct (trace_ok U) as [_ [a H]].
      destruct (local_rows 42 k z R ltac:(lia) H ltac:(lia) ltac:(repeat split;lia)) as ([C _] & A0 & A1).
      exists r. split.
      * eapply advance; [exact W|lia|lia|eapply step; eassumption|exact D|exact E|exact Z|exact F0|..];
          rewrite F1,F0; assumption.
      * intros i I. rewrite T by lia. rewrite (proj2 (Nat.eqb_neq i (S n)) ltac:(lia)). reflexivity.
Qed.

End Slice27.

Module Charge27.
Import Individual62.
Import ZArith Lia List QArith Lqa.
Import Star27 Clock27 Safety27 Qr27 Frame27 Dual27 Trace27 Slice27 ListNotations.
Local Open Scope Q_scope.
Local Notation q := inject_Z.

Lemma round_err k : (k<=9)%nat -> 1000000*err k<=q (er k).
Proof.
  intro K. destruct k as [|[|[|[|[|[|[|[|[|[|k]]]]]]]]]];
    [vm_compute; discriminate..|lia].
Qed.
Lemma round_ab k : (k<=9)%nat ->
  2*q (za k)<=1000000*beta k /\ q (db k)<=1000000*B k.
Proof.
  intro K. rewrite B_small by assumption.
  destruct k as [|[|[|[|[|[|[|[|[|[|k]]]]]]]]]];
    [split; vm_compute; discriminate..|lia].
Qed.
Lemma round_m k : (k<=10)%nat ->
  q (mc k)<=1000000*beta k*(1#5).
Proof.
  intro K. destruct k as [|[|[|[|[|[|[|[|[|[|[|k]]]]]]]]]]];
    [vm_compute; discriminate..|lia].
Qed.
Lemma subpay k x d : (k<=9)%nat -> (0<=x)%Z -> (2<=d)%Z ->
  q (za k*(2*x)+db k*d)<=1000000*(beta k*q x+B k*q d).
Proof.
  intros K X D. destruct (round_ab k K) as [Y G].
  assert (P:0<=q x) by (change (q 0<=q x);now rewrite <- Zle_Qle).
  assert (U:0<=q d) by (change (q 0<=q d);rewrite <- Zle_Qle;lia).
  rewrite inject_Z_plus,!inject_Z_mult. change (q 2) with 2. nra.
Qed.
Lemma old_pay h t m k : Trace h t m -> h<>[] -> (2<=k<=10)%nat ->
  q (mc k*m)<=1000000*(billQR k h-err (Nat.pred (k+length h))).
Proof.
  intros D H K. pose proof (trace_ok D) as [G _].
  pose proof (old_charge k D H ltac:(lia)).
  pose proof (round_m k ltac:(lia)).
  pose proof (cost_upper (Nat.pred (k+length h)) ltac:(destruct h; [congruence|cbn [length];lia])).
  assert (0<=q m) by (change (q 0<=q m);now rewrite <- Zle_Qle).
  rewrite inject_Z_mult. nra.
Qed.

Local Open Scope Z_scope.
Lemma pad_debt r i n k : (forall j,(j<n)%nat -> r j=pad) -> (i<=n)%nat ->
  debt r (marks n []) k i=0.
Proof.
  intros A I. induction i as [|i IH] in k,I|-*; [reflexivity|].
  cbn [debt]. rewrite (A i ltac:(lia)),(IH (S k) ltac:(lia)).
  unfold marks. rewrite flag_off by (cbn [length];lia).
  unfold pad. cbn [fd fz]. ring.
Qed.
Lemma get_fields t m z :
  fm (get t m z)=m /\ fz (get t m z)=z /\ fd (get t m z)=dim t /\
  fg (get t m z)-fc (get t m z)=gap t.
Proof. destruct t as [[d g c] [[e h p] t]]. repeat split. Qed.
Local Close Scope Z_scope.

(* A row ending at i, but viewed with k-1 further calls to its right.
   The error is carried as a single charge at the marked birth slot. *)
Definition line r i h k := (mc (k+i)*fm (r O) + debt r (marks i h) k i -
  er (Nat.pred k)*marks i h (S i))%Z.
Lemma limit {r i h t m z} : Slice r i h t m z ->
  forall k, (1<=k)%nat -> (2<=k+i<=10)%nat ->
  q (line r i h k)<=1000000*(billQR k h-err (Nat.pred (k+length h))).
Proof.
  induction 1 as [n z A U Z R | h t m z H D L P Z U |
      n h s t x v m b z W IH X G D L P Z F C B0 K].
  - intros k E J. unfold line. rewrite pad_debt by (try assumption;lia).
    assert (M:(fm (r O)=0)%Z).
    { destruct n. rewrite U. apply get_fields. rewrite A by lia. reflexivity. }
    rewrite M. unfold marks. cbn [length billQR]. rewrite Nat.sub_0_r,Nat.add_0_r,flag_at.
    replace (mc (k+n)*0+0-er (Nat.pred k)*1)%Z with (-(er (Nat.pred k)))%Z by lia.
    rewrite inject_Z_opp. pose proof (round_err (Nat.pred k) ltac:(lia)). lra.
  - intros k E J. unfold line. rewrite Nat.add_0_r. rewrite U.
    destruct (get_fields t m z) as [M _]. rewrite M. cbn [debt].
    unfold marks. rewrite flag_off by (destruct h;[congruence|cbn [length];lia]).
    replace (mc k*m+0-er (Nat.pred k)*0)%Z with (mc k*m)%Z by lia.
    apply old_pay with t; [assumption|assumption|lia].
  - intros k E J. specialize (IH (S k) ltac:(lia) ltac:(lia)).
    pose proof (last W) as (_ & _ & _ & _ & A).
    destruct (get_fields s m (2*x)) as [_ [R [T _]]].
    assert (M : (marks (S n) (Call x v s::h) (S (S n))=0)%Z).
    { unfold marks. apply flag_off. cbn [length]. lia. }
    assert (Y : line r (S n) (Call x v s::h) k =
      (za k*(2*x)+db k*dim s + line r n h (S k))%Z).
    { unfold line. rewrite M,marks_succ,Nat.add_succ_r,Nat.add_succ_l.
      cbn [debt Nat.pred]. rewrite A,R,T. ring. }
    rewrite Y,inject_Z_plus. cbn [length billQR]. rewrite Nat.add_succ_r,Nat.add_succ_l in *.
    pose proof (subpay k x (dim s) ltac:(lia) X G). lra.
Qed.
End Charge27.

Module Long27.
Import Individual62.
Import ZArith Lia List QArith Lqa.
Import Star27 Clock27 Safety27 Qr27 Frame27 Dual27 Witness27
  Trace27 Slice27 Charge27 ListNotations.
Local Open Scope Z_scope.
Local Notation q := inject_Z.

Lemma large z : budget [] z -> 4908<=z.
Proof.
  intro H. pose proof (charged seed H) as E.
  change (0<=q z*(1#2)+ -2454)%Q in E.
  rewrite Zle_Qle. unfold inject_Z in *. lra.
Qed.
Lemma current {r i h t m z} : Slice r i h t m z -> (i<=9)%nat ->
  pressure r (marks i h) i.
Proof.
  intros W I. destruct (last W) as (T & D & P & Z & A).
  assert (U:fz (r i)=z) by (rewrite A;apply get_fields).
  unfold pressure. rewrite U.
  destruct (Nat.eq_dec i O) as [->|G].
  - change (0*fm (r O)+0<=500000*z+(-2454000000)*marks O h 1%nat).
    destruct h.
    + pose proof (large _ P). change (marks O [] 1%nat) with 1. lia.
    + change (marks O (e::h) 1%nat) with 0. lia.
  - pose proof (limit W 1%nat ltac:(lia) ltac:(lia)) as L.
    pose proof (charged D P) as C.
    assert (B:line r i h 1<=500000*z).
    { rewrite Zle_Qle,inject_Z_mult. change (q 500000) with 500000%Q.
      change (q (line r i h 1)<=1000000*(billQR 1 h-err (length h)))%Q in L. lra. }
    unfold line in B. cbn [Nat.pred Nat.add] in B. lia.
Qed.

Lemma prefix {r i h t m z} : Slice r i h t m z -> (i<=9)%nat ->
   (4920*marks i h O<=fm (r O)) /\
   (forall j,(j<=i)%nat -> positive (r j) /\ static (r j) /\ pressure r (marks i h) j) /\
   (forall j,(j<i)%nat -> common (r j) (r (S j)) /\ exists b, detail b (r j) (r (S j))).
Proof.
  intros W. induction W as [n z A U Z R | h t m z H D L P Z U |
      n h s t x v m b z W IH X G D L P Z F C B0 K]; intro N.
  - split.
    + unfold marks. rewrite flag_off by (cbn [length];lia).
      destruct n. rewrite U. destruct (get_fields blank 0 z) as [M _]. lia.
      rewrite A by lia. apply Z.le_refl.
    + split; intros j J.
      * destruct (Nat.eq_dec j n) as [->|L].
        -- pose proof (current (fresh r n z A U Z R) N) as E.
           rewrite U. destruct (basic blank_mass ltac:(lia) ltac:(lia) Z). tauto.
        -- unfold pressure. rewrite pad_debt by (try assumption;lia).
           rewrite (A j ltac:(lia)), (A O ltac:(lia)).
           unfold marks. rewrite flag_off by (cbn [length];lia).
           destruct padded as [Q [T _]]. split; [exact Q|]. split; [exact T|].
           unfold pad. cbn [fm fz]. lia.
      * rewrite (A j J). destruct (Nat.eq_dec (S j) n) as [E|E].
        -- rewrite E,U. destruct (to_blank z). eauto.
        -- rewrite A by lia. destruct padded as [_ [_ [G B]]]. eauto.
  - split.
    + change (4920*marks O h O<=fm (r O)). unfold marks.
      replace (1-length h)%nat with O by (destruct h;[congruence|cbn [length];lia]).
      rewrite flag_at,U. destruct (get_fields t m z) as [M _]. pose proof (trace_mass D H). lia.
    + split; intros j J; [assert (j=O) by lia;subst j|lia].
      pose proof (current (old r h t m z H D L P Z U) N).
      destruct (trace_ok D) as [Q [a E]].
      destruct (basic E ltac:(lia) Q Z). rewrite U. tauto.
  - specialize (IH ltac:(lia)). destruct IH as (M & Q & V).
    rewrite marks_succ. split; [assumption|]. split; intros j J.
    + destruct (Nat.eq_dec j (S n)) as [->|E]; [|apply Q;lia].
      pose proof (current
        (advance _ _ _ _ _ _ _ _ _ _ W X G D L P Z F C B0 K) N) as E.
      rewrite marks_succ in E.
      destruct (trace_ok D) as [H [a I]].
      destruct (basic I ltac:(lia) H Z). rewrite F. tauto.
    + destruct (Nat.eq_dec j n) as [->|E]; [auto|apply V;lia].
Qed.

Lemma flagged h : (3<=length h)%nat ->
  Rows27.total (marks 9 h)=1 /\ cutoff (marks 9 h) /\ forall i, 0<=marks 9 h i.
Proof.
  intro L. unfold marks. assert ((10-length h)<=7)%nat by lia.
  split.
  - destruct (10-length h)%nat as [|[|[|[|[|[|[|[|j]]]]]]]]; [reflexivity..|lia].
  - split; intros i.
    + intro I. apply flag_off. lia.
    + unfold flag. destruct (Nat.eqb _ _); lia.
Qed.

Lemma modes r n :
  (forall j,(j<n)%nat -> exists b, detail b (r j) (r (S j))) ->
  exists b, forall j,(j<n)%nat -> detail (b j) (r j) (r (S j)).
Proof.
  induction n as [|n IH]; intro P.
  - exists (fun _:nat => Stop). intros; lia.
  - destruct (IH ltac:(intros;apply P;lia)) as [b B].
    destruct (P n ltac:(lia)) as [a A].
    exists (fun j=>if Nat.eqb j n then a else b j).
    intros j J. destruct (Nat.eqb j n) eqn:E.
    + apply Nat.eqb_eq in E. now subst.
    + apply Nat.eqb_neq in E. apply B. lia.
Qed.

Theorem long_safe : Safety27.long_safe.
Proof.
  intros h t z D L Z B G.
  destruct (logs D B) as [m T].
  destruct (build 9 _ _ _ _ T D B ltac:(lia) (fun _=>pad)) as (r & W & Tail).
  pose proof (last W) as (_ & _ & _ & _ & A).
  assert (R : direct (r 8%nat) (r 9%nat)).
  { inversion W; subst; [cbn in L;lia|auto]. }
  destruct (prefix W ltac:(lia)) as (M & J & K).
  destruct (modes r 8 ltac:(intros j J0;apply (proj2 (K j ltac:(lia))))) as (b & Q).
  destruct (flagged _ L) as (U & H & E).
  assert (P:forall i,positive (r i)).
  { intro i. destruct (le_dec i 9) as [I|I]; [apply (proj1 (J _ I))|].
    rewrite Tail by lia. exact (proj1 padded). }
  pose proof (combine r (marks 9 h) b U H M
    (fun i I => proj1 (proj2 (J i I))) (fun i I=>proj1 (K i I))
    (fun i I=>proj2 (proj2 (J i I))) R Q (all_modes b) P E) as Y.
  rewrite A in Y. destruct (get_fields t m z) as [_ [N [_ V]]]. now rewrite N,V in Y.
Qed.

End Long27.

(* One payment algebra for both initial tapes.  The stronger demand
   (74 on #27, 11 on #32) is on W, not just on the constant term. *)
Module Funds.
Import Individual62 Lia ZArith QArith Lqa List.
Import Star27 Sweep Series27 Transfer27 Birth27 Low27 Cone27 Window27 ListNotations.
Export Replay27 (replay, bill, lag_step, replay_formula, measured, source0, source1).
Local Open Scope Q_scope.
Local Notation q := inject_Z.
Local Notation row := Star27.C.
Local Notation cst := constant.

Definition fuel (w:Q) T := exists X D W,
  pos X /\ pos D /\ pos W /\ w<=W O /\ T ≡ (X+H*D+(one-H)*W)%fps.
Definition plain := fuel 0.

Lemma fuel0 {w T} : fuel w T -> w<=T O.
Proof.
  intros (X & D & W & P & _ & _ & K & F). rewrite (F O).
  unfold sub,add,opp. cbn [mul]. coefficient (H O). coefficient (one O).
  specialize (P O). lra.
Qed.
Lemma plain_pos P : pos P -> plain P.
Proof.
  intro K. exists P, zero, zero.
  split; [assumption|]. split; [apply const_pos; lra|].
  split; [apply const_pos; lra|]. split; [apply Qle_refl|ring].
Qed.
Lemma push {P x d v} : plain P -> 0<=x -> 0<=d -> 0<=v -> plain (source x d v P).
Proof.
  intros (X & D & W & A0 & B & G & _ & F) N K U.
  exists (cst x+L*X)%fps, (cst d+L*D)%fps, (L*(cst v+W))%fps.
  assert (J0:pos (L*(cst v+W))%fps).
  { apply mul_pos; [apply lag_pos|apply plus_pos; [apply const_pos|]]; auto. }
  split; [apply plus_pos; [apply const_pos|apply mul_pos; [apply lag_pos|]]; auto|].
  split; [apply plus_pos; [apply const_pos|apply mul_pos; [apply lag_pos|]]; auto|].
  split; [assumption|]. split; [apply J0|]. unfold source,V. rewrite F. ring.
Qed.
Lemma reserve b P w : plain P -> 0<=b -> b<=w -> fuel b (tailP P w).
Proof.
  intros (X & D & W & A0 & B & G & _ & F) N K.
  exists X,D,(W+cst w)%fps. split; [assumption|]. split; [assumption|].
  split; [apply plus_pos; [auto|apply const_pos; lra]|].
  split; [unfold add; cbn [constant]; specialize (G O); lra|].
  unfold tailP. rewrite F. ring.
Qed.
Lemma end_plain {b} T gain k y :
  fuel b T -> 0<=gain -> 0<=k -> 0<=y -> plain (endpoint T gain k y).
Proof.
  intros (X & D & W & A0 & B & G & N & F) U K Y.
  exists (X+cst (gain+y+(5#2)))%fps, (D+cst (2*k))%fps, W.
  split; [apply plus_pos; [auto|apply const_pos; lra]|].
  split; [apply plus_pos; [auto|apply const_pos; lra]|].
  split; [assumption|]. split; [apply G|]. unfold endpoint,unpaid. rewrite F. liftq. ring.
Qed.

Lemma replay_eq h P R : P ≡ R -> replay h P ≡ replay h R.
Proof. intro E. rewrite !replay_formula,E. reflexivity. Qed.

Local Open Scope Z_scope.
Lemma qle i j : i<=j -> (q i<=q j)%Q.
Proof. now rewrite <-Zle_Qle. Qed.
Lemma qnon i : 0<=i -> (0<=q i)%Q.
Proof. apply (qle 0). Qed.
Lemma qsub i j : q (i-j) == (q i-q j)%Q.
Proof. unfold Z.sub. rewrite inject_Z_plus,inject_Z_opp. reflexivity. Qed.

Definition livepay d E := Prepay E /\ (d<>3 -> E=zero).
Lemma no_pay d : livepay d zero.
Proof. split; [constructor|auto]. Qed.
Lemma r_pay d l : d=3 -> 0<=l<=1 -> livepay d (ER (q l)).
Proof.
  intros D0 K. split; [destruct (Z.eq_dec l 0); [subst l|replace l with 1 by lia];
    constructor|congruence].
Qed.
Lemma pre_wait d l E : livepay (d-2) E -> 0<=l<=1 ->
  Wait (add (EW (q l)) E).
Proof.
  intros [K _] N. destruct (Z.eq_dec l 0); [subst l|replace l with 1 by lia];
    constructor; assumption.
Qed.

Inductive edge : Z -> tape -> Z -> tape -> Prop :=
| edgeD x d g c t n : x+g-c=8*n ->
    edge x (row d g c >> t) (12*n) t
| edgeR x d g c t n l : x+g-c=8*n+4+2*l -> 0<=l<=1 -> dim t=3 ->
    edge x (row d g c >> t) (12*n+8-8*l) t
| edgeM x d g c t n : x+g-c=8*n+2 ->
    edge x (row d g c >> t) (12*n+3) t.
Definition action r P :=
  match r with row d g c >> _ => project P (q d) (q g) (q c) end.
Section Settlement.
Local Open Scope Z_scope.
Variable baseJ : ser.
Definition amount h k gain U E :=
  (replay h (unpaid (q gain) (q k) U + E) - baseJ)%fps.

Definition invoice h k gain y T :=
  prior baseJ (bill h) (lag (length h)) (stub (q gain+y) (q k)) T.
Definition debit h k gain y T b E :=
  cut baseJ b (bill h) (lag (length h)) (stub (q gain+y) (q k)) T E.

Lemma wait_identity h k gain y w l P E :
  let z := ((3#4)*q (8*y+4+2*l))%Q in
  amount h (k+1) (gain+(6*y+4-4*l))
    (project P (q (w+l)) (q (w+5*l)) (q (1-2*l))) E ≡
  debit h k gain z (tailP P (q w)) one (add (EW (q l)) E).
Proof.
  intros z. unfold amount,debit. rewrite replay_formula, <- wait_cut.
  apply sub_respects; [|reflexivity]. apply add_respects; [reflexivity|].
  apply mul_respects; [reflexivity|]. apply add_respects; [|reflexivity].
  assert (U:q (gain+(6*y+4-4*l)) == (q gain+z+tau (q l))%Q).
  { unfold tau,z. rewrite !inject_Z_plus,!qsub,!inject_Z_plus,!inject_Z_mult.
    unfold inject_Z. ring. }
  transitivity (unpaid (q gain) (q k) (cst z) + a*tailP P (q w) + EW (q l))%fps.
  - rewrite <- Transfer27.waiting. unfold unpaid,project.
    rewrite U,!qsub,!inject_Z_plus,!inject_Z_mult. reflexivity.
  - unfold stub,unpaid. liftq. ring.
Qed.

Lemma merge_identity h k gain y T :
  (a*(replay h (endpoint T (q gain) (q k) y)-baseJ))%fps ≡ debit h k gain y T a EM.
Proof.
  rewrite replay_formula. unfold debit,cut,stub,endpoint,unpaid,EM. liftq. ring.
Qed.

End Settlement.

(* The next input is always three quarters of the active gap,
   with a correction only for the immediate return from a short column. *)
Lemma outgoing {x d g c t z u} : edge x (row d g c >> t) z u ->
  u=t /\ exists E, livepay (dim t) E /\ ((3#4)*q (x+g-c)+E O==q z*(1#2))%Q.
Proof.
  intros R. inversion R as [x0 d0 g0 c0 t0 n F|x0 d0 g0 c0 t0 n l F L0 D0|x0 d0 g0 c0 t0 n F];
    subst; split; try reflexivity.
  - exists zero. split; [apply no_pay|]. rewrite F,!inject_Z_mult.
    unfold inject_Z. coefficient (zero O). ring.
  - exists (ER (q l)). split; [exact (r_pay _ _ D0 L0)|].
    rewrite F,qsub,!inject_Z_plus,!inject_Z_mult.
    unfold ER,add,tau. cbn [mul constant]. coefficient (V O). coefficient (L O).
    unfold inject_Z. ring.
  - exists zero. split; [apply no_pay|]. rewrite F,!inject_Z_plus,!inject_Z_mult.
    unfold inject_Z. coefficient (zero O). ring.
Qed.

Lemma first_project (T:ser) P x gain d g c :
  0<=x -> 0<=gain -> T O==q (x+gain) -> pos P ->
  let s := (cst (T O)+L*P)%fps in
  plain s /\ project s (q d) (q g) (q c) O==((3#4)*q (x+(g+gain)-c))%Q.

Proof.
  intros X G B R s. unfold s. split.
  - apply plain_pos. apply plus_pos; [apply const_pos; rewrite B; apply qnon; lia|].
    apply mul_pos; [apply lag_pos|auto].
  - unfold project,sub,add,opp. cbn [mul constant].
    coefficient (H O). coefficient (Series27.C O). coefficient (L O). coefficient (a O).
    rewrite B,qsub,!inject_Z_plus. ring.
Qed.

(* Price a row with integer coordinates before passing to the
   generating series. D sends no extra amount; R sends exactly two. *)
Lemma head_price {x g c z w v} d P : x+g-c=z -> 2*w=z+2*c+2*v ->
  project (source (q x) (q d) (q v) P) (q d) (q g) (q c) ≡
  (cst ((3#4)*q z)+L*a*tailP P (q w))%fps.
Proof.
  intros Z0 W0. rewrite project_head.
  assert (A1:(q x+q g-q c==q z)%Q) by (subst z; rewrite qsub, inject_Z_plus; reflexivity).
  assert (A2:((1#2)*q z+q c+q v==q w)%Q).
  { assert (F0:q (2*w)==q (z+2*c+2*v)) by now rewrite W0. rewrite !inject_Z_plus,!inject_Z_mult in F0.
    unfold inject_Z in *. lra. }
  unfold tailP. rewrite A1,A2. reflexivity.
Qed.
Lemma direct_price d k gain y w P :
  source (q (gain+y)) (q d) 0%Q (project P (q w) (q w) (q (d-2*k))) ≡
  unpaid (q gain) (q k) (cst (q y)+L*a*tailP P (q w))%fps.
Proof.
  rewrite <- (Transfer27.direct (q gain) (q k) (q y) (q d) (q w) P).
  unfold source,project. rewrite (inject_Z_plus gain),qsub,(inject_Z_mult 2 k). reflexivity.
Qed.
Lemma return_price d k gain y w P l :
  source (q (gain+(6*y+4-4*l))) (q d) 2%Q
    (project P (q (w+l)) (q (w+5*l-2)) (q (d-2*k-2*l))) ≡
  (unpaid (q gain) (q k) (cst ((3#4)*q (8*y+4+2*l))+L*a*tailP P (q w))+ER (q l))%fps.
Proof.
  assert (U:q (gain+(6*y+4-4*l)) ==
    (q gain+(3#4)*q (8*y+4+2*l)+tau (q l))%Q).
  { unfold tau. rewrite !inject_Z_plus,!qsub,!inject_Z_plus,!inject_Z_mult.
    unfold inject_Z. ring. }
  rewrite <- (return2 (q gain) (q k) ((3#4)*q (8*y+4+2*l)) (q d) (q w) P (q l)).
  unfold source,project. rewrite U,!qsub,!inject_Z_plus,!inject_Z_mult. reflexivity.
Qed.

End Funds.

Module RootActions.
Import Individual62 Lia ZArith QArith Lqa.
Import Star27 Sweep Series27 Transfer27 Birth27 Low27 Cone27.
Local Notation q := inject_Z.
Local Notation row := Star27.C.
Local Notation cst := constant.
Local Open Scope Z_scope.

(* These root alphabets are arithmetic. They do not mention the
   trajectory of the right neighbour, its age or the history bills. *)
Inductive send : tape -> Z -> Z -> tape -> Prop :=
| sendD d g c t n u : 2*d+g-c=8*n ->
    send (row d g c >> t) (6*n) 0 (row (4*n+c+0) (4*n+c+0) (dim t) >> u)
| sendR d g c t n l u : 2*d+g-c=8*n+4+2*l -> 0<=l<=1 -> dim t=3 ->
    send (row d g c >> t) (6*n+4-4*l) 2
      (row (4*n+2+c+0+2*l) (4*n+c+0+6*l) (dim t-2*l) >> u).

Inductive hold : tape -> Z -> tape -> Prop :=
| holdW d g c e b p t n l :
    2*d+g-c=8*n+4+2*l -> 0<=l<=1 -> 3<e ->
    hold (row d g c >> row e b p >> t) (6*n+4-4*l)
      (row (4*n+2+c+0+2*l) (4*n+2+c+0+6*l) (1-2*l) >>
       row (e-2) (b+6*n+4-4*l) p >> t).

Inductive fuse : tape -> tape -> Prop :=
| fuseM d g c e b p t n :
    2*d+g-c=8*n+2 ->
    fuse (row d g c >> row e b p >> t)
      (row (4*n+1+c+0+e) (4*n+1+c+0+b+6*n+4) p >> t).

Definition saved k gain s :=
  match s with row d g c >> t => row (d+2*k) (g-gain) c >> t end.

(* F uses only the physical root and the physical head to its right.
   K is the delayed K of the paper, not the undelayed one. *)
Definition score F K (r:tape) k gain :=
  (unpaid (q gain) (q k) (F r) + K*cst (q k+(1#2)*q gain))%fps.
Definition payment F K r y v t k gain :=
  (source (q (gain+y)) (q (dim (Streams.tl r)+2*k)) (q v) (score F K t 0 0)
     - score F K r k gain)%fps.

Definition goods s := match s with row _ g _ >> _ => g end.

Lemma score0 F K r : score F K r 0 0 ≡ F r.
Proof.
  unfold score,unpaid. assert (U:(q 0+(1#2)*q 0==0)%Q) by reflexivity. rewrite U. change (zero+H*zero+F r+K*zero ≡ F r)%fps. ring.
Qed.
End RootActions.
