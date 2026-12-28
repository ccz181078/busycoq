(* #32. Wall markers, accounting and replay. *)
From Coq Require String Lia ZArith List QArith Lqa FMapPositive.
From BusyCoq Require Individual62 Helper.
From BusyCoq Require Import FIBv8Scan.

Module Machine32.
Import Individual62.
Import String Lia ZArith List.
Import ListNotations.
Definition machine32 := Eval compute in (TM_from_str "1RB0LA_0RC1RD_0LD1RE_1LA0RF_0RD0LD_1RD---").

Definition rearrange (c:Q*tape) :=
  let '(q,(l,b,r)):=c in
  ((match q with A=>B|B=>C|C=>D|D=>A|_=>q end),(r,b,l)).
Lemma commute c : step_c Machine27.machine27 (rearrange c) = option_map rearrange (step_c machine32 c).
Proof. destruct c as [[] [[l []] r]]; reflexivity. Qed.

Lemma rename32 : halts machine32 c0 -> halts Machine27.machine27 (B,tape0).
Proof.
  rewrite !halts_halts'. intros (n & c & M & H).
  exists n,(rearrange c). split.
  - change (multistep_c Machine27.machine27 n (rearrange c0)=Some (rearrange c)).
    revert M. generalize c0. induction n; intros s.
    + cbn. now intros [= ->].
    + cbn [multistep_c]. rewrite commute. destruct (step_c machine32 s); [apply IHn|discriminate].
  - destruct c as [[] [[l []] r]]; first [reflexivity|discriminate H].
Qed.

Import Machine27.
Definition entry := P 397 (sep bitend).
Lemma init32 : (B,tape0) -[Machine27.machine27]->* root entry.
Proof.
  apply evstep_c_spec. exists (N.to_nat 228422). vm_compute. repeat rewrite <- const_unfold. reflexivity.
Qed.

Import Star27 Physical.
Local Open Scope Z_scope.
Definition bot := C 3 5 1.
Definition bare := const bot.
Definition start6 := C 401 1001 1 >> bare.
Lemma bottom : Tail (sep bitend) 0 0 bare.
Proof.
  cofix IH. unfold bare. rewrite const_unfold.
  eapply link; [apply free|apply lifted; exact vb| | |exact IH| | | ].
  2: exact (now _ _ (vs 2 vb)).
  all: first [reflexivity|lia].
Qed.
Lemma reads6 : View 1 entry start6.
Proof.
  pose proof (pass 0 2 _ 99 (lifted _ _ vb) (le_n O) (now _ _ (vs 2 vb))) as Y.
  unfold start6,entry.
  eapply view; [|exact (low_odd 198 _ _ _ (free _) Y)|exact bottom| | | ].
  all: first [reflexivity|lia].
Qed.

End Machine32.

Module Init32.
Import Individual62 Lia ZArith Star27 Machine32 Physical.
Local Open Scope Z_scope.
Definition start44 := C 12198305982579 30495751528793 1 >> bare.
Lemma done : replay 32 38 start6 = Some start44.
Proof. vm_compute. reflexivity. Qed.

End Init32.

Module Clock32.
Import Individual62 Lia ZArith Star27 Machine32 Init32.
Export Sweep.
Local Open Scope Z_scope.
Notation Run := (Sweep.Run 24 47).
Notation Round := (Sweep.Round 24 47).
Notation Fin := (Sweep.Fin 3 5 1).
Notation Bound := (Sweep.Bound 11).
Notation Past := (Sweep.Past 24 47 start44).
Notation Log := (Sweep.Log 24 47 18 3 5 1).
Notation Live := (Sweep.Live 24 47 start44).
Notation Need := (Sweep.Need 24 47 start44).
Lemma blank_mass : Bound 1 0 bare.
Proof.
  cofix IH. unfold bare. rewrite const_unfold. unfold bot at 1.
  apply mass_row; [lia..|exact IH].
Qed.
Lemma correct : sound 24 47 18 11 3 5 1 start44.
Proof.
  apply (apply_all _ _ _ _ _ _ _ _ 48793197075000); try lia.
  - apply fin_cons; [lia..|apply fin_bare].
  - exact blank_mass.
  - apply mass_row; [lia..|exact blank_mass].
  - unfold start44, bare. rewrite const_unfold, const_unfold. unfold bot, cap, safe, bounds, dim.
    repeat split; lia.
Qed.
Notation run_mass := (mass_step correct).
Notation tail_mass := (mass_tail correct).
Notation log_mass := (mass_log correct).
Notation past_safe := (capped correct).
Notation root_guard := (guard correct).
Notation needs := (sent correct).
Notation past_fin := (reached correct).
Notation tail_fin := (peels correct).
End Clock32.

Module Raw32.
Import Individual62 Star27 Machine32 Init32 Clock32 Lia ZArith.
Local Open Scope Z_scope.
Theorem from_needs :
  (forall x r, Need x r -> 47 <= x+2*gap r) -> ~halts Machine32.machine32 c0.
Proof.
  intros K A. apply rename32 in A. apply (halts_evstep_iff _ _ _ init32) in A.
  exact (Physical.begin_run _ _ _ _ _ Past reads6 done start (progress correct K) A).
Qed.
End Raw32.

Module Marks32.
Import Individual62.
Import Lia ZArith.
Import Star27 Machine32 Init32 Clock32.
Local Open Scope Z_scope.

(* The tag belongs to the real history, not an inherited wall marker.
   In particular a merge loses the right-hand tag. *)
Inductive tag := cold | once (x gain:Z) | older.
Definition ink := Stream tag.
Definition blank_ink : ink := const cold.
Definition touch i x := match i with cold => once x 0 | _ => older end.
Definition wait_tag i y := match i with once x g => once x (g+y) | _ => i end.

(* Marking records the full history. The same scan with a local predicate
   on the two tags lets us replay this history without reachability. *)
Inductive Travel (check:tag->tag->Z->Z->Prop) : Z -> Z -> tape -> tape -> ink -> ink -> Prop :=
| zd d g c e h p t x v n u i j a b :
    check i j (x+g-c) e -> 24 <= x+g-c -> x+g-c=8*n ->
    Travel check (6*n) 0 (C e h p >> t) u (j >> a) b ->
    Travel check x v (C d g c >> C e h p >> t) (C (4*n+c+v) (4*n+c+v) e >> u)
      (i >> j >> a) (touch i x >> b)
| zm d g c e h p t x v n i j a :
    check i j (x+g-c) e -> 24 <= x+g-c -> x+g-c=8*n+2 ->
    94 <= 3*(x+g-c)+4*(h-p) ->
    Travel check x v (C d g c >> C e h p >> t)
      (C (4*n+1+c+v+e) (4*n+1+c+v+h+6*n+4) p >> t)
      (i >> j >> a) (touch i x >> a)
| zw d g c e h p t x v n l i j a :
    check i j (x+g-c) e -> 24 <= x+g-c -> x+g-c=8*n+4+2*l -> 0<=l<=1 -> 3<e ->
    Travel check x v (C d g c >> C e h p >> t)
      (C (4*n+2+c+v+2*l) (4*n+2+c+v+6*l) (1-2*l) >>
       C (e-2) (h+6*n+4-4*l) p >> t)
      (i >> j >> a) (touch i x >> wait_tag j (6*n+4-4*l) >> a)
| zr d g c e h p t x v n l u i j a b :
    check i j (x+g-c) e -> 24 <= x+g-c -> x+g-c=8*n+4+2*l -> 0<=l<=1 -> e=3 ->
    Travel check (6*n+4-4*l) 2 (C e h p >> t) u (j >> a) b ->
    Travel check x v (C d g c >> C e h p >> t)
      (C (4*n+2+c+v+2*l) (4*n+c+v+6*l) (e-2*l) >> u)
      (i >> j >> a) (touch i x >> b).

Notation Sweep := (Travel (fun _ _ _ _=>True)).
Inductive PastM : tape -> ink -> Prop :=
| mstart : PastM start44 (older >> blank_ink)
| mmore r t a b : PastM r a -> Sweep (drive r) 0 r t a b -> PastM t b.

Inductive LiveM : Z -> tape -> ink -> Prop :=
| mprimary r a : PastM r a -> LiveM (drive r) r a
| mviaD x d g c t n i a : LiveM x (C d g c >> t) (i >> a) ->
    24<=x+g-c -> x+g-c=8*n -> LiveM (6*n) t a
| mviaR x d g c e h p t n l i a :
    LiveM x (C d g c >> C e h p >> t) (i >> a) ->
    24<=x+g-c -> x+g-c=8*n+4+2*l -> 0<=l<=1 -> e=3 ->
    LiveM (6*n+4-4*l) (C e h p >> t) a.

Definition legal x := 94<=x /\ (x mod 6=0 \/ x mod 6=4) /\
  (x mod 8=6 -> x=94 \/ 150<=x).
Definition enter i j y :=
  match j with
  | cold => legal y /\ (i<>cold -> 2000<=y)
  | once _ gain => 1586<=y+gain
  | older => True
  end.
(* Compare 4 times the fictitious input; it need not be integral. *)
Definition fictitious j z :=
  match j with
  | once x gain => 4000<=3*z+4*gain /\ (x<2000 -> 6280<=3*z+4*gain)
  | _ => True
  end.
Definition gates i j z e :=
  (forall n, z=8*n -> enter i j (6*n)) /\
  (forall n, z=8*n+2 -> fictitious j z /\ (j=cold -> i<>cold -> 3200<=3*z)) /\
  (forall n l, z=8*n+4+2*l -> 0<=l<=1 -> 3<e -> fictitious j z) /\
  (forall n l, z=8*n+4+2*l -> 0<=l<=1 -> e=3 -> enter i j (6*n+4-4*l)).

Definition wall := forall x d g c e h p t i j a,
  LiveM x (C d g c >> C e h p >> t) (i >> j >> a) ->
  24<=x+g-c -> gates i j (x+g-c) e.

Lemma plain_run {check} x v r t a b : Travel check x v r t a b -> Run x v r t.
Proof. induction 1; econstructor; eassumption. Qed.
Lemma paint {x v r t} : Run x v r t -> forall a, exists b, Sweep x v r t a b.
Proof.
  induction 1; intros [i [j a]].
  - destruct (IHRun (j >> a)) as [b B]. eexists. eapply zd; [exact I|eassumption..].
  - eexists. eapply zm; [exact I|eassumption..].
  - eexists. eapply zw; [exact I|eassumption..].
  - destruct (IHRun (j >> a)) as [b B]. eexists. eapply zr; [exact I|eassumption..].
Qed.
Lemma past_unmarked r a : PastM r a -> Past r.
Proof.
  induction 1; [constructor|]. eapply more; [exact IHPastM|eapply plain_run; eassumption].
Qed.
Lemma past_painted r : Past r -> exists a, PastM r a.
Proof.
  induction 1; [eexists; constructor|].
  destruct IHPast as [a A0]. destruct (paint H0 a) as [b B].
  exists b. eapply mmore; eassumption.
Qed.

End Marks32.

Module Trace32.
Import Individual62.
Import Lia ZArith QArith Lqa List.
Import Star27 Machine32 Init32 Clock32 Marks32 ListNotations.
Local Open Scope Z_scope.

(* Each stamped historical event carries the gates already obtained on
   that scan and its recursive subcalls. No global reachability required
   later when replaying this event with an externally shifted input. *)
Notation Stamp := (Travel gates).
Lemma stamp {x v r t a b} :
  wall -> Sweep x v r t a b -> LiveM x r a -> Stamp x v r t a b.
Proof.
  intros W0 R. induction R; intro M0.
  - eapply zd; [eapply W0| | |apply IHR; eapply mviaD]; eassumption.
  - eapply zm; [eapply W0| | |]; eassumption.
  - eapply zw; [eapply W0| | | |]; eassumption.
  - eapply zr; [eapply W0| | | | |apply IHR; eapply mviaR]; eassumption.
Qed.
Definition hit i y :=
  match i with
  | cold => legal y
  | once _ gain => 1586<=y+gain
  | older => True
  end.
Lemma enter_hit i j y : enter i j y -> hit j y.
Proof. destruct j; cbn; tauto. Qed.
Lemma gates_i i j z e d : gates (wait_tag i d) j z e -> gates i j z e.
Proof.
  assert (K:i<>cold -> wait_tag i d<>cold) by (destruct i; cbn [wait_tag]; congruence).
  assert (L:forall y, enter (wait_tag i d) j y -> enter i j y).
  { destruct j; cbn [enter]; auto. intros y [A B]. split; auto. }
  intros (A0 & B0 & C0 & D0).
  split; [intros; apply L; eapply A0; eauto|].
  split; [intros n N; destruct (B0 n N); split; auto|].
  split; [exact C0|intros; apply L; eapply D0; eauto].
Qed.

Lemma touch_wait i x d : (i=cold -> d=0) ->
  touch (wait_tag i d) x=touch i (x+d).
Proof. destruct i; cbn; intros; try reflexivity. rewrite H by auto. f_equal; lia. Qed.

Lemma shift_stamp x v d g c r u i a b k y :
  Stamp x v (C (d-2*k) (g+y) c >> r) u (wait_tag i y >> a) b ->
  (i=cold -> y=0) ->
  Stamp (x+y) v (C d g c >> r) u (i >> a) b.
Proof.
  intros R K. inversion R; subst; rewrite touch_wait by assumption;
    replace (x+(g+y)-c) with (x+y+g-c) in * by lia;
    [eapply zd|eapply zm|eapply zw|eapply zr];
    try (eapply gates_i; eassumption); try eassumption.
  reflexivity.
Qed.

Inductive Book : list event -> tape -> ink -> Prop :=
| empty : Book [] bare blank_ink
| page h r t x v i a b : Book h r (i >> a) ->
  18<=x -> x mod 2=0 -> (v=0 \/ v=2) -> hit i x ->
  Stamp x v r t (i >> a) b -> Book (Call x v r::h) t b.
Lemma unbook {h r a} : Book h r a -> Log h r.
Proof. induction 1; [constructor|]. eapply fire; [exact IHBook| | | |eapply plain_run]; eassumption. Qed.
Lemma shift_hit i x y : hit (wait_tag i y) x -> (i=cold -> y=0) -> hit i (x+y).
Proof.
  destruct i; cbn [hit wait_tag]; intros K F; auto.
  - rewrite F by auto. now rewrite Z.add_0_r.
  - lia.
Qed.

Definition label (h:list event) :=
  match h with [] => cold | [Call x _ _] => once x 0 | _ => older end.
Definition first (h:list event) : Z :=
  match last h (Call 0 0 bare) with Call x _ _ => x end.
Lemma first_next x v t h :
  first (Call x v t::h) = if Nat.eqb (length h) 0 then x else first h.
Proof. destruct h; reflexivity. Qed.

Lemma label_after x v t h : touch (label h) x=label (Call x v t::h).
Proof. destruct h as [|[a b c] [|u h]]; reflexivity. Qed.
Lemma hot h : label h=cold -> h=[].
Proof. destruct h as [|[a b c] [|u h]]; cbn [label]; congruence. Qed.
Lemma head_book {h r a} : Book h r a -> Streams.hd a=label h.
Proof.
  induction 1; [reflexivity|]. cbn [Streams.hd] in IHBook. subst i.
  match goal with U:Stamp _ _ _ _ _ _ |- _ => inversion U; subst;
    cbn [Streams.hd]; apply label_after end.
Qed.
Lemma pair_book x v t y w u r a :
  Book [Call y w u;Call x v t] r a -> 1586<=y.
Proof.
  inversion 1; subst.
  match goal with
  | L:Book [_] _ (_ >> _), H0:hit _ _ |- _ =>
    pose proof (head_book L) as K;
    cbn [Streams.hd label] in K; rewrite K in H0; cbn [hit] in H0; lia
  end.
Qed.

Lemma blank_book {r a} : Book [] r a -> r=bare /\ a=blank_ink.
Proof. inversion 1. auto. Qed.
Lemma saved_dim {h r a} : Book h r a -> 3<=dim r.
Proof.
  intro G0. destruct (log_mass _ _ (unbook G0)) as (m & n & B0 & _).
  destruct r as [[d g c] t]. cbn [dim]. apply tail_mass in B0. lia.
Qed.
Lemma floor_book {h d g c t a} : Book h (C d g c >> t) a -> -1<=c.
Proof.
  intro G0. destruct (log_mass _ _ (unbook G0)) as (m & n & B0 & _).
  apply tail_mass in B0. lia.
Qed.
Lemma big_book {h r a} : Book h r a -> h<>[] -> 11<=dim r.
Proof.
  destruct 1 as [|h r t x v i a b H X Y V W R]; [congruence|].
  pose proof (write_bound correct (unbook H) (plain_run _ _ _ _ _ _ R) ltac:(lia)). lia.
Qed.

End Trace32.

Module Export Payments32.
Import Individual62.
Import Lia ZArith QArith Lqa List.
Import Star27 Machine32 Init32 Clock32 Marks32 ListNotations.
Import Series27 Transfer27 Birth27 Low27 Cone27 Window27 Trace32.
Local Notation q := inject_Z.
Local Notation row := Star27.C.
Local Notation cst := constant.
Local Open Scope Q_scope.

Module Series32.
Definition I := sub (sub (constant 5) (scale 3 H)) C.
Definition J := baselineJ I.
Local Open Scope fps_scope.
Lemma Jrec : J ≡ a*(I+J).
Proof. apply baselineJ_ok. Qed.

Definition Jnumer :=
  cst 12-cst (3#2)*L-cst (3#2)*L*L-(cst 3*L+cst 3*L*L)*a.

Lemma J_num : (one-L)*(one-L)*J ≡ Jnumer.
Proof.
  unfold J,Jnumer. change (one-L) with HAlg27.U.
  rewrite (HAlg27.numerator (cst 3) (cst 5) one) by
    (unfold I; rewrite <- const_mul; ring). ring.
Qed.

Lemma initial P : project P 3 5 1 - J ≡ a*(P-J).
Proof.
  unfold project.
  transitivity (a*(P+I) - a*(I+J)).
  - rewrite <- Jrec. unfold I. rewrite <- !const_mul. ring.
  - ring.
Qed.

Export Funds.

End Series32.

Module Laws32.
Import Series32.
Local Open Scope Z_scope.
(* First indices at a fresh call, using Z. The predicates do not
   identify the signed thresholds with plain nonnegativity. *)
Record model := {
  known : Z -> ser -> Prop;
  opened : Z -> ser -> Prop;
  reset : ser -> Prop
}.
Definition stage (m:model) i x :=
  match i with cold => opened m x | _ => reset m end.
Definition prior0 z T := (cst ((3#4)*q z)+L*a*T-J)%fps.
Definition departure z w i x :=
  24<=z /\ z<=2*w+2 /\ (i=cold -> z=x+4 /\ legal x).
Inductive hop : Z -> Z -> ser -> Prop :=
| hdD n : hop (8*n) (6*n) zero
| hdR n l : 0<=l<=1 -> hop (8*n+4+2*l) (6*n+4-4*l) (ER (q l)).

Definition second h gain z :=
  fictitious (wait_tag (label h) gain) z.

(* A launch from nonempty physical history is a reset only if its
   target is fresh. Otherwise R is already included in the invoice. *)
Record rules (m:model) : Prop := {
  known_eq : forall x r s, r ≡ s -> known m x r -> known m x s;
  opened_eq : forall x r s, r ≡ s -> opened m x r -> opened m x s;
  reset_eq : forall r s, r ≡ s -> reset m r -> reset m s;
  known_add : forall x r d, Pass d -> d O==0 -> known m x r -> known m x (add r d);
  opened_add : forall x r d, Pass d -> d O==0 -> opened m x r -> opened m x (add r d);
  witness : exists U, Pass U /\ (1<=U O)%Q;
  open_known : forall x r, known m x r -> opened m x (mul a r);
  launch : forall i x z w y E T, departure z w i x -> enter i cold y ->
    hop z y E -> fuel (q w) T ->
    stage m i x (prior0 z T) -> known m y (add (prior0 z T) E);
  empty_M : forall i x n T,
    24<=8*n+2 -> (i=cold -> 8*n+2=x+4 /\ legal x) ->
    (i<>cold -> 3200<=3*(8*n+2)) -> fuel 11 T ->
    stage m i x (prior0 (8*n+2) T) ->
    reset m (debit J [] 0 0 ((3#4)*q (8*n+2)) T a EM);
  debit_W : forall h r a0 k gain z T E,
    Book h r a0 -> h<>[] -> 0<=k -> 18*k<=gain -> 24<=z ->
    second h gain z -> Wait E -> fuel 11 T ->
    known m (first h) (invoice J h k gain ((3#4)*q z) T) ->
    known m (first h) (debit J h k gain ((3#4)*q z) T one E);
  debit_M : forall h r a0 k gain z T,
    Book h r a0 -> h<>[] -> 0<=k -> 18*k<=gain -> 24<=z ->
    second h gain z -> fuel 11 T ->
    known m (first h) (invoice J h k gain ((3#4)*q z) T) ->
    opened m (first h) (debit J h k gain ((3#4)*q z) T a EM);
  zero_projection : forall x r, known m x r -> pos (test*(r-cst 82))%fps
}.

Definition safety :=
  forall h r a0 P, Book h r a0 -> h<>[] ->
    (18<=P O)%Q -> ((length h=1%nat) -> (1000<=P O)%Q) ->
    pos (test*(replay h P-J-cst 82))%fps ->
    (24<=P O+q (gap r))%Q.

Definition tag_at h gain := wait_tag (label h) gain.
Record frame (n:nat) h d g c t k gain (b:ink) : Prop := {
  logged : Book h (row d g c >> t) (label h >> b);
  bounded : (length h<=n)%nat;
  waits : 0<=k;
  charged : 18*k<=gain;
  even_charge : gain mod 2=0;
  free : k=0 -> gain=0;
  physical : 3<=d-2*k
}.

Definition check m i x h k gain U E :=
  match h with
  | [] => stage m i x (sub U J)
  | _ => known m (first h) (amount J h k gain U E)
  end.
Inductive account m i x n U E : tape -> ink -> Prop :=
| packed h d g c t k gain b :
  frame n h d g c t k gain b ->
  check m i x h k gain U E ->
  account m i x n U E (row (d-2*k) (g+gain) c >> t) (tag_at h gain >> b).
Definition accepted m := account m older 0.

Definition Walk m n := forall h r b, Book h r b -> (length h<=n)%nat ->
  h<>[] -> forall P E, plain P -> livepay (dim (Streams.tl r)) E ->
  opened m (first h) (a*(replay h P-J))%fps ->
  accepted m (length h) (action r P) E (Streams.tl r) (Streams.tl b).

End Laws32.

Module Acct32.
Import Series32.
Local Open Scope Z_scope.

Import Laws32.
Lemma stage_eq m i x p r : rules m -> p ≡ r -> stage m i x p -> stage m i x r.
Proof. intros S0 U V0. destruct i; cbn [stage] in *; [eapply opened_eq|eapply reset_eq|eapply reset_eq]; eassumption. Qed.
Lemma account_eq m i x n U V E t b :
  rules m -> U ≡ V -> account m i x n U E t b -> account m i x n V E t b.
Proof.
  intros S0 Eq A0. destruct A0. econstructor; [eassumption|].
  destruct h; cbn [check] in *.
  - eapply stage_eq; [exact S0| |eassumption]. rewrite Eq. reflexivity.
  - eapply known_eq; [exact S0| |eassumption]. unfold amount.
    apply sub_respects; [apply replay_eq|reflexivity]. unfold unpaid. rewrite Eq. reflexivity.
Qed.

Lemma report n h d g c t i b : Book h (row d g c >> t) (i >> b) -> (length h<=n)%nat ->
  frame n h d g c t 0 0 b.
Proof.
  intros G0 N. pose proof (saved_dim G0) as D0. cbn [dim] in D0.
  pose proof (head_book G0) as U. change (i=label h) in U.
  subst i. constructor; auto; lia.
Qed.
Lemma repack m n h d g c t i b U E : Book h (row d g c >> t) (i >> b) ->
  h<>[] -> (length h<=n)%nat -> rules m ->
  known m (first h) (replay h (U+E)-J)%fps ->
  accepted m n U E (row d g c >> t) (i >> b).
Proof.
  intros G0 A0 N core K. pose proof (head_book G0) as B0.
  change (i=label h) in B0. subst i.
  replace (label h) with (tag_at h 0) at 1 by
    (destruct h as [|[x v r] [|u h]]; reflexivity).
  replace d with (d-2*0) by lia. replace g with (g+0) by lia.
  eapply packed; [eapply report; eassumption|].
  destruct h; [contradiction|]. cbn [check]. unfold amount.
  eapply known_eq; [exact core| |exact K].
  apply sub_respects; [apply replay_eq|reflexivity]. unfold unpaid.
  change (U+E ≡ zero+H*zero+U+E)%fps. ring.
Qed.
Lemma lift_acct m n p U E t b : (n<=p)%nat -> accepted m n U E t b -> accepted m p U E t b.
Proof.
  intros K W. destruct W as [h d g c t k gain b F G0].
  econstructor; [destruct F; constructor; auto; lia|exact G0].
Qed.

Lemma zero_frame {n d g c t k gain b} : frame n [] d g c t k gain b ->
  k=0 /\ gain=0 /\ d=3 /\ g=5 /\ c=1 /\ t=bare /\ b=blank_ink.
Proof.
  intros [L0 N K W _ F D0]. destruct (blank_book L0) as [G0 A0].
  unfold blank_ink in A0. rewrite const_unfold in A0. injection A0 as U.
  unfold bare in G0. rewrite const_unfold in G0. unfold bot at 1 in G0.
  injection G0 as D1 G1 C1 T1. repeat split; try lia; assumption.
Qed.
Lemma start_frame : frame O [] 3 5 1 bare 0 0 blank_ink.
Proof.
  constructor; cbn; try lia.
  change (Book [] (bot >> const bot) (cold >> const cold)).
  rewrite <- !const_unfold. constructor.
Qed.

Lemma no_shift {n h d g c t k gain b} :
  frame n h d g c t k gain b -> label h=cold -> gain=0.
Proof. intros F V0. apply hot in V0. subst h. now apply (zero_frame F). Qed.

Lemma record_call n h d g c t k gain b x v u s :
  frame n h d g c t k gain b ->
  Stamp x v (row (d-2*k) (g+gain) c >> t) u (tag_at h gain >> b) s ->
  18<=x -> x mod 2=0 -> (v=0 \/ v=2) -> hit (tag_at h gain) x ->
  Book (Call (gain+x) v (row d g c >> t)::h) u s.
Proof.
  intros F R X E V0 T0. pose proof (no_shift F) as N.
  destruct F. replace (gain+x) with (x+gain) by lia.
  eapply page; [eassumption|lia|lia|eassumption|eapply shift_hit|eapply shift_stamp]; eassumption.
Qed.

Lemma seed_acct m i x P E :
  rules m -> opened m x (a*(P-J))%fps -> i=cold ->
  account m i x O (action bare P) E bare blank_ink.
Proof.
  intros core U ->. replace bare with (row 3 5 1 >> bare) at 2 by (symmetry; apply const_unfold).
  replace blank_ink with (cold >> blank_ink) by (symmetry; apply const_unfold).
  change (account m cold x O (action bare P) E
    (row (3-2*0) (5+0) 1 >> bare) (tag_at [] 0 >> blank_ink)).
  apply packed; [exact start_frame|]. cbn [check stage].
  change (opened m x (project P 3 5 1-J)%fps).
  eapply opened_eq; [exact core|symmetry; apply initial|exact U].
Qed.

Lemma stage_invoice {m i x n h d g c t k gain b} z T :
  rules m -> frame n h d g c t k gain b -> h<>[] ->
  check m i x h k gain (cst ((3#4)*q z)+L*a*T)%fps zero ->
  known m (first h) (invoice J h k gain ((3#4)*q z) T).
Proof.
  intros core F N G. destruct h; [contradiction|].
  cbn [check] in G. eapply known_eq; [exact core| |exact G].
  unfold invoice,amount. rewrite measured. apply sub_respects; [apply replay_eq|reflexivity].
  unfold stub,unpaid. liftq. ring.
Qed.

End Acct32.

Module Advance32.
Import Series32.
Local Open Scope Z_scope.

Import Laws32.
Import Acct32.
Lemma close_account m n h r b P E : rules m -> Book h r b -> (length h<=n)%nat ->
  livepay (dim r) E -> known m (first h) (replay h P-J)%fps -> h<>[] ->
  accepted m n P E r b.
Proof.
  intros core K N [_ F] U A0. rewrite F by (pose proof (big_book K A0); lia).
  destruct r as [[d g c] t], b as [i b].
  eapply repack; [exact K|auto|auto|exact core|].
  eapply known_eq; [exact core| |exact U].
  apply sub_respects; [apply replay_eq|reflexivity]. ring.
Qed.

Definition before z T := (cst ((3#4)*q z)+L*a*T)%fps.

Lemma paid {m n i x z w T E h d g c t k gain b y} v :
  rules m -> departure z w i x -> hop z y E -> fuel (q w) T ->
  frame n h d g c t k gain b -> enter i (tag_at h gain) y ->
  check m i x h k gain (before z T) E ->
  known m (first (Call (gain+y) v (row d g c >> t)::h))
    (amount J h k gain (before z T) E).
Proof.
  intros core D B F A0 K H0. rewrite first_next.
  destruct h; [|exact H0].
  destruct (zero_frame A0) as (-> & -> & _).
  cbn [length Nat.eqb]. rewrite Z.add_0_l.
  eapply known_eq; [exact core| |eapply launch; [exact core|exact D|exact K|exact B|exact F|exact H0]].
  unfold amount,unpaid,before,prior0. cbn [replay].
  change (q 0) with 0%Q. liftq. ring.
Qed.

Lemma advance m i x n z w T E y v r t b f P E' :
  rules m -> departure z w i x -> hop z y E -> fuel (q w) T ->
  account m i x n (before z T) E r b ->
  Stamp y v r t b f -> 18<=y -> y mod 2=0 -> (v=0 \/ v=2) ->
  enter i (Streams.hd b) y ->
  (forall d k gain, d-2*k=dim r ->
    source (q (gain+y)) (q d) (q v) P ≡ (unpaid (q gain) (q k) (before z T) + E)%fps) ->
  livepay (dim t) E' -> accepted m (S n) P E' t f.
Proof.
  intros core D H0 U [h d g c t0 k gain b0 F G] R Y X V0 K L0 W0.
  pose proof (paid v core D H0 U F K G) as A0.
  eapply close_account; [exact core|eapply record_call; [exact F|exact R|auto|auto|auto|apply (enter_hit i); exact K]| |exact W0| |discriminate].
  - cbn [length]. destruct F. lia.
  - eapply known_eq; [exact core| |exact A0].
    unfold amount. cbn [replay dim]. apply sub_respects; [apply replay_eq|reflexivity].
    symmetry. apply L0. reflexivity.
Qed.

Lemma full P w : plain P -> (0<=w)%Q -> fuel w (tailP P w).
Proof.
  intros (X & D & W & A0 & B & G & _ & F) W0.
  exists X,D,(W+cst w)%fps. split; [assumption|]. split; [assumption|].
  split; [apply plus_pos; [auto|apply const_pos; lra]|].
  split; [unfold add; cbn [constant]; specialize (G O); lra|].
  unfold tailP. rewrite F. ring.
Qed.

Lemma pay_D m i x n y w P r t b f E' :
  rules m -> departure (8*y) w i x -> plain P ->
  account m i x n (before (8*y) (tailP P (q w))) zero r b ->
  Stamp (6*y) 0 r t b f -> enter i (Streams.hd b) (6*y) ->
  livepay (dim t) E' ->
  accepted m (S n) (project P (q w) (q w) (q (dim r))) E' t f.
Proof.
  intros core D0 U F R B K. pose proof D0 as (Z0 & W0 & _).
  eapply advance; [exact core|exact D0|constructor|apply full; [exact U|apply qnon; lia]|exact F|exact R|lia|lia|auto|exact B| |auto].
  intros d k gain A0. unfold before. rewrite <-A0.
  assert (Z1:((3#4)*q (8*y)==q (6*y))%Q).
  { rewrite !inject_Z_mult. unfold inject_Z. ring. }
  transitivity (unpaid (q gain) (q k) (cst (q (6*y))+L*a*tailP P (q w))%fps); [|unfold unpaid; rewrite Z1; ring].
  apply direct_price.
Qed.

Lemma pay_R m i x n y w l P r t b f E' :
  rules m -> departure (8*y+4+2*l) w i x -> plain P -> 0<=l<=1 ->
  account m i x n (before (8*y+4+2*l) (tailP P (q w))) (ER (q l)) r b ->
  Stamp (6*y+4-4*l) 2 r t b f -> enter i (Streams.hd b) (6*y+4-4*l) ->
  livepay (dim t) E' ->
  accepted m (S n) (project P (q (w+l)) (q (w+5*l-2)) (q (dim r-2*l))) E' t f.
Proof.
  intros core D0 U L0 F R B K. pose proof D0 as (Z0 & W0 & _).
  eapply advance; [exact core|exact D0|constructor; auto|apply full; [exact U|apply qnon; lia]|exact F|exact R|lia|lia|auto|exact B| |auto].
  intros d k gain G. unfold before. rewrite <-G.
  apply return_price.
Qed.

End Advance32.

Module Cut32.
Import Series32.
Local Open Scope Z_scope.

Import Laws32.
Import Acct32 Advance32.
Lemma wait_tag_eq h gain y : wait_tag (tag_at h gain) y=tag_at h (gain+y).
Proof. unfold tag_at. destruct (label h); cbn [wait_tag]; [|f_equal; lia|]; reflexivity. Qed.

Lemma wait_frame n h d g c t k gain b y :
  frame n h d g c t k gain b -> 3<d-2*k -> 18<=y -> y mod 2=0 ->
  frame (S n) h d g c t (k+1) (gain+y) b.
Proof.
  intros [B N K G E F P] D Y V.
  destruct (log_mass _ _ (unbook B)) as (m & w & A & _).
  apply tail_mass in A. constructor; auto; lia.
Qed.

Lemma pay_W m i j x n y w l P e b p t E f :
  rules m -> 24<=8*y+4+2*l -> 0<=l<=1 -> 3<e ->
  fictitious j (8*y+4+2*l) -> fuel 11 (tailP P (q w)) ->
  account m i x n (before (8*y+4+2*l) (tailP P (q w))) zero (row e b p >> t) (j >> f) ->
  livepay (e-2) E ->
  accepted m (S n) (project P (q (w+l)) (q (w+5*l)) (q (1-2*l))) E
    (row (e-2) (b+6*y+4-4*l) p >> t) (wait_tag j (6*y+4-4*l) >> f).
Proof.
  intros core Z0 L0 B A0 U F K. inversion F as [h d g c s k gain bb R G]; subst.
  change (match k with 0=>0 | Z.pos i=>Z.pos (xO i) | Z.neg i=>Z.neg (xO i) end) with (2*k) in *.
  assert (N:h<>[]).
  { intros ->. destruct (zero_frame R) as (-> & _ & -> & _). lia. }
  assert (W0:Wait (add (EW (q l)) E)) by (eapply pre_wait; eauto).
  pose proof (stage_invoice (8*y+4+2*l) _ core R N G) as H0.
  pose proof (debit_W _ core _ _ _ _ _ _ _ _ (logged _ _ _ _ _ _ _ _ _ R) N
    (waits _ _ _ _ _ _ _ _ _ R) (charged _ _ _ _ _ _ _ _ _ R) Z0 A0 W0 U H0) as S0.
  replace (d-2*k-2) with (d-2*(k+1)) by lia.
  replace (g+gain+6*y+4-4*l) with (g+(gain+(6*y+4-4*l))) by lia.
  rewrite wait_tag_eq. eapply packed; [eapply wait_frame; [exact R|lia..]|].
  destruct h; [contradiction|]. cbn [check].
  eapply known_eq; [exact core|symmetry; apply wait_identity|exact S0].
Qed.

Lemma open_M {m i x n y T E h d g c t k gain b} :
  rules m -> Walk m n -> 24<=8*y+2 -> fuel 11 T ->
  (i=cold -> 8*y+2=x+4 /\ legal x) ->
  frame n h d g c t k gain b ->
  fictitious (tag_at h gain) (8*y+2) ->
  (tag_at h gain=cold -> i<>cold -> 3200<=3*(8*y+2)) ->
  check m i x h k gain (before (8*y+2) T) zero ->
  livepay (dim t) E ->
  accepted m (S n)
    (project (endpoint T (q gain) (q k) ((3#4)*q (8*y+2))) (q d) (q g) (q c)) E t b.
Proof.
  intros core IH Z0 U X R A0 B G K.
  assert (D0:h=[] \/ h<>[]) by (destruct h; auto; right; discriminate).
  destruct D0 as [D0|D0].
  - subst h. destruct (zero_frame R) as (-> & -> & -> & -> & -> & -> & ->).
    pose proof (empty_M _ core _ _ _ _ Z0 X (B eq_refl) U G) as S0.
    replace bare with (row 3 5 1 >> bare) by (symmetry; apply const_unfold).
    replace blank_ink with (cold >> blank_ink) by (symmetry; apply const_unfold).
    eapply lift_acct with (n:=O); [lia|].
    change (accepted m O (project (endpoint T (q 0) (q 0) ((3#4)*q (8*y+2))) 3 5 1) E (row (3-2*0) (5+0) 1 >> bare) (tag_at [] 0 >> blank_ink)).
    apply packed; [exact start_frame|].
    cbn [check stage]. eapply reset_eq; [exact core| |exact S0].
    rewrite initial. symmetry. exact (merge_identity J [] 0 0 ((3#4)*q (8*y+2)) T).
  - pose proof (stage_invoice (8*y+2) _ core R D0 G) as H0.
    destruct R as [B0 N A D V0 F P0].
    pose proof (debit_M _ core _ _ _ _ _ _ _ B0 D0 A D Z0 A0 U H0) as S0.
    assert (PY:(0<=(3#4)*q (8*y+2))%Q).
    { apply Qmult_le_0_compat; [lra|apply qnon; lia]. }
    eapply lift_acct with (n:=length h); [lia|].
    exact (IH _ _ _ B0 N D0 _ E
      (end_plain _ _ _ _ U (qnon gain ltac:(lia)) (qnon k A) PY)
      K (opened_eq _ core _ _ _ (symmetry (merge_identity J _ _ _ _ _)) S0)).
Qed.

Lemma pay_M m i j x n y w P e b p t E f :
  rules m -> Walk m n -> 24<=8*y+2 -> fuel 11 (tailP P (q w)) ->
  (i=cold -> 8*y+2=x+4 /\ legal x) ->
  fictitious j (8*y+2) -> (j=cold -> i<>cold -> 3200<=3*(8*y+2)) ->
  account m i x n (before (8*y+2) (tailP P (q w))) zero (row e b p >> t) (j >> f) ->
  livepay (dim t) E ->
  accepted m (S n) (project P (q (w+e)) (q (w+b+6*y+4)) (q p)) E t f.
Proof.
  intros core IH Z0 U X A0 B F K. inversion F as [h d g c s k gain f0 R G]; subst.
  change (match k with 0=>0 | Z.pos i=>Z.pos (xO i) | Z.neg i=>Z.neg (xO i) end) with (2*k) in *.
  pose proof (open_M core IH Z0 U X R A0 B G K) as L0.
  set (z:=((3#4)*q (8*y+2))%Q) in *.
  assert (Y:q (w+(g+gain)+6*y+4) == (q w+q g+q gain+z+(5#2))%Q).
  { unfold z. rewrite !inject_Z_plus,!inject_Z_mult. unfold inject_Z. ring. }
  assert (W0:q (w+(d-2*k)) == (q w+q d-2*q k)%Q).
  { rewrite inject_Z_plus,qsub,inject_Z_mult. unfold inject_Z. ring. }
  eapply account_eq; [exact core| |exact L0].
  rewrite <- merging. unfold project. rewrite Y,W0. reflexivity.
Qed.

End Cut32.

Module Walk32.
Import Series32.
Local Open Scope Z_scope.

Import Laws32.
Import Acct32 Advance32 Cut32.
Lemma retag m i x n U E t b :
  i<>cold -> accepted m n U E t b -> account m i x n U E t b.
Proof.
  intros I0 [h d g c t0 k gain b0 R A0].
  eapply packed; [exact R|]. destruct h; [|exact A0].
  destruct i; [congruence|exact A0|exact A0].
Qed.
Lemma shorter m n k : Walk m n -> (k<=n)%nat -> Walk m k.
Proof. intros IH N h r b B F. apply IH; [auto|lia]. Qed.

Lemma prior_acct m n h r i b x P E :
  rules m -> Walk m n -> Book h r (i >> b) -> (length h<=n)%nat ->
  plain P -> livepay (dim (Streams.tl r)) E ->
  opened m (first (Call x 0 r::h)) (a*(replay h P-J))%fps ->
  account m i x (length h) (action r P) E (Streams.tl r) b.
Proof.
  intros core IH K N G B U. pose proof (head_book K) as C0.
  change (i=label h) in C0. rewrite first_next in U.
  destruct h as [|v h].
  - destruct (blank_book K) as [-> A0].
    unfold blank_ink in A0. rewrite const_unfold in A0. injection A0 as I0 T0.
    subst i b. apply seed_acct; [exact core|exact U|reflexivity].
  - apply retag.
    + intro E0. rewrite E0 in C0. symmetry in C0. apply hot in C0. discriminate.
    + exact (IH _ _ _ K N ltac:(discriminate) P E G B U).
Qed.

Lemma read_head m n h d g c t i b x v P E z w :
  rules m -> Walk m n -> Book h (row d g c >> t) (i >> b) -> (length h<=n)%nat ->
  plain P -> livepay (dim t) E -> 18<=x -> 0<=v ->
  x+g-c=z -> 2*w=z+2*c+2*v ->
  opened m (first (Call x v (row d g c >> t)::h))
    (a*(replay (Call x v (row d g c >> t)::h) P-J))%fps ->
  account m i x (length h) (before z (tailP P (q w))) E t b.
Proof.
  intros core IH K N G B X V0 Z0 W0 U.
  pose proof (saved_dim K) as D1. cbn [dim] in D1.
  pose proof (push G (qnon x ltac:(lia)) (qnon d ltac:(lia)) (qnon v V0)) as A0.
  eapply account_eq; [exact core| |eapply prior_acct with (r:=row d g c >> t);
    [exact core|exact IH|exact K|exact N|exact A0|exact B|rewrite first_next, <- (first_next x v (row d g c >> t)); exact U]].
  cbn [action]. eapply head_price; eassumption.
Qed.

Lemma cold_row {h i b d g c t x} : Book h (row d g c >> t) (i >> b) ->
  hit i x -> i=cold -> x+g-c=x+4 /\ legal x.
Proof.
  intros K X ->. pose proof (head_book K) as H0. change (cold=label h) in H0.
  symmetry in H0. apply hot in H0. subst h.
  destruct (blank_book K) as [G _]. unfold bare in G. rewrite const_unfold in G.
  unfold bot at 1 in G. injection G. intros. split; [lia|exact X].
Qed.

Lemma event_step m n h x v r t P E f f0 :
  rules m -> Walk m n -> Book h r f -> (length h<=n)%nat ->
  Stamp x v r t f f0 -> 18<=x -> (v=0 \/ v=2) -> hit (Streams.hd f) x ->
  plain P -> livepay (dim (Streams.tl t)) E ->
  opened m (first (Call x v r::h)) (a*(replay (Call x v r::h) P-J))%fps ->
  accepted m (S (length h)) (action t P) E (Streams.tl t) (Streams.tl f0).
Proof.
  intros core IH K N R X V0 Hit G B U.
  destruct R as
   [d g c e hy p t x v y u i j aa bb [D0 _] Z0 Eq R
   |d g c e hy p t x v y i j aa [_ [M0 _]] Z0 Eq A0
   |d g c e hy p t x v y l i j aa [_ [_ [W0 _]]] Z0 Eq L0 Ee
   |d g c e hy p t x v y l u i j aa bb [_ [_ [_ R0]]] Z0 Eq L0 Ee R];
    cbn [action Streams.tl Streams.hd] in *;
    pose proof (floor_book K) as C0;
    pose proof (cold_row K Hit) as Cold;
    rewrite Eq in Cold.
  - eapply pay_D with (y:=y) (r:=row e hy p >> t) (i:=i) (x:=x).
    + exact core.
    + split; [lia|]. split; [lia|exact Cold].
    + exact G.
    + eapply read_head; [exact core|exact IH|exact K|auto|exact G|apply no_pay| | | | |exact U]; lia.
    + exact R.
    + exact (D0 _ Eq).
    + exact B.
  - destruct (M0 _ Eq) as [A1 A2]. rewrite Eq in A1,A2.
    eapply pay_M with (w:=4*y+1+c+v) (n:=length h) (y:=y) (e:=e) (b:=hy) (i:=i) (x:=x).
    + exact core.
    + eapply shorter; eassumption.
    + lia.
    + apply reserve; [exact G|lra|apply (qle 11); lia].
    + exact Cold.
    + exact A1.
    + exact A2.
    + eapply read_head; [exact core|exact IH|exact K|auto|exact G|apply no_pay| | | | |exact U]; lia.
    + exact B.
  - replace (4*y+2+c+v+2*l) with (4*y+2+l+c+v+l) by lia.
    replace (4*y+2+c+v+6*l) with (4*y+2+l+c+v+5*l) by lia.
    eapply pay_W with (x:=x) (i:=i) (j:=j); [exact core|lia|lia|exact Ee| | | |exact B].
    + rewrite <- Eq. exact (W0 _ _ Eq L0 Ee).
    + apply reserve; [exact G|lra|apply (qle 11); lia].
    + eapply read_head; [exact core|exact IH|exact K|auto|exact G|apply no_pay| | | | |exact U]; lia.
  - replace (4*y+2+c+v+2*l) with (4*y+2+l+c+v+l) by lia.
    replace (4*y+c+v+6*l) with (4*y+2+l+c+v+5*l-2) by lia.
    eapply pay_R with (y:=y) (r:=row e hy p >> t) (i:=i) (x:=x).
    + exact core.
    + split; [lia|]. split; [lia|exact Cold].
    + exact G.
    + exact L0.
    + eapply read_head;
       [exact core|exact IH|exact K|auto|exact G|apply r_pay; cbn [dim]; lia| | | | |exact U]; lia.
    + exact R.
    + exact (R0 _ _ Eq L0 Ee).
    + exact B.
Qed.

Theorem histories m : rules m -> forall n, Walk m n.
Proof.
  intros core n. induction n as [|n IH]; intros h r b K N A0 P E G B U;
    destruct K; cbn [length] in N; try contradiction; try lia.
  eapply event_step;
    [exact core|exact IH|eassumption|lia|eassumption|eassumption|eassumption|eassumption|exact G|exact B|exact U].
Qed.

End Walk32.
End Payments32.

Module Edge32.
Import Individual62.
Import Lia ZArith.
Import Star27 Machine32 Init32 Clock32.
Local Open Scope Z_scope.

(* Only a merge can leave an active row next to an untouched one.
   Shifting an active row cannot make it look untouched. *)
Definition untouched (r:tape) := match r with C _ g _ >> _ => g=5 end.
CoInductive Fence : tape -> Prop :=
| row d g c r :
    -1<=d -> 5<=g -> -1<=c ->
    (untouched r -> (d=3 /\ g=5 /\ c=1) \/ 38<=g-c) ->
    Fence r -> Fence (C d g c >> r).

Lemma peel {d g c r} : Fence (C d g c >> r) ->
  -1<=d /\ 5<=g /\ -1<=c /\ (untouched r -> (d=3 /\ g=5 /\ c=1) \/ 38<=g-c) /\ Fence r.
Proof. inversion 1; subst. auto. Qed.

Lemma scan {x v r t} : Run x v r t -> 0<=v -> Fence r ->
  ~untouched t /\ Fence t.
Proof.
  induction 1; intros V F;
    destruct (peel F) as (D0 & G & K & B & P);
    destruct (peel P) as (E & L & J & Z & T).
  - destruct (IHRun (Z.le_refl _) P) as (U & W).
    split; [cbn [untouched]; lia|]. apply row; [lia|lia|lia|contradiction|exact W].
  - split; [cbn [untouched]; lia|]. apply row; [lia|lia|lia|intros; right; lia|exact T].
  - split; [cbn [untouched]; lia|]. apply row; [lia|lia|lia|cbn [untouched]; intros; lia|].
    apply row; [lia|lia|lia| |exact T]. intros A. specialize (Z A). right. lia.
  - destruct (IHRun ltac:(lia) P) as (U & W).
    split; [cbn [untouched]; lia|]. apply row; [lia|lia|lia|contradiction|exact W].
Qed.

Lemma past r : Past r -> ~untouched r /\ Fence r.
Proof.
  induction 1 as [|r t P [_ F] R].
  - split; [cbn [start44 untouched]; lia|].
    apply row; [lia|lia|lia|intros; right; lia|].
    cofix IH. unfold bare. rewrite const_unfold. unfold bot at 1.
    apply row; [lia|lia|lia|intros; left; auto|exact IH].
  - exact (scan R (Z.le_refl _) F).
Qed.

Lemma live {x r} : Live x r ->
  Fence r /\ 18<=x /\ (untouched r -> 22<=x /\ x mod 6<>2 /\ x<>28).
Proof.
  induction 1 as [r P|x d g c t n A [F [X Y]] Z Q|
    x d g c e h p t n l A [F [X Y]] Z Q J E].
  - destruct (past _ P) as [U F]. destruct (past_safe _ P) as [D _].
    destruct r as [[d g c] t]. cbn [dim] in D. cbn [drive]. split; [exact F|].
    split; [lia|contradiction].
  - destruct (peel F) as (_ & _ & _ & B & T). split; [exact T|].
    split; [lia|]. intros U. specialize (B U). cbn [untouched] in Y. lia.
  - destruct (peel F) as (_ & _ & _ & B & T). split; [exact T|].
    split; [lia|]. intros U. specialize (B U). cbn [untouched] in Y. lia.
Qed.

Lemma first {x r} : Need x r -> untouched r -> 39<=x.
Proof.
  intros A U. destruct A.
  - destruct (live (viaD _ _ _ _ _ n H H0 H1)) as (_ & _ & K).
    specialize (K U). lia.
  - destruct (live (viaR _ _ _ _ _ _ _ _ n l H H0 H1 H2 H3)) as (_ & _ & K).
    specialize (K U). lia.
  - lia.
Qed.

End Edge32.

Module Export Responses32.
Import Individual62.
Import Lia ZArith QArith Lqa List.
Import Star27 Machine32 Init32 Clock32 Marks32 ListNotations.
Import Series27 Transfer27 Birth27 Low27 Cone27 Window27 Trace32.
Local Notation q := inject_Z.
Local Notation row := Star27.C.
Local Notation cst := constant.
Local Open Scope Q_scope.
Import Series32.
Local Open Scope Z_scope.
Import Laws32.

Module Live32.
Import Acct32 Advance32 Cut32 Walk32.

Inductive receipt m z : tape -> ink -> Prop :=
| fresh a : receipt m z bare a
| active n h d g c t k gain b (T:ser) :
    frame n h d g c t k gain b -> h<>[] ->
    T O==(q (z+2*gain)*(1#2))%Q ->
    known m (first h) (replay h T-J)%fps ->
    receipt m z (row (d-2*k) (g+gain) c >> t) (tag_at h gain >> b).
Definition relay m x r a := forall z t, edge x r z t ->
  receipt m z t (Streams.tl a).
Definition root_entry m := forall r a, PastM r a -> relay m (drive r) r a.

Lemma offer m n U E t b z : accepted m n U E t b ->
  (U O+E O==q z*(1#2))%Q -> receipt m z t b.
Proof.
  intros [h d g c t0 k gain b0 R G] B.
  destruct h as [|w h].
  - destruct (zero_frame R) as (-> & -> & -> & -> & -> & -> & _).
    change (receipt m z (bot >> bare) (tag_at [] 0 >> b0)).
    unfold bare. rewrite <- const_unfold. constructor.
  - eapply active with (T:=(unpaid (q gain) (q k) U+E)%fps).
    + exact R.
    + discriminate.
    + unfold unpaid,add. cbn [mul constant]. coefficient (H O).
      rewrite inject_Z_plus,inject_Z_mult. unfold inject_Z in *. lra.
    + exact G.
Qed.

Lemma feed {m h x T} : rules m -> known m x (replay h T-J)%fps ->
  exists f, pos f /\ known m x (replay h (cst (T O)+L*f)-J)%fps.
Proof.
  intros core G0. destruct (witness _ core) as (U & A0 & K).
  destruct (fill _ (tail T) A0 K) as (d & D & R).
  assert (Y:pos (lag (length h))).
  { induction (length h) as [|n IH].
    - apply const_pos; lra.
    - eapply transfer; [symmetry; apply lag_step|]. exact (mul_pos _ _ IH lag_pos). }
  exists (add (tail T) d). split; [auto|].
  assert (Z:T ≡ (cst (T O)+L*tail T)%fps).
  { rewrite delay_mul. intros [|i]; unfold add; cbn [delay constant]; unfold tail; ring. }
  eapply known_eq; [exact core| |eapply known_add with (d:=(d*(lag (length h)*L))%fps);
    [exact core|apply pass_mul; [exact D|apply mul_pos; [exact Y|exact lag_pos]]| |exact G0]].
  - rewrite !replay_formula. rewrite Z at 1. ring.
  - cbn [mul]. coefficient (L O). ring.
Qed.

Lemma flow m n h d g c t k gain b x (T:ser) E :
  rules m -> 0<=x -> frame n h d g c t k gain b -> h<>[] ->
  T O==(q (2*x+2*gain)*(1#2))%Q ->
  known m (first h) (replay h T-J)%fps -> livepay (dim t) E ->
  exists U, accepted m (length h) U E t b /\ U O==((3#4)*q (x+(g+gain)-c))%Q.
Proof.
  intros core X [K N D0 A0 V0 J0 H0] F B G Q0.
  assert (B0:T O==q (x+gain)).
  { rewrite B,!inject_Z_plus,!inject_Z_mult. unfold inject_Z. ring. }
  destruct (feed core G) as (P & R & G0).
  destruct (first_project T P x gain d g c X ltac:(lia) B0 R) as [D1 W0].
  exists (project (cst (T O)+L*P)%fps (q d) (q g) (q c)). split.
  - exact (histories _ core n _ _ _ K N F _ _ D1 Q0 (open_known _ core _ _ G0)).
  - exact W0.
Qed.

Lemma propagate m x r a0 : rules m -> 0<=x -> receipt m (2*x) r a0 -> relay m x r a0.
Proof.
  intros core X H0 z u A0.
  destruct H0 as [b|n h d g c t k gain b T K N B G].
  { assert (V0:u=Streams.tl bare) by (destruct A0; reflexivity).
    rewrite V0. change (receipt m z bare (Streams.tl b)). constructor. }
  destruct (outgoing A0) as (-> & E & R & Y).
  destruct (flow _ _ _ _ _ _ _ _ _ _ _ _ _ core X K N B G R) as (U & U0 & U1).
  eapply offer; [exact U0|]. rewrite U1. exact Y.
Qed.

Lemma live_relay m : rules m -> root_entry m -> forall x r b, LiveM x r b -> relay m x r b.
Proof.
  intros core Root x r b A0. induction A0 as
    [r a0 P|x d g c t y i b A0 IH B F|x d g c e h p t y l i b A0 IH B F L0 D0].
  - exact (Root r a0 P).
  - apply propagate; [exact core|lia|].
    replace (2*(6*y)) with (12*y) by lia. apply IH. apply edgeD; auto.
  - apply propagate; [exact core|lia|].
    replace (2*(6*y+4-4*l)) with (12*y+8-8*l) by lia. apply IH. apply edgeR; auto.
Qed.

Definition second_floor i z := forall x gain, i=once x gain -> 2000<=z+2*gain.
Lemma live_painted {x r} : Live x r -> exists a, LiveM x r a.
Proof.
  induction 1.
  - destruct (past_painted _ H0) as [a0 G]. exists a0. now apply mprimary.
  - destruct IHLive as [[i a0] R]. eexists; eapply mviaD; eassumption.
  - destruct IHLive as [[i a0] R]. eexists; eapply mviaR; eassumption.
Qed.
Lemma enter_floor i j y z : enter i j y -> z=2*y -> second_floor j z.
Proof. intros G K x gain ->. cbn [enter] in G. lia. Qed.
Lemma ghost_floor j x n : fictitious j x -> x=8*n+2 -> second_floor j (12*n+3).
Proof. intros G K y gain ->. cbn [fictitious] in G. lia. Qed.

Lemma collect m : rules m -> root_entry m -> wall ->
  forall z r, Need z r -> exists a0, receipt m z r a0 /\ second_floor (Streams.hd a0) z.
Proof.
  intros core Root Wall z r G.
  destruct G as
    [x d g c [[e h p] t] n U B F
    |x d g c e h p t n l U B F L0 D0
    |x d g c [[e h p] t] n U B F];
    destruct (live_painted U) as [[i [j b]] K];
    pose proof (live_relay _ core Root _ _ _ K) as A0;
    destruct (Wall _ _ _ _ _ _ _ _ _ _ _ K B) as (G1 & G2 & _ & G3);
    exists (j >> b); split.
  - eapply A0. exact (edgeD _ _ _ _ _ _ F).
  - eapply enter_floor; [exact (G1 _ F)|lia].
  - eapply A0. exact (edgeR _ _ _ _ (row e h p >> t) _ _ F L0 D0).
  - eapply enter_floor; [exact (G3 _ _ F L0 D0)|lia].
  - eapply A0. exact (edgeM _ _ _ _ _ _ F).
  - eapply ghost_floor; [exact (proj1 (G2 _ F))|exact F].
Qed.

Theorem by_replay m : rules m -> root_entry m -> wall -> safety -> ~halts Machine32.machine32 c0.
Proof.
  intros core Root Wall Safe. apply Raw32.from_needs. intros z r N.
  destruct (collect _ core Root Wall _ _ N) as (b & R & K).
  destruct R as [b|n h d g c t k gain b P F B G H0].
  - pose proof (Edge32.first N eq_refl). change (47<=z+2*4). lia.
  - pose proof (needs _ _ N) as Z0.
    destruct F as [U L0 D0 A0 V0 J0 F0].
    assert (T0:(18<=P O)%Q).
    { rewrite G. pose proof (qle 36 (z+2*gain) ltac:(lia)) as K0.
      change (36<=q (z+2*gain))%Q in K0. lra. }
    assert (T1:length h=1%nat -> (1000<=P O)%Q).
    { intro LH. destruct h as [|[x v u] [|r h]]; cbn [length] in LH; try lia.
      specialize (K x gain eq_refl). rewrite G. pose proof (qle _ _ K) as K0.
      change (2000<=q (z+2*gain))%Q in K0. lra. }
    pose proof (Safe _ _ _ _ U B T0 T1 (zero_projection _ core _ _ H0)) as P0.
    cbn [gap] in *. rewrite G,qsub,inject_Z_plus,inject_Z_mult in P0.
    rewrite Zle_Qle. rewrite !inject_Z_plus,!inject_Z_mult,!qsub,!inject_Z_plus.
    unfold inject_Z in *. lra.
Qed.

End Live32.

Module Plan32.
Import Acct32 Advance32 Cut32 Walk32 Live32.
Export RootActions.
Record plan m (F:tape -> ser) (K:ser) : Prop := {
  first_score : forall r y v t, Past r -> send r y v t -> Streams.tl r=bare ->
    legal y -> 2000<=y -> known m y (F r-J)%fps;
  deliver : forall r z s, Past r -> edge (drive r) r z s ->
    F r O == (q z*(1#2))%Q;
  extra : Pass K;
  delay_zero : K O==0;
  sent : forall r y v t k gain, Past r -> send r y v t ->
    0<=k -> 18*k<=gain ->
    11<=dim (Streams.tl t) ->
    gain+y+dim (Streams.tl r)+2*k<=2*dim (Streams.tl t) ->
    Pass (payment F K r y v t k gain) /\ payment F K r y v t k gain O==0;
  held : forall r y t k gain, Past r -> hold r y t -> 0<=k -> 18*k<=gain ->
    Pass (score F K t (k+1) (gain+y) - score F K r k gain)%fps;
  fused : forall r t k gain, Past r -> fuse r t -> 0<=k -> 18*k<=gain ->
    dim (Streams.tl r)<=goods (Streams.tl r)-gain+2 ->
    exists T, plain T /\ action (saved k gain (Streams.tl r)) T ≡ F t /\
      Pass (a*(T-score F K r k gain))%fps
}.

Inductive credit m (F:tape -> ser) (K:ser) (r:tape) : tape -> ink -> Prop :=
| credit_at n h d g c t k gain b :
    frame n h d g c t k gain b ->
    (h<>[] -> known m (first h) (replay h (score F K r k gain)-J)%fps) ->
    credit m F K r (row (d-2*k) (g+gain) c >> t) (tag_at h gain >> b).
Definition book m F K r a0 := credit m F K r (Streams.tl r) (Streams.tl a0).

Lemma book0 m F K : book m F K start44 (older >> blank_ink).
Proof.
  unfold book. cbn [start44 Streams.tl].
  replace bare with (row 3 5 1 >> bare) by (symmetry; apply const_unfold).
  replace blank_ink with (cold >> blank_ink) by (symmetry; apply const_unfold).
  change (credit m F K start44 (row (3-2*0) (5+0) 1 >> bare) (tag_at [] 0 >> blank_ink)).
  apply credit_at with (n:=O); [exact start_frame|congruence].
Qed.

Lemma report_root m F K r a0 :
  plan m F K -> Past r -> book m F K r a0 -> relay m (drive r) r a0.
Proof.
  intros A0 P B z s G.
  assert (S0:s=Streams.tl r) by (inversion G; reflexivity).
  pose proof (deliver _ _ _ A0 _ _ _ P G) as Y. subst s.
  clear G. unfold book in B. generalize dependent (Streams.tl r).
  generalize (Streams.tl a0). intros b t B.
  destruct B as [n h d g c t0 k gain bb R Q0].
  assert (V:h=[] \/ h<>[]) by (destruct h; [left|right]; congruence). destruct V as [V|V].
  - subst h. destruct (zero_frame R) as (-> & -> & -> & -> & -> & -> & _).
    change (receipt m z (bot >> bare) (tag_at [] 0 >> bb)).
    unfold bare. rewrite <-const_unfold. constructor.
  - eapply active; [exact R|exact V| |exact (Q0 V)].
    unfold score,unpaid,add. cbn [mul constant]. rewrite Y,(delay_zero _ _ _ A0).
    coefficient (H O). rewrite inject_Z_plus,inject_Z_mult. unfold inject_Z. ring.
Qed.

Lemma lag_pos32 h : pos (lag (length (A:=event) h)).
Proof.
  induction (length h) as [|n IH].
  - apply const_pos; lra.
  - eapply transfer; [symmetry; apply lag_step|]. exact (mul_pos _ _ IH lag_pos).
Qed.

Lemma lift0 h D : h<>[] \/ D O==0 ->
  (D*lag (length (A:=event) h))%fps O==0.
Proof.
  intros [N|K].
  - destruct h; [contradiction|]. cbn [length mul]. rewrite (lag_step _ O).
    cbn [mul]. coefficient (L O). ring.
  - cbn [mul]. rewrite K. ring.
Qed.
Lemma boost m x h P R : rules m ->
  known m x (replay h P-J)%fps -> Pass (R-P)%fps ->
  (h<>[] \/ (R-P)%fps O==0) -> known m x (replay h R-J)%fps.
Proof.
  intros core G0 Q0 D.
  eapply known_eq; [exact core| |eapply known_add with (d:=((R-P)*lag (length h))%fps);
    [exact core|apply pass_mul; [exact Q0|apply lag_pos32]|apply lift0; auto|exact G0]].
  rewrite !replay_formula. ring.
Qed.

Lemma raise_open {m h P R} : rules m ->
  known m (first h) (replay h P-J)%fps ->
  Pass (a*(R-P))%fps -> h<>[] ->
  opened m (first h) (a*(replay h R-J))%fps.
Proof.
  intros core G0 Q0 D.
  eapply opened_eq; [exact core| |eapply opened_add with (d:=(a*(R-P)*lag (length h))%fps);
    [exact core|apply pass_mul; [exact Q0|apply lag_pos32]|apply lift0; auto|exact (open_known _ core _ _ G0)]].
  rewrite !replay_formula. ring.
Qed.

Lemma refill {m F K r} n s b : rules m -> plan m F K ->
  accepted m n (F r) zero s b -> credit m F K r s b.
Proof.
  intros core A0 [h d g c t k gain b0 R G].
  econstructor; [exact R|]. intro N.
  eapply boost with (P:=(unpaid (q gain) (q k) (F r)+zero)%fps);
    [exact core|destruct h; [contradiction|exact G]| |auto]. unfold score.
  eapply pass_eq with (p:=(K*cst (q k+(1#2)*q gain))%fps); [ring|].
  apply pass_mul; [exact (extra _ _ _ A0)|apply const_pos].
  destruct R as [_ _ D0 N0]. pose proof (qnon _ D0). pose proof (qnon gain ltac:(lia)). lra.
Qed.

End Plan32.

Module Assembly32.
Import Acct32 Advance32 Cut32 Walk32 Live32.
Import Plan32.
Lemma send_credit m F K r t y v s u b b' :
  rules m -> plan m F K -> Past r -> send r y v t -> credit m F K r s b ->
  s=Streams.tl r -> u=Streams.tl t -> Stamp y v s u b b' ->
  18<=y -> y mod 2=0 -> (v=0 \/ v=2) ->
  enter older (Streams.hd b) y -> credit m F K t u b'.
Proof.
  intros core A0 P D0 [n h d g c t0 k gain f R G] S0 U0 R0 Y Z0 V0 H0.
  pose proof (record_call _ _ _ _ _ _ _ _ _ _ _ _ _ R R0 Y Z0 V0 (enter_hit _ _ _ H0)) as L0.
  pose proof (big_book L0 ltac:(discriminate)) as H1.
  pose proof (shift_stamp _ _ _ _ _ _ _ _ _ _ _ _ R0 (no_shift R)) as T0.
  destruct (write_bound correct (unbook (logged _ _ _ _ _ _ _ _ _ R))
    (plain_run _ _ _ _ _ _ T0) ltac:(lia)) as [H2 _]. cbn [dim] in H2.

  assert (E0:dim (Streams.tl r)+2*k=d). { rewrite <-S0. cbn [dim]. lia. }
  destruct (sent _ _ _ A0 _ _ _ _ k gain P D0 (waits _ _ _ _ _ _ _ _ _ R)
    (charged _ _ _ _ _ _ _ _ _ R) ltac:(rewrite <-U0; auto) ltac:(rewrite <-U0; lia))
    as [K0 K1].
  unfold payment in K0,K1. rewrite E0 in K0,K1.
  assert (T1:known m (first (Call (gain+y) v (row d g c >> t0)::h))
    (replay h (score F K r k gain)-J)%fps).
  { destruct h as [|h0 h].
    - destruct (zero_frame R) as (-> & -> & -> & -> & -> & -> & _).
      cbn [replay]. rewrite first_next. cbn [Nat.eqb length]. rewrite Z.add_0_l.
      change (enter older cold y) in H0. destruct H0 as [V E].
      eapply known_eq; [exact core| |eapply first_score; [exact A0|exact P|exact D0| |auto|apply E; discriminate]].
      + rewrite score0. reflexivity.
      + rewrite <-S0. symmetry. apply const_unfold.
    - rewrite first_next. exact (G ltac:(discriminate)). }
  destruct u as [[d0 g0 c0] tail0], b' as [i b'].
  pose proof (head_book L0) as I0.
  change (i=label (Call (gain+y) v (row d g c >> t0)::h)) in I0. subst i.
  pose proof (bounded _ _ _ _ _ _ _ _ _ R) as W0.
  replace d0 with (d0-2*0) by lia. replace g0 with (g0+0) by lia.
  replace (label (Call (gain+y) v (row d g c >> t0)::h))
    with (tag_at (Call (gain+y) v (row d g c >> t0)::h) 0)
    by (destruct h; reflexivity).
  eapply credit_at with (n:=S n); [eapply report; [exact L0|cbn [length]; lia]|].
  intros _. cbn [replay dim]. eapply boost; [exact core|exact T1|exact K0|right; exact K1].
Qed.

Lemma hold_credit m F K r t e b p s y j bb :
  rules m -> plan m F K -> Past r -> hold r y t ->
  credit m F K r (row e b p >> s) (j >> bb) ->
  3<e -> 18<=y -> y mod 2=0 ->
  credit m F K t (row (e-2) (b+y) p >> s) (wait_tag j y >> bb).
Proof.
  intros core A0 P D0 V0 E0 Y Z0.
  inversion V0 as [n h d g c s0 k gain f R G]; subst.
  change (match k with 0=>0 | Z.pos i=>Z.pos (xO i) | Z.neg i=>Z.neg (xO i) end) with (2*k) in *.
  replace (d-2*k-2) with (d-2*(k+1)) by lia. replace (g+gain+y) with (g+(gain+y)) by lia.
  rewrite wait_tag_eq. eapply credit_at.
  - eapply wait_frame; [exact R|lia..].
  - intro N. eapply boost; [exact core|exact (G N)| |auto].
    eapply held; [exact A0|exact P|exact D0|destruct R; lia|destruct R; lia].
Qed.

Lemma bare_credit m F K t : credit m F K t bare blank_ink.
Proof.
  replace bare with (row 3 5 1 >> bare) by (symmetry; apply const_unfold).
  replace blank_ink with (cold >> blank_ink) by (symmetry; apply const_unfold).
  change (credit m F K t (row (3-2*0) (5+0) 1 >> bare) (tag_at [] 0 >> blank_ink)).
  apply credit_at with (n:=O); [exact start_frame|congruence].
Qed.

Lemma fuse_credit m F K r t e b p s j bb :
  rules m -> plan m F K -> Past r -> fuse r t ->
  credit m F K r (row e b p >> s) (j >> bb) ->
  Streams.tl r=row e b p >> s -> credit m F K t s bb.
Proof.
  intros core A0 P D0 V0 T0.
  inversion V0 as [n h d g c s0 k gain f R G]; subst.
  change (match k with 0=>0 | Z.pos i=>Z.pos (xO i) | Z.neg i=>Z.neg (xO i) end) with (2*k) in *.
  assert (N0:h=[] \/ h<>[]) by (destruct h; [left|right]; congruence).
  destruct N0 as [N0|N0].
  { subst h. destruct (zero_frame R) as (_ & _ & _ & _ & _ & -> & ->).
    apply bare_credit. }
  destruct R as [B N D1 X I0 J0 F0].
  assert (A1:dim (Streams.tl r)<=goods (Streams.tl r)-gain+2).
  { destruct (log_mass _ _ (unbook B)) as (i & w & U & _). apply tail_mass in U.
    rewrite T0. cbn [goods dim]. lia. }
  destruct (fused _ _ _ A0 _ _ _ _ P D0 D1 X A1) as (T & U & M0 & Q0).
  rewrite T0 in M0. cbn [saved] in M0.
  replace (d-2*k+2*k) with d in M0 by lia. replace (g+gain-gain) with g in M0 by lia.
  pose proof (raise_open core (G N0) Q0 N0) as S0.
  pose proof (histories _ core n _ _ _ B N N0 _ _ U (no_pay _) S0) as L0.
  apply (refill (length h) _ _ core A0).
  eapply account_eq; [exact core|exact M0|exact L0].
Qed.

Lemma head_root {r b} : PastM r b -> Streams.hd b=older.
Proof.
  induction 1 as [|r t b f P IH R]; [reflexivity|].
  destruct R; cbn [Streams.hd] in *; subst; reflexivity.
Qed.
Lemma update m F K r t b f :
  rules m -> plan m F K -> wall -> PastM r b -> book m F K r b ->
  Sweep (drive r) 0 r t b f -> book m F K t f.
Proof.
  intros core A0 Wall P B S0.
  pose proof (stamp Wall S0 (mprimary _ _ P)) as R.
  pose proof (head_root P) as U.
  apply past_unmarked in P. clear S0.
  remember (drive r) as x. remember 0 as v.
  unfold book in *.
  destruct R as
   [d g c e hy p t x v y u i j aa bb [D1 _] Z0 Eq R
   |d g c e hy p t x v y i j aa _ Z0 Eq A1
   |d g c e hy p t x v y l i j aa _ Z0 Eq L0 Ee
   |d g c e hy p t x v y l u i j aa bb [_ [_ [_ R0]]] Z0 Eq L0 Ee R];
    cbn [Streams.hd Streams.tl drive] in *; subst x v i.
  - eapply send_credit with (y:=6*y) (v:=0);
      [exact core|exact A0|exact P|eapply sendD; eassumption|exact B|
       reflexivity|reflexivity|exact R|lia|lia|auto|exact (D1 _ Eq)].
  - eapply fuse_credit; [exact core|exact A0|exact P|eapply fuseM; eassumption|exact B|reflexivity].
  - replace (hy+6*y+4-4*l) with (hy+(6*y+4-4*l)) at 2 by lia.
    eapply hold_credit with (y:=6*y+4-4*l);
      [exact core|exact A0|exact P|eapply holdW; eassumption|exact B|lia|lia|lia].
  - eapply send_credit with (y:=6*y+4-4*l) (v:=2);
      [exact core|exact A0|exact P|eapply sendR; cbn [dim]; eassumption|exact B|
       reflexivity|reflexivity|exact R|lia|lia|auto|exact (R0 _ _ Eq L0 Ee)].
Qed.

Theorem root_replay m F K : rules m -> plan m F K -> wall -> root_entry m.
Proof.
  intros core A0 Wall r b P. eapply report_root; [exact A0|eapply past_unmarked; exact P|].
  induction P; [apply book0|eapply update; eassumption].
Qed.
Theorem by_plan m F K : rules m -> plan m F K -> wall -> safety -> ~halts Machine32.machine32 c0.
Proof.
  intros core A0 Wall Safe. eapply by_replay;
    [exact core|eapply root_replay; eassumption|exact Wall|exact Safe].
Qed.

End Assembly32.

Module Levels32.
(* The sufficient test for at least i steps inside this bare segment
   uses the worst descent 4*y>=3*x-6. *)
Definition eligible x (i:nat) :=
  match i with
  | O => True
  | S n => (x+6)*4^(Z.of_nat n)<2006*3^(Z.of_nat n)
  end.
Definition level x (i:nat) := x-48+Z.of_nat i*(x-16).
Definition low x (r:ser) := legal x /\ r O==(q x-12)%Q /\
  forall i, eligible x i -> (q (level x i)<=2*r 1%nat)%Q.
Definition lift x (r:ser) := legal x /\ r O==((3#4)*(q x-12))%Q /\
  forall i, eligible x i -> ((3#4)*(q (level x i)+q x-12)<=2*r 1%nat)%Q.

Lemma back x y n :
  3*x-6<=4*y -> eligible y (S n) -> eligible x n.
Proof.
  destruct n as [|n]; [intros; constructor|].
  unfold eligible. rewrite Nat2Z.inj_succ, !Z.pow_succ_r by lia.
  assert (0<=4^Z.of_nat n) by (apply Z.pow_nonneg; lia).
  intros. nia.
Qed.
Lemma init x n : 2000<=x -> eligible x n -> n=O.
Proof.
  destruct n; [trivial|]. cbn [eligible].
  assert (3^Z.of_nat n<=4^Z.of_nat n) by (apply Z.pow_le_mono_l; lia).
  assert (0<=4^Z.of_nat n) by (apply Z.pow_nonneg; lia).
  intros. nia.
Qed.
Lemma advance x y n : 4*y<=3*x+16 -> 4*level y (S n)<=3*(level x n+x-12).
Proof. unfold level. rewrite Nat2Z.inj_succ. intros. nia. Qed.

Lemma reaches x : 94<=x -> exists i, eligible x i /\ 900<=level x i.
Proof.
  intros X.
  (* The true first input is at least 94. *)
  destruct (Z_le_gt_dec 2000 x) as [X0|X0].
  { exists 0%nat. unfold eligible,level. change (Z.of_nat 0) with 0. split; [trivial| lia]. }
  destruct (Z_le_gt_dec 1499 x) as [X1|X1].
  { exists 1%nat. unfold eligible,level. change (Z.of_nat 1) with 1. split; lia. }
  destruct (Z_le_gt_dec 1123 x) as [X2|X2].
  { exists 2%nat. unfold eligible,level. change (Z.of_nat 2) with 2. split; lia. }
  destruct (Z_le_gt_dec 841 x) as [X3|X3].
  { exists 3%nat. unfold eligible,level. change (Z.of_nat 3) with 3. split; lia. }
  destruct (Z_le_gt_dec 629 x) as [X4|X4].
  { exists 4%nat. unfold eligible,level. change (Z.of_nat 4) with 4. split; lia. }
  destruct (Z_le_gt_dec 471 x) as [X5|X5].
  { exists 5%nat. unfold eligible,level. change (Z.of_nat 5) with 5. split; lia. }
  destruct (Z_le_gt_dec 352 x) as [X6|X6].
  { exists 6%nat. unfold eligible,level. change (Z.of_nat 6) with 6. split; lia. }
  destruct (Z_le_gt_dec 262 x) as [X7|X7].
  { exists 7%nat. unfold eligible,level. change (Z.of_nat 7) with 7. split; lia. }
  destruct (Z_le_gt_dec 195 x) as [X8|X8].
  { exists 8%nat. unfold eligible,level. change (Z.of_nat 8) with 8. split; lia. }
  destruct (Z_le_gt_dec 145 x) as [X9|X9].
  { exists 9%nat. unfold eligible,level. change (Z.of_nat 9) with 9. split; lia. }
  destruct (Z_le_gt_dec 107 x) as [X10|X10].
  { exists 10%nat. unfold eligible,level. change (Z.of_nat 10) with 10. split; lia. }
  exists 11%nat. unfold eligible,level. split; lia.
Qed.

Lemma low_start {x r} : legal x -> 2000<=x -> r O==(q x-12)%Q ->
  (q x/2-24 <= r 1%nat)%Q -> low x r.
Proof.
  intros X K D A0. split; [auto|]. split; [exact D|].
  intros n N. rewrite (init x n K N). replace (level x 0) with (x-48) by (unfold level; lia).
  rewrite qsub. unfold Qdiv, inject_Z in *. change (/2)%Q with (1#2) in *. lra.
Qed.
Lemma low_floor {x r} : low x r ->
  (450<=r 1%nat)%Q /\ (q x/2-24<=r 1%nat)%Q.
Proof.
  intros [[X _] [B R]]. destruct (reaches _ X) as [i [G A0]].
  pose proof (R _ G). pose proof (qle _ _ A0) as W. specialize (R O ltac:(constructor)).
  replace (level x 0) with (x-48) in R by (unfold level; lia).
  rewrite qsub in R. unfold Qdiv, inject_Z in *. change (/2)%Q with (1#2) in *. split; lra.
Qed.

Definition gain01 (p s:ser) := s O==p O /\ (p 1%nat<=s 1%nat)%Q.
Lemma gain_low x p s : gain01 p s -> low x p -> low x s.
Proof.
  intros [A B] [X [V W]]. split; [auto|]. split; [now rewrite A|].
  intros i N. specialize (W i N). lra.
Qed.
Lemma gain_lift x p s : gain01 p s -> lift x p -> lift x s.
Proof.
  intros [A B] [X [V W]]. split; [auto|]. split; [now rewrite A|].
  intros i N. specialize (W i N). lra.
Qed.

Lemma push_low x r : low x r -> lift x (mul a r).
Proof.
  intros [X [V W]]. unfold lift. split; [exact X|].
  split; [cbn [mul]; coefficient (a O); lra|].
  intros i N. specialize (W i N). cbn [mul]. unfold tail. coefficient (a O). coefficient (a 1%nat).
  lra.
Qed.

Lemma hop_info {z y E} : hop z y E ->
  3*z-18<=4*y<=3*z+4 /\ E O==(q y-(3#4)*q z)%Q /\ (0<=E 1%nat)%Q.
Proof.
  destruct 1 as [n|n l L0].
  - split; [lia|]. split; [rewrite !inject_Z_mult; unfold inject_Z; coefficient (zero O); ring|apply Qle_refl].
  - split; [lia|]. split.
    + unfold ER,add,tau. cbn [constant mul]. coefficient (V O). coefficient (L O).
      rewrite qsub,!inject_Z_plus,!inject_Z_mult. unfold inject_Z. ring.
    + destruct (Z.eq_dec l 0); [subst l|replace l with 1 by lia]; vm_compute; discriminate.
Qed.

Lemma step_low i x z w y E T :
  departure z w i x -> enter i cold y -> hop z y E -> fuel (q w) T ->
  (i=cold -> lift x (prior0 z T)) -> low y (add (prior0 z T) E).
Proof.
  intros [Z0 [W X]] [Y Y0] G F Q0.
  destruct (hop_info G) as [[A B] [B0 B1]].
  assert (D:((prior0 z T) O==(3#4)*q z-12)%Q /\
    ((prior0 z T) 1%nat == (3#4)*T O-(81#4))%Q).
  { unfold prior0,sub,add,opp. split.
    - cbn [mul constant]. coefficient (L O). coefficient (J O). ring.
    - cbn [mul constant]. unfold tail. cbn [mul]. unfold tail.
      coefficient (a O). coefficient (L O). coefficient (L 1%nat).
      coefficient (J 1%nat). ring. }

  destruct D as [D U]. split; [exact Y|]. unfold add. split; [lra|].
  intros [|n] N.
  - replace (level y 0) with (y-48) by (unfold level; lia).
    pose proof (qle (2*y) (3*w+5) ltac:(lia)) as W0.
    pose proof (fuel0 F).
    rewrite inject_Z_plus,!inject_Z_mult in W0. rewrite qsub. unfold inject_Z in *. lra.
  - assert (I0:i=cold) by (destruct i; [auto| |]; specialize (Y0 ltac:(discriminate));
      pose proof (init _ _ Y0 N); discriminate).
    destruct (Q0 I0) as [_ [_ H1]]. destruct (X I0) as [K _]. subst z.
    specialize (H1 n (back x y n ltac:(lia) N)).
    pose proof (qle _ _ (advance x y n ltac:(lia))) as F0.
    rewrite !inject_Z_mult,qsub,inject_Z_plus in F0. unfold inject_Z in *. lra.
Qed.

End Levels32.

Module Rates32.
Import Levels32.
Inductive place := recorded (x:Z) | crossing (x:Z) | bare_stage.
Definition beginning i x := match i with cold => crossing x | _ => bare_stage end.
Definition slot := place -> nat -> nat -> Q -> Prop.
(* Quotas are in full units, i.e. shift by +q Q a^u (or q Q a^(u+1))
   before feeding the numerical table to this interface. A slot can have
   any number of lower bounds, including none. *)
Record schedule := {
  fits : Z -> Prop;
  hard : slot;
  soft : slot
}.
Local Open Scope Q_scope.
Definition due (S:slot) k u j v := forall x, S k u j x -> x<=v.
Definition pr u r := (test*(power u*r))%fps.
Definition covered S k r := forall u j, due S k u j (pr u r j).
Definition terms d k r := covered (hard d) k r.
Definition payable d k r := covered (soft d) k r.

Definition tagged d x r := fits d x /\ low x r /\ terms d (recorded x) r.
Definition started d x r := fits d x /\ lift x r /\ terms d (crossing x) r.
Definition account_model d : model := Build_model (tagged d) (started d) (terms d bare_stage).

Lemma due_le S k u j x y : due S k u j x -> x<=y -> due S k u j y.
Proof. intros D P z E. specialize (D z E). lra. Qed.
Lemma pr_plus u p s : pr u (add p s) ≡ add (pr u p) (pr u s).
Proof. unfold pr. ring. Qed.
Lemma pr_add u p s j : pr u (add p s) j == pr u p j+pr u s j.
Proof. exact (pr_plus u p s j). Qed.
Lemma pr_l u p j : pr u (mul L p) (S j) == pr u p j.
Proof.
  assert (A:pr u (mul L p) ≡ mul L (pr u p)) by (unfold pr; ring).
  rewrite (A (S j)),(delay_mul _ (S j)). reflexivity.
Qed.
Lemma pr_a u p : pr u (mul a p) ≡ pr (S u) p.
Proof. unfold pr. cbn [power]. ring. Qed.
Lemma pr_eq u p s : p ≡ s -> pr u p ≡ pr u s.
Proof. intro E. unfold pr. now rewrite E. Qed.
Lemma cover_eq S k p s : p ≡ s -> covered S k p -> covered S k s.
Proof.
  intros E V u j. eapply due_le; [apply V|rewrite (pr_eq _ _ _ E j); apply Qle_refl].
Qed.
Lemma cover_add {S k p d} : Pass d -> covered S k p -> covered S k (add p d).
Proof.
  intros D V u j. eapply due_le; [apply V|].
  rewrite pr_add. assert (0<=pr u d j) by apply D. lra.
Qed.

Lemma same01 p s : p ≡ s -> gain01 p s.
Proof. intro E. split; [symmetry; apply E|rewrite (E 1%nat); apply Qle_refl]. Qed.
Lemma more01 p s : Pass s -> s O==0 -> gain01 p (add p s).
Proof. intros A K. pose proof (pass_pos _ A 1%nat). unfold add. split; lra. Qed.
Lemma tagged_eq d x p s : p ≡ s -> tagged d x p -> tagged d x s.
Proof.
  intros E [D [H0 K]]. split; [auto|]. split.
  - exact (gain_low _ _ _ (same01 _ _ E) H0).
  - exact (cover_eq _ _ _ _ E K).
Qed.
Lemma started_eq d x p s : p ≡ s -> started d x p -> started d x s.
Proof.
  intros E [D [H0 K]]. split; [auto|]. split.
  - exact (gain_lift _ _ _ (same01 _ _ E) H0).
  - exact (cover_eq _ _ _ _ E K).
Qed.
Lemma tagged_add d x p s : Pass s -> s O==0 -> tagged d x p -> tagged d x (add p s).
Proof.
  intros P E [D [H0 K]]. split; [auto|]. split.
  - exact (gain_low _ _ _ (more01 p _ P E) H0).
  - exact (cover_add P K).
Qed.
Lemma started_add d x p s : Pass s -> s O==0 -> started d x p -> started d x (add p s).
Proof.
  intros P E [D [H0 K]]. split; [auto|]. split.
  - exact (gain_lift _ _ _ (more01 p _ P E) H0).
  - exact (cover_add P K).
Qed.

Definition bare_cost z := (diff a*(J-cst ((3#4)*q z))+L*EM)%fps.
Record tariff (d:schedule) (U:ser) : Prop := {
  restore : forall x r, fits d x -> low x r ->
    payable d (recorded x) r -> terms d (recorded x) r;
  zero_row : forall x j v, fits d x -> (2<=j)%nat ->
    due (hard d) (recorded x) O j v -> 82*test j<=v;
  fresh_fits : forall x, (2000<=x)%Z -> legal x -> fits d x;
  capacity : forall x u j, fits d x -> (2000<=x)%Z ->
    due (soft d) (recorded x) u j (pr u (cst 60+cst 100000*U)%fps j);
  lift_row : forall x u j v, fits d x ->
    due (hard d) (recorded x) (S u) j v -> due (hard d) (crossing x) u j v;
  next_fits : forall x z y E, z=(x+4)%Z -> fits d x -> hop z y E -> legal y -> fits d y;
  launch_row : forall i x z y E u j v,
    (i=cold -> z=(x+4)%Z /\ fits d x) ->
    hop z y E -> enter i cold y -> fits d y ->
    due (hard d) (beginning i x) u j v ->
    due (soft d) (recorded y) u j (v+pr u E j);
  bare_row : forall i x n u j v,
    (i=cold -> (8*n+2=x+4)%Z /\ legal x /\ fits d x) ->
    (i<>cold -> (3200<=3*(8*n+2))%Z) ->
    due (hard d) (beginning i x) u (S j) v ->
    due (hard d) bare_stage u j (v+pr u (bare_cost (8*n+2)) (S j))
}.

Lemma begin_info {d i x p} : stage (account_model d) i x p ->
  terms d (beginning i x) p /\ (i=cold -> fits d x /\ lift x p).
Proof.
  destruct i; cbn [beginning stage account_model known opened reset].
  - intros [D [K R]]. auto.
  - intros; split; [assumption|congruence].
  - intros; split; [assumption|congruence].
Qed.

Lemma relay0 d U x r : tariff d U -> tagged d x r -> started d x (mul a r).
Proof.
  intros A0 (X & P & R). split; [exact X|]. split; [now apply push_low|].
  intros u j. eapply due_le; [apply (lift_row _ _ A0 x u j _ X (R _ _))|].
  rewrite (pr_a _ _ j). apply Qle_refl.
Qed.
Lemma relay1 d U i x z w y E T :
  tariff d U -> departure z w i x -> enter i cold y ->
  hop z y E -> fuel (q w) T ->
  stage (account_model d) i x (prior0 z T) ->
  tagged d y (add (prior0 z T) E).
Proof.
  intros A0 Z Y G F B. destruct (begin_info B) as [R X].
  assert (I0:i=cold -> z=(x+4)%Z /\ fits d x).
  { intro D. split; [exact (proj1 (proj2 (proj2 Z) D))|exact (proj1 (X D))]. }
  assert (J0:fits d y).
  { destruct Y as [K L0]. assert (E0:i=cold \/ i<>cold) by (destruct i; [left|right|right]; congruence).
    destruct E0 as [E0|E0].
    - destruct (I0 E0) as [G0 F0]. exact (next_fits _ _ A0 _ _ _ _ G0 F0 G K).
    - exact (fresh_fits _ _ A0 _ (L0 E0) K). }
  assert (P:low y (add (prior0 z T) E)).
  { eapply step_low; [exact Z|exact Y|exact G|exact F|intros N; apply (proj2 (X N))]. }
  split; [exact J0|]. split; [exact P|]. apply (restore _ _ A0 y _ J0 P).
  intros u j. eapply due_le.
  - exact (launch_row _ _ A0 _ _ _ _ _ u j _ I0 G Y J0 (R u j)).
  - rewrite pr_add. apply Qle_refl.
Qed.

Lemma bare_eq {z T} :
  mul L (debit J [] 0 0 ((3#4)*q z) T a EM) ≡ add (prior0 z T) (bare_cost z).
Proof.
  unfold debit,cut,prior0,bare_cost,diff,stub.
  change (bill []) with zero. change (lag (length ([]:list event))) with one.
  change (q 0) with 0%Q. liftq. ring.
Qed.
Lemma relayM d U i x n T :
  tariff d U -> (24<=8*n+2)%Z -> (i=cold -> (8*n+2=x+4)%Z /\ legal x) ->
  (i<>cold -> (3200<=3*(8*n+2))%Z) -> fuel 11 T ->
  stage (account_model d) i x (prior0 (8*n+2) T) ->
  terms d bare_stage (debit J [] 0 0 ((3#4)*q (8*n+2)) T a EM).
Proof.
  intros A0 _ X B _ G. destruct (begin_info G) as [R N].
  assert (X0:i=cold -> (8*n+2=x+4)%Z /\ legal x /\ fits d x).
  { intro E. destruct (X E). split; [auto|]. split; [auto|exact (proj1 (N E))]. }
  intros u j. eapply due_le.
  - exact (bare_row _ _ A0 _ _ _ u j _ X0 B (R _ _)).
  - rewrite <- (pr_l u _ j), (pr_eq _ _ _ (bare_eq) _), pr_add. apply Qle_refl.
Qed.

Lemma reserve {d U x r} :
  tariff d U -> legal x -> (2000<=x)%Z ->
  r O==q x-12 -> q x/2-24<=r 1%nat ->
  Pass (r-cst 60-cst 100000*U)%fps -> tagged d x r.
Proof.
  intros A0 X K H0 B P. pose proof (low_start X K H0 B) as L0.
  pose proof (fresh_fits _ _ A0 _ K X) as V0.
  split; [exact V0|]. split; [exact L0|].
  apply (restore _ _ A0 _ _ V0 L0).
  intros u j. eapply due_le; [exact (capacity _ _ A0 _ u j V0 K)|].
  assert (E:pr u r ≡ add (pr u (cst 60+cst 100000*U)%fps) (pr u (r-cst 60-cst 100000*U)%fps))
    by (unfold pr; ring).
  assert (N:0<=pr u (r-cst 60-cst 100000*U)%fps j) by apply P.
  rewrite (E j). change (pr u (cst 60+cst 100000*U)%fps j<=pr u (cst 60+cst 100000*U)%fps j+pr u (r-cst 60-cst 100000*U)%fps j). lra.
Qed.
Lemma ordinary d U x r :
  tariff d U -> tagged d x r -> pos (test*(r-cst 82))%fps.
Proof.
  intros A0 [X [Y G]].
  assert (F:(test*(r-cst 82) ≡ test*r-cst 82*test)%fps) by ring.
  intros j. rewrite (F j). unfold sub,add,opp. rewrite (const_mul _ _ j). unfold scale.
  destruct j as [|[|j]].
  - destruct Y as [[N _] [H0 K]]. pose proof (qle _ _ N).
    cbn [mul]. coefficient (test O). unfold inject_Z in *. lra.
  - pose proof (proj1 (low_floor Y)).
    cbn [mul]. unfold tail. coefficient (test O). coefficient (test 1%nat). lra.
  - pose proof (zero_row _ _ A0 _ (S (S j)) _ X ltac:(lia) (G O _)) as V0.
    assert (E:pr O r ≡ mul test r) by (unfold pr; cbn [power]; ring).
    rewrite (E _) in V0. lra.
Qed.

End Rates32.

Module Ledger32.
Import Levels32.
Import Rates32.
Local Open Scope Q_scope.
Definition axis (wait:bool) := if wait then one else a.
Definition origin (wait:bool) x := if wait then recorded x else crossing x.
Definition demand d (wait:bool) := if wait then soft d else hard d.
Definition adjust h k gain y b :=
  (diff b*(bill h + lag (length h)*stub (q gain+y) (q k)-J))%fps.

Lemma step_y h k gain y T b E :
  h<>[] -> fuel 11 T -> Delete b E ->
  gain01 (mul b (invoice J h k gain y T)) (debit J h k gain y T b E).
Proof.
  intros N G F. pose proof (fuel0 G).
  assert (C0:-(9#2)<=E O).
  { destruct F as [e B|]; [exact (proj1 (wait_coeff _ B))|vm_compute; discriminate]. }
  assert (A0:0<=(diff b*a*T+E)%fps O).
  { unfold diff,sub,add,opp. cbn [mul].
    coefficient (L O). coefficient (one O). coefficient (a O). lra. }
  destruct h as [|e h]; [contradiction|].
  set (s:=mul b (invoice J (e::h) k gain y T)).
  set (r:=(diff b*a*T+E)%fps).
  assert (D:debit J (e::h) k gain y T b E ≡ (s+L*(lag (length h)*r))%fps).
  { unfold debit,s,invoice,r. rewrite cut_lower. change (length (e::h)) with (S (length h)). apply add_respects; [reflexivity|]. rewrite (lag_step (length h)). ring. }
  assert (A1:0<=lag (length h) O).
  { destruct h.
    - change (0<=1). lra.
    - cbn [length]. rewrite (lag_step _ O). cbn [mul]. coefficient (L O). lra. }
  change (0<=r O) in A0.
  split.
  - rewrite (D O). unfold add at 1. cbn [mul]. coefficient (L O). ring.
  - rewrite (D 1%nat). unfold add at 1. rewrite (delay_mul _ 1%nat).
    cbn [delay mul]. nra.
Qed.

Definition favorable u j b E :=
  forall T, fuel 11 T -> 0<=pr u (diff b*a*T+E)%fps j.
Definition paid_late d wait x h k gain y E u j :=
  let c := (j+length h)%nat in
  forall v, due (hard d) (recorded x) u (S c) v ->
    due (demand d wait) (origin wait x) u c
      (v-pr u (adjust h k gain y (axis wait)) (S c)+pr u E j).

Record charges d : Prop := {
  relax_T : forall x r, fits d x -> low x r ->
    terms d (recorded x) r -> payable d (recorded x) r;
  row_fee : forall h r a0 k gain z E wait u j,
    Book h r a0 -> h<>[] -> (0<=k)%Z -> (18*k<=gain)%Z -> (24<=z)%Z ->
    second h gain z -> Delete (axis wait) E -> fits d (first h) ->
    favorable u j (axis wait) E \/
      paid_late d wait (first h) h k gain ((3#4)*q z) E u j
}.

Lemma cost_low h k gain y T b E u i :
  pr u (debit J h k gain y T b E) i ==
    pr u (b*invoice J h k gain y T)%fps i+
    (lag (length h)*pr u (diff b*a*T+E)%fps)%fps i.
Proof.
  assert (D:pr u (debit J h k gain y T b E) ≡
    add (pr u (b*invoice J h k gain y T)%fps) (lag (length h)*pr u (diff b*a*T+E)%fps)%fps).
  { unfold pr,debit,invoice. rewrite cut_lower. ring. }
  exact (D i).
Qed.

Lemma cost_high h k gain y T b E u j :
  let i := (j+length h)%nat in
  pr u (debit J h k gain y T b E) i ==
    pr u (invoice J h k gain y T) (S i) - pr u (adjust h k gain y b) (S i) + pr u E j.
Proof.
  intro i.
  assert (D:pr u (L*debit J h k gain y T b E)%fps ≡
    (pr u (invoice J h k gain y T)-pr u (adjust h k gain y b)+L*(lag (length h)*pr u E))%fps).
  { unfold pr,debit,invoice,adjust,cut,prior,diff. ring. }
  rewrite <- (pr_l u _ i),(D (S i)).
  unfold sub,add,opp. rewrite (delay_mul _ (S i)). cbn [delay]. rewrite lag_mul.
  rewrite (proj2 (Nat.ltb_ge i (length h)) ltac:(unfold i; lia)).
  replace (i-length h)%nat with j by (unfold i; lia). ring.
Qed.

Lemma cut_terms {d U h r a0 k gain z} wait E T :
  tariff d U -> charges d ->
  Book h r a0 -> h<>[] -> (0<=k)%Z -> (18*k<=gain)%Z -> (24<=z)%Z ->
  second h gain z -> Delete (axis wait) E -> fuel 11 T ->
  let y := ((3#4)*q z)%Q in
  tagged d (first h) (invoice J h k gain y T) ->
  covered (demand d wait) (origin wait (first h)) (debit J h k gain y T (axis wait) E).
Proof.
  intros A0 B K N V0 D0 Z0 F H0 G y R.
  set (x:=first h).
  set (p:=invoice J h k gain y T) in *.
  assert (X:fits d x) by exact (proj1 R).
  assert (C0:covered (demand d wait) (origin wait x) (mul (axis wait) p)).
  { destruct wait.
    - eapply cover_eq with (p:=p); [cbn [axis]; ring|].
      exact (relax_T _ B _ _ X (proj1 (proj2 R)) (proj2 (proj2 R))).
    - exact (proj2 (proj2 (relay0 _ _ _ _ A0 R))). }
  intros u i.
  destruct (lt_dec i (length h)) as [J0|J0].
  - eapply due_le; [exact (C0 u i)|].
    rewrite cost_low, lag_mul, (proj2 (Nat.ltb_lt _ _) J0).
    unfold p. lra.
  - set (j:=(i-length h)%nat). replace i with (j+length h)%nat by (unfold j; lia).
    destruct (row_fee d B _ _ _ _ _ _ _ wait u j K N V0 D0 Z0 F H0 X) as [Y|Y].
    + eapply due_le; [exact (C0 _ _)|].
      rewrite cost_low, lag_mul.
      rewrite (proj2 (Nat.ltb_ge (j+length h) (length h)) ltac:(lia)).
      replace (j+length h-length h)%nat with j by lia.
      specialize (Y T G). unfold p. lra.
    + eapply due_le; [exact (Y _ (proj2 (proj2 R) u _))|].
      unfold p, y. rewrite cost_high. apply Qle_refl.
Qed.

Theorem complete {d U} : tariff d U -> charges d -> Pass U -> 1<=U O ->
  rules (account_model d).
Proof.
  intros A0 B P Q0.
  constructor.
  - exact (tagged_eq d).
  - exact (started_eq d).
  - exact (cover_eq _ _).
  - exact (tagged_add d).
  - exact (started_add d).
  - now exists U.
  - intros. eapply relay0; eassumption.
  - intros. eapply relay1; eassumption.
  - intros. eapply relayM; eassumption.
  - intros h r a0 k gain z T E K N V0 D0 Z0 F W G R.
    change (tagged d (first h) (invoice J h k gain ((3#4)*q z) T)) in R.
    pose proof (step_y h k gain ((3#4)*q z) _ _ _ N G (pause _ W)) as R0.
    set (y:=((3#4)*q z)%Q) in *.
    assert (Y0:low (first h) (debit J h k gain y T one E)).
    { eapply gain_low; [exact R0|].
      eapply gain_low; [|exact (proj1 (proj2 R))]. apply same01; ring. }
    split; [exact (proj1 R)|]. split; [exact Y0|].
    eapply restore; [exact A0|exact (proj1 R)|exact Y0|].
    exact (cut_terms true _ _ A0 B K N V0 D0 Z0 F (pause _ W) G R).
  - intros h r a0 k gain z T K N V0 D0 Z0 F G R.
    change (tagged d (first h) (invoice J h k gain ((3#4)*q z) T)) in R.
    split; [exact (proj1 R)|]. split.
    + eapply gain_lift; [eapply step_y; [exact N|exact G|apply absorb]|].
      exact (push_low _ _ (proj1 (proj2 R))).
    + exact (cut_terms false _ _ A0 B K N V0 D0 Z0 F absorb G R).
  - intros x r H0. exact (ordinary d U x r A0 H0).
Qed.

End Ledger32.

Module Mix32.
Import Levels32.
Import Rates32 Ledger32.
Local Open Scope Q_scope.
Definition price := Z -> Q.
Definition tagfee (p:price) x := cst (p x).
Definition qualifies E := E=zero \/ E=ER 0 \/ E=ER 1.
Definition region := nat -> nat -> Prop.
Definition active (Reg:region) u j :=
  exists f, Reg u f /\ (f<=j)%nat.
Definition required p (Reg:region) : slot :=
  fun place u j v =>
   match place with
   | recorded x => v=pr u (tagfee p x) j
   | crossing x => v=pr u (a*tagfee p x)%fps j
   | bare_stage => active Reg u j /\
      exists E, qualifies E /\ v=pr u (cst 60-E)%fps j
   end.
Definition limit p Reg : slot :=
  fun place u j v => active Reg u j /\ required p Reg place u j v.

Definition mix (N:nat) (d:schedule) p Reg : schedule :=
  {| fits := fits d;
     hard := fun k u => if Nat.ltb u N then hard d k u else required p Reg k u;
     soft := fun k u => if Nat.ltb u N then soft d k u else limit p Reg k u |}.
Record band (N:nat) (d:schedule) (U:ser) (p:price) : Prop := {
  is_legal : forall x, fits d x -> legal x;
  fresh : forall x, (2000<=x)%Z -> legal x -> fits d x;
  reach : forall x z y E, z=(x+4)%Z -> fits d x -> hop z y E -> legal y -> fits d y;
  cal : forall x j v, fits d x -> (2<=j)%nat ->
    due (hard d) (recorded x) O j v -> p x*test j<=v;

  revive : forall x r, fits d x -> low x r ->
    (forall u j, (u<N)%nat -> due (soft d) (recorded x) u j (pr u r j)) ->
    forall u j, (u<N)%nat -> due (hard d) (recorded x) u j (pr u r j);
  loose : forall x u j v, (u<N)%nat -> fits d x ->
    due (hard d) (recorded x) u j v -> due (soft d) (recorded x) u j v;
  cap : forall x u j, (u<N)%nat -> fits d x -> (2000<=x)%Z ->
    due (soft d) (recorded x) u j (pr u (cst 60+cst 100000*U)%fps j);
  step : forall x u j v, (S u<N)%nat -> fits d x ->
    due (hard d) (recorded x) (S u) j v -> due (hard d) (crossing x) u j v;
  edge : forall x u j, S u=N -> fits d x ->
    due (hard d) (crossing x) u j (pr u (a*tagfee p x)%fps j);
  fire : forall i x z y E u j v, (u<N)%nat ->
    (i=cold -> z=(x+4)%Z /\ fits d x) ->
    hop z y E -> enter i cold y -> fits d y ->
    due (hard d) (beginning i x) u j v ->
    due (soft d) (recorded y) u j (v+pr u E j);
  omit : forall i x n u j v, (u<N)%nat ->
    (i=cold -> (8*n+2=x+4)%Z /\ legal x /\ fits d x) ->
    (i<>cold -> (3200<=3*(8*n+2))%Z) ->
    due (hard d) (beginning i x) u (S j) v ->
    due (hard d) bare_stage u j (v+pr u (bare_cost (8*n+2)) (S j));

  fee : forall h r a0 k gain z E wait u j, (u<N)%nat ->
    Book h r a0 -> h<>[] -> (0<=k)%Z -> (18*k<=gain)%Z -> (24<=z)%Z ->
    second h gain z -> Delete (axis wait) E -> fits d (first h) ->
    favorable u j (axis wait) E \/
      paid_late d wait (first h) h k gain ((3#4)*q z) E u j
}.

End Mix32.

End Responses32.

(* #32. Integer barriers. *)

Module Export WallProof32.
Import Individual62.
Import Lia ZArith.
Import Star27 Machine32 Init32 Clock32 Marks32.

Module Wall32.
Local Open Scope Z_scope.

(* The relation describes the first two actual touches of the right
   marker.  z is the current owner's G; E is a lower bound on its next
   effective input.  b and Y belong to the right marker.  The parameter
   e is the physical dimension of that marker.  A shift or a merge by a
   still earlier owner may change the current owner's dimension, which
   is why that dimension is not a parameter. *)
Inductive Flow (z E c e:Z) : Z -> Z -> Prop :=
| direct n Y :
    z=8*n -> 4*Y>=3*(E+4*n+c-e) ->
    Flow z E c e (6*n) Y
| wrap n l Y :
    z=8*n+4+2*l -> 0<=l<=1 -> e=3 ->
    4*Y>=3*(E+4*n+c+8*l-e) ->
    Flow z E c e (6*n+4-4*l) Y
| absorb n b Y :
    z=8*n+2 -> b>=10*n+5+c+E ->
    Flow z E c e b Y
| pause n l z' E' b Y :
    z=8*n+4+2*l -> 0<=l<=1 -> e>3 ->
    z'>=E+4*n+1+c+8*l -> z'>=24 -> 18<=E' ->
    18<=b -> Flow z' E' (1-2*l) (e-2) b Y ->
    Flow z E c e (6*n+4-4*l+b) Y.

Lemma push {z E c e b Y} :
  Flow z E c e b Y -> 24<=z -> 18<=E -> -1<=c -> 3<e -> 3*z<=4*b.
Proof. destruct 1; lia. Qed.

Definition allowed x v :=
  (x mod 6=0 /\ (v=0 \/ v=2)) \/ (x mod 6=4 /\ v=2).
Definition next x := 6*(x/8) +
  (if Z.eqb (x mod 8) 0 then 4 else if Z.eqb (x mod 8) 4 then 6 else 0).
Definition phase x := if Z.eqb (x mod 8) 4 then 0 else 2.
Definition price x := if Z.eqb (x mod 4) 2 then 1 else 3.
Definition size x v := x/2+3+v+
  (if Z.eqb (x mod 8) 2 then 1 else if Z.eqb (x mod 8) 6 then 3 else 0).
Definition extra x v :=
  (if Z.eqb (x mod 8) 6 then (5*x+50)/4
   else x/2 + (if Z.eqb (x mod 8) 0 then -2 else if Z.eqb (x mod 8) 2 then 5 else 0))+v.
Definition onward x := x mod 8<>6.
Definition packet z y :=
   (z mod 8=0 /\ y=3*z/4) \/
   (z mod 8=4 /\ y=3*z/4+1) \/
   (z mod 8=6 /\ y=3*z/4-4).

Definition flat (H:Z->Z) z E :=
  3200<=3*z /\ forall y, packet z y ->
    2000<=y /\ 4*H y<3*(E+z/2-4).
Definition terminal H z E :=
  flat H z E /\ (z mod 8=2 -> forall z' E', z' mod 2=0 ->
    4*z'>=5*z+30+4*E -> 18<=E' -> flat H z' E').

(* The numerical part of the wall. Mark x v is a true first call.
   Front x v b E is a possible pair of effective future inputs to
   the resulting marker, according to the numerical certificate. *)
Record Plan := {
  H : Z -> Z;
  Mark : Z -> Z -> Prop;
  Front : Z -> Z -> Z -> Z -> Prop;
  far y : 4892<=y -> H y=0;
  start x v : 2000<=x -> allowed x v -> Mark x v;
  good x v : Mark x v -> legal x /\ allowed x v;
  follow x v : Mark x v -> onward x -> Mark (next x) (phase x);
  launch x v b E : 2000<=x -> allowed x v ->
    b mod 2=0 -> x<=2*b -> H x<b -> 18<=E -> Front x v b E;
  actual x v b E : Front x v b E -> 1586<=b;
  ghost x v b E : Front x v b E -> onward x ->
    4000<=3*(extra x v+b) /\ (next x<2000 -> 6280<=3*(extra x v+b));
  transfer x v b E b' Y : Front x v b E -> onward x ->
    Flow (extra x v+b) E (price x) (size (next x) (phase x)) b' Y ->
    b' mod 2=0 -> 18<=b' -> 18<=Y -> Front (next x) (phase x) b' Y;
  endmark x v b E : Front x v b E -> x mod 8=6 -> terminal H (extra x v+b) E
}.

Definition req := Z -> Z -> Prop.
Definition Ready (R:req) z E := R z E /\ 24<=z /\ z mod 2=0 /\ 18<=E.
Definition after k gap : req := fun z _ => k+gap<=z.
Definition minnext t := Z.max 18 ((3*t+3)/4).
Lemma minnext_spec t : 18<=minnext t /\ 3*t<=4*minnext t.
Proof. unfold minnext; lia. Qed.
Lemma minnext_le t u : 18<=u -> 3*t<=4*u -> minnext t<=u.
Proof. unfold minnext; lia. Qed.

Section Logic.
Variable P : Plan.

(* The head is always active: it may be inherited through an M.
   With the next absolute G as parameter, only its cost c matters. *)
Inductive Tree : req -> Z -> tape -> ink -> Prop :=
| leaf R :
    (forall z E, Ready R z E -> terminal (H P) z E) ->
    Tree R 1 bare blank_ink
| node R c e h p t j a Q :
    j<>cold ->
    (forall z E, Ready R z E -> fictitious j z) ->
    (forall z E b Y, Ready R z E -> Flow z E c e b Y ->
       b mod 2=0 -> 18<=b -> 18<=Y ->
       enter older j b /\ Q (b+h-p) Y) ->
    Tree Q p t a ->
    Tree R c (C e h p >> t) (j >> a).

Lemma weak R S c t a : Tree R c t a ->
  (forall z E, Ready S z E -> Ready R z E) ->
  Tree S c t a.
Proof.
  destruct 1 as [R B|R c e h p t j a Q I F G K]; intro W.
  - apply leaf. now intros z E X; apply B, W.
  - eapply node; [exact I| | |exact K].
    + intros z E X; exact (F _ _ (W _ _ X)).
    + intros z E b Y X. exact (G _ _ _ _ (W _ _ X)).
Qed.

Lemma fact1 x v : Mark P x v ->
  11<=size x v /\ -1<=price x /\ extra x v mod 2=0.
Proof.
  intro M. destruct (good P _ _ M) as [[A [B K]] L].
  unfold allowed in L. unfold size, price, extra.
  repeat match goal with |- context[Z.eqb ?u ?w] => destruct (Z.eqb_spec u w) end;
    lia.
Qed.

Inductive Built x v : tape -> ink -> Prop :=
| finished t a :
  Tree (fun z E => Front P x v (z-extra x v) E) (price x) t a ->
  Built x v (C (size x v) (extra x v+price x) (price x) >> t)
      (once x 0 >> a).

Lemma fresh_node x v t a :
  Mark P x v -> onward x -> Built (next x) (phase x) t a ->
  Tree (fun z E => Front P x v (z-extra x v) E) (price x) t a.
Proof.
  intros M D B. destruct B as [t a T].
  eapply node; [discriminate| | |exact T].
  - intros z E [F _]. cbn [fictitious].
    pose proof (ghost P _ _ _ _ F D). lia.
  - intros z E b Y [F _] A L K U.
    assert (G:Front P (next x) (phase x) b Y).
    { apply (transfer P _ _ _ _ _ _ F D); [|assumption..].
      replace (extra x v+(z-extra x v)) with z by lia. assumption. }
    split; [cbn [enter]; pose proof (actual P _ _ _ _ G); lia|].
    replace (b+(extra (next x) (phase x)+price (next x))-price (next x)-
      extra (next x) (phase x)) with b by lia. exact G.
Qed.

Lemma fresh_leaf x v : Mark P x v -> x mod 8=6 ->
  Tree (fun z E => Front P x v (z-extra x v) E) (price x) bare blank_ink.
Proof.
  intros M D. unfold price. replace (x mod 4) with 2 by lia. apply leaf.
  intros z E [F _]. pose proof (endmark P _ _ _ _ F D) as K.
  replace (extra x v+(z-extra x v)) with z in K by lia. exact K.
Qed.

End Logic.
End Wall32.

Module WallGrid32.
Import List.
Import Wall32 ListNotations.
Local Open Scope Z_scope.

(* b = X+2rn, E >= A+kn. Split n into its four residue classes.
   No bound on the actual magnitudes of b,E is used. *)
Record cell := Cell { base:Z; stride:Z; slope:Z; intercept:Z }.
Definition inside g b E :=
  0<=stride g /\ 0<=slope g /\ exists n, 0<=n /\
  b=base g+2*stride g*n /\ intercept g+slope g*n<=E.
Definition cover (l:list cell) b E := exists g, In g l /\ inside g b E.
Definition point x := Cell x 1 0 18.
Definition bunch x := Cell x 3 0 18.

Definition slot g h i := Cell (base g+h+2*stride g*i) (stride g)
  (slope g) (intercept g+slope g*i).
Definition has g z E :=
  0<=stride g /\ 0<=slope g /\ exists n, 0<=n /\
  z=base g+8*(stride g*n) /\ intercept g+4*(slope g*n)<=E.
Definition height g := Z.max 18 (intercept g).
Definition quartet h g :=
  [slot g h 0;slot g h 1;slot g h 2;slot g h 3].
Definition blocks h l := flat_map (quartet h) l.

Lemma pick h g b E :
  inside g b E -> exists s, In s (quartet h g) /\ has s (h+b) E.
Proof.
  intros (R & K & n & N & -> & B).
  exists (slot g h (n mod 4)). split.
  - assert (A:n mod 4=0 \/ n mod 4=1 \/ n mod 4=2 \/ n mod 4=3) by lia.
    unfold quartet; cbn [In]. destruct A as [->|[->|[->| ->]]]; auto.
  - unfold has. cbn [base stride slope intercept slot]. split; [exact R|].
    split; [exact K|]. exists (n/4). split; [lia|]. split.
    + replace (n mod 4) with (n-4*(n/4)) by lia. ring.
    + replace (n mod 4) with (n-4*(n/4)) by lia.
      replace (intercept g + slope g * (n-4*(n/4)) + 4*(slope g*(n/4)))
         with (intercept g+slope g*n) by ring. exact B.
Qed.
Lemma choose h l b E :
  cover l b E -> exists s, In s (blocks h l) /\ has s (h+b) E.
Proof.
  intros (g & I & B). destruct (pick h _ _ _ B) as (s & L & T).
  exists s; split; [apply in_flat_map; eauto|exact T].
Qed.
Lemma starts {g z E} :
  has g z E -> 18<=E ->
  base g<=z /\ height g<=E /\ z mod 8=base g mod 8.
Proof.
  intros (R & K & n & N & -> & B) H.
  unfold height. pose proof (Z.mul_nonneg_nonneg _ _ R N).
  pose proof (Z.mul_nonneg_nonneg _ _ K N).
  replace (base g+8*(stride g*n)) with (base g+stride g*n*8) by ring.
  rewrite Z.mod_add by lia. lia.
Qed.

Lemma point_in x b E : x mod 2=0 -> b mod 2=0 -> x<=b -> 18<=E ->
  inside (point x) b E.
Proof.
  unfold inside,point; cbn [base stride slope intercept]. split; [lia|].
  split; [lia|]. exists ((b-x)/2). lia.
Qed.
Lemma bunch_in x b E : b mod 6=x mod 6 -> x<=b -> 18<=E ->
  inside (bunch x) b E.
Proof.
  unfold inside,bunch; cbn [base stride slope intercept]. split; [lia|].
  split; [lia|]. exists ((b-x)/6). lia.
Qed.

(* A bag unites D progressions and three upward tails, for M/WW/WM,
   W0D and W1D respectively.  All entries at or beyond the first
   tail can be dropped. *)
Record bag := Bag { tail0:Z; wd0:Z; wd1:Z; prog:list cell }.
Definition empty := Bag 65536 65536 65538 [].
Definition included w b E :=
  (tail0 w<=b /\ tail0 w mod 2=0) \/
  (wd0 w<=b /\ b mod 6=wd0 w mod 6) \/
  (wd1 w<=b /\ b mod 6=wd1 w mod 6) \/ cover (prog w) b E.
Definition flush w :=
  point (tail0 w)::filter (fun q => base q <? tail0 w)
    (bunch (wd0 w)::bunch (wd1 w)::prog w).

Lemma flush_in w b E : tail0 w mod 2=0 -> b mod 2=0 -> 18<=E ->
  included w b E -> cover (flush w) b E.
Proof.
  intros X K U I. unfold flush.
  destruct (Z_le_gt_dec (tail0 w) b) as [T|T].
  { eexists; split; [now left|]. apply point_in; auto. }
  destruct I as [[L _]|[[L D]|[[L D]|[g [G A]]]]]; [lia| | |].
  - exists (bunch (wd0 w)). split; [|apply bunch_in; assumption].
    right; apply filter_In. split; [now left|apply Z.ltb_lt; cbn [base bunch];lia].
  - exists (bunch (wd1 w)). split; [|apply bunch_in; assumption].
    right; apply filter_In. split; [now right;left|apply Z.ltb_lt; cbn [base bunch];lia].
  - exists g. split; [|assumption]. right. apply filter_In. split; [now right;right|].
    destruct A as (R & _ & n & N & B & _).
    apply Z.ltb_lt. nia.
Qed.

End WallGrid32.

Module WallBag32.
Import List.
Import Wall32 ListNotations.
Import WallGrid32.
Local Open Scope Z_scope.

Inductive cmd := direct (g:cell) | merge (x:Z) |
                 wait0 (x y:Z) | wait1 (x y:Z).
Definition add (u:cmd) w :=
  match u with
  | direct g => Bag (tail0 w) (wd0 w) (wd1 w) (g::prog w)
  | merge x => Bag (Z.min x (tail0 w)) (wd0 w) (wd1 w) (prog w)
  | wait0 x y => Bag (Z.min x (tail0 w)) (Z.min y (wd0 w)) (wd1 w) (prog w)
  | wait1 x y => Bag (Z.min x (tail0 w)) (wd0 w) (Z.min y (wd1 w)) (prog w)
  end.
Definition accepts u b E :=
  match u with
  | direct g => inside g b E
  | merge x => x<=b
  | wait0 x y => x<=b \/ (y<=b /\ b mod 6=4)
  | wait1 x y => x<=b \/ (y<=b /\ b mod 6=0)
  end.
Definition valid u :=
  match u with
  | direct _ => True
  | merge x => x mod 2=0
  | wait0 x y => x mod 2=0 /\ y mod 6=4
  | wait1 x y => x mod 2=0 /\ y mod 6=0
  end.
Definition sorted w :=
  tail0 w mod 2=0 /\ wd0 w mod 6=4 /\ wd1 w mod 6=0.
Lemma min_rem x y r d :
  x mod d=r -> y mod d=r -> Z.min x y mod d=r.
Proof. destruct (Z.min_spec x y) as [[_ ->]|[_ ->]]; auto. Qed.
Lemma add_sort u w : valid u -> sorted w -> sorted (add u w).
Proof.
  destruct u; unfold sorted,valid,add; cbn [tail0 wd0 wd1];
  intros K [I [F T]]; repeat split; try (apply min_rem); tauto.
Qed.
Lemma add_in u w b E : valid u -> sorted w ->
  accepts u b E \/ included w b E -> included (add u w) b E.
Proof.
  intros K S. pose proof (add_sort _ _ K S) as [P [A B]].
  destruct S as [Q [X Y]]. unfold included.
  rewrite P,A,B,Q,X,Y. destruct u; cbn [add accepts tail0 wd0 wd1 prog].
  - intros [I|[I|[I|[I|[g0 [J L]]]]]]; try tauto.
    + right;right;right. exists g. split; [now left|exact I].
    + right;right;right. exists g0. split; [now right|exact L].
  - intuition lia.
  - intuition lia.
  - intuition lia.
Qed.

Definition dstep c d g :=
  Cell (3*base g/4) (3*stride g) (3*(slope g+stride g))
       (3*(intercept g+base g/2+c-d)/4).
Definition mstep g := 2*((5*base g+4*height g+14+7)/8).
Definition wstep g := 2*((21*base g+18*height g+244+31)/32).
Definition wdir g r l :=
  6*((9*base g+6*height g+8-2*l-8*r+47)/48)+r.
Definition command c d g :=
  let m:=base g mod 8 in
  if m =? 0 then direct (dstep c d g)
  else if m =? 2 then merge (mstep g)
  else if m =? 4 then wait0 (wstep g) (wdir g 4 0)
  else wait1 (wstep g) (wdir g 0 1).

Lemma cmd_ok c d g : valid (command c d g).
Proof.
  unfold command. repeat match goal with
   | |- context [if ?b then _ else _] => destruct b end;
   cbn [valid]; unfold mstep,wstep,wdir; first [exact I|lia].
Qed.

Fixpoint arrange c d (gs:list cell) :=
  match gs with
  | [] => empty
  | g::l => add (command c d g) (arrange c d l)
  end.
Definition update c d gs := flush (arrange c d gs).
Lemma arrange_sort c d gs : sorted (arrange c d gs).
Proof.
  induction gs; [vm_compute; auto|]. apply add_sort; [apply cmd_ok|exact IHgs].
Qed.
Lemma arrange_hold c d gs g b Y :
  In g gs -> accepts (command c d g) b Y ->
  included (arrange c d gs) b Y.
Proof.
  induction gs as [|q gs IH]; [contradiction|]. intros [->|K] B;
    apply add_in; first [apply cmd_ok|apply arrange_sort|auto].
Qed.
Lemma update_hold c d gs g b Y :
  In g gs -> accepts (command c d g) b Y -> b mod 2=0 -> 18<=Y ->
  cover (update c d gs) b Y.
Proof.
  intros I A B J. apply flush_in; [apply (proj1 (arrange_sort _ _ _))|auto|auto|].
  eapply arrange_hold; eassumption.
Qed.
End WallBag32.

Module WallRoute32.
Import List.
Import Wall32 ListNotations.
Import WallGrid32.
Import WallBag32.
Local Open Scope Z_scope.

Lemma dpass z g E n c d Y :
  has g z E -> z=8*n -> 4*Y>=3*(E+4*n+c-d) ->
  inside (dstep c d g) (6*n) Y.
Proof.
  intros (R & K & k & N & Z & A) B W.
  unfold inside, dstep; cbn [base stride slope intercept].
  split; [lia|]. split; [lia|]. exists k; split; [lia|]. split.
  - replace (2*(3*stride g)*k) with (6*(stride g*k)) by ring. lia.
  - replace (3*(slope g+stride g)*k)
       with (3*(slope g*k)+3*(stride g*k)) by ring. lia.
Qed.

(* First W followed by either a D or another intervention.
   A third touch still sees dimension at least seven. *)
Lemma two z E e b Y n l z' E' :
  z=8*n+4+2*l -> 0<=l<=1 -> 11<=e ->
  z'>=E+4*n+2+8*l -> z'>=24 -> 18<=E' ->
  Flow z' E' (1-2*l) (e-2) b Y ->
  let y:=6*n+4-4*l+b in
  16*y>=21*z+18*E+244 \/ (8*y>=9*z+6*E+8-2*l /\ y mod 6=4-4*l).
Proof.
  intros Z L D A B K T.
  destruct T as [m Y Z' U | |m x Y Z' X|m j w V x Y Z' J H W C0 V0 X R]; try lia.
  pose proof (push R ltac:(lia) V0 ltac:(lia) ltac:(lia)). lia.
Qed.

Theorem route g z E c e b Y :
  has g z E -> 18<=E -> 1<=c -> 11<=e ->
  Flow z E c e b Y -> b mod 2=0 ->
  accepts (command c e g) b Y.
Proof.
  intros U L C0 D R B.
  destruct (starts U L) as [A [K T]].
  unfold command. rewrite <-T.
  destruct R as [n Y Z W| |n b Y Z X|n l z' E' b Y Z J F W H0 K0 M V].
  - replace (z mod 8) with 0 by lia. cbn [accepts Z.eqb]. eapply dpass; eassumption.
  - lia.
  - replace (z mod 8) with 2 by lia. change (mstep g<=b). unfold mstep. lia.
  - pose proof (two z E e b Y n l z' E' Z J D ltac:(lia) H0 K0 V) as R.
    destruct (Z.eq_dec l 0) as [->|N].
    + replace (z mod 8) with 4 by lia. cbn [accepts Z.eqb Pos.eqb]. unfold wstep,wdir. lia.
    + replace (z mod 8) with 6 by lia. cbn [accepts Z.eqb Pos.eqb]. unfold wstep,wdir. lia.
Qed.

Definition march x v l :=
  update (price x) (size (next x) (phase x)) (blocks (extra x v) l).
Lemma step x v l b E b' Y :
  1<=price x -> 11<=size (next x) (phase x) ->
  cover l b E -> 18<=E ->
  Flow (extra x v+b) E (price x) (size (next x) (phase x)) b' Y ->
  b' mod 2=0 -> 18<=Y ->
  cover (march x v l) b' Y.
Proof.
  intros C0 D B L F K U. destruct (choose (extra x v) _ _ _ B) as [g [I R]].
  eapply update_hold; [exact I| |auto|auto]. eapply route; eassumption.
Qed.
End WallRoute32.

Module WallTail32.
Import List.
Import Wall32 ListNotations.
Import WallGrid32.
Local Open Scope Z_scope.
Local Open Scope bool_scope.

(* On each residue class a possible new launch increases by 6r
   while its linear lower bound increases by at least 12r.
   The test needs only the finite part of the launch table. *)
Section Checks.
Variable f : Z -> Z.
Hypothesis far0 : forall y, 4892<=y -> f y=0.

Fixpoint ask (fuel:nat) (p r q:Z) :=
  if 4892 <=? p then true else
  match fuel with
  | O => false
  | S n => if 4*f p <? q then ask n (p+r) r (q+2*r) else false
  end.

Lemma ask_ok {fuel p r q} :
  ask fuel p r q=true -> 0<=r -> 0<q ->
  forall n, 0<=n -> 4*f (p+r*n)<q+2*(r*n).
Proof.
  revert p q.
  induction fuel; intros p q; cbn [ask]; destruct (4892 <=? p) eqn:P;
    try discriminate; intros A R Q n N.
  all: try (apply Z.leb_le in P; rewrite far0; nia).
  destruct (4*f p <? q) eqn:F; [|discriminate].
  destruct (Z.eq_dec n 0) as [->|G].
  - rewrite Z.mul_0_r,Z.add_0_r. apply Z.ltb_lt in F. lia.
  - specialize (IHfuel _ _ A R ltac:(lia) (n-1) ltac:(lia)).
    replace (p+r+r*(n-1)) with (p+r*n) in IHfuel by ring. lia.
Qed.

Definition first z :=
  3*z/4 + (if z mod 8 =? 4 then 1 else if z mod 8 =? 6 then -4 else 0).
Definition direct_check g :=
  let z := base g in
  (3200<=?3*z) &&
  if z mod 8 =? 2 then true else
  (2000<=?first z) &&
  ask 490 (first z) (6*stride g) (3*(height g + z/2 - 4)).

Lemma checked g z E :
  direct_check g=true -> has g z E -> 18<=E -> flat f z E.
Proof.
  intros C0 B L. destruct (starts B L) as [A [K T]].
  unfold direct_check in C0. apply andb_prop in C0 as [D R].
  apply Z.leb_le in D. split; [lia|]. intros y J.
  destruct (base g mod 8 =? 2) eqn:M.
  { apply Z.eqb_eq in M. unfold packet in J. lia. }
  apply andb_prop in R as [Y R]. apply Z.leb_le in Y.
  destruct B as (U & V & n & N & F & X).
  assert (H: y=first (base g)+6*stride g*n).
  { unfold first. destruct J as [[P Q]|[[P Q]|[P Q]]];
      rewrite <-T,P; cbn [Z.eqb Pos.eqb]; lia. }
  pose proof (Z.mul_nonneg_nonneg _ _ U N).
  pose proof (ask_ok R ltac:(lia) ltac:(unfold height;lia) _ N).
  rewrite H. lia.
Qed.

Definition boost g := 2*((5*base g+30+4*height g+7)/8).
Definition one g :=
  direct_check g &&
  if base g mod 8 =? 2 then forallb direct_check (quartet 0 (point (boost g)))
  else true.
Definition finish x v l := forallb one (blocks (extra x v) l).

Lemma last x v l b E :
  finish x v l=true -> cover l b E -> 18<=E -> terminal f (extra x v+b) E.
Proof.
  intros C0 B L. destruct (choose (extra x v) _ _ _ B) as [g [I G]].
  unfold finish in C0. rewrite forallb_forall in C0.
  specialize (C0 _ I). unfold one in C0. apply andb_prop in C0 as [U V].
  split; [eapply checked; eassumption|].
  intros M z' E' Z R P. destruct (starts G L) as [A [K T]].
  rewrite <-T,M in V. cbn [Z.eqb Pos.eqb] in V.
  assert (W:inside (point (boost g)) z' E').
  { apply point_in; unfold boost; lia. }
  destruct (pick 0 _ _ _ W) as [s [J Q]]. rewrite Z.add_0_l in Q.
  rewrite forallb_forall in V. eapply checked; [apply V; exact J|exact Q|exact P].
Qed.

Lemma high z E : 6550<=z -> 18<=E -> flat f z E.
Proof.
  intros Z L. split; [lia|]. intros y P. unfold packet in P.
  rewrite far0; lia.
Qed.

Lemma high_end z E : 6550<=z -> 18<=E -> terminal f z E.
Proof.
  intros Z L. split; [apply high; lia|]. intros. apply high; lia.
Qed.
End Checks.
End WallTail32.

Module WallCheck32.
Import List.
Import Wall32 ListNotations.
Import WallGrid32.
Import WallBag32.
Import WallRoute32 WallTail32.
Local Open Scope Z_scope.
Local Open Scope bool_scope.

Definition on (f:Z->Z) x (v:Z) := point (Z.max (2*((x+3)/4)) (2*(f x/2+1))).
Definition permit x :=
  (94<=?x) && (if x mod 8 =? 6 then ((x=?94) || (150<=?x)) else true).
Definition strong h g := 6280<=?3*(h+base g).
Definition safe g := 1586<=?base g.
Fixpoint nodes (f:Z->Z) (fuel:nat) x v l :=
  match fuel with
  | O => false
  | S n =>
    permit x && forallb safe l &&
    if x mod 8 =? 6 then finish f x v l else
    forallb (strong (extra x v)) l &&
    nodes f n (next x) (phase x) (march x v l)
  end.

Definition Valid f x v l := exists n, nodes f n x v l=true.
Definition Boot (f:Z->Z) := forall x v, 2000<=x -> x<6540 ->
  allowed x v -> Valid f x v [on f x v].

Lemma general x v : 94<=x -> allowed x v ->
  0<=v /\ x/2-2<=extra x v /\ 1<=price x /\
  allowed (next x) (phase x) /\ 3*x-18<=4*next x<=3*x+16.
Proof.
  intros X A. unfold allowed,extra,next,phase,price in *.
  split; [lia|]. split.
  - destruct (x mod 8 =? 6),(x mod 8 =? 0),(x mod 8 =? 2); lia.
  - split; [destruct (x mod 4 =? 2); lia|].
    destruct (x mod 8 =? 0) eqn:R; destruct (x mod 8 =? 4) eqn:Q;
      try apply Z.eqb_eq in R; try apply Z.eqb_eq in Q; lia.
Qed.

Lemma dim x : 94<=x -> 11<=size (next x) (phase x).
Proof.
  unfold size,phase.
  assert (N:3*x-21<=4*next x).
  { unfold next. destruct (x mod 8 =? 0),(x mod 8 =? 4); lia. }
  destruct (x mod 8 =? 4),(next x mod 8 =? 2),(next x mod 8 =? 6); lia.
Qed.

Lemma front_check (f:Z->Z) x v l : Valid f x v l -> allowed x v ->
  legal x /\ (forall b E, cover l b E -> 1586<=b).
Proof.
  intros [[|n] T] A; [discriminate|]. cbn [nodes] in T.
  apply andb_prop in T as [U _]. apply andb_prop in U as [P R].
  unfold permit in P. apply andb_prop in P as [I J]. apply Z.leb_le in I.
  split.
  - unfold legal,allowed in *. split; [lia|]. split; [tauto|].
    intro M. rewrite M in J. cbn [Z.eqb Pos.eqb] in J.
    apply Bool.orb_true_iff in J. rewrite Z.eqb_eq,Z.leb_le in J. exact J.
  - intros b E (g & G & D & _ & t & T & B & _).
    rewrite forallb_forall in R. specialize (R _ G). apply Z.leb_le in R. nia.
Qed.

Lemma forward {f x v l} :
  Valid f x v l -> onward x ->
  Valid f (next x) (phase x) (march x v l) /\
  (forall b E, cover l b E -> 6280<=3*(extra x v+b)).
Proof.
  intros [[|n] T] A; [discriminate|]. cbn [nodes] in T.
  apply andb_prop in T as [_ U]. apply Z.eqb_neq in A. rewrite A in U.
  apply andb_prop in U as [R V]. split; [exists n; exact V|].
  intros b E (g & G & D & _ & t & N & B & _).
  rewrite forallb_forall in R. specialize (R _ G).
  unfold strong in R. apply Z.leb_le in R. nia.
Qed.

Lemma stop f x v l : Valid f x v l -> x mod 8=6 -> finish f x v l=true.
Proof.
  intros [[|n] T] A; [discriminate|]. cbn [nodes] in T.
  apply andb_prop in T as [_ U]. rewrite A in U. exact U.
Qed.

End WallCheck32.

Module WallTree32.
Import Wall32.
Local Open Scope Z_scope.

Lemma unbare {d g c e h p t} :
  C d g c >> C e h p >> t=bare ->
  d=3 /\ g=5 /\ c=1 /\ e=3 /\ h=5 /\ p=1 /\ t=bare.
Proof.
  intro E. unfold bare in E. rewrite const_unfold,const_unfold in E. unfold bot at 1 2 in E.
  injection E as -> -> -> -> -> -> ->. repeat split.
Qed.
Lemma uncold i a : i >> a = blank_ink -> i=cold /\ a=blank_ink.
Proof. intro K. unfold blank_ink in K. rewrite const_unfold in K. injection K as -> ->. split; reflexivity. Qed.
Lemma un2 {i j a} : i >> j >> a = blank_ink ->
  i=cold /\ j=cold /\ a=blank_ink.
Proof. intros X. destruct (uncold _ _ X) as [-> K]. now apply uncold in K. Qed.

Section Logic.
Variable P : Plan.

Ltac ar := unfold extra, price, size, next, phase, onward in *;
  repeat match goal with
  | |- context[Z.eqb ?x ?y] => destruct (Z.eqb_spec x y)
  end; lia.
Lemma fresh x v r t a b : Sweep x v r t a b ->
  Mark P x v -> r=bare -> a=blank_ink -> Built P x v t b.
Proof.
  induction 1; intros X R A; destruct (unbare R)
    as (-> & -> & -> & -> & -> & -> & ->).
  - destruct (un2 A) as (-> & -> & ->).
    assert (Z:onward x) by ar.
    assert (Y:next x=6*n) by ar.
    assert (V:phase x=0) by ar.
    replace (4*n+1+v) with (size x v) at 1 by ar.
    replace (4*n+1+v) with (extra x v+price x) by ar.
    replace 3 with (price x) by ar.
    apply finished, fresh_node; [exact X|exact Z|].
    rewrite Y,V. apply IHTravel.
    + rewrite <-Y,<-V. exact (follow P x v X Z).
    + symmetry; apply const_unfold.
    + symmetry; apply const_unfold.
  - destruct (un2 A) as (-> & -> & ->).
    replace (4*n+1+1+v+3) with (size x v) by ar.
    replace (4*n+1+1+v+5+6*n+4) with (extra x v+price x) by ar.
    replace (C (size x v) (extra x v+price x) 1) with
      (C (size x v) (extra x v+price x) (price x))
      by (f_equal; ar).
    apply finished, fresh_leaf; [exact X|lia].
  - lia.
  - destruct (un2 A) as (-> & -> & ->).
    assert (Z:onward x) by ar.
    assert (Y:next x=6*n+4-4*l) by ar.
    assert (V:phase x=2) by ar.
    replace (4*n+2+1+v+2*l) with (size x v) by ar.
    replace (4*n+1+v+6*l) with (extra x v+price x) by ar.
    replace (3-2*l) with (price x) by ar.
    apply finished, fresh_node; [exact X|exact Z|].
    rewrite Y,V. apply IHTravel.
    + rewrite <-Y,<-V. exact (follow P x v X Z).
    + symmetry; apply const_unfold.
    + symmetry; apply const_unfold.
Qed.

End Logic.
End WallTree32.

Module WallHold32.
Import Wall32 WallTree32.
Local Open Scope Z_scope.

Inductive Hit (z c e:Z) : Z -> Z -> Z -> Prop :=
| dport n w : z=8*n -> 0<=w -> Hit z c e (6*n) 0 (4*n+c+w-e)
| rport n l w : z=8*n+4+2*l -> 0<=l<=1 -> e=3 -> 0<=w ->
    Hit z c e (6*n+4-4*l) 2 (4*n+c+w+6*l-(e-2*l)).

Lemma hit_flow {z c e y v g} E :
  Hit z c e y v g -> Flow z E c e y (minnext (E+g)).
Proof.
  intro F. pose proof (minnext_spec (E+g)). destruct F.
  - apply direct; lia.
  - apply wrap; lia.
Qed.
Lemma hit_packet {z y v g} :
  Hit z 1 3 y v g -> 24<=z ->
  packet z y /\ allowed y v /\ y mod 2=0 /\ z/2-4<=g /\ 4*y<=3*z+4.
Proof. unfold packet,allowed. destruct 1; lia. Qed.

Section Logic.
Variable P : Plan.
Definition Pass x g c t a E := exists R,
  Tree P R c t a /\ Ready R (x+g-c) E.
Definition Kept E u b :=
  match u,b with
  | C d g c >> t, i >> a =>
      i=older /\ 11<=d /\ -1<=c /\
      Tree P (after E (g-c)) c t a
  end.

Lemma reused E k d g c t a h p :
  k=minnext (E+(g-c)) -> 11<=d -> -1<=c ->
  Tree P (after k (h-p)) p t a ->
  Tree P (after E (g-c)) c (C d h p >> t) (older >> a).
Proof.
  intros -> D C0 F.
  eapply node; [discriminate|now intros| |exact F].
  intros z V b Y [R [Z [_ L]]] T K B U.
  unfold after in *. split; [exact I|].
  pose proof (push T Z L C0 ltac:(lia)).
  pose proof (minnext_le (E+(g-c)) b B ltac:(lia)). lia.
Qed.

Lemma born z E g c y v u b :
  terminal (H P) z E -> 24<=z -> 18<=E ->
  Hit z 1 3 y v (g-c) -> -1<=c ->
  Sweep y v bare u blank_ink b ->
  Tree P (after E (g-c)) c u b.
Proof.
  intros [[G L] _] Z E0 W C0 S.
  destruct (hit_packet W Z) as (B & A & Y & D & U).
  destruct (L _ B) as [X I0]. pose proof (start P _ _ X A) as M.
  destruct (fresh P _ _ _ _ _ _ S M eq_refl eq_refl) as [t a F].
  pose proof (fact1 P _ _ M) as [N _].
  eapply node; [discriminate| | |exact F].
  - intros z' V [R _]. cbn [fictitious]. unfold after in R. lia.
  - intros z' V b' Y' [R [Z' [_ E']]] T K B' U'.
    unfold after in R. pose proof (push T Z' E' C0 ltac:(lia)).
    assert (J:Front P y v b' Y') by (apply launch; [assumption|assumption|lia..]).
    split; [cbn [enter]; pose proof (actual P _ _ _ _ J); lia|].
    replace (b'+(extra y v+price y)-price y-extra y v) with b' by lia.
    exact J.
Qed.

Lemma hold_M z E c e h p t j a w n :
  (exists R, Tree P R c (C e h p >> t) (j >> a) /\ Ready R z E) ->
  e mod 2=1 -> h mod 2=1 -> p mod 2=1 -> -1<=c ->
  0<=w -> z=8*n+2 ->
  Tree P (after E (4*n+1+c+w+h+6*n+4-p)) p t a.
Proof.
  intros [R [F K]] D H0 P0 C0 V A.
  inversion F as [R0 L|R0 c0 e0 h0 p0 t0 j0 a0 Q N U G J]; subst.
  - match goal with M : bare = _ |- _ =>
      symmetry in M; unfold bare in M; rewrite const_unfold in M;
      unfold bot at 1 in M; injection M as -> -> -> -> end.
    match goal with M : blank_ink = _ |- _ =>
      symmetry in M; destruct (uncold _ _ M) as [-> ->] end.
    destruct (L _ _ K) as [[I0 B] Y].
    destruct K as [_ [Oz [_ W]]].
    apply leaf. intros z' E' [R' [Z' [O' W']]]. unfold after in R'.
    split; [apply Y; lia|].
    intros _ z'' E'' O'' U W''. apply Y; lia.
  - eapply weak; [exact J|].
    intros z' E' [R' [Z' [O' V']]]. unfold after in R'.
    destruct K as [I0 [Az [Oz W]]].
    assert (K:Ready R (8*n+2) E) by (unfold Ready; tauto).
    set (b:=z'-h+p). assert (L:Flow (8*n+2) E c e b E').
    { apply (absorb _ _ _ _ n); unfold b; lia. }
    destruct (G _ _ _ _ K L ltac:(unfold b; lia) ltac:(unfold b; lia) V') as [_ Y].
    replace (b+h-p) with z' in Y by (unfold b; lia). unfold Ready; auto.
Qed.

Lemma hold_W z E c e h p t j a w n l :
  (exists R, Tree P R c (C e h p >> t) (j >> a) /\ Ready R z E) ->
  3<e -> 0<=w -> z=8*n+4+2*l -> 0<=l<=1 ->
  let y:=6*n+4-4*l in
  Tree P (after E (4*n+2+c+w+6*l-(1-2*l))) (1-2*l)
     (C (e-2) (h+6*n+4-4*l) p >> t) (wait_tag j y >> a).
Proof.
  intros [R [F K]] D V A B y.
  assert (Z:24<=z) by exact (proj1 (proj2 K)).
  inversion F as [R0 L|R0 c0 e0 h0 p0 t0 j0 a0 Q N U G J]; subst.
  - match goal with M : bare = _ |- _ =>
      apply (f_equal dim) in M; change (3=e) in M; lia end.
  - eapply node; [destruct j; cbn [wait_tag]; congruence| | |exact J].
    + intros z' E' [_ [Z' _]]. specialize (U _ _ K).
      destruct j; cbn [wait_tag fictitious] in *; unfold y in *; first [easy|lia].
    + intros z' E' b Y [R' [Z' [_ W']]] T K' B' V'.
      unfold after in R'.
      assert (L:Flow (8*n+4+2*l) E c e (6*n+4-4*l+b) Y).
      { apply (pause _ _ _ _ n l z' E' b Y); [reflexivity|lia..|exact T]. }
      destruct (G _ _ _ _ K L ltac:(lia) ltac:(lia) V') as [U' Y'].
      split.
      * destruct j; cbn [wait_tag enter] in *; unfold y in *; first [easy|lia].
      * replace (b+(h+6*n+4-4*l)-p) with (6*n+4-4*l+b+h-p) by lia.
        assumption.
Qed.

Lemma scanned {x v r t a b} :
  Sweep x v r t a b -> 24<=x+gap r /\ (x+gap r) mod 2=0.
Proof. destruct 1; cbn [gap]; lia. Qed.

Lemma hold_hit z E c e h p t j a y v g' c' u b :
  (exists R, Tree P R c (C e h p >> t) (j >> a) /\ Ready R z E) ->
  Hit z c e y v (g'-c') -> -1<=c' ->
  Sweep y v (C e h p >> t) u (j >> a) b ->
  (forall L, j<>cold -> Pass y h p t a L -> Kept L u b) ->
  Tree P (after E (g'-c')) c' u b.
Proof.
  intros [R [F K]] A C0 S IH.
  assert (Z:24<=z) by exact (proj1 (proj2 K)).
  inversion F as [R0 L|R0 c0 e0 h0 p0 t0 j0 a0 Q N U G J]; subst.
  - match goal with M : bare = _ |- _ =>
      symmetry in M; unfold bare in M; rewrite const_unfold in M;
      unfold bot at 1 in M; injection M as -> -> -> -> end.
    match goal with M : blank_ink = _ |- _ =>
      symmetry in M; destruct (uncold _ _ M) as [-> ->] end.
    eapply born; [exact (L _ _ K)|exact Z|exact (proj2 (proj2 (proj2 K)))|
      exact A|exact C0|].
    change (Sweep y v (bot >> const bot) u (cold >> const cold) b) in S.
    now rewrite <-const_unfold,<-const_unfold in S.
  - pose proof (hit_flow E A) as B0.
    set (k:=minnext (E+(g'-c'))).
    assert (Y: y mod 2=0 /\ 18<=y) by (destruct A; lia).
    assert (W:18<=k) by exact (proj1 (minnext_spec _)).
    destruct (G _ _ _ _ K B0 (proj1 Y) (proj2 Y) W) as [_ J0].
    assert (T:Pass y h p t a k).
    { exists Q; split; [exact J|]. pose proof (scanned S).
      cbn [gap] in *. unfold Ready; split; [exact J0|].
      replace (y+h-p) with (y+(h-p)) by lia. tauto. }
    specialize (IH k N T). destruct u as [[d0 g0 c0] r]. destruct b as [i l].
    cbn [Kept] in IH. destruct IH as [-> [D0 [_ F0]]].
    eapply reused; [reflexivity|exact D0|exact C0|exact F0].
Qed.

Definition hot x r a E := match r,a with
 | C d g c >> t, i >> l => i<>cold /\ Pass x g c t l E
 end.
Lemma hold x v r t a b : Sweep x v r t a b -> Fin r -> 0<=v ->
  forall E, hot x r a E -> Kept E t b.
Proof.
  induction 1; intros F V E; destruct a as [j a0] || idtac;
    cbn [hot Kept]; intros [N T];
    destruct (tail_fin _ _ _ _ F) as (_ & K & _ & _ & _ & Y);
    destruct (tail_fin _ _ _ _ Y) as (D & B & O & A & X & _);
    destruct i; try contradiction; cbn [touch];
    repeat apply conj; try reflexivity; try lia.
  all: try (eapply hold_M; [exact T|lia..]).
  all: try (eapply hold_W; [exact T|lia..]).
  all: eapply hold_hit; [exact T| |lia|eassumption|].
  all: first [eapply dport; [lia|lia] | eapply rport; [lia..] |
      intros L I0 P0; eapply IHTravel; [exact Y|lia|split; eassumption]].
Qed.

End Logic.
End WallHold32.

Module WallLive32.
Import Wall32 WallTree32 WallHold32.
Local Open Scope Z_scope.

Lemma actual_fin {x r a} : LiveM x r a -> x mod 2=0 /\ Fin r.
Proof.
  induction 1; [|split; [lia|]..].
  - split; [destruct r as [[d g c] t]; cbn [drive]; lia|].
    apply past_fin; eapply past_unmarked; eassumption.
  - destruct IHLiveM as [_ K]; apply tail_fin in K; tauto.
  - destruct IHLiveM as [_ K]; apply tail_fin in K; tauto.
Qed.

Section Logic.
Variable P : Plan.

Definition top r a := match r,a with
 | C d g c >> t, i >> b => i=older /\ Tree P (after 18 (g-c)) c t b
 end.
Lemma init : top start44 (older >> blank_ink).
Proof.
  split; [reflexivity|]. apply leaf.
  intros z E [A [Z [Q V]]]. unfold after in A.
  assert (B:forall t L, z<=t -> 18<=L -> flat (H P) t L).
  { intros t L T I. split; [lia|]. intros y R. unfold packet in R.
    rewrite (far P y ltac:(lia)). lia. }
  split; [apply B; lia|]. intros. apply B; lia.
Qed.
Lemma top_hot r a : PastM r a -> top r a -> hot P (drive r) r a 18.
Proof.
  intros B. pose proof (past_unmarked _ _ B) as W.
  destruct r as [[d g c] t]. destruct a as [i u].
  cbn [top drive hot]. intros [-> T]. split; [discriminate|].
  destruct (past_safe _ W) as [D _]. cbn [dim] in D.
  pose proof (root_guard _ _ _ _ W).
  pose proof (tail_fin _ _ _ _ (past_fin _ W)).
  eexists; split; [exact T|]. unfold Ready,after; lia.
Qed.
Lemma top_ok r a : PastM r a -> top r a.
Proof.
  induction 1; [apply init|]. pose proof (top_hot _ _ H0 IHPastM) as K.
  pose proof (hold P _ _ _ _ _ _ H1 (past_fin _ (past_unmarked _ _ H0)) ltac:(lia) _ K) as L.
  destruct t as [[d g c] t]. destruct b as [j b]. cbn [Kept top] in *. tauto.
Qed.

Definition View x r a :=
  (r=bare /\ a=blank_ink /\ exists v, Mark P x v) \/
  (24<=x+gap r -> (x+gap r) mod 2=0 -> exists E, hot P x r a E).

Definition Port i z c e h p t j a :=
  gates i j z e /\ forall y v g, Hit z c e y v g ->
      View y (C e h p >> t) (j >> a).

Ltac ar := unfold next, phase, onward in *;
  repeat match goal with
  | |- context[Z.eqb ?x ?y] => destruct (Z.eqb_spec x y)
  end; lia.
Lemma cold_port {x v} : Mark P x v ->
  Port cold (x+5-1) 1 3 5 1 bare cold blank_ink.
Proof.
  intro M. assert (R:onward x -> forall y v g, Hit (x+5-1) 1 3 y v g -> Mark P y v).
  { intros A y w g T. pose proof (follow P x v M A) as F.
    destruct T.
    - replace (6*n) with (next x) by ar. replace 0 with (phase x) by ar. exact F.
    - replace (6*n+4-4*l) with (next x) by ar. replace 2 with (phase x) by ar. exact F. }
  split.
  - unfold gates. repeat apply conj.
    + intros n Z. split; [|congruence]. apply (proj1 (good P _ _ (R ltac:(unfold onward; lia)
        _ _ _ (dport _ _ _ n 0 Z ltac:(lia))))).
    + cbn [fictitious]. intros; split; [exact I|congruence].
    + intros; lia.
    + intros n l Z U V. split; [|congruence].
      apply (proj1 (good P _ _ (R ltac:(unfold onward; lia)
        _ _ _ (rport _ _ _ n l 0 Z U V ltac:(lia))))).
  - intros y w g T. left. split; [symmetry;apply const_unfold|]. split; [symmetry;apply const_unfold|].
    exists w. eapply R; [destruct T; unfold onward; lia|exact T].
Qed.

Lemma leaf_port i z E : 24<=z -> terminal (H P) z E ->
  Port i z 1 3 5 1 bare cold blank_ink.
Proof.
  intros Z [[A T] _].
  assert (L:forall y v g, Hit z 1 3 y v g -> 2000<=y /\ Mark P y v).
  { intros y v g K. destruct (hit_packet K Z) as (U & V & _).
    destruct (T _ U) as [D _]. split; [exact D|now apply start]. }
  split.
  - unfold gates. repeat apply conj.
    + intros n B. destruct (L _ _ _ (dport _ _ _ n 0 B ltac:(lia))) as [X M].
      split; [exact (proj1 (good P _ _ M))|auto].
    + intros; split; [exact I|auto].
    + intros; lia.
    + intros n l B U V. destruct (L _ _ _ (rport _ _ _ n l 0 B U V ltac:(lia))) as [X M].
      split; [exact (proj1 (good P _ _ M))|auto].
  - intros y v g K. left.
    split; [symmetry;apply const_unfold|]. split; [symmetry;apply const_unfold|].
    exists v. exact (proj2 (L _ _ _ K)).
Qed.

Lemma active_port {i z E c e h p t j a R} :
  Tree P R c (C e h p >> t) (j >> a) -> Ready R z E ->
  Port i z c e h p t j a.
Proof.
  intros F K. assert (Z:24<=z) by exact (proj1 (proj2 K)).
  inversion F as [R0 L|R0 c0 e0 h0 p0 t0 j0 a0 Q N U G J]; subst.
  - match goal with M : bare = _ |- _ =>
      symmetry in M; unfold bare in M; rewrite const_unfold in M;
      unfold bot at 1 in M; injection M as -> -> -> -> end.
    match goal with M : blank_ink = _ |- _ =>
      symmetry in M; destruct (uncold _ _ M) as [-> ->] end.
    eapply leaf_port; [exact Z|eauto].
  - assert (A:forall y v g, Hit z c e y v g ->
        enter i j y /\ View y (C e h p >> t) (j >> a)).
    { intros y v g T. pose proof (hit_flow E T) as W.
      pose proof (proj1 (minnext_spec (E+g))) as B.
      destruct (G _ _ _ _ K W ltac:(destruct T;lia) ltac:(destruct T;lia) B) as [D D'].
      split; [destruct j; easy|]. right. cbn [gap hot].
      intros X Y. replace (y+(h-p)) with (y+h-p) in * by lia.
      exists (minnext (E+g)). split; [auto|]. exists Q; split; [auto|].
      unfold Ready. auto. }
    split; [|intros; eapply (proj2 (A _ _ _ H0))].
    unfold gates. repeat apply conj.
    + intros n B. exact (proj1 (A _ _ _ (dport _ _ _ n 0 B ltac:(lia)))).
    + intros; split; [exact (U _ _ K)|congruence].
    + intros; exact (U _ _ K).
    + intros n l B M V. exact (proj1 (A _ _ _ (rport _ _ _ n l 0 B M V ltac:(lia)))).
Qed.

Lemma port {x d g c e h p t i j a} :
  View x (C d g c >> C e h p >> t) (i >> j >> a) ->
  24<=x+g-c -> (x+g-c) mod 2=0 ->
  Port i (x+g-c) c e h p t j a.
Proof.
  intros [[R [I0 [v J]]]|L] Z E.
  - destruct (unbare R) as (-> & -> & -> & -> & -> & -> & ->).
    destruct (un2 I0) as (-> & -> & ->). exact (cold_port J).
  - cbn [gap hot] in L.
    destruct (L ltac:(lia) ltac:(replace (x+(g-c)) with (x+g-c) by lia; exact E))
      as [V [_ [B [F K]]]].
    exact (active_port F K).
Qed.

Lemma watch {x r a} : LiveM x r a -> View x r a.
Proof.
  induction 1 as [r b K|x d g c t n i a L IH Z E|
     x d g c e h p t n l i a L IH Z E U V].
  - right. intros. exists 18. apply top_hot; [exact K|now apply top_ok].
  - destruct t as [[e h p] t]. destruct a as [j a].
    destruct (port IH Z ltac:(lia)) as [_ Y].
    exact (Y _ _ _ (dport _ _ _ n 0 E ltac:(lia))).
  - destruct a as [j a].
    destruct (port IH Z ltac:(lia)) as [_ Y].
    exact (Y _ _ _ (rport _ _ _ n l 0 E U V ltac:(lia))).
Qed.

Theorem holds : Marks32.wall.
Proof.
  intros x d g c e h p t i j a L K.
  destruct (actual_fin L) as [X F]. apply tail_fin in F.
  exact (proj1 (port (watch L) K ltac:(lia))).
Qed.

End Logic.
End WallLive32.

Module WallPlan32.
Import List.
Import Wall32 ListNotations.
Import WallGrid32.
Import WallBag32.
Import WallRoute32 WallTail32.
Import WallCheck32.
Local Open Scope Z_scope.

Section Build.
Variable f : Z -> Z.
Hypothesis far0 : forall y, 4892<=y -> f y=0.
Hypothesis boot : Boot f.

(* Beyond the window we do not propagate a finite cell.  Every
   nonterminal step itself yields a valid new launch, because the next
   input is beyond the support of f and the second is at least half. *)
Definition marks x v :=
  allowed x v /\ (6540<=x \/ exists l, Valid f x v l).
Definition front x v b E :=
  allowed x v /\ b mod 2=0 /\ 18<=E /\
  ((6540<=x /\ x<=2*b) \/ exists l, Valid f x v l /\ cover l b E).

Lemma start_ x v : 2000<=x -> allowed x v -> marks x v.
Proof.
  intros X A. split; [exact A|]. destruct (Z_le_gt_dec 6540 x).
  - now left.
  - right. eexists. eapply boot; eauto; lia.
Qed.
Lemma good_ x v : marks x v -> legal x /\ allowed x v.
Proof.
  intros [A P]. split; [|exact A]. destruct P as [X|[l J]].
  - unfold legal,allowed in *. lia.
  - exact (proj1 (front_check _ _ _ _ J A)).
Qed.
Lemma follow_ x v : marks x v -> onward x -> marks (next x) (phase x).
Proof.
  intros J O. destruct (good_ _ _ J) as [[X _] A].
  destruct (general _ _ X A) as (_ & _ & _ & K & B).
  destruct J as [_ [R|[l L]]].
  - apply start_; [lia|assumption].
  - split; [exact K|]. right. eexists. exact (proj1 (forward L O)).
Qed.

Lemma launch_ x v b E : 2000<=x -> allowed x v ->
    b mod 2=0 -> x<=2*b -> f x<b -> 18<=E -> front x v b E.
Proof.
  intros X A N B F L. split; [exact A|]. split; [exact N|].
  split; [exact L|]. destruct (Z_le_gt_dec 6540 x) as [G|G].
  - left. tauto.
  - right. exists [on f x v]. split; [apply boot; auto; lia|].
    exists (on f x v). split; [now left|]. unfold on. apply point_in; lia.
Qed.
Lemma actual_ x v b E : front x v b E -> 1586<=b.
Proof.
  intros [A [_ [_ [[X B]|(l & T & C0)]]]]; [lia|].
  exact (proj2 (front_check _ _ _ _ T A) _ _ C0).
Qed.
Lemma ghost_ x v b E : front x v b E -> onward x ->
    4000<=3*(extra x v+b) /\ (next x<2000 -> 6280<=3*(extra x v+b)).
Proof.
  intros [A [_ [_ [[X B]|(l & T & C0)]]]] O.
  - pose proof (general x v ltac:(lia) A). lia.
  - pose proof (proj2 (forward T O) _ _ C0). lia.
Qed.

Lemma transfer_ x v b E b' Y : front x v b E -> onward x ->
    Flow (extra x v+b) E (price x) (size (next x) (phase x)) b' Y ->
    b' mod 2=0 -> 18<=b' -> 18<=Y -> front (next x) (phase x) b' Y.
Proof.
  intros [A [_ [U R]]] O W N P L.
  assert (S:94<=x).
  { destruct R as [[X B]|(l & T & C0)]; [lia|].
    exact (proj1 (proj1 (front_check _ _ _ _ T A))). }
  destruct (general _ _ S A) as (_ & D & F & K & B).
  pose proof (dim x S) as E0.
  destruct R as [[X X0]|(l & T & C0)].
  - pose proof (push W ltac:(lia) U ltac:(lia) ltac:(lia)).
    apply launch_; try assumption; [lia|lia|]. rewrite far0; lia.
  - split; [exact K|]. split; [exact N|]. split; [exact L|].
    right. exists (march x v l). split.
    + exact (proj1 (forward T O)).
    + eapply step; eassumption.
Qed.
Lemma endmark_ x v b E : front x v b E -> x mod 8=6 ->
    terminal f (extra x v+b) E.
Proof.
  intros [A [_ [U [[X B]|(l & T & C0)]]]] M.
  - eapply high_end; [exact far0| |exact U].
    unfold extra. rewrite M. cbn [Z.eqb Pos.eqb]. unfold allowed in A. lia.
  - eapply last; [exact far0|eapply stop; eassumption|exact C0|exact U].
Qed.

Definition plan : Plan := Build_Plan f marks front far0
  start_ good_ follow_ launch_ actual_ ghost_ transfer_ endmark_.
End Build.
End WallPlan32.

Module WallTable32.
Import List.
Import Wall32 ListNotations.
Import WallGrid32.
Import WallBag32.
Import WallRoute32 WallTail32.
Import WallCheck32.
Local Open Scope Z_scope.
Local Open Scope bool_scope.

(* Propagate the required second input to its predecessors.  Choosing
   a threshold by bisection is only a heuristic: [boot] checks it on
   every launch, for both allowed phases. *)
Module M := FMapPositive.PositiveMap.
Definition read (a:M.t Z) x :=
  match M.find (Z.to_pos x) a with None=>0 | Some q=>q end.
Definition can a x y :=
  let l:=[point (Z.max (2*((x+3)/4)) (2*y+2))] in
  nodes (read a) 18 x 2 l &&
  (negb (x mod 6 =? 0) || nodes (read a) 18 x 0 l).
Fixpoint seek (ok:Z->bool) n lo hi :=
  match n with
  | O => hi
  | S k => if hi <=? lo+1 then hi else
      let m:=(lo+hi)/2 in
      if ok m then seek ok k lo m else seek ok k m hi
  end.
Definition update a t x :=
  let lo:=read a x / 2 in
  if can a x lo then t
  else M.add (Z.to_pos x) (2*seek (can a x) 14 lo 5000) t.
Definition improve a :=
  fold_left (fun t i=>let x:=2002+6*Z.of_nat i in
    update a (update a t x) (x+2)) (seq 0 482) a.
Definition table := Eval native_compute in Nat.iter 8 improve (M.empty Z).

Definition f x := if 4892 <=? x then 0 else read table x.
Lemma far0 x : 4892<=x -> f x=0.
Proof. intros P. unfold f. apply Z.leb_le in P. rewrite P. reflexivity. Qed.

Definition run x v := nodes f 18 x v [on f x v].
Definition row x := run x 2 && run (x+2) 0 && run (x+2) 2.
Fixpoint batch (n:nat) x :=
  match n with
  | O => true
  | S i => if row x then batch i (x+6) else false
  end.
End WallTable32.

Module WallClose32.
Import List.
Import Wall32 ListNotations.
Import WallGrid32.
Import WallBag32.
Import WallRoute32 WallTail32.
Import WallCheck32.
Import WallTable32.
Local Open Scope Z_scope.

Local Opaque f.

Lemma covered n k : batch n k=true -> k mod 6=4 ->
  forall x v, k-2<=x<k+6*Z.of_nat n-2 -> allowed x v ->
  Valid f x v [on f x v].
Proof.
  revert k. induction n as [|n IH]; intros k T R x v L A; [lia|].
  cbn [batch] in T. destruct (row k) eqn:Y; [|discriminate].
  destruct (Z_lt_ge_dec x (k+4)) as [B|B].
  - unfold row in Y. apply andb_prop in Y as [P D].
    apply andb_prop in P as [U V].
    assert (J: (x=k /\ v=2) \/ (x=k+2 /\ v=0) \/ (x=k+2 /\ v=2)).
    { unfold allowed in A. lia. }
    destruct J as [[-> ->]|[[-> ->]|[-> ->]]]; exists 18%nat; [exact U|exact V|exact D].
  - eapply IH; [exact T|lia|lia|exact A].
Qed.

Lemma launches : batch 757 2002=true.
Proof. Helper.native_check_eq. Qed.
Lemma boot : Boot f.
Proof.
  intros x v L B A. eapply covered; [exact launches|reflexivity|lia|exact A].
Qed.

Theorem wall : Marks32.wall.
Proof. exact (WallLive32.holds (WallPlan32.plan f far0 boot)). Qed.

End WallClose32.
End WallProof32.
