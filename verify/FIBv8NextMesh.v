(* #32. Analytic sign conditions and finite mesh checker. *)
From Coq Require QArith ZArith Qabs List Lqa Lia Uint63.
From BusyCoq Require Helper.
From BusyCoq Require Import FIBv8Scan FIBv8Root FIBv8Middle FIBv8Large FIBv8NextScan.

Module MeshDefs32.
(* Interface of the uniform first-launch bound.  J is a parameter so the
   checker itself does not depend on the operational model of #32. *)
Import QArith ZArith.
Import Series27 Transfer27 Cone27 D27 MidDefs27.
Local Open Scope Q_scope.
Local Notation c := constant.
Local Open Scope fps_scope.
Definition mask (J:ser) (k:nat) :=
  match k with
  | O => c (635#16) - c (651#16)*a - ER 0
  | 1%nat => ER 0 - c (47#100)
  | 2%nat => -ER 1 - one
  | 3%nat => c (25#8)*diff a - a
  | 4%nat => a - c (3#10)
  | _ => c (1176#16)*diff a - c (637#16)*a
         - diff a*J - L*EM + c 60*L - L*ER 0
  end.
Definition factor (k:nat) : Q :=
  match k with
  | O => 1#3 | 1%nat => 4#3 | 2%nat => 5#9 | 3%nat => 5#7
  | 4%nat => 1#4 | _ => 1#25
  end.
Definition source J k := c (factor k)*dx (test*mask J k)*Qinv 6.
Local Close Scope fps_scope.

Definition val t h (w A:ser) (i:nat) :=
  t*A i - mul Cases27.V A i - h*(qn i*A i + mul w A i).
Definition early := exists A, pos A /\
  forall i, val (1542#10000) 0 (W 0) A i <= Qinv 0 i.
Definition late J := forall k, (k<6)%nat ->
  forall t h, (154#1000)<=t -> 0<=h<=1#5000 ->
  exists A, forall i, source J k i <= val t h (W 6) A i.
Definition row J u := exists f, (2<f)%nat /\
  (forall j, (j<f)%nat -> 0<=power u j) /\
  (forall k j, (k<6)%nat -> (f<=S j)%nat ->
     mul (mul test (power u)) (mask J k) j<=0).
Definition upper J := forall u, (5000<=u)%nat -> row J u.
End MeshDefs32.

Module MeshSpec32.
Import QArith Qabs ZArith List.
Import Series27 MidDefs27 MeshDefs32.
Local Open Scope Q_scope.
Definition close (zs:list Z) (f:ser) := forall j, (j<200)%nat ->
  Qabs (inject_Z (nth j zs 0%Z) - 1000000000*f j)<=1.
Definition table J (zs:nat -> list Z) := forall k, (k<6)%nat ->
  close (zs k) (source J k).
Definition tails J := forall k i, (k<6)%nat -> (200<=i)%nat ->
  source J k i <= -(15#10000).
Definition short (A:ser) :=
  (forall i, Qabs (A i)<=40) /\
  (forall i, (62<=i)%nat -> A i==0) /\
  mul (W 6) A 199%nat <= 4001#1000.
Definition far := forall A t h i, short A -> 0<=h<=1#5000 ->
  (200<=i)%nat -> -(1#1000)<=val t h (W 6) A i.
End MeshSpec32.

Module MeshInterp32.
(* Quadratic interpolation on a triangle. An edge inequality is affine
   in either endpoint separately, including the witness component. *)
Import QArith Lqa Lia.
Import Series27 D27 Cone27 MidDefs27 MeshDefs32.
Local Open Scope Q_scope.
Record point := site { atT:Q; atH:Q; vec:ser }.
Definition residual (f:ser) p q i :=
  val (atT p) (atH p) (W 6) (vec q) i - f i.
Definition edge f p q := forall i, 0<=residual f p q i + residual f q p i.
Definition answers (f:ser) (t h:Q) :=
  exists A, forall i, f i<=val t h (W 6) A i.

Definition triple x y z (A B C:ser) :=
  add (add (scale x A) (scale y B)) (scale z C).
Definition blend x y z p q r :=
  site (x*atT p+y*atT q+z*atT r) (x*atH p+y*atH q+z*atH r)
       (triple x y z (vec p) (vec q) (vec r)).
Lemma tri_mul x y z A B C D j :
  mul D (triple x y z A B C) j==x*mul D A j+y*mul D B j+z*mul D C j.
Proof.
  unfold triple. rewrite (comm D _ j),(dist_r _ _ _ j).
  change (mul (add (scale x A) (scale y B)) D j + mul (scale z C) D j ==
    x*mul D A j+y*mul D B j+z*mul D C j).
  rewrite (dist_r _ _ _ j). unfold add. rewrite !(scaled j).
  unfold scale. rewrite (comm D A j),(comm D B j),(comm D C j). reflexivity.
Qed.
Lemma sym f p q : edge f p q -> edge f q p.
Proof. intros E i. rewrite Qplus_comm. exact (E i). Qed.
Lemma join f p q r s x y z :
  0<=x -> 0<=y -> 0<=z -> x+y+z==1 ->
  edge f p s -> edge f q s -> edge f r s ->
  edge f (blend x y z p q r) s.
Proof.
  intros X Y Z U P Q0 R i.
  assert (E:residual f (blend x y z p q r) s i + residual f s (blend x y z p q r) i ==
    x*(residual f p s i+residual f s p i)+
    y*(residual f q s i+residual f s q i)+
    z*(residual f r s i+residual f s r i)).
  { unfold residual,val. cbn [blend atT atH vec].
    rewrite !tri_mul. unfold triple,add,scale.
    match goal with |- ?lhs == ?rhs =>
      transitivity (lhs + (1-(x+y+z))*(mul Cases27.V (vec s) i+2*f i))
    end; [rewrite U|]; ring. }
  rewrite E. apply qplus; [apply qplus|]; apply Qmult_le_0_compat; auto.
Qed.

Lemma triangle f p q r t h x y z :
  0<=x -> 0<=y -> 0<=z -> x+y+z==1 ->
  edge f p p -> edge f q q -> edge f r r ->
  edge f p q -> edge f p r -> edge f q r ->
  t==x*atT p+y*atT q+z*atT r ->
  h==x*atH p+y*atH q+z*atH r ->
  answers f t h.
Proof.
  intros X Y Z U P Q0 R PQ PR QR T H0.
  set (m:=blend x y z p q r).
  assert (M:edge f m m).
  { apply join; try assumption.
    all: apply sym,join; try assumption; apply sym; assumption. }
  exists (vec m). intro i. specialize (M i). unfold residual in M.
  change (t==atT m) in T. change (h==atH m) in H0.
  unfold val in *. rewrite T,H0. lra.
Qed.

Lemma unit {a b x} : a<=x<=b -> exists u, 0<=u<=1 /\ x==a+(b-a)*u.
Proof.
  intros [A B]. destruct (Qlt_le_dec a b) as [K|K].
  - exists ((x-a)/(b-a)). split; [split|field;lra].
    + apply Qle_shift_div_l; lra.
    + apply Qle_shift_div_r; lra.
  - exists 0. split; [split|]; lra.
Qed.
Definition covers f a b c d := forall t h, a<=t<=b -> c<=h<=d -> answers f t h.

Lemma rectangle f a b c d A B C D :
  let p:=site a c A in let q:=site b c B in
  let r:=site a d C in let s:=site b d D in
  edge f p p -> edge f q q -> edge f r r -> edge f s s ->
  edge f p q -> edge f p r -> edge f q s -> edge f r s ->
  (edge f p s \/ edge f q r) ->
  covers f a b c d.
Proof.
  intros p q r s P Q0 R S0 PQ PR QS RS Diag t h T H0.
  destruct (unit T) as (x & [X1 X2] & E).
  destruct (unit H0) as (y & [Y1 Y2] & F).
  destruct Diag as [PS|QR].
  - destruct (Qlt_le_dec x y).
    + apply (triangle f p r s t h (1-y) (y-x) x); try assumption; try lra.
      all: cbn [p r s atT atH]; first [rewrite E; ring|rewrite F; ring].
    + apply (triangle f p q s t h (1-x) (x-y) y); try assumption; try lra.
      all: cbn [p q s atT atH]; first [rewrite E; ring|rewrite F; ring].
  - destruct (Qlt_le_dec (x+y) 1).
    + apply (triangle f p q r t h (1-x-y) x y); try assumption; try lra.
      all: cbn [p q r atT atH]; first [rewrite E; ring|rewrite F; ring].
    + apply (triangle f q r s t h (1-y) (1-x) (x+y-1)); try assumption; try lra.
      all: cbn [q r s atT atH]; first [rewrite E; ring|rewrite F; ring].
Qed.
End MeshInterp32.

Module MeshPack32.
(* Directed 27-bit shifts for the cached plane coefficients. The score
   sums only nonnegative products. Even if a primitive addition wraps,
   its result is still a lower bound; the threshold is checked exactly. *)
Import ZArith Lia Uint63.
Local Open Scope Z_scope.
Local Notation z := Uint63.to_Z.

Definition den : Z := 25600000.
Definition shift : Z := 134217728.
Definition bias : Z := 34359738368.
Definition safe a := (-4611686018427387904 <=? a).
Definition enc a := of_Z (bias + Z.shiftr a 27).

Lemma modulus x : 0<=x -> x mod wB <= x.
Proof.
  intro X. destruct (Z_lt_ge_dec x wB).
  - rewrite Z.mod_small; lia.
  - pose proof (Z.mod_pos_bound x wB ltac:(unfold wB;lia)). lia.
Qed.
Lemma plus x y : z (Uint63.add x y) <= z x + z y.
Proof. rewrite add_spec. apply modulus. pose proof (to_Z_bounded x).
  pose proof (to_Z_bounded y). lia. Qed.
Lemma prod x y : z (Uint63.mul x y) <= z x * z y.
Proof. rewrite mul_spec. apply modulus. pose proof (to_Z_bounded x).
  pose proof (to_Z_bounded y). nia. Qed.
Lemma enc_bound a : safe a=true -> shift * z (enc a) <= shift * bias + a.
Proof.
  unfold safe,enc. rewrite Z.leb_le,of_Z_spec,Z.shiftr_div_pow2 by lia.
  change (2^27) with 134217728.
  pose proof (Z.div_mod a 134217728 ltac:(lia)).
  pose proof (Z.mod_pos_bound a 134217728 ltac:(lia)).
  unfold bias,shift. intro A.
  pose proof (modulus (34359738368 + a / 134217728) ltac:(lia)). lia.
Qed.

Record raw := line { aa:Z; bb:Z; cc:Z }.
Definition valid r := (safe (aa r) && safe (bb r) && safe (cc r))%bool.
Record packed := buf { a:int; b:int; c:int }.
Definition pack r := buf (enc (aa r)) (enc (bb r)) (enc (cc r)).
Definition score (t h:int) r :=
  (t*a r + h*b r + 25600000*c r)%uint63.
Definition plane (t h:Z) r := t*aa r+h*bb r+den*cc r.

Lemma term t x : 0<=t -> safe x=true ->
  shift * z (Uint63.mul (of_Z t) (enc x)) <= shift*bias*t+t*x.
Proof.
  intros T S. pose proof (enc_bound x S) as Y.
  pose proof (Z.mul_le_mono_nonneg_l _ _ t T Y).
  pose proof (prod (of_Z t) (enc x)) as M.
  rewrite of_Z_spec in M.
  pose proof (Z.mul_le_mono_nonneg_r _ _ _ (proj1 (to_Z_bounded (enc x)))
    (modulus t T)). unfold shift,bias in *. lia.
Qed.

Lemma score_ok t h r : 0<=t -> 0<=h -> valid r=true ->
  shift*z (score (of_Z t) (of_Z h) (pack r)) <=
  shift*bias*(t+h+den)+plane t h r.
Proof.
  destruct r as [x y w].
  intros T H R. unfold valid in R. rewrite !Bool.andb_true_iff in R.
  cbn [aa bb cc] in R. destruct R as [[A B] C].
  pose proof (term t x T A). pose proof (term h y H B).
  pose proof (term den w ltac:(unfold den;lia) C).
  set (u:=Uint63.mul (of_Z t) (enc x)).
  set (v:=Uint63.mul (of_Z h) (enc y)).
  set (l:=Uint63.mul (of_Z den) (enc w)).
  pose proof (plus u v). pose proof (plus (Uint63.add u v) l).
  change (shift*z (Uint63.add (Uint63.add u v) l) <=
    shift*bias*(t+h+den)+(t*x+h*y+den*w)).
  unfold u,v,l in *. unfold shift,bias in *. lia.
Qed.

Definition cut t h u g := bias*(t+h+u+g+2*den).
Definition guard t h u g :=
  ((0<=?t) && (0<=?h) && (0<=?u) && (0<=?g) && (cut t h u g <? wB))%bool.
Definition pass (t h u g bound:int) (x y:packed) :=
  Uint63.leb bound (Uint63.add (score t h y) (score u g x)).

Theorem pass_ok {t h u g x y} : valid x=true -> valid y=true ->
  guard t h u g=true ->
  pass (of_Z t) (of_Z h) (of_Z u) (of_Z g) (of_Z (cut t h u g)) (pack x) (pack y)=true ->
  0<=plane t h y+plane u g x.
Proof.
  intros X Y G P. unfold guard in G.
  rewrite !Bool.andb_true_iff,!Z.leb_le,Z.ltb_lt in G.
  destruct G as [[[[T H] U] F] B].
  unfold pass in P. rewrite Uint63.leb_spec,of_Z_spec,Z.mod_small in P
    by (unfold cut,bias,den in *;lia).
  pose proof (score_ok t h y T H Y). pose proof (score_ok u g x U F X).
  pose proof (plus (score (of_Z t) (of_Z h) (pack y))
    (score (of_Z u) (of_Z g) (pack x))).
  unfold cut,shift,bias in *. lia.
Qed.
End MeshPack32.

Module MeshRound32.
Import QArith Qabs ZArith Lia Lqa List.
Import Series27 D27 MidDefs27 MeshDefs32 MeshSpec32 MeshInterp32 MeshPack32.
Local Open Scope Q_scope.
Local Notation q := inject_Z.

Definition data (xs:list Z) : ser := fun i => q (nth i xs 0%Z)/1000000.
Record engine := engine_of {
  good : list Z -> bool;
  exec : list Z -> list (Z*Z)
}.
Local Notation M := 1000000000000000.
Record sound (e:engine) : Prop := {
  support : forall xs, good e xs = true ->
    (forall i,Qabs (data xs i)<=40) /\ (forall i,(62<=i)%nat ->data xs i==0);
  approx : forall xs, good e xs = true -> forall i, (i<200)%nat ->
    let '(v,w):=nth i (exec e xs) (0%Z,0%Z) in
    Qabs (q v-M*mul Cases27.V (data xs) i)<=2480000000 /\
    Qabs (q w-M*mul (W 6) (data xs) i)<=2480000000
}.

Definition dot e xs i := nth i (exec e xs) (0%Z,0%Z).
Definition ln (s x v w i:Z) :=
  line (1000000000*x) (-(i*(1000000000*x)+w))
    (-(1000000*s+v+4000000000)).
Definition entry e (ss xs:list Z) i :=
  ln (nth i ss 0%Z) (nth i xs 0%Z) (fst (dot e xs i)) (snd (dot e xs i)) (Z.of_nat i).
Definition coord n := q n / 25600000.
Definition node t h xs := site (coord t) (coord h) (data xs).
Lemma coord_ok n : (0<=n<=5120)%Z -> 0<=coord n<=1#5000.
Proof.
  intros [A B]. rewrite Zle_Qle in A,B. unfold coord.
  change (0<=q n) in A. change (q n<=5120) in B. split.
  - apply Qle_shift_div_l; lra.
  - apply Qle_shift_div_r; lra.
Qed.
Lemma diff {e xs} i : sound e -> good e xs=true -> (i<200)%nat ->
    Qabs (q (fst (dot e xs i))-M*mul Cases27.V (data xs) i)<=2480000000 /\
    Qabs (q (snd (dot e xs i))-M*mul (W 6) (data xs) i)<=2480000000.
Proof.
  intros E X I. pose proof (approx _ E _ X _ I) as K.
  unfold dot. destruct (nth i (exec e xs) (0%Z,0%Z)). exact K.
Qed.

Lemma plane_eq e ss xs i t h f :
  let r:=M*25600000*(val (coord t) (coord h) (W 6) (data xs) i-f i) in
  r-q (plane t h (entry e ss xs i)) ==
    25600000*(q (fst (dot e xs i))-M*mul Cases27.V (data xs) i+
               1000000*(q (nth i ss 0%Z)-1000000000*f i)+4000000000)+
    q h*(q (snd (dot e xs i))-M*mul (W 6) (data xs) i).
Proof.
  cbv zeta. unfold plane,entry,ln. cbn [aa bb cc].
  rewrite !inject_Z_plus,!inject_Z_mult,!inject_Z_opp,
    !inject_Z_plus,!inject_Z_mult.
  change (q den) with 25600000. change (q 1000000) with 1000000.
  change (q 1000000000) with 1000000000.
  change (q 4000000000) with 4000000000.
  unfold val,coord,qn,data. field.
Qed.
Lemma plane_bound {e ss} xs t h f i :
  sound e -> close ss f -> good e xs=true ->
  (0<=h<=5120)%Z -> (i<200)%nat ->
  q (plane t h (entry e ss xs i)) <=
    M*25600000*(val (coord t) (coord h) (W 6) (data xs) i - f i).
Proof.
  intros E F G [H L] I.
  destruct (diff _ E G I) as [V W0]. specialize (F i I).
  apply Qabs_Qle_condition in V,W0,F.
  rewrite Zle_Qle in H,L. change (0<=q h) in H. change (q h<=5120) in L.
  pose proof (Qmult_le_compat_r _ _ _ (proj1 W0) H).
  pose proof (plane_eq e ss xs i t h f) as K. cbv zeta in K. lra.
Qed.
Lemma tail_ok e xs :
  sound e -> good e xs=true -> (snd (dot e xs 199)<=4000000000000000)%Z ->
  short (data xs).
Proof.
  intros E G B. destruct (support e E xs G) as [P K].
  split; [exact P|]. split; [exact K|].
  rewrite Zle_Qle in B. change (q (snd (dot e xs 199))<=4000000000000000) in B.
  pose proof (proj2 (diff 199 E G ltac:(lia))) as H.
  apply Qabs_Qle_condition in H. lra.
Qed.
End MeshRound32.

Module MeshPlane32.
Import QArith ZArith Lqa Lia List.
Import Series27 D27 MidDefs27 MeshDefs32 MeshSpec32 MeshInterp32 MeshPack32
  MeshRound32 ListNotations.
Local Open Scope Q_scope.
Local Notation q := inject_Z.

Lemma compare {e ss xs ys t h u g f i} :
  sound e -> close ss f -> good e xs=true -> good e ys=true ->
  (0<=h<=5120)%Z -> (0<=g<=5120)%Z -> (i<200)%nat ->
  (0<=plane t h (entry e ss ys i)+plane u g (entry e ss xs i))%Z ->
  0<=residual f (node t h xs) (node u g ys) i +
     residual f (node u g ys) (node t h xs) i.
Proof.
  intros E F X Y H G I B. rewrite Zle_Qle,inject_Z_plus in B.
  change (q 0) with 0 in B.
  pose proof (plane_bound ys t h _ i E F Y H I).
  pose proof (plane_bound xs u g _ i E F X G I).
  unfold residual. cbn [atT atH vec node]. lra.
Qed.

Definition acceptable e ss xs :=
  good e xs=true /\ short (data xs) /\
  forall i, (i<200)%nat -> valid (entry e ss xs i)=true.
Definition linked e ss xs ys t h u g :=
  forall i, (i<200)%nat ->
    (0<=plane t h (entry e ss ys i)+plane u g (entry e ss xs i))%Z.
Definition tail (f:ser) := forall i, (200<=i)%nat -> f i <= -(15#10000).
Theorem edge_ok {e ss xs ys} t h u g f :
  sound e -> close ss f -> tail f -> far ->
  (0<=h<=5120)%Z -> (0<=g<=5120)%Z ->
  acceptable e ss xs -> acceptable e ss ys ->
  linked e ss xs ys t h u g -> edge f (node t h xs) (node u g ys).
Proof.
  intros E B T F H G [X [A _]] [Y [D _]] L i.
  destruct (Nat.lt_ge_cases i 200) as [I|I].
  - exact (compare E B X Y H G I (L i I)).
  - specialize (T i I). pose proof (F _ (coord t) _ i D (coord_ok _ H) I).
    pose proof (F _ (coord u) _ i A (coord_ok _ G) I).
    unfold residual. cbn [atT atH vec node]. lra.
Qed.

Local Open Scope Z_scope.
Definition slot (ss xs:list Z) (vs:list (Z*Z)) i :=
  let '(v,w):=nth i vs (0,0) in
  ln (nth i ss 0) (nth i xs 0) v w (Z.of_nat i).
Definition slots ss xs vs := map (slot ss xs vs) (seq 0 200).
Definition block e ss xs :=
  let vs:=exec e xs in
  let rs:=slots ss xs vs in
  (good e xs && (snd (nth 199 vs (0,0)) <=? 4000000000000000)
    && forallb valid rs, map pack rs)%bool.
Lemma slot_eq e ss xs i :
  slot ss xs (exec e xs) i = entry e ss xs i.
Proof.
  unfold entry,dot,slot. destruct (nth i (exec e xs) (0,0));reflexivity.
Qed.
Lemma block_ok e ss xs : sound e ->
  fst (block e ss xs)=true -> acceptable e ss xs.
Proof.
  intro E. unfold block. cbn [fst]. rewrite !Bool.andb_true_iff.
  intros [[G S] V]. split; [exact G|]. split.
  - apply (tail_ok e); [exact E|exact G|apply Z.leb_le;exact S].
  - intros i I. rewrite <-slot_eq. rewrite forallb_forall in V.
    apply V. apply in_map,in_seq. lia.
Qed.
Definition buf := list packed.
Definition buffer e ss xs : buf := snd (block e ss xs).
Lemma width e ss xs : length (buffer e ss xs)=200%nat.
Proof. unfold buffer,block,slots. cbn [snd]. rewrite !length_map,length_seq. reflexivity. Qed.
Lemma access e ss xs i d : (i<200)%nat ->
  nth i (buffer e ss xs) d = pack (entry e ss xs i).
Proof.
  intro I. unfold buffer,block,slots. cbn [snd]. rewrite map_map.
  rewrite nth_indep with (d':=pack (slot ss xs (exec e xs) O))
    by (rewrite length_map,length_seq;lia).
  rewrite (map_nth (fun j=>pack (slot ss xs (exec e xs) j)) _ O i),seq_nth by lia.
  now rewrite slot_eq.
Qed.

Fixpoint both (f:packed->packed->bool) (x y:buf) : bool :=
  match x,y with
  | r::p,s::q => f r s && both f p q
  | _,_ => true
  end.
Definition pair t h u g (x y:buf) :=
  guard t h u g &&
  both (pass (Uint63.of_Z t) (Uint63.of_Z h) (Uint63.of_Z u)
        (Uint63.of_Z g) (Uint63.of_Z (cut t h u g))) x y.
Lemma at_both f x y i d :
  (i<length x)%nat -> (i<length y)%nat -> both f x y=true ->
  f (nth i x d) (nth i y d)=true.
Proof.
  induction i in x,y|-*;destruct x,y; cbn [length both nth];try lia;
    rewrite Bool.andb_true_iff; intros L M [A B]; [exact A|eapply IHi; eauto;lia].
Qed.
Lemma pair_ok {e ss xs ys} t h u g :
  acceptable e ss xs -> acceptable e ss ys ->
  pair t h u g (buffer e ss xs) (buffer e ss ys)=true ->
  linked e ss xs ys t h u g.
Proof.
  intros [_ [_ A]] [_ [_ B]] C i I. unfold pair in C.
  apply andb_prop in C as [G P].
  pose proof (at_both _ (buffer e ss xs) (buffer e ss ys) i (pack (line 0 0 0))
    ltac:(rewrite width;exact I) ltac:(rewrite width;exact I) P) as R.
  rewrite !access in R by exact I.
  exact (pass_ok (A i I) (B i I) G R).
Qed.
End MeshPlane32.

Module MeshTree32.
(* Reflect a finite tree of axis-aligned cuts. Leaves use the sign of
   the preferred diagonal to choose the pair of interpolating triangles. *)
Import QArith ZArith Lqa Lia List.
Import Series27 MidDefs27 MeshDefs32 MeshSpec32 MeshInterp32 MeshPack32
  MeshRound32 MeshPlane32 ListNotations.
Local Open Scope Z_scope.
Inductive tree :=
 | Tile (p q r s:nat) (diag:bool)
 | X (m:Z) (l r:tree)
 | Y (m:Z) (l r:tree).

Definition box a b c d x y z w (flip:bool) :=
  pair a c a c x x && pair b c b c y y &&
  pair a d a d z z && pair b d b d w w &&
  pair a c b c x y && pair a c a d x z &&
  pair b c b d y w && pair a d b d z w &&
  if flip then pair a c b d x w else pair b c a d y z.
Definition item (vs:list buf) i := nth i vs [].
Definition inside c := (0<=?c) && (c<=?5120).
Fixpoint visit vs a b c d t :=
  match t with
  | Tile p q r s diag =>
    (Nat.ltb p (length vs) && Nat.ltb q (length vs) &&
     Nat.ltb r (length vs) && Nat.ltb s (length vs) &&
     inside c && inside d &&
     box a b c d (item vs p) (item vs q) (item vs r) (item vs s) diag)%bool
  | X m l r => visit vs a m c d l && visit vs m b c d r
  | Y m l r => visit vs a b c m l && visit vs a b m d r
  end.
Definition bank e ss rows := map (block e ss) rows.
Definition verify e ss rows a b c d t :=
  let bs:=bank e ss rows in
  forallb (@fst bool buf) bs && visit (map (@snd bool buf) bs) a b c d t.

Section Proof.
Variable (e:engine) (ss:list Z) (f:ser).
Hypotheses (E:sound e) (F:close ss f) (T:MeshPlane32.tail f) (G:far).
Variables (rows:list (list Z)).
Let bs:=bank e ss rows.
Let vs:=map (@snd bool buf) bs.
Let vecs i := nth i rows [].
Hypothesis A:forallb (@fst bool buf) bs=true.

Lemma lookup i : (i<length vs)%nat ->
  acceptable e ss (vecs i) /\ item vs i=buffer e ss (vecs i).
Proof.
  unfold item,vs,bs,bank,vecs. rewrite !length_map. intro I.
  split.
  - apply block_ok; [exact E|]. rewrite forallb_forall in A.
    apply A. unfold bs,bank. apply in_map,nth_In. exact I.
  - rewrite map_map. unfold buffer.
    rewrite nth_indep with (d':=snd (block e ss [])) by (rewrite length_map;exact I).
    exact (map_nth (fun x=>snd (block e ss x)) rows [] i).
Qed.
Lemma edge_at i j t h u g :
  (i<length vs)%nat -> (j<length vs)%nat ->
  (0<=h<=5120)%Z -> (0<=g<=5120)%Z ->
  pair t h u g (item vs i) (item vs j)=true ->
  edge f (node t h (vecs i)) (node u g (vecs j)).
Proof.
  intros I J H K P.
  destruct (lookup _ I) as [X L]. destruct (lookup _ J) as [Y R].
  rewrite L,R in P.
  exact (edge_ok _ _ _ _ _ E F T G H K X Y
           (pair_ok _ _ _ _ X Y P)).
Qed.

Lemma walk {t a b} c d : visit vs a b c d t=true ->
  covers f (coord a) (coord b) (coord c) (coord d).
Proof.
  induction t as [p q r s flip|m l L r R|m l L r R] in a,b,c,d|-*;
    cbn [visit].
  - unfold inside,box. rewrite !Bool.andb_true_iff,!Nat.ltb_lt,!Z.leb_le.
    intros [[[[[[P Q0] R] S] C] D] [[[[[[[[PP QQ] RR] SS] PQ] PR] QS] RS] Z]].
    apply (rectangle f _ _ _ _ (data (vecs p)) (data (vecs q))
      (data (vecs r)) (data (vecs s))).
    all: try (apply edge_at; assumption).
    destruct flip; [left|right]; apply edge_at; assumption.
  - rewrite Bool.andb_true_iff. intros [I J] x y [A0 B] H.
    destruct (Qlt_le_dec x (coord m)); [apply (L _ _ _ _ I)|apply (R _ _ _ _ J)]; lra.
  - rewrite Bool.andb_true_iff. intros [I J] x y H [A0 B].
    destruct (Qlt_le_dec y (coord m)); [apply (L _ _ _ _ I)|apply (R _ _ _ _ J)]; lra.
Qed.
End Proof.
Theorem verify_ok {e ss rows a b c d t f} :
  sound e -> close ss f -> MeshPlane32.tail f -> far ->
  verify e ss rows a b c d t=true ->
  covers f (coord a) (coord b) (coord c) (coord d).
Proof.
  intros E F T G. unfold verify. cbv zeta. rewrite Bool.andb_true_iff.
  intros [A W]. exact (walk _ _ _ E F T G _ A _ _ W).
Qed.
End MeshTree32.

Module MeshCheck32.
(* Uniform verification, including the unbounded region. *)
Import QArith ZArith Lia Lqa List.
Import Series27 Cone27 MidDefs27 MeshDefs32 MeshSpec32 MeshInterp32 MeshRound32
  MeshPlane32 MeshTree32 ListNotations.
Local Open Scope Z_scope.
Definition ray e ss xs :=
  let '(flag,vs):=block e ss xs in
  flag && forallb (Z.leb 0) xs && pair 5632000 0 5632000 0 vs vs &&
    pair 5632000 5120 5632000 5120 vs vs.
Definition check e ss rows t xs :=
  verify e ss rows 3942400 5632000 0 5120 t && ray e ss xs.
Definition solved e ss := exists rows t xs, check e ss rows t xs=true.
Local Open Scope Q_scope.
Lemma ray_split {e ss xs} :
  ray e ss xs=true ->
  fst (block e ss xs)=true /\ forallb (Z.leb 0) xs=true /\
  pair 5632000 0 5632000 0 (buffer e ss xs) (buffer e ss xs)=true /\
  pair 5632000 5120 5632000 5120 (buffer e ss xs) (buffer e ss xs)=true.
Proof.
  unfold ray,buffer. destruct (block e ss xs). cbn [fst snd].
  rewrite !Bool.andb_true_iff. tauto.
Qed.
Lemma positive xs : forallb (Z.leb 0) xs=true -> pos (data xs).
Proof.
  rewrite forallb_forall. intros X i. unfold data. apply Qle_shift_div_l;[lra|].
  destruct (Nat.lt_ge_cases i (length xs)) as [K|K].
  - specialize (X _ (nth_In xs 0%Z K)). rewrite Z.leb_le,Zle_Qle in X.
    change (0<=inject_Z (nth i xs 0%Z)) in X. lra.
  - rewrite nth_overflow by lia. apply Qle_refl.
Qed.

Lemma ray_ok {e ss xs f} :
  sound e -> close ss f -> MeshPlane32.tail f -> far ->
  ray e ss xs=true -> forall t h, 22#100<=t -> 0<=h<=1#5000 -> answers f t h.
Proof.
  intros E F T G R t h Y H.
  destruct (ray_split R) as (B & N & A & D).
  pose proof (block_ok _ _ _ E B) as K.
  assert (r:edge f (node 5632000 0 xs) (node 5632000 0 xs)).
  { exact (edge_ok 5632000 0 5632000 0 _ E F T G ltac:(lia) ltac:(lia) K K
      (pair_ok 5632000 0 5632000 0 K K A)). }
  assert (s:edge f (node 5632000 5120 xs) (node 5632000 5120 xs)).
  { exact (edge_ok 5632000 5120 5632000 5120 _ E F T G ltac:(lia) ltac:(lia) K K
      (pair_ok 5632000 5120 5632000 5120 K K D)). }
  assert (C:coord 5632000==22#100) by reflexivity.
  assert (Z0:coord 0==0) by reflexivity.
  assert (Z1:coord 5120==1#5000) by reflexivity.
  exists (data xs). intro i. specialize (r i). specialize (s i).
  unfold residual in r,s. cbn [atT atH vec node] in r,s.
  unfold val in r,s|-*. rewrite C,Z0 in r. rewrite C,Z1 in s.
  pose proof (positive _ N i).
  destruct (Qlt_le_dec 0 (D27.qn i*data xs i+mul (W 6) (data xs) i));nra.
Qed.

Theorem checked {e ss f} : sound e -> close ss f -> MeshPlane32.tail f -> far ->
  solved e ss ->
  forall t h, (154#1000)<=t -> 0<=h<=1#5000 -> answers f t h.
Proof.
  intros E F T G (rows & tr & xs & C) t h K L.
  unfold check in C. apply andb_prop in C as [B R].
  destruct (Qlt_le_dec t (22#100)) as [I|I].
  - apply (verify_ok E F T G B).
    + assert (D:coord 3942400==154#1000) by reflexivity.
      assert (U:coord 5632000==22#100) by reflexivity.
      rewrite D,U. split;lra.
    + assert (D:coord 0==0) by reflexivity.
      assert (U:coord 5120==1#5000) by reflexivity.
      rewrite D,U. exact L.
  - exact (ray_ok E F T G R _ _ I L).
Qed.
End MeshCheck32.

Module MeshY32.
Import QArith.
Import Series27 Transfer27 Wave27 Cone27 D27 MidDefs27.
Local Open Scope Q_scope.
Definition D0 := (geom (100#151)*geom (120#151)*(one-constant (247#302)*L))%fps.
Definition Y J k := (constant (MeshDefs32.factor k)*dx (test*MeshDefs32.mask J k)*D0)%fps.
End MeshY32.

Module MeshSourceAlgebra32.
Import QArith Qabs ZArith Lia List Lqa Uint63.
Import Series27 Transfer27 Cone27 Wave27 D27 ListNotations.
Local Open Scope Q_scope.
Local Notation c := constant.
Local Open Scope fps_scope.

Lemma linear : H ≡ L*(c (3#2)-a).
Proof. symmetry. apply delay_mul. Qed.
Lemma J_eq : (one-L)*(one-L)*Series32.J ≡
  c 12 - (c (3#2)+ c 3*a)*L*(one+L).
Proof. rewrite Series32.J_num. unfold Series32.Jnumer. ring. Qed.
Lemma J_full : Series32.J ≡ geom 1*geom 1*(c 12-(c (3#2)+ c 3*a)*L*(one+L)).
Proof.
  rewrite <-J_eq.
  transitivity (((one-L)*geom 1)*((one-L)*geom 1)*Series32.J).
  - assert (G:(one-L)*geom 1≡one) by apply geometric. rewrite G. ring.
  - ring.
Qed.
End MeshSourceAlgebra32.

Module MeshSourceAtoms32.
Import QArith Qabs ZArith Lia List Lqa Uint63.
Import Series27 Transfer27 Cone27 Wave27 D27 ListNotations.
Import GlueWord27 GlueArray27 Cases27 MidDefs27 MidOps27 MidAtoms27
  MidRows27 MeshSourceAlgebra32.
Local Open Scope Q_scope.
Local Notation c := constant.
Local Open Scope fps_scope.

Lemma plus_ok A B p q : rep A p -> rep B q -> rep (plusA A B) (p+q).
Proof.
  intros P Q0 i N. unfold plusA. rewrite GlueVec27.both_at by reflexivity.
  rewrite plus_num. unfold add. rewrite <-(P i N),<-(Q0 i N). reflexivity.
Qed.

(* Eliminate ER's nonlinear products, retaining factors of two for
   integral coefficients. *)
Lemma R0 : ER 0 ≡ one- c 2*L*a+ c 2*L- c 2*L*L*(c (3#2)-a).
Proof. unfold ER,Transfer27.tau,Transfer27.V. liftq. rewrite linear. ring. Qed.
Lemma R1 : c 2*ER 1 ≡
  c 4*a- c 12+ c 10*L- c 4*L*L*(c (3#2)-a).
Proof.
  assert (P:c 2*a- c (3#2)-L*a*(one-H) ≡ zero).
  { rewrite Arec at 1. ring. }
  transitivity (c 4*a- c 12+ c 10*L- c 4*L*L*(c (3#2)-a)
    - c 2*(c 2*a- c (3#2)-L*a*(one-H)) + c 4*(L*a*C-H)).
  - unfold ER,Transfer27.tau,Transfer27.V. liftq. rewrite linear. ring.
  - rewrite P. assert (K:L*a*C-H≡zero) by (rewrite <-Hrec; ring).
    rewrite K. ring.
Qed.

Local Open Scope uint63_scope.
Definition E0 :=
  plusA (minusA (unit 1) (scaleA 100 (shift a4)))
        (minusA (shift (unit 400)) (scaleA 20000 (shift (shift h4)))).
Definition E1 :=
  plusA (minusA a4 (unit 12))
        (minusA (shift (unit 2000)) (scaleA 40000 (shift (shift h4)))).
Definition J4 :=
  mulA (mulA (geoA 200) (geoA 200))
    (minusA (unit 48)
      (scaleA 200 (shift (mulA (plusA (unit 6) (scaleA 3 a4))
                               (plusA (unit 1) (shift (unit 200))))))).
Local Close Scope uint63_scope.

Ltac atoms :=
  match goal with
  | |- rep (plusA _ _) _ => eapply plus_ok; atoms
  | |- rep (mulA _ _) _ => eapply rep_mul; atoms
  | |- rep (minusA _ _) _ => eapply rep_minus; atoms
  | |- rep (scaleA _ _) _ => eapply rep_scale; atoms
  | |- rep (shift _) _ => eapply rep_shift; atoms
  | _ => derive
  end.

Lemma e0_ok : rep E0 (dilate 200 (ER 0)).
Proof.
  unfold E0,h4,a4. eapply rep_eq; [atoms|]. constants.
  unfold GlueSeed27.F. rewrite R0. distribute. ring.
Qed.
Lemma e1_ok : rep E1 (c 2*dilate 200 (ER 1)).
Proof.
  unfold E1,h4,a4. eapply rep_eq; [atoms|]. constants.
  unfold GlueSeed27.F.
  assert (P:dilate 200 (c 2*ER 1) ≡ c 2*dilate 200 (ER 1)) by (distribute; ring).
  rewrite <-P,R1. distribute. ring.
Qed.
Lemma j4_ok : rep J4 (c 4*dilate 200 Series32.J).
Proof.
  unfold J4,a4. eapply rep_eq; [atoms|]. constants.
  unfold GlueSeed27.F. rewrite J_full. distribute.
  assert (P:dilate 200 (geom 1) ≡ geom 200).
  { intro i. apply geom_pair. reflexivity. }
  rewrite P. ring.
Qed.
End MeshSourceAtoms32.

Module MeshSourceMasks32.
Import QArith Qabs ZArith Lia List Lqa Uint63.
Import Series27 Transfer27 Cone27 Wave27 D27 ListNotations.
Import GlueWord27 GlueArray27 Cases27 MidDefs27 MidOps27 MidAtoms27
  MidRows27 MeshSourceAlgebra32.

Import MeshSourceAtoms32.
Local Open Scope Q_scope.
Local Notation c := constant.
Local Open Scope fps_scope.
Local Open Scope uint63_scope.

(* Use 1600 as the common denominator of all six masks at L=200z.
   ER1 is doubled, J is quadrupled, and a4 is four times a. *)
Definition m0 := minusA (minusA (unit 63500) (scaleA 16275 a4)) (scaleA 1600 E0).
Definition m1 := minusA (scaleA 1600 E0) (unit 752).
Definition m2 := minusA (unit 0) (plusA (unit 1600) (scaleA 800 E1)).
Definition m3 := minusA (scaleA 5000 (dpA true)) (scaleA 400 a4).
Definition m4 := minusA (scaleA 400 a4) (unit 480).
Definition m5 :=
  minusA (minusA (minusA (scaleA 117600 (dpA true)) (scaleA 15925 a4))
                  (scaleA 400 (mulA (dpA true) J4)))
    (shift (plusA (minusA (scaleA 200000 a4) (unit 19200000)) (scaleA 320000 E0))).
Local Close Scope uint63_scope.

Definition coeffs (k:nat) :=
  match k with O=>m0 | 1%nat=>m1 | 2%nat=>m2 | 3%nat=>m3 | 4%nat=>m4 | _=>m5 end.

Ltac piece :=
  match goal with
  | |- rep E0 _ => apply e0_ok
  | |- rep E1 _ => apply e1_ok
  | |- rep J4 _ => apply j4_ok
  | |- rep (dpA true) _ => exact (dp_ok true)
  | |- rep (plusA _ _) _ => eapply MeshSourceAtoms32.plus_ok; piece
  | |- rep (mulA _ _) _ => eapply rep_mul; piece
  | |- rep (minusA _ _) _ => eapply rep_minus; piece
  | |- rep (scaleA _ _) _ => eapply rep_scale; piece
  | |- rep (shift _) _ => eapply rep_shift; piece
  | |- rep a4 _ => unfold a4; atoms
  | _ => atoms
  end.
Lemma coeffs_ok k :
  rep (coeffs k) (c 1600*dilate 200 (MeshDefs32.mask Series32.J k)).
Proof.
  destruct k as [|[|[|[|[|k]]]]]; cbn [coeffs MeshDefs32.mask];
    unfold m0,m1,m2,m3,m4,m5; eapply rep_eq; [piece| |piece| |piece| |piece| |piece| |piece|].
  all: constants; try unfold GlueSeed27.F; try unfold EM; distribute; try ring.
  assert (N:dilate 200 (-ER 1) ≡ -dilate 200 (ER 1)).
  { intro j. unfold dilate,opp. ring. }
  rewrite N. ring.
Qed.
End MeshSourceMasks32.

Module MeshSourceRows32.
Import QArith Qabs ZArith Lia List Lqa Uint63.
Import Series27 Transfer27 Cone27 Wave27 D27 ListNotations.
Import GlueWord27 GlueArray27 Cases27 MidDefs27 MidOps27 MidAtoms27
  MidRows27 MeshSourceAlgebra32.

Import MeshSourceAtoms32.
Import MeshSourceMasks32.
Local Open Scope Q_scope.
Local Notation c := constant.
Local Open Scope fps_scope.

Definition core := mulA (seqA test_i)
  (mulA (geoA 200%uint63) (mulA (geoA 240%uint63) (lineA 247%uint63))).
Lemma core_ok : rep core (dilate 200 test * dilate 302 MeshY32.D0).
Proof.
  unfold core,lineA. eapply rep_eq; [derive|]. constants.
  unfold MeshY32.D0. distribute.
  rewrite (geo302 (100#151) 200 ltac:(reflexivity)),
          (geo302 (120#151) 240 ltac:(reflexivity)). ring.
Qed.
Lemma root_ok : rep rootA (dilate 302 (root (150#151))).
Proof.
  unfold rootA. eapply rep_eq; [derive|]. constants.
  unfold root. distribute. rewrite bin302. ring.
Qed.

Definition numK (k:nat) :=
  match k with O=>2100%uint63 | 1%nat=>8400%uint63 | 2%nat=>3500%uint63 |
    3%nat=>4500%uint63 | 4%nat=>1575%uint63 | _=>252%uint63 end.
Lemma numK_ok k : c (inject_Z (to_Z (numK k))) ≡ c 6300*c (MeshDefs32.factor k).
Proof.
  destruct k as [|[|[|[|[|k]]]]]; cbn [numK MeshDefs32.factor]; constants; ring.
Qed.
Definition rowY k := scaleA (numK k) (mulA core (coeffs k)).
Definition rowS k := mulA (rowY k) rootA.

Lemma rowY_ok k :
  rep (rowY k) (c 10080000 * dilate 302 (MeshY32.Y Series32.J k)).
Proof.
  unfold rowY. eapply rep_eq;
    [exact (rep_scale _ _ _ (rep_mul _ _ _ _ core_ok (coeffs_ok k)))|].
  rewrite numK_ok. unfold MeshY32.Y.
  rewrite !dilate_mul,dilate_c,dx302,dilate_mul. ring.
Qed.

Lemma split_root k : MeshDefs32.source Series32.J k ≡
  MeshY32.Y Series32.J k * root (150#151).
Proof.
  unfold MeshDefs32.source,MeshY32.Y,MeshY32.D0,Qinv,special,b6.
  cbn [Nat.eqb]. ring.
Qed.
Lemma rowS_ok k :
  rep (rowS k) (c 10080000 * dilate 302 (MeshDefs32.source Series32.J k)).
Proof.
  unfold rowS. eapply rep_eq; [exact (rep_mul _ _ _ _ (rowY_ok k) root_ok)|].
  rewrite split_root,dilate_mul. ring.
Qed.
End MeshSourceRows32.

Module MeshSourceTable32.
Import ZArith List ListNotations GlueWord27 GlueArray27 MidOps27 MidRows27 MeshSourceRows32.
Local Open Scope Z_scope.

(* Same scale as rowS_ok and rowY_ok.  Compute all six pairs only once. *)
Definition rounded a :=
  map (fun i=>let d:=10080000*302^Z.of_nat i in
    (1000000000*read (get a i))/d) (seq 0 200).
Definition generate k :=
  let a:=rowY k in (rounded (mulA a rootA),rounded a).
Definition tables := Eval native_compute in map generate (seq 0 6).
Definition zs k := fst (nth k tables ([],[])).
Definition yzs k := snd (nth k tables ([],[])).
End MeshSourceTable32.

Module MeshSourceVerify32.
Import QArith Qabs ZArith Lia List Lqa Uint63.
Import Series27 Transfer27 Cone27 Wave27 D27 ListNotations.
Import GlueWord27 GlueArray27 Cases27 MidDefs27 MidOps27 MidAtoms27
  MidRows27 MeshSourceAlgebra32.

Import MeshSourceAtoms32.
Import MeshSourceMasks32.
Import MeshSourceRows32 MeshSourceTable32.
Local Open Scope Q_scope.
Local Notation verify :=
  (MidVerify27.verify 10080000%uint63 1000000000%uint63 1%uint63).
Definition check k :=
  let A:=rowY k in
  (verify A (yzs k) && verify (mulA A rootA) (zs k))%bool.

Theorem verified k : check k=true ->
  MeshSpec32.close (yzs k) (MeshY32.Y Series32.J k) /\
  MeshSpec32.close (zs k) (MeshDefs32.source Series32.J k).
Proof.
  unfold check. intros P. apply andb_prop in P as [U V].
  split; [exact (MidVerify27.from_rep 10080000%uint63 1000000000%uint63 1%uint63 ltac:(reflexivity) (rowY_ok k) U)|exact (MidVerify27.from_rep 10080000%uint63 1000000000%uint63 1%uint63 ltac:(reflexivity) (rowS_ok k) V)].
Qed.
End MeshSourceVerify32.

Module MeshSource32.
Import ZArith Lia List.
Definition zs := MeshSourceTable32.zs.
Definition yzs := MeshSourceTable32.yzs.
Lemma checked : forallb MeshSourceVerify32.check (seq 0 6)=true.
Proof. Helper.native_check_eq. Qed.

Lemma all k : (k<6)%nat -> MeshSourceVerify32.check k=true.
Proof. intro K. apply (proj1 (forallb_forall _ _) checked). apply in_seq; lia. Qed.

Theorem table : MeshSpec32.table Series32.J zs.
Proof. intros k K. exact (proj2 (MeshSourceVerify32.verified k (all k K))). Qed.
Theorem tableY k : (k<6)%nat ->
  MeshSpec32.close (yzs k) (MeshY32.Y Series32.J k).
Proof. intro K. exact (proj1 (MeshSourceVerify32.verified k (all k K))). Qed.
End MeshSource32.

Module MeshTailNorm32.
Import QArith Qabs Lqa Lia.
Import Series27 Transfer27 Cone27 Wave27 D27 HNorm27 GlueNorm27
  MidDefs27 MeshDefs32 MeshY32.
Local Open Scope Q_scope.
Local Notation c := constant.
Local Notation G := Wave27.geom.
Local Notation w0 := (6#5).
Definition Jform J :=
  ((one-L)*(one-L)*J ≡ c 12 - (c (3#2)+c 3*a)*L*(one+L))%fps.
Definition num Y := ((one-L)*Y)%fps.
Lemma geo x r b : 0<=x -> 0<=r -> 0<=b -> 1+r*x*b<=b ->
  forall n, norm r n (G x)<=b.
Proof.
  intros X R B A n. induction n as [|n IH];[exact B|].
  assert (E: tail (G x) ≡ scale x (G x)) by (intro i; reflexivity).
  cbn [norm]. rewrite E,norm_scale, (Qabs_pos x X).
  change (1+r*(x*norm r n (G x))<=b).
  eapply Qle_trans;[|exact A]. rewrite <- Qmult_assoc.
  apply Qplus_le_compat; [apply Qle_refl|]. apply mul_le_l;[exact R|].
  now apply mul_le_l.
Qed.

Lemma bc x : bounded (c x) (Qabs x).
Proof. apply b_const. apply Qabs_Qle_condition. apply Qle_refl. Qed.
Lemma BJ J : Jform J -> bounded J 1000.
Proof.
  intro E. unfold Jform in E.
  assert (A: ((one-L)*G 1 ≡ one)%fps) by exact (geometric 1).
  assert (B: bounded (G 1) 6).
  { split;[lra|apply geo;unfold w;lra]. }
  eapply lift with (p:=((one-L)*(one-L)*J*G 1*G 1)%fps).
  - transitivity (((one-L)*G 1)*((one-L)*G 1)*J)%fps; [ring|rewrite A;ring].
  - eapply lift with (p:=((c 12-(c (3#2)+c 3*a)*L*(one+L))*G 1*G 1)%fps);
      [rewrite E;reflexivity|]. eapply weaken.
    + eapply b_mul;[eapply b_mul;[eapply b_sub;[apply bc|]|exact B]|exact B].
      eapply b_mul; [eapply b_mul;[|exact b_L]|eapply b_add;[exact b_one|exact b_L]].
      eapply b_add; [apply bc|eapply b_mul;[apply bc|exact b_a]].
    + vm_compute;discriminate.
Qed.

Lemma masks J k : Jform J -> bounded (mask J k) 5000.
Proof.
  intro E. pose proof (BJ J E) as B.
  assert (D : bounded (diff a) 3).
  { unfold diff. eapply weaken;[eapply b_sub;[apply b_one|eapply b_mul;[exact b_a|apply b_L]]|lra]. }
  assert (P : bounded (ER 0) 32) by (apply b_fee;split;lra).
  assert (Q : bounded (ER 1) 32) by (apply b_fee;split;lra).
  assert (N : bounded (opp (ER 1)) 32).
  { eapply lift with (p:=(zero-ER 1)%fps);[ring|].
    eapply weaken;[eapply b_sub;[exact b_zero|exact Q]|lra]. }
  assert (M : bounded EM 3).
  { unfold EM. eapply weaken; [eapply b_mul;[apply bc|exact b_a]|vm_compute;discriminate]. }
  destruct k as [|[|[|[|[|k]]]]];cbn [mask];eapply weaken.
  all: repeat lazymatch goal with
    | |- bounded (diff _) _ => exact D
    | |- bounded (ER 0) _ => exact P
    | |- bounded (ER 1) _ => exact Q
    | |- bounded (opp _) _ => exact N
    | |- bounded EM _ => exact M
    | |- bounded one _ => exact b_one
    | |- bounded L _ => exact b_L
    | |- bounded a _ => exact b_a
    | |- bounded (constant _) _ => apply bc
    | |- bounded (sub _ _) _ => eapply b_sub
    | |- bounded (add _ _) _ => eapply b_add
    | |- bounded (mul _ _) _ => eapply b_mul
    | |- bounded _ _ => exact B
    end.
  all: lazymatch goal with
  | |- _ <= _ => vm_compute;discriminate
  | |- ?g => fail 1 "unexpected bound" g
  end.
Qed.

Lemma dilated n p : norm w0 n (dx p) <= norm (5#6) n p.
Proof.
  induction n as [|n IH] in p|-*; [apply Qle_refl|]. cbn [norm].
  assert (E : same (tail (dx p)) (scale (100#151) (dx (tail p)))).
  { intro i. unfold dx,tail,dilate,scale. cbn [Wave27.geom]. ring. }
  assert (U : dx p O == p O) by (unfold dx,dilate; cbn [Wave27.geom]; ring).
  rewrite E,norm_scale,U. change (Qabs (100#151)) with (100#151).
  pose proof (norm_pos (5#6) ltac:(lra) n (tail p)).
  specialize (IH (tail p)). lra.
Qed.

Lemma product p q u v n : norm w0 n p<=u -> norm w0 n q<=v ->
  norm w0 n (mul p q)<=u*v.
Proof.
  intros P Q. eapply Qle_trans; [apply norm_mul;lra|].
  apply Qmult_le_compat_nonneg;split;try assumption;apply norm_pos;lra.
Qed.

Lemma d_bound n : norm w0 n D0<=220.
Proof.
  assert (A: (one-c (247#302)*L)%fps ≡ poly (1::(-(247#302))::nil)).
  { rewrite const_mul. intros [|[|[|i]]];reflexivity. }
  unfold D0. rewrite A. eapply Qle_trans.
  - eapply product;[eapply product|].
    + apply (geo (100#151) w0 5);lra.
    + apply (geo (120#151) w0 22);lra.
    + apply poly_bound;lra.
  - vm_compute;discriminate.
Qed.
Lemma test_bound n : norm w0 n (dx MidFactors27.testN)<=5.
Proof.
  eapply Qle_trans;[apply dilated|]. unfold MidFactors27.testN.
  rewrite <-delay_mul,(comm L (c (151#100))). apply (proj2 filter_size).
Qed.
Lemma face k n : norm w0 n (c (factor k))<=2.
Proof.
  rewrite <-psingle. eapply Qle_trans;[apply poly_bound;lra|].
  destruct k as [|[|[|[|[|k]]]]];vm_compute;discriminate.
Qed.
Lemma num_eq J k :
  num (Y J k) ≡ (c (factor k)*(dx MidFactors27.testN*dx (mask J k))*D0)%fps.
Proof.
  assert (A: ((one-L)*G 1 ≡ one)%fps) by exact (geometric 1).
  unfold num,Y. rewrite (dilate_mul (100#151) test (mask J k)).
  fold (dx test) (dx (mask J k)). rewrite MidFactors27.test_split.
  transitivity (((one-L)*G 1)*(c (factor k)*(dx MidFactors27.testN*dx (mask J k))*D0))%fps.
  - ring.
  - rewrite A. ring.
Qed.
Lemma total J k n : Jform J -> norm w0 n (num (Y J k))<=100000000.
Proof.
  intro E. rewrite num_eq.
  assert (A : norm w0 n (dx (mask J k))<=5000).
  { eapply Qle_trans;[apply dilated|apply (proj2 (masks J k E))]. }
  eapply Qle_trans;[|].
  - exact (product _ _ _ _ n (product _ _ _ _ n (face k n)
      (product _ _ _ _ n (test_bound n) A)) (d_bound n)).
  - vm_compute;discriminate.
Qed.
End MeshTailNorm32.

Module MeshTailChecks32.
Import QArith Qabs ZArith Lqa Lia List.
Import Series27 Wave27 HNorm27 MidTau27 MeshSpec32 MeshSourceTable32.
Local Open Scope Q_scope.
Local Notation t := 1000000000.
Local Notation z := inject_Z.
Definition lastY (l:list Z) := z (nth 199 l 0%Z).
Fixpoint cost (l:list Z) (e:Q) (m:nat) : Q :=
  match m with
  | O => 0
  | S k => Qabs (z (nth O l 0%Z)-e)+2+rho*cost (tl l) e k
  end.

Definition rem (f:ser) y := sub f (fun _=>y).
Lemma cost_bound {m l f e y} :
  (forall j, (j<m)%nat -> Qabs (z (nth j l 0%Z) - t*f j)<=1) ->
  Qabs (e-t*y)<=1 ->
  t*norm rho m (rem f y)<=cost l e m.
Proof.
  intros A B. induction m as [|m IH] in f,l,A|-*; [cbn [norm cost];lra|].
  specialize (IH (tl l) (tail f) ltac:(intros j H0;unfold tail;
    replace (nth j (tl l) 0%Z) with (nth (S j) l 0%Z) by (destruct l,j;reflexivity);
    apply A;lia)).
  specialize (A O ltac:(lia)). cbn [norm cost].
  change (tail (rem f y)) with (rem (tail f) y).
  assert (D: t*Qabs (rem f y O)<=Qabs (z (nth O l 0%Z)-e)+2).
  { change (Qabs t * Qabs (f O-y)<=Qabs (z (nth O l 0%Z)-e)+2).
    rewrite <-Qabs_Qmult,Qabs_Qle_condition.
    pose proof (Qle_refl (Qabs (z (nth O l 0%Z)-e))) as C.
    apply Qabs_Qle_condition in C. apply Qabs_Qle_condition in A,B. split;lra. }
  unfold rho in *. lra.
Qed.

Lemma values k : (k<6)%nat ->
  lastY (yzs k)<= -23000001 /\ cost (yzs k) (lastY (yzs k)) 200<=10000000000.
Proof.
  intros H. destruct k as [|[|[|[|[|[|k]]]]]];[| | | | | |lia];split;vm_compute;discriminate.
Qed.
Local Opaque cost lastY norm yzs.
Lemma close_checks k f : (k<6)%nat -> close (yzs k) f ->
  f 199%nat<= -(23#1000) /\ norm rho 200 (rem f (f 199%nat))<=10.
Proof.
  intros N A. destruct (values k N) as [L P].
  assert (E:Qabs (lastY (yzs k)-t*f 199%nat)<=1) by (apply A;lia).
  pose proof (cost_bound A E) as V.
  apply Qabs_Qle_condition in E.
  split;lra.
Qed.
End MeshTailChecks32.

Module MeshTailEst32.
Import QArith Qabs Lqa Lia.
Import Series27 Transfer27 Wave27 D27 HNorm27 MidDefs27 MidTau27
  MeshDefs32 MeshY32 MeshTailNorm32.
Local Open Scope Q_scope.
Local Notation c := constant.
Local Notation w := (6#5).
Definition shift m (p:ser) : ser := fun i => p (m+i)%nat.

Lemma peel m n f :
  geom w m * norm 1 n (shift m f) <= norm w (m+n) f.
Proof.
  induction m as [|m IH] in f|-*.
  - change (1*norm 1 n f<=norm w n f).
    induction n as [|n N] in f|-*; [cbn [norm];lra|].
    cbn [norm]. specialize (N (tail f)).
    pose proof (norm_pos w ltac:(lra) n (tail f)). lra.
  - change (w*geom w m*norm 1 n (shift m (tail f))<=
      Qabs (f O)+w*norm w (m+n) (tail f)).
    rewrite <-Qmult_assoc. specialize (IH (tail f)).
    pose proof (Qabs_nonneg (f O)). lra.
Qed.

Lemma envelope p n : mul p MidTau27.tau n <= norm 1 (S n) p.
Proof.
  induction n as [|n IH] in p|-*.
  - cbn [mul norm]. pose proof (tau_all O).
    pose proof (Qle_refl (Qabs (p O))) as B. apply Qabs_Qle_condition in B. nra.
  - change (p O*MidTau27.tau (S n)+mul (tail p) MidTau27.tau n<=
      Qabs (p O)+1*norm 1 (S n) (tail p)).
    specialize (IH (tail p)). pose proof (tau_all (S n)).
    pose proof (Qle_refl (Qabs (p O))) as B. apply Qabs_Qle_condition in B. nra.
Qed.

Lemma recent m p i : (m<=i)%nat ->
  mul p sq i <= norm rho m p*K i + mul (shift m p) sq (i-m)%nat.
Proof.
  induction m as [|m IH] in p,i|-*;intro D.
  - rewrite Nat.sub_0_r. change (mul p sq i<=0*K i+mul p sq i). lra.
  - destruct i as [|i];[lia|]. specialize (IH (tail p) i ltac:(lia)).
    change (p O*sq (S i)+mul (tail p) sq i<=
      (Qabs (p O)+rho*norm rho m (tail p))*K (S i)
      +mul (shift m (tail p)) sq (i-m)%nat).
    pose proof (mul_le_l _ _ _ (norm_pos _ MidTrack27.rp m (tail p)) (K_shift i)).
    pose proof (mul_le_l _ _ _ (Qabs_nonneg (p O)) (root_K (S i))) as U.
    rewrite <-Qabs_Qmult in U. apply Qabs_Qle_condition in U.
    nra.
Qed.

Lemma num_diff p : num p ≡ (p-delay p)%fps.
Proof. unfold num. rewrite <-delay_mul. ring. Qed.
Lemma jump m p : shift (S m) (num p) ≡
  num (shift (S m) (sub p (fun _=>p m))).
Proof.
  intro j. unfold shift at 1. rewrite (num_diff p _),(num_diff _ j).
  destruct j as [|j].
  - change (p (S (m+0)) - p (m+0)%nat == p (S (m+0))-p m-0).
    rewrite Nat.add_0_r. ring.
  - change (p (S (m+S j)) - p (m+S j)%nat ==
       p (S (m+S j))-p m-(p (S (m+j))-p m)).
    rewrite Nat.add_succ_r. ring.
Qed.
Lemma after m p : mul (shift (S m) (sub p (fun _=>p m))) sq ≡
   mul (shift (S m) (num p)) MidTau27.tau.
Proof.
  assert (A: ((one-L)*geom 1 ≡ one)%fps) by exact (geometric 1).
  rewrite jump. unfold num,MidTau27.tau.
  transitivity (((one-L)*geom 1)*(shift (S m) (sub p (fun _=>p m))*sq))%fps.
  - rewrite A. ring.
  - ring.
Qed.

Lemma decompose p e n : mul p sq n ==
   e*MidTau27.tau n+mul (sub p (fun _=>e)) sq n.
Proof.
  assert (G: geom 1 ≡ (fun _=>1)).
  { intro i. induction i as [|i IH]; [reflexivity|]. cbn [geom]. rewrite IH. ring. }
  assert (B: (fun _=>e) ≡ mul (c e) (geom 1)).
  { rewrite const_mul. intro i. unfold scale. rewrite (G i). ring. }
  assert (E: mul p sq ≡ add (mul (c e) MidTau27.tau) (mul (sub p (fun _=>e)) sq)).
  { unfold MidTau27.tau. rewrite B. ring. }
  rewrite (E n). unfold add. rewrite (const_mul e MidTau27.tau n). reflexivity.
Qed.

Lemma low f n : (forall i, norm w i f<=100000000) ->
  mul (shift 200 f) MidTau27.tau n<= 1#100000.
Proof.
  intro A. eapply Qle_trans;[apply envelope|].
  pose proof (Qle_trans _ _ _ (peel 200 (S n) f) (A _)) as B.
  assert (P:10000000000000<=geom w 200) by (vm_compute;discriminate).
  pose proof (Qmult_le_compat_r _ _ _ P (norm_pos 1 ltac:(lra) (S n) (shift 200 f))) as C0.
  lra.
Qed.

Lemma src J k : MeshDefs32.source J k ≡ mul (Y J k) sq.
Proof. unfold MeshDefs32.source,Y,Qinv,sq,D0. cbn [special b6 Nat.eqb]. ring. Qed.
End MeshTailEst32.

Module MeshTailBound32.
(* A certified estimate for every index >= 200, using the six source rows
   only through their first 200 non-root coefficients. *)
Import QArith Qabs Lqa Lia.
Import Series27 Wave27 HNorm27 MidTau27 MeshDefs32 MeshSpec32 MeshY32
  MeshTailNorm32 MeshSourceTable32 MeshTailChecks32 MeshTailEst32.
Local Open Scope Q_scope.
Local Opaque norm K sq tau.
Lemma estimate f i : (200<=i)%nat ->
   (forall n, norm (6#5) n (num f)<=100000000) ->
   f 199%nat<= -(23#1000) ->
   norm rho 200 (rem f (f 199%nat))<=10 ->
   mul f sq i<= -(15#10000).
Proof.
  intros N B X C.
  rewrite (decompose f (f 199%nat) i).
  pose proof (recent 200 (rem f (f 199%nat)) i N) as E.
  rewrite K_last in E by assumption.
  unfold rem in E. rewrite (after 199 f _) in E.
  pose proof (low (num f) (i-200) B) as V.
  pose proof (tau_bound i N) as [T U].
  assert (T0:0<=tau i) by lra.
  pose proof (Qmult_le_compat_r _ _ _ X T0) as A.
  unfold rem in C. lra.
Qed.
Theorem tail J : Jform J ->
  (forall k, (k<6)%nat -> close (yzs k) (Y J k)) -> tails J.
Proof.
  intros E A k i N M. rewrite (src J k i).
  destruct (close_checks k _ N (A k N)) as [X C].
  exact (estimate _ i M (fun n=>total J k n E) X C).
Qed.
End MeshTailBound32.

Module MeshTail32.

Theorem tails : MeshSpec32.tails Series32.J.
Proof.
  exact (MeshTailBound32.tail Series32.J
    MeshSourceAlgebra32.J_eq MeshSource32.tableY).
Qed.
End MeshTail32.

Module MeshEarly32.
(* Certificate for the first (nonnegative) mesh vector.  After degree 43
   the vector is constant, so only 124 finite convolutions are needed. *)
Import QArith Qabs ZArith Lqa Lia List.
Import Series27 Cone27 Wave27 D27 HNorm27 MidDefs27 MidTau27 MeshDefs32
  ListNotations.
Local Open Scope Z_scope.
Definition digits : list Z := [
  6484435; 10702822; 12960882; 13740165; 14610094; 15710841;
  16852340; 17991184; 19131457; 20272180; 21419221; 22580618;
  23762377; 24970209; 26209682; 27485853; 28803533; 30167402;
  31581999; 33051785; 34581194; 36174656; 37836627; 39571616;
  41384208; 43279085; 45261045; 47335022; 49506102; 51779541;
  54160781; 56655467; 59269463; 62008869; 64880036; 67889583;
  71044414; 74351735; 77819073; 81454292; 85265614; 89261637;
  93451356; 97844183].
Definition digit n := nth n digits 100000000.
Definition weight k := nth k MidGrid27.VV 0 - 1.
Fixpoint dot k n :=
  weight k * digit n +
  match n with O=>0 | S m=>dot (S k) m end.
Definition fee_cap n := fst (sample (Nat.min n 43)) + 44.
Definition rhs i := match i with
  | O => 1000000000000 | S n => -fee_cap n end.
Definition check i :=
  1542000000000000000 * digit i - dot O i <=? 10000000000000 * rhs i.

Lemma valid n : (n<123)%nat ->
  1542000000000000000 * digit n - dot O n <= 10000000000000 * rhs n.
Proof.
  assert (G:forallb check (seq 0 123)=true) by (vm_compute; reflexivity).
  intro H. rewrite forallb_forall in G. apply Z.leb_le. apply G,in_seq. lia.
Qed.
Lemma end_check : 154500000000000000000000000 <= dot O 123.
Proof. vm_compute;discriminate. Qed.

Local Open Scope Q_scope.
Local Notation z := inject_Z.
Local Notation M := 10000000000000000000000000.
Local Notation K := (6#5).
Definition A : ser := fun i=>z (digit i)*(1#1000000).

Lemma constant_tail i : (44<=i)%nat -> A i==100.
Proof.
  intro I. unfold A,digit. rewrite nth_overflow;[reflexivity|].
  change (44<=i)%nat. exact I.
Qed.

Lemma digit_ok i : 0<=z (digit i)<=100000000.
Proof.
  destruct (lt_dec i 44).
  - assert (G:forallb (fun n=> (0 <=? digit n) && (digit n <=? 100000000))%Z
       (seq 0 44)=true) by (vm_compute; reflexivity).
    rewrite forallb_forall in G. specialize (G i ltac:(apply in_seq;lia)).
    apply andb_prop in G as [U V]. apply Z.leb_le in U,V.
    change (z 0<=z (digit i)<=z 100000000). rewrite <- !Zle_Qle. auto.
  - pose proof (constant_tail i ltac:(lia)) as B. unfold A in B. lra.
Qed.
Lemma A_ok i : 0<=A i<=100.
Proof. unfold A. pose proof (digit_ok i). lra. Qed.

Lemma weight_le k : (k<200)%nat -> z (weight k)<=10000000000000000000*Cases27.V k.
Proof.
  intro H. pose proof (MidGrid27.v_close k H) as B. apply Qabs_Qle_condition in B.
  unfold weight,Z.sub. rewrite inject_Z_plus,inject_Z_opp. change (z 1) with 1. lra.
Qed.
Lemma prod k n : (k<200)%nat ->
  z (weight k * digit n) <= M*(Cases27.V k*A n).
Proof.
  intro H. rewrite inject_Z_mult. unfold A.
  pose proof (Qmult_le_compat_r _ _ _ (weight_le k H) (proj1 (digit_ok n))). lra.
Qed.
Definition rest k : ser := fun j=>Cases27.V (k+j)%nat.
Lemma dot_le k n : (k+n<200)%nat -> z (dot k n)<=M*mul (rest k) A n.
Proof.
  induction n as [|n IH] in k|-*; intro B.
  - cbn [dot mul]. rewrite Z.add_0_r. unfold rest. rewrite Nat.add_0_r.
    apply prod. lia.
  - assert (E:tail (rest k) ≡ rest (S k)).
    { intro i. unfold rest,tail. rewrite Nat.add_succ_r. reflexivity. }
    assert (F:rest k O=Cases27.V k) by (unfold rest;rewrite Nat.add_0_r;reflexivity).
    cbn [dot mul]. rewrite inject_Z_plus,F,
      (mul_respects _ _ E _ _ (reflexivity A) n).
    specialize (IH (S k) ltac:(lia)). pose proof (prod k (S n) ltac:(lia)). lra.
Qed.

Lemma fee_bound n : 1000000000000*fee n <= z (fee_cap n).
Proof.
  unfold fee_cap. set (k:=Nat.min n 43).
  assert (D:forall j,(k<=j)%nat -> fee j<=fee k).
  { intros j H. induction H; [apply Qle_refl|].
    pose proof (fee_decay m). pose proof (fee_pos m). lra. }
  pose proof (D n ltac:(unfold k;lia)).
  pose proof (qn_order (S k) 44 ltac:(unfold k;lia)) as X.
  change (qn 44) with 44 in X.
  pose proof (sample_ok k) as G.
  destruct (sample k) as [u v]. cbn [fst]. rewrite inject_Z_plus.
  change (z 44) with 44. lra.
Qed.

Lemma qinv : Qinv 0 ≡ sq.
Proof.
  change (mul sq one ≡ sq).
  ring.
Qed.
Lemma rhs_ok n : z (rhs n)<=1000000000000*Qinv 0 n.
Proof.
  rewrite (qinv n).
  destruct n as [|n].
  - change (1000000000000<=1000000000000*1). lra.
  - cbn [rhs]. rewrite inject_Z_opp.
    pose proof (fee_bound n) as F. unfold fee in F. lra.
Qed.
Lemma finite n : (n<123)%nat ->
  (1542#10000)*A n-mul Cases27.V A n<=Qinv 0 n.
Proof.
  intro N.
  pose proof (valid n N) as X. rewrite Zle_Qle in X.
  unfold Z.sub in X. rewrite inject_Z_plus,inject_Z_opp,!inject_Z_mult in X.
  change (z 1542000000000000000) with 1542000000000000000 in X.
  change (z 10000000000000) with 10000000000000 in X.
  pose proof (dot_le O n ltac:(lia)) as T.
  change (rest O) with Cases27.V in T.
  pose proof (rhs_ok n). unfold A at 1. lra.
Qed.

Lemma normA p n : Qabs (mul p A n)<=100*norm K (S n) p.
Proof.
  induction n as [|n IH] in p|-*.
  - cbn [norm mul]. rewrite Qabs_Qmult.
    pose proof (A_ok O) as [B C]. rewrite (Qabs_pos _ B).
    pose proof (Qmult_le_compat_r _ _ _ C (Qabs_nonneg (p O))). lra.
  - change (Qabs (p O*A (S n)+mul (tail p) A n)<=
      100*(Qabs (p O)+K*norm K (S n) (tail p))).
    eapply Qle_trans;[apply Qabs_triangle|]. rewrite Qabs_Qmult.
    pose proof (A_ok (S n)) as [B C]. rewrite (Qabs_pos _ B).
    specialize (IH (tail p)).
    pose proof (Qmult_le_compat_r _ _ _ C (Qabs_nonneg (p O))).
    pose proof (Qabs_nonneg (mul (tail p) A n)). lra.
Qed.

Lemma stable (p:ser) k i j : (k+43<=i)%nat -> (k+43<=j)%nat ->
  geom K k*Qabs (mul p A i-mul p A j) <=
  100*(norm K (S i) p + norm K (S j) p).
Proof.
  induction k as [|k IH] in p,i,j|-*; intros I J.
  - pose proof (normA p i) as X. pose proof (normA p j) as Y.
    apply Qabs_Qle_condition in X,Y.
    change (geom K 0) with 1. rewrite Qmult_1_l. apply Qabs_Qle_condition. lra.
  - destruct i as [|i], j as [|j]; try lia.
    change ((K*geom K k)*Qabs (p O*A (S i)+mul (tail p) A i-
      (p O*A (S j)+mul (tail p) A j)) <=
      100*(Qabs (p O)+K*norm K (S i) (tail p)+
          (Qabs (p O)+K*norm K (S j) (tail p)))).
    rewrite !constant_tail by lia.
    setoid_replace (p O*100+mul (tail p) A i-
      (p O*100+mul (tail p) A j))
      with (mul (tail p) A i - mul (tail p) A j) by ring.
    specialize (IH (tail p) i j ltac:(lia) ltac:(lia)).
    pose proof (Qabs_nonneg (p O)). lra.
Qed.

Lemma anchor : 1545#100<=mul Cases27.V A 123.
Proof.
  pose proof end_check as E. rewrite Zle_Qle in E.
  change (z 154500000000000000000000000) with 154500000000000000000000000 in E.
  pose proof (dot_le O 123 ltac:(lia)) as T. change (rest O) with Cases27.V in T.
  lra.
Qed.
Lemma tail_v i : (123<=i)%nat -> 1544#100<=mul Cases27.V A i.
Proof.
  intro N.
  pose proof (stable Cases27.V 80 i 123 ltac:(lia) ltac:(lia)) as F.
  assert (G:2000000<=geom K 80) by (vm_compute;discriminate).
  pose proof (Qmult_le_compat_r _ _ _ G
    (Qabs_nonneg (mul Cases27.V A i - mul Cases27.V A 123))).
  pose proof (Gauge27.v_large (S i)). pose proof (Gauge27.v_large (S 123)).
  assert (D:Qabs (mul Cases27.V A i - mul Cases27.V A 123)<=1#100) by lra.
  apply Qabs_Qle_condition in D. pose proof anchor. lra.
Qed.
Lemma tail_rhs i : (123<=i)%nat -> -(1#1000)<=Qinv 0 i.
Proof.
  intros N. pose proof (rhs_ok i) as R.
  destruct i as [|n];[lia|].
  assert (T: -(1000000000)<=z (rhs (S n))).
  { cbn [rhs]. unfold fee_cap. rewrite Nat.min_r by lia. vm_compute;discriminate. }
  lra.
Qed.
Theorem early : MeshDefs32.early.
Proof.
  exists A. split;[intro i;apply A_ok|].
  intro i. unfold val. rewrite Qmult_0_l.
  setoid_replace ((1542#10000)*A i-mul Cases27.V A i-0)
    with ((1542#10000)*A i-mul Cases27.V A i) by ring.
  destruct (lt_dec i 123) as [H|H];[apply finite;lia|].
  rewrite constant_tail by lia.
  pose proof (tail_v i ltac:(lia)). pose proof (tail_rhs i ltac:(lia)). lra.
Qed.
End MeshEarly32.

Module MeshFar32.
(* Uniform late tail.  The W datum at 199 is an upper bound, so compare
   shifted coefficients before taking absolute values. *)
Import QArith Qabs Lqa Lia.
Import Series27 Wave27 D27 HNorm27 MidDefs27 MeshDefs32 MeshSpec32.
Local Open Scope Q_scope.
Local Notation r := (150#151).
Local Notation err := (1#100000000).

Lemma weight n (p:ser) :
  geom (6#5) n * Qabs (p n) <= norm (6#5) (S n) p.
Proof.
  induction n as [|n IH] in p|-*.
  - cbn [norm geom]. lra.
  - specialize (IH (tail p)).
    change ((6#5)*geom (6#5) n*Qabs (tail p n) <=
      Qabs (p O)+(6#5)*norm (6#5) (S n) (tail p)).
    pose proof (Qabs_nonneg (p O)). lra.
Qed.

Lemma v_bound n : (138<=n)%nat -> Qabs (Cases27.V n)<=err.
Proof.
  intro N.
  assert (G:10000000000<=geom (6#5) n).
  { induction N as [|n _ IH].
    - vm_compute;discriminate.
    - cbn [geom]. lra. }
  pose proof (Qmult_le_compat_r _ _ _ G (Qabs_nonneg (Cases27.V n))).
  pose proof (weight n Cases27.V).
  pose proof (Gauge27.v_large (S n)). lra.
Qed.

Lemma unit n : 0<=geom r n<=1.
Proof. induction n; cbn [geom]; lra. Qed.

Lemma small x n : 0<=x<=1 -> geom x 138<=1#1000000000 ->
  (138<=n)%nat -> 0<=geom x n<=1#1000000000.
Proof.
  intros X G N. assert (P:forall i,0<=geom x i).
  { induction i; cbn [geom]; [lra|apply Qmult_le_0_compat;tauto]. }
  split;[apply P|].
  induction N as [|n _ IH];[exact G|]. cbn [geom].
  pose proof (P n). nra.
Qed.

Lemma residual n : (138<=n)%nat ->
  Qabs (W 6%nat n - (1#2)*geom r n)<=3#1000000000.
Proof.
  intro N.
  pose proof (small (247#300) n ltac:(lra) ltac:(vm_compute;discriminate) N) as A.
  pose proof (small (2#3) n ltac:(lra) ltac:(vm_compute;discriminate) N) as B.
  pose proof (small (4#5) n ltac:(lra) ltac:(vm_compute;discriminate) N) as C.
  pose proof (unit n) as U.
  assert (E:forall j,geom 1 j==1).
  { induction j;[reflexivity|cbn [geom];rewrite IHj;ring]. }
  destruct n as [|n];[lia|].
  unfold W,dilate,add,adj. change (b6 6) with true.
  rewrite (const_mul _ _ _). unfold scale,sub,add,opp.
  rewrite !MidGrid27.disk_at,E.
  apply Qabs_Qle_condition. nra.
Qed.

Lemma w_bound j d : (138<=j)%nat ->
  Qabs (W 6%nat (j+d)%nat-geom r d*W 6%nat j)<=err.
Proof.
  intro N. pose proof (residual j N) as A.
  pose proof (residual (j+d)%nat ltac:(lia)) as B.
  rewrite geom_plus in B. pose proof (unit d).
  apply Qabs_Qle_condition in A,B. apply Qabs_Qle_condition. nra.
Qed.

(* When j=199 and m=62, every coefficient being compared has index
   at least j-m+1=138.  Take c=0 for V and c=r^d for W. *)
Lemma compare_shift (p:ser) c d :
  (forall n, (138<=n)%nat -> Qabs (p (n+d)%nat-c*p n)<=err) ->
  forall m j (A:ser), (137+m<=j)%nat ->
  (forall n, Qabs (A n)<=40) -> (forall n,(m<=n)%nat -> A n==0) ->
  Qabs (mul A p (j+d)%nat-c*mul A p j)<=qn m*40*err.
Proof.
  intros P m. induction m as [|m IH]; intros j A J B Z.
  - assert (E:A ≡ (fun _=>0)) by (intro n; apply Z; lia).
    assert (D:forall n,mul A p n==0).
    { intro n. rewrite (mul_respects _ _ E _ _ (reflexivity p) n).
      apply zero_mul. }
    rewrite !D,qn0. apply Qabs_Qle_condition. lra.
  - destruct j as [|j];[lia|].
    specialize (IH j (tail A) ltac:(lia) (fun n=>B (S n))
      ltac:(intros n H;unfold tail;apply Z;lia)).
    specialize (P (S j) ltac:(lia)).
    assert (U: Qabs (A O*(p (S j+d)%nat-c*p (S j)))<=40*err).
    { rewrite Qabs_Qmult. apply Qmult_le_compat_nonneg;
      split;[apply Qabs_nonneg|apply B|apply Qabs_nonneg|exact P]. }
    apply Qabs_Qle_condition in U,IH. rewrite qnS.
    apply Qabs_Qle_condition.
    change (-((1+qn m)*40*err)<=
      A O*p (S j+d)%nat+mul (tail A) p (j+d)%nat-
      c*(A O*p (S j)+mul (tail A) p j)<=(1+qn m)*40*err).
    lra.
Qed.

Lemma vA A d : short A ->
  Qabs (mul Cases27.V A (199+d)%nat)<=1#10000.
Proof.
  intros [B [Z _]].
  assert (M:forall x:Q,x-0==x) by (intro x;ring).
  assert (F:forall n,(138<=n)%nat ->
    Qabs (Cases27.V (n+d)%nat-0*Cases27.V n)<=err).
  { intros n N. rewrite Qmult_0_l,M. apply v_bound; lia. }
  pose proof (compare_shift _ _ _ F 62%nat 199%nat A ltac:(lia) B Z) as U.
  rewrite Qmult_0_l,M, (comm A Cases27.V _) in U.
  eapply Qle_trans;[exact U|vm_compute;discriminate].
Qed.

Lemma wA A d : short A ->
  mul (W 6) A (199+d)%nat<=4002#1000.
Proof.
  intros [B [Z R]].
  pose proof (compare_shift (W 6) (geom r d) d (fun n=>w_bound n d)
    62%nat 199%nat A ltac:(lia) B Z) as U.
  rewrite (comm A (W 6) _), (comm A (W 6) _) in U.
  assert (E:qn 62*40*err<=1#1000) by (vm_compute;discriminate).
  apply Qabs_Qle_condition in U.
  pose proof (unit d) as [D1 D2].
  pose proof (mul_le_l _ _ _ D1 R). lra.
Qed.

Theorem far : MeshSpec32.far.
Proof.
  intros A t h i H B I.
  pose proof H as [_ [Z _]].
  unfold val. rewrite (Z i ltac:(lia)).
  set (d:=(i-199)%nat).
  assert (E:i=(199+d)%nat) by (unfold d;lia).
  rewrite E.
  pose proof (vA A d H) as V. apply Qabs_Qle_condition in V.
  pose proof (mul_le_l _ _ _ (proj1 B) (wA A d H)). lra.
Qed.
End MeshFar32.

Module MeshMasks32.
Import QArith ZArith Lqa Lia List.
Import Series27 Transfer27 Low27 Marks32 Series32 Laws32 Rates32 MeshDefs32.
Local Notation c := constant.
Local Notation q := inject_Z.
Local Open Scope Z_scope.

(* Sixteenths, as in fib32launch.py, extended to all legal inputs.
   The only changes from the original table are on these D/R chains
   (each row ends below 94 or in an earlier row):
        96 -> 76; 100 -> 78; 106 -> 78; 108 -> 84; 112 -> 88;
        288 -> 220 -> 168 -> 130 -> 96; 226 -> 168;
        208 -> 160 -> 124 -> 96; 136 -> 106; 144 -> 112.
   These inputs are therefore all omitted in the increasing induction
   of fib32pressure_band.states.  Its buckets and their transitions,
   all M inputs and all x>=2000 keep the old values.  The extension
   gives low_cost from legal alone (the old default failed at 96).
   The proof checks the extended table directly, without assuming the
   original D/R convex hull or any restriction to reachable buckets. *)
Definition fee (x:Z) :=
  if (2000 <=? x) then 960 else
  match x with
  | 94 => 637
  | 96 => 672
  | 100 => 736
  | 106 => 832
  | 108 => 864
  | 112 => 928
  | 120 => 651
  | 124 => 697
  | 130 => 713
  | 136 => 855
  | 144 => 954
  | 150 => 851
  | 156 => 674
  | 160 => 715
  | 162 => 691
  | 166 => 913
  | 168 => 731
  | 174 => 943
  | 196 => 882
  | 202 => 899
  | 204 => 698
  | 208 => 733
  | 210 => 715
  | 216 => 938
  | 220 => 758
  | 226 => 774
  | 256 => 905
  | 264 => 923
  | 268 => 723
  | 274 => 740
  | 276 => 740
  | 282 => 757
  | 288 => 778
  | 336 => 929
  | 348 => 956
  | 352 => 740
  | 360 => 758
  | 364 => 766
  | 370 => 783
  | 372 => 784
  | 378 => 801
  | 480 => 785
  | 492 => 812
  | 498 => 829
  | 636 => 813
  | 642 => 830
  | 652 => 841
  | 658 => 858
  | 660 => 859
  | 666 => 876
  | 844 => 842
  | 850 => 859
  | 852 => 860
  | 858 => 877
  | 864 => 863
  | 876 => 890
  | 882 => 907
  | 1120 => 864
  | 1128 => 882
  | 1132 => 891
  | 1138 => 908
  | 1140 => 909
  | 1146 => 926
  | 1164 => 922
  | 1170 => 939
  | 1488 => 887
  | 1500 => 914
  | 1504 => 915
  | 1506 => 931
  | 1512 => 932
  | 1516 => 942
  | 1522 => 959
  | 1524 => 959
  | 1548 => 955
  | 1980 => 919
  | 1986 => 936
  | 1996 => 947
  | _ => 960
  end.
Definition qx x := (q (fee x)*(1#16))%Q.

Lemma fee_late x : 2000<=x -> fee x=960.
Proof. intro X. unfold fee. rewrite (proj2 (Z.leb_le _ _) X). reflexivity. Qed.

Definition mode_check x y b t :=
  (x mod 6 =? 2) ||
  ((b <=? fee x) && (964*(fee x-b) <=? 1000*(fee y-t))).
Definition scans n :=
  let x:=8*n-2 in
  mode_check (8*n-4) (6*n) 0 0 &&
  mode_check (8*n) (6*n+4) 651 635 &&
  mode_check (8*n+2) (6*n) 0 (-16) &&
  ((x mod 6 =? 2) || ((x <? 150) && negb (x =? 94)) ||
   (25*(fee x-637) <=? 8*(12*(x+4)-1176))).

Lemma finite_check n : 0<=n<334 -> scans n=true.
Proof.
  assert (E:forallb (fun i=>scans (Z.of_nat i)) (seq 0 334)=true)
    by (vm_compute;reflexivity).
  intro H. rewrite forallb_forall in E.
  specialize (E (Z.to_nat n) ltac:(apply in_seq;lia)).
  rewrite Z2Nat.id in E by lia. exact E.
Qed.

Lemma checks n : 0<=n ->
  mode_check (8*n-4) (6*n) 0 0=true /\
  mode_check (8*n) (6*n+4) 651 635=true /\
  mode_check (8*n+2) (6*n) 0 (-16)=true /\
  (legal (8*n-2) -> 25*(fee (8*n-2)-637)<=8*(12*((8*n-2)+4)-1176)).
Proof.
  intro H. destruct (Z_lt_ge_dec n 334).
  - pose proof (finite_check n ltac:(lia)) as E. unfold scans in E.
    repeat rewrite Bool.andb_true_iff in E.
    destruct E as [[[D F] G] M]. split;[exact D|]. split;[exact F|]. split;[exact G|].
    intros [_ [X Y]]. specialize (Y ltac:(lia)).
    rewrite !Bool.orb_true_iff,Bool.andb_true_iff,Z.eqb_eq,Z.ltb_lt,
      Bool.negb_true_iff,Z.eqb_neq,Z.leb_le in M. lia.
  - unfold mode_check. repeat rewrite fee_late by lia.
    repeat split; try (rewrite Bool.orb_true_r;reflexivity);lia.
Qed.

Lemma fee_small x : 0<=x<2000 -> 637<=fee x<=960.
Proof.
  assert (E:forallb (fun i=>let y:=fee (Z.of_nat i) in
    (637<=?y) && (y<=?960)) (seq 0 2000)=true) by (vm_compute;reflexivity).
  intro H. rewrite forallb_forall in E.
  specialize (E (Z.to_nat x) ltac:(apply in_seq;lia)).
  rewrite Z2Nat.id in E by lia. rewrite Bool.andb_true_iff,!Z.leb_le in E. exact E.
Qed.
Lemma bounds x : 637<=fee x<=960.
Proof.
  destruct (Z_lt_ge_dec x 2000);[|rewrite fee_late by lia;lia].
  destruct x; [apply fee_small;lia|apply fee_small;lia|change (637<=960<=960);lia].
Qed.
Lemma cheap x : legal x -> 864<=16*x-fee x.
Proof.
  intros [A [B C]].
  destruct (Z_lt_ge_dec x 114);[|pose proof (bounds x);lia].
  assert (E:forallb (fun i=>let k:=Z.of_nat i+94 in
    (k mod 6 =? 2) || (k mod 2 =? 1) || ((k mod 8 =? 6) && negb (k =? 94)) ||
    (864 <=? 16*k-fee k)) (seq 0 20)=true) by (vm_compute;reflexivity).
  rewrite forallb_forall in E. specialize (E (Z.to_nat (x-94)) ltac:(apply in_seq;lia)).
  replace (Z.of_nat (Z.to_nat (x-94))+94) with x in E by lia.
  rewrite !Bool.orb_true_iff,Bool.andb_true_iff,!Z.eqb_eq,Bool.negb_true_iff,
    Z.eqb_neq,Z.leb_le in E. lia.
Qed.

Local Opaque fee.
Local Open Scope Q_scope.

Lemma sub_z i j : q (i-j) == q i-q j.
Proof. unfold Z.sub. rewrite inject_Z_plus,inject_Z_opp. reflexivity. Qed.

Lemma range x : 39<=qx x<=60.
Proof.
  destruct (bounds x) as [A B].
  apply qle in A. apply qle in B.
  change (q 637) with 637 in A. change (q 960) with 960 in B.
  unfold qx. lra.
Qed.
Lemma fresh x : (2000<=x)%Z -> qx x == 60.
Proof. intro X. unfold qx. rewrite fee_late by exact X. reflexivity. Qed.
Lemma low_cost x : legal x -> 54<=q x-qx x.
Proof.
  intro X. pose proof (qle _ _ (cheap x X)) as V.
  rewrite sub_z,inject_Z_mult in V. change (q 864) with 864 in V.
  change (q 16) with 16 in V. unfold qx. lra.
Qed.

Lemma mode_ok {x y b t} : legal x -> mode_check x y b t=true ->
  q b*(1#16)<=qx x /\ q t*(1#16)+(964#1000)*(qx x-q b*(1#16))<=qx y.
Proof.
  intros [_ [X _]] V. unfold mode_check in V.
  rewrite Bool.orb_true_iff,Bool.andb_true_iff,Z.eqb_eq,!Z.leb_le in V.
  destruct V as [V|[A B]]; [lia|].
  apply qle in A. apply qle in B.
  rewrite !inject_Z_mult,!sub_z in B. change (q 964) with 964 in B.
  change (q 1000) with 1000 in B. unfold qx. lra.
Qed.

Lemma Mprice x n : legal x -> (8*n+2=x+4)%Z ->
  (637#16)<=qx x /\ (25#8)*(qx x-(637#16))<=(3#4)*q (x+4)%Z-(1176#16).
Proof.
  intros X N. assert (E:x=(8*n-2)%Z) by lia. subst x.
  pose proof X as A. destruct A as [A _].
  destruct (checks n ltac:(lia)) as [_ [_ [_ M]]].
  specialize (M X). apply qle in M.
  rewrite !inject_Z_mult,!sub_z,inject_Z_mult in M.
  change (q 25) with 25 in M. change (q 637) with 637 in M.
  change (q 8) with 8 in M. change (q 12) with 12 in M.
  change (q 1176) with 1176 in M.
  pose proof (qle _ _ (proj1 (bounds (8*n-2)))) as B.
  change (q 637) with 637 in B. unfold qx. lra.
Qed.

Definition base u f := (2<f)%nat /\
  forall k j, (k<6)%nat -> (f<=S j)%nat -> pr u (mask Series32.J k) j<=0.
Definition charge E:= E=zero \/ E=ER 0 \/ E=ER 1.

Lemma ps u p r j : pr u (sub p r) j == pr u p j-pr u r j.
Proof.
  assert (E:pr u (sub p r) ≡ sub (pr u p) (pr u r)) by (unfold pr;ring).
  exact (E j).
Qed.
Lemma pn u p j : pr u (opp p) j == - pr u p j.
Proof.
  assert (E:pr u (opp p) ≡ opp (pr u p)) by (unfold pr;ring).
  exact (E j).
Qed.
Lemma pz u j : pr u zero j == 0.
Proof. assert (E:pr u zero ≡ zero) by (unfold pr;ring). rewrite (E j). destruct j; reflexivity. Qed.
Lemma px u b p j : pr u (mul (c b) p) j == b*pr u p j.
Proof.
  assert (E:pr u (mul (c b) p) ≡ mul (c b) (pr u p)) by (unfold pr;ring).
  rewrite (E j),(const_mul _ _ j). reflexivity.
Qed.
Lemma pc u b j : pr u (c b) j == b*pr u one j.
Proof.
  rewrite <- px. apply pr_eq. ring.
Qed.
Lemma pa u b j : pr u (mul a (c b)) j == b*pr u a j.
Proof.
  rewrite <- px. apply pr_eq. ring.
Qed.

Lemma signs u f j : base u f -> (f<=S j)%nat ->
   pr u one j<=0 /\ (964#1000)*pr u one j<=pr u a j /\
   pr u a j<=(3#10)*pr u one j /\ (25#8)*pr u (diff a) j<=pr u a j /\
   pr u (ER 0) j<=0 /\ pr u (ER 0) j<=pr u (ER 1) j /\
   -pr u (ER 1) j-pr u one j<=0 /\
   (635#16)*pr u one j-(651#16)*pr u a j-pr u (ER 0) j<=0.
Proof.
  intros [_ H] F.
  pose proof (H 0%nat j ltac:(lia) F) as T.
  pose proof (H 1%nat j ltac:(lia) F) as X.
  pose proof (H 2%nat j ltac:(lia) F) as Y.
  pose proof (H 3%nat j ltac:(lia) F) as U.
  pose proof (H 4%nat j ltac:(lia) F) as V.
  cbn [mask] in T,X,Y,U,V.
  rewrite ps,ps,pc,px in T. rewrite ps,pc in X. rewrite ps,pn in Y.
  rewrite ps,px in U. rewrite ps,pc in V.
  repeat split; lra.
Qed.

Theorem slope u f j : base u f -> (f<=S j)%nat -> pr u (diff a) j<=0.
Proof.
  intros B F. destruct (signs u f j B F) as (Z & _ & V & U & _). lra.
Qed.

Lemma lin_direct z p e x y b t : z<=0 -> (964#1000)*z<=p ->
  t*z-b*p-e<=0 -> b<=x -> t+(964#1000)*(x-b)<=y ->
  y*z-x*p-e<=0.
Proof.
  intros Z P T X Y.
  pose proof (Qmult_le_compat_r _ _ (x-b) P ltac:(lra)).
  pose proof (Qmult_le_compat_r _ _ (-z) Y ltac:(lra)).
  lra.
Qed.

Theorem direct_prev u f x y E j : base u f -> legal x -> hop (x+4) y E ->
  (f<=S j)%nat -> pr u (c (qx y)-a*c (qx x)-E)%fps j<=0.
Proof.
  intros B X H F.
  destruct (signs u f j B ltac:(lia)) as (Z & A & _ & _ & _ & _ & Y & T).
  rewrite ps,ps,pc,pa.
  assert (I:(94<=x)%Z) by apply X.
  remember (x+4)%Z as z. destruct H as [n|n l D].
  - destruct (checks n ltac:(lia)) as [K _].
    replace (8*n-4)%Z with x in K by lia.
    destruct (mode_ok X K) as [R S].
    rewrite pz. eapply lin_direct; [exact Z|exact A| |exact R|exact S].
    change (q 0) with 0. lra.
  - destruct (checks n ltac:(lia)) as [_ [K [G _]]].
    destruct (Z.eq_dec l 0) as [W|W].
    + subst l. replace (8*n)%Z with x in K by lia.
      replace (6*n+4-4*0)%Z with (6*n+4)%Z by lia.
      destruct (mode_ok X K) as [R S].
      eapply lin_direct; [exact Z|exact A| |exact R|exact S].
      change (q 0) with 0. change (q 635) with 635. change (q 651) with 651. lra.
    + assert (l=1%Z) by lia. subst l. replace (8*n+2)%Z with x in G by lia.
      replace (6*n+4-4*1)%Z with (6*n)%Z by lia.
      destruct (mode_ok X G) as [R S].
      eapply lin_direct; [exact Z|exact A| |exact R|exact S].
      change (q 0) with 0. change (q 1) with 1. change (q (-16)) with (-16). lra.
Qed.

Lemma shifted u f E j : base u f -> charge E -> (f<=j)%nat ->
  pr u (L*ER 0)%fps j<=pr u (L*E)%fps j.
Proof.
  intros B C F. destruct j as [|j]; [destruct B;lia|].
  destruct (signs u f j B F) as (_ & _ & _ & _ & N & R & _).
  rewrite !pr_l. destruct C as [->|[->| ->]]; [rewrite pz;exact N|apply Qle_refl|exact R].
Qed.

Lemma Msign u f E j : base u f -> charge E -> (f<=j)%nat ->
   (1176#16)*pr u (diff a) j-(637#16)*pr u a j-pr u (diff a*J)%fps j
    -pr u (L*EM)%fps j+60*pr u L j-pr u (L*E)%fps j<=0.
Proof.
  intros B C F. pose proof (shifted u f E j B C F) as V.
  pose proof (proj2 B 5%nat j ltac:(lia) ltac:(lia)) as M.
  cbn [mask] in M. rewrite ps,pr_add,ps,ps,ps,!px in M. lra.
Qed.

Theorem firstM u f x n E j : base u f -> legal x -> (8*n+2=x+4)%Z ->
  charge E -> (f<=j)%nat ->
  pr u (c ((3#4)*q (x+4)%Z)*diff a-diff a*J-L*EM-a*c (qx x)+c 60*L-L*E)%fps j<=0.
Proof.
  intros B X N C F.
  pose proof (Msign u f E j B C F) as T.
  pose proof (slope u f j B ltac:(lia)) as G.
  destruct (signs u f j B ltac:(lia)) as (_ & _ & _ & U & _).
  destruct (Mprice x n X N) as [R S].
  pose proof (Qmult_le_compat_r _ _ (qx x-(637#16)) U ltac:(lra)).
  pose proof (Qmult_le_compat_r _ _ (-pr u (diff a) j) S ltac:(lra)).
  rewrite ps,pr_add,ps,ps,ps,!px,pa. lra.
Qed.

Theorem appendM u f (y:Q) E j : base u f -> 800<=y -> charge E -> (f<=j)%nat ->
  pr u (c y*diff a-diff a*J-L*EM-c 60+c 60*L-L*E)%fps j<=0.
Proof.
  intros B Y C F.
  pose proof (Msign u f E j B C F) as T.
  destruct (signs u f j B ltac:(lia)) as (Z & _ & V & U & _).
  pose proof (Qmult_le_compat_r _ _ (-pr u (diff a) j) Y ltac:(lra)).
  rewrite ps,pr_add,ps,ps,ps,!px,pc. lra.
Qed.
End MeshMasks32.

(* The same tariff at a certified mesh cell and after the cut at u=5000.
   The latter uses the first active index as a witness; the former
   already knows the mask inequalities at the current index. *)
Module PriceStep32.
Import Individual62.
Import Lia ZArith QArith Lqa List.
Import Star27 Machine32 Init32 Clock32 Marks32 ListNotations.
Import Series27 Transfer27 Birth27 Low27 Cone27 Window27 Trace32.
Local Notation q := inject_Z.
Local Notation cst := constant.
Local Open Scope Q_scope.

Import Series32.
Local Open Scope Z_scope.

Import Laws32.
Import Levels32.
Import Rates32 Ledger32.
Local Open Scope Q_scope.

Import Mix32.
Local Notation p := MeshMasks32.qx.
Lemma minus_pr u p s j : pr u (p-s)%fps j == pr u p j - pr u s j.
Proof.
  assert (E:(pr u (p-s)%fps ≡ pr u p - pr u s)%fps) by (unfold pr; ring). exact (E j).
Qed.
Lemma allowed z y E : hop z y E -> qualifies E.
Proof.
  intros H0. destruct H0 as [|n l A].
  - now left.
  - assert (l=0%Z \/ l=1%Z) as H1 by lia. destruct H1; subst l; [right;left|right;right]; reflexivity.
Qed.

Lemma moved {Reg i x z y E u j v f} :
  MeshMasks32.base u f -> (f<=S j)%nat -> active Reg u j ->
  (i=cold -> z=(x+4)%Z /\ legal x) ->
  hop z y E -> enter i cold y ->
  due (required p Reg) (beginning i x) u j v ->
  pr u (tagfee p y) j<=v+pr u E j.
Proof.
  intros K D Ac C0 F [Y R] G.
  assert (I0:i=cold \/ i<>cold) by (destruct i; [left|right|right]; congruence).
  destruct I0 as [I0|I0].
  - destruct (C0 I0) as [Z X]. subst i z.
    specialize (G (pr u (a*tagfee p x)%fps j) eq_refl).
    pose proof (MeshMasks32.direct_prev _ _ _ _ _ _ K X F D) as T.
    rewrite !minus_pr in T. unfold tagfee in *. lra.
  - assert (P:beginning i x=bare_stage) by (destruct i; [congruence|reflexivity|reflexivity]).
    rewrite P in G. specialize (G (pr u (cst 60-E)%fps j)).

    assert (M:required p Reg bare_stage u j (pr u (cst 60-E)%fps j)).
    { split; [exact Ac|exists E; split; [eapply allowed; exact F|reflexivity]]. }
    specialize (G M). rewrite minus_pr in G.
    assert (T:tagfee p y ≡ cst 60).
    { unfold tagfee. now rewrite (MeshMasks32.fresh _ (R I0)). }
    rewrite (pr_eq _ _ _ T j). lra.
Qed.
Lemma pay_M u j z E s v :
  pr u (cst ((3#4)*q z)*diff a-diff a*J-L*EM-s+cst 60*L-L*E)%fps (S j)<=0 ->
  pr u s (S j)<=v ->
  pr u (cst 60-E)%fps j<=v+pr u (bare_cost z) (S j).
Proof.
  intros H0 K.
  assert (T:(cst ((3#4)*q z)*diff a-diff a*J-L*EM-s+cst 60*L-L*E
    ≡ L*(cst 60-E)-s-bare_cost z)%fps) by (unfold bare_cost; ring).
  rewrite (pr_eq _ _ _ T _), !minus_pr in H0.
  rewrite pr_l in H0. lra.
Qed.

Lemma dropped {Reg i x n u j v f} :
  MeshMasks32.base u f -> (f<=S j)%nat ->
  (i=cold -> (8*n+2=x+4)%Z /\ legal x) ->
  (i<>cold -> (3200<=3*(8*n+2))%Z) ->
  due (required p Reg) (beginning i x) u (S j) v ->
  due (required p Reg) bare_stage u j (v+pr u (bare_cost (8*n+2)) (S j)).
Proof.
  intros K D C0 V G w [Ac [E [F W]]]. subst w.
  assert (I0:i=cold \/ i<>cold) by (destruct i; [left|right|right]; congruence).
  destruct I0 as [I0|I0].
  - destruct (C0 I0) as [Z X]. subst i.
    eapply pay_M with (s:=(a*tagfee p x)%fps).
    + rewrite Z. exact (MeshMasks32.firstM _ _ _ _ _ (S j) K X Z F ltac:(lia)).
    + exact (G _ eq_refl).
  - assert (P:beginning i x=bare_stage) by (destruct i; [congruence|reflexivity|reflexivity]).
    rewrite P in G. eapply pay_M with (s:=cst 60).
    + apply (MeshMasks32.appendM _ _ _ _ _ K); [|exact F|lia].
      pose proof (qle _ _ (V I0)) as Y. rewrite inject_Z_mult in Y. change (q 3) with 3 in Y.
      change (q 3200) with 3200 in Y. lra.

    + assert (Q0:(cst 60-zero ≡ cst 60)%fps) by ring.
      rewrite <- (pr_eq _ _ _ Q0 _). apply G. split.
      * destruct Ac as [g [B L0]]. exists g; split; auto; lia.
      * exists zero; split; [now left|reflexivity].
Qed.

Lemma settle {x i u wait v z y Reg} :
  0<=z+pr u (diff (axis wait)*tagfee p x)%fps (S i)-y ->
  due (required p Reg) (recorded x) u (S i) v ->
  due (required p Reg) (origin wait x) u i (v-y+z).
Proof.
  intros B V. set (c:=tagfee p x) in *.
  specialize (V (pr u c (S i)) eq_refl).
  assert (T:pr u (diff (axis wait)*c)%fps ≡
    (pr u c-L*pr u (axis wait*c)%fps)%fps) by (unfold pr,diff; ring).
  rewrite (T (S i)) in B. unfold sub,add,opp in B. rewrite (delay_mul _ (S i)) in B.
  cbn [delay] in B. destruct wait; cbn [origin axis] in *; intros w W; cbn [required] in W; subst w; fold c.
  - assert (Q0:(one*c ≡ c)%fps) by ring. rewrite (pr_eq u _ _ Q0 i) in B. lra.
  - lra.
Qed.

Lemma fresh_cost U x u j : Pass U -> (2000<=x)%Z ->
  pr u (tagfee p x) j<=pr u (cst 60+cst 100000*U)%fps j.
Proof.
  intros P Y. rewrite pr_add.
  assert (T:tagfee p x ≡ cst 60) by (unfold tagfee;now rewrite (MeshMasks32.fresh _ Y)).
  rewrite (pr_eq _ _ _ T j).
  assert (0<=pr u (cst 100000*U)%fps j).
  { apply (pass_eq (U*cst 100000)%fps); [ring|]. apply pass_mul; [exact P|apply const_pos; lra]. }
  lra.
Qed.
End PriceStep32.
