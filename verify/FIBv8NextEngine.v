(* #32. The transition graph and row interface. *)
From Coq Require ZArith QArith Lia List Bool Qabs Lqa Morphisms Uint63.
From BusyCoq Require Individual62.
From BusyCoq Require Import FIBv8Scan FIBv8NextScan FIBv8NextMesh FIBv8NextTail FIBv8Root.

Module BandGraph32.
Import ZArith QArith Lia List Bool.
Import Series27 Transfer27 Marks32 Laws32 BandGraphDefs32 ListNotations.
Local Open Scope Z_scope.

(* Each vertex groups entries with the same price in an interval.
   Its left endpoint and its minimum M entry are independent bounds.
   The last vertex also covers the entire unbounded tail. *)
Definition vertices := [
  Node 94 637 94 [];
  Node 120 651 0 [(0,1)%nat];
  Node 150 851 150 [];
  Node 156 674 0 [(1,0)%nat];
  Node 162 691 0 [(1,2)%nat];
  Node 166 913 166 [];
  Node 174 943 174 [];
  Node 190 960 190 [];
  Node 196 882 0 [(2,0)%nat];
  Node 202 899 0 [(2,2)%nat];
  Node 204 698 0 [(3,0)%nat];
  Node 210 715 0 [(3,2)%nat];
  Node 214 960 214 [(6,2)%nat;(6,0)%nat];
  Node 216 938 0 [(5,1)%nat];
  Node 256 905 0 [(8,1)%nat];
  Node 264 923 0 [(9,1)%nat];
  Node 268 723 0 [(10,0)%nat];
  Node 270 960 270 [(12,1)%nat;(12,2)%nat;(12,0)%nat];
  Node 274 740 0 [(10,2)%nat;(11,0)%nat];
  Node 282 757 0 [(11,2)%nat];
  Node 336 929 0 [(14,1)%nat];
  Node 348 956 0 [(15,0)%nat];
  Node 352 740 0 [(16,1)%nat];
  Node 354 960 358 [(15,2)%nat;(17,1)%nat;(17,2)%nat;(17,0)%nat;(20,2)%nat;(20,0)%nat;(21,0)%nat];
  Node 360 758 0 [(18,1)%nat];
  Node 364 766 0 [(18,0)%nat];
  Node 370 783 0 [(18,2)%nat];
  Node 372 784 0 [(19,0)%nat];
  Node 378 801 0 [(19,2)%nat];
  Node 466 960 478 [(21,2)%nat;(23,1)%nat;(23,2)%nat;(23,0)%nat];
  Node 480 785 0 [(25,1)%nat];
  Node 492 812 0 [(27,0)%nat];
  Node 498 829 0 [(27,2)%nat];
  Node 616 960 622 [(23,2)%nat;(29,1)%nat;(29,2)%nat;(29,0)%nat];
  Node 636 813 0 [(30,0)%nat];
  Node 642 830 0 [(30,2)%nat];
  Node 652 841 0 [(31,0)%nat];
  Node 658 858 0 [(31,2)%nat];
  Node 660 859 0 [(32,0)%nat];
  Node 666 876 0 [(32,2)%nat];
  Node 814 960 814 [(33,1)%nat;(33,2)%nat;(33,0)%nat];
  Node 844 842 0 [(34,0)%nat];
  Node 850 859 0 [(34,2)%nat];
  Node 852 860 0 [(35,0)%nat];
  Node 858 877 0 [(35,2)%nat];
  Node 864 863 0 [(36,1)%nat];
  Node 876 890 0 [(38,0)%nat];
  Node 882 907 0 [(38,2)%nat];
  Node 1080 960 1086 [(40,1)%nat;(40,2)%nat;(40,0)%nat];
  Node 1120 864 0 [(41,1)%nat];
  Node 1128 882 0 [(42,1)%nat];
  Node 1132 891 0 [(43,0)%nat];
  Node 1138 908 0 [(43,2)%nat];
  Node 1140 909 0 [(44,0)%nat];
  Node 1146 926 0 [(44,2)%nat];
  Node 1164 922 0 [(46,0)%nat];
  Node 1170 939 0 [(46,2)%nat];
  Node 1438 960 1438 [(48,1)%nat;(48,2)%nat;(48,0)%nat;(54,2)%nat;(55,2)%nat];
  Node 1488 887 0 [(49,1)%nat];
  Node 1500 914 0 [(50,0)%nat];
  Node 1504 915 0 [(51,1)%nat];
  Node 1506 931 0 [(50,2)%nat];
  Node 1512 932 0 [(52,1)%nat];
  Node 1516 942 0 [(53,0)%nat];
  Node 1522 959 0 [(53,2)%nat;(54,0)%nat];
  Node 1548 955 0 [(55,0)%nat];
  Node 1912 960 1918 [(48,2)%nat;(57,1)%nat;(57,2)%nat;(57,0)%nat];
  Node 1980 919 0 [(58,0)%nat];
  Node 1986 936 0 [(58,2)%nat];
  Node 1996 947 0 [(59,0)%nat];
  Node 2002 960 2002 [(57,1)%nat;(57,2)%nat;(57,0)%nat;(59,2)%nat;(61,2)%nat;(61,0)%nat;(63,1)%nat;(64,2)%nat;(64,0)%nat;(66,1)%nat;(66,2)%nat;(66,0)%nat;(68,2)%nat;(68,0)%nat;(69,1)%nat];
  Node 2664 960 2664 [(70,3)%nat];
  Node 3548 960 3548 [(70,3)%nat;(71,3)%nat];
  Node 4726 960 4726 [(71,3)%nat;(72,3)%nat];
  Node 6296 960 6296 [(72,3)%nat;(73,3)%nat;(74,3)%nat]
].

Definition valid x := (94 <=? x) && ((x mod 6 =? 0) || (x mod 6 =? 4)) &&
   (negb (x mod 8 =? 6) || (x =? 94) || (150 <=? x)).
Fixpoint keep n x :=
  match n with
  | O => true
  | S k =>
    if 2000 <=? x then true else
    let z:=x+4 in let r:=z mod 8 in
    if r =? 2 then true else
    let y:=6*(z/8)+(if r =? 4 then 4 else 0) in
    valid y && keep k y
  end.
Definition ok x := valid x && keep 16 x.
Fixpoint last_key x w i best (vs:list vertex) :=
  match vs with
  | [] => best
  | a::tl => if x <? lo a then best else
     last_key x w (S i) (if w =? fee a then i else best) tl
  end.
Definition key x := if 6296 <=? x then 74%nat else
  last_key x (MeshMasks32.fee x) O O vertices.
Definition g := Graph vertices (fun x => ok x=true) key.

Definition fields x :=
  let v:=atx g x in
  Nat.ltb (key x) 75 && (94 <=? lo v) && (lo v <=? x) &&
  Bool.eqb (2000 <=? lo v) (2000 <=? x) &&
  (fee v =? MeshMasks32.fee x).
Definition hits x y m :=
  existsb (fun r => Nat.eqb (fst r) (key y) &&
    (Nat.eqb (snd r) m || Nat.eqb (snd r) 3)) (links (atx g x)).
Definition move x y m := negb (ok x && valid y) || (ok y && hits x y m).
Definition end_ok x :=
  negb (ok x) || ((0 <? sink (atx g x)) && (sink (atx g x) <=? x)).
Definition row n :=
  move (8*n-4) (6*n) O && move (8*n) (6*n+4) 1%nat &&
  move (8*n+2) (6*n) 2%nat && end_ok (8*n-2).

Lemma test_fields : forallb (fun i=> let x:=Z.of_nat i in negb (ok x) || fields x)
  (seq 0 6296)=true.
Proof. Time vm_compute. reflexivity. Qed.
Lemma test_edges : forallb (fun i=>row (Z.of_nat i)) (seq 0 1050)=true.
Proof. Time vm_compute. reflexivity. Qed.

End BandGraph32.

Module BandGraphProof32.
Import ZArith QArith Lia List Bool.
Import Series27 Transfer27 Marks32 Laws32 BandGraphDefs32 ListNotations.
Import BandGraph32.
Local Open Scope Z_scope.
Lemma valid_spec x : valid x=true <-> legal x.
Proof.
  unfold valid, legal. rewrite !andb_true_iff, !orb_true_iff, negb_true_iff,
    !Z.leb_le, !Z.eqb_eq, Z.eqb_neq. lia.
Qed.
Lemma big_key x : 6296<=x -> key x=74%nat.
Proof. intros H. unfold key. rewrite (proj2 (Z.leb_le _ _) H). reflexivity. Qed.
Lemma big_node x : 6296<=x ->
  atx g x=Node 6296 960 6296 [(72,3)%nat;(73,3)%nat;(74,3)%nat].
Proof.
  intro H. unfold atx. change (idx g x) with (key x).
  rewrite big_key by lia. reflexivity.
Qed.

Lemma admissible x : ok x=true -> legal x.
Proof. unfold ok. rewrite andb_true_iff, valid_spec. tauto. Qed.
Lemma high x : 2000<=x -> legal x -> ok x=true.
Proof.
  intros H L. unfold ok. rewrite (proj2 (valid_spec _) L).
  assert (A:forall n, keep n x=true).
  { intros [|n]; [reflexivity|]. cbn [keep]. rewrite (proj2 (Z.leb_le _ _) H). reflexivity. }
  now rewrite A.
Qed.
Local Opaque key atx MeshMasks32.fee keep.
Lemma info x : ok x=true ->
  (key x<75)%nat /\ 94<=lo (atx g x)<=x /\
  (2000<=lo (atx g x) <-> 2000<=x) /\ fee (atx g x)=MeshMasks32.fee x.
Proof.
  intro A. destruct (admissible x A) as [P _]. destruct (Z_lt_ge_dec x 6296).
  - pose proof test_fields as H. rewrite forallb_forall in H.
    specialize (H (Z.to_nat x) ltac:(apply in_seq; split; [apply Nat.le_0_l|apply Nat2Z.inj_lt; rewrite Z2Nat.id by lia; change (x<6296); lia])).
    rewrite Z2Nat.id in H by lia. cbv zeta in H. rewrite A in H.
    change (fields x=true) in H. unfold fields in H.
    rewrite !andb_true_iff,Nat.ltb_lt,!Z.leb_le,Bool.eqb_true_iff,Z.eqb_eq in H.
    destruct H as [[[[B L] R] E] F].
    rewrite <- (Z.leb_le 2000 (lo _)), <- (Z.leb_le 2000 x), E. tauto.
  - rewrite big_key, big_node, MeshMasks32.fee_late by lia.
    cbn [lo fee]. lia.
Qed.

Lemma high_move x y m : 6296<=x -> 6296<=y -> move x y m=true.
Proof.
  intros X Y. unfold move. destruct (valid y) eqn:V.
  - apply valid_spec in V. rewrite (high y ltac:(lia) V). apply orb_true_iff. right.
    unfold hits. rewrite big_node,big_key by lia.
    destruct m as [|[|[|[|m]]]]; reflexivity.
  - now rewrite andb_false_r.
Qed.
Lemma all_edges n : 0<=n ->
  move (8*n-4) (6*n) O=true /\ move (8*n) (6*n+4) 1%nat=true /\
  move (8*n+2) (6*n) 2%nat=true /\ end_ok (8*n-2)=true.
Proof.
  intro H. destruct (Z_lt_ge_dec n 1050).
  - pose proof test_edges as E. rewrite forallb_forall in E.
    specialize (E (Z.to_nat n) ltac:(apply in_seq;lia)).
    rewrite Z2Nat.id in E by lia. unfold row in E. rewrite !andb_true_iff in E. tauto.
  - repeat split; try (apply high_move;lia).
    unfold end_ok. rewrite big_node by lia. apply orb_true_iff. right.
    rewrite andb_true_iff,Z.ltb_lt,Z.leb_le. cbn [sink]. lia.
Qed.

Lemma move_sound x y m E : move x y m=true -> ok x=true -> legal y ->
  allows m E ->
  ok y=true /\ exists r, In (key y,r) (links (atx g x)) /\ allows r E.
Proof.
  unfold move,hits. intros H X Y A.
  rewrite X, (proj2 (valid_spec _) Y) in H.
  apply andb_true_iff in H as [B H]. split; [exact B|].
  apply existsb_exists in H. destruct H as [[j n] [W P]].
  cbn [fst snd] in P. rewrite andb_true_iff,orb_true_iff,!Nat.eqb_eq in P.
  destruct P as [-> C]. exists n. split; [exact W|].
  destruct C as [-> | ->]; [exact A|]. destruct m as [|[|[|m]]]; cbn [allows] in *; tauto.
Qed.

Lemma go x y E : ok x=true -> hop (x+4) y E -> legal y ->
  ok y=true /\ exists r, In (key y,r) (links (atx g x)) /\ allows r E.
Proof.
  intros X H Y. pose proof (proj1 (admissible _ X)).
  remember (x+4) as z eqn:Z in H. destruct H as [n|n l L].
  - assert (x=(8*n-4)) by lia. subst x.
    destruct (all_edges n ltac:(lia)) as [D _].
    eapply move_sound; [exact D|assumption|assumption|reflexivity].
  - destruct (all_edges n ltac:(lia)) as [_ [R [S _]]].
    assert (l=0 \/ l=1) as Cases by lia. destruct Cases as [-> | ->].
    + assert (x=(8*n)) by lia. subst x. replace (6*n+4-4*0) with (6*n+4) in * by lia.
      eapply move_sound; [exact R|assumption|assumption|reflexivity].
    + assert (x=(8*n+2)) by lia. subst x. replace (6*n+4-4*1) with (6*n) in * by lia.
      eapply move_sound; [exact S|assumption|assumption|reflexivity].
Qed.

Theorem checked : good g MeshMasks32.qx.
Proof.
  constructor.
  - exact admissible.
  - exact high.
  - intros x z y E -> X H Y. exact (proj1 (go x y E X H Y)).
  - intros x X. exact (proj1 (info x X)).
  - intros x X. exact (proj1 (proj2 (info x X))).
  - intros x X. exact (proj1 (proj2 (proj2 (info x X)))).
  - intros x X. unfold MeshMasks32.qx. rewrite (proj2 (proj2 (proj2 (info x X)))). reflexivity.
  - intros x X. rewrite (proj2 (proj2 (proj2 (info x X)))). pose proof (MeshMasks32.bounds x). lia.
  - intros x X H. rewrite (proj2 (proj2 (proj2 (info x X)))). now apply MeshMasks32.fee_late.
  - intros x y E X H Y. exact (proj2 (go x y E X H Y)).
  - intros x n X E. change (ok x=true) in X. pose proof (proj1 (admissible _ X)).
    destruct (all_edges n ltac:(lia)) as [_ [_ [_ K]]].
    replace (8*n-2) with x in K by lia. unfold end_ok in K.
    rewrite X in K. apply andb_true_iff in K. rewrite Z.ltb_lt,Z.leb_le in K. exact K.
Qed.
End BandGraphProof32.

Module BandAux32.
Import QArith Qabs ZArith List.
Import Series27 Transfer27 Series32 Rates32 MeshPowerDefs32.
Local Open Scope Q_scope.
Local Notation c := constant.
Record cell := Cell { gw:Z; gm:Z; jw:Z; jm:Z; e0:Z; e1:Z }.
Definition M := (diff a*J+L*EM)%fps.
Definition W := (diff one*J)%fps.
Definition approx u i v E b :=
  Qabs (inject_Z v - normal u (pr u E) i)<=b.
Record sound u i (x:cell) : Prop := {
  gw_ok : approx u i (gw x) (diff one) 32;
  gm_ok : approx u i (gm x) (diff a) 32;
  jw_ok : approx u i (jw x) W 600;
  jm_ok : approx u i (jm x) M 600;
  e0_ok : approx u i (e0 x) (ER 0) 128;
  e1_ok : approx u i (e1 x) (ER 1) 180
}.
End BandAux32.

Module Export BandAccounting32.
Import Individual62.
Import QArith ZArith Lia Lqa List.
Import Series27 Transfer27 Low27 Cone27 Clock32 Marks32 Trace32 Series32 Laws32
  Levels32 Rates32 Ledger32 Mix32 BandGraphDefs32 ListNotations.
Import BandSlice32.

Module BandBook32.
Local Open Scope Z_scope.

(* Integers are in units of (19/20)^u (151/100)^j / 2^32.
   None is minus infinity. *)
Definition item := option Z.
Definition either (x y:item) : item :=
  match x,y with
  | Some i, Some j=>Some (Z.max i j)
  | None,_=>y
  | _,_=>x
  end.
Definition le (x y:item) :=
  match x,y with
  | None,_ => true
  | Some i, Some j => i<=?j
  | _,_ => false
  end.
Definition plus (x:item) t := option_map (fun v=>v+t) x.
Definition back (x:item) := option_map (fun v=>(100*v+150)/151) x.
Definition up (x:item) := option_map (fun v=>(20*v+18)/19) x.

Record input := Input {
  fq:Z; prev:Z; aq:Z; next:Z;
  coeff:BandAux32.cell;
  wline:BandDue32.charge;
  mline:BandDue32.charge
}.
Definition e0 r := BandAux32.e0 (coeff r)-128.
Definition e1 r := BandAux32.e1 (coeff r)-180.
Definition e r (m:nat) :=
  match m with
  | O=>0 | 1%nat=>e0 r | 2%nat=>e1 r | _=>Z.min 0 (Z.min (e0 r) (e1 r))
  end.
Definition emax r :=
  Z.min 0 (Z.min (BandAux32.e0 (coeff r)+128) (BandAux32.e1 (coeff r)+180)).
Definition gm r := BandAux32.gm (coeff r)+32.
Definition cost r := 600-BandAux32.jm (coeff r).
Definition fee16 := BandGraphDefs32.fee.
Definition unitmark r v := (fee16 v*(aq r+10)+15)/16.
Definition lowmark r v := (fee16 v*(aq r-10))/16.
Definition lowpre r v := (19*fee16 v*(next r-10))/320.
Definition lowbare r := 60*(aq r-10)-emax r.
Definition prefix r v :=
  lowmark r v +
  ((16*(lo v-12)-fee16 v)*Z.max 0 (fq r-10))/16 +
  (100*(Z.max 450 (lo v/2-24))*Z.max 0 (prev r-10))/151.
Definition rootcap r := 60*(aq r-10)+1100000000000.

Record book := Ports {
  marks:list item; pre:list item; bare:item
}.
Definition blank := Ports [] [] None.
Definition get (s:list item) i := nth i s None.
Definition from_u (incoming:option book) r v i :=
  match incoming with
  | None => Some (unitmark r v)
  | Some p => up (get (pre p) i)
  end.
Definition bill (f:BandDue32.charge) v (x:item) :=
  match f with
  | None=>None
  | Some l=>plus (back x) (BandDue32.at_x l (lo v))
  end.
Definition cut r (d:book) v i :=
  either (bill (wline r) v (get (marks d) i))
         (bill (mline r) v (get (pre d) i)).

Fixpoint indexed {A B} (f:nat->A->B) i l :=
  match l with []=>[] | x::r=>f i x :: indexed f (S i) r end.
Definition each {A} (g:graph) (f:nat->vertex->A) := indexed f O (vs g).
Definition every (g:graph) (f:nat->vertex->bool) := forallb (fun b=>b) (each g f).

Definition limit r d incoming v i :=
  either (from_u incoming r v i) (cut r d v i).
Definition soften (early:bool) r v (x:item) :=
  if early then if le x (Some (prefix r v)) then None else x else x.
Definition ds g (early:bool) r d incoming :=
  each g (fun i v => soften early r v (limit r d incoming v i)).
Definition mcost (r:input) (d:book) (y4:Z) :=
  plus (back (bare d)) (cost r + (y4*gm r+3)/4).
Definition absorb r d v :=
  if sink v =? 0 then None else mcost r d (3*(sink v+4)).
Definition hcost (r:input) D (t:nat*nat) :=
  plus (get D (fst t)) (-e r (snd t)).
Definition price r d D v :=
  fold_right (fun t a=>either (hcost r D t) a) (absorb r d v) (links v).
Definition renewal r D i v :=
  if 2000<=?lo v then plus (get D i) (-e r 3) else None.
Definition build g early r d incoming :=
  let D := ds g early r d incoming in
  Ports D (map (price r d D) (vs g))
    (fold_right either (mcost r d 3200) (each g (renewal r D))).

Definition angle r d :=
  match bare d with None => true | Some _ => gm r <=? 0 end.
Definition inside r (last:bool) b i v :=
  ((if 2000 <=? lo v then le (get (marks b) i) (Some (rootcap r)) else true)
   && (if last then le (get (pre b) i) (Some (lowpre r v)) else true))%bool.
Definition empty b := forallb (fun v=>le v None) (pre b).
Definition proceed g early r d incoming (left last:bool) :=
  let b := build g early r d incoming in
  if (angle r d && every g (inside r last b)
        && (if left then empty b else true))%bool then Some b else None.

(* At j=f+24, the exact tail quotas take over. Only the two
   backward-looking links, to degree j-1, still need a check. *)
Definition bridge g r d :=
  (angle r d && le (mcost r d 3200) (Some (lowbare r))
   && every g (fun i v =>
      le (cut r d v i) (Some (lowmark r v))
      && le (absorb r d v) (Some (lowpre r v))))%bool.
End BandBook32.

Module BandMoney32.
Import BandBook32 Wave27.
Local Open Scope Q_scope.
Local Notation q := inject_Z.
Local Notation mass := MeshPowerDefs32.mass.
Local Notation amt := BandDue32.unit.

Definition ratio u j v := 4294967296*v/mass u j.
Lemma mass_pos u j : 0<mass u j.
Proof.
  unfold mass. apply Qmult_lt_0_compat; apply D27.geom_strict; lra.
Qed.
Lemma cancel u j v : amt u j*ratio u j v == v.
Proof.
  change (mass u j/4294967296 * ratio u j v == v). unfold ratio. pose proof (mass_pos u j). field. lra.
Qed.
Lemma pos u j : 0<amt u j.
Proof. change (0<mass u j/4294967296). unfold Qdiv. apply Qmult_lt_0_compat; [apply mass_pos|reflexivity]. Qed.
Lemma norm_le u j t v : amt u j*t<=v <-> t<=ratio u j v.
Proof.
  rewrite <-(Qmult_le_l t _ _ (pos u j)),cancel. reflexivity.
Qed.
Lemma norm_ge u j t v : v<=amt u j*t <-> ratio u j v<=t.
Proof.
  rewrite <-(Qmult_le_l _ t _ (pos u j)),cancel. reflexivity.
Qed.
Lemma below u j x y : ratio u j x<=ratio u j y -> x<=y.
Proof. rewrite <-norm_le,cancel. auto. Qed.
Lemma norm_plus u j x y :
  ratio u j (x+y)==ratio u j x+ratio u j y.
Proof. unfold ratio,Qdiv. ring. Qed.
Lemma norm_minus u j x y :
  ratio u j (x-y)==ratio u j x-ratio u j y.
Proof. unfold ratio,Qdiv. ring. Qed.
Lemma norm_mul u j k y :
  ratio u j (k*y)==k*ratio u j y.
Proof. unfold ratio,Qdiv. ring. Qed.

Lemma norm_j u j v : ratio u (S j) v == (100#151)*ratio u j v.
Proof.
  pose proof (mass_pos u j). unfold ratio,mass in *. cbn [geom]. field; try split; nra.
Qed.
Lemma norm_u u j v : ratio (S u) j v == (20#19)*ratio u j v.
Proof.
  pose proof (mass_pos u j). unfold ratio,mass in *. cbn [geom]. field; split; nra.
Qed.
Definition paid u j (d:item) v :=
  match d with None => True | Some z=> q z<=ratio u j v end.
Definition ticket u j (d:item) (v:Q) :=
  match d with None => False | Some z=>v=amt u j*q z end.
Lemma ticket_ok {u j d v} :
  (forall w, ticket u j d w->w<=v) <-> paid u j d v.
Proof.
  destruct d as [z|]; cbn [ticket paid].
  - rewrite <-norm_le. split; [auto|intros X w ->; assumption].
  - firstorder.
Qed.
Lemma paid_le u j d e v :
  le d e=true -> paid u j e v -> paid u j d v.
Proof.
  destruct d,e; cbn [le paid]; try tauto; try discriminate.
  intros E R. apply Z.leb_le in E. rewrite Zle_Qle in E. lra.
Qed.
Lemma paid_pair u j d e v :
  paid u j (either d e) v -> paid u j d v /\ paid u j e v.
Proof.
  intro A. split; eapply paid_le; [|exact A| |exact A];
    destruct d,e; cbn [le either]; try reflexivity; apply Z.leb_le; lia.
Qed.

Lemma up_paid u j d v : paid (S u) j (up d) v -> paid u j d v.
Proof.
  destruct d as [z|]; [|tauto].
  change (q ((20*z+18)/19)<=ratio (S u) j v -> q z<=ratio u j v).
  rewrite norm_u.
  assert (P:(20*z<=19*((20*z+18)/19))%Z) by lia.
  rewrite Zle_Qle,!inject_Z_mult in P. change (q 20) with 20 in P.
  change (q 19) with 19 in P. lra.
Qed.
Lemma back_paid u j d v : paid u (S j) (back d) v -> paid u j d v.
Proof.
  destruct d as [z|]; [|tauto].
  change (q ((100*z+150)/151)<=ratio u (S j) v -> q z<=ratio u j v).
  rewrite norm_j.
  assert (P:(100*z<=151*((100*z+150)/151))%Z) by lia.
  rewrite Zle_Qle,!inject_Z_mult in P. change (q 100) with 100 in P.
  change (q 151) with 151 in P. lra.
Qed.
End BandMoney32.

Module BandQuote32.
Import BandBook32 Wave27.
Import Morphisms Qabs.
Import BandMoney32.
Local Open Scope Q_scope.
Local Notation q := inject_Z.
Local Notation c := constant.

#[global] Instance ratio_resp u j : Proper (Qeq ==> Qeq) (ratio u j).
Proof. intros x y H0. unfold ratio. now rewrite H0. Qed.

Definition base u j := ratio u j (mul Cone27.test (power u) j).
Record data (U:ser) u j (r:input) : Prop := {
  power0 : Qabs (q (fq r)-ratio u j (power u j))<=10;
  power1 : Qabs (q (prev r)-ratio u (Nat.pred j) (power u (Nat.pred j)))<=10;
  base0 : Qabs (q (aq r)-base u j)<=10;
  base1 : Qabs (q (next r)-base (S u) j)<=10;
  aux : BandAux32.sound u j (coeff r);
  charge0 : BandDue32.valid u j true (wline r);
  charge1 : BandDue32.valid u j false (mline r);
  root : 11000000<=ratio u j (pr u U j)
}.

Lemma sc_pr u z j : pr u (c z) j==z*mul Cone27.test (power u) j.
Proof.
  assert (A:pr u (c z)≡mul (c z) (mul Cone27.test (power u))) by (unfold pr;ring).
  rewrite (A j),(const_mul _ _ j). reflexivity.
Qed.
Lemma sc_term u z j : ratio u j (pr u (c z) j)==z*base u j.
Proof. unfold base. rewrite sc_pr. apply norm_mul. Qed.

Section Bounds.
Context {U:ser} {u j:nat} {r:input} (H0:data U u j r).

Lemma marked v z :
  (0<=fee16 v)%Z -> z==q (fee16 v)*(1#16) ->
  q (lowmark r v)<=ratio u j (pr u (c z) j)<=q (unitmark r v).
Proof.
  intros X E. rewrite sc_term,E.
  assert (D:(16*lowmark r v<=fee16 v*(aq r-10))%Z) by (unfold lowmark;lia).
  assert (F:(fee16 v*(aq r+10)<=16*unitmark r v)%Z) by (unfold unitmark;lia).
  pose proof (base0 _ _ _ _ H0) as A. apply Qabs_Qle_condition in A.
  rewrite Zle_Qle,!inject_Z_mult,qsub in D.
  rewrite Zle_Qle,!inject_Z_mult,inject_Z_plus in F.
  rewrite Zle_Qle in X.
  change (q 16) with 16 in *; change (q 10) with 10 in *;
    change (q 0) with 0 in *. nra.
Qed.

Lemma priced v z :
  (0<=fee16 v)%Z -> z==q (fee16 v)*(1#16) ->
  q (lowpre r v)<=ratio u j (pr u (a*c z)%fps j).
Proof.
  intros X E. rewrite (pr_a _ _ _).
  assert (K:ratio u j (pr (S u) (c z) j)==(19#20)*(z*base (S u) j)).
  { pose proof (sc_term (S u) z j) as D. rewrite norm_u in D. lra. }
  rewrite K,E.
  assert (D:(320*lowpre r v<=19*fee16 v*(next r-10))%Z) by (unfold lowpre;lia).
  pose proof (base1 _ _ _ _ H0) as A. apply Qabs_Qle_condition in A.
  rewrite Zle_Qle,!inject_Z_mult,qsub in D.
  rewrite Zle_Qle in X.
  change (q 320) with 320 in D. change (q 19) with 19 in D.
  change (q 10) with 10 in D. change (q 0) with 0 in X. nra.
Qed.

Lemma room :
  q (rootcap r)<=ratio u j (pr u (c 60+c 100000*U)%fps j).
Proof.
  assert (B:pr u (c 100000*U)%fps ≡ mul (c 100000) (pr u U)) by (unfold pr;ring).
  rewrite pr_add,norm_plus,sc_term,(B j),(const_mul _ _ j).
  unfold scale,rootcap. rewrite norm_mul,inject_Z_plus,inject_Z_mult.
  change (q 60) with 60. change (q 1100000000000) with 1100000000000.
  rewrite qsub. change (q 10) with 10.
  pose proof (base0 _ _ _ _ H0) as A. apply Qabs_Qle_condition in A.
  pose proof (root _ _ _ _ H0). lra.
Qed.

Lemma er0 :
  q (e0 r)<=ratio u j (pr u (ER 0) j)<=q (BandAux32.e0 (coeff r)+128).
Proof.
  pose proof (BandAux32.e0_ok _ _ _ (aux _ _ _ _ H0)) as A.
  change (Qabs (q (BandAux32.e0 (coeff r))-ratio u j (pr u (ER 0) j))<=128) in A.
  apply Qabs_Qle_condition in A.
  unfold e0. rewrite qsub,inject_Z_plus. change (q 128) with 128. lra.
Qed.
Lemma er1 :
  q (e1 r)<=ratio u j (pr u (ER 1) j)<=q (BandAux32.e1 (coeff r)+180).
Proof.
  pose proof (BandAux32.e1_ok _ _ _ (aux _ _ _ _ H0)) as A.
  change (Qabs (q (BandAux32.e1 (coeff r))-ratio u j (pr u (ER 1) j))<=180) in A.
  apply Qabs_Qle_condition in A.
  unfold e1. rewrite qsub,inject_Z_plus. change (q 180) with 180. lra.
Qed.
End Bounds.

Lemma zero_ratio u j : ratio u j (pr u zero j)==0.
Proof.
  assert (E:pr u zero ≡ zero) by (unfold pr; ring).
  rewrite (E j). unfold ratio,zero,constant,Qdiv. destruct j; ring.
Qed.

Section Fees.
Context {U:ser} {u j:nat} {r:input} (H0:data U u j r).
Lemma fee_bound m E : allows m E -> q (e r m)<=ratio u j (pr u E j).
Proof.
  destruct m as [|[|[|m]]].
  - intros ->. rewrite zero_ratio. apply Qle_refl.
  - intros ->. exact (proj1 (er0 H0)).
  - intros ->. exact (proj1 (er1 H0)).
  - intros [->|[->| ->]]; cbn [e].
    + rewrite zero_ratio. change 0%Q with (q 0). rewrite <-Zle_Qle. lia.
    + eapply Qle_trans; [|exact (proj1 (er0 H0))]. rewrite <-Zle_Qle. lia.
    + eapply Qle_trans; [|exact (proj1 (er1 H0))]. rewrite <-Zle_Qle. lia.
Qed.
Lemma lower : exists E, qualifies E /\ ratio u j (pr u E j)<=q (emax r).
Proof.
  unfold emax. destruct (Z.min_spec 0 (Z.min (BandAux32.e0 (coeff r)+128) (BandAux32.e1 (coeff r)+180))) as [[_ ->]|[_ ->]].
  - exists zero. split; [now left|rewrite zero_ratio; apply Qle_refl].
  - destruct (Z.min_spec (BandAux32.e0 (coeff r)+128) (BandAux32.e1 (coeff r)+180)) as [[_ ->]|[_ ->]].
    + exists (ER 0). split; [now right;left|exact (proj2 (er0 H0))].
    + exists (ER 1). split; [now right;right|exact (proj2 (er1 H0))].
Qed.

Lemma low_bare p v : need (tail p u j) bare_stage v -> q (lowbare r)<=ratio u j v.
Proof.
  intros V. destruct lower as [E [H1 P]].
  assert (A:pr u (c 60 - E)%fps j<=v).
  { apply V. unfold tail,named,required. cbn [ask]. split.
    - exists O. split; [constructor|lia].
    - exists E. split; [exact H1|reflexivity]. }
  assert (B:q (lowbare r)<=ratio u j (pr u (c 60 - E)%fps j)).
  { assert (K:pr u (c 60 - E)%fps ≡ (pr u (c 60)-pr u E)%fps)
      by (unfold pr;ring).
    rewrite (K j). change (q (lowbare r)<=ratio u j (pr u (c 60) j-pr u E j)).
    rewrite norm_minus,sc_term. unfold lowbare. rewrite qsub,inject_Z_mult,qsub.
    change (q 60) with 60. change (q 10) with 10.
    pose proof (base0 _ _ _ _ H0) as R. apply Qabs_Qle_condition in R. lra. }
  apply norm_le. apply norm_le in B. lra.
Qed.
End Fees.

End BandQuote32.

Module BandStage32.
Import BandBook32 Wave27.
Import Morphisms Qabs.
Import BandMoney32.
Import BandQuote32.
Local Open Scope Q_scope.

Definition auxiliary p u j x w :=
  forall r, low x r -> available p x r -> w<=pr u r j.
Definition state g p u j (b:book) : cell :=
  Cell (fun place w =>
    match place with
    | recorded x => ticket u j (get (marks b) (idx g x)) w \/ auxiliary p u j x w
    | crossing x => ticket u j (get (pre b) (idx g x)) w
    | bare_stage => ticket u j (bare b) w
    end)
    (fun x=>ticket u j (get (marks b) (idx g x))).
Definition origin g p u j (old:option book) :=
  match old with
  | None=>BandSlice32.tail p u j
  | Some b=>state g p u j b
  end.

Definition run_ok g p U := forall u k early r d incoming left last b,
  data U u (S k) r ->
  (2<=S k)%nat ->
  (u=O -> incoming=None /\ early=false) ->
  (early=true -> forall i, (i<=S k)%nat -> 0<=power u i) ->
  (S u=5000%nat -> last=true) ->
  proceed g early r d incoming left last=Some b ->
  point g p U u (S k) (state g p u (S k) b) /\
  down g u k (state g p u k d) (state g p u (S k) b) /\
  (u<>O -> across g (origin g p (Nat.pred u) (S k) incoming) (state g p u (S k) b)) /\
  (left=true -> empty b=true).

Definition bridge_ok g p U := forall u k r d,
  data U u (S k) r ->
  bridge g r d=true ->
  down g u k (state g p u k d) (BandSlice32.tail p u (S k)).

Lemma blank_point g p U u j :
  (u<>O \/ (j<2)%nat) -> point g p U u j (state g p u j blank).
Proof.
  intros V. constructor.
  - intros. lia.
  - intros x r X L A P w [B|B]; [exact (P w B)|exact (B r L A)].
  - intros x v X P w H0. exact (P w (or_introl H0)).
  - intros x X K w H0. change (ticket u j (get [] (idx g x)) w) in H0. destruct (idx g x); contradiction.
  - intros x N X w H0. change (ticket u j (get [] (idx g x)) w) in H0. destruct (idx g x); contradiction.
  - intros i x z y E v X H1 K R H2 w H0.
    change (ticket u j (get [] (idx g y)) w) in H0. destruct (idx g y); contradiction.
Qed.

Lemma blank_down g p u j C : down g u j (state g p u j blank) C.
Proof.
  constructor.
  - intros i x n v X K V w H0. contradiction.
  - intros h r a0 k gain z E wait m H0 H1 H2 H3 H4 H5 H6 H7 H8.
    right. intros v V. destruct wait; intros w M;
      change (ticket u j (get [] (idx g (first h))) w) in M;
      destruct (idx g (first h)); contradiction.
Qed.

Lemma across_empty g p u j b C : empty b=true -> across g (state g p u j b) C.
Proof.
  intros H0 x v X V w H1.
  change (ticket u j (get (pre b) (idx g x)) w) in H1.
  unfold empty in H0. unfold get in H1. revert H1. generalize (idx g x).
  revert H0. generalize (pre b). intros l.
  induction l as [|a l IH]; intros K [|i] H; try contradiction.
  - apply andb_prop in K as [P _]. destruct a; [discriminate|contradiction].
  - apply andb_prop in K as [_ P]. exact (IH P i H).
Qed.
End BandStage32.

Module BandJoin32.
Local Open Scope Q_scope.

Definition book (g:graph) (f:nat -> nat -> cell) : schedule :=
  Build_schedule (adm g)
    (fun i u j => ask (f u j) i)
    (fun i u j => match i with recorded x=>send (f u j) x | _=>fun _=>False end).

Theorem join g p U f :
  good g p ->
  (forall u j, (u<5000)%nat -> point g p U u j (f u j)) ->
  (forall u j, (S u<5000)%nat -> across g (f u j) (f (S u) j)) ->
  (forall u j, (u<5000)%nat -> down g u j (f u j) (f u (S j))) ->
  band 5000 (book g f) U p.
Proof.
  intros G P A D. constructor.
  - exact (legal_in _ _ G).
  - exact (fresh _ _ G).
  - exact (reach _ _ G).
  - intros x j v X J B. pose proof (P O j ltac:(lia)) as T.
    apply (cal _ _ _ _ _ _ T x v X eq_refl J). exact (loose _ _ _ _ _ _ T x v X B).
  - intros x r X L B u j N. apply (revive _ _ _ _ _ _ (P u j N) x r X L).
    + intros k K. exact (cal _ _ _ _ _ _ (P O k ltac:(lia)) x _ X eq_refl K
        (B O k ltac:(lia))).
    + exact (B u j N).
  - intros x u j v N X B. exact (loose _ _ _ _ _ _ (P u j N) x v X B).
  - intros x u j N X K. exact (cap _ _ _ _ _ _ (P u j N) x X K).
  - intros x u j v N X B. exact (A u j N x v X B).
  - intros x u j N X. exact (edge _ _ _ _ _ _ (P u j ltac:(lia)) x N X).

  - intros i x z y E u j v N X H0 K R S0.
    exact (fire _ _ _ _ _ _ (P u j N) i x z y E v X H0 K R S0).
  - intros i x n u j v N X K R. exact (omit _ _ _ _ _ (D u j N) i x n v X K R).
  - intros h r a0 k gain z E wait u j N B K Z T F W H0 X.
    destruct (fee _ _ _ _ _ (D u (j+length h)%nat N) h r a0 k gain z E wait j
      eq_refl B K Z T F W H0 X) as [M|M].
    + now left.
    + right. destruct wait; exact M.
Qed.

Lemma tail_across g p u j : across g (tail p u j) (tail p (S u) j).
Proof.
  intros x v X V w ->. rewrite (pr_a u (tagfee p x) j). apply V. reflexivity.
Qed.
End BandJoin32.

Module BandRows32.
Import BandBook32 Wave27.
Import Morphisms Qabs.
Import BandMoney32.
Import BandQuote32.
Import BandStage32.
Local Open Scope nat_scope.

(* One row uses only the previous row.  Keep the choice of book
   implementation abstract, so checked 63-bit arithmetic can be used. *)
Record engine := Engine {
  entry : Type;
  start : entry;
  run : bool -> input -> entry -> option entry -> bool -> bool -> option entry;
  cross : input -> entry -> bool;
  unpack : entry -> BandBook32.book
}.
Record faithful g (e:engine) : Prop := {
  starting : unpack e (start e) = blank;
  forward a r b i l h c : run e a r b i l h = Some c ->
    proceed g a r (unpack e b) (option_map (unpack e) i) l h = Some (unpack e c);
  bridge_sound r b : cross e r b = true -> bridge g r (unpack e b) = true
}.
Definition bot f := Nat.max 2 (f-8).
Definition top f := f+24.
Section Rows.
Context (e:engine).
Record line := Row { front:nat; cells:list (entry e) }.
Definition read_at f (xs:list (entry e)) j :=
  if j <? bot f then start e else nth (j-bot f) xs (start e).
Definition read (r:line) := read_at (front r) (cells r).
Definition at_line (r:line) j :=
  if j <? top (front r) then Some (read r j) else None.
Definition incoming u r j := if u =? 0 then None else at_line r j.

Definition tick u f (src:nat->input) r j d :=
  run e (j <? f) (src j) d (incoming u r j) (j+8 =? f) (S u =? 5000).
Fixpoint scan u f src r j d n : option (list (entry e)) :=
  match n with
  | 0 => if cross e (src j) d then Some [] else None
  | S m =>
    match tick u f src r j d with
    | Some b => option_map (cons b) (scan u f src r (S j) b m)
    | None => None
    end
  end.
Definition walk u f src r :=
  option_map (Row f) (scan u f src r (bot f) (start e) (top f-bot f)).
End Rows.
End BandRows32.
End BandAccounting32.

(* #32. Verified row transitions and graph engine. *)

Module Export BandTransfer32.
Import Individual62.
Import QArith ZArith Lia Lqa List.
Import Series27 Transfer27 Low27 Cone27 Clock32 Marks32 Trace32 Series32 Laws32
  Levels32 Rates32 Ledger32 Mix32 BandGraphDefs32 ListNotations.
Import BandSlice32.
Import BandBook32 Wave27.
Import Morphisms Qabs.
Import BandMoney32.
Import BandQuote32.

Module BandScan32.
Import BandStage32.
Import BandRows32.
Local Open Scope nat_scope.
Section Check.
Context (e:engine).

Lemma scan_ok {u f src r n j d xs} :
  scan e u f src r j d n=Some xs ->
  (forall i, i<n -> tick e u f src r (j+i) (nth i (d::xs) (start e)) =
     Some (nth i xs (start e))) /\
  cross e (src (j+n)) (nth n (d::xs) (start e))=true.
Proof.
  revert j d xs. induction n; intros j d xs A; cbn [scan] in A.
  - destruct (cross e (src j) d) eqn:C; [|discriminate].
    split; [intros;lia|]. now rewrite Nat.add_0_r.
  - destruct (tick e u f src r j d) as [b|] eqn:B; [|discriminate].
    destruct (scan e u f src r (S j) b n) as [l|] eqn:R; [|discriminate].
    inversion A; subst xs. specialize (IHn _ _ _ R) as [P Q].
    rewrite Nat.add_succ_r. split; [|exact Q].
    intros [|i] H; [now rewrite Nat.add_0_r|].
    rewrite Nat.add_succ_r. exact (P i ltac:(lia)).
Qed.

Lemma entry_at xs f k : bot f <= S k ->
  nth (S k-bot f) (start e :: xs) (start e) = read_at e f xs k.
Proof.
  intro H. unfold read_at. destruct (k <? bot f) eqn:B.
  - apply Nat.ltb_lt in B. replace (S k-bot f) with 0 by lia. reflexivity.
  - apply Nat.ltb_ge in B. replace (S k-bot f) with (S (k-bot f)) by lia. reflexivity.
Qed.

Lemma walk_ok {u f src r l} :
  walk e u f src r = Some l ->
  front e l=f /\
  (forall k, bot f<=S k<top f ->
    tick e u f src r (S k) (read e l k)=Some (read e l (S k))) /\
  (forall k, S k=top f -> cross e (src (S k)) (read e l k)=true).
Proof.
  unfold walk. destruct (scan _ _ _ _ _ _ _ _) as [xs|] eqn:S0; [|discriminate].
  intro E. inversion E; subst l. destruct (scan_ok S0) as [A B].
  split; [reflexivity|]. split.
  - intros k H. specialize (A (S k-bot f) ltac:(lia)).
    rewrite entry_at in A by lia. replace (bot f + (S k - bot f)) with (S k) in A by lia.
    unfold read. cbn [front cells]. unfold read_at at 2. rewrite (proj2 (Nat.ltb_ge _ _) (proj1 H)). exact A.
  - intros k H. rewrite <-H in B. assert (V:bot f<=S k) by (unfold bot,top in *;lia).
    rewrite entry_at in B by lia. replace (bot f+(S k-bot f)) with (S k) in B by lia. exact B.
Qed.
End Check.
End BandScan32.

Module BandWalk32.
Import BandStage32.
Import BandRows32 BandScan32.
Local Open Scope nat_scope.

Record source_ok g p U u f (src:nat->input) : Prop := {
  begins : u=0 -> f=0;
  before : forall i, i<f -> (0<=power u i)%Q;
  inputs : forall j, bot f<=j<=top f -> data U u j (src j);
  over : forall j, top f<=j -> point g p U u j (tail p u j);
  beyond : forall j, top f<=j -> down g u j (tail p u j) (tail p u (S j))
}.

Section Check.
Context {g:graph} {p:Mix32.price} {U:ser} {e:engine}
        (F:faithful g e) (RUN:run_ok g p U) (BR:bridge_ok g p U).

Definition value u r j := origin g p u j (option_map (unpack e) (at_line e r j)).
Definition left_free r := forall j, 2<=j -> j+8=front e r ->
  empty (unpack e (read e r j))=true.

Lemma inside u r j : j<top (front e r) ->
  value u r j=state g p u j (unpack e (read e r j)).
Proof. intro H. unfold value,at_line. now rewrite (proj2 (Nat.ltb_lt _ _) H). Qed.
Lemma outside u r j : top (front e r)<=j -> value u r j=tail p u j.
Proof. intro H. unfold value,at_line. now rewrite (proj2 (Nat.ltb_ge _ _) H). Qed.
Lemma low_entry r j : j<bot (front e r) -> unpack e (read e r j)=blank.
Proof.
  intro H. unfold read,read_at. rewrite (proj2 (Nat.ltb_lt _ _) H). exact (starting _ _ F).
Qed.
Lemma under u r j : j<bot (front e r) -> value u r j=state g p u j blank.
Proof.
  intro K. rewrite inside by (unfold bot,top in *;lia). now rewrite low_entry.
Qed.
Section One.
Context {u f:nat} {src:nat->input} {r l:line e}
        (SRC:source_ok g p U u f src) (OK:walk e u f src r=Some l).
Lemma local_step k : bot f<=S k<top f ->
  point g p U u (S k) (value u l (S k)) /\
  down g u k (value u l k) (value u l (S k)) /\
  (u<>0 -> across g (value (Nat.pred u) r (S k)) (value u l (S k))) /\
  (S k+8=f -> empty (unpack e (read e l (S k)))=true).
Proof.
  intro B. destruct (walk_ok _ OK) as [L [A _]].
  rewrite (inside u l (S k)),(inside u l k) by (rewrite L;lia).
  unfold tick in A. specialize (A k B). apply (forward g e F) in A.
  apply (RUN u k) in A.
  - destruct A as [X [Y [Z W]]]. split; [exact X|]. split; [exact Y|]. split.
    + intro H. specialize (Z H). unfold incoming in Z.
      rewrite (proj2 (Nat.eqb_neq _ _) H) in Z. exact Z.
    + intro H. apply W. now apply Nat.eqb_eq.
  - apply (inputs _ _ _ _ _ _ SRC). lia.
  - unfold bot in B. lia.
  - intro H. rewrite H. rewrite (begins _ _ _ _ _ _ SRC H). split; reflexivity.
  - intros T i I. apply Nat.ltb_lt in T. apply (before _ _ _ _ _ _ SRC). lia.
  - intro E. now apply Nat.eqb_eq.
Qed.
End One.
End Check.
End BandWalk32.

Module BandLine32.
Import BandStage32.
Import BandRows32 BandScan32 BandWalk32.
Local Open Scope nat_scope.
Section One.
Context {g:graph} {p:Mix32.price} {U:ser} {e:engine} (F:faithful g e)
        (RUN:run_ok g p U) (BR:bridge_ok g p U).
Context {u f:nat} {src:nat->input} {r l:line e}
        (SRC:source_ok g p U u f src) (OK:walk e u f src r=Some l).
Local Notation v := (@value g p e).
Lemma by_point j : point g p U u j (v u l j).
Proof.
  destruct (walk_ok _ OK) as [L _].
  destruct (lt_dec j (bot f)) as [A|A].
  - rewrite (under F) by (rewrite L;lia). apply blank_point.
    pose proof (begins _ _ _ _ _ _ SRC). unfold bot in A. lia.
  - destruct (lt_dec j (top f)).
    + destruct j; [unfold bot in A; lia|].
      exact (proj1 (local_step F RUN SRC OK j ltac:(lia))).
    + rewrite outside by (rewrite L;lia). apply (over _ _ _ _ _ _ SRC). lia.
Qed.
Lemma by_down j : down g u j (v u l j) (v u l (S j)).
Proof.
  destruct (walk_ok _ OK) as [L [_ A]].
  destruct (lt_dec j (bot f)) as [B|B].
  - rewrite (under F u l j) by (rewrite L;lia). apply blank_down.
  - destruct (lt_dec j (top f)).
    + destruct (lt_dec (S j) (top f)).
      * exact (proj1 (proj2 (local_step F RUN SRC OK j ltac:(lia)))).
      * rewrite (outside u l (S j)),inside by (rewrite L;lia).
        apply (BR u j (src (S j))).
        -- apply (inputs _ _ _ _ _ _ SRC). lia.
        -- apply (bridge_sound _ _ F), A. lia.
    + rewrite !outside by (rewrite L;lia). apply (beyond _ _ _ _ _ _ SRC). lia.
Qed.
Lemma by_left : @left_free e l.
Proof.
  destruct (walk_ok _ OK) as [L _]. intros [|j] B C; [lia|].
  destruct (local_step F RUN SRC OK j ltac:(unfold top,bot;lia)) as [_ [_ [_ W]]]. apply W. lia.
Qed.

Lemma by_across j : u<>0 -> front e r<=f ->
  (f<=front e r+1 \/ f<=10) -> left_free r ->
  across g (v (Nat.pred u) r j) (v u l j).
Proof.
  intros H A B C. destruct (walk_ok _ OK) as [L _].
  destruct (lt_dec j (bot f)) as [D|D].
  - rewrite (inside (Nat.pred u) r j) by (unfold top,bot in *;lia). apply across_empty.
    destruct (lt_dec j (bot (front e r))) as [K|K].
    + rewrite (low_entry F) by lia. reflexivity.
    + apply C; unfold bot in *;lia.
  - destruct (lt_dec j (top f)).
    + destruct j; [unfold bot in D;lia|].
      exact (proj1 (proj2 (proj2 (local_step F RUN SRC OK j ltac:(lia)))) H).
    + rewrite !outside by (unfold top in *;lia).
      pose proof (BandJoin32.tail_across g p (Nat.pred u) j) as T.
      now rewrite (Nat.succ_pred u H) in T.
Qed.
End One.
End BandLine32.

Module BandAll32.
Import BandStage32.
Import BandRows32 BandScan32 BandWalk32.
Import BandLine32.
Local Open Scope nat_scope.
Section Prefix.
Context {g:graph} {p:Mix32.price} {U:ser} {e:engine}.
Local Notation v := (@value g p e).

(* The rows are existential witnesses in Prop; the checker keeps just
   the last row, with its frontier and at most 32 cells. *)
Definition prefix n (l:line e) :=
  left_free l /\ exists rows:nat->line e, rows n=l /\
  forall u j, u<n ->
  point g p U u j (v u (rows (S u)) j) /\
  down g u j (v u (rows (S u)) j) (v u (rows (S u)) (S j)) /\
  (u<>0 -> across g (v (Nat.pred u) (rows u) j) (v u (rows (S u)) j)).
Lemma start_ok : prefix 0 (Row e 0 []).
Proof.
  split; [intros j B C; cbn [front] in C;lia|].
  exists (fun _:nat=>Row e 0 []). split; [reflexivity|intros;lia].
Qed.

Definition growing f f' := ((f<=?f') && ((f'<=?f+1) || (f'<=?10)))%bool.

Lemma extend (F:faithful g e) (RUN:run_ok g p U) (BR:bridge_ok g p U) u f src r l :
  prefix u r -> growing (front e r) f=true -> source_ok g p U u f src ->
  walk e u f src r=Some l -> prefix (S u) l.
Proof.
  intros [C [rows [E P]]] A SRC OK.
  unfold growing in A. rewrite Bool.andb_true_iff,Bool.orb_true_iff,!Nat.leb_le in A.
  split; [exact (by_left F RUN SRC OK)|].
  exists (fun i=>if Nat.eq_dec i (S u) then l else rows i).
  split; [destruct (Nat.eq_dec (S u) (S u));congruence|].
  intros i j B. destruct (Nat.eq_dec i (S u)); [lia|].
  destruct (Nat.eq_dec (S i) (S u)) as [D|D]; [|apply P;lia].
  inversion D; subst i. rewrite E.
  split; [exact (by_point F RUN SRC OK j)|]. split.
  - exact (by_down F RUN BR SRC OK j).
  - intro H. exact (by_across F RUN SRC OK j H (proj1 A) (proj2 A) C).
Qed.

Lemma finish l : good g p -> prefix 5000 l -> exists d, band 5000 d U p.
Proof.
  intros G [_ [rows [_ A]]].
  eexists. apply (BandJoin32.join g p U (fun u:nat=>v u (rows (S u))) G).
  - intros u j N. exact (proj1 (A u j N)).
  - intros u j N. exact (proj2 (proj2 (A (S u) j N)) (Nat.neq_succ_0 _)).
  - intros u j N. exact (proj1 (proj2 (A u j N))).
Qed.
End Prefix.
End BandAll32.

Module BandRead32.
Import BandStage32.
Local Open Scope Q_scope.

Lemma indexed_at {A B} f i (xs:list A) k (a:A) (b:B) :
  (k<length xs)%nat ->
  nth k (indexed f i xs) b=f (i+k)%nat (nth k xs a).
Proof.
  induction xs as [|x xs IH] in i,k|-*; destruct k;
    cbn [length indexed nth]; intros H; try lia.
  - rewrite Nat.add_0_r. reflexivity.
  - replace (i+S k)%nat with (S i+k)%nat by lia. apply IH. lia.
Qed.
Section At.
Context {g p} (G:good g p).
Variable x:Z.
Hypothesis X:adm g x.
Lemma nth_each {A} (a:A) f :
  nth (idx g x) (each g f) a=f (idx g x) (atx g x).
Proof.
  unfold each. rewrite (indexed_at _ _ _ _ null _ (bounded _ _ G x X)).
  reflexivity.
Qed.
Lemma every_true f : every g f=true -> f (idx g x) (atx g x)=true.
Proof.
  unfold every. rewrite forallb_forall. intro E.
  rewrite <- (nth_each false f).
  apply E. apply nth_In.
  unfold each. pose proof (bounded _ _ G x X).
  assert (L: forall l n, length (indexed f n l)=length l).
  { intros l. induction l; intro n; cbn [length indexed]; [reflexivity|now rewrite IHl]. }
  rewrite L. assumption.
Qed.

Lemma mark_at e r d inc :
  get (marks (build g e r d inc)) (idx g x)=
  soften e r (atx g x) (limit r d inc (atx g x) (idx g x)).
Proof. unfold build,ds,get. cbn [marks]. rewrite nth_each. reflexivity. Qed.
Lemma pre_at e r d inc :
  get (pre (build g e r d inc)) (idx g x)=
  BandBook32.price r d (ds g e r d inc) (atx g x).
Proof.
  unfold build,get. cbn [pre].
  rewrite nth_indep with (d':=BandBook32.price r d (ds g e r d inc) null);
    [rewrite map_nth; reflexivity|rewrite length_map; exact (bounded _ _ G _ X)].
Qed.

Lemma fold_at u j f d v :
  paid u j (fold_right either d (each g f)) v ->
  paid u j (f (idx g x) (atx g x)) v.
Proof.
  rewrite <-(nth_each None f). generalize (bounded _ _ G x X).
  unfold each. generalize O (idx g x) (vs g). intros i k l.
  induction l as [|a l IH] in i,k|-*; destruct k; cbn [length nth indexed fold_right];
    intros H P; try lia; apply paid_pair in P.
  - exact (proj1 P).
  - apply IH; [lia|exact (proj2 P)].
Qed.
End At.

Lemma pay_base {A} u j f d (l:list A) v :
  paid u j (fold_right (fun a b=>either (f a) b) d l) v -> paid u j d v.
Proof. induction l; [auto|]. intro H. apply IHl. exact (proj2 (paid_pair _ _ _ _ _ H)). Qed.

Lemma bare_at g p u j b v :
  need (state g p u j b) bare_stage v <-> paid u j (bare b) v.
Proof. exact (ticket_ok). Qed.
Lemma cross_at g p u j b x v :
  need (state g p u j b) (crossing x) v <-> paid u j (get (pre b) (idx g x)) v.
Proof. exact (ticket_ok). Qed.
Lemma pass_at g p u j b x v :
  pass (state g p u j b) x v <-> paid u j (get (marks b) (idx g x)) v.
Proof. exact (ticket_ok). Qed.
Lemma loose_at {g p u j b x v} :
  need (state g p u j b) (recorded x) v -> pass (state g p u j b) x v.
Proof. intros V w M. exact (V w (or_introl M)). Qed.
End BandRead32.

Module BandPrefix32.
Local Open Scope Q_scope.
Local Notation q := inject_Z.
Local Notation c := constant.

Lemma mul_initial p f j :
  Cone27.pos p -> (forall i, (i<=j)%nat -> 0<=f i) -> 0<=mul p f j.
Proof.
  revert p. induction j as [|j IH]; intros p P F; cbn [mul].
  - apply Qmult_le_0_compat; [apply P|apply F; lia].
  - apply Qle_trans with (0+0); [lra|]. apply Qplus_le_compat.
    + apply Qmult_le_0_compat; [apply P|apply F; lia].
    + apply IH; [intro k;apply P|intros i I;apply F;lia].
Qed.

Definition net z r := (Cone27.test*r-c z*Cone27.test)%fps.
Lemma net_lo z (r:ser) :
  net z r O == r O-z /\ net z r 1%nat==r 1%nat.
Proof.
  unfold net,sub,add,opp.
  rewrite (const_mul _ _ O),(const_mul _ _ 1%nat).
  unfold scale. cbn [mul]. unfold Series27.tail.
  coefficient (Cone27.test O). coefficient (Cone27.test 1%nat). split; ring.
Qed.
Lemma net_cash u z r : pr u r ≡ (pr u (c z) + net z r*power u)%fps.
Proof. unfold pr,net. ring. Qed.

Lemma positive_net (p:Mix32.price) x r :
  p x<=60 -> low x r -> available p x r -> Cone27.pos (net (p x) r).
Proof.
  intros Z L A.
  destruct (net_lo (p x) r) as [X Y].
  pose proof (proj1 (low_floor L)) as K.
  destruct L as [[N _] [T _]]. rewrite Zle_Qle in N.
  change (q 94) with 94 in N.
  intros [|[|j]]; [lra|lra|].
  specialize (A (S (S j)) ltac:(lia)).
  assert (H0:pr O r ≡ mul Cone27.test r) by (unfold pr;cbn [power]; ring).
  rewrite (H0 _) in A. unfold net,sub,add,opp.
  rewrite (const_mul _ _ (S (S j))). unfold scale. lra.
Qed.

Lemma pair u j x z r :
  (2<=j)%nat -> (forall k,(k<=j)%nat -> 0<=power u k) ->
  Cone27.pos (net z r) -> low x r ->
  ratio u j (pr u (c z) j) +
   (q x-12-z)*ratio u j (power u j) +
   r 1%nat*((100#151)*ratio u (Nat.pred j) (power u (Nat.pred j)))
  <= ratio u j (pr u r j).
Proof.
  intros J K P [_ [X _]]. destruct j as [|[|j]]; try lia.
  pose proof (mul_initial (Series27.tail (Series27.tail (net z r))) (power u) j
    ltac:(intro i;apply P) ltac:(intros i B; apply K;lia)) as B.

  assert (V:pr u r (S (S j)) ==
    pr u (c z) (S (S j)) + ((q x-12-z)*power u (S (S j)) +
      (r 1%nat*power u (S j)+
       mul (Series27.tail (Series27.tail (net z r))) (power u) j))).
  { rewrite (net_cash u z r (S (S j))).
    destruct (net_lo z r) as [F H].
    unfold add at 1. cbn [mul].
    change (Series27.tail (net z r) O) with (net z r 1%nat). rewrite F,H,X. ring. }
  assert (M:0<=ratio u (S (S j))
     (mul (Series27.tail (Series27.tail (net z r))) (power u) j)).
  { apply norm_le. rewrite Qmult_0_r. exact B. }
  cbn [Nat.pred]. rewrite V,!norm_plus,!norm_mul.
  rewrite <- (norm_j u (S j) (power u (S j))). lra.
Qed.

Lemma lift_est n (z:Z) (v:Q) :
  (z=n)%Z -> Qabs (q z-v)<=10 -> 0<=v -> q (Z.max 0 (n-10))<=v.
Proof.
  intros -> B L. apply Qabs_Qle_condition in B.
  destruct (Z.max_spec 0 (n-10)) as [[_ ->]|[_ ->]].
  - rewrite qsub. change (q 10) with 10. lra.
  - exact L.
Qed.
Lemma nonneg_norm u j x : 0<=x -> 0<=ratio u j x.
Proof. intros X. apply norm_le. rewrite Qmult_0_r. exact X. Qed.

Lemma floor_first v x F z t :
  (94<=lo v<=x)%Z -> (0<=fee16 v<=960)%Z ->
  z==q (fee16 v)*(1#16) -> Qabs (q F-t)<=10 -> 0<=t ->
  q (((16*(lo v-12)-fee16 v)*Z.max 0 (F-10))/16)
    <= (q x-12-z)*t.
Proof.
  intros A D E B T.
  pose proof (lift_est F F _ eq_refl B T) as N.
  set (w:=(16*(lo v-12)-fee16 v)%Z).
  assert (M: (0<=w<=16*(x-12)-fee16 v)%Z) by (unfold w;lia).
  assert (L:(16*(w*Z.max 0 (F-10)/16)<=w*Z.max 0 (F-10))%Z) by lia.
  rewrite Zle_Qle,inject_Z_mult,inject_Z_mult in L.
  destruct M as [U V]. rewrite Zle_Qle,qsub,inject_Z_mult,qsub in V.
  rewrite Zle_Qle in U.
  change (q 16) with 16 in *. change (q 12) with 12 in V.
  change (q 0) with 0 in U. nra.
Qed.

Lemma floor_next v x F t (r:ser) :
  (lo v<=x)%Z -> low x r -> Qabs (q F-t)<=10 -> 0<=t ->
  q ((100*Z.max 450 (lo v/2-24)*Z.max 0 (F-10))/151)
    <= r 1%nat*((100#151)*t).
Proof.
  intros A D B T.
  pose proof (lift_est F F _ eq_refl B T) as N.
  set (w:=Z.max 450 (lo v/2-24)).
  assert (U:(0<=w)%Z) by (unfold w;lia).
  assert (V:q w<=r 1%nat).
  { destruct (low_floor D) as [H K]. unfold w.
    destruct (Z.max_spec 450 (lo v/2-24)) as [[_ ->]|[_ ->]]; [|exact H].
    assert (X:(2*(lo v/2-24)<=x-48)%Z) by lia.
    rewrite Zle_Qle,inject_Z_mult,(qsub x 48) in X.
    change (q 2) with 2 in X. change (q 48) with 48 in X. unfold Qdiv in K.
    change (/2) with (1#2) in K. lra. }
  assert (L:(151*(100*w*Z.max 0 (F-10)/151)<=100*w*Z.max 0 (F-10))%Z) by lia.
  rewrite Zle_Qle,!inject_Z_mult in L.
  rewrite Zle_Qle in U. change (q 0) with 0 in U.
  change (q 151) with 151 in L. change (q 100) with 100 in L. nra.
Qed.

Theorem rebate {g p U u j r} (G:good g p) (H0:data U u j r) x s :
  adm g x -> (2<=j)%nat ->
  (forall i, (i<=j)%nat -> 0<=power u i) ->
  low x s -> available p x s ->
  q (prefix r (atx g x))<=ratio u j (pr u s j).
Proof.
  intros X B T L A.
  pose proof (extent _ _ G x X) as Z.
  pose proof (range _ _ G x X) as N.
  pose proof (pricing _ _ G x X) as W.
  assert (M:p x<=60).
  { pose proof (proj2 N) as F. rewrite Zle_Qle in F.
    change (q 960) with 960 in F. rewrite W. lra. }
  pose proof (positive_net _ _ _ M L A) as R.
  eapply Qle_trans; [|exact (pair u j x (p x) s B T R L)].
  unfold prefix. rewrite !inject_Z_plus.
  apply Qplus_le_compat.
  - apply Qplus_le_compat.
    + exact (proj1 (marked H0 _ _ (proj1 N) W)).
    + eapply floor_first; [exact Z|exact N|exact W|exact (power0 _ _ _ _ H0)|].
      apply nonneg_norm. apply T. lia.
  - eapply floor_next; [exact (proj2 Z)|exact L|exact (power1 _ _ _ _ H0)|].
    apply nonneg_norm. apply T. lia.
Qed.
End BandPrefix32.

Module BandCarry32.
Import BandStage32.
Import BandRead32 BandPrefix32.
Local Open Scope Q_scope.
Local Notation q := inject_Z.

Lemma activate {g p U u j r} (G:good g p) (H0:data U u j r) early d inc x v :
  adm g x -> (2<=j)%nat ->
  (early=true -> forall i, (i<=j)%nat -> 0<=power u i) ->
  need (state g p u j (build g early r d inc)) (recorded x) v ->
  paid u j (limit r d inc (atx g x) (idx g x)) v.
Proof.
  intros X J F H.
  pose proof (loose_at H) as T.
  apply pass_at in T. rewrite (mark_at G _ X) in T.
  unfold soften in T. destruct early; [|exact T].
  destruct (le (limit _ _ _ _ _) _) eqn:L; [|exact T].
  apply (paid_le _ _ _ _ _ L). cbn [paid]. apply norm_le. apply H.
  right. intros s V A. apply norm_le. eapply rebate; [exact G|exact H0|exact X|exact J|apply F;reflexivity|exact V|exact A].
Qed.

Lemma crossing_ok {g p U u j r} (G:good g p) (H0:data U u j r) inc x v :
  adm g x -> u<>O ->
  paid u j (from_u inc r (atx g x) (idx g x)) v ->
  need (origin g p (Nat.pred u) j inc) (crossing x) v.
Proof.
  intros X N T. destruct u; [contradiction|].
  destruct inc as [b|].
  - apply cross_at. apply up_paid. exact T.

  - intros w ->. rewrite (pr_a _ _ _). apply (below (S u) j).
    eapply Qle_trans; [|exact T].
    exact (proj2 (marked H0 _ _ (proj1 (range _ _ G _ X)) (pricing _ _ G _ X))).
Qed.

Lemma floor_mark {g p U u j r x v} :
  good g p -> data U u j r -> adm g x ->
  need (BandSlice32.tail p u j) (recorded x) v ->
  paid u j (Some (lowmark r (atx g x))) v.
Proof.
  intros G H0 X N. cbn [paid]. apply norm_le.
  eapply Qle_trans; [|exact (N _ eq_refl)]. apply norm_le.
  exact (proj1 (marked H0 _ _ (proj1 (range _ _ G _ X)) (pricing _ _ G _ X))).
Qed.
Lemma floor_pre {g p U u j r x v} :
  good g p -> data U u j r -> adm g x ->
  need (BandSlice32.tail p u j) (crossing x) v ->
  paid u j (Some (lowpre r (atx g x))) v.
Proof.
  intros G H0 X N. cbn [paid]. apply norm_le.
  eapply Qle_trans; [|exact (N _ eq_refl)]. apply norm_le.
  exact (priced H0 _ _ (proj1 (range _ _ G _ X)) (pricing _ _ G _ X)).
Qed.
End BandCarry32.

Module BandCost32.
Import BandStage32.
Import BandRead32 BandPrefix32.
Local Open Scope Q_scope.
Local Notation c := constant.
Local Notation q := inject_Z.

Lemma bare_split z :
  bare_cost z ≡ (BandAux32.M - c ((3#4)*q z)*diff a)%fps.
Proof. unfold bare_cost,BandAux32.M. ring. Qed.
Lemma mcost_upper {U u j r} (H0:data U u j r) z y :
  (0<=y<=3*z)%Z -> (gm r<=0)%Z ->
  -ratio u j (pr u (bare_cost z) j) <= q (cost r+(y*gm r+3)/4).
Proof.
  intros [A B] C0.
  assert (S:pr u (bare_cost z) ≡
     (pr u BandAux32.M - c ((3#4)*q z)*pr u (diff a))%fps).
  { unfold pr. rewrite bare_split. ring. }
  rewrite (S j).
  change (-ratio u j (pr u BandAux32.M j -
     mul (c ((3#4)*q z)) (pr u (diff a)) j)<=q (cost r+(y*gm r+3)/4)).
  rewrite norm_minus,(const_mul _ _ j). unfold scale. rewrite norm_mul.
  pose proof (BandAux32.gm_ok _ _ _ (aux _ _ _ _ H0)) as L.
  pose proof (BandAux32.jm_ok _ _ _ (aux _ _ _ _ H0)) as K.
  unfold BandAux32.approx in L,K. apply Qabs_Qle_condition in L.
  apply Qabs_Qle_condition in K.
  change (MeshPowerDefs32.normal u (pr u (diff a)) j)
    with (ratio u j (pr u (diff a) j)) in L.
  change (MeshPowerDefs32.normal u (pr u BandAux32.M) j)
    with (ratio u j (pr u BandAux32.M j)) in K.

  assert (Q0:ratio u j (pr u (diff a) j)<=q (gm r)).
  { unfold gm. rewrite inject_Z_plus. change (q 32) with 32. lra. }
  assert (P:(y*gm r<=4*((y*gm r+3)/4))%Z) by lia.
  rewrite Zle_Qle,inject_Z_mult,inject_Z_mult in P.
  rewrite Zle_Qle in A,C0. rewrite Zle_Qle,inject_Z_mult in B.
  rewrite inject_Z_plus. unfold cost. rewrite qsub.
  change (q 0) with 0 in *. change (q 3) with 3 in B.
  change (q 4) with 4 in P. change (q 600) with 600. nra.
Qed.
Lemma bare_paid {U u k r} (H0:data U u (S k) r) z y d v :
  (0<=y<=3*z)%Z -> angle r d=true ->
  paid u (S k) (mcost r d y) v ->
  paid u k (bare d) (v+pr u (bare_cost z) (S k)).
Proof.
  intros Z A B.
  destruct (bare d) as [w|] eqn:I0; [|exact Logic.I].
  apply back_paid. rewrite <-I0.
  unfold angle in A. rewrite I0 in A. apply Z.leb_le in A.
  pose proof (mcost_upper H0 _ _ Z A) as Q0.
  unfold mcost in B. rewrite I0 in B|-*.
  change (q ((100*w+150)/151+(cost r+(y*gm r+3)/4))<=ratio u (S k) v) in B.
  change (q ((100*w+150)/151)<=ratio u (S k) (v+pr u (bare_cost z) (S k))).
  rewrite inject_Z_plus in B. rewrite norm_plus. lra.
Qed.
End BandCost32.

Module BandDelete32.
Import BandStage32.
Import BandRead32 BandPrefix32.
Import BandCost32 BandCarry32.
Local Open Scope Q_scope.
Local Notation q := inject_Z.

Lemma shift_ratio u j v w e :
  ratio u j (v-w+e)==ratio u j v-ratio u j (w-e).
Proof. rewrite norm_plus,!norm_minus. ring. Qed.

Lemma pay_cut {g p u k} (G:good g p) x truecost d v (w e:Q) :
  adm g x ->
  BandDue32.bound u (S k) truecost x (w-e) ->
  paid u (S k) (bill truecost (atx g x) d) v ->
  paid u k d (v-w+e).
Proof.
  intros X B P. destruct truecost as [l|]; [|contradiction].
  destruct B as [S0 L]. pose proof (extent _ _ G x X) as [_ U].
  assert (J:(BandDue32.at_x l x<=BandDue32.at_x l (lo (atx g x)))%Z).
  { unfold BandDue32.at_x. pose proof (is_big _ _ G x X) as K.
    destruct (Z.ltb x 2000) eqn:F, (Z.ltb (lo (atx g x)) 2000) eqn:H1;
      first [apply Z.ltb_lt in F|apply Z.ltb_ge in F];
      first [apply Z.ltb_lt in H1|apply Z.ltb_ge in H1]; nia. }
  apply norm_ge in L. rewrite Zle_Qle in J.
  destruct d as [z|]; [|exact Logic.I]. apply back_paid.
  change (q ((100*z+150)/151+BandDue32.at_x l (lo (atx g x)))<=ratio u (S k) v) in P.
  change (q ((100*z+150)/151)<=ratio u (S k) (v-w+e)).
  rewrite inject_Z_plus in P. rewrite shift_ratio. lra.
Qed.

Lemma covered_fee {g p U u k r} (G:good g p) (T:data U u (S k) r)
    d C :
  (forall x v, adm g x -> need C (recorded x) v ->
    paid u (S k) (cut r d (atx g x) (idx g x)) v) ->
  forall h a0 a1 n gain z E wait m, k=(m+length h)%nat ->
    Book h a0 a1 -> h<>[] -> (0<=n)%Z -> (18*n<=gain)%Z -> (24<=z)%Z ->
    second h gain z -> Delete (axis wait) E -> adm g (first h) ->
    favorable u m (axis wait) E \/
    (forall v, need C (recorded (first h)) v ->
      claim (state g p u k d) wait (first h)
        (v-pr u (adjust h n gain ((3#4)*q z) (axis wait)) (S k)+pr u E m)).
Proof.
  intros P h a0 a1 n gain z E wait m K B D X L Z J Y R.
  destruct wait.
  - destruct (charge0 _ _ _ _ T h a0 a1 n gain z E m
       (f_equal S K) B D X L Z J Y) as [A|A]; [now left|].
    right. intros v M. apply pass_at.
    exact (pay_cut G _ _ _ _ _ _ R A (proj1 (paid_pair _ _ _ _ _ (P _ _ R M)))).
  - destruct (charge1 _ _ _ _ T h a0 a1 n gain z E m
       (f_equal S K) B D X L Z J Y) as [A|A]; [now left|].
    right. intros v M. apply cross_at.
    exact (pay_cut G _ _ _ _ _ _ R A (proj2 (paid_pair _ _ _ _ _ (P _ _ R M)))).
Qed.
End BandDelete32.

Module BandOmit32.
Import BandStage32.
Import BandRead32 BandPrefix32.
Import BandCost32 BandCarry32.
Import BandDelete32.
Local Open Scope Q_scope.

Lemma down_ok {g p U u k r} (G:good g p) (T:data U u (S k) r)
    d C :
  angle r d=true ->
  (forall x v, adm g x -> need C (recorded x) v ->
    paid u (S k) (cut r d (atx g x) (idx g x)) v) ->
  (forall x v, adm g x -> need C (crossing x) v ->
    paid u (S k) (absorb r d (atx g x)) v) ->
  (forall v, need C bare_stage v -> paid u (S k) (mcost r d 3200) v) ->
  down g u k (state g p u k d) C.
Proof.
  intros A B D V. constructor; [|exact (covered_fee G T _ _ B)].
  intros i x n v J K L. apply bare_at. assert (H0:i=cold \/ i<>cold) by (destruct i; [left|right|right];congruence).
  destruct H0 as [Y|Y].
  - subst i. destruct (J eq_refl) as [Z [_ X]].
    pose proof (D x v X L) as P. unfold absorb in P.
    pose proof (merge _ _ G _ n X Z) as F.
    rewrite (proj2 (Z.eqb_neq (sink (atx g x)) 0) ltac:(lia)) in P.
    eapply bare_paid; [exact T| |exact A|exact P]. lia.
  - assert (I0:need C bare_stage v) by (destruct i; [contradiction|exact L|exact L]).
    eapply bare_paid; [exact T| |exact A|exact (V _ I0)]. pose proof (K Y). lia.
Qed.

Theorem finish g p U : good g p -> bridge_ok g p U.
Proof.
  intros G u k r d T R. unfold bridge in R.
  rewrite !Bool.andb_true_iff in R. destruct R as [[A B] X].
  apply (down_ok G T d _ A).
  - intros x v Y P. pose proof (every_true G _ Y _ X) as H0.
    apply andb_prop in H0 as [K _].
    eapply paid_le; [exact K|exact (floor_mark G T Y P)].
  - intros x v Y P. pose proof (every_true G _ Y _ X) as H0.
    apply andb_prop in H0 as [_ K].
    eapply paid_le; [exact K|exact (floor_pre G T Y P)].
  - intros v P. eapply paid_le; [exact B|exact (low_bare T _ _ P)].
Qed.
End BandOmit32.

Module BandFire32.
Import BandStage32.
Import BandRead32 BandPrefix32.
Local Open Scope Q_scope.
Local Notation q := inject_Z.

Lemma rollout {A} {u j} {v:Q} (l:list A) f init :
  paid u j (fold_right (fun t z=>either (f t) z) init l) v ->
  forall t, In t l -> paid u j (f t) v.
Proof.
  induction l as [|a l IH]; [intros _ t K;contradiction|]. intros P t [K|K].
  - subst t. exact (proj1 (paid_pair _ _ _ _ _ P)).
  - apply IH; [exact (proj2 (paid_pair _ _ _ _ _ P))|exact K].
Qed.

Lemma renew {g p} (G:good g p) u j b r d early inc x v :
  adm g x -> (2000<=x)%Z -> b=build g early r d inc ->
  need (state g p u j b) bare_stage v ->
  paid u j (plus (get (marks b) (idx g x)) (-e r 3)) v.
Proof.
  intros X K -> N. apply bare_at in N.
  apply (fold_at G x X) in N. unfold renewal in N.
  rewrite (proj2 (Z.leb_le _ _) (proj2 (is_big _ _ G _ X) K)) in N.
  exact N.
Qed.

Lemma erased u j d z w v :
  q z<=ratio u j w ->
  paid u j (plus d (-z)) v -> paid u j d (v+w).
Proof.
  destruct d as [t|]; [|tauto].
  change (q z<=ratio u j w -> q (t+-z)<=ratio u j v -> q t<=ratio u j (v+w)).
  rewrite inject_Z_plus,inject_Z_opp,norm_plus. lra.
Qed.
Lemma run_fire {g p U u j r} (G:good g p) (T:data U u j r) d early inc
    i x z y E v :
  (i=cold -> z=(x+4)%Z /\ adm g x) ->
  hop z y E -> enter i cold y -> adm g y ->
  need (state g p u j (build g early r d inc)) (beginning i x) v ->
  pass (state g p u j (build g early r d inc)) y (v+pr u E j).
Proof.
  intros I0 H1 [Y K] R N. apply pass_at.
  assert (A:i=cold \/ i<>cold) by (destruct i; [left|right|right];congruence).
  destruct A as [Q0|Q0].
  - subst i. destruct (I0 eq_refl) as [-> X].
    destruct (launch _ _ G _ _ _ X H1 Y) as [m [L M]].
    apply cross_at in N. rewrite (pre_at G _ X) in N.
    unfold BandBook32.price in N.
    eapply erased; [exact (fee_bound T _ _ M)|].
    exact (rollout _ _ _ N (idx g y,m) L).

  - assert (M:allows 3 E).
    { destruct H1 as [n|n l A]; [now left|].
      destruct (Z.eq_dec l 0) as [->|B]; [now right;left|].
      replace l with 1%Z by lia. now right;right. }
    assert (N0:need (state g p u j (build g early r d inc)) bare_stage v)
      by (destruct i; [contradiction|exact N|exact N]).
    eapply erased; [exact (fee_bound T _ _ M)|].
    exact (renew G _ _ _ _ _ _ _ y v R (K Q0) eq_refl N0).
Qed.
End BandFire32.

Module BandLocal32.
Import BandStage32.
Import BandRead32 BandPrefix32.
Import BandCarry32 BandCost32 BandOmit32 BandFire32.
Local Open Scope Q_scope.

Lemma edge_inside {g p U u j r} (G:good g p) (T:data U u j r)
    last b x :
  every g (inside r last b)=true ->
  adm g x -> last=true ->
  need (state g p u j b) (crossing x) (pr u (a*tagfee p x)%fps j).
Proof.
  intros V X ->. pose proof (every_true G _ X _ V) as K.
  apply andb_prop in K as [_ P]. apply cross_at.
  eapply paid_le; [exact P|].
  exact (priced T _ _ (proj1 (range _ _ G x X)) (pricing _ _ G x X)).
Qed.

Lemma cap_inside {g p U u j r} (G:good g p) (T:data U u j r)
    last b x :
  every g (inside r last b)=true ->
  adm g x -> (2000<=x)%Z ->
  pass (state g p u j b) x (pr u (constant 60+constant 100000*U)%fps j).
Proof.
  intros V X Y. pose proof (every_true G _ X _ V) as K.
  unfold inside in K. apply andb_prop in K as [P _].
  rewrite (proj2 (Z.leb_le _ _) (proj2 (is_big _ _ G _ X) Y)) in P.
  apply pass_at. eapply paid_le; [exact P|]. exact (room T).
Qed.

Lemma floor_zero {g p U j r} (G:good g p) (T:data U O j r)
    d x v :
  adm g x -> pass (state g p O j (build g false r d None)) x v ->
  p x*Cone27.test j<=v.
Proof.
  intros X P. apply pass_at in P. rewrite (mark_at G _ X) in P.
  change (paid O j (either (Some (unitmark r (atx g x))) (cut r d (atx g x) (idx g x))) v) in P.
  apply paid_pair in P as [D _]. apply (below O j).
  assert (F:pr O (constant (p x)) ≡ mul (constant (p x)) Cone27.test)
    by (unfold pr; cbn [power]; ring).
  pose proof (proj2 (marked T _ _ (proj1 (range _ _ G x X)) (pricing _ _ G x X))) as B.
  rewrite (F j),(const_mul _ _ j) in B. eapply Qle_trans; [exact B|exact D].
Qed.

Theorem cells g p U : good g p -> run_ok g p U.
Proof.
  intros G u k early r d inc left last b T B I0 F H1 W.
  unfold proceed in W.
  match type of W with context [if ?b0 then _ else _] => destruct b0 eqn:C0 end;
    [injection W as <-|discriminate].
  apply andb_prop in C0 as [K0 C0]. apply andb_prop in K0 as [A V].
  split.
  - constructor.
    + intros x v X K _ P. subst u. destruct (I0 eq_refl) as [X1 X2]. subst inc early.
      exact (floor_zero G T _ _ _ X P).
    + intros x s X L R P w [I|I]; [exact (P _ I)|exact (I s L R)].
    + intros x v X P. exact (loose_at P).
    + intros x X Y. exact (cap_inside G T last _ _ V X Y).
    + intros x K X. exact (edge_inside G T last _ _ V X (H1 K)).
    + exact (run_fire G T d early inc).
  - split.
    + apply (down_ok G T d _ A).
      * intros x v X P. pose proof (activate G T _ _ _ _ _ X B F P) as H2.
        exact (proj2 (paid_pair _ _ _ _ _ H2)).
      * intros x v X P. apply cross_at in P. rewrite (pre_at G _ X) in P.
        unfold BandBook32.price in P. eapply pay_base. exact P.
      * intros v P. apply bare_at in P. cbn [build bare] in P.
        apply (pay_base _ _ (fun x=>x) _ _ _ P).

    + split.
      * intros N x v X P. pose proof (activate G T _ _ _ _ _ X B F P) as H2.
        exact (crossing_ok G T inc x v X N (proj1 (paid_pair _ _ _ _ _ H2))).
      * intro M. subst left. exact C0.
Qed.

Theorem local g p U : good g p -> run_ok g p U /\ bridge_ok g p U.
Proof. intro G. split; [now apply cells|now apply finish]. Qed.
End BandLocal32.
End BandTransfer32.

Module BandWord32.
(* Checked biased arithmetic for the #32 finite graph recurrence.
   0 = minus infinity, 1..2^54-1 = finite (bias 2^53), all other
   words = failure.  Failure can never disappear through a max. *)
Import ZArith Lia Bool Uint63.
Local Open Scope Z_scope.
Local Notation val := Uint63.to_Z.
Definition B := 9007199254740992.
Definition bias := 9007199254740992%uint63.
Definition bad := 18014398509481984%uint63.
Definition valid x := Uint63.ltb x bad.
Definition live x := Uint63.leb 1 x.
Definition finish x := if live x then x else bad.
Definition read x : BandBook32.item := if live x then Some (val x-B) else None.
Definition agrees (x:int) X := valid x=true -> read x=X.
Definition pack z :=
  if ((-B <? z) && (z <? B))%bool then Uint63.of_Z (B+z) else bad.
Definition either x y := if Uint63.leb x y then y else x.
Definition le x y := (valid y && Uint63.leb x y)%bool.
Definition plus x y :=
  if live x then if (valid x && valid y)%bool
    then finish (Uint63.sub (Uint63.add x y) bias) else bad else 0%uint63.
Definition back x :=
  if live x then if valid x
    then ((100*x+459367161991790742)/151)%uint63 else bad else 0%uint63.
Definition up x :=
  if live x then if valid x then
    let y:=(20*x+18)%uint63 in
    if Uint63.leb bias y then finish ((y-bias)/19)%uint63 else bad
    else bad else 0%uint63.

Lemma fits x : valid x=true <-> val x<2*B.
Proof. unfold valid. rewrite Uint63.ltb_spec. reflexivity. Qed.
Lemma alive x : live x=true <-> 1<=val x.
Proof. unfold live. rewrite Uint63.leb_spec. reflexivity. Qed.
Lemma dead x : live x=false -> val x=0.
Proof.
  intro H. pose proof (to_Z_bounded x). apply Bool.not_true_iff_false in H.
  rewrite alive in H. lia.
Qed.
Lemma unused X : agrees bad X.
Proof. unfold agrees. discriminate. Qed.
Lemma zero_ok : agrees 0 None.
Proof. reflexivity || (intros _; reflexivity). Qed.
Lemma pack_ok z : agrees (pack z) (Some z).
Proof.
  unfold pack. destruct ((-B <? z) && (z <? B))%bool eqn:E; [|apply unused].
  rewrite andb_true_iff,!Z.ltb_lt in E. intros _. unfold read.
  assert (K:val (of_Z (B+z))=B+z)
    by (rewrite of_Z_spec,Z.mod_small; [reflexivity|unfold B,wB,size in *;lia]).
  rewrite (proj2 (alive _) ltac:(rewrite K;lia)),K. f_equal. lia.
Qed.

Lemma selected {x y} : Uint63.leb x y=true -> valid y=true -> valid x=true.
Proof. rewrite Uint63.leb_spec,!fits. lia. Qed.
Lemma read_max x y : val x<=val y -> BandBook32.either (read x) (read y)=read y.
Proof.
  intros H. unfold read. destruct (live x) eqn:E; [|reflexivity].
  apply alive in E. rewrite (proj2 (alive y) ltac:(lia)).
  cbn [BandBook32.either]. now rewrite Z.max_r by lia.
Qed.
Lemma read_le x y : val x<=val y -> BandBook32.le (read x) (read y)=true.
Proof.
  intro H. unfold read. destruct (live x) eqn:E; [|reflexivity].
  apply alive in E. rewrite (proj2 (alive y) ltac:(lia)).
  cbn [BandBook32.le]. apply Z.leb_le. lia.
Qed.
Lemma either_ok x y X Y : agrees x X -> agrees y Y ->
  agrees (either x y) (BandBook32.either X Y).
Proof.
  intros A C. unfold either. destruct (lebP x y) as [K|K]; intro H.
  - rewrite <- (C H), <- (A ltac:(apply fits in H;apply fits;lia)). symmetry. apply read_max. lia.
  - rewrite <- (A H), <- (C ltac:(apply fits in H;apply fits;lia)).
    transitivity (BandBook32.either (read y) (read x)).
    + symmetry. apply read_max. lia.
    + destruct (read y),(read x); cbn [BandBook32.either]; auto. now rewrite Z.max_comm.
Qed.
Lemma le_ok x y X Y : agrees x X -> agrees y Y ->
  le x y=true -> BandBook32.le X Y=true.
Proof.
  intros A C. unfold le. rewrite andb_true_iff. intros [V L].
  rewrite <- (C V), <- (A (selected L V)). apply read_le. now apply Uint63.leb_spec.
Qed.
Lemma le_same {x y X Y} : agrees x X -> agrees y Y -> valid x=true -> valid y=true ->
  le x y=BandBook32.le X Y.
Proof.
  intros A C U V. rewrite <- (A U), <- (C V). unfold le. rewrite V. cbn [andb].
  destruct (lebP x y) as [K|K]; [symmetry;apply read_le;lia|].
  pose proof (to_Z_bounded y). unfold read. rewrite (proj2 (alive x) ltac:(lia)).
  destruct (live y); [|reflexivity]. cbn [BandBook32.le].
  symmetry. apply Z.leb_gt. lia.
Qed.

Lemma finish_ok x z : val x=(B+z) mod wB ->
  -4000000000000000000<=B+z<wB -> agrees (finish x) (Some z).
Proof.
  intros E H. unfold finish. destruct (live x) eqn:L; [|apply unused].
  intro V. unfold read. rewrite L. apply fits in V.
  destruct (Z_le_gt_dec 0 (B+z)).
  - rewrite Z.mod_small in E by lia. f_equal. lia.
  - assert (A:(B+z) mod wB=B+z+wB).
    { symmetry. apply Z.mod_unique with (-1); unfold wB,size in *;lia. }
    rewrite A in E. unfold B,wB,size in *. lia.
Qed.

Lemma plus_ok x y X z : agrees x X -> agrees y (Some z) ->
    agrees (plus x y) (BandBook32.plus X z).
Proof.
  intros A C. unfold plus. destruct (live x) eqn:L.
  - destruct (valid x && valid y)%bool eqn:F; [|apply unused].
    apply andb_true_iff in F as [V W]. specialize (C W). rewrite <- (A V).
    unfold read in *. rewrite L. destruct (live y) eqn:E in C; [|discriminate].
    inversion C; subst z. cbn [BandBook32.plus option_map].
    apply fits in V,W. apply alive in L,E. apply finish_ok.
    + rewrite sub_spec,add_spec. change (val bias) with B.
      rewrite (Z.mod_small (val x+val y)) by (unfold B,wB,size in *;lia).
      f_equal. ring.
    + unfold B,wB,size in *;lia.
  - rewrite <- (A ltac:(apply fits; apply dead in L;unfold B;lia)).
    unfold read. rewrite L. exact zero_ok.
Qed.
Lemma back_ok x X : agrees x X -> agrees (back x) (BandBook32.back X).
Proof.
  intro A. unfold back. destruct (live x) eqn:L.
  - destruct (valid x) eqn:V; [|apply unused].
    rewrite <- (A V). unfold read. rewrite L. cbn [BandBook32.back option_map].
    apply fits in V. apply alive in L. intros _. unfold read.
    assert (K:val ((100*x+459367161991790742)/151)%uint63 =
      (100*(val x-B)+150)/151+B).
    { rewrite div_spec,add_spec,mul_spec.
      change (val 100%uint63) with 100. change (val 151%uint63) with 151.
      change (val 459367161991790742%uint63) with 459367161991790742.
      rewrite (Z.mod_small (100*val x)),Z.mod_small by (unfold wB,size,B in *;lia).
      rewrite <- Z.div_add by lia. unfold B. f_equal. ring. }
    rewrite (proj2 (alive _) ltac:(rewrite K;unfold B in *;lia)),K. f_equal. lia.
  - rewrite <- (A ltac:(apply fits; apply dead in L;unfold B;lia)).
    unfold read. rewrite L. exact zero_ok.
Qed.

Lemma up_ok x X : agrees x X -> agrees (up x) (BandBook32.up X).
Proof.
  intro A. unfold up. destruct (live x) eqn:L.
  - destruct (valid x) eqn:V; [|apply unused].
    rewrite <- (A V). unfold read. rewrite L. cbn [BandBook32.up option_map].
    apply fits in V. apply alive in L.
    set (y:=(20*x+18)%uint63). destruct (Uint63.leb bias y) eqn:P; [|apply unused].
    apply Uint63.leb_spec in P. change (val bias) with B in P.
    assert (K:val y=20*val x+18).
    { unfold y. rewrite add_spec,mul_spec.
      change (val 20%uint63) with 20. change (val 18%uint63) with 18.
      rewrite (Z.mod_small (20*val x)),Z.mod_small; unfold B,wB,size in *;lia. }
    apply finish_ok.
    + rewrite div_spec,sub_spec. change (val bias) with B. change (val 19%uint63) with 19.
      rewrite (Z.mod_small (val y-B)) by (unfold B,wB,size in *;lia).
      rewrite (Z.add_comm B), <- Z.div_add by lia.
      rewrite Z.mod_small by (unfold B,wB,size in *;lia). rewrite K. f_equal. ring.
    + unfold B,wB,size in *;lia.
  - rewrite <- (A ltac:(apply fits; apply dead in L;unfold B;lia)).
    unfold read. rewrite L. exact zero_ok.
Qed.
End BandWord32.

Module BandMul32.
(* A common bias divisible by the denominators 1,4,16,151,320.
   Only the coefficient encoding below uses Z, once per row. *)
Import ZArith Bool Uint63 Lia.
Import BandWord32.
Local Open Scope Z_scope.
Local Notation val := Uint63.to_Z.
Definition C := 3242700308480.
Definition base := 3242700308480%uint63.
Definition small z :=
  if ((-C <=? z) && (z <=? C))%bool then Uint63.of_Z (C+z) else bad.
Definition factor z :=
  if ((0<=?z) && (z<=?500000))%bool then Uint63.of_Z z else bad.
Definition small_ok x z := Uint63.leb x 6485400616960=true -> val x=C+z.
Definition factor_ok y v := Uint63.leb y 500000=true -> val y=v.
Lemma mk_small z : small_ok (small z) z.
Proof.
  unfold small_ok,small. destruct ((-C <=? z) && (z <=? C))%bool eqn:E; [|discriminate].
  rewrite andb_true_iff,!Z.leb_le in E. intros _.
  rewrite of_Z_spec,Z.mod_small; [reflexivity|unfold C,wB,size in *;lia].
Qed.
Lemma mk_factor z : factor_ok (factor z) z.
Proof.
  unfold factor_ok,factor. destruct ((0<=?z) && (z<=?500000))%bool eqn:E; [|discriminate].
  rewrite andb_true_iff,!Z.leb_le in E. intros _.
  rewrite of_Z_spec,Z.mod_small; [reflexivity|unfold wB,size in *;lia].
Qed.

Definition scaled x y d t :=
  if (Uint63.leb x 6485400616960 && Uint63.leb y 500000)%bool
  then finish (((x*y+t)/d+bias)-y*(base/d))%uint63
  else bad.
Definition divisor d t := 1<=val d<=320 /\ val t<val d /\ C mod val d=0.

Lemma scaled_ok x y d t a b : small_ok x a -> factor_ok y b -> divisor d t ->
    agrees (scaled x y d t) (Some ((b*a+val t)/val d)).
Proof.
  intros X Y (D & T & R). unfold scaled.
  destruct (Uint63.leb x 6485400616960 && Uint63.leb y 500000)%bool eqn:F;
    [|apply unused].
  apply andb_true_iff in F as [V W].
  specialize (X V). specialize (Y W). apply Uint63.leb_spec in V,W.
  change (val x<=6485400616960) in V. change (val y<=500000) in W.
  pose proof (to_Z_bounded x). pose proof (to_Z_bounded y).
  pose proof (to_Z_bounded t).
  assert (L:0<=val x*val y<=3242700308480000000) by nia.
  assert (P:0<= (val x*val y+val t)/val d <=3242700308480000320).
  { split; [apply Z.div_pos;lia|apply Z.div_le_upper_bound;nia]. }
  assert (Q:0<=C/val d<=C).
  { unfold C. split; [apply Z.div_pos;lia|apply Z.div_le_upper_bound;nia]. }
  assert (A:0<=val y*(C/val d)<=1621350154240000000) by (unfold C in *;nia).
  assert (E:(val x*val y+val t)/val d=(b*a+val t)/val d+val y*(C/val d)).
  { rewrite <- Z.div_add by lia.
    pose proof (Z.div_mod C (val d) ltac:(lia)). f_equal. nia. }
  apply finish_ok.
  - rewrite sub_spec,add_spec,mul_spec,!div_spec.
    change (val base) with C. change (val bias) with B.
    rewrite add_spec,mul_spec.
    rewrite (Z.mod_small (val x*val y)),(Z.mod_small (val x*val y+val t)),
      (Z.mod_small (val y*(C/val d))), (Z.mod_small (_/val d+B))
        by (unfold wB,size,B in *;lia).
    f_equal. lia.
  - unfold wB,size,B in *. lia.
Qed.
End BandMul32.

Module BandPlan32.
(* Compile graph factors once, and input coefficients once per row.
   The inner vertex and edge loops operate solely on machine integers. *)
Import ZArith Lia List Uint63.
Import BandGraphDefs32 BandWord32 BandMul32 ListNotations.
Module ZB := BandBook32.
Local Open Scope Z_scope.
Local Notation val := Uint63.to_Z.

Record node := Node {
  large:bool; bucket:int; factorM:int; factorP:int;
  forward:int; previous:int; sink4:option int; children:list (nat*nat)
}.
Definition plan v := Node (2000<=?lo v) (factor (lo v))
  (factor (fee v)) (factor (19*fee v))
  (factor (16*(lo v-12)-fee v)) (factor (100*Z.max 450 (lo v/2-24)))
  (if sink v =? 0 then None else Some (factor (3*(sink v+4))))
  (links v).
Definition prepare g := map plan (vs g).
Definition fee_hi r :=
  let c:=small (ZB.aq r+10) in fun v=>scaled c (factorM v) 16 15.
Definition fee_lo r :=
  let c:=small (ZB.aq r-10) in fun v=>scaled c (factorM v) 16 0.
Definition fee_next r :=
  let c:=small (ZB.next r-10) in fun v=>scaled c (factorP v) 320 0.
Definition prefix r :=
  let lo:=fee_lo r in
  let c:=small (Z.max 0 (ZB.fq r-10)) in
  let d:=small (Z.max 0 (ZB.prev r-10)) in
  fun v=>plus (plus (lo v) (scaled c (forward v) 16 0)) (scaled d (previous v) 151 0).
Definition charge (f:BandDue32.charge) : node->int->int :=
  match f with
  | None=>fun _ _=>0%uint63
  | Some l=>
    let s:=small (BandDue32.slope l) in
    let a:=pack (BandDue32.base0 l) in
    let b:=pack (BandDue32.base1 l) in
    fun v x=>plus (back x)
      (plus (scaled s (bucket v) 1 0) (if large v then b else a))
  end.
Definition chargeM r :=
  let k:=pack (ZB.cost r) in let m:=small (ZB.gm r) in
  fun x y=>plus (back x) (plus k (scaled m y 4 3)).
Definition edges r : nat->int :=
  let a:=pack (-ZB.e r 1) in let b:=pack (-ZB.e r 2) in let c:=pack (-ZB.e r 3) in
  fun m=>match m with O=>bias | 1%nat=>a | 2%nat=>b | _=>c end.

Lemma calc x y d t : divisor d t ->
  agrees (scaled (small x) (factor y) d t) (Some ((y*x+val t)/val d)).
Proof. apply scaled_ok; [apply mk_small|apply mk_factor]. Qed.
Ltac div_ok := unfold divisor; vm_compute;repeat split;congruence.
Lemma fee_hi_ok r v : agrees (fee_hi r (plan v)) (Some (ZB.unitmark r v)).
Proof. apply calc. div_ok. Qed.
Lemma fee_lo_ok r v : agrees (fee_lo r (plan v)) (Some (ZB.lowmark r v)).
Proof.
  unfold ZB.lowmark. rewrite <- (Z.add_0_r (ZB.fee16 v*(ZB.aq r-10))).
  apply calc. div_ok.
Qed.
Lemma fee_next_ok {r v} : agrees (fee_next r (plan v)) (Some (ZB.lowpre r v)).
Proof.
  unfold ZB.lowpre. rewrite <- (Z.add_0_r (19*ZB.fee16 v*(ZB.next r-10))).
  apply calc. div_ok.
Qed.
Lemma sum_ok x y a b : agrees x (Some a) -> agrees y (Some b) ->
  agrees (plus x y) (Some (a+b)).
Proof. exact (plus_ok x y (Some a) b). Qed.
Lemma prefix_ok r v : agrees (prefix r (plan v)) (Some (ZB.prefix r v)).
Proof.
  unfold prefix,ZB.prefix. apply sum_ok.
  - apply sum_ok; [apply fee_lo_ok|].
    rewrite <- (Z.add_0_r ((16*(lo v-12)-ZB.fee16 v)*Z.max 0 (ZB.fq r-10))).
    apply calc. div_ok.
  - rewrite <- (Z.add_0_r (100*Z.max 450 (lo v/2-24)*Z.max 0 (ZB.prev r-10))).
    apply calc. div_ok.
Qed.
Lemma charge_ok f v x X : agrees x X ->
  agrees (charge f (plan v) x) (ZB.bill f v X).
Proof.
  intros H. destruct f as [l|]; [|exact zero_ok].
  cbn [ZB.bill charge]. apply plus_ok; [apply back_ok;assumption|].
  unfold BandDue32.at_x. apply sum_ok.
  - rewrite Z.mul_comm, <- (Z.div_1_r (lo v*BandDue32.slope l)).
    rewrite <- (Z.add_0_r (lo v*BandDue32.slope l)). apply calc. div_ok.
  - cbn [plan large]. destruct (2000<=?lo v) eqn:E,(lo v<?2000) eqn:F;
      try apply pack_ok; apply Z.leb_le in E || apply Z.leb_gt in E;
      apply Z.ltb_lt in F || apply Z.ltb_ge in F; lia.
Qed.
Lemma chargeM_ok r x X y v : agrees x X -> factor_ok y v ->
  agrees (chargeM r x y)
    (ZB.plus (ZB.back X) (ZB.cost r+(v*ZB.gm r+3)/4)).
Proof.
  intros A Y. apply plus_ok; [exact (back_ok _ _ A)|].
  apply sum_ok; [apply pack_ok|]. apply scaled_ok; [apply mk_small|assumption|div_ok].
Qed.
Lemma edges_ok r m : agrees (edges r m) (Some (-ZB.e r m)).
Proof.
  destruct m as [|[|[|m]]]; [intros _;reflexivity|apply pack_ok..].
Qed.
End BandPlan32.

Module BandPorts32.
Import ZArith Bool Uint63 Lia List.
Import BandGraphDefs32 BandWord32 BandMul32 BandPlan32 ListNotations.
Local Open Scope Z_scope.

Record book := Ports { marks:list int; pre:list int; bare:int }.
Definition decode d := ZB.Ports (map read (marks d)) (map read (pre d)) (read (bare d)).
Definition blank := Ports [] [] 0.
Definition sealed d :=
  (valid (bare d) && forallb valid (marks d) && forallb valid (pre d))%bool.
Definition get (s:list int) i := nth i s 0%uint63.
Definition from_u (incoming:option book) r :=
  match incoming with
  | None=>let f:=fee_hi r in fun (i:nat) v=>f v
  | Some p=>fun i (_:node)=>up (get (pre p) i)
  end.
Definition cut r d :=
  let w:=charge (ZB.wline r) in let m:=charge (ZB.mline r) in
  fun i v=>either (w v (get (marks d) i)) (m v (get (pre d) i)).
Definition soften (early:bool) r :=
  if early then let f:=prefix r in fun v x=>
    let y:=f v in
    if valid y then if le x y then 0%uint63 else x else bad
  else fun _ x=>x.
Definition ds ns early r d incoming :=
  let a:=from_u incoming r in let h:=cut r d in let s:=soften early r in
  ZB.indexed (fun i v=>s v (either (a i v) (h i v))) O ns.
Definition absorb r d :=
  let f:=chargeM r in fun v=>
    match sink4 v with None=>0%uint63 | Some y=>f (bare d) y end.
Definition price r d D :=
  let e:=edges r in let a:=absorb r d in
  fun v=>fold_right (fun t p=>either (plus (get D (fst t)) (e (snd t))) p)
    (a v) (children v).
Definition renewal r D :=
  let e:=edges r 3%nat in fun i v=>
    if large v then plus (get D i) e else 0%uint63.
Definition build ns early r d incoming :=
  let D:=ds ns early r d incoming in
  Ports D (map (price r d D) ns)
    (fold_right either (chargeM r (bare d) 3200) (ZB.indexed (renewal r D) O ns)).

Lemma get_ok D i : agrees (get D i) (ZB.get (map read D) i).
Proof.
  induction D in i|-*; destruct i; [exact zero_ok|exact zero_ok|intros _;reflexivity|apply IHD].
Qed.
Lemma from_u_ok {incoming r v i} : agrees (from_u incoming r i (plan v))
  (ZB.from_u (option_map decode incoming) r v i).
Proof. destruct incoming; [apply up_ok,get_ok|apply fee_hi_ok]. Qed.
Lemma cut_ok {r d i v} : agrees (cut r d i (plan v)) (ZB.cut r (decode d) v i).
Proof. apply either_ok; apply charge_ok; apply get_ok. Qed.
Lemma soften_ok {early r x X v} : agrees x X ->
  agrees (soften early r (plan v) x) (ZB.soften early r v X).
Proof.
  intro A. destruct early; [|assumption].
  cbn [soften ZB.soften]. pose proof (prefix_ok r v) as K.
  destruct (valid (prefix r (plan v))) eqn:Y; [|apply unused].
  destruct (valid x) eqn:V.
  - rewrite (le_same A K V Y).
    destruct (ZB.le X _); [exact zero_ok|exact A].
  - destruct (le x (prefix r (plan v))) eqn:L.
    + apply Bool.andb_true_iff in L as [_ E].
      rewrite (selected E Y) in V. discriminate.
    + intros U. congruence.
Qed.
Lemma ds_ok {g early r d i} : forallb valid (ds (prepare g) early r d i)=true ->
  map read (ds (prepare g) early r d i)=
    ZB.ds g early r (decode d) (option_map decode i).
Proof.
  unfold ds,prepare,ZB.ds,ZB.each. generalize O. generalize (vs g).
  induction l as [|v l IH]; intros j; cbn [ZB.indexed map forallb]; [reflexivity|].
  rewrite andb_true_iff. intros [V T]. f_equal.
  - exact (soften_ok (either_ok _ _ _ _ (from_u_ok) (cut_ok)) V).
  - exact (IH _ T).
Qed.
Lemma absorb_ok r d v : agrees (absorb r d (plan v)) (ZB.absorb r (decode d) v).
Proof.
  unfold absorb,ZB.absorb. cbn [sink4 plan]. destruct (sink v =? 0); [exact zero_ok|].
  apply chargeM_ok; [intros _;reflexivity|apply mk_factor].
Qed.
Lemma price_ok {r d D v} : agrees (price r d D (plan v))
    (ZB.price r (decode d) (map read D) v).
Proof.
  unfold price,ZB.price. cbn [children plan]. induction (links v) as [|t l IH].
  - apply absorb_ok.
  - apply either_ok; [apply plus_ok; [apply get_ok|apply edges_ok]|exact IH].
Qed.
Lemma renewal_ok r D v i : agrees (renewal r D i (plan v))
    (ZB.renewal r (map read D) i v).
Proof.
  unfold renewal,ZB.renewal. cbn [large plan]. destruct (2000<=?lo v).
  - apply plus_ok; [apply get_ok|apply edges_ok].
  - exact zero_ok.
Qed.

Lemma prices_ok {r d D l} : forallb valid (map (price r d D) (map plan l))=true ->
  map read (map (price r d D) (map plan l))=
  map (ZB.price r (decode d) (map read D)) l.
Proof.
  induction l as [|v l IH]; cbn [map forallb]; [reflexivity|].
  rewrite andb_true_iff. intros [V T]. f_equal; [exact (price_ok V)|now apply IH].
Qed.
Lemma bare_ok {g r d D} : agrees
    (fold_right either (chargeM r (bare d) 3200)
       (ZB.indexed (renewal r D) O (prepare g)))
    (fold_right ZB.either (ZB.mcost r (decode d) 3200)
       (ZB.each g (ZB.renewal r (map read D)))).
Proof.
  unfold prepare,ZB.each. generalize O. generalize (vs g).
  induction l as [|v l IH]; intro j.
  - apply chargeM_ok; intros _; reflexivity.
  - apply either_ok; [apply renewal_ok|apply IH].
Qed.
Lemma build_ok {g early r d i} :
  sealed (build (prepare g) early r d i)=true ->
  decode (build (prepare g) early r d i)=
    ZB.build g early r (decode d) (option_map decode i).
Proof.
  unfold decode at 1. unfold sealed,build,ZB.build. cbn [marks bare pre].
  rewrite !andb_true_iff. intros [[B D] P].
  rewrite <- (ds_ok D).
  f_equal; [exact (prices_ok P)|exact (bare_ok B)].
Qed.
End BandPorts32.

Module BandFast32.
(* Public progress interface. [prepare] can be shared across all rows.
   The two simulations are implications: an arithmetic overflow or a
   failed comparison is never a witness for the Z check. *)
Import ZArith Bool Uint63 List.
Import BandGraphDefs32 BandWord32 BandPlan32 BandPorts32.
Local Open Scope Z_scope.
Definition book := BandPorts32.book.
Definition blank := BandPorts32.blank.
Definition decode := BandPorts32.decode.
Definition prepare := BandPlan32.prepare.
Lemma blank_eq : decode blank=ZB.blank.
Proof. reflexivity. Qed.

Definition every ns (f:nat->node->bool) :=
  forallb (fun x=>x) (ZB.indexed f O ns).
Definition angle r d := if live (bare d) then ZB.gm r <=? 0 else true.
Definition inside r (last:bool) b :=
  let cap:=pack (ZB.rootcap r) in let low:=fee_next r in
  fun i v=>
    ((if large v then le (get (marks b) i) cap else true) &&
     (if last then le (get (pre b) i) (low v) else true))%bool.
Definition empty b := forallb (fun x=>le x 0) (pre b).
Definition proceed_on ns early r d incoming (left last:bool) :=
  let b:=build ns early r d incoming in
  if (sealed b && angle r d && every ns (inside r last b)
       && (if left then empty b else true))%bool then Some b else None.
Definition proceed g := proceed_on (prepare g).
Definition link r d :=
  let c:=cut r d in let m:=absorb r d in let h:=fee_lo r in let l:=fee_next r in
  fun i v=>(le (c i v) (h v) && le (m v) (l v))%bool.
Definition bridge_on ns r d :=
  (angle r d && le (chargeM r (bare d) 3200) (pack (ZB.lowbare r)) &&
   every ns (link r d))%bool.
Definition bridge g := bridge_on (prepare g).

Lemma every_ok g f F : (forall i v, f i (plan v)=true -> F i v=true) ->
  every (prepare g) f=true -> ZB.every g F=true.
Proof.
  intro A. unfold every,prepare,BandPlan32.prepare,ZB.every,ZB.each.
  generalize O. generalize (vs g). induction l as [|v l IH]; intro j;
    cbn [ZB.indexed map forallb]; [reflexivity|].
  rewrite !andb_true_iff. intros [B C]. split; [now apply A|now apply IH].
Qed.
Lemma angle_eq r d : angle r d=ZB.angle r (decode d).
Proof. unfold angle,ZB.angle,decode,BandPorts32.decode,read. cbn [ZB.bare].
  destruct (live (bare d)); reflexivity.
Qed.

Lemma inside_ok r last b i v :
  inside r last b i (plan v)=true -> ZB.inside r last (decode b) i v=true.
Proof.
  unfold inside,ZB.inside. cbn [large plan].
  rewrite !andb_true_iff. intros [V U]. split.
  - destruct (2000<=?lo v); [|reflexivity].
    exact (le_ok _ _ _ _ (get_ok _ _) (pack_ok _) V).
  - destruct last; [|reflexivity].
    exact (le_ok _ _ _ _ (get_ok _ _) (fee_next_ok) U).
Qed.
Lemma empty_ok b : empty b=true -> ZB.empty (decode b)=true.
Proof.
  unfold empty,ZB.empty,decode,BandPorts32.decode. cbn [ZB.pre].
  induction (pre b) as [|x l IH]; cbn [map forallb]; [reflexivity|].
  rewrite !andb_true_iff. intros [V U]. split; [|auto].
  exact (le_ok x _ (read x) _ (fun _=>eq_refl) zero_ok V).
Qed.

Lemma proceed_eq g early r d incoming left last b :
  proceed g early r d incoming left last=Some b ->
  ZB.proceed g early r (decode d) (option_map decode incoming) left last=Some (decode b).
Proof.
  unfold proceed,proceed_on. cbv zeta.
  destruct (_ && _)%bool eqn:E; [|discriminate].
  inversion 1; subst b. rewrite !andb_true_iff in E. destruct E as [[[V A] T] L].
  unfold ZB.proceed,decode. rewrite <- (build_ok V).
  set (p:=build (prepare g) early r d incoming) in *.
  change ((if (ZB.angle r (decode d) && ZB.every g (ZB.inside r last (decode p))
          && (if left then ZB.empty (decode p) else true))%bool
          then Some (decode p) else None) = Some (decode p)).
  rewrite <- angle_eq,A.
  rewrite (every_ok g (inside r last p) (ZB.inside r last (decode p)) (inside_ok r last p) T).
  destruct left; [rewrite (empty_ok p L)|];reflexivity.
Qed.
Lemma link_ok r d i v : link r d i (plan v)=true ->
  (ZB.le (ZB.cut r (decode d) v i) (Some (ZB.lowmark r v))
   && ZB.le (ZB.absorb r (decode d) v) (Some (ZB.lowpre r v)))%bool=true.
Proof.
  unfold link. rewrite !andb_true_iff. intros [X Y]. split.
  - exact (le_ok _ _ _ _ (cut_ok) (fee_lo_ok _ _) X).
  - exact (le_ok _ _ _ _ (absorb_ok _ _ _) (fee_next_ok) Y).
Qed.
Lemma bridge_eq g r d : bridge g r d=true -> ZB.bridge g r (decode d)=true.
Proof.
  unfold bridge,bridge_on,ZB.bridge. rewrite !andb_true_iff.
  intros [[A V] T]. split; [split|].
  - now rewrite <- angle_eq.
  - assert (M:agrees (chargeM r (bare d) 3200) (ZB.mcost r (decode d) 3200))
      by (apply chargeM_ok; intros _; reflexivity).
    exact (le_ok _ _ _ _ M (pack_ok _) V).
  - eapply (every_ok g (link r d)); [apply link_ok|exact T].
Qed.
End BandFast32.

Module BandEngine32.
(* Precompile graph factors once for the row traversal. *)

Import BandGraphDefs32 BandFast32.
Definition fast (g:graph) : BandRows32.engine :=
  let nodes:=prepare g in
  BandRows32.Engine book blank (proceed_on nodes) (bridge_on nodes) decode.
Theorem fast_ok g : BandRows32.faithful g (fast g).
Proof.
  constructor.
  - exact blank_eq.
  - exact (proceed_eq g).
  - exact (bridge_eq g).
Qed.
End BandEngine32.
