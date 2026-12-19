(* Line 36 of the list of 37 BB(2,5) holdouts.
   Based on https://github.com/valu42/busycoqtesting/blob/077b13b031a44944f6689a6058511ec435dc1dee/research/bb2x5/line36-nonhalting.md

   Split a checkpoint into a stack of tiles, a partial tile with three
   observed cells and a funded right suffix.  The two certificates meet
   at fee: one additional unit of credit per sweep (= 1/6 monomer).
   Neither search procedure is trusted. *)
From Coq Require Import String Ascii List Bool Lia PeanoNat ZArith.
From Coq Require Uint63 PArray.
Import ListNotations.
Set Default Goal Selector "!".

Module BB25Credit.
Definition word := list bool.
Definition debt (a:bool) n := if a then S n else pred n.
Definition live a n := negb a && Nat.eqb n 0.
Fixpoint scan (w:word) n : nat * word :=
  match w with
  | [] => (n,[])
  | a::t => let '(d,s) := scan t n in (debt a d,live a d::s)
  end.
Fixpoint diff (p:bool) (w:word) : word :=
  match w with
  | [] => if p then [true] else []
  | a::t => xorb p a::diff a t
  end.

Definition header d : word :=
  match d with
  | 0 | 1 => [true]
  | 2 => [false]
  | 3 => [true;true;false;false;true;false]
  | 4 => [true;true;false;false;true;true]
  | _ => [true;true;false;false;false;false]
  end.
Definition row d s := header d ++ diff (Nat.eqb d 1) s.


(* Phase e means that the unmatched first half of a dimer is pending.
   An isolated closing is charged immediately, a final opener at the end. *)
Definition bit (x:bool) := if x then 1 else 0.
Definition after (e a:bool) := negb e && negb a.
Definition charge (e a:bool) := bit (negb e && a).
Fixpoint mon e (w:word) :=
  match w with [] => bit e | a::t => charge e a + mon (after e a) t end.
Definition fee d (p e f:bool) :=
  if p then bit (Bool.eqb e f)
  else bit e + bit (Bool.eqb f (Nat.odd d)).
Definition allowed d (p:bool) := p=true -> d=0.

(* Six units per monomer. An extra unit is granted on each step.
   The net boundary charge in monomers is fee - d. *)
Lemma local_fee d p e f a :
  allowed (debt a d) p ->
  let b := live a d in let c := xorb p b in
  charge f c + fee d b (after e a) (after f c) + debt a d
  <= charge e a + fee (debt a d) p e f + d.
Proof.
  unfold allowed, fee, charge, after, debt, live, bit.
  destruct d as [|[|d]]; try solve [destruct p,e,f,a;cbn;intros;try lia;congruence].
  assert (E:Nat.odd (S d)=negb (Nat.odd d)) by (rewrite Nat.odd_succ,Nat.negb_odd;trivial).
  destruct p; [destruct a;intro G;specialize(G eq_refl);discriminate|].
  destruct a; cbn [pred]; change (Nat.odd (S (S (S d)))) with (Nat.odd (S d));
    change (Nat.odd (S (S d))) with (Nat.odd d); rewrite E;
    destruct e,f,(Nat.odd d);cbn;intros;lia.
Qed.

Section Right.
Variable cap : word -> nat -> Prop.
Inductive funded : bool -> word -> nat -> Prop :=
| endcap e v u : cap v u -> funded e v (6*mon e v + u)
| extend e a t b : funded (after e a) t b ->
    funded e (a::t) (6*charge e a + b).

Definition sound_cap :=
  forall v u, cap v u -> forall d s, scan v 0=(d,s) -> forall e,
  6*d <= 6*mon e v + u + 6*bit e /\
  forall p f, allowed d p ->
  exists b, funded f (diff p s) b /\ b+6*d <= 6*mon e v+u+6*fee d p e f+1.

Lemma transfer (H:sound_cap) e t b : funded e t b ->
  forall d s, scan t 0 = (d,s) ->
  6*d <= b + 6*bit e /\
  forall p f, allowed d p -> exists b', funded f (diff p s) b' /\
  b'+6*d <= b+6*fee d p e f+1.
Proof.
  induction 1 as [e v u K|e a t b K IH]; intros d s E.
  - now apply (H v u K d s).
  - cbn in E. destruct (scan t 0) as [j r].
    inversion E; subst. destruct (IH _ _ eq_refl) as [I J]. split.
    + destruct a,e;cbn [bit debt charge after negb andb] in *;lia.
    + intros p f P. specialize (J (live a j) (after f (xorb p (live a j)))).
      assert (A:allowed j (live a j)) by (destruct a,j;unfold allowed;cbn;congruence).
      destruct (J A) as [u [L B]]. eexists; split; [constructor 2;exact L|].
      pose proof (local_fee j p e f a P) as X. cbv zeta in X. lia.
Qed.
End Right.

End BB25Credit.
Import BB25Credit.

(* Search only: the answer will be checked from scratch. *)
Module Cap36.
Import Uint63 PArray BB25Credit.
Local Open Scope uint63_scope.
Local Open Scope array_scope.
Definition tab := array (array int).
Definition at_slot (t:tab) (i:int) := t.[i >> 21].[i land 2097151].
Definition store (t:tab) i u :=
  let j := i >> 21 in t.[j<-t.[j].[i land 2097151<-u]].
Fixpoint pages (n:nat) i (t:tab) :=
  match n with O=>t | S m=>pages m (i+1) t.[i<-make 2097152 0] end.
Definition fresh (_:int) := pages 16 0 (make 16 (make 0 0)).
Definition key u := u >> 7.
Definition room u := (u >> 1) land 63.
Definition low x := x land 1125899906842623.
Definition hash x := (x * 2177342782468422677) >> 38.
Fixpoint probe n (t:tab) x i :=
  match n with
  | O => i
  | S n =>
    let u := at_slot t i in
    if (u =? 0) || (key u =? x) then i
    else probe n t x ((i+1) land 33554431)
  end.
Definition slot t x := probe 300 t x (hash x).
Fixpoint unpack n x (w:word) :=
  match n with
  | O => w
  | S n => unpack n (x >> 1) (negb (is_even x)::w)
  end.
Definition cells x := unpack 50 x [].
Fixpoint pack (w:word) x :=
  match w with
  | [] => x
  | a::t => pack t ((x << 1) + (if a then 1 else 0))
  end.
Record work := job { dict:tab; queue:array int; rd:int; wr:int }.
Definition put (j:work) x b :=
  let i := slot (dict j) x in let u := at_slot (dict j) i in
  if (u =? 0) || (b <? room u) then
    let v := (x << 7) lor (b << 1) lor 1 in
    let t := store (dict j) i v in
    if is_even u then job t (queue j).[(wr j land 2097151)<-i] (rd j) (wr j+1)
    else job t (queue j) (rd j) (wr j)
  else j.
Fixpoint small (n:nat) : int := match n with O => 0 | S m => 1 + small m end.
Definition add_edge (j:work) u d s m0 m1 p :=
  let w := diff p s in
  let n0 := mon false w in let n1 := mon true w in
  let spare e f m n :=
    ((m + fee d p e f + bit (negb (is_even (key u))) - (n + d)))%nat in
  let k := Nat.min (Nat.min (spare false false m0 n0) (spare false true m0 n1))
                   (Nat.min (spare true false m1 n0) (spare true true m1 n1)) in
  let b := room u + 3 * small k - 1 in
  put j (low (pack w 0)) (if b <? 23 then b else 23).
Definition work_one (j:work) :=
  let i := (queue j).[rd j land 2097151] in
  let u := at_slot (dict j) i in let v := cells (key u) in
  let j := job (store (dict j) i (u-1)) (queue j) (rd j+1) (wr j) in
  let '(d,s) := scan v 0%nat in
  let k := add_edge j u d s (mon false v) (mon true v) false in
  if Nat.eqb d 0 then add_edge k u d s (mon false v) (mon true v) true else k.
Fixpoint many (n:nat) (step:work->work) (j:work) : work :=
  match n with
  | O => j
  | S n => if rd j =? wr j then j else many n step (step j)
  end.
Definition seed := 713069842533640.
Definition build n x :=
  let j := put (job (fresh x) (make 2097152 0) 0 0) x 23 in
  many n (many 1000 work_one) j.
End Cap36.

Module CapProof.
Import Uint63 PArray BB25Credit Cap36.

Fixpoint same (w v:word) :=
  match w,v with
  | [],[] => true
  | a::w,b::v => Bool.eqb a b && same w v
  | _,_ => false
  end.
Lemma same_ok w v : same w v=true -> w=v.
Proof.
  revert v;induction w as [|[] w IH];intros [|[] v];cbn;try discriminate;
    intros;f_equal;auto.
Qed.
(* Enumeration uses exactly the same index recursion as lookup.
   Neither correctness of hashing nor any array axioms are needed. *)
Fixpoint walk n (f:int->bool) (i:int) :=
  match n with
  | O => f i
  | S n => if walk n f (i+i)%uint63 then walk n f (i+i+1)%uint63 else false
  end.
Fixpoint path n (j i:int) :=
  match n with
  | O => i
  | S n => path n j (if is_even (j >> (small n))%uint63 then (i+i)%uint63 else (i+i+1)%uint63)
  end.
Lemma walk_path n f j i : walk n f i = true -> f (path n j i)=true.
Proof.
  revert i;induction n as [|n IH];[trivial|]. intro i;cbn [walk path].
  destruct (walk n f (i+i)%uint63) eqn:E;[|discriminate].
  destruct (is_even _);auto.
Qed.

Definition value u := unpack 6 (room u) [].
Fixpoint readn (v:word) n :=
  match v with []=>n | a::v => readn v (2*n+bit a) end.
Definition bonus u := 2*(readn (value u) 0-1)+3*bit (negb (is_even (key u))).
Definition find (t:tab) w :=
  let x := pack w 0%uint63 in
  let u := at_slot t (path 25 (slot t x) 0%uint63) in
  if (u =? 0)%uint63 then None
  else if same w (cells (key u)) then Some (bonus u) else None.
Definition cap t w b := find t w = Some b.
Definition trim (w:word) := if Nat.eqb (List.length w) 51 then tl w else w.

Lemma trim_ok t w b e : cap t (trim w) b -> funded (cap t) e w (6*mon e w+b).
Proof.
  unfold trim. destruct (Nat.eqb _ 51); [|apply endcap].
  destruct w as [|a w]; [apply endcap|]. intro H.
  change (funded (cap t) e (a::w) (6*(charge e a + mon (after e a) w)+b)).
  rewrite Nat.mul_add_distr_l,<-Nat.add_assoc. constructor 2. now apply endcap.
Qed.
Definition all2 (f:bool->bool) := f false && f true.
Lemma all2_ok f : all2 f=true -> forall b, f b=true.
Proof. unfold all2;rewrite andb_true_iff. intros [A B] [];auto. Qed.
Definition test_edge t d s p m0 m1 :=
  let w := diff p s in
  match find t (trim w) with
  | None => false
  | Some b =>
    all2 (fun f => let n:=6*mon f w+b+6*d in
      all2 (fun e => Nat.leb n ((if e then m1 else m0)+6*fee d p e f+1)))
  end.
Definition check_slot (t:tab) i :=
  let u:=at_slot t i in if (u =? 0)%uint63 then true else
  let v := cells (key u) in let b := bonus u in
  let '(d,s) := scan v 0 in
  let m0 := 6*mon false v+b in let m1 := 6*mon true v+b in
  Nat.leb (6*d) m0 && Nat.leb (6*d) (m1+6) &&
  test_edge t d s false m0 m1 &&
  (if Nat.eqb d 0 then test_edge t d s true m0 m1 else true).
Definition check t := walk 25 (check_slot t) 0%uint63.
Definition certify t :=
  match find t (cells seed) with
  | Some u => Nat.leb u 48 && check t
  | None => false
  end.
Definition run n x := certify (dict (build n x)).
End CapProof.

Module Line36.
Section Cap.
Import Uint63 PArray.
Import ListNotations Cap36 CapProof.
Local Opaque path slot cells bonus pack.

Lemma test_edge_ok t d s p a b :
  test_edge t d s p a b=true -> forall (e f:bool),
  exists v, funded (cap t) f (diff p s) v /\
    v+6*d <= (if e then b else a)+6*fee d p e f+1.
Proof.
  unfold test_edge.
  destruct (find t (trim (diff p s))) as [u|] eqn:H;[|discriminate].
  intros A e f. eexists. split;[apply trim_ok;exact H|].
  apply Nat.leb_le. exact (all2_ok _ (all2_ok _ A f) e).
Qed.

Lemma cap_ok t : check t=true -> sound_cap (cap t).
Proof.
  unfold check, sound_cap, cap, find.
  intros W v u.
  pose proof (walk_path _ _ (slot t (pack v 0%uint63)) _ W) as L.
  unfold check_slot in L.
  remember (at_slot t (path 25 (slot t (pack v 0%uint63)) 0%uint63)) as x in *. clear Heqx.
  destruct (x =? 0)%uint63;[discriminate|].
  destruct (same v (cells (key x))) eqn:F;[|discriminate].
  apply same_ok in F. subst v.
  intros E d s G e. inversion E;subst. rewrite G in L.
  repeat rewrite andb_true_iff in L. destruct L as [[[I J] K] P].
  apply Nat.leb_le in I,J. split.
  - destruct e;cbn [BB25Credit.bit];lia.
  - intros p f A. destruct p.
    + specialize (A eq_refl). subst d.
      pose proof (test_edge_ok _ _ _ _ _ _ P e f) as T. now destruct e.
    + pose proof (test_edge_ok _ _ _ _ _ _ K e f) as T. now destruct e.
Qed.

Theorem certified t : certify t=true ->
  sound_cap (cap t) /\ exists u, cap t (cells seed) u /\ u<=48.
Proof.
  unfold certify,cap. destruct (find _ _) as [u|] eqn:H;[|discriminate].
  rewrite andb_true_iff,Nat.leb_le. intros [I J]. split;[now apply cap_ok|].
  exists u;auto.
Qed.

End Cap.
Import List.

Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Fixpoint read (s:string) : word :=
  match s with EmptyString=>[] | String a r=>Ascii.eqb a "2"%char :: read r end.
Record shape := mk {need:nat; prev:bool; color:bool; overlap:word; leftP:word; rightP:word}.
Definition cell n b c s x y := mk n b c (read s) (read x) (read y).
(* Three phases of six pieces each. After three phases the piece index
   rotates by three; the initial guards still have six phases. *)
Definition cells := [
    cell 0 false false "112111" "112111211121112121211111112" "1112111211121112121211111112";
    cell 0 false false "111121" "11122121212121212111112111" "111212121212121212111112111";
    cell 0 true true "121211" "11212211111111111111121112121" "112121211111111111111121112121";
    cell 0 true true "121112" "121111121111111111111212121" "1121111121111111111111212121";
    cell 0 true true "111112" "11221211121211111111111211" "112121211121211111111111211";
    cell 0 true false "112121" "11122111112121112111111111212" "111212111112121112111111111212";
    cell 0 true true "1" "112111221212121212121111121" "1121112121212121212121111121";
    cell 0 true true "2" "11112122111111111111111211" "111121212111111111111111211";
    cell 0 true false "1" "12121121111121111111111111212" "121211121111121111111111111212";
    cell 0 false false "1" "121112212111212111111111112" "1211121212111212111111111112";
    cell 0 false false "1" "11111221111121211121111111" "111112121111121211121111111";
    cell 0 true true "1" "11212112111211121112121211111" "112121112111211121112121211111";
    cell 0 true true "1" "112122111111111111111211121" "1121212111111111111111211121";
    cell 1 false true "1" "21121111121111111111111212" "211121111121111111111111212";
    cell 0 false false "1" "12111221211121211111111111211" "121112121211121211111111111211";
    cell 0 true false "1" "111221111121211121111111112" "1112121111121211121111111112";
    cell 0 false false "1" "12112111211121112121211111" "121112111211121112121211111";
    cell 0 true true "1" "11211122121212121212111112111" "112111212121212121212111112111" ].
Definition prefix := ["22211111221112111111111212";
  "22112111121121112121211111";
  "11122121121221212111112111";
  "22211111111111111121112121";
  "22112111121111111111111212";
  "11122121121211111111111211"].
Definition spec k := nth k cells (mk 0 false false [] [] []).
Definition piece k (b:bool) := if b then rightP (spec k) else leftP (spec k).
Definition base i := read (nth i prefix "").
Definition kind i := i mod 3 * 6 + (if i <? 3 then 0 else 3).
Definition next k := if k mod 6 =? 5 then k-5 else S k.
Definition prior k := if k mod 6 =? 0 then k+5 else k-1.
Definition turn k := if k <? 12 then k+6 else (k+3) mod 6.
Inductive Stack : nat -> word -> Prop :=
| ground i : i<6 -> Stack (kind i) (base i)
| add k w b : Stack k w -> Stack (next k) (w++piece k b).

Fixpoint emit p (s:word) : word :=
  match s with []=>[] | a::r=>xorb p a :: emit a r end.
Fixpoint out (p:bool) (s:word) := match s with []=>p | a::r=>out a r end.
Definition paint d s := header d ++ emit (d=?1) s.
Definition pin d s := out (d=?1) s.
Lemma scan_app w v d i a j b : scan v d=(i,a) -> scan w i=(j,b) ->
  scan (w++v) d=(j,b++a).
Proof.
  intros H. revert j b. induction w as [|u w IH];intros j b E.
  - inversion E;subst;exact H.
  - cbn in *. destruct (scan w i) as [k s].
    inversion E;subst. rewrite (IH _ _ eq_refl). reflexivity.
Qed.
Lemma emit_app s p t : emit p (s++t)=emit p s ++ emit (out p s) t.
Proof. revert p;induction s; intros;cbn;f_equal;auto. Qed.
Lemma out_app s p t : out p (s++t)=out (out p s) t.
Proof. revert p;induction s; intros;cbn;auto. Qed.
Lemma diff_app s p t : diff p (s++t)=emit p s ++ diff (out p s) t.
Proof. revert p;induction s; intros;cbn;f_equal;auto. Qed.
Definition ground_law i :=
  let k:=kind i in let j:=(S i) mod 6 in
  let '(d,s):=scan (base i) (need (spec k)) in
  k<18 /\ length (base i)=26 /\ j<6 /\ turn k=kind j /\
  length (base j)=length (base i) /\ d<6 /\
  paint d s=base j ++ overlap (spec k) /\ pin d s=prev (spec k).
Definition piece_law k b :=
  let m:=next k in let v:=spec k in let u:=spec m in
  let '(d,s):=scan (piece k b) (need u) in
  m<18 /\ prior m=k /\ turn m=next (turn k) /\
  length (piece (turn k) b)=length (piece k b) /\ d=need v /\
  overlap v ++ emit (prev v) s = piece (turn k) b ++ overlap u /\
  out (prev v) s = prev u.
Lemma floors i : i<6 -> ground_law i.
Proof. do 6 (destruct i as [|i];[intros;vm_compute;repeat split;lia|]). lia. Qed.
Lemma pieces k b : k<18 -> piece_law k b.
Proof. do 18 (destruct k as [|k];[intros;destruct b;vm_compute;repeat split;lia|]). lia. Qed.

Lemma bounded k w : Stack k w -> k<18.
Proof.
  induction 1.
  - pose proof (floors _ H). unfold ground_law in *. destruct (scan _ _). tauto.
  - pose proof (pieces _ b IHStack). unfold piece_law in *. destruct (scan _ _). tauto.
Qed.
Lemma canonical k w : Stack k w ->
  exists u d s, Stack (turn k) u /\ length u=length w /\ d<6 /\
  scan w (need (spec k))=(d,s) /\
  paint d s=u++overlap (spec k) /\ pin d s=prev (spec k).
Proof.
  induction 1 as [i H|k w b H IH].
  - pose proof (floors _ H) as L. unfold ground_law in L.
    destruct (scan _ _) as [d s] eqn:E.
    destruct L as [_ [_ [I [T [J [K [P Q]]]]]]].
    rewrite T. exists (base (S i mod 6)),d,s;auto 8 using ground.
  - destruct IH as [v [d [s [V [J [K [M [P Q]]]]]]]].
    pose proof (pieces _ b (bounded _ _ H)) as L. unfold piece_law in L.
    destruct (scan (piece k b) (need (spec (next k)))) as [j t] eqn:E.
    destruct L as [_ [_ [T [N [F [R Z]]]]]]. subst j.
    exists (v++piece (turn k) b),d,(s++t). rewrite T.
    split; [now constructor|]. rewrite !length_app,J,N.
    repeat split;try assumption;try reflexivity.
    + eapply scan_app;eassumption.
    + unfold paint in *. rewrite emit_app,app_assoc,P.
      unfold pin in Q. rewrite Q,<-app_assoc,R,app_assoc. reflexivity.
    + unfold pin in *. now rewrite out_app,Q.
Qed.

(* A front is a proper prefix of a piece plus three observed cells. *)
Record front := fr {alt:bool; count:nat; h0:bool; h1:bool; h2:bool}.
Definition view k u :=
  firstn (count u) (piece k (alt u)) ++ [h0 u;h1 u;h2 u].
Definition legal k u := count u < length (piece k (alt u)).
Fixpoint phase e (w:word) :=
  match w with []=>e | a::w=>phase (after e a) w end.
Definition align k u := phase (color (spec k)) (view k u).
Fixpoint toll e (w:word) :=
  match w with []=>0 | a::w=>charge e a + toll (after e a) w end.

Fixpoint join k (bs:word) : nat*word :=
  match bs with
  | [] => (k,[])
  | b::bs => let '(j,g):=join (next k) bs in (j,piece k b ++ g)
  end.
Lemma join_stack bs k w j g : Stack k w -> join k bs=(j,g) ->
  Stack j (w++g).
Proof.
  revert k w g. induction bs as [|a bs IH];cbn;intros k w g W H.
  - inversion H;subst. now rewrite app_nil_r.
  - destruct (join (next k) bs) as [i v] eqn:E.
    inversion H;subst. rewrite app_assoc. eapply IH;[constructor;exact W|exact E].
Qed.

(* The parser only proposes a split, checked by reassembly. *)
Fixpoint agree (x v:word) : nat :=
  match x,v with
  | a::x,b::((_::_::_::_) as v) => if Bool.eqb a b then S (agree x v) else 0
  | _,_=>0 end.
Fixpoint parse n k (w:word) (bs:word) : word*front*word :=
  match n with
  | O => ([],fr false 100 false false false,[])
  | S n =>
    let x := agree (piece k false) w in
    let y := agree (piece k true) w in
    let b := x <? y in let j := if b then y else x in
    let v := skipn j w in
    if j =? length (piece k b) then parse n (next k) v (b::bs)
    else match v with
         | a::c::d::r => (rev bs,fr b j a c d,r)
         | _ => ([],fr false 100 false false false,[])
         end
  end.

(* Charge the leading cells moved back out of the protected part, then
   apply the right-boundary fee as a function of the residual phase. *)
Definition request := bool -> nat.
Definition bill d k u : request := fee d (live (h2 u) d) (align k u).
Definition mass (w:word) := (6*Z.of_nat (length w))%Z.
Definition coins (n:nat) := (24*Z.of_nat n)%Z.
Record edge := edge_to { dest:nat; tip:front; delta:Z }.
Definition terminal k s (f:request) a : option edge :=
  let j:=turn k in let c:=spec k in
  let v:=overlap c ++ emit (prev c) s in
  let '(bs,u,r):=parse 10 j v [] in
  let '(m,g):=join j bs in
  let e:=align m u in
  if (count u <? length (piece m (alt u))) &&
     CapProof.same v (g++view m u++r)
  then Some (edge_to m u (a+coins (toll e r+f (phase e r))-mass g))
  else None.
Fixpoint traces n k d s (f:request) (a:Z) : list (option edge) :=
  match n with
  | O=>[None]
  | S n=> if d =? need (spec k) then [terminal k s f a]
    else let j:=prior k in
         let pop b := let w:=piece j b in let '(i,r):=scan w d in
           traces n j i (r++s) f (a+mass w)%Z in
         pop false ++ pop true
  end.
Definition normal k u d :=
  let '(q,s):=scan (view k u) d in
  traces 8 k q s (bill d k u) (4-coins d)%Z.
Definition pots := nat->front->Z.
Definition check_traces (P:pots) v (ls:list (option edge)) :=
  forallb (fun E=>match E with None=>false
  | Some e=>Z.leb (v+delta e) (P (dest e) (tip e)) end) ls.

Definition pairwise {X:Type} (g:bool -> list X) := g false ++ g true.
Definition fronts k := pairwise (fun b=>
  flat_map (fun j=>pairwise (fun x=>pairwise (fun y=>pairwise (fun z=>[fr b j x y z]))))
    (seq 0 (length (piece k b)))).
Lemma all_fronts k u : legal k u -> In u (fronts k).
Proof.
  destruct u as [b j x y z]. unfold legal,fronts,pairwise;cbn [alt count].
  intro H. apply in_or_app;destruct b;[right|left];apply in_flat_map;exists j;
  split;try (apply in_seq;lia);destruct x,y,z;cbn;tauto.
Qed.
Definition zeros : word := [false;false;false].
Definition oddfee q (f:bool) := bit (Bool.eqb f (negb (Nat.odd q))).
Definition rescue_fee q := (180-coins q)%Z.
Definition boundary P k q := check_traces P (rescue_fee q) (traces 8 k q zeros (oddfee q) 0%Z).
Definition bulk P k u :=
  let '(q,s):=scan (view k u) 40 in
  (15 <=? q) && forallb negb s && (3 <=? length s) &&
  Z.leb (P k u + 4 - coins 40 + coins (bit (align k u))) (rescue_fee q).
Definition front_check P k u :=
  Z.leb (P k u) 360 && bulk P k u &&
  forallb (fun d=>check_traces P (P k u) (normal k u d)) (seq 0 40).
Definition left_check (P:pots) :=
  forallb (fun k=> forallb (boundary P k) (seq 15 30) &&
                    forallb (front_check P k) (fronts k)) (seq 0 18).

Module Search.
Import Uint63 PArray.
Definition number k u :=
  let j:=count u in
  let b:=alt u && negb (CapProof.same (firstn j (piece k true)) (firstn j (piece k false))) in
  let i:=Cap36.small in
  (i k*512 + i (BB25Credit.bit b)*256 + i j*8 + 4*i (BB25Credit.bit (h0 u)) + 2*i (BB25Credit.bit (h1 u)) + i (BB25Credit.bit (h2 u)))%uint63.
Definition score (t:array Z) k u := (mass (view k u) + get t (number k u))%Z.
Definition relax (v:Z) (t:array Z) (e:option edge) :=
  match e with None=>t | Some e=>
    let k:=dest e in let u:=tip e in let i:=number k u in
    let z:=(v+delta e-mass (view k u))%Z in
    if Z.ltb (get t i) z then set t i z else t end.
Definition sweep (t:array Z) (r:nat*front*list (option edge)) :=
  let '(k,u,l):=r in fold_left (relax (score t k u)) l t.
Definition rules n := flat_map (fun k=>map (fun u=>
  (k,u,flat_map (normal k u) (seq 0 7))) (fronts k)) (seq 0 n).
Definition gen n :=
  let l:=rules n in Nat.iter 18 (fold_left sweep l) (make 9216%uint63 0%Z).
End Search.

(* Each trace either terminates at a canonical interface or removes
   a piece. The length hypothesis excludes reaching the left guard. *)
Local Open Scope Z_scope.

Lemma size_app x y : mass (x++y)=mass x + mass y.
Proof. unfold mass;rewrite length_app;lia. Qed.
Lemma expose k w : Stack k w -> mass w>156 ->
  exists x b, Stack (prior k) x /\ w=x++piece (prior k) b.
Proof.
  destruct 1 as [i H|k x b H].
  - pose proof (floors i H) as L. unfold ground_law in L. destruct (scan _ _).
    destruct L as [_ [E _]]. unfold mass;rewrite E;lia.
  - pose proof (pieces k b (bounded _ _ H)) as L. unfold piece_law in L.
    destruct (scan _ _). destruct L as [_ [E _]]. rewrite E. intros. eauto.
Qed.
Lemma short k b : (k<18)%nat -> mass (piece k b)<=180.
Proof. do 18 (destruct k as [|k];[intros;destruct b;vm_compute;congruence|]). lia. Qed.

Section Goal.
Variable P:pots.
Definition Goal (w:word) q s (f:request) a :=
  exists d v j l u r,
  scan w q=(d,v) /\ (d<6)%nat /\ Stack j l /\ legal j u /\
  paint d (v++s)=l++view j u++r /\
  mass w+a+coins (toll (align j u) r + f (phase (align j u) r)) <= mass l+P j u.

Lemma terminal_ok k w s f a b : Stack k w ->
  check_traces P b [terminal k s f a]=true ->
  Goal w (need (spec k)) s f (b+a).
Proof.
  intros W. destruct (canonical _ _ W) as [l [d [v [L [J [K [E [R T]]]]]]]].
  unfold terminal. destruct (parse _ _ _ _) as [[bs u] r].
  destruct (join _ _) as [m g] eqn:G.
  destruct (_ && _)%bool eqn:C;[|discriminate]. apply andb_true_iff in C.
  destruct C as [C D]. apply Nat.ltb_lt in C. apply CapProof.same_ok in D.
  unfold check_traces. cbn [forallb delta tip dest]. rewrite andb_true_r, Z.leb_le. intro I.
  exists d,v,m,(l++g),u,r. repeat split;try assumption.
  - eapply join_stack;eassumption.
  - unfold paint in *. unfold pin in T. rewrite emit_app,app_assoc,R,T,<-app_assoc,D.
    now rewrite app_assoc.
  - rewrite size_app. unfold mass in *. lia.
Qed.
Lemma pop_ok v w q s f a i r : scan v q=(i,r) ->
  Goal w i (r++s) f (a+mass v) -> Goal (w++v) q s f a.
Proof.
  intros E (d & z & k & l & u & t & A & B & C & D & F & H).
  exists d,(z++r),k,l,u,t. rewrite <-app_assoc,size_app.
  repeat split;auto;[eapply scan_app;eassumption|lia].
Qed.
Lemma trace_ok n k w q s f a b : Stack k w ->
  156+180*Z.of_nat n < mass w ->
  check_traces P b (traces n k q s f a)=true -> Goal w q s f (b+a).
Proof.
  revert k w q s a. induction n as [|n IH];intros k w q s a W Z;[discriminate|].
  cbn [traces]. destruct (Nat.eqb q (need (spec k))) eqn:F.
  - apply Nat.eqb_eq in F. subst q. now apply terminal_ok.
  - destruct (expose _ _ W ltac:(lia)) as [x [c [U G]]]. subst w.
    rewrite size_app in Z. pose proof (short _ c (bounded _ _ U)) as B.
    unfold check_traces at 1. rewrite forallb_app,andb_true_iff. intros [H I].
    destruct (scan (piece (prior k) c) q) as [j v] eqn:E.
    eapply pop_ok;[exact E|]. rewrite <-Z.add_assoc. eapply IH;[exact U|lia|].
    destruct c; [rewrite E in I;exact I|rewrite E in H;exact H].
Qed.
End Goal.

Local Open Scope nat_scope.
(* Once every marked bit is zero, more debt changes only the outgoing
   debt.  Each additional complete piece pays for its own removal. *)
Lemma killed_more v d q s : scan v d=(q,s) -> forallb negb s=true ->
  forall k, scan v (d+k)=(q+k,s).
Proof.
  revert q s. induction v as [|a v IH];cbn;intros q s E F k.
  - inversion E;reflexivity.
  - destruct (scan v d) as [j r]. inversion E;subst. apply andb_true_iff in F.
    destruct F as [I J]. rewrite (IH j r eq_refl J k).
    destruct a,j;cbn in *;try discriminate;reflexivity.
Qed.
Lemma no_bits s : forallb negb s=true -> s=repeat false (length s).
Proof. induction s as [|[] s IH];cbn;[reflexivity|discriminate|intro H;rewrite <-IH by exact H;reflexivity]. Qed.
Lemma scan_odd v d q s : scan v d=(q,s) -> forallb negb s=true ->
  Nat.odd d=xorb (Nat.odd q) (Nat.odd (length s)).
Proof.
  revert q s;induction v as [|a v IH];cbn;intros q s E F.
  - inversion E;subst. cbn. now destruct (Nat.odd q).
  - destruct (scan v d) as [j t]. inversion E;subst. apply andb_true_iff in F. destruct F as [F I]. rewrite (IH _ _ eq_refl I).
    change (length (live a j::t)) with (S (length t)).
    assert (N:forall i,Nat.odd (S i)=negb (Nat.odd i)) by
      (intro i;rewrite Nat.odd_succ,Nat.negb_odd;trivial).
    unfold debt. destruct a,j;try discriminate F;cbn [Init.Nat.pred];rewrite !N;
      destruct (Nat.odd (length t)),(Nat.odd j) || destruct (Nat.odd (length t));reflexivity.
Qed.
Lemma more_open n : emit false (repeat false n)=repeat false n /\
  forall r e, toll e (r++repeat false n)=toll e r /\
  phase e (r++repeat false n)=xorb (phase e r) (Nat.odd n).
Proof.
  split.
  - induction n;cbn;congruence.
  - induction r as [|a r IH]; intro e.
    + cbn [app toll phase]. revert e. induction n as [|n IH];intros e;
        [destruct e;split;reflexivity|].
      cbn [repeat toll phase]. rewrite Nat.odd_succ,<-Nat.negb_odd.
      destruct (IH (after e false)) as [I J].
      rewrite I,J. destruct e,(Nat.odd n);split;reflexivity.
    + destruct (IH (after e a)). cbn. now rewrite H,H0.
Qed.

Local Open Scope Z_scope.
Lemma pad_goal P w q n f a :
  Goal P w q zeros (oddfee q) (rescue_fee q) ->
  (forall e, a+coins (f (xorb e (Nat.odd n))) <= rescue_fee q+coins (oddfee q e)) ->
  Goal P w q (zeros++repeat false n) f a.
Proof.
  intros (d & v & k & l & u & r & A & B & C & D & F & H) K.
  exists d,v,k,l,u,(r++repeat false n). repeat split;try assumption.
  - unfold paint in *. rewrite app_assoc,emit_app,app_assoc,F,out_app.
    change (out _ zeros) with false. rewrite (proj1 (more_open n)).
    now rewrite !app_assoc.
  - destruct (proj2 (more_open n) r (align k u)) as [T E].
    rewrite T,E. specialize (K (phase (align k u) r)).
    unfold coins in *. lia.
Qed.

Definition big_law k b :=
  let w:=piece k b in let '(q,s):=scan w 45 in
  (15<=q)%nat /\ forallb negb s=true /\ mass w+rescue_fee 45<=rescue_fee q.
Lemma big_piece k b : (k<18)%nat -> big_law k b.
Proof.
  do 18 (destruct k as [|k];[intro;destruct b;vm_compute;repeat split;try congruence;lia|]). lia.
Qed.

Lemma large P k w : Stack k w ->
  (forall i q, (i<18)%nat -> (15<=q<45)%nat -> boundary P i q=true) ->
  forall d, (15<=d)%nat -> 2200 <= mass w+rescue_fee d ->
  Goal P w d zeros (oddfee d) (rescue_fee d).
Proof.
  intros W H. induction W as [i I|k w b W IH];intros d L M.
  - pose proof (floors _ I) as U. unfold ground_law in U. destruct (scan _ _).
    destruct U as [_ [J _]]. unfold rescue_fee,mass,coins in M;lia.
  - pose proof (bounded _ _ W) as U. destruct (lt_dec d 45).
    + specialize (H _ _ (bounded _ _ (add _ _ b W)) (conj L l)).
      unfold boundary in H. rewrite <- (Z.add_0_r (rescue_fee d)).
      eapply trace_ok;[now apply add| |exact H]. unfold rescue_fee,coins in M;lia.
    + pose proof (big_piece _ b U) as G. unfold big_law in G.
      destruct (scan (piece k b) 45) as [q s] eqn:E. destruct G as [J [D V]].
      replace d with (45+(d-45))%nat by lia.
      pose proof (killed_more _ _ _ _ E D (d-45)%nat) as T.
      eapply pop_ok; [exact T|].
      pose proof (scan_odd _ _ _ _ T D) as N.
      rewrite size_app in M.
      specialize (IH (q+(d-45))%nat ltac:(lia) ltac:(unfold rescue_fee,coins in *;lia)).
      rewrite (no_bits s D).
      change zeros with (repeat false 3).
      rewrite <-repeat_app,(Nat.add_comm (length s) 3),repeat_app.
      apply pad_goal;[exact IH|]. intros e. unfold oddfee. rewrite N.
      assert (R: Bool.eqb (xorb e (Nat.odd (length s)))
                     (negb (xorb (Nat.odd (q+(d-45))) (Nat.odd (length s)))) =
                  Bool.eqb e (negb (Nat.odd (q+(d-45))))).
      { destruct e,(Nat.odd (length s)),(Nat.odd (q+(d-45)));reflexivity. }
      rewrite R. unfold rescue_fee,coins in *. lia.
Qed.
Lemma conditions P : left_check P=true ->
  (forall i q, (i<18)%nat -> (15<=q<45)%nat -> boundary P i q=true) /\
  (forall k u, (k<18)%nat -> legal k u -> front_check P k u=true).
Proof.
  unfold left_check. rewrite forallb_forall.
  intros H. split.
  - intros i q I Q. specialize (H i ltac:(apply in_seq;lia)).
    apply andb_true_iff in H. destruct H as [H _]. rewrite forallb_forall in H.
    apply H. apply in_seq;lia.
  - intros k u K U. specialize (H k ltac:(apply in_seq;lia)).
    apply andb_true_iff in H. destruct H as [_ H]. rewrite forallb_forall in H.
    exact (H u (all_fronts _ _ U)).
Qed.

Lemma move_front P k w u d q s :
  left_check P=true -> Stack k w -> legal k u ->
  scan (view k u) d=(q,s) ->
  2200 <= mass w+P k u+(4-coins d) ->
  Goal P w q s (bill d k u) (P k u+(4-coins d)).
Proof.
  intros H W L E G. destruct (conditions _ H) as [A B].
  specialize (B k u (bounded _ _ W) L).
  unfold front_check in B. repeat rewrite andb_true_iff in B.
  destruct B as [[B C] F]. apply Z.leb_le in B.
  destruct (lt_dec d 40).
  - rewrite forallb_forall in F.
    specialize (F d ltac:(apply in_seq;lia)).
    unfold normal in F. rewrite E in F. eapply trace_ok;[exact W| |exact F].
    unfold coins in G;lia.
  - unfold bulk in C. destruct (scan (view k u) 40) as [i t] eqn:Y.
    repeat rewrite andb_true_iff in C. destruct C as [[[I D] J] V].
    apply Nat.leb_le in I,J. apply Z.leb_le in V.
    pose proof (killed_more _ _ _ _ Y D (d-40)%nat) as U.
    replace (40+(d-40))%nat with d in U by lia.
    rewrite E in U. inversion U;subst q t.
    pose proof (scan_odd _ _ _ _ E D) as N.
    pose proof (large _ _ _ W A (i+(d-40))%nat ltac:(lia)
      ltac:(unfold rescue_fee,coins in *;lia)) as M.
    rewrite (no_bits _ D).
    replace (repeat false (length s)) with (zeros++repeat false (length s-3)).
    2:{ change zeros with (repeat false 3). rewrite <-repeat_app. f_equal;lia. }
    apply pad_goal;[exact M|]. intros e.
    unfold bill,fee,live. rewrite (proj2 (Nat.eqb_neq d 0) ltac:(lia)),andb_false_r.
    assert (O:Nat.odd (length s)=negb (Nat.odd (length s-3))).
    { replace (length s) with (3+(length s-3))%nat at 1 by lia.
      rewrite Nat.odd_add. destruct (Nat.odd (length s-3));reflexivity. }
    unfold oddfee. rewrite N,O.
    set (j:=Nat.odd (length s-3)).
    set (b:=Nat.odd (i+(d-40))).
    replace (Bool.eqb (xorb e j) (xorb b (negb j))) with (Bool.eqb e (negb b))
      by (destruct e,j,b;reflexivity).
    unfold rescue_fee,coins in *. lia.
Qed.

Local Open Scope nat_scope.
(* Main invariant: 6 * stack width + left potential - 4 * right credit
   is at least 2250. This is also enough room for all eight-piece probes. *)
Lemma fund_prefix cap w e t b :
  funded cap (phase e w) t b -> funded cap e (w++t) (6*toll e w+b).
Proof.
  revert e. induction w as [|a w IH];intros e H;[exact H|].
  cbn [app toll]. rewrite Nat.mul_add_distr_l,<-Nat.add_assoc.
  constructor 2. apply IH. exact H.
Qed.

Lemma last_live k u d q s p : scan (view k u) d=(q,s) ->
  out p s=live (h2 u) d.
Proof.
  unfold view. generalize (firstn (count u) (piece k (alt u))) as w.
  intros w. revert q s p. induction w as [|a w IH];cbn [app scan];intros q s p.
  - intros H;inversion H;reflexivity.
  - destruct (scan (w++_) d) as [j v]. intros E;inversion E;subst;cbn [out].
    eapply IH;reflexivity.
Qed.
Definition credit (P:pots) k w u b :=
  (2250+4*Z.of_nat b <= mass w+P k u)%Z.
Inductive safe (P:pots) (cap:word->nat->Prop) : word -> Prop :=
| ready k w u t b : Stack k w -> legal k u ->
    funded cap (align k u) t b -> credit P k w u b ->
    safe P cap (w++view k u++t).

Theorem closed P cap : left_check P=true -> sound_cap cap ->
  forall x, safe P cap x ->
  exists d s, scan x 0=(d,s) /\ d<6 /\ safe P cap (row d s).
Proof.
  intros C R x [k w u t b W L T G].
  destruct (scan t 0) as [d s] eqn:E.
  destruct (transfer _ R _ _ _ T _ _ E) as [D B].
  destruct (scan (view k u) d) as [q v] eqn:F.
  assert (I:(2200<=mass w+P k u+(4-coins d))%Z).
  { unfold credit in G. unfold coins. unfold bit in D. destruct (align k u);lia. }
  destruct (move_front _ _ _ _ _ _ _ C W L F I)
    as (j & z & i & l & a & r & A & J & M & U & K & V).
  exists j,(z++(v++s)). split.
  - eapply scan_app;[eapply scan_app;[exact E|exact F]|exact A].
  - split;[exact J|]. unfold row. rewrite app_assoc,diff_app,app_assoc.
    change (safe P cap (paint j (z++v) ++ diff (pin j (z++v)) s)).
    unfold pin. rewrite out_app,(last_live _ _ _ _ _ _ F),K.
    assert (H:allowed d (live (h2 u) d)).
    { unfold allowed,live. destruct d,(h2 u);cbn;congruence. }
    destruct (B _ (phase (align i a) r) H) as [b' [Y Z]].
    rewrite <-!app_assoc. econstructor;[exact M|exact U|apply fund_prefix;exact Y|].
    unfold credit in *. unfold coins,bill in V. lia.
Qed.

Fixpoint epochs (n:nat) w :=
  match n with
  | 0 => Some w
  | S m => let '(d,s):=scan w 0 in
       if Nat.ltb d 6 then epochs m (row d s) else None
  end.

Definition route := read "212122111122222222"%string.
Definition anchor := base 0 ++ snd (join (kind 0) route).
Definition initial := fr false 0 false false false.
Definition tape := match epochs 331 [] with Some w=>w | _=>[] end.
Definition middle := firstn 452 (skipn 533 tape).
Definition suffix := Cap36.cells Cap36.seed.
Definition entry := anchor++view 0 initial++(middle++suffix).
Lemma checkpoint : epochs 331 []=Some entry.
Proof. vm_compute. reflexivity. Qed.
Lemma seed_safe (P:pots) (cap:word->nat->Prop) :
  (0<=P 0%nat initial)%Z -> (exists u,cap suffix u /\ u<=48) -> safe P cap entry.
Proof.
  intros I [u [U K]].
  assert (S:Stack 0 anchor).
  { unfold anchor. eapply (join_stack route (kind 0));[apply ground;lia|reflexivity]. }
  econstructor; [exact S|unfold legal;vm_compute;lia|apply fund_prefix; apply endcap;exact U|].
  unfold credit.
  assert (A:mass anchor=3180%Z) by (vm_compute;reflexivity).
  set (v:=align 0 initial).
  assert (E:(toll v middle + mon (phase v middle) suffix <= 10)%nat)
    by (vm_compute;lia).
  rewrite A. lia.
Qed.
End Line36.

From BusyCoq Require Import Individual25 Helper.
From Coq Require Import String List Bool Lia PeanoNat ZArith.
Import ListNotations Line36.
Module TM36.
Definition tm := Eval compute in (TM_from_str "1RB2LA1LA4RA2LA_0LA3RB3LB2RB---").

(* true = closing on tape, true = surviving opener on the marked row. *)
Definition digit (a:bool) := if a then S2 else S1.
Definition mark (a:bool) := if a then S3 else S2.
Definition start w := 0inf <{{A}} (map digit w *> 0inf).
Definition pay (l l':side) := forall r, l <{{B}} r -[tm]->* l' {{B}}> r.
Fixpoint pays (n:nat) (l l':side) : Prop :=
  match n with
  | O => l=l'
  | S n => exists m, pay l m /\ pays n m l'
  end.
Lemma pay2 l m : pay l m -> pay (l << S2) (m << S2).
Proof. intros H r. step. follow H. execute. Qed.
Lemma pays2 n l m : pays n l m -> pays n (l << S2) (m << S2).
Proof.
  revert l; induction n; cbn; intros l H; [congruence|].
  destruct H as [k [H K]]. exists (k << S2). auto using pay2.
Qed.
Lemma pay3 l : pay (l << S3) (l << S2).
Proof. unfold pay. execute. Qed.
Fixpoint push (l:side) (s:word) : side :=
  match s with []=>l | a::t=>push (l << mark a) t end.
Lemma outward w l m r d s : scan w 0 = (d,s) -> pays d l m ->
  l {{B}}> (map digit w *> r) -[tm]->* push m s {{B}}> r.
Proof.
  revert l m d s. induction w as [|a w IH]; intros l m d s E H.
  - inversion E; subst. cbn in H. subst. finish.
  - cbn in E. destruct (scan w 0) as [k b] eqn:F.
    inversion E; subst. destruct a.
    + destruct H as [v [P Q]]. step. follow P. step.
      eapply IH; [reflexivity|apply pays2; exact Q].
    + step. destruct k.
      * cbn in H. subst. eapply IH; reflexivity.
      * eapply IH; [reflexivity|]. exists (l << S2). auto using pays2, pay3.
Qed.

Lemma back l s :
  push l s <{{A}} 0inf -[tm]->* l <{{A}} (map digit (diff false s) *> 0inf).
Proof.
  revert l; induction s as [|a s IH]; intros l; [finish|].
  cbn [push]. follow IH. destruct a; [destruct s as [|[] s]|]; execute.
Qed.

Definition guard d : side :=
  match d with
  | O => 0inf << S1
  | 1 => 0inf << S3
  | 2 => 0inf << S2
  | S (S (S k)) => 0inf << S1 << S3 << S3 << S4 <<
                     (match k with O=>S1 | 1=>S3 | _=>S2 end) << S2
  end.
Lemma reset r : 0inf <{{B}} r -[tm]->*
  (0inf << S1 << S3 << S3 << S4 << S1) {{B}}> r.
Proof. do 33 step. finish. Qed.
Lemma more d : d<5 -> pay (guard d) (guard (S d)).
Proof.
  intros H r. destruct d as [|[|[|[|[|]]]]]; try lia.
  3: cbn; step; follow reset; execute.
  all: cbn; execute.
Qed.
Lemma guards d : d<6 -> pays d (guard 0) (guard d).
Proof.
  enough (forall n i, i+n<6 -> pays n (guard i) (guard (i+n))) as H by apply (H d 0).
  induction n; intros i E; [cbn;rewrite Nat.add_0_r;trivial|].
  exists (guard (S i)). split; [apply more;lia|].
  rewrite Nat.add_succ_r. apply IHn. lia.
Qed.

Lemma sweep w d s : scan w 0 = (d,s) -> d<6 ->
  start w -[tm]->+ start (row d s).
Proof.
  intros E H. unfold start. eapply progress_intro; [prove_step|simpl_tape].
  follow (outward _ _ _ 0inf _ _ E (guards d H)).
  step. follow back. unfold row. rewrite map_app, Str_app_assoc.
  destruct d as [|[|[|[|[|[|]]]]]]; try lia.
  2: destruct s as [|[] s]; execute.
  all: execute.
Qed.

Lemma reach w n v : epochs n w=Some v -> start w -[tm]->* start v.
Proof.
  revert w. induction n as [|n IH];intros w H.
  - inversion H. finish.
  - cbn [epochs] in H. destruct (scan w 0) as [d s] eqn:E.
    destruct (Nat.ltb d 6) eqn:D;[|discriminate].
    apply Nat.ltb_lt in D. follow100 (sweep w d s E D). exact (IH _ H).
Qed.

Lemma from_certificates P cap :
  left_check P=true -> (0<=P 0%nat initial)%Z ->
  sound_cap cap -> (exists u,cap suffix u /\ u<=48) -> ~halts tm c0.
Proof.
  intros H I C U. change (~halts tm (start [])).
  rewrite (halts_evstep_iff _ _ _ (reach _ _ _ checkpoint)).
  apply (progress_nonhalt tm (fun c=>exists w,safe P cap w /\ c=start w)).
  - intros c (w & W & ->).
    destruct (closed _ _ H C _ W) as (d & s & E & D & G).
    exists (start (row d s)). split; [eauto|exact (sweep w d s E D)].
  - exists entry. split;[exact (seed_safe P cap I U)|reflexivity].
Qed.
Definition ok_left (P:pots) := andb (left_check P) (Z.leb 0 (P 0 initial)).
Lemma both P n x : ok_left P=true -> CapProof.run n x=true -> ~halts tm c0.
Proof.
  unfold ok_left. rewrite Bool.andb_true_iff,Z.leb_le.
  intros [L I] H. unfold CapProof.run in H. revert H. generalize (Cap36.dict (Cap36.build n x)). intros t H. destruct (certified _ H) as [C R].
  exact (from_certificates _ _ L I C R).
Qed.
Lemma left_checked : ok_left (Search.score (Search.gen 18))=true.
Proof. native_check_eq. Qed.
Lemma right_certificate : CapProof.run (25*1000) Cap36.seed = true.
Proof. native_check_eq. Qed.
Theorem nonhalt: ~halts tm c0.
Proof.
  exact (both (Search.score (Search.gen 18)) (25*1000) Cap36.seed
    left_checked right_certificate).
Qed.
End TM36.
