(* BB(2,5) #07.  Based on the counter analysis of tonerio
   (bb25-07-halt-certificate) and amcknight (bb2x5-holdouts). *)
From BusyCoq Require Individual25 Helper.
From Coq Require Import List String NArith ZArith Lia.
From Coq Require Uint63.

Module TM1.
Definition tm := Eval compute in (Individual25.TM_from_str "1RB---3RA2LA2RB_2LB3LA4LB4RA0RA"%string).

Module BB25Limb.
Import Uint63.
Local Open Scope Z_scope.
Set Implicit Arguments.

Definition radix := 1350851717672992089%uint63.
Definition B := to_Z radix.
Lemma bounds : 1<B /\ 6*B < wB.
Proof. split;reflexivity. Qed.

Record limb := mk { u:int; lt:to_Z u < B }.
Definition val x := to_Z (u x).
Lemma bound x : 0<=val x<B.
Proof. split; [apply to_Z_bounded|apply lt]. Qed.

Definition norm x := (x mod radix)%uint63.
Lemma norm_spec x : to_Z (norm x)=to_Z x mod B.
Proof. apply mod_spec. Qed.
Lemma norm_small x : to_Z (norm x)<B.
Proof. rewrite norm_spec. pose proof bounds;apply Z.mod_pos_bound;lia. Qed.
Definition red x := mk (norm x) (norm_small x).

Definition prod x y :=
  let '(h,l):=mulc (u x) (u y) in diveucl_21 h l radix.
Lemma prod_spec x y :
  to_Z (fst (prod x y))=val x*val y/B /\
  to_Z (snd (prod x y))=val x*val y mod B.
Proof.
  pose proof (mulc_spec (u x) (u y)) as e.
  unfold prod,val. rewrite mulc_spec. destruct (mulc _ _) as [h l]; cbn [fst snd] in *.
  assert (hB: to_Z h < B).
  { pose proof (bound x). pose proof (bound y). pose proof bounds.
    pose proof (to_Z_bounded l). fold (val x) (val y) in e. nia. }
  unfold B. generalize (diveucl_21_spec h l radix).
  unfold Z.div,Z.modulo. destruct (diveucl_21 _ _ _), (Z.div_eucl _ _).
  intros H. apply H. exact hB.
Qed.

Definition digitZ z := red (of_Z (z mod B)).
Lemma red_spec x : val (red x)=to_Z x mod B.
Proof. apply norm_spec. Qed.
Lemma digitZ_spec z : val (digitZ z)=z mod B.
Proof.
  unfold digitZ. rewrite red_spec, of_Z_spec.
  pose proof bounds. rewrite (Z.mod_small (z mod B) wB) by
    (pose proof (Z.mod_pos_bound z B ltac:(lia));lia).
  apply Z.mod_mod;lia.
Qed.

Definition add3 a b c := red (u a+u b+u c).
Lemma add3_spec a b c : val (add3 a b c)=(val a+val b+val c) mod B.
Proof.
  pose proof (bound a). pose proof (bound b). pose proof (bound c). pose proof bounds.
  unfold add3. rewrite red_spec,!add_spec. fold (val a) (val b) (val c).
  rewrite (Z.mod_small (val a+val b) wB) by lia. rewrite (Z.mod_small _ wB) by lia. reflexivity.
Qed.

Lemma prod_lo x y : to_Z (snd (prod x y))<B.
Proof. rewrite (proj2 (prod_spec x y)). apply Z.mod_pos_bound. pose proof bounds. lia. Qed.
Lemma prod_hi x y : to_Z (fst (prod x y))<B.
Proof.
  rewrite (proj1 (prod_spec x y)). pose proof (bound x). pose proof (bound y).
  pose proof bounds. apply Z.div_lt_upper_bound;nia.
Qed.
Definition low x y := mk _ (prod_lo x y).
Definition high x y := mk _ (prod_hi x y).
Lemma low_spec x y : val (low x y) = val x*val y mod B.
Proof. exact (proj2 (prod_spec x y)). Qed.
Lemma high_spec x y : val (high x y) = val x*val y/B.
Proof. exact (proj1 (prod_spec x y)). Qed.

Record lo := pair2 { l:limb; h:limb }.
Definition value x := val (l x)+B*val (h x).
Definition M := B*B.
Definition ofZ z := pair2 (digitZ z) (digitZ (z/B)).
Definition mul x y := pair2 (low (l x) (l y))
  (add3 (high (l x) (l y)) (low (l x) (h y)) (low (h x) (l y))).
Definition plus x y :=
  let u0 := (u (l x)+u (l y))%uint63 in
  pair2 (red u0) (red (u (h x)+u (h y)+u0/radix)).
Definition minus x y :=
  let u0 := (u (l x)+radix-u (l y))%uint63 in
  pair2 (red u0) (red (u (h x)+radix-u (h y)+u0/radix-1)).

Lemma valid x : 0 <= value x < M.
Proof.
  unfold M,value. pose proof (bound (l x)). pose proof (bound (h x)). nia.
Qed.

Lemma combine a b : a mod B + B*(b mod B) = (a+B*(b-a/B)) mod M.
Proof.
  pose proof bounds. pose proof (Z.mod_pos_bound a B ltac:(lia)).
  pose proof (Z.mod_pos_bound b B ltac:(lia)).
  eapply Z.mod_unique_pos with (q:=b/B).
  - unfold M;nia.
  - pose proof (Z.div_mod a B ltac:(lia)).
    pose proof (Z.div_mod b B ltac:(lia)). unfold M. nia.
Qed.

Lemma ofZ_spec z : value (ofZ z)=z mod M.
Proof.
  unfold value,ofZ; cbn [l h]. rewrite !digitZ_spec,combine.
  f_equal. ring.
Qed.

Lemma mul_spec x y : value (mul x y)=value x*value y mod M.
Proof.
  unfold value,mul. cbn [l h].
  rewrite add3_spec,high_spec,!low_spec.
  pose proof bounds.
  rewrite <- Z.add_assoc. rewrite <- Z.add_mod_idemp_r, <-Z.add_mod, Z.add_mod_idemp_r by lia. rewrite combine.
  replace ((val (l x) + B * val (h x)) * (val (l y) + B * val (h y))) with
    (val (l x)*val (l y)+B*(val (l x)*val (h y)+val (h x)*val (l y))+
     (val (h x)*val (h y))*M) by (unfold M;ring).
  rewrite Z.mod_add by (unfold M;nia). f_equal. ring.
Qed.

Lemma plus_spec x y : value (plus x y)=(value x+value y) mod M.
Proof.
  pose proof bounds. pose proof (bound (l x)). pose proof (bound (l y)).
  pose proof (bound (h x)). pose proof (bound (h y)).
  unfold value,plus;cbn [l h]. rewrite !red_spec,!add_spec,!div_spec,!add_spec.
  fold (val (l x)) (val (l y)) (val (h x)) (val (h y)) B.
  rewrite (Z.mod_small (val (l x)+_) wB), (Z.mod_small (val (h x)+val (h y)) wB) by lia.
  pose proof (Z.div_mod (val (l x)+val (l y)) B ltac:(lia)).
  pose proof (Z.mod_pos_bound (val (l x)+val (l y)) B ltac:(lia)).
  rewrite (Z.mod_small _ wB) by nia. rewrite combine. f_equal;ring.
Qed.

Lemma minus_spec x y : value (minus x y)=(value x-value y) mod M.
Proof.
  pose proof bounds. pose proof (bound (l x)). pose proof (bound (l y)).
  pose proof (bound (h x)). pose proof (bound (h y)).
  unfold value,minus;cbn [l h].
  rewrite !red_spec, !sub_spec, !add_spec, !sub_spec, div_spec, !add_spec, sub_spec, add_spec,to_Z_1.
  fold (val (l x)) (val (l y)) (val (h x)) (val (h y)) B.
  set (a:=val (l x)+B-val (l y)).
  pose proof (Z.div_mod a B ltac:(lia)). pose proof (Z.mod_pos_bound a B ltac:(lia)).
  unfold a in *.
  repeat match goal with
  | |- context [?z mod wB] => rewrite (Z.mod_small z wB) by nia
  end.
  rewrite combine. unfold M. rewrite <- (Z.mod_add (val (l x)+B*val (h x)-(val (l y)+B*val (h y))) 1 (B*B)) by nia.
  f_equal. ring.
Qed.
End BB25Limb.

Module BB25Wide.
Import BB25Limb.
Import Uint63.
Local Open Scope Z_scope.
Set Implicit Arguments.

(* Fixed precision without storing lengths in the hot loop. *)
Fixpoint vec (n:nat) : Type :=
  match n with O=>unit | S k=>(limb * vec k)%type end.
Fixpoint unpack n : vec n -> Z :=
  match n return vec n -> Z with
  | O=>fun _=>0
  | S k=>fun xs=>val (fst xs) + B * @unpack k (snd xs)
  end.
Arguments unpack {n} _.
Fixpoint pack n (z:Z) : vec n :=
  match n with O=>tt | S k=>(digitZ z,pack k (z/B)) end.

Fixpoint prec n := match n with O=>1 | S k=>B*prec k end.
Lemma prec_pos n : 0<prec n.
Proof. induction n;cbn [prec]; pose proof bounds;nia. Qed.
Lemma unpack_bound n : forall x:vec n, 0<=unpack x<prec n.
Proof.
  induction n; intros x; [split; [apply Z.le_refl|reflexivity]|].
  cbn [unpack prec]. pose proof (bound (fst x)).
  specialize (IHn (snd x)). pose proof bounds. nia.
Qed.

Lemma packed z n : unpack (pack n z)=z mod prec n.
Proof.
  revert z. induction n;intro z; cbn [unpack pack prec fst snd].
  - now rewrite Z.mod_1_r.
  - rewrite digitZ_spec,IHn. pose proof bounds.
    pose proof (Z.div_mod z B ltac:(lia)).
    pose proof (Z.div_mod (z/B) (prec n) ltac:(pose proof (prec_pos n);lia)).
    eapply Z.mod_unique_pos with (q:=z/B/prec n); [|nia].
    pose proof (Z.mod_pos_bound z B ltac:(lia)).
    pose proof (Z.mod_pos_bound (z/B) _ (prec_pos n)). nia.
Qed.

Fixpoint adc n : vec n -> vec n -> int -> vec n :=
  match n return vec n -> vec n -> int -> vec n with
  | O => fun _ _ _ => tt
  | S k => fun x y a =>
    let t := (u (fst x) + u (fst y) + a)%uint63 in
    (red t, @adc k (snd x) (snd y) (t/radix)%uint63)
  end.
Arguments adc {n} _ _ _.

Lemma adc_ok n : forall (x y:vec n) a, to_Z a<=1 ->
  exists k, unpack x+unpack y+to_Z a=unpack (adc x y a)+prec n*k.
Proof.
  induction n;intros x y a ha;cbn [adc unpack prec fst snd].
  - exists (to_Z a);ring.
  - set (t:=(u (fst x)+u (fst y)+a)%uint63).
    pose proof (bound (fst x)). pose proof (bound (fst y)).
    pose proof bounds. pose proof (to_Z_bounded a).
    assert (e:to_Z t=val (fst x)+val (fst y)+to_Z a).
    { unfold t. rewrite !add_spec. fold (val (fst x)) (val (fst y)).
      rewrite (Z.mod_small (val (fst x)+val (fst y)) wB) by lia.
      apply Z.mod_small; lia. }

    assert (d:to_Z (t/radix)%uint63=to_Z t/B) by apply div_spec.
    assert (k:to_Z t/B<=1).
    { pose proof (Z.div_mod (to_Z t) B ltac:(lia)).
      pose proof (Z.mod_pos_bound (to_Z t) B ltac:(lia)). nia. }
    rewrite <-d in k.
    destruct (IHn (snd x) (snd y) _ k) as [j Hj].
    exists j. rewrite red_spec. rewrite d in Hj.
    pose proof (Z.div_mod (to_Z t) B ltac:(lia)). nia.
Qed.

Definition wide := vec 10.
Definition W := prec 10.
Definition rep (x:wide) := @unpack 10 x.
Definition embed := pack 10.
Definition add (x y:wide) := @adc 10 x y 0%uint63.
Definition narrow (x:wide) := pair2 (fst x) (fst (snd x)).
Lemma Wpos : 0<W.
Proof. apply prec_pos. Qed.
Lemma WM : (M | W).
Proof. exists (prec 8). change (B*(B*prec 8)=prec 8*(B*B)); ring. Qed.
Lemma rep_add x y : rep (add x y)=(rep x+rep y) mod W.
Proof.
  destruct (@adc_ok 10 x y 0%uint63 ltac:(rewrite to_Z_0;lia)) as [k h].
  rewrite to_Z_0, Z.add_0_r in h.
  eapply Z.mod_unique_pos with (q:=k); [apply unpack_bound|].
  rewrite (Z.add_comm (W*k)). exact h.
Qed.
Lemma rep_embed z : rep (embed z) = z mod W.
Proof. apply packed. Qed.
Lemma rep_narrow x : value (narrow x)=rep x mod M.
Proof.
  eapply Z.mod_unique_pos with (q:=@unpack 8 (snd (snd x)));[apply valid|].
  change (val (fst x)+B*(val (fst (snd x))+B*@unpack 8 (snd (snd x)))=
          B*B*@unpack 8 (snd (snd x))+(val (fst x)+B*val (fst (snd x)))).
  ring.
Qed.
End BB25Wide.

Module BB25Power.
(* Only multiplication by 2 is needed during replay. For constructing the
   period and passing from the stack to weights, compute 2^f modulo 3^380. *)
Import BB25Limb BB25Wide.
Import Uint63.
Local Open Scope Z_scope.
Set Implicit Arguments.

Definition zeroL := digitZ 0.
Lemma zeroL_ok : val zeroL=0.
Proof. reflexivity. Qed.

Fixpoint scatter n a : vec n -> limb -> vec n*vec n :=
  match n return vec n -> limb -> vec n*vec n with
  | O=>fun _ _=>(tt,tt)
  | S k=>fun x c=>
    let '(p,q):=@scatter k a (snd x) (high a (fst x)) in
    ((low a (fst x),p),(c,q))
  end.
Lemma scatter_ok n a : forall x c,
  let '(p,q):=@scatter n a x c in
  exists j, val a*unpack x+val c=unpack p+unpack q+prec n*j.
Proof.
  induction n;intros x c;cbn [scatter].
  - exists (val c);cbn [unpack prec];ring.
  - specialize (IHn (snd x) (high a (fst x))).
    destruct (scatter n _ _ _) as [p q]. destruct IHn as [j E].
    exists j. cbn [unpack fst snd prec]. rewrite low_spec. rewrite high_spec in E.
    pose proof (Z.div_mod (val a*val (fst x)) B ltac:(pose proof bounds;lia)).
    nia.
Qed.

Fixpoint cut n : vec (S n) -> vec n :=
  match n return vec (S n) -> vec n with
  | O=>fun _=>tt
  | S k=>fun x=>(fst x,@cut k (snd x))
  end.
Arguments cut n _ : clear implicits.
Lemma cut_ok n : forall x, exists j,
  unpack x=unpack (cut n x)+prec n*j.
Proof.
  induction n;intros x;cbn [cut unpack fst snd prec].
  - exists (val (fst x));ring.
  - destruct (IHn (snd x)) as [j E]. cbn [unpack] in E. exists j; rewrite E. ring.
Qed.
Fixpoint times n : vec n -> vec n -> vec n :=
  match n return vec n -> vec n -> vec n with
  | O=>fun _ _=>tt
  | S k=>fun x y=>
    let '(p,q):=@scatter (S k) (fst x) y zeroL in
    let t:=@times k (snd x) (cut k y) in
    @adc (S k) (@adc (S k) p q 0%uint63) (zeroL,t) 0%uint63
  end.
Arguments times n _ _ : clear implicits.
Lemma adc0_ok n (x y:vec n) : exists k,
  unpack x+unpack y=unpack (adc x y 0%uint63)+prec n*k.
Proof.
  destruct (@adc_ok n x y 0%uint63 ltac:(rewrite to_Z_0;lia)) as [k h].
  exists k. now rewrite to_Z_0,Z.add_0_r in h.
Qed.

Lemma times_ok n : forall x y, exists j,
  unpack x*unpack y=unpack (times n x y)+prec n*j.
Proof.
  induction n;intros x y.
  - exists 0;reflexivity.
  - pose proof (scatter_ok (S n) (fst x) y zeroL) as R.
    cbn [times]. destruct (scatter (S n) (fst x) y zeroL) as [p q].
    destruct R as [i R]. rewrite zeroL_ok in R.
    destruct (adc0_ok (S n) p q) as [j S1].
    destruct (@adc0_ok (S n) (adc p q 0%uint63) (zeroL,times n (snd x) (cut n y))) as [k S2].
    destruct (IHn (snd x) (cut n y)) as [t T]. destruct (@cut_ok n y) as [s A].
    exists (i+j+k+t+s*unpack (snd x)).
    change (@unpack (S n) x) with (val (fst x)+B*unpack (snd x)).
    change (@unpack (S n) (zeroL,times n (snd x) (cut n y)))
      with (val zeroL+B*unpack (times n (snd x) (cut n y))) in S2.
    rewrite zeroL_ok in S2. cbn [prec] in *. nia.
Qed.

Definition product (x y:wide) := times 10 x y.
Lemma product_ok x y : rep (product x y) = rep x*rep y mod W.
Proof.
  destruct (times_ok 10 x y) as [j E].
  eapply Z.mod_unique_pos with (q:=j);[apply unpack_bound|].
  rewrite Z.add_comm in E. exact E.
Qed.

Fixpoint binary (n:positive) :=
  match n with
  | xH=>embed 2
  | xO p=>let v:=binary p in product v v
  | xI p=>let v:=binary p in let w:=product v v in BB25Wide.add w w
  end.
Definition twoN k := match k with N0=>embed 1 | Npos p=>binary p end.
Lemma twoN_ok k : rep (twoN k) = Z.of_N (2^k) mod W.
Proof.
  pose proof Wpos. destruct k as [|p];[apply rep_embed|]. unfold twoN.
  induction p; cbn [binary].
  - replace (N.pos p~1) with (N.pos p+N.pos p+1)%N by lia.
    rewrite !N.pow_add_r,!N2Z.inj_mul,rep_add,product_ok,IHp.
    rewrite <-Z.mul_mod, <-Z.add_mod by lia.
    change (Z.of_N (2^1)) with 2. f_equal;ring.
  - replace (N.pos p~0) with (N.pos p+N.pos p)%N by lia.
    rewrite N.pow_add_r,N2Z.inj_mul,product_ok,IHp. symmetry;apply Z.mul_mod;lia.
  - apply rep_embed.
Qed.

Definition precision := Z.to_N W.
Definition power2 k := Z.to_N (rep (twoN k)).
Lemma precision_ok : Z.of_N precision=W.
Proof. apply Z2N.id. pose proof Wpos;lia. Qed.
Lemma power_ok k : power2 k=(2^k mod precision)%N.
Proof.
  unfold power2. rewrite twoN_ok. rewrite <-precision_ok,<-N2Z.inj_mod. apply N2Z.id.
Qed.
Local Open Scope N_scope.
Definition powResidue k m :=
  if m =? precision then power2 k
  else if (k <=? 1024) then (2^k mod m)
  else if precision mod m =? 0 then power2 k mod m
  else 2^k mod m.
Lemma powResidue_ok k m : powResidue k m=2^k mod m.
Proof.
  unfold powResidue. destruct (N.eqb_spec m precision) as [->|];[apply power_ok|].
  destruct (k<=?1024);[reflexivity|].
  destruct (N.eqb_spec (precision mod m) 0);[|reflexivity]. rewrite power_ok.
  assert (h:precision<>0) by (pose proof precision_ok;pose proof Wpos;lia).
  destruct (N.eq_dec m 0);[subst;rewrite N.mod_0_r in *;contradiction|].
  assert (D:(m | precision)) by (exists (precision/m);pose proof (N.div_mod precision m ltac:(lia));lia).
  destruct D as [j E]. pose proof (N.div_mod (2^k) precision h) as G.
  replace (2^k) with (2^k mod precision+(2^k/precision*j)*m) at 2 by nia.
  now rewrite N.Div0.mod_add.
Qed.
End BB25Power.

Module BB25Stack.
Import Individual25 Helper.
Import ListNotations.
Local Open Scope N_scope.
Set Implicit Arguments.

Local Notation "c '-->*' d" := (c -[tm]->* d) (at level 40).

Definition gap (l:side) := S0 >> S2 >> l.
Definition pair42 (r:side) := S4 >> S2 >> r.
Definition dig (i:N) := if i =? 0 then S3 else if i =? 1 then S4 else S0.
Definition inc (l p:side) := forall r, l <{{B}} r -->* p {{A}}> r.

Lemma carry l p : inc l p -> inc (S0 >> l) (S3 >> p).
Proof. intros h r. step. follow h. execute. Qed.

Lemma gap_inc l p q : inc l p -> inc p q -> inc (gap l) (gap q).
Proof. intros h g r. unfold gap. do 2 step. follow h. do 3 step. follow g. execute. Qed.

Inductive adds : N -> side -> side -> Prop :=
| a0 l : adds 0 l l
| aS n l p q : inc l p -> adds n p q -> adds (N.succ n) l q.

Lemma unadd n l q : adds (N.succ n) l q -> exists p, inc l p /\ adds n p q.
Proof.
  remember (N.succ n) as k. intros h; destruct h; [lia|].
  replace n0 with n in * by lia. eauto.
Qed.

Lemma add0 l p : adds 0 l p -> l=p.
Proof. remember 0 as k. intros h; destruct h; [auto|lia]. Qed.

Lemma gap_add n l p : adds (2*n) l p -> adds n (gap l) (gap p).
Proof.
  revert l. induction n using N.peano_ind; intros l h.
  - apply add0 in h. subst. constructor.
  - replace (2*N.succ n) with (N.succ (N.succ (2*n))) in h by lia.
    apply unadd in h as (u&e&h). apply unadd in h as (v&f&h).
    econstructor; [exact (gap_inc e f)|auto].
Qed.

Lemma inc_pair l p r : inc l p -> l {{A}}> pair42 r -->* gap p {{A}}> r.
Proof. intro h. unfold pair42,gap. do 3 step. follow h. execute. Qed.

Lemma digit_add n : forall x l p, x<3 -> adds ((x+n)/3) l p ->
    adds n (dig x >> l) (dig ((x+n) mod 3) >> p).
Proof.
  induction n using N.peano_ind; intros x l p hx h.
  - rewrite N.add_0_r in *. rewrite N.div_small in h by lia.
    rewrite N.mod_small by lia. apply add0 in h. subst; constructor.
  - destruct (N.eq_dec x 2) as [->|e].
    + replace (2+N.succ n) with (n+1*3) in * by lia.
      rewrite N.div_add in h by lia. rewrite N.Div0.mod_add.
      rewrite N.add_1_r in h. apply unadd in h as (u&g&h).
      econstructor; [apply carry; exact g|]. apply (IHn 0 u p); [lia|now rewrite N.add_0_l].
    + replace (x+N.succ n) with (N.succ x+n) in * by lia.
      eapply aS; [|apply IHn; [lia|exact h]].
      assert (x=0 \/ x=1) as [-> | ->] by lia; unfold inc; intros; execute.
Qed.

Definition gaps n := N.iter n gap.
Definition words n := N.iter n pair42.
Lemma gapsS n l : gaps (N.succ n) l = gap (gaps n l).
Proof. apply N.iter_succ. Qed.
Lemma wordsS n l : words (N.succ n) l = pair42 (words n l).
Proof. apply N.iter_succ. Qed.
Lemma gapsR n l : gaps (N.succ n) l = gaps n (gap l).
Proof. unfold gaps. rewrite N.iter_succ, N.iter_swap. reflexivity. Qed.
Lemma wordsR n l : words (N.succ n) l = words n (pair42 l).
Proof. unfold words. rewrite N.iter_succ, N.iter_swap. reflexivity. Qed.

Lemma gaps_add n l p : forall v, adds (2^n*v) l p -> adds v (gaps n l) (gaps n p).
Proof.
  induction n using N.peano_ind; intros v h.
  - now rewrite N.pow_0_r,N.mul_1_l in h.
  - rewrite !gapsS. apply gap_add, IHn.
    rewrite N.pow_succ_r in h by lia. now replace (2^n*(2*v)) with (2*2^n*v) by ring.
Qed.

Lemma counter n r : forall l p, adds (2^n-1) l p ->
   l {{A}}> words n r -->* gaps n p {{A}}> r.
Proof.
  induction n using N.peano_ind; intros l p h.
  - apply add0 in h. subst. constructor.
  - rewrite wordsS,gapsR. rewrite N.pow_succ_r in h by lia.
    assert (2^n<>0) by (apply N.pow_nonzero;lia).
    replace (2*2^n-1) with (N.succ (2*(2^n-1))) in h by lia.
    apply unadd in h as (u&e&h). follow (inc_pair (words n r) e). apply IHn, gap_add, h.
Qed.

Lemma B_scan n l r : gaps n l <{{B}} r -->* l <{{B}} words n r.
Proof.
  revert r. induction n using N.peano_ind; intros r; [constructor|].
  rewrite gapsS,wordsR. unfold gap,pair42. do 2 step. apply IHn.
Qed.

Lemma A_scan n l r : gaps (N.succ n) l <{{A}} S2 >> r -->*
  l <{{A}} S2 >> S2 >> words n (S4 >> r).
Proof.
  revert r. induction n using N.peano_ind; intros r.
  - cbn. execute.
  - rewrite gapsS,wordsR. unfold gap,pair42. do 6 step. apply IHn.
Qed.

Inductive core : side -> Prop :=
| end1 : core (S1 >> 0inf)
| more x l : x<3 -> core l -> core (dig x >> l)
| pad l : core l -> core (gap l).

Lemma inc_end : inc (S1 >> 0inf) (S4 >> S1 >> 0inf).
Proof. intro. execute. Qed.

Lemma end_total n : exists p, adds n (S1 >> 0inf) p /\ core p.
Proof.
  induction n using (well_founded_induction N.lt_wf_0).
  destruct (N.eq_dec n 0) as [->|e].
  - eexists; split;constructor.
  - set (k:=N.pred n). assert (n=N.succ k) by (unfold k; lia).
    rewrite H0 in *. rename n into m,k into n.
    destruct (H ((1+n)/3) ltac:(lia)) as (p&a&h).
    exists (dig ((1+n) mod 3) >> p). split.
    + econstructor; [apply inc_end|exact (digit_add n (x:=1) ltac:(lia) a)].
    + constructor;auto;lia.
Qed.

Lemma total l : core l -> forall n, exists p, adds n l p /\ core p.
Proof.
  intro h. induction h; intro n.
  - apply end_total.
  - destruct (IHh ((x+n)/3)) as (p&a&g).
    eexists; split; [exact (digit_add n H a)|constructor;auto;lia].
  - destruct (IHh (2*n)) as (p&a&g).
    eexists; split; [apply gap_add; exact a|constructor;auto].
Qed.

Lemma core_gaps n l : core l -> core (gaps n l).
Proof. intro h. induction n using N.peano_ind; [exact h|rewrite gapsS; now constructor]. Qed.

(* The left end is concrete during boot. Later the unknown high part
   may change on every addition but must remain a counter. *)
Inductive block := C (s:Sym) | M (n:N) | W (n:N).
Definition stack := list block.
Definition put (x:block) (t:side) :=
  match x with C s => s >> t | M n => gaps n t | W n => words n t end.
Definition tapeOf (l:stack) (t:side) := fold_right put t l.
Definition base (boot:bool) t := if boot then t=0inf else core t.

Fixpoint digits (fuel:nat) (v:N) : option stack :=
  if v =? 0 then Some [C S1] else
  match fuel with
  | O => None
  | S f => option_map (cons (C (dig (v mod 3)))) (digits f (v/3))
  end.

Lemma digits_ok f : forall v l, digits f v = Some l ->
  adds v (S1 >> 0inf) (tapeOf l 0inf).
Proof.
  induction f; intros v l; cbn [digits]; destruct (N.eqb_spec v 0);
    try (subst; intro e; inversion e; subst; apply a0).
  destruct (digits f (v/3)) as [p|] eqn:E; [|discriminate].
  intro h; inversion h; subst l. specialize (IHf _ _ E).
  replace v with (N.succ (v-1)) at 1 by lia.
  econstructor; [apply inc_end|].
  pose proof (@digit_add (v-1) 1 (S1 >> 0inf) (tapeOf p 0inf) ltac:(lia)) as K.
  replace (1+(v-1)) with v in K by lia. exact (K IHf).
Qed.

Definition p2 := BB25Power.powResidue.
Lemma p2_ok k m : p2 k m = 2^k mod m.
Proof. apply BB25Power.powResidue_ok. Qed.

Lemma down_mod x v m :
  (x+v mod (3*m)) mod 3 = (x+v) mod 3 /\
  ((x+v mod (3*m))/3) mod m = ((x+v)/3) mod m.
Proof.
  destruct (N.eq_dec m 0) as [->|h]; [now rewrite N.mul_0_r, N.mod_0_r|].
  replace (x+v) with (x+v mod (3*m)+(v/(3*m)*m)*3) by
    (pose proof (N.div_mod v (3*m) ltac:(lia)); nia).
  rewrite N.Div0.mod_add, N.div_add by lia. now rewrite N.Div0.mod_add.
Qed.

Definition val (s:Sym) :=
  match s with S3 => Some 0 | S4 => Some 1 | S0 => Some 2 | _ => None end.
Lemma val_ok s x : val s=Some x -> dig x=s /\ x<3.
Proof. destruct s; cbn; intros h; inversion h; subst; split; try reflexivity; lia. Qed.

Fixpoint pay (b:bool) (l:stack) (m v:N) : option stack :=
  if andb (m =? 0) (v =? 0) then Some l else
  match l with
  | [] => if b then None else Some []
  | M k::r => if andb (m =? 0) (1024 <? k) then None else
      option_map (cons (M k)) (pay b r m ((p2 k m*v) mod m))
  | C s::r => match val s with
    | None => match s,r with
      | S1,[] => if andb b (m =? 0) then digits 1600 v else None
      | _,_ => None end
    | Some x =>
      if m mod 3 =? 0 then option_map (cons (C (dig ((x+v) mod 3))))
         (pay b r (m/3) (((x+v)/3) mod (m/3)))
      else None end
  | _=>None end.

Lemma pay_ok b l : forall m v u t, base b t ->
  pay b l m (v mod m) = Some u ->
  exists w, base b w /\ adds v (tapeOf l t) (tapeOf u w).
Proof.
  induction l as [|a l IH]; intros m v u t H; cbn [pay];
    destruct (andb (m =? 0) (v mod m =? 0)) eqn:E.
  1,3: apply Bool.andb_true_iff in E as [e g]; apply N.eqb_eq in e,g;
       subst m; rewrite N.mod_0_r in g; intro h; inversion h; subst; eauto using a0.
  - destruct b; [discriminate|]. intro h; inversion h; subst.
    destruct (total H v) as (p & a & c). exists p. auto.
  - destruct a as [s|k|k]; [| |discriminate].
    + destruct (val s) as [x|] eqn:V.
      * destruct (N.eqb_spec (m mod 3) 0) as [Z|Z]; [|discriminate].
        apply val_ok in V as [<- f].
        assert (Z3 : 3*(m/3)=m) by (rewrite (N.div_mod m 3 ltac:(lia)) at 2; lia).
        destruct (down_mod x v (m/3)) as [e g].
        rewrite Z3 in e,g.
        rewrite e,g.
        destruct (pay b l (m/3) ((x+v)/3 mod (m/3))) as [p|] eqn:P; [|discriminate].
        intro h; inversion h; subst u.
        destruct (IH _ _ _ _ H P) as (w & W' & a).
        exists w. split; [exact W'|now apply digit_add].
      * destruct s,l; try discriminate.
        destruct (andb b (m=?0)) eqn:G; [|discriminate].
        apply Bool.andb_true_iff in G as [-> e]; apply N.eqb_eq in e; subst m.
        change (t=0inf) in H; subst t. rewrite N.mod_0_r.
        intro h. exists 0inf. split; [reflexivity|apply digits_ok in h;exact h].
    + destruct (andb (m=?0) (1024 <? k)); [discriminate|].
      rewrite p2_ok, <-N.Div0.mul_mod.
      destruct (pay b l m ((2^k*v) mod m)) as [p|] eqn:P; [|discriminate].
      intro h; inversion h; subst u. destruct (IH _ _ _ _ H P) as (w & W' & a).
      exists w. split; [exact W'|now apply gaps_add].
Qed.

Definition charge k m := if m=?0 then 2^k-1 else (p2 k m+(m-1)) mod m.
Lemma charge_ok k m : charge k m = (2^k-1) mod m.
Proof.
  unfold charge. destruct (N.eqb_spec m 0); [subst; now rewrite N.mod_0_r|].
  rewrite p2_ok, N.Div0.add_mod_idemp_l.
  replace (2^k+(m-1)) with (2^k-1+1*m) by (pose proof (N.pow_nonzero 2 k ltac:(lia)); lia).
  apply N.Div0.mod_add.
Qed.

Definition payment b l k :=
  match (if k <=? 1024 then pay b l 0 (2^k-1) else None) with
  | Some u => Some u
  | None => pay b l (3^378) (charge k (3^378))
  end.
Lemma payment_ok b l k u t : base b t -> payment b l k = Some u ->
   exists w, base b w /\ adds (2^k-1) (tapeOf l t) (tapeOf u w).
Proof.
  intros h. unfold payment.
  generalize (3^378). intro m.
  destruct (k <=? 1024).
  - destruct (pay b l 0 (2^k-1)) as [v|] eqn:e.
    + intro g. inversion g; subst. eapply (@pay_ok b l 0 (2^k-1) u t h).
      now rewrite N.mod_0_r.
    + rewrite charge_ok. exact (@pay_ok b l m (2^k-1) u t h).
  - rewrite charge_ok. exact (@pay_ok b l m (2^k-1) u t h).
Qed.
End BB25Stack.
Local Opaque BB25Stack.p2.

Module BB25Visits.
Import Individual25 Helper BB25Stack.
Import ListNotations.
Local Open Scope N_scope.
Set Implicit Arguments.
Local Notation "c '-->*' d" := (c -[tm]->* d) (at level 40).

Definition pushM n l :=
  match l with M k::r => M (n+k)::r | _ => M n::l end.
Definition pushW n l :=
  match l with W k::r => W (n+k)::r | _ => W n::l end.
Definition pushL s l :=
  match s,l with S0,C S2::r => pushM 1 r | _,_ => C s::l end.
Definition pushR s r :=
  match s,r with S4,C S2::l => pushW 1 l | _,_ => C s::r end.

Lemma pushM_ok n l t : tapeOf (pushM n l) t = gaps n (tapeOf l t).
Proof. destruct l as [|[] l]; try reflexivity. cbn [pushM tapeOf fold_right put]. apply N.iter_add. Qed.
Lemma pushW_ok n l t : tapeOf (pushW n l) t = words n (tapeOf l t).
Proof. destruct l as [|[] l]; try reflexivity. cbn [pushW tapeOf fold_right put]. apply N.iter_add. Qed.
Lemma pushL_ok s l t : tapeOf (pushL s l) t = s >> tapeOf l t.
Proof. destruct s,l as [|[[]| |] l]; try reflexivity. apply pushM_ok. Qed.
Lemma pushR_ok s l t : tapeOf (pushR s l) t = s >> tapeOf l t.
Proof. destruct s,l as [|[[]| |] l]; try reflexivity. apply pushW_ok. Qed.

Definition pop (b:bool) l :=
  match l with
  | [] => if b then Some (S0,[]) else None
  | C x::u => Some (x,u)
  | M (Npos k)::u => Some (S0,C S2::(if Pos.eqb k 1 then u else M (Pos.pred_N k)::u))
  | W (Npos k)::u => Some (S4,C S2::(if Pos.eqb k 1 then u else W (Pos.pred_N k)::u))
  | _ => None end.

Lemma pop_ok b l t x r : base b t -> pop b l = Some (x,r) ->
  tapeOf l t = x >> tapeOf r t.
Proof.
  destruct l as [|[s|[|k]|[|k]] l]; cbn [pop]; intros H e; try discriminate.
  - destruct b; [|discriminate]. change (t=0inf) in H. inversion e; subst. apply const_unfold.
  - inversion e; subst. reflexivity.
  - destruct (Pos.eqb_spec k 1) as [->|h]; inversion e; subst; [reflexivity|].
    cbn [tapeOf fold_right put]. replace (N.pos k) with (N.succ (Pos.pred_N k)) by lia.
    rewrite gapsS. reflexivity.
  - destruct (Pos.eqb_spec k 1) as [->|h]; inversion e; subst; [reflexivity|].
    cbn [tapeOf fold_right put]. replace (N.pos k) with (N.succ (Pos.pred_N k)) by lia.
    rewrite wordsS. reflexivity.
Qed.

Record frame := F { st:Q; way:dir; lefts:stack; rights:stack }.
Definition view a (t:side) :=
  let l := tapeOf a.(lefts) t in
  let r := tapeOf a.(rights) 0inf in
  match a.(way) with L => l <{{st a}} r | R => l {{st a}}> r end.
Definition valid b a c :=
  forall t, base b t -> exists u, base b u /\ view a t -->* view c u.

Definition read b a :=
  match a.(way) with
  | L => option_map (fun '(x,l) => (l,x,rights a)) (pop b (lefts a))
  | R => option_map (fun '(x,r) => (lefts a,x,r)) (pop true (rights a))
  end.

Lemma read_ok b a l x r : read b a=Some(l,x,r) ->
  forall t, base b t -> view a t=(st a;; tapeOf l t {{x}} tapeOf r 0inf).
Proof.
  destruct a as [q [] p s]; unfold view,read; cbn [way lefts rights st]; intros e t h.
  - destruct (pop b p) as [[y u]|] eqn:g; [|discriminate].
    inversion e; subst. rewrite (@pop_ok b p t _ _ h g). reflexivity.
  - destruct (pop true s) as [[y u]|] eqn:g; [|discriminate].
    inversion e; subst. rewrite (@pop_ok true s 0inf _ _ eq_refl g). reflexivity.
Qed.

Definition basic b a :=
  match read b a with
  | Some(l,x,r) =>
    match tm (st a,x) with
    | Some(y,L,q) => Some (F q L l (pushR y r))
    | Some(y,R,q) => Some (F q R (pushL y l) r)
    | None => None end
  | _ => None end.
Lemma basic_ok b a c : basic b a=Some c -> valid b a c.
Proof.
  unfold basic. destruct (read b a) as [[[l x] r]|] eqn:e; [|discriminate].
  destruct (tm (st a,x)) as [[[y []] q]|] eqn:g; try discriminate;
    intros k t h; injection k as <-; exists t; split; auto;
    rewrite (@read_ok b a _ _ _ e _ h); apply evstep_one;
    cbn [view way st lefts rights].
  - rewrite pushR_ok. apply step_left. exact g.
  - rewrite pushL_ok. apply step_right. exact g.
Qed.

Definition boost b a :=
  match a with
  | F B L (M n::l) r => Some (F B L l (pushW n r))
  | F A L (M (Npos n)::l) (C S2::r) =>
     let r' := C S4::r in
     let r'' := if Pos.eqb n 1 then r' else W (Pos.pred_N n)::r' in
     Some (F A L l (C S2::C S2::r''))
  | F A R l (W n::r) =>
     option_map (fun p => F A R (pushM n p) r) (payment b l n)
  | _ => None end.

Lemma boost_ok b a c : boost b a=Some c -> valid b a c.
Proof.
  destruct a as [[] [] l r]; cbn [boost]; try discriminate.
  - destruct l as [|[|[|n]|] l],r as [|[[]| |] r]; try discriminate.
    cbn [boost]. destruct (Pos.eqb_spec n 1) as [-> | e]; intro h; injection h as <-;
      intros t ht; exists t; split; auto; cbn [view way st lefts rights].
    + exact (A_scan 0 (tapeOf l t) (tapeOf r 0inf)).
    + cbn [tapeOf fold_right put].
      replace (N.pos n) with (N.succ (Pos.pred_N n)) by lia. apply A_scan.
  - destruct r as [|[| |n] r]; try discriminate. cbn [boost].
    destruct (payment b l n) as [p|] eqn:e; [|discriminate].
    intro h; injection h as <-. intros t g.
    destruct (@payment_ok b l n p t g e) as (u & hu & a).
    exists u. split; auto. cbn [view way st lefts rights].
    rewrite pushM_ok. apply counter. exact a.
  - destruct l as [|[|n|] l]; try discriminate.
    intro h; injection h as <-. intros t ht; exists t; split; auto.
    cbn [view way st lefts rights]. rewrite pushW_ok. apply B_scan.
Qed.

Definition tick b a := match boost b a with
  | Some c => c
  | None => match basic b a with Some c => c | None => a end end.
Definition run (b:bool) (n:nat) a := Nat.iter n (tick b) a.

Lemma tick_ok b a : valid b a (tick b a).
Proof.
  unfold tick. destruct (boost b a) as [c|] eqn:e; [now apply boost_ok|].
  destruct (basic b a) as [c|] eqn:h; [now apply basic_ok|].
  intros t ht; exists t; auto.
Qed.
Lemma run_ok b n a : valid b a (run b n a).
Proof.
  intros t h. induction n; [exists t; auto|].
  destruct IHn as (p & g & u).
  destruct (@tick_ok b (run b n a) p g) as (q & k & v).
  exists q. split; auto. eapply evstep_trans; eassumption.
Qed.
Definition stop a :=
  match read false a with
  | Some(_,x,_) => match tm (st a,x) with None=>true | _=>false end
  | _=>false end.
Lemma stop_ok a t : core t -> stop a=true -> halts tm (view a t).
Proof.
  intro H. unfold stop. destruct (read false a) as [[[l x] r]|] eqn:E; [|discriminate].
  rewrite (@read_ok false a _ _ _ E t H).
  destruct (tm (st a,x)) eqn:e; [discriminate|]. intro; apply halted_halts; exact e.
Qed.

Definition bank := list (N*N).
Definition unpack (xs:bank) t :=
  fold_right (fun '(g,x) l => gaps g (dig x >> l)) t xs.
Definition trits (xs:bank) := Forall (fun z => snd z < 3) xs.
Definition front n (xs:bank) :=
  match xs with [] => [] | (g,x)::r => (n+g,x)::r end.

Fixpoint parse (b:bool) (l:stack) : option bank :=
  match l with
  | [] => if b then None else Some []
  | C s::r =>
    match val s with
    | Some d => option_map (cons (0,d)) (parse b r)
    | None => match s,r with S1,[] => if b then Some [] else None | _,_=>None end end
  | M k::r => match parse b r with Some (x::xs) => Some (front k (x::xs)) | _=>None end
  | _=>None end.
Definition entry t := gap (S4 >> t) {{A}}> 0inf.
Definition project b a :=
  match a with F A R (M 1::C S4::l) [] => parse b l | _=>None end.
Lemma parse_ok b l : forall t xs, base b t -> parse b l=Some xs ->
  trits xs /\ exists u, core u /\ tapeOf l t=unpack xs u.
Proof.
  induction l as [|[s|k|k] l IH]; cbn [parse]; intros t xs h.
  - destruct b; [discriminate|]. intro e; injection e as <-. split; [constructor|exists t;auto].
  - destruct (val s) as [d|] eqn:v.
    + destruct (parse b l) as [p|]; [|discriminate]. intro e; injection e as <-.
      destruct (IH t p h eq_refl) as (g & u & a & f). apply val_ok in v as [<- v].
      split; [constructor;auto|]. exists u. split;auto.
      change (dig d >> tapeOf l t = dig d >> unpack p u). now rewrite f.
    + destruct s,l,b; try discriminate. change (t=0inf) in h. subst.
      intro e; injection e as <-. split; [constructor|]. exists (S1 >> 0inf). split; [constructor|reflexivity].
  - destruct (parse b l) as [[|[g d] r]|]; try discriminate. intro e; injection e as <-.
    destruct (IH t _ h eq_refl) as (v & u & a & f).
    inversion v; subst. split; [constructor;auto|]. exists u; split; auto.
    change (gaps k (tapeOf l t) = gaps (k+g) (dig d >> unpack r u)).
    rewrite f. symmetry. apply N.iter_add.
  - discriminate.
Qed.

Lemma project_ok b a xs t : base b t -> project b a=Some xs ->
   trits xs /\ exists u, core u /\ view a t=entry (unpack xs u).
Proof.
  destruct a as [[] [] l r]; try discriminate.
  destruct l as [|[|[|[p|p|]]|] l]; try discriminate.
  destruct l as [|[[]| |] l],r; try discriminate.
  intros h e. destruct (@parse_ok b l t xs h e) as (v & u & g & a).
  split; auto. exists u. split; auto. rewrite <- a. reflexivity.
Qed.

Definition reached xs := trits xs /\ exists u, core u /\ c0 -->* entry (unpack xs u).

Lemma unpack_core xs t : trits xs -> core t -> core (unpack xs t).
Proof.
  induction 1 as [|[g x] l hx h IH]; intro c; [exact c|].
  apply core_gaps,more;auto.
Qed.

Lemma truncate xs t : trits xs -> core t -> forall k,
  trits (firstn k xs) /\ exists u, core u /\ unpack xs t=unpack (firstn k xs) u.
Proof.
  induction 1 as [|[g x] l hx h IH]; intros c k.
  - rewrite firstn_nil. split;[constructor|eauto].
  - destruct k as [|k]; cbn [firstn].
    + split; [constructor|]. exists (unpack ((g,x)::l) t). split; [|reflexivity].
      apply unpack_core; [constructor|]; auto.
    + destruct (IH c k) as (v & u & a & f). split; [constructor;auto|]. exists u. split;auto.
      unfold unpack in *. cbn [fold_right]. now rewrite f.
Qed.

Definition initial n := run true n (F A R [] []).
Lemma initial_ok n xs : project true (initial n) = Some xs ->
  reached (firstn 360 xs).
Proof.
  intro h. destruct (@run_ok true n (F A R [] []) 0inf eq_refl) as (p & g & e).
  destruct (@project_ok true _ xs p g h) as (v & u & a & f).
  destruct (truncate v a 360) as (w & z & k & b).
  split;auto. exists z. split;auto. rewrite <- b,<- f. exact e.
Qed.

Lemma boot_n_ok n xs :
  option_map (firstn 360) (project true (initial n))=Some xs -> reached xs.
Proof.
  destruct (project true (initial n)) eqn:E; [|discriminate].
  intro h. injection h as <-. now apply initial_ok in E.
Qed.

Definition pack (xs:bank) : stack :=
  fold_right (fun '(g,x) l => let l':=C (dig x)::l in if g=?0 then l' else M g::l') [] xs.
Definition start xs := F A R (M 1::C S4::pack xs) [].
Lemma start_ok xs t : view (start xs) t = entry (unpack xs t).
Proof.
  assert (e:tapeOf (pack xs) t=unpack xs t).
  { induction xs as [|[g x] xs IH]; [reflexivity|].
    unfold pack,unpack,tapeOf in *. cbn [fold_right].
    destruct (N.eqb_spec g 0); subst; cbn [tapeOf fold_right put] in *; rewrite IH; reflexivity. }
  rewrite <- e. reflexivity.
Qed.

Definition wall n xs := project false (run false n (start xs)).
Definition last_visit n xs := stop (run false n (start xs)).
Lemma wall_ok n xs ys : reached xs -> wall n xs = Some ys -> reached ys.
Proof.
  intros (_ & t & h & e) g.
  destruct (@run_ok false n (start xs) t h) as (u & a & f).
  rewrite start_ok in f.
  destruct (@project_ok false _ ys u a g) as (v & p & k & b).
  split;auto. exists p. split;auto. rewrite <- b. eapply evstep_trans;eassumption.
Qed.
Lemma last_ok n xs : reached xs -> last_visit n xs = true -> halts tm c0.
Proof.
  intros (_ & t & h & e) g.
  destruct (@run_ok false n (start xs) t h) as (u & a & f).
  rewrite start_ok in f.
  exact (halts_evstep _ _ _ (halts_evstep _ _ _ (stop_ok _ a g) f) e).
Qed.
End BB25Visits.

Module BB25Sweep.
(* A normal visit: sweep left, then pay the pending carry on return.
   The decomposition follows tonerio's WallLogic and ScanRules. *)
Import Individual25 Helper BB25Stack BB25Visits.
Import ListNotations.
Local Open Scope N_scope.
Set Implicit Arguments.
Local Notation "c '-->*' d" := (c -[tm]->* d) (at level 40).

Definition back (l r:side) := l <{{A}} S2 >> S2 >> r.
Definition echo := S2 >> S4 >> S2 >> 0inf.
Definition paid l n q :=
  exists v, (forall r, back l r -->* v {{A}}> r) /\ adds n v q.

Lemma single l p : adds 1 l p -> inc l p.
Proof.
  intro h. change (adds (N.succ 0) l p) in h.
  apply unadd in h as (u & e & h). apply add0 in h. now subst.
Qed.

Lemma exit l : l {{A}}> echo -->* entry l.
Proof. unfold entry,echo,gap. execute. Qed.

Lemma paid_gap l n q : paid l (2*n+1) q -> paid (gap l) n (gap q).
Proof.
  intros (u & h & a). rewrite N.add_1_r in a.
  apply unadd in a as (v & e & g).
  exists (gap v). split; [|now apply gap_add].
  intro r. mid (back l (pair42 r)).
  - unfold back,gap,pair42. do 6 step. finish.
  - follow (h (pair42 r)). now apply inc_pair.
Qed.

Definition stretch k n := 2^k*(n+1)-1.
Lemma stretch_eq k n : stretch k n+1 = 2^k*(n+1).
Proof. unfold stretch. pose proof (N.pow_nonzero 2 k ltac:(lia)). nia. Qed.
Lemma paid_many k l q : forall n,
  paid l (stretch k n) q -> paid (gaps k l) n (gaps k q).
Proof.
  induction k using N.peano_ind; intros n h.
  - replace (stretch 0 n) with n in h by (unfold stretch; rewrite N.pow_0_r; lia). exact h.
  - rewrite !gapsS. apply paid_gap, IHk.
    replace (stretch k (2*n+1)) with (stretch (N.succ k) n); auto.
    unfold stretch. rewrite N.pow_succ_r by lia. f_equal. ring.
Qed.

Lemma paid_pass n p q : paid p (n/3) q ->
   paid (S3 >> p) n (dig (n mod 3) >> q).
Proof.
  intros (v & h & a). exists (S3 >> v). split.
  - intro r. unfold back in *. step. follow (h (S2 >> r)). execute.
  - exact (@digit_add n 0 v q ltac:(lia) a).
Qed.

Lemma paid_borrow n p q : paid p ((4*n+1)/3) q ->
  paid (gap (S0 >> gap p)) n (gap (gap (dig ((4*n+1) mod 3) >> q))).
Proof.
  intros (v & h & a). exists (gap (gap (S4 >> v))). split.
  - intro r. unfold back,gap in *. do 27 step.
    follow (h (S2 >> S4 >> S2 >> S4 >> S4 >> r)). execute.
  - apply gap_add,gap_add. replace (4*n+1) with (1+2*(2*n)) in * by ring.
    exact (@digit_add (2*(2*n)) 1 v q ltac:(lia) a).
Qed.

Lemma paid_stop n p q : adds (1+2*(n/3)) p q ->
  paid (S4 >> p) n (dig (n mod 3) >> gap q).
Proof.
  rewrite N.add_comm, N.add_1_r. intro a. apply unadd in a as (v & e & h).
  exists (S3 >> gap v). split.
  - intro r. unfold back,gap. do 3 step. follow e. execute.
  - exact (@digit_add n 0 (gap v) (gap q) ltac:(lia) (gap_add (n/3) h)).
Qed.
End BB25Sweep.

Module BB25Columns.
(* Exact integer semantics, independent of the representation of residues. *)
Import Individual25 Helper BB25Stack BB25Visits BB25Sweep.
Import ListNotations.
Set Implicit Arguments.
Local Open Scope Z_scope.
Local Notation "c '-->*' d" := (c -[tm]->* d) (at level 40).
Local Notation "'nz' x" := (Z.of_N x) (at level 30).

Definition size f := nz (2^f).
Lemma size_s f : size (N.succ f)=2*size f.
Proof. unfold size. rewrite N.pow_succ_r by lia. now rewrite N2Z.inj_mul. Qed.
Lemma size_add i j : size (i+j)=size i*size j.
Proof. unfold size. now rewrite N.pow_add_r, N2Z.inj_mul. Qed.

(* A hidden suffix may be assigned any weight. Thus there is no need
   to reduce modulo 3^length in the semantic transition rules. *)
Inductive enc : N -> list N -> Z -> side -> Prop :=
| hidden t v : core t -> enc 0 [] v t
| row g x f fs v t : (x<3)%N -> enc f fs v t ->
    enc (g+f) (f::fs) (3*v+nz x*size f) (gaps g (dig x >> t)).

Lemma enc_gap f fs v t : enc f fs v t -> fs<>[] ->
  enc (N.succ f) fs v (gap t).
Proof.
  destruct 1; [congruence|]. intro.
  rewrite <-N.add_succ_l, <-gapsS. constructor;auto.
Qed.

Lemma div3 (n:N) : nz n = 3*nz (n/3) + nz (n mod 3).
Proof.
  pose proof (N.div_mod n 3 ltac:(lia)) as h.
  apply (f_equal Z.of_N) in h. rewrite N2Z.inj_add,N2Z.inj_mul in h. exact h.
Qed.

Lemma enc_add f fs v t : enc f fs v t -> forall n,
    exists u, adds n t u /\ enc f fs (v + nz n * size f) u.
Proof.
  induction 1 as [t v h|g x f fs v t hx h IH]; intro n.
  - destruct (total h n) as (u & e & c); exists u;split;auto;constructor;auto.
  - set (a:=(x+2^g*n)%N).
    destruct (IH (a/3)%N) as (u & e & c).
    exists (gaps g (dig (a mod 3) >> u)). split.
    + apply gaps_add. exact (digit_add _ hx e).
    + replace (3*v+nz x*size f+nz n*size (g+f)) with
        (3*(v+nz (a/3)*size f)+nz (a mod 3)*size f).
      * constructor; auto. lia.
      * rewrite size_add. pose proof (div3 a) as d.
        unfold a at 1 in d. rewrite N2Z.inj_add, N2Z.inj_mul in d.
        fold (size g) in d. apply (f_equal (fun z => z*size f)) in d. cbn beta in d. nia.
Qed.

Definition sees d z f i := (3*d | z - d*i*size f).
Lemma size_unit f : size f * size f mod 3 = 1.
Proof.
  induction f using N.peano_ind; [reflexivity|].
  rewrite size_s. replace (2*size f*(2*size f)) with (4*(size f*size f)) by ring.
  rewrite Z.mul_mod by lia. rewrite IHf;reflexivity.
Qed.

Lemma sees_ok d v f x i : 0 < d -> (x<3)%N -> 0<=i<3 ->
  sees d (d*(3*v+nz x*size f)) f i -> nz x=i.
Proof.
  intros hd hx hi [k E].
  assert (a:(nz x-i)*size f=3*(k-v)) by
    (apply (Z.mul_reg_l _ _ d);[lia|nia]).
  pose proof (Z.div_mod (size f*size f) 3 ltac:(lia)) as e.
  rewrite size_unit in e.
  apply (f_equal (fun z => z*(nz x-i))) in e.
  apply (f_equal (fun z => z*size f)) in a. cbn beta in a,e.
  assert (nz x-i=3*((k-v)*size f-(size f*size f/3)*(nz x-i))) by nia. lia.
Qed.

Inductive scan : Z -> N -> Z -> list N -> list N -> Z -> Prop :=
| done d e z f fs : (f<=e)%N -> fs<>[] -> sees d z f 1 ->
    scan d e z (f::fs) (N.succ f::fs) 0
| pass d e z f fs ys k : (f<=e)%N -> sees d z f 0 ->
    scan (3*d) f z fs ys k ->
    scan d e z (f::fs) (N.succ f::ys) (k+4*d*size f)
| borrow d e z f fs ys k : (N.succ f<e)%N -> sees d z (N.succ f) 2 ->
    scan (3*d) f (z-2*d*size (N.succ f)) fs ys k ->
    scan d e z (N.succ f::fs) (N.succ f::ys) (k-2*d*size (N.succ f)).

Lemma upper d e z fs ys k : scan d e z fs ys k ->
  exists f r, fs=f::r /\ (f<=e)%N.
Proof. destruct 1; eauto 6 using N.lt_le_incl. Qed.

Lemma enc_inv e f fs v t : enc e (f::fs) v t ->
  exists g x w p, e=(g+f)%N /\ v=3*w+nz x*size f /\ t=gaps g (dig x >> p) /\
                     (x<3)%N /\ enc f fs w p.
Proof. inversion 1; subst; eauto 12. Qed.

Lemma dec_gap f fs v t g r : enc (N.succ f) fs v t ->
   fs=g::r -> (g<=f)%N -> exists u, t=gap u /\ enc f fs v u.
Proof.
  intros h -> le. apply enc_inv in h as (k & x & w & p & a & -> & -> & b & c).
  replace k with (N.succ (f-g)) by lia. rewrite gapsS. eexists. split;[reflexivity|].
  replace f with (f-g+g)%N at 1 by lia. constructor;auto.
Qed.

Lemma stretch_z g n : nz (stretch g n)+1 = size g*(nz n+1).
Proof.
  pose proof (f_equal Z.of_N (stretch_eq g n)) as e.
  rewrite N2Z.inj_add,N2Z.inj_mul,N2Z.inj_add in e. exact e.
Qed.

Definition funds e v n := v+2*(nz n+1)*size e.

Lemma done_funds f g n w :
   3*(w+nz (1+2*(stretch g n/3))*size f)+nz (stretch g n mod 3)*size (N.succ f)
     = funds (g+f) (3*w+1*size f) n.
Proof.
  unfold funds. rewrite size_s,size_add,N2Z.inj_add,N2Z.inj_mul.
  pose proof (stretch_z g n) as E. rewrite (div3 (stretch g n)) in E.
  apply (f_equal (fun z => z*size f)) in E. cbn beta in E.
  change (nz 1) with 1. change (nz 2) with 2. nia.
Qed.

Lemma pass_funds f g n w :
  3*funds f w (stretch g n/3)+nz (stretch g n mod 3)*size (N.succ f)
    = funds (g+f) (3*w+0*size f) n + 4*size f.
Proof.
  unfold funds. rewrite size_s,size_add.
  pose proof (stretch_z g n) as E. rewrite (div3 (stretch g n)) in E.
  apply (f_equal (fun z => z*size f)) in E. cbn beta in E. nia.
Qed.

Lemma borrow_funds f g n w :
  let u := (4*stretch g n+1)%N in
  3*funds f w (u/3)+nz (u mod 3)*size (N.succ f)
    = funds (N.succ g + N.succ f) (3*w+2*size (N.succ f)) n - 2*size (N.succ f).
Proof.
  intro u. unfold funds. rewrite size_add,!size_s.
  pose proof (stretch_z g n) as E. pose proof (div3 u) as D.
  unfold u at 1 in D. rewrite N2Z.inj_add, N2Z.inj_mul in D.
  change (nz 4) with 4 in D. change (nz 1) with 1 in D.
  apply (f_equal (fun z => z*size f)) in E,D. cbn beta in E,D. nia.
Qed.

Lemma scan_ok d e z fs ys k : scan d e z fs ys k ->
  0<d -> forall t v n, enc e fs v t -> z=d*v ->
  exists q w, paid t n q /\ enc (N.succ e) ys w q /\ d*w=d*funds e v n+k.
Proof.
  induction 1 as [d e z f fs le ne s | d e z f fs ys k le s a IH |
                   d e z f fs ys k le s a IH];
    intros hd t v n b E; apply enc_inv in b as (g & x & w & p & -> & -> & -> & hx & b);
    subst z.
  - assert (x=1)%N by (pose proof (@sees_ok d w _ x 1 hd hx ltac:(try lia) s);lia). subst x.
    destruct (enc_add b (1+2*(stretch g n/3))) as (u & h & c).
    eexists _,_. split; [apply paid_many,paid_stop;exact h|].
    split.
    + rewrite <- N.add_succ_r. econstructor;[apply N.mod_lt;lia|exact (enc_gap c ne)].
    + rewrite done_funds. change (nz 1) with 1. ring.
  - assert (x=0)%N by (pose proof (@sees_ok d w _ x 0 hd hx ltac:(try lia) s);lia). subst x.
    destruct (IH ltac:(lia) p w (stretch g n/3)%N b ltac:(change (nz 0) with 0;ring))
      as (u & y & h & c & r).
    eexists _,_. split; [apply paid_many,paid_pass;exact h|].
    split.
    + rewrite <- N.add_succ_r. econstructor;[apply N.mod_lt;lia|exact c].
    + change (nz 0) with 0. pose proof (pass_funds f g n w) as G.
      apply (f_equal (fun x => d*x)) in G. cbn beta in G. nia.
  - assert (x=2)%N by (pose proof (@sees_ok d w _ x 2 hd hx ltac:(try lia) s);lia). subst x.
    destruct (upper a) as (j & r & e & h).
    destruct (dec_gap b e h) as (u & -> & c).
    set (i:=N.pred g). assert (g=N.succ i) as G0 by (unfold i;lia). clearbody i. subst g.
    destruct (IH ltac:(lia) u w ((4*stretch i n+1)/3)%N c ltac:(change (nz 2) with 2;ring))
      as (p & y & h' & c' & r').
    eexists _,_. split; [rewrite gapsR;apply paid_many,paid_borrow;exact h'|].
    split.
    + replace (N.succ (N.succ i + N.succ f)) with (N.succ (N.succ i)+N.succ f)%N by lia.
      rewrite <- !gapsR. econstructor;[apply N.mod_lt;lia|exact c'].
    + change (nz 2) with 2. pose proof (borrow_funds f i n w) as G.
      cbn zeta in G. apply (f_equal (fun x => d*x)) in G. cbn beta in G. nia.
Qed.

Lemma entry_gap l p : adds 1 l p -> entry l -->* back (gap p) echo.
Proof.
  intro e;apply single in e. unfold entry,back,echo,gap.
  do 20 step. follow e. execute.
Qed.

Definition at_cut e fs a :=
  exists t, enc e fs (a-size e) t /\ c0 -->* entry t.
Lemma normal e fs a ys k : scan 1 (N.succ e) a fs ys k ->
  at_cut e fs a -> at_cut (N.succ (N.succ e)) ys (a+8*size e+k).
Proof.
  intros s (t & h & r). destruct (enc_add h 1) as (p & g & b).
  destruct (upper s) as (j & rest & E & _).
  pose proof (enc_gap b ltac:(congruence)) as u.
  change (nz 1) with 1 in u.
  destruct (scan_ok s ltac:(lia) 0%N u ltac:(ring)) as (q & w & (z & f & x) & y & l).
  apply add0 in x; subst z. exists q. split.
  - unfold funds in l. change (nz 0) with 0 in l. rewrite !size_s in *.
    replace (a+8*size e+k-2*(2*size e)) with w by lia. exact y.
  - follow r. follow (entry_gap g). follow (f echo). apply exit.
Qed.
End BB25Columns.

Module BB25Codec.
Import Individual25 Helper BB25Stack BB25Visits BB25Columns.
Import ListNotations.
Local Open Scope Z_scope.
Set Implicit Arguments.
Local Notation "'nz' x" := (Z.of_N x) (at level 30).

Fixpoint scale {T} (xs:list T) :=
  match xs with [] => 1 | _::r => 3*scale r end.
Lemma scale_pos {T} (xs:list T) : 0<scale xs.
Proof. induction xs; cbn [scale];lia. Qed.

Definition congr m x y := exists z:Z, x = y + m*z.
Lemma csym m x y : congr m x y -> congr m y x.
Proof. intros [k ->]. exists (-k). ring. Qed.
Lemma ctrans m x y z : congr m x y -> congr m y z -> congr m x z.
Proof. intros [k ->] [l ->]. exists (l+k). ring. Qed.
Lemma cmod m x : 0<m -> congr m x (x mod m).
Proof. intro h;exists (x/m). rewrite Z.add_comm. apply Z.div_mod;lia. Qed.
Lemma enc_shift f fs x t : enc f fs x t -> forall y, congr (scale fs) y x -> enc f fs y t.
Proof.
  induction 1 as [t v h|g i f fs v t a h IH];intros y [k ->]; [now constructor|].
  cbn [scale]. replace (3*v+nz i*size f+3*scale fs*k) with (3*(v+scale fs*k)+nz i*size f) by ring.
  constructor;auto. apply IH. exists k. reflexivity.
Qed.

Definition small f m := nz (p2 f (Z.to_N m)).
Lemma small_ok f m : 0<m -> congr m (size f) (small f m).
Proof.
  intro h. unfold small,size. rewrite p2_ok,N2Z.inj_mod,Z2N.id by lia. now apply cmod.
Qed.
Definition encode (xs:bank) :=
  fold_right (fun '(g,x) '(f,fs,v) =>
    ((g+f)%N,f::fs,3*v+nz x*small f (3*scale fs))) (0%N,(@nil N),0) xs.

Lemma encode_ok xs : trits xs -> forall t, core t ->
  let '(f,fs,v) := encode xs in enc f fs v (unpack xs t).
Proof.
  induction 1 as [|[g x] r a h IH]; intros t c.
  - cbn [encode unpack fold_right]. constructor;auto.
  - specialize (IH t c). unfold encode,unpack in *. cbn [fold_right].
    destruct (fold_right _ _ r) as [[f fs] v] eqn:E.
    eapply enc_shift; [apply row; [exact a|exact IH]|].
    destruct (small_ok f (m:=3*scale fs) ltac:(pose proof (scale_pos fs);lia)) as [i e].
    cbn [scale]. exists (-nz x*i). rewrite e. ring.
Qed.
Definition initial_weight (xs:bank) :=
  let '(e,fs,v):=encode xs in (e,fs,v+small e (scale fs)).
Lemma initial_weight_ok xs e fs a :
  initial_weight xs=(e,fs,a) -> reached xs -> at_cut e fs a.
Proof.
  unfold initial_weight. intro E. intros (g & t & h & p).
  pose proof (encode_ok g h) as c. destruct (encode xs) as [[f ls] v].
  injection E as -> -> <-. exists (unpack xs t); split;auto.
  eapply enc_shift; [exact c|].
  destruct (small_ok e (scale_pos fs)) as [k ->]. exists (-k). ring.
Qed.

Fixpoint decode (fs:list N) (e:N) (a:Z) : bank :=
  match fs with
  | [] => []
  | f::r =>
    let u := small f (3*scale r) in
    let x := (a*u) mod 3 in
    ((e-f)%N,Z.to_N x)::decode r f ((a-x*u)/3)
  end.

Lemma decode_digit f fs w x : (x<3)%N ->
  (3*w+nz x*size f)*small f (3*scale (fs:list N)) mod 3 = nz x.
Proof.
  intros h. pose proof (scale_pos fs).
  destruct (small_ok f (m:=3*scale fs) ltac:(lia)) as [k e].
  assert (q:size f*small f (3*scale fs) mod 3=1).
  { rewrite <-size_unit with (f:=f).
    replace (size f * size f) with (size f*small f (3*scale fs)+(size f*scale fs*k)*3)
      by (apply (f_equal (fun z=>size f*z)) in e; cbn beta in e;nia).
    rewrite Z.mod_add;lia. }
  set (u:=small f (3*scale fs)) in *.
  replace ((3*w+nz x*size f)*u) with (nz x*(size f*u)+(w*u)*3) by ring.
  rewrite Z.mod_add, Z.mul_mod, q by lia. lia.
Qed.

Lemma decode_ok f fs w t : enc f fs w t ->
  forall v, congr (scale fs) w v ->
  trits (decode fs f v) /\ exists p, core p /\ t=unpack (decode fs f v) p.
Proof.
  induction 1 as [p v h|g x f fs a t h c IH]; intros v' E; [split;[constructor|exists p;auto]|].
  cbn [decode]. cbn [scale] in E. destruct E as [k E].
  set (u:=small f (3*scale fs)) in *.
  assert (D:v'*u mod 3=nz x).
  { rewrite <- (decode_digit f fs a h), E.
    fold u. replace ((v'+3*scale fs*k)*u) with (v'*u+(scale fs*k*u)*3) by ring.
    rewrite Z.mod_add by lia. reflexivity. }
  rewrite D, N2Z.id. replace (g+f-f)%N with g by lia.
  destruct (small_ok f (m:=3*scale fs) ltac:(pose proof (scale_pos fs);lia)) as [i e].
  fold u in e.
  assert (Q : congr (scale fs) a ((v'-nz x*u)/3)).
  { exists (k-nz x*i).
    replace (v'-nz x*u) with ((a+scale fs*(nz x*i-k))*3) by (rewrite e in E;nia).
    rewrite Z.div_mul by lia. ring. }
  destruct (IH _ Q) as (v & p & C & F).
  split;[constructor;auto|]. exists p. split;auto. rewrite F. reflexivity.
Qed.

Definition recover (e:N) (fs:list N) (a:Z) := decode fs e (a-small e (scale fs)).
Lemma recover_ok e fs a : at_cut e fs a -> reached (recover e fs a).
Proof.
  intros (p & c & r). unfold recover.
  destruct (decode_ok c (v:=a-small e (scale fs))) as (v & t & h & E).
  - destruct (small_ok e (scale_pos fs)) as (k & ->). exists (-k);ring.
  - split;auto. exists t. split;auto. now rewrite <-E.
Qed.
End BB25Codec.

Module BB25Flow.
Import BB25Columns BB25Codec.
Import ListNotations.
Local Open Scope Z_scope.
Set Implicit Arguments.

(* A request is a bound on the next column position and a source weight.
   Flow threads the sum of the updates made by the unprocessed suffix. *)
Definition stream := list (N*Z).
Inductive flow (d:Z) : stream -> list N -> Z -> list N -> Z -> Prop :=
| idle fs a : flow d [] fs a fs a
| send e z hs fs a us k ys b :
    scan d e (z+a) fs us k ->
    flow d hs us (a+k) ys b ->
    flow d ((e,z)::hs) fs a ys b.

Lemma scan_mul d e z fs us k : scan d e z fs us k -> (d | k).
Proof.
  induction 1.
  - exists 0;ring.
  - destruct IHscan as [n ->]. exists (3*n+4*size f). ring.
  - destruct IHscan as [n ->]. exists (3*n-2*size (N.succ f)). ring.
Qed.
Lemma flow_mul d hs fs a ys b : flow d hs fs a ys b -> (d | a) -> (d | b).
Proof.
  induction 1; intro h;auto. apply IHflow,Z.divide_add_r;auto. now apply scan_mul in H.
Qed.

Lemma unflow d e z hs fs a ys b : flow d ((e,z)::hs) fs a ys b ->
  exists us k, scan d e (z+a) fs us k /\ flow d hs us (a+k) ys b.
Proof. inversion 1;subst;eauto. Qed.

Lemma scan_ne d e z fs us k : scan d e z fs us k -> us<>[].
Proof. destruct 1;discriminate. Qed.
Lemma flow_ne d hs fs a ys b : flow d hs fs a ys b -> fs<>[] -> ys<>[].
Proof. induction 1;auto. intros. apply IHflow. eapply scan_ne;eauto. Qed.

(* Read a column from head to tail of the input stream. The incoming
   contribution from the suffix has no effect on any branch here. *)
Inductive column (d:Z) : stream -> N -> Z -> stream -> N -> Z -> Prop :=
| empty f k : column d [] f k [] f k
| hit e z l f k r g b :
    (f<=e)%N -> sees d (z+k) f 1 ->
    column d l (N.succ f) k r g b ->
    column d ((e,z)::l) f k r g b
| through e z l f k r g b :
    (f<=e)%N -> sees d (z+k) f 0 ->
    column d l (N.succ f) (k+4*d*size f) r g b ->
    column d ((e,z)::l) f k ((f,z+k)::r) g b
| take e z l f k r g b :
    (N.succ f<e)%N -> sees d (z+k) (N.succ f) 2 ->
    column d l (N.succ f) (k-2*d*size (N.succ f)) r g b ->
    column d ((e,z)::l) (N.succ f) k ((f,z+k-2*d*size (N.succ f))::r) g b.

Lemma sees_plus d z f i a : sees d z f i -> (3*d | a) -> sees d (z+a) f i.
Proof. intros [j x] [u ->]. exists (j+u). nia. Qed.

Theorem plug d l f k r g y : column d l f k r g y ->
  forall fs a us b, fs<>[] -> (3*d|a) -> flow (3*d) r fs a us b ->
  flow d l (f::fs) (k+a) (g::us) (y+b).
Proof.
  induction 1; intros fs a us w ne h v.
  - inversion v;subst;constructor.
  - eapply send with (k:=0).
    + rewrite Z.add_assoc. apply done;auto. now apply sees_plus.
    + rewrite Z.add_0_r;auto.
  - apply unflow in v as (xs & c & s & v).
    eapply send with (us:=N.succ f::xs) (k:=c+4*d*size f).
    + rewrite Z.add_assoc. apply pass;auto. now apply sees_plus.
    + replace (k+a+(c+4*d*size f)) with (k+4*d*size f+(a+c)) by ring.
      apply IHcolumn; [eapply scan_ne;eauto|apply Z.divide_add_r;auto;now apply scan_mul in s|exact v].
  - apply unflow in v as (xs & c & s & v).
    eapply send with (us:=N.succ f::xs) (k:=c-2*d*size (N.succ f)).
    + rewrite Z.add_assoc. apply borrow;auto;[now apply sees_plus|].
      replace (z+k+a-2*d*size (N.succ f)) with (z+k-2*d*size (N.succ f)+a) by ring. exact s.
    + replace (k+a+(c-2*d*size (N.succ f))) with (k-2*d*size (N.succ f)+(a+c)) by ring.
      apply IHcolumn; [eapply scan_ne;eauto|apply Z.divide_add_r;auto;now apply scan_mul in s|exact v].
Qed.

Lemma split_flow d l r fs a ys b : flow d (l++r) fs a ys b ->
  exists us c, flow d l fs a us c /\ flow d r us c ys b.
Proof.
  revert fs a. induction l as [|[e z] l IH]; intros fs a h.
  - exists fs,a. split;[constructor|exact h].
  - apply unflow in h as (us & k & g & h).
    apply IH in h as (vs & c & u & v).
    exists vs,c. split;[eapply send;eauto|exact v].
Qed.

(* The processed positions are stored in reverse order, root last. *)
Definition starts (p fs:list N) a :=
  match rev_append p fs with []=>False | e::xs=>at_cut e xs a end.
Definition segment d p a q b hs :=
  forall fs u ys v, fs<>[] -> (d|u) -> flow d hs fs u ys v ->
    starts p fs (a+u) -> starts q ys (b+v).

Lemma compose d p a q b r c l h :
  segment d p a q b l -> segment d q b r c h -> segment d p a r c (l++h).
Proof.
  intros H G fs u ys v ne du f s. apply split_flow in f as (us & k & A & B).
  apply (G us k ys v (flow_ne A ne) (flow_mul A du) B).
  exact (H _ _ _ _ ne du A s).
Qed.

Lemma deepen d p a q b l f h g k :
  segment d p a q b l -> column d l f 0 h g k ->
  segment (3*d) (f::p) a (g::q) (b+k) h.
Proof.
  intros S C fs u ys v ne du w A.
  pose proof (plug C ne du w) as B. rewrite Z.add_0_l in B.
  rewrite <-Z.add_assoc. refine (S (f::fs) u (g::ys) (k+v) ltac:(discriminate) _ B A).
  destruct du as [j ->]. exists (3*j); ring.
Qed.

Lemma base_visit e a : segment 1 [e] a [N.succ (N.succ e)]
    (a+8*size e) [(N.succ e,a)].
Proof.
  intros fs u ys v _ _ f s. apply unflow in f as (us & k & g & h).
  inversion h; subst. unfold starts;cbn [rev_append].
  replace (a+8*size e+(u+k)) with (a+u+8*size e+k) by ring.
  exact (normal g s).
Qed.
End BB25Flow.

Module BB25Mod.
Import BB25Limb BB25Wide BB25Codec BB25Columns.
Import Uint63.
Local Open Scope Z_scope.
Set Implicit Arguments.

Lemma crefl m x : congr m x x.
Proof. exists 0;ring. Qed.
Lemma cadd m x y z t : congr m x y -> congr m z t -> congr m (x+z) (y+t).
Proof. intros [i ->] [j ->];exists (i+j);ring. Qed.
Lemma csub m x y z t : congr m x y -> congr m z t -> congr m (x-z) (y-t).
Proof. intros [i ->] [j ->];exists (i-j);ring. Qed.
Lemma cmul m x y z t : congr m x y -> congr m z t -> congr m (x*z) (y*t).
Proof. intros [i ->] [j ->];exists (i*t+j*y+m*i*j);ring. Qed.
Lemma cdown n m x y : (n|m) -> congr m x y -> congr n x y.
Proof. intros [i ->] [j ->];exists (i*j);ring. Qed.
Lemma cdiv m x y : congr m x y -> (m|x-y).
Proof. intros [k ->];exists k;ring. Qed.
Lemma ccheck m x y : (x-y) mod m=0 -> congr m x y.
Proof.
  intro h. destruct (Z.eq_dec m 0).
  - subst. rewrite Zmod_0_r in h. exists 0;lia.
  - apply Z.mod_divide in h as [k e];auto. exists k;nia.
Qed.
Lemma Mpos : 0<M.
Proof. pose proof bounds;unfold M;nia. Qed.

Ltac solve_c :=
  first [apply crefl | assumption | apply cadd;solve_c | apply csub;solve_c | apply cmul;solve_c
        |apply cmod;first [apply Wpos|apply Mpos]
        |apply csym; apply cmod;first [apply Wpos|apply Mpos]].

Lemma ofZ_c z : congr M (value (ofZ z)) z.
Proof. rewrite ofZ_spec;solve_c. Qed.
Lemma narrow_c x : congr M (value (narrow x)) (rep x).
Proof. rewrite rep_narrow;solve_c. Qed.
Lemma add_c x y : congr W (rep (BB25Wide.add x y)) (rep x+rep y).
Proof. rewrite rep_add;solve_c. Qed.
Lemma embed_c z : congr W (rep (embed z)) z.
Proof. rewrite rep_embed;solve_c. Qed.
Lemma plus_c x y : congr M (value (plus x y)) (value x+value y).
Proof. rewrite plus_spec;solve_c. Qed.
Lemma minus_c x y : congr M (value (minus x y)) (value x-value y).
Proof. rewrite minus_spec;solve_c. Qed.
Lemma mul_c x y : congr M (value (BB25Limb.mul x y)) (value x*value y).
Proof. rewrite BB25Limb.mul_spec;solve_c. Qed.

(* We only need soundness of this divisibility test. *)
Record mask := Mask {lom:int; him:int}.
Definition modOK m d := to_Z (lom m)*to_Z (him m)=3*d /\
  (to_Z (lom m)|B) /\ 0<to_Z (lom m) /\ 0<to_Z (him m) /\ (3*d|M) /\ (to_Z (him m)=1 \/ to_Z (lom m)=B).
Definition multiple (m:mask) x :=
  andb (eqb (u (l x) mod lom m) 0) (eqb (u (h x) mod him m) 0).
Lemma multiple_ok m d x : modOK m d -> multiple m x=true -> (3*d|value x).
Proof.
  intros (e & [t a] & b & c & _ & f) p. unfold multiple in p.
  apply Bool.andb_true_iff in p as [r s].
  apply eqb_spec in r,s. apply (f_equal to_Z) in r,s.
  rewrite mod_spec,to_Z_0 in r,s.
  destruct (proj1 (Z.mod_divide _ _ (not_eq_sym (Z.lt_neq _ _ b))) r) as [i ri].
  destruct (proj1 (Z.mod_divide _ _ (not_eq_sym (Z.lt_neq _ _ c))) s) as [j sj].
  unfold value,val. rewrite ri,sj,<-e.
  (* The low word must also vanish if a high divisor is required. *)

  destruct f as [->|f].
  - exists (i+t*j); rewrite a;ring.
  - assert (i=0).
    { pose proof (bound (l x));unfold val in *. rewrite f in ri. clear b c a e r s sj. nia. }
    subst. exists j;rewrite f;ring.
Qed.

Definition checkMask m d :=
  let a:=to_Z (lom m) in let b:=to_Z (him m) in
  andb (Z.eqb (a*b) (3*d)) (andb (Z.eqb (B mod a) 0)
  (andb (0<?a) (andb (0<?b) (andb (Z.eqb (M mod (3*d)) 0)
      (orb (Z.eqb b 1) (Z.eqb a B)))))).
Definition mkMask d :=
  let a:=Z.min (3*d) B in Mask (of_Z a) (of_Z (3*d/a)).
Lemma mask_ok m d : checkMask m d=true -> modOK m d.
Proof.
  unfold checkMask,modOK.
  rewrite !Bool.andb_true_iff, Bool.orb_true_iff, !Z.eqb_eq,!Z.ltb_lt.
  intros (e & p & a & b & q & v). split;auto. split.
  - exact (proj1 (Z.mod_divide _ _ (not_eq_sym (Z.lt_neq _ _ a))) p).
  - repeat split;auto. rewrite <-e in q |- *.
    apply (proj1 (Z.mod_divide _ _ (not_eq_sym (Z.lt_neq _ _ (Z.mul_pos_pos _ _ a b))))) in q;auto.
Qed.

Inductive choice := stop | push | pull | bad.
Definition twice x := plus x x.
Definition choose m z w :=
  if multiple m z then push else
  if multiple m (minus z w) then stop else
  if multiple m (minus z (twice w)) then pull else bad.

Lemma mult_c m d x z : modOK m d -> multiple m x=true -> congr (3*d) (value x) z ->
  (3*d|z).
Proof.
  intros h r [i e]. destruct (multiple_ok x h r) as [j q]. exists (j-i);nia.
Qed.
Lemma choose_ok m d x y z f :
  modOK m d -> congr (3*d) (value x) z -> congr (3*d) (value y) (d*BB25Columns.size f) ->
  match choose m x y with
  | stop => sees d z f 1
  | push => sees d z f 0
  | pull => sees d z f 2
  | bad => True
  end.
Proof.
  intros h a b. pose proof h as (_ & _ & _ & _ & g & _).
  unfold choose,sees. destruct (multiple m x) eqn:E.
  - replace (z-d*0*BB25Columns.size f) with z by ring. eapply mult_c;eauto.
  - destruct (multiple m (minus x y)) eqn:F.
    + replace (d*1*BB25Columns.size f) with (d*BB25Columns.size f) by ring.
      eapply mult_c;[exact h|exact F|].
      eapply ctrans;[eapply cdown;[exact g|apply minus_c]|solve_c].
    + destruct (multiple m (minus x (twice y))) eqn:G;[|exact I].
      replace (d*2*BB25Columns.size f) with (d*BB25Columns.size f+d*BB25Columns.size f) by ring.
      eapply mult_c;[exact h|exact G|].
      eapply ctrans;[eapply cdown;[exact g|apply minus_c]|].
      apply csub;auto. eapply ctrans;[eapply cdown;[exact g|apply plus_c]|solve_c].
Qed.
End BB25Mod.

Module BB25Tracker.
Import BB25Limb BB25Wide BB25Mod BB25Columns BB25Codec BB25Flow.
Import ListNotations.
Local Open Scope Z_scope.
Set Implicit Arguments.

(* Store credits and debits separately. No wide multiplication or
   division is needed while following a signal through the suffix. *)
Record balance := Bal { credits:wide; debits:wide }.
Definition total b := rep (credits b)-rep (debits b).
Definition view b := minus (narrow (credits b)) (narrow (debits b)).
Definition earn b x := Bal (add (credits b) x) (debits b).
Definition spend b x := Bal (credits b) (add (debits b) x).
Definition twiceW x := add x x.
Definition null := Bal (embed 0) (embed 0).
Lemma total0 : total null=0.
Proof. unfold total,null;cbn [credits debits];ring. Qed.
Lemma view_ok b : congr M (value (view b)) (total b).
Proof. eapply ctrans;[apply minus_c|apply csub;apply narrow_c]. Qed.
Lemma twiceW_ok x a : congr W (rep x) a -> congr W (rep (twiceW x)) (2*a).
Proof. intro h. replace (2*a) with (a+a) by ring. eapply ctrans;[apply add_c|solve_c]. Qed.
Lemma earn_ok b x a z : congr W (total b) a -> congr W (rep x) z ->
  congr W (total (earn b x)) (a+z).
Proof.
  unfold total,earn. cbn [credits debits]. intros [i e] [j f].
  destruct (add_c (credits b) x) as [k g]. exists (k+i+j);nia.
Qed.
Lemma spend_ok b x a z : congr W (total b) a -> congr W (rep x) z ->
  congr W (total (spend b x)) (a-z).
Proof.
  unfold total,spend. cbn [credits debits]. intros [i e] [j f].
  destruct (add_c (debits b) x) as [k g]. exists (i-j-k);nia.
Qed.

Record slot := Slot { loc:N; wt:wide; test:option mask }.
Definition grow t := Slot (N.succ (loc t)) (twiceW (wt t)) (test t).
Definition locs := map loc.
Definition slotOK d t := congr W (rep (wt t)) (d*size (loc t)) /\
  match test t with None=>True | Some m=>modOK m d end.
Fixpoint tracks d ts :=
  match ts with
  | [] => True
  | t::r => slotOK d t /\ tracks (3*d) r
  end.
Lemma grow_ok d t : slotOK d t -> slotOK d (grow t).
Proof.
  intros [h e]. unfold slotOK,grow. cbn [loc wt test]. split;auto.
  rewrite size_s. replace (d*(2*size (loc t))) with (2*(d*size (loc t))) by ring.
  now apply twiceW_ok.
Qed.

Definition makeSlot d f :=
  let m:=mkMask d in
  Slot f (embed (d*small f W)) (if checkMask m d then Some m else None).
Fixpoint prepare d fs :=
  match fs with
  | [] => []
  | f::r => makeSlot d f::prepare (3*d) r
  end.
Lemma prepare_ok d fs : tracks d (prepare d fs) /\ locs (prepare d fs)=fs.
Proof.
  revert d;induction fs as [|f fs IH];intros d;[split;[exact I|reflexivity]|].
  destruct (IH (3*d)) as [e g]. split.
  - split;auto. unfold slotOK,makeSlot. cbn [wt loc test]. split.
    + eapply ctrans;[apply embed_c|]. apply cmul;[apply crefl|apply csym,small_ok,Wpos].
    + destruct (checkMask _ _) eqn:C;auto. now apply mask_ok.
  - change (f::locs (prepare (3*d) fs)=f::fs). now rewrite g.
Qed.

Fixpoint sweep (ts:list slot) (e:N) (z:lo) (a:balance) : option (list slot*balance) :=
  match ts with
  | [] => None
  | t::r =>
    let f:=loc t in let w:=wt t in
    match test t with
    | None=>None
    | Some m=>
      if (f<=?e)%N then
        match choose m z (narrow w) with
        | stop=>match r with []=>None | _=>Some (grow t::r,a) end
        | push=>option_map (fun '(us,b)=>(grow t::us,b))
                  (sweep r f z (earn a (twiceW (twiceW w))))
        | pull=>if andb (0<?f)%N (f<?e)%N then
                  let w':=twiceW w in
                  option_map (fun '(us,b)=>(t::us,b))
                    (sweep r (N.pred f) (minus z (narrow w')) (spend a w'))
                else None
        | bad=>None
        end
      else None
    end
  end.

Lemma wlow x z : congr W (rep x) z -> congr M (value (narrow x)) z.
Proof. intro h;eapply ctrans;[apply narrow_c|eapply cdown;eauto using WM]. Qed.
Lemma sweep_ok ts d : tracks d ts -> forall e z a us b v u,
  sweep ts e z a=Some (us,b) -> congr M (value z) v -> congr W (total a) u ->
  tracks d us /\ exists k, scan d e v (locs ts) (locs us) k /\ congr W (total b) (u+k).
Proof.
  revert d;induction ts as [|t r IH];intros d A e z a us b v u E H G;[discriminate|].
  destruct A as [T R]. pose proof T as [hw hm].
  cbn [sweep] in E. destruct (test t) as [m|] eqn:X;[|discriminate].
  destruct (loc t<=?e)%N eqn:F;[apply N.leb_le in F|discriminate].
  pose proof hm as (_ & _ & _ & _ & D & _).
  pose proof (@choose_ok m d z (narrow (wt t)) v (loc t) hm (cdown D H) (cdown D (@wlow (wt t) _ hw))) as C.
  destruct (choose m z (narrow (wt t)));[| | |discriminate].
  - destruct r;[discriminate|]. injection E as <- <-. split;[split;auto using grow_ok|].
    exists 0. split;[apply done;auto;discriminate|now rewrite Z.add_0_r].
  - destruct (sweep r _ _ _) as [[ws w]|] eqn:S;[|discriminate]. injection E as <- <-.
    destruct (IH _ R _ _ _ _ _ _ _ S H (@earn_ok _ _ _ _ G (@twiceW_ok _ _ (@twiceW_ok _ _ hw))))
      as (U & k & h & g).
    split;[split;auto using grow_ok|].
    exists (k+4*d*size (loc t)). split;[apply pass;auto|].
    replace (u+(k+4*d*size (loc t))) with (u+2*(2*(d*size (loc t)))+k) by ring;auto.
  - destruct (andb _ _) eqn:B;[|discriminate].
    apply Bool.andb_true_iff in B as [P L]. apply N.ltb_lt in P,L.
    destruct (sweep r _ _ _) as [[ws w]|] eqn:S;[|discriminate]. injection E as <- <-.
    assert (h:congr M (value (minus z (narrow (twiceW (wt t))))) (v-2*d*size (loc t))).
    { eapply ctrans;[apply minus_c|]. apply csub;auto.
      rewrite <-Z.mul_assoc. exact (@wlow _ _ (@twiceW_ok _ _ hw)). }
    destruct (IH _ R _ _ _ _ _ _ _ S h (@spend_ok _ _ _ _ G (@twiceW_ok _ _ hw)))
      as (U & k & j & g).
    split;[split;auto|].
    exists (k-2*d*size (loc t)). split.
    + change (scan d e v (loc t::locs r) (loc t::locs ws) (k-2*d*size (loc t))).
      replace (loc t) with (N.succ (N.pred (loc t))) in C,L,j |- * by lia.
      rewrite N.pred_succ in j. apply borrow;auto.
    + replace (u+(k-2*d*size (loc t))) with (u-2*(d*size (loc t))+k) by ring;auto.
Qed.
End BB25Tracker.

Module BB25Signal.
Import BB25Limb BB25Wide BB25Mod BB25Columns BB25Codec BB25Flow BB25Tracker.
Import ListNotations.
Local Open Scope Z_scope.
Set Implicit Arguments.

Definition places := list (N*Z).
Definition top (p:places) := match p with []=>0%N | (f,_)::_=>f end.
Definition coords (p:places) := map (@fst N Z) p.
Definition weights (p:places) := map (fun x=>ofZ (snd x)) p.
Fixpoint dot (p:places) (ts:list lo) : Z :=
  match p,ts with
  | (_,w)::r,t::s => w*value t+dot r s
  | _,_ => 0
  end.
Fixpoint accum (ws ts:list lo) (a:lo) : lo :=
  match ws,ts with
  | w::r,t::s => accum r s (plus a (mul w t))
  | _,_ => a
  end.

Lemma accum_ok p ts a :
  congr M (value (accum (weights p) ts a)) (value a + dot p ts).
Proof.
  revert ts a. induction p as [|[f w] p IH];intros [|t ts] a;
    cbn [dot accum weights map fst snd];try (rewrite Z.add_0_r;apply crefl).
  rewrite Z.add_assoc. eapply ctrans;[apply IH|]. apply cadd;[|apply crefl].
  eapply ctrans;[apply plus_c|]. apply cadd;[apply crefl|].
  eapply ctrans;[apply mul_c|]. apply cmul;[apply ofZ_c|apply crefl].
Qed.

Record event := Ev { offset:N; debt:N; taps:list lo }.
Definition source p a h := a + dot p (taps h).
Definition indicates p a h (s:N*Z) :=
  (fst s+debt h=top p+offset h)%N /\ congr M (source p a h) (snd s).
Definition signals p a := Forall2 (indicates p a).

(* All events in a packet are interpreted relative to the same prefix.
   The correction generated by the suffix is threaded by replay. *)
Fixpoint replay (hs:list event) e ws a ts b :=
  match hs with
  | []=>Some (ts,b)
  | h::hs =>
    let z:=plus (accum ws (taps h) a) (view b) in
    match sweep ts (e+offset h-debt h) z b with
    | None=>None
    | Some (us,c)=>replay hs e ws a us c
    end
  end.
Lemma replay_ok hs p a l : signals p a hs l -> forall d ts b u rs w,
  tracks d ts -> congr W (total b) u ->
  replay hs (top p) (weights p) (ofZ a) ts b=Some (rs,w) ->
  tracks d rs /\ exists v, flow d l (locs ts) u (locs rs) v /\ congr W (total w) v.
Proof.
  induction 1 as [|h [e z] hs l [E C] _ IH];intros d ts b u rs w T G R.
  - injection R as <- <-. split;auto. exists u. split;[constructor|auto].
  - cbn [fst snd] in E,C. unfold source in C.
    cbn [replay] in R. replace (top p+offset h-debt h)%N with e in R by lia.
    destruct (sweep _ _ _ _) as [[us c]|] eqn:U;[|discriminate].
    assert (H:congr M (value (plus (accum (weights p) (taps h) (ofZ a)) (view b))) (z+u)).
    { eapply ctrans;[apply plus_c|]. apply cadd.
      - eapply ctrans;[apply accum_ok|]. eapply ctrans;[|exact C].
        apply cadd; [apply ofZ_c|apply crefl].
      - eapply ctrans;[apply view_ok|eapply cdown;[apply WM|exact G]]. }
    destruct (@sweep_ok ts d T _ _ _ _ _ _ _ U H G) as (V & k & S & Q).
    destruct (IH _ _ _ _ _ _ V Q R) as (A & v & B & J).
    split;auto. exists v. split; [eapply send;eauto|auto].
Qed.
End BB25Signal.

Module BB25Prefix.
Import BB25Limb BB25Wide BB25Mod BB25Columns BB25Codec BB25Flow BB25Tracker BB25Signal.
Import ListNotations.
Local Open Scope Z_scope.
Set Implicit Arguments.

Inductive fits : Z -> places -> Prop :=
| root e w : congr W w (size e) -> fits 1 [(e,w)]
| extend d p f w : fits d p -> congr W w (d*size f) -> fits (3*d) ((f,w)::p).

Lemma fits_ne d p : fits d p -> p<>[].
Proof. destruct 1;discriminate. Qed.

(* Going from p to q each coordinate moves right. The gap between two
   consecutive coordinates may grow but may never shrink. *)
Fixpoint wider d g (p q:places) : Prop :=
  match p,q with
  | [],[]=>True
  | (f,w)::r,(x,v)::s => (f+g<=x)%N /\ congr d w v /\ wider d (x-f)%N r s
  | _,_=>False
  end.
Fixpoint testRange d g (p q:places) : bool :=
  match p,q with
  | [],[]=>true
  | (f,w)::r,(x,v)::s => andb (f+g<=?x)%N
       (andb (Z.eqb ((w-v) mod d) 0) (testRange d (x-f)%N r s))
  | _,_=>false
  end.
Lemma range_ok d p : forall g q, testRange d g p q=true -> wider d g p q.
Proof.
  induction p as [|[f w] p IH];intros g [|[x v] q];cbn [testRange wider];try discriminate;auto.
  rewrite !Bool.andb_true_iff,N.leb_le,Z.eqb_eq.
  intros (a & b & h);repeat split;auto using ccheck.
Qed.
Lemma wider_small d m p : (d|m) -> forall q g h, (h<=g)%N ->
  wider m g p q -> wider d h p q.
Proof.
  intros D. induction p as [|[f w] p IH];intros [|[x v] q] g h H F;
    cbn [wider] in *; try contradiction; auto.
  destruct F as (a & b & c);split;[lia|]. split;[eapply cdown;eassumption|eapply IH;[apply N.le_refl|exact c]].
Qed.
Lemma wider_trans d p : forall q r g h k, (k<=g+h)%N ->
  wider d g p q -> wider d h q r -> wider d k p r.
Proof.
  induction p as [|[f w] p IH];intros [|[x v] q] [|[y u] r] g h k H A B;
    cbn [wider] in *;try contradiction;auto.
  destruct A as (a & b & c),B as (m & n & o).
  split;[lia|]. split;[eapply ctrans;eassumption|eapply IH;[|exact c|exact o];lia].
Qed.
Lemma wider_top d g p q : p<>[] -> wider d g p q -> (top p+g<=top q)%N.
Proof. destruct p as [|[f w] p],q as [|[x v] q];cbn [wider top];tauto. Qed.
Lemma dot_wider d p : forall g q ts, (d|M) -> wider d g p q ->
  congr d (dot p ts) (dot q ts).
Proof.
  induction p as [|[f w] p IH];intros g [|[x v] q] [|t ts] D H;
    cbn [wider dot] in *;try contradiction; try apply crefl.
  destruct H as (_ & h & k). apply cadd;[apply cmul;solve_c|eapply IH;eauto].
Qed.

(* One affine update per processed position. *)
Record move := Shift { step:N; fee:Z }.
Definition factor o := small (step o) W.
Definition moved o x := (x * factor o) mod W.
Fixpoint advance os (p:places) : places :=
  match os,p with
  | o::os,(f,w)::r => ((f+step o)%N,moved o w)::advance os r
  | _,_ => p
  end.
Fixpoint gain os (p:places) :=
  match os,p with
  | o::os,(_,w)::r => w*fee o+gain os r
  | _,_ => 0
  end.
Definition shift os := match os with []=>0%N|o::_=>step o end.
Lemma top_shift os p : p<>[] -> top (advance os p)=(top p+shift os)%N.
Proof. destruct p as [|[f w] p],os;cbn [top advance shift];congruence || lia. Qed.
Lemma moved_ok o w a : congr W w a -> congr W (moved o w) (a*size (step o)).
Proof.
  intro e. eapply ctrans;[apply csym,cmod,Wpos|]. apply cmul;auto.
  apply csym,small_ok,Wpos.
Qed.
Lemma fits_adv d p : fits d p -> forall os, fits d (advance os p).
Proof.
  induction 1;intros [|o os];cbn [advance].
  - constructor;auto.
  - destruct os; apply root; rewrite size_add; now apply moved_ok.
  - constructor;auto.
  - constructor;auto. rewrite size_add,Z.mul_assoc. now apply moved_ok.
Qed.
Lemma adv_wider d p : forall q g os, (d|W) -> wider d g p q ->
  wider d g (advance os p) (advance os q).
Proof.
  induction p as [|[f w] p IH];intros [|[x v] q] g [|o os] D E;
    cbn [advance wider] in *;auto;try contradiction.
  destruct E as (a & b & c). split;[lia|]. split.
  - unfold moved. eapply ctrans;[eapply cdown;[exact D|apply csym,cmod,Wpos]|].
    eapply ctrans;[|eapply cdown;[exact D|apply cmod,Wpos]]. apply cmul;[exact b|apply crefl].
  - replace (x+step o-(f+step o))%N with (x-f)%N by lia;auto.
Qed.
Lemma gain_wider d p : forall q g os, wider d g p q -> congr d (gain os p) (gain os q).
Proof.
  induction p as [|[f w] p IH];intros [|[x v] q] g [|o os] E;
    cbn [gain wider] in *;try contradiction;try apply crefl.
  destruct E as (_ & a & b). apply cadd;[solve_c|eapply IH;eauto].
Qed.

Fixpoint joint xs ys :=
  match xs,ys with
  | o::xs,t::ys => Shift (step o + step t) ((fee o + factor o * fee t) mod W)::joint xs ys
  | [],_=>ys
  | _,_=>xs
  end.
Lemma advance_nil xs : advance xs [] = [].
Proof. destruct xs; reflexivity. Qed.
Lemma gain_nil xs : gain xs [] = 0.
Proof. destruct xs; reflexivity. Qed.
Lemma joint_adv xs : forall ys p,
  coords (advance (joint xs ys) p) = coords (advance ys (advance xs p)).
Proof.
  induction xs as [|o xs IH];intros [|t ys] [|[f w] p];try reflexivity;
    cbn [advance joint coords map step fst]. rewrite N.add_assoc,IH. reflexivity.
Qed.
Lemma joint_gain xs : forall ys p, congr W (gain (joint xs ys) p)
  (gain xs p+gain ys (advance xs p)).
Proof.
  induction xs as [|o xs IH];intros [|t ys] [|[f w] p];
    try (rewrite !gain_nil,advance_nil,gain_nil;apply crefl);
    try (cbn [joint gain advance];rewrite ?Z.add_0_r,?Z.add_0_l;apply crefl).
  cbn [joint gain advance fee]. destruct (IH ys p) as [j E].
  destruct (cmod (fee o+factor o*fee t) Wpos) as [i A].
  destruct (cmod (w*factor o) Wpos) as [k C].
  unfold moved. exists (j-w*i+k*fee t). nia.
Qed.
End BB25Prefix.

Module BB25Join.
Import BB25Limb BB25Wide BB25Mod BB25Columns BB25Codec BB25Flow BB25Tracker BB25Signal BB25Prefix.
Import ListNotations.
Local Open Scope Z_scope.
Set Implicit Arguments.

Definition table xs := map (fun o=>(ofZ (fee o),ofZ (factor o))) xs.
Fixpoint retap (tb:list (lo*lo)) ts :=
  match tb,ts with
  | [],_=>ts
  | (c,f)::tb,t::ts=>plus c (mul f t)::retap tb ts
  | (c,f)::tb,[]=>c::retap tb []
  end.
Lemma retap_ok xs : forall p ts,
  congr M (dot p (retap (table xs) ts)) (gain xs p+dot (advance xs p) ts).
Proof.
  induction xs as [|o xs IH];intros [|[f w] p] ts;
    cbn [advance table map retap gain dot];try (rewrite Z.add_0_l;apply crefl).
  pose proof (IH p) as I. destruct ts as [|t ts];cbn [retap dot].
  - specialize (I []). destruct (advance xs p) as [|[g u] r];cbn [dot] in I; rewrite !Z.add_0_r in *.
    all: try (apply cadd;[apply cmul;[apply crefl|apply ofZ_c]|apply I]).
  - replace (w*fee o+gain xs p+(moved o w*value t+dot (advance xs p) ts))
      with (w*fee o+moved o w*value t+(gain xs p+dot (advance xs p) ts)) by ring.
    apply cadd;[|apply I].
    eapply ctrans with (y:=w*(fee o+factor o*value t)).
    + apply cmul;[apply crefl|]. eapply ctrans;[apply plus_c|].
      apply cadd;[apply ofZ_c|]. eapply ctrans;[apply mul_c|].
      apply cmul;[apply ofZ_c|apply crefl].
    + rewrite Z.mul_add_distr_l,Z.mul_assoc.
      apply cadd;[apply crefl|]. apply cmul;[eapply cdown;[exact WM|apply cmod,Wpos]|apply crefl].
Qed.

Definition postpone n tb h := Ev (n+offset h) (debt h) (retap tb (taps h)).
Definition later xs := map (postpone (BB25Prefix.shift xs) (table xs)).
Lemma later_ok xs p a b hs l : p<>[] -> congr W (a+gain xs p) b ->
  signals (advance xs p) b hs l -> signals p a (later xs hs) l.
Proof.
  intros ne E H. induction H as [|h [f z] hs l [L R] K IH];constructor;auto.
  unfold indicates,source,postpone in *. cbn [fst snd taps offset debt] in *.
  split;[rewrite top_shift in L by auto;lia|].
  eapply ctrans;[|exact R]. eapply ctrans;[apply cadd;[apply crefl|apply retap_ok]|].
  rewrite Z.add_assoc. apply cadd;[eapply cdown;eauto using WM|apply crefl].
Qed.

Record packet := Packet { ops:list move; events:list event }.
Definition applies d q b s := exists l c,
  signals q b (events s) l /\ congr W (b+gain (ops s) q) c /\
  segment d (coords q) b (coords (advance (ops s) q)) c l.
Definition good d p a s := forall q b,
  fits d q -> wider d 0 p q -> congr d a b -> applies d q b s.
Definition repeats d p s :=
  andb (testRange d 0 p (advance (ops s) p)) (Z.eqb (gain (ops s) p mod d) 0).
Definition join s t := Packet (joint (ops s) (ops t))
    (events s ++ later (ops s) (events t)).
Definition triple s := join s (join s s).

Lemma join_ok d p a s t :
  (d|W) -> good d p a s -> repeats d p s=true -> good d p a t -> good d p a (join s t).
Proof.
  intros D S R T q b F H C. unfold repeats in R. rewrite Bool.andb_true_iff,Z.eqb_eq in R.
  destruct R as [R K]. apply range_ok in R.
  destruct (S q b F H C) as (l & u & L & U & G).
  assert (A:wider d 0 p (advance (ops s) q)).
  { eapply wider_trans;[|exact R|apply adv_wider;[exact D|exact H]];lia. }
  assert (B:congr d a u).
  { eapply ctrans;[|exact (cdown D U)].
    replace a with (a+0) by ring. apply cadd;auto. eapply ctrans;[|eapply gain_wider;exact H].
    apply csym,ccheck. now rewrite Z.sub_0_r. }
  destruct (T _ _ (fits_adv F _) A B) as (r & v & M & V & J).
  exists (l++r),v. cbn [join ops events].
  split;[apply Forall2_app;[exact L|eapply later_ok;eauto using fits_ne]|].
  split.
  - eapply ctrans;[|exact V]. eapply ctrans;[apply cadd;[apply crefl|apply joint_gain]|].
    rewrite Z.add_assoc. solve_c.
  - rewrite joint_adv. exact (compose G J).
Qed.
Lemma triple_ok d p a s :
  (d|W) -> good d p a s -> repeats d p s=true -> good d p a (triple s).
Proof. intros;unfold triple;repeat apply join_ok;auto. Qed.

Definition oneVisit := Packet [Shift 2 8] [Ev 1 0 []].
Definition twoVisits := join oneVisit oneVisit.
Lemma unit_fit q : fits 1 q -> exists e w, q=[(e,w)] /\ congr W w (size e).
Proof.
  intro H. remember 1 as d. destruct H;[eauto|lia].
Qed.
Lemma one_ok p a : good 1 p a oneVisit.
Proof.
  intros q b F _ _. destruct (unit_fit F) as (e & w & -> & E).
  exists [(N.succ e,b)],(b+8*size e).
  split.
  - constructor;[|constructor]. split;cbn [fst snd offset debt source taps dot top].
    + lia.
    + change (congr M (b+0) b). rewrite Z.add_0_r. apply crefl.
  - split.
    + change (congr W (b+(w*8+0)) (b+8*size e)).
      rewrite Z.add_0_r, (Z.mul_comm w). solve_c.
    + change (segment 1 [e] b [(e+2)%N] (b+8*size e) [(N.succ e,b)]).
      replace (e+2)%N with (N.succ (N.succ e)) by lia. apply base_visit.
Qed.
Lemma two_ok p a : fits 1 p -> good 1 p a twoVisits.
Proof.
  intro F. apply join_ok;[apply Z.divide_1_l|apply one_ok| |apply one_ok].
  destruct (unit_fit F) as (e & w & -> & _).
  unfold repeats. cbn [oneVisit ops advance step testRange]. rewrite !Z.mod_1_r.
  rewrite Bool.andb_true_iff. split;[rewrite Bool.andb_true_iff;split;[apply N.leb_le;lia|reflexivity]|reflexivity].
Qed.
End BB25Join.

Module BB25Lift.
Import BB25Limb BB25Wide BB25Mod BB25Columns BB25Codec BB25Flow BB25Tracker BB25Signal BB25Prefix BB25Join.
Import ListNotations.
Local Open Scope Z_scope.
Set Implicit Arguments.

(* m represents the net change made so far by the new column.
   Its coefficients are independent of the actual input weight. *)
Record meter := Meter { dist:N; coefficient:balance; power:wide }.
Definition beginM := Meter 0 null (embed 1).
Definition incM m c := Meter (N.succ (dist m)) c (twiceW (power m)).
Definition payM m := earn (coefficient m) (twiceW (twiceW (power m))).
Definition getM m := spend (coefficient m) (twiceW (power m)).
Definition backM m := Meter (dist m) (getM m) (power m).
Definition meterOK d x v m k :=
  congr W (total (coefficient m)*v) k /\
  congr W (rep (power m)*v) (d*size (x+dist m)).
Definition finishM m := Shift (dist m) (total (coefficient m)).

Lemma meter0 d x v : congr W v (d*size x) -> meterOK d x v beginM 0.
Proof.
  intro V. unfold meterOK. cbn [beginM coefficient power dist].
  rewrite total0,Z.mul_0_l,N.add_0_r. split; [apply crefl|].
  eapply ctrans;[apply cmul;[apply embed_c|apply crefl]|]. now rewrite Z.mul_1_l.
Qed.
Lemma inc_power d x v m k : meterOK d x v m k ->
  congr W (rep (twiceW (power m))*v) (d*size (x+N.succ (dist m))).
Proof.
  intros [_ H]. rewrite N.add_succ_r,size_s.
  eapply ctrans;[apply cmul;[apply add_c|apply crefl]|].
  rewrite Z.mul_add_distr_r. replace (d*(2*size (x+dist m)))
    with (d*size (x+dist m)+d*size (x+dist m)) by ring. solve_c.
Qed.
Lemma meter_stop d x v m k : meterOK d x v m k -> meterOK d x v (incM m (coefficient m)) k.
Proof. intro h. split;[apply h|eapply inc_power;eauto]. Qed.
Lemma meter_push d x v m k : meterOK d x v m k ->
  meterOK d x v (incM m (payM m)) (k+4*d*size (x+dist m)).
Proof.
  intros H;split;[|eapply inc_power;eauto].
  cbn [incM coefficient].
  destruct H as [U V].
  eapply ctrans;[apply cmul;[apply earn_ok;[apply crefl|apply twiceW_ok,twiceW_ok,crefl]|apply crefl]|].
  rewrite Z.mul_add_distr_r,<-!Z.mul_assoc.
  apply cadd;[exact U|]. replace (4*(d*size (x+dist m))) with (2*(2*(d*size (x+dist m)))) by ring. solve_c.
Qed.
Lemma meter_pull d x v m k : meterOK d x v m k ->
  meterOK d x v (backM m) (k-2*d*size (x+dist m)).
Proof.
  intros [U V];split;[|exact V].
  eapply ctrans;[apply cmul;[apply spend_ok;[apply crefl|apply twiceW_ok,crefl]|apply crefl]|].
  rewrite Z.mul_sub_distr_r,<-!Z.mul_assoc. solve_c.
Qed.

Definition fire m w ws a h r :=
  choose r (plus (accum ws (taps h) a) (mul (view (coefficient m)) w))
           (mul (narrow (power m)) w).
Definition forward m c n h := Ev (dist m) n (view c::taps h).

Lemma forward_ok q b h e z x v m k n j :
  indicates q b h (e,z) -> congr W (total (coefficient m)*v) k ->
  (j+n=x+dist m)%N ->
  indicates ((x,v)::q) b (forward m (coefficient m) n h) (j,z+k).
Proof.
  intros [_ C] H E;split;[exact E|]. unfold source in *. cbn [fst snd top taps dot forward] in *.
  rewrite Z.add_comm with (n:=v*_), Z.add_assoc.
  apply cadd;[exact C|]. rewrite Z.mul_comm. eapply ctrans; [|eapply cdown;[exact WM|exact H]].
  apply cmul;[apply view_ok|apply crefl].
Qed.

Definition predicts d z f y :=
  match y with
  | stop => sees d z f 1
  | push => sees d z f 0
  | pull => sees d z f 2
  | bad => True
  end.
Lemma fire_ok d p a w q b x v g h e z m k r :
  modOK r d -> wider (3*d) g p q -> congr (3*d) a b -> congr (3*d) w v ->
  indicates q b h (e,z) -> meterOK d x v m k ->
  predicts d (z+k) (x+dist m)
    (fire m (ofZ w) (weights p) (ofZ a) h r).
Proof.
  intros R G A V [_ E] [H K]. pose proof R as (_ & _ & _ & _ & D & _).
  assert (D':(3*d|W)) by (eapply Z.divide_trans;[exact D|exact WM]).
  assert (L:congr (3*d) (value (ofZ w)) v)
    by (eapply ctrans;[eapply cdown;[exact D|apply ofZ_c]|exact V]).
  unfold fire,predicts. apply choose_ok;[auto| |].
  - eapply ctrans;[eapply cdown;[exact D|apply plus_c]|]. apply cadd.
    + eapply ctrans;[eapply cdown;[exact D|apply accum_ok]|].
      eapply ctrans;[|exact (cdown D E)]. unfold source.
      apply cadd;[eapply ctrans;[eapply cdown;[exact D|apply ofZ_c]|exact A]|].
      eapply dot_wider;eauto.
    + eapply ctrans;[eapply cdown;[exact D|apply mul_c]|].
      eapply ctrans;[|exact (cdown D' H)]. apply cmul;[eapply cdown;[exact D|apply view_ok]|exact L].
  - eapply ctrans;[eapply cdown;[exact D|apply mul_c]|].
    eapply ctrans;[|exact (cdown D' K)]. apply cmul;[eapply cdown;[exact D|apply narrow_c]|exact L].
Qed.

Fixpoint pump (hs:list event) (r:mask) (edge f:N) (w:lo) ws a m out :=
  match hs with
  | []=>Some (m,out)
  | h::hs=>
    let y:=(f+dist m)%N in
    let upper:=(edge+offset h)%N in
    if (y+debt h<=?upper)%N then
      match fire m w ws a h r with
      | stop=>pump hs r edge f w ws a (incM m (coefficient m)) out
      | push=>pump hs r edge f w ws a (incM m (payM m))
              (forward m (coefficient m) 0 h::out)
      | pull=>if andb (0<?y)%N (y+debt h<?upper)%N then
               pump hs r edge f w ws a (backM m) (forward m (getM m) 1 h::out)
             else None
      | bad=>None
      end
    else None
  end.

Lemma pump_ok d p a f w q b x v l hs r :
  modOK r d -> p<>[] -> (f<=x)%N -> wider (3*d) (x-f)%N p q ->
  congr (3*d) a b -> congr (3*d) w v -> signals q b hs l ->
  forall m k out t fin,
  meterOK d x v m k ->
  pump hs r (top p) f (ofZ w) (weights p) (ofZ a) m out=Some (t,fin) ->
  exists u es j, fin=rev_append es out /\
    signals ((x,v)::q) b es u /\ meterOK d x v t j /\
    column d l (x+dist m) k u (x+dist t) j.
Proof.
  intros R P X G A V S. pose proof (@wider_top _ _ _ _ P G) as L.
  induction S as [|h [e z] hs l H _ IH];intros m k out t fin M E;cbn [pump] in E.
  - injection E as <- <-. exists [],[],k; split;[reflexivity|]. split;[constructor|].
    split;[exact M|constructor].
  - pose proof (@fire_ok d p a w q b x v _ h e z m k r R G A V H M) as C.
    pose proof H as [J _]. cbn [fst] in J.
    destruct (f+dist m+debt h<=?_)%N eqn:Y;[apply N.leb_le in Y|discriminate].
    destruct (fire _ _ _ _ _ _);[| | |discriminate];cbn [predicts] in C.
    + destruct (IH _ _ _ _ _ (meter_stop M) E) as (u & es & j & F & O & T & D).
      exists u,es,j. split;auto. split;auto. split;auto.
      apply hit;[lia|exact C|]. cbn [incM dist] in D. now rewrite N.add_succ_r in D.
    + destruct (IH _ _ _ _ _ (meter_push M) E) as (u & es & j & F & O & T & D).
      exists (((x+dist m)%N,z+k)::u),(forward m (coefficient m) 0 h::es),j.
      split;[exact F|]. split.
      * constructor;[eapply forward_ok;[exact H|exact (proj1 M)|lia]|exact O].
      * split;auto. apply through;[lia|exact C|]. cbn [incM dist] in D. now rewrite N.add_succ_r in D.
    + destruct (andb _ _) eqn:U;[|discriminate].
      apply Bool.andb_true_iff in U as [Z Q]. apply N.ltb_lt in Z,Q.
      destruct (IH _ _ _ _ _ (meter_pull M) E) as (u & es & j & F & O & T & D).
      set (i:=N.pred (x+dist m)).
      exists ((i,z+k-2*d*size (x+dist m))::u),(forward m (getM m) 1 h::es),j.
      split;[exact F|]. split.
      * constructor;[|exact O]. replace (z+k-2*d*size (x+dist m)) with
          (z+(k-2*d*size (x+dist m))) by ring.
        exact (@forward_ok q b h e z x v (backM m) _ 1 i H (proj1 (meter_pull M))
          ltac:(cbn [dist backM];unfold i;lia)).
      * split;auto. cbn [backM dist] in D. assert (I:(x+dist m=N.succ i)%N) by (unfold i;lia).
        rewrite I in C,D |- *. apply take;auto;lia.
Qed.

Definition lift d p a f w s :=
  let r:=mkMask d in
  if andb (checkMask r d) (repeats d p s) then
    let t:=triple s in
    option_map (fun '(m,es)=>Packet (finishM m::ops t) (rev_append es []))
      (pump (events t) r (top p) f (ofZ w) (weights p) (ofZ a) beginM [])
  else None.

Lemma unfit d x v q : fits (3*d) ((x,v)::q) -> fits d q /\ congr W v (d*size x).
Proof. intro F. remember (3*d) as z. remember ((x,v)::q) as r. destruct F;[lia|]. injection Heqr as <- <- <-. assert (d0=d) by lia. now subst. Qed.
Lemma lift_ok d p a f w s t :
  p<>[] -> good d p a s -> lift d p a f w s=Some t ->
  good (3*d) ((f,w)::p) a t.
Proof.
  intros P S E. unfold lift in E.
  destruct (andb _ _) eqn:H;[|discriminate].
  apply Bool.andb_true_iff in H as [R O]. apply mask_ok in R.
  destruct (pump _ _ _ _ _ _ _ _ _) as [[m fin]|] eqn:U;[|discriminate].
  injection E as <-.
  intros [|[x v] q] b F G A;[inversion F|].
  cbn [wider] in G. destruct G as (L & V & G).
  destruct (@unfit _ _ _ _ F) as [Q B].
  pose proof R as (_ & _ & _ & _ & D & _).
  assert (D':(d|3*d)) by (exists 3;ring).
  pose proof (@triple_ok d p a s (Z.divide_trans _ _ _ D' (Z.divide_trans _ _ _ D WM)) S O) as J.
  destruct (J _ _ Q (wider_small p D' _ (N.le_0_l _) G) (cdown D' A)) as (l & c & K & T & Y).
  destruct (@pump_ok d p a f w q b x v l _ _ R P ltac:(lia) G A V K
    _ _ _ _ _ (@meter0 d x v B) U) as (u & es & j & -> & I & M & Z).
  exists u,(c+j). cbn [events ops].
  rewrite !rev_append_rev, !app_nil_r,rev_involutive. split;[exact I|]. split.
  - cbn [gain finishM fee]. rewrite (Z.add_comm (v*_)),Z.add_assoc.
    apply cadd;[exact T|]. rewrite Z.mul_comm. apply M.
  - cbn [beginM dist] in Z. rewrite N.add_0_r in Z. exact (deepen Y Z).
Qed.
End BB25Lift.

Module BB25Run.
Import BB25Visits BB25Limb BB25Wide BB25Mod BB25Columns BB25Codec BB25Flow BB25Tracker BB25Signal BB25Prefix BB25Join BB25Lift.
Import ListNotations.
Local Open Scope Z_scope.
Set Implicit Arguments.

Record state := St { pre:places; tail:list slot; score:Z }.
Definition valid d y :=
  fits d (pre y) /\ tracks d (tail y) /\
  exists z, congr W (score y) z /\ starts (coords (pre y)) (locs (tail y)) z.

Definition execute d p a s y :=
  let q:=pre y in let b:=score y in
  if andb (testRange d 0 p q) (Z.eqb ((a-b) mod d) 0) then
    match tail y with
    | []=>None
    | _=>option_map (fun '(ts,v)=>St (advance (ops s) q) ts (b+gain (ops s) q+total v))
       (replay (events s) (top q) (weights q) (ofZ b) (tail y) null)
    end
  else None.

Lemma score_shift hs p a b l :
  signals p a hs l -> congr W b a -> signals p b hs l.
Proof.
  intros H D. induction H as [|h [e z] hs l [E G] _ I];constructor;auto.
  split;auto. eapply ctrans;[|exact G]. apply cadd; [exact (cdown WM D)|apply crefl].
Qed.

Lemma execute_ok d p a s y t :
  (d|W) -> good d p a s -> valid d y -> execute d p a s y=Some t -> valid d t.
Proof.
  intros D S (F & T & b & B & R) E. unfold execute in E.
  destruct (andb _ _) eqn:X;[|discriminate].
  rewrite Bool.andb_true_iff,Z.eqb_eq in X. destruct X as [H A].
  destruct (S _ _ F (range_ok _ _ _ _ H) (ctrans (ccheck _ _ _ A) (cdown D B)))
    as (l & c & L & C & J).
  assert (N:locs (tail y)<>[]) by (destruct (tail y);discriminate).
  destruct (tail y) as [|u r] eqn:P;[discriminate|].
  destruct (replay _ _ _ _ _ _) as [[ts v]|] eqn:U;[|discriminate].
  injection E as <-. apply score_shift with (b:=score y) in L;auto.
  destruct (@replay_ok _ _ _ _ L d _ null 0 _ _ T ltac:(rewrite total0;apply crefl) U)
    as (T' & w & G & K).
  split;[now apply fits_adv|]. split;[exact T'|]. exists (c+w). split.
  - apply cadd;[eapply ctrans;[|exact C];solve_c|auto].
  - apply (J _ _ _ _ N (Z.divide_0_r d) G). now rewrite Z.add_0_r.
Qed.

Fixpoint many n d p a s y :=
  match n with
  | O=>Some y
  | S k=>match execute d p a s y with
    | Some t=>many k d p a s t | None=>None end
  end.
Lemma many_ok n d p a s : (d|W) -> good d p a s ->
  forall y t, valid d y -> many n d p a s y=Some t -> valid d t.
Proof.
  intros D S. induction n;intros y t V E;cbn [many] in E;[now injection E as <-|].
  destruct (execute _ _ _ _ _) eqn:J;[|discriminate].
  eapply IHn;[eapply execute_ok;eauto|exact E].
Qed.

Definition deepenState p a u ts :=
  St ((loc u,rep (wt u))::p) ts a.
Definition rise d t :=
  match pre t with
  | []=>None
  | (x,v)::q=>
    let m:=mkMask d in
    let z:=Slot x (embed v) (if checkMask m d then Some m else None) in
    Some (St q (z::tail t) (score t))
  end.
Lemma rise_ok d y t : valid (3*d) y -> rise d y=Some t -> valid d t.
Proof.
  intros (F & T & z & B & R) E. unfold rise in E.
  destruct (pre y) as [|[x v] q];[discriminate|]. injection E as <-.
  destruct (@unfit d x v q F) as [Q V]. split;[auto|]. split.
  - split;[|exact T]. unfold slotOK;cbn [tail wt test loc].
    split; [eapply ctrans;[apply embed_c|exact V]|].
    destruct (checkMask _ _) eqn:K;auto. now apply mask_ok.
  - exists z;split;auto.
Qed.

Fixpoint jump depth d (n:N) s y :=
  let p:=pre y in let a:=score y in
  if Z.eqb (W mod d) 0 then
  match depth,tail y with
  | S k,u::ts =>
    if (3<=?n)%N then
      match lift d p a (loc u) (rep (wt u)) s with
      | Some l=>match jump k (3*d) (n/3)%N l (deepenState p a u ts) with
        | Some t=>match rise d t with
          | Some z=>many (N.to_nat (n mod 3)) d p a s z
          | None=>None end
        | None=>None end
      | None=>None end
    else many (N.to_nat n) d p a s y
  | _,_=>many (N.to_nat n) d p a s y
  end else None.

Lemma divides m n : Z.eqb (n mod m) 0=true -> (m|n).
Proof.
  rewrite Z.eqb_eq. intro h. replace n with (n-0) by ring.
  apply cdiv,ccheck. now rewrite Z.sub_0_r.
Qed.
Lemma jump_ok depth : forall d n s y t,
  good d (pre y) (score y) s -> valid d y -> jump depth d n s y=Some t -> valid d t.
Proof.
  induction depth as [|k IH];intros d n s y t H V E;cbn [jump] in E;
    destruct (Z.eqb _ _) eqn:D;try discriminate;apply divides in D.
  - eapply many_ok;eauto.
  - destruct (tail y) as [|u ts] eqn:C;[eapply many_ok;eauto|].
    destruct (3<=?n)%N;[|eapply many_ok;eauto].
    destruct (lift _ _ _ _ _ _) as [l|] eqn:L;[|discriminate].
    destruct (jump _ _ _ _ _) as [b|] eqn:J;[|discriminate].
    destruct (rise _ _) as [r|] eqn:A;[|discriminate].
    eapply many_ok;[exact D|exact H| |exact E].
    eapply rise_ok;[|exact A].
    destruct V as (F & T & z & G & R). rewrite C in T,R.
    destruct T as [[K _] T].
    eapply IH;[| |exact J].
    + exact (@lift_ok d _ _ _ _ _ _ (fits_ne F) H L).
    + split;[constructor;auto|]. split; [exact T|]. exists z;split;auto.
Qed.

Definition initState (xs:bank) :=
  let '(e,fs,a):=initial_weight xs in
  St [(e,small e W)] (prepare 1 fs) a.

Lemma init_ok xs : reached xs -> valid 1 (initState xs).
Proof.
  intro R. unfold initState. destruct (initial_weight xs) as [[e fs] a] eqn:E.
  pose proof (initial_weight_ok E R) as C.
  pose proof (prepare_ok 1 fs) as [T V].
  split;[apply root;apply csym,small_ok,Wpos|]. split;[exact T|].
  exists a. split;[apply crefl|]. cbn [tail]. rewrite V. exact C.
Qed.

Definition readState y :=
  let fs:=locs (tail y) in
  if Z.eqb (W mod scale fs) 0 then Some (recover (top (pre y)) fs (score y))
  else None.
Lemma read_ok y xs : valid 1 y -> readState y=Some xs -> reached xs.
Proof.
  intros (F & T & z & B & R) E.
  destruct (unit_fit F) as (e & w & H & _).
  unfold readState in E. destruct (Z.eqb _ _) eqn:D;[|discriminate].
  injection E as <-. rewrite H in R |- *. apply recover_ok.
  change (at_cut e (locs (tail y)) z) in R. destruct R as (t & c & r).
  exists t;split;[|exact r]. eapply enc_shift;[exact c|].
  apply csub;[eapply cdown;[apply divides;exact D|exact B]|apply crefl].
Qed.

Definition interval depth (n:N) xs :=
  let y:=initState xs in
  match jump depth 1 (n/2) twoVisits y with
  | None=>None
  | Some z=>
    if N.odd n then
      match execute 1 (pre z) (score z) oneVisit z with
      | None=>None | Some t=>readState t end
    else readState z
  end.
Lemma interval_ok depth n xs ys : reached xs -> interval depth n xs=Some ys -> reached ys.
Proof.
  intros H E. unfold interval in E.
  destruct (jump _ _ _ _ _) as [z|] eqn:J;[|discriminate].
  pose proof (init_ok H) as V.
  pose proof (@jump_ok _ _ _ _ _ _ (@two_ok _ _ (proj1 V)) V J) as R.
  destruct (N.odd n);[|eapply read_ok;eauto].
  destruct (execute _ _ _ _ _) eqn:X;[|discriminate].
  eapply read_ok;[|exact E]. eapply execute_ok;[apply Z.divide_1_l|apply one_ok|exact R|exact X].
Qed.
End BB25Run.

(* The only input data are execution budgets: the number of local
   transitions at a wall, then the number of ordinary visits. *)
Import Individual25 Helper BB25Stack BB25Visits BB25Run.
Import ListNotations.
Local Open Scope N_scope.

Fixpoint check (depth final:nat) (ns:list (nat*N)) (initial:option bank) :=
  match initial with
  | None => false
  | Some xs =>
    match ns with
    | [] => last_visit final xs
    | (k,n)::l =>
      match wall k xs with
      | None => false
      | Some ys => check depth final l (interval depth n ys)
      end
    end
  end.

Lemma check_ok depth final ns : forall xs,
  reached xs -> check depth final ns (Some xs)=true -> halts tm c0.
Proof.
  induction ns as [|[k n] ns IH];intros xs H E;cbn [check] in E.
  - eapply last_ok;eauto.
  - destruct (wall _ _) eqn:W;[|discriminate].
    destruct (interval _ _ _) eqn:S;[|destruct ns;discriminate].
    eapply IH;[eapply interval_ok;[eapply wall_ok;eauto|exact S]|exact E].
Qed.

Definition decide fuel depth final ns :=
  check depth final ns (option_map (firstn 360) (project true (initial fuel))).
Lemma decide_ok fuel depth final ns : decide fuel depth final ns=true -> halts tm c0.
Proof.
  unfold decide. destruct (option_map _ _) eqn:B;[|destruct ns;discriminate].
  intro H. eapply check_ok;[eapply boot_n_ok;exact B|exact H].
Qed.

Definition schedule : list (nat*N) :=
  [ (213%nat,57); (249%nat,13); (527%nat,11); (270%nat,11); (376%nat,57);
    (286%nat,67); (329%nat,111); (284%nat,19); (378%nat,141); (279%nat,431);
    (407%nat,301); (420%nat,45); (406%nat,49); (402%nat,671); (1498%nat,17);
    (451%nat,323); (565%nat,359); (452%nat,1005); (437%nat,181); (425%nat,279);
    (328%nat,1085); (395%nat,2995); (546%nat,513); (502%nat,263); (477%nat,4055);
    (815%nat,3913); (524%nat,315); (557%nat,5797); (584%nat,14675); (649%nat,5495);
    (479%nat,3155); (546%nat,6057); (583%nat,16585); (548%nat,16845); (633%nat,18601);
    (602%nat,647); (699%nat,8985); (543%nat,7861); (653%nat,2505); (545%nat,5017);
    (641%nat,8823); (683%nat,89611); (676%nat,36599); (613%nat,46833); (831%nat,178907);
    (691%nat,67895); (767%nat,8275); (758%nat,42579); (743%nat,107755); (703%nat,245261);
    (808%nat,66143); (822%nat,315899); (675%nat,103443); (1630%nat,31459); (822%nat,455585);
    (715%nat,463377); (805%nat,428429); (874%nat,913399); (1012%nat,136403); (837%nat,1086191);
    (821%nat,452601); (776%nat,92719); (827%nat,1143015); (828%nat,5874145); (1027%nat,2401281);
    (823%nat,6774871); (903%nat,1745993); (1018%nat,2931867); (1000%nat,42205315); (1144%nat,68071743);
    (2344%nat,27265219); (1156%nat,17613669); (1003%nat,3992767); (1107%nat,3938027); (1321%nat,17343611);
    (979%nat,43199567); (1936%nat,29450723); (1255%nat,15720669); (1631%nat,49101079); (1196%nat,6721641);
    (1187%nat,43771675); (1133%nat,154404003); (1494%nat,282164057); (1221%nat,3189282263); (1530%nat,1002256277);
    (1513%nat,237369671); (1310%nat,44062579); (1433%nat,2400392639); (1352%nat,5780772911); (1387%nat,30931263443);
    (1728%nat,1267838565); (1471%nat,40041681325); (1397%nat,17174798021); (1677%nat,27335560461); (1464%nat,32140475359) ].

Local Transparent BB25Stack.p2.
Theorem halt : halts tm c0.
Proof.
  apply (decide_ok (N.to_nat 36483) 17 842 schedule).
  native_check_eq.
Qed.

End TM1.
