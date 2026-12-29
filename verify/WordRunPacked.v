(** The finite part is evaluated on the repository's 54-bit limbs. The
    interpretation below relates each successful step to the Z rules. *)
From BusyCoq Require Import Individual62 WordRunBase WordRunCursor WordRunWriter.
From BusyCoq Require BigUint WordRunW.
From Coq Require Import ZArith Lia List Bool.
From Coq Require Uint63.
Import ListNotations WordRunW (tm, G, machine_rules).
Local Close Scope sym_scope.
Local Open Scope Z_scope.

Module Packed.
Module B := BigUint.
Local Notation num := B.BigUint.
Local Notation z := B.toZ.
Local Notation b := B.ofZ.
Local Notation plus := B.add.
Local Notation minus := B.sub.
Local Notation le := B.leb.
Local Notation lt := B.ltb.
Definition eq a c := le a c && le c a.
Definition one := b 1.
Definition two := b 2.
Definition three := b 3.
Definition i1 := Uint63.of_Z 1.
Definition i2 := Uint63.of_Z 2.
Definition i3 := Uint63.of_Z 3.
Definition twice a := B.mulc a i2.
Definition thrice a := B.mulc a i3.
Definition half a := fst (B.divmodc a i2).
Definition odd a :=
  match a with
  | B.BigUintNil => false
  | B.BigUintCons w _ => Uint63.eqb (Uint63.land w i1) i1
  end.
Lemma le_z x y : le x y = (z x <=? z y).
Proof. destruct (B.leb_spec x y), (Z.leb_spec (z x) (z y));try lia;reflexivity. Qed.
Lemma lt_z x y : lt x y = (z x <? z y).
Proof. destruct (B.ltb_spec x y), (Z.ltb_spec (z x) (z y));try lia;reflexivity. Qed.
Lemma eq_z x y : eq x y = (z x =? z y).
Proof.
  unfold eq. rewrite !le_z. destruct (Z.leb_spec (z x) (z y)), (Z.leb_spec (z y) (z x)),
    (Z.eqb_spec (z x) (z y));try lia;reflexivity.
Qed.
Lemma one_z : z one=1. Proof. reflexivity. Qed.
Lemma two_z : z two=2. Proof. reflexivity. Qed.
Lemma three_z : z three=3. Proof. reflexivity. Qed.
Lemma twice_z x : z (twice x)=2*z x.
Proof. unfold twice. rewrite B.mulc_spec by reflexivity. change (Uint63.to_Z i2) with 2. lia. Qed.
Lemma thrice_z x : z (thrice x)=3*z x.
Proof. unfold thrice. rewrite B.mulc_spec by reflexivity. change (Uint63.to_Z i3) with 3. lia. Qed.
Lemma half_z x : z (half x)=z x/2.
Proof.
  unfold half. pose proof (B.divmodc_spec x i2 eq_refl eq_refl) as T.
  destruct (B.divmodc x i2). exact (proj1 T).
Qed.
Lemma odd_z x : odd x=Z.odd (z x).
Proof.
  destruct x as [|a x]; [reflexivity|]. cbn [odd B.toZ]. rewrite B.mask_spec.
  destruct (Uint63.eqbP (Uint63.land a i1) i1) as [H|H];rewrite B.mask1_spec in H;
    change (Uint63.to_Z i1) with 1 in H;
    pose proof (Zmod_odd (Uint63.to_Z a mod 2^54+z x*2^54)) as V;
    destruct (Z.odd _);try reflexivity;lia.
Qed.
Record level := Level { h:Z; p:num; q:num; c:num; d:num }.
Definition levelZ l := Build_lv (h l) (z (p l)) (z (q l)) (z (c l)) (z (d l)).
Definition next l := Level (h l+1) (c l) (p l) (d l) (plus (plus (d l) (c l)) two).
Lemma next_z l : levelZ (next l)=adv (levelZ l).
Proof. unfold levelZ,next,adv. cbn [h p q c d h_ p_ q_ c_ d_]. rewrite !B.add_spec, two_z. easy. Qed.

Ltac packed_z :=
  repeat first [rewrite le_z | rewrite lt_z | rewrite eq_z | rewrite odd_z
               |rewrite half_z | rewrite twice_z | rewrite thrice_z
               |rewrite B.add_spec | rewrite B.sub_spec | rewrite B.succ_spec
               |rewrite B.max_spec | rewrite next_z | rewrite one_z | rewrite two_z | rewrite three_z].

Record seed := Seed { sl:level; sx:num; sf:list num; sr:list num; total:num }.
Definition seedZ s := Build_ex (levelZ (sl s)) (z (sx s)) (map z (sf s)) (map z (sr s)) (z (total s)).
Definition take (f r:list num) :=
  match f with
  | a::u => Some (a,u,r)
  | [] => match rev' r with a::u => Some (a,u,[]) | [] => None end
  end.
Lemma take_z f r :
  qpop (map z f) (map z r) =
    match take f r with Some (a,u,v) => Some (z a,map z u,map z v) | None => None end.
Proof.
  unfold qpop,take. destruct f;[|reflexivity]. cbn [map]. unfold rev'.
  rewrite <-!rev_alt, <-map_rev. destruct (rev r);reflexivity.
Qed.

(* Before the cut we need only R, D, Z and the first comparison case. *)
Definition seed_step s :=
  let '(Seed l x f r t):=s in
  if le (plus (p l) two) x then
    let a:=minus (plus t x) one in
    Some (Seed (next l) (minus x (B.succ (p l))) f (a::r) (plus t a))
  else if negb (2<=?h l) then None
  else if le two x && le x (p l) then
    let a:=minus (plus (plus (thrice t) (p l)) x) three in
    let v:=plus (plus (plus (plus a t) x) (q l)) two in
    Some (Seed l (plus x two) f (v::a::r) (plus (plus t a) v))
  else match take f r with
  | None => None
  | Some (a,u,v) =>
    if negb (le a t) then None else
    let t':=minus t a in
    if eq x (B.succ (p l)) then
      let j:=plus t (d l) in let k:=plus (plus (plus (twice t) (d l)) (p l)) two in
      Some (Seed (next l) (plus a two) u (k::j::v) (plus (plus t' j) k))
    else if eq x one && le (plus a two) (p l) then
      let j:=minus (plus (plus (thrice t') (p l)) a) two in
      let k:=plus (plus (plus (plus j t') a) (q l)) three in
      Some (Seed l two (B.succ a::u) (k::j::v) (plus (plus (B.succ t) j) k))
    else None
  end.

Lemma seed_step_ok s t : seed_step s=Some t -> xstep (seedZ s)=Some (seedZ t).
Proof.
  destruct s as [l x f r m]. unfold seed_step,xstep,seedZ.
  cbn [sl sx sf sr total el ex_ fr bk su]. cbv zeta.
  change (h_ (levelZ l)) with (h l).
  change (p_ (levelZ l)) with (z (p l)). change (q_ (levelZ l)) with (z (q l)).
  change (d_ (levelZ l)) with (z (d l)).
  pose proof (B.toZ_ge0 (p l)). pose proof (B.toZ_ge0 m).
  packed_z.
  destruct (Z.leb_spec (z (p l)+2) (z x)).
  { intro K. apply Some_inj in K;subst t. cbn [sl sx sf sr total map]. packed_z.
    rewrite !Z.max_r by lia. replace (z x-(z (p l)+1)) with (z x-z (p l)-1) by lia. easy. }
  destruct (negb (2<=?h l));[discriminate|].
  destruct ((2<=?z x)&&(z x<=?z (p l))) eqn:L.
  { apply andb_prop in L as [A D]. apply Z.leb_le in A,D.
    intro K. apply Some_inj in K;subst t. cbn [sl sx sf sr total map]. packed_z.
    rewrite !Z.max_r by lia. easy. }
  rewrite take_z. destruct (take f r) as [[[a u] v]|];[|discriminate].
  packed_z. destruct (Z.leb_spec (z a) (z m));cbn [negb];[|discriminate].
  destruct (z x=?z (p l)+1).
  { intro K. apply Some_inj in K; subst t. cbn [sl sx sf sr total map]. packed_z.
    rewrite !Z.max_r by lia. easy. }
  destruct (z x=?1);cbn [andb];[|discriminate].
  destruct (Z.leb_spec (z a+2) (z (p l)));[|discriminate].
  intro K. apply Some_inj in K;subst t. cbn [sl sx sf sr total map]. packed_z.
  pose proof (B.toZ_ge0 a). rewrite !Z.max_r by lia. easy.
Qed.

Fixpoint seed_run fuel cut s :=
  if cut<=?h (sl s) then Some s else
  match fuel with
  | O => None
  | S n => match seed_step s with Some t => seed_run n cut t | None => None end
  end.
Lemma seed_ok fuel cut : forall s t, ex_ok tm G (seedZ s) ->
  seed_run fuel cut s=Some t -> ex_ok tm G (seedZ t).
Proof.
  induction fuel as [|fuel IH]; intros s t H;cbn [seed_run];destruct (cut<=?h (sl s)).
  1,3:intro K;apply Some_inj in K;subst;assumption.
  - discriminate.
  - destruct (seed_step s) eqn:X;[|discriminate]. eapply IH.
    eapply xstep_ok; [exact machine_rules|exact H|exact (seed_step_ok _ _ X)].
Qed.

(* Once E is large, counting limbs is enough to justify [bnd]. *)
Fixpoint few (n:nat) (a:num) :=
  match a with
  | B.BigUintNil => true
  | B.BigUintCons _ u => match n with O => false | S m => few m u end
  end.
Lemma few_limbs n : forall a, few n a=true -> z a < 2^(54*Z.of_nat n).
Proof.
  induction n as [|n I];intros [|w a] T;try discriminate.
  1,2:change (z B.BigUintNil) with 0;apply Z.pow_pos_nonneg;lia.
  cbn [B.toZ]. rewrite B.mask_spec. pose proof (Z.mod_pos_bound (Uint63.to_Z w) (2^54) ltac:(reflexivity)).
  pose proof (I a T). rewrite Nat2Z.inj_succ.
  replace (54*Z.succ (Z.of_nat n)) with (54*Z.of_nat n+54) by lia.
  rewrite Z.pow_add_r by lia. lia.
Qed.
Lemma few_log n a : few n a=true -> Z.log2 (z a) <= 54*Z.of_nat n.
Proof.
  intro T. pose proof (few_limbs _ _ T) as L. pose proof (B.toZ_ge0 a).
  destruct (Z.eq_dec (z a) 0) as [->|P];[change (Z.log2 0) with 0;lia|].
  apply Z.log2_lt_pow2 in L;lia.
Qed.
Definition bound a E :=
  if le (b 65536) E then few 320 a else bnd (B.toZ' a) (B.toZ' E).
Lemma bound_ok a E : bound a E=true -> bnd (z a) (z E)=true.
Proof.
  unfold bound. rewrite le_z,B.ofZ_spec by lia. rewrite !B.toZ'_spec.
  destruct (Z.leb_spec 65536 (z E));[|easy].
  intro T. pose proof (few_log _ _ T) as L.
  change (Z.of_nat 320) with 320 in L. apply Z.ltb_lt. lia.
Qed.

Inductive symbol := Single (g:Z) (r:bool) | Pairs (r:bool) (n:num).
Definition letterZ x := match x with Single g r => L1 g r | Pairs r n => LP r (z n) end.
Record writer := Put { l:level; x:num; queue:list num; exp:num; parity:bool; log:list symbol }.
Definition writerZ s := Build_wst (levelZ (l s)) (z (x s)) (map z (queue s))
                         (z (exp s)) (parity s) (map letterZ (log s)).
Definition middle p c a :=
  (le (plus p two) a && lt a (twice p)) ||
  (le (plus (twice p) three) a && lt a (plus p c)).
Definition high d a := le (B.succ d) a && le (plus a three) (twice d).
Lemma middle_z p c a : middle p c a =
    (((z p+2<=?z a)&&(z a<?2*z p))||((2*z p+3<=?z a)&&(z a<?z p+z c))).
Proof. unfold middle. packed_z. easy. Qed.
Lemma high_z d a : high d a = ((z d+1<=?z a)&&(z a+3<=?2*z d)).
Proof. unfold high. packed_z. easy. Qed.

Definition emit s :=
  let '(Put l x V en sp log0):=s in
  let p:=p l in let q:=q l in let c:=c l in let d:=d l in
  if negb (2<=?h l) then None else
  if le (plus p two) x then
    if bound (B.max x d) en then
      let r:=negb (odd x) in
      Some (Put (next l) (minus x (B.succ p)) V (B.succ en) r (Single 1 (xorb sp r)::log0))
    else None
  else if le two x && le x p then
    if bound d en then
      let m:=half (minus p x) in let n:=B.succ m in
      let ra:=xorb sp (negb (xorb (odd p) (odd x))) in
      let r:=negb (xorb (odd p) (odd q)) in
      let log0':=if Bool.eqb ra r then Pairs r n::log0 else Pairs r m::Single 1 r::Single 2 ra::log0 in
      Some (Put l (plus x (twice n)) V (plus en (thrice n)) (xorb (odd x) (odd q)) log0')
    else None
  else match V with
  | [] => None
  | a::u =>
    if negb (bound (B.max x (B.max a d)) en) then None else
    if eq x (B.succ p) then
      Some (Put (next l) (plus a two) u (plus en two) (xorb (odd a) (odd p))
            (Single 1 (xorb (odd d) (odd p))::Single 1 (xorb sp (odd d))::log0))
    else if negb (eq x one) then None else
    if le (plus a two) p then
      Some (Put l two (B.succ a::u) (plus en three) (odd q)
            (Single 1 (negb (xorb (odd p) (odd q)))::Single 2 (xorb sp (odd p))::log0))
    else if middle p c a then
      let r:=xorb (odd c) (odd p) in
      Some (Put l two (B.succ a::u) (plus en three) r (Single 2 (negb r)::Single 1 sp::log0))
    else if high d a then
      Some (Put l (b 4) (B.succ a::u) (plus en (b 6)) (odd q)
        (Single 1 (negb (xorb (odd p) (odd q)))::Single 3 true::
         Single 1 (negb (odd p))::Single 1 sp::log0))
    else None
  end.

Ltac finish_emit :=
  let K:=fresh in intro K; apply Some_inj in K;subst;
  cbn [writerZ l x queue exp parity log map letterZ]; packed_z;
  rewrite ?B.ofZ_spec by lia;
  rewrite ?Z.odd_add,?Z.odd_sub,?Z.odd_opp,?Z.odd_mul;
  repeat rewrite Z.odd_add;
  repeat rewrite Z.odd_sub;
  repeat rewrite Z.odd_mul;
  try (change (Z.odd 0) with false; rewrite !xorb_false_r);
  repeat match goal with |- context [Z.odd (z ?a)] => destruct (Z.odd (z a)) end;reflexivity.

Lemma emit_ok s t : emit s=Some t -> wstep (writerZ s)=Some (writerZ t).
Proof.
  destruct s as [i y V en sp log0]. unfold emit,wstep,writerZ.
  cbn [l x queue exp parity log wl wx wV wE wsp wL]. cbv zeta.
  change (h_ (levelZ i)) with (h i). change (p_ (levelZ i)) with (z (p i)).
  change (q_ (levelZ i)) with (z (q i)). change (c_ (levelZ i)) with (z (c i)).
  change (d_ (levelZ i)) with (z (d i)).
  destruct (negb (2<=?h i));[discriminate|]. packed_z.
  destruct (Z.leb_spec (z (p i)+2) (z y)) as [H|H].
  { destruct (bound (B.max y (d i)) en) eqn:A;[|discriminate].
    apply bound_ok in A. rewrite B.max_spec in A. rewrite A.
    intro K. apply Some_inj in K;subst t. cbn [l x queue exp parity log map letterZ].
    packed_z. rewrite Z.max_r by lia. replace (z y-(z (p i)+1)) with (z y-z (p i)-1) by lia.
    rewrite Z.odd_sub. destruct (Z.odd (z y));reflexivity. }
  destruct ((2<=?z y)&&(z y<=?z (p i))) eqn:Y.
  { destruct (bound (d i) en) eqn:A;[|discriminate]. rewrite (bound_ok _ _ A).
    apply andb_prop in Y as [Y Y1]. apply Z.leb_le in Y1.
    intro K. apply Some_inj in K;subst t. cbn [l x queue exp parity log map]. packed_z.
    rewrite Z.max_r by lia.
    rewrite Z.odd_sub,!Z.odd_add.
    destruct (Z.odd (z (p i))),(Z.odd (z y)),(Z.odd (z (q i))),sp;
      cbn [Bool.eqb xorb negb map letterZ];packed_z;rewrite ?Z.max_r by lia;
      try replace ((z (p i)-z y)/2+1-1) with ((z (p i)-z y)/2) by lia; reflexivity. }
  destruct V as [|a u];[discriminate|]. cbn [map].
  destruct (bound (B.max y (B.max a (d i))) en) eqn:A;cbn [negb];[|discriminate].
  apply bound_ok in A. rewrite !B.max_spec in A. rewrite A. cbn [negb].
  packed_z. destruct (z y=?z (p i)+1);[finish_emit|].
  destruct (negb (z y=?1));[discriminate|].
  destruct (z a+2<=?z (p i));[finish_emit|].
  rewrite middle_z,high_z.
  destruct (((z (p i)+2<=?z a)&&(z a<?2*z (p i)))||
    ((2*z (p i)+3<=?z a)&&(z a<?z (p i)+z (c i))));[finish_emit|].
  destruct ((z (d i)+1<=?z a)&&(z a+3<=?2*z (d i)));[finish_emit|discriminate].
Qed.

Fixpoint emit_run fuel target s :=
  if target<=?h (l s) then emit s else
  match fuel with
  | O => None
  | S k => match emit s with Some t => emit_run k target t | None => None end
  end.
Lemma emit_run_ok seed fuel target : forall s t, winv tm G seed (writerZ s) ->
  emit_run fuel target s=Some t -> winv tm G seed (writerZ t).
Proof.
  induction fuel as [|fuel IH];intros s t R;cbn [emit_run];destruct (target<=?h (l s)).
  1,3: intro T;eapply wstep_ok;[exact machine_rules|exact R|apply emit_ok,T].
  - discriminate.
  - destruct (emit s) eqn:T;[|discriminate]. eapply IH. eapply wstep_ok;
      [exact machine_rules|exact R|apply emit_ok,T].
Qed.

(* The letters left over at the cut are still exact. Once they have
   been consumed the front of the queue is the first recorded symbol. *)
Fixpoint drain (fuel:nat) (i:level) y V : option (Z*bool) :=
  match fuel with
  | O => None
  | S k =>
    let p:=p i in
    if negb (2<=?h i) then None else
    if le (plus p two) y then drain k (next i) (minus y (B.succ p)) V
    else if le two y && le y p then drain k i (plus y (twice (B.succ (half (minus p y))))) V
    else if eq y (B.succ p) then
      match V with
      | [] => Some (h i,false)
      | a::u => drain k (next i) (plus a two) u
      end
    else if negb (eq y one) then None else
    match V with
    | [] => Some (h i,true)
    | a::u =>
      if le (plus a two) p then drain k i two (B.succ a::u)
      else if middle p (c i) a then drain k i two (B.succ a::u)
      else if high (d i) a then drain k i (b 4) (B.succ a::u)
      else None
    end
  end.
Lemma drain_ok fuel : forall i y V,
  brun fuel (levelZ i) (z y) (map z V)=drain fuel i y V.
Proof.
  induction fuel as [|k I];intros i y V;[reflexivity|].
  cbn [brun drain]. cbv zeta.
  change (h_ (levelZ i)) with (h i). change (p_ (levelZ i)) with (z (p i)).
  change (c_ (levelZ i)) with (z (c i)). change (d_ (levelZ i)) with (z (d i)).
  destruct (negb (2<=?h i));[reflexivity|]. packed_z.
  destruct (Z.leb_spec (z (p i)+2) (z y)).
  { rewrite <- I. packed_z. rewrite Z.max_r by lia. replace (z y-(z (p i)+1)) with (z y-z (p i)-1) by lia. easy. }
  destruct ((2<=?z y)&&(z y<=?z (p i))) eqn:U0.
  { rewrite <- I. packed_z. apply andb_prop in U0 as [_ U0]. apply Z.leb_le in U0.
    rewrite Z.max_r by lia. easy. }
  destruct (z y=?z (p i)+1).
  { destruct V as [|a u];[reflexivity|]. rewrite <- I. cbn [map]. packed_z. easy. }
  destruct (negb (z y=?1));[reflexivity|]. destruct V as [|a u];[reflexivity|].
  cbn [map]. rewrite middle_z,high_z. packed_z.
  destruct (z a+2<=?z (p i)).
  { rewrite <- I. cbn [map]. packed_z. easy. }
  destruct (((z (p i)+2<=?z a)&&(z a<?2*z (p i)))||
    ((2*z (p i)+3<=?z a)&&(z a<?z (p i)+z (c i)))).
  { rewrite <- I. cbn [map]. packed_z. easy. }
  destruct ((z (d i)+1<=?z a)&&(z a+3<=?2*z (d i)));[|reflexivity].
  rewrite <- I. cbn [map]. packed_z. reflexivity.
Qed.

Definition boot := Seed (Level 1 one (b 0) (b 3) (b 6)) (b 8) (map b [4;12;26]) [] (b 42).
Local Open Scope nat_scope.
Lemma start : c0 -[ tm ]->* G 1 8 [26;12;4].
Proof.
  set (w := WordRunW.WP^^26 ++ WordRunW.R3 ++ WordRunW.WP^^12 ++ WordRunW.R3 ++
            WordRunW.WP^^4 ++ WordRunW.R3 ++ WordRunW.WP^^8 ++ WordRunW.R13 ++
            WordRunW.R13 ++ WordRunW.R12 ++ WordRunW.R3 ++ WordRunW.R2).
  assert (T : G 1 8 [26;12;4] = cconfig_to_config ([S0],S0::w,S0,A)).
  { assert (Y : WordRunW.enc [26;12;4] (WordRunW.WP^^8 *> WordRunW.R13 *> WordRunW.baseT 1) = w *> const S0).
    { unfold w. cbn [WordRunW.enc].
      change (WordRunW.baseT 1) with (WordRunW.R13 *> WordRunW.R12 *> WordRunW.R3 *> WordRunW.R2 *> const S0).
      rewrite !Str_app_assoc. reflexivity. }
    unfold G,WordRunW.st. rewrite Y. reflexivity. }
  rewrite T,c0_to_cconfig. apply cconfig_evstep_dec_spec with (n:=Z.to_nat 100000).
  vm_check_eq.
Qed.
Local Open Scope Z_scope.
Lemma initial : ex_ok tm G (seedZ boot).
Proof.
  change (ex_ok tm G (Build_ex (Build_lv 1 1 0 3 6) 8 [4;12;26] [] 42)).
  split; [repeat split;reflexivity|]. split;[easy|]. split;[repeat constructor;lia|].
  split;[constructor|]. split;[reflexivity|exact start].
Qed.
Definition cut s := Put (sl s) (sx s) (sf s++rev' (sr s)) (b 0) (odd (total s)) [].
Lemma cut_ok s : ex_ok tm G (seedZ s) -> winv tm G (z (total s)) (writerZ (cut s)).
Proof.
  unfold seedZ,cut,writerZ,ex_ok,winv. cbn [l x queue exp parity log sl sx sf sr total wl wx wV wE wsp wL el ex_ fr bk su].
  intros (L&X&F&R&T&C). unfold rev'. rewrite map_app, <-rev_alt,map_rev,odd_z.
  split;[assumption|]. split;[assumption|]. split;[apply posz_app;[assumption|apply Forall_rev,R]|].
  exists (@nil Z). rewrite app_nil_r. split;[apply lok_nil|]. split;[assumption|].
  rewrite <-T. unfold Inv. change (z (b 0)) with 0. split;[lia|]. split;[|reflexivity].
  rewrite Z.pow_0_r,Z.mul_1_r,Z.sub_diag. vm_compute;discriminate.
Qed.

Record result := Result { sum:Z; exponent:Z; letters:list symbol }.
(* Up to level 17 compute all words exactly.  Emit the description of
   the subsequent writes through the comparison at level 18614, then
   consume the remaining literal input queue.  Each bound is fuel for
   a terminating partial checker.  Exhausting it returns None. *)
Definition front :=
  match seed_run (Z.to_nat 6000) 17 boot with
  | None => None
  | Some s =>
    match emit_run (Z.to_nat 60000) 18614 (cut s) with
    | None => None
    | Some t =>
      match drain (Z.to_nat 16000) (l t) (x t) (queue t) with
      | Some (e,false) =>
        if e=?21980 then Some (Result (B.toZ' (total s)) (B.toZ' (exp t)) (log t)) else None
      | _ => None
      end
    end
  end.
Theorem front_ok r : front=Some r ->
  exists ws, lok (sum r) 0 (rev (map letterZ (letters r))) ws (exponent r) /\
             Cur tm G 21980 false ws.
Proof.
  unfold front. destruct (seed_run _ _ _) as [s|] eqn:U;[|discriminate].
  destruct (emit_run _ _ _) as [t|] eqn:V;[|discriminate].
  destruct (drain _ _ _ _) as [[e [|]]|] eqn:D;[discriminate| |discriminate].
  destruct (Z.eqb_spec e 21980) as [->|N];[|discriminate].
  intro R. apply Some_inj in R. subst r. cbn [sum exponent letters]. rewrite !B.toZ'_spec.
  pose proof (cut_ok _ (seed_ok _ _ _ _ initial U)) as H.
  destruct (emit_run_ok _ _ _ _ _ H V) as (L&X&P&ws&K&A&_).
  exists ws. split; [exact K|]. rewrite <-drain_ok in D.
  refine (proj2 (brun_ok tm G machine_rules ws (lok_posz _ _ _ _ _ K) _ _ _ _ _ _ _ D)).
  split; [exact L|]. split; [exact X|]. split; [exact P|].
  exists (@nil Z). split;[constructor|rewrite app_nil_r;exact A].
Qed.
End Packed.
