From BusyCoq Require Import Individual62 Helper.
From Coq Require Import String ZArith NArith Nnat ArithRing ZifyNat Lia List.


From BigInt Require Import BigIntMul BigIntMulProof BigIntMulOpsProof BigIntMulTests BigIntMulFProof.
Open Scope sym.
Module TM16.
Definition tm := Eval compute in (TM_from_str "1RB0RF_1LC0RA_0LD0LB_1LE0LD_1RA1RE_1RE---").
Notation "c -->* c'" := (c -[tm]->* c') (at level 40).

Definition X (l:side) n := l {{A}}> [1;0]^^n *> [1] *> 0inf.
Definition P (l:side) n := l <{{B}} [0;1]^^n *> 0inf.
Definition Y : list Sym := [1;1;1;0].
Lemma right (l:side) n : l {{A}}> [0;1]^^n *> 0inf -->* P l (1+n).
Proof. unfold P. es. Qed.
Lemma left l n : (1 >> l) <{{B}} [0;1]^^n *> 0inf -->* P (0>>l) (1+n).
Proof. eapply evstep_step; [econstructor; reflexivity|apply right]. Qed.


Lemma pass l n : P (0>>1>>l) n -->* P l (1+n).
Proof. unfold P. do 2 (eapply evstep_step; [econstructor; reflexivity|]). constructor. Qed.

Lemma one l n : P (0 >> 1 >> 1 >> 1 >> 0 >> l) n -->* P (0>>l) (3+n).
Proof. follow (pass (1>>1>>0>>l) n). follow left. apply pass. Qed.
Lemma two l n : P ((1 >> l) <* Y <* Y) n -->* P (1>>l) (7+n).
Proof.
  follow (left (1>>1>>0>> ((1>>l) <* Y)) n).
  follow pass. follow left.
  mid (P (1>>1>>1>>l) (5+n)).
  - unfold P,Y. do 12 (eapply evstep_step; [econstructor; reflexivity|]). constructor.
  - follow left. apply pass.
Qed.
Lemma even l n : X l (n*2) -->* P (0 >> (l <* Y^^n)) 3.
Proof. unfold X,P,Y. es. Qed.
Lemma odd l n : X l (1+n*2) -->* P (l <* Y^^n <* Y) 1.
Proof. unfold X,P,Y. es. Qed.

Lemma even_all l n m :
  P (0 >> (l <* Y^^n)) m -->* P (0>>l) (n*3+m).
Proof.
  gen m. induction n; intros; [constructor|].
  cbn [Nat.mul lpow app].
  follow (one (l <* Y^^n) m).
  applys_eq IHn; flia.
Qed.
Lemma odd_all l n m :
  P ((1 >> l) <* Y^^(n*2)) m -->* P (1>>l) (n*7+m).
Proof.
  gen m. induction n; intros; [constructor|].
  cbn [Nat.mul lpow app].
  mid (P ((1 >> l) <* Y^^(n*2)) (7+m)).
  - destruct n; apply two.
  - applys_eq IHn; flia.
Qed.

(* Simulate only the finite fragment before (01)^(m+k).  k is
   never inspected.  A right sweep across the tail costs one call. *)
Definition answer := ((side * nat) + bool)%type.
Definition ok (a:answer) k :=
  match a with
  | inl (l,m) => halts tm (X l (m+k))
  | inr b => b = true
  end.
Definition at_head d (q:Q) (l:side) r :=
  match d with
  | L => l <{{ q }} r
  | R => l {{ q }}> r
  end.
Definition cont := dir -> Q -> side -> list Sym -> nat -> answer.
Definition good (run:cont) := forall d q l r m k, ok (run d q l r m) k ->
  halts tm (at_head d q l (r *> [0;1]^^(m+k) *> 0inf)).
Definition raw (run:cont) q l b r m : answer :=
  match tm (q,b) with
  | None => inr true
  | Some (a,R,u) => run R u (a>>l) r m
  | Some (a,L,u) =>
    match a,r with
    | 0,[1] => run L u l [] (S m)
    | _,_ => run L u l (a::r) m
    end
  end.
Lemma raw_ok run q l b r m k : good run -> ok (raw run q l b r m) k ->
  halts tm (q;; l {{ b }} (r *> [0;1]^^(m+k) *> 0inf)).
Proof.
  intros G. unfold raw. destruct (tm (q,b)) as [[[a []] u]|] eqn:E; intro H.
  - eapply halts_step; [|eapply step_left,E].
    destruct a,r as [|x [|y t]]; try destruct x; apply G in H; exact H.
  - eapply halts_step; [|eapply step_right,E]. apply G in H. exact H.
  - apply halted_halts,E.
Qed.

Fixpoint edge fuel : cont :=
  match fuel with
  | O => fun _ _ _ _ _ => inr false
  | S f => fun d q l r m =>
    match d with
    | L => match l with b>>s => raw (edge f) q s b r m end
    | R =>
      match q,r with
      | A,[1] => inl (l,m)
      | A,[] => edge f L B l [] (S m)
      | _,a::t => raw (edge f) q l a t m
      | _,[] =>
        match m with O => inr false | S m => raw (edge f) q l 0 [1] m end
      end
    end
  end.
Lemma edge_ok fuel : good (edge fuel).
Proof.
  induction fuel; intros d q l r m k; [discriminate|].
  cbn [edge]. destruct d.
  - destruct l as [b l]. apply raw_ok,IHfuel.
  - destruct q,r as [|a t]; try (destruct m; [discriminate|intro H;
      apply (raw_ok _ _ _ _ _ _ _ IHfuel) in H; exact H]);
      try (intro H; apply (raw_ok _ _ _ _ _ _ _ IHfuel) in H; exact H).
    + intro H. eapply halts_evstep; [|apply right]. apply IHfuel in H. exact H.
    + destruct a,t; try (intro H; apply (raw_ok _ _ _ _ _ _ _ IHfuel) in H; exact H).
      cbn [ok at_head]. unfold X. rewrite <- (Str_app_assoc _ [1]),lpow_rotate_list,app_nil_r. trivial.
Qed.

Definition prefix l (a b:bool) :=
  if a then if b then l <* Y <* Y else l <* Y else 0>>l.
Definition base (a b:bool) := if a then 1%nat else if b then 6 else 3.
Definition factor (a:bool) := if a then 7 else 6.
Definition rem4 (a b:bool) := if a then if b then 3 else 1%nat else if b then 2 else 0%nat.
Definition change l a b := edge 256 L B (prefix l a b) [] (base a b).

Lemma enter l a b k :
  X l (rem4 a b+k*4) -->* P (prefix l a b) (base a b+k*factor a).
Proof.
  destruct a,b; cbn [base rem4 prefix factor].
  - replace (3+k*4) with (1+(1+k*2)*2) by lia.
    follow odd. rewrite (Nat.add_comm 1 (k*2)),lpow_add, Str_app_assoc.
    rewrite <- Str_app_assoc, <- lpow_shift, Str_app_assoc, (Nat.add_comm 1 (k*7)).
    apply (odd_all (1>>1>>0>>(l <* Y)) k 1).
  - replace (1+k*4) with (1+(k*2)*2) by lia.
    follow odd. rewrite <- Str_app_assoc, <- lpow_shift, Str_app_assoc.
    rewrite (Nat.add_comm 1 (k*7)). apply (odd_all (1>>1>>0>>l) k 1).
  - replace (2+k*4) with ((1+k*2)*2) by lia.
    follow even. replace (6+k*6) with ((1+k*2)*3+3) by lia. apply even_all.
  - replace (0+k*4) with ((k*2)*2) by lia.
    follow even. replace (3+k*6) with (k*2*3+3) by lia. apply even_all.
Qed.

Local Opaque edge.
Lemma change_ok l a b k : ok (change l a b) (k*factor a) ->
  halts tm (X l (rem4 a b+k*4)).
Proof.
  intro H. unfold change in H. eapply halts_evstep; [|apply enter]. exact (edge_ok 256 L B (prefix l a b) [] (base a b) (k*factor a) H).
Qed.

(* A returned state lifts to arbitrary high bits; a halt lifts too.
   False only means that a check ran out of fuel or arithmetic failed. *)
Definition result T := ((side*T*T)+bool)%type.
Definition J l n := halts tm (X l n).
Definition cert {T} (v:T->nat) (wf:T->Prop) (r:result T) l n b :=
  match r with
  | inl (s,y,m) =>
      wf y /\ wf m /\ forall k, J s (v y+k*v m) -> J l (n+k*b)
  | inr t => t = true -> forall k, J l (n+k*b)
  end.
Close Scope sym.
Definition quarter x := N.div2 (N.div2 x).
Lemma four x : N.to_nat x =
  rem4 (N.odd x) (N.odd (N.div2 x)) + N.to_nat (quarter x)*4.
Proof.
  unfold quarter. pose proof (N.div2_odd x). pose proof (N.div2_odd (N.div2 x)).
  destruct (N.odd x),(N.odd (N.div2 x)); cbn [N.b2n rem4] in *; lia.
Qed.

Fixpoint small n l x : result N :=
  match n with
  | O => inl (l,x,1%N)
  | S n =>
    let a := N.odd x in let b := N.odd (N.div2 x) in
    match change l a b with
    | inl (s,c) =>
      let f := N.of_nat (factor a) in
      match small n s (N.of_nat c + f*quarter x)%N with
      | inl (u,y,m) => inl (u,y,(f*m)%N)
      | inr t => inr t
      end
    | inr t => inr t
    end
  end.
Local Opaque change.
Lemma small_ok n l x :
  cert N.to_nat (fun _=>True) (small n l x) l (N.to_nat x) (4^n).
Proof.
  gen l x. induction n; intros; [cbn [small cert]; auto|].
  cbn [small]. rewrite (four x) at 1.
  set (a:=N.odd x). set (b:=N.odd (N.div2 x)).
  pose proof (change_ok l a b) as E.
  destruct (change l a b) as [[s c]|t].
  - specialize (IHn s (N.of_nat c + N.of_nat (factor a)*quarter x)%N).
    destruct small as [[[u y] m]|t] in IHn |- *; cbn [cert] in *.
    + destruct IHn as [_ [_ IH]]. split; [exact I|]. split; [exact I|].
      intros k H. rewrite N2Nat.inj_mul,Nat2N.id in H.
      specialize (IH (k*factor a)). rewrite <- Nat.mul_assoc in IH.
      apply IH in H. rewrite N2Nat.inj_add,N2Nat.inj_mul,!Nat2N.id in H.
      rewrite Nat.pow_succ_r'. replace (rem4 a b + N.to_nat (quarter x)*4 + k*(4*4^n)) with
        (rem4 a b + (N.to_nat (quarter x)+k*4^n)*4) by ring.
      apply E. cbn [ok]. replace (c+(N.to_nat (quarter x)+k*4^n)*factor a) with (c+factor a*N.to_nat (quarter x)+(k*factor a)*4^n) by ring. exact H.
    + intros H k. specialize (IHn H (k*factor a)).
      rewrite N2Nat.inj_add,N2Nat.inj_mul,!Nat2N.id in IHn.
      rewrite Nat.pow_succ_r'. replace (rem4 a b + N.to_nat (quarter x)*4 + k*(4*4^n)) with
        (rem4 a b + (N.to_nat (quarter x)+k*4^n)*4) by ring.
      apply E. cbn [ok]. replace (c+(N.to_nat (quarter x)+k*4^n)*factor a) with (c+factor a*N.to_nat (quarter x)+(k*factor a)*4^n) by ring. exact IHn.
  - intros H k. rewrite Nat.pow_succ_r'. replace (rem4 a b + N.to_nat (quarter x)*4 + k*(4*4^n)) with
      (rem4 a b + (N.to_nat (quarter x)+k*4^n)*4) by ring.
    apply E. exact H.
Qed.

Definition val x := N.to_nat (bigint_to_N x).
Definition weight n := 4^(72*n).
Local Opaque Nat.pow.

Lemma split_value n x : canonical_bigint x ->
  val x = val (firstn n x) + val (skipn n x)*weight n.
Proof.
  intro C. destruct (le_dec n (List.length x)) as [L|L].
  2: { rewrite skipn_all2,firstn_all2 by lia. cbn [val bigint_to_N]. now rewrite Nat.add_0_r. }
  apply Nat2Z.inj. unfold val,weight.
  rewrite Nat2Z.inj_add,Nat2Z.inj_mul,!N_nat_Z,!bigint_to_N_value
    by auto using canonical_bigint_firstn,canonical_bigint_skipn.
  rewrite (bigint_value_firstn_skipn n x),firstn_length,Nat.min_l by lia.
  rewrite digit_base8_pow_eq_digit_base_pow,digit_base_pow_eq_pow2,Nat2Z.inj_pow.
  change (Z.of_nat 4) with (2^2)%Z.
  rewrite <- Z.pow_mul_r by lia. unfold digit_shift_nat.
  replace (2 * Z.of_nat (72*n))%Z with (Z.of_nat (18*(8*n))) by lia. ring.
Qed.

Local Notation madd := bigint_mul_by_bigint_add_bigint.
Local Notation wf := canonical_bigint.
Lemma madd_ok x y z t : wf x -> wf y -> wf z -> madd x y z = Some t ->
  wf t /\ val t = val x*val y + val z.
Proof.
  intros A B C E. apply bigint_mul_by_bigint_add_bigint_some in E; auto.
  destruct E as [D E]. unfold val. rewrite E,N2Nat.inj_add,N2Nat.inj_mul. auto.
Qed.

Definition op := side -> bigint -> result bigint.
Definition valid (f:op) n := forall l x, wf x -> cert val wf (f l x) l (val x) (weight n).
(* The split is aligned: one limb8 contains 144 bits, i.e. 72 rounds.
   Only handle the low half recursively; the high half needs one multiply-add. *)
Definition lift (f:op) n l x : result bigint :=
  match f l (firstn n x) with
  | inr b => inr b
  | inl (s,y,m) =>
    match madd (skipn n x) m y with
    | Some z => inl (s,z,m)
    | None => inr false
    end
  end.

Lemma lift_ok f n : valid f n -> valid (lift f n) n.
Proof.
  intros V l x C. unfold lift.
  specialize (V l (firstn n x) (canonical_bigint_firstn _ _ C)).
  rewrite (split_value n x C). destruct (f l (firstn n x)) as [[[s y] m]|b]; cbn [cert] in *.
  - destruct V as [Y [M K]].
    destruct madd as [z|] eqn:E; [|discriminate].
    destruct (madd_ok _ _ _ _ (canonical_bigint_skipn _ _ C) M Y E) as [Z F].
    split; [exact Z|]. split; [exact M|].
    intros k H. rewrite F,(Nat.add_comm _ (val y)) in H.
    rewrite <- Nat.add_assoc, <- Nat.mul_add_distr_r in H.
    rewrite <- Nat.add_assoc, <- Nat.mul_add_distr_r. apply K,H.
  - intros E k. rewrite <- Nat.add_assoc, <- Nat.mul_add_distr_r. apply V,E.
Qed.

Definition twice (f:op) l x : result bigint :=
  match f l x with
  | inr b => inr b
  | inl (s,y,m) =>
    match f s y with
    | inr b => inr b
    | inl (u,z,p) =>
      match madd m p [] with
      | Some v => inl (u,z,v)
      | None => inr false
      end
    end
  end.

Lemma twice_ok f n : valid f n -> valid (twice f) (2*n).
Proof.
  intros V l x C. unfold twice.
  replace (weight (2*n)) with (weight n * weight n).
  2: { unfold weight. rewrite <- Nat.pow_add_r. f_equal. lia. }
  pose proof (V l x C) as H. destruct (f l x) as [[[s y] m]|b]; cbn [cert] in H.
  2: { intros E k. rewrite Nat.mul_assoc. apply H,E. }
  destruct H as [Y [M K]]. specialize (V s y Y).
  destruct (f s y) as [[[u z] p]|b]; cbn [cert] in V.
  - destruct V as [Z [P' F]].
    destruct madd as [v|] eqn:E; [|discriminate].
    destruct (madd_ok m p [] v M P' ltac:(constructor) E) as [W G].
    split; [exact Z|]. split; [exact W|].
    intros k H. rewrite Nat.mul_assoc. apply K.
    replace (k*weight n*val m) with (k*val m*weight n) by ring. apply F.
    rewrite G in H. change (val []) with 0 in H. rewrite Nat.add_0_r,Nat.mul_assoc in H. exact H.
  - intros E k. rewrite Nat.mul_assoc. apply K.
    replace (k*weight n*val m) with (k*val m*weight n) by ring. apply V,E.
Qed.

Definition leaf l x : result bigint :=
  match small 72 l (bigint_to_N x) with
  | inl (s,y,m) => inl (s,bigint_of_N y,bigint_of_N m)
  | inr b => inr b
  end.

Lemma leaf_ok : valid leaf 1.
Proof.
  intros l x _. unfold leaf,weight,val. rewrite Nat.mul_1_r.
  pose proof (small_ok 72 l (bigint_to_N x)) as H.
  destruct small as [[[u y] m]|t]; [|exact H].
  cbn [cert] in H |- *. destruct H as [_ [_ H]].
  repeat split; try apply bigint_of_N_canonical.
  unfold val. rewrite !bigint_to_N_bigint_of_N. exact H.
Qed.

Fixpoint big d : op :=
  match d with
  | O => leaf
  | S d => twice (lift (big d) (2^d))
  end.
Lemma big_ok d : valid (big d) (2^d).
Proof.
  induction d; [apply leaf_ok|].
  rewrite Nat.pow_succ_r'. apply twice_ok,lift_ok,IHd.
Qed.

Definition check d x :=
  match big d (1>>0inf)%sym (bigint_of_N x) with
  | inr t => t
  | _ => false
  end.
Lemma sound d x : check d x = true -> halts tm (X (1>>0inf)%sym (N.to_nat x)).
Proof.
  unfold check. pose proof (big_ok d (1>>0inf)%sym _ (bigint_of_N_canonical x)) as H.
  destruct big as [[[s y] m]|t]; [discriminate|].
  intro E. specialize (H E 0). unfold val in H. rewrite bigint_to_N_bigint_of_N,Nat.add_0_r in H.
  exact H.
Qed.
Local Transparent change edge Nat.pow.
Open Scope sym.

Lemma init : c0 -->* X (1 >> 0inf) 17.
Proof. unfold X. esx. Qed.
Theorem halt : halts tm c0.
Proof.
  eapply halts_evstep; [|exact init].
  apply (sound 16 17%N). native_check_eq.
Qed.
End TM16.
Print Assumptions TM16.halt.

Module TM17.
Definition tm := Eval compute in (TM_from_str "1RB---_1RC1RB_1RD0RA_1LE0RC_0LF0LD_1LB0LF").
Definition rename q :=
  match q with A => C | B => D | C => E | D => BusyCoq.BB62.F | E => B | BusyCoq.BB62.F => A end.
Lemma same : Perm TM16.tm tm rename.
Proof.
  split; intros [] []; cbn; intros; try discriminate; try reflexivity;
  match goal with H : Some _ = Some _ |- _ => inverts H; reflexivity end.
Qed.
Lemma init : c0 -[tm]->* (1 >> 0inf) {{C}}> [1;0]^^11 *> [1] *> 0inf.
Proof. esx. Qed.
Theorem halt : halts tm c0.
Proof.
  eapply halts_evstep; [|exact init].
  eapply (perm_halts _ _ _ A _ same).
  apply (TM16.sound 17 11%N). native_check_eq.
Qed.
End TM17.
Print Assumptions TM17.halt.

