(* Seven visits at a time. The predictor need not be accurate: verify the
   affine action of each possible header and remainder, on the entire
   interior selected by the run-time guard. *)
From Coq Require Import ZArith Lia Bool Uint63.
From BusyCoq.LopsidedCamper Require Import Rules273 Fast.
Local Open Scope Z_scope.
Local Notation U := Uint63.to_Z.
Local Notation triple := (nat*nat*nat)%type.

Definition coord (s:triple) x v :=
  let '(a,b,c) := s in
  1 <= Z.of_nat b <= 2 /\
  x = Z.of_nat a+2*Z.of_nat b+Z.of_nat c /\ v = 2*Z.of_nat c+3*Z.of_nat b.
Lemma limits s x v : coord s x v -> 0 <= v <= 2*x.
Proof. destruct s as [[a b] c]. unfold coord. lia. Qed.
Lemma left_step s x v k : coord s x v -> 2*v < 3*x+3 ->
  0 <= k < 3 -> k mod 3 = (2*v) mod 3 ->
  exists t v', step273 s = Some t /\ coord t (x+4+k) v' /\
    3*v'=6*x-4*v+15+2*k.
Proof.
  destruct s as [[a b] c]. unfold coord, step273. intros H T K M.
  destruct (Nat.ltb_spec c (3*a+3)); [|lia].
  destruct (dm3 c). eexists. exists (2*Z.of_nat (a-d3 c+1)+3).
  repeat split; lia.
Qed.
Lemma right_step s x v : coord s x v -> 3*x+5 <= 2*v ->
  exists t, step273 s = Some t /\ coord t (x+3) (4*v-6*x-4).
Proof.
  destruct s as [[a b] c]. unfold coord, step273. intros H T.
  destruct (Nat.ltb_spec c (3*a+3)); [lia|].
  destruct (Nat.ltb_spec c (3*a+5)); [lia|]. eexists. repeat split; lia.
Qed.

(* x=j+u and both j and u are at least the guard margin M. After the prefix already
   processed, the current coordinates are x+e, (p*j+q*u+r)/den n. *)
Fixpoint den n : Z := match n with O => 1 | S m => 4*den m end.
Section Interior.
Variable M : Z.
Definition nonneg p q r :=
  (0 <=? p) && (0 <=? q) && (0 <=? M*(p+q)+r).
Lemma nonneg_ok p q r j u : M <= j -> M <= u -> nonneg p q r = true ->
  0 <= p*j+q*u+r.
Proof.
  unfold nonneg. rewrite !andb_true_iff, !Z.leb_le. intros. nia.
Qed.

Fixpoint check (n:nat) (e p q r:Z) (f:int) :=
  match n with
  | O => (p =? 2) && (q =? 0) && (U (f land 63)%uint63 =? e) &&
         (U f =? (64*r+e) mod wB)
  | S m =>
    let d := den m in
    let a := 2*p-12*d in let b := 2*q-12*d in let c := 2*r-12*d*e in
    if nonneg a b (c-20*d) then
      check m (e+3) (p-6*d) (q-6*d) (r-d*(6*e+4)) f
    else
      let k := (2*r) mod 3 in
      nonneg (0-a) (0-b) (0 - c) && (p mod 3 =? 0) && (q mod 3 =? 0) &&
      check m (e+4+k) (2*d-p/3) (2*d-q/3) ((d*(6*e+15+2*k)-r)/3) f
  end.
Lemma den_ok n : 0 < den n /\ den n mod 3 = 1.
Proof. induction n; cbn [den]; lia. Qed.

End Interior.

Lemma rem_eq d v p q j u r :
  d mod 3 = 1 -> p mod 3 = 0 -> q mod 3 = 0 ->
  4*d*v=p*j+q*u+r -> (2*r) mod 3 = (2*v) mod 3.
Proof.
  intros D P Q E.
  assert (v mod 3 = r mod 3).
  { apply (f_equal (fun z => z mod 3)) in E. cbv beta in E.
    rewrite (Zplus_mod _ r), (Zplus_mod (p*j) (q*u)), (Zmult_mod (4*d) v), (Zmult_mod 4 d),
      (Zmult_mod p j), (Zmult_mod q u), D,P,Q in E.
    change (4 mod 3) with 1 in E. rewrite !Z.mul_0_l, !Z.mul_1_l in E.
    change (0 mod 3) with 0 in E. change (1 mod 3) with 1 in E.
    rewrite !Z.add_0_l, !Zmod_mod in E. exact E. }
  now rewrite (Zmult_mod 2 r), (Zmult_mod 2 v), H.
Qed.

Lemma check_sound margin j u f n : margin <= j -> margin <= u ->
  forall e p q r s v,
  check margin n e p q r f = true ->
  coord s (j+u+e) v -> den n*v = p*j+q*u+r ->
  exists t z, iter n s = Some t /\ coord t (j+u+U (f land 63)%uint63) z /\
    U (f land 63)%uint63 <= e + 6*Z.of_nat n /\
    U f = (64*(z-2*j)+U (f land 63)%uint63) mod wB.
Proof.
  intros J B. induction n as [|n IH]; intros e p q r s v C S E.
  - cbn [check] in C. rewrite !andb_true_iff, !Z.eqb_eq in C.
    destruct C as [[[-> ->] F] K]. cbn [den] in E.
    exists s,v. rewrite F. replace (v-2*j) with r by lia. split; [reflexivity|]. split; [exact S|]. split; [lia|exact K].
  - cbn [check] in C. cbn [den] in E. set (d:=den n) in *.
    destruct (den_ok n) as [D M]. fold d in D,M.
    destruct (nonneg _ _ _ _) eqn:R in C.
    + apply (nonneg_ok _ _ _ _ _ _ J B) in R.
      assert (V : 3*(j+u+e)+5 <= 2*v) by (apply Z.mul_le_mono_pos_l with (p:=d); [lia|lia]).
      destruct (right_step _ _ _ S V) as (t & T & U').
      replace (j+u+e+3) with (j+u+(e+3)) in U' by lia.
      destruct (IH _ _ _ _ _ _ C U' ltac:(fold d; lia)) as (w&z&W&H&F&G).
      exists w,z. cbn [iter]. rewrite T. repeat split; auto; lia.
    + rewrite !andb_true_iff, !Z.eqb_eq in C. destruct C as [[[L P] Q] C].
      apply (nonneg_ok _ _ _ _ _ _ J B) in L.
      assert (V : 2*v < 3*(j+u+e)+3) by (apply Z.mul_lt_mono_pos_l with (p:=d); [lia|lia]).
      pose proof (rem_eq _ _ _ _ _ _ _ M P Q E) as K.
      set (k:=(2*r) mod 3) in *. assert (Kb:0<=k<3) by (unfold k; lia).
      destruct (left_step _ _ _ k S V Kb ltac:(rewrite Z.mod_small by lia; exact K)) as (t&z&T&H&F).
      replace (j+u+e+4+k) with (j+u+(e+4+k)) in H by lia.
      assert (A : d*z = (2*d-p/3)*j+(2*d-q/3)*u+(d*(6*e+15+2*k)-r)/3).
      { assert (P' : p=3*(p/3)) by lia. assert (Q' : q=3*(q/3)) by lia.
        rewrite P',Q' in E. apply (f_equal (Z.mul d)) in F.
        set (y:=d*(6*e+15+2*k)-r).
        assert (3*(d*z-((2*d-p/3)*j+(2*d-q/3)*u))=y) by (unfold y; lia).
        lia. }
      destruct (IH _ _ _ _ _ _ C H A) as (w&z'&W&I&X&Y).
      exists w,z'. cbn [iter]. rewrite T. repeat split; auto; lia.
Qed.
