From BusyCoq Require Import Individual62 Helper.
From Coq Require Import String ZArith ZifyNat Lia.
Require Uint63.

Module TM40.
Definition tm := Eval compute in (TM_from_str "1RB0RC_1LC1RE_1RA1LD_0LC0LA_1RF1RA_---1LB").
Definition cfg a b c :=
  (0inf <* [1]^^a <{{A}} [0] *> [1;0]^^b *> [1]^^(1+c) *> 0inf)%sym.
Notation "c -->* c'" := (c -[tm]->* c') (at level 40).
Local Open Scope nat_scope.

Lemma start : c0 -->* cfg 3 0 1.
Proof. unfold cfg. esx. Qed.
Lemma inc a b c : cfg (3+a) b (1+c) -->* cfg a (2+b) c.
Proof. es. Qed.
Lemma incs a b c n : cfg (n*3+a) b (n+c) -->* cfg a (n*2+b) c.
Proof. gen a b c. ind n inc. Qed.
Lemma right a b : cfg (3+a) b 0 -->* cfg (1+a) 0 (5+b*2).
Proof. es. Qed.
Lemma left0 b : cfg 0 b 0 -->* cfg 3 0 (3+b*2).
Proof. es. Qed.
Lemma leftS b c : cfg 0 b (1+c) -->* cfg 2 (1+b) c.
Proof. es. Qed.

(* For a=1 or 2, s indicates that a,b have the same parity.
   All four boundary rules then have the same form. *)
Definition P a b c := halts tm (cfg a b c).
Definition edge x s c :=
  if c =? 0 then P 2 1 x
  else if 3+s <=? c then P (1+s+x) 1 (c-(3+s))
  else if c =? 1+s then P (2+s+x) 0 1
  else if c =? 2+s then P (2+s+x) 0 3
  else True.

Lemma boundary a b c s :
  1 <= a <= 2 -> s = (1+(a+b) mod 2) mod 2 ->
  edge (a*2+b*2) s c -> P a b c.
Proof.
  intros A S. pose proof (Nat.div_mod b 2 ltac:(lia)).
  pose proof (Nat.mod_upper_bound b 2 ltac:(lia)).
  remember (b/2) as k.
  assert (b=k*2 \/ b=1+k*2) by lia.
  assert (a=1 \/ a=2) by lia.
  destruct H1,H2; subst a b; clear -S;
    first [assert (s=0) by lia | assert (s=1) by lia]; clear S; subst s;
    destruct c as [|[|[|[|c]]]]; cbn [edge Nat.sub Nat.eqb Nat.leb]; unfold P;
    try rewrite Nat.sub_0_r; intro G.
  all: repeat rewrite Nat.mul_add_distr_r in G; repeat rewrite <-Nat.mul_assoc in G.
  all: first [eapply halts_evstep; [exact G|es] | clear G; unfold cfg; solve_halt].
  all: rewrite Nat.sub_0_r; es.
Qed.

Module Fast.
Import -(notations) Uint63.
Import PrimInt63.
Local Infix "+" := add : uint63_scope.
Local Infix "-" := sub : uint63_scope.
Local Infix "*" := mul : uint63_scope.
Local Infix "/" := div : uint63_scope.
Local Infix "mod" := PrimInt63.mod : uint63_scope.
Local Infix "=?" := eqb : uint63_scope.
Local Infix "<=?" := leb : uint63_scope.
Local Open Scope uint63_scope.
Fixpoint run n (a b c:int) :=
  match n with
  | O => Some (a,b,c)
  | S n =>
    let k := min (a/3) c in
    let u := a-k*3 in
    let v := b+k*2 in
    let w := c-k in
    if 3 <=? u then run n (u-2) 0 (5+v*2)
    else if u =? 0 then
      if w =? 0 then run n 3 0 (3+v*2) else run n 2 (v+1) (w-1)
    else
      let x := (u+v)*2 in
      if w =? 0 then run n 2 1 x else
      let s := (u+v+1) mod 2 in
      if 3+s <=? w then run n (1+s+x) 1 (w-(3+s))
      else if w =? 1+s then run n (2+s+x) 0 1
      else if w =? 2+s then run n (2+s+x) 0 3
      else None
  end.

Definition check (n:N) :=
  match N.iter n (fun st => match st with
     | Some (a,b,c) => run 1024 a b c | None => None end) (Some (3,0,1)) with
  | None => true | _ => false end.
Local Close Scope uint63_scope.
Local Open Scope Z_scope.
Local Notation z := Uint63.to_Z.
Local Notation "'W'" := 9223372036854775808.
Definition ok (a b c:int) := P (Z.to_nat (z a)) (Z.to_nat (z b)) (Z.to_nat (z c)).
Definition valid t (st:option (int*int*int)) :=
  match st with
  | Some (a,b,c) => z a+2*z b+z c+8*t < W -> ok a b c
  | None => True
  end.

Ltac bounds x := pose proof (to_Z_bounded x); change wB with W in *.
Ltac nums :=
  change (z 0%uint63) with 0 in *; change (z 1%uint63) with 1 in *;
  change (z 2%uint63) with 2 in *; change (z 3%uint63) with 3 in *;
  change (z 5%uint63) with 5 in *; change wB with W in *.
Ltac uint :=
  repeat first [rewrite add_spec | rewrite sub_spec | rewrite mul_spec
               | rewrite min_spec | rewrite div_spec | rewrite mod_spec];
  nums; repeat match goal with
  | |- context[?x mod W] => rewrite (Z.mod_small x W) by lia
  end.

Lemma bounce a b c u v w k :
  k = (min (a/3) c)%uint63 -> u = (a-k*3)%uint63 -> v = (b+k*2)%uint63 -> w = (c-k)%uint63 ->
  z a + 2*z b + z c < W ->
  z u+2*z v+z w = z a+2*z b+z c /\
  (z u<3 \/ z w=0) /\ (ok u v w -> ok a b c).
Proof.
  intros -> -> -> -> H. bounds a. bounds b. bounds c.
  pose proof (Z.div_mod (z a) 3 ltac:(lia)).
  pose proof (Z.mod_pos_bound (z a) 3 ltac:(lia)).
  unfold ok, P. uint. split; [lia|]. split; [lia|].
  intro G. eapply halts_evstep; [exact G|].
  applys_eq (incs (Z.to_nat (z a-Z.min (z a/3) (z c)*3)) (Z.to_nat (z b))
    (Z.to_nat (z c-Z.min (z a/3) (z c))) (Z.to_nat (Z.min (z a/3) (z c)))) ; f_equal; lia.
Qed.
Lemma run_spec n a b c t : 0<=t ->
  valid t (run n a b c) -> valid (Z.of_nat n+t) (Some (a,b,c)).
Proof.
  revert a b c. induction n; intros a b c T.
  { exact (fun p => p). }
  cbn [run]. rewrite Nat2Z.inj_succ.
  remember (min (a/3) c)%uint63 as k.
  remember (a-k*3)%uint63 as u. remember (b+k*2)%uint63 as v.
  remember (c-k)%uint63 as w.
  cbn [valid]. intros H L.
  destruct (bounce _ _ _ _ _ _ _ Heqk Hequ Heqv Heqw ltac:(lia)) as [M [B1 I]].
  apply I. clear I Heqk Hequ Heqv Heqw.
  bounds u. bounds v. bounds w.
  assert (size : z u+2*z v+z w+8*(Z.of_nat n+t)+8 < W) by lia.
  clear L M a b c k.
  assert (next : forall a b c, valid t (run n a b c) ->
    z a+2*z b+z c+8*(Z.of_nat n+t) < W -> ok a b c) by (intros; apply IHn;auto).
  clear IHn.
  destruct (lebP 3 u); nums.
  - apply next in H; [|uint;lia].
    unfold ok,P in *. revert H. uint. intro H.
    eapply halts_evstep; [exact H|].
    applys_eq (right (Z.to_nat (z u-3)) (Z.to_nat (z v))); f_equal;lia.
  - destruct (eqbP u 0); nums.
    + destruct (eqbP w 0); nums; apply next in H; try (uint;lia);
      unfold ok,P in *; revert H; uint; intro H; eapply halts_evstep; [exact H| |exact H|].
      * applys_eq (left0 (Z.to_nat (z v))); f_equal;lia.
      * applys_eq (leftS (Z.to_nat (z v)) (Z.to_nat (z w-1))); f_equal;lia.
    + remember ((u+v)*2)%uint63 as x.
      remember ((u+v+1) mod 2)%uint63 as s.
      assert (X: z x=(z u+z v)*2) by (subst x;uint;lia).
      assert (R: z s=(z u+z v+1) mod 2) by (subst s;uint;lia).
      assert (D: 0<=z s<2) by (rewrite R; apply Z.mod_pos_bound;lia).
      unfold ok. apply (boundary _ _ _ (Z.to_nat (z s))); [lia|lia|].
      unfold edge.
      repeat match goal with
      | H:context[if (?i =? ?j)%uint63 then _ else _] |- _ => destruct (eqbP i j);nums
      | H:context[if (?i <=? ?j)%uint63 then _ else _] |- _ => destruct (lebP i j);nums
      end;
      repeat match goal with
      | E:context[z (_+_)%uint63] |- _ => rewrite add_spec in E; nums; rewrite Z.mod_small in E by lia
      end;
      repeat match goal with
      | |- context[if (?i =? ?j)%nat then _ else _] => destruct (Nat.eqb_spec i j); try lia
      | |- context[if (?i <=? ?j)%nat then _ else _] => destruct (Nat.leb_spec i j); try lia
      end; try exact I.
      all: apply next in H; [unfold ok in H; revert H;uint;intro H;applys_eq H;lia|uint;lia].
Qed.
Definition batch st :=
  match st with Some (a,b,c) => run 1024 a b c | None => None end.
Local Opaque run.

Lemma batches n st :
  valid 0 (N.iter n batch st) -> valid (Z.of_N n * 1024) st.
Proof.
  revert st. induction n using N.peano_ind; intro st; [exact (fun p => p)|].
  rewrite N.iter_succ_r, N2Z.inj_succ.
  intro H. apply IHn in H. destruct st as [[[a b] c]|]; [|exact I].
  replace (Z.succ (Z.of_N n)*1024) with (Z.of_nat 1024+Z.of_N n*1024) by lia.
  apply run_spec; [lia|exact H].
Qed.

Lemma sound n : 4 + 8192 * Z.of_N n < W -> check n = true -> halts tm c0.
Proof.
  intros L H. unfold check in H.
  pose proof (batches n (Some (3,0,1))%uint63) as F.
  unfold batch in F. destruct (N.iter _ _ _) as [v|]; [discriminate|].
  specialize (F I). cbn [valid] in F. nums.
  eapply halts_evstep; [apply F;lia|exact start].
Qed.
Local Transparent run.
End Fast.

Theorem halt : halts tm c0.
Proof. apply (Fast.sound 45000000%N); [lia|native_check_eq]. Qed.
End TM40.
Print Assumptions TM40.halt.
