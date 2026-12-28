(* Completed machines from cubic.txt: TM1, TM17, TM18, TM39, TM41, TM49.
   Five halt proofs and one nonhalt proof. TM17 and TM18 share their one
   long computation. Only BusyCoq and standard-library dependencies. *)
From BusyCoq Require Import Individual62 ES_v3 Eqb Helper.
From BusyCoq Require BigUint.
Require Import ZifyNat ZifyN ZifyUint63 ZArith Lia String List NArith.
Require Uint63.
Open Scope sym.

Module Cubic1718.
Close Scope sym.
Inductive Frame (A : Type) :=
| FS (l : list (A*Sym)) (a b : A) (r : list A)
| FU (l : list (A*Sym)) (b : A) (r : list A)
| FT (l : list (A*Sym)) (a b : A) (r : list A)
| FY (l : list (A*Sym)) (a b : A) (r : list A).
Arguments FS {A}.
Arguments FU {A}.
Arguments FT {A}.
Arguments FY {A}.

Definition pad (x : Frame nat) :=
  match x with
  | FS l a b r => FS l a b (r++[0])
  | FU l b r => FU l b (r++[0])
  | FT l a b r => FT l a b (r++[0])
  | FY l a b r => FY l a b (r++[0])
  end.
Inductive Step : Frame nat -> Frame nat -> Prop :=
| Incs n l a b r : Step (FS l a (n*2+b) r) (FS l (a+n) b r)
| S0 l a c r : Step (FS l (1+a) 0 (c::r)) (FU l (a*2) ((2+c)::r))
| S000 l n c r : Step (FS ((n,0%sym)::l) 0 0 (c::r)) (FU l (n*2+2+c) r)
| S001 l n c r : Step (FS ((n,1%sym)::l) 0 0 (c::r))
    (FS ((0,0%sym)::(n,0%sym)::l) 0 c r)
| S00nil c r : Step (FS [] 0 0 (c::r)) (FU [] (2+c) r)
| S1 l a c r : Step (FS l a 1 (c::r)) (FY ((0,1%sym)::(a,1%sym)::l) 0 c r)
| U0 l n b r : Step (FU ((n,0%sym)::l) b r) (FT l n b r)
| U1 l n b r : Step (FU ((n,1%sym)::l) b r) (FU l (n*2) (b::r))
| Unil b r : Step (FU [] b r) (FT [] 0 b r)
| Tpos l a b r : Step (FT l (1+a) b r) (FY ((a,1%sym)::l) 1 b r)
| T00 l n b r : Step (FT ((n,0%sym)::l) 0 b r) (FY l (1+n) b r)
| T01 l n b r : Step (FT ((n,1%sym)::l) 0 b r) (FU l (n*2+2+b) r)
| Tnil b r : Step (FT [] 0 b r) (FY [] 1 b r)
| Y0 l a c r : Step (FY l a 0 (c::r)) (FU l (a*2+1+c) r)
| Y2 l a b r : Step (FY l a (2+b) r) (FS ((0,0%sym)::(a,0%sym)::l) 0 b r)
| Y10 l a c r : Step (FY l a 1 (0::c::r)) (FY ((a,0%sym)::l) 1 c r)
| TReturnPos l a b r : Step (FT l (1+a) (2+b) r)
    (FS ((0,0%sym)::(1,0%sym)::(a,1%sym)::l) 0 b r)
| TReturn00 l n b r : Step (FT ((n,0%sym)::l) 0 (2+b) r)
    (FS ((0,0%sym)::(1+n,0%sym)::l) 0 b r)
| TReturnNil b r : Step (FT [] 0 (2+b) r) (FS [(0,0%sym);(1,0%sym)] 0 b r)
| S1Return l a b r : Step (FS l a 1 ((2+b)::r))
    (FS ((0,0%sym)::(0,0%sym)::(0,1%sym)::(a,1%sym)::l) 0 b r)
| S000Return l n k c r : Step (FS ((n,0%sym)::(1+k,0%sym)::l) 0 0 (c::r))
    (FS ((0,0%sym)::(1,0%sym)::(k,1%sym)::l) 0 (n*2+c) r)
| Loops n l v b c r : Step (FS ((0,0%sym)::(v,0%sym)::l) 0 (n*4+b*2) (c::r))
    (FS ((0,0%sym)::(v+n,0%sym)::l) 0 (b*2) ((n*2+c)::r))
| Rpad x : Step x (pad x).

Definition Halt (x : Frame nat) :=
  match x with FY _ _ 1 ((S _)::_) => True | _ => False end.
Inductive Reach : Frame nat -> Frame nat -> Prop :=
| Reach_refl x : Reach x x
| Reach_step x y z : Step x y -> Reach y z -> Reach x z.
Definition Term x := exists y, Reach x y /\ Halt y.

Fixpoint left_mass (l : list (nat*Sym)) :=
  match l with [] => 0 | (n,_)::l => 2*n+1+left_mass l end.
Fixpoint right_mass (r : list nat) :=
  match r with [] => 0 | n::r => n+1+right_mass r end.
Definition mass (x : Frame nat) :=
  match x with
  | FS l a b r | FY l a b r => left_mass l+2*a+b+right_mass r
  | FU l b r => left_mass l+b+right_mass r
  | FT l a b r => left_mass l+2*a+b+right_mass r+1
  end.
Lemma right_mass_pad r : right_mass (r++[0]) = right_mass r+1.
Proof. induction r; cbn; lia. Qed.
Lemma mass_pad x : mass (pad x) = mass x+1.
Proof. destruct x; cbn [pad mass]; rewrite right_mass_pad; lia. Qed.
Lemma Step_mass x y : Step x y -> mass y <= mass x+1.
Proof. intro H; destruct H; cbn [mass left_mass right_mass]; try lia; rewrite mass_pad; lia. Qed.

Fixpoint check {C : Type} (next : C -> C) (stop : C -> bool) (fuel : nat) (x : C) :=
  if stop x then true else match fuel with 0 => false | S n => check next stop n (next x) end.
Definition seed17 : Frame nat := FY [] 1 0 [].
Definition seed18 : Frame nat := FY [(0,1%sym)] 0 0 [].
Definition join : Frame nat := FS [(0,0%sym);(2,0%sym)] 0 0 [0;4208].
End Cubic1718.

Module Cubic1718Uint63.
Import Cubic1718 PrimInt63.
Close Scope sym.
Notation int := PrimInt63.int.
Local Infix "+" := Uint63.add : uint63_scope.
Local Infix "-" := Uint63.sub : uint63_scope.
Local Infix "*" := Uint63.mul : uint63_scope.
Local Infix "/" := Uint63.div : uint63_scope.
Local Infix "mod" := Uint63.mod (at level 40, no associativity) : uint63_scope.
Local Infix "=?" := Uint63.eqb (at level 70, no associativity) : uint63_scope.
Local Infix "<=?" := Uint63.leb (at level 70, no associativity) : uint63_scope.
Definition state := Frame int.
Definition to_nat (x : int) := Z.to_nat (Uint63.to_Z x).
Definition read_left := map (fun p : int*Sym => (to_nat (fst p), snd p)).
Definition read_right := map to_nat.
Definition read (x : state) : Frame nat :=
  match x with
  | FS l a b r => FS (read_left l) (to_nat a) (to_nat b) (read_right r)
  | FU l b r => FU (read_left l) (to_nat b) (read_right r)
  | FT l a b r => FT (read_left l) (to_nat a) (to_nat b) (read_right r)
  | FY l a b r => FY (read_left l) (to_nat a) (to_nat b) (read_right r)
  end.

Local Open Scope uint63_scope.
Definition return_y l a b r : state :=
  if 2 <=? b then FS ((0,0%sym)::(a,0%sym)::l) 0 (b-2) r else FY l a b r.
Definition tick_t l a b r : state :=
  if a =? 0 then
    match l with
    | [] => return_y [] 1 b r
    | (n,0%sym)::l => return_y l (1+n) b r
    | (n,1%sym)::l => FU l (n*2+2+b) r
    end
  else return_y ((a-1,1%sym)::l) 1 b r.
Definition tick_s0 l a c r : state :=
  if a =? 0 then
    match l with
    | [] => FU [] (2+c) r
    | (n,1%sym)::l => FS ((0,0%sym)::(n,0%sym)::l) 0 c r
    | (n,0%sym)::l =>
      match l with
      | (m,0%sym)::l' =>
        if m =? 0 then FU l (n*2+2+c) r else
          FS ((0,0%sym)::(1,0%sym)::(m-1,1%sym)::l') 0 (n*2+c) r
      | _ => FU l (n*2+2+c) r
      end
    end
  else FU l ((a-1)*2) ((2+c)::r).
Definition tick_s l a b c r : state :=
  let a' := a+b/2 in
  if b mod 2 =? 0 then tick_s0 l a' c r
  else if 2 <=? c then
    FS ((0,0%sym)::(0,0%sym)::(0,1%sym)::(a',1%sym)::l) 0 (c-2) r
  else FY ((0,1%sym)::(a',1%sym)::l) 0 c r.
Definition tick (x : state) : state :=
  match x with
  | FS l a b [] => FS l a b [0]
  | FS l a b (c::r) =>
    match l with
    | (z,0%sym)::(v,0%sym)::l' =>
      if (if a =? 0 then if z =? 0 then
            if 4 <=? b then b mod 2 =? 0 else false
          else false else false) then
        let n := b/4 in
        FS ((0,0%sym)::(v+n,0%sym)::l') 0 (b mod 4) ((n*2+c)::r)
      else tick_s l a b c r
    | _ => tick_s l a b c r
    end
  | FU [] b r => FT [] 0 b r
  | FU ((n,0%sym)::l) b r => FT l n b r
  | FU ((n,1%sym)::l) b r => FU l (n*2) (b::r)
  | FT l a b r => tick_t l a b r
  | FY l a b r =>
    if b =? 0 then
      match r with [] => FY l a b [0] | c::r => FU l (a*2+1+c) r end
    else if b =? 1 then
      match r with
      | [] => FY l a b [0]
      | c::r' => if c =? 0 then
          match r' with
          | [] => FY l a b [c;0]
          | d::r'' => FY ((a,0%sym)::l) 1 d r''
          end
        else x
      end
    else return_y l a b r
  end.
Definition stop (x : state) :=
  match x with FY _ _ b (c::_) => andb (b =? 1) (negb (c =? 0)) | _ => false end.
Local Close Scope uint63_scope.

Lemma eqb_nat a b : (a =? b)%uint63 = (to_nat a =? to_nat b)%nat.
Proof. rewrite ZifyUint63.eqb_eq; unfold to_nat; lia. Qed.
Lemma leb_nat a b : (a <=? b)%uint63 = (to_nat a <=? to_nat b)%nat.
Proof. rewrite ZifyUint63.leb_le; unfold to_nat; lia. Qed.
Lemma add_nat a b : to_nat a+to_nat b < 2^63 ->
  to_nat (a+b)%uint63 = to_nat a+to_nat b.
Proof. unfold to_nat; rewrite Uint63.add_spec; unfold Uint63.wB, Uint63.size; intros; rewrite Z.mod_small; lia. Qed.
Lemma mul_nat a b : to_nat a*to_nat b < 2^63 ->
  to_nat (a*b)%uint63 = to_nat a*to_nat b.
Proof. unfold to_nat; rewrite Uint63.mul_spec; unfold Uint63.wB, Uint63.size; intros; rewrite Z.mod_small; lia. Qed.
Lemma sub_nat a b : to_nat b <= to_nat a ->
  to_nat (a-b)%uint63 = to_nat a-to_nat b.
Proof. unfold to_nat; rewrite Uint63.sub_spec; unfold Uint63.wB, Uint63.size; intros; rewrite Z.mod_small; lia. Qed.
Lemma div_nat a b : to_nat (a/b)%uint63 = to_nat a/to_nat b.
Proof. unfold to_nat; rewrite Uint63.div_spec, Z2Nat.inj_div; lia. Qed.
Lemma mod_nat a b : to_nat (a mod b)%uint63 = to_nat a mod to_nat b.
Proof. unfold to_nat; rewrite Uint63.mod_spec, Z2Nat.inj_mod; lia. Qed.

Lemma n0 : to_nat 0%uint63 = 0. Proof. reflexivity. Qed.
Lemma n1 : to_nat 1%uint63 = 1. Proof. reflexivity. Qed.
Lemma n2 : to_nat 2%uint63 = 2. Proof. reflexivity. Qed.
Lemma n4 : to_nat 4%uint63 = 4. Proof. reflexivity. Qed.
#[local] Hint Rewrite n0 n1 n2 n4 : uint_const.

Ltac arith := autorewrite with uint_const in *; lia.
Ltac uint :=
  repeat first [rewrite add_nat by uint | rewrite mul_nat by uint | rewrite sub_nat by uint
    | rewrite div_nat | rewrite mod_nat | progress autorewrite with uint_const]; try lia.
Ltac tests :=
  repeat first [rewrite eqb_nat | rewrite leb_nat]; autorewrite with uint_const;
  repeat match goal with
  | |- context[if Nat.eqb ?a ?b then _ else _] => destruct (Nat.eqb_spec a b)
  | |- context[if Nat.leb ?a ?b then _ else _] => destruct (Nat.leb_spec a b)
  end.

Lemma Reach_one x y : Step x y -> Reach x y.
Proof. intros; eapply Reach_step; [eassumption|constructor]. Qed.
Lemma Reach_trans x y z : Reach x y -> Reach y z -> Reach x z.
Proof. intros H; induction H; intros; [assumption|eapply Reach_step; eauto]. Qed.

Ltac unfold_read := cbn [read read_left read_right map fst snd] in *; autorewrite with uint_const in *.
Ltac mass_arith := cbn [mass left_mass right_mass] in *; uint; arith.

Lemma return_y_spec l a b r :
  Reach (read (FY l a b r)) (read (return_y l a b r)) /\
  mass (read (return_y l a b r)) = mass (read (FY l a b r)).
Proof.
  unfold return_y; tests; unfold_read; uint; split.
  - apply Reach_one; applys_eq Y2; f_equal; lia.
  - mass_arith.
  - constructor.
  - reflexivity.
Qed.

Ltac ry_mass :=
  match goal with
  | |- context[mass (read (return_y ?l ?a ?b ?r))] => rewrite (proj2 (return_y_spec l a b r))
  end.
Ltac via_y rule :=
  split; [eapply Reach_trans; [|apply return_y_spec]; unfold_read; cbn [mass left_mass right_mass] in *; uint;
           apply Reach_one; applys_eq rule; f_equal; lia
         |ry_mass; unfold_read; mass_arith].

Lemma tick_t_spec l a b r : mass (read (FT l a b r))+1 < 2^60 ->
  Reach (read (FT l a b r)) (read (tick_t l a b r)) /\
  mass (read (tick_t l a b r)) <= mass (read (FT l a b r))+1.
Proof.
  intros H; unfold tick_t; tests.
  - destruct l as [|[n t] l].
    + via_y Tnil.
    + destruct t.
      * via_y T00.
      * unfold_read; cbn [mass left_mass right_mass] in H; uint; split.
        -- apply Reach_one; applys_eq T01; f_equal; lia.
        -- mass_arith.
  - via_y Tpos.
Qed.

Ltac direct rule :=
  unfold_read; cbn [mass left_mass right_mass] in *; uint; split;
    [apply Reach_one; applys_eq rule; repeat f_equal; lia|mass_arith].

Lemma tick_s0_spec l a c r : mass (read (FS l a 0%uint63 (c::r)))+1 < 2^60 ->
  Reach (read (FS l a 0%uint63 (c::r))) (read (tick_s0 l a c r)) /\
  mass (read (tick_s0 l a c r)) <= mass (read (FS l a 0%uint63 (c::r)))+1.
Proof.
  intros H; unfold tick_s0; tests.
  - destruct l as [|[n t] l].
    + direct S00nil.
    + destruct t.
      * destruct l as [|[m t] l].
        -- direct S000.
        -- destruct t; tests.
           ++ direct S000.
           ++ direct (S000Return (read_left l) (to_nat n) (to_nat m-1) (to_nat c) (read_right r)).
           ++ direct S000.
      * direct S001.
  - direct S0.
Qed.

Lemma tick_s_spec l a b c r : mass (read (FS l a b (c::r)))+1 < 2^60 ->
  Reach (read (FS l a b (c::r))) (read (tick_s l a b c r)) /\
  mass (read (tick_s l a b c r)) <= mass (read (FS l a b (c::r)))+1.
Proof.
  intros H; set (a' := (a+b/2)%uint63).
  assert (Ha : to_nat a' = to_nat a+to_nat b/2).
  { unfold a'; unfold_read; cbn [mass left_mass right_mass] in H; uint. }
  unfold tick_s; fold a'; rewrite eqb_nat, mod_nat; autorewrite with uint_const.
  destruct (Nat.eqb_spec (to_nat b mod 2) 0) as [Eb|Eb].
  - assert (HM : mass (read (FS l a' 0%uint63 (c::r))) = mass (read (FS l a b (c::r)))).
    { unfold_read; mass_arith. }
    destruct (tick_s0_spec l a' c r ltac:(rewrite HM; assumption)) as [Hr Hm].
    split.
    + eapply Reach_trans; [|apply Hr]. unfold_read.
      apply Reach_one; applys_eq (Incs (to_nat b/2) (read_left l) (to_nat a) 0 (to_nat c::read_right r));
        repeat f_equal; lia.
    + rewrite HM in Hm; assumption.
  - assert (Eone : to_nat b mod 2 = 1) by lia.
    tests; unfold_read; cbn [mass left_mass right_mass] in H; uint; split.
    + eapply Reach_step with (y := FS (read_left l) (to_nat a') 1 (to_nat c::read_right r)).
      * applys_eq (Incs (to_nat b/2) (read_left l) (to_nat a) 1 (to_nat c::read_right r)); repeat f_equal; lia.
      * apply Reach_one; applys_eq S1Return; repeat f_equal; lia.
    + mass_arith.
    + eapply Reach_step with (y := FS (read_left l) (to_nat a') 1 (to_nat c::read_right r)).
      * applys_eq (Incs (to_nat b/2) (read_left l) (to_nat a) 1 (to_nat c::read_right r)); repeat f_equal; lia.
      * apply Reach_one, S1.
    + mass_arith.
Qed.

Lemma stop_sound x : stop x = true -> Halt (read x).
Proof.
  destruct x as [l a b r|l b r|l a b r|l a b r]; try discriminate.
  destruct r as [|c r]; [discriminate|].
  unfold stop; rewrite Bool.andb_true_iff; intros [Hb Hc].
  rewrite eqb_nat in Hb, Hc; autorewrite with uint_const in *.
  apply Nat.eqb_eq in Hb; apply Bool.negb_true_iff in Hc; apply Nat.eqb_neq in Hc.
  unfold_read; unfold Halt; rewrite Hb.
  destruct (to_nat c); [lia|trivial].
Qed.

Lemma loops_spec l a z v b c r :
  to_nat a = 0 -> to_nat z = 0 -> to_nat b mod 2 = 0 ->
  mass (read (FS ((z,0%sym)::(v,0%sym)::l) a b (c::r)))+1 < 2^60 ->
  let y := FS ((0%uint63,0%sym)::((v+b/4)%uint63,0%sym)::l) 0%uint63
    (b mod 4)%uint63 (((b/4)*2+c)%uint63::r) in
  Reach (read (FS ((z,0%sym)::(v,0%sym)::l) a b (c::r))) (read y) /\
  mass (read y) <= mass (read (FS ((z,0%sym)::(v,0%sym)::l) a b (c::r)))+1.
Proof.
  intros Ha Hz Hb H; cbn zeta; unfold_read; cbn [mass left_mass right_mass] in H; uint; split.
  - apply Reach_one; applys_eq (Loops (to_nat b/4) (read_left l) (to_nat v)
      ((to_nat b mod 4)/2) (to_nat c) (read_right r));
      repeat first [solve [lia] | progress f_equal].
  - mass_arith.
Qed.

Ltac padding := split; [apply Reach_one, Rpad|unfold_read; mass_arith].

Lemma tick_spec x : mass (read x)+1 < 2^60 ->
  Reach (read x) (read (tick x)) /\ mass (read (tick x)) <= mass (read x)+1.
Proof.
  intros H; destruct x as [l a b r|l b r|l a b r|l a b r].
  - destruct r as [|c r]; [cbn [tick]; padding|].
    destruct l as [|[z t] l]; [apply tick_s_spec; assumption|].
    destruct t; [|apply tick_s_spec; assumption].
    destruct l as [|[v t] l]; [apply tick_s_spec; assumption|].
    destruct t; [|apply tick_s_spec; assumption].
    cbn [tick]; tests; try (apply tick_s_spec; assumption).
    apply loops_spec; try assumption.
    rewrite mod_nat, n2 in *; assumption.
  - destruct l as [|[n t] l]; cbn [tick].
    + direct Unil.
    + destruct t; [direct U0|direct U1].
  - apply tick_t_spec; assumption.
  - cbn [tick]; rewrite eqb_nat, n0; destruct (Nat.eqb_spec (to_nat b) 0).
    + destruct r as [|c r]; [padding|direct Y0].
    + rewrite eqb_nat, n1; destruct (Nat.eqb_spec (to_nat b) 1).
      * destruct r as [|c r]; [padding|].
        rewrite eqb_nat, n0; destruct (Nat.eqb_spec (to_nat c) 0).
        -- destruct r as [|d r]; [padding|direct Y10].
        -- split; [constructor|lia].
      * destruct (return_y_spec l a b r); split; [assumption|lia].
Qed.

(* A batch always performs its first tick, including on FS. Later FS frames
   return immediately; exhausting the small internal fuel is not a halt. *)
Fixpoint resume (fuel : nat) (x : state) : state :=
  match fuel with
  | 0 => x
  | S n => if stop x then x else
      match x with FS _ _ _ _ => x | _ => resume n (tick x) end
  end.
Definition next x := if stop x then x else resume 15 (tick x).
Definition run := check next stop.

Lemma resume_spec fuel x : mass (read x)+fuel < 2^60 ->
  Reach (read x) (read (resume fuel x)) /\ mass (read (resume fuel x)) <= mass (read x)+fuel.
Proof.
  revert x; induction fuel; intros x H; cbn [resume].
  - split; [constructor|lia].
  - destruct (stop x); [split; [constructor|lia]|].
    destruct (tick_spec x ltac:(lia)) as [Hr Hm].
    destruct (IHfuel (tick x) ltac:(lia)) as [Hrr Hmm].
    destruct x; split; try apply Reach_refl; try lia;
      eapply Reach_trans; eauto.
Qed.

Lemma next_spec x : mass (read x)+16 < 2^60 ->
  Reach (read x) (read (next x)) /\ mass (read (next x)) <= mass (read x)+16.
Proof.
  intros H; unfold next; destruct (stop x); [split; [constructor|lia]|].
  destruct (tick_spec x ltac:(lia)) as [Hr Hm].
  destruct (resume_spec 15 (tick x) ltac:(lia)) as [Hrr Hmm].
  split; [eapply Reach_trans; eauto|lia].
Qed.

End Cubic1718Uint63.

Module Cubic1718Prefixes.
Import Cubic1718 Cubic1718Uint63 PrimInt63.
Close Scope sym.
Fixpoint advance (fuel : nat) (x : state) :=
  match fuel with 0 => x | S n => advance n (next x) end.
Lemma advance_spec fuel x : mass (read x)+16*fuel < 2^60 ->
  Reach (read x) (read (advance fuel x)) /\
  mass (read (advance fuel x)) <= mass (read x)+16*fuel.
Proof.
  revert x; induction fuel; intros x H; cbn [advance].
  - split; [constructor|lia].
  - destruct (next_spec x ltac:(lia)) as [Hr Hm].
    destruct (IHfuel (next x) ltac:(lia)) as [Hrr Hmm].
    split; [eapply Reach_trans; eauto|lia].
Qed.

Definition start17 : state := FY [] 1%uint63 0%uint63 [].
Definition start18 : state := FY [(0%uint63,1%sym)] 0%uint63 0%uint63 [].
Definition common : state :=
  FS [(0%uint63,0%sym);(2%uint63,0%sym)] 0%uint63 0%uint63 [0%uint63;4208%uint63].

Lemma read_start17 : read start17 = seed17.
Proof. reflexivity. Qed.
Lemma read_start18 : read start18 = seed18.
Proof. reflexivity. Qed.
Lemma read_common : read common = join.
Proof. vm_compute; reflexivity. Qed.

Lemma prefix17_compute : advance 11660 start17 = common.
Proof. vm_compute; reflexivity. Qed.
Lemma prefix18_compute : advance 11759 start18 = common.
Proof. vm_compute; reflexivity. Qed.

Lemma prefix17_sound : Reach seed17 join.
Proof.
  destruct (advance_spec 11660 start17 ltac:(change (2+16*(116*100+60) < 2^60); lia)) as [H _].
  rewrite prefix17_compute, read_start17, read_common in H; assumption.
Qed.
Lemma prefix18_sound : Reach seed18 join.
Proof.
  destruct (advance_spec 11759 start18 ltac:(change (1+16*(117*100+59) < 2^60); lia)) as [H _].
  rewrite prefix18_compute, read_start18, read_common in H; assumption.
Qed.

(* The large external fuel is binary N. Only a constant 1000-next block
   uses nat; N.to_nat and the 2^60 bound occur exclusively in proofs. *)
Definition block_next (s : state*N) : (state*N)+unit :=
  let '(x,budget) := s in
  if stop x then inr tt else
  match budget with
  | N0 => inl s
  | Npos _ => inl (advance 1000 x, N.pred budget)
  end.
Definition checkN (blocks : N) (x : state) :=
  match N_iter_until block_next (inl (x,blocks)) (N.succ blocks) with
  | inl _ => false | inr _ => true
  end.

Theorem checkN_sound blocks x : mass (read x)+(16*1000)*N.to_nat blocks < 2^60 ->
  checkN blocks x = true -> Term (read x).
Proof.
  intros H.
  assert (HI : match N_iter_until block_next (inl (x,blocks)) (N.succ blocks) with
    | inl (y,budget) => Reach (read x) (read y) /\
        mass (read y)+(16*1000)*N.to_nat budget < 2^60
    | inr _ => Term (read x)
    end).
  { eapply N_iter_until_spec with
      (P := fun s => let '(y,budget) := s in Reach (read x) (read y) /\
        mass (read y)+(16*1000)*N.to_nat budget < 2^60).
    - intros [y budget] [Hr Hm]; unfold block_next; destruct (stop y) eqn:E.
      + exists (read y); split; [apply Hr|apply stop_sound, E].
      + destruct budget as [|p]; [split; assumption|].
        destruct (advance_spec 1000 y ltac:(lia)) as [Hrr Hmm].
        split; [eapply Reach_trans; eauto|lia].
    - split; [constructor|assumption]. }
  unfold checkN; destruct (N_iter_until block_next (inl (x,blocks)) (N.succ blocks))
    as [[y budget]|u]; [discriminate|intros _; assumption].
Qed.

Lemma common_mass : mass (read common) = 4216.
Proof. vm_compute; reflexivity. Qed.
Lemma result_budget blocks : (blocks <= 10000000)%N ->
  mass (read common)+(16*1000)*N.to_nat blocks < 2^60.
Proof. intros H; rewrite common_mass; lia. Qed.
Definition result := checkN 10000000%N common.
Opaque checkN.
Lemma result_sound : result = true -> Term join.
Proof.
  intros H; rewrite <- read_common; apply (checkN_sound 10000000%N common).
  - apply result_budget, N.le_refl.
  - fold result; assumption.
Qed.
(* The sole long calculation: 10^7 blocks, each at most 1000 next calls.
   The explicit halt predicate is tested even after the final block. *)
Transparent checkN.
Lemma common_check : result = true.
Proof. Helper.native_check_eq. Time Qed.
Opaque checkN result.
End Cubic1718Prefixes.

Module TM17.
Import Cubic1718 Cubic1718Uint63 Cubic1718Prefixes.
Open Scope sym.
Definition tm := Eval compute in (TM_from_str "1RB0RE_0RC---_1LD0RA_0LA0LD_1LC1RF_1RC0RE").
Notation "c -->* c'" := (c -[ tm ]->* c') (at level 40).
Fixpoint LC (l:list (nat*Sym)) := match l with []=>0inf | (n,t)::l=>LC l <* <[1;0]^^n <* [t] end.
Fixpoint RC r := match r with []=>0inf | n::r=>[0] *> [1]^^n *> RC r end.
Definition S l a b r := LC l <* <[1;0]^^a {{E}}> [1]^^b *> RC r.
Definition U l b r := LC l <{{D}} [1]^^b *> RC r.
Definition T l a b r := LC l <* <[1;0]^^a <{{A}} [0] *> [1]^^b *> RC r.
Definition Y l a b r := LC l <* <[1;0]^^a {{C}}> [1]^^b *> RC r.
Definition W l a b r := LC l <* <[1;0]^^a {{A}}> [1]^^b *> RC r.
Close Scope sym.
Lemma Rblank r: RC r = RC (r++[0]).
Proof. induction r; cbn; [rewrite <- const_unfold; reflexivity|now rewrite <- IHr]. Qed.
Lemma Inc l a b r: S l a (2+b) r -->* S l (1+a) b r.
Proof. es. Qed.
Lemma Incs n l a b r: S l a (n*2+b) r -->* S l (a+n) b r.
Proof. gen a b. ind n Inc. Qed.
Lemma S0 l a c r: S l (1+a) 0 (c::r) -->* U l (a*2) ((2+c)::r).
Proof. es. Qed.
Lemma S000 l n c r: S ((n,0%sym)::l) 0 0 (c::r) -->* U l (n*2+2+c) r.
Proof. es. Qed.
Lemma S001 l n c r: S ((n,1%sym)::l) 0 0 (c::r) -->* W ((n,0%sym)::l) 0 (1+c) r.
Proof. es. Qed.
Lemma S00nil c r: S [] 0 0 (c::r) -->* U [] (2+c) r.
Proof. es. Qed.
Lemma S1 l a c r: S l a 1 (c::r) -->* Y ((0,1%sym)::(a,1%sym)::l) 0 c r.
Proof. es. Qed.
Lemma U0 l n b r: U ((n,0%sym)::l) b r -->* T l n b r.
Proof. es. Qed.
Lemma U1 l n b r: U ((n,1%sym)::l) b r -->* U l (n*2) (b::r).
Proof. es. Qed.
Lemma Unil b r: U [] b r -->* T [] 0 b r.
Proof. es. Qed.
Lemma Tpos l a b r: T l (1+a) b r -->* Y ((a,1%sym)::l) 1 b r.
Proof. es. Qed.
Lemma T00 l n b r: T ((n,0%sym)::l) 0 b r -->* Y l (1+n) b r.
Proof. es. Qed.
Lemma T01 l n b r: T ((n,1%sym)::l) 0 b r -->* S ((n,0%sym)::l) 0 0 (b::r).
Proof. es. Qed.
Lemma Tnil b r: T [] 0 b r -->* Y [] 1 b r.
Proof. es. Qed.
Lemma Y0 l a c r: Y l a 0 (c::r) -->* U l (a*2+1+c) r.
Proof. es. Qed.
Lemma Y1 l a b r: Y l a (1+b) r -->* W ((a,0%sym)::l) 0 b r.
Proof. es. Qed.
Lemma W1 l a b r: W l a (1+b) r -->* S ((a,0%sym)::l) 0 b r.
Proof. es. Qed.
Lemma W00 l a c r: W l a 0 (0::c::r) -->* Y l (1+a) c r.
Proof. es. Qed.
Lemma HW01 l a c r: halts tm (W l a 0 ((1+c)::r)).
Proof. unfold W, RC; cbn; esx. Qed.
(* Paired right return. These eliminate transient Y/W and T frames. *)
Lemma Return2 l a b r: Y l a (2+b) r -->*
  S ((0,0%sym)::(a,0%sym)::l) 0 b r.
Proof. follow (Y1 l a (1+b) r). follow (W1 ((a,0%sym)::l) 0 b r). finish. Qed.
Lemma TReturnPos l a b r: T l (1+a) (2+b) r -->*
  S ((0,0%sym)::(1,0%sym)::(a,1%sym)::l) 0 b r.
Proof. follow (Tpos l a (2+b) r). follow (Return2 ((a,1%sym)::l) 1 b r). finish. Qed.
Lemma TReturn00 l n b r: T ((n,0%sym)::l) 0 (2+b) r -->*
  S ((0,0%sym)::(1+n,0%sym)::l) 0 b r.
Proof. follow (T00 l n (2+b) r). follow (Return2 l (1+n) b r). finish. Qed.
Lemma TReturnNil b r: T [] 0 (2+b) r -->* S [(0,0%sym);(1,0%sym)] 0 b r.
Proof. follow (Tnil (2+b) r). follow (Return2 [] 1 b r). finish. Qed.
Lemma S1Return l a b r: S l a 1 ((2+b)::r) -->*
  S ((0,0%sym)::(0,0%sym)::(0,1%sym)::(a,1%sym)::l) 0 b r.
Proof. follow (S1 l a (2+b) r). follow (Return2 ((0,1%sym)::(a,1%sym)::l) 0 b r). finish. Qed.
Lemma S000Return l n m c r: S ((n,0%sym)::(1+m,0%sym)::l) 0 0 (c::r) -->*
  S ((0,0%sym)::(1,0%sym)::(m,1%sym)::l) 0 (n*2+c) r.
Proof.
  follow (S000 ((1+m,0%sym)::l) n c r). follow (U0 l (1+m) (n*2+2+c) r).
  follow (TReturnPos l m (n*2+c) r). finish.
Qed.
Lemma Loop l v b c r: S ((0,0%sym)::(v,0%sym)::l) 0 (4+b*2) (c::r) -->*
  S ((0,0%sym)::(1+v,0%sym)::l) 0 (b*2) ((2+c)::r).
Proof. es. Qed.
Lemma Loops n l v b c r: S ((0,0%sym)::(v,0%sym)::l) 0 (n*4+b*2) (c::r) -->*
  S ((0,0%sym)::(v+n,0%sym)::l) 0 (b*2) ((n*2+c)::r).
Proof.
  gen v c. induction n; intros; [finish|].
  follow (Loop l v (n*2+b) c r). follow (IHn (1+v) (2+c)). finish.
Qed.
Lemma init: c0 -->* W [] 0 0 [].
Proof. finish. Qed.

Lemma S001_17 l n c r : S ((n,1%sym)::l) 0 0 (c::r)
  -[tm]->* S ((0,0%sym)::(n,0%sym)::l) 0 c r.
Proof. follow (S001 l n c r). follow (W1 ((n,0%sym)::l) 0 c r). finish. Qed.
Lemma T01_17 l n b r : T ((n,1%sym)::l) 0 b r
  -[tm]->* U l (n*2+2+b) r.
Proof. follow (T01 l n b r). follow (S000 l n b r). finish. Qed.
Lemma Y10_17 l a c r : Y l a 1 (0::c::r)
  -[tm]->* Y ((a,0%sym)::l) 1 c r.
Proof. follow (Y1 l a 0 (0::c::r)). follow (W00 ((a,0%sym)::l) 0 c r). finish. Qed.
Lemma halt_17 l a c r : halts tm (Y l a 1 ((1+c)::r)).
Proof. eapply halts_evstep; [apply HW01|apply Y1]. Qed.

Definition denote (x : Frame nat) :=
  match x with
  | FS l a b r => S l a b r
  | FU l b r => U l b r
  | FT l a b r => T l a b r
  | FY l a b r => Y l a b r
  end.
Lemma denote_pad x : denote (pad x) = denote x.
Proof.
  destruct x; cbn [pad denote]; unfold S, U, T, Y;
    rewrite <- Rblank; reflexivity.
Qed.
Lemma Step_sound x y : Step x y -> denote x -->* denote y.
Proof.
  intro H; destruct H; cbn [denote];
    try solve [eauto using Incs, S0, S000, S001_17, S00nil, S1, U0, U1, Unil, Tpos, T00, T01_17, Tnil, Y0, Return2, Y10_17, TReturnPos, TReturn00, TReturnNil, S1Return, S000Return, Loops];
    rewrite denote_pad; apply evstep_refl.
Qed.
Lemma Halt_sound x : Halt x -> halts tm (denote x).
Proof.
  destruct x as [l a b r|l b r|l a b r|l a b r]; cbn [Halt]; try tauto.
  destruct b as [|[|b]], r as [|[|c] r]; cbn; try tauto.
  intros _; apply halt_17.
Qed.
Lemma Reach_sound x y : Reach x y -> denote x -->* denote y.
Proof.
  intro H; induction H; [apply evstep_refl|].
  eapply evstep_trans; [apply Step_sound; eassumption|assumption].
Qed.
Lemma seed_sound : c0 -->* denote seed17.
Proof.
  follow init. cbn [denote seed17].
  unfold W at 1; rewrite (Rblank []); cbn [app].
  rewrite (Rblank [0]); apply W00.
Qed.
Theorem halt : halts tm c0.
Proof.
  destruct (result_sound common_check) as [y [Hr Hh]].
  eapply halts_evstep; [apply Halt_sound; apply Hh|].
  follow seed_sound. apply Reach_sound.
  eapply Reach_trans; [apply prefix17_sound|apply Hr].
Qed.
End TM17.

Module TM18.
Import Cubic1718 Cubic1718Uint63 Cubic1718Prefixes.
Open Scope sym.
Definition tm := Eval compute in (TM_from_str "1RB0RF_1LC0RD_0LD0LC_1RE0RF_0RB---_1LB1RA").
Notation "c -->* c'" := (c -[ tm ]->* c') (at level 40).
Fixpoint LC (l:list (nat*Sym)) := match l with []=>0inf | (n,t)::l=>LC l <* <[1;0]^^n <* [t] end.
Fixpoint RC r := match r with []=>0inf | n::r=>[0] *> [1]^^n *> RC r end.
Definition S l a b r := LC l <* <[1;0]^^a {{F}}> [1]^^b *> RC r.
Definition V l b r := LC l <{{C}} [1]^^b *> RC r.
Definition T l a b r := LC l <* <[1;0]^^a <{{D}} [0] *> [1]^^b *> RC r.
Definition W l a b r := LC l <* <[1;0]^^a {{B}}> [1]^^b *> RC r.
Close Scope sym.
Lemma Rblank r: RC r = RC (r++[0]).
Proof. induction r; cbn; [rewrite <- const_unfold; reflexivity|now rewrite <- IHr]. Qed.
Lemma Inc l a b r: S l a (2+b) r -->* S l (1+a) b r.
Proof. es. Qed.
Lemma Incs n l a b r: S l a (n*2+b) r -->* S l (a+n) b r.
Proof. gen a b. ind n Inc. Qed.
Lemma S0 l a c r: S l (1+a) 0 (c::r) -->* V l (a*2) ((2+c)::r).
Proof. es. Qed.
Lemma S000 l n c r: S ((n,0%sym)::l) 0 0 (c::r) -->* V l (n*2+2+c) r.
Proof. es. Qed.
Lemma S001 l n c r: S ((n,1%sym)::l) 0 0 (c::r) -->* S ((0,0%sym)::(n,0%sym)::l) 0 c r.
Proof. es. Qed.
Lemma S00nil c r: S [] 0 0 (c::r) -->* V [] (2+c) r.
Proof. es. Qed.
Lemma S1 l a c r: S l a 1 (c::r) -->* W ((0,1%sym)::(a,1%sym)::l) 0 c r.
Proof. es. Qed.
Lemma V0 l n b r: V ((n,0%sym)::l) b r -->* T l n b r.
Proof. es. Qed.
Lemma V1 l n b r: V ((n,1%sym)::l) b r -->* V l (n*2) (b::r).
Proof. es. Qed.
Lemma Vnil b r: V [] b r -->* T [] 0 b r.
Proof. es. Qed.
Lemma Tpos l a b r: T l (1+a) b r -->* W ((a,1%sym)::l) 1 b r.
Proof. es. Qed.
Lemma T00 l n b r: T ((n,0%sym)::l) 0 b r -->* W l (1+n) b r.
Proof. es. Qed.
Lemma T01 l n b r: T ((n,1%sym)::l) 0 b r -->* V l (n*2+2+b) r.
Proof. es. Qed.
Lemma Tnil b r: T [] 0 b r -->* W [] 1 b r.
Proof. es. Qed.
Lemma W0 l a c r: W l a 0 (c::r) -->* V l (a*2+1+c) r.
Proof. es. Qed.
Lemma W2 l a b r: W l a (2+b) r -->* S ((0,0%sym)::(a,0%sym)::l) 0 b r.
Proof. es. Qed.
Lemma W10 l a c r: W l a 1 (0::c::r) -->* W ((a,0%sym)::l) 1 c r.
Proof. es. Qed.
Lemma HW11 l a c r: halts tm (W l a 1 ((1+c)::r)).
Proof. unfold W, RC; cbn; esx. Qed.
(* Same paired T return as TM17, but W2 replaces Y1 followed by W1. *)
Lemma TReturnPos l a b r: T l (1+a) (2+b) r -->*
  S ((0,0%sym)::(1,0%sym)::(a,1%sym)::l) 0 b r.
Proof. follow (Tpos l a (2+b) r). follow (W2 ((a,1%sym)::l) 1 b r). finish. Qed.
Lemma TReturn00 l n b r: T ((n,0%sym)::l) 0 (2+b) r -->*
  S ((0,0%sym)::(1+n,0%sym)::l) 0 b r.
Proof. follow (T00 l n (2+b) r). follow (W2 l (1+n) b r). finish. Qed.
Lemma TReturnNil b r: T [] 0 (2+b) r -->* S [(0,0%sym);(1,0%sym)] 0 b r.
Proof. follow (Tnil (2+b) r). follow (W2 [] 1 b r). finish. Qed.
Lemma S1Return l a b r: S l a 1 ((2+b)::r) -->*
  S ((0,0%sym)::(0,0%sym)::(0,1%sym)::(a,1%sym)::l) 0 b r.
Proof. follow (S1 l a (2+b) r). follow (W2 ((0,1%sym)::(a,1%sym)::l) 0 b r). finish. Qed.
Lemma S000Return l n m c r: S ((n,0%sym)::(1+m,0%sym)::l) 0 0 (c::r) -->*
  S ((0,0%sym)::(1,0%sym)::(m,1%sym)::l) 0 (n*2+c) r.
Proof.
  follow (S000 ((1+m,0%sym)::l) n c r). follow (V0 l (1+m) (n*2+2+c) r).
  follow (TReturnPos l m (n*2+c) r). finish.
Qed.
Lemma Loop l v b c r: S ((0,0%sym)::(v,0%sym)::l) 0 (4+b*2) (c::r) -->*
  S ((0,0%sym)::(1+v,0%sym)::l) 0 (b*2) ((2+c)::r).
Proof. es. Qed.
Lemma Loops n l v b c r: S ((0,0%sym)::(v,0%sym)::l) 0 (n*4+b*2) (c::r) -->*
  S ((0,0%sym)::(v+n,0%sym)::l) 0 (b*2) ((n*2+c)::r).
Proof.
  gen v c. induction n; intros; [finish|].
  follow (Loop l v (n*2+b) c r). follow (IHn (1+v) (2+c)). finish.
Qed.
Lemma init: c0 -->* W [(0,1%sym)] 0 0 [].
Proof. es. Qed.

Definition denote (x : Frame nat) :=
  match x with
  | FS l a b r => S l a b r
  | FU l b r => V l b r
  | FT l a b r => T l a b r
  | FY l a b r => W l a b r
  end.
Lemma denote_pad x : denote (pad x) = denote x.
Proof.
  destruct x; cbn [pad denote]; unfold S, V, T, W;
    rewrite <- Rblank; reflexivity.
Qed.
Lemma Step_sound x y : Step x y -> denote x -->* denote y.
Proof.
  intro H; destruct H; cbn [denote];
    try solve [eauto using Incs, S0, S000, S001, S00nil, S1, V0, V1, Vnil, Tpos, T00, T01, Tnil, W0, W2, W10, TReturnPos, TReturn00, TReturnNil, S1Return, S000Return, Loops];
    rewrite denote_pad; apply evstep_refl.
Qed.
Lemma Halt_sound x : Halt x -> halts tm (denote x).
Proof.
  destruct x as [l a b r|l b r|l a b r|l a b r]; cbn [Halt]; try tauto.
  destruct b as [|[|b]], r as [|[|c] r]; cbn; try tauto.
  intros _; apply HW11.
Qed.
Lemma Reach_sound x y : Reach x y -> denote x -->* denote y.
Proof.
  intro H; induction H; [apply evstep_refl|].
  eapply evstep_trans; [apply Step_sound; eassumption|assumption].
Qed.
Lemma seed_sound : c0 -->* denote seed18.
Proof.
  apply init.
Qed.
Theorem halt : halts tm c0.
Proof.
  destruct (result_sound common_check) as [y [Hr Hh]].
  eapply halts_evstep; [apply Halt_sound; apply Hh|].
  follow seed_sound. apply Reach_sound.
  eapply Reach_trans; [apply prefix18_sound|apply Hr].
Qed.
End TM18.


