From BusyCoq Require Import Individual62 PR100RunShared.
From Coq Require Import List NArith ZArith Lia Ring.

Module ShiftScan.
Import ListNotations Engine.
Local Close Scope sym_scope.
Local Open Scope N_scope.

(* A row of weight h and length c contributes c to the mass, h*c to
   the cost. In the next sweep most rows have weight h+2 and about
   half their previous length. Store the predicted weights directly. *)
Definition rows := list (N*N).
Definition budget := (Z*Z)%type.
Definition inc (h:N) (d:Z) (b:budget) :=
  let '(m,q) := b in ((d+m)%Z, (Z.of_N h*d+q)%Z).
Definition zero : budget := (0%Z,0%Z).

Fixpoint total (xs:rows) : budget :=
  match xs with
  | [] => zero
  | (h,c)::xs => inc h (Z.of_N c) (total xs)
  end.

Definition delta c d : Z :=
  let x := N.div2 c in
  let e := if N.odd c then 1%Z else 0%Z in
  if x =? d then (-e)%Z else
  if N.pred x =? d then (-2-e)%Z
  else if N.succ x =? d then (2-e)%Z
  else (2*Z.of_N d-Z.of_N c)%Z.

Fixpoint adjust (fuel:nat) (xs ys:rows) : budget :=
  let full := fun _ : unit =>
    let '(m,q) := total xs in let '(n,r) := total ys in
    ((2*n-m)%Z,(2*r-q)%Z) in
  match fuel,xs,ys with
  | S k,(h,c)::us,(g,d)::vs =>
    match N.compare h g with
    | Lt => inc h (-Z.of_N c) (adjust k us ys)
    | Eq => inc h (delta c d) (adjust k us vs)
    | Gt => inc g (2*Z.of_N d) (adjust k xs vs)
    end
  | _,_,_ => full tt
  end.

Definition shift (ys:rows) := map (fun '(h,c) => (h+2,c)) ys.
Definition cache := (rows*budget)%type.
Definition valid (b:cache) := snd b = total (fst b).

(* adjust computes twice the new totals minus the stored ones. Empty
   sweeps are frequent between long sweeps; keep the prediction then. *)
Definition refresh (b:cache) (ys:rows) :=
  match ys with
  | [] => (b,0)
  | _ =>
    let '(xs,(m,q)) := b in
    let '(dm,dq) := adjust (length xs + length ys) xs ys in
    let n := Z.div2 (m+dm) in let r := Z.div2 (q+dq) in
    ((shift ys,(n,(r+2*n)%Z)),Z.to_N r)
  end.

Lemma delta_eq c d : delta c d = (2*Z.of_N d-Z.of_N c)%Z.
Proof.
  unfold delta. pose proof (N.div2_odd c) as H.
  destruct (N.odd c); cbn [N.b2n] in H;
  repeat match goal with
  | |- context [if ?x =? ?y then _ else _] => destruct (N.eqb_spec x y)
  end; lia.
Qed.

Lemma adjust_eq k xs ys :
  adjust k xs ys =
    let '(m,q) := total xs in let '(n,r) := total ys in
    ((2*n-m)%Z,(2*r-q)%Z).
Proof.
  revert xs ys. induction k as [|k IH]; [reflexivity|].
  intros [|[h c] us] [|[g d] vs]; try reflexivity.
  cbn [adjust]. destruct (N.compare_spec h g); subst;
    rewrite IH, ?delta_eq; cbn [total];
    destruct (total us), (total vs); unfold inc; f_equal; ring.
Qed.

Lemma shift_eq xs : total (shift xs) =
    let '(m,q) := total xs in (m,(q+2*m)%Z).
Proof.
  induction xs as [|[h c] us IH]; [reflexivity|].
  replace (shift ((h,c)::us)) with ((h+2,c)::shift us) by reflexivity; cbn [total].
  rewrite IH. cbn [total]; destruct (total us); unfold inc.
  rewrite N2Z.inj_add; f_equal; ring.
Qed.

Lemma refresh_eq b xs : valid b ->
  valid (fst (refresh b xs)) /\ snd (refresh b xs) = Z.to_N (snd (total xs)).
Proof.
  destruct xs as [|x vs]; [auto|].
  destruct b as [us [m q]]. unfold valid, refresh; cbn [fst snd].
  set (xs := x::vs).
  intro H; rewrite adjust_eq, <- H.
  destruct (total xs) as [n r] eqn:T. cbn [fst snd]. rewrite shift_eq,T.
  replace (m + (2*n-m))%Z with (2*n)%Z by ring.
  replace (q + (2*r-q))%Z with (2*r)%Z by ring.
  assert (E : forall x, Z.div2 (2*x) = x) by (intros [|p|p]; reflexivity).
  now rewrite !E.
Qed.

Lemma zeros a b db :
  pushD 0 (mul2 a) (pushD 0 (mul2 b) db) = pushD 0 (mul2 (b+a)) db.
Proof.
  rewrite !mul2_eq. replace ((b+a)*2) with (a*2+b*2) by ring.
  generalize (a*2) (b*2); intros [|x] [|y]; try reflexivity.
  destruct db as [|[[|n] k] db]; try reflexivity.
  change ((0, Npos x + (Npos y + k)) :: db = (0, (Npos x + Npos y) + k) :: db).
  now rewrite N.add_assoc.
Qed.

Definition endD a z df :=
  if z =? 0 then pushD (a+1) 1 df else
  if z =? 1 then pushD 0 1 (pushD a 1 df) else pushD 0 2 (pushD (a-1) 1 df).
Definition finishD a k df := endD a (k mod 3) df.
Lemma defect a k df db : sweepLeftBlankDef1 a k false df db =
  (false,finishD a k df,pushD 0 (mul2 (k/3)) db).
Proof.
  unfold finishD, endD, sweepLeftBlankDef1.
  destruct (k mod 3 =? 0), (k mod 3 =? 1); reflexivity.
Qed.

Fixpoint scan (l:Runs) (p:bool) (df:Digits) : bool * Runs * Digits * rows * N :=
  let stop := (p,l,df,[],0) in
  match l with
  | (SW_S a,Npos c)::r => scan r true (pushD a (Npos c) df)
  | (SW_DEF a k,1)::r =>
    if 1 <=? a then
      let qr := N.div_eucl k 3 in
      let '(u,m,q) := scan r true (endD a (snd qr) df) in
      (u,m,q + fst qr)
    else stop
  | (SW_PL a,Npos c)::r =>
    let qr := N.div_eucl (a-1) 3 in
    if (if 1 <=? a then snd qr =? 0 else false) then
      let n := fst qr in
      let '(u,xs,q) := scan r true (pushD (6+3*n) (Npos c) df) in
      (u,(1+2*n,Npos c)::xs,q)
    else stop
  | _ => stop
  end.

Definition cached l df db (b:cache) :=
  let '(p,r,df1,xs,z) := scan l false df in
  let '(c,q) := refresh b xs in
  (c,sweepLeftBlank r p false df1 (pushD 0 (mul2 (z+q)) db)).

Definition price xs := Z.to_N (snd (total xs)).
Lemma price_cons h c xs : price ((h,c)::xs) = h*c+price xs.
Proof.
  assert (E : (0 <= snd (total xs))%Z).
  { induction xs as [|[u a] xs IH]; [reflexivity|].
    cbn [total]. destruct (total xs); cbn [snd inc] in *; nia. }
  unfold price. cbn [total]; destruct (total xs); cbn [snd inc] in *; nia.
Qed.

Definition settle z db (x:bool * Runs * Digits * rows * N) :=
  let '(p,r,f,xs,q) := x in
  sweepLeftBlank r p false f (pushD 0 (mul2 (z+(q+price xs))) db).

Lemma scan_eq l p df z db :
  sweepLeftBlank l p false df (pushD 0 (mul2 z) db) =
  settle z db (scan l p df).
Proof.
  revert p df z. induction l as [|[sym [|c]] r IH]; intros p df z.
  all: try (cbn [scan settle]; rewrite N.add_0_r; reflexivity).
  { destruct sym; cbn [scan settle]; rewrite N.add_0_r; reflexivity. }
  destruct sym as [| |a|a|a k| |];
    try (cbn [scan settle]; rewrite N.add_0_r; reflexivity).
  - exact (IH true (pushD a (Npos c) df) z).
  - cbn [scan]. fold ((a-1) mod 3) ((a-1)/3).
    destruct (if 1 <=? a then (a-1) mod 3 =? 0 else false) eqn:Ha;
      [|cbn [settle]; rewrite N.add_0_r; reflexivity].
    set (n := (a-1)/3).
    cbn [sweepLeftBlank]. rewrite Ha. cbn [negb]. fold n.
    rewrite (N.mul_comm 3 n), (N.mul_comm 2 n).
    rewrite zeros, (IH _ _).
    destruct (scan r true (pushD (6+n*3) (Npos c) df)) as [[[[p' r'] f'] m] q].
    cbn [settle]. rewrite price_cons. do 3 f_equal; ring.
  - destruct c; try (cbn [scan settle]; rewrite N.add_0_r; reflexivity).
    cbn [scan]. destruct (1 <=? a) eqn:Ha;
      [|cbn [settle]; rewrite N.add_0_r; reflexivity].
    cbn [sweepLeftBlank]. rewrite Ha.
    fold (k mod 3) (k/3) (finishD a k df).
    destruct (1 <=? k); cbn [sweepLeftBlankDefLoop Pos.iter negb N.pred Pos.pred_N N.eqb];
      rewrite defect, zeros, (IH _ _);
      destruct (scan r true (finishD a k df)) as [[[[p' r'] f'] m] q];
      cbn [settle]; do 3 f_equal; ring.
Qed.

Lemma cached_eq l df db b : valid b ->
  valid (fst (cached l df db b)) /\ snd (cached l df db b) = sweepLeftBlank l false false df db.
Proof.
  intro V. unfold cached.
  pose proof (scan_eq l false df 0 db) as H.
  destruct (scan l false df) as [[[[p r] f] xs] z].
  pose proof (refresh_eq b xs V) as K.
  destruct (refresh b xs) as [c q]. cbn [fst snd] in K |- *.
  destruct K as [Vc ->]. split; [exact Vc|exact (eq_sym H)].
Qed.

Definition ready (l:Runs) :=
  match l with
  | (SW_S _,_)::_ | (SW_PL _,_)::_ | (SW_DEF _ _,_)::_ => true
  | _ => false
  end.

(* Only bypass stepML when the blank sweep completes the step. *)
Definition left b l df db :=
  let '(c,(p,r,f,g,j)) := cached l df db b in
  if andb p (negb (ready r))
  then (c, Some (MkFastState r (MkRTape [] f g []) (if j then MJ else ML)))
  else (c, stepML l (MkRTape [] df db [])).

Definition next b s :=
  match fs_mode s with
  | ML =>
    match normRTape (fs_R s) with
    | MkRTape [] f g [] =>
      if ready (fs_L s) then left b (fs_L s) f g else (b, stepFast s)
    | _ => (b, stepFast s)
    end
  | _ => (b, stepFast s)
  end.

Lemma left_eq b l f g : valid b -> ready l = true ->
  valid (fst (left b l f g)) /\ snd (left b l f g) = stepML l (MkRTape [] f g []).
Proof.
  intros V H. pose proof (cached_eq l f g b V) as K.
  unfold left. destruct (cached l f g b) as [c [[[[p r] u] v] j]].
  cbn [fst snd] in K. destruct K as [Vc E].
  destruct (andb p (negb (ready r))) eqn:X; [|auto].
  split; [exact Vc|]. apply Bool.andb_true_iff in X as [-> Hr].
  assert (F : sweepLeftSuper false l (MkRTape [] f g []) =
              Some (MkFastState r (MkRTape [] u v []) (if j then MJ else ML))).
  { destruct l as [|[w n] xs]; [discriminate|].
    destruct w; try discriminate; cbn [sweepLeftSuper sweepLeftSuperBody r_raw r_tail d_front d_back];
      rewrite <- E; destruct r as [|[w' n'] ys]; try reflexivity;
      destruct w'; try discriminate; reflexivity. }
  unfold stepML; now rewrite F.
Qed.

Lemma next_eq b s : valid b ->
  valid (fst (next b s)) /\ snd (next b s) = stepFast s.
Proof.
  intro V. unfold next. destruct (fs_mode s) eqn:M; try now split.
  destruct (normRTape (fs_R s)) as [[|x xs] f g [|y ys]] eqn:R; try now split.
  destruct (ready (fs_L s)) eqn:L; [|now split].
  unfold stepFast. rewrite M,R. now apply left_eq.
Qed.

Fixpoint run (k:nat) b s :=
  match k with
  | O => next b s
  | S k => match run k b s with (c, Some t) => run k c t | stop => stop end
  end.

Lemma run_eq k b s : valid b ->
  valid (fst (run k b s)) /\ snd (run k b s) = run_pow k s.
Proof.
  revert b s. induction k; intros b s V; cbn [run run_pow]; [now apply next_eq|].
  destruct (IHk b s V) as [C E]. rewrite <- E.
  destruct (run k b s) as [c [t|]]; [exact (IHk c t C)|now split].
Qed.

Definition check k q := is_none (snd (run k ([],zero) (blank_seed q))).

Lemma check_eq k q : check k q = check_start k q.
Proof.
  unfold check,check_start.
  now rewrite (proj2 (run_eq k ([],zero) _ eq_refl)).
Qed.

End ShiftScan.

From Coq Require Import String.
Local Open Scope string_scope.

Module TM1.
Definition tm := Eval compute in (TM_from_str "1RB0LE_1RC1RB_1LD0RA_1LA1LC_0LC0LF_0RB---").

Definition rename q :=
  match q with A => B | B => C | C => D | D => A | q => q end.

Lemma valid : Perm Engine.src_tm tm rename.
Proof.
  split;
  [intros q s H; destruct q, s; cbv in H |- *; try discriminate; reflexivity
  |intros q s s' d q' H; destruct q, s; cbv in H |- *; inversion H; subst; reflexivity].
Qed.

Theorem halt_from_certificate k : ShiftScan.check k D = true -> halts tm c0.
Proof.
  rewrite ShiftScan.check_eq. intros H. exact (perm_halts _ _ _ _ _ valid (check_start_sound k D H)).
Qed.

Lemma cert_ok : ShiftScan.check 20 D = true.
Proof. native_check_eq. Qed.

Theorem halt : halts tm c0.
Proof. exact (halt_from_certificate 20 cert_ok). Qed.
End TM1.

Print Assumptions TM1.halt.
