(* BB6 stage 1 #14008 and #1226, BEC 20 and 21.
   Mirror and relabel, then join the two runs on a common blank boundary. *)
From BusyCoq Require Import Individual62.
Require Import String List NArith Lia Wf_nat.
Import ListNotations.
Open Scope list_scope.
Open Scope sym.

Module BEC21.
Definition tm := Eval compute in (TM_from_str "1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RB---").
Definition tm' := Eval compute in (TM_from_str "1RB0RB_0LC0RA_1LE1LD_0LE---_1LF0LC_1RA1LB").
Definition m := Eval compute in (flip tm').
Definition ren q := match q with
  A => C | B => E | C => F | D => A | E => B | F => D end.
Ltac cmp := split;
  [intros q s h; destruct q,s; cbv in h |- *; congruence
  |intros q s w d q' h; destruct q,s; cbv in h |- *; inversion h; subst; reflexivity].
Lemma same : Perm tm m ren. Proof. cmp. Qed.
Lemma back : Perm (flip m) tm' (fun q => q). Proof. cmp. Qed.

Definition W := list Sym.
Definition U : W := [0;1].
Definition hb : list (DH0*DH0) := [((C,[0]),(B,[1]))].
Definition jb : list (DH0*DH0) := [((D,[1;0]),(B,[1]))].
Definition lb : list (DH0*DH0) := [((B,<[0;1;0;1;1;1]),(B,[1]))].
Definition hs n := hb^^(N.to_nat n).

Ltac direct := apply BoundedConfig.segRLs_c_spec with (T:=60); reflexivity.
Lemma hu : segRLs m hb hb U U. Proof. direct. Qed.
Lemma ju : segRLs m jb (hb++jb) U U. Proof. direct. Qed.
Lemma h1 : segRLs m hb jb [1] []. Proof. direct. Qed.
Lemma j0 : segRLs m jb hb [0;0;0] [0;1;0;1]. Proof. direct. Qed.
Lemma j1 : segRLs m jb [] [0;0;1;1] [0;1;0;0;0]. Proof. direct. Qed.
Lemma jd : segRLs m jb (hb++lb) [0;0;1;0] []. Proof. direct. Qed.
Lemma l0 : segRLs m lb hb [0] [0;1;0;0;0;1]. Proof. direct. Qed.
Lemma l1 : segRLs m lb [] [1] [0;1;0;0;1;0]. Proof. direct. Qed.

Lemma hu_many k : segRLs m (hb^^k) (hb^^k) U U.
Proof.
  induction k; [constructor|]. cbn [lpow]. eapply segRLs_trans; eassumption || apply hu.
Qed.

(* For positive n, do 1, 2 or 3 H calls, then q triples through a
   stationary ternary digit. Each triple transmits exactly one H. *)
Definition digit n a b : W * N :=
  let q := ((n-1)/3)%N in
  let r := ((n-1) mod 3)%N in
  let b0 := ([S0;S0;S0;S1],q+1)%N in
  let c0 := [S0;S0;S1;S1] in let d0 := [S0;S0;S1;S0] in
  match a,b with
  | S0,S1 => if N.eqb r 0 then (c0,q) else if N.eqb r 1 then (d0,q) else b0
  | S1,S0 => if N.eqb r 0 then b0 else ((if N.eqb r 1 then c0 else d0), (q+1)%N)
  | _,_ => if N.eqb r 0 then (d0,q) else if N.eqb r 1 then b0 else (c0, (q+1)%N)
  end.

Lemma digit_ok n a b : n <> 0%N ->
  let '(w,q) := digit n a b in segRLs m (hs n) (hs q) [0;0;a;b] w.
Proof.
  intro NE. unfold digit, hs.
  remember ((n-1)/3)%N as q. remember ((n-1) mod 3)%N as r.
  assert (E : n = (q*3+(r+1))%N /\ (r=0%N \/ r=1%N \/ r=2%N)).
  { subst. pose proof (N.div_mod (n-1) 3 ltac:(lia)).
    pose proof (N.mod_lt (n-1) 3 ltac:(lia)). lia. }
  clear Heqq Heqr NE.
  destruct E as [-> [-> | [-> | ->]]]; destruct a,b; cbn [N.eqb Pos.eqb];
    rewrite ?N2Nat.inj_add, ?N2Nat.inj_mul;
    first [apply segRLs_addmul |
           replace (N.to_nat q) with (N.to_nat q+0)%nat at 2 by lia;
           apply segRLs_addmul]; direct.
Qed.

Definition read (x:W) := match x with [] => (S0,[]) | b::r => (b,r) end.
Definition side_of (x:W) := x *> 0inf.
Lemma read_ok x a u : read x = (a,u) -> side_of x = a >> side_of u.
Proof. destruct x; intro E; inverts E; [apply const_unfold|reflexivity]. Qed.

Inductive Task := Carry (n:N) | Round | Last.
Definition asks t := match t with Carry n => hs n | Round => jb | Last => lb end.
Definition prepend (w:W) := option_map (app w).
Definition then_do (x:option W) (f:W -> option W) :=
  match x with None => None | Some r => f r end.

Fixpoint exec (fuel:nat) (t:Task) (x:W) : option W :=
  match fuel with O => None | S f =>
  let '(a,u) := read x in
  match t with
  | Carry n =>
    if N.eqb n 0 then Some x else
    match a with
    | S1 => then_do (exec f Round u) (exec f (Carry (N.pred n)))
    | S0 => let '(b,v) := read u in match b with
      | S1 => prepend U (exec f (Carry n) v)
      | S0 => let '(c,w) := read v in let '(d,r) := read w in
              let '(p,q) := digit n c d in prepend p (exec f (Carry q) r)
      end
    end
  | Last => match a with
    | S1 => Some (S0::S1::S0::S0::S1::S0::u)
    | S0 => prepend [0;1;0;0;0;1] (exec f (Carry 1) u) end
  | Round => match a with
    | S1 => None
    | S0 => let '(b,v) := read u in match b with
      | S1 => prepend U (then_do (exec f (Carry 1) v) (exec f Round))
      | S0 => let '(c,w) := read v in match c with
        | S0 => prepend [0;1;0;1] (exec f (Carry 1) w)
        | S1 => let '(d,r) := read w in match d with
          | S0 => then_do (exec f (Carry 1) r) (exec f Last)
          | S1 => Some (S0::S1::S0::S0::S0::r) end
        end
      end
    end
  end end.

Lemma lift p q a b r v :
  segRLs m p q a b -> sideRLs m q r (side_of v) ->
  sideRLs m p (a *> r) (side_of (b++v)).
Proof.
  intros X Y. unfold side_of in *. rewrite Str_app_assoc.
  eapply segRLs_sideRLs_concat; eassumption.
Qed.

Lemma exec_ok f : forall t x y, exec f t x = Some y ->
  sideRLs m (asks t) (side_of x) (side_of y).
Proof.
  induction f as [|f IH]; intros t x y E; [discriminate|].
  cbn [exec] in E. destruct (read x) as [a u] eqn:A0.
  destruct t as [n| |]; cbn [asks].
  - destruct (N.eqb_spec n 0) as [-> | P].
    { inverts E. constructor. }
    rewrite (read_ok _ _ _ A0). destruct a.
    + destruct (read u) as [b v] eqn:B0. rewrite (read_ok _ _ _ B0). destruct b.
      * destruct (read v) as [c w] eqn:C0, (read w) as [d r] eqn:D0.
        rewrite (read_ok _ _ _ C0), (read_ok _ _ _ D0).
        pose proof (digit_ok n c d P) as X.
        destruct (digit n c d) as [p q].
        destruct (exec _ _ _) as [z|] eqn:F; [|discriminate]. inverts E.
        exact (lift _ _ _ _ _ _ X (IH _ _ _ F)).
      * destruct (exec _ _ _) as [z|] eqn:F; [|discriminate]. inverts E.
        exact (lift _ _ _ _ _ _ (hu_many _) (IH _ _ _ F)).
    + destruct (exec f Round u) as [z|] eqn:F; [|discriminate].
      unfold hs. replace (N.to_nat n) with (S (N.to_nat (N.pred n))) by lia.
      cbn [lpow]. eapply sideRLs_trans.
      * exact (lift _ _ _ _ _ _ h1 (IH _ _ _ F)).
      * exact (IH _ _ _ E).
  - rewrite (read_ok _ _ _ A0). destruct a; [|discriminate].
    destruct (read u) as [b v] eqn:B0. rewrite (read_ok _ _ _ B0). destruct b.
    + destruct (read v) as [c w] eqn:C0. rewrite (read_ok _ _ _ C0). destruct c.
      * destruct (exec _ _ _) as [z|] eqn:F; [|discriminate]. inverts E.
        exact (lift _ _ _ _ _ _ j0 (IH _ _ _ F)).
      * destruct (read w) as [d r] eqn:D0. rewrite (read_ok _ _ _ D0). destruct d.
        -- destruct (exec f (Carry 1) r) as [z|] eqn:F; [|discriminate].
           exact (lift _ _ _ _ _ _ jd (sideRLs_trans (IH _ _ _ F) (IH _ _ _ E))).
        -- inverts E. apply (lift _ _ _ _ _ r j1). constructor.
    + destruct (exec f (Carry 1) v) as [z|] eqn:F; [|discriminate].
      cbn [then_do] in E.
      destruct (exec f Round z) as [r|] eqn:G; [|discriminate]. inverts E.
      exact (lift _ _ _ _ _ _ ju (sideRLs_trans (IH _ _ _ F) (IH _ _ _ G))).
  - rewrite (read_ok _ _ _ A0). destruct a.
    + destruct (exec _ _ _) as [z|] eqn:F; [|discriminate]. inverts E.
      exact (lift _ _ _ _ _ _ l0 (IH _ _ _ F)).
    + inverts E. apply (lift _ _ _ _ _ u l1). constructor.
Qed.

Lemma uh k : segRLs m hb hb (U^^k) (U^^k).
Proof.
  induction k as [|k IH]; [apply segRLs_nil|].
  cbn [lpow]. eapply segRLs_concat; [apply hu|exact IH].
Qed.

Lemma uj k : segRLs m jb (hb^^k ++ jb) (U^^k) (U^^k).
Proof.
  induction k as [|k IH]; [apply segRLs_nil|].
  cbn [lpow]. eapply segRLs_concat; [apply ju|].
  rewrite <- app_assoc. eapply segRLs_trans; [apply uh|exact IH].
Qed.

Definition base r := 0inf <{{B}} 1 >> r.
Lemma one r r' : sideRLs m jb r r' -> base r -[m]->* base r'.
Proof.
  intro X. inversion X as [|hr hl r1 r2 r3 ls Y Z]; subst. inversion Z; subst.
  specialize (Y 0inf).
  eapply evstep_trans; [|apply progress_evstep; exact Y].
  unfold base. cbn [to_DH_config]. es.
Qed.

Definition State := (N * W)%type.
Definition tape (s:State) := U^^(N.to_nat (fst s)) *> side_of (snd s).
Fixpoint peel (n:N) (x:W) :=
  match x with S0::S1::y => peel (N.succ n) y | _ => (n,x) end.

Lemma peel_ok n x : tape (peel n x) = tape (n,x).
Proof.
  revert n. induction x as [x IH] using (well_founded_induction
    (well_founded_ltof _ (@List.length Sym))).
  intro n. destruct x as [|[] [|[] y]]; try reflexivity.
  cbn [peel]. rewrite IH by (unfold ltof; cbn; lia).
  unfold tape. cbn [fst snd]. rewrite N2Nat.inj_succ.
  cbn [lpow]. rewrite <-lpow_shift, Str_app_assoc. reflexivity.
Qed.

Definition turn f (s:State) : option State :=
  let '(n,x) := s in
  option_map (peel n) (then_do (exec f (Carry n) x) (exec f Round)).

Lemma turn_ok f s s' : turn f s = Some s' -> base (tape s) -[m]->* base (tape s').
Proof.
  destruct s as [n x]. unfold turn. intro E.
  destruct (exec f (Carry n) x) as [u|] eqn:P; [|discriminate].
  cbn [then_do] in E.
  destruct (exec f Round u) as [v|] eqn:Q; [|discriminate]. inverts E.
  rewrite peel_ok. apply one.
  exact (segRLs_sideRLs_concat (uj (N.to_nat n))
    (sideRLs_trans (exec_ok _ _ _ _ P) (exec_ok _ _ _ _ Q))).
Qed.

Fixpoint run f k s :=
  match k with
  | O => Some s
  | S k => match turn f s with Some t => run f k t | None => None end
  end.
Lemma run_ok f k : forall s s', run f k s = Some s' -> base (tape s) -[m]->* base (tape s').
Proof.
  induction k as [|k IH]; intros s s' E; cbn [run] in E.
  - inverts E. apply evstep_refl.
  - destruct (turn f s) as [t|] eqn:P; [|discriminate].
    exact (evstep_trans _ _ _ _ (turn_ok _ _ _ P) (IH _ _ E)).
Qed.

Definition src : State := (0%N,[0;0;1]).
Definition dst : State := (0%N,[]).
Lemma start_src : (C;; tape0) -[m]->* base (tape src).
Proof. unfold base, tape, side_of, src, tape0. cbn. es. Qed.
Lemma start_dst : c0 -[m]->* base (tape dst).
Proof. unfold base, tape, side_of, dst. cbn. es. Qed.

Definition joined (a b:option State) :=
  match a,b with
  | Some (n,x), Some (k,y) => andb (N.eqb n k) (BoundedConfig.eq_app_r0inf x y)
  | _,_ => false
  end.
Lemma join_ok f i j : joined (run f i src) (run f j dst) = true -> halts tm c0 <-> halts tm' c0.
Proof.
  intro E.
  destruct (run f i src) as [[n x]|] eqn:P; [|discriminate].
  destruct (run f j dst) as [[k y]|] eqn:Q; [|discriminate].
  cbn [joined] in E. apply Bool.andb_true_iff in E as [E F].
  apply N.eqb_eq in E. subst k. apply BoundedConfig.eq_app_r0inf_spec in F.
  assert (X : halts tm c0 <-> halts m (C;; tape0)).
  { split; intro H; [exact (perm_halts _ _ _ A tape0 same H)
                    |exact (perm_halts' _ _ _ A tape0 same H)]. }
  assert (Y : halts tm' c0 <-> halts m c0).
  { split; intro H; apply flip_halts in H; [exact H|].
    exact (perm_halts _ _ _ A tape0 back H). }
  rewrite X, Y, (halts_evstep_iff _ _ _ start_src), (halts_evstep_iff _ _ _ start_dst).
  rewrite (halts_evstep_iff _ _ _ (run_ok _ _ _ _ P)).
  rewrite (halts_evstep_iff _ _ _ (run_ok _ _ _ _ Q)).
  change (side_of x = side_of y) in F.
  unfold tape. cbn [fst snd]. rewrite F. reflexivity.
Qed.

Theorem eqv : halts tm c0 <-> halts tm' c0.
Proof. apply (join_ok 500 (N.to_nat 6176) (N.to_nat 6170)). vm_check_eq. Time Qed.
End BEC21.
Print Assumptions BEC21.eqv.
