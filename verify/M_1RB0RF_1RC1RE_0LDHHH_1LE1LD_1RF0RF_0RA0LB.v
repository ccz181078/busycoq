(* 1RB0RF_1RC1RE_0LD---_1LE1LD_1RF0RF_0RA0LB halts.

   The left side of the tape is a block of ones that only grows, so the right side
   gets the same visit e (enter in F, leave in D) for ever. A pair of cells 10 or 11
   turns the word V of visits (e, or a: enter in A, leave in D) into the word it
   passes on. As power series mod 2 with a = 1, e = 0:
     10 passes on (1 + xV)/(1+x),  11 passes on V/(1+x),
   and the few cells beside the blank tape use up one letter at a time, V = v + xV'.
   So the present word V and an older one W satisfy x^d (1+x)^m V = W + C for a known
   polynomial C, and the first letters of V come from those of W by multiplication,
   which is cheap for the powers (1+x)^(2^i) = 1 + x^(2^i). [leaf] follows the machine
   for up to 63 letters in one machine word, and [go] doubles that 20 times. The
   machine halts beside the blank tape, about 82 million short blocks of cells away.

   By fractal-geometry-explorer, with Claude. *)
From BusyCoq Require Import Individual62 LongitudinalHalt.
Require Import String NArith ZArith PeanoNat Lia List PrimInt63 FunctionalExtensionality Btauto.
Require Uint63.
Import ListNotations.
Notation "x 'shl' n" := (lsl x n) (at level 40, left associativity).
Notation "x 'shr' n" := (lsr x n) (at level 40, left associativity).
Notation "x 'xor' y" := (lxor x y) (at level 50, left associativity).
Notation "x 'band' y" := (land x y) (at level 45, left associativity).
Open Scope nat_scope.
Open Scope list_scope.
Definition tm := Eval compute in (TM_from_str "1RB0RF_1RC1RE_0LD---_1LE1LD_1RF0RF_0RA0LB").

(* ---- power series mod 2, 32 * 2^k coefficients in a tree of depth k; Z is 0 *)
Inductive tree := Z | Lf (w:int) | Nd (l h:tree).
Definition lo t := match t with Nd l _ => l | _ => Z end.
Definition hi t := match t with Nd _ h => h | _ => Z end.
Definition wd t := match t with Lf w => w | _ => 0%uint63 end.
Definition nd l h := match l, h with Z, Z => Z | _, _ => Nd l h end.
Definition lf w := if eqb w 0%uint63 then Z else Lf w.
Definition low w := (w band 4294967295)%uint63.

Fixpoint add k a b := match a, b with Z, _ => b | _, Z => a | _, _ => match k with
  | O => lf (wd a xor wd b)%uint63
  | S k => nd (add k (lo a) (lo b)) (add k (hi a) (hi b)) end end.

(* v (mu + x^s) + c, where base does it for a block of depth j; also the carry *)
Section Pass.
Variable base : tree -> tree -> tree * tree.
Fixpoint pass e v c := match v, c with Z, Z => (Z,Z) | _, _ => match e with
  | O => base v c
  | S e => let '(l,c1) := pass e (lo v) c in let '(h,c2) := pass e (hi v) c1 in (nd l h, c2) end end.
End Pass.
Definition blk (mu:bool) j v c := (if mu then add j v c else c, v).
Definition bits (mu:bool) s v c := let v := low (wd v) in
  let r := (low (v shl s) xor wd c)%uint63 in
  (lf (if mu then v xor r else r), lf (v shr (sub 32 s))).
Definition isZ t := match t with Z => true | _ => false end.
(* times mu + x^(2^i), mod x^(32 * 2^k); true if nothing was cut off *)
Definition times1 mu k i v := let '(v,c) := match i with
  | O => pass (bits mu 1) k v Z | S O => pass (bits mu 2) k v Z | S (S O) => pass (bits mu 4) k v Z
  | S (S (S O)) => pass (bits mu 8) k v Z | S (S (S (S O))) => pass (bits mu 16) k v Z
  | S (S (S (S (S j)))) => if j <=? k then pass (blk mu j) (k-j) v Z else (if mu then v else Z, Nd Z Z)
  end in (v, isZ c).
(* times (mu + x)^n *)
Fixpoint timesp mu k i p v := match p with
  | xH => times1 mu k i v
  | xO p => timesp mu k (S i) p v
  | xI p => let '(v,o) := times1 mu k i v in let '(v,o') := timesp mu k (S i) p v in (v, andb o o') end.
Definition times mu k n v := match n with N0 => (v,true) | Npos p => timesp mu k 0 p v end.

(* ---- the head inside a finite right side *)
Definition cz s r := match s, r with S0, [] => [] | _, _ => s::r end.
Definition cells := list Sym.
Fixpoint ret n (l r:cells) q : option (option (cells * Q)) := match n with O => None | S n =>
  let '(s,r) := match r with [] => (S0,[]) | s::r => (s,r) end in
  match tm (q,s) with
  | None => Some None
  | Some (s,R,q) => ret n (s::l) r q
  | Some (s,L,q) => match l with [] => Some (Some (cz s r, q)) | x::l => ret n l (x::cz s r) q end end end.
Definition entry := ret 5000 [].
Inductive visit := Dies | Fails | Left (X:cells).
Definition last o := match o with Some None => Dies | Some (Some (X,D)) => Left X | _ => Fails end.
Definition token (x:bool) X := if x then last (entry X A) else match entry X F with
  | Some None => Dies
  | Some (Some (X,B)) => last (entry X E)
  | Some (Some (X,E)) => match entry X F with
    | Some None => Dies | Some (Some (X,B)) => last (entry X C) | _ => Fails end
  | _ => Fails end.

(* ---- 63 letters *)
Open Scope uint63_scope.
Definition px z := let z := z xor (z shl 1) in let z := z xor (z shl 2) in let z := z xor (z shl 4) in
  let z := z xor (z shl 8) in let z := z xor (z shl 16) in z xor (z shl 32).
Notation m62 := 4611686018427387903.
Inductive res := Halt | Fail | Ok (d m:N) (T:tree) (X:cells).
Definition tw w := Nd (Nd (lf (low w)) (lf (low (w shr 32)))) Z.
Definition poly c0 c1 := let '(h,o) := times false 2 62 (tw c1) in if o then Some (add 2 (tw c0) h) else None.

(* x^a (1+x)^m V = x^b W + T, P = x^a (1+x)^m; w has the first k letters of V, and room for g more *)
Fixpoint leaf n w k g (a b m:nat) c0 c1 p0 p1 (X:cells) := match n with O => Fail | S n =>
  let go_on (_:unit) := match X with
    | S1::X' =>
      let '(y,X') := match X' with [] => (S0,[]) | y::X' => (y,X') end in
      match y with
      | S0 => let w' := px ((w shl 1) xor 1) in
        let '(k,g) := match g with O => (k,g) | S g => (S k,g) end in
        match a with
        | S a => let q0 := (p0 shr 1) xor ((p1 band 1) shl 61) in let q1 := p1 shr 1 in
            if eqb (p0 band 1) 0 then
              leaf n w' k g a b (S m) (c0 xor q0) (c1 xor q1) (q0 xor p0) (q1 xor p1) X' else Fail
        | O => if ltb p1 m62 then if ltb c1 m62 then
            leaf n w' k g O (S b) (S m) (((c0 shl 1) band m62) xor p0) ((c1 shl 1) xor (c0 shr 61) xor p1)
              (p0 xor ((p0 shl 1) band m62)) (p1 xor ((p1 shl 1) xor (p0 shr 61))) X' else Fail else Fail end
      | S1 => if ltb p1 m62 then leaf n (px w) k g a b (S m) c0 c1
          (p0 xor ((p0 shl 1) band m62)) (p1 xor ((p1 shl 1) xor (p0 shr 61))) X' else Fail end
    | _ => match k with O => Fail | S k =>
      let x := eqb (w band 1) 1 in
      match token x X with Dies => Halt | Fails => Fail | Left X' =>
        let '(c0,c1) := if x then (c0 xor p0, c1 xor p1) else (c0,c1) in
        match b with
        | S b => if eqb (c0 band 1) 0 then
            leaf n (w shr 1) k (S g) a b m ((c0 shr 1) xor ((c1 band 1) shl 61)) (c1 shr 1) p0 p1 X' else Fail
        | O => if ltb p1 m62 then
            leaf n (w shr 1) k (S g) (S a) O m c0 c1 ((p0 shl 1) band m62) ((p1 shl 1) xor (p0 shr 61)) X' else Fail
        end end end end in
  match b with
  | O => if match k with O => true | _ => leb 2305843009213693952 p1 end then
      match poly c0 c1 with Some T => Ok (N.of_nat a) (N.of_nat m) T X | None => Fail end
    else go_on tt
  | _ => go_on tt end end.
Close Scope uint63_scope.

(* 64 * 2^r letters *)
Fixpoint go n r (W:tree) X := match r with
  | O => leaf n (low (wd (lo W)) xor (wd (hi W) shl 32))%uint63 63 0 0 0 0 0 0 1 0 X
  | S r => match go n r (lo W) X with Halt => Halt | Fail => Fail | Ok d m T X =>
    let h := (2^N.of_nat (r+6))%N in
    if (andb (d <=? h) (m <=? 2*h))%N then
      let V := fst (times true (S (S r)) (2*h-m) (add (S (S r)) W T)) in
      match go n r (hi (fst (times false (S (S r)) (h-d) V))) X with
      | Halt => Halt | Fail => Fail | Ok d' m' T' X =>
        let '(T',o) := times true (S (S (S r))) m (Nd T' Z) in
        let '(T',o') := times false (S (S (S r))) d T' in
        if andb o o' then Ok (d+d') (m+m') (add (S (S (S r))) (Nd T Z) T') X else Fail end
    else Fail end end.

(* ---- soundness: the machine. The word V is given to the right side: a letter a (true) enters in
   state A and leaves in state D; e (false) takes one of two forms, as the right side likes *)
Definition Word := nat -> bool.
Definition tl_ (V:Word) : Word := fun t => V (S t).
Definition sig q q' : DH0 * DH0 := ((q,[]),(q',[])).
Definition sa := [sig A D].
Definition se := [sig F B; sig E D].
Definition se' := [sig F E; sig F B; sig C D].
Inductive Ex : Word -> list (DH0*DH0) -> Prop :=
| Ex_O V : Ex V []
| Ex_a V hs : V O = true -> Ex (tl_ V) hs -> Ex V (sa ++ hs)
| Ex_e V hs : V O = false -> Ex (tl_ V) hs -> Ex V (se ++ hs)
| Ex_e' V hs : V O = false -> Ex (tl_ V) hs -> Ex V (se' ++ hs).
Definition HH X V := exists hs, Ex V hs /\ sideRLs_halt tm hs (X *> 0inf).

(* parity of the letters so far; P true V, tl_ (P false V) are what the pairs 10, 11 pass on *)
Fixpoint P b (V:Word) t := match t with O => b | S t => xorb (P b V t) (V t) end.
Lemma P_S b V t : P b V (S t) = P (xorb b (V O)) (tl_ V) t.
Proof. induction t; [reflexivity|]. change (xorb (P b V (S t)) (V (S t)) = P (xorb b (V O)) (tl_ V) (S t)).
  now rewrite IHt. Qed.
Lemma tl_P b V : tl_ (P b V) = P (xorb b (V O)) (tl_ V).
Proof. extensionality t. apply P_S. Qed.

Ltac seg := apply BoundedConfig.segRLs_c_spec with (T:=50); reflexivity.
Lemma r1a : segRLs tm sa [] [S1;S1] [S1;S0]. Proof. seg. Qed.
Lemma r1e : segRLs tm se se [S1;S1] [S1;S1]. Proof. seg. Qed.
Lemma r1e' : segRLs tm se se' [S1;S1] [S1;S1]. Proof. seg. Qed.
Lemma r0e : segRLs tm se sa [S1;S0] [S1;S0]. Proof. seg. Qed.
Lemma r0a : segRLs tm sa (sa++se) [S1;S0] [S1;S1]. Proof. seg. Qed.
Lemma r0a' : segRLs tm sa (sa++se') [S1;S0] [S1;S1]. Proof. seg. Qed.

Lemma pair n : (forall V hs', length hs' <= n -> Ex (P true V) hs' ->
    exists hs ext w, Ex V hs /\ segRLs tm hs (hs'++ext) [S1;S0] w) /\
  (forall V hs', length hs' <= n -> Ex (tl_ (P false V)) hs' ->
    exists hs ext w, Ex V hs /\ segRLs tm hs (hs'++ext) [S1;S1] w).
Proof.
  induction n as [n IH] using lt_wf_ind.
  assert (I : forall V hs', length hs' <= n -> Ex (P true V) hs' ->
    exists hs ext w, Ex V hs /\ segRLs tm hs (hs'++ext) [S1;S0] w).
  { intros V hs' Hn H. inverts H as; try discriminate.
    { exists (@nil (DH0*DH0)), (@nil (DH0*DH0)), [S1;S0]. split; constructor. }
    intros _ H. rewrite tl_P in H. destruct (V O) eqn:E; cbn in H.
    - inverts H as.
      + exists (sa++[]), se, [S1;S1]. split; [now repeat constructor|exact r0a].
      + discriminate.
      + intros _ H. cbn in Hn. destruct (IH (n-1) ltac:(lia)) as [_ I].
        destruct (I (tl_ V) hs0 ltac:(lia) H) as (h & ext & w & H1 & H2).
        exists (sa++h), ext, w. split; [now constructor|]. rewrite app_assoc, <-app_assoc.
        eapply segRLs_trans; [exact r0a|exact H2].
      + intros _ H. cbn in Hn. destruct (IH (n-1) ltac:(lia)) as [_ I].
        destruct (I (tl_ V) hs0 ltac:(lia) H) as (h & ext & w & H1 & H2).
        exists (sa++h), ext, w. split; [now constructor|]. rewrite app_assoc, <-app_assoc.
        eapply segRLs_trans; [exact r0a'|exact H2].
    - cbn in Hn. destruct (IH (n-1) ltac:(lia)) as [I _].
      destruct (I (tl_ V) hs ltac:(lia) H) as (h & ext & w & H1 & H2).
      exists (se++h), ext, w. split; [now constructor|]. rewrite <-app_assoc.
      eapply segRLs_trans; [exact r0e|exact H2]. }
  split; [exact I|]. intros V hs' Hn H. rewrite tl_P in H. destruct (V O) eqn:E; cbn in H.
  - destruct (I (tl_ V) hs' Hn H) as (h & ext & w & H1 & H2).
    exists (sa++h), ext, w. split; [now constructor|].
    change (hs'++ext) with ([]++hs'++ext). eapply segRLs_trans; [exact r1a|exact H2].
  - inverts H as; try discriminate.
    { exists (@nil (DH0*DH0)), (@nil (DH0*DH0)), [S1;S1]. split; constructor. }
    all: intros _ H; cbn in Hn; destruct (IH (n-1) ltac:(lia)) as [_ I'];
      destruct (I' (tl_ V) hs ltac:(lia) H) as (h & ext & w & H1 & H2);
      exists (se++h), ext, w; split; [now constructor|]; rewrite <-app_assoc.
    + eapply segRLs_trans; [exact r1e|exact H2].
    + eapply segRLs_trans; [exact r1e'|exact H2].
Qed.

Lemma HH_10 X V : HH X (P true V) -> HH (S1::S0::X) V.
Proof.
  intros (hs' & H & K). destruct (proj1 (pair _) V hs' (le_n _) H) as (hs & ext & w & H1 & H2).
  exists hs. split; [exact H1|]. change ((S1::S0::X) *> 0inf) with ([S1;S0] *> X *> 0inf).
  eapply segRLs_sideRLs_halt_concat; [exact H2|]. now apply sideRLs_halt_app_left.
Qed.
Lemma HH_11 X V : HH X (tl_ (P false V)) -> HH (S1::S1::X) V.
Proof.
  intros (hs' & H & K). destruct (proj2 (pair _) V hs' (le_n _) H) as (hs & ext & w & H1 & H2).
  exists hs. split; [exact H1|]. change ((S1::S1::X) *> 0inf) with ([S1;S1] *> X *> 0inf).
  eapply segRLs_sideRLs_halt_concat; [exact H2|]. now apply sideRLs_halt_app_left.
Qed.

Lemma ret_ok n l r q : match ret n l r q with
  | Some None => forall L, halts tm ((l *> L) {{q}}> (r *> 0inf))
  | Some (Some (X,q')) => forall L, (l *> L) {{q}}> (r *> 0inf) -[ tm ]->+ L <{{q'}} (X *> 0inf)
  | None => True end.
Proof.
  gen l r q. induction n as [|n IH]; [easy|]. intros l r q. cbn [ret].
  assert (E : exists s r', match r with [] => (S0,[]) | s::r => (s,r) end = (s,r') /\
    r *> 0inf = s >> r' *> 0inf).
  { destruct r as [|s r]; [exists S0, (@nil Sym)|exists s, r]; split; auto. apply const_unfold. }
  destruct E as (s & r' & -> & ->). clear r.
  assert (Z : forall s, cz s r' *> 0inf = s >> r' *> 0inf).
  { intros []; [destruct r'|]; try reflexivity. apply const_unfold. }
  destruct (tm (q,s)) as [[[s' []] q']|] eqn:E.
  - destruct l as [|x l].
    + intros [x L]. apply progress_base. cbn. rewrite Z. now constructor.
    + specialize (IH l (x::cz s' r') q'). destruct (ret _ _ _ _) as [[[X q0]|]|]; auto; intro L;
      specialize (IH L); cbn in IH; rewrite Z in IH.
      * eapply progress_step; [|exact IH]. now constructor.
      * eapply halts_evstep; [exact IH|]. apply evstep_one. now constructor.
  - specialize (IH (s'::l) r' q'). destruct (ret _ _ _ _) as [[[X q0]|]|]; auto; intro L; specialize (IH L).
    + eapply progress_step; [|exact IH]. now constructor.
    + eapply halts_evstep; [exact IH|]. apply evstep_one. now constructor.
  - intro L. apply halted_halts. exact E.
Qed.
Lemma entry_ok X q : match entry X q with
  | Some None => forall hL hs, sideRLs_halt tm (((q,[]),hL)::hs) (X *> 0inf)
  | Some (Some (Y,q')) => sideRL tm (q,[]) (q',[]) (X *> 0inf) (Y *> 0inf)
  | None => True end.
Proof.
  unfold entry. generalize 5000. intro n. pose proof (ret_ok n [] X q) as H.
  destruct (ret _ _ _ _) as [[[Y q']|]|]; auto.
Qed.

Opaque entry.
Lemma token_ok x X V : V O = x -> match token x X with
  | Dies => HH X V | Left Y => HH Y (tl_ V) -> HH X V | Fails => True end.
Proof.
  intro Hx.
  assert (I : forall h Y, (forall hs, Ex (tl_ V) hs -> Ex V (h++hs)) -> sideRLs tm h (X *> 0inf) (Y *> 0inf) ->
    HH Y (tl_ V) -> HH X V).
  { intros h Y H1 H2 (hs & H3 & H4). exists (h++hs). split; [auto|]. eapply sideRLs_halt_app_right; eauto. }
  assert (J : forall h, Ex V (h++[]) -> sideRLs_halt tm (h++[]) (X *> 0inf) -> HH X V).
  { intros h H1 H2. now exists (h++[]). }
  assert (N0 : Ex (tl_ V) []) by constructor.
  unfold token. destruct x.
  - pose proof (entry_ok X A) as H1. destruct (entry X A) as [[[Y []]|]|]; cbn; auto.
    + apply (I sa); [now constructor|]. econstructor; [exact H1|constructor].
    + apply (J sa); [now constructor|apply H1].
  - pose proof (entry_ok X F) as H1. destruct (entry X F) as [[[Y []]|]|]; cbn; auto.
    + pose proof (entry_ok Y E) as H2. destruct (entry Y E) as [[[Z []]|]|]; cbn; auto.
      * apply (I se); [now constructor|]. repeat (econstructor; [eassumption|]). constructor.
      * apply (J se); [now constructor|]. econstructor 2; [exact H1|apply H2].
    + pose proof (entry_ok Y F) as H2. destruct (entry Y F) as [[[Z []]|]|]; cbn; auto.
      * pose proof (entry_ok Z C) as H3. destruct (entry Z C) as [[[U []]|]|]; cbn; auto.
        -- apply (I se'); [now constructor 4|]. repeat (econstructor; [eassumption|]). constructor.
        -- apply (J se'); [now constructor 4|]. econstructor 2; [exact H1|]. econstructor 2; [exact H2|apply H3].
      * apply (J se'); [now constructor 4|]. econstructor 2; [exact H1|apply H2].
    + apply (J se); [now constructor|apply H1].
Qed.

Transparent entry.

(* the left side is a block of ones, and only grows *)
Lemma ones_left n r : ([S1]^^n *> 0inf) <{{D}} r -[ tm ]->* 0inf <{{D}} ([S1]^^n *> r).
Proof. gen r. induction n as [|n IH]; intro r; [finish|]. cbn. step. follow IH.
  change (S1 >> r) with ([S1] *> r). rewrite lpow_shift'. finish. Qed.
Lemma ones_right n l r : (S1 >> l) {{F}}> ([S1]^^n *> r) -[ tm ]->* ([S1]^^n *> S1 >> l) {{F}}> r.
Proof. gen l. induction n as [|n IH]; intro l; [finish|]. cbn. do 3 step. follow IH.
  change (S1 >> S1 >> l) with ([S1] *> S1 >> l). rewrite lpow_shift'. finish. Qed.
Lemma round n r : ([S1]^^n *> 0inf) <{{D}} r -[ tm ]->* ([S1]^^S (S n) *> 0inf) {{F}}> r.
Proof.
  follow ones_left. do 2 step. follow (ones_right (S n) 0inf r). change (S1 >> 0inf) with ([S1] *> 0inf).
  rewrite lpow_shift'. finish.
Qed.
Lemma left_ok V hs : Ex V hs -> (forall t, V t = false) -> forall n R, sideRLs_halt tm hs R ->
  halts tm (([S1]^^S n *> 0inf) {{F}}> R).
Proof.
  intro H. induction H as [V|V hs E H IH|V hs E H IH|V hs E H IH]; intros Z n R K;
    [inverts K|rewrite Z in E; discriminate| |];
    specialize (IH (fun t => Z (S t))).
  - inverts K as; [intro K; apply K|intros R1 K1 K].
    eapply halts_evstep; [|apply progress_evstep, K1]. cbn. eapply halts_evstep; [|step; finish].
    inverts K as; [intro K; apply (K (S1 >> [S1]^^n *> 0inf))|intros R2 K2 K].
    eapply halts_evstep; [|apply progress_evstep, (K2 (S1 >> [S1]^^n *> 0inf))].
    eapply halts_evstep; [apply IH, K|apply (round (S n))].
  - inverts K as; [intro K; apply K|intros R1 K1 K].
    eapply halts_evstep; [|apply progress_evstep, K1]. cbn. eapply halts_evstep; [|step; finish].
    inverts K as; [intro K; apply (K (S0 >> [S1]^^n *> 0inf))|intros R2 K2 K].
    eapply halts_evstep; [|apply progress_evstep, (K2 (S0 >> [S1]^^n *> 0inf))]. cbn.
    eapply halts_evstep; [|step; finish].
    inverts K as; [intro K; apply (K (S1 >> [S1]^^n *> 0inf))|intros R3 K3 K].
    eapply halts_evstep; [|apply progress_evstep, (K3 (S1 >> [S1]^^n *> 0inf))].
    eapply halts_evstep; [apply IH, K|apply (round (S n))].
Qed.
Lemma HH_halts : HH [S1] (fun _ => false) -> halts tm c0.
Proof.
  intros (hs & H & K). eapply halts_evstep; [exact (left_ok _ _ H (fun _ => eq_refl) 2 _ K)|].
  unfold c0. do 13 step. finish.
Qed.

(* ---- soundness: the algebra of words, (x^k) = sh k and (1+x)^m = pw m *)
Definition xr (A B:Word) : Word := fun t => xorb (A t) (B t).
Definition sh k (A:Word) : Word := fun t => if t <? k then false else A (t-k).
Definition zero : Word := fun _ => false.
Definition one : Word := fun t => t <? 1.
Fixpoint pw m A := match m with O => A | S m => xr (pw m A) (sh 1 (pw m A)) end.
Definition Agr n (A B:Word) := forall t, t < n -> A t = B t.

Ltac fe := let t := fresh "t" in extensionality t; unfold xr, sh, zero.
Ltac csplit := repeat match goal with |- context [Nat.ltb ?a ?b] => destruct (Nat.ltb_spec a b) end.
Lemma sh0 A : sh 0 A = A.
Proof. fe. now rewrite Nat.sub_0_r. Qed.
Lemma sh_sh a b A : sh a (sh b A) = sh (a+b) A.
Proof. fe. csplit; try lia; auto. f_equal; lia. Qed.
Lemma sh_xr a A B : sh a (xr A B) = xr (sh a A) (sh a B).
Proof. fe. now destruct (t <? a). Qed.
Lemma sh_zero a : sh a zero = zero.
Proof. fe. now destruct (t <? a). Qed.
Lemma xr_zero A : xr A zero = A.
Proof. fe. btauto. Qed.
Lemma zero_xr A : xr zero A = A.
Proof. fe. btauto. Qed.
Lemma sh_inj a A B : sh a A = sh a B -> A = B.
Proof.
  intro H. extensionality t. apply (f_equal (fun f => f (t+a))) in H. unfold sh in H.
  destruct (Nat.ltb_spec (t+a) a); [lia|]. now replace (t+a-a) with t in H by lia.
Qed.
Ltac xring := rewrite ?sh_xr, ?sh_sh, ?sh_zero; fe; btauto.
Lemma pw_xr m A B : pw m (xr A B) = xr (pw m A) (pw m B).
Proof. induction m; cbn; [reflexivity|]. rewrite IHm. xring. Qed.
Lemma pw_zero m : pw m zero = zero.
Proof. induction m; cbn; [reflexivity|]. rewrite IHm. xring. Qed.
Lemma pw_sh m k A : pw m (sh k A) = sh k (pw m A).
Proof. induction m; cbn; [reflexivity|]. now rewrite IHm, sh_xr, !sh_sh, Nat.add_comm. Qed.
Lemma pw_add a b A : pw (a+b) A = pw a (pw b A).
Proof. induction a; cbn; [reflexivity|]. now rewrite IHa. Qed.
Lemma pw_two i A : pw (2^i) A = xr A (sh (2^i) A).
Proof.
  gen A. induction i as [|i IH]; intro A; [reflexivity|].
  replace (2^S i) with (2^i+2^i) by (cbn; lia).
  rewrite pw_add, !IH, sh_xr, !sh_sh. fe. btauto.
Qed.

Lemma Agr_xr n A B D E : Agr n A B -> Agr n D E -> Agr n (xr A D) (xr B E).
Proof. intros H K t Ht. unfold xr. now rewrite H, K. Qed.
Lemma Agr_sh n k A B : Agr n A B -> Agr n (sh k A) (sh k B).
Proof. intros H t Ht. unfold sh. destruct (t <? k); [reflexivity|]. apply H. lia. Qed.
Lemma Agr_pw n m A B : Agr n A B -> Agr n (pw m A) (pw m B).
Proof. intro H. induction m; cbn; auto using Agr_xr, Agr_sh. Qed.
Lemma Agr_trans n A B D : Agr n A B -> Agr n B D -> Agr n A D.
Proof. intros H K t Ht. now rewrite H, K. Qed.
Lemma Agr_sym n A B : Agr n A B -> Agr n B A.
Proof. intros H t Ht. now rewrite H. Qed.
Lemma Agr_le n m A B : m <= n -> Agr n A B -> Agr m A B.
Proof. intros H K t Ht. apply K. lia. Qed.
Lemma Agr_cut n k A B : n <= k -> Agr n (xr A (sh k B)) A.
Proof. intros H t Ht. unfold xr, sh. destruct (Nat.ltb_spec t k); [btauto|lia]. Qed.
(* 1 + x can be cancelled *)
Lemma Agr_cancel n A B : Agr n (pw 1 A) (pw 1 B) -> Agr n A B.
Proof.
  intros H t. induction t as [|t IH]; intro Ht; specialize (H _ Ht); unfold pw, xr, sh in H; cbn in H.
  - now rewrite !Bool.xorb_false_r in H.
  - rewrite Nat.sub_0_r, IH in H by lia. destruct (A (S t)), (B (S t)), (B t); easy.
Qed.

(* ---- machine words *)
Definition B w : Word := fun t => Z.testbit (Uint63.to_Z w) (Z.of_nat t).
Lemma B_xor a b : B (a xor b) = xr (B a) (B b).
Proof. extensionality t. unfold B, xr. now rewrite Uint63.lxor_spec', Z.lxor_spec. Qed.
Lemma B_high w t : 63 <= t -> B w t = false.
Proof.
  intro H. unfold B. destruct (Uint63.to_Z_bounded w) as [H1 H2].
  rewrite <-(Z.mod_small _ _ (conj H1 H2)). change Uint63.wB with (2^63)%Z.
  apply Z.mod_pow2_bits_high. lia.
Qed.
Lemma B_shl w s t : B (w shl s) t =
  if t <? 63 then sh (Z.to_nat (Uint63.to_Z s)) (B w) t else false.
Proof.
  destruct (Nat.ltb_spec t 63); [|now apply B_high]. unfold B, sh.
  destruct (Uint63.to_Z_bounded s) as [Hs _].
  rewrite Uint63.lsl_spec. change Uint63.wB with (2^63)%Z.
  rewrite Z.mod_pow2_bits_low by lia. destruct (Nat.ltb_spec t (Z.to_nat (Uint63.to_Z s))).
  - apply Z.mul_pow2_bits_low. lia.
  - rewrite Z.mul_pow2_bits by lia. f_equal. lia.
Qed.
Lemma B_shr w s t : B (w shr s) t = B w (t + Z.to_nat (Uint63.to_Z s)).
Proof.
  unfold B. destruct (Uint63.to_Z_bounded s) as [Hs _].
  rewrite Uint63.lsr_spec, Z.div_pow2_bits by lia. f_equal. lia.
Qed.
Lemma B_band w k n t : Uint63.to_Z k = Z.ones (Z.of_nat n) -> B (w band k) t = andb (t <? n) (B w t).
Proof.
  intro H. unfold B. rewrite Uint63.land_spec', H, Z.land_spec, Z.testbit_ones_nonneg by lia.
  rewrite Bool.andb_comm. f_equal. destruct (Nat.ltb_spec t n), (Z.ltb_spec (Z.of_nat t) (Z.of_nat n)); lia.
Qed.
Lemma B_low w t : B (low w) t = andb (t <? 32) (B w t).
Proof. now apply B_band. Qed.
Lemma B_m62 w t : B (w band m62) t = andb (t <? 62) (B w t).
Proof. now apply B_band. Qed.
Lemma B_1 w t : B (w band 1) t = andb (t <? 1) (B w t).
Proof. now apply B_band. Qed.
Lemma B_one : B 1 = one.
Proof. extensionality t. destruct t; [reflexivity|]. unfold B, one. cbn [Nat.ltb Nat.leb].
  change (Uint63.to_Z 1) with (2^0)%Z. now rewrite Z.pow2_bits_false by lia. Qed.
Lemma B_zero t : B 0 t = false.
Proof. apply Z.testbit_0_l. Qed.
Lemma B_small w t : ltb w m62 = true -> 62 <= t -> B w t = false.
Proof.
  intros H Ht. unfold B. apply Uint63.ltb_spec in H. destruct (Uint63.to_Z_bounded w) as [H1 _].
  change (Uint63.to_Z m62) with (2^62-1)%Z in H.
  rewrite <-(Z.mod_small (Uint63.to_Z w) (2^62)) by lia. apply Z.mod_pow2_bits_high. lia.
Qed.
Lemma B_bit w v t : eqb (w band 1) v = true -> t < 1 -> B w t = B v t.
Proof. intros H Ht. apply Uint63.eqb_spec in H. rewrite <-H, B_1. now destruct (Nat.ltb_spec t 1); [|lia]. Qed.

(* ---- soundness: 63 letters *)
Lemma P_pw b V : pw 1 (P b V) = xr (if b then one else zero) (sh 1 V).
Proof.
  extensionality t. unfold pw, xr, sh, one, zero. destruct t as [|t]; [now destruct b|].
  cbn [Nat.sub P]. rewrite Nat.sub_0_r. destruct b; change (S t <? 1) with false; btauto.
Qed.
Lemma sh_tl (V:Word) : V O = false -> sh 1 (tl_ V) = V.
Proof. intro H. extensionality t. unfold sh, tl_. destruct t; [easy|]. cbn. now rewrite Nat.sub_0_r. Qed.
Lemma P1_pw V : pw 1 (tl_ (P false V)) = V.
Proof. apply (sh_inj 1). rewrite <-pw_sh, sh_tl, P_pw by reflexivity. apply zero_xr. Qed.
Lemma V_split (V:Word) : V = xr (if V O then one else zero) (sh 1 (tl_ V)).
Proof.
  extensionality t. unfold sh, tl_, xr, one, zero. destruct t as [|t]; [now destruct (V O)|].
  cbn [Nat.sub]. rewrite Nat.sub_0_r. destruct (V O); change (S t <? 1) with false; btauto.
Qed.

Lemma step_px s i z : Uint63.to_Z s = Z.of_nat (2^i) -> Agr 63 (B (z xor (z shl s))) (pw (2^i) (B z)).
Proof.
  intros H t Ht. rewrite pw_two, B_xor. unfold xr. f_equal. rewrite B_shl, H, Nat2Z.id.
  now destruct (Nat.ltb_spec t 63); [|lia].
Qed.
Lemma px_ok z : Agr 63 (pw 1 (B (px z))) (B z).
Proof.
  unfold px. cbv zeta.
  set (z1 := z xor (z shl 1)). set (z2 := z1 xor (z1 shl 2)). set (z3 := z2 xor (z2 shl 4)).
  set (z4 := z3 xor (z3 shl 8)). set (z5 := z4 xor (z4 shl 16)).
  assert (H : Agr 63 (B (z5 xor (z5 shl 32))) (pw 63 (B z))).
  { eapply Agr_trans; [apply (step_px 32 5); reflexivity|]. change 63 with (2^5+31) at 2. rewrite pw_add.
    apply Agr_pw.
    eapply Agr_trans; [apply (step_px 16 4); reflexivity|]. change 31 with (2^4+15). rewrite pw_add. apply Agr_pw.
    eapply Agr_trans; [apply (step_px 8 3); reflexivity|]. change 15 with (2^3+7). rewrite pw_add. apply Agr_pw.
    eapply Agr_trans; [apply (step_px 4 2); reflexivity|]. change 7 with (2^2+3). rewrite pw_add. apply Agr_pw.
    eapply Agr_trans; [apply (step_px 2 1); reflexivity|]. change 3 with (2^1+1). rewrite pw_add. apply Agr_pw.
    apply (step_px 1 0); reflexivity. }
  eapply Agr_trans; [apply Agr_pw, H|]. rewrite <-pw_add. change (1+63) with (2^6). rewrite pw_two.
  apply Agr_cut. cbn. lia.
Qed.

(* two words of 62 bits *)
Definition D2 c0 c1 := xr (B c0) (sh 62 (B c1)).
Definition Bd w := forall t, 62 <= t -> B w t = false.
Lemma D2_xor a0 a1 b0 b1 : D2 (a0 xor b0) (a1 xor b1) = xr (D2 a0 a1) (D2 b0 b1).
Proof. unfold D2. rewrite !B_xor. xring. Qed.
Lemma Bd_xor a b : Bd a -> Bd b -> Bd (a xor b).
Proof. intros H K t Ht. rewrite B_xor. unfold xr. now rewrite H, K. Qed.
Lemma Bd_m62 w : Bd (w band m62).
Proof. intros t Ht. rewrite B_m62. now destruct (Nat.ltb_spec t 62); [lia|]. Qed.
Lemma Bd_up c0 : Bd ((c0 shl 1) band m62). Proof. apply Bd_m62. Qed.
Ltac shifts := rewrite ?B_xor, ?B_m62; unfold xr; rewrite ?B_shl, ?B_shr;
  change (Z.to_nat (Uint63.to_Z 1)) with 1; change (Z.to_nat (Uint63.to_Z 61)) with 61; unfold sh; rewrite ?B_1.
Ltac fin := repeat match goal with
  | H : Bd ?c |- context [B ?c ?i] => rewrite (H i) by lia
  | H : ltb ?c m62 = true |- context [B ?c ?i] => rewrite (B_small c i H) by lia end;
  cbn [andb]; rewrite ?Bool.andb_false_r, ?Bool.xorb_false_l, ?Bool.xorb_false_r; try reflexivity; try (f_equal; lia).
Lemma D2_up c0 c1 : Bd c0 -> ltb c1 m62 = true ->
  D2 ((c0 shl 1) band m62) ((c1 shl 1) xor (c0 shr 61)) = sh 1 (D2 c0 c1).
Proof.
  intros H K. unfold D2. extensionality t. unfold xr, sh. shifts. csplit; try lia; fin.
Qed.
Lemma D2_down c0 c1 : Bd c0 -> eqb (c0 band 1) 0 = true ->
  sh 1 (D2 ((c0 shr 1) xor ((c1 band 1) shl 61)) (c1 shr 1)) = D2 c0 c1.
Proof.
  intros H K. unfold D2. extensionality t. unfold xr, sh. shifts.
  destruct (Nat.eq_dec t 0) as [->|]; [rewrite (B_bit c0 0 0) by (auto; lia); reflexivity|].
  csplit; try lia; fin.
Qed.
Lemma Bd_down c0 c1 : Bd c0 -> Bd ((c0 shr 1) xor ((c1 band 1) shl 61)).
Proof. intros H t Ht. shifts. csplit; try lia; fin. Qed.

(* ---- soundness: trees *)
Definition sz k := 32 * 2^k.
Fixpoint den k t : Word := match k with O => B (low (wd t)) | S k => xr (den k (lo t)) (sh (sz k) (den k (hi t))) end.
Lemma sz_S k : sz (S k) = sz k + sz k.
Proof. unfold sz. cbn [Nat.pow]. lia. Qed.
Lemma den_Z k : den k Z = zero.
Proof.
  induction k as [|k IH]; cbn [den lo hi]; [|rewrite IH; xring].
  extensionality t. rewrite B_low. cbn [wd]. rewrite B_zero. apply Bool.andb_false_r.
Qed.
Lemma den_high k t i : sz k <= i -> den k t i = false.
Proof.
  gen t i. induction k as [|k IH]; intros t i H; cbn [den].
  - rewrite B_low. change (sz 0) with 32 in H. now destruct (Nat.ltb_spec i 32); [lia|].
  - rewrite sz_S in H. unfold xr, sh. rewrite IH by lia. destruct (i <? sz k); [reflexivity|]. now rewrite IH by lia.
Qed.
Lemma lo_nd l h : lo (nd l h) = l. Proof. now destruct l, h. Qed.
Lemma hi_nd l h : hi (nd l h) = h. Proof. now destruct l, h. Qed.
Lemma wd_lf w : wd (lf w) = w.
Proof. unfold lf. destruct (eqb w 0) eqn:E; [|reflexivity]. symmetry. now apply Uint63.eqb_spec. Qed.
Lemma den_nd k l h : den (S k) (nd l h) = xr (den k l) (sh (sz k) (den k h)).
Proof. cbn [den]. now rewrite lo_nd, hi_nd. Qed.
Lemma low_xor a b : B (low (a xor b)) = xr (B (low a)) (B (low b)).
Proof. extensionality t. unfold xr. rewrite !B_low, B_xor. unfold xr. btauto. Qed.
Lemma low_low a : B (low (low a)) = B (low a).
Proof. extensionality t. rewrite !B_low. btauto. Qed.
Lemma add_ok k a b : den k (add k a b) = xr (den k a) (den k b).
Proof.
  gen a b. induction k as [|k IH]; intros a b.
  - destruct a, b; cbn [add]; rewrite ?den_Z, ?zero_xr, ?xr_zero; try reflexivity;
      cbn [den]; [now rewrite wd_lf, low_xor..|].
    fe. rewrite !B_low. cbn [wd]. rewrite !B_zero. btauto.
  - assert (E : den (S k) (nd (add k (lo a) (lo b)) (add k (hi a) (hi b))) = xr (den (S k) a) (den (S k) b)).
    { rewrite den_nd, !IH. cbn [den]. xring. }
    destruct a, b; cbn [add]; rewrite ?den_Z, ?zero_xr, ?xr_zero; auto.
Qed.

(* A (mu + x^s) *)
Definition op (mu:bool) s (A:Word) := xr (if mu then A else zero) (sh s A).
Lemma op_xr mu s A A' : op mu s (xr A A') = xr (op mu s A) (op mu s A').
Proof. unfold op. destruct mu; xring. Qed.
Lemma op_sh mu s n A : op mu s (sh n A) = sh n (op mu s A).
Proof. unfold op. rewrite sh_xr, !sh_sh, Nat.add_comm. destruct mu; now rewrite ?sh_zero. Qed.
Lemma op_zero mu s : op mu s zero = zero.
Proof. unfold op. destruct mu; xring. Qed.
Definition base_ok mu s j base := forall v c, let '(v',c') := base v c in
  xr (den j v') (sh (sz j) (den j c')) = xr (op mu s (den j v)) (den j c).

Lemma pass_ok mu s j base e : base_ok mu s j base -> forall v c, let '(v',c') := pass base e v c in
  xr (den (e+j) v') (sh (sz (e+j)) (den j c')) = xr (op mu s (den (e+j) v)) (den j c).
Proof.
  intros H. assert (Z0 : xr (den (e+j) Z) (sh (sz (e+j)) (den j Z)) = xr (op mu s (den (e+j) Z)) (den j Z)).
  { rewrite !den_Z, op_zero. xring. }
  induction e as [|e IH]; intros v c.
  - specialize (H v c). cbn [pass plus]. destruct v, c; auto.
  - assert (IH' := IH ltac:(rewrite !den_Z, op_zero; xring)). clear IH.
    assert (E : let '(v',c') := (let '(l,c1) := pass base e (lo v) c in
        let '(h,c2) := pass base e (hi v) c1 in (nd l h, c2)) in
      xr (den (S e+j) v') (sh (sz (S e+j)) (den j c')) = xr (op mu s (den (S e+j) v)) (den j c)).
    { pose proof (IH' (lo v) c) as H1. destruct (pass base e (lo v) c) as [l c1].
      pose proof (IH' (hi v) c1) as H2. destruct (pass base e (hi v) c1) as [h c2].
      cbn [plus]. rewrite den_nd. cbn [den]. rewrite op_xr, op_sh, sz_S.
      transitivity (xr (den (e+j) l) (sh (sz (e+j)) (xr (den (e+j) h) (sh (sz (e+j)) (den j c2))))).
      { rewrite sh_xr, sh_sh. fe. btauto. }
      rewrite H2, sh_xr. transitivity (xr (xr (den (e+j) l) (sh (sz (e+j)) (den j c1))) (sh (sz (e+j)) (op mu s (den (e+j) (hi v))))).
      { fe. btauto. } rewrite H1. fe. btauto. }
    cbn [pass]. destruct v, c; auto.
Qed.
Lemma blk_ok mu j : base_ok mu (sz j) j (blk mu j).
Proof. intros v c. cbn. unfold op. destruct mu; rewrite ?add_ok, ?zero_xr; fe; btauto. Qed.
Lemma bits_ok mu s s' : In (s,s') [(S O,1%uint63); (2,2%uint63); (4,4%uint63); (8,8%uint63); (16,16%uint63)] ->
  base_ok mu s 0 (bits mu s').
Proof.
  intros H v c. unfold bits. cbn [den]. rewrite !wd_lf. change (sz 0) with 32.
  assert (E1 : Z.to_nat (Uint63.to_Z s') = s) by (repeat destruct H as [H|H]; inverts H; reflexivity).
  assert (E2 : Z.to_nat (Uint63.to_Z (sub 32 s')) = 32 - s) by (repeat destruct H as [H|H]; inverts H; reflexivity).
  assert (E3 : s <= 16) by (repeat destruct H as [H|H]; inverts H; lia). clear H.
  set (r := low (low (wd v) shl s') xor wd c).
  assert (E : B (low (if mu then low (wd v) xor r else r)) =
    xr (if mu then B (low (wd v)) else zero) (xr (B (low (low (wd v) shl s'))) (B (low (wd c))))).
  { unfold r. destruct mu; rewrite ?low_xor, ?low_low; xring. }
  rewrite E. clear E r. generalize (wd v) (wd c). clear v c. intros v c. unfold op.
  transitivity (xr (if mu then B (low v) else zero) (xr (B (low c)) (xr (B (low (low v shl s'))) (sh 32 (B (low (low v shr (sub 32 s'))))))));
    [destruct mu; fe; btauto|].
  assert (E : xr (B (low (low v shl s'))) (sh 32 (B (low (low v shr (sub 32 s'))))) = sh s (B (low v))).
  { extensionality t. unfold xr, sh. rewrite !B_low, B_shl, B_shr, B_low, E1, E2. unfold sh. rewrite !B_low.
    csplit; try lia; cbn [andb]; rewrite ?Bool.xorb_false_r, ?Bool.xorb_false_l; try reflexivity.
    f_equal; lia. }
  rewrite E. destruct mu; fe; btauto.
Qed.

Lemma times1_ok mu k i v : let '(v',o) := times1 mu k i v in
  Agr (sz k) (den k v') (op mu (2^i) (den k v)) /\ (o = true -> den k v' = op mu (2^i) (den k v)).
Proof.
  assert (F : forall j base e, e + j = k -> base_ok mu (2^i) j base ->
    let '(v',c) := pass base e v Z in
    Agr (sz k) (den k v') (op mu (2^i) (den k v)) /\ (isZ c = true -> den k v' = op mu (2^i) (den k v))).
  { intros j base e <- H. pose proof (pass_ok _ _ _ _ e H v Z) as E. destruct (pass base e v Z) as [v' c].
    rewrite den_Z, xr_zero in E. rewrite <-E. split; [apply Agr_sym; now apply Agr_cut|].
    destruct c; try discriminate. intros _. now rewrite den_Z, sh_zero, xr_zero. }
  assert (F0 : forall s', In (2^i,s') [(S O,1%uint63); (2,2%uint63); (4,4%uint63); (8,8%uint63); (16,16%uint63)] ->
    let '(v',c) := pass (bits mu s') k v Z in
    Agr (sz k) (den k v') (op mu (2^i) (den k v)) /\ (isZ c = true -> den k v' = op mu (2^i) (den k v))).
  { intros s' H. apply (F O); [lia|]. now apply bits_ok. }
  unfold times1. destruct i as [|[|[|[|[|j]]]]].
  1: specialize (F0 1%uint63). 2: specialize (F0 2%uint63). 3: specialize (F0 4%uint63).
  4: specialize (F0 8%uint63). 5: specialize (F0 16%uint63).
  1-5: specialize (F0 ltac:(cbn; auto 10));
    match goal with |- context [pass ?b ?e ?v ?c] => now destruct (pass b e v c) end.
  clear F0. destruct (Nat.leb_spec j k) as [H|H].
  - replace (2^S (S (S (S (S j))))) with (sz j) in * by (unfold sz; cbn; lia).
    specialize (F j (blk mu j) (k-j) ltac:(lia) (blk_ok mu j)). now destruct (pass _ _ _ _).
  - split; [|discriminate]. apply Agr_sym. unfold op.
    replace (den k (if mu then v else Z)) with (if mu then den k v else zero) by (destruct mu; now rewrite ?den_Z).
    apply Agr_cut. unfold sz. replace (2^S (S (S (S (S j))))) with (32 * 2^j) by (cbn; lia).
    apply Nat.mul_le_mono_l, Nat.pow_le_mono_r; lia.
Qed.

Definition opn (mu:bool) n := if mu then pw n else sh n.
Lemma opn_two mu i A : opn mu (2^i) A = op mu (2^i) A.
Proof. destruct mu; [apply pw_two|symmetry; apply zero_xr]. Qed.
Lemma opn_add mu a b A : opn mu (a+b) A = opn mu a (opn mu b A).
Proof. destruct mu; [apply pw_add|symmetry; apply sh_sh]. Qed.
Lemma Agr_opn mu n s A A' : Agr n A A' -> Agr n (opn mu s A) (opn mu s A').
Proof. destruct mu; [apply Agr_pw|apply Agr_sh]. Qed.
Lemma timesp_ok mu k p : forall i v, let '(v',o) := timesp mu k i p v in
  Agr (sz k) (den k v') (opn mu (2^i * Pos.to_nat p) (den k v)) /\
  (o = true -> den k v' = opn mu (2^i * Pos.to_nat p) (den k v)).
Proof.
  induction p as [p IH|p IH|]; intros i v; cbn [timesp].
  - pose proof (times1_ok mu k i v) as H1. destruct (times1 mu k i v) as [v1 o1].
    pose proof (IH (S i) v1) as H2. destruct (timesp mu k (S i) p v1) as [v2 o2].
    destruct H1 as [H1 H1'], H2 as [H2 H2']. rewrite <-opn_two in H1, H1'.
    replace (2^i * Pos.to_nat (xI p)) with (2^S i * Pos.to_nat p + 2^i) by (rewrite Pos2Nat.inj_xI;
      cbn [Nat.pow]; lia).
    rewrite opn_add. split.
    + eapply Agr_trans; [exact H2|]. now apply Agr_opn.
    + intros [Ha Hb]%andb_prop. rewrite H2', H1' by assumption. reflexivity.
  - specialize (IH (S i) v). destruct (timesp mu k (S i) p v) as [v2 o2].
    now replace (2^i * Pos.to_nat (xO p)) with (2^S i * Pos.to_nat p) by (rewrite Pos2Nat.inj_xO; cbn [Nat.pow]; lia).
  - rewrite Nat.mul_1_r, opn_two. apply times1_ok.
Qed.
Lemma times_ok mu k n v : let '(v',o) := times mu k n v in
  Agr (sz k) (den k v') (opn mu (N.to_nat n) (den k v)) /\ (o = true -> den k v' = opn mu (N.to_nat n) (den k v)).
Proof.
  destruct n as [|p]; cbn [times].
  - replace (opn mu (N.to_nat 0) (den k v)) with (den k v) by (destruct mu; [reflexivity|symmetry; apply sh0]).
    now split.
  - pose proof (timesp_ok mu k p 0 v) as H. destruct (timesp mu k 0 p v). rewrite Nat.mul_1_l in H. exact H.
Qed.
Lemma times_exact mu k n v v' : times mu k n v = (v',true) -> den k v' = opn mu (N.to_nat n) (den k v).
Proof. intro H. pose proof (times_ok mu k n v) as K. rewrite H in K. now apply K. Qed.
Lemma times_Agr mu k n v : Agr (sz k) (den k (fst (times mu k n v))) (opn mu (N.to_nat n) (den k v)).
Proof. pose proof (times_ok mu k n v) as K. now destruct (times mu k n v). Qed.

Lemma poly_ok c0 c1 T : poly c0 c1 = Some T -> den 2 T = D2 c0 c1.
Proof.
  unfold poly.
  assert (E : forall w, den 2 (tw w) = B w).
  { intro w. unfold tw. cbn [den lo hi]. rewrite !wd_lf, !low_low. extensionality i. unfold xr, sh.
    change (sz 0) with 32. change (sz 1) with 64. rewrite !B_low, B_shr. cbn [wd]. rewrite !B_zero.
    change (Z.to_nat (Uint63.to_Z 32)) with 32. csplit; cbn [andb];
      rewrite ?Bool.xorb_false_r, ?Bool.xorb_false_l; try lia;
      rewrite ?B_high by lia; try reflexivity; f_equal; lia. }
  destruct (times false 2 62 (tw c1)) as [h []] eqn:H; [|discriminate]. intro K.
    replace T with (add 2 (tw c0) h) by congruence.
  apply times_exact in H. rewrite add_ok, H, !E. reflexivity.
Qed.

Definition Sp X V W r := match r with Halt => HH X V | Fail => True
  | Ok d m T X' => exists V', sh (N.to_nat d) (pw (N.to_nat m) V') = xr W (den 2 T) /\ (HH X' V' -> HH X V) end.
Lemma Sp_le X V X1 V1 W r : (HH X1 V1 -> HH X V) -> Sp X1 V1 W r -> Sp X V W r.
Proof. intros H K. destruct r; cbn in *; auto. destruct K as (V' & K1 & K2). exists V'. auto. Qed.

(* the three moves, as equations between words *)
Lemma eq10 a m V b W T Q : sh (S a) (pw m V) = xr (sh b W) T -> sh 1 Q = sh (S a) (pw m one) ->
  sh a (pw (S m) (P true V)) = xr (sh b W) (xr T Q).
Proof.
  intros H K. replace (S m) with (m+1) by lia. rewrite pw_add, P_pw, pw_xr, sh_xr, pw_sh, sh_sh.
  replace (a+1) with (S a) by lia. rewrite H. replace Q with (sh a (pw m one)); [fe; btauto|].
  apply (sh_inj 1). now rewrite sh_sh, K.
Qed.
Lemma eq10' m V b W T : pw m V = xr (sh b W) T -> pw (S m) (P true V) = xr (sh (S b) W) (xr (sh 1 T) (pw m one)).
Proof.
  intros H. replace (S m) with (m+1) by lia. rewrite pw_add, P_pw, pw_xr, pw_sh, H, sh_xr, sh_sh.
  change (1+b) with (S b). fe; btauto.
Qed.
Lemma eq11 a m V : sh a (pw (S m) (tl_ (P false V))) = sh a (pw m V).
Proof. replace (S m) with (m+1) by lia. now rewrite pw_add, P1_pw. Qed.
Lemma eq_drop a m V U : sh a (pw m V) = U ->
  sh (S a) (pw m (tl_ V)) = xr U (if V O then sh a (pw m one) else zero).
Proof.
  intros <-. rewrite (V_split V) at 2. rewrite pw_xr, pw_sh, sh_xr, sh_sh. replace (a+1) with (S a) by lia.
  destruct (V O); [|rewrite (pw_zero m), sh_zero]; fe; btauto.
Qed.
Lemma pw_up a m : xr (sh a (pw m one)) (sh 1 (sh a (pw m one))) = sh a (pw (S m) one).
Proof. cbn [pw]. now rewrite sh_xr, !sh_sh, Nat.add_comm. Qed.

Lemma Agr_10 k g V w : k + g <= 63 -> Agr k V (B w) ->
  Agr (min (S k) 63) (P true V) (B (px ((w shl 1) xor 1))).
Proof.
  intros _ H. apply Agr_cancel. rewrite P_pw. apply Agr_sym. eapply Agr_trans; [apply (Agr_le 63);
    [lia|apply px_ok]|].
  intros t Ht. rewrite B_xor, B_one. unfold xr. rewrite B_shl. change (Z.to_nat (Uint63.to_Z 1)) with 1.
  destruct (Nat.ltb_spec t 63); [|lia]. rewrite Bool.xorb_comm. f_equal. unfold sh. csplit; [reflexivity|].
    symmetry. apply H. lia.
Qed.
Lemma Agr_11 k V w : k <= 63 -> Agr k V (B w) -> Agr k (tl_ (P false V)) (B (px w)).
Proof.
  intros Hk H. apply Agr_cancel. rewrite P1_pw. eapply Agr_trans; [exact H|]. apply Agr_sym, (Agr_le 63);
    [lia|apply px_ok].
Qed.
Lemma Agr_tl k V w : Agr (S k) V (B w) -> Agr k (tl_ V) (B (w shr 1)).
Proof. intros H t Ht. rewrite B_shr. change (Z.to_nat (Uint63.to_Z 1)) with 1. rewrite Nat.add_1_r. apply H. lia. Qed.

Lemma leaf_ok n : forall w k g a b m c0 c1 p0 p1 X V W, k + g <= 63 -> Agr k V (B w) -> Bd c0 -> Bd p0 ->
  D2 p0 p1 = sh a (pw m one) -> sh a (pw m V) = xr (sh b W) (D2 c0 c1) ->
  Sp X V W (leaf n w k g a b m c0 c1 p0 p1 X).
Proof.
  induction n as [|n IH]; [easy|]. intros w k g a b m c0 c1 p0 p1 X V W Hk HV Hc Hp EP EV.
  cbn [leaf]. match goal with |- Sp _ _ _ (match b with O => if _ then _ else ?go_on | S _ => _ end) =>
    assert (G : Sp X V W go_on) end.
  2: { destruct b; [|exact G]. destruct (match k with O => true | _ => _ end); [|exact G].
    destruct (poly c0 c1) as [T|] eqn:E; [|exact I]. cbn [Sp]. rewrite !Nat2N.id. exists V.
    split; [now rewrite (poly_ok _ _ _ E), EV, sh0|auto]. }
  assert (TK : Sp X V W (match k with O => Fail | S k =>
      let x := eqb (w band 1) 1 in
      match token x X with Dies => Halt | Fails => Fail | Left X' =>
        let '(c0,c1) := if x then (c0 xor p0, c1 xor p1) else (c0,c1) in
        match b with
        | S b => if eqb (c0 band 1) 0 then
            leaf n (w shr 1) k (S g) a b m ((c0 shr 1) xor ((c1 band 1) shl 61)) (c1 shr 1) p0 p1 X' else Fail
        | O => if ltb p1 m62 then
            leaf n (w shr 1) k (S g) (S a) O m c0 c1 ((p0 shl 1) band m62) ((p1 shl 1) xor (p0 shr 61)) X' else Fail
        end end end)).
  { destruct k as [|k]; [exact I|]. cbv zeta. set (x := eqb (w band 1) 1).
    assert (E : V O = x).
    { rewrite HV by lia. unfold x. destruct (eqb (w band 1) 1) eqn:E.
      - now rewrite (B_bit _ 1 0 E) by lia.
      - destruct (B w 0) eqn:E'; [|reflexivity]. rewrite <-E. symmetry.
        apply Uint63.eqb_spec, Uint63.to_Z_inj, Z.bits_inj'.
        intros i Hi.
        rewrite <-(Z2Nat.id i) by lia. change (B (w band 1) (Z.to_nat i) = B 1 (Z.to_nat i)).
        rewrite B_1, B_one. unfold one. destruct (Nat.ltb_spec (Z.to_nat i) 1); [|reflexivity].
        now replace (Z.to_nat i) with 0 by lia. }
    pose proof (token_ok x X V E) as K. destruct (token x X) as [| |X']; [exact K|exact I|].
    pose proof (eq_drop _ _ _ _ EV) as EV'. rewrite E, <-EP in EV'. clearbody x.
    assert (Z : exists c0' c1', (if x then (c0 xor p0, c1 xor p1) else (c0,c1)) = (c0',c1') /\ Bd c0' /\
      sh (S a) (pw m (tl_ V)) = xr (sh b W) (D2 c0' c1')).
    { rewrite EV'. destruct x; do 2 eexists; (split; [reflexivity|]).
      - split; [now apply Bd_xor|]. rewrite D2_xor. fe; btauto.
      - split; [exact Hc|]. fe; btauto. }
    destruct Z as (c0' & c1' & -> & Hc' & EV2). apply Agr_tl in HV. destruct b as [|b].
    - destruct (ltb p1 m62) eqn:Hp1; [|exact I]. eapply Sp_le; [exact K|]. apply IH; auto using Bd_up; [lia|].
      rewrite D2_up, EP, sh_sh by assumption. reflexivity.
    - destruct (eqb (c0' band 1) 0) eqn:Hc1; [|exact I]. eapply Sp_le; [exact K|].
      apply IH; auto using Bd_down; [lia|]. apply (sh_inj 1). rewrite sh_xr, D2_down, !sh_sh by assumption.
        exact EV2. }
  destruct X as [|[] X]; [exact TK|exact TK|]. clear TK.
  match goal with |- Sp _ _ _ (match ?z with (_,_) => _ end) =>
    assert (E : HH (S1::fst z::snd z) V -> HH (S1::X) V); [|destruct z as [y X']; cbn [fst snd] in E] end.
  { destruct X as [|y X']; auto. intros (hs & H1 & H2). exists hs. split; [exact H1|].
    cbn in H2. rewrite <-const_unfold in H2. exact H2. }
  destruct y.
  - assert (Z : exists k' g', match g with O => (k,g) | S g => (S k,g) end = (k',g') /\ k' + g' <= 63 /\
      Agr k' (P true V) (B (px ((w shl 1) xor 1)))).
    { destruct g as [|g]; do 2 eexists; (split; [reflexivity|]); (split; [lia|]);
        (eapply Agr_le; [|eapply Agr_10; eassumption]); lia. }
    destruct Z as (k' & g' & -> & Hk' & HV'). cbv zeta. destruct a as [|a].
    + destruct (ltb p1 m62) eqn:Hp1; [|exact I]. destruct (ltb c1 m62) eqn:Hc1; [|exact I].
      eapply Sp_le; [intro H; apply E, HH_10, H|]. rewrite sh0 in EP, EV. apply IH; auto using Bd_xor, Bd_m62.
      * rewrite D2_xor, D2_up, EP, sh0 by assumption. reflexivity.
      * rewrite D2_xor, D2_up, EP, sh0 by assumption. now apply eq10'.
    + destruct (eqb (p0 band 1) 0) eqn:Hp1; [|exact I]. pose proof (D2_down _ p1 Hp Hp1) as Q. rewrite EP in Q.
      eapply Sp_le; [intro H; apply E, HH_10, H|]. apply IH; auto using Bd_xor, Bd_down.
      * rewrite D2_xor, EP, <-pw_up. replace (sh (S a) (pw m one)) with (sh 1 (sh a (pw m one))) in * by apply sh_sh.
        now apply sh_inj in Q as ->.
      * rewrite D2_xor. now apply eq10.
  - destruct (ltb p1 m62) eqn:Hp1; [|exact I]. eapply Sp_le; [intro H; apply E, HH_11, H|].
    apply IH; auto using Bd_xor, Bd_m62.
    + eapply Agr_11; [lia|exact HV].
    + rewrite D2_xor, D2_up, EP by assumption. apply pw_up.
    + now rewrite eq11.
Qed.

(* ---- soundness: doubling *)
Lemma sz_two r : sz (S r) = 2^(r+6).
Proof. unfold sz. rewrite Nat.pow_add_r. cbn. lia. Qed.
Lemma sz_r r : N.of_nat (sz (S r)) = (2^N.of_nat (r+6))%N.
Proof. now rewrite sz_two, Nat2N.inj_pow. Qed.

Lemma go_ok n r : forall W X V, Agr (sz (S r)) V (den (S r) W) ->
  match go n r W X with Halt => HH X V | Fail => True
  | Ok d m T X' => exists V', sh (N.to_nat d) (pw (N.to_nat m) V') =
    xr V (den (S (S r)) T) /\ (HH X' V' -> HH X V) end.
Proof.
  induction r as [|r IH]; intros W X V HV; cbn [go].
  - apply leaf_ok; [lia| |intros t _; apply B_zero|intros t Ht; rewrite B_one; now destruct t| |].
    + eapply Agr_trans; [apply (Agr_le (sz 1)); [cbn; lia|exact HV]|].
      intros t Ht. cbn [den]. rewrite B_xor. unfold xr. f_equal.
      rewrite B_shl. change (Z.to_nat (Uint63.to_Z 32)) with 32. change (sz 0) with 32.
        destruct (Nat.ltb_spec t 63); [|lia].
      unfold sh. csplit; [reflexivity|]. rewrite B_low. now destruct (Nat.ltb_spec (t-32) 32); [|lia].
    + cbn [pw]. rewrite sh0. unfold D2. rewrite B_one. fe. rewrite B_zero. destruct (t <? 62); btauto.
    + cbn [pw]. rewrite !sh0. unfold D2. fe. rewrite !B_zero. destruct (t <? 62); btauto.
  - assert (HV1 : Agr (sz (S r)) V (den (S r) (lo W))).
    { eapply Agr_trans; [apply (Agr_le (sz (S (S r)))); [rewrite (sz_S (S r)); lia|exact HV]|].
      change (den (S (S r)) W) with (xr (den (S r) (lo W)) (sh (sz (S r)) (den (S r) (hi W)))). now apply Agr_cut. }
    pose proof (IH _ X _ HV1) as H1. destruct (go n r (lo W) X) as [| |d m T X1]; [exact H1|exact I|].
    destruct H1 as (V1 & E1 & H1). cbv zeta. set (h := (2^N.of_nat (r+6))%N).
    assert (Eh : N.to_nat h = sz (S r)) by (unfold h; rewrite <-sz_r; lia). clearbody h.
    destruct (andb (d <=? h) (m <=? 2*h))%N eqn:E; [|exact I]. apply andb_prop in E as [Hd Hm].
    apply N.leb_le in Hd, Hm.
    set (U := fst (times true (S (S r)) (2*h-m) (add (S (S r)) W T))).
    set (V2 := hi (fst (times false (S (S r)) (h-d) U))).
    assert (HV2 : Agr (sz (S r)) V1 (den (S r) V2)).
    { assert (A : Agr (sz (S (S r))) (sh (sz (S r)) V1) (den (S (S r)) (fst (times false (S (S r)) (h-d) U)))).
      { apply Agr_sym. eapply Agr_trans; [apply times_Agr|]. cbn [opn].
        replace (sh (sz (S r)) V1) with (sh (N.to_nat (h-d)) (sh (N.to_nat d) V1)) by (rewrite sh_sh; f_equal; lia).
        apply Agr_sh. eapply Agr_trans; [apply times_Agr|]. cbn [opn]. rewrite add_ok.
        eapply Agr_trans; [apply Agr_pw; eapply Agr_xr; [apply Agr_sym, HV|intros t _; reflexivity]|].
        rewrite <-E1, pw_sh, <-pw_add. apply Agr_sh.
        replace (N.to_nat (2*h-m) + N.to_nat m) with (2^(S r+6)) by (rewrite <-sz_two, sz_S; lia).
        rewrite pw_two, sz_two. now apply Agr_cut. }
      intros t Ht. specialize (A (sz (S r) + t) ltac:(rewrite (sz_S (S r)); lia)). fold V2 in A.
      set (Q := fst (times false (S (S r)) (h-d) U)) in *. 
      change (den (S (S r)) Q) with (xr (den (S r) (lo Q)) (sh (sz (S r)) (den (S r) V2))) in A.
      unfold xr, sh in A. rewrite den_high in A by lia. destruct (Nat.ltb_spec (sz (S r) + t) (sz (S r))); [lia|].
      rewrite Nat.add_comm, Nat.add_sub in A. exact A. }
    clearbody V2. clear U.
    pose proof (IH _ X1 _ HV2) as H2. destruct (go n r V2 X1) as [| |d' m' T' X2]; [now apply H1|exact I|].
    destruct H2 as (V3 & E2 & H2).
    destruct (times true _ _ _) as [T1 o] eqn:E3. destruct (times false (S (S (S r))) d T1) as [T2 o'] eqn:E4.
    destruct o, o'; try exact I. exists V3. split; [|auto].
    apply times_exact in E3, E4. cbn [opn] in E3, E4. rewrite E3 in E4. rewrite add_ok, E4.
    assert (NZ : forall t, den (S (S (S r))) (Nd t Z) = den (S (S r)) t).
    { intro t. change (den (S (S (S r))) (Nd t Z)) with (xr (den (S (S r)) t) (sh (sz (S (S r))) (den (S (S r)) Z))).
      rewrite den_Z, sh_zero. apply xr_zero. }
    rewrite !NZ, !N2Nat.inj_add, <-sh_sh, pw_add, <-pw_sh, E2, pw_xr, sh_xr, E1. fe. btauto.
Qed.

Definition halts_at n r := match go n r Z [S1] with Halt => true | _ => false end.
Lemma halts_at_ok n r : halts_at n r = true -> halts tm c0.
Proof.
  unfold halts_at. intro H. apply HH_halts. pose proof (go_ok n r Z [S1] (fun _ => false)) as K.
  destruct (go _ _ _ _); try discriminate. apply K. intros t _. now rewrite den_Z.
Qed.

(* about 4 minutes *)
Theorem halt : halts tm c0.
Proof. apply (halts_at_ok (N.to_nat 4000) 20). vm_check_eq. Time Qed.
Print Assumptions halt.
