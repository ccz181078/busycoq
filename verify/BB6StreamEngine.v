(* BB(6) 106785, row 299 of the December 25 list.
   A right stream is allowed to be unknown, including its length. Its
   contract covers one C entry and a linked series of F, B and E entries.
   Related work: busy-beaver-explorer, holdout 106785 (the shifted
   stream), ShiftLoop in PR #168, and the block tables in BB6PairEngine.
   The executable certificate is specific to this machine. *)
From BusyCoq Require Import Individual62.
From Coq Require Import String Ascii List NArith Lia PeanoNat Compare_dec PrimInt63.
From Coq Require Uint63 PArray.
Import PArray.PArrayNotations.
Import ListNotations.
Local Close Scope sym_scope.
Local Open Scope nat_scope.
Local Open Scope array_scope.
Local Open Scope list_scope.

Module Stream106785.
Definition tm := Eval compute in
  (TM_from_str "1RB1LD_1RC0RC_1LD0RE_0LB0LA_0RF1LA_---1RC").
Notation "x -->* y" := (x -[tm]->* y) (at level 40).
Notation "x -->+ y" := (x -[tm]->+ y) (at level 40).
Definition pass (q:state) (r:side) (p:state) (s:side) :=
  forall l, l {{q}}> r -->+ l <{{p}} s.
Definition good (r:side) :=
  pass C r D (S1 >> S0 >> r) /\
  exists u v, pass F r A u /\ pass B u A v /\ pass E v D (S1 >> S0 >> r).

Ltac raw count :=
  let m := eval compute in (Nat.pred count) in
  apply multistep_progress with (n:=m); apply multistep_c_spec; reflexivity.
Ltac call count h :=
  eapply progress_trans; [raw count|eapply progress_trans; [apply h|]].

(* A word is written in increasing tape order. The three entry/exit
   pairs for the 10110 case are needed even if the actual entry is C. *)
Lemma wordU r : good r -> good ([1;0;1;1;0]%sym *> r).
Proof.
  intros (_&s&t&Hf&Hb&He). split.
  - intro l. call 5 Hf. call 1 Hb. call 15 He. raw 7.
  - exists ([0;1;1;1;0]%sym *> r), ([0;1;0;1;1]%sym *> t).
    repeat split; intro l.
    + raw 3.
    + call 7 Hf. call 1 Hb. raw 7.
    + call 11 He. raw 7.
Qed.

Lemma wordV r : good r -> good ([1;0;1;1;1]%sym *> r).
Proof.
  intros [H _]. split.
  - intro l. call 7 H. raw 31.
  - exists ([0;1;1;1;1]%sym *> r), ([0;1;0;1;1;1;0]%sym *> r).
    repeat split; intro l.
    + raw 3.
    + call 9 H. raw 9.
    + raw 25.
Qed.

Lemma wordZ r : good r -> good ([1;0;1;1;1;0]%sym *> r).
Proof.
  intros [H _]. split.
  - intro l. call 28 H. raw 10.
  - exists ([0;1;1;1;1;0]%sym *> r), ([0;1;0;1;1;1]%sym *> r).
    repeat split; intro l.
    + raw 3.
    + raw 19.
    + call 14 H. raw 10.
Qed.
(* Partial words are read from right to left. The unobserved suffix
   below a saved mark need satisfy only the indicated predicate. *)
Inductive mark := G | P0 | P10 | P110 | P1110 | P01110 | P0110
                    | P1 | P11 | P111 | P0111 | Bad.
Definition before (xs:list sym) r := exists s, r = xs *> s /\ good s.
Definition holds m r :=
  match m with
  | G => good r | Bad => True
  | P0 => before [0]%sym r | P10 => before [1;0]%sym r
  | P110 => before [1;1;0]%sym r | P1110 => before [1;1;1;0]%sym r
  | P01110 => before [0;1;1;1;0]%sym r | P0110 => before [0;1;1;0]%sym r
  | P1 => before [1]%sym r | P11 => before [1;1]%sym r
  | P111 => before [1;1;1]%sym r | P0111 => before [0;1;1;1]%sym r
  end.
Definition prepend b p :=
  match b,p with
  | S0,G => P0 | S1,G => P1
  | S1,P0 => P10 | S1,P10 => P110 | S1,P110 => P1110
  | S0,P1110 => P01110 | S0,P110 => P0110
  | S1,P1 => P11 | S1,P11 => P111 | S0,P111 => P0111
  | S1,P0110 | S1,P0111 | S1,P01110 => G
  | _,_ => Bad
  end.
Lemma prep_ok b p r : holds p r -> holds (prepend b p) (b >> r).
Proof.
  destruct p,b; cbn [holds prepend]; try tauto.
  all: unfold before; intros H; try solve [exists r; auto].
  all: destruct H as (s&->&H); try solve [exists s; auto].
  all: first [exact (wordU s H) | exact (wordV s H) | exact (wordZ s H)].
Qed.
Definition tag xs p := fold_right prepend p xs.
Lemma tag_ok xs p r : holds p r -> holds (tag xs p) (xs *> r).
Proof. induction xs; cbn [tag fold_right Str_app]; auto using prep_ok. Qed.

(* An accepting right side can be hidden indefinitely. A failed
   recognition simply forces the usual finite machine steps. *)
Definition zero := 0inf%sym.
Lemma ending_good : good ([1;0;1;1;1;0]%sym *> zero).
Proof.
  assert (H: pass C zero D (S1 >> S0 >> zero)).
  { intro l. unfold zero. apply multistep_progress with (n:=0). apply multistep_c_spec. solve_const0_eq. }
  split.
  - intro l. call 28 H. raw 10.
  - exists ([0;1;1;1;1;0]%sym *> zero), ([0;1;0;1;1;1]%sym *> zero).
    repeat split; intro l.
    + raw 3.
    + raw 19.
    + call 14 H. raw 10.
Qed.

(* From blank, this cut is reached after 416 ordinary transitions. *)
Definition seed : list sym := <[1;1;1;0;1;0;0;0;1;1;0;1;1;1;1;0;1;0;0;0;1;1;0]%sym.
Lemma boot : c0 -->* zero <* seed {{C}}> [1;0;1;1;1;0]%sym *> zero.
Proof.
  apply evstep_c_spec. exists 416. unfold zero. solve_const0_eq.
Qed.

(* Table entries summarize walks confined to a block. All tape
   variables below contain the symbol nearest the cut first. *)
Import BoundedConfig.
Definition width := 12.
Fixpoint encode (xs:list sym) : int :=
  match xs with
  | [] => 1%uint63
  | a::w => Uint63.add (match a with S0 => 0%uint63 | S1 => 1%uint63 end)
                         (Uint63.lsl (encode w) 1%uint63)
  end.

Set Primitive Projections.
Record block := Block {
  index : int;
  bits : list sym;
  small : bool;
  bounded : List.length bits <= width;
  numbered : index = encode bits
}.
Definition make_block w (e : List.length w <= width) :=
  Block (encode w) w (Nat.ltb (List.length w) width) e eq_refl.
Definition pack w :=
  match le_dec (List.length w) width with
  | Specif.left e => make_block w e
  | Specif.right _ => make_block [] (Nat.le_0_l _)
  end.

Fixpoint words n : list (list sym) :=
  match n with
  | O => [[]]
  | S k => let ws := words k in
           [] :: (map (cons S0) ws ++ map (cons S1) ws)
  end.
Lemma word_in xs n : List.length xs <= n -> In xs (words n).
Proof.
  induction n as [|n IH] in xs |- *; intro H; cbn in H.
  - destruct xs; [now left|cbn in H; lia].
  - destruct xs as [|[] w]; [now left| |];
      cbn [words]; right; apply in_or_app; [left|right];
      apply in_map; apply IH; cbn in H; lia.
Qed.

Definition pos (d:dir) (q:state) a :=
  let b := match d,q with
  | L,A => 0%uint63 | L,B => 8192%uint63 | L,C => 16384%uint63
  | L,D => 24576%uint63 | L,E => 32768%uint63 | L,F => 40960%uint63
  | R,A => 49152%uint63 | R,B => 57344%uint63 | R,C => 65536%uint63
  | R,D => 73728%uint63 | R,E => 81920%uint63 | R,F => 90112%uint63 end in
  Uint63.add b a.

Inductive jump := Left (q:state) (b:block) | Right (q:state) (b:block) | Reject.
Definition slow d q w := steps1 tm 4096 (Build_T [] w q d).
Definition fast d q w :=
  match slow d q w with
  | Some (Build_T y [] p L,true) => Left p (pack y)
  | Some (Build_T y [] p R,true) => Right p (pack y)
  | _ => Reject
  end.
Definition headings := [(L,A);(L,B);(L,C);(L,D);(L,E);(L,F);
                         (R,A);(R,B);(R,C);(R,D);(R,E);(R,F)].
Definition fill (t:PArray.array jump) (dq:dir * state) :=
  let '(d,q) := dq in
  fold_left (fun t w => t.[pos d q (encode w) <- fast d q w]) (words width) t.
Definition table := fold_left fill headings (PArray.make 98304%uint63 Reject).

Definition dec (a b:option (T * bool)) : {a=b}+{a<>b}.
Proof. repeat decide equality. Defined.
Definition check (t:PArray.array jump) d q xs :=
  let eq z := if dec (slow d q xs) (Some (z,true)) then true else false in
  match t.[pos d q (encode xs)] with
  | Reject => true
  | Left p b => eq (Build_T (bits b) [] p L)
  | Right p b => eq (Build_T (bits b) [] p R)
  end.
Definition audit t := forallb (fun dq =>
  forallb (check t (fst dq) (snd dq)) (words width)) headings.
Lemma checked t : audit t = true -> forall d q b, check t d q (bits b) = true.
Proof.
  unfold audit. rewrite forallb_forall.
  intros H d q b. specialize (H (d,q) (ltac:(destruct d,q; cbn; auto 15))).
  rewrite forallb_forall in H. apply H. apply word_in. exact (bounded b).
Qed.

Definition at_cut d (q:state) (l r:side) :=
  match d with L => l <{{q}} r | R => l {{q}}> r end.
Definition enter d (q:state) xs (l r:side) :=
  match d with L => (l <* xs) <{{q}} r | R => l {{q}}> (xs *> r) end.
Lemma cross t (H:audit t = true) d q a (l r:side) :
  let c := enter d q (bits a) l r in
  match t.[pos d q (index a)] with
  | Reject => True
  | Left p b => c -->+ l <{{p}} (bits b *> r)
  | Right p b => c -->+ (l <* bits b) {{p}}> r
  end.
Proof.
  pose proof (checked t H d q a) as X. unfold check in X. rewrite <- (numbered a) in X.
  pose proof (steps1_spec tm 4096 (Build_T [] (bits a) q d)) as P.
  fold (slow d q (bits a)) in P.
  destruct (t.[pos d q (index a)]) as [p b|p b|]; [ | | exact I];
    destruct (dec _ _) as [E | ]; try discriminate;
    rewrite E in P; specialize (P l r); destruct d; exact P.
Qed.
Lemma audited : audit table = true.
Proof. vm_compute. reflexivity. Qed.

(* Both sides are stacks of blocks. On the right each cut also carries
   the recognition state of everything beyond it. *)
Definition west := list block.
Inductive east := Tail (m:mark) | More (a:block) (r:east) (m:mark).
Definition status r := match r with Tail m | More _ _ m => m end.
Fixpoint pile (l:west) (u:side) :=
  match l with [] => u | a::w => bits a *> pile w u end.
Fixpoint denotes r v :=
  match r with
  | Tail m => holds m v
  | More a w m => exists s, v = bits a *> s /\ denotes w s /\ holds m v
  end.
Lemma known r v : denotes r v -> holds (status r) v.
Proof. destruct r; cbn [status denotes]; firstorder. Qed.

Definition addR b r :=
  let m := status r in
  More b r (match m with Bad => Bad | _ => tag (bits b) m end).
Lemma addR_ok b r v : denotes r v -> denotes (addR b r) (bits b *> v).
Proof.
  intro H. exists v. split; [reflexivity|]. split; [exact H|].
  pose proof (tag_ok (bits b) _ _ (known _ _ H)) as E.
  destruct (status r); exact E || exact I.
Qed.

Definition addL b (l:west) :=
  if small b then
    match l with
    | [] => [b]
    | a::u => if small a then
        let z := bits b ++ bits a in
        match le_dec (List.length z) width with
        | Specif.left e => make_block z e :: u
        | Specif.right _ => b::l
        end
      else b::l
    end
  else b::l.
Lemma addL_ok b l u : pile (addL b l) u = bits b *> pile l u.
Proof.
  unfold addL. destruct (small b); [|reflexivity].
  destruct l as [|a w]; [reflexivity|]. destruct (small a); [|reflexivity].
  destruct (le_dec _ _); [apply Str_app_assoc|reflexivity].
Qed.

Definition ready (q:state) r :=
  match q,status r with C,G => true | _,_ => false end.
Lemma ready_ok q r v :
  ready q r = true -> denotes r v -> q=C /\ good v.
Proof.
  intros E H. pose proof (known _ _ H) as P.
  unfold ready in E. destruct q,(status r); try discriminate; auto.
Qed.

Inductive result := At (l:west) (r:east) | Failed.
Definition region l r c := exists u v, denotes r v /\ good v /\ c = (pile l u {{C}}> v).
Definition reached c z :=
  match z with
  | Failed => True
  | At l r => exists d, c -->* d /\ region l r d
  end.
Lemma earlier c d z : c -->+ d -> reached d z -> reached c z.
Proof.
  destruct z; [|auto]. intros H (e&P&Q). exists e. split; [|assumption].
  eapply evstep_trans; [apply progress_evstep; exact H | exact P].
Qed.

Fixpoint travel (t:PArray.array jump) (f:nat) (d:dir) (q:state)
                (l:west) (r:east) :=
  match f with
  | O => Failed
  | S k => match d with
    | L => match l with
      | [] => Failed
      | a::u => match t.[pos L q (index a)] with
        | Reject => Failed
        | Left p b => travel t k L p u (addR b r)
        | Right p b => travel t k R p (addL b u) r
        end end
    | R => if ready q r then At l r else
      match r with
      | Tail _ => Failed
      | More a v _ => match t.[pos R q (index a)] with
        | Reject => Failed
        | Left p b => travel t k L p l (addR b v)
        | Right p b => travel t k R p (addL b l) v
        end end
    end
  end.

Local Opaque width table slow audit pos.
Lemma travel_ok t (H:audit t = true) f :
  forall d q l r u v, denotes r v ->
  reached (at_cut d q (pile l u) v) (travel t f d q l r).
Proof.
  induction f as [|k IH]; intros d q l r u v V; [exact I|].
  destruct d.
  - destruct l as [|a w]; [exact I|].
    pose proof (cross t H L q a (pile w u) v) as K. cbn [travel].
    destruct (t.[pos L q (index a)]) as [p b|p b|]; [ | | exact I].
    + eapply earlier; [exact K|]. exact (IH L p w _ u _ (addR_ok b r v V)).
    + eapply earlier; [exact K|].
      specialize (IH R p (addL b w) r u v V). now rewrite addL_ok in IH.
  - cbn [travel]. destruct (ready q r) eqn:E.
    + destruct (ready_ok _ _ _ E V) as [-> Gv].
      eexists. split; [apply evstep_refl|].
      exists u,v. auto.
    + destruct r as [m|a w m]; [exact I|].
      destruct V as (s&->&P&_). pose proof (cross t H R q a (pile l u) s) as K.
      destruct (t.[pos R q (index a)]) as [p b|p b|]; [ | | exact I].
      * eapply earlier; [exact K|]. exact (IH L p l _ u _ (addR_ok b w s P)).
      * eapply earlier; [exact K|].
        specialize (IH R p (addL b l) w u s P). now rewrite addL_ok in IH.
Qed.

Definition ten := pack [1;0]%sym.
Definition fuel := 1024 * 2048.
Local Opaque fuel.
Definition advance t l r := travel t fuel L D l (addR ten r).
Definition sound (fn:west -> east -> result) :=
  forall l r a b, fn l r = At a b ->
  forall c, region l r c -> exists d, c -->+ d /\ region a b d.

Lemma advance_ok t : audit t = true -> sound (advance t).
Proof.
  intros H l r a b E c (u&v&V&Gv&->).
  pose proof (travel_ok t H fuel L D l _ u _ (addR_ok ten r v V)) as K.
  fold (advance t l r) in K. rewrite E in K.
  destruct K as (d&P&Q). exists d. split; [|exact Q].
  eapply progress_evstep_trans; [exact (proj1 Gv _)|exact P].
Qed.

(* Forget all distant blocks periodically. No premise about future
   access is needed. A request to see a forgotten cell rejects the run. *)
Fixpoint clip (k:nat) r :=
  match k with
  | O => Tail (status r)
  | S j => match r with Tail m => Tail m | More a w m => More a (clip j w) m end
  end.
Lemma clip_ok k : forall r v, denotes r v -> denotes (clip k r) v.
Proof.
  induction k as [|k IH]; [exact known|]. intros [m|a r m] v H; [exact H|].
  destruct H as (s&->&P&Q). exists s. auto.
Qed.
Lemma shorten k : forall l u, exists x, pile l u = pile (firstn k l) x.
Proof.
  induction k as [|k IH]; intros [|a w] u; try solve [eexists; reflexivity].
  destruct (IH w u) as [x H]. exists x. cbn [firstn pile]. now rewrite H.
Qed.
Definition keep := 2048.
Local Opaque keep.
Definition trim (f:west -> east -> result) l r :=
  match f l r with
  | At a b => At (firstn keep a) (clip keep b)
  | Failed => Failed
  end.
Lemma trim_ok f : sound f -> sound (trim f).
Proof.
  intros H l r a b E c R. unfold trim in E.
  destruct (f l r) as [w z|] eqn:J; [|discriminate].
  injection E as <- <-. destruct (H _ _ _ _ J c R) as (d&P&u&v&V&Gv&->).
  eexists. split; [exact P|]. destruct (shorten keep w u) as [x T].
  exists x,v. rewrite T. auto using clip_ok.
Qed.

(* Iterate f k times followed by one invocation of g. *)
Fixpoint run f g k l r :=
  match k with
  | O => g l r
  | S j => match f l r with
    | At a b => run f g j a b
    | Failed => Failed end
  end.
Lemma run_ok f g k : sound f -> sound g -> sound (run f g k).
Proof.
  intros F H. induction k as [|k IH]; [exact H|].
  intros l r a b E c R. cbn [run] in E.
  destruct (f l r) as [w z|] eqn:J; [|discriminate].
  destruct (F _ _ _ _ J c R) as (d&P&Q).
  destruct (IH _ _ _ _ E d Q) as (e&T&U).
  exists e. split; [eapply progress_trans; eassumption|assumption].
Qed.
Definition play t := run (advance t) (advance t).
Definition chunk t := trim (play t 4095).
Definition replay t n j := run (chunk t) (play t j) n.
Lemma replay_ok t n j : audit t = true -> sound (replay t n j).
Proof.
  intro H. apply run_ok; [apply trim_ok|]; apply run_ok; exact (advance_ok t H).
Qed.
Local Transparent width table slow audit pos keep fuel.

(* A checkpoint fixes only a finite number of cells to the left of C.
   All other cells may vary, subject to the right stream contract. *)
Definition covers (xs:list sym) c :=
  exists u v, good v /\ c = (u <* xs {{C}}> v).
Definition link xs ys := forall c, covers xs c ->
  exists d, covers ys d /\ c -->+ d.
Lemma together x y z : link x y -> link y z -> link x z.
Proof.
  intros P Q c H. destruct (P c H) as (d&R&T).
  destruct (Q d R) as (e&S&U). exists e. split; [exact S|].
  eapply progress_trans; eassumption.
Qed.

Fixpoint flat l :=
  match l with [] => [] | a::w => bits a ++ flat w end.
Lemma flat_ok l u : flat l *> u = pile l u.
Proof.
  induction l; [reflexivity|]. cbn [flat pile]. now rewrite Str_app_assoc, IHl.
Qed.
Fixpoint unpack r :=
  match r with Tail _ => [] | More a w _ => bits a ++ unpack w end.
Fixpoint bottom r :=
  match r with Tail m => m | More _ w _ => bottom w end.
Lemma unpack_ok r : forall v, denotes r v ->
  exists t, holds (bottom r) t /\ v = unpack r *> t.
Proof.
  induction r as [m|a r IH m]; intros v H; [now exists v|].
  destruct H as (s&->&P&_). destruct (IH s P) as (t&Q&->).
  exists t. split; [exact Q|]. cbn [unpack]. now rewrite Str_app_assoc.
Qed.

Fixpoint starts (xs ys:list sym) :=
  match xs,ys with
  | [],_ => true
  | S0::u,S0::v | S1::u,S1::v => starts u v
  | _,_ => false
  end.
Lemma starts_ok xs : forall ys, starts xs ys = true -> exists zs, ys = xs ++ zs.
Proof.
  induction xs as [|[] xs IH]; intros ys H; [now exists ys| |].
  all: destruct ys as [|[] ys]; try discriminate;
    destruct (IH ys H) as (zs&->); now exists zs.
Qed.

(* Take the last trip on individual cells, so the intended cut may be
   in the interior of a block. Match the left prefix before testing
   the right stream. *)
Definition found xs m (a:T) :=
  match a with
  | Build_T l r C R =>
    if starts xs l then match tag r m with G => true | _ => false end else false
  | _ => false
  end.
Lemma found_ok xs m a u v : holds m v -> found xs m a = true ->
  covers xs (to_config a u v).
Proof.
  intros H E. destruct a as [l r [] []]; try discriminate.
  cbn [found] in E. destruct (starts xs l) eqn:S; [|discriminate].
  pose proof (tag_ok r _ _ H) as W. destruct (tag r m); try discriminate.
  destruct (starts_ok _ _ S) as (ys&->). exists (ys *> u),(r *> v).
  split; [exact W|]. cbn [to_config]. now rewrite Str_app_assoc.
Qed.

Fixpoint finish f xs m a :=
  match f with
  | O => false
  | S j => if found xs m a then true else
      match BoundedConfig.step tm a with
      | None => false
      | Some b => finish j xs m b
      end
  end.
Lemma finish_ok f xs m u v : holds m v -> forall a,
  finish f xs m a = true -> exists d, covers xs d /\ to_config a u v -->* d.
Proof.
  intros H. induction f as [|j IH]; intros a E; [discriminate|].
  cbn [finish] in E. destruct (found xs m a) eqn:F.
  - eexists. split; [exact (found_ok _ _ _ u _ H F)|apply evstep_refl].
  - pose proof (BoundedConfig.step_spec tm a) as T.
    destruct (BoundedConfig.step tm a) as [b|]; [|discriminate].
    destruct (IH b E) as (d&P&Q). exists d. split; [exact P|].
    eapply evstep_step; [exact (T u v)|exact Q].
Qed.

Definition last_trip xs z :=
  match z with
  | Failed => false
  | At l r => finish fuel xs (bottom r)
      (Build_T (S1::S0::unpack r) (flat l) D L)
  end.
Local Opaque fuel table.
Lemma last_ok xs l r c : last_trip xs (At l r) = true -> region l r c ->
  exists d, covers xs d /\ c -->+ d.
Proof.
  intros E (u&v&V&Gv&->). destruct (unpack_ok _ _ V) as (t&H&T).
  unfold last_trip in E. destruct (finish_ok _ _ _ u _ H _ E) as (d&P&Q).
  exists d. split; [exact P|].
  eapply progress_evstep_trans; [exact (proj1 Gv _)|].
  cbn [to_config Str_app] in Q. rewrite flat_ok in Q. now rewrite T.
Qed.
Local Transparent fuel table.

(* Use n batches of 4096, j+1 further advances and a final trip. *)
Definition section n j x y :=
  last_trip (flat y) (replay table n j x (Tail G)).
Definition leads x y := link (flat x) (flat y).
Lemma leads_trans x y z : leads x y -> leads y z -> leads x z.
Proof. exact (together _ _ _). Qed.
Local Opaque table.
Lemma section_ok n j x y : section n j x y = true -> leads x y.
Proof.
  unfold section. destruct (replay table n j x (Tail G)) as [l r|] eqn:E;
    [|discriminate].
  intros T c (u&v&H&->).
  assert (W : region x (Tail G) (u <* flat x {{C}}> v)).
  { exists u,v. rewrite flat_ok. auto. }
  destruct (replay_ok table n j audited _ _ _ _ E _ W) as (d&P&Q).
  destruct (last_ok _ _ _ _ T Q) as (e&U&V).
  exists e. split; [exact U|eapply progress_trans; eassumption].
Qed.
Local Transparent table.

Definition zeros := pack (repeat S0 width).
Definition initial := pack (firstn 12 seed) :: pack (skipn 12 seed) :: repeat zeros 256.
Lemma blank_pile k : pile (repeat zeros k) zero = zero.
Proof.
  induction k; [reflexivity|]. cbn [repeat pile]. rewrite IHk.
  unfold zero. solve_const0_eq.
Qed.
Lemma entry : exists c, c0 -->* c /\ covers (flat initial) c.
Proof.
  eexists. split; [exact boot|].
  exists zero,([1;0;1;1;1;0]%sym *> zero). split; [exact ending_good|].
  rewrite flat_ok. unfold initial. cbn [pile]. now rewrite blank_pile.
Qed.
Lemma criterion x : leads initial x -> leads x x -> ~halts tm c0.
Proof.
  intros P Q. destruct entry as (c&E&H).
  destruct (P c H) as (d&K&J).
  eapply multistep_nonhalt; [exact E|].
  eapply multistep_nonhalt; [exact (progress_evstep _ _ _ J)|].
  eapply progress_nonhalt; [exact Q|exact K].
Qed.

(* Checkpoint words use 12-bit integers with the nearest cell in bit 0. *)
Fixpoint read12 (k:nat) (a:int) : list sym :=
  match k with
  | O => []
  | S j => (if Uint63.eqb (Uint63.land a 1%uint63) 0%uint63 then S0 else S1)
      :: read12 j (Uint63.lsr a 1%uint63)
  end.
Definition blocks := map (fun a => pack (read12 width a)).

(* Checkpoints give a left prefix in head-first order. The rest of
   the left tape and the whole right stream are quantified afresh at
   every join. Trip numbers count from the cut at step 416. *)

(* Trip 8,915, 336 cells. *)
Definition w01 := blocks [
  442;1123;1493;855;2662;1495;1879;3925;2681;2986;1338;3445;
  2549;3409;3445;1365;1639;3270;3412;2677;3003;2622;1502;2483;
  1274;3747;1755;3354]%uint63.

(* Trip 20,983,026, 264 cells. *)
Definition w02 := blocks [
  838;3019;1641;1403;1699;2716;3755;1755;794;3322;3304;397;
  3507;1236;1310;1629;3178;2984;1502;3725;1243;1635]%uint63.

(* Trip 43,056,149, 288 cells. *)
Definition w03 := blocks [
  442;1123;1639;2259;3270;1396;2483;2298;2474;3756;3398;1589;
  1958;3541;1256;3661;2918;3561;3916;3405;1639;819;3413;3541]%uint63.

(* Trip 71,309,464, 336 cells. *)
Definition w04 := blocks [
  2662;819;1885;2990;1489;3287;3541;2984;3450;3397;2613;3563;
  2728;870;413;2749;1514;2519;826;1491;2677;2746;3758;2717;
  855;1962;2445;2861]%uint63.

(* Trip 96,478,476, 396 cells. *)
Definition w05 := blocks [
  1850;1877;1123;445;397;3421;2813;2734;2854;3182;1640;1402;
  1877;2662;3283;1958;3541;1006;3354;373;397;309;2717;1585;
  2444;2985;1753;3407;424;2517;1914;2677;3281]%uint63.

(* Trip 121,643,017, 372 cells. *)
Definition w06 := blocks [
  3770;1122;3751;2298;2257;3289;1256;3285;3741;1854;2257;1722;
  3724;2517;4078;1356;4053;1503;1495;3543;792;3398;1131;2957;
  1705;3788;442;2749;1402;1647;1002]%uint63.

(* Trip 146,812,288, 300 cells. *)
Definition w07 := blocks [
  442;931;397;1699;2726;3283;3314;1868;3445;1397;3421;2247;
  1642;2730;2713;3407;2613;2611;1706;3934;2662;1879;2551;2662;
  3737]%uint63.

(* Trip 171,980,734, 348 cells. *)
Definition w08 := blocks [
  442;3165;4008;1876;2445;2793;1350;1373;3479;2259;817;3005;
  3482;3750;3354;3725;1350;2467;2729;3262;3923;1305;2717;1753;
  2260;2918;1305;431;3741]%uint63.

(* Trip 197,149,508, 348 cells. *)
Definition w09 := blocks [
  442;3171;1256;1661;3060;1134;1879;1021;3005;1723;1334;2727;
  3278;3444;2459;1338;2007;851;3754;1126;1885;3725;418;2717;
  2761;1367;3379;3404;1863]%uint63.

(* Trip 222,306,560, 348 cells. *)
Definition w10 := blocks [
  1258;2517;3354;1349;3541;3421;1273;2749;3887;4054;1755;2554;
  2730;2703;2679;3386;3176;3752;2804;2779;3307;1129;2973;3322;
  1012;1493;2723;1870;1845]%uint63.

(* Trip 247,471,215, 348 cells. *)
Definition w11 := blocks [
  442;1635;3450;1589;2260;2990;1338;1123;2717;1771;852;3226;
  838;851;1870;2517;4010;3444;2677;2734;427;1635;3386;3480;
  1627;2005;1244;1229;2701]%uint63.

(* Trip 272,642,054, 396 cells. *)
Definition w12 := blocks [
  442;925;2701;1875;1134;2677;3770;2004;442;1331;3743;3398;
  2247;430;3379;1493;3293;2804;3406;877;2986;1402;3413;1741;
  2234;1274;1367;2983;794;2662;1875;2813;2862]%uint63.

(* Trip 297,807,587, 336 cells. *)
Definition w13 := blocks [
  1258;2467;3429;2792;3758;3270;1334;3811;2001;3306;1877;1493;
  1653;2676;2730;2662;2513;3355;3397;3817;3755;3420;2701;1241;
  4029;3924;1381;855]%uint63.

(* Trip 322,973,499, 312 cells. *)
Definition w14 := blocks [
  442;2261;1585;2982;1706;3750;3675;3450;1464;3445;2024;3051;
  1129;3351;1639;3419;3451;1768;422;3379;1677;1958;2805;2779;
  2731;1131]%uint63.

(* Trip 348,140,983, 348 cells. *)
Definition w15 := blocks [
  826;1691;1942;838;1962;2677;2671;2986;2014;2794;3758;3724;
  1759;2611;1402;3743;1363;3747;2794;1911;1367;3741;1918;823;
  2613;2731;819;3747;1676]%uint63.

(* Trip 373,297,405, 336 cells. *)
Definition w16 := blocks [
  1258;3789;877;3789;4011;3916;2457;2862;2793;3754;3763;3325;
  1868;3541;2472;1641;851;1862;1229;2973;1862;1373;2717;3482;
  1126;3751;2804;3923]%uint63.

(* Trip 398,470,956, 336 cells. *)
Definition w17 := blocks [
  442;3379;1351;3751;1130;2613;1131;3031;1350;3925;2265;3226;
  2515;2458;2794;1739;1862;1699;1702;2612;1771;3924;1785;3314;
  2472;1357;1397;2463]%uint63.

(* Trip 423,626,981, 288 cells. *)
Definition w18 := blocks [
  2746;3270;2700;3386;1304;1629;2003;2259;2986;1873;3482;1862;
  1917;1647;3411;1493;893;1365;3725;2719;3923;3354;1335;2269]%uint63.

(* Trip 448,804,640, 384 cells. *)
Definition w19 := blocks [
  3770;1492;3359;1304;3287;1778;2459;845;2811;3262;2715;3354;
  3755;2259;2246;1358;3927;1769;1012;855;1913;2963;2794;2675;
  794;2490;1001;1850;1770;3439;1999;1642]%uint63.

(* Trip 473,959,800, 336 cells. *)
Definition w20 := blocks [
  1850;3165;744;3270;2804;2606;1486;3413;2668;3258;3750;3398;
  1741;1274;419;2483;4014;2700;2679;2734;3262;3770;1236;854;
  2662;747;411;2813]%uint63.

(* Trip 499,133,261, 348 cells. *)
Definition w21 := blocks [
  1350;1365;1365;3059;3753;1740;1530;735;1003;3445;2805;1258;
  3759;2763;1850;1373;1885;3421;885;826;1706;434;1877;2549;
  2865;3933;2669;2255;2513]%uint63.

(* Trip 524,297,369, 252 cells. *)
Definition w22 := blocks [
  442;3413;844;2715;2703;939;3747;1365;1397;1251;3487;3762;
  1331;3709;2494;1638;3750;2717;3755;3910;3737]%uint63.

(* Trip 549,468,436, 372 cells. *)
Definition w23 := blocks [
  442;1693;2726;2795;2609;2867;425;1635;890;1691;3990;3406;
  2677;1134;445;3445;2456;3921;793;2515;3539;1639;3923;3429;
  1639;3028;838;2259;3281;2804;2001]%uint63.

(* Trip 574,634,141, 348 cells. *)
Definition w24 := blocks [
  3770;2612;847;3306;1639;1483;1879;3789;1131;1703;2738;4074;
  3285;2868;839;2794;2699;3051;1641;2515;1402;2467;1001;1755;
  2611;3262;3739;859;4010]%uint63.

(* Trip 599,799,936, 264 cells. *)
Definition w25 := blocks [
  3770;1228;1373;2613;2746;3409;1721;1492;2727;2871;1641;2459;
  3821;1330;2495;2746;1875;2613;3033;2986;3354;3029]%uint63.

(* Trip 624,963,565, 372 cells. *)
Definition w26 := blocks [
  3770;3276;1000;2003;1875;501;3413;1128;1661;1003;3450;1365;
  2615;1241;1149;2445;3177;1356;2615;851;1239;2718;2551;3770;
  3578;3916;2662;3281;4006;2445;1641]%uint63.

End Stream106785.
