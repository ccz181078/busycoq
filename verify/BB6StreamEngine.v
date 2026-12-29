(* BB6 #106785. Stream invariant and return data from BusyCoq PR #169
   by BGGBacioiuC, with the block-exit method of BB6PairEngine. *)
From BusyCoq Require Import Individual62.
From Coq Require Import String List Lia Compare_dec PeanoNat PrimInt63.
From Coq Require Uint63 PArray.
Import ListNotations PArray.PArrayNotations BoundedConfig.
Local Close Scope sym_scope.
Local Open Scope nat_scope.

Module Stream106785.
Definition tm := Eval compute in (TM_from_str "1RB1LD_1RC0RC_1LD0RE_0LB0LA_0RF1LA_---1RC").
Notation "x -->* y" := (x -[tm]->* y) (at level 40).
Notation "x -->+ y" := (x -[tm]->+ y) (at level 40).
Definition pass (q:state) (r:side) (p:state) (s:side) :=
  forall l, l {{q}}> r -->+ l <{{p}} s.
Definition bounce r := pass C r D (S1 >> S0 >> r).
Definition good r := bounce r /\
  exists u v, pass F r A u /\ pass B u A v /\ pass E v D (S1 >> S0 >> r).
(* Each calculation suspends at a call to the unknown suffix. *)
Ltac strip_word :=
  unfold bounce, pass in *; intro l;
  repeat first [solve [finish] | step |
    match goal with h : forall l : side, _ -->+ _ |- _ => follow11 h end].

Lemma wordU r : good r -> good ([1;0;1;1;0]%sym *> r).
Proof.
  intros (_&s&t&Hf&Hb&He). split; [strip_word|].
  exists ([0;1;1;1;0]%sym *> r), ([0;1;0;1;1]%sym *> t).
  repeat split; strip_word.
Qed.
Lemma wordV r : bounce r -> good ([1;0;1;1;1]%sym *> r).
Proof.
  intro H. split; [strip_word|].
  exists ([0;1;1;1;1]%sym *> r), ([0;1;0;1;1;1;0]%sym *> r).
  repeat split; strip_word.
Qed.
Lemma wordZ r : bounce r -> good ([1;0;1;1;1;0]%sym *> r).
Proof.
  intro H. split; [strip_word|].
  exists ([0;1;1;1;1;0]%sym *> r), ([0;1;0;1;1;1]%sym *> r).
  repeat split; strip_word.
Qed.

Definition zero := 0inf%sym.
Lemma ending_good : good ([1;0;1;1;1;0]%sym *> zero).
Proof.
  apply wordZ. intro l. unfold zero.
  apply multistep_progress with (n:=0); apply multistep_c_spec; solve_const0_eq.
Qed.
Definition seed : list sym := <[1;1;1;0;1;0;0;0;1;1;0;1;1;1;1;0;1;0;0;0;1;1;0]%sym.
Lemma boot : c0 -->* zero <* seed {{C}}> [1;0;1;1;1;0]%sym *> zero.
Proof.
  apply evstep_c_spec. exists 416. unfold zero. solve_const0_eq.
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
  all: first [exact (wordU s H) | exact (wordV s (proj1 H)) | exact (wordZ s (proj1 H))].
Qed.
Definition tag xs p := fold_right prepend p xs.
Lemma tag_ok xs p r : holds p r -> holds (tag xs p) (xs *> r).
Proof. induction xs; cbn [tag fold_right Str_app]; auto using prep_ok. Qed.


(* A sentinel bit makes the code injective even for short blocks.
   Audit the actual table rather than reasoning about indices or updates. *)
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
  induction n as [|n IH] in xs |- *; intros H; destruct xs as [|[] w];
    try (now left); cbn in H; try lia; right; apply in_or_app;
    [left|right]; apply in_map; auto using le_S_n.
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
Proof. native_check_eq. Qed.

(* Cache the right-language automaton at each cut: the next return
   can expose earlier blocks, so we may not discard them immediately. *)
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
  match l with
  | a::u => if andb (small b) (small a) then
      match le_dec (List.length (bits b ++ bits a)) width with
      | Specif.left e => make_block _ e :: u | _ => b::l end
    else b::l
  | [] => [b] end.
Lemma addL_ok b l u : pile (addL b l) u = bits b *> pile l u.
Proof.
  destruct l as [|a w]; [reflexivity|]. unfold addL.
  destruct (andb _ _); [|reflexivity].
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
(* A cut is taken just AFTER the C return. Only a certified C entry
   may discharge the last step of travel. *)
Definition home (x y:side) := x <{{D}} (S1 >> S0 >> y).
Definition region l r c := exists u v, denotes r v /\ c = home (pile l u) v.
Definition reached c z := match z with
  | Failed => True | At l r => exists d, c -->+ d /\ region l r d end.
Lemma earlier c d z : c -->+ d -> reached d z -> reached c z.
Proof.
  destruct z; [|auto]. intros H (e&P&Q). exists e.
  split; [eapply progress_trans; eassumption|assumption].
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
      eexists. split; [exact (proj1 Gv (pile l u))|now exists u,v].
    + destruct r as [m|a w m]; [exact I|].
      destruct V as (s&->&P&_). pose proof (cross t H R q a (pile l u) s) as K.
      destruct (t.[pos R q (index a)]) as [p b|p b|]; [ | | exact I].
      * eapply earlier; [exact K|]. exact (IH L p l _ u _ (addR_ok b w s P)).
      * eapply earlier; [exact K|].
        specialize (IH R p (addL b l) w u s P). now rewrite addL_ok in IH.
Qed.

Definition ten := pack [1;0]%sym.
Definition fuel := 256 * 1024.
Local Opaque fuel.
Definition advance t l r := travel t fuel L D l (addR ten r).
Definition sound (fn:west -> east -> result) :=
  forall l r a b, fn l r = At a b ->
  forall c, region l r c -> exists d, c -->+ d /\ region a b d.

Lemma advance_ok t : audit t = true -> sound (advance t).
Proof.
  intros H l r a b E c (u&v&V&->).
  pose proof (travel_ok t H fuel L D l _ u _ (addR_ok ten r v V)) as K.
  fold (advance t l r) in K. now rewrite E in K.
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
Definition keep := 768.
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
  injection E as <- <-. destruct (H _ _ _ _ J c R) as (d&P&u&v&V&->).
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
Definition chunk t := trim (play t (16*1024-1)).
Definition replay t n j := run (chunk t) (play t j) n.
Lemma replay_ok t n j : audit t = true -> sound (replay t n j).
Proof.
  intro H. apply run_ok; [apply trim_ok|]; apply run_ok; exact (advance_ok t H).
Qed.
Local Transparent width table slow audit pos keep fuel.

(* At the very end only, locate the cut even inside a block. *)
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

Definition covers x := region x (Tail G).
Definition leads x y := forall c, covers x c ->
  exists d, covers y d /\ c -->+ d.
Lemma together x y z : leads x y -> leads y z -> leads x z.
Proof.
  intros P Q c H. destruct (P c H) as (d&R&T), (Q d R) as (e&S&U).
  exists e. split; [exact S|eapply progress_trans; eassumption].
Qed.
Definition found x m (a:T) :=
  match a with
  | Build_T l r C R =>
    match skip_prefix_list (flat x) l with
    | Some _ => match tag r m with G => true | _ => false end
    | _ => false end
  | _ => false end.
Fixpoint finish f xs m a :=
  match f with
  | O => false
  | S j => if found xs m a then true else
      match BoundedConfig.step tm a with
      | None => false
      | Some b => finish j xs m b
      end
  end.

Lemma finish_ok f x m u v : holds m v -> forall a, finish f x m a = true ->
  exists d, covers x d /\ to_config a u v -->+ d.
Proof.
  intros H. induction f as [|j IH]; intros a E; [discriminate|].
  cbn [finish] in E. destruct (found x m a) eqn:F.
  - destruct a as [l r [] []]; try discriminate.
    cbn [found] in F. destruct (skip_prefix_list _ _) as [z|] eqn:S; [|discriminate].
    apply skip_prefix_list_spec in S. subst l.
    pose proof (tag_ok r _ _ H) as W. destruct (tag r m); try discriminate.
    cbn [to_config]. rewrite Str_app_assoc,flat_ok.
    eexists. split; [|exact (proj1 W _)].
    exists (z *> u),(r *> v). auto.
  - pose proof (BoundedConfig.step_spec tm a) as T.
    destruct (BoundedConfig.step tm a) as [b|]; [|discriminate].
    destruct (IH b E) as (d&P&Q). exists d. split; [exact P|].
    eapply progress_step; [|exact Q]. exact (T u v).
Qed.

Definition section n j x y :=
  match replay table n j x (Tail G) with
  | Failed => false
  | At l r => finish fuel y (bottom r) (Build_T (S1::S0::unpack r) (flat l) D L)
  end.
Local Opaque table fuel.
Lemma section_ok n j x y : section n j x y = true -> leads x y.
Proof.
  unfold section. destruct (replay table n j x (Tail G)) as [l r|] eqn:E; [|discriminate].
  intros T c H.
  destruct (replay_ok table n j audited _ _ _ _ E _ H) as (d&P&u&v&V&->).
  destruct (unpack_ok _ _ V) as (s&Y&->).
  destruct (finish_ok _ _ _ u _ Y _ T) as (e&U&Q).
  cbn [to_config Str_app] in Q. rewrite flat_ok in Q.
  exists e. split; [exact U|eapply progress_trans; eassumption].
Qed.
Local Transparent table fuel.

Definition zeros := pack (repeat S0 width).
Definition initial := pack (firstn 12 seed) :: pack (skipn 12 seed) :: repeat zeros 256.
Lemma blank_pile k : pile (repeat zeros k) zero = zero.
Proof.
  induction k; [reflexivity|]. cbn [repeat pile]. rewrite IHk.
  unfold zero. solve_const0_eq.
Qed.

Lemma criterion x : leads initial x -> leads x x -> ~halts tm c0.
Proof.
  intros P Q. eapply multistep_nonhalt; [exact boot|].
  eapply multistep_nonhalt; [apply progress_evstep; exact (proj1 ending_good _)|].
  assert (h : covers initial (home (zero <* seed) ([1;0;1;1;1;0]%sym *> zero))).
  { exists zero,([1;0;1;1;1;0]%sym *> zero). split; [exact ending_good|].
    unfold initial. cbn [pile]. now rewrite blank_pile. }
  destruct (P _ h) as (d&K&J). eapply multistep_nonhalt; [exact (progress_evstep _ _ _ J)|].
  eapply progress_nonhalt; [exact Q|exact K].
Qed.

(* Each checkpoint contains only a short left prefix, nearest cell first. *)
Fixpoint read12 (k:nat) (a:int) : list sym :=
  match k with
  | O => []
  | S j => (if Uint63.eqb (Uint63.land a 1%uint63) 0%uint63 then S0 else S1)
      :: read12 j (Uint63.lsr a 1%uint63)
  end.
Definition blocks := map (fun a => pack (read12 width a)).

(* Trip 43056149. *)
Definition w3 := blocks [
  442;1123;1639;2259;3270;1396;2483;2298;2474;3756;3398;1589;
  1958;3541;1256;3661;2918;3561;3916;3405;1639;819;3413;3541]%uint63.

(* Trip 146812288. *)
Definition w7 := blocks [
  442;931;397;1699;2726;3283;3314;1868;3445;1397;3421;2247;
  1642;2730;2713;3407;2613;2611;1706;3934;2662;1879;2551;2662;
  3737]%uint63.

(* Trip 247471215. *)
Definition w11 := blocks [
  442;1635;3450;1589;2260;2990;1338;1123;2717;1771;852;3226;
  838;851;1870;2517;4010;3444;2677;2734;427;1635;3386;3480;
  1627;2005;1244;1229;2701]%uint63.

(* Trip 348140983. *)
Definition w15 := blocks [
  826;1691;1942;838;1962;2677;2671;2986;2014;2794;3758;3724;
  1759;2611;1402;3743;1363;3747;2794;1911;1367;3741;1918;823;
  2613;2731;819;3747;1676]%uint63.

(* Trip 448804640. *)
Definition w19 := blocks [
  3770;1492;3359;1304;3287;1778;2459;845;2811;3262;2715;3354;
  3755;2259;2246;1358;3927;1769;1012;855;1913;2963;2794;2675;
  794;2490;1001;1850;1770;3439;1999;1642]%uint63.

(* Trip 549468436. *)
Definition w23 := blocks [
  442;1693;2726;2795;2609;2867;425;1635;890;1691;3990;3406;
  2677;1134;445;3445;2456;3921;793;2515;3539;1639;3923;3429;
  1639;3028;838;2259;3281;2804;2001]%uint63.
End Stream106785.
