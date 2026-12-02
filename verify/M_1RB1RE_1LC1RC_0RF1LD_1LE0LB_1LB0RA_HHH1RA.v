From BusyCoq Require Import Individual62 ES_v3 Longitudinal Eqb Helper.
From Coq Require Import String Bool List NArith PeanoNat.
Import ListNotations.
Close Scope sym.
Open Scope list.
Open Scope nat_scope.

Module TM1.

(* The unchanged middle of PR #125, with the scan guards built into the heads. *)

Definition tm := Eval compute in (TM_from_str "1RB1RE_1LC1RC_0RF1LD_1LE0LB_1LB0RA_---1RA").

Definition U := flat_map (fun d => repeat S1 (1+d) ++ [S0]).

(* The distant right tail is not read during the translated cycle. *)
Fixpoint bits (n:nat) (z:N) : list Sym :=
  match n with
  | 0 => []
  | S n' => (if N.odd z then S1 else S0) :: bits n' (N.div2 z)
  end.
Definition prefix := bits 115 0x3dfbf7bdef7efdef7bdef7def7bbd.
Definition shift := bits 150 0x3bbf7ef7bf7eef7bdeef7bdefdfbbdefdfbdef.
Definition cycle r := [S1;S1;S0] *> 0inf%sym {{B}}> (S1 :: prefix) *> r.

Lemma cycle_step r : cycle r -[tm]->+ cycle (shift *> r).
Proof.
  unfold cycle. rewrite <-(is_all0_spec (repeat S0 512) eq_refl) at 1.
  rewrite <-(is_all0_spec (repeat S0 362) eq_refl) at 2.
  generalize (0inf%sym) as l; intro l; unfold prefix,shift.
  repeat rewrite <-Str_app_assoc; cbn [bits N.odd N.div2 repeat app]; es' & l r.
Qed.

Lemma cycle_nonhalt r : ~halts tm (cycle r).
Proof.
  apply (progress_nonhalt_simple tm _ cycle r).
  intro s; eexists; apply cycle_step.
Qed.

Inductive state := q0 | q1 | q2 | q3 | q4 | q5 | q6 | q7 | a0 | a1 | a2 | a3 | bad.
Definition one q (b:bool) :=
    match q,b with
    | q0,false=>q2 | q1,false=>q4 | q2,false=>q3 | q3,false=>q6
    | q4,false=>q5 | q7,false=>q0
    | q1,true=>q1 | q2,true=>q1 | q3,true=>q0 | q4,true=>q0
    | q5,true=>q7 | q6,true=>q7
    | a0,false=>a2 | a0,true=>a1 | a1,false=>a0
    | a2,true=>a3 | a3,false=>a1
    | _,_=>bad
    end.

Module D.
Definition run xs q := fold_left one xs q.
Lemma run_dead xs : run xs bad=bad.
Proof. induction xs as [|[]]; cbn; assumption || reflexivity. Qed.
(* Force the finite function at concatenation, not when a sweep reads it. *)
Definition memo (f:state->state) :=
  let p0:=f q0 in let p1:=f q1 in let p2:=f q2 in let p3:=f q3 in
  let p4:=f q4 in let p5:=f q5 in let p6:=f q6 in let p7:=f q7 in
  let r0:=f a0 in let r1:=f a1 in let r2:=f a2 in let r3:=f a3 in let d:=f bad in
  fun q=>match q with q0=>p0|q1=>p1|q2=>p2|q3=>p3|q4=>p4|q5=>p5|q6=>p6|q7=>p7
                     |a0=>r0|a1=>r1|a2=>r2|a3=>r3|bad=>d end.
Lemma memo_spec f q : memo f q=f q.
Proof. destruct q; reflexivity. Qed.
Inductive tree : (state->state)->Type :=
| Tip xs : tree (run xs)
| Fork f g (h:nat) (l:tree f) (r:tree g) : tree (memo (fun q=>g(f q))).
Record tape := T { lookup:state->state; root:tree lookup }.
Arguments T {lookup} _.
Fixpoint word {f} (t:tree f) := match t with Tip xs=>xs | Fork _ _ _ l r=>word l++word r end.
Definition view x := word (root x).
Definition leaf xs := T (Tip xs).
Definition none := leaf [].
Definition bit b := leaf [b].
Lemma lookup_spec x q : lookup x q=run (view x) q.
Proof.
  destruct x as [f t]; change (f q=run (word t) q); revert q; induction t; intro q; [reflexivity|].
  cbn [word]; unfold run in *; now rewrite memo_spec,fold_left_app,IHt1,IHt2.
Qed.
Definition empty x := match root x with Tip []=>true|_=>false end.
Lemma empty_spec x : empty x=true -> view x=[].
Proof. destruct x as [f [[|b bs]|]]; easy. Qed.
Definition rank x := match root x with Fork _ _ h _ _=>h | _=>0 end.
Definition parts x := match root x with Fork _ _ _ l r=>Some(T l,T r) | _=>None end.
Definition fork x y := T (Fork _ _ (S (Nat.max (rank x) (rank y))) (root x) (root y)).
Definition node x y :=
  match root x,root y with
  | Tip [],_=>y | _,Tip []=>x
  | Tip bs,Tip cs=>if List.length bs+List.length cs <=? 16 then leaf (bs++cs) else fork x y
  | _,_=>fork x y end.
Lemma node_spec x y : view(node x y)=view x++view y.
Proof. destruct x as [fx [[|b bs]|]], y as [fy [[|c cs]|]]; cbn [node root]; try now rewrite ?app_nil_r.
  destruct (_ <=? _); reflexivity. Qed.

(* At most one reassociation; the depth is just a heuristic. *)
Definition join x y :=
  if empty x then y else if empty y then x else
  if S (rank y) <? rank x then match parts x with Some(a,b)=>node a (node b y)|_=>node x y end
  else if S (rank x) <? rank y then match parts y with Some(a,b)=>node (node x a) b|_=>node x y end
  else node x y.

Lemma parts_spec x l r : parts x=Some(l,r) -> view x=view l++view r.
Proof. destruct x as [? []]; cbn; try discriminate; now injection 1 as <- <-. Qed.
Lemma join_spec x y : view(join x y)=view x++view y.
Proof.
  unfold join; destruct (empty x) eqn:X; [apply empty_spec in X; now rewrite X|].
  destruct (empty y) eqn:Y; [apply empty_spec in Y; now rewrite Y,app_nil_r|].
  repeat match goal with |- context[parts ?b] =>
     let E:=fresh in destruct (parts b) as [[? ?]|] eqn:E; [apply parts_spec in E|]
    | |- context[if ?c then _ else _] => destruct c end;
  rewrite !node_spec; repeat match goal with H:view ?x=_ |- context[view ?x] => rewrite H end; now rewrite ?app_assoc.
Qed.
Definition cons b := join (bit b).
Lemma cons_spec b x : view (cons b x)=b::view x.
Proof. apply join_spec. Qed.

(* The last legal cut in a short leaf is just an index. Its policy need
   not be verified: firstn and skipn always partition the same list. *)
Section Cut.
Context {A:Type} (step:A->tape->option A) (ok:A->bool).
Fixpoint last_cut q (xs:list bool) (whole:bool) (i:nat) (best:option nat) :=
  let best:=if ok q && (whole || match xs with []=>false|_=>true end) then Some i else best in
  match xs with []=>best | b::t=>match step q (bit b) with
    | Some u=>last_cut u t whole (S i) best | None=>best end end.
(* Try the right subtree first: its cuts are later. If it supplies no
   cut, keep that subtree intact and try the left. *)
Fixpoint seek {f} (t:tree f) q (whole:bool) : option(tape*tape) :=
  if whole && match step q (T t) with Some u=>ok u|_=>false end then Some(T t,none) else
  match t with
  | Tip xs=>match last_cut q xs whole 0 None with
    | Some k=>Some(leaf(firstn k xs),leaf(skipn k xs))|_=>None end
  | Fork _ _ _ l r=>
    match (match step q (T l) with Some u=>seek r u whole|_=>None end) with
    | Some(a,b)=>Some(join (T l) a,b)
    | None=>match seek l q true with Some(a,b)=>Some(a,join b (T r))|_=>None end end end.
Definition split q x whole := seek (root x) q whole.
Lemma split_spec q x whole a b : split q x whole=Some(a,b) -> view x=view a++view b.
Proof.
  destruct x as [f t]; unfold split; cbn [root]; change (seek t q whole=Some(a,b) -> word t=view a++view b).
  revert q whole a b; induction t; intros q whole a b E; cbn [seek] in E;
    lazymatch type of E with (if ?v then _ else _)=_ => destruct v end;
    try solve [injection E as <- <-; now rewrite app_nil_r].
  - destruct(last_cut _ _ _ _ _) eqn:H; [|discriminate]; injection E as <- <-; symmetry; apply firstn_skipn.
  - remember (match step q (T t1) with Some u=>seek t2 u whole|None=>None end) as o eqn:J in E.
    destruct o as [[u v]|].
    + destruct(step q (T t1)); [symmetry in J|discriminate]; injection E as <- <-.
      cbn [word]; rewrite join_spec,(IHt2 _ _ _ _ J),app_assoc; reflexivity.
    + destruct(seek t1 q true) as [[u v]|] eqn:H; [|discriminate]; injection E as <- <-.
      cbn [word]; rewrite join_spec,(IHt1 _ _ _ _ H),app_assoc; reflexivity.
Qed.
End Cut.
(* Accept after one flag for the front; accept every proper prefix for the back. *)
Definition pop x := match split
  (fun used y=>match used,root y with false,Tip [_]=>Some true | _,_=>None end)
  (fun b=>b) false x true with Some(a,t)=>match root a with Tip [b]=>Some(b,t)|_=>None end | _=>None end.
Definition pop_back x := match split (fun (_:unit) _=>Some tt) (fun _=>true) tt x false with
   Some(t,a)=>match root a with Tip [b]=>Some(b,t)|_=>None end | _=>None end.
Ltac pop_parts := match goal with |- context[split ?s ?ok ?q ?x ?e] =>
  let H:=fresh in destruct(split s ok q x e) as [[part1 part2]|] eqn:H;
  [apply split_spec in H|discriminate] end.
Lemma pop_spec x b y : pop x=Some(b,y) -> view x=b::view y.
Proof. unfold pop; pop_parts; destruct part1 as [f [[|c [|d t]]|]]; try discriminate; now injection 1 as <- <-. Qed.
Lemma pop_back_spec x b y : pop_back x=Some(b,y) -> view x=view y++[b].
Proof. unfold pop_back; pop_parts; destruct part2 as [f [[|c [|d t]]|]]; try discriminate; now injection 1 as <- <-. Qed.

End D.
Import D (empty, empty_spec).

Inductive mode := S0' | S1' | A'.
Definition boot p := match p with S0'=>q0 | S1'=>q1 | A'=>a0 end.
Definition landing q := match q with q0=>Some S0' | q1=>Some S1' | a0=>Some A' | _=>None end.
Definition live q := match q with bad=>false | _=>true end.

Notation scan := D.run.

(* The A signature keeps the leading 3. Its local encoding rotates the 2
   to the front, so both A tiles can use the same right-band operations. *)
Definition output q b : list nat :=
  match q,b with
  | q1,true=>[1] | q2,true | q4,true | q5,true=>[3]
  | q3,true | q6,true=>[5] | q7,false=>[2]
  | a0,true=>[3] | a2,true=>[2;3]
  | _,_=>[]
  end.
Fixpoint emit q xs :=
  match xs with []=>[] | b::t=>emit (one q b) t ++ output q b end.
Lemma emit_app x y q : emit q (x++y) = emit (scan x q) y ++ emit q x.
Proof.
  revert q; induction x; intro q; cbn [app emit D.run fold_left].
  - now rewrite app_nil_r.
  - rewrite IHx,app_assoc; reflexivity.
Qed.

Definition Lw xs := U (List.map (fun b:bool => if b then 1 else 0) xs).
Definition B_at (l r:side) := l {{B}}> r.
Definition guarded l := S1 >> l.

Lemma U_app xs ys : U (xs++ys)=U xs++U ys.
Proof. unfold U; apply flat_map_app. Qed.
Lemma Lw_app xs ys : Lw (xs++ys)=Lw xs++Lw ys.
Proof. unfold Lw; rewrite map_app; apply U_app. Qed.
Lemma Lw_guard xs l : exists t, Lw xs *> guarded l = guarded t.
Proof. destruct xs as [|[]]; eexists; reflexivity. Qed.

Definition ret_mode p : DH0 :=
  match p with S0'=>(B,S0 :: U [3]) | S1'=>(D,[S1;S1;S0] ++ U [1]) | A'=>(B,S0 :: U [3;2;3]) end.
Definition ret_at p (l r:side) := Streams.tl l {{{(ret_mode p,L)}}} r.
Definition recovered p xs :=
  match p,xs with A',_::_ => false::removelast xs | _,_=>xs end.

(* A recognized word is specified only by the effects of its two sweeps. *)
Definition band p xs q :=
  (forall l r, ret_at p (Lw xs *> guarded l) r -[tm]->*
               ret_at q (guarded l) (U (emit (boot p) xs) *> r)) /\
  (forall l r, B_at (guarded l) (U (emit (boot p) xs) *> r) -[tm]->*
               B_at (Lw (recovered p xs) *> guarded l) r).

Lemma band_cat p x t y q :
  scan x (boot p)=boot t ->
  recovered p (x++y) = recovered p x ++ recovered t y ->
  band p x t -> band t y q -> band p (x++y) q.
Proof.
  intros T V [L R] [L' R']; unfold band.
  rewrite emit_app,T,U_app,V,!Lw_app; split; intros l r; rewrite !Str_app_assoc.
  - destruct (Lw_guard y l) as [g G]. eapply evstep_trans; [rewrite G; apply L|rewrite <-G; apply L'].
  - destruct (Lw_guard (recovered t y) l) as [g G].
    eapply evstep_trans; [apply R'|rewrite G; apply R].
Qed.

Ltac check_word l r :=
  cbv [boot one output emit ret_at ret_mode B_at recovered removelast Lw U Nat.add List.map
       flat_map repeat app guarded Str_app to_DH_config];
  cbn [Streams.tl]; es' & l r.

(* Explore the DFA only until it dies or returns to a boundary state.
   On each first return Coq checks the actual machine on the short input
   just read. No separate lexer or table of machine-word rules. *)
Lemma band_complete p xs q : scan xs (boot p)=boot q -> band p xs q.
Proof.
  revert p xs q; fix IH 2; intros p xs q E; destruct p.
  all: match goal with |- band ?p _ _ =>
    let rec walk w s :=
      let tail := fresh "tail" in destruct s as [|[] tail]; cbn [D.run fold_left boot one] in E;
      [ destruct q; try discriminate; split; intros; apply evstep_refl
      | let w' := eval cbv in (w++[true]) in advance w' tail
      | let w' := eval cbv in (w++[false]) in advance w' tail ]
    with advance w tail :=
      let st := eval cbv in (scan w (boot p)) in
      lazymatch eval cbv in (landing st) with
      | Some ?t =>
        apply (band_cat p w t tail q); [ reflexivity
        | first [reflexivity | destruct tail; [reflexivity|];
                 unfold recovered; rewrite removelast_app by discriminate; reflexivity]
        | split; intros l r; check_word l r
        | apply IH; exact E ]
      | None => lazymatch st with
                | bad => change (scan tail bad=boot q) in E; rewrite D.run_dead in E; destruct q; discriminate
                | _ => walk w tail end
      end
    in walk (@nil bool) xs end.
Qed.
Definition tag p x := landing (D.lookup x (boot p)).
Lemma tag_scan p x q : tag p x=Some q -> scan (D.view x) (boot p)=boot q.
Proof.
  unfold tag; rewrite D.lookup_spec. destruct (scan _ _); cbn; try discriminate; injection 1 as <-; reflexivity.
Qed.
Lemma tag_spec p x q : tag p x=Some q -> band p (D.view x) q.
Proof. intro H; apply band_complete,tag_scan,H. Qed.

(* An ordinary step sees one literal cell; a sweep can consume a whole pack. *)
Notation "x >>= f" := (match x with Some a=>f a | None=>None end)
  (at level 40, left associativity).

Inductive buf (A:Type) := blank | cell (b:Sym) (t:buf A) | pack (x:A) (t:buf A).
Arguments blank {A}.
Arguments cell {A} _ _.
Arguments pack {A} _ _.
Definition pre {A} bs (s:buf A) := fold_right cell s bs.
Definition read {A} (s:buf A) :=
  match s with cell b t=>Some(b,t) | blank=>Some(S0,blank) | _=>None end.
Definition write {A} b (s:buf A) :=
  match b,s with S0,blank=>blank | _,_=>cell b s end.

Section Meaning.
Context {A:Type} (enc:A->list Sym).
Fixpoint buf_side (s:buf A) := match s with
  | blank=>0inf%sym | cell b t=>b >> buf_side t | pack a t=>enc a *> buf_side t end.
Lemma pre_spec bs s : buf_side (pre bs s) = bs *> buf_side s.
Proof. induction bs; [reflexivity|change (a >> buf_side (pre bs s)=a >> (bs *> buf_side s)); now rewrite IHbs]. Qed.
Lemma read_spec s b t : read s=Some(b,t) -> buf_side s = b >> buf_side t.
Proof. destruct s; try discriminate; injection 1 as <- <-; reflexivity || apply const_unfold. Qed.
Lemma write_spec b s : buf_side (write b s) = b >> buf_side s.
Proof. destruct s,b; reflexivity || apply const_unfold. Qed.
End Meaning.

Definition Lenc := fun x=>Lw (D.view x).
Definition Renc := fun '(p,x)=>U(emit (boot p) (D.view x)).
Notation Lside := (buf_side Lenc).
Notation Rside := (buf_side Renc).

Definition Lwrap x s := if empty x then s else pack x s.
Definition Rwrap (p:mode) x s := if empty x then s else pack (p,x) s.

Lemma Lwrap_spec x s : Lside (Lwrap x s) = Lenc x *> Lside s.
Proof. unfold Lwrap; destruct (empty x) eqn:E; [apply empty_spec in E; unfold Lenc; now rewrite E|reflexivity]. Qed.
Lemma Rwrap_spec p x s : Rside (Rwrap p x s) = Renc (p,x) *> Rside s.
Proof. unfold Rwrap; destruct (empty x) eqn:E; [apply empty_spec in E; unfold Renc; now rewrite E|reflexivity]. Qed.
Definition unL (s:buf D.tape) := match s with pack x t=>match D.pop x with
  | Some(b,y)=>pre (Lw [b]) (Lwrap y t) | None=>s end | _=>s end.

(* The same search either takes an accepted prefix or exposes the last
   word of a right band, by forbidding the cut at the very end. *)
Definition cut_band p x whole :=
  D.split (fun q w=>let u:=D.lookup w q in if live u then Some u else None)
    (fun q=>match landing q with Some _=>true|_=>false end) (boot p) x whole >>= fun '(a,b)=>
    tag p a >>= fun q=>Some(a,b,q).
Lemma cut_band_spec p x whole a b q : cut_band p x whole=Some(a,b,q) ->
  D.view x=D.view a++D.view b /\ tag p a=Some q.
Proof. unfold cut_band; destruct(D.split _ _ _ _ _) as [[u v]|] eqn:S; [|discriminate].
  destruct(tag p u) eqn:T; [|discriminate]; injection 1 as <- <- <-; eauto using D.split_spec. Qed.
Definition unR (s:buf (mode*D.tape)) := match s with pack (p,x) t=>match cut_band p x false with
  | Some(a,b,q)=>pre (U(emit (boot q) (D.view b))) (Rwrap p a t) | None=>s end | _=>s end.

Lemma unL_spec s : Lside (unL s)=Lside s.
Proof.
  destruct s as [| |x u]; cbn [unL]; try reflexivity.
  destruct(D.pop x) as [[b y]|] eqn:Y; [|reflexivity].
  rewrite pre_spec,Lwrap_spec; cbn [buf_side]; unfold Lenc.
  now rewrite (D.pop_spec _ _ _ Y),<-Str_app_assoc,<-Lw_app.
Qed.
Lemma unR_spec s : Rside (unR s)=Rside s.
Proof.
  destruct s as [| |[p x] u]; cbn [unR]; try reflexivity.
  destruct(cut_band p x false) as [[[a b] q]|] eqn:C; [|reflexivity].
  destruct(cut_band_spec _ _ _ _ _ _ C) as [V T].
  rewrite pre_spec,Rwrap_spec; cbn [buf_side]; unfold Renc.
  now rewrite V,emit_app,(tag_scan _ _ _ T),U_app,Str_app_assoc.
Qed.

Definition getL s := read (unL s).
Definition getR s := read (unR s).
Lemma getL_spec s b t : getL s=Some(b,t) -> Lside s=b >> Lside t.
Proof. rewrite <-(unL_spec s); apply read_spec. Qed.
Lemma getR_spec s b t : getR s=Some(b,t) -> Rside s=b >> Rside t.
Proof. rewrite <-(unR_spec s); apply read_spec. Qed.

(* A left literal word, short or long, starts with 1. For a fork only
   the leftmost leaf is needed; an empty leaf may conservatively fail. *)
Fixpoint occupied {f} (t:D.tree f) : bool := match t with
  | D.Tip []=>false | D.Tip _=>true | D.Fork _ _ _ l _=>occupied l end.
Lemma occupied_spec {f} (t:D.tree f) : occupied t=true -> D.word t<>[].
Proof. induction t; cbn; [destruct xs; easy|intros E H; apply app_eq_nil in H; intuition]. Qed.
Definition starts1 (s:buf D.tape) :=
  match s with cell S1 _=>true | pack x _=>occupied (D.root x) | _=>false end.
Lemma starts1_spec s : starts1 s=true -> exists r, Lside s=guarded r.
Proof.
  destruct s as [|[] t|x t]; cbn; try discriminate; intro H; try (eexists; reflexivity).
  apply occupied_spec in H; change (D.view x<>[]) in H; unfold Lenc.
  destruct (D.view x) as [|[] xs]; [contradiction|eexists; reflexivity|eexists; reflexivity].
Qed.

(* Short head/entry words can straddle a band boundary. *)
Fixpoint stripR bs s :=
  match bs with []=>Some s | b::bs=>getR s >>= fun '(c,t)=>
    if sym_eqb b c then stripR bs t else None end.
Lemma stripR_spec bs s t : stripR bs s=Some t -> Rside s=bs *> Rside t.
Proof.
  revert s; induction bs as [|b bs IH]; intros s E; [now injection E as <-|].
  cbn [stripR] in E; destruct(getR s) as [[c u]|] eqn:G; [|discriminate].
  rewrite (getR_spec _ _ _ G); destruct b,c; try discriminate; now rewrite (IH u E).
Qed.

(* Gather only at sweep time; a packed suffix needs no inspection. *)
Definition consL b (z:D.tape*buf D.tape) := let '(x,t):=z in (D.cons b x,t).
Fixpoint gather (s:buf D.tape) :=
  match s with
  | cell S1 (cell S0 t)=>consL false (gather t)
  | cell S1 (cell S1 (cell S0 t))=>consL true (gather t)
  | pack x t=>(x,t) | _=>(D.none,s) end.

Definition glueL x s := let '(y,t):=gather s in Lwrap (D.join x y) t.

Definition choose p s :=
  let '(x,t):=gather s in cut_band p x (starts1 t) >>= fun '(a,b,q)=>
  if empty a then None else Some(a,Lwrap b t,q).

Record config := Cfg { st:Q; heading:dir; lhs:buf D.tape; rhs:buf (mode*D.tape) }.
Definition dc c :=
  match c with Cfg q L l r=>Lside l <{{q}} Rside r | Cfg q R l r=>Lside l {{q}}> Rside r end.

Definition on_cell q b l r :=
  tm(q,b) >>= fun '(w,e,k) =>
  Some(match e with L=>Cfg k L l (write w r) | R=>Cfg k R (write w l) r end).
Definition raw c := match c with
  | Cfg q L l r=>getL l >>= fun '(b,t)=>on_cell q b t r
  | Cfg q R l r=>getR r >>= fun '(b,t)=>on_cell q b l t end.

(* Each mode carries its own return signature. B may try A before S0. *)
Definition left_pass p l r :=
  stripR (snd(ret_mode p)) r >>= fun u =>
  choose p (cell S1 (unL l)) >>= fun '(w,s,q) =>
  match getL s with
  | Some(S1,t)=>Some(Cfg (fst(ret_mode q)) L t (pre (snd(ret_mode q)) (Rwrap p w u)))
  | _=>None end.
Definition left_jump q l r :=
  match q with
  | B=>match left_pass A' l r with Some c=>Some c | None=>left_pass S0' l r end
  | BB62.D=>left_pass S1' l r | _=>None end.

Definition right_jump l r :=
  match r with pack (p,x) t=>
  if starts1 l then
  if match tag p x with Some _=>true|None=>false end then
  match p with
  | S0' | S1'=>Some(Cfg B R (glueL x l) t)
  | A' => match D.pop_back x with
          | Some(false,y)=>Some(Cfg B R (pre (Lw [false]) (glueL y l)) t)
          | _=>None end
  end else None else None | _=>None end.
Definition next c :=
  let '(Cfg q d l r):=c in
  match (match d with L=>left_jump q l r | R=>match q with B=>right_jump l r|_=>None end end) with
  | Some x=>Some x | None=>raw c end.

Fixpoint zeros (s:buf D.tape) := match s with blank=>true | cell S0 t=>zeros t | _=>false end.
Definition entry c :=
  match c with
  | Cfg B R (cell S1 (cell S1 t)) r =>
    if zeros t then match stripR (S1::prefix) r with Some _=>true | _=>false end else false
  | _=>false end.

Definition tick c :=
  if entry c then inr true else
  match next c with Some x=>inl x | None=>inr false end.
Definition initial := Cfg A R blank blank.
Definition check n := match N_iter_until tick (inl initial) n with inr b=>b|_=>false end.

Lemma gather_spec s x t : gather s=(x,t) -> Lside s=Lenc x *> Lside t.
Proof.
  revert s x t; fix IH 1; intros s x t E.
  destruct s as [|[] [|[] u|]|]; try solve [now injection E as <- <-].
  all: let word b u :=
    change (consL b (gather u)=(x,t)) in E; destruct (gather u) as [y z] eqn:G;
    injection E as <- <-; change (Lw [b] *> Lside u=Lenc (D.cons b y) *> Lside z);
    rewrite (IH u _ _ G); unfold Lenc; rewrite D.cons_spec; reflexivity in
    first [word false u | destruct u as [|[] u|]; try solve [now injection E as <- <-]; word true u].
Qed.

Lemma glueL_spec x s : Lside (glueL x s)=Lenc x *> Lside s.
Proof.
  unfold glueL; destruct(gather s) as [y t] eqn:G; rewrite Lwrap_spec,(gather_spec _ _ _ G).
  unfold Lenc; now rewrite D.join_spec,Lw_app,Str_app_assoc.
Qed.
Lemma choose_spec p s x t q : choose p s=Some(x,t,q) ->
  band p (D.view x) q /\ Lside s = Lenc x *> Lside t.
Proof.
  unfold choose; destruct(gather s) as [y u] eqn:G.
  destruct(cut_band p y (starts1 u)) as [[[a b] k]|] eqn:C; [|discriminate].
  destruct(empty a); [discriminate|]; injection 1 as <- <- <-.
  destruct(cut_band_spec _ _ _ _ _ _ C) as [V T]; split; [now apply tag_spec|].
  rewrite (gather_spec _ _ _ G),Lwrap_spec; unfold Lenc; now rewrite V,Lw_app,Str_app_assoc.
Qed.

Lemma on_cell_sound q b l r t : on_cell q b l r=Some t ->
  (q;; Lside l {{b}} Rside r) -[tm]->* dc t.
Proof.
  unfold on_cell; destruct(tm(q,b)) as [[[w []] k]|] eqn:P; try discriminate;
    injection 1 as <-; cbn [dc]; rewrite write_spec; apply evstep_one;
    (apply step_left || apply step_right); exact P.
Qed.
Lemma raw_sound c t : raw c=Some t -> dc c -[tm]->* dc t.
Proof.
  destruct c as [q [] l r]; cbn [raw dc].
  - destruct(getL l) as [[b u]|] eqn:E; [rewrite (getL_spec _ _ _ E); apply on_cell_sound|discriminate].
  - destruct(getR r) as [[b u]|] eqn:E; [rewrite (getR_spec _ _ _ E); apply on_cell_sound|discriminate].
Qed.

Lemma ret_at_view p l r :
  ret_at p (guarded l) r = l <{{fst(ret_mode p)}} (snd(ret_mode p) *> r).
Proof. destruct p; reflexivity. Qed.

Lemma left_pass_sound p l r c : left_pass p l r=Some c ->
  dc (Cfg (fst(ret_mode p)) L l r) -[tm]->* dc c.
Proof.
  unfold left_pass; destruct(stripR _ r) as [u|] eqn:R; [|discriminate].
  destruct(choose p (cell S1 (unL l))) as [[[w s] q]|] eqn:C; [|discriminate].
  destruct(getL s) as [[[|] t]|] eqn:T; try discriminate; injection 1 as <-.
  destruct(choose_spec _ _ _ _ _ C) as [Q W]; cbn [buf_side] in W.
  rewrite (getL_spec _ _ _ T),(unL_spec l) in W.
  cbn [dc]; rewrite (stripR_spec _ _ _ R),pre_spec,Rwrap_spec,<-!ret_at_view.
  change (guarded (Lside l)=Lenc w *> guarded (Lside t)) in W; rewrite W; apply (proj1 Q).
Qed.
Lemma left_jump_sound q l r c : left_jump q l r=Some c -> dc (Cfg q L l r) -[tm]->* dc c.
Proof.
  destruct q; cbn [left_jump]; try discriminate; [|apply (left_pass_sound S1')].
  destruct(left_pass A' l r) eqn:P; [injection 1 as <-; exact (left_pass_sound _ _ _ _ P)|apply (left_pass_sound S0')].
Qed.

Lemma right_jump_sound l r c : right_jump l r=Some c -> dc (Cfg B R l r) -[tm]->* dc c.
Proof.
  unfold right_jump; destruct r as [| |[p x] t]; try discriminate.
  destruct(starts1 l) eqn:G; [|discriminate]; destruct(starts1_spec _ G) as [z V].
  destruct(tag p x) as [q|] eqn:T; [|discriminate].
  pose proof (proj2 (tag_spec _ _ _ T) z (Rside t)) as P.
  rewrite <-V in P; cbn [dc buf_side]; destruct p.
  1,2: injection 1 as <-; cbn [dc]; rewrite glueL_spec; exact P.
  destruct(D.pop_back x) as [[[|] y]|] eqn:X; try discriminate.
  injection 1 as <-; change (B_at (Lside l) (Renc (A',x) *> Rside t) -[tm]->*
                            B_at (Lside (pre (Lw [false]) (glueL y l))) (Rside t)).
  rewrite pre_spec,glueL_spec.
  replace (recovered A' (D.view x)) with ([false]++D.view y) in P.
  - now rewrite Lw_app,Str_app_assoc in P.
  - rewrite (D.pop_back_spec _ _ _ X); destruct(D.view y) as [|b bs]; [reflexivity|].
    unfold recovered. rewrite removelast_app by discriminate. now rewrite app_nil_r.
Qed.
Lemma next_sound c t : next c=Some t -> dc c -[tm]->* dc t.
Proof.
  destruct c as [q d l r]; unfold next; destruct d.
  - destruct(left_jump q l r) eqn:J; [injection 1 as <-; now apply left_jump_sound|apply raw_sound].
  - destruct q; try apply raw_sound.
    destruct(right_jump l r) eqn:J; [injection 1 as <-; now apply right_jump_sound|apply raw_sound].
Qed.
Lemma zeros_side s : zeros s=true -> Lside s=0inf%sym.
Proof. induction s as [|[] s IH|]; cbn; try discriminate; auto. intro H; rewrite (IH H); symmetry; apply const_unfold. Qed.
Lemma entry_sound c : entry c=true -> exists r, dc c=cycle r.
Proof.
  destruct c as [q d l r]; destruct q,d; try discriminate.
  destruct l as [|[] [|[] t|]|]; cbn [entry]; try discriminate.
  destruct (zeros t) eqn:Z; [|discriminate].
  destruct (stripR (S1::prefix) r) as [u|] eqn:Y; [|discriminate].
  intros _; exists (Rside u); cbn [dc buf_side]; rewrite (stripR_spec _ _ _ Y),(zeros_side _ Z).
  unfold cycle; cbn [Str_app]; now rewrite <-const_unfold.
Qed.

Lemma check_sound n : check n=true -> exists r, c0 -[tm]->* cycle r.
Proof.
  unfold check. pose proof (N_iter_until_spec
    (f:=tick) (x:=inl initial) (T:=n) (fun c=>c0 -[tm]->* dc c)
    (fun b=>b=true -> exists r, c0 -[tm]->* cycle r)) as H.
  unshelve epose proof (H _ (evstep_refl _ _) ) as F.
  - intros c P; unfold tick; destruct(entry c) eqn:E.
    + intros _; destruct(entry_sound _ E) as [r V]. exists r; now rewrite <-V.
    + destruct(next c) as [t|] eqn:K; [eapply evstep_trans; [exact P|apply next_sound,K]|discriminate].
  - destruct (N_iter_until tick (inl initial) n); [discriminate|exact F].
Qed.
(* The computation is independent of the soundness proof and of extraction. *)

Lemma entry_checked : check 120000000%N = true.
Proof. native_check_eq. Qed.

Theorem nonhalt: ~halts tm c0.
Proof.
  destruct (check_sound _ entry_checked) as [r H].
  eapply multistep_nonhalt; [exact H|apply cycle_nonhalt].
Qed.

Print Assumptions nonhalt.

End TM1.
