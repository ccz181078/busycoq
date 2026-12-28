(* 1RB0LA_0LC0RA_1LA1LD_1LC0LE_1RF0LF_0RB--- halts.

   Mirrored, so that the big side of the tape is on the right. A cell that is
   entered from the left always returns the head to the left, in a state fixed
   by the signal: the tape is a one-way cascade, and every cell turns the word
   of signals it receives into the word it passes on. The first 387408 steps
   beside the blank half-tape send a word of 2156 signals into it. As runs of
   DD and rotations of CACE, the word keeps a few hundred items while it passes
   6429619609 blank cells; the next cell gets an F on a 1. When the shape of the
   word recurs, the run lengths have changed linearly, and one symbolic pass over
   the period justifies a jump. The words and jumps are computed, not given.

   By fractal-geometry-explorer, with Claude. *)
From BusyCoq Require Import Individual62 Permute LongitudinalHalt Eqb.
Require Import String NArith PeanoNat Lia List.
Import ListNotations.
Open Scope list_scope.

Definition tm0 := Eval compute in (TM_from_str "1RB0LA_0LC0RA_1LA1LD_1LC0LE_1RF0LF_0RB---").
Definition tm := Eval compute in (TM_from_str "1LB0RA_0RC0LA_1RA1RD_1RC0RE_1LF0RF_0LB---").

(* ---- signals; an E is split by the symbol it finds (e0, e1), a guess of the
   sender that the receiver checks *)
Inductive sg := a | c | d | f | e0 | e1.
Definition sig x : DH0 * DH0 := match x with
  | a => ((A,[]),(B,[])) | c => ((C,[]),(A,[])) | d => ((D,[]),(B,[]))
  | f => ((F,[]),(B,[])) | e0 => ((E,[]),(F,[])) | e1 => ((E,[]),(B,[])) end.
Definition sy (s:bool) : Sym := if s then S1 else S0.
Definition Seg xs us s s' := segRLs tm (map sig xs) (map sig us) [sy s] [sy s'].

(* the symbol of the next cell (if known) decides what a D on a 1 does *)
Definition act (s:bool) x (next:option bool) : option (bool * list sg) :=
  match s, x with
  | false, (a|e0) => Some (true,[]) | false, c => Some (false,[a])
  | false, d => Some (true,[c;a;c]) | false, f => Some (false,[])
  | true, a => Some (true,[a;c]) | true, c => Some (false,[d])
  | true, e1 => Some (true,[f;c])
  | true, d => match next with
    | Some true => Some (true,[e1;c]) | Some false => Some (false,[e0]) | None => None end
  | _, _ => None end.

Lemma act_spec s x g s' u : act s x g = Some (s',u) -> Seg [x] u s s'.
Proof.
  destruct s, x; cbn; try discriminate; try destruct g as [[]|]; try discriminate;
    intro H; inverts H; apply BoundedConfig.segRLs_c_spec with (T:=50); reflexivity.
Qed.

Lemma Seg_app xs us ys vs s1 s2 s3 :
  Seg xs us s1 s2 -> Seg ys vs s2 s3 -> Seg (xs++ys) (us++vs) s1 s3.
Proof. unfold Seg. rewrite 2 map_app. eapply segRLs_trans. Qed.

Lemma Seg_pow xs us s n : Seg xs us s s -> Seg (xs^^n) (us^^n) s s.
Proof. intro H. induction n; [constructor|]. eapply Seg_app; eassumption. Qed.

(* [ok b xs]: given xs, the blank half-tape makes the machine halt, or (only if
   b, when a halt further left has been found) answers every signal *)
Definition ok (b:bool) xs := sideRLs_halt tm (map sig xs) 0inf \/
  b = true /\ exists r, sideRLs tm (map sig xs) 0inf r.

Lemma blank : [sy false] *> 0inf = 0inf.
Proof. symmetry. apply const_unfold. Qed.

Lemma ok_seg b xs us s : Seg xs us false s -> ok b us -> ok b xs.
Proof.
  intros H [K|[K [r K']]].
  - left. rewrite <-blank. eapply segRLs_sideRLs_halt_concat; eassumption.
  - right. split; [exact K|]. eexists. rewrite <-blank.
    eapply segRLs_sideRLs_concat; eassumption.
Qed.

Lemma ok_halt b xs us ys : Seg xs us false true -> ok true us -> ok b (xs++f::ys).
Proof.
  intros H K. left. rewrite map_app.
  destruct K as [K|[_ [r K]]].
  - apply sideRLs_halt_app_left. rewrite <-blank.
    eapply segRLs_sideRLs_halt_concat; eassumption.
  - eapply sideRLs_halt_app_right.
    + rewrite <-blank. eapply segRLs_sideRLs_concat; eassumption.
    + constructor. intro l. apply halted_halts. reflexivity.
Qed.

(* ---- words as runs; a run length is n + u*j + v*i, with i and j free *)
Inductive blk := DD | X0 | X1 | X2 | X3.
Definition bw t := match t with DD => [d;d]
  | X0 => [c;a;c;e0] | X1 => [a;c;e0;c] | X2 => [c;e0;c;a] | X3 => [e0;c;a;c] end.
Definition cnt := (N * (N * N))%type.
Inductive item := Lit (x:sg) | Rep (t:blk) (n:cnt).
Definition word := list item.

Definition add (m n:cnt) : cnt :=
  let '(m0,(m1,m2)) := m in let '(n0,(n1,n2)) := n in
  match m1, m2, n1, n2 with
  | N0, N0, N0, N0 => (m0+n0, (0,0))%N | _,_,_,_ => (m0+n0, (m1+n1, m2+n2))%N end.

(* a word is written from its end: [run o t n] and [emit o x] append to the
   reversed word o; a run is moved as far to the front as it goes *)
Definition blk_eqb t t' := match t, t' with
  | DD,DD | X0,X0 | X1,X1 | X2,X2 | X3,X3 => true | _,_ => false end.
Definition rot t := match t with DD => DD | X0 => X3 | X3 => X2 | X2 => X1 | X1 => X0 end.
Definition lastis t x := match t, x with
  | DD,d | X0,e0 | X1,c | X2,a | X3,c => true | _,_ => false end.
Fixpoint run (o:word) t n : word := match o with
  | Lit x :: o' => if lastis t x then Lit x :: run o' (rot t) n else Rep t n :: o
  | Rep t' m :: o' => if blk_eqb t t' then Rep t (add m n) :: o' else Rep t n :: o
  | [] => [Rep t n] end.
Definition one : cnt := (1,(0,0))%N.
Definition emit (o:word) x : word := match x, o with
  | d, Lit d :: o' => run o' DD one
  | e0, Lit c :: Lit a :: Lit c :: o' => run o' X0 one
  | c, Lit e0 :: Lit c :: Lit a :: o' => run o' X1 one
  | a, Lit c :: Lit e0 :: Lit c :: o' => run o' X2 one
  | c, Lit a :: Lit c :: Lit e0 :: o' => run o' X3 one
  | _, _ => Lit x :: o end.
Definition isblk u := match u with
  | [d;d] => Some DD | [c;a;c;e0] => Some X0 | [a;c;e0;c] => Some X1
  | [c;e0;c;a] => Some X2 | [e0;c;a;c] => Some X3 | _ => None end.

(* ---- a guess at the next cells: the known symbols, up to depth k *)
Fixpoint feed k (T:list bool) x : list bool := match k with O => [] | S k =>
  match T with
  | [] => match x with a|e0|e1 => [true] | c|f => [false] | d => [] end
  | s::T' => match act s x (hd_error T') with
    | Some (s',u) => s' :: fold_left (feed k) u T' | None => [] end end end.

Fixpoint acts k s T xs : option (bool * list bool * list sg) := match xs with
  | [] => Some (s,T,[])
  | x::xs => match act s x (hd_error T) with None => None
    | Some (s1,u) => match acts k s1 (fold_left (feed k) u T) xs with
      | Some (s2,T2,v) => Some (s2,T2,u++v) | None => None end end end.

(* one cell, holding s, takes a run / a word *)
Fixpoint runs k fuel t (n:cnt) s T o : option (bool * list bool * word) :=
  match fuel, n with
  | O, _ => None
  | _, (N0,(N0,N0)) => Some (s,T,o)
  | S fuel, (n0,n') => match acts k s T (bw t) with None => None
    | Some (s1,T1,u) =>
      match (if Bool.eqb s s1 && list_eqb Bool.eqb T T1 then isblk u else None) with
      | Some t' => Some (s,T,run o t' n)
      | None => match n0 with N0 => None
        | Npos _ => runs k fuel t (N.pred n0,n') s1 T1 (fold_left emit u o) end end end end.

Fixpoint cell k p (w:word) s T o : option (word * bool) := match w with
  | [] => Some (o,false)
  | Lit x :: w' => match s, x with
    | true, f => Some (o,true)
    | _, _ => match act s x (hd_error T) with None => None
      | Some (s1,u) => cell k p w' s1 (fold_left (feed k) u T) (fold_left emit u o) end end
  | Rep t n :: w' => match runs k p t n s T o with None => None
    | Some (s1,T1,o1) => cell k p w' s1 T1 o1 end end.

Definition cell0 k w := cell k 300 w false (repeat false k) [].
Definition layer w := match cell0 6 w with Some z => Some z | None =>
  match cell0 12 w with Some z => Some z | None => cell0 60 w end end.
Fixpoint layers n (w:word) (b:bool) := match n with O => Some (w,b) | S n =>
  match layer w with None => None
  | Some (o,h) => layers n (rev' o) (if h then true else b) end end.

(* the k-fold period: M at j=0, i=k is the present word and at j=k, i=0 the last one *)
Definition on (g:cnt->cnt) (it:item) := match it with Lit x => Lit x | Rep t n => Rep t (g n) end.
Definition inst (j i:N) := map (on (fun '(n,(u,v)) => (n+u*j+v*i, (0,0))%N)).
Definition incu := map (on (fun '(n,(u,v)) => (n+u, (u,v))%N)).
Definition incv := map (on (fun '(n,(u,v)) => (n+v, (u,v))%N)).

Definition sg_eqb x y := match x, y with
  | a,a | c,c | d,d | f,f | e0,e0 | e1,e1 => true | _,_ => false end.
Definition item_eqb := fun p q => match p, q with
  | Lit x, Lit y => sg_eqb x y
  | Rep t n, Rep t' n' => blk_eqb t t' && prod_eqb N.eqb (prod_eqb N.eqb N.eqb) n n'
  | _, _ => false end.

(* the number of periods that fit, if the old word o has the shape of w (untrusted) *)
Fixpoint room (o w:word) (k:N) : option N := match o, w with
  | [], [] => Some k
  | Lit x::o, Lit y::w => if sg_eqb x y then room o w k else None
  | Rep t (m,_)::o, Rep t' (n,_)::w => if blk_eqb t t' then
      room o w (if N.ltb n m then N.min k ((n+n-m-6)/(m-n)) else k) else None
  | _, _ => None end%N.
Fixpoint trend (o w:word) (k:N) : word := match o, w with
  | Rep _ (m,_)::o, Rep t (n,_)::w =>
      Rep t (if N.ltb n m then (n-k*(m-n), (0, m-n)) else (n, (n-m, 0)))%N :: trend o w k
  | _::o, x::w => x :: trend o w k
  | _, _ => [] end.
Definition jump P (o w:word) : option word :=
  match room o w (2^60)%N with None | Some N0 => None | Some k =>
    let M := trend o w k in
    if list_eqb item_eqb w (inst 0 k M) then
      match layers P (incv M) false with
      | Some (z,false) => if list_eqb item_eqb z (incu M) then Some (inst k 0 M) else None
      | _ => None end
    else None end.
Fixpoint find P (old:list word) w := match old with [] => None
  | o::old => match jump P o w with Some z => Some z | None => find (64+P) old w end end.
Fixpoint go fuel old (w:word) b := match fuel with O => false | S fuel =>
  match layers 64 w b with
  | None => false
  | Some ([],b') => b'
  | Some (w',b') => match find 64 old w' with
    | Some z => go fuel [z] z b'
    | None => go fuel (firstn 4 (w'::old)) w' b' end end end.

(* ---- the part beside the blank half-tape: cells l left of the head, r from the head on *)
Definition signal q (next:option bool) := match q, next with
  | A,_ => Some a | C,_ => Some c | D,_ => Some d | F,_ => Some f
  | E,Some false => Some e0 | E,Some true => Some e1 | _,_ => None end.
Fixpoint src n q (l r:list Sym) T o : option word := match n with O => Some o | S n =>
  match r with
  | s::r => match tm (q,s) with
    | Some (s',TM.R,q') => src n q' (s'::l) r T o
    | Some (s',TM.L,q') => src n q' (List.tl l) (List.hd S0 l::s'::r) T o
    | None => None end
  | [] => match signal q (hd_error T) with None => None
    | Some x => src n (fst (snd (sig x))) (List.tl l) [List.hd S0 l] (feed 60 T x) (emit o x) end end end.
Definition check n m := match src n A [] [S0] (repeat false 60) [] with
  | Some o => go m [] (rev' o) false | None => false end.

(* ---- soundness *)
Section Den.
Variables j i : N.
Definition ev (n:cnt) := let '(n,(u,v)) := n in N.to_nat (n+u*j+v*i).
Definition itw it := match it with Lit x => [x] | Rep t n => bw t ^^ ev n end.
Definition den := flat_map itw.
Definition denr o := den (rev o).

Lemma denr_cons x o : denr (x::o) = denr o ++ itw x.
Proof. unfold denr, den. cbn [rev]. rewrite flat_map_app. cbn. now rewrite app_nil_r. Qed.

Lemma ev_add m n : ev (add m n) = ev m + ev n.
Proof. destruct m as [m [[] []]], n as [n [[] []]]; unfold ev, add; lia. Qed.

Lemma blk_eqb_eq t t' : blk_eqb t t' = true -> t = t'.
Proof. destruct t, t'; now intro. Qed.

Lemma rot_spec t x m : lastis t x = true -> bw (rot t)^^m ++ [x] = x :: bw t^^m.
Proof.
  destruct t, x; try discriminate; intros _; induction m as [|m IH]; try reflexivity;
    cbn in *; now rewrite IH.
Qed.

Lemma run_spec o t n : denr (run o t n) = denr o ++ bw t ^^ ev n.
Proof.
  gen t. induction o as [|[x|t' m] o IH]; intro t; cbn [run].
  - now rewrite denr_cons.
  - destruct (lastis t x) eqn:E; rewrite denr_cons; [|reflexivity].
    cbn [itw]. rewrite IH, denr_cons, <-2 app_assoc. cbn [itw app]. now rewrite rot_spec.
  - destruct (blk_eqb t t') eqn:E; rewrite denr_cons; [|reflexivity].
    apply blk_eqb_eq in E. subst. rewrite denr_cons. cbn [itw].
    now rewrite ev_add, lpow_add, app_assoc.
Qed.

Lemma emit_spec o x : denr (emit o x) = denr o ++ [x].
Proof.
  unfold emit.
  repeat match goal with |- context [match ?z with _ => _ end] => destruct z end;
    rewrite ?run_spec, ?denr_cons, <-?app_assoc; reflexivity.
Qed.

Lemma emits_spec u o : denr (fold_left emit u o) = denr o ++ u.
Proof.
  gen o. induction u as [|x u IH]; intro o; cbn [fold_left].
  - now rewrite app_nil_r.
  - now rewrite IH, emit_spec, <-app_assoc.
Qed.

Lemma isblk_eq u t : isblk u = Some t -> u = bw t.
Proof.
  unfold isblk. intro H.
  repeat match type of H with context [match ?z with _ => _ end] => destruct z end;
    now inverts H.
Qed.

Lemma acts_spec k s T xs s' T' u : acts k s T xs = Some (s',T',u) -> Seg xs u s s'.
Proof.
  gen s T s' T' u. induction xs as [|x xs IH]; cbn; intros s T s' T' u H.
  - inverts H. constructor.
  - destruct (act s x _) as [[s1 u1]|] eqn:E; [|discriminate].
    destruct (acts _ _ _ _) as [[[s2 T2] v]|] eqn:E'; [|discriminate]. inverts H.
    apply (Seg_app [x]) with (s2:=s1); [eapply act_spec, E|eapply IH, E'].
Qed.

Lemma runs_spec k fuel t n s T o s' T' o' : runs k fuel t n s T o = Some (s',T',o') ->
  exists v, Seg (bw t ^^ ev n) v s s' /\ denr o' = denr o ++ v.
Proof.
  gen n s T o. induction fuel as [|fuel IH]; [discriminate|]. intros [n n'] s T o H.
  cbn [runs] in H.
  assert (Z : n = 0%N /\ n' = (0,0)%N /\ (s,T,o) = (s',T',o') \/
    match acts k s T (bw t) with None => None
    | Some (s1,T1,u) =>
      match (if Bool.eqb s s1 && list_eqb Bool.eqb T T1 then isblk u else None) with
      | Some t' => Some (s,T,run o t' (n,n'))
      | None => match n with N0 => None
        | Npos _ => runs k fuel t (N.pred n,n') s1 T1 (fold_left emit u o) end end end
    = Some (s',T',o')).
  { destruct n; [destruct n' as [[] []]|]; auto. inverts H. auto. }
  clear H. destruct Z as [(-> & -> & H)|H].
  { inverts H. exists (@nil sg). split; [constructor|now rewrite app_nil_r]. }
  destruct (acts _ _ _ _) as [[[s1 T1] u]|] eqn:E; [|discriminate]. apply acts_spec in E.
  assert (Z : match n with N0 => None
    | Npos _ => runs k fuel t (N.pred n,n') s1 T1 (fold_left emit u o) end = Some (s',T',o') ->
    exists v, Seg (bw t ^^ ev (n,n')) v s s' /\ denr o' = denr o ++ v).
  { intro H'. destruct n as [|p]; [discriminate|]. apply IH in H' as (v & H1 & H2).
    exists (u++v). rewrite H2, emits_spec, app_assoc. split; [|reflexivity].
    replace (ev (Npos p,n')) with (S (ev (N.pred (Npos p),n'))) by (destruct n'; unfold ev; lia).
    now apply Seg_app with (s2:=s1). }
  destruct (Bool.eqb s s1) eqn:E1; [|exact (Z H)].
  destruct (list_eqb _ _ _); [|exact (Z H)].
  destruct (isblk u) as [t'|] eqn:E2; [|exact (Z H)].
  apply Bool.eqb_prop in E1. apply isblk_eq in E2. inverts H. subst.
  eexists. split; [apply Seg_pow, E|apply run_spec].
Qed.

Lemma cell_spec k p w s T o o' h : cell k p w s T o = Some (o',h) ->
  exists v, denr o' = denr o ++ v /\
  if h then exists w1 w2, den w = w1 ++ f :: w2 /\ Seg w1 v s true else exists s', Seg (den w) v s s'.
Proof.
  gen s T o. induction w as [|it w IH]; intros s T o H.
  { inverts H. exists (@nil sg). split; [now rewrite app_nil_r|]. exists s. constructor. }
  assert (Z : forall s1 T1 o1 u, Seg (itw it) u s s1 -> denr o1 = denr o ++ u ->
    cell k p w s1 T1 o1 = Some (o',h) -> exists v, denr o' = denr o ++ v /\
    if h then exists w1 w2, den (it::w) = w1 ++ f :: w2 /\ Seg w1 v s true
    else exists s', Seg (den (it::w)) v s s').
  { intros s1 T1 o1 u H1 H2 H3. apply IH in H3 as (v & H3 & H4).
    exists (u++v). split; [now rewrite H3, H2, app_assoc|]. cbn [den flat_map]. fold den. destruct h.
    - destruct H4 as (w1 & w2 & H4 & H5). exists (itw it ++ w1), w2.
      rewrite H4, <-app_assoc. split; [reflexivity|]. eapply Seg_app; eassumption.
    - destruct H4 as [s' H4]. exists s'. eapply Seg_app; eassumption. }
  destruct it as [x|t n]; cbn [cell] in H.
  - assert (Y : s = true /\ x = f /\ (o,true) = (o',h) \/
      match act s x (hd_error T) with None => None
      | Some (s1,u) => cell k p w s1 (fold_left (feed k) u T) (fold_left emit u o) end = Some (o',h)).
    { destruct s, x; auto. inverts H. auto. }
    clear H. destruct Y as [(-> & -> & H)|H].
    + inverts H. exists (@nil sg). split; [now rewrite app_nil_r|].
      exists (@nil sg), (den w). split; [reflexivity|constructor].
    + destruct (act _ _ _) as [[s1 u]|] eqn:E; [|discriminate].
      eapply Z; [eapply act_spec, E|apply emits_spec|exact H].
  - destruct (runs _ _ _ _ _ _ _) as [[[s1 T1] o1]|] eqn:E; [|discriminate].
    apply runs_spec in E as (u & H1 & H2). eapply Z; eassumption.
Qed.

Lemma layer_ok w o h b : layer w = Some (o,h) ->
  ok (if h then true else b) (den (rev' o)) -> ok b (den w).
Proof.
  intros H K.
  assert (Z : exists k, cell0 k w = Some (o,h)).
  { unfold layer in H. destruct (cell0 6 w) eqn:E; [exists 6; congruence|].
    destruct (cell0 12 w) eqn:E'; [exists 12; congruence|]. now exists 60. }
  clear H. destruct Z as [k H]. apply cell_spec in H as (v & H1 & H2).
  unfold rev' in K. rewrite <-rev_alt in K. fold (denr o) in K. rewrite H1 in K. cbn in K.
  destruct h.
  - destruct H2 as (w1 & w2 & -> & H2). eapply ok_halt; eassumption.
  - destruct H2 as [s' H2]. eapply ok_seg; eassumption.
Qed.

Lemma layers_ok n w b w' b' : layers n w b = Some (w',b') -> ok b' (den w') -> ok b (den w).
Proof.
  gen w b. induction n as [|n IH]; cbn [layers]; intros w b H K; [now inverts H|].
  destruct (layer w) as [[o h]|] eqn:E; [|discriminate]. eapply layer_ok; eauto.
Qed.
End Den.

Lemma item_eqb_spec p q : Bool.reflect (p = q) (item_eqb p q).
Proof.
  destruct p as [x|t n], q as [y|t' n']; cbn; try (constructor; congruence).
  - destruct x, y; constructor; congruence.
  - destruct (blk_eqb t t') eqn:E.
    + apply blk_eqb_eq in E. subst.
      destruct (prod_eqb_spec _ _ n n' N.eqb_spec (fun x y => prod_eqb_spec _ _ x y N.eqb_spec N.eqb_spec));
        constructor; congruence.
    + constructor. intro H. inverts H. destruct t'; discriminate.
Qed.

Lemma den_on j i j' i' g M : (forall n, ev j i (g n) = ev j' i' n) ->
  den j i (map (on g) M) = den j' i' M.
Proof.
  intro H. unfold den. induction M as [|[x|t n] M IH]; cbn; [reflexivity|now rewrite IH|].
  now rewrite IH, H.
Qed.

Lemma layers_true n w w' b : layers n w true = Some (w',b) -> b = true.
Proof.
  gen w. induction n as [|n IH]; cbn [layers]; intros w H; [now inverts H|].
  destruct (layer w) as [[o []]|]; eauto; discriminate.
Qed.

Lemma layers_false n w w' b : layers n w false = Some (w',false) -> layers n w b = Some (w',b).
Proof.
  gen w. induction n as [|n IH]; cbn [layers]; intros w H; [now inverts H|].
  destruct (layer w) as [[o []]|]; auto; [|discriminate].
  apply layers_true in H. discriminate.
Qed.

Lemma jump_ok P o w z b : jump P o w = Some z ->
  (forall j i, ok b (den j i z)) -> forall j i, ok b (den j i w).
Proof.
  unfold jump. intros H K j i. destruct (room _ _ _) as [k|]; [|discriminate].
  destruct k as [|p]; [discriminate|]. set (k := Npos p) in *. set (M := trend o w k) in *. clearbody M.
  destruct (list_eqb_spec _ w (inst 0 k M) item_eqb_spec) as [->|]; [|discriminate].
  destruct (layers _ _ _) as [[z' []]|] eqn:E; try discriminate.
  destruct (list_eqb_spec _ z' (incu M) item_eqb_spec) as [->|]; [|discriminate]. inverts H.
  assert (E' : forall j i, ok b (den j i (incu M)) -> ok b (den j i (incv M))).
  { intros j' i' H. eapply layers_ok; [apply layers_false, E|exact H]. }
  assert (I : forall k0 j', ok b (den (j'+N.of_nat k0) 0 M) -> ok b (den j' (N.of_nat k0) M)).
  { induction k0 as [|k0 IH]; intros j' H.
    - now rewrite N.add_0_r in H.
    - replace (den j' (N.of_nat (S k0)) M) with (den j' (N.of_nat k0) (incv M))
        by (apply den_on; intros [n [u v]]; unfold ev; lia).
      apply E'. unfold incu. rewrite den_on with (j':=(j'+1)%N) (i':=N.of_nat k0)
        by (intros [n [u v]]; unfold ev; lia).
      apply IH. now replace (j'+1+N.of_nat k0)%N with (j'+N.of_nat (S k0))%N by lia. }
  specialize (I (N.to_nat k) 0%N). rewrite N2Nat.id, N.add_0_l in I. specialize (K 0%N 0%N).
  unfold inst in *. rewrite den_on with (j':=k) (i':=0%N) in K by (intros [n [u v]]; unfold ev; lia).
  rewrite den_on with (j':=0%N) (i':=k) by (intros [n [u v]]; unfold ev; lia). auto.
Qed.

Lemma go_ok fuel old w b : go fuel old w b = true -> forall j i, ok b (den j i w).
Proof.
  gen old w b. induction fuel as [|fuel IH]; [discriminate|]. intros old w b H j i.
  cbn [go] in H. remember 64 as n64. clear Heqn64.
  destruct (layers n64 w b) as [[w' b']|] eqn:E; [|discriminate].
  eapply layers_ok; [exact E|]. destruct w' as [|x w'].
  { subst. right. split; [reflexivity|]. eexists. constructor. }
  destruct (find _ _ _) as [z|] eqn:E'; [|eapply IH, H].
  gen E'. generalize n64 at 1. induction old as [|o old IHo]; cbn [find]; intros P E'; [discriminate|].
  destruct (jump P o _) eqn:J; [|eauto]. inverts E'. eapply jump_ok; [exact J|]. eapply IH, H.
Qed.

Lemma src_ok n q l r T o o' : src n q l r T o = Some o' ->
  exists v, denr 0 0 o' = denr 0 0 o ++ v /\ forall r', sideRLs_halt tm (map sig v) r' ->
    halts tm ((l *> 0inf) {{q}}> (r *> r')).
Proof.
  gen q l r T o. induction n as [|n IH]; intros q l r T o H.
  { inverts H. exists (@nil sg). split; [now rewrite app_nil_r|]. intros r' H. inverts H. }
  assert (P : forall l, (l *> 0inf) = List.hd S0 l >> (List.tl l *> 0inf)).
  { intros []; [apply const_unfold|reflexivity]. }
  cbn [src] in H. destruct r as [|s r].
  - destruct (signal _ _) as [x|] eqn:E; [|discriminate].
    apply IH in H as (v & H1 & H2). exists (x::v).
    rewrite H1, emit_spec, <-app_assoc. split; [reflexivity|]. intros r' H.
    assert (Q : fst (sig x) = (q,[])).
    { destruct q, (hd_error T) as [[]|]; inverts E; reflexivity. }
    cbn [map] in H. destruct (sig x) as [h1 h2] eqn:E'. cbn in Q. subst h1.
    assert (Q' : h2 = (fst h2,[])) by (destruct x; inverts E'; reflexivity).
    inverts H as.
    + intros Ha. apply Ha.
    + intros r1 Ha Hb. eapply halts_evstep; [apply H2; exact Hb|]. apply progress_evstep.
      specialize (Ha (l *> 0inf)). rewrite Q' in Ha. cbn in Ha. rewrite P in Ha at 2 3. exact Ha.
  - destruct (tm (q,s)) as [[[s' []] q']|] eqn:E; [| |discriminate];
      apply IH in H as (v & H1 & H2); exists v; split; auto; intros r' H;
      (eapply halts_evstep; [apply H2; exact H|]); apply evstep_one; cbn.
    + rewrite P. constructor. exact E.
    + constructor. exact E.
Qed.

Lemma check_ok n m : check n m = true -> halts tm c0.
Proof.
  unfold check. intro H.
  destruct (src _ _ _ _ _ _) as [o|] eqn:E; [|discriminate].
  apply src_ok in E as (v & H1 & H2). apply go_ok with (j:=0%N) (i:=0%N) in H.
  unfold rev' in H. rewrite <-rev_alt in H. change (ok false (denr 0 0 o)) in H. rewrite H1 in H.
  destruct H as [H|[H _]]; [|discriminate]. apply H2 in H.
  cbn [Str_app] in H. rewrite <-const_unfold in H. exact H.
Qed.

(* about 3 minutes *)
Lemma mirrored : halts tm c0.
Proof. apply (check_ok (N.to_nat 389564) (N.to_nat 10000)). vm_check_eq. Time Qed.

Theorem halt : halts tm0 c0.
Proof.
  refine (perm_halts (flip tm) tm0 (fun q => q) A tape0 _ (flip_halts tm c0 mirrored)).
  split; [intros [] []|intros [] [] s d' q]; intro H; inverts H; reflexivity.
Qed.
Print Assumptions halt.
