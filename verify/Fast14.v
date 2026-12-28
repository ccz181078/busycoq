(* Row 14, original TM27.  Both directions use the same three letters.
   A Q4 followed by a letter acts as a binary digit; no separate counter.
   A band has two stacks (outer list nearest first), and a lazy polarity. *)
From BusyCoq Require Import Individual62 ES_v3 FastRev Helper.
From Coq Require Import String List NArith.
Set Implicit Arguments.
Open Scope sym.
Module TM14.
Definition tm := Eval compute in (TM_from_str "1RB0RA_1LC0RA_1RB1LD_0LE---_0LF1LF_0LB0RC").
Inductive col := U | X | Y.
Definition atpol (p:bool) c := if p then match c with U=>U|X=>Y|Y=>X end else c.
Definition letters p (a b:list col) := map (atpol p) (a++rev b).
Definition word d c : list Sym := match d,c with
 | R,U=>[0;1;1] | R,X=>[0;1;0;1;1] | R,Y=>[0;1;1;1;1]
 | L,U=>[0;0;1] | L,X=>[0;0;1;0;1] | L,Y=>[0;0;0;0;1] end.
Definition words d := flat_map (word d).
Lemma fw1 c l r : l {{A}}> word R c *> r -[tm]->* l <* word L c {{A}}> r.
Proof. destruct c; cbn [word]; esx. Qed.
Lemma bw1 c l r : l <* word L c <{{E}} r -[tm]->* l <{{E}} word R (atpol true c) *> r.
Proof. destruct c; cbn [word atpol]; esx. Qed.
Lemma fw xs l r :
 l {{A}}> words R xs *> r -[tm]->* l <* words L (rev xs) {{A}}> r.
Proof.
 revert l; induction xs as [|c xs IH]; intro l; [constructor|].
 unfold words. cbn [flat_map rev]; rewrite flat_map_app.
 cbn [flat_map]; rewrite ?app_nil_r,!Str_app_assoc.
 eapply evstep_trans; [apply fw1|apply IH].
Qed.
Lemma bw xs l r :
 l <* words L xs <{{E}} r -[tm]->* l <{{E}} words R (map (atpol true) (rev xs)) *> r.
Proof.
 revert r; induction xs as [|c xs IH]; intro r; [constructor|].
 unfold words. cbn [flat_map rev]; rewrite map_app,flat_map_app. cbn [map flat_map].
 rewrite ?app_nil_r,!Str_app_assoc.
 eapply evstep_trans; [apply bw1|apply IH].
Qed.
Lemma flip_ok p a b : letters p b a=rev (letters p a b).
Proof. unfold letters. rewrite <-map_rev,rev_app_distr,rev_involutive. reflexivity. Qed.
Lemma flip_bw p a b : letters (negb p) b a=map (atpol true) (rev (letters p a b)).
Proof.
 rewrite <-flip_ok. unfold letters. rewrite map_map. apply map_ext.
 intros []; destruct p; reflexivity.
Qed.

Inductive stack :=
 | Blank | Bit (x:Sym) (t:stack)
 | H0 (t:stack) | H1 (t:stack) | K3 (t:stack) | Gap (t:stack)
 | Band (p:bool) (a b:list col) (t:stack).
Definition h0 d : list Sym := match d with
 | R=>[0;1;1;1;1;1;1;1;1] | L=>[0;0;0;0;0;0;0;0;1] end.
Definition h1 : list Sym := [0;0;1;0;1;0;1;0;1].
Definition k3 d : list Sym := match d with
 | R=>[0;1;1;1;1;1;1;0;0] | L=>[0;0;1;0;0;1;0;1;0] end.
Fixpoint view d s : side := match s with
 | Blank=>0inf | Bit x t=>x >> view d t
 | H0 t=>h0 d *> view d t | H1 t=>h1 *> view d t | K3 t=>k3 d *> view d t
 | Gap t=>0 >> 0 >> view d t
 | Band p a b t=>words d (letters p a b) *> view d t end.
Definition put c s := match s with
 | Band p a b t=>Band p (atpol p c::a) b t
 | _ =>Band false [c] [] s end.
Lemma put_ok d c s : view d (put c s)=word d c *> view d s.
Proof.
 destruct s as [| | | | | |p a b t]; try (destruct d,c; reflexivity).
 cbn [put view letters app map words flat_map]. rewrite Str_app_assoc.
 destruct p,c; reflexivity.
Qed.
(* Stop comparing as soon as either argument runs out.  Used only to
   select a representation, not for the mathematical correctness of joins. *)
Fixpoint cmp (a:list col) (f:list col->list col->bool) c d :=
 match a with []=>f c d | _::a'=>match c,d with
 | _::c',_=>cmp a' f c' d
 | [],_::d'=>cmp a' f [] d'
 | [],[]=>false end end.
Definition shorter a b := cmp a (cmp b (fun _ _=>true)).
Definition copy p q a b := map (atpol (xorb p q)) (a++fast_rev b).
Lemma copy_ok p q a b : map (atpol q) (copy p q a b)=letters p a b.
Proof.
 unfold copy,letters; rewrite fast_rev_spec,map_map; apply map_ext.
 intros []; destruct p,q; reflexivity.
Qed.
Definition add p a b s := match s with
 | Band q c d t=>if shorter a b c d
    then Band q (copy p q a b++c) d t
    else Band p a (copy q p d c++b) t
 | _=>Band p a b s end.
Lemma add_ok d p a b s : view d (add p a b s)=words d (letters p a b) *> view d s.
Proof.
 destruct s as [| | | | | |q c e t]; try reflexivity.
 cbn [add]. destruct (shorter a b c e); cbn [view].
 - unfold letters at 1. rewrite <-app_assoc,map_app,copy_ok.
   unfold words; rewrite flat_map_app,Str_app_assoc. reflexivity.
 - unfold letters at 1. rewrite rev_app_distr,app_assoc,map_app,map_rev,copy_ok.
   rewrite flip_ok,rev_involutive. unfold words; rewrite flat_map_app,Str_app_assoc.
   reflexivity.
Qed.

Definition rest p a b s := match a,b with [],[]=>s | _,_=>Band p a b s end.
Lemma rest_ok d p a b s : view d (rest p a b s)=words d (letters p a b) *> view d s.
Proof. destruct a,b; reflexivity. Qed.
Fixpoint split (a b c:list col) := match a,b with
 | x::a',_::_::b'=>split a' b' (x::c)
 | _,_=>(fast_rev a,fast_rev c) end.
Lemma split_ok a b c :
 let '(x,y):=split a b c in x++rev y=rev a++c.
Proof.
 revert b c. induction a as [|x a IH]; intros b c.
 - cbn [split]; rewrite !fast_rev_spec,rev_involutive; reflexivity.
 - destruct b as [|u [|v b]]; cbn [split];
     try (rewrite !fast_rev_spec,rev_involutive; reflexivity).
   specialize (IH b (x::c)); destruct (split a b (x::c)). rewrite IH.
   cbn [rev]. rewrite <-app_assoc. reflexivity.
Qed.
Definition src (a b:list col) := match a with []=>split b b [] | _=>(a,b) end.
Lemma src_ok a b : let '(x,y):=src a b in x++rev y=a++rev b.
Proof.
 destruct a; [|reflexivity]. cbn [src]. pose proof (split_ok b b []) as H.
 destruct (split b b []). rewrite H,app_nil_r. reflexivity.
Qed.
Definition pop p a b s :=
 let '(x,y):=src a b in match x,y with
 | c::x',_=>Some (atpol p c,rest p x' y s)
 | [],_=>match fast_rev y with
           | c::x'=>Some (atpol p c,rest p x' [] s) | []=>None end end.
Lemma pop_ok d p a b s :
 view d (Band p a b s) =
 match pop p a b s with
 | None=>view d s | Some (c,u)=>word d c *> view d u end.
Proof.
 unfold pop; cbn [view]. unfold letters.
 pose proof (src_ok a b) as H. destruct (src a b) as [[|c x] y].
 - rewrite <-H,fast_rev_spec. cbn [app]. destruct (rev y); [reflexivity|].
   rewrite rest_ok. unfold letters. cbn [rev]. rewrite app_nil_r.
   cbn [map words flat_map]. apply Str_app_assoc.
 - rewrite <-H,rest_ok. cbn [app map words flat_map]. apply Str_app_assoc.
Qed.
Definition literal (w:list Sym) s := fold_right Bit s w.
Lemma literal_ok d w s : view d (literal w s)=w *> view d s.
Proof. unfold literal. induction w; simpl; congruence. Qed.
Definition rawpop w s := match w with
 | []=>(0,s) | x::xs=>(x,literal xs s) end.
Lemma rawpop_ok d w s : w<>[] ->
 w *> view d s=fst(rawpop w s) >> view d (snd(rawpop w s)).
Proof. destruct w; [tauto|]. cbn [rawpop fst snd]. rewrite literal_ok; reflexivity. Qed.
Fixpoint read d s := match s with
 | Blank=>(0,Blank) | Bit x t=>(x,t) | Gap t=>(0,Bit 0 t)
 | H0 t=>rawpop (h0 d) t | H1 t=>rawpop h1 t | K3 t=>rawpop (k3 d) t
 | Band p a b t=>match pop p a b t with
    | Some (c,u)=>rawpop (word d c) u | None=>read d t end end.
Lemma read_ok d s : view d s=fst(read d s) >> view d (snd(read d s)).
Proof.
 induction s; try reflexivity; try apply const_unfold; try (destruct d;reflexivity).
 rewrite pop_ok. cbn [read]. destruct (pop p a b s) as [[c u]|]; [|assumption].
 apply rawpop_ok. destruct c,d; discriminate.
Qed.

Inductive tag := Forw | Back | D11 | Fbridge | Slow (d:dir) (q:Q).
Inductive cfg := Stop | Go (k:tag) (l r:stack).
Definition bridge := [0;0;1;1;1;1;0;1;1].
Definition dec k (l r:side) := match k with
 | Forw=>l {{A}}> r | Back=>l <{{E}} r
 | D11=>l <{{D}} 1 >> 1 >> r | Fbridge=>l <{{F}} bridge *> r
 | Slow L q=>l <{{q}} r | Slow R q=>l {{q}}> r end.
Definition safe c := match c with
 | Stop=>True | Go k l r=>halts tm (dec k (view L l) (view R r)) end.
Definition mk d q := match d,q with
 | R,A=>Forw | L,E=>Back | _,_=>Slow d q end.
Lemma mk_ok d q l r : dec (mk d q) l r=dec (Slow d q) l r.
Proof. destruct d,q; reflexivity. Qed.
Definition raw q l b r := match tm(q,b) with
 | None=>Stop | Some (x,L,p)=>Go (mk L p) l (Bit x r)
 | Some (x,R,p)=>Go (mk R p) (Bit x l) r end.
Lemma raw_ok q l b r : safe (raw q l b r)->halts tm (q;;view L l {{b}} view R r).
Proof.
 unfold raw; destruct (tm(q,b)) as [[[x []] p]|] eqn:J; cbn [safe]; intro T.
 - rewrite mk_ok in T. eapply halts_step; [exact T|apply step_left,J].
 - rewrite mk_ok in T. eapply halts_step; [exact T|apply step_right,J].
 - apply halted_halts,J.
Qed.
Definition single d q l r := match d with
 | L=>let '(b,t):=read L l in raw q t b r
 | R=>let '(b,t):=read R r in raw q l b t end.
Lemma single_ok d q l r : safe (single d q l r)->safe (Go (Slow d q) l r).
Proof.
 destruct d; cbn [safe dec single].
 - rewrite (read_ok L l). destruct (read L l). apply raw_ok.
 - rewrite (read_ok R r). destruct (read R r). apply raw_ok.
Qed.

(* Only reparse literal bits; looking into a compressed band on the
   fallback path would destroy the next fast match. *)
Fixpoint strip w s := match w with
 | []=>Some s | x::w'=>match s with
 | Bit y t=>if Eqb.eqb x y then strip w' t else None
 | _=>None end end.
Lemma strip_ok d w s t : strip w s=Some t->view d s=w *> view d t.
Proof.
 revert s. induction w as [|x w IH]; intros s H.
 - injection H as <-; reflexivity.
 - destruct s as [|y u| | | | |]; try discriminate.
   destruct x,y; cbn in H; try discriminate;
   cbn [view]; rewrite (IH _ H); reflexivity.
Qed.
Definition pack d s :=
 match strip (h0 d) s with Some t=>H0 t | None=>
 match (match d with L=>strip h1 s | R=>strip [0;0] s end) with
 | Some t=>match d with L=>H1 t | R=>Gap t end | None=>
 match strip (k3 d) s with Some t=>K3 t | None=>
 match strip (word d Y) s with Some t=>put Y t | None=>
 match strip (word d X) s with Some t=>put X t | None=>
 match strip (word d U) s with Some t=>put U t | None=>s end end end end end end.
Lemma pack_ok d s : view d (pack d s)=view d s.
Proof.
 unfold pack; destruct d; cbn beta iota;
 repeat match goal with
 | |- context [match strip ?w ?s with Some _=>_ | None=>_ end] =>
   let G:=fresh in destruct (strip w s) eqn:G;
   [try rewrite put_ok; symmetry; first [exact (@strip_ok L _ _ _ G)|exact (@strip_ok R _ _ _ G)]|]
 end; reflexivity.
Qed.
Definition prep d s := match s with Bit 0 _=>pack d s | _=>s end.
Lemma prep_ok d s : view d (prep d s)=view d s.
Proof. destruct s as [|[] s| | | | |]; try reflexivity; apply pack_ok. Qed.

Ltac advance :=
 let T:=fresh "Htick" in
 cbn [safe dec view]; repeat rewrite put_ok;
 intro T; eapply halts_evstep; [exact T|];
 cbn [h0 h1 k3 word bridge]; esx.
Definition reflect l r := match l with
 | Band p a b t=>match pop p a b t with
    | Some (U,u)=>Go Back u (put Y r)
    | Some (X,u)=>Go Back u (literal [0;1;1;1;1;1;1] r)
    | Some (Y,u)=>Go D11 u (Gap (put U r))
    | None=>Go Forw t (Gap r) end
 | _=>single R A l (Gap r) end.
Lemma reflect_ok l r : safe (reflect l r)->safe (Go Forw l (Gap r)).
Proof.
 destruct l as [| | | | | |p a b t]; try apply (single_ok R A).
 cbn [reflect safe]. rewrite (pop_ok L).
 destruct (pop p a b t) as [[[] u]|]; try trivial;
 try rewrite literal_ok; advance.
Qed.
Lemma enterH l r : l {{A}}> h0 R *> r -[tm]->* l <* h0 L {{A}}> r.
Proof. cbn [h0]. esx. Qed.
Lemma enterK l r : l {{A}}> k3 R *> r -[tm]->* l <* k3 L {{A}}> r.
Proof. cbn [k3]. esx. Qed.
Definition forward l r := match r with
 | H0 t=>Go Forw (H0 l) t | K3 t=>Go Forw (K3 l) t
 | Gap t=>reflect l t | Band p a b t=>Go Forw (add p b a l) t
 | _=>single R A l r end.
Lemma forward_ok l r : safe (forward l r)->safe (Go Forw l r).
Proof.
 destruct r as [| | | | | |p a b t]; try apply (single_ok R A); try apply reflect_ok;
 cbn [forward safe]; try rewrite add_ok,flip_ok; intro T;
 eapply halts_evstep; [exact T|apply enterH|exact T|apply enterK|exact T|apply fw].
Qed.

Lemma second l r : l <* h0 L <{{E}} r -[tm]->* l <* h1 {{A}}> r.
Proof. cbn [h0 h1]; esx. Qed.
Lemma carry l r : l <* h1 <{{E}} r -[tm]->* l <{{E}} h0 R *> r.
Proof. cbn [h0 h1]; esx. Qed.
Lemma bounce p a b l r :
 l <* h0 L <* words L (letters p a b) <{{E}} r -[tm]->*
 l <* h1 <* words L (letters (negb p) a b) {{A}}> r.
Proof.
 eapply evstep_trans; [apply bw|].
 rewrite <-flip_bw,(flip_ok (negb p) b a).
 eapply evstep_trans; [apply second|apply fw].
Qed.
Definition back_band p a b t r :=
 match t with
 | H0 l=>Go Forw (Band (negb p) a b (H1 l)) r
 | H1 l=>Go Back l (H0 (add (negb p) b a r))
 | _=>Go Back t (add (negb p) b a r) end.
Lemma back_band_ok p a b t r :
 safe (back_band p a b t r)->safe (Go Back (Band p a b t) r).
Proof.
 destruct t; cbn [safe dec back_band view]; try rewrite add_ok,flip_bw;
 intro T; (eapply halts_evstep; [exact T|]); try apply bw; try apply bounce.
 eapply evstep_trans; [apply bw|apply carry].
Qed.
Definition zero_band p a b t r := match pop p a b t with
 | Some (U,u)=>Go D11 u (Gap r)
 | _=>single L E (Bit 0 (Band p a b t)) r end.
Lemma zero_band_ok p a b t r :
 safe (zero_band p a b t r)->safe (Go Back (Bit 0 (Band p a b t)) r).
Proof.
 unfold zero_band. destruct (pop p a b t) as [[[] u]|] eqn:J; try apply (single_ok L E).
 change (safe (Go D11 u (Gap r))->halts tm ((0 >> view L (Band p a b t)) <{{E}} view R r)).
 rewrite pop_ok,J. advance.
Qed.
Definition back l r := match l with
 | H0 t=>Go Forw (H1 t) r | H1 t=>Go Back t (H0 r)
 | K3 t=>Go Fbridge t r
 | Band p a b t=>back_band p a b t r
 | Bit 0 (Band p a b t)=>zero_band p a b t r
 | _=>single L E l r end.
Lemma back_ok l r : safe (back l r)->safe (Go Back l r).
Proof.
 destruct l as [|[] u| | | | |]; try apply (single_ok L E); try apply back_band_ok.
 - destruct u; try apply (single_ok L E); apply zero_band_ok.
 - cbn [back]. advance.
 - cbn [back]. advance.
 - cbn [back]. advance.
Qed.

Definition q3 r := match r with
 | Gap t=>K3 t | _=>literal [0;1;1;1;1;1;1] r end.
Lemma q3_ok r : view R (q3 r)=[0;1;1;1;1;1;1] *> view R r.
Proof. destruct r; reflexivity. Qed.
Definition dstep l r := match l with
 | Band p a b t=>match pop p a b t with
    | None=>Go D11 t r
    | Some (U,u)=>Go Back u (put Y r)
    | Some (X,u)=>Go Back u (q3 r)
    | Some (Y,u)=>Go D11 u (Gap (put U r)) end
 | K3 t=>Go Fbridge t (Bit 1 (Bit 1 r))
 | H1 t=>Go Back t (H0 (Bit 1 (Bit 1 r)))
 | _=>single L D l (Bit 1 (Bit 1 r)) end.
Lemma dstep_ok l r : safe (dstep l r)->safe (Go D11 l r).
Proof.
 destruct l as [| | | | | |p a b t]; try apply (single_ok L D).
 - cbn [dstep]. advance.
 - cbn [dstep]. advance.
 - cbn [dstep safe]. rewrite (pop_ok L).
   destruct (pop p a b t) as [[[] u]|]; try trivial; cbn [safe]; try rewrite q3_ok; advance.
Qed.
Definition fstep l r := match l with
 | Band p a b t=>match pop p a b t with
   | None=>Go Fbridge t r
   | Some (U,u)=>Go D11 u (Gap (put Y (put U r)))
   | Some (X,u)=>Go (Slow L F) u (literal [1;0;1;1;0] (literal bridge r))
   | Some (Y,u)=>Go Forw (put U (put Y (put X (Bit 0 u)))) r end
 | _=>single L F l (literal bridge r) end.
Lemma fstep_ok l r : safe (fstep l r)->safe (Go Fbridge l r).
Proof.
 destruct l as [| | | | | |p a b t]; try apply (single_ok L F).
 cbn [fstep safe]. rewrite (pop_ok L).
 destruct (pop p a b t) as [[[] u]|]; try trivial; cbn [safe]; try rewrite !literal_ok; advance.
Qed.

Definition tick k l r := match k with
 | Forw=>forward l (prep R r) | Back=>back (prep L l) r
 | D11=>dstep l r | Fbridge=>fstep l r
 | Slow d q=>single d q l r end.
Lemma tick_ok k l r : safe (tick k l r)->safe (Go k l r).
Proof.
 destruct k; cbn [tick]; try apply dstep_ok; try apply fstep_ok; try apply single_ok.
 - intro T; apply forward_ok in T; cbn [safe] in *; rewrite prep_ok in T; exact T.
 - intro T; apply back_ok in T; cbn [safe] in *; rewrite prep_ok in T; exact T.
Qed.
Fixpoint batch n c := match n,c with
 | S n,Go k l r=>batch n (tick k l r) | _,_=>c end.
Lemma batch_ok n c : safe (batch n c)->safe c.
Proof.
 revert c; induction n; intro c; [trivial|]. destruct c; [trivial|].
 cbn [batch]; intro T. apply tick_ok,IHn,T.
Qed.
Definition init := Go Forw Blank Blank.
Definition check n := match N.iter n (batch 1000) init with Stop=>true|_=>false end.
Lemma check_ok n : check n=true->halts tm c0.
Proof.
 assert (K:forall c, safe (N.iter n (batch 1000) c)->safe c).
 { clear. induction n using N.peano_ind; intro c; [trivial|].
   rewrite N.iter_succ. intro T. apply IHn,(batch_ok 1000),T. }
 specialize (K init). unfold check. destruct (N.iter n (batch 1000) init);
 [intro; apply K; exact I|discriminate].
Qed.
Theorem halt : halts tm c0.
Proof. apply (@check_ok 200000000%N). native_check_eq. Time Qed.
End TM14.
Print Assumptions TM14.halt.
