From BusyCoq Require Import LongLoop Individual62 Helper.
From Coq Require Import NArith String List.
Module LL := LongLoop BB62.
Import LL Eqb.
Close Scope N.

Definition get {Y} (ls:list (head * seg * Y)) (w:seg) (h:head) :=
  find (fun '(x,y) => eqb x (h,w)) ls &&& (fun '(_,y) => Some y).

Lemma checked {Y} (ls:list (head * seg * Y)) (test:head * seg * Y -> bool) w h y :
  forallb test ls = true -> get ls w h = Some y -> test (h,w,y) = true.
Proof.
  unfold get. intros H G. rewrite forallb_forall in H.
  des_if' G. destruct p as [p y']. inverts G.
  apply find_some in E. destruct E as [E F].
  destruct (eqb_spec p (h,w)); [subst; auto|discriminate].
Qed.

Lemma firstRR tm h g t u w w' hs :
  segRLs tm [(h,g)] ((t,u)::hs) w w' -> exists z, segRR tm h t w z.
Proof.
  intro L. inverts L.
  - match goal with V:segRLs _ [] _ _ _ |- _ => inverts V end.
  - destruct ls2 as [|[a b] l]; cbn in *; match goal with X:_::_=_::_ |- _ => inverts X end; eauto.
Qed.

Module TM6.
Open Scope sym.
Definition tm := Eval compute in (TM_from_str "1RB0LB_0RC1RF_1LD1RE_0LA0RB_0RD0LD_0LE---").
Notation h0 := ((C,<[0]),(A,[0])).
Notation h1 := ((E,<[0;1]),(A,[0])).
Notation h2 := ((D,<[0;1;0]),(A,[0])).
Notation h3 := ((B,<[0;1;0;0]),(A,[0])).
Notation h4 := ((F,<[0;1;0;0;1]),(A,[0])).
Notation X := ([1;0;1;0]%sym).
Notation Y := ([0;0;0]%sym).
Notation Z1 := ([1;0;0]%sym).

Definition chunks : list (head*seg*(N*N*head)) :=
  [(h0,X,(0%N,1%N,h0)); (h0,Y,(1%N,0%N,h0)); (h0,Z1,(1%N,0%N,h0))].

Definition rules : list (head*seg*(list seg*list head)) := [
  (h0,X,([X],[h0;h0])); (h0,Y,([Z1],[])); (h0,Z1,([Y],[h0]));
  (h0,[1;0],([],[h2])); (h0,[1],([],[h1]));
  (h2,X,([X],[h2;h0])); (h2,Y,([Y;[1;0]],[])); (h2,Z1,([X],[h1]));
  (h2,[1;0],([X],[h0;h0])); (h2,[1],([],[h3]));
  (h1,X,([X],[h1])); (h1,Y,([Y;[1]],[])); (h1,Z1,([[1;0]],[h2]));
  (h1,[1;0],([[1;0]],[h1])); (h1,[1],([[1;0]],[h0;h0]));
  (h3,X,([Y;X],[])); (h3,Y,([X],[h2])); (h3,Z1,([Y;Z1],[]));
  (h3,[1;0],([Y;[1;0]],[])); (h3,[1],([],[h4]))].
Definition last : list (head*seg*(list seg*seg)) :=
  [(h0,[],([Z1],[]));(h1,[],([Y;Z1],[]));(h2,[],([Y;Z1],[]))].

Lemma bulk w h a b h' : get chunks w h = Some (a,b,h') ->
  segRLs tm ([h] ^^ N.to_nat (2^a)) ([h'] ^^ N.to_nat (2^b)) w w.
Proof.
  intro E. apply BoundedConfig.segRLs_c_spec with (T:=1000).
  unshelve eapply (checked chunks (fun '(h,w,(a,b,h')) =>
    BoundedConfig.segRLs_c tm ([h] ^^ N.to_nat (2^a)) ([h'] ^^ N.to_nat (2^b)) w w 1000) _ _ _ _ E).
  reflexivity.
Qed.
Lemma one w h ws hs : get rules w h = Some (ws,hs) ->
  segRLs tm [h] hs w (concat ws).
Proof.
  intro E. apply BoundedConfig.segRLs_c_spec with (T:=1000).
  unshelve eapply (checked rules (fun '(h,w,(ws,hs)) =>
    BoundedConfig.segRLs_c tm [h] hs w (concat ws) 1000) _ _ _ _ E).
  reflexivity.
Qed.
Lemma edge w h p : get last w h = Some p ->
  sideRLs tm [h] (w *> 0inf) (to_side p).
Proof.
  destruct p as [ws r]. intros E. unfold to_side. rewrite <-Str_app_assoc.
  apply BoundedConfig.sideRLs_c_spec with (T:=1000).
  unshelve eapply (checked last (fun '(h,w,(ws,r)) =>
    BoundedConfig.sideRLs_c tm [h] w (concat ws++r) 1000) _ _ _ _ E).
  reflexivity.
Qed.
Notation lhs := (0inf <* <[1]).
Definition start : list seg * seg := ([Z1],[]).
Definition run rounds cut :=
  match msteps (get chunks) (get rules) (get last) [h2] rounds start 1000 with
  | Some (ws,_) =>
    match skipn cut ws, segRLs_rec' (get chunks) (get rules)
          [vhead_c h2 1%N] (firstn cut ws) 1000 with
    | (1::_)::_, Some ([vhead_mk h _ (vN_c 1%N);vhead_mk _ _ (vN_c _)],_) => eqb h h4
    | _,_ => false
    end
  | _ => false
  end.

Lemma sound n k : run n k = true -> halts tm c0.
Proof.
  unfold run. destruct msteps as [[ws w]|] eqn:E; [|discriminate].
  eapply msteps_spec with (tm:=tm) (lh:=lhs) in E;
    [|apply bulk|apply one|apply edge|reflexivity|discriminate|
     apply BoundedConfig.sideRLs_c_spec with (T:=100); reflexivity].
  intro G. eapply halts_evstep.
  2: { eapply evstep_trans; [|exact E]. eapply evstep_c_spec.
       eapply Individual62.Enumerate.Permute.Flip.Compute.TM.evstep_c_spec.
       change c0 with (Individual62.Enumerate.Permute.Flip.Compute.TM.c0).
       cbn. solve_init. }
  unfold S',to_side.
  rewrite <- (firstn_skipn k ws), concat_app, Str_app_assoc.
  destruct (skipn k ws) as [|[|[] t] r]; try discriminate.
  destruct segRLs_rec' as [[hs a]|] eqn:F; try discriminate.
  destruct hs as [|[h u [|[|[]]]] [|[h' v [|m]] [|]]]; try discriminate.
  destruct (eqb_spec h h4); [subst h|discriminate].
  eapply segRLs_rec'_spec with (tm:=tm) (ctx:=fun _ => 0%N)
    (hs'v:= [h4] ++ ([h'] ^^ N.to_nat m) ++ []) in F;
    [|apply bulk|apply one|repeat econstructor].
  destruct F as [hs [F H]]. eapply vheads_c_spec with (h:=[h2]) in F. subst hs.
  apply firstRR in H. destruct H as [z H].
  eapply halts_evstep; [|apply H]. apply halted_halts; reflexivity.
  apply vhead_eval_mk with (n'0:=1%N). constructor.
Qed.
Theorem halt : halts tm c0.
Proof. apply (sound 115 1017). native_check_eq. Qed.
Print Assumptions halt.
End TM6.

