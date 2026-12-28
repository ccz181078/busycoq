From BusyCoq Require Import Individual62 Helper Longitudinal LongitudinalHalt.
From Coq Require Import String List PeanoNat Lia.
Open Scope sym.
Module TM20.
Definition tm := Eval compute in (TM_from_str "1RB0LD_0LC1RA_1RD1LC_0RE1LB_0RA1RF_0RC---").
Notation "c -->* c'" := (c -[tm]->* c') (at level 40).
Local Notation W := [0;1;0;0].
Local Notation X := [0;0;1;0;0].
Local Notation Y := [1;0;1;0;0].
Local Notation Z := [1;0;0].
Local Notation b := [((D,[]),(B,[1;0]))].
Local Notation c := [((D,[]),(C,[]))].
Local Notation home := ([1;0;1;0;1] *> 0inf).
Definition start (r:side) := home {{D}}> r.
Lemma init : c0 -->* start 0inf.
Proof. unfold start. esx. Qed.
Lemma emitB (r:side) : home <{{B}} [1;0] *> r -->* start (W *> r).
Proof. unfold start. es. Qed.
Lemma emitC (r:side) : home <{{C}} r -->* start (Z *> r).
Proof. unfold start. es. Qed.

Ltac small := apply BoundedConfig.segRLs_c_spec with (T:=100); reflexivity.
Lemma bw : segRLs tm b b W W.
Proof. small. Qed.
Lemma bx : segRLs tm b b X X.
Proof. small. Qed.
Lemma cw : segRLs tm c c W W.
Proof. small. Qed.
Lemma cx : segRLs tm c c X Y.
Proof. small. Qed.
Lemma by0 : segRLs tm b [] Y Z.
Proof. small. Qed.
Lemma bz : segRLs tm b [] Z [0].
Proof. small. Qed.

(* Returning as <B10 leaves the prefix alone, returning as <C
   changes each X to Y. The left boundary emits W or Z respectively.
   Then Z W^(1+a) Y -> 0 W^(1+a) Y -> X W^a Z in two B calls.
   This moves Z all the way across the positive gaps in one sweep. *)
Definition before (x:list Sym) p := flat_map (fun a => W^^(S a) ++ x) p.
Definition after p := flat_map (fun a => X ++ W^^a) p.

Lemma block h x n : segRLs tm h h x x -> segRLs tm h h (x^^n) (x^^n).
Proof. intro L. induction n; [apply segRLs_nil|]. exact (segRLs_concat L IHn). Qed.
Lemma pre h x p : segRLs tm h h W W -> segRLs tm h h X x ->
  segRLs tm h h (before X p) (before x p).
Proof.
  intros A1 A2. induction p as [|a p IH]; [apply segRLs_nil|].
  exact (segRLs_concat (segRLs_concat (block _ _ (S a) A1) A2) IH).
Qed.
Definition turns p := S (List.length (p:list nat)*2).
Lemma sweep p r :
  sideRLs tm (b^^(turns p)) (Z *> before Y p *> r) (after p *> 0 >> r).
Proof.
  induction p as [|a p IH].
  - exact (segRLs_sideRLs_concat bz (sideRLseq_O tm r)).
  - change (sideRLs tm (b ++ (b ++ b^^(turns p)))
      (Z *> ((W^^(S a) ++ Y) ++ before Y p) *> r)
      (((X ++ W^^a) ++ after p) *> 0 >> r)).
    rewrite !Str_app_assoc.
    eapply sideRLs_trans; [exact (segRLs_sideRLs_concat bz (sideRLseq_O tm _))|].
    pose proof (segRLs_concat bx (block _ _ a bw)) as A1.
    pose proof (segRLs_sideRLs_concat by0 (sideRLseq_O tm (before Y p *> r))) as A2.
    pose proof (sideRLs_trans (segRLs_sideRLs_concat A1 A2)
      (segRLs_sideRLs_concat (segRLs_wall'' A1) IH)) as M.
    rewrite !Str_app_assoc in M. exact M.
Qed.

Lemma emit n r s : sideRLs tm (b^^n) r s -> start r -->* start (W^^n *> s).
Proof.
  gen r s. induction n; intros r s L0.
  - inverts L0. constructor.
  - cbn [lpow]. rewrite <- lpow_shift, Str_app_assoc.
    destruct (sideRLs_split (ls1:=b) (ls2:=b^^n) L0) as [t [T Q0]].
    unfold start at 1. follow100 (sideRLs_1 _ _ _ _ _ T home). follow emitB.
    apply IHn. exact (segRLs_sideRLs_concat (segRLs_wall'' bw) Q0).
Qed.

(* A state consists of complete positive gaps, then a raw edge.
   Never evaluate tape on the whole state during simulation. *)
Definition state := (list nat * side)%type.
Definition tape (s:state) := before X (fst s) *> snd s.
Fixpoint pack n p (r:side) : state :=
  match n,p with
  | S i, a::ps => let '(q,t) := pack a ps r in (i::q,t)
  | _,_ => ([],W^^n *> after p *> r)
  end.
Lemma pack_ok n p r : tape (pack n p r) = W^^n *> after p *> r.
Proof.
  gen n. induction p as [|a p IH]; intros [|n]; try reflexivity.
  specialize (IH a). cbn [pack]. destruct (pack a p r) as [q t].
  change (((W^^(S n) ++ X) ++ before X q) *> t =
    W^^(S n) *> ((X ++ W^^a) ++ after p) *> r).
  rewrite !Str_app_assoc, <- IH. reflexivity.
Qed.
Definition more (p:list nat) (r:side) : state :=
  match p with [] => ([], W *> r) | a::q => (S a::q,r) end.
Lemma more_ok p r : tape (more p r) = W *> before X p *> r.
Proof. destruct p; reflexivity. Qed.

Fixpoint parse fuel n r : state :=
  match fuel with
  | O => ([],W^^n *> r)
  | S f =>
    match r with
    | 0>>1>>0>>0>>s => parse f (S n) s
    | 0>>0>>1>>0>>0>>0>>s =>
       match n with
       | O => ([],r)
       | S i => let '(p,t):= parse f O (0>>s) in (i::p,t)
       end
    | _ => ([],W^^n *> r)
    end
  end.
Lemma parse_ok f n r : tape (parse f n r) = W^^n *> r.
Proof.
  gen n r. induction f; intros n r; [reflexivity|].
  destruct r as [[] [[] [[] [[] [[] [[] r]]]]]]; try reflexivity.
  all: try (cbn [parse]; rewrite IHf; cbn [lpow]; rewrite <- lpow_shift,Str_app_assoc; reflexivity).
  all: destruct n as [|n]; [reflexivity|].
  cbn [parse]. specialize (IHf O (0>>r)). destruct (parse f O (0>>r)) as [p t].
  change (((W^^(S n) ++ X) ++ before X p) *> t = W^^(S n) *> X *> 0>>r).
  change (before X p *> t = 0>>r) in IHf.
  rewrite !Str_app_assoc,IHf. reflexivity.
Qed.
Fixpoint halt_rec T (q:Q) (l:list Sym) (r:side) :=
match T with
| O => false
| S T =>
  match r with m>>r =>
    match tm (q,m) with
    | None => true
    | Some (m,R,q) => halt_rec T q (m::l) r
    | Some (m,L,q) =>
      match l with
      | [] => false
      | m'::l => halt_rec T q l (m'>>m>>r)
      end
    end
  end
end.

Lemma halt_rec_spec T q l r:
  halt_rec T q l r = true -> forall l0, halts tm (l0 <* l {{q}}> r).
Proof.
  gen q l r. induction T; cbn [halt_rec]; intros; [congruence|].
  destruct r as [m r]. destruct (tm (q,m)) as [[[m0 []] q0]|] eqn:E.
  - destruct l as [|m' l]; [congruence|].
    eapply halts_step; [|econstructor; apply E].
    cbn. eapply IHT in H. apply H.
  - eapply halts_step; [|econstructor; apply E].
    cbn. eapply IHT in H. apply H.
  - eapply halted_halts,E.
Qed.

Fixpoint run n f (s:state) :=
  match n with
  | O => false
  | S n =>
    let '(q,r) := parse f O (snd s) in
    let p := fst s ++ q in
    match sideRL_c tm (D,[]) (C,[]) r f with
    | Some t => run n f (pack (turns p) p (0>>t))
    | None =>
      match sideRL_c tm (D,[]) (B,[1;0]) r f with
      | Some t => run n f (more p t)
      | None => halt_rec f D [] r
      end
    end
  end.
Lemma sound n f s : run n f s = true -> halts tm (start (tape s)).
Proof.
  gen s. induction n; intros [p r]; [discriminate|].
  cbn [run fst snd]. pose proof (parse_ok f O r) as P.
  destruct (parse f O r) as [q u].
  change (before X q *> u = r) in P.
  unfold tape. cbn [fst snd].
  replace (before X p *> r) with (before X (p++q) *> u)
    by (unfold before in *; rewrite flat_map_app,Str_app_assoc,P;reflexivity).
  destruct (sideRL_c tm (D,[]) (C,[]) u f) as [t|] eqn:E.
  - intro K. apply IHn in K. rewrite pack_ok in K.
    apply sideRL_c_spec in E.
    assert (R:sideRLs tm c u t) by (econstructor; [exact E|constructor]).
    pose proof (segRLs_sideRLs_concat (pre _ _ (p++q) cw cx) R) as M.
    eapply halts_evstep; [exact K|].
    unfold start at 1. follow100 (sideRLs_1 _ _ _ _ _ M home). follow emitC.
    apply emit,sweep.
  - destruct (sideRL_c tm (D,[]) (B,[1;0]) u f) as [t|] eqn:F0.
    + intro K. apply IHn in K. rewrite more_ok in K.
      apply sideRL_c_spec in F0.
      assert (R:sideRLs tm b u t) by (econstructor; [exact F0|constructor]).
      pose proof (segRLs_sideRLs_concat (pre _ _ (p++q) bw bx) R) as M.
      eapply halts_evstep; [exact K|].
      unfold start at 1. follow100 (sideRLs_1 _ _ _ _ _ M home). apply emitB.
    + intro K. assert (L0:sideRLs_halt tm b u) by (constructor; apply (halt_rec_spec _ _ _ _ K)).
      apply (sideRLs_halt_single _ _ _ _ (segRLs_sideRLs_halt_concat _ _ _ _ _ _ (pre _ _ (p++q) bw bx) L0) home).
Qed.

Theorem halt : halts tm c0.
Proof.
  eapply halts_evstep; [|exact init].
  apply (sound (45*100) (80*100) ([],0inf)). native_check_eq.
Qed.
End TM20.
Print Assumptions TM20.halt.
