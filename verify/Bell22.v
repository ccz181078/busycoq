(* Bell 48, 49 (stage 1 #919 and #16482). Two starts of the same machine.
   At each return n = 19 + 6q + r grows to 18 + 8q + j + z.
   Only the parity of n and the finite tail determine which three residual
   computations must be checked. No external graph or trace is needed. *)
From BusyCoq Require Import Individual62 Eqb HashTable.
Require Import PrimInt63.
Require Import String List NArith PeanoNat Lia.
Import ListNotations.
Open Scope list_scope.
Open Scope sym.

Module Closure.
Definition vertex := (bool * list Sym)%type.

Module Key <: HashableType.
  Import HashConcat.
  Definition K := vertex.
  Definition K_hash : K -> HashConcat.hash_t := HashConcat.hash.
  Definition K_eq : K -> K -> bool := Eqb.eqb.
  Definition K_eq_spec : forall x y, Bool.reflect (x=y) (K_eq x y) := Eqb.eqb_spec.
End Key.
Module Value <: ValueType. Definition V := unit. End Value.
Module Seen := HashMap Key Value.
Import Seen.

Section Search.
Variable next : vertex -> option (list vertex).

(* One unit of fuel per popped item (roots plus outgoing edges). *)
Fixpoint run (fuel : nat) (seen : hmap_t) (todo : list vertex) : bool :=
  match todo, fuel with
  | nil, _ => true
  | _, O => false
  | x :: xs, S n =>
    match hmap_get x seen with
    | Some _ => run n seen xs
    | None =>
      match next x with
      | Some ys => run n (hmap_set x tt seen) (ys ++ xs)
      | None => false
      end
    end
  end.

Definition check (fuel : nat) (root : list vertex) :=
  run fuel (hmap_make 65537%uint63) root.

(* The caller owes the closure obligations of the vertices already visited. *)
Lemma run_spec fuel seen todo :
  hmap_WF seen -> run fuel seen todo = true ->
  exists P : vertex -> Prop,
    (forall x, In x todo \/ hmap_get x seen <> None -> P x) /\
    (forall x, P x -> hmap_get x seen = None ->
       exists ys, next x = Some ys /\ forall y, In y ys -> P y).
Proof.
  revert seen todo.
  induction fuel as [|n IH]; intros seen [|x xs] W H; cbn [run] in H; try discriminate.
  1,2: exists (fun z => hmap_get z seen <> None); split; intros z; cbn [In]; tauto.
  destruct (hmap_get x seen) eqn:E.
  - destruct (IH _ _ W H) as [P [incl closed]].
    exists P. split; [|exact closed].
    intros z [[<-|Hz]|Hz]; apply incl; auto; right; congruence.
  - destruct (next x) as [ys|] eqn:N; [|discriminate].
    destruct (IH _ _ (hmap_set_WF _ _ _ W) H) as [P [incl closed]].
    exists P. split.
    + intros z Hz. apply incl. destruct (K_eq_spec z x) as [->|D].
      * right. rewrite hmap_get_set_same by assumption. discriminate.
      * rewrite hmap_get_set_other by assumption. rewrite in_app_iff.
        cbn [In] in Hz. intuition congruence.
    + intros z Hz M. destruct (K_eq_spec z x) as [->|D].
      * exists ys. split; [exact N|].
        intros y Hy. apply incl. left. apply in_or_app. auto.
      * apply closed; [assumption|]. rewrite hmap_get_set_other by assumption. exact M.
Qed.

Lemma check_spec fuel root :
  check fuel root = true ->
  exists P : vertex -> Prop, (forall x, In x root -> P x) /\
    (forall x, P x -> exists ys, next x = Some ys /\ forall y, In y ys -> P y).
Proof.
  intro H. destruct (run_spec _ _ _ (hmap_make_WF _) H) as [P [incl closed]].
  exists P. split.
  - intros x Hx. apply incl. auto.
  - intros x Hx. apply closed; [assumption|apply hmap_get_make].
Qed.
End Search.
End Closure.

Module TM1.
Definition tm := Eval compute in (TM_from_str "1RB1LD_0LC1RC_1RA1RD_1LE0RB_---1LF_0LC0LA").

Definition digit n := [S1]^^n ++ [S0].
Definition block := digit 11.
Definition a := Eval compute in flat_map digit [9;5;11;9;5;9;5;7].
Definition b := Eval compute in flat_map digit [9;5;5;5;5;7;5;5;7;5;5;7;5;5;7;5;15].
Definition t := Eval compute in flat_map digit [3;7;15;9;5;9;5;7].
Definition p : list Sym := <[1;1;0;1;1;0;1;1;1;0;1;0].
Definition y : list Sym := <[1;1;0;1;1;0;0].
Definition X i := 0inf <* <[1;0;1;0] <* p^^i.
Definition start n r := 0inf <{{F}} a *> block^^n *> r.
Definition up i r := X i {{B}}> b *> r.
Definition down i r := X i <* y <{{F}} t *> r.

Ltac raw n := apply evstep_c_spec; exists (N.to_nat n); vm_compute; reflexivity.

(* A full trip back to the left end and out. *)
Lemma jump i r :
  X i <* [1;1] <{{F}} 1 >> r -[tm]->* X i {{B}}> [1;1;1;1;1] *> r.
Proof.
  induction i as [|i IH] in r |- *.
  - raw 31%N.
  - change (X i <* p <* [1;1] <{{F}} 1 >> r -[tm]->* X i <* p {{B}}> [1;1;1;1;1] *> r).
    mid (X i <* [1;1] <{{F}} digit 5 *> digit 5 *> 1 >> r); [raw 18%N|].
    cbn [digit lpow app Str_app]. follow IH. raw 32%N.
Qed.

Lemma begin_up r : start 19 (1>>r) -[tm]->* up 19 (1>>r).
Proof. raw 18215%N. Qed.

Lemma drop_one i r :
  down (S i) (1>>r) -[tm]->* down i (block *> 1>>r).
Proof. raw 346%N. Qed.

Lemma land r : down 0 (1>>r) -[tm]->* start 1 (1>>r).
Proof. raw 304%N. Qed.

(* Remove complete copies, without requiring a maximality proof. *)
Fixpoint strip (u : list Sym) (fuel : nat) (w : list Sym) : nat * list Sym :=
  match fuel with
  | S f => match skip_prefix_list u w with
    | Some v => let '(j,z) := strip u f v in (S j,z)
    | None => (O,w) end
  | O => (O,w)
  end.

Lemma strip_spec u f w j z : strip u f w = (j,z) -> w = u^^j ++ z.
Proof.
  induction f as [|f IH] in w,j |- *; cbn [strip].
  - intro E. inverts E. reflexivity.
  - destruct (skip_prefix_list u w) as [v|] eqn:V; [|intro E; inverts E; reflexivity].
    destruct (strip u f v) as [k t'] eqn:H. intro E. inverts E.
    apply skip_prefix_list_spec in V. rewrite V, (IH _ _ H).
    cbn [lpow]. rewrite app_assoc. reflexivity.
Qed.

Lemma X_add i j : X i <* p^^j = X (i+j).
Proof. unfold X. rewrite Nat.add_comm, lpow_add, Str_app_assoc. reflexivity. Qed.

Import BoundedConfig.
Definition hop (x : T) :=
  match x with
  | Build_T (S1::r) (S1::S1::l) F L =>
    match strip p 80 l with
    | (_,[]) => Some (Build_T l (S1::S1::S1::S1::S1::r) B R)
    | _ => None end
  | _ => None
  end.

Lemma hop_spec x x' i r :
  hop x = Some x' -> to_config x (X i) r -[tm]->* to_config x' (X i) r.
Proof.
  destruct x as [u l s d]. unfold hop.
  destruct u as [|[] u], l as [|[] [|[] l]]; try discriminate.
  destruct s,d; try discriminate.
  destruct (strip p 80 l) as [j [|]] eqn:E; [|discriminate].
  intro H. inverts H. apply strip_spec in E. rewrite app_nil_r in E. subst l.
  cbn [to_config Str_app]. rewrite X_add. apply jump.
Qed.

(* Either an open right context, for the repeated 6:8 exchange,
   or an infinite blank suffix, for the residual computation. *)
Definition rawstep (empty : bool) := if empty then step_r0inf tm else BoundedConfig.step tm.
Definition advance empty x := match hop x with
  | Some x' => Some x' | None => rawstep empty x end.

Fixpoint run (empty : bool) (stop : T -> bool) (f : nat) x :=
  match f with
  | O => Some x
  | S n => if stop x then Some x else
    match advance empty x with Some x' => run empty stop n x' | None => None end
  end.

Lemma run_spec empty stop f x x' i r :
  (empty = true -> r = 0inf) -> run empty stop f x = Some x' ->
  to_config x (X i) r -[tm]->* to_config x' (X i) r.
Proof.
  intros Hr. induction f as [|f IH] in x |- *; cbn [run].
  { intro E. inverts E. apply evstep_refl. }
  destruct (stop x); [intro E; inverts E; apply evstep_refl|].
  destruct (advance empty x) as [z|] eqn:E; [|discriminate].
  intro H. eapply evstep_trans; [|apply IH, H].
  unfold advance in E. destruct (hop x) as [h|] eqn:Hj.
  { inverts E. apply hop_spec,Hj. }
  eapply evstep_step; [|apply evstep_refl].
  destruct empty; cbn [rawstep] in E.
  - rewrite (Hr eq_refl). pose proof (step_r0inf_spec tm x) as U. rewrite E in U. apply U.
  - pose proof (BoundedConfig.step_spec tm x) as U. rewrite E in U. apply U.
Qed.

Lemma six i r : up i (block^^6 *> 1>>r) -[tm]->* up (i+8) (1>>r).
Proof.
  unfold up. rewrite <-X_add.
  pose proof (run_spec false (fun _ => false) 2022
    (Build_T [] (b ++ block^^6 ++ [1]) B R) (Build_T (p^^8) (b ++ [1]) B R)
    i r ltac:(discriminate) ltac:(vm_compute; reflexivity)) as H.
  exact H.
Qed.

Lemma ascent q r : start (19+q*6) (1>>r) -[tm]->+ up (19+q*8) (1>>r).
Proof.
  apply evstep_progress; [|discriminate].
  induction q as [|q IH] in r |- *; [apply begin_up|].
  replace (19+S q*6) with (19+q*6+6) by lia.
  replace (19+S q*8) with (19+q*8+8) by lia.
  unfold start. rewrite lpow_add, Str_app_assoc.
  eapply evstep_trans; [|apply six]. apply IH.
Qed.

Lemma descent j z r :
  down j (block^^z *> 1>>r) -[tm]->* start (1+j+z) (1>>r).
Proof.
  induction j as [|j IH] in z |- *.
  - unfold start. rewrite lpow_add, Str_app_assoc. destruct z; apply land.
  - replace (1+S j+z) with (1+j+S z) by lia.
    eapply evstep_trans; [|apply IH]. destruct z; apply drop_one.
Qed.

Fixpoint trim (w : list Sym) : list Sym :=
  match w with
  | [] => []
  | x::u => let v := trim u in
    match x,v with S0,[] => [] | _,_ => x::v end
  end.
Lemma trim_ok w : trim w *> 0inf = w *> 0inf.
Proof.
  induction w as [|x w IH]; [reflexivity|].
  cbn [trim Str_app]. rewrite <-IH. destruct x, (trim w); try reflexivity. apply const_unfold.
Qed.

(* Recognise the returning marker and both repeated segments. *)
Definition readback (x : T) :=
  match x with
  | Build_T u l F L =>
    match skip_prefix_list y l with
    | Some h => match strip p 80 h, skip_prefix_list t u with
      | (j,[]), Some v =>
        match strip block 80 v with
        | (z,S1::w) => Some (j,z,trim w)
        | _ => None end
      | _,_ => None end
    | _ => None end
  | _ => None
  end.

Lemma readback_spec x i j z w : readback x = Some (j,z,w) ->
  to_config x (X i) 0inf = down (i+j) (block^^z *> 1 >> w *> 0inf).
Proof.
  destruct x as [u l s d]. unfold readback. destruct s,d; try discriminate.
  destruct (skip_prefix_list y l) as [h|] eqn:E1; [|discriminate].
  destruct (strip p 80 h) as [k [|]] eqn:E2; [|discriminate].
  destruct (skip_prefix_list t u) as [v|] eqn:E3; [|discriminate].
  destruct (strip block 80 v) as [a' [|[] w']] eqn:E4; try discriminate.
  intro H. inverts H. apply skip_prefix_list_spec in E1,E3.
  apply strip_spec in E2,E4. rewrite app_nil_r in E2. subst.
  cbn [to_config]. rewrite !Str_app_assoc, X_add, trim_ok. reflexivity.
Qed.

(* Keep X_(17+8q) opaque and two p's explicit.  A vertex stores the
   parity of n and the suffix after its first (always present) 1. *)
Definition done x := match readback x with Some _ => true | None => false end.
Definition budget := N.to_nat 52000.
Definition residual r w := Build_T (p^^2) (b ++ block^^r ++ S1::w) B R.
Definition edge r w : option Closure.vertex :=
  match run true done budget (residual r w) with
  | None => None
  | Some x => match readback x with
    | Some (j,z,v) => Some (Nat.even (j+z),v)
    | _ => None end
  end.

Definition next (x : Closure.vertex) :=
  let '(e,w) := x in let r := if e then 1%nat else O in
  match edge r w, edge (2+r) w, edge (4+r) w with
  | Some a, Some b, Some c => Some [a;b;c]
  | _,_,_ => None end.

Definition wA := Eval compute in trim (flat_map digit [16;5;5;5;5;9;9;12]).
Definition wC := Eval compute in trim (flat_map digit [16;5;15;9;7;9;5;5;5;8]).
Definition roots : list Closure.vertex := [(true,wA);(true,wC)].
Definition closed := Closure.check next (N.to_nat 92000) roots.

Lemma checked : closed = true.
Proof. native_check_eq. Qed.
Local Opaque Closure.check.
(* A return has n' = 18 + 8q + j + z, so q >= 4 guarantees
   both the lower bound and the computed parity. *)
Definition cfg n w := start n (1 >> w *> 0inf).

Lemma edge_spec q r w e v : 4 <= q ->
  edge r w = Some (e,v) ->
  exists m, cfg (19+q*6+r) w -[tm]->+ cfg m v /\ 43 <= m /\ Nat.even m = e.
Proof.
  intros Hq H. unfold edge in H.
  destruct (run _ _ _ _) as [x|] eqn:E; [|discriminate].
  destruct (readback x) as [[[j z] u]|] eqn:Hb; [|discriminate]. inverts H.
  pose proof (run_spec _ _ _ _ _ (17+q*8) 0inf ltac:(auto) E) as S.
  rewrite (readback_spec _ _ _ _ _ Hb) in S.
  unfold residual in S. cbn [to_config] in S.
  rewrite X_add, !Str_app_assoc in S.
  replace (17+q*8+2) with (19+q*8) in S by lia.
  exists (1+(17+q*8+j)+z). split.
  - unfold cfg, start at 1. rewrite lpow_add, Str_app_assoc.
    eapply progress_evstep_trans; [|eapply evstep_trans; [exact S|apply descent]].
    destruct r; apply (ascent q).
  - split; [lia|].
    replace (1+(17+q*8+j)+z) with ((9+q*4)*2+(j+z)) by lia.
    rewrite Nat.even_add, Nat.even_mul, Bool.orb_true_r. destruct (Nat.even (j+z)); reflexivity.
Qed.

Definition good (P:Closure.vertex -> Prop) (c:Q*tape) :=
  exists n w, c = cfg n w /\ 43 <= n /\ P (Nat.even n,w).

Lemma advances (P:Closure.vertex -> Prop)
  (H : forall x, P x -> exists ys, next x = Some ys /\ forall y, In y ys -> P y)
  c : good P c -> exists c', good P c' /\ c -[tm]->+ c'.
Proof.
  intros (n & w & -> & N & V).
  destruct (H _ V) as (ys & E & I).
  set (r := if Nat.even n then 1%nat else O).
  change (match edge r w, edge (2+r) w, edge (4+r) w with
          | Some a, Some b, Some c => Some [a;b;c] | _,_,_ => None end = Some ys) in E.
  destruct (edge r w) as [x|] eqn:U; [|discriminate].
  destruct (edge (2+r) w) as [y|] eqn:V'; [|discriminate].
  destruct (edge (4+r) w) as [z|] eqn:Z; [|discriminate]. inverts E.
  set (q := (n-19)/6).
  assert (D : 4<=q /\ (n=19+q*6+r \/ n=19+q*6+(2+r) \/ n=19+q*6+(4+r))).
  { clear - N. unfold q,r.
    pose proof (Nat.div_mod (n-19) 6 ltac:(lia)).
    pose proof (Nat.mod_upper_bound (n-19) 6 ltac:(lia)).
    destruct (Nat.even n) eqn:G.
    - apply Nat.even_spec in G as [k Hk]. lia.
    - rewrite <- Bool.negb_true_iff, Nat.negb_even in G. apply Nat.odd_spec in G as [k Hk]. lia. }
  destruct D as [K D].
  assert (go : forall r' t, n=19+q*6+r' -> edge r' w = Some t -> In t [x;y;z] ->
    exists c', good P c' /\ cfg n w -[tm]->+ c').
  { intros r' [e u] D' L InY. destruct (edge_spec q _ _ _ _ K L) as (m & Run & M & J).
    rewrite D'. exists (cfg m u). split; [|exact Run].
    exists m,u. rewrite J. auto. }
  destruct D as [D|[D|D]].
  - apply (go _ _ D U). now left.
  - apply (go _ _ D V'). now right; left.
  - apply (go _ _ D Z). now right; right; left.
Qed.

Lemma from_start q n w :
  closed = true -> 43 <= n -> In (Nat.even n,w) roots ->
  (q;; tape0) -[tm]->* cfg n w -> ~halts tm (q;; tape0).
Proof.
  intros H K V Init. unfold closed in H.
  destruct (Closure.check_spec next (N.to_nat 92000) roots H) as (P & I & G).
  rewrite (halts_evstep_iff _ _ _ Init).
  eapply progress_nonhalt; [apply (advances P G)|].
  exists n,w. auto.
Qed.

Lemma init q n w f :
  cconfig_evstep_dec tm ([],[],S0,q) ([],a ++ block^^n ++ S1::w,S0,F) f = true ->
  (q;; tape0) -[tm]->* cfg n w.
Proof.
  intro E. apply cconfig_evstep_dec_spec in E.
  unfold cconfig_to_config in E. rewrite !Str_app_assoc in E. exact E.
Qed.

Lemma initA : c0 -[tm]->* cfg 54 wA.
Proof. apply (init A 54 wA (N.to_nat 342743)). vm_check_eq. Qed.
Lemma initC : (C;; tape0) -[tm]->* cfg 50 wC.
Proof. apply (init C 50 wC (N.to_nat 321222)). vm_check_eq. Qed.

Theorem nonhalt: ~halts tm c0.
Proof. apply (from_start A 54 wA checked); [lia|now left|apply initA]. Qed.
End TM1.

Module TM2.
Definition tm := Eval compute in (TM_from_str "1RB1RD_1RC1LD_0LA1RA_1LE0RC_---1LF_0LA0LB").
Definition ren q := match q with A => C | B => A | C => B | _ => q end.
Lemma same : Perm tm TM1.tm ren.
Proof.
  split.
  - intros q s h. destruct q,s; cbv in h |- *; congruence.
  - intros q s w d q' h. destruct q,s; cbv in h |- *; inversion h; subst; reflexivity.
Qed.
Theorem nonhalt: ~halts tm c0.
Proof.
  intro H. apply (TM1.from_start C 50 TM1.wC TM1.checked ltac:(lia)
    ltac:(now right; left) TM1.initC).
  exact (perm_halts _ _ _ A tape0 same H).
Qed.
End TM2.
Print Assumptions TM1.nonhalt.
Print Assumptions TM2.nonhalt.
