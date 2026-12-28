(* Alternative verification of BB6 #162, with delayed sweeps on a stack.
   Reuses the packed XOR algebra and FIFO proof from fast37/CCA3.v;
   no dependency on a previous halting proof or external certificates. *)
From Coq Require Uint63 ZArith List Bool Lia.
(* Word packer from PR #162. *)
Module Word.
Import Uint63 ZArith List Bool Lia.
Import ListNotations.
Local Open Scope uint63.

Definition idx32 : list int :=
  [0;1;2;3;4;5;6;7;8;9;10;11;12;13;14;15;16;17;18;19;20;21;22;23;24;25;26;27;28;29;30;31].
Definition wbits (x : int) : list bool := map (bit x) idx32.

Fixpoint packn (k : int) (l : list bool) : int :=
  match l with
  | [] => 0
  | b :: l => (b2i b << k) lor packn (k + 1) l
  end.
Definition pack (l : list bool) : int := packn 0 l.

Lemma bit_packn l : forall k j, (to_Z k + Z.of_nat (List.length l) <= 63)%Z -> (to_Z j < 63)%Z ->
  bit (packn k l) j = (k <=? j) && nth (Z.to_nat (to_Z j - to_Z k)) l false.
Proof.
  induction l as [|b l IH]; intros k j Hk Hj; cbn [packn List.length] in *.
  - rewrite bit_0. destruct (Z.to_nat _); now rewrite andb_false_r.
  - assert (Hb : (0 <= to_Z k < 9223372036854775808)%Z) by apply to_Z_bounded.
    assert (Hk1 : to_Z (k + 1) = (to_Z k + 1)%Z).
    { rewrite add_spec, Z.mod_small; [reflexivity|].
      change wB with 9223372036854775808%Z. change (to_Z 1) with 1%Z. lia. }
    rewrite lor_spec, bit_lsl, bit_b2i.
    rewrite IH; [|rewrite Hk1; lia|exact Hj].
    destruct (lebP (k + 1) j) as [H4|H4]; rewrite Hk1 in H4;
      destruct (ltbP j k) as [H|H]; cbn [orb andb]; try lia.
    + destruct (lebP digits j) as [H1|H1]; [change (to_Z digits) with 63%Z in H1; lia|].
      destruct (lebP k j) as [H2|H2]; [|lia].
      destruct (eqbP (j - k) 0) as [H3|H3].
      * rewrite sub_spec, Z.mod_small in H3 by (change wB with 9223372036854775808%Z; pose proof (to_Z_bounded j); lia).
        change (to_Z 0) with 0%Z in H3. lia.
      * cbn [andb orb].
        replace (Z.to_nat (to_Z j - to_Z k)) with (S (Z.to_nat (to_Z j - to_Z (k + 1)))) by (rewrite Hk1; lia).
        reflexivity.
    + destruct (lebP k j); [lia|]. reflexivity.
    + destruct (lebP digits j) as [H1|H1]; [change (to_Z digits) with 63%Z in H1; lia|].
      destruct (lebP k j) as [H2|H2]; [|lia].
      assert (to_Z j = to_Z k) by lia.
      destruct (eqbP (j - k) 0) as [H3|H3].
      * replace (Z.to_nat (to_Z j - to_Z k)) with O by lia. cbn. now rewrite orb_false_r.
      * exfalso. apply H3. rewrite sub_spec. replace (to_Z j - to_Z k)%Z with 0%Z by lia. reflexivity.
Qed.

Lemma wbits_pack l : List.length l = 32%nat -> wbits (pack l) = l.
Proof.
  intro H. unfold wbits, idx32, pack. cbn [map].
  rewrite !bit_packn by first [reflexivity | (rewrite H; change (to_Z 0) with 0%Z; lia)].
  do 32 (destruct l as [|? l]; [discriminate|]). destruct l; [|discriminate]. reflexivity.
Qed.

Lemma length_wbits x : List.length (wbits x) = 32%nat.
Proof. reflexivity. Qed.

End Word.

From BusyCoq Require Import Individual62.
From Coq Require Import Bool String List ZArith Lia btauto.Btauto.
From Coq Require Uint63.

Module XorTree.
Fixpoint tree (n:nat) : Type :=
match n with O => bool | S n => (tree n * tree n)%type end.

Fixpoint add n : tree n -> tree n -> tree n :=
match n with
| O => xorb
| S n => fun x y => (add n (fst x) (fst y), add n (snd x) (snd y))
end.

Fixpoint zeta n : tree n -> tree n :=
match n with
| O => fun x => x
| S n => fun x => let a := zeta n (fst x) in
                  let b := zeta n (snd x) in (add n a b,b)
end.

Fixpoint bits n : tree n -> list bool :=
match n with
| O => fun x => [x]
| S n => fun x => bits n (fst x) ++ bits n (snd x)
end.

Lemma add_assoc n (a b c:tree n):
  add n (add n a b) c = add n a (add n b c).
Proof.
  induction n; cbn [tree] in *.
  - cbn [add]. btauto.
  - destruct a,b,c; cbn [add]; f_equal; apply IHn.
Qed.

Lemma add_swap n (a b c d:tree n):
  add n (add n a b) (add n c d) = add n (add n a c) (add n b d).
Proof.
  induction n; cbn [tree] in *.
  - cbn [add]. btauto.
  - destruct a,b,c,d; cbn [add]; f_equal; apply IHn.
Qed.

Lemma add_cancel n (a b:tree n): add n (add n a b) b = a.
Proof.
  induction n; cbn [tree] in *.
  - cbn [add]. btauto.
  - destruct a,b; cbn [add]; f_equal; apply IHn.
Qed.

Lemma zeta_add n (a b:tree n):
  zeta n (add n a b) = add n (zeta n a) (zeta n b).
Proof.
  induction n; cbn [tree] in *.
  - reflexivity.
  - destruct a,b; cbn [add zeta fst snd].
    rewrite !IHn,add_swap. reflexivity.
Qed.

Lemma zeta_involutive n (a:tree n): zeta n (zeta n a) = a.
Proof.
  induction n; cbn [tree] in *.
  - reflexivity.
  - destruct a; cbn [zeta fst snd].
    rewrite zeta_add,!IHn,add_cancel. reflexivity.
Qed.

Lemma add_cancel_six n (a b c d:tree n):
  add n (add n (add n (add n (add n a b) c) d) c) b = add n a d.
Proof.
  induction n; cbn [tree] in *.
  - cbn [add]. btauto.
  - destruct a,b,c,d; cbn [add]; f_equal; apply IHn.
Qed.
End XorTree.

Module PackedTree.
Import XorTree.
Import PrimInt63.
Local Open Scope uint63_scope.
Local Notation int := Uint63.int.
Local Notation bit := Uint63.bit.
Local Infix "lxor" := Uint63.lxor (at level 40, left associativity).

(* Thirty-two bits fit in a Coq native integer, with power-of-two leaves. *)
Fixpoint read n (i x:int) : XorTree.tree n :=
match n with
| O => bit x i
| S n => (read n i x, read n (Uint63.add i (Uint63.of_Z (Z.of_nat (Nat.pow 2 n)))) x)
end.

Lemma read_xor n i x y:
  read n i (x lxor y) = XorTree.add n (read n i x) (read n i y).
Proof.
  gen i. induction n; cbn [read XorTree.add fst snd]; intros.
  - apply Uint63.lxor_spec.
  - rewrite !IHn. reflexivity.
Qed.

Definition word := Eval compute in (fun x => read 5 0 x).
End PackedTree.

Module Replay162.
Fixpoint sweep a bs :=
match bs with
| [] => (a,[])
| b::bs => let (c,bs') := sweep (xorb a b) bs in
           (c,xorb a b::bs')
end.

Fixpoint many (xs bs : list bool) :=
  match xs with
  | [] => ([],bs)
  | a::xs => let '(b,ds) := sweep a bs in
             let '(ys,es) := many xs ds in (b::ys,es)
  end.
Definition Rows xs ys u v := many xs u = (ys,v).

Lemma vertical {x y z w a b c} :
  Rows x y a b -> Rows z w b c -> Rows (x++z) (y++w) a c.
Proof.
  unfold Rows. gen y a. induction x; cbn [many app]; intros.
  - inverts H; assumption.
  - destruct (sweep a a0) as [d ds]. destruct (many x ds) as [u v] eqn:E.
    inverts H. now rewrite (IHx _ _ E H0).
Qed.
Lemma sweep_app a b c u v x y :
  sweep a u = (b,v) -> sweep b x = (c,y) -> sweep a (u++x) = (c,v++y).
Proof.
  gen a v. induction u; cbn [sweep app]; intros.
  - inverts H; assumption.
  - destruct (sweep (xorb a0 a) u) as [d w] eqn:E.
    inverts H. now rewrite (IHu _ _ E H0).
Qed.
Lemma horizontal {x y z a b c d} :
  Rows x y a b -> Rows y z c d -> Rows x z (a++c) (b++d).
Proof.
  unfold Rows. gen y z a c. induction x; cbn [many]; intros.
  - inverts H. inverts H0. reflexivity.
  - destruct (sweep a a0) as [e es] eqn:E. destruct (many x es) as [w t] eqn:F.
    inverts H. cbn [many] in H0. destruct (sweep e c) as [f fs] eqn:G.
    destruct (many w fs) as [p r] eqn:K. inverts H0.
    rewrite (sweep_app _ _ _ _ _ _ _ E G), (IHx _ _ _ _ F K). reflexivity.
Qed.

Import XorTree.

(* A square of 2^n calls crossing 2^n cells, in O(n*2^n) operations. *)
Lemma square n (a b:tree n):
  Rows (bits n a) (bits n (add n a (zeta n b)))
    (bits n b) (bits n (add n b (zeta n a))).
Proof.
  gen a b. induction n; intros.
  - destruct a,b; reflexivity.
  - destruct a as [a0 a1], b as [b0 b1].
    pose proof (vertical
      (horizontal (IHn a0 b0) (IHn (add n a0 (zeta n b0)) b1))
      (horizontal (IHn a1 (add n b0 (zeta n a0)))
        (IHn (add n a1 (zeta n (add n b0 (zeta n a0))))
          (add n b1 (zeta n (add n a0 (zeta n b0))))))) as H.
    rewrite !zeta_add,!zeta_involutive in H.
    cbn [bits add zeta fst snd].

    (* Only XOR cancellation remains; no simulated rows are expanded. *)
    rewrite <- !add_assoc.
    rewrite <- !add_assoc in H.
    rewrite !add_cancel_six in H.
    exact H.
Qed.
Import PrimInt63.

Fixpoint take n (bs:list bool) : option (XorTree.tree n * list bool) :=
match n with
| O => match bs with [] => None | b::bs => Some (b,bs) end
| S n =>
  match take n bs with
  | None => None
  | Some (a,bs) => match take n bs with
                   | None => None | Some (b,bs) => Some ((a,b),bs) end
  end
end.

Lemma take_spec n bs x rest:
  take n bs = Some (x,rest) -> bs = XorTree.bits n x ++ rest.
Proof.
  gen bs x rest. induction n; cbn [take]; intros.
  - destruct bs; inverts H. reflexivity.
  - destruct (take n bs) as [[a bs0]|] eqn:E0; [|congruence].
    destruct (take n bs0) as [[b bs1]|] eqn:E1; [|congruence].
    inverts H. apply IHn in E0. apply IHn in E1.
    rewrite E0,E1. cbn [XorTree.bits]. rewrite app_assoc. reflexivity.
Qed.

Import PackedTree XorTree.

Local Notation int := Uint63.int.
Local Infix "lxor" := Uint63.lxor (at level 40, left associativity).
Definition stream (x:int) := bits 5 (word x).
Definition digits (x:int) := bits 5 (zeta 5 (word x)).
Lemma bits_len n (x : tree n) : List.length (bits n x) = 2^n.
Proof. induction n; [reflexivity|]. cbn [bits]. rewrite length_app,!IHn; cbn; lia. Qed.
Lemma app_len {A} (l r u v:list A) : l++r = u++v ->
  List.length l = List.length u -> l = u /\ r = v.
Proof.
  gen u. induction l; destruct u; cbn; intros; try discriminate; auto.
  inverts H. destruct (IHl u ltac:(assumption) ltac:(lia)) as [-> ->]. auto.
Qed.
Lemma bits_inj n (x y : tree n) : bits n x = bits n y -> x = y.
Proof.
  gen x y. induction n; intros.
  - inverts H; reflexivity.
  - destruct x,y. cbn [bits fst snd] in H.
    apply app_len in H as [H J]; [|now rewrite !bits_len]. f_equal; now apply IHn.
Qed.
Lemma stream_pack xs : List.length xs = 32 -> stream (Word.pack xs) = xs.
Proof. exact (Word.wbits_pack xs). Qed.
Definition pack32 (x : tree 5) := Word.pack (bits 5 (zeta 5 x)).
Lemma digits_pack x : digits (pack32 x) = bits 5 x.
Proof.
  assert (E : word (pack32 x) = zeta 5 x).
  { apply (bits_inj 5). exact (stream_pack _ (bits_len 5 _)). }
  unfold digits. rewrite E,zeta_involutive. reflexivity.
Qed.

Lemma add_comm n (x y:XorTree.tree n) : add n x y = add n y x.
Proof.
  induction n; cbn [add]; [apply xorb_comm|]. rewrite (IHn (fst x)),(IHn (snd x)). reflexivity.
Qed.

Lemma leaf a b :
  Rows (stream a) (stream (a lxor b)) (digits b) (digits (a lxor b)).
Proof.
  change (Rows (bits 5 (read 5 0 a)) (bits 5 (read 5 0 (a lxor b)))
    (bits 5 (zeta 5 (read 5 0 b))) (bits 5 (zeta 5 (read 5 0 (a lxor b))))).
  pose proof (square 5 (read 5 0 a) (zeta 5 (read 5 0 b))) as H.
  rewrite zeta_involutive in H. rewrite !read_xor,zeta_add.
  rewrite (add_comm _ (zeta _ _)) in H. exact H.
Qed.

Fixpoint mix (x y:list int) :=
  match x,y with a::x,b::y => (a lxor b)::mix x y | _,_ => [] end.
(* The FIFO of a block is its response to a run of zero inputs.
   Each element is a column of 32 signals packed in time order.
   Equal blocks compose as (x XOR y) ++ y.  Thus one arbitrary input
   a replaces the queue b::q by q ++ [a XOR b], emitting a XOR b. *)
Inductive Block : list int -> list bool -> Prop :=
| Single b : Block [b] (digits b)
| Pair x y u v : Block x u -> Block y v -> List.length x = List.length y ->
    Block (mix x y ++ y) (u++v).

Lemma mix_rot x y a b : List.length x = List.length y ->
  mix (x++[a]) (y++[b]) = mix x y ++ [a lxor b].
Proof.
  gen y. induction x; destruct y; simpl; intros; try congruence.
  rewrite IHx by lia. reflexivity.
Qed.
Lemma block_nonempty x u : Block x u -> x <> [].
Proof. induction 1; [congruence|]. intro E. apply app_eq_nil in E; tauto. Qed.

Lemma through a x xs bs : Block (x::xs) bs ->
  exists cs, Block (xs++[a lxor x]) cs /\
    Rows (stream a) (stream (a lxor x)) bs cs.
Proof.
  intro H. remember (x::xs) as q. gen a x xs.
  induction H; intros.
  - inverts Heqq. eexists. split; [constructor|apply leaf].
  - destruct x as [|b x]; [exfalso; now apply (block_nonempty _ _ H)|].
    destruct y as [|c y]; [discriminate|]. cbn [mix app] in Heqq. inverts Heqq.
    destruct (IHBlock1 a _ _ eq_refl) as [u' [Hu Eu]].
    destruct (IHBlock2 (a lxor b) _ _ eq_refl) as [v' [Hv Ev]].
    assert (E : (a lxor b) lxor c = a lxor (b lxor c))
      by (apply Uint63.bit_ext; intro; rewrite !Uint63.lxor_spec; btauto).
    rewrite E in Ev.
    exists (u'++v'). split.
    + pose proof (Pair _ _ _ _ Hu Hv ltac:(rewrite !length_app; cbn in *; lia)) as K.
      rewrite mix_rot in K by (cbn in *; lia).
      replace ((a lxor b) lxor ((a lxor b) lxor c)) with c in K
        by (apply Uint63.bit_ext; intro; rewrite !Uint63.lxor_spec; btauto).
      rewrite E,<-app_assoc in K. rewrite <-app_assoc. exact K.
    + eapply horizontal; eauto.
Qed.

Definition fifo := (list int*list int)%type.
Definition seqQ (q:fifo) := fst q ++ rev (snd q).
Definition tolist (q:fifo) := rev_append (rev_append (fst q) []) (rev_append (snd q) []).
Lemma tolist_spec q : tolist q = seqQ q.
Proof. unfold tolist, seqQ. rewrite !rev_append_rev,!app_nil_r,rev_involutive. reflexivity. Qed.
Definition queue_step (a:int) (q:fifo) :=
  let '(f,r) := match q with ([],r) => (rev_append r [],[]) | _ => q end in
  match f with
  | b::f => let c := a lxor b in (c,(f,c::r))
  | _ => (a,q)
  end.
Lemma queue_view a q x xs : seqQ q = x::xs ->
  queue_step a q = (a lxor x, snd (queue_step a q)) /\
  seqQ (snd (queue_step a q)) = xs ++ [a lxor x].
Proof.
  destruct q as [[|b f] r]; unfold seqQ; cbn [fst snd queue_step app]; intros.
  - rewrite rev_append_rev,app_nil_r,H. split; reflexivity.
  - inverts H. cbn [fst snd rev]. now rewrite app_assoc.
Qed.

(* All linear traversals during a carry must be tail recursive. *)
Fixpoint mix_back (x y acc:list int) :=
  match x,y with a::x,b::y => mix_back x y ((a lxor b)::acc) | _,_ => acc end.
Lemma mix_back_ok x y acc : mix_back x y acc = rev_append (mix x y) acc.
Proof.
  gen y acc. induction x; destruct y; intros; cbn [mix mix_back rev_append]; auto.
Qed.
Definition merge (l r:fifo) : fifo :=
  let y := tolist r in (rev_append (mix_back (tolist l) y []) [],rev_append y []).

Definition Fits k q bs := Block (seqQ q) bs /\ List.length (seqQ q) = k.
Lemma mix_length a b : List.length a = List.length b ->
  List.length (mix a b) = List.length a.
Proof. gen b. induction a; destruct b; cbn; intros; try congruence. f_equal; apply IHa;lia. Qed.

Lemma merge_spec k q p xs ys :
  Fits k q xs -> Fits k p ys -> Fits (k+k) (merge q p) (xs++ys).
Proof.
  intros [H E] [G F]. unfold Fits,merge,seqQ; cbn [fst snd].
  rewrite !tolist_spec,mix_back_ok,!rev_append_rev,!app_nil_r,!rev_involutive.
  split; [apply Pair; eauto; congruence|]. rewrite length_app,mix_length;congruence.
Qed.
End Replay162.

Import PrimInt63 XorTree Replay162.
Local Notation int := Uint63.int.

(* Near end first. The length tags store logarithms; the correctness
   invariant does not depend on the scheduling/order of the tags. *)
Definition forest := list (nat*fifo).
Inductive Valid : forest -> list bool -> Prop :=
| nilF : Valid [] []
| consF d q fs xs ys : Fits (2^d) q xs -> Valid fs ys -> Valid ((d,q)::fs) (xs++ys).

Fixpoint sweep32 (a:int) (fs:forest) : int*forest :=
  match fs with
  | [] => (a,[])
  | (d,q)::fs =>
      let '(b,p) := queue_step a q in
      let '(c,gs) := sweep32 b fs in (c,(d,p)::gs)
  end.
Lemma sweep32_spec fs xs a b gs :
  Valid fs xs -> sweep32 a fs = (b,gs) ->
  exists ys, Valid gs ys /\ Rows (stream a) (stream b) xs ys.
Proof.
  intro H. gen a b gs. induction H; intros.
  - inverts H. exists (@nil bool). split; [constructor|]. unfold Rows.
    generalize (stream b). induction l; cbn [many sweep]; [|rewrite IHl]; reflexivity.
  - destruct H as [P L]. destruct (seqQ q) as [|x l] eqn:E;
      [exfalso; now apply (block_nonempty _ _ P)|].
    destruct (through a _ _ _ P) as [u [U V]].
    destruct (queue_view a q x l E) as [J K].
    cbn [sweep32] in H1. destruct (queue_step a q) as [c p]. cbn [snd] in J,K.
    inverts J. destruct (sweep32 _ fs) as [c r] eqn:M. inverts H1.
    destruct (IHValid _ _ _ M) as [v [D F]].
    exists (u++v). split; [|eapply horizontal; eauto].
    constructor; [|exact D]. unfold Fits. rewrite K. split; [exact U|].
    rewrite length_app. cbn [List.length] in *; lia.
Qed.

(* Redundant binary: when there are already two blocks of this size,
   keep the new one and carry the two old ones. This leaves a small
   block for a subsequent pop. *)
Fixpoint put (d:nat) (q:fifo) (fs:forest) : forest :=
  (d,q)::match fs with
  | (i,l)::(j,r)::gs =>
      if Nat.eqb i d && Nat.eqb j d then put (S d) (merge l r) gs else fs
  | _ => fs
  end.
Lemma pow2 d : 2^(S d) = 2^d + 2^d.
Proof. cbn; lia. Qed.
Lemma put_spec fs xs d q u : Valid fs xs -> Fits (2^d) q u -> Valid (put d q fs) (u++xs).
Proof.
  revert fs xs d q u. fix IH 1. intros fs xs d q u H G.
  destruct fs as [|[i l] [|[j r] gs]]; cbn [put]; constructor; try assumption.
  destruct (Nat.eqb i d && Nat.eqb j d) eqn:E; [|assumption].
  rewrite andb_true_iff,!Nat.eqb_eq in E. destruct E; subst.
  inversion H as [|? ? ? ? ? Hl Hr]; subst.
  inversion Hr as [|? ? ? ? ? Hk Hg]; subst.
  rewrite app_assoc. apply IH; [assumption|rewrite pow2;now apply merge_spec].
Qed.

Fixpoint cut (ticks rest acc : list int) :=
  match ticks, rest with
  | _::_::t,x::r => cut t r (x::acc)
  | _,_ => (rev_append acc [],rest)
  end.
Lemma cut_spec ticks l r acc :
  length ticks = length l + length l ->
  cut ticks (l++r) acc = (rev acc++l,r).
Proof.
  gen ticks acc. induction l; intros.
  - destruct ticks; [|discriminate]. cbn [cut]. now rewrite rev_append_rev.
  - destruct ticks as [|x [|y ticks]]; cbn [length] in H; try lia.
    cbn [app cut]. rewrite IHl by lia. cbn [rev]. now rewrite <-app_assoc.
Qed.

Definition halves (q:fifo) : fifo*fifo :=
  let z := tolist q in
  let '(l,r) := cut z z [] in (([],mix_back l r []),(r,[])).
Lemma unmix x y : length x = length y -> mix (mix x y) y = x.
Proof.
  gen y. induction x; intros [|a' y] E; try discriminate; [reflexivity|].
  cbn [mix]. f_equal.
  - apply Uint63.bit_ext; intro. rewrite !Uint63.lxor_spec. btauto.
  - apply IHx. now injection E.
Qed.
Lemma halves_ok d q xs p r :
  Fits (2^S d) q xs -> halves q = (p,r) ->
  exists u v, xs = u++v /\ Fits (2^d) p u /\ Fits (2^d) r v.
Proof.
  unfold Fits,halves. rewrite tolist_spec,pow2. intros [H L].
  generalize dependent (seqQ q). intros z H L.
  destruct H as [b|x y u v G J E].
  - cbn [length] in L; lia.
  - rewrite length_app,mix_length in L by assumption.
    rewrite cut_spec with (l:=mix x y) by (rewrite length_app,mix_length;lia).
    intros K. inverts K. exists u,v. unfold seqQ; cbn [fst snd rev app].
    rewrite mix_back_ok,rev_append_rev,!app_nil_r,rev_involutive,unmix by auto.
    repeat split; auto; lia.
Qed.
Lemma singleton q xs : Fits 1 q xs -> exists b, tolist q = [b] /\ xs = digits b.
Proof.
  unfold Fits. rewrite tolist_spec. generalize (seqQ q). intros z [H L].
  destruct H as [b|x y u v G J E]; [eauto|].
  rewrite length_app,mix_length in L by assumption. lia.
Qed.
Fixpoint fetch d (q:fifo) (fs:forest) : int*forest :=
  match d with
  | O => (hd 0%uint63 (tolist q),fs)
  | S d => let '(p,r) := halves q in fetch d p ((d,r)::fs)
  end.
Lemma fetch_spec d q fs xs ys b gs : Fits (2^d) q xs -> Valid fs ys ->
  fetch d q fs = (b,gs) ->
  exists zs, Valid gs zs /\ xs++ys = digits b++zs.
Proof.
  gen q fs xs ys. induction d; cbn [fetch]; intros.
  - destruct (singleton _ _ H) as [w [E K]]. rewrite E in H1. inverts H1. subst; eauto.
  - destruct (halves q) as [p r] eqn:E.
    destruct (halves_ok _ _ _ _ _ H E) as [u [v [-> [P R]]]].
    rewrite <-app_assoc. eapply IHd; [exact P|constructor; eauto|exact H1].
Qed.

Fixpoint mirror n : tree n -> tree n :=
  match n with
  | O => fun x => x
  | S n => fun x => (mirror n (snd x),mirror n (fst x))
  end.
Lemma mirror_spec n x : bits n (mirror n x) = rev (bits n x).
Proof.
  induction n; [reflexivity|]. cbn [mirror bits fst snd]. now rewrite !IHn,rev_app_distr.
Qed.
Fixpoint store (fuel:nat) (bs:list bool) (fs:forest) : list bool * forest :=
  match fuel with
  | O => (rev_append bs [],fs)
  | S f =>
      match take 5 bs with
      | None => (rev_append bs [],fs)
      | Some (x,r) => store f r (put O ([pack32 (mirror 5 x)],[]) fs)
      end
  end.
Lemma store_spec fuel bs fs xs cs gs :
  Valid fs xs -> store fuel bs fs = (cs,gs) ->
  exists ys, Valid gs ys /\ rev bs ++ xs = cs ++ ys.
Proof.
  gen bs fs xs. induction fuel; cbn [store]; intros.
  - inverts H0. rewrite rev_append_rev,app_nil_r; eauto.
  - destruct (take 5 bs) as [[x r]|] eqn:E.
    + apply take_spec in E. subst bs.
      assert (P: Fits (2^0) ([pack32 (mirror 5 x)],[]) (rev (bits 5 x))).
      { split; [rewrite <- mirror_spec,<- digits_pack;constructor|reflexivity]. }
      rewrite rev_app_distr,<-app_assoc.
      exact (IHfuel _ _ _ (put_spec _ _ _ _ _ H P) H0).
    + inverts H0. rewrite rev_append_rev,app_nil_r; eauto.
Qed.

(* Pending inputs to the forest are kept in reverse order. An empty
   forest simply passes the signals to the single leftmost bit. *)
Fixpoint parity (p:bool) (xs:list bool) :=
  match xs with [] => p | x::xs => parity (xorb p x) xs end.
Lemma parity_app p xs ys : parity p (xs++ys) = parity (parity p xs) ys.
Proof. gen p. induction xs; cbn [parity app]; auto. Qed.
Record zone := ZN {
  near : list bool; pending : list bool; far : forest; leftbit : bool }.

Inductive Zone : zone -> list bool -> bool -> Prop :=
| zone_ok cs ls fs p xs ys ts :
   Valid fs xs -> Rows (rev ls) ts xs ys ->
   Zone (ZN cs ls fs p) (cs++ys) (parity p ts).

Definition insert b z := ZN (b::near z) (pending z) (far z) (leftbit z).
Lemma insert_ok z xs p b : Zone z xs p -> Zone (insert b z) (b::xs) p.
Proof. destruct 1. eapply (zone_ok (b::cs)); eauto. Qed.

(* At the 32nd sweep update all queues and re-tile the near end.
   A shorter or longer pending list is valid too; the check is exact. *)
Definition settle cs ls fs p :=
  match take 5 ls with
  | Some (w,[]) =>
     let '(a,gs) := sweep32 (Word.pack (bits 5 (mirror 5 w))) fs in
     let '(ds,hs) := store 8 (rev_append cs []) gs in
     ZN ds [] hs (parity p (stream a))
  | _ => ZN cs ls fs p
  end.
Lemma settle_ok cs ls fs p xs q :
  Zone (ZN cs ls fs p) xs q -> Zone (settle cs ls fs p) xs q.
Proof.
  intro V. unfold settle. destruct (take 5 ls) as [[w [|b r]]|] eqn:E; try exact V.
  apply take_spec in E. rewrite app_nil_r in E. subst ls.
  inversion V as [cs' ls' fs' p' u v ts H G]; subst.
  destruct (sweep32 _ fs) as [a gs] eqn:J.
  destruct (sweep32_spec _ _ _ _ _ H J) as [ys [P R]].
  rewrite stream_pack,mirror_spec in R by apply (bits_len 5).
  change (Rows (rev (bits 5 w)) ts u v) in G.
  unfold Rows in G,R. rewrite G in R. inverts R.
  destruct (store 8 _ _) as [ds hs] eqn:M.
  destruct (store_spec _ _ _ _ _ _ P M) as [vs [T K]].
  rewrite rev_append_rev,app_nil_r,rev_involutive in K. rewrite K.
  exact (zone_ok ds [] hs _ vs vs [] T eq_refl).
Qed.

Definition advance (a:bool) z :=
  let '(b,cs) := sweep a (near z) in
  settle cs (b::pending z) (far z) (leftbit z).
Lemma advance_ok a z xs p c xs' :
  Zone z xs p -> sweep a xs = (c,xs') ->
  Zone (advance a z) xs' (xorb p c).
Proof.
  destruct 1. unfold advance. cbn [near pending far leftbit].
  destruct (sweep a cs) as [b ds] eqn:E.
  destruct (sweep b ys) as [d vs] eqn:F.
  rewrite (sweep_app _ _ _ _ _ _ _ E F). intro K. inverts K.
  apply settle_ok. replace (xorb (parity p ts) c) with (parity p (ts++[c]))
    by (rewrite parity_app; reflexivity).
  eapply zone_ok; [exact H|].
  cbn [rev]. eapply vertical; [exact H0|]. unfold Rows. cbn [many]. now rewrite F.
Qed.

Definition bitSym (b:bool) := if b then 1%sym else 0%sym.
Definition empty := ZN [] [] [] false.
Definition plain (b:bool) := ZN [] [] [] b.
Definition letter b := [bitSym (negb b);1;1;1]%sym.
Definition pre (p:bool) : side := if p then 1 >> 0inf else 0inf.
Definition show bs p := flat_map letter bs *> pre p.
Definition Left z (l:list Sym) s :=
  exists bs p, Zone z bs p /\ s = l *> show bs p.

(* The short prefix may be exhausted partway through a batch.
   Remove one unadvanced word, then feed just this word the pending
   inputs. The emitted outputs become the pending inputs of the rest. *)
Definition expose (z:zone) : zone :=
  match z with
  | ZN [] ls ((d,q)::fs) p =>
     let '(b,gs) := fetch d q fs in
     let '(ys,cs) := many (rev_append ls []) (digits b) in
     ZN cs (rev_append ys []) gs p
  | _ => z
  end.
Lemma expose_ok z xs p :
  Zone z xs p -> Zone (expose z) xs p /\ (near (expose z) = [] -> far (expose z) = []).
Proof.
  destruct 1.
  destruct cs as [|a cs]; [|split;[econstructor;eauto|discriminate]].
  destruct fs as [|[d q] fs]; [split;[econstructor;eauto|reflexivity]|].
  inversion H as [|? ? ? u v P R]; subst.
  cbn [expose]. destruct (fetch d q fs) as [b gs] eqn:E.
  destruct (fetch_spec _ _ _ _ _ _ _ P R E) as [zs [J K]].
  rewrite K in H0. rewrite rev_append_rev,app_nil_r.
  destruct (many (rev ls) (digits b)) as [ws ds] eqn:F.
  destruct (many ws zs) as [as' bs] eqn:G.
  pose proof (horizontal F G) as V. unfold Rows in V,H0. rewrite H0 in V. inverts V.
  split.
  - cbn [app]. eapply (zone_ok ds); [exact J|]. now rewrite rev_append_rev,app_nil_r,rev_involutive.
  - cbn [near]. intro L. subst ds.
    assert (A:forall l u t, many l u = (t,[]) -> u = []).
    { clear. induction l; intros u0 t H1.
      - inverts H1. reflexivity.
      - cbn [many] in H1. destruct (sweep a u0) as [c ys] eqn:U.
        destruct (many l ys) as [t' ds] eqn:T. inverts H1.
        apply IHl in T. subst ys.
        destruct u0; [reflexivity|]. cbn [sweep] in U. destruct (sweep _ _); discriminate. }
    apply A in F. discriminate.
Qed.
Lemma empty_ok p : Zone (plain p) [] p.
Proof. exact (zone_ok [] [] [] p [] [] [] nilF eq_refl). Qed.
Lemma pass_empty ls : many ls [] = (ls,[]).
Proof. induction ls; cbn [many sweep]; [|rewrite IHls]; reflexivity. Qed.

Definition popzone z : Sym * list Sym * zone :=
  match expose z with
  | ZN (b::bs) ls fs p => (bitSym (negb b), [1;1;1]%sym, ZN bs ls fs p)
  | ZN [] ls _ p => (bitSym (parity p (rev_append ls [])),[],empty)
  end.
Lemma popzone_ok z s : Left z [] s ->
  let '(x,l,z') := popzone z in exists t, s = x>>t /\ Left z' l t.
Proof.
  intros [bs [p [H ->]]]. unfold popzone.
  destruct (expose_ok _ _ _ H) as [V R].
  destruct (expose z) as [[|b xs] ls fs a]; inversion V as [cs ?? ? u v ts P Q]; subst.
  - cbn [near far] in R. specialize (R eq_refl). subst fs.
    inversion P; subst. unfold Rows in Q. rewrite pass_empty in Q. inverts Q.
    rewrite rev_append_rev,app_nil_r.
    exists 0inf. split.
    + rewrite app_nil_r. change (pre (parity a (rev ls)) = bitSym (parity a (rev ls)) >> 0inf). destruct (parity a (rev ls));
        [reflexivity|apply const_unfold].
    + exists (@nil bool),false. split; [apply empty_ok|reflexivity].
  - exists ([1;1;1]%sym *> show (xs++v) (parity a ts)). split; [reflexivity|].
    exists (xs++v),(parity a ts). split; [econstructor;eauto|reflexivity].
Qed.

Definition tm : TM := Eval compute in (TM_from_str "1RB0LE_1RC1RB_1RD0RA_0RE---_1LF1LA_1LA1LF").
Notation "c -->* c'" := (c -[ tm ]->* c') (at level 40).

(* The active end of each side of the tape stays unpacked. *)
Definition pushL (x:Sym) z (l:list Sym) :=
  match l with
  | [1;1;1]%sym => (insert (match x with 0%sym => true | 1%sym => false end) z,[])
  | _ => (z,x::l)
  end.
Definition popL z (l:list Sym) :=
  match l with
  | [] => popzone z
  | x::xs => (x,xs,z)
  end.
Lemma pushL_ok x z l s : Left z l s ->
  let '(w,m) := pushL x z l in Left w m (x>>s).
Proof.
  intros [bs [p [H ->]]].
  destruct l as [|[] [|[] [|[] [|y l]]]]; try solve [exists bs,p; split; auto].
  destruct x; [exists (true::bs),p|exists (false::bs),p]; split; try reflexivity;
    now apply insert_ok.
Qed.
Lemma popL_ok z l s : Left z l s ->
  let '(x,m,w) := popL z l in exists t, s = x>>t /\ Left w m t.
Proof.
  destruct l as [|x l]; [apply popzone_ok|].
  intros [bs [p [H ->]]]. exists (l *> show bs p). split; [reflexivity|].
  exists bs,p. auto.
Qed.

Record frozen := Ice { raw : list Sym; slack : nat; packed : list int }.
Definition bit (s:Sym) := match s with 0%sym => false | 1%sym => true end.
Definition unpack x := map bitSym (stream x).
Definition right (r:frozen) := raw r *> flat_map unpack (packed r) *> 0inf.
Definition pushR (x:Sym) (r:frozen) :=
  match slack r with
  | O =>
    let tail := skipn 32 (raw r) in
    if Nat.eqb (List.length tail) 32 then
      Ice (x::firstn 32 (raw r)) 31 (Word.pack (map bit tail)::packed r)
    else Ice (x::raw r) 31 (packed r)
  | S n => Ice (x::raw r) n (packed r)
  end.
Definition popR (r:frozen) :=
  match raw r,packed r with
  | x::l,_ => (x,Ice l (S (slack r)) (packed r))
  | [],w::ws => match unpack w with
                | x::l => (x,Ice l 33 ws)
                | [] => (0%sym,r) end
  | [],[] => (0%sym,r)
  end.
Lemma unpack_pack l : List.length l = 32 -> unpack (Word.pack (map bit l)) = l.
Proof.
  intro H. unfold unpack. rewrite stream_pack by now rewrite length_map.
  clear H. induction l as [|[] l]; [reflexivity| |]; cbn [map bit bitSym]; f_equal; assumption.
Qed.
Lemma pushR_ok x r : right (pushR x r) = x >> right r.
Proof.
  destruct r as [l [|n] ws]; [|reflexivity].
  unfold pushR,right. cbn [raw slack packed].
  destruct (Nat.eqb_spec (List.length (skipn 32 l)) 32); [|reflexivity].
  cbn [raw packed flat_map]. rewrite unpack_pack,Str_app_assoc by assumption.
  replace (l *> flat_map unpack ws *> 0inf) with
    ((firstn 32 l++skipn 32 l) *> flat_map unpack ws *> 0inf)
    by now rewrite firstn_skipn.
  rewrite Str_app_assoc; reflexivity.
Qed.
Lemma popR_ok r : let '(x,t) := popR r in right r = x >> right t.
Proof.
  destruct r as [[|a l] n [|b ws]]; try reflexivity; apply const_unfold.
Qed.

(* Each letter is viewed from the head, so true denotes 1110 in the
   ordinary left-to-right display, i.e. 0111 in the left stack. *)
Definition phase a := if a : bool then E else F.
Definition swept (a:bool) := if a then [0;1;0;1]%sym else [1;1;1;1]%sym.
Lemma bounce xs p r a b ys : sweep a xs = (b,ys) ->
  show xs p <{{phase a}} r -->* [1;1]%sym *> show ys (xorb p b) {{B}}> r.
Proof.
  gen a b ys r. induction xs as [|x xs IH]; intros a b ys r H.
  - inverts H. destruct p,b; unfold show,pre,phase; es.
  - cbn [sweep] in H. destruct (sweep (xorb a x) xs) as [c us] eqn:G.
    inverts H.
    eapply evstep_trans; [|eapply evstep_trans; [apply (IH _ _ _ (swept (xorb a x) *> r) G)|]].
    + unfold show. cbn [flat_map]. rewrite Str_app_assoc. fold (show xs p).
      destruct (show xs p),a,x; unfold phase,swept,letter,bitSym; es.
    + unfold show. cbn [flat_map]. rewrite Str_app_assoc.
      destruct (xorb a x); unfold swept,letter,bitSym; es.
Qed.

Inductive machine := Go (q:Q) (d:dir) (z:zone) (l:list Sym) (r:frozen) | Stopped.
Definition live q d s t := c0 -->* match d with
  | L => s <{{q}} t | R => s {{q}}> t end.
Definition Ok m :=
  match m with
  | Go q d z l r => exists s, Left z l s /\ live q d s (right r)
  | Stopped => halts tm c0
  end.
Definition transition q x z l r :=
  match tm (q,x) with
  | None => Stopped
  | Some (y,L,q') => Go q' L z l (pushR y r)
  | Some (y,R,q') => let '(w,m) := pushL y z l in Go q' R w m r
  end.
Lemma transition_ok q x z l r s : Left z l s -> c0 -->* (q,(s,x,right r)) ->
  Ok (transition q x z l r).
Proof.
  intros P H. unfold transition. destruct (tm (q,x)) as [[[y []] q']|] eqn:E.
  - exists s. split; [exact P|]. unfold live. rewrite pushR_ok.
    eapply evstep_trans; [exact H|]. apply evstep_one,step_left,E.
  - pose proof (pushL_ok y _ _ _ P) as V. destruct (pushL y z l) as [w m].
    exists (y>>s). split; [exact V|]. unfold live.
    eapply evstep_trans; [exact H|]. apply evstep_one,step_right,E.
  - eapply halts_evstep; [|exact H]. apply halted_halts,E.
Qed.
Definition fromL q z l r :=
  let '(x,m,w) := popL z l in transition q x w m r.
Lemma fromL_ok q z l r : Ok (Go q L z l r) -> Ok (fromL q z l r).
Proof.
  intros [s [V H]]. pose proof (popL_ok _ _ _ V) as U.
  unfold fromL. destruct (popL z l) as [[x m] w].
  destruct U as [t [-> P]]. eapply transition_ok; [exact P|exact H].
Qed.
Definition bulk a z r := Go B R (advance a z) [1;1]%sym r.
Lemma bulk_ok a z r : Ok (Go (phase a) L z [] r) -> Ok (bulk a z r).
Proof.
  intros [s [[xs [p [P ->]]] H]]. destruct (sweep a xs) as [b ys] eqn:E.
  exists ([1;1]%sym *> show ys (xorb p b)). split.
  - exists ys,(xorb p b). split; [eapply advance_ok;eauto|reflexivity].
  - unfold live. eapply evstep_trans; [exact H|]. apply bounce,E.
Qed.
Definition next q d z l r :=
  match d with
  | R => let '(x,t) := popR r in transition q x z l t
  | L => match l,q with
         | [],E => bulk true z r
         | [],F => bulk false z r
         | _,_ => fromL q z l r
         end
  end.
Lemma next_ok q d z l r : Ok (Go q d z l r) -> Ok (next q d z l r).
Proof.
  destruct d.
  - destruct l,q; try apply fromL_ok; [apply (bulk_ok true)|apply (bulk_ok false)].
  - intros [s [P H]]. pose proof (popR_ok r) as G. cbn [next].
    destruct (popR r) as [x t]. rewrite G in H. eapply transition_ok; [exact P|exact H].
Qed.
Fixpoint batch (fuel:nat) m : machine + unit :=
  match m with
  | Stopped => inr tt
  | Go q d z l r =>
    match fuel with
    | O => inl m
    | S f => batch f (next q d z l r)
    end
  end.
Definition initial := Go A R empty [] (Ice [] 64 []).
Definition run k n := Eqb.N_iter_until (batch k) (inl initial) n.
Definition check k n := match run k n with inl _ => false | inr _ => true end.
Lemma batch_ok k m : Ok m ->
  match batch k m with inl t => Ok t | inr _ => halts tm c0 end.
Proof.
  gen m. induction k; intros [q d z l r|] H; try exact H.
  apply IHk,next_ok,H.
Qed.
Theorem check_spec k n : check k n = true -> halts tm c0.
Proof.
  assert (P : Ok initial).
  { exists 0inf. split.
    - exists (@nil bool),false. split; [apply empty_ok|reflexivity].
    - apply evstep_refl. }
  pose proof (Eqb.N_iter_until_spec (f:=batch k) (x:=inl initial) (T:=n)
      Ok (fun _ => halts tm c0) (batch_ok k) P) as H.
  unfold check,run. destruct (Eqb.N_iter_until _ _ n); [discriminate|exact (fun _ => H)].
Qed.

(* A unit of fuel is a single transition, except when both sweeps of
   the entire encoded zone are executed together by [bulk]. No count
   of original TM transitions is asserted. *)
Lemma halt : halts tm c0.
Proof.
  apply (check_spec 4096 1600000%N).
  native_cast_no_check (eq_refl true).
Qed.
Print Assumptions halt.
