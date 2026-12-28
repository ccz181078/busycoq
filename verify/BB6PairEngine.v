(* BB6 #81504 and #92364. Adapted from BGGBacioiuC's suffix-return
   argument and checked first-exit table in BusyCoq PR #167. A single
   mixed-width block machine handles the blank start and the cycle.
   The symmetry and initial climb were found in busy-beaver-explorer #327. *)
From BusyCoq Require Import Individual62.
From Coq Require Import String Ascii List Lia PeanoNat PrimInt63.
From Coq Require Uint63 PArray.
Import PArray.PArrayNotations ListNotations.
Notation array := PArray.array.
Close Scope sym.
Local Open Scope nat_scope.
Local Open Scope array_scope.

Module Visits.
Definition tm := Eval compute in
 (TM_from_str "1RB1RA_0LC0RF_1LD1LC_1RE1LB_---0RA_1RF0RD").
Definition other := Eval compute in
 (TM_from_str "1RB1RA_1LC1RE_---0LD_1LE1LD_0RA0LF_1LF0LB").

Definition rename q := match q with
 | A => C | B => D | C => E | D => A | E => B | F => F end.
Lemma mirror : Perm (flip other) tm rename.
Proof.
 split; intros [] []; cbn; intros; match goal with H : _ = _ |- _ =>
   try discriminate H; inversion H; reflexivity end.
Qed.

Ltac raw count :=
  let k := eval compute in (Nat.pred count) in
  apply multistep_progress with (n:=k);
  apply multistep_c_spec; reflexivity.
Ltac call n h :=
  eapply progress_trans; [ | eapply progress_trans; [exact h | ] ];
  [raw n | ].

Fixpoint ones (n:nat) : side :=
  match n with 0 => 0inf%sym | S k => S1 >> ones k end.
Lemma climb n : forall l, l {{A}}> ones n -[tm]->+ l <{{C}} ones (S n).
Proof.
 induction n as [|n IH]; intro l.
 - apply multistep_progress with (n:=2); apply multistep_c_spec; solve_const0_eq.
 - call 1 (IH (S1 >> l)). raw 1.
Qed.
Definition visit (x:side) n := x <{{C}} ones n.
Definition syms := list sym.
Fixpoint join (xs:syms) (u:side) :=
 match xs with [] => u | a::w => a >> join w u end.
Definition at_cut (d:dir) (q:state) (l r:side) :=
 match d with L => l <{{q}} r | R => l {{q}}> r end.
Definition finish d q w l r :=
 match d with L => at_cut L q l (join w r)
            | R => at_cut R q (join w l) r end.

Inductive result := Exit (d:dir) (q:state) (w:syms) | Fail.
Fixpoint cross fuel d (q:state) (xs ys:syms) :=
 match fuel with
 | 0 => Fail
 | S f =>
   match d with
   | L => match xs with
      | [] => Exit L q ys
      | x::u => match tm (q,x) with
        | None => Fail
        | Some (a,L,p) => cross f L p u (a::ys)
        | Some (a,R,p) => cross f R p (a::u) ys
        end end
   | R => match ys with
      | [] => Exit R q xs
      | y::v => match tm (q,y) with
        | None => Fail
        | Some (a,L,p) => cross f L p xs (a::v)
        | Some (a,R,p) => cross f R p (a::xs) v
        end end
   end end.
Lemma cross_ok f l r e p w :
 forall d q xs ys, cross f d q xs ys = Exit e p w ->
 at_cut d q (join xs l) (join ys r) -[tm]->* finish e p w l r.
Proof.
 induction f as [|f IH]; [intros; discriminate|].
 intros [] q xs ys.
 - destruct xs as [|x u].
   + cbn [cross]; intro H; inversion H; subst. apply evstep_refl.
   + cbn [cross]. destruct (tm (q,x)) as [[[a []] s]|] eqn:H; try discriminate;
     intro T; (eapply evstep_trans; [apply evstep_one | eapply IH; exact T]).
     * cbn [at_cut join hd tl]. apply step_left. exact H.
     * cbn [at_cut join hd tl]. apply step_right. exact H.
 - destruct ys as [|y v].
   + cbn [cross]; intro H; inversion H; subst. apply evstep_refl.
   + cbn [cross]. destruct (tm (q,y)) as [[[a []] s]|] eqn:H; try discriminate;
     intro T; (eapply evstep_trans; [apply evstep_one | eapply IH; exact T]).
     * cbn [at_cut join hd tl]. apply step_left. exact H.
     * cbn [at_cut join hd tl]. apply step_right. exact H.
Qed.

Definition width := 13.
Definition limit := 4096.
Fixpoint encode (xs:syms) : int := match xs with
 | [] => 0%uint63
 | b::w => Uint63.add (match b with S0 => 0%uint63 | S1 => 1%uint63 end)
                      (Uint63.lsl (encode w) 1%uint63)
 end.
Fixpoint decode (n:nat) (a:int) : syms := match n with
 | 0 => []
 | S k => (if Uint63.is_even a then S0 else S1) :: decode k (Uint63.lsr a 1%uint63)
 end.
Definition full (a:int) := Uint63.eqb a 8191%uint63.
Definition bits (a:int) :=
 if full a then repeat S1 width else
 if Uint63.eqb a 8193%uint63 then [S1] else
 if Uint63.eqb a 8192%uint63 then [S0] else decode width a.
Fixpoint pad (k:nat) (xs:syms) : syms :=
 match k with
 | 0 => []
 | S j => match xs with [] => repeat S0 (S j) | b::u => b :: pad j u end
 end.
Lemma pad_length k xs : List.length (pad k xs) = k.
Proof.
 revert xs; induction k; intros [|x xs]; cbn; auto using repeat_length.
Qed.

(* Only the index is live during the long computation. *)

Set Primitive Projections.
Record block := Block {
 index:int;
 bounded : index = 8192%uint63 \/ index = 8193%uint63 \/
   exists w, List.length w = width /\ index = encode w
}.
Definition bit s := match s with
 | S0 => Block 8192%uint63 (or_introl eq_refl)
 | S1 => Block 8193%uint63 (or_intror (or_introl eq_refl)) end.
Definition big (w:syms) := Block (encode (pad width w))
 (or_intror (or_intror (ex_intro _ _ (conj (pad_length _ _) eq_refl)))).
Definition make_block (w:syms) := match w with [x] => bit x | _ => big w end.
Definition white := big (repeat S1 width).
Fixpoint words n : list syms := match n with
 | 0 => [[]]
 | S k => let ws := words k in
            map (cons S0) ws ++ map (cons S1) ws
 end.
Lemma words_all w : In w (words (List.length w)).
Proof.
 induction w as [|[] w IH]; [cbn;auto| |];
 cbn; apply in_or_app; [left | right]; apply in_map; assumption.
Qed.

Definition pos (d:dir) (q:state) a :=
 let b := match d,q with
 | L,A => 0%uint63 | L,B => 8194%uint63 | L,C => 16388%uint63
 | L,D => 24582%uint63 | L,E => 32776%uint63 | L,F => 40970%uint63
 | R,A => 49164%uint63 | R,B => 57358%uint63 | R,C => 65552%uint63
 | R,D => 73746%uint63 | R,E => 81940%uint63 | R,F => 90134%uint63 end in
 Uint63.add b a.
Inductive jump := ToL (q:state) (b:block) | ToR (q:state) (b:block) | Reject.
Definition slow d q a := match d with
 | L => cross limit L q (bits a) []
 | R => cross limit R q [] (bits a) end.
Definition to_jump res := match res with
 | Fail => Reject
 | Exit L q w => ToL q (make_block w)
 | Exit R q w => ToR q (make_block w) end.

Definition codes := 8192%uint63 :: 8193%uint63 :: map encode (words width).
Definition fill (t:array jump) (dq:dir * state) :=
 let '(d,q) := dq in
 fold_left (fun t a => t.[pos d q a <- to_jump (slow d q a)]) codes t.
Definition headings := [(L,A);(L,B);(L,C);(L,D);(L,E);(L,F);
                         (R,A);(R,B);(R,C);(R,D);(R,E);(R,F)].
Definition table := fold_left fill headings (PArray.make 98328%uint63 Reject).

Definition result_eq (u v:result) : {u=v}+{u<>v}.
Proof. decide equality; repeat decide equality. Defined.
Definition check (t:array jump) d q a :=
 let eq res := if result_eq (slow d q a) res then true else false in
 match t.[pos d q a] with
 | Reject => true
 | ToL p b => eq (Exit L p (bits (index b)))
 | ToR p b => eq (Exit R p (bits (index b)))
 end.
Definition audit t := forallb (fun dq =>
 forallb (check t (fst dq) (snd dq)) codes) headings.
Lemma checked t : audit t = true ->
 forall d q b, check t d q (index b) = true.
Proof.
 unfold audit. rewrite forallb_forall.
 intros H d q b. specialize (H (d,q) (ltac:(destruct d,q; cbn; auto 15))).
 rewrite forallb_forall in H. apply H. unfold codes.
 destruct (bounded b) as [E|[E|[w [E J]]]]; [now left|right; now left|].
 right. right. rewrite J. apply in_map. rewrite <- E. apply words_all.
Qed.

(* Both stacks use the bit nearest the head first. A missing left
   block is unknown, and a missing right block exposes the reserve. *)
Inductive answer := Ok (w:list block) (n:nat) | Error.
Fixpoint tidy (w:list block) (n:nat) : answer :=
 match w with
 | [] => Error
 | b::u => if full (index b) then tidy u (width+n) else
    if Uint63.eqb (index b) 8193%uint63 then tidy u (S n) else Ok w n
 end.
Fixpoint travel (t:array jump) (f:nat) (d:dir) (q:state)
                (l r:list block) (n:nat) : answer :=
 match f with
 | O => Error
 | S k =>
   match d with
   | L =>
     match l with
     | [] => Error
     | b::u =>
       match t.[pos L q (index b)] with
       | Reject => Error
       | ToL p a => travel t k L p u (a::r) n
       | ToR p a => travel t k R p (a::u) r n
       end
     end
   | R =>
     match r with
     | [] => match q with
        | A => tidy l (S n)
        | _ => if Nat.leb width n then travel t k R q l [white] (n-width)
               else match n with O => Error | S i => travel t k R q l [bit S1] i end
        end
     | b::v =>
       match t.[pos R q (index b)] with
       | Reject => Error
       | ToL p a => travel t k L p l (a::v) n
       | ToR p a => travel t k R p (a::l) v n
       end
     end
   end
 end.
Definition journey := 64*1024.
Definition advance t w n := travel t journey L C w [] n.

Fixpoint pile (w:list block) t := match w with
 | [] => t
 | a::u => join (bits (index a)) (pile u t)
 end.
Definition home w n t k := visit (pile w t) (n+k).

Lemma slow_ok d q a e p w (x y:side) :
 slow d q a = Exit e p w ->
 let l := match d with L => join (bits a) x | R => x end in
 let r := match d with R => join (bits a) y | L => y end in
 at_cut d q l r -[tm]->* finish e p w x y.
Proof. unfold slow; destruct d.
 - exact (cross_ok limit x y e p w L q (bits a) []).
 - exact (cross_ok limit x y e p w R q [] (bits a)). Qed.

Local Opaque limit slow result_eq.
Lemma tile_ok t (good:audit t = true) d q a (x y:side) :
 let l := match d with L => join (bits (index a)) x | R => x end in
 let r := match d with R => join (bits (index a)) y | L => y end in
 match t.[pos d q (index a)] with
 | Reject => True
 | ToL p b => at_cut d q l r -[tm]->* finish L p (bits (index b)) x y
 | ToR p b => at_cut d q l r -[tm]->* finish R p (bits (index b)) x y
 end.
Proof.
 pose proof (checked t good d q a) as H. unfold check in H.
 destruct t.[pos d q (index a)] as [p b|p b|]; [ | | exact I];
 destruct (result_eq _ _) as [E | ]; try discriminate;
 exact (slow_ok _ _ _ _ _ _ x y E).
Qed.

Lemma join_ones j n : join (repeat S1 j) (ones n) = ones (j+n).
Proof. induction j; cbn; congruence. Qed.
Lemma move_ones j x n :
 visit (join (repeat S1 j) x) n -[tm]->* visit x (j+n).
Proof.
 revert n. induction j as [|j IH]; intro n.
 - apply evstep_refl.
 - replace (S j + n) with (j + S n) by lia.
   eapply evstep_trans; [ | apply IH].
   apply evstep_one; apply step_c_spec; reflexivity.
Qed.
Lemma tidy_ok w n u m t k : tidy w n = Ok u m ->
 home w n t k -[tm]->* home u m t k.
Proof.
 revert n. induction w as [|b w IH]; [intros; discriminate | ].
 intro n; cbn [tidy]. destruct (full (index b)) eqn:H; intro J.
 - eapply evstep_trans; [ | exact (IH _ J)].
   unfold home. cbn [pile]. unfold bits at 1. rewrite H.
   rewrite <- Nat.add_assoc. apply move_ones.
 - destruct (Uint63.eqb (index b) 8193%uint63) eqn:E.
   + eapply evstep_trans; [ | exact (IH _ J)].
     unfold home. cbn [pile]. unfold bits at 1. rewrite H,E.
     apply evstep_one; apply step_c_spec; reflexivity.
   + inversion J; subst; apply evstep_refl.
Qed.
Definition current d q l r n t k :=
 at_cut d q (pile l t) (pile r (ones (n+k))).
Lemma unpack n k : width <= n ->
 ones (n+k) = pile [white] (ones (n-width+k)).
Proof.
 intro H. change (ones (n+k) = join (repeat S1 width) (ones (n-width+k))).
 rewrite join_ones. f_equal. lia.
Qed.

Local Opaque width bits index journey.
Lemma travel_ok t (good:audit t = true) fuel u m ext b :
 forall d q l r n, travel t fuel d q l r n = Ok u m ->
 current d q l r n ext b -[tm]->+ home u m ext b.
Proof.
 induction fuel as [|k IH]; [intros; discriminate|].
 intros [] q l r n.
 - destruct l as [|a l]; [discriminate|].
   pose proof (tile_ok t good L q a (pile l ext) (pile r (ones (n+b)))) as P.
   cbn [travel]. destruct t.[pos L q (index a)] as [p h|p h|];
     [ | |discriminate]; intro H;
     (eapply evstep_progress_trans; [exact P | exact (IH _ _ _ _ _ H)]).
 - destruct r as [|a r].
   + cbn [travel]. destruct q.
     { intro H. eapply progress_evstep_trans;
       [apply climb | exact (tidy_ok _ _ _ _ ext b H)]. }
     all: destruct (width <=? n) eqn:N;
       [intro H; apply Nat.leb_le in N; specialize (IH _ _ _ _ _ H);
        unfold current in IH; rewrite <- (unpack _ _ N) in IH; exact IH
       |destruct n; [discriminate|intro H; exact (IH _ _ _ _ _ H)]].
   + pose proof (tile_ok t good R q a (pile l ext) (pile r (ones (n+b)))) as P.
     cbn [travel]. destruct t.[pos R q (index a)] as [p h|p h|];
       [ | |discriminate]; intro H;
       (eapply evstep_progress_trans; [exact P | exact (IH _ _ _ _ _ H)]).
Qed.

Definition region w n c := exists t k, c = home w n t k.
Definition sound (fn:list block -> nat -> answer) :=
 forall w n u m, fn w n = Ok u m ->
 forall c, region w n c -> exists d, region u m d /\ c -[tm]->+ d.

Lemma advance_ok t : audit t = true -> sound (advance t).
Proof.
 intros good w n u m H c (ext&k&->). exists (home u m ext k).
 split; [now exists ext,k | exact (travel_ok t good journey u m ext k L C w [] n H)].
Qed.

(* Iterate f k times, then finish with g. *)
Fixpoint run f g (k:nat) (w:list block) (n:nat) :=
 match k with
 | O => g w n
 | S i => match f w n with Ok v p => run f g i v p | Error => Error end
 end.
Lemma run_ok f g k : sound f -> sound g -> sound (run f g k).
Proof.
 intros a b. induction k; [exact b|].
 intros w n u m H c R. cbn [run] in H.
 destruct (f w n) as [v j|] eqn:E; [|discriminate].
 destruct (a _ _ _ _ E c R) as (d&U&P).
 destruct (IHk _ _ _ _ H d U) as (e&V&Q).
 exists e. split; [exact V|eapply progress_trans; eassumption].
Qed.

Definition keep := 320.
Definition credit := 512.
Definition trim (f:list block -> nat -> answer) w n :=
 match f w n with
 | Ok v j => Ok (firstn keep v) (Nat.min credit j) | Error => Error end.
Local Opaque keep credit.
Lemma trim_ok f : sound f -> sound (trim f).
Proof.
 intros a w n u m H c R. unfold trim in H.
 destruct (f w n) as [v j|] eqn:E; [|discriminate].
 injection H as <- <-. destruct (a _ _ _ _ E c R) as (d&(t&k&->)&P).
 eexists. split; [|exact P]. unfold region,home.
 assert (J : forall i l, exists x, pile l t = pile (firstn i l) x).
 { induction i as [|i IH]; intros [|b l]; cbn [firstn pile]; try (eexists; reflexivity).
   destruct (IH l) as [x T]. exists x. now rewrite T. }
 destruct (J keep v) as [x T]. exists x,(j - Nat.min credit j + k).
 rewrite T. f_equal; [try reflexivity]; lia.
Qed.

Definition play t := run (advance t) (advance t).
Definition chunk t := trim (play t (16*1024-1)).
Definition replay t k j := run (chunk t) (play t j) k.
Lemma replay_ok t k j (good:audit t = true) : sound (replay t k j).
Proof. apply run_ok; [apply trim_ok |]; apply run_ok; exact (advance_ok t good). Qed.

Local Transparent limit bits index result_eq slow width journey keep credit.
Lemma audited : audit table = true.
Proof. vm_compute. reflexivity. Qed.

Definition initial := big [S0;S1;S0] :: repeat (big []) 320.
Fixpoint flatten w := match w with
 | [] => [] | b::v => bits (index b) ++ flatten v end.
Fixpoint strip (w:syms) := match w with S1::v => strip v | _ => w end.
Fixpoint chars (s:string) : syms := match s with
 | EmptyString => []
 | String c rest => (if Ascii.eqb c "1"%char then S1 else S0) :: chars rest end.
Definition key := chars "01010101001101110101010111010011101001011010111101110100111101010101100101101101001110101010110101010011011111101001110100".
Definition sym_dec (x y:sym) : {x=y}+{x<>y}.
Proof. decide equality. Defined.
Definition reached r := match r with
 | Ok w (S _) => if list_eq_dec sym_dec (firstn (List.length key) (strip (flatten w))) key
                 then true else false
 | _ => false end.
Lemma closed : reached (play table 49 (map bit key) 1) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma join_app w v t : join (w++v) t = join w (join v t).
Proof. induction w; cbn; congruence. Qed.
Lemma flat w t : join (flatten w) t = pile w t.
Proof. induction w; cbn [flatten pile]; [reflexivity|now rewrite join_app, IHw]. Qed.
Lemma cells w t : pile (map bit w) t = join w t.
Proof. induction w as [|[] w IH]; [reflexivity| |]; cbn [map pile]; now rewrite IH. Qed.
Lemma strip_ok w t : forall n, exists k,
 visit (join w t) n -[tm]->* visit (join (strip w) t) (n+k).
Proof.
 induction w as [|[] w IH]; intro n; try (exists 0; rewrite Nat.add_0_r; apply evstep_refl).
 destruct (IH (S n)) as [k P]. exists (S k).
 replace (n+S k) with (S n+k) by lia.
 eapply evstep_trans; [|exact P]. apply evstep_one; apply step_c_spec; reflexivity.
Qed.

Definition inside := region (map bit key) 1.
Local Opaque key table.
Lemma into w m c : reached (Ok w m) = true -> region w m c ->
 exists d, inside d /\ c -[tm]->* d.
Proof.
 destruct m as [|m]; [discriminate|]. cbn [reached].
 destruct (list_eq_dec _ _ _) as [eq|]; [|discriminate].
 intros _ (t&k&->). unfold home. rewrite <- flat.
 destruct (strip_ok (flatten w) t (S m+k)) as [j P].
 eexists. split; [|exact P].
 exists (join (skipn (List.length key) (strip (flatten w))) t),(m+k+j).
 unfold home. rewrite cells.
 rewrite <- (firstn_skipn (List.length key) (strip (flatten w))) at 1.
 rewrite join_app,eq. reflexivity.
Qed.

Lemma lifts f w n (a:sound f) : reached (f w n) = true ->
 forall c, region w n c -> exists d, inside d /\ c -[tm]->+ d.
Proof.
 destruct (f w n) as [x i|] eqn:E; [|discriminate].
 intros H c R. destruct (a _ _ _ _ E c R) as (d&V&P).
 destruct (into x i d H V) as (e&T&Q).
 exists e. split; [exact T|eapply progress_evstep_trans; eassumption].
Qed.
Lemma play_ok t k (good:audit t = true) : sound (play t k).
Proof. apply run_ok; exact (advance_ok _ good). Qed.
Theorem forever c : inside c -> ~ halts tm c.
Proof.
 apply progress_nonhalt with (P:=inside).
 exact (lifts (play table 49) (map bit key) 1 (play_ok table 49 audited) closed).
Qed.

Lemma pile_blank k : pile (repeat (big []) k) 0inf%sym = 0inf%sym.
Proof.
 induction k; [reflexivity|].
 cbn [repeat pile]. rewrite IHk. solve_const0_eq.
Qed.

Definition first n := visit (S0 >> S1 >> S0 >> 0inf%sym) n.
Lemma seedA : c0 -[tm]->* first 2.
Proof. apply progress_evstep, multistep_progress with (n:=10), multistep_c_spec. solve_const0_eq. Qed.
Lemma seedC : (C;; tape0) -[tm]->* first 1.
Proof. apply progress_evstep, multistep_progress with (n:=5), multistep_c_spec. solve_const0_eq. Qed.
Lemma setup n : region initial 1 (first (S n)).
Proof.
 exists 0inf%sym,n. unfold initial,home. cbn [pile]. rewrite pile_blank.
 solve_const0_eq.
Qed.

(* Each checkpoint needs only a prefix: crossing the unknown tail would
   produce Error. The initial visit can leave two extra leading ones. *)
Definition accepts (boot:bool) v r := match r with
 | Ok w n => if Nat.leb credit n then
     let x := if boot then strip (flatten w) else flatten w in
     let y := flatten v in
     if list_eq_dec sym_dec (firstn (List.length y) x) y then true else false
   else false
 | Error => false
 end.

(* play t j performs j+1 visits. First reach visit 1000, then the
   successive multiples of 350000000. All segments share the same table. *)
Definition batches := 21*1024-142.
Definition section j := replay table batches j.
Definition codes13 := map (fun a => big (decode width a)).
Local Open Scope uint63_scope.
Definition w0 := codes13 [
  6058; 7660; 2418; 7641; 5310; 5451; 3926; 5467; 4950; 2711; 1485; 5461;
  8055; 3991; 6521; 3666; 4779; 2669; 7606; 4043; 6521; 7762; 3019; 5834;
  3414; 1706; 3675; 5717; 0; 0; 0; 0; 0; 0; 0; 0].
Definition w1 := codes13 [
  4095; 5717; 2811; 5989; 6075; 6826; 3050; 5421; 8058; 2770; 2422; 3285;
  7031; 5482; 5305; 4842; 6826; 2474; 6955; 5989; 1707; 2427; 1517; 7341;
  5458; 2809; 3941; 4053; 3673; 7125; 2730; 2425; 1753; 3787; 2729; 6518;
  5422; 7578; 6102; 3050; 7573; 6058; 6122; 2652; 6069; 7508; 2986; 1482;
  5493; 3926; 5803; 2666].
Definition w2 := codes13 [
  4095; 7125; 5725; 3375; 8037; 1509; 2725; 2927; 5491; 6486; 5797; 3562;
  5547; 3942; 6007; 3562; 1365; 2427; 5723; 5482; 3285; 6839; 3414; 7350;
  3666; 8121; 6058; 7093; 5309; 2750; 2927; 7641; 2725; 6059; 3925; 5871;
  4758; 4861; 8087; 6058; 5803; 4758; 3549; 5931; 1324; 5723; 6836; 4859].
Definition w3 := codes13 [
  8021; 2725; 3439; 3679; 5717; 5563; 3250; 5803; 5498; 5854; 6878; 6514;
  1334; 5783; 3038; 2730; 2710; 5565; 5783; 4950; 3045; 3413; 6829; 2666;
  5877; 7573; 5797; 2427; 7861; 3925; 4843; 3546; 7917; 5970; 7924; 6994;
  5451; 5429; 7574; 1707; 3925; 4779; 8157; 5490; 3926; 8055; 5477; 5470;
  3285; 5423; 6485; 7574].
Definition w4 := codes13 [
  4095; 5305; 8026; 4837; 3003; 6837; 3067; 3374; 5501; 6526; 2802; 5989;
  1367; 1531; 6573; 2642; 6006; 6069; 2900; 3439; 3767; 2729; 5305; 3414;
  5877; 5877; 3374; 4779; 7851; 2891; 6059; 2428; 2965; 7338; 6866; 2789;
  6477; 5618; 6138; 7658; 7845; 1522; 7355; 6958; 6826; 3052; 5806; 3412;
  6829; 5482; 2773; 3033; 6133; 6954; 4829; 5451; 7334; 2898; 2741; 6830;
  6831; 3291; 2773; 4825; 8021; 5842; 5482; 3673].
Definition w5 := codes13 [
  4863; 6987; 5714; 7883; 6510; 5797; 6828; 1516; 2421; 5929; 7508; 5458;
  7514; 3549; 2419; 5419; 2938; 2901; 3261; 5471; 2741; 3243; 3679; 3285;
  3545; 7641; 4010; 7125; 6485; 5846; 6748; 6522; 5942; 4788; 3037; 3050;
  3786; 3255; 3419; 5941; 6484; 5870; 6837; 3252; 2735; 2806; 3069; 6830;
  5605; 6522; 3549; 5723; 5482; 7775; 4818; 7645; 6126; 1492; 3669; 5717;
  3669; 6825; 5934; 5466].
Definition w6 := codes13 [
  3755; 5465; 6007; 4949; 7642; 7510; 6058; 3291; 2777; 5453; 2726; 3285;
  3375; 2469; 4087; 3029; 5558; 6486; 6058; 3755; 5305; 5834; 6965; 5853;
  4838; 3546; 2745; 7641; 1718; 5581; 1370; 5499; 6502; 5541; 3820; 8027;
  2711; 5989; 7909; 2474; 2653; 5422; 7578; 7574; 5546; 3814; 5527; 7882;
  7575; 2654; 6005; 5482].
Definition w7 := codes13 [
  3071; 7573; 3822; 5835; 2750; 6511; 3749; 2773; 8107; 4811; 5309; 2652;
  5307; 6828; 2901; 1485; 6061; 5596; 6010; 7851; 1518; 5717; 4853; 4054;
  5481; 6105; 2666; 5814; 3436; 3767; 7593; 5541; 7641; 3766; 6953; 7645;
  3925; 5879; 6508; 5614; 6042; 5308; 5482; 7772].
Definition w8 := codes13 [
  6831; 6011; 3562; 1493; 7093; 1707; 2427; 2777; 7853; 6002; 6954; 3403;
  5497; 5542; 4825; 7499; 8021; 6570; 5870; 7030; 5482; 5717; 3003; 3477;
  1515; 2789; 5803; 2970; 2730; 3243; 6959; 2891; 2419; 2773; 3823; 7851;
  5854; 5466; 6042; 3690; 2971; 4842; 5462; 3033; 4842; 2474; 5305; 5422].
Definition w9 := codes13 [
  4863; 5597; 2970; 3754; 5717; 3253; 2711; 2789; 3941; 7529; 3549; 2425;
  6571; 3414; 1514; 6061; 4842; 3250; 3931; 7883; 3242; 3375; 4861; 8021;
  4850; 5718; 3263; 2777; 5933; 2924; 5465; 6831; 2732; 6134; 6748; 4941;
  5990; 3412; 3374; 1709; 6807; 2418; 1493; 5493; 2770; 2731; 5547; 5470;
  4779; 6829; 1326; 7627; 5870; 4854; 2746; 2419; 5461; 6846; 5714; 3925;
  5303; 1516; 5461; 5309; 2934; 5814; 2711; 2653; 2997; 7850; 7510; 5458;
  6058; 4842; 5853; 2790; 6117; 5468; 5717; 1509].
Definition w10 := codes13 [
  7511; 3403; 7641; 5814; 2938; 3237; 5423; 5554; 6475; 4974; 4850; 3677;
  3787; 2743; 5305; 5738; 3019; 5994; 3413; 7574; 5458; 6839; 2970; 4842;
  6826; 2748; 5305; 4810; 5853; 5786; 3482; 7125; 2891; 6067; 3796; 5481;
  2745; 5305; 5422; 7882; 6866; 7099; 7090; 7101; 5853; 4838; 6826; 5727].
Definition w11 := codes13 [
  3071; 3829; 5423; 5714; 5563; 3786; 6873; 7918; 6866; 5612; 4778; 5469;
  5929; 2964; 4842; 5306; 5802; 2938; 5622; 5498; 4950; 3926; 7125; 4829;
  5309; 1514; 7851; 5486; 6878; 7358; 5541; 6137; 6748; 6010; 2796; 2429].
Definition w12 := codes13 [
  5471; 2735; 5726; 2428; 2653; 7029; 2427; 2773; 1529; 7099; 2861; 7925;
  2898; 7774; 6066; 1492; 4023; 4777; 5579; 4810; 2891; 5471; 7125; 4939;
  4850; 7610; 1707; 3035; 5621; 5626; 1482; 4013; 7593; 2926; 2655; 6837;
  5499; 2750; 4863; 7851].
Definition w13 := codes13 [
  3925; 6039; 5588; 7882; 2654; 3479; 7125; 6075; 4788; 5423; 6010; 3803;
  3285; 6007; 4949; 2418; 2653; 3925; 8027; 2405; 3033; 4778; 5725; 3245;
  1483; 4853; 5467; 5484; 2726; 1497; 6875; 7099; 2746; 3545; 2419; 2665;
  2430; 7641; 5470; 1516; 7093; 1469; 1367; 5979; 7860; 2734; 5877; 5812;
  1324; 6075; 3796; 3255; 3787; 3787; 1367; 3067; 6006; 1483; 8021; 2898].
Definition w14 := codes13 [
  6058; 1367; 5723; 5301; 3562; 7573; 2798; 7853; 2986; 3414; 5422; 5485;
  3285; 3419; 5422; 5498; 2738; 5527; 2970; 4854; 3498; 3477; 7641; 3478;
  5547; 3926; 4779; 7133; 5783; 8114; 5451; 5310; 5422; 6102; 7892; 5458;
  2474; 6955; 7013; 8084].
Definition w15 := codes13 [
  4095; 7125; 5471; 2763; 7101; 6829; 5844; 2906; 2901; 3789; 3419; 2869;
  2734; 7774; 6058; 5527; 1370; 6139; 7980; 5477; 4070; 3369; 6837; 4020;
  3033; 5802; 7916; 5485; 5305; 7573; 4779; 5451; 4854; 2774; 4759; 4837;
  2746; 2419; 5813; 4858; 5546; 4062; 5717; 6475; 2926; 8107; 5579; 7514].
End Visits.
