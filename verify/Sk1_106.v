(** Halting of 1RB0LD_1LC1RE_1LA1RC_1RA0LC_0RF---_0LD1RB.

   Adapted from FireflySentinel, busycoq PR #160 (c7f65bba). Work on
   the mirror. The digit and head rules are checked directly by segRLs
   and sideRLs in the finite orbit checks, not by expanding a frame to
   single tape transitions. On a full pass the F return omits one W;
   the next ordinary return puts a new digit [2] at the near end.
   The word at the left end aside, every word that occurs falls after a few visits into
   one of three periodic orbits, those of [2], [9] and [5;2;2;6].  So a word, the times at which it was
   made, seen from the right and from the left, and its gap give its state at every later
   visit, and only three things can happen: a gap is used up and two words merge, the leftmost
   word turns, or a full frame leaves a new [2] at the right end.  Module Mach computes the
   next of these events; it looks for the first gap to be used up in a stack of blocks that
   carry summaries, and does not go through the visits in between.

   Near the end nine events form a round. The stack below the active digit
   delivers three pulses at offsets 0, 4, 6 modulo 12. Module Round proves
   the round once and iterates its affine update up to the next collision.
   Mach.jump checks the three pulses and the collision bounds, and keeps
   the large birth clock as 12*(2^n*q + Y) + rho with Y >= 0.
*)
From BusyCoq Require Individual62 Eqb.
From Coq Require Arith ZArith NArith Znumtheory Lia Bool PrimInt63 Uint63 Sint63.
From Coq Require Import String List.
Import ListNotations.
Module TM106.
Definition tm := Eval compute in (Individual62.TM_from_str "1LB0RD_1RC1LE_1RA1LC_1LA0RC_0LF---_0RD1LB").
(* Fill in the unchanged fields of an invariant without unfolding its atoms. *)
Ltac fields := repeat match goal with
  | H : ?P |- ?P => exact H
  | |- ?x = ?x => reflexivity
  | |- _ /\ _ => split end.

Module Word.
Import Individual62 Arith Lia BoundedConfig List.
Local Open Scope bool_scope.
Local Open Scope sym_scope.
Definition U : list Sym := [0;1;0;0].
Definition V : list Sym := [0;1;1;1;1;1].
Definition W : list Sym := [0;1;1;1;1;1;1;1;1].
Definition enc (w : list nat) := flat_map (fun a => S0 :: [S1]^^(3*a-1)) (rev w).
Definition Sig : DH0 := (C,rev U).
Definition h := [(Sig,(B,[S1]))].
Definition f := [(Sig,(F,V))].
Definition root (r:side) := 0inf <* rev U {{C}}> r.
Definition pending (r:side) := 0inf <* rev [0;0;0;0;1;0;1;0;1;0;1;0;0] {{C}}> r.

Lemma init14 : c0 -[tm]->* root ((W^^3 ++ enc [10%nat]) *> 0inf).
Proof. unfold root, W, enc. esx. Qed.
Lemma bounce r : 0inf <{{B}} 1 >> r -[tm]->* root r.
Proof. unfold root, U. cbn. es. Qed.
Lemma full r : 0inf <{{F}} V *> r -[tm]->* pending r.
Proof. unfold pending, V. cbn. es. Qed.
Lemma insert r :
  0inf <* rev [0;0;0;0;1;0;1;0;1] <{{B}} 1 >> r -[tm]->* root (V *> r).
Proof. unfold root, U, V. cbn. es. Qed.

Definition Test a b x y := segRLs_c tm a b x y 600.
Lemma Test_ok a b x y : Test a b x y = true -> segRLs tm a b x y.
Proof. apply segRLs_c_spec. Qed.
Lemma walls : segRLs tm h h W W /\ segRLs tm f f W W.
Proof. split; apply Test_ok; reflexivity. Qed.

(* Word proposal functions and seeds from FireflySentinel, PR #160.
   No correctness of the proposal functions is assumed. *)
Local Open Scope nat_scope.
Definition Dx (x : nat) : list nat := repeat 2%nat (Nat.div2 x - 1) ++ [3%nat].
Definition Dw (w : list nat) : list nat := List.concat (map Dx w).
Definition bumpL (X : list nat) (q : nat) : list nat :=
  match rev X with
  | [] => []
  | x :: rX => rev rX ++ (if PeanoNat.Nat.eqb q 1 then [x + 3] else (x + 2) :: repeat 2%nat (q - 2) ++ [3%nat])
  end.
Definition firstN (q : nat) : list nat := if PeanoNat.Nat.eqb q 1 then [3%nat] else 2%nat :: repeat 2%nat (q - 2) ++ [3%nat].
(* J head, first code 2q even, rest odd: becomes N with [4] or [3; 2^(q-2); 3], then D(rest) *)
Definition firstJ (q : nat) : list nat := if PeanoNat.Nat.eqb q 1 then [4%nat] else 3%nat :: repeat 2%nat (q - 2) ++ [3%nat].
Fixpoint split_go (rw ys : list nat) : option (list nat * nat * list nat) :=
  match rw with
  | [] => None
  | a :: rw' => if Nat.even a then Some (rev rw', a, ys) else split_go rw' (a :: ys)
  end.
Definition split_even (w : list nat) : option (list nat * nat * list nat) := split_go (rev w) [].
Definition word := list nat.

Fixpoint strip_go (keep : nat) (rw : list nat) (n : nat) : list nat * nat :=
  match rw with
  | 3 :: rw' => if Nat.leb keep (length rw') then strip_go keep rw' (S n) else (rw, n)
  | _ => (rw, n)
  end.
Definition strip (keep : nat) (w : word) : word * nat :=
  let '(rw, n) := strip_go keep (rev w) 0 in (rev rw, n).
Record Act := mkAct { a_w : word; a_take : bool; a_pass : bool; a_out : nat }.

Definition act (w : word) : Act :=
  match split_even w with
  | None => let '(w', o) := strip 0 (Dw w) in mkAct w' false true o
  | Some (X, a, Y) =>
      let q := Init.Nat.div2 a in
      match X with
      | [] => let '(w', o) := strip 0 (bumpL [3] q ++ Dw Y) in mkAct w' true false o
      | _ :: _ => let '(w', o) := strip 0 (bumpL X q ++ Dw Y) in mkAct w' false false o
      end
  end.

Inductive HAct := HStep (J : bool) (w : word) (out : nat) (t' : bool) | HHalt | HFail.

Definition hact (J : bool) (w : word) : HAct :=
  match w with
  | [] => HFail
  | a1 :: rest =>
    match split_even rest with
    | Some (X, a, Y) =>
        let '(w', o) := strip 1 (bumpL (a1 :: X) (Init.Nat.div2 a) ++ Dw Y) in HStep J w' o true
    | None =>
      if J then
        if Init.Nat.even a1 then
          let '(w', o) := strip 1 (firstJ (Init.Nat.div2 a1) ++ Dw rest) in HStep false w' o true
        else if Nat.eqb a1 7 then HHalt else HFail
      else
        if Init.Nat.even a1 then
          let '(w', o) := strip 1 (firstN (Init.Nat.div2 a1) ++ Dw rest) in HStep true w' o true
        else
          let '(w', o) := strip 1 (3 :: Dw w) in HStep false w' o false
    end
  end.

Definition weq (a b:word) := if list_eq_dec Nat.eq_dec a b then true else false.
Definition eps (w:word) := if Nat.eqb (last w 2) 2 then 0 else 1.
Definition at_head (j:bool) w := enc w ++ if j then [S1] else [].
Definition head_test j w :=
 match hact j w with
 | HStep j' v o true => sideRLs_c tm h (at_head j w) (W^^o ++ at_head j' v) 600
 | HStep j' v 1 false => sideRLs_c tm f (at_head j w) (at_head j' v) 600
 | _ => false
 end.
Lemma head_ok j w : head_test j w = true ->
 match hact j w with
 | HStep j' v o true => sideRLs tm h (at_head j w *> 0inf) ((W^^o ++ at_head j' v) *> 0inf)
 | HStep j' v 1 false => sideRLs tm f (at_head j w *> 0inf) (at_head j' v *> 0inf)
 | _ => False
 end.
Proof.
 unfold head_test. destruct (hact j w) as [j' v o []| |]; try discriminate.
 all: destruct o as [|[|o]]; try discriminate; apply sideRLs_c_spec.
Qed.

(* Entry words for the distinguished column, including all ordinary
   visits up to each next full pass or halt. *)
Definition starts : list (bool * word) := [(false,[10]);(false,[3;3;2]);(false,[3;2;2]);
  (false,[3;3;2;8]);(false,[3;2;2;2;2]);(false,[5;2;2;8]);(false,[3;2;3;2;2;2]);(true,[2;5;6]);
  (true,[2;10;6]);(false,[8;8]);(false,[3;2;2;2]);(false,[6;2;8]);(false,[3;2;2;2;2;2]);
  (false,[3;2;5;6]);(false,[3;2;3;2]);(false,[3;3;2;2]);(false,[3;3;3;2]);(false,[3;7;6]);
  (false,[3;2;2;3;2])].
Lemma halt7 (l:side):
 halts tm ((l << S1) <* rev U {{C}}> at_head true [7] *> 0inf).
Proof. unfold U, at_head, enc. cbn. solve_halt. Qed.

Lemma call p r s l :
 sideRLs tm [(Sig,p)] r s ->
 l <* rev U {{C}}> r -[tm]->+ l {{{ (p,L) }}} s.
Proof.
 intros E. change (l {{{ (Sig,R) }}} r -[tm]->+ l {{{ (p,L) }}} s).
 eapply (@sideRLs_concat tm Sig p [] l l r s); [constructor|exact E].
Qed.
Lemma normal r s : sideRLs tm h r s -> root r -[tm]->* root s.
Proof. intros E. follow100 (call _ _ _ 0inf E). apply bounce. Qed.
Lemma penetrate r s : sideRLs tm f r s -> root r -[tm]->* pending s.
Proof. intros E. follow100 (call _ _ _ 0inf E). apply full. Qed.
Lemma next r s : sideRLs tm h r s -> pending r -[tm]->* root (V *> s).
Proof. intros E. follow100 (call _ _ _ (0inf <* rev [S0;S0;S0;S0;S1;S0;S1;S0;S1]) E). apply insert. Qed.

(* The output of a full pass is the normal output rotated by W. *)
Definition pass x y z := segRLs tm h h x y /\ segRLs tm f f x z /\ y++W=W++z.
Definition safe j w :=
 match hact j w with
 | HHalt => if j && weq w [7] then HHalt else HFail
 | a => if head_test j w then a else HFail
 end.
Lemma safe_act j w a : safe j w = a -> a <> HFail -> hact j w = a.
Proof.
 unfold safe. destruct (hact j w); try destruct (head_test j w); try destruct (j && weq w [7]); congruence.
Qed.
Definition crossed x :=
 match steps1 tm 600 (Build_T (rev U) x C R) with
 | Some (Build_T (S0::S0::S1::S0::S1::_) [] C R,_) => true
 | _ => false end.
Definition into (l r:side) := l <* rev U {{C}}> r.
Lemma crossed_ok x : crossed x = true ->
 forall l r, exists l', into l (x *> r) -[tm]->* into (l' << S1) r.
Proof.
 unfold crossed. pose proof (steps1_spec' tm 600 (Build_T (rev U) x C R)) as D.
 destruct (steps1 _ _ _) as [[[a b c d] ?]|]; [|discriminate].
 destruct a as [|[|] [|[|] [|[|] [|[|] [|[|] t]]]]]; try discriminate.
 all: destruct b,c,d; try discriminate; intros _ l r; exists (l <* t); exact (D l r).
Qed.
Definition check_digit w :=
 let a:=act w in let v:=enc (a_w a) in
 if a_pass a then
   negb (a_take a) && Nat.eqb (a_out a) 1 &&
   Test h h (enc w) (W++v) && Test f f (enc w) (v++W) && crossed (enc w)
 else Test h [] (enc w ++ if a_take a then W else []) (W^^(a_out a) ++ v).
Lemma digit_ok w : check_digit w = true ->
 let a:=act w in let v:=enc (a_w a) in
 if a_pass a then
   a_out a = 1 /\ pass (enc w) (W++v) (v++W) /\ crossed (enc w) = true
 else segRLs tm h [] (enc w ++ if a_take a then W else []) (W^^(a_out a) ++ v).
Proof.
 unfold check_digit. destruct (a_pass (act w)).
 - rewrite !Bool.andb_true_iff,Nat.eqb_eq. intros [[[[_ ?] ?] ?] ?].
   unfold pass. rewrite <-app_assoc. repeat split; auto using Test_ok.
 - apply Test_ok.
Qed.
End Word.

Module Splice.
Import Individual62 Arith Lia List Word.
Local Open Scope nat_scope.
Definition pad n (r:side) := W^^n *> r.
Definition turn (t:bool) x o y :=
 if t then sideRLs tm h x (pad o y) else o=1 /\ sideRLs tm f x y.
Lemma pad_add n m r : pad (n+m) r = pad n (pad m r).
Proof. unfold pad. rewrite lpow_add,Str_app_assoc. reflexivity. Qed.
Lemma pad_S n r : pad (S n) r = W *> pad n r.
Proof. unfold pad. rewrite lpow_S,Str_app_assoc. reflexivity. Qed.
Lemma pad_rls s n a b : segRLs tm s s W W -> sideRLs tm s a b -> sideRLs tm s (pad n a) (pad n b).
Proof.
 intros E G. induction n; [exact G|]. rewrite !pad_S. eapply segRLs_sideRLs_concat; eassumption.
Qed.
Definition endword j w := at_head j w *> 0inf.
Lemma turn_head j w j' v o t : safe j w = HStep j' v o t ->
 turn t (endword j w) o (endword j' v).
Proof.
 intro G. pose proof (safe_act _ _ _ G ltac:(discriminate)) as A.
 unfold safe in G. rewrite A in G. destruct (head_test j w) eqn:D; [|discriminate].
 apply head_ok in D. rewrite A in D. unfold endword,pad.
 destruct t; cbn [turn]; [unfold pad;rewrite <-Str_app_assoc;destruct o as [|[|o]];exact D|].
 destruct o as [|[|o]]; [contradiction| |contradiction].
 split; [reflexivity|exact D].
Qed.
Definition halted r := forall l, halts tm (into (l << S1) r).
Lemma stop_head j w : safe j w = HHalt -> j=true /\ w=[7] /\ halted (endword j w).
Proof.
 intro G. pose proof (safe_act _ _ _ G ltac:(discriminate)) as A.
 unfold safe in G. rewrite A in G. destruct j; [|discriminate].
 unfold weq in G. destruct (list_eq_dec Nat.eq_dec w [7]); [subst|discriminate].
 split; [reflexivity|]. split; [reflexivity|]. unfold halted. apply halt7.
Qed.

Lemma stop_pass x r : crossed x = true -> halted r -> forall l, halts tm (into l (x *> r)).
Proof.
 intros H K l. destruct (crossed_ok x H l r) as [m E]. eapply halts_evstep; [apply K|exact E].
Qed.
Lemma stop_pad n r : halted r -> halted (pad n r).
Proof.
 intro H. induction n; [exact H|]. rewrite pad_S. intro l. apply stop_pass; [reflexivity|exact IHn].
Qed.
Lemma stop_strong n r : halted r -> forall l, halts tm (into l (pad (S n) r)).
Proof. rewrite pad_S. intros H l. apply stop_pass; [reflexivity|apply stop_pad,H]. Qed.

Record VS := mkV { vJ : bool; vh : word; vws : list (nat * word); vge : nat; vt : bool }.

Fixpoint row j w (rws:list (nat*word)) : side :=
 match rws with
 | [] => endword j w
 | (g,a)::r => enc a *> pad g (row j w r)
 end.
Definition sweep j w r j' w' r' o t :=
 turn t (row j w r) o (row j' w' r').
Lemma sweep_pass j w r j' w' r' o t g a b :
 pass (enc a) (W++enc b) (enc b++W) -> sweep j w r j' w' r' o t ->
 sweep j w ((g,a)::r) j' w' ((g+o,b)::r') 1 t.
Proof.
 unfold sweep. cbn [row]. intros (H&F&_). destruct t; cbn [turn].
 - intro G. rewrite pad_add. pose proof (segRLs_sideRLs_concat H (pad_rls _ g _ _ (proj1 walls) G)) as E.
   rewrite Str_app_assoc in E. exact E.
 - intros [-> G]. split; [reflexivity|]. rewrite Nat.add_1_r,pad_S. unfold pad.
   pose proof (segRLs_sideRLs_concat F (pad_rls _ g _ _ (proj2 walls) G)) as E.
   rewrite Str_app_assoc in E. unfold pad in E. exact E.
Qed.
Lemma sweep_stop j w r g a b o (d:bool) :
 segRLs tm h [] (enc a ++ if d then W else []) (W^^o ++ enc b) ->
 sweep j w (((if d then S g else g),a)::r) j w ((g,b)::r) o true.
Proof.
 intro H. unfold sweep. cbn [row turn].
 pose proof (segRLs_sideRLs_concat H (sideRLseq_O tm (pad g (row j w r)))) as T.
 rewrite !Str_app_assoc in T. destruct d; [rewrite pad_S|];exact T.
Qed.

Definition okV v := vt v = false -> 0 < vge v.
Definition cfgV v :=
 let r:=row (vJ v) (vh v) (rev (vws v)) in
 if vt v then root (pad (vge v) r) else pending (pad (pred (vge v)) r).
Lemma sweep_root v j' w' r' o t : vt v = true ->
 sweep (vJ v) (vh v) (rev (vws v)) j' w' r' o t ->
 let v':=mkV j' w' (rev r') (vge v + o) t in
 cfgV v -[tm]->* cfgV v' /\ okV v'.
Proof.
 unfold sweep, cfgV, okV. cbn [vJ vh vws vge vt]. intros H G. rewrite H,rev_involutive.
 destruct t; cbn [turn] in G.
 - split; [apply normal;rewrite pad_add;apply pad_rls;[apply walls|exact G]|discriminate].
 - destruct G as [-> G]. rewrite Nat.add_1_r. split; [apply penetrate;apply pad_rls;[apply walls|exact G]|lia].
Qed.

Lemma sweep_new v j' w' r' o g : okV v -> vt v=false -> vge v + o = S g ->
 sweep (vJ v) (vh v) (rev (vws v)) j' w' r' o true ->
 let v':=mkV j' w' (rev r' ++ [(g,[2])]) 0 true in
 cfgV v -[tm]->* cfgV v' /\ okV v'.
Proof.
 unfold sweep,cfgV,okV. cbn [vJ vh vws vge vt turn]. intros P H E G.
 rewrite H,rev_app_distr,rev_involutive. split; [|discriminate].
 apply P in H. replace g with (pred (vge v) + o) by lia.
 change (pending (pad (pred (vge v)) (row (vJ v) (vh v) (rev (vws v)))) -[tm]->* root (V *> pad (pred (vge v)+o) (row j' w' r'))).
 apply next. rewrite pad_add. eapply pad_rls; [apply walls|exact G].
Qed.
Lemma enc_app a b : enc (a++b) = enc b ++ enc a.
Proof. unfold enc. rewrite rev_app_distr,flat_map_app. reflexivity. Qed.
Lemma row_same j a b r s u :
 row j a r = row j b s -> row j a (u++r) = row j b (u++s).
Proof. intro E. induction u as [|[g w] u IH]; [exact E|]. cbn [row Datatypes.app]. rewrite IH. reflexivity. Qed.
Definition stopped j w r := w=[7] /\ forall l,
 (r<>[] \/ exists m,l=m << S1) -> halts tm (into l (row j w r)).
Lemma stop0 j w : safe j w = HHalt -> stopped j w [].
Proof.
 intro E. destruct (stop_head _ _ E) as (_&A&H). split;[exact A|].
 intros l [D|[m ->]]; [congruence|apply H].
Qed.
Lemma stop1 j w g a r : crossed (enc a)=true -> stopped j w r -> stopped j w ((g,a)::r).
Proof.
 intros E [A H]. split;[exact A|]. intros l _. apply stop_pass;[exact E|].
 apply stop_pad. intro m. apply H. right. eauto.
Qed.
End Splice.

(** * The evaluator *)
Module Mach.
Import List Arith ZArith NArith Bool PrimInt63 Uint63 Sint63. Import Eqb. Import ListNotations.
Import Word.
Local Open Scope sint63_scope.
Local Open Scope bool_scope.
Notation "'do' x <- e ; f" := (match e with Some x => f | None => None end) (at level 200, x pattern, right associativity).
Notation "a &&& b" := (if a then b else false) (at level 40, left associativity).

(* ---- digits: value = sum c 2^(30p), high first, |c| <= 2^29, c <> 0 ---- *)
Inductive dig := E | D (p c : int) (r : dig).
Inductive car := K (cp c : int) (r : dig).
Definition B := 1073741824. Definition H := 536870912. Definition M := 1073741823.
Definition out (p x : int) (r : dig) : car :=
  let l := ((x + H) land M) - H in
  K (p + 1) (asr (x - l) 30) (if l =? 0 then r else D p l r).
Fixpoint flush (n : nat) (cp c p : int) (r : dig) : car :=
  match n with
  | O => K cp c r
  | S n => if cp =? p then K cp c r else if c =? 0 then K cp c r else
           let '(K cp c r) := out cp c r in flush n cp c p r
  end.
Definition fin (p x : int) (s : car) : car :=
  if x =? 0 then s else
  let '(K cp c r) := s in
  let '(K _ c r) := flush 4 cp c p r in out p (x + c) r.
Fixpoint lin (m q k : int) (a : dig) : dig -> car :=
  match a with
  | E => fix lb (b : dig) := match b with E => K 0 k E | D p y b => fin p y (lb b) end
  | D p1 x a' => fix lb (b : dig) := match b with
      | E => fin (p1 + q) (m * x) (lin m q k a' E)
      | D p2 y b' =>
          let p := p1 + q in
          if p =? p2 then fin p (m * x + y) (lin m q k a' b')
          else if p2 <? p then fin p (m * x) (lin m q k a' b)
          else fin p2 y (lb b')
      end
  end.
Definition linc m q k a b := let '(K cp c r) := lin m q k a b in
  let '(K _ _ t) := flush 4 cp c 17179869189 r in t.
Fixpoint tdiv (r p : int) (l : dig) : option dig :=
  match l with
  | E => if r =? 0 then Some E else None
  | D q c tl =>
      if (r =? 0) || (q =? p - 1) then
        let v := if r =? 0 then c else r * B + c in
        let m := Sint63.rem v 3 in
        let m := if m =? 2 then (-1) else if m =? (-2) then 1 else m in
        let e := Sint63.div (v - m) 3 in
        do t <- tdiv m q tl; Some (if e =? 0 then t else D q e t)
      else None
  end.
(* N t represents v when t evaluates to 9*v. Linear operations need no rescaling. *)
Inductive cn := N (t : dig) | NX.          (* NX: out of range, every test on it fails *)
Definition okn t := match t with E => N t | D p _ _ => if p <? 2147483648 then N t else NX end.
Fixpoint digits_ok (hi : int) t :=
 match t with E => true | D p c r =>
 (0 <=? p) &&& (p <? hi) &&& ((-536870912) <=? c) &&& (c <=? H) &&& digits_ok p r end.
(* A proposed quotient is checked with the same linear-combination primitive. *)
Definition exact_third t :=
 do u <- tdiv 0 0 t;
 if digits_ok 4294967296 u then
   match linc (-3) 0 0 u t with E => Some (linc 1 0 0 u E) | _ => None end
 else None.
Definition grd (m q k : int) : bool :=
  (-2147483648 <=? m) &&& (m <=? 2147483648) &&& (0 <=? q) &&& (q <? 2147483648) &&& (-1099511627776 <=? k) &&& (k <=? 1099511627776).
Definition clc (m q : int) (a b : cn) (k : int) : cn :=
 match a,b with
 | N ta,N tb => if grd m q k then okn (linc m q (k*9) ta tb) else NX
 | _,_ => NX end.
Definition c0' := N E.
Definition ci (k : int) : cn := clc 1 0 c0' c0' k.
(* All requested moduli divide 12; the stored integer is nine times the clock.
   Modulo 108, the positive powers of B cycle through 100,64,28. *)
Definition weight p := if p =? 0 then 1 else
  let i := Sint63.rem (p-1) 3 in if i =? 0 then 100 else if i =? 1 then 64 else 28.
(* A fixed multiple of 108 keeps the dividend nonnegative even at c = -H. *)
Fixpoint residue t := match t with E => 0 | D p c r =>
  Sint63.rem (c * weight p + residue r + H * 108) 108 end.
Definition remc (m bad : int) a := match a with NX => bad | N t =>
  Sint63.rem (Sint63.div (residue t) 9) m end.
Fixpoint dec (t : dig) : option dig := match t with E => Some E | D p c r => if p =? 0 then None else do r <- dec r; Some (D (p - 1) c r) end.
Definition cdiv4 (a : cn) : option cn := match a with NX => None | N t => do t <- dec (linc 268435456 0 0 t E); Some (okn t) end.
Definition cdiv3 (a : cn) : cn := match a with NX => NX | N t => match exact_third t with Some u => okn u | None => NX end end.
Definition csgn (a : cn) : option comparison := match a with NX => None | N E => Some Eq | N (D _ c _) => Some (if c <? 0 then Lt else Gt) end.
Inductive sm := Sm (x : int) | Big | Bad.
Definition csmall (a : cn) : sm := match a with
 | NX => Bad | N E => Sm 0
 | N (D p c _) => if p =? 0 then Sm (Sint63.div c 9) else if c <? 0 then Bad else Big end.

(* A jump introduces a fresh, nonnegative excess. Merge the sparse
   linear forms by index. Soundness does not require sorted inputs. *)
Inductive num := C (c:cn) | A (i:nat) (a:cn) (c:num).
Definition isz (a:cn) := match a with N E => true | _ => false end.
Definition norm i a c := if isz a then c else A i a c.
Fixpoint lc (m q:int) (x:num) : num -> int -> num :=
 fix aux y k := match x,y with
 | C c,C d => C (clc m q c d k)
 | C _,A j b d => A j b (aux d k)
 | A i a c,C _ => norm i (clc m q a c0' 0) (lc m q c y k)
 | A i a c,A j b d => match Nat.compare i j with
   | Eq => norm i (clc m q a b 0) (lc m q c d k)
   | Gt => norm i (clc m q a c0' 0) (lc m q c y k)
   | Lt => A j b (aux d k)
   end
 end.
Definition zero := C c0'.
Definition of_int k := C (ci k).
Definition addk a k := if k =? 0 then a else lc 1 0 a zero k.
Definition nadd a b := lc 1 0 a b 0.
Definition nsub a b := lc (-1) 0 b a 0.
Definition sh (g : int) a b k := let e := g + g in let q := Sint63.div e 30 in
  if (0 <=? g) &&& (g <? 2147483648) then lc (1 << (Sint63.rem e 30)) q a b k else C NX.
Definition gadd (a b : int) := if (0 <=? a) &&& (a <? 2147483648) &&& (0 <=? b) &&& (b <? 2147483648) then a + b else -1.
Section Ctx.
Fixpoint nsgn (x : num) : option comparison :=
 match x with C c => csgn c | A i a c =>
  match csgn a, nsgn c with
  | Some Eq, s => s | Some Gt, Some Gt => Some Gt | Some Lt, Some Lt => Some Lt | _, _ => None end end.
Fixpoint nonneg (x : num) : bool :=
 let ok := fun o => match o with Some Eq | Some Gt => true | _ => false end in
 match x with C c => ok (csgn c) | A i a c => ok (csgn a) &&& nonneg c end.
Definition ncmp (x y : num) : option comparison :=
  nsgn (nsub x y).
Fixpoint remn m bad x := match x with C c => remc m bad c
  | A i a c => if (remc m bad a =? 0) then remn m bad c else bad end.
Definition nmod2 := remn 2 9.
Definition nmod3 := remn 3 9.
Definition nmod12 := remn 12 99.
Fixpoint ndiv4 (x : num) : option num := match x with C c => do c <- cdiv4 c; Some (C c)
  | A i a c => do a <- cdiv4 a; do c <- ndiv4 c; Some (norm i a c) end.
Fixpoint ndiv3 (x : num) : num := match x with C c => C (cdiv3 c) | A i a c => norm i (cdiv3 a) (ndiv3 c) end.
Definition nsmall (x : num) : sm := match x with C c => csmall c
  | A _ _ _ => match nsgn (addk x (-1000)) with Some Gt => Big | _ => Bad end end.

(* ---- words ---- *)
Fixpoint weq (a b : word) := match a, b with [], [] => true | x :: a, y :: b => if Nat.eqb x y then weq a b else false | _, _ => false end.
Definition findf (w : word) : option int :=
  match w with [2%nat] => Some 0 | [9%nat] => Some 1 | [5;2;2;6]%nat => Some 2 | _ => None end.
(* A row holds the word, passes and change in the gap before this visit. *)
Record orbit_row := Row { rw : word; rp : int; rc : int }.
Definition missing := Row [] 0 0.
Fixpoint orbit_rows (n : nat) w (p d : int) :=
  match n with O => [] | S n => let r := act w in
    Row w p (p-2*d) :: orbit_rows n (a_w r) (if a_pass r then p+1 else p) (if a_take r then d+1 else d) end.
Record prof := P { nu : int; fam : int; pP : int; pD : int; passes : list int; takes : list (int * int); steps : list orbit_row; wfam : list orbit_row }.
Definition firstw p := rw (hd missing (steps p)).
(* Include the first five periodic visits in the deadline table only.
   They contain a take from every family, including all three of family 0. *)
Fixpoint limits n b (l:list orbit_row) tk :=
 match l with
 | [] => (n,b)::tk
 | h::r => if a_take (act (rw h)) then
    let u:=2-rc h in limits (n+1) (if b <? u then u else b) r ((n,b)::tk)
   else limits (n+1) b r tk end.
Fixpoint mkprof (fuel:nat) w (n p dd:int) ps st : option prof :=
 match fuel with O => None | S fuel =>
 match findf w with
 | Some f => let rows:=rev st ++ orbit_rows 5 w p dd in
   Some (P n f p dd (rev ps) (limits 0 (-1000) rows []) rows (orbit_rows 12 w 0 0))
 | None => let r:=act w in
   mkprof fuel (a_w r) (n+1) (if a_pass r then p+1 else p) (if a_take r then dd+1 else dd)
     (if a_pass r then n::ps else ps) (Row w p (p-2*dd)::st)
 end end.

Fixpoint nthi {X} (l : list X) (n : int) (d : X) : X := match l with [] => d | x :: l => if n =? 0 then x else nthi l (n - 1) d end.

(* ---- items ---- *)
Record item := It { ip : prof; r0 : num; l0 : num; c0 : num; rz : num; lz : num; cz : num }.
Definition mkitem (p : prof) (r l c : num) : item :=
  It p r l c (addk r (nu p)) (addk l (pP p)) (addk c (pP p - 2 * pD p)).
(* (n,b) allows n visits if the initial gap is at least b.
   The sentinel -1000 is accepted only when none of those visits takes a block. *)
Definition room (s:sm) (t:int*int) :=
 let b:=snd t in if b =? (-1000) then true else
 match s with Sm c => b <=? c | Big => b <=? 1000 | Bad => false end.
Definition own (it : item) : option num :=
 do (n,_) <- find (room (nsmall (c0 it))) (takes (ip it));
 if n =? nu (ip it)+5 then
   let f:=fam (ip it) in let c:=cz it in let r:=rz it in
   if f =? 2 then Some (lc 3 0 c r (if nmod2 c =? 0 then 4 else 1))
   else let m:=nmod3 c in
     Some (lc 4 0 c r (if f =? 1 then 2 else if m =? 0 then -11 else if m =? 1 then -13 else -17))
 else Some (addk (r0 it) n).
Definition period_of f := if f =? 0 then 12 else if f =? 1 then 4 else 6.
Definition state_tail (it : item) (r : num) : option (word * num * num) :=
  let u := nsub r (rz it) in let f := fam (ip it) in
  let a := remn (period_of f) 99 u in if a =? 99 then None else
  let w := addk u (0 - a) in let h := nthi (wfam (ip it)) a missing in
  if f =? 2 then
    if nmod3 w =? 0 then Some (rw h, addk (lz it) (rp h), addk (nsub (cz it) (ndiv3 w)) (rc h)) else None
  else do q <- ndiv4 w; Some (rw h, lc 1 0 q (lz it) (rp h), lc (-1) 0 q (cz it) (rc h)).
Definition state (it : item) (r : num) : option (word * num * num) :=
  if nu (ip it) =? 0 then state_tail it r else
  match nsmall (nsub r (r0 it)) with
  | Bad => None
  | Big => state_tail it r
  | Sm n => if nu (ip it) <=? n then state_tail it r else if n <? 0 then None else
      let h := nthi (steps (ip it)) n missing in
      Some (rw h, addk (l0 it) (rp h), addk (c0 it) (rc h))
  end.

(* ---- transfers and summaries ---- *)
Record tr := T { t0 : num; d1 : num; d2 : num }.
Record sum := Su { sg : int; str : option tr; sdl : num }.
Definition dt (t : tr) (r : int) := if r =? 0 then zero else if r =? 1 then d1 t else d2 t.
Definition intercept t r := if r =? 0 then t0 t else nadd (t0 t) (dt t r).
Definition app (g : int) (t : tr) (y : num) : option num :=
  let r := nmod3 y in if r =? 9 then None else Some (sh g y (intercept t r) 0).
Definition delta g t r i e :=
  let m := nmod3 e in if m =? 9 then None else
  let s := Sint63.rem (i + r + m) 3 in
  Some (sh g e (if s =? r then zero else nsub (dt t s) (dt t r)) 0).
Definition comp g t f :=
  let r := nmod3 (t0 f) in if r =? 9 then None else
  do b <- delta g t r 1 (d1 f); do c <- delta g t r 2 (d2 f);
  Some (T (sh g (t0 f) (intercept t r) 0) b c).
Inductive blk := Leaf (it : item) (s : sum) | Node (l r : blk) (lf : bool) (s : sum).
Definition bsum b := match b with Leaf _ s => s | Node _ _ _ s => s end.
(* Inverse visit times are 4*j plus a correction. For family 0 it
   is 5,5,3 at j mod 3 = 0,1,2. Rotate by the left clock, storing
   the first correction and the two differences from it. *)
Definition offsets f l :=
  if f =? 0 then let m := nmod3 l in
    if m =? 0 then Some (5,0,-2) else if m =? 1 then Some (3,2,2) else
    if m =? 2 then Some (5,-2,0) else None
  else Some (0,0,0).
Definition leaf (it : item) : option blk :=
  do dl <- own it;
  let f := fam (ip it) in
  if f =? 2 then Some (Leaf it (Su 1 None dl)) else
  do (a,b,c) <- offsets f (lz it);
  let z := lc (-4) 0 (lz it) (rz it) a in
  Some (Leaf it (Su 1 (Some (T z (of_int b) (of_int c))) dl)).
Definition ftr (it : item) (s : sum) (y : num) : option (option num) :=
  let gen := fun _ : unit => match str s with None => Some None | Some t => do x <- app 1 t y; Some (Some x) end in
  if pP (ip it) =? 0 then gen tt else
  match nsmall (nsub y (l0 it)) with
  | Bad => None | Big => gen tt
  | Sm k => if pP (ip it) <=? k then gen tt else if k <? 0 then None else Some (Some (addk (r0 it) (nthi (passes (ip it)) k 0)))
  end.
(* outer None: failure; inner None: never passes *)
Definition btr (b : blk) (y : num) : option (option num) :=
  match b with Leaf it s => ftr it s y | Node _ _ _ s =>
    match str s with None => Some None | Some t => do x <- app (sg s) t y; Some (Some x) end end.
Definition mindl (dl : num) (xo : option num) : option (num * bool) :=
  match xo with None => Some (dl, false) | Some x => do c <- ncmp x dl; Some (match c with Lt => (x, true) | _ => (dl, false) end) end.
Definition ctr (a b : sum) : option (option tr) :=
  match str a, str b with Some f, Some t => do u <- comp (sg b) t f; Some (Some u) | _, _ => Some None end.
Definition link (a : sum) (r : blk) :=
  let b := bsum r in
  do xo <- btr r (sdl a); do (dl, lf) <- mindl (sdl b) xo; do t <- ctr a b;
  Some (Su (gadd (sg a) (sg b)) t dl, lf).
Definition node (l r : blk) :=
  do (s, lf) <- link (bsum l) r; Some (Node l r lf s).
Record entry := En { eb : blk; eps : sum; eleft : bool; ehv : num }.
Definition evalf (s : sum) (h : num) : option (option num) :=
  match str s with None => Some None | Some t => do x <- app (sg s) t h; Some (Some x) end.
Definition leb (a b : num) : bool := nonneg (nsub b a).
Fixpoint fex (st : list entry) (h : num) : option (option num) :=
  match st with [] => Some (Some h)
  | e :: rest => if leb (ehv e) h then evalf (eps e) h else
      do yo <- fex rest h; match yo with None => Some None | Some y => btr (eb e) y end end.
Fixpoint hvgo (n : nat) (st : list entry) (lim h : num) : option num :=
  match n with O => None | S n => do yo <- fex st h;
    match yo with None => Some h | Some y => do c <- ncmp y lim; match c with Lt => hvgo n st lim (addk h 1) | _ => Some h end end end.
Definition push (b : blk) (st : list entry) (te : num) : option (list entry) :=
  let s := bsum b in
  do (ps, lf, hv0) <- match st with
    | [] => Some (s, false, zero)
    | e :: _ => do (ps, lf) <- link (eps e) b; Some (ps, lf, ehv e) end;
  do hv <- match b with
    | Leaf it _ => if pP (ip it) =? 0 then Some hv0 else
        do h <- hvgo 200 st (lz it) te; if leb hv0 h then Some h else if leb h hv0 then Some hv0 else None
    | _ => Some hv0 end;
  Some (En b ps lf hv :: st).

(* ---- head ---- *)
Record head := Hd { hj : bool; hw : word; h0 : num; te : num; hhalt : bool }.
(* The 19 entry words are small. Compute the checked head run once per
   word, not on every insertion. An entry must permit one ordinary step. *)
Fixpoint hrun n j w (k : int) : option (int * bool) :=
 match n with O => None | S n =>
 match safe j w with
 | HStep j' w' o t => if Nat.eqb (2*o+Word.eps w') (1+Word.eps w) then
     if t then hrun n j' w' (k+1) else Some (k,false)
   else None
 | HHalt => Some (k,true)
 | HFail => None end end.
Definition timesH := Eval vm_compute in map (fun '(j,w) => ((j,w),hrun 100 j w 0)) starts.
Definition mkhead j w h :=
 do p <- find (fun p => Bool.eqb j (fst (fst p)) && weq w (snd (fst p))) timesH;
 do (n,b) <- snd p;
 if 0 <? n then Some (Hd j w h (addk h n) b) else None.
Fixpoint hat (n : nat) (j : bool) (w : word) (k : int) : option (bool * word) :=
  if k =? 0 then Some (j, w) else match n with O => None | S n => match hact j w with HStep j w _ _ => hat n j w (k - 1) | _ => None end end.
Definition head_at (h : head) (t : num) := match nsmall (nsub t (h0 h)) with Sm k => hat 100 (hj h) (hw h) k | _ => None end.

(* ---- finding the failing item ---- *)
Fixpoint desc (b : blk) (below : list entry) (above : list blk) (t : num) : option (item * sum * list entry * list blk) :=
  match b with
  | Leaf it s => Some (it, s, below, above)
  | Node l r lf _ => if lf then desc l below (r :: above) t else do st <- push l below t; desc r st above t
  end.
Fixpoint findb (st : list entry) (above : list blk) (t : num) :=
  match st with [] => None | e :: rest => if eleft e then findb rest (eb e :: above) t else desc (eb e) rest above t end.
Fixpoint rmost (b : blk) (below : list entry) (t : num) : option (item * list entry) :=
  match b with Leaf it _ => Some (it, below) | Node l r _ _ => do st <- push l below t; rmost r st t end.
Fixpoint pushes (l : list blk) (st : list entry) (t : num) : option (list entry) :=
  match l with [] => Some st | b :: l => do st <- push b st t; pushes l st t end.
Fixpoint absorb (b : blk) (st : list entry) (t te : num) : option (list entry) :=
  match st with e :: rest =>
      if (sg (bsum (eb e)) <=? 2 * sg (bsum b)) &&& leb (ehv e) t then do n <- node (eb e) b; absorb n rest t te
      else push b st te
  | [] => push b st te end.
(* A reader consumes the newest blocks, leaving the rest of the stack.
   Read 8 then 16 so that the deeper (left) subtree has size 16. *)
Definition reader := list entry -> option (blk * list entry).
Definition single (t : num) : reader := fun st =>
  match st with
  | e :: rest => if leb (ehv e) t then Some (eb e,rest) else None
  | [] => None end.
Definition join (a b : reader) : reader := fun st =>
  do (r,st) <- a st; do (l,st) <- b st;
  do x <- node l r; Some (x,st).
Fixpoint pack (n:nat) (st : list entry) (t te : num) :=
  match n, st with
  | O,_ =>
    let a := single t in let b := join a a in let c := join b b in let d := join c c in
    do (x,rest) <- join d (join d d) st; absorb x rest t te
  | S k,e::rest => do a <- pack k rest t te; push (eb e) a te
  | _,_ => None end.
Definition compact (st : list entry) (t te : num) :=
  match pack 24 st t te with Some s => s | None => st end.

(* ---- machine ---- *)
Variable lookup : word -> option prof.
Record mst := St { hd : head; stk : list entry; cnt : int }.
Definition res := (mst + bool)%type.
Definition ret (o : option mst) : res := match o with Some s => inl s | None => inr false end.
Definition do_merge (s : mst) : option mst :=
  let t := te (hd s) in
  do (itb, sb, below, above) <- findb (stk s) [] t;
  let xj := sdl sb in
  do (wb, tb, cb) <- state itb xj;
  match nsmall cb with Sm c => if c <=? 1 then
    match below with
    | e :: rest =>
        do (ita, below') <- rmost (eb e) rest t;
        do (wa, la, ca) <- state ita tb;
        do p <- lookup (wa ++ wb); do b <- leaf (mkitem p xj la ca);
        do st <- push b below' t; do st <- pushes above st t;
        Some (St (hd s) st (cnt s))
    | [] => do (j, w) <- head_at (hd s) tb; do h <- mkhead j (w ++ wb) xj;
        do st <- pushes above [] (te h); Some (St h st (cnt s))
    end else None | _ => None end.
(* A full head pass immediately followed by insertion. The second visit
   must precede the stack deadline; the new head cannot fire on that visit. *)
Definition inject (s : mst) (h : head) (x : num) : option mst :=
  do p <- lookup [2%nat]; do b <- leaf (mkitem p zero (addk x 2) x);
  do st <- push b (stk s) (te h);
  let n := cnt s + 1 in
  if (24 <=? n) &&& Nat.ltb 48 (length st) then
    Some (St h (compact st (addk (h0 h) (-1)) (te h)) 0)
  else Some (St h st n).
Definition due st x :=
 match st with [] => Some Lt | e::_ => ncmp x (sdl (eps e)) end.
Definition expose (s : mst) (x : num) : res :=
 if hhalt (hd s) then match stk s with [] => inr false | _ => inr true end else
 match due (stk s) (addk x 1) with
 | Some Lt => ret (
   do (j,w) <- head_at (hd s) (te (hd s));
   match hact j w with HStep j' w' _ false =>
     do h <- mkhead j' w' (addk (te (hd s)) 1); inject s h x
   | _ => None end)
 | _ => inr false end.
End Ctx.

(* ---- leaping over many periods ---- *)
Section Leap.
Variable lookup : word -> option prof.
Definition W55 := [5;5]%nat.
Definition ready (s : mst) :=
 match head_at (hd s) (te (hd s)) with
 | Some (false,w) => weq w W55 | _ => false end.
Definition topitem (st : list entry) : option (item * list entry) :=
  match st with e :: rest => match eb e with Leaf it _ => Some (it, rest) | _ => None end | [] => None end.
Definition iszero (x : num) := match x with C c => isz c | _ => false end.
Definition csub (a b : cn) := clc (-1) 0 b a 0.
Fixpoint bis (f : int -> bool) (fuel : nat) (lo hi : int) : int := match fuel with O => lo | S k =>
  if hi - lo <=? 1 then lo else let m := asr (lo + hi) 1 in if f m then bis f k m hi else bis f k lo m end.
Definition times (n:int) (a:cn) := clc n 0 a c0' 0.
Definition shiftB g a := match sh g (C a) zero 0 with C c => c | _ => NX end.
Definition pulse st t l q j u :=
 match fex st (addk (C t) j) with
 | Some (Some z) => iszero (nsub z (C (clc u 0 q l 0))) | _ => false end.
Definition tip p := match firstw p with
 | [2;2;8;5]%nat => Some 4 | [4;2;8;5]%nat | [6;2;8;5]%nat => Some 0 | _ => None end.
Definition bound l c p step (dl:num) n :=
 leb (C (clc n 0 p l 0)) dl &&& leb (C (clc n 0 step c0' 16)) (C c).
Definition jump k s :=
 do (it,rest) <- topitem (stk s);
 match rest,l0 it,c0 it,te (hd s) with
 | e::_, C l,C c,C t =>
   let g:=sg (eps e) in let p:=ip it in
   do z <- tip p;
   let rho:=nmod12 (r0 it) in let q:=shiftB (g-2) (ci 24) in
   if leb (ehv e) (C t) &&& (3 <=? g) &&&
      (orb (rho =? 9) (rho =? 3)) &&& leb (C (times 16 q)) (r0 it) &&&
      pulse rest t l q 0 2 &&& pulse rest t l q 4 5 &&& pulse rest t l q 6 6 then
   let stride:=times 8 q in let step:=csub stride (ci z) in
   let ok:=bound l c stride step (sdl (eps e)) in
   let n:=bis ok 30 48 100000001 in
   if (0 <? n) &&& (n <? 100000001) &&& ok n then
   let lo:=clc (1 << (Sint63.rem n 30)) (Sint63.div n 30) q c0' 0 in
   let u:=C (clc 12 0 (ci n) t 0) in
   let i:=mkitem p (A k (ci 12) (C (clc 12 0 lo (ci rho) 0)))
     (C (clc n 0 stride l 0)) (C (csub c (times n step))) in
   do b <- leaf i;
   do st <- push b rest u;
   Some (St (Hd false [3;3;3;2]%nat (addk u (-5)) u false) st 0)
   else None else None
 | _,_,_,_ => None end.
(* Look up the next passage just once, even when attempting a jump. *)
Definition tick2 (ys:nat*mst) : nat*mst + bool :=
 let '(k,s):=ys in
 let keep := fun r => match r with inl u => inl (k,u) | inr b => inr b end in
 let merge := fun _ : unit => keep (ret (do_merge lookup s)) in
 match fex (stk s) (te (hd s)) with
 | Some None => merge tt
 | Some (Some x) =>
   match due (stk s) x with
   | Some Gt => merge tt
   | Some Lt => match (if ready s then jump k s else None) with
     | Some r => inl (S k,r) | None => keep (expose lookup s x) end
   | _ => inr false end
 | None => inr false end.
End Leap.

Definition words : list word := [[2];[2;2;2;2;2;8];[2;2;2;5;8];[2;2;2;8];[2;2;2;8;5];[2;2;8];
  [2;2;8;5];[2;3;2;7;8];[2;3;2;8];[2;3;2;8;5];[2;5;2;5];[2;5;6];[2;5;8];[2;5;8;5];[2;6;2;5];[2;6;6];
  [2;6;8];[2;6;8;5];[2;8];[2;8;5];[2;8;8];[4;2;6;6];[4;2;8];[4;2;8;5];[4;5;8];[5;2;2;3;2;8];
  [5;2;2;3;2;8;5];[5;2;2;6;2;5];[5;2;2;6;6];[5;2;2;6;8];[5;2;2;6;8;5];[5;2;2;8];[5;2;2;8;5];[5;2;4;2;8];
  [5;2;4;2;8;5];[5;2;5];[5;2;5;2;5];[5;2;5;6];[5;2;7;2;5];[5;2;7;6];[5;2;7;8];[5;2;7;8;5];[5;2;8];
  [5;2;8;5];[5;5;2;5];[5;5;6];[5;5;8];[5;5;8;5];[5;6];[5;8];[5;8;5];[6;2;5];[6;2;8];[6;2;8;5];[6;6];
  [6;8];[6;8;5];[7;2;5];[7;6];[7;8];[7;8;5];[8;2;2;8];[8;2;2;8;5];[8;2;5];[8;5;2;5];[8;5;6];[8;5;8];
  [8;5;8;5];[8;6];[8;8];[8;8;5];[9;2;5];[9;6];[9;8];[9;8;5];[10;6];[10;8]]%nat.
Definition tab := Eval vm_compute in fold_right (fun w t =>
  match mkprof 200 w 0 0 0 [] [] with Some p => p::t | None => t end) [] words.
Definition get w := find (fun p => weq w (firstw p)) tab.
(* The initial clock is twice the gap plus the last word's parity: 2*3+1. *)
Definition init : nat*mst + bool :=
  match mkhead false [10]%nat (of_int 7) with Some h => inl (O,St h [] 0) | None => inr false end.
Definition check (fuel : BinNums.N) : bool := match N_iter_until (tick2 get) init fuel with inr b => b | inl _ => false end.
End Mach.

(** * Its numbers *)
Module Num.
Import List Arith ZArith Znumtheory Lia Bool PrimInt63 Uint63 Sint63. Import ListNotations.
Import Mach.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Local Open Scope Z_scope.
Notation sz := Sint63.to_Z.
Notation "2^30" := 1073741824. Notation "2^29" := 536870912. Notation "2^31" := 2147483648.
Notation "2^62" := 4611686018427387904.

Lemma sb x : - 2^62 <= sz x < 2^62.
Proof. pose proof (Sint63.to_Z_bounded x) as H. change (sz min_int) with (-2^62) in H. change (sz max_int) with (2^62 - 1) in H. lia. Qed.
Lemma cm x : - 2^62 <= x < 2^62 -> Sint63.cmod x wB = x.
Proof. intros H. apply Sint63.cmod_small. change (wB / 2) with 2^62. exact H. Qed.
Lemma s_add x y : - 2^62 <= sz x + sz y < 2^62 -> sz (x + y)%sint63 = sz x + sz y.
Proof. intros H. rewrite Sint63.add_spec. apply cm, H. Qed.
Lemma s_sub x y : - 2^62 <= sz x - sz y < 2^62 -> sz (x - y)%sint63 = sz x - sz y.
Proof. intros H. rewrite Sint63.sub_spec. apply cm, H. Qed.
Lemma s_mul x y : - 2^62 <= sz x * sz y < 2^62 -> sz (x * y)%sint63 = sz x * sz y.
Proof. intros H. rewrite Sint63.mul_spec. apply cm, H. Qed.
Lemma eq_c x y : (x =? y)%sint63 = Z.eqb (sz x) (sz y).
Proof.
  destruct (Z.eqb_spec (sz x) (sz y)) as [E|E].
  - apply Sint63.to_Z_inj in E. subst. apply Uint63.eqb_refl.
  - destruct (x =? y)%sint63 eqn:F; [|reflexivity]. apply Uint63.eqb_correct in F. congruence.
Qed.
Lemma lt_c x y : (x <? y)%sint63 = Z.ltb (sz x) (sz y).
Proof. apply eq_true_iff_eq. rewrite Sint63.ltb_spec, Z.ltb_lt. tauto. Qed.
Lemma le_c x y : (x <=? y)%sint63 = Z.leb (sz x) (sz y).
Proof. apply eq_true_iff_eq. rewrite Sint63.leb_spec, Z.leb_le. tauto. Qed.
Ltac cb := rewrite ?eq_c, ?lt_c, ?le_c in *.
Ltac pz := repeat match goal with
  | |- context[Z.eqb ?a ?b] => destruct (Z.eqb_spec a b)
  | |- context[Z.ltb ?a ?b] => destruct (Z.ltb_spec a b)
  | |- context[Z.leb ?a ?b] => destruct (Z.leb_spec a b)
  | H : context[Z.eqb ?a ?b] |- _ => destruct (Z.eqb_spec a b)
  | H : context[Z.ltb ?a ?b] |- _ => destruct (Z.ltb_spec a b)
  | H : context[Z.leb ?a ?b] |- _ => destruct (Z.leb_spec a b) end.

Lemma phi_s x : Uint63.to_Z x = sz x mod wB.
Proof. symmetry. apply Sint63.to_Z_mod_Uint63to_Z. Qed.
Lemma s_small x : 0 <= Uint63.to_Z x < 2^62 -> sz x = Uint63.to_Z x.
Proof. intros H. rewrite Sint63.to_Z_cmodwB. apply cm. lia. Qed.
Lemma s_land x k : 0 <= k < 62 -> forall m, Uint63.to_Z m = Z.ones k -> sz (x land m)%sint63 = sz x mod 2 ^ k.
Proof.
  intros Hk m Hm.
  assert (Uint63.to_Z (x land m)%sint63 = sz x mod 2 ^ k) as E.
  { change (x land m)%sint63 with (Uint63.land x m). rewrite Uint63.land_spec', Hm, Z.land_ones by lia. rewrite phi_s.
    symmetry. apply Zmod_div_mod; [apply Z.pow_pos_nonneg; lia|reflexivity|].
    exists (2 ^ (63 - k)). change wB with (2 ^ 63). rewrite <- Z.pow_add_r by lia. f_equal. lia. }
  rewrite <- E. apply s_small. rewrite E.
  pose proof (Z.mod_pos_bound (sz x) (2 ^ k) ltac:(apply Z.pow_pos_nonneg; lia)).
  assert (2 ^ k <= 2 ^ 62) by (apply Z.pow_le_mono_r; lia). change (2 ^ 62) with 2^62 in *. lia.
Qed.

(* ---- digits ---- *)
Definition Bp (p : Z) := 2 ^ (30 * p).
Lemma Bp_pos p : 0 <= p -> 1 <= Bp p.
Proof. intros H. unfold Bp. pose proof (Z.pow_pos_nonneg 2 (30 * p) ltac:(lia) ltac:(lia)). lia. Qed.
Lemma Bp_S p : 0 <= p -> Bp (p + 1) = 2^30 * Bp p.
Proof. intros H. unfold Bp. replace (30 * (p + 1)) with (30 + 30 * p) by ring. rewrite Z.pow_add_r by lia. reflexivity. Qed.
Lemma Bp_add p q : 0 <= p -> 0 <= q -> Bp (p + q) = Bp p * Bp q.
Proof. intros. unfold Bp. rewrite <- Z.pow_add_r by lia. f_equal. ring. Qed.
Lemma Bp_mono p q : 0 <= p < q -> 2^30 * Bp p <= Bp q.
Proof. intros H. rewrite <- Bp_S by lia. unfold Bp. apply Z.pow_le_mono_r; lia. Qed.
Lemma Bp_0 : Bp 0 = 1. Proof. reflexivity. Qed.

Fixpoint dv (t : dig) : Z := match t with E => 0 | D p c r => sz c * Bp (sz p) + dv r end.
Fixpoint dw (hi : Z) (t : dig) : Prop := match t with E => True | D p c r =>
  0 <= sz p < hi /\ -2^29 <= sz c < 2^29 /\ sz c <> 0 /\ dw (sz p) r end.
Fixpoint dk (hi : Z) (t : dig) : Prop := match t with E => True | D p c r =>
  0 <= sz p < hi /\ -2^29 <= sz c <= 2^29 /\ dk (sz p) r end.
Lemma dw_dk t : forall hi, dw hi t -> dk hi t.
Proof. induction t as [|p c r IH]; intros hi H; cbn in *; [exact I|]. destruct H as (H1&H2&H3&H4). repeat split; try lia. auto. Qed.
Lemma dw_le t hi hi' : dw hi t -> hi <= hi' -> dw hi' t.
Proof. destruct t; cbn; [auto|]. intros [? [? [? ?]]] ?. repeat split; try lia. assumption. Qed.
Lemma dk_le t hi hi' : dk hi t -> hi <= hi' -> dk hi' t.
Proof. destruct t; cbn; [auto|]. intros [? [? ?]] ?. repeat split; try lia. assumption. Qed.

Lemma out_spec p x r : - 2305843009213693952 <= sz x <= 2305843009213693952 -> 0 <= sz p <= 34359738368 ->
  exists cp c r' l, out p x r = K cp c r' /\ sz cp = sz p + 1 /\ sz x = sz c * 2^30 + l /\ -2^29 <= l < 2^29 /\
    dv r' = l * Bp (sz p) + dv r /\ (dw (sz p) r -> dw (sz p + 1) r').
Proof.
  intros Hx Hp. unfold out.
  assert (sz (x + H)%sint63 = sz x + 2^29) as E1 by (rewrite s_add; change (sz H) with 2^29; lia).
  assert (sz ((x + H) land M)%sint63 = (sz x + 2^29) mod 2^30) as E2.
  { rewrite (s_land _ 30) by (try lia; reflexivity). rewrite E1. reflexivity. }
  pose proof (Z.mod_pos_bound (sz x + 2^29) 2^30 ltac:(lia)) as B1.
  pose proof (Z.div_mod (sz x + 2^29) 2^30 ltac:(lia)) as DM.
  set (l := ((x + H) land M - H)%sint63).
  assert (sz l = (sz x + 2^29) mod 2^30 - 2^29) as E3 by (unfold l; rewrite s_sub; change (sz H) with 2^29; lia).
  assert (sz (x - l)%sint63 = sz x - sz l) as E4 by (apply s_sub; lia).
  assert (sz (asr (x - l) 30) = (sz x + 2^29) / 2^30) as E5.
  { rewrite Sint63.asr_spec, E4. change (2 ^ sz 30) with 2^30.
    replace (sz x - sz l) with ((sz x + 2^29) / 2^30 * 2^30) by lia. apply Z.div_mul. lia. }
  eexists _, _, _, (sz l). split; [reflexivity|].
  split; [rewrite s_add; change (sz 1) with 1; lia|].
  split; [lia|]. split; [lia|]. cb. change (sz 0) with 0.
  destruct (Z.eqb_spec (sz l) 0) as [E|E].
  - split; [rewrite E; ring|]. intros W. eapply dw_le; [exact W|lia].
  - split; [reflexivity|]. intros W. clearbody l. cbn [dw]. repeat split; try lia. exact W.
Qed.
Local Opaque out.

Definition bnd (n : nat) : Z := match n with O | 1%nat => 0 | 2%nat => 1 | 3%nat => 131072 | _ => 70368744177664 end.
Definition cgood (P : Z) (s : car) (v : Z) : Prop := let '(K cp c r) := s in
  0 <= sz cp <= P /\ Z.abs (sz c) <= 70368744177664 /\ dw (sz cp) r /\ sz c * Bp (sz cp) + dv r = v.

Lemma bnd_le n : bnd n <= 70368744177664. Proof. destruct n as [|[|[|[|n]]]]; cbn; lia. Qed.
(* The same carry loop serves both the next occupied digit and the end
   of the number. Each iteration advances by at most one place. *)
Lemma flush_spec n : forall cp c p r v, sz p <= 17179869189 ->
 cgood (sz p) (K cp c r) v -> Z.abs (sz c) <= bnd n ->
 exists a b t, flush n cp c p r = K a b t /\ cgood (sz p) (K a b t) v /\
   sz a <= sz cp + Z.of_nat n /\ (sz b = 0 \/ sz a = sz p).
Proof.
 induction n as [|n IH]; intros cp c p r v Hp Hg Hb; cbn [flush].
 - exists cp,c,r. cbn in Hb. split;[reflexivity|]. split;[exact Hg|lia].
 - cb. change (sz 0) with 0.
   destruct (Z.eqb_spec (sz cp) (sz p)), (Z.eqb_spec (sz c) 0);
     try (exists cp,c,r; split;[reflexivity|];split;[exact Hg|lia]).
   destruct Hg as (A&B&C&D).
   destruct (out_spec cp c r) as (a&b&t&l&Eq&Ha&Hb'&Hl&Ht&W);[lia|lia|].
   rewrite Eq.
   assert (Z.abs (sz b) <= bnd n) as H by (destruct n as [|[|[|[|n]]]]; cbn in *; lia).
   specialize (IH a b p t v Hp). destruct IH as (i&j&u&E&G&L&F).
   + pose proof (bnd_le n). unfold cgood. repeat split;try lia.
     * rewrite Ha. apply W,C.
     * rewrite Ha,Bp_S,Ht by lia. rewrite <-D,Hb'. ring.
   + exact H.
   + exists i,j,u. split;[exact E|]. split;[exact G|lia].
Qed.

Section Lin.
Variables m q k : int.
Hypothesis Hm : Z.abs (sz m) <= 2^31.
Hypothesis Hq : 0 <= sz q < 2^31.
Hypothesis Hk : Z.abs (sz k) <= 70368744177664.

Lemma emit P p x s v u : cgood (sz p) s v -> 0 <= sz p < P -> P<=17179869184 ->
 Z.abs (sz x) <= 1152921506754330624 -> sz x * Bp (sz p) + v = u ->
 cgood P (fin p x s) u.
Proof.
 destruct s as [cp c r]. intros G A B C <-. unfold fin. cb. change (sz 0) with 0.
 destruct (Z.eqb_spec (sz x) 0) as [E|E].
 - rewrite E,Z.mul_0_l,Z.add_0_l. destruct G as [G H]. split; [lia|exact H].
 - pose proof G as (_&D&_).
   destruct (flush_spec 4 cp c p r v ltac:(lia) G ltac:(cbn;lia))
     as (a&b&t&F&(H&J&W&V)&_&L).
   rewrite F. assert (sz (x+b)%sint63=sz x+sz b) as K by (apply s_add;lia).
   destruct (out_spec p (x+b) t) as (i&j&r'&l&Eq&I&X&Y&Z&T); [lia|lia|].
   rewrite Eq. unfold cgood. repeat split;try lia.
   + rewrite I. apply T. eapply dw_le;[exact W|lia].
   + rewrite I,Bp_S,Z,<-V by lia. assert (sz x=sz j*2^30+l-sz b) as U by lia.
     rewrite U. destruct L as [L|L];rewrite L;ring.
Qed.

Lemma lin_spec a : forall b P, 0 <= P <= 17179869184 -> dk (P - sz q) a -> dk P b ->
 cgood P (lin m q k a b) (sz m * Bp (sz q) * dv a + dv b + sz k).
Proof.
 induction a as [|p x a A]; induction b as [|r y b IH]; intros P HP H G;
   cbn [dk] in H,G; cbn [lin].
 - unfold cgood. cbn [dv dw]. change (sz 0) with 0. rewrite Bp_0. repeat split; lia.
 - destruct G as (R&Y&D). eapply emit; [apply IH; [lia|constructor|exact D]|lia|lia|lia|cbn [dv];ring].
 - destruct H as (R&X&D). assert (sz (p+q)%sint63=sz p+sz q) as E by (apply s_add; lia).
   eapply emit; [apply A| | | |]; rewrite ?E,?Z.add_simpl_r; try lia; try exact Logic.I; try assumption.
   + rewrite s_mul; nia.
   + cbn [dv]. rewrite s_mul, Bp_add by nia. ring.
 - destruct H as (R&X&D), G as (R'&Y&D').
   assert (sz (p+q)%sint63=sz p+sz q) as E by (apply s_add;lia).
   assert (sz (m*x)%sint63=sz m*sz x) as U by (apply s_mul;nia).
   assert (Z.abs (sz m*sz x) <= 2^60) as W by nia.
   cb. rewrite E. destruct (Z.eqb_spec (sz p+sz q) (sz r)) as [F|F].
   + eapply emit; [apply A| | | |]; rewrite ?E,?Z.add_simpl_r; try lia; try assumption.
     * rewrite F. exact D'.
     * rewrite s_add; rewrite U; lia.
     * cbn [dv]. rewrite s_add, U by lia. rewrite <- F,Bp_add by lia. ring.
   + destruct (Z.ltb_spec (sz r) (sz p+sz q)).
     * eapply emit; [apply A| | | |]; rewrite ?E,?U,?Z.add_simpl_r; try lia; try assumption.
       -- cbn [dk]. repeat split; try lia;assumption.
       -- cbn [dv]. rewrite Bp_add by lia. ring.
     * eapply emit; [apply IH| | | |]; try lia; try assumption.
       -- cbn [dk]. repeat split; try lia;assumption.
       -- cbn [dv]. ring.
Qed.
End Lin.
Lemma linc_spec m q k a b P : Z.abs (sz m) <= 2^31 -> 0 <= sz q < 2^31 -> Z.abs (sz k) <= 70368744177664 ->
  0 <= P <= 17179869184 -> dk (P - sz q) a -> dk P b ->
  exists h, 0 <= h <= P + 4 /\ dw h (linc m q k a b) /\ dv (linc m q k a b) = sz m * Bp (sz q) * dv a + dv b + sz k.
Proof.
  intros Hm Hq Hk HP H1 H2. unfold linc.
  pose proof (lin_spec m q k Hm Hq Hk a b P ltac:(lia) H1 H2) as G.
  destruct (lin m q k a b) as [cp c r]. destruct G as (A&B&C&D).
  destruct (flush_spec 4 cp c 17179869189 r (sz m * Bp (sz q) * dv a + dv b + sz k))
    as (i&j&t&F&(Hi&_&W&V)&L&H); change (sz 17179869189) with 17179869189 in *.
  - lia.
  - split;[lia|auto].
  - cbn;lia.
  - rewrite F. change (Z.of_nat 4) with 4 in L. assert (sz j=0) as E by lia.
    rewrite E in V. exists (sz i). split;[lia|]. split;[exact W|lia].
Qed.

Definition cv (a : cn) (v : Z) : Prop :=
 match a with NX => True | N t => dw 2^31 t /\ dv t = v * 9 end.

Lemma okn_spec t h : dw h t -> forall u,okn t=N u -> dw 2^31 u /\ t=u.
Proof.
 intros W u G. destruct t as [|p c r];cbn [okn] in G.
 - injection G as <-;auto.
 - rewrite lt_c in G. change (sz 2147483648) with 2^31 in G.
   destruct (Z.ltb_spec (sz p) 2^31);[|discriminate]. injection G as <-.
   cbn [dw] in *. intuition lia.
Qed.
Lemma put t h v : dw h t -> dv t=v*9 -> cv (okn t) v.
Proof.
 intros W T. destruct (okn t) as [u|] eqn:E;[|exact I].
 destruct (okn_spec _ _ W _ E) as [A <-]. split;assumption.
Qed.

Lemma digits_ok_spec t : forall hi, digits_ok hi t=true -> dk (sz hi) t.
Proof.
 induction t as [|p c t IH]; intros hi G; [exact I|].
 cbn [digits_ok] in G. cb. change (sz (-536870912)) with (-2^29) in G.
 change (sz H) with (2^29) in G. change (sz 0) with 0 in G.
 repeat match type of G with
 | context [Z.leb ?x ?y] => destruct (Z.leb_spec x y); [|discriminate G]
 | context [Z.ltb ?x ?y] => destruct (Z.ltb_spec x y); [|discriminate G] end.
 cbn [dk]. split; [lia|]. split; [lia|auto].
Qed.
Lemma third t u : dw 2^31 t -> cdiv3 (N t) = N u -> dw 2^31 u /\ dv t = 3*dv u.
Proof.
 intros W. cbn [cdiv3]. unfold exact_third.
 destruct (tdiv 0 0 t) as [r|]; [destruct (digits_ok 4294967296 r) eqn:B|]; try discriminate.
 apply digits_ok_spec in B. change (sz 4294967296) with (2^32) in B.
 destruct (linc_spec (-3) 0 0 r t (2^32)) as (b&_&_&D);
   change (sz (-3)) with (-3) in *; change (sz 0) with 0 in *;
   try lia; try (eapply dk_le; [exact B || apply dw_dk,W|lia]).
 destruct (linc _ _ _ r t); [|discriminate].
 destruct (linc_spec 1 0 0 r E (2^32)) as (b'&_&Hw&M);
   change (sz 1) with 1 in *; change (sz 0) with 0 in *;try lia;try exact I;try (eapply dk_le; [exact B|lia]).
 intros G. destruct (okn_spec _ _ Hw _ G) as [K <-].
 rewrite Bp_0 in M,D. cbn [dv] in M,D. split;[exact K|lia].
Qed.

Theorem clc_spec m q a b k x y : cv a x -> cv b y -> cv (clc m q a b k) (sz m * Bp (sz q) * x + y + sz k).
Proof.
  destruct a as [ta|]; [|intros; exact I]. destruct b as [tb|]; [|intros; exact I].
  intros [A2 A3] [B2 B3]. unfold clc.
  destruct (grd m q k) eqn:G; [|exact I]. unfold grd in G. cb.
  change (sz (-2147483648)) with (-2^31) in G. change (sz 2147483648) with 2^31 in G. change (sz 0) with 0 in G.
  change (sz (-1099511627776)) with (-1099511627776) in G. change (sz 1099511627776) with 1099511627776 in G.
  repeat match type of G with
  | context [Z.leb ?x ?y] => destruct (Z.leb_spec x y); [|discriminate]
  | context [Z.ltb ?x ?y] => destruct (Z.ltb_spec x y); [|discriminate] end.
  assert (sz (k*9)%sint63=sz k*9) as R by (rewrite s_mul;change (sz 9) with 9;lia).
  destruct (linc_spec m q (k*9) ta tb (2^31+sz q)) as (h&_&W&V);
    try lia;try (eapply dk_le; [apply dw_dk;exact A2 || exact B2|lia]).
  eapply put;[exact W|]. rewrite V,R,A3,B3. ring.
Qed.

Ltac s0 := change (sz 0) with 0 in *; change (sz 1) with 1 in *; change (sz 2) with 2 in *; change (sz 3) with 3 in *; change (sz 9) with 9 in *.

Lemma ci_spec k : cv (ci k) (sz k).
Proof.
  pose proof (clc_spec 1 0 c0' c0' k 0 0) as H. s0. rewrite Bp_0 in H.
  replace (1 * 1 * 0 + 0 + sz k) with (sz k) in H by ring. apply H; (split; [exact I|reflexivity]).
Qed.
Lemma c0_spec : cv c0' 0.
Proof. split; [exact I|reflexivity]. Qed.

Lemma dw_bound t : forall h, dw h t -> 0 <= h -> - 2^29 * (Bp h - 1) <= 1073741823 * dv t <= 536870911 * (Bp h - 1).
Proof.
  induction t as [|p c r IH]; intros h Hw Hh; cbn [dv].
  - pose proof (Bp_pos h Hh). lia.
  - destruct Hw as (W1&W2&W3&W4). specialize (IH _ W4 ltac:(lia)).
    pose proof (Bp_pos (sz p) ltac:(lia)) as P1. pose proof (Bp_mono (sz p) h ltac:(lia)) as P2.
    assert (sz c * Bp (sz p) <= 536870911 * Bp (sz p)) by (apply Z.mul_le_mono_nonneg_r; lia).
    assert (- 2^29 * Bp (sz p) <= sz c * Bp (sz p)) by (apply Z.mul_le_mono_nonneg_r; lia). lia.
Qed.
Lemma dw_sign h p c r : dw h (D p c r) -> (sz c < 0 -> dv (D p c r) < 0) /\ (0 <= sz c -> 1073741823 * dv (D p c r) >= 536870911 * Bp (sz p)).
Proof.
  intros (W1&W2&W3&W4). pose proof (dw_bound _ _ W4 ltac:(lia)) as Hb. pose proof (Bp_pos (sz p) ltac:(lia)) as P1.
  cbn [dv]. split; intros Hc.
  - assert (sz c * Bp (sz p) <= (-1) * Bp (sz p)) by (apply Z.mul_le_mono_nonneg_r; lia). lia.
  - assert (1 * Bp (sz p) <= sz c * Bp (sz p)) by (apply Z.mul_le_mono_nonneg_r; lia). lia.
Qed.

Definition cmpP (o : option comparison) (x y : Z) : Prop :=
  match o with Some Eq => x = y | Some Lt => x < y | Some Gt => y < x | None => True end.

Lemma csgn_spec a v : cv a v -> cmpP (csgn a) v 0.
Proof.
  destruct a as [t|]; [|intros; exact I]. intros [H2 H3].
  (destruct t as [|p c r]; [cbn [dv] in H3; cbn; lia|]; cbn [csgn]; cb; s0;
   pose proof (dw_sign _ _ _ _ H2) as [S1 S2]; pose proof H2 as [W1 _]; pose proof (Bp_pos (sz p) ltac:(lia));
   destruct (Z.ltb_spec (sz c) 0) as [K|K]; cbn [cmpP]; [specialize (S1 K)|specialize (S2 K)]; lia).
Qed.
Lemma isz_spec a v : isz a = true -> cv a v -> v = 0.
Proof.
  destruct a as [[|]|];try discriminate. intros _ [_ H]. cbn [dv] in H. lia.
Qed.
Lemma dw0 r : dw 0 r -> r = E.
Proof. destruct r; [reflexivity|]. intros [H _]. lia. Qed.
Lemma csmall_spec a v : cv a v -> match csmall a with Sm x => v = sz x | Big => 1000 < v | Bad => True end.
Proof.
  destruct a as [t|]; [|intros;exact I]. intros [W V].
  destruct t as [|p c r];[cbn [dv] in V;cbn [csmall];s0;lia|].
  cbn [csmall]. cb. s0. destruct (Z.eqb_spec (sz p) 0) as [E|E].
  - destruct W as (_&_&_&R). rewrite E in R. apply dw0 in R. subst r.
    cbn [dv] in V. rewrite E,Bp_0 in V.
    rewrite Sint63.div_spec by (right;s0;lia). s0.
    replace (sz c) with (v*9) by lia. symmetry. apply Z.quot_mul;lia.
  - destruct (Z.ltb_spec (sz c) 0);[exact I|].
    pose proof (dw_sign _ _ _ _ W) as [_ P]. specialize (P ltac:(lia)).
    pose proof (Bp_mono 0 (sz p) ltac:(destruct W as [W _];lia)) as B0. rewrite Bp_0 in B0. lia.
Qed.


(* ---- residues ---- *)
Lemma Bp108 p : 0 <= p -> Bp (p+1) mod 108 =
  if Z.eqb (p mod 3) 0 then 100 else if Z.eqb (p mod 3) 1 then 64 else 28.
Proof.
  revert p. apply natlike_ind; [reflexivity|].
  intros p Hp IH. rewrite <- Z.add_1_r, Bp_S by lia.
  rewrite <- Z.mul_mod_idemp_r, IH, Z.add_mod by lia.
  pose proof (Z.mod_pos_bound p 3 ltac:(lia)).
  assert (p mod 3 = 0 \/ p mod 3 = 1 \/ p mod 3 = 2) as [->|[->| ->]] by lia; reflexivity.
Qed.
Lemma weight_spec p : 0 <= sz p -> sz (weight p) = Bp (sz p) mod 108.
Proof.
  intros H. unfold weight. cb. s0. destruct (Z.eqb_spec (sz p) 0) as [->|L]; [reflexivity|].
  rewrite Sint63.mod_spec, s_sub by (s0; pose proof (sb p); lia). s0.
  rewrite Z.rem_mod_nonneg by lia. replace (Bp (sz p)) with (Bp (sz p-1+1)) by (f_equal;lia).
  rewrite Bp108 by lia. destruct (Z.eqb ((sz p-1) mod 3) 0); [|destruct (Z.eqb ((sz p-1) mod 3) 1)]; reflexivity.
Qed.
Lemma residue_spec t h : dw h t -> sz (residue t) = dv t mod 108.
Proof.
  revert h. induction t as [|p c r IH]; [reflexivity|]. intros h (Hp&Hc&_&Hr). cbn [residue dv].
  pose proof (weight_spec p ltac:(lia)) as W. specialize (IH _ Hr).
  pose proof (Z.mod_pos_bound (Bp (sz p)) 108 ltac:(lia)).
  pose proof (Z.mod_pos_bound (dv r) 108 ltac:(lia)).
  rewrite Sint63.mod_spec. change (sz 108) with 108.
  assert (sz (c * weight p + residue r)%sint63 = sz c * (Bp (sz p) mod 108) + dv r mod 108) as A
    by (rewrite s_add, s_mul, W, IH; [reflexivity|nia|rewrite s_mul;nia]).
  rewrite s_add; rewrite A; change (sz (H * 108)%sint63) with (2^29 * 108); [|nia].
  rewrite Z.rem_mod_nonneg, Z.mod_add by nia.
  rewrite Z.add_mod_idemp_r, (Z.add_mod (sz c * (_ mod _))), Z.mul_mod_idemp_r, <- Z.add_mod by lia. reflexivity.
Qed.
Lemma remc_spec m bad a v : 0 < sz m -> (sz m | 12) -> cv a v ->
  sz (remc m bad a) = sz bad \/ sz (remc m bad a) = v mod sz m.
Proof.
  destruct a as [t|]; [|intros;left;reflexivity]. intros M D [Ht V]. right.
  cbn [remc]. rewrite Sint63.mod_spec, Sint63.div_spec by (right;s0;lia). s0.
  rewrite (residue_spec _ _ Ht), V. change 108 with (12*9).
  rewrite Z.mul_mod_distr_r, Z.quot_mul by lia.
  rewrite Z.rem_mod_nonneg by (try assumption; apply Z.mod_pos_bound;lia).
  symmetry. apply Zmod_div_mod; assumption || lia.
Qed.

Lemma dec_spec t : forall t' h, dec t = Some t' -> dw h t -> dw (h - 1) t' /\ dv t = 2^30 * dv t'.
Proof.
  induction t as [|p c r IH]; intros t' h Ht Hw; cbn [dec] in Ht; [injection Ht as <-; split; [exact I|reflexivity]|].
  cb. s0. destruct (Z.eqb_spec (sz p) 0) as [Q|Q]; [discriminate Ht|]. destruct (dec r) as [r'|] eqn:Er; [|discriminate Ht]. injection Ht as <-.
  destruct Hw as (W1&W2&W3&W4). destruct (IH _ _ eq_refl W4) as [I1 I2].
  assert (sz (p - 1)%sint63 = sz p - 1) as Ep by (pose proof (sb p); apply s_sub; s0; lia).
  cbn [dw dv]. rewrite Ep. split; [repeat split; try lia; exact I1|]. rewrite I2. replace (Bp (sz p)) with (2^30 * Bp (sz p - 1)) by (rewrite <- Bp_S by lia; f_equal; lia). ring.
Qed.
Lemma cdiv3_spec a u : cv a (3*u) -> cv (cdiv3 a) u.
Proof.
 destruct a as [t|];[|intros;exact I]. intros [W V].
 destruct (cdiv3 _) as [b|] eqn:G;[|exact I].
 destruct (third _ _ W G) as [A B]. split;[exact A|lia].
Qed.
Section Env.
Variable Y : list BinNums.N.
Fixpoint nv (x:num) (v:Z) : Prop := match x with C c => cv c v
 | A i a c => (i<length Y)%nat /\ exists va vc, cv a va /\ nv c vc /\ v=va*Z.of_N (nth i Y 0%N)+vc end.
Lemma norm_spec i a c va vc : (i<length Y)%nat -> cv a va -> nv c vc ->
 nv (norm i a c) (va*Z.of_N (nth i Y 0%N)+vc).
Proof.
 intros I Ha Hc. unfold norm. destruct (isz a) eqn:E.
 - rewrite (isz_spec _ _ E Ha), Z.mul_0_l, Z.add_0_l. exact Hc.
 - split;[exact I|exists va,vc;auto].
Qed.
Lemma lc_spec m q x y k vx vy : nv x vx -> nv y vy -> nv (lc m q x y k) (sz m * Bp (sz q) * vx + vy + sz k).
Proof.
 revert y vx vy. induction x as [c|i a c A]; induction y as [d|j b d D];
   intros vx vy H K; cbn [lc].
 - apply clc_spec;assumption.
 - destruct K as (J&u&w&B&W&->). split;[exact J|]. exists u, (sz m*Bp (sz q)*vx+w+sz k).
   split;[exact B|]. split;[apply D;assumption|ring].
 - destruct H as (J&u&w&B&W&->).
   pose proof (norm_spec _ _ _ _ _ J (clc_spec m q _ _ 0 _ _ B c0_spec) (A _ _ _ W K)) as G.
   s0. match type of G with nv _ ?z => match goal with |- nv _ ?v => replace v with z by ring end end. exact G.
 - destruct (Nat.compare_spec i j) as [<-|_|_].
   + destruct H as (J&u&w&B&W&->), K as (_&r&t&F&T&->).
     pose proof (norm_spec _ _ _ _ _ J (clc_spec m q _ _ 0 _ _ B F) (A _ _ _ W T)) as G.
     s0. match type of G with nv _ ?z => match goal with |- nv _ ?v => replace v with z by ring end end. exact G.
   + destruct K as (J&u&w&B&W&->). split;[exact J|]. exists u,(sz m*Bp (sz q)*vx+w+sz k).
     split;[exact B|]. split;[apply D;assumption|ring].
   + destruct H as (J&u&w&B&W&->).
     pose proof (norm_spec _ _ _ _ _ J (clc_spec m q _ _ 0 _ _ B c0_spec) (A _ _ _ W K)) as G.
     s0. match type of G with nv _ ?z => match goal with |- nv _ ?v => replace v with z by ring end end. exact G.
Qed.
Lemma zero_spec : nv zero 0. Proof. exact c0_spec. Qed.
Lemma of_int_spec k : nv (of_int k) (sz k). Proof. apply ci_spec. Qed.
Lemma addk_spec a k v : nv a v -> nv (addk a k) (v + sz k).
Proof.
  intros H. unfold addk. cb. s0. destruct (Z.eqb_spec (sz k) 0) as [Q|Q]; [rewrite Q, Z.add_0_r; exact H|].
  pose proof (lc_spec 1 0 _ _ k _ _ H zero_spec) as G. s0. rewrite Bp_0 in G. replace (v + sz k) with (1 * 1 * v + 0 + sz k) by ring. exact G.
Qed.
Lemma lc1_spec x y k vx vy : nv x vx -> nv y vy -> nv (lc 1 0 x y k) (vx + vy + sz k).
Proof. intros H1 H2. pose proof (lc_spec 1 0 _ _ k _ _ H1 H2) as G. s0. rewrite Bp_0 in G. replace (vx + vy + sz k) with (1 * 1 * vx + vy + sz k) by ring. exact G. Qed.
Lemma nadd_spec x y vx vy : nv x vx -> nv y vy -> nv (nadd x y) (vx + vy).
Proof. intros H1 H2. pose proof (lc1_spec _ _ 0 _ _ H1 H2) as G. s0. rewrite Z.add_0_r in G. exact G. Qed.
Lemma lcm1_spec x y k vx vy : nv x vx -> nv y vy -> nv (lc (-1) 0 x y k) (vy - vx + sz k).
Proof. intros H1 H2. pose proof (lc_spec (-1) 0 _ _ k _ _ H1 H2) as G. change (sz (-1)) with (-1) in G. s0. rewrite Bp_0 in G. replace (vy - vx + sz k) with (-1 * 1 * vx + vy + sz k) by ring. exact G. Qed.
Lemma nsub_spec x y vx vy : nv x vx -> nv y vy -> nv (nsub x y) (vx - vy).
Proof. intros H1 H2. pose proof (lcm1_spec _ _ 0 _ _ H2 H1) as G. s0. rewrite Z.add_0_r in G. exact G. Qed.
Lemma pow_spec n : 0 <= sz n < 1099511627776 -> sz (1 << (Sint63.rem n 30))%sint63 * Bp (sz (Sint63.div n 30)) = 2 ^ sz n.
Proof.
  intros Hn. assert (sz (Sint63.rem n 30) = sz n mod 30) as E1.
  { rewrite Sint63.mod_spec. change (sz 30%sint63) with 30. apply Z.rem_mod_nonneg; lia. }
  assert (sz (Sint63.div n 30) = sz n / 30) as E2.
  { rewrite Sint63.div_spec by (right; change (sz 30%sint63) with 30; lia). change (sz 30%sint63) with 30. apply Z.quot_div_nonneg; lia. }
  pose proof (Z.mod_pos_bound (sz n) 30 ltac:(lia)) as B1. pose proof (Z.div_mod (sz n) 30 ltac:(lia)) as B2. pose proof (Z.div_pos (sz n) 30 ltac:(lia) ltac:(lia)) as B3.
  assert (Uint63.to_Z (Sint63.rem n 30) = sz n mod 30) as E3 by (rewrite phi_s, E1; apply Z.mod_small; change wB with 9223372036854775808; lia).
  assert (2 ^ (sz n mod 30) <= 2 ^ 29) as B4 by (apply Z.pow_le_mono_r; lia). change (2 ^ 29) with 536870912 in B4.
  assert (0 < 2 ^ (sz n mod 30)) as B5 by (apply Z.pow_pos_nonneg; lia).
  assert (Uint63.to_Z (1 << (Sint63.rem n 30))%sint63 = 2 ^ (sz n mod 30)) as E4.
  { rewrite Uint63.lsl_spec, E3. change (Uint63.to_Z 1%sint63) with 1. rewrite Z.mul_1_l. apply Z.mod_small. change wB with 9223372036854775808. lia. }
  rewrite s_small by (rewrite E4; lia). rewrite E4, E2. unfold Bp. rewrite <- Z.pow_add_r by lia. f_equal. lia.
Qed.
Lemma sh_spec g a b k va vb : nv a va -> nv b vb -> 0 <= sz g -> nv (sh g a b k) (4 ^ sz g * va + vb + sz k).
Proof.
  intros Ha Hb Hg. unfold sh. cb. s0. change (sz 2147483648) with 2^31.
  destruct (Z.leb_spec 0 (sz g)); [|exact I]. destruct (Z.ltb_spec (sz g) 2^31); [|exact I].
  assert (sz (g + g)%sint63 = 2 * sz g) as E1 by (rewrite s_add; lia).
  pose proof (lc_spec (1 << (Sint63.rem (g+g) 30))%sint63 (Sint63.div (g+g) 30) _ _ k _ _ Ha Hb) as G.
  rewrite pow_spec, E1, Z.pow_mul_r in G by lia. exact G.
Qed.

Lemma nsgn_spec x v : nv x v -> cmpP (nsgn x) v 0.
Proof.
 revert v. induction x as [c|i a c IH];intro v;[apply csgn_spec|]. intros (_&u&w&A&C&->).
 pose proof (csgn_spec _ _ A). specialize (IH _ C).
 cbn [nsgn]. destruct (csgn a) as [[| |]|]; destruct (nsgn c) as [[| |]|]; cbn [cmpP] in *; try exact I; nia.
Qed.
Lemma nonneg_spec x v : nv x v -> nonneg x = true -> 0 <= v.
Proof.
 revert v. induction x as [c|i a c IH];intro v;cbn [nonneg].
 - intros H E. pose proof (csgn_spec _ _ H). destruct (csgn c) as [[| |]|];cbn [cmpP] in *;try discriminate;lia.
 - intros (_&u&w&A&C&->) E. pose proof (csgn_spec _ _ A).
   destruct (csgn a) as [[| |]|];try discriminate;specialize (IH _ C E);cbn [cmpP] in *;nia.
Qed.
Lemma ncmp_spec x y vx vy : nv x vx -> nv y vy -> cmpP (ncmp x y) vx vy.
Proof.
  intros Hx Hy. unfold ncmp. pose proof (nsgn_spec _ _ (nsub_spec _ _ _ _ Hx Hy)).
  destruct (nsgn _) as [[| |]|]; cbn [cmpP] in *; lia.
Qed.
Lemma remn_spec m bad x v : 0 < sz m -> (sz m | 12) -> sz bad <> 0 -> nv x v ->
  sz (remn m bad x) = sz bad \/ sz (remn m bad x) = v mod sz m.
Proof.
  intros M D B. revert v. induction x as [c|i a c IH];intro v; [apply remc_spec; assumption|].
  intros (_&u&z&Ha&Hc&->). cbn [remn]. rewrite !eq_c. s0.
  destruct (Z.eqb_spec (sz (remc m bad a)) 0); [|left;reflexivity].
  destruct (remc_spec _ bad _ _ M D Ha) as [E|E]; [lia|].
  destruct (IH _ Hc) as [G|G]; [left;exact G|right].
  assert (u mod sz m = 0) as U by lia. apply Z.mod_divide in U as [r ->]; [|lia].
  replace (r * sz m * Z.of_N (nth i Y 0%N) + z) with (z+r*Z.of_N (nth i Y 0%N)*sz m) by ring.
  rewrite Z.mod_add by lia. exact G.
Qed.
Lemma nmod2_spec x v : nv x v -> sz (nmod2 x) = 9 \/ sz (nmod2 x) = v mod 2.
Proof. unfold nmod2. apply (remn_spec 2 9); [reflexivity|exists 6;reflexivity|change (9 <> 0);lia]. Qed.
Lemma nmod3_spec x v : nv x v -> sz (nmod3 x) = 9 \/ sz (nmod3 x) = v mod 3.
Proof. unfold nmod3. apply (remn_spec 3 9); [reflexivity|exists 4;reflexivity|change (9 <> 0);lia]. Qed.
Lemma nmod12_spec x v : nv x v -> sz (nmod12 x) = 99 \/ sz (nmod12 x) = v mod 12.
Proof. unfold nmod12. apply (remn_spec 12 99); [reflexivity|exists 1;reflexivity|change (99 <> 0);lia]. Qed.

Lemma cdiv4_ex a b v : cdiv4 a = Some b -> cv a v -> exists u, v = 4 * u /\ cv b u.
Proof.
  intros Hb Ha.
  destruct a as [t|]; [|discriminate Hb]. cbn [cdiv4] in Hb. destruct Ha as [H2 H3].
  destruct (dec _) as [t'|] eqn:Et; [|discriminate Hb]. injection Hb as <-.
  destruct (linc_spec 268435456 0 0 t E 2^31) as (h&L1&L2&L3); change (sz 268435456) with 268435456 in *; s0; try lia; try exact I;
    try (eapply dk_le; [apply dw_dk, H2|lia]).
  destruct (dec_spec _ _ _ Et L2) as [D1 D2]. rewrite D2, Bp_0, H3 in L3. cbn [dv] in L3.
  exists (dv t'-2*v). split;[lia|eapply put;[exact D1|lia]].
Qed.
Lemma ndiv4_spec x y v : ndiv4 x = Some y -> nv x v -> exists u, v = 4 * u /\ nv y u.
Proof.
  revert y v. induction x as [c|i a c IH];intros y v; cbn [ndiv4]; intros Hy Hx.
  - destruct (cdiv4 c) as [c'|] eqn:Ec; [|discriminate Hy]. injection Hy as <-. eapply cdiv4_ex; eassumption.
  - destruct (cdiv4 a) as [a'|] eqn:Ea; [|discriminate Hy]. destruct (ndiv4 c) as [c'|] eqn:Ec; [|discriminate Hy].
    injection Hy as <-. destruct Hx as (J&va&vc&Ha&Hc&->).
    destruct (cdiv4_ex _ _ _ Ea Ha) as (ua&->&Ua). destruct (IH _ _ eq_refl Hc) as (uc&->&Uc).
    exists (ua * Z.of_N (nth i Y 0%N) + uc). split; [ring|]. apply norm_spec; assumption.
Qed.
Lemma ndiv3_spec x v : nv x v -> sz (nmod3 x) = 0 -> exists u, v = 3 * u /\ nv (ndiv3 x) u.
Proof.
  assert (forall c vc, cv c vc -> sz (remc 3 9 c) = 0 -> exists u, vc = 3 * u /\ cv (cdiv3 c) u) as G.
  { intros c vc Hc H. destruct (remc_spec 3 9 _ _ ltac:(reflexivity) ltac:(exists 4;reflexivity) Hc) as [Q|Q]; s0; [lia|]. exists (vc / 3). pose proof (Z.div_mod vc 3 ltac:(lia)) as DM.
    assert (vc = 3 * (vc / 3)) as E1 by lia. split; [exact E1|]. apply cdiv3_spec. rewrite <- E1. exact Hc. }
  revert v. induction x as [c|i a c IH];intro v; cbn [nmod3 remn ndiv3]; [apply G|]. intros (J&va&vc&Ha&Hc&->). cb. s0.
  destruct (Z.eqb_spec (sz (remc 3 9 a)) 0) as [Q1|Q1]; [|s0; lia]. intros Q3.
  destruct (G _ _ Ha Q1) as (ua&->&Ua). destruct (IH _ Hc Q3) as (uc&->&Uc).
  exists (ua * Z.of_N (nth i Y 0%N) + uc). split; [ring|]. apply norm_spec; assumption.
Qed.
Lemma nsmall_spec x v : nv x v -> match nsmall x with Sm n => v = sz n | Big => 1000 < v | Bad => True end.
Proof.
  destruct x as [c|i a c]; [apply csmall_spec|]. intros H. cbn [nsmall].
  pose proof (nsgn_spec _ _ (addk_spec _ (-1000) _ H)) as G. change (sz (-1000)) with (-1000) in G.
  destruct (nsgn _) as [[| |]|]; cbn [cmpP] in G; try exact I. lia.
Qed.
End Env.
End Num.

Module Visit.
Import Individual62.
Import List Arith ZArith Lia Bool. Import ListNotations.
Import Word Splice Mach.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Local Open Scope Z_scope.
Notation "c -->* c'" := (c -[ tm ]->* c') (at level 40).

(* ---- the orbit of one word ---- *)
Definition e1 (w : word) : Z := Z.of_nat (Word.eps w).
Definition okst (w : word) : Prop :=
  a_w (act w) <> [] /\ (a_pass (act w) = true -> a_take (act w) = false) /\
  2 * Z.of_nat (a_out (act w)) + e1 (a_w (act w)) = 1 + e1 w /\ check_digit w = true.
Fixpoint wn (w : word) (n : nat) : word := match n with O => w | S n => a_w (act (wn w n)) end.
Definition bz (b : bool) : Z := if b then 1 else 0.
Fixpoint Pn (w : word) (n : nat) : Z := match n with O => 0 | S n => Pn w n + bz (a_pass (act (wn w n))) end.
Fixpoint Tn (w : word) (n : nat) : Z := match n with O => 0 | S n => Tn w n + bz (a_take (act (wn w n))) end.

Lemma e1_01 w : 0 <= e1 w <= 1.
Proof. unfold e1, Word.eps. destruct (Nat.eqb _ _); cbn; lia. Qed.

(* ---- items: word sw at right clock sr, left clock sl, twice the gap plus e of the left word sc ---- *)
Record sit := SI { sw : word; sr : Z; sl : Z; sc : Z }.
Definition ix (i : sit) (r : Z) : nat := Z.to_nat (r - sr i).
Definition wat i r := wn (sw i) (ix i r).
Definition lat i r := sl i + Pn (sw i) (ix i r).
Definition cat i r := sc i + Pn (sw i) (ix i r) - 2 * Tn (sw i) (ix i r).
Definition psat i r := a_pass (act (wat i r)).
Definition tkat i r := a_take (act (wat i r)).
Definition good i := forall n, okst (wn (sw i) n).

Lemma ix_S i r : sr i <= r -> ix i (r + 1) = S (ix i r).
Proof. unfold ix. lia. Qed.
Lemma wat_S i r : sr i <= r -> wat i (r + 1) = a_w (act (wat i r)).
Proof. intros H. unfold wat. rewrite ix_S by exact H. reflexivity. Qed.
Lemma lat_S i r : sr i <= r -> lat i (r + 1) = lat i r + bz (psat i r).
Proof. intros H. unfold lat, psat, wat. rewrite ix_S by exact H. cbn [Pn]. lia. Qed.
Lemma cat_S i r : sr i <= r -> cat i (r + 1) = cat i r + bz (psat i r) - 2 * bz (tkat i r).
Proof. intros H. unfold cat, psat, tkat, wat. rewrite ix_S by exact H. cbn [Pn Tn]. lia. Qed.

(* ---- lists of items, right to left ---- *)
Fixpoint L (its : list sit) (x : Z) : Z := match its with [] => x | i :: t => L t (lat i x) end.
Fixpoint pas (its : list sit) (x : Z) : bool := match its with [] => true | i :: t => psat i x && pas t (lat i x) end.
Fixpoint badl (its : list sit) (x : Z) : bool :=
  match its with [] => false | i :: t => (tkat i x && (cat i x <=? 1)) || (psat i x && badl t (lat i x)) end.
Fixpoint Rdy (its : list sit) (x : Z) : Prop := match its with [] => True | i :: t => sr i <= x /\ good i /\ Rdy t (lat i x) end.
Definition PassAt its x y := pas its x = true /\ L its x = y.

Lemma L_app a b x : L (a ++ b) x = L b (L a x).
Proof. revert x. induction a as [|i a IH]; intros x; cbn; [reflexivity|apply IH]. Qed.
Lemma pas_app a b x : pas (a ++ b) x = pas a x && pas b (L a x).
Proof. revert x. induction a as [|i a IH]; intros x; cbn; [reflexivity|]. rewrite IH, andb_assoc. reflexivity. Qed.
Lemma badl_app a b x : badl (a ++ b) x = badl a x || (pas a x && badl b (L a x)).
Proof.
  revert x. induction a as [|i a IH]; intros x; cbn; [reflexivity|]. rewrite IH.
  destruct (tkat i x && (cat i x <=? 1)), (psat i x), (badl a (lat i x)), (pas a (lat i x)); reflexivity.
Qed.
Lemma Rdy_app a b x : Rdy (a ++ b) x <-> Rdy a x /\ Rdy b (L a x).
Proof. revert x. induction a as [|i a IH]; intros x; cbn; [tauto|]. rewrite IH. tauto. Qed.

Lemma L_S its : forall x, Rdy its x -> L its (x + 1) = L its x + bz (pas its x) /\ Rdy its (x + 1).
Proof.
  induction its as [|i t IH]; intros x H; cbn [L pas Rdy bz]; [split; [lia|exact I]|].
  destruct H as (H1&H2&H3). rewrite lat_S by exact H1. destruct (psat i x); cbn [bz andb].
  - destruct (IH _ H3) as [E R]. split; [exact E|]. split; [lia|]. split; [exact H2|exact R].
  - rewrite !Z.add_0_r. split; [reflexivity|]. split; [lia|]. split; assumption.
Qed.
(* Before birth, ix is clamped at zero, so monotonicity needs no readiness hypothesis. *)
Lemma lat_mono i x y : x <= y -> lat i x <= lat i y.
Proof.
 intro H. unfold lat. apply Z.add_le_mono_l. assert ((ix i x <= ix i y)%nat) by (unfold ix;lia).
 induction H0;[lia|]. cbn [Pn]. destruct (a_pass _);cbn [bz];lia.
Qed.
Lemma L_mono its : forall x y, x <= y -> L its x <= L its y.
Proof. induction its;intros x y H;cbn [L];[exact H|apply IHits,lat_mono,H]. Qed.
Lemma L_adv its : forall x y, Rdy its x -> x <= y -> Rdy its y.
Proof.
 induction its;intros x y H X;[constructor|]. destruct H as (A&B&C).
 split;[lia|]. split;[assumption|]. eapply IHits;[exact C|apply lat_mono,X].
Qed.
Lemma PA_after its x0 x y x' : Rdy its x0 -> x0 <= x -> PassAt its x y -> x < x' -> y < L its x'.
Proof.
  intros H Hx [P1 P2] Hl. destruct (L_S _ _ (L_adv _ _ _ H Hx)) as [E _]. rewrite P1, P2 in E. cbn [bz] in E.
  pose proof (L_mono its (x + 1) x' ltac:(lia)). lia.
Qed.
Lemma PA_le its x0 x y x' : Rdy its x0 -> x0 <= x -> x0 <= x' -> PassAt its x y -> (x' <= x <-> L its x' <= y).
Proof.
  intros H Hx Hx' HP. split; intros Hl.
  - destruct HP as [_ <-]. apply L_mono;lia.
  - destruct (Z.le_gt_cases x' x) as [|G]; [assumption|]. pose proof (PA_after _ _ _ _ _ H Hx HP G). lia.
Qed.
Lemma PA_unique its x0 x x' y : Rdy its x0 -> x0 <= x -> x0 <= x' -> PassAt its x y -> PassAt its x' y -> x = x'.
Proof.
  intros H Hx Hx' P1 P2. pose proof (proj2 (PA_le _ _ _ _ x' H Hx Hx' P1)) as A. pose proof (proj2 (PA_le _ _ _ _ x H Hx' Hx P2)) as B.
  destruct P1 as [_ E1], P2 as [_ E2]. lia.
Qed.
Lemma noPA its x0 y : Rdy its x0 -> L its x0 <= y -> (forall x, x0 <= x -> ~ PassAt its x y) -> forall x, x0 <= x -> L its x <= y.
Proof.
  intros H Hy HN x Hx. replace x with (x0 + Z.of_nat (Z.to_nat (x - x0))) by lia. induction (Z.to_nat (x - x0)) as [|n IH].
  - rewrite Z.add_0_r. exact Hy.
  - rewrite Nat2Z.inj_succ, <- Z.add_1_r, Z.add_assoc. set (z := x0 + Z.of_nat n) in *.
    destruct (L_S its z) as [E _]; [apply (L_adv its x0 z H); lia|]. rewrite E. destruct (pas its z) eqn:Ep; cbn [bz]; [|lia].
    destruct (Z.eq_dec (L its z) y) as [Q|Q]; [|lia]. exfalso. apply (HN z ltac:(lia)). split; assumption.
Qed.

(* ---- the words on the tape ---- *)
Definition lw (h : word) (r : list (nat * word)) : word := match r with [] => h | (_, w) :: _ => w end.
Fixpoint Rl (its : list sit) (x : Z) (h : word) (rws : list (nat * word)) : Prop :=
  match its, rws with
  | [], [] => True
  | i :: t, (g, w) :: r => sr i <= x /\ good i /\ w = wat i x /\ w <> [] /\ 2 * Z.of_nat g + e1 (lw h r) = cat i x /\ Rl t (lat i x) h r
  | _, _ => False
  end.
Lemma Rl_Rdy its : forall x h rws, Rl its x h rws -> Rdy its x.
Proof. induction its as [|i t IH]; intros x h rws H; [exact I|]. destruct rws as [|[g w] r]; [destruct H|]. destruct H as (H1&H2&_&_&_&H3). split; [exact H1|]. split; [exact H2|]. eapply IH; exact H3. Qed.

Lemma visit its : forall x h rws J, Rl its x h rws -> badl its x = false ->
  if pas its x then
    match safe J h with
    | HStep J' h' o' t' => 2 * Z.of_nat o' + e1 h' = 1 + e1 h ->
        exists rws' o, sweep J h rws J' h' rws' o t' /\ Rl its (x + 1) h' rws' /\ 2 * Z.of_nat o + e1 (lw h' rws') = 1 + e1 (lw h rws)
    | HHalt => stopped J h rws
    | HFail => True end
  else exists rws' o, sweep J h rws J h rws' o true /\ Rl its (x + 1) h rws' /\ 2 * Z.of_nat o + e1 (lw h rws') = 1 + e1 (lw h rws).
Proof.
  induction its as [|i t IH]; intros x h rws J HR HB.
  - destruct rws; [|contradiction]. cbn [pas].
    destruct (safe J h) as [J' h' o' t'| |] eqn:A; [|apply stop0,A|exact I].
    intros He. exists (@nil (nat*word)), o'. split; [apply turn_head,A|]. split; [exact I|exact He].
  - destruct rws as [|[g w] r]; [destruct HR|]. destruct HR as (H1&H2&Hw&Hne&Hg&H3).
    cbn [pas badl] in *.
    pose proof (H2 (ix i x)) as (G1&G2&G3&G4). fold (wat i x) in G1, G2, G3, G4.
    rewrite <- Hw in G1, G2, G3, G4. apply digit_ok in G4. cbv zeta in G4.
    assert (psat i x = a_pass (act w)) as Ep by (unfold psat; rewrite <- Hw; reflexivity).
    assert (tkat i x = a_take (act w)) as Et by (unfold tkat; rewrite <- Hw; reflexivity).
    pose proof (wat_S i x H1) as Ew. rewrite <- Hw in Ew. pose proof (lat_S i x H1) as El. pose proof (cat_S i x H1) as Ec.
    rewrite Ep, Et in *. apply orb_false_iff in HB as [B1 B2].
    destruct (a_pass (act w)) eqn:Epp; cbn [andb bz] in *.
    + rewrite (G2 eq_refl) in Ec. cbn [bz] in Ec. specialize (IH (lat i x) h r J H3 B2).
      destruct G4 as (Eo&Gp&Gc). rewrite Eo in G3.
      destruct (pas t (lat i x)).
      * destruct (safe J h) as [J' h' o' t'| |]; [|apply stop1; assumption|exact I].
        intros He. destruct (IH He) as (s&o&V1&V2&V3).
        eexists _, _. split; [eapply sweep_pass; [exact Gp|exact V1]|]. split; [|exact G3].
        cbn [Rl]. rewrite El, Ew. fields; lia.
      * destruct IH as (s&o&V1&V2&V3).
        eexists _, _. split; [eapply sweep_pass; [exact Gp|exact V1]|]. split; [|exact G3].
        cbn [Rl]. rewrite El, Ew. fields; lia.
    + rewrite Z.add_0_r in El. destruct (a_take (act w)) eqn:Ett; cbn [andb bz] in *.
      * apply Z.leb_gt in B1. pose proof (e1_01 (lw h r)). destruct g as [|g']; [lia|].
        eexists _, _. split; [apply (sweep_stop _ _ _ g' _ _ _ true G4)|]. split; [|exact G3].
        cbn [Rl]. rewrite El, Ew. fields; lia.
      * eexists _, _. split; [apply (sweep_stop _ _ _ g _ _ _ false G4)|]. split; [|exact G3].
        cbn [Rl]. rewrite El, Ew. fields; lia.
Qed.
(* ---- the head between two exposures ---- *)
Fixpoint hsteps (n : nat) (J : bool) (w : word) (J' : bool) (w' : word) : Prop :=
  match n with O => J' = J /\ w' = w
  | S n => exists J1 w1 o, safe J w = HStep J1 w1 o true /\ 2 * Z.of_nat o + e1 w1 = 1 + e1 w /\ hsteps n J1 w1 J' w' end.
Definition hend (J : bool) (w : word) (halt : bool) : Prop :=
  if halt then safe J w = HHalt else exists J1 w1 o, safe J w = HStep J1 w1 o false /\ 2 * Z.of_nat o + e1 w1 = 1 + e1 w.
Lemma hsteps_snoc n : forall J w J1 w1 J2 w2 o, hsteps n J w J1 w1 -> safe J1 w1 = HStep J2 w2 o true -> 2 * Z.of_nat o + e1 w2 = 1 + e1 w1 -> hsteps (S n) J w J2 w2.
Proof.
  induction n as [|n IH]; intros J w J1 w1 J2 w2 o H A E.
  - destruct H as [-> ->]. exists J2, w2, o. fields. split; reflexivity.
  - destruct H as (J3&w3&o3&A3&E3&H). exists J3, w3, o3. fields. eapply IH; eassumption.
Qed.
Record hsem := HM { mj : bool; mw : word; m0 : Z; mt : Z; mh : bool }.
Definition HS (m : hsem) (J : bool) (w : word) (h : Z) : Prop :=
  m0 m <= h <= mt m /\ hsteps (Z.to_nat (h - m0 m)) (mj m) (mw m) J w /\
  exists Je we, hsteps (Z.to_nat (mt m - h)) J w Je we /\ hend Je we (mh m).

(* ---- a tape state seen at time x ---- *)
Definition Live (v : VS) (its : list sit) (x : Z) : Prop :=
  okV v /\ Rl its x (vh v) (rev (vws v)) /\ 2 * Z.of_nat (vge v) + e1 (lw (vh v) (rev (vws v))) = x.

Lemma vis_quiet v its x : Live v its x -> vt v = true -> badl its x = false -> pas its x = false ->
  exists v', cfgV v -->* cfgV v' /\ Live v' its (x + 1) /\ vt v' = true /\ vJ v' = vJ v /\ vh v' = vh v.
Proof.
  intros (Hok&HR&Hg) Ht HB HP.
  pose proof (visit its x (vh v) (rev (vws v)) (vJ v) HR HB) as V. rewrite HP in V.
  destruct V as (rws'&o&V1&V2&V3).
  destruct (sweep_root _ _ _ _ _ _ Ht V1) as [S1 S2]. eexists. split; [exact S1|]. unfold Live. cbn [vt vJ vh vws vge]. rewrite rev_involutive.
  split; [split; [exact S2|split; [exact V2|lia]]|]. auto.
Qed.
Lemma vis_head v its x J' h' o' t' : Live v its x -> vt v = true -> badl its x = false -> pas its x = true ->
  safe (vJ v) (vh v) = HStep J' h' o' t' -> 2 * Z.of_nat o' + e1 h' = 1 + e1 (vh v) ->
  exists v', cfgV v -->* cfgV v' /\ Live v' its (x + 1) /\ vt v' = t' /\ vJ v' = J' /\ vh v' = h'.
Proof.
  intros (Hok&HR&Hg) Ht HB HP HA He.
  pose proof (visit its x (vh v) (rev (vws v)) (vJ v) HR HB) as V. rewrite HP, HA in V.
  destruct (V He) as (rws'&o&V1&V2&V3).
  destruct (sweep_root _ _ _ _ _ _ Ht V1) as [S1 S2]. eexists. split; [exact S1|]. unfold Live. cbn [vt vJ vh vws vge]. rewrite rev_involutive.
  split; [split; [exact S2|split; [exact V2|lia]]|]. auto.
Qed.

Theorem advance n : forall v its x m, Live v its x -> vt v = true -> HS m (vJ v) (vh v) (L its x) ->
  (forall y, x <= y < x + Z.of_nat n -> badl its y = false /\ ~ PassAt its y (mt m)) ->
  exists v', cfgV v -->* cfgV v' /\ Live v' its (x + Z.of_nat n) /\ vt v' = true /\ HS m (vJ v') (vh v') (L its (x + Z.of_nat n)).
Proof.
  induction n as [|n IH]; intros v its x m HL Ht HH Hq.
  - exists v. rewrite Z.add_0_r. split; [apply evstep_refl|]. auto.
  - destruct (Hq x ltac:(lia)) as [HB HN]. pose proof HL as (_&HR&_). destruct (L_S its x (Rl_Rdy _ _ _ _ HR)) as [EL _].
    assert (exists v1, cfgV v -->* cfgV v1 /\ Live v1 its (x + 1) /\ vt v1 = true /\ HS m (vJ v1) (vh v1) (L its (x + 1))) as (v1&S1&L1&T1&H1).
    { destruct (pas its x) eqn:HP; cbn [bz] in EL.
      - destruct HH as (B0&HA&Je&we&HE&HX). assert (L its x <> mt m) as Hne by (intros Q; apply HN; split; assumption).
        replace (Z.to_nat (mt m - L its x)) with (S (Z.to_nat (mt m - L its (x + 1)))) in HE by lia. destruct HE as (J1&w1&o&A1&E1&HE).
        destruct (vis_head v its x _ _ _ _ HL Ht HB HP A1 E1) as (v1&S1&L1&T1&Q1&Q2). exists v1. split; [exact S1|]. split; [exact L1|]. split; [exact T1|].
        rewrite Q1, Q2. split; [lia|]. split; [|exists Je, we; split; assumption].
        replace (Z.to_nat (L its (x + 1) - m0 m)) with (S (Z.to_nat (L its x - m0 m))) by lia. eapply hsteps_snoc; eassumption.
      - destruct (vis_quiet v its x HL Ht HB HP) as (v1&S1&L1&T1&Q1&Q2). exists v1. rewrite Q1, Q2, EL, Z.add_0_r. auto. }
    destruct (IH v1 its (x + 1) m L1 T1 H1) as (v2&S2&L2&T2&H2); [intros y Hy; apply Hq; lia|].
    exists v2. replace (x + Z.of_nat (S n)) with (x + 1 + Z.of_nat n) by lia. split; [eapply evstep_trans; eassumption|]. auto.
Qed.
End Visit.

Module Prof.
Import List Arith ZArith Znumtheory Lia Bool PrimInt63 Uint63 Sint63. Import ListNotations.
Import Word Mach Num Visit.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Local Open Scope Z_scope.

(* ---- orbits ---- *)
Lemma wn_add w n m : wn w (n + m) = wn (wn w n) m.
Proof. induction m as [|m IH]; [rewrite Nat.add_0_r; reflexivity|]. rewrite Nat.add_succ_r. cbn [wn]. rewrite IH. reflexivity. Qed.
Lemma Pn_add w n m : Pn w (n + m) = Pn w n + Pn (wn w n) m.
Proof. induction m as [|m IH]; [rewrite Nat.add_0_r; cbn; lia|]. rewrite Nat.add_succ_r. cbn [Pn]. rewrite IH, wn_add. lia. Qed.
Lemma Tn_add w n m : Tn w (n + m) = Tn w n + Tn (wn w n) m.
Proof. induction m as [|m IH]; [rewrite Nat.add_0_r; cbn; lia|]. rewrite Nat.add_succ_r. cbn [Tn]. rewrite IH, wn_add. lia. Qed.

(* the three periodic families: orbits of 2, 9 and 5226 *)
Definition fper (F : nat) : nat := match F with O => 12 | S O => 4 | _ => 6 end.
Definition f0 (F : nat) : word := match F with O => [2] | S O => [9] | _ => [5;2;2;6] end%nat.
Definition fP (F : nat) : Z := match F with O => 3 | S O => 1 | _ => 0 end.
Definition fT (F : nat) : Z := match F with O => 3 | S O => 1 | _ => 1 end.
Lemma f0_per F : wn (f0 F) (fper F) = f0 F /\ Pn (f0 F) (fper F) = fP F /\ Tn (f0 F) (fper F) = fT F.
Proof. destruct F as [|[|F]]; vm_compute; auto. Qed.
Lemma f0_q F q a : wn (f0 F) (fper F * q + a) = wn (f0 F) a /\ Pn (f0 F) (fper F * q + a) = fP F * Z.of_nat q + Pn (f0 F) a /\
  Tn (f0 F) (fper F * q + a) = fT F * Z.of_nat q + Tn (f0 F) a.
Proof.
  destruct (f0_per F) as (H1&H2&H3). induction q as [|q (I1&I2&I3)].
  - rewrite Nat.mul_0_r. cbn [Nat.add Z.of_nat]. rewrite !Z.mul_0_r. auto.
  - replace (fper F * S q + a)%nat with (fper F + (fper F * q + a))%nat by lia. rewrite wn_add, Pn_add, Tn_add, H1, H2, H3, I1, I2, I3. split; [reflexivity|]. split; lia.
Qed.
Lemma fsplit F u : exists q a, u = (fper F * q + a)%nat /\ (a < fper F)%nat.
Proof. exists (u / fper F)%nat, (u mod fper F)%nat. assert (fper F <> 0)%nat by (destruct F as [|[|F]]; discriminate). split; [apply Nat.div_mod; assumption|apply Nat.mod_upper_bound; assumption]. Qed.

Definition okb (w : word) : bool :=
  match a_w (act w) with [] => false | _ => true end && negb (a_pass (act w) && a_take (act w)) &&
  Nat.eqb (2 * a_out (act w) + Word.eps (a_w (act w))) (1 + Word.eps w) && check_digit w.
Lemma okb_ok w : okb w = true -> okst w.
Proof.
  unfold okb, okst, e1. intros H. apply andb_prop in H as [H H4]. apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2]. apply Nat.eqb_eq in H3.
  split; [intros E; rewrite E in H1; discriminate|]. split; [|split; [lia|exact H4]]. intros E. rewrite E in H2. destruct (a_take (act w)); [discriminate|reflexivity].
Qed.
Lemma f0_ok F u : okst (wn (f0 F) u).
Proof.
  destruct (fsplit F u) as (q&a&->&Ha). rewrite (proj1 (f0_q F q a)). apply okb_ok.
  assert (forallb (fun a => okb (wn (f0 F) a)) (seq 0 (fper F)) = true) as G by (destruct F as [|[|F]]; vm_compute; reflexivity).
  rewrite forallb_forall in G. apply (G a). apply in_seq. lia.
Qed.

(* ---- small facts on machine integers ---- *)
Lemma nthi_spec {X} (l : list X) : forall n d, 0 <= sz n -> nthi l n d = nth (Z.to_nat (sz n)) l d.
Proof.
  induction l as [|x l IH]; intros n d H; cbn [nthi]; [destruct (Z.to_nat (sz n)); reflexivity|]. cb. s0.
  destruct (Z.eqb_spec (sz n) 0) as [Q|Q]; [rewrite Q; reflexivity|]. pose proof (sb n).
  assert (sz (n - 1)%sint63 = sz n - 1) as E by (apply s_sub; s0; lia). rewrite IH by lia. rewrite E.
  replace (Z.to_nat (sz n)) with (S (Z.to_nat (sz n - 1))) by lia. reflexivity.
Qed.
(* ---- the table entry of a word ---- *)
Lemma weq_ok a : forall b, weq a b = true -> a = b.
Proof. induction a as [|x a IH]; destruct b as [|y b]; cbn; try discriminate; [reflexivity|]. destruct (Nat.eqb_spec x y); [|discriminate]. intros H. subst. f_equal. apply IH, H. Qed.
Definition gate F : Z := match F with O => 6 | S O => 1 | _ => 2 end.
Definition room_ok w N F (t : int*int) :=
 let n:=sz (fst t) in let b:=sz (snd t) in
 (0 <=? n) &&
 (negb (n =? Z.of_nat N+5) || (negb (b =? -1000) && (gate F <=? b+Pn w N-2*Tn w N))) &&
 forallb (fun k => if a_take (act (wn w k)) then
  negb (b =? -1000) && (2*Tn w k-Pn w k+2 <=? b) else true) (seq 0 (Z.to_nat n)).
Definition pst w (l : list orbit_row) n :=
  let h := nth n l missing in
  okb (wn w n) && weq (rw h) (wn w n) &&
  Z.eqb (sz (rp h)) (Pn w n) && Z.eqb (sz (rc h)) (Pn w n - 2 * Tn w n).
Definition rows w l N := forall n, (n < N)%nat -> let h := nth n l missing in
  okst (wn w n) /\ rw h = wn w n /\ sz (rp h) = Pn w n /\ sz (rc h) = Pn w n - 2 * Tn w n.
Lemma rows_ok w l N : forallb (pst w l) (seq 0 N) = true -> rows w l N.
Proof.
  rewrite forallb_forall. intros D n Hn. specialize (D n ltac:(apply in_seq; lia)). unfold pst in D.
  repeat rewrite Bool.andb_true_iff in D. destruct D as [[[A B] C] E].
  split; [apply okb_ok, A|]. split; [apply weq_ok,B|]. split; apply Z.eqb_eq; assumption.
Qed.
Definition pps (w : word) (p : prof) (k : nat) : bool :=
  let n := sz (nth k (passes p) 0%sint63) in
  Z.leb 0 n && Z.ltb n (sz (nu p)) && a_pass (act (wn w (Z.to_nat n))) && Z.eqb (Pn w (Z.to_nat n)) (Z.of_nat k).
Definition prof_ok (w : word) (p : prof) : bool :=
  let N := Z.to_nat (sz (nu p)) in let F := Z.to_nat (sz (fam p)) in
  (Z.leb 0 (sz (nu p)) && Z.leb (sz (nu p)) 1000 && Z.leb 0 (sz (fam p)) && Z.leb (sz (fam p)) 2) &&
  (weq (wn w N) (f0 F) && Z.eqb (sz (pP p)) (Pn w N) && Z.eqb (sz (pD p)) (Tn w N) && Z.leb (sz (pP p)) 1000 && Z.leb (sz (pD p)) 1000) &&
  (forallb (pst (f0 F) (wfam p)) (seq 0 (fper F)) && weq (firstw p) w) &&
  (forallb (pst w (steps p)) (seq 0 N) && forallb (pps w p) (seq 0 (Z.to_nat (sz (pP p)))) &&
   forallb (room_ok w N F) (takes p)).

Set Implicit Arguments.
Record PS (w : word) (p : prof) (N F : nat) : Prop := {
  p_nu : sz (nu p) = Z.of_nat N; p_N : Z.of_nat N <= 1000; p_f : sz (fam p) = Z.of_nat F; p_F : Z.of_nat F <= 2;
  p_w : wn w N = f0 F; p_P : sz (pP p) = Pn w N; p_D : sz (pD p) = Tn w N; p_Pb : 0 <= Pn w N <= 1000; p_Db : 0 <= Tn w N <= 1000;
  p_fam : rows (f0 F) (wfam p) (fper F); p_s0 : firstw p = w; p_st : rows w (steps p) N;
  p_ps : forall k, (Z.of_nat k < Pn w N) -> exists n, (n < N)%nat /\ sz (nth k (passes p) 0%sint63) = Z.of_nat n /\ a_pass (act (wn w n)) = true /\ Pn w n = Z.of_nat k;
  p_tk : forall t, In t (takes p) -> room_ok w N F t = true }.
Unset Implicit Arguments.

Lemma Pn_nn w n : 0 <= Pn w n. Proof. induction n; cbn [Pn]; [lia|]. destruct (a_pass _); cbn [bz]; lia. Qed.
Lemma Tn_nn w n : 0 <= Tn w n. Proof. induction n; cbn [Tn]; [lia|]. destruct (a_take _); cbn [bz]; lia. Qed.
Lemma prof_ok_PS w p : prof_ok w p = true -> exists N F, PS w p N F.
Proof.
  unfold prof_ok. set (N := Z.to_nat (sz (nu p))). set (F := Z.to_nat (sz (fam p))). intros H.
  rewrite !andb_true_iff,!Z.leb_le,!Z.eqb_eq in H.
  destruct H as [[[A B] C] [[D1 D2] D3]].
  destruct A as [[[A1 A2] A3] A4], B as [[[[B1 B2] B3] B4] B5], C as [C1 C2].
  pose proof (Pn_nn w N). pose proof (Tn_nn w N).
  exists N, F. constructor; cbn [wn]; try lia; try (apply weq_ok; assumption); try (apply rows_ok; assumption).
  - intros k Hk. rewrite forallb_forall in D2. specialize (D2 k ltac:(apply in_seq; lia)). unfold pps in D2.
    rewrite !andb_true_iff,Z.leb_le,Z.ltb_lt,Z.eqb_eq in D2. destruct D2 as [[[E1 E2] E3] E4].
    exists (Z.to_nat (sz (nth k (passes p) 0%sint63))). split; [lia|]. split; [lia|]. split; assumption.
  - rewrite forallb_forall in D3. exact D3.
Qed.

Section It.
Variables (w : word) (p : prof) (N F : nat).
Hypothesis HP : PS w p N F.
Lemma orb u : wn w (N + u) = wn (f0 F) u /\ Pn w (N + u) = Pn w N + Pn (f0 F) u /\ Tn w (N + u) = Tn w N + Tn (f0 F) u.
Proof. rewrite !wn_add, !Pn_add, !Tn_add, (p_w HP). split; [reflexivity|]. split; lia. Qed.
Lemma prof_good n : okst (wn w n).
Proof.
  destruct (Nat.lt_ge_cases n N) as [H|H]; [apply (p_st HP H)|]. replace n with (N + (n - N))%nat by lia.
  rewrite (proj1 (orb _)). apply f0_ok.
Qed.
End It.

Lemma tab_ok w p : get w = Some p -> exists N F, PS w p N F.
Proof.
  intro H. apply find_some in H as [I E]. apply weq_ok in E. subst w. apply prof_ok_PS.
  assert (forallb (fun t => prof_ok (firstw t) t) tab = true) as A by (vm_compute;reflexivity).
  rewrite forallb_forall in A. exact (A p I).
Qed.
End Prof.

(** * One item *)
Module Item.
Import List Arith ZArith Znumtheory Lia Bool PrimInt63 Uint63 Sint63. Import ListNotations.
Import Word Mach Num Visit Prof.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Local Open Scope Z_scope.
Ltac closed x := tryif (match x with context [?v] => is_var v end) then fail else idtac.
Ltac lit := repeat match goal with
  | |- context [Sint63.to_Z ?x] => closed x; let v := eval vm_compute in (Sint63.to_Z x) in progress change (Sint63.to_Z x) with v
  | H : context [Sint63.to_Z ?x] |- _ => closed x; let v := eval vm_compute in (Sint63.to_Z x) in progress change (Sint63.to_Z x) with v in H end.

Lemma fper_12 F : (fper F <= 12)%nat. Proof. destruct F as [|[|F]]; cbn; lia. Qed.

(* the families, phase by phase *)

Section Env.
Variable Y : list BinNums.N.
Notation nv := (Num.nv Y).

Set Implicit Arguments.
Record IT (it : item) (i : sit) (N F : nat) : Prop := {
  i_ps : PS (sw i) (ip it) N F;
  i_r : nv (r0 it) (sr i); i_l : nv (l0 it) (sl i); i_c : nv (Mach.c0 it) (sc i);
  i_rz : nv (rz it) (sr i + Z.of_nat N);
  i_lz : nv (lz it) (sl i + Pn (sw i) N);
  i_cz : nv (cz it) (sc i + Pn (sw i) N - 2 * Tn (sw i) N) }.
Unset Implicit Arguments.

Lemma nv_eq x v v' : nv x v -> v = v' -> nv x v'. Proof. intros H <-. exact H. Qed.

Lemma mkitem_IT p w vr vl vc r l c N F : PS w p N F -> nv r vr -> nv l vl -> nv c vc -> IT (mkitem p r l c) (SI w vr vl vc) N F.
Proof.
  intros HP Hr Hl Hc.
  pose proof (p_nu HP).
  pose proof (p_P HP) as EP. pose proof (p_D HP) as ED. pose proof (p_Pb HP). pose proof (p_Db HP).
  unfold mkitem. constructor; cbn [ip Mach.r0 l0 Mach.c0 rz lz cz sw sr sl sc Pn Tn Z.of_nat]; try assumption.
  - eapply nv_eq; [apply addk_spec, Hr|lia].
  - eapply nv_eq; [apply addk_spec, Hl|lia].
  - eapply nv_eq; [apply addk_spec, Hc|]. rewrite s_sub; rewrite s_mul; lit; lia.
Qed.

(* the orbit after the transient *)
Lemma late i p N F x : PS (sw i) p N F -> sr i + Z.of_nat N <= x ->
  exists u, x = sr i + Z.of_nat N + Z.of_nat u /\ wat i x = wn (f0 F) u /\
    lat i x = sl i + Pn (sw i) N + Pn (f0 F) u /\
    cat i x = sc i + Pn (sw i) N - 2 * Tn (sw i) N + Pn (f0 F) u - 2 * Tn (f0 F) u.
Proof.
  intros HP Hx. set (d := Z.to_nat (x - sr i - Z.of_nat N)). exists d. split; [lia|].
  assert (ix i x = (N + d)%nat) as E by (unfold ix; lia). unfold wat, lat, cat. rewrite E.
  destruct (orb _ _ _ _ HP d) as (H1&H2&H3). rewrite H1, H2, H3. split; [reflexivity|]. split; lia.
Qed.
Lemma win i x N : sr i <= x < sr i + Z.of_nat N -> exists n, (n < N)%nat /\ x = sr i + Z.of_nat n /\ ix i x = n.
Proof. intros H. exists (Z.to_nat (x - sr i)). unfold ix. lia. Qed.


Lemma state_ok it i N F r x w l c : IT it i N F -> nv r x -> sr i <= x -> state it r = Some (w, l, c) ->
  w = wat i x /\ nv l (lat i x) /\ nv c (cat i x).
Proof.
  intros HI Hr Hx. pose proof (i_ps HI) as HP. pose proof (p_nu HP) as En. pose proof (p_N HP) as BN.
  pose proof (p_f HP) as Ef. pose proof (p_F HP) as BF.
  unfold state. assert (sr i + Z.of_nat N <= x -> state_tail it r = Some (w, l, c) -> w = wat i x /\ nv l (lat i x) /\ nv c (cat i x)) as T.
  { clear Hx. intros Hx. destruct (late i _ N F x HP Hx) as (u&Eu&->&->&->). unfold state_tail.
    pose proof (nsub_spec Y _ _ _ _ Hr (i_rz HI)) as Hu'. set (un := nsub r (rz it)) in *.
    assert (nv un (Z.of_nat u)) as HU by (eapply nv_eq; [exact Hu'|lia]). clear Hu'.
    pose proof (i_lz HI) as HL. pose proof (i_cz HI) as HC.
    set (LZ := sl i + Pn (sw i) N) in *. set (CZ := sc i + Pn (sw i) N - 2 * Tn (sw i) N) in *.
    destruct (fsplit F u) as (q&b&->&Hb). destruct (f0_q F q b) as (->&->&->).
    pose proof (fper_12 F) as F12. destruct (p_fam HP Hb) as (_&W&P1&P2).
    set (m := period_of (fam (ip it))).
    assert (sz m = Z.of_nat (fper F)) as M.
    { unfold m, period_of. rewrite !eq_c, Ef. lit. destruct F as [|[|[|F]]]; try lia; reflexivity. }
    assert (0 < sz m /\ (sz m | 12)) as [P D].
    { rewrite M. destruct F as [|[|F]]; split; try (cbn; lia); [exists 1|exists 3|exists 2]; reflexivity. }
    pose proof (remn_spec Y m 99 _ _ P D ltac:(lit;lia) HU) as Q.
    set (a := remn m 99 un) in *. rewrite M in Q. lit.
    cbv zeta. rewrite !eq_c, Ef. lit. destruct (Z.eqb_spec (sz a) 99); [discriminate|].
    destruct Q as [Q|Q]; [lia|].
    assert (sz a = Z.of_nat b) as R by (rewrite Q; symmetry; apply Z.mod_unique with (q := Z.of_nat q); rewrite ?Nat2Z.inj_add, ?Nat2Z.inj_mul; lia).
    pose proof (addk_spec Y _ (0 - a)%sint63 _ HU) as HW. rewrite s_sub in HW by (lit;lia). lit.
    rewrite nthi_spec by lia. rewrite R, Nat2Z.id.
    destruct (Z.eqb_spec (Z.of_nat F) 2) as [F2|F2].
    - assert (F = 2%nat) by lia. subst F.
      destruct (Z.eqb_spec (sz (nmod3 (addk un (0-a)%sint63))) 0) as [S|S]; [|discriminate].
      destruct (ndiv3_spec Y _ _ HW S) as (z&Ez&Hz).
      intro E; injection E as <- <- <-. split; [exact W|]. cbn [fP fT fper] in *.
      split; eapply nv_eq; [apply addk_spec, HL|lia|apply addk_spec, nsub_spec; [exact HC|exact Hz]|lia].
    - destruct (ndiv4 (addk un (0-a)%sint63)) as [qn|] eqn:E4; [|discriminate].
      destruct (ndiv4_spec Y _ _ _ E4 HW) as (z&Ez&Hz).
      intro E; injection E as <- <- <-. split; [exact W|].
      assert (z = fP F * Z.of_nat q /\ fT F = fP F) as [-> ET] by
        (destruct F as [|[|F]]; cbn [fP fT fper] in *; lia).
      rewrite ET. split; eapply nv_eq; [apply lc1_spec; eassumption|lia|apply lcm1_spec; eassumption|lia]. }
  rewrite eq_c, En. lit. destruct (Z.eqb_spec (Z.of_nat N) 0) as [N0|N0]; [apply T; lia|].
  pose proof (nsmall_spec Y _ _ (nsub_spec Y _ _ _ _ Hr (i_r HI))) as SM.
  destruct (nsmall (nsub r (r0 it))) as [n| |]; [|apply T; lia|discriminate].
  rewrite le_c, En. destruct (Z.leb_spec (Z.of_nat N) (sz n)); [apply T; lia|]. rewrite lt_c. lit. destruct (Z.ltb_spec (sz n) 0); [lia|].
  cbv zeta. intros E. injection E as <- <- <-.
  assert (sz n = Z.of_nat (Z.to_nat (sz n))) as Ek by lia. set (k := Z.to_nat (sz n)) in *.
  destruct (p_st HP (n:=k) ltac:(lia)) as (_&S1&S2&S3).
  assert (ix i x = k) as Ei by (unfold ix; lia). unfold wat, lat, cat. rewrite Ei.
  rewrite nthi_spec by lia. rewrite Ek,Nat2Z.id. split; [exact S1|].
  split; eapply nv_eq; [apply addk_spec, (i_l HI)|lia|apply addk_spec, (i_c HI)|lia].
Qed.

(* At each take phase, one full period changes the gap by a fixed amount. *)
Definition safe_until F c z := forall u, a_take (act (wn (f0 F) u)) = true ->
  c+Pn (f0 F) u-2*Tn (f0 F) u <= 1 -> z <= Z.of_nat u.

Local Tactic Notation "phases" constr(f) integer(n) :=
  unfold safe_until; intros u; destruct (fsplit f u) as (q&a&->&A); destruct (f0_q f q a) as (->&->&->);
  cbn [fper fP fT] in *;
  do n (destruct a as [|a]; [intros T;try discriminate T;
    match goal with |- context [Pn ?w ?i] =>
      let p:=eval vm_compute in (Pn w i) in let t:=eval vm_compute in (Tn w i) in
      change (Pn w i) with p; change (Tn w i) with t end;lia |]);lia.
Lemma due0 c k : (k= -17 \/ c mod 3=0 /\ k= -11 \/ c mod 3=1 /\ k= -13) ->
  safe_until 0 c (4*c+k).
Proof. intros H. pose proof (Z.div_mod c 3 ltac:(lia)). phases (0%nat) 12. Qed.
Lemma due1 c : safe_until 1 c (4*c+2).
Proof. phases (1%nat) 4. Qed.
Lemma due2 c k : (k=1 \/ c mod 2=0 /\ k=4) -> safe_until 2 c (3*c+k).
Proof. intros H. pose proof (Z.div_mod c 2 ltac:(lia)). phases (2%nat) 6. Qed.

Lemma pass2 u : a_pass (act (wn (f0 2) u)) = false.
Proof.
  destruct (fsplit 2 u) as (q&b&->&Hb). rewrite (proj1 (f0_q 2 q b)). cbn [fper] in Hb. do 6 (destruct b as [|b]; [vm_compute; reflexivity|]). lia.
Qed.

(* Only the safety of the selected prefix matters, not maximality. *)
Definition quiet (i : sit) (lo hi : Z) : Prop := forall x, lo <= x < hi -> (tkat i x && (cat i x <=? 1)) = false.

Lemma prefix_ok it i N F n b : IT it i N F ->
 find (room (nsmall (Mach.c0 it))) (takes (ip it))=Some (n,b) ->
 0<=sz n /\ quiet i (sr i) (sr i+sz n) /\
 (sz n=Z.of_nat N+5 -> gate F <= sc i+Pn (sw i) N-2*Tn (sw i) N).
Proof.
 intros H E. apply find_some in E as [I R].
 pose proof (p_tk (i_ps H) _ I) as S.
 unfold room_ok in S. cbn [fst snd] in S.
 rewrite !andb_true_iff,orb_true_iff,!andb_true_iff, !negb_true_iff,!Z.eqb_neq,!Z.leb_le in S.
 destruct S as [[A Gate] B].
 assert (D:sz b <> -1000 -> sz b <= sc i).
 { intro D. pose proof (nsmall_spec Y _ _ (i_c H)) as G.
 unfold room in R. cbn [snd] in R. rewrite eq_c in R.
 change (sz (-1000)) with (-1000) in R. rewrite (proj2 (Z.eqb_neq _ _) D) in R.
 destruct (nsmall _) as [c| |];[| |discriminate];apply Sint63.leb_spec in R;
 change (sz 1000) with 1000 in *; lia. }
 split;[exact A|]. split;[|lia]. intros x Q.
 destruct (win i x (Z.to_nat (sz n)) ltac:(lia)) as (j&J&U&V).
 unfold tkat,wat,cat. rewrite V. rewrite forallb_forall in B.
 specialize (B j ltac:(apply in_seq;lia)).
 destruct (a_take _) eqn:T;[|reflexivity].
 rewrite andb_true_iff,negb_true_iff,Z.eqb_neq,Z.leb_le in B. cbn [andb]. apply Z.leb_gt;lia.
Qed.

Lemma own_ok it i N F d : IT it i N F -> own it = Some d -> exists dv, nv d dv /\ sr i <= dv /\ quiet i (sr i) dv.
Proof.
  intros HI. pose proof (i_ps HI) as HP.
  pose proof (p_f HP) as Ef. pose proof (p_F HP) as BF. pose proof (i_rz HI) as HR. pose proof (i_cz HI) as HC.
  set (RZ := sr i + Z.of_nat N) in *. set (CZ := sc i + Pn (sw i) N - 2 * Tn (sw i) N) in *.
  unfold own. intros E. destruct (find _ _) as [[n b]|] eqn:Er;[|discriminate].
  destruct (prefix_ok _ _ _ _ _ _ HI Er) as (B&W&U). pose proof (p_N HP).
  rewrite eq_c,s_add,(p_nu HP) in E by (rewrite (p_nu HP);lit;lia). lit.
  destruct (Z.eqb_spec (sz n) (Z.of_nat N + 5)) as [D|D].
  2:{ injection E as <-. eexists. split;[apply addk_spec,(i_r HI)|]. split;[lia|exact W]. }
  specialize (U D). fold CZ in U.
  assert (G:forall a k, Some (lc a 0 (cz it) (rz it) k)=Some d ->
    0 <= sz a*CZ+sz k -> safe_until F CZ (sz a*CZ+sz k) ->
    exists dv, nv d dv /\ sr i<=dv /\ quiet i (sr i) dv).
  { intros a k J V H. injection J as <-. eexists. split;[apply lc_spec;[exact HC|exact HR]|].
    lit. rewrite Bp_0. unfold RZ. split;[lia|]. intros x X.
    destruct (Z_lt_ge_dec x (sr i+Z.of_nat N));[apply W;lia|].
    destruct (late i _ N F x HP ltac:(lia)) as (u&K&L&_&M).
    unfold tkat. rewrite L,M. destruct (a_take _) eqn:A;[|reflexivity].
    cbn [andb]. apply Z.leb_gt. specialize (H u A). unfold CZ in *;lia. }
  cbv zeta in E. rewrite !eq_c,Ef in E. lit.
  destruct F as [|[|[|F]]];[| | |lia]; cbn [Z.of_nat Z.eqb] in E; cbn [gate] in U.
  - pose proof (nmod3_spec Y _ _ HC).
    destruct (Z.eqb_spec (sz (nmod3 (cz it))) 0);[|destruct (Z.eqb_spec (sz (nmod3 (cz it))) 1)].
    all: eapply G;[exact E|lit;lia|lit;apply due0;lia].
  - eapply G;[exact E|lit;lia|lit;apply due1].
  - pose proof (nmod2_spec Y _ _ HC).
    destruct (Z.eqb_spec (sz (nmod2 (cz it))) 0). all: eapply G;[exact E|lit;lia|lit;apply due2;lia].
Qed.

(* the transfer function of one item *)
Definition dz (a1 a2 r : Z) : Z := if Z.eqb r 0 then 0 else if Z.eqb r 1 then a1 else a2.
Definition lim (i : sit) (N : nat) : Z := sl i + Pn (sw i) N.
Lemma offsets_ok f l F L a b c : sz f = Z.of_nat F -> nv l L -> (F < 2)%nat ->
  offsets f l = Some (a,b,c) -> forall y, L <= y -> exists u,
    a_pass (act (wn (f0 F) u)) = true /\ Pn (f0 F) u = y-L /\
    Z.of_nat u = 4*(y-L) + sz a + dz (sz b) (sz c) (y mod 3).
Proof.
  intros Ef Hl BF. unfold offsets. rewrite eq_c, Ef. lit.
  destruct F as [|[|F]]; [| |lia]; cbn [Z.of_nat Z.eqb].
  - destruct (nmod3_spec Y _ _ Hl) as [Q|Q]; rewrite !eq_c, Q; lit; [discriminate|].
    intros E y Hy. set (j := y-L).
    assert (sz a + dz (sz b) (sz c) (y mod 3) = if Z.eqb (j mod 3) 2 then 3 else 5) as S.
    { unfold j. rewrite Zminus_mod by lia.
      pose proof (Z.mod_pos_bound L 3 ltac:(lia)). pose proof (Z.mod_pos_bound y 3 ltac:(lia)).
      assert (L mod 3 = 0 \/ L mod 3 = 1 \/ L mod 3 = 2) as [U|[U|U]] by lia;
        rewrite U in E |- *; injection E as <- <- <-;
        assert (y mod 3 = 0 \/ y mod 3 = 1 \/ y mod 3 = 2) as [R|[R|R]] by lia; rewrite R; reflexivity. }
    assert (0 <= j / 3) as J by (apply Z.div_pos; unfold j; lia).
    pose proof (Z.mod_pos_bound j 3 ltac:(lia)). pose proof (Z.div_mod j 3 ltac:(lia)).
    assert (exists d, a_pass (act (wn (f0 0) d)) = true /\ Pn (f0 0) d = j mod 3 /\ Z.of_nat d = 4*(j mod 3) + (if Z.eqb (j mod 3) 2 then 3 else 5)) as (d&Hd&Pd&Dd).
    { assert (j mod 3 = 0 \/ j mod 3 = 1 \/ j mod 3 = 2) as [U|[U|U]] by lia; rewrite U;
        [exists 5%nat|exists 9%nat|exists 11%nat]; repeat split; reflexivity. }
    exists (fper 0 * Z.to_nat (j/3) + d)%nat. destruct (f0_q 0 (Z.to_nat (j/3)) d) as (->&->&_).
    split; [exact Hd|]. cbn [fP fper]. lia.
  - intro E; injection E as <- <- <-. intros y Hy. exists (fper 1 * Z.to_nat (y-L) + 0)%nat.
    destruct (f0_q 1 (Z.to_nat (y-L)) 0) as (->&->&_). split; [reflexivity|].
    change (Pn (f0 1) 0) with 0. cbn [fP fper]. lit. unfold dz. destruct (Z.eqb (y mod 3) 0), (Z.eqb (y mod 3) 1); lia.
Qed.
Lemma reach i p N F u : PS (sw i) p N F ->
  let x := sr i + Z.of_nat N + Z.of_nat u in
  sr i + Z.of_nat N <= x /\ psat i x = a_pass (act (wn (f0 F) u)) /\ lat i x = lim i N + Pn (f0 F) u.
Proof.
  intros HP x. assert (sr i + Z.of_nat N <= x) as Hx by (unfold x; lia). split; [exact Hx|].
  destruct (late i p N F x HP Hx) as (u'&Eu&E1&E2&_). assert (u' = u) by (unfold x in Eu; lia). subst u'. unfold psat, lim. rewrite E1, E2. split; reflexivity.
Qed.

Definition LT (it : item) (i : sit) (N : nat) (s : sum) : Prop :=
  match str s with
  | None => forall x, sr i + Z.of_nat N <= x -> psat i x = false
  | Some t => exists a0 a1 a2, nv (t0 t) a0 /\ nv (d1 t) a1 /\ nv (d2 t) a2 /\
      forall y, lim i N <= y -> let x := 4 * y + a0 + dz a1 a2 (y mod 3) in sr i + Z.of_nat N <= x /\ psat i x = true /\ lat i x = y end.

Lemma leaf_ok it i N F b : IT it i N F -> leaf it = Some b ->
  exists s d, b = Leaf it s /\ sg s = 1%sint63 /\ (exists dv, nv d dv /\ sr i <= dv /\ quiet i (sr i) dv) /\ sdl s = d /\ LT it i N s.
Proof.
  intros HI. pose proof (i_ps HI) as HP. pose proof (i_rz HI) as HR. pose proof (i_lz HI) as HL.
  pose proof (p_f HP) as Ef. pose proof (p_F HP) as BF.
  unfold leaf. destruct (own it) as [d|] eqn:Eo; [|discriminate].
  pose proof (own_ok _ _ _ _ _ HI Eo) as HO. cbv zeta. rewrite eq_c, Ef. lit.
  destruct (Z.eqb_spec (Z.of_nat F) 2).
  - assert (F = 2%nat) by lia. subst F.
    intros E; injection E as <-. eexists _, d. split; [reflexivity|]. fields; try reflexivity.
    unfold LT. cbn [str]. intros x Hx. destruct (late i _ N 2 x HP Hx) as (u&_&Eu&_). unfold psat. rewrite Eu. apply pass2.
  - destruct (offsets (fam (ip it)) (lz it)) as [[[a u] v]|] eqn:E; [|discriminate].
    intro H; injection H as <-. eexists _, d. split; [reflexivity|]. fields; try reflexivity.
    unfold LT. cbn [str t0 d1 d2].
    pose proof (lc_spec Y (-4) 0 _ _ a _ _ HL HR) as HT. lit. rewrite Bp_0 in HT.
    do 3 eexists. split; [exact HT|]. split; [apply of_int_spec|]. split; [apply of_int_spec|].
    intros y Hy. destruct (offsets_ok _ _ _ _ _ _ _ Ef HL ltac:(lia) E y Hy) as (j&A&P&U).
    destruct (reach i _ N F j HP) as (R1&R2&R3). cbv zeta.
    replace (4 * y + (-4 * 1 * (sl i + Pn (sw i) N) + (sr i + Z.of_nat N) + sz a) + dz (sz u) (sz v) (y mod 3)) with (sr i + Z.of_nat N + Z.of_nat j) by lia.
    split; [exact R1|]. split; [rewrite R2; exact A|]. rewrite R3, P. unfold lim. lia.
Qed.
End Env.
End Item.

(** * Blocks and the stack *)
Module Stack.
Import List Arith ZArith Znumtheory Lia Bool PrimInt63 Uint63 Sint63. Import ListNotations.
Import Word Mach Num Visit Prof Item.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Local Open Scope Z_scope.

Lemma pow4_mod G : 0 <= G -> (4 ^ G) mod 3 = 1.
Proof.
  intros H. pattern G. apply natlike_ind; [reflexivity| |exact H]. intros x Hx IH. rewrite Z.pow_succ_r by exact Hx. rewrite Z.mul_mod, IH by lia. reflexivity.
Qed.

Lemma pas_nobad its : forall x, Rdy its x -> pas its x = true -> badl its x = false.
Proof.
  induction its as [|i t IH]; intros x H P; [reflexivity|]. destruct H as (H1&H2&H3). cbn [pas badl] in *. apply andb_prop in P as [P1 P2].
  destruct (H2 (ix i x)) as (_&G&_). unfold tkat, psat, wat in *. rewrite (G P1), P1. cbn [andb orb]. apply IH; assumption.
Qed.
Lemma PassAt_app a b x z y : PassAt a x z -> PassAt b z y -> PassAt (a ++ b) x y.
Proof. intros [P1 E1] [P2 E2]. unfold PassAt. rewrite pas_app, L_app, P1, E1. split; assumption. Qed.
Lemma PassAt_inv a b x y : PassAt (a ++ b) x y -> PassAt a x (L a x) /\ PassAt b (L a x) y.
Proof. intros [P E]. rewrite pas_app in P. rewrite L_app in E. apply andb_prop in P as [P1 P2]. repeat split; assumption. Qed.

Section Env.
Variable Y : list BinNums.N.
Notation nv := (Num.nv Y).
Definition gv (g : int) (G : Z) : Prop := 0 <= G /\ (sz g = G \/ sz g < 0).
Definition TR (g : int) (t : tr) (f : Z -> Z) : Prop :=
  exists G a0 a1 a2, gv g G /\ nv (t0 t) a0 /\ nv (d1 t) a1 /\ nv (d2 t) a2 /\ forall y, f y = 4 ^ G * y + a0 + dz a1 a2 (y mod 3).
Definition SMl (s : sum) (its : list sit) (x0 lo : Z) : Prop :=
  match str s with
  | None => forall x, x0 <= x -> lo <= L its x -> pas its x = false
  | Some t => exists f, TR (sg s) t f /\ forall y, lo <= y -> L its x0 <= y -> x0 <= f y /\ PassAt its (f y) y end.
Definition SM (s : sum) (its : list sit) (x0 : Z) : Prop := SMl s its x0 (L its x0).
Definition PO (its : list sit) (x0 y : Z) (o : option num) : Prop :=
  match o with None => forall x, x0 <= x -> ~ PassAt its x y | Some n => exists x, nv n x /\ x0 <= x /\ PassAt its x y end.
Definition le_o (x : Z) (D : option Z) : Prop := match D with Some d => x <= d | None => True end.
Definition LK (ie : list sit) (x0 db : Z) (da : option Z) (lf : bool) (d : Z) : Prop :=
  x0 <= d <= db /\ match da with None => d = db /\ lf = false
  | Some a => (if lf then PassAt ie d a else d = db) /\ L ie d <= a end.
Lemma sh_ok g G a b k va vb : gv g G -> nv a va -> nv b vb -> nv (sh g a b k) (4 ^ G * va + vb + sz k).
Proof.
  intros [HG [Hg|Hg]] Ha Hb; [rewrite <- Hg; apply sh_spec; [assumption|assumption|lia]|].
  unfold sh. cbv zeta. rewrite le_c. change (sz 0) with 0. destruct (Z.leb_spec 0 (sz g)); [lia|]. exact I.
Qed.
Lemma gadd_ok a b A B0 : gv a A -> gv b B0 -> gv (gadd a b) (A + B0).
Proof.
  intros [HA Ha] [HB Hb]. split; [lia|]. unfold gadd. rewrite !le_c, !lt_c. lit. pz; try (right; vm_compute; reflexivity). left. rewrite s_add by lia. lia.
Qed.
Lemma dt_ok t b1 b2 r : nv (d1 t) b1 -> nv (d2 t) b2 -> nv (dt t r) (dz b1 b2 (sz r)).
Proof. intros H1 H2. unfold dt, dz. rewrite !eq_c. lit. destruct (Z.eqb (sz r) 0); [apply zero_spec|]. destruct (Z.eqb (sz r) 1); assumption. Qed.
Lemma intercept_ok t b0 b1 b2 r : nv (t0 t) b0 -> nv (d1 t) b1 -> nv (d2 t) b2 ->
  nv (intercept t r) (b0 + dz b1 b2 (sz r)).
Proof.
  intros H0 H1 H2. unfold intercept. rewrite eq_c. lit. destruct (Z.eqb_spec (sz r) 0).
  - rewrite e. change (dz b1 b2 0) with 0. now rewrite Z.add_0_r.
  - apply nadd_spec; [assumption|apply dt_ok; assumption].
Qed.
Lemma app_ok g t f y vy r : TR g t f -> nv y vy -> app g t y = Some r -> nv r (f vy).
Proof.
  intros (G & a0 & a1 & a2 & Hg & H0 & H1 & H2 & Hf) Hy. unfold app. rewrite eq_c. lit.
  destruct (Z.eqb_spec (sz (nmod3 y)) 9); [discriminate|]. intro E; injection E as <-.
  destruct (nmod3_spec Y _ _ Hy) as [Q|Q]; [lia|].
  eapply nv_eq; [apply (sh_ok g G); [exact Hg|exact Hy|apply intercept_ok; eassumption]|].
  rewrite Q, Hf. lit. lia.
Qed.
Lemma delta_ok g G t b1 b2 r a i e v x :
  gv g G -> nv (d1 t) b1 -> nv (d2 t) b2 -> sz r = a mod 3 ->
  0 <= sz i <= 2 -> nv e v -> delta g t r i e = Some x ->
  nv x (4 ^ G * v + (dz b1 b2 ((sz i + a + v) mod 3) - dz b1 b2 (a mod 3))).
Proof.
  intros Hg H1 H2 R I He. unfold delta. cbv zeta. rewrite eq_c. lit.
  destruct (Z.eqb_spec (sz (nmod3 e)) 9); [discriminate|]. intro E; injection E as <-.
  destruct (nmod3_spec Y _ _ He) as [Q|Q]; [lia|].
  set (s := Sint63.rem _ _).
  assert (sz s = (sz i + a + v) mod 3) as S.
  { unfold s. rewrite Sint63.mod_spec. pose proof (Z.mod_pos_bound v 3 ltac:(lia)). pose proof (Z.mod_pos_bound a 3 ltac:(lia)).
    rewrite !s_add by (try rewrite s_add;lia). lit. rewrite Z.rem_mod_nonneg, Q, R by lia.
    rewrite Z.add_mod_idemp_r, <- !Z.add_assoc, (Z.add_comm (a mod 3)), Z.add_assoc, Z.add_mod_idemp_r by lia. f_equal. lia. }
  rewrite eq_c. destruct (Z.eqb_spec (sz s) (sz r)) as [Eq|Eq].
  - eapply nv_eq; [apply (sh_ok g G); [exact Hg|exact He|apply zero_spec]|]. rewrite <- S, <- R, Eq. lit. lia.
  - eapply nv_eq; [apply (sh_ok g G); [exact Hg|exact He|apply nsub_spec; apply dt_ok; eassumption]|]. rewrite S, R. lit. lia.
Qed.
Lemma comp_ok ga gb t f u fa fb : TR ga f fa -> TR gb t fb -> comp gb t f = Some u -> TR (gadd ga gb) u (fun y => fb (fa y)).
Proof.
  intros (Ga & a0 & a1 & a2 & Ha & A0 & A1 & A2 & Fa) (Gb & b0 & b1 & b2 & Hb & B0 & B1 & B2 & Fb).
  unfold comp. cbv zeta. rewrite eq_c. lit.
  destruct (Z.eqb_spec (sz (nmod3 (t0 f))) 9); [discriminate|].
  destruct (nmod3_spec Y _ _ A0) as [Q|Q]; [lia|].
  destruct (delta gb t _ 1 _) as [d|] eqn:D; [|discriminate].
  destruct (delta gb t _ 2 _) as [e|] eqn:E; [|discriminate]. intro H; injection H as <-.
  exists (Ga+Gb). do 3 eexists. split; [apply gadd_ok; assumption|]. cbn [t0 d1 d2].
  split; [apply (sh_ok gb Gb); [exact Hb|exact A0|apply intercept_ok; eassumption]|].
  split; [exact (delta_ok _ _ _ _ _ _ _ 1 _ _ _ Hb B1 B2 Q ltac:(lit;lia) A1 D)|].
  split; [exact (delta_ok _ _ _ _ _ _ _ 2 _ _ _ Hb B1 B2 Q ltac:(lit;lia) A2 E)|].
  intros y. rewrite Fb, Fa, Q, Z.pow_add_r by (apply Ha || apply Hb). lit.
  rewrite <- !Z.add_assoc, <- (Z.add_mod_idemp_l (4 ^ Ga * y)), <- (Z.mul_mod_idemp_l (4 ^ Ga)), pow4_mod, Z.mul_1_l by (apply Ha || lia).
  pose proof (Z.mod_pos_bound y 3 ltac:(lia)).
  assert (y mod 3 = 0 \/ y mod 3 = 1 \/ y mod 3 = 2) as [P|[P|P]] by lia;
    rewrite P; cbn [dz Z.eqb Pos.eqb]; try rewrite Z.add_0_r; try rewrite Z.add_0_l; ring.
Qed.

Lemma SMl_adv s its x0 lo x1 lo' : Rdy its x0 -> SMl s its x0 lo -> x0 <= x1 -> lo <= lo' -> SMl s its x1 lo'.
Proof.
  intros HR H Hx Hl. unfold SMl in *. destruct (str s) as [t|].
  - destruct H as (f&Hf&H). exists f. split; [exact Hf|]. intros y Hy1 Hy2. pose proof (L_mono its x0 x1 Hx) as M.
    destruct (H y ltac:(lia) ltac:(lia)) as [H1 H2]. split; [|exact H2]. apply (PA_le its x0 (f y) y x1 HR H1 Hx H2). exact Hy2.
  - intros x H1 H2. apply H; lia.
Qed.
Lemma SM_adv s its x0 x1 : Rdy its x0 -> SM s its x0 -> x0 <= x1 -> SM s its x1.
Proof. intros HR H Hx. eapply SMl_adv; [exact HR|exact H|exact Hx|]. apply L_mono;lia. Qed.
Lemma SMl_SM s its x0 lo x1 : Rdy its x0 -> SMl s its x0 lo -> x0 <= x1 -> lo <= L its x1 -> SM s its x1.
Proof. intros HR H Hx Hl. eapply SMl_adv; eassumption. Qed.
Lemma evalf_ok s its x0 lo y vy o : SMl s its x0 lo -> nv y vy -> lo <= vy -> L its x0 <= vy -> evalf s y = Some o -> PO its x0 vy o.
Proof.
  unfold SMl, evalf. intros H Hy H1 H2. destruct (str s) as [t|].
  - destruct H as (f&Hf&H). destruct (app (sg s) t y) as [x|] eqn:Ea; [|discriminate]. intros E. injection E as <-. destruct (H vy H1 H2) as [H3 H4].
    exists (f vy). split; [eapply app_ok; eassumption|]. split; assumption.
  - intros E. injection E as <-. intros x Hx [P1 P2]. rewrite (H x Hx ltac:(lia)) in P1. discriminate P1.
Qed.
Lemma ctr_ok a b u g d il ie x0 lo lob : ctr a b = Some u -> g = gadd (sg a) (sg b) -> Rdy (ie ++ il) x0 -> SMl a il (L ie x0) lo -> SMl b ie x0 lob ->
  (forall z y, L ie x0 <= z -> PassAt il z y -> lo <= y -> lob <= z) -> SMl (Su g u d) (ie ++ il) x0 lo.
Proof.
  intros Hu -> HR Ha Hb HZ. apply Rdy_app in HR as [HR1 HR2]. unfold ctr in Hu. unfold SMl in *. cbn [str sg] in *. destruct (str a) as [fa|].
  - destruct Ha as (Fa&Ta&Ha). destruct (str b) as [tb|].
    + destruct Hb as (Fb&Tb&Hb). destruct (comp (sg b) tb fa) as [u'|] eqn:Ec; [|discriminate]. injection Hu as <-. exists (fun y => Fb (Fa y)). split; [eapply comp_ok; eassumption|].
      intros y H1 H2. rewrite L_app in H2. destruct (Ha y H1 H2) as [H3 H4]. destruct (Hb (Fa y) (HZ _ _ H3 H4 H1) H3) as [H5 H6]. split; [exact H5|]. eapply PassAt_app; eassumption.
    + injection Hu as <-. intros x Hx Hl. rewrite pas_app. rewrite L_app in Hl. destruct (pas il (L ie x)) eqn:Ep; [|apply andb_false_r].
      rewrite (Hb x Hx); [reflexivity|]. apply (HZ _ (L il (L ie x))); [apply L_mono;lia|split; [exact Ep|reflexivity]|exact Hl].
  - assert (u = None) as -> by (destruct (str b); congruence). intros x Hx Hl. rewrite pas_app. rewrite L_app in Hl. rewrite (Ha (L ie x)); [apply andb_false_r|apply L_mono;lia|exact Hl].
Qed.

Lemma LT_SMl it i N s x0 : LT Y it i N s -> sg s = 1%sint63 -> good i -> sr i <= x0 -> SMl s [i] x0 (lim i N).
Proof.
  intros H Hg HG Hx. unfold LT in H. unfold SMl. assert (Rdy [i] (sr i)) as HR by (cbn; split; [lia|split; [exact HG|exact I]]). destruct (str s) as [t|].
  - destruct H as (a0&a1&a2&H0&H1&H2&H). exists (fun y => 4 * y + a0 + dz a1 a2 (y mod 3)). split.
    + exists 1, a0, a1, a2. rewrite Hg. split; [split; [lia|left; reflexivity]|]. repeat (split; [assumption|]). intros y. reflexivity.
    + intros y Hy1 Hy2. destruct (H y Hy1) as (H3&H4&H5). set (x := 4 * y + a0 + dz a1 a2 (y mod 3)) in *.
      assert (PassAt [i] x y) as HP by (split; [cbn [pas]; rewrite H4; reflexivity|exact H5]). split; [|exact HP]. apply (PA_le [i] (sr i) x y x0 HR); [lia|exact Hx|exact HP|exact Hy2].
  - intros x Hx2 Hl. cbn [L] in Hl. cbn [pas]. rewrite andb_true_r. destruct (Z.le_gt_cases (sr i + Z.of_nat N) x) as [Q|Q]; [apply H, Q|].
    destruct (psat i x) eqn:Ep; [|reflexivity]. exfalso. pose proof (PA_after [i] (sr i) x (lat i x) (sr i + Z.of_nat N) HR ltac:(lia)) as PA.
    specialize (PA ltac:(split; [cbn [pas]; rewrite Ep; reflexivity|reflexivity]) ltac:(lia)). cbn [L] in PA. unfold lat at 2 in PA. unfold ix in PA. replace (Z.to_nat (sr i + Z.of_nat N - sr i)) with N in PA by lia. unfold lim in Hl. lia.
Qed.

(* The left clock at the composite deadline has not passed its own deadline.
   This one endpoint bound is preserved when advancing either representation. *)
Lemma LK_adv ie x0 db da lf d x1 : Rdy ie x0 -> LK ie x0 db da lf d -> x0 <= x1 <= d ->
  x1<=db /\ L ie x0 <= L ie x1 /\ le_o (L ie x1) da /\ LK ie x1 db da lf d.
Proof.
 intros R [B K] X. split;[lia|]. split;[eapply L_mono; eassumption || lia|].
 split;[|split;[lia|exact K]]. destruct da; [|exact I].
 destruct K as [_ G]. pose proof (L_mono ie x1 d (proj2 X)). cbn. lia.
Qed.
Lemma LK_nobad ie il x0 db da lf d : Rdy ie x0 -> LK ie x0 db da lf d ->
  (forall x, x0 <= x < db -> badl ie x = false) ->
  (forall y, L ie x0 <= y -> match da with Some a => y < a | None => True end -> badl il y = false) ->
  forall x, x0 <= x < d -> badl (ie ++ il) x = false.
Proof.
 intros R [B K] A C x X. rewrite badl_app,A by lia. cbn [orb].
 destruct (pas ie x) eqn:E;[|reflexivity]. cbn [andb]. apply C; [apply L_mono;lia|].
 destruct da;[|exact I]. destruct K as [_ G].
 pose proof (PA_after ie x0 x (L ie x) d R ltac:(lia) ltac:(split;auto) ltac:(lia)). lia.
Qed.

Fixpoint BK (b : blk) (its : list sit) (x0 d : Z) : Prop := match b with
  | Leaf it s => exists i N F, its = [i] /\ IT Y it i N F /\ sr i <= x0 <= d /\ LT Y it i N s /\ sg s = 1%sint63 /\ nv (sdl s) d /\ quiet i (sr i) d
  | Node l r lf s => exists il ir da db, its = ir ++ il /\ BK r ir x0 db /\ BK l il (L ir x0) da /\ nv (sdl s) d /\ LK ir x0 db (Some da) lf d /\ SM s its x0 end.

Lemma IT_good it i N F : IT Y it i N F -> good i.
Proof. intros H n. apply (prof_good _ _ _ _ (i_ps H)). Qed.
Lemma BK_d b its x0 d : BK b its x0 d -> x0 <= d.
Proof. destruct b; cbn [BK]; [intros (i&N&F&_&_&H&_); lia|intros [il [ir [da [db [_ [_ [_ [_ [[H _] _]]]]]]]]]; lia]. Qed.
Lemma BK_nv b its x0 d : BK b its x0 d -> nv (sdl (bsum b)) d.
Proof. destruct b; cbn [BK bsum]; [intros (i&N&F&H); apply H|intros (il&ir&da&db&H); apply H]. Qed.
Lemma BK_Rdy b : forall its x0 d, BK b its x0 d -> Rdy its x0.
Proof.
  induction b as [it s|l IHl r IHr lf s]; intros its x0 d; cbn [BK].
  - intros (i&N&F&->&H1&H2&_). cbn. split; [lia|]. split; [eapply IT_good, H1|exact I].
  - intros (il&ir&da&db&->&H1&H2&_). apply Rdy_app. split; [eapply IHr, H1|eapply IHl, H2].
Qed.
Lemma BK_adv b : forall its x0 d x1, BK b its x0 d -> x0 <= x1 <= d -> BK b its x1 d.
Proof.
 induction b as [it s|l IHl r IHr lf s]; intros its x0 d x1; cbn [BK].
 - intros (i&N&F&->&B&C&S) X. exists i,N,F. split;[reflexivity|].
   split;[exact B|]. split;[lia|exact S].
 - intros (il&ir&da&db&->&R&L0&V&K&M) X.
   pose proof (BK_Rdy _ _ _ _ R) as HR.
   destruct (LK_adv _ _ _ _ _ _ _ HR K X) as (U&T&D&K'). cbn in D.
   exists il,ir,da,db. split;[reflexivity|]. split;[apply (IHr _ x0);auto;lia|].
   split;[apply (IHl _ (L ir x0));auto|]. split;[exact V|]. split;[exact K'|].
   eapply SM_adv; [apply Rdy_app;split;[exact HR|eapply BK_Rdy,L0]|exact M|lia].
Qed.
Lemma BK_nobad b : forall its x0 d, BK b its x0 d -> forall x, x0 <= x < d -> badl its x = false.
Proof.
  induction b as [it s|l IHl r IHr lf s]; intros its x0 d; cbn [BK].
  - intros (i&N&F&->&_&H2&_&_&_&H3) x Hx. cbn [badl]. rewrite (H3 x ltac:(lia)), andb_false_r. reflexivity.
  - intros (il&ir&da&db&->&H1&H2&_&H4&_). apply (LK_nobad ir il x0 db (Some da) lf d (BK_Rdy _ _ _ _ H1) H4 (IHr _ _ _ H1)). intros y Q1 Q2. apply (IHl _ _ _ H2). lia.
Qed.
Lemma BK_SM b its x0 d : BK b its x0 d -> match b with Leaf _ _ => True | _ => SM (bsum b) its x0 end.
Proof. destruct b; cbn [BK bsum]; [auto|intros (il&ir&da&db&H); apply H]. Qed.

Lemma ftr_ok it s i N F x0 y vy o : IT Y it i N F -> LT Y it i N s -> sg s = 1%sint63 -> sr i <= x0 -> nv y vy -> lat i x0 <= vy -> ftr it s y = Some o -> PO [i] x0 vy o.
Proof.
  intros HI HL Hg Hx Hy Hl. pose proof (i_ps HI) as HP. pose proof (LT_SMl it i N s x0 HL Hg (IT_good _ _ _ _ HI) Hx) as SL.
  assert (lim i N <= vy -> evalf s y = Some o -> PO [i] x0 vy o) as Gen by (intros Q1 Q2; eapply evalf_ok; [exact SL|exact Hy|exact Q1|exact Hl|exact Q2]).
  pose proof (p_P HP) as EP. pose proof (p_Pb HP) as BP.
  unfold ftr. cbv zeta. fold (evalf s y).
  replace (match str s with None => Some None | Some t => match app 1 t y with Some x => Some (Some x) | None => None end end) with (evalf s y) by (unfold evalf; rewrite Hg; reflexivity).
  rewrite eq_c, EP. lit. pose proof (Pn_nn (sw i) (ix i x0)). unfold lat in Hl. unfold lim in Gen.
  destruct (Z.eqb_spec (Pn (sw i) N) 0) as [Q|Q]; [apply Gen; lia|].
  pose proof (nsmall_spec Y _ _ (nsub_spec Y _ _ _ _ Hy (i_l HI))) as SM0. destruct (nsmall (nsub y (l0 it))) as [k| |]; [|apply Gen; lia|discriminate].
  rewrite le_c, EP. destruct (Z.leb_spec (Pn (sw i) N) (sz k)) as [Q1|Q1]; [apply Gen; lia|]. rewrite lt_c. lit. destruct (Z.ltb_spec (sz k) 0) as [Q2|Q2]; [discriminate|].
  intros E. injection E as <-. destruct (p_ps HP (Z.to_nat (sz k)) ltac:(lia)) as (n&Hn&E1&E2&E3). pose proof (IT_good it i N F HI) as HGi. exists (sr i + Z.of_nat n). rewrite Z2Nat.id in E3 by lia.
  split; [eapply nv_eq; [apply addk_spec, (i_r HI)|]; rewrite nthi_spec by lia; rewrite E1; reflexivity|].
  assert (ix i (sr i + Z.of_nat n) = n) as Ei by (unfold ix; lia).
  assert (PassAt [i] (sr i + Z.of_nat n) vy) as PA by (split; [cbn [pas]; unfold psat, wat; rewrite Ei, E2; reflexivity|cbn [L]; unfold lat; rewrite Ei, E3; lia]).
  split; [|exact PA]. apply (PA_le [i] (sr i) (sr i + Z.of_nat n) vy x0); [cbn; split; [lia|split; [exact HGi|exact I]]|lia|exact Hx|exact PA|]. cbn [L]. unfold lat. lia.
Qed.
Lemma btr_ok b its x0 d y vy o : BK b its x0 d -> nv y vy -> L its x0 <= vy -> btr b y = Some o -> PO its x0 vy o.
Proof.
  intros H Hy Hl. pose proof (BK_SM _ _ _ _ H) as HS0. destruct b as [it s|l r lf s]; cbn [bsum] in HS0; cbn [btr].
  - cbn [BK] in H. destruct H as (i&N&F&->&H1&H2&H3&H4&_). eapply ftr_ok; try eassumption. lia.
  - intros E. eapply evalf_ok; [exact HS0|exact Hy|exact Hl|exact Hl|exact E].
Qed.
Lemma mindl_ok ie x0 db a dl xo d' lf : Rdy ie x0 -> nv dl db -> x0 <= db -> L ie x0<=a ->
 PO ie x0 a xo -> mindl dl xo = Some (d', lf) -> exists d, nv d' d /\ LK ie x0 db (Some a) lf d.
Proof.
 intros R A B X P. unfold mindl. destruct xo as [x|]; cbn [PO] in P.
 - destruct P as (v&V&G&E). pose proof (ncmp_spec Y _ _ _ _ V A) as H.
   destruct (ncmp x dl) as [[| |]|];[ | | |discriminate]; cbn [cmpP] in H; intro J; injection J as <- <-.
   all: first [exists db; split; [exact A|] | exists v; split; [exact V|]]; split;[lia|];split;[auto|];apply (PA_le ie x0 v a);assumption || lia.
 - intros E. injection E as <- <-. exists db. split;[exact A|]. split;[lia|]. split;[reflexivity|apply (noPA _ _ _ R X P);lia].
Qed.

Fixpoint STK (st : list entry) (its : list sit) (x0 : Z) (D : option Z) : Prop := match st with
  | [] => its = [] /\ D = None
  | e :: rest => exists ie ir db da d hv, its = ie ++ ir /\ D = Some d /\ BK (eb e) ie x0 db /\ STK rest ir (L ie x0) da /\ nv (sdl (eps e)) d /\ LK ie x0 db da (eleft e) d /\
      nv (ehv e) hv /\ SMl (eps e) its x0 hv /\ (forall x1, x0 <= x1 -> hv < L its x1 -> SM (bsum (eb e)) ie x1) end.
Lemma STK_D st its x0 D : STK st its x0 D -> le_o x0 D.
Proof. destruct st as [|e st]; [intros [_ ->]; exact I|]. intros [ie [ir [db [da [d [hv [_ [-> [_ [_ [_ [[H _] _]]]]]]]]]]]]. cbn. lia. Qed.
Lemma STK_Rdy st : forall its x0 D, STK st its x0 D -> Rdy its x0.
Proof. induction st as [|e st IH]; intros its x0 D; [intros [-> _]; exact I|]. intros (ie&ir&db&da&d&hv&->&_&H1&H2&_). apply Rdy_app. split; [eapply BK_Rdy, H1|eapply IH, H2]. Qed.
Lemma STK_adv st : forall its x0 D x1, STK st its x0 D -> x0 <= x1 -> le_o x1 D -> STK st its x1 D.
Proof.
 induction st as [|e st IH]; intros its x0 D x1 H X P; [exact H|].
 pose proof (STK_Rdy _ _ _ _ H) as HR.
 destruct H as (ie&ir&db&da&d&hv&->&->&B&S&V&K&T&M&W). cbn in P.
 destruct (LK_adv _ _ _ _ _ _ x1 (BK_Rdy _ _ _ _ B) K ltac:(lia)) as (U&Q&D&K').
 exists ie,ir,db,da,d,hv. fields.
 - eapply BK_adv;[exact B|lia].
 - eapply IH;eassumption.
 - eapply SMl_adv;[exact HR|exact M|lia|lia].
 - intros;apply W;lia.
Qed.
Lemma STK_nobad st : forall its x0 D, STK st its x0 D -> forall x, x0 <= x -> match D with Some d => x < d | None => True end -> badl its x = false.
Proof.
  induction st as [|e st IH]; intros its x0 D; [intros [-> _]; reflexivity|]. intros (ie&ir&db&da&d&hv&->&->&H1&H2&_&H4&_) x Hx Hd.
  apply (LK_nobad ie ir x0 db da (eleft e) d (BK_Rdy _ _ _ _ H1) H4 (BK_nobad _ _ _ _ H1)); [|lia]. intros y Q1 Q2. apply (IH _ _ _ H2); assumption.
Qed.

Lemma leb_ok a b x y : nv a x -> nv b y -> leb a b = true -> x <= y.
Proof.
  intros Ha Hb E. pose proof (nonneg_spec Y _ _ (nsub_spec Y _ _ _ _ Hb Ha) E). lia.
Qed.
Lemma fex_ok st : forall its x0 D h vh o, STK st its x0 D -> nv h vh -> L its x0 <= vh -> fex st h = Some o -> PO its x0 vh o.
Proof.
  induction st as [|e st IH]; intros its x0 D h vh o H Hh Hl; cbn [fex].
  - destruct H as [-> _]. intros E. injection E as <-. exists vh. split; [exact Hh|]. split; [exact Hl|]. split; reflexivity.
  - destruct H as (ie&ir&db&da&d&hv&->&->&H1&H2&H3&H4&H6&H7&H8). destruct (leb (ehv e) h) eqn:El.
    + intros E. eapply evalf_ok; [exact H7|exact Hh|eapply leb_ok; eassumption|exact Hl|exact E].
    + rewrite L_app in Hl. destruct (fex st h) as [yo|] eqn:Ef; [|discriminate]. specialize (IH _ _ _ _ _ _ H2 Hh Hl Ef). destruct yo as [y|]; cbn [PO] in IH.
      * destruct IH as (vy&Q1&Q2&Q3). intros E. pose proof (btr_ok _ _ _ _ _ _ _ H1 Q1 Q2 E) as B0. destruct o as [x|]; cbn [PO] in *.
        -- destruct B0 as (vx&B1&B2&B3). exists vx. split; [exact B1|]. split; [exact B2|]. eapply PassAt_app; eassumption.
        -- intros x Hx HP. apply PassAt_inv in HP as [P1 P2]. assert (L ie x0 <= L ie x) as M by (apply L_mono;lia).
           pose proof (PA_unique ir (L ie x0) (L ie x) vy vh (STK_Rdy _ _ _ _ H2) M Q2 P2 Q3) as U. rewrite U in P1. exact (B0 x Hx P1).
      * intros E. injection E as <-. intros x Hx HP. apply PassAt_inv in HP as [_ P2]. apply (IH (L ie x)); [apply L_mono;lia|exact P2].
Qed.
(* The requested output has not occurred before the end of the transient. *)
Lemma hvgo_ok n : forall st its x0 D l vl h vh h', STK st its x0 D -> nv l vl -> nv h vh ->
 L its x0 <= vh -> hvgo n st l h = Some h' ->
 exists v, nv h' v /\ forall z, x0 <= z <= vl -> L its z <= v.
Proof.
 induction n as [|n IH]; intros st its x D l a h v h' S A H B; cbn [hvgo]; [discriminate|].
 destruct (fex st h) as [yo|] eqn:E; [|discriminate].
 pose proof (fex_ok _ _ _ _ _ _ _ S H B E) as P. pose proof (STK_Rdy _ _ _ _ S) as R.
 destruct yo as [y|]; cbn [PO] in P.
 2:{ intro Q; injection Q as <-. exists v. split;[exact H|intros;apply (noPA _ _ _ R B P);lia]. }
 destruct P as (w&W&U&T). pose proof (ncmp_spec Y _ _ _ _ W A) as G.
 destruct (ncmp y l) as [[| |]|]; cbn [cmpP] in G;[| | |discriminate].
 2:{ eapply (IH st its x D l a (addk h 1) (v+1));eauto using addk_spec;lia. }
 all: intro Q; injection Q as <-; exists v; split;[exact H|intros z Z;apply (PA_le its x w v);auto;lia].
Qed.

Lemma hv_leaf it s i N F its x0 D st te vt hv0 vh0 hv :
  IT Y it i N F -> LT Y it i N s -> sg s = 1%sint63 -> sr i <= x0 -> STK st its (lat i x0) D -> nv te vt -> L its (lat i x0) <= vt -> nv hv0 vh0 ->
  (if (pP (ip it) =? 0)%sint63 then Some hv0 else match hvgo 200 st (lz it) te with
     Some h => if leb hv0 h then Some h else if leb h hv0 then Some hv0 else None | None => None end) = Some hv ->
  exists vh lob, nv hv vh /\ vh0 <= vh /\ SMl s [i] x0 lob /\ (forall z y, L [i] x0 <= z -> PassAt its z y -> vh <= y -> lob <= z) /\
    (forall x1, x0 <= x1 -> vh < L its (L [i] x1) -> lob <= L [i] x1).
Proof.
 intros I Ls G X S T B V E.
 pose proof (LT_SMl it i N s x0 Ls G (IT_good _ _ _ _ I) X) as SL.
 assert (exists h, nv hv h /\ vh0<=h /\
   forall z, lat i x0 <= z < lim i N -> L its (z+1)<=h) as (h&W&U&M).
 { rewrite eq_c,(p_P (i_ps I)) in E. lit.
   destruct (Z.eqb_spec (Pn (sw i) N) 0).
   - injection E as <-. exists vh0. split;[exact V|]. split;[lia|].
     unfold lim,lat. pose proof (Pn_nn (sw i) (ix i x0)). lia.
   - destruct (hvgo 200 st (lz it) te) as [h|] eqn:D0; [|discriminate].
     destruct (hvgo_ok _ _ _ _ _ _ _ _ _ _ S (i_lz I) T B D0) as (v&A&P).
     unfold lim. destruct (leb hv0 h) eqn:C.
     + injection E as <-. exists v. split;[exact A|]. split;[eapply leb_ok;eassumption|intros;apply P;lia].
     + destruct (leb h hv0) eqn:F0;[|discriminate]. injection E as <-.
       exists vh0. split;[exact V|]. split;[lia|]. pose proof (leb_ok _ _ _ _ A V F0).
       intros z R. specialize (P (z+1) ltac:(lia)). lia. }
 exists h,(lim i N). split;[exact W|]. split;[exact U|]. split;[exact SL|].
 pose proof (STK_Rdy _ _ _ _ S) as R. cbn [L]. split.
 - intros z y A P D1. destruct (Z_lt_ge_dec z (lim i N));[|lia].
   specialize (M z ltac:(lia)). pose proof (PA_after its _ _ _ (z+1) R A P ltac:(lia)). lia.
 - intros x A D1. destruct (Z_lt_ge_dec (lat i x) (lim i N));[|lia].
   assert (lat i x0<=lat i x) as Q.
   { apply lat_mono,A. }
   specialize (M (lat i x) ltac:(lia)).
   pose proof (L_mono its (lat i x) (lat i x+1) ltac:(lia)). lia.
Qed.

Lemma link_ok a r ir x db da s lf : BK r ir x db -> nv (sdl a) da -> L ir x <= da -> link a r = Some (s,lf) ->
  exists d, nv (sdl s) d /\ LK ir x db (Some da) lf d /\
    forall il lo lob, Rdy il (L ir x) -> SMl a il (L ir x) lo -> SMl (bsum r) ir x lob ->
      (forall z y, L ir x <= z -> PassAt il z y -> lo <= y -> lob <= z) -> SMl s (ir ++ il) x lo.
Proof.
  intros R A X. pose proof (BK_Rdy _ _ _ _ R) as RD. unfold link.
  destruct (btr r (sdl a)) as [o|] eqn:B; [|discriminate].
  destruct (mindl (sdl (bsum r)) o) as [[dl f]|] eqn:M; [|discriminate].
  destruct (ctr a (bsum r)) as [u|] eqn:C; [|discriminate]. intro E; injection E as <- <-.
  destruct (mindl_ok _ _ _ _ _ _ _ _ RD (BK_nv _ _ _ _ R) (BK_d _ _ _ _ R) X
    (btr_ok _ _ _ _ _ _ _ R A X B) M) as (d & V & K).
  exists d. split; [exact V|]. split; [exact K|].
  intros. eapply ctr_ok; [exact C|reflexivity|apply Rdy_app; split; assumption|eassumption..].
Qed.
Lemma push_ok b st te st' ib its x0 db D vt : BK b ib x0 db -> STK st its (L ib x0) D -> nv te vt -> L its (L ib x0) <= vt -> push b st te = Some st' ->
  exists d, STK st' (ib ++ its) x0 (Some d).
Proof.
  intros HB HS0 Ht Hl HP. pose proof (BK_Rdy _ _ _ _ HB) as RB. pose proof (STK_Rdy _ _ _ _ HS0) as RS. unfold push in HP. cbv zeta in HP. set (s := bsum b) in *.
  match type of HP with (match ?X with Some _ => _ | None => _ end) = _ => destruct X as [[[ps lf] hv0]|] eqn:E1; [|discriminate HP] end.
  match type of HP with (match ?X with Some _ => _ | None => _ end) = _ => destruct X as [hv|] eqn:E2; [|discriminate HP] end. injection HP as <-.
  (* the window of the new block *)
  assert (forall vh0, nv hv0 vh0 -> exists vh lob, nv hv vh /\ vh0 <= vh /\ SMl s ib x0 lob /\
    (forall z y, L ib x0 <= z -> PassAt its z y -> vh <= y -> lob <= z) /\ (forall x1, x0 <= x1 -> vh < L its (L ib x1) -> lob <= L ib x1)) as HV.
  { intros vh0 Hv0. pose proof (BK_SM _ _ _ _ HB) as SMb. fold s in SMb.
    assert (forall x1, x0 <= x1 -> L ib x0 <= L ib x1) as LM by (intros x1 Q; apply L_mono;lia).
    destruct b as [it s'|l r lf' s']; [|injection E2 as <-; exists vh0, (L ib x0); repeat (split; [solve [assumption | lia | auto]|]); auto..].
    cbn [BK] in HB. destruct HB as (i&N&F&->&H1&H2&H3&H4&_).
    exact (hv_leaf _ _ _ _ _ _ _ _ _ _ _ _ _ _ H1 H3 H4 (proj1 H2) HS0 Ht Hl Hv0 E2). }
  destruct st as [|e rest].
  - injection E1 as <- <- <-. destruct HS0 as [-> ->]. destruct (HV 0 (zero_spec Y)) as (vh&lob&V1&V2&V3&V4&V5). exists db. cbn [STK eb eps eleft ehv].
    exists ib, [], db, None, db, vh. split; [reflexivity|]. split; [reflexivity|]. split; [exact HB|]. split; [split; reflexivity|]. split; [eapply BK_nv, HB|]. split; [split; [pose proof (BK_d _ _ _ _ HB); lia|split; reflexivity]|].
    split; [exact V1|]. rewrite app_nil_r. split.
    + unfold SMl in *. destruct (str s) as [t|].
      * destruct V3 as (f&F1&F2). exists f. split; [exact F1|]. intros y Q1 Q2. apply F2; [|exact Q2]. apply (V4 y y Q2); [split; reflexivity|exact Q1].
      * intros x Q1 Q2. apply V3; [exact Q1|]. apply (V4 (L ib x) (L ib x)); [apply L_mono;lia|split; reflexivity|exact Q2].
    + intros x1 Q1 Q2. eapply SMl_SM; [exact RB|exact V3|exact Q1|]. apply (V5 x1 Q1 Q2).
  - pose proof HS0 as HS1. destruct HS0 as (ie&ir&db'&da&d&hv'&Eits&->&H1&H2&H3&H4&H6&H7&H8).
    destruct (link (eps e) b) as [[u f]|] eqn:E; [|discriminate E1]. injection E1 as <- <- <-.
    destruct (link_ok _ _ _ _ _ _ _ _ HB H3 (STK_D _ _ _ _ HS1) E) as (d' & M1 & M2 & P).
    destruct (HV hv' H6) as (vh & lob & V1 & V2 & V3 & V4 & V5). exists d'.
    cbn [STK eb eps eleft ehv]. exists ib,its,db,(Some d),d',vh. fields.
    + eapply P; [exact RS|eapply SMl_adv; [exact RS|exact H7|lia|exact V2]|exact V3|exact V4].
    + intros x1 Q1 Q2. rewrite L_app in Q2. eapply SMl_SM; [exact RB|exact V3|exact Q1|apply (V5 x1 Q1 Q2)].
Qed.

(* ---- joining blocks ---- *)
Lemma node_ok l r b il ir x0 da db : BK r ir x0 db -> BK l il (L ir x0) da -> SM (bsum l) il (L ir x0) -> SM (bsum r) ir x0 -> node l r = Some b ->
  exists d, BK b (ir ++ il) x0 d /\ SM (bsum b) (ir ++ il) x0.
Proof.
  intros HR HL SL SR. unfold node.
  destruct (link (bsum l) r) as [[s f]|] eqn:E; [|discriminate]. intro H; injection H as <-.
  destruct (link_ok _ _ _ _ _ _ _ _ HR (BK_nv _ _ _ _ HL) (BK_d _ _ _ _ HL) E)
    as (d & V & K & P).
  assert (SM s (ir ++ il) x0) as S.
  { unfold SM. rewrite L_app. eapply P; [eapply BK_Rdy, HL|exact SL|exact SR|auto]. }
  exists d. split; [|exact S]. cbn [BK]. exists il,ir,da,db. fields.
Qed.

(* lists of blocks, leftmost first *)
Fixpoint BLS (bs : list blk) (its : list sit) (x0 : Z) : Prop := match bs with
  | [] => its = []
  | b :: bs => exists ib irest d, its = irest ++ ib /\ BLS bs irest x0 /\ BK b ib (L irest x0) d end.
Lemma pushes_ok bs : forall st st' its0 its x0 D te vt, BLS bs its0 x0 -> STK st its (L its0 x0) D -> nv te vt -> L its (L its0 x0) <= vt -> pushes bs st te = Some st' ->
  exists D', STK st' (its0 ++ its) x0 D'.
Proof.
  induction bs as [|b bs IH]; intros st st' its0 its x0 D te vt H HS0 Ht Hl; cbn [pushes BLS] in *.
  - subst its0. intros E. injection E as <-. exists D. exact HS0.
  - destruct H as (ib&irest&d&->&H1&H2). destruct (push b st te) as [st1|] eqn:Ep; [|discriminate]. rewrite L_app in HS0, Hl.
    destruct (push_ok _ _ _ _ _ _ _ _ _ _ H2 HS0 Ht Hl Ep) as [d1 H3]. rewrite <- app_assoc. eapply IH; [exact H1|exact H3|exact Ht|]. rewrite L_app. exact Hl.
Qed.
Lemma absorb_ok st : forall b st' t te ib its x0 d D vt vte, BK b ib x0 d -> SM (bsum b) ib x0 -> STK st its (L ib x0) D -> nv t vt -> vt < L its (L ib x0) -> nv te vte -> L its (L ib x0) <= vte ->
  absorb b st t te = Some st' -> exists d', STK st' (ib ++ its) x0 (Some d').
Proof.
  induction st as [|e st IH]; intros b st' t te ib its x0 d D vt vte HB HM0 HS0 Ht Hlt Hte Hle; cbn [absorb]; [intros E; eapply push_ok; eassumption|].
  match goal with |- (if ?c then _ else _) = _ -> _ => destruct c eqn:Ec end; [|intros E; eapply push_ok; eassumption].
  assert (leb (ehv e) t = true) as El by (destruct (leb (ehv e) t); [reflexivity|]; destruct (sg (bsum (eb e)) <=? 2 * sg (bsum b))%sint63; discriminate Ec).
  destruct (node (eb e) b) as [n|] eqn:En; [|discriminate]. destruct HS0 as (ie&ir&db&da&d1&hv&->&->&H1&H2&_&_&H6&_&H8).
  pose proof (leb_ok _ _ _ _ H6 Ht El) as Hh. destruct (node_ok _ _ _ _ _ _ _ _ HB H1 (H8 (L ib x0) ltac:(lia) ltac:(lia)) HM0 En) as (d2&N1&N2).
  rewrite L_app in Hlt, Hle. intros E. rewrite app_assoc. eapply (IH n st' t te (ib ++ ie) ir x0); try eassumption; rewrite L_app; eassumption.
Qed.
Definition reads t vt (f:reader) := nv t vt ->
  forall st its x D b s, STK st its x D -> vt < L its x -> f st = Some (b,s) ->
  exists ib ir d D', its = ib ++ ir /\ BK b ib x d /\ SM (bsum b) ib x /\ STK s ir (L ib x) D'.
Lemma single_ok t vt : reads t vt (single t).
Proof.
  intros T [|e st] its x D b s S0 L0; [discriminate|]. unfold single.
  destruct (leb (ehv e) t) eqn:E; [|discriminate]. intro H; injection H as <- <-.
  destruct S0 as (ie&ir&db&da&d&hv&->&_&B&R&_&_&V&_&W).
  pose proof (leb_ok _ _ _ _ V T E).
  exists ie,ir,db,da. split; [reflexivity|]. split; [exact B|]. split; [apply W;lia|exact R].
Qed.
Lemma join_ok t vt a b : reads t vt a -> reads t vt b -> reads t vt (join a b).
Proof.
  intros A B T st its x D u s S0 L0. unfold join.
  destruct (a st) as [[r st1]|] eqn:E; [|discriminate].
  destruct (b st1) as [[l st2]|] eqn:F; [|discriminate].
  destruct (node l r) as [n|] eqn:G; [|discriminate]. intro H; injection H as <- <-.
  destruct (A T _ _ _ _ _ _ S0 L0 E) as (ir&i1&dr&d1&->&R&PR&S1). rewrite L_app in L0.
  destruct (B T _ _ _ _ _ _ S1 L0 F) as (il&i2&dl&d2&->&L0'&PL&S2).
  destruct (node_ok _ _ _ _ _ _ _ _ R L0' PL PR G) as (d&U&V).
  exists (ir ++ il), i2, d, d2. rewrite L_app,app_assoc. auto.
Qed.
Lemma pack_ok n : forall st st' its x D t vt te vte, STK st its x D -> nv t vt -> vt < L its x -> nv te vte -> L its x <= vte -> pack n st t te = Some st' -> exists D', STK st' its x D'.
Proof.
  induction n as [|n IH]; intros st st' its x D t vt te vte S0 T Lt Te Le.
  - cbn [pack]. match goal with |- (match ?f st with _ => _ end) = _ -> _ =>
      assert (reads t vt f) as A by (repeat first [apply join_ok|apply single_ok]);
      destruct (f st) as [[b s]|] eqn:E; [|discriminate] end.
    destruct (A T _ _ _ _ _ _ S0 Lt E) as (ib&ir&db&da&->&B&M&R). rewrite L_app in Lt,Le.
    intro H. destruct (absorb_ok _ _ _ _ _ _ _ _ _ _ _ _ B M R T Lt Te Le H) as [d P]. eauto.
  - destruct st as [|e st]; [discriminate|]. cbn [pack].
    destruct S0 as (ie&ir&db&da&d&hv&->&_&B&R&_). rewrite L_app in Lt,Le.
    destruct (pack n st t te) as [s|] eqn:E; [|discriminate].
    destruct (IH _ _ _ _ _ _ _ _ _ R T Lt Te Le E) as [d' A].
    intro H. destruct (push_ok _ _ _ _ _ _ _ _ _ _ B A Te Le H) as [j G]. eauto.
Qed.

(* ---- taking blocks apart ---- *)
Lemma rmost_ok b : forall below t ib ibl x0 d D vt it below', BK b ib x0 d -> STK below ibl (L ib x0) D -> nv t vt -> L ibl (L ib x0) <= vt -> rmost b below t = Some (it, below') ->
  exists i ir s d' D', ib ++ ibl = i :: ir /\ BK (Leaf it s) [i] x0 d' /\ STK below' ir (lat i x0) D'.
Proof.
  induction b as [it0 s|l IHl r IHr lf s]; intros below t ib ibl x0 d D vt it below' HB HS0 Ht Hl; cbn [rmost].
  - intros E. injection E as <- <-. pose proof HB as HB'. destruct HB as (i&N&F&->&_). exists i, ibl, s, d, D. split; [reflexivity|]. split; [exact HB'|exact HS0].
  - destruct HB as (il&ir&da&db&->&H1&H2&_). rewrite L_app in HS0, Hl. destruct (push l below t) as [st|] eqn:Ep; [|discriminate]. destruct (push_ok _ _ _ _ _ _ _ _ _ _ H2 HS0 Ht Hl Ep) as [d1 P1].
    intros E. rewrite <- app_assoc. eapply (IHr st t ir (il ++ ibl)); [exact H1|exact P1|exact Ht|rewrite L_app; exact Hl|exact E].
Qed.
(* Search starts at the deadline. Keep the already traversed portion as a
   prefix of the original tape, so going left just extends BLS by one block. *)
Section Search.
Variables (x : Z) (it : item) (s : sum) (below' : list entry) (above' : list blk).
Definition Found its :=
 exists i u v D, its=u++i::v /\ BLS above' u x /\
   BK (Leaf it s) [i] (L u x) (L u x) /\ STK below' v (lat i (L u x)) D.

Lemma desc_ok b : forall below above t u ib il D vt,
 BLS above u x -> BK b ib (L u x) (L u x) -> STK below il (L ib (L u x)) D ->
 nv t vt -> L il (L ib (L u x)) <= vt -> desc b below above t = Some (it,s,below',above') ->
 Found (u++ib++il).
Proof.
 induction b as [a z|l IHl r IHr lf z]; intros below above t u ib il D vt A B S T H; cbn [desc].
 - intro E. injection E as -> -> -> ->. destruct B as (i&N&F&->&G).
   exists i,u,il,D. split;[reflexivity|]. split;[exact A|]. split;[exists i,N,F;auto|exact S].
 - destruct B as (v&w&d&e&->&R&P&_&(_&K&_)&_). rewrite L_app in S,H. destruct lf.
   + destruct K as [_ E]. subst d. rewrite <- (L_app u w x) in P,S,H. rewrite <- app_assoc, app_assoc. eapply IHl;[|exact P|exact S|exact T|exact H].
     exists w,u,e. auto.
   + subst e. destruct (push l below t) as [st|] eqn:E; [|discriminate].
     destruct (push_ok _ _ _ _ _ _ _ _ _ _ P S T H E) as (d'&F).
     rewrite <- app_assoc. eapply IHr;[exact A|exact R|exact F|exact T|rewrite L_app;exact H].
Qed.

Lemma findb_ok st : forall above t u its vt, BLS above u x ->
 STK st its (L u x) (Some (L u x)) -> nv t vt -> L its (L u x) <= vt ->
 findb st above t = Some (it,s,below',above') -> Found (u++its).
Proof.
 induction st as [|e st IH]; intros above t u its vt A S T H; cbn [findb];[discriminate|].
 destruct S as (w&v&b&a&d&h&->&Q&B&P&_&[_ K]&_). injection Q as <-. rewrite L_app in H.
 destruct (eleft e).
 - destruct a; [|destruct K as [_ K];discriminate]. destruct K as [[_ E] _]. subst z.
   rewrite <- (L_app u w x) in P,H. rewrite app_assoc. eapply IH;[|exact P|exact T|exact H].
   exists w,u,b. auto.
 - assert (L u x=b) by (destruct a;apply K). subst b.
   eapply desc_ok;eassumption.
Qed.
End Search.
End Env.
End Stack.

Module Head.
Import List Arith ZArith Znumtheory Lia Bool PrimInt63 Uint63 Sint63. Import ListNotations.
Import Word Mach Num Visit Prof Item Stack.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Local Open Scope Z_scope.
Notation i0 := 0%sint63 (only parsing). Notation i1 := 1%sint63 (only parsing). Notation i2 := 2%sint63 (only parsing). Notation im1 := (-1)%sint63 (only parsing). Notation i12 := 12%sint63 (only parsing).
Lemma sz1 : sz i1 = 1. Proof. reflexivity. Qed.
Lemma szm1 : sz im1 = -1. Proof. reflexivity. Qed.
Lemma hrun_ok n : forall j w k v b, hrun n j w k = Some (v,b) ->
 0 <= sz k -> sz k + Z.of_nat n <= 1000000 ->
 exists q J a, sz v = sz k + Z.of_nat q /\ hsteps q j w J a /\ hend J a b.
Proof.
 induction n as [|n IH]; intros j w k v b H L U; cbn [hrun] in H;[discriminate|].
 destruct (safe j w) as [j' w' o t| |] eqn:E;[| |discriminate].
 - destruct (Nat.eqb _ _) eqn:A;[|discriminate]. apply Nat.eqb_eq in A.
   assert (2*Z.of_nat o+e1 w'=1+e1 w) as F by (unfold e1;lia).
   destruct t.
   + assert (sz (k+1)%sint63=sz k+1) by (rewrite s_add; change (sz 1) with 1;lia).
     destruct (IH _ _ _ _ _ H ltac:(lia) ltac:(lia)) as (q&J&a&V&T&D).
     exists (S q),J,a. split;[lia|]. split;[exists j',w',o;auto|exact D].
   + injection H as <- <-. exists O,j,w. split;[lia|]. split;[split;reflexivity|].
     exists j',w',o. auto.
 - injection H as <- <-. exists O,j,w. split;[lia|]. split;[split;reflexivity|exact E].
Qed.
Lemma hsteps_det n : forall j w Ja wa Jb wb, hsteps n j w Ja wa -> hsteps n j w Jb wb -> Ja = Jb /\ wa = wb.
Proof.
  induction n as [|n IH]; intros j w Ja wa Jb wb H1 H2; cbn [hsteps] in *.
  - destruct H1 as [-> ->], H2 as [-> ->]. split; reflexivity.
  - destruct H1 as (j1&w1&o1&E1&_&H1), H2 as (j2&w2&o2&E2&_&H2). rewrite E1 in E2. injection E2 as <- <- <-. eapply IH; eassumption.
Qed.
Lemma hat_ok n : forall j w k a u b v, hat n j w k = Some (a,u) -> 0 <= sz k ->
 hsteps (Z.to_nat (sz k)) j w b v -> a=b /\ u=v.
Proof.
 induction n as [|n IH]; intros j w k a u b v H L S;cbn [hat] in H;
 rewrite eq_c in H;change (sz 0) with 0 in H;destruct (Z.eqb_spec (sz k) 0) as [E|E];
 try (injection H as <- <-; rewrite E in S;destruct S;auto);[discriminate|].
 pose proof (sb k). assert (sz (k-1)%sint63=sz k-1) by (rewrite s_sub;change (sz 1) with 1;lia).
 replace (Z.to_nat (sz k)) with (Datatypes.S (Z.to_nat (sz (k-1)%sint63))) in S by lia.
 destruct S as (j1&w1&o&A&_&B). rewrite (safe_act _ _ _ A ltac:(discriminate)) in H.
 eapply IH;[exact H|lia|exact B].
Qed.

Section Env.
Variable Y : list BinNums.N.
Notation nv := (Num.nv Y).
Definition HDR (h : head) (m : hsem) : Prop :=
  mj m = hj h /\ mw m = hw h /\ nv (h0 h) (m0 m) /\ nv (te h) (mt m) /\ mh m = hhalt h.
Lemma mkhead_ok j w x v h : mkhead j w x = Some h -> nv x v -> exists m, HDR h m /\ HS m j w v /\ v < mt m.
Proof.
  unfold mkhead. intros H Hx.
  destruct (find _ timesH) as [[[a b] t]|] eqn:F;[|discriminate H].
  apply find_some in F as [P E]. apply andb_prop in E as [E1 E2].
  apply Bool.eqb_prop in E1. apply weq_ok in E2. cbn [fst snd] in E1,E2,H. subst a b.
  change (In (j,w,t) (map (fun '(j,w) => ((j,w),hrun 100 j w 0%sint63)) starts)) in P.
  apply in_map_iff in P as ([u r]&P&_). pose proof (f_equal fst P) as R. injection R as -> ->.
  apply (f_equal snd) in P. change (hrun 100 j w 0 = t) in P. subst t.
  destruct (hrun 100 j w 0) as [[n c]|] eqn:E; [|discriminate H].
  rewrite lt_c in H. change (sz 0) with 0 in H. destruct (Z.ltb_spec 0 (sz n));[|discriminate].
  injection H as <-. destruct (hrun_ok _ _ _ _ _ _ E) as (q&Je&we&Q1&Q3&Q4);change (sz 0) with 0 in *;try lia.
  exists (HM j w v (v + Z.of_nat q) c). split; [|split; [|cbn;lia]].
  - unfold HDR. cbn [mj mw m0 mt mh hj hw h0 te hhalt]. fields. eapply nv_eq; [apply addk_spec, Hx|]. cbn [mt]. lia.
  - unfold HS. cbn [m0 mt mj mw mh]. split; [lia|]. rewrite Z.sub_diag. split; [split; reflexivity|]. exists Je, we.
    replace (Z.to_nat (v + Z.of_nat q - v)) with q by lia. split; assumption.
Qed.
Lemma head_at_ok h m j w x t j' w' : HDR h m -> HS m j w x -> nv t x -> head_at h t = Some (j', w') -> j' = j /\ w' = w.
Proof.
  intros (H1&H2&H3&H4&H5) (B0&HA&Je&we&HE&HX) Ht H. unfold head_at in H.
  pose proof (nsmall_spec Y _ _ (nsub_spec Y _ _ _ _ Ht H3)) as S0. destruct (nsmall (nsub t (h0 h))) as [k| |]; try discriminate H.
  rewrite <- H1, <- H2 in H. rewrite S0 in HA.
  eapply hat_ok; [exact H|lia|exact HA].
Qed.
End Env.
End Head.

Module Step.
Import Individual62.
Import List Arith ZArith Lia Bool. Import ListNotations.
Import Splice Word Mach Num Visit Prof Item Stack Head.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Local Open Scope Z_scope.
Notation "c -->* c'" := (c -[ tm ]->* c') (at level 40).

(* ---- the words of a part of the tape ---- *)
Definition le1 (e : Z) (r : list (nat * word)) : Z := match r with [] => e | (_, w) :: _ => e1 w end.
Fixpoint Rp (its : list sit) (x e : Z) (rws : list (nat * word)) : Prop :=
  match its, rws with
  | [], [] => True
  | i :: t, (g, w) :: r => sr i <= x /\ good i /\ w = wat i x /\ w <> [] /\ 2 * Z.of_nat g + le1 e r = cat i x /\ Rp t (lat i x) e r
  | _, _ => False end.
Lemma e1_lw h a b : e1 (lw h (a ++ b)) = le1 (e1 (lw h b)) a.
Proof. destruct a as [|[g w] a]; reflexivity. Qed.
Lemma Rl_app a : forall b x h rws, Rl (a ++ b) x h rws <-> exists r1 r2, rws = r1 ++ r2 /\ Rp a x (e1 (lw h r2)) r1 /\ Rl b (L a x) h r2.
Proof.
  induction a as [|i a IH]; intros b x h rws.
  - cbn [Datatypes.app L]. split.
    + intros H. exists (@nil (nat * word)), rws. split; [reflexivity|]. split; [exact I|exact H].
    + intros (r1&r2&->&H1&H2). destruct r1; [exact H2|destruct H1].
  - split.
    + destruct rws as [|[g w] r]; [intros []|]. intros (H1&H2&H3&H4&H5&H6). apply IH in H6 as (r1&r2&->&Q1&Q2). exists ((g, w) :: r1), r2.
      split; [reflexivity|]. split; [|exact Q2]. cbn [Rp]. rewrite e1_lw in H5. repeat (split; [assumption|]). exact Q1.
    + intros (r1&r2&->&H1&H2). destruct r1 as [|[g w] r1]; [destruct H1|]. destruct H1 as (H1&H3&H4&H5&H6&H7). cbn [Datatypes.app Rl]. rewrite e1_lw.
      repeat (split; [assumption|]). apply IH. exists r1, r2. split; [reflexivity|]. split; [exact H7|exact H2].
Qed.
Lemma e1_app a w : w <> [] -> e1 (a ++ w) = e1 w.
Proof. intros H. destruct (exists_last H) as (w0&c&->). unfold e1, Word.eps. rewrite app_assoc, !last_last. reflexivity. Qed.
Lemma at0 i : wat i (sr i) = sw i /\ lat i (sr i) = sl i /\ cat i (sr i) = sc i.
Proof. unfold wat, lat, cat, ix. rewrite Z.sub_diag. cbn [Z.to_nat wn Pn Tn]. split; [reflexivity|]. lia. Qed.

(* two items without a gap are one item *)
Lemma merge_item v iab i ia ir x : Live v (iab ++ i :: ia :: ir) x -> cat i (L iab x) <= 1 ->
  let xj := L iab x in let tb := lat i xj in let i' := SI (wat ia tb ++ wat i xj) xj (lat ia tb) (cat ia tb) in good i' ->
  exists v', cfgV v' = cfgV v /\ vt v' = vt v /\ vJ v' = vJ v /\ vh v' = vh v /\ Live v' (iab ++ i' :: ir) x.
Proof.
  intros (Hok&HR&Hg) Hc xj tb i' Hgood. apply Rl_app in HR as (r1&r2&E&R1&R2).
  destruct r2 as [|[g w] r2]; [destruct R2|]. destruct R2 as (A1&A2&A3&A4&A5&R2). destruct r2 as [|[g2 w2] r2]; [destruct R2|].
  destruct R2 as (B1&B2&B3&B4&B5&R2). cbn [lw] in A5. pose proof (e1_01 w2). assert (g = O) as -> by lia.
  set (rn := r1 ++ (g2, w2 ++ w) :: r2). pose proof (at0 i') as (Q1&Q2&Q3). change (sr i') with (L iab x) in Q1, Q2, Q3.
  assert (row (vJ v) (vh v) rn = row (vJ v) (vh v) (rev (vws v))) as F.
  { rewrite E. apply row_same. cbn [row]. rewrite enc_app,Str_app_assoc. reflexivity. }
  exists (mkV (vJ v) (vh v) (rev rn) (vge v) (vt v)). split; [unfold cfgV; cbn [vJ vh vws vge vt]; rewrite rev_involutive,F; reflexivity|]. do 3 (split; [reflexivity|]).
  split; [|split].
  - exact Hok.
  - cbn [vh vws]. rewrite rev_involutive. apply Rl_app. exists r1, ((g2, w2 ++ w) :: r2). split; [reflexivity|]. split.
    + cbn [lw] in *. rewrite e1_app by assumption. exact R1.
    + cbn [Rl]. rewrite Q1, Q2, Q3. split; [apply Z.le_refl|]. split; [exact Hgood|]. split; [change (sw i') with (wat ia tb ++ wat i xj); rewrite B3, A3; reflexivity|].
      split; [destruct w2; [congruence|discriminate]|]. split; [exact B5|exact R2].
  - cbn [vge vh vws]. rewrite rev_involutive. rewrite E in Hg. unfold rn. rewrite e1_lw in *. cbn [lw] in *. rewrite e1_app by assumption. exact Hg.
Qed.
(* the leftmost item joins the head *)
Lemma merge_head v iab i x : Live v (iab ++ [i]) x -> cat i (L iab x) <= 1 ->
  exists v', cfgV v' = cfgV v /\ vt v' = vt v /\ vJ v' = vJ v /\ vh v' = vh v ++ wat i (L iab x) /\ Live v' iab x.
Proof.
  intros (Hok&HR&Hg) Hc. apply Rl_app in HR as (r1&r2&E&R1&R2).
  destruct r2 as [|[g w] r2]; [destruct R2|]. destruct R2 as (A1&A2&A3&A4&A5&R2). destruct r2 as [|]; [|destruct R2].
  cbn [lw] in A5. pose proof (e1_01 (vh v)). assert (g = O) as -> by lia.
  assert (row (vJ v) (vh v ++ w) r1 = row (vJ v) (vh v) (rev (vws v))) as F.
  { rewrite E, <- (app_nil_r r1) at 1. apply row_same. cbn [row].
    unfold endword,at_head. rewrite enc_app, <-app_assoc,Str_app_assoc. reflexivity. }
  exists (mkV (vJ v) (vh v ++ w) (rev r1) (vge v) (vt v)). split; [unfold cfgV; cbn [vJ vh vws vge vt]; rewrite rev_involutive,F; reflexivity|]. do 2 (split; [reflexivity|]).
  split; [cbn [vh]; rewrite A3; reflexivity|]. split; [|split].
  - exact Hok.
  - cbn [vh vws]. rewrite rev_involutive. rewrite <- (app_nil_r iab). apply Rl_app. exists r1, (@nil (nat * word)). split; [symmetry; apply app_nil_r|]. split; [|exact I].
    cbn [lw] in *. rewrite e1_app by assumption. exact R1.
  - cbn [vge vh vws]. rewrite rev_involutive. rewrite E, e1_lw in Hg. rewrite <- (app_nil_r r1), e1_lw. cbn [lw] in *. rewrite e1_app by assumption. exact Hg.
Qed.

(* ---- single visits ---- *)
Lemma vgo_step v its x m : Live v its x -> HS m (vJ v) (vh v) (L its x) -> badl its x = false -> ~ PassAt its x (mt m) ->
  exists J1 h1 rws' o, sweep (vJ v) (vh v) (rev (vws v)) J1 h1 rws' o true /\ Rl its (x + 1) h1 rws' /\
    2 * Z.of_nat o + e1 (lw h1 rws') = 1 + e1 (lw (vh v) (rev (vws v))) /\ HS m J1 h1 (L its (x + 1)).
Proof.
  intros (Hok&HR&Hg) HH0 HB HN.
  pose proof (visit its x (vh v) (rev (vws v)) (vJ v) HR HB) as V.
  destruct (L_S its x (Rl_Rdy _ _ _ _ HR)) as [EL _]. destruct (pas its x) eqn:HP; cbn [bz] in EL.
  - destruct HH0 as (B0&HA&Je&we&HE&HX). assert (L its x <> mt m) as Hne by (intros Q; apply HN; split; assumption).
    replace (Z.to_nat (mt m - L its x)) with (S (Z.to_nat (mt m - L its (x + 1)))) in HE by lia. destruct HE as (J1&w1&o&A1&E1&HE).
    rewrite A1 in V. destruct (V E1) as (rws'&o'&V1&V2&V3). exists J1, w1, rws', o'. split; [exact V1|]. split; [exact V2|]. split; [exact V3|].
    split; [lia|]. split; [|exists Je, we; split; assumption].
    replace (Z.to_nat (L its (x + 1) - m0 m)) with (S (Z.to_nat (L its x - m0 m))) by lia. eapply hsteps_snoc; eassumption.
  - destruct V as (rws'&o'&V1&V2&V3). exists (vJ v), (vh v), rws', o'. rewrite EL, Z.add_0_r. auto.
Qed.
(* the visit after the full frame leaves a new [2] at the right end *)
Lemma vis_new v its x m : Live v its x -> vt v = false -> HS m (vJ v) (vh v) (L its x) -> badl its x = false -> ~ PassAt its x (mt m) -> 0 <= x - 1 ->
  good (SI [2%nat] 0 (x + 1) (x - 1)) ->
  exists v', cfgV v -->* cfgV v' /\ Live v' (SI [2%nat] 0 (x + 1) (x - 1) :: its) 0 /\ vt v' = true /\ HS m (vJ v') (vh v') (L its (x + 1)).
Proof.
  intros HL Ht HH0 HB HN HK Hgood. destruct (vgo_step _ _ _ _ HL HH0 HB HN) as (J1&h1&rws'&o&V1&V2&V3&V4). destruct HL as (Hok&HR&Hg).
  pose proof (e1_01 (lw h1 rws')). destruct (vge v + o)%nat as [|ge2] eqn:Eg; [lia|].
  destruct (sweep_new _ _ _ _ _ _ Hok Ht Eg V1) as [S1 S2]. eexists. split; [exact S1|]. cbn [vt vJ vh]. split; [|split; [reflexivity|exact V4]].
  split; [exact S2|]. cbn [vh vws vge]. rewrite rev_app_distr, rev_involutive. cbn [rev Datatypes.app]. split; [|reflexivity].
  pose proof (at0 (SI [2%nat] 0 (x + 1) (x - 1))) as (Q1&Q2&Q3). cbn [sr sw sl sc] in Q1, Q2, Q3. cbn [Rl]. rewrite Q1, Q2, Q3.
  fields; cbn [sr]; first [discriminate|lia].
Qed.
(* A penetration and the next return are one event on this orbit. *)
Definition born x := SI [2%nat] 0 (x+2) x.
Lemma paired v its x m j w o :
 Live v its x -> vt v=true -> pas its x=true -> badl its (x+1)=false ->
 safe (vJ v) (vh v)=HStep j w o false ->
 2*Z.of_nat o+e1 w=1+e1 (vh v) ->
 HS m j w (L its x+1) -> L its x+1<mt m -> good (born x) ->
 exists v', cfgV v -->* cfgV v' /\ Live v' (born x::its) 0 /\ vt v'=true /\
   HS m (vJ v') (vh v') (L (born x::its) 0).
Proof.
 intros F V P W J O H B G.
 pose proof F as (_&HR&X). apply Rl_Rdy in HR.
 destruct (vis_head _ _ _ _ _ _ _ F V (pas_nobad _ _ HR P) P J O) as (v1&R1&F1&V1&A1&B1).
 destruct (L_S _ _ HR) as [E _]. rewrite P in E. cbn [bz] in E.
 rewrite <-E,<-A1,<-B1 in H.
 assert (0<=x) by (pose proof (e1_01 (lw (vh v) (rev (vws v))));lia).
 destruct (vis_new _ _ _ _ F1 V1 H W ltac:(intros [_ N];lia) ltac:(lia))
   as (v2&R2&F2&V2&H2);replace (x+1-1) with x in * by lia;replace (x+1+1) with (x+2) in * by lia.
 - exact G.
 - exists v2. split; [eapply evstep_trans;eassumption|]. split;[exact F2|]. split;[exact V2|].
   cbn [L]. change 0 with (sr (born x)). rewrite (proj1 (proj2 (at0 (born x)))). exact H2.
Qed.

Lemma vis_end v its x m : Live v its x -> vt v = true -> HS m (vJ v) (vh v) (mt m) -> mh m = true -> pas its x = true -> its <> [] -> halts tm (cfgV v).
Proof.
  intros HL Ht (_&_&Je&we&HE&HX) Hm HP Hl. rewrite Z.sub_diag in HE. destruct HE as [-> ->]. rewrite Hm in HX. cbn [hend] in HX.
  destruct HL as (_&HR&Hg).
  pose proof (visit its x (vh v) (rev (vws v)) (vJ v) HR (pas_nobad _ _ (Rl_Rdy _ _ _ _ HR) HP)) as V.
  rewrite HP,HX in V. destruct V as [Hw V]. unfold cfgV. rewrite Ht. unfold root.
  destruct (vge v) as [|g].
  - apply V. left. intro E. rewrite E in HR,Hg. destruct its; [|contradiction].
    contradiction.
  - apply stop_strong. intro l. apply V. right. eauto.
Qed.
End Step.

Module Run.
Import Individual62.
Import List Arith ZArith Lia Bool. Import ListNotations.
Import Splice Word Mach Num Visit Prof Item Stack Head Step.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Local Open Scope Z_scope.
Notation "c -->* c'" := (c -[ tm ]->* c') (at level 40).

Section Env.
Variable Y : list BinNums.N.
Notation nv := (Num.nv Y).
Variable lookup : word -> option prof.
Hypothesis Hlk : forall w p, lookup w = Some p -> exists N F, PS w p N F.
Notation STK := (Stack.STK Y).
Notation BK := (Stack.BK Y).
Notation HDR := (Head.HDR Y).

Definition INV (s : mst) (v : VS) (its : list sit) (x : Z) : Prop := exists m D,
  Live v its x /\ STK (stk s) its x D /\ HDR (hd s) m /\ HS m (vJ v) (vh v) (L its x) /\ vt v = true.

Lemma inv_adv st v its x m D x1 : Live v its x -> STK st its x D -> vt v = true -> HS m (vJ v) (vh v) (L its x) -> x <= x1 -> le_o x1 D ->
  (forall y, x <= y < x1 -> ~ PassAt its y (mt m)) ->
  exists v', cfgV v -->* cfgV v' /\ Live v' its x1 /\ STK st its x1 D /\ vt v' = true /\ HS m (vJ v') (vh v') (L its x1).
Proof.
  intros HL HS0 Ht Hh Hx HD HN. destruct (advance (Z.to_nat (x1 - x)) v its x m HL Ht Hh) as (v'&S1&L1&T1&H1).
  - intros y Hy. split; [|apply HN; lia]. eapply STK_nobad; [exact HS0|lia|]. destruct D; [cbn [le_o] in HD; lia|exact I].
  - replace (x + Z.of_nat (Z.to_nat (x1 - x))) with x1 in * by lia. exists v'. fields; eapply STK_adv; eassumption.
Qed.
Lemma leaf_BK it i N F b : IT Y it i N F -> leaf it = Some b -> exists d, BK b [i] (sr i) d.
Proof.
 intros I E. destruct (leaf_ok Y _ _ _ _ _ I E) as (s&d&->&G&(v&A&B&C)&<-&T).
 exists v,i,N,F. fields;lia.
Qed.
Lemma BK_ne b : forall its x0 d, BK b its x0 d -> its <> [].
Proof.
  induction b as [it s|l IHl r IHr lf s]; intros its x0 d H.
  - destruct H as (i&N&F&->&_). discriminate.
  - destruct H as (il&ir&da&db&->&H1&_). specialize (IHr _ _ _ H1). destruct ir; [congruence|discriminate].
Qed.

(* the failing item is glued to its left neighbour *)
Lemma do_merge_ok s v its x m : Live v its x -> STK (stk s) its x (Some x) -> HDR (hd s) m -> HS m (vJ v) (vh v) (L its x) -> vt v = true ->
  forall s', do_merge lookup s = Some s' -> exists v' its', cfgV v' = cfgV v /\ INV s' v' its' x.
Proof.
  intros HL HS0 HD Hh Hp s' H. unfold do_merge in H. cbv zeta in H. pose proof HD as (_&_&_&D4&_). pose proof Hh as [B0 _].
  destruct (findb (stk s) [] (te (hd s))) as [[[[itb sb] below] above]|] eqn:Ef; [|discriminate H].
  pose proof (findb_ok Y x _ _ _ _ _ [] _ [] its _ eq_refl HS0 D4 ltac:(cbn [L];lia) Ef) as R.
  cbn [List.app] in R. destruct R as (i&iab&ibl&D1&->&F1&F2&F3).
  remember (L iab x) as xj eqn:F4 in F2,F3. symmetry in F4.
  destruct (state itb (sdl sb)) as [[[wb tb] cb]|] eqn:Es; [|discriminate H].
  pose proof F2 as (i1&N1&F0&Qi&ITb&Xb&_&_&Nb&_). injection Qi as <-.
  destruct (state_ok Y _ _ _ _ _ _ _ _ _ ITb Nb ltac:(lia) Es) as (Wb&Tb&Cb).
  pose proof (nsmall_spec Y _ _ Cb) as SMc. destruct (nsmall cb) as [c| |]; try discriminate H.
  match type of H with (if ?X then _ else _) = _ => destruct X eqn:Ec; [|discriminate H] end.
  assert (cat i xj <= 1) as Hc1.
  { rewrite le_c,Z.leb_le,sz1 in Ec. lia. }
  assert (L (iab ++ i :: ibl) x = L ibl (lat i xj)) as EL by (rewrite L_app, F4; reflexivity).
  destruct below as [|e rest].
  - destruct F3 as [-> ->]. destruct (head_at (hd s) tb) as [[j w]|] eqn:Eh; [|discriminate H].
    cbn [L] in EL. rewrite EL in *. destruct (head_at_ok Y _ _ _ _ _ _ _ _ HD Hh Tb Eh) as [-> ->].
    destruct (mkhead (vJ v) (vh v ++ wb) (sdl sb)) as [h|] eqn:Em; [|discriminate H]. destruct (mkhead_ok Y _ _ _ _ _ Em Nb) as (m'&M1&M2&M3).
    destruct (merge_head v iab i x HL ltac:(rewrite F4; exact Hc1)) as (v'&V1&V2&V3&V4&V5). rewrite F4 in V4.
    destruct (pushes above [] (te h)) as [st|] eqn:Ep; [|discriminate H]. injection H as <-.
    pose proof M1 as (_&_&_&M4&_). pose proof M2 as [M5 _].
    assert (STK [] [] (L iab x) None) as SN by (split; reflexivity).
    destruct (pushes_ok Y _ _ _ _ _ _ _ _ _ F1 SN M4 ltac:(cbn [L]; lia) Ep) as [D2 G].
    rewrite app_nil_r in G. exists v', iab. split; [exact V1|]. exists m', D2. cbn [stk hd]. fields.
    { rewrite V3, V4, F4, <- Wb; exact M2. } rewrite V2. exact Hp.
  - destruct F3 as (ie&ir&db&da&d1&hv&->&_&G1&G2&_).
    destruct (rmost (eb e) rest (te (hd s))) as [[ita below']|] eqn:Er; [|discriminate H].
    destruct (rmost_ok Y _ _ _ _ _ _ _ _ _ _ _ G1 G2 D4 ltac:(rewrite <- L_app; lia) Er) as (ia&ir'&sa&da'&D3&Q3&Ra&Rs).
    rewrite Q3 in *. clear Q3 G1 G2. destruct Ra as (i2&Na&Fa&Qi2&ITa&Xa&_). injection Qi2 as <-.
    destruct (state ita tb) as [[[wa la] ca]|] eqn:Esa; [|discriminate H].
    destruct (state_ok Y _ _ _ _ _ _ _ _ _ ITa Tb ltac:(lia) Esa) as (Wa&Ta&Ca).
    destruct (lookup (wa ++ wb)) as [p|] eqn:El; [|discriminate H]. destruct (Hlk _ _ El) as (Np&Fp&HP). rewrite Wa, Wb in HP.
    destruct (leaf (mkitem p (sdl sb) la ca)) as [b|] eqn:Eb; [|discriminate H].
    set (i' := SI (wat ia (lat i xj) ++ wat i xj) xj (lat ia (lat i xj)) (cat ia (lat i xj))).
    assert (good i') as Hgood by exact (prof_good _ _ _ _ HP).
    pose proof (mkitem_IT Y p _ _ _ _ _ _ _ _ _ HP Nb Ta Ca) as ITn.
    destruct (leaf_BK _ i' _ _ b ITn Eb) as [dn BN].
    pose proof (at0 i') as (_&At&_). change (sr i') with xj in At, BN. change (sl i') with (lat ia (lat i xj)) in At.
    destruct (push b below' (te (hd s))) as [st1|] eqn:E1; [|discriminate H]. destruct (pushes above st1 (te (hd s))) as [st2|] eqn:E2; [|discriminate H]. injection H as <-.
    assert (L (iab ++ i' :: ir') x = L (iab ++ i :: ia :: ir') x) as EL2 by (rewrite !L_app, F4; cbn [L]; rewrite At; reflexivity).
    assert (L ir' (lat ia (lat i xj)) = L (iab ++ i :: ia :: ir') x) as EL3 by (rewrite L_app, F4; reflexivity).
    destruct (push_ok Y _ _ _ _ [i'] ir' xj _ D3 _ BN ltac:(cbn [L]; rewrite At; exact Rs) D4 ltac:(cbn [L]; rewrite At, EL3; lia) E1) as [d2 P1].
    destruct (pushes_ok Y _ _ _ _ _ _ _ _ _ F1 ltac:(rewrite F4; exact P1) D4 ltac:(rewrite <- L_app; cbn [Datatypes.app]; rewrite EL2; lia) E2) as [D5 P2].
    destruct (merge_item v iab i ia ir' x HL ltac:(rewrite F4; exact Hc1)) as (v'&V1&V2&V3&V4&V5); [rewrite F4; exact Hgood|]. rewrite F4 in V5. fold i' in V5.
    exists v', (iab ++ i' :: ir'). split; [exact V1|]. exists m, D5. cbn [stk hd]. fields.
    { rewrite V3, V4, EL2; exact Hh. } rewrite V2. exact Hp.
Qed.

(* the full frame has left a [2] *)
Lemma due_ok st its x D n v : STK st its x D -> nv n v ->
 match due st n with
 | Some Lt => match D with None => True | Some d => v<d end
 | Some Gt => exists d,D=Some d /\ d<v
 | _ => True end.
Proof.
 destruct st as [|e st];[intros [_ ->] _;exact I|].
 intros (_&_&_&_&d&_&_&->&_&_&V&_) N.
 pose proof (ncmp_spec Y _ _ _ _ N V) as C. cbn [due].
 destruct (ncmp _ _) as [[| |]|];try exact I;[exact C|exists d;auto].
Qed.

Definition RES (v : VS) (r : mst + bool) : Prop := match r with
  | inl s' => exists v' its' x', cfgV v -->* cfgV v' /\ INV s' v' its' x' | inr true => halts tm (cfgV v) | inr false => True end.
Lemma expose_ok s v its x m D xn : Live v its x -> STK (stk s) its x D ->
 HDR (hd s) m -> HS m (vJ v) (vh v) (L its x) -> vt v = true -> nv xn x ->
 PassAt its x (mt m) -> RES v (expose lookup s xn).
Proof.
 intros HL S HD Hh Ht Hx [P Q]. pose proof HD as (_&_&_&D4&D5). rewrite Q in Hh. unfold expose.
 destruct (hhalt (hd s)) eqn:Eh.
 - destruct (stk s) as [|e rest];[exact I|].
   destruct S as (ie&ir&db&da&d1&hv&->&_&G&_). apply BK_ne in G.
   eapply vis_end;try eassumption. destruct ie;[congruence|discriminate].
 - pose proof (due_ok _ _ _ _ _ _ S (addk_spec Y _ i1 _ Hx)) as B. rewrite sz1 in B.
   destruct (due _ _) as [[| |]|];try exact I.
   destruct (head_at (hd s) (te (hd s))) as [[j w]|] eqn:Ea; [|exact I]. destruct (head_at_ok Y _ _ _ _ _ _ _ _ HD Hh D4 Ea) as [-> ->].
   destruct Hh as (_&_&Je&we&HE&HX). rewrite Z.sub_diag in HE. destruct HE as [-> ->]. rewrite D5 in HX. destruct HX as (J1&w1&o&A1&A2). rewrite (safe_act _ _ _ A1 ltac:(discriminate)).
   destruct (mkhead J1 w1 (addk (te (hd s)) i1)) as [h|] eqn:Em; [|exact I]. destruct (mkhead_ok Y _ _ _ _ _ Em (addk_spec Y _ i1 _ D4)) as (m'&M1&M2&M3). rewrite sz1 in M2,M3.
   cbn beta iota. unfold inject. destruct (lookup [2%nat]) as [p|] eqn:El; [|exact I]. destruct (Hlk _ _ El) as (N&F&HP).
   assert (G:good (born x)) by exact (prof_good _ _ _ _ HP).
   pose proof (STK_nobad _ _ _ _ _ S (x+1) ltac:(lia) B) as W.
   rewrite <-Q in M2,M3.
   destruct (paired _ _ _ _ _ _ _ HL Ht P W A1 A2 M2 M3 G) as (v'&R&L1&T1&H1).
   set (i:=born x) in *. pose proof M1 as (_&_&D3&D4'&_).
   destruct (leaf _) as [b|] eqn:Eb;[|exact I].
   assert (IT Y (mkitem p zero (addk xn i2) xn) i N F) as ITn.
   { apply mkitem_IT; [exact HP|apply zero_spec|apply addk_spec,Hx|exact Hx]. }
   destruct (leaf_BK _ i _ _ b ITn Eb) as [dn BN].
   change (sr i) with 0 in BN.
   pose proof (at0 i) as (_&At&_). change (lat i 0=x+2) in At.
   assert (STK (stk s) its (x+2) D) as S1 by (eapply STK_adv;[exact S|lia|destruct D;[cbn;lia|exact I]]).
   pose proof H1 as [B1 _].
   destruct (push b (stk s) (te h)) as [st|] eqn:E;[|exact I].
   destruct (push_ok Y _ _ _ _ [i] its 0 _ D _ BN ltac:(cbn [L]; rewrite At;exact S1)
     D4' ltac:(exact (proj2 B1)) E) as [d Ps].
   assert (forall st n, (exists D,STK st (i::its) 0 D) -> RES v (inl (St h st n))) as Fin.
   { intros st' n [D' P']. exists v',(i::its),0. split;[exact R|]. exists m',D'.
     cbn [stk hd]. fields. }
   cbv zeta. match goal with |- RES _ (ret (if ?a then _ else _)) => destruct a end;
    apply Fin; [|eauto]. unfold compact.
   destruct (pack 24 st _ _) as [st'|] eqn:Z;[|eauto].
   eapply (pack_ok Y);[exact Ps|apply addk_spec,D3| |exact D4'| |exact Z];
     cbn [Datatypes.app];rewrite ?szm1;lia.
Qed.

End Env.
End Run.

(** * Nine events per round; one period of the tail supplies all later pulses. *)
Module Round.
Import Individual62 List Arith ZArith Lia Bool ListNotations Word Mach Splice Visit Prof Item Stack Head Step.
Local Open Scope Z_scope.
Notation "c -->* c'" := (c -[ tm ]->* c') (at level 40).

Definition loss w n := 2 * Tn w n - Pn w n.
Fixpoint need w n :=
 match n with O => 0 | S n =>
   if a_take (act (wn w n)) then Z.max (need w n) (loss w n + 2) else need w n
 end.
Lemma needed w n m : (m<n)%nat -> a_take (act (wn w m))=true -> loss w m+2 <= need w n.
Proof.
 induction n; [lia|]. cbn [need]. intros H A.
 destruct (Nat.eq_dec n m) as [->|N]; [rewrite A;lia|].
 specialize (IHn ltac:(lia) A). destruct (a_take (act (wn w n))); [(eapply Z.le_trans;[exact IHn|apply Z.le_max_l])|exact IHn].
Qed.
Definition clear_to i x := forall t, sr i <= t < x -> tkat i t=true -> 2<=cat i t.
Definition track i x v l c := sr i <= x /\ wat i x=v /\ lat i x=l /\ cat i x=c /\ clear_to i x.
Lemma block i x v l c n : track i x v l c -> need v n <= c ->
 track i (x+Z.of_nat n) (wn v n) (l+Pn v n) (c-loss v n).
Proof.
 intros (R&<-&<-&<-&E) H.
 assert (I : forall m, ix i (x+Z.of_nat m) = (ix i x + m)%nat) by (unfold ix; intros;lia).
 unfold track. unfold wat in H |- *. unfold lat,cat,loss. rewrite I,wn_add,Pn_add,Tn_add.
 repeat split; try lia.
 intros t T A. destruct (Z_lt_ge_dec t x); [apply E; [lia|assumption]|].
 set (m:=Z.to_nat(t-x)).
 replace t with (x+Z.of_nat m) in A |- * by (unfold m;lia).
 unfold tkat,wat in A. rewrite I,wn_add in A.
 unfold cat. rewrite I,Pn_add,Tn_add. unfold cat in H.
 pose proof (needed _ n m ltac:(unfold m;lia) A). unfold loss in *. lia.
Qed.

Lemma loop12 i x v l c k :
 wn v 12=v -> 0<=loss v 12 -> 0<=k ->
 track i x v l c -> need v 12 <= c-(k-1)*loss v 12 ->
 track i (x+12*k) v (l+k*Pn v 12) (c-k*loss v 12).
Proof.
 intros E D N H. rewrite <- (Z2Nat.id _ N). generalize (Z.to_nat k). clear N k. intro n.
 induction n as [|n IH]; intro M.
 - change (Z.of_nat 0) with 0. rewrite Z.mul_0_r,!Z.mul_0_l,!Z.add_0_r,Z.sub_0_r. exact H.
 - rewrite Nat2Z.inj_succ in M |- *. set (k:=Z.of_nat n) in *.
   pose proof (block _ _ _ _ _ 12 (IH ltac:(nia)) ltac:(nia)) as G.
   rewrite E in G. change (Z.of_nat 12) with 12 in G.
   replace (x+12*Z.succ k) with (x+12*k+12) by ring.
   rewrite !Z.mul_succ_l, (Z.add_assoc l), Z.sub_add_distr. exact G.
Qed.

Lemma calc i n t w l c :
 let k := (t-sr i-Z.of_nat n)/12 in
 wn (sw i) n=w -> wn w 12=w -> 0<=loss w 12 ->
 0<=k -> t=sr i+Z.of_nat n+12*k ->
 need (sw i) n <= sc i ->
 need w 12 <= sc i-loss (sw i) n-(k-1)*loss w 12 ->
 l=sl i+Pn (sw i) n+k*Pn w 12 ->
 c=sc i-loss (sw i) n-k*loss w 12 ->
 track i t w l c.
Proof.
 intros k E A D N B P Q -> ->. rewrite B.
 apply loop12; try assumption. rewrite <-E.
 apply block; [|exact P]. unfold track,wat,ix,lat,cat,clear_to.
 unfold ix. rewrite Z.sub_diag. cbn. repeat split; intros;lia.
Qed.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Ltac measure n :=
 apply (calc _ n); cbv zeta; cbn [sr sw sl sc];
 repeat match goal with
 | |- context [need ?w ?n] => let t:=eval vm_compute in (need w n) in change (need w n) with t
 | |- context [loss ?w ?n] => let t:=eval vm_compute in (loss w n) in change (loss w n) with t
 | |- context [Pn ?w ?n] => let t:=eval vm_compute in (Pn w n) in change (Pn w n) with t
 | |- context [wn ?w ?n] => let t:=eval vm_compute in (wn w n) in change (wn w n) with t
 end; solve [reflexivity|lia].
Lemma at_pulse i t w l c :
 a_pass (act w)=true -> track i t w l c -> PassAt [i] t l.
Proof.
 intros P (_&H&E&_). split; [cbn [pas]; unfold psat;rewrite H,P;reflexivity|exact E].
Qed.
Ltac pulse n :=
 match goal with |- PassAt [?i] _ _ =>
   let v:=eval vm_compute in (wn (sw i) n) in
   eapply at_pulse with (w:=v); [reflexivity|measure n] end.

Lemma top k r l c d delta q :
 (k=2%nat /\ d=12 /\ delta=4 \/ (k=4%nat \/ k=6%nat) /\ d=24 /\ delta=0) ->
 24<=q -> q mod 24=0 -> c>=8*q+16-delta ->
 let a:=SI [k;2;8;5]%nat r l c in let z:=r+d in
 track a (z+32*q-1) [k;2]%nat (l+8*q) (c-8*q+delta) /\
 PassAt [a] (z+8*q) (l+2*q) /\ PassAt [a] (z+20*q) (l+5*q) /\ PassAt [a] (z+24*q) (l+6*q).
Proof.
 intros [(->&->&->)|[[-> | ->] [-> ->]]] Q R D; cbv zeta; split.
 1: measure 23%nat.
 1: split; [|split]; pulse 24%nat.
 1,3: measure 35%nat.
 all: split; [|split]; pulse 36%nat.
Qed.
Lemma inserted q z : 24<=q -> q mod 24=0 -> z>=16*q+12 ->
 let x:=z+8*q in let y:=48*q-3 in let t:=64*q-3 in
 track (born x) (96*q-11) [6%nat] (z+32*q-1) (z-16*q+1) /\
 PassAt [born x] y (z+20*q) /\ PassAt [born x] t (z+24*q) /\
 track (born y) (128*q-7) [5;5]%nat (80*q-4) (16*q-6) /\
 PassAt [born y] t t /\ track (born t) (256*q-23) [6%nat] (128*q-7) 1.
Proof.
 intros Q R Z. cbv zeta. unfold born.
 split; [measure 1%nat|]. split; [pulse 9%nat|]. split; [pulse 9%nat|].
 split; [measure 5%nat|]. split; [pulse 9%nat|measure 1%nat].
Qed.
Lemma collisions q z : 24<=q -> q mod 24=0 -> z>=16*q+12 ->
 (z mod 12=9 \/ z mod 12=3) ->
 track (SI [5;5;6]%nat (256*q-23) (80*q-4) (16*q-6)) (320*q-35) [8%nat] (96*q-11) 1 /\
 track (SI [6;8]%nat (320*q-35) (z+32*q-1) (z-16*q+1)) (3*z+272*q-30) [8;5]%nat (z+32*q-1) 0.
Proof.
 intros Q R Z M. split; [measure 24%nat|]. destruct M; [measure 8%nat|measure 2%nat].
Qed.

Fixpoint birth q d r n := match n with
 | O=>r | S m=>3*(birth q d r m+d)+272*q-30 end.

Lemma many q d r n :
 24<=q -> q mod 24=0 -> (d=12 \/ d=24) -> 16*q<=r ->
 (r mod 12=9 \/ r mod 12=3) ->
 birth q d r n mod 12=r mod 12 /\ 16*q*2^(Z.of_nat n)<=birth q d r n.
Proof.
 intros Q M D R P. induction n as [|n [I G]]; cbn [birth].
 - rewrite Z.mul_1_r. auto.
 - rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. split; [lia|nia].
Qed.

Definition window its a b := forall x, a <= x < b -> badl its x = false.
Lemma guard i t w l c its u x :
  track i t w l c -> window its u l -> sr i <= x -> u <= lat i x -> window (i::its) x t.
Proof.
  intros (_&_&E&_&G) W X U z Z0.
  cbn [badl]. assert ((tkat i z && (cat i z <=? 1))=false)%bool as K.
  { destruct (tkat i z) eqn:T; [cbn;apply Z.leb_gt; specialize (G z ltac:(lia) T);lia|reflexivity]. }
  rewrite K. destruct (psat i z) eqn:P; [|reflexivity]. apply W.
  pose proof (lat_S i z ltac:(lia)) as D. rewrite P in D. cbn [bz] in D.
  pose proof (lat_mono i x z ltac:(lia)). pose proof (lat_mono i (z+1) t ltac:(lia)). lia.
Qed.
Definition stage v0 its x m := exists v, cfgV v0 -->* cfgV v /\ Live v its x /\
  vt v=true /\ HS m (vJ v) (vh v) (L its x).
Lemma skip v0 its x m a t : stage v0 its x m -> window its x a -> x<=t<=a ->
 L its t <= mt m -> stage v0 its t m.
Proof.
 intros (v & R & F & T & H) W B D.
 pose proof F as (_&Q&_). apply Rl_Rdy in Q.
 destruct (advance (Z.to_nat (t-x)) _ _ _ _ F T H) as (v' & S & V).
 - intros y Y. split; [apply W;lia|]. intro P. pose proof (PA_after its x y (mt m) t Q ltac:(lia) P ltac:(lia)); lia.
 - replace (x + Z.of_nat (Z.to_nat (t-x))) with t in V by lia.
   exists v';split; [eapply evstep_trans; eassumption|exact V].
Qed.
Lemma known i : (match get (sw i) with Some _ => true | _ => false end) = true -> good i.
Proof.
 destruct (get (sw i)) eqn:E;[|discriminate]. destruct (tab_ok _ _ E) as (n&f&H).
 intro; exact (prof_good _ _ _ _ H).
Qed.
Definition fire m m' w T := mt m=T /\ T+1<mt m' /\
  hsteps (Z.to_nat (T-m0 m)) (mj m) (mw m) false w /\
  safe false w = HStep (mj m') (mw m') 1%nat false /\
  2 + e1 (mw m') = 1 + e1 w /\ HS m' (mj m') (mw m') (T+1).
Lemma emit v0 its x m a y T m' w :
 stage v0 its x m -> window its x a -> PassAt its y T ->
 0<=y -> x<=y -> y+2<=a -> fire m m' w T -> stage v0 (born y::its) 0 m'.
Proof.
 intros A W [P E] D X B (M&M'&Q&J&O&H).
 destruct (skip _ _ _ _ _ y A W ltac:(lia) ltac:(lia)) as (v&R&F&V&_&I&_).
 rewrite E in I. destruct (hsteps_det _ _ _ _ _ _ _ I Q) as [U Z].
 assert (J0:safe (vJ v) (vh v)=HStep (mj m') (mw m') 1%nat false) by now rewrite U,Z.
 rewrite <-Z in O.
 rewrite <-E in H,M'.
 destruct (paired _ _ _ _ _ _ _ F V P (W (y+1) ltac:(lia)) J0 O H M' ltac:(apply known;reflexivity))
   as (v2&R2&F2&V2&H2).
 exists v2. split; [eapply evstep_trans;eassumption|]. auto.
Qed.
Lemma fuse a b its t w u c v l e x m v0 :
 track a t w u c -> track b u v l e ->
 stage v0 (a::b::its) x m -> window (a::b::its) x t ->
 x<=t -> c<=1 -> L its l<=mt m -> good (SI (v++w) t l e) ->
 stage v0 (SI (v++w) t l e :: its) t m.
Proof.
 intros (_&A&B&C&_) (_&D&E&G&_) R W X Y Z P.
 assert (K : L (a::b::its) t=L its l) by (cbn [L]; rewrite B,E;reflexivity).
 destruct (skip _ _ _ _ _ t R W ltac:(lia) ltac:(lia)) as (s&M&F&T&H).
 pose proof (merge_item s [] a b its t F ltac:(cbn [L];lia)) as J.
 cbn [L Datatypes.app] in J. rewrite B,A,D,E,G in J.
 destruct (J P) as (u'&Q&T1&J1&H1&F1).
 exists u'. rewrite Q,T1,J1,H1. rewrite K in H.
 split; [assumption|]. split; [exact F1|]. split; [exact T|].
 set (i:=SI (v++w) t l e). cbn [L]. change t with (sr i). rewrite (proj1 (proj2 (at0 i))). exact H.
Qed.
Definition h1 T := HM false [3;2;3;2]%nat (T+1) (T+4) false.
Definition h2 T := HM false [3;3;2;2]%nat (T+5) (T+6) false.
Definition h3 T := HM false [3;3;3;2]%nat (T-5) T false.
Definition initial_head T := HM false W55 T T false.
Ltac headsteps :=
 cbn [hsteps]; repeat (eexists _,_,_;split;[reflexivity|];split;[vm_compute;reflexivity|]); split; reflexivity.
Ltac firing :=
 unfold fire,HS,hend; cbn [initial_head h1 h2 h3 mj mw m0 mt mh];
 repeat match goal with |- context [Z.to_nat ?x] =>
  first [replace (Z.to_nat x) with 0%nat by lia|replace (Z.to_nat x) with 1%nat by lia|
         replace (Z.to_nat x) with 3%nat by lia|replace (Z.to_nat x) with 5%nat by lia]
 end;
 split;[lia|];split;[lia|];split;[headsteps|];split;[reflexivity|];split;[vm_compute;reflexivity|];
 split;[lia|];split;[headsteps|];eexists _,_;split;[headsteps|];eexists _,_,_;split;[reflexivity|vm_compute;reflexivity].
Lemma phases T :
 fire (initial_head T) (h1 T) W55 T /\ fire (h3 T) (h1 T) W55 T /\
 fire (h1 T) (h2 T) [3;7]%nat (T+4) /\ fire (h2 T) (h3 (T+12)) [3;3;5]%nat (T+6).
Proof. split;[|split;[|split]];firing. Qed.
Lemma transmit i its t u v : PassAt [i] t u -> PassAt its u v -> PassAt (i::its) t v.
Proof. exact (PassAt_app [i] its t u v). Qed.
Lemma upper i t w l c its u a : track i t w l c -> L its l<=u -> a<=t -> L (i::its) a<=u.
Proof.
 intros (_&_&E&_) H A. rewrite <-E in H. eapply Z.le_trans;[apply L_mono, A|exact H].
Qed.
Arguments transmit {_ _ _ _ _}.
Arguments upper {_ _ _ _ _ _ _ _}.
Arguments guard {_ _ _ _ _ _ _} x.
Arguments emit {_ _ _ _ _ _ _} m' w.
Arguments fuse {_ _ _ _ _ _ _ _ _ _ _ _ _}.
Ltac clock := match goal with |- _ <= lat ?i ?x =>
 change (lat i x) with (lat i (sr i)); rewrite (proj1 (proj2 (at0 i))); cbn [sl born];lia end.
Lemma lessen its u t a : window its u t -> a<=t -> window its u a.
Proof. intros W E x B. apply W;lia. Qed.
Definition dia k r l c := SI [k;2;8;5]%nat r l c.
Definition kind k d f :=
 k=2%nat /\ d=12 /\ f=4 \/ (k=4%nat \/ k=6%nat) /\ d=24 /\ f=0.
Lemma orbit k r l c d f q its v0 T x m :
 kind k d f -> 24<=q -> q mod 24=0 -> c>=8*q+16-f -> r>=16*q ->
 (r mod 12=9 \/ r mod 12=3) -> good (dia k r l c) ->
 let a:=dia k r l c in
 stage v0 (a::its) x m -> (m=initial_head T \/ m=h3 T) -> r<=x<=r+d+8*q ->
 window its (lat a x) (l+8*q) ->
 PassAt its (l+2*q) T -> PassAt its (l+5*q) (T+4) -> PassAt its (l+6*q) (T+6) ->
 L its (l+8*q)<=T+12 ->
 let b:=3*(r+d)+272*q-30 in
 stage v0 (dia k b (l+8*q) (c-8*q+f)::its) b (h3 (T+12)).
Proof.
 intros K Q M C R P G a S H X W P1 P2 P3 U b.
 assert (Z : r+d >=16*q+12) by (unfold kind in K;lia).
 destruct (top k r l c d f q K Q M C) as (A&A1&A2&A3).
 destruct (inserted _ _ Q M Z) as (B&B2&B3&E&E3&F).
 destruct (collisions _ _ Q M Z ltac:(unfold kind in K;lia)) as [I J].
 destruct (phases T) as (P0&P4&P5&P6).
 assert (H0:fire m (h1 T) W55 T) by (destruct H as [->| ->];assumption).
 pose proof (guard x A W (proj1 X) (Z.le_refl _)) as WA.
 pose proof (emit (h1 T) W55 S WA (transmit A1 P1) ltac:(lia) (proj2 X) ltac:(lia) H0) as SB.
 pose proof (guard 0 B WA (Z.le_refl 0) ltac:(clock)) as WB.
 pose proof (emit (h2 T) [3;7]%nat SB WB (transmit B2 (transmit A2 P2)) ltac:(lia) ltac:(lia) ltac:(lia) P5) as SC.
 pose proof (guard 0 E (lessen _ _ _ (80*q-4) WB ltac:(lia)) (Z.le_refl 0) ltac:(clock)) as WE.
 pose proof (emit (h3 (T+12)) [3;3;5]%nat SC WE (transmit E3 (transmit B3 (transmit A3 P3))) ltac:(lia) ltac:(lia) ltac:(lia) P6) as SD.
 pose proof (guard 0 F WE (Z.le_refl 0) ltac:(clock)) as WF.
 pose proof (upper A U (Z.le_refl _)) as UA.
 assert (UB:L (born (r+d+8*q)::a::its) (80*q-4)<=mt (h3 (T+12))) by (eapply (upper B UA);lia).
 pose proof (fuse F E SD WF ltac:(lia) ltac:(lia) UB ltac:(apply known;reflexivity)) as SI1.
 pose proof (guard (256*q-23) I WB (Z.le_refl _) ltac:(clock)) as WI.
 pose proof (fuse I B SI1 WI ltac:(lia) ltac:(lia) UA ltac:(apply known;reflexivity)) as SJ.
 pose proof (guard (320*q-35) J WA (Z.le_refl _) ltac:(clock)) as WJ.
 exact (fuse J A SJ WJ ltac:(lia) ltac:(lia) U G).
Qed.
Definition stream its T l q := forall j:Z, 0<=j ->
 let a:=l+j*(8*q) in let t:=T+12*j in
 PassAt its (a+2*q) t /\ PassAt its (a+5*q) (t+4) /\ PassAt its (a+6*q) (t+6).

Lemma cycles k r l c d f q its v0 T x n :
 kind k d f -> 24<=q -> q mod 24=0 -> c>=Z.of_nat n*(8*q-f)+16 -> r>=16*q ->
 (r mod 12=9 \/ r mod 12=3) -> good (dia k r l c) ->
 stage v0 (dia k r l c :: its) x (initial_head T) -> r<=x<=r+d+8*q ->
 let y:=lat (dia k r l c) x in
 y<=l+2*q -> Rdy its y -> window its y (l+Z.of_nat n*(8*q)) -> stream its T l q ->
 (0<n)%nat ->
 let j:=Z.of_nat n in let b:=birth q d r n in
 stage v0 (dia k b (l+j*(8*q)) (c-j*(8*q-f))::its) b (h3 (T+12*j)).
Proof.
 intros K Q M C R P G S X y D A W U.
 assert (Qd:d=12 \/ d=24) by (unfold kind in K;lia).
 induction n as [|n IH];[lia|]. intro N. cbv zeta.
 rewrite Nat2Z.inj_succ, <-Z.add_1_r in C,W |- *.
 set (j:=Z.of_nat n) in *.
 pose proof (many q d r n Q M Qd ltac:(lia) P) as [E B].
 fold j in B.
 assert (R0:birth q d r n>=16*q) by (assert (0<2^j) by (apply Z.pow_pos_nonneg;unfold j;lia);nia).
 assert (E0:exists z m, stage v0 (dia k (birth q d r n) (l+j*(8*q)) (c-j*(8*q-f)) :: its) z m /\
    (m=initial_head (T+12*j) \/ m=h3 (T+12*j)) /\ birth q d r n<=z<=birth q d r n+d+8*q /\
    y<=lat (dia k (birth q d r n) (l+j*(8*q)) (c-j*(8*q-f))) z).
 { destruct (Nat.eq_dec n 0) as [->|H].
   - exists x,(initial_head T). change j with 0. rewrite !Z.mul_0_l,Z.mul_0_r,!Z.add_0_r,Z.sub_0_r.
     cbn [birth]. split;[exact S|]. split;[auto|]. split;[exact X|lia].
   - specialize (IH ltac:(unfold kind in K;nia) ltac:(intros b H1;apply W;nia) ltac:(lia)).
     exists (birth q d r n), (h3 (T+12*j)). split;[exact IH|]. split;[auto|]. split;[lia|].
     set (i:=dia _ _ _ _). change (y<=lat i (sr i)). rewrite (proj1 (proj2 (at0 i))).
     unfold i. cbn [dia sl]. assert (1<=j) by (unfold j;lia); nia. }
 destruct E0 as (z&m&S0&H0&X0&Y0).
 destruct (U j ltac:(unfold j;lia)) as (P1&P2&P3).
 destruct (U (j+1) ltac:(unfold j;lia)) as [P4 _].
 cbn [birth]. rewrite (Z.mul_add_distr_l 12 j 1), Z.mul_1_r, !Z.mul_add_distr_r,!Z.mul_1_l,!Z.add_assoc,Z.sub_add_distr.
 replace (c-j*(8*q-f)-(8*q-f)) with (c-j*(8*q-f)-8*q+f) by lia.
 refine (orbit k _ _ _ d f q its v0 (T+12*j) z m K Q M _ R0 _ G S0 H0 X0 _ P1 P2 P3 _).
 - nia.
 - lia.
 - intros u H. apply W;nia.
 - replace (T+12*j+12) with (T+12*(j+1)) by lia.
   apply (proj1 (PA_le its y (l+(j+1)*(8*q)+2*q) (T+12*(j+1)) (l+j*(8*q)+8*q) A ltac:(nia) ltac:(nia) P4)); nia.
Qed.
Lemma train Y s its y T l q :
 SM Y s its y -> Rdy its y -> L its y=T -> 0<=Sint63.to_Z (sg s) ->
 8*q=12*4^Sint63.to_Z (sg s) -> 24<=q -> y<=l+2*q ->
 PassAt its (l+2*q) T -> PassAt its (l+5*q) (T+4) -> PassAt its (l+6*q) (T+6) ->
 stream its T l q.
Proof.
 unfold SM,SMl. intros M R E B U Q D P1 P2 P3. rewrite E in M.
 destruct (str s) as [t|].
 2:{ specialize (M (l+2*q) D). destruct P1 as [I J]. rewrite J,I in M. exfalso; specialize (M ltac:(lia));congruence. }
 destruct M as (f & (G&a&b&c&[BG HG]&_&_&_&F) & A).
 assert (G=Sint63.to_Z (sg s)) by lia. subst G.
 intros j J. cbv zeta.
 assert (P:forall x h, y<=x -> T<=h -> PassAt its x h ->
   PassAt its (x+j*(8*q)) (h+12*j)).
 { intros x h X H Z.
   destruct (A h H H) as [I K].
   pose proof (PA_unique its y x (f h) h R X I Z K) as L0.
   destruct (A (h+12*j) ltac:(lia) ltac:(lia)) as [_ K1].
   rewrite F in K1,L0.
   replace ((h+12*j) mod 3) with (h mod 3) in K1 by lia.
   rewrite L0,U. replace (4^Sint63.to_Z (sg s)*h+a+dz b c (h mod 3)+j*(12*4^Sint63.to_Z (sg s))) with
    (4^Sint63.to_Z (sg s)*(h+12*j)+a+dz b c (h mod 3)) by ring. exact K1. }
 split;[|split]; rewrite <-Z.add_assoc, (Z.add_comm (j*(8*q))), Z.add_assoc.
 - apply P;lia || assumption.
 - replace (T+12*j+4) with (T+4+12*j) by lia. apply P;lia || assumption.
 - replace (T+12*j+6) with (T+6+12*j) by lia. apply P;lia || assumption.
Qed.
End Round.

Module ClosedJump.
Import List Arith ZArith Znumtheory Lia Bool PrimInt63 Uint63 Sint63 ListNotations.
Import Word Splice Mach Num Visit Prof Item Stack Head Step Run.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Lemma an3 (a b : bool) : (if a then b else false) = true -> a = true /\ b = true.
Proof. destruct a; [auto|discriminate]. Qed.
Section Env.
Variable Y : list BinNums.N.
Notation nv := (Num.nv Y).
Lemma iszero_ok x v : iszero x = true -> nv x v -> v = 0.
Proof. destruct x; cbn [iszero Num.nv]; [apply isz_spec|discriminate]. Qed.
Lemma iszero_sub x y a b : iszero (nsub x y) = true -> nv x a -> nv y b -> a = b.
Proof. intros H Hx Hy. pose proof (iszero_ok _ _ H (nsub_spec Y _ _ _ _ Hx Hy)). lia. Qed.
Lemma csub_ok a b x y : cv a x -> cv b y -> cv (csub a b) (x - y).
Proof. intros H1 H2. pose proof (clc_spec (-1)%sint63 0%sint63 b a 0%sint63 _ _ H2 H1) as G. change (sz (-1)%sint63) with (-1) in G. change (sz 0%sint63) with 0 in G. rewrite Bp_0 in G. replace (x - y) with (-1 * 1 * y + x + 0) by lia. exact G. Qed.
Lemma times_ok n a x : cv a x -> cv (times n a) (sz n * x).
Proof. intros H1. pose proof (clc_spec n 0%sint63 a c0' 0%sint63 _ _ H1 c0_spec) as G. change (sz 0%sint63) with 0 in G. rewrite Bp_0 in G. replace (sz n * x) with (sz n * 1 * x + 0 + 0) by lia. exact G. Qed.
End Env.

(* A fresh excess leaves every previously computed summary valid. *)
Section Extend.
Variable Y : list BinNums.N.
Variable y : BinNums.N.
Local Notation Y' := (Y ++ [y]).
Lemma nv_ext x v : Num.nv Y x v -> Num.nv Y' x v.
Proof.
 revert v. induction x as [c|i a c IH];intro v;[auto|]. cbn [Num.nv]. intros (B&r&t&A&T&E).
 rewrite app_nth1 by exact B. split;[rewrite length_app;lia|]. exists r,t. auto.
Qed.
Lemma IT_ext it i N F : IT Y it i N F -> IT Y' it i N F.
Proof. intros []. constructor; [assumption|apply nv_ext; assumption..]. Qed.
Lemma LT_ext it i N s : LT Y it i N s -> LT Y' it i N s.
Proof.
 unfold LT. destruct (str s) as [t|]; [|auto]. intros (a&b&c&A&B&C&R).
 exists a,b,c. fields; apply nv_ext; assumption.
Qed.
Lemma SMl_ext s its x lo : SMl Y s its x lo -> SMl Y' s its x lo.
Proof.
 unfold SMl. destruct (str s) as [t|]; [|auto].
 intros (f&(G&a&b&c&HG&A&B&C&R)&S). exists f. split;[|exact S].
 exists G,a,b,c. fields; apply nv_ext; assumption.
Qed.
Lemma BK_ext b : forall its x d, BK Y b its x d -> BK Y' b its x d.
Proof.
 induction b as [it s|l IHl r IHr lf s]; intros its x d H; cbn [BK].
 - destruct H as (i&N&F&->&I&X&T&G&D&Q). exists i,N,F. fields; auto using IT_ext, LT_ext, nv_ext.
 - destruct H as (il&ir&da&db&->&R&L&D&K&M). exists il,ir,da,db.
   fields; auto using nv_ext. apply SMl_ext,M.
Qed.
Lemma STK_ext st : forall its x D, Stack.STK Y st its x D -> Stack.STK Y' st its x D.
Proof.
 induction st as [|e st IH]; intros its x D H; [exact H|].
 destruct H as (ie&ir&db&da&d&hv&->&->&Hb&Hs&Hd&K&Hv&M&W).
 exists ie,ir,db,da,d,hv. fields; auto using BK_ext,nv_ext,SMl_ext.
 intros x1 H1 H2. apply SMl_ext; exact (W x1 H1 H2).
Qed.
End Extend.


Lemma HSW t : HS (HM false W55 t t false) false W55 t.
Proof.
  unfold HS. cbn [m0 mt mj mw mh]. split; [lia|]. rewrite Z.sub_diag. split; [split; reflexivity|]. exists false, W55. split; [split; reflexivity|].
  cbn [hend]. eexists _, _, _. split; [reflexivity|vm_compute; reflexivity].
Qed.
Section Env.
Variable Y : list BinNums.N.
Notation nv := (Num.nv Y).
Notation STK := (Stack.STK Y).
Notation BK := (Stack.BK Y).
Lemma topitem_ok st its x D it rest : STK st its x D -> topitem st = Some (it, rest) -> exists i its1 N F da, its = i :: its1 /\ IT Y it i N F /\ sr i <= x /\ STK rest its1 (lat i x) da /\
  D <> None.
Proof.
  destruct st as [|e st]; [discriminate|]. cbn [topitem]. destruct (eb e) as [it0 s0|] eqn:Eb; try discriminate. intros HS0 H. injection H as -> ->.
  destruct HS0 as (ie&ir&db&da&d&hv&->&->&H1&H2&_). rewrite Eb in H1. destruct H1 as (i&N&F&->&Q2&Q3&_).
  exists i, ir, N. exists F,da. fields; first [assumption|reflexivity|discriminate|lia].
Qed.
End Env.

Lemma mix m a b k x y : cv a x -> cv b y -> cv (clc m i0 a b k) (sz m*x+y+sz k).
Proof. intros A B. pose proof (clc_spec m i0 a b k x y A B) as H.
 change (sz i0) with 0 in H. rewrite Bp_0, Z.mul_1_r in H. exact H. Qed.
Lemma scale_ok n q Q : 0 < sz n < 100000001 -> cv q Q ->
 cv (clc (1 << (Sint63.rem n 30))%sint63 (Sint63.div n 30) q c0' 0) (2^sz n*Q).
Proof.
 intros B H. pose proof (clc_spec (1 << (Sint63.rem n 30))%sint63 (Sint63.div n 30) _ _ 0%sint63 _ _ H c0_spec) as V.
 rewrite pow_spec in V by lia. change (sz 0%sint63) with 0 in V. rewrite !Z.add_0_r in V. exact V.
Qed.
Lemma tip_ok p z : tip p = Some z ->
 exists k d, firstw p=[k;2;8;5]%nat /\ Round.kind k d (sz z).
Proof.
 unfold tip. repeat match goal with |- context [match ?x with _ => _ end] =>
   destruct x;try discriminate end;
 intro E;injection E as <-;[eexists _,12|eexists _,24|eexists _,24];(split;[reflexivity|unfold Round.kind; firstorder]).
Qed.
Lemma gap_ok g : 3<=sz g -> exists q, cv (shiftB (g-2) (ci 24)) q /\
 24<=q /\ q mod 24=0 /\ 8*q=12*4^sz g.
Proof.
 intros G. assert (E:sz (g-2)%sint63=sz g-2).
 { rewrite Sint63.sub_spec. change (sz 2%sint63) with 2. apply cm. pose proof (sb g);lia. }
 set (q:=4^(sz g-2)*24). exists q. split.
 - pose proof (sh_spec [] (g-2)%sint63 (C (ci 24)) zero i0 24 0 (ci_spec 24%sint63) (zero_spec _) ltac:(lia)) as V.
   unfold shiftB. rewrite E in V. change (sz i0) with 0 in V. rewrite !Z.add_0_r in V. destruct (sh _ _ _ _); [exact V|exact I].
 - unfold q. pose proof (Z.pow_pos_nonneg 4 (sz g-2) ltac:(lia) ltac:(lia)).
   split;[lia|]. split;[apply Z.mod_mul;lia|].
   replace (sz g) with (sz g-2+2) at 2 by lia. rewrite Z.pow_add_r by lia. change (4^2) with 16. ring.
Qed.
Lemma pulses Y st its y d t T l L0 q Q j u :
 Stack.STK Y st its y d -> L its y=T -> cv t T -> cv l L0 -> cv q Q ->
 0<=sz j -> pulse st t l q j u=true ->
 y<=L0+sz u*Q /\ PassAt its (L0+sz u*Q) (T+sz j).
Proof.
 intros S E A B C J. unfold pulse.
 destruct (fex _ _) as [[z|]|] eqn:F; try discriminate. intro I.
 destruct (fex_ok Y _ _ _ _ _ _ _ S
   (addk_spec Y (Mach.C t) j _ A) ltac:(lia) F) as (b&V&D&P).
 pose proof (iszero_sub Y _ _ _ _ I V (mix u _ _ i0 _ _ C B)) as X.
 change (sz i0) with 0 in X. replace (L0+sz u*Q) with b by lia. auto.
Qed.
Notation im5 := (-5)%sint63 (only parsing).
Notation i3 := 3%sint63 (only parsing).
Notation i4 := 4%sint63 (only parsing).
Notation i5 := 5%sint63 (only parsing).
Notation i6 := 6%sint63 (only parsing).
Notation i8 := 8%sint63 (only parsing).
Notation i9 := 9%sint63 (only parsing).
Notation i16 := 16%sint63 (only parsing).
End ClosedJump.

Module Main.
Import ClosedJump.
Import Individual62.
Import List Arith ZArith Lia Bool. Import ListNotations.
Import Eqb Splice Word Mach Num Visit Prof Item Stack Head Step Run.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Local Open Scope Z_scope.
Notation "c -->* c'" := (c -[ tm ]->* c') (at level 40).

Definition GOOD Y s v := exists its x, Run.INV Y s v its x.

Lemma restore Y k p N F r l g t its st D v u z b w i :
 let a:=Round.dia k r l g in
 PS (sw a) p N F ->
 Num.nv Y u t -> Num.nv Y z r -> Num.nv Y w l -> Num.nv Y i g ->
 Stack.STK Y st its l D ->
 leaf (mkitem p z w i)=Some b ->
 forall st',push b st u=Some st' ->
 Round.stage v (a::its) r (Round.h3 t) ->
 exists v', cfgV v -->* cfgV v' /\ GOOD Y
   (St (Hd false [3;3;3;2]%nat (addk u im5) u false) st' i0) v'.
Proof.
 intros a P U Z W I S E st' B (v'&M&LV&T&A).
 pose proof (mkitem_IT Y _ _ _ _ _ _ _ _ _ _ P Z W I) as IT0.
 destruct (leaf_BK Y _ a _ _ _ IT0 E) as (d&K).
 assert (L [a] r=l) as J by exact (proj1 (proj2 (at0 a))).
 assert (L its l<=t) as O by (rewrite <-J;exact (proj2 (proj1 A))).
 rewrite <-J in S,O.
 destruct (push_ok Y b st u st' [a] its r d D t K S U O B) as (d'&SK).
 exists v'. split;[exact M|]. exists (a::its),r. exists (Round.h3 t),(Some d').
 cbn [hd stk Mach.hd]. fields.
 unfold HDR;cbn [h0 mj mw m0 mt mh hj hw te hhalt Round.h3]. fields.
 replace (t-5) with (t + sz im5) by (change (sz im5) with (-5);lia). apply addk_spec,U.
Qed.
Lemma info Y e rest its y D T : Stack.STK Y (e::rest) its y D ->
 L its y=T -> (forall h, Num.nv Y (ehv e) h -> h<=T) ->
 exists d,D=Some d /\ Num.nv Y (sdl (eps e)) d /\ SM Y (eps e) its y.
Proof.
 intros S E H. pose proof (STK_Rdy _ _ _ _ _ S) as RD.
 destruct S as (ie&ir&db&da&d&hv&->&->&_&_&A&_&B&C&_).
 exists d. split;[reflexivity|]. split; [exact A|].
 eapply SMl_SM;[exact RD|exact C|lia|]. specialize (H _ B). lia.
Qed.

(* The scheduler has already advanced to a passage at the head. *)
Definition AT Y s v := exists its x m D, Live v its x /\
 Stack.STK Y (stk s) its x D /\ HDR Y (hd s) m /\ HS m (vJ v) (vh v) (mt m) /\
 vt v=true /\ PassAt its x (mt m).
Lemma jump_ok Y s v s2 : AT Y s v -> ready s=true -> jump (length Y) s=Some s2 ->
 exists y v2,cfgV v -->* cfgV v2 /\ GOOD (Y++[y]) s2 v2.
Proof.
 intros (its&x1&m&D&LV&S0&HD0&HS0&Vt&P0) E R.
 unfold ready in E.
 destruct (head_at _ _) as [[[|] w]|] eqn:Ea;try discriminate.
 apply weq_ok in E. subst w. pose proof HD0 as (_&_&_&HT&_).
 destruct (head_at_ok Y _ _ _ _ _ _ _ _ HD0 HS0 HT Ea) as [Vj Vw].
 set (T:=mt m) in *. unfold jump in R. cbv zeta in R.
 destruct (topitem _) as [[it [|e st]]|] eqn:Et;[discriminate| |discriminate].
 destruct (l0 it) as [l|] eqn:El;[|discriminate].
 destruct (Mach.c0 it) as [c|] eqn:Ev;[|discriminate].
 destruct (te (hd s)) as [t|] eqn:Eu;[|discriminate].
 destruct (tip _) as [z|] eqn:Ew;[|discriminate].
 match type of R with (if ?a then _ else _)=_ => destruct a eqn:A end;[|discriminate].
 apply an3 in A as [A J6]. apply an3 in A as [A J4]. apply an3 in A as [A J0].
 apply an3 in A as [A Ar]. apply an3 in A as [A Am]. apply an3 in A as [A Ag].
 rename A into Ah.

 set (q:=shiftB _ _) in *. set (n:=bis _ _ _ _) in R.
 match type of R with (if ?a then _ else _)=_ => destruct a eqn:B end;[|discriminate].
 match type of R with (match ?a with Some _ => _ | None => _ end)=_ => destruct a eqn:B1 end;[|discriminate].
 match type of R with (match ?a with Some _ => _ | None => _ end)=_ => destruct a eqn:B2 end;[|discriminate].
 injection R as <-.
 apply an3 in B as [B Bx]. apply an3 in B as [B Bn].
 unfold bound in Bx. apply an3 in Bx as [Bdl Bc].
 destruct (topitem_ok Y _ _ _ _ _ _ S0 Et)
   as ([w r L0 c']&tail&N&F&da&->&IT1&Rx&S&_).
 pose proof (i_ps IT1) as HP.
 pose proof (i_l IT1) as Hl. pose proof (i_c IT1) as Hc.
 pose proof (i_r IT1) as Hr.
 cbn [sw sl sc sr] in HP,Hl,Hr,Hc,Rx.
 rewrite El in Hl. rewrite Ev in Hc. cbn [Num.nv] in Hl,Hc,HT.
 destruct (tip_ok _ _ Ew) as (k&d&E&Zk). rewrite (p_s0 HP) in E. subst w.
 set (a:=Round.dia k r L0 c') in *. set (y:=lat a x1) in *.
 assert (PL:L tail y=T) by exact (proj2 P0).
 rewrite le_c,Z.leb_le in Ag. change (3<=sz (sg (eps e))) in Ag.
 destruct (gap_ok _ Ag) as (Q&Q0&Q1&Q2&Q3). fold q in Q0.
 pose proof (fun j u => pulses _ _ _ _ _ _ _ _ _ _ _ j u S PL HT Hl Q0) as J.
 destruct (J i0 i2 (Z.le_refl 0) J0) as [Y0 F0].
 destruct (J i4 i5 ltac:(change (0<=4);lia) J4) as [_ F4].
 destruct (J i6 i6 ltac:(change (0<=6);lia) J6) as [_ F6].
 change (y<=L0+2*Q) in Y0. change (PassAt tail (L0+2*Q) (T+0)) in F0. rewrite Z.add_0_r in F0.
 destruct (info _ _ _ _ _ _ _ S PL (fun h V => leb_ok Y _ _ _ _ V (HT : Num.nv Y (C t) T) Ah)) as (D0&->&HD&SM0).
 pose proof (STK_Rdy _ _ _ _ _ S) as RD.
 pose proof (Round.train _ _ _ _ _ _ _ SM0 RD PL ltac:(lia) Q3 Q1 Y0 F0 F4 F6) as J0'.
 rewrite lt_c,Z.ltb_lt in B,Bn. change (0<sz n) in B. change (sz n<100000001) in Bn.
 assert (V:cv (times i8 q) (8*Q)) by exact (times_ok i8 _ _ Q0).
 assert (V1:cv (csub (times i8 q) (ci z)) (8*Q-sz z)) by (apply csub_ok;[exact V|apply ci_spec]).
 pose proof (mix n _ _ i0 _ _ V Hl) as VL.
 pose proof (mix n _ _ i16 _ _ V1 c0_spec) as V2.
 pose proof (leb_ok Y _ _ _ _ (VL:Num.nv Y (C _) _) HD Bdl) as Dl.
 pose proof (leb_ok Y _ _ _ _ (V2:Num.nv Y (C _) _) (Hc:Num.nv Y (C c) c') Bc) as Dc.
 pose proof (leb_ok Y (C (times i16 q)) _ (16*Q) _ (times_ok i16 _ _ Q0) Hr Ar) as Dr.
 change (sz i16) with 16 in Dc. change (sz i0) with 0 in Dl,VL.
 assert (Zr:sz (nmod12 (r0 it))=r mod 12 /\ (r mod 12=9 \/ r mod 12=3)).
 { apply orb_true_iff in Am. rewrite !eq_c,!Z.eqb_eq in Am.
   change (sz i9) with 9 in Am. change (sz i3) with 3 in Am.
   destruct (nmod12_spec Y _ _ Hr);lia. }
 assert (Ga:good a) by exact (prof_good _ _ _ _ HP).
 assert (Xr: r<=x1<=r+d+8*Q).
 { split;[exact Rx|].
   destruct (Round.top k r L0 c' d (sz z) Q Zk Q1 Q2 ltac:(unfold Round.kind in Zk;nia)) as (_&P&_).
   apply (proj2 (PA_le [a] r (r+d+8*Q) (L0+2*Q) x1
      ltac:(cbn [Rdy];split;[exact (Z.le_refl r)|split;[exact Ga|constructor]]) ltac:(unfold Round.kind in Zk;lia) Rx P)).
   exact Y0. }
 assert (W:Round.window tail y (L0+Z.of_nat (Z.to_nat (sz n))*(8*Q))).
 { rewrite Z2Nat.id by lia. intros u U. apply (STK_nobad _ _ _ _ _ S u (proj1 U));cbn;lia. }
 assert (St:Round.stage v (a::tail) x1 (Round.initial_head T)).
 { exists v. split;[apply evstep_refl|]. split;[exact LV|]. split;[exact Vt|].
   rewrite <-Vj,<-Vw. change (HS (Round.initial_head T) false W55 (L tail y)). rewrite PL. apply HSW. }
 pose proof (Round.cycles k r L0 c' d (sz z) Q tail v T x1 (Z.to_nat (sz n)) Zk Q1 Q2
   ltac:(rewrite Z2Nat.id;lia) ltac:(lia) (proj2 Zr) Ga St Xr Y0 RD W J0' ltac:(lia)) as RunD.
 destruct (Round.many Q d r (Z.to_nat (sz n)) Q1 Q2 ltac:(unfold Round.kind in Zk;lia)
  ltac:(lia) (proj2 Zr)) as [E M].
 rewrite Z2Nat.id in RunD,M by lia.
 set (r':= Round.birth Q d r _) in *.
 pose proof (Z.div_mod r' 12 ltac:(lia)). pose proof (Z.mod_pos_bound r' 12 ltac:(lia)).
 assert (0<=2^sz n*Q<=r'/12) as Yb by
   (pose proof (Z.pow_pos_nonneg 2 (sz n) ltac:(lia) ltac:(lia));nia).
 pose proof (mix i12 _ _ i0 _ _ (ci_spec n) HT) as VT.
 change (sz i12) with 12 in VT. change (sz i0) with 0 in VT.
 replace (12*sz n+T+0) with (T+12*sz n) in VT by lia.
 replace (sz n*(8*Q)+L0+0) with (L0+sz n*(8*Q)) in VL by lia.
 assert (L0+sz n*(8*Q)<=D0) as D1 by lia.
 pose proof (STK_adv _ _ _ _ _ (L0+sz n*(8*Q)) S
   ltac:(change (y<=L0+sz n*(8*Q));nia) D1) as S3.
 pose proof (scale_ok n q Q ltac:(lia) Q0) as V0.
 set (y0:=Z.to_N (r'/12-2^sz n*Q)).
 assert (N0:nth (length Y) (Y++[y0]) 0%N=y0) by (rewrite app_nth2,Nat.sub_diag;[reflexivity|lia]).
 exists y0.
 refine (restore (Y++[y0]) k _ N F r' _ _ _ _ _ (Some D0) _ _ _ _ _ _ HP _ _ _ _ _ B1 _ B2 RunD).
 - exact VT.
 - split;[rewrite length_app;cbn;lia|]. rewrite N0. unfold y0. exists 12,(12*(2^sz n*Q)+sz (nmod12 (r0 it))+0). split;[exact (ci_spec i12)|].
   split;[exact (mix i12 _ _ i0 _ _ V0 (ci_spec _))|lia].
 - exact VL.
 - apply csub_ok;[exact Hc|apply times_ok;exact V1].
 - exact (STK_ext Y y0 _ _ _ _ S3).
Qed.
Local Notation start := Individual62.Enumerate.Permute.Flip.Compute.TM.c0.
Definition REACH (p:nat*mst) := exists v Y, start -->* cfgV v /\ fst p=length Y /\ GOOD Y (snd p) v.
Theorem check_ok fuel : check fuel = true -> halts tm start.
Proof.
  intros H. pose proof (N_iter_until_spec (f := tick2 get) (x := init) (T := fuel) REACH (fun b => b = true -> halts tm start)) as G. unfold check in H.
  destruct (N_iter_until (tick2 get) init fuel) as [|b]; [discriminate H|]. apply G; [| |exact H]; clear G H.
  - intros [k s] (v&Y&S0&K&its&x&m&D&LV&ST&HD&HS0&V).
    cbn [fst snd] in *. subst k. unfold tick2. cbv zeta.
    pose proof HD as (_&_&_&T&_). pose proof HS0 as [B _].
    pose proof (STK_Rdy _ _ _ _ _ ST) as R. pose proof (STK_D _ _ _ _ _ ST) as X.
    destruct (fex (stk s) (te (hd s))) as [xe|] eqn:E; [|discriminate].
    pose proof (fex_ok Y _ _ _ _ _ _ _ ST T ltac:(lia) E) as P.
    assert (forall d,D=Some d -> (forall z,x<=z<d -> ~PassAt its z (mt m)) ->
      match (match ret (do_merge get s) with inl u => inl (length Y,u) | inr b => inr b end) with
      | inl r => REACH r | inr b => b=true -> halts tm start end) as M.
    { intros d -> Q. destruct (inv_adv _ _ _ _ _ _ _ d LV ST V HS0 X (Z.le_refl d) Q)
        as (v1&A&L1&S1&V1&H1).
      destruct (do_merge _ _) as [s'|] eqn:F;[|discriminate].
      destruct (do_merge_ok _ _ tab_ok _ _ _ _ _ L1 S1 HD H1 V1 _ F) as (v'&its'&Eq&I).
      exists v',Y. split;[rewrite Eq;eapply evstep_trans;eassumption|]. split;[reflexivity|]. exists its',d. exact I. }
    destruct xe as [xn|].
    2:{ destruct D as [d|];[apply (M d eq_refl);intros z U;apply P;lia|].
        destruct (stk s) in E,ST;[discriminate|]. destruct ST as (_&_&_&_&d&_&_&F&_). discriminate. }
    destruct P as (y&N&A&J).
    assert (forall z,x<=z<y -> ~PassAt its z (mt m)) as U.
    { intros z Bz Jz. pose proof (PA_unique _ _ _ _ _ R (proj1 Bz) A Jz J). lia. }
    pose proof (due_ok _ _ _ _ _ _ _ ST N) as C.
    destruct (due _ _) as [[| |]|];[discriminate| |destruct C as (d&F&Gd);apply (M d F);intros;apply U;lia|discriminate].
    destruct (inv_adv _ _ _ _ _ _ _ y LV ST V HS0 A ltac:(destruct D;[cbn;lia|exact I]) U)
      as (v1&F&L1&S1&V1&H1).
    assert (start -->* cfgV v1) as F1 by (eapply evstep_trans;eassumption).
    destruct (if ready s then jump (length Y) s else None) as [s'|] eqn:G1.
    + destruct (ready s) eqn:Z;[|discriminate]. assert (AT Y s v1) as W.
      { exists its,y,m,D. rewrite (proj2 J) in H1. fields. }
      destruct (jump_ok _ _ _ _ W Z G1) as (r&v2&F2&J2).
      exists v2,(Y++[r]). split;[eapply evstep_trans;eassumption|]. split;[cbn [fst]; rewrite length_app;cbn;lia|exact J2].
    + pose proof (expose_ok Y _ tab_ok _ _ _ _ _ _ _ L1 S1 HD H1 V1 N J) as Z.
      destruct (expose _ _ _) as [s'|[|]];[|intros _;eapply halts_evstep;eassumption|discriminate].
      destruct Z as (u&us&t&A1&I1). exists u,Y. split;[eapply evstep_trans;eassumption|]. split;[reflexivity|]. exists us,t. exact I1.
  - unfold init. destruct (mkhead false [10%nat] _) as [h|] eqn:E;[|discriminate].
    destruct (mkhead_ok [] _ _ _ _ _ E (of_int_spec [] _)) as (m&M1&M2&_).
    exists (mkV false [10%nat] [] 3 true),(@nil BinNums.N). split;[exact Word.init14|]. split;[reflexivity|]. exists (@nil sit),7.
    exists m,(@None Z). cbn [fst snd stk Mach.hd]. split;[split;[unfold okV;discriminate|split;[exact I|reflexivity]]|].
    split;[split;reflexivity|]. split;[exact M1|]. split;[exact M2|reflexivity].
Qed.
End Main.

Import Individual62 NArith.

Lemma run : Mach.check 9000000%N = true.
Proof. native_check_eq. Qed.

Theorem halt : halts tm c0.
Proof. exact (Main.check_ok _ run). Qed.
End TM106.
