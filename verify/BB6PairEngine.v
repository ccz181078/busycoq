(* Checked first-exit table for fixed-size blocks. Nothing is assumed
   about array lookup or unsigned arithmetic. All possible indices used
   by the run are covered by a finite table audit. *)
From BusyCoq Require Import Individual62.
From BusyCoq Require Import BB6PairLoop.
Import Twins.
From Coq Require Import List Lia.
From Coq Require Uint63 PArray.
Import PArray.PArrayNotations.
From Coq Require Import PrimInt63.
Notation array := PArray.array.
Import ListNotations.
Close Scope sym.
Local Open Scope nat_scope.
Local Open Scope array_scope.

Module Tiles.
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
Definition bits a := if full a then repeat S1 width else decode width a.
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
 bounded : exists w, List.length w = width /\ index = encode w
}.
Definition make_block (w:syms) : block :=
 Block (encode (pad width w)) (ex_intro _ _ (conj (pad_length _ _) eq_refl)).
Definition white := make_block (repeat S1 width).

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
 | L,A => 0%uint63 | L,B => 8192%uint63 | L,C => 16384%uint63
 | L,D => 24576%uint63 | L,E => 32768%uint63 | L,F => 40960%uint63
 | R,A => 49152%uint63 | R,B => 57344%uint63 | R,C => 65536%uint63
 | R,D => 73728%uint63 | R,E => 81920%uint63 | R,F => 90112%uint63 end in
 Uint63.add b a.
Inductive jump := ToL (q:state) (b:block) | ToR (q:state) (b:block) | Reject.
Definition slow d q a := match d with
 | L => cross limit L q (bits a) []
 | R => cross limit R q [] (bits a) end.
Definition to_jump res := match res with
 | Fail => Reject
 | Exit L q w => ToL q (make_block w)
 | Exit R q w => ToR q (make_block w) end.
Definition fill (t:array jump) (dq:dir * state) :=
 let '(d,q) := dq in
 fold_left (fun t w =>
   let a := encode w in t.[pos d q a <- to_jump (slow d q a)]) (words width) t.
Definition headings := [(L,A);(L,B);(L,C);(L,D);(L,E);(L,F);
                         (R,A);(R,B);(R,C);(R,D);(R,E);(R,F)].
Definition table := fold_left fill headings (PArray.make 98304%uint63 Reject).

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
 forallb (fun w => check t (fst dq) (snd dq) (encode w)) (words width)) headings.
Lemma checked t : audit t = true ->
 forall d q b, check t d q (index b) = true.
Proof.
 unfold audit. rewrite forallb_forall.
 intros H d q b. specialize (H (d,q) (ltac:(destruct d,q; cbn; auto 15))).
 rewrite forallb_forall in H. destruct (bounded b) as [w [E J]].
 rewrite J. apply H. rewrite <- E. apply words_all.
Qed.

(* Both stacks use the bit nearest the head first. A missing left
   block is unknown, and a missing right block exposes the reserve. *)
Inductive answer := Ok (w:list block) (n:nat) | Error.
Fixpoint tidy (w:list block) (n:nat) : answer :=
 match w with
 | [] => Error
 | b::u => if full (index b) then tidy u (width+n) else Ok w n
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
               else Error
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
Definition many (fn:list block -> nat -> answer) :=
 fix loop (k:nat) (w:list block) (n:nat) : answer :=
 match k with
 | 0 => Ok w n
 | S j => match fn w n with
    | Error => Error
    | Ok u m => loop j u m end
 end.
Definition keep := 320.
Definition credit := 512.
Definition batch_size := 16*1024.
Definition batch t w n :=
 match many (advance t) batch_size w n with
 | Error => Error
 | Ok u m => Ok (firstn keep u) (Nat.min credit m)
 end.
Definition run_part t batches last w n :=
 match many (batch t) batches w n with
 | Error => Error
 | Ok u m => many (advance t) last u m
 end.
End Tiles.

Module Evidence.
Import Tiles.
Definition of_codes (v:list int) := map (fun a => make_block (decode width a)) v.
Definition sym_dec (x y:sym) : {x=y}+{x<>y}.
Proof. decide equality. Defined.
Definition same (x y:block) :=
 if list_eq_dec sym_dec (bits (index x)) (bits (index y))
 then true else false.
Fixpoint matches (u w:list block) :=
 match u, w with
 | [], _ => true
 | _, [] => false
 | x::xs,y::ys => if same x y then matches xs ys else false
 end.
Definition confirms (want:list block) (r:answer) :=
 match r with
 | Error => false
 | Ok w n => if Nat.leb credit n then matches want w else false
 end.
Definition segment (k j:nat) (before after:list block) :=
 confirms after (run_part table k j before credit).
End Evidence.
