(* Loop4Mono, PR #144 (Dahoas). The original RLE steps are the fallback.
   A left digit pair (u,v) moves to (u-2,v+2) on each crossing. Record
   the insertion time and the earliest deadline, not all intervening shifts.
   The carry on the right consumes a prefix window. Two local trips,
   proved first for plain lists, suffice to join the two sides. *)
From Coq Require Import Bool List PeanoNat NArith PArith Lia ZifyNat Streams String.
From BusyCoq Require Import Individual62 Helper.
Import ListNotations.
Set Default Goal Selector "!".
Local Unset Lia Cache. Local Unset Nia Cache.
Module TM144.
Local Open Scope bool_scope.
Local Open Scope N_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Inductive Item : Type :=
| Ia1
| Ic0
| Ic1
| Iz (n : N)
| It0 (n : N)
| It1 (n : N)
| It2 (n : N).

Inductive Mode : Type :=
| M0 | M1 | M2 | M3 | M4 | M5 | M6
| MHalt5 (n : N)
| MHalt6 (n : N).

Inductive RawTok : Type :=
| Rr0 (n : N)
| Rr1 (n : N)
| Rr2 (n : N).

Definition pushZPlus (k : N) (s : list Item) : list Item :=
  match s with
  | Iz m :: tl => Iz (m + k + 1) :: tl
  | _ => Iz k :: s
  end.

Definition pushRaw (rt : RawTok) (s : list Item) : list Item :=
  match rt with
  | Rr0 d =>
    if d =? 0 then pushZPlus 0 s
    else if d =? 1 then Ia1 :: s
    else It0 (d - 2) :: s
  | Rr1 d => It1 d :: s
  | Rr2 d =>
    if d =? 0 then Ic0 :: s
    else if d =? 1 then Ic1 :: s
    else It2 (d - 2) :: s
  end.

Definition popItem (s : list Item) : option (RawTok * list Item) :=
  match s with
  | [] => None
  | Ia1 :: tl => Some (Rr0 1, tl)
  | Ic0 :: tl => Some (Rr2 0, tl)
  | Ic1 :: tl => Some (Rr2 1, tl)
  | Iz k :: tl =>
    if k =? 0 then Some (Rr0 0, tl)
    else Some (Rr0 0, Iz (k - 1) :: tl)
  | It0 d :: tl => Some (Rr0 (d + 2), tl)
  | It1 d :: tl => Some (Rr1 d, tl)
  | It2 d :: tl => Some (Rr2 (d + 2), tl)
  end.

Definition bump1 (s : list Item) : list Item :=
  match s with
  | [] => [Iz 0]
  | Iz k :: tl =>
    if k =? 0 then Ia1 :: tl else Ia1 :: Iz (k - 1) :: tl
  | Ia1 :: tl => It0 0 :: tl
  | It0 d :: tl => It0 (d + 1) :: tl
  | It1 d :: tl =>
    if d =? 0 then Iz 0 :: Ia1 :: tl else Iz 0 :: It0 (d - 1) :: tl
  | Ic0 :: tl => pushZPlus 1 tl
  | Ic1 :: tl => Iz 0 :: Ic0 :: tl
  | It2 d :: tl =>
    if d =? 0 then Iz 0 :: Ic1 :: tl else Iz 0 :: It2 (d - 1) :: tl
  end.

Definition bump001 (s : list Item) : list Item :=
  match s with
  | [] => [Ic0]
  | Iz k :: tl =>
    if k =? 0 then It1 0 :: tl else It1 0 :: Iz (k - 1) :: tl
  | Ia1 :: tl => It1 1 :: tl
  | It0 d :: tl => It1 (d + 2) :: tl
  | It1 d :: tl =>
    if d =? 0 then Ic0 :: Ia1 :: tl else Ic0 :: It0 (d - 1) :: tl
  | Ic0 :: tl => Ic0 :: pushZPlus 0 tl
  | Ic1 :: tl => Ic0 :: Ic0 :: tl
  | It2 d :: tl =>
    if d =? 0 then Ic0 :: Ic1 :: tl else Ic0 :: It2 (d - 1) :: tl
  end.

Definition stepBase1 (m : Mode) (l r : list Item) : option (Mode * list Item * list Item) :=
  match m with
  | MHalt5 _ | MHalt6 _ => None
  | M0 => Some (M2, pushZPlus 0 l, r)
  | M3 => Some (M6, l, bump1 r)
  | M5 =>
    match popItem l with
    | None => Some (M6, [], pushZPlus 0 r)
    | Some (Rr0 d, l1) =>
      if d =? 0 then Some (M2, bump001 l1, pushZPlus 0 r)
      else Some (MHalt5 (d - 1), l1, r)
    | Some (Rr1 d1, l1) => Some (M6, pushRaw (Rr0 (d1 + 1)) l1, pushZPlus 0 r)
    | Some (Rr2 d, l1) =>
      if d =? 0 then Some (M6, pushZPlus 0 l1, pushZPlus 0 r)
      else Some (M6, pushRaw (Rr2 (d - 1)) l1, pushZPlus 0 r)
    end
  | M6 =>
    match popItem l with
    | None => Some (M6, [], bump1 r)
    | Some (Rr0 d, l1) =>
      if d =? 0 then Some (M2, bump001 l1, bump1 r)
      else Some (MHalt6 (d - 1), l1, r)
    | Some (Rr1 d1, l1) => Some (M6, pushRaw (Rr0 (d1 + 1)) l1, bump1 r)
    | Some (Rr2 d, l1) =>
      if d =? 0 then Some (M6, pushZPlus 0 l1, bump1 r)
      else Some (M6, pushRaw (Rr2 (d - 1)) l1, bump1 r)
    end
  | M4 =>
    match popItem l with
    | None => Some (M3, [], r)
    | Some (Rr0 d, l1) =>
      if d =? 0 then
        match popItem r with
        | None => Some (M6, bump001 l1, [Ia1])
        | Some (Rr0 d3, rs3) =>
          if d3 =? 0 then Some (M2, Ic1 :: bump1 l1, rs3)
          else Some (M4, pushZPlus 0 (bump1 l1), pushRaw (Rr0 (d3 - 1)) rs3)
        | Some (Rr1 d3, rs3) => Some (M2, Ic0 :: bump001 l1, pushRaw (Rr0 d3) rs3)
        | Some (Rr2 d3, rs3) =>
          if d3 =? 0 then Some (M1, Ic0 :: bump001 l1, rs3)
          else if d3 =? 1 then Some (M6, bump001 l1, It0 0 :: rs3)
          else if d3 =? 2 then Some (M6, bump001 l1, Ia1 :: pushZPlus 0 rs3)
          else Some (M6, bump001 l1, Ia1 :: pushRaw (Rr2 (d3 - 3)) rs3)
        end
      else if d =? 1 then Some (M4, bump1 l1, pushZPlus 0 r)
      else Some (M4, bump1 l1, pushRaw (Rr2 (d - 2)) r)
    | Some (Rr1 d1, l1) => Some (M3, pushRaw (Rr0 (d1 + 1)) l1, r)
    | Some (Rr2 d1, l1) => Some (M6, pushRaw (Rr2 d1) l1, r)
    end
  | M1 =>
    match popItem l with
    | None =>
      match popItem r with
      | None => Some (M3, [], [])
      | Some (Rr0 d1, rs1) =>
        if d1 =? 0 then Some (M1, [Ic0], rs1)
        else Some (M2, [Ic0], pushRaw (Rr0 (d1 - 1)) rs1)
      | Some (Rr1 d1, rs1) => Some (M3, [], pushRaw (Rr0 (d1 + 1)) rs1)
      | Some (Rr2 d1, rs1) =>
        if d1 =? 0 then Some (M6, [], Ia1 :: rs1)
        else if d1 =? 1 then Some (M6, [], pushZPlus 1 rs1)
        else Some (M6, [], pushZPlus 0 (pushRaw (Rr2 (d1 - 2)) rs1))
      end
    | Some (Rr0 d0, l0) =>
      if d0 =? 0 then Some (M4, l0, pushZPlus 0 r)
      else if d0 =? 1 then Some (M3, l0, pushZPlus 0 r)
      else Some (M4, pushRaw (Rr0 (d0 - 2)) l0, pushZPlus 0 r)
    | Some (Rr1 d0, l0) =>
      match popItem r with
      | None => Some (M3, pushRaw (Rr1 d0) l0, [])
      | Some (Rr0 d1, rs1) =>
        if d1 =? 0 then Some (M1, Ic0 :: pushRaw (Rr0 (d0 + 1)) l0, rs1)
        else Some (M2, Ic0 :: pushRaw (Rr0 (d0 + 1)) l0, pushRaw (Rr0 (d1 - 1)) rs1)
      | Some (Rr1 d1, rs1) => Some (M3, pushRaw (Rr1 d0) l0, pushRaw (Rr0 (d1 + 1)) rs1)
      | Some (Rr2 d1, rs1) =>
        if d1 =? 0 then Some (M6, pushRaw (Rr1 d0) l0, Ia1 :: rs1)
        else if d1 =? 1 then Some (M6, pushRaw (Rr1 d0) l0, pushZPlus 1 rs1)
        else Some (M6, pushRaw (Rr1 d0) l0, pushZPlus 0 (pushRaw (Rr2 (d1 - 2)) rs1))
      end
    | Some (Rr2 d0, l0) =>
      if d0 =? 0 then
        match popItem r with
        | None => Some (M3, Ic0 :: l0, [])
        | Some (Rr0 d1, rs1) =>
          if d1 =? 0 then Some (M1, Ic0 :: pushZPlus 0 l0, rs1)
          else Some (M2, Ic0 :: pushZPlus 0 l0, pushRaw (Rr0 (d1 - 1)) rs1)
        | Some (Rr1 d1, rs1) => Some (M3, Ic0 :: l0, pushRaw (Rr0 (d1 + 1)) rs1)
        | Some (Rr2 d1, rs1) =>
          if d1 =? 0 then Some (M6, Ic0 :: l0, Ia1 :: rs1)
          else if d1 =? 1 then Some (M6, Ic0 :: l0, pushZPlus 1 rs1)
          else Some (M6, Ic0 :: l0, pushZPlus 0 (pushRaw (Rr2 (d1 - 2)) rs1))
        end
      else
        match popItem r with
        | None => Some (M3, pushRaw (Rr2 d0) l0, [])
        | Some (Rr0 d1, rs1) =>
          if d1 =? 0 then Some (M1, Ic0 :: pushRaw (Rr2 (d0 - 1)) l0, rs1)
          else Some (M2, Ic0 :: pushRaw (Rr2 (d0 - 1)) l0, pushRaw (Rr0 (d1 - 1)) rs1)
        | Some (Rr1 d1, rs1) => Some (M3, pushRaw (Rr2 d0) l0, pushRaw (Rr0 (d1 + 1)) rs1)
        | Some (Rr2 d1, rs1) =>
          if d1 =? 0 then Some (M6, pushRaw (Rr2 d0) l0, Ia1 :: rs1)
          else if d1 =? 1 then Some (M6, pushRaw (Rr2 d0) l0, pushZPlus 1 rs1)
          else Some (M6, pushRaw (Rr2 d0) l0, pushZPlus 0 (pushRaw (Rr2 (d1 - 2)) rs1))
        end
    end
  | M2 =>
    match popItem l with
    | None =>
      match popItem r with
      | None => Some (M3, [], [])
      | Some (Rr0 d1, rs1) =>
        if d1 =? 0 then Some (M2, [Ic1], rs1)
        else Some (M4, [Iz 0], pushRaw (Rr0 (d1 - 1)) rs1)
      | Some (Rr1 d1, rs1) => Some (M2, [Ic0], pushRaw (Rr0 d1) rs1)
      | Some (Rr2 d1, rs1) =>
        if d1 =? 0 then Some (M1, [Ic0], rs1)
        else if d1 =? 1 then Some (M6, [], Ia1 :: rs1)
        else if d1 =? 2 then Some (M6, [], pushZPlus 1 rs1)
        else Some (M6, [], pushZPlus 0 (pushRaw (Rr2 (d1 - 3)) rs1))
      end
    | Some (Rr0 d0, l0) =>
      if d0 =? 0 then Some (M4, l0, bump1 r)
      else if d0 =? 1 then Some (M3, l0, bump1 r)
      else Some (M4, pushRaw (Rr0 (d0 - 2)) l0, bump1 r)
    | Some (Rr1 d0, l0) =>
      match popItem r with
      | None => Some (M3, pushRaw (Rr1 d0) l0, [])
      | Some (Rr0 d1, rs1) =>
        if d1 =? 0 then
          match popItem rs1 with
          | None => Some (M6, pushRaw (Rr1 (d0 + 1)) l0, [Ia1])
          | Some (Rr0 d3, rs3) =>
            if d3 =? 0 then Some (M2, Ic1 :: pushRaw (Rr0 (d0 + 2)) l0, rs3)
            else Some (M4, pushZPlus 0 (pushRaw (Rr0 (d0 + 2)) l0), pushRaw (Rr0 (d3 - 1)) rs3)
          | Some (Rr1 d3, rs3) => Some (M2, Ic0 :: pushRaw (Rr1 (d0 + 1)) l0, pushRaw (Rr0 d3) rs3)
          | Some (Rr2 d3, rs3) =>
            if d3 =? 0 then Some (M1, Ic0 :: pushRaw (Rr1 (d0 + 1)) l0, rs3)
            else if d3 =? 1 then Some (M6, pushRaw (Rr1 (d0 + 1)) l0, It0 0 :: rs3)
            else if d3 =? 2 then Some (M6, pushRaw (Rr1 (d0 + 1)) l0, Ia1 :: pushZPlus 0 rs3)
            else Some (M6, pushRaw (Rr1 (d0 + 1)) l0, Ia1 :: pushRaw (Rr2 (d3 - 3)) rs3)
          end
        else Some (M4, pushRaw (Rr0 (d0 + 2)) l0, pushRaw (Rr0 (d1 - 1)) rs1)
      | Some (Rr1 d1, rs1) => Some (M2, Ic0 :: pushRaw (Rr0 (d0 + 1)) l0, pushRaw (Rr0 d1) rs1)
      | Some (Rr2 d1, rs1) =>
        if d1 =? 0 then Some (M1, Ic0 :: pushRaw (Rr0 (d0 + 1)) l0, rs1)
        else if d1 =? 1 then Some (M6, pushRaw (Rr1 d0) l0, Ia1 :: rs1)
        else if d1 =? 2 then Some (M6, pushRaw (Rr1 d0) l0, pushZPlus 1 rs1)
        else Some (M6, pushRaw (Rr1 d0) l0, pushZPlus 0 (pushRaw (Rr2 (d1 - 3)) rs1))
      end
    | Some (Rr2 d0, l0) =>
      if d0 =? 0 then
        match popItem r with
        | None => Some (M3, Ic0 :: l0, [])
        | Some (Rr0 d1, rs1) =>
          if d1 =? 0 then
            match popItem rs1 with
            | None => Some (M6, It1 0 :: l0, [Ia1])
            | Some (Rr0 d4, rs4) =>
              if d4 =? 0 then Some (M2, Ic1 :: Ia1 :: l0, rs4)
              else Some (M4, Iz 0 :: Ia1 :: l0, pushRaw (Rr0 (d4 - 1)) rs4)
            | Some (Rr1 d4, rs4) => Some (M2, Ic0 :: It1 0 :: l0, pushRaw (Rr0 d4) rs4)
            | Some (Rr2 d4, rs4) =>
              if d4 =? 0 then Some (M1, Ic0 :: It1 0 :: l0, rs4)
              else if d4 =? 1 then Some (M6, It1 0 :: l0, It0 0 :: rs4)
              else if d4 =? 2 then Some (M6, It1 0 :: l0, Ia1 :: pushZPlus 0 rs4)
              else Some (M6, It1 0 :: l0, Ia1 :: pushRaw (Rr2 (d4 - 3)) rs4)
            end
          else Some (M4, Ia1 :: l0, pushRaw (Rr0 (d1 - 1)) rs1)
        | Some (Rr1 d1, rs1) => Some (M2, Ic0 :: pushZPlus 0 l0, pushRaw (Rr0 d1) rs1)
        | Some (Rr2 d1, rs1) =>
          if d1 =? 0 then Some (M1, Ic0 :: pushZPlus 0 l0, rs1)
          else if d1 =? 1 then Some (M6, Ic0 :: l0, Ia1 :: rs1)
          else if d1 =? 2 then Some (M6, Ic0 :: l0, pushZPlus 1 rs1)
          else Some (M6, Ic0 :: l0, pushZPlus 0 (pushRaw (Rr2 (d1 - 3)) rs1))
        end
      else if d0 =? 1 then
        match popItem r with
        | None => Some (M3, Ic1 :: l0, [])
        | Some (Rr0 d1, rs1) =>
          if d1 =? 0 then Some (M2, Ic1 :: pushZPlus 0 l0, rs1)
          else Some (M4, pushZPlus 1 l0, pushRaw (Rr0 (d1 - 1)) rs1)
        | Some (Rr1 d1, rs1) => Some (M2, Ic0 :: Ic0 :: l0, pushRaw (Rr0 d1) rs1)
        | Some (Rr2 d1, rs1) =>
          if d1 =? 0 then Some (M1, Ic0 :: Ic0 :: l0, rs1)
          else if d1 =? 1 then Some (M6, Ic1 :: l0, Ia1 :: rs1)
          else if d1 =? 2 then Some (M6, Ic1 :: l0, pushZPlus 1 rs1)
          else Some (M6, Ic1 :: l0, pushZPlus 0 (pushRaw (Rr2 (d1 - 3)) rs1))
        end
      else
        let d0' := d0 - 2 in
        match popItem r with
        | None => Some (M3, It2 d0' :: l0, [])
        | Some (Rr0 d1, rs1) =>
          if d1 =? 0 then Some (M2, Ic1 :: pushRaw (Rr2 d0') l0, rs1)
          else Some (M4, Iz 0 :: pushRaw (Rr2 d0') l0, pushRaw (Rr0 (d1 - 1)) rs1)
        | Some (Rr1 d1, rs1) => Some (M2, Ic0 :: pushRaw (Rr2 (d0' + 1)) l0, pushRaw (Rr0 d1) rs1)
        | Some (Rr2 d1, rs1) =>
          if d1 =? 0 then Some (M1, Ic0 :: pushRaw (Rr2 (d0' + 1)) l0, rs1)
          else if d1 =? 1 then Some (M6, It2 d0' :: l0, Ia1 :: rs1)
          else if d1 =? 2 then Some (M6, It2 d0' :: l0, pushZPlus 1 rs1)
          else Some (M6, It2 d0' :: l0, pushZPlus 0 (pushRaw (Rr2 (d1 - 3)) rs1))
        end
    end
  end.

Definition stepRle1 (m : Mode) (l r : list Item) : option (Mode * list Item * list Item) :=
  match m with
  | M1 =>
    match l, r with
    | Ic0 :: l1, Iz k :: rs1 => Some (M1, Ic0 :: pushZPlus k l1, rs1)
    | _, _ => stepBase1 M1 l r
    end
  | M2 =>
    match l, r with
    | Ic1 :: l1, Iz k :: rs1 => Some (M2, Ic1 :: pushZPlus k l1, rs1)
    | _, _ => stepBase1 M2 l r
    end
  | M4 =>
    match l with
    | Ia1 :: Iz k :: l2 => Some (M4, Ia1 :: l2, pushZPlus k r)
    | _ => stepBase1 M4 l r
    end
  | _ => stepBase1 m l r
  end.

Definition notZHead (l : list Item) : bool :=
  match l with Iz _ :: _ => false | _ => true end.

Inductive SepTag := TagC | TagT | Tag0 | Tag1 | Tag2.

Definition origin t : N := match t with
  | TagC=>0 | TagT=>1 | Tag0=>2 | Tag1=>3 | Tag2=>4 end.

Definition phaseAt (x:N) := if x=?0 then TagC else if x=?1 then TagT else
  if x mod 3 =? 0 then Tag1 else if x mod 3 =? 1 then Tag2 else Tag0.

Definition stepTag t := match t with TagC=>TagT | TagT|Tag2=>Tag0
                                    | Tag0=>Tag1 | Tag1=>Tag2 end.

Definition tagAfter t n := phaseAt (origin t+n).

Definition rankNeg x := x/3.

Definition rankPos x : N := if x=?0 then 0 else 2.

Definition rankOut x := x-(if x=?0 then 0 else 1)-x/3.

Definition rankAdd x := 2*((x-2)/3).

Definition diff (f:N->N) t n := f (origin t+n) - f (origin t).

Definition negDw := diff rankNeg.

Definition posDw := diff rankPos.

Definition outCnt := diff rankOut.

Definition localAdd := diff rankAdd.

Definition dne t : N := match t with Tag0=>1 | _=>0 end.

Definition dpo t : N := match t with TagC=>2 | _=>0 end.

Definition dout t : N := match t with TagC|Tag0=>0 | _=>1 end.

Definition dadd t : N := match t with Tag2=>2 | _=>0 end.

Ltac thirds a :=
  pose proof (N.div_mod a 3 ltac:(discriminate));
  pose proof (N.mod_lt a 3 ltac:(discriminate)).

Ltac forget3 a :=
  let q:=fresh "q" in let r:=fresh "r" in
  set (q:=a/3) in *; set (r:=a mod 3) in *; clearbody q r.

(* The only case split for a full period. *)

Lemma clock_step x :
  phaseAt (x+1)=stepTag (phaseAt x) /\
  rankNeg (x+1)=rankNeg x+dne (phaseAt x) /\
  rankPos (x+1)=rankPos x+dpo (phaseAt x) /\
  rankOut (x+1)=rankOut x+dout (phaseAt x) /\
  rankAdd (x+1)=rankAdd x+dadd (phaseAt x).
Proof.
  destruct (N.eq_dec x 0) as [->|H0]; [easy|].
  destruct (N.eq_dec x 1) as [->|H1]; [easy|].
  unfold phaseAt,rankNeg,rankPos,rankOut,rankAdd.
  thirds x; thirds (x+1); thirds (x-2); thirds (x+1-2).
  forget3 (x+1-2); forget3 (x-2); forget3 (x+1); forget3 x.
  repeat match goal with |- context [if ?p then _ else _] =>
    destruct p eqn:?; try match goal with h: _ =? _ = true |- _ => apply N.eqb_eq in h end;
    try match goal with h: _ =? _ = false |- _ => apply N.eqb_neq in h end; try lia end;
    cbn [stepTag dne dpo dout dadd]; repeat split; try reflexivity; try lia.
Qed.

Lemma tagAfter_zero t : tagAfter t 0=t. Proof. destruct t; reflexivity. Qed.

Lemma tagAfter_succ t n : tagAfter t (n+1)=stepTag (tagAfter t n).
Proof. unfold tagAfter; rewrite N.add_assoc. apply clock_step. Qed.

Lemma diff_succ f w (H:forall x, f (x+1)=f x+w (phaseAt x)) t n :
  diff f t (n+1)=diff f t n+w (tagAfter t n).
Proof.
  assert (M:f (origin t)<=f (origin t+n)).
  { induction n using N.peano_ind; [rewrite N.add_0_r; lia|].
    replace (origin t+N.succ n) with (origin t+n+1) by lia. rewrite H. lia. }
  unfold diff,tagAfter. rewrite N.add_assoc,H. lia.
Qed.

Lemma negDw_zero t : negDw t 0=0. Proof. destruct t; reflexivity. Qed.

Lemma posDw_zero t : posDw t 0=0. Proof. destruct t; reflexivity. Qed.

Lemma outCnt_zero t : outCnt t 0=0. Proof. destruct t; reflexivity. Qed.

Lemma localAdd_zero t : localAdd t 0=0. Proof. destruct t; reflexivity. Qed.

Lemma negDw_succ t n : negDw t (n+1)=negDw t n+negDw (tagAfter t n) 1.
Proof.
  rewrite (diff_succ rankNeg dne ltac:(intros; apply clock_step)).
  destruct (tagAfter t n); reflexivity.
Qed.

Lemma posDw_succ t n : posDw t (n+1)=posDw t n+posDw (tagAfter t n) 1.
Proof.
  rewrite (diff_succ rankPos dpo ltac:(intros; apply clock_step)).
  destruct (tagAfter t n); reflexivity.
Qed.

Lemma outCnt_succ t n : outCnt t (n+1)=outCnt t n+dout (tagAfter t n).
Proof. apply diff_succ. intros; apply clock_step. Qed.

Lemma localAdd_succ t n : localAdd t (n+1)=localAdd t n+dadd (tagAfter t n).
Proof. apply diff_succ. intros; apply clock_step. Qed.

Lemma outCnt_mono t a b (h:a<=b) : outCnt t a<=outCnt t b.
Proof.
  replace b with (a+(b-a)) by lia. generalize (b-a) as k. intro k.
  induction k using N.peano_ind; [rewrite N.add_0_r; lia|].
  replace (a+N.succ k) with (a+k+1) by lia. rewrite outCnt_succ; lia.
Qed.

Lemma negDw_le_lin t n : 3*negDw t n<=n+2.
Proof.
  unfold negDw,diff,rankNeg; thirds (origin t+n); thirds (origin t).
  forget3 (origin t+n); forget3 (origin t); lia.
Qed.

Lemma b_ge_two_carry t nt {b} (hb:3<=b) n :
  2+negDw nt (outCnt t n)<=b+localAdd t n+posDw nt (outCnt t n).
Proof.
  pose proof (negDw_le_lin nt (outCnt t n)).
  enough (outCnt t n<=localAdd t n+2) by lia.
  unfold outCnt,localAdd,diff. assert (Z:rankAdd (origin t)=0) by (destruct t; reflexivity).
  rewrite Z,N.sub_0_r. eapply N.le_trans; [apply N.le_sub_l|].
  generalize (origin t+n) as x; clear; intro x.
  unfold rankOut,rankAdd. destruct (N.eqb_spec x 0) as [->|X]; [easy|].
  thirds x; thirds (x-2); forget3 (x-2); forget3 x. lia.
Qed.

Definition emitSep (t : SepTag) (rest : list Item) : list Item :=
  match t with
  | TagC => Ic0 :: Ic0 :: rest
  | TagT => It0 0 :: rest
  | Tag0 => Ic1 :: rest
  | Tag1 => Ic0 :: It0 1 :: rest
  | Tag2 => Ic0 :: Iz 0 :: Ic0 :: rest
  end.

Definition tm := Eval compute in (TM_from_str "1RB0LA_0LC0RD_0RE1LA_0RC1LB_1LE0LF_1RD---").

Lemma tm_A0 : tm (A, S0) = Some (S1, R, B). Proof. reflexivity. Qed.

Lemma tm_A1 : tm (A, S1) = Some (S0, L, A). Proof. reflexivity. Qed.

Lemma tm_B0 : tm (B, S0) = Some (S0, L, C). Proof. reflexivity. Qed.

Lemma tm_B1 : tm (B, S1) = Some (S0, R, D). Proof. reflexivity. Qed.

Lemma tm_C0 : tm (C, S0) = Some (S0, R, E). Proof. reflexivity. Qed.

Lemma tm_C1 : tm (C, S1) = Some (S1, L, A). Proof. reflexivity. Qed.

Lemma tm_D0 : tm (D, S0) = Some (S0, R, C). Proof. reflexivity. Qed.

Lemma tm_D1 : tm (D, S1) = Some (S1, L, B). Proof. reflexivity. Qed.

Lemma tm_E0 : tm (E, S0) = Some (S1, L, E). Proof. reflexivity. Qed.

Lemma tm_E1 : tm (E, S1) = Some (S0, L, F). Proof. reflexivity. Qed.

Lemma tm_F0 : tm (F, S0) = Some (S1, R, D). Proof. reflexivity. Qed.

Lemma z00 : Cons S0 (const S0) = const S0.
Proof. symmetry. apply const_unfold. Qed.

Fixpoint repBit_nat (b : Sym) (n : nat) (u : side) : side :=
  match n with
  | O => u
  | S n' => Cons b (repBit_nat b n' u)
  end.

Definition repBit (b : Sym) (n : N) (u : side) : side :=
  repBit_nat b (N.to_nat n) u.

Fixpoint rep01_nat (n : nat) (u : side) : side :=
  match n with
  | O => u
  | S n' => Cons S0 (Cons S1 (rep01_nat n' u))
  end.

Definition rep01 (n : N) (u : side) : side :=
  rep01_nat (N.to_nat n) u.

Lemma repBit_0 (b : Sym) (u : side) : repBit b 0 u = u.
Proof. reflexivity. Qed.

Lemma repBit_succ (b : Sym) (n : N) (u : side) :
  repBit b (n + 1) u = Cons b (repBit b n u).
Proof.
  unfold repBit. rewrite N2Nat.inj_add, Nat.add_1_r. reflexivity.
Qed.

Lemma repBit_cons_comm (b : Sym) (n : N) (u : side) :
  repBit b n (Cons b u) = Cons b (repBit b n u).
Proof.
  unfold repBit. induction (N.to_nat n) as [| k IH]; simpl; [reflexivity | f_equal; exact IH].
Qed.

Lemma rep01_0 (u : side) : rep01 0 u = u.
Proof. reflexivity. Qed.

Lemma rep01_succ (n : N) (u : side) :
  rep01 (n + 1) u = Cons S0 (Cons S1 (rep01 n u)).
Proof.
  unfold rep01. rewrite N2Nat.inj_add, Nat.add_1_r. reflexivity.
Qed.

Lemma rep01_add (a c : N) (u : side) :
  rep01 (a + c) u = rep01 a (rep01 c u).
Proof.
  unfold rep01. rewrite N2Nat.inj_add.
  induction (N.to_nat a) as [| k IH]; simpl; [reflexivity | f_equal; f_equal; exact IH].
Qed.

Definition encRaw (rt : RawTok) (u : side) : side :=
  match rt with
  | Rr0 d => Cons S0 (Cons S1 (repBit S1 d u))
  | Rr1 d => Cons S0 (Cons S0 (Cons S1 (Cons S1 (repBit S1 d u))))
  | Rr2 d => Cons S0 (Cons S0 (repBit S0 d (Cons S1 u)))
  end.

Definition encItem (it : Item) (u : side) : side :=
  match it with
  | Ia1 => Cons S0 (Cons S1 (Cons S1 u))
  | Ic0 => Cons S0 (Cons S0 (Cons S1 u))
  | Ic1 => Cons S0 (Cons S0 (Cons S0 (Cons S1 u)))
  | Iz k => Cons S0 (Cons S1 (rep01 k u))
  | It0 d => Cons S0 (Cons S1 (Cons S1 (Cons S1 (repBit S1 d u))))
  | It1 d => Cons S0 (Cons S0 (Cons S1 (Cons S1 (repBit S1 d u))))
  | It2 d => Cons S0 (Cons S0 (Cons S0 (Cons S0 (repBit S0 d (Cons S1 u)))))
  end.

Fixpoint encStack (s : list Item) : side :=
  match s with
  | [] => const S0
  | it :: tl => encItem it (encStack tl)
  end.

Definition cfgAt (q : Q) (u v : side) : Q * tape := u <{{ q }} v.

Definition encodeMode (m : Mode) (l r : list Item) : Q * tape :=
  match m with
  | M0 => cfgAt B (Cons S1 (tl (encStack l))) (Cons S1 (tl (encStack r)))
  | M1 => cfgAt D (tl (encStack l)) (encStack r)
  | M2 => cfgAt D (tl (encStack l)) (tl (encStack r))
  | M3 => cfgAt C (encStack l) (encStack r)
  | M4 => cfgAt B (encStack l) (tl (encStack r))
  | M5 => cfgAt E (encStack l) (encStack r)
  | M6 => cfgAt E (encStack l) (tl (encStack r))
  | MHalt5 d => cfgAt F (Cons S1 (repBit S1 d (encStack l))) (Cons S0 (Cons S1 (encStack r)))
  | MHalt6 d => cfgAt F (Cons S1 (repBit S1 d (encStack l))) (Cons S0 (Cons S1 (tl (encStack r))))
  end.

Lemma head_encStack (s : list Item) : hd (encStack s) = S0.
Proof. destruct s as [| it tl]; [reflexivity | destruct it; reflexivity]. Qed.

Lemma zero_cons_tail_encStack (s : list Item) :
  Cons S0 (tl (encStack s)) = encStack s.
Proof.
  rewrite <- (head_encStack s). symmetry. apply Cons_unfold.
Qed.

Lemma encItem_z_merge (a b : N) (u : side) :
  encItem (Iz a) (encItem (Iz b) u) = encItem (Iz (a + b + 1)) u.
Proof.
  simpl. replace (a + b + 1) with (a + (b + 1)) by lia.
  rewrite rep01_add, rep01_succ. reflexivity.
Qed.

Lemma enc_pushZPlus (k : N) (s : list Item) :
  encStack (pushZPlus k s) = rep01 (k + 1) (encStack s).
Proof.
  destruct s as [| it tl]; simpl.
  - rewrite rep01_succ. reflexivity.
  - destruct it; simpl; try (rewrite rep01_succ; reflexivity).
    replace (n + k + 1) with (k + (n + 1)) by lia.
    rewrite rep01_add, !rep01_succ. reflexivity.
Qed.

Lemma enc_pushRaw (rt : RawTok) (s : list Item) :
  encStack (pushRaw rt s) = encRaw rt (encStack s).
Proof.
  destruct rt as [d | d | d]; simpl.
  - destruct (N.eqb_spec d 0) as [-> | H0].
    + rewrite enc_pushZPlus, rep01_succ, rep01_0, repBit_0. reflexivity.
    + destruct (N.eqb_spec d 1) as [-> | H1].
      * simpl. reflexivity.
      * simpl. replace d with ((d - 2) + 1 + 1) at 2 by lia.
        rewrite !repBit_succ. reflexivity.
  - reflexivity.
  - destruct (N.eqb_spec d 0) as [-> | H0].
    + simpl. reflexivity.
    + destruct (N.eqb_spec d 1) as [-> | H1].
      * simpl. reflexivity.
      * simpl. replace d with ((d - 2) + 1 + 1) at 2 by lia.
        rewrite !repBit_succ. reflexivity.
Qed.

Lemma enc_popItem_none {s : list Item} (h : popItem s = None) :
  encStack s = const S0.
Proof.
  destruct s as [| it tl]; [reflexivity |].
  destruct it; simpl in h; try discriminate.
  destruct (n =? 0); discriminate.
Qed.

Lemma enc_popItem_some {s s1 : list Item} {rt : RawTok}
    (h : popItem s = Some (rt, s1)) :
  encStack s = encRaw rt (encStack s1).
Proof.
  destruct s as [| it tl]; [discriminate |].
  destruct it; simpl in h; try (inversion h; subst; simpl; reflexivity).
  - destruct (N.eqb_spec n 0) as [-> | H0]; inversion h; subst; clear h.
    + simpl. reflexivity.
    + simpl. replace n with ((n - 1) + 1) at 1 by lia.
      rewrite rep01_succ. reflexivity.
  - inversion h; subst; clear h. simpl.
    replace (n + 2) with (n + 1 + 1) by lia. rewrite !repBit_succ. reflexivity.
  - inversion h; subst; clear h. simpl.
    replace (n + 2) with (n + 1 + 1) by lia. rewrite !repBit_succ. reflexivity.
Qed.

Lemma enc_bump1 (s : list Item) :
  encStack (bump1 s) = Cons S0 (Cons S1 (tl (encStack s))).
Proof.
  destruct s as [| it tl]; simpl; [reflexivity |].
  destruct it; simpl; try reflexivity.
  - rewrite enc_pushZPlus.
    replace (1 + 1) with (0 + 1 + 1) by lia.
    rewrite !rep01_succ, rep01_0. reflexivity.
  - destruct (N.eqb_spec n 0) as [-> | H0]; simpl; [reflexivity |].
    replace n with ((n - 1) + 1) at 2 by lia.
    rewrite rep01_succ. reflexivity.
  - rewrite repBit_succ. reflexivity.
  - destruct (N.eqb_spec n 0) as [-> | H0]; simpl; [reflexivity |].
    replace n with ((n - 1) + 1) at 2 by lia.
    rewrite repBit_succ. reflexivity.
  - destruct (N.eqb_spec n 0) as [-> | H0]; simpl; [reflexivity |].
    replace n with ((n - 1) + 1) at 2 by lia.
    rewrite repBit_succ. reflexivity.
Qed.

Lemma enc_bump001 (s : list Item) :
  encStack (bump001 s) = Cons S0 (Cons S0 (Cons S1 (tl (encStack s)))).
Proof.
  destruct s as [| it tl]; simpl; [reflexivity |].
  destruct it; simpl; try reflexivity.
  - rewrite enc_pushZPlus, rep01_succ, rep01_0. reflexivity.
  - destruct (N.eqb_spec n 0) as [-> | H0]; simpl; [reflexivity |].
    replace n with ((n - 1) + 1) at 2 by lia.
    rewrite rep01_succ. reflexivity.
  - replace (n + 2) with (n + 1 + 1) by lia.
    rewrite !repBit_succ. reflexivity.
  - destruct (N.eqb_spec n 0) as [-> | H0]; simpl; [reflexivity |].
    replace n with ((n - 1) + 1) at 2 by lia.
    rewrite repBit_succ. reflexivity.
  - destruct (N.eqb_spec n 0) as [-> | H0]; simpl; [reflexivity |].
    replace n with ((n - 1) + 1) at 2 by lia.
    rewrite repBit_succ. reflexivity.
Qed.

Lemma pushZPlus_of_notZHead (k : N) {r : list Item} (hr : notZHead r = true) :
  pushZPlus k r = Iz k :: r.
Proof.
  destruct r as [| it tl]; [reflexivity |].
  destruct it; simpl in *; try reflexivity; discriminate.
Qed.

Lemma halts_evstep : forall c c',
  halts tm c' -> c -[ tm ]->* c' -> halts tm c.
Proof.
  intros c c' Hh Hev. induction Hev; eauto using halts_step.
Qed.

Lemma tm_left {q q' : Q} {b w : Sym} {l r : side} {tgt : Q * tape}
    (h : tm (q, b) = Some (w, L, q'))
    (hr : cfgAt q' l (Cons w r) -[ tm ]->* tgt) :
  cfgAt q (Cons b l) r -[ tm ]->* tgt.
Proof.
  eapply evstep_step; [exact (step_left h) | exact hr].
Qed.

Lemma tm_left_def {q q' : Q} {w : Sym} {r : side} {tgt : Q * tape}
    (h : tm (q, S0) = Some (w, L, q'))
    (hr : cfgAt q' (const S0) (Cons w r) -[ tm ]->* tgt) :
  cfgAt q (const S0) r -[ tm ]->* tgt.
Proof.
  eapply evstep_step; [exact (step_left h) | exact hr].
Qed.

Lemma tm_left_enc {q q' : Q} {w : Sym} {s : list Item} {r : side} {tgt : Q * tape}
    (h : tm (q, S0) = Some (w, L, q'))
    (hr : cfgAt q' (tl (encStack s)) (Cons w r) -[ tm ]->* tgt) :
  cfgAt q (encStack s) r -[ tm ]->* tgt.
Proof.
  rewrite <- (zero_cons_tail_encStack s).
  exact (tm_left h hr).
Qed.

Lemma tm_right_cons_cons {q q' : Q} {b w c : Sym} {l r : side} {tgt : Q * tape}
    (h : tm (q, b) = Some (w, R, q'))
    (hr : cfgAt q' (Cons c (Cons w l)) r -[ tm ]->* tgt) :
  cfgAt q (Cons b l) (Cons c r) -[ tm ]->* tgt.
Proof.
  eapply evstep_step; [exact (step_right h) | exact hr].
Qed.

Lemma tm_right_cons_def {q q' : Q} {b w : Sym} {l : side} {tgt : Q * tape}
    (h : tm (q, b) = Some (w, R, q'))
    (hr : cfgAt q' (Cons S0 (Cons w l)) (const S0) -[ tm ]->* tgt) :
  cfgAt q (Cons b l) (const S0) -[ tm ]->* tgt.
Proof.
  eapply evstep_step; [exact (step_right h) | exact hr].
Qed.

Lemma tm_right_cons_enc {q q' : Q} {b w : Sym} {l : side} {s : list Item} {tgt : Q * tape}
    (h : tm (q, b) = Some (w, R, q'))
    (hr : cfgAt q' (Cons S0 (Cons w l)) (tl (encStack s)) -[ tm ]->* tgt) :
  cfgAt q (Cons b l) (encStack s) -[ tm ]->* tgt.
Proof.
  rewrite <- (zero_cons_tail_encStack s).
  exact (tm_right_cons_cons h hr).
Qed.

Lemma tm_right_def_cons {q q' : Q} {w c : Sym} {r : side} {tgt : Q * tape}
    (h : tm (q, S0) = Some (w, R, q'))
    (hr : cfgAt q' (Cons c (Cons w (const S0))) r -[ tm ]->* tgt) :
  cfgAt q (const S0) (Cons c r) -[ tm ]->* tgt.
Proof.
  eapply evstep_step; [exact (step_right h) | exact hr].
Qed.

Lemma tm_right_def_def {q q' : Q} {w : Sym} {tgt : Q * tape}
    (h : tm (q, S0) = Some (w, R, q'))
    (hr : cfgAt q' (Cons S0 (Cons w (const S0))) (const S0) -[ tm ]->* tgt) :
  cfgAt q (const S0) (const S0) -[ tm ]->* tgt.
Proof.
  eapply evstep_step; [exact (step_right h) | exact hr].
Qed.

Lemma tm_right_def_enc {q q' : Q} {w : Sym} {s : list Item} {tgt : Q * tape}
    (h : tm (q, S0) = Some (w, R, q'))
    (hr : cfgAt q' (Cons S0 (Cons w (const S0))) (tl (encStack s)) -[ tm ]->* tgt) :
  cfgAt q (const S0) (encStack s) -[ tm ]->* tgt.
Proof.
  rewrite <- (zero_cons_tail_encStack s).
  exact (tm_right_def_cons h hr).
Qed.

Lemma tm_right_enc_cons {q q' : Q} {w c : Sym} {s : list Item} {r : side} {tgt : Q * tape}
    (h : tm (q, S0) = Some (w, R, q'))
    (hr : cfgAt q' (Cons c (Cons w (tl (encStack s)))) r -[ tm ]->* tgt) :
  cfgAt q (encStack s) (Cons c r) -[ tm ]->* tgt.
Proof.
  rewrite <- (zero_cons_tail_encStack s).
  exact (tm_right_cons_cons h hr).
Qed.

Lemma tm_right_enc_def {q q' : Q} {w : Sym} {s : list Item} {tgt : Q * tape}
    (h : tm (q, S0) = Some (w, R, q'))
    (hr : cfgAt q' (Cons S0 (Cons w (tl (encStack s)))) (const S0) -[ tm ]->* tgt) :
  cfgAt q (encStack s) (const S0) -[ tm ]->* tgt.
Proof.
  rewrite <- (zero_cons_tail_encStack s).
  exact (tm_right_cons_def h hr).
Qed.

Lemma tm_right_enc_enc {q q' : Q} {w : Sym} {s1 s2 : list Item} {tgt : Q * tape}
    (h : tm (q, S0) = Some (w, R, q'))
    (hr : cfgAt q' (Cons S0 (Cons w (tl (encStack s1)))) (tl (encStack s2)) -[ tm ]->* tgt) :
  cfgAt q (encStack s1) (encStack s2) -[ tm ]->* tgt.
Proof.
  rewrite <- (zero_cons_tail_encStack s1).
  exact (tm_right_cons_enc h hr).
Qed.

Lemma walkInA_ones : forall (d : N) (l r : side),
  cfgAt A (repBit S1 (d + 1) l) r -[ tm ]->* cfgAt A l (repBit S0 (d + 1) r).
Proof.
  induction d as [| d IH] using N.peano_ind; intros l r.
  - rewrite N.add_0_l. replace 1 with (0 + 1) by lia.
    rewrite !repBit_succ, !repBit_0.
    exact (tm_left tm_A1 (evstep_refl _ _)).
  - replace (N.succ d) with (d + 1) by lia.
    rewrite (repBit_succ S1 (d + 1)).
    eapply tm_left; [exact tm_A1 |].
    eapply evstep_trans; [apply IH |].
    rewrite repBit_cons_comm, <- repBit_succ.
    apply evstep_refl.
Qed.

Lemma m4_walk_succ_in (k : N) (l1 r : list Item) :
  cfgAt B (encRaw (Rr0 (k + 2)) (encStack l1)) (tl (encStack r)) -[ tm ]->*
  encodeMode M4 (bump1 l1) (pushRaw (Rr2 k) r).
Proof.
  cbn [encodeMode]. rewrite enc_bump1, enc_pushRaw. cbn [encRaw tl].
  eapply tm_left; [exact tm_B0 |].
  eapply tm_left; [exact tm_C1 |].
  rewrite zero_cons_tail_encStack.
  replace (k + 2) with ((k + 1) + 1) by lia.
  eapply evstep_trans; [apply walkInA_ones |].
  rewrite !repBit_succ.
  eapply tm_right_enc_cons; [exact tm_A0 |].
  apply evstep_refl.
Qed.

Lemma step_init0 :
  c0 -[ tm ]->* encodeMode M4 [Iz 0] [].
Proof.
  unfold c0, tape0, encodeMode, cfgAt.
  cbn [encStack encItem rep01 rep01_nat N.to_nat tl hd].
  eapply evstep_step; [exact (step_right tm_A0) |].
  apply evstep_refl.
Qed.

Lemma halted_mHalt5 (d : N) (l r : list Item) :
  halted tm (encodeMode (MHalt5 d) l r).
Proof. reflexivity. Qed.

Lemma halted_mHalt6 (d : N) (l r : list Item) :
  halted tm (encodeMode (MHalt6 d) l r).
Proof. reflexivity. Qed.

Lemma halts_halted (c : Q * tape) (h : halted tm c) : halts tm c.
Proof. exists 0%nat, c. split; [apply multistep_0 | exact h]. Qed.

Definition ValidModeStep (m : Mode) (l r : list Item)
    (res : option (Mode * list Item * list Item)) : Prop :=
  match res with
  | None => halts tm (encodeMode m l r)
  | Some (m', l', r') => encodeMode m l r -[ tm ]->* encodeMode m' l' r'
  end.

Lemma N_cases1 (n : N) : n = 0 \/ exists k, n = k + 1.
Proof.
  destruct (N.eqb_spec n 0) as [-> | H0]; [left; reflexivity |].
  right. exists (n - 1). lia.
Qed.

Lemma N_cases2 (n : N) : n = 0 \/ n = 1 \/ exists k, n = k + 2.
Proof.
  destruct (N.eqb_spec n 0) as [-> | H0]; [left; reflexivity |].
  destruct (N.eqb_spec n 1) as [-> | H1]; [right; left; reflexivity |].
  right; right. exists (n - 2). lia.
Qed.

Lemma N_cases3 (n : N) : n = 0 \/ n = 1 \/ n = 2 \/ exists k, n = k + 3.
Proof.
  destruct (N.eqb_spec n 0) as [-> | H0]; [left; reflexivity |].
  destruct (N.eqb_spec n 1) as [-> | H1]; [right; left; reflexivity |].
  destruct (N.eqb_spec n 2) as [-> | H2]; [right; right; left; reflexivity |].
  right; right; right. exists (n - 3). lia.
Qed.

Lemma N_eqb_add_pos_0 (k : N) (p : positive) : (k + Npos p =? 0) = false.
Proof. apply N.eqb_neq. lia. Qed.

Lemma N_eqb_add2_1 (k : N) : (k + 2 =? 1) = false.
Proof. apply N.eqb_neq. lia. Qed.

Lemma N_eqb_add3_1 (k : N) : (k + 3 =? 1) = false.
Proof. apply N.eqb_neq. lia. Qed.

Lemma N_eqb_add3_2 (k : N) : (k + 3 =? 2) = false.
Proof. apply N.eqb_neq. lia. Qed.

Lemma N_sub_add_cancel (k c : N) : k + c - c = k.
Proof. lia. Qed.

Lemma repBit_1 (b : Sym) (u : side) : repBit b 1 u = Cons b u.
Proof. reflexivity. Qed.

Lemma repBit_2 (b : Sym) (u : side) : repBit b 2 u = Cons b (Cons b u).
Proof. reflexivity. Qed.

Lemma repBit_add2 (b : Sym) (n : N) (u : side) :
  repBit b (n + 2) u = Cons b (Cons b (repBit b n u)).
Proof. replace (n + 2) with (n + 1 + 1) by lia. rewrite !repBit_succ. reflexivity. Qed.

Lemma repBit_add3 (b : Sym) (n : N) (u : side) :
  repBit b (n + 3) u = Cons b (Cons b (Cons b (repBit b n u))).
Proof. replace (n + 3) with (n + 1 + 1 + 1) by lia. rewrite !repBit_succ. reflexivity. Qed.

Lemma rep01_1 (u : side) : rep01 1 u = Cons S0 (Cons S1 u).
Proof. reflexivity. Qed.

Lemma rep01_2 (u : side) : rep01 2 u = Cons S0 (Cons S1 (Cons S0 (Cons S1 u))).
Proof. reflexivity. Qed.

Ltac tm_do_left h :=
  lazymatch goal with
  | |- cfgAt _ (Cons _ _) _ -[ tm ]->* _ => eapply (tm_left h)
  | |- cfgAt _ (const S0) _ -[ tm ]->* _ => eapply (tm_left_def h)
  | |- cfgAt _ (encStack _) _ -[ tm ]->* _ => eapply (tm_left_enc h)
  end.

Ltac tm_do_right h :=
  lazymatch goal with
  | |- cfgAt _ (Cons _ _) (Cons _ _) -[ tm ]->* _ => eapply (tm_right_cons_cons h)
  | |- cfgAt _ (Cons _ _) (const S0) -[ tm ]->* _ => eapply (tm_right_cons_def h)
  | |- cfgAt _ (Cons _ _) (encStack _) -[ tm ]->* _ => eapply (tm_right_cons_enc h)
  | |- cfgAt _ (const S0) (Cons _ _) -[ tm ]->* _ => eapply (tm_right_def_cons h)
  | |- cfgAt _ (const S0) (const S0) -[ tm ]->* _ => eapply (tm_right_def_def h)
  | |- cfgAt _ (const S0) (encStack _) -[ tm ]->* _ => eapply (tm_right_def_enc h)
  | |- cfgAt _ (encStack _) (Cons _ _) -[ tm ]->* _ => eapply (tm_right_enc_cons h)
  | |- cfgAt _ (encStack _) (const S0) -[ tm ]->* _ => eapply (tm_right_enc_def h)
  | |- cfgAt _ (encStack _) (encStack _) -[ tm ]->* _ => eapply (tm_right_enc_enc h)
  end.

Ltac tm_step_once :=
  lazymatch goal with
  | |- cfgAt A (Cons S1 _) _ -[ tm ]->* _ => tm_do_left tm_A1
  | |- cfgAt A _ _ -[ tm ]->* _ => tm_do_right tm_A0
  | |- cfgAt B (Cons S1 _) _ -[ tm ]->* _ => tm_do_right tm_B1
  | |- cfgAt B _ _ -[ tm ]->* _ => tm_do_left tm_B0
  | |- cfgAt C (Cons S1 _) _ -[ tm ]->* _ => tm_do_left tm_C1
  | |- cfgAt C _ _ -[ tm ]->* _ => tm_do_right tm_C0
  | |- cfgAt D (Cons S1 _) _ -[ tm ]->* _ => tm_do_left tm_D1
  | |- cfgAt D _ _ -[ tm ]->* _ => tm_do_right tm_D0
  | |- cfgAt E (Cons S1 _) _ -[ tm ]->* _ => tm_do_left tm_E1
  | |- cfgAt E _ _ -[ tm ]->* _ => tm_do_left tm_E0
  | |- cfgAt F (Cons S1 _) _ -[ tm ]->* _ => fail "halted"
  | |- cfgAt F _ _ -[ tm ]->* _ => tm_do_right tm_F0
  end.

Lemma z00_Sym_sym : @Cons Sym S0 (@const sym S0) = @const sym S0.
Proof. exact z00. Qed.

Lemma z00_Sym_Sym : @Cons Sym S0 (@const Sym S0) = @const Sym S0.
Proof. exact z00. Qed.

Lemma z00_sym_Sym : @Cons sym S0 (@const Sym S0) = @const sym S0.
Proof. exact z00. Qed.

Lemma zero_cons_tail_encStack_Sym (s : list Item) :
  @Cons Sym S0 (tl (encStack s)) = encStack s.
Proof. exact (zero_cons_tail_encStack s). Qed.

Ltac tm_simp_stream :=
  rewrite ?zero_cons_tail_encStack, ?zero_cons_tail_encStack_Sym,
          ?z00, ?z00_Sym_sym, ?z00_Sym_Sym, ?z00_sym_Sym.

Ltac tm_prep :=
  rewrite ?N_eqb_add_pos_0, ?N_eqb_add2_1, ?N_eqb_add3_1, ?N_eqb_add3_2, ?N_sub_add_cancel;
  cbn [ValidModeStep N.eqb Pos.eqb]; unfold encodeMode.

Ltac tm_norm :=
  rewrite ?N_eqb_add_pos_0, ?N_eqb_add2_1, ?N_eqb_add3_1, ?N_eqb_add3_2, ?N_sub_add_cancel;
  cbn [ValidModeStep N.eqb Pos.eqb encodeMode encRaw encStack encItem tl];
  rewrite ?enc_pushZPlus, ?enc_pushRaw, ?enc_bump1, ?enc_bump001;
  rewrite ?enc_pushZPlus, ?enc_pushRaw, ?enc_bump1, ?enc_bump001;
  cbn [encodeMode encRaw encStack encItem tl];
  rewrite ?repBit_add3, ?repBit_add2, ?repBit_succ, ?repBit_0, ?repBit_1, ?repBit_2,
          ?rep01_succ, ?rep01_0, ?rep01_1, ?rep01_2;
  cbn [tl];
  repeat (change (tl (const S0)) with (const S0));
  tm_simp_stream.

Ltac tm_run :=
  tm_norm;
  let rec go n :=
    match n with
    | O => first [ apply evstep_refl | match goal with |- ?G => idtac "LIMIT:" G; fail end ]
    | S ?n' =>
      first [ apply evstep_refl
            | tm_step_once; tm_simp_stream; go n'
            | match goal with |- ?G => idtac "STUCK:" G; fail end ]
    end in
  go 25%nat.

Lemma stepBase1_m0_sound (l r : list Item) :
  ValidModeStep M0 l r (stepBase1 M0 l r).
Proof.
  unfold stepBase1. tm_run.
Qed.

Lemma stepBase1_m3_sound (l r : list Item) :
  ValidModeStep M3 l r (stepBase1 M3 l r).
Proof.
  unfold stepBase1. tm_run.
Qed.

Lemma stepBase1_m5_sound (l r : list Item) :
  ValidModeStep M5 l r (stepBase1 M5 l r).
Proof.
  unfold stepBase1.
  destruct (popItem l) as [[[d | d | d] l1] |] eqn:Hl.
  - destruct (N_cases1 d) as [-> | [d' ->]];
      tm_prep; rewrite (enc_popItem_some Hl); tm_run.
  - tm_prep; rewrite (enc_popItem_some Hl); tm_run.
  - destruct (N_cases1 d) as [-> | [d' ->]];
      tm_prep; rewrite (enc_popItem_some Hl); tm_run.
  - tm_prep; rewrite (enc_popItem_none Hl); tm_run.
Qed.

Lemma stepBase1_m6_sound (l r : list Item) :
  ValidModeStep M6 l r (stepBase1 M6 l r).
Proof.
  unfold stepBase1.
  destruct (popItem l) as [[[d | d | d] l1] |] eqn:Hl.
  - destruct (N_cases1 d) as [-> | [d' ->]];
      tm_prep; rewrite (enc_popItem_some Hl); tm_run.
  - tm_prep; rewrite (enc_popItem_some Hl); tm_run.
  - destruct (N_cases1 d) as [-> | [d' ->]];
      tm_prep; rewrite (enc_popItem_some Hl); tm_run.
  - tm_prep; rewrite (enc_popItem_none Hl); tm_run.
Qed.

Lemma stepBase1_m4_sound (l r : list Item) :
  ValidModeStep M4 l r (stepBase1 M4 l r).
Proof.
  unfold stepBase1.
  destruct (popItem l) as [[[d | d | d] l1] |] eqn:Hl.
  - destruct (N_cases2 d) as [-> | [-> | [d' ->]]].
    + destruct (popItem r) as [[[d3 | d3 | d3] rs3] |] eqn:Hr.
      * destruct (N_cases1 d3) as [-> | [d3' ->]];
          tm_prep; rewrite (enc_popItem_some Hl), (enc_popItem_some Hr); tm_run.
      * tm_prep; rewrite (enc_popItem_some Hl), (enc_popItem_some Hr); tm_run.
      * destruct (N_cases3 d3) as [-> | [-> | [-> | [d3' ->]]]];
          tm_prep; rewrite (enc_popItem_some Hl), (enc_popItem_some Hr); tm_run.
      * tm_prep; rewrite (enc_popItem_some Hl), (enc_popItem_none Hr); tm_run.
    + tm_prep; rewrite (enc_popItem_some Hl); tm_run.
    + rewrite N_eqb_add_pos_0, N_eqb_add2_1, N_sub_add_cancel.
      cbn [ValidModeStep]. unfold encodeMode at 1. rewrite (enc_popItem_some Hl).
      exact (m4_walk_succ_in d' l1 r).
  - tm_prep; rewrite (enc_popItem_some Hl); tm_run.
  - tm_prep; rewrite (enc_popItem_some Hl); tm_run.
  - tm_prep; rewrite (enc_popItem_none Hl); tm_run.
Qed.

Lemma stepBase1_m1_nil_sound {l : list Item} (r : list Item) (hl : popItem l = None) :
  ValidModeStep M1 l r (stepBase1 M1 l r).
Proof.
  unfold stepBase1. rewrite hl.
  destruct (popItem r) as [[[d1 | d1 | d1] rs1] |] eqn:Hr.
  - destruct (N_cases1 d1) as [-> | [d1' ->]];
      tm_prep; rewrite (enc_popItem_none hl), (enc_popItem_some Hr); tm_run.
  - tm_prep; rewrite (enc_popItem_none hl), (enc_popItem_some Hr); tm_run.
  - destruct (N_cases2 d1) as [-> | [-> | [d1' ->]]];
      tm_prep; rewrite (enc_popItem_none hl), (enc_popItem_some Hr); tm_run.
  - tm_prep; rewrite (enc_popItem_none hl), (enc_popItem_none Hr); tm_run.
Qed.

Lemma stepBase1_m1_r0_sound {l l0 : list Item} (d0 : N) (r : list Item)
    (hl : popItem l = Some (Rr0 d0, l0)) :
  ValidModeStep M1 l r (stepBase1 M1 l r).
Proof.
  unfold stepBase1. rewrite hl.
  destruct (N_cases2 d0) as [-> | [-> | [d0' ->]]];
    tm_prep; rewrite (enc_popItem_some hl); tm_run.
Qed.

Lemma stepBase1_m1_r1_sound {l l0 : list Item} (d0 : N) (r : list Item)
    (hl : popItem l = Some (Rr1 d0, l0)) :
  ValidModeStep M1 l r (stepBase1 M1 l r).
Proof.
  unfold stepBase1. rewrite hl.
  destruct (popItem r) as [[[d1 | d1 | d1] rs1] |] eqn:Hr.
  - destruct (N_cases1 d1) as [-> | [d1' ->]];
      tm_prep; rewrite (enc_popItem_some hl), (enc_popItem_some Hr); tm_run.
  - tm_prep; rewrite (enc_popItem_some hl), (enc_popItem_some Hr); tm_run.
  - destruct (N_cases2 d1) as [-> | [-> | [d1' ->]]];
      tm_prep; rewrite (enc_popItem_some hl), (enc_popItem_some Hr); tm_run.
  - tm_prep; rewrite (enc_popItem_some hl), (enc_popItem_none Hr); tm_run.
Qed.

Lemma stepBase1_m1_r2_sound {l l0 : list Item} (d0 : N) (r : list Item)
    (hl : popItem l = Some (Rr2 d0, l0)) :
  ValidModeStep M1 l r (stepBase1 M1 l r).
Proof.
  unfold stepBase1. rewrite hl.
  destruct (N_cases1 d0) as [-> | [d0' ->]];
  destruct (popItem r) as [[[d1 | d1 | d1] rs1] |] eqn:Hr.
  - destruct (N_cases1 d1) as [-> | [d1' ->]];
      tm_prep; rewrite (enc_popItem_some hl), (enc_popItem_some Hr); tm_run.
  - tm_prep; rewrite (enc_popItem_some hl), (enc_popItem_some Hr); tm_run.
  - destruct (N_cases2 d1) as [-> | [-> | [d1' ->]]];
      tm_prep; rewrite (enc_popItem_some hl), (enc_popItem_some Hr); tm_run.
  - tm_prep; rewrite (enc_popItem_some hl), (enc_popItem_none Hr); tm_run.
  - destruct (N_cases1 d1) as [-> | [d1' ->]];
      tm_prep; rewrite (enc_popItem_some hl), (enc_popItem_some Hr); tm_run.
  - tm_prep; rewrite (enc_popItem_some hl), (enc_popItem_some Hr); tm_run.
  - destruct (N_cases2 d1) as [-> | [-> | [d1' ->]]];
      tm_prep; rewrite (enc_popItem_some hl), (enc_popItem_some Hr); tm_run.
  - tm_prep; rewrite (enc_popItem_some hl), (enc_popItem_none Hr); tm_run.
Qed.

Lemma stepBase1_m2_nil_sound {l : list Item} (r : list Item) (hl : popItem l = None) :
  ValidModeStep M2 l r (stepBase1 M2 l r).
Proof.
  unfold stepBase1. rewrite hl.
  destruct (popItem r) as [[[d1 | d1 | d1] rs1] |] eqn:Hr.
  - destruct (N_cases1 d1) as [-> | [d1' ->]];
      tm_prep; rewrite (enc_popItem_none hl), (enc_popItem_some Hr); tm_run.
  - tm_prep; rewrite (enc_popItem_none hl), (enc_popItem_some Hr); tm_run.
  - destruct (N_cases3 d1) as [-> | [-> | [-> | [d1' ->]]]];
      tm_prep; rewrite (enc_popItem_none hl), (enc_popItem_some Hr); tm_run.
  - tm_prep; rewrite (enc_popItem_none hl), (enc_popItem_none Hr); tm_run.
Qed.

Lemma stepBase1_m2_r0_sound {l l0 : list Item} (d0 : N) (r : list Item)
    (hl : popItem l = Some (Rr0 d0, l0)) :
  ValidModeStep M2 l r (stepBase1 M2 l r).
Proof.
  unfold stepBase1. rewrite hl.
  destruct (N_cases2 d0) as [-> | [-> | [d0' ->]]];
    tm_prep; rewrite (enc_popItem_some hl); tm_run.
Qed.

Lemma stepBase1_m2_r1_sound {l l0 : list Item} (d0 : N) (r : list Item)
    (hl : popItem l = Some (Rr1 d0, l0)) :
  ValidModeStep M2 l r (stepBase1 M2 l r).
Proof.
  unfold stepBase1. rewrite hl.
  destruct (popItem r) as [[[d1 | d1 | d1] rs1] |] eqn:Hr.
  - destruct (N_cases1 d1) as [-> | [d1' ->]].
    + destruct (popItem rs1) as [[[d3 | d3 | d3] rs3] |] eqn:Hr3.
      * destruct (N_cases1 d3) as [-> | [d3' ->]];
          tm_prep; rewrite (enc_popItem_some hl), (enc_popItem_some Hr), (enc_popItem_some Hr3); tm_run.
      * tm_prep; rewrite (enc_popItem_some hl), (enc_popItem_some Hr), (enc_popItem_some Hr3); tm_run.
      * destruct (N_cases3 d3) as [-> | [-> | [-> | [d3' ->]]]];
          tm_prep; rewrite (enc_popItem_some hl), (enc_popItem_some Hr), (enc_popItem_some Hr3); tm_run.
      * tm_prep; rewrite (enc_popItem_some hl), (enc_popItem_some Hr), (enc_popItem_none Hr3); tm_run.
    + tm_prep; rewrite (enc_popItem_some hl), (enc_popItem_some Hr); tm_run.
  - tm_prep; rewrite (enc_popItem_some hl), (enc_popItem_some Hr); tm_run.
  - destruct (N_cases3 d1) as [-> | [-> | [-> | [d1' ->]]]];
      tm_prep; rewrite (enc_popItem_some hl), (enc_popItem_some Hr); tm_run.
  - tm_prep; rewrite (enc_popItem_some hl), (enc_popItem_none Hr); tm_run.
Qed.

Lemma stepBase1_m2_r2_0_sound {l l0 : list Item} (r : list Item)
    (hl : popItem l = Some (Rr2 0, l0)) :
  ValidModeStep M2 l r (stepBase1 M2 l r).
Proof.
  unfold stepBase1. rewrite hl.
  destruct (popItem r) as [[[d1 | d1 | d1] rs1] |] eqn:Hr.
  - destruct (N_cases1 d1) as [-> | [d1' ->]].
    + destruct (popItem rs1) as [[[d4 | d4 | d4] rs4] |] eqn:Hr4.
      * destruct (N_cases1 d4) as [-> | [d4' ->]];
          tm_prep; rewrite (enc_popItem_some hl), (enc_popItem_some Hr), (enc_popItem_some Hr4); tm_run.
      * tm_prep; rewrite (enc_popItem_some hl), (enc_popItem_some Hr), (enc_popItem_some Hr4); tm_run.
      * destruct (N_cases3 d4) as [-> | [-> | [-> | [d4' ->]]]];
          tm_prep; rewrite (enc_popItem_some hl), (enc_popItem_some Hr), (enc_popItem_some Hr4); tm_run.
      * tm_prep; rewrite (enc_popItem_some hl), (enc_popItem_some Hr), (enc_popItem_none Hr4); tm_run.
    + tm_prep; rewrite (enc_popItem_some hl), (enc_popItem_some Hr); tm_run.
  - tm_prep; rewrite (enc_popItem_some hl), (enc_popItem_some Hr); tm_run.
  - destruct (N_cases3 d1) as [-> | [-> | [-> | [d1' ->]]]];
      tm_prep; rewrite (enc_popItem_some hl), (enc_popItem_some Hr); tm_run.
  - tm_prep; rewrite (enc_popItem_some hl), (enc_popItem_none Hr); tm_run.
Qed.

Lemma stepBase1_m2_r2_1_sound {l l0 : list Item} (r : list Item)
    (hl : popItem l = Some (Rr2 1, l0)) :
  ValidModeStep M2 l r (stepBase1 M2 l r).
Proof.
  unfold stepBase1. rewrite hl.
  destruct (popItem r) as [[[d1 | d1 | d1] rs1] |] eqn:Hr.
  - destruct (N_cases1 d1) as [-> | [d1' ->]];
      tm_prep; rewrite (enc_popItem_some hl), (enc_popItem_some Hr); tm_run.
  - tm_prep; rewrite (enc_popItem_some hl), (enc_popItem_some Hr); tm_run.
  - destruct (N_cases3 d1) as [-> | [-> | [-> | [d1' ->]]]];
      tm_prep; rewrite (enc_popItem_some hl), (enc_popItem_some Hr); tm_run.
  - tm_prep; rewrite (enc_popItem_some hl), (enc_popItem_none Hr); tm_run.
Qed.

Lemma stepBase1_m2_r2_succ_sound {l l0 : list Item} (d0 : N) (r : list Item)
    (hl : popItem l = Some (Rr2 (d0 + 2), l0)) :
  ValidModeStep M2 l r (stepBase1 M2 l r).
Proof.
  unfold stepBase1. rewrite hl.
  rewrite N_eqb_add_pos_0, N_eqb_add2_1, N_sub_add_cancel.
  destruct (popItem r) as [[[d1 | d1 | d1] rs1] |] eqn:Hr.
  - destruct (N_cases1 d1) as [-> | [d1' ->]];
      tm_prep; rewrite (enc_popItem_some hl), (enc_popItem_some Hr); tm_run.
  - tm_prep; rewrite (enc_popItem_some hl), (enc_popItem_some Hr); tm_run.
  - destruct (N_cases3 d1) as [-> | [-> | [-> | [d1' ->]]]];
      tm_prep; rewrite (enc_popItem_some hl), (enc_popItem_some Hr); tm_run.
  - tm_prep; rewrite (enc_popItem_some hl), (enc_popItem_none Hr); tm_run.
Qed.

Theorem stepBase1_sound (m : Mode) (l r : list Item) :
  ValidModeStep m l r (stepBase1 m l r).
Proof.
  destruct m.
  - exact (stepBase1_m0_sound l r).
  - destruct (popItem l) as [[[d0 | d0 | d0] l0] |] eqn:Hl.
    + exact (stepBase1_m1_r0_sound d0 r Hl).
    + exact (stepBase1_m1_r1_sound d0 r Hl).
    + exact (stepBase1_m1_r2_sound d0 r Hl).
    + exact (stepBase1_m1_nil_sound r Hl).
  - destruct (popItem l) as [[[d0 | d0 | d0] l0] |] eqn:Hl.
    + exact (stepBase1_m2_r0_sound d0 r Hl).
    + exact (stepBase1_m2_r1_sound d0 r Hl).
    + destruct (N_cases2 d0) as [-> | [-> | [d0' ->]]].
      * exact (stepBase1_m2_r2_0_sound r Hl).
      * exact (stepBase1_m2_r2_1_sound r Hl).
      * exact (stepBase1_m2_r2_succ_sound d0' r Hl).
    + exact (stepBase1_m2_nil_sound r Hl).
  - exact (stepBase1_m3_sound l r).
  - exact (stepBase1_m4_sound l r).
  - exact (stepBase1_m5_sound l r).
  - exact (stepBase1_m6_sound l r).
  - apply halts_halted, halted_mHalt5.
  - apply halts_halted, halted_mHalt6.
Qed.

Lemma sweep_m1_rep01 : forall (k : N) (uL uR : side),
  cfgAt D (Cons S0 (Cons S1 uL)) (rep01 k uR) -[ tm ]->*
  cfgAt D (Cons S0 (Cons S1 (rep01 k uL))) uR.
Proof.
  induction k as [| k IH] using N.peano_ind; intros uL uR.
  - apply evstep_refl.
  - replace (N.succ k) with (k + 1) by lia.
    rewrite rep01_succ.
    assert (H1 : cfgAt D (Cons S0 (Cons S1 uL)) (Cons S0 (Cons S1 (rep01 k uR))) -[ tm ]->*
                 cfgAt D (Cons S0 (Cons S1 (Cons S0 (Cons S1 uL)))) (rep01 k uR)) by tm_run.
    eapply evstep_trans; [exact H1 |].
    eapply evstep_trans; [apply IH |].
    change (Cons S0 (Cons S1 uL)) with (rep01 1 uL).
    rewrite <- rep01_add. apply evstep_refl.
Qed.

Lemma sweep_m1_z_sound (l1 : list Item) (k : N) (rs1 : list Item) :
  ValidModeStep M1 (Ic0 :: l1) (Iz k :: rs1) (Some (M1, Ic0 :: pushZPlus k l1, rs1)).
Proof.
  cbn [ValidModeStep encodeMode encStack encItem tl].
  rewrite enc_pushZPlus, <- rep01_succ.
  apply sweep_m1_rep01.
Qed.

Lemma sweep_m2_rep01 : forall (k : N) (uL uR : side),
  hd uR = S0 ->
  cfgAt D (Cons S0 (Cons S0 (Cons S1 uL))) (Cons S1 (rep01 k uR)) -[ tm ]->*
  cfgAt D (Cons S0 (Cons S0 (Cons S1 (rep01 (k + 1) uL)))) (tl uR).
Proof.
  induction k as [| k IH] using N.peano_ind; intros uL uR Hu.
  - rewrite N.add_0_l, rep01_0, rep01_1.
    assert (Hcons : uR = Cons S0 (tl uR)) by (rewrite <- Hu; apply Cons_unfold).
    rewrite Hcons at 1. tm_run.
  - replace (N.succ k) with (k + 1) by lia.
    rewrite (rep01_succ k uR).
    assert (H1 : cfgAt D (Cons S0 (Cons S0 (Cons S1 uL))) (Cons S1 (Cons S0 (Cons S1 (rep01 k uR)))) -[ tm ]->*
                 cfgAt D (Cons S0 (Cons S0 (Cons S1 (Cons S0 (Cons S1 uL))))) (Cons S1 (rep01 k uR))) by tm_run.
    eapply evstep_trans; [exact H1 |].
    eapply evstep_trans; [apply IH; exact Hu |].
    change (Cons S0 (Cons S1 uL)) with (rep01 1 uL).
    rewrite <- rep01_add. apply evstep_refl.
Qed.

Lemma sweep_m2_z_sound (l1 : list Item) (k : N) (rs1 : list Item) :
  ValidModeStep M2 (Ic1 :: l1) (Iz k :: rs1) (Some (M2, Ic1 :: pushZPlus k l1, rs1)).
Proof.
  cbn [ValidModeStep encodeMode encStack encItem tl].
  rewrite enc_pushZPlus.
  apply sweep_m2_rep01, head_encStack.
Qed.

Lemma sweep_m4_rep01 : forall (k : N) (uL uR : side),
  hd uR = S0 ->
  cfgAt B (Cons S0 (Cons S1 (Cons S1 (rep01 (k + 1) uL)))) (tl uR) -[ tm ]->*
  cfgAt B (Cons S0 (Cons S1 (Cons S1 uL))) (tl (rep01 (k + 1) uR)).
Proof.
  induction k as [| k IH] using N.peano_ind; intros uL uR Hu.
  - rewrite N.add_0_l, rep01_1. cbn [tl].
    assert (Hcons : Cons S0 (tl uR) = uR) by (rewrite <- Hu; symmetry; apply Cons_unfold).
    eapply evstep_trans.
    + assert (H1 : cfgAt B (Cons S0 (Cons S1 (Cons S1 (Cons S0 (Cons S1 uL))))) (tl uR) -[ tm ]->*
                   cfgAt B (Cons S0 (Cons S1 (Cons S1 uL))) (Cons S1 (Cons S0 (tl uR)))) by tm_run.
      exact H1.
    + rewrite Hcons. apply evstep_refl.
  - replace (N.succ k) with (k + 1) by lia.
    assert (Hcons : Cons S0 (tl uR) = uR) by (rewrite <- Hu; symmetry; apply Cons_unfold).
    assert (H1 : cfgAt B (Cons S0 (Cons S1 (Cons S1 (rep01 (k + 1 + 1) uL)))) (tl uR) -[ tm ]->*
                 cfgAt B (Cons S0 (Cons S1 (Cons S1 (rep01 (k + 1) uL)))) (tl (rep01 1 uR))).
    { rewrite (rep01_succ (k + 1) uL), rep01_1. cbn [tl].
      eapply evstep_trans.
      - assert (Hs : cfgAt B (Cons S0 (Cons S1 (Cons S1 (Cons S0 (Cons S1 (rep01 (k + 1) uL)))))) (tl uR) -[ tm ]->*
                     cfgAt B (Cons S0 (Cons S1 (Cons S1 (rep01 (k + 1) uL)))) (Cons S1 (Cons S0 (tl uR)))) by tm_run.
        exact Hs.
      - rewrite Hcons. apply evstep_refl. }
    eapply evstep_trans; [exact H1 |].
    eapply evstep_trans; [apply IH; reflexivity |].
    rewrite <- rep01_add. apply evstep_refl.
Qed.

Lemma sweep_m4_z_sound (k : N) (l2 r : list Item) :
  ValidModeStep M4 (Ia1 :: Iz k :: l2) r (Some (M4, Ia1 :: l2, pushZPlus k r)).
Proof.
  cbn [ValidModeStep encodeMode encStack encItem].
  rewrite enc_pushZPlus, <- rep01_succ.
  apply sweep_m4_rep01, head_encStack.
Qed.

Theorem stepRle1_sound (m : Mode) (l r : list Item) :
  ValidModeStep m l r (stepRle1 m l r).
Proof.
  destruct m; unfold stepRle1; try apply stepBase1_sound.
  - destruct l as [| x l1]; [apply stepBase1_sound |].
    destruct x; try apply stepBase1_sound.
    destruct r as [| y rs1]; [apply stepBase1_sound |].
    destruct y; try apply stepBase1_sound.
    apply sweep_m1_z_sound.
  - destruct l as [| x l1]; [apply stepBase1_sound |].
    destruct x; try apply stepBase1_sound.
    destruct r as [| y rs1]; [apply stepBase1_sound |].
    destruct y; try apply stepBase1_sound.
    apply sweep_m2_z_sound.
  - destruct l as [| x l1]; [apply stepBase1_sound |].
    destruct x; try apply stepBase1_sound.
    destruct l1 as [| y l2]; [apply stepBase1_sound |].
    destruct y; try apply stepBase1_sound.
    apply sweep_m4_z_sound.
Qed.

Lemma N_sub_1_1 : 1 - 1 = 0. Proof. reflexivity. Qed.

Lemma N_sub_2_1 : 2 - 1 = 1. Proof. reflexivity. Qed.

Lemma N_sub_2_2 : 2 - 2 = 0. Proof. reflexivity. Qed.

Lemma N_sub_3_1 : 3 - 1 = 2. Proof. reflexivity. Qed.

Lemma N_sub_3_2 : 3 - 2 = 1. Proof. reflexivity. Qed.

Lemma N_sub_3_3 : 3 - 3 = 0. Proof. reflexivity. Qed.

Lemma N_add_1_1 : 1 + 1 = 2. Proof. reflexivity. Qed.

Lemma N_add_2_1 : 2 + 1 = 3. Proof. reflexivity. Qed.

Lemma N_add_1_2 : 1 + 2 = 3. Proof. reflexivity. Qed.

Lemma N_add_2_2 : 2 + 2 = 4. Proof. reflexivity. Qed.

Lemma N_sub_4_2 : 4 - 2 = 2. Proof. reflexivity. Qed.

Lemma N_add2_sub1 (n : N) : n + 2 - 1 = n + 1. Proof. lia. Qed.

Lemma N_add1_add1 (n : N) : n + 1 + 1 = n + 2. Proof. lia. Qed.

Lemma evstep_of_eq {c1 c2 : Q * tape} (h : c1 = c2) : c1 -[ tm ]->* c2.
Proof. subst. apply evstep_refl. Qed.

Ltac evstep_close :=
  apply evstep_of_eq;
  repeat (first [ reflexivity | lia | f_equal ]).

Ltac rle_simp H :=
  cbn [stepRle1 stepBase1 popItem pushRaw pushZPlus bump1 bump001 N.eqb Pos.eqb] in H;
  rewrite ?N.add_0_r, ?N.add_0_l, ?N.sub_0_r, ?N.sub_diag,
          ?N_sub_1_1, ?N_sub_2_1, ?N_sub_2_2, ?N_sub_3_1, ?N_sub_3_2, ?N_sub_3_3, ?N_sub_4_2,
          ?N_add_1_1, ?N_add_2_1, ?N_add_1_2, ?N_add_2_2, ?N_add2_sub1, ?N_add1_add1,
          ?N_eqb_add_pos_0, ?N_eqb_add2_1, ?N_eqb_add3_1, ?N_eqb_add3_2, ?N_sub_add_cancel in H;
  cbn [stepRle1 stepBase1 popItem pushRaw pushZPlus bump1 bump001 N.eqb Pos.eqb ValidModeStep] in H;
  rewrite ?N.add_0_r, ?N.add_0_l, ?N.sub_0_r, ?N.sub_diag,
          ?N_sub_1_1, ?N_sub_2_1, ?N_sub_2_2, ?N_sub_3_1, ?N_sub_3_2, ?N_sub_3_3, ?N_sub_4_2,
          ?N_add_1_1, ?N_add_2_1, ?N_add_1_2, ?N_add_2_2, ?N_add2_sub1, ?N_add1_add1,
          ?N_eqb_add_pos_0, ?N_eqb_add2_1, ?N_eqb_add3_1, ?N_eqb_add3_2, ?N_sub_add_cancel in H;
  cbn [stepRle1 stepBase1 popItem pushRaw pushZPlus bump1 bump001 N.eqb Pos.eqb ValidModeStep] in H.

Ltac rle_step :=
  lazymatch goal with
  | |- encodeMode ?m ?l ?r -[ tm ]->* _ =>
    let H := fresh in
    pose proof (stepRle1_sound m l r) as H;
    rle_simp H;
    eapply evstep_trans; [exact H | clear H]
  end.

Lemma m4_a1_c0_two (k : N) (lRest rTail : list Item) :
  encodeMode M4 (Ia1 :: Ic0 :: lRest) (Iz k :: rTail) -[ tm ]->*
  encodeMode M2 (Ic1 :: Ia1 :: lRest) (Iz k :: rTail).
Proof.
  destruct lRest as [| it tl]; [do 2 rle_step; evstep_close | destruct it; do 2 rle_step; evstep_close].
Qed.

Lemma m4_t00_c0_two (lRest rTail : list Item) :
  encodeMode M4 (It0 0 :: Ic0 :: lRest) rTail -[ tm ]->*
  encodeMode M1 (Ic0 :: It1 0 :: lRest) rTail.
Proof.
  destruct lRest as [| it tl]; [do 2 rle_step; evstep_close | destruct it; do 2 rle_step; evstep_close].
Qed.

Lemma m4_a1_c0_c0 (lRest rTail : list Item) :
  encodeMode M4 (Ia1 :: Ic0 :: lRest) (Ic0 :: rTail) -[ tm ]->*
  encodeMode M2 (Ic1 :: Ia1 :: lRest) (Ic0 :: rTail).
Proof.
  destruct lRest as [| it tl]; [do 2 rle_step; evstep_close | destruct it; do 2 rle_step; evstep_close].
Qed.

Lemma block_R1_a0 (b0 : N) (lRest rRest : list Item) :
  encodeMode M6 (Ic0 :: Iz 0 :: Ic0 :: lRest) (Ia1 :: Iz b0 :: rRest) -[ tm ]->*
  encodeMode M2 (Ic1 :: Iz (b0 + 2) :: It0 0 :: lRest) rRest.
Proof.
  do 3 rle_step.
  eapply evstep_trans; [apply m4_t00_c0_two |].
  do 6 rle_step. evstep_close.
Qed.

Lemma block_R1_a1 (b0 : N) (lRest rRest : list Item) :
  encodeMode M6 (Ic0 :: Iz 1 :: Ic0 :: lRest) (Ia1 :: Iz b0 :: rRest) -[ tm ]->*
  encodeMode M2 (Ic1 :: Iz (b0 + 2) :: Ia1 :: Ia1 :: lRest) rRest.
Proof.
  do 4 rle_step.
  eapply evstep_trans; [apply m4_a1_c0_c0 |].
  do 7 rle_step. evstep_close.
Qed.

Lemma block_R1 (a0 b0 : N) (lRest rRest : list Item) :
  encodeMode M6 (Ic0 :: Iz (a0 + 2) :: Ic0 :: lRest) (Ia1 :: Iz b0 :: rRest) -[ tm ]->*
  encodeMode M2 (Ic1 :: Iz (b0 + 2) :: Ia1 :: Iz a0 :: Ia1 :: lRest) rRest.
Proof.
  do 5 rle_step.
  eapply evstep_trans; [apply m4_a1_c0_two |].
  do 5 rle_step.
  eapply evstep_trans; [apply m4_a1_c0_two |].
  rle_step. evstep_close.
Qed.

Lemma block_M2_C0Z (ap0 : N) (lTail rRest : list Item) :
  encodeMode M2 (Ic1 :: lTail) (Ic0 :: Iz ap0 :: rRest) -[ tm ]->*
  encodeMode M1 (Ic0 :: Iz ap0 :: Ic0 :: lTail) rRest.
Proof.
  do 2 rle_step. evstep_close.
Qed.

Lemma block_M1_C0 (lTail rRest : list Item) :
  encodeMode M1 (Ic0 :: lTail) (Ic0 :: rRest) -[ tm ]->*
  encodeMode M6 (Ic0 :: lTail) (Ia1 :: rRest).
Proof.
  rle_step. evstep_close.
Qed.

Lemma block_M2_C0C0 (w0 : N) (lTail rRest : list Item) :
  encodeMode M2 (Ic1 :: Iz w0 :: lTail) (Ic0 :: Ic0 :: rRest) -[ tm ]->*
  encodeMode M4 (Ia1 :: lTail) (Iz (w0 + 1) :: It0 0 :: rRest).
Proof.
  do 6 rle_step. evstep_close.
Qed.

Lemma block_M2_C0A3Z (ap0 : N) (lTail rRest : list Item) :
  encodeMode M2 (Ic1 :: lTail) (Ic0 :: It0 1 :: Iz ap0 :: rRest) -[ tm ]->*
  encodeMode M2 (Ic1 :: Iz ap0 :: Ia1 :: Iz 0 :: Ia1 :: lTail) rRest.
Proof.
  do 4 rle_step.
  eapply evstep_trans; [apply m4_a1_c0_two |].
  do 4 rle_step. evstep_close.
Qed.

Lemma block_M2_T0Z (b0 : N) (lAfterC1 rRest : list Item) :
  encodeMode M2 (Ic1 :: lAfterC1) (It0 0 :: Iz b0 :: rRest) -[ tm ]->*
  encodeMode M2 (Ic1 :: Iz b0 :: It0 0 :: lAfterC1) rRest.
Proof.
  destruct lAfterC1 as [| it tl]; [do 4 rle_step; evstep_close | destruct it; do 4 rle_step; evstep_close].
Qed.

Lemma block_M2_C1_turn (w0 : N) (lTail rRest : list Item) :
  encodeMode M2 (Ic1 :: Iz (w0 + 2) :: lTail) (Ic1 :: rRest) -[ tm ]->*
  encodeMode M4 (Ia1 :: lTail) (Iz w0 :: Ic0 :: It0 1 :: rRest).
Proof.
  do 7 rle_step. evstep_close.
Qed.

Lemma pushZPlus_zero_pushZPlus (x0 : N) (r : list Item) :
  pushZPlus 0 (pushZPlus x0 r) = pushZPlus (x0 + 1) r.
Proof.
  destruct r as [| it tl]; [simpl; repeat (first [reflexivity | lia | f_equal]) |].
  destruct it; simpl; repeat (first [reflexivity | lia | f_equal]).
Qed.

Lemma block_L_a1 (x0 : N) (lRest r : list Item) :
  encodeMode M4 (Ia1 :: Iz x0 :: Ia1 :: lRest) r -[ tm ]->*
  encodeMode M4 (bump1 lRest) (Ic0 :: pushZPlus (x0 + 1) r).
Proof.
  rle_step. rle_step. rewrite pushZPlus_zero_pushZPlus. rle_step. apply evstep_refl.
Qed.

Lemma block_L_t0_zero (x0 : N) (lRest r : list Item) :
  encodeMode M4 (Ia1 :: Iz x0 :: It0 0 :: lRest) r -[ tm ]->*
  encodeMode M4 (bump1 lRest) (Ic1 :: pushZPlus (x0 + 1) r).
Proof.
  rle_step. rle_step. rewrite pushZPlus_zero_pushZPlus. rle_step. apply evstep_refl.
Qed.

Lemma block_L_t0_succ (x0 d0 : N) (lRest r : list Item) :
  encodeMode M4 (Ia1 :: Iz x0 :: It0 (d0 + 1) :: lRest) r -[ tm ]->*
  encodeMode M4 (bump1 lRest) (It2 d0 :: pushZPlus (x0 + 1) r).
Proof.
  rle_step. rle_step. rewrite pushZPlus_zero_pushZPlus.
  pose proof (stepRle1_sound M4 (It0 (d0 + 2) :: lRest) (pushZPlus (x0 + 1) r)) as H1.
  rle_simp H1.
  replace (d0 + 2 + 2 =? 1) with false in H1 by (symmetry; apply N.eqb_neq; lia).
  replace (d0 + 2 + 2 - 2) with (d0 + 2) in H1 by lia.
  rle_simp H1.
  exact H1.
Qed.

Lemma block_L_aa1 (lRest r : list Item) :
  encodeMode M4 (Ia1 :: Ia1 :: lRest) r -[ tm ]->*
  encodeMode M4 (bump1 lRest) (Ic0 :: pushZPlus 0 r).
Proof.
  do 2 rle_step. apply evstep_refl.
Qed.

Lemma block_L_at0_zero (lRest r : list Item) :
  encodeMode M4 (Ia1 :: It0 0 :: lRest) r -[ tm ]->*
  encodeMode M4 (bump1 lRest) (Ic1 :: pushZPlus 0 r).
Proof.
  do 2 rle_step. apply evstep_refl.
Qed.

Lemma block_L_at0_succ (d0 : N) (lRest r : list Item) :
  encodeMode M4 (Ia1 :: It0 (d0 + 1) :: lRest) r -[ tm ]->*
  encodeMode M4 (bump1 lRest) (It2 d0 :: pushZPlus 0 r).
Proof.
  rle_step.
  pose proof (stepRle1_sound M4 (It0 (d0 + 2) :: lRest) (pushZPlus 0 r)) as H1.
  rle_simp H1.
  replace (d0 + 2 + 2 =? 1) with false in H1 by (symmetry; apply N.eqb_neq; lia).
  replace (d0 + 2 + 2 - 2) with (d0 + 2) in H1 by lia.
  rle_simp H1.
  exact H1.
Qed.

Lemma block_L_bounce (u0 : N) (rRest : list Item) :
  encodeMode M4 [Iz 0] (Ic0 :: Iz u0 :: Ic0 :: rRest) -[ tm ]->*
  encodeMode M6 [Ic0; Iz u0; Ic0] (Ia1 :: rRest).
Proof.
  do 3 rle_step. apply evstep_refl.
Qed.

Lemma block_L_bump_pair (w : N) (tl rTail : list Item) :
  encodeMode M4 (bump1 (Iz w :: Ia1 :: tl)) (Ic0 :: rTail) -[ tm ]->*
  encodeMode M4 (bump1 tl) (Ic0 :: Iz w :: Ic0 :: rTail).
Proof.
  destruct (N_cases1 w) as [-> | [w0 ->]].
  - apply block_L_aa1.
  - cbn [bump1]. rewrite N_eqb_add_pos_0, N_sub_add_cancel.
    apply block_L_a1.
Qed.

Lemma pushZPlus_cons_eq (k : N) (x : Item) (tl sfx : list Item) :
  pushZPlus k (x :: tl) ++ sfx = pushZPlus k (x :: (tl ++ sfx)).
Proof. destruct x; reflexivity. Qed.

Lemma pushRaw_cons_eq (rt : RawTok) (x : Item) (tl sfx : list Item) :
  pushRaw rt (x :: tl) ++ sfx = pushRaw rt (x :: (tl ++ sfx)).
Proof.
  destruct rt as [d | d | d].
  - destruct (N_cases2 d) as [-> | [-> | [d' ->]]];
      [apply pushZPlus_cons_eq | reflexivity | cbn [pushRaw]; rewrite N_eqb_add_pos_0, N_eqb_add2_1; reflexivity].
  - reflexivity.
  - destruct (N_cases2 d) as [-> | [-> | [d' ->]]];
      [reflexivity | reflexivity | cbn [pushRaw]; rewrite N_eqb_add_pos_0, N_eqb_add2_1; reflexivity].
Qed.

Lemma bump1_cons2_eq (x y : Item) (tl sfx : list Item) :
  bump1 (x :: y :: tl) ++ sfx = bump1 (x :: y :: (tl ++ sfx)).
Proof.
  destruct x; try reflexivity.
  - cbn [bump1]. apply pushZPlus_cons_eq.
  - cbn [bump1]. destruct (n =? 0); reflexivity.
  - cbn [bump1]. destruct (n =? 0); reflexivity.
  - cbn [bump1]. destruct (n =? 0); reflexivity.
Qed.

Lemma bump001_cons2_eq (x y : Item) (tl sfx : list Item) :
  bump001 (x :: y :: tl) ++ sfx = bump001 (x :: y :: (tl ++ sfx)).
Proof.
  destruct x; try reflexivity.
  - cbn [bump001]. change (Ic0 :: pushZPlus 0 (y :: tl) ++ sfx = Ic0 :: pushZPlus 0 (y :: (tl ++ sfx))).
    f_equal. apply pushZPlus_cons_eq.
  - cbn [bump001]. destruct (n =? 0); reflexivity.
  - cbn [bump001]. destruct (n =? 0); reflexivity.
  - cbn [bump001]. destruct (n =? 0); reflexivity.
Qed.

Lemma pushZPlus_bump1_cons2_eq (k : N) (x y : Item) (tl sfx : list Item) :
  pushZPlus k (bump1 (x :: y :: tl)) ++ sfx = pushZPlus k (bump1 (x :: y :: (tl ++ sfx))).
Proof.
  destruct x; destruct y; cbn [bump1 pushZPlus]; try reflexivity;
    destruct (n =? 0); reflexivity.
Qed.

Lemma pushZPlus_pushRaw_cons_eq (k : N) (rt : RawTok) (x : Item) (tl sfx : list Item) :
  pushZPlus k (pushRaw rt (x :: tl)) ++ sfx = pushZPlus k (pushRaw rt (x :: (tl ++ sfx))).
Proof.
  destruct rt as [d | d | d].
  - destruct (N_cases2 d) as [-> | [-> | [d' ->]]];
      cbn [pushRaw]; rewrite ?N_eqb_add_pos_0, ?N_eqb_add2_1; destruct x; reflexivity.
  - destruct x; reflexivity.
  - destruct (N_cases2 d) as [-> | [-> | [d' ->]]];
      cbn [pushRaw]; rewrite ?N_eqb_add_pos_0, ?N_eqb_add2_1; destruct x; reflexivity.
Qed.

Lemma popItem_cons3_append (a b c : Item) (l sfx : list Item) :
  exists rt x y tl,
    popItem (a :: b :: c :: l) = Some (rt, x :: y :: tl) /\
    popItem (a :: b :: c :: (l ++ sfx)) = Some (rt, x :: y :: (tl ++ sfx)).
Proof.
  destruct a.
  - exists (Rr0 1), b, c, l. split; reflexivity.
  - exists (Rr2 0), b, c, l. split; reflexivity.
  - exists (Rr2 1), b, c, l. split; reflexivity.
  - destruct (N.eqb_spec n 0) as [-> | Hnz].
    + exists (Rr0 0), b, c, l. split; reflexivity.
    + exists (Rr0 0), (Iz (n - 1)), b, (c :: l).
      cbn [popItem]. apply N.eqb_neq in Hnz. rewrite Hnz. split; reflexivity.
  - exists (Rr0 (n + 2)), b, c, l. split; reflexivity.
  - exists (Rr1 n), b, c, l. split; reflexivity.
  - exists (Rr2 (n + 2)), b, c, l. split; reflexivity.
Qed.

Definition map_l_sfx (sfx : list Item) (res : option (Mode * list Item * list Item)) :
    option (Mode * list Item * list Item) :=
  match res with
  | None => None
  | Some (md, l1, r1) => Some (md, l1 ++ sfx, r1)
  end.

Ltac close_cons3 :=
  repeat match goal with
  | |- context [if ?b then _ else _] => destruct b
  | |- context [match ?x with _ => _ end] => destruct x
  end;
  cbn [map_l_sfx app];
  rewrite ?pushZPlus_pushRaw_cons_eq, ?pushZPlus_bump1_cons2_eq, ?bump1_cons2_eq,
          ?bump001_cons2_eq, ?pushRaw_cons_eq, ?pushZPlus_cons_eq;
  reflexivity.

Lemma stepBase1_cons3_append (m : Mode) (a b c : Item) (l r sfx : list Item) :
  stepBase1 m (a :: b :: c :: (l ++ sfx)) r =
  map_l_sfx sfx (stepBase1 m (a :: b :: c :: l) r).
Proof.
  destruct (popItem_cons3_append a b c l sfx) as [rt [x [y [tl [H1 H2]]]]].
  destruct m; cbn [stepBase1]; try reflexivity.
  - cbn [map_l_sfx]. rewrite pushZPlus_cons_eq. reflexivity.
  - rewrite H1, H2. destruct rt; close_cons3.
  - rewrite H1, H2. destruct rt; close_cons3.
  - rewrite H1, H2. destruct rt; close_cons3.
  - rewrite H1, H2. destruct rt; close_cons3.
  - rewrite H1, H2. destruct rt; close_cons3.
Qed.

Lemma stepRle1_cons3_append (m : Mode) (a b c : Item) (l r sfx : list Item) :
  stepRle1 m (a :: b :: c :: (l ++ sfx)) r =
  map_l_sfx sfx (stepRle1 m (a :: b :: c :: l) r).
Proof.
  destruct m; try apply stepBase1_cons3_append.
  - destruct a; try apply stepBase1_cons3_append.
    destruct r as [| r0 rs1]; try apply stepBase1_cons3_append.
    destruct r0; try apply stepBase1_cons3_append.
    cbn [stepRle1 map_l_sfx app]. f_equal. f_equal. f_equal. f_equal.
    symmetry. apply pushZPlus_cons_eq.
  - destruct a; try apply stepBase1_cons3_append.
    destruct r as [| r0 rs1]; try apply stepBase1_cons3_append.
    destruct r0; try apply stepBase1_cons3_append.
    cbn [stepRle1 map_l_sfx app]. f_equal. f_equal. f_equal. f_equal.
    symmetry. apply pushZPlus_cons_eq.
  - destruct a; try apply stepBase1_cons3_append.
    destruct b; try apply stepBase1_cons3_append.
    reflexivity.
Qed.

Lemma block_L_bump_t0 (w : N) (tl rTail : list Item) :
  encodeMode M4 (bump1 (Iz w :: It0 0 :: tl)) (Ic0 :: rTail) -[ tm ]->*
  encodeMode M4 (bump1 tl) (Ic1 :: Iz w :: Ic0 :: rTail).
Proof.
  destruct (N_cases1 w) as [-> | [w0 ->]].
  - apply block_L_at0_zero.
  - cbn [bump1]. rewrite N_eqb_add_pos_0, N_sub_add_cancel. apply block_L_t0_zero.
Qed.

Lemma block_L_bump_t0_c1 (w : N) (tl rTail : list Item) :
  encodeMode M4 (bump1 (Iz w :: It0 0 :: tl)) (Ic1 :: rTail) -[ tm ]->*
  encodeMode M4 (bump1 tl) (Ic1 :: Iz w :: Ic1 :: rTail).
Proof.
  destruct (N_cases1 w) as [-> | [w0 ->]].
  - apply block_L_at0_zero.
  - cbn [bump1]. rewrite N_eqb_add_pos_0, N_sub_add_cancel. apply block_L_t0_zero.
Qed.

Lemma block_L_bump_pair_c1 (w : N) (tl rTail : list Item) :
  encodeMode M4 (bump1 (Iz w :: Ia1 :: tl)) (Ic1 :: rTail) -[ tm ]->*
  encodeMode M4 (bump1 tl) (Ic0 :: Iz w :: Ic1 :: rTail).
Proof.
  destruct (N_cases1 w) as [-> | [w0 ->]].
  - apply block_L_aa1.
  - cbn [bump1]. rewrite N_eqb_add_pos_0, N_sub_add_cancel. apply block_L_a1.
Qed.

Lemma block_L_bump_t01 (w : N) (tl r : list Item) (hnz : notZHead r = true) :
  encodeMode M4 (bump1 (Iz w :: It0 1 :: tl)) r -[ tm ]->*
  encodeMode M4 (bump1 tl) (It2 0 :: Iz w :: r).
Proof.
  destruct (N_cases1 w) as [-> | [w0 ->]].
  - pose proof (block_L_at0_succ 0 tl r) as H.
    rewrite (pushZPlus_of_notZHead 0 hnz) in H. exact H.
  - cbn [bump1]. rewrite N_eqb_add_pos_0, N_sub_add_cancel.
    pose proof (block_L_t0_succ w0 0 tl r) as H.
    rewrite (pushZPlus_of_notZHead (w0 + 1) hnz) in H. exact H.
Qed.

Lemma carry1_adj_eq (b : N) (nt : SepTag) :
  b + posDw nt 1 - negDw nt 1 =
  match nt with TagC => b + 2 | Tag0 => b - 1 | _ => b end.
Proof. destruct nt; cbn; lia. Qed.

Definition Carry1Ext (t : SepTag) (r r' : list Item) : Prop :=
  (forall w L, 2 <= w ->
    encodeMode M2 (Ic1 :: Iz w :: Ia1 :: L) r -[ tm ]->*
    encodeMode M4 (bump1 L) (Ic0 :: Iz (w + posDw t 1 - negDw t 1) :: r')) /\
  (forall w L, 2 <= w ->
    encodeMode M2 (Ic1 :: Iz w :: It0 0 :: L) r -[ tm ]->*
    encodeMode M4 (bump1 L) (Ic1 :: Iz (w + posDw t 1 - negDw t 1) :: r')) /\
  (forall w L, 2 <= w ->
    encodeMode M2 (Ic1 :: Iz w :: It0 1 :: L) r -[ tm ]->*
    encodeMode M4 (bump1 L) (It2 0 :: Iz (w + posDw t 1 - negDw t 1) :: r')).

Lemma carry1Ext_sC (rest : list Item) :
  Carry1Ext TagC (Ic0 :: Ic0 :: rest) (It0 0 :: rest).
Proof.
  repeat split; intros w L Hw; rewrite carry1_adj_eq.
  - eapply evstep_trans; [apply block_M2_C0C0 |].
    eapply evstep_trans; [apply block_L_aa1 |]. cbn [pushZPlus]. evstep_close.
  - eapply evstep_trans; [apply block_M2_C0C0 |].
    eapply evstep_trans; [apply block_L_at0_zero |]. cbn [pushZPlus]. evstep_close.
  - eapply evstep_trans; [apply block_M2_C0C0 |].
    eapply evstep_trans; [apply (block_L_at0_succ 0) |]. cbn [pushZPlus]. evstep_close.
Qed.

Lemma carry1Ext_s0 (rest : list Item) :
  Carry1Ext Tag0 (Ic1 :: rest) (Ic0 :: It0 1 :: rest).
Proof.
  repeat split; intros w L Hw; rewrite carry1_adj_eq;
    destruct (N_cases2 w) as [-> | [-> | [w0 ->]]]; try lia.
  - eapply evstep_trans; [apply block_M2_C1_turn |].
    eapply evstep_trans; [apply block_L_aa1 |]. cbn [pushZPlus]. evstep_close.
  - eapply evstep_trans; [apply block_M2_C1_turn |].
    eapply evstep_trans; [apply block_L_at0_zero |]. cbn [pushZPlus]. evstep_close.
  - eapply evstep_trans; [apply block_M2_C1_turn |].
    eapply evstep_trans; [apply (block_L_at0_succ 0) |]. cbn [pushZPlus]. evstep_close.
Qed.

Lemma carry1Ext_sT {nt : SepTag} {b : N} {rest rest' : list Item}
    (hb : 2 <= b) (hr : Carry1Ext nt rest rest') :
  Carry1Ext TagT (It0 0 :: Iz b :: rest)
    (Ic1 :: Iz (b + posDw nt 1 - negDw nt 1) :: rest').
Proof.
  destruct hr as [_ [Hr0 _]].
  repeat split; intros w L Hw; rewrite (carry1_adj_eq w TagT).
  - eapply evstep_trans; [apply block_M2_T0Z |].
    eapply evstep_trans; [apply (Hr0 b _ hb) |].
    eapply evstep_trans; [apply block_L_bump_pair_c1 |]. evstep_close.
  - eapply evstep_trans; [apply block_M2_T0Z |].
    eapply evstep_trans; [apply (Hr0 b _ hb) |].
    eapply evstep_trans; [apply block_L_bump_t0_c1 |]. evstep_close.
  - eapply evstep_trans; [apply block_M2_T0Z |].
    eapply evstep_trans; [apply (Hr0 b _ hb) |].
    eapply evstep_trans; [apply block_L_bump_t01; reflexivity |]. evstep_close.
Qed.

Lemma carry1Ext_s1 {nt : SepTag} {b : N} {rest rest' : list Item}
    (hb : 2 <= b) (hr : Carry1Ext nt rest rest') :
  Carry1Ext Tag1 (Ic0 :: It0 1 :: Iz b :: rest)
    (Ic0 :: Iz 0 :: Ic0 :: Iz (b + posDw nt 1 - negDw nt 1) :: rest').
Proof.
  destruct hr as [Hra _].
  repeat split; intros w L Hw; rewrite (carry1_adj_eq w Tag1).
  - eapply evstep_trans; [apply block_M2_C0A3Z |].
    eapply evstep_trans; [apply (Hra b _ hb) |].
    cbn [bump1]. eapply evstep_trans; [apply block_L_aa1 |].
    cbn [pushZPlus]. eapply evstep_trans; [apply block_L_bump_pair |]. evstep_close.
  - eapply evstep_trans; [apply block_M2_C0A3Z |].
    eapply evstep_trans; [apply (Hra b _ hb) |].
    cbn [bump1]. eapply evstep_trans; [apply block_L_aa1 |].
    cbn [pushZPlus]. eapply evstep_trans; [apply block_L_bump_t0 |]. evstep_close.
  - eapply evstep_trans; [apply block_M2_C0A3Z |].
    eapply evstep_trans; [apply (Hra b _ hb) |].
    cbn [bump1]. eapply evstep_trans; [apply block_L_aa1 |].
    cbn [pushZPlus]. eapply evstep_trans; [apply block_L_bump_t01; reflexivity |]. evstep_close.
Qed.

Lemma carry1Ext_s2 {nt : SepTag} {b : N} {rest rest' : list Item}
    (hr : Carry1Ext nt rest rest') :
  Carry1Ext Tag2 (Ic0 :: Iz 0 :: Ic0 :: Iz b :: rest)
    (Ic1 :: Iz (b + 2 + posDw nt 1 - negDw nt 1) :: rest').
Proof.
  destruct hr as [_ [Hr0 _]].
  repeat split; intros w L Hw; rewrite (carry1_adj_eq w Tag2).
  - eapply evstep_trans; [apply block_M2_C0Z |].
    eapply evstep_trans; [apply block_M1_C0 |].
    eapply evstep_trans; [apply block_R1_a0 |].
    eapply evstep_trans; [apply (Hr0 (b + 2) _ ltac:(lia)) |].
    eapply evstep_trans; [apply block_L_bump_pair_c1 |]. evstep_close.
  - eapply evstep_trans; [apply block_M2_C0Z |].
    eapply evstep_trans; [apply block_M1_C0 |].
    eapply evstep_trans; [apply block_R1_a0 |].
    eapply evstep_trans; [apply (Hr0 (b + 2) _ ltac:(lia)) |].
    eapply evstep_trans; [apply block_L_bump_t0_c1 |]. evstep_close.
  - eapply evstep_trans; [apply block_M2_C0Z |].
    eapply evstep_trans; [apply block_M1_C0 |].
    eapply evstep_trans; [apply block_R1_a0 |].
    eapply evstep_trans; [apply (Hr0 (b + 2) _ ltac:(lia)) |].
    eapply evstep_trans; [apply block_L_bump_t01; reflexivity |]. evstep_close.
Qed.

Definition splitSep (r:list Item) : option (SepTag * list Item) :=
  match r with
  | Ic0::Ic0::s => Some (TagC,s)
  | It0 0::s => Some (TagT,s)
  | Ic1::s => Some (Tag0,s)
  | Ic0::It0 1::s => Some (Tag1,s)
  | Ic0::Iz 0::Ic0::s => Some (Tag2,s)
  | _ => None end.

Lemma splitSep_ok r t s : splitSep r=Some (t,s) -> r=emitSep t s.
Proof.
  unfold splitSep; repeat match goal with
  | |- context[match ?v with _ => _ end = Some _ -> _] =>
      destruct v; try discriminate end; inversion 1; reflexivity.
Qed.

Record Window := Win { phase:SepTag; room:N; after:N->list Item }.

Definition correct r w := after w 0=r /\ forall j,j<room w ->
  Carry1Ext (tagAfter (phase w) j) (after w j) (after w (j+1)).

Definition leaf t s want :=
  Win t (match t with TagC|Tag0=>N.min want 1 | _=>0 end)
    (fun j=>emitSep (if j=?0 then t else stepTag t) s).

Lemma leaf_ok t s want : correct (emitSep t s) (leaf t s want).
Proof.
  split; [reflexivity|]. destruct t; cbn [leaf phase room after]; intros j J;
    try lia; replace j with 0 by lia; [apply carry1Ext_sC|apply carry1Ext_s0].
Qed.

Definition putCol t b (w:Window) j :=
  let m:=outCnt t j in
  emitSep (tagAfter t j) (Iz (b+localAdd t j+posDw (phase w) m-negDw (phase w) m)::after w m).
(* The maximal input is near 3/2 times the child's capacity.
   Only use an offered prefix after checking its output fits. *)

Definition capacity t want free :=
  let k:=N.min want (free+N.div2 free+2) in
  let fits x:=outCnt t x<=?free in
  if fits k then k else if fits (k-1) then k-1 else if fits (k-2) then k-2 else 0.

Lemma capacity_ok t want free : outCnt t (capacity t want free)<=free.
Proof.
  unfold capacity; repeat match goal with |- context[if ?p then _ else _] =>
    destruct p eqn:? end; try (apply N.leb_le; assumption); rewrite outCnt_zero; lia.
Qed.

Definition liftCol t b w want :=
  Win t (capacity t want (room w)) (putCol t b w).

Lemma liftCol_ok t b w r want : 3<=b -> correct r w ->
  correct (emitSep t (Iz b::r)) (liftCol t b w want).
Proof.
  intros B [Start Run]. split; cbn [liftCol after phase room]; unfold putCol.
  - rewrite tagAfter_zero,outCnt_zero,localAdd_zero,posDw_zero,negDw_zero,Start.
    now rewrite !N.add_0_r,N.sub_0_r.
  - intros j J.
    assert (J1:outCnt t (j+1)<=room w).
    { eapply N.le_trans; [apply outCnt_mono|exact (capacity_ok t want (room w))]. lia. }
    set (m:=outCnt t j) in *.
    pose proof (outCnt_succ t j) as Oc; fold m in Oc.
    pose proof (localAdd_succ t j) as La. pose proof (tagAfter_succ t j) as Ta.
    pose proof (b_ge_two_carry t (phase w) B j) as Bg; fold m in Bg.
    destruct (tagAfter t j); cbn [stepTag] in Ta; cbn [dout] in Oc; cbn [dadd] in La;
      rewrite Oc in J1; rewrite Oc,La,Ta; rewrite ?N.add_0_r.
    + apply carry1Ext_sC.
    + rewrite negDw_succ,posDw_succ.
      replace (b+localAdd t j+(posDw (phase w) m+posDw (tagAfter (phase w) m) 1)-
        (negDw (phase w) m+negDw (tagAfter (phase w) m) 1)) with
        ((b+localAdd t j+posDw (phase w) m-negDw (phase w) m)+posDw (tagAfter (phase w) m) 1-
        negDw (tagAfter (phase w) m) 1) by lia. eapply carry1Ext_sT; [lia|].
      apply Run; lia.
    + apply carry1Ext_s0.
    + rewrite negDw_succ,posDw_succ.
      replace (b+localAdd t j+(posDw (phase w) m+posDw (tagAfter (phase w) m) 1)-
        (negDw (phase w) m+negDw (tagAfter (phase w) m) 1)) with
        ((b+localAdd t j+posDw (phase w) m-negDw (phase w) m)+posDw (tagAfter (phase w) m) 1-
        negDw (tagAfter (phase w) m) 1) by lia. eapply carry1Ext_s1; [lia|].
      apply Run; lia.
    + rewrite negDw_succ,posDw_succ.
      replace (b+(localAdd t j+2)+(posDw (phase w) m+posDw (tagAfter (phase w) m) 1)-
        (negDw (phase w) m+negDw (tagAfter (phase w) m) 1)) with
        ((b+localAdd t j+posDw (phase w) m-negDw (phase w) m)+2+posDw (tagAfter (phase w) m) 1-
        negDw (tagAfter (phase w) m) 1) by lia. eapply carry1Ext_s2,Run; lia.
Qed.

Fixpoint window fuel (r:list Item) want := match splitSep r with
  | None=>None
  | Some(t,s)=> let last:=leaf t s want in
    match fuel,s with
    | S n,Iz b::rest=>if (3<=?b) && (0<?outCnt t want) then
       match window n rest (outCnt t want) with
       | Some w=>Some (liftCol t b w want) | None=>Some last end
       else Some last
    | _,_=>Some last end end.

Lemma window_ok n : forall r want w, window n r want=Some w -> correct r w.
Proof.
  induction n as [|n IH]; intros r k w; cbn [window];
    destruct (splitSep r) as [[t s]|] eqn:H; [|discriminate| |discriminate];
    apply splitSep_ok in H; subst r.
  - inversion 1; apply leaf_ok.
  - destruct s as [|[| | |b|b|b|b] rest]; try (inversion 1; apply leaf_ok).
    destruct (_ && _)%bool eqn:E; [|inversion 1; apply leaf_ok].
    destruct (window n rest _) eqn:R; inversion 1; [|apply leaf_ok].
    apply liftCol_ok; [apply andb_true_iff in E as [B _]; now apply N.leb_le|eapply IH; exact R].
Qed.

(* At a left return there are just two ways to spend a batch: PA sends
   one carry per pair of zeros, C1 sends two carries per three units of
   prefix reserve. Everything else falls back to the ordinary macro. *)

Lemma floorBound (p n:N) : p*(n/p)<=n.
Proof. apply N.Div0.mul_div_le. Qed.

Local Close Scope sym_scope. Local Open Scope N_scope. Local Open Scope bool_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Module Prefix.
Inductive Heap := E | Node (b u v until:N) (h:Heap).
Definition T := (N*Heap)%type.
Definition empty:T := (0,E).
Definition bound h:=match h with E=>0|Node _ _ _ until _=>until end.
Definition cap (s:T):=bound (snd s)-fst s.
Definition add u v (s:T):T:=
  let '(t,h):=s in let own:=t+u/2 in
  (t,Node t u v (match h with E=>own|_=>N.min own (bound h) end) h).
Definition inc k (s:T):T:=(fst s+k,snd s).
Definition get b u v t := let d:=2*(t-b) in (u-d,v+d).
Definition pop (s:T) : option ((N*N)*T) :=match s with
  | (t,Node b u v _ h)=>Some(get b u v t,(t,h)) | _=>None end.
Fixpoint vs t h := match h with E=>[]|Node b u v _ h=>get b u v t::vs t h end.
Definition view (s:T):=vs (fst s) (snd s).
Fixpoint valid t h :=match h with
  | E=>True|Node b u v until tl=>
    b<=t /\ until<=b+u/2 /\ (tl=E \/ until<=bound tl) /\ valid t tl end.
Definition wf (s:T):=valid (fst s) (snd s).
Lemma empty_ok : wf empty /\ view empty=[].
Proof. now split. Qed.
Lemma add_ok u v s : wf s -> wf(add u v s) /\ view(add u v s)=(u,v)::view s.
Proof.
  destruct s as [t [|b a c lim h]];cbn [wf add view valid vs fst snd get bound];
    intuition try lia;now unfold get at 1;rewrite N.sub_diag,N.mul_0_r,N.sub_0_r,N.add_0_r.
Qed.
Lemma pop_ok s : match pop s with
  | Some(uv,s')=>view s=uv::view s' /\ (wf s->wf s')
  | None=>view s=[] end.
Proof. destruct s as [t [|b u v until h]];cbn [pop view wf fst snd valid vs];intuition. Qed.
Definition shift k (uv:N*N):=(fst uv-2*k,snd uv+2*k).
Lemma inc_ok k s : wf s -> wf(inc k s) /\ view(inc k s)=List.map (shift k) (view s).
Proof.
  destruct s as [t h];unfold wf,inc,view;cbn [fst snd];induction h as [|b u v m h IH];
  cbn [vs valid List.map];[easy|]. intros [Hb [Hu [Hm H]]]. destruct (IH H) as [J K].
  split;[intuition lia|]. rewrite K;f_equal. unfold get,shift;cbn [fst snd]. f_equal;lia.
Qed.
Lemma cap_ok k s : wf s -> k<=cap s -> Forall (fun x=>2*k<=fst x) (view s).
Proof.
  destruct s as [t h];unfold wf,cap,view;cbn [fst snd];induction h as [|b u v m h IH];
    cbn [valid vs bound];[constructor|]. intros [Hb [Hu [Hm H]]] K;constructor.
  - cbn [get fst]. pose proof (N.div_mod u 2 ltac:(discriminate));lia.
  - destruct Hm as [->|M];[constructor|apply IH;[exact H|lia]].
Qed.
Lemma cap_inc s k : cap (inc k s)=cap s-k.
Proof. destruct s;unfold cap,inc;cbn [fst snd];lia. Qed.
End Prefix.

Module Pairs.
Definition Digit:=(N*N)%type.
Fixpoint bits (xs:list Digit) :=match xs with
  | []=>[]|(u,v)::ys=>Iz v::Ia1::Iz u::Ia1::bits ys end.
Definition sh k (xs:list Digit):=List.map (Prefix.shift k) xs.
Definition wide k (xs:list Digit):=Forall(fun x=>2*k<=fst x) xs.
Lemma sh0 xs : sh 0 xs=xs.
Proof. induction xs as [|[u v] xs IH];[reflexivity|]. change ((u-0,v+0)::sh 0 xs=(u,v)::xs);now rewrite N.sub_0_r,N.add_0_r,IH. Qed.
Lemma shadd k j xs : sh j (sh k xs)=sh (k+j) xs.
Proof.
  induction xs as [|[u v] xs IH];[reflexivity|]. unfold sh in *;cbn [List.map].
  rewrite IH;f_equal;unfold Prefix.shift;cbn [fst snd];f_equal;lia.
Qed.
Lemma narrow k j xs : wide(k+j) xs -> wide j (sh k xs).
Proof.
  induction 1;[constructor|]. constructor;[unfold Prefix.shift;cbn [fst];lia|assumption].
Qed.
Tactic Notation "hop" uconstr(law) := eapply evstep_trans;[apply law|].
Lemma roundtrip xs b r : wide 1 xs ->
  encodeMode M4 (bump1(bits xs)) (Ic0::Iz b::Ic0::r) -[tm]->*
  encodeMode M6 (Ic0::Iz b::Ic0::bits(sh 1 xs)) (Ia1::r).
Proof.
  revert b r;induction xs as [|[u v] xs IH];intros b r W;[apply block_L_bounce|].
  inversion W as [|? ? U T];subst;cbn [fst] in U.
  cbn [bits sh List.map Prefix.shift fst snd];hop block_L_bump_pair;hop block_L_bump_pair.
  hop (IH _ _ T). replace u with (u-2+2) at 1 by lia.
  hop block_R1;hop block_M2_C0Z;hop block_M1_C0;evstep_close.
Qed.
Lemma jump u v xs r : 2<=u -> wide 1 xs -> notZHead r=true ->
  encodeMode M4 (Ia1::bits((u,v)::xs)) r -[tm]->*
  encodeMode M2 (Ic1::Iz(v+3)::Ia1::Iz(u-2)::Ia1::bits(sh 1 xs)) r.
Proof.
  intros U T R;cbn [bits]. hop block_L_a1;rewrite (pushZPlus_of_notZHead (v+1) R).
  hop block_L_bump_pair;hop (roundtrip _ _ _ T).
  replace u with (u-2+2) at 1 by lia;hop block_R1;evstep_close.
Qed.
Lemma paired u v xs a b nt r t : wide 1 ((u,v)::xs) -> Carry1Ext nt r t ->
  encodeMode M4 (Ia1::bits((u,v)::xs)) (Ic0::Iz(a+2)::Ic0::Iz b::r) -[tm]->*
  encodeMode M4 (Ia1::bits(sh 1 ((u,v)::xs))) (Ic0::Iz a::Ic0::Iz(b+2+posDw nt 1-negDw nt 1)::t).
Proof.
  intros W [G _]. inversion W as [|? ? U T];subst;cbn [fst] in U.
  hop (jump _ _ _ (Ic0::_) U T eq_refl);hop block_M2_C0Z;hop block_M1_C0;hop block_R1;
    hop (G (b+2) _ ltac:(lia));hop block_L_bump_pair.
  cbn [bits sh List.map Prefix.shift fst snd bump1].
  destruct (N.eqb_spec (v+3) 0);[lia|];evstep_close.
Qed.
Lemma widemono a b xs : a<=b -> wide b xs -> wide a xs.
Proof. intros L H;induction H;constructor;[lia|assumption]. Qed.
Lemma triple u v xs b t1 t2 r r1 r2 :
  6<=u -> wide 3 xs -> 2<=b -> 2<=b+posDw t1 1-negDw t1 1 ->
  Carry1Ext t1 r r1 -> Carry1Ext t2 r1 r2 ->
  encodeMode M4 (Ia1::bits((u,v)::xs)) (Ic1::Iz b::r) -[tm]->*
  encodeMode M4 (Ia1::bits((u-6,v+5)::sh 3 xs))
    (Ic1::Iz(b+posDw t1 1-negDw t1 1+2+posDw t2 1-negDw t2 1)::r2).
Proof.
  intros U W B J [H1 _] [_ [H2 _]];cbn [bits].
  assert (W0:wide 1 xs) by (eapply widemono;[|exact W];lia).
  assert (W1:wide 1(sh 1 xs)) by (apply narrow;eapply widemono;[|exact W];lia).
  assert (W2:wide 1(sh 2 xs)) by (apply narrow;exact W).
  hop block_L_a1;cbn [pushZPlus];hop block_L_bump_pair;hop (roundtrip _ _ _ W0).
  replace u with ((u-2)+2) at 1 by lia. hop block_R1;hop block_M2_C1_turn.
  hop block_L_aa1;cbn [pushZPlus];hop block_L_bump_pair;hop (roundtrip _ _ _ W1).
  rewrite shadd. change (1+1) with 2.
  replace (u-2) with ((u-4)+2) at 1 by lia. hop block_R1.
  replace (v+1+0+1+2) with (v+4) by lia. hop block_M2_C0A3Z;hop (H1 b _ B).
  cbn [bump1];hop block_L_aa1;cbn [pushZPlus];hop block_L_bump_pair;hop block_L_bump_pair.
  hop (roundtrip _ _ _ W2);rewrite shadd;change (2+1) with 3.
  replace (u-4) with ((u-6)+2) at 1 by lia. hop block_R1;hop block_M2_C0Z;
  hop block_M1_C0;hop block_R1_a0;hop (H2 (b+posDw t1 1-negDw t1 1+2) _ ltac:(lia)).
  cbn [bump1];destruct (N.eqb_spec (v+4+2) 0);[lia|];evstep_close.
Qed.
Lemma upto (f:N->Q*tape) k : (forall j,j<k->f j -[tm]->* f(j+1)) -> f 0 -[tm]->* f k.
Proof.
  induction k using N.peano_ind;intros H;[apply evstep_refl|].
  replace (N.succ k) with (k+1) by lia;eapply evstep_trans;[apply IHk;intros;apply H;lia|apply H;lia].
Qed.
Definition height b t k n := b+2*k+posDw t n-negDw t n.
Definition scene xs r:=encodeMode M4 (Ia1::bits xs) r.
Definition pairAt xs a b t f j := scene (sh j xs)
  (Ic0::Iz(a-2*j)::Ic0::Iz(height b t j j)::f j).
Lemma pairAt0 xs a b t f : pairAt xs a b t f 0=scene xs (Ic0::Iz a::Ic0::Iz b::f 0).
Proof. unfold pairAt,height;rewrite sh0,posDw_zero,negDw_zero;f_equal;repeat f_equal;lia. Qed.
Lemma pairMany xs a b t f k : xs<>[] -> wide k xs -> 2*k<=a -> 3<=b ->
  (forall j,j<k->Carry1Ext(tagAfter t j)(f j)(f(j+1))) ->
  scene xs (Ic0::Iz a::Ic0::Iz b::f 0) -[tm]->* pairAt xs a b t f k.
Proof.
  intros U W A B C;rewrite <-(pairAt0 xs a b t f);apply upto;intros j J.
  assert (D:wide 1(sh j xs)) by (apply narrow;eapply widemono;[|exact W];lia).
  assert (G:sh j xs<>[]) by (destruct xs as [|[x y] ys];[contradiction|discriminate]).
  unfold pairAt,scene;rewrite <-shadd. destruct (sh j xs) as [|[u v] tail];[contradiction|].
  replace (a-2*j) with ((a-2*(j+1))+2) by lia.
  pose proof (posDw_succ t j);pose proof (negDw_succ t j);pose proof (negDw_le_lin t j).
  replace (height b t (j+1) (j+1)) with (height b t j j+2+posDw(tagAfter t j)1-negDw(tagAfter t j)1)
    by (unfold height;lia).
  apply paired;[exact D|apply C,J].
Qed.
Definition tripleAt u v xs b t f j := scene ((u-6*j,v+5*j)::sh (3*j) xs)
  (Ic1::Iz(height b t j (2*j))::f(2*j)).
Lemma tripleAt0 u v xs b t f : tripleAt u v xs b t f 0=scene ((u,v)::xs)(Ic1::Iz b::f 0).
Proof. unfold tripleAt,height;change (3*0) with 0;change(2*0)with 0;rewrite sh0,posDw_zero,negDw_zero;f_equal;repeat f_equal;lia. Qed.
Lemma tripleMany u v xs b t f k : 6*k<=u -> wide(3*k)xs -> 3<=b ->
  (forall j,j<2*k->Carry1Ext(tagAfter t j)(f j)(f(j+1))) ->
  scene ((u,v)::xs)(Ic1::Iz b::f 0) -[tm]->* tripleAt u v xs b t f k.
Proof.
  intros U W B C;rewrite <-(tripleAt0 u v xs b t f);apply upto;intros j J.
  pose proof (negDw_le_lin t (2*j));pose proof (negDw_le_lin (tagAfter t (2*j)) 1).
  pose proof (posDw_succ t (2*j));pose proof (posDw_succ t (2*j+1)).
  pose proof (negDw_succ t (2*j));pose proof (negDw_succ t (2*j+1)).
  unfold tripleAt,scene;replace (3*(j+1)) with (3*j+3) by lia;rewrite <-shadd.
  replace (u-6*(j+1)) with (u-6*j-6) by lia;replace (v+5*(j+1)) with (v+5*j+5) by lia.
  replace (2*(j+1)) with (2*j+1+1) by lia.
  replace (height b t (j+1) (2*j+1+1)) with
    (height b t j (2*j)+posDw(tagAfter t(2*j))1-negDw(tagAfter t(2*j))1+2+
      posDw(tagAfter t(2*j+1))1-negDw(tagAfter t(2*j+1))1) by (unfold height;lia).
  eapply (triple _ _ _ _ _ _ _ (f(2*j+1)));try apply C;try (unfold height;lia).
  apply narrow;eapply widemono;[|exact W];lia.
Qed.
End Pairs.

Import Pairs.
Module Front.
Inductive S := Stop | Run (m:Mode) (l r:list Item) (p:Prefix.T).
Definition real m l r p := encodeMode m (l++bits(Prefix.view p)) r.
Definition reach c s := match s with Stop=>halts tm c
 | Run m l r p=>Prefix.wf p /\ c -[tm]->* real m l r p end.
Lemma lift c s q : c -[tm]->* q -> reach q s -> reach c s.
Proof.
  destruct s;cbn [reach];[intros T H;eapply halts_evstep;eassumption|].
  intros T [W H];split;[exact W|eapply evstep_trans;eassumption].
Qed.
Definition raw m l r p := match stepRle1 m l r with
  |None=>Stop|Some(m,x,y)=>Run m x y p end.
Lemma raw_ok m l r p : Prefix.wf p -> (exists a b c t,l=a::b::c::t) \/ Prefix.view p=[] ->
    reach (real m l r p) (raw m l r p).
Proof.
  intros W [ [a [b [c [t ->]]]] | E].
  - pose proof (stepRle1_sound m (a::b::c::(t++bits(Prefix.view p))) r) as H.
    rewrite stepRle1_cons3_append in H. unfold raw.
    destruct (stepRle1 _ _ _) as [[[j x] y]|];cbn [reach map_l_sfx ValidModeStep] in *;auto.
  - pose proof (stepRle1_sound m l r) as H. unfold raw.
    destruct (stepRle1 _ _ _) as [[[j x] y]|];cbn [reach ValidModeStep] in *;
      unfold real;rewrite E;cbn [bits];rewrite !List.app_nil_r;auto.
Qed.
Fixpoint splice (l:list Item) u v := match l with
 | []=>[Iz v;Ia1;Iz u;Ia1]
 | [Iz k]=>[Iz(k+v+1);Ia1;Iz u;Ia1]
 | a::xs=>a::splice xs u v end.
Lemma splice_ok l u v s : encStack (splice l u v++s)=encStack(l++Iz v::Ia1::Iz u::Ia1::s).
Proof.
  induction l as [|a l IH];[reflexivity|]. destruct a;try (cbn [splice app encStack];now rewrite IH).
  destruct l as [|x t];[cbn [splice app encStack];symmetry;apply encItem_z_merge|].
  change (encItem (Iz n) (encStack (splice (x::t) u v++s))=encItem (Iz n) (encStack ((x::t)++Iz v::Ia1::Iz u::Ia1::s)));now rewrite IH.
Qed.
Lemma splice_long l u v : exists a b c t,splice l u v=a::b::c::t.
Proof.
  induction l as [|a l IH];[repeat eexists|]. destruct a;destruct l;try (repeat eexists;fail).
  all:destruct IH as [? [? [? [? H]]]];cbn [splice] in *;rewrite H;repeat eexists.
Qed.
Lemma sameMode m l l' r : encStack l=encStack l' -> encodeMode m l r=encodeMode m l' r.
Proof. destruct m;cbn [encodeMode];now intros ->. Qed.
Definition refill m l r p :=match l with _::_::_::_=>raw m l r p|_=>
 match Prefix.pop p with None=>raw m l r p|Some((u,v),q)=>raw m (splice l u v) r q end end.
Lemma refill_ok m l r p : Prefix.wf p -> reach (real m l r p) (refill m l r p).
Proof.
  intro W;unfold refill. destruct l as [|a [|b [|c t]]];
    [ | | | apply raw_ok;[exact W|left;repeat eexists]].
  all:pose proof (Prefix.pop_ok p) as P;destruct (Prefix.pop p) as [[[u v] q]|];
    [destruct P as [E H];specialize (H W)|apply raw_ok;auto].
  all:match goal with |- reach (real ?m ?l ?r ?p) (raw _ ?l' _ ?q)=>
    replace (real m l r p) with (real m l' r q);
    [apply raw_ok;[assumption|left;apply splice_long]|
     unfold real;apply sameMode;rewrite E;cbn [bits];apply splice_ok] end.
Qed.
Definition plan b rate lim r := if (3<=?b)&&(0<?lim) then
  match window 128 r (rate*lim) with Some w=>let k:=N.min lim (room w/rate) in
    if 0<?k then Some(k,w) else None|_=>None end else None.
Lemma plan_ok b rate lim r k w : plan b rate lim r=Some(k,w) ->
  3<=b /\ 0<k /\ k<=lim /\ rate*k<=room w /\ correct r w.
Proof.
  unfold plan;destruct (_&&_)%bool eqn:B;[|discriminate];apply andb_true_iff in B as [B _];apply N.leb_le in B.
  destruct (window _ _ _) as [x|] eqn:H;[|discriminate].
  destruct (N.ltb_spec 0 (N.min lim (room x/rate)));[|discriminate].
  intros [= <- <-];do 3 (split;[lia|]);split.
  - eapply N.le_trans;[apply N.mul_le_mono_l,N.le_min_r|apply floorBound].
  - exact (window_ok _ _ _ _ H).
Qed.
Definition highPair p a b r :=match plan b 1 (N.min (Prefix.cap p)(a/2)) r with
  | Some(k,w)=>Some (Run M4 [Ia1] (Ic0::Iz(a-2*k)::Ic0::Iz(height b (phase w) k k)::after w k)
                       (Prefix.inc k p))|_=>None end.
Definition highTriple p u v q b r :=match plan b 2 (Prefix.cap p/3) r with
  | Some(k,w)=>Some (Run M4 [Ia1] (Ic1::Iz(height b (phase w) k (2*k))::after w (2*k))
                      (Prefix.add (u-6*k)(v+5*k)(Prefix.inc (3*k) q)))|_=>None end.
Lemma highPair_ok p a b r s : Prefix.wf p -> Prefix.view p<>[] -> highPair p a b r=Some s ->
  reach (real M4 [Ia1] (Ic0::Iz a::Ic0::Iz b::r) p) s.
Proof.
  intros W N;unfold highPair;destruct (plan _ _ _ _) as [[k w]|] eqn:H;[|discriminate].
  intros [= <-];destruct (plan_ok _ _ _ _ _ _ H) as [B [_ [K [T [E Run]]]]].
  destruct (Prefix.inc_ok k p W) as [J F];split;[exact J|]. unfold real;rewrite F.
  rewrite <-E at 1;apply pairMany;[exact N|apply Prefix.cap_ok;[exact W|lia]| |exact B|].
  - pose proof (floorBound 2 a);lia.
  - intros;apply Run;lia.
Qed.
Lemma highTriple_ok p u v q b r s : Prefix.wf p -> Prefix.pop p=Some((u,v),q) ->
  highTriple p u v q b r=Some s -> reach (real M4 [Ia1] (Ic1::Iz b::r) p) s.
Proof.
  intros W P;unfold highTriple;destruct (plan _ _ _ _) as [[k w]|] eqn:H;[|discriminate].
  intros [= <-];destruct (plan_ok _ _ _ _ _ _ H) as [B [_ [K [T [E Run]]]]].
  pose proof (Prefix.pop_ok p) as A;rewrite P in A;destruct A as [V A].
  destruct (Prefix.inc_ok (3*k) q (A W)) as [J F].
  destruct (Prefix.add_ok (u-6*k)(v+5*k) _ J) as [J' F'];split;[exact J'|].
  pose proof (floorBound 3 (Prefix.cap p)).
  pose proof (Prefix.cap_ok (3*k) p W ltac:(lia)) as D. rewrite V in D.
  pose proof (Forall_inv D) as U;pose proof (Forall_inv_tail D) as Q.
  change (scene (Prefix.view p)(Ic1::Iz b::r) -[tm]->* scene
    (Prefix.view(Prefix.add (u-6*k)(v+5*k)(Prefix.inc (3*k) q)))
    (Ic1::Iz(height b (phase w) k (2*k))::after w (2*k))).
  rewrite V,F',F. rewrite <-E at 1. apply tripleMany;[cbn [fst] in U;lia|exact Q|exact B|].
  intros;apply Run;lia.
Qed.
Definition high p r :=match Prefix.pop p,r with
  | Some _,Ic0::Iz a::Ic0::Iz b::t=>highPair p a b t
  | Some((u,v),q),Ic1::Iz b::t=>highTriple p u v q b t
  | _,_=>None end.
Lemma high_ok p r s : Prefix.wf p -> high p r=Some s -> reach (real M4 [Ia1] r p) s.
Proof.
  intros W;unfold high;destruct (Prefix.pop p) as [[[u v] q]|] eqn:H;[|discriminate].
  pose proof (Prefix.pop_ok p) as P;rewrite H in P;destruct P as [V _].
  repeat match goal with |- context[match ?x with _=>_ end=Some _ -> _]=>destruct x;try discriminate end;
  [apply highPair_ok;[exact W|rewrite V;discriminate]|apply (highTriple_ok _ _ _ _ _ _ _ W H)].
Qed.
End Front.

Import Front.
Module LocalDigits.
Definition stash (l:list Item) p :=match l with
  | [Iz v;Ia1;Iz u;Ia1] =>([], Prefix.add u v p)|_ =>(l,p) end.
Lemma stash_ok l p x q : Prefix.wf p -> stash l p=(x,q) ->
  Prefix.wf q /\ x++bits(Prefix.view q)=l++bits(Prefix.view p).
Proof.
  intro W;unfold stash;repeat match goal with |- context[match ?x with _=>_ end=(_,_) -> _]=>
    destruct x;try solve [intros [= <- <-];auto] end.
  intros [= <- <-];destruct (Prefix.add_ok n0 n p W) as [V H];split;[exact V|now rewrite H].
Qed.
Definition edge a l:=if a=?0 then It0 0::l else if a=?1 then Ia1::Ia1::l else Ia1::Iz(a-2)::Ia1::l.
Definition right a l r p:=match r with
  | Iz b::t=>Run M2 (Ic1::Iz(b+2)::edge a l) t p
  | _=>Run M6 (Ic0::Iz a::Ic0::l)(Ia1::r)p end.
Lemma right_ok a l r p : Prefix.wf p -> reach (real M6 (Ic0::Iz a::Ic0::l) (Ia1::r) p) (right a l r p).
Proof.
  intro W. destruct r as [|[] t];try (split;[exact W|apply evstep_refl]).
  split;[exact W|]. unfold real,edge;cbn [app].
  destruct (N.eqb_spec a 0) as [->|H];[apply block_R1_a0|].
  destruct (N.eqb_spec a 1) as [->|J];[apply block_R1_a1|].
  replace a with ((a-2)+2) at 1 by lia;apply block_R1.
Qed.
Definition startR a l r p:=let '(x,q):=stash l p in right a x r q.
Lemma startR_ok a l r p : Prefix.wf p ->
  reach (real M2 (Ic1::l)(Ic0::Iz a::Ic0::r) p) (startR a l r p).
Proof.
  intro W;unfold startR;destruct (stash l p) as [x q] eqn:S.
  destruct (stash_ok _ _ _ _ W S) as [V H]. eapply lift;[unfold real;cbn [app];hop block_M2_C0Z;apply block_M1_C0|].
  pose proof (right_ok a x r q V) as R. unfold real in R;cbn [app] in R;now rewrite H in R.
Qed.
Definition post l r p:=match l,Prefix.pop p with
  | [],Some((u,v),q)=>if v=?0 then Run M4 [Ia1;Ia1;Iz u;Ia1] r q
                        else Run M4 [Ia1] r (Prefix.add u (v-1) q)
  | [Ic0],Some((u,v),q)=>Run M4 [] r (Prefix.add u (v+2) q)
  | _,_=>Run M4 (bump1 l) r p end.
Lemma post_ok l r p : Prefix.wf p ->
  reach (encodeMode M4 (bump1(l++bits(Prefix.view p))) r) (post l r p).
Proof.
  intro W;pose proof (Prefix.pop_ok p) as P.
  unfold post;destruct (Prefix.pop p) as [[[u v] q]|] eqn:J.
  - destruct P as [V Q];specialize (Q W).
    destruct l as [|a l].
    + destruct (N.eqb_spec v 0) as [->|B];[split;[exact Q|rewrite V;apply evstep_refl]|].
      destruct (Prefix.add_ok u (v-1) q Q) as [A G]. split;[exact A|].
      unfold real;rewrite V,G;cbn [app bits bump1];destruct (N.eqb_spec v 0);[lia|apply evstep_refl].
    + destruct a.
      all:try solve [split;[exact W|unfold real;cbn [bump1 app];apply evstep_refl]].
      all:try solve [split;[exact W|unfold real;cbn [bump1 app];destruct (_=?_);apply evstep_refl]].
      destruct l as [|x t].
      * destruct (Prefix.add_ok u (v+2) q Q) as [A G];split;[exact A|].
        unfold real;rewrite V,G;cbn [bump1 bits app pushZPlus];evstep_close.
      * split;[exact W|]. unfold real;cbn [app bump1];rewrite <-pushZPlus_cons_eq;apply evstep_refl.
  - destruct l as [|a t];[split;[exact W|unfold real;rewrite P;apply evstep_refl]|].
    destruct a;try destruct t. all:split;[exact W|unfold real;rewrite P;cbn [bits];rewrite !List.app_nil_r;apply evstep_refl].
Qed.
Definition tmark d:=if d=?0 then Ic1 else It2(d-1).
Definition nose p r :=match Prefix.pop p with
 | Some((u,v),q)=>if (1<=?Prefix.cap p)&&notZHead r then
    Some(Run M2 [Ic1;Iz(v+3);Ia1;Iz(u-2);Ia1] r (Prefix.inc 1 q)) else None
 | _=>None end.
Lemma nose_ok p r s : Prefix.wf p -> nose p r=Some s -> reach(real M4 [Ia1] r p)s.
Proof.
  intros W;unfold nose. pose proof (Prefix.pop_ok p) as P.
  destruct (Prefix.pop p) as [[[u v] q]|] eqn:O;[|discriminate]. destruct P as [V Q].
  destruct (_&&_) eqn:D;[|discriminate]. apply andb_true_iff in D as [C D];apply N.leb_le in C.
  intros [= <-];pose proof (Prefix.cap_ok 1 p W C) as F;rewrite V in F.
  destruct (Prefix.inc_ok 1 q (Q W)) as [A H]. split;[exact A|].
  change (scene (Prefix.view p) r -[tm]->*
    encodeMode M2 ([Ic1;Iz(v+3);Ia1;Iz(u-2);Ia1]++bits(Prefix.view(Prefix.inc 1 q))) r).
  rewrite H,V;apply jump;[exact (Forall_inv F)|exact (Forall_inv_tail F)|exact D].
Qed.
Definition left0 z r p:=if z=?0 then match Prefix.pop p,r with
  | None,Ic0::Iz a::Ic0::t=>Some(right a [] t p)|_,_=>None end else None.
Lemma left0_ok z r p s : Prefix.wf p ->left0 z r p=Some s ->reach(real M4 [Iz z] r p)s.
Proof.
  intros W;unfold left0;destruct (N.eqb_spec z 0) as [->|];[|discriminate].
  pose proof (Prefix.pop_ok p) as V;destruct (Prefix.pop p);[discriminate|].
  repeat match goal with |- context[match ?x with _=>_ end=Some _ -> _]=>destruct x;try discriminate end.
  intros [= <-];eapply lift;[|apply right_ok,W];unfold real;rewrite V;apply block_L_bounce.
Qed.
Definition left4 l r p :=match l with
 | [Ia1]=>nose p r | [Iz z]=>left0 z r p
 | Ia1::Iz x::Ia1::t=>Some(post t (Ic0::pushZPlus(x+1)r) p)
 | Ia1::Iz x::It0 d::t=>Some(post t (tmark d::pushZPlus(x+1)r) p)
 | Ia1::Ia1::t=>Some(post t (Ic0::pushZPlus 0 r) p)
 | Ia1::It0 d::t=>Some(post t (tmark d::pushZPlus 0 r) p)
 | _=>None end.
Lemma turn0 d r l : encodeMode M4(Ia1::It0 d::l) r -[tm]->*
  encodeMode M4 (bump1 l)(tmark d::pushZPlus 0 r).
Proof.
  unfold tmark;destruct (N.eqb_spec d 0) as [->|B];[apply block_L_at0_zero|].
  replace d with (d-1+1) at 1 by lia;apply block_L_at0_succ.
Qed.
Lemma turnZ x d r l : encodeMode M4(Ia1::Iz x::It0 d::l) r -[tm]->*
  encodeMode M4 (bump1 l)(tmark d::pushZPlus(x+1) r).
Proof.
  unfold tmark;destruct (N.eqb_spec d 0) as [->|B];[apply block_L_t0_zero|].
  replace d with (d-1+1) at 1 by lia;apply block_L_t0_succ.
Qed.
Lemma left4_ok l r p s : Prefix.wf p -> left4 l r p=Some s ->reach(real M4 l r p)s.
Proof.
  intro W;unfold left4;repeat match goal with
  | |- context[match ?x with _=>_ end=Some _ -> _]=>destruct x;try discriminate end;
  try solve [apply nose_ok,W|apply left0_ok,W].
  all:intros [= <-];eapply lift;[unfold real;cbn [app];first [apply block_L_a1|apply block_L_aa1|apply turn0|apply turnZ]|apply post_ok,W].
Qed.
Definition low m l r p :=match m,l,r with
  | M2,Ic1::t,Ic0::Iz a::Ic0::s=>Some(startR a t s p)
  | M4,_,_=>left4 l r p | _,_,_=>None end.
Lemma low_ok m l r p s : Prefix.wf p -> low m l r p=Some s ->reach(real m l r p)s.
Proof.
  intros W;destruct m;cbn [low];try discriminate;try solve [apply left4_ok,W].
  repeat match goal with |- context[match ?x with _=>_ end=Some _ -> _]=>destruct x;try discriminate end.
  intros [= <-];apply startR_ok,W.
Qed.
Definition regular m l r p:=match low m l r p with Some s=>s|None=>refill m l r p end.
Definition event m l r p:=match m,l with M4,[Ia1]=>
  match high p r with Some s=>s|None=>regular m l r p end |_,_=>regular m l r p end.
Lemma event_ok m l r p : Prefix.wf p ->reach(real m l r p)(event m l r p).
Proof.
  intros W;assert (K:forall m l,reach(real m l r p)(regular m l r p)).
  { intros j x;unfold regular;destruct (low j x r p) eqn:E;[eapply low_ok;eassumption|apply refill_ok,W]. }
  unfold event;destruct m;try apply K. destruct l as [|[] [|x t]];try apply K.
  destruct (high p r) eqn:H;[eapply high_ok;eassumption|apply K].
Qed.
Definition more s:=match s with Stop=>inr tt| Run m l r p=>
  match event m l r p with Stop=>inr tt| s'=>inl s' end end.
Definition initial:=Run M4 [Iz 0] [] Prefix.empty.
Definition accepts n:= match Eqb.N_iter_until more (inl initial) n with inr _=>true|_=>false end.
Lemma accepts_ok n : accepts n=true -> halts tm c0.
Proof.
  pose proof (@Eqb.N_iter_until_spec S unit more (inl initial) n (reach c0)(fun _=>halts tm c0)) as I.
  assert (Start:reach c0 initial) by (split;[apply Prefix.empty_ok|apply step_init0]).
  assert (H:forall x,reach c0 x->match more x with inl y=>reach c0 y|inr _=>halts tm c0 end).
  { intros [|m l r p] G;[exact G|]. destruct G as [W G].
    pose proof (lift _ _ _ G (event_ok _ _ _ _ W)) as R. cbn [more];destruct (event m l r p);exact R. }
  specialize (I H Start);unfold accepts;destruct (Eqb.N_iter_until _ _ _);[discriminate|auto].
Qed.
End LocalDigits.

Theorem halt : halts tm c0.
Proof. apply (LocalDigits.accepts_ok 1200000000). native_check_eq. Qed.
End TM144.
