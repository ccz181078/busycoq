(* 1RB0LA_0LC0RD_0RE1LA_0RC1LB_1LE0LF_1RD--- halts. *)

From Coq Require Import Bool List PeanoNat NArith PArith Lia Streams String.
From BusyCoq Require Import Individual62.
Import ListNotations.

Set Default Goal Selector "!".

Module Internal.

Local Open Scope bool_scope.
Local Open Scope N_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Inductive Rem3 : Type := Rm0 | Rm1 | Rm2.

Definition q4_0 (q : N) : N :=
  match q with N0 => N0 | Npos p => Npos (xO (xO p)) end.
Definition q4_1 (q : N) : N :=
  match q with N0 => 1 | Npos p => Npos (xI (xO p)) end.
Definition q4_2 (q : N) : N :=
  match q with N0 => 2 | Npos p => Npos (xO (xI p)) end.
Definition q4_3 (q : N) : N :=
  match q with N0 => 3 | Npos p => Npos (xI (xI p)) end.

Fixpoint divmod3_pos (p : positive) : N * Rem3 :=
  match p with
  | xH => (0, Rm1)
  | xO xH => (0, Rm2)
  | xI xH => (1, Rm0)
  | xO (xO p') =>
    match divmod3_pos p' with
    | (q, Rm0) => (q4_0 q, Rm0)
    | (q, Rm1) => (q4_1 q, Rm1)
    | (q, Rm2) => (q4_2 q, Rm2)
    end
  | xI (xO p') =>
    match divmod3_pos p' with
    | (q, Rm0) => (q4_0 q, Rm1)
    | (q, Rm1) => (q4_1 q, Rm2)
    | (q, Rm2) => (q4_3 q, Rm0)
    end
  | xO (xI p') =>
    match divmod3_pos p' with
    | (q, Rm0) => (q4_0 q, Rm2)
    | (q, Rm1) => (q4_2 q, Rm0)
    | (q, Rm2) => (q4_3 q, Rm1)
    end
  | xI (xI p') =>
    match divmod3_pos p' with
    | (q, Rm0) => (q4_1 q, Rm0)
    | (q, Rm1) => (q4_2 q, Rm1)
    | (q, Rm2) => (q4_3 q, Rm2)
    end
  end.

Definition divmod3 (n : N) : N * Rem3 :=
  match n with
  | N0 => (0, Rm0)
  | Npos p => divmod3_pos p
  end.

Definition div3 (n : N) : N := fst (divmod3 n).

Definition rem3_N (r : Rem3) : N :=
  match r with Rm0 => 0 | Rm1 => 1 | Rm2 => 2 end.

Definition mul3 (n : N) : N := N.double n + n.
Definition mul5 (n : N) : N := N.double (N.double n) + n.
Definition mul6 (n : N) : N := N.double (N.double n + n).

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

Inductive PrefEntry : Type :=
| PE (u v ds mr : N).

Inductive Pref : Type :=
| mkPref (entries : list PrefEntry) (rem : N).

Definition pf_entries (pf : Pref) : list PrefEntry :=
  match pf with mkPref es _ => es end.

Definition pf_rem (pf : Pref) : N :=
  match pf with mkPref _ r => r end.

Definition emptyPref : Pref := mkPref [] 0.

Definition pushPref (u v : N) (pf : Pref) : Pref :=
  let r := N.div2 u in
  match pf with
  | mkPref [] _ => mkPref [PE u v 0 r] r
  | mkPref es rem =>
    let mr := N.min r rem in
    mkPref (PE u v 0 mr :: es) mr
  end.

Definition popPrefHead (ds : N) (ps : list PrefEntry) : Pref :=
  match ps with
  | [] => emptyPref
  | PE u2 v2 ds2 mr2 :: ps2 =>
    let d2 := N.double ds in
    let mr' := mr2 - ds in
    mkPref (PE (u2 - d2) (v2 + d2) (ds + ds2) mr' :: ps2) mr'
  end.

Definition shiftPref (pf : Pref) : Pref :=
  match pf with
  | mkPref (PE u v ds mr :: ps) _ =>
    let mr' := mr - 1 in
    mkPref (PE (u - 2) (v + 2) (ds + 1) mr' :: ps) mr'
  | _ => emptyPref
  end.

Definition shiftBumpV1 (pf : Pref) : Pref :=
  match pf with
  | mkPref (PE u v ds mr :: ps) rem =>
    mkPref (PE (u - 2) (v + 3) (ds + 1) (mr - 1) :: ps) (rem - 1)
  | _ => pf
  end.

Definition decV1Pref (pf : Pref) : Pref :=
  match pf with
  | mkPref (PE u v ds mr :: ps) rem =>
    mkPref (PE u (v - 1) ds mr :: ps) rem
  | _ => emptyPref
  end.

Definition bumpV2Pref (pf : Pref) : Pref :=
  match pf with
  | mkPref (PE u v ds mr :: ps) rem =>
    mkPref (PE u (v + 2) ds mr :: ps) rem
  | _ => emptyPref
  end.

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

Inductive BState : Type :=
| BInit0
| BSt (m : Mode) (l r : list Item) (pf : Pref)
| BHalt.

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

Definition appendPair0 (vTop uTop : N) : list Item := [Iz vTop; Ia1; Iz uTop; Ia1].

Definition appendPair1 (a : Item) (vTop uTop : N) : list Item :=
  match a with
  | Iz k => [Iz (k + vTop + 1); Ia1; Iz uTop; Ia1]
  | _ => [a; Iz vTop; Ia1; Iz uTop; Ia1]
  end.

Definition appendPair2 (a b : Item) (vTop uTop : N) : list Item :=
  match b with
  | Iz k => [a; Iz (k + vTop + 1); Ia1; Iz uTop; Ia1]
  | _ => [a; b; Iz vTop; Ia1; Iz uTop; Ia1]
  end.

Definition stepFallback (m : Mode) (l r : list Item) (pf : Pref) : BState :=
  match l, pf with
  | [], mkPref (PE uTop vTop dsTop _ :: ps) _ =>
    match stepRle1 m (appendPair0 vTop uTop) r with
    | None => BHalt
    | Some (md, l1, r1) => BSt md l1 r1 (popPrefHead dsTop ps)
    end
  | [a], mkPref (PE uTop vTop dsTop _ :: ps) _ =>
    match stepRle1 m (appendPair1 a vTop uTop) r with
    | None => BHalt
    | Some (md, l1, r1) => BSt md l1 r1 (popPrefHead dsTop ps)
    end
  | [a; b], mkPref (PE uTop vTop dsTop _ :: ps) _ =>
    match stepRle1 m (appendPair2 a b vTop uTop) r with
    | None => BHalt
    | Some (md, l1, r1) => BSt md l1 r1 (popPrefHead dsTop ps)
    end
  | _, _ =>
    match stepRle1 m l r with
    | None => BHalt
    | Some (md, l1, r1) => BSt md l1 r1 pf
    end
  end.

Definition pushOrKeepRest (lAfterC1 : list Item) (pf : Pref) : list Item * Pref :=
  match lAfterC1 with
  | [Iz v; Ia1; Iz a0; Ia1] => ([], pushPref a0 v pf)
  | _ => (lAfterC1, pf)
  end.

Definition pushOrKeepM1 (ap0 : N) (lAfterC1 : list Item) (pf : Pref) : list Item * Pref :=
  match lAfterC1 with
  | [Iz v; Ia1; Iz a0; Ia1] => ([Ic0; Iz ap0; Ic0], pushPref a0 v pf)
  | _ => (Ic0 :: Iz ap0 :: Ic0 :: lAfterC1, pf)
  end.

Definition notZHead (l : list Item) : bool :=
  match l with Iz _ :: _ => false | _ => true end.

Definition notZHeadPref (la : list Item) (pf : Pref) : bool :=
  match la with
  | [] => match pf with mkPref [] _ => true | _ => false end
  | Iz _ :: _ => false
  | _ => true
  end.

Definition stepLeftPost (lRest r1 : list Item) (pf : Pref) : BState :=
  match lRest with
  | [] =>
    match pf with
    | mkPref [] _ => BSt M4 [Iz 0] r1 pf
    | mkPref (PE u v ds _ :: ps) _ =>
      if v =? 0 then BSt M4 [Ia1; Ia1; Iz u; Ia1] r1 (popPrefHead ds ps)
      else BSt M4 [Ia1] r1 (decV1Pref pf)
    end
  | [Ic0] =>
    match pf with
    | mkPref [] _ => BSt M4 [Iz 1] r1 pf
    | _ => BSt M4 [] r1 (bumpV2Pref pf)
    end
  | _ => BSt M4 (bump1 lRest) r1 pf
  end.

Definition stepM6 (l r : list Item) (pf : Pref) : BState :=
  match l, r with
  | Ic0 :: Iz ap :: Ic0 :: lRest, Ia1 :: Iz b0 :: rRest =>
    if ap =? 0 then BSt M2 (Ic1 :: Iz (b0 + 2) :: It0 0 :: lRest) rRest pf
    else if ap =? 1 then BSt M2 (Ic1 :: Iz (b0 + 2) :: Ia1 :: Ia1 :: lRest) rRest pf
    else BSt M2 (Ic1 :: Iz (b0 + 2) :: Ia1 :: Iz (ap - 2) :: Ia1 :: lRest) rRest pf
  | Ic0 :: Iz ap :: Ic0 :: lRest, It0 d :: Iz b0 :: rRest =>
    if d =? 0 then
      if ap =? 0 then BSt M2 (Ic1 :: Iz b0 :: Ia1 :: Iz 0 :: It0 0 :: lRest) rRest pf
      else if ap =? 1 then BSt M2 (Ic1 :: Iz b0 :: Ia1 :: Iz 0 :: Ia1 :: Ia1 :: lRest) rRest pf
      else BSt M2 (Ic1 :: Iz b0 :: Ia1 :: Iz 0 :: Ia1 :: Iz (ap - 2) :: Ia1 :: lRest) rRest pf
    else stepFallback M6 l r pf
  | _, _ => stepFallback M6 l r pf
  end.

Definition stepM2 (l r : list Item) (pf : Pref) : BState :=
  match l with
  | Ic1 :: lAfterC1 =>
    match r with
    | Ic0 :: Iz ap0 :: Ic0 :: Iz b0 :: rRest2 =>
      let '(lp, pfp) := pushOrKeepRest lAfterC1 pf in
      if ap0 =? 0 then BSt M2 (Ic1 :: Iz (b0 + 2) :: It0 0 :: lp) rRest2 pfp
      else if ap0 =? 1 then BSt M2 (Ic1 :: Iz (b0 + 2) :: Ia1 :: Ia1 :: lp) rRest2 pfp
      else BSt M2 (Ic1 :: Iz (b0 + 2) :: Ia1 :: Iz (ap0 - 2) :: Ia1 :: lp) rRest2 pfp
    | Ic0 :: Iz ap0 :: Ic0 :: rRest2 =>
      let '(lp, pfp) := pushOrKeepM1 ap0 lAfterC1 pf in
      BSt M6 lp (Ia1 :: rRest2) pfp
    | Ic0 :: Iz ap0 :: It0 d :: Iz b1 :: rRest2 =>
      if d =? 1 then BSt M2 (Ic1 :: Iz b1 :: Ia1 :: Iz (ap0 + 1) :: Ia1 :: lAfterC1) rRest2 pf
      else if d =? 0 then BSt M2 (Ic1 :: Iz (ap0 + b1 + 3) :: Ia1 :: lAfterC1) rRest2 pf
      else BSt M1 (Ic0 :: Iz ap0 :: Ic0 :: lAfterC1) (It0 d :: Iz b1 :: rRest2) pf
    | Ic0 :: Iz ap0 :: Ia1 :: Iz b1 :: rRest2 =>
      if 1 <=? b1 then BSt M2 (Ic1 :: Iz (b1 - 1) :: Ia1 :: Iz (ap0 + 1) :: Ic0 :: lAfterC1) rRest2 pf
      else BSt M1 (Ic0 :: Iz ap0 :: Ic0 :: lAfterC1) (Ia1 :: Iz b1 :: rRest2) pf
    | Ic0 :: Iz ap0 :: rRest =>
      BSt M1 (Ic0 :: Iz ap0 :: Ic0 :: lAfterC1) rRest pf
    | Ic0 :: Ic0 :: rRest =>
      match lAfterC1 with
      | Iz w0 :: lTail => BSt M4 (Ia1 :: lTail) (Iz (w0 + 1) :: It0 0 :: rRest) pf
      | _ => stepFallback M2 l r pf
      end
    | Ic0 :: Ia1 :: Iz ap1 :: rRest =>
      if 1 <=? ap1 then BSt M2 (Ic1 :: Iz (ap1 - 1) :: Ia1 :: Iz 0 :: Ic0 :: lAfterC1) rRest pf
      else stepFallback M2 l r pf
    | Ic0 :: It0 d :: Iz ap0 :: rRest =>
      if d =? 0 then BSt M2 (Ic1 :: Iz (ap0 + 2) :: Ia1 :: lAfterC1) rRest pf
      else if d =? 1 then BSt M2 (Ic1 :: Iz ap0 :: Ia1 :: Iz 0 :: Ia1 :: lAfterC1) rRest pf
      else if d =? 2 then BSt M2 (Ic1 :: Iz ap0 :: It0 0 :: Iz 0 :: Ia1 :: lAfterC1) rRest pf
      else stepFallback M2 l r pf
    | It0 d :: Iz b0 :: rRest =>
      if d =? 0 then BSt M2 (Ic1 :: Iz b0 :: It0 0 :: lAfterC1) rRest pf
      else stepFallback M2 l r pf
    | Ic1 :: rRest =>
      match lAfterC1 with
      | Iz w :: lTail =>
        if 2 <=? w then BSt M4 (Ia1 :: lTail) (Iz (w - 2) :: Ic0 :: It0 1 :: rRest) pf
        else stepFallback M2 l r pf
      | _ => stepFallback M2 l r pf
      end
    | It2 d0 :: rRest =>
      match lAfterC1 with
      | Iz w :: lTail =>
        if 2 <=? w then
          let rTail :=
            if d0 =? 0 then pushZPlus 0 rRest
            else if d0 =? 1 then Ic0 :: rRest
            else if d0 =? 2 then Ic1 :: rRest
            else It2 (d0 - 3) :: rRest in
          BSt M4 (Ia1 :: lTail) (Iz (w - 2) :: Ic0 :: It0 0 :: rTail) pf
        else stepFallback M2 l r pf
      | _ => stepFallback M2 l r pf
      end
    | _ => stepFallback M2 l r pf
    end
  | _ => stepFallback M2 l r pf
  end.

Definition stepM4 (l r : list Item) (pf : Pref) : BState :=
  match l with
  | [Iz z0] =>
    if z0 =? 0 then
      match pf with
      | mkPref [] _ =>
        match r with
        | Ic0 :: Iz u0 :: Ic0 :: Iz b0 :: rRest =>
          if u0 =? 0 then BSt M2 [Ic1; Iz (b0 + 2); It0 0] rRest pf
          else if u0 =? 1 then BSt M2 [Ic1; Iz (b0 + 2); Ia1; Ia1] rRest pf
          else BSt M2 [Ic1; Iz (b0 + 2); Ia1; Iz (u0 - 2); Ia1] rRest pf
        | Ic0 :: Iz u0 :: Ic0 :: rRest => BSt M6 [Ic0; Iz u0; Ic0] (Ia1 :: rRest) pf
        | _ => stepFallback M4 [Iz 0] r pf
        end
      | _ => stepFallback M4 [Iz 0] r pf
      end
    else stepFallback M4 l r pf
  | [Ia1] =>
    match pf with
    | mkPref (PE uTop vTop dsTop _ :: ps) rem =>
      if (1 <=? rem) && notZHead r then
        let pfRest := popPrefHead dsTop ps in
        let pfSh := shiftPref pfRest in
        BSt M2 [Ic1; Iz (vTop + 3); Ia1; Iz (uTop - 2); Ia1] r pfSh
      else stepFallback M4 [Ia1] r pf
    | _ => stepFallback M4 [Ia1] r pf
    end
  | Ia1 :: Iz x0 :: Ia1 :: lRest => stepLeftPost lRest (Ic0 :: pushZPlus (x0 + 1) r) pf
  | Ia1 :: Iz x0 :: It0 d :: lRest =>
    if d =? 0 then stepLeftPost lRest (Ic1 :: pushZPlus (x0 + 1) r) pf
    else stepLeftPost lRest (It2 (d - 1) :: pushZPlus (x0 + 1) r) pf
  | Ia1 :: Ia1 :: lRest => stepLeftPost lRest (Ic0 :: pushZPlus 0 r) pf
  | Ia1 :: It0 d :: lRest =>
    if d =? 0 then stepLeftPost lRest (Ic1 :: pushZPlus 0 r) pf
    else stepLeftPost lRest (It2 (d - 1) :: pushZPlus 0 r) pf
  | _ => stepFallback M4 l r pf
  end.

Definition stepCore (m : Mode) (l r : list Item) (pf : Pref) : BState :=
  match m with
  | M6 => stepM6 l r pf
  | M2 => stepM2 l r pf
  | M4 => stepM4 l r pf
  | _ => stepFallback m l r pf
  end.

Inductive SepTag : Type := TagC | TagT | Tag0 | Tag1 | Tag2.

Definition emitSep (t : SepTag) (rest : list Item) : list Item :=
  match t with
  | TagC => Ic0 :: Ic0 :: rest
  | TagT => It0 0 :: rest
  | Tag0 => Ic1 :: rest
  | Tag1 => Ic0 :: It0 1 :: rest
  | Tag2 => Ic0 :: Iz 0 :: Ic0 :: rest
  end.

Definition peekTag (r : list Item) : option SepTag :=
  match r with
  | Ic1 :: _ => Some Tag0
  | Ic0 :: It0 d :: _ => if d =? 1 then Some Tag1 else None
  | Ic0 :: Iz z0 :: Ic0 :: _ => if z0 =? 0 then Some Tag2 else None
  | It0 d :: _ => if d =? 0 then Some TagT else None
  | Ic0 :: Ic0 :: _ => Some TagC
  | _ => None
  end.

Definition mod3Tag (r : Rem3) : SepTag :=
  match r with Rm0 => Tag0 | Rm1 => Tag1 | Rm2 => Tag2 end.

Definition tagAfter (t : SepTag) (n : N) : SepTag :=
  match t with
  | Tag0 => mod3Tag (snd (divmod3 n))
  | Tag1 => mod3Tag (snd (divmod3 (n + 1)))
  | Tag2 => mod3Tag (snd (divmod3 (n + 2)))
  | TagT => if n =? 0 then TagT else mod3Tag (snd (divmod3 (n - 1)))
  | TagC => if n =? 0 then TagC else if n =? 1 then TagT else mod3Tag (snd (divmod3 (n - 2)))
  end.

Definition negDw (t : SepTag) (n : N) : N :=
  match t with
  | TagC | Tag1 => div3 n
  | TagT | Tag2 => div3 (n + 1)
  | Tag0 => div3 (n + 2)
  end.

Definition posDw (t : SepTag) (n : N) : N :=
  match t with
  | TagC => if 1 <=? n then 2 else 0
  | _ => 0
  end.

Definition outCnt0 (n : N) : N :=
  let '(q, r) := divmod3 n in
  match r with Rm2 => N.succ_double q | _ => N.double q end.

Definition outCnt (t : SepTag) (n : N) : N :=
  match t with
  | Tag0 => outCnt0 n
  | TagT | Tag2 => if n =? 0 then 0 else 1 + outCnt0 (n - 1)
  | TagC => if n <=? 1 then 0 else 1 + outCnt0 (n - 2)
  | Tag1 => if n =? 0 then 0 else if n =? 1 then 1 else 2 + outCnt0 (n - 2)
  end.

Definition invOut0 (a : N) : N :=
  let q := N.div2 a in
  let q3 := mul3 q in
  if N.odd a then q3 + 2 else q3 + 1.

Definition invOut (t : SepTag) (a : N) : N :=
  match t with
  | Tag0 => invOut0 a
  | TagC => if a =? 0 then 1 else invOut0 (a - 1) + 2
  | TagT | Tag2 => if a =? 0 then 0 else invOut0 (a - 1) + 1
  | Tag1 => if a =? 0 then 0 else if a =? 1 then 1 else invOut0 (a - 2) + 2
  end.

Definition localAdd0 (n : N) : N := N.double (div3 n).

Definition tagPosNeg (t : SepTag) (n : N) : SepTag * N * N :=
  match t with
  | Tag0 =>
    match divmod3 n with
    | (q, Rm0) => (Tag0, 0, q)
    | (q, Rm1) => (Tag1, 0, N.succ q)
    | (q, Rm2) => (Tag2, 0, N.succ q)
    end
  | Tag1 =>
    match divmod3 n with
    | (q, Rm0) => (Tag1, 0, q)
    | (q, Rm1) => (Tag2, 0, q)
    | (q, Rm2) => (Tag0, 0, q)
    end
  | Tag2 =>
    match divmod3 n with
    | (q, Rm0) => (Tag2, 0, q)
    | (q, Rm1) => (Tag0, 0, q)
    | (q, Rm2) => (Tag1, 0, N.succ q)
    end
  | TagT =>
    match n with
    | N0 => (TagT, 0, 0)
    | _ =>
      match divmod3 (N.pred n) with
      | (q, Rm0) => (Tag0, 0, q)
      | (q, Rm1) => (Tag1, 0, N.succ q)
      | (q, Rm2) => (Tag2, 0, N.succ q)
      end
    end
  | TagC =>
    match n with
    | N0 => (TagC, 0, 0)
    | Npos xH => (TagT, 2, 0)
    | _ =>
      match divmod3 (n - 2) with
      | (q, Rm0) => (Tag0, 2, q)
      | (q, Rm1) => (Tag1, 2, N.succ q)
      | (q, Rm2) => (Tag2, 2, N.succ q)
      end
    end
  end.

Definition flushInfo (t : SepTag) (k : N) : N * N * SepTag :=
  match t with
  | Tag0 =>
    let '(q, r) := divmod3 k in
    let q2 := N.double q in
    match r with
    | Rm0 => (q2, q2, Tag0)
    | Rm1 => (q2, q2, Tag1)
    | Rm2 => (N.succ q2, q2, Tag2)
    end
  | TagT =>
    let '(q, r) := divmod3 (N.pred k) in
    let q2 := N.double q in
    match r with
    | Rm0 => (N.succ q2, q2, Tag0)
    | Rm1 => (N.succ q2, q2, Tag1)
    | Rm2 => (q2 + 2, q2, Tag2)
    end
  | Tag2 =>
    let '(q, r) := divmod3 (N.pred k) in
    let q2 := N.double q in
    let q2p2 := q2 + 2 in
    match r with
    | Rm0 => (N.succ q2, q2p2, Tag0)
    | Rm1 => (N.succ q2, q2p2, Tag1)
    | Rm2 => (q2p2, q2p2, Tag2)
    end
  | TagC =>
    if k =? 1 then (0, 0, TagT)
    else
      let '(q, r) := divmod3 (k - 2) in
      let q2 := N.double q in
      match r with
      | Rm0 => (N.succ q2, q2, Tag0)
      | Rm1 => (N.succ q2, q2, Tag1)
      | Rm2 => (q2 + 2, q2, Tag2)
      end
  | Tag1 =>
    if k =? 1 then (1, 0, Tag2)
    else
      let '(q, r) := divmod3 (k - 2) in
      let q2 := N.double q in
      let q2p2 := q2 + 2 in
      match r with
      | Rm0 => (q2p2, q2p2, Tag0)
      | Rm1 => (q2p2, q2p2, Tag1)
      | Rm2 => (q2 + 3, q2p2, Tag2)
      end
  end.

Definition localAdd (t : SepTag) (n : N) : N :=
  match t with
  | Tag0 => localAdd0 n
  | TagT => if n =? 0 then 0 else localAdd0 (n - 1)
  | TagC => if n <=? 1 then 0 else localAdd0 (n - 2)
  | Tag2 => if n =? 0 then 0 else 2 + localAdd0 (n - 1)
  | Tag1 => if n <=? 1 then 0 else 2 + localAdd0 (n - 2)
  end.

Fixpoint carryN_cap_f (fuel : nat) (r : list Item) (kmax : N) : N :=
  match fuel with
  | O => 0
  | S fuel' =>
    if kmax =? 0 then 0
    else
      match r with
      | Ic0 :: Ic0 :: Iz b :: rest =>
        if 3 <=? b then
          if kmax =? 1 then 1
          else
            match peekTag rest with
            | None => 1
            | Some _ =>
              let km1 := kmax - 1 in
              let need := outCnt TagT km1 in
              let avail := carryN_cap_f fuel' rest need in
              1 + N.min km1 (invOut TagT avail)
            end
        else 1
      | Ic0 :: Ic0 :: _ => 1
      | Ic1 :: Iz b :: rest =>
        if 3 <=? b then
          if kmax =? 1 then 1
          else
            match peekTag rest with
            | None => 1
            | Some _ =>
              let need := outCnt Tag0 kmax in
              let avail := carryN_cap_f fuel' rest need in
              N.min kmax (invOut Tag0 avail)
            end
        else 1
      | Ic1 :: _ => 1
      | It0 d :: Iz b :: rest =>
        if (d =? 0) && (3 <=? b) then
          match peekTag rest with
          | None => 0
          | Some _ =>
            let need := outCnt TagT kmax in
            let avail := carryN_cap_f fuel' rest need in
            N.min kmax (invOut TagT avail)
          end
        else 0
      | Ic0 :: It0 d :: Iz b :: rest =>
        if (d =? 1) && (3 <=? b) then
          match peekTag rest with
          | None => 0
          | Some _ =>
            let need := outCnt Tag1 kmax in
            let avail := carryN_cap_f fuel' rest need in
            N.min kmax (invOut Tag1 avail)
          end
        else 0
      | Ic0 :: Iz z0 :: Ic0 :: Iz b :: rest =>
        if (z0 =? 0) && (3 <=? b) then
          match peekTag rest with
          | None => 0
          | Some _ =>
            let need := outCnt Tag2 kmax in
            let avail := carryN_cap_f fuel' rest need in
            N.min kmax (invOut Tag2 avail)
          end
        else 0
      | _ => 0
      end
  end.

Definition carryN_cap (r : list Item) (kmax : N) : N := carryN_cap_f 128%nat r kmax.

Fixpoint carryN_f (fuel : nat) (r : list Item) (k : N) : list Item :=
  match fuel with
  | O => r
  | S fuel' =>
    if k =? 0 then r
    else
      match r with
      | Ic0 :: Ic0 :: r1 =>
        if k =? 1 then It0 0 :: r1
        else
          match r1 with
          | Iz b :: rest =>
            match peekTag rest with
            | None => r
            | Some nt =>
              let oc := outCnt TagC k in
              let rc := carryN_f fuel' rest oc in
              let b' := b + localAdd TagC k + posDw nt oc - negDw nt oc in
              emitSep (tagAfter TagC k) (Iz b' :: rc)
            end
          | _ => r
          end
      | Ic1 :: r1 =>
        if k =? 1 then Ic0 :: It0 1 :: r1
        else
          match r1 with
          | Iz b :: rest =>
            match peekTag rest with
            | None => r
            | Some nt =>
              let oc := outCnt Tag0 k in
              let rc := carryN_f fuel' rest oc in
              let b' := b + localAdd Tag0 k + posDw nt oc - negDw nt oc in
              emitSep (tagAfter Tag0 k) (Iz b' :: rc)
            end
          | _ => r
          end
      | It0 d :: Iz b :: rest =>
        if d =? 0 then
          match peekTag rest with
          | None => r
          | Some nt =>
            let oc := outCnt TagT k in
            let rc := carryN_f fuel' rest oc in
            let b' := b + localAdd TagT k + posDw nt oc - negDw nt oc in
            emitSep (tagAfter TagT k) (Iz b' :: rc)
          end
        else r
      | Ic0 :: It0 d :: Iz b :: rest =>
        if d =? 1 then
          match peekTag rest with
          | None => r
          | Some nt =>
            let oc := outCnt Tag1 k in
            let rc := carryN_f fuel' rest oc in
            let b' := b + localAdd Tag1 k + posDw nt oc - negDw nt oc in
            emitSep (tagAfter Tag1 k) (Iz b' :: rc)
          end
        else r
      | Ic0 :: Iz z0 :: Ic0 :: Iz b :: rest =>
        if z0 =? 0 then
          match peekTag rest with
          | None => r
          | Some nt =>
            let oc := outCnt Tag2 k in
            let rc := carryN_f fuel' rest oc in
            let b' := b + localAdd Tag2 k + posDw nt oc - negDw nt oc in
            emitSep (tagAfter Tag2 k) (Iz b' :: rc)
          end
        else r
      | _ => r
      end
  end.

Definition carryN (r : list Item) (k : N) : list Item := carryN_f 128%nat r k.

Inductive CTRes : Type :=
| CTOk (pd nd : N) (r : list Item)
| CTFail.

Definition carryN_try_f_step (ih : list Item -> N -> CTRes) (r : list Item) (k : N) : CTRes :=
  match r with
  | [] => CTFail
  | h :: r1 =>
    match h with
    | Ic1 =>
      if k =? 1 then CTOk 0 1 (Ic0 :: It0 1 :: r1)
      else
        match r1 with
        | Iz b :: rest =>
          if 3 <=? b then
            let '(q, rm) := divmod3 k in
            let q2 := N.double q in
            let oc := match rm with Rm2 => q2 + 1 | _ => q2 end in
            match ih rest oc with
            | CTFail => CTFail
            | CTOk pd nd rc =>
              let b' := b + q2 + pd - nd in
              match rm with
              | Rm0 => CTOk 0 q (Ic1 :: Iz b' :: rc)
              | Rm1 => CTOk 0 (q + 1) (Ic0 :: It0 1 :: Iz b' :: rc)
              | Rm2 => CTOk 0 (q + 1) (Ic0 :: Iz 0 :: Ic0 :: Iz b' :: rc)
              end
            end
          else CTFail
        | _ => CTFail
        end
    | It0 d =>
      if d =? 0 then
        match r1 with
        | Iz b :: rest =>
          if 3 <=? b then
            let '(q, rm) := divmod3 (k - 1) in
            let q2 := N.double q in
            let oc := match rm with Rm2 => q2 + 2 | _ => q2 + 1 end in
            match ih rest oc with
            | CTFail => CTFail
            | CTOk pd nd rc =>
              let b' := b + q2 + pd - nd in
              match rm with
              | Rm0 => CTOk 0 q (Ic1 :: Iz b' :: rc)
              | Rm1 => CTOk 0 (q + 1) (Ic0 :: It0 1 :: Iz b' :: rc)
              | Rm2 => CTOk 0 (q + 1) (Ic0 :: Iz 0 :: Ic0 :: Iz b' :: rc)
              end
            end
          else CTFail
        | _ => CTFail
        end
      else CTFail
    | Ic0 =>
      match r1 with
      | Ic0 :: r2 =>
        if k =? 1 then CTOk 2 0 (It0 0 :: r2)
        else
          match r2 with
          | Iz b :: rest =>
            if 3 <=? b then
              let '(q, rm) := divmod3 (k - 2) in
              let q2 := N.double q in
              let oc := match rm with Rm2 => q2 + 2 | _ => q2 + 1 end in
              match ih rest oc with
              | CTFail => CTFail
              | CTOk pd nd rc =>
                let b' := b + q2 + pd - nd in
                match rm with
                | Rm0 => CTOk 2 q (Ic1 :: Iz b' :: rc)
                | Rm1 => CTOk 2 (q + 1) (Ic0 :: It0 1 :: Iz b' :: rc)
                | Rm2 => CTOk 2 (q + 1) (Ic0 :: Iz 0 :: Ic0 :: Iz b' :: rc)
                end
              end
            else CTFail
          | _ => CTFail
          end
      | It0 d :: r2 =>
        if d =? 1 then
          match r2 with
          | Iz b :: rest =>
            if 3 <=? b then
              if k =? 1 then
                match ih rest 1 with
                | CTFail => CTFail
                | CTOk pd nd rc =>
                  let b' := b + pd - nd in
                  CTOk 0 0 (Ic0 :: Iz 0 :: Ic0 :: Iz b' :: rc)
                end
              else
                let '(q, rm) := divmod3 (k - 2) in
                let q2 := N.double q in
                let oc := match rm with Rm2 => q2 + 3 | _ => q2 + 2 end in
                match ih rest oc with
                | CTFail => CTFail
                | CTOk pd nd rc =>
                  let b' := b + 2 + q2 + pd - nd in
                  match rm with
                  | Rm0 => CTOk 0 q (Ic1 :: Iz b' :: rc)
                  | Rm1 => CTOk 0 (q + 1) (Ic0 :: It0 1 :: Iz b' :: rc)
                  | Rm2 => CTOk 0 (q + 1) (Ic0 :: Iz 0 :: Ic0 :: Iz b' :: rc)
                  end
                end
            else CTFail
          | _ => CTFail
          end
        else CTFail
      | Iz zv :: Ic0 :: Iz b :: rest =>
        if (zv =? 0) && (3 <=? b) then
          let '(q, rm) := divmod3 (k - 1) in
          let q2 := N.double q in
          let oc := match rm with Rm2 => q2 + 2 | _ => q2 + 1 end in
          match ih rest oc with
          | CTFail => CTFail
          | CTOk pd nd rc =>
            let b' := b + 2 + q2 + pd - nd in
            match rm with
            | Rm0 => CTOk 0 q (Ic1 :: Iz b' :: rc)
            | Rm1 => CTOk 0 (q + 1) (Ic0 :: It0 1 :: Iz b' :: rc)
            | Rm2 => CTOk 0 (q + 1) (Ic0 :: Iz 0 :: Ic0 :: Iz b' :: rc)
            end
          end
        else CTFail
      | _ => CTFail
      end
    | _ => CTFail
    end
  end.

Fixpoint carryN_try_f (fuel : nat) (r : list Item) (k : N) : CTRes :=
  match fuel with
  | O => CTFail
  | S fuel' => carryN_try_f_step (carryN_try_f fuel') r k
  end.

Inductive C1R : Type :=
| C1Ok (t : SepTag) (r : list Item)
| C1None (r : list Item).

Definition carry1Own_f_step (ih : list Item -> C1R) (r : list Item) : C1R :=
  match r with
  | Ic0 :: Ic0 :: rest => C1Ok TagC (It0 0 :: rest)
  | Ic1 :: rest => C1Ok Tag0 (Ic0 :: It0 1 :: rest)
  | It0 d :: Iz b :: rest =>
    if (d =? 0) && (3 <=? b) then
      match ih rest with
      | C1None rest' => C1None (It0 0 :: Iz b :: rest')
      | C1Ok TagC r' => C1Ok TagT (Ic1 :: Iz (b + 2) :: r')
      | C1Ok Tag0 r' => C1Ok TagT (Ic1 :: Iz (b - 1) :: r')
      | C1Ok _ r' => C1Ok TagT (Ic1 :: Iz b :: r')
      end
    else C1None r
  | Ic0 :: It0 d :: Iz b :: rest =>
    if (d =? 1) && (3 <=? b) then
      match ih rest with
      | C1None rest' => C1None (Ic0 :: It0 1 :: Iz b :: rest')
      | C1Ok TagC r' => C1Ok Tag1 (Ic0 :: Iz 0 :: Ic0 :: Iz (b + 2) :: r')
      | C1Ok Tag0 r' => C1Ok Tag1 (Ic0 :: Iz 0 :: Ic0 :: Iz (b - 1) :: r')
      | C1Ok _ r' => C1Ok Tag1 (Ic0 :: Iz 0 :: Ic0 :: Iz b :: r')
      end
    else C1None r
  | Ic0 :: Iz z0 :: Ic0 :: Iz b :: rest =>
    if (z0 =? 0) && (3 <=? b) then
      match ih rest with
      | C1None rest' => C1None (Ic0 :: Iz 0 :: Ic0 :: Iz b :: rest')
      | C1Ok TagC r' => C1Ok Tag2 (Ic1 :: Iz (b + 4) :: r')
      | C1Ok Tag0 r' => C1Ok Tag2 (Ic1 :: Iz (b + 1) :: r')
      | C1Ok _ r' => C1Ok Tag2 (Ic1 :: Iz (b + 2) :: r')
      end
    else C1None r
  | other => C1None other
  end.

Fixpoint carry1Own_f (fuel : nat) (r : list Item) : C1R :=
  match fuel with
  | O => C1None r
  | S fuel' => carry1Own_f_step (carry1Own_f fuel') r
  end.

Definition carry1Own (r : list Item) : C1R := carry1Own_f 128%nat r.

Inductive SRes : Type := mkSRes (l r : list Item) (pf : Pref) (did : bool).
Inductive DRes : Type := mkDRes (r : list Item) (pf : Pref) (did : bool).

Definition sweepOwn_f_step (ih : list Item -> list Item -> Pref -> bool -> SRes)
    (la r : list Item) (pf : Pref) (did : bool) : SRes :=
  match r with
  | Ic0 :: r1 =>
    match r1 with
    | Iz ap0 :: r2 =>
      match r2 with
      | Ic0 :: r3 =>
        match r3 with
        | Iz b0 :: rRest =>
          let b2 := b0 + 2 in
          let cont (la1 : list Item) (pf1 : Pref) :=
            if ap0 =? 0 then ih (Iz b2 :: It0 0 :: la1) rRest pf1 true
            else if ap0 =? 1 then ih (Iz b2 :: Ia1 :: Ia1 :: la1) rRest pf1 true
            else ih (Iz b2 :: Ia1 :: Iz (ap0 - 2) :: Ia1 :: la1) rRest pf1 true in
          match la with
          | [Iz v; Ia1; Iz a0; Ia1] => cont [] (pushPref a0 v pf)
          | _ => cont la pf
          end
        | rRest =>
          if 2 <=? ap0 then
            let a0 := ap0 - 2 in
            match la with
            | [Iz v; Ia1; Iz aL; Ia1] => ih [Iz 1; Ia1; Iz a0; Ia1] rRest (pushPref aL v pf) true
            | _ => ih (Iz 1 :: Ia1 :: Iz a0 :: Ia1 :: la) rRest pf true
            end
          else mkSRes la r pf did
        end
      | Ic1 :: Iz b :: rRest =>
        if 2 <=? ap0 then
          ih (Iz b :: Ia1 :: Iz 0 :: Ic0 :: Iz (ap0 - 2) :: Ia1 :: la) rRest pf true
        else mkSRes la r pf did
      | It0 d :: Iz b1 :: rRest =>
        if d =? 0 then ih (Iz (ap0 + b1 + 3) :: Ia1 :: la) rRest pf true
        else if d =? 1 then ih (Iz b1 :: Ia1 :: Iz (ap0 + 1) :: Ia1 :: la) rRest pf true
        else mkSRes la r pf did
      | Ia1 :: Iz b1 :: rRest =>
        if 1 <=? b1 then ih (Iz (b1 - 1) :: Ia1 :: Iz (ap0 + 1) :: Ic0 :: la) rRest pf true
        else mkSRes la r pf did
      | _ => mkSRes la r pf did
      end
    | It0 d :: Iz ap0 :: rRest =>
      if d =? 0 then ih (Iz (ap0 + 2) :: Ia1 :: la) rRest pf true
      else if d =? 1 then ih (Iz ap0 :: Ia1 :: Iz 0 :: Ia1 :: la) rRest pf true
      else if d =? 2 then ih (Iz ap0 :: It0 0 :: Iz 0 :: Ia1 :: la) rRest pf true
      else mkSRes la r pf did
    | Ia1 :: Iz ap1 :: rRest =>
      if 1 <=? ap1 then ih (Iz (ap1 - 1) :: Ia1 :: Iz 0 :: Ic0 :: la) rRest pf true
      else mkSRes la r pf did
    | _ => mkSRes la r pf did
    end
  | It0 d :: Iz b :: rRest =>
    if d =? 0 then ih (Iz b :: It0 0 :: la) rRest pf true
    else if d =? 1 then
      match la with
      | Iz w :: laTail => ih (Iz b :: It0 1 :: Iz w :: laTail) rRest pf true
      | _ => mkSRes la r pf did
      end
    else mkSRes la r pf did
  | Iz b :: rRest =>
    if notZHeadPref la pf then ih (Iz b :: la) rRest pf true
    else mkSRes la r pf did
  | other => mkSRes la other pf did
  end.

Fixpoint sweepOwn_f (fuel : nat) (la r : list Item) (pf : Pref) (did : bool) : SRes :=
  match fuel with
  | O => mkSRes la r pf did
  | S fuel' => sweepOwn_f_step (sweepOwn_f fuel') la r pf did
  end.

Definition sweepOwn (la r : list Item) (pf : Pref) (did : bool) : SRes :=
  sweepOwn_f 256%nat la r pf did.

Definition drainLeftOwn_base (l r : list Item) (pf : Pref) (done_flag : bool) : SRes :=
  match l with
  | [] =>
    match pf with
    | mkPref [] _ => mkSRes [Iz 0] r emptyPref done_flag
    | mkPref (PE u v ds mr :: ps) rem =>
      if v =? 0 then mkSRes [Ia1; Ia1; Iz u; Ia1] r (popPrefHead ds ps) done_flag
      else mkSRes [Ia1] r (mkPref (PE u (v - 1) ds mr :: ps) rem) done_flag
    end
  | [Ic0] =>
    match pf with
    | mkPref [] _ => mkSRes [Iz 1] r emptyPref done_flag
    | mkPref (PE u v ds mr :: ps) rem =>
      mkSRes [] r (mkPref (PE u (v + 2) ds mr :: ps) rem) done_flag
    end
  | other => mkSRes (bump1 other) r pf done_flag
  end.

Definition drainLeftOwn_f_step (ih : list Item -> list Item -> Pref -> SRes)
    (l r : list Item) (pf : Pref) : SRes :=
  match l with
  | Iz x0 :: Ia1 :: lr => ih lr (Ic0 :: pushZPlus x0 r) pf
  | Iz x0 :: It0 d :: lr =>
    if d =? 0 then ih lr (Ic1 :: pushZPlus x0 r) pf
    else ih lr (It2 (d - 1) :: pushZPlus x0 r) pf
  | Ia1 :: lr => ih lr (Ic0 :: r) pf
  | It0 d :: lr =>
    if d =? 0 then ih lr (Ic1 :: r) pf
    else ih lr (It2 (d - 1) :: r) pf
  | _ => drainLeftOwn_base l r pf true
  end.

Fixpoint drainLeftOwn_f (fuel : nat) (l r : list Item) (pf : Pref) : SRes :=
  match fuel with
  | O => drainLeftOwn_base l r pf false
  | S fuel' => drainLeftOwn_f_step (drainLeftOwn_f fuel') l r pf
  end.

Definition drainLeftOwn (l r : list Item) (pf : Pref) : SRes :=
  drainLeftOwn_f 256%nat l r pf.

Inductive LStack : Type :=
| LSBase (r : list Item)
| LSNode (tO : SepTag) (bO kP : N) (tC : SepTag) (capR : N) (rest : LStack).

Inductive C1LRes : Type :=
| C1LOk (t : SepTag) (s : LStack)
| C1LNone (s : LStack).

Inductive DC1LRes : Type :=
| DC1LMk (b : N) (s : LStack) (pf : Pref) (did : bool)
| DC1LFail (r : list Item) (pf : Pref) (did : bool).

Definition peekTagLS (s : LStack) : option SepTag :=
  match s with
  | LSBase r => peekTag r
  | LSNode _ _ _ tC _ _ => Some tC
  end.

Definition capClampLim : N := 1099511627776. (* 2^40 = 0x10000000000 *)

Definition capClamp (x : N) : N := N.min x capClampLim.

Fixpoint baseCapLS (fuel : nat) (r : list Item) : N :=
  match fuel with
  | O => 0
  | S fuel' =>
    match r with
    | Ic1 :: Iz b :: rest =>
      if 3 <=? b then capClamp (invOut Tag0 (baseCapLS fuel' rest)) else 1
    | Ic1 :: _ => 1
    | Ic0 :: Ic0 :: Iz b :: rest =>
      if 3 <=? b then capClamp (invOut TagC (baseCapLS fuel' rest)) else 1
    | Ic0 :: Ic0 :: _ => 1
    | It0 d :: Iz b :: rest =>
      if (d =? 0) && (3 <=? b) then capClamp (invOut TagT (baseCapLS fuel' rest)) else 0
    | Ic0 :: It0 d :: Iz b :: rest =>
      if (d =? 1) && (3 <=? b) then capClamp (invOut Tag1 (baseCapLS fuel' rest)) else 0
    | Ic0 :: Iz z0 :: Ic0 :: Iz b :: rest =>
      if (z0 =? 0) && (3 <=? b) then capClamp (invOut Tag2 (baseCapLS fuel' rest)) else 0
    | _ => 0
    end
  end.

Definition carryNFast (r : list Item) (k : N) : list Item :=
  if k =? 0 then r
  else
    match carryN_try_f 100%nat r k with
    | CTOk _ _ r' => r'
    | CTFail => carryN r k
    end.

Fixpoint flushLS (s : LStack) (extraK : N) : list Item :=
  match s with
  | LSBase r => carryNFast r extraK
  | LSNode tO bO kP _ _ rest =>
    let kTot := kP + extraK in
    match kTot with
    | N0 =>
      let rc := flushLS rest 0 in
      emitSep tO (Iz bO :: rc)
    | _ =>
      let '(oc, la, tA) := flushInfo tO kTot in
      let rc := flushLS rest oc in
      match oc with
      | N0 => emitSep tA (Iz bO :: rc)
      | _ =>
        match peekTagLS rest with
        | None => emitSep tA (Iz bO :: rc)
        | Some nt =>
          let b' := bO + la + posDw nt oc - negDw nt oc in
          emitSep tA (Iz b' :: rc)
        end
      end
    end
  end.

Definition pushDigitLS (t : SepTag) (b : N) (s : LStack) : LStack :=
  if 3 <=? b then
    match s with
    | LSNode _ _ _ _ capR _ =>
      if capClampLim <=? capR then
        LSNode t b 0 t capClampLim s
      else
        LSNode t b 0 t (capClamp (invOut t capR)) s
    | LSBase r =>
      let bc := baseCapLS 48%nat r in
      LSNode t b 0 t (capClamp (invOut t bc)) (LSBase r)
    end
  else
    LSBase (emitSep t (Iz b :: flushLS s 0)).

Definition carry1LS (s : LStack) : C1LRes :=
  match s with
  | LSNode tO bO kP tC capR rest =>
    if 1 <=? capR then
      C1LOk tC (LSNode tO bO (kP + 1) (tagAfter tC 1) (capR - 1) rest)
    else
      let r := flushLS s 0 in
      match carry1Own r with
      | C1Ok nt r' => C1LOk nt (LSBase r')
      | C1None r' => C1LNone (LSBase r')
      end
  | LSBase r =>
    match carry1Own r with
    | C1Ok nt r' => C1LOk nt (LSBase r')
    | C1None r' => C1LNone (LSBase r')
    end
  end.

Definition drainC1Own (r : list Item) (pf : Pref) : DRes :=
  match pf, r with
  | mkPref (PE u0 v0 ds0 mr0 :: ps) rem, Ic1 :: Iz b0 :: tail =>
    let kmax := div3 rem in
    if (1 <=? kmax) && (3 <=? b0) then
      let km2 := N.double kmax in
      match carryN_try_f 100%nat tail km2 with
      | CTOk pd nd tail' =>
        let k3 := mul3 kmax in
        let bNew := b0 + km2 + pd - nd in
        mkDRes (Ic1 :: Iz bNew :: tail')
               (mkPref (PE (u0 - mul6 kmax) (v0 + mul5 kmax) (ds0 + k3) (mr0 - k3) :: ps) (rem - k3))
               true
      | CTFail =>
        match peekTag tail with
        | None => mkDRes r pf false
        | Some nt =>
          let k := N.div2 (carryN_cap tail km2) in
          if 1 <=? k then
            let k2 := N.double k in
            let k3 := mul3 k in
            let tail' := carryN tail k2 in
            let bNew := b0 + k2 + posDw nt k2 - negDw nt k2 in
            mkDRes (Ic1 :: Iz bNew :: tail')
                   (mkPref (PE (u0 - mul6 k) (v0 + mul5 k) (ds0 + k3) (mr0 - k3) :: ps) (rem - k3))
                   true
          else mkDRes r pf false
        end
      end
    else mkDRes r pf false
  | _, _ => mkDRes r pf false
  end.

Definition drainC1LS (b0 : N) (tail : LStack) (pf : Pref) : DC1LRes :=
  match pf with
  | mkPref (PE u0 v0 ds0 mr0 :: ps) rem =>
    let kmax := div3 rem in
    if (1 <=? kmax) && (3 <=? b0) then
      let km2 := N.double kmax in
      match tail with
      | LSNode tO bO kP tC capR rest =>
        if km2 <=? capR then
          let k3 := mul3 kmax in
          let '(tN, pd, nd) := tagPosNeg tC km2 in
          let bNew := b0 + km2 + pd - nd in
          DC1LMk bNew
                 (LSNode tO bO (kP + km2) tN (capR - km2) rest)
                 (mkPref (PE (u0 - mul6 kmax) (v0 + mul5 kmax) (ds0 + k3) (mr0 - k3) :: ps) (rem - k3))
                 true
        else
          let r := flushLS tail 0 in
          match drainC1Own (Ic1 :: Iz b0 :: r) pf with
          | mkDRes (Ic1 :: Iz bC :: tailC) pfC did => DC1LMk bC (LSBase tailC) pfC did
          | mkDRes rC pfC did => DC1LFail rC pfC did
          end
      | LSBase r =>
        match drainC1Own (Ic1 :: Iz b0 :: r) pf with
        | mkDRes (Ic1 :: Iz bC :: tailC) pfC did => DC1LMk bC (LSBase tailC) pfC did
        | mkDRes rC pfC did => DC1LFail rC pfC did
        end
      end
    else DC1LMk b0 tail pf false
  | _ => DC1LMk b0 tail pf false
  end.

Definition drainPFGoLS_f_step
    (ih : list PrefEntry -> N -> N -> N -> N -> N -> N -> N -> LStack -> bool -> DRes)
    (ps : list PrefEntry) (u v ds mr rem a b0 : N) (tail : LStack) (did : bool) : DRes :=
  let finish (a1 b1 : N) (tail1 : LStack) (u1 v1 ds1 mr1 rem1 : N) (did1 : bool) : DRes :=
    let r := flushLS tail1 0 in
    mkDRes (Ic0 :: Iz a1 :: Ic0 :: Iz b1 :: r) (mkPref (PE u1 v1 ds1 mr1 :: ps) rem1) did1 in
  let phase2 (a1 b1 : N) (tail1 : LStack) (u1 v1 ds1 mr1 rem1 : N) (did1 : bool) : DRes :=
    if (3 <=? b1) && (1 <=? rem1) then
      if a1 =? 0 then
        match carry1LS tail1 with
        | C1LNone t0 => finish 0 b1 t0 u1 v1 ds1 mr1 rem1 did1
        | C1LOk nt2 t2 =>
          let b2 := match nt2 with TagC => b1 + 4 | Tag0 => b1 + 1 | _ => b1 + 2 end in
          let pfS := mkPref (PE (u1 - 2) (v1 + 2) (ds1 + 1) (mr1 - 1) :: ps) (rem1 - 1) in
          match drainC1LS b2 t2 pfS with
          | DC1LFail rC pfC _ => mkDRes rC pfC true
          | DC1LMk bC tailC pfC _ =>
            let retC1 (_ : unit) : DRes :=
              mkDRes (Ic1 :: Iz bC :: flushLS tailC 0) pfC true in
            match ps with
            | [] => retC1 tt
            | PE u2 v2 ds2 mr2 :: ps2 =>
              match pfC with
              | mkPref (PE uC vC dsC _ :: _) _ =>
                let d2 := N.double dsC in
                let u2d := u2 - d2 in
                let v2d := v2 + d2 in
                let mr2d := mr2 - dsC in
                let ds2d := ds2 + dsC in
                if uC <=? 1 then
                  if 1 <=? v2d then
                    let nextTail := pushDigitLS Tag0 bC tailC in
                    ih ps2 u2d (v2d - 1) ds2d mr2d mr2d uC (vC + 1) nextTail true
                  else retC1 tt
                else if (uC <=? 3) && (1 <=? mr2d) then
                  let mr2' := mr2d - 1 in
                  let nextTail := pushDigitLS Tag1 bC tailC in
                  ih ps2 (u2d - 2) (v2d + 1) (ds2d + 1) mr2' mr2' (uC - 2) (vC + 2) nextTail true
                else if (uC <=? 5) && (2 <=? mr2d) && (2 <=? bC) then
                  match carry1LS tailC with
                  | C1LOk nt3 tailC' =>
                    let bC1 := match nt3 with TagC => bC + 2 | Tag0 => bC - 1 | _ => bC end in
                    let mr2' := mr2d - 2 in
                    let nextTail := pushDigitLS Tag2 bC1 tailC' in
                    ih ps2 (u2d - 4) (v2d + 3) (ds2d + 2) mr2' mr2' (uC - 4) (vC + 4) nextTail true
                  | C1LNone tailC0 =>
                    mkDRes (Ic1 :: Iz bC :: flushLS tailC0 0) pfC true
                  end
                else retC1 tt
              | _ => retC1 tt
              end
            end
          end
        end
      else if a1 =? 1 then
        match ps with
        | [] => finish 1 b1 tail1 u1 v1 ds1 mr1 rem1 did1
        | PE u2 v2 ds2 mr2 :: ps2 =>
          match carry1LS tail1 with
          | C1LNone t0 => finish 1 b1 t0 u1 v1 ds1 mr1 rem1 did1
          | C1LOk nt2 t2 =>
            let sh := ds1 + 1 in
            let sh2 := N.double sh in
            let b2 := match nt2 with TagC => b1 + 4 | Tag0 => b1 + 1 | _ => b1 + 2 end in
            let mr2' := mr2 - sh in
            let nextTail := pushDigitLS TagC b2 t2 in
            ih ps2 (u2 - sh2) (v2 + sh2 - 1) (ds2 + sh) mr2' mr2' (u1 - 2) (v1 + 3) nextTail true
          end
        end
      else finish a1 b1 tail1 u1 v1 ds1 mr1 rem1 did1
    else finish a1 b1 tail1 u1 v1 ds1 mr1 rem1 did1 in
  if (2 <=? a) && (3 <=? b0) && (1 <=? rem) then
    let km := N.min rem (N.div2 a) in
    let run_base (r : list Item) : DRes :=
      match carryN_try_f 100%nat r km with
      | CTOk pd nd t' =>
        let k2 := N.double km in
        phase2 (a - k2) (b0 + k2 + pd - nd) (LSBase t') (u - k2) (v + k2) (ds + km) (mr - km) (rem - km) true
      | CTFail =>
        match peekTag r with
        | Some nt =>
          let k := carryN_cap r km in
          if 1 <=? k then
            let t' := carryN r k in
            let k2 := N.double k in
            phase2 (a - k2) (b0 + k2 + posDw nt k - negDw nt k) (LSBase t') (u - k2) (v + k2) (ds + k) (mr - k) (rem - k) true
          else phase2 a b0 (LSBase r) u v ds mr rem did
        | None => phase2 a b0 (LSBase r) u v ds mr rem did
        end
      end in
    match tail with
    | LSNode tO bO kP tC capR rest =>
      if km <=? capR then
        let k2 := N.double km in
        let '(tN, pd, nd) := tagPosNeg tC km in
        phase2 (a - k2) (b0 + k2 + pd - nd)
               (LSNode tO bO (kP + km) tN (capR - km) rest)
               (u - k2) (v + k2) (ds + km) (mr - km) (rem - km) true
      else run_base (flushLS tail 0)
    | LSBase r => run_base r
    end
  else phase2 a b0 tail u v ds mr rem did.

Fixpoint drainPFGoLS_f (fuel : nat) (ps : list PrefEntry) (u v ds mr rem a b0 : N)
    (tail : LStack) (did : bool) : DRes :=
  match fuel with
  | O =>
    mkDRes (Ic0 :: Iz a :: Ic0 :: Iz b0 :: flushLS tail 0) (mkPref (PE u v ds mr :: ps) rem) did
  | S fuel' => drainPFGoLS_f_step (drainPFGoLS_f fuel') ps u v ds mr rem a b0 tail did
  end.

Definition fuel4096 : nat := (16 * 16 * 16)%nat.

Definition drainPFGoOwn (ps : list PrefEntry) (u v ds mr rem a b0 : N) (tail : list Item) (did : bool) : DRes :=
  drainPFGoLS_f fuel4096 ps u v ds mr rem a b0 (LSBase tail) did.

Definition drainPFT20 (u v ds mr rem1 a2 : N) (ps : list PrefEntry) (rest : list Item) : DRes :=
  let pf0 := mkPref (PE u v ds mr :: ps) (rem1 + 1) in
  let pf1 := shiftPref pf0 in
  let rest' := pushZPlus 0 rest in
  if a2 <=? 1 then
    mkDRes (Ic0 :: Iz a2 :: Ic0 :: Iz 2 :: Ic0 :: It0 0 :: rest') pf1 true
  else
    let a4 := a2 - 2 in
    match pf1 with
    | mkPref _ r1 =>
      if r1 =? 0 then
        mkDRes (Ic0 :: Iz a2 :: Ic0 :: Iz 2 :: Ic0 :: It0 0 :: rest') pf1 true
      else
        match rest' with
        | Iz b :: rtail =>
          match carry1Own rtail with
          | C1Ok nt rNew =>
            let b' := match nt with TagC => b + 4 | Tag0 => b + 1 | _ => b + 2 end in
            mkDRes (Ic0 :: Iz a4 :: Ic0 :: Iz 4 :: Ic0 :: Iz b' :: rNew) (shiftPref pf1) true
          | C1None rtail' =>
            mkDRes (Ic0 :: Iz a2 :: Ic0 :: Iz 2 :: Ic0 :: It0 0 :: Iz b :: rtail') pf1 true
          end
        | _ => mkDRes (Ic0 :: Iz a2 :: Ic0 :: Iz 2 :: Ic0 :: It0 0 :: rest') pf1 true
        end
    end.

Definition drainPFOwn (r : list Item) (pf : Pref) : DRes :=
  match pf with
  | mkPref [] _ => mkDRes r pf false
  | mkPref (PE u v ds mr :: ps) rem =>
    match r with
    | Ic0 :: Iz a :: Ic0 :: Iz b0 :: tail =>
      if a <=? 1 then drainPFGoOwn ps u v ds mr rem a b0 tail false
      else
        let a2 := a - 2 in
        if b0 =? 0 then mkDRes r pf false
        else if b0 =? 1 then
          if rem =? 0 then mkDRes r pf false
          else
            match tail with
            | It2 d :: rest =>
              if d =? 0 then drainPFT20 u v ds mr (rem - 1) a2 ps rest
              else mkDRes r pf false
            | _ => mkDRes r pf false
            end
        else if b0 =? 2 then
          if rem =? 0 then mkDRes r pf false
          else
            match tail with
            | Ic0 :: It0 d :: Iz b :: rtail =>
              if d =? 0 then
                match carry1Own rtail with
                | C1Ok nt rNew =>
                  let b' := match nt with TagC => b + 4 | Tag0 => b + 1 | _ => b + 2 end in
                  mkDRes (Ic0 :: Iz a2 :: Ic0 :: Iz 4 :: Ic0 :: Iz b' :: rNew) (shiftPref pf) true
                | C1None rtail' =>
                  mkDRes (Ic0 :: Iz a :: Ic0 :: Iz 2 :: Ic0 :: It0 0 :: Iz b :: rtail') pf false
                end
              else mkDRes r pf false
            | _ => mkDRes r pf false
            end
        else
          if rem =? 0 then mkDRes r pf false
          else
            match peekTag tail with
            | None => mkDRes r pf false
            | Some _ => drainPFGoOwn ps u v ds mr rem a b0 tail false
            end
    | Ic1 :: r1 =>
      match ps with
      | [] => drainC1Own r pf
      | PE u2 v2 ds2 mr2 :: ps2 =>
        match r1 with
        | Iz b0 :: tail =>
          match drainC1Own (Ic1 :: Iz b0 :: tail) pf with
          | mkDRes (Ic1 :: Iz bC :: tailC) (mkPref (PE uC vC dsC mrC :: psC) remC) c1did =>
            let pfC := mkPref (PE uC vC dsC mrC :: psC) remC in
            let d2 := N.double dsC in
            let u2d := u2 - d2 in
            let v2d := v2 + d2 in
            let mr2d := mr2 - dsC in
            let ds2d := ds2 + dsC in
            let retC1 := mkDRes (Ic1 :: Iz bC :: tailC) pfC c1did in
            if uC <=? 1 then
              if 1 <=? v2d then
                drainPFGoOwn ps2 u2d (v2d - 1) ds2d mr2d mr2d uC (vC + 1) (Ic1 :: Iz bC :: tailC) true
              else retC1
            else if (uC <=? 3) && (1 <=? mr2d) then
              let mr2' := mr2d - 1 in
              drainPFGoOwn ps2 (u2d - 2) (v2d + 1) (ds2d + 1) mr2' mr2' (uC - 2) (vC + 2)
                           (Ic0 :: It0 1 :: Iz bC :: tailC) true
            else if (uC <=? 5) && (2 <=? mr2d) && (2 <=? bC) then
              match carry1Own tailC with
              | C1Ok nt3 tailC' =>
                let bC1 := match nt3 with TagC => bC + 2 | Tag0 => bC - 1 | _ => bC end in
                let mr2' := mr2d - 2 in
                drainPFGoOwn ps2 (u2d - 4) (v2d + 3) (ds2d + 2) mr2' mr2' (uC - 4) (vC + 4)
                             (Ic0 :: Iz 0 :: Ic0 :: Iz bC1 :: tailC') true
              | C1None tailC0 => mkDRes (Ic1 :: Iz bC :: tailC0) pfC c1did
              end
            else retC1
          | other => other
          end
        | _ => drainC1Own r pf
        end
      end
    | _ => mkDRes r pf false
    end
  end.

Definition finishOwn (lRest r : list Item) (pf : Pref) : BState :=
  match drainLeftOwn lRest r pf with
  | mkSRes [Ia1] sr spf _ =>
    match drainPFOwn sr spf with
    | mkDRes dr dpf _ => BSt M4 [Ia1] dr dpf
    end
  | mkSRes l1 sr spf _ => BSt M4 l1 sr spf
  end.

Definition drainM4EntryOwn (l r : list Item) (pf : Pref) : BState :=
  match l with
  | Ia1 :: Ia1 :: L2 => finishOwn L2 (Ic0 :: pushZPlus 0 r) pf
  | Ia1 :: It0 d :: L2 =>
    if d =? 0 then finishOwn L2 (Ic1 :: pushZPlus 0 r) pf
    else finishOwn L2 (It2 (d - 1) :: pushZPlus 0 r) pf
  | Ia1 :: Iz x0 :: Ia1 :: L2 => finishOwn L2 (Ic0 :: pushZPlus (x0 + 1) r) pf
  | Ia1 :: Iz x0 :: It0 d :: L2 =>
    if d =? 0 then finishOwn L2 (Ic1 :: pushZPlus (x0 + 1) r) pf
    else finishOwn L2 (It2 (d - 1) :: pushZPlus (x0 + 1) r) pf
  | _ => BSt M4 l r pf
  end.

Definition runM2Own (la r : list Item) (pf : Pref) (did0 : bool) : BState :=
  match sweepOwn la r pf did0 with
  | mkSRes (Iz w :: Lrest) sr spf did =>
    let fallback_w (_ : unit) : BState :=
      match sr with
      | Ic0 :: Ic0 :: rRest =>
        drainM4EntryOwn (Ia1 :: Lrest) (Iz (w + 1) :: It0 0 :: rRest) spf
      | Ic1 :: rRest =>
        if 2 <=? w then drainM4EntryOwn (Ia1 :: Lrest) (Iz (w - 2) :: Ic0 :: It0 1 :: rRest) spf
        else if did then BSt M2 (Ic1 :: Iz w :: Lrest) sr spf else stepCore M2 (Ic1 :: Iz w :: Lrest) sr spf
      | It2 d0 :: rRest =>
        if 2 <=? w then
          let rT :=
            if d0 =? 0 then pushZPlus 0 rRest
            else if d0 =? 1 then Ic0 :: rRest
            else if d0 =? 2 then Ic1 :: rRest
            else It2 (d0 - 3) :: rRest in
          drainM4EntryOwn (Ia1 :: Lrest) (Iz (w - 2) :: Ic0 :: It0 0 :: rT) spf
        else if did then BSt M2 (Ic1 :: Iz w :: Lrest) sr spf else stepCore M2 (Ic1 :: Iz w :: Lrest) sr spf
      | r1 =>
        if did then BSt M2 (Ic1 :: Iz w :: Lrest) r1 spf else stepCore M2 (Ic1 :: Iz w :: Lrest) r1 spf
      end in
    match Lrest with
    | Ia1 :: L2 =>
      if 2 <=? w then
        let w0 := w - 2 in
        match carry1Own sr with
        | C1Ok nt rNew =>
          let bw := match nt with TagC => w0 + 4 | Tag0 => w0 + 1 | _ => w0 + 2 end in
          finishOwn L2 (Ic0 :: Iz bw :: rNew) spf
        | C1None (It2 d0 :: rRest) =>
          let rT :=
            if d0 =? 0 then pushZPlus 0 rRest
            else if d0 =? 1 then Ic0 :: rRest
            else if d0 =? 2 then Ic1 :: rRest
            else It2 (d0 - 3) :: rRest in
          drainM4EntryOwn (Ia1 :: Ia1 :: L2) (Iz w0 :: Ic0 :: It0 0 :: rT) spf
        | C1None r1 =>
          if did then BSt M2 (Ic1 :: Iz w :: Ia1 :: L2) r1 spf
          else stepCore M2 (Ic1 :: Iz w :: Ia1 :: L2) r1 spf
        end
      else fallback_w tt
    | _ => fallback_w tt
    end
  | mkSRes la1 sr spf did =>
    if did then BSt M2 (Ic1 :: la1) sr spf else stepCore M2 (Ic1 :: la1) sr spf
  end.

Definition carry1Fast0 (r : list Item) : C1R :=
  match r with
  | Ic1 :: rest => C1Ok Tag0 (Ic0 :: It0 1 :: rest)
  | Ic0 :: Ic0 :: rest => C1Ok TagC (It0 0 :: rest)
  | other => carry1Own other
  end.

Definition carry1Fast (r : list Item) : C1R :=
  match r with
  | Ic1 :: rest => C1Ok Tag0 (Ic0 :: It0 1 :: rest)
  | Ic0 :: Ic0 :: rest => C1Ok TagC (It0 0 :: rest)
  | Ic0 :: It0 d :: Iz b :: rest =>
    if (d =? 1) && (3 <=? b) then
      match carry1Fast0 rest with
      | C1Ok nt rest' =>
        let b' := match nt with TagC => b + 2 | Tag0 => b - 1 | _ => b end in
        C1Ok Tag1 (Ic0 :: Iz 0 :: Ic0 :: Iz b' :: rest')
      | C1None _ => C1None r
      end
    else carry1Own r
  | Ic0 :: Iz z0 :: Ic0 :: Iz b :: rest =>
    if (z0 =? 0) && (3 <=? b) then
      match carry1Fast0 rest with
      | C1Ok nt rest' =>
        let b' := match nt with TagC => b + 4 | Tag0 => b + 1 | _ => b + 2 end in
        C1Ok Tag2 (Ic1 :: Iz b' :: rest')
      | C1None _ => C1None r
      end
    else carry1Own r
  | other => carry1Own other
  end.

Definition pushPrefShift1 (u v : N) (pf : Pref) : option Pref :=
  match pf with
  | mkPref es rem =>
    let r0 := N.div2 u in
    let mr0 := match es with [] => r0 | _ => N.min r0 rem end in
    if 1 <=? mr0 then
      let mr' := mr0 - 1 in
      Some (mkPref (PE (u - 2) (v + 1) 1 mr' :: es) mr')
    else None
  end.

Definition pushPrefShift2 (u v : N) (pf : Pref) : option Pref :=
  match pf with
  | mkPref es rem =>
    let r0 := N.div2 u in
    let mr0 := match es with [] => r0 | _ => N.min r0 rem end in
    if 2 <=? mr0 then
      let mr' := mr0 - 2 in
      Some (mkPref (PE (u - 4) (v + 3) 2 mr' :: es) mr')
    else None
  end.

Definition decV1ShiftBump (pf : Pref) : option Pref :=
  match pf with
  | mkPref (PE u0 v0 ds0 mr0 :: ps) rem =>
    if (1 <=? v0) && (1 <=? rem) then
      Some (mkPref (PE (u0 - 2) (v0 + 2) (ds0 + 1) (mr0 - 1) :: ps) (rem - 1))
    else None
  | _ => None
  end.

Definition fusedS0_step (ih : N -> N -> N -> N -> N -> list Item -> Pref -> option BState)
    (h2A h2V h2X pendV curRx : N) (r : list Item) (pf : Pref) : option BState :=
  match r with
  | Ic0 :: Iz k :: Ic0 :: Iz y :: tail =>
    if (8 <=? curRx) && (8 <=? h2X) && (8 <=? y) then
      let pf' := pushPref h2A h2V pf in
      ih (h2X - 2) pendV (curRx - 2) (k + 4) y tail pf'
    else None
  | Ic0 :: Ic0 :: Iz y :: tail =>
    if (8 <=? curRx) && (8 <=? h2X) && (8 <=? y) then
      let pf' := pushPref h2A h2V pf in
      ih (h2X - 2) pendV (curRx - 2) 3 y tail pf'
    else None
  | Ic1 :: Iz y :: tail =>
    if (8 <=? curRx) && (8 <=? h2X) && (8 <=? y) then
      match carry1Fast tail with
      | C1None _ => None
      | C1Ok nt tail' =>
        let pf' := pushPref h2A h2V pf in
        let yNew := match nt with TagC => y + 2 | Tag0 => y - 1 | _ => y end in
        ih (h2X - 2) pendV (curRx - 2) 1 yNew tail' pf'
      end
    else None
  | Ic0 :: It0 d :: Iz y :: tail =>
    if (d =? 1) && (8 <=? curRx) && (8 <=? h2X) && (8 <=? y) then
      match carry1Fast tail with
      | C1None _ => None
      | C1Ok nt1 tail1 =>
        let y1 := match nt1 with TagC => y + 2 | Tag0 => y - 1 | _ => y end in
        if 3 <=? y1 then
          match carry1Fast tail1 with
          | C1None _ => None
          | C1Ok nt2 tail2 =>
            let y2 := match nt2 with TagC => y1 + 5 | Tag0 => y1 + 2 | _ => y1 + 3 end in
            let pf1 := pushPref h2A h2V pf in
            let finA := h2X - 2 in
            let finX := curRx - 2 in
            if (6 <=? finA) && (6 <=? finX) then
              match pushPrefShift1 finA pendV pf1 with
              | None => None
              | Some pf2 =>
                Some (BSt M4 [Ia1] (Ic0 :: Iz (finX - 4) :: Ic0 :: Iz 4 :: Ic0 :: Iz y2 :: tail2) pf2)
              end
            else None
          end
        else None
      end
    else None
  | _ => None
  end.

Fixpoint fusedS0 (fuel : nat) (h2A h2V h2X pendV curRx : N) (r : list Item) (pf : Pref) : option BState :=
  match fuel with
  | O => None
  | S fuel' => fusedS0_step (fusedS0 fuel') h2A h2V h2X pendV curRx r pf
  end.

Definition fusedM4A1_step (ih : N -> N -> N -> list Item -> Pref -> option BState)
    (curA curV curX : N) (r : list Item) (pf : Pref) : option BState :=
  match r with
  | Ic0 :: Iz k :: Ic0 :: Iz y :: tail =>
    if (8 <=? curX) && (8 <=? y) then
      let pf' := pushPref curA curV pf in
      ih (curX - 2) (k + 2) y tail pf'
    else None
  | Ic0 :: Ic0 :: Iz y :: tail =>
    if (8 <=? curX) && (8 <=? y) then
      let pf' := pushPref curA curV pf in
      ih (curX - 2) 1 y tail pf'
    else None
  | Ic0 :: It0 d :: Iz y :: tail =>
    if (d =? 1) && (8 <=? curA) && (8 <=? curX) && (8 <=? y) then
      match pushPrefShift2 curA curV pf with
      | None => None
      | Some pf' =>
        match carry1Fast tail with
        | C1None _ => None
        | C1Ok nt1 tail1 =>
          let y1 := match nt1 with TagC => y + 2 | Tag0 => y - 1 | _ => y end in
          match carry1Fast tail1 with
          | C1None _ => None
          | C1Ok nt2 tail2 =>
            let y2 := match nt2 with TagC => y1 + 5 | Tag0 => y1 + 2 | _ => y1 + 3 end in
            Some (BSt M4 [Ia1] (Ic0 :: Iz (curX - 6) :: Ic0 :: Iz 4 :: Ic0 :: Iz y2 :: tail2) pf')
          end
        end
      end
    else None
  | Ic1 :: Iz y :: tail =>
    if (8 <=? curA) && (8 <=? curX) && (8 <=? y) then
      match decV1ShiftBump pf with
      | None => None
      | Some pf2 =>
        match carry1Fast tail with
        | C1None _ => None
        | C1Ok nt tail' =>
          let yNew := match nt with TagC => y + 2 | Tag0 => y - 1 | _ => y end in
          fusedS0 256%nat (curA - 2) (curV + 2) (curX - 2) 1 yNew tail' pf2
        end
      end
    else None
  | _ => None
  end.

Fixpoint fusedM4A1 (fuel : nat) (curA curV curX : N) (r : list Item) (pf : Pref) : option BState :=
  match fuel with
  | O => None
  | S fuel' => fusedM4A1_step (fusedM4A1 fuel') curA curV curX r pf
  end.

Definition fusedLoop_step (ih : N -> N -> N -> list Item -> Pref -> BState)
    (a b0 x : N) (rRest : list Item) (pf : Pref) : BState :=
  match pf with
  | mkPref (_ :: _) rem =>
    if (3 <=? rem) && (8 <=? a) && (2 <=? b0) && (8 <=? x) then
      match fusedM4A1 128%nat (a - 2) (b0 + 2) x rRest (shiftBumpV1 pf) with
      | Some (BSt M4 [Ia1] (Ic0 :: Iz a' :: Ic0 :: Iz b' :: Ic0 :: Iz x' :: r') pf') =>
        ih a' b' x' r' pf'
      | Some s => s
      | None => BSt M4 [Ia1] (Ic0 :: Iz a :: Ic0 :: Iz b0 :: Ic0 :: Iz x :: rRest) pf
      end
    else BSt M4 [Ia1] (Ic0 :: Iz a :: Ic0 :: Iz b0 :: Ic0 :: Iz x :: rRest) pf
  | _ => BSt M4 [Ia1] (Ic0 :: Iz a :: Ic0 :: Iz b0 :: Ic0 :: Iz x :: rRest) pf
  end.

Fixpoint fusedLoop (fuel : nat) (a b0 x : N) (rRest : list Item) (pf : Pref) : BState :=
  match fuel with
  | O => BSt M4 [Ia1] (Ic0 :: Iz a :: Ic0 :: Iz b0 :: Ic0 :: Iz x :: rRest) pf
  | S fuel' => fusedLoop_step (fusedLoop fuel') a b0 x rRest pf
  end.

Definition stepFastCoreV6 (m : Mode) (l r : list Item) (pf : Pref) : BState :=
  match m with
  | M2 =>
    match l with
    | Ic1 :: la => runM2Own la r pf false
    | _ => stepCore M2 l r pf
    end
  | M4 =>
    match l with
    | [Ia1] =>
      match pf with
      | mkPref (_ :: _) rem =>
        if rem =? 0 then
          match drainPFOwn r pf with
          | mkDRes dr dpf true => BSt M4 [Ia1] dr dpf
          | mkDRes dr dpf false => stepCore M4 [Ia1] dr dpf
          end
        else
          let tryFused : option BState :=
            if 3 <=? rem then
              match r with
              | Ic0 :: Iz a :: Ic0 :: Iz b :: Ic0 :: Iz x :: rRest =>
                if (8 <=? a) && (2 <=? b) && (8 <=? x) then
                  fusedM4A1 128%nat (a - 2) (b + 2) x rRest (shiftBumpV1 pf)
                else None
              | _ => None
              end
            else None in
          match tryFused with
          | Some (BSt M4 [Ia1] (Ic0 :: Iz a' :: Ic0 :: Iz b' :: Ic0 :: Iz x' :: r') pf') =>
            fusedLoop fuel4096 a' b' x' r' pf'
          | Some s => s
          | None =>
            match drainPFOwn r pf with
            | mkDRes dr dpf did =>
              match dpf with
              | mkPref (PE u0 v0 ds0 _ :: ps) drem =>
                if 1 <=? drem then
                  let after_dr (r0 : list Item) :=
                    if notZHead r0 then
                      let pfR := popPrefHead ds0 ps in
                      runM2Own [Iz (v0 + 3); Ia1; Iz (u0 - 2); Ia1] r0 (shiftPref pfR) true
                    else if did then BSt M4 [Ia1] r0 dpf
                    else stepCore M4 [Ia1] r0 dpf in
                  match dr with
                  | Ic0 :: Iz ap0 :: Ic0 :: Iz b0 :: rRest =>
                    if 2 <=? ap0 then
                      runM2Own [Iz (b0 + 2); Ia1; Iz (ap0 - 2); Ia1] rRest (shiftBumpV1 dpf) true
                    else after_dr dr
                  | r0 => after_dr r0
                  end
                else if did then BSt M4 [Ia1] dr dpf
                else stepCore M4 [Ia1] dr dpf
              | _ => if did then BSt M4 [Ia1] dr dpf else stepCore M4 [Ia1] dr dpf
              end
            end
          end
      | _ => stepCore M4 [Ia1] r pf
      end
    | [Iz z0] =>
      if z0 =? 0 then
        match pf with
        | mkPref [] _ =>
          match r with
          | Ic0 :: Iz u0 :: Ic0 :: Iz b0 :: rRest =>
            let b2 := b0 + 2 in
            if u0 =? 0 then runM2Own [Iz b2; It0 0] rRest pf true
            else if u0 =? 1 then runM2Own [Iz b2; Ia1; Ia1] rRest pf true
            else runM2Own [Iz b2; Ia1; Iz (u0 - 2); Ia1] rRest pf true
          | _ => stepCore M4 [Iz 0] r pf
          end
        | _ => stepCore M4 [Iz 0] r pf
        end
      else stepCore M4 l r pf
    | Ia1 :: Ic0 :: Iz x :: lRest => runM2Own (Ia1 :: Iz x :: lRest) r pf true
    | It0 d :: L2 =>
      if d =? 0 then finishOwn L2 (Ic0 :: r) pf
      else if d =? 1 then finishOwn L2 (Ic1 :: r) pf
      else finishOwn L2 (It2 (d - 2) :: r) pf
    | Ia1 :: Ia1 :: L2 => finishOwn L2 (Ic0 :: pushZPlus 0 r) pf
    | Ia1 :: It0 d :: L2 =>
      if d =? 0 then finishOwn L2 (Ic1 :: pushZPlus 0 r) pf
      else finishOwn L2 (It2 (d - 1) :: pushZPlus 0 r) pf
    | Ia1 :: Iz x0 :: Ia1 :: L2 => finishOwn L2 (Ic0 :: pushZPlus (x0 + 1) r) pf
    | Ia1 :: Iz x0 :: It0 d :: L2 =>
      if d =? 0 then finishOwn L2 (Ic1 :: pushZPlus (x0 + 1) r) pf
      else finishOwn L2 (It2 (d - 1) :: pushZPlus (x0 + 1) r) pf
    | _ => stepCore M4 l r pf
    end
  | _ => stepCore m l r pf
  end.

Definition stepB (s : BState) : BState :=
  match s with
  | BInit0 => BSt M4 [Iz 0] [] emptyPref
  | BSt m l r pf => stepFastCoreV6 m l r pf
  | BHalt => BHalt
  end.

Fixpoint iter_pos {A : Type} (f : A -> A) (p : positive) (x : A) : A :=
  match p with
  | xH => f x
  | xO p' => iter_pos f p' (iter_pos f p' x)
  | xI p' => f (iter_pos f p' (iter_pos f p' x))
  end.

Definition runB_N (n : N) (s : BState) : BState :=
  match n with
  | N0 => s
  | Npos p => iter_pos stepB p s
  end.

Definition is_halt_bstate (s : BState) : bool :=
  match s with BHalt => true | _ => false end.

Definition tm : TM := TM_from_str "1RB0LA_0LC0RD_0RE1LA_0RC1LB_1LE0LF_1RD---"%string.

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
Lemma tm_F1 : tm (F, S1) = None. Proof. reflexivity. Qed.

(* ===== Fast Arithmetic Equivalence Lemmas ===== *)

Lemma mul3_eq (n : N) : mul3 n = 3 * n.
Proof. unfold mul3. rewrite N.double_spec. lia. Qed.

Lemma mul5_eq (n : N) : mul5 n = 5 * n.
Proof. unfold mul5. rewrite !N.double_spec. lia. Qed.

Lemma mul6_eq (n : N) : mul6 n = 6 * n.
Proof. unfold mul6. rewrite !N.double_spec. lia. Qed.

Lemma q4_0_eq (q : N) : q4_0 q = 4 * q.
Proof. destruct q; simpl; lia. Qed.

Lemma q4_1_eq (q : N) : q4_1 q = 4 * q + 1.
Proof. destruct q; simpl; lia. Qed.

Lemma q4_2_eq (q : N) : q4_2 q = 4 * q + 2.
Proof. destruct q; simpl; lia. Qed.

Lemma q4_3_eq (q : N) : q4_3 q = 4 * q + 3.
Proof. destruct q; simpl; lia. Qed.

Lemma rem3_N_lt (r : Rem3) : rem3_N r < 3.
Proof. destruct r; simpl; lia. Qed.

Lemma Npos_xIxI (p : positive) : Npos (xI (xI p)) = 4 * Npos p + 3. Proof. reflexivity. Qed.
Lemma Npos_xIxO (p : positive) : Npos (xI (xO p)) = 4 * Npos p + 1. Proof. reflexivity. Qed.
Lemma Npos_xOxI (p : positive) : Npos (xO (xI p)) = 4 * Npos p + 2. Proof. reflexivity. Qed.
Lemma Npos_xOxO (p : positive) : Npos (xO (xO p)) = 4 * Npos p. Proof. reflexivity. Qed.

(* Strong induction on positive bit-length *)
Lemma divmod3_pos_spec_aux : forall (n : nat) (p : positive),
  (Pos.size_nat p <= n)%nat ->
  let '(q, r) := divmod3_pos p in
  Npos p = 3 * q + rem3_N r.
Proof.
  induction n as [| n IH]; intros p Hsz.
  - destruct p; simpl in Hsz; lia.
  - destruct p as [p1 | p1 |].
    + destruct p1 as [p2 | p2 |].
      * simpl in Hsz. cbn [divmod3_pos].
        specialize (IH p2 ltac:(lia)).
        destruct (divmod3_pos p2) as [q r].
        destruct r; cbv iota in *; cbn [rem3_N] in *; try change (q4_0 q) with (4 * q); rewrite Npos_xIxI, ?q4_1_eq, ?q4_2_eq, ?q4_3_eq; lia.
      * simpl in Hsz. cbn [divmod3_pos].
        specialize (IH p2 ltac:(lia)).
        destruct (divmod3_pos p2) as [q r].
        destruct r; cbv iota in *; cbn [rem3_N] in *; try change (q4_0 q) with (4 * q); rewrite Npos_xIxO, ?q4_1_eq, ?q4_2_eq, ?q4_3_eq; lia.
      * reflexivity.
    + destruct p1 as [p2 | p2 |].
      * simpl in Hsz. cbn [divmod3_pos].
        specialize (IH p2 ltac:(lia)).
        destruct (divmod3_pos p2) as [q r].
        destruct r; cbv iota in *; cbn [rem3_N] in *; try change (q4_0 q) with (4 * q); rewrite Npos_xOxI, ?q4_1_eq, ?q4_2_eq, ?q4_3_eq; lia.
      * simpl in Hsz. cbn [divmod3_pos].
        specialize (IH p2 ltac:(lia)).
        destruct (divmod3_pos p2) as [q r].
        destruct r; cbv iota in *; cbn [rem3_N] in *; try change (q4_0 q) with (4 * q); rewrite Npos_xOxO, ?q4_1_eq, ?q4_2_eq, ?q4_3_eq; lia.
      * reflexivity.
    + reflexivity.
Qed.

Lemma divmod3_spec (n : N) :
  let '(q, r) := divmod3 n in
  n = 3 * q + rem3_N r /\ q = n / 3 /\ rem3_N r = n mod 3.
Proof.
  destruct n as [| p].
  - simpl. repeat split; reflexivity.
  - pose proof (divmod3_pos_spec_aux (Pos.size_nat p) p (le_n _)) as H.
    cbn [divmod3]. destruct (divmod3_pos p) as [q r].
    pose proof (rem3_N_lt r).
    repeat split; [exact H | |].
    + apply N.div_unique with (r := rem3_N r); [lia | lia].
    + apply N.mod_unique with (q := q); [lia | lia].
Qed.

Lemma divmod3_fst (n : N) : fst (divmod3 n) = n / 3.
Proof.
  pose proof (divmod3_spec n) as H.
  destruct (divmod3 n) as [q r]. simpl. lia.
Qed.

Lemma divmod3_snd (n : N) : rem3_N (snd (divmod3 n)) = n mod 3.
Proof.
  pose proof (divmod3_spec n) as H.
  destruct (divmod3 n) as [q r]. simpl. lia.
Qed.

Lemma div3_eq (n : N) : div3 n = n / 3.
Proof. unfold div3. apply divmod3_fst. Qed.

Lemma mod3Tag_divmod3 (n : N) :
  mod3Tag (snd (divmod3 n)) =
  if (n mod 3) =? 0 then Tag0 else if (n mod 3) =? 1 then Tag1 else Tag2.
Proof.
  pose proof (divmod3_snd n) as H.
  destruct (snd (divmod3 n)); simpl in H; rewrite <- H; reflexivity.
Qed.

Lemma negDw_eq_div (t : SepTag) (n : N) :
  negDw t n =
  match t with
  | TagC | Tag1 => n / 3
  | TagT | Tag2 => (n + 1) / 3
  | Tag0 => (n + 2) / 3
  end.
Proof. destruct t; simpl; apply div3_eq. Qed.

Lemma outCnt0_eq_div (n : N) :
  outCnt0 n = 2 * (n / 3) + (if (n mod 3) =? 2 then 1 else 0).
Proof.
  unfold outCnt0. pose proof (divmod3_spec n) as H.
  destruct (divmod3 n) as [q r].
  destruct H as [_ [Hq Hr]]. rewrite <- Hq, <- Hr.
  destruct r; rewrite ?N.double_spec, ?N.succ_double_spec; simpl; lia.
Qed.

Lemma invOut0_eq_div (a : N) :
  invOut0 a = 3 * (a / 2) + (if (a mod 2) =? 1 then 2 else 1).
Proof.
  unfold invOut0. rewrite mul3_eq, N.div2_div.
  destruct a as [| [p|p|]]; try reflexivity.
  - assert (H : Npos (xI p) mod 2 = 1).
    { symmetry. apply N.mod_unique with (q := Npos p); [lia | replace (Npos (xI p)) with (2 * Npos p + 1) by (destruct p; reflexivity); lia]. }
    simpl N.odd. rewrite H. reflexivity.
  - assert (H : Npos (xO p) mod 2 = 0).
    { symmetry. apply N.mod_unique with (q := Npos p); [lia | replace (Npos (xO p)) with (2 * Npos p) by reflexivity; lia]. }
    simpl N.odd. rewrite H. reflexivity.
Qed.

Lemma localAdd0_eq_div (n : N) :
  localAdd0 n = 2 * (n / 3).
Proof. unfold localAdd0. rewrite N.double_spec, div3_eq. reflexivity. Qed.

Lemma div3_from_eq (a q r : N) (Heq : a = 3 * q + r) (Hr : r < 3) : a / 3 = q.
Proof.
  symmetry. apply N.div_unique with (r := r); [exact Hr |]. lia.
Qed.

Lemma tagPosNeg_eq (t : SepTag) (n : N) :
  tagPosNeg t n = (tagAfter t n, posDw t n, negDw t n).
Proof.
  destruct t; unfold tagPosNeg, tagAfter, posDw, negDw; rewrite !div3_eq.
  - destruct n as [| [p'|p'|]].
    + reflexivity.
    + assert (H0 : (Npos (xI p') =? 0) = false) by reflexivity.
      assert (H1 : (Npos (xI p') =? 1) = false) by reflexivity.
      assert (Hge : 1 <=? Npos (xI p') = true) by (apply N.leb_le; lia).
      rewrite H0, H1, Hge.
      pose proof (divmod3_spec (Npos (xI p') - 2)) as H.
      destruct (divmod3 (Npos (xI p') - 2)) as [q r]. destruct H as [Heq _].
      assert (Hpos : 2 <= Npos (xI p')) by (replace (Npos (xI p')) with (2 * Npos p' + 1) by (destruct p'; reflexivity); lia).
      destruct r; cbn [rem3_N snd mod3Tag] in *;
        f_equal; f_equal; symmetry;
        [ apply (div3_from_eq _ q 2) | apply (div3_from_eq _ (N.succ q) 0) | apply (div3_from_eq _ (N.succ q) 1) ]; lia.
    + assert (H0 : (Npos (xO p') =? 0) = false) by reflexivity.
      assert (H1 : (Npos (xO p') =? 1) = false) by reflexivity.
      assert (Hge : 1 <=? Npos (xO p') = true) by (apply N.leb_le; lia).
      rewrite H0, H1, Hge.
      pose proof (divmod3_spec (Npos (xO p') - 2)) as H.
      destruct (divmod3 (Npos (xO p') - 2)) as [q r]. destruct H as [Heq _].
      assert (Hpos : 2 <= Npos (xO p')) by (replace (Npos (xO p')) with (2 * Npos p') by reflexivity; lia).
      destruct r; cbn [rem3_N snd mod3Tag] in *;
        f_equal; f_equal; symmetry;
        [ apply (div3_from_eq _ q 2) | apply (div3_from_eq _ (N.succ q) 0) | apply (div3_from_eq _ (N.succ q) 1) ]; lia.
    + reflexivity.
  - destruct n as [| p].
    + reflexivity.
    + assert (H0 : (Npos p =? 0) = false) by reflexivity.
      rewrite H0. replace (N.pred (Npos p)) with (Npos p - 1) by lia.
      pose proof (divmod3_spec (Npos p - 1)) as H.
      destruct (divmod3 (Npos p - 1)) as [q r]. destruct H as [Heq _].
      assert (Hpos : 1 <= Npos p) by lia.
      destruct r; cbn [rem3_N snd mod3Tag] in *;
        f_equal; f_equal; symmetry;
        [ apply (div3_from_eq _ q 2) | apply (div3_from_eq _ (N.succ q) 0) | apply (div3_from_eq _ (N.succ q) 1) ]; lia.
  - pose proof (divmod3_spec n) as H.
    destruct (divmod3 n) as [q r]. destruct H as [Heq _].
    destruct r; cbn [rem3_N snd mod3Tag] in *;
      f_equal; f_equal; symmetry;
      [ apply (div3_from_eq _ q 2) | apply (div3_from_eq _ (N.succ q) 0) | apply (div3_from_eq _ (N.succ q) 1) ]; lia.
  - pose proof (divmod3_spec n) as H1.
    pose proof (divmod3_spec (n + 1)) as H2.
    destruct (divmod3 n) as [q1 r1], (divmod3 (n + 1)) as [q2 r2].
    destruct H1 as [Heq1 [Hq1 _]], H2 as [Heq2 _].
    rewrite <- Hq1.
    destruct r1, r2; cbn [rem3_N snd mod3Tag] in *; try lia; reflexivity.
  - pose proof (divmod3_spec n) as H1.
    pose proof (divmod3_spec (n + 2)) as H2.
    destruct (divmod3 n) as [q1 r1], (divmod3 (n + 2)) as [q2 r2].
    destruct H1 as [Heq1 _], H2 as [Heq2 _].
    destruct r1, r2; cbn [rem3_N snd mod3Tag] in *; try lia;
      f_equal; f_equal; symmetry;
      [ apply (div3_from_eq _ q1 1) | apply (div3_from_eq _ q1 2) | apply (div3_from_eq _ (N.succ q1) 0) ]; lia.
Qed.

Lemma flushInfo_eq (t : SepTag) (k : N) (hk : 1 <= k) :
  flushInfo t k = (outCnt t k, localAdd t k, tagAfter t k).
Proof.
  destruct t; unfold flushInfo, outCnt, localAdd, tagAfter.
  - destruct (N.eqb_spec k 1) as [-> | Hne].
    + reflexivity.
    + assert (H1 : (k <=? 1) = false) by (apply N.leb_gt; lia).
      assert (H0 : (k =? 0) = false) by (apply N.eqb_neq; lia).
      rewrite H1, H0.
      unfold outCnt0, localAdd0. rewrite div3_eq.
      pose proof (divmod3_spec (k - 2)) as H.
      destruct (divmod3 (k - 2)) as [q r]. destruct H as [Heq [Hq _]]. rewrite <- Hq.
      destruct r; cbn [rem3_N snd mod3Tag] in *; rewrite ?N.double_spec, ?N.succ_double_spec;
        f_equal; f_equal; lia.
  - assert (H0 : (k =? 0) = false) by (apply N.eqb_neq; lia).
    rewrite H0. replace (N.pred k) with (k - 1) by lia.
    unfold outCnt0, localAdd0. rewrite div3_eq.
    pose proof (divmod3_spec (k - 1)) as H.
    destruct (divmod3 (k - 1)) as [q r]. destruct H as [Heq [Hq _]]. rewrite <- Hq.
    destruct r; cbn [rem3_N snd mod3Tag] in *; rewrite ?N.double_spec, ?N.succ_double_spec;
      f_equal; f_equal; lia.
  - unfold outCnt0, localAdd0. rewrite div3_eq.
    pose proof (divmod3_spec k) as H.
    destruct (divmod3 k) as [q r]. destruct H as [Heq [Hq _]]. rewrite <- Hq.
    destruct r; cbn [rem3_N snd mod3Tag] in *; rewrite ?N.double_spec, ?N.succ_double_spec;
      f_equal; f_equal; lia.
  - assert (H0 : (k =? 0) = false) by (apply N.eqb_neq; lia).
    destruct (N.eqb_spec k 1) as [-> | Hne].
    + reflexivity.
    + assert (H1 : (k <=? 1) = false) by (apply N.leb_gt; lia).
      rewrite H0, H1.
      unfold outCnt0, localAdd0. rewrite div3_eq.
      pose proof (divmod3_spec (k - 2)) as H1'.
      pose proof (divmod3_spec (k + 1)) as H2'.
      destruct (divmod3 (k - 2)) as [q1 r1], (divmod3 (k + 1)) as [q2 r2].
      destruct H1' as [Heq1 [Hq1 _]], H2' as [Heq2 _].
      rewrite <- Hq1.
      destruct r1, r2; cbn [rem3_N snd mod3Tag] in *; rewrite ?N.double_spec, ?N.succ_double_spec;
        try lia; f_equal; f_equal; lia.
  - assert (H0 : (k =? 0) = false) by (apply N.eqb_neq; lia).
    rewrite H0. replace (N.pred k) with (k - 1) by lia.
    unfold outCnt0, localAdd0. rewrite div3_eq.
    pose proof (divmod3_spec (k - 1)) as H1'.
    pose proof (divmod3_spec (k + 2)) as H2'.
    destruct (divmod3 (k - 1)) as [q1 r1], (divmod3 (k + 2)) as [q2 r2].
    destruct H1' as [Heq1 [Hq1 _]], H2' as [Heq2 _].
    rewrite <- Hq1.
    destruct r1, r2; cbn [rem3_N snd mod3Tag] in *; rewrite ?N.double_spec, ?N.succ_double_spec;
      try lia; f_equal; f_equal; lia.
Qed.

(* ===== Tape / Stream / Stack Encoding ===== *)

Lemma z00 : Cons S0 (const S0) = const S0.
Proof. symmetry. apply const_unfold. Qed.

Lemma zDh : hd (const S0) = S0.
Proof. reflexivity. Qed.

Lemma zDt : tl (const S0) = const S0.
Proof. reflexivity. Qed.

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

Lemma repBit_add (b : Sym) (a c : N) (u : side) :
  repBit b (a + c) u = repBit b a (repBit b c u).
Proof.
  unfold repBit. rewrite N2Nat.inj_add.
  induction (N.to_nat a) as [| k IH]; simpl; [reflexivity | f_equal; exact IH].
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

Lemma encodeMode_congr_l (m : Mode) {l1 l2 : list Item} (r : list Item)
    (hl : encStack l1 = encStack l2) :
  encodeMode m l1 r = encodeMode m l2 r.
Proof. destruct m; simpl; rewrite hl; reflexivity. Qed.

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

(* ===== Pref Expansion & ValidPref ===== *)

Fixpoint expandPrefAux (dAcc : N) (es : list PrefEntry) : list Item :=
  match es with
  | [] => []
  | PE u v ds _ :: ps =>
    Iz (v + 2 * dAcc) :: Ia1 :: Iz (u - 2 * dAcc) :: Ia1 :: expandPrefAux (dAcc + ds) ps
  end.

Inductive PrefListWF : N -> list PrefEntry -> N -> Prop :=
| PLWF_nil (dAcc : N) : PrefListWF dAcc [] 0
| PLWF_cons {dAcc u v ds mr tlRem : N} {ps : list PrefEntry} :
    2 * dAcc <= u ->
    match ps with
    | [] => mr = u / 2
    | _ :: _ => dAcc + ds <= tlRem /\ mr = N.min (u / 2) (tlRem - ds)
    end ->
    PrefListWF (dAcc + ds) ps tlRem ->
    PrefListWF dAcc (PE u v ds mr :: ps) mr.

Definition ValidPref (pf : Pref) : Prop :=
  PrefListWF 0 (pf_entries pf) (pf_rem pf).

Lemma validPref_empty : ValidPref emptyPref.
Proof. apply PLWF_nil. Qed.

Lemma validPref_nil_eq_empty (pf : Pref) (hvp : ValidPref pf) (he : pf_entries pf = []) :
  pf = emptyPref.
Proof.
  destruct pf as [es rem]. unfold ValidPref in hvp. simpl in *. subst es.
  inversion hvp. reflexivity.
Qed.

Lemma validPref_push (u v : N) (pf : Pref) (hvp : ValidPref pf) :
  ValidPref (pushPref u v pf).
Proof.
  destruct pf as [es rem]. unfold ValidPref in *. simpl in *.
  unfold pushPref. rewrite N.div2_div.
  destruct es as [| e tl].
  - inversion hvp; subst.
    eapply (PLWF_cons (tlRem := 0)); [lia | reflexivity | apply PLWF_nil].
  - eapply (PLWF_cons (tlRem := rem)); [lia | split; lia |].
    rewrite N.add_0_r. exact hvp.
Qed.

Lemma expand_popPrefHead (ds : N) (ps : list PrefEntry) :
  expandPrefAux 0 (pf_entries (popPrefHead ds ps)) = expandPrefAux ds ps.
Proof.
  destruct ps as [| [u2 v2 ds2 mr2] ps2]; [reflexivity |].
  simpl. rewrite N.double_spec, ?N.sub_0_r, ?N.add_0_r, ?N.add_0_l.
  reflexivity.
Qed.

Lemma min_sub_dist (a b c : N) : N.min a b - c = N.min (a - c) (b - c).
Proof. lia. Qed.

Lemma div2_sub_2k (u k : N) (h : 2 * k <= u) : (u - 2 * k) / 2 = u / 2 - k.
Proof.
  pose proof (N.div_mod u 2 ltac:(lia)) as Hm.
  pose proof (N.mod_upper_bound u 2 ltac:(lia)) as Hb.
  symmetry. apply N.div_unique with (r := u mod 2); [exact Hb | lia].
Qed.

Lemma validPref_popPrefHead_raw (u v ds mr rem : N) (ps : list PrefEntry)
    (hvp : ValidPref (mkPref (PE u v ds mr :: ps) rem)) :
  ValidPref (popPrefHead ds ps).
Proof.
  unfold ValidPref in *. simpl in hvp.
  inversion hvp as [| ? ? ? ? ? tlRem ? H2d Hmr Htl]; subst.
  destruct ps as [| [u2 v2 ds2 mr2] ps2].
  - apply PLWF_nil.
  - destruct Hmr as [Hds_le _]. rewrite N.add_0_l in Htl, Hds_le.
    inversion Htl as [| ? ? ? ? ? tlRem0 ? H2d2 Hmr2 Htl2]; subst.
    unfold popPrefHead. simpl. rewrite N.double_spec.
    destruct ps2 as [| hd3 ps3].
    + eapply (PLWF_cons (tlRem := tlRem0)); [lia | |].
      * rewrite (div2_sub_2k u2 ds H2d2). lia.
      * rewrite N.add_0_l. exact Htl2.
    + destruct Hmr2 as [Hds2 Hmr2].
      eapply (PLWF_cons (tlRem := tlRem0)); [lia | |].
      * split; [lia |].
        rewrite Hmr2, min_sub_dist, (div2_sub_2k u2 ds H2d2).
        replace (tlRem0 - ds2 - ds) with (tlRem0 - (ds + ds2)) by lia.
        reflexivity.
      * rewrite N.add_0_l. exact Htl2.
Qed.

Lemma validPref_popPrefHead {pf : Pref} {u v ds mr : N} {ps : list PrefEntry}
    (hvp : ValidPref pf) (hent : pf_entries pf = PE u v ds mr :: ps) :
  ValidPref (popPrefHead ds ps).
Proof.
  destruct pf as [es rem]. simpl in hent. subst es.
  eapply validPref_popPrefHead_raw. exact hvp.
Qed.

Lemma div2_le_half (u : N) : 2 * (u / 2) <= u.
Proof. apply N.Div0.mul_div_le. Qed.

Lemma prefListWF_shift_tail :
  forall (ps : list PrefEntry) (dAcc rem : N),
    PrefListWF dAcc ps rem ->
    (ps = [] \/ dAcc + 1 <= rem) ->
    PrefListWF (dAcc + 1) ps rem.
Proof.
  induction ps as [| [u v ds mr] ps IH]; intros dAcc rem hwf hge.
  - inversion hwf; subst. apply PLWF_nil.
  - inversion hwf as [| ? ? ? ? ? tlRem ? H2d Hmr Htl]; subst.
    assert (Hge1 : dAcc + 1 <= rem) by (destruct hge as [H | H]; [discriminate | exact H]).
    pose proof (div2_le_half u).
    destruct ps as [| hd2 tl2].
    + simpl in Hmr.
      eapply (PLWF_cons (tlRem := tlRem)); [lia | exact Hmr |].
      replace (dAcc + 1 + ds) with ((dAcc + ds) + 1) by lia.
      apply IH; [exact Htl | left; reflexivity].
    + destruct Hmr as [Hds Hmr].
      eapply (PLWF_cons (tlRem := tlRem)); [lia | |].
      * split; [lia | exact Hmr].
      * replace (dAcc + 1 + ds) with ((dAcc + ds) + 1) by lia.
        apply IH; [exact Htl | right; lia].
Qed.

Lemma validPref_shift {pf : Pref} (hvp : ValidPref pf)
    (hge : pf_entries pf = [] \/ 1 <= pf_rem pf) :
  ValidPref (shiftPref pf) /\
  expandPrefAux 0 (pf_entries (shiftPref pf)) = expandPrefAux 1 (pf_entries pf).
Proof.
  destruct pf as [es rem]. unfold ValidPref in *. simpl in *.
  destruct es as [| [u v ds mr] ps].
  - split; [apply PLWF_nil | reflexivity].
  - assert (Hrem1 : 1 <= rem) by (destruct hge as [H | H]; [discriminate | exact H]).
    inversion hvp as [| ? ? ? ? ? tlRem ? H2d Hmr Htl]; subst.
    pose proof (div2_le_half u).
    assert (Hwf_tl : PrefListWF ((0 + ds) + 1) ps tlRem).
    { apply prefListWF_shift_tail; [exact Htl |].
      destruct ps as [| hd2 tl2]; [left; reflexivity | right; lia]. }
    split.
    + cbn [shiftPref pf_entries pf_rem]. destruct ps as [| hd2 tl2].
      * replace (u - 2) with (u - 2 * 1) by lia.
        eapply (PLWF_cons (tlRem := tlRem)); [lia | |].
        -- rewrite (div2_sub_2k u 1 ltac:(lia)). lia.
        -- replace (0 + (ds + 1)) with (0 + ds + 1) by lia. exact Hwf_tl.
      * destruct Hmr as [Hds Hmr].
        eapply (PLWF_cons (tlRem := tlRem)); [lia | |].
        -- split; [lia |].
           rewrite Hmr, min_sub_dist.
           replace (u - 2) with (u - 2 * 1) by lia.
           rewrite (div2_sub_2k u 1 ltac:(lia)).
           replace (tlRem - ds - 1) with (tlRem - (ds + 1)) by lia.
           reflexivity.
        -- replace (0 + (ds + 1)) with (0 + ds + 1) by lia. exact Hwf_tl.
    + simpl. rewrite ?N.mul_0_r, ?N.sub_0_r, ?N.add_0_r, ?N.mul_1_r, ?N.add_0_l.
      replace (ds + 1) with (1 + ds) by lia. reflexivity.
Qed.

Lemma prefListWF_shiftHeadV (u v ds mr rem v' : N) (ps : list PrefEntry)
    (hwf : PrefListWF 0 (PE u v ds mr :: ps) rem) :
  PrefListWF 0 (PE u v' ds mr :: ps) rem.
Proof.
  inversion hwf; subst.
  eapply PLWF_cons; eassumption.
Qed.

Lemma validPref_decV1 {pf : Pref} {u v ds mr : N} {ps : list PrefEntry}
    (hvp : ValidPref pf) (hent : pf_entries pf = PE u v ds mr :: ps) :
  ValidPref (decV1Pref pf).
Proof.
  destruct pf as [es rem]. unfold ValidPref in *. simpl in *.
  subst es. eapply prefListWF_shiftHeadV. exact hvp.
Qed.

Lemma validPref_bumpV2 {pf : Pref} {u v ds mr : N} {ps : list PrefEntry}
    (hvp : ValidPref pf) (hent : pf_entries pf = PE u v ds mr :: ps) :
  ValidPref (bumpV2Pref pf).
Proof.
  destruct pf as [es rem]. unfold ValidPref in *. simpl in *.
  subst es. eapply prefListWF_shiftHeadV. exact hvp.
Qed.

Lemma pushOrKeepRest_spec (lAfterC1 : list Item) (pf : Pref) (hvp : ValidPref pf) :
  ValidPref (snd (pushOrKeepRest lAfterC1 pf)) /\
  fst (pushOrKeepRest lAfterC1 pf) ++ expandPrefAux 0 (pf_entries (snd (pushOrKeepRest lAfterC1 pf))) =
  lAfterC1 ++ expandPrefAux 0 (pf_entries pf).
Proof.
  unfold pushOrKeepRest.
  destruct lAfterC1 as [| x1 l1]; [split; [exact hvp | reflexivity] |].
  destruct x1; try (split; [exact hvp | reflexivity]).
  destruct l1 as [| x2 l2]; [split; [exact hvp | reflexivity] |].
  destruct x2; try (split; [exact hvp | reflexivity]).
  destruct l2 as [| x3 l3]; [split; [exact hvp | reflexivity] |].
  destruct x3; try (split; [exact hvp | reflexivity]).
  destruct l3 as [| x4 l4]; [split; [exact hvp | reflexivity] |].
  destruct x4; try (split; [exact hvp | reflexivity]).
  destruct l4 as [| x5 l5]; [| split; [exact hvp | reflexivity]].
  split; [apply validPref_push; exact hvp |].
  destruct pf as [[| e tl] rem]; simpl; rewrite ?N.mul_0_r, ?N.sub_0_r, ?N.add_0_r; reflexivity.
Qed.

Lemma pushOrKeepM1_spec (ap0 : N) (lAfterC1 : list Item) (pf : Pref) (hvp : ValidPref pf) :
  ValidPref (snd (pushOrKeepM1 ap0 lAfterC1 pf)) /\
  fst (pushOrKeepM1 ap0 lAfterC1 pf) ++ expandPrefAux 0 (pf_entries (snd (pushOrKeepM1 ap0 lAfterC1 pf))) =
  Ic0 :: Iz ap0 :: Ic0 :: (lAfterC1 ++ expandPrefAux 0 (pf_entries pf)).
Proof.
  unfold pushOrKeepM1.
  destruct lAfterC1 as [| x1 l1]; [split; [exact hvp | reflexivity] |].
  destruct x1; try (split; [exact hvp | reflexivity]).
  destruct l1 as [| x2 l2]; [split; [exact hvp | reflexivity] |].
  destruct x2; try (split; [exact hvp | reflexivity]).
  destruct l2 as [| x3 l3]; [split; [exact hvp | reflexivity] |].
  destruct x3; try (split; [exact hvp | reflexivity]).
  destruct l3 as [| x4 l4]; [split; [exact hvp | reflexivity] |].
  destruct x4; try (split; [exact hvp | reflexivity]).
  destruct l4 as [| x5 l5]; [| split; [exact hvp | reflexivity]].
  split; [apply validPref_push; exact hvp |].
  destruct pf as [[| e tl] rem]; simpl; rewrite ?N.mul_0_r, ?N.sub_0_r, ?N.add_0_r; reflexivity.
Qed.

Lemma prefListWF_cons_u {d u v ds mr rem : N} {ps : list PrefEntry}
    (hwf : PrefListWF d (PE u v ds mr :: ps) rem) :
  2 * d <= u /\ rem = mr /\ 2 * mr <= u.
Proof.
  inversion hwf as [| ? ? ? ? ? tlRem ? H2d Hmr Htl]; subst.
  pose proof (div2_le_half u).
  destruct ps as [| hd tl]; simpl in Hmr; [lia | destruct Hmr; lia].
Qed.

Lemma prefListWF_cons2_u {u0 v0 ds0 mr0 u2 v2 ds2 mr2 rem : N} {ps2 : list PrefEntry}
    (hwf : PrefListWF 0 (PE u0 v0 ds0 mr0 :: PE u2 v2 ds2 mr2 :: ps2) rem) :
  ds0 <= mr2 /\ rem = N.min (u0 / 2) (mr2 - ds0) /\ 2 * ds0 <= u2 /\ 2 * mr2 <= u2.
Proof.
  inversion hwf as [| ? ? ? ? ? tlRem ? H2d Hmr Htl]; subst.
  destruct Hmr as [Hds Hmr].
  pose proof (prefListWF_cons_u Htl) as [H2d2 [Hrem2 H2m2]].
  subst tlRem. lia.
Qed.

Lemma validPref_head_bounds {pf : Pref} {u v ds mr : N} {ps : list PrefEntry}
    (hvp : ValidPref pf) (he : pf_entries pf = PE u v ds mr :: ps) :
  pf_rem pf = mr /\ 2 * mr <= u.
Proof.
  destruct pf as [es rem]. unfold ValidPref in hvp. simpl in *. subst es.
  pose proof (prefListWF_cons_u hvp) as [_ [Hr Hu]]. exact (conj Hr Hu).
Qed.

Lemma validPref_pop_fields {pf : Pref} {u v ds mr : N} {ps : list PrefEntry}
    (hvp : ValidPref pf) (he : pf_entries pf = PE u v ds mr :: ps) :
  let pfR := popPrefHead ds ps in
  ValidPref pfR /\
  (pf_entries pfR = [] \/ pf_rem pf <= pf_rem pfR) /\
  expandPrefAux 0 (pf_entries pfR) = expandPrefAux ds ps.
Proof.
  pose proof (validPref_popPrefHead hvp he) as HvpR.
  pose proof (expand_popPrefHead ds ps) as Hexp.
  destruct pf as [es rem]. unfold ValidPref in hvp. simpl in *. subst es.
  repeat split; [exact HvpR | | exact Hexp].
  inversion hvp as [| ? ? ? ? ? tlRem ? H2d Hmr Htl]; subst.
  destruct ps as [| [u2 v2 ds2 mr2] ps2].
  - left. reflexivity.
  - right. destruct Hmr as [Hds Hmr]. rewrite N.add_0_l in Htl, Hds.
    pose proof (prefListWF_cons_u Htl) as [_ [Hrem2 _]].
    subst tlRem. simpl. lia.
Qed.

(* ===== shiftPrefK and Derived Pref Lemmas ===== *)

Definition shiftPrefK (k : N) (pf : Pref) : Pref :=
  if k =? 0 then pf
  else
    match pf with
    | mkPref [] _ => emptyPref
    | mkPref (PE u v ds mr :: ps) _ =>
      mkPref (PE (u - 2 * k) (v + 2 * k) (ds + k) (mr - k) :: ps) (mr - k)
    end.

Lemma shiftPrefK_zero (pf : Pref) : shiftPrefK 0 pf = pf.
Proof. reflexivity. Qed.

Lemma shiftPrefK_nil (k : N) {pf : Pref} (hvp : ValidPref pf) (hnil : pf_entries pf = []) :
  shiftPrefK k pf = emptyPref.
Proof.
  pose proof (validPref_nil_eq_empty pf hvp hnil) as ->.
  unfold shiftPrefK. destruct (k =? 0); reflexivity.
Qed.

Lemma shiftPrefK_succ (k : N) {pf : Pref} (hvp : ValidPref pf)
    (hge : pf_entries pf = [] \/ k + 1 <= pf_rem pf) :
  shiftPrefK (k + 1) pf = shiftPref (shiftPrefK k pf).
Proof.
  destruct pf as [[| [u v ds mr] ps] rem].
  - unfold shiftPrefK.
    assert (Hk1 : (k + 1 =? 0) = false) by (apply N.eqb_neq; lia).
    rewrite Hk1. destruct (k =? 0); reflexivity.
  - assert (Hrem : k + 1 <= rem) by (destruct hge as [H|H]; [discriminate | exact H]).
    pose proof (validPref_head_bounds hvp eq_refl) as [Hrm H2u]. simpl in Hrm.
    unfold shiftPrefK.
    assert (Hk1 : (k + 1 =? 0) = false) by (apply N.eqb_neq; lia).
    rewrite Hk1.
    destruct (N.eqb_spec k 0) as [-> | Hk0].
    + reflexivity.
    + cbn [shiftPref]. f_equal; [f_equal; f_equal; lia | lia].
Qed.

Lemma shiftPrefK_valid (k : N) {pf : Pref} (hvp : ValidPref pf)
    (hge : pf_entries pf = [] \/ k <= pf_rem pf) :
  ValidPref (shiftPrefK k pf) /\
  pf_rem (shiftPrefK k pf) = pf_rem pf - k /\
  (pf_entries pf = [] -> pf_entries (shiftPrefK k pf) = []) /\
  (forall u v ds mr ps, pf_entries pf = PE u v ds mr :: ps ->
    pf_entries (shiftPrefK k pf) = PE (u - 2 * k) (v + 2 * k) (ds + k) (mr - k) :: ps).
Proof.
  assert (HvpK : ValidPref (shiftPrefK k pf)).
  { revert hge. induction k as [| k0 IH] using N.peano_ind; intro hge.
    - exact hvp.
    - replace (N.succ k0) with (k0 + 1) in * by lia.
      assert (Hge0 : pf_entries pf = [] \/ k0 <= pf_rem pf) by (destruct hge as [H|H]; [left; exact H | right; lia]).
      specialize (IH Hge0).
      rewrite shiftPrefK_succ; [| exact hvp | exact hge].
      apply validPref_shift; [exact IH |].
      destruct pf as [[| [u v ds mr] ps] rem]; simpl in *.
      + left. rewrite shiftPrefK_nil; [reflexivity | exact hvp | reflexivity].
      + right. destruct hge as [H|H]; [discriminate |].
        pose proof (validPref_head_bounds hvp eq_refl) as [Hrm _]. simpl in Hrm.
        unfold shiftPrefK. destruct (N.eqb_spec k0 0) as [->|Hk0]; simpl; lia. }
  repeat split; [exact HvpK | | |].
  - unfold shiftPrefK. destruct (N.eqb_spec k 0) as [-> | Hk0].
    + simpl. lia.
    + destruct pf as [[| [u v ds mr] ps] rem].
      * unfold ValidPref in hvp; simpl in hvp. inversion hvp; subst. simpl. lia.
      * pose proof (validPref_head_bounds hvp eq_refl) as [Hrm _]. simpl in *. lia.
  - intro Hnil. rewrite shiftPrefK_nil; [reflexivity | exact hvp | exact Hnil].
  - intros u v ds mr ps He. destruct pf as [es rem]. simpl in He. subst es.
    unfold shiftPrefK. destruct (N.eqb_spec k 0) as [-> | Hk0].
    + simpl. f_equal. f_equal; lia.
    + simpl. reflexivity.
Qed.

Lemma shiftPref_eq_shiftPrefK1 {pf : Pref} (hvp : ValidPref pf)
    (hge : pf_entries pf = [] \/ 1 <= pf_rem pf) :
  shiftPref pf = shiftPrefK 1 pf.
Proof. symmetry. apply (shiftPrefK_succ 0 hvp hge). Qed.

Lemma shiftPrefK_add (a b : N) {pf : Pref} (hvp : ValidPref pf)
    (hge : pf_entries pf = [] \/ a + b <= pf_rem pf) :
  shiftPrefK b (shiftPrefK a pf) = shiftPrefK (a + b) pf.
Proof.
  revert hge. induction b as [| b0 IH] using N.peano_ind; intro hge.
  - rewrite N.add_0_r. reflexivity.
  - replace (N.succ b0) with (b0 + 1) in * by lia.
    assert (Hge_a : pf_entries pf = [] \/ a <= pf_rem pf) by (destruct hge as [H|H]; [left; exact H | right; lia]).
    assert (Hge_ab : pf_entries pf = [] \/ a + b0 <= pf_rem pf) by (destruct hge as [H|H]; [left; exact H | right; lia]).
    pose proof (shiftPrefK_valid a hvp Hge_a) as [HvpA [HremA [HnilA _]]].
    assert (Hge_b1 : pf_entries (shiftPrefK a pf) = [] \/ b0 + 1 <= pf_rem (shiftPrefK a pf)).
    { destruct hge as [H | H]; [left; apply HnilA; exact H | right; lia]. }
    rewrite (shiftPrefK_succ b0 HvpA Hge_b1).
    rewrite (IH Hge_ab).
    replace (a + (b0 + 1)) with ((a + b0) + 1) by lia.
    symmetry. apply shiftPrefK_succ; [exact hvp |].
    destruct hge as [H|H]; [left; exact H | right; lia].
Qed.

Lemma expandPrefAux_shiftPrefK_eq (m : N) {pf : Pref} (hvp : ValidPref pf)
    (hge : pf_entries pf = [] \/ m <= pf_rem pf) :
  expandPrefAux 0 (pf_entries (shiftPrefK m pf)) = expandPrefAux m (pf_entries pf).
Proof.
  revert hge. induction m as [| m0 IH] using N.peano_ind; intro hge.
  - reflexivity.
  - replace (N.succ m0) with (m0 + 1) in * by lia.
    assert (Hge0 : pf_entries pf = [] \/ m0 <= pf_rem pf) by (destruct hge as [H|H]; [left; exact H | right; lia]).
    rewrite (shiftPrefK_succ m0 hvp hge).
    pose proof (shiftPrefK_valid m0 hvp Hge0) as [Hvp0 [Hrem0 [Hnil0 Hent0]]].
    assert (Hge1 : pf_entries (shiftPrefK m0 pf) = [] \/ 1 <= pf_rem (shiftPrefK m0 pf)).
    { destruct hge as [H | H]; [left; apply Hnil0; exact H | right; lia]. }
    rewrite (proj2 (validPref_shift Hvp0 Hge1)).
    destruct pf as [[| [u v ds mr] ps] rem].
    + rewrite Hnil0; reflexivity.
    + rewrite (Hent0 u v ds mr ps eq_refl). cbn [expandPrefAux pf_entries].
      f_equal; [f_equal; lia |].
      f_equal. f_equal; [f_equal; lia |].
      f_equal. replace (1 + (ds + m0)) with (m0 + 1 + ds) by lia. reflexivity.
Qed.

Lemma expand_push_shift_eq {pf : Pref} {u v ds mr : N} {ps : list PrefEntry}
    (hvp : ValidPref pf) (he : pf_entries pf = PE u v ds mr :: ps) (hrem : 1 <= pf_rem pf) :
  let pfR := popPrefHead ds ps in
  expandPrefAux 0 (pf_entries (pushPref (u - 2) (v + 2) (shiftPref pfR))) =
  expandPrefAux 0 (pf_entries (shiftPref pf)).
Proof.
  cbv zeta.
  pose proof (validPref_head_bounds hvp he) as [Hrm H2u].
  pose proof (validPref_pop_fields hvp he) as [HvpR [HgeR HexpR]].
  assert (Hge1 : pf_entries (popPrefHead ds ps) = [] \/ 1 <= pf_rem (popPrefHead ds ps)).
  { destruct HgeR as [H|H]; [left; exact H | right; lia]. }
  pose proof (proj2 (validPref_shift HvpR Hge1)) as HexpShR.
  pose proof (proj2 (validPref_shift hvp (or_intror hrem))) as HexpSh.
  rewrite HexpSh, he.
  assert (Hpush : expandPrefAux 0 (pf_entries (pushPref (u - 2) (v + 2) (shiftPref (popPrefHead ds ps)))) =
                  Iz (v + 2) :: Ia1 :: Iz (u - 2) :: Ia1 :: expandPrefAux 0 (pf_entries (shiftPref (popPrefHead ds ps)))).
  { destruct (shiftPref (popPrefHead ds ps)) as [[| e tl] rm]; cbn [pushPref pf_entries expandPrefAux];
      rewrite ?N.mul_0_r, ?N.sub_0_r, ?N.add_0_r; reflexivity. }
  rewrite Hpush, HexpShR. cbn [expandPrefAux].
  rewrite ?N.mul_1_r.
  f_equal; f_equal; f_equal; f_equal.
  destruct ps as [| [u2 v2 ds2 mr2] ps2]; [reflexivity |].
  destruct pf as [es rem]. cbn [pf_entries pf_rem] in *. subst es.
  pose proof (prefListWF_cons2_u hvp) as [Hds [Hmr_eq [H2u2 H2m2]]].
  cbn [popPrefHead pf_entries expandPrefAux]. rewrite N.double_spec.
  f_equal; [f_equal; lia |].
  f_equal. f_equal; [f_equal; lia |].
  f_equal. replace (1 + (ds + ds2)) with (1 + ds + ds2) by lia. reflexivity.
Qed.

Lemma shiftBumpV1_sound {u v ds mr rem : N} {ps : list PrefEntry}
    (hvp : ValidPref (mkPref (PE u v ds mr :: ps) rem)) (hrem : 1 <= rem) :
  let pf0 := mkPref (PE u v ds mr :: ps) rem in
  let pf1 := shiftBumpV1 pf0 in
  let pfR := popPrefHead ds ps in
  ValidPref pf1 /\
  expandPrefAux 0 (pf_entries pf1) =
  Iz (v + 3) :: Ia1 :: Iz (u - 2) :: Ia1 :: expandPrefAux 0 (pf_entries (shiftPref pfR)).
Proof.
  cbv zeta.
  pose proof (validPref_shift hvp (or_intror hrem)) as [HvpS _].
  pose proof (validPref_head_bounds hvp eq_refl) as [Hrm H2u]. simpl in Hrm, H2u.
  split.
  - unfold shiftBumpV1. cbn [pf_entries pf_rem] in HvpS |- *. rewrite Hrm.
    eapply prefListWF_shiftHeadV. exact HvpS.
  - pose proof (expand_push_shift_eq hvp eq_refl hrem) as Hexp.
    cbn [pf_entries] in Hexp.
    assert (Hpush : expandPrefAux 0 (pf_entries (pushPref (u - 2) (v + 2) (shiftPref (popPrefHead ds ps)))) =
                    Iz (v + 2) :: Ia1 :: Iz (u - 2) :: Ia1 :: expandPrefAux 0 (pf_entries (shiftPref (popPrefHead ds ps)))).
    { destruct (shiftPref (popPrefHead ds ps)) as [[| e tl] rm]; cbn [pushPref pf_entries expandPrefAux];
        rewrite ?N.mul_0_r, ?N.sub_0_r, ?N.add_0_r; reflexivity. }
    rewrite Hpush in Hexp. cbn [shiftPref pf_entries expandPrefAux] in Hexp.
    rewrite ?N.mul_0_r, ?N.sub_0_r, ?N.add_0_r, ?N.add_0_l in Hexp.
    inversion Hexp as [Htail].
    cbn [shiftBumpV1 pf_entries expandPrefAux]. rewrite ?N.mul_0_r, ?N.sub_0_r, ?N.add_0_r, ?N.add_0_l.
    rewrite <- Htail. reflexivity.
Qed.

Lemma expand_c1_inplace_eq {pf : Pref} {u0 v0 ds0 mr0 : N} {ps : list PrefEntry} (k : N)
    (hvp : ValidPref pf) (he : pf_entries pf = PE u0 v0 ds0 mr0 :: ps) (h3k : 3 * k <= pf_rem pf) :
  let pfR := popPrefHead ds0 ps in
  let pfNew := mkPref (PE (u0 - 6 * k) (v0 + 5 * k) (ds0 + 3 * k) (mr0 - 3 * k) :: ps) (pf_rem pf - 3 * k) in
  ValidPref pfNew /\
  expandPrefAux 0 (pf_entries pfNew) =
  expandPrefAux 0 (pf_entries (pushPref (u0 - 6 * k) (v0 + 5 * k) (shiftPrefK (3 * k) pfR))).
Proof.
  cbv zeta.
  destruct pf as [es rem]. cbn [pf_entries pf_rem] in *. subst es.
  pose proof (shiftPrefK_valid (3 * k) hvp (or_intror h3k)) as [HvpK [HremK [_ HentK]]].
  pose proof (HentK u0 v0 ds0 mr0 ps eq_refl) as Hent.
  split.
  - unfold ValidPref in HvpK |- *. rewrite Hent, HremK in HvpK. cbn [pf_entries pf_rem] in HvpK |- *.
    replace (2 * (3 * k)) with (6 * k) in HvpK by lia.
    eapply prefListWF_shiftHeadV. exact HvpK.
  - pose proof (validPref_pop_fields hvp eq_refl) as [HvpR [HgeR _]].
    assert (Hge3 : pf_entries (popPrefHead ds0 ps) = [] \/ 3 * k <= pf_rem (popPrefHead ds0 ps)).
    { destruct HgeR as [H|H]; [left; exact H | right; cbn [pf_rem] in *; lia]. }
    pose proof (expandPrefAux_shiftPrefK_eq (3 * k) HvpR Hge3) as HexpR.
    assert (Hpush : expandPrefAux 0 (pf_entries (pushPref (u0 - 6 * k) (v0 + 5 * k) (shiftPrefK (3 * k) (popPrefHead ds0 ps)))) =
                    Iz (v0 + 5 * k) :: Ia1 :: Iz (u0 - 6 * k) :: Ia1 :: expandPrefAux 0 (pf_entries (shiftPrefK (3 * k) (popPrefHead ds0 ps)))).
    { destruct (shiftPrefK (3 * k) (popPrefHead ds0 ps)) as [[| e tl] rm]; cbn [pushPref pf_entries expandPrefAux];
        rewrite ?N.mul_0_r, ?N.sub_0_r, ?N.add_0_r; reflexivity. }
    rewrite Hpush, HexpR. cbn [pf_entries expandPrefAux].
    rewrite ?N.mul_0_r, ?N.sub_0_r, ?N.add_0_r, ?N.add_0_l.
    f_equal; f_equal; f_equal; f_equal.
    destruct ps as [| [u2 v2 ds2 mr2] ps2]; [reflexivity |].
    pose proof (prefListWF_cons2_u hvp) as [Hds [Hmr_eq [H2u2 H2m2]]].
    cbn [popPrefHead pf_entries expandPrefAux]. rewrite (N.double_spec ds0).
    f_equal; [f_equal; lia |].
    f_equal. f_equal; [f_equal; lia |].
    f_equal. replace (3 * k + (ds0 + ds2)) with (ds0 + 3 * k + ds2) by lia. reflexivity.
Qed.

Lemma expand_pushPref_eq (u v : N) (pf : Pref) :
  expandPrefAux 0 (pf_entries (pushPref u v pf)) =
  Iz v :: Ia1 :: Iz u :: Ia1 :: expandPrefAux 0 (pf_entries pf).
Proof.
  destruct pf as [[| e tl] rem]; simpl; rewrite ?N.mul_0_r, ?N.sub_0_r, ?N.add_0_r; reflexivity.
Qed.

Lemma bump1_expand_decV1 {pf : Pref} {u v0 ds mr : N} {ps : list PrefEntry}
    (he : pf_entries pf = PE u v0 ds mr :: ps) (hv : 1 <= v0) :
  bump1 (expandPrefAux 0 (pf_entries pf)) =
  Ia1 :: expandPrefAux 0 (pf_entries (decV1Pref pf)).
Proof.
  destruct pf as [es rem]. simpl in he. subst es.
  simpl. rewrite ?N.mul_0_r, ?N.add_0_r, ?N.sub_0_r.
  assert (Hnz : (v0 =? 0) = false) by (apply N.eqb_neq; lia).
  rewrite Hnz. reflexivity.
Qed.

Lemma notZHead_append_of_pref {la : list Item} {pf : Pref}
    (h : notZHeadPref la pf = true) :
  notZHead (la ++ expandPrefAux 0 (pf_entries pf)) = true.
Proof.
  destruct la as [| it tl].
  - destruct pf as [[| e ps] rem]; simpl in *; [reflexivity | discriminate].
  - destruct it; simpl in *; assumption.
Qed.

Lemma pushZPlus_of_notZHead (k : N) {r : list Item} (hr : notZHead r = true) :
  pushZPlus k r = Iz k :: r.
Proof.
  destruct r as [| it tl]; [reflexivity |].
  destruct it; simpl in *; try reflexivity; discriminate.
Qed.

(* ===== TM Step Combinators & Initial Step ===== *)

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

(* ===== Core Soundness Predicates ===== *)

Definition ValidModeStep (m : Mode) (l r : list Item)
    (res : option (Mode * list Item * list Item)) : Prop :=
  match res with
  | None => halts tm (encodeMode m l r)
  | Some (m', l', r') => encodeMode m l r -[ tm ]->* encodeMode m' l' r'
  end.

Definition BReach (c : Q * tape) (s : BState) : Prop :=
  match s with
  | BInit0 => False
  | BHalt => halts tm c
  | BSt m' l' r' pf' =>
      ValidPref pf' /\
      (c -[ tm ]->* encodeMode m' (l' ++ expandPrefAux 0 (pf_entries pf')) r')
  end.

Lemma BReach_trans {c1 c2 : Q * tape} {s : BState}
    (h12 : c1 -[ tm ]->* c2) (h2 : BReach c2 s) : BReach c1 s.
Proof.
  destruct s as [| m' l' r' pf' |]; simpl in *.
  - exact h2.
  - destruct h2 as [Hvp Hev]. split; [exact Hvp | eapply evstep_trans; [exact h12 | exact Hev]].
  - eapply halts_evstep; [exact h2 | exact h12].
Qed.

Lemma BReach_refl {m : Mode} {l r : list Item} {pf : Pref} (hvp : ValidPref pf) :
  BReach (encodeMode m (l ++ expandPrefAux 0 (pf_entries pf)) r) (BSt m l r pf).
Proof. split; [exact hvp | apply evstep_refl]. Qed.

(* ===== N Case-Splitting & Tape Normalization Helpers ===== *)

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

(* ===== Automated TM Stepping Tactic ===== *)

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

(* ===== stepBase1_sound ===== *)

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

(* ===== RLE Sweeps & stepRle1_sound ===== *)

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

Lemma rle1_of_eq {m md1 : Mode} {l l1 r rs1 : list Item}
    (h1 : stepRle1 m l r = Some (md1, l1, rs1)) :
  encodeMode m l r -[ tm ]->* encodeMode md1 l1 rs1.
Proof.
  pose proof (stepRle1_sound m l r) as Hs.
  unfold ValidModeStep in Hs. rewrite h1 in Hs. exact Hs.
Qed.

Lemma then_rle1 {c : Q * tape} {m md1 : Mode} {l l1 r rs1 : list Item}
    (h0 : c -[ tm ]->* encodeMode m l r)
    (h1 : stepRle1 m l r = Some (md1, l1, rs1)) :
  c -[ tm ]->* encodeMode md1 l1 rs1.
Proof.
  eapply evstep_trans; [exact h0 | exact (rle1_of_eq h1)].
Qed.

(* ===== RLE Stepping Automation ===== *)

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

(* ===== Block Lemmas ===== *)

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

Lemma block_R2_a0 (b0 : N) (lRest rRest : list Item) :
  encodeMode M6 (Ic0 :: Iz 0 :: Ic0 :: lRest) (It0 0 :: Iz b0 :: rRest) -[ tm ]->*
  encodeMode M2 (Ic1 :: Iz b0 :: Ia1 :: Iz 0 :: It0 0 :: lRest) rRest.
Proof.
  do 3 rle_step.
  eapply evstep_trans; [apply m4_t00_c0_two |].
  do 9 rle_step. evstep_close.
Qed.

Lemma block_R1_a1 (b0 : N) (lRest rRest : list Item) :
  encodeMode M6 (Ic0 :: Iz 1 :: Ic0 :: lRest) (Ia1 :: Iz b0 :: rRest) -[ tm ]->*
  encodeMode M2 (Ic1 :: Iz (b0 + 2) :: Ia1 :: Ia1 :: lRest) rRest.
Proof.
  do 4 rle_step.
  eapply evstep_trans; [apply m4_a1_c0_c0 |].
  do 7 rle_step. evstep_close.
Qed.

Lemma block_R2_a1 (b0 : N) (lRest rRest : list Item) :
  encodeMode M6 (Ic0 :: Iz 1 :: Ic0 :: lRest) (It0 0 :: Iz b0 :: rRest) -[ tm ]->*
  encodeMode M2 (Ic1 :: Iz b0 :: Ia1 :: Iz 0 :: Ia1 :: Ia1 :: lRest) rRest.
Proof.
  do 4 rle_step.
  eapply evstep_trans; [apply m4_a1_c0_c0 |].
  do 10 rle_step. evstep_close.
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

Lemma block_R2 (a0 b0 : N) (lRest rRest : list Item) :
  encodeMode M6 (Ic0 :: Iz (a0 + 2) :: Ic0 :: lRest) (It0 0 :: Iz b0 :: rRest) -[ tm ]->*
  encodeMode M2 (Ic1 :: Iz b0 :: Ia1 :: Iz 0 :: Ia1 :: Iz a0 :: Ia1 :: lRest) rRest.
Proof.
  do 5 rle_step.
  eapply evstep_trans; [apply m4_a1_c0_two |].
  do 5 rle_step.
  eapply evstep_trans; [apply m4_a1_c0_two |].
  do 4 rle_step. evstep_close.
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

Lemma block_M1_T01Z (ap0 b1 : N) (lTail rRest : list Item) :
  encodeMode M1 (Ic0 :: Iz ap0 :: Ic0 :: lTail) (It0 1 :: Iz b1 :: rRest) -[ tm ]->*
  encodeMode M2 (Ic1 :: Iz b1 :: Ia1 :: Iz (ap0 + 1) :: Ia1 :: lTail) rRest.
Proof.
  do 3 rle_step.
  eapply evstep_trans; [apply m4_a1_c0_two |].
  do 4 rle_step. evstep_close.
Qed.

Lemma block_M1_T00Z (ap0 b1 : N) (lTail rRest : list Item) :
  encodeMode M1 (Ic0 :: Iz ap0 :: Ic0 :: lTail) (It0 0 :: Iz b1 :: rRest) -[ tm ]->*
  encodeMode M2 (Ic1 :: Iz (ap0 + b1 + 3) :: Ia1 :: lTail) rRest.
Proof.
  do 3 rle_step.
  eapply evstep_trans; [apply m4_a1_c0_two |].
  rle_step. evstep_close.
Qed.

Lemma block_M1_A1Z (ap0 b1p : N) (lTail rRest : list Item) :
  encodeMode M1 (Ic0 :: Iz ap0 :: Ic0 :: lTail) (Ia1 :: Iz (b1p + 1) :: rRest) -[ tm ]->*
  encodeMode M2 (Ic1 :: Iz b1p :: Ia1 :: Iz (ap0 + 1) :: Ic0 :: lTail) rRest.
Proof.
  do 3 rle_step. evstep_close.
Qed.

Lemma block_M2_C0C0 (w0 : N) (lTail rRest : list Item) :
  encodeMode M2 (Ic1 :: Iz w0 :: lTail) (Ic0 :: Ic0 :: rRest) -[ tm ]->*
  encodeMode M4 (Ia1 :: lTail) (Iz (w0 + 1) :: It0 0 :: rRest).
Proof.
  do 6 rle_step. evstep_close.
Qed.

Lemma block_M2_C0A1Z (ap1 : N) (lTail rRest : list Item) :
  encodeMode M2 (Ic1 :: lTail) (Ic0 :: Ia1 :: Iz (ap1 + 1) :: rRest) -[ tm ]->*
  encodeMode M2 (Ic1 :: Iz ap1 :: Ia1 :: Iz 0 :: Ic0 :: lTail) rRest.
Proof.
  do 4 rle_step. evstep_close.
Qed.

Lemma block_M2_C0T00Z (ap0 : N) (lTail rRest : list Item) :
  encodeMode M2 (Ic1 :: lTail) (Ic0 :: It0 0 :: Iz ap0 :: rRest) -[ tm ]->*
  encodeMode M2 (Ic1 :: Iz (ap0 + 2) :: Ia1 :: lTail) rRest.
Proof.
  do 4 rle_step.
  eapply evstep_trans; [apply m4_a1_c0_two |].
  rle_step. evstep_close.
Qed.

Lemma block_M2_C0A3Z (ap0 : N) (lTail rRest : list Item) :
  encodeMode M2 (Ic1 :: lTail) (Ic0 :: It0 1 :: Iz ap0 :: rRest) -[ tm ]->*
  encodeMode M2 (Ic1 :: Iz ap0 :: Ia1 :: Iz 0 :: Ia1 :: lTail) rRest.
Proof.
  do 4 rle_step.
  eapply evstep_trans; [apply m4_a1_c0_two |].
  do 4 rle_step. evstep_close.
Qed.

Lemma block_M2_C0T02Z (ap0 : N) (lTail rRest : list Item) :
  encodeMode M2 (Ic1 :: lTail) (Ic0 :: It0 2 :: Iz ap0 :: rRest) -[ tm ]->*
  encodeMode M2 (Ic1 :: Iz ap0 :: It0 0 :: Iz 0 :: Ia1 :: lTail) rRest.
Proof.
  do 4 rle_step.
  eapply evstep_trans; [apply m4_a1_c0_two |].
  do 5 rle_step. evstep_close.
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

Lemma block_M2_T2 (d0 w0 : N) (lTail rRest : list Item) :
  encodeMode M2 (Ic1 :: Iz (w0 + 2) :: lTail) (It2 d0 :: rRest) -[ tm ]->*
  encodeMode M4 (Ia1 :: lTail) (Iz w0 :: Ic0 :: It0 0 ::
    if d0 =? 0 then pushZPlus 0 rRest
    else if d0 =? 1 then Ic0 :: rRest
    else if d0 =? 2 then Ic1 :: rRest
    else It2 (d0 - 3) :: rRest).
Proof.
  destruct (N_cases3 d0) as [-> | [-> | [-> | [d3 ->]]]].
  - destruct rRest as [| it tr];
      [do 7 rle_step; cbn [pushZPlus N.eqb Pos.eqb]; evstep_close
      | destruct it; do 7 rle_step; cbn [pushZPlus N.eqb Pos.eqb]; evstep_close].
  - do 7 rle_step. cbn [N.eqb Pos.eqb]. evstep_close.
  - do 7 rle_step. cbn [N.eqb Pos.eqb]. evstep_close.
  - rewrite N_eqb_add_pos_0, N_eqb_add3_1, N_eqb_add3_2, N_sub_add_cancel.
    pose proof (stepRle1_sound M2 (Ic1 :: Iz (w0 + 2) :: lTail) (It2 (d3 + 3) :: rRest)) as H1.
    rle_simp H1.
    replace (d3 + 3 + 2 =? 2) with false in H1 by (symmetry; apply N.eqb_neq; lia).
    replace (d3 + 3 + 2 - 3) with (d3 + 2) in H1 by lia.
    rle_simp H1.
    eapply evstep_trans; [exact H1 | clear H1].
    do 6 rle_step. evstep_close.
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

(* ===== Suffix Preservation & stepFallback_sound ===== *)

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

Lemma stepRle1_lift3 (m : Mode) (a b c : Item) (l r : list Item) (pf : Pref) (hvp : ValidPref pf) :
  BReach (encodeMode m ((a :: b :: c :: l) ++ expandPrefAux 0 (pf_entries pf)) r)
    (match stepRle1 m (a :: b :: c :: l) r with
     | None => BHalt
     | Some (md, l1, r1) => BSt md l1 r1 pf
     end).
Proof.
  pose proof (stepRle1_sound m ((a :: b :: c :: l) ++ expandPrefAux 0 (pf_entries pf)) r) as Hs.
  cbn [app] in Hs. rewrite stepRle1_cons3_append in Hs.
  destruct (stepRle1 m (a :: b :: c :: l) r) as [[[md l1] r1] |] eqn:Hstep.
  - cbn [map_l_sfx ValidModeStep] in Hs. split; [exact hvp | exact Hs].
  - cbn [map_l_sfx ValidModeStep] in Hs. exact Hs.
Qed.

Lemma stepFallback_sound (m : Mode) (l r : list Item) (pf : Pref) (hvp : ValidPref pf) :
  BReach (encodeMode m (l ++ expandPrefAux 0 (pf_entries pf)) r) (stepFallback m l r pf).
Proof.
  destruct l as [| a [| b [| c l3]]].
  - destruct pf as [[| [uTop vTop dsTop mrTop] ps] rem].
    + cbn [stepFallback pf_entries expandPrefAux app].
      pose proof (stepRle1_sound m [] r) as Hs.
      destruct (stepRle1 m [] r) as [[[md l1] r1] |].
      * split; [exact hvp | rewrite app_nil_r; exact Hs].
      * exact Hs.
    + cbn [stepFallback].
      pose proof (validPref_popPrefHead hvp eq_refl) as HvpR.
      pose proof (stepRle1_lift3 m (Iz vTop) Ia1 (Iz uTop) [Ia1] r (popPrefHead dsTop ps) HvpR) as Hlift.
      cbn [pf_entries expandPrefAux app] in Hlift |- *.
      rewrite ?N.mul_0_r, ?N.sub_0_r, ?N.add_0_r, ?N.add_0_l.
      rewrite <- (expand_popPrefHead dsTop ps).
      exact Hlift.
  - destruct pf as [[| [uTop vTop dsTop mrTop] ps] rem].
    + cbn [stepFallback pf_entries expandPrefAux app].
      pose proof (stepRle1_sound m [a] r) as Hs.
      destruct (stepRle1 m [a] r) as [[[md l1] r1] |].
      * split; [exact hvp | rewrite app_nil_r; exact Hs].
      * exact Hs.
    + cbn [stepFallback].
      pose proof (validPref_popPrefHead hvp eq_refl) as HvpR.
      destruct a as [| | | k | d | d | d].
      all: try (
        cbn [appendPair1 pf_entries expandPrefAux app];
        rewrite ?N.mul_0_r, ?N.sub_0_r, ?N.add_0_r, ?N.add_0_l, <- (expand_popPrefHead dsTop ps);
        apply (stepRle1_lift3 m _ (Iz vTop) Ia1 [Iz uTop; Ia1] r (popPrefHead dsTop ps) HvpR)).
      (* a = Iz k *)
      assert (Henc : encStack ([Iz (k + vTop + 1); Ia1; Iz uTop; Ia1] ++ expandPrefAux 0 (pf_entries (popPrefHead dsTop ps))) =
                     encStack ([Iz k] ++ expandPrefAux 0 (pf_entries (mkPref (PE uTop vTop dsTop mrTop :: ps) rem)))).
      { cbn [pf_entries expandPrefAux app encStack].
        rewrite ?N.mul_0_r, ?N.sub_0_r, ?N.add_0_r, ?N.add_0_l, (expand_popPrefHead dsTop ps).
        symmetry. apply encItem_z_merge. }
      rewrite <- (encodeMode_congr_l m r Henc).
      exact (stepRle1_lift3 m (Iz (k + vTop + 1)) Ia1 (Iz uTop) [Ia1] r (popPrefHead dsTop ps) HvpR).
  - destruct pf as [[| [uTop vTop dsTop mrTop] ps] rem].
    + cbn [stepFallback pf_entries expandPrefAux app].
      pose proof (stepRle1_sound m [a; b] r) as Hs.
      destruct (stepRle1 m [a; b] r) as [[[md l1] r1] |].
      * split; [exact hvp | rewrite app_nil_r; exact Hs].
      * exact Hs.
    + cbn [stepFallback].
      pose proof (validPref_popPrefHead hvp eq_refl) as HvpR.
      destruct b as [| | | k | d | d | d].
      all: try (
        cbn [appendPair2 pf_entries expandPrefAux app];
        rewrite ?N.mul_0_r, ?N.sub_0_r, ?N.add_0_r, ?N.add_0_l, <- (expand_popPrefHead dsTop ps);
        apply (stepRle1_lift3 m a _ (Iz vTop) [Ia1; Iz uTop; Ia1] r (popPrefHead dsTop ps) HvpR)).
      (* b = Iz k *)
      assert (Henc : encStack ([a; Iz (k + vTop + 1); Ia1; Iz uTop; Ia1] ++ expandPrefAux 0 (pf_entries (popPrefHead dsTop ps))) =
                     encStack ([a; Iz k] ++ expandPrefAux 0 (pf_entries (mkPref (PE uTop vTop dsTop mrTop :: ps) rem)))).
      { cbn [pf_entries expandPrefAux app encStack].
        rewrite ?N.mul_0_r, ?N.sub_0_r, ?N.add_0_r, ?N.add_0_l, (expand_popPrefHead dsTop ps).
        rewrite encItem_z_merge. reflexivity. }
      rewrite <- (encodeMode_congr_l m r Henc).
      exact (stepRle1_lift3 m a (Iz (k + vTop + 1)) Ia1 [Iz uTop; Ia1] r (popPrefHead dsTop ps) HvpR).
  - destruct pf as [es rem]; cbn [stepFallback]; exact (stepRle1_lift3 m a b c l3 r (mkPref es rem) hvp).
Qed.

(* ===== stepM6_sound, stepM2_sound, stepLeftPost_sound, roundtrip_aux, stepM4_sound, stepCore_sound ===== *)

Lemma stepM6_sound (l r : list Item) (pf : Pref) (hvp : ValidPref pf) :
  BReach (encodeMode M6 (l ++ expandPrefAux 0 (pf_entries pf)) r) (stepM6 l r pf).
Proof.
  unfold stepM6.
  destruct l as [| l1 l_1]; [apply stepFallback_sound; exact hvp |].
  destruct l1; try (apply stepFallback_sound; exact hvp).
  destruct l_1 as [| l2 l_2]; [apply stepFallback_sound; exact hvp |].
  destruct l2; try (apply stepFallback_sound; exact hvp).
  destruct l_2 as [| l3 lRest]; [apply stepFallback_sound; exact hvp |].
  destruct l3; try (apply stepFallback_sound; exact hvp).
  destruct r as [| r1 r_1]; [apply stepFallback_sound; exact hvp |].
  destruct r1; try (apply stepFallback_sound; exact hvp).
  - destruct r_1 as [| r2 rRest]; [apply stepFallback_sound; exact hvp |].
    destruct r2; try (apply stepFallback_sound; exact hvp).
    destruct (N_cases2 n) as [-> | [-> | [a0 ->]]].
    + split; [exact hvp | apply block_R1_a0].
    + split; [exact hvp | apply block_R1_a1].
    + rewrite N_eqb_add_pos_0, N_eqb_add2_1, N_sub_add_cancel.
      split; [exact hvp | apply block_R1].
  - destruct r_1 as [| r2 rRest]; [apply stepFallback_sound; exact hvp |].
    destruct r2; try (apply stepFallback_sound; exact hvp).
    destruct (N.eqb_spec n0 0) as [-> | Hd0]; [| apply stepFallback_sound; exact hvp].
    destruct (N_cases2 n) as [-> | [-> | [a0 ->]]].
    + split; [exact hvp | apply block_R2_a0].
    + split; [exact hvp | apply block_R2_a1].
    + rewrite N_eqb_add_pos_0, N_eqb_add2_1, N_sub_add_cancel.
      split; [exact hvp | apply block_R2].
Qed.

Lemma stepM2_sound (l r : list Item) (pf : Pref) (hvp : ValidPref pf) :
  BReach (encodeMode M2 (l ++ expandPrefAux 0 (pf_entries pf)) r) (stepM2 l r pf).
Proof.
  unfold stepM2.
  destruct l as [| l0 lAfterC1]; [apply stepFallback_sound; exact hvp |].
  destruct l0; try (apply stepFallback_sound; exact hvp).
  destruct r as [| r1 r1s]; [apply stepFallback_sound; exact hvp |].
  destruct r1.
  - apply stepFallback_sound; exact hvp.
  - (* r1 = Ic0 *)
    destruct r1s as [| r2 r2s]; [apply stepFallback_sound; exact hvp |].
    destruct r2.
    + (* r2 = Ia1 *)
      destruct r2s as [| r3 r3s]; [apply stepFallback_sound; exact hvp |].
      destruct r3; try (apply stepFallback_sound; exact hvp).
      destruct (N_cases1 n) as [-> | [ap1 ->]].
      * apply stepFallback_sound; exact hvp.
      * assert (Hle : 1 <=? ap1 + 1 = true) by (apply N.leb_le; lia).
        rewrite Hle, N_sub_add_cancel.
        split; [exact hvp | apply block_M2_C0A1Z].
    + (* r2 = Ic0 *)
      destruct lAfterC1 as [| la0 lTail]; [apply stepFallback_sound; exact hvp |].
      destruct la0; try (apply stepFallback_sound; exact hvp).
      split; [exact hvp | apply block_M2_C0C0].
    + apply stepFallback_sound; exact hvp.
    + (* r2 = Iz ap0 *)
      destruct r2s as [| r3 r3s].
      * split; [exact hvp | apply block_M2_C0Z].
      * destruct r3.
        -- (* r3 = Ia1 *)
           destruct r3s as [| r4 r4s]; [split; [exact hvp | apply block_M2_C0Z] |].
           destruct r4; try (split; [exact hvp | apply block_M2_C0Z]).
           destruct (N_cases1 n0) as [-> | [b1p ->]].
           ++ split; [exact hvp | apply block_M2_C0Z].
           ++ assert (Hle : 1 <=? b1p + 1 = true) by (apply N.leb_le; lia).
              rewrite Hle, N_sub_add_cancel.
              split; [exact hvp | eapply evstep_trans; [apply block_M2_C0Z | apply block_M1_A1Z]].
        -- (* r3 = Ic0 *)
           destruct r3s as [| r4 r4s].
           ++ pose proof (pushOrKeepM1_spec n lAfterC1 pf hvp) as [Hvp' Heq'].
              destruct (pushOrKeepM1 n lAfterC1 pf) as [lp pfp] eqn:Hpk.
              cbn [fst snd] in Hvp', Heq'.
              split; [exact Hvp' | rewrite Heq'; eapply evstep_trans; [apply block_M2_C0Z | apply block_M1_C0]].
           ++ destruct r4.
              all: try (
                pose proof (pushOrKeepM1_spec n lAfterC1 pf hvp) as [Hvp' Heq'];
                destruct (pushOrKeepM1 n lAfterC1 pf) as [lp pfp] eqn:Hpk;
                cbn [fst snd] in Hvp', Heq';
                split; [exact Hvp' | rewrite Heq'; eapply evstep_trans; [apply block_M2_C0Z | apply block_M1_C0]]).
              (* r4 = Iz b0 *)
              pose proof (pushOrKeepRest_spec lAfterC1 pf hvp) as [Hvp' Heq'].
              destruct (pushOrKeepRest lAfterC1 pf) as [lp pfp] eqn:Hpk.
              cbn [fst snd] in Hvp', Heq'.
              destruct (N_cases2 n) as [-> | [-> | [a0 ->]]].
              ** split; [exact Hvp' | cbn [app]; rewrite Heq'; eapply evstep_trans; [apply block_M2_C0Z | eapply evstep_trans; [apply block_M1_C0 | apply block_R1_a0]]].
              ** split; [exact Hvp' | cbn [app]; rewrite Heq'; eapply evstep_trans; [apply block_M2_C0Z | eapply evstep_trans; [apply block_M1_C0 | apply block_R1_a1]]].
              ** rewrite N_eqb_add_pos_0, N_eqb_add2_1, N_sub_add_cancel.
                 split; [exact Hvp' | cbn [app]; rewrite Heq'; eapply evstep_trans; [apply block_M2_C0Z | eapply evstep_trans; [apply block_M1_C0 | apply block_R1]]].
        -- split; [exact hvp | apply block_M2_C0Z].
        -- split; [exact hvp | apply block_M2_C0Z].
        -- (* r3 = It0 d *)
           destruct r3s as [| r4 r4s]; [split; [exact hvp | apply block_M2_C0Z] |].
           destruct r4; try (split; [exact hvp | apply block_M2_C0Z]).
           destruct (N_cases2 n0) as [-> | [-> | [d' ->]]].
           ++ split; [exact hvp | eapply evstep_trans; [apply block_M2_C0Z | apply block_M1_T00Z]].
           ++ split; [exact hvp | eapply evstep_trans; [apply block_M2_C0Z | apply block_M1_T01Z]].
           ++ rewrite N_eqb_add_pos_0, N_eqb_add2_1.
              split; [exact hvp | apply block_M2_C0Z].
        -- split; [exact hvp | apply block_M2_C0Z].
        -- split; [exact hvp | apply block_M2_C0Z].
    + (* r2 = It0 d *)
      destruct r2s as [| r3 r3s]; [apply stepFallback_sound; exact hvp |].
      destruct r3; try (apply stepFallback_sound; exact hvp).
      destruct (N_cases3 n) as [-> | [-> | [-> | [d' ->]]]].
      * split; [exact hvp | apply block_M2_C0T00Z].
      * split; [exact hvp | apply block_M2_C0A3Z].
      * split; [exact hvp | apply block_M2_C0T02Z].
      * rewrite N_eqb_add_pos_0, N_eqb_add3_1, N_eqb_add3_2.
        apply stepFallback_sound; exact hvp.
    + apply stepFallback_sound; exact hvp.
    + apply stepFallback_sound; exact hvp.
  - (* r1 = Ic1 *)
    destruct lAfterC1 as [| la0 lTail]; [apply stepFallback_sound; exact hvp |].
    destruct la0; try (apply stepFallback_sound; exact hvp).
    destruct (N_cases2 n) as [-> | [-> | [w0 ->]]].
    + apply stepFallback_sound; exact hvp.
    + apply stepFallback_sound; exact hvp.
    + assert (Hle : 2 <=? w0 + 2 = true) by (apply N.leb_le; lia).
      rewrite Hle, N_sub_add_cancel.
      split; [exact hvp | apply block_M2_C1_turn].
  - apply stepFallback_sound; exact hvp.
  - (* r1 = It0 d *)
    destruct r1s as [| r2 r2s]; [apply stepFallback_sound; exact hvp |].
    destruct r2; try (apply stepFallback_sound; exact hvp).
    destruct (N.eqb_spec n 0) as [-> | Hd0]; [| apply stepFallback_sound; exact hvp].
    split; [exact hvp | apply block_M2_T0Z].
  - apply stepFallback_sound; exact hvp.
  - (* r1 = It2 d0 *)
    destruct lAfterC1 as [| la0 lTail]; [apply stepFallback_sound; exact hvp |].
    destruct la0; try (apply stepFallback_sound; exact hvp).
    destruct (N_cases2 n0) as [-> | [-> | [w0 ->]]].
    + apply stepFallback_sound; exact hvp.
    + apply stepFallback_sound; exact hvp.
    + assert (Hle : 2 <=? w0 + 2 = true) by (apply N.leb_le; lia).
      rewrite Hle, N_sub_add_cancel.
      split; [exact hvp | apply block_M2_T2].
Qed.

Lemma bump1_append_sfx (lRest sfx : list Item)
    (hne : lRest <> []) (hc0 : lRest = [Ic0] -> sfx = []) :
  bump1 (lRest ++ sfx) = bump1 lRest ++ sfx.
Proof.
  destruct lRest as [| x tl]; [contradiction |].
  destruct x; try reflexivity.
  - destruct tl as [| y tl2].
    + rewrite (hc0 eq_refl). rewrite !app_nil_r. reflexivity.
    + cbn [app bump1]. symmetry. apply pushZPlus_cons_eq.
  - cbn [app bump1]. destruct (n =? 0); reflexivity.
  - cbn [app bump1]. destruct (n =? 0); reflexivity.
  - cbn [app bump1]. destruct (n =? 0); reflexivity.
Qed.

Lemma stepLeftPost_sound (cfg0 : Q * tape) (lRest r1 : list Item) (pf : Pref)
    (hvp : ValidPref pf)
    (hr : cfg0 -[ tm ]->* encodeMode M4 (bump1 (lRest ++ expandPrefAux 0 (pf_entries pf))) r1) :
  BReach cfg0 (stepLeftPost lRest r1 pf).
Proof.
  destruct lRest as [| x tl].
  - unfold stepLeftPost. destruct pf as [[| [u v ds mr] ps] rem].
    + split; [exact hvp | exact hr].
    + destruct (N_cases1 v) as [-> | [v' ->]].
      * split; [eapply validPref_popPrefHead; [exact hvp | reflexivity] |].
        cbn [pf_entries expandPrefAux app] in hr |- *.
        rewrite ?N.mul_0_r, ?N.sub_0_r, ?N.add_0_r, ?N.add_0_l in hr.
        rewrite (expand_popPrefHead ds ps). exact hr.
      * rewrite N_eqb_add_pos_0.
        split; [eapply validPref_decV1; [exact hvp | reflexivity] |].
        cbn [decV1Pref pf_entries expandPrefAux app bump1] in hr |- *.
        rewrite ?N.mul_0_r, ?N.sub_0_r, ?N.add_0_r, ?N.add_0_l in hr |- *.
        rewrite N_eqb_add_pos_0 in hr. exact hr.
  - destruct (match x, tl with Ic0, [] => true | _, _ => false end) eqn:Hcase.
    + destruct x; try discriminate. destruct tl; try discriminate.
      unfold stepLeftPost. destruct pf as [[| [u v ds mr] ps] rem].
      * split; [exact hvp | exact hr].
      * split; [eapply validPref_bumpV2; [exact hvp | reflexivity] |].
        cbn [bumpV2Pref pf_entries expandPrefAux app bump1 pushZPlus] in hr |- *.
        rewrite ?N.mul_0_r, ?N.sub_0_r, ?N.add_0_r, ?N.add_0_l in hr |- *.
        replace (v + 1 + 1) with (v + 2) in hr by lia. exact hr.
    + assert (Hstep : stepLeftPost (x :: tl) r1 pf = BSt M4 (bump1 (x :: tl)) r1 pf).
      { unfold stepLeftPost. destruct x; try reflexivity. destruct tl; [discriminate | reflexivity]. }
      rewrite Hstep. split; [exact hvp |].
      rewrite <- bump1_append_sfx; [exact hr | discriminate |].
      intro Heq. inversion Heq; subst. discriminate.
Qed.

Theorem roundtrip_aux :
  forall (ps : list PrefEntry) (dAcc rem uPrev : N) (rTail : list Item),
    PrefListWF dAcc ps rem ->
    (ps = [] \/ dAcc + 1 <= rem) ->
    encodeMode M4 (bump1 (expandPrefAux dAcc ps)) (Ic0 :: Iz uPrev :: Ic0 :: rTail) -[ tm ]->*
    encodeMode M6 (Ic0 :: Iz uPrev :: Ic0 :: expandPrefAux (dAcc + 1) ps) (Ia1 :: rTail).
Proof.
  induction ps as [| [u v ds mr] tl IH]; intros dAcc rem uPrev rTail hwf hge.
  - apply block_L_bounce.
  - inversion hwf as [| ? ? ? ? ? tlRem ? H2d Hmr Htl]; subst.
    assert (Hge1 : dAcc + 1 <= rem) by (destruct hge as [H|H]; [discriminate | exact H]).
    pose proof (div2_le_half u) as H2u.
    assert (H2d1 : 2 * (dAcc + 1) <= u).
    { destruct tl; [simpl in Hmr; lia | destruct Hmr; lia]. }
    assert (Hge_tl : tl = [] \/ (dAcc + ds) + 1 <= tlRem).
    { destruct tl; [left; reflexivity | right; destruct Hmr; lia]. }
    set (uCur := u - 2 * dAcc).
    set (vCur := v + 2 * dAcc).
    set (uSh := u - 2 * (dAcc + 1)).
    assert (HuEq : uCur = uSh + 2) by (subst uCur uSh; lia).
    assert (HvEq : vCur + 2 = v + 2 * (dAcc + 1)) by (subst vCur; lia).
    assert (HdEq : dAcc + ds + 1 = (dAcc + 1) + ds) by lia.
    cbn [expandPrefAux]. fold uCur vCur.
    eapply evstep_trans; [apply block_L_bump_pair |].
    eapply evstep_trans; [apply block_L_bump_pair |].
    eapply evstep_trans; [apply (IH (dAcc + ds) tlRem uCur _ Htl Hge_tl) |].
    rewrite HuEq, HdEq.
    eapply evstep_trans; [apply block_R1 |].
    eapply evstep_trans; [apply block_M2_C0Z |].
    eapply evstep_trans; [apply block_M1_C0 |].
    rewrite HvEq. subst uSh. apply evstep_refl.
Qed.

Lemma stepM4_sound (l r : list Item) (pf : Pref) (hvp : ValidPref pf) :
  BReach (encodeMode M4 (l ++ expandPrefAux 0 (pf_entries pf)) r) (stepM4 l r pf).
Proof.
  destruct l as [| hd tl]; [apply stepFallback_sound; exact hvp |].
  destruct hd.
  - (* hd = Ia1 *)
    destruct tl as [| hd1 tl2].
    + unfold stepM4. destruct pf as [[| [uTop vTop dsTop mrTop] ps] rem]; [apply stepFallback_sound; exact hvp |].
      destruct (N.leb_spec 1 rem) as [Hrem1 | Hrem0]; [| apply stepFallback_sound; exact hvp].
      destruct (notZHead r) eqn:Hnz; [| apply stepFallback_sound; exact hvp].
      pose proof (validPref_head_bounds hvp eq_refl) as [Hrm H2u]. cbn [pf_rem] in Hrm.
      pose proof (validPref_pop_fields hvp eq_refl) as [HvpR [HgeR HexpR]].
      assert (Hge1 : pf_entries (popPrefHead dsTop ps) = [] \/ 1 <= pf_rem (popPrefHead dsTop ps)).
      { destruct HgeR as [H|H]; [left; exact H | right; cbn [pf_rem] in H; lia]. }
      pose proof (validPref_shift HvpR Hge1) as [HvpSh HexpSh].
      split; [exact HvpSh |].
      cbn [pf_entries expandPrefAux app].
      rewrite ?N.mul_0_r, ?N.sub_0_r, ?N.add_0_r, ?N.add_0_l.
      rewrite <- HexpR.
      eapply evstep_trans; [apply block_L_a1 |].
      rewrite (pushZPlus_of_notZHead (vTop + 1) Hnz).
      eapply evstep_trans; [apply block_L_bump_pair |].
      assert (Hge01 : pf_entries (popPrefHead dsTop ps) = [] \/ 0 + 1 <= pf_rem (popPrefHead dsTop ps))
        by (rewrite N.add_0_l; exact Hge1).
      eapply evstep_trans; [apply (roundtrip_aux _ 0 _ uTop _ HvpR Hge01) |].
      rewrite N.add_0_l, <- HexpSh.
      replace uTop with ((uTop - 2) + 2) at 1 by lia.
      eapply evstep_trans; [apply block_R1 |].
      replace (vTop + 1 + 2) with (vTop + 3) by lia.
      apply evstep_refl.
    + destruct hd1.
      * unfold stepM4. apply stepLeftPost_sound; [exact hvp | apply block_L_aa1].
      * apply stepFallback_sound; exact hvp.
      * apply stepFallback_sound; exact hvp.
      * destruct tl2 as [| b1 lRest]; [apply stepFallback_sound; exact hvp |].
        destruct b1; try (apply stepFallback_sound; exact hvp).
        -- unfold stepM4. apply stepLeftPost_sound; [exact hvp | apply block_L_a1].
        -- unfold stepM4. destruct (N_cases1 n0) as [-> | [d1 ->]].
           ++ apply stepLeftPost_sound; [exact hvp | apply block_L_t0_zero].
           ++ rewrite N_eqb_add_pos_0, N_sub_add_cancel.
              apply stepLeftPost_sound; [exact hvp | apply block_L_t0_succ].
      * unfold stepM4. destruct (N_cases1 n) as [-> | [d1 ->]].
        -- apply stepLeftPost_sound; [exact hvp | apply block_L_at0_zero].
        -- rewrite N_eqb_add_pos_0, N_sub_add_cancel.
           apply stepLeftPost_sound; [exact hvp | apply block_L_at0_succ].
      * apply stepFallback_sound; exact hvp.
      * apply stepFallback_sound; exact hvp.
  - apply stepFallback_sound; exact hvp.
  - apply stepFallback_sound; exact hvp.
  - (* hd = Iz z0 *)
    destruct tl as [| tl1 tl2]; [| apply stepFallback_sound; exact hvp].
    unfold stepM4.
    destruct (N.eqb_spec n 0) as [-> | Hnz]; [| apply stepFallback_sound; exact hvp].
    destruct pf as [[| e ps] rem]; [| apply stepFallback_sound; exact hvp].
    destruct r as [| ra r_1]; [apply stepFallback_sound; exact hvp |].
    destruct ra; try (apply stepFallback_sound; exact hvp).
    destruct r_1 as [| rb r_2]; [apply stepFallback_sound; exact hvp |].
    destruct rb; try (apply stepFallback_sound; exact hvp).
    destruct r_2 as [| rc rRest]; [apply stepFallback_sound; exact hvp |].
    destruct rc; try (apply stepFallback_sound; exact hvp).
    destruct rRest as [| rd rRest2].
    + split; [exact hvp | apply block_L_bounce].
    + destruct rd; try (split; [exact hvp | apply block_L_bounce]).
      destruct (N_cases2 n) as [-> | [-> | [a0 ->]]].
      * split; [exact hvp | eapply evstep_trans; [apply block_L_bounce | apply block_R1_a0]].
      * split; [exact hvp | eapply evstep_trans; [apply block_L_bounce | apply block_R1_a1]].
      * rewrite N_eqb_add_pos_0, N_eqb_add2_1, N_sub_add_cancel.
        split; [exact hvp | eapply evstep_trans; [apply block_L_bounce | apply block_R1]].
  - apply stepFallback_sound; exact hvp.
  - apply stepFallback_sound; exact hvp.
  - apply stepFallback_sound; exact hvp.
Qed.

Theorem stepCore_sound (m : Mode) (l r : list Item) (pf : Pref) (hvp : ValidPref pf) :
  BReach (encodeMode m (l ++ expandPrefAux 0 (pf_entries pf)) r) (stepCore m l r pf).
Proof.
  destruct m; unfold stepCore;
    try apply stepFallback_sound;
    try apply stepM6_sound;
    try apply stepM2_sound;
    try apply stepM4_sound;
    exact hvp.
Qed.

(* ===== Extra Small Block Lemmas & prefJump_lemma ===== *)

Lemma prefJump_lemma {pf : Pref} {u v ds mr : N} {ps : list PrefEntry} {r : list Item}
    (hvp : ValidPref pf) (he : pf_entries pf = PE u v ds mr :: ps)
    (hrem : 1 <= pf_rem pf) (hnz : notZHead r = true) :
  let pfR := popPrefHead ds ps in
  let pfSh := shiftPref pfR in
  2 <= u /\ ValidPref pfR /\ ValidPref pfSh /\
  (encodeMode M4 ([Ia1] ++ expandPrefAux 0 (pf_entries pf)) r -[ tm ]->*
   encodeMode M2 ([Ic1; Iz (v + 3); Ia1; Iz (u - 2); Ia1] ++ expandPrefAux 0 (pf_entries pfSh)) r).
Proof.
  cbv zeta.
  pose proof (validPref_head_bounds hvp he) as [Hrm H2u].
  pose proof (validPref_pop_fields hvp he) as [HvpR [HgeR _]].
  assert (Hge1 : pf_entries (popPrefHead ds ps) = [] \/ 1 <= pf_rem (popPrefHead ds ps)).
  { destruct HgeR as [H|H]; [left; exact H | right; lia]. }
  pose proof (proj1 (validPref_shift HvpR Hge1)) as HvpSh.
  repeat split; [lia | exact HvpR | exact HvpSh |].
  pose proof (stepM4_sound [Ia1] r pf hvp) as Hm4.
  destruct pf as [es rem]. cbn [pf_entries pf_rem] in *. subst es.
  unfold stepM4 in Hm4.
  assert (Hle : (1 <=? rem) = true) by (apply N.leb_le; exact hrem).
  rewrite Hle, hnz in Hm4. cbn [andb BReach] in Hm4.
  exact (proj2 Hm4).
Qed.

Lemma block_R1_univ (a0 : N) (lRest rRest : list Item) (hnz : notZHead rRest = true) :
  encodeMode M6 (Ic0 :: Iz (a0 + 2) :: Ic0 :: lRest) (Ia1 :: rRest) -[ tm ]->*
  encodeMode M2 (Ic1 :: Iz 1 :: Ia1 :: Iz a0 :: Ia1 :: lRest) rRest.
Proof.
  do 5 rle_step.
  eapply evstep_trans; [apply m4_a1_c0_two |].
  do 4 rle_step.
  destruct rRest as [| it tr].
  - rle_step. eapply evstep_trans; [apply m4_a1_c0_two |]. rle_step. evstep_close.
  - destruct it; try discriminate;
      rle_step; (eapply evstep_trans; [apply m4_a1_c0_two |]); rle_step; evstep_close.
Qed.

Lemma block_M2_C0ZC0_univ (a0 : N) (lA rRest : list Item) (hnz : notZHead rRest = true) :
  encodeMode M2 (Ic1 :: lA) (Ic0 :: Iz (a0 + 2) :: Ic0 :: rRest) -[ tm ]->*
  encodeMode M2 (Ic1 :: Iz 1 :: Ia1 :: Iz a0 :: Ia1 :: lA) rRest.
Proof.
  eapply evstep_trans; [apply block_M2_C0Z |].
  eapply evstep_trans; [apply block_M1_C0 |].
  apply block_R1_univ. exact hnz.
Qed.

Lemma block_M2_C0ZC1Z (a0 b : N) (lA rRest : list Item) :
  encodeMode M2 (Ic1 :: lA) (Ic0 :: Iz (a0 + 2) :: Ic1 :: Iz b :: rRest) -[ tm ]->*
  encodeMode M2 (Ic1 :: Iz b :: Ia1 :: Iz 0 :: Ic0 :: Iz a0 :: Ia1 :: lA) rRest.
Proof.
  eapply evstep_trans; [apply block_M2_C0Z |].
  do 6 rle_step.
  eapply evstep_trans; [apply m4_a1_c0_two |].
  rle_step.
  eapply evstep_trans; [apply block_M2_C0A1Z |].
  evstep_close.
Qed.

Lemma block_M2_T01Z (w b : N) (lRest rRest : list Item) :
  encodeMode M2 (Ic1 :: Iz w :: lRest) (It0 1 :: Iz b :: rRest) -[ tm ]->*
  encodeMode M2 (Ic1 :: Iz b :: It0 1 :: Iz w :: lRest) rRest.
Proof.
  do 5 rle_step. evstep_close.
Qed.

Lemma block_M2_Z (b : N) (lA rRest : list Item) (hnz : notZHead lA = true) :
  encodeMode M2 (Ic1 :: lA) (Iz b :: rRest) -[ tm ]->*
  encodeMode M2 (Ic1 :: Iz b :: lA) rRest.
Proof.
  destruct lA as [| it tl]; [rle_step; evstep_close |].
  destruct it; try discriminate; rle_step; evstep_close.
Qed.

Lemma block_M4_A1C0Z (x : N) (lRest r : list Item) :
  encodeMode M4 (Ia1 :: Ic0 :: Iz x :: lRest) r -[ tm ]->*
  encodeMode M2 (Ic1 :: Ia1 :: Iz x :: lRest) r.
Proof.
  destruct r as [| it tr]; [do 2 rle_step; evstep_close | destruct it; do 2 rle_step; evstep_close].
Qed.

Lemma block_M4_T00_c0 (v u : N) (lTail rTail : list Item) :
  encodeMode M4 (It0 0 :: Iz (v + 1) :: Ia1 :: Iz u :: Ia1 :: lTail) (Ic0 :: rTail) -[ tm ]->*
  encodeMode M4 (Ia1 :: Iz v :: Ia1 :: Iz u :: Ia1 :: lTail) (Ic0 :: Ic0 :: rTail).
Proof.
  rle_step. evstep_close.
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

Lemma block_L_bump_pair_gen (w : N) (tl r : list Item) (hnz : notZHead r = true) :
  encodeMode M4 (bump1 (Iz w :: Ia1 :: tl)) r -[ tm ]->*
  encodeMode M4 (bump1 tl) (Ic0 :: Iz w :: r).
Proof.
  destruct (N_cases1 w) as [-> | [w0 ->]].
  - pose proof (block_L_aa1 tl r) as H.
    rewrite (pushZPlus_of_notZHead 0 hnz) in H. exact H.
  - cbn [bump1]. rewrite N_eqb_add_pos_0, N_sub_add_cancel.
    pose proof (block_L_a1 w0 tl r) as H.
    rewrite (pushZPlus_of_notZHead (w0 + 1) hnz) in H. exact H.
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

Lemma block_L_t0_0 (lRest r : list Item) :
  encodeMode M4 (It0 0 :: lRest) r -[ tm ]->*
  encodeMode M4 (bump1 lRest) (Ic0 :: r).
Proof. rle_step. evstep_close. Qed.

Lemma block_L_t0_1 (lRest r : list Item) :
  encodeMode M4 (It0 1 :: lRest) r -[ tm ]->*
  encodeMode M4 (bump1 lRest) (Ic1 :: r).
Proof. rle_step. evstep_close. Qed.

Lemma block_L_t0_s (d0 : N) (lRest r : list Item) :
  encodeMode M4 (It0 (d0 + 2) :: lRest) r -[ tm ]->*
  encodeMode M4 (bump1 lRest) (It2 d0 :: r).
Proof.
  pose proof (stepRle1_sound M4 (It0 (d0 + 2) :: lRest) r) as H1.
  rle_simp H1.
  replace (d0 + 2 + 2 =? 1) with false in H1 by (symmetry; apply N.eqb_neq; lia).
  replace (d0 + 2 + 2 - 2) with (d0 + 2) in H1 by lia.
  rle_simp H1. exact H1.
Qed.

(* ===== Base-(3/2) Digit Algebra ===== *)

Lemma mod3_from_eq (a q r : N) (Heq : a = 3 * q + r) (Hr : r < 3) : a mod 3 = r.
Proof. symmetry. apply N.mod_unique with (q := q); [exact Hr | lia]. Qed.

Lemma N_mod3_cases (n : N) :
  exists q, (n = 3 * q /\ n / 3 = q /\ n mod 3 = 0) \/
            (n = 3 * q + 1 /\ n / 3 = q /\ n mod 3 = 1) \/
            (n = 3 * q + 2 /\ n / 3 = q /\ n mod 3 = 2).
Proof.
  exists (n / 3).
  pose proof (N.div_mod n 3 ltac:(lia)) as Hdm.
  pose proof (N.mod_upper_bound n 3 ltac:(lia)) as Hlt.
  destruct (N_cases2 (n mod 3)) as [H0 | [H1 | [m H2]]]; [left | right; left | right; right];
    repeat split; lia.
Qed.

Lemma N_mod2_cases (n : N) :
  exists q, (n = 2 * q /\ n / 2 = q /\ n mod 2 = 0) \/
            (n = 2 * q + 1 /\ n / 2 = q /\ n mod 2 = 1).
Proof.
  exists (n / 2).
  pose proof (N.div_mod n 2 ltac:(lia)) as Hdm.
  pose proof (N.mod_upper_bound n 2 ltac:(lia)) as Hlt.
  destruct (N_cases1 (n mod 2)) as [H0 | [m H1]]; [left | right]; repeat split; lia.
Qed.

Definition stepTag (t : SepTag) : SepTag :=
  match t with
  | TagC => TagT
  | TagT => Tag0
  | Tag0 => Tag1
  | Tag1 => Tag2
  | Tag2 => Tag0
  end.

Lemma tagAfter_zero (t : SepTag) : tagAfter t 0 = t.
Proof. destruct t; reflexivity. Qed.

Lemma tagAfter_mod3 (n : N) :
  mod3Tag (snd (divmod3 (n + 1))) = stepTag (mod3Tag (snd (divmod3 n))).
Proof.
  rewrite !mod3Tag_divmod3.
  destruct (N_mod3_cases n) as [q [[Hn [_ Hm]] | [[Hn [_ Hm]] | [Hn [_ Hm]]]]]; rewrite Hm.
  - rewrite (mod3_from_eq (n + 1) q 1 ltac:(lia) ltac:(lia)). reflexivity.
  - rewrite (mod3_from_eq (n + 1) q 2 ltac:(lia) ltac:(lia)). reflexivity.
  - rewrite (mod3_from_eq (n + 1) (q + 1) 0 ltac:(lia) ltac:(lia)). reflexivity.
Qed.

Lemma tagAfter_succ (t : SepTag) (n : N) : tagAfter t (n + 1) = stepTag (tagAfter t n).
Proof.
  destruct t; unfold tagAfter.
  - destruct (N_cases2 n) as [-> | [-> | [n' ->]]]; try reflexivity.
    rewrite !N_eqb_add_pos_0, ?N_eqb_add2_1, ?N_sub_add_cancel.
    replace (n' + 2 + 1 =? 1) with false by (symmetry; apply N.eqb_neq; lia).
    replace (n' + 2 + 1 - 2) with (n' + 1) by lia.
    apply tagAfter_mod3.
  - destruct (N_cases1 n) as [-> | [n' ->]]; try reflexivity.
    rewrite !N_eqb_add_pos_0, ?N_sub_add_cancel.
    replace (n' + 1 + 1 - 1) with (n' + 1) by lia.
    apply tagAfter_mod3.
  - apply tagAfter_mod3.
  - replace (n + 1 + 1) with ((n + 1) + 1) by lia. apply tagAfter_mod3.
  - replace (n + 1 + 2) with ((n + 2) + 1) by lia. apply tagAfter_mod3.
Qed.

Lemma tagAfter_add (t : SepTag) (a b : N) :
  tagAfter (tagAfter t a) b = tagAfter t (a + b).
Proof.
  induction b as [| b IH] using N.peano_ind.
  - rewrite N.add_0_r, tagAfter_zero. reflexivity.
  - replace (N.succ b) with (b + 1) by lia.
    replace (a + (b + 1)) with ((a + b) + 1) by lia.
    rewrite !tagAfter_succ, IH. reflexivity.
Qed.

Lemma negDw_zero (t : SepTag) : negDw t 0 = 0.
Proof. destruct t; reflexivity. Qed.

Lemma posDw_zero (t : SepTag) : posDw t 0 = 0.
Proof. destruct t; reflexivity. Qed.

Lemma negDw_succ (t : SepTag) (n : N) :
  negDw t (n + 1) = negDw t n + negDw (tagAfter t n) 1.
Proof.
  rewrite !negDw_eq_div.
  destruct t; unfold tagAfter; rewrite ?mod3Tag_divmod3.
  - destruct (N_cases2 n) as [-> | [-> | [n' ->]]]; try reflexivity.
    rewrite N_eqb_add_pos_0, N_eqb_add2_1, N_sub_add_cancel.
    destruct (N_mod3_cases n') as [q [[H [_ Hm]] | [[H [_ Hm]] | [H [_ Hm]]]]]; rewrite Hm;
      try (rewrite (div3_from_eq (n' + 2 + 1) (q + 1) 0 ltac:(lia) ltac:(lia)), (div3_from_eq (n' + 2) q 2 ltac:(lia) ltac:(lia)); cbn; lia);
      try (rewrite (div3_from_eq (n' + 2 + 1) (q + 1) 1 ltac:(lia) ltac:(lia)), (div3_from_eq (n' + 2) (q + 1) 0 ltac:(lia) ltac:(lia)); cbn; lia);
      try (rewrite (div3_from_eq (n' + 2 + 1) (q + 1) 2 ltac:(lia) ltac:(lia)), (div3_from_eq (n' + 2) (q + 1) 1 ltac:(lia) ltac:(lia)); cbn; lia).
  - destruct (N_cases1 n) as [-> | [n' ->]]; try reflexivity.
    rewrite N_eqb_add_pos_0, N_sub_add_cancel.
    destruct (N_mod3_cases n') as [q [[H [_ Hm]] | [[H [_ Hm]] | [H [_ Hm]]]]]; rewrite Hm;
      try (rewrite (div3_from_eq (n' + 1 + 1 + 1) (q + 1) 0 ltac:(lia) ltac:(lia)), (div3_from_eq (n' + 1 + 1) q 2 ltac:(lia) ltac:(lia)); cbn; lia);
      try (rewrite (div3_from_eq (n' + 1 + 1 + 1) (q + 1) 1 ltac:(lia) ltac:(lia)), (div3_from_eq (n' + 1 + 1) (q + 1) 0 ltac:(lia) ltac:(lia)); cbn; lia);
      try (rewrite (div3_from_eq (n' + 1 + 1 + 1) (q + 1) 2 ltac:(lia) ltac:(lia)), (div3_from_eq (n' + 1 + 1) (q + 1) 1 ltac:(lia) ltac:(lia)); cbn; lia).
  - destruct (N_mod3_cases n) as [q [[H [_ Hm]] | [[H [_ Hm]] | [H [_ Hm]]]]]; rewrite Hm;
      try (rewrite (div3_from_eq (n + 1 + 2) (q + 1) 0 ltac:(lia) ltac:(lia)), (div3_from_eq (n + 2) q 2 ltac:(lia) ltac:(lia)); cbn; lia);
      try (rewrite (div3_from_eq (n + 1 + 2) (q + 1) 1 ltac:(lia) ltac:(lia)), (div3_from_eq (n + 2) (q + 1) 0 ltac:(lia) ltac:(lia)); cbn; lia);
      try (rewrite (div3_from_eq (n + 1 + 2) (q + 1) 2 ltac:(lia) ltac:(lia)), (div3_from_eq (n + 2) (q + 1) 1 ltac:(lia) ltac:(lia)); cbn; lia).
  - destruct (N_mod3_cases n) as [q [[H [Hd Hm]] | [[H [Hd Hm]] | [H [Hd Hm]]]]]; rewrite Hd.
    + rewrite (mod3_from_eq (n + 1) q 1 ltac:(lia) ltac:(lia)), (div3_from_eq (n + 1) q 1 ltac:(lia) ltac:(lia)). cbn. lia.
    + rewrite (mod3_from_eq (n + 1) q 2 ltac:(lia) ltac:(lia)), (div3_from_eq (n + 1) q 2 ltac:(lia) ltac:(lia)). cbn. lia.
    + rewrite (mod3_from_eq (n + 1) (q + 1) 0 ltac:(lia) ltac:(lia)), (div3_from_eq (n + 1) (q + 1) 0 ltac:(lia) ltac:(lia)). cbn. lia.
  - destruct (N_mod3_cases n) as [q [[H [_ Hm]] | [[H [_ Hm]] | [H [_ Hm]]]]].
    + rewrite (mod3_from_eq (n + 2) q 2 ltac:(lia) ltac:(lia)), (div3_from_eq (n + 1 + 1) q 2 ltac:(lia) ltac:(lia)), (div3_from_eq (n + 1) q 1 ltac:(lia) ltac:(lia)). cbn. lia.
    + rewrite (mod3_from_eq (n + 2) (q + 1) 0 ltac:(lia) ltac:(lia)), (div3_from_eq (n + 1 + 1) (q + 1) 0 ltac:(lia) ltac:(lia)), (div3_from_eq (n + 1) q 2 ltac:(lia) ltac:(lia)). cbn. lia.
    + rewrite (mod3_from_eq (n + 2) (q + 1) 1 ltac:(lia) ltac:(lia)), (div3_from_eq (n + 1 + 1) (q + 1) 1 ltac:(lia) ltac:(lia)), (div3_from_eq (n + 1) (q + 1) 0 ltac:(lia) ltac:(lia)). cbn. lia.
Qed.

Lemma posDw_succ (t : SepTag) (n : N) :
  posDw t (n + 1) = posDw t n + posDw (tagAfter t n) 1.
Proof.
  destruct t; unfold posDw, tagAfter.
  - destruct (N_cases2 n) as [-> | [-> | [n' ->]]]; try reflexivity.
    rewrite !N_eqb_add_pos_0, ?N_eqb_add2_1.
    assert (H1 : 1 <=? n' + 2 + 1 = true) by (apply N.leb_le; lia).
    assert (H2 : 1 <=? n' + 2 = true) by (apply N.leb_le; lia).
    rewrite H1, H2. destruct (snd (divmod3 (n' + 2 - 2))); reflexivity.
  - destruct (N_cases1 n) as [-> | [n' ->]]; try reflexivity.
    rewrite N_eqb_add_pos_0. destruct (snd (divmod3 (n' + 1 - 1))); reflexivity.
  - destruct (snd (divmod3 n)); reflexivity.
  - destruct (snd (divmod3 (n + 1))); reflexivity.
  - destruct (snd (divmod3 (n + 2))); reflexivity.
Qed.

Lemma outCnt0_succ (k : N) :
  outCnt0 (k + 1) = outCnt0 k + (if (k mod 3) =? 0 then 0 else 1).
Proof.
  rewrite !outCnt0_eq_div.
  destruct (N_mod3_cases k) as [q [[H [Hd Hm]] | [[H [Hd Hm]] | [H [Hd Hm]]]]]; rewrite Hd, Hm.
  - rewrite (div3_from_eq (k + 1) q 1 ltac:(lia) ltac:(lia)), (mod3_from_eq (k + 1) q 1 ltac:(lia) ltac:(lia)). cbn [N.eqb Pos.eqb]. lia.
  - rewrite (div3_from_eq (k + 1) q 2 ltac:(lia) ltac:(lia)), (mod3_from_eq (k + 1) q 2 ltac:(lia) ltac:(lia)). cbn [N.eqb Pos.eqb]. lia.
  - rewrite (div3_from_eq (k + 1) (q + 1) 0 ltac:(lia) ltac:(lia)), (mod3_from_eq (k + 1) (q + 1) 0 ltac:(lia) ltac:(lia)). cbn [N.eqb Pos.eqb]. lia.
Qed.

Lemma outCnt_zero (t : SepTag) : outCnt t 0 = 0.
Proof. destruct t; reflexivity. Qed.

Lemma outCnt_succ (t : SepTag) (n : N) :
  outCnt t (n + 1) = outCnt t n +
    match tagAfter t n with TagC | Tag0 => 0 | _ => 1 end.
Proof.
  destruct t; unfold outCnt, tagAfter; rewrite ?mod3Tag_divmod3.
  - destruct (N_cases2 n) as [-> | [-> | [n' ->]]]; try reflexivity.
    assert (H1 : n' + 2 + 1 <=? 1 = false) by (apply N.leb_gt; lia).
    assert (H2 : n' + 2 <=? 1 = false) by (apply N.leb_gt; lia).
    rewrite ?N_eqb_add_pos_0, ?N_eqb_add2_1, H1, H2, N_sub_add_cancel. replace (n' + 2 + 1 - 2) with (n' + 1) by lia.
    rewrite outCnt0_succ. destruct (N_mod3_cases n') as [q [[_ [_ Hm]] | [[_ [_ Hm]] | [_ [_ Hm]]]]]; rewrite Hm; cbn [N.eqb Pos.eqb]; lia.
  - destruct (N_cases1 n) as [-> | [n' ->]]; try reflexivity.
    rewrite !N_eqb_add_pos_0, ?N_sub_add_cancel.
    replace (n' + 1 + 1 - 1) with (n' + 1) by lia.
    rewrite outCnt0_succ. destruct (N_mod3_cases n') as [q [[_ [_ Hm]] | [[_ [_ Hm]] | [_ [_ Hm]]]]]; rewrite Hm; cbn [N.eqb Pos.eqb]; lia.
  - rewrite outCnt0_succ. destruct (N_mod3_cases n) as [q [[_ [_ Hm]] | [[_ [_ Hm]] | [_ [_ Hm]]]]]; rewrite Hm; cbn [N.eqb Pos.eqb]; lia.
  - destruct (N_cases2 n) as [-> | [-> | [n' ->]]]; try reflexivity.
    rewrite !N_eqb_add_pos_0, ?N_eqb_add2_1, ?N_sub_add_cancel.
    replace (n' + 2 + 1 =? 1) with false by (symmetry; apply N.eqb_neq; lia).
    replace (n' + 2 + 1 - 2) with (n' + 1) by lia.
    rewrite outCnt0_succ.
    destruct (N_mod3_cases n') as [q [[H [_ Hm]] | [[H [_ Hm]] | [H [_ Hm]]]]]; rewrite Hm;
      [rewrite (mod3_from_eq (n' + 2 + 1) (q + 1) 0 ltac:(lia) ltac:(lia))
      |rewrite (mod3_from_eq (n' + 2 + 1) (q + 1) 1 ltac:(lia) ltac:(lia))
      |rewrite (mod3_from_eq (n' + 2 + 1) (q + 1) 2 ltac:(lia) ltac:(lia))]; cbn [N.eqb Pos.eqb]; lia.
  - destruct (N_cases1 n) as [-> | [n' ->]]; try reflexivity.
    rewrite !N_eqb_add_pos_0, ?N_sub_add_cancel.
    replace (n' + 1 + 1 - 1) with (n' + 1) by lia.
    rewrite outCnt0_succ.
    destruct (N_mod3_cases n') as [q [[H [_ Hm]] | [[H [_ Hm]] | [H [_ Hm]]]]]; rewrite Hm;
      [rewrite (mod3_from_eq (n' + 1 + 2) (q + 1) 0 ltac:(lia) ltac:(lia))
      |rewrite (mod3_from_eq (n' + 1 + 2) (q + 1) 1 ltac:(lia) ltac:(lia))
      |rewrite (mod3_from_eq (n' + 1 + 2) (q + 1) 2 ltac:(lia) ltac:(lia))]; cbn [N.eqb Pos.eqb]; lia.
Qed.

Lemma outCnt_mono (t : SepTag) {a b : N} (h : a <= b) : outCnt t a <= outCnt t b.
Proof.
  replace b with (a + (b - a)) by lia.
  generalize (b - a) as d. intro d.
  induction d as [| d IH] using N.peano_ind.
  - rewrite N.add_0_r. lia.
  - replace (a + N.succ d) with ((a + d) + 1) by lia.
    rewrite outCnt_succ. lia.
Qed.

Lemma outCnt0_invOut0 (a : N) : outCnt0 (invOut0 a) <= a.
Proof.
  rewrite outCnt0_eq_div, invOut0_eq_div.
  destruct (N_mod2_cases a) as [q [[H [Hd Hm]] | [H [Hd Hm]]]]; rewrite Hd, Hm; cbn [N.eqb Pos.eqb].
  - rewrite (div3_from_eq (3 * q + 1) q 1 ltac:(lia) ltac:(lia)), (mod3_from_eq (3 * q + 1) q 1 ltac:(lia) ltac:(lia)). cbn [N.eqb Pos.eqb]. lia.
  - rewrite (div3_from_eq (3 * q + 2) q 2 ltac:(lia) ltac:(lia)), (mod3_from_eq (3 * q + 2) q 2 ltac:(lia) ltac:(lia)). cbn [N.eqb Pos.eqb]. lia.
Qed.

Lemma outCnt_invOut (t : SepTag) (a : N) : outCnt t (invOut t a) <= a.
Proof.
  destruct t; unfold outCnt, invOut.
  - destruct (N_cases1 a) as [-> | [a' ->]]; [cbn; lia |].
    rewrite N_eqb_add_pos_0, N_sub_add_cancel.
    assert (Hgt : invOut0 a' + 2 <=? 1 = false) by (apply N.leb_gt; lia).
    rewrite Hgt, N_sub_add_cancel. pose proof (outCnt0_invOut0 a'). lia.
  - destruct (N_cases1 a) as [-> | [a' ->]]; [cbn; lia |].
    rewrite N_eqb_add_pos_0, N_sub_add_cancel.
    rewrite N_eqb_add_pos_0, N_sub_add_cancel. pose proof (outCnt0_invOut0 a'). lia.
  - apply outCnt0_invOut0.
  - destruct (N_cases2 a) as [-> | [-> | [a' ->]]]; [cbn; lia | cbn; lia |].
    rewrite N_eqb_add_pos_0, N_eqb_add2_1, N_sub_add_cancel.
    rewrite N_eqb_add_pos_0, N_eqb_add2_1, N_sub_add_cancel. pose proof (outCnt0_invOut0 a'). lia.
  - destruct (N_cases1 a) as [-> | [a' ->]]; [cbn; lia |].
    rewrite N_eqb_add_pos_0, N_sub_add_cancel.
    rewrite N_eqb_add_pos_0, N_sub_add_cancel. pose proof (outCnt0_invOut0 a'). lia.
Qed.

Lemma outCnt_le_self (t : SepTag) (n : N) : outCnt t n <= n.
Proof.
  induction n as [| n IH] using N.peano_ind.
  - rewrite outCnt_zero. lia.
  - replace (N.succ n) with (n + 1) by lia.
    rewrite outCnt_succ. destruct (tagAfter t n); lia.
Qed.

Lemma outCnt_capClamp (t : SepTag) (a : N) : outCnt t (capClamp (invOut t a)) <= a.
Proof.
  eapply N.le_trans; [apply outCnt_mono; unfold capClamp; apply N.le_min_l | apply outCnt_invOut].
Qed.

Lemma localAdd0_succ (k : N) :
  localAdd0 (k + 1) = localAdd0 k + (if (k mod 3) =? 2 then 2 else 0).
Proof.
  rewrite !localAdd0_eq_div.
  destruct (N_mod3_cases k) as [q [[H [Hd Hm]] | [[H [Hd Hm]] | [H [Hd Hm]]]]]; rewrite Hd, Hm.
  - rewrite (div3_from_eq (k + 1) q 1 ltac:(lia) ltac:(lia)). cbn [N.eqb Pos.eqb]. lia.
  - rewrite (div3_from_eq (k + 1) q 2 ltac:(lia) ltac:(lia)). cbn [N.eqb Pos.eqb]. lia.
  - rewrite (div3_from_eq (k + 1) (q + 1) 0 ltac:(lia) ltac:(lia)). cbn [N.eqb Pos.eqb]. lia.
Qed.

Lemma localAdd_zero (t : SepTag) : localAdd t 0 = 0.
Proof. destruct t; reflexivity. Qed.

Lemma localAdd_succ (t : SepTag) (n : N) :
  localAdd t (n + 1) = localAdd t n + match tagAfter t n with Tag2 => 2 | _ => 0 end.
Proof.
  destruct t; unfold localAdd, tagAfter; rewrite ?mod3Tag_divmod3.
  - destruct (N_cases2 n) as [-> | [-> | [n' ->]]]; try reflexivity.
    assert (H1 : n' + 2 + 1 <=? 1 = false) by (apply N.leb_gt; lia).
    assert (H2 : n' + 2 <=? 1 = false) by (apply N.leb_gt; lia).
    rewrite ?N_eqb_add_pos_0, ?N_eqb_add2_1, H1, H2, N_sub_add_cancel. replace (n' + 2 + 1 - 2) with (n' + 1) by lia.
    rewrite localAdd0_succ. destruct (N_mod3_cases n') as [q [[_ [_ Hm]] | [[_ [_ Hm]] | [_ [_ Hm]]]]]; rewrite Hm; cbn [N.eqb Pos.eqb]; lia.
  - destruct (N_cases1 n) as [-> | [n' ->]]; try reflexivity.
    rewrite !N_eqb_add_pos_0, ?N_sub_add_cancel.
    replace (n' + 1 + 1 - 1) with (n' + 1) by lia.
    rewrite localAdd0_succ. destruct (N_mod3_cases n') as [q [[_ [_ Hm]] | [[_ [_ Hm]] | [_ [_ Hm]]]]]; rewrite Hm; cbn [N.eqb Pos.eqb]; lia.
  - rewrite localAdd0_succ. destruct (N_mod3_cases n) as [q [[_ [_ Hm]] | [[_ [_ Hm]] | [_ [_ Hm]]]]]; rewrite Hm; cbn [N.eqb Pos.eqb]; lia.
  - destruct (N_cases2 n) as [-> | [-> | [n' ->]]]; try reflexivity.
    assert (H1 : n' + 2 + 1 <=? 1 = false) by (apply N.leb_gt; lia).
    assert (H2 : n' + 2 <=? 1 = false) by (apply N.leb_gt; lia).
    rewrite ?N_eqb_add_pos_0, ?N_eqb_add2_1, H1, H2, N_sub_add_cancel. replace (n' + 2 + 1 - 2) with (n' + 1) by lia.
    rewrite localAdd0_succ.
    destruct (N_mod3_cases n') as [q [[H [_ Hm]] | [[H [_ Hm]] | [H [_ Hm]]]]]; rewrite Hm;
      [rewrite (mod3_from_eq (n' + 2 + 1) (q + 1) 0 ltac:(lia) ltac:(lia))
      |rewrite (mod3_from_eq (n' + 2 + 1) (q + 1) 1 ltac:(lia) ltac:(lia))
      |rewrite (mod3_from_eq (n' + 2 + 1) (q + 1) 2 ltac:(lia) ltac:(lia))]; cbn [N.eqb Pos.eqb]; lia.
  - destruct (N_cases1 n) as [-> | [n' ->]]; try reflexivity.
    rewrite !N_eqb_add_pos_0, ?N_sub_add_cancel.
    replace (n' + 1 + 1 - 1) with (n' + 1) by lia.
    rewrite localAdd0_succ.
    destruct (N_mod3_cases n') as [q [[H [_ Hm]] | [[H [_ Hm]] | [H [_ Hm]]]]]; rewrite Hm;
      [rewrite (mod3_from_eq (n' + 1 + 2) (q + 1) 0 ltac:(lia) ltac:(lia))
      |rewrite (mod3_from_eq (n' + 1 + 2) (q + 1) 1 ltac:(lia) ltac:(lia))
      |rewrite (mod3_from_eq (n' + 1 + 2) (q + 1) 2 ltac:(lia) ltac:(lia))]; cbn [N.eqb Pos.eqb]; lia.
Qed.

Lemma negDw_le_div (nt : SepTag) (m : N) : negDw nt m <= (m + 2) / 3.
Proof.
  rewrite negDw_eq_div. destruct nt; apply N.Div0.div_le_mono; lia.
Qed.

Lemma outCnt0_le_bound (k : N) : (outCnt0 k + 3) / 3 <= 1 + localAdd0 k.
Proof.
  rewrite outCnt0_eq_div, localAdd0_eq_div.
  destruct (N_mod3_cases k) as [q [[_ [Hd Hm]] | [[_ [Hd Hm]] | [_ [Hd Hm]]]]]; rewrite Hd, Hm; cbn [N.eqb Pos.eqb].
  - assert (H : 2 * q + 0 + 3 <= 3 * (1 + 2 * q)) by lia.
    eapply N.le_trans; [apply N.Div0.div_le_mono; exact H |].
    rewrite (div3_from_eq (3 * (1 + 2 * q)) (1 + 2 * q) 0 ltac:(lia) ltac:(lia)). lia.
  - assert (H : 2 * q + 0 + 3 <= 3 * (1 + 2 * q)) by lia.
    eapply N.le_trans; [apply N.Div0.div_le_mono; exact H |].
    rewrite (div3_from_eq (3 * (1 + 2 * q)) (1 + 2 * q) 0 ltac:(lia) ltac:(lia)). lia.
  - assert (H : 2 * q + 1 + 3 <= 3 * (1 + 2 * q) + 2) by lia.
    eapply N.le_trans; [apply N.Div0.div_le_mono; exact H |].
    rewrite (div3_from_eq (3 * (1 + 2 * q) + 2) (1 + 2 * q) 2 ltac:(lia) ltac:(lia)). lia.
Qed.

Lemma b_ge_two_carry (t nt : SepTag) {b : N} (hb : 3 <= b) (n : N) :
  2 + negDw nt (outCnt t n) <= b + localAdd t n + posDw nt (outCnt t n).
Proof.
  pose proof (negDw_le_div nt (outCnt t n)) as Hnd.
  assert (Hout : (outCnt t n + 2) / 3 <= 1 + localAdd t n).
  { destruct t; unfold outCnt, localAdd.
    - destruct (N_cases2 n) as [-> | [-> | [n' ->]]]; [cbn; lia | cbn; lia |].
      assert (Hgt : n' + 2 <=? 1 = false) by (apply N.leb_gt; lia).
      rewrite Hgt, N_sub_add_cancel.
      replace (1 + outCnt0 n' + 2) with (outCnt0 n' + 3) by lia. apply outCnt0_le_bound.
    - destruct (N_cases1 n) as [-> | [n' ->]]; [cbn; lia |].
      rewrite N_eqb_add_pos_0, N_sub_add_cancel.
      replace (1 + outCnt0 n' + 2) with (outCnt0 n' + 3) by lia. apply outCnt0_le_bound.
    - eapply N.le_trans; [apply N.Div0.div_le_mono; instantiate (1 := outCnt0 n + 3); lia | apply outCnt0_le_bound].
    - destruct (N_cases2 n) as [-> | [-> | [n' ->]]]; [cbn; lia | cbn; lia |].
      assert (Hgt : n' + 2 <=? 1 = false) by (apply N.leb_gt; lia).
      rewrite N_eqb_add_pos_0, N_eqb_add2_1, Hgt, N_sub_add_cancel.
      pose proof (outCnt0_le_bound n') as H1.
      replace (2 + outCnt0 n' + 2) with ((outCnt0 n' + 1) + 3) by lia.
      assert (H2 : (outCnt0 n' + 1 + 3) / 3 <= (outCnt0 n' + 3) / 3 + 1).
      { destruct (N_mod3_cases (outCnt0 n' + 3)) as [q [[Heq [Hd _]] | [[Heq [Hd _]] | [Heq [Hd _]]]]]; rewrite Hd;
        [rewrite (div3_from_eq (outCnt0 n' + 1 + 3) q 1 ltac:(lia) ltac:(lia))
        |rewrite (div3_from_eq (outCnt0 n' + 1 + 3) q 2 ltac:(lia) ltac:(lia))
        |rewrite (div3_from_eq (outCnt0 n' + 1 + 3) (q + 1) 0 ltac:(lia) ltac:(lia))]; lia. }
      lia.
    - destruct (N_cases1 n) as [-> | [n' ->]]; [cbn; lia |].
      rewrite N_eqb_add_pos_0, N_sub_add_cancel.
      replace (1 + outCnt0 n' + 2) with (outCnt0 n' + 3) by lia.
      pose proof (outCnt0_le_bound n'). lia. }
  lia.
Qed.

Lemma carry1_adj_eq (b : N) (nt : SepTag) :
  b + posDw nt 1 - negDw nt 1 =
  match nt with TagC => b + 2 | Tag0 => b - 1 | _ => b end.
Proof. destruct nt; cbn; lia. Qed.

Lemma carry1_adj2_eq (b : N) (nt : SepTag) :
  b + 2 + posDw nt 1 - negDw nt 1 =
  match nt with TagC => b + 4 | Tag0 => b + 1 | _ => b + 2 end.
Proof. destruct nt; cbn; lia. Qed.

Lemma carry1_adj3_eq (b : N) (nt : SepTag) :
  b + 1 + 2 + posDw nt 1 - negDw nt 1 =
  match nt with TagC => b + 5 | Tag0 => b + 2 | _ => b + 3 end.
Proof. destruct nt; cbn; lia. Qed.

Lemma peekTag_emitSep (t : SepTag) (rest : list Item) :
  peekTag (emitSep t rest) = Some t.
Proof. destruct t; reflexivity. Qed.

(* ===== Carry1Ext: Unified Single-Carry Soundness Relation ===== *)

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

(* ===== carryOk_f & Multi-Carry Soundness (carryN_f, carryN_cap_f, baseCapLS, carryN_try_f, carryNFast) ===== *)

Fixpoint carryOk_f (fuel : nat) (r : list Item) (k : N) : Prop :=
  if k =? 0 then True
  else
    match fuel with
    | O => False
    | S fuel' =>
      match r with
      | Ic0 :: Ic0 :: r1 =>
        if k =? 1 then True
        else match r1 with
             | Iz b :: rest => 3 <= b /\ exists nt, peekTag rest = Some nt /\ carryOk_f fuel' rest (outCnt TagC k)
             | _ => False
             end
      | Ic1 :: r1 =>
        if k =? 1 then True
        else match r1 with
             | Iz b :: rest => 3 <= b /\ exists nt, peekTag rest = Some nt /\ carryOk_f fuel' rest (outCnt Tag0 k)
             | _ => False
             end
      | It0 d :: Iz b :: rest =>
        d = 0 /\ 3 <= b /\ exists nt, peekTag rest = Some nt /\ carryOk_f fuel' rest (outCnt TagT k)
      | Ic0 :: It0 d :: Iz b :: rest =>
        d = 1 /\ 3 <= b /\ exists nt, peekTag rest = Some nt /\ carryOk_f fuel' rest (outCnt Tag1 k)
      | Ic0 :: Iz z0 :: Ic0 :: Iz b :: rest =>
        z0 = 0 /\ 3 <= b /\ exists nt, peekTag rest = Some nt /\ carryOk_f fuel' rest (outCnt Tag2 k)
      | _ => False
      end
    end.

Lemma carryOk_f_zero (fuel : nat) (r : list Item) : carryOk_f fuel r 0.
Proof. destruct fuel; reflexivity. Qed.

Lemma carryOk_f_mono_fuel : forall (f1 f2 : nat) (r : list Item) (k : N),
  (f1 <= f2)%nat -> carryOk_f f1 r k -> carryOk_f f2 r k.
Proof.
  induction f1 as [| f1 IH]; intros f2 r k Hle Hok.
  - destruct (N.eqb_spec k 0) as [-> | Hnz]; [apply carryOk_f_zero |].
    cbn [carryOk_f] in Hok. apply N.eqb_neq in Hnz. rewrite Hnz in Hok. contradiction.
  - destruct f2 as [| f2]; [lia |].
    destruct (N.eqb_spec k 0) as [-> | Hnz]; [apply carryOk_f_zero |].
    apply N.eqb_neq in Hnz. cbn [carryOk_f] in Hok |- *. rewrite Hnz in Hok |- *.
    destruct r as [| x1 r1]; [exact Hok |].
    destruct x1; try exact Hok.
    + destruct r1 as [| x2 r2]; [exact Hok |].
      destruct x2; try exact Hok.
      * destruct (N.eqb_spec k 1) as [-> | Hk1]; [exact I |].
        destruct r2 as [| x3 r3]; [exact Hok |].
        destruct x3; try exact Hok.
        destruct Hok as [Hb [nt [Hnt Hrec]]].
        split; [exact Hb | exists nt; split; [exact Hnt | apply (IH f2); [lia | exact Hrec]]].
      * destruct r2 as [| x3 r3]; [exact Hok |].
        destruct x3; try exact Hok.
        destruct r3 as [| x4 r4]; [exact Hok |].
        destruct x4; try exact Hok.
        destruct Hok as [Hz [Hb [nt [Hnt Hrec]]]].
        repeat split; try assumption. exists nt; split; [exact Hnt | apply (IH f2); [lia | exact Hrec]].
      * destruct r2 as [| x3 r3]; [exact Hok |].
        destruct x3; try exact Hok.
        destruct Hok as [Hd [Hb [nt [Hnt Hrec]]]].
        repeat split; try assumption. exists nt; split; [exact Hnt | apply (IH f2); [lia | exact Hrec]].
    + destruct (N.eqb_spec k 1) as [-> | Hk1]; [exact I |].
      destruct r1 as [| x2 r2]; [exact Hok |].
      destruct x2; try exact Hok.
      destruct Hok as [Hb [nt [Hnt Hrec]]].
      split; [exact Hb | exists nt; split; [exact Hnt | apply (IH f2); [lia | exact Hrec]]].
    + destruct r1 as [| x2 r2]; [exact Hok |].
      destruct x2; try exact Hok.
      destruct Hok as [Hd [Hb [nt [Hnt Hrec]]]].
      repeat split; try assumption. exists nt; split; [exact Hnt | apply (IH f2); [lia | exact Hrec]].
Qed.

Lemma carryOk_f_mono_k : forall (fuel : nat) (r : list Item) (k1 k2 : N),
  k1 <= k2 -> carryOk_f fuel r k2 -> carryOk_f fuel r k1.
Proof.
  induction fuel as [| fuel IH]; intros r k1 k2 Hle Hok.
  - destruct (N.eqb_spec k1 0) as [-> | Hk1]; [apply carryOk_f_zero |].
    assert (Hk2 : (k2 =? 0) = false) by (apply N.eqb_neq; lia).
    cbn [carryOk_f] in Hok. rewrite Hk2 in Hok. contradiction.
  - destruct (N.eqb_spec k1 0) as [-> | Hk1]; [apply carryOk_f_zero |].
    assert (Hk2 : (k2 =? 0) = false) by (apply N.eqb_neq; lia).
    assert (Hk1' : (k1 =? 0) = false) by (apply N.eqb_neq; lia).
    cbn [carryOk_f] in Hok |- *. rewrite Hk2 in Hok. rewrite Hk1'.
    destruct r as [| x1 r1]; [exact Hok |].
    destruct x1; try exact Hok.
    + destruct r1 as [| x2 r2]; [exact Hok |].
      destruct x2; try exact Hok.
      * destruct (N.eqb_spec k1 1) as [-> | Hk1_1]; [exact I |].
        assert (Hk2_1 : (k2 =? 1) = false) by (apply N.eqb_neq; lia).
        rewrite Hk2_1 in Hok.
        destruct r2 as [| x3 r3]; [exact Hok |].
        destruct x3; try exact Hok.
        destruct Hok as [Hb [nt [Hnt Hrec]]].
        split; [exact Hb | exists nt; split; [exact Hnt | eapply IH; [apply outCnt_mono; exact Hle | exact Hrec]]].
      * destruct r2 as [| x3 r3]; [exact Hok |].
        destruct x3; try exact Hok.
        destruct r3 as [| x4 r4]; [exact Hok |].
        destruct x4; try exact Hok.
        destruct Hok as [Hz [Hb [nt [Hnt Hrec]]]].
        repeat split; try assumption. exists nt; split; [exact Hnt | eapply IH; [apply outCnt_mono; exact Hle | exact Hrec]].
      * destruct r2 as [| x3 r3]; [exact Hok |].
        destruct x3; try exact Hok.
        destruct Hok as [Hd [Hb [nt [Hnt Hrec]]]].
        repeat split; try assumption. exists nt; split; [exact Hnt | eapply IH; [apply outCnt_mono; exact Hle | exact Hrec]].
    + destruct (N.eqb_spec k1 1) as [-> | Hk1_1]; [exact I |].
      assert (Hk2_1 : (k2 =? 1) = false) by (apply N.eqb_neq; lia).
      rewrite Hk2_1 in Hok.
      destruct r1 as [| x2 r2]; [exact Hok |].
      destruct x2; try exact Hok.
      destruct Hok as [Hb [nt [Hnt Hrec]]].
      split; [exact Hb | exists nt; split; [exact Hnt | eapply IH; [apply outCnt_mono; exact Hle | exact Hrec]]].
    + destruct r1 as [| x2 r2]; [exact Hok |].
      destruct x2; try exact Hok.
      destruct Hok as [Hd [Hb [nt [Hnt Hrec]]]].
      repeat split; try assumption. exists nt; split; [exact Hnt | eapply IH; [apply outCnt_mono; exact Hle | exact Hrec]].
Qed.

Lemma carryOk_f_peekTag (fuel : nat) (r : list Item) (k : N)
    (hk : 1 <= k) (hok : carryOk_f fuel r k) :
  exists nt, peekTag r = Some nt.
Proof.
  destruct fuel as [| fuel']; [cbn [carryOk_f] in hok; replace (k =? 0) with false in hok by (symmetry; apply N.eqb_neq; lia); contradiction |].
  cbn [carryOk_f] in hok. replace (k =? 0) with false in hok by (symmetry; apply N.eqb_neq; lia).
  destruct r as [| x1 r1]; [contradiction |].
  destruct x1; try contradiction.
  - destruct r1 as [| x2 r2]; [contradiction |].
    destruct x2; try contradiction.
    + exists TagC. reflexivity.
    + destruct r2 as [| x3 r3]; [contradiction |].
      destruct x3; try contradiction.
      destruct r3 as [| x4 r4]; [contradiction |].
      destruct x4; try contradiction.
      destruct hok as [Hz _]. subst n. exists Tag2. reflexivity.
    + destruct r2 as [| x3 r3]; [contradiction |].
      destruct x3; try contradiction.
      destruct hok as [Hd _]. subst n. exists Tag1. reflexivity.
  - exists Tag0. reflexivity.
  - destruct r1 as [| x2 r2]; [contradiction |].
    destruct x2; try contradiction.
    destruct hok as [Hd _]. subst n. exists TagT. reflexivity.
Qed.

Lemma carryN_f_zero (fuel : nat) (r : list Item) : carryN_f fuel r 0 = r.
Proof. destruct fuel; reflexivity. Qed.

Lemma carryN_f_layer_form (fuel : nat) (t nt : SepTag) (b : N) (rest : list Item)
    (hpt : peekTag rest = Some nt) (j : N) :
  carryN_f (S fuel) (emitSep t (Iz b :: rest)) j =
  emitSep (tagAfter t j)
    (Iz (b + localAdd t j + posDw nt (outCnt t j) - negDw nt (outCnt t j)) ::
     carryN_f fuel rest (outCnt t j)).
Proof.
  destruct (N_cases2 j) as [-> | [-> | [j2 ->]]].
  - rewrite carryN_f_zero, outCnt_zero, localAdd_zero, posDw_zero, negDw_zero, tagAfter_zero, carryN_f_zero.
    repeat (first [reflexivity | lia | f_equal]).
  - destruct t; cbn [emitSep carryN_f N.eqb Pos.eqb];
      try (rewrite hpt; reflexivity).
    + replace (outCnt TagC 1) with 0 by reflexivity.
      replace (localAdd TagC 1) with 0 by reflexivity.
      replace (tagAfter TagC 1) with TagT by reflexivity.
      rewrite carryN_f_zero, posDw_zero, negDw_zero. cbn [emitSep].
      repeat (first [reflexivity | lia | f_equal]).
    + replace (outCnt Tag0 1) with 0 by reflexivity.
      replace (localAdd Tag0 1) with 0 by reflexivity.
      replace (tagAfter Tag0 1) with Tag1 by reflexivity.
      rewrite carryN_f_zero, posDw_zero, negDw_zero. cbn [emitSep].
      repeat (first [reflexivity | lia | f_equal]).
  - destruct t; cbn [emitSep carryN_f];
      rewrite ?N_eqb_add_pos_0, ?N_eqb_add2_1, hpt; reflexivity.
Qed.

Lemma carryN_f_fuel_irrel : forall (f1 f2 : nat) (r : list Item) (k : N),
  (f1 <= f2)%nat -> carryOk_f f1 r k -> carryN_f f2 r k = carryN_f f1 r k.
Proof.
  induction f1 as [| f1 IH]; intros f2 r k Hle Hok.
  - destruct (N.eqb_spec k 0) as [-> | Hnz]; [rewrite !carryN_f_zero; reflexivity |].
    cbn [carryOk_f] in Hok. apply N.eqb_neq in Hnz. rewrite Hnz in Hok. contradiction.
  - destruct f2 as [| f2]; [lia |].
    destruct (N.eqb_spec k 0) as [-> | Hnz]; [rewrite !carryN_f_zero; reflexivity |].
    apply N.eqb_neq in Hnz. cbn [carryOk_f] in Hok. rewrite Hnz in Hok.
    cbn [carryN_f]. rewrite Hnz.
    destruct r as [| x1 r1]; [contradiction |].
    destruct x1; try contradiction.
    + destruct r1 as [| x2 r2]; [contradiction |].
      destruct x2; try contradiction.
      * destruct (N.eqb_spec k 1) as [-> | Hk1]; [reflexivity |].
        destruct r2 as [| x3 r3]; [contradiction |].
        destruct x3; try contradiction.
        destruct Hok as [_ [nt [Hnt Hrec]]]. rewrite Hnt.
        rewrite (IH f2 r3 (outCnt TagC k) ltac:(lia) Hrec). reflexivity.
      * destruct r2 as [| x3 r3]; [contradiction |].
        destruct x3; try contradiction.
        destruct r3 as [| x4 r4]; [contradiction |].
        destruct x4; try contradiction.
        destruct Hok as [Hz [_ [nt [Hnt Hrec]]]]. subst n. cbn [N.eqb]. rewrite Hnt.
        rewrite (IH f2 r4 (outCnt Tag2 k) ltac:(lia) Hrec). reflexivity.
      * destruct r2 as [| x3 r3]; [contradiction |].
        destruct x3; try contradiction.
        destruct Hok as [Hd [_ [nt [Hnt Hrec]]]]. subst n. cbn [N.eqb Pos.eqb]. rewrite Hnt.
        rewrite (IH f2 r3 (outCnt Tag1 k) ltac:(lia) Hrec). reflexivity.
    + destruct (N.eqb_spec k 1) as [-> | Hk1]; [reflexivity |].
      destruct r1 as [| x2 r2]; [contradiction |].
      destruct x2; try contradiction.
      destruct Hok as [_ [nt [Hnt Hrec]]]. rewrite Hnt.
      rewrite (IH f2 r2 (outCnt Tag0 k) ltac:(lia) Hrec). reflexivity.
    + destruct r1 as [| x2 r2]; [contradiction |].
      destruct x2; try contradiction.
      destruct Hok as [Hd [_ [nt [Hnt Hrec]]]]. subst n. cbn [N.eqb]. rewrite Hnt.
      rewrite (IH f2 r2 (outCnt TagT k) ltac:(lia) Hrec). reflexivity.
Qed.

Lemma carryN_f_layer_step (fuel : nat) (t nt : SepTag) (b : N) (rest : list Item)
    (hb : 3 <= b) (hpt : peekTag rest = Some nt)
    (ih_step : forall m, carryOk_f fuel rest (m + 1) ->
      Carry1Ext (tagAfter nt m) (carryN_f fuel rest m) (carryN_f fuel rest (m + 1)))
    (k : N) (hok : carryOk_f fuel rest (outCnt t (k + 1))) :
  Carry1Ext (tagAfter t k)
    (carryN_f (S fuel) (emitSep t (Iz b :: rest)) k)
    (carryN_f (S fuel) (emitSep t (Iz b :: rest)) (k + 1)).
Proof.
  rewrite !(carryN_f_layer_form fuel t nt b rest hpt).
  set (m := outCnt t k).
  pose proof (outCnt_succ t k) as Hoc. fold m in Hoc.
  pose proof (localAdd_succ t k) as Hla.
  pose proof (tagAfter_succ t k) as Hta.
  pose proof (b_ge_two_carry t nt hb k) as Hbg. fold m in Hbg.
  pose proof (negDw_succ nt m) as Hnd1.
  pose proof (posDw_succ nt m) as Hpd1.
  destruct (tagAfter t k) eqn:Htk; cbn [stepTag] in Hta.
  - rewrite Hoc, Hla, Hta, !N.add_0_r. apply carry1Ext_sC.
  - rewrite Hoc in hok.
    pose proof (ih_step m hok) as Hrel.
    rewrite Hoc, Hla, Hta, Hnd1, Hpd1, N.add_0_r.
    set (bk := b + localAdd t k + posDw nt m - negDw nt m).
    replace (b + localAdd t k + (posDw nt m + posDw (tagAfter nt m) 1) - (negDw nt m + negDw (tagAfter nt m) 1))
      with (bk + posDw (tagAfter nt m) 1 - negDw (tagAfter nt m) 1) by (subst bk; lia).
    apply carry1Ext_sT; [subst bk; lia | exact Hrel].
  - rewrite Hoc, Hla, Hta, !N.add_0_r. apply carry1Ext_s0.
  - rewrite Hoc in hok.
    pose proof (ih_step m hok) as Hrel.
    rewrite Hoc, Hla, Hta, Hnd1, Hpd1, N.add_0_r.
    set (bk := b + localAdd t k + posDw nt m - negDw nt m).
    replace (b + localAdd t k + (posDw nt m + posDw (tagAfter nt m) 1) - (negDw nt m + negDw (tagAfter nt m) 1))
      with (bk + posDw (tagAfter nt m) 1 - negDw (tagAfter nt m) 1) by (subst bk; lia).
    apply carry1Ext_s1; [subst bk; lia | exact Hrel].
  - rewrite Hoc in hok.
    pose proof (ih_step m hok) as Hrel.
    rewrite Hoc, Hla, Hta, Hnd1, Hpd1.
    set (bk := b + localAdd t k + posDw nt m - negDw nt m).
    replace (b + (localAdd t k + 2) + (posDw nt m + posDw (tagAfter nt m) 1) - (negDw nt m + negDw (tagAfter nt m) 1))
      with (bk + 2 + posDw (tagAfter nt m) 1 - negDw (tagAfter nt m) 1) by (subst bk; lia).
    apply (carry1Ext_s2 (b := bk) Hrel).
Qed.

Lemma carryN_f_step_sound : forall (fuel : nat) (r : list Item) (t : SepTag) (k : N),
  peekTag r = Some t ->
  carryOk_f fuel r (k + 1) ->
  Carry1Ext (tagAfter t k) (carryN_f fuel r k) (carryN_f fuel r (k + 1)).
Proof.
  induction fuel as [| fuel IH]; intros r t k Hpt Hok.
  - cbn [carryOk_f] in Hok. rewrite N_eqb_add_pos_0 in Hok. contradiction.
  - cbn [carryOk_f] in Hok. rewrite N_eqb_add_pos_0 in Hok.
    destruct r as [| x1 r1]; [contradiction |].
    destruct x1; try contradiction.
    + destruct r1 as [| x2 r2]; [contradiction |].
      destruct x2; try contradiction.
      * inversion Hpt; subst t.
        destruct (N_cases1 k) as [-> | [k0 ->]].
        -- rewrite carryN_f_zero, tagAfter_zero. cbn [carryN_f N.add N.eqb Pos.eqb]. apply carry1Ext_sC.
        -- replace (k0 + 1 + 1 =? 1) with false in Hok by (symmetry; apply N.eqb_neq; lia).
           destruct r2 as [| x3 r3]; [contradiction |].
           destruct x3; try contradiction.
           destruct Hok as [Hb [nt [Hnt Hrok]]].
           exact (carryN_f_layer_step fuel TagC nt n r3 Hb Hnt (fun m hm => IH r3 nt m Hnt hm) (k0 + 1) Hrok).
      * destruct r2 as [| x3 r3]; [contradiction |].
        destruct x3; try contradiction.
        destruct r3 as [| x4 r4]; [contradiction |].
        destruct x4; try contradiction.
        destruct Hok as [Hz [Hb [nt [Hnt Hrok]]]]. subst n.
        inversion Hpt; subst t.
        exact (carryN_f_layer_step fuel Tag2 nt n0 r4 Hb Hnt (fun m hm => IH r4 nt m Hnt hm) k Hrok).
      * destruct r2 as [| x3 r3]; [contradiction |].
        destruct x3; try contradiction.
        destruct Hok as [Hd [Hb [nt [Hnt Hrok]]]]. subst n.
        inversion Hpt; subst t.
        exact (carryN_f_layer_step fuel Tag1 nt n0 r3 Hb Hnt (fun m hm => IH r3 nt m Hnt hm) k Hrok).
    + inversion Hpt; subst t.
      destruct (N_cases1 k) as [-> | [k0 ->]].
      * rewrite carryN_f_zero, tagAfter_zero. cbn [carryN_f N.add N.eqb Pos.eqb]. apply carry1Ext_s0.
      * replace (k0 + 1 + 1 =? 1) with false in Hok by (symmetry; apply N.eqb_neq; lia).
        destruct r1 as [| x2 r2]; [contradiction |].
        destruct x2; try contradiction.
        destruct Hok as [Hb [nt [Hnt Hrok]]].
        exact (carryN_f_layer_step fuel Tag0 nt n r2 Hb Hnt (fun m hm => IH r2 nt m Hnt hm) (k0 + 1) Hrok).
    + destruct r1 as [| x2 r2]; [contradiction |].
      destruct x2; try contradiction.
      destruct Hok as [Hd [Hb [nt [Hnt Hrok]]]]. subst n.
      inversion Hpt; subst t.
      exact (carryN_f_layer_step fuel TagT nt n0 r2 Hb Hnt (fun m hm => IH r2 nt m Hnt hm) k Hrok).
Qed.

Lemma carryN_cap_f_sound : forall (fuel : nat) (r : list Item) (kmax : N),
  carryN_cap_f fuel r kmax <= kmax /\ carryOk_f fuel r (carryN_cap_f fuel r kmax).
Proof.
  induction fuel as [| fuel IH]; intros r kmax.
  - split; [cbn [carryN_cap_f]; lia | apply carryOk_f_zero].
  - destruct (N.eqb_spec kmax 0) as [-> | Hk0]; [split; [cbn; lia | cbn; exact I] |].
    assert (Hkm0 : (kmax =? 0) = false) by (apply N.eqb_neq; lia).
    cbn [carryN_cap_f]. rewrite Hkm0.
    destruct r as [| x1 r1]; [split; [lia | apply carryOk_f_zero] |].
    destruct x1; try (split; [lia | apply carryOk_f_zero]).
    + destruct r1 as [| x2 r2]; [split; [lia | apply carryOk_f_zero] |].
      destruct x2; try (split; [lia | apply carryOk_f_zero]).
      * destruct r2 as [| x3 r3]; [split; [lia | cbn; exact I] |].
        destruct x3; try (split; [lia | cbn; exact I]).
        destruct (N.leb_spec 3 n) as [Hb | _]; [| split; [lia | cbn; exact I]].
        destruct (N.eqb_spec kmax 1) as [-> | Hk1]; [split; [lia | cbn; exact I] |].
        destruct (peekTag r3) as [nt |] eqn:Hpt; [| split; [lia | cbn; exact I]].
        pose proof (IH r3 (outCnt TagT (kmax - 1))) as [Hle Hok].
        set (m := N.min (kmax - 1) (invOut TagT (carryN_cap_f fuel r3 (outCnt TagT (kmax - 1))))).
        split; [lia |].
        destruct (N_cases1 m) as [Hm0 | [m0 Hm1]]; [rewrite Hm0; cbn; exact I |].
        cbn [carryOk_f].
        replace (1 + m =? 0) with false by (symmetry; apply N.eqb_neq; lia).
        replace (1 + m =? 1) with false by (symmetry; apply N.eqb_neq; lia).
        split; [exact Hb | exists nt; split; [exact Hpt |]].
        eapply carryOk_f_mono_k; [| exact Hok].
        assert (Hout : outCnt TagC (1 + m) = outCnt TagT m).
        { unfold outCnt. replace (1 + m <=? 1) with false by (symmetry; apply N.leb_gt; lia).
          replace (m =? 0) with false by (symmetry; apply N.eqb_neq; lia).
          replace (1 + m - 2) with (m - 1) by lia. reflexivity. }
        rewrite Hout. eapply N.le_trans; [apply outCnt_mono; instantiate (1 := invOut TagT (carryN_cap_f fuel r3 (outCnt TagT (kmax - 1)))); subst m; lia | apply outCnt_invOut].
      * destruct r2 as [| x3 r3]; [split; [lia | apply carryOk_f_zero] |].
        destruct x3; try (split; [lia | apply carryOk_f_zero]).
        destruct r3 as [| x4 r4]; [split; [lia | apply carryOk_f_zero] |].
        destruct x4; try (split; [lia | apply carryOk_f_zero]).
        destruct (N.eqb_spec n 0) as [-> | _]; [| cbn [andb]; split; [lia | apply carryOk_f_zero]].
        destruct (N.leb_spec 3 n0) as [Hb | _]; [| cbn [andb]; split; [lia | apply carryOk_f_zero]].
        cbn [andb]. destruct (peekTag r4) as [nt |] eqn:Hpt; [| split; [lia | apply carryOk_f_zero]].
        pose proof (IH r4 (outCnt Tag2 kmax)) as [Hle Hok].
        set (m := N.min kmax (invOut Tag2 (carryN_cap_f fuel r4 (outCnt Tag2 kmax)))).
        split; [lia |].
        destruct (N.eqb_spec m 0) as [Hm0 | Hnz]; [rewrite Hm0; apply carryOk_f_zero |].
        cbn [carryOk_f]. apply N.eqb_neq in Hnz. rewrite Hnz.
        repeat split; [exact Hb | exists nt; split; [exact Hpt |]].
        eapply carryOk_f_mono_k; [| exact Hok].
        eapply N.le_trans; [apply outCnt_mono; instantiate (1 := invOut Tag2 (carryN_cap_f fuel r4 (outCnt Tag2 kmax))); subst m; lia | apply outCnt_invOut].
      * destruct r2 as [| x3 r3]; [split; [lia | apply carryOk_f_zero] |].
        destruct x3; try (split; [lia | apply carryOk_f_zero]).
        destruct (N.eqb_spec n 1) as [-> | _]; [| cbn [andb]; split; [lia | apply carryOk_f_zero]].
        destruct (N.leb_spec 3 n0) as [Hb | _]; [| cbn [andb]; split; [lia | apply carryOk_f_zero]].
        cbn [andb]. destruct (peekTag r3) as [nt |] eqn:Hpt; [| split; [lia | apply carryOk_f_zero]].
        pose proof (IH r3 (outCnt Tag1 kmax)) as [Hle Hok].
        set (m := N.min kmax (invOut Tag1 (carryN_cap_f fuel r3 (outCnt Tag1 kmax)))).
        split; [lia |].
        destruct (N.eqb_spec m 0) as [Hm0 | Hnz]; [rewrite Hm0; apply carryOk_f_zero |].
        cbn [carryOk_f]. apply N.eqb_neq in Hnz. rewrite Hnz.
        repeat split; [exact Hb | exists nt; split; [exact Hpt |]].
        eapply carryOk_f_mono_k; [| exact Hok].
        eapply N.le_trans; [apply outCnt_mono; instantiate (1 := invOut Tag1 (carryN_cap_f fuel r3 (outCnt Tag1 kmax))); subst m; lia | apply outCnt_invOut].
    + destruct r1 as [| x2 r2]; [split; [lia | cbn; exact I] |].
      destruct x2; try (split; [lia | cbn; exact I]).
      destruct (N.leb_spec 3 n) as [Hb | _]; [| split; [lia | cbn; exact I]].
      destruct (N.eqb_spec kmax 1) as [-> | Hk1]; [split; [lia | cbn; exact I] |].
      destruct (peekTag r2) as [nt |] eqn:Hpt; [| split; [lia | cbn; exact I]].
      pose proof (IH r2 (outCnt Tag0 kmax)) as [Hle Hok].
      set (m := N.min kmax (invOut Tag0 (carryN_cap_f fuel r2 (outCnt Tag0 kmax)))).
      split; [lia |].
      destruct (N_cases2 m) as [Hm0 | [Hm1 | [m0 Hm2]]]; [rewrite Hm0; apply carryOk_f_zero | rewrite Hm1; cbn; exact I |].
      cbn [carryOk_f]. rewrite Hm2, N_eqb_add_pos_0, N_eqb_add2_1.
      split; [exact Hb | exists nt; split; [exact Hpt |]].
      eapply carryOk_f_mono_k; [| exact Hok].
      eapply N.le_trans; [apply outCnt_mono; instantiate (1 := invOut Tag0 (carryN_cap_f fuel r2 (outCnt Tag0 kmax))); lia | apply outCnt_invOut].
    + destruct r1 as [| x2 r2]; [split; [lia | apply carryOk_f_zero] |].
      destruct x2; try (split; [lia | apply carryOk_f_zero]).
      destruct (N.eqb_spec n 0) as [-> | _]; [| cbn [andb]; split; [lia | apply carryOk_f_zero]].
      destruct (N.leb_spec 3 n0) as [Hb | _]; [| cbn [andb]; split; [lia | apply carryOk_f_zero]].
      cbn [andb]. destruct (peekTag r2) as [nt |] eqn:Hpt; [| split; [lia | apply carryOk_f_zero]].
      pose proof (IH r2 (outCnt TagT kmax)) as [Hle Hok].
      set (m := N.min kmax (invOut TagT (carryN_cap_f fuel r2 (outCnt TagT kmax)))).
      split; [lia |].
      destruct (N.eqb_spec m 0) as [Hm0 | Hnz]; [rewrite Hm0; apply carryOk_f_zero |].
      cbn [carryOk_f]. apply N.eqb_neq in Hnz. rewrite Hnz.
      repeat split; [exact Hb | exists nt; split; [exact Hpt |]].
      eapply carryOk_f_mono_k; [| exact Hok].
      eapply N.le_trans; [apply outCnt_mono; instantiate (1 := invOut TagT (carryN_cap_f fuel r2 (outCnt TagT kmax))); subst m; lia | apply outCnt_invOut].
Qed.

Lemma outCnt_pos_ge2 (t : SepTag) (k : N) (hk : 2 <= k) : 1 <= outCnt t k.
Proof.
  eapply N.le_trans; [| apply (outCnt_mono t hk)]. destruct t; cbn; lia.
Qed.

Lemma outCnt_pos_ge1 (t : SepTag) (k : N) (hk : 1 <= k) (ht : t = TagT \/ t = Tag1 \/ t = Tag2) :
  1 <= outCnt t k.
Proof.
  eapply N.le_trans; [| apply (outCnt_mono t hk)]. destruct ht as [-> | [-> | ->]]; cbn; lia.
Qed.

Lemma baseCapLS_sound : forall (fuel : nat) (r : list Item),
  carryOk_f fuel r (baseCapLS fuel r).
Proof.
  induction fuel as [| fuel IH]; intros r.
  - apply carryOk_f_zero.
  - cbn [baseCapLS]. destruct r as [| x1 r1]; [apply carryOk_f_zero |].
    destruct x1; try apply carryOk_f_zero.
    + destruct r1 as [| x2 r2]; [apply carryOk_f_zero |].
      destruct x2; try apply carryOk_f_zero.
      * destruct r2 as [| x3 r3]; [cbn; exact I |].
        destruct x3; try (cbn; exact I).
        destruct (N.leb_spec 3 n) as [Hb | _]; [| cbn; exact I].
        set (c := capClamp (invOut TagC (baseCapLS fuel r3))).
        destruct (N_cases2 c) as [Hc0 | [Hc1 | [c0 Hc2]]]; [rewrite Hc0; apply carryOk_f_zero | rewrite Hc1; cbn; exact I |].
        cbn [carryOk_f]. rewrite Hc2, N_eqb_add_pos_0, N_eqb_add2_1.
        assert (Hoc : outCnt TagC (c0 + 2) <= baseCapLS fuel r3) by (rewrite <- Hc2; apply outCnt_capClamp).
        pose proof (carryOk_f_mono_k fuel r3 _ _ Hoc (IH r3)) as HokR.
        pose proof (carryOk_f_peekTag fuel r3 _ (outCnt_pos_ge2 TagC (c0 + 2) ltac:(lia)) HokR) as [nt Hnt].
        split; [exact Hb | exists nt; split; [exact Hnt | exact HokR]].
      * destruct r2 as [| x3 r3]; [apply carryOk_f_zero |].
        destruct x3; try apply carryOk_f_zero.
        destruct r3 as [| x4 r4]; [apply carryOk_f_zero |].
        destruct x4; try apply carryOk_f_zero.
        destruct (N.eqb_spec n 0) as [-> | _]; [| cbn [andb]; apply carryOk_f_zero].
        destruct (N.leb_spec 3 n0) as [Hb | _]; [| cbn [andb]; apply carryOk_f_zero].
        cbn [andb]. set (c := capClamp (invOut Tag2 (baseCapLS fuel r4))).
        destruct (N_cases1 c) as [Hc0 | [c0 Hc1]]; [rewrite Hc0; apply carryOk_f_zero |].
        cbn [carryOk_f]. rewrite Hc1, N_eqb_add_pos_0.
        assert (Hoc : outCnt Tag2 (c0 + 1) <= baseCapLS fuel r4) by (rewrite <- Hc1; apply outCnt_capClamp).
        pose proof (carryOk_f_mono_k fuel r4 _ _ Hoc (IH r4)) as HokR.
        pose proof (carryOk_f_peekTag fuel r4 _ (outCnt_pos_ge1 Tag2 (c0 + 1) ltac:(lia) ltac:(auto)) HokR) as [nt Hnt].
        repeat split; [exact Hb | exists nt; split; [exact Hnt | exact HokR]].
      * destruct r2 as [| x3 r3]; [apply carryOk_f_zero |].
        destruct x3; try apply carryOk_f_zero.
        destruct (N.eqb_spec n 1) as [-> | _]; [| cbn [andb]; apply carryOk_f_zero].
        destruct (N.leb_spec 3 n0) as [Hb | _]; [| cbn [andb]; apply carryOk_f_zero].
        cbn [andb]. set (c := capClamp (invOut Tag1 (baseCapLS fuel r3))).
        destruct (N_cases1 c) as [Hc0 | [c0 Hc1]]; [rewrite Hc0; apply carryOk_f_zero |].
        cbn [carryOk_f]. rewrite Hc1, N_eqb_add_pos_0.
        assert (Hoc : outCnt Tag1 (c0 + 1) <= baseCapLS fuel r3) by (rewrite <- Hc1; apply outCnt_capClamp).
        pose proof (carryOk_f_mono_k fuel r3 _ _ Hoc (IH r3)) as HokR.
        pose proof (carryOk_f_peekTag fuel r3 _ (outCnt_pos_ge1 Tag1 (c0 + 1) ltac:(lia) ltac:(auto)) HokR) as [nt Hnt].
        repeat split; [exact Hb | exists nt; split; [exact Hnt | exact HokR]].
    + destruct r1 as [| x2 r2]; [cbn; exact I |].
      destruct x2; try (cbn; exact I).
      destruct (N.leb_spec 3 n) as [Hb | _]; [| cbn; exact I].
      set (c := capClamp (invOut Tag0 (baseCapLS fuel r2))).
      destruct (N_cases2 c) as [Hc0 | [Hc1 | [c0 Hc2]]]; [rewrite Hc0; apply carryOk_f_zero | rewrite Hc1; cbn; exact I |].
      cbn [carryOk_f]. rewrite Hc2, N_eqb_add_pos_0, N_eqb_add2_1.
      assert (Hoc : outCnt Tag0 (c0 + 2) <= baseCapLS fuel r2) by (rewrite <- Hc2; apply outCnt_capClamp).
      pose proof (carryOk_f_mono_k fuel r2 _ _ Hoc (IH r2)) as HokR.
      pose proof (carryOk_f_peekTag fuel r2 _ (outCnt_pos_ge2 Tag0 (c0 + 2) ltac:(lia)) HokR) as [nt Hnt].
      split; [exact Hb | exists nt; split; [exact Hnt | exact HokR]].
    + destruct r1 as [| x2 r2]; [apply carryOk_f_zero |].
      destruct x2; try apply carryOk_f_zero.
      destruct (N.eqb_spec n 0) as [-> | _]; [| cbn [andb]; apply carryOk_f_zero].
      destruct (N.leb_spec 3 n0) as [Hb | _]; [| cbn [andb]; apply carryOk_f_zero].
      cbn [andb]. set (c := capClamp (invOut TagT (baseCapLS fuel r2))).
      destruct (N_cases1 c) as [Hc0 | [c0 Hc1]]; [rewrite Hc0; apply carryOk_f_zero |].
      cbn [carryOk_f]. rewrite Hc1, N_eqb_add_pos_0.
      assert (Hoc : outCnt TagT (c0 + 1) <= baseCapLS fuel r2) by (rewrite <- Hc1; apply outCnt_capClamp).
      pose proof (carryOk_f_mono_k fuel r2 _ _ Hoc (IH r2)) as HokR.
      pose proof (carryOk_f_peekTag fuel r2 _ (outCnt_pos_ge1 TagT (c0 + 1) ltac:(lia) ltac:(auto)) HokR) as [nt Hnt].
      repeat split; [exact Hb | exists nt; split; [exact Hnt | exact HokR]].
Qed.

Lemma carryN_try_f_sound : forall (fuel : nat) (r : list Item) (k pd nd : N) (r' : list Item),
  1 <= k ->
  carryN_try_f fuel r k = CTOk pd nd r' ->
  exists t, peekTag r = Some t /\ carryOk_f fuel r k /\
    pd = posDw t k /\ nd = negDw t k /\ r' = carryN_f fuel r k.
Proof.
  induction fuel as [| fuel IH]; intros r k pd nd r' Hk Htr; [discriminate |].
  cbn [carryN_try_f] in Htr. unfold carryN_try_f_step in Htr.
  destruct r as [| h r1]; [discriminate |].
  destruct h; try discriminate.
  - (* Ic0 *)
    destruct r1 as [| h2 r2]; [discriminate |].
    destruct h2; try discriminate.
    + (* Ic0 :: Ic0 :: r2 *)
      destruct (N.eqb_spec k 1) as [-> | Hk1].
      * inversion Htr; subst. exists TagC. repeat split; reflexivity.
      * destruct r2 as [| h3 rest]; [discriminate |].
        destruct h3; try discriminate.
        destruct (N.leb_spec 3 n) as [Hb | _]; [| discriminate].
        pose proof (divmod3_spec (k - 2)) as Hdm.
        destruct (divmod3 (k - 2)) as [q rm] eqn:Edm.
        destruct Hdm as [Heq [Hq Hrm]].
        set (oc := match rm with Rm2 => N.double q + 2 | _ => N.double q + 1 end) in *.
        destruct (carryN_try_f fuel rest oc) as [pdR ndR rc |] eqn:Hrec; [| discriminate].
        assert (Hoc_pos : 1 <= oc) by (subst oc; destruct rm; rewrite N.double_spec; lia).
        pose proof (IH rest oc pdR ndR rc Hoc_pos Hrec) as [nt [Hnt [HokR [HpdR [HndR Hrc]]]]].
        assert (Hoc_eq : oc = outCnt TagC k).
        { unfold outCnt. replace (k <=? 1) with false by (symmetry; apply N.leb_gt; lia).
          unfold outCnt0. rewrite Edm. subst oc. destruct rm; rewrite ?N.double_spec, ?N.succ_double_spec; lia. }
        assert (Hla_eq : N.double q = localAdd TagC k).
        { unfold localAdd. replace (k <=? 1) with false by (symmetry; apply N.leb_gt; lia).
          unfold localAdd0, div3. rewrite Edm. reflexivity. }
        assert (Hta_eq : tagAfter TagC k = mod3Tag rm).
        { unfold tagAfter. replace (k =? 0) with false by (symmetry; apply N.eqb_neq; lia).
          replace (k =? 1) with false by (symmetry; apply N.eqb_neq; lia).
          rewrite Edm. reflexivity. }
        assert (Hnd_eq : negDw TagC k = match rm with Rm0 => q | _ => q + 1 end).
        { rewrite negDw_eq_div. destruct rm; cbn [rem3_N] in Heq;
          [apply (div3_from_eq k q 2 ltac:(lia) ltac:(lia))
          |apply (div3_from_eq k (q + 1) 0 ltac:(lia) ltac:(lia))
          |apply (div3_from_eq k (q + 1) 1 ltac:(lia) ltac:(lia))]. }
        assert (Hpd_eq : posDw TagC k = 2) by (unfold posDw; replace (1 <=? k) with true by (symmetry; apply N.leb_le; lia); reflexivity).
        destruct rm; inversion Htr; subst pd nd r'; clear Htr;
          exists TagC; repeat split;
          try (cbn [carryOk_f]; replace (k =? 0) with false by (symmetry; apply N.eqb_neq; lia);
               replace (k =? 1) with false by (symmetry; apply N.eqb_neq; lia);
               split; [exact Hb | exists nt; split; [exact Hnt | rewrite <- Hoc_eq; exact HokR]]);
          try (rewrite Hpd_eq; reflexivity);
          try (rewrite Hnd_eq; reflexivity);
          (cbn [carryN_f]; replace (k =? 0) with false by (symmetry; apply N.eqb_neq; lia);
           replace (k =? 1) with false by (symmetry; apply N.eqb_neq; lia);
           rewrite Hnt, <- Hoc_eq, <- Hla_eq, Hta_eq, <- HpdR, <- HndR, <- Hrc;
           cbn [emitSep mod3Tag]; repeat (first [reflexivity | lia | f_equal])).
    + (* Ic0 :: Iz zv :: Ic0 :: Iz b :: rest *)
      destruct r2 as [| h3 r3]; [discriminate |].
      destruct h3; try discriminate.
      destruct r3 as [| h4 rest]; [discriminate |].
      destruct h4; try discriminate.
      destruct (N.eqb_spec n 0) as [-> | _]; [| cbn [andb] in Htr; discriminate].
      destruct (N.leb_spec 3 n0) as [Hb | _]; [| cbn [andb] in Htr; discriminate].
      cbn [andb] in Htr.
      pose proof (divmod3_spec (k - 1)) as Hdm.
      destruct (divmod3 (k - 1)) as [q rm] eqn:Edm.
      destruct Hdm as [Heq [Hq Hrm]].
      set (oc := match rm with Rm2 => N.double q + 2 | _ => N.double q + 1 end) in *.
      destruct (carryN_try_f fuel rest oc) as [pdR ndR rc |] eqn:Hrec; [| discriminate].
      assert (Hoc_pos : 1 <= oc) by (subst oc; destruct rm; rewrite N.double_spec; lia).
      pose proof (IH rest oc pdR ndR rc Hoc_pos Hrec) as [nt [Hnt [HokR [HpdR [HndR Hrc]]]]].
      assert (Hoc_eq : oc = outCnt Tag2 k).
      { unfold outCnt. replace (k =? 0) with false by (symmetry; apply N.eqb_neq; lia).
        unfold outCnt0. rewrite Edm. subst oc. destruct rm; rewrite ?N.double_spec, ?N.succ_double_spec; lia. }
      assert (Hla_eq : 2 + N.double q = localAdd Tag2 k).
      { unfold localAdd. replace (k =? 0) with false by (symmetry; apply N.eqb_neq; lia).
        unfold localAdd0, div3. rewrite Edm. reflexivity. }
      assert (Hta_eq : tagAfter Tag2 k = mod3Tag rm).
      { unfold tagAfter. rewrite mod3Tag_divmod3. destruct rm; cbn [rem3_N] in Heq;
        [rewrite (mod3_from_eq (k + 2) (q + 1) 0 ltac:(lia) ltac:(lia))
        |rewrite (mod3_from_eq (k + 2) (q + 1) 1 ltac:(lia) ltac:(lia))
        |rewrite (mod3_from_eq (k + 2) (q + 1) 2 ltac:(lia) ltac:(lia))]; reflexivity. }
      assert (Hnd_eq : negDw Tag2 k = match rm with Rm0 => q | _ => q + 1 end).
      { rewrite negDw_eq_div. destruct rm; cbn [rem3_N] in Heq;
        [apply (div3_from_eq (k + 1) q 2 ltac:(lia) ltac:(lia))
        |apply (div3_from_eq (k + 1) (q + 1) 0 ltac:(lia) ltac:(lia))
        |apply (div3_from_eq (k + 1) (q + 1) 1 ltac:(lia) ltac:(lia))]. }
      destruct rm; inversion Htr; subst pd nd r'; clear Htr;
        exists Tag2; repeat split;
        try (cbn [carryOk_f]; replace (k =? 0) with false by (symmetry; apply N.eqb_neq; lia);
             repeat split; [exact Hb | exists nt; split; [exact Hnt | rewrite <- Hoc_eq; exact HokR]]);
        try (rewrite Hnd_eq; reflexivity);
        (cbn [carryN_f]; replace (k =? 0) with false by (symmetry; apply N.eqb_neq; lia);
         cbn [N.eqb];
         rewrite Hnt, <- Hoc_eq, <- Hla_eq, Hta_eq, <- HpdR, <- HndR, <- Hrc;
         cbn [emitSep mod3Tag]; repeat (first [reflexivity | lia | f_equal])).
    + (* Ic0 :: It0 d :: Iz b :: rest *)
      destruct (N.eqb_spec n 1) as [-> | _]; [| discriminate].
      destruct r2 as [| h3 rest]; [discriminate |].
      destruct h3; try discriminate.
      destruct (N.leb_spec 3 n) as [Hb | _]; [| discriminate].
      destruct (N.eqb_spec k 1) as [-> | Hk1].
      * destruct (carryN_try_f fuel rest 1) as [pdR ndR rc |] eqn:Hrec; [| discriminate].
        pose proof (IH rest 1 pdR ndR rc ltac:(lia) Hrec) as [nt [Hnt [HokR [HpdR [HndR Hrc]]]]].
        inversion Htr; subst pd nd r'; clear Htr.
        exists Tag1. repeat split; try reflexivity.
        -- exact Hb.
        -- exists nt; split; [exact Hnt | exact HokR].
        -- cbn [carryN_f N.eqb Pos.eqb]. rewrite Hnt.
           replace (outCnt Tag1 1) with 1 by reflexivity.
           replace (localAdd Tag1 1) with 0 by reflexivity.
           replace (tagAfter Tag1 1) with Tag2 by reflexivity.
           cbn [emitSep]. rewrite <- HpdR, <- HndR, <- Hrc.
           repeat (first [reflexivity | lia | f_equal]).
      * pose proof (divmod3_spec (k - 2)) as Hdm.
        destruct (divmod3 (k - 2)) as [q rm] eqn:Edm.
        destruct Hdm as [Heq [Hq Hrm]].
        set (oc := match rm with Rm2 => N.double q + 3 | _ => N.double q + 2 end) in *.
        destruct (carryN_try_f fuel rest oc) as [pdR ndR rc |] eqn:Hrec; [| discriminate].
        assert (Hoc_pos : 1 <= oc) by (subst oc; destruct rm; rewrite N.double_spec; lia).
        pose proof (IH rest oc pdR ndR rc Hoc_pos Hrec) as [nt [Hnt [HokR [HpdR [HndR Hrc]]]]].
        assert (Hoc_eq : oc = outCnt Tag1 k).
        { unfold outCnt. replace (k =? 0) with false by (symmetry; apply N.eqb_neq; lia).
          replace (k =? 1) with false by (symmetry; apply N.eqb_neq; lia).
          unfold outCnt0. rewrite Edm. subst oc. destruct rm; rewrite ?N.double_spec, ?N.succ_double_spec; lia. }
        assert (Hla_eq : 2 + N.double q = localAdd Tag1 k).
        { unfold localAdd. replace (k <=? 1) with false by (symmetry; apply N.leb_gt; lia).
          unfold localAdd0, div3. rewrite Edm. reflexivity. }
        assert (Hta_eq : tagAfter Tag1 k = mod3Tag rm).
        { unfold tagAfter. rewrite mod3Tag_divmod3. destruct rm; cbn [rem3_N] in Heq;
          [rewrite (mod3_from_eq (k + 1) (q + 1) 0 ltac:(lia) ltac:(lia))
          |rewrite (mod3_from_eq (k + 1) (q + 1) 1 ltac:(lia) ltac:(lia))
          |rewrite (mod3_from_eq (k + 1) (q + 1) 2 ltac:(lia) ltac:(lia))]; reflexivity. }
        assert (Hnd_eq : negDw Tag1 k = match rm with Rm0 => q | _ => q + 1 end).
        { rewrite negDw_eq_div. destruct rm; cbn [rem3_N] in Heq;
          [apply (div3_from_eq k q 2 ltac:(lia) ltac:(lia))
          |apply (div3_from_eq k (q + 1) 0 ltac:(lia) ltac:(lia))
          |apply (div3_from_eq k (q + 1) 1 ltac:(lia) ltac:(lia))]. }
        destruct rm; inversion Htr; subst pd nd r'; clear Htr;
          exists Tag1; repeat split;
          try (cbn [carryOk_f]; replace (k =? 0) with false by (symmetry; apply N.eqb_neq; lia);
               repeat split; [exact Hb | exists nt; split; [exact Hnt | rewrite <- Hoc_eq; exact HokR]]);
          try (rewrite Hnd_eq; reflexivity);
          (cbn [carryN_f]; replace (k =? 0) with false by (symmetry; apply N.eqb_neq; lia);
           cbn [N.eqb Pos.eqb];
           rewrite Hnt, <- Hoc_eq, <- Hla_eq, Hta_eq, <- HpdR, <- HndR, <- Hrc;
           cbn [emitSep mod3Tag]; repeat (first [reflexivity | lia | f_equal])).
  - (* Ic1 :: r1 *)
    destruct (N.eqb_spec k 1) as [-> | Hk1].
    + inversion Htr; subst. exists Tag0. repeat split; reflexivity.
    + destruct r1 as [| h2 rest]; [discriminate |].
      destruct h2; try discriminate.
      destruct (N.leb_spec 3 n) as [Hb | _]; [| discriminate].
      pose proof (divmod3_spec k) as Hdm.
      destruct (divmod3 k) as [q rm] eqn:Edm.
      destruct Hdm as [Heq [Hq Hrm]].
      set (oc := match rm with Rm2 => N.double q + 1 | _ => N.double q end) in *.
      destruct (carryN_try_f fuel rest oc) as [pdR ndR rc |] eqn:Hrec; [| discriminate].
      assert (Hoc_pos : 1 <= oc) by (subst oc; destruct rm; cbn [rem3_N] in Heq; rewrite N.double_spec; lia).
      pose proof (IH rest oc pdR ndR rc Hoc_pos Hrec) as [nt [Hnt [HokR [HpdR [HndR Hrc]]]]].
      assert (Hoc_eq : oc = outCnt Tag0 k).
      { unfold outCnt, outCnt0. rewrite Edm. subst oc. destruct rm; rewrite ?N.double_spec, ?N.succ_double_spec; lia. }
      assert (Hla_eq : N.double q = localAdd Tag0 k).
      { unfold localAdd, localAdd0, div3. rewrite Edm. reflexivity. }
      assert (Hta_eq : tagAfter Tag0 k = mod3Tag rm).
      { unfold tagAfter. rewrite Edm. reflexivity. }
      assert (Hnd_eq : negDw Tag0 k = match rm with Rm0 => q | _ => q + 1 end).
      { rewrite negDw_eq_div. destruct rm; cbn [rem3_N] in Heq;
        [apply (div3_from_eq (k + 2) q 2 ltac:(lia) ltac:(lia))
        |apply (div3_from_eq (k + 2) (q + 1) 0 ltac:(lia) ltac:(lia))
        |apply (div3_from_eq (k + 2) (q + 1) 1 ltac:(lia) ltac:(lia))]. }
      destruct rm; inversion Htr; subst pd nd r'; clear Htr;
        exists Tag0; repeat split;
        try (cbn [carryOk_f]; replace (k =? 0) with false by (symmetry; apply N.eqb_neq; lia);
             replace (k =? 1) with false by (symmetry; apply N.eqb_neq; lia);
             split; [exact Hb | exists nt; split; [exact Hnt | rewrite <- Hoc_eq; exact HokR]]);
        try (rewrite Hnd_eq; reflexivity);
        (cbn [carryN_f]; replace (k =? 0) with false by (symmetry; apply N.eqb_neq; lia);
         replace (k =? 1) with false by (symmetry; apply N.eqb_neq; lia);
         rewrite Hnt, <- Hoc_eq, <- Hla_eq, Hta_eq, <- HpdR, <- HndR, <- Hrc;
         cbn [emitSep mod3Tag]; repeat (first [reflexivity | lia | f_equal])).
  - (* It0 d :: r1 *)
    destruct (N.eqb_spec n 0) as [-> | _]; [| discriminate].
    destruct r1 as [| h2 rest]; [discriminate |].
    destruct h2; try discriminate.
    destruct (N.leb_spec 3 n) as [Hb | _]; [| discriminate].
    pose proof (divmod3_spec (k - 1)) as Hdm.
    destruct (divmod3 (k - 1)) as [q rm] eqn:Edm.
    destruct Hdm as [Heq [Hq Hrm]].
    set (oc := match rm with Rm2 => N.double q + 2 | _ => N.double q + 1 end) in *.
    destruct (carryN_try_f fuel rest oc) as [pdR ndR rc |] eqn:Hrec; [| discriminate].
    assert (Hoc_pos : 1 <= oc) by (subst oc; destruct rm; rewrite N.double_spec; lia).
    pose proof (IH rest oc pdR ndR rc Hoc_pos Hrec) as [nt [Hnt [HokR [HpdR [HndR Hrc]]]]].
    assert (Hoc_eq : oc = outCnt TagT k).
    { unfold outCnt. replace (k =? 0) with false by (symmetry; apply N.eqb_neq; lia).
      unfold outCnt0. rewrite Edm. subst oc. destruct rm; rewrite ?N.double_spec, ?N.succ_double_spec; lia. }
    assert (Hla_eq : N.double q = localAdd TagT k).
    { unfold localAdd. replace (k =? 0) with false by (symmetry; apply N.eqb_neq; lia).
      unfold localAdd0, div3. rewrite Edm. reflexivity. }
    assert (Hta_eq : tagAfter TagT k = mod3Tag rm).
    { unfold tagAfter. replace (k =? 0) with false by (symmetry; apply N.eqb_neq; lia).
      rewrite Edm. reflexivity. }
    assert (Hnd_eq : negDw TagT k = match rm with Rm0 => q | _ => q + 1 end).
    { rewrite negDw_eq_div. destruct rm; cbn [rem3_N] in Heq;
      [apply (div3_from_eq (k + 1) q 2 ltac:(lia) ltac:(lia))
      |apply (div3_from_eq (k + 1) (q + 1) 0 ltac:(lia) ltac:(lia))
      |apply (div3_from_eq (k + 1) (q + 1) 1 ltac:(lia) ltac:(lia))]. }
    destruct rm; inversion Htr; subst pd nd r'; clear Htr;
      exists TagT; repeat split;
      try (cbn [carryOk_f]; replace (k =? 0) with false by (symmetry; apply N.eqb_neq; lia);
           repeat split; [exact Hb | exists nt; split; [exact Hnt | rewrite <- Hoc_eq; exact HokR]]);
      try (rewrite Hnd_eq; reflexivity);
      (cbn [carryN_f]; replace (k =? 0) with false by (symmetry; apply N.eqb_neq; lia);
       cbn [N.eqb];
       rewrite Hnt, <- Hoc_eq, <- Hla_eq, Hta_eq, <- HpdR, <- HndR, <- Hrc;
       cbn [emitSep mod3Tag]; repeat (first [reflexivity | lia | f_equal])).
Qed.

Lemma carryNFast_eq (r : list Item) (k : N) (hok : carryOk_f 128%nat r k) :
  carryNFast r k = carryN r k.
Proof.
  unfold carryNFast, carryN.
  destruct (N.eqb_spec k 0) as [-> | Hnz]; [rewrite carryN_f_zero; reflexivity |].
  destruct (carryN_try_f 100%nat r k) as [pd nd r' |] eqn:Htr; [| reflexivity].
  pose proof (carryN_try_f_sound 100%nat r k pd nd r' ltac:(lia) Htr) as [_ [_ [Hok100 [_ [_ ->]]]]].
  symmetry. apply (carryN_f_fuel_irrel 100%nat 128%nat r k ltac:(lia) Hok100).
Qed.

(* ===== carry1Own_f, carry1Own, carry1Fast0, carry1Fast Soundness ===== *)

Lemma carry1Own_f_sound : forall (fuel : nat) (r : list Item),
  match carry1Own_f fuel r with
  | C1None r' => r' = r
  | C1Ok t r' => Carry1Ext t r r'
  end.
Proof.
  induction fuel as [| fuel IH]; intro r; [reflexivity |].
  cbn [carry1Own_f]. unfold carry1Own_f_step.
  destruct r as [| x1 r1]; [reflexivity |].
  destruct x1; try reflexivity.
  - destruct r1 as [| x2 r2]; [reflexivity |].
    destruct x2; try reflexivity.
    + apply carry1Ext_sC.
    + destruct r2 as [| x3 r3]; [reflexivity |].
      destruct x3; try reflexivity.
      destruct r3 as [| x4 rest]; [reflexivity |].
      destruct x4; try reflexivity.
      destruct (N.eqb_spec n 0) as [-> | _]; [| reflexivity].
      destruct (N.leb_spec 3 n0) as [Hb | _]; [| reflexivity].
      cbn [andb]. pose proof (IH rest) as Hrec.
      destruct (carry1Own_f fuel rest) as [nt r' | rest'].
      * pose proof (carry1Ext_s2 (b := n0) Hrec) as Hext.
        rewrite carry1_adj2_eq in Hext. destruct nt; exact Hext.
      * subst rest'. reflexivity.
    + destruct r2 as [| x3 rest]; [reflexivity |].
      destruct x3; try reflexivity.
      destruct (N.eqb_spec n 1) as [-> | _]; [| reflexivity].
      destruct (N.leb_spec 3 n0) as [Hb | _]; [| reflexivity].
      cbn [andb]. pose proof (IH rest) as Hrec.
      destruct (carry1Own_f fuel rest) as [nt r' | rest'].
      * pose proof (carry1Ext_s1 (b := n0) ltac:(lia) Hrec) as Hext.
        rewrite carry1_adj_eq in Hext. destruct nt; exact Hext.
      * subst rest'. reflexivity.
  - apply carry1Ext_s0.
  - destruct r1 as [| x2 rest]; [reflexivity |].
    destruct x2; try reflexivity.
    destruct (N.eqb_spec n 0) as [-> | _]; [| reflexivity].
    destruct (N.leb_spec 3 n0) as [Hb | _]; [| reflexivity].
    cbn [andb]. pose proof (IH rest) as Hrec.
    destruct (carry1Own_f fuel rest) as [nt r' | rest'].
    + pose proof (carry1Ext_sT (b := n0) ltac:(lia) Hrec) as Hext.
      rewrite carry1_adj_eq in Hext. destruct nt; exact Hext.
    + subst rest'. reflexivity.
Qed.

Lemma carry1Own_sound (r : list Item) :
  match carry1Own r with
  | C1None r' => r' = r
  | C1Ok t r' => Carry1Ext t r r'
  end.
Proof. apply carry1Own_f_sound. Qed.

Lemma carry1Fast0_sound (r : list Item) :
  match carry1Fast0 r with
  | C1None r' => r' = r
  | C1Ok t r' => Carry1Ext t r r'
  end.
Proof.
  unfold carry1Fast0.
  destruct r as [| x1 r1]; [apply carry1Own_sound |].
  destruct x1; try apply carry1Own_sound.
  - destruct r1 as [| x2 r2]; [apply carry1Own_sound |].
    destruct x2; try apply carry1Own_sound.
    apply carry1Ext_sC.
  - apply carry1Ext_s0.
Qed.

Lemma carry1Fast_sound (r : list Item) :
  match carry1Fast r with
  | C1None r' => r' = r
  | C1Ok t r' => Carry1Ext t r r'
  end.
Proof.
  unfold carry1Fast.
  destruct r as [| x1 r1]; [apply carry1Own_sound |].
  destruct x1; try apply carry1Own_sound.
  - destruct r1 as [| x2 r2]; [apply carry1Own_sound |].
    destruct x2; try apply carry1Own_sound.
    + apply carry1Ext_sC.
    + destruct r2 as [| x3 r3]; [apply carry1Own_sound |].
      destruct x3; try apply carry1Own_sound.
      destruct r3 as [| x4 rest]; [apply carry1Own_sound |].
      destruct x4; try apply carry1Own_sound.
      destruct (N.eqb_spec n 0) as [-> | _]; [| cbn [andb]; apply carry1Own_sound].
      destruct (N.leb_spec 3 n0) as [Hb | _]; [| cbn [andb]; apply carry1Own_sound].
      cbn [andb]. pose proof (carry1Fast0_sound rest) as Hrec.
      destruct (carry1Fast0 rest) as [nt rest' | rest'].
      * pose proof (carry1Ext_s2 (b := n0) Hrec) as Hext.
        rewrite carry1_adj2_eq in Hext. destruct nt; exact Hext.
      * reflexivity.
    + destruct r2 as [| x3 rest]; [apply carry1Own_sound |].
      destruct x3; try apply carry1Own_sound.
      destruct (N.eqb_spec n 1) as [-> | _]; [| cbn [andb]; apply carry1Own_sound].
      destruct (N.leb_spec 3 n0) as [Hb | _]; [| cbn [andb]; apply carry1Own_sound].
      cbn [andb]. pose proof (carry1Fast0_sound rest) as Hrec.
      destruct (carry1Fast0 rest) as [nt rest' | rest'].
      * pose proof (carry1Ext_s1 (b := n0) ltac:(lia) Hrec) as Hext.
        rewrite carry1_adj_eq in Hext. destruct nt; exact Hext.
      * reflexivity.
  - apply carry1Ext_s0.
Qed.

Strategy 100 [
  baseCapLS carryOk_f carryN_f carryN_cap_f carry1Own_f carryN_try_f
  carryNFast carryN carryN_cap carry1Own drainPFGoLS_f drainPFGoOwn
  sweepOwn_f sweepOwn drainLeftOwn_f drainLeftOwn
  fusedS0 fusedM4A1 fusedLoop
].

(* ===== Single-Step PA, Pop, C1, T2, and C0_T0_0 Lemmas ===== *)

Lemma negDw_le_lin (nt : SepTag) (m : N) : 3 * negDw nt m <= m + 2.
Proof.
  pose proof (negDw_le_div nt m) as H1.
  pose proof (N.Div0.mul_div_le (m + 2) 3) as H2.
  lia.
Qed.

Lemma bump1_pushPref_shift {pf : Pref} {u v ds mr : N} {ps : list PrefEntry}
    (hvp : ValidPref pf) (he : pf_entries pf = PE u v ds mr :: ps) (hrem : 1 <= pf_rem pf) :
  bump1 (Iz (v + 3) :: Ia1 :: Iz (u - 2) :: Ia1 :: expandPrefAux 0 (pf_entries (shiftPref (popPrefHead ds ps)))) =
  [Ia1] ++ expandPrefAux 0 (pf_entries (shiftPref pf)).
Proof.
  pose proof (expand_push_shift_eq hvp he hrem) as Hexp.
  cbv zeta in Hexp. rewrite <- Hexp, expand_pushPref_eq.
  cbn [bump1 app]. rewrite N_eqb_add_pos_0.
  f_equal. f_equal. f_equal. lia.
Qed.

Lemma pa1_sound {pf : Pref} {u v ds mr : N} {ps : list PrefEntry}
    {a0 b : N} {nt : SepTag} {tail tail' : list Item}
    (hvp : ValidPref pf) (he : pf_entries pf = PE u v ds mr :: ps) (hrem : 1 <= pf_rem pf)
    (hcar : Carry1Ext nt tail tail') :
  encodeMode M4 ([Ia1] ++ expandPrefAux 0 (pf_entries pf)) (Ic0 :: Iz (a0 + 2) :: Ic0 :: Iz b :: tail) -[ tm ]->*
  encodeMode M4 ([Ia1] ++ expandPrefAux 0 (pf_entries (shiftPref pf)))
    (Ic0 :: Iz a0 :: Ic0 :: Iz (b + 2 + posDw nt 1 - negDw nt 1) :: tail').
Proof.
  pose proof (prefJump_lemma (r := Ic0 :: Iz (a0 + 2) :: Ic0 :: Iz b :: tail) hvp he hrem eq_refl) as [_ [_ [_ Hpj]]].
  cbv zeta in Hpj.
  destruct hcar as [Hcar1 _].
  eapply evstep_trans; [exact Hpj |].
  cbn [app].
  eapply evstep_trans; [apply block_M2_C0Z |].
  eapply evstep_trans; [apply block_M1_C0 |].
  eapply evstep_trans; [apply block_R1 |].
  eapply evstep_trans; [apply (Hcar1 (b + 2) _ ltac:(lia)) |].
  eapply evstep_trans; [apply block_L_bump_pair |].
  rewrite (bump1_pushPref_shift hvp he hrem). apply evstep_refl.
Qed.

Lemma pa_of_chain (k : N) {pf : Pref} {u v ds mr : N} {ps : list PrefEntry}
    {a b0 : N} {nt : SepTag} {f : N -> list Item}
    (hvp : ValidPref pf) (he : pf_entries pf = PE u v ds mr :: ps)
    (hrem : k <= pf_rem pf) (ha : 2 * k <= a) (hb : 3 <= b0)
    (hchain : forall j, j < k -> Carry1Ext (tagAfter nt j) (f j) (f (j + 1))) :
  encodeMode M4 ([Ia1] ++ expandPrefAux 0 (pf_entries pf)) (Ic0 :: Iz a :: Ic0 :: Iz b0 :: f 0) -[ tm ]->*
  encodeMode M4 ([Ia1] ++ expandPrefAux 0 (pf_entries (shiftPrefK k pf)))
    (Ic0 :: Iz (a - 2 * k) :: Ic0 :: Iz (b0 + 2 * k + posDw nt k - negDw nt k) :: f k).
Proof.
  revert hrem ha hchain.
  induction k as [| k0 IH] using N.peano_ind; intros hrem ha hchain.
  - rewrite shiftPrefK_zero, posDw_zero, negDw_zero. evstep_close.
  - replace (N.succ k0) with (k0 + 1) in * by lia.
    pose proof (IH ltac:(lia) ltac:(lia) (fun j hj => hchain j ltac:(lia))) as Hprev.
    pose proof (hchain k0 ltac:(lia)) as Hrel.
    pose proof (shiftPrefK_valid k0 hvp ltac:(right; lia)) as [HvpK [HremK [_ HentK]]].
    pose proof (HentK u v ds mr ps he) as HeK.
    set (bk := b0 + 2 * k0 + posDw nt k0 - negDw nt k0).
    pose proof (pa1_sound (a0 := a - 2 * (k0 + 1)) (b := bk) HvpK HeK ltac:(lia) Hrel) as Hstep.
    replace (a - 2 * (k0 + 1) + 2) with (a - 2 * k0) in Hstep by lia.
    rewrite <- (shiftPrefK_succ k0 hvp (or_intror hrem)) in Hstep.
    pose proof (negDw_succ nt k0) as Hnd1.
    pose proof (posDw_succ nt k0) as Hpd1.
    pose proof (negDw_le_lin nt k0) as Hnd_le.
    replace (bk + 2 + posDw (tagAfter nt k0) 1 - negDw (tagAfter nt k0) 1)
      with (b0 + 2 * (k0 + 1) + posDw nt (k0 + 1) - negDw nt (k0 + 1)) in Hstep
      by (subst bk; lia).
    eapply evstep_trans; [exact Hprev | exact Hstep].
Qed.

Lemma popA0_sound {pf : Pref} {u v ds mr : N} {ps : list PrefEntry}
    {b0 : N} {nt : SepTag} {tail tail' : list Item}
    (hvp : ValidPref pf) (he : pf_entries pf = PE u v ds mr :: ps) (hrem : 1 <= pf_rem pf)
    (hcar : Carry1Ext nt tail tail') :
  encodeMode M4 ([Ia1] ++ expandPrefAux 0 (pf_entries pf)) (Ic0 :: Iz 0 :: Ic0 :: Iz b0 :: tail) -[ tm ]->*
  encodeMode M4 ([Ia1] ++ expandPrefAux 0 (pf_entries (shiftPref pf)))
    (Ic1 :: Iz (b0 + 2 + posDw nt 1 - negDw nt 1) :: tail').
Proof.
  pose proof (prefJump_lemma (r := Ic0 :: Iz 0 :: Ic0 :: Iz b0 :: tail) hvp he hrem eq_refl) as [_ [_ [_ Hpj]]].
  cbv zeta in Hpj.
  destruct hcar as [_ [Hcar2 _]].
  eapply evstep_trans; [exact Hpj |].
  cbn [app].
  eapply evstep_trans; [apply block_M2_C0Z |].
  eapply evstep_trans; [apply block_M1_C0 |].
  eapply evstep_trans; [apply block_R1_a0 |].
  eapply evstep_trans; [apply (Hcar2 (b0 + 2) _ ltac:(lia)) |].
  rewrite (bump1_pushPref_shift hvp he hrem). apply evstep_refl.
Qed.

Lemma popA1_sound {pf : Pref} {u v ds mr u2 v2 ds2 mr2 : N} {ps2 : list PrefEntry}
    {b0 : N} {nt : SepTag} {tail tail' : list Item}
    (hvp : ValidPref pf) (he : pf_entries pf = PE u v ds mr :: PE u2 v2 ds2 mr2 :: ps2)
    (hrem : 1 <= pf_rem pf) (hcar : Carry1Ext nt tail tail') :
  let pfR := popPrefHead ds (PE u2 v2 ds2 mr2 :: ps2) in
  let pfOut := decV1Pref (shiftPref pfR) in
  ValidPref pfOut /\
  (encodeMode M4 ([Ia1] ++ expandPrefAux 0 (pf_entries pf)) (Ic0 :: Iz 1 :: Ic0 :: Iz b0 :: tail) -[ tm ]->*
   encodeMode M4 ([Ia1] ++ expandPrefAux 0 (pf_entries pfOut))
     (Ic0 :: Iz (u - 2) :: Ic0 :: Iz (v + 3) :: Ic0 :: Ic0 :: Iz (b0 + 2 + posDw nt 1 - negDw nt 1) :: tail')).
Proof.
  cbv zeta.
  pose proof (prefJump_lemma (r := Ic0 :: Iz 1 :: Ic0 :: Iz b0 :: tail) hvp he hrem eq_refl) as [H2u [HvpR [HvpSh Hpj]]].
  cbv zeta in Hpj.
  set (pfR := popPrefHead ds (PE u2 v2 ds2 mr2 :: ps2)) in *.
  set (pfSh := shiftPref pfR) in *.
  assert (Hsh_ent : pf_entries pfSh = PE (u2 - N.double ds - 2) (v2 + N.double ds + 2) (ds + ds2 + 1) (mr2 - ds - 1) :: ps2) by reflexivity.
  pose proof (validPref_decV1 HvpSh Hsh_ent) as HvpOut.
  split; [exact HvpOut |].
  destruct hcar as [Hcar1 _].
  eapply evstep_trans; [exact Hpj |].
  cbn [app].
  eapply evstep_trans; [apply block_M2_C0Z |].
  eapply evstep_trans; [apply block_M1_C0 |].
  eapply evstep_trans; [apply block_R1_a1 |].
  eapply evstep_trans; [apply (Hcar1 (b0 + 2) _ ltac:(lia)) |].
  cbn [bump1].
  replace (v + 3) with ((v + 2) + 1) by lia.
  eapply evstep_trans; [apply block_M4_T00_c0 |].
  eapply evstep_trans; [apply block_L_a1 |].
  cbn [pushZPlus].
  eapply evstep_trans; [apply block_L_bump_pair |].
  rewrite (bump1_expand_decV1 Hsh_ent ltac:(lia)).
  evstep_close.
Qed.

Lemma c1_cycle_sound {u0 v0 b : N} {nt1 nt2 : SepTag}
    {tail tail1 tail2 : list Item} {pfR : Pref}
    (hvpR : ValidPref pfR) (hu : 6 <= u0) (hgeR : pf_entries pfR = [] \/ 3 <= pf_rem pfR)
    (hb1 : 2 <= b) (hb2 : 2 <= b + posDw nt1 1 - negDw nt1 1)
    (hcar1 : Carry1Ext nt1 tail tail1) (hcar2 : Carry1Ext nt2 tail1 tail2) :
  let b1 := b + posDw nt1 1 - negDw nt1 1 in
  let b2 := b1 + 2 + posDw nt2 1 - negDw nt2 1 in
  let pf0 := pushPref u0 v0 pfR in
  let pf3 := pushPref (u0 - 6) (v0 + 5) (shiftPrefK 3 pfR) in
  encodeMode M4 ([Ia1] ++ expandPrefAux 0 (pf_entries pf0)) (Ic1 :: Iz b :: tail) -[ tm ]->*
  encodeMode M4 ([Ia1] ++ expandPrefAux 0 (pf_entries pf3)) (Ic1 :: Iz b2 :: tail2).
Proof.
  cbv zeta.
  set (b1 := b + posDw nt1 1 - negDw nt1 1).
  set (b2 := b1 + 2 + posDw nt2 1 - negDw nt2 1).
  assert (Hge1 : pf_entries pfR = [] \/ 1 <= pf_rem pfR) by (destruct hgeR as [H|H]; [left; exact H | right; lia]).
  pose proof (validPref_shift hvpR Hge1) as [Hvp1 Hexp1].
  pose proof (shiftPref_eq_shiftPrefK1 hvpR Hge1) as Hsh1.
  pose proof (shiftPrefK_valid 1 hvpR Hge1) as [_ [Hrem1 [Hnil1 _]]].
  rewrite <- Hsh1 in Hrem1, Hnil1.
  assert (Hge2 : pf_entries (shiftPref pfR) = [] \/ 1 <= pf_rem (shiftPref pfR))
    by (destruct hgeR as [H|H]; [left; apply Hnil1; exact H | right; lia]).
  pose proof (validPref_shift Hvp1 Hge2) as [Hvp2 Hexp2].
  assert (Hsh2 : shiftPref (shiftPref pfR) = shiftPrefK 2 pfR).
  { rewrite Hsh1, <- (shiftPrefK_succ 1 hvpR); [reflexivity | destruct hgeR as [H|H]; [left; exact H | right; lia]]. }
  pose proof (shiftPrefK_valid 2 hvpR ltac:(destruct hgeR as [H|H]; [left; exact H | right; lia])) as [_ [Hrem2 [Hnil2 _]]].
  rewrite <- Hsh2 in Hrem2, Hnil2.
  assert (Hge3 : pf_entries (shiftPref (shiftPref pfR)) = [] \/ 1 <= pf_rem (shiftPref (shiftPref pfR)))
    by (destruct hgeR as [H|H]; [left; apply Hnil2; exact H | right; lia]).
  pose proof (validPref_shift Hvp2 Hge3) as [_ Hexp3].
  assert (Hsh3 : shiftPref (shiftPref (shiftPref pfR)) = shiftPrefK 3 pfR).
  { rewrite Hsh2, <- (shiftPrefK_succ 2 hvpR hgeR). reflexivity. }
  destruct hcar1 as [Hcar1 _], hcar2 as [_ [Hcar2 _]].
  rewrite expand_pushPref_eq. cbn [app].
  (* Jump 1 *)
  eapply evstep_trans; [apply block_L_a1 |]. cbn [pushZPlus].
  eapply evstep_trans; [apply block_L_bump_pair |].
  eapply evstep_trans; [apply (roundtrip_aux (pf_entries pfR) 0 (pf_rem pfR) u0 _ hvpR ltac:(destruct hgeR as [H|H]; [left; exact H | right; lia])) |].
  replace (0 + 1) with 1 by lia. rewrite <- Hexp1.
  replace u0 with ((u0 - 2) + 2) at 1 by lia.
  eapply evstep_trans; [apply block_R1 |].
  replace (v0 + 1 + 2) with ((v0 + 1) + 2) by lia.
  eapply evstep_trans; [apply block_M2_C1_turn |].
  eapply evstep_trans; [apply block_L_aa1 |]. cbn [pushZPlus].
  eapply evstep_trans; [apply block_L_bump_pair |].
  (* Jump 2 *)
  eapply evstep_trans; [apply (roundtrip_aux (pf_entries (shiftPref pfR)) 0 (pf_rem (shiftPref pfR)) (u0 - 2) _ Hvp1 ltac:(destruct Hge2 as [H|H]; [left; exact H | right; lia])) |].
  replace (0 + 1) with 1 by lia. rewrite <- Hexp2.
  replace (u0 - 2) with ((u0 - 4) + 2) at 1 by lia.
  eapply evstep_trans; [apply block_R1 |].
  replace (v0 + 1 + 0 + 1 + 2) with (v0 + 4) by lia.
  eapply evstep_trans; [apply block_M2_C0A3Z |].
  eapply evstep_trans; [apply (Hcar1 b _ hb1) |].
  cbn [bump1]. eapply evstep_trans; [apply block_L_aa1 |]. cbn [pushZPlus].
  eapply evstep_trans; [apply block_L_bump_pair |].
  eapply evstep_trans; [apply block_L_bump_pair |].
  (* Jump 3 *)
  eapply evstep_trans; [apply (roundtrip_aux (pf_entries (shiftPref (shiftPref pfR))) 0 (pf_rem (shiftPref (shiftPref pfR))) (u0 - 4) _ Hvp2 ltac:(destruct Hge3 as [H|H]; [left; exact H | right; lia])) |].
  replace (0 + 1) with 1 by lia. rewrite <- Hexp3, Hsh3.
  replace (u0 - 4) with ((u0 - 6) + 2) at 1 by lia.
  eapply evstep_trans; [apply block_R1 |].
  eapply evstep_trans; [apply block_M2_C0Z |].
  eapply evstep_trans; [apply block_M1_C0 |].
  eapply evstep_trans; [apply block_R1_a0 |].
  fold b1.
  eapply evstep_trans; [apply (Hcar2 (b1 + 2) _ ltac:(lia)) |].
  rewrite expand_pushPref_eq. cbn [bump1 app].
  destruct (N.eqb_spec (v0 + 4 + 2) 0); [lia |].
  subst b2. evstep_close.
Qed.

Lemma c1_of_chain (k : N) {u0 v0 b0 : N} {nt : SepTag} {pfR : Pref}
    {f : N -> list Item}
    (hvpR : ValidPref pfR) (hu : 6 * k <= u0) (hgeR : pf_entries pfR = [] \/ 3 * k <= pf_rem pfR)
    (hb : 3 <= b0)
    (hchain : forall j, j < 2 * k -> Carry1Ext (tagAfter nt j) (f j) (f (j + 1))) :
  encodeMode M4 ([Ia1] ++ expandPrefAux 0 (pf_entries (pushPref u0 v0 pfR))) (Ic1 :: Iz b0 :: f 0) -[ tm ]->*
  encodeMode M4 ([Ia1] ++ expandPrefAux 0 (pf_entries (pushPref (u0 - 6 * k) (v0 + 5 * k) (shiftPrefK (3 * k) pfR))))
    (Ic1 :: Iz (b0 + 2 * k + posDw nt (2 * k) - negDw nt (2 * k)) :: f (2 * k)).
Proof.
  revert hu hgeR hchain.
  induction k as [| k0 IH] using N.peano_ind; intros hu hgeR hchain.
  - replace (6 * 0) with 0 by lia. replace (5 * 0) with 0 by lia.
    replace (3 * 0) with 0 by lia. replace (2 * 0) with 0 by lia.
    rewrite shiftPrefK_zero, posDw_zero, negDw_zero. evstep_close.
  - replace (N.succ k0) with (k0 + 1) in * by lia.
    assert (Hge0 : pf_entries pfR = [] \/ 3 * k0 <= pf_rem pfR)
      by (destruct hgeR as [H|H]; [left; exact H | right; lia]).
    pose proof (IH ltac:(lia) Hge0 (fun j hj => hchain j ltac:(lia))) as Hprev.
    pose proof (hchain (2 * k0) ltac:(lia)) as Hrel1.
    pose proof (hchain (2 * k0 + 1) ltac:(lia)) as Hrel2.
    pose proof (shiftPrefK_valid (3 * k0) hvpR Hge0) as [HvpK [HremK [HnilK _]]].
    assert (Hge3 : pf_entries (shiftPrefK (3 * k0) pfR) = [] \/ 3 <= pf_rem (shiftPrefK (3 * k0) pfR))
      by (destruct hgeR as [H|H]; [left; apply HnilK; exact H | right; lia]).
    set (bk := b0 + 2 * k0 + posDw nt (2 * k0) - negDw nt (2 * k0)).
    pose proof (negDw_le_lin nt (2 * k0)) as Hnda.
    pose proof (negDw_le_lin nt (2 * k0 + 1)) as Hndb.
    pose proof (negDw_succ nt (2 * k0)) as Hnd1.
    pose proof (posDw_succ nt (2 * k0)) as Hpd1.
    pose proof (negDw_succ nt (2 * k0 + 1)) as Hnd2.
    pose proof (posDw_succ nt (2 * k0 + 1)) as Hpd2.
    pose proof (c1_cycle_sound (u0 := u0 - 6 * k0) (v0 := v0 + 5 * k0) (b := bk)
      (nt1 := tagAfter nt (2 * k0)) (nt2 := tagAfter nt (2 * k0 + 1))
      HvpK ltac:(lia) Hge3 ltac:(subst bk; lia) ltac:(subst bk; lia) Hrel1 Hrel2) as Hstep.
    cbv zeta in Hstep.
    assert (Hsh3 : shiftPrefK 3 (shiftPrefK (3 * k0) pfR) = shiftPrefK (3 * (k0 + 1)) pfR).
    { rewrite (shiftPrefK_add (3 * k0) 3 hvpR); [f_equal; lia | destruct hgeR as [H|H]; [left; exact H | right; lia]]. }
    rewrite Hsh3 in Hstep.
    replace (u0 - 6 * k0 - 6) with (u0 - 6 * (k0 + 1)) in Hstep by lia.
    replace (v0 + 5 * k0 + 5) with (v0 + 5 * (k0 + 1)) in Hstep by lia.
    replace (2 * k0 + 1 + 1) with (2 * (k0 + 1)) in Hstep, Hnd2, Hpd2 by lia.
    replace (bk + posDw (tagAfter nt (2 * k0)) 1 - negDw (tagAfter nt (2 * k0)) 1 + 2 +
             posDw (tagAfter nt (2 * k0 + 1)) 1 - negDw (tagAfter nt (2 * k0 + 1)) 1)
      with (b0 + 2 * (k0 + 1) + posDw nt (2 * (k0 + 1)) - negDw nt (2 * (k0 + 1))) in Hstep
      by (subst bk; lia).
    eapply evstep_trans; [exact Hprev | exact Hstep].
Qed.

Lemma c1_inplace_step {pf : Pref} {u0 v0 ds0 mr0 b0 k : N} {ps : list PrefEntry}
    {nt : SepTag} {f : N -> list Item}
    (hvp : ValidPref pf) (he : pf_entries pf = PE u0 v0 ds0 mr0 :: ps)
    (hk : 3 * k <= pf_rem pf) (hb : 3 <= b0)
    (hchain : forall j, j < 2 * k -> Carry1Ext (tagAfter nt j) (f j) (f (j + 1))) :
  let pfOut := mkPref (PE (u0 - 6 * k) (v0 + 5 * k) (ds0 + 3 * k) (mr0 - 3 * k) :: ps) (pf_rem pf - 3 * k) in
  ValidPref pfOut /\
  (encodeMode M4 ([Ia1] ++ expandPrefAux 0 (pf_entries pf)) (Ic1 :: Iz b0 :: f 0) -[ tm ]->*
   encodeMode M4 ([Ia1] ++ expandPrefAux 0 (pf_entries pfOut))
     (Ic1 :: Iz (b0 + 2 * k + posDw nt (2 * k) - negDw nt (2 * k)) :: f (2 * k))).
Proof.
  cbv zeta.
  pose proof (validPref_pop_fields hvp he) as [HvpR [HgeR _]].
  pose proof (validPref_head_bounds hvp he) as [Hrm H2u].
  assert (Hge3k : pf_entries (popPrefHead ds0 ps) = [] \/ 3 * k <= pf_rem (popPrefHead ds0 ps))
    by (destruct HgeR as [H|H]; [left; exact H | right; lia]).
  pose proof (expand_c1_inplace_eq 0 hvp he ltac:(lia)) as [_ HeIn].
  pose proof (expand_c1_inplace_eq k hvp he hk) as [HvpOut HeOut].
  cbv zeta in HeIn, HvpOut, HeOut.
  pose proof (c1_of_chain k (u0 := u0) (v0 := v0) (b0 := b0) HvpR ltac:(lia) Hge3k hb hchain) as Hfc.
  split; [exact HvpOut |].
  cbn [pf_entries] in HeIn.
  replace (6 * 0) with 0 in HeIn by lia. replace (5 * 0) with 0 in HeIn by lia.
  replace (3 * 0) with 0 in HeIn by lia.
  rewrite !N.sub_0_r, !N.add_0_r, shiftPrefK_zero in HeIn.
  rewrite he, HeIn, HeOut. exact Hfc.
Qed.

Lemma t2_0_sound {pf : Pref} {u v ds mr : N} {ps : list PrefEntry}
    (a2 : N) (rest : list Item)
    (hvp : ValidPref pf) (he : pf_entries pf = PE u v ds mr :: ps) (hrem : 1 <= pf_rem pf) :
  encodeMode M4 ([Ia1] ++ expandPrefAux 0 (pf_entries pf)) (Ic0 :: Iz (a2 + 2) :: Ic0 :: Iz 1 :: It2 0 :: rest) -[ tm ]->*
  encodeMode M4 ([Ia1] ++ expandPrefAux 0 (pf_entries (shiftPref pf)))
    (Ic0 :: Iz a2 :: Ic0 :: Iz 2 :: Ic0 :: It0 0 :: pushZPlus 0 rest).
Proof.
  pose proof (prefJump_lemma (r := Ic0 :: Iz (a2 + 2) :: Ic0 :: Iz 1 :: It2 0 :: rest) hvp he hrem eq_refl) as [_ [_ [_ Hpj]]].
  cbv zeta in Hpj.
  eapply evstep_trans; [exact Hpj |].
  cbn [app].
  eapply evstep_trans; [apply block_M2_C0Z |].
  eapply evstep_trans; [apply block_M1_C0 |].
  eapply evstep_trans; [apply block_R1 |].
  replace (1 + 2) with (1 + 2) by reflexivity.
  eapply evstep_trans; [apply block_M2_T2 |].
  cbn [N.eqb].
  eapply evstep_trans; [apply block_L_aa1 |]. cbn [pushZPlus].
  eapply evstep_trans; [apply block_L_bump_pair |].
  rewrite (bump1_pushPref_shift hvp he hrem). evstep_close.
Qed.

Lemma c0_t0_0_sound {pf : Pref} {u v ds mr : N} {ps : list PrefEntry}
    (a2 b : N) {nt : SepTag} {rtail rNew : list Item}
    (hvp : ValidPref pf) (he : pf_entries pf = PE u v ds mr :: ps) (hrem : 1 <= pf_rem pf)
    (hcar : Carry1Ext nt rtail rNew) :
  encodeMode M4 ([Ia1] ++ expandPrefAux 0 (pf_entries pf))
    (Ic0 :: Iz (a2 + 2) :: Ic0 :: Iz 2 :: Ic0 :: It0 0 :: Iz b :: rtail) -[ tm ]->*
  encodeMode M4 ([Ia1] ++ expandPrefAux 0 (pf_entries (shiftPref pf)))
    (Ic0 :: Iz a2 :: Ic0 :: Iz 4 :: Ic0 :: Iz (b + 2 + posDw nt 1 - negDw nt 1) :: rNew).
Proof.
  pose proof (prefJump_lemma (r := Ic0 :: Iz (a2 + 2) :: Ic0 :: Iz 2 :: Ic0 :: It0 0 :: Iz b :: rtail) hvp he hrem eq_refl) as [_ [_ [_ Hpj]]].
  cbv zeta in Hpj.
  destruct hcar as [Hcar1 _].
  eapply evstep_trans; [exact Hpj |].
  cbn [app].
  eapply evstep_trans; [apply block_M2_C0Z |].
  eapply evstep_trans; [apply block_M1_C0 |].
  eapply evstep_trans; [apply block_R1 |].
  eapply evstep_trans; [apply block_M2_C0T00Z |].
  eapply evstep_trans; [apply (Hcar1 (b + 2) _ ltac:(lia)) |].
  eapply evstep_trans; [apply block_L_bump_pair |].
  eapply evstep_trans; [apply block_L_bump_pair |].
  rewrite (bump1_pushPref_shift hvp he hrem). evstep_close.
Qed.

Lemma c1_pop01_sound {pf : Pref} {uC vC dsC mrC u2 v2 ds2 mr2 : N} {ps2 : list PrefEntry}
    (rTail : list Item) (hvp : ValidPref pf)
    (he : pf_entries pf = PE uC vC dsC mrC :: PE u2 v2 ds2 mr2 :: ps2)
    (hv2 : 1 <= v2 + 2 * dsC) :
  let pfR := popPrefHead dsC (PE u2 v2 ds2 mr2 :: ps2) in
  let pfOut := decV1Pref pfR in
  ValidPref pfOut /\
  (encodeMode M4 ([Ia1] ++ expandPrefAux 0 (pf_entries pf)) (Ic1 :: rTail) -[ tm ]->*
   encodeMode M4 ([Ia1] ++ expandPrefAux 0 (pf_entries pfOut))
     (Ic0 :: Iz uC :: Ic0 :: Iz (vC + 1) :: Ic1 :: rTail)).
Proof.
  cbv zeta.
  pose proof (validPref_pop_fields hvp he) as [HvpR [_ HexpR]].
  cbv zeta in HvpR, HexpR.
  set (pfR := popPrefHead dsC (PE u2 v2 ds2 mr2 :: ps2)) in *.
  assert (HentR : pf_entries pfR = PE (u2 - N.double dsC) (v2 + N.double dsC) (dsC + ds2) (mr2 - dsC) :: ps2) by reflexivity.
  pose proof (validPref_decV1 HvpR HentR) as HvpOut.
  split; [exact HvpOut |].
  assert (Hsrc : [Ia1] ++ expandPrefAux 0 (pf_entries pf) =
    Ia1 :: Iz vC :: Ia1 :: Iz uC :: Ia1 :: expandPrefAux 0 (pf_entries pfR)).
  { rewrite he. change ([Ia1] ++ expandPrefAux 0 (PE uC vC dsC mrC :: PE u2 v2 ds2 mr2 :: ps2)) with
      (Ia1 :: Iz (vC + 2 * 0) :: Ia1 :: Iz (uC - 2 * 0) :: Ia1 :: expandPrefAux (0 + dsC) (PE u2 v2 ds2 mr2 :: ps2)).
    rewrite !N.mul_0_r, !N.add_0_r, !N.sub_0_r, !N.add_0_l, <- HexpR. reflexivity. }
  rewrite Hsrc.
  eapply evstep_trans; [apply block_L_a1 |]. cbn [pushZPlus].
  eapply evstep_trans; [apply block_L_bump_pair |].
  rewrite (bump1_expand_decV1 HentR ltac:(rewrite N.double_spec; lia)).
  apply evstep_refl.
Qed.

Lemma c1_pop23_sound {pf : Pref} {uC vC dsC mrC u2 v2 ds2 mr2 : N} {ps2 : list PrefEntry}
    (rTail : list Item) (hvp : ValidPref pf)
    (he : pf_entries pf = PE uC vC dsC mrC :: PE u2 v2 ds2 mr2 :: ps2)
    (hu : 2 <= uC) (hrem2 : 1 <= mr2 - dsC) :
  let pfR := popPrefHead dsC (PE u2 v2 ds2 mr2 :: ps2) in
  let pfOut := decV1Pref (shiftPref pfR) in
  ValidPref pfOut /\
  (encodeMode M4 ([Ia1] ++ expandPrefAux 0 (pf_entries pf)) (Ic1 :: rTail) -[ tm ]->*
   encodeMode M4 ([Ia1] ++ expandPrefAux 0 (pf_entries pfOut))
     (Ic0 :: Iz (uC - 2) :: Ic0 :: Iz (vC + 2) :: Ic0 :: It0 1 :: rTail)).
Proof.
  cbv zeta.
  destruct pf as [es rem]. cbn [pf_entries pf_rem] in *. subst es.
  pose proof (prefListWF_cons2_u hvp) as [Hds [Hmr_eq _]].
  assert (Hrem1 : 1 <= rem).
  { cbn [pf_rem] in Hmr_eq. rewrite Hmr_eq. pose proof (N.Div0.div_le_mono 2 uC 2 hu).
    replace (2 / 2) with 1 in H by reflexivity. lia. }
  pose proof (prefJump_lemma (r := Ic1 :: rTail) hvp eq_refl Hrem1 eq_refl) as [_ [HvpR [HvpSh Hpj]]].
  cbv zeta in Hpj.
  set (pfR := popPrefHead dsC (PE u2 v2 ds2 mr2 :: ps2)) in *.
  set (pfSh := shiftPref pfR) in *.
  assert (Hsh_ent : pf_entries pfSh = PE (u2 - N.double dsC - 2) (v2 + N.double dsC + 2) (dsC + ds2 + 1) (mr2 - dsC - 1) :: ps2) by reflexivity.
  pose proof (validPref_decV1 HvpSh Hsh_ent) as HvpOut.
  split; [exact HvpOut |].
  eapply evstep_trans; [exact Hpj |]. cbn [app].
  replace (vC + 3) with ((vC + 1) + 2) by lia.
  eapply evstep_trans; [apply block_M2_C1_turn |].
  eapply evstep_trans; [apply block_L_aa1 |]. cbn [pushZPlus].
  eapply evstep_trans; [apply block_L_bump_pair |].
  rewrite (bump1_expand_decV1 Hsh_ent ltac:(lia)).
  evstep_close.
Qed.

Lemma c1_pop45_sound {pf : Pref} {uC vC dsC mrC u2 v2 ds2 mr2 : N} {ps2 : list PrefEntry}
    {bC : N} {nt1 : SepTag} {tail tail1 : list Item}
    (hvp : ValidPref pf)
    (he : pf_entries pf = PE uC vC dsC mrC :: PE u2 v2 ds2 mr2 :: ps2)
    (hu : 4 <= uC) (hrem2 : 2 <= mr2 - dsC) (hb : 2 <= bC)
    (hcar1 : Carry1Ext nt1 tail tail1) :
  let pfR := popPrefHead dsC (PE u2 v2 ds2 mr2 :: ps2) in
  let pfOut := decV1Pref (shiftPrefK 2 pfR) in
  ValidPref pfOut /\
  (encodeMode M4 ([Ia1] ++ expandPrefAux 0 (pf_entries pf)) (Ic1 :: Iz bC :: tail) -[ tm ]->*
   encodeMode M4 ([Ia1] ++ expandPrefAux 0 (pf_entries pfOut))
     (Ic0 :: Iz (uC - 4) :: Ic0 :: Iz (vC + 4) :: Ic0 :: Iz 0 :: Ic0 ::
       Iz (bC + posDw nt1 1 - negDw nt1 1) :: tail1)).
Proof.
  cbv zeta.
  pose proof (validPref_pop_fields hvp he) as [HvpR [_ HexpR]].
  cbv zeta in HvpR, HexpR.
  set (pfR := popPrefHead dsC (PE u2 v2 ds2 mr2 :: ps2)) in *.
  assert (HremR : pf_rem pfR = mr2 - dsC) by reflexivity.
  assert (H1 : pf_entries pfR = [] \/ 1 <= pf_rem pfR) by (right; lia).
  assert (H2 : pf_entries pfR = [] \/ 2 <= pf_rem pfR) by (right; lia).
  pose proof (validPref_shift HvpR H1) as [Hvp1 Hexp1].
  pose proof (shiftPref_eq_shiftPrefK1 HvpR H1) as Hsh1.
  pose proof (shiftPrefK_valid 1 HvpR H1) as [_ [Hrem1 _]].
  rewrite <- Hsh1 in Hrem1.
  assert (H1' : pf_entries (shiftPref pfR) = [] \/ 1 <= pf_rem (shiftPref pfR)) by (right; lia).
  pose proof (validPref_shift Hvp1 H1') as [Hvp2 Hexp2].
  assert (Hsh2 : shiftPref (shiftPref pfR) = shiftPrefK 2 pfR).
  { rewrite Hsh1, <- (shiftPrefK_succ 1 HvpR H2). reflexivity. }
  assert (Hpf2_ent : pf_entries (shiftPrefK 2 pfR) =
    PE (u2 - N.double dsC - 4) (v2 + N.double dsC + 4) (dsC + ds2 + 2) (mr2 - dsC - 2) :: ps2) by reflexivity.
  pose proof (validPref_decV1 (pf := shiftPrefK 2 pfR) ltac:(rewrite <- Hsh2; exact Hvp2) Hpf2_ent) as HvpOut.
  split; [exact HvpOut |].
  destruct hcar1 as [Hcar1 _].
  assert (Hsrc : [Ia1] ++ expandPrefAux 0 (pf_entries pf) =
    Ia1 :: Iz vC :: Ia1 :: Iz uC :: Ia1 :: expandPrefAux 0 (pf_entries pfR)).
  { rewrite he. change ([Ia1] ++ expandPrefAux 0 (PE uC vC dsC mrC :: PE u2 v2 ds2 mr2 :: ps2)) with
      (Ia1 :: Iz (vC + 2 * 0) :: Ia1 :: Iz (uC - 2 * 0) :: Ia1 :: expandPrefAux (0 + dsC) (PE u2 v2 ds2 mr2 :: ps2)).
    rewrite !N.mul_0_r, !N.add_0_r, !N.sub_0_r, !N.add_0_l, <- HexpR. reflexivity. }
  rewrite Hsrc.
  eapply evstep_trans; [apply block_L_a1 |]. cbn [pushZPlus].
  eapply evstep_trans; [apply block_L_bump_pair |].
  eapply evstep_trans; [apply (roundtrip_aux (pf_entries pfR) 0 (pf_rem pfR) uC _ HvpR ltac:(right; lia)) |].
  replace (0 + 1) with 1 by lia. rewrite <- Hexp1.
  replace uC with ((uC - 2) + 2) at 1 by lia.
  eapply evstep_trans; [apply block_R1 |].
  eapply evstep_trans; [apply block_M2_C1_turn |].
  eapply evstep_trans; [apply block_L_aa1 |]. cbn [pushZPlus].
  eapply evstep_trans; [apply block_L_bump_pair |].
  eapply evstep_trans; [apply (roundtrip_aux (pf_entries (shiftPref pfR)) 0 (pf_rem (shiftPref pfR)) (uC - 2) _ Hvp1 ltac:(right; lia)) |].
  replace (0 + 1) with 1 by lia. rewrite <- Hexp2, Hsh2.
  replace (uC - 2) with ((uC - 4) + 2) at 1 by lia.
  eapply evstep_trans; [apply block_R1 |].
  replace (vC + 1 + 0 + 1 + 2) with (vC + 4) by lia.
  eapply evstep_trans; [apply block_M2_C0A3Z |].
  eapply evstep_trans; [apply (Hcar1 bC _ hb) |].
  cbn [bump1]. eapply evstep_trans; [apply block_L_aa1 |]. cbn [pushZPlus].
  eapply evstep_trans; [apply block_L_bump_pair |].
  eapply evstep_trans; [apply block_L_bump_pair |].
  rewrite (bump1_expand_decV1 Hpf2_ent ltac:(lia)).
  apply evstep_refl.
Qed.

(* ===== Lazy-Carry LStack Semantics & Soundness ===== *)

Definition lstackCap (s : LStack) : N :=
  match s with
  | LSBase r => baseCapLS 48%nat r
  | LSNode _ _ _ _ capR _ => capR
  end.

Fixpoint evalLS (s : LStack) (k : N) : list Item :=
  match s with
  | LSBase r => carryN r k
  | LSNode tO bO kP _ _ rest =>
    let kTot := kP + k in
    let oc := outCnt tO kTot in
    let rc := evalLS rest oc in
    match peekTagLS rest with
    | None => emitSep (tagAfter tO kTot) (Iz (bO + localAdd tO kTot) :: rc)
    | Some nt =>
      emitSep (tagAfter tO kTot) (Iz (bO + localAdd tO kTot + posDw nt oc - negDw nt oc) :: rc)
    end
  end.

Fixpoint LStackWF (s : LStack) : Prop :=
  match s with
  | LSBase _ => True
  | LSNode tO bO kP tC capR rest =>
    LStackWF rest /\
    3 <= bO /\
    tC = tagAfter tO kP /\
    outCnt tO (kP + capR) <= lstackCap rest /\
    (outCnt tO (kP + capR) = 0 \/ peekTagLS rest <> None)
  end.

Lemma localAdd_zero_of_outCnt_zero (t : SepTag) (k : N) (hz : outCnt t k = 0) :
  localAdd t k = 0.
Proof.
  destruct t; unfold outCnt, localAdd in *.
  - destruct (N_cases2 k) as [-> | [-> | [k' ->]]]; [reflexivity | reflexivity |].
    replace (k' + 2 <=? 1) with false in * by (symmetry; apply N.leb_gt; lia). lia.
  - destruct (N_cases1 k) as [-> | [k' ->]]; [reflexivity |].
    rewrite N_eqb_add_pos_0 in hz. lia.
  - rewrite outCnt0_eq_div in hz. rewrite localAdd0_eq_div.
    destruct (N.eqb_spec (k mod 3) 2); lia.
  - destruct (N_cases2 k) as [-> | [-> | [k' ->]]]; [reflexivity | cbn in hz; lia |].
    rewrite N_eqb_add_pos_0, N_eqb_add2_1 in hz. lia.
  - destruct (N_cases1 k) as [-> | [k' ->]]; [reflexivity |].
    rewrite N_eqb_add_pos_0 in hz. lia.
Qed.

Lemma flushLS_eq_evalLS : forall (s : LStack) (k : N),
  LStackWF s -> k <= lstackCap s -> flushLS s k = evalLS s k.
Proof.
  induction s as [r | tO bO kP tC capR rest IH]; intros k hwf hk.
  - cbn [lstackCap] in hk. cbn [flushLS evalLS].
    pose proof (carryOk_f_mono_k 48%nat r k (baseCapLS 48%nat r) hk (baseCapLS_sound 48%nat r)) as Hok48.
    apply carryNFast_eq. apply (carryOk_f_mono_fuel 48%nat 128%nat r k ltac:(lia) Hok48).
  - destruct hwf as [HwfR [HbO [HtC [Hoc_le Hpt_or]]]].
    cbn [lstackCap] in hk. cbn [flushLS evalLS].
    assert (Hoc_k : outCnt tO (kP + k) <= lstackCap rest).
    { eapply N.le_trans; [apply (outCnt_mono tO (a := kP + k) (b := kP + capR)); lia | exact Hoc_le]. }
    destruct (kP + k) as [| p] eqn:Hktot.
    + rewrite (IH 0 HwfR ltac:(lia)).
      rewrite outCnt_zero, localAdd_zero, tagAfter_zero.
      destruct (peekTagLS rest) as [nt |]; [rewrite posDw_zero, negDw_zero |];
        f_equal; f_equal; f_equal; lia.
    + rewrite (flushInfo_eq tO (Npos p) ltac:(lia)).
      rewrite (IH (outCnt tO (Npos p)) HwfR Hoc_k).
      destruct (outCnt tO (Npos p)) as [| q] eqn:Hoc.
      * pose proof (localAdd_zero_of_outCnt_zero tO (Npos p) Hoc) as Hla0.
        rewrite Hla0. destruct (peekTagLS rest) as [nt |]; [rewrite posDw_zero, negDw_zero |];
          f_equal; f_equal; f_equal; lia.
      * destruct (peekTagLS rest) as [nt |] eqn:Hpt.
        -- reflexivity.
        -- assert (Hne_all : outCnt tO (kP + capR) <> 0).
           { pose proof (outCnt_mono tO (a := kP + k) (b := kP + capR) ltac:(lia)) as Hm.
             rewrite Hktot, Hoc in Hm. lia. }
           destruct Hpt_or as [Hz | Hnn]; [contradiction | contradiction].
Qed.

Lemma evalLS_step : forall (s : LStack) (k : N),
  LStackWF s -> k < lstackCap s ->
  exists nt, peekTagLS s = Some nt /\
    Carry1Ext (tagAfter nt k) (evalLS s k) (evalLS s (k + 1)).
Proof.
  induction s as [r | tO bO kP tC capR rest IH]; intros k hwf hk.
  - cbn [lstackCap] in hk.
    pose proof (carryOk_f_mono_k 48%nat r (k + 1) (baseCapLS 48%nat r) ltac:(lia) (baseCapLS_sound 48%nat r)) as Hok48.
    pose proof (carryOk_f_peekTag 48%nat r (k + 1) ltac:(lia) Hok48) as [nt Hnt].
    exists nt. split; [exact Hnt |].
    cbn [evalLS]. unfold carryN.
    apply (carryN_f_step_sound 128%nat r nt k Hnt (carryOk_f_mono_fuel 48%nat 128%nat r (k + 1) ltac:(lia) Hok48)).
  - destruct hwf as [HwfR [HbO [HtC [Hoc_le Hpt_or]]]].
    cbn [lstackCap] in hk. exists tC. split; [reflexivity |].
    rewrite HtC, tagAfter_add.
    set (m := kP + k).
    cbn [evalLS]. replace (kP + (k + 1)) with (m + 1) by (subst m; lia). fold m.
    assert (Hoc_m1 : outCnt tO (m + 1) <= lstackCap rest).
    { eapply N.le_trans; [apply (outCnt_mono tO (a := m + 1) (b := kP + capR)); subst m; lia | exact Hoc_le]. }
    pose proof (tagAfter_succ tO m) as Hta.
    pose proof (outCnt_succ tO m) as Hoc.
    pose proof (localAdd_succ tO m) as Hla.
    destruct (tagAfter tO m) eqn:Htm; cbn [stepTag] in Hta.
    + rewrite Hta, Hoc, Hla, !N.add_0_r.
      destruct (peekTagLS rest); apply carry1Ext_sC.
    + pose proof (IH (outCnt tO m) HwfR ltac:(lia)) as [nt [Hnt Hrel]].
      rewrite Hnt, Hta, Hoc, Hla, N.add_0_r.
      pose proof (b_ge_two_carry tO nt HbO m) as Hbg.
      pose proof (posDw_succ nt (outCnt tO m)) as Hpd.
      pose proof (negDw_succ nt (outCnt tO m)) as Hnd.
      set (bk := bO + localAdd tO m + posDw nt (outCnt tO m) - negDw nt (outCnt tO m)).
      replace (bO + localAdd tO m + posDw nt (outCnt tO m + 1) - negDw nt (outCnt tO m + 1))
        with (bk + posDw (tagAfter nt (outCnt tO m)) 1 - negDw (tagAfter nt (outCnt tO m)) 1)
        by (subst bk; rewrite Hpd, Hnd; lia).
      apply carry1Ext_sT; [subst bk; lia | exact Hrel].
    + rewrite Hta, Hoc, Hla, !N.add_0_r.
      destruct (peekTagLS rest); apply carry1Ext_s0.
    + pose proof (IH (outCnt tO m) HwfR ltac:(lia)) as [nt [Hnt Hrel]].
      rewrite Hnt, Hta, Hoc, Hla, N.add_0_r.
      pose proof (b_ge_two_carry tO nt HbO m) as Hbg.
      pose proof (posDw_succ nt (outCnt tO m)) as Hpd.
      pose proof (negDw_succ nt (outCnt tO m)) as Hnd.
      set (bk := bO + localAdd tO m + posDw nt (outCnt tO m) - negDw nt (outCnt tO m)).
      replace (bO + localAdd tO m + posDw nt (outCnt tO m + 1) - negDw nt (outCnt tO m + 1))
        with (bk + posDw (tagAfter nt (outCnt tO m)) 1 - negDw (tagAfter nt (outCnt tO m)) 1)
        by (subst bk; rewrite Hpd, Hnd; lia).
      apply carry1Ext_s1; [subst bk; lia | exact Hrel].
    + pose proof (IH (outCnt tO m) HwfR ltac:(lia)) as [nt [Hnt Hrel]].
      rewrite Hnt, Hta, Hoc, Hla.
      pose proof (b_ge_two_carry tO nt HbO m) as Hbg.
      pose proof (posDw_succ nt (outCnt tO m)) as Hpd.
      pose proof (negDw_succ nt (outCnt tO m)) as Hnd.
      set (bk := bO + localAdd tO m + posDw nt (outCnt tO m) - negDw nt (outCnt tO m)).
      replace (bO + (localAdd tO m + 2) + posDw nt (outCnt tO m + 1) - negDw nt (outCnt tO m + 1))
        with (bk + 2 + posDw (tagAfter nt (outCnt tO m)) 1 - negDw (tagAfter nt (outCnt tO m)) 1)
        by (subst bk; rewrite Hpd, Hnd; lia).
      apply (carry1Ext_s2 (b := bk) Hrel).
Qed.

Lemma node_advance_wf {tO tC : SepTag} {bO kP capR k : N} {rest : LStack}
    (hwf : LStackWF (LSNode tO bO kP tC capR rest)) (hk : k <= capR) :
  let s' := LSNode tO bO (kP + k) (tagAfter tC k) (capR - k) rest in
  LStackWF s' /\ evalLS s' 0 = evalLS (LSNode tO bO kP tC capR rest) k.
Proof.
  cbv zeta. destruct hwf as [HwfR [HbO [HtC [Hoc_le Hpt_or]]]].
  assert (Hsum : kP + k + (capR - k) = kP + capR) by lia.
  repeat split; [exact HwfR | exact HbO | rewrite HtC, tagAfter_add; reflexivity | rewrite Hsum; exact Hoc_le | rewrite Hsum; exact Hpt_or |].
  cbn [evalLS]. rewrite N.add_0_r. reflexivity.
Qed.

Lemma pushDigitLS_wf (t : SepTag) (b : N) (s : LStack) (hwf : LStackWF s) :
  LStackWF (pushDigitLS t b s) /\
  evalLS (pushDigitLS t b s) 0 = emitSep t (Iz b :: evalLS s 0).
Proof.
  unfold pushDigitLS.
  destruct (N.leb_spec 3 b) as [Hb | _].
  - assert (H0 : forall cNew, evalLS (LSNode t b 0 t cNew s) 0 = emitSep t (Iz b :: evalLS s 0)).
    { intro cNew. cbn [evalLS]. rewrite N.add_0_l, outCnt_zero, localAdd_zero, tagAfter_zero.
      destruct (peekTagLS s) as [nt |]; [rewrite posDw_zero, negDw_zero |];
        f_equal; f_equal; f_equal; lia. }
    destruct s as [r | tO bO kP tC capR rest].
    + split; [split; [exact hwf | split; [exact Hb | split; [rewrite tagAfter_zero; reflexivity | split]]] | apply H0].
      * cbn [lstackCap]. rewrite N.add_0_l. apply outCnt_capClamp.
      * rewrite N.add_0_l.
        destruct (N.eqb_spec (outCnt t (capClamp (invOut t (baseCapLS 48%nat r)))) 0) as [Hz | Hnz]; [left; exact Hz | right].
        pose proof (outCnt_capClamp t (baseCapLS 48%nat r)) as Hle.
        pose proof (carryOk_f_peekTag 48%nat r (baseCapLS 48%nat r) ltac:(lia) (baseCapLS_sound 48%nat r)) as [nt Hnt].
        cbn [peekTagLS]. rewrite Hnt. discriminate.
    + destruct (N.leb_spec capClampLim capR) as [Hbig | _].
      * split; [split; [exact hwf | split; [exact Hb | split; [rewrite tagAfter_zero; reflexivity | split]]] | apply H0].
        -- cbn [lstackCap]. rewrite N.add_0_l. eapply N.le_trans; [apply outCnt_le_self | exact Hbig].
        -- right; cbn [peekTagLS]; discriminate.
      * split; [split; [exact hwf | split; [exact Hb | split; [rewrite tagAfter_zero; reflexivity | split]]] | apply H0].
        -- cbn [lstackCap]. rewrite N.add_0_l. apply outCnt_capClamp.
        -- right; cbn [peekTagLS]; discriminate.
  - rewrite (flushLS_eq_evalLS s 0 hwf ltac:(lia)).
    split; [exact I |]. cbn [evalLS]. unfold carryN. rewrite carryN_f_zero. reflexivity.
Qed.

Lemma carry1LS_wf (s : LStack) (hwf : LStackWF s) :
  match carry1LS s with
  | C1LNone s' => LStackWF s' /\ evalLS s' 0 = evalLS s 0
  | C1LOk nt s' => LStackWF s' /\ Carry1Ext nt (evalLS s 0) (evalLS s' 0)
  end.
Proof.
  unfold carry1LS. destruct s as [r | tO bO kP tC capR rest].
  - pose proof (carry1Own_sound r) as Hc.
    destruct (carry1Own r) as [nt r' | r']; split; try exact I;
      cbn [evalLS]; unfold carryN; rewrite !carryN_f_zero; exact Hc.
  - destruct (N.leb_spec 1 capR) as [H1 | _].
    + pose proof (node_advance_wf hwf H1) as [Hwf' Hev'].
      pose proof (evalLS_step (LSNode tO bO kP tC capR rest) 0 hwf ltac:(cbn [lstackCap]; lia)) as [nt [Hnt Hrel]].
      inversion Hnt; subst nt. rewrite tagAfter_zero in Hrel.
      split; [exact Hwf' | rewrite Hev'; exact Hrel].
    + rewrite (flushLS_eq_evalLS _ 0 hwf ltac:(lia)).
      pose proof (carry1Own_sound (evalLS (LSNode tO bO kP tC capR rest) 0)) as Hc.
      destruct (carry1Own (evalLS (LSNode tO bO kP tC capR rest) 0)) as [nt r' | r'];
        split; try exact I; cbn [evalLS]; unfold carryN; rewrite !carryN_f_zero; exact Hc.
Qed.

(* ===== drainC1Own, drainC1LS, drainPFGoLS_f, drainPFGoOwn, drainPFT20, drainPFOwn ===== *)

Lemma carryN_cap_sound (r : list Item) (kmax : N) :
  carryN_cap r kmax <= kmax /\ carryOk_f 128%nat r (carryN_cap r kmax).
Proof. exact (carryN_cap_f_sound 128%nat r kmax). Qed.

Lemma drainC1Own_sound (r : list Item) (pf : Pref) (hvp : ValidPref pf) :
  match drainC1Own r pf with
  | mkDRes r' pf' _ =>
    ValidPref pf' /\
    (forall e ps, pf_entries pf = e :: ps -> exists e', pf_entries pf' = e' :: ps) /\
    (encodeMode M4 ([Ia1] ++ expandPrefAux 0 (pf_entries pf)) r -[ tm ]->*
     encodeMode M4 ([Ia1] ++ expandPrefAux 0 (pf_entries pf')) r')
  end.
Proof.
  assert (Hnoop : forall r0,
    ValidPref pf /\
    (forall e ps, pf_entries pf = e :: ps -> exists e', pf_entries pf = e' :: ps) /\
    (encodeMode M4 ([Ia1] ++ expandPrefAux 0 (pf_entries pf)) r0 -[ tm ]->*
     encodeMode M4 ([Ia1] ++ expandPrefAux 0 (pf_entries pf)) r0)).
  { intro r0. repeat split; [exact hvp | intros e ps H; exists e; exact H | apply evstep_refl]. }
  unfold drainC1Own. destruct pf as [[| [u0 v0 ds0 mr0] ps] rem]; [apply Hnoop |].
  destruct r as [| x1 r1]; [apply Hnoop |].
  destruct x1; try apply Hnoop.
  destruct r1 as [| x2 tail]; [apply Hnoop |].
  destruct x2; try apply Hnoop.
  rewrite div3_eq.
  destruct (N.leb_spec 1 (rem / 3)) as [Hkm1 | _]; [| cbn [andb]; apply Hnoop].
  destruct (N.leb_spec 3 n) as [Hb3 | _]; [| cbn [andb]; apply Hnoop].
  cbn [andb]. set (kmax := rem / 3). rewrite N.double_spec.
  destruct (carryN_try_f 100%nat tail (2 * kmax)) as [pd nd tail' |] eqn:Htr.
  - pose proof (carryN_try_f_sound 100%nat tail (2 * kmax) pd nd tail' ltac:(lia) Htr) as [nt [Hnt [Hok [Hpd [Hnd Htail']]]]].
    assert (Hchain : forall j, j < 2 * kmax -> Carry1Ext (tagAfter nt j) (carryN_f 100%nat tail j) (carryN_f 100%nat tail (j + 1))).
    { intros j hj. apply (carryN_f_step_sound 100%nat tail nt j Hnt (carryOk_f_mono_k 100%nat tail (j + 1) (2 * kmax) ltac:(lia) Hok)). }
    assert (H3km : 3 * kmax <= rem) by (subst kmax; apply N.Div0.mul_div_le).
    pose proof (c1_inplace_step (k := kmax) (b0 := n) hvp eq_refl H3km Hb3 Hchain) as [HvpOut Hst].
    cbv zeta in HvpOut, Hst. cbn [pf_entries pf_rem] in HvpOut, Hst.
    rewrite mul3_eq, mul5_eq, mul6_eq, Hpd, Hnd, Htail'.
    repeat split; [exact HvpOut | intros e ps1 He; inversion He; subst; eexists; reflexivity |].
    rewrite carryN_f_zero in Hst. exact Hst.
  - destruct (peekTag tail) as [nt |] eqn:Hpt; [| apply Hnoop].
    rewrite N.div2_div. set (k := carryN_cap tail (2 * kmax) / 2).
    destruct (N.leb_spec 1 k) as [Hk1 | _]; [| apply Hnoop].
    pose proof (carryN_cap_sound tail (2 * kmax)) as [Hcap_le Hcap_ok].
    assert (H2k_le : 2 * k <= carryN_cap tail (2 * kmax)) by (subst k; apply N.Div0.mul_div_le).
    pose proof (carryOk_f_mono_k 128%nat tail (2 * k) _ H2k_le Hcap_ok) as Hok2k.
    assert (Hchain : forall j, j < 2 * k -> Carry1Ext (tagAfter nt j) (carryN tail j) (carryN tail (j + 1))).
    { intros j hj. apply (carryN_f_step_sound 128%nat tail nt j Hpt (carryOk_f_mono_k 128%nat tail (j + 1) (2 * k) ltac:(lia) Hok2k)). }
    assert (H3k : 3 * k <= rem) by (subst kmax; pose proof (N.Div0.mul_div_le rem 3); lia).
    pose proof (c1_inplace_step (k := k) (b0 := n) hvp eq_refl H3k Hb3 Hchain) as [HvpOut Hst].
    cbv zeta in HvpOut, Hst. cbn [pf_entries pf_rem] in HvpOut, Hst.
    rewrite N.double_spec, mul3_eq, mul5_eq, mul6_eq.
    repeat split; [exact HvpOut | intros e ps1 He; inversion He; subst; eexists; reflexivity |].
    unfold carryN in Hst at 1. rewrite carryN_f_zero in Hst. exact Hst.
Qed.

Lemma drainC1LS_sound (b0 : N) (tail : LStack) (pf : Pref)
    (hwf : LStackWF tail) (hvp : ValidPref pf) :
  match drainC1LS b0 tail pf with
  | DC1LFail rC pfC _ =>
    ValidPref pfC /\
    (encodeMode M4 ([Ia1] ++ expandPrefAux 0 (pf_entries pf)) (Ic1 :: Iz b0 :: evalLS tail 0) -[ tm ]->*
     encodeMode M4 ([Ia1] ++ expandPrefAux 0 (pf_entries pfC)) rC)
  | DC1LMk bC tailC pfC _ =>
    LStackWF tailC /\ ValidPref pfC /\
    (forall e ps, pf_entries pf = e :: ps -> exists e', pf_entries pfC = e' :: ps) /\
    (encodeMode M4 ([Ia1] ++ expandPrefAux 0 (pf_entries pf)) (Ic1 :: Iz b0 :: evalLS tail 0) -[ tm ]->*
     encodeMode M4 ([Ia1] ++ expandPrefAux 0 (pf_entries pfC)) (Ic1 :: Iz bC :: evalLS tailC 0))
  end.
Proof.
  assert (Hnoop :
    LStackWF tail /\ ValidPref pf /\
    (forall e ps, pf_entries pf = e :: ps -> exists e', pf_entries pf = e' :: ps) /\
    (encodeMode M4 ([Ia1] ++ expandPrefAux 0 (pf_entries pf)) (Ic1 :: Iz b0 :: evalLS tail 0) -[ tm ]->*
     encodeMode M4 ([Ia1] ++ expandPrefAux 0 (pf_entries pf)) (Ic1 :: Iz b0 :: evalLS tail 0))).
  { repeat split; [exact hwf | exact hvp | intros e ps H; exists e; exact H | apply evstep_refl]. }
  assert (Hown_wrap : forall r, r = evalLS tail 0 ->
    match (match drainC1Own (Ic1 :: Iz b0 :: r) pf with
           | mkDRes (Ic1 :: Iz bC :: tailC) pfC did => DC1LMk bC (LSBase tailC) pfC did
           | mkDRes rC pfC did => DC1LFail rC pfC did
           end) with
    | DC1LFail rC pfC _ =>
      ValidPref pfC /\
      (encodeMode M4 ([Ia1] ++ expandPrefAux 0 (pf_entries pf)) (Ic1 :: Iz b0 :: evalLS tail 0) -[ tm ]->*
       encodeMode M4 ([Ia1] ++ expandPrefAux 0 (pf_entries pfC)) rC)
    | DC1LMk bC tailC pfC _ =>
      LStackWF tailC /\ ValidPref pfC /\
      (forall e ps, pf_entries pf = e :: ps -> exists e', pf_entries pfC = e' :: ps) /\
      (encodeMode M4 ([Ia1] ++ expandPrefAux 0 (pf_entries pf)) (Ic1 :: Iz b0 :: evalLS tail 0) -[ tm ]->*
       encodeMode M4 ([Ia1] ++ expandPrefAux 0 (pf_entries pfC)) (Ic1 :: Iz bC :: evalLS tailC 0))
    end).
  { intros r ->.
    pose proof (drainC1Own_sound (Ic1 :: Iz b0 :: evalLS tail 0) pf hvp) as Hd.
    destruct (drainC1Own (Ic1 :: Iz b0 :: evalLS tail 0) pf) as [rC pfC did].
    destruct Hd as [HvpC [HtailE Hst]].
    destruct rC as [| x1 rC1]; [split; [exact HvpC | exact Hst] |].
    destruct x1; try (split; [exact HvpC | exact Hst]).
    destruct rC1 as [| x2 tailC]; [split; [exact HvpC | exact Hst] |].
    destruct x2; try (split; [exact HvpC | exact Hst]).
    split; [exact I | split; [exact HvpC | split; [exact HtailE |]]].
    cbn [evalLS]. unfold carryN. rewrite carryN_f_zero. exact Hst. }
  unfold drainC1LS. destruct pf as [[| [u0 v0 ds0 mr0] ps] rem]; [exact Hnoop |].
  rewrite div3_eq.
  destruct (N.leb_spec 1 (rem / 3)) as [Hkm1 | _]; [| cbn [andb]; exact Hnoop].
  destruct (N.leb_spec 3 b0) as [Hb3 | _]; [| cbn [andb]; exact Hnoop].
  cbn [andb]. set (kmax := rem / 3). rewrite N.double_spec.
  destruct tail as [r | tO bO kP tC capR rest].
  - apply Hown_wrap. cbn [evalLS]. unfold carryN. rewrite carryN_f_zero. reflexivity.
  - destruct (N.leb_spec (2 * kmax) capR) as [Hcap | _].
    + rewrite tagPosNeg_eq, mul3_eq, mul5_eq, mul6_eq.
      assert (Hchain : forall j, j < 2 * kmax ->
        Carry1Ext (tagAfter tC j) (evalLS (LSNode tO bO kP tC capR rest) j) (evalLS (LSNode tO bO kP tC capR rest) (j + 1))).
      { intros j hj. pose proof (evalLS_step (LSNode tO bO kP tC capR rest) j hwf ltac:(cbn [lstackCap]; lia)) as [nt [Hnt Hr]].
        inversion Hnt; subst nt. exact Hr. }
      pose proof (node_advance_wf hwf Hcap) as [Hwf' Hev'].
      assert (H3km : 3 * kmax <= rem) by (subst kmax; apply N.Div0.mul_div_le).
      pose proof (c1_inplace_step (k := kmax) (b0 := b0) hvp eq_refl H3km Hb3 Hchain) as [HvpOut Hst].
      cbv zeta in HvpOut, Hst. cbn [pf_entries pf_rem] in HvpOut, Hst.
      split; [exact Hwf' | split; [exact HvpOut | split; [intros e ps1 He; inversion He; subst; eexists; reflexivity |]]].
      rewrite Hev'. exact Hst.
    + apply Hown_wrap. apply (flushLS_eq_evalLS _ 0 hwf ltac:(lia)).
Qed.

Definition drainPF_finish (ps : list PrefEntry) (a1 b1 : N) (tail1 : LStack)
    (u1 v1 ds1 mr1 rem1 : N) (did1 : bool) : DRes :=
  let r := flushLS tail1 0 in
  mkDRes (Ic0 :: Iz a1 :: Ic0 :: Iz b1 :: r) (mkPref (PE u1 v1 ds1 mr1 :: ps) rem1) did1.

Definition drainPF_phase2
    (ih : list PrefEntry -> N -> N -> N -> N -> N -> N -> N -> LStack -> bool -> DRes)
    (ps : list PrefEntry) (a1 b1 : N) (tail1 : LStack) (u1 v1 ds1 mr1 rem1 : N) (did1 : bool) : DRes :=
  if (3 <=? b1) && (1 <=? rem1) then
    if a1 =? 0 then
      match carry1LS tail1 with
      | C1LNone t0 => drainPF_finish ps 0 b1 t0 u1 v1 ds1 mr1 rem1 did1
      | C1LOk nt2 t2 =>
        let b2 := match nt2 with TagC => b1 + 4 | Tag0 => b1 + 1 | _ => b1 + 2 end in
        let pfS := mkPref (PE (u1 - 2) (v1 + 2) (ds1 + 1) (mr1 - 1) :: ps) (rem1 - 1) in
        match drainC1LS b2 t2 pfS with
        | DC1LFail rC pfC _ => mkDRes rC pfC true
        | DC1LMk bC tailC pfC _ =>
          let retC1 (_ : unit) : DRes :=
            mkDRes (Ic1 :: Iz bC :: flushLS tailC 0) pfC true in
          match ps with
          | [] => retC1 tt
          | PE u2 v2 ds2 mr2 :: ps2 =>
            match pfC with
            | mkPref (PE uC vC dsC _ :: _) _ =>
              let d2 := N.double dsC in
              let u2d := u2 - d2 in
              let v2d := v2 + d2 in
              let mr2d := mr2 - dsC in
              let ds2d := ds2 + dsC in
              if uC <=? 1 then
                if 1 <=? v2d then
                  let nextTail := pushDigitLS Tag0 bC tailC in
                  ih ps2 u2d (v2d - 1) ds2d mr2d mr2d uC (vC + 1) nextTail true
                else retC1 tt
              else if (uC <=? 3) && (1 <=? mr2d) then
                let mr2' := mr2d - 1 in
                let nextTail := pushDigitLS Tag1 bC tailC in
                ih ps2 (u2d - 2) (v2d + 1) (ds2d + 1) mr2' mr2' (uC - 2) (vC + 2) nextTail true
              else if (uC <=? 5) && (2 <=? mr2d) && (2 <=? bC) then
                match carry1LS tailC with
                | C1LOk nt3 tailC' =>
                  let bC1 := match nt3 with TagC => bC + 2 | Tag0 => bC - 1 | _ => bC end in
                  let mr2' := mr2d - 2 in
                  let nextTail := pushDigitLS Tag2 bC1 tailC' in
                  ih ps2 (u2d - 4) (v2d + 3) (ds2d + 2) mr2' mr2' (uC - 4) (vC + 4) nextTail true
                | C1LNone tailC0 =>
                  mkDRes (Ic1 :: Iz bC :: flushLS tailC0 0) pfC true
                end
              else retC1 tt
            | _ => retC1 tt
            end
          end
        end
      end
    else if a1 =? 1 then
      match ps with
      | [] => drainPF_finish ps 1 b1 tail1 u1 v1 ds1 mr1 rem1 did1
      | PE u2 v2 ds2 mr2 :: ps2 =>
        match carry1LS tail1 with
        | C1LNone t0 => drainPF_finish ps 1 b1 t0 u1 v1 ds1 mr1 rem1 did1
        | C1LOk nt2 t2 =>
          let sh := ds1 + 1 in
          let sh2 := N.double sh in
          let b2 := match nt2 with TagC => b1 + 4 | Tag0 => b1 + 1 | _ => b1 + 2 end in
          let mr2' := mr2 - sh in
          let nextTail := pushDigitLS TagC b2 t2 in
          ih ps2 (u2 - sh2) (v2 + sh2 - 1) (ds2 + sh) mr2' mr2' (u1 - 2) (v1 + 3) nextTail true
        end
      end
    else drainPF_finish ps a1 b1 tail1 u1 v1 ds1 mr1 rem1 did1
  else drainPF_finish ps a1 b1 tail1 u1 v1 ds1 mr1 rem1 did1.

Lemma drainPFGoLS_f_step_eq
    (ih : list PrefEntry -> N -> N -> N -> N -> N -> N -> N -> LStack -> bool -> DRes)
    (ps : list PrefEntry) (u v ds mr rem a b0 : N) (tail : LStack) (did : bool) :
  drainPFGoLS_f_step ih ps u v ds mr rem a b0 tail did =
  if (2 <=? a) && (3 <=? b0) && (1 <=? rem) then
    let km := N.min rem (N.div2 a) in
    let run_base (r : list Item) : DRes :=
      match carryN_try_f 100%nat r km with
      | CTOk pd nd t' =>
        let k2 := N.double km in
        drainPF_phase2 ih ps (a - k2) (b0 + k2 + pd - nd) (LSBase t') (u - k2) (v + k2) (ds + km) (mr - km) (rem - km) true
      | CTFail =>
        match peekTag r with
        | Some nt =>
          let k := carryN_cap r km in
          if 1 <=? k then
            let t' := carryN r k in
            let k2 := N.double k in
            drainPF_phase2 ih ps (a - k2) (b0 + k2 + posDw nt k - negDw nt k) (LSBase t') (u - k2) (v + k2) (ds + k) (mr - k) (rem - k) true
          else drainPF_phase2 ih ps a b0 (LSBase r) u v ds mr rem did
        | None => drainPF_phase2 ih ps a b0 (LSBase r) u v ds mr rem did
        end
      end in
    match tail with
    | LSNode tO bO kP tC capR rest =>
      if km <=? capR then
        let k2 := N.double km in
        let '(tN, pd, nd) := tagPosNeg tC km in
        drainPF_phase2 ih ps (a - k2) (b0 + k2 + pd - nd)
               (LSNode tO bO (kP + km) tN (capR - km) rest)
               (u - k2) (v + k2) (ds + km) (mr - km) (rem - km) true
      else run_base (flushLS tail 0)
    | LSBase r => run_base r
    end
  else drainPF_phase2 ih ps a b0 tail u v ds mr rem did.
Proof. reflexivity. Qed.

Lemma drainPF_phase2_sound
    (ih : list PrefEntry -> N -> N -> N -> N -> N -> N -> N -> LStack -> bool -> DRes)
    (IH : forall ps u v ds mr rem a b0 tail did,
      ValidPref (mkPref (PE u v ds mr :: ps) rem) -> LStackWF tail ->
      match ih ps u v ds mr rem a b0 tail did with
      | mkDRes r' pf' _ =>
        ValidPref pf' /\
        (encodeMode M4 ([Ia1] ++ expandPrefAux 0 (PE u v ds mr :: ps))
           (Ic0 :: Iz a :: Ic0 :: Iz b0 :: evalLS tail 0) -[ tm ]->*
         encodeMode M4 ([Ia1] ++ expandPrefAux 0 (pf_entries pf')) r')
      end)
    (ps : list PrefEntry) (a1 b1 : N) (tail1 : LStack) (u1 v1 ds1 mr1 rem1 : N) (did1 : bool)
    (hvp1 : ValidPref (mkPref (PE u1 v1 ds1 mr1 :: ps) rem1)) (hwf1 : LStackWF tail1) :
  match drainPF_phase2 ih ps a1 b1 tail1 u1 v1 ds1 mr1 rem1 did1 with
  | mkDRes r' pf' _ =>
    ValidPref pf' /\
    (encodeMode M4 ([Ia1] ++ expandPrefAux 0 (PE u1 v1 ds1 mr1 :: ps))
       (Ic0 :: Iz a1 :: Ic0 :: Iz b1 :: evalLS tail1 0) -[ tm ]->*
     encodeMode M4 ([Ia1] ++ expandPrefAux 0 (pf_entries pf')) r')
  end.
Proof.
  assert (Hfin : forall a2 b2 tail2, LStackWF tail2 -> evalLS tail2 0 = evalLS tail1 0 -> a2 = a1 -> b2 = b1 ->
    match drainPF_finish ps a2 b2 tail2 u1 v1 ds1 mr1 rem1 did1 with
    | mkDRes r' pf' _ =>
      ValidPref pf' /\
      (encodeMode M4 ([Ia1] ++ expandPrefAux 0 (PE u1 v1 ds1 mr1 :: ps))
         (Ic0 :: Iz a1 :: Ic0 :: Iz b1 :: evalLS tail1 0) -[ tm ]->*
       encodeMode M4 ([Ia1] ++ expandPrefAux 0 (pf_entries pf')) r')
    end).
  { intros a2 b2 tail2 Hwf2 Hev2 -> ->.
    unfold drainPF_finish. rewrite (flushLS_eq_evalLS tail2 0 Hwf2 ltac:(lia)), Hev2.
    split; [exact hvp1 | apply evstep_refl]. }
  unfold drainPF_phase2.
  destruct (N.leb_spec 3 b1) as [Hb1 | _]; [| cbn [andb]; exact (Hfin _ _ _ hwf1 eq_refl eq_refl eq_refl)].
  destruct (N.leb_spec 1 rem1) as [Hrem1 | _]; [| cbn [andb]; exact (Hfin _ _ _ hwf1 eq_refl eq_refl eq_refl)].
  cbn [andb].
  destruct (N.eqb_spec a1 0) as [-> | Ha0].
  - pose proof (carry1LS_wf tail1 hwf1) as Hc1.
    destruct (carry1LS tail1) as [nt2 t2 | t0].
    + destruct Hc1 as [Hwf2 Hrel2].
      pose proof (validPref_head_bounds hvp1 eq_refl) as [Hrm1 _]. cbn [pf_rem] in Hrm1.
      pose proof (proj1 (validPref_shift hvp1 (or_intror Hrem1))) as HvpS.
      pose proof (popA0_sound (b0 := b1) hvp1 eq_refl Hrem1 Hrel2) as Hpop0.
      rewrite carry1_adj2_eq in Hpop0.
      set (b2 := match nt2 with TagC => b1 + 4 | Tag0 => b1 + 1 | _ => b1 + 2 end) in *.
      set (pfS := mkPref (PE (u1 - 2) (v1 + 2) (ds1 + 1) (mr1 - 1) :: ps) (rem1 - 1)) in *.
      assert (HpfS_eq : shiftPref (mkPref (PE u1 v1 ds1 mr1 :: ps) rem1) = pfS)
        by (unfold shiftPref, pfS; f_equal; lia).
      rewrite HpfS_eq in HvpS, Hpop0.
      pose proof (drainC1LS_sound b2 t2 pfS Hwf2 HvpS) as Hdc.
      destruct (drainC1LS b2 t2 pfS) as [bC tailC pfC didC | rC pfC didC].
      * destruct Hdc as [HwfC [HvpC [HtailE HstC]]].
        assert (Hst_toC : encodeMode M4 ([Ia1] ++ expandPrefAux 0 (PE u1 v1 ds1 mr1 :: ps)) (Ic0 :: Iz 0 :: Ic0 :: Iz b1 :: evalLS tail1 0) -[ tm ]->*
                          encodeMode M4 ([Ia1] ++ expandPrefAux 0 (pf_entries pfC)) (Ic1 :: Iz bC :: evalLS tailC 0))
          by (eapply evstep_trans; [exact Hpop0 | exact HstC]).
        assert (HretC1 : ValidPref pfC /\
          (encodeMode M4 ([Ia1] ++ expandPrefAux 0 (PE u1 v1 ds1 mr1 :: ps)) (Ic0 :: Iz 0 :: Ic0 :: Iz b1 :: evalLS tail1 0) -[ tm ]->*
           encodeMode M4 ([Ia1] ++ expandPrefAux 0 (pf_entries pfC)) (Ic1 :: Iz bC :: flushLS tailC 0))).
        { rewrite (flushLS_eq_evalLS tailC 0 HwfC ltac:(lia)). split; [exact HvpC | exact Hst_toC]. }
        destruct ps as [| [u2 v2 ds2 mr2] ps2]; [exact HretC1 |].
        pose proof (HtailE _ _ eq_refl) as [[uC vC dsC mrC] HeC].
        destruct pfC as [esC remC]. cbn [pf_entries] in HeC, Hst_toC, HretC1. subst esC.
        destruct (N.leb_spec uC 1) as [Hu1 | Hu1gt].
        -- destruct (N.leb_spec 1 (v2 + N.double dsC)) as [Hv2 | _]; [| exact HretC1].
           pose proof (c1_pop01_sound (Iz bC :: evalLS tailC 0) HvpC eq_refl ltac:(rewrite N.double_spec in Hv2; lia)) as [HvpOut Hpop01].
           cbv zeta in HvpOut, Hpop01.
           pose proof (pushDigitLS_wf Tag0 bC tailC HwfC) as [HwfN HevN].
           assert (HpfOut : decV1Pref (popPrefHead dsC (PE u2 v2 ds2 mr2 :: ps2)) =
             mkPref (PE (u2 - N.double dsC) (v2 + N.double dsC - 1) (ds2 + dsC) (mr2 - dsC) :: ps2) (mr2 - dsC))
             by (cbn [decV1Pref popPrefHead]; repeat (first [reflexivity | lia | f_equal])).
           rewrite HpfOut in HvpOut, Hpop01.
           pose proof (IH ps2 (u2 - N.double dsC) (v2 + N.double dsC - 1) (ds2 + dsC) (mr2 - dsC) (mr2 - dsC) uC (vC + 1)
             (pushDigitLS Tag0 bC tailC) true HvpOut HwfN) as Hih.
           destruct (ih ps2 (u2 - N.double dsC) (v2 + N.double dsC - 1) (ds2 + dsC) (mr2 - dsC) (mr2 - dsC)
             uC (vC + 1) (pushDigitLS Tag0 bC tailC) true) as [r' pf' did'].
           destruct Hih as [Hvp' HstN]. rewrite HevN in HstN.
           split; [exact Hvp' | eapply evstep_trans; [exact Hst_toC | eapply evstep_trans; [exact Hpop01 | exact HstN]]].
        -- destruct (N.leb_spec uC 3) as [Hu3 | Hu3gt];
           [destruct (N.leb_spec 1 (mr2 - dsC)) as [Hmr1 | Hmr1lt] |]; cbn [andb].
           ++ pose proof (c1_pop23_sound (Iz bC :: evalLS tailC 0) HvpC eq_refl ltac:(lia) Hmr1) as [HvpOut Hpop23].
              cbv zeta in HvpOut, Hpop23.
              pose proof (pushDigitLS_wf Tag1 bC tailC HwfC) as [HwfN HevN].
              assert (HpfOut : decV1Pref (shiftPref (popPrefHead dsC (PE u2 v2 ds2 mr2 :: ps2))) =
                mkPref (PE (u2 - N.double dsC - 2) (v2 + N.double dsC + 1) (ds2 + dsC + 1) (mr2 - dsC - 1) :: ps2) (mr2 - dsC - 1))
                by (cbn [decV1Pref shiftPref popPrefHead]; repeat (first [reflexivity | lia | f_equal])).
              rewrite HpfOut in HvpOut, Hpop23.
              pose proof (IH ps2 (u2 - N.double dsC - 2) (v2 + N.double dsC + 1) (ds2 + dsC + 1) (mr2 - dsC - 1) (mr2 - dsC - 1)
                (uC - 2) (vC + 2) (pushDigitLS Tag1 bC tailC) true HvpOut HwfN) as Hih.
              destruct (ih ps2 (u2 - N.double dsC - 2) (v2 + N.double dsC + 1) (ds2 + dsC + 1) (mr2 - dsC - 1) (mr2 - dsC - 1)
                (uC - 2) (vC + 2) (pushDigitLS Tag1 bC tailC) true) as [r' pf' did'].
              destruct Hih as [Hvp' HstN]. rewrite HevN in HstN.
              split; [exact Hvp' | eapply evstep_trans; [exact Hst_toC | eapply evstep_trans; [exact Hpop23 | exact HstN]]].
           ++ assert (Hmr2f : (2 <=? mr2 - dsC) = false) by (apply N.leb_gt; lia).
              rewrite Hmr2f, andb_false_r. cbn [andb]. exact HretC1.
           ++ destruct (N.leb_spec uC 5) as [Hu5 | _]; [| cbn [andb]; exact HretC1].
              destruct (N.leb_spec 2 (mr2 - dsC)) as [Hmr2 | _]; [| cbn [andb]; exact HretC1].
              destruct (N.leb_spec 2 bC) as [Hbc2 | _]; [| cbn [andb]; exact HretC1].
              cbn [andb].
              pose proof (carry1LS_wf tailC HwfC) as Hc3.
              destruct (carry1LS tailC) as [nt3 tailC' | tailC0].
              ** destruct Hc3 as [HwfC' Hrel3].
                 pose proof (c1_pop45_sound HvpC eq_refl ltac:(lia) Hmr2 Hbc2 Hrel3) as [HvpOut Hpop45].
                 cbv zeta in HvpOut, Hpop45.
                 rewrite carry1_adj_eq in Hpop45.
                 set (bC1 := match nt3 with TagC => bC + 2 | Tag0 => bC - 1 | _ => bC end) in *.
                 pose proof (pushDigitLS_wf Tag2 bC1 tailC' HwfC') as [HwfN HevN].
                 assert (HpfOut : decV1Pref (shiftPrefK 2 (popPrefHead dsC (PE u2 v2 ds2 mr2 :: ps2))) =
                   mkPref (PE (u2 - N.double dsC - 4) (v2 + N.double dsC + 3) (ds2 + dsC + 2) (mr2 - dsC - 2) :: ps2) (mr2 - dsC - 2))
                   by (cbn [decV1Pref shiftPrefK popPrefHead N.eqb]; repeat (first [reflexivity | lia | f_equal])).
                 rewrite HpfOut in HvpOut, Hpop45.
                 pose proof (IH ps2 (u2 - N.double dsC - 4) (v2 + N.double dsC + 3) (ds2 + dsC + 2) (mr2 - dsC - 2) (mr2 - dsC - 2)
                   (uC - 4) (vC + 4) (pushDigitLS Tag2 bC1 tailC') true HvpOut HwfN) as Hih.
                 destruct (ih ps2 (u2 - N.double dsC - 4) (v2 + N.double dsC + 3) (ds2 + dsC + 2) (mr2 - dsC - 2) (mr2 - dsC - 2)
                   (uC - 4) (vC + 4) (pushDigitLS Tag2 bC1 tailC') true) as [r' pf' did'].
                 destruct Hih as [Hvp' HstN]. rewrite HevN in HstN.
                 split; [exact Hvp' | eapply evstep_trans; [exact Hst_toC | eapply evstep_trans; [exact Hpop45 | exact HstN]]].
              ** destruct Hc3 as [Hwf0 Hev0]. rewrite (flushLS_eq_evalLS tailC0 0 Hwf0 ltac:(lia)), Hev0.
                 split; [exact HvpC | exact Hst_toC].
      * destruct Hdc as [HvpC HstC].
        split; [exact HvpC | eapply evstep_trans; [exact Hpop0 | exact HstC]].
    + destruct Hc1 as [Hwf0 Hev0].
      exact (Hfin 0 b1 t0 Hwf0 Hev0 eq_refl eq_refl).
  - destruct (N.eqb_spec a1 1) as [-> | Ha1]; [| exact (Hfin _ _ _ hwf1 eq_refl eq_refl eq_refl)].
    destruct ps as [| [u2 v2 ds2 mr2] ps2]; [exact (Hfin _ _ _ hwf1 eq_refl eq_refl eq_refl) |].
    pose proof (carry1LS_wf tail1 hwf1) as Hc1.
    destruct (carry1LS tail1) as [nt2 t2 | t0].
    + destruct Hc1 as [Hwf2 Hrel2].
      pose proof (popA1_sound (b0 := b1) hvp1 eq_refl Hrem1 Hrel2) as [HvpOut Hpop1].
      cbv zeta in HvpOut, Hpop1.
      rewrite carry1_adj2_eq in Hpop1.
      set (b2 := match nt2 with TagC => b1 + 4 | Tag0 => b1 + 1 | _ => b1 + 2 end) in *.
      pose proof (pushDigitLS_wf TagC b2 t2 Hwf2) as [HwfN HevN].
      assert (HpfOut : decV1Pref (shiftPref (popPrefHead ds1 (PE u2 v2 ds2 mr2 :: ps2))) =
        mkPref (PE (u2 - N.double (ds1 + 1)) (v2 + N.double (ds1 + 1) - 1) (ds2 + (ds1 + 1)) (mr2 - (ds1 + 1)) :: ps2) (mr2 - (ds1 + 1)))
        by (cbn [decV1Pref shiftPref popPrefHead]; rewrite !N.double_spec; repeat (first [reflexivity | lia | f_equal])).
      rewrite HpfOut in HvpOut, Hpop1.
      pose proof (IH ps2 (u2 - N.double (ds1 + 1)) (v2 + N.double (ds1 + 1) - 1) (ds2 + (ds1 + 1)) (mr2 - (ds1 + 1)) (mr2 - (ds1 + 1))
        (u1 - 2) (v1 + 3) (pushDigitLS TagC b2 t2) true HvpOut HwfN) as Hih.
      destruct (ih ps2 (u2 - N.double (ds1 + 1)) (v2 + N.double (ds1 + 1) - 1) (ds2 + (ds1 + 1)) (mr2 - (ds1 + 1)) (mr2 - (ds1 + 1))
        (u1 - 2) (v1 + 3) (pushDigitLS TagC b2 t2) true) as [r' pf' did'].
      destruct Hih as [Hvp' HstN]. rewrite HevN in HstN.
      split; [exact Hvp' | eapply evstep_trans; [exact Hpop1 | exact HstN]].
    + destruct Hc1 as [Hwf0 Hev0].
      exact (Hfin 1 b1 t0 Hwf0 Hev0 eq_refl eq_refl).
Qed.

Lemma drainPFGoLS_f_sound : forall (fuel : nat) (ps : list PrefEntry)
    (u v ds mr rem a b0 : N) (tail : LStack) (did : bool),
  ValidPref (mkPref (PE u v ds mr :: ps) rem) ->
  LStackWF tail ->
  match drainPFGoLS_f fuel ps u v ds mr rem a b0 tail did with
  | mkDRes r' pf' _ =>
    ValidPref pf' /\
    (encodeMode M4 ([Ia1] ++ expandPrefAux 0 (PE u v ds mr :: ps))
       (Ic0 :: Iz a :: Ic0 :: Iz b0 :: evalLS tail 0) -[ tm ]->*
     encodeMode M4 ([Ia1] ++ expandPrefAux 0 (pf_entries pf')) r')
  end.
Proof.
  induction fuel as [| fuel IH]; intros ps u v ds mr rem a b0 tail did hvp hwf.
  - cbn [drainPFGoLS_f]. rewrite (flushLS_eq_evalLS tail 0 hwf ltac:(lia)).
    split; [exact hvp | apply evstep_refl].
  - cbn [drainPFGoLS_f]. rewrite drainPFGoLS_f_step_eq.
    assert (Hphase2 : forall a1 b1 tail1 u1 v1 ds1 mr1 rem1 did1,
      ValidPref (mkPref (PE u1 v1 ds1 mr1 :: ps) rem1) -> LStackWF tail1 ->
      (encodeMode M4 ([Ia1] ++ expandPrefAux 0 (PE u v ds mr :: ps)) (Ic0 :: Iz a :: Ic0 :: Iz b0 :: evalLS tail 0) -[ tm ]->*
       encodeMode M4 ([Ia1] ++ expandPrefAux 0 (PE u1 v1 ds1 mr1 :: ps)) (Ic0 :: Iz a1 :: Ic0 :: Iz b1 :: evalLS tail1 0)) ->
      match drainPF_phase2 (drainPFGoLS_f fuel) ps a1 b1 tail1 u1 v1 ds1 mr1 rem1 did1 with
      | mkDRes r' pf' _ =>
        ValidPref pf' /\
        (encodeMode M4 ([Ia1] ++ expandPrefAux 0 (PE u v ds mr :: ps)) (Ic0 :: Iz a :: Ic0 :: Iz b0 :: evalLS tail 0) -[ tm ]->*
         encodeMode M4 ([Ia1] ++ expandPrefAux 0 (pf_entries pf')) r')
      end).
    { intros a1 b1 tail1 u1 v1 ds1 mr1 rem1 did1 hvp1 hwf1 hst1.
      pose proof (drainPF_phase2_sound (drainPFGoLS_f fuel) IH ps a1 b1 tail1 u1 v1 ds1 mr1 rem1 did1 hvp1 hwf1) as Hp.
      destruct (drainPF_phase2 (drainPFGoLS_f fuel) ps a1 b1 tail1 u1 v1 ds1 mr1 rem1 did1) as [r' pf' did'].
      destruct Hp as [Hvp' Hst']. split; [exact Hvp' | eapply evstep_trans; [exact hst1 | exact Hst']]. }
    destruct (N.leb_spec 2 a) as [Ha2 | _]; [| cbn [andb]; exact (Hphase2 a b0 tail u v ds mr rem did hvp hwf (evstep_refl tm _))].
    destruct (N.leb_spec 3 b0) as [Hb3 | _]; [| cbn [andb]; exact (Hphase2 a b0 tail u v ds mr rem did hvp hwf (evstep_refl tm _))].
    destruct (N.leb_spec 1 rem) as [Hrm1 | _]; [| cbn [andb]; exact (Hphase2 a b0 tail u v ds mr rem did hvp hwf (evstep_refl tm _))].
    cbn [andb]. rewrite N.div2_div. set (km := N.min rem (a / 2)).
    assert (Hkm_pos : 1 <= km) by (subst km; pose proof (N.Div0.div_le_mono 2 a 2 Ha2); replace (2 / 2) with 1 in H by reflexivity; lia).
    assert (Hkm_rem : km <= rem) by (subst km; lia).
    assert (Hkm_a : 2 * km <= a) by (subst km; pose proof (N.Div0.mul_div_le a 2); lia).
    assert (Hrun_base : forall r, r = evalLS tail 0 ->
      match (match carryN_try_f 100%nat r km with
             | CTOk pd nd t' =>
               let k2 := N.double km in
               drainPF_phase2 (drainPFGoLS_f fuel) ps (a - k2) (b0 + k2 + pd - nd) (LSBase t') (u - k2) (v + k2) (ds + km) (mr - km) (rem - km) true
             | CTFail =>
               match peekTag r with
               | Some nt =>
                 let k := carryN_cap r km in
                 if 1 <=? k then
                   let t' := carryN r k in
                   let k2 := N.double k in
                   drainPF_phase2 (drainPFGoLS_f fuel) ps (a - k2) (b0 + k2 + posDw nt k - negDw nt k) (LSBase t') (u - k2) (v + k2) (ds + k) (mr - k) (rem - k) true
                 else drainPF_phase2 (drainPFGoLS_f fuel) ps a b0 (LSBase r) u v ds mr rem did
               | None => drainPF_phase2 (drainPFGoLS_f fuel) ps a b0 (LSBase r) u v ds mr rem did
               end
             end) with
      | mkDRes r' pf' _ =>
        ValidPref pf' /\
        (encodeMode M4 ([Ia1] ++ expandPrefAux 0 (PE u v ds mr :: ps)) (Ic0 :: Iz a :: Ic0 :: Iz b0 :: evalLS tail 0) -[ tm ]->*
         encodeMode M4 ([Ia1] ++ expandPrefAux 0 (pf_entries pf')) r')
      end).
    { intros r ->.
      set (r := evalLS tail 0) in *.
      destruct (carryN_try_f 100%nat r km) as [pd nd t' |] eqn:Htr.
      - pose proof (carryN_try_f_sound 100%nat r km pd nd t' Hkm_pos Htr) as [nt [Hnt [Hok [Hpd [Hnd Ht']]]]].
        pose proof (shiftPrefK_valid km hvp (or_intror Hkm_rem)) as [HvpK [HremK [_ HentK]]].
        pose proof (HentK u v ds mr ps eq_refl) as Hent.
        assert (Hchain : forall j, j < km -> Carry1Ext (tagAfter nt j) (carryN_f 100%nat r j) (carryN_f 100%nat r (j + 1))).
        { intros j hj. apply (carryN_f_step_sound 100%nat r nt j Hnt (carryOk_f_mono_k 100%nat r (j + 1) km ltac:(lia) Hok)). }
        pose proof (pa_of_chain km (a := a) (b0 := b0) hvp eq_refl Hkm_rem Hkm_a Hb3 Hchain) as Hpa.
        rewrite carryN_f_zero in Hpa.
        assert (HpfK : shiftPrefK km (mkPref (PE u v ds mr :: ps) rem) =
          mkPref (PE (u - 2 * km) (v + 2 * km) (ds + km) (mr - km) :: ps) (rem - km)).
        { destruct (shiftPrefK km (mkPref (PE u v ds mr :: ps) rem)) as [esK remK].
          cbn [pf_entries pf_rem] in Hent, HremK. subst esK remK. reflexivity. }
        rewrite HpfK in HvpK, Hpa.
        rewrite N.double_spec, Hpd, Hnd.
        apply (Hphase2 _ _ (LSBase t') _ _ _ _ _ true HvpK I).
        cbn [evalLS]. unfold carryN. rewrite carryN_f_zero, Ht'. exact Hpa.
      - destruct (peekTag r) as [nt |] eqn:Hpt.
        + cbv zeta. set (k := carryN_cap r km).
          destruct (N.leb_spec 1 k) as [Hk1 | _].
          * pose proof (carryN_cap_sound r km) as [Hcap_le Hcap_ok].
            fold k in Hcap_le, Hcap_ok.
            pose proof (shiftPrefK_valid k hvp ltac:(right; cbn [pf_rem]; lia)) as [HvpK [HremK [_ HentK]]].
            pose proof (HentK u v ds mr ps eq_refl) as Hent.
            assert (Hchain : forall j, j < k -> Carry1Ext (tagAfter nt j) (carryN r j) (carryN r (j + 1))).
            { intros j hj. apply (carryN_f_step_sound 128%nat r nt j Hpt (carryOk_f_mono_k 128%nat r (j + 1) k ltac:(lia) Hcap_ok)). }
            pose proof (pa_of_chain k (a := a) (b0 := b0) hvp eq_refl ltac:(cbn [pf_rem]; lia) ltac:(lia) Hb3 Hchain) as Hpa.
            unfold carryN in Hpa at 1. rewrite carryN_f_zero in Hpa.
            assert (HpfK : shiftPrefK k (mkPref (PE u v ds mr :: ps) rem) =
              mkPref (PE (u - 2 * k) (v + 2 * k) (ds + k) (mr - k) :: ps) (rem - k)).
            { destruct (shiftPrefK k (mkPref (PE u v ds mr :: ps) rem)) as [esK remK].
              cbn [pf_entries pf_rem] in Hent, HremK. subst esK remK. reflexivity. }
            rewrite HpfK in HvpK, Hpa. cbv zeta. rewrite ?N.double_spec.
            apply (Hphase2 _ _ (LSBase (carryN r k)) _ _ _ _ _ true HvpK I).
            cbn [evalLS]. unfold carryN at 1. rewrite carryN_f_zero. exact Hpa.
          * apply (Hphase2 a b0 (LSBase r) u v ds mr rem did hvp I).
            cbn [evalLS]. unfold carryN. rewrite carryN_f_zero. apply evstep_refl.
        + apply (Hphase2 a b0 (LSBase r) u v ds mr rem did hvp I).
          cbn [evalLS]. unfold carryN. rewrite carryN_f_zero. apply evstep_refl. }
    destruct tail as [r | tO bO kP tC capR rest].
    + apply Hrun_base. cbn [evalLS]. unfold carryN. rewrite carryN_f_zero. reflexivity.
    + destruct (N.leb_spec km capR) as [Hcap | _].
      * cbv zeta. rewrite ?N.double_spec, tagPosNeg_eq.
        assert (Hchain : forall j, j < km ->
          Carry1Ext (tagAfter tC j) (evalLS (LSNode tO bO kP tC capR rest) j) (evalLS (LSNode tO bO kP tC capR rest) (j + 1))).
        { intros j hj. pose proof (evalLS_step (LSNode tO bO kP tC capR rest) j hwf ltac:(cbn [lstackCap]; lia)) as [nt [Hnt Hr]].
          inversion Hnt; subst nt. exact Hr. }
        pose proof (node_advance_wf hwf Hcap) as [Hwf' Hev'].
        pose proof (shiftPrefK_valid km hvp (or_intror Hkm_rem)) as [HvpK [HremK [_ HentK]]].
        pose proof (HentK u v ds mr ps eq_refl) as Hent.
        pose proof (pa_of_chain km (a := a) (b0 := b0) hvp eq_refl Hkm_rem Hkm_a Hb3 Hchain) as Hpa.
        assert (HpfK : shiftPrefK km (mkPref (PE u v ds mr :: ps) rem) =
          mkPref (PE (u - 2 * km) (v + 2 * km) (ds + km) (mr - km) :: ps) (rem - km)).
        { destruct (shiftPrefK km (mkPref (PE u v ds mr :: ps) rem)) as [esK remK].
          cbn [pf_entries pf_rem] in Hent, HremK. subst esK remK. reflexivity. }
        rewrite HpfK in HvpK, Hpa.
        apply (Hphase2 _ _ (LSNode tO bO (kP + km) (tagAfter tC km) (capR - km) rest) _ _ _ _ _ true HvpK Hwf').
        rewrite Hev'. exact Hpa.
      * apply Hrun_base. apply (flushLS_eq_evalLS _ 0 hwf ltac:(lia)).
Qed.

Lemma drainPFGoOwn_sound (ps : list PrefEntry) (u v ds mr rem a b0 : N)
    (tail : list Item) (did : bool)
    (hvp : ValidPref (mkPref (PE u v ds mr :: ps) rem)) :
  match drainPFGoOwn ps u v ds mr rem a b0 tail did with
  | mkDRes r' pf' _ =>
    ValidPref pf' /\
    (encodeMode M4 ([Ia1] ++ expandPrefAux 0 (PE u v ds mr :: ps)) (Ic0 :: Iz a :: Ic0 :: Iz b0 :: tail) -[ tm ]->*
     encodeMode M4 ([Ia1] ++ expandPrefAux 0 (pf_entries pf')) r')
  end.
Proof.
  unfold drainPFGoOwn.
  pose proof (drainPFGoLS_f_sound fuel4096 ps u v ds mr rem a b0 (LSBase tail) did hvp I) as H.
  cbn [evalLS] in H. unfold carryN in H. rewrite carryN_f_zero in H. exact H.
Qed.

Lemma drainPFT20_sound (u v ds mr rem1 a2 : N) (ps : list PrefEntry) (rest : list Item)
    (hvp : ValidPref (mkPref (PE u v ds mr :: ps) (rem1 + 1))) :
  match drainPFT20 u v ds mr rem1 a2 ps rest with
  | mkDRes r' pf' _ =>
    ValidPref pf' /\
    (encodeMode M4 ([Ia1] ++ expandPrefAux 0 (PE u v ds mr :: ps))
       (Ic0 :: Iz (a2 + 2) :: Ic0 :: Iz 1 :: It2 0 :: rest) -[ tm ]->*
     encodeMode M4 ([Ia1] ++ expandPrefAux 0 (pf_entries pf')) r')
  end.
Proof.
  pose proof (proj1 (validPref_shift hvp ltac:(right; cbn [pf_rem]; lia))) as Hvp1.
  pose proof (t2_0_sound a2 rest hvp eq_refl ltac:(cbn [pf_rem]; lia)) as Ht2.
  unfold drainPFT20.
  destruct (N.leb_spec a2 1) as [Ha1 | Ha2]; [split; [exact Hvp1 | exact Ht2] |].
  set (pf1 := shiftPref (mkPref (PE u v ds mr :: ps) (rem1 + 1))) in *.
  assert (Hpf1_ent : exists u1 v1 ds1 mr1, pf_entries pf1 = PE u1 v1 ds1 mr1 :: ps)
    by (subst pf1; cbn [shiftPref pf_entries]; eauto 6).
  destruct Hpf1_ent as [u1 [v1 [ds1 [mr1 Hent1]]]].
  destruct pf1 as [es1 r1] eqn:Epf1.
  destruct (N.eqb_spec r1 0) as [-> | Hr1]; [split; [exact Hvp1 | exact Ht2] |].
  destruct (pushZPlus 0 rest) as [| x1 rtail] eqn:Er'; [split; [exact Hvp1 | exact Ht2] |].
  destruct x1; try (split; [exact Hvp1 | exact Ht2]).
  pose proof (carry1Own_sound rtail) as Hc.
  destruct (carry1Own rtail) as [nt rNew | rtail'].
  - pose proof (proj1 (validPref_shift Hvp1 ltac:(right; cbn [pf_rem]; lia))) as Hvp2.
    pose proof (c0_t0_0_sound (a2 - 2) n Hvp1 Hent1 ltac:(cbn [pf_rem]; lia) Hc) as Hc0.
    replace (a2 - 2 + 2) with a2 in Hc0 by lia.
    rewrite carry1_adj2_eq in Hc0.
    split; [exact Hvp2 | eapply evstep_trans; [exact Ht2 | exact Hc0]].
  - subst rtail'. split; [exact Hvp1 | exact Ht2].
Qed.

Lemma drainPFOwn_sound (r : list Item) (pf : Pref) (hvp : ValidPref pf) :
  match drainPFOwn r pf with
  | mkDRes r' pf' _ =>
    ValidPref pf' /\
    (encodeMode M4 ([Ia1] ++ expandPrefAux 0 (pf_entries pf)) r -[ tm ]->*
     encodeMode M4 ([Ia1] ++ expandPrefAux 0 (pf_entries pf')) r')
  end.
Proof.
  assert (Hnoop : forall r0,
    ValidPref pf /\
    (encodeMode M4 ([Ia1] ++ expandPrefAux 0 (pf_entries pf)) r0 -[ tm ]->*
     encodeMode M4 ([Ia1] ++ expandPrefAux 0 (pf_entries pf)) r0))
    by (intro r0; split; [exact hvp | apply evstep_refl]).
  unfold drainPFOwn. destruct pf as [[| [u v ds mr] ps] rem]; [apply Hnoop |].
  destruct r as [| x1 r1]; [apply Hnoop |].
  destruct x1; try apply Hnoop.
  - (* Ic0 *)
    destruct r1 as [| x2 r2]; [apply Hnoop |].
    destruct x2; try apply Hnoop.
    destruct r2 as [| x3 r3]; [apply Hnoop |].
    destruct x3; try apply Hnoop.
    destruct r3 as [| x4 tail]; [apply Hnoop |].
    destruct x4; try apply Hnoop.
    destruct (N.leb_spec n 1) as [Ha1 | Ha2]; [apply (drainPFGoOwn_sound ps u v ds mr rem n n0 tail false hvp) |].
    destruct (N.eqb_spec n0 0) as [-> | Hb0]; [apply Hnoop |].
    destruct (N.eqb_spec n0 1) as [-> | Hb1].
    + destruct (N.eqb_spec rem 0) as [-> | Hrem0]; [apply Hnoop |].
      destruct tail as [| x5 rest]; [apply Hnoop |].
      destruct x5; try apply Hnoop.
      destruct (N.eqb_spec n0 0) as [-> | _]; [| apply Hnoop].
      pose proof (drainPFT20_sound u v ds mr (rem - 1) (n - 2) ps rest ltac:(replace (rem - 1 + 1) with rem by lia; exact hvp)) as Ht.
      replace (n - 2 + 2) with n in Ht by lia. exact Ht.
    + destruct (N.eqb_spec n0 2) as [-> | Hb2].
      * destruct (N.eqb_spec rem 0) as [-> | Hrem0]; [apply Hnoop |].
        destruct tail as [| x5 r5]; [apply Hnoop |].
        destruct x5; try apply Hnoop.
        destruct r5 as [| x6 r6]; [apply Hnoop |].
        destruct x6; try apply Hnoop.
        destruct r6 as [| x7 rtail]; [apply Hnoop |].
        destruct x7; try apply Hnoop.
        destruct (N.eqb_spec n0 0) as [-> | _]; [| apply Hnoop].
        pose proof (carry1Own_sound rtail) as Hc.
        destruct (carry1Own rtail) as [nt rNew | rtail'].
        -- pose proof (proj1 (validPref_shift hvp ltac:(right; cbn [pf_rem]; lia))) as HvpS.
           pose proof (c0_t0_0_sound (n - 2) n1 hvp eq_refl ltac:(cbn [pf_rem]; lia) Hc) as Hc0.
           replace (n - 2 + 2) with n in Hc0 by lia.
           rewrite carry1_adj2_eq in Hc0.
           split; [exact HvpS | exact Hc0].
        -- subst rtail'. apply Hnoop.
      * destruct (N.eqb_spec rem 0) as [-> | Hrem0]; [apply Hnoop |].
        destruct (peekTag tail) as [nt |]; [| apply Hnoop].
        apply (drainPFGoOwn_sound ps u v ds mr rem n n0 tail false hvp).
  - (* Ic1 *)
    destruct ps as [| [u2 v2 ds2 mr2] ps2].
    + pose proof (drainC1Own_sound (Ic1 :: r1) (mkPref [PE u v ds mr] rem) hvp) as Hd.
      destruct (drainC1Own (Ic1 :: r1) (mkPref [PE u v ds mr] rem)) as [r' pf' did'].
      exact (conj (proj1 Hd) (proj2 (proj2 Hd))).
    + assert (Hdc : forall r0,
        match drainC1Own r0 (mkPref (PE u v ds mr :: PE u2 v2 ds2 mr2 :: ps2) rem) with
        | mkDRes r' pf' _ =>
          ValidPref pf' /\
          (encodeMode M4 ([Ia1] ++ expandPrefAux 0 (PE u v ds mr :: PE u2 v2 ds2 mr2 :: ps2)) r0 -[ tm ]->*
           encodeMode M4 ([Ia1] ++ expandPrefAux 0 (pf_entries pf')) r')
        end).
      { intro r0. pose proof (drainC1Own_sound r0 (mkPref (PE u v ds mr :: PE u2 v2 ds2 mr2 :: ps2) rem) hvp) as Hd.
        destruct (drainC1Own r0 _); exact (conj (proj1 Hd) (proj2 (proj2 Hd))). }
      destruct r1 as [| x2 tail]; [apply Hdc |].
      destruct x2; try apply Hdc.
      pose proof (drainC1Own_sound (Ic1 :: Iz n :: tail) (mkPref (PE u v ds mr :: PE u2 v2 ds2 mr2 :: ps2) rem) hvp) as Hd.
      destruct (drainC1Own (Ic1 :: Iz n :: tail) (mkPref (PE u v ds mr :: PE u2 v2 ds2 mr2 :: ps2) rem)) as [rC pfC c1did].
      destruct Hd as [HvpC [HtailE HstC]].
      destruct rC as [| y1 rC1]; [split; [exact HvpC | exact HstC] |].
      destruct y1; try (split; [exact HvpC | exact HstC]).
      destruct rC1 as [| y2 tailC]; [split; [exact HvpC | exact HstC] |].
      destruct y2; try (split; [exact HvpC | exact HstC]).
      pose proof (HtailE _ _ eq_refl) as [[uC vC dsC mrC] HeC].
      destruct pfC as [esC remC]. cbn [pf_entries] in HeC, HstC. subst esC.
      destruct (N.leb_spec uC 1) as [Hu1 | Hu1gt].
      * destruct (N.leb_spec 1 (v2 + N.double dsC)) as [Hv2 | _]; [| split; [exact HvpC | exact HstC]].
        pose proof (c1_pop01_sound (Iz n0 :: tailC) HvpC eq_refl ltac:(rewrite N.double_spec in Hv2; lia)) as [HvpOut Hpop01].
        cbv zeta in HvpOut, Hpop01.
        assert (HpfOut : decV1Pref (popPrefHead dsC (PE u2 v2 ds2 mr2 :: ps2)) =
          mkPref (PE (u2 - N.double dsC) (v2 + N.double dsC - 1) (ds2 + dsC) (mr2 - dsC) :: ps2) (mr2 - dsC))
          by (cbn [decV1Pref popPrefHead]; repeat (first [reflexivity | lia | f_equal])).
        rewrite HpfOut in HvpOut, Hpop01.
        pose proof (drainPFGoOwn_sound ps2 (u2 - N.double dsC) (v2 + N.double dsC - 1) (ds2 + dsC) (mr2 - dsC) (mr2 - dsC)
          uC (vC + 1) (Ic1 :: Iz n0 :: tailC) true HvpOut) as Hgo.
        destruct (drainPFGoOwn ps2 (u2 - N.double dsC) (v2 + N.double dsC - 1) (ds2 + dsC) (mr2 - dsC) (mr2 - dsC)
          uC (vC + 1) (Ic1 :: Iz n0 :: tailC) true) as [r' pf' did'].
        destruct Hgo as [Hvp' HstN].
        split; [exact Hvp' | eapply evstep_trans; [exact HstC | eapply evstep_trans; [exact Hpop01 | exact HstN]]].
      * destruct (N.leb_spec uC 3) as [Hu3 | Hu3gt];
        [destruct (N.leb_spec 1 (mr2 - dsC)) as [Hmr1 | Hmr1lt] |]; cbn [andb].
        -- pose proof (c1_pop23_sound (Iz n0 :: tailC) HvpC eq_refl ltac:(lia) Hmr1) as [HvpOut Hpop23].
           cbv zeta in HvpOut, Hpop23.
           assert (HpfOut : decV1Pref (shiftPref (popPrefHead dsC (PE u2 v2 ds2 mr2 :: ps2))) =
             mkPref (PE (u2 - N.double dsC - 2) (v2 + N.double dsC + 1) (ds2 + dsC + 1) (mr2 - dsC - 1) :: ps2) (mr2 - dsC - 1))
             by (cbn [decV1Pref shiftPref popPrefHead]; repeat (first [reflexivity | lia | f_equal])).
           rewrite HpfOut in HvpOut, Hpop23.
           pose proof (drainPFGoOwn_sound ps2 (u2 - N.double dsC - 2) (v2 + N.double dsC + 1) (ds2 + dsC + 1) (mr2 - dsC - 1) (mr2 - dsC - 1)
             (uC - 2) (vC + 2) (Ic0 :: It0 1 :: Iz n0 :: tailC) true HvpOut) as Hgo.
           destruct (drainPFGoOwn ps2 (u2 - N.double dsC - 2) (v2 + N.double dsC + 1) (ds2 + dsC + 1) (mr2 - dsC - 1) (mr2 - dsC - 1)
             (uC - 2) (vC + 2) (Ic0 :: It0 1 :: Iz n0 :: tailC) true) as [r' pf' did'].
           destruct Hgo as [Hvp' HstN].
           split; [exact Hvp' | eapply evstep_trans; [exact HstC | eapply evstep_trans; [exact Hpop23 | exact HstN]]].
        -- assert (Hmr2f : (2 <=? mr2 - dsC) = false) by (apply N.leb_gt; lia).
           rewrite Hmr2f, andb_false_r. cbn [andb]. split; [exact HvpC | exact HstC].
        -- destruct (N.leb_spec uC 5) as [Hu5 | _]; [| cbn [andb]; split; [exact HvpC | exact HstC]].
           destruct (N.leb_spec 2 (mr2 - dsC)) as [Hmr2 | _]; [| cbn [andb]; split; [exact HvpC | exact HstC]].
           destruct (N.leb_spec 2 n0) as [Hbc2 | _]; [| cbn [andb]; split; [exact HvpC | exact HstC]].
           cbn [andb].
           pose proof (carry1Own_sound tailC) as Hc3.
           destruct (carry1Own tailC) as [nt3 tailC' | tailC0].
           ++ pose proof (c1_pop45_sound HvpC eq_refl ltac:(lia) Hmr2 Hbc2 Hc3) as [HvpOut Hpop45].
              cbv zeta in HvpOut, Hpop45. rewrite carry1_adj_eq in Hpop45.
              set (bC1 := match nt3 with TagC => n0 + 2 | Tag0 => n0 - 1 | _ => n0 end) in *.
              assert (HpfOut : decV1Pref (shiftPrefK 2 (popPrefHead dsC (PE u2 v2 ds2 mr2 :: ps2))) =
                mkPref (PE (u2 - N.double dsC - 4) (v2 + N.double dsC + 3) (ds2 + dsC + 2) (mr2 - dsC - 2) :: ps2) (mr2 - dsC - 2))
                by (cbn [decV1Pref shiftPrefK popPrefHead N.eqb]; repeat (first [reflexivity | lia | f_equal])).
              rewrite HpfOut in HvpOut, Hpop45.
              pose proof (drainPFGoOwn_sound ps2 (u2 - N.double dsC - 4) (v2 + N.double dsC + 3) (ds2 + dsC + 2) (mr2 - dsC - 2) (mr2 - dsC - 2)
                (uC - 4) (vC + 4) (Ic0 :: Iz 0 :: Ic0 :: Iz bC1 :: tailC') true HvpOut) as Hgo.
              destruct (drainPFGoOwn ps2 (u2 - N.double dsC - 4) (v2 + N.double dsC + 3) (ds2 + dsC + 2) (mr2 - dsC - 2) (mr2 - dsC - 2)
                (uC - 4) (vC + 4) (Ic0 :: Iz 0 :: Ic0 :: Iz bC1 :: tailC') true) as [r' pf' did'].
              destruct Hgo as [Hvp' HstN].
              split; [exact Hvp' | eapply evstep_trans; [exact HstC | eapply evstep_trans; [exact Hpop45 | exact HstN]]].
           ++ subst tailC0. split; [exact HvpC | exact HstC].
Qed.

(* ===== sweepOwn_f & sweepOwn Soundness ===== *)

Lemma sweepOwn_f_sound : forall (fuel : nat) (la r : list Item) (pf : Pref) (did : bool),
  ValidPref pf ->
  match sweepOwn_f fuel la r pf did with
  | mkSRes la' r' pf' _ =>
    ValidPref pf' /\
    (encodeMode M2 (Ic1 :: la ++ expandPrefAux 0 (pf_entries pf)) r -[ tm ]->*
     encodeMode M2 (Ic1 :: la' ++ expandPrefAux 0 (pf_entries pf')) r')
  end.
Proof.
  induction fuel as [| fuel IH]; intros la r pf did hvp.
  - split; [exact hvp | apply evstep_refl].
  - cbn [sweepOwn_f]. unfold sweepOwn_f_step.
    assert (Hnoop : ValidPref pf /\
      (encodeMode M2 (Ic1 :: la ++ expandPrefAux 0 (pf_entries pf)) r -[ tm ]->*
       encodeMode M2 (Ic1 :: la ++ expandPrefAux 0 (pf_entries pf)) r))
      by (split; [exact hvp | apply evstep_refl]).
    assert (Hstep : forall la1 r1 pf1, ValidPref pf1 ->
      (encodeMode M2 (Ic1 :: la ++ expandPrefAux 0 (pf_entries pf)) r -[ tm ]->*
       encodeMode M2 (Ic1 :: la1 ++ expandPrefAux 0 (pf_entries pf1)) r1) ->
      match sweepOwn_f fuel la1 r1 pf1 true with
      | mkSRes la' r' pf' _ =>
        ValidPref pf' /\
        (encodeMode M2 (Ic1 :: la ++ expandPrefAux 0 (pf_entries pf)) r -[ tm ]->*
         encodeMode M2 (Ic1 :: la' ++ expandPrefAux 0 (pf_entries pf')) r')
      end).
    { intros la1 r1 pf1 Hvp1 Hs.
      pose proof (IH la1 r1 pf1 true Hvp1) as Hrec.
      destruct (sweepOwn_f fuel la1 r1 pf1 true) as [la' r' pf' did'].
      destruct Hrec as [Hvp' Hst]. split; [exact Hvp' | eapply evstep_trans; [exact Hs | exact Hst]]. }
    destruct r as [| x1 r1]; [exact Hnoop |].
    destruct x1; try exact Hnoop.
    + (* Ic0 :: r1 *)
      destruct r1 as [| x2 r2]; [exact Hnoop |].
      destruct x2; try exact Hnoop.
      * (* Ic0 :: Ia1 :: r2 *)
        destruct r2 as [| x3 rRest]; [exact Hnoop |].
        destruct x3; try exact Hnoop.
        destruct (N.leb_spec 1 n) as [Hn1 | _]; [| exact Hnoop].
        apply (Hstep _ _ pf hvp).
        replace n with ((n - 1) + 1) at 1 by lia. apply block_M2_C0A1Z.
      * (* Ic0 :: Iz ap0 :: r2 *)
        destruct r2 as [| x3 r3]; [exact Hnoop |].
        destruct x3; try exact Hnoop.
        -- (* Ic0 :: Iz ap0 :: Ia1 :: r3 *)
           destruct r3 as [| x4 rRest]; [exact Hnoop |].
           destruct x4; try exact Hnoop.
           destruct (N.leb_spec 1 n0) as [Hb1 | _]; [| exact Hnoop].
           apply (Hstep _ _ pf hvp).
           eapply evstep_trans; [apply block_M2_C0Z |].
           replace n0 with ((n0 - 1) + 1) at 1 by lia. apply block_M1_A1Z.
        -- (* Ic0 :: Iz ap0 :: Ic0 :: r3 *)
           assert (HnonZ : forall rRest, notZHead rRest = true ->
             match (if 2 <=? n then
                      let a0 := n - 2 in
                      match la with
                      | [Iz v; Ia1; Iz aL; Ia1] => sweepOwn_f fuel [Iz 1; Ia1; Iz a0; Ia1] rRest (pushPref aL v pf) true
                      | _ => sweepOwn_f fuel (Iz 1 :: Ia1 :: Iz a0 :: Ia1 :: la) rRest pf true
                      end
                    else mkSRes la (Ic0 :: Iz n :: Ic0 :: rRest) pf did) with
             | mkSRes la' r' pf' _ =>
               ValidPref pf' /\
               (encodeMode M2 (Ic1 :: la ++ expandPrefAux 0 (pf_entries pf)) (Ic0 :: Iz n :: Ic0 :: rRest) -[ tm ]->*
                encodeMode M2 (Ic1 :: la' ++ expandPrefAux 0 (pf_entries pf')) r')
             end).
           { intros rRest Hnz.
             destruct (N.leb_spec 2 n) as [Hn2 | _]; [| split; [exact hvp | apply evstep_refl]].
             assert (Hmv : forall la1 pf1, ValidPref pf1 ->
               la ++ expandPrefAux 0 (pf_entries pf) = la1 ++ expandPrefAux 0 (pf_entries pf1) ->
               match sweepOwn_f fuel (Iz 1 :: Ia1 :: Iz (n - 2) :: Ia1 :: la1) rRest pf1 true with
               | mkSRes la' r' pf' _ =>
                 ValidPref pf' /\
                 (encodeMode M2 (Ic1 :: la ++ expandPrefAux 0 (pf_entries pf)) (Ic0 :: Iz n :: Ic0 :: rRest) -[ tm ]->*
                  encodeMode M2 (Ic1 :: la' ++ expandPrefAux 0 (pf_entries pf')) r')
               end).
             { intros la1 pf1 Hvp1 Heq.
               pose proof (IH (Iz 1 :: Ia1 :: Iz (n - 2) :: Ia1 :: la1) rRest pf1 true Hvp1) as Hrec.
               destruct (sweepOwn_f fuel (Iz 1 :: Ia1 :: Iz (n - 2) :: Ia1 :: la1) rRest pf1 true) as [la' r' pf' did'].
               destruct Hrec as [Hvp' Hst]. split; [exact Hvp' |].
               rewrite Heq. replace n with ((n - 2) + 2) at 1 by lia.
               eapply evstep_trans; [apply (block_M2_C0ZC0_univ (n - 2) _ rRest Hnz) | exact Hst]. }
             destruct la as [| a1 l1]; [exact (Hmv _ pf hvp eq_refl) |].
             destruct a1; try exact (Hmv _ pf hvp eq_refl).
             destruct l1 as [| a2 l2]; [exact (Hmv _ pf hvp eq_refl) |].
             destruct a2; try exact (Hmv _ pf hvp eq_refl).
             destruct l2 as [| a3 l3]; [exact (Hmv _ pf hvp eq_refl) |].
             destruct a3; try exact (Hmv _ pf hvp eq_refl).
             destruct l3 as [| a4 l4]; [exact (Hmv _ pf hvp eq_refl) |].
             destruct a4; try exact (Hmv _ pf hvp eq_refl).
             destruct l4 as [| a5 l5]; [| exact (Hmv _ pf hvp eq_refl)].
             apply (Hmv [] (pushPref n1 n0 pf) (validPref_push n1 n0 pf hvp)).
             rewrite expand_pushPref_eq. reflexivity. }
           destruct r3 as [| x4 rRest]; [apply (HnonZ [] eq_refl) |].
           destruct x4; try (apply HnonZ; reflexivity).
           (* Ic0 :: Iz ap0 :: Ic0 :: Iz b0 :: rRest *)
           assert (Hpair : forall la1 pf1, ValidPref pf1 ->
             la ++ expandPrefAux 0 (pf_entries pf) = la1 ++ expandPrefAux 0 (pf_entries pf1) ->
             match (if n =? 0 then sweepOwn_f fuel (Iz (n0 + 2) :: It0 0 :: la1) rRest pf1 true
                    else if n =? 1 then sweepOwn_f fuel (Iz (n0 + 2) :: Ia1 :: Ia1 :: la1) rRest pf1 true
                    else sweepOwn_f fuel (Iz (n0 + 2) :: Ia1 :: Iz (n - 2) :: Ia1 :: la1) rRest pf1 true) with
             | mkSRes la' r' pf' _ =>
               ValidPref pf' /\
               (encodeMode M2 (Ic1 :: la ++ expandPrefAux 0 (pf_entries pf)) (Ic0 :: Iz n :: Ic0 :: Iz n0 :: rRest) -[ tm ]->*
                encodeMode M2 (Ic1 :: la' ++ expandPrefAux 0 (pf_entries pf')) r')
             end).
           { intros la1 pf1 Hvp1 Heq.
             assert (Hs0 : encodeMode M2 (Ic1 :: la1 ++ expandPrefAux 0 (pf_entries pf1)) (Ic0 :: Iz n :: Ic0 :: Iz n0 :: rRest) -[ tm ]->*
                           encodeMode M6 (Ic0 :: Iz n :: Ic0 :: la1 ++ expandPrefAux 0 (pf_entries pf1)) (Ia1 :: Iz n0 :: rRest)).
             { eapply evstep_trans; [apply block_M2_C0Z | apply block_M1_C0]. }
             destruct (N_cases2 n) as [-> | [-> | [a0 ->]]].
             - cbn [N.eqb]. pose proof (IH (Iz (n0 + 2) :: It0 0 :: la1) rRest pf1 true Hvp1) as Hrec.
               destruct (sweepOwn_f fuel (Iz (n0 + 2) :: It0 0 :: la1) rRest pf1 true) as [la' r' pf' did'].
               destruct Hrec as [Hvp' Hst]. split; [exact Hvp' |].
               rewrite Heq. eapply evstep_trans; [exact Hs0 | eapply evstep_trans; [apply block_R1_a0 | exact Hst]].
             - cbn [N.eqb Pos.eqb]. pose proof (IH (Iz (n0 + 2) :: Ia1 :: Ia1 :: la1) rRest pf1 true Hvp1) as Hrec.
               destruct (sweepOwn_f fuel (Iz (n0 + 2) :: Ia1 :: Ia1 :: la1) rRest pf1 true) as [la' r' pf' did'].
               destruct Hrec as [Hvp' Hst]. split; [exact Hvp' |].
               rewrite Heq. eapply evstep_trans; [exact Hs0 | eapply evstep_trans; [apply block_R1_a1 | exact Hst]].
             - rewrite N_eqb_add_pos_0, N_eqb_add2_1, N_sub_add_cancel.
               pose proof (IH (Iz (n0 + 2) :: Ia1 :: Iz a0 :: Ia1 :: la1) rRest pf1 true Hvp1) as Hrec.
               destruct (sweepOwn_f fuel (Iz (n0 + 2) :: Ia1 :: Iz a0 :: Ia1 :: la1) rRest pf1 true) as [la' r' pf' did'].
               destruct Hrec as [Hvp' Hst]. split; [exact Hvp' |].
               rewrite Heq. eapply evstep_trans; [exact Hs0 | eapply evstep_trans; [apply block_R1 | exact Hst]]. }
           destruct la as [| a1 l1]; [exact (Hpair _ pf hvp eq_refl) |].
           destruct a1; try exact (Hpair _ pf hvp eq_refl).
           destruct l1 as [| a2 l2]; [exact (Hpair _ pf hvp eq_refl) |].
           destruct a2; try exact (Hpair _ pf hvp eq_refl).
           destruct l2 as [| a3 l3]; [exact (Hpair _ pf hvp eq_refl) |].
           destruct a3; try exact (Hpair _ pf hvp eq_refl).
           destruct l3 as [| a4 l4]; [exact (Hpair _ pf hvp eq_refl) |].
           destruct a4; try exact (Hpair _ pf hvp eq_refl).
           destruct l4 as [| a5 l5]; [| exact (Hpair _ pf hvp eq_refl)].
           apply (Hpair [] (pushPref n2 n1 pf) (validPref_push n2 n1 pf hvp)).
           rewrite expand_pushPref_eq. reflexivity.
        -- (* Ic0 :: Iz ap0 :: Ic1 :: r3 *)
           destruct r3 as [| x4 rRest]; [exact Hnoop |].
           destruct x4; try exact Hnoop.
           destruct (N.leb_spec 2 n) as [Hn2 | _]; [| exact Hnoop].
           apply (Hstep _ _ pf hvp).
           replace n with ((n - 2) + 2) at 1 by lia. apply block_M2_C0ZC1Z.
        -- (* Ic0 :: Iz ap0 :: It0 d :: r3 *)
           destruct r3 as [| x4 rRest]; [exact Hnoop |].
           destruct x4; try exact Hnoop.
           destruct (N.eqb_spec n0 0) as [-> | Hd0].
           ++ apply (Hstep _ _ pf hvp).
              eapply evstep_trans; [apply block_M2_C0Z | apply block_M1_T00Z].
           ++ destruct (N.eqb_spec n0 1) as [-> | Hd1]; [| exact Hnoop].
              apply (Hstep _ _ pf hvp).
              eapply evstep_trans; [apply block_M2_C0Z | apply block_M1_T01Z].
      * (* Ic0 :: It0 d :: r2 *)
        destruct r2 as [| x3 rRest]; [exact Hnoop |].
        destruct x3; try exact Hnoop.
        destruct (N.eqb_spec n 0) as [-> | _]; [apply (Hstep _ _ pf hvp); apply block_M2_C0T00Z |].
        destruct (N.eqb_spec n 1) as [-> | _]; [apply (Hstep _ _ pf hvp); apply block_M2_C0A3Z |].
        destruct (N.eqb_spec n 2) as [-> | _]; [apply (Hstep _ _ pf hvp); apply block_M2_C0T02Z |].
        exact Hnoop.
    + (* Iz b :: r1 *)
      destruct (notZHeadPref la pf) eqn:Hnz; [| exact Hnoop].
      apply (Hstep _ _ pf hvp).
      apply block_M2_Z. apply (notZHead_append_of_pref Hnz).
    + (* It0 d :: r1 *)
      destruct r1 as [| x2 rRest]; [exact Hnoop |].
      destruct x2; try exact Hnoop.
      destruct (N.eqb_spec n 0) as [-> | _]; [apply (Hstep _ _ pf hvp); apply block_M2_T0Z |].
      destruct (N.eqb_spec n 1) as [-> | _]; [| exact Hnoop].
      destruct la as [| a1 laTail]; [exact Hnoop |].
      destruct a1; try exact Hnoop.
      apply (Hstep _ _ pf hvp). apply block_M2_T01Z.
Qed.

(* ===== drainLeftOwn_base & drainLeftOwn_f Soundness ===== *)

Lemma drainLeftOwn_base_sound (l r : list Item) (pf : Pref) (hvp : ValidPref pf) (done_flag : bool) :
  match drainLeftOwn_base l r pf done_flag with
  | mkSRes l' r' pf' _ =>
    ValidPref pf' /\
    (encodeMode M4 (bump1 (l ++ expandPrefAux 0 (pf_entries pf))) r -[ tm ]->*
     encodeMode M4 (l' ++ expandPrefAux 0 (pf_entries pf')) r')
  end.
Proof.
  unfold drainLeftOwn_base.
  destruct l as [| x1 l1].
  - destruct pf as [[| [u v ds mr] ps] rem].
    + split; [apply validPref_empty | apply evstep_refl].
    + destruct (N.eqb_spec v 0) as [-> | Hv0].
      * split; [eapply validPref_popPrefHead; [exact hvp | reflexivity] |].
        cbn [app expandPrefAux pf_entries].
        rewrite !N.mul_0_r, !N.add_0_r, !N.sub_0_r, !N.add_0_l.
        cbn [bump1 N.eqb]. rewrite expand_popPrefHead. apply evstep_refl.
      * split; [eapply prefListWF_shiftHeadV; exact hvp |].
        cbn [app expandPrefAux pf_entries].
        rewrite !N.mul_0_r, !N.add_0_r, !N.sub_0_r, !N.add_0_l.
        cbn [bump1]. apply N.eqb_neq in Hv0. rewrite Hv0. apply evstep_refl.
  - assert (Hother : x1 :: l1 <> [Ic0] ->
      ValidPref pf /\
      (encodeMode M4 (bump1 ((x1 :: l1) ++ expandPrefAux 0 (pf_entries pf))) r -[ tm ]->*
       encodeMode M4 (bump1 (x1 :: l1) ++ expandPrefAux 0 (pf_entries pf)) r)).
    { intro Hne. split; [exact hvp |].
      rewrite bump1_append_sfx; [apply evstep_refl | discriminate | intro h; exfalso; exact (Hne h)]. }
    destruct x1; try (apply Hother; discriminate).
    destruct l1 as [| x2 l2]; [| apply Hother; discriminate].
    destruct pf as [[| [u v ds mr] ps] rem].
    + split; [apply validPref_empty | apply evstep_refl].
    + split; [eapply prefListWF_shiftHeadV; exact hvp |].
      cbn [app expandPrefAux pf_entries].
      rewrite !N.mul_0_r, !N.add_0_r, !N.sub_0_r, !N.add_0_l.
      cbn [bump1 pushZPlus]. replace (v + 1 + 1) with (v + 2) by lia. apply evstep_refl.
Qed.

Lemma drainLeftOwn_f_sound : forall (fuel : nat) (l r : list Item) (pf : Pref),
  ValidPref pf ->
  match drainLeftOwn_f fuel l r pf with
  | mkSRes l' r' pf' _ =>
    ValidPref pf' /\
    (encodeMode M4 (bump1 (l ++ expandPrefAux 0 (pf_entries pf))) r -[ tm ]->*
     encodeMode M4 (l' ++ expandPrefAux 0 (pf_entries pf')) r')
  end.
Proof.
  induction fuel as [| fuel IH]; intros l r pf hvp.
  - apply drainLeftOwn_base_sound; exact hvp.
  - cbn [drainLeftOwn_f]. unfold drainLeftOwn_f_step.
    assert (Hrec : forall lr r1,
      (encodeMode M4 (bump1 (l ++ expandPrefAux 0 (pf_entries pf))) r -[ tm ]->*
       encodeMode M4 (bump1 (lr ++ expandPrefAux 0 (pf_entries pf))) r1) ->
      match drainLeftOwn_f fuel lr r1 pf with
      | mkSRes l' r' pf' _ =>
        ValidPref pf' /\
        (encodeMode M4 (bump1 (l ++ expandPrefAux 0 (pf_entries pf))) r -[ tm ]->*
         encodeMode M4 (l' ++ expandPrefAux 0 (pf_entries pf')) r')
      end).
    { intros lr r1 Hs. pose proof (IH lr r1 pf hvp) as Hr.
      destruct (drainLeftOwn_f fuel lr r1 pf) as [l' r' pf' did'].
      destruct Hr as [Hvp' Hst]. split; [exact Hvp' | eapply evstep_trans; [exact Hs | exact Hst]]. }
    destruct l as [| x1 l1]; [apply drainLeftOwn_base_sound; exact hvp |].
    destruct x1; try (apply drainLeftOwn_base_sound; exact hvp).
    + (* Ia1 :: l1 *)
      apply Hrec. cbn [app bump1]. apply block_L_t0_0.
    + (* Iz x0 :: l1 *)
      destruct l1 as [| x2 lr]; [apply drainLeftOwn_base_sound; exact hvp |].
      destruct x2; try (apply drainLeftOwn_base_sound; exact hvp).
      * (* Iz x0 :: Ia1 :: lr *)
        apply Hrec. destruct (N_cases1 n) as [-> | [x1 ->]].
        -- cbn [app bump1 N.eqb]. apply block_L_aa1.
        -- cbn [app bump1]. rewrite N_eqb_add_pos_0, N_sub_add_cancel. apply block_L_a1.
      * (* Iz x0 :: It0 d :: lr *)
        destruct (N_cases1 n0) as [-> | [d0 ->]].
        -- cbn [N.eqb]. apply Hrec. destruct (N_cases1 n) as [-> | [x1 ->]].
           ++ cbn [app bump1 N.eqb]. apply block_L_at0_zero.
           ++ cbn [app bump1]. rewrite N_eqb_add_pos_0, N_sub_add_cancel. apply block_L_t0_zero.
        -- rewrite N_eqb_add_pos_0, N_sub_add_cancel. apply Hrec.
           destruct (N_cases1 n) as [-> | [x1 ->]].
           ++ cbn [app bump1 N.eqb]. apply block_L_at0_succ.
           ++ cbn [app bump1]. rewrite N_eqb_add_pos_0, N_sub_add_cancel. apply block_L_t0_succ.
    + (* It0 d :: l1 *)
      destruct (N_cases1 n) as [-> | [d0 ->]].
      * cbn [N.eqb]. apply Hrec. cbn [app bump1]. apply block_L_t0_1.
      * rewrite N_eqb_add_pos_0, N_sub_add_cancel. apply Hrec.
        cbn [app bump1]. replace (d0 + 1 + 1) with (d0 + 2) by lia. apply block_L_t0_s.
Qed.

(* ===== finishOwn, drainM4EntryOwn, runM2Own Soundness ===== *)

Lemma finishOwn_sound (lRest r : list Item) (pf : Pref) (hvp : ValidPref pf) :
  BReach (encodeMode M4 (bump1 (lRest ++ expandPrefAux 0 (pf_entries pf))) r) (finishOwn lRest r pf).
Proof.
  unfold finishOwn, drainLeftOwn.
  pose proof (drainLeftOwn_f_sound 256%nat lRest r pf hvp) as Hd.
  destruct (drainLeftOwn_f 256%nat lRest r pf) as [l1 sr spf did].
  destruct Hd as [Hvp1 Hst1].
  destruct l1 as [| x1 l1']; [split; [exact Hvp1 | exact Hst1] |].
  destruct x1; try (split; [exact Hvp1 | exact Hst1]).
  destruct l1' as [| x2 l2]; [| split; [exact Hvp1 | exact Hst1]].
  pose proof (drainPFOwn_sound sr spf Hvp1) as Hdp.
  destruct (drainPFOwn sr spf) as [dr dpf ddid].
  destruct Hdp as [Hvp2 Hst2].
  split; [exact Hvp2 | eapply evstep_trans; [exact Hst1 | exact Hst2]].
Qed.

Lemma drainM4EntryOwn_sound (l r : list Item) (pf : Pref) (hvp : ValidPref pf) :
  BReach (encodeMode M4 (l ++ expandPrefAux 0 (pf_entries pf)) r) (drainM4EntryOwn l r pf).
Proof.
  unfold drainM4EntryOwn.
  destruct l as [| x1 l1]; [exact (BReach_refl hvp) |].
  destruct x1; try exact (BReach_refl hvp).
  destruct l1 as [| x2 l2]; [exact (BReach_refl hvp) |].
  destruct x2; try exact (BReach_refl hvp).
  - (* Ia1 :: Ia1 :: l2 *)
    eapply BReach_trans; [apply block_L_aa1 | apply (finishOwn_sound l2 _ pf hvp)].
  - (* Ia1 :: Iz x0 :: l2 *)
    destruct l2 as [| x3 l3]; [exact (BReach_refl hvp) |].
    destruct x3; try exact (BReach_refl hvp).
    + eapply BReach_trans; [apply block_L_a1 | apply (finishOwn_sound l3 _ pf hvp)].
    + destruct (N_cases1 n0) as [-> | [d0 ->]].
      * cbn [N.eqb]. eapply BReach_trans; [apply block_L_t0_zero | apply (finishOwn_sound l3 _ pf hvp)].
      * rewrite N_eqb_add_pos_0, N_sub_add_cancel.
        eapply BReach_trans; [apply block_L_t0_succ | apply (finishOwn_sound l3 _ pf hvp)].
  - (* Ia1 :: It0 d :: l2 *)
    destruct (N_cases1 n) as [-> | [d0 ->]].
    + cbn [N.eqb]. eapply BReach_trans; [apply block_L_at0_zero | apply (finishOwn_sound l2 _ pf hvp)].
    + rewrite N_eqb_add_pos_0, N_sub_add_cancel.
      eapply BReach_trans; [apply block_L_at0_succ | apply (finishOwn_sound l2 _ pf hvp)].
Qed.

Lemma runM2Own_sound (la r : list Item) (pf : Pref) (did0 : bool) (hvp : ValidPref pf) :
  BReach (encodeMode M2 (Ic1 :: la ++ expandPrefAux 0 (pf_entries pf)) r) (runM2Own la r pf did0).
Proof.
  unfold runM2Own, sweepOwn.
  pose proof (sweepOwn_f_sound 256%nat la r pf did0 hvp) as Hsw.
  destruct (sweepOwn_f 256%nat la r pf did0) as [la1 sr spf did].
  destruct Hsw as [Hvp1 Hst1].
  eapply BReach_trans; [exact Hst1 |].
  assert (Hfin : forall la' sr',
    BReach (encodeMode M2 (Ic1 :: la' ++ expandPrefAux 0 (pf_entries spf)) sr')
           (if did then BSt M2 (Ic1 :: la') sr' spf else stepCore M2 (Ic1 :: la') sr' spf)).
  { intros la' sr'. destruct did; [split; [exact Hvp1 | apply evstep_refl] | exact (stepCore_sound M2 (Ic1 :: la') sr' spf Hvp1)]. }
  destruct la1 as [| hd L]; [apply Hfin |].
  destruct hd; try apply Hfin.
  (* la1 = Iz w :: L *)
  assert (Hfb : BReach (encodeMode M2 (Ic1 :: Iz n :: L ++ expandPrefAux 0 (pf_entries spf)) sr)
    (match sr with
     | Ic0 :: Ic0 :: rRest => drainM4EntryOwn (Ia1 :: L) (Iz (n + 1) :: It0 0 :: rRest) spf
     | Ic1 :: rRest =>
       if 2 <=? n then drainM4EntryOwn (Ia1 :: L) (Iz (n - 2) :: Ic0 :: It0 1 :: rRest) spf
       else if did then BSt M2 (Ic1 :: Iz n :: L) sr spf else stepCore M2 (Ic1 :: Iz n :: L) sr spf
     | It2 d0 :: rRest =>
       if 2 <=? n then
         let rT :=
           if d0 =? 0 then pushZPlus 0 rRest
           else if d0 =? 1 then Ic0 :: rRest
           else if d0 =? 2 then Ic1 :: rRest
           else It2 (d0 - 3) :: rRest in
         drainM4EntryOwn (Ia1 :: L) (Iz (n - 2) :: Ic0 :: It0 0 :: rT) spf
       else if did then BSt M2 (Ic1 :: Iz n :: L) sr spf else stepCore M2 (Ic1 :: Iz n :: L) sr spf
     | r1 => if did then BSt M2 (Ic1 :: Iz n :: L) r1 spf else stepCore M2 (Ic1 :: Iz n :: L) r1 spf
     end)).
  { destruct sr as [| s1 sr1]; [apply Hfin |].
    destruct s1; try apply Hfin.
    - destruct sr1 as [| s2 rRest]; [apply Hfin |].
      destruct s2; try apply Hfin.
      eapply BReach_trans; [apply block_M2_C0C0 | apply (drainM4EntryOwn_sound (Ia1 :: L) _ spf Hvp1)].
    - destruct (N.leb_spec 2 n) as [Hn2 | _]; [| apply Hfin].
      replace n with ((n - 2) + 2) at 1 by lia.
      eapply BReach_trans; [apply block_M2_C1_turn | apply (drainM4EntryOwn_sound (Ia1 :: L) _ spf Hvp1)].
    - destruct (N.leb_spec 2 n) as [Hn2 | _]; [| apply Hfin].
      replace n with ((n - 2) + 2) at 1 by lia.
      eapply BReach_trans; [apply block_M2_T2 | apply (drainM4EntryOwn_sound (Ia1 :: L) _ spf Hvp1)]. }
  destruct L as [| hd2 L2]; [exact Hfb |].
  destruct hd2; try exact Hfb.
  destruct (N.leb_spec 2 n) as [Hn2 | _]; [| exact Hfb].
  pose proof (carry1Own_sound sr) as Hc.
  destruct (carry1Own sr) as [nt rNew | r1].
  - destruct Hc as [Hcar1 _].
    eapply BReach_trans; [apply (Hcar1 n _ Hn2) |].
    replace n with ((n - 2) + 2) at 1 by lia.
    rewrite carry1_adj2_eq.
    apply (finishOwn_sound L2 _ spf Hvp1).
  - subst r1.
    destruct sr as [| rh rRest]; [apply Hfin |].
    destruct rh; try apply Hfin.
    replace n with ((n - 2) + 2) at 1 by lia.
    eapply BReach_trans; [apply block_M2_T2 | apply (drainM4EntryOwn_sound (Ia1 :: Ia1 :: L2) _ spf Hvp1)].
Qed.

(* ===== Fused Rightward Super-Step Helpers ===== *)

Lemma m2_c0zc0_pair_star (a b : N) (lA rRest : list Item) (ha : 2 <= a) :
  encodeMode M2 (Ic1 :: lA) (Ic0 :: Iz a :: Ic0 :: Iz b :: rRest) -[ tm ]->*
  encodeMode M2 (Ic1 :: Iz (b + 2) :: Ia1 :: Iz (a - 2) :: Ia1 :: lA) rRest.
Proof.
  eapply evstep_trans; [apply block_M2_C0Z |].
  eapply evstep_trans; [apply block_M1_C0 |].
  replace a with ((a - 2) + 2) at 1 by lia.
  apply block_R1.
Qed.

Lemma m4_a1_shiftBumpV1_star {pf : Pref} {u v ds mr a b : N} {ps : list PrefEntry}
    {rRest : list Item}
    (hvp : ValidPref pf) (he : pf_entries pf = PE u v ds mr :: ps)
    (hrem : 1 <= pf_rem pf) (ha : 2 <= a) :
  ValidPref (shiftBumpV1 pf) /\
  (encodeMode M4 ([Ia1] ++ expandPrefAux 0 (pf_entries pf)) (Ic0 :: Iz a :: Ic0 :: Iz b :: rRest) -[ tm ]->*
   encodeMode M2 (Ic1 :: Iz (b + 2) :: Ia1 :: Iz (a - 2) :: Ia1 :: expandPrefAux 0 (pf_entries (shiftBumpV1 pf))) rRest).
Proof.
  destruct pf as [es rem]. cbn [pf_entries pf_rem] in *. subst es.
  pose proof (prefJump_lemma (r := Ic0 :: Iz a :: Ic0 :: Iz b :: rRest) hvp eq_refl hrem eq_refl) as [_ [_ [_ Hpj]]].
  cbv zeta in Hpj.
  pose proof (shiftBumpV1_sound hvp hrem) as [HvpS HexpS].
  cbv zeta in HvpS, HexpS.
  split; [exact HvpS |].
  cbn [app] in Hpj. rewrite <- HexpS in Hpj.
  eapply evstep_trans; [exact Hpj | apply m2_c0zc0_pair_star; exact ha].
Qed.

Lemma pushPrefShift1_sound {u v : N} {pf pfOut : Pref}
    (hvp : ValidPref pf) (hv : 1 <= v)
    (h : pushPrefShift1 u v pf = Some pfOut) :
  let pf0 := pushPref u v pf in
  let pf1 := decV1Pref pf0 in
  let pf2 := shiftPref pf1 in
  ValidPref pf1 /\ 1 <= pf_rem pf1 /\ ValidPref pf2 /\ pf2 = pfOut /\
  bump1 (expandPrefAux 0 (pf_entries pf0)) = [Ia1] ++ expandPrefAux 0 (pf_entries pf1).
Proof.
  cbv zeta. destruct pf as [es rem].
  unfold pushPrefShift1 in h.
  set (pf0 := pushPref u v (mkPref es rem)).
  pose proof (validPref_push u v (mkPref es rem) hvp) as Hvp0. fold pf0 in Hvp0.
  assert (Hpf0_ent : exists mr0, pf_entries pf0 = PE u v 0 mr0 :: es /\ pf_rem pf0 = mr0 /\
    mr0 = match es with [] => N.div2 u | _ => N.min (N.div2 u) rem end).
  { destruct es; subst pf0; cbn [pushPref pf_entries pf_rem]; eexists; repeat split; reflexivity. }
  destruct Hpf0_ent as [mr0 [Hent0 [Hrem0 Hmr0]]].
  rewrite <- Hmr0 in h.
  destruct (N.leb_spec 1 mr0) as [Hge1 | _]; [| discriminate].
  inversion h; subst pfOut; clear h.
  pose proof (validPref_decV1 Hvp0 Hent0) as Hvp1.
  assert (Hrem1 : pf_rem (decV1Pref pf0) = mr0) by (destruct pf0 as [es0 r0]; cbn [pf_entries pf_rem] in *; subst es0; exact Hrem0).
  pose proof (proj1 (validPref_shift Hvp1 ltac:(right; lia))) as Hvp2.
  repeat split; [exact Hvp1 | lia | exact Hvp2 | |].
  - destruct pf0 as [es0 r0]; cbn [pf_entries pf_rem] in *; subst es0.
    cbn [decV1Pref shiftPref]. repeat (first [reflexivity | lia | f_equal]).
  - exact (bump1_expand_decV1 Hent0 hv).
Qed.

Lemma pushPrefShift2_sound {u v : N} {pf pfOut : Pref}
    (hvp : ValidPref pf) (hv : 1 <= v)
    (h : pushPrefShift2 u v pf = Some pfOut) :
  let pf0 := pushPref u v pf in
  let pf1 := decV1Pref pf0 in
  let pf2 := shiftPref pf1 in
  let pf3 := shiftPref pf2 in
  ValidPref pf1 /\ 2 <= pf_rem pf1 /\ ValidPref pf2 /\ 1 <= pf_rem pf2 /\
  ValidPref pf3 /\ pf3 = pfOut /\
  bump1 (expandPrefAux 0 (pf_entries pf0)) = [Ia1] ++ expandPrefAux 0 (pf_entries pf1).
Proof.
  cbv zeta. destruct pf as [es rem].
  unfold pushPrefShift2 in h.
  set (pf0 := pushPref u v (mkPref es rem)).
  pose proof (validPref_push u v (mkPref es rem) hvp) as Hvp0. fold pf0 in Hvp0.
  assert (Hpf0_ent : exists mr0, pf_entries pf0 = PE u v 0 mr0 :: es /\ pf_rem pf0 = mr0 /\
    mr0 = match es with [] => N.div2 u | _ => N.min (N.div2 u) rem end).
  { destruct es; subst pf0; cbn [pushPref pf_entries pf_rem]; eexists; repeat split; reflexivity. }
  destruct Hpf0_ent as [mr0 [Hent0 [Hrem0 Hmr0]]].
  rewrite <- Hmr0 in h.
  destruct (N.leb_spec 2 mr0) as [Hge2 | _]; [| discriminate].
  inversion h; subst pfOut; clear h.
  pose proof (validPref_decV1 Hvp0 Hent0) as Hvp1.
  assert (Hrem1 : pf_rem (decV1Pref pf0) = mr0) by (destruct pf0 as [es0 r0]; cbn [pf_entries pf_rem] in *; subst es0; exact Hrem0).
  pose proof (proj1 (validPref_shift Hvp1 ltac:(right; lia))) as Hvp2.
  assert (Hrem2 : pf_rem (shiftPref (decV1Pref pf0)) = mr0 - 1)
    by (destruct pf0 as [es0 r0]; cbn [pf_entries pf_rem] in *; subst es0; reflexivity).
  pose proof (proj1 (validPref_shift Hvp2 ltac:(right; lia))) as Hvp3.
  repeat split; [exact Hvp1 | lia | exact Hvp2 | lia | exact Hvp3 | |].
  - destruct pf0 as [es0 r0]; cbn [pf_entries pf_rem] in *; subst es0.
    cbn [decV1Pref shiftPref]. repeat (first [reflexivity | lia | f_equal]).
  - exact (bump1_expand_decV1 Hent0 hv).
Qed.

Lemma decV1ShiftBump_sound {pf pf2 : Pref}
    (hvp : ValidPref pf) (h : decV1ShiftBump pf = Some pf2) :
  let pf1 := decV1Pref pf in
  ValidPref pf1 /\ 1 <= pf_rem pf1 /\ ValidPref (shiftBumpV1 pf1) /\ shiftBumpV1 pf1 = pf2 /\
  (exists u v ds mr ps, pf_entries pf1 = PE u v ds mr :: ps) /\
  bump1 (expandPrefAux 0 (pf_entries pf)) = [Ia1] ++ expandPrefAux 0 (pf_entries pf1).
Proof.
  cbv zeta. destruct pf as [[| [u0 v0 ds0 mr0] ps] rem]; [discriminate |].
  unfold decV1ShiftBump in h.
  destruct (N.leb_spec 1 v0) as [Hv1 | _]; [| cbn [andb] in h; discriminate].
  destruct (N.leb_spec 1 rem) as [Hrem1 | _]; [| cbn [andb] in h; discriminate].
  cbn [andb] in h. inversion h; subst pf2; clear h.
  pose proof (validPref_decV1 hvp eq_refl) as Hvp1.
  pose proof (proj1 (shiftBumpV1_sound Hvp1 Hrem1)) as Hvp2.
  repeat split; [exact Hvp1 | exact Hrem1 | exact Hvp2 | | |].
  - cbn [decV1Pref shiftBumpV1]. repeat (first [reflexivity | lia | f_equal]).
  - eexists u0, (v0 - 1), ds0, mr0, ps. reflexivity.
  - exact (bump1_expand_decV1 (pf := mkPref (PE u0 v0 ds0 mr0 :: ps) rem) eq_refl Hv1).
Qed.

(* ===== fusedS0, fusedM4A1, fusedLoop Soundness ===== *)

Lemma fusedS0_sound : forall (fuel : nat) (L_p1 : list Item)
    (h2A h2V h2X pendV curRx : N) (r : list Item) (pf2 : Pref) (sOut : BState),
  ValidPref pf2 -> 1 <= pendV -> 2 <= h2X ->
  (forall R_ret, notZHead R_ret = true ->
    encodeMode M4 (bump1 L_p1) R_ret -[ tm ]->*
    encodeMode M2 (Ic1 :: Iz pendV :: Ia1 :: Iz (h2X - 2) :: Ia1 :: expandPrefAux 0 (pf_entries (pushPref h2A h2V pf2))) R_ret) ->
  fusedS0 fuel h2A h2V h2X pendV curRx r pf2 = Some sOut ->
  BReach (encodeMode M2 (Ic1 :: L_p1) (Ic0 :: Iz curRx :: r)) sOut.
Proof.
  induction fuel as [| fuel IH]; intros L_p1 h2A h2V h2X pendV curRx r pf2 sOut hvp2 hpendV hh2X Hcont H; [discriminate |].
  cbn [fusedS0] in H. unfold fusedS0_step in H.
  set (pf1 := pushPref h2A h2V pf2) in *.
  pose proof (validPref_push h2A h2V pf2 hvp2) as Hvp1. fold pf1 in Hvp1.
  destruct r as [| x1 r1]; [discriminate |].
  destruct x1; try discriminate.
  - (* Ic0 :: r1 *)
    destruct r1 as [| x2 r2]; [discriminate |].
    destruct x2; try discriminate.
    + (* Ic0 :: Ic0 :: Iz y :: tail *)
      destruct r2 as [| x3 tail]; [discriminate |].
      destruct x3; try discriminate.
      destruct (N.leb_spec 8 curRx) as [Hcrx | _]; [| cbn [andb] in H; discriminate].
      destruct (N.leb_spec 8 h2X) as [Hh2 | _]; [| cbn [andb] in H; discriminate].
      destruct (N.leb_spec 8 n) as [Hy | _]; [| cbn [andb] in H; discriminate].
      cbn [andb] in H.
      assert (Hpass1 : encodeMode M2 (Ic1 :: L_p1) (Ic0 :: Iz curRx :: Ic0 :: Ic0 :: Iz n :: tail) -[ tm ]->*
                       encodeMode M2 (Ic1 :: Iz 1 :: Ia1 :: Iz (curRx - 2) :: Ia1 :: L_p1) (Ic0 :: Iz n :: tail)).
      { replace curRx with ((curRx - 2) + 2) at 1 by lia. apply block_M2_C0ZC0_univ; reflexivity. }
      set (L_p1' := Iz 1 :: Ia1 :: Iz (curRx - 2) :: Ia1 :: L_p1).
      assert (Hcont' : forall R_ret, notZHead R_ret = true ->
        encodeMode M4 (bump1 L_p1') R_ret -[ tm ]->*
        encodeMode M2 (Ic1 :: Iz 3 :: Ia1 :: Iz (curRx - 2 - 2) :: Ia1 :: expandPrefAux 0 (pf_entries (pushPref (h2X - 2) pendV pf1))) R_ret).
      { intros R_ret Hnz. subst L_p1'.
        eapply evstep_trans; [apply (block_L_bump_pair_gen 1 _ R_ret Hnz) |].
        eapply evstep_trans; [apply block_L_bump_pair_gen; reflexivity |].
        eapply evstep_trans; [apply Hcont; reflexivity |].
        rewrite <- (expand_pushPref_eq (h2X - 2) pendV pf1).
        apply (m2_c0zc0_pair_star (curRx - 2) 1 _ R_ret ltac:(lia)). }
      eapply BReach_trans; [exact Hpass1 |].
      exact (IH L_p1' (h2X - 2) pendV (curRx - 2) 3 n tail pf1 sOut Hvp1 ltac:(lia) ltac:(lia) Hcont' H).
    + (* Ic0 :: Iz k :: Ic0 :: Iz y :: tail *)
      destruct r2 as [| x3 r3]; [discriminate |].
      destruct x3; try discriminate.
      destruct r3 as [| x4 tail]; [discriminate |].
      destruct x4; try discriminate.
      destruct (N.leb_spec 8 curRx) as [Hcrx | _]; [| cbn [andb] in H; discriminate].
      destruct (N.leb_spec 8 h2X) as [Hh2 | _]; [| cbn [andb] in H; discriminate].
      destruct (N.leb_spec 8 n0) as [Hy | _]; [| cbn [andb] in H; discriminate].
      cbn [andb] in H.
      pose proof (m2_c0zc0_pair_star curRx n L_p1 (Ic0 :: Iz n0 :: tail) ltac:(lia)) as Hpass1.
      set (L_p1' := Iz (n + 2) :: Ia1 :: Iz (curRx - 2) :: Ia1 :: L_p1).
      assert (Hcont' : forall R_ret, notZHead R_ret = true ->
        encodeMode M4 (bump1 L_p1') R_ret -[ tm ]->*
        encodeMode M2 (Ic1 :: Iz (n + 4) :: Ia1 :: Iz (curRx - 2 - 2) :: Ia1 :: expandPrefAux 0 (pf_entries (pushPref (h2X - 2) pendV pf1))) R_ret).
      { intros R_ret Hnz. subst L_p1'.
        eapply evstep_trans; [apply (block_L_bump_pair_gen (n + 2) _ R_ret Hnz) |].
        eapply evstep_trans; [apply block_L_bump_pair_gen; reflexivity |].
        eapply evstep_trans; [apply Hcont; reflexivity |].
        rewrite <- (expand_pushPref_eq (h2X - 2) pendV pf1).
        replace (n + 4) with (n + 2 + 2) by lia.
        apply (m2_c0zc0_pair_star (curRx - 2) (n + 2) _ R_ret ltac:(lia)). }
      eapply BReach_trans; [exact Hpass1 |].
      exact (IH L_p1' (h2X - 2) pendV (curRx - 2) (n + 4) n0 tail pf1 sOut Hvp1 ltac:(lia) ltac:(lia) Hcont' H).
    + (* Ic0 :: It0 1 :: Iz y :: tail *)
      destruct r2 as [| x3 tail]; [discriminate |].
      destruct x3; try discriminate.
      destruct (N.eqb_spec n 1) as [-> | _]; [| cbn [andb] in H; discriminate].
      destruct (N.leb_spec 8 curRx) as [Hcrx | _]; [| cbn [andb] in H; discriminate].
      destruct (N.leb_spec 8 h2X) as [Hh2 | _]; [| cbn [andb] in H; discriminate].
      destruct (N.leb_spec 8 n0) as [Hy | _]; [| cbn [andb] in H; discriminate].
      cbn [andb] in H.
      pose proof (carry1Fast_sound tail) as Hc1.
      destruct (carry1Fast tail) as [nt1 tail1 |]; [| discriminate].
      set (y1 := match nt1 with TagC => n0 + 2 | Tag0 => n0 - 1 | _ => n0 end) in *.
      destruct (N.leb_spec 3 y1) as [Hy1 | _]; [| discriminate].
      pose proof (carry1Fast_sound tail1) as Hc2.
      destruct (carry1Fast tail1) as [nt2 tail2 |]; [| discriminate].
      set (y2 := match nt2 with TagC => y1 + 5 | Tag0 => y1 + 2 | _ => y1 + 3 end) in *.
      destruct (N.leb_spec 6 (h2X - 2)) as [Hfa | _]; [| cbn [andb] in H; discriminate].
      destruct (N.leb_spec 6 (curRx - 2)) as [Hfx | _]; [| cbn [andb] in H; discriminate].
      cbn [andb] in H.
      destruct (pushPrefShift1 (h2X - 2) pendV pf1) as [pf2_out |] eqn:Hps; [| discriminate].
      inversion H; subst sOut; clear H.
      pose proof (pushPrefShift1_sound Hvp1 hpendV Hps) as [Hvp_d [Hrem_d [Hvp_out [Hpf_out Hbump_d]]]].
      cbv zeta in Hvp_d, Hrem_d, Hvp_out, Hpf_out, Hbump_d.
      destruct Hc1 as [_ [_ Hcar1_t01]].
      (* Pass 1 *)
      assert (Hp1 : encodeMode M2 (Ic1 :: L_p1) (Ic0 :: Iz curRx :: Ic0 :: It0 1 :: Iz n0 :: tail) -[ tm ]->*
                    encodeMode M2 (Ic1 :: Iz pendV :: Ia1 :: Iz (h2X - 2) :: Ia1 :: expandPrefAux 0 (pf_entries pf1))
                      (Ic0 :: Iz (curRx - 2) :: Ic0 :: Iz 1 :: It2 0 :: Iz y1 :: tail1)).
      { replace curRx with ((curRx - 2) + 2) at 1 by lia.
        eapply evstep_trans; [apply block_M2_C0ZC0_univ; reflexivity |].
        eapply evstep_trans; [apply block_M2_T01Z |].
        eapply evstep_trans; [apply (Hcar1_t01 n0 _ ltac:(lia)) |].
        rewrite carry1_adj_eq. fold y1.
        eapply evstep_trans; [apply block_L_bump_pair_gen; reflexivity |].
        eapply evstep_trans; [apply block_L_bump_pair_gen; reflexivity |].
        apply Hcont; reflexivity. }
      (* Pass 2 *)
      set (pfPush := pushPref (h2X - 2) pendV pf1) in *.
      assert (Hp2 : encodeMode M2 (Ic1 :: Iz pendV :: Ia1 :: Iz (h2X - 2) :: Ia1 :: expandPrefAux 0 (pf_entries pf1))
                      (Ic0 :: Iz (curRx - 2) :: Ic0 :: Iz 1 :: It2 0 :: Iz y1 :: tail1) -[ tm ]->*
                    encodeMode M4 ([Ia1] ++ expandPrefAux 0 (pf_entries pf2_out))
                      (Ic0 :: Iz (curRx - 2 - 4) :: Ic0 :: Iz 4 :: Ic0 :: Iz y2 :: tail2)).
      { rewrite <- (expand_pushPref_eq (h2X - 2) pendV pf1). fold pfPush.
        eapply evstep_trans; [apply (m2_c0zc0_pair_star (curRx - 2) 1 _ _ ltac:(lia)) |].
        eapply evstep_trans; [apply block_M2_T2 |].
        cbn [N.eqb pushZPlus].
        eapply evstep_trans; [apply block_L_aa1 |].
        cbn [pushZPlus]. replace (1 + 0 + 1) with 2 by lia. replace (y1 + 0 + 1) with (y1 + 1) by lia.
        eapply evstep_trans; [apply block_L_bump_pair_gen; reflexivity |].
        rewrite Hbump_d, <- Hpf_out.
        assert (Hdec_ent : exists uD vD dsD mrD psD, pf_entries (decV1Pref pfPush) = PE uD vD dsD mrD :: psD)
          by (destruct pf1 as [[| e tl] rm]; subst pfPush; cbn [pushPref decV1Pref pf_entries]; eauto 6).
        destruct Hdec_ent as [uD [vD [dsD [mrD [psD Hdec_ent]]]]].
        replace (curRx - 2 - 2) with ((curRx - 2 - 4) + 2) by lia.
        pose proof (c0_t0_0_sound (curRx - 2 - 4) (y1 + 1) Hvp_d Hdec_ent Hrem_d Hc2) as Hc0.
        rewrite carry1_adj3_eq in Hc0. exact Hc0. }
      split; [rewrite <- Hpf_out; exact Hvp_out | eapply evstep_trans; [exact Hp1 | exact Hp2]].
  - (* Ic1 :: Iz y :: tail *)
    destruct r1 as [| x2 tail]; [discriminate |].
    destruct x2; try discriminate.
    destruct (N.leb_spec 8 curRx) as [Hcrx | _]; [| cbn [andb] in H; discriminate].
    destruct (N.leb_spec 8 h2X) as [Hh2 | _]; [| cbn [andb] in H; discriminate].
    destruct (N.leb_spec 8 n) as [Hy | _]; [| cbn [andb] in H; discriminate].
    cbn [andb] in H.
    pose proof (carry1Fast_sound tail) as Hc.
    destruct (carry1Fast tail) as [nt tail' |]; [| discriminate].
    destruct Hc as [Hcar1 _].
    set (yNew := match nt with TagC => n + 2 | Tag0 => n - 1 | _ => n end) in *.
    assert (Hpass1 : encodeMode M2 (Ic1 :: L_p1) (Ic0 :: Iz curRx :: Ic1 :: Iz n :: tail) -[ tm ]->*
                     encodeMode M2 (Ic1 :: Ia1 :: Iz (curRx - 2) :: Ia1 :: L_p1) (Ic0 :: Iz yNew :: tail')).
    { replace curRx with ((curRx - 2) + 2) at 1 by lia.
      eapply evstep_trans; [apply block_M2_C0ZC1Z |].
      eapply evstep_trans; [apply (Hcar1 n _ ltac:(lia)) |].
      cbn [bump1 N.eqb]. rewrite carry1_adj_eq. fold yNew.
      apply block_M4_A1C0Z. }
    set (L_p1' := Ia1 :: Iz (curRx - 2) :: Ia1 :: L_p1).
    assert (Hcont' : forall R_ret, notZHead R_ret = true ->
      encodeMode M4 (bump1 L_p1') R_ret -[ tm ]->*
      encodeMode M2 (Ic1 :: Iz 1 :: Ia1 :: Iz (curRx - 2 - 2) :: Ia1 :: expandPrefAux 0 (pf_entries (pushPref (h2X - 2) pendV pf1))) R_ret).
    { intros R_ret Hnz. subst L_p1'. cbn [bump1].
      eapply evstep_trans; [apply block_L_t0_0 |].
      eapply evstep_trans; [apply block_L_bump_pair_gen; reflexivity |].
      eapply evstep_trans; [apply Hcont; reflexivity |].
      rewrite <- (expand_pushPref_eq (h2X - 2) pendV pf1).
      replace (curRx - 2) with ((curRx - 2 - 2) + 2) at 1 by lia.
      apply (block_M2_C0ZC0_univ (curRx - 2 - 2) _ R_ret Hnz). }
    eapply BReach_trans; [exact Hpass1 |].
    exact (IH L_p1' (h2X - 2) pendV (curRx - 2) 1 yNew tail' pf1 sOut Hvp1 ltac:(lia) ltac:(lia) Hcont' H).
Qed.

Lemma fusedM4A1_sound : forall (fuel : nat) (curA curV curX : N)
    (r : list Item) (pf : Pref) (sOut : BState),
  ValidPref pf -> 1 <= curV ->
  fusedM4A1 fuel curA curV curX r pf = Some sOut ->
  BReach (encodeMode M2 (Ic1 :: Iz curV :: Ia1 :: Iz curA :: Ia1 :: expandPrefAux 0 (pf_entries pf)) (Ic0 :: Iz curX :: r)) sOut.
Proof.
  induction fuel as [| fuel IH]; intros curA curV curX r pf sOut hvp hcurV H; [discriminate |].
  cbn [fusedM4A1] in H. unfold fusedM4A1_step in H.
  set (pf0 := pushPref curA curV pf) in *.
  pose proof (validPref_push curA curV pf hvp) as Hvp0. fold pf0 in Hvp0.
  destruct r as [| x1 r1]; [discriminate |].
  destruct x1; try discriminate.
  - (* Ic0 :: r1 *)
    destruct r1 as [| x2 r2]; [discriminate |].
    destruct x2; try discriminate.
    + (* Ic0 :: Ic0 :: Iz y :: tail *)
      destruct r2 as [| x3 tail]; [discriminate |].
      destruct x3; try discriminate.
      destruct (N.leb_spec 8 curX) as [Hcx | _]; [| cbn [andb] in H; discriminate].
      destruct (N.leb_spec 8 n) as [Hy | _]; [| cbn [andb] in H; discriminate].
      cbn [andb] in H.
      eapply BReach_trans.
      * rewrite <- (expand_pushPref_eq curA curV pf). fold pf0.
        replace curX with ((curX - 2) + 2) at 1 by lia.
        apply block_M2_C0ZC0_univ; reflexivity.
      * exact (IH (curX - 2) 1 n tail pf0 sOut Hvp0 ltac:(lia) H).
    + (* Ic0 :: Iz k :: Ic0 :: Iz y :: tail *)
      destruct r2 as [| x3 r3]; [discriminate |].
      destruct x3; try discriminate.
      destruct r3 as [| x4 tail]; [discriminate |].
      destruct x4; try discriminate.
      destruct (N.leb_spec 8 curX) as [Hcx | _]; [| cbn [andb] in H; discriminate].
      destruct (N.leb_spec 8 n0) as [Hy | _]; [| cbn [andb] in H; discriminate].
      cbn [andb] in H.
      eapply BReach_trans.
      * rewrite <- (expand_pushPref_eq curA curV pf). fold pf0.
        apply (m2_c0zc0_pair_star curX n _ _ ltac:(lia)).
      * exact (IH (curX - 2) (n + 2) n0 tail pf0 sOut Hvp0 ltac:(lia) H).
    + (* Ic0 :: It0 1 :: Iz y :: tail *)
      destruct r2 as [| x3 tail]; [discriminate |].
      destruct x3; try discriminate.
      destruct (N.eqb_spec n 1) as [-> | _]; [| cbn [andb] in H; discriminate].
      destruct (N.leb_spec 8 curA) as [Hca | _]; [| cbn [andb] in H; discriminate].
      destruct (N.leb_spec 8 curX) as [Hcx | _]; [| cbn [andb] in H; discriminate].
      destruct (N.leb_spec 8 n0) as [Hy | _]; [| cbn [andb] in H; discriminate].
      cbn [andb] in H.
      destruct (pushPrefShift2 curA curV pf) as [pf' |] eqn:Hps; [| discriminate].
      pose proof (carry1Fast_sound tail) as Hc1.
      destruct (carry1Fast tail) as [nt1 tail1 |]; [| discriminate].
      set (y1 := match nt1 with TagC => n0 + 2 | Tag0 => n0 - 1 | _ => n0 end) in *.
      pose proof (carry1Fast_sound tail1) as Hc2.
      destruct (carry1Fast tail1) as [nt2 tail2 |]; [| discriminate].
      set (y2 := match nt2 with TagC => y1 + 5 | Tag0 => y1 + 2 | _ => y1 + 3 end) in *.
      inversion H; subst sOut; clear H.
      pose proof (pushPrefShift2_sound hvp hcurV Hps) as [Hvp1 [Hrem1 [Hvp2 [Hrem2 [Hvp3 [Hpf3 Hbump1]]]]]].
      cbv zeta in Hvp1, Hrem1, Hvp2, Hrem2, Hvp3, Hpf3, Hbump1. fold pf0 in Hvp1, Hrem1, Hvp2, Hrem2, Hvp3, Hpf3, Hbump1.
      destruct Hc1 as [_ [_ Hcar1_t01]].
      split; [rewrite <- Hpf3; exact Hvp3 |].
      rewrite <- (expand_pushPref_eq curA curV pf). fold pf0.
      replace curX with ((curX - 2) + 2) at 1 by lia.
      eapply evstep_trans; [apply block_M2_C0ZC0_univ; reflexivity |].
      eapply evstep_trans; [apply block_M2_T01Z |].
      eapply evstep_trans; [apply (Hcar1_t01 n0 _ ltac:(lia)) |].
      rewrite carry1_adj_eq. fold y1.
      eapply evstep_trans; [apply block_L_bump_pair_gen; reflexivity |].
      eapply evstep_trans; [apply block_L_bump_pair_gen; reflexivity |].
      rewrite Hbump1.
      assert (Hdec_ent : exists uD vD dsD mrD psD, pf_entries (decV1Pref pf0) = PE uD vD dsD mrD :: psD)
        by (destruct pf as [[| e tl] rm]; subst pf0; cbn [pushPref decV1Pref pf_entries]; eauto 6).
      destruct Hdec_ent as [uD [vD [dsD [mrD [psD Hdec_ent]]]]].
      replace (curX - 2) with ((curX - 4) + 2) by lia.
      eapply evstep_trans; [apply (t2_0_sound (curX - 4) (Iz y1 :: tail1) Hvp1 Hdec_ent ltac:(lia)) |].
      cbn [pushZPlus]. replace (y1 + 0 + 1) with (y1 + 1) by lia.
      assert (Hsh_ent : exists uS vS dsS mrS psS, pf_entries (shiftPref (decV1Pref pf0)) = PE uS vS dsS mrS :: psS)
        by (destruct (decV1Pref pf0) as [esD rmD]; cbn [pf_entries] in Hdec_ent; subst esD; cbn [shiftPref pf_entries]; eauto 6).
      destruct Hsh_ent as [uS [vS [dsS [mrS [psS Hsh_ent]]]]].
      replace (curX - 4) with ((curX - 6) + 2) by lia.
      rewrite <- Hpf3.
      pose proof (c0_t0_0_sound (curX - 6) (y1 + 1) Hvp2 Hsh_ent Hrem2 Hc2) as Hc0.
      rewrite carry1_adj3_eq in Hc0. exact Hc0.
  - (* Ic1 :: Iz y :: tail *)
    destruct r1 as [| x2 tail]; [discriminate |].
    destruct x2; try discriminate.
    destruct (N.leb_spec 8 curA) as [Hca | _]; [| cbn [andb] in H; discriminate].
    destruct (N.leb_spec 8 curX) as [Hcx | _]; [| cbn [andb] in H; discriminate].
    destruct (N.leb_spec 8 n) as [Hy | _]; [| cbn [andb] in H; discriminate].
    cbn [andb] in H.
    destruct (decV1ShiftBump pf) as [pf2 |] eqn:Hdv; [| discriminate].
    pose proof (carry1Fast_sound tail) as Hc.
    destruct (carry1Fast tail) as [nt tail' |]; [| discriminate].
    pose proof (decV1ShiftBump_sound hvp Hdv) as [Hvp1 [Hrem1 [Hvp2 [Hpf2 [[u1 [v1 [ds1 [mr1 [ps1 He1]]]]] Hbump]]]]].
    cbv zeta in Hvp1, Hrem1, Hvp2, Hpf2, He1, Hbump.
    destruct Hc as [Hcar1 _].
    set (yNew := match nt with TagC => n + 2 | Tag0 => n - 1 | _ => n end) in *.
    set (L_p1 := Ia1 :: Iz (curX - 2) :: Ia1 :: Iz curV :: Ia1 :: Iz curA :: Ia1 :: expandPrefAux 0 (pf_entries pf)).
    assert (Hpass : encodeMode M2 (Ic1 :: Iz curV :: Ia1 :: Iz curA :: Ia1 :: expandPrefAux 0 (pf_entries pf)) (Ic0 :: Iz curX :: Ic1 :: Iz n :: tail) -[ tm ]->*
                    encodeMode M2 (Ic1 :: L_p1) (Ic0 :: Iz yNew :: tail')).
    { replace curX with ((curX - 2) + 2) at 1 by lia.
      eapply evstep_trans; [apply block_M2_C0ZC1Z |].
      eapply evstep_trans; [apply (Hcar1 n _ ltac:(lia)) |].
      cbn [bump1 N.eqb]. rewrite carry1_adj_eq. fold yNew.
      apply block_M4_A1C0Z. }
    assert (Hcont : forall R_ret, notZHead R_ret = true ->
      encodeMode M4 (bump1 L_p1) R_ret -[ tm ]->*
      encodeMode M2 (Ic1 :: Iz 1 :: Ia1 :: Iz (curX - 2 - 2) :: Ia1 :: expandPrefAux 0 (pf_entries (pushPref (curA - 2) (curV + 2) pf2))) R_ret).
    { intros R_ret Hnz. subst L_p1. cbn [bump1].
      eapply evstep_trans; [apply block_L_t0_0 |].
      eapply evstep_trans; [apply block_L_bump_pair_gen; reflexivity |].
      eapply evstep_trans; [apply block_L_bump_pair_gen; reflexivity |].
      eapply evstep_trans; [apply block_L_bump_pair_gen; reflexivity |].
      rewrite Hbump.
      pose proof (m4_a1_shiftBumpV1_star (a := curA) (b := curV) (rRest := Ic0 :: Iz (curX - 2) :: Ic0 :: R_ret) Hvp1 He1 Hrem1 ltac:(lia)) as [_ Hsb].
      eapply evstep_trans; [exact Hsb |].
      rewrite Hpf2, <- (expand_pushPref_eq (curA - 2) (curV + 2) pf2).
      replace (curX - 2) with ((curX - 2 - 2) + 2) at 1 by lia.
      apply (block_M2_C0ZC0_univ (curX - 2 - 2) _ R_ret Hnz). }
    eapply BReach_trans; [exact Hpass |].
    apply (fusedS0_sound 256%nat L_p1 (curA - 2) (curV + 2) (curX - 2) 1 yNew tail' pf2 sOut
      ltac:(rewrite <- Hpf2; exact Hvp2) ltac:(lia) ltac:(lia) Hcont H).
Qed.

Lemma fusedLoop_sound : forall (fuel : nat) (a b0 x : N) (rRest : list Item) (pf : Pref),
  ValidPref pf ->
  BReach (encodeMode M4 ([Ia1] ++ expandPrefAux 0 (pf_entries pf)) (Ic0 :: Iz a :: Ic0 :: Iz b0 :: Ic0 :: Iz x :: rRest))
         (fusedLoop fuel a b0 x rRest pf).
Proof.
  induction fuel as [| fuel IH]; intros a b0 x rRest pf hvp.
  - exact (BReach_refl hvp).
  - cbn [fusedLoop]. unfold fusedLoop_step.
    destruct pf as [[| [u v ds mr] ps] rem]; [exact (BReach_refl hvp) |].
    destruct (N.leb_spec 3 rem) as [Hrm3 | _]; [| cbn [andb]; exact (BReach_refl hvp)].
    destruct (N.leb_spec 8 a) as [Ha8 | _]; [| cbn [andb]; exact (BReach_refl hvp)].
    destruct (N.leb_spec 2 b0) as [Hb2 | _]; [| cbn [andb]; exact (BReach_refl hvp)].
    destruct (N.leb_spec 8 x) as [Hx8 | _]; [| cbn [andb]; exact (BReach_refl hvp)].
    cbn [andb].
    pose proof (m4_a1_shiftBumpV1_star (a := a) (b := b0) (rRest := Ic0 :: Iz x :: rRest) hvp eq_refl ltac:(cbn [pf_rem]; lia) ltac:(lia)) as [HvpS Hsb].
    destruct (fusedM4A1 128%nat (a - 2) (b0 + 2) x rRest (shiftBumpV1 (mkPref (PE u v ds mr :: ps) rem))) as [s |] eqn:Hfm;
      [| exact (BReach_refl hvp)].
    pose proof (fusedM4A1_sound 128%nat (a - 2) (b0 + 2) x rRest _ s HvpS ltac:(lia) Hfm) as Hreach.
    pose proof (BReach_trans Hsb Hreach) as Hreach0.
    destruct s as [| m' l' r0' pf' |]; try exact Hreach0.
    destruct m'; try exact Hreach0.
    destruct l' as [| y1 l1']; [exact Hreach0 |].
    destruct y1; try exact Hreach0.
    destruct l1' as [| y2 l2]; [| exact Hreach0].
    destruct r0' as [| z1 r1']; [exact Hreach0 |]. destruct z1; try exact Hreach0.
    destruct r1' as [| z2 r2']; [exact Hreach0 |]. destruct z2; try exact Hreach0.
    destruct r2' as [| z3 r3']; [exact Hreach0 |]. destruct z3; try exact Hreach0.
    destruct r3' as [| z4 r4']; [exact Hreach0 |]. destruct z4; try exact Hreach0.
    destruct r4' as [| z5 r5']; [exact Hreach0 |]. destruct z5; try exact Hreach0.
    destruct r5' as [| z6 r']; [exact Hreach0 |]. destruct z6; try exact Hreach0.
    destruct Hreach0 as [Hvp' Hst'].
    eapply BReach_trans; [exact Hst' | exact (IH n n0 n1 r' pf' Hvp')].
Qed.

(* ===== Top-Level stepFastCoreV6, stepB, runB_N, and Halting Bridge ===== *)

Lemma stepFastCoreV6_sound (m : Mode) (l r : list Item) (pf : Pref) (hvp : ValidPref pf) :
  BReach (encodeMode m (l ++ expandPrefAux 0 (pf_entries pf)) r) (stepFastCoreV6 m l r pf).
Proof.
  unfold stepFastCoreV6.
  destruct m; try exact (stepCore_sound _ l r pf hvp).
  - (* M2 *)
    destruct l as [| x1 la]; [exact (stepCore_sound M2 [] r pf hvp) |].
    destruct x1; try exact (stepCore_sound M2 _ r pf hvp).
    exact (runM2Own_sound la r pf false hvp).
  - (* M4 *)
    destruct l as [| x1 l1]; [exact (stepCore_sound M4 [] r pf hvp) |].
    destruct x1; try exact (stepCore_sound M4 _ r pf hvp).
    + (* Ia1 :: l1 *)
      destruct l1 as [| x2 l2].
      * (* [Ia1] *)
        destruct pf as [[| [u v ds mr] ps] rem]; [exact (stepCore_sound M4 [Ia1] r _ hvp) |].
        destruct (N.eqb_spec rem 0) as [-> | Hrem0].
        -- pose proof (drainPFOwn_sound r (mkPref (PE u v ds mr :: ps) 0) hvp) as Hd.
           destruct (drainPFOwn r (mkPref (PE u v ds mr :: ps) 0)) as [dr dpf did].
           destruct Hd as [Hvp1 Hst1].
           destruct did; [split; [exact Hvp1 | exact Hst1] | eapply BReach_trans; [exact Hst1 | exact (stepCore_sound M4 [Ia1] dr dpf Hvp1)]].
        -- assert (Hdrain : BReach (encodeMode M4 ([Ia1] ++ expandPrefAux 0 (PE u v ds mr :: ps)) r)
             (match drainPFOwn r (mkPref (PE u v ds mr :: ps) rem) with
              | mkDRes dr dpf did =>
                match dpf with
                | mkPref (PE u0 v0 ds0 _ :: ps1) drem =>
                  if 1 <=? drem then
                    let after_dr (r0 : list Item) :=
                      if notZHead r0 then
                        let pfR := popPrefHead ds0 ps1 in
                        runM2Own [Iz (v0 + 3); Ia1; Iz (u0 - 2); Ia1] r0 (shiftPref pfR) true
                      else if did then BSt M4 [Ia1] r0 dpf
                      else stepCore M4 [Ia1] r0 dpf in
                    match dr with
                    | Ic0 :: Iz ap0 :: Ic0 :: Iz b0 :: rRest =>
                      if 2 <=? ap0 then
                        runM2Own [Iz (b0 + 2); Ia1; Iz (ap0 - 2); Ia1] rRest (shiftBumpV1 dpf) true
                      else after_dr dr
                    | r0 => after_dr r0
                    end
                  else if did then BSt M4 [Ia1] dr dpf else stepCore M4 [Ia1] dr dpf
                | _ => if did then BSt M4 [Ia1] dr dpf else stepCore M4 [Ia1] dr dpf
                end
              end)).
           { pose proof (drainPFOwn_sound r (mkPref (PE u v ds mr :: ps) rem) hvp) as Hd.
             destruct (drainPFOwn r (mkPref (PE u v ds mr :: ps) rem)) as [dr dpf did].
             destruct Hd as [Hvp1 Hst1].
             eapply BReach_trans; [exact Hst1 |].
             assert (Hfin_d : forall r0,
               BReach (encodeMode M4 ([Ia1] ++ expandPrefAux 0 (pf_entries dpf)) r0)
                      (if did then BSt M4 [Ia1] r0 dpf else stepCore M4 [Ia1] r0 dpf)).
             { intro r0. destruct did; [exact (BReach_refl Hvp1) | exact (stepCore_sound M4 [Ia1] r0 dpf Hvp1)]. }
             destruct dpf as [[| [u0 v0 ds0 mr0] ps1] drem]; [apply Hfin_d |].
             destruct (N.leb_spec 1 drem) as [Hdrem1 | _]; [| apply Hfin_d].
             assert (Hafter : forall r0,
               BReach (encodeMode M4 ([Ia1] ++ expandPrefAux 0 (PE u0 v0 ds0 mr0 :: ps1)) r0)
                      (if notZHead r0 then
                         runM2Own [Iz (v0 + 3); Ia1; Iz (u0 - 2); Ia1] r0 (shiftPref (popPrefHead ds0 ps1)) true
                       else if did then BSt M4 [Ia1] r0 (mkPref (PE u0 v0 ds0 mr0 :: ps1) drem)
                       else stepCore M4 [Ia1] r0 (mkPref (PE u0 v0 ds0 mr0 :: ps1) drem))).
             { intro r0. destruct (notZHead r0) eqn:Hnz; [| apply Hfin_d].
               pose proof (prefJump_lemma (r := r0) Hvp1 eq_refl Hdrem1 Hnz) as [_ [_ [HvpSh Hpj]]].
               cbv zeta in HvpSh, Hpj.
               eapply BReach_trans; [exact Hpj | exact (runM2Own_sound [Iz (v0 + 3); Ia1; Iz (u0 - 2); Ia1] r0 _ true HvpSh)]. }
             destruct dr as [| a1 dr1]; [apply Hafter |]. destruct a1; try apply Hafter.
             destruct dr1 as [| a2 dr2]; [apply Hafter |]. destruct a2; try apply Hafter.
             destruct dr2 as [| a3 dr3]; [apply Hafter |]. destruct a3; try apply Hafter.
             destruct dr3 as [| a4 rRest]; [apply Hafter |]. destruct a4; try apply Hafter.
             destruct (N.leb_spec 2 n) as [Hn2 | _]; [| apply Hafter].
             pose proof (m4_a1_shiftBumpV1_star (a := n) (b := n0) (rRest := rRest) Hvp1 eq_refl Hdrem1 Hn2) as [HvpS Hsb].
             eapply BReach_trans; [exact Hsb | exact (runM2Own_sound [Iz (n0 + 2); Ia1; Iz (n - 2); Ia1] rRest _ true HvpS)]. }
           set (tryFused := if 3 <=? rem then
             match r with
             | Ic0 :: Iz a :: Ic0 :: Iz b :: Ic0 :: Iz x :: rRest =>
               if (8 <=? a) && (2 <=? b) && (8 <=? x) then
                 fusedM4A1 128%nat (a - 2) (b + 2) x rRest (shiftBumpV1 (mkPref (PE u v ds mr :: ps) rem))
               else None
             | _ => None
             end else None).
           assert (Htry : forall s, tryFused = Some s ->
             BReach (encodeMode M4 ([Ia1] ++ expandPrefAux 0 (PE u v ds mr :: ps)) r) s).
           { intros s Htf. unfold tryFused in Htf.
             destruct (N.leb_spec 3 rem) as [Hrm3 | _]; [| discriminate].
             destruct r as [| a1 r1']; [discriminate |]. destruct a1; try discriminate.
             destruct r1' as [| a2 r2']; [discriminate |]. destruct a2; try discriminate.
             destruct r2' as [| a3 r3']; [discriminate |]. destruct a3; try discriminate.
             destruct r3' as [| a4 r4']; [discriminate |]. destruct a4; try discriminate.
             destruct r4' as [| a5 r5']; [discriminate |]. destruct a5; try discriminate.
             destruct r5' as [| a6 rRest]; [discriminate |]. destruct a6; try discriminate.
             destruct (N.leb_spec 8 n) as [Ha8 | _]; [| cbn [andb] in Htf; discriminate].
             destruct (N.leb_spec 2 n0) as [Hb2 | _]; [| cbn [andb] in Htf; discriminate].
             destruct (N.leb_spec 8 n1) as [Hx8 | _]; [| cbn [andb] in Htf; discriminate].
             cbn [andb] in Htf.
             pose proof (m4_a1_shiftBumpV1_star (a := n) (b := n0) (rRest := Ic0 :: Iz n1 :: rRest) hvp eq_refl ltac:(cbn [pf_rem]; lia) ltac:(lia)) as [HvpS Hsb].
             eapply BReach_trans; [exact Hsb | exact (fusedM4A1_sound 128%nat (n - 2) (n0 + 2) n1 rRest _ s HvpS ltac:(lia) Htf)]. }
           cbv zeta. destruct tryFused as [s |] eqn:Etf; [| exact Hdrain].
           pose proof (Htry s eq_refl) as Hreach0.
           destruct s as [| m' l' r0' pf' |]; try exact Hreach0.
           destruct m'; try exact Hreach0.
           destruct l' as [| y1 l1']; [exact Hreach0 |]. destruct y1; try exact Hreach0.
           destruct l1' as [| y2 l2']; [| exact Hreach0].
           destruct r0' as [| z1 r1']; [exact Hreach0 |]. destruct z1; try exact Hreach0.
           destruct r1' as [| z2 r2']; [exact Hreach0 |]. destruct z2; try exact Hreach0.
           destruct r2' as [| z3 r3']; [exact Hreach0 |]. destruct z3; try exact Hreach0.
           destruct r3' as [| z4 r4']; [exact Hreach0 |]. destruct z4; try exact Hreach0.
           destruct r4' as [| z5 r5']; [exact Hreach0 |]. destruct z5; try exact Hreach0.
           destruct r5' as [| z6 r']; [exact Hreach0 |]. destruct z6; try exact Hreach0.
           destruct Hreach0 as [Hvp' Hst'].
           eapply BReach_trans; [exact Hst' | exact (fusedLoop_sound fuel4096 n n0 n1 r' pf' Hvp')].
      * (* Ia1 :: x2 :: l2 *)
        destruct x2; try exact (stepCore_sound M4 _ r pf hvp).
        -- eapply BReach_trans; [apply block_L_aa1 | apply (finishOwn_sound l2 _ pf hvp)].
        -- destruct l2 as [| x3 lRest]; [exact (stepCore_sound M4 _ r pf hvp) |].
           destruct x3; try exact (stepCore_sound M4 _ r pf hvp).
           eapply BReach_trans; [apply block_M4_A1C0Z | exact (runM2Own_sound (Ia1 :: Iz n :: lRest) r pf true hvp)].
        -- destruct l2 as [| x3 L2]; [exact (stepCore_sound M4 _ r pf hvp) |].
           destruct x3; try exact (stepCore_sound M4 _ r pf hvp).
           ++ eapply BReach_trans; [apply block_L_a1 | apply (finishOwn_sound L2 _ pf hvp)].
           ++ destruct (N_cases1 n0) as [-> | [d0 ->]].
              ** cbn [N.eqb]. eapply BReach_trans; [apply block_L_t0_zero | apply (finishOwn_sound L2 _ pf hvp)].
              ** rewrite N_eqb_add_pos_0, N_sub_add_cancel.
                 eapply BReach_trans; [apply block_L_t0_succ | apply (finishOwn_sound L2 _ pf hvp)].
        -- destruct (N_cases1 n) as [-> | [d0 ->]].
           ++ cbn [N.eqb]. eapply BReach_trans; [apply block_L_at0_zero | apply (finishOwn_sound l2 _ pf hvp)].
           ++ rewrite N_eqb_add_pos_0, N_sub_add_cancel.
              eapply BReach_trans; [apply block_L_at0_succ | apply (finishOwn_sound l2 _ pf hvp)].
    + (* Iz z0 :: l1 *)
      destruct l1 as [| x2 l2]; [| exact (stepCore_sound M4 _ r pf hvp)].
      destruct (N.eqb_spec n 0) as [-> | _]; [| exact (stepCore_sound M4 _ r pf hvp)].
      destruct pf as [[| e ps] rem]; [| exact (stepCore_sound M4 _ r _ hvp)].
      destruct r as [| a1 r1']; [exact (stepCore_sound M4 [Iz 0] _ _ hvp) |]. destruct a1; try exact (stepCore_sound M4 [Iz 0] _ _ hvp).
      destruct r1' as [| a2 r2']; [exact (stepCore_sound M4 [Iz 0] _ _ hvp) |]. destruct a2; try exact (stepCore_sound M4 [Iz 0] _ _ hvp).
      destruct r2' as [| a3 r3']; [exact (stepCore_sound M4 [Iz 0] _ _ hvp) |]. destruct a3; try exact (stepCore_sound M4 [Iz 0] _ _ hvp).
      destruct r3' as [| a4 rRest]; [exact (stepCore_sound M4 [Iz 0] _ _ hvp) |]. destruct a4; try exact (stepCore_sound M4 [Iz 0] _ _ hvp).
      assert (Hstep0 : encodeMode M4 [Iz 0] (Ic0 :: Iz n :: Ic0 :: Iz n0 :: rRest) -[ tm ]->*
                       encodeMode M6 [Ic0; Iz n; Ic0] (Ia1 :: Iz n0 :: rRest)).
      { eapply evstep_trans; [apply block_L_bounce | apply evstep_refl]. }
      destruct (N_cases2 n) as [-> | [-> | [a0 ->]]].
      * cbn [N.eqb app].
        eapply BReach_trans; [exact Hstep0 |].
        eapply BReach_trans; [apply block_R1_a0 | exact (runM2Own_sound [Iz (n0 + 2); It0 0] rRest _ true hvp)].
      * cbn [N.eqb Pos.eqb app].
        eapply BReach_trans; [exact Hstep0 |].
        eapply BReach_trans; [apply block_R1_a1 | exact (runM2Own_sound [Iz (n0 + 2); Ia1; Ia1] rRest _ true hvp)].
      * rewrite N_eqb_add_pos_0, N_eqb_add2_1, N_sub_add_cancel. cbn [app].
        eapply BReach_trans; [exact Hstep0 |].
        eapply BReach_trans; [apply block_R1 | exact (runM2Own_sound [Iz (n0 + 2); Ia1; Iz a0; Ia1] rRest _ true hvp)].
    + (* It0 d :: l1 *)
      destruct (N_cases2 n) as [-> | [-> | [d0 ->]]].
      * cbn [N.eqb]. eapply BReach_trans; [apply block_L_t0_0 | apply (finishOwn_sound l1 _ pf hvp)].
      * cbn [N.eqb Pos.eqb]. eapply BReach_trans; [apply block_L_t0_1 | apply (finishOwn_sound l1 _ pf hvp)].
      * rewrite N_eqb_add_pos_0, N_eqb_add2_1, N_sub_add_cancel.
        eapply BReach_trans; [apply block_L_t0_s | apply (finishOwn_sound l1 _ pf hvp)].
Qed.

Definition BStateHalts (s : BState) : Prop :=
  match s with
  | BInit0 => halts tm c0
  | BSt m l r pf => ValidPref pf -> halts tm (encodeMode m (l ++ expandPrefAux 0 (pf_entries pf)) r)
  | BHalt => True
  end.

Lemma halts_of_BReach {c : Q * tape} {s : BState} (hr : BReach c s) (hh : BStateHalts s) :
  halts tm c.
Proof.
  destruct s as [| m l r pf |]; simpl in *.
  - contradiction.
  - destruct hr as [Hvp Hst]. eapply halts_evstep; [exact (hh Hvp) | exact Hst].
  - exact hr.
Qed.

Lemma stepB_sound (s : BState) : BStateHalts (stepB s) -> BStateHalts s.
Proof.
  destruct s as [| m l r pf |]; simpl; intro H.
  - eapply halts_evstep; [exact (H validPref_empty) | exact step_init0].
  - intro hvp. exact (halts_of_BReach (stepFastCoreV6_sound m l r pf hvp) H).
  - exact I.
Qed.

Lemma iter_pos_sound (p : positive) : forall s,
  BStateHalts (iter_pos stepB p s) -> BStateHalts s.
Proof.
  induction p as [p IH | p IH |]; intros s H; cbn [iter_pos] in H;
    [apply IH, IH, stepB_sound, H | apply IH, IH, H | apply stepB_sound, H].
Qed.

Lemma runB_N_sound (n : N) (s : BState) :
  BStateHalts (runB_N n s) -> BStateHalts s.
Proof.
  destruct n as [| p]; [exact (fun h => h) | apply iter_pos_sound].
Qed.

Lemma halt_of_runB_N (n : N) (H : is_halt_bstate (runB_N n BInit0) = true) :
  halts tm c0.
Proof.
  apply (runB_N_sound n BInit0).
  destruct (runB_N n BInit0); [discriminate | discriminate | exact I].
Qed.

Lemma trace_halts : is_halt_bstate (runB_N 1736693%N BInit0) = true.
Proof.
  vm_cast_no_check (eq_refl true).
Qed.

Theorem halt : halts tm c0.
Proof.
  exact (halt_of_runB_N 1736693%N trace_halts).
Qed.

End Internal.

Definition tm : TM := TM_from_str "1RB0LA_0LC0RD_0RE1LA_0RC1LB_1LE0LF_1RD---".

Theorem halt : halts tm c0.
Proof.
  exact Internal.halt.
Qed.
