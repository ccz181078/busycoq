(** * F03 pair: definitions

    Port of the word-run reduction of Google DeepMind's formal-conjectures
    style "cryptids" proof (PR 61, file
    BusyBeaver/BB6/Accelerations/WordRunReduction/
    M_1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0RBHHH.lean, Apache 2.0):
    the abstract system [stepMacro1] and its closed invariant [valid].
    The recursive validity checks use explicit fuel. *)

From BusyCoq Require Import Individual62.
Require Import List Lia PeanoNat Bool String.
Import ListNotations.

Module F03D.

Inductive mode := BR | CL | ER | FR.
Inductive tokL := O1 | O01.
Inductive tokR := W001 | Z00 | W01 | D011 | D0011.

Record sys := mk { md : mode; LL : list (tokL * nat); RR : list (tokR * nat) }.

Local Open Scope nat_scope.

(** ** Stack primitives *)

Definition pushO1 (n:nat) (L:list (tokL*nat)) :=
  match L with
  | (O1, d) :: rest => (O1, d + n + 1) :: rest
  | _ => (O1, n) :: L
  end.

Definition pushO01 (n:nat) (L:list (tokL*nat)) :=
  match L with
  | (O01, d) :: rest => (O01, d + n + 1) :: rest
  | _ => (O01, n) :: L
  end.

Definition pushW001 (n:nat) (R:list (tokR*nat)) :=
  match R with
  | (W001, d) :: rest => (W001, d + n + 1) :: rest
  | _ => (W001, n) :: R
  end.

Definition pushO01Cnt (k:nat) (L:list (tokL*nat)) :=
  match k with 0 => L | S k => pushO01 k L end.

Definition peelO1 (d:nat) (rest:list (tokL*nat)) :=
  match d with 0 => rest | S d => (O1, d) :: rest end.

Definition peelO01 (d:nat) (rest:list (tokL*nat)) :=
  match d with 0 => rest | S d => (O01, d) :: rest end.

Definition pushZeroFromO1 (L:list (tokL*nat)) :=
  match L with
  | [] => []
  | (_, d) :: rest => pushO01 0 (peelO1 d rest)
  end.

Definition peelW001 (d:nat) (rest:list (tokR*nat)) :=
  match d with 0 => rest | S d => (W001, d) :: rest end.

Fixpoint prependZ00 (q:nat) (R:list (tokR*nat)) :=
  match q with 0 => R | S q => (Z00, 0) :: prependZ00 q R end.

Fixpoint bumpZeroR (R:list (tokR*nat)) : list (tokR*nat) :=
  match R with
  | [] => []
  | (Z00, _) :: rest => (Z00, 0) :: bumpZeroR rest
  | (W01, _) :: rest => pushW001 0 rest
  | (W001, d) :: rest => (Z00, 0) :: (W01, 0) :: peelW001 d rest
  | (D011, _) :: rest => (D0011, 0) :: rest
  | (D0011, _) :: rest => (Z00, 0) :: (D011, 0) :: rest
  end.

Definition pushZerosR (cnt:nat) (R:list (tokR*nat)) :=
  prependZ00 (cnt / 2) (if cnt mod 2 =? 1 then bumpZeroR R else R).

Definition peelZeroR (R:list (tokR*nat)) : nat * list (tokR*nat) :=
  match R with
  | [] => (0, [])
  | (Z00, _) :: rest => (0, bumpZeroR rest)
  | (W001, d) :: rest => (0, (W01, 0) :: peelW001 d rest)
  | (D0011, _) :: rest => (0, (D011, 0) :: rest)
  | (W01, _) :: rest => (1, rest)
  | (D011, _) :: rest => (2, rest)
  end.

Definition finishOnesB (LB:list (tokL*nat)) (tot:nat) (Rs:list (tokR*nat)) : sys :=
  if tot =? 0 then mk BR LB Rs
  else
    let Lc := pushO01Cnt (tot / 2) LB in
    if tot mod 2 =? 0 then mk BR Lc Rs
    else mk ER (pushO1 0 Lc) Rs.

Definition bounceTailB (tailL:list (tokL*nat)) (r_ones extra:nat) (Rs:list (tokR*nat)) : option sys :=
  let tot := r_ones + extra in
  match tailL with
  | [] => Some (finishOnesB [(O01, 0); (O1, 0)] (tot - 1) Rs)
  | (O01, d2) :: r2 =>
      let tail2 := peelO01 d2 r2 in
      Some (finishOnesB (pushZeroFromO1 (pushO1 2 tail2)) (tot - 1) Rs)
  | (O1, _) :: _ => None
  end.

Definition stepClO01 (L:list (tokL*nat)) (R:list (tokR*nat)) : option sys :=
  match L with
  | (O01, d) :: rest =>
      let tail1 := peelO01 d rest in
      match tail1 with
      | (O1, d2) :: r2 => bounceTailB r2 (d2 + 2) 0 R
      | _ => bounceTailB tail1 1 0 R
      end
  | _ => None
  end.

Definition stepBrO01 (L:list (tokL*nat)) (R:list (tokR*nat)) : option sys :=
  match L with
  | (O01, d) :: rest =>
      let '(extra, Rs) := peelZeroR R in
      match d, rest with
      | 0, (O1, d2) :: r2 => bounceTailB r2 (d2 + 3) extra Rs
      | _, _ => bounceTailB (peelO01 d rest) 2 extra Rs
      end
  | _ => None
  end.

Definition stepClChain (L:list (tokL*nat)) (R:list (tokR*nat)) : option sys :=
  match stepClO01 L R with
  | Some s1 =>
      match md s1, LL s1 with
      | BR, (O01, _) :: _ =>
          if fst (peelZeroR (RR s1)) =? 0 then stepBrO01 (LL s1) (RR s1) else Some s1
      | _, _ => Some s1
      end
  | None => None
  end.

Definition stepMacro1 (s:sys) : option sys :=
  match md s with
  | ER =>
      match RR s with
      | [] => Some (mk BR (pushO1 1 (LL s)) [])
      | (W001, d) :: rest => Some (mk ER (pushO1 (3 * d + 2) (LL s)) rest)
      | (Z00, _) :: rest =>
          match LL s with
          | (O1, dL) :: xs =>
              match xs with
              | (O01, _) :: _ =>
                  let '(ex1, Rs1) := peelZeroR rest in
                  if ex1 =? 0 then
                    stepClChain xs (pushZerosR (dL + 2) ((W01, 0) :: Rs1))
                  else if ex1 =? 1 then
                    Some (mk CL xs (pushZerosR (dL + 2) ((D011, 0) :: Rs1)))
                  else None
              | _ => None
              end
          | _ => None
          end
      | (D0011, _) :: rest => Some (mk BR (pushZeroFromO1 (pushO1 2 (LL s))) rest)
      | (W01, _) :: rest => Some (mk FR (pushO01 0 (LL s)) rest)
      | (D011, _) :: _ => None
      end
  | BR =>
      match LL s with
      | [] => None
      | (O1, d) :: xs =>
          let '(extra, Rs) := peelZeroR (RR s) in
          if extra =? 0 then
            Some (mk CL xs (pushZerosR d ((W01, 0) :: Rs)))
          else if extra =? 1 then
            Some (mk CL xs (pushZerosR d ((D011, 0) :: Rs)))
          else None
      | (O01, _) :: _ => stepBrO01 (LL s) (RR s)
      end
  | CL =>
      match LL s with
      | (O01, _) :: _ => stepClChain (LL s) (RR s)
      | _ => None
      end
  | FR =>
      match LL s with
      | (O01, 0) :: (O1, d1) :: sl =>
          let '(ex1, Rs) := peelZeroR (RR s) in
          if ex1 =? 0 then
            let '(ex2, Rs2) := peelZeroR Rs in
            Some (finishOnesB (pushZeroFromO1 (pushO1 2 ((O1, d1) :: sl))) ex2 Rs2)
          else None
      | _ => None
      end
  end.

(** ** The invariant *)

Fixpoint all2R (R:list (tokR*nat)) : bool :=
  match R with
  | [] => true
  | (W001, _) :: r1 => all2R r1
  | (Z00, _) :: (Z00, _) :: (W01, _) :: r3 => all2R r3
  | (Z00, _) :: (Z00, _) :: (Z00, _) :: (W001, _) :: r4 => all2R r4
  | (Z00, _) :: (Z00, _) :: (Z00, _) :: (((Z00, _) :: _) as r4) => all2R r4
  | _ => false
  end.

Fixpoint kAfterAll2 (k:nat) (R:list (tokR*nat)) : nat :=
  match R with
  | [] => k
  | (W001, d) :: r1 => kAfterAll2 (k + d + 1) r1
  | (Z00, _) :: (Z00, _) :: (W01, _) :: r3 => kAfterAll2 (k + 2) r3
  | (Z00, _) :: (Z00, _) :: (Z00, _) :: (W001, d3) :: r4 => kAfterAll2 (k + d3 + 3) r4
  | (Z00, _) :: (Z00, _) :: (Z00, _) :: (((Z00, _) :: _) as r4) => kAfterAll2 (k + 2) r4
  | _ => k
  end.

Fixpoint dropAll2 (k:nat) (R:list (tokR*nat)) : nat :=
  match R with
  | [] => 0
  | (W001, d) :: r1 => dropAll2 (k + d + 1) r1
  | (Z00, _) :: (Z00, _) :: (W01, _) :: r3 => 4 * 2 ^ k + dropAll2 (k + 2) r3
  | (Z00, _) :: (Z00, _) :: (Z00, _) :: (W001, d3) :: r4 => 12 * 2 ^ k + dropAll2 (k + d3 + 3) r4
  | (Z00, _) :: (Z00, _) :: (Z00, _) :: (((Z00, _) :: _) as r4) => 12 * 2 ^ k + dropAll2 (k + 2) r4
  | _ => 0
  end.

Definition okAll2Core (k c b:nat) (R:list (tokR*nat)) : bool :=
  (2 * kAfterAll2 k R + 3 <=? b) && (dropAll2 k R <? c) &&
  (c + 4 * 2 ^ kAfterAll2 k R <=? dropAll2 k R + 2 * 2 ^ ((b - 1) / 2)).

Fixpoint okBrNormal (n:nat) (c b:nat) (R:list (tokR*nat)) (ar:bool) {struct n} : bool :=
  match n with 0 => false | S n =>
  (3 <=? c) &&
  match R with
  | [] => okAll2Core 0 (c - 2) b []
  | _ =>
      let p := peelZeroR R in
      if fst p =? 0 then okEr n 0 (c - 2) b (snd p) ar
      else if fst p =? 1 then okBrNormal n (2 * c - 3) (b + 2) (snd p) ar
      else false
  end end

with okBrEp (n:nat) (j c_sub b_sub:nat) (R:list (tokR*nat)) (ar:bool) {struct n} : bool :=
  match n with 0 => false | S n =>
  let c_grow := 2 ^ (j + 2) * c_sub - 1 in
  let b_after := b_sub + 2 * j + 4 in
  match R with
  | [] => okBrNormal n c_grow b_after [] ar
  | _ =>
      let p := peelZeroR R in
      if fst p =? 0 then okBrNormal n c_grow b_after (snd p) ar
      else if fst p =? 1 then okEr n 0 c_grow b_after (snd p) ar
      else false
  end end

with okErEp (n:nat) (k_er j cs bs:nat) (R:list (tokR*nat)) (ar:bool) {struct n} : bool :=
  match n with 0 => false | S n =>
  let cg := 2 ^ (j + 1) * cs - 1 in
  let ba := bs + 2 * j + 2 in
  match R with
  | [] => okEr n 0 cg ba (pushZerosR (3 * k_er + 2) [(W01, 0)]) ar
  | (W001, d0) :: rest => okErEp n (k_er + d0 + 1) j cs bs rest ar
  | (D011, _) :: _ => true
  | (Z00, _) :: ((_ :: _) as gs) =>
      let p := peelZeroR gs in
      if fst p =? 0 then okEr n 0 cg ba (pushZerosR (3 * k_er + 2) ((W01, 0) :: snd p)) ar
      else if fst p =? 1 then okEr n 0 cg ba (pushZerosR (3 * k_er + 2) ((D011, 0) :: snd p)) ar
      else false
  | _ => false
  end end

with okFr (n:nat) (k_fr c b:nat) (R:list (tokR*nat)) (ar:bool) {struct n} : bool :=
  match n with 0 => false | S n =>
  if c =? 0 then false
  else
    match R with
    | [] => okD0011 n k_fr c b [] ar
    | _ =>
        let p1 := peelZeroR R in
        if negb (fst p1 =? 0) then false
        else
          let p2 := peelZeroR (snd p1) in
          if fst p2 =? 0 then okD0011 n k_fr c b (snd p2) ar
          else if fst p2 =? 1 then
            if k_fr mod 2 =? 0 then okErEp n 0 (3 * (k_fr / 2) + 1) c b (snd p2) ar
            else okEr n 0 (2 ^ (3 * (k_fr / 2) + 4) * c + 1) (b + 3 * k_fr + 5) (snd p2) ar
          else false
    end end

with okD0011 (n:nat) (k c b:nat) (rest:list (tokR*nat)) (ar:bool) {struct n} : bool :=
  match n with 0 => false | S n =>
  if k mod 2 =? 0 then okBrEp n (3 * (k / 2) + 1) c b rest ar
  else okBrNormal n (2 ^ (3 * (k / 2) + 4) * c + 1) (b + 3 * k + 5) rest ar
  end

with okEr (n:nat) (k c b:nat) (R:list (tokR*nat)) (ar:bool) {struct n} : bool :=
  match n with 0 => false | S n =>
  match R with
  | [] => okAll2Core k c b []
  | (W001, d0) :: rest => okEr n (k + d0 + 1) c b rest ar
  | (W01, _) :: rest => (1 <=? c) && (2 * k + 3 <=? b) && okFr n k c b rest ar
  | (D0011, _) :: rest => (1 <=? c) && (2 * k + 3 <=? b) && okD0011 n k c b rest ar
  | (D011, _) :: _ => true
  | (Z00, d0) :: rest =>
      match rest with
      | [] => false
      | _ :: _ =>
          if all2R R && (dropAll2 k R <? c) then okAll2Core k c b R
          else if (c =? 1) || (c =? 3) then
            if ar then
              let p := peelZeroR rest in
              if fst p =? 0 then okClXs n c b (pushZerosR (3 * k + 2) ((W01, 0) :: snd p)) false
              else if fst p =? 1 then okClXs n c b (pushZerosR (3 * k + 2) ((D011, 0) :: snd p)) false
              else false
            else false
          else if (5 <=? c) && (2 * k + 3 <=? b) then
            let p := peelZeroR rest in
            if fst p =? 0 then okEr n 0 (c - 4) b (pushZerosR (3 * k + 1) ((W01, 0) :: snd p)) ar
            else if fst p =? 1 then okEr n 0 (c - 4) b (pushZerosR (3 * k + 1) ((D011, 0) :: snd p)) ar
            else false
          else false
      end
  end end

with okClXs (n:nat) (c b:nat) (R:list (tokR*nat)) (ar:bool) {struct n} : bool :=
  match n with 0 => false | S n =>
  match R with
  | [] => false
  | _ =>
      let p := peelZeroR R in
      if negb (fst p =? 0) then false
      else if c =? 1 then
        let j := (b - 3) / 2 in
        okEr n 0 (2 ^ (j + 1) - 1) b R ar
      else if c =? 3 then
        let j := (b - 5) / 2 in
        okBrNormal n (2 ^ (j + 3) - 1) (b + 2) (snd p) ar
      else if 5 <=? c then okEr n 0 (c - 4) b (snd p) ar
      else false
  end end.

Fixpoint compSl (L:list (tokL*nat)) : nat :=
  match L with
  | [] => 0
  | [(O1, _)] => 0
  | (O01, d) :: rest => 2 ^ (d + 1) * (compSl rest + 1) - 1
  | (O1, d) :: rest => 2 ^ ((d + 1) / 2) * compSl rest
  end.

Fixpoint validSlTail (L:list (tokL*nat)) : bool :=
  match L with
  | [(O1, d)] => d mod 2 =? 0
  | (O1, d) :: ((_ :: _) as rest) => (d mod 2 =? 1) && validSlTail rest
  | (O01, _) :: ((_ :: _) as rest) => validSlTail rest
  | _ => false
  end.

Definition frameLenL (f:tokL*nat) : nat :=
  match f with (O1, d) => d + 1 | (O01, d) => 2 * (d + 1) end.

Fixpoint lenL (L:list (tokL*nat)) : nat :=
  match L with [] => 0 | f :: rest => frameLenL f + lenL rest end.

Definition validSlStruct (sl:list (tokL*nat)) : bool :=
  match sl with
  | (O01, _) :: ((_ :: _) as rest) => validSlTail rest && (7 <=? lenL sl)
  | _ => false
  end.

Definition isEpL (L:list (tokL*nat)) : bool :=
  match L with
  | (O01, 0) :: (O1, d1) :: _ :: _ => d1 mod 2 =? 0
  | _ => false
  end.

Definition modeBR (m:mode) := match m with BR => true | _ => false end.

(** [validStateBool] with fuel [n] for the recursive checks. *)
Definition validStateBool (n:nat) (m:mode) (L:list (tokL*nat)) (R:list (tokR*nat)) : bool :=
  match L with
  | [] => false
  | [_] => false
  | (O1, d0) :: xs =>
      if isEpL xs then
        match xs with
        | (O01, 0) :: (O1, d1) :: ((_ :: _) as sl) =>
            let j := d1 / 2 in
            if negb (validSlStruct sl) || negb (1 <=? j) then false
            else
              match m with
              | ER => (d0 mod 3 =? 0) && okErEp n (d0 / 3) j (compSl sl) (lenL sl) R true
              | BR =>
                  (d0 mod 3 =? 2) &&
                  match R with [] =>
                    okEr n 0 (2 ^ (j + 1) * compSl sl - 1) (lenL sl + 2 * j + 2)
                      (pushZerosR d0 [(W01, 0)]) true
                  | _ => false end
              | _ => false
              end
        | _ => false
        end
      else if negb (validSlStruct xs) then false
      else
        let c := compSl xs in
        let b := lenL xs in
        match m with
        | ER => (d0 mod 3 =? 0) && okEr n (d0 / 3) c b R true
        | BR =>
            (d0 mod 3 =? 2) &&
            match R with [] => okClXs n c b (pushZerosR d0 [(W01, 0)]) true | _ => false end
        | FR => false
        | CL => false
        end
  | (O01, d0) :: ((f1 :: rest) as xs) =>
      match m with
      | FR =>
          match d0, f1, rest with
          | 0, (O1, d1), ((_ :: _) as sl) =>
              if isEpL sl || negb (validSlStruct sl) then false
              else (d1 mod 3 =? 0) && okFr n (d1 / 3) (compSl sl) (lenL sl) R true
          | _, _, _ => false
          end
      | ER => false
      | _ =>
          if isEpL L then
            match m, f1, rest with
            | BR, (O1, d1), ((_ :: _) as sl) =>
                validSlStruct sl && okBrEp n (d1 / 2) (compSl sl) (lenL sl) R true
            | CL, (O1, d1), ((_ :: _) as sl) =>
                let j := d1 / 2 in
                validSlStruct sl && (1 <=? j) &&
                  okEr n 0 (2 ^ (j + 1) * compSl sl - 1) (lenL sl + 2 * j + 2) R true
            | _, _, _ => false
            end
          else if negb (validSlStruct L) then false
          else
            let c := compSl L in
            let b := lenL L in
            match m with
            | BR =>
                if c =? 1 then
                  match f1 with
                  | (O1, d1) => okBrEp n (d1 / 2) 1 1 R true
                  | _ => false
                  end
                else okBrNormal n c b R true
            | CL => okClXs n c b R true
            | _ => false
            end
      end
  end.

(** Frame discipline on the right stack: only [W001] carries a count, two
    [W001] frames are never adjacent, and the last frame is not [Z00]. *)
Fixpoint mergedR (R:list (tokR*nat)) : Prop :=
  match R with
  | [] => True
  | [(t, d)] => t <> W001 -> d = 0
  | (t1, d1) :: (((t2, _) :: _) as rest) =>
      (t1 <> W001 -> d1 = 0) /\ (t1 = W001 -> t2 <> W001) /\ mergedR rest
  end.

Fixpoint anchoredR (R:list (tokR*nat)) : Prop :=
  match R with
  | [] => True
  | [(t, _)] => t <> Z00
  | _ :: rest => anchoredR rest
  end.

Fixpoint mergedL (L:list (tokL*nat)) : Prop :=
  match L with
  | [] => True
  | [_] => True
  | (t1, _) :: (((t2, _) :: _) as rest) => t1 <> t2 /\ mergedL rest
  end.

Definition valid (s:sys) : Prop :=
  mergedL (LL s) /\ mergedR (RR s) /\ anchoredR (RR s) /\
  exists n, validStateBool n (md s) (LL s) (RR s) = true.

(** ** Reading a system state as a configuration *)

Fixpoint eL (L:list (tokL*nat)) : side :=
  match L with
  | [] => const S0
  | (O1, d) :: rest => [S1] ^^ S d *> eL rest
  | (O01, d) :: rest => [S0; S1] ^^ S d *> eL rest
  end.

Definition wordR (t:tokR) : list Sym :=
  match t with
  | W001 => [S0; S0; S1]
  | Z00 => [S0; S0]
  | W01 => [S0; S1]
  | D011 => [S0; S1; S1]
  | D0011 => [S0; S0; S1; S1]
  end.

Fixpoint eR (R:list (tokR*nat)) : side :=
  match R with
  | [] => const S0
  | (W001, d) :: rest => wordR W001 ^^ S d *> eR rest
  | (t, _) :: rest => wordR t *> eR rest
  end.

Definition to_config (s:sys) : Q * tape :=
  match md s with
  | CL => eL (LL s) <{{C}} eR (RR s)
  | BR => eL (LL s) {{B}}> eR (RR s)
  | ER => eL (LL s) {{E}}> eR (RR s)
  | FR => eL (LL s) {{F}}> eR (RR s)
  end.

Definition s0 : sys := mk BR [(O01, 2); (O1, 0)] [(W001, 0)].

End F03D.
