From BusyCoq Require Import Individual62.
From Coq Require Import Bool List Lists.Streams PeanoNat NArith PArith ZArith Lia String.
Import ListNotations.

Module Internal.

Set Default Goal Selector "!".
Local Close Scope sym_scope.
Local Open Scope list_scope.
Local Open Scope bool_scope.
Local Open Scope N_scope.

Definition target_tm : TM := TM_from_str "1RB0LB_1LC1RE_1LA1LD_0RB1LF_1LA0RC_---1LC".
Arguments target_tm _ : simpl never.

Definition statePerm (q : Q) : Q :=
  match q with A => B | B => C | C => A | D => E | E => D | F => F end.
Definition statePermInv (q : Q) : Q :=
  match q with A => C | B => A | C => B | D => E | E => D | F => F end.
Definition flipDir (d : dir) : dir :=
  match d with L => R | R => L end.

Definition tm (qs : Q * Sym) : option (Sym * dir * Q) :=
  match target_tm (statePerm (fst qs), snd qs) with
  | None => None
  | Some (s', d', q') => Some (s', flipDir d', statePermInv q')
  end.
Arguments tm _ : simpl never.

(* ========================================================================== *)
(* Part 0: Core Types, Binary N/Z Symbolic Engine, Checkers, & Specifications *)
(* ========================================================================== *)


(* -------------------------------------------------------------------------- *)
(* 0.1. Concrete Compressed Tape Tokens & Raw State                           *)
(* -------------------------------------------------------------------------- *)

Inductive VTok : Type :=
  | VZ0
  | VD2
  | VP20 (k : N).

Inductive RawState : Type :=
  | REra (head4 : bool) (ts : list VTok) (end3 : bool).

Definition rawStart : RawState := REra false [] false.

Definition push0 (ts : list VTok) : list VTok := VZ0 :: ts.

Definition pushP20 (k : N) (ts : list VTok) : list VTok :=
  match ts with
  | VP20 m :: rest => VP20 (k + 1 + m) :: rest
  | _ => VP20 k :: ts
  end.

Definition optPushP20 (n : N) (ts : list VTok) : list VTok :=
  if n =? 0 then ts else pushP20 (n - 1) ts.

Definition push2 (ts : list VTok) : list VTok :=
  match ts with
  | VZ0 :: rest => pushP20 0 rest
  | _ => VD2 :: ts
  end.

Inductive TailRes : Type :=
  | TRNone
  | TROk (cf : bool) (Y : list VTok) (e3' : bool).

Fixpoint stepTailVAux (pendingD2 : bool) (ts : list VTok) (e3 : bool) : TailRes :=
  match pendingD2, ts with
  | false, [] =>
      if e3 then TROk true [VP20 0] false
      else TROk false [] true
  | false, VZ0 :: rest =>
      TROk false (push2 rest) e3
  | false, VP20 k :: rest =>
      match stepTailVAux false rest e3 with
      | TRNone => TRNone
      | TROk cf Y e3' => TROk cf (pushP20 k Y) e3'
      end
  | false, VD2 :: rest =>
      stepTailVAux true rest e3
  | true, [] =>
      if e3 then TROk true [VP20 0; VZ0] true
      else TRNone
  | true, VZ0 :: rest2 =>
      match stepTailVAux false rest2 e3 with
      | TRNone => TRNone
      | TROk cf Y e3' => TROk cf (pushP20 0 Y) e3'
      end
  | true, VD2 :: rest2 =>
      match stepTailVAux false rest2 e3 with
      | TRNone => TRNone
      | TROk cf Y e3' => TROk cf (pushP20 0 (push0 Y)) e3'
      end
  | true, VP20 m :: rest2 =>
      let tailAfter0 := if m =? 0 then rest2 else pushP20 (m - 1) rest2 in
      let Y := push2 tailAfter0 in
      TROk false (pushP20 0 (push0 Y)) e3
  end.

Definition stepTailV (ts : list VTok) (e3 : bool) : TailRes :=
  stepTailVAux false ts e3.

Definition stepEraV (head4 : bool) (ts : list VTok) (e3 : bool) : option RawState :=
  match stepTailV ts e3 with
  | TROk cf Y e3' =>
      Some (REra cf (if head4 then push0 Y else Y) e3')
  | TRNone => None
  end.

(* -------------------------------------------------------------------------- *)
(* 0.2. Odometer, 6-Cycle, Fast-Roll, and X3 Concrete Specification Helpers   *)
(* -------------------------------------------------------------------------- *)

Inductive Sep4 : Type :=
  | S0_sep
  | S1_sep
  | S2_sep
  | S3_sep.

Definition sepDigits (s : Sep4) : list N :=
  match s with
  | S0_sep => [0]
  | S1_sep => [2]
  | S2_sep => [0; 2]
  | S3_sep => [2; 2]
  end.

Fixpoint subDeltaRev (p : N) (l : list N) : list N :=
  match l with
  | [] => []
  | [a] => [a + 2 * p]
  | a :: rest => (a - 2 * p) :: subDeltaRev (4 * p) rest
  end.

Definition applyDeltaRev (l : list N) : list N :=
  match l with
  | [] => []
  | [a0] => [a0]
  | a :: rest => (a - 1) :: subDeltaRev 1 rest
  end.

Fixpoint guardMulRev (c p : N) (l : list N) : bool :=
  match l with
  | [] => false
  | [_] => true
  | a :: rest => (2 * c * p + 1 <=? a) && guardMulRev c (4 * p) rest
  end.

Definition guardCycleRev (l : list N) : bool :=
  match l with
  | [] => false
  | [_] => true
  | a :: rest => (1 <=? a) && guardMulRev 1 1 rest
  end.

Definition incHeadRev (l : list N) : list N :=
  match l with
  | [] => []
  | a :: rest => (a + 1) :: rest
  end.

Definition apply6DeltaRev (q : N) (l : list N) : list N :=
  match l with
  | [] => []
  | [a0] => [a0 + 3 * q]
  | a :: rest => (a - 3 * q) :: subDeltaRev (6 * q) rest
  end.

Fixpoint rebuildZeroChain (l : list N) (tail : list VTok) : list VTok :=
  match l with
  | [] => tail
  | [a] => optPushP20 a tail
  | a :: rest => rebuildZeroChain rest (VZ0 :: optPushP20 a tail)
  end.

(* Streamlined FastRollAcc keeping only state fields needed for soundness *)
Record FastRollAcc : Type := mkFastRollAcc {
  fra_hasInner : bool;
  fra_hasCap : bool;
  fra_cap : N;
  fra_top : N;
  fra_ops : list (N * N)
}.

Definition initFastRollAcc (a0 : N) : FastRollAcc :=
  mkFastRollAcc false false 0 a0 [].

Definition stepFastRollAcc (acc : FastRollAcc) (sep : Sep4) (aNext : N) : option FastRollAcc :=
  let ok :=
    match sep with
    | S3_sep => (1 <=? aNext)
    | S2_sep => (1 <=? aNext) && (negb (fra_hasInner acc) || ((1 <=? fra_top acc) && (negb (fra_hasCap acc) || (1 <=? fra_cap acc))))
    | S1_sep => (2 <=? aNext) && (negb (fra_hasInner acc) || ((1 <=? fra_top acc) && (negb (fra_hasCap acc) || (2 <=? fra_cap acc))))
    | S0_sep => (2 <=? aNext) && (negb (fra_hasInner acc) || ((2 <=? fra_top acc) && (negb (fra_hasCap acc) || (3 <=? fra_cap acc))))
    end in
  if negb ok then None
  else
    let '(topAfter, aOut, cCyc) :=
      match sep with
      | S3_sep => (fra_top acc + 1, aNext, 0)
      | S2_sep => (if fra_hasInner acc then fra_top acc else fra_top acc + 1, aNext, 1)
      | S1_sep => (if fra_hasInner acc then fra_top acc else fra_top acc + 2, aNext - 1, 2)
      | S0_sep => (if fra_hasInner acc then fra_top acc - 1 else fra_top acc + 2, aNext - 1, 3)
      end in
    let capNext :=
      if negb (fra_hasInner acc) then 0
      else
        let capTop := if topAfter <? 1 then 0 else (topAfter - 1) / 2 in
        if negb (fra_hasCap acc) then capTop else N.min ((fra_cap acc - cCyc) / 4) capTop in
    Some (mkFastRollAcc true (fra_hasInner acc) capNext aOut ((topAfter, cCyc) :: fra_ops acc)).

Fixpoint runFastRollSteps (acc : FastRollAcc) (steps : list (Sep4 * N)) : option FastRollAcc :=
  match steps with
  | [] => Some acc
  | (sep, aNext) :: rest =>
      match stepFastRollAcc acc sep aNext with
      | None => None
      | Some acc' => runFastRollSteps acc' rest
      end
  end.

Fixpoint rebuildFastRoll (ops : list (N * N)) (cAcc : N) (tail : list VTok) : list VTok :=
  match ops with
  | [] => tail
  | [(v0, _)] => optPushP20 (v0 + 2 * cAcc) tail
  | (vj, cj) :: rest =>
      rebuildFastRoll rest (4 * cAcc + cj) (VZ0 :: optPushP20 (vj - 2 * cAcc) tail)
  end.

Definition tryRollFastLeaf (acc : FastRollAcc) (cur : list VTok) (e3 : bool) : option RawState :=
  if negb (fra_hasInner acc) then None
  else
    match stepTailV cur e3 with
    | TRNone => None
    | TROk cfX Y e3' =>
        Some (REra cfX (rebuildFastRoll (fra_ops acc) 0 (VZ0 :: optPushP20 (fra_top acc) Y)) e3')
    end.

Definition x3Pow4Half (m : N) : N := 2 * (4 ^ (m - 1)).

Definition x3Dxh (p4h : N) : N := 24537 * p4h + 1725583.

Fixpoint subX3Rev (scale : N) (l : list N) : list N :=
  match l with
  | [] => []
  | a :: rest => (a - scale) :: subX3Rev (4 * scale) rest
  end.

Fixpoint rebuildX3TailAux (l : list N) (tail : list VTok) : list VTok :=
  match l with
  | [] => tail
  | [b1] => VZ0 :: VD2 :: optPushP20 b1 tail
  | [b2; b1] => VZ0 :: VD2 :: optPushP20 b1 (VD2 :: optPushP20 b2 tail)
  | a :: rest => rebuildX3TailAux rest (VZ0 :: optPushP20 a tail)
  end.

Definition rebuildX3State (xOut : N) (revBOut : list N) : list VTok :=
  optPushP20 xOut (VD2 :: VP20 0 :: VD2 :: VP20 0 :: rebuildX3TailAux revBOut [VZ0]).

(* -------------------------------------------------------------------------- *)
(* 0.3. Tape Encoding into BusyCoq Configurations                             *)
(* -------------------------------------------------------------------------- *)

Definition rep20 (n : N) (acc : list N) : list N :=
  N.iter n (fun r => 2 :: 0 :: r) acc.

Fixpoint expandV (ts : list VTok) (e3 : bool) : list N :=
  match ts with
  | [] => if e3 then [3] else []
  | VZ0 :: rest => 0 :: expandV rest e3
  | VD2 :: rest => 2 :: expandV rest e3
  | VP20 k :: rest => rep20 (k + 1) (expandV rest e3)
  end.

Fixpoint encSepRev (revP : list (N * Sep4)) (aEnd : N) (tail : list N) : list N :=
  match revP with
  | [] => rep20 aEnd tail
  | (aPrev, dPrev) :: restP => encSepRev restP aPrev (sepDigits dPrev ++ rep20 aEnd tail)
  end.

Fixpoint encSepChainAux (revP : list (N * Sep4)) (aCur : N) (steps : list (Sep4 * N)) (tail : list N) : list N :=
  match steps with
  | [] => encSepRev revP aCur tail
  | (sep, aNext) :: rest => encSepChainAux ((aCur, sep) :: revP) aNext rest tail
  end.

Definition encSepChain (a0 : N) (steps : list (Sep4 * N)) (tail : list N) : list N :=
  encSepChainAux [] a0 steps tail.

Definition repSymN (b : Sym) (n : N) (s : side) : side :=
  N.iter n (fun r => b >> r) s.

Fixpoint encLeft1 (L : list N) : side :=
  match L with
  | [] => const S0
  | a :: Lrest => repSymN S1 (a + 1) (S0 >> encLeft1 Lrest)
  end.

Fixpoint encRight1 (R : list N) : side :=
  match R with
  | [] => const S0
  | d :: Rrest => repSymN S1 (d + 1) (S0 >> encRight1 Rrest)
  end.

Fixpoint encEvenRight (d2 : N) (R3 E : list N) : side :=
  match E with
  | [] => S0 >> encRight1 (d2 :: R3)
  | e :: Et => repSymN S1 (2 * e + 1) (S0 >> encEvenRight d2 R3 Et)
  end.

(* Configuration encoding: `(encLeft1 L) <{{D}} (encRight1 R)` has head = hd(encLeft1 L),
   left = tl(encLeft1 L), and right = encRight1 R. *)
Definition encodeRaw (st : RawState) : Q * tape :=
  match st with
  | REra head4 ts e3 =>
      encLeft1 [] <{{D}} encRight1 ((if head4 then 4 else 2) :: expandV ts e3)
  end.

(* -------------------------------------------------------------------------- *)
(* 0.4. Binary N / Z Helper Arithmetic                                        *)
(* -------------------------------------------------------------------------- *)

Definition intModNat (z : Z) (m : N) : N :=
  if m =? 0 then 0
  else Z.to_N (Z.modulo z (Z.of_N m)).

Definition intDivByNat (z : Z) (p : N) : Z :=
  Z.quot z (Z.of_N p).

Definition intNatAbs (z : Z) : N := Z.abs_N z.

Definition intIsZero (z : Z) : bool := Z.eqb z 0%Z.

Definition intIsPos (z : Z) : bool := Z.ltb 0%Z z.

Definition intNeg (z : Z) : Z := Z.opp z.

Definition intAdd (a b : Z) : Z := Z.add a b.

Definition intSub (a b : Z) : Z := Z.sub a b.

Definition intMulNat (z : Z) (k : N) : Z := Z.mul z (Z.of_N k).

Definition intEqB (a b : Z) : bool := Z.eqb a b.

Definition listLenN {A : Type} (xs : list A) : N := N.of_nat (List.length xs).

(* Fast O(log n) bit-length-based log3Floor (sound: 3^(log3Floor n) <= n for n >= 1)
   and log3Ceil (sound: n <= 3^(log3Ceil n) for all n). *)
Definition log3Floor (n : N) : N :=
  if n <=? 2 then 0
  else let b := N.size n in ((b - 1) * 63) / 100.

Definition log3Ceil (n : N) : N :=
  if n <=? 1 then 0
  else if n <=? 3 then 1
  else if n <=? 9 then 2
  else if n <=? 27 then 3
  else let b := N.size n in (b * 12 + 18) / 19.

(* -------------------------------------------------------------------------- *)
(* 0.5. Base-3 Power Tower Bounds & Tiered Rank Scale                         *)
(* -------------------------------------------------------------------------- *)

Fixpoint tower3_nat (h : nat) (e : N) : N :=
  match h with
  | O => e
  | S h' => 3 ^ (tower3_nat h' e)
  end.

Definition tower3 (h e : N) : N := tower3_nat (N.to_nat h) e.

Record TowerIv : Type := mkTowerIv {
  iv_hl : N;
  iv_el : N;
  iv_hh : N;
  iv_eh : N
}.

Fixpoint towerCeilDownNat (d : nat) (need : N) : N :=
  match d with
  | O => need
  | S d' => if need <=? 1 then 0 else towerCeilDownNat d' (log3Ceil need)
  end.

Definition towerCeilDown (d need : N) : N :=
  towerCeilDownNat (N.to_nat d) need.

Definition tierIdx (e : N) : N :=
  if e <=? 150 then 0
  else if e <=? 250 then 1
  else if e <=? 350 then 2
  else if e <=? 450 then 3
  else 4.

Definition towerLeStrictRatio (ha ea hb eb multPow3 : N) : bool :=
  if (hb =? 0) && (eb =? 0) then true
  else if ha =? 11 then
    if hb =? 11 then (tierIdx eb <? tierIdx ea) && (multPow3 <=? 40)
    else if hb <? 11 then
      (((hb <? 9) && (towerCeilDown (9 - hb) eb <=? 4000)) || ((hb =? 9) && (eb <=? 4000))) &&
      (multPow3 <=? 1000)
    else false
  else if hb =? 11 then false
  else if ha <? hb then false
  else if ha =? hb then
    if ha =? 0 then
      if 40 <? multPow3 then false else (3 ^ multPow3 * eb <=? ea)
    else if ha =? 1 then
      (eb + multPow3 <=? ea)
    else
      if ea <? eb + 1 then false
      else if 15 <=? eb then (multPow3 <=? 14348907)
      else (multPow3 <=? 3 ^ eb)
  else
    if hb =? 0 then
      (towerCeilDown (ha - 1) (log3Ceil eb + multPow3) <=? ea)
    else if hb =? 1 then
      (towerCeilDown (ha - 1) (eb + multPow3) <=? ea)
    else
      (towerCeilDown (ha - hb) (eb + 1) <=? ea) &&
      (if 15 <=? eb then (multPow3 <=? 14348907) else (multPow3 <=? 3 ^ eb)).

Definition pow3_200 : N :=
  265613988875874769338781322035779626829233452653394495974574961739092490901302182994384699044001.

Definition ivOfNat (n : N) : TowerIv :=
  if n <=? pow3_200 then mkTowerIv 0 n 0 n
  else mkTowerIv 1 (log3Floor n) 1 (log3Ceil n).

Definition towerMulPow3 (qIv xIv : TowerIv) (dxh : N) : TowerIv :=
  let '(mkTowerIv qhl qel qhh qeh) := qIv in
  let '(mkTowerIv xhl xel xhh xeh) := xIv in
  let '(qLoH, qLoE) :=
    if (qhl =? 0) && (pow3_200 <=? qel) then (2, log3Floor qel)
    else (qhl + 1, qel) in
  let '(loh, loe) :=
    if (qLoH =? 1) && (xhl =? 1) then (1, qLoE + xel)
    else if (qLoH =? 1) && (xhl =? 0) && (1 <=? xel + dxh) then (1, qLoE + log3Floor (xel + dxh))
    else if (xhl <? qLoH) || ((qLoH =? xhl) && (xel <=? qLoE)) then (qLoH, qLoE)
    else (xhl, xel) in
  let '(quh, que) :=
    if qhh =? 0 then
      if pow3_200 <=? qeh then (2, log3Ceil qeh) else (1, qeh)
    else (qhh + 1, qeh) in
  let dCeil := log3Ceil (dxh + 1) in
  let '(xdh, xde) :=
    if xhh =? 0 then (1, log3Ceil (xeh + dxh))
    else if xhh =? 1 then (1, N.max xeh dCeil + 1)
    else (xhh, N.max xeh dCeil + 1) in
  let '(hih, hie) :=
    if (quh =? 1) && (xdh =? 1) then (1, que + xde)
    else if towerLeStrictRatio quh que xdh xde 0 then (quh, que + 1)
    else if towerLeStrictRatio xdh xde quh que 0 then (xdh, xde + 1)
    else (N.max quh xdh, N.max que xde + 1) in
  mkTowerIv loh loe hih hie.

Definition ivLtDiv (aIv : TowerIv) (divA : N) (bIv : TowerIv) (divB : N) : bool :=
  let ratio := if divA <=? divB then (divB + divA - 1) / divA else 1 in
  towerLeStrictRatio (iv_hl bIv) (iv_el bIv) (iv_hh aIv) (iv_eh aIv) (log3Ceil ratio + 1).

(* -------------------------------------------------------------------------- *)
(* 0.6. Fast Concrete/Symbolic {2,3,5}-Adic Values (SymVal)                   *)
(* -------------------------------------------------------------------------- *)

Inductive SymVal : Type :=
  | SVConc (n : N)
  | SVSym (den : N) (c : Z) (ts : list (N * Z)) (lb : N).

Definition svIsConc (v : SymVal) : bool :=
  match v with
  | SVConc _ => true
  | SVSym _ _ _ _ => false
  end.

Definition svConcVal (v : SymVal) : N :=
  match v with
  | SVConc n => n
  | SVSym _ _ _ _ => 0
  end.

Definition svIsEq (v : SymVal) (n : N) : bool :=
  match v with
  | SVConc a => a =? n
  | SVSym _ _ _ _ => false
  end.

Fixpoint allDivNat (p : N) (ts : list (N * Z)) : bool :=
  match ts with
  | [] => true
  | (_, k) :: rest => (intModNat k p =? 0) && allDivNat p rest
  end.

Fixpoint divTermsNat (p : N) (ts : list (N * Z)) : list (N * Z) :=
  match ts with
  | [] => []
  | (s, k) :: rest => (s, intDivByNat k p) :: divTermsNat p rest
  end.

Fixpoint reducePrime (fuel : nat) (p den : N) (c : Z) (ts : list (N * Z)) : N * Z * list (N * Z) :=
  match fuel with
  | O => (den, c, ts)
  | S fuel' =>
      if (den mod p =? 0) && (intModNat c p =? 0) && allDivNat p ts then
        reducePrime fuel' p (den / p) (intDivByNat c p) (divTermsNat p ts)
      else (den, c, ts)
  end.

Fixpoint allEvenTerms (ts : list (N * Z)) : bool :=
  match ts with
  | [] => true
  | (_, k) :: rest => Z.even k && allEvenTerms rest
  end.

Fixpoint halfTerms (ts : list (N * Z)) : list (N * Z) :=
  match ts with
  | [] => []
  | (s, k) :: rest => (s, Z.quot2 k) :: halfTerms rest
  end.

Fixpoint reduceTwo (fuel : nat) (den : N) (c : Z) (ts : list (N * Z)) : N * Z * list (N * Z) :=
  match fuel with
  | O => (den, c, ts)
  | S fuel' =>
      if negb (N.odd den) && Z.even c && allEvenTerms ts then
        reduceTwo fuel' (N.div2 den) (Z.quot2 c) (halfTerms ts)
      else (den, c, ts)
  end.

Definition mkSymVal (den : N) (c : Z) (ts : list (N * Z)) : SymVal :=
  match ts with
  | [] =>
      match c with
      | Z0 => SVConc 0
      | Zpos cp => SVConc (Npos cp / den)
      | Zneg _ => SVConc 0
      end
  | _ =>
      if den <=? 1 then SVSym den c ts 0
      else
        let '(d2, c2, ts2) := reduceTwo 40%nat den c ts in
        if d2 <=? 1 then SVSym d2 c2 ts2 0
        else
          let '(d3, c3, ts3) := reducePrime 40%nat 3 d2 c2 ts2 in
          if d3 <=? 1 then SVSym d3 c3 ts3 0
          else
            let '(d5, c5, ts5) := reducePrime 20%nat 5 d3 c3 ts3 in
            SVSym d5 c5 ts5 0
  end.

Fixpoint addTerms (a : list (N * Z)) : list (N * Z) -> list (N * Z) :=
  fix inner (b : list (N * Z)) : list (N * Z) :=
    match a with
    | [] => b
    | (s1, k1) :: r1 =>
        match b with
        | [] => a
        | (s2, k2) :: r2 =>
            match N.compare s1 s2 with
            | Eq =>
                let k := intAdd k1 k2 in
                if intIsZero k then addTerms r1 r2
                else (s1, k) :: addTerms r1 r2
            | Lt => (s1, k1) :: addTerms r1 b
            | Gt => (s2, k2) :: inner r2
            end
        end
    end.

Fixpoint mapMulNatTerms (m : N) (ts : list (N * Z)) : list (N * Z) :=
  match ts with
  | [] => []
  | (s, k) :: rest => (s, intMulNat k m) :: mapMulNatTerms m rest
  end.

Fixpoint mapNegTerms (ts : list (N * Z)) : list (N * Z) :=
  match ts with
  | [] => []
  | (s, k) :: rest => (s, intNeg k) :: mapNegTerms rest
  end.

Definition bigLb : N := 1000000000000.
Definition hugeLb : N := 100000000000000000000000000000000000000000.

Definition svWithLb (lb : N) (v : SymVal) : SymVal :=
  match v with
  | SVConc n => SVConc n
  | SVSym d c ts _ => SVSym d c ts lb
  end.

Definition svAdd (va vb : SymVal) : SymVal :=
  match va, vb with
  | SVConc a, SVConc b => SVConc (a + b)
  | SVConc a, SVSym bd bc bts blb =>
      if a =? 0 then SVSym bd bc bts blb
      else SVSym bd (intAdd bc (Z.of_N (a * bd))) bts (N.min (blb + a) hugeLb)
  | SVSym ad ac ats alb, SVConc b =>
      if b =? 0 then SVSym ad ac ats alb
      else SVSym ad (intAdd ac (Z.of_N (b * ad))) ats (N.min (alb + b) hugeLb)
  | SVSym ad ac ats alb, SVSym bd bc bts blb =>
      let lb' := N.min (alb + blb) hugeLb in
      if ad =? bd then
        svWithLb lb' (mkSymVal ad (intAdd ac bc) (addTerms ats bts))
      else
        let l := N.lcm ad bd in
        let m1 := l / ad in
        let m2 := l / bd in
        let t1 := mapMulNatTerms m1 ats in
        let t2 := mapMulNatTerms m2 bts in
        svWithLb lb' (mkSymVal l (intAdd (intMulNat ac m1) (intMulNat bc m2)) (addTerms t1 t2))
  end.

Definition svSub (va vb : SymVal) : SymVal :=
  match va, vb with
  | SVConc a, SVConc b => SVConc (a - b)
  | SVSym ad ac ats alb, SVConc b =>
      if b =? 0 then SVSym ad ac ats alb
      else SVSym ad (intSub ac (Z.of_N (b * ad))) ats (alb - b)
  | SVConc a, SVSym bd bc bts _ =>
      mkSymVal bd (intSub (Z.of_N (a * bd)) bc) (mapNegTerms bts)
  | SVSym ad ac ats _, SVSym bd bc bts _ =>
      if ad =? bd then
        mkSymVal ad (intSub ac bc) (addTerms ats (mapNegTerms bts))
      else
        let l := N.lcm ad bd in
        let m1 := l / ad in
        let m2 := l / bd in
        let t1 := mapMulNatTerms m1 ats in
        let t2 := mapMulNatTerms m2 (mapNegTerms bts) in
        mkSymVal l (intSub (intMulNat ac m1) (intMulNat bc m2)) (addTerms t1 t2)
  end.

Definition svScale (k : N) (v : SymVal) : SymVal :=
  match v with
  | SVConc a => SVConc (k * a)
  | SVSym ad ac ats _ =>
      if k =? 0 then SVConc 0
      else mkSymVal ad (intMulNat ac k) (mapMulNatTerms k ats)
  end.

Definition svAddNat (v : SymVal) (n : N) : SymVal :=
  if n =? 0 then v
  else match v with
       | SVConc a => SVConc (a + n)
       | SVSym ad ac ats alb => SVSym ad (intAdd ac (Z.of_N (n * ad))) ats alb
       end.

Definition svSubNat (v : SymVal) (n : N) : SymVal :=
  if n =? 0 then v
  else match v with
       | SVConc a => SVConc (a - n)
       | SVSym ad ac ats alb => SVSym ad (intSub ac (Z.of_N (n * ad))) ats (alb - n)
       end.

(* -------------------------------------------------------------------------- *)
(* 0.7. Symbol Table, Carmichael lambda(2^a 5^c), and Memoized zMod           *)
(* -------------------------------------------------------------------------- *)

Record SymDef : Type := mkSymDef {
  sd_iv : TowerIv;
  sd_v3 : N;
  sd_q : SymVal;
  sd_x : SymVal;
  sd_dxh : N
}.

(* Binary trie for O(log sid) DefTable lookup/insert *)
Inductive DefTable : Type :=
  | DTEmpty
  | DTNode (l : DefTable) (val : option SymDef) (r : DefTable).

Fixpoint dtLookupPos (p : positive) (t : DefTable) : option SymDef :=
  match t with
  | DTEmpty => None
  | DTNode l v r =>
      match p with
      | xH => v
      | xO p' => dtLookupPos p' l
      | xI p' => dtLookupPos p' r
      end
  end.

Fixpoint dtInsertPos (p : positive) (sd : SymDef) (t : DefTable) : DefTable :=
  match p with
  | xH =>
      match t with
      | DTEmpty => DTNode DTEmpty (Some sd) DTEmpty
      | DTNode l _ r => DTNode l (Some sd) r
      end
  | xO p' =>
      match t with
      | DTEmpty => DTNode (dtInsertPos p' sd DTEmpty) None DTEmpty
      | DTNode l v r => DTNode (dtInsertPos p' sd l) v r
      end
  | xI p' =>
      match t with
      | DTEmpty => DTNode DTEmpty None (dtInsertPos p' sd DTEmpty)
      | DTNode l v r => DTNode l v (dtInsertPos p' sd r)
      end
  end.

Definition lookupDef (sid : N) (defs : DefTable) : option SymDef :=
  dtLookupPos (N.succ_pos sid) defs.

Definition insertDef (sid : N) (sd : SymDef) (defs : DefTable) : DefTable :=
  dtInsertPos (N.succ_pos sid) sd defs.

(* Exact binary modular exponentiation on positive *)
Fixpoint powModPos (base : N) (exp : positive) (m acc : N) : N :=
  match exp with
  | xH => (acc * base) mod m
  | xO exp' => powModPos ((base * base) mod m) exp' m acc
  | xI exp' => powModPos ((base * base) mod m) exp' m ((acc * base) mod m)
  end.

Definition powMod (base exp m : N) : N :=
  if m <=? 1 then 0
  else match exp with
       | N0 => 1
       | Npos p => powModPos (base mod m) p m 1
       end.

Fixpoint split3Pos (p : positive) (m p3 b : N) : N * N * N :=
  match p with
  | xH =>
      if (0 <? m) && (m mod 3 =? 0) then (p3 * 3, b + 1, m / 3)
      else (p3, b, m)
  | xO p' | xI p' =>
      if (0 <? m) && (m mod 3 =? 0) then split3Pos p' (m / 3) (p3 * 3) (b + 1)
      else (p3, b, m)
  end.

Definition split3 (m : N) : N * N * N :=
  match m with
  | N0 => (1, 0, 0)
  | Npos p => split3Pos p m 1 0
  end.

Fixpoint split25Pos (p : positive) (m a c : N) : N * N * N :=
  match p with
  | xH =>
      if (0 <? m) && negb (N.odd m) then (a + 1, c, N.div2 m)
      else if (0 <? m) && (m mod 5 =? 0) then (a, c + 1, m / 5)
      else (a, c, m)
  | xO p' | xI p' =>
      if (0 <? m) && negb (N.odd m) then split25Pos p' (N.div2 m) (a + 1) c
      else if (0 <? m) && (m mod 5 =? 0) then split25Pos p' (m / 5) a (c + 1)
      else (a, c, m)
  end.

Definition split25 (m : N) : N * N * N :=
  match m with
  | N0 => (0, 0, 0)
  | Npos p => split25Pos p m 0 0
  end.

Fixpoint posModPow2 (a : nat) (p : positive) : N :=
  match a with
  | O => 0
  | S a' =>
      match p with
      | xH => 1
      | xO p' => N.double (posModPow2 a' p')
      | xI p' => N.succ_double (posModPow2 a' p')
      end
  end.

Definition modPow2 (a : nat) (x : N) : N :=
  match x with
  | N0 => 0
  | Npos p => posModPow2 a p
  end.

Fixpoint powMod2Pos (a : nat) (base : N) (exp : positive) (acc : N) : N :=
  match exp with
  | xH => modPow2 a (acc * base)
  | xO exp' => powMod2Pos a (modPow2 a (base * base)) exp' acc
  | xI exp' => powMod2Pos a (modPow2 a (base * base)) exp' (modPow2 a (acc * base))
  end.

Definition powMod2 (a : nat) (base exp : N) : N :=
  match a with
  | O => 0
  | S _ =>
      match exp with
      | N0 => 1
      | Npos p => powMod2Pos a (modPow2 a base) p 1
      end
  end.

Definition crt25Opt (a c r2 r5 : N) : option N :=
  if c =? 0 then Some r2
  else if a =? 0 then Some r5
  else
    let p5 := 5 ^ c in
    let p2_mod5 := powMod 2 a p5 in
    let phi5 := 4 * 5 ^ (c - 1) in
    let inv2 := powMod p2_mod5 (phi5 - 1) p5 in
    if (p2_mod5 * inv2) mod p5 =? 1 then
      let r2_m5 := r2 mod p5 in
      let diff := if r2_m5 <=? r5 then r5 - r2_m5 else r5 + p5 - r2_m5 in
      let k := (diff * inv2) mod p5 in
      Some (r2 + N.shiftl k a)
    else None.

Definition mod25Opt (a c x : N) : option N :=
  let r2 := modPow2 (N.to_nat a) x in
  if c =? 0 then Some r2
  else crt25Opt a c r2 (x mod (5 ^ c)).

Definition powMod25Opt (a c base exp : N) : option N :=
  let r2 := powMod2 (N.to_nat a) base exp in
  if c =? 0 then Some r2
  else crt25Opt a c r2 (powMod base exp (5 ^ c)).

Fixpoint henselInv2 (steps a : nat) (u x : N) : N :=
  match steps with
  | O => x
  | S s' =>
      let ux := modPow2 a (u * x) in
      let two_minus := modPow2 a (N.shiftl 1 (N.of_nat a) + 2 - ux) in
      henselInv2 s' a u (modPow2 a (x * two_minus))
  end.

Definition invMod25Fast (p3 a c : N) : option N :=
  let an := N.to_nat a in
  let r2 := if a =? 0 then 0 else henselInv2 9%nat an (modPow2 an p3) 1 in
  if (a =? 0) || (modPow2 an (p3 * r2) =? 1) then
    if c =? 0 then Some r2
    else
      let p5 := 5 ^ c in
      let r5 := powMod p3 (4 * 5 ^ (c - 1) - 1) p5 in
      if ((p3 mod p5) * r5) mod p5 =? 1 then crt25Opt a c r2 r5
      else None
  else None.

Definition carmichael25 (m25 : N) : option N :=
  let '(a, c, rem) := split25 m25 in
  if negb (rem =? 1) then None
  else
    let l2 := if a <=? 1 then 1 else if a =? 2 then 2 else 2 ^ (a - 2) in
    let l5 := if c =? 0 then 1 else 4 * 5 ^ (c - 1) in
    Some (N.lcm l2 l5).

Inductive ModCache : Type :=
  | MCEmpty
  | MCLeaf (entries : list ((N * N) * N))
  | MCNode (l r : ModCache).

Fixpoint bucketLookup (sid m : N) (xs : list ((N * N) * N)) : option N :=
  match xs with
  | [] => None
  | ((s, k), v) :: rest =>
      if (s =? sid) && (1 <? m) then
        if k =? m then Some v
        else if (m <=? k) && (k mod m =? 0) then Some (v mod m)
        else bucketLookup sid m rest
      else bucketLookup sid m rest
  end.

Fixpoint bucketPrune (sid m : N) (xs : list ((N * N) * N)) : list ((N * N) * N) :=
  match xs with
  | [] => []
  | ((s, k), v) :: rest =>
      if (s =? sid) && (0 <? k) && (m mod k =? 0) then bucketPrune sid m rest
      else ((s, k), v) :: bucketPrune sid m rest
  end.

Fixpoint cacheLookupAux (d : nat) (key sid m : N) (c : ModCache) : option N :=
  match c with
  | MCEmpty => None
  | MCLeaf xs =>
      match d with
      | O => bucketLookup sid m xs
      | S _ => None
      end
  | MCNode l r =>
      match d with
      | O => None
      | S d' =>
          if negb (N.odd key) then cacheLookupAux d' (N.div2 key) sid m l
          else cacheLookupAux d' (N.div2 key) sid m r
      end
  end.

Definition cacheLookup (sid m : N) (c : ModCache) : option N :=
  cacheLookupAux 9%nat sid sid m c.

Fixpoint cacheInsertAux (d : nat) (key sid m v : N) (c : ModCache) : ModCache :=
  match d, c with
  | O, MCEmpty => MCLeaf [((sid, m), v)]
  | O, MCLeaf xs => MCLeaf (((sid, m), v) :: bucketPrune sid m xs)
  | O, t => t
  | S d', MCEmpty =>
      if negb (N.odd key) then MCNode (cacheInsertAux d' (N.div2 key) sid m v MCEmpty) MCEmpty
      else MCNode MCEmpty (cacheInsertAux d' (N.div2 key) sid m v MCEmpty)
  | S d', MCNode l r =>
      if negb (N.odd key) then MCNode (cacheInsertAux d' (N.div2 key) sid m v l) r
      else MCNode l (cacheInsertAux d' (N.div2 key) sid m v r)
  | S _, t => t
  end.

Definition cacheInsert (sid m v : N) (c : ModCache) : ModCache :=
  cacheInsertAux 9%nat sid sid m v c.

Inductive ModReq : Type :=
  | MRZMod (sid m : N)
  | MRSVTerms (lm acc : N) (ts : list (N * Z))
  | MRSVMod (v : SymVal) (m : N).

Fixpoint modEvalFuel (fuel : nat) (defs : DefTable) (cache : ModCache) (req : ModReq) : option (N * ModCache) :=
  match fuel with
  | O => None
  | S fuel' =>
      match req with
      | MRZMod sid m =>
          if m <=? 1 then Some (0, cache)
          else
            match cacheLookup sid m cache with
            | Some v => Some (v, cache)
            | None =>
                match lookupDef sid defs with
                | None => None
                | Some (mkSymDef iv v3 q x dxh) =>
                    if 11 <=? iv_hl iv then None
                    else
                      let '(p3, b, m25) := split3 m in
                      if v3 <? b then None
                      else if m25 =? 1 then Some (0, cache)
                      else
                        match cacheLookup sid m25 cache with
                        | Some v25 =>
                            if p3 =? 1 then Some (v25, cache)
                            else
                              let '(a, c, rem) := split25 m25 in
                              if negb (rem =? 1) then None
                              else
                                match invMod25Fast p3 a c with
                                | None => None
                                | Some invp =>
                                    match mod25Opt a c (v25 * invp) with
                                    | None => None
                                    | Some q25 =>
                                        let ans := p3 * q25 in
                                        Some (ans, cacheInsert sid m ans cache)
                                    end
                                end
                        | None =>
                            let '(a, c, rem) := split25 m25 in
                            if negb (rem =? 1) then None
                            else
                              let l2 := if a <=? 1 then 1 else if a =? 2 then 2 else N.shiftl 1 (a - 2) in
                              let l5 := if c =? 0 then 1 else 4 * 5 ^ (c - 1) in
                              let lam := N.lcm l2 l5 in
                              match modEvalFuel fuel' defs cache (MRSVMod x m25) with
                              | None => None
                              | Some (xr, cache1) =>
                                  match modEvalFuel fuel' defs cache1 (MRSVMod q lam) with
                                  | None => None
                                  | Some (qr, cache2) =>
                                      match powMod25Opt a c 3 qr with
                                      | None => None
                                      | Some pw =>
                                          match mod25Opt a c (pw * (xr + dxh)) with
                                          | None => None
                                          | Some v25 =>
                                              if p3 =? 1 then Some (v25, cacheInsert sid m25 v25 cache2)
                                              else
                                                match invMod25Fast p3 a c with
                                                | None => None
                                                | Some invp =>
                                                    match mod25Opt a c (v25 * invp) with
                                                    | None => None
                                                    | Some q25 =>
                                                        let ans := p3 * q25 in
                                                        Some (ans, cacheInsert sid m ans cache2)
                                                    end
                                                end
                                          end
                                      end
                                  end
                              end
                        end
                end
            end
      | MRSVTerms _ acc [] => Some (acc, cache)
      | MRSVTerms lm acc ((s, k) :: rest) =>
          let km := intModNat k lm in
          if km =? 0 then modEvalFuel fuel' defs cache (MRSVTerms lm acc rest)
          else
            match modEvalFuel fuel' defs cache (MRZMod s lm) with
            | None => None
            | Some (zm, cache1) =>
                let acc' := (acc + km * zm) mod lm in
                modEvalFuel fuel' defs cache1 (MRSVTerms lm acc' rest)
            end
      | MRSVMod v m =>
          if m <=? 1 then Some (0, cache)
          else
            match v with
            | SVConc n => Some (n mod m, cache)
            | SVSym den c ts _ =>
                let lm := den * m in
                let c0 := intModNat c lm in
                match modEvalFuel fuel' defs cache (MRSVTerms lm c0 (List.rev ts)) with
                | None => None
                | Some (acc, cache1) =>
                    if negb (acc mod den =? 0) then None
                    else Some ((acc / den) mod m, cache1)
                end
            end
      end
  end.

Definition svModFuel (fuel : nat) (defs : DefTable) (cache : ModCache) (v : SymVal) (m : N) : option (N * ModCache) :=
  modEvalFuel fuel defs cache (MRSVMod v m).

(* -------------------------------------------------------------------------- *)
(* 0.8. Dominance, Height-1 Tie-Breaker, & Interval Bounds for SymVal         *)
(* -------------------------------------------------------------------------- *)

Definition svSubDiff (a b : SymVal) : option (N * Z * list (N * Z)) :=
  match a, b with
  | SVConc _, SVConc _ => None
  | SVSym ad ac ats _, SVConc bv =>
      Some (ad, intSub ac (Z.of_N (bv * ad)), ats)
  | SVConc av, SVSym bd bc bts _ =>
      Some (bd, intSub (Z.of_N (av * bd)) bc, mapNegTerms bts)
  | SVSym ad ac ats _, SVSym bd bc bts _ =>
      if ad =? bd then
        match addTerms ats (mapNegTerms bts) with
        | [] => None
        | ts =>
            if ad <=? 1 then Some (ad, intSub ac bc, ts)
            else
              let '(d2, c2, ts2) := reduceTwo 40%nat ad (intSub ac bc) ts in
              if d2 <=? 1 then Some (d2, c2, ts2)
              else
                let '(d3, c3, ts3) := reducePrime 40%nat 3 d2 c2 ts2 in
                if d3 <=? 1 then Some (d3, c3, ts3)
                else
                  let '(d5, c5, ts5) := reducePrime 20%nat 5 d3 c3 ts3 in
                  Some (d5, c5, ts5)
        end
      else
        let l := N.lcm ad bd in
        let m1 := l / ad in
        let m2 := l / bd in
        let t1 := mapMulNatTerms m1 ats in
        let t2 := mapMulNatTerms m2 (mapNegTerms bts) in
        match addTerms t1 t2 with
        | [] => None
        | ts =>
            let cc := intSub (intMulNat ac m1) (intMulNat bc m2) in
            if l <=? 1 then Some (l, cc, ts)
            else
              let '(d2, c2, ts2) := reduceTwo 40%nat l cc ts in
              if d2 <=? 1 then Some (d2, c2, ts2)
              else
                let '(d3, c3, ts3) := reducePrime 40%nat 3 d2 c2 ts2 in
                if d3 <=? 1 then Some (d3, c3, ts3)
                else
                  let '(d5, c5, ts5) := reducePrime 20%nat 5 d3 c3 ts3 in
                  Some (d5, c5, ts5)
        end
  end.

Definition ivLtLex (hl1 el1 hl2 el2 : N) : bool :=
  (hl1 <? hl2) || ((hl1 =? hl2) && (el1 <? el2)).

Fixpoint findBestSymAux (defs : DefTable) (bs : N) (bk : Z) (bhl bel : N)
    (ts : list (N * Z)) : N * Z :=
  match ts with
  | [] => (bs, bk)
  | (s, k) :: rest =>
      match lookupDef s defs with
      | Some (mkSymDef (mkTowerIv shl sel _ _) _ _ _ _) =>
          if ivLtLex bhl bel shl sel then findBestSymAux defs s k shl sel rest
          else findBestSymAux defs bs bk bhl bel rest
      | None => findBestSymAux defs bs bk bhl bel rest
      end
  end.

Definition findBestSym (defs : DefTable) (ts : list (N * Z)) : option (N * Z) :=
  match ts with
  | [] => None
  | (s0, k0) :: rest =>
      match lookupDef s0 defs with
      | Some (mkSymDef (mkTowerIv h0 e0 _ _) _ _ _ _) =>
          Some (findBestSymAux defs s0 k0 h0 e0 rest)
      | None => None
      end
  end.

Fixpoint findTop2SymAux (defs : DefTable) (b1s : N) (b1k : Z) (h1 e1 : N)
    (b2 : option (N * Z * N * N)) (ts : list (N * Z)) : list (N * Z) :=
  match ts with
  | [] =>
      match b2 with
      | None => [(b1s, b1k)]
      | Some (s2, k2, _, _) => [(b1s, b1k); (s2, k2)]
      end
  | (s, k) :: rest =>
      match lookupDef s defs with
      | None => findTop2SymAux defs b1s b1k h1 e1 b2 rest
      | Some (mkSymDef (mkTowerIv sh se _ _) _ _ _ _) =>
          if ivLtLex h1 e1 sh se then
            findTop2SymAux defs s k sh se (Some (b1s, b1k, h1, e1)) rest
          else match b2 with
               | None => findTop2SymAux defs b1s b1k h1 e1 (Some (s, k, sh, se)) rest
               | Some (_, _, h2, e2) =>
                   if ivLtLex h2 e2 sh se then findTop2SymAux defs b1s b1k h1 e1 (Some (s, k, sh, se)) rest
                   else findTop2SymAux defs b1s b1k h1 e1 b2 rest
               end
      end
  end.

Definition findTop2Sym (defs : DefTable) (ts : list (N * Z)) : list (N * Z) :=
  match ts with
  | [] => []
  | (s0, k0) :: rest =>
      match lookupDef s0 defs with
      | Some (mkSymDef (mkTowerIv h0 e0 _ _) _ _ _ _) =>
          findTop2SymAux defs s0 k0 h0 e0 None rest
      | None => []
      end
  end.

Fixpoint allDomTerms (defs : DefTable) (bs bkNat bhl bel factor : N) (ts : list (N * Z)) : bool :=
  match ts with
  | [] => true
  | (s, k) :: rest =>
      let ok :=
        if s =? bs then true
        else match lookupDef s defs with
             | None => false
             | Some (mkSymDef (mkTowerIv _ _ shh seh) _ _ _ _) =>
                 let ratio := if bkNat =? 1 then intNatAbs k * factor else (intNatAbs k * factor + bkNat - 1) / bkNat in
                 let mp := log3Ceil ratio in
                 towerLeStrictRatio bhl bel shh seh mp
             end in
      ok && allDomTerms defs bs bkNat bhl bel factor rest
  end.

Definition svDomSymBaseParts (defs : DefTable) (c : Z) (ts : list (N * Z)) : option (N * N) :=
  match findBestSym defs ts with
  | None => None
  | Some (bs, bk) =>
      if negb (intIsPos bk) then None
      else
        match lookupDef bs defs with
        | None => None
        | Some (mkSymDef (mkTowerIv bhl bel _ _) _ _ _ _) =>
            let bkNat := intNatAbs bk in
            let factor := 2 * (listLenN ts + 1) in
            let okTerms := allDomTerms defs bs bkNat bhl bel factor ts in
            let okC :=
              if intIsZero c then true
              else
                let cScaled := (intNatAbs c * factor + bkNat - 1) / bkNat in
                let '(mkTowerIv _ _ chh ceh) := ivOfNat cScaled in
                towerLeStrictRatio bhl bel chh ceh 0 in
            if okTerms && okC then Some (bs, bkNat) else None
        end
  end.

Definition svDomSymBase (defs : DefTable) (v : SymVal) : option (N * N) :=
  match v with
  | SVConc _ => None
  | SVSym _ c ts _ => svDomSymBaseParts defs c ts
  end.

Definition isTierLo (e : N) : bool :=
  (e =? 100) || (e =? 200) || (e =? 300) || (e =? 400) || (e =? 500).

Definition isTierHi (e : N) : bool :=
  (e =? 101) || (e =? 201) || (e =? 301) || (e =? 401) || (e =? 501).

Definition ivFromDom (defs : DefTable) (den bs bk : N) : option TowerIv :=
  match lookupDef bs defs with
  | None => None
  | Some (mkSymDef (mkTowerIv bhl bel bhh beh) _ _ _ _) =>
      let loOpt :=
        if bhl =? 1 then
          if 2 * den <=? bk then
            Some (1, bel + log3Floor (bk / (2 * den)))
          else
            let dDn := log3Ceil ((2 * den + bk - 1) / bk) in
            if dDn <? bel then Some (1, bel - dDn) else None
        else if bhl =? 11 then
          if (den <=? 100000000000000) && isTierLo bel then Some (11, bel - 1) else None
        else if 2 <=? bhl then
          if 2 * den <=? bk then Some (bhl, bel)
          else
            let dDn := log3Ceil ((2 * den + bk - 1) / bk) in
            if (2 <=? bel) &&
               (dDn <=? (if 16 <=? bel then 14348907 else 3 ^ (bel - 1))) then
              Some (bhl, bel - 1)
            else None
        else None in
      match loOpt with
      | None => None
      | Some (loh, loe) =>
          let hiOpt :=
            if bhh =? 1 then
              if 3 * bk <=? 2 * den then
                let drop := log3Floor ((2 * den) / (3 * bk)) in
                Some (1, beh - drop)
              else
                let dUp := log3Ceil ((3 * bk + 2 * den - 1) / (2 * den)) in
                Some (1, beh + dUp)
            else if bhh =? 11 then
              if (bk <=? 100000000000000) && isTierHi beh then Some (11, beh + 1) else None
            else if 2 <=? bhh then
              if 3 * bk <=? 2 * den then Some (bhh, beh)
              else
                let dUp := log3Ceil ((3 * bk + 2 * den - 1) / (2 * den)) in
                if dUp <=? (if 15 <=? beh then 14348907 else 3 ^ beh) then
                  Some (bhh, beh + 1)
                else None
            else None in
          match hiOpt with
          | None => None
          | Some (hih, hie) => Some (mkTowerIv loh loe hih hie)
          end
      end
  end.

Definition svIvBoundsBase (defs : DefTable) (v : SymVal) : option TowerIv :=
  match v with
  | SVConc n => Some (ivOfNat n)
  | SVSym den _ _ _ =>
      match svDomSymBase defs v with
      | None => None
      | Some (bs, bk) => ivFromDom defs den bs bk
      end
  end.

Fixpoint termsSortedFrom (prev : N) (ts : list (N * Z)) : bool :=
  match ts with
  | [] => true
  | (s, _) :: rest => (prev <? s) && termsSortedFrom s rest
  end.

Definition termsSortedB (ts : list (N * Z)) : bool :=
  match ts with
  | [] => true
  | (s, _) :: rest => termsSortedFrom s rest
  end.

Definition symValWFB (v : SymVal) : bool :=
  match v with
  | SVConc _ => true
  | SVSym _ _ ts _ => termsSortedB ts
  end.

Definition symStrictRatio1 (defs : DefTable) (sa sb multPow3 : N) : bool :=
  if sa =? sb then (multPow3 =? 0)
  else match lookupDef sa defs, lookupDef sb defs with
       | Some (mkSymDef iva _ qa _ dxa), Some (mkSymDef ivb _ qb xb dxb) =>
           if towerLeStrictRatio (iv_hl iva) (iv_el iva) (iv_hh ivb) (iv_eh ivb) multPow3 then true
           else if negb ((iv_hl iva <? 11) && (iv_hl ivb <? 11) && (0 <? dxa)) then false
           else if (iv_hh iva <? iv_hl ivb) || (iv_hh ivb <? iv_hl iva) then false
           else if negb (symValWFB xb) then false
           else match svSubDiff qa qb, svIvBoundsBase defs (svAddNat xb dxb) with
                | Some (dend, dc, dts), Some (mkTowerIv _ _ xbh xbe) =>
                    if (dend =? 0) || negb (termsSortedB dts) then false
                    else match svDomSymBaseParts defs dc dts with
                         | None => false
                         | Some (sdq, _) =>
                             match lookupDef sdq defs with
                             | Some (mkSymDef (mkTowerIv hl el _ _) _ _ _ _) =>
                                 if negb ((2 <=? hl) && (hl <? 11) && (2 <=? el)) then false
                                 else if negb (log3Ceil (2 * dend) <=? (if 16 <=? el then 14348907 else 3 ^ (el - 1))) then false
                                 else if xbh =? 0 then
                                   towerLeStrictRatio hl (el - 1) 0 (multPow3 + log3Ceil (xbe + 1)) 0
                                 else if xbh =? 1 then
                                   towerLeStrictRatio hl (el - 1) 0 (multPow3 + xbe) 0
                                 else if (xbh <? 11) && (multPow3 <=? 1000000) then
                                   (multPow3 + 1 <=? (if 15 <=? xbe then 14348907 else 3 ^ xbe)) &&
                                   towerLeStrictRatio hl (el - 1) (xbh - 1) (xbe + 1) 0
                                 else false
                             | None => false
                             end
                         end
                | _, _ => false
                end
       | _, _ => false
       end.

Fixpoint allDomTermsRec1 (defs : DefTable) (bs bkNat factor : N) (ts : list (N * Z)) : bool :=
  match ts with
  | [] => true
  | (s, k) :: rest =>
      let ok :=
        if s =? bs then true
        else
          let ratio := if bkNat =? 1 then intNatAbs k * factor else (intNatAbs k * factor + bkNat - 1) / bkNat in
          symStrictRatio1 defs bs s (log3Ceil ratio) in
      ok && allDomTermsRec1 defs bs bkNat factor rest
  end.

Fixpoint tryDomCands1 (defs : DefTable) (c : Z) (ts : list (N * Z)) (factor : N)
    (cands : list (N * Z)) : option (N * N) :=
  match cands with
  | [] => None
  | (bs, bk) :: rest =>
      if negb (intIsPos bk) then tryDomCands1 defs c ts factor rest
      else match lookupDef bs defs with
           | None => tryDomCands1 defs c ts factor rest
           | Some (mkSymDef (mkTowerIv bhl bel _ _) _ _ _ _) =>
               let bkNat := intNatAbs bk in
               let okC :=
                 if intIsZero c then true
                 else
                   let cScaled := (intNatAbs c * factor + bkNat - 1) / bkNat in
                   let '(mkTowerIv _ _ chh ceh) := ivOfNat cScaled in
                   towerLeStrictRatio bhl bel chh ceh 0 in
               if okC && allDomTermsRec1 defs bs bkNat factor ts then Some (bs, bkNat)
               else tryDomCands1 defs c ts factor rest
           end
  end.

Definition svDomSym (defs : DefTable) (v : SymVal) : option (N * N) :=
  match v with
  | SVConc _ => None
  | SVSym _ c ts _ =>
      match svDomSymBase defs v with
      | Some r => Some r
      | None => tryDomCands1 defs c ts (2 * (listLenN ts + 1)) (findTop2Sym defs ts)
      end
  end.

Definition svIvBounds (defs : DefTable) (v : SymVal) : option TowerIv :=
  match v with
  | SVConc n => Some (ivOfNat n)
  | SVSym den _ _ _ =>
      match svDomSym defs v with
      | None => None
      | Some (bs, bk) => ivFromDom defs den bs bk
      end
  end.

Definition exprLtDiv (defs : DefTable) (ea : SymVal) (da : N) (iva : TowerIv)
    (eb : SymVal) (db : N) (ivb : TowerIv) : bool :=
  if ivLtDiv iva da ivb db then true
  else match ea, eb with
       | SVSym denA _ _ _, SVSym denB _ _ _ =>
           match svDomSym defs ea, svDomSym defs eb with
           | Some (sa, ka), Some (sb, kb) =>
               let lhs := 9 * ka * denB * db in
               let rhs := kb * denA * da in
               if sa =? sb then (lhs <=? rhs)
               else if rhs =? 0 then false
               else
                 let need := if lhs <=? rhs then 1 else (lhs + rhs - 1) / rhs in
                 symStrictRatio1 defs sb sa (log3Ceil need)
           | _, _ => false
           end
       | _, _ => false
       end.

Definition optIsSome {A : Type} (o : option A) : bool :=
  match o with
  | None => false
  | Some _ => true
  end.

Definition svIsGeSlow (defs : DefTable) (v : SymVal) (n : N) : bool :=
  if n =? 0 then optIsSome (svDomSym defs v)
  else match svIvBounds defs v with
       | None => false
       | Some (mkTowerIv ihl iel _ _) =>
           let '(mkTowerIv _ _ nhh neh) := ivOfNat n in
           towerLeStrictRatio ihl iel nhh neh 1
       end.

Definition svIsGe (defs : DefTable) (v : SymVal) (n : N) : bool :=
  match v with
  | SVConc a => n <=? a
  | SVSym _ _ _ lb =>
      if n <=? lb then true
      else svIsGeSlow defs v n
  end.

Definition refreshSymLb (defs : DefTable) (v : SymVal) : option SymVal :=
  match v with
  | SVConc n => Some (SVConc n)
  | SVSym den c ts _ =>
      match svIvBounds defs v with
      | None => None
      | Some (mkTowerIv ihl iel _ _) =>
          if towerLeStrictRatio ihl iel 0 hugeLb 1 then Some (SVSym den c ts hugeLb)
          else if towerLeStrictRatio ihl iel 0 bigLb 1 then Some (SVSym den c ts bigLb)
          else if towerLeStrictRatio ihl iel 0 1 1 then Some (SVSym den c ts 1)
          else None
      end
  end.

Fixpoint refreshSymList (defs : DefTable) (xs : list SymVal) : option (list SymVal) :=
  match xs with
  | [] => Some []
  | a :: rest =>
      match refreshSymLb defs a, refreshSymList defs rest with
      | Some a', Some rest' => Some (a' :: rest')
      | _, _ => None
      end
  end.

Definition svDivMod (defs : DefTable) (cache : ModCache) (v : SymVal) (d : N) : option (SymVal * N * ModCache) :=
  if d =? 0 then None
  else
    match svModFuel 2500%nat defs cache v d with
    | None => None
    | Some (r, cache1) =>
        match v with
        | SVConc n => Some (SVConc ((n - r) / d), r, cache1)
        | SVSym den c ts _ => Some (mkSymVal (den * d) (intSub c (Z.of_N (r * den))) ts, r, cache1)
        end
    end.

(* -------------------------------------------------------------------------- *)
(* 0.9. Symbolic Token Stack (SVTok) & Symbolic Stepper (stepTowerSym)        *)
(* -------------------------------------------------------------------------- *)

Inductive SVTok : Type :=
  | SVZ0
  | SVD2
  | SVP20 (k : SymVal).

Definition sPushP20 (k : SymVal) (ts : list SVTok) : list SVTok :=
  match ts with
  | SVP20 m :: rest => SVP20 (svAddNat (svAdd m k) 1) :: rest
  | _ => SVP20 k :: ts
  end.

Definition sOptPushP20 (n : SymVal) (ts : list SVTok) : list SVTok :=
  if svIsEq n 0 then ts
  else match ts with
       | SVP20 m :: rest => SVP20 (svAdd m n) :: rest
       | _ => SVP20 (svSubNat n 1) :: ts
       end.

Definition sPush2 (ts : list SVTok) : list SVTok :=
  match ts with
  | SVZ0 :: rest => sPushP20 (SVConc 0) rest
  | _ => SVD2 :: ts
  end.

Fixpoint sStepTailV (defs : DefTable) (c : bool) (ts : list SVTok) (e3 : bool) : option (list SVTok * bool * bool) :=
  match ts with
  | [] =>
      match c, e3 with
      | false, false => Some ([], true, false)
      | false, true => Some ([SVP20 (SVConc 0)], false, true)
      | true, false => None
      | true, true => Some ([SVP20 (SVConc 0); SVZ0], true, true)
      end
  | SVZ0 :: rest =>
      if negb c then Some (sPush2 rest, e3, false)
      else match sStepTailV defs false rest e3 with
           | None => None
           | Some (v2, e3', cf) => Some (sPushP20 (SVConc 0) v2, e3', cf)
           end
  | SVD2 :: rest =>
      if negb c then sStepTailV defs true rest e3
      else match sStepTailV defs false rest e3 with
           | None => None
           | Some (v2, e3', cf) => Some (sPushP20 (SVConc 0) (SVZ0 :: v2), e3', cf)
           end
  | SVP20 k :: rest =>
      if negb c then
        match sStepTailV defs false rest e3 with
        | None => None
        | Some (v2, e3', cf) => Some (sPushP20 k v2, e3', cf)
        end
      else if svIsEq k 0 then
        Some (sPushP20 (SVConc 0) (SVZ0 :: sPush2 rest), e3, false)
      else if negb (svIsGe defs k 1) then None
      else
        let r1 := sPushP20 (svSubNat k 1) rest in
        Some (sPushP20 (SVConc 0) (SVZ0 :: sPush2 r1), e3, false)
  end.

(* Symbolic try6Cycle *)
Fixpoint has6PatternAux (fuel : nat) (ts : list SVTok) : bool :=
  match fuel with
  | O => false
  | S fuel' =>
      match ts with
      | SVD2 :: SVP20 z :: SVD2 :: SVP20 _ :: _ => svIsEq z 0
      | SVZ0 :: SVP20 _ :: rest => has6PatternAux fuel' rest
      | _ => false
      end
  end.

Definition has6Pattern (ts : list SVTok) : bool :=
  match ts with
  | SVP20 _ :: r => has6PatternAux 200%nat r
  | v => has6PatternAux 200%nat v
  end.

Fixpoint parse6FwdAux (fuel : nat) (ts : list SVTok) (fwd : list SymVal) : option (list SymVal * SymVal * list SVTok) :=
  match fuel with
  | O => None
  | S fuel' =>
      match ts with
      | SVD2 :: SVP20 z :: SVD2 :: SVP20 ak :: rest =>
          if svIsEq z 0 then Some (fwd, svAddNat ak 1, SVD2 :: SVP20 z :: SVD2 :: SVP20 ak :: rest)
          else None
      | SVZ0 :: SVP20 k :: rest => parse6FwdAux fuel' rest (svAddNat k 1 :: fwd)
      | _ => None
      end
  end.

Definition parse6Fwd (ts : list SVTok) (fwd : list SymVal) : option (list SymVal * SymVal * list SVTok) :=
  parse6FwdAux 200%nat ts fwd.

Fixpoint rebuild6 (tail : list SVTok) (xs : list SymVal) : list SVTok :=
  match xs with
  | [] => tail
  | [a] => sOptPushP20 a tail
  | a :: rest => rebuild6 (SVZ0 :: sOptPushP20 a tail) rest
  end.

Fixpoint apply6QAux (qs : SymVal) (pm : N) (xs : list SymVal) : list SymVal :=
  match xs with
  | [] => []
  | [last] => [svAdd last (svScale (2 * pm) qs)]
  | a :: r => svSub a (svScale (2 * pm) qs) :: apply6QAux qs (4 * pm) r
  end.

Definition apply6Q (qs : SymVal) (xs : list SymVal) : option (list SymVal) :=
  match xs with
  | [] => None
  | [a0] => Some [svAdd a0 (svScale 3 qs)]
  | a0 :: rest => Some (svSub a0 (svScale 3 qs) :: apply6QAux qs 6 rest)
  end.

Fixpoint buildCands6 (defs : DefTable) (i p : N) (xs : list SymVal) : option (list (N * N * SymVal)) :=
  match xs with
  | [] => Some []
  | [_] => Some []
  | a :: r =>
      if negb (svIsGe defs a 1) then None
      else match buildCands6 defs (i + 1) (4 * p) r with
           | None => None
           | Some cs => Some ((i + 1, p, svSubNat a 1) :: cs)
           end
  end.

Fixpoint filterConcQs6 (cs : list (N * N * SymVal)) : list N :=
  match cs with
  | [] => []
  | (_, d, SVConc n) :: rest => (n / d) :: filterConcQs6 rest
  | (_, _, SVSym _ _ _ _) :: rest => filterConcQs6 rest
  end.

Fixpoint minNatList (cur : N) (xs : list N) : N :=
  match xs with
  | [] => cur
  | x :: rest => minNatList (N.min cur x) rest
  end.

Fixpoint checkDomConc6 (defs : DefTable) (qhh qeh : N) (cs : list (N * N * SymVal)) : bool :=
  match cs with
  | [] => true
  | (_, d, e) :: rest =>
      let ok :=
        match e with
        | SVConc _ => true
        | SVSym _ _ _ _ =>
            match svIvBounds defs e with
            | None => false
            | Some (mkTowerIv ehl eel _ _) => towerLeStrictRatio ehl eel qhh qeh (log3Ceil d + 2)
            end
        end in
      ok && checkDomConc6 defs qhh qeh rest
  end.

Fixpoint scoreCands6 (defs : DefTable) (cs : list (N * N * SymVal)) : option (list (N * N * SymVal * TowerIv)) :=
  match cs with
  | [] => Some []
  | (idx, d, e) :: rest =>
      match svIvBounds defs e, scoreCands6 defs rest with
      | Some iv, Some sr => Some ((idx, d, e, iv) :: sr)
      | _, _ => None
      end
  end.

Fixpoint findMinScored6 (cur : N * N * SymVal * TowerIv) (xs : list (N * N * SymVal * TowerIv)) : N * N * SymVal * TowerIv :=
  match xs with
  | [] => cur
  | (i, d, e, iv) :: rest =>
      let '(_, _, _, biv) := cur in
      let next :=
        if (iv_hl iv <? iv_hl biv) || ((iv_hl iv =? iv_hl biv) && (iv_el iv <? iv_el biv))
        then (i, d, e, iv) else cur in
      findMinScored6 next rest
  end.

Fixpoint checkStrict6 (defs : DefTable) (bidx bdiv : N) (bexpr : SymVal) (biv : TowerIv)
    (xs : list (N * N * SymVal * TowerIv)) : bool :=
  match xs with
  | [] => true
  | (i, d, e, iv) :: rest =>
      let ok := if i =? bidx then true else exprLtDiv defs bexpr bdiv biv e d iv in
      ok && checkStrict6 defs bidx bdiv bexpr biv rest
  end.

Fixpoint findStrict6 (defs : DefTable) (all : list (N * N * SymVal * TowerIv))
    (xs : list (N * N * SymVal * TowerIv)) : option (N * N * SymVal * TowerIv) :=
  match xs with
  | [] => None
  | (i, d, e, iv) :: rest =>
      if checkStrict6 defs i d e iv all then Some (i, d, e, iv)
      else findStrict6 defs all rest
  end.

Definition sTry6Cycle (defs : DefTable) (cache : ModCache) (v : list SVTok) : option (list SVTok * ModCache) :=
  if negb (has6Pattern v) then None
  else
    let '(fwd0, rest0) :=
      match v with
      | SVP20 k :: r => ([svAddNat k 1], r)
      | _ => ([SVConc 0], v)
      end in
    match parse6Fwd rest0 fwd0 with
    | None => None
    | Some (revA, atgt, tail0) =>
        if negb (svIsGe defs atgt 2) then None
        else
          match buildCands6 defs 0 3 revA with
          | None => None
          | Some candsRest =>
              let cands := (0, 1, svSubNat atgt 1) :: candsRest in
              let qRes :=
                match filterConcQs6 cands with
                | q0 :: qr =>
                    let bestQ := minNatList q0 qr in
                    if bestQ <? 1 then None
                    else
                      let '(mkTowerIv _ _ qhh qeh) := ivOfNat bestQ in
                      if checkDomConc6 defs qhh qeh cands then Some (SVConc bestQ, cache) else None
                | [] =>
                    match scoreCands6 defs cands with
                    | None => None
                    | Some [] => None
                    | Some (s0 :: sr) =>
                        let bmin := findMinScored6 s0 sr in
                        let '(bidx, bdiv, bexpr, biv) := bmin in
                        let chosen :=
                          if checkStrict6 defs bidx bdiv bexpr biv (s0 :: sr) then Some bmin
                          else findStrict6 defs (s0 :: sr) (s0 :: sr) in
                        match chosen with
                        | None => None
                        | Some (_, cdiv, cexpr, _) =>
                            match svDivMod defs cache cexpr cdiv with
                            | None => None
                            | Some (qs, _, cache1) => if svIsGe defs qs 1 then Some (qs, cache1) else None
                            end
                        end
                    end
                end in
              match qRes with
              | None => None
              | Some (qs, cache1) =>
                  match apply6Q qs revA with
                  | None => None
                  | Some revA' =>
                      match refreshSymList defs revA' with
                      | None => None
                      | Some revA'' =>
                          match tail0 with
                          | SVD2 :: SVP20 z :: SVD2 :: SVP20 ak :: tr =>
                              match refreshSymLb defs (svSub ak qs) with
                              | None => None
                              | Some ak' =>
                                  let tail1 := SVD2 :: SVP20 z :: SVD2 :: SVP20 ak' :: tr in
                                  Some (rebuild6 tail1 revA'', cache1)
                              end
                          | _ => None
                          end
                      end
                  end
              end
          end
    end.

(* Symbolic tryRollFast *)
Fixpoint rebuildSRoll (ops : list (SymVal * N)) (cAcc : N) (v : list SVTok) : list SVTok :=
  match ops with
  | [] => v
  | [(topA, _)] => sOptPushP20 (svAddNat topA (2 * cAcc)) v
  | (topA, cC) :: rest =>
      rebuildSRoll rest (4 * cAcc + cC) (SVZ0 :: sOptPushP20 (svSubNat topA (2 * cAcc)) v)
  end.

Definition sTryRollLeaf (defs : DefTable) (hasInner : bool) (top : SymVal) (ops : list (SymVal * N)) (cur : list SVTok) (e3 : bool) :
    option (list SVTok * bool * bool) :=
  if negb hasInner then None
  else
    match sStepTailV defs false cur e3 with
    | None => None
    | Some (v2, e3', cfX) =>
        Some (rebuildSRoll ops 0 (SVZ0 :: sOptPushP20 top v2), e3', cfX)
    end.

Definition sRollStep (defs : DefTable) (hasInner hasCap : bool) (cap : N) (top : SymVal)
    (ops : list (SymVal * N)) (sep : N) (aNext : SymVal) :
    option (bool * bool * N * SymVal * list (SymVal * N)) :=
  let ok :=
    if sep =? 3 then svIsGe defs aNext 1
    else if sep =? 2 then svIsGe defs aNext 1 && (negb hasInner || (svIsGe defs top 1 && (negb hasCap || (1 <=? cap))))
    else if sep =? 1 then svIsGe defs aNext 2 && (negb hasInner || (svIsGe defs top 1 && (negb hasCap || (2 <=? cap))))
    else svIsGe defs aNext 2 && (negb hasInner || (svIsGe defs top 2 && (negb hasCap || (3 <=? cap)))) in
  if negb ok then None
  else
    let cC := 3 - sep in
    let '(topA, aOut) :=
      if sep =? 3 then (svAddNat top 1, aNext)
      else if sep =? 2 then (if hasInner then top else svAddNat top 1, aNext)
      else if sep =? 1 then (if hasInner then top else svAddNat top 2, svSubNat aNext 1)
      else (if hasInner then svSubNat top 1 else svAddNat top 2, svSubNat aNext 1) in
    let '(hasCapN, capN) :=
      if negb hasInner then (false, 0)
      else match topA with
           | SVConc tv =>
               let capT := if tv <? 1 then 0 else N.div2 (tv - 1) in
               if negb hasCap then (true, capT)
               else (true, N.min capT (N.div2 (N.div2 (cap - cC))))
           | SVSym _ _ _ lb =>
               if hasCap then
                 let cap4 := N.div2 (N.div2 (cap - cC)) in
                 if N.succ_double cap4 <=? lb then (true, cap4)
                 else
                   let capT :=
                     if svIsGe defs topA 10000000000000000000000000000000000000000 then
                       4999999999999999999999999999999999999999
                     else if 1 <=? lb then N.div2 (lb - 1)
                     else if svIsGe defs topA bigLb then N.div2 (bigLb - 1)
                     else if svIsGe defs topA 1000000 then 499999
                     else 0 in
                   (true, N.min capT cap4)
               else
                 let capT :=
                   if svIsGe defs topA 10000000000000000000000000000000000000000 then
                     4999999999999999999999999999999999999999
                   else if 1 <=? lb then N.div2 (lb - 1)
                   else if svIsGe defs topA bigLb then N.div2 (bigLb - 1)
                   else if svIsGe defs topA 1000000 then 499999
                   else 0 in
                 (true, capT)
           end in
    Some (true, hasCapN, capN, aOut, (topA, cC) :: ops).

Fixpoint sTryRollRec (defs : DefTable) (e3 : bool) (fuel : nat)
    (hasInner hasCap : bool) (cap : N) (top : SymVal) (ops : list (SymVal * N)) (cur : list SVTok) :
    option (list SVTok * bool * bool) :=
  match fuel with
  | O => sTryRollLeaf defs hasInner top ops cur e3
  | S fuel' =>
      let stepNext :=
        match cur with
        | SVD2 :: SVD2 :: SVP20 k :: r => Some (3, svAddNat k 1, r)
        | SVZ0 :: SVD2 :: SVP20 k :: r => Some (2, svAddNat k 1, r)
        | SVD2 :: SVP20 k :: r => Some (1, svAddNat k 1, r)
        | SVZ0 :: SVP20 k :: r => Some (0, svAddNat k 1, r)
        | _ => None
        end in
      match stepNext with
      | None => sTryRollLeaf defs hasInner top ops cur e3
      | Some (sep, aNext, ntail) =>
          match sRollStep defs hasInner hasCap cap top ops sep aNext with
          | None => sTryRollLeaf defs hasInner top ops cur e3
          | Some (hi', hc', cap', top', ops') =>
              match sTryRollRec defs e3 fuel' hi' hc' cap' top' ops' ntail with
              | Some res => Some res
              | None => sTryRollLeaf defs hasInner top ops cur e3
              end
          end
      end
  end.

Definition sTryRollFast (defs : DefTable) (v : list SVTok) (e3 : bool) : option (list SVTok * bool * bool) :=
  match v with
  | SVP20 k :: r => sTryRollRec defs e3 200%nat false false 0 (svAddNat k 1) [] r
  | _ => sTryRollRec defs e3 200%nat false false 0 (SVConc 0) [] v
  end.

(* Symbolic tryX3 *)
Fixpoint parseX3TailAux (fuel : nat) (ts : list SVTok) (acc : list SymVal) : option (list SymVal) :=
  match fuel with
  | O => None
  | S fuel' =>
      match ts with
      | [SVZ0] => Some acc
      | SVZ0 :: SVP20 k :: rest => parseX3TailAux fuel' rest (svAddNat k 1 :: acc)
      | _ => None
      end
  end.

Definition parseX3Tail (ts : list SVTok) (acc : list SymVal) : option (list SymVal) :=
  parseX3TailAux 200%nat ts acc.

Fixpoint rebuildX3Aux (m i : N) (nv : list SVTok) (xs : list SymVal) : list SVTok :=
  match xs with
  | [] => nv
  | b :: rest =>
      let nv1 := sOptPushP20 b nv in
      let nv2 :=
        if i + 2 =? m then SVD2 :: nv1
        else if i + 1 =? m then SVZ0 :: SVD2 :: nv1
        else SVZ0 :: nv1 in
      rebuildX3Aux m (i + 1) nv2 rest
  end.

Definition rebuildX3 (xOut : SymVal) (revB : list SymVal) : list SVTok :=
  let m := listLenN revB in
  let nv := rebuildX3Aux m 0 [SVZ0] revB in
  sOptPushP20 xOut (SVD2 :: sPushP20 (SVConc 0) (SVD2 :: sPushP20 (SVConc 0) nv)).

Fixpoint scanBX3 (defs : DefTable) (p : N) (xs : list SymVal) : option (list N) :=
  match xs with
  | [] => Some []
  | b :: rest =>
      if negb (svIsGe defs b 3) then None
      else match scanBX3 defs (4 * p) rest with
           | None => None
           | Some cqs =>
               match b with
               | SVConc n => Some ((n - 3) / (15 * p) :: cqs)
               | SVSym _ _ _ _ => Some cqs
               end
           end
  end.

Fixpoint checkDomConcX3 (defs : DefTable) (qhh qeh p : N) (xs : list SymVal) : bool :=
  match xs with
  | [] => true
  | b :: rest =>
      let ok :=
        match b with
        | SVConc _ => true
        | SVSym _ _ _ _ =>
            match svIvBounds defs b with
            | None => false
            | Some (mkTowerIv bhl bel _ _) => towerLeStrictRatio bhl bel qhh qeh (log3Ceil (15 * p) + 2)
            end
        end in
      ok && checkDomConcX3 defs qhh qeh (4 * p) rest
  end.

Fixpoint subScaleX3 (qs : SymVal) (p : N) (xs : list SymVal) : list SymVal :=
  match xs with
  | [] => []
  | b :: rest => svSub b (svScale (15 * p) qs) :: subScaleX3 qs (4 * p) rest
  end.

Fixpoint scoreX3 (defs : DefTable) (i p : N) (xs : list SymVal) : option (list (N * N * SymVal * TowerIv * SymVal)) :=
  match xs with
  | [] => Some []
  | b :: rest =>
      match svIvBounds defs b, scoreX3 defs (i + 1) (4 * p) rest with
      | Some iv, Some sr => Some ((i, 15 * p, svSubNat b 3, iv, b) :: sr)
      | _, _ => None
      end
  end.

Fixpoint findMinX3 (cur : N * N * SymVal * TowerIv * SymVal)
    (xs : list (N * N * SymVal * TowerIv * SymVal)) : N * N * SymVal * TowerIv * SymVal :=
  match xs with
  | [] => cur
  | (i, d, e, iv, b) :: rest =>
      let '(_, _, _, biv, _) := cur in
      let next :=
        if (iv_hl iv <? iv_hl biv) || ((iv_hl iv =? iv_hl biv) && (iv_el iv <? iv_el biv))
        then (i, d, e, iv, b) else cur in
      findMinX3 next rest
  end.

Fixpoint termsEqB (t1 t2 : list (N * Z)) : bool :=
  match t1, t2 with
  | [], [] => true
  | (s1, k1) :: r1, (s2, k2) :: r2 => (s1 =? s2) && intEqB k1 k2 && termsEqB r1 r2
  | _, _ => false
  end.

Definition symValEqNoLb (v1 v2 : SymVal) : bool :=
  match v1, v2 with
  | SVConc a, SVConc b => a =? b
  | SVSym d1 c1 t1 _, SVSym d2 c2 t2 _ => (d1 =? d2) && intEqB c1 c2 && termsEqB t1 t2
  | _, _ => false
  end.

Fixpoint dtFindSamePos (q x : SymVal) (dxh : N) (t : DefTable) : option positive :=
  match t with
  | DTEmpty => None
  | DTNode l v r =>
      let here :=
        match v with
        | Some sd =>
            if (iv_hl (sd_iv sd) <? 11) && (sd_dxh sd =? dxh) &&
               symValEqNoLb q (sd_q sd) && symValEqNoLb x (sd_x sd)
            then Some xH
            else None
        | None => None
        end in
      match here with
      | Some p => Some p
      | None =>
          match dtFindSamePos q x dxh l with
          | Some p => Some (xO p)
          | None =>
              match dtFindSamePos q x dxh r with
              | Some p => Some (xI p)
              | None => None
              end
          end
      end
  end.

Definition findSameDef (q x : SymVal) (dxh : N) (defs : DefTable) : option N :=
  match dtFindSamePos q x dxh defs with
  | None => None
  | Some p => Some (N.pred (N.pos p))
  end.

Definition internDefLookup (defs : DefTable) (q x : SymVal) (dxh : N) : option N :=
  match findSameDef q x dxh defs with
  | None => None
  | Some s =>
      match lookupDef s defs with
      | Some sd =>
          if (iv_hl (sd_iv sd) <? 11) && (sd_dxh sd =? dxh) &&
             symValEqNoLb q (sd_q sd) && symValEqNoLb x (sd_x sd)
          then Some s
          else None
      | None => None
      end
  end.

Fixpoint checkStrictX3 (defs : DefTable) (mi mdiv : N) (mexpr : SymVal) (miv : TowerIv)
    (xs : list (N * N * SymVal * TowerIv * SymVal)) : bool :=
  match xs with
  | [] => true
  | (i, d, e, iv, _) :: rest =>
      let ok := if i =? mi then true else exprLtDiv defs mexpr mdiv miv e d iv in
      ok && checkStrictX3 defs mi mdiv mexpr miv rest
  end.

Fixpoint findStrictX3 (defs : DefTable) (all : list (N * N * SymVal * TowerIv * SymVal))
    (xs : list (N * N * SymVal * TowerIv * SymVal)) : option (N * N * SymVal * TowerIv * SymVal) :=
  match xs with
  | [] => None
  | (i, d, e, iv, b) :: rest =>
      if checkStrictX3 defs i d e iv all then Some (i, d, e, iv, b)
      else findStrictX3 defs all rest
  end.

Definition headSym (dflt : SymVal) (xs : list SymVal) : SymVal :=
  match xs with
  | [] => dflt
  | a :: _ => a
  end.

Definition sTryX3 (matCap origLimit : N) (defs : DefTable) (nextSid : N) (cache : ModCache)
    (v : list SVTok) (e3 : bool) :
    option (bool * list SVTok * DefTable * N * ModCache) :=
  if negb e3 then None
  else match v with
       | SVP20 xk :: SVD2 :: SVP20 z1 :: SVD2 :: SVP20 z2 :: SVZ0 :: SVD2 :: SVP20 bLast :: SVD2 :: SVP20 bPrev :: rem =>
           if negb (svIsEq z1 0 && svIsEq z2 0) then None
           else match parseX3Tail rem [] with
                | None => None
                | Some revFront =>
                    let revB := revFront ++ [svAddNat bPrev 1; svAddNat bLast 1] in
                    let m := listLenN revB in
                    if m <? 5 then None
                    else
                      let x := svAddNat xk 1 in
                      let p4h := 2 * (4 ^ (m - 1)) in
                      let p4 := 2 * p4h in
                      if negb (svIsGe defs x (45 * p4 + 10) && svIsGe defs (headSym (SVConc 0) revB) 18) then None
                      else
                        match scanBX3 defs 1 revB with
                        | None => None
                        | Some concQs =>
                            match concQs with
                            | q0 :: qr =>
                                let qVal := minNatList q0 qr in
                                if qVal <? 1 then None
                                else
                                  let qIv := ivOfNat qVal in
                                  let '(mkTowerIv _ _ qhh qeh) := qIv in
                                  if negb (checkDomConcX3 defs qhh qeh 1 revB) then None
                                  else
                                    let dxh := 24537 * p4h + 1725583 in
                                    let mkOut :=
                                      if (qVal <=? matCap) && svIsConc x then
                                        Some (SVConc (3 ^ qVal * (svConcVal x + dxh) - dxh), defs, nextSid)
                                      else
                                        match svIvBounds defs x with
                                        | None => None
                                        | Some xIv =>
                                            match internDefLookup defs (SVConc qVal) x dxh with
                                            | Some oldSid =>
                                                match refreshSymLb defs (SVSym 1 (intNeg (Z.of_N dxh)) [(oldSid, 1%Z)] 0) with
                                                | None => None
                                                | Some xOut => Some (xOut, defs, nextSid)
                                                end
                                            | None =>
                                                if negb ((iv_hl qIv <? 10) && (iv_hh qIv <? 10) && (iv_hl xIv <? 11) && (iv_hh xIv <? 11)) then None
                                                else
                                                  let tw := towerMulPow3 qIv xIv dxh in
                                                  if negb ((iv_hl tw <? 11) && (iv_hh tw <? 11)) then None
                                                  else
                                                    let sd := mkSymDef tw (N.min qVal 1000000) (SVConc qVal) x dxh in
                                                    let defs1 := insertDef nextSid sd defs in
                                                    match refreshSymLb defs1 (SVSym 1 (intNeg (Z.of_N dxh)) [(nextSid, 1%Z)] 0) with
                                                    | None => None
                                                    | Some xOut => Some (xOut, defs1, nextSid + 1)
                                                    end
                                            end
                                        end in
                                    match mkOut with
                                    | None => None
                                    | Some (xOut, defs1, nextSid1) =>
                                        let qs := SVConc qVal in
                                        match refreshSymList defs1 (subScaleX3 qs 1 revB) with
                                        | None => None
                                        | Some revB' => Some (false, rebuildX3 xOut revB', defs1, nextSid1, cache)
                                        end
                                    end
                            | [] =>
                                match scoreX3 defs 0 1 revB with
                                | None => None
                                | Some [] => None
                                | Some (s0 :: sr) =>
                                    let mmin := findMinX3 s0 sr in
                                    let '(mi, mdiv, mexpr, miv, _) := mmin in
                                    let chosen :=
                                      if checkStrictX3 defs mi mdiv mexpr miv (s0 :: sr) then Some mmin
                                      else findStrictX3 defs (s0 :: sr) (s0 :: sr) in
                                    match chosen with
                                    | None => None
                                    | Some (_, cdiv, cexpr, _, cb) =>
                                        match svDomSym defs cb with
                                        | None => None
                                        | Some (domId, _) =>
                                            if domId <? origLimit then
                                              Some (true, v, defs, nextSid, cache)
                                            else
                                              match svDivMod defs cache cexpr cdiv with
                                              | None => None
                                              | Some (qs, _, cache1) =>
                                                  let dxh := 24537 * p4h + 1725583 in
                                                  if negb (svIsGe defs qs 1000000) then None
                                                  else match internDefLookup defs qs x dxh with
                                                       | Some oldSid =>
                                                           match refreshSymLb defs (SVSym 1 (intNeg (Z.of_N dxh)) [(oldSid, 1%Z)] 0),
                                                                 refreshSymList defs (subScaleX3 qs 1 revB) with
                                                           | Some xOut, Some revB' =>
                                                               Some (false, rebuildX3 xOut revB', defs, nextSid, cache1)
                                                           | _, _ => None
                                                           end
                                                       | None =>
                                                           match svIvBounds defs qs, svIvBounds defs x with
                                                           | Some qIv, Some xIv =>
                                                               if negb ((iv_hl qIv <? 10) && (iv_hh qIv <? 10) && (iv_hl xIv <? 11) && (iv_hh xIv <? 11)) then None
                                                               else
                                                                 let tw := towerMulPow3 qIv xIv dxh in
                                                                 if negb ((iv_hl tw <? 11) && (iv_hh tw <? 11)) then None
                                                                 else
                                                                   let sd := mkSymDef tw 1000000 qs x dxh in
                                                                   let defs1 := insertDef nextSid sd defs in
                                                                   match refreshSymLb defs1 (SVSym 1 (intNeg (Z.of_N dxh)) [(nextSid, 1%Z)] 0),
                                                                         refreshSymList defs1 (subScaleX3 qs 1 revB) with
                                                                   | Some xOut, Some revB' =>
                                                                       Some (false, rebuildX3 xOut revB', defs1, nextSid + 1, cache1)
                                                                   | _, _ => None
                                                                   end
                                                           | _, _ => None
                                                           end
                                                       end
                                              end
                                        end
                                    end
                                end
                            end
                        end
                end
       | _ => None
       end.

Record TowerSymState : Type := mkTowerSymState {
  ts_head4 : bool;
  ts_v : list SVTok;
  ts_e3 : bool;
  ts_defs : DefTable;
  ts_nextSid : N;
  ts_cache : ModCache;
  ts_done : bool
}.

Definition stepTowerSym (matCap origLimit : N) (st : TowerSymState) : option TowerSymState :=
  let '(mkTowerSymState h4 v e3 defs nsid cache done) := st in
  if done then Some st
  else
    let tryFast :=
      if h4 then None
      else match sTryX3 matCap origLimit defs nsid cache v e3 with
           | Some (true, v', defs', nsid', cache') =>
               Some (mkTowerSymState false v' true defs' nsid' cache' true)
           | Some (false, v', defs', nsid', cache') =>
               Some (mkTowerSymState false v' true defs' nsid' cache' false)
           | None =>
               match sTry6Cycle defs cache v with
               | Some (v', cache') =>
                   Some (mkTowerSymState false v' e3 defs nsid cache' false)
               | None =>
                   match sTryRollFast defs v e3 with
                   | Some (v', e3', h4') =>
                       Some (mkTowerSymState h4' v' e3' defs nsid cache false)
                   | None => None
                   end
               end
           end in
    match tryFast with
    | Some st' => Some st'
    | None =>
        match sStepTailV defs false v e3 with
        | None => None
        | Some (v', e3', cf) =>
            let v'' := if h4 then SVZ0 :: v' else v' in
            Some (mkTowerSymState cf v'' e3' defs nsid cache false)
        end
    end.

Fixpoint iter_opt_pos {A : Type} (f : A -> option A) (p : positive) (x : A) : option A :=
  match p with
  | xH => f x
  | xO p' =>
      match iter_opt_pos f p' x with
      | None => None
      | Some x1 => iter_opt_pos f p' x1
      end
  | xI p' =>
      match iter_opt_pos f p' x with
      | None => None
      | Some x1 =>
          match iter_opt_pos f p' x1 with
          | None => None
          | Some x2 => f x2
          end
      end
  end.

Definition runTowerSymPos (matCap origLimit : N) (steps : positive) (st : TowerSymState) : option TowerSymState :=
  iter_opt_pos (stepTowerSym matCap origLimit) steps st.

Definition clearCache (st : TowerSymState) : TowerSymState :=
  mkTowerSymState (ts_head4 st) (ts_v st) (ts_e3 st) (ts_defs st) (ts_nextSid st) MCEmpty (ts_done st).

Definition runTowerSymChunked (matCap origLimit : N) (nChunks remSteps : positive) (st : TowerSymState) : option TowerSymState :=
  let stepChunk s :=
    match iter_opt_pos (stepTowerSym matCap origLimit) 1000%positive s with
    | None => None
    | Some s' => Some (clearCache s')
    end in
  match iter_opt_pos stepChunk nChunks st with
  | None => None
  | Some sMid => iter_opt_pos (stepTowerSym matCap origLimit) remSteps sMid
  end.

Definition mkM5Init (rVal : N) : TowerSymState :=
  let d0 := mkSymDef (mkTowerIv 11 100 11 101) 1000000 (SVConc 1000000) (SVConc 1) 0 in
  let d1 := mkSymDef (mkTowerIv 11 200 11 201) 1000000 (SVConc 1000000) (SVConc 1) 0 in
  let d2 := mkSymDef (mkTowerIv 11 300 11 301) 1000000 (SVConc 1000000) (SVConc 1) 0 in
  let d3 := mkSymDef (mkTowerIv 11 400 11 401) 1000000 (SVConc 1000000) (SVConc 1) 0 in
  let d4 := mkSymDef (mkTowerIv 11 500 11 501) 1000000 (SVConc 1000000) (SVConc 1) 0 in
  let defs : DefTable :=
    insertDef 4 d4 (insertDef 3 d3 (insertDef 2 d2 (insertDef 1 d1 (insertDef 0 d0 DTEmpty)))) in
  let z0 := SVSym 1 0%Z [(0, 1%Z)] hugeLb in
  let z1 := SVSym 1 0%Z [(1, 1%Z)] hugeLb in
  let z2 := SVSym 1 0%Z [(2, 1%Z)] hugeLb in
  let z3 := SVSym 1 0%Z [(3, 1%Z)] hugeLb in
  let z4 := SVSym 1 0%Z [(4, 1%Z)] hugeLb in
  let v := rebuildX3 z4 [SVConc rVal; z0; z1; z2; z3] in
  mkTowerSymState false v true defs 5 MCEmpty false.

Definition mkEntryStart : TowerSymState :=
  mkTowerSymState false [] false DTEmpty 0 MCEmpty false.

(* -------------------------------------------------------------------------- *)
(* 0.10. Strict Entry & Exit Checkers                                         *)
(* -------------------------------------------------------------------------- *)

Fixpoint checkInterSmallTerms (defs : DefTable) (boundH boundE : N) (ts : list (N * Z)) : bool :=
  match ts with
  | [] => true
  | (s, k) :: rest =>
      (5 <=? s) &&
      match lookupDef s defs with
      | None => false
      | Some (mkSymDef (mkTowerIv _ _ shh seh) _ _ _ _) =>
          towerLeStrictRatio boundH boundE shh seh (log3Ceil (intNatAbs k) + 10) &&
          checkInterSmallTerms defs boundH boundE rest
      end
  end.

Fixpoint splitOrigTerm (origK : N) (ts : list (N * Z)) : option (Z * list (N * Z)) :=
  match ts with
  | [] => None
  | (s, k) :: rest =>
      if s =? origK then Some (k, rest)
      else match splitOrigTerm origK rest with
           | None => None
           | Some (ck, r') => Some (ck, (s, k) :: r')
           end
  end.

Definition checkDiagSlot (defs : DefTable) (origK : N) (allow39 : bool) (v : SymVal) : bool :=
  match v with
  | SVConc _ => false
  | SVSym den c ts _ =>
      if den =? 0 then false
      else match splitOrigTerm origK ts with
           | None => false
           | Some (ck, restTs) =>
               let okCoeff :=
                 intEqB ck (Z.of_N den) ||
                 (allow39 && (intEqB ck (Z.of_N (3 * den)) || intEqB ck (Z.of_N (9 * den)))) in
               let okC :=
                 if intIsZero c then true
                 else
                   let '(mkTowerIv _ _ chh ceh) := ivOfNat (intNatAbs c) in
                   towerLeStrictRatio 9 3550 chh ceh 10 in
               let okRest :=
                 (listLenN restTs <=? 80) &&
                 (den <=? 1000000) &&
                 checkInterSmallTerms defs 9 3550 restTs in
               okCoeff && okC && okRest
           end
  end.

Definition checkEntryInvM5StateStrict (st : TowerSymState) : bool :=
  match st with
  | mkTowerSymState false
      (SVP20 xk :: SVD2 :: SVP20 z1 :: SVD2 :: SVP20 z2 :: SVZ0 :: SVD2 :: SVP20 bLast :: SVD2 :: SVP20 bPrev :: rem)
      true defs _ _ _ =>
      if negb (svIsEq z1 0 && svIsEq z2 0) then false
      else match parseX3Tail rem [] with
           | Some [b0; b1; b2] =>
               let x := svAddNat xk 1 in
               let b3 := svAddNat bPrev 1 in
               let b4 := svAddNat bLast 1 in
               match svIvBounds defs x, svIvBounds defs b0, svIvBounds defs b1,
                     svIvBounds defs b2, svIvBounds defs b3, svIvBounds defs b4 with
               | Some (mkTowerIv _ _ xhh xeh),
                 Some (mkTowerIv h0l e0l h0h e0h),
                 Some (mkTowerIv h1l e1l h1h e1h),
                 Some (mkTowerIv h2l e2l h2h e2h),
                 Some (mkTowerIv h3l e3l h3h e3h),
                 Some (mkTowerIv h4l e4l h4h e4h) =>
                   svIsGe defs x 92170 &&
                   (((xhh =? 9) && (xeh <=? 4000)) || towerLeStrictRatio 9 4000 xhh xeh 0) &&
                   (h0l =? 9) && (4500 <=? e0l) &&
                   towerLeStrictRatio h1l e1l h0h e0h 105 &&
                   towerLeStrictRatio h2l e2l h1h e1h 105 &&
                   towerLeStrictRatio h3l e3l h2h e2h 105 &&
                   towerLeStrictRatio h4l e4l h3h e3h 105 &&
                   (h4h =? 10) && (e4h + 1 <=? e0l)
               | _, _, _, _, _, _ => false
               end
           | _ => false
           end
  | _ => false
  end.

Definition checkM5ExitStateStrict (st : TowerSymState) : bool :=
  match st with
  | mkTowerSymState false
      (SVP20 xk :: SVD2 :: SVP20 z1 :: SVD2 :: SVP20 z2 :: SVZ0 :: SVD2 :: SVP20 bLast :: SVD2 :: SVP20 bPrev :: rem)
      true defs _ _ true =>
      if negb (svIsEq z1 0 && svIsEq z2 0) then false
      else match parseX3Tail rem [] with
           | Some [b0; b1; b2] =>
               let x := svAddNat xk 1 in
               let b3 := svAddNat bPrev 1 in
               let b4 := svAddNat bLast 1 in
               let okX :=
                 svIsGe defs x 92170 &&
                 match svIvBounds defs x with
                 | Some (mkTowerIv _ _ xhh xeh) =>
                     ((xhh =? 9) && (xeh <=? 3600)) || towerLeStrictRatio 9 3600 xhh xeh 0
                 | None => false
                 end in
               okX &&
               checkDiagSlot defs 0 false b0 &&
               checkDiagSlot defs 1 false b1 &&
               checkDiagSlot defs 2 false b2 &&
               checkDiagSlot defs 3 false b3 &&
               checkDiagSlot defs 4 true b4
           | _ => false
           end
  | _ => false
  end.

(* -------------------------------------------------------------------------- *)
(* 0.11. Semantic Evaluation Predicates & InvM5 Invariant                     *)
(* -------------------------------------------------------------------------- *)

Definition tierScale (T : N -> N) (e : N) : N :=
  if e <=? 150 then (if e <=? 99 then T 0 / 3 ^ 30 else if e <=? 101 then T 0 else 3 ^ 30 * T 0)
  else if e <=? 250 then (if e <=? 199 then T 1 / 3 ^ 30 else if e <=? 201 then T 1 else 3 ^ 30 * T 1)
  else if e <=? 350 then (if e <=? 299 then T 2 / 3 ^ 30 else if e <=? 301 then T 2 else 3 ^ 30 * T 2)
  else if e <=? 450 then (if e <=? 399 then T 3 / 3 ^ 30 else if e <=? 401 then T 3 else 3 ^ 30 * T 3)
  else (if e <=? 499 then T 4 / 3 ^ 30 else if e <=? 501 then T 4 else 3 ^ 30 * T 4).

Definition scaleVal (T : N -> N) (h e : N) : N :=
  if h =? 11 then tierScale T e else tower3 h e.

Definition TierOk (T : N -> N) : Prop :=
  tower3 9 4500 <= T 0 /\
  3 ^ 100 * T 0 <= T 1 /\ 3 ^ 100 * T 1 <= T 2 /\ 3 ^ 100 * T 2 <= T 3 /\ 3 ^ 100 * T 3 <= T 4.

Fixpoint sumTerms (env : N -> N) (ts : list (N * Z)) : Z :=
  match ts with
  | [] => 0%Z
  | (s, k) :: rest => (k * Z.of_N (env s) + sumTerms env rest)%Z
  end.

Definition evalSymVal (env : N -> N) (v : SymVal) (val : N) : Prop :=
  match v with
  | SVConc n => val = n
  | SVSym den c ts lb =>
      0 < den /\ lb <= val /\ Z.of_N (val * den) = (c + sumTerms env ts)%Z
  end.

Definition EvalTok (env : N -> N) (a : SVTok) (b : VTok) : Prop :=
  match a, b with
  | SVZ0, VZ0 => True
  | SVD2, VD2 => True
  | SVP20 sv, VP20 k => evalSymVal env sv k
  | _, _ => False
  end.

Fixpoint EvalToks (env : N -> N) (xs : list SVTok) (ys : list VTok) : Prop :=
  match xs, ys with
  | [], [] => True
  | a :: xr, b :: yr => EvalTok env a b /\ EvalToks env xr yr
  | _, _ => False
  end.

Definition DefsOk (origLimit : N) (T env : N -> N) (defs : DefTable) (nextSid : N) : Prop :=
  origLimit <= nextSid /\
  forall sid sd, lookupDef sid defs = Some sd ->
    sid < nextSid /\
    scaleVal T (iv_hl (sd_iv sd)) (iv_el (sd_iv sd)) <= env sid /\
    env sid <= scaleVal T (iv_hh (sd_iv sd)) (iv_eh (sd_iv sd)) /\
    (iv_hl (sd_iv sd) < 11 ->
       exists qVal xVal,
         evalSymVal env (sd_q sd) qVal /\
         evalSymVal env (sd_x sd) xVal /\
         sd_v3 sd <= qVal /\
         env sid = 3 ^ qVal * (xVal + sd_dxh sd)).

Definition CacheOk (env : N -> N) (cache : ModCache) : Prop :=
  forall sid m v, cacheLookup sid m cache = Some v -> 1 < m /\ env sid mod m = v.

Definition InvM5 (x t0 t1 t2 t3 t4 : N) : Prop :=
  92170 <= x /\ x <= tower3 9 4000 /\
  tower3 9 4500 <= t0 /\
  3 ^ 101 * t0 <= t1 /\ 3 ^ 102 * t1 <= t2 /\ 3 ^ 103 * t2 <= t3 /\ 3 ^ 104 * t3 <= t4 /\
  t4 <= 3 ^ (t0 / 20).

Definition mkM5Raw (x t0 t1 t2 t3 t4 : N) : RawState :=
  REra false (rebuildX3State x [t0; t1; t2; t3; t4]) true.

(* ========================================================================== *)
(* Part 1A: Tape Helpers, Base TM Rules, Entry, and stepEraV Soundness        *)
(* ========================================================================== *)

Lemma zero_cons_0inf : S0 >> const S0 = const S0.
Proof. symmetry. apply const_unfold. Qed.

Definition ptrans {c1 c2 c3 : Q * tape}
    (h1 : c1 -[ tm ]->+ c2) (h2 : c2 -[ tm ]->+ c3) : c1 -[ tm ]->+ c3 :=
  progress_trans tm c1 c2 c3 h1 h2.

Definition ps_trans {c1 c2 c3 : Q * tape}
    (h1 : c1 -[ tm ]->+ c2) (h2 : c2 -[ tm ]->* c3) : c1 -[ tm ]->+ c3 :=
  progress_evstep_trans tm c1 c2 c3 h1 h2.

Definition sp_trans {c1 c2 c3 : Q * tape}
    (h1 : c1 -[ tm ]->* c2) (h2 : c2 -[ tm ]->+ c3) : c1 -[ tm ]->+ c3 :=
  evstep_progress_trans tm c1 c2 c3 h1 h2.

Definition s_trans {c1 c2 c3 : Q * tape}
    (h1 : c1 -[ tm ]->* c2) (h2 : c2 -[ tm ]->* c3) : c1 -[ tm ]->* c3 :=
  evstep_trans tm c1 c2 c3 h1 h2.

Definition p_to_s {c1 c2 : Q * tape} (h : c1 -[ tm ]->+ c2) : c1 -[ tm ]->* c2 :=
  progress_evstep tm c1 c2 h.

(* Fast single-step lemmas for the conjugated internal machine tm *)
Lemma tm_A0 : tm (A, S0) = Some (S1, R, B). Proof. reflexivity. Qed.
Lemma tm_A1 : tm (A, S1) = Some (S1, L, D). Proof. reflexivity. Qed.
Lemma tm_B0 : tm (B, S0) = Some (S1, R, C). Proof. reflexivity. Qed.
Lemma tm_B1 : tm (B, S1) = Some (S1, R, E). Proof. reflexivity. Qed.
Lemma tm_C0 : tm (C, S0) = Some (S1, L, A). Proof. reflexivity. Qed.
Lemma tm_C1 : tm (C, S1) = Some (S0, R, A). Proof. reflexivity. Qed.
Lemma tm_D0 : tm (D, S0) = Some (S1, R, C). Proof. reflexivity. Qed.
Lemma tm_D1 : tm (D, S1) = Some (S0, L, B). Proof. reflexivity. Qed.
Lemma tm_E0 : tm (E, S0) = Some (S0, L, A). Proof. reflexivity. Qed.
Lemma tm_E1 : tm (E, S1) = Some (S1, R, F). Proof. reflexivity. Qed.
Lemma tm_F0 : tm (F, S0) = None.            Proof. reflexivity. Qed.
Lemma tm_F1 : tm (F, S1) = Some (S1, R, B). Proof. reflexivity. Qed.

Ltac tm_step_one :=
  lazymatch goal with
  | |- (A, (?l, S0, ?r)) -[ tm ]-> _ => apply (@step_right tm A B S0 S1 l r tm_A0)
  | |- (A, (?l, S1, ?r)) -[ tm ]-> _ => apply (@step_left  tm A D S1 S1 l r tm_A1)
  | |- (B, (?l, S0, ?r)) -[ tm ]-> _ => apply (@step_right tm B C S0 S1 l r tm_B0)
  | |- (B, (?l, S1, ?r)) -[ tm ]-> _ => apply (@step_right tm B E S1 S1 l r tm_B1)
  | |- (C, (?l, S0, ?r)) -[ tm ]-> _ => apply (@step_left  tm C A S0 S1 l r tm_C0)
  | |- (C, (?l, S1, ?r)) -[ tm ]-> _ => apply (@step_right tm C A S1 S0 l r tm_C1)
  | |- (D, (?l, S0, ?r)) -[ tm ]-> _ => apply (@step_right tm D C S0 S1 l r tm_D0)
  | |- (D, (?l, S1, ?r)) -[ tm ]-> _ => apply (@step_left  tm D B S1 S0 l r tm_D1)
  | |- (E, (?l, S0, ?r)) -[ tm ]-> _ => apply (@step_left  tm E A S0 S0 l r tm_E0)
  | |- (E, (?l, S1, ?r)) -[ tm ]-> _ => apply (@step_right tm E F S1 S1 l r tm_E1)
  | |- (F, (?l, S1, ?r)) -[ tm ]-> _ => apply (@step_right tm F B S1 S1 l r tm_F1)
  end.

Lemma hd_const_sym (x : Sym) : hd (const x) = x. Proof. reflexivity. Qed.
Lemma tl_const_sym (x : Sym) : tl (const x) = const x. Proof. reflexivity. Qed.

Ltac norm_tape_step :=
  cbn [move_left move_right hd tl];
  repeat (rewrite hd_const_sym || rewrite tl_const_sym || rewrite zero_cons_0inf).

Ltac step_ev :=
  eapply evstep_step; [tm_step_one | norm_tape_step].

Tactic Notation "exec_prog" integer(n) :=
  eapply progress_intro; [tm_step_one | norm_tape_step];
  do n step_ev;
  apply evstep_refl.

(* N.iter helpers for repSymN and rep20 *)
Lemma repSymN_0 (b : Sym) (s : side) : repSymN b 0 s = s.
Proof. reflexivity. Qed.

Lemma repSymN_succ (b : Sym) (n : N) (s : side) :
  repSymN b (n + 1) s = b >> repSymN b n s.
Proof.
  unfold repSymN. rewrite N.add_1_r, N.iter_succ. reflexivity.
Qed.

Lemma repSymN_add (b : Sym) (m n : N) (s : side) :
  repSymN b (m + n) s = repSymN b m (repSymN b n s).
Proof.
  induction m using N.peano_ind.
  - rewrite N.add_0_l, repSymN_0. reflexivity.
  - rewrite <- N.add_1_r, <- N.add_assoc, (N.add_comm 1 n), N.add_assoc.
    rewrite !repSymN_succ, IHm. reflexivity.
Qed.

Lemma repSymN_one_cons (b : Sym) (n : N) (s : side) :
  repSymN b n (b >> s) = repSymN b (n + 1) s.
Proof.
  rewrite repSymN_add. reflexivity.
Qed.

Lemma rep20_0 (acc : list N) : rep20 0 acc = acc.
Proof. reflexivity. Qed.

Lemma rep20_succ (n : N) (acc : list N) :
  rep20 (n + 1) acc = 2 :: 0 :: rep20 n acc.
Proof.
  unfold rep20. rewrite N.add_1_r, N.iter_succ. reflexivity.
Qed.

Lemma rep20_1 (acc : list N) : rep20 1 acc = 2 :: 0 :: acc.
Proof. reflexivity. Qed.

Lemma rep20_add (a b : N) (acc : list N) :
  rep20 (a + b) acc = rep20 a (rep20 b acc).
Proof.
  induction a using N.peano_ind.
  - rewrite N.add_0_l, rep20_0. reflexivity.
  - rewrite <- N.add_1_r, <- N.add_assoc, (N.add_comm 1 b), N.add_assoc.
    rewrite !rep20_succ, IHa. reflexivity.
Qed.

Lemma rep20_add_one_right (a : N) (tail : list N) :
  rep20 a (2 :: 0 :: tail) = rep20 (a + 1) tail.
Proof.
  rewrite rep20_add. reflexivity.
Qed.

Lemma encLeft_nil : encLeft1 [] = const S0.
Proof. reflexivity. Qed.

Lemma encLeft_zero (L : list N) : encLeft1 (0 :: L) = S1 >> S0 >> encLeft1 L.
Proof. reflexivity. Qed.

Lemma encLeft_succ (a : N) (L : list N) :
  encLeft1 ((a + 1) :: L) = S1 >> encLeft1 (a :: L).
Proof.
  simpl. rewrite repSymN_succ. reflexivity.
Qed.

Lemma encRight_nil : encRight1 [] = const S0.
Proof. reflexivity. Qed.

Lemma encRight_cons (d : N) (R : list N) :
  encRight1 (d :: R) = repSymN S1 (d + 1) (S0 >> encRight1 R).
Proof. reflexivity. Qed.

Lemma encRight_zero (R : list N) : encRight1 (0 :: R) = S1 >> S0 >> encRight1 R.
Proof. reflexivity. Qed.

Lemma encRight_succ (d : N) (R : list N) :
  encRight1 ((d + 1) :: R) = S1 >> encRight1 (d :: R).
Proof.
  simpl. rewrite repSymN_succ. reflexivity.
Qed.

Lemma expandV_push0 (ts : list VTok) (e3 : bool) :
  expandV (push0 ts) e3 = 0 :: expandV ts e3.
Proof. reflexivity. Qed.

Lemma expandV_pushP20 (k : N) (ts : list VTok) (e3 : bool) :
  expandV (pushP20 k ts) e3 = rep20 (k + 1) (expandV ts e3).
Proof.
  destruct ts as [| hd rest]; [reflexivity |].
  destruct hd as [| | m]; [reflexivity | reflexivity |].
  simpl. replace (k + 1 + m + 1) with ((k + 1) + (m + 1)) by lia.
  rewrite rep20_add. reflexivity.
Qed.

Lemma expandV_optPushP20 (a : N) (ts : list VTok) (e3 : bool) :
  expandV (optPushP20 a ts) e3 = rep20 a (expandV ts e3).
Proof.
  unfold optPushP20. destruct (a =? 0) eqn:Ha.
  - apply N.eqb_eq in Ha. subst. reflexivity.
  - apply N.eqb_neq in Ha. rewrite expandV_pushP20.
    replace (a - 1 + 1) with a by lia. reflexivity.
Qed.

Lemma expandV_push2 (ts : list VTok) (e3 : bool) :
  expandV (push2 ts) e3 = 2 :: expandV ts e3.
Proof.
  destruct ts as [| hd rest]; [reflexivity |].
  destruct hd; [| reflexivity | reflexivity].
  simpl. rewrite expandV_pushP20. reflexivity.
Qed.

(* Concrete machine configurations (state D = 3, state C = 2, state B = 1) *)
Definition cfg_D (L R : list N) : Q * tape :=
  encLeft1 L <{{D}} encRight1 R.

Definition cfg_B (L R : list N) : Q * tape :=
  encLeft1 L {{C}}> encRight1 R.

Definition incTop (L : list N) : list N :=
  match L with
  | [] => [0]
  | a :: Lrest => (a + 1) :: Lrest
  end.

Definition bumpTop (d : N) (L : list N) : list N :=
  match L with
  | [] => if d =? 0 then [] else [d - 1]
  | a :: Lrest => (a + d) :: Lrest
  end.

Lemma one_cons_encLeft1 (L : list N) :
  S1 >> encLeft1 L = encLeft1 (incTop L).
Proof.
  destruct L as [| a Lrest].
  - cbn [incTop encLeft1 repSymN]. rewrite zero_cons_0inf. reflexivity.
  - cbn [incTop encLeft1]. rewrite (repSymN_succ S1 (a + 1)). reflexivity.
Qed.

Lemma ones_append_encLeft1 (d : N) (L : list N) :
  repSymN S1 d (encLeft1 L) = encLeft1 (bumpTop d L).
Proof.
  induction d using N.peano_ind.
  - rewrite repSymN_0. destruct L as [| a Lrest]; [reflexivity | simpl; rewrite N.add_0_r; reflexivity].
  - rewrite <- N.add_1_r, repSymN_succ, IHd, one_cons_encLeft1.
    destruct L as [| a Lrest].
    + simpl. destruct (d =? 0) eqn:Hd.
      * apply N.eqb_eq in Hd. subst. reflexivity.
      * apply N.eqb_neq in Hd.
        destruct (d + 1 =? 0) eqn:Hd1; [apply N.eqb_eq in Hd1; lia |].
        simpl. f_equal. lia.
    + simpl. f_equal. lia.
Qed.

(* State-and-mirror conjugation transport between tm and target_tm *)
Definition conjCfg (c : Q * tape) : Q * tape :=
  match c with
  | (q, (l, h, r)) => (statePerm q, (r, h, l))
  end.

Lemma statePerm_inv (q : Q) : statePerm (statePermInv q) = q.
Proof. destruct q; reflexivity. Qed.

Lemma step_conjCfg (c1 c2 : Q * tape) :
  c1 -[ tm ]-> c2 -> conjCfg c1 -[ target_tm ]-> conjCfg c2.
Proof.
  intro H. destruct H as [q q' s s' l r Htm | q q' s s' l r Htm].
  - unfold tm in Htm. cbn [fst snd] in Htm.
    destruct (target_tm (statePerm q, s)) as [[[s0 d0] q0] |] eqn:Ht; [| discriminate Htm].
    inversion Htm; subst s0 q'; clear Htm.
    destruct d0; [discriminate |].
    cbn [conjCfg move_left move_right]. rewrite statePerm_inv.
    exact (@step_right target_tm (statePerm q) q0 s s' r l Ht).
  - unfold tm in Htm. cbn [fst snd] in Htm.
    destruct (target_tm (statePerm q, s)) as [[[s0 d0] q0] |] eqn:Ht; [| discriminate Htm].
    inversion Htm; subst s0 q'; clear Htm.
    destruct d0; [| discriminate].
    cbn [conjCfg move_left move_right]. rewrite statePerm_inv.
    exact (@step_left target_tm (statePerm q) q0 s s' r l Ht).
Qed.

Lemma multistep_conjCfg (c1 c2 : Q * tape) :
  c1 -[ tm ]->* c2 -> conjCfg c1 -[ target_tm ]->* conjCfg c2.
Proof.
  intro H. induction H as [c | c c' c'' Hs _ IH].
  - apply evstep_refl.
  - eapply evstep_step; [apply step_conjCfg; exact Hs | exact IH].
Qed.

Lemma progress_conjCfg (c1 c2 : Q * tape) :
  c1 -[ tm ]->+ c2 -> conjCfg c1 -[ target_tm ]->+ conjCfg c2.
Proof.
  intro H. induction H as [c c' Hs | c c' c'' Hs _ IH].
  - apply progress_base. apply step_conjCfg. exact Hs.
  - eapply progress_step; [apply step_conjCfg; exact Hs | exact IH].
Qed.

(* Single-step lemmas for target_tm *)
Lemma target_A0 : target_tm (A, S0) = Some (S1, R, B). Proof. reflexivity. Qed.
Lemma target_A1 : target_tm (A, S1) = Some (S0, L, B). Proof. reflexivity. Qed.
Lemma target_B0 : target_tm (B, S0) = Some (S1, L, C). Proof. reflexivity. Qed.
Lemma target_B1 : target_tm (B, S1) = Some (S1, R, E). Proof. reflexivity. Qed.
Lemma target_C0 : target_tm (C, S0) = Some (S1, L, A). Proof. reflexivity. Qed.
Lemma target_C1 : target_tm (C, S1) = Some (S1, L, D). Proof. reflexivity. Qed.
Lemma target_D0 : target_tm (D, S0) = Some (S0, R, B). Proof. reflexivity. Qed.
Lemma target_D1 : target_tm (D, S1) = Some (S1, L, F). Proof. reflexivity. Qed.
Lemma target_E0 : target_tm (E, S0) = Some (S1, L, A). Proof. reflexivity. Qed.
Lemma target_E1 : target_tm (E, S1) = Some (S0, R, C). Proof. reflexivity. Qed.
Lemma target_F1 : target_tm (F, S1) = Some (S1, L, C). Proof. reflexivity. Qed.

Ltac target_step_one :=
  lazymatch goal with
  | |- (A, (?l, S0, ?r)) -[ target_tm ]-> _ => apply (@step_right target_tm A B S0 S1 l r target_A0)
  | |- (A, (?l, S1, ?r)) -[ target_tm ]-> _ => apply (@step_left  target_tm A B S1 S0 l r target_A1)
  | |- (B, (?l, S0, ?r)) -[ target_tm ]-> _ => apply (@step_left  target_tm B C S0 S1 l r target_B0)
  | |- (B, (?l, S1, ?r)) -[ target_tm ]-> _ => apply (@step_right target_tm B E S1 S1 l r target_B1)
  | |- (C, (?l, S0, ?r)) -[ target_tm ]-> _ => apply (@step_left  target_tm C A S0 S1 l r target_C0)
  | |- (C, (?l, S1, ?r)) -[ target_tm ]-> _ => apply (@step_left  target_tm C D S1 S1 l r target_C1)
  | |- (D, (?l, S0, ?r)) -[ target_tm ]-> _ => apply (@step_right target_tm D B S0 S0 l r target_D0)
  | |- (D, (?l, S1, ?r)) -[ target_tm ]-> _ => apply (@step_left  target_tm D F S1 S1 l r target_D1)
  | |- (E, (?l, S0, ?r)) -[ target_tm ]-> _ => apply (@step_left  target_tm E A S0 S1 l r target_E0)
  | |- (E, (?l, S1, ?r)) -[ target_tm ]-> _ => apply (@step_right target_tm E C S1 S0 l r target_E1)
  | |- (F, (?l, S1, ?r)) -[ target_tm ]-> _ => apply (@step_left  target_tm F C S1 S1 l r target_F1)
  end.

(* Entry: 9 steps from c0 to conjCfg (encodeRaw rawStart) *)
Lemma entry_steps_9 : c0 -[ target_tm ]->* conjCfg (encodeRaw rawStart).
Proof.
  unfold c0, tape0, q0, s0, conjCfg, encodeRaw, rawStart, expandV.
  cbn [statePerm encLeft1 encRight1 repSymN N.add Pos.add Pos.succ N.iter Pos.iter hd tl].
  repeat rewrite <- const_unfold.
  do 9 (eapply evstep_step; [target_step_one | norm_tape_step; repeat rewrite <- const_unfold]).
  apply evstep_refl.
Qed.

(* Base macro rules on cfg_D and cfg_B *)
Lemma step_D_nil (R : list N) :
  cfg_D [] R -[ tm ]->+ cfg_B [0] R.
Proof.
  unfold cfg_D, cfg_B.
  rewrite encLeft_nil, encLeft_zero, encLeft_nil, zero_cons_0inf.
  norm_tape_step.
  destruct (encRight1 R) as [h r] eqn:Er.
  apply progress_base. tm_step_one.
Qed.

Lemma step_D_zero_cons (Lrest : list N) (d : N) (Rt : list N) :
  cfg_D (0 :: Lrest) (d :: Rt) -[ tm ]->+ cfg_D Lrest ((d + 2) :: Rt).
Proof.
  unfold cfg_D.
  rewrite encLeft_zero.
  replace (d + 2) with ((d + 1) + 1) by lia.
  rewrite encRight_succ, encRight_succ.
  norm_tape_step.
  destruct (encLeft1 Lrest) as [hl rl] eqn:El.
  destruct (d =? 0) eqn:Hd.
  - apply N.eqb_eq in Hd. subst. rewrite encRight_zero.
    exec_prog 3.
  - apply N.eqb_neq in Hd.
    replace d with ((d - 1) + 1) by lia.
    rewrite encRight_succ.
    exec_prog 3.
Qed.

Lemma step_D_one (Lrest R : list N) :
  cfg_D (1 :: Lrest) R -[ tm ]->+ cfg_B (incTop Lrest) (0 :: R).
Proof.
  unfold cfg_D, cfg_B.
  change 1 with (0 + 1).
  rewrite encLeft_succ, encLeft_zero, <- one_cons_encLeft1, encRight_zero.
  norm_tape_step.
  exec_prog 4.
Qed.

Lemma step_D_add_two (a : N) (Lrest R : list N) :
  cfg_D ((a + 2) :: Lrest) R -[ tm ]->+ cfg_D (a :: Lrest) (0 :: R).
Proof.
  unfold cfg_D.
  replace (a + 2) with ((a + 1) + 1) by lia.
  rewrite encLeft_succ, encLeft_succ, encRight_zero.
  norm_tape_step.
  destruct (encLeft1 (a :: Lrest)) as [hl rl] eqn:El.
  exec_prog 3.
Qed.

Lemma peel_D_2 (Lrest R : list N) :
  cfg_D (2 :: Lrest) R -[ tm ]->+ cfg_D Lrest (2 :: R).
Proof.
  exact (ptrans (step_D_add_two 0 Lrest R) (step_D_zero_cons Lrest 0 R)).
Qed.

Lemma peel_D_4 (Lrest R : list N) :
  cfg_D (4 :: Lrest) R -[ tm ]->+ cfg_D Lrest (2 :: 0 :: R).
Proof.
  exact (ptrans (step_D_add_two 2 Lrest R) (peel_D_2 Lrest (0 :: R))).
Qed.

Lemma peel_D_6 (Lrest R : list N) :
  cfg_D (6 :: Lrest) R -[ tm ]->+ cfg_D Lrest (2 :: 0 :: 0 :: R).
Proof.
  exact (ptrans (step_D_add_two 4 Lrest R) (peel_D_4 Lrest (0 :: R))).
Qed.

Lemma step_B_succ_nil (a : N) (Lrest : list N) :
  cfg_B ((a + 1) :: Lrest) [] -[ tm ]->+ cfg_D (a :: Lrest) [1].
Proof.
  unfold cfg_B, cfg_D.
  rewrite encLeft_succ, encRight_nil.
  change [1] with [0 + 1].
  rewrite encRight_succ, encRight_zero, encRight_nil, zero_cons_0inf.
  norm_tape_step.
  destruct (a =? 0) eqn:Ha.
  - apply N.eqb_eq in Ha. subst. rewrite encLeft_zero.
    norm_tape_step. exec_prog 1.
  - apply N.eqb_neq in Ha.
    replace a with ((a - 1) + 1) by lia.
    rewrite encLeft_succ. norm_tape_step. exec_prog 1.
Qed.

Lemma step_B_shift (d : N) (sL sR : side) :
  (sL {{C}}> repSymN S1 (d + 1) (S0 >> sR)) -[ tm ]->+
  ((S1 >> S0 >> repSymN S1 d sL) {{B}}> sR).
Proof.
  revert sL. induction d using N.peano_ind; intro sL.
  - rewrite repSymN_succ, !repSymN_0. norm_tape_step.
    destruct sR as [hr rr].
    exec_prog 1.
  - rewrite <- N.add_1_r.
    rewrite (repSymN_succ S1 (d + 1)), (repSymN_succ S1 d).
    assert (h3 : (sL {{C}}> (S1 >> S1 >> repSymN S1 d (S0 >> sR))) -[ tm ]->+
                 ((S1 >> sL) {{C}}> (S1 >> repSymN S1 d (S0 >> sR)))).
    { norm_tape_step. exec_prog 2. }
    pose proof (IHd (S1 >> sL)) as hend.
    rewrite repSymN_succ in hend.
    rewrite repSymN_one_cons in hend.
    exact (ptrans h3 hend).
Qed.

Lemma step_B_to_A_gen (d : N) (L R1 : list N) :
  cfg_B L (d :: R1) -[ tm ]->+
  (encLeft1 (0 :: bumpTop d L) {{B}}> encRight1 R1).
Proof.
  unfold cfg_B. rewrite encRight_cons.
  pose proof (step_B_shift d (encLeft1 L) (encRight1 R1)) as h1.
  rewrite ones_append_encLeft1, <- encLeft_zero in h1.
  exact h1.
Qed.

Lemma step_B_singleton_gen (d : N) (L : list N) :
  cfg_B L [d] -[ tm ]->+ cfg_D (bumpTop d L) [3].
Proof.
  assert (h1 : (encLeft1 (0 :: bumpTop d L) {{B}}> encRight1 []) -[ tm ]->+
               cfg_B (1 :: bumpTop d L) []).
  { unfold cfg_B. rewrite encRight_nil.
    change 1 with (0 + 1). rewrite encLeft_succ. norm_tape_step.
    apply progress_base. tm_step_one. }
  exact (ptrans (step_B_to_A_gen d L [])
    (ptrans h1 (ptrans (step_B_succ_nil 0 (bumpTop d L)) (step_D_zero_cons (bumpTop d L) 1 [])))).
Qed.

Lemma step_B_cons_zero_gen (d : N) (L R2 : list N) :
  cfg_B L (d :: 0 :: R2) -[ tm ]->+ cfg_D (bumpTop d L) (2 :: R2).
Proof.
  assert (h1 : (encLeft1 (0 :: bumpTop d L) {{B}}> encRight1 (0 :: R2)) -[ tm ]->+
               cfg_D (0 :: bumpTop d L) (0 :: R2)).
  { unfold cfg_D. rewrite encRight_zero, encLeft_zero. norm_tape_step. exec_prog 2. }
  exact (ptrans (step_B_to_A_gen d L (0 :: R2)) (ptrans h1 (step_D_zero_cons (bumpTop d L) 0 R2))).
Qed.

Lemma step_B_cons_two_gen (d : N) (L R2 : list N) :
  cfg_B L (d :: 2 :: R2) -[ tm ]->+ cfg_B (4 :: bumpTop d L) R2.
Proof.
  assert (h1 : (encLeft1 (0 :: bumpTop d L) {{B}}> encRight1 (2 :: R2)) -[ tm ]->+
               cfg_B (4 :: bumpTop d L) R2).
  { unfold cfg_B.
    cbn [encRight1 encLeft1 repSymN N.add Pos.add Pos.succ N.iter Pos.iter].
    destruct (encRight1 R2) as [hr rr].
    norm_tape_step. exec_prog 3. }
  exact (ptrans (step_B_to_A_gen d L (2 :: R2)) h1).
Qed.

Lemma step_B_cons_three_nil_gen (d : N) (L : list N) :
  cfg_B L [d; 3] -[ tm ]->+ cfg_D (incTop (bumpTop d L)) [2; 0].
Proof.
  assert (h1 : (encLeft1 (0 :: bumpTop d L) {{B}}> encRight1 [3]) -[ tm ]->+
               cfg_D (incTop (bumpTop d L)) [2; 0]).
  { unfold cfg_D.
    rewrite encLeft_zero, <- one_cons_encLeft1.
    cbn [encRight1 repSymN N.add Pos.add Pos.succ N.iter Pos.iter].
    norm_tape_step.
    eapply progress_intro; [tm_step_one | norm_tape_step];
    do 23 step_ev; rewrite <- const_unfold; apply evstep_refl. }
  exact (ptrans (step_B_to_A_gen d L [3]) h1).
Qed.

Lemma step_B_nil_tail (d a : N) (Lrest : list N) :
  cfg_B (a :: Lrest) [d] -[ tm ]->+ cfg_D ((a + d) :: Lrest) [3].
Proof. exact (step_B_singleton_gen d (a :: Lrest)). Qed.

Lemma step_B_zero_tail (d a : N) (Lrest R2 : list N) :
  cfg_B (a :: Lrest) (d :: 0 :: R2) -[ tm ]->+ cfg_D ((a + d) :: Lrest) (2 :: R2).
Proof. exact (step_B_cons_zero_gen d (a :: Lrest) R2). Qed.

Lemma step_B_three_nil (d a : N) (Lrest : list N) :
  cfg_B (a :: Lrest) [d; 3] -[ tm ]->+ cfg_D ((a + d + 1) :: Lrest) [2; 0].
Proof. exact (step_B_cons_three_nil_gen d (a :: Lrest)). Qed.

Lemma step_B_two_cons (d a : N) (Lrest R2 : list N) :
  cfg_B (a :: Lrest) (d :: 2 :: R2) -[ tm ]->+ cfg_B (4 :: (a + d) :: Lrest) R2.
Proof. exact (step_B_cons_two_gen d (a :: Lrest) R2). Qed.

Lemma peel_D_3_cons (a : N) (Lrest R : list N) :
  cfg_D (3 :: a :: Lrest) R -[ tm ]->+ cfg_D ((a + 1) :: Lrest) (2 :: R).
Proof.
  pose proof (step_D_add_two 1 (a :: Lrest) R) as h1.
  pose proof (step_D_one (a :: Lrest) (0 :: R)) as h2.
  simpl in h2.
  pose proof (step_B_zero_tail 0 (a + 1) Lrest R) as h3.
  rewrite N.add_0_r in h3.
  exact (ptrans h1 (ptrans h2 h3)).
Qed.

Lemma peel_D_5_cons (a : N) (Lrest R : list N) :
  cfg_D (5 :: a :: Lrest) R -[ tm ]->+ cfg_D ((a + 1) :: Lrest) (2 :: 0 :: R).
Proof.
  exact (ptrans (step_D_add_two 3 (a :: Lrest) R) (peel_D_3_cons a Lrest (0 :: R))).
Qed.

Lemma peel_D_7_cons (a : N) (Lrest R : list N) :
  cfg_D (7 :: a :: Lrest) R -[ tm ]->+ cfg_D ((a + 1) :: Lrest) (2 :: 0 :: 0 :: R).
Proof.
  exact (ptrans (step_D_add_two 5 (a :: Lrest) R) (peel_D_5_cons a Lrest (0 :: R))).
Qed.

Lemma peel_D_3_top (R : list N) :
  cfg_D [3] R -[ tm ]->+ cfg_D [] (4 :: R).
Proof.
  pose proof (step_D_add_two 1 [] R) as h1.
  pose proof (step_D_one [] (0 :: R)) as h2.
  simpl in h2.
  pose proof (step_B_zero_tail 0 0 [] R) as h3.
  pose proof (step_D_zero_cons [] 2 R) as h4.
  exact (ptrans h1 (ptrans h2 (ptrans h3 h4))).
Qed.

Lemma peel_D_5_top (R : list N) :
  cfg_D [5] R -[ tm ]->+ cfg_D [] (4 :: 0 :: R).
Proof.
  exact (ptrans (step_D_add_two 3 [] R) (peel_D_3_top (0 :: R))).
Qed.

Lemma step_B_two_three (d a : N) (Lrest : list N) :
  cfg_B (a :: Lrest) [d; 2; 3] -[ tm ]->+ cfg_D ((a + d + 1) :: Lrest) [2; 0; 0; 3].
Proof.
  pose proof (step_B_two_cons d a Lrest [3]) as h1.
  pose proof (step_B_nil_tail 3 4 ((a + d) :: Lrest)) as h2.
  pose proof (peel_D_7_cons (a + d) Lrest [3]) as h3.
  exact (ptrans h1 (ptrans h2 h3)).
Qed.

Lemma walk_rep20_false (k : N) :
  forall (d a : N) (Lrest T2 Y : list N),
    (forall a' Lrest', cfg_B (a' :: Lrest') (0 :: T2) -[ tm ]->+ cfg_D (a' :: Lrest') Y) ->
    cfg_B (a :: Lrest) (d :: rep20 (k + 1) T2) -[ tm ]->+
    cfg_D ((a + d) :: Lrest) (rep20 (k + 1) Y).
Proof.
  induction k using N.peano_ind; intros d a Lrest T2 Y hgen.
  - rewrite !rep20_1.
    exact (ptrans (step_B_two_cons d a Lrest (0 :: T2))
      (ptrans (hgen 4 ((a + d) :: Lrest)) (peel_D_4 ((a + d) :: Lrest) Y))).
  - rewrite <- N.add_1_r, (rep20_succ (k + 1) T2), (rep20_succ (k + 1) Y).
    pose proof (step_B_two_cons d a Lrest (0 :: rep20 (k + 1) T2)) as h1.
    pose proof (IHk 0 4 ((a + d) :: Lrest) T2 Y hgen) as h2.
    rewrite N.add_0_r in h2.
    pose proof (peel_D_4 ((a + d) :: Lrest) (rep20 (k + 1) Y)) as h3.
    exact (ptrans h1 (ptrans h2 h3)).
Qed.

Lemma walk_rep20_true (k : N) :
  forall (d a : N) (Lrest T2 Y : list N),
    (forall a' Lrest', cfg_B (a' :: Lrest') (0 :: T2) -[ tm ]->+ cfg_D ((a' + 1) :: Lrest') Y) ->
    cfg_B (a :: Lrest) (d :: rep20 (k + 1) T2) -[ tm ]->+
    cfg_D ((a + d + 1) :: Lrest) (rep20 (k + 1) Y).
Proof.
  induction k using N.peano_ind; intros d a Lrest T2 Y hgen.
  - rewrite !rep20_1.
    exact (ptrans (step_B_two_cons d a Lrest (0 :: T2))
      (ptrans (hgen 4 ((a + d) :: Lrest)) (peel_D_5_cons (a + d) Lrest Y))).
  - rewrite <- N.add_1_r, (rep20_succ (k + 1) T2), (rep20_succ (k + 1) Y).
    pose proof (step_B_two_cons d a Lrest (0 :: rep20 (k + 1) T2)) as h1.
    pose proof (IHk 0 4 ((a + d) :: Lrest) T2 Y hgen) as h2.
    change (4 + 0 + 1) with 5 in h2.
    pose proof (peel_D_5_cons (a + d) Lrest (rep20 (k + 1) Y)) as h3.
    exact (ptrans h1 (ptrans h2 h3)).
Qed.

Lemma stepTailVAux_sound :
  forall (ts : list VTok) (pendingD2 e3 c : bool) (Y : list VTok) (e3' : bool),
    stepTailVAux pendingD2 ts e3 = TROk c Y e3' ->
    forall (d a : N) (Lrest : list N),
      cfg_B (a :: Lrest) (d :: (if pendingD2 then 2 :: expandV ts e3 else expandV ts e3)) -[ tm ]->+
      cfg_D ((a + d + (if c then 1 else 0)) :: Lrest) (expandV Y e3').
Proof.
  induction ts as [| tok rest IH]; intros pendingD2 e3 c Y e3' H d a Lrest.
  - destruct pendingD2, e3; simpl in H; inversion H; subst; clear H.
    + cbn [expandV rep20 N.add N.iter Pos.iter]. exact (step_B_two_three d a Lrest).
    + cbn [expandV rep20 N.add N.iter Pos.iter]. exact (step_B_three_nil d a Lrest).
    + cbn [expandV]. rewrite N.add_0_r. exact (step_B_nil_tail d a Lrest).
  - destruct pendingD2; destruct tok as [| | k]; simpl in H.
    + (* true, VZ0 *)
      destruct (stepTailVAux false rest e3) as [| c1 Y1 e31] eqn:Hsub; [discriminate |].
      inversion H; subst; clear H.
      specialize (IH false e3 c Y1 e3' Hsub).
      rewrite expandV_pushP20. cbn [expandV rep20 N.add N.iter Pos.iter].
      pose proof (step_B_two_cons d a Lrest (0 :: expandV rest e3)) as h1.
      pose proof (IH 0 4 ((a + d) :: Lrest)) as h2.
      destruct c.
      * change (4 + 0 + 1) with 5 in h2.
        exact (ptrans h1 (ptrans h2 (peel_D_5_cons (a + d) Lrest (expandV Y1 e3')))).
      * change (4 + 0 + 0) with 4 in h2. rewrite N.add_0_r.
        exact (ptrans h1 (ptrans h2 (peel_D_4 ((a + d) :: Lrest) (expandV Y1 e3')))).
    + (* true, VD2 *)
      destruct (stepTailVAux false rest e3) as [| c1 Y1 e31] eqn:Hsub; [discriminate |].
      inversion H; subst; clear H.
      specialize (IH false e3 c Y1 e3' Hsub).
      try rewrite expandV_pushP20; try rewrite expandV_push0. cbn [expandV rep20 N.add N.iter Pos.iter].
      pose proof (step_B_two_cons d a Lrest (2 :: expandV rest e3)) as h1.
      pose proof (IH 2 4 ((a + d) :: Lrest)) as h2.
      destruct c.
      * change (4 + 2 + 1) with 7 in h2.
        exact (ptrans h1 (ptrans h2 (peel_D_7_cons (a + d) Lrest (expandV Y1 e3')))).
      * change (4 + 2 + 0) with 6 in h2. rewrite N.add_0_r.
        exact (ptrans h1 (ptrans h2 (peel_D_6 ((a + d) :: Lrest) (expandV Y1 e3')))).
    + (* true, VP20 k *)
      inversion H; subst; clear H.
      try rewrite expandV_pushP20; try rewrite expandV_push0; try rewrite expandV_push2.
      cbn [expandV rep20 N.add N.iter Pos.iter]. rewrite N.add_0_r.
      assert (hcore : forall T,
        cfg_B (a :: Lrest) (d :: 2 :: 2 :: 0 :: T) -[ tm ]->+
        cfg_D ((a + d) :: Lrest) (2 :: 0 :: 0 :: 2 :: T)).
      { intro T.
        pose proof (step_B_two_cons d a Lrest (2 :: 0 :: T)) as h1.
        pose proof (step_B_zero_tail 2 4 ((a + d) :: Lrest) T) as h2.
        change (4 + 2) with 6 in h2.
        pose proof (peel_D_6 ((a + d) :: Lrest) (2 :: T)) as h3.
        exact (ptrans h1 (ptrans h2 h3)). }
      destruct (k =? 0) eqn:Hk.
      * apply N.eqb_eq in Hk. subst.
        rewrite expandV_push0, expandV_push2. cbn [rep20 N.add N.iter Pos.iter].
        exact (hcore (expandV rest e3')).
      * apply N.eqb_neq in Hk.
        rewrite expandV_push0, expandV_push2, expandV_pushP20.
        replace (k + 1) with ((k - 1 + 1) + 1) by lia.
        rewrite rep20_succ. exact (hcore (rep20 (k - 1 + 1) (expandV rest e3'))).
    + (* false, VZ0 *)
      inversion H; subst; clear H.
      rewrite expandV_push2, N.add_0_r. simpl.
      exact (step_B_zero_tail d a Lrest (expandV rest e3')).
    + (* false, VD2 *)
      exact (IH true e3 c Y e3' H d a Lrest).
    + (* false, VP20 k *)
      destruct (stepTailVAux false rest e3) as [| c1 Y1 e31] eqn:Hsub; [discriminate |].
      inversion H; subst; clear H.
      specialize (IH false e3 c Y1 e3' Hsub).
      rewrite expandV_pushP20. simpl.
      destruct c.
      * apply (walk_rep20_true k d a Lrest (expandV rest e3) (expandV Y1 e3')).
        intros a' Lrest'. specialize (IH 0 a' Lrest'). rewrite N.add_0_r in IH. exact IH.
      * rewrite N.add_0_r.
        apply (walk_rep20_false k d a Lrest (expandV rest e3) (expandV Y1 e3')).
        intros a' Lrest'. specialize (IH 0 a' Lrest'). rewrite !N.add_0_r in IH. exact IH.
Qed.

Lemma stepTailV_sound (ts : list VTok) (e3 c : bool) (Y : list VTok) (e3' : bool)
    (H : stepTailV ts e3 = TROk c Y e3') (d a : N) (Lrest : list N) :
  cfg_B (a :: Lrest) (d :: expandV ts e3) -[ tm ]->+
  cfg_D ((a + d + (if c then 1 else 0)) :: Lrest) (expandV Y e3').
Proof.
  exact (stepTailVAux_sound ts false e3 c Y e3' H d a Lrest).
Qed.

Theorem stepEraV_target_sound (head4 : bool) (ts : list VTok) (e3 : bool) (s' : RawState)
    (H : stepEraV head4 ts e3 = Some s') :
  encodeRaw (REra head4 ts e3) -[ tm ]->+ encodeRaw s'.
Proof.
  unfold stepEraV in H.
  destruct (stepTailV ts e3) as [| c Y e3'] eqn:Hst; [discriminate |].
  inversion H; subst; clear H.
  pose proof (stepTailV_sound ts e3 c Y e3' Hst) as hwalk.
  unfold encodeRaw. change (encLeft1 [] <{{D}} encRight1 ?R) with (cfg_D [] R).
  destruct head4.
  - pose proof (step_D_nil (4 :: expandV ts e3)) as h0.
    pose proof (hwalk 4 0 []) as hw.
    destruct c.
    + change (0 + 4 + 1) with 5 in hw.
      rewrite expandV_push0.
      exact (ptrans h0 (ptrans hw (peel_D_5_top (expandV Y e3')))).
    + change (0 + 4 + 0) with 4 in hw.
      rewrite expandV_push0.
      exact (ptrans h0 (ptrans hw (peel_D_4 [] (expandV Y e3')))).
  - pose proof (step_D_nil (2 :: expandV ts e3)) as h0.
    pose proof (hwalk 2 0 []) as hw.
    destruct c.
    + change (0 + 2 + 1) with 3 in hw.
      exact (ptrans h0 (ptrans hw (peel_D_3_top (expandV Y e3')))).
    + change (0 + 2 + 0) with 2 in hw.
      exact (ptrans h0 (ptrans hw (peel_D_2 [] (expandV Y e3')))).
Qed.

(* ========================================================================== *)
(* Part 1B: Odometer Cycle, Mixed-Digit Roll, and FastRollChain Soundness     *)
(* ========================================================================== *)

Local Ltac spec H :=
  match type of H with
  | ?P -> _ => let hp := fresh in assert (hp : P); [| specialize (H hp); clear hp]
  end.

Fixpoint encZeroRev (l : list N) (tail : list N) : list N :=
  match l with
  | [] => tail
  | [a0] => rep20 a0 tail
  | a :: rest => encZeroRev rest (0 :: rep20 a tail)
  end.

Lemma rebuildZeroChain_cons_cons (a b : N) (rest' : list N) (tail : list VTok) :
  rebuildZeroChain (a :: b :: rest') tail = rebuildZeroChain (b :: rest') (VZ0 :: optPushP20 a tail).
Proof. reflexivity. Qed.

Lemma subDeltaRev_cons_cons (p a b : N) (rest : list N) :
  subDeltaRev p (a :: b :: rest) = (a - 2 * p) :: subDeltaRev (4 * p) (b :: rest).
Proof. reflexivity. Qed.

Lemma guardMulRev_cons_cons (c p a b : N) (rest' : list N) :
  guardMulRev c p (a :: b :: rest') = ((2 * c * p + 1 <=? a) && guardMulRev c (4 * p) (b :: rest')).
Proof. reflexivity. Qed.

Lemma expandV_rebuildZeroChain (revA : list N) (tail : list VTok) (e3 : bool) :
  expandV (rebuildZeroChain revA tail) e3 = encZeroRev revA (expandV tail e3).
Proof.
  revert tail. induction revA as [| a rest IH]; intro tail; [reflexivity |].
  destruct rest as [| b rest'].
  - simpl. exact (expandV_optPushP20 a tail e3).
  - rewrite rebuildZeroChain_cons_cons. simpl encZeroRev.
    rewrite IH. simpl. rewrite expandV_optPushP20. reflexivity.
Qed.

Lemma encZeroRev_incHeadRev (revA : list N) (hne : revA <> []) (tail : list N) :
  encZeroRev (incHeadRev revA) tail = encZeroRev revA (2 :: 0 :: tail).
Proof.
  destruct revA as [| a rest]; [contradiction |].
  destruct rest as [| b rest']; simpl; rewrite rep20_add_one_right; reflexivity.
Qed.

Lemma length_incHeadRev (xs : list N) : List.length (incHeadRev xs) = List.length xs.
Proof. destruct xs; reflexivity. Qed.

Lemma length_subDeltaRev (p : N) (xs : list N) : List.length (subDeltaRev p xs) = List.length xs.
Proof.
  revert p. induction xs as [| a rest IH]; intro p; [reflexivity |].
  destruct rest as [| b rest']; [reflexivity |].
  rewrite subDeltaRev_cons_cons. simpl. f_equal. apply IH.
Qed.

Lemma length_applyDeltaRev (xs : list N) : List.length (applyDeltaRev xs) = List.length xs.
Proof.
  destruct xs as [| a rest]; [reflexivity |].
  destruct rest as [| b rest']; [reflexivity |].
  cbn [applyDeltaRev List.length]. f_equal. apply length_subDeltaRev.
Qed.

Lemma length_apply6DeltaRev (q : N) (xs : list N) : List.length (apply6DeltaRev q xs) = List.length xs.
Proof.
  destruct xs as [| a rest]; [reflexivity |].
  destruct rest as [| b rest']; [reflexivity |].
  cbn [apply6DeltaRev List.length]. f_equal. apply length_subDeltaRev.
Qed.

Lemma subDeltaRev_cons_ne_nil (p b : N) (rest : list N) :
  exists x xs, subDeltaRev p (b :: rest) = x :: xs.
Proof.
  destruct rest; eexists; eexists; reflexivity.
Qed.

Lemma subDeltaRev_ne_nil (p : N) (xs : list N) (h : xs <> []) : subDeltaRev p xs <> [].
Proof.
  destruct xs as [| b rest]; [contradiction |].
  destruct (subDeltaRev_cons_ne_nil p b rest) as [x [xs' hx]]. rewrite hx. discriminate.
Qed.

Lemma applyDeltaRev_cons_of_ne_nil (a : N) (P : list N) (hP : P <> []) :
  applyDeltaRev (a :: P) = (a - 1) :: subDeltaRev 1 P.
Proof. destruct P; [contradiction | reflexivity]. Qed.

Lemma guardCycleRev_cons_of_ne_nil (a : N) (P : list N) (hP : P <> []) :
  guardCycleRev (a :: P) = ((1 <=? a) && guardMulRev 1 1 P).
Proof. destruct P; [contradiction | reflexivity]. Qed.

Lemma encZeroRev_cons_of_ne_nil (a : N) (P : list N) (hP : P <> []) (tail : list N) :
  encZeroRev (a :: P) tail = encZeroRev P (0 :: rep20 a tail).
Proof. destruct P; [contradiction | reflexivity]. Qed.

Lemma subDeltaRev_zero (xs : list N) : subDeltaRev 0 xs = xs.
Proof.
  induction xs as [| a rest IH]; [reflexivity |].
  destruct rest as [| b rest'].
  - cbn [subDeltaRev]. f_equal. lia.
  - rewrite subDeltaRev_cons_cons. f_equal; [lia |].
    change (4 * 0) with 0. exact IH.
Qed.

Lemma subDeltaRev_add (p q : N) (xs : list N) :
  subDeltaRev p (subDeltaRev q xs) = subDeltaRev (p + q) xs.
Proof.
  revert p q. induction xs as [| a rest IH]; intros p q; [reflexivity |].
  destruct rest as [| b rest'].
  - cbn [subDeltaRev]. f_equal. lia.
  - destruct (subDeltaRev_cons_ne_nil (4 * q) b rest') as [x [xs' hq]].
    rewrite subDeltaRev_cons_cons, hq, subDeltaRev_cons_cons, <- hq, subDeltaRev_cons_cons, IH.
    f_equal; [lia | f_equal; lia].
Qed.

Lemma guardMulRev_scale4 (c p : N) (xs : list N) :
  guardMulRev c (4 * p) xs = guardMulRev (4 * c) p xs.
Proof.
  revert p. induction xs as [| a rest IH]; intro p; [reflexivity |].
  destruct rest as [| b rest']; [reflexivity |].
  rewrite !guardMulRev_cons_cons.
  replace (2 * c * (4 * p) + 1) with (2 * (4 * c) * p + 1) by nia.
  rewrite IH. reflexivity.
Qed.

Lemma guardMulRev_mono {c1 c2 p : N} {xs : list N}
    (hle : c1 <= c2) (h : guardMulRev c2 p xs = true) :
  guardMulRev c1 p xs = true.
Proof.
  revert p h. induction xs as [| a rest IH]; intros p h; [discriminate |].
  destruct rest as [| b rest']; [reflexivity |].
  rewrite guardMulRev_cons_cons, andb_true_iff, N.leb_le in h |- *.
  destruct h as [ha hrest]. split; [nia | exact (IH (4 * p) hrest)].
Qed.

Lemma guardMulRev_step (c p : N) (xs : list N)
    (h : guardMulRev (c + 1) p xs = true) :
  guardMulRev c p (subDeltaRev p xs) = true.
Proof.
  revert p h. induction xs as [| a rest IH]; intros p h; [discriminate |].
  destruct rest as [| b rest']; [reflexivity |].
  destruct (subDeltaRev_cons_ne_nil (4 * p) b rest') as [x [xs' hq]].
  rewrite guardMulRev_cons_cons, andb_true_iff, N.leb_le in h. destruct h as [ha hrest].
  rewrite subDeltaRev_cons_cons, hq, guardMulRev_cons_cons, andb_true_iff, N.leb_le, <- hq.
  split; [nia | exact (IH (4 * p) hrest)].
Qed.

Lemma tail_220_step (tailX : list N) (d a' : N) (Lrest' : list N) :
  cfg_B (a' :: Lrest') (d :: 2 :: 2 :: 0 :: tailX) -[ tm ]->+
  cfg_D ((a' + d + (if false then 1 else 0)) :: Lrest') (2 :: 0 :: 0 :: 2 :: tailX).
Proof.
  rewrite N.add_0_r.
  pose proof (step_B_two_cons d a' Lrest' (2 :: 0 :: tailX)) as s1.
  pose proof (step_B_zero_tail 2 4 ((a' + d) :: Lrest') tailX) as s2.
  change (4 + 2) with 6 in s2.
  pose proof (peel_D_6 ((a' + d) :: Lrest') (2 :: tailX)) as s3.
  exact (ptrans s1 (ptrans s2 s3)).
Qed.

Lemma tail_22_rep20 (a : N) (cf : bool) (tailIn tailOut : list N)
    (hstep : forall d a' Lrest',
      cfg_B (a' :: Lrest') (d :: tailIn) -[ tm ]->+
      cfg_D ((a' + d + (if cf then 1 else 0)) :: Lrest') tailOut) :
  forall d a' Lrest',
    cfg_B (a' :: Lrest') (d :: 2 :: 2 :: rep20 a tailIn) -[ tm ]->+
    cfg_D ((a' + d + (if cf then 1 else 0)) :: Lrest') (2 :: 0 :: 0 :: rep20 a tailOut).
Proof.
  intros d a' Lrest'.
  destruct (a =? 0) eqn:Ha.
  - apply N.eqb_eq in Ha. subst. rewrite !rep20_0.
    pose proof (step_B_two_cons d a' Lrest' (2 :: tailIn)) as s1.
    pose proof (hstep 2 4 ((a' + d) :: Lrest')) as s2.
    destruct cf.
    + change (4 + 2 + 1) with 7 in s2.
      exact (ptrans s1 (ptrans s2 (peel_D_7_cons (a' + d) Lrest' tailOut))).
    + change (4 + 2 + 0) with 6 in s2. rewrite N.add_0_r.
      exact (ptrans s1 (ptrans s2 (peel_D_6 ((a' + d) :: Lrest') tailOut))).
  - apply N.eqb_neq in Ha.
    set (k := a - 1).
    replace a with (k + 1) by lia.
    pose proof (step_B_two_cons d a' Lrest' (2 :: rep20 (k + 1) tailIn)) as s1.
    destruct cf.
    + pose proof (walk_rep20_true k 2 4 ((a' + d) :: Lrest') tailIn tailOut) as s2.
      spec s2.
      { intros a0 L0. specialize (hstep 0 a0 L0). rewrite N.add_0_r in hstep. exact hstep. }
      change (4 + 2 + 1) with 7 in s2.
      exact (ptrans s1 (ptrans s2 (peel_D_7_cons (a' + d) Lrest' (rep20 (k + 1) tailOut)))).
    + rewrite N.add_0_r.
      pose proof (walk_rep20_false k 2 4 ((a' + d) :: Lrest') tailIn tailOut) as s2.
      spec s2.
      { intros a0 L0. specialize (hstep 0 a0 L0). rewrite !N.add_0_r in hstep. exact hstep. }
      change (4 + 2) with 6 in s2.
      exact (ptrans s1 (ptrans s2 (peel_D_6 ((a' + d) :: Lrest') (rep20 (k + 1) tailOut)))).
Qed.

Lemma cycleRev_sound_len :
  forall (n : nat) (revA : list N) (cf : bool) (tailIn tailOut : list N),
    List.length revA = n ->
    guardCycleRev revA = true ->
    (forall d a' Lrest',
      cfg_B (a' :: Lrest') (d :: tailIn) -[ tm ]->+
      cfg_D ((a' + d + (if cf then 1 else 0)) :: Lrest') tailOut) ->
    cfg_D [] (2 :: encZeroRev revA tailIn) -[ tm ]->+
    cfg_D [] ((if cf then 4 else 2) :: encZeroRev (applyDeltaRev revA) tailOut).
Proof.
  induction n as [| [| n'] IH]; intros revA cf tailIn tailOut hlen hguard hstep.
  - destruct revA; [discriminate | discriminate].
  - destruct revA as [| a0 [| ? ?]]; [discriminate | | discriminate].
    simpl encZeroRev; simpl applyDeltaRev.
    destruct (a0 =? 0) eqn:Ha0.
    + apply N.eqb_eq in Ha0. subst. rewrite !rep20_0.
      pose proof (step_D_nil (2 :: tailIn)) as h0.
      pose proof (hstep 2 0 []) as h1.
      destruct cf.
      * change (0 + 2 + 1) with 3 in h1.
        exact (ptrans h0 (ptrans h1 (peel_D_3_top tailOut))).
      * change (0 + 2 + 0) with 2 in h1.
        exact (ptrans h0 (ptrans h1 (peel_D_2 [] tailOut))).
    + apply N.eqb_neq in Ha0.
      set (k := a0 - 1). replace a0 with (k + 1) by lia.
      pose proof (step_D_nil (2 :: rep20 (k + 1) tailIn)) as h0.
      destruct cf.
      * pose proof (walk_rep20_true k 2 0 [] tailIn tailOut) as h1.
        spec h1. { intros a' L'. specialize (hstep 0 a' L'). rewrite N.add_0_r in hstep. exact hstep. }
        change (0 + 2 + 1) with 3 in h1.
        exact (ptrans h0 (ptrans h1 (peel_D_3_top (rep20 (k + 1) tailOut)))).
      * pose proof (walk_rep20_false k 2 0 [] tailIn tailOut) as h1.
        spec h1. { intros a' L'. specialize (hstep 0 a' L'). rewrite !N.add_0_r in hstep. exact hstep. }
        change (0 + 2) with 2 in h1.
        exact (ptrans h0 (ptrans h1 (peel_D_2 [] (rep20 (k + 1) tailOut)))).
  - destruct revA as [| aHi [| b rest]]; [discriminate | discriminate |].
    set (P := b :: rest).
    assert (hPlen : List.length P = S n') by (unfold P; simpl in hlen |- *; lia).
    assert (hPne : P <> []) by discriminate.
    change (b :: rest) with P in hguard.
    rewrite (guardCycleRev_cons_of_ne_nil aHi P hPne), andb_true_iff, N.leb_le in hguard.
    destruct hguard as [haHi hsubP].
    set (aRem := aHi - 1).
    assert (hrepA : rep20 aHi tailIn = 2 :: 0 :: rep20 aRem tailIn).
    { replace aHi with (aRem + 1) by lia. rewrite rep20_succ. reflexivity. }
    set (P1 := applyDeltaRev P).
    set (P2raw := applyDeltaRev P1).
    set (P2 := incHeadRev P2raw).
    set (P3 := applyDeltaRev P2).
    set (P4raw := applyDeltaRev P3).
    set (P4 := incHeadRev P4raw).
    assert (h4calls :
      guardCycleRev P = true /\ guardCycleRev P1 = true /\
      guardCycleRev P2 = true /\ guardCycleRev P3 = true /\
      P4 = subDeltaRev 1 P /\ P2raw <> [] /\ P4raw <> []).
    { unfold P4, P4raw, P3, P2, P2raw, P1, P in *.
      destruct rest as [| c rest'].
      - repeat split; try reflexivity; try discriminate.
        cbn [applyDeltaRev incHeadRev subDeltaRev]. f_equal; lia.
      - rewrite guardMulRev_cons_cons, andb_true_iff, N.leb_le in hsubP.
        rewrite guardMulRev_scale4 in hsubP.
        change (4 * 1) with 4 in hsubP.
        destruct hsubP as [hb3 h4c].
        pose proof (guardMulRev_step 3 1 (c :: rest') h4c) as hs1.
        pose proof (guardMulRev_step 2 1 _ hs1) as hs2.
        pose proof (guardMulRev_step 1 1 _ hs2) as hs3.
        assert (hne1 : subDeltaRev 1 (c :: rest') <> []) by (apply subDeltaRev_ne_nil; discriminate).
        assert (hne2 : subDeltaRev 1 (subDeltaRev 1 (c :: rest')) <> []) by (apply subDeltaRev_ne_nil; exact hne1).
        assert (hne3 : subDeltaRev 1 (subDeltaRev 1 (subDeltaRev 1 (c :: rest'))) <> []) by (apply subDeltaRev_ne_nil; exact hne2).
        change (applyDeltaRev (b :: c :: rest')) with ((b - 1) :: subDeltaRev 1 (c :: rest')).
        rewrite (applyDeltaRev_cons_of_ne_nil (b - 1) _ hne1).
        change (incHeadRev ((b - 1 - 1) :: subDeltaRev 1 (subDeltaRev 1 (c :: rest'))))
          with ((b - 1 - 1 + 1) :: subDeltaRev 1 (subDeltaRev 1 (c :: rest'))).
        rewrite (applyDeltaRev_cons_of_ne_nil (b - 1 - 1 + 1) _ hne2).
        rewrite (applyDeltaRev_cons_of_ne_nil (b - 1 - 1 + 1 - 1) _ hne3).
        repeat split.
        + simpl guardCycleRev. rewrite andb_true_iff, N.leb_le.
          split; [lia | exact (guardMulRev_mono (c1 := 1) (c2 := 4) ltac:(lia) h4c)].
        + rewrite (guardCycleRev_cons_of_ne_nil _ _ hne1), andb_true_iff, N.leb_le.
          split; [lia | exact (guardMulRev_mono (c1 := 1) (c2 := 3) ltac:(lia) hs1)].
        + rewrite (guardCycleRev_cons_of_ne_nil _ _ hne2), andb_true_iff, N.leb_le.
          split; [lia | exact (guardMulRev_mono (c1 := 1) (c2 := 2) ltac:(lia) hs2)].
        + rewrite (guardCycleRev_cons_of_ne_nil _ _ hne3), andb_true_iff, N.leb_le.
          split; [lia | exact hs3].
        + rewrite subDeltaRev_cons_cons. cbn [incHeadRev].
          f_equal; [lia | rewrite !subDeltaRev_add; reflexivity].
        + discriminate.
        + discriminate. }
    destruct h4calls as [hg1 [hg2 [hg3 [hg4 [hP4eq [hP2rne hP4rne]]]]]].
    assert (hP1len : List.length P1 = S n') by (unfold P1; rewrite length_applyDeltaRev; exact hPlen).
    assert (hP2len : List.length P2 = S n') by (unfold P2, P2raw; rewrite length_incHeadRev, length_applyDeltaRev; exact hP1len).
    assert (hP3len : List.length P3 = S n') by (unfold P3; rewrite length_applyDeltaRev; exact hP2len).
    pose proof (IH P false (0 :: 2 :: 0 :: rep20 aRem tailIn) (2 :: 2 :: 0 :: rep20 aRem tailIn) hPlen hg1) as hc1.
    spec hc1. { intros d a' L'. rewrite N.add_0_r. exact (step_B_zero_tail d a' L' _). }
    pose proof (IH P1 false (2 :: 2 :: 0 :: rep20 aRem tailIn) (2 :: 0 :: 0 :: 2 :: rep20 aRem tailIn) hP1len hg2
      (tail_220_step (rep20 aRem tailIn))) as hc2.
    change (applyDeltaRev P1) with P2raw in hc2.
    rewrite <- (encZeroRev_incHeadRev P2raw hP2rne (0 :: 2 :: rep20 aRem tailIn)) in hc2.
    change (incHeadRev P2raw) with P2 in hc2.
    pose proof (IH P2 false (0 :: 2 :: rep20 aRem tailIn) (2 :: 2 :: rep20 aRem tailIn) hP2len hg3) as hc3.
    spec hc3. { intros d a' L'. rewrite N.add_0_r. exact (step_B_zero_tail d a' L' _). }
    change (applyDeltaRev P2) with P3 in hc3.
    pose proof (IH P3 cf (2 :: 2 :: rep20 aRem tailIn) (2 :: 0 :: 0 :: rep20 aRem tailOut) hP3len hg4
      (tail_22_rep20 aRem cf tailIn tailOut hstep)) as hc4.
    change (applyDeltaRev P3) with P4raw in hc4.
    rewrite <- (encZeroRev_incHeadRev P4raw hP4rne (0 :: rep20 aRem tailOut)) in hc4.
    change (incHeadRev P4raw) with P4 in hc4.
    pose proof (ptrans hc1 (ptrans hc2 (ptrans hc3 hc4))) as hchain.
    assert (hstart : encZeroRev (aHi :: P) tailIn = encZeroRev P (0 :: 2 :: 0 :: rep20 aRem tailIn)).
    { rewrite encZeroRev_cons_of_ne_nil; [| exact hPne]. rewrite hrepA. reflexivity. }
    assert (hsubNe : subDeltaRev 1 P <> []) by (apply subDeltaRev_ne_nil; exact hPne).
    assert (hend : encZeroRev P4 (0 :: rep20 aRem tailOut) = encZeroRev (applyDeltaRev (aHi :: P)) tailOut).
    { rewrite hP4eq, (applyDeltaRev_cons_of_ne_nil aHi P hPne),
              (encZeroRev_cons_of_ne_nil (aHi - 1) _ hsubNe tailOut). reflexivity. }
    rewrite hstart, <- hend. exact hchain.
Qed.

Lemma cycleRev_sound (revA : list N) (cf : bool) (tailIn tailOut : list N)
    (hguard : guardCycleRev revA = true)
    (hstep : forall d a' Lrest',
      cfg_B (a' :: Lrest') (d :: tailIn) -[ tm ]->+
      cfg_D ((a' + d + (if cf then 1 else 0)) :: Lrest') tailOut) :
  cfg_D [] (2 :: encZeroRev revA tailIn) -[ tm ]->+
  cfg_D [] ((if cf then 4 else 2) :: encZeroRev (applyDeltaRev revA) tailOut).
Proof.
  exact (cycleRev_sound_len (List.length revA) revA cf tailIn tailOut eq_refl hguard hstep).
Qed.

(* State-only mixed-digit roll (no step cost fields) *)
Fixpoint rollRev (revP : list (N * Sep4)) (aEnd : N) : option (list N) :=
  match revP with
  | [] => Some [aEnd]
  | (aPrev, S3_sep) :: restP =>
      if aEnd <? 1 then None
      else match rollRev restP aPrev with
           | None => None
           | Some revASub => Some (aEnd :: incHeadRev revASub)
           end
  | (aPrev, S2_sep) :: restP =>
      if aEnd <? 1 then None
      else match rollRev restP aPrev with
           | None => None
           | Some revA1 =>
               if negb (guardCycleRev revA1) then None
               else Some (aEnd :: incHeadRev (applyDeltaRev revA1))
           end
  | (aPrev, S1_sep) :: restP =>
      if aEnd <? 2 then None
      else match rollRev restP aPrev with
           | None => None
           | Some revA1 =>
               let revA1b := incHeadRev revA1 in
               if negb (guardCycleRev revA1b) then None
               else
                 let revA2 := applyDeltaRev revA1b in
                 if negb (guardCycleRev revA2) then None
                 else Some ((aEnd - 1) :: incHeadRev (applyDeltaRev revA2))
           end
  | (aPrev, S0_sep) :: restP =>
      if aEnd <? 2 then None
      else match rollRev restP aPrev with
           | None => None
           | Some revA1 =>
               if negb (guardCycleRev revA1) then None
               else
                 let revA2 := applyDeltaRev revA1 in
                 let revA2b := incHeadRev revA2 in
                 if negb (guardCycleRev revA2b) then None
                 else
                   let revA3 := applyDeltaRev revA2b in
                   if negb (guardCycleRev revA3) then None
                   else Some ((aEnd - 1) :: incHeadRev (applyDeltaRev revA3))
           end
  end.

Lemma rollRev_ne_nil (revP : list (N * Sep4)) (aEnd : N) (revAOut : list N)
    (h : rollRev revP aEnd = Some revAOut) : revAOut <> [].
Proof.
  destruct revP as [| [aPrev sep] restP]; simpl in h.
  - inversion h; discriminate.
  - destruct sep.
    + destruct (aEnd <? 2); [discriminate |].
      destruct (rollRev restP aPrev) as [r1 |]; [| discriminate].
      destruct (guardCycleRev r1); [| discriminate].
      destruct (guardCycleRev (incHeadRev (applyDeltaRev r1))); [| discriminate].
      destruct (guardCycleRev (applyDeltaRev (incHeadRev (applyDeltaRev r1)))); [| discriminate].
      inversion h; discriminate.
    + destruct (aEnd <? 2); [discriminate |].
      destruct (rollRev restP aPrev) as [r1 |]; [| discriminate].
      destruct (guardCycleRev (incHeadRev r1)); [| discriminate].
      destruct (guardCycleRev (applyDeltaRev (incHeadRev r1))); [| discriminate].
      inversion h; discriminate.
    + destruct (aEnd <? 1); [discriminate |].
      destruct (rollRev restP aPrev) as [r1 |]; [| discriminate].
      destruct (guardCycleRev r1); [| discriminate].
      inversion h; discriminate.
    + destruct (aEnd <? 1); [discriminate |].
      destruct (rollRev restP aPrev) as [r1 |]; [| discriminate].
      inversion h; discriminate.
Qed.

Lemma incHeadRev_ne_nil (xs : list N) (h : xs <> []) : incHeadRev xs <> [].
Proof. destruct xs; [contradiction | discriminate]. Qed.

Lemma applyDeltaRev_ne_nil (xs : list N) (h : xs <> []) : applyDeltaRev xs <> [].
Proof.
  intro he. pose proof (length_applyDeltaRev xs) as hl.
  rewrite he in hl. destruct xs; [contradiction | discriminate].
Qed.

Lemma rollRev_sound :
  forall (revP : list (N * Sep4)) (aEnd : N) (cfX : bool) (tailIn tailOut revAOut : list N),
    rollRev revP aEnd = Some revAOut ->
    (forall d a' Lrest',
      cfg_B (a' :: Lrest') (d :: tailIn) -[ tm ]->+
      cfg_D ((a' + d + (if cfX then 1 else 0)) :: Lrest') tailOut) ->
    cfg_D [] (2 :: encSepRev revP aEnd tailIn) -[ tm ]->+
    cfg_D [] ((if cfX then 4 else 2) :: encZeroRev revAOut tailOut).
Proof.
  induction revP as [| [aPrev sep] restP IH]; intros aEnd cfX tailIn tailOut revAOut h hstep.
  - simpl in h. inversion h; subst; clear h.
    exact (cycleRev_sound [aEnd] cfX tailIn tailOut eq_refl hstep).
  - simpl in h. destruct sep.
    + (* S0_sep *)
      destruct (aEnd <? 2) eqn:Hlt; [discriminate |].
      apply N.ltb_ge in Hlt.
      destruct (rollRev restP aPrev) as [revA1 |] eqn:Hr; [| discriminate].
      destruct (guardCycleRev revA1) eqn:Hg1; [| discriminate].
      set (revA2 := applyDeltaRev revA1) in *.
      set (revA2b := incHeadRev revA2) in *.
      destruct (guardCycleRev revA2b) eqn:Hg2b; [| discriminate].
      set (revA3 := applyDeltaRev revA2b) in *.
      destruct (guardCycleRev revA3) eqn:Hg3; [| discriminate].
      inversion h; subst; clear h.
      set (a' := aEnd - 1).
      assert (hrepA : rep20 aEnd tailIn = 2 :: 0 :: rep20 a' tailIn).
      { replace aEnd with (a' + 1) by lia. rewrite rep20_succ. reflexivity. }
      pose proof (rollRev_ne_nil restP aPrev revA1 Hr) as hne1.
      assert (hne2 : revA2 <> []) by (apply applyDeltaRev_ne_nil; exact hne1).
      assert (hne3 : revA3 <> []) by (apply applyDeltaRev_ne_nil, incHeadRev_ne_nil; exact hne2).
      assert (hne4 : applyDeltaRev revA3 <> []) by (apply applyDeltaRev_ne_nil; exact hne3).
      assert (hincne : incHeadRev (applyDeltaRev revA3) <> []) by (apply incHeadRev_ne_nil; exact hne4).
      pose proof (IH aPrev false (0 :: 2 :: 0 :: rep20 a' tailIn) (2 :: 2 :: 0 :: rep20 a' tailIn) revA1 Hr) as h1.
      spec h1. { intros d a0 L0. rewrite N.add_0_r. exact (step_B_zero_tail d a0 L0 _). }
      pose proof (cycleRev_sound revA1 false (2 :: 2 :: 0 :: rep20 a' tailIn)
        (2 :: 0 :: 0 :: 2 :: rep20 a' tailIn) Hg1 (tail_220_step (rep20 a' tailIn))) as h2.
      change (applyDeltaRev revA1) with revA2 in h2.
      rewrite <- (encZeroRev_incHeadRev revA2 hne2 (0 :: 2 :: rep20 a' tailIn)) in h2.
      change (incHeadRev revA2) with revA2b in h2.
      pose proof (cycleRev_sound revA2b false (0 :: 2 :: rep20 a' tailIn)
        (2 :: 2 :: rep20 a' tailIn) Hg2b) as h3.
      spec h3. { intros d a0 L0. rewrite N.add_0_r. exact (step_B_zero_tail d a0 L0 _). }
      change (applyDeltaRev revA2b) with revA3 in h3.
      pose proof (cycleRev_sound revA3 cfX (2 :: 2 :: rep20 a' tailIn)
        (2 :: 0 :: 0 :: rep20 a' tailOut) Hg3 (tail_22_rep20 a' cfX tailIn tailOut hstep)) as h4.
      rewrite <- (encZeroRev_incHeadRev (applyDeltaRev revA3) hne4 (0 :: rep20 a' tailOut)) in h4.
      simpl encSepRev. simpl sepDigits. simpl app. rewrite hrepA.
      rewrite (encZeroRev_cons_of_ne_nil a' _ hincne tailOut).
      exact (ptrans h1 (ptrans h2 (ptrans h3 h4))).
    + (* S1_sep *)
      destruct (aEnd <? 2) eqn:Hlt; [discriminate |].
      apply N.ltb_ge in Hlt.
      destruct (rollRev restP aPrev) as [revA1 |] eqn:Hr; [| discriminate].
      set (revA1b := incHeadRev revA1) in *.
      destruct (guardCycleRev revA1b) eqn:Hg1b; [| discriminate].
      set (revA2 := applyDeltaRev revA1b) in *.
      destruct (guardCycleRev revA2) eqn:Hg2; [| discriminate].
      inversion h; subst; clear h.
      set (a' := aEnd - 1).
      assert (hrepA : rep20 aEnd tailIn = 2 :: 0 :: rep20 a' tailIn).
      { replace aEnd with (a' + 1) by lia. rewrite rep20_succ. reflexivity. }
      pose proof (rollRev_ne_nil restP aPrev revA1 Hr) as hne1.
      assert (hne2 : revA2 <> []) by (apply applyDeltaRev_ne_nil, incHeadRev_ne_nil; exact hne1).
      assert (hne3 : applyDeltaRev revA2 <> []) by (apply applyDeltaRev_ne_nil; exact hne2).
      assert (hincne : incHeadRev (applyDeltaRev revA2) <> []) by (apply incHeadRev_ne_nil; exact hne3).
      pose proof (IH aPrev false (2 :: 2 :: 0 :: rep20 a' tailIn)
        (2 :: 0 :: 0 :: 2 :: rep20 a' tailIn) revA1 Hr (tail_220_step (rep20 a' tailIn))) as h1.
      rewrite <- (encZeroRev_incHeadRev revA1 hne1 (0 :: 2 :: rep20 a' tailIn)) in h1.
      change (incHeadRev revA1) with revA1b in h1.
      pose proof (cycleRev_sound revA1b false (0 :: 2 :: rep20 a' tailIn)
        (2 :: 2 :: rep20 a' tailIn) Hg1b) as h2.
      spec h2. { intros d a0 L0. rewrite N.add_0_r. exact (step_B_zero_tail d a0 L0 _). }
      change (applyDeltaRev revA1b) with revA2 in h2.
      pose proof (cycleRev_sound revA2 cfX (2 :: 2 :: rep20 a' tailIn)
        (2 :: 0 :: 0 :: rep20 a' tailOut) Hg2 (tail_22_rep20 a' cfX tailIn tailOut hstep)) as h3.
      rewrite <- (encZeroRev_incHeadRev (applyDeltaRev revA2) hne3 (0 :: rep20 a' tailOut)) in h3.
      simpl encSepRev. simpl sepDigits. simpl app. rewrite hrepA.
      rewrite (encZeroRev_cons_of_ne_nil a' _ hincne tailOut).
      exact (ptrans h1 (ptrans h2 h3)).
    + (* S2_sep *)
      destruct (aEnd <? 1) eqn:Hlt; [discriminate |].
      destruct (rollRev restP aPrev) as [revA1 |] eqn:Hr; [| discriminate].
      destruct (guardCycleRev revA1) eqn:Hg1; [| discriminate].
      inversion h; subst; clear h.
      pose proof (rollRev_ne_nil restP aPrev revA1 Hr) as hne1.
      assert (hne2 : applyDeltaRev revA1 <> []) by (apply applyDeltaRev_ne_nil; exact hne1).
      assert (hincne : incHeadRev (applyDeltaRev revA1) <> []) by (apply incHeadRev_ne_nil; exact hne2).
      pose proof (IH aPrev false (0 :: 2 :: rep20 aEnd tailIn) (2 :: 2 :: rep20 aEnd tailIn) revA1 Hr) as h1.
      spec h1. { intros d a0 L0. rewrite N.add_0_r. exact (step_B_zero_tail d a0 L0 _). }
      pose proof (cycleRev_sound revA1 cfX (2 :: 2 :: rep20 aEnd tailIn)
        (2 :: 0 :: 0 :: rep20 aEnd tailOut) Hg1 (tail_22_rep20 aEnd cfX tailIn tailOut hstep)) as h2.
      rewrite <- (encZeroRev_incHeadRev (applyDeltaRev revA1) hne2 (0 :: rep20 aEnd tailOut)) in h2.
      simpl encSepRev. simpl sepDigits. simpl app.
      rewrite (encZeroRev_cons_of_ne_nil aEnd _ hincne tailOut).
      exact (ptrans h1 h2).
    + (* S3_sep *)
      destruct (aEnd <? 1) eqn:Hlt; [discriminate |].
      destruct (rollRev restP aPrev) as [revASub |] eqn:Hr; [| discriminate].
      inversion h; subst; clear h.
      pose proof (rollRev_ne_nil restP aPrev revASub Hr) as hne.
      assert (hincne : incHeadRev revASub <> []) by (apply incHeadRev_ne_nil; exact hne).
      pose proof (IH aPrev cfX (2 :: 2 :: rep20 aEnd tailIn) (2 :: 0 :: 0 :: rep20 aEnd tailOut) revASub Hr
        (tail_22_rep20 aEnd cfX tailIn tailOut hstep)) as hreach.
      rewrite <- (encZeroRev_incHeadRev revASub hne (0 :: rep20 aEnd tailOut)) in hreach.
      simpl encSepRev. simpl sepDigits. simpl app.
      rewrite (encZeroRev_cons_of_ne_nil aEnd _ hincne tailOut).
      exact hreach.
Qed.

(* FastRollAcc soundness (state-only!) *)
Fixpoint applyOpsRev (ops : list (N * N)) (cAcc : N) : list N :=
  match ops with
  | [] => []
  | [(v0, _)] => [v0 + 2 * cAcc]
  | (vj, cj) :: rest => (vj - 2 * cAcc) :: applyOpsRev rest (4 * cAcc + cj)
  end.

Lemma length_applyOpsRev (ops : list (N * N)) :
  forall cAcc, List.length (applyOpsRev ops cAcc) = List.length ops.
Proof.
  induction ops as [| [v0 c0] rest IH]; intro cAcc; [reflexivity |].
  destruct rest as [| p2 rest']; [reflexivity |].
  simpl. f_equal. apply IH.
Qed.

Lemma applyOpsRev_ne_nil {ops : list (N * N)} (cAcc : N) (h : ops <> []) :
  applyOpsRev ops cAcc <> [].
Proof.
  intro heq. pose proof (length_applyOpsRev ops cAcc) as hl.
  rewrite heq in hl. destruct ops; [contradiction | discriminate].
Qed.

Lemma applyOpsRev_cons_cons (vj cj : N) (p2 : N * N) (rest' : list (N * N)) (cAcc : N) :
  applyOpsRev ((vj, cj) :: p2 :: rest') cAcc =
  (vj - 2 * cAcc) :: applyOpsRev (p2 :: rest') (4 * cAcc + cj).
Proof. reflexivity. Qed.

Lemma subDeltaRev_applyOpsRev (ops : list (N * N)) :
  forall cAcc p, subDeltaRev p (applyOpsRev ops cAcc) = applyOpsRev ops (cAcc + p).
Proof.
  induction ops as [| [vj cj] rest IH]; intros cAcc p; [reflexivity |].
  destruct rest as [| p2 rest'].
  - cbn [applyOpsRev subDeltaRev]. f_equal. lia.
  - assert (hne : applyOpsRev (p2 :: rest') (4 * cAcc + cj) <> []) by (apply applyOpsRev_ne_nil; discriminate).
    destruct (applyOpsRev (p2 :: rest') (4 * cAcc + cj)) as [| hd tl] eqn:Heq; [contradiction |].
    rewrite !applyOpsRev_cons_cons, Heq, subDeltaRev_cons_cons, <- Heq, IH.
    f_equal; [lia | f_equal; lia].
Qed.

Lemma rebuildFastRoll_eq (ops : list (N * N)) :
  forall cAcc tail,
    ops <> [] ->
    rebuildFastRoll ops cAcc tail = rebuildZeroChain (applyOpsRev ops cAcc) tail.
Proof.
  induction ops as [| [vj cj] rest IH]; intros cAcc tail hne; [contradiction |].
  destruct rest as [| p2 rest']; [reflexivity |].
  assert (hne2 : applyOpsRev (p2 :: rest') (4 * cAcc + cj) <> []) by (apply applyOpsRev_ne_nil; discriminate).
  destruct (applyOpsRev (p2 :: rest') (4 * cAcc + cj)) as [| hd tl] eqn:Heq; [contradiction |].
  change (rebuildFastRoll ((vj, cj) :: p2 :: rest') cAcc tail) with
    (rebuildFastRoll (p2 :: rest') (4 * cAcc + cj) (VZ0 :: optPushP20 (vj - 2 * cAcc) tail)).
  rewrite applyOpsRev_cons_cons, Heq, rebuildZeroChain_cons_cons, <- Heq.
  apply IH. discriminate.
Qed.

Lemma applyDeltaRev_cons_ops (top : N) (ops : list (N * N)) (cAcc : N) (hne : ops <> []) :
  applyDeltaRev (top :: applyOpsRev ops cAcc) = (top - 1) :: applyOpsRev ops (cAcc + 1).
Proof.
  rewrite (applyDeltaRev_cons_of_ne_nil top _ (applyOpsRev_ne_nil cAcc hne)), subDeltaRev_applyOpsRev.
  reflexivity.
Qed.

Lemma guardMulRev_subDelta_iter (c k : N) :
  forall xs,
    guardMulRev (c + k) 1 xs = true ->
    guardMulRev c 1 (subDeltaRev k xs) = true.
Proof.
  revert c. induction k using N.peano_ind; intros c xs h.
  - rewrite subDeltaRev_zero. rewrite N.add_0_r in h. exact h.
  - assert (h1 : guardMulRev ((c + 1) + k) 1 xs = true).
    { replace ((c + 1) + k) with (c + N.succ k) by lia. exact h. }
    specialize (IHk (c + 1) xs h1).
    pose proof (guardMulRev_step c 1 (subDeltaRev k xs) IHk) as hst.
    rewrite subDeltaRev_add in hst.
    replace (1 + k) with (N.succ k) in hst by lia. exact hst.
Qed.

Definition RollFastInv (revP : list (N * Sep4)) (aCur : N) (acc : FastRollAcc) : Prop :=
  let revA := fra_top acc :: applyOpsRev (fra_ops acc) 0 in
  rollRev revP aCur = Some revA /\
  List.length (fra_ops acc) = List.length revP /\
  fra_hasInner acc = negb (match revP with [] => true | _ => false end) /\
  fra_hasCap acc = (2 <=? List.length revP)%nat /\
  ((2 <= List.length revP)%nat -> forall c, 1 <= c -> c <= fra_cap acc ->
    guardMulRev c 1 (applyOpsRev (fra_ops acc) 0) = true).

Lemma cap_step_ok (ops : list (N * N)) (revP : list (N * Sep4))
    (hasInner hasCap : bool) (cap topAfter cCyc : N)
    (hlen : List.length ops = List.length revP)
    (hIn : hasInner = negb (match revP with [] => true | _ => false end))
    (hCap : hasCap = (2 <=? List.length revP)%nat)
    (hCapInv : (2 <= List.length revP)%nat -> forall c, 1 <= c -> c <= cap ->
      guardMulRev c 1 (applyOpsRev ops 0) = true)
    (hcCyc : (2 <= List.length revP)%nat -> cCyc <= cap)
    (h2 : (2 <= S (List.length revP))%nat) :
  let capNext :=
    if negb hasInner then 0
    else
      let capTop := if topAfter <? 1 then 0 else (topAfter - 1) / 2 in
      if negb hasCap then capTop else N.min ((cap - cCyc) / 4) capTop in
  forall c, 1 <= c -> c <= capNext ->
    guardMulRev c 1 (applyOpsRev ((topAfter, cCyc) :: ops) 0) = true.
Proof.
  intros capNext c hc1 hcle.
  destruct revP as [| p0 ps]; [simpl in h2; lia |].
  subst hasInner. simpl in capNext.
  destruct ops as [| op1 restOps]; [simpl in hlen; lia |].
  rewrite applyOpsRev_cons_cons. change (4 * 0 + cCyc) with cCyc.
  replace (topAfter - 2 * 0) with topAfter by lia.
  assert (hneSub : applyOpsRev (op1 :: restOps) cCyc <> []) by (apply applyOpsRev_ne_nil; discriminate).
  destruct (applyOpsRev (op1 :: restOps) cCyc) as [| b bs] eqn:Hsub; [contradiction |].
  rewrite guardMulRev_cons_cons, andb_true_iff, N.leb_le, <- Hsub.
  destruct ps as [| p1 ps'].
  - (* length revP = 1 *)
    assert (hCapF : hasCap = false) by (subst hasCap; reflexivity).
    unfold capNext in hcle. rewrite hCapF in hcle. simpl in hcle.
    assert (hrestNil : restOps = []).
    { destruct restOps; [reflexivity | simpl in hlen; lia]. }
    subst restOps.
    split.
    + destruct (topAfter <? 1) eqn:Ht; [lia |].
      apply N.ltb_ge in Ht.
      assert (hdiv : 2 * ((topAfter - 1) / 2) <= topAfter - 1) by (apply N.Div0.mul_div_le; lia).
      lia.
    + destruct op1 as [v0 c0]. reflexivity.
  - (* length revP >= 2 *)
    assert (hlen2 : (2 <= List.length (p0 :: p1 :: ps'))%nat) by (simpl; lia).
    assert (hCapT : hasCap = true) by (subst hasCap; apply Nat.leb_le; exact hlen2).
    unfold capNext in hcle. rewrite hCapT in hcle. simpl in hcle.
    assert (hcDiv : c <= (cap - cCyc) / 4) by (eapply N.le_trans; [exact hcle | apply N.le_min_l]).
    assert (hcTop : c <= (if topAfter <? 1 then 0 else (topAfter - 1) / 2))
      by (eapply N.le_trans; [exact hcle | apply N.le_min_r]).
    split.
    + destruct (topAfter <? 1) eqn:Ht; [lia |].
      apply N.ltb_ge in Ht.
      assert (hdiv : 2 * ((topAfter - 1) / 2) <= topAfter - 1) by (apply N.Div0.mul_div_le; lia).
      lia.
    + pose proof (hcCyc hlen2) as hcc.
      assert (h4c : 4 * c + cCyc <= cap).
      { assert (hdiv : 4 * ((cap - cCyc) / 4) <= cap - cCyc) by (apply N.Div0.mul_div_le; lia). lia. }
      pose proof (hCapInv hlen2 (4 * c + cCyc) ltac:(lia) h4c) as hg0.
      pose proof (guardMulRev_subDelta_iter (4 * c) cCyc (applyOpsRev (op1 :: restOps) 0) hg0) as hg1.
      rewrite subDeltaRev_applyOpsRev, N.add_0_l in hg1.
      rewrite guardMulRev_scale4. replace (4 * 1) with 4 by lia. exact hg1.
Qed.

Lemma stepFastRollAcc_sound (revP : list (N * Sep4)) (aCur : N) (acc acc' : FastRollAcc)
    (sep : Sep4) (aNext : N)
    (hinv : RollFastInv revP aCur acc)
    (hstep : stepFastRollAcc acc sep aNext = Some acc') :
  RollFastInv ((aCur, sep) :: revP) aNext acc'.
Proof.
  destruct hinv as [hroll [hlen [hIn [hCap hCapInv]]]].
  assert (hguard_of : forall t k,
    (fra_hasInner acc = true -> 1 <= t) ->
    ((2 <= List.length revP)%nat -> k + 1 <= fra_cap acc) ->
    guardCycleRev (t :: applyOpsRev (fra_ops acc) k) = true).
  { intros t k ht hk.
    destruct revP as [| p0 ps].
    - destruct (fra_ops acc); [reflexivity | simpl in hlen; lia].
    - assert (hInT : fra_hasInner acc = true) by (rewrite hIn; reflexivity).
      assert (hneOps : fra_ops acc <> []) by (intro h0; rewrite h0 in hlen; simpl in hlen; lia).
      rewrite (guardCycleRev_cons_of_ne_nil t _ (applyOpsRev_ne_nil k hneOps)), andb_true_iff, N.leb_le.
      split; [exact (ht hInT) |].
      destruct ps as [| p1 ps'].
      + destruct (fra_ops acc) as [| [v0 c0] [| ? ?]]; simpl in hlen; try lia. reflexivity.
      + assert (h2 : (2 <= List.length (p0 :: p1 :: ps'))%nat) by (simpl; lia).
        pose proof (hk h2) as hk2.
        pose proof (hCapInv h2 (1 + k) ltac:(lia) ltac:(lia)) as hg.
        pose proof (guardMulRev_subDelta_iter 1 k (applyOpsRev (fra_ops acc) 0) hg) as hsub.
        rewrite subDeltaRev_applyOpsRev, N.add_0_l in hsub. exact hsub. }
  assert (hDelta_list : forall t k,
    applyDeltaRev (t :: applyOpsRev (fra_ops acc) k) =
      (if fra_hasInner acc then t - 1 else t) :: applyOpsRev (fra_ops acc) (k + 1)).
  { intros t k. destruct revP as [| p0 ps].
    - assert (hInF : fra_hasInner acc = false) by (rewrite hIn; reflexivity).
      rewrite hInF. destruct (fra_ops acc); [reflexivity | simpl in hlen; lia].
    - assert (hInT : fra_hasInner acc = true) by (rewrite hIn; reflexivity).
      assert (hneOps : fra_ops acc <> []) by (intro h0; rewrite h0 in hlen; simpl in hlen; lia).
      rewrite hInT. exact (applyDeltaRev_cons_ops t (fra_ops acc) k hneOps). }
  assert (hApplyOpsCons : forall tA cC,
    applyOpsRev ((tA, cC) :: fra_ops acc) 0 = tA :: applyOpsRev (fra_ops acc) cC).
  { intros tA cC. destruct (fra_ops acc); cbn [applyOpsRev]; f_equal; lia. }
  assert (hHasCapNext : fra_hasInner acc = (2 <=? List.length ((aCur, sep) :: revP))%nat).
  { rewrite hIn. destruct revP; reflexivity. }
  unfold stepFastRollAcc in hstep.
  destruct sep.
  - (* S0_sep *)
    match type of hstep with (if negb ?b then None else _) = _ => destruct b eqn:Hok; [| discriminate] end.
    simpl in hstep. inversion hstep; subst; clear hstep.
    rewrite !andb_true_iff, !orb_true_iff, !andb_true_iff, !orb_true_iff, !negb_true_iff, !N.leb_le in Hok.
    destruct Hok as [haNext hInnerCond].
    assert (htop2 : fra_hasInner acc = true -> 2 <= fra_top acc).
    { intro hI. destruct hInnerCond as [hF | [ht2 _]]; [congruence | exact ht2]. }
    assert (hcap3 : (2 <= List.length revP)%nat -> 3 <= fra_cap acc).
    { intro h2.
      assert (hInT : fra_hasInner acc = true) by (rewrite hIn; destruct revP; [simpl in h2; lia | reflexivity]).
      assert (hCapT : fra_hasCap acc = true) by (rewrite hCap; apply Nat.leb_le; exact h2).
      destruct hInnerCond as [hF | [_ [hCF | hc3]]]; congruence || exact hc3. }
    assert (hg1 : guardCycleRev (fra_top acc :: applyOpsRev (fra_ops acc) 0) = true)
      by (apply hguard_of; [intro hI; pose proof (htop2 hI); lia | intro h2; pose proof (hcap3 h2); lia]).
    set (t1 := if fra_hasInner acc then fra_top acc - 1 else fra_top acc).
    assert (hg2 : guardCycleRev ((t1 + 1) :: applyOpsRev (fra_ops acc) 1) = true)
      by (apply hguard_of; [intro; lia | intro h2; pose proof (hcap3 h2); lia]).
    set (t2 := if fra_hasInner acc then t1 + 1 - 1 else t1 + 1).
    assert (hg3 : guardCycleRev (t2 :: applyOpsRev (fra_ops acc) 2) = true).
    { apply hguard_of; [intro hI; unfold t2, t1; rewrite hI; pose proof (htop2 hI); lia
                       | intro h2; pose proof (hcap3 h2); lia]. }
    assert (htopEq : (if fra_hasInner acc then t2 - 1 else t2) + 1 =
                     if fra_hasInner acc then fra_top acc - 1 else fra_top acc + 2).
    { unfold t2, t1. destruct (fra_hasInner acc) eqn:hI; [pose proof (htop2 eq_refl); lia | lia]. }
    unfold RollFastInv; cbn [rollRev fra_hasInner fra_hasCap fra_cap fra_top fra_ops List.length negb].
    repeat split; try exact hHasCapNext.
    + assert (Hlt : (aNext <? 2) = false) by (apply N.ltb_ge; exact haNext).
      unfold t2, t1 in hg2, hg3, htopEq.
      rewrite Hlt, hroll, hg1. cbv zeta. cbn [negb].
      rewrite hDelta_list. change (0 + 1) with 1.
      cbn [incHeadRev]. rewrite hg2. cbn [negb].
      rewrite hDelta_list. change (1 + 1) with 2.
      rewrite hg3. cbn [negb].
      rewrite hDelta_list. change (2 + 1) with 3. cbn [incHeadRev].
      rewrite hApplyOpsCons, htopEq. reflexivity.
    + f_equal; exact hlen.
    + exact (cap_step_ok (fra_ops acc) revP (fra_hasInner acc) (fra_hasCap acc) (fra_cap acc) _ 3
               hlen hIn hCap hCapInv hcap3).
  - (* S1_sep *)
    match type of hstep with (if negb ?b then None else _) = _ => destruct b eqn:Hok; [| discriminate] end.
    simpl in hstep. inversion hstep; subst; clear hstep.
    rewrite !andb_true_iff, !orb_true_iff, !andb_true_iff, !orb_true_iff, !negb_true_iff, !N.leb_le in Hok.
    destruct Hok as [haNext hInnerCond].
    assert (htop1 : fra_hasInner acc = true -> 1 <= fra_top acc).
    { intro hI. destruct hInnerCond as [hF | [ht1 _]]; [congruence | exact ht1]. }
    assert (hcap2 : (2 <= List.length revP)%nat -> 2 <= fra_cap acc).
    { intro h2.
      assert (hInT : fra_hasInner acc = true) by (rewrite hIn; destruct revP; [simpl in h2; lia | reflexivity]).
      assert (hCapT : fra_hasCap acc = true) by (rewrite hCap; apply Nat.leb_le; exact h2).
      destruct hInnerCond as [hF | [_ [hCF | hc2]]]; congruence || exact hc2. }
    assert (hg1 : guardCycleRev ((fra_top acc + 1) :: applyOpsRev (fra_ops acc) 0) = true)
      by (apply hguard_of; [intro; lia | intro h2; pose proof (hcap2 h2); lia]).
    set (t1 := if fra_hasInner acc then fra_top acc + 1 - 1 else fra_top acc + 1).
    assert (hg2 : guardCycleRev (t1 :: applyOpsRev (fra_ops acc) 1) = true).
    { apply hguard_of; [intro hI; unfold t1; rewrite hI; pose proof (htop1 hI); lia
                       | intro h2; pose proof (hcap2 h2); lia]. }
    assert (htopEq : (if fra_hasInner acc then t1 - 1 else t1) + 1 =
                     if fra_hasInner acc then fra_top acc else fra_top acc + 2).
    { unfold t1. destruct (fra_hasInner acc) eqn:hI; [pose proof (htop1 eq_refl); lia | lia]. }
    unfold RollFastInv; cbn [rollRev fra_hasInner fra_hasCap fra_cap fra_top fra_ops List.length negb].
    repeat split; try exact hHasCapNext.
    + assert (Hlt : (aNext <? 2) = false) by (apply N.ltb_ge; exact haNext).
      unfold t1 in hg2, htopEq.
      rewrite Hlt, hroll. cbv zeta. cbn [incHeadRev]. rewrite hg1. cbn [negb].
      rewrite hDelta_list. change (0 + 1) with 1.
      rewrite hg2. cbn [negb].
      rewrite hDelta_list. change (1 + 1) with 2. cbn [incHeadRev].
      rewrite hApplyOpsCons, htopEq. reflexivity.
    + f_equal; exact hlen.
    + exact (cap_step_ok (fra_ops acc) revP (fra_hasInner acc) (fra_hasCap acc) (fra_cap acc) _ 2
               hlen hIn hCap hCapInv hcap2).
  - (* S2_sep *)
    match type of hstep with (if negb ?b then None else _) = _ => destruct b eqn:Hok; [| discriminate] end.
    simpl in hstep. inversion hstep; subst; clear hstep.
    rewrite !andb_true_iff, !orb_true_iff, !andb_true_iff, !orb_true_iff, !negb_true_iff, !N.leb_le in Hok.
    destruct Hok as [haNext hInnerCond].
    assert (htop1 : fra_hasInner acc = true -> 1 <= fra_top acc).
    { intro hI. destruct hInnerCond as [hF | [ht1 _]]; [congruence | exact ht1]. }
    assert (hcap1 : (2 <= List.length revP)%nat -> 1 <= fra_cap acc).
    { intro h2.
      assert (hInT : fra_hasInner acc = true) by (rewrite hIn; destruct revP; [simpl in h2; lia | reflexivity]).
      assert (hCapT : fra_hasCap acc = true) by (rewrite hCap; apply Nat.leb_le; exact h2).
      destruct hInnerCond as [hF | [_ [hCF | hc1]]]; congruence || exact hc1. }
    assert (hg1 : guardCycleRev (fra_top acc :: applyOpsRev (fra_ops acc) 0) = true)
      by (apply hguard_of; [exact htop1 | intro h2; pose proof (hcap1 h2); lia]).
    assert (htopEq : (if fra_hasInner acc then fra_top acc - 1 else fra_top acc) + 1 =
                     if fra_hasInner acc then fra_top acc else fra_top acc + 1).
    { destruct (fra_hasInner acc) eqn:hI; [pose proof (htop1 eq_refl); lia | lia]. }
    unfold RollFastInv; cbn [rollRev fra_hasInner fra_hasCap fra_cap fra_top fra_ops List.length negb].
    repeat split; try exact hHasCapNext.
    + assert (Hlt : (aNext <? 1) = false) by (apply N.ltb_ge; exact haNext).
      rewrite Hlt, hroll, hg1. cbn [negb].
      rewrite hDelta_list. change (0 + 1) with 1. cbn [incHeadRev].
      rewrite hApplyOpsCons, htopEq. reflexivity.
    + f_equal; exact hlen.
    + exact (cap_step_ok (fra_ops acc) revP (fra_hasInner acc) (fra_hasCap acc) (fra_cap acc) _ 1
               hlen hIn hCap hCapInv hcap1).
  - (* S3_sep *)
    destruct (1 <=? aNext) eqn:Ha; [| discriminate].
    apply N.leb_le in Ha. simpl in hstep. inversion hstep; subst; clear hstep.
    unfold RollFastInv; cbn [rollRev fra_hasInner fra_hasCap fra_cap fra_top fra_ops List.length negb].
    repeat split; try exact hHasCapNext.
    + assert (Hlt : (aNext <? 1) = false) by (apply N.ltb_ge; exact Ha).
      rewrite Hlt, hroll. cbn [incHeadRev]. rewrite hApplyOpsCons. reflexivity.
    + f_equal; exact hlen.
    + exact (cap_step_ok (fra_ops acc) revP (fra_hasInner acc) (fra_hasCap acc) (fra_cap acc) _ 0
               hlen hIn hCap hCapInv (fun _ => N.le_0_l _)).
Qed.

Lemma tryRollFastLeaf_sound (revP : list (N * Sep4)) (aCur : N) (acc : FastRollAcc)
    (cur : list VTok) (e3 : bool) (s' : RawState)
    (hinv : RollFastInv revP aCur acc)
    (h : tryRollFastLeaf acc cur e3 = Some s') :
  cfg_D [] (2 :: encSepRev revP aCur (expandV cur e3)) -[ tm ]->+ encodeRaw s'.
Proof.
  destruct hinv as [hroll [hlen [hIn _]]].
  unfold tryRollFastLeaf in h.
  destruct revP as [| hdP tlP].
  - rewrite hIn in h. discriminate.
  - assert (hInT : fra_hasInner acc = true) by (rewrite hIn; reflexivity).
    assert (hneOps : fra_ops acc <> []) by (intro h0; rewrite h0 in hlen; simpl in hlen; lia).
    rewrite hInT in h. simpl negb in h.
    destruct (stepTailV cur e3) as [| cfX Y e3'] eqn:Hst; [discriminate |].
    inversion h; subst; clear h.
    pose proof (rollRev_sound (hdP :: tlP) aCur cfX (expandV cur e3) (expandV Y e3') _ hroll
      (stepTailV_sound cur e3 cfX Y e3' Hst)) as hreach.
    unfold encodeRaw. change (encLeft1 [] <{{D}} encRight1 ?R) with (cfg_D [] R).
    assert (hneA : applyOpsRev (fra_ops acc) 0 <> []) by (apply applyOpsRev_ne_nil; exact hneOps).
    destruct (applyOpsRev (fra_ops acc) 0) as [| b bs] eqn:Heq; [contradiction |].
    rewrite (rebuildFastRoll_eq (fra_ops acc) 0 _ hneOps), Heq.
    rewrite <- rebuildZeroChain_cons_cons, expandV_rebuildZeroChain.
    exact hreach.
Qed.

Theorem fastRollChain_target_sound (a0 : N) (steps : list (Sep4 * N)) (cur ts : list VTok)
    (e3 : bool) (accEnd : FastRollAcc) (s' : RawState)
    (hexp : expandV ts e3 = encSepChain a0 steps (expandV cur e3))
    (hsteps : runFastRollSteps (initFastRollAcc a0) steps = Some accEnd)
    (hleaf : tryRollFastLeaf accEnd cur e3 = Some s') :
  encodeRaw (REra false ts e3) -[ tm ]->+ encodeRaw s'.
Proof.
  assert (haux : forall st revP aCur acc,
    RollFastInv revP aCur acc ->
    runFastRollSteps acc st = Some accEnd ->
    cfg_D [] (2 :: encSepChainAux revP aCur st (expandV cur e3)) -[ tm ]->+ encodeRaw s').
  { induction st as [| [sep aNext] tl IH]; intros revP aCur acc hinv hrun.
    - simpl in hrun. inversion hrun; subst; clear hrun.
      exact (tryRollFastLeaf_sound revP aCur accEnd cur e3 s' hinv hleaf).
    - simpl in hrun.
      destruct (stepFastRollAcc acc sep aNext) as [acc' |] eqn:Hst; [| discriminate].
      pose proof (stepFastRollAcc_sound revP aCur acc acc' sep aNext hinv Hst) as hinv'.
      exact (IH ((aCur, sep) :: revP) aNext acc' hinv' hrun). }
  assert (hinit : RollFastInv [] a0 (initFastRollAcc a0)).
  { unfold RollFastInv, initFastRollAcc. simpl.
    repeat split; try reflexivity. intros h2; lia. }
  pose proof (haux steps [] a0 (initFastRollAcc a0) hinit hsteps) as hres.
  unfold encodeRaw. change (encLeft1 [] <{{D}} encRight1 ?R) with (cfg_D [] R).
  rewrite hexp. exact hres.
Qed.

(* ========================================================================== *)
(* Part 1C: 6-Cycle Drain Soundness & Stage-3 (X3) Core Tape Lemmas           *)
(* ========================================================================== *)


Lemma pow4_pos (k : N) : 1 <= 4 ^ k.
Proof.
  induction k using N.peano_ind.
  - rewrite N.pow_0_r. lia.
  - rewrite N.pow_succ_r'. lia.
Qed.

Lemma pow4_succ_nat (k : nat) : 4 ^ (N.of_nat (S k)) = 4 * 4 ^ (N.of_nat k).
Proof.
  rewrite Nat2N.inj_succ, N.pow_succ_r'. reflexivity.
Qed.

Lemma pow4_sub1_div3 (k : nat) : 3 * ((4 ^ (N.of_nat k) - 1) / 3) + 1 = 4 ^ (N.of_nat k).
Proof.
  induction k as [| k IH].
  - reflexivity.
  - rewrite pow4_succ_nat.
    set (u := (4 ^ N.of_nat k - 1) / 3) in *.
    rewrite <- IH.
    replace (4 * (3 * u + 1) - 1) with ((4 * u + 1) * 3) by lia.
    rewrite N.div_mul by lia. lia.
Qed.

(* -------------------------------------------------------------------------- *)
(* 1C.1. Macro #3: q-Iterated 6-Cycle Drain Soundness                         *)
(* -------------------------------------------------------------------------- *)

Definition SixGuard (q : N) (l : list N) : Prop :=
  match l with
  | [] => False
  | [_] => True
  | ak :: rest => 3 * q + 1 <= ak /\ guardMulRev (6 * q) 1 rest = true
  end.

Lemma tail_222_step (t : N) (R : list N) (d a' : N) (Lrest' : list N) :
  cfg_B (a' :: Lrest') (d :: 2 :: 2 :: 2 :: 2 :: 0 :: rep20 (t + 1) R) -[ tm ]->+
  cfg_D ((a' + d + (if false then 1 else 0)) :: Lrest')
        (2 :: 0 :: 0 :: 2 :: 0 :: 0 :: 2 :: rep20 (t + 1) R).
Proof.
  rewrite N.add_0_r.
  pose proof (step_B_two_cons d a' Lrest' (2 :: 2 :: 2 :: 0 :: rep20 (t + 1) R)) as s1.
  pose proof (step_B_two_cons 2 4 ((a' + d) :: Lrest') (2 :: 0 :: rep20 (t + 1) R)) as s2.
  change (4 + 2) with 6 in s2.
  pose proof (step_B_zero_tail 2 4 (6 :: (a' + d) :: Lrest') (rep20 (t + 1) R)) as s3.
  change (4 + 2) with 6 in s3.
  pose proof (peel_D_6 (6 :: (a' + d) :: Lrest') (2 :: rep20 (t + 1) R)) as s4.
  pose proof (peel_D_6 ((a' + d) :: Lrest') (2 :: 0 :: 0 :: 2 :: rep20 (t + 1) R)) as s5.
  exact (ptrans s1 (ptrans s2 (ptrans s3 (ptrans s4 s5)))).
Qed.

Lemma apply6DeltaRev_one_step (q : N) (revA : list N) :
  apply6DeltaRev q (apply6DeltaRev 1 revA) = apply6DeltaRev (q + 1) revA.
Proof.
  destruct revA as [| a [| b rest']].
  - reflexivity.
  - cbn [apply6DeltaRev]. f_equal; lia.
  - destruct (subDeltaRev_cons_ne_nil 6 b rest') as [x [xs hx]].
    cbn [apply6DeltaRev]. rewrite N.mul_1_r, hx.
    cbn [apply6DeltaRev]. rewrite <- hx, subDeltaRev_add.
    f_equal; [lia | f_equal; lia].
Qed.

Lemma apply6DeltaRev_zero (revA : list N) : apply6DeltaRev 0 revA = revA.
Proof.
  destruct revA as [| a [| b rest']].
  - reflexivity.
  - cbn [apply6DeltaRev]. f_equal; lia.
  - cbn [apply6DeltaRev]. rewrite N.mul_0_r, N.sub_0_r, subDeltaRev_zero. reflexivity.
Qed.

Lemma sixCycle_one_sound (revA : list N) (t : N) (R : list N)
    (hguard : SixGuard 1 revA) :
  cfg_D [] (2 :: encZeroRev revA (2 :: 2 :: 0 :: 2 :: rep20 (t + 2) R)) -[ tm ]->+
  cfg_D [] (2 :: encZeroRev (apply6DeltaRev 1 revA) (2 :: 2 :: 0 :: 2 :: rep20 (t + 1) R)).
Proof.
  assert (hrepT : rep20 (t + 2) R = 2 :: 0 :: rep20 (t + 1) R).
  { replace (t + 2) with ((t + 1) + 1) by lia. rewrite rep20_succ. reflexivity. }
  set (x0 := revA).
  set (x1 := incHeadRev (applyDeltaRev x0)).
  set (x2 := applyDeltaRev x1).
  set (x3 := incHeadRev (applyDeltaRev x2)).
  set (x4 := applyDeltaRev x3).
  set (x5 := incHeadRev (applyDeltaRev x4)).
  set (x6 := applyDeltaRev x5).
  assert (hstep1 :
    guardCycleRev x0 = true /\ guardCycleRev x1 = true /\ guardCycleRev x2 = true /\
    guardCycleRev x3 = true /\ guardCycleRev x4 = true /\ guardCycleRev x5 = true /\
    x6 = apply6DeltaRev 1 revA /\
    applyDeltaRev x0 <> [] /\ applyDeltaRev x2 <> [] /\ applyDeltaRev x4 <> []).
  { unfold x6, x5, x4, x3, x2, x1, x0.
    destruct revA as [| ak [| b rest']].
    - contradiction.
    - repeat split; try reflexivity; try discriminate.
      cbn [applyDeltaRev incHeadRev apply6DeltaRev]. f_equal; lia.
    - destruct hguard as [hak h6]. change (6 * 1) with 6 in h6.
      pose proof (guardMulRev_step 5 1 (b :: rest') h6) as h5.
      pose proof (guardMulRev_step 4 1 _ h5) as h4.
      pose proof (guardMulRev_step 3 1 _ h4) as h3.
      pose proof (guardMulRev_step 2 1 _ h3) as h2.
      pose proof (guardMulRev_step 1 1 _ h2) as h1.
      assert (hs1e : subDeltaRev 1 (b :: rest') <> []) by (apply subDeltaRev_ne_nil; discriminate).
      assert (hs2e : subDeltaRev 1 (subDeltaRev 1 (b :: rest')) <> []) by (apply subDeltaRev_ne_nil; exact hs1e).
      assert (hs3e : subDeltaRev 1 (subDeltaRev 1 (subDeltaRev 1 (b :: rest'))) <> []) by (apply subDeltaRev_ne_nil; exact hs2e).
      assert (hs4e : subDeltaRev 1 (subDeltaRev 1 (subDeltaRev 1 (subDeltaRev 1 (b :: rest')))) <> []) by (apply subDeltaRev_ne_nil; exact hs3e).
      assert (hs5e : subDeltaRev 1 (subDeltaRev 1 (subDeltaRev 1 (subDeltaRev 1 (subDeltaRev 1 (b :: rest'))))) <> []) by (apply subDeltaRev_ne_nil; exact hs4e).
      assert (ha0 : applyDeltaRev (ak :: b :: rest') = (ak - 1) :: subDeltaRev 1 (b :: rest')) by reflexivity.
      assert (hx1e : incHeadRev (applyDeltaRev (ak :: b :: rest')) = (ak - 1 + 1) :: subDeltaRev 1 (b :: rest'))
        by (rewrite ha0; reflexivity).
      assert (hx2e : applyDeltaRev (incHeadRev (applyDeltaRev (ak :: b :: rest'))) =
          (ak - 1 + 1 - 1) :: subDeltaRev 1 (subDeltaRev 1 (b :: rest')))
        by (rewrite hx1e; exact (applyDeltaRev_cons_of_ne_nil _ _ hs1e)).
      assert (ha2 : applyDeltaRev (applyDeltaRev (incHeadRev (applyDeltaRev (ak :: b :: rest')))) =
          (ak - 1 + 1 - 1 - 1) :: subDeltaRev 1 (subDeltaRev 1 (subDeltaRev 1 (b :: rest'))))
        by (rewrite hx2e; exact (applyDeltaRev_cons_of_ne_nil _ _ hs2e)).
      assert (hx3e : incHeadRev (applyDeltaRev (applyDeltaRev (incHeadRev (applyDeltaRev (ak :: b :: rest'))))) =
          (ak - 1 + 1 - 1 - 1 + 1) :: subDeltaRev 1 (subDeltaRev 1 (subDeltaRev 1 (b :: rest'))))
        by (rewrite ha2; reflexivity).
      assert (hx4e : applyDeltaRev (incHeadRev (applyDeltaRev (applyDeltaRev (incHeadRev (applyDeltaRev (ak :: b :: rest')))))) =
          (ak - 1 + 1 - 1 - 1 + 1 - 1) :: subDeltaRev 1 (subDeltaRev 1 (subDeltaRev 1 (subDeltaRev 1 (b :: rest')))))
        by (rewrite hx3e; exact (applyDeltaRev_cons_of_ne_nil _ _ hs3e)).
      assert (ha4 : applyDeltaRev (applyDeltaRev (incHeadRev (applyDeltaRev (applyDeltaRev (incHeadRev (applyDeltaRev (ak :: b :: rest'))))))) =
          (ak - 1 + 1 - 1 - 1 + 1 - 1 - 1) :: subDeltaRev 1 (subDeltaRev 1 (subDeltaRev 1 (subDeltaRev 1 (subDeltaRev 1 (b :: rest'))))))
        by (rewrite hx4e; exact (applyDeltaRev_cons_of_ne_nil _ _ hs4e)).
      assert (hx5e : incHeadRev (applyDeltaRev (applyDeltaRev (incHeadRev (applyDeltaRev (applyDeltaRev (incHeadRev (applyDeltaRev (ak :: b :: rest')))))))) =
          (ak - 1 + 1 - 1 - 1 + 1 - 1 - 1 + 1) :: subDeltaRev 1 (subDeltaRev 1 (subDeltaRev 1 (subDeltaRev 1 (subDeltaRev 1 (b :: rest'))))))
        by (rewrite ha4; reflexivity).
      assert (hx6e : applyDeltaRev (incHeadRev (applyDeltaRev (applyDeltaRev (incHeadRev (applyDeltaRev (applyDeltaRev (incHeadRev (applyDeltaRev (ak :: b :: rest'))))))))) =
          (ak - 1 + 1 - 1 - 1 + 1 - 1 - 1 + 1 - 1) :: subDeltaRev 1 (subDeltaRev 1 (subDeltaRev 1 (subDeltaRev 1 (subDeltaRev 1 (subDeltaRev 1 (b :: rest')))))))
        by (rewrite hx5e; exact (applyDeltaRev_cons_of_ne_nil _ _ hs5e)).
      repeat split.
      + cbn [guardCycleRev]. rewrite andb_true_iff, N.leb_le.
        split; [lia | exact (guardMulRev_mono (c1 := 1) (c2 := 6) ltac:(lia) h6)].
      + rewrite hx1e, (guardCycleRev_cons_of_ne_nil _ _ hs1e), andb_true_iff, N.leb_le.
        split; [lia | exact (guardMulRev_mono (c1 := 1) (c2 := 5) ltac:(lia) h5)].
      + rewrite hx2e, (guardCycleRev_cons_of_ne_nil _ _ hs2e), andb_true_iff, N.leb_le.
        split; [lia | exact (guardMulRev_mono (c1 := 1) (c2 := 4) ltac:(lia) h4)].
      + rewrite hx3e, (guardCycleRev_cons_of_ne_nil _ _ hs3e), andb_true_iff, N.leb_le.
        split; [lia | exact (guardMulRev_mono (c1 := 1) (c2 := 3) ltac:(lia) h3)].
      + rewrite hx4e, (guardCycleRev_cons_of_ne_nil _ _ hs4e), andb_true_iff, N.leb_le.
        split; [lia | exact (guardMulRev_mono (c1 := 1) (c2 := 2) ltac:(lia) h2)].
      + rewrite hx5e, (guardCycleRev_cons_of_ne_nil _ _ hs5e), andb_true_iff, N.leb_le.
        split; [lia | exact h1].
      + rewrite hx6e. cbn [apply6DeltaRev]. rewrite !subDeltaRev_add. f_equal; lia.
      + rewrite ha0. discriminate.
      + rewrite ha2. discriminate.
      + rewrite ha4. discriminate. }
  destruct hstep1 as [hg0 [hg1 [hg2 [hg3 [hg4 [hg5 [hx6 [hne0 [hne2 hne4]]]]]]]]].
  pose proof (cycleRev_sound x0 false
    (2 :: 2 :: 0 :: 2 :: rep20 (t + 2) R)
    (2 :: 0 :: 0 :: 2 :: 2 :: rep20 (t + 2) R) hg0
    (tail_220_step (2 :: rep20 (t + 2) R))) as c1.
  rewrite <- (encZeroRev_incHeadRev (applyDeltaRev x0) hne0 (0 :: 2 :: 2 :: rep20 (t + 2) R)) in c1.
  change (incHeadRev (applyDeltaRev x0)) with x1 in c1.
  pose proof (cycleRev_sound x1 false
    (0 :: 2 :: 2 :: rep20 (t + 2) R)
    (2 :: 2 :: 2 :: rep20 (t + 2) R) hg1) as c2.
  spec c2. { intros d a' L'. rewrite N.add_0_r. exact (step_B_zero_tail d a' L' _). }
  change (applyDeltaRev x1) with x2 in c2.
  rewrite hrepT in c2 at 2.
  pose proof (cycleRev_sound x2 false
    (2 :: 2 :: 2 :: 2 :: 0 :: rep20 (t + 1) R)
    (2 :: 0 :: 0 :: 2 :: 0 :: 0 :: 2 :: rep20 (t + 1) R) hg2
    (tail_222_step t R)) as c3.
  rewrite <- (encZeroRev_incHeadRev (applyDeltaRev x2) hne2 (0 :: 2 :: 0 :: 0 :: 2 :: rep20 (t + 1) R)) in c3.
  change (incHeadRev (applyDeltaRev x2)) with x3 in c3.
  pose proof (cycleRev_sound x3 false
    (0 :: 2 :: 0 :: 0 :: 2 :: rep20 (t + 1) R)
    (2 :: 2 :: 0 :: 0 :: 2 :: rep20 (t + 1) R) hg3) as c4.
  spec c4. { intros d a' L'. rewrite N.add_0_r. exact (step_B_zero_tail d a' L' _). }
  change (applyDeltaRev x3) with x4 in c4.
  pose proof (cycleRev_sound x4 false
    (2 :: 2 :: 0 :: 0 :: 2 :: rep20 (t + 1) R)
    (2 :: 0 :: 0 :: 2 :: 0 :: 2 :: rep20 (t + 1) R) hg4
    (tail_220_step (0 :: 2 :: rep20 (t + 1) R))) as c5.
  rewrite <- (encZeroRev_incHeadRev (applyDeltaRev x4) hne4 (0 :: 2 :: 0 :: 2 :: rep20 (t + 1) R)) in c5.
  change (incHeadRev (applyDeltaRev x4)) with x5 in c5.
  pose proof (cycleRev_sound x5 false
    (0 :: 2 :: 0 :: 2 :: rep20 (t + 1) R)
    (2 :: 2 :: 0 :: 2 :: rep20 (t + 1) R) hg5) as c6.
  spec c6. { intros d a' L'. rewrite N.add_0_r. exact (step_B_zero_tail d a' L' _). }
  change (applyDeltaRev x5) with x6 in c6.
  rewrite hx6 in c6.
  exact (ptrans c1 (ptrans c2 (ptrans c3 (ptrans c4 (ptrans c5 c6))))).
Qed.

Lemma sixCycle_iter_pos_sound (k : N) :
  forall (revA : list N) (atgt : N) (R : list N),
    (k + 1) + 1 <= atgt ->
    SixGuard (k + 1) revA ->
    cfg_D [] (2 :: encZeroRev revA (2 :: 2 :: 0 :: 2 :: rep20 atgt R)) -[ tm ]->+
    cfg_D [] (2 :: encZeroRev (apply6DeltaRev (k + 1) revA) (2 :: 2 :: 0 :: 2 :: rep20 (atgt - (k + 1)) R)).
Proof.
  induction k using N.peano_ind; intros revA atgt R hatgt hguard.
  - change (0 + 1) with 1 in *.
    set (t := atgt - 2).
    replace atgt with (t + 2) by lia.
    replace (t + 2 - 1) with (t + 1) by lia.
    exact (sixCycle_one_sound revA t R hguard).
  - set (t := atgt - 2).
    assert (hatgtEq : atgt = t + 2) by lia.
    assert (hg1 : SixGuard 1 revA).
    { destruct revA as [| ak [| b rest']].
      - exact hguard.
      - exact I.
      - destruct hguard as [hak h6q]. split; [lia | apply (guardMulRev_mono (c2 := 6 * (N.succ k + 1))); [lia | exact h6q]]. }
    pose proof (sixCycle_one_sound revA t R hg1) as h1.
    set (revA1 := apply6DeltaRev 1 revA).
    assert (hgNext : SixGuard (k + 1) revA1).
    { unfold revA1. destruct revA as [| ak [| b rest']].
      - contradiction.
      - exact I.
      - destruct hguard as [hak h6q].
        assert (h6q' : guardMulRev (6 * (k + 1) + 6) 1 (b :: rest') = true).
        { replace (6 * (k + 1) + 6) with (6 * (N.succ k + 1)) by lia. exact h6q. }
        pose proof (guardMulRev_subDelta_iter (6 * (k + 1)) 6 (b :: rest') h6q') as hs6.
        destruct (subDeltaRev_cons_ne_nil 6 b rest') as [x [xs hx]].
        cbn [apply6DeltaRev]. rewrite !N.mul_1_r, hx. cbn [SixGuard]. rewrite <- hx.
        split; [lia | exact hs6]. }
    pose proof (IHk revA1 (t + 1) R ltac:(lia) hgNext) as hrest.
    rewrite hatgtEq.
    replace (t + 2 - (N.succ k + 1)) with (t + 1 - (k + 1)) by lia.
    replace (apply6DeltaRev (N.succ k + 1) revA) with (apply6DeltaRev (k + 1) revA1).
    + exact (ptrans h1 hrest).
    + unfold revA1. rewrite apply6DeltaRev_one_step. f_equal; lia.
Qed.

Lemma sixCycle_iter_target_sound (q : N) (revA : list N) (atgt : N) (tail : list VTok) (e3 : bool)
    (hq1 : 1 <= q) (hatgt : q + 1 <= atgt) (hne : revA <> [])
    (hguard : forall i : nat, (i + 1 < List.length revA)%nat -> 1 + 3 * 4 ^ (N.of_nat i) * q <= nth i revA 0) :
  encodeRaw (REra false (rebuildZeroChain revA (VD2 :: VP20 0 :: VD2 :: VP20 (atgt - 1) :: tail)) e3) -[ tm ]->+
  encodeRaw (REra false (rebuildZeroChain (apply6DeltaRev q revA) (VD2 :: VP20 0 :: VD2 :: VP20 (atgt - q - 1) :: tail)) e3).
Proof.
  assert (hsg : SixGuard q revA).
  { destruct revA as [| a [| b rest']].
    - contradiction.
    - exact I.
    - pose proof (hguard 0%nat ltac:(simpl; lia)) as h0.
      cbn [nth N.of_nat] in h0. rewrite N.pow_0_r, N.mul_1_r in h0.
      split; [lia |].
      assert (aux : forall (l : list N) (p : N), l <> [] ->
        (forall i : nat, (i + 1 < List.length l)%nat -> 1 + 12 * p * 4 ^ (N.of_nat i) * q <= nth i l 0) ->
        guardMulRev (6 * q) p l = true).
      { induction l as [| x xs IH]; intros p hnel hall; [contradiction |].
        destruct xs as [| y ys]; [reflexivity |].
        rewrite guardMulRev_cons_cons, andb_true_iff, N.leb_le.
        pose proof (hall 0%nat ltac:(simpl; lia)) as hx.
        cbn [nth N.of_nat] in hx. rewrite N.pow_0_r, N.mul_1_r in hx.
        split; [nia |].
        apply (IH (4 * p)); [discriminate |].
        intros i hi.
        pose proof (hall (S i) ltac:(simpl in hi |- *; lia)) as h1.
        simpl nth in h1. rewrite pow4_succ_nat in h1.
        replace (12 * (4 * p) * 4 ^ N.of_nat i * q) with (12 * p * (4 * 4 ^ N.of_nat i) * q) by (rewrite <- !N.mul_assoc; nia).
        exact h1. }
      apply (aux (b :: rest') 1); [discriminate |].
      intros i hi.
      pose proof (hguard (S i) ltac:(simpl in hi |- *; lia)) as h1.
      simpl nth in h1. rewrite pow4_succ_nat in h1.
      replace (12 * 1 * 4 ^ N.of_nat i * q) with (3 * (4 * 4 ^ N.of_nat i) * q) by (rewrite <- !N.mul_assoc; nia).
      exact h1. }
  set (k := q - 1).
  assert (hqk : q = k + 1) by lia.
  rewrite hqk in hatgt, hsg |- *.
  pose proof (sixCycle_iter_pos_sound k revA atgt (expandV tail e3) hatgt hsg) as hbase.
  assert (hrep_atgt : rep20 atgt (expandV tail e3) = 2 :: 0 :: rep20 (atgt - 1) (expandV tail e3)).
  { replace atgt with ((atgt - 1) + 1) at 1 by lia. rewrite rep20_succ. reflexivity. }
  assert (hrep_atgtq : rep20 (atgt - (k + 1)) (expandV tail e3) = 2 :: 0 :: rep20 (atgt - (k + 1) - 1) (expandV tail e3)).
  { replace (atgt - (k + 1)) with ((atgt - (k + 1) - 1) + 1) at 1 by lia. rewrite rep20_succ. reflexivity. }
  unfold encodeRaw, cfg_D in *.
  rewrite !expandV_rebuildZeroChain.
  cbn [expandV].
  replace (0 + 1) with 1 by lia. rewrite rep20_1.
  replace (atgt - 1 + 1) with atgt by lia.
  replace (atgt - (k + 1) - 1 + 1) with (atgt - (k + 1)) by lia.
  exact hbase.
Qed.

(* -------------------------------------------------------------------------- *)
(* 1C.2. Stage-3 (X3) Core Tape Encoding & Sweeping / Rolling Lemmas          *)
(* -------------------------------------------------------------------------- *)

Lemma encZeroRev_append (xs ys tail : list N) (hxs : xs <> []) (hys : ys <> []) :
  encZeroRev (xs ++ ys) tail = encZeroRev ys (0 :: encZeroRev xs tail).
Proof.
  revert ys tail hxs hys.
  induction xs as [| a rest IH]; intros ys tail hxs hys; [contradiction |].
  destruct rest as [| b rest'].
  - simpl app. rewrite (encZeroRev_cons_of_ne_nil a ys hys tail). reflexivity.
  - assert (hne : b :: rest' <> []) by discriminate.
    assert (hne2 : b :: (rest' ++ ys) <> []) by discriminate.
    change (encZeroRev (a :: b :: (rest' ++ ys)) tail = encZeroRev ys (0 :: encZeroRev (a :: b :: rest') tail)).
    rewrite (encZeroRev_cons_of_ne_nil a _ hne2 tail), (encZeroRev_cons_of_ne_nil a _ hne tail).
    exact (IH ys (0 :: rep20 a tail) hne hys).
Qed.

Fixpoint encS3Rev (l : list N) (tail : list N) : list N :=
  match l with
  | [] => tail
  | a :: rest => encS3Rev rest (2 :: 2 :: rep20 a tail)
  end.

Fixpoint encS3NoLead (l : list N) (tail : list N) : list N :=
  match l with
  | [] => tail
  | [a] => rep20 a tail
  | a :: rest => encS3NoLead rest (2 :: 2 :: rep20 a tail)
  end.

Lemma encS3Rev_eq_two_two (xs tail : list N) (hne : xs <> []) :
  encS3Rev xs tail = 2 :: 2 :: encS3NoLead xs tail.
Proof.
  revert tail hne. induction xs as [| a rest IH]; intros tail hne; [contradiction |].
  destruct rest as [| b rest'].
  - reflexivity.
  - cbn [encS3Rev encS3NoLead]. apply IH. discriminate.
Qed.

Fixpoint dropTail (p : N) (l : list N) : list N :=
  match l with
  | [] => []
  | a :: rest => (a - 2 * p) :: dropTail (4 * p) rest
  end.

Fixpoint dropS3 (p : N) (l : list N) : list N :=
  match l with
  | [] => []
  | a :: rest => (a - 2 * p - 1) :: dropS3 (4 * p) rest
  end.

Fixpoint PeelGuard (p : N) (l : list N) : Prop :=
  match l with
  | [] => True
  | a :: rest => 2 * p + 1 <= a /\ PeelGuard (4 * p) rest
  end.

Fixpoint shiftSub (s p : N) (l : list N) : list N :=
  match l with
  | [] => []
  | a :: rest => (a - 2 * s * p) :: shiftSub s (4 * p) rest
  end.

Fixpoint shiftSubS3 (s p : N) (l : list N) : list N :=
  match l with
  | [] => []
  | a :: rest => (a - 2 * s * p - 1) :: shiftSubS3 s (4 * p) rest
  end.

Definition shiftTail (h s : N) (l : list N) : list N :=
  match l with
  | [] => []
  | a :: rest => (a - h) :: shiftSub s 1 rest
  end.

Definition shiftTailS3 (h s : N) (l : list N) : list N :=
  match l with
  | [] => []
  | a :: rest => (a - h - 1) :: shiftSubS3 s 1 rest
  end.

Fixpoint TailSubOK (c p : N) (l : list N) : Prop :=
  match l with
  | [] => True
  | a :: rest => 2 * c * p + 3 <= a /\ TailSubOK c (4 * p) rest
  end.

Definition TailOK (revTail : list N) : Prop :=
  match revTail with
  | [] => False
  | bm :: rest => 18 <= bm /\ TailSubOK 30 1 rest
  end.

Fixpoint RollTailGuard (p : N) (l : list N) : Prop :=
  match l with
  | [] => True
  | a :: rest => 2 * p + 2 <= a /\ RollTailGuard (4 * p) rest
  end.

Lemma dropTail_len (p : N) (xs : list N) : List.length (dropTail p xs) = List.length xs.
Proof.
  revert p. induction xs as [| a rest IH]; intro p; [reflexivity |].
  simpl. f_equal. apply IH.
Qed.

Lemma dropS3_len (p : N) (xs : list N) : List.length (dropS3 p xs) = List.length xs.
Proof.
  revert p. induction xs as [| a rest IH]; intro p; [reflexivity |].
  simpl. f_equal. apply IH.
Qed.

Lemma shiftSub_len (s p : N) (xs : list N) : List.length (shiftSub s p xs) = List.length xs.
Proof.
  revert p. induction xs as [| a rest IH]; intro p; [reflexivity |].
  simpl. f_equal. apply IH.
Qed.

Lemma shiftSubS3_len (s p : N) (xs : list N) : List.length (shiftSubS3 s p xs) = List.length xs.
Proof.
  revert p. induction xs as [| a rest IH]; intro p; [reflexivity |].
  simpl. f_equal. apply IH.
Qed.

Lemma shiftTail_len (h s : N) (xs : list N) : List.length (shiftTail h s xs) = List.length xs.
Proof.
  destruct xs as [| a rest]; [reflexivity | simpl; f_equal; apply shiftSub_len].
Qed.

Lemma subDeltaRev_cons_of_ne_nil (p a : N) (rest : list N) (h : rest <> []) :
  subDeltaRev p (a :: rest) = (a - 2 * p) :: subDeltaRev (4 * p) rest.
Proof. destruct rest; [contradiction | reflexivity]. Qed.

Lemma guardMulRev_cons_of_ne_nil (c p a : N) (rest : list N) (h : rest <> []) :
  guardMulRev c p (a :: rest) = ((2 * c * p + 1 <=? a) && guardMulRev c (4 * p) rest).
Proof. destruct rest; [contradiction | reflexivity]. Qed.

Lemma tailSubOK_mono {c1 c2 p : N} {xs : list N} (hle : c1 <= c2) (h : TailSubOK c2 p xs) :
  TailSubOK c1 p xs.
Proof.
  revert p h. induction xs as [| a rest IH]; intros p h; [exact I |].
  destruct h as [ha hr]. split; [nia | exact (IH (4 * p) hr)].
Qed.

Lemma peelGuard_mono {p q : N} {xs : list N} (hle : p <= q) (h : PeelGuard q xs) :
  PeelGuard p xs.
Proof.
  revert p q hle h. induction xs as [| a rest IH]; intros p q hle h; [exact I |].
  destruct h as [ha hr]. split; [lia | exact (IH (4 * p) (4 * q) ltac:(lia) hr)].
Qed.

Lemma rollTailGuard_mono {p q : N} {xs : list N} (hle : p <= q) (h : RollTailGuard q xs) :
  RollTailGuard p xs.
Proof.
  revert p q hle h. induction xs as [| a rest IH]; intros p q hle h; [exact I |].
  destruct h as [ha hr]. split; [lia | exact (IH (4 * p) (4 * q) ltac:(lia) hr)].
Qed.

Lemma rollTailGuard_to_peelGuard {p : N} {xs : list N} (h : RollTailGuard p xs) :
  PeelGuard p xs.
Proof.
  revert p h. induction xs as [| a rest IH]; intros p h; [exact I |].
  destruct h as [ha hr]. split; [lia | exact (IH (4 * p) hr)].
Qed.

Lemma peelGuard_of_shiftSub (c s p : N) (xs : list N) (h : TailSubOK (s + c) p xs) :
  PeelGuard (c * p) (shiftSub s p xs).
Proof.
  revert p h. induction xs as [| a rest IH]; intros p h; [exact I |].
  destruct h as [ha hr]. cbn [PeelGuard shiftSub]. split; [nia |].
  replace (4 * (c * p)) with (c * (4 * p)) by lia.
  exact (IH (4 * p) hr).
Qed.

Lemma dropTail_shiftSub (c s p : N) (xs : list N) :
  dropTail (c * p) (shiftSub s p xs) = shiftSub (s + c) p xs.
Proof.
  revert p. induction xs as [| a rest IH]; intro p; [reflexivity |].
  cbn [dropTail shiftSub]. f_equal; [nia |].
  replace (4 * (c * p)) with (c * (4 * p)) by lia.
  exact (IH (4 * p)).
Qed.

Lemma dropS3_dropTail3 (p : N) (xs : list N) :
  dropS3 p (dropTail (3 * p) xs) = dropS3 (4 * p) xs.
Proof.
  revert p. induction xs as [| a rest IH]; intro p; [reflexivity |].
  cbn [dropS3 dropTail]. f_equal; [lia |].
  replace (4 * (3 * p)) with (3 * (4 * p)) by lia.
  exact (IH (4 * p)).
Qed.

Lemma dropS3_shiftSub (s p : N) (xs : list N) :
  dropS3 p (shiftSub s p xs) = shiftSubS3 (s + 1) p xs.
Proof.
  revert p. induction xs as [| a rest IH]; intro p; [reflexivity |].
  cbn [dropS3 shiftSub shiftSubS3]. f_equal; [nia | exact (IH (4 * p))].
Qed.

Lemma shiftSub_map_succ (s p : N) (xs : list N) (h : TailSubOK s p xs) :
  List.map (fun x => x + 1) (shiftSubS3 s p xs) = shiftSub s p xs.
Proof.
  revert p h. induction xs as [| a rest IH]; intros p h; [reflexivity |].
  destruct h as [ha hr]. cbn [List.map shiftSubS3 shiftSub]. f_equal; [nia | exact (IH (4 * p) hr)].
Qed.

Lemma shiftTailS3_map_succ (h s : N) (xs : list N) (hh : h <= 15) (hs : s <= 30) (hok : TailOK xs) :
  List.map (fun x => x + 1) (shiftTailS3 h s xs) = shiftTail h s xs.
Proof.
  destruct xs as [| bm rest]; [contradiction |].
  destruct hok as [hbm hrest]. cbn [List.map shiftTailS3 shiftTail]. f_equal; [lia |].
  exact (shiftSub_map_succ s 1 rest (tailSubOK_mono hs hrest)).
Qed.

Lemma subDeltaRev_append_dropTail (p : N) (xs ys : list N) (hys : ys <> []) :
  subDeltaRev p (xs ++ ys) = dropTail p xs ++ subDeltaRev (p * 4 ^ (N.of_nat (List.length xs))) ys.
Proof.
  revert p. induction xs as [| a rest IH]; intro p.
  - cbn [app dropTail List.length N.of_nat]. rewrite N.pow_0_r, N.mul_1_r. reflexivity.
  - assert (hne : rest ++ ys <> []) by (intro he; apply app_eq_nil in he; destruct he; contradiction).
    cbn [List.length app dropTail].
    rewrite (subDeltaRev_cons_of_ne_nil p a (rest ++ ys) hne), IH, pow4_succ_nat.
    f_equal. f_equal. f_equal. lia.
Qed.

Lemma peelGuard_dropTail3 {p : N} {xs : list N} (h : PeelGuard (4 * p) xs) :
  PeelGuard p (dropTail (3 * p) xs).
Proof.
  revert p h. induction xs as [| a rest IH]; intros p h; [exact I |].
  destruct h as [ha hr]. cbn [PeelGuard dropTail]. split; [lia |].
  replace (4 * (3 * p)) with (3 * (4 * p)) by lia.
  exact (IH (4 * p) hr).
Qed.

Lemma guardMulRev_append_peel (c p : N) (xs ys : list N) (hys : ys <> [])
    (hxs : PeelGuard (c * p) xs) (hgy : guardMulRev c (p * 4 ^ (N.of_nat (List.length xs))) ys = true) :
  guardMulRev c p (xs ++ ys) = true.
Proof.
  revert p hxs hgy. induction xs as [| a rest IH]; intros p hxs hgy.
  - cbn [app List.length N.of_nat] in *. rewrite N.pow_0_r, N.mul_1_r in hgy. exact hgy.
  - assert (hne : rest ++ ys <> []) by (intro he; apply app_eq_nil in he; destruct he; contradiction).
    cbn [app]. rewrite (guardMulRev_cons_of_ne_nil c p a (rest ++ ys) hne), andb_true_iff, N.leb_le.
    destruct hxs as [ha hrest]. split; [lia |].
    apply (IH (4 * p)).
    + replace (c * (4 * p)) with (4 * (c * p)) by lia. exact hrest.
    + cbn [List.length] in hgy. rewrite pow4_succ_nat in hgy.
      replace (4 * p * 4 ^ N.of_nat (List.length rest)) with (p * (4 * 4 ^ N.of_nat (List.length rest))) by lia.
      exact hgy.
Qed.

Lemma guardMulRev_pow4_eq (c : N) (k : nat) (xs : list N) :
  guardMulRev c (4 ^ (N.of_nat k)) xs = guardMulRev (c * 4 ^ (N.of_nat k)) 1 xs.
Proof.
  revert c. induction k as [| k IH]; intro c.
  - cbn [N.of_nat]. rewrite N.pow_0_r, N.mul_1_r. reflexivity.
  - rewrite pow4_succ_nat, guardMulRev_scale4, IH. f_equal. lia.
Qed.

Lemma tail_s3_fold_true :
  forall (xs : list N) (tailIn tailOut : list N),
    (forall d a' Lrest',
      cfg_B (a' :: Lrest') (d :: tailIn) -[ tm ]->+
      cfg_D ((a' + d + 1) :: Lrest') (2 :: 0 :: tailOut)) ->
    xs <> [] ->
    forall d a' Lrest',
      cfg_B (a' :: Lrest') (d :: encS3Rev xs tailIn) -[ tm ]->+
      cfg_D ((a' + d + 1) :: Lrest') (2 :: 0 :: 0 :: encZeroRev (List.map (fun x => x + 1) xs) tailOut).
Proof.
  induction xs as [| a rest IH]; intros tailIn tailOut hstep hne d a' Lrest'; [contradiction |].
  destruct rest as [| b rest'].
  - pose proof (tail_22_rep20 a true tailIn (2 :: 0 :: tailOut) hstep d a' Lrest') as hs.
    simpl encS3Rev. simpl List.map. simpl encZeroRev.
    rewrite rep20_add_one_right in hs. exact hs.
  - assert (hstep1 : forall d0 a0 L0,
      cfg_B (a0 :: L0) (d0 :: 2 :: 2 :: rep20 a tailIn) -[ tm ]->+
      cfg_D ((a0 + d0 + 1) :: L0) (2 :: 0 :: (0 :: rep20 (a + 1) tailOut))).
    { intros d0 a0 L0.
      pose proof (tail_22_rep20 a true tailIn (2 :: 0 :: tailOut) hstep d0 a0 L0) as hs.
      rewrite rep20_add_one_right in hs. exact hs. }
    pose proof (IH (2 :: 2 :: rep20 a tailIn) (0 :: rep20 (a + 1) tailOut) hstep1 ltac:(discriminate) d a' Lrest') as hr.
    cbn [encS3Rev List.map encZeroRev] in hr |- *.
    exact hr.
Qed.

Lemma peel1_s0_to_s3 (revA : list N) (b : N) (tail : list N)
    (hb : 1 <= b) (hne : revA <> [])
    (hg0 : guardCycleRev revA = true)
    (hg1 : guardCycleRev (applyDeltaRev revA) = true)
    (hg2 : guardCycleRev (incHeadRev (applyDeltaRev (applyDeltaRev revA))) = true) :
  cfg_D [] (2 :: encZeroRev revA (0 :: rep20 b tail)) -[ tm ]->+
  cfg_D [] (2 :: encZeroRev (applyDeltaRev (incHeadRev (applyDeltaRev (applyDeltaRev revA))))
                   (2 :: 2 :: rep20 (b - 1) tail)).
Proof.
  assert (hrep : rep20 b tail = 2 :: 0 :: rep20 (b - 1) tail).
  { replace b with ((b - 1) + 1) at 1 by lia. rewrite rep20_succ. reflexivity. }
  pose proof (cycleRev_sound revA false (0 :: 2 :: 0 :: rep20 (b - 1) tail) (2 :: 2 :: 0 :: rep20 (b - 1) tail) hg0) as c1.
  spec c1. { intros d a0 L0. rewrite N.add_0_r. exact (step_B_zero_tail d a0 L0 _). }
  assert (hne1 : applyDeltaRev revA <> []) by (apply applyDeltaRev_ne_nil; exact hne).
  assert (hne2 : applyDeltaRev (applyDeltaRev revA) <> []) by (apply applyDeltaRev_ne_nil; exact hne1).
  pose proof (cycleRev_sound (applyDeltaRev revA) false
    (2 :: 2 :: 0 :: rep20 (b - 1) tail) (2 :: 0 :: 0 :: 2 :: rep20 (b - 1) tail) hg1
    (tail_220_step (rep20 (b - 1) tail))) as c2.
  rewrite <- (encZeroRev_incHeadRev (applyDeltaRev (applyDeltaRev revA)) hne2 (0 :: 2 :: rep20 (b - 1) tail)) in c2.
  pose proof (cycleRev_sound (incHeadRev (applyDeltaRev (applyDeltaRev revA))) false
    (0 :: 2 :: rep20 (b - 1) tail) (2 :: 2 :: rep20 (b - 1) tail) hg2) as c3.
  spec c3. { intros d a0 L0. rewrite N.add_0_r. exact (step_B_zero_tail d a0 L0 _). }
  rewrite hrep. exact (ptrans c1 (ptrans c2 c3)).
Qed.

Lemma peel1_delta_cons (a : N) (rest : list N) (ha : 2 <= a) (hr : rest <> []) :
  applyDeltaRev (incHeadRev (applyDeltaRev (applyDeltaRev (a :: rest)))) =
  (a - 2) :: subDeltaRev 3 rest.
Proof.
  destruct rest as [| b bs]; [contradiction |].
  destruct (subDeltaRev_cons_ne_nil 1 b bs) as [x1 [xs1 h1]].
  destruct (subDeltaRev_cons_ne_nil 1 x1 xs1) as [x2 [xs2 h2]].
  change (applyDeltaRev (a :: b :: bs)) with ((a - 1) :: subDeltaRev 1 (b :: bs)).
  rewrite h1.
  change (applyDeltaRev ((a - 1) :: x1 :: xs1)) with ((a - 1 - 1) :: subDeltaRev 1 (x1 :: xs1)).
  rewrite h2.
  cbn [incHeadRev applyDeltaRev].
  rewrite <- h2, <- h1, !subDeltaRev_add.
  f_equal; lia.
Qed.

Lemma guardCycleRev_peel_of_mul3 (a : N) (rest : list N) (ha : 3 <= a) (hr : rest <> [])
    (hg : guardMulRev 3 1 rest = true) :
  guardCycleRev (a :: rest) = true /\
  guardCycleRev (applyDeltaRev (a :: rest)) = true /\
  guardCycleRev (incHeadRev (applyDeltaRev (applyDeltaRev (a :: rest)))) = true.
Proof.
  destruct rest as [| b bs]; [contradiction |].
  destruct (subDeltaRev_cons_ne_nil 1 b bs) as [x1 [xs1 h1]].
  destruct (subDeltaRev_cons_ne_nil 1 x1 xs1) as [x2 [xs2 h2]].
  pose proof (guardMulRev_step 2 1 (b :: bs) hg) as hg1.
  pose proof (guardMulRev_step 1 1 (subDeltaRev 1 (b :: bs)) hg1) as hg2.
  repeat split.
  - cbn [guardCycleRev]. rewrite andb_true_iff, N.leb_le.
    split; [lia | exact (guardMulRev_mono (c1 := 1) (c2 := 3) ltac:(lia) hg)].
  - change (applyDeltaRev (a :: b :: bs)) with ((a - 1) :: subDeltaRev 1 (b :: bs)).
    rewrite h1. cbn [guardCycleRev]. rewrite <- h1, andb_true_iff, N.leb_le.
    split; [lia | exact (guardMulRev_mono (c1 := 1) (c2 := 2) ltac:(lia) hg1)].
  - change (applyDeltaRev (a :: b :: bs)) with ((a - 1) :: subDeltaRev 1 (b :: bs)).
    rewrite h1.
    change (applyDeltaRev ((a - 1) :: x1 :: xs1)) with ((a - 1 - 1) :: subDeltaRev 1 (x1 :: xs1)).
    rewrite h2. cbn [incHeadRev guardCycleRev]. rewrite <- h2, <- h1, andb_true_iff, N.leb_le.
    split; [lia | exact hg2].
Qed.

Lemma sweep_and_peel_raw_len :
  forall (n : nat) (xs : list N) (b a5 : N) (revR tail : list N),
    List.length xs = n ->
    revR <> [] ->
    1 <= b ->
    PeelGuard 1 xs ->
    2 * (4 ^ (N.of_nat (List.length xs)) - 1) + 3 <= a5 ->
    guardMulRev (4 * 4 ^ (N.of_nat (List.length xs)) - 1) 1 revR = true ->
    let revL := a5 :: revR in
    let revL' := subDeltaRev (4 ^ (N.of_nat (List.length xs)) - 1) revL in
    cfg_D [] (2 :: encZeroRev (xs ++ revL) (0 :: rep20 b tail)) -[ tm ]->+
    cfg_D [] (2 :: encZeroRev
      (applyDeltaRev (incHeadRev (applyDeltaRev (applyDeltaRev revL'))))
      (encS3Rev ((b - 1) :: dropS3 1 xs) tail)).
Proof.
  induction n as [| n IH]; intros xs b a5 revR tail hlen hneR hb hpg ha5 hg; intros revL revL'.
  - destruct xs; [| discriminate].
    unfold revL', revL. simpl List.length. rewrite N.pow_0_r in *.
    replace (1 - 1) with 0 by lia. rewrite subDeltaRev_zero.
    replace (4 * 1 - 1) with 3 in hg by lia.
    simpl app. simpl dropS3. simpl encS3Rev.
    destruct (guardCycleRev_peel_of_mul3 a5 revR ltac:(lia) hneR hg) as [hg0 [hg1 hg2]].
    exact (peel1_s0_to_s3 (a5 :: revR) b tail hb ltac:(discriminate) hg0 hg1 hg2).
  - destruct xs as [| a rest]; [discriminate |].
    simpl List.length in hlen. inversion hlen as [hlen_rest]; clear hlen.
    assert (hrestL : rest ++ (a5 :: revR) <> [])
      by (intro he; apply app_eq_nil in he; destruct he; discriminate).
    destruct hpg as [ha3 hpgRest].
    assert (hpow : 4 ^ N.of_nat (List.length (a :: rest)) = 4 * 4 ^ N.of_nat (List.length rest))
      by (simpl List.length; apply pow4_succ_nat).
    pose proof (pow4_pos (N.of_nat (List.length rest))) as hpos.
    assert (hgRest : PeelGuard (3 * 1) rest)
      by (change (3 * 1) with 3; apply (peelGuard_mono (q := 4)); [lia | exact hpgRest]).
    assert (hgTail : guardMulRev 3 (1 * 4 ^ N.of_nat (List.length rest)) (a5 :: revR) = true).
    { rewrite N.mul_1_l, (guardMulRev_cons_of_ne_nil _ _ a5 revR hneR), andb_true_iff, N.leb_le.
      split; [rewrite hpow in ha5; lia |].
      rewrite guardMulRev_scale4, guardMulRev_pow4_eq.
      apply (guardMulRev_mono (c2 := 4 * 4 ^ N.of_nat (List.length (a :: rest)) - 1));
        [rewrite hpow; lia | exact hg]. }
    pose proof (guardMulRev_append_peel 3 1 rest (a5 :: revR) ltac:(discriminate) hgRest hgTail) as hgFull.
    destruct (guardCycleRev_peel_of_mul3 a (rest ++ (a5 :: revR)) ltac:(lia) hrestL hgFull) as [hg0 [hg1 hg2]].
    pose proof (peel1_s0_to_s3 (a :: (rest ++ (a5 :: revR))) b tail hb ltac:(discriminate) hg0 hg1 hg2) as h1.
    pose proof (peel1_delta_cons a (rest ++ (a5 :: revR)) ltac:(lia) hrestL) as h1d.
    rewrite (subDeltaRev_append_dropTail 3 rest (a5 :: revR) ltac:(discriminate)) in h1d.
    set (rest' := dropTail 3 rest).
    set (k3 := 3 * 4 ^ N.of_nat (List.length rest)).
    set (a5' := a5 - 2 * k3).
    assert (hsubEq : subDeltaRev k3 revL = a5' :: subDeltaRev (4 * k3) revR)
      by (unfold revL, a5'; exact (subDeltaRev_cons_of_ne_nil k3 a5 revR hneR)).
    assert (hneR' : subDeltaRev (4 * k3) revR <> []) by (apply subDeltaRev_ne_nil; exact hneR).
    assert (hrestLen : List.length rest' = List.length rest) by (apply dropTail_len).
    assert (hpg' : PeelGuard 1 rest') by (unfold rest'; exact (peelGuard_dropTail3 (p := 1) hpgRest)).
    assert (ha5_bound : 2 * (4 ^ N.of_nat (List.length rest') - 1) + 3 <= a5').
    { rewrite hrestLen. unfold a5', k3. rewrite hpow in ha5. lia. }
    assert (hgNext' : guardMulRev (4 * 4 ^ N.of_nat (List.length rest') - 1) 1 (subDeltaRev (4 * k3) revR) = true).
    { rewrite hrestLen.
      assert (hsum : (4 * 4 ^ N.of_nat (List.length rest) - 1) + 4 * k3 = 4 * 4 ^ N.of_nat (List.length (a :: rest)) - 1)
        by (unfold k3; rewrite hpow; lia).
      rewrite <- hsum in hg.
      exact (guardMulRev_subDelta_iter _ _ revR hg). }
    pose proof (IH rest' (a - 2) a5' (subDeltaRev (4 * k3) revR) (2 :: 2 :: rep20 (b - 1) tail)
      ltac:(lia) hneR' ltac:(lia) hpg' ha5_bound hgNext') as h2.
    assert (hneMid : rest' ++ (a5' :: subDeltaRev (4 * k3) revR) <> [])
      by (intro he; apply app_eq_nil in he; destruct he; discriminate).
    rewrite h1d in h1.
    change (3 * 4 ^ N.of_nat (List.length rest)) with k3 in h1.
    fold revL rest' in h1.
    rewrite hsubEq in h1.
    rewrite (encZeroRev_cons_of_ne_nil (a - 2) _ hneMid (2 :: 2 :: rep20 (b - 1) tail)) in h1.
    assert (hsubComb : subDeltaRev (4 ^ N.of_nat (List.length rest') - 1) (a5' :: subDeltaRev (4 * k3) revR) = revL').
    { unfold revL'. rewrite <- hsubEq, subDeltaRev_add, hrestLen.
      f_equal. unfold k3. rewrite hpow. lia. }
    assert (hs3Eq : encS3Rev ((a - 2 - 1) :: dropS3 1 rest') (2 :: 2 :: rep20 (b - 1) tail) =
                    encS3Rev ((b - 1) :: dropS3 1 (a :: rest)) tail).
    { cbn [encS3Rev dropS3]. unfold rest'.
      pose proof (dropS3_dropTail3 1 rest) as hdt. rewrite N.mul_1_r in hdt.
      rewrite hdt. reflexivity. }
    cbv zeta in h2. rewrite hsubComb, hs3Eq in h2.
    exact (ptrans h1 h2).
Qed.

Lemma sweep_and_peel_raw (xs : list N) (b a5 : N) (revR tail : list N)
    (hneR : revR <> []) (hb : 1 <= b) (hpg : PeelGuard 1 xs)
    (ha5 : 2 * (4 ^ (N.of_nat (List.length xs)) - 1) + 3 <= a5)
    (hg : guardMulRev (4 * 4 ^ (N.of_nat (List.length xs)) - 1) 1 revR = true) :
  let revL := a5 :: revR in
  let revL' := subDeltaRev (4 ^ (N.of_nat (List.length xs)) - 1) revL in
  cfg_D [] (2 :: encZeroRev (xs ++ revL) (0 :: rep20 b tail)) -[ tm ]->+
  cfg_D [] (2 :: encZeroRev
    (applyDeltaRev (incHeadRev (applyDeltaRev (applyDeltaRev revL'))))
    (encS3Rev ((b - 1) :: dropS3 1 xs) tail)).
Proof.
  exact (sweep_and_peel_raw_len (List.length xs) xs b a5 revR tail eq_refl hneR hb hpg ha5 hg).
Qed.

Lemma roll_s1_one_raw (b r0 : N) (rs : list N) (cf : bool) (tailIn tailOut : list N)
    (hrs : rs <> []) (hb : 1 <= b) (hr0 : 3 <= r0) (hgrs : guardMulRev 3 1 rs = true)
    (hstep : forall d a' Lrest',
      cfg_B (a' :: Lrest') (d :: tailIn) -[ tm ]->+
      cfg_D ((a' + d + (if cf then 1 else 0)) :: Lrest') tailOut) :
  cfg_D [] (2 :: encZeroRev (r0 :: rs) (2 :: rep20 b tailIn)) -[ tm ]->+
  cfg_D [] ((if cf then 4 else 2) :: encZeroRev ((b - 1) :: (r0 - 1) :: subDeltaRev 3 rs) tailOut).
Proof.
  destruct (guardCycleRev_peel_of_mul3 r0 rs hr0 hrs hgrs) as [hg1 _].
  assert (hrep : rep20 b tailIn = 2 :: 0 :: rep20 (b - 1) tailIn).
  { replace b with ((b - 1) + 1) at 1 by lia. rewrite rep20_succ. reflexivity. }
  set (r1 := r0 :: rs).
  set (r2 := applyDeltaRev r1).
  set (r2b := incHeadRev r2).
  set (r3 := applyDeltaRev r2b).
  set (r4 := applyDeltaRev r3).
  assert (hne2 : r2 <> []) by (apply applyDeltaRev_ne_nil; discriminate).
  assert (hne3 : r3 <> []) by (apply applyDeltaRev_ne_nil, incHeadRev_ne_nil; exact hne2).
  assert (hne4 : r4 <> []) by (apply applyDeltaRev_ne_nil; exact hne3).
  assert (hne_s1 : subDeltaRev 1 rs <> []) by (apply subDeltaRev_ne_nil; exact hrs).
  assert (hne_s2 : subDeltaRev 2 rs <> []) by (apply subDeltaRev_ne_nil; exact hrs).
  assert (hr2_eq : r2 = (r0 - 1) :: subDeltaRev 1 rs) by (unfold r2, r1; exact (applyDeltaRev_cons_of_ne_nil r0 rs hrs)).
  assert (hr2b_eq : r2b = (r0 - 1 + 1) :: subDeltaRev 1 rs) by (unfold r2b; rewrite hr2_eq; reflexivity).
  assert (hr3_eq : r3 = (r0 - 1 + 1 - 1) :: subDeltaRev 2 rs).
  { unfold r3. rewrite hr2b_eq, (applyDeltaRev_cons_of_ne_nil _ _ hne_s1), subDeltaRev_add. reflexivity. }
  assert (hr4_eq : r4 = (r0 - 1 + 1 - 1 - 1) :: subDeltaRev 3 rs).
  { unfold r4. rewrite hr3_eq, (applyDeltaRev_cons_of_ne_nil _ _ hne_s2), subDeltaRev_add. reflexivity. }
  assert (hinc4 : incHeadRev r4 = (r0 - 1) :: subDeltaRev 3 rs).
  { rewrite hr4_eq. cbn [incHeadRev]. f_equal; lia. }
  assert (hg2b : guardCycleRev r2b = true).
  { rewrite hr2b_eq, (guardCycleRev_cons_of_ne_nil _ _ hne_s1), andb_true_iff, N.leb_le.
    pose proof (guardMulRev_step 2 1 rs hgrs) as hs1.
    split; [lia | exact (guardMulRev_mono (c1 := 1) (c2 := 2) ltac:(lia) hs1)]. }
  assert (hg3 : guardCycleRev r3 = true).
  { rewrite hr3_eq, (guardCycleRev_cons_of_ne_nil _ _ hne_s2), andb_true_iff, N.leb_le.
    pose proof (guardMulRev_step 2 1 rs hgrs) as hs1.
    pose proof (guardMulRev_step 1 1 _ hs1) as hs2.
    rewrite subDeltaRev_add in hs2.
    split; [lia | exact hs2]. }
  pose proof (cycleRev_sound r1 false (2 :: 2 :: 0 :: rep20 (b - 1) tailIn)
    (2 :: 0 :: 0 :: 2 :: rep20 (b - 1) tailIn) hg1 (tail_220_step (rep20 (b - 1) tailIn))) as c1.
  change (applyDeltaRev r1) with r2 in c1.
  rewrite <- (encZeroRev_incHeadRev r2 hne2 (0 :: 2 :: rep20 (b - 1) tailIn)) in c1.
  change (incHeadRev r2) with r2b in c1.
  pose proof (cycleRev_sound r2b false (0 :: 2 :: rep20 (b - 1) tailIn)
    (2 :: 2 :: rep20 (b - 1) tailIn) hg2b) as c2.
  spec c2. { intros d a0 L0. rewrite N.add_0_r. exact (step_B_zero_tail d a0 L0 _). }
  change (applyDeltaRev r2b) with r3 in c2.
  pose proof (cycleRev_sound r3 cf (2 :: 2 :: rep20 (b - 1) tailIn)
    (2 :: 0 :: 0 :: rep20 (b - 1) tailOut) hg3 (tail_22_rep20 (b - 1) cf tailIn tailOut hstep)) as c3.
  change (applyDeltaRev r3) with r4 in c3.
  rewrite <- (encZeroRev_incHeadRev r4 hne4 (0 :: rep20 (b - 1) tailOut)) in c3.
  assert (hneInc : incHeadRev r4 <> []) by (apply incHeadRev_ne_nil; exact hne4).
  rewrite <- (encZeroRev_cons_of_ne_nil (b - 1) (incHeadRev r4) hneInc tailOut) in c3.
  rewrite hinc4 in c3.
  rewrite hrep. exact (ptrans c1 (ptrans c2 c3)).
Qed.

Lemma dropTail_3_1 (p : N) (l : list N) : dropTail (3 * p) (dropTail p l) = dropTail (4 * p) l.
Proof.
  revert p. induction l as [| a as0 IH]; intro p; [reflexivity |].
  cbn [dropTail]. f_equal; [lia |].
  replace (4 * (3 * p)) with (3 * (4 * p)) by lia.
  exact (IH (4 * p)).
Qed.

Lemma roll_s1_chain_raw :
  forall (xs : list N) (r0 : N) (rs : list N) (cf : bool) (tailIn tailOut : list N),
    xs <> [] ->
    rs <> [] ->
    (match xs with [] => True | b :: rest => 1 <= b /\ RollTailGuard 1 rest end) ->
    2 * 4 ^ (N.of_nat (List.length xs - 1)) + 1 <= r0 ->
    guardMulRev (4 ^ (N.of_nat (List.length xs)) - 1) 1 rs = true ->
    (forall d a' Lrest',
      cfg_B (a' :: Lrest') (d :: tailIn) -[ tm ]->+
      cfg_D ((a' + d + (if cf then 1 else 0)) :: Lrest') tailOut) ->
    let r1 := r0 :: rs in
    let k := List.length xs in
    cfg_D [] (2 :: encZeroRev r1 (2 :: encZeroRev xs tailIn)) -[ tm ]->+
    cfg_D [] ((if cf then 4 else 2) :: encZeroRev
      ((List.hd 0 xs - 1) :: dropTail 1 (List.tl xs) ++
        ((r0 + 1 - 2 * 4 ^ (N.of_nat (k - 1))) :: subDeltaRev (4 ^ (N.of_nat k) - 1) rs)) tailOut).
Proof.
  induction xs as [| b xs' IH]; intros r0 rs cf tailIn tailOut hne hrs hrtg hr0 hgrs hstep r1 k; [contradiction |].
  destruct xs' as [| b' rest].
  - destruct hrtg as [hb _].
    cbn [List.length Nat.sub N.of_nat] in hr0, hgrs. rewrite N.pow_0_r in hr0.
    rewrite N.pow_1_r in hgrs. change (4 - 1) with 3 in hgrs.
    unfold k, r1. cbn [List.length Nat.sub List.hd List.tl dropTail app N.of_nat].
    rewrite N.pow_0_r, N.pow_1_r.
    change (4 - 1) with 3. replace (r0 + 1 - 2 * 1) with (r0 - 1) by lia.
    change (encZeroRev [b] tailIn) with (rep20 b tailIn).
    exact (roll_s1_one_raw b r0 rs cf tailIn tailOut hrs hb ltac:(lia) hgrs hstep).
  - set (tl := b' :: rest). fold tl in hr0, hgrs.
    destruct hrtg as [hb [hb'_ge4 hrt_rest4]].
    assert (htl_ne : tl <> []) by discriminate.
    assert (hpg_tl : 1 <= b' /\ RollTailGuard 1 rest)
      by (split; [lia | apply (rollTailGuard_mono (q := 4)); [lia | exact hrt_rest4]]).
    pose proof (pow4_pos (N.of_nat (List.length rest))) as hpos_rest.
    assert (hpow_tl : 4 ^ N.of_nat (List.length tl) = 4 * 4 ^ N.of_nat (List.length rest))
      by (unfold tl; simpl List.length; apply pow4_succ_nat).
    assert (hpow_all : 4 ^ N.of_nat (List.length (b :: tl)) = 4 * 4 ^ N.of_nat (List.length tl))
      by (simpl List.length; apply pow4_succ_nat).
    assert (hgrs_tl : guardMulRev (4 ^ N.of_nat (List.length tl) - 1) 1 rs = true).
    { apply (guardMulRev_mono (c2 := 4 ^ N.of_nat (List.length (b :: tl)) - 1));
        [rewrite hpow_all; lia | exact hgrs]. }
    assert (hr0_tl : 2 * 4 ^ N.of_nat (List.length tl - 1) + 1 <= r0).
    { assert (hlen1 : (List.length (b :: tl) - 1 = List.length tl)%nat) by (simpl; lia).
      assert (hlen2 : (List.length tl - 1 = List.length rest)%nat) by (unfold tl; simpl; lia).
      rewrite hlen1, hpow_tl in hr0. rewrite hlen2. lia. }
    pose proof (IH r0 rs false (0 :: rep20 b tailIn) (2 :: rep20 b tailIn) htl_ne hrs hpg_tl hr0_tl hgrs_tl) as hreach1.
    spec hreach1. { intros d a' L'. rewrite N.add_0_r. exact (step_B_zero_tail d a' L' _). }
    assert (hlen_tl_sub : (List.length tl - 1 = List.length rest)%nat) by (unfold tl; simpl; lia).
    cbv zeta in hreach1. fold tl in hreach1. rewrite hlen_tl_sub in hreach1. simpl List.hd in hreach1. simpl List.tl in hreach1.
    set (midHead := b' - 1).
    set (midRest := dropTail 1 rest ++ ((r0 + 1 - 2 * 4 ^ N.of_nat (List.length rest)) :: subDeltaRev (4 ^ N.of_nat (List.length tl) - 1) rs)).
    assert (hmidNe : midRest <> []) by (unfold midRest; intro he; apply app_eq_nil in he; destruct he; discriminate).
    assert (hsr_ne : subDeltaRev (4 ^ N.of_nat (List.length tl) - 1) rs <> []) by (apply subDeltaRev_ne_nil; exact hrs).
    assert (hmidRestG : guardMulRev 3 1 midRest = true).
    { assert (hpg_tail : PeelGuard (3 * 1) (dropTail 1 rest)).
      { assert (hdt : forall (l : list N) (p : N), PeelGuard (4 * p) l -> PeelGuard (3 * p) (dropTail p l)).
        { induction l as [| a0 as0 IHL]; intros p hp; [exact I |].
          destruct hp as [ha0 hrest0]. cbn [PeelGuard dropTail]. split; [lia |].
          replace (4 * (3 * p)) with (3 * (4 * p)) by lia.
          exact (IHL (4 * p) hrest0). }
        exact (hdt rest 1 (rollTailGuard_to_peelGuard hrt_rest4)). }
      assert (hlen_dt : List.length (dropTail 1 rest) = List.length rest) by (apply dropTail_len).
      assert (hgy_head : 2 * 3 * (1 * 4 ^ N.of_nat (List.length rest)) + 1 <= r0 + 1 - 2 * 4 ^ N.of_nat (List.length rest)).
      { assert (hlen1 : (List.length (b :: tl) - 1 = List.length tl)%nat) by (simpl; lia).
        rewrite hlen1, hpow_tl in hr0. lia. }
      assert (hgy_rs : guardMulRev 3 (4 * 4 ^ N.of_nat (List.length rest)) (subDeltaRev (4 ^ N.of_nat (List.length tl) - 1) rs) = true).
      { rewrite <- hpow_tl, guardMulRev_pow4_eq.
        assert (hle : 3 * 4 ^ N.of_nat (List.length tl) + (4 ^ N.of_nat (List.length tl) - 1) =
                      4 ^ N.of_nat (List.length (b :: tl)) - 1) by (rewrite hpow_all; lia).
        rewrite <- hle in hgrs.
        exact (guardMulRev_subDelta_iter _ _ rs hgrs). }
      apply (guardMulRev_append_peel 3 1 (dropTail 1 rest)); [discriminate | exact hpg_tail |].
      rewrite hlen_dt, (guardMulRev_cons_of_ne_nil _ _ _ _ hsr_ne), andb_true_iff, N.leb_le.
      split; [exact hgy_head | rewrite N.mul_1_l; exact hgy_rs]. }
    pose proof (roll_s1_one_raw b midHead midRest cf tailIn tailOut hmidNe hb ltac:(unfold midHead; lia) hmidRestG hstep) as hreach2.
    assert (h_enc_in : encZeroRev (b :: tl) tailIn = encZeroRev tl (0 :: rep20 b tailIn))
      by (exact (encZeroRev_cons_of_ne_nil b tl htl_ne tailIn)).
    assert (h_enc_mid : (midHead - 1) :: subDeltaRev 3 midRest =
        dropTail 1 tl ++ ((r0 + 1 - 2 * 4 ^ N.of_nat (k - 1)) :: subDeltaRev (4 ^ N.of_nat k - 1) rs)).
    { unfold midRest, tl, k.
      rewrite subDeltaRev_append_dropTail by discriminate.
      rewrite dropTail_len, (subDeltaRev_cons_of_ne_nil _ _ _ hsr_ne), subDeltaRev_add.
      pose proof (dropTail_3_1 1 rest) as hdd1. rewrite !N.mul_1_r in hdd1.
      cbn [dropTail app].
      assert (hlen_k1 : (List.length (b :: b' :: rest) - 1 = List.length tl)%nat) by (unfold tl; simpl; lia).
      rewrite hdd1, hlen_k1, hpow_tl.
      f_equal; [unfold midHead; lia |].
      f_equal. f_equal; [lia |].
      f_equal. fold tl. rewrite hpow_all, hpow_tl. lia. }
    unfold r1. rewrite h_enc_in.
    simpl List.hd. simpl List.tl.
    rewrite <- h_enc_mid.
    exact (ptrans hreach1 hreach2).
Qed.

Fixpoint encAfterS1 (l : list N) (tail : list N) : list N :=
  match l with
  | [] => tail
  | [b] => 0 :: 2 :: rep20 (b - 1) tail
  | b :: rest => encAfterS1 rest (0 :: rep20 b tail)
  end.

Lemma encAfterS1_step_220 :
  forall (xs tail : list N),
    xs <> [] ->
    (forall x, In x xs -> 1 <= x) ->
    forall d a0 L0,
      cfg_B (a0 :: L0) (d :: 2 :: encZeroRev xs tail) -[ tm ]->+
      cfg_D ((a0 + d) :: L0) (2 :: 0 :: encAfterS1 xs tail).
Proof.
  induction xs as [| b rest IH]; intros tail hne hge d a0 L0; [contradiction |].
  destruct rest as [| b' rest'].
  - assert (hb : 1 <= b) by (apply hge; left; reflexivity).
    assert (hrep : rep20 b tail = 2 :: 0 :: rep20 (b - 1) tail).
    { replace b with ((b - 1) + 1) at 1 by lia. rewrite rep20_succ. reflexivity. }
    simpl encZeroRev. simpl encAfterS1. rewrite hrep.
    pose proof (tail_220_step (rep20 (b - 1) tail) d a0 L0) as ht.
    rewrite N.add_0_r in ht. exact ht.
  - simpl encZeroRev. simpl encAfterS1.
    apply IH; [discriminate | intros x hx; apply hge; right; exact hx].
Qed.

Lemma roll_after_s1_raw :
  forall (xs : list N) (r0 : N) (rs : list N) (tailIn tailOut : list N),
    xs <> [] ->
    rs <> [] ->
    (match xs with [] => True | b :: rest => 1 <= b /\ RollTailGuard 1 rest end) ->
    2 * 4 ^ (N.of_nat (List.length xs - 1)) + 1 <= r0 ->
    guardMulRev (4 ^ (N.of_nat (List.length xs)) - 2) 1 rs = true ->
    (forall d a' Lrest',
      cfg_B (a' :: Lrest') (d :: tailIn) -[ tm ]->+
      cfg_D ((a' + d) :: Lrest') tailOut) ->
    let r1b := r0 :: rs in
    let k := List.length xs in
    cfg_D [] (2 :: encZeroRev r1b (encAfterS1 xs tailIn)) -[ tm ]->+
    cfg_D [] (2 :: encZeroRev
      ((List.hd 0 xs - 1) :: dropTail 1 (List.tl xs) ++
        ((r0 + 1 - 2 * 4 ^ (N.of_nat (k - 1))) :: subDeltaRev (4 ^ (N.of_nat k) - 2) rs)) tailOut).
Proof.
  induction xs as [| b xs' IH]; intros r0 rs tailIn tailOut hne hrs hrtg hr0 hgrs hstep r1b k; [contradiction |].
  destruct xs' as [| b' rest].
  - destruct hrtg as [hb _].
    cbn [List.length Nat.sub N.of_nat] in hr0, hgrs. rewrite N.pow_0_r in hr0.
    rewrite N.pow_1_r in hgrs. change (4 - 2) with 2 in hgrs.
    set (r2 := applyDeltaRev r1b).
    set (r3 := applyDeltaRev r2).
    assert (hne_s1 : subDeltaRev 1 rs <> []) by (apply subDeltaRev_ne_nil; exact hrs).
    assert (hr2_eq : r2 = (r0 - 1) :: subDeltaRev 1 rs) by (unfold r2, r1b; exact (applyDeltaRev_cons_of_ne_nil r0 rs hrs)).
    assert (hr3_eq : r3 = (r0 - 1 - 1) :: subDeltaRev 2 rs).
    { unfold r3. rewrite hr2_eq, (applyDeltaRev_cons_of_ne_nil _ _ hne_s1), subDeltaRev_add. reflexivity. }
    assert (hne3 : r3 <> []) by (rewrite hr3_eq; discriminate).
    assert (hinc3 : incHeadRev r3 = (r0 + 1 - 2 * 4 ^ 0) :: subDeltaRev 2 rs).
    { rewrite hr3_eq. cbn [incHeadRev]. rewrite N.pow_0_r. f_equal; lia. }
    assert (hg1 : guardCycleRev r1b = true).
    { unfold r1b. rewrite (guardCycleRev_cons_of_ne_nil r0 rs hrs), andb_true_iff, N.leb_le.
      split; [lia | exact (guardMulRev_mono (c1 := 1) (c2 := 2) ltac:(lia) hgrs)]. }
    assert (hg2 : guardCycleRev r2 = true).
    { rewrite hr2_eq, (guardCycleRev_cons_of_ne_nil _ _ hne_s1), andb_true_iff, N.leb_le.
      split; [lia | exact (guardMulRev_step 1 1 rs hgrs)]. }
    pose proof (cycleRev_sound r1b false (0 :: 2 :: rep20 (b - 1) tailIn)
      (2 :: 2 :: rep20 (b - 1) tailIn) hg1) as c2.
    spec c2. { intros d a0 L0. rewrite N.add_0_r. exact (step_B_zero_tail d a0 L0 _). }
    change (applyDeltaRev r1b) with r2 in c2.
    pose proof (cycleRev_sound r2 false (2 :: 2 :: rep20 (b - 1) tailIn)
      (2 :: 0 :: 0 :: rep20 (b - 1) tailOut) hg2) as c3.
    spec c3.
    { apply (tail_22_rep20 (b - 1) false tailIn tailOut).
      intros d a' L'. rewrite N.add_0_r. exact (hstep d a' L'). }
    change (applyDeltaRev r2) with r3 in c3.
    rewrite <- (encZeroRev_incHeadRev r3 hne3 (0 :: rep20 (b - 1) tailOut)) in c3.
    assert (hneInc : incHeadRev r3 <> []) by (apply incHeadRev_ne_nil; exact hne3).
    rewrite <- (encZeroRev_cons_of_ne_nil (b - 1) (incHeadRev r3) hneInc tailOut) in c3.
    rewrite hinc3 in c3.
    unfold k. cbn [List.length Nat.sub List.hd List.tl dropTail app N.of_nat].
    rewrite N.pow_1_r. change (4 - 2) with 2.
    cbn [encAfterS1]. exact (ptrans c2 c3).
  - set (tl := b' :: rest). fold tl in hr0, hgrs.
    destruct hrtg as [hb [hb'_ge4 hrt_rest4]].
    assert (htl_ne : tl <> []) by discriminate.
    assert (hpg_tl : 1 <= b' /\ RollTailGuard 1 rest)
      by (split; [lia | apply (rollTailGuard_mono (q := 4)); [lia | exact hrt_rest4]]).
    pose proof (pow4_pos (N.of_nat (List.length rest))) as hpos_rest.
    assert (hpow_tl : 4 ^ N.of_nat (List.length tl) = 4 * 4 ^ N.of_nat (List.length rest))
      by (unfold tl; simpl List.length; apply pow4_succ_nat).
    assert (hpow_all : 4 ^ N.of_nat (List.length (b :: tl)) = 4 * 4 ^ N.of_nat (List.length tl))
      by (simpl List.length; apply pow4_succ_nat).
    assert (hgrs_tl : guardMulRev (4 ^ N.of_nat (List.length tl) - 2) 1 rs = true).
    { apply (guardMulRev_mono (c2 := 4 ^ N.of_nat (List.length (b :: tl)) - 2));
        [rewrite hpow_all; lia | exact hgrs]. }
    assert (hr0_tl : 2 * 4 ^ N.of_nat (List.length tl - 1) + 1 <= r0).
    { assert (hlen1 : (List.length (b :: tl) - 1 = List.length tl)%nat) by (simpl; lia).
      assert (hlen2 : (List.length tl - 1 = List.length rest)%nat) by (unfold tl; simpl; lia).
      rewrite hlen1, hpow_tl in hr0. rewrite hlen2. lia. }
    pose proof (IH r0 rs (0 :: rep20 b tailIn) (2 :: rep20 b tailIn) htl_ne hrs hpg_tl hr0_tl hgrs_tl
      (fun d a' L' => step_B_zero_tail d a' L' (rep20 b tailIn))) as hreach1.
    assert (hlen_tl_sub : (List.length tl - 1 = List.length rest)%nat) by (unfold tl; simpl; lia).
    cbv zeta in hreach1. fold tl in hreach1. rewrite hlen_tl_sub in hreach1. simpl List.hd in hreach1. simpl List.tl in hreach1.
    set (midHead := b' - 1).
    set (midRest := dropTail 1 rest ++ ((r0 + 1 - 2 * 4 ^ N.of_nat (List.length rest)) :: subDeltaRev (4 ^ N.of_nat (List.length tl) - 2) rs)).
    assert (hmidNe : midRest <> []) by (unfold midRest; intro he; apply app_eq_nil in he; destruct he; discriminate).
    assert (hsr_ne : subDeltaRev (4 ^ N.of_nat (List.length tl) - 2) rs <> []) by (apply subDeltaRev_ne_nil; exact hrs).
    assert (hmidRestG : guardMulRev 3 1 midRest = true).
    { assert (hpg_tail : PeelGuard (3 * 1) (dropTail 1 rest)).
      { assert (hdt : forall (l : list N) (p : N), PeelGuard (4 * p) l -> PeelGuard (3 * p) (dropTail p l)).
        { induction l as [| a0 as0 IHL]; intros p hp; [exact I |].
          destruct hp as [ha0 hrest0]. cbn [PeelGuard dropTail]. split; [lia |].
          replace (4 * (3 * p)) with (3 * (4 * p)) by lia.
          exact (IHL (4 * p) hrest0). }
        exact (hdt rest 1 (rollTailGuard_to_peelGuard hrt_rest4)). }
      assert (hlen_dt : List.length (dropTail 1 rest) = List.length rest) by (apply dropTail_len).
      assert (hgy_head : 2 * 3 * (1 * 4 ^ N.of_nat (List.length rest)) + 1 <= r0 + 1 - 2 * 4 ^ N.of_nat (List.length rest)).
      { assert (hlen1 : (List.length (b :: tl) - 1 = List.length tl)%nat) by (simpl; lia).
        rewrite hlen1, hpow_tl in hr0. lia. }
      assert (hgy_rs : guardMulRev 3 (4 * 4 ^ N.of_nat (List.length rest)) (subDeltaRev (4 ^ N.of_nat (List.length tl) - 2) rs) = true).
      { rewrite <- hpow_tl, guardMulRev_pow4_eq.
        assert (hle : 3 * 4 ^ N.of_nat (List.length tl) + (4 ^ N.of_nat (List.length tl) - 2) =
                      4 ^ N.of_nat (List.length (b :: tl)) - 2) by (rewrite hpow_all, hpow_tl; lia).
        rewrite <- hle in hgrs.
        exact (guardMulRev_subDelta_iter _ _ rs hgrs). }
      apply (guardMulRev_append_peel 3 1 (dropTail 1 rest)); [discriminate | exact hpg_tail |].
      rewrite hlen_dt, (guardMulRev_cons_of_ne_nil _ _ _ _ hsr_ne), andb_true_iff, N.leb_le.
      split; [exact hgy_head | rewrite N.mul_1_l; exact hgy_rs]. }
    pose proof (roll_s1_one_raw b midHead midRest false tailIn tailOut hmidNe hb ltac:(unfold midHead; lia) hmidRestG) as hreach2.
    spec hreach2. { intros d a' L'. rewrite N.add_0_r. exact (hstep d a' L'). }
    assert (h_enc_mid : (midHead - 1) :: subDeltaRev 3 midRest =
        dropTail 1 tl ++ ((r0 + 1 - 2 * 4 ^ N.of_nat (k - 1)) :: subDeltaRev (4 ^ N.of_nat k - 2) rs)).
    { unfold midRest, tl, k.
      rewrite subDeltaRev_append_dropTail by discriminate.
      rewrite dropTail_len, (subDeltaRev_cons_of_ne_nil _ _ _ hsr_ne), subDeltaRev_add.
      pose proof (dropTail_3_1 1 rest) as hdd1. rewrite !N.mul_1_r in hdd1.
      cbn [dropTail app].
      assert (hlen_k1 : (List.length (b :: b' :: rest) - 1 = List.length tl)%nat) by (unfold tl; simpl; lia).
      rewrite hdd1, hlen_k1, hpow_tl.
      f_equal; [unfold midHead; lia |].
      f_equal. f_equal; [lia |].
      f_equal. fold tl. rewrite hpow_all, hpow_tl. lia. }
    unfold r1b. simpl encAfterS1.
    simpl List.hd. simpl List.tl.
    rewrite <- h_enc_mid.
    exact (ptrans hreach1 hreach2).
Qed.

(* -------------------------------------------------------------------------- *)
(* 1C.3. X3 Tail Encoding, Guards, and Shift Helpers                          *)
(* -------------------------------------------------------------------------- *)

Fixpoint encX3Tail (l : list N) (tail : list N) : list N :=
  match l with
  | [] => tail
  | [b1] => 0 :: 2 :: rep20 b1 tail
  | [b2; b1] => 0 :: 2 :: rep20 b1 (2 :: rep20 b2 tail)
  | a :: rest => encX3Tail rest (0 :: rep20 a tail)
  end.

Lemma rebuildX3TailAux_expand :
  forall (revB : list N) (tail : list VTok),
    expandV (rebuildX3TailAux revB tail) true = encX3Tail revB (expandV tail true).
Proof.
  induction revB as [| a [| b [| c rest]] IH]; intro tail.
  - reflexivity.
  - cbn [rebuildX3TailAux encX3Tail expandV]. rewrite expandV_optPushP20. reflexivity.
  - cbn [rebuildX3TailAux encX3Tail expandV]. rewrite expandV_optPushP20. cbn [expandV]. rewrite expandV_optPushP20. reflexivity.
  - change (rebuildX3TailAux (a :: b :: c :: rest) tail)
      with (rebuildX3TailAux (b :: c :: rest) (VZ0 :: optPushP20 a tail)).
    rewrite IH. cbn [expandV]. rewrite expandV_optPushP20. reflexivity.
Qed.

Lemma rebuildX3State_expand (xOut : N) (revBOut : list N) :
  expandV (rebuildX3State xOut revBOut) true =
  rep20 xOut (2 :: rep20 1 (2 :: rep20 1 (encX3Tail revBOut [0; 3]))).
Proof.
  unfold rebuildX3State. rewrite expandV_optPushP20.
  cbn [expandV]. rewrite rebuildX3TailAux_expand.
  replace (0 + 1) with 1 by lia. reflexivity.
Qed.

Lemma encX3Tail_five (b5 b4 b3 b2 b1 : N) (tail : list N) :
  encX3Tail [b5; b4; b3; b2; b1] tail =
  0 :: 2 :: rep20 b1 (2 :: rep20 b2 (0 :: rep20 b3 (0 :: rep20 b4 (0 :: rep20 b5 tail)))).
Proof. reflexivity. Qed.

Lemma encX3Tail_append_five (rt : list N) (b5 b4 b3 b2 b1 : N) (tail : list N) (hrt : rt <> []) :
  encX3Tail (rt ++ [b5; b4; b3; b2; b1]) tail =
  0 :: 2 :: rep20 b1 (2 :: rep20 b2 (0 :: rep20 b3 (0 :: rep20 b4 (0 :: rep20 b5
    (0 :: encZeroRev rt tail))))).
Proof.
  revert tail hrt. induction rt as [| a rest IH]; intros tail hrt; [contradiction |].
  destruct rest as [| a' rest'].
  - reflexivity.
  - assert (hne : a' :: rest' <> []) by discriminate.
    assert (hstep : encX3Tail ((a :: a' :: rest') ++ [b5; b4; b3; b2; b1]) tail =
                    encX3Tail ((a' :: rest') ++ [b5; b4; b3; b2; b1]) (0 :: rep20 a tail)).
    { destruct rest'; reflexivity. }
    rewrite hstep, IH; [| exact hne].
    rewrite (encZeroRev_cons_of_ne_nil a (a' :: rest') hne tail). reflexivity.
Qed.

Fixpoint X3RevGuard (q p : N) (l : list N) : Prop :=
  match l with
  | [] => True
  | a :: rest => 15 * q * p + 3 <= a /\ X3RevGuard q (4 * p) rest
  end.

Lemma x3RevGuard_mono {q1 q2 p : N} {xs : list N} (hle : q1 <= q2) (h : X3RevGuard q2 p xs) :
  X3RevGuard q1 p xs.
Proof.
  revert p h. induction xs as [| a rest IH]; intros p h; [exact I |].
  destruct h as [ha hr]. split; [nia | exact (IH (4 * p) hr)].
Qed.

Lemma subX3Rev_add (s1 s2 : N) (l : list N) :
  subX3Rev s1 (subX3Rev s2 l) = subX3Rev (s1 + s2) l.
Proof.
  revert s1 s2. induction l as [| b rl IH]; intros s1 s2; [reflexivity |].
  cbn [subX3Rev]. f_equal; [lia |].
  rewrite IH. f_equal. lia.
Qed.

Lemma subX3Rev_step (s : N) (xs : list N) :
  subX3Rev s (subX3Rev 15 xs) = subX3Rev (s + 15) xs.
Proof. exact (subX3Rev_add s 15 xs). Qed.

Lemma subX3Rev_zero (xs : list N) : subX3Rev 0 xs = xs.
Proof.
  induction xs as [| a rest IH]; [reflexivity |].
  cbn [subX3Rev]. f_equal; [lia | change (4 * 0) with 0; exact IH].
Qed.

Lemma subX3Rev_len (s : N) (xs : list N) : List.length (subX3Rev s xs) = List.length xs.
Proof.
  revert s. induction xs as [| a rest IH]; intro s; [reflexivity |].
  cbn [subX3Rev List.length]. f_equal. apply IH.
Qed.

Lemma x3RevGuard_sub1 (q p : N) (xs : list N) (h : X3RevGuard (q + 1) p xs) :
  X3RevGuard q p (subX3Rev (15 * p) xs).
Proof.
  revert p h. induction xs as [| a rest IH]; intros p h; [exact I |].
  destruct h as [ha hr]. cbn [X3RevGuard subX3Rev].
  replace (4 * (15 * p)) with (15 * (4 * p)) by lia.
  split; [nia | exact (IH (4 * p) hr)].
Qed.

Lemma shiftSub_rollTailGuard (s p : N) (l : list N) (h : TailSubOK (s + 1) p l) :
  RollTailGuard p (shiftSub s p l).
Proof.
  revert p h. induction l as [| a rest IH]; intros p h; [exact I |].
  destruct h as [ha hr]. cbn [RollTailGuard shiftSub]. split; [nia | exact (IH (4 * p) hr)].
Qed.

Lemma shiftTail_ge1 (rt : list N) (h s : N) (hh : h <= 15) (hs : s <= 30) (hok : TailOK rt) :
  forall x, In x (shiftTail h s rt) -> 1 <= x.
Proof.
  destruct rt as [| bm rest]; [contradiction |].
  destruct hok as [hbm hrest]. intros x hx.
  destruct hx as [hx | hx]; [subst; lia |].
  assert (haux : forall p l, TailSubOK s p l -> forall y, In y (shiftSub s p l) -> 1 <= y).
  { intros p l. revert p. induction l as [| a tl IH]; intros p htl y hy; [inversion hy |].
    destruct htl as [ha htl']. destruct hy as [hy | hy]; [subst; lia | exact (IH (4 * p) htl' y hy)]. }
  exact (haux 1 rest (tailSubOK_mono hs hrest) x hx).
Qed.

Lemma shiftTail_drop1_eq (h s : N) (rt : list N) (hh : h <= 15) (hs : s <= 29) (hok : TailOK rt) :
  (List.hd 0 (shiftTail h s rt) - 1) :: dropTail 1 (List.tl (shiftTail h s rt)) =
  shiftTail (h + 1) (s + 1) rt.
Proof.
  destruct rt as [| bm rest]; [contradiction |].
  cbn [shiftTail List.hd List.tl]. f_equal; [lia |].
  pose proof (dropTail_shiftSub 1 s 1 rest) as hdt. rewrite N.mul_1_r in hdt. exact hdt.
Qed.

(* ========================================================================== *)
(* Part 1D: Stage-3 (X3) Reflective Proof Engine & x3Drain_target_sound       *)
(* ========================================================================== *)


Local Ltac split3 := split; [| split].
Local Ltac split4 := split; [| split; [| split]].

(* -------------------------------------------------------------------------- *)
(* 1D.1. State-Only Reflective Symbolic Engine (opsM5 & opsM6)                *)
(* -------------------------------------------------------------------------- *)

Inductive SymBase : Type :=
  | SBZero | SBX | SBB1 | SBB2 | SBB3 | SBB4 | SBB5.

Inductive LinVal : Type :=
  | LVMk (base : SymBase) (cu c0 : Z)
  | LVDummy.

Definition lvAdd (lv : LinVal) (du d0 : Z) : LinVal :=
  match lv with
  | LVMk b cu c0 => LVMk b (cu + du)%Z (c0 + d0)%Z
  | LVDummy => LVDummy
  end.

Definition lvMinU (isM5 : bool) (b : SymBase) : Z :=
  if isM5 then 0%Z
  else match b with
       | SBZero => 0%Z | SBX => 552960%Z | SBB1 => 46080%Z | SBB2 => 11520%Z
       | SBB3 => 2880%Z | SBB4 => 720%Z | SBB5 => 180%Z
       end.

Definition lvMin0 (isM5 : bool) (b : SymBase) : Z :=
  if isM5 then
    match b with
    | SBZero => 0%Z | SBX => 46090%Z | SBB1 => 3843%Z | SBB2 => 963%Z
    | SBB3 => 243%Z | SBB4 => 63%Z | SBB5 => 18%Z
    end
  else
    match b with
    | SBZero => 0%Z | SBX => 184330%Z | SBB1 => 15363%Z | SBB2 => 3843%Z
    | SBB3 => 963%Z | SBB4 => 243%Z | SBB5 => 63%Z
    end.

Definition lvGe (isM5 : bool) (lv : LinVal) (du d0 : Z) : bool :=
  match lv with
  | LVMk b cu c0 =>
      if isM5 then Z.leb d0 (lvMin0 true b + c0)%Z
      else Z.leb du (lvMinU false b + cu)%Z && Z.leb d0 (lvMin0 false b + c0)%Z
  | LVDummy => false
  end.

Definition lvIsZero (lv : LinVal) : bool :=
  match lv with
  | LVMk SBZero 0%Z 0%Z => true
  | _ => false
  end.

Inductive SymTok : Type :=
  | STZ0
  | STD2
  | STP (lv : LinVal).

Inductive TailMode : Type :=
  | TMEmpty | TMZ0 | TMZ0D2 | TMS3D2.

Definition tmEqb (a b : TailMode) : bool :=
  match a, b with
  | TMEmpty, TMEmpty => true
  | TMZ0, TMZ0 => true
  | TMZ0D2, TMZ0D2 => true
  | TMS3D2, TMS3D2 => true
  | _, _ => false
  end.

Inductive SymOp : Type :=
  | SOEra
  | SORollPref (depth : nat)
  | SOSixCyc (md : nat) (qu q0 : N)
  | SORollTailZ0 (depth : nat)
  | SORollTailD2 (depth : nat)
  | SORollTailS1 (depth : nat)
  | SOSweepTail (depth : nat)
  | SORollTailS3 (depth : nat).

Record SymState : Type := mkSymState {
  ss_h4 : bool;
  ss_ts : list SymTok;
  ss_h : N;
  ss_s : N;
  ss_tm : TailMode
}.

Fixpoint symSubDelta (du d0 p : Z) (l : list LinVal) : list LinVal :=
  match l with
  | [] => []
  | [a] => [lvAdd a (2 * du * p)%Z (2 * d0 * p)%Z]
  | a :: rest => lvAdd a (-(2 * du * p))%Z (-(2 * d0 * p))%Z :: symSubDelta du d0 (4 * p)%Z rest
  end.

Fixpoint symGuardMul (isM5 : bool) (cu c0 p : Z) (l : list LinVal) : bool :=
  match l with
  | [] => false
  | [_] => true
  | a :: rest => lvGe isM5 a (2 * cu * p)%Z (2 * c0 * p + 1)%Z && symGuardMul isM5 cu c0 (4 * p)%Z rest
  end.

Definition symGuardCyc (isM5 : bool) (l : list LinVal) : bool :=
  match l with
  | [] => false
  | [_] => true
  | a :: rest => lvGe isM5 a 0%Z 1%Z && symGuardMul isM5 0%Z 1%Z 1%Z rest
  end.

Definition symApplyDelta (l : list LinVal) : list LinVal :=
  match l with
  | [] => []
  | [a] => [a]
  | a :: rest => lvAdd a 0%Z (-1)%Z :: symSubDelta 0%Z 1%Z 1%Z rest
  end.

Definition symIncHead (l : list LinVal) : list LinVal :=
  match l with
  | [] => []
  | a :: rest => lvAdd a 0%Z 1%Z :: rest
  end.

Definition symPushP (lv : LinVal) (ts : list SymTok) : option (list SymTok) :=
  match ts with
  | STP a :: rest =>
      match lv, a with
      | LVMk SBZero cu c0, LVMk ba cua c0a => Some (STP (LVMk ba (cua + cu)%Z (c0a + c0)%Z) :: rest)
      | LVMk bl cul c0l, LVMk SBZero cu c0 => Some (STP (LVMk bl (cul + cu)%Z (c0l + c0)%Z) :: rest)
      | _, _ => None
      end
  | _ => Some (STP lv :: ts)
  end.

Definition symOptPushP (isM5 : bool) (lv : LinVal) (ts : list SymTok) : option (list SymTok) :=
  if lvIsZero lv then Some ts
  else if lvGe isM5 lv 0%Z 1%Z then symPushP lv ts
  else None.

Definition symPush2 (ts : list SymTok) : option (list SymTok) :=
  match ts with
  | STZ0 :: rest => symPushP (LVMk SBZero 0%Z 1%Z) rest
  | _ => Some (STD2 :: ts)
  end.

Fixpoint symRebuildZero (isM5 : bool) (l : list LinVal) (tail : list SymTok) : option (list SymTok) :=
  match l with
  | [] => Some tail
  | [a] => symOptPushP isM5 a tail
  | a :: rest =>
      match symOptPushP isM5 a tail with
      | Some t' => symRebuildZero isM5 rest (STZ0 :: t')
      | None => None
      end
  end.

Fixpoint symStepTailAux (isM5 : bool) (ts : list SymTok) (mode isEmpty : bool) : option (bool * list SymTok) :=
  match ts, mode with
  | [], false => None
  | STZ0 :: rest, false =>
      match symPush2 rest with
      | Some Y => Some (false, Y)
      | None => None
      end
  | STP lv :: rest, false =>
      if negb (lvGe isM5 lv 0%Z 1%Z) then None
      else match symStepTailAux isM5 rest false isEmpty with
           | None => None
           | Some (cf, Y) =>
               match symPushP lv Y with
               | None => None
               | Some Y' => Some (cf, Y')
               end
           end
  | STD2 :: rest, false => symStepTailAux isM5 rest true isEmpty
  | [], true =>
      if negb isEmpty then None
      else Some (true, [STP (LVMk SBZero 0%Z 1%Z); STZ0])
  | STZ0 :: rest, true =>
      match symStepTailAux isM5 rest false isEmpty with
      | None => None
      | Some (cf, Y) =>
          match symPushP (LVMk SBZero 0%Z 1%Z) Y with
          | None => None
          | Some Y' => Some (cf, Y')
          end
      end
  | STD2 :: rest, true =>
      match symStepTailAux isM5 rest false isEmpty with
      | None => None
      | Some (cf, Y) =>
          match symPushP (LVMk SBZero 0%Z 1%Z) (STZ0 :: Y) with
          | None => None
          | Some Y' => Some (cf, Y')
          end
      end
  | STP lv :: rest, true =>
      if negb (lvGe isM5 lv 0%Z 1%Z) then None
      else
        let lv1 := lvAdd lv 0%Z (-1)%Z in
        let tailOpt := if lvIsZero lv1 then Some rest else symOptPushP isM5 lv1 rest in
        match tailOpt with
        | None => None
        | Some ta =>
            match symPush2 ta with
            | None => None
            | Some Y2 =>
                match symPushP (LVMk SBZero 0%Z 1%Z) (STZ0 :: Y2) with
                | None => None
                | Some Y' => Some (false, Y')
                end
            end
        end
  end.

Fixpoint symRoll (isM5 : bool) (revP : list (LinVal * Sep4)) (aEnd : LinVal) : option (list LinVal) :=
  match revP with
  | [] =>
      if lvIsZero aEnd || lvGe isM5 aEnd 0%Z 1%Z then Some [aEnd]
      else None
  | (aPrev, S3_sep) :: restP =>
      if negb (lvGe isM5 aEnd 0%Z 1%Z) then None
      else match symRoll isM5 restP aPrev with
           | Some r1 => Some (aEnd :: symIncHead r1)
           | None => None
           end
  | (aPrev, S2_sep) :: restP =>
      if negb (lvGe isM5 aEnd 0%Z 1%Z) then None
      else match symRoll isM5 restP aPrev with
           | None => None
           | Some r1 =>
               if negb (symGuardCyc isM5 r1) then None
               else Some (aEnd :: symIncHead (symApplyDelta r1))
           end
  | (aPrev, S1_sep) :: restP =>
      if negb (lvGe isM5 aEnd 0%Z 2%Z) then None
      else match symRoll isM5 restP aPrev with
           | None => None
           | Some r1 =>
               let r1b := symIncHead r1 in
               if negb (symGuardCyc isM5 r1b) then None
               else
                 let r2 := symApplyDelta r1b in
                 if negb (symGuardCyc isM5 r2) then None
                 else Some (lvAdd aEnd 0%Z (-1)%Z :: symIncHead (symApplyDelta r2))
           end
  | (aPrev, S0_sep) :: restP =>
      if negb (lvGe isM5 aEnd 0%Z 2%Z) then None
      else match symRoll isM5 restP aPrev with
           | None => None
           | Some r1 =>
               if negb (symGuardCyc isM5 r1) then None
               else
                 let r2b := symIncHead (symApplyDelta r1) in
                 if negb (symGuardCyc isM5 r2b) then None
                 else
                   let r3 := symApplyDelta r2b in
                   if negb (symGuardCyc isM5 r3) then None
                   else Some (lvAdd aEnd 0%Z (-1)%Z :: symIncHead (symApplyDelta r3))
           end
  end.

Definition popSymA (rest : list SymTok) : LinVal * list SymTok :=
  match rest with
  | STP a :: rest' => (a, rest')
  | _ => (LVMk SBZero 0%Z 0%Z, rest)
  end.

Fixpoint symTakeLoop (n : nat) (revP : list (LinVal * Sep4)) (aCur : LinVal) (cur : list SymTok)
    : option (list (LinVal * Sep4) * LinVal * list SymTok) :=
  match n with
  | O => Some (revP, aCur, cur)
  | S n' =>
      match cur with
      | STZ0 :: STD2 :: rest =>
          let '(a, rest') := popSymA rest in symTakeLoop n' ((aCur, S2_sep) :: revP) a rest'
      | STD2 :: STD2 :: rest =>
          let '(a, rest') := popSymA rest in symTakeLoop n' ((aCur, S3_sep) :: revP) a rest'
      | STZ0 :: rest =>
          let '(a, rest') := popSymA rest in symTakeLoop n' ((aCur, S0_sep) :: revP) a rest'
      | STD2 :: rest =>
          let '(a, rest') := popSymA rest in symTakeLoop n' ((aCur, S1_sep) :: revP) a rest'
      | _ => None
      end
  end.

Definition symTake (ts : list SymTok) (depth : nat)
    : option (list (LinVal * Sep4) * LinVal * list SymTok) :=
  match ts with
  | STP a :: rest => symTakeLoop depth [] a rest
  | _ => symTakeLoop depth [] (LVMk SBZero 0%Z 0%Z) ts
  end.

Fixpoint allZeroSep (l : list (LinVal * Sep4)) : bool :=
  match l with
  | [] => true
  | (_, S0_sep) :: rest => allZeroSep rest
  | (_, _) :: _ => false
  end.

Definition listIsEmpty {A : Type} (l : list A) : bool :=
  match l with [] => true | _ => false end.

Definition stepSym (isM5 : bool) (op : SymOp) (st : SymState) : option SymState :=
  let '(mkSymState h4 ts h s tmode) := st in
  match op with
  | SOEra =>
      match symStepTailAux isM5 ts false (tmEqb tmode TMEmpty) with
      | None => None
      | Some (cf, Y) =>
          let ts' := if h4 then STZ0 :: Y else Y in
          Some (mkSymState cf ts' h s tmode)
      end
  | SORollPref depth =>
      if h4 then None
      else match symTake ts depth with
           | None => None
           | Some (revP, aCur, cur) =>
               match symStepTailAux isM5 cur false (tmEqb tmode TMEmpty) with
               | None => None
               | Some (cfX, Y) =>
                   match symRoll isM5 revP aCur with
                   | None => None
                   | Some rOut =>
                       match symRebuildZero isM5 rOut Y with
                       | None => None
                       | Some ts' => Some (mkSymState cfX ts' h s tmode)
                       end
                   end
               end
           end
  | SOSixCyc md qu q0 =>
      if h4 || negb (1 <=? q0) then None
      else match symTake ts md with
           | Some (revP, aEnd, STD2 :: STP (LVMk SBZero 0%Z 1%Z) :: STD2 :: STP atgt :: rest) =>
               if negb (allZeroSep revP) then None
               else
                 let revA := aEnd :: List.map fst revP in
                 let quI : Z := Z.of_N qu in
                 let q0I : Z := Z.of_N q0 in
                 if negb (lvGe isM5 atgt quI (q0I + 1)%Z) then None
                 else
                   let gOk :=
                     match revA with
                     | [] => false
                     | [_] => true
                     | ak :: rRest =>
                         lvGe isM5 ak (3 * quI)%Z (3 * q0I + 1)%Z &&
                         symGuardMul isM5 (6 * quI)%Z (6 * q0I)%Z 1%Z rRest
                     end in
                   if negb gOk then None
                   else
                     let rOut :=
                       match revA with
                       | [] => []
                       | [a0] => [lvAdd a0 (3 * quI)%Z (3 * q0I)%Z]
                       | ak :: rRest =>
                           lvAdd ak (-(3 * quI))%Z (-(3 * q0I))%Z ::
                           symSubDelta (6 * quI)%Z (6 * q0I)%Z 1%Z rRest
                       end in
                     let tail := STD2 :: STP (LVMk SBZero 0%Z 1%Z) :: STD2 :: STP (lvAdd atgt (-quI)%Z (-q0I)%Z) :: rest in
                     match symRebuildZero isM5 rOut tail with
                     | None => None
                     | Some ts' => Some (mkSymState false ts' h s tmode)
                     end
           | _ => None
           end
  | SORollTailZ0 depth =>
      if h4 || isM5 || negb (tmEqb tmode TMZ0) || negb (h <? 15) || negb (s <? 30) then None
      else match symTake ts depth with
           | Some (revP, b5, [STZ0]) =>
               match symRoll false revP b5 with
               | Some (r10 :: r1s) =>
                   if listIsEmpty r1s || negb (lvGe false r10 6%Z 3%Z) || negb (symGuardMul false 12%Z 3%Z 1%Z r1s) then None
                   else
                     let rOut := lvAdd r10 (-6)%Z (-1)%Z :: symSubDelta 12%Z 3%Z 1%Z r1s in
                     match symRebuildZero false rOut [STZ0] with
                     | Some ts' => Some (mkSymState false ts' (h + 1) (s + 1) TMZ0D2)
                     | None => None
                     end
               | _ => None
               end
           | _ => None
           end
  | SORollTailD2 depth =>
      if h4 || isM5 || negb (tmEqb tmode TMZ0D2) || negb (h <=? 15) || negb (s <? 30) then None
      else match symTake ts depth with
           | Some (revP, b5, [STZ0]) =>
               match symRoll false revP b5 with
               | Some (r10 :: r1s) =>
                   if listIsEmpty r1s || negb (lvGe false r10 6%Z 3%Z) || negb (symGuardMul false 12%Z 3%Z 1%Z r1s) then None
                   else
                     let rOut := lvAdd r10 (-6)%Z (-1)%Z :: symSubDelta 12%Z 3%Z 1%Z r1s in
                     match symRebuildZero false rOut [STZ0] with
                     | Some ts' => Some (mkSymState true ts' h (s + 1) TMZ0)
                     | None => None
                     end
               | _ => None
               end
           | _ => None
           end
  | SORollTailS1 depth =>
      if h4 || isM5 || negb (tmEqb tmode TMZ0) || negb (h <? 15) || negb (s <? 30) then None
      else match symTake ts depth with
           | Some (revP, b5, [STD2]) =>
               match symRoll false revP b5 with
               | Some r1 =>
                   match symIncHead r1 with
                   | r10 :: r1s =>
                       if listIsEmpty r1s || negb (lvGe false r10 6%Z 3%Z) || negb (symGuardMul false 12%Z 2%Z 1%Z r1s) then None
                       else
                         let rOut := lvAdd r10 (-6)%Z (-1)%Z :: symSubDelta 12%Z 2%Z 1%Z r1s in
                         match symRebuildZero false rOut [STZ0] with
                         | Some ts' => Some (mkSymState false ts' (h + 1) (s + 1) TMZ0D2)
                         | None => None
                         end
                   | [] => None
                   end
               | None => None
               end
           | _ => None
           end
  | SOSweepTail depth =>
      if h4 || isM5 || negb (tmEqb tmode TMZ0D2) || negb (h <=? 15) || negb (s <? 30) || Nat.ltb depth 2 then None
      else match symTake ts (depth - 1)%nat with
           | Some (revP, b5, [STZ0]) =>
               if negb (allZeroSep revP) then None
               else
                 let revR := List.map fst revP in
                 if listIsEmpty revR || negb (lvGe false b5 6%Z 3%Z) || negb (symGuardMul false 12%Z 3%Z 1%Z revR) then None
                 else
                   let revL := b5 :: revR in
                   let revLm := symSubDelta 3%Z 0%Z 1%Z revL in
                   let rOut :=
                     match revLm with
                     | [] => []
                     | a :: rr => lvAdd a 0%Z (-2)%Z :: symSubDelta 0%Z 3%Z 1%Z rr
                     end in
                   match symRebuildZero false rOut [STD2; STD2] with
                   | Some ts' => Some (mkSymState false ts' h (s + 1) TMS3D2)
                   | None => None
                   end
           | _ => None
           end
  | SORollTailS3 depth =>
      if h4 || isM5 || negb (tmEqb tmode TMS3D2) || negb (h <=? 15) || negb (s <=? 30) then None
      else match symTake ts depth with
           | Some (revP, b5, [STD2; STD2]) =>
               match symRoll false revP b5 with
               | Some r1 =>
                   match symRebuildZero false (symIncHead r1) [STZ0] with
                   | Some ts' => Some (mkSymState true ts' h s TMZ0)
                   | None => None
                   end
               | None => None
               end
           | _ => None
           end
  end.

Fixpoint runSym (isM5 : bool) (ops : list SymOp) (st : SymState) : option SymState :=
  match ops with
  | [] => Some st
  | op :: rest =>
      match stepSym isM5 op st with
      | Some st' => runSym isM5 rest st'
      | None => None
      end
  end.

Definition initToks : list SymTok :=
  [STP (LVMk SBX 0%Z 0%Z); STD2; STP (LVMk SBZero 0%Z 1%Z); STD2; STP (LVMk SBZero 0%Z 1%Z);
   STZ0; STD2; STP (LVMk SBB1 0%Z 0%Z); STD2; STP (LVMk SBB2 0%Z 0%Z);
   STZ0; STP (LVMk SBB3 0%Z 0%Z); STZ0; STP (LVMk SBB4 0%Z 0%Z); STZ0; STP (LVMk SBB5 0%Z 0%Z); STZ0].

Definition initSymM5 : SymState := mkSymState false initToks 0 0 TMEmpty.
Definition initSymM6 : SymState := mkSymState false initToks 0 0 TMZ0.

Definition endSymM5 : SymState :=
  mkSymState false
    [STP (LVMk SBZero 0%Z 28709873%Z); STD2; STP (LVMk SBZero 0%Z 1%Z); STD2; STP (LVMk SBX 0%Z (-44272)%Z);
     STZ0; STD2; STP (LVMk SBB1 0%Z (-3840)%Z); STD2; STP (LVMk SBB2 0%Z (-960)%Z);
     STZ0; STP (LVMk SBB3 0%Z (-240)%Z); STZ0; STP (LVMk SBB4 0%Z (-60)%Z); STZ0; STP (LVMk SBB5 0%Z (-15)%Z); STZ0]
    0 0 TMEmpty.

Definition endSymM6 : SymState :=
  mkSymState false
    [STP (LVMk SBZero 303169536%Z 104502260%Z); STD2; STP (LVMk SBZero 0%Z 1%Z); STD2; STP (LVMk SBX (-552960)%Z (-182513)%Z);
     STZ0; STD2; STP (LVMk SBB1 (-46080)%Z (-15360)%Z); STD2; STP (LVMk SBB2 (-11520)%Z (-3840)%Z);
     STZ0; STP (LVMk SBB3 (-2880)%Z (-960)%Z); STZ0; STP (LVMk SBB4 (-720)%Z (-240)%Z); STZ0; STP (LVMk SBB5 (-180)%Z (-60)%Z); STZ0]
    15 30 TMZ0.

Definition opsM5 : list SymOp :=
  [SOEra; SOEra; SOEra; SOEra; SOEra; SORollPref 2%nat; SOEra; SOEra;
   SORollPref 5%nat; SORollPref 5%nat; SOEra; SORollPref 6%nat; SORollPref 6%nat; SOEra; SORollPref 7%nat; SORollPref 6%nat;
   SORollPref 6%nat; SORollPref 6%nat; SORollPref 5%nat; SORollPref 5%nat; SORollPref 5%nat; SORollPref 4%nat; SORollPref 4%nat; SORollPref 4%nat;
   SORollPref 3%nat; SORollPref 3%nat; SORollPref 3%nat; SORollPref 2%nat; SORollPref 2%nat; SORollPref 2%nat; SOEra; SOEra;
   SORollPref 6%nat; SOEra; SORollPref 7%nat; SORollPref 7%nat; SOEra; SORollPref 8%nat; SORollPref 7%nat; SORollPref 7%nat;
   SORollPref 7%nat; SORollPref 6%nat; SORollPref 6%nat; SORollPref 6%nat; SORollPref 5%nat; SORollPref 5%nat; SORollPref 5%nat; SORollPref 4%nat;
   SORollPref 4%nat; SORollPref 4%nat; SORollPref 3%nat; SORollPref 3%nat; SORollPref 3%nat; SORollPref 2%nat; SORollPref 2%nat; SORollPref 2%nat;
   SOEra; SOEra; SORollPref 7%nat; SOEra; SORollPref 8%nat; SORollPref 8%nat; SOEra; SORollPref 9%nat;
   SORollPref 8%nat; SORollPref 8%nat; SORollPref 8%nat; SORollPref 7%nat; SORollPref 7%nat; SORollPref 7%nat; SORollPref 6%nat; SORollPref 6%nat;
   SORollPref 6%nat; SORollPref 5%nat; SORollPref 5%nat; SORollPref 5%nat; SORollPref 4%nat; SORollPref 2%nat; SORollPref 2%nat; SORollPref 8%nat;
   SOEra; SORollPref 5%nat; SORollPref 5%nat; SORollPref 3%nat; SORollPref 1%nat; SORollPref 1%nat; SORollPref 8%nat; SORollPref 8%nat;
   SOEra; SORollPref 9%nat; SORollPref 9%nat; SOEra; SORollPref 7%nat; SORollPref 6%nat; SORollPref 6%nat; SORollPref 4%nat;
   SORollPref 4%nat; SORollPref 4%nat; SORollPref 3%nat; SORollPref 1%nat; SORollPref 1%nat; SORollPref 9%nat; SORollPref 9%nat; SOEra;
   SORollPref 10%nat; SORollPref 10%nat; SOEra; SORollPref 9%nat; SORollPref 7%nat; SORollPref 7%nat; SORollPref 6%nat; SORollPref 6%nat;
   SORollPref 5%nat; SORollPref 4%nat; SORollPref 4%nat; SORollPref 4%nat; SORollPref 3%nat; SORollPref 1%nat; SORollPref 1%nat; SORollPref 10%nat;
   SORollPref 10%nat; SOEra; SORollPref 11%nat; SORollPref 10%nat; SORollPref 10%nat; SORollPref 10%nat; SORollPref 9%nat; SORollPref 9%nat;
   SORollPref 8%nat; SORollPref 8%nat; SORollPref 8%nat; SORollPref 7%nat; SORollPref 6%nat; SORollPref 5%nat; SORollPref 5%nat; SORollPref 2%nat;
   SORollPref 2%nat; SORollPref 10%nat; SOEra; SORollPref 11%nat; SORollPref 9%nat; SORollPref 8%nat; SORollPref 7%nat; SORollPref 7%nat;
   SORollPref 7%nat; SORollPref 5%nat; SORollPref 5%nat; SORollPref 5%nat; SORollPref 4%nat; SORollPref 4%nat; SORollPref 3%nat; SORollPref 3%nat;
   SORollPref 3%nat; SORollPref 1%nat; SORollPref 1%nat; SORollPref 10%nat; SOEra; SORollPref 11%nat; SORollPref 11%nat; SOEra;
   SORollPref 8%nat; SORollPref 7%nat; SORollPref 6%nat; SORollPref 5%nat; SOSixCyc 5%nat 0 5447; SORollPref 4%nat; SORollPref 4%nat; SORollPref 4%nat;
   SORollPref 3%nat; SORollPref 3%nat; SORollPref 3%nat; SORollPref 2%nat; SORollPref 2%nat; SORollPref 2%nat; SOEra; SOEra;
   SORollPref 4%nat; SORollPref 4%nat; SORollPref 4%nat; SORollPref 4%nat; SORollPref 4%nat; SORollPref 4%nat; SOSixCyc 4%nat 0 3473; SORollPref 4%nat;
   SORollPref 3%nat; SORollPref 2%nat; SORollPref 1%nat; SOEra; SOSixCyc 0%nat 0 2697800; SOEra; SOEra; SOEra;
   SOEra; SOEra; SOEra; SOEra; SOEra; SOEra; SOEra; SOEra;
   SORollPref 2%nat; SORollPref 2%nat; SORollPref 2%nat; SORollPref 2%nat; SORollPref 2%nat; SOSixCyc 2%nat 0 22045; SORollPref 2%nat; SORollPref 1%nat;
   SOEra; SOSixCyc 0%nat 0 37657; SOEra; SOEra; SOEra; SOEra; SOEra; SORollPref 2%nat;
   SORollPref 1%nat; SOEra].

Definition opsM6 : list SymOp :=
  [SOEra; SOEra; SOEra; SOEra; SOEra; SORollPref 2%nat;
   SOEra; SOEra; SORollTailZ0 5%nat; SORollTailD2 5%nat; SOEra; SORollTailZ0 6%nat;
   SORollTailD2 6%nat; SOEra; SORollTailZ0 7%nat; SOSweepTail 8%nat; SORollPref 6%nat; SORollPref 6%nat;
   SORollPref 6%nat; SORollPref 5%nat; SORollPref 5%nat; SORollPref 5%nat; SORollPref 4%nat; SORollPref 4%nat;
   SORollPref 4%nat; SORollPref 3%nat; SORollPref 3%nat; SORollPref 3%nat; SORollPref 2%nat; SORollPref 2%nat;
   SORollPref 2%nat; SOEra; SOEra; SORollTailS3 6%nat; SOEra; SORollTailZ0 7%nat;
   SORollTailD2 7%nat; SOEra; SORollTailZ0 8%nat; SOSweepTail 9%nat; SORollPref 7%nat; SORollPref 7%nat;
   SORollPref 7%nat; SORollPref 6%nat; SORollPref 6%nat; SORollPref 6%nat; SORollPref 5%nat; SORollPref 5%nat;
   SORollPref 5%nat; SORollPref 4%nat; SORollPref 4%nat; SORollPref 4%nat; SORollPref 3%nat; SORollPref 3%nat;
   SORollPref 3%nat; SORollPref 2%nat; SORollPref 2%nat; SORollPref 2%nat; SOEra; SOEra;
   SORollTailS3 7%nat; SOEra; SORollTailZ0 8%nat; SORollTailD2 8%nat; SOEra; SORollTailZ0 9%nat;
   SOSweepTail 10%nat; SORollPref 8%nat; SORollPref 8%nat; SORollPref 8%nat; SORollPref 7%nat; SORollPref 7%nat;
   SORollPref 7%nat; SORollPref 6%nat; SORollPref 6%nat; SORollPref 6%nat; SORollPref 5%nat; SORollPref 5%nat;
   SORollPref 5%nat; SORollPref 4%nat; SORollPref 2%nat; SORollPref 2%nat; SORollTailS3 8%nat; SOEra;
   SORollPref 5%nat; SORollPref 5%nat; SORollPref 3%nat; SORollPref 1%nat; SORollPref 1%nat; SORollTailZ0 8%nat;
   SORollTailD2 8%nat; SOEra; SORollTailZ0 9%nat; SORollTailD2 9%nat; SOEra; SORollPref 7%nat;
   SORollPref 6%nat; SORollPref 6%nat; SORollPref 4%nat; SORollPref 4%nat; SORollPref 4%nat; SORollPref 3%nat;
   SORollPref 1%nat; SORollPref 1%nat; SORollTailZ0 9%nat; SORollTailD2 9%nat; SOEra; SORollTailZ0 10%nat;
   SORollTailD2 10%nat; SOEra; SORollPref 9%nat; SORollPref 7%nat; SORollPref 7%nat; SORollPref 6%nat;
   SORollPref 6%nat; SORollPref 5%nat; SORollPref 4%nat; SORollPref 4%nat; SORollPref 4%nat; SORollPref 3%nat;
   SORollPref 1%nat; SORollPref 1%nat; SORollTailZ0 10%nat; SORollTailD2 10%nat; SOEra; SORollTailZ0 11%nat;
   SOSweepTail 12%nat; SORollPref 10%nat; SORollPref 10%nat; SORollPref 10%nat; SORollPref 9%nat; SORollPref 9%nat;
   SORollPref 8%nat; SORollPref 8%nat; SORollPref 8%nat; SORollPref 7%nat; SORollPref 6%nat; SORollPref 5%nat;
   SORollPref 5%nat; SORollPref 2%nat; SORollPref 2%nat; SORollTailS3 10%nat; SOEra; SORollPref 11%nat;
   SORollPref 9%nat; SORollPref 8%nat; SORollPref 7%nat; SORollPref 7%nat; SORollPref 7%nat; SORollPref 5%nat;
   SORollPref 5%nat; SORollPref 5%nat; SORollPref 4%nat; SORollPref 4%nat; SORollPref 3%nat; SORollPref 3%nat;
   SORollPref 3%nat; SORollPref 1%nat; SORollPref 1%nat; SORollTailS1 10%nat; SORollTailD2 10%nat; SOEra;
   SORollTailZ0 11%nat; SORollTailD2 11%nat; SOEra; SORollPref 8%nat; SORollPref 7%nat; SORollPref 6%nat;
   SORollPref 5%nat; SOSixCyc 5%nat 0 8921; SORollPref 5%nat; SORollPref 4%nat; SORollPref 3%nat; SORollPref 1%nat;
   SORollPref 1%nat; SORollPref 4%nat; SORollPref 4%nat; SORollPref 4%nat; SORollPref 4%nat; SORollPref 4%nat;
   SOSixCyc 4%nat 262144 51638; SORollPref 4%nat; SORollPref 4%nat; SORollPref 4%nat; SORollPref 4%nat; SORollPref 4%nat;
   SORollPref 3%nat; SORollPref 3%nat; SORollPref 3%nat; SORollPref 2%nat; SORollPref 2%nat; SORollPref 2%nat;
   SORollPref 1%nat; SOEra; SOSixCyc 0%nat 31457280 11229140; SOEra; SOEra; SOEra;
   SOEra; SOEra; SOEra; SOEra; SOEra; SOEra;
   SOEra; SOEra; SORollPref 3%nat; SOEra; SOEra; SOSixCyc 2%nat 131072 68710;
   SORollPref 1%nat; SOEra; SOSixCyc 0%nat 393216 135961; SOEra; SOEra; SOEra;
   SOEra; SOEra; SOEra; SOEra; SOEra; SOEra;
   SOEra; SOEra; SORollPref 2%nat; SORollPref 1%nat; SOEra].

Lemma runSym_m5_ok : runSym true opsM5 initSymM5 = Some endSymM5.
Proof. vm_cast_no_check (eq_refl (Some endSymM5)). Qed.

Lemma runSym_m6_ok : runSym false opsM6 initSymM6 = Some endSymM6.
Proof. vm_cast_no_check (eq_refl (Some endSymM6)). Qed.

(* -------------------------------------------------------------------------- *)
(* 1D.2. Soundness of Reflective Symbolic Engine                              *)
(* -------------------------------------------------------------------------- *)

Record SymEnv : Type := mkSymEnv {
  se_isM5 : bool;
  se_x : N;
  se_b1 : N;
  se_b2 : N;
  se_b3 : N;
  se_b4 : N;
  se_b5 : N;
  se_u : N;
  se_k : nat;
  se_revTail : list N;
  se_hm5 : if se_isM5 then se_k = 0%nat /\ se_u = 0 /\ se_revTail = []
           else (1 <= se_k)%nat /\ List.length se_revTail = se_k /\
                4 ^ (N.of_nat (se_k - 1)) = 3 * se_u + 1 /\ TailOK se_revTail;
  se_hx : (if se_isM5 then 46090 else 552960 * se_u + 184330) <= se_x;
  se_hb1 : (if se_isM5 then 3843 else 46080 * se_u + 15363) <= se_b1;
  se_hb2 : (if se_isM5 then 963 else 11520 * se_u + 3843) <= se_b2;
  se_hb3 : (if se_isM5 then 243 else 2880 * se_u + 963) <= se_b3;
  se_hb4 : (if se_isM5 then 63 else 720 * se_u + 243) <= se_b4;
  se_hb5 : (if se_isM5 then 18 else 180 * se_u + 63) <= se_b5
}.

Definition evalBase (e : SymEnv) (b : SymBase) : N :=
  match b with
  | SBZero => 0 | SBX => se_x e | SBB1 => se_b1 e | SBB2 => se_b2 e
  | SBB3 => se_b3 e | SBB4 => se_b4 e | SBB5 => se_b5 e
  end.

Definition evalLinZ (e : SymEnv) (lv : LinVal) : Z :=
  match lv with
  | LVMk b cu c0 => (Z.of_N (evalBase e b) + cu * Z.of_N (se_u e) + c0)%Z
  | LVDummy => 0%Z
  end.

Definition evalLinN (e : SymEnv) (lv : LinVal) : N :=
  Z.to_N (evalLinZ e lv).

Lemma evalBase_ge (e : SymEnv) (b : SymBase) :
  (lvMinU (se_isM5 e) b * Z.of_N (se_u e) + lvMin0 (se_isM5 e) b <= Z.of_N (evalBase e b))%Z.
Proof.
  pose proof (se_hx e) as hx. pose proof (se_hb1 e) as hb1.
  pose proof (se_hb2 e) as hb2. pose proof (se_hb3 e) as hb3.
  pose proof (se_hb4 e) as hb4. pose proof (se_hb5 e) as hb5.
  destruct (se_isM5 e); destruct b; cbn [lvMinU lvMin0 evalBase]; lia.
Qed.

Lemma lvGe_sound (e : SymEnv) (lv : LinVal) (du d0 : Z)
    (h : lvGe (se_isM5 e) lv du d0 = true) :
  (du * Z.of_N (se_u e) + d0 <= evalLinZ e lv)%Z.
Proof.
  destruct lv as [b cu c0 |]; [| discriminate].
  pose proof (evalBase_ge e b) as hbase.
  pose proof (se_hm5 e) as hmu.
  destruct (se_isM5 e) eqn:Hm; cbn [lvGe evalLinZ] in h, hbase |- *.
  - apply Z.leb_le in h. destruct hmu as [_ [hu0 _]].
    rewrite hu0 in hbase |- *. cbn [Z.of_N] in *. lia.
  - apply andb_true_iff in h. destruct h as [h1 h2].
    apply Z.leb_le in h1. apply Z.leb_le in h2.
    nia.
Qed.

Lemma lvGe_zero_nonneg (e : SymEnv) (lv : LinVal) (req : N)
    (h : lvGe (se_isM5 e) lv 0%Z (Z.of_N req) = true) :
  req <= evalLinN e lv /\ Z.of_N (evalLinN e lv) = evalLinZ e lv.
Proof.
  pose proof (lvGe_sound e lv 0%Z (Z.of_N req) h) as hz.
  unfold evalLinN. split; lia.
Qed.

Lemma lvIsZero_sound (e : SymEnv) (lv : LinVal) (h : lvIsZero lv = true) :
  evalLinZ e lv = 0%Z /\ evalLinN e lv = 0.
Proof.
  destruct lv as [[| | | | | |] cu c0 |]; try discriminate.
  destruct cu; try discriminate. destruct c0; try discriminate.
  split; reflexivity.
Qed.

Lemma evalLinZ_lvAdd (e : SymEnv) (lv : LinVal) (du d0 : Z) (hnd : lv <> LVDummy) :
  evalLinZ e (lvAdd lv du d0) = (evalLinZ e lv + du * Z.of_N (se_u e) + d0)%Z.
Proof.
  destruct lv as [b cu c0 |]; [| contradiction].
  cbn [lvAdd evalLinZ]. lia.
Qed.

Definition ListOk (e : SymEnv) (l : list LinVal) : Prop :=
  forall a, In a l -> a <> LVDummy /\ (0 <= evalLinZ e a)%Z.

Definition evalListN (e : SymEnv) (l : list LinVal) : list N :=
  List.map (evalLinN e) l.

Lemma evalListN_len (e : SymEnv) (l : list LinVal) :
  List.length (evalListN e l) = List.length l.
Proof. unfold evalListN. apply List.length_map. Qed.

Lemma symGuardMul_sound (e : SymEnv) :
  forall (cu c0 p : N) (l : list LinVal),
    symGuardMul (se_isM5 e) (Z.of_N cu) (Z.of_N c0) (Z.of_N p) l = true ->
    ListOk e l ->
    guardMulRev (cu * se_u e + c0) p (evalListN e l) = true /\
    ListOk e (symSubDelta (Z.of_N cu) (Z.of_N c0) (Z.of_N p) l) /\
    evalListN e (symSubDelta (Z.of_N cu) (Z.of_N c0) (Z.of_N p) l) =
      subDeltaRev ((cu * se_u e + c0) * p) (evalListN e l).
Proof.
  intros cu c0 p l. revert p.
  induction l as [| a rest IH]; intros p h hok; [discriminate |].
  destruct rest as [| b rest'].
  - destruct (hok a ltac:(left; reflexivity)) as [hnd hnn0].
    assert (hnn : (0 <= evalLinZ e (lvAdd a (2 * Z.of_N cu * Z.of_N p) (2 * Z.of_N c0 * Z.of_N p)))%Z).
    { rewrite evalLinZ_lvAdd by exact hnd. nia. }
    assert (heq : evalLinN e (lvAdd a (2 * Z.of_N cu * Z.of_N p) (2 * Z.of_N c0 * Z.of_N p)) =
                  evalLinN e a + 2 * ((cu * se_u e + c0) * p)).
    { unfold evalLinN. rewrite evalLinZ_lvAdd by exact hnd. nia. }
    split3; [reflexivity | |].
    + intros x hx. destruct hx as [<- | []].
      split; [destruct a; [discriminate | contradiction] | exact hnn].
    + cbn [symSubDelta evalListN List.map subDeltaRev]. f_equal. exact heq.
  - cbn [symGuardMul] in h. apply andb_true_iff in h. destruct h as [h1 h2].
    destruct (hok a ltac:(left; reflexivity)) as [hnd hnn0].
    pose proof (lvGe_sound e a _ _ h1) as hge.
    assert (h4 : (4 * Z.of_N p = Z.of_N (4 * p))%Z) by lia.
    rewrite h4 in h2.
    assert (hok' : ListOk e (b :: rest')) by (intros x hx; apply hok; right; exact hx).
    destruct (IH (4 * p) h2 hok') as [ih1 [ih2 ih3]].
    assert (hgeN : 2 * (cu * se_u e + c0) * p + 1 <= evalLinN e a).
    { unfold evalLinN. nia. }
    assert (hnn : (0 <= evalLinZ e (lvAdd a (-(2 * Z.of_N cu * Z.of_N p)) (-(2 * Z.of_N c0 * Z.of_N p))))%Z).
    { rewrite evalLinZ_lvAdd by exact hnd. nia. }
    assert (hsubEq : evalLinN e (lvAdd a (-(2 * Z.of_N cu * Z.of_N p)) (-(2 * Z.of_N c0 * Z.of_N p))) =
                     evalLinN e a - 2 * ((cu * se_u e + c0) * p)).
    { unfold evalLinN. rewrite evalLinZ_lvAdd by exact hnd. nia. }
    split3.
    + cbn [evalListN List.map]. rewrite guardMulRev_cons_cons, andb_true_iff, N.leb_le.
      split; [exact hgeN | exact ih1].
    + intros x hx. cbn [symSubDelta] in hx. destruct hx as [<- | hx].
      * split; [destruct a; [discriminate | contradiction] | exact hnn].
      * rewrite h4 in hx. exact (ih2 x hx).
    + change (evalListN e (symSubDelta (Z.of_N cu) (Z.of_N c0) (Z.of_N p) (a :: b :: rest')))
        with (evalLinN e (lvAdd a (-(2 * Z.of_N cu * Z.of_N p)) (-(2 * Z.of_N c0 * Z.of_N p))) ::
              evalListN e (symSubDelta (Z.of_N cu) (Z.of_N c0) (4 * Z.of_N p) (b :: rest'))).
      change (evalListN e (a :: b :: rest')) with (evalLinN e a :: evalListN e (b :: rest')).
      rewrite subDeltaRev_cons_of_ne_nil by discriminate. rewrite hsubEq, h4, ih3.
      f_equal. f_equal. lia.
Qed.

Lemma symIncHead_sound (e : SymEnv) (l : list LinVal) (hne : l <> []) (hok : ListOk e l) :
  ListOk e (symIncHead l) /\ evalListN e (symIncHead l) = incHeadRev (evalListN e l).
Proof.
  destruct l as [| a rest]; [contradiction |].
  destruct (hok a ltac:(left; reflexivity)) as [hnd hnn0].
  assert (hnn : (0 <= evalLinZ e (lvAdd a 0 1))%Z) by (rewrite evalLinZ_lvAdd by exact hnd; lia).
  assert (heq : evalLinN e (lvAdd a 0 1) = evalLinN e a + 1).
  { unfold evalLinN. rewrite evalLinZ_lvAdd by exact hnd. lia. }
  split.
  - intros x hx. destruct hx as [<- | hx].
    + split; [destruct a; [discriminate | contradiction] | exact hnn].
    + apply hok; right; exact hx.
  - cbn [symIncHead evalListN List.map incHeadRev]. f_equal. exact heq.
Qed.

Lemma symGuardCyc_sound (e : SymEnv) (l : list LinVal)
    (h : symGuardCyc (se_isM5 e) l = true) (hok : ListOk e l) :
  l <> [] /\ guardCycleRev (evalListN e l) = true /\
  ListOk e (symApplyDelta l) /\
  evalListN e (symApplyDelta l) = applyDeltaRev (evalListN e l).
Proof.
  destruct l as [| a [| b r]]; [discriminate | |].
  - split4; [discriminate | reflexivity | exact hok | reflexivity].
  - cbn [symGuardCyc] in h. apply andb_true_iff in h. destruct h as [h1 h2].
    destruct (lvGe_zero_nonneg e a 1 h1) as [ha1 haZ].
    destruct (hok a ltac:(left; reflexivity)) as [hnd hnn0].
    assert (hokR : ListOk e (b :: r)) by (intros x hx; apply hok; right; exact hx).
    destruct (symGuardMul_sound e 0 1 1 (b :: r) h2 hokR) as [hgm1 [hgm2 hgm3]].
    rewrite N.mul_0_l, N.add_0_l in hgm1, hgm3. rewrite N.mul_1_r in hgm3.
    assert (hnn : (0 <= evalLinZ e (lvAdd a 0 (-1)))%Z) by (rewrite evalLinZ_lvAdd by exact hnd; lia).
    assert (hdec : evalLinN e (lvAdd a 0 (-1)) = evalLinN e a - 1).
    { unfold evalLinN. rewrite evalLinZ_lvAdd by exact hnd. lia. }
    split4; [discriminate | | |].
    + cbn [evalListN List.map guardCycleRev]. rewrite andb_true_iff, N.leb_le.
      split; [exact ha1 | exact hgm1].
    + intros x hx. destruct hx as [<- | hx].
      * split; [destruct a; [discriminate | contradiction] | exact hnn].
      * exact (hgm2 x hx).
    + cbn [symApplyDelta evalListN List.map applyDeltaRev]. f_equal; [exact hdec | exact hgm3].
Qed.

Fixpoint evalTape (e : SymEnv) (ts : list SymTok) (tail : list N) : list N :=
  match ts with
  | [] => tail
  | STZ0 :: rest => 0 :: evalTape e rest tail
  | STD2 :: rest => 2 :: evalTape e rest tail
  | STP lv :: rest => rep20 (evalLinN e lv) (evalTape e rest tail)
  end.

Definition ToksOk (e : SymEnv) (ts : list SymTok) : Prop :=
  forall lv, In (STP lv) ts -> lv <> LVDummy /\ (0 <= evalLinZ e lv)%Z.

Lemma symPushP_sound (e : SymEnv) (lv : LinVal) (ts out : list SymTok) (tail : list N)
    (hlv : lv <> LVDummy /\ (0 <= evalLinZ e lv)%Z) (hts : ToksOk e ts)
    (h : symPushP lv ts = Some out) :
  ToksOk e out /\ evalTape e out tail = rep20 (evalLinN e lv) (evalTape e ts tail).
Proof.
  destruct ts as [| tk rest].
  - inversion h; subst. split; [| reflexivity].
    intros w hw. destruct hw as [hw | []]. inversion hw; subst. exact hlv.
  - destruct tk as [| | a].
    + inversion h; subst. split; [| reflexivity].
      intros w hw. destruct hw as [hw | hw]; [inversion hw; subst; exact hlv | exact (hts w hw)].
    + inversion h; subst. split; [| reflexivity].
      intros w hw. destruct hw as [hw | hw]; [inversion hw; subst; exact hlv | exact (hts w hw)].
    + destruct (hts a ltac:(left; reflexivity)) as [haNd haNn].
      destruct lv as [bl cul c0l |]; [| destruct hlv; contradiction].
      destruct a as [ba cua c0a |]; [| contradiction].
      assert (hfin : forall b cu c0,
          out = STP (LVMk b cu c0) :: rest ->
          evalLinZ e (LVMk b cu c0) = (evalLinZ e (LVMk bl cul c0l) + evalLinZ e (LVMk ba cua c0a))%Z ->
          ToksOk e out /\ evalTape e out tail = rep20 (evalLinN e (LVMk bl cul c0l)) (evalTape e (STP (LVMk ba cua c0a) :: rest) tail)).
      { intros b cu c0 hout hcomb. subst out.
        assert (hnn : (0 <= evalLinZ e (LVMk b cu c0))%Z) by lia.
        assert (hadd : evalLinN e (LVMk b cu c0) = evalLinN e (LVMk bl cul c0l) + evalLinN e (LVMk ba cua c0a)).
        { unfold evalLinN. lia. }
        split.
        - intros w hw. destruct hw as [hw | hw].
          + inversion hw; subst. split; [discriminate | exact hnn].
          + apply hts; right; exact hw.
        - cbn [evalTape]. rewrite hadd, rep20_add. reflexivity. }
      destruct bl; destruct ba; cbn [symPushP] in h; try discriminate;
        inversion h; subst; (eapply hfin; [reflexivity | cbn [evalLinZ evalBase]; lia]).
Qed.

Lemma symOptPushP_sound (e : SymEnv) (lv : LinVal) (ts out : list SymTok) (tail : list N)
    (hlv : lv <> LVDummy /\ (0 <= evalLinZ e lv)%Z) (hts : ToksOk e ts)
    (h : symOptPushP (se_isM5 e) lv ts = Some out) :
  ToksOk e out /\ evalTape e out tail = rep20 (evalLinN e lv) (evalTape e ts tail).
Proof.
  unfold symOptPushP in h.
  destruct (lvIsZero lv) eqn:Hz.
  - inversion h; subst. destruct (lvIsZero_sound e lv Hz) as [_ h0].
    rewrite h0, rep20_0. split; [exact hts | reflexivity].
  - destruct (lvGe (se_isM5 e) lv 0 1) eqn:Hge; [| discriminate].
    exact (symPushP_sound e lv ts out tail hlv hts h).
Qed.

Lemma symPush2_sound (e : SymEnv) (ts out : list SymTok) (tail : list N)
    (hts : ToksOk e ts) (h : symPush2 ts = Some out) :
  ToksOk e out /\ evalTape e out tail = 2 :: evalTape e ts tail.
Proof.
  destruct ts as [| tk rest].
  - inversion h; subst. split; [intros w hw; destruct hw as [hw | []]; discriminate | reflexivity].
  - destruct tk as [| | a].
    + cbn [symPush2] in h.
      destruct (symPushP_sound e (LVMk SBZero 0 1) rest out tail
        ltac:(split; [discriminate | cbn [evalLinZ evalBase]; lia])
        (fun w hw => hts w (or_intror hw)) h) as [hok heq].
      split; [exact hok |]. rewrite heq.
      change (evalLinN e (LVMk SBZero 0 1)) with 1. rewrite rep20_1. reflexivity.
    + inversion h; subst. split; [intros w hw; destruct hw as [hw | hw]; [discriminate | exact (hts w hw)] | reflexivity].
    + inversion h; subst. split; [intros w hw; destruct hw as [hw | hw]; [discriminate | exact (hts w hw)] | reflexivity].
Qed.

Lemma symRebuildZero_sound (e : SymEnv) :
  forall (l : list LinVal) (tail out : list SymTok) (tailRaw : list N),
    ListOk e l -> ToksOk e tail ->
    symRebuildZero (se_isM5 e) l tail = Some out ->
    ToksOk e out /\ evalTape e out tailRaw = encZeroRev (evalListN e l) (evalTape e tail tailRaw).
Proof.
  induction l as [| a rest IH]; intros tail out tailRaw hok hts h.
  - inversion h; subst. split; [exact hts | reflexivity].
  - destruct rest as [| b rest'].
    + exact (symOptPushP_sound e a tail out tailRaw (hok a ltac:(left; reflexivity)) hts h).
    + cbn [symRebuildZero] in h.
      destruct (symOptPushP (se_isM5 e) a tail) as [t' |] eqn:Hp; [| discriminate].
      destruct (symOptPushP_sound e a tail t' tailRaw (hok a ltac:(left; reflexivity)) hts Hp) as [ht'ok ht'eq].
      assert (hok' : ListOk e (b :: rest')) by (intros x hx; apply hok; right; exact hx).
      assert (hzok : ToksOk e (STZ0 :: t')) by (intros w hw; destruct hw as [hw | hw]; [discriminate | exact (ht'ok w hw)]).
      destruct (IH (STZ0 :: t') out tailRaw hok' hzok h) as [houtOk houtEq].
      split; [exact houtOk |].
      rewrite houtEq. cbn [evalTape evalListN List.map encZeroRev]. rewrite ht'eq. reflexivity.
Qed.

Definition evalRevP (e : SymEnv) (revP : list (LinVal * Sep4)) : list (N * Sep4) :=
  List.map (fun '(a, sp) => (evalLinN e a, sp)) revP.

Definition RevPOk (e : SymEnv) (revP : list (LinVal * Sep4)) : Prop :=
  forall p, In p revP -> fst p <> LVDummy /\ (0 <= evalLinZ e (fst p))%Z.

Lemma popSymA_sound (e : SymEnv) (rest : list SymTok) (tailRaw : list N) (hrest : ToksOk e rest) :
  let '(a, rest') := popSymA rest in
  (a <> LVDummy /\ (0 <= evalLinZ e a)%Z) /\ ToksOk e rest' /\
  rep20 (evalLinN e a) (evalTape e rest' tailRaw) = evalTape e rest tailRaw.
Proof.
  destruct rest as [| [| | a] rest']; cbn [popSymA].
  - split3; [split; [discriminate | cbn [evalLinZ evalBase]; lia] | exact hrest |].
    change (evalLinN e (LVMk SBZero 0 0)) with 0. rewrite rep20_0. reflexivity.
  - split3; [split; [discriminate | cbn [evalLinZ evalBase]; lia] | exact hrest |].
    change (evalLinN e (LVMk SBZero 0 0)) with 0. rewrite rep20_0. reflexivity.
  - split3; [split; [discriminate | cbn [evalLinZ evalBase]; lia] | exact hrest |].
    change (evalLinN e (LVMk SBZero 0 0)) with 0. rewrite rep20_0. reflexivity.
  - split3; [exact (hrest a ltac:(left; reflexivity)) | intros w hw; apply hrest; right; exact hw | reflexivity].
Qed.

Lemma symTakeLoop_sound (e : SymEnv) :
  forall (n : nat) (revP : list (LinVal * Sep4)) (aCur : LinVal) (cur : list SymTok)
    (revOut : list (LinVal * Sep4)) (aEnd : LinVal) (rem : list SymTok) (tailRaw : list N),
    RevPOk e revP ->
    (aCur <> LVDummy /\ (0 <= evalLinZ e aCur)%Z) ->
    ToksOk e cur ->
    symTakeLoop n revP aCur cur = Some (revOut, aEnd, rem) ->
    RevPOk e revOut /\
    (aEnd <> LVDummy /\ (0 <= evalLinZ e aEnd)%Z) /\
    ToksOk e rem /\
    encSepRev (evalRevP e revOut) (evalLinN e aEnd) (evalTape e rem tailRaw) =
      encSepRev (evalRevP e revP) (evalLinN e aCur) (evalTape e cur tailRaw).
Proof.
  induction n as [| n IH]; intros revP aCur cur revOut aEnd rem tailRaw hrp ha hc h.
  - inversion h; subst. split4; assumption || reflexivity.
  - assert (hstepSep : forall (sp : Sep4) (rest : list SymTok),
      ToksOk e rest ->
      evalTape e cur tailRaw = sepDigits sp ++ evalTape e rest tailRaw ->
      (let '(a, rest') := popSymA rest in symTakeLoop n ((aCur, sp) :: revP) a rest') = Some (revOut, aEnd, rem) ->
      RevPOk e revOut /\
      (aEnd <> LVDummy /\ (0 <= evalLinZ e aEnd)%Z) /\
      ToksOk e rem /\
      encSepRev (evalRevP e revOut) (evalLinN e aEnd) (evalTape e rem tailRaw) =
        encSepRev (evalRevP e revP) (evalLinN e aCur) (evalTape e cur tailRaw)).
    { intros sp rest hrest hcurEq hloop.
      pose proof (popSymA_sound e rest tailRaw hrest) as hp.
      destruct (popSymA rest) as [a rest'] eqn:Hpop.
      destruct hp as [ha' [hrest' hrep]].
      assert (hrp' : RevPOk e ((aCur, sp) :: revP))
        by (intros p hp0; destruct hp0 as [<- | hp0]; [exact ha | exact (hrp p hp0)]).
      destruct (IH ((aCur, sp) :: revP) a rest' revOut aEnd rem tailRaw hrp' ha' hrest' hloop)
        as [r1 [r2 [r3 r4]]].
      split4; [exact r1 | exact r2 | exact r3 |].
      rewrite r4. cbn [evalRevP List.map encSepRev]. rewrite hrep, <- hcurEq. reflexivity. }
    destruct cur as [| tk1 rest1]; [discriminate |].
    destruct tk1 as [| | a0]; [| | discriminate].
    + destruct rest1 as [| tk2 rest2].
      * eapply (hstepSep S0_sep []); [intros w hw; inversion hw | reflexivity | exact h].
      * destruct tk2 as [| | a1].
        -- eapply (hstepSep S0_sep (STZ0 :: rest2)); [intros w hw; apply hc; right; exact hw | reflexivity | exact h].
        -- eapply (hstepSep S2_sep rest2); [intros w hw; apply hc; right; right; exact hw | reflexivity | exact h].
        -- eapply (hstepSep S0_sep (STP a1 :: rest2)); [intros w hw; apply hc; right; exact hw | reflexivity | exact h].
    + destruct rest1 as [| tk2 rest2].
      * eapply (hstepSep S1_sep []); [intros w hw; inversion hw | reflexivity | exact h].
      * destruct tk2 as [| | a1].
        -- eapply (hstepSep S1_sep (STZ0 :: rest2)); [intros w hw; apply hc; right; exact hw | reflexivity | exact h].
        -- eapply (hstepSep S3_sep rest2); [intros w hw; apply hc; right; right; exact hw | reflexivity | exact h].
        -- eapply (hstepSep S1_sep (STP a1 :: rest2)); [intros w hw; apply hc; right; exact hw | reflexivity | exact h].
Qed.

Lemma symTake_sound (e : SymEnv) (ts : list SymTok) (depth : nat)
    (revOut : list (LinVal * Sep4)) (aEnd : LinVal) (rem : list SymTok) (tailRaw : list N)
    (hts : ToksOk e ts) (h : symTake ts depth = Some (revOut, aEnd, rem)) :
  RevPOk e revOut /\
  (aEnd <> LVDummy /\ (0 <= evalLinZ e aEnd)%Z) /\
  ToksOk e rem /\
  encSepRev (evalRevP e revOut) (evalLinN e aEnd) (evalTape e rem tailRaw) = evalTape e ts tailRaw.
Proof.
  assert (h0 : LVMk SBZero 0 0 <> LVDummy /\ (0 <= evalLinZ e (LVMk SBZero 0 0))%Z)
    by (split; [discriminate | cbn [evalLinZ evalBase]; lia]).
  assert (hrp0 : RevPOk e []) by (intros p hp; inversion hp).
  destruct ts as [| [| | a] rest]; cbn [symTake] in h.
  - destruct (symTakeLoop_sound e depth [] (LVMk SBZero 0 0) [] revOut aEnd rem tailRaw hrp0 h0 hts h) as [r1 [r2 [r3 r4]]].
    split4; [exact r1 | exact r2 | exact r3 |]. rewrite r4. cbn [evalRevP List.map encSepRev]. change (evalLinN e (LVMk SBZero 0 0)) with 0. rewrite rep20_0. reflexivity.
  - destruct (symTakeLoop_sound e depth [] (LVMk SBZero 0 0) (STZ0 :: rest) revOut aEnd rem tailRaw hrp0 h0 hts h) as [r1 [r2 [r3 r4]]].
    split4; [exact r1 | exact r2 | exact r3 |]. rewrite r4. cbn [evalRevP List.map encSepRev]. change (evalLinN e (LVMk SBZero 0 0)) with 0. rewrite rep20_0. reflexivity.
  - destruct (symTakeLoop_sound e depth [] (LVMk SBZero 0 0) (STD2 :: rest) revOut aEnd rem tailRaw hrp0 h0 hts h) as [r1 [r2 [r3 r4]]].
    split4; [exact r1 | exact r2 | exact r3 |]. rewrite r4. cbn [evalRevP List.map encSepRev]. change (evalLinN e (LVMk SBZero 0 0)) with 0. rewrite rep20_0. reflexivity.
  - exact (symTakeLoop_sound e depth [] a rest revOut aEnd rem tailRaw hrp0
      (hts a ltac:(left; reflexivity)) (fun w hw => hts w (or_intror hw)) h).
Qed.

Lemma encSepRev_allZero (e : SymEnv) :
  forall (revP : list (LinVal * Sep4)) (aEnd : N) (tail : list N),
    allZeroSep revP = true ->
    encSepRev (evalRevP e revP) aEnd tail = encZeroRev (aEnd :: evalListN e (List.map fst revP)) tail.
Proof.
  induction revP as [| [a sp] rest IH]; intros aEnd tail h; [reflexivity |].
  destruct sp; try discriminate.
  cbn [evalRevP List.map encSepRev sepDigits app evalListN].
  rewrite encZeroRev_cons_of_ne_nil by discriminate.
  exact (IH (evalLinN e a) (0 :: rep20 aEnd tail) h).
Qed.

Lemma symStepTailAux_sound (e : SymEnv) :
  forall (ts : list SymTok) (mode isEmpty : bool) (tailRaw : list N)
    (cf : bool) (Y : list SymTok),
    ToksOk e ts ->
    (isEmpty = true -> tailRaw = [3]) ->
    symStepTailAux (se_isM5 e) ts mode isEmpty = Some (cf, Y) ->
    ToksOk e Y /\
    (forall d' a Lrest,
      cfg_B (a :: Lrest) (d' :: (if mode then 2 :: evalTape e ts tailRaw else evalTape e ts tailRaw)) -[ tm ]->+
      cfg_D ((a + d' + (if cf then 1 else 0)) :: Lrest) (evalTape e Y tailRaw)).
Proof.
  induction ts as [| tk rest IH]; intros mode isEmpty tailRaw cf Y hts htail h.
  - destruct mode; [| discriminate].
    destruct isEmpty; [| discriminate].
    inversion h; subst; clear h.
    specialize (htail eq_refl). subst tailRaw.
    split.
    + intros w hw. destruct hw as [hw | [hw | []]]; [| discriminate].
      inversion hw; subst. split; [discriminate | cbn [evalLinZ evalBase]; lia].
    + intros d' a Lrest. cbn [evalTape].
      change (evalLinN e (LVMk SBZero 0 1)) with 1. rewrite rep20_1.
      exact (step_B_two_three d' a Lrest).
  - destruct mode.
    + destruct tk as [| | lv].
      * (* true, STZ0 *)
        cbn [symStepTailAux] in h.
        destruct (symStepTailAux (se_isM5 e) rest false isEmpty) as [[cf' Y'] |] eqn:Hsub; [| discriminate].
        destruct (symPushP (LVMk SBZero 0 1) Y') as [Y'' |] eqn:Hp; [| discriminate].
        inversion h; subst; clear h.
        destruct (IH false isEmpty tailRaw cf Y' (fun w hw => hts w (or_intror hw)) htail Hsub) as [hY'ok hreach].
        destruct (symPushP_sound e (LVMk SBZero 0 1) Y' Y tailRaw
          ltac:(split; [discriminate | cbn [evalLinZ evalBase]; lia]) hY'ok Hp) as [hYok hYeq].
        split; [exact hYok |].
        intros d' a Lrest. rewrite hYeq. change (evalLinN e (LVMk SBZero 0 1)) with 1.
        cbn [evalTape].
        destruct cf.
        -- pose proof (walk_rep20_true 0 d' a Lrest (evalTape e rest tailRaw) (evalTape e Y' tailRaw)) as hw.
           spec hw. { intros a0 L0. specialize (hreach 0 a0 L0). rewrite N.add_0_r in hreach. exact hreach. }
           rewrite rep20_1 in hw |- *. exact hw.
        -- rewrite N.add_0_r.
           pose proof (walk_rep20_false 0 d' a Lrest (evalTape e rest tailRaw) (evalTape e Y' tailRaw)) as hw.
           spec hw. { intros a0 L0. specialize (hreach 0 a0 L0). rewrite !N.add_0_r in hreach. exact hreach. }
           rewrite rep20_1 in hw |- *. exact hw.
      * (* true, STD2 *)
        cbn [symStepTailAux] in h.
        destruct (symStepTailAux (se_isM5 e) rest false isEmpty) as [[cf' Y'] |] eqn:Hsub; [| discriminate].
        destruct (symPushP (LVMk SBZero 0 1) (STZ0 :: Y')) as [Y'' |] eqn:Hp; [| discriminate].
        inversion h; subst; clear h.
        destruct (IH false isEmpty tailRaw cf Y' (fun w hw => hts w (or_intror hw)) htail Hsub) as [hY'ok hreach].
        assert (hzok : ToksOk e (STZ0 :: Y')) by (intros w hw; destruct hw as [hw | hw]; [discriminate | exact (hY'ok w hw)]).
        destruct (symPushP_sound e (LVMk SBZero 0 1) (STZ0 :: Y') Y tailRaw
          ltac:(split; [discriminate | cbn [evalLinZ evalBase]; lia]) hzok Hp) as [hYok hYeq].
        split; [exact hYok |].
        intros d' a Lrest. rewrite hYeq. change (evalLinN e (LVMk SBZero 0 1)) with 1. rewrite rep20_1.
        cbn [evalTape].
        pose proof (step_B_two_cons d' a Lrest (2 :: evalTape e rest tailRaw)) as s1.
        pose proof (hreach 2 4 ((a + d') :: Lrest)) as s2.
        destruct cf.
        -- change (4 + 2 + 1) with 7 in s2.
           exact (ptrans s1 (ptrans s2 (peel_D_7_cons (a + d') Lrest (evalTape e Y' tailRaw)))).
        -- change (4 + 2 + 0) with 6 in s2. rewrite N.add_0_r.
           exact (ptrans s1 (ptrans s2 (peel_D_6 ((a + d') :: Lrest) (evalTape e Y' tailRaw)))).
      * (* true, STP lv *)
        cbn [symStepTailAux] in h.
        destruct (lvGe (se_isM5 e) lv 0 1) eqn:Hge; [| discriminate].
        cbn [negb] in h.
        destruct (lvGe_zero_nonneg e lv 1 Hge) as [hlv1 hlvZ].
        destruct (hts lv ltac:(left; reflexivity)) as [hnd hnn].
        set (lv1 := lvAdd lv 0 (-1)) in *.
        assert (hlv1Ok : lv1 <> LVDummy /\ (0 <= evalLinZ e lv1)%Z).
        { split; [destruct lv; [discriminate | contradiction] | unfold lv1; rewrite evalLinZ_lvAdd by exact hnd; lia]. }
        assert (hlv1N : evalLinN e lv1 = evalLinN e lv - 1).
        { unfold evalLinN, lv1. rewrite evalLinZ_lvAdd by exact hnd. lia. }
        assert (hrestOk : ToksOk e rest) by (intros w hw; apply hts; right; exact hw).
        destruct (if lvIsZero lv1 then Some rest else symOptPushP (se_isM5 e) lv1 rest) as [ta |] eqn:Hta; [| discriminate].
        assert (htaSound : ToksOk e ta /\ evalTape e ta tailRaw = rep20 (evalLinN e lv - 1) (evalTape e rest tailRaw)).
        { destruct (lvIsZero lv1) eqn:Hz.
          - inversion Hta; subst. destruct (lvIsZero_sound e lv1 Hz) as [_ h0].
            rewrite <- hlv1N, h0, rep20_0. split; [exact hrestOk | reflexivity].
          - destruct (symOptPushP_sound e lv1 rest ta tailRaw hlv1Ok hrestOk Hta) as [ha hb].
            rewrite hlv1N in hb. split; assumption. }
        destruct htaSound as [htaOk htaTape].
        destruct (symPush2 ta) as [Y2 |] eqn:Hp2; [| discriminate].
        destruct (symPushP (LVMk SBZero 0 1) (STZ0 :: Y2)) as [Y' |] eqn:HpP; [| discriminate].
        inversion h; subst; clear h.
        destruct (symPush2_sound e ta Y2 tailRaw htaOk Hp2) as [hY2ok hY2eq].
        destruct (symPushP_sound e (LVMk SBZero 0 1) (STZ0 :: Y2) Y tailRaw
          ltac:(split; [discriminate | cbn [evalLinZ evalBase]; lia])
          (fun w hw => match hw with or_introl hc => ltac:(discriminate) | or_intror hr => hY2ok w hr end) HpP)
          as [hYok hYeq].
        split; [exact hYok |].
        intros d' a Lrest. rewrite hYeq. change (evalLinN e (LVMk SBZero 0 1)) with 1. rewrite rep20_1.
        cbn [evalTape]. rewrite hY2eq, htaTape.
        assert (hrep : rep20 (evalLinN e lv) (evalTape e rest tailRaw) = 2 :: 0 :: rep20 (evalLinN e lv - 1) (evalTape e rest tailRaw)).
        { replace (evalLinN e lv) with ((evalLinN e lv - 1) + 1) at 1 by lia. rewrite rep20_succ. reflexivity. }
        rewrite hrep. exact (tail_220_step (rep20 (evalLinN e lv - 1) (evalTape e rest tailRaw)) d' a Lrest).
    + destruct tk as [| | lv].
      * (* false, STZ0 *)
        cbn [symStepTailAux] in h.
        destruct (symPush2 rest) as [Y' |] eqn:Hp; [| discriminate].
        inversion h; subst; clear h.
        destruct (symPush2_sound e rest Y tailRaw (fun w hw => hts w (or_intror hw)) Hp) as [hYok hYeq].
        split; [exact hYok |].
        intros d' a Lrest. rewrite N.add_0_r, hYeq.
        exact (step_B_zero_tail d' a Lrest (evalTape e rest tailRaw)).
      * (* false, STD2 *)
        exact (IH true isEmpty tailRaw cf Y (fun w hw => hts w (or_intror hw)) htail h).
      * (* false, STP lv *)
        cbn [symStepTailAux] in h.
        destruct (lvGe (se_isM5 e) lv 0 1) eqn:Hge; [| discriminate].
        cbn [negb] in h.
        destruct (symStepTailAux (se_isM5 e) rest false isEmpty) as [[cf' Y'] |] eqn:Hsub; [| discriminate].
        destruct (symPushP lv Y') as [Y'' |] eqn:Hp; [| discriminate].
        inversion h; subst; clear h.
        destruct (IH false isEmpty tailRaw cf Y' (fun w hw => hts w (or_intror hw)) htail Hsub) as [hY'ok hreach].
        destruct (lvGe_zero_nonneg e lv 1 Hge) as [hlv1 _].
        destruct (symPushP_sound e lv Y' Y tailRaw (hts lv ltac:(left; reflexivity)) hY'ok Hp) as [hYok hYeq].
        split; [exact hYok |].
        intros d' a Lrest. rewrite hYeq. cbn [evalTape].
        set (k := evalLinN e lv - 1).
        replace (evalLinN e lv) with (k + 1) by lia.
        destruct cf.
        -- pose proof (walk_rep20_true k d' a Lrest (evalTape e rest tailRaw) (evalTape e Y' tailRaw)) as hw.
           spec hw. { intros a0 L0. specialize (hreach 0 a0 L0). rewrite N.add_0_r in hreach. exact hreach. }
           exact hw.
        -- rewrite N.add_0_r.
           pose proof (walk_rep20_false k d' a Lrest (evalTape e rest tailRaw) (evalTape e Y' tailRaw)) as hw.
           spec hw. { intros a0 L0. specialize (hreach 0 a0 L0). rewrite !N.add_0_r in hreach. exact hreach. }
           exact hw.
Qed.

Lemma symRoll_sound (e : SymEnv) :
  forall (revP : list (LinVal * Sep4)) (aEnd : LinVal) (cfX : bool)
    (tailIn tailOut : list N) (rOut : list LinVal),
    RevPOk e revP ->
    (aEnd <> LVDummy /\ (0 <= evalLinZ e aEnd)%Z) ->
    (forall d a' Lrest',
      cfg_B (a' :: Lrest') (d :: tailIn) -[ tm ]->+
      cfg_D ((a' + d + (if cfX then 1 else 0)) :: Lrest') tailOut) ->
    symRoll (se_isM5 e) revP aEnd = Some rOut ->
    rOut <> [] /\ ListOk e rOut /\
    cfg_D [] (2 :: encSepRev (evalRevP e revP) (evalLinN e aEnd) tailIn) -[ tm ]->+
    cfg_D [] ((if cfX then 4 else 2) :: encZeroRev (evalListN e rOut) tailOut).
Proof.
  induction revP as [| [aPrev sp] restP IH]; intros aEnd cfX tailIn tailOut rOut hrp ha hstep h.
  - cbn [symRoll] in h.
    destruct (lvIsZero aEnd || lvGe (se_isM5 e) aEnd 0 1); [| discriminate].
    inversion h; subst; clear h.
    split3; [discriminate | |].
    + intros x hx. destruct hx as [<- | []]. exact ha.
    + exact (cycleRev_sound [evalLinN e aEnd] cfX tailIn tailOut eq_refl hstep).
  - pose proof (hrp (aPrev, sp) ltac:(left; reflexivity)) as hap. simpl fst in hap.
    assert (hrp' : RevPOk e restP) by (intros p hp; apply hrp; right; exact hp).
    destruct sp.
    + (* S0_sep *)
      cbn [symRoll] in h.
      destruct (lvGe (se_isM5 e) aEnd 0 2) eqn:Hge; [| discriminate].
      cbn [negb] in h.
      destruct (symRoll (se_isM5 e) restP aPrev) as [r1 |] eqn:Hsub; [| discriminate].
      destruct (symGuardCyc (se_isM5 e) r1) eqn:Hg1; [| discriminate].
      cbn [negb] in h.
      set (r2b := symIncHead (symApplyDelta r1)) in *.
      destruct (symGuardCyc (se_isM5 e) r2b) eqn:Hg2; [| discriminate].
      cbn [negb] in h.
      set (r3 := symApplyDelta r2b) in *.
      destruct (symGuardCyc (se_isM5 e) r3) eqn:Hg3; [| discriminate].
      cbn [negb] in h. inversion h; subst; clear h.
      destruct (lvGe_zero_nonneg e aEnd 2 Hge) as [ha2 ha2Z].
      destruct (IH aPrev false (0 :: rep20 (evalLinN e aEnd) tailIn) (2 :: rep20 (evalLinN e aEnd) tailIn) r1 hrp' hap
        (fun d a' L' => eq_rect_r (fun n => cfg_B (a' :: L') (d :: 0 :: rep20 (evalLinN e aEnd) tailIn) -[ tm ]->+
          cfg_D (n :: L') (2 :: rep20 (evalLinN e aEnd) tailIn))
          (step_B_zero_tail d a' L' (rep20 (evalLinN e aEnd) tailIn)) (N.add_0_r (a' + d))) Hsub)
        as [hr1ne [hr1ok hreach1]].
      destruct (symGuardCyc_sound e r1 Hg1 hr1ok) as [_ [hgc1 [hr2ok hr2eq]]].
      assert (hne2 : symApplyDelta r1 <> []).
      { intro he. pose proof (evalListN_len e (symApplyDelta r1)) as hl.
        rewrite hr2eq, length_applyDeltaRev, evalListN_len, he in hl.
        destruct r1; [contradiction | discriminate]. }
      destruct (symIncHead_sound e (symApplyDelta r1) hne2 hr2ok) as [hr2bok hr2beq].
      fold r2b in hr2bok, hr2beq.
      destruct (symGuardCyc_sound e r2b Hg2 hr2bok) as [hr2bne [hgc2 [hr3ok hr3eq]]].
      fold r3 in hr3ok, hr3eq.
      destruct (symGuardCyc_sound e r3 Hg3 hr3ok) as [hr3ne [hgc3 [hr4ok hr4eq]]].
      assert (hne4 : symApplyDelta r3 <> []).
      { intro he. pose proof (evalListN_len e (symApplyDelta r3)) as hl.
        rewrite hr4eq, length_applyDeltaRev, evalListN_len, he in hl.
        destruct r3; [contradiction | discriminate]. }
      destruct (symIncHead_sound e (symApplyDelta r3) hne4 hr4ok) as [hr4iok hr4ieq].
      set (a' := evalLinN e aEnd - 1).
      assert (hrep : rep20 (evalLinN e aEnd) tailIn = 2 :: 0 :: rep20 a' tailIn).
      { replace (evalLinN e aEnd) with (a' + 1) at 1 by lia. rewrite rep20_succ. reflexivity. }
      pose proof (cycleRev_sound (evalListN e r1) false (2 :: 2 :: 0 :: rep20 a' tailIn)
        (2 :: 0 :: 0 :: 2 :: rep20 a' tailIn) hgc1 (tail_220_step (rep20 a' tailIn))) as k2.
      assert (hne_ad1 : applyDeltaRev (evalListN e r1) <> []).
      { rewrite <- hr2eq. intro he. destruct (symApplyDelta r1); [contradiction | discriminate]. }
      rewrite <- (encZeroRev_incHeadRev _ hne_ad1), <- hr2eq, <- hr2beq in k2.
      pose proof (cycleRev_sound (evalListN e r2b) false (0 :: 2 :: rep20 a' tailIn)
        (2 :: 2 :: rep20 a' tailIn) hgc2) as k3.
      spec k3. { intros d a0 L0. rewrite N.add_0_r. exact (step_B_zero_tail d a0 L0 _). }
      rewrite <- hr3eq in k3.
      pose proof (cycleRev_sound (evalListN e r3) cfX (2 :: 2 :: rep20 a' tailIn)
        (2 :: 0 :: 0 :: rep20 a' tailOut) hgc3 (tail_22_rep20 a' cfX tailIn tailOut hstep)) as k4.
      assert (hne_ad3 : applyDeltaRev (evalListN e r3) <> []).
      { rewrite <- hr4eq. intro he. destruct (symApplyDelta r3); [contradiction | discriminate]. }
      rewrite <- (encZeroRev_incHeadRev _ hne_ad3) in k4.
      assert (hne_o' : incHeadRev (applyDeltaRev (evalListN e r3)) <> []) by (apply incHeadRev_ne_nil; exact hne_ad3).
      rewrite <- (encZeroRev_cons_of_ne_nil a' _ hne_o' tailOut), <- hr4eq, <- hr4ieq in k4.
      set (aDec := lvAdd aEnd 0 (-1)).
      assert (haDecOk : aDec <> LVDummy /\ (0 <= evalLinZ e aDec)%Z).
      { destruct ha as [hnd hnn]. split; [destruct aEnd; [discriminate | contradiction] | unfold aDec; rewrite evalLinZ_lvAdd by exact hnd; lia]. }
      assert (haDecN : evalLinN e aDec = a').
      { destruct ha as [hnd hnn]. unfold evalLinN, aDec, a'. rewrite evalLinZ_lvAdd by exact hnd. lia. }
      split3; [discriminate | |].
      * intros x hx. destruct hx as [<- | hx]; [exact haDecOk | exact (hr4iok x hx)].
      * cbn [evalRevP List.map encSepRev sepDigits app evalListN]. rewrite haDecN.
        rewrite hrep in hreach1 at 2.
        exact (ptrans hreach1 (ptrans k2 (ptrans k3 k4))).
    + (* S1_sep *)
      cbn [symRoll] in h.
      destruct (lvGe (se_isM5 e) aEnd 0 2) eqn:Hge; [| discriminate].
      cbn [negb] in h.
      destruct (symRoll (se_isM5 e) restP aPrev) as [r1 |] eqn:Hsub; [| discriminate].
      set (r1b := symIncHead r1) in *.
      destruct (symGuardCyc (se_isM5 e) r1b) eqn:Hg1; [| discriminate].
      cbn [negb] in h.
      set (r2 := symApplyDelta r1b) in *.
      destruct (symGuardCyc (se_isM5 e) r2) eqn:Hg2; [| discriminate].
      cbn [negb] in h. inversion h; subst; clear h.
      destruct (lvGe_zero_nonneg e aEnd 2 Hge) as [ha2 ha2Z].
      set (a' := evalLinN e aEnd - 1).
      assert (hrep : rep20 (evalLinN e aEnd) tailIn = 2 :: 0 :: rep20 a' tailIn).
      { replace (evalLinN e aEnd) with (a' + 1) at 1 by lia. rewrite rep20_succ. reflexivity. }
      assert (hstep1 : forall d a0 L0,
        cfg_B (a0 :: L0) (d :: 2 :: rep20 (evalLinN e aEnd) tailIn) -[ tm ]->+
        cfg_D ((a0 + d + (if false then 1 else 0)) :: L0) (2 :: 0 :: 0 :: 2 :: rep20 a' tailIn)).
      { intros d a0 L0. rewrite hrep. exact (tail_220_step (rep20 a' tailIn) d a0 L0). }
      destruct (IH aPrev false (2 :: rep20 (evalLinN e aEnd) tailIn) (2 :: 0 :: 0 :: 2 :: rep20 a' tailIn) r1 hrp' hap hstep1 Hsub)
        as [hr1ne [hr1ok hreach1]].
      destruct (symIncHead_sound e r1 hr1ne hr1ok) as [hr1bok hr1beq].
      fold r1b in hr1bok, hr1beq.
      assert (hne_r1 : evalListN e r1 <> []) by (destruct r1; [contradiction | discriminate]).
      rewrite <- (encZeroRev_incHeadRev (evalListN e r1) hne_r1), <- hr1beq in hreach1.
      destruct (symGuardCyc_sound e r1b Hg1 hr1bok) as [_ [hgc1 [hr2ok hr2eq]]].
      fold r2 in hr2ok, hr2eq.
      destruct (symGuardCyc_sound e r2 Hg2 hr2ok) as [hr2ne [hgc2 [hr3ok hr3eq]]].
      assert (hne3 : symApplyDelta r2 <> []).
      { intro he. pose proof (evalListN_len e (symApplyDelta r2)) as hl.
        rewrite hr3eq, length_applyDeltaRev, evalListN_len, he in hl.
        destruct r2; [contradiction | discriminate]. }
      destruct (symIncHead_sound e (symApplyDelta r2) hne3 hr3ok) as [hr3iok hr3ieq].
      pose proof (cycleRev_sound (evalListN e r1b) false (0 :: 2 :: rep20 a' tailIn)
        (2 :: 2 :: rep20 a' tailIn) hgc1) as k2.
      spec k2. { intros d a0 L0. rewrite N.add_0_r. exact (step_B_zero_tail d a0 L0 _). }
      rewrite <- hr2eq in k2.
      pose proof (cycleRev_sound (evalListN e r2) cfX (2 :: 2 :: rep20 a' tailIn)
        (2 :: 0 :: 0 :: rep20 a' tailOut) hgc2 (tail_22_rep20 a' cfX tailIn tailOut hstep)) as k3.
      assert (hne_ad2 : applyDeltaRev (evalListN e r2) <> []).
      { rewrite <- hr3eq. intro he. destruct (symApplyDelta r2); [contradiction | discriminate]. }
      rewrite <- (encZeroRev_incHeadRev _ hne_ad2) in k3.
      assert (hne_o' : incHeadRev (applyDeltaRev (evalListN e r2)) <> []) by (apply incHeadRev_ne_nil; exact hne_ad2).
      rewrite <- (encZeroRev_cons_of_ne_nil a' _ hne_o' tailOut), <- hr3eq, <- hr3ieq in k3.
      set (aDec := lvAdd aEnd 0 (-1)).
      assert (haDecOk : aDec <> LVDummy /\ (0 <= evalLinZ e aDec)%Z).
      { destruct ha as [hnd hnn]. split; [destruct aEnd; [discriminate | contradiction] | unfold aDec; rewrite evalLinZ_lvAdd by exact hnd; lia]. }
      assert (haDecN : evalLinN e aDec = a').
      { destruct ha as [hnd hnn]. unfold evalLinN, aDec, a'. rewrite evalLinZ_lvAdd by exact hnd. lia. }
      split3; [discriminate | |].
      * intros x hx. destruct hx as [<- | hx]; [exact haDecOk | exact (hr3iok x hx)].
      * cbn [evalRevP List.map encSepRev sepDigits app evalListN]. rewrite haDecN.
        exact (ptrans hreach1 (ptrans k2 k3)).
    + (* S2_sep *)
      cbn [symRoll] in h.
      destruct (lvGe (se_isM5 e) aEnd 0 1) eqn:Hge; [| discriminate].
      cbn [negb] in h.
      destruct (symRoll (se_isM5 e) restP aPrev) as [r1 |] eqn:Hsub; [| discriminate].
      destruct (symGuardCyc (se_isM5 e) r1) eqn:Hg1; [| discriminate].
      cbn [negb] in h. inversion h; subst; clear h.
      destruct (IH aPrev false (0 :: 2 :: rep20 (evalLinN e aEnd) tailIn) (2 :: 2 :: rep20 (evalLinN e aEnd) tailIn) r1 hrp' hap
        (fun d a0 L0 => eq_rect_r (fun n => cfg_B (a0 :: L0) (d :: 0 :: 2 :: rep20 (evalLinN e aEnd) tailIn) -[ tm ]->+
          cfg_D (n :: L0) (2 :: 2 :: rep20 (evalLinN e aEnd) tailIn))
          (step_B_zero_tail d a0 L0 (2 :: rep20 (evalLinN e aEnd) tailIn)) (N.add_0_r (a0 + d))) Hsub)
        as [hr1ne [hr1ok hreach1]].
      destruct (symGuardCyc_sound e r1 Hg1 hr1ok) as [_ [hgc1 [hr2ok hr2eq]]].
      assert (hne2 : symApplyDelta r1 <> []).
      { intro he. pose proof (evalListN_len e (symApplyDelta r1)) as hl.
        rewrite hr2eq, length_applyDeltaRev, evalListN_len, he in hl.
        destruct r1; [contradiction | discriminate]. }
      destruct (symIncHead_sound e (symApplyDelta r1) hne2 hr2ok) as [hr2iok hr2ieq].
      pose proof (cycleRev_sound (evalListN e r1) cfX (2 :: 2 :: rep20 (evalLinN e aEnd) tailIn)
        (2 :: 0 :: 0 :: rep20 (evalLinN e aEnd) tailOut) hgc1
        (tail_22_rep20 (evalLinN e aEnd) cfX tailIn tailOut hstep)) as k2.
      assert (hne_ad1 : applyDeltaRev (evalListN e r1) <> []).
      { rewrite <- hr2eq. intro he. destruct (symApplyDelta r1); [contradiction | discriminate]. }
      rewrite <- (encZeroRev_incHeadRev _ hne_ad1) in k2.
      assert (hne_o' : incHeadRev (applyDeltaRev (evalListN e r1)) <> []) by (apply incHeadRev_ne_nil; exact hne_ad1).
      rewrite <- (encZeroRev_cons_of_ne_nil (evalLinN e aEnd) _ hne_o' tailOut), <- hr2eq, <- hr2ieq in k2.
      split3; [discriminate | |].
      * intros x hx. destruct hx as [<- | hx]; [exact ha | exact (hr2iok x hx)].
      * cbn [evalRevP List.map encSepRev sepDigits app evalListN].
        exact (ptrans hreach1 k2).
    + (* S3_sep *)
      cbn [symRoll] in h.
      destruct (lvGe (se_isM5 e) aEnd 0 1) eqn:Hge; [| discriminate].
      cbn [negb] in h.
      destruct (symRoll (se_isM5 e) restP aPrev) as [r1 |] eqn:Hsub; [| discriminate].
      inversion h; subst; clear h.
      destruct (IH aPrev cfX (2 :: 2 :: rep20 (evalLinN e aEnd) tailIn) (2 :: 0 :: 0 :: rep20 (evalLinN e aEnd) tailOut) r1 hrp' hap
        (tail_22_rep20 (evalLinN e aEnd) cfX tailIn tailOut hstep) Hsub)
        as [hr1ne [hr1ok hreach1]].
      destruct (symIncHead_sound e r1 hr1ne hr1ok) as [hr1iok hr1ieq].
      assert (hne_r1 : evalListN e r1 <> []) by (destruct r1; [contradiction | discriminate]).
      rewrite <- (encZeroRev_incHeadRev _ hne_r1) in hreach1.
      assert (hne_o : evalListN e (symIncHead r1) <> []).
      { rewrite hr1ieq. apply incHeadRev_ne_nil. exact hne_r1. }
      rewrite <- hr1ieq, <- (encZeroRev_cons_of_ne_nil (evalLinN e aEnd) _ hne_o tailOut) in hreach1.
      split3; [discriminate | |].
      * intros x hx. destruct hx as [<- | hx]; [exact ha | exact (hr1iok x hx)].
      * cbn [evalRevP List.map encSepRev sepDigits app evalListN]. exact hreach1.
Qed.

Definition evalTailRaw (e : SymEnv) (h s : N) (tmode : TailMode) : list N :=
  match tmode with
  | TMEmpty => [3]
  | TMZ0 => encZeroRev (shiftTail h s (se_revTail e)) [0; 3]
  | TMZ0D2 => encZeroRev (shiftTail h s (se_revTail e)) [2; 3]
  | TMS3D2 => encS3NoLead (shiftTailS3 h s (se_revTail e)) [2; 3]
  end.

Definition SymBnd (e : SymEnv) (h s : N) (tmode : TailMode) : Prop :=
  if se_isM5 e then tmode = TMEmpty /\ h = 0 /\ s = 0
  else tmode <> TMEmpty /\ h <= 15 /\ s <= 30.

Lemma stepSym_sound (e : SymEnv) (op : SymOp) (h4 : bool) (ts : list SymTok)
    (h s : N) (tmode : TailMode) (h4' : bool) (ts' : list SymTok)
    (h' s' : N) (tmode' : TailMode)
    (hts : ToksOk e ts) (hbnd : SymBnd e h s tmode)
    (hstep : stepSym (se_isM5 e) op (mkSymState h4 ts h s tmode) = Some (mkSymState h4' ts' h' s' tmode')) :
  ToksOk e ts' /\ SymBnd e h' s' tmode' /\
  cfg_D [] ((if h4 then 4 else 2) :: evalTape e ts (evalTailRaw e h s tmode)) -[ tm ]->+
  cfg_D [] ((if h4' then 4 else 2) :: evalTape e ts' (evalTailRaw e h' s' tmode')).
Proof.
  destruct op as [| depth | md qu q0 | depth | depth | depth | depth | depth].
  - (* SOEra *)
    cbn [stepSym] in hstep.
    destruct (symStepTailAux (se_isM5 e) ts false (tmEqb tmode TMEmpty)) as [[cf Y] |] eqn:Hst; [| discriminate].
    inversion hstep; subst h' s' tmode'; subst; clear hstep.
    assert (hmt : tmEqb tmode TMEmpty = true -> evalTailRaw e h s tmode = [3])
      by (destruct tmode; intro heq; try discriminate; reflexivity).
    destruct (symStepTailAux_sound e ts false (tmEqb tmode TMEmpty) (evalTailRaw e h s tmode) h4' Y hts hmt Hst) as [hYok hreach].
    pose proof (step_D_nil ((if h4 then 4 else 2) :: evalTape e ts (evalTailRaw e h s tmode))) as h0.
    destruct h4.
    + assert (hYok' : ToksOk e (STZ0 :: Y)) by (intros w hw; destruct hw as [hw | hw]; [discriminate | exact (hYok w hw)]).
      split; [exact hYok' | split; [exact hbnd |]].
      pose proof (hreach 4 0 []) as hw.
      destruct h4'.
      * change (0 + 4 + 1) with 5 in hw. exact (ptrans h0 (ptrans hw (peel_D_5_top _))).
      * change (0 + 4 + 0) with 4 in hw. exact (ptrans h0 (ptrans hw (peel_D_4 [] _))).
    + split; [exact hYok | split; [exact hbnd |]].
      pose proof (hreach 2 0 []) as hw.
      destruct h4'.
      * change (0 + 2 + 1) with 3 in hw. exact (ptrans h0 (ptrans hw (peel_D_3_top _))).
      * change (0 + 2 + 0) with 2 in hw. exact (ptrans h0 (ptrans hw (peel_D_2 [] _))).
  - (* SORollPref *)
    cbn [stepSym] in hstep.
    destruct h4; [discriminate |].
    destruct (symTake ts depth) as [[[revP aCur] cur] |] eqn:Htk; [| discriminate].
    destruct (symStepTailAux (se_isM5 e) cur false (tmEqb tmode TMEmpty)) as [[cfX Y] |] eqn:Hst; [| discriminate].
    destruct (symRoll (se_isM5 e) revP aCur) as [rOut |] eqn:Hrl; [| discriminate].
    destruct (symRebuildZero (se_isM5 e) rOut Y) as [outTs |] eqn:Hrb; [| discriminate].
    inversion hstep; subst h' s' tmode'; subst; clear hstep.
    destruct (symTake_sound e ts depth revP aCur cur (evalTailRaw e h s tmode) hts Htk) as [hrpOk [haOk [hcurOk hTakeEq]]].
    assert (hmt : tmEqb tmode TMEmpty = true -> evalTailRaw e h s tmode = [3])
      by (destruct tmode; intro heq; try discriminate; reflexivity).
    destruct (symStepTailAux_sound e cur false (tmEqb tmode TMEmpty) (evalTailRaw e h s tmode) h4' Y hcurOk hmt Hst) as [hYok hstepTail].
    destruct (symRoll_sound e revP aCur h4' (evalTape e cur (evalTailRaw e h s tmode)) (evalTape e Y (evalTailRaw e h s tmode)) rOut hrpOk haOk hstepTail Hrl)
      as [_ [hrOutOk hreachR]].
    destruct (symRebuildZero_sound e rOut Y ts' (evalTailRaw e h s tmode) hrOutOk hYok Hrb) as [houtOk houtEq].
    split; [exact houtOk | split; [exact hbnd |]].
    rewrite <- hTakeEq, houtEq. exact hreachR.
  - (* SOSixCyc *)
    cbn [stepSym] in hstep.
    destruct h4; [discriminate |].
    destruct (1 <=? q0) eqn:Hq01; [| discriminate].
    apply N.leb_le in Hq01. cbn [orb negb] in hstep.
    destruct (symTake ts md) as [[[revP aEnd] rem] |] eqn:Htk; [| discriminate].
    destruct rem as [| [| | ?] rem1]; try discriminate.
    destruct rem1 as [| [| | [b0 cu0 c00 |]] rem2]; try discriminate.
    destruct b0; try discriminate. destruct cu0; try discriminate.
    destruct c00 as [| [| |] |]; try discriminate.
    destruct rem2 as [| [| | ?] [| [| | atgt] rest]]; try discriminate.
    destruct (allZeroSep revP) eqn:Haz; [| discriminate]. cbn [negb] in hstep.
    destruct (lvGe (se_isM5 e) atgt (Z.of_N qu) (Z.of_N q0 + 1)) eqn:Hatgt; [| discriminate]. cbn [negb] in hstep.
    cbv zeta in hstep.
    set (revA := aEnd :: List.map fst revP) in *.
    match type of hstep with (if negb ?b then None else _) = _ => destruct b eqn:HgOk; [| discriminate] end.
    cbn [negb] in hstep.
    match type of hstep with
    | match symRebuildZero _ ?r ?t with _ => _ end = _ =>
        set (rOut := r) in *; set (tailT := t) in *;
        destruct (symRebuildZero (se_isM5 e) rOut tailT) as [outTs |] eqn:Hrb; [| discriminate]
    end.
    inversion hstep; subst h' s' tmode'; subst; clear hstep.
    destruct (symTake_sound e ts md revP aEnd _ (evalTailRaw e h s tmode) hts Htk) as [hrpOk [haEndOk [hremOk hTakeEq]]].
    assert (hrevAOk : ListOk e revA).
    { intros w hw. destruct hw as [<- | hw]; [exact haEndOk |].
      apply List.in_map_iff in hw. destruct hw as [[a0 sp0] [<- hmem]]. exact (hrpOk (a0, sp0) hmem). }
    destruct (hremOk atgt ltac:(right; right; right; left; reflexivity)) as [hatgtNd hatgtNn].
    assert (hrestOk : ToksOk e rest) by (intros w hw; apply hremOk; right; right; right; right; exact hw).
    set (q := qu * se_u e + q0).
    assert (hq1 : 1 <= q) by (unfold q; lia).
    assert (hq_le : q + 1 <= evalLinN e atgt).
    { pose proof (lvGe_sound e atgt (Z.of_N qu) (Z.of_N q0 + 1) Hatgt) as hge.
      unfold evalLinN, q. nia. }
    assert (hAtgtDecOk : lvAdd atgt (- Z.of_N qu)%Z (- Z.of_N q0)%Z <> LVDummy /\
                         (0 <= evalLinZ e (lvAdd atgt (- Z.of_N qu)%Z (- Z.of_N q0)%Z))%Z).
    { split; [destruct atgt; [discriminate | contradiction] |].
      rewrite evalLinZ_lvAdd by exact hatgtNd. unfold evalLinN, q in hq_le. lia. }
    assert (hAtgtDecN : evalLinN e (lvAdd atgt (- Z.of_N qu)%Z (- Z.of_N q0)%Z) = evalLinN e atgt - q).
    { unfold evalLinN, q in hq_le |- *. rewrite evalLinZ_lvAdd by exact hatgtNd. lia. }
    assert (htailOk : ToksOk e tailT).
    { unfold tailT. intros w hw.
      destruct hw as [hw | [hw | [hw | [hw | hw]]]]; try discriminate.
      - inversion hw; subst. split; [discriminate | cbn [evalLinZ evalBase]; lia].
      - inversion hw; subst. exact hAtgtDecOk.
      - exact (hrestOk w hw). }
    assert (hgAndOut : SixGuard q (evalListN e revA) /\ ListOk e rOut /\
                       evalListN e rOut = apply6DeltaRev q (evalListN e revA)).
    { unfold rOut, revA in *. destruct revP as [| pr prs].
      - cbn [List.map evalListN SixGuard apply6DeltaRev].
        destruct haEndOk as [hnd hnn].
        assert (hnn' : (0 <= evalLinZ e (lvAdd aEnd (3 * Z.of_N qu) (3 * Z.of_N q0)))%Z)
          by (rewrite evalLinZ_lvAdd by exact hnd; nia).
        assert (hadd : evalLinN e (lvAdd aEnd (3 * Z.of_N qu) (3 * Z.of_N q0)) = evalLinN e aEnd + 3 * q)
          by (unfold evalLinN, q; rewrite evalLinZ_lvAdd by exact hnd; nia).
        split3; [exact I | intros x hx; destruct hx as [<- | []]; split; [destruct aEnd; [discriminate | contradiction] | exact hnn'] | f_equal; exact hadd].
      - cbn [List.map] in HgOk |- *. apply andb_true_iff in HgOk. destruct HgOk as [hg1 hg2].
        pose proof (lvGe_sound e aEnd (3 * Z.of_N qu) (3 * Z.of_N q0 + 1) hg1) as hge3.
        assert (hokR : ListOk e (fst pr :: List.map fst prs)) by (intros x hx; apply hrevAOk; right; exact hx).
        assert (h6u : (6 * Z.of_N qu = Z.of_N (6 * qu))%Z) by lia.
        assert (h60 : (6 * Z.of_N q0 = Z.of_N (6 * q0))%Z) by lia.
        rewrite h6u, h60 in hg2 |- *.
        destruct (symGuardMul_sound e (6 * qu) (6 * q0) 1 (fst pr :: List.map fst prs) hg2 hokR) as [hgm1 [hgm2 hgm3]].
        replace (6 * qu * se_u e + 6 * q0) with (6 * q) in hgm1, hgm3 by (unfold q; lia).
        rewrite N.mul_1_r in hgm3.
        destruct haEndOk as [hnd hnn].
        assert (ha3 : 3 * q + 1 <= evalLinN e aEnd) by (unfold evalLinN, q; nia).
        assert (hnn' : (0 <= evalLinZ e (lvAdd aEnd (-(3 * Z.of_N qu)) (-(3 * Z.of_N q0))))%Z)
          by (rewrite evalLinZ_lvAdd by exact hnd; unfold evalLinN, q in ha3; nia).
        assert (hsub : evalLinN e (lvAdd aEnd (-(3 * Z.of_N qu)) (-(3 * Z.of_N q0))) = evalLinN e aEnd - 3 * q)
          by (unfold evalLinN, q in ha3 |- *; rewrite evalLinZ_lvAdd by exact hnd; nia).
        split3; [split; [exact ha3 | exact hgm1] | |].
        + intros x hx. destruct hx as [<- | hx]; [split; [destruct aEnd; [discriminate | contradiction] | exact hnn'] | exact (hgm2 x hx)].
        + cbn [evalListN List.map apply6DeltaRev]. f_equal; [exact hsub | exact hgm3]. }
    destruct hgAndOut as [hsixG [hroutOk hroutEq]].
    set (q' := q - 1).
    assert (hqq' : q = q' + 1) by lia.
    rewrite hqq' in hq_le, hsixG.
    pose proof (sixCycle_iter_pos_sound q' (evalListN e revA) (evalLinN e atgt)
      (evalTape e rest (evalTailRaw e h s tmode)) hq_le hsixG) as hsix.
    rewrite <- hqq' in hsix.
    destruct (symRebuildZero_sound e rOut tailT ts' (evalTailRaw e h s tmode) hroutOk htailOk Hrb) as [houtOk houtEq].
    split; [exact houtOk | split; [exact hbnd |]].
    rewrite <- hTakeEq, (encSepRev_allZero e revP (evalLinN e aEnd) _ Haz), houtEq, hroutEq.
    unfold tailT, revA in *. cbn [evalTape evalListN List.map].
    change (evalLinN e (LVMk SBZero 0 1)) with 1. rewrite rep20_1, hAtgtDecN.
    exact hsix.
  - (* SORollTailZ0 *)
    cbn [stepSym] in hstep.
    destruct (se_isM5 e) eqn:Hfm; [rewrite orb_true_r in hstep; discriminate |].
    destruct h4; [discriminate |].
    destruct tmode; try discriminate.
    destruct (h <? 15) eqn:Hhh; [| rewrite !orb_true_r in hstep; discriminate].
    destruct (s <? 30) eqn:Hhs; [| rewrite !orb_true_r in hstep; discriminate].
    apply N.ltb_lt in Hhh. apply N.ltb_lt in Hhs. cbn [orb negb tmEqb] in hstep.
    destruct (symTake ts depth) as [[[revP b5] rem] |] eqn:Htk; [| discriminate].
    destruct rem as [| [| |] [| ? ?]]; try discriminate.
    destruct (symRoll false revP b5) as [[| r10 r1s] |] eqn:Hrl; [discriminate | | discriminate].
    destruct (listIsEmpty r1s) eqn:Hne; [discriminate |].
    destruct (lvGe false r10 6 3) eqn:Hr10g; [| rewrite orb_true_r in hstep; discriminate].
    destruct (symGuardMul false 12 3 1 r1s) eqn:Hgmg; [| rewrite orb_true_r in hstep; discriminate].
    cbn [orb negb] in hstep.
    destruct (symRebuildZero false (lvAdd r10 (-6) (-1) :: symSubDelta 12 3 1 r1s) [STZ0]) as [outTs |] eqn:Hrb; [| discriminate].
    inversion hstep; subst h' s' tmode'; subst; clear hstep.
    assert (hne_r1s : r1s <> []) by (destruct r1s; [discriminate | discriminate]).
    pose proof (se_hm5 e) as hm. rewrite Hfm in hm.
    destruct hm as [hk1 [hlen_rt [hpow_rt hrtok]]].
    assert (hrt_ne : se_revTail e <> []) by (destruct (se_revTail e); [simpl in hlen_rt; lia | discriminate]).
    set (xs := shiftTail h s (se_revTail e)).
    assert (hxs_ne : xs <> []) by (unfold xs; destruct (se_revTail e); [contradiction | discriminate]).
    assert (hxs_len : List.length xs = se_k e) by (unfold xs; rewrite shiftTail_len, hlen_rt; reflexivity).
    destruct (symTake_sound e ts depth revP b5 [STZ0] (evalTailRaw e h s TMZ0) hts Htk) as [hrpOk [hb5Ok [_ hTakeEq]]].
    assert (hstepB : forall d a' L',
      cfg_B (a' :: L') (d :: 0 :: encZeroRev xs [0; 3]) -[ tm ]->+
      cfg_D ((a' + d + (if false then 1 else 0)) :: L') (2 :: encZeroRev xs [0; 3])).
    { intros d a' L'. rewrite N.add_0_r. exact (step_B_zero_tail d a' L' _). }
    rewrite <- Hfm in Hrl, Hr10g, Hgmg, Hrb.
    destruct (symRoll_sound e revP b5 false (0 :: encZeroRev xs [0; 3]) (2 :: encZeroRev xs [0; 3]) (r10 :: r1s) hrpOk hb5Ok hstepB Hrl)
      as [_ [hr1ok hreach1]].
    assert (hxs_rtg : match xs with [] => True | b :: rest => 1 <= b /\ RollTailGuard 1 rest end).
    { unfold xs. destruct (se_revTail e) as [| bm rest]; [contradiction |].
      destruct hrtok as [hbm hrest]. split; [lia |].
      exact (shiftSub_rollTailGuard s 1 rest (tailSubOK_mono (c1 := s + 1) (c2 := 30) ltac:(lia) hrest)). }
    assert (hr10_le : 2 * 4 ^ N.of_nat (List.length xs - 1) + 1 <= evalLinN e r10).
    { pose proof (lvGe_sound e r10 6 3 Hr10g) as hge.
      rewrite hxs_len, hpow_rt. unfold evalLinN. lia. }
    assert (hr1sOk : ListOk e r1s) by (intros x hx; apply hr1ok; right; exact hx).
    destruct (symGuardMul_sound e 12 3 1 r1s Hgmg hr1sOk) as [hgm1 [hgm2 hgm3]].
    rewrite N.mul_1_r in hgm3.
    assert (hpowk : 4 ^ N.of_nat (List.length xs) - 1 = 12 * se_u e + 3).
    { rewrite hxs_len. replace (se_k e) with (S (se_k e - 1)) by lia.
      rewrite pow4_succ_nat, hpow_rt. lia. }
    assert (hrs_ne : evalListN e r1s <> []) by (destruct r1s; [contradiction | discriminate]).
    pose proof (roll_s1_chain_raw xs (evalLinN e r10) (evalListN e r1s) false [0; 3] [2; 3]
      hxs_ne hrs_ne hxs_rtg hr10_le ltac:(rewrite hpowk; exact hgm1)) as hreach2.
    spec hreach2. { intros d a' L'. rewrite N.add_0_r. exact (step_B_zero_tail d a' L' [3]). }
    cbv zeta in hreach2.
    assert (hr10_dec_ok : lvAdd r10 (-6) (-1) <> LVDummy /\ (0 <= evalLinZ e (lvAdd r10 (-6) (-1)))%Z).
    { destruct (hr1ok r10 ltac:(left; reflexivity)) as [hnd hnn].
      pose proof (lvGe_sound e r10 6 3 Hr10g) as hge.
      split; [destruct r10; [discriminate | contradiction] | rewrite evalLinZ_lvAdd by exact hnd; lia]. }
    assert (hr10_dec_eq : evalLinN e (lvAdd r10 (-6) (-1)) = evalLinN e r10 + 1 - 2 * 4 ^ N.of_nat (List.length xs - 1)).
    { destruct (hr1ok r10 ltac:(left; reflexivity)) as [hnd hnn].
      rewrite hxs_len, hpow_rt. unfold evalLinN in hr10_le |- *. rewrite evalLinZ_lvAdd by exact hnd.
      rewrite hxs_len, hpow_rt in hr10_le. lia. }
    assert (hroutOk : ListOk e (lvAdd r10 (-6) (-1) :: symSubDelta 12 3 1 r1s))
      by (intros x hx; destruct hx as [<- | hx]; [exact hr10_dec_ok | exact (hgm2 x hx)]).
    destruct (symRebuildZero_sound e _ [STZ0] ts' (evalTailRaw e (h + 1) (s + 1) TMZ0D2)
      hroutOk (fun _ hw => match hw with or_introl hc => ltac:(discriminate) | or_intror hf => ltac:(contradiction) end) Hrb)
      as [houtOk houtEq].
    set (xs' := shiftTail (h + 1) (s + 1) (se_revTail e)).
    assert (hxs'_eq : (List.hd 0 xs - 1) :: dropTail 1 (List.tl xs) = xs')
      by (exact (shiftTail_drop1_eq h s (se_revTail e) ltac:(lia) ltac:(lia) hrtok)).
    assert (hxs'_ne : xs' <> []) by (unfold xs'; destruct (se_revTail e); [contradiction | discriminate]).
    assert (htail_join : encZeroRev (xs' ++ (evalLinN e r10 + 1 - 2 * 4 ^ N.of_nat (List.length xs - 1)) ::
        subDeltaRev (4 ^ N.of_nat (List.length xs) - 1) (evalListN e r1s)) [2; 3] =
        evalTape e ts' (evalTailRaw e (h + 1) (s + 1) TMZ0D2)).
    { rewrite encZeroRev_append by (exact hxs'_ne || discriminate). rewrite houtEq.
      cbn [evalTape evalTailRaw evalListN List.map]. rewrite hr10_dec_eq, hpowk, <- hgm3. reflexivity. }
    split; [exact houtOk | split; [unfold SymBnd; rewrite Hfm; repeat split; try discriminate; lia |]].
    rewrite <- hTakeEq. cbn [evalTape evalTailRaw] in hreach1 |- *.
    rewrite app_comm_cons, hxs'_eq, htail_join in hreach2.
    exact (ptrans hreach1 hreach2).
  - (* SORollTailD2 *)
    cbn [stepSym] in hstep.
    destruct (se_isM5 e) eqn:Hfm; [rewrite orb_true_r in hstep; discriminate |].
    destruct h4; [discriminate |].
    destruct tmode; try discriminate.
    destruct (h <=? 15) eqn:Hhh; [| rewrite !orb_true_r in hstep; discriminate].
    destruct (s <? 30) eqn:Hhs; [| rewrite !orb_true_r in hstep; discriminate].
    apply N.leb_le in Hhh. apply N.ltb_lt in Hhs. cbn [orb negb tmEqb] in hstep.
    destruct (symTake ts depth) as [[[revP b5] rem] |] eqn:Htk; [| discriminate].
    destruct rem as [| [| |] [| ? ?]]; try discriminate.
    destruct (symRoll false revP b5) as [[| r10 r1s] |] eqn:Hrl; [discriminate | | discriminate].
    destruct (listIsEmpty r1s) eqn:Hne; [discriminate |].
    destruct (lvGe false r10 6 3) eqn:Hr10g; [| rewrite orb_true_r in hstep; discriminate].
    destruct (symGuardMul false 12 3 1 r1s) eqn:Hgmg; [| rewrite orb_true_r in hstep; discriminate].
    cbn [orb negb] in hstep.
    destruct (symRebuildZero false (lvAdd r10 (-6) (-1) :: symSubDelta 12 3 1 r1s) [STZ0]) as [outTs |] eqn:Hrb; [| discriminate].
    inversion hstep; subst h' s' tmode'; subst; clear hstep.
    assert (hne_r1s : r1s <> []) by (destruct r1s; [discriminate | discriminate]).
    pose proof (se_hm5 e) as hm. rewrite Hfm in hm.
    destruct hm as [hk1 [hlen_rt [hpow_rt hrtok]]].
    assert (hrt_ne : se_revTail e <> []) by (destruct (se_revTail e); [simpl in hlen_rt; lia | discriminate]).
    set (xs := shiftTail h s (se_revTail e)).
    assert (hxs_ne : xs <> []) by (unfold xs; destruct (se_revTail e); [contradiction | discriminate]).
    assert (hxs_len : List.length xs = se_k e) by (unfold xs; rewrite shiftTail_len, hlen_rt; reflexivity).
    destruct (symTake_sound e ts depth revP b5 [STZ0] (evalTailRaw e h s TMZ0D2) hts Htk) as [hrpOk [hb5Ok [_ hTakeEq]]].
    assert (hstepB : forall d a' L',
      cfg_B (a' :: L') (d :: 0 :: encZeroRev xs [2; 3]) -[ tm ]->+
      cfg_D ((a' + d + (if false then 1 else 0)) :: L') (2 :: encZeroRev xs [2; 3])).
    { intros d a' L'. rewrite N.add_0_r. exact (step_B_zero_tail d a' L' _). }
    rewrite <- Hfm in Hrl, Hr10g, Hgmg, Hrb.
    destruct (symRoll_sound e revP b5 false (0 :: encZeroRev xs [2; 3]) (2 :: encZeroRev xs [2; 3]) (r10 :: r1s) hrpOk hb5Ok hstepB Hrl)
      as [_ [hr1ok hreach1]].
    assert (hxs_rtg : match xs with [] => True | b :: rest => 1 <= b /\ RollTailGuard 1 rest end).
    { unfold xs. destruct (se_revTail e) as [| bm rest]; [contradiction |].
      destruct hrtok as [hbm hrest]. split; [lia |].
      exact (shiftSub_rollTailGuard s 1 rest (tailSubOK_mono (c1 := s + 1) (c2 := 30) ltac:(lia) hrest)). }
    assert (hr10_le : 2 * 4 ^ N.of_nat (List.length xs - 1) + 1 <= evalLinN e r10).
    { pose proof (lvGe_sound e r10 6 3 Hr10g) as hge.
      rewrite hxs_len, hpow_rt. unfold evalLinN. lia. }
    assert (hr1sOk : ListOk e r1s) by (intros x hx; apply hr1ok; right; exact hx).
    destruct (symGuardMul_sound e 12 3 1 r1s Hgmg hr1sOk) as [hgm1 [hgm2 hgm3]].
    rewrite N.mul_1_r in hgm3.
    assert (hpowk : 4 ^ N.of_nat (List.length xs) - 1 = 12 * se_u e + 3).
    { rewrite hxs_len. replace (se_k e) with (S (se_k e - 1)) by lia.
      rewrite pow4_succ_nat, hpow_rt. lia. }
    assert (hrs_ne : evalListN e r1s <> []) by (destruct r1s; [contradiction | discriminate]).
    pose proof (roll_s1_chain_raw xs (evalLinN e r10) (evalListN e r1s) true [2; 3] [2; 0; 0; 3]
      hxs_ne hrs_ne hxs_rtg hr10_le ltac:(rewrite hpowk; exact hgm1) step_B_two_three) as hreach2.
    cbv zeta in hreach2.
    assert (hr10_dec_ok : lvAdd r10 (-6) (-1) <> LVDummy /\ (0 <= evalLinZ e (lvAdd r10 (-6) (-1)))%Z).
    { destruct (hr1ok r10 ltac:(left; reflexivity)) as [hnd hnn].
      pose proof (lvGe_sound e r10 6 3 Hr10g) as hge.
      split; [destruct r10; [discriminate | contradiction] | rewrite evalLinZ_lvAdd by exact hnd; lia]. }
    assert (hr10_dec_eq : evalLinN e (lvAdd r10 (-6) (-1)) = evalLinN e r10 + 1 - 2 * 4 ^ N.of_nat (List.length xs - 1)).
    { destruct (hr1ok r10 ltac:(left; reflexivity)) as [hnd hnn].
      rewrite hxs_len, hpow_rt. unfold evalLinN in hr10_le |- *. rewrite evalLinZ_lvAdd by exact hnd.
      rewrite hxs_len, hpow_rt in hr10_le. lia. }
    assert (hroutOk : ListOk e (lvAdd r10 (-6) (-1) :: symSubDelta 12 3 1 r1s))
      by (intros x hx; destruct hx as [<- | hx]; [exact hr10_dec_ok | exact (hgm2 x hx)]).
    destruct (symRebuildZero_sound e _ [STZ0] ts' (evalTailRaw e h (s + 1) TMZ0)
      hroutOk (fun _ hw => match hw with or_introl hc => ltac:(discriminate) | or_intror hf => ltac:(contradiction) end) Hrb)
      as [houtOk houtEq].
    assert (htail_join : encZeroRev ((List.hd 0 xs - 1) :: dropTail 1 (List.tl xs) ++
        (evalLinN e r10 + 1 - 2 * 4 ^ N.of_nat (List.length xs - 1)) ::
        subDeltaRev (4 ^ N.of_nat (List.length xs) - 1) (evalListN e r1s)) [2; 0; 0; 3] =
        evalTape e ts' (evalTailRaw e h (s + 1) TMZ0)).
    { assert (hxs_inc : incHeadRev ((List.hd 0 xs - 1) :: dropTail 1 (List.tl xs)) = shiftTail h (s + 1) (se_revTail e)).
      { unfold xs. destruct (se_revTail e) as [| bm rest]; [contradiction |].
        destruct hrtok as [hbm _]. cbn [shiftTail List.hd List.tl incHeadRev].
        f_equal; [lia | pose proof (dropTail_shiftSub 1 s 1 rest) as hdt; rewrite N.mul_1_r in hdt; exact hdt]. }
      assert (hne_all : ((List.hd 0 xs - 1) :: dropTail 1 (List.tl xs) ++
        (evalLinN e r10 + 1 - 2 * 4 ^ N.of_nat (List.length xs - 1)) ::
        subDeltaRev (4 ^ N.of_nat (List.length xs) - 1) (evalListN e r1s)) <> []) by discriminate.
      rewrite <- (encZeroRev_incHeadRev _ hne_all [0; 3]).
      assert (hi_eq : incHeadRev ((List.hd 0 xs - 1) :: dropTail 1 (List.tl xs) ++
          (evalLinN e r10 + 1 - 2 * 4 ^ N.of_nat (List.length xs - 1)) ::
          subDeltaRev (4 ^ N.of_nat (List.length xs) - 1) (evalListN e r1s)) =
          shiftTail h (s + 1) (se_revTail e) ++
          (evalLinN e r10 + 1 - 2 * 4 ^ N.of_nat (List.length xs - 1)) ::
          subDeltaRev (4 ^ N.of_nat (List.length xs) - 1) (evalListN e r1s)).
      { rewrite <- hxs_inc. reflexivity. }
      assert (hsh_ne : shiftTail h (s + 1) (se_revTail e) <> [])
        by (destruct (se_revTail e); [contradiction | discriminate]).
      rewrite hi_eq. rewrite encZeroRev_append by (exact hsh_ne || discriminate). rewrite houtEq.
      cbn [evalTape evalTailRaw evalListN List.map]. rewrite hr10_dec_eq, hpowk, <- hgm3. reflexivity. }
    split; [exact houtOk | split; [unfold SymBnd; rewrite Hfm; repeat split; try discriminate; lia |]].
    rewrite <- hTakeEq. cbn [evalTape evalTailRaw] in hreach1 |- *.
    rewrite htail_join in hreach2.
    exact (ptrans hreach1 hreach2).
  - (* SORollTailS1 *)
    cbn [stepSym] in hstep.
    destruct (se_isM5 e) eqn:Hfm; [rewrite orb_true_r in hstep; discriminate |].
    destruct h4; [discriminate |].
    destruct tmode; try discriminate.
    destruct (h <? 15) eqn:Hhh; [| rewrite !orb_true_r in hstep; discriminate].
    destruct (s <? 30) eqn:Hhs; [| rewrite !orb_true_r in hstep; discriminate].
    apply N.ltb_lt in Hhh. apply N.ltb_lt in Hhs. cbn [orb negb tmEqb] in hstep.
    destruct (symTake ts depth) as [[[revP b5] rem] |] eqn:Htk; [| discriminate].
    destruct rem as [| [| |] [| ? ?]]; try discriminate.
    destruct (symRoll false revP b5) as [r1 |] eqn:Hrl; [| discriminate].
    destruct (symIncHead r1) as [| r10 r1s] eqn:Hr1b; [discriminate |].
    destruct (listIsEmpty r1s) eqn:Hne; [discriminate |].
    destruct (lvGe false r10 6 3) eqn:Hr10g; [| rewrite orb_true_r in hstep; discriminate].
    destruct (symGuardMul false 12 2 1 r1s) eqn:Hgmg; [| rewrite orb_true_r in hstep; discriminate].
    cbn [orb negb] in hstep.
    destruct (symRebuildZero false (lvAdd r10 (-6) (-1) :: symSubDelta 12 2 1 r1s) [STZ0]) as [outTs |] eqn:Hrb; [| discriminate].
    inversion hstep; subst h' s' tmode'; subst; clear hstep.
    assert (hne_r1s : r1s <> []) by (destruct r1s; [discriminate | discriminate]).
    pose proof (se_hm5 e) as hm. rewrite Hfm in hm.
    destruct hm as [hk1 [hlen_rt [hpow_rt hrtok]]].
    assert (hrt_ne : se_revTail e <> []) by (destruct (se_revTail e); [simpl in hlen_rt; lia | discriminate]).
    set (xs := shiftTail h s (se_revTail e)).
    assert (hxs_ne : xs <> []) by (unfold xs; destruct (se_revTail e); [contradiction | discriminate]).
    assert (hxs_len : List.length xs = se_k e) by (unfold xs; rewrite shiftTail_len, hlen_rt; reflexivity).
    pose proof (shiftTail_ge1 (se_revTail e) h s ltac:(lia) ltac:(lia) hrtok) as hxs_ge1.
    destruct (symTake_sound e ts depth revP b5 [STD2] (evalTailRaw e h s TMZ0) hts Htk) as [hrpOk [hb5Ok [_ hTakeEq]]].
    assert (hstepB : forall d a' L',
      cfg_B (a' :: L') (d :: 2 :: encZeroRev xs [0; 3]) -[ tm ]->+
      cfg_D ((a' + d + (if false then 1 else 0)) :: L') (2 :: 0 :: encAfterS1 xs [0; 3])).
    { intros d a' L'. rewrite N.add_0_r. exact (encAfterS1_step_220 xs [0; 3] hxs_ne hxs_ge1 d a' L'). }
    rewrite <- Hfm in Hrl, Hr10g, Hgmg, Hrb.
    destruct (symRoll_sound e revP b5 false (2 :: encZeroRev xs [0; 3]) (2 :: 0 :: encAfterS1 xs [0; 3]) r1 hrpOk hb5Ok hstepB Hrl)
      as [hr1ne [hr1ok hreach1]].
    destruct (symIncHead_sound e r1 hr1ne hr1ok) as [hr1bok hr1beq].
    rewrite Hr1b in hr1bok, hr1beq.
    assert (hne_er1 : evalListN e r1 <> []) by (destruct r1; [contradiction | discriminate]).
    rewrite <- (encZeroRev_incHeadRev (evalListN e r1) hne_er1), <- hr1beq in hreach1.
    assert (hxs_rtg : match xs with [] => True | b :: rest => 1 <= b /\ RollTailGuard 1 rest end).
    { unfold xs. destruct (se_revTail e) as [| bm rest]; [contradiction |].
      destruct hrtok as [hbm hrest]. split; [lia |].
      exact (shiftSub_rollTailGuard s 1 rest (tailSubOK_mono (c1 := s + 1) (c2 := 30) ltac:(lia) hrest)). }
    assert (hr10_le : 2 * 4 ^ N.of_nat (List.length xs - 1) + 1 <= evalLinN e r10).
    { pose proof (lvGe_sound e r10 6 3 Hr10g) as hge.
      rewrite hxs_len, hpow_rt. unfold evalLinN. lia. }
    assert (hr1sOk : ListOk e r1s) by (intros x hx; apply hr1bok; right; exact hx).
    destruct (symGuardMul_sound e 12 2 1 r1s Hgmg hr1sOk) as [hgm1 [hgm2 hgm3]].
    rewrite N.mul_1_r in hgm3.
    assert (hpowk : 4 ^ N.of_nat (List.length xs) - 2 = 12 * se_u e + 2).
    { rewrite hxs_len. replace (se_k e) with (S (se_k e - 1)) by lia.
      rewrite pow4_succ_nat, hpow_rt. lia. }
    assert (hrs_ne : evalListN e r1s <> []) by (destruct r1s; [contradiction | discriminate]).
    pose proof (roll_after_s1_raw xs (evalLinN e r10) (evalListN e r1s) [0; 3] [2; 3]
      hxs_ne hrs_ne hxs_rtg hr10_le ltac:(rewrite hpowk; exact hgm1)
      (fun d a' L' => step_B_zero_tail d a' L' [3])) as hreach2.
    cbv zeta in hreach2.
    assert (hr10_dec_ok : lvAdd r10 (-6) (-1) <> LVDummy /\ (0 <= evalLinZ e (lvAdd r10 (-6) (-1)))%Z).
    { destruct (hr1bok r10 ltac:(left; reflexivity)) as [hnd hnn].
      pose proof (lvGe_sound e r10 6 3 Hr10g) as hge.
      split; [destruct r10; [discriminate | contradiction] | rewrite evalLinZ_lvAdd by exact hnd; lia]. }
    assert (hr10_dec_eq : evalLinN e (lvAdd r10 (-6) (-1)) = evalLinN e r10 + 1 - 2 * 4 ^ N.of_nat (List.length xs - 1)).
    { destruct (hr1bok r10 ltac:(left; reflexivity)) as [hnd hnn].
      rewrite hxs_len, hpow_rt. unfold evalLinN in hr10_le |- *. rewrite evalLinZ_lvAdd by exact hnd.
      rewrite hxs_len, hpow_rt in hr10_le. lia. }
    assert (hroutOk : ListOk e (lvAdd r10 (-6) (-1) :: symSubDelta 12 2 1 r1s))
      by (intros x hx; destruct hx as [<- | hx]; [exact hr10_dec_ok | exact (hgm2 x hx)]).
    destruct (symRebuildZero_sound e _ [STZ0] ts' (evalTailRaw e (h + 1) (s + 1) TMZ0D2)
      hroutOk (fun _ hw => match hw with or_introl hc => ltac:(discriminate) | or_intror hf => ltac:(contradiction) end) Hrb)
      as [houtOk houtEq].
    set (xs' := shiftTail (h + 1) (s + 1) (se_revTail e)).
    assert (hxs'_eq : (List.hd 0 xs - 1) :: dropTail 1 (List.tl xs) = xs')
      by (exact (shiftTail_drop1_eq h s (se_revTail e) ltac:(lia) ltac:(lia) hrtok)).
    assert (hxs'_ne : xs' <> []) by (unfold xs'; destruct (se_revTail e); [contradiction | discriminate]).
    assert (htail_join : encZeroRev (xs' ++ (evalLinN e r10 + 1 - 2 * 4 ^ N.of_nat (List.length xs - 1)) ::
        subDeltaRev (4 ^ N.of_nat (List.length xs) - 2) (evalListN e r1s)) [2; 3] =
        evalTape e ts' (evalTailRaw e (h + 1) (s + 1) TMZ0D2)).
    { rewrite encZeroRev_append by (exact hxs'_ne || discriminate). rewrite houtEq.
      cbn [evalTape evalTailRaw evalListN List.map]. rewrite hr10_dec_eq, hpowk, <- hgm3. reflexivity. }
    split; [exact houtOk | split; [unfold SymBnd; rewrite Hfm; repeat split; try discriminate; lia |]].
    rewrite <- hTakeEq. cbn [evalTape evalTailRaw] in hreach1 |- *.
    rewrite app_comm_cons, hxs'_eq, htail_join in hreach2.
    exact (ptrans hreach1 hreach2).
  - (* SOSweepTail *)
    cbn [stepSym] in hstep.
    destruct (se_isM5 e) eqn:Hfm; [rewrite orb_true_r in hstep; discriminate |].
    destruct h4; [discriminate |].
    destruct tmode; try discriminate.
    destruct (h <=? 15) eqn:Hhh; [| rewrite !orb_true_r in hstep; discriminate].
    destruct (s <? 30) eqn:Hhs; [| rewrite !orb_true_r in hstep; discriminate].
    destruct (Nat.ltb depth 2) eqn:Hd2; [rewrite !orb_true_r in hstep; discriminate |].
    apply N.leb_le in Hhh. apply N.ltb_lt in Hhs. cbn [orb negb tmEqb] in hstep.
    destruct (symTake ts (depth - 1)%nat) as [[[revP b5] rem] |] eqn:Htk; [| discriminate].
    destruct rem as [| [| |] [| ? ?]]; try discriminate.
    destruct (allZeroSep revP) eqn:Haz; [| discriminate]. cbn [negb] in hstep.
    set (revR := List.map fst revP) in *.
    destruct (listIsEmpty revR) eqn:Hne; [discriminate |].
    destruct (lvGe false b5 6 3) eqn:Hb5g; [| rewrite orb_true_r in hstep; discriminate].
    destruct (symGuardMul false 12 3 1 revR) eqn:Hgmg; [| rewrite orb_true_r in hstep; discriminate].
    cbn [orb negb] in hstep. cbv zeta in hstep.
    set (revL := b5 :: revR) in *.
    set (revLm := symSubDelta 3%Z 0%Z 1%Z revL) in *.
    set (rOut := match revLm with [] => [] | a :: rr => lvAdd a 0%Z (-2)%Z :: symSubDelta 0%Z 3%Z 1%Z rr end) in *.
    destruct (symRebuildZero false rOut [STD2; STD2]) as [outTs |] eqn:Hrb; [| discriminate].
    inversion hstep; subst h' s' tmode'; subst; clear hstep.
    assert (hne_revR : revR <> []) by (destruct revR; [discriminate | discriminate]).
    pose proof (se_hm5 e) as hm. rewrite Hfm in hm.
    destruct hm as [hk1 [hlen_rt [hpow_rt hrtok]]].
    destruct (se_revTail e) as [| bm rtRest] eqn:HrtEq; [contradiction |].
    destruct hrtok as [hbm hrtRest].
    destruct (symTake_sound e ts (depth - 1)%nat revP b5 [STZ0] (evalTailRaw e h s TMZ0D2) hts Htk) as [hrpOk [hb5Ok [_ hTakeEq]]].
    assert (hrevROk : ListOk e revR).
    { intros x hx. apply List.in_map_iff in hx. destruct hx as [[a0 sp0] [<- hmem]]. exact (hrpOk (a0, sp0) hmem). }
    assert (hrevLOk : ListOk e revL) by (intros x hx; destruct hx as [<- | hx]; [exact hb5Ok | exact (hrevROk x hx)]).
    set (xsTail := shiftSub s 1 rtRest).
    assert (hxsLen : List.length xsTail = (se_k e - 1)%nat) by (unfold xsTail; rewrite shiftSub_len; simpl in hlen_rt; lia).
    assert (hpowxs : 4 ^ N.of_nat (List.length xsTail) = 3 * se_u e + 1) by (rewrite hxsLen; exact hpow_rt).
    assert (hpg : PeelGuard 1 xsTail).
    { pose proof (peelGuard_of_shiftSub 1 s 1 rtRest (tailSubOK_mono (c1 := s + 1) (c2 := 30) ltac:(lia) hrtRest)) as hp.
      rewrite N.mul_1_r in hp. exact hp. }
    rewrite <- Hfm in Hb5g, Hgmg, Hrb.
    assert (hb5_le : 2 * (4 ^ N.of_nat (List.length xsTail) - 1) + 3 <= evalLinN e b5).
    { pose proof (lvGe_sound e b5 6 3 Hb5g) as hge. rewrite hpowxs. unfold evalLinN. lia. }
    destruct (symGuardMul_sound e 12 3 1 revR Hgmg hrevROk) as [hgmR1 [hgmR2 hgmR3]].
    assert (hgmL_arg : 4 * 4 ^ N.of_nat (List.length xsTail) - 1 = 12 * se_u e + 3) by (rewrite hpowxs; lia).
    assert (hne_erR : evalListN e revR <> []) by (destruct revR; [contradiction | discriminate]).
    pose proof (sweep_and_peel_raw xsTail (bm - h) (evalLinN e b5) (evalListN e revR) [2; 3]
      hne_erR ltac:(lia) hpg hb5_le ltac:(rewrite hgmL_arg; exact hgmR1)) as hreach.
    cbv zeta in hreach.
    assert (hgm_l3 : symGuardMul (se_isM5 e) 3 0 1 revL = true).
    { rewrite Hfm in Hb5g, Hgmg |- *.
      assert (hmono : forall (p : N) (l : list LinVal),
          symGuardMul false 12 3 (Z.of_N p) l = true ->
          symGuardMul false 3 0 (4 * Z.of_N p) l = true).
      { intros p l. revert p. induction l as [| x rr IHL]; intros p hh; [discriminate |].
        destruct rr as [| b r']; [reflexivity |].
        cbn [symGuardMul] in hh |- *. rewrite !andb_true_iff in hh |- *. destruct hh as [h1 h2].
        split.
        - destruct x as [ba cu c0 |]; [| discriminate].
          cbn [lvGe] in h1 |- *. rewrite !andb_true_iff, !Z.leb_le in h1 |- *. lia.
        - replace (4 * (4 * Z.of_N p))%Z with (4 * Z.of_N (4 * p))%Z by lia.
          apply (IHL (4 * p)). replace (Z.of_N (4 * p)) with (4 * Z.of_N p)%Z by lia. exact h2. }
      unfold revL. destruct revR as [| r0 rs]; [contradiction |].
      cbn [symGuardMul]. rewrite andb_true_iff. split.
      - destruct b5 as [ba cu c0 |]; [| discriminate].
        cbn [lvGe] in Hb5g |- *. rewrite !andb_true_iff, !Z.leb_le in Hb5g |- *. lia.
      - exact (hmono 1 (r0 :: rs) Hgmg). }
    destruct (symGuardMul_sound e 3 0 1 revL hgm_l3 hrevLOk) as [_ [hrevLm_ok hsub3eq]].
    change (symSubDelta (Z.of_N 3) (Z.of_N 0) (Z.of_N 1) revL) with revLm in hrevLm_ok, hsub3eq.
    assert (hrevLm_eq : evalListN e revLm = subDeltaRev (4 ^ N.of_nat (List.length xsTail) - 1) (evalListN e revL)).
    { rewrite hpowxs. replace (3 * se_u e + 1 - 1) with ((3 * se_u e + 0) * 1) by lia. exact hsub3eq. }
    destruct revLm as [| a0 rr] eqn:Hlm.
    { pose proof (evalListN_len e []) as hl. rewrite hrevLm_eq, length_subDeltaRev, evalListN_len in hl.
      unfold revL in hl. simpl in hl. discriminate. }
    assert (hpd : evalListN e (lvAdd a0 0 (-2) :: symSubDelta 0 3 1 rr) =
                  applyDeltaRev (incHeadRev (applyDeltaRev (applyDeltaRev (subDeltaRev (4 ^ N.of_nat (List.length xsTail) - 1) (evalListN e revL))))) /\
                  ListOk e (lvAdd a0 0 (-2) :: symSubDelta 0 3 1 rr)).
    { assert (hrr_ne : rr <> []).
      { intro he. subst rr. pose proof (evalListN_len e [a0]) as hl.
        rewrite hrevLm_eq, length_subDeltaRev, evalListN_len in hl.
        unfold revL in hl. destruct revR; [contradiction | simpl in hl; lia]. }
      assert (ha_ge : 3 <= evalLinN e a0).
      { assert (hcn : evalLinN e a0 :: evalListN e rr =
                      (evalLinN e b5 - 2 * (3 * se_u e)) :: subDeltaRev (4 * (3 * se_u e)) (evalListN e revR)).
        { change (evalLinN e a0 :: evalListN e rr) with (evalListN e (a0 :: rr)).
          rewrite hrevLm_eq, hpowxs.
          replace (3 * se_u e + 1 - 1) with (3 * se_u e) by lia.
          exact (subDeltaRev_cons_of_ne_nil (3 * se_u e) (evalLinN e b5) (evalListN e revR) hne_erR). }
        apply (f_equal (List.hd 0)) in hcn. cbn [List.hd] in hcn. rewrite hcn. rewrite hpowxs in hb5_le. lia. }
      assert (hrr_eq : rr = symSubDelta 3 0 4 revR).
      { unfold revL in Hlm. destruct revR; [contradiction |].
        cbn [symSubDelta] in Hlm. inversion Hlm. reflexivity. }
      assert (hrr_guard : symGuardMul (se_isM5 e) 0 3 1 rr = true).
      { rewrite Hfm in Hgmg |- *.
        assert (hstep_g : forall (p : N) (l : list LinVal),
            symGuardMul false 12 3 (Z.of_N p) l = true ->
            symGuardMul false 0 3 (Z.of_N p) (symSubDelta 3 0 (4 * Z.of_N p) l) = true).
        { intros p l. revert p. induction l as [| x xs' IHL]; intros p hh; [discriminate |].
          destruct xs' as [| y ys]; [reflexivity |].
          cbn [symGuardMul] in hh. rewrite andb_true_iff in hh. destruct hh as [h1 h2].
          destruct ys as [| z zs].
          - cbn [symSubDelta symGuardMul]. rewrite andb_true_iff. split; [| reflexivity].
            destruct x as [ba cu c0 |]; [| discriminate].
            cbn [lvAdd lvGe] in h1 |- *. rewrite !andb_true_iff, !Z.leb_le in h1 |- *. lia.
          - cbn [symSubDelta symGuardMul]. rewrite andb_true_iff. split.
            + destruct x as [ba cu c0 |]; [| discriminate].
              cbn [lvAdd lvGe] in h1 |- *. rewrite !andb_true_iff, !Z.leb_le in h1 |- *. lia.
            + pose proof (IHL (4 * p)) as ih'.
              replace (Z.of_N (4 * p)) with (4 * Z.of_N p)%Z in ih' by lia.
              specialize (ih' h2).
              replace (4 * (4 * Z.of_N p))%Z with (4 * (4 * Z.of_N p))%Z by reflexivity.
              exact ih'. }
        rewrite hrr_eq. exact (hstep_g 1 revR Hgmg). }
      assert (hrr_ok : ListOk e rr) by (intros x hx; apply hrevLm_ok; right; exact hx).
      destruct (symGuardMul_sound e 0 3 1 rr hrr_guard hrr_ok) as [_ [hgm_rr2 hgm_rr3]].
      cbn [Z.of_N] in hgm_rr2, hgm_rr3.
      rewrite N.mul_0_l, N.add_0_l, N.mul_1_r in hgm_rr3.
      destruct (hrevLm_ok a0 ltac:(left; reflexivity)) as [haNd haNn].
      assert (ha_dec_ok : lvAdd a0 0 (-2) <> LVDummy /\ (0 <= evalLinZ e (lvAdd a0 0 (-2)))%Z).
      { split; [destruct a0; [discriminate | contradiction] | rewrite evalLinZ_lvAdd by exact haNd; unfold evalLinN in ha_ge; lia]. }
      assert (ha_dec_n : evalLinN e (lvAdd a0 0 (-2)) = evalLinN e a0 - 2).
      { unfold evalLinN in ha_ge |- *. rewrite evalLinZ_lvAdd by exact haNd. lia. }
      assert (hne_err : evalListN e rr <> []) by (destruct rr; [contradiction | discriminate]).
      split.
      - rewrite <- hrevLm_eq.
        change (evalLinN e (lvAdd a0 0 (-2)) :: evalListN e (symSubDelta 0 3 1 rr) =
                applyDeltaRev (incHeadRev (applyDeltaRev (applyDeltaRev (evalLinN e a0 :: evalListN e rr))))).
        rewrite (peel1_delta_cons (evalLinN e a0) (evalListN e rr) ltac:(lia) hne_err), ha_dec_n, hgm_rr3.
        reflexivity.
      - intros x hx. destruct hx as [<- | hx]; [exact ha_dec_ok | exact (hgm_rr2 x hx)]. }
    destruct hpd as [hpd_eq hpd_ok].
    unfold rOut in Hrb.
    destruct (symRebuildZero_sound e _ [STD2; STD2] ts' (evalTailRaw e h (s + 1) TMS3D2)
      hpd_ok (fun _ hw => match hw with or_introl hc => ltac:(discriminate) | or_intror (or_introl hc) => ltac:(discriminate) | or_intror (or_intror hf) => ltac:(contradiction) end) Hrb)
      as [houtOk houtEq].
    assert (hs3_eq : (bm - h - 1) :: dropS3 1 xsTail = shiftTailS3 h (s + 1) (se_revTail e)).
    { rewrite HrtEq. cbn [shiftTailS3]. f_equal. unfold xsTail. exact (dropS3_shiftSub s 1 rtRest). }
    assert (hne_s3 : shiftTailS3 h (s + 1) (se_revTail e) <> []) by (rewrite HrtEq; discriminate).
    assert (hst_in : encZeroRev (xsTail ++ evalListN e revL) (0 :: rep20 (bm - h) [2; 3]) =
                     evalTape e ts (evalTailRaw e h s TMZ0D2)).
    { rewrite <- hTakeEq, (encSepRev_allZero e revP (evalLinN e b5) _ Haz).
      cbn [evalTape evalTailRaw]. rewrite HrtEq. cbn [shiftTail].
      destruct rtRest as [| rhd rtl].
      - reflexivity.
      - assert (hne_xs : xsTail <> []) by discriminate.
        unfold revL. cbn [evalListN List.map].
        rewrite encZeroRev_append by (exact hne_xs || discriminate). reflexivity. }
    assert (hst_out : encZeroRev
        (applyDeltaRev (incHeadRev (applyDeltaRev (applyDeltaRev (subDeltaRev (4 ^ N.of_nat (List.length xsTail) - 1) (evalListN e revL))))))
        (encS3Rev ((bm - h - 1) :: dropS3 1 xsTail) [2; 3]) =
        evalTape e ts' (evalTailRaw e h (s + 1) TMS3D2)).
    { rewrite hs3_eq, (encS3Rev_eq_two_two _ [2; 3] hne_s3), houtEq, hpd_eq. reflexivity. }
    split; [exact houtOk | split; [unfold SymBnd; rewrite Hfm; repeat split; try discriminate; lia |]].
    rewrite <- hst_in, <- hst_out. exact hreach.
  - (* SORollTailS3 *)
    cbn [stepSym] in hstep.
    destruct (se_isM5 e) eqn:Hfm; [rewrite orb_true_r in hstep; discriminate |].
    destruct h4; [discriminate |].
    destruct tmode; try discriminate.
    destruct (h <=? 15) eqn:Hhh; [| rewrite !orb_true_r in hstep; discriminate].
    destruct (s <=? 30) eqn:Hhs; [| rewrite !orb_true_r in hstep; discriminate].
    apply N.leb_le in Hhh. apply N.leb_le in Hhs. cbn [orb negb tmEqb] in hstep.
    destruct (symTake ts depth) as [[[revP b5] rem] |] eqn:Htk; [| discriminate].
    destruct rem as [| [| |] [| [| |] [| ? ?]]]; try discriminate.
    destruct (symRoll false revP b5) as [r1 |] eqn:Hrl; [| discriminate].
    destruct (symRebuildZero false (symIncHead r1) [STZ0]) as [outTs |] eqn:Hrb; [| discriminate].
    inversion hstep; subst h' s' tmode'; subst; clear hstep.
    pose proof (se_hm5 e) as hm. rewrite Hfm in hm.
    destruct hm as [hk1 [hlen_rt [hpow_rt hrtok]]].
    set (rtS3 := shiftTailS3 h s (se_revTail e)).
    assert (hs3_ne : rtS3 <> []) by (unfold rtS3; destruct (se_revTail e); [simpl in hlen_rt; lia | discriminate]).
    pose proof (tail_s3_fold_true rtS3 [2; 3] [0; 3] step_B_two_three hs3_ne) as hfold.
    destruct (symTake_sound e ts depth revP b5 [STD2; STD2] (evalTailRaw e h s TMS3D2) hts Htk) as [hrpOk [hb5Ok [_ hTakeEq]]].
    assert (htail_in : evalTape e [STD2; STD2] (evalTailRaw e h s TMS3D2) = encS3Rev rtS3 [2; 3]).
    { cbn [evalTape evalTailRaw]. symmetry. exact (encS3Rev_eq_two_two rtS3 [2; 3] hs3_ne). }
    rewrite <- Hfm in Hrl, Hrb.
    destruct (symRoll_sound e revP b5 true (encS3Rev rtS3 [2; 3])
      (2 :: 0 :: 0 :: encZeroRev (List.map (fun x => x + 1) rtS3) [0; 3]) r1 hrpOk hb5Ok hfold Hrl)
      as [hr1ne [hr1ok hreach1]].
    destruct (symIncHead_sound e r1 hr1ne hr1ok) as [hr1iok hr1ieq].
    destruct (symRebuildZero_sound e (symIncHead r1) [STZ0] ts' (evalTailRaw e h s TMZ0)
      hr1iok (fun _ hw => match hw with or_introl hc => ltac:(discriminate) | or_intror hf => ltac:(contradiction) end) Hrb)
      as [houtOk houtEq].
    pose proof (shiftTailS3_map_succ h s (se_revTail e) Hhh Hhs hrtok) as hmap.
    assert (hne_er1 : evalListN e r1 <> []) by (destruct r1; [contradiction | discriminate]).
    rewrite <- (encZeroRev_incHeadRev (evalListN e r1) hne_er1), <- hr1ieq in hreach1.
    split; [exact houtOk | split; [unfold SymBnd; rewrite Hfm; repeat split; try discriminate; lia |]].
    rewrite <- hTakeEq, htail_in, houtEq. cbn [evalTape evalTailRaw]. unfold rtS3 in hreach1. rewrite hmap in hreach1. exact hreach1.
Qed.

Lemma runSym_pos_sound (e : SymEnv) :
  forall (op0 : SymOp) (ops : list SymOp)
    (h4 : bool) (ts : list SymTok) (h s : N) (tmode : TailMode)
    (h4' : bool) (ts' : list SymTok) (h' s' : N) (tmode' : TailMode),
    ToksOk e ts -> SymBnd e h s tmode ->
    runSym (se_isM5 e) (op0 :: ops) (mkSymState h4 ts h s tmode) = Some (mkSymState h4' ts' h' s' tmode') ->
    cfg_D [] ((if h4 then 4 else 2) :: evalTape e ts (evalTailRaw e h s tmode)) -[ tm ]->+
    cfg_D [] ((if h4' then 4 else 2) :: evalTape e ts' (evalTailRaw e h' s' tmode')).
Proof.
  intros op0 ops. revert op0.
  induction ops as [| op1 ops' IH]; intros op0 h4 ts h s tmode h4' ts' h' s' tmode' hts hbnd hrun.
  - cbn [runSym] in hrun.
    destruct (stepSym (se_isM5 e) op0 (mkSymState h4 ts h s tmode)) as [st1 |] eqn:H1; [| discriminate].
    inversion hrun; subst; clear hrun.
    exact (proj2 (proj2 (stepSym_sound e op0 h4 ts h s tmode h4' ts' h' s' tmode' hts hbnd H1))).
  - cbn [runSym] in hrun.
    destruct (stepSym (se_isM5 e) op0 (mkSymState h4 ts h s tmode)) as [[h4_1 ts1 h1 s1 tm1] |] eqn:H1; [| discriminate].
    destruct (stepSym_sound e op0 h4 ts h s tmode h4_1 ts1 h1 s1 tm1 hts hbnd H1) as [hts1 [hbnd1 hreach1]].
    pose proof (IH op1 h4_1 ts1 h1 s1 tm1 h4' ts' h' s' tmode' hts1 hbnd1 hrun) as hreach2.
    exact (ptrans hreach1 hreach2).
Qed.

Lemma runSym_pos_sound_mk (e : SymEnv) (b : bool) (hb : se_isM5 e = b)
    (ops : list SymOp) (st0 st1 : SymState)
    (hne : ops <> []) (hts : ToksOk e (ss_ts st0))
    (hbnd : SymBnd e (ss_h st0) (ss_s st0) (ss_tm st0))
    (hrun : runSym b ops st0 = Some st1) :
  cfg_D [] ((if ss_h4 st0 then 4 else 2) :: evalTape e (ss_ts st0) (evalTailRaw e (ss_h st0) (ss_s st0) (ss_tm st0))) -[ tm ]->+
  cfg_D [] ((if ss_h4 st1 then 4 else 2) :: evalTape e (ss_ts st1) (evalTailRaw e (ss_h st1) (ss_s st1) (ss_tm st1))).
Proof.
  destruct ops as [| op0 ops']; [contradiction |].
  destruct st0 as [h4 ts h s tm0]. destruct st1 as [h4' ts' h' s' tm1].
  subst b. exact (runSym_pos_sound e op0 ops' h4 ts h s tm0 h4' ts' h' s' tm1 hts hbnd hrun).
Qed.

Lemma initToks_ok (e : SymEnv) : ToksOk e initToks.
Proof.
  intros lv hmem. unfold initToks in hmem. simpl in hmem.
  repeat (destruct hmem as [hmem | hmem];
    [first [discriminate | injection hmem as <-; split; [discriminate | cbn [evalLinZ evalBase]; lia]] |]).
  contradiction.
Qed.

(* -------------------------------------------------------------------------- *)
(* 1D.3. One-Step X3 Soundness & Macro #4 (`x3Drain_target_sound`)            *)
(* -------------------------------------------------------------------------- *)

Lemma list_split_last5 (l : list N) (hl : (5 <= List.length l)%nat) :
  exists rt b5 b4 b3 b2 b1, l = rt ++ [b5; b4; b3; b2; b1].
Proof.
  set (k := (List.length l - 5)%nat).
  assert (hd : l = firstn k l ++ skipn k l) by (symmetry; apply firstn_skipn).
  assert (hdl : List.length (skipn k l) = 5%nat) by (rewrite length_skipn; lia).
  destruct (skipn k l) as [| a5 [| a4 [| a3 [| a2 [| a1 [| ? ?]]]]]] eqn:Hsk;
    simpl in hdl; try lia.
  exists (firstn k l), a5, a4, a3, a2, a1. exact hd.
Qed.

Lemma subX3Rev_append (s : N) (xs ys : list N) :
  subX3Rev s (xs ++ ys) = subX3Rev s xs ++ subX3Rev (s * 4 ^ N.of_nat (List.length xs)) ys.
Proof.
  revert s. induction xs as [| a rs IH]; intro s.
  - cbn [app subX3Rev List.length N.of_nat]. rewrite N.pow_0_r, N.mul_1_r. reflexivity.
  - cbn [app subX3Rev List.length]. rewrite IH, pow4_succ_nat.
    f_equal. f_equal. f_equal. lia.
Qed.

Lemma x3RevGuard_append (p : N) (xs ys : list N) :
  X3RevGuard 1 p (xs ++ ys) -> X3RevGuard 1 (p * 4 ^ N.of_nat (List.length xs)) ys.
Proof.
  revert p. induction xs as [| a rs IH]; intros p h.
  - cbn [List.length N.of_nat]. rewrite N.pow_0_r, N.mul_1_r. exact h.
  - destruct h as [_ hr]. pose proof (IH (4 * p) hr) as h1.
    cbn [List.length]. rewrite pow4_succ_nat.
    replace (p * (4 * 4 ^ N.of_nat (List.length rs))) with (4 * p * 4 ^ N.of_nat (List.length rs)) by lia.
    exact h1.
Qed.

Lemma encZeroRev_apply6_1 (q a : N) (t : list N) :
  encZeroRev (apply6DeltaRev q [a]) t = rep20 (a + 3 * q) t.
Proof. reflexivity. Qed.

Lemma oneX3_sound (x : N) (revB : list N)
    (hm : (5 <= List.length revB)%nat)
    (hx : 45 * 4 ^ N.of_nat (List.length revB) + 10 <= x)
    (hguard : X3RevGuard 1 1 revB) :
  cfg_D [] (2 :: rep20 x (2 :: rep20 1 (2 :: rep20 1 (encX3Tail revB [0; 3])))) -[ tm ]->+
  cfg_D [] (2 :: rep20 (3 * x + 2 * x3Dxh (x3Pow4Half (N.of_nat (List.length revB))))
    (2 :: rep20 1 (2 :: rep20 1 (encX3Tail (subX3Rev 15 revB) [0; 3])))).
Proof.
  destruct (list_split_last5 revB hm) as [rt [b5 [b4 [b3 [b2 [b1 hrevEq]]]]]].
  subst revB.
  destruct rt as [| bm rRest].
  - cbn [app List.length] in hx, hguard |- *.
    destruct hguard as [hb5 [hb4 [hb3 [hb2 [hb1 _]]]]].
    change (45 * 4 ^ N.of_nat 5 + 10) with 46090 in hx.
    assert (he_b1 : 3843 <= b1) by lia.
    assert (he_b2 : 963 <= b2) by lia.
    assert (he_b3 : 243 <= b3) by lia.
    assert (he_b4 : 63 <= b4) by lia.
    assert (he_b5 : 18 <= b5) by lia.
    set (e := mkSymEnv true x b1 b2 b3 b4 b5 0 0%nat []
      (conj eq_refl (conj eq_refl eq_refl)) hx he_b1 he_b2 he_b3 he_b4 he_b5).
    pose proof (runSym_pos_sound_mk e true eq_refl opsM5 initSymM5 endSymM5
      ltac:(discriminate) (initToks_ok e) (conj eq_refl (conj eq_refl eq_refl)) runSym_m5_ok) as hreach1.
    cbn [ss_h4 ss_ts ss_h ss_s ss_tm initSymM5] in hreach1.
    change (ss_h4 endSymM5) with false in hreach1.
    change (ss_h endSymM5) with 0 in hreach1.
    change (ss_s endSymM5) with 0 in hreach1.
    change (ss_tm endSymM5) with TMEmpty in hreach1.
    set (q := x - 44273).
    assert (hq_pos : 1 <= q) by (unfold q; lia).
    set (q' := q - 1).
    pose proof (sixCycle_iter_pos_sound q' [28709873] (x - 44272)
      (0 :: 2 :: rep20 (b1 - 3840) (2 :: rep20 (b2 - 960) (0 :: rep20 (b3 - 240)
        (0 :: rep20 (b4 - 60) (0 :: rep20 (b5 - 15) [0; 3])))))
      ltac:(unfold q', q; lia) I) as h6.
    replace (q' + 1) with q in h6 by (unfold q'; lia).
    assert (heval_init : evalTape e initToks (evalTailRaw e 0 0 TMEmpty) =
        rep20 x (2 :: rep20 1 (2 :: rep20 1 (encX3Tail [b5; b4; b3; b2; b1] [0; 3])))).
    { cbn [evalTape evalTailRaw initToks encX3Tail].
      unfold evalLinN, evalLinZ, evalBase.
      change (se_x e) with x; change (se_b1 e) with b1; change (se_b2 e) with b2;
      change (se_b3 e) with b3; change (se_b4 e) with b4; change (se_b5 e) with b5;
      change (se_u e) with 0.
      rewrite ?Z.mul_0_l, ?Z.add_0_r, ?N2Z.id. reflexivity. }
    assert (heval_end : evalTape e (ss_ts endSymM5) (evalTailRaw e 0 0 TMEmpty) =
        encZeroRev [28709873] (2 :: 2 :: 0 :: 2 :: rep20 (x - 44272)
          (0 :: 2 :: rep20 (b1 - 3840) (2 :: rep20 (b2 - 960)
            (0 :: rep20 (b3 - 240) (0 :: rep20 (b4 - 60) (0 :: rep20 (b5 - 15) [0; 3]))))))).
    { cbn [evalTape evalTailRaw endSymM5 ss_ts encZeroRev].
      apply f_equal2; [reflexivity |].
      change (evalLinN e (LVMk SBZero 0 1)) with 1.
      replace (evalLinN e (LVMk SBX 0 (-44272))) with (x - 44272) by (unfold evalLinN, evalLinZ, evalBase; change (se_x e) with x; change (se_u e) with 0; lia).
      replace (evalLinN e (LVMk SBB1 0 (-3840))) with (b1 - 3840) by (unfold evalLinN, evalLinZ, evalBase; change (se_b1 e) with b1; change (se_u e) with 0; lia).
      replace (evalLinN e (LVMk SBB2 0 (-960))) with (b2 - 960) by (unfold evalLinN, evalLinZ, evalBase; change (se_b2 e) with b2; change (se_u e) with 0; lia).
      replace (evalLinN e (LVMk SBB3 0 (-240))) with (b3 - 240) by (unfold evalLinN, evalLinZ, evalBase; change (se_b3 e) with b3; change (se_u e) with 0; lia).
      replace (evalLinN e (LVMk SBB4 0 (-60))) with (b4 - 60) by (unfold evalLinN, evalLinZ, evalBase; change (se_b4 e) with b4; change (se_u e) with 0; lia).
      replace (evalLinN e (LVMk SBB5 0 (-15))) with (b5 - 15) by (unfold evalLinN, evalLinZ, evalBase; change (se_b5 e) with b5; change (se_u e) with 0; lia).
      rewrite rep20_1. reflexivity. }
    rewrite heval_init, heval_end in hreach1.
    rewrite encZeroRev_apply6_1 in h6.
    replace (28709873 + 3 * q) with (3 * x + 2 * x3Dxh (x3Pow4Half (N.of_nat 5))) in h6
      by (unfold q; change (x3Dxh (x3Pow4Half (N.of_nat 5))) with 14288527; lia).
    replace (x - 44272 - q) with 1 in h6 by (unfold q; lia).
    cbn [subX3Rev encX3Tail]. rewrite rep20_1.
    exact (ptrans hreach1 h6).
  - set (rt := bm :: rRest). fold rt in hx |- *.
    set (k := List.length rt).
    assert (hlen_tot : List.length (rt ++ [b5; b4; b3; b2; b1]) = (k + 5)%nat)
      by (rewrite length_app; simpl; unfold k; lia).
    set (u := (4 ^ N.of_nat (k - 1) - 1) / 3).
    assert (hu : 4 ^ N.of_nat (k - 1) = 3 * u + 1) by (symmetry; apply pow4_sub1_div3).
    assert (hp4k : 4 ^ N.of_nat k = 4 * (3 * u + 1)).
    { replace k with (S (k - 1)) by (unfold k, rt; simpl; lia).
      rewrite pow4_succ_nat, hu. reflexivity. }
    assert (hp4m : 4 ^ N.of_nat (k + 5) = 4096 * (3 * u + 1)).
    { rewrite Nat2N.inj_add, N.pow_add_r, hp4k. change (4 ^ N.of_nat 5) with 1024. lia. }
    assert (hp4h_eq : x3Pow4Half (N.of_nat (k + 5)) = 6144 * u + 2048).
    { unfold x3Pow4Half. replace (N.of_nat (k + 5) - 1) with (N.of_nat k + 4) by (rewrite Nat2N.inj_add; change (N.of_nat 5) with 5; lia).
      rewrite N.pow_add_r, hp4k. change (4 ^ 4) with 256. lia. }
    assert (htail_ok : TailOK rt).
    { destruct hguard as [hbm hguardR]. split; [lia |].
      assert (hsub : forall (p : N) (xs ys : list N), X3RevGuard 1 (4 * p) (xs ++ ys) -> TailSubOK 30 p xs).
      { intros p xs ys. revert p. induction xs as [| a l IH]; intros p hh; [exact I |].
        destruct hh as [ha hrest]. split; [lia | exact (IH (4 * p) hrest)]. }
      exact (hsub 1 rRest [b5; b4; b3; b2; b1] hguardR). }
    pose proof (x3RevGuard_append 1 rt [b5; b4; b3; b2; b1] hguard) as hgb.
    rewrite N.mul_1_l in hgb. change (List.length rt) with k in hgb. rewrite hp4k in hgb.
    destruct hgb as [hb5 [hb4 [hb3 [hb2 [hb1 _]]]]].
    rewrite hlen_tot, hp4m in hx.
    assert (hk1 : (1 <= k)%nat) by (unfold k, rt; simpl; lia).
    assert (he_x : 552960 * u + 184330 <= x) by lia.
    assert (he_b1 : 46080 * u + 15363 <= b1) by lia.
    assert (he_b2 : 11520 * u + 3843 <= b2) by lia.
    assert (he_b3 : 2880 * u + 963 <= b3) by lia.
    assert (he_b4 : 720 * u + 243 <= b4) by lia.
    assert (he_b5 : 180 * u + 63 <= b5) by lia.
    set (e := mkSymEnv false x b1 b2 b3 b4 b5 u k rt
      (conj hk1 (conj eq_refl (conj hu htail_ok)))
      he_x he_b1 he_b2 he_b3 he_b4 he_b5).
    pose proof (runSym_pos_sound_mk e false eq_refl opsM6 initSymM6 endSymM6
      ltac:(discriminate) (initToks_ok e)
      ltac:(unfold SymBnd; change (se_isM5 e) with false; cbn [initSymM6 ss_h ss_s ss_tm]; repeat split; try discriminate; lia)
      runSym_m6_ok) as hreach1.
    cbn [ss_h4 ss_ts ss_h ss_s ss_tm initSymM6] in hreach1.
    change (ss_h4 endSymM6) with false in hreach1.
    change (ss_h endSymM6) with 15 in hreach1.
    change (ss_s endSymM6) with 30 in hreach1.
    change (ss_tm endSymM6) with TMZ0 in hreach1.
    set (a0N := 303169536 * u + 104502260).
    set (atgtN := x - (552960 * u + 182513)).
    set (qN := x - (552960 * u + 182514)).
    assert (hqN1 : 1 <= qN) by (unfold qN; lia).
    assert (htail_s : shiftTail 15 30 rt = subX3Rev 15 rt).
    { assert (hsh : forall (p : N) (l : list N), shiftSub 30 p l = subX3Rev (60 * p) l).
      { intros p l. revert p. induction l as [| a l IH]; intro p; [reflexivity |].
        cbn [shiftSub subX3Rev]. f_equal; try lia.
        replace (4 * (60 * p)) with (60 * (4 * p)) by lia. exact (IH (4 * p)). }
      unfold rt. cbn [shiftTail subX3Rev]. f_equal. exact (hsh 1 rRest). }
    assert (hsub_app : subX3Rev 15 (rt ++ [b5; b4; b3; b2; b1]) =
        subX3Rev 15 rt ++ [b5 - (180 * u + 60); b4 - (720 * u + 240); b3 - (2880 * u + 960);
                           b2 - (11520 * u + 3840); b1 - (46080 * u + 15360)]).
    { rewrite subX3Rev_append. change (List.length rt) with k. rewrite hp4k.
      f_equal. cbn [subX3Rev]. do 5 (apply f_equal2; [lia |]). reflexivity. }
    set (qN' := qN - 1).
    pose proof (sixCycle_iter_pos_sound qN' [a0N] atgtN
      (0 :: 2 :: rep20 (b1 - (46080 * u + 15360)) (2 :: rep20 (b2 - (11520 * u + 3840))
        (0 :: rep20 (b3 - (2880 * u + 960)) (0 :: rep20 (b4 - (720 * u + 240))
          (0 :: rep20 (b5 - (180 * u + 60)) (0 :: encZeroRev (subX3Rev 15 rt) [0; 3]))))))
      ltac:(unfold qN', qN, atgtN; lia) I) as h6.
    replace (qN' + 1) with qN in h6 by (unfold qN'; lia).
    assert (hxd : a0N + 3 * qN = 3 * x + 2 * x3Dxh (x3Pow4Half (N.of_nat (k + 5)))).
    { unfold x3Dxh. rewrite hp4h_eq. unfold a0N, qN. lia. }
    assert (hrt_ne : rt <> []) by discriminate.
    assert (hsub_ne : subX3Rev 15 rt <> []) by discriminate.
    assert (h_init : evalTape e initToks (evalTailRaw e 0 0 TMZ0) =
        rep20 x (2 :: rep20 1 (2 :: rep20 1 (encX3Tail (rt ++ [b5; b4; b3; b2; b1]) [0; 3])))).
    { assert (hsh0 : shiftTail 0 0 rt = rt).
      { assert (hs0 : forall p l, shiftSub 0 p l = l)
          by (intros p l; revert p; induction l as [| a ll IH]; intro p; [reflexivity | cbn [shiftSub]; f_equal; first [lia | exact (IH (4 * p))]]).
        unfold rt. cbn [shiftTail]. f_equal; first [lia | exact (hs0 1 rRest)]. }
      rewrite (encX3Tail_append_five rt b5 b4 b3 b2 b1 [0; 3] hrt_ne).
      cbn [evalTape evalTailRaw initToks].
      unfold evalLinN, evalLinZ, evalBase.
      change (se_x e) with x; change (se_b1 e) with b1; change (se_b2 e) with b2;
      change (se_b3 e) with b3; change (se_b4 e) with b4; change (se_b5 e) with b5;
      change (se_u e) with u; change (se_revTail e) with rt.
      rewrite hsh0, ?Z.mul_0_l, ?Z.add_0_r, ?N2Z.id. reflexivity. }
    assert (h_end : evalTape e (ss_ts endSymM6) (evalTailRaw e 15 30 TMZ0) =
        encZeroRev [a0N] (2 :: 2 :: 0 :: 2 :: rep20 atgtN
          (0 :: 2 :: rep20 (b1 - (46080 * u + 15360)) (2 :: rep20 (b2 - (11520 * u + 3840))
            (0 :: rep20 (b3 - (2880 * u + 960)) (0 :: rep20 (b4 - (720 * u + 240))
              (0 :: rep20 (b5 - (180 * u + 60)) (0 :: encZeroRev (subX3Rev 15 rt) [0; 3])))))))).
    { cbn [evalTape evalTailRaw endSymM6 ss_ts encZeroRev].
      replace (se_revTail e) with rt by reflexivity. rewrite htail_s.
      replace (evalLinN e (LVMk SBZero 303169536 104502260)) with a0N
        by (unfold evalLinN, evalLinZ, evalBase, a0N; change (se_u e) with u; lia).
      change (evalLinN e (LVMk SBZero 0 1)) with 1.
      replace (evalLinN e (LVMk SBX (-552960) (-182513))) with atgtN
        by (unfold evalLinN, evalLinZ, evalBase, atgtN; change (se_x e) with x; change (se_u e) with u; lia).
      replace (evalLinN e (LVMk SBB1 (-46080) (-15360))) with (b1 - (46080 * u + 15360))
        by (unfold evalLinN, evalLinZ, evalBase; change (se_b1 e) with b1; change (se_u e) with u; lia).
      replace (evalLinN e (LVMk SBB2 (-11520) (-3840))) with (b2 - (11520 * u + 3840))
        by (unfold evalLinN, evalLinZ, evalBase; change (se_b2 e) with b2; change (se_u e) with u; lia).
      replace (evalLinN e (LVMk SBB3 (-2880) (-960))) with (b3 - (2880 * u + 960))
        by (unfold evalLinN, evalLinZ, evalBase; change (se_b3 e) with b3; change (se_u e) with u; lia).
      replace (evalLinN e (LVMk SBB4 (-720) (-240))) with (b4 - (720 * u + 240))
        by (unfold evalLinN, evalLinZ, evalBase; change (se_b4 e) with b4; change (se_u e) with u; lia).
      replace (evalLinN e (LVMk SBB5 (-180) (-60))) with (b5 - (180 * u + 60))
        by (unfold evalLinN, evalLinZ, evalBase; change (se_b5 e) with b5; change (se_u e) with u; lia).
      rewrite rep20_1. reflexivity. }
    rewrite h_init, h_end in hreach1.
    rewrite encZeroRev_apply6_1 in h6.
    rewrite hlen_tot, hsub_app, (encX3Tail_append_five _ _ _ _ _ _ [0; 3] hsub_ne), <- hxd.
    replace (atgtN - qN) with 1 in h6 by (unfold atgtN, qN; lia).
    rewrite rep20_1. exact (ptrans hreach1 h6).
Qed.

Lemma x3Drain_pos_sound (r' : N) :
  forall (x : N) (revB : list N),
    (5 <= List.length revB)%nat ->
    45 * 4 ^ N.of_nat (List.length revB) + 10 <= x ->
    X3RevGuard (r' + 1) 1 revB ->
    let dxh := x3Dxh (x3Pow4Half (N.of_nat (List.length revB))) in
    cfg_D [] (2 :: rep20 x (2 :: rep20 1 (2 :: rep20 1 (encX3Tail revB [0; 3])))) -[ tm ]->+
    cfg_D [] (2 :: rep20 (3 ^ (r' + 1) * (x + dxh) - dxh)
      (2 :: rep20 1 (2 :: rep20 1 (encX3Tail (subX3Rev (15 * (r' + 1)) revB) [0; 3])))).
Proof.
  induction r' using N.peano_ind; intros x revB hm hx hguard dxh.
  - change (0 + 1) with 1 in *. rewrite N.pow_1_r, N.mul_1_r.
    replace (3 * (x + dxh) - dxh) with (3 * x + 2 * dxh) by lia.
    exact (oneX3_sound x revB hm hx hguard).
  - assert (hg1 : X3RevGuard 1 1 revB)
      by (apply (x3RevGuard_mono (q2 := N.succ r' + 1)); [lia | exact hguard]).
    pose proof (oneX3_sound x revB hm hx hg1) as h1.
    set (x' := 3 * x + 2 * dxh).
    set (revB' := subX3Rev 15 revB).
    assert (hlen' : List.length revB' = List.length revB) by (apply subX3Rev_len).
    assert (hgr : X3RevGuard (r' + 1) 1 revB').
    { replace (N.succ r' + 1) with ((r' + 1) + 1) in hguard by lia.
      pose proof (x3RevGuard_sub1 (r' + 1) 1 revB hguard) as hs.
      rewrite N.mul_1_r in hs. exact hs. }
    assert (hx' : 45 * 4 ^ N.of_nat (List.length revB') + 10 <= x')
      by (rewrite hlen'; unfold x'; lia).
    pose proof (IHr' x' revB' ltac:(lia) hx' hgr) as h2.
    cbv zeta in h2. rewrite hlen' in h2. fold dxh in h2.
    assert (hx_eq : 3 ^ (r' + 1) * (x' + dxh) - dxh = 3 ^ (N.succ r' + 1) * (x + dxh) - dxh).
    { replace (N.succ r' + 1) with (N.succ (r' + 1)) by lia.
      rewrite N.pow_succ_r'. unfold x'.
      replace (3 * x + 2 * dxh + dxh) with (3 * (x + dxh)) by lia.
      f_equal. lia. }
    assert (hb_eq : subX3Rev (15 * (r' + 1)) revB' = subX3Rev (15 * (N.succ r' + 1)) revB).
    { unfold revB'. rewrite subX3Rev_step. f_equal. lia. }
    rewrite hx_eq, hb_eq in h2.
    exact (ptrans h1 h2).
Qed.

Lemma x3Drain_target_sound (r x : N) (revB : list N)
    (hr1 : 1 <= r) (hm : (5 <= List.length revB)%nat)
    (hx : 45 * 4 ^ N.of_nat (List.length revB) + 10 <= x)
    (hguard : forall i : nat, (i < List.length revB)%nat -> 15 * r * 4 ^ N.of_nat i + 3 <= nth i revB 0) :
  encodeRaw (REra false (rebuildX3State x revB) true) -[ tm ]->+
  encodeRaw (REra false (rebuildX3State
    (3 ^ r * (x + x3Dxh (x3Pow4Half (N.of_nat (List.length revB)))) - x3Dxh (x3Pow4Half (N.of_nat (List.length revB))))
    (subX3Rev (15 * r) revB)) true).
Proof.
  assert (hxg : X3RevGuard r 1 revB).
  { assert (aux : forall (l : list N) (p : N),
        (forall i : nat, (i < List.length l)%nat -> 15 * r * (p * 4 ^ N.of_nat i) + 3 <= nth i l 0) ->
        X3RevGuard r p l).
    { induction l as [| b rest IH]; intros p hall; [exact I |].
      split.
      - pose proof (hall 0%nat ltac:(simpl; lia)) as h0.
        cbn [nth N.of_nat] in h0. rewrite N.pow_0_r, N.mul_1_r in h0. lia.
      - apply (IH (4 * p)). intros i hi.
        pose proof (hall (S i) ltac:(simpl in hi |- *; lia)) as h1.
        simpl nth in h1. rewrite pow4_succ_nat in h1.
        replace (4 * p * 4 ^ N.of_nat i) with (p * (4 * 4 ^ N.of_nat i)) by lia. exact h1. }
    apply (aux revB 1). intros i hi. rewrite N.mul_1_l. exact (hguard i hi). }
  set (r' := r - 1).
  assert (hrr' : r = r' + 1) by lia.
  rewrite hrr' in hxg |- *.
  pose proof (x3Drain_pos_sound r' x revB hm hx hxg) as hbase.
  cbv zeta in hbase.
  unfold encodeRaw, cfg_D in *.
  rewrite !rebuildX3State_expand. exact hbase.
Qed.

(* ========================================================================== *)
(* Part 2A: Arithmetic, Base-3 Towers, {2,3,5}-Adic Mod, & SymVal Algebra     *)
(* ========================================================================== *)

(* -------------------------------------------------------------------------- *)
(* 2A.1. Integer & Binary Arithmetic Helpers                                  *)
(* -------------------------------------------------------------------------- *)

Lemma intIsZero_iff (z : Z) : intIsZero z = true <-> z = 0%Z.
Proof. unfold intIsZero. apply Z.eqb_eq. Qed.

Lemma intIsPos_iff (z : Z) : intIsPos z = true <-> (0 < z)%Z.
Proof. unfold intIsPos. apply Z.ltb_lt. Qed.

Lemma intModNat_sound (z : Z) (m : N) (hm : 0 < m) :
  intModNat z m < m /\ (Z.of_N m | Z.of_N (intModNat z m) - z)%Z.
Proof.
  unfold intModNat.
  destruct (m =? 0) eqn:Hm0; [apply N.eqb_eq in Hm0; lia |].
  assert (hmz : (0 < Z.of_N m)%Z) by lia.
  pose proof (Z.mod_pos_bound z (Z.of_N m) hmz) as [hlo hhi].
  pose proof (Z.div_mod z (Z.of_N m) ltac:(lia)) as hdm.
  split.
  - lia.
  - exists (- (z / Z.of_N m))%Z. rewrite Z2N.id by exact hlo. lia.
Qed.

Lemma intDivByNat_exact (z : Z) (p : N) (hp : 0 < p) (hmod : intModNat z p = 0) :
  (intDivByNat z p * Z.of_N p = z)%Z.
Proof.
  unfold intModNat in hmod.
  destruct (p =? 0) eqn:Hp0; [apply N.eqb_eq in Hp0; lia |].
  unfold intDivByNat.
  assert (hpz : (0 < Z.of_N p)%Z) by lia.
  pose proof (Z.mod_pos_bound z (Z.of_N p) hpz) as [hlo _].
  assert (hzmod : (z mod Z.of_N p = 0)%Z) by lia.
  pose proof (Z.div_mod z (Z.of_N p) ltac:(lia)) as hdm.
  rewrite hzmod, Z.add_0_r in hdm.
  rewrite hdm at 1. rewrite (Z.mul_comm (Z.of_N p)), Z.quot_mul by lia. lia.
Qed.

Lemma pow_le_cancel (p a b : N) (hp : 0 < p) (h : a ^ p <= b ^ p) : a <= b.
Proof.
  destruct (N.le_gt_cases a b) as [hle | hgt]; [exact hle |].
  exfalso.
  pose proof (N.pow_lt_mono_l b a p ltac:(lia) hgt) as hlt.
  lia.
Qed.

Lemma log3Floor_sound (n : N) (hn : 1 <= n) : 3 ^ log3Floor n <= n.
Proof.
  unfold log3Floor.
  destruct (n <=? 2) eqn:Hn2.
  - rewrite N.pow_0_r. exact hn.
  - apply N.leb_gt in Hn2.
    set (b := N.size n).
    assert (hb : b = N.succ (N.log2 n)) by (unfold b; apply N.size_log2; lia).
    pose proof (N.log2_spec n ltac:(lia)) as [hlo _].
    assert (hb1 : b - 1 = N.log2 n) by lia.
    rewrite hb1 in *.
    set (k := (N.log2 n * 63) / 100).
    assert (hk : 100 * k <= 63 * N.log2 n).
    { unfold k. pose proof (N.Div0.mul_div_le (N.log2 n * 63) 100). lia. }
    apply (pow_le_cancel 100 _ _ ltac:(lia)).
    assert (h363 : 3 ^ 63 <= 2 ^ 100).
    { apply N.leb_le. vm_compute. reflexivity. }
    rewrite <- N.pow_mul_r.
    eapply N.le_trans; [apply N.pow_le_mono_r; [lia | rewrite N.mul_comm; exact hk] |].
    rewrite N.pow_mul_r.
    eapply N.le_trans; [apply N.pow_le_mono_l; exact h363 |].
    rewrite <- N.pow_mul_r, N.mul_comm, N.pow_mul_r.
    apply N.pow_le_mono_l; exact hlo.
Qed.

Lemma log3Ceil_sound (n : N) : n <= 3 ^ log3Ceil n.
Proof.
  unfold log3Ceil.
  destruct (n <=? 1) eqn:H1; [apply N.leb_le in H1; change (3 ^ 0) with 1; lia |].
  destruct (n <=? 3) eqn:H3; [apply N.leb_le in H3; change (3 ^ 1) with 3; lia |].
  destruct (n <=? 9) eqn:H9; [apply N.leb_le in H9; change (3 ^ 2) with 9; lia |].
  destruct (n <=? 27) eqn:H27; [apply N.leb_le in H27; change (3 ^ 3) with 27; lia |].
  apply N.leb_gt in H27.
  set (b := N.size n).
  assert (hb : b = N.succ (N.log2 n)) by (unfold b; apply N.size_log2; lia).
  pose proof (N.log2_spec n ltac:(lia)) as [_ hhi].
  rewrite <- hb in hhi.
  set (k := (b * 12 + 18) / 19).
  assert (hk : 12 * b <= 19 * k).
  { unfold k. pose proof (N.div_mod (b * 12 + 18) 19 ltac:(lia)) as hdm.
    pose proof (N.mod_lt (b * 12 + 18) 19 ltac:(lia)) as hml. lia. }
  apply (pow_le_cancel 19 _ _ ltac:(lia)).
  assert (h219 : 2 ^ 19 <= 3 ^ 12).
  { apply N.leb_le. vm_compute. reflexivity. }
  eapply N.le_trans; [apply N.pow_le_mono_l; apply N.lt_le_incl; exact hhi |].
  rewrite <- N.pow_mul_r, N.mul_comm, N.pow_mul_r.
  eapply N.le_trans; [apply N.pow_le_mono_l; exact h219 |].
  rewrite <- N.pow_mul_r.
  eapply N.le_trans; [apply N.pow_le_mono_r; [lia | exact hk] |].
  rewrite N.mul_comm, N.pow_mul_r. apply N.le_refl.
Qed.

(* -------------------------------------------------------------------------- *)
(* 2A.2. Base-3 Power Tower (`tower3`, `scaleVal`) & Ratio Check Soundness    *)
(* -------------------------------------------------------------------------- *)

Lemma tower3_0 (e : N) : tower3 0 e = e.
Proof. reflexivity. Qed.

Lemma tower3_succ (h e : N) : tower3 (h + 1) e = 3 ^ tower3 h e.
Proof.
  unfold tower3. rewrite N2Nat.inj_add. change (N.to_nat 1) with 1%nat.
  rewrite Nat.add_comm. reflexivity.
Qed.

Lemma tower3_1 (e : N) : tower3 1 e = 3 ^ e.
Proof. change 1 with (0 + 1). rewrite tower3_succ, tower3_0. reflexivity. Qed.

Lemma tower3_nat_mono_e (h : nat) : forall a b, a <= b -> tower3_nat h a <= tower3_nat h b.
Proof.
  induction h as [| h IH]; intros a b hab; [exact hab |].
  cbn [tower3_nat]. apply N.pow_le_mono_r; [lia | exact (IH a b hab)].
Qed.

Lemma tower3_mono_e (h a b : N) (hab : a <= b) : tower3 h a <= tower3 h b.
Proof. apply tower3_nat_mono_e; exact hab. Qed.

Lemma tower3_nat_add (h1 h2 : nat) (e : N) :
  tower3_nat (h1 + h2) e = tower3_nat h1 (tower3_nat h2 e).
Proof.
  induction h1 as [| h1 IH]; [reflexivity |].
  cbn [Nat.add tower3_nat]. rewrite IH. reflexivity.
Qed.

Lemma tower3_add (h1 h2 e : N) : tower3 (h1 + h2) e = tower3 h1 (tower3 h2 e).
Proof. unfold tower3. rewrite N2Nat.inj_add. apply tower3_nat_add. Qed.

Lemma le_pow3 (x : N) : x <= 3 ^ x.
Proof.
  induction x using N.peano_ind; [cbn; lia |].
  rewrite N.pow_succ_r'.
  assert (h1 : 1 <= 3 ^ x) by (apply N.le_trans with (3 ^ 0); [cbn; lia | apply N.pow_le_mono_r; lia]).
  lia.
Qed.

Lemma tower3_nat_ge (h : nat) (e : N) : e <= tower3_nat h e.
Proof.
  induction h as [| h IH]; [cbn [tower3_nat]; lia |].
  cbn [tower3_nat]. eapply N.le_trans; [exact IH | apply le_pow3].
Qed.

Lemma tower3_succ_ge (h e : N) : e <= tower3 h e.
Proof. apply tower3_nat_ge. Qed.

Lemma tower3_mono_h (h1 h2 e : N) (hh : h1 <= h2) : tower3 h1 e <= tower3 h2 e.
Proof.
  replace h2 with ((h2 - h1) + h1) by lia.
  rewrite tower3_add. apply tower3_succ_ge.
Qed.

Lemma pow3_pos (x : N) : 1 <= 3 ^ x.
Proof.
  eapply N.le_trans; [change 1 with (3 ^ 0); apply N.le_refl | apply N.pow_le_mono_r; lia].
Qed.

Lemma tower3_nat_step_gap (h : nat) (e : N) (hh : (1 <= h)%nat) :
  tower3_nat h e + 3 ^ e <= tower3_nat h (e + 1).
Proof.
  revert e. induction h as [| h IH]; intro e; [lia |].
  destruct h as [| h'].
  - cbn [tower3_nat]. rewrite N.pow_add_r, N.pow_1_r. lia.
  - specialize (IH ltac:(lia) e).
    change (tower3_nat (S (S h')) e) with (3 ^ tower3_nat (S h') e).
    change (tower3_nat (S (S h')) (e + 1)) with (3 ^ tower3_nat (S h') (e + 1)).
    pose proof (N.pow_le_mono_r 3 _ _ ltac:(lia) IH) as hpow.
    rewrite N.pow_add_r in hpow.
    assert (h3e : 2 <= 3 ^ (3 ^ e)).
    { eapply N.le_trans; [change 2 with 2; assert (2 <= 3 ^ 1) by (cbn; lia); exact H |].
      apply N.pow_le_mono_r; [lia | apply pow3_pos]. }
    assert (hge : 3 ^ e <= 3 ^ tower3_nat (S h') e).
    { apply N.pow_le_mono_r; [lia | apply tower3_nat_ge]. }
    nia.
Qed.

Lemma tower3_step_gap (h e : N) (hh : 1 <= h) :
  tower3 h e + 3 ^ e <= tower3 h (e + 1).
Proof.
  unfold tower3. apply tower3_nat_step_gap. lia.
Qed.

Lemma towerCeilDownNat_sound (d : nat) : forall need ea,
  towerCeilDownNat d need <= ea -> need <= tower3_nat d ea.
Proof.
  induction d as [| d IH]; intros need ea h; [exact h |].
  cbn [towerCeilDownNat] in h.
  destruct (need <=? 1) eqn:H1.
  - apply N.leb_le in H1. cbn [tower3_nat].
    pose proof (pow3_pos (tower3_nat d ea)). lia.
  - specialize (IH (log3Ceil need) ea h).
    cbn [tower3_nat].
    eapply N.le_trans; [apply log3Ceil_sound |].
    apply N.pow_le_mono_r; [lia | exact IH].
Qed.

Lemma towerCeilDown_sound (d need ea : N) (h : towerCeilDown d need <= ea) :
  need <= tower3 d ea.
Proof.
  unfold towerCeilDown in h. unfold tower3.
  apply towerCeilDownNat_sound. exact h.
Qed.

Lemma tower3_mul2_le (k x : N) (hk : 1 <= k) : 2 * tower3 k x <= tower3 k (x + 1).
Proof.
  unfold tower3. set (kn := N.to_nat k).
  assert (hkn : (1 <= kn)%nat) by (unfold kn; lia). clearbody kn.
  induction kn as [| k' IH]; [lia |].
  destruct k' as [| k''].
  - cbn [tower3_nat]. rewrite N.pow_add_r, N.pow_1_r. lia.
  - specialize (IH ltac:(lia)).
    change (tower3_nat (S (S k'')) x) with (3 ^ tower3_nat (S k'') x).
    change (tower3_nat (S (S k'')) (x + 1)) with (3 ^ tower3_nat (S k'') (x + 1)).
    pose proof (N.pow_le_mono_r 3 _ _ ltac:(lia) IH) as hp.
    replace (2 * tower3_nat (S k'') x) with (tower3_nat (S k'') x + tower3_nat (S k'') x) in hp by lia.
    rewrite N.pow_add_r in hp.
    assert (hge2 : 2 <= 3 ^ tower3_nat (S k'') x).
    { assert (h1 : 1 <= tower3_nat (S k'') x).
      { destruct k''; cbn [tower3_nat]; apply pow3_pos. }
      assert (h23 : 2 <= 3 ^ 1) by (cbn; lia).
      eapply N.le_trans; [exact h23 | apply N.pow_le_mono_r; lia]. }
    nia.
Qed.

Lemma tower3_9_gap (m : N) (hm : m <= 1030) :
  3 ^ m * tower3 9 4000 <= tower3 9 4500.
Proof.
  assert (h1030 : 1030 <= 3 ^ 7) by (apply N.leb_le; vm_compute; reflexivity).
  assert (hm3 : m <= 3 ^ 4000).
  { eapply N.le_trans; [exact hm | eapply N.le_trans; [exact h1030 | apply N.pow_le_mono_r; clear; lia]]. }
  pose proof (tower3_step_gap 8 4000 ltac:(clear; lia)) as hsg.
  eapply N.le_trans; [| apply (tower3_mono_e 9 4001 4500 ltac:(clear; lia))].
  change 9 with (8 + 1). rewrite !tower3_succ, N.mul_comm, <- N.pow_add_r.
  apply N.pow_le_mono_r; [clear; lia |].
  change (4000 + 1) with 4001 in hsg.
  generalize (tower3 8 4000) (tower3 8 4001) (3 ^ 4000) hsg hm3. clear. lia.
Qed.

Lemma tierOk_default : TierOk (fun k : N => (3 ^ 100) ^ k * tower3 9 4500).
Proof.
  unfold TierOk.
  generalize (tower3 9 4500) as B. intro B.
  repeat split; [rewrite N.pow_0_r; lia | | | |];
    match goal with |- 3 ^ 100 * ((3 ^ 100) ^ ?k * B) <= (3 ^ 100) ^ ?k' * B =>
      replace k' with (k + 1) by lia; rewrite N.pow_add_r, N.pow_1_r; lia end.
Qed.

Lemma tierScale_bounds (T : N -> N) (e : N) :
  T (tierIdx e) / 3 ^ 30 <= tierScale T e /\ tierScale T e <= 3 ^ 30 * T (tierIdx e).
Proof.
  assert (hpos : 1 <= 3 ^ 30) by apply pow3_pos.
  assert (htri : forall x : N,
      (x / 3 ^ 30 <= x / 3 ^ 30 /\ x / 3 ^ 30 <= 3 ^ 30 * x) /\
      (x / 3 ^ 30 <= x /\ x <= 3 ^ 30 * x) /\
      (x / 3 ^ 30 <= 3 ^ 30 * x /\ 3 ^ 30 * x <= 3 ^ 30 * x)).
  { intro x. assert (h1 : x / 3 ^ 30 <= x) by (apply N.Div0.div_le_upper_bound; nia).
    assert (h2 : x <= 3 ^ 30 * x) by nia. repeat split; lia. }
  unfold tierScale, tierIdx.
  destruct (e <=? 150); [destruct (e <=? 99); [| destruct (e <=? 101)]
  | destruct (e <=? 250); [destruct (e <=? 199); [| destruct (e <=? 201)]
  | destruct (e <=? 350); [destruct (e <=? 299); [| destruct (e <=? 301)]
  | destruct (e <=? 450); [destruct (e <=? 399); [| destruct (e <=? 401)]
  | destruct (e <=? 499); [| destruct (e <=? 501)]]]]];
    first [exact (proj1 (htri _)) | exact (proj1 (proj2 (htri _))) | exact (proj2 (proj2 (htri _)))].
Qed.

Lemma tierOk_step (T : N -> N) (hT : TierOk T) (i j : N) (hij : i < j) (hj : j <= 4) :
  3 ^ 100 * T i <= T j.
Proof.
  destruct hT as [_ [h01 [h12 [h23 h34]]]].
  assert (hp : 1 <= 3 ^ 100) by apply pow3_pos.
  assert (h02 : 3 ^ 100 * T 0 <= T 2) by nia.
  assert (h03 : 3 ^ 100 * T 0 <= T 3) by nia.
  assert (h04 : 3 ^ 100 * T 0 <= T 4) by nia.
  assert (h13 : 3 ^ 100 * T 1 <= T 3) by nia.
  assert (h14 : 3 ^ 100 * T 1 <= T 4) by nia.
  assert (h24 : 3 ^ 100 * T 2 <= T 4) by nia.
  assert (hi : i = 0 \/ i = 1 \/ i = 2 \/ i = 3) by lia.
  assert (hj' : j = 1 \/ j = 2 \/ j = 3 \/ j = 4) by lia.
  destruct hi as [-> | [-> | [-> | ->]]]; destruct hj' as [-> | [-> | [-> | ->]]];
    try lia; assumption.
Qed.

Lemma tierOk_ge_base (T : N -> N) (hT : TierOk T) (i : N) (hi : i <= 4) :
  tower3 9 4500 <= T i.
Proof.
  destruct (N.eq_dec i 0) as [-> | hne]; [exact (proj1 hT) |].
  pose proof (tierOk_step T hT 0 i ltac:(lia) hi) as hs.
  pose proof (pow3_pos 100) as hp.
  destruct hT as [h0 _].
  eapply N.le_trans; [exact h0 |].
  eapply N.le_trans; [| exact hs].
  rewrite <- (N.mul_1_l (T 0)) at 1. apply N.mul_le_mono_r. exact hp.
Qed.

Lemma tierIdx_le4 (e : N) : tierIdx e <= 4.
Proof.
  unfold tierIdx.
  destruct (e <=? 150); [| destruct (e <=? 250); [| destruct (e <=? 350); [| destruct (e <=? 450)]]]; lia.
Qed.

Lemma towerLeStrictRatio_sound (T : N -> N) (hT : TierOk T)
    (ha ea hb eb multPow3 : N)
    (h : towerLeStrictRatio ha ea hb eb multPow3 = true) :
  3 ^ multPow3 * scaleVal T hb eb <= scaleVal T ha ea.
Proof.
  unfold towerLeStrictRatio in h.
  destruct ((hb =? 0) && (eb =? 0)) eqn:Hbz.
  - apply andb_true_iff in Hbz. destruct Hbz as [Hb0 He0].
    apply N.eqb_eq in Hb0. apply N.eqb_eq in He0. subst hb eb.
    unfold scaleVal. change (0 =? 11) with false. rewrite tower3_0, N.mul_0_r. lia.
  - destruct (ha =? 11) eqn:Ha11.
    + apply N.eqb_eq in Ha11. subst ha.
      destruct (hb =? 11) eqn:Hb11.
      * apply N.eqb_eq in Hb11. subst hb.
        apply andb_true_iff in h. destruct h as [Hlt Hmp].
        apply N.ltb_lt in Hlt. apply N.leb_le in Hmp.
        unfold scaleVal. change (11 =? 11) with true.
        pose proof (proj2 (tierScale_bounds T eb)) as htb.
        pose proof (proj1 (tierScale_bounds T ea)) as hta.
        pose proof (tierOk_step T hT (tierIdx eb) (tierIdx ea) Hlt (tierIdx_le4 ea)) as hstep.
        pose proof (N.pow_le_mono_r 3 multPow3 40 ltac:(lia) Hmp) as h3mp.
        assert (hmul2 : 3 ^ 40 * (3 ^ 30 * T (tierIdx eb)) * 3 ^ 30 = 3 ^ 100 * T (tierIdx eb)).
        { replace (3 ^ 40 * (3 ^ 30 * T (tierIdx eb)) * 3 ^ 30) with ((3 ^ 40 * 3 ^ 30 * 3 ^ 30) * T (tierIdx eb)) by lia.
          rewrite <- !N.pow_add_r. reflexivity. }
        assert (hdiv : 3 ^ 40 * (3 ^ 30 * T (tierIdx eb)) <= T (tierIdx ea) / 3 ^ 30).
        { apply N.div_le_lower_bound; [pose proof (pow3_pos 30); lia |].
          rewrite N.mul_comm, hmul2. exact hstep. }
        nia.
      * destruct (hb <? 11) eqn:Hblt11; [| discriminate].
        apply N.ltb_lt in Hblt11. apply andb_true_iff in h. destruct h as [Hbnd Hmp].
        apply N.leb_le in Hmp.
        unfold scaleVal. rewrite Hb11. change (11 =? 11) with true.
        pose proof (proj1 (tierScale_bounds T ea)) as hta.
        pose proof (tierOk_ge_base T hT (tierIdx ea) (tierIdx_le4 ea)) as hT0.
        assert (hsmall : tower3 hb eb <= tower3 9 4000).
        { clear hta hT0 hT.
          apply orb_true_iff in Hbnd. destruct Hbnd as [H1 | H2].
          - apply andb_true_iff in H1. destruct H1 as [Hhb9 Heb].
            apply N.ltb_lt in Hhb9. apply N.leb_le in Heb.
            pose proof (towerCeilDown_sound (9 - hb) eb 4000 Heb) as heb_le.
            eapply N.le_trans; [apply tower3_mono_e; exact heb_le |].
            rewrite <- tower3_add.
            replace (hb + (9 - hb)) with 9 by lia. lia.
          - apply andb_true_iff in H2. destruct H2 as [Hhb9 Heb].
            apply N.eqb_eq in Hhb9. apply N.leb_le in Heb. subst hb.
            apply tower3_mono_e. exact Heb. }
        assert (hdiv : 3 ^ multPow3 * tower3 hb eb <= T (tierIdx ea) / 3 ^ 30).
        { apply N.div_le_lower_bound; [clear; pose proof (pow3_pos 30); lia |].
          eapply N.le_trans; [| exact hT0].
          eapply N.le_trans; [| apply (tower3_9_gap (multPow3 + 30) ltac:(clear -Hmp; lia))].
          rewrite N.pow_add_r.
          replace (3 ^ 30 * (3 ^ multPow3 * tower3 hb eb)) with (3 ^ multPow3 * 3 ^ 30 * tower3 hb eb)
            by (clear; lia).
          apply N.mul_le_mono_l. exact hsmall. }
        eapply N.le_trans; [exact hdiv | exact hta].
    + destruct (hb =? 11) eqn:Hb11; [discriminate |].
      unfold scaleVal. rewrite Ha11, Hb11.
      destruct (ha <? hb) eqn:Hlt; [discriminate |]. apply N.ltb_ge in Hlt.
      destruct (ha =? hb) eqn:Heq.
      * apply N.eqb_eq in Heq. subst hb.
        destruct (ha =? 0) eqn:Ha0.
        -- apply N.eqb_eq in Ha0. subst ha. rewrite !tower3_0.
           destruct (40 <? multPow3) eqn:H40; [discriminate |].
           apply N.leb_le in h. exact h.
        -- destruct (ha =? 1) eqn:Ha1.
           ++ apply N.eqb_eq in Ha1. subst ha. apply N.leb_le in h.
              rewrite !tower3_1, N.mul_comm, <- N.pow_add_r.
              apply N.pow_le_mono_r; lia.
           ++ apply N.eqb_neq in Ha0. apply N.eqb_neq in Ha1.
              destruct (ea <? eb + 1) eqn:Hea; [discriminate |]. apply N.ltb_ge in Hea.
              assert (hmp3 : multPow3 <= 3 ^ eb).
              { destruct (15 <=? eb) eqn:H15.
                - apply N.leb_le in H15. apply N.leb_le in h.
                  assert (h15 : 14348907 <= 3 ^ 15) by (apply N.leb_le; vm_compute; reflexivity).
                  eapply N.le_trans; [exact h | eapply N.le_trans; [exact h15 | apply N.pow_le_mono_r; lia]].
                - apply N.leb_le in h. exact h. }
              set (hp := ha - 1).
              assert (hha : ha = hp + 1) by (unfold hp; lia).
              rewrite hha, !tower3_succ, N.mul_comm, <- N.pow_add_r.
              apply N.pow_le_mono_r; [lia |].
              pose proof (tower3_step_gap hp eb ltac:(unfold hp; lia)) as hsg.
              pose proof (tower3_mono_e hp (eb + 1) ea Hea) as hmo. lia.
      * apply N.eqb_neq in Heq.
        destruct (hb =? 0) eqn:Hb0.
        -- apply N.eqb_eq in Hb0. subst hb. apply N.leb_le in h. rewrite tower3_0.
           pose proof (towerCeilDown_sound (ha - 1) (log3Ceil eb + multPow3) ea h) as h1.
           pose proof (log3Ceil_sound eb) as hlc.
           replace ha with ((ha - 1) + 1) by lia.
           rewrite tower3_succ.
           eapply N.le_trans; [apply N.mul_le_mono_l; exact hlc |].
           rewrite N.mul_comm, <- N.pow_add_r.
           apply N.pow_le_mono_r; lia.
        -- apply N.eqb_neq in Hb0.
           destruct (hb =? 1) eqn:Hb1.
           ++ apply N.eqb_eq in Hb1. subst hb. apply N.leb_le in h.
              pose proof (towerCeilDown_sound (ha - 1) (eb + multPow3) ea h) as h1.
              rewrite tower3_1, N.mul_comm, <- N.pow_add_r.
              replace ha with (1 + (ha - 1)) by lia.
              rewrite tower3_add, tower3_1.
              apply N.pow_le_mono_r; lia.
           ++ apply N.eqb_neq in Hb1.
              apply andb_true_iff in h. destruct h as [Hle Hmpb]. apply N.leb_le in Hle.
              pose proof (towerCeilDown_sound (ha - hb) (eb + 1) ea Hle) as h1.
              assert (hmp3 : multPow3 <= 3 ^ eb).
              { destruct (15 <=? eb) eqn:H15.
                - apply N.leb_le in H15. apply N.leb_le in Hmpb.
                  assert (h15 : 14348907 <= 3 ^ 15) by (apply N.leb_le; vm_compute; reflexivity).
                  eapply N.le_trans; [exact Hmpb | eapply N.le_trans; [exact h15 | apply N.pow_le_mono_r; lia]].
                - apply N.leb_le in Hmpb. exact Hmpb. }
              set (hp := hb - 1).
              assert (hhb : hb = hp + 1) by (unfold hp; lia).
              assert (hha : ha = (hp + 1) + (ha - hb)) by lia.
              rewrite hha, tower3_add. rewrite hhb at 1. rewrite !tower3_succ, N.mul_comm, <- N.pow_add_r.
              apply N.pow_le_mono_r; [lia |].
              pose proof (tower3_step_gap hp eb ltac:(unfold hp; lia)) as hsg.
              pose proof (tower3_mono_e hp (eb + 1) (tower3 (ha - hb) ea) h1) as hmo. lia.
Qed.

(* -------------------------------------------------------------------------- *)
(* 2A.3. `ivOfNat`, `ivLtDiv`, and `towerMulPow3` Soundness                   *)
(* -------------------------------------------------------------------------- *)

Lemma ivOfNat_sound (T : N -> N) (n : N) :
  let iv := ivOfNat n in
  iv_hl iv < 11 /\ iv_hh iv < 11 /\
  scaleVal T (iv_hl iv) (iv_el iv) <= n /\ n <= scaleVal T (iv_hh iv) (iv_eh iv).
Proof.
  unfold ivOfNat. destruct (n <=? pow3_200) eqn:Hn.
  - cbn [iv_hl iv_el iv_hh iv_eh]. unfold scaleVal. change (0 =? 11) with false.
    rewrite tower3_0. repeat split; lia.
  - apply N.leb_gt in Hn. cbn [iv_hl iv_el iv_hh iv_eh]. unfold scaleVal.
    change (1 =? 11) with false. rewrite tower3_1.
    assert (hn1 : 1 <= n) by (unfold pow3_200 in Hn; lia).
    repeat split; try lia; [apply log3Floor_sound; exact hn1 | apply log3Ceil_sound].
Qed.

Lemma ivLtDiv_sound (T : N -> N) (hT : TierOk T)
    (ivA : TowerIv) (divA : N) (ivB : TowerIv) (divB : N) (a b : N)
    (hdivA : 0 < divA) (hdivB : 0 < divB) (hb_ge : divB <= b)
    (ha : a <= scaleVal T (iv_hh ivA) (iv_eh ivA))
    (hb : scaleVal T (iv_hl ivB) (iv_el ivB) <= b)
    (h : ivLtDiv ivA divA ivB divB = true) :
  a / divA < b / divB.
Proof.
  destruct ivA as [ahl ael ahh aeh]. destruct ivB as [bhl bel bhh beh].
  cbn [iv_hl iv_el iv_hh iv_eh] in *.
  unfold ivLtDiv in h. cbn [iv_hl iv_el iv_hh iv_eh] in h.
  pose proof (towerLeStrictRatio_sound T hT bhl bel ahh aeh _ h) as hle.
  set (ratio := if divA <=? divB then (divB + divA - 1) / divA else 1) in *.
  assert (hrat : divB <= ratio * divA).
  { unfold ratio. destruct (divA <=? divB) eqn:Hdb.
    - apply N.leb_le in Hdb.
      pose proof (N.div_mod (divB + divA - 1) divA ltac:(lia)) as hdm.
      pose proof (N.mod_lt (divB + divA - 1) divA ltac:(lia)) as hml. nia.
    - apply N.leb_gt in Hdb. lia. }
  pose proof (log3Ceil_sound ratio) as h3r.
  assert (hpow : 3 * ratio <= 3 ^ (log3Ceil ratio + 1)).
  { rewrite N.pow_add_r, N.pow_1_r. lia. }
  assert (hmul : 3 * ratio * a <= b) by nia.
  destruct (N.eq_dec (a / divA) 0) as [ha0 | ha0].
  - rewrite ha0. apply N.div_str_pos. lia.
  - pose proof (N.Div0.mul_div_le a divA) as hage.
    assert (hbig : divB * (a / divA + 1) <= b) by nia.
    assert (hdivle : a / divA + 1 <= b / divB).
    { apply N.div_le_lower_bound; [lia | exact hbig]. }
    lia.
Qed.

Lemma towerMulPow3_sound (qIv xIv : TowerIv) (dxh qVal xVal : N)
    (hqh1 : iv_hl qIv < 10) (hqh2 : iv_hh qIv < 10)
    (hxh1 : iv_hl xIv < 11) (hxh2 : iv_hh xIv < 11)
    (hqLo : tower3 (iv_hl qIv) (iv_el qIv) <= qVal)
    (hqHi : qVal <= tower3 (iv_hh qIv) (iv_eh qIv))
    (hxLo : tower3 (iv_hl xIv) (iv_el xIv) <= xVal)
    (hxHi : xVal <= tower3 (iv_hh xIv) (iv_eh xIv))
    (hx1 : 1 <= xVal + dxh) :
  let tw := towerMulPow3 qIv xIv dxh in
  tower3 (iv_hl tw) (iv_el tw) <= 3 ^ qVal * (xVal + dxh) /\
  3 ^ qVal * (xVal + dxh) <= tower3 (iv_hh tw) (iv_eh tw).
Proof.
  destruct qIv as [qhl qel qhh qeh]. destruct xIv as [xhl xel xhh xeh].
  cbn [iv_hl iv_el iv_hh iv_eh] in *.
  unfold towerMulPow3.
  set (qLoP := if (qhl =? 0) && (pow3_200 <=? qel) then (2, log3Floor qel) else (qhl + 1, qel)).
  destruct qLoP as [qLoH qLoE] eqn:HqLoP.
  assert (h3qLo : tower3 qLoH qLoE <= 3 ^ qVal).
  { destruct ((qhl =? 0) && (pow3_200 <=? qel)) eqn:Hc.
    - inversion HqLoP; subst; clear HqLoP.
      apply andb_true_iff in Hc. destruct Hc as [Hq0 Hge].
      apply N.eqb_eq in Hq0. apply N.leb_le in Hge. subst qhl.
      rewrite tower3_0 in hqLo.
      change 2 with (1 + 1). rewrite tower3_succ, tower3_1.
      apply N.pow_le_mono_r; [lia |].
      eapply N.le_trans; [apply log3Floor_sound; unfold pow3_200 in Hge; lia | exact hqLo].
    - inversion HqLoP; subst; clear HqLoP.
      rewrite tower3_succ. apply N.pow_le_mono_r; [lia | exact hqLo]. }
  set (loP :=
    if (qLoH =? 1) && (xhl =? 1) then (1, qLoE + xel)
    else if (qLoH =? 1) && (xhl =? 0) && (1 <=? xel + dxh) then (1, qLoE + log3Floor (xel + dxh))
    else if (xhl <? qLoH) || ((qLoH =? xhl) && (xel <=? qLoE)) then (qLoH, qLoE)
    else (xhl, xel)).
  destruct loP as [loh loe] eqn:HloP.
  assert (hlo : tower3 loh loe <= 3 ^ qVal * (xVal + dxh)).
  { assert (hq_le : tower3 qLoH qLoE <= 3 ^ qVal * (xVal + dxh)) by nia.
    assert (hx_le : tower3 xhl xel <= 3 ^ qVal * (xVal + dxh)).
    { pose proof (pow3_pos qVal). nia. }
    destruct ((qLoH =? 1) && (xhl =? 1)) eqn:H11.
    - inversion HloP; subst; clear HloP.
      apply andb_true_iff in H11. destruct H11 as [H1 H2].
      apply N.eqb_eq in H1. apply N.eqb_eq in H2. subst qLoH xhl.
      rewrite tower3_1 in h3qLo, hxLo |- *. rewrite N.pow_add_r. nia.
    - destruct (((qLoH =? 1) && (xhl =? 0)) && (1 <=? xel + dxh)) eqn:H10.
      + inversion HloP; subst; clear HloP.
        apply andb_true_iff in H10. destruct H10 as [H12 Hpos].
        apply andb_true_iff in H12. destruct H12 as [H1 H2].
        apply N.eqb_eq in H1. apply N.eqb_eq in H2. apply N.leb_le in Hpos. subst qLoH xhl.
        rewrite tower3_1 in h3qLo |- *. rewrite tower3_0 in hxLo.
        rewrite N.pow_add_r. pose proof (log3Floor_sound (xel + dxh) Hpos). nia.
      + destruct ((xhl <? qLoH) || ((qLoH =? xhl) && (xel <=? qLoE))) eqn:Hord;
          inversion HloP; subst; clear HloP; assumption. }
  set (quP := if qhh =? 0 then if pow3_200 <=? qeh then (2, log3Ceil qeh) else (1, qeh) else (qhh + 1, qeh)).
  destruct quP as [quh que] eqn:HquP.
  assert (hquB : 1 <= quh /\ quh < 11 /\ 3 ^ qVal <= tower3 quh que).
  { destruct (qhh =? 0) eqn:Hq0.
    - apply N.eqb_eq in Hq0. subst qhh. rewrite tower3_0 in hqHi.
      destruct (pow3_200 <=? qeh) eqn:Hge; inversion HquP; subst; clear HquP.
      + repeat split; try lia.
        change 2 with (1 + 1). rewrite tower3_succ, tower3_1.
        apply N.pow_le_mono_r; [lia | eapply N.le_trans; [exact hqHi | apply log3Ceil_sound]].
      + repeat split; try lia. rewrite tower3_1. apply N.pow_le_mono_r; [lia | exact hqHi].
    - apply N.eqb_neq in Hq0. inversion HquP; subst; clear HquP.
      repeat split; try lia. rewrite tower3_succ. apply N.pow_le_mono_r; [lia | exact hqHi]. }
  set (dCeil := log3Ceil (dxh + 1)).
  set (xdP := if xhh =? 0 then (1, log3Ceil (xeh + dxh))
              else if xhh =? 1 then (1, N.max xeh dCeil + 1)
              else (xhh, N.max xeh dCeil + 1)).
  destruct xdP as [xdh xde] eqn:HxdP.
  assert (hxdB : 1 <= xdh /\ xdh < 11 /\ xVal + dxh <= tower3 xdh xde).
  { destruct (xhh =? 0) eqn:Hx0.
    - apply N.eqb_eq in Hx0. subst xhh. inversion HxdP; subst; clear HxdP.
      rewrite tower3_0 in hxHi. rewrite tower3_1.
      repeat split; try lia. eapply N.le_trans; [| apply log3Ceil_sound]; lia.
    - apply N.eqb_neq in Hx0. destruct (xhh =? 1) eqn:Hx1.
      + apply N.eqb_eq in Hx1. subst xhh. inversion HxdP; subst; clear HxdP.
        rewrite !tower3_1 in hxHi |- *.
        repeat split; try lia.
        pose proof (N.le_max_l xeh dCeil) as hm1. pose proof (N.le_max_r xeh dCeil) as hm2.
        pose proof (N.pow_le_mono_r 3 _ _ ltac:(lia) hm1) as h1.
        pose proof (N.pow_le_mono_r 3 _ _ ltac:(lia) hm2) as h2.
        pose proof (log3Ceil_sound (dxh + 1)) as h3. fold dCeil in h3.
        rewrite N.pow_add_r, N.pow_1_r. lia.
      + apply N.eqb_neq in Hx1. inversion HxdP; subst; clear HxdP.
        repeat split; try lia.
        set (m := N.max xeh dCeil) in *.
        pose proof (N.le_max_l xeh dCeil) as hm1. fold m in hm1.
        pose proof (N.le_max_r xeh dCeil) as hm2. fold m in hm2.
        pose proof (tower3_mono_e xdh xeh m hm1) as h1.
        pose proof (log3Ceil_sound (dxh + 1)) as h2. fold dCeil in h2.
        pose proof (N.pow_le_mono_r 3 _ _ ltac:(lia) hm2) as h3.
        pose proof (tower3_step_gap xdh m ltac:(lia)) as hsg. lia. }
  set (hiP :=
    if (quh =? 1) && (xdh =? 1) then (1, que + xde)
    else if towerLeStrictRatio quh que xdh xde 0 then (quh, que + 1)
    else if towerLeStrictRatio xdh xde quh que 0 then (xdh, xde + 1)
    else (N.max quh xdh, N.max que xde + 1)).
  destruct hiP as [hih hie] eqn:HhiP.
  cbn [iv_hl iv_el iv_hh iv_eh]. split; [exact hlo |].
  destruct hquB as [hqu1 [hqu11 hqH]]. destruct hxdB as [hxd1 [hxd11 hxH]].
  assert (hmul : 3 ^ qVal * (xVal + dxh) <= tower3 quh que * tower3 xdh xde) by nia.
  assert (hsq : forall h e, 2 <= h -> tower3 h e * tower3 h e <= tower3 h (e + 1)).
  { intros h e hh.
    set (hp := h - 1). assert (hh' : h = hp + 1) by (unfold hp; lia).
    rewrite hh', !tower3_succ, <- N.pow_add_r.
    apply N.pow_le_mono_r; [lia | pose proof (tower3_mul2_le hp e ltac:(unfold hp; lia)); lia]. }
  set (T0 := fun k : N => (3 ^ 100) ^ k * tower3 9 4500).
  pose proof tierOk_default as hT0. fold T0 in hT0.
  destruct ((quh =? 1) && (xdh =? 1)) eqn:H11.
  - inversion HhiP; subst; clear HhiP.
    apply andb_true_iff in H11. destruct H11 as [H1 H2].
    apply N.eqb_eq in H1. apply N.eqb_eq in H2. subst quh xdh.
    rewrite tower3_1 in hmul |- *. rewrite N.pow_add_r. exact hmul.
  - destruct (towerLeStrictRatio quh que xdh xde 0) eqn:Hcmp1.
    + injection HhiP as Hhih Hhie; subst hih hie.
      pose proof (towerLeStrictRatio_sound T0 hT0 quh que xdh xde 0 Hcmp1) as hdom.
      unfold scaleVal in hdom.
      replace (quh =? 11) with false in hdom by (symmetry; apply N.eqb_neq; lia).
      replace (xdh =? 11) with false in hdom by (symmetry; apply N.eqb_neq; lia).
      rewrite N.pow_0_r, N.mul_1_l in hdom.
      assert (hq2 : 2 <= quh).
      { destruct (N.le_gt_cases 2 quh) as [? | hlt2]; [assumption |].
        assert (hq1 : quh = 1) by lia. subst quh.
        assert (hx2 : 2 <= xdh) by (apply andb_false_iff in H11; destruct H11 as [H11 | H11]; [discriminate | apply N.eqb_neq in H11; lia]).
        unfold towerLeStrictRatio in Hcmp1.
        replace (xdh =? 0) with false in Hcmp1 by (symmetry; apply N.eqb_neq; lia).
        replace (xdh =? 11) with false in Hcmp1 by (symmetry; apply N.eqb_neq; lia).
        replace (1 <? xdh) with true in Hcmp1 by (symmetry; apply N.ltb_lt; lia).
        discriminate. }
      eapply N.le_trans; [exact hmul | eapply N.le_trans; [| apply (hsq quh que hq2)]; nia].
    + destruct (towerLeStrictRatio xdh xde quh que 0) eqn:Hcmp2.
      * injection HhiP as Hhih Hhie; subst hih hie.
        pose proof (towerLeStrictRatio_sound T0 hT0 xdh xde quh que 0 Hcmp2) as hdom.
        unfold scaleVal in hdom.
        replace (quh =? 11) with false in hdom by (symmetry; apply N.eqb_neq; lia).
        replace (xdh =? 11) with false in hdom by (symmetry; apply N.eqb_neq; lia).
        rewrite N.pow_0_r, N.mul_1_l in hdom.
        assert (hx2 : 2 <= xdh).
        { destruct (N.le_gt_cases 2 xdh) as [? | hlt2]; [assumption |].
          assert (hxd1_eq : xdh = 1) by lia. subst xdh.
          assert (hq2 : 2 <= quh) by (apply andb_false_iff in H11; destruct H11 as [H11 | H11]; [apply N.eqb_neq in H11; lia | discriminate]).
          unfold towerLeStrictRatio in Hcmp2.
          replace (quh =? 0) with false in Hcmp2 by (symmetry; apply N.eqb_neq; lia).
          replace (quh =? 11) with false in Hcmp2 by (symmetry; apply N.eqb_neq; lia).
          replace (1 <? quh) with true in Hcmp2 by (symmetry; apply N.ltb_lt; lia).
          discriminate. }
        eapply N.le_trans; [exact hmul | eapply N.le_trans; [| apply (hsq xdh xde hx2)]; nia].
      * injection HhiP as Hhih Hhie; subst hih hie.
        set (mh := N.max quh xdh) in *. set (me := N.max que xde) in *.
        assert (hmh2 : 2 <= mh).
        { unfold mh. apply andb_false_iff in H11. destruct H11 as [H11 | H11]; apply N.eqb_neq in H11; lia. }
        assert (hq_le : tower3 quh que <= tower3 mh me)
          by (eapply N.le_trans; [apply tower3_mono_e; apply N.le_max_l | apply tower3_mono_h; apply N.le_max_l]).
        assert (hx_le : tower3 xdh xde <= tower3 mh me)
          by (eapply N.le_trans; [apply tower3_mono_e; apply N.le_max_r | apply tower3_mono_h; apply N.le_max_r]).
        eapply N.le_trans; [exact hmul | eapply N.le_trans; [| apply (hsq mh me hmh2)]; nia].
Qed.

(* -------------------------------------------------------------------------- *)
(* 2A.4. {2,3,5}-Adic Modular Arithmetic (`powMod`, `carmichael25`, `invMod25`)*)
(* -------------------------------------------------------------------------- *)

Lemma pow_mod_eq (a b m : N) : (a mod m) ^ b mod m = a ^ b mod m.
Proof.
  destruct (N.eq_dec m 0) as [-> | hm].
  - destruct (N.eq_dec b 0) as [-> | hb]; [reflexivity |].
    rewrite !N.mod_0_r. reflexivity.
  - induction b using N.peano_ind; [reflexivity |].
    rewrite !N.pow_succ_r', N.Div0.mul_mod, IHb, N.Div0.mod_mod, <- N.Div0.mul_mod.
    reflexivity.
Qed.

Lemma pow_one_mod_of_one_mod {a k m : N} (h : a mod m = 1 mod m) :
  a ^ k mod m = 1 mod m.
Proof.
  destruct (N.eq_dec m 0) as [-> | hm]; [rewrite !N.mod_0_r in *; rewrite h; rewrite N.pow_1_l; reflexivity |].
  induction k using N.peano_ind; [rewrite N.pow_0_r; reflexivity |].
  rewrite N.pow_succ_r', N.Div0.mul_mod, IHk, h, <- N.Div0.mul_mod, N.mul_1_l.
  reflexivity.
Qed.

Lemma dvd_sub_one_of_mod_eq_one {x m : N} (hx : 1 <= x) (h1 : x mod m = 1 mod m) :
  (m | x - 1).
Proof.
  destruct (N.eq_dec m 0) as [-> | hm0].
  - rewrite !N.mod_0_r in h1. subst x. exists 0. lia.
  - destruct (N.eq_dec m 1) as [-> | hm1]; [exists (x - 1); lia |].
    rewrite (N.mod_small 1 m ltac:(lia)) in h1.
    pose proof (N.div_mod x m hm0) as hdm.
    exists (x / m). lia.
Qed.

Lemma gcd_mul_right_1 (a b c : N) (hab : N.gcd a b = 1) (hac : N.gcd a c = 1) :
  N.gcd a (b * c) = 1.
Proof.
  set (g := N.gcd a (b * c)).
  assert (hga : (g | a)) by apply N.gcd_divide_l.
  assert (hgbc : (g | b * c)) by apply N.gcd_divide_r.
  assert (hg1 : N.gcd g b = 1).
  { assert (hd1 : (N.gcd g b | 1)).
    { rewrite <- hab. apply N.gcd_greatest;
      [eapply N.divide_trans; [apply N.gcd_divide_l | exact hga] | apply N.gcd_divide_r]. }
    destruct hd1 as [k hk]. destruct k as [| [| |]]; lia. }
  assert (hgc : (g | c)) by (apply (N.gauss g b c hgbc hg1)).
  pose proof (N.gcd_greatest a c g hga hgc) as hg_le. rewrite hac in hg_le.
  destruct hg_le as [k hk]. unfold g in hk. destruct k as [| [| |]]; lia.
Qed.

Lemma gcd_pow_right_1 (a b k : N) (hab : N.gcd a b = 1) : N.gcd a (b ^ k) = 1.
Proof.
  induction k using N.peano_ind; [rewrite N.pow_0_r; pose proof (N.gcd_divide_r a 1) as [q hq]; destruct q as [| [| |]]; lia |].
  rewrite N.pow_succ_r'. apply gcd_mul_right_1; assumption.
Qed.

Lemma gcd_pow_both_1 (a b j k : N) (hab : N.gcd a b = 1) : N.gcd (a ^ j) (b ^ k) = 1.
Proof.
  apply gcd_pow_right_1. rewrite N.gcd_comm. apply gcd_pow_right_1.
  rewrite N.gcd_comm. exact hab.
Qed.

Lemma mul_dvd_of_coprime {x m1 m2 : N} (hcop : N.gcd m1 m2 = 1)
    (h1 : (m1 | x)) (h2 : (m2 | x)) : (m1 * m2 | x).
Proof.
  destruct h1 as [k1 hk1]. subst x.
  assert (hm2 : (m2 | k1)).
  { apply (N.gauss m2 m1 k1); [rewrite N.mul_comm; exact h2 | rewrite N.gcd_comm; exact hcop]. }
  destruct hm2 as [k2 hk2]. subst k1. exists k2. lia.
Qed.

Lemma mod_eq_one_mul_of_coprime {x m1 m2 : N} (hcop : N.gcd m1 m2 = 1)
    (h1 : x mod m1 = 1 mod m1) (h2 : x mod m2 = 1 mod m2) (hx : 1 <= x) :
  x mod (m1 * m2) = 1 mod (m1 * m2).
Proof.
  destruct (N.eq_dec (m1 * m2) 0) as [hm0 | hm0].
  - destruct (N.eq_mul_0 m1 m2) as [himp _]. destruct (himp hm0) as [h0 | h0];
      rewrite hm0, !N.mod_0_r; [rewrite h0, !N.mod_0_r in h1; exact h1 | rewrite h0, !N.mod_0_r in h2; exact h2].
  - pose proof (mul_dvd_of_coprime hcop (dvd_sub_one_of_mod_eq_one hx h1) (dvd_sub_one_of_mod_eq_one hx h2)) as [t ht].
    replace x with (1 + t * (m1 * m2)) by (clear -hx ht; lia).
    rewrite N.Div0.mod_add. reflexivity.
Qed.

Lemma powModPos_sound (m : N) (hm : 1 < m) :
  forall (exp : positive) (base acc : N),
    powModPos base exp m acc = (acc * base ^ Npos exp) mod m.
Proof.
  induction exp as [exp' IH | exp' IH |]; intros base acc.
  - cbn [powModPos]. rewrite IH.
    replace (Npos exp'~1) with (1 + 2 * Npos exp') by lia.
    rewrite N.pow_add_r, N.pow_1_r, N.pow_mul_r.
    rewrite N.Div0.mul_mod, N.Div0.mod_mod, pow_mod_eq, <- N.Div0.mul_mod.
    replace (base * base) with (base ^ 2) by (change 2 with (1 + 1); rewrite N.pow_add_r, N.pow_1_r; lia).
    f_equal. ring.
  - cbn [powModPos]. rewrite IH.
    replace (Npos exp'~0) with (2 * Npos exp') by lia.
    rewrite N.pow_mul_r.
    rewrite N.Div0.mul_mod, pow_mod_eq, <- N.Div0.mul_mod.
    replace (base * base) with (base ^ 2) by (change 2 with (1 + 1); rewrite N.pow_add_r, N.pow_1_r; lia).
    reflexivity.
  - cbn [powModPos]. change (Npos 1) with 1. rewrite N.pow_1_r. reflexivity.
Qed.

Lemma powMod_sound (base exp m : N) (hm : 1 < m) :
  powMod base exp m = base ^ exp mod m.
Proof.
  unfold powMod.
  replace (m <=? 1) with false by (symmetry; apply N.leb_gt; lia).
  destruct exp as [| p].
  - rewrite N.pow_0_r, N.mod_small by lia. reflexivity.
  - rewrite powModPos_sound by exact hm. rewrite N.mul_1_l, pow_mod_eq. reflexivity.
Qed.

Lemma split3Pos_sound (p : positive) :
  forall m p3 b p3' b' m25,
    p3 = 3 ^ b ->
    split3Pos p m p3 b = (p3', b', m25) ->
    p3' = 3 ^ b' /\ p3 * m = p3' * m25.
Proof.
  induction p as [p' IH | p' IH |]; intros m p3 b p3' b' m25 hp3 h;
    cbn [split3Pos] in h;
    destruct ((0 <? m) && (m mod 3 =? 0)) eqn:Hc.
  - apply andb_true_iff in Hc. destruct Hc as [Hm0 Hm3].
    apply N.ltb_lt in Hm0. apply N.eqb_eq in Hm3.
    destruct (IH (m / 3) (p3 * 3) (b + 1) p3' b' m25 ltac:(rewrite hp3, N.pow_add_r, N.pow_1_r; reflexivity) h) as [h1 h2].
    split; [exact h1 |].
    pose proof (N.div_mod m 3 ltac:(lia)) as hdm. nia.
  - inversion h; subst; split; reflexivity.
  - apply andb_true_iff in Hc. destruct Hc as [Hm0 Hm3].
    apply N.ltb_lt in Hm0. apply N.eqb_eq in Hm3.
    destruct (IH (m / 3) (p3 * 3) (b + 1) p3' b' m25 ltac:(rewrite hp3, N.pow_add_r, N.pow_1_r; reflexivity) h) as [h1 h2].
    split; [exact h1 |].
    pose proof (N.div_mod m 3 ltac:(lia)) as hdm. nia.
  - inversion h; subst; split; reflexivity.
  - apply andb_true_iff in Hc. destruct Hc as [Hm0 Hm3].
    apply N.ltb_lt in Hm0. apply N.eqb_eq in Hm3.
    inversion h; subst. split; [rewrite N.pow_add_r, N.pow_1_r; reflexivity |].
    pose proof (N.div_mod m 3 ltac:(lia)) as hdm. nia.
  - inversion h; subst; split; reflexivity.
Qed.

Lemma split3_sound (m p3 b m25 : N) (h : split3 m = (p3, b, m25)) :
  p3 = 3 ^ b /\ m = p3 * m25.
Proof.
  unfold split3 in h. destruct m as [| p].
  - inversion h; subst. split; [reflexivity | lia].
  - destruct (split3Pos_sound p (Npos p) 1 0 p3 b m25 eq_refl h) as [h1 h2].
    rewrite N.mul_1_l in h2. split; assumption.
Qed.

Lemma N_even_div2 (m : N) (h : negb (N.odd m) = true) : 2 * N.div2 m = m.
Proof. destruct m as [| [p|p|]]; cbn in *; try discriminate; lia. Qed.

Lemma split25Pos_sound (p : positive) :
  forall m a c a' c' rem,
    split25Pos p m a c = (a', c', rem) ->
    2 ^ a * 5 ^ c * m = 2 ^ a' * 5 ^ c' * rem.
Proof.
  induction p as [p' IH | p' IH |]; intros m a c a' c' rem h;
    cbn [split25Pos] in h;
    destruct ((0 <? m) && negb (N.odd m)) eqn:H2.
  - apply andb_true_iff in H2. destruct H2 as [_ Hm2].
    pose proof (N_even_div2 m Hm2) as hdm.
    specialize (IH (N.div2 m) (a + 1) c a' c' rem h).
    rewrite N.pow_add_r, N.pow_1_r in IH. nia.
  - destruct ((0 <? m) && (m mod 5 =? 0)) eqn:H5.
    + apply andb_true_iff in H5. destruct H5 as [_ Hm5]. apply N.eqb_eq in Hm5.
      specialize (IH (m / 5) a (c + 1) a' c' rem h).
      pose proof (N.div_mod m 5 ltac:(lia)) as hdm.
      rewrite N.pow_add_r, N.pow_1_r in IH. nia.
    + inversion h; subst; reflexivity.
  - apply andb_true_iff in H2. destruct H2 as [_ Hm2].
    pose proof (N_even_div2 m Hm2) as hdm.
    specialize (IH (N.div2 m) (a + 1) c a' c' rem h).
    rewrite N.pow_add_r, N.pow_1_r in IH. nia.
  - destruct ((0 <? m) && (m mod 5 =? 0)) eqn:H5.
    + apply andb_true_iff in H5. destruct H5 as [_ Hm5]. apply N.eqb_eq in Hm5.
      specialize (IH (m / 5) a (c + 1) a' c' rem h).
      pose proof (N.div_mod m 5 ltac:(lia)) as hdm.
      rewrite N.pow_add_r, N.pow_1_r in IH. nia.
    + inversion h; subst; reflexivity.
  - apply andb_true_iff in H2. destruct H2 as [_ Hm2].
    pose proof (N_even_div2 m Hm2) as hdm.
    inversion h; subst.
    rewrite N.pow_add_r, N.pow_1_r. nia.
  - destruct ((0 <? m) && (m mod 5 =? 0)) eqn:H5.
    + apply andb_true_iff in H5. destruct H5 as [_ Hm5]. apply N.eqb_eq in Hm5.
      inversion h; subst.
      pose proof (N.div_mod m 5 ltac:(lia)) as hdm.
      rewrite N.pow_add_r, N.pow_1_r. nia.
    + inversion h; subst; reflexivity.
Qed.

Lemma split25_sound (m a c rem : N) (h : split25 m = (a, c, rem)) :
  m = 2 ^ a * 5 ^ c * rem.
Proof.
  unfold split25 in h. destruct m as [| p].
  - inversion h; subst. reflexivity.
  - pose proof (split25Pos_sound p (Npos p) 0 0 a c rem h) as hs.
    rewrite !N.pow_0_r, !N.mul_1_l in hs. exact hs.
Qed.

Lemma three_pow_carmichael2_nat (an : nat) :
  let a := N.of_nat an in
  3 ^ (if a <=? 1 then 1 else if a =? 2 then 2 else 2 ^ (a - 2)) mod 2 ^ a = 1 mod 2 ^ a.
Proof.
  induction an as [| an1 IH]; [reflexivity |].
  destruct an1 as [| an2]; [reflexivity |].
  destruct an2 as [| an3]; [reflexivity |].
  destruct an3 as [| an''].
  - reflexivity.
  - cbn zeta in *.
      set (k := N.of_nat an'').
      replace (N.of_nat (S (S (S (S an''))))) with (k + 4) by (unfold k; lia).
      assert (hk3 : N.of_nat (S (S (S an''))) = k + 3) by (unfold k; lia).
      rewrite hk3 in IH.
      replace (k + 3 <=? 1) with false in IH by (symmetry; apply N.leb_gt; lia).
      replace (k + 3 =? 2) with false in IH by (symmetry; apply N.eqb_neq; lia).
      replace (k + 3 - 2) with (k + 1) in IH by lia.
      replace (k + 4 <=? 1) with false by (symmetry; apply N.leb_gt; lia).
      replace (k + 4 =? 2) with false by (symmetry; apply N.eqb_neq; lia).
      replace (k + 4 - 2) with (k + 2) by lia.
      pose proof (dvd_sub_one_of_mod_eq_one (pow3_pos (2 ^ (k + 1))) IH) as [t ht].
      assert (heq : 3 ^ (2 ^ (k + 1)) = 1 + t * 2 ^ (k + 3)) by (pose proof (pow3_pos (2 ^ (k + 1))); lia).
      assert (hsq : 3 ^ (2 ^ (k + 2)) = (1 + t * 2 ^ (k + 3)) * (1 + t * 2 ^ (k + 3))).
      { replace (k + 2) with ((k + 1) + 1) by lia.
        rewrite N.pow_add_r, N.pow_1_r, N.pow_mul_r, heq.
        change 2 with (1 + 1) at 2. rewrite N.pow_add_r, N.pow_1_r. reflexivity. }
      assert (hp1 : 2 ^ (k + 4) = 2 * 2 ^ (k + 3))
        by (replace (k + 4) with ((k + 3) + 1) by lia; rewrite N.pow_add_r, N.pow_1_r; lia).
      assert (hp2 : 2 ^ (k + 3) = 2 * 2 ^ (k + 2))
        by (replace (k + 3) with ((k + 2) + 1) by lia; rewrite N.pow_add_r, N.pow_1_r; lia).
      assert (hpos4 : 2 ^ (k + 4) <> 0) by (apply N.pow_nonzero; lia).
      rewrite hsq.
      replace ((1 + t * 2 ^ (k + 3)) * (1 + t * 2 ^ (k + 3)))
        with (1 + (t + t * t * 2 ^ (k + 2)) * 2 ^ (k + 4)) by (rewrite hp1, hp2; ring).
      rewrite N.Div0.mod_add. reflexivity.
Qed.

Lemma three_pow_carmichael2 (a : N) :
  3 ^ (if a <=? 1 then 1 else if a =? 2 then 2 else 2 ^ (a - 2)) mod 2 ^ a = 1 mod 2 ^ a.
Proof.
  pose proof (three_pow_carmichael2_nat (N.to_nat a)) as h.
  cbn zeta in h. rewrite N2Nat.id in h. exact h.
Qed.

Lemma three_pow_carmichael5_nat (cn : nat) :
  let c := N.of_nat cn in
  3 ^ (if c =? 0 then 1 else 4 * 5 ^ (c - 1)) mod 5 ^ c = 1 mod 5 ^ c.
Proof.
  induction cn as [| cn1 IH]; [reflexivity |].
  destruct cn1 as [| cn']; [reflexivity |].
  cbn zeta in *.
    set (k := N.of_nat cn').
    replace (N.of_nat (S (S cn'))) with (k + 2) by (unfold k; lia).
    assert (hk1 : N.of_nat (S cn') = k + 1) by (unfold k; lia).
    rewrite hk1 in IH.
    replace (k + 1 =? 0) with false in IH by (symmetry; apply N.eqb_neq; lia).
    replace (k + 1 - 1) with k in IH by lia.
    replace (k + 2 =? 0) with false by (symmetry; apply N.eqb_neq; lia).
    replace (k + 2 - 1) with (k + 1) by lia.
    pose proof (dvd_sub_one_of_mod_eq_one (pow3_pos (4 * 5 ^ k)) IH) as [t ht].
    assert (heq : 3 ^ (4 * 5 ^ k) = 1 + t * 5 ^ (k + 1)) by (pose proof (pow3_pos (4 * 5 ^ k)); lia).
    set (P := 5 ^ (k + 1)).
    assert (h5 : 3 ^ (4 * P) = (1 + t * P) ^ 5).
    { unfold P at 1. replace (4 * 5 ^ (k + 1)) with ((4 * 5 ^ k) * 5) by (rewrite N.pow_add_r, N.pow_1_r; lia).
      rewrite N.pow_mul_r, heq. reflexivity. }
    assert (hp2 : 5 ^ (k + 2) = 5 * P)
      by (unfold P; replace (k + 2) with ((k + 1) + 1) by lia; rewrite N.pow_add_r, N.pow_1_r; lia).
    assert (hp1 : P = 5 * 5 ^ k) by (unfold P; rewrite N.pow_add_r, N.pow_1_r; lia).
    assert (hpos5 : 5 ^ (k + 2) <> 0) by (apply N.pow_nonzero; lia).
    rewrite h5.
    assert (hexp5 : forall u : N, (1 + u) ^ 5 = 1 + 5 * u + 10 * u * u + 10 * u * u * u + 5 * u * u * u * u + u * u * u * u * u).
    { intro u. change 5 with (1 + (1 + (1 + (1 + 1)))). rewrite !N.pow_add_r, !N.pow_1_r. ring. }
    rewrite hexp5.
    assert (hdiv5 : (5 ^ (k + 2) | 5 * (t * P) + 10 * (t * P) * (t * P) +
      10 * (t * P) * (t * P) * (t * P) + 5 * (t * P) * (t * P) * (t * P) * (t * P) +
      (t * P) * (t * P) * (t * P) * (t * P) * (t * P))).
    { exists (t + 2 * t * t * P + 2 * t * t * t * P * P + t * t * t * t * P * P * P +
              t * t * t * t * t * 5 ^ k * P * P * P).
      rewrite hp2, hp1. ring. }
    destruct hdiv5 as [q hq].
    replace (1 + 5 * (t * P) + 10 * (t * P) * (t * P) + 10 * (t * P) * (t * P) * (t * P) +
             5 * (t * P) * (t * P) * (t * P) * (t * P) + (t * P) * (t * P) * (t * P) * (t * P) * (t * P))
      with (1 + q * 5 ^ (k + 2)) by (rewrite <- hq; ring).
    rewrite N.Div0.mod_add. reflexivity.
Qed.

Lemma three_pow_carmichael5 (c : N) :
  3 ^ (if c =? 0 then 1 else 4 * 5 ^ (c - 1)) mod 5 ^ c = 1 mod 5 ^ c.
Proof.
  pose proof (three_pow_carmichael5_nat (N.to_nat c)) as h.
  cbn zeta in h. rewrite N2Nat.id in h. exact h.
Qed.

Lemma pow_pos_base (b e : N) (hb : 1 <= b) : 1 <= b ^ e.
Proof.
  pose proof (N.pow_nonzero b e ltac:(lia)). lia.
Qed.

Lemma carmichael25_sound (m25 lam : N) (h : carmichael25 m25 = Some lam) :
  0 < lam /\ 0 < m25 /\ N.gcd 3 m25 = 1 /\ 3 ^ lam mod m25 = 1 mod m25.
Proof.
  unfold carmichael25 in h.
  destruct (split25 m25) as [[a c] rem] eqn:Hsp.
  destruct (rem =? 1) eqn:Hrem; [| discriminate].
  apply N.eqb_eq in Hrem. subst rem.
  set (l2 := if a <=? 1 then 1 else if a =? 2 then 2 else 2 ^ (a - 2)) in *.
  set (l5 := if c =? 0 then 1 else 4 * 5 ^ (c - 1)) in *.
  cbn [negb] in h. injection h as <-.
  pose proof (split25_sound m25 a c 1 Hsp) as hm_eq. rewrite N.mul_1_r in hm_eq.
  assert (hl2_pos : 0 < l2).
  { unfold l2. destruct (a <=? 1); [lia | destruct (a =? 2); [lia | pose proof (pow_pos_base 2 (a - 2) ltac:(lia)); lia]]. }
  assert (hl5_pos : 0 < l5).
  { unfold l5. destruct (c =? 0); [lia | pose proof (pow_pos_base 5 (c - 1) ltac:(lia)); lia]. }
  assert (hlam_pos : 0 < N.lcm l2 l5).
  { destruct (N.eq_dec (N.lcm l2 l5) 0) as [heq | hne]; [| lia].
    apply N.lcm_eq_0 in heq. lia. }
  assert (hm_pos : 0 < m25).
  { rewrite hm_eq. pose proof (pow_pos_base 2 a ltac:(lia)). pose proof (pow_pos_base 5 c ltac:(lia)). nia. }
  assert (hcop32 : N.gcd 3 (2 ^ a) = 1) by (apply gcd_pow_right_1; reflexivity).
  assert (hcop35 : N.gcd 3 (5 ^ c) = 1) by (apply gcd_pow_right_1; reflexivity).
  assert (hcop25 : N.gcd (2 ^ a) (5 ^ c) = 1) by (apply gcd_pow_both_1; reflexivity).
  repeat split; [exact hlam_pos | exact hm_pos | rewrite hm_eq; apply gcd_mul_right_1; assumption |].
  rewrite hm_eq.
  apply mod_eq_one_mul_of_coprime; [exact hcop25 | | | apply pow3_pos].
  - destruct (N.divide_lcm_l l2 l5) as [k hk].
    rewrite hk, N.mul_comm, N.pow_mul_r.
    apply pow_one_mod_of_one_mod. exact (three_pow_carmichael2 a).
  - destruct (N.divide_lcm_r l2 l5) as [k hk].
    rewrite hk, N.mul_comm, N.pow_mul_r.
    apply pow_one_mod_of_one_mod. exact (three_pow_carmichael5 c).
Qed.

Lemma carmichael25_ab_sound (a c : N) :
  let l2 := if a <=? 1 then 1 else if a =? 2 then 2 else N.shiftl 1 (a - 2) in
  let l5 := if c =? 0 then 1 else 4 * 5 ^ (c - 1) in
  let lam := N.lcm l2 l5 in
  0 < lam /\ 0 < 2 ^ a * 5 ^ c /\ 3 ^ lam mod (2 ^ a * 5 ^ c) = 1 mod (2 ^ a * 5 ^ c).
Proof.
  intros l2 l5 lam.
  assert (hl2_eq : l2 = (if a <=? 1 then 1 else if a =? 2 then 2 else 2 ^ (a - 2))).
  { unfold l2. destruct (a <=? 1); [reflexivity |]. destruct (a =? 2); [reflexivity |].
    rewrite N.shiftl_mul_pow2, N.mul_1_l. reflexivity. }
  assert (hl2_pos : 0 < l2).
  { rewrite hl2_eq. destruct (a <=? 1); [lia | destruct (a =? 2); [lia | pose proof (pow_pos_base 2 (a - 2) ltac:(lia)); lia]]. }
  assert (hl5_pos : 0 < l5).
  { unfold l5. destruct (c =? 0); [lia | pose proof (pow_pos_base 5 (c - 1) ltac:(lia)); lia]. }
  assert (hlam_pos : 0 < lam).
  { unfold lam. destruct (N.eq_dec (N.lcm l2 l5) 0) as [heq | hne]; [| lia].
    apply N.lcm_eq_0 in heq. lia. }
  assert (hm_pos : 0 < 2 ^ a * 5 ^ c).
  { pose proof (pow_pos_base 2 a ltac:(lia)). pose proof (pow_pos_base 5 c ltac:(lia)). nia. }
  assert (hcop25 : N.gcd (2 ^ a) (5 ^ c) = 1) by (apply gcd_pow_both_1; reflexivity).
  split; [exact hlam_pos | split; [exact hm_pos |]].
  apply mod_eq_one_mul_of_coprime; [exact hcop25 | | | apply pow3_pos].
  - destruct (N.divide_lcm_l l2 l5) as [k hk].
    unfold lam. rewrite hk, N.mul_comm, N.pow_mul_r, hl2_eq.
    apply pow_one_mod_of_one_mod. exact (three_pow_carmichael2 a).
  - destruct (N.divide_lcm_r l2 l5) as [k hk].
    unfold lam. rewrite hk, N.mul_comm, N.pow_mul_r.
    apply pow_one_mod_of_one_mod. exact (three_pow_carmichael5 c).
Qed.

Lemma posModPow2_sound (a : nat) :
  forall p, posModPow2 a p = Npos p mod 2 ^ N.of_nat a.
Proof.
  induction a as [| a IH]; intro p.
  - cbn [posModPow2 N.of_nat]. rewrite N.pow_0_r, N.mod_1_r. reflexivity.
  - cbn [posModPow2]. rewrite Nat2N.inj_succ, N.pow_succ_r'.
    pose proof (pow_pos_base 2 (N.of_nat a) ltac:(lia)) as hpa.
    destruct p as [p' | p' |].
    + rewrite N.succ_double_spec, IH.
      pose proof (N.div_mod (Npos p') (2 ^ N.of_nat a) ltac:(lia)) as hdm.
      pose proof (N.mod_lt (Npos p') (2 ^ N.of_nat a) ltac:(lia)) as hlt.
      assert (hxI : Npos p'~1 = 2 * Npos p' + 1) by lia.
      assert (hpos : Npos p'~1 = 2 * (Npos p' mod 2 ^ N.of_nat a) + 1 + (Npos p' / 2 ^ N.of_nat a) * (2 * 2 ^ N.of_nat a)) by nia.
      rewrite hpos, N.Div0.mod_add, (N.mod_small (2 * _ + 1)) by lia. reflexivity.
    + rewrite N.double_spec, IH.
      assert (hxO : Npos p'~0 = 2 * Npos p') by lia.
      rewrite hxO, N.Div0.mul_mod_distr_l. reflexivity.
    + rewrite N.mod_small; [reflexivity | lia].
Qed.

Lemma modPow2_sound (a : nat) (x : N) : modPow2 a x = x mod 2 ^ N.of_nat a.
Proof.
  destruct x as [| p]; [cbn [modPow2]; rewrite N.Div0.mod_0_l; reflexivity | exact (posModPow2_sound a p)].
Qed.

Lemma powMod2Pos_sound (a : nat) :
  forall (exp : positive) (base acc : N),
    powMod2Pos a base exp acc = (acc * base ^ Npos exp) mod 2 ^ N.of_nat a.
Proof.
  induction exp as [exp' IH | exp' IH |]; intros base acc; cbn [powMod2Pos].
  - rewrite IH, !modPow2_sound.
    replace (Npos exp'~1) with (1 + 2 * Npos exp') by lia.
    rewrite N.pow_add_r, N.pow_1_r, N.pow_mul_r.
    rewrite N.Div0.mul_mod, N.Div0.mod_mod, pow_mod_eq, <- N.Div0.mul_mod.
    replace (base * base) with (base ^ 2) by (change 2 with (1 + 1); rewrite N.pow_add_r, N.pow_1_r; lia).
    f_equal. ring.
  - rewrite IH, modPow2_sound.
    replace (Npos exp'~0) with (2 * Npos exp') by lia.
    rewrite N.pow_mul_r.
    rewrite N.Div0.mul_mod, pow_mod_eq, <- N.Div0.mul_mod.
    replace (base * base) with (base ^ 2) by (change 2 with (1 + 1); rewrite N.pow_add_r, N.pow_1_r; lia).
    reflexivity.
  - rewrite modPow2_sound. change (Npos 1) with 1. rewrite N.pow_1_r. reflexivity.
Qed.

Lemma powMod2_sound (a : nat) (base exp : N) :
  powMod2 a base exp = base ^ exp mod 2 ^ N.of_nat a.
Proof.
  destruct a as [| a']; cbn [powMod2].
  - cbn [N.of_nat]. rewrite N.pow_0_r, N.mod_1_r. reflexivity.
  - destruct exp as [| p].
    + rewrite N.pow_0_r, Nat2N.inj_succ, N.pow_succ_r'.
      pose proof (pow_pos_base 2 (N.of_nat a') ltac:(lia)).
      rewrite N.mod_small by lia. reflexivity.
    + rewrite powMod2Pos_sound, modPow2_sound, N.mul_1_l, pow_mod_eq. reflexivity.
Qed.

Lemma dvd_sub_of_mod_eq {x y m : N} (hxy : x <= y) (hm : 0 < m) (h : x mod m = y mod m) :
  (m | y - x).
Proof.
  pose proof (N.div_mod x m ltac:(lia)) as hdx.
  pose proof (N.div_mod y m ltac:(lia)) as hdy.
  exists (y / m - x / m). nia.
Qed.

Lemma mod_eq_mul_of_coprime {x y m1 m2 : N} (hcop : N.gcd m1 m2 = 1)
    (hm1 : 0 < m1) (hm2 : 0 < m2)
    (h1 : x mod m1 = y mod m1) (h2 : x mod m2 = y mod m2) :
  x mod (m1 * m2) = y mod (m1 * m2).
Proof.
  destruct (N.le_ge_cases x y) as [hle | hge].
  - destruct (mul_dvd_of_coprime hcop (dvd_sub_of_mod_eq hle hm1 h1) (dvd_sub_of_mod_eq hle hm2 h2)) as [t ht].
    replace y with (x + t * (m1 * m2)) by lia.
    rewrite N.Div0.mod_add. reflexivity.
  - destruct (mul_dvd_of_coprime hcop (dvd_sub_of_mod_eq hge hm1 (eq_sym h1)) (dvd_sub_of_mod_eq hge hm2 (eq_sym h2))) as [t ht].
    replace x with (y + t * (m1 * m2)) by lia.
    rewrite N.Div0.mod_add. reflexivity.
Qed.

Lemma crt25Opt_sound (a c r2 r5 res : N)
    (hr2 : r2 < 2 ^ a) (hr5 : r5 < 5 ^ c)
    (h : crt25Opt a c r2 r5 = Some res) :
  res < 2 ^ a * 5 ^ c /\ res mod 2 ^ a = r2 /\ res mod 5 ^ c = r5.
Proof.
  unfold crt25Opt in h.
  destruct (c =? 0) eqn:Hc0.
  - apply N.eqb_eq in Hc0. subst c. injection h as <-.
    rewrite N.pow_0_r in hr5. rewrite N.pow_0_r, N.mul_1_r, N.mod_1_r.
    repeat split; [exact hr2 | apply N.mod_small; exact hr2 | lia].
  - apply N.eqb_neq in Hc0.
    destruct (a =? 0) eqn:Ha0.
    + apply N.eqb_eq in Ha0. subst a. injection h as <-.
      rewrite N.pow_0_r in hr2. rewrite N.pow_0_r, N.mul_1_l, N.mod_1_r.
      repeat split; [exact hr5 | lia | apply N.mod_small; exact hr5].
    + apply N.eqb_neq in Ha0.
      set (p5 := 5 ^ c) in *.
      assert (hp5 : 1 < p5).
      { unfold p5. replace c with (1 + (c - 1)) by lia.
        rewrite N.pow_add_r, N.pow_1_r. pose proof (pow_pos_base 5 (c - 1) ltac:(lia)). lia. }
      set (p2_mod5 := powMod 2 a p5) in *.
      set (inv2 := powMod p2_mod5 (4 * 5 ^ (c - 1) - 1) p5) in *.
      destruct ((p2_mod5 * inv2) mod p5 =? 1) eqn:Hinv; [| discriminate].
      apply N.eqb_eq in Hinv. injection h as <-.
      set (r2_m5 := r2 mod p5) in *.
      set (diff := if r2_m5 <=? r5 then r5 - r2_m5 else r5 + p5 - r2_m5) in *.
      set (k := (diff * inv2) mod p5) in *.
      rewrite N.shiftl_mul_pow2.
      assert (hk_lt : k < p5) by (unfold k; apply N.mod_lt; lia).
      assert (hp2_eq : p2_mod5 = 2 ^ a mod p5) by (unfold p2_mod5; apply powMod_sound; exact hp5).
      repeat split.
      * generalize (2 ^ a) p5 k hr2 hk_lt. clear. nia.
      * rewrite N.Div0.mod_add, N.mod_small by exact hr2. reflexivity.
      * rewrite N.Div0.add_mod.
        rewrite (N.Div0.mul_mod k (2 ^ a) p5), <- hp2_eq.
        unfold k. rewrite N.Div0.mod_mod, N.Div0.mul_mod_idemp_l.
        replace (diff * inv2 * p2_mod5) with (diff * (p2_mod5 * inv2)) by ring.
        rewrite <- N.Div0.mul_mod_idemp_r, Hinv, N.mul_1_r.
        rewrite N.Div0.add_mod_idemp_r.
        fold r2_m5.
        assert (hr2m_lt : r2_m5 < p5) by (unfold r2_m5; apply N.mod_lt; lia).
        unfold diff. destruct (r2_m5 <=? r5) eqn:Hle.
        -- apply N.leb_le in Hle.
           replace (r2_m5 + (r5 - r2_m5)) with r5 by (clear -Hle; lia).
           apply N.mod_small. exact hr5.
        -- apply N.leb_gt in Hle.
           replace (r2_m5 + (r5 + p5 - r2_m5)) with (r5 + 1 * p5) by (clear -Hle hr2m_lt; lia).
           rewrite N.Div0.mod_add, N.mod_small by exact hr5. reflexivity.
Qed.

Lemma mod25Opt_sound (a c x res : N) (h : mod25Opt a c x = Some res) :
  res = x mod (2 ^ a * 5 ^ c).
Proof.
  unfold mod25Opt in h. rewrite modPow2_sound, N2Nat.id in h.
  pose proof (pow_pos_base 2 a ltac:(lia)) as hp2.
  pose proof (pow_pos_base 5 c ltac:(lia)) as hp5.
  destruct (c =? 0) eqn:Hc0.
  - apply N.eqb_eq in Hc0. subst c. injection h as <-.
    rewrite N.pow_0_r, N.mul_1_r. reflexivity.
  - destruct (crt25Opt_sound a c (x mod 2 ^ a) (x mod 5 ^ c) res
                (N.mod_lt x (2 ^ a) ltac:(lia)) (N.mod_lt x (5 ^ c) ltac:(lia)) h) as [hlt [h2 h5]].
    assert (hcop : N.gcd (2 ^ a) (5 ^ c) = 1) by (apply gcd_pow_both_1; reflexivity).
    rewrite <- (N.mod_small res (2 ^ a * 5 ^ c) hlt).
    exact (mod_eq_mul_of_coprime hcop ltac:(lia) ltac:(lia) h2 h5).
Qed.

Lemma powMod25Opt_sound (a c base exp res : N) (h : powMod25Opt a c base exp = Some res) :
  res = base ^ exp mod (2 ^ a * 5 ^ c).
Proof.
  unfold powMod25Opt in h. rewrite powMod2_sound, N2Nat.id in h.
  pose proof (pow_pos_base 2 a ltac:(lia)) as hp2.
  pose proof (pow_pos_base 5 c ltac:(lia)) as hp5.
  destruct (c =? 0) eqn:Hc0.
  - apply N.eqb_eq in Hc0. subst c. injection h as <-.
    rewrite N.pow_0_r, N.mul_1_r. reflexivity.
  - apply N.eqb_neq in Hc0.
    assert (hp5_gt1 : 1 < 5 ^ c).
    { replace c with (1 + (c - 1)) by lia. rewrite N.pow_add_r, N.pow_1_r.
      pose proof (pow_pos_base 5 (c - 1) ltac:(lia)). lia. }
    rewrite powMod_sound in h by exact hp5_gt1.
    destruct (crt25Opt_sound a c (base ^ exp mod 2 ^ a) (base ^ exp mod 5 ^ c) res
                (N.mod_lt _ (2 ^ a) ltac:(lia)) (N.mod_lt _ (5 ^ c) ltac:(lia)) h) as [hlt [h2 h5]].
    assert (hcop : N.gcd (2 ^ a) (5 ^ c) = 1) by (apply gcd_pow_both_1; reflexivity).
    rewrite <- (N.mod_small res (2 ^ a * 5 ^ c) hlt).
    exact (mod_eq_mul_of_coprime hcop ltac:(lia) ltac:(lia) h2 h5).
Qed.

Lemma henselInv2_lt (s a : nat) :
  forall u x, x < 2 ^ N.of_nat a -> henselInv2 s a u x < 2 ^ N.of_nat a.
Proof.
  induction s as [| s IH]; intros u x hx; [exact hx |].
  cbn [henselInv2]. apply IH. rewrite modPow2_sound.
  apply N.mod_lt. pose proof (pow_pos_base 2 (N.of_nat a) ltac:(lia)). lia.
Qed.

Lemma invMod25Fast_sound (p3 a c invp : N) (hm : 1 < 2 ^ a * 5 ^ c)
    (h : invMod25Fast p3 a c = Some invp) :
  (p3 * invp) mod (2 ^ a * 5 ^ c) = 1.
Proof.
  unfold invMod25Fast in h.
  pose proof (pow_pos_base 2 a ltac:(lia)) as hp2.
  pose proof (pow_pos_base 5 c ltac:(lia)) as hp5.
  set (an := N.to_nat a) in *.
  set (r2 := if a =? 0 then 0 else henselInv2 9%nat an (modPow2 an p3) 1) in *.
  destruct ((a =? 0) || (modPow2 an (p3 * r2) =? 1)) eqn:Hok2; [| discriminate].
  assert (hr2_mod : (p3 * r2) mod 2 ^ a = 1 mod 2 ^ a).
  { apply orb_true_iff in Hok2. destruct Hok2 as [Ha0 | H1].
    - apply N.eqb_eq in Ha0. subst a. rewrite N.pow_0_r, !N.mod_1_r. reflexivity.
    - apply N.eqb_eq in H1. rewrite modPow2_sound in H1. unfold an in H1. rewrite N2Nat.id in H1.
      destruct (N.eq_dec a 0) as [-> | hane]; [rewrite N.pow_0_r, !N.mod_1_r; reflexivity |].
      assert (hp2_gt1 : 1 < 2 ^ a).
      { replace a with (1 + (a - 1)) by lia. rewrite N.pow_add_r, N.pow_1_r.
        pose proof (pow_pos_base 2 (a - 1) ltac:(lia)). lia. }
      rewrite (N.mod_small 1) by exact hp2_gt1. exact H1. }
  assert (hr2_lt : r2 < 2 ^ a).
  { unfold r2. destruct (a =? 0) eqn:Ha0; [lia |].
    apply N.eqb_neq in Ha0.
    assert (hp2_gt1 : 1 < 2 ^ N.of_nat an).
    { unfold an. rewrite N2Nat.id. replace a with (1 + (a - 1)) by lia.
      rewrite N.pow_add_r, N.pow_1_r. pose proof (pow_pos_base 2 (a - 1) ltac:(lia)). lia. }
    pose proof (henselInv2_lt 9%nat an (modPow2 an p3) 1 hp2_gt1) as hlt.
    unfold an in hlt. rewrite N2Nat.id in hlt. exact hlt. }
  destruct (c =? 0) eqn:Hc0.
  - apply N.eqb_eq in Hc0. subst c. injection h as <-.
    rewrite N.pow_0_r, N.mul_1_r in hm |- *.
    rewrite hr2_mod, (N.mod_small 1) by exact hm. reflexivity.
  - apply N.eqb_neq in Hc0.
    assert (hp5_gt1 : 1 < 5 ^ c).
    { replace c with (1 + (c - 1)) by lia. rewrite N.pow_add_r, N.pow_1_r.
      pose proof (pow_pos_base 5 (c - 1) ltac:(lia)). lia. }
    set (r5 := powMod p3 (4 * 5 ^ (c - 1) - 1) (5 ^ c)) in *.
    destruct (((p3 mod 5 ^ c) * r5) mod 5 ^ c =? 1) eqn:Hok5; [| discriminate].
    apply N.eqb_eq in Hok5. rewrite N.Div0.mul_mod_idemp_l in Hok5.
    assert (hr5_lt : r5 < 5 ^ c) by (unfold r5; rewrite powMod_sound by exact hp5_gt1; apply N.mod_lt; lia).
    destruct (crt25Opt_sound a c r2 r5 invp hr2_lt hr5_lt h) as [_ [h2 h5]].
    assert (hcop : N.gcd (2 ^ a) (5 ^ c) = 1) by (apply gcd_pow_both_1; reflexivity).
    assert (hm2 : (p3 * invp) mod 2 ^ a = 1 mod 2 ^ a).
    { rewrite <- N.Div0.mul_mod_idemp_r, h2. exact hr2_mod. }
    assert (hm5 : (p3 * invp) mod 5 ^ c = 1 mod 5 ^ c).
    { rewrite <- N.Div0.mul_mod_idemp_r, h5, Hok5, (N.mod_small 1) by exact hp5_gt1. reflexivity. }
    rewrite <- (N.mod_small 1 (2 ^ a * 5 ^ c) hm).
    exact (mod_eq_mul_of_coprime hcop ltac:(lia) ltac:(lia) hm2 hm5).
Qed.

(* -------------------------------------------------------------------------- *)
(* 2A.5. DefTable Trie Lemmas                                                 *)
(* -------------------------------------------------------------------------- *)

Lemma dtLookupPos_insertPos_eq (p : positive) (sd : SymDef) :
  forall t, dtLookupPos p (dtInsertPos p sd t) = Some sd.
Proof.
  induction p as [p' IH | p' IH |]; intros [| l v r]; cbn; try reflexivity; apply IH.
Qed.

Lemma dtLookupPos_empty (p : positive) : dtLookupPos p DTEmpty = None.
Proof. destruct p; reflexivity. Qed.

Lemma dtLookupPos_insertPos_ne (p q : positive) (sd : SymDef) (hne : p <> q) :
  forall t, dtLookupPos p (dtInsertPos q sd t) = dtLookupPos p t.
Proof.
  revert q hne. induction p as [p' IH | p' IH |]; intros [q' | q' | ] hne [| l v r];
    cbn; try reflexivity; try contradiction;
    try (apply IH; congruence);
    try (rewrite IH by congruence; apply dtLookupPos_empty);
    apply dtLookupPos_empty.
Qed.

Lemma lookupDef_insertDef_eq (sid : N) (sd : SymDef) (defs : DefTable) :
  lookupDef sid (insertDef sid sd defs) = Some sd.
Proof.
  unfold lookupDef, insertDef. apply dtLookupPos_insertPos_eq.
Qed.

Lemma lookupDef_insertDef_ne (s1 s2 : N) (sd : SymDef) (defs : DefTable) (hne : s1 <> s2) :
  lookupDef s1 (insertDef s2 sd defs) = lookupDef s1 defs.
Proof.
  unfold lookupDef, insertDef. apply dtLookupPos_insertPos_ne.
  intro heq. apply hne.
  pose proof (N.pos_pred_spec (N.succ_pos s1)) as h1.
  pose proof (N.pos_pred_spec (N.succ_pos s2)) as h2.
  rewrite heq in h1. rewrite !N.succ_pos_spec in h1, h2. lia.
Qed.

(* -------------------------------------------------------------------------- *)
(* 2A.6. `SortedKeys`, `SymValWF`, & `SymVal` Algebra Soundness               *)
(* -------------------------------------------------------------------------- *)

Fixpoint SortedKeys (ts : list (N * Z)) : Prop :=
  match ts with
  | [] => True
  | (s, _) :: rest => (forall p, In p rest -> s < fst p) /\ SortedKeys rest
  end.

Definition SymValWF (v : SymVal) : Prop :=
  match v with
  | SVConc _ => True
  | SVSym _ _ ts _ => SortedKeys ts
  end.

Definition SVTokWF (t : SVTok) : Prop :=
  match t with
  | SVZ0 => True
  | SVD2 => True
  | SVP20 sv => SymValWF sv
  end.

Fixpoint SVToksWF (ts : list SVTok) : Prop :=
  match ts with
  | [] => True
  | t :: rest => SVTokWF t /\ SVToksWF rest
  end.

Definition DefsWF (defs : DefTable) : Prop :=
  forall sid sd, lookupDef sid defs = Some sd -> SymValWF (sd_q sd) /\ SymValWF (sd_x sd).

Lemma evalSymVal_unique (env : N -> N) (v : SymVal) (a b : N)
    (ha : evalSymVal env v a) (hb : evalSymVal env v b) : a = b.
Proof.
  destruct v as [n | den c ts lb].
  - cbn [evalSymVal] in ha, hb. lia.
  - destruct ha as [hd [_ hea]]. destruct hb as [_ [_ heb]].
    assert (hnat : a * den = b * den) by lia. nia.
Qed.

Lemma evalSymVal_sym_den_pos (env : N -> N) (den : N) (c : Z) (ts : list (N * Z)) (lb val : N)
    (h : evalSymVal env (SVSym den c ts lb) val) : 0 < den.
Proof. exact (proj1 h). Qed.

Lemma svIsEq_sound (env : N -> N) (v : SymVal) (n val : N)
    (heq : svIsEq v n = true) (hv : evalSymVal env v val) : val = n.
Proof.
  destruct v as [a | ? ? ? ?]; [| discriminate].
  cbn [svIsEq] in heq. apply N.eqb_eq in heq. cbn [evalSymVal] in hv. lia.
Qed.

Lemma svIsConc_sound (env : N -> N) (v : SymVal) (val : N)
    (hc : svIsConc v = true) (hv : evalSymVal env v val) : svConcVal v = val.
Proof.
  destruct v as [a | ? ? ? ?]; [| discriminate].
  cbn [evalSymVal] in hv. cbn [svConcVal]. lia.
Qed.

Lemma sumTerms_divTermsNat (env : N -> N) (p : N) (hp : 0 < p) :
  forall ts, allDivNat p ts = true ->
    (sumTerms env (divTermsNat p ts) * Z.of_N p = sumTerms env ts)%Z.
Proof.
  induction ts as [| [s k] rest IH]; intro h; [cbn; lia |].
  cbn [allDivNat] in h. apply andb_true_iff in h. destruct h as [hk hrest].
  apply N.eqb_eq in hk.
  cbn [divTermsNat sumTerms].
  pose proof (IH hrest) as ih.
  pose proof (intDivByNat_exact k p hp hk) as hkeq.
  lia.
Qed.

Lemma divTermsNat_mem (p : N) : forall l q, In q (divTermsNat p l) -> exists k', In (fst q, k') l.
Proof.
  induction l as [| [s' k'] tl IH]; intros q hq; [contradiction |].
  cbn [divTermsNat In] in hq. destruct hq as [<- | htl].
  - exists k'. left. reflexivity.
  - destruct (IH q htl) as [k'' hk'']. exists k''. right. exact hk''.
Qed.

Lemma sortedKeys_divTermsNat (p : N) : forall ts, SortedKeys ts -> SortedKeys (divTermsNat p ts).
Proof.
  induction ts as [| [s k] rest IH]; intros h; [exact I |].
  destruct h as [hlt hr]. cbn [divTermsNat SortedKeys]. split; [| exact (IH hr)].
  intros q hq. destruct (divTermsNat_mem p rest q hq) as [k' hk'].
  exact (hlt (fst q, k') hk').
Qed.

Lemma reducePrime_sound (fuel : nat) :
  forall (p den : N) (c : Z) (ts : list (N * Z)) (env : N -> N) (val : N),
    0 < p -> 0 < den -> SortedKeys ts ->
    Z.of_N (val * den) = (c + sumTerms env ts)%Z ->
    let '(d', c', ts') := reducePrime fuel p den c ts in
    0 < d' /\ SortedKeys ts' /\ Z.of_N (val * d') = (c' + sumTerms env ts')%Z.
Proof.
  induction fuel as [| fuel IH]; intros p den c ts env val hp hd hsk heq.
  - cbn [reducePrime]. repeat split; assumption.
  - cbn [reducePrime].
    destruct (((den mod p =? 0) && (intModNat c p =? 0)) && allDivNat p ts) eqn:Hc.
    + apply andb_true_iff in Hc. destruct Hc as [Hc1 hts0].
      apply andb_true_iff in Hc1. destruct Hc1 as [hd0 hc0].
      apply N.eqb_eq in hd0. apply N.eqb_eq in hc0.
      pose proof (N.div_mod den p ltac:(lia)) as hdm.
      assert (hd' : 0 < den / p) by nia.
      pose proof (intDivByNat_exact c p hp hc0) as hceq.
      pose proof (sumTerms_divTermsNat env p hp ts hts0) as htseq.
      assert (heq' : Z.of_N (val * (den / p)) = (intDivByNat c p + sumTerms env (divTermsNat p ts))%Z).
      { assert (h1 : (Z.of_N (val * (den / p)) * Z.of_N p = (intDivByNat c p + sumTerms env (divTermsNat p ts)) * Z.of_N p)%Z) by nia.
        nia. }
      exact (IH p (den / p) (intDivByNat c p) (divTermsNat p ts) env val hp hd' (sortedKeys_divTermsNat p ts hsk) heq').
    + repeat split; assumption.
Qed.

Lemma reducePrime_sortedKeys (fuel : nat) :
  forall p den c ts, SortedKeys ts -> SortedKeys (snd (reducePrime fuel p den c ts)).
Proof.
  induction fuel as [| fuel IH]; intros p den c ts hsk; [exact hsk |].
  cbn [reducePrime].
  destruct (((den mod p =? 0) && (intModNat c p =? 0)) && allDivNat p ts).
  - exact (IH p (den / p) (intDivByNat c p) (divTermsNat p ts) (sortedKeys_divTermsNat p ts hsk)).
  - exact hsk.
Qed.

Lemma Z_even_quot2 (z : Z) (h : Z.even z = true) : (2 * Z.quot2 z = z)%Z.
Proof. destruct z as [| [p|p|] | [p|p|]]; cbn in *; try discriminate; lia. Qed.

Lemma halfTerms_mem : forall ts q, In q (halfTerms ts) -> exists k', In (fst q, k') ts.
Proof.
  induction ts as [| [s k] rest IH]; intros q hq; [contradiction |].
  cbn [halfTerms In] in hq. destruct hq as [<- | hr].
  - exists k. left. reflexivity.
  - destruct (IH q hr) as [k' hk']. exists k'. right. exact hk'.
Qed.

Lemma sumTerms_halfTerms (env : N -> N) :
  forall ts, allEvenTerms ts = true ->
    (2 * sumTerms env (halfTerms ts) = sumTerms env ts)%Z.
Proof.
  induction ts as [| [s k] rest IH]; intro h; [cbn; lia |].
  cbn [allEvenTerms] in h. apply andb_true_iff in h. destruct h as [hk hrest].
  pose proof (Z_even_quot2 k hk) as hkeq.
  cbn [halfTerms sumTerms]. specialize (IH hrest). nia.
Qed.

Lemma sortedKeys_halfTerms : forall ts, SortedKeys ts -> SortedKeys (halfTerms ts).
Proof.
  induction ts as [| [s k] rest IH]; intro h; [exact I |].
  destruct h as [hlt hr]. cbn [halfTerms SortedKeys]. split; [| exact (IH hr)].
  intros q hq. destruct (halfTerms_mem rest q hq) as [k' hk'].
  exact (hlt (fst q, k') hk').
Qed.

Lemma reduceTwo_sound (fuel : nat) :
  forall (den : N) (c : Z) (ts : list (N * Z)) (env : N -> N) (val : N),
    0 < den -> SortedKeys ts ->
    Z.of_N (val * den) = (c + sumTerms env ts)%Z ->
    let '(d', c', ts') := reduceTwo fuel den c ts in
    0 < d' /\ SortedKeys ts' /\ Z.of_N (val * d') = (c' + sumTerms env ts')%Z.
Proof.
  induction fuel as [| fuel IH]; intros den c ts env val hd hsk heq.
  - cbn [reduceTwo]. repeat split; assumption.
  - cbn [reduceTwo].
    destruct ((negb (N.odd den) && Z.even c) && allEvenTerms ts) eqn:Hc.
    + apply andb_true_iff in Hc. destruct Hc as [Hc1 hts0].
      apply andb_true_iff in Hc1. destruct Hc1 as [hd0 hc0].
      pose proof (N_even_div2 den hd0) as hdm.
      assert (hd' : 0 < N.div2 den) by lia.
      pose proof (Z_even_quot2 c hc0) as hceq.
      pose proof (sumTerms_halfTerms env ts hts0) as htseq.
      assert (heq' : Z.of_N (val * N.div2 den) = (Z.quot2 c + sumTerms env (halfTerms ts))%Z) by nia.
      exact (IH (N.div2 den) (Z.quot2 c) (halfTerms ts) env val hd' (sortedKeys_halfTerms ts hsk) heq').
    + repeat split; assumption.
Qed.

Lemma mkSymVal_sound (env : N -> N) (den val : N) (c : Z) (ts : list (N * Z))
    (hd : 0 < den) (hsk : SortedKeys ts)
    (heq : Z.of_N (val * den) = (c + sumTerms env ts)%Z) :
  evalSymVal env (mkSymVal den c ts) val /\ SymValWF (mkSymVal den c ts).
Proof.
  destruct ts as [| hd_t tl_t].
  - cbn [sumTerms] in heq. unfold mkSymVal.
    destruct c as [| cp | cp].
    + cbn [evalSymVal SymValWF]. split; [nia | exact I].
    + cbn [evalSymVal SymValWF]. split; [| exact I].
      assert (hn : val * den = Npos cp) by lia.
      rewrite <- hn, N.div_mul by lia. reflexivity.
    + lia.
  - unfold mkSymVal. destruct (den <=? 1) eqn:Hd1.
    + cbn [evalSymVal SymValWF]. repeat split; try lia; assumption.
    + pose proof (reduceTwo_sound 40%nat den c (hd_t :: tl_t) env val hd hsk heq) as h2.
      destruct (reduceTwo 40%nat den c (hd_t :: tl_t)) as [[d2 c2] ts2] eqn:Hr2.
      destruct h2 as [hd2 [hsk2 heq2]].
      destruct (d2 <=? 1); [cbn [evalSymVal SymValWF]; repeat split; try lia; assumption |].
      pose proof (reducePrime_sound 40%nat 3 d2 c2 ts2 env val ltac:(lia) hd2 hsk2 heq2) as h3.
      destruct (reducePrime 40%nat 3 d2 c2 ts2) as [[d3 c3] ts3] eqn:Hr3.
      destruct h3 as [hd3 [hsk3 heq3]].
      destruct (d3 <=? 1); [cbn [evalSymVal SymValWF]; repeat split; try lia; assumption |].
      pose proof (reducePrime_sound 20%nat 5 d3 c3 ts3 env val ltac:(lia) hd3 hsk3 heq3) as h5.
      destruct (reducePrime 20%nat 5 d3 c3 ts3) as [[d5 c5] ts5] eqn:Hr5.
      destruct h5 as [hd5 [hsk5 heq5]].
      cbn [evalSymVal SymValWF]. repeat split; try lia; assumption.
Qed.

Lemma addTerms_nil_l (b : list (N * Z)) : addTerms [] b = b.
Proof. destruct b; reflexivity. Qed.

Lemma addTerms_nil_r (a : list (N * Z)) : addTerms a [] = a.
Proof. destruct a as [| [s k] r]; reflexivity. Qed.

Lemma addTerms_mem : forall a b p,
  In p (addTerms a b) -> (exists k', In (fst p, k') a) \/ (exists k', In (fst p, k') b).
Proof.
  induction a as [| [s1 k1] r1 IHa]; intros b p hp.
  - rewrite addTerms_nil_l in hp. right. exists (snd p). destruct p; exact hp.
  - induction b as [| [s2 k2] r2 IHb].
    + rewrite addTerms_nil_r in hp. left. exists (snd p). destruct p; exact hp.
    + cbn [addTerms] in hp.
      destruct (N.compare s1 s2) eqn:Hcmp.
      * destruct (intIsZero (intAdd k1 k2)).
        -- destruct (IHa r2 p hp) as [[k' hk'] | [k' hk']];
             [left; exists k'; right; exact hk' | right; exists k'; right; exact hk'].
        -- destruct hp as [<- | hr]; [left; exists k1; left; reflexivity |].
           destruct (IHa r2 p hr) as [[k' hk'] | [k' hk']];
             [left; exists k'; right; exact hk' | right; exists k'; right; exact hk'].
      * destruct hp as [<- | hr]; [left; exists k1; left; reflexivity |].
        destruct (IHa ((s2, k2) :: r2) p hr) as [[k' hk'] | [k' hk']];
          [left; exists k'; right; exact hk' | right; exists k'; exact hk'].
      * destruct hp as [<- | hr]; [right; exists k2; left; reflexivity |].
        destruct (IHb hr) as [[k' hk'] | [k' hk']];
          [left; exists k'; exact hk' | right; exists k'; right; exact hk'].
Qed.

Lemma sortedKeys_addTerms : forall a b, SortedKeys a -> SortedKeys b -> SortedKeys (addTerms a b).
Proof.
  induction a as [| [s1 k1] r1 IHa]; intros b ha hb; [rewrite addTerms_nil_l; exact hb |].
  induction b as [| [s2 k2] r2 IHb]; [rewrite addTerms_nil_r; exact ha |].
  destruct ha as [ha1 har]. destruct hb as [hb2 hbr].
  cbn [addTerms]. destruct (N.compare s1 s2) eqn:Hcmp.
  - apply N.compare_eq in Hcmp. subst s2.
    destruct (intIsZero (intAdd k1 k2)).
    + exact (IHa r2 har hbr).
    + split; [| exact (IHa r2 har hbr)].
      intros p hp. destruct (addTerms_mem r1 r2 p hp) as [[k' hk'] | [k' hk']];
        [exact (ha1 (fst p, k') hk') | exact (hb2 (fst p, k') hk')].
  - assert (Hlt : s1 < s2) by exact Hcmp.
    split; [| exact (IHa ((s2, k2) :: r2) har (conj hb2 hbr))].
    intros p hp. destruct (addTerms_mem r1 ((s2, k2) :: r2) p hp) as [[k' hk'] | [k' hk']].
    + exact (ha1 (fst p, k') hk').
    + destruct hk' as [heq | hr]; [inversion heq; lia | pose proof (hb2 (fst p, k') hr) as htmp; cbn [fst] in htmp; lia].
  - assert (Hgt : s2 < s1) by (apply N.gt_lt; exact Hcmp).
    split; [| exact (IHb hbr)].
    intros p hp. destruct (addTerms_mem ((s1, k1) :: r1) r2 p hp) as [[k' hk'] | [k' hk']].
    + destruct hk' as [heq | hr]; [inversion heq; lia | pose proof (ha1 (fst p, k') hr) as htmp; cbn [fst] in htmp; lia].
    + exact (hb2 (fst p, k') hk').
Qed.

Lemma sumTerms_addTerms (env : N -> N) :
  forall a b, sumTerms env (addTerms a b) = (sumTerms env a + sumTerms env b)%Z.
Proof.
  induction a as [| [s1 k1] r1 IHa]; intros b; [rewrite addTerms_nil_l; cbn; lia |].
  induction b as [| [s2 k2] r2 IHb]; [rewrite addTerms_nil_r; cbn; lia |].
  cbn [addTerms]. destruct (N.compare s1 s2) eqn:Hcmp.
  - apply N.compare_eq in Hcmp. subst s2.
    destruct (intIsZero (intAdd k1 k2)) eqn:Hz.
    + apply intIsZero_iff in Hz. unfold intAdd in Hz.
      rewrite IHa. cbn [sumTerms]. nia.
    + cbn [sumTerms]. rewrite IHa. unfold intAdd. nia.
  - cbn [sumTerms]. rewrite IHa. cbn [sumTerms]. lia.
  - cbn [sumTerms].
    transitivity (k2 * Z.of_N (env s2) + sumTerms env (addTerms ((s1, k1) :: r1) r2))%Z;
      [reflexivity | rewrite IHb; cbn [sumTerms]; lia].
Qed.

Lemma sumTerms_app (env : N -> N) :
  forall a b, sumTerms env (a ++ b) = (sumTerms env a + sumTerms env b)%Z.
Proof.
  induction a as [| [s k] rest IH]; intro b; [cbn; lia |].
  cbn [app sumTerms]. rewrite IH. lia.
Qed.

Lemma sumTerms_rev (env : N -> N) :
  forall ts, sumTerms env (List.rev ts) = sumTerms env ts.
Proof.
  induction ts as [| [s k] rest IH]; [reflexivity |].
  cbn [List.rev sumTerms]. rewrite sumTerms_app, IH. cbn [sumTerms]. lia.
Qed.

Lemma mapMulNatTerms_mem (m : N) : forall l q, In q (mapMulNatTerms m l) -> exists k', In (fst q, k') l.
Proof.
  induction l as [| [s' k'] tl IH]; intros q hq; [contradiction |].
  cbn [mapMulNatTerms In] in hq. destruct hq as [<- | htl].
  - exists k'. left. reflexivity.
  - destruct (IH q htl) as [k'' hk'']. exists k''. right. exact hk''.
Qed.

Lemma sortedKeys_mapMulNatTerms (m : N) :
  forall ts, SortedKeys ts -> SortedKeys (mapMulNatTerms m ts).
Proof.
  induction ts as [| [s k] rest IH]; intros h; [exact I |].
  destruct h as [hlt hr]. cbn [mapMulNatTerms SortedKeys]. split; [| exact (IH hr)].
  intros q hq. destruct (mapMulNatTerms_mem m rest q hq) as [k' hk'].
  exact (hlt (fst q, k') hk').
Qed.

Lemma sumTerms_mapMulNatTerms (env : N -> N) (m : N) :
  forall ts, sumTerms env (mapMulNatTerms m ts) = (sumTerms env ts * Z.of_N m)%Z.
Proof.
  induction ts as [| [s k] rest IH]; [cbn; lia |].
  cbn [mapMulNatTerms sumTerms]. unfold intMulNat. rewrite IH. lia.
Qed.

Lemma mapNegTerms_mem : forall l q, In q (mapNegTerms l) -> exists k', In (fst q, k') l.
Proof.
  induction l as [| [s' k'] tl IH]; intros q hq; [contradiction |].
  cbn [mapNegTerms In] in hq. destruct hq as [<- | htl].
  - exists k'. left. reflexivity.
  - destruct (IH q htl) as [k'' hk'']. exists k''. right. exact hk''.
Qed.

Lemma sortedKeys_mapNegTerms : forall ts, SortedKeys ts -> SortedKeys (mapNegTerms ts).
Proof.
  induction ts as [| [s k] rest IH]; intros h; [exact I |].
  destruct h as [hlt hr]. cbn [mapNegTerms SortedKeys]. split; [| exact (IH hr)].
  intros q hq. destruct (mapNegTerms_mem rest q hq) as [k' hk'].
  exact (hlt (fst q, k') hk').
Qed.

Lemma sumTerms_mapNegTerms (env : N -> N) :
  forall ts, sumTerms env (mapNegTerms ts) = (- sumTerms env ts)%Z.
Proof.
  induction ts as [| [s k] rest IH]; [cbn; lia |].
  cbn [mapNegTerms sumTerms]. unfold intNeg. rewrite IH. lia.
Qed.

Lemma lcm_pos_dvd (a b : N) (ha : 0 < a) (hb : 0 < b) :
  0 < N.lcm a b /\ a * (N.lcm a b / a) = N.lcm a b /\ b * (N.lcm a b / b) = N.lcm a b.
Proof.
  assert (hl : 0 < N.lcm a b).
  { destruct (N.eq_dec (N.lcm a b) 0) as [h0 | ?]; [apply N.lcm_eq_0 in h0; lia | lia]. }
  destruct (N.divide_lcm_l a b) as [k1 hk1].
  destruct (N.divide_lcm_r a b) as [k2 hk2].
  repeat split; [exact hl | rewrite hk1, N.div_mul by lia; lia | rewrite hk2, N.div_mul by lia; lia].
Qed.

Lemma svWithLb_sound (env : N -> N) (lb : N) (v : SymVal) (val : N)
    (hlb : lb <= val) (hv : evalSymVal env v val) (wf : SymValWF v) :
  evalSymVal env (svWithLb lb v) val /\ SymValWF (svWithLb lb v).
Proof.
  destruct v as [n | d c ts lb0]; [exact (conj hv wf) |].
  destruct hv as [hd [_ heq]].
  split; [repeat split; assumption | exact wf].
Qed.

Lemma svAdd_sound (env : N -> N) (va vb : SymVal) (a b : N)
    (ha : evalSymVal env va a) (hb : evalSymVal env vb b)
    (wfa : SymValWF va) (wfb : SymValWF vb) :
  evalSymVal env (svAdd va vb) (a + b) /\ SymValWF (svAdd va vb).
Proof.
  destruct va as [x | ad ac ats alb]; destruct vb as [y | bd bc bts blb].
  - cbn [evalSymVal] in ha, hb. subst x y. cbn. split; [reflexivity | exact I].
  - cbn [evalSymVal] in ha. subst x. destruct hb as [hbd [hlb hbeq]].
    cbn [svAdd]. destruct (a =? 0) eqn:Ha0.
    + apply N.eqb_eq in Ha0. subst a. rewrite N.add_0_l. split; [repeat split; assumption | exact wfb].
    + unfold intAdd. split; [repeat split; first [lia | nia] | exact wfb].
  - cbn [evalSymVal] in hb. subst y. destruct ha as [had [hlb haeq]].
    cbn [svAdd]. destruct (b =? 0) eqn:Hb0.
    + apply N.eqb_eq in Hb0. subst b. rewrite N.add_0_r. split; [repeat split; assumption | exact wfa].
    + unfold intAdd. split; [repeat split; first [lia | nia] | exact wfa].
  - destruct ha as [had [hlba haeq]]. destruct hb as [hbd [hlbb hbeq]].
    cbn [svAdd].
    assert (hlb' : N.min (alb + blb) hugeLb <= a + b) by lia.
    destruct (ad =? bd) eqn:Hd.
    + apply N.eqb_eq in Hd. subst bd.
      destruct (mkSymVal_sound env ad (a + b) (intAdd ac bc) (addTerms ats bts)
                  had (sortedKeys_addTerms ats bts wfa wfb)
                  ltac:(unfold intAdd; rewrite sumTerms_addTerms; nia)) as [hm hwf].
      exact (svWithLb_sound env _ _ (a + b) hlb' hm hwf).
    + destruct (lcm_pos_dvd ad bd had hbd) as [hl [hm1 hm2]].
      set (l := N.lcm ad bd) in *.
      assert (h1 : Z.of_N (a * l) = (Z.of_N (a * ad) * Z.of_N (l / ad))%Z)
        by (rewrite <- N2Z.inj_mul, <- N.mul_assoc, hm1; reflexivity).
      assert (h2 : Z.of_N (b * l) = (Z.of_N (b * bd) * Z.of_N (l / bd))%Z)
        by (rewrite <- N2Z.inj_mul, <- N.mul_assoc, hm2; reflexivity).
      destruct (mkSymVal_sound env l (a + b)
                  (intAdd (intMulNat ac (l / ad)) (intMulNat bc (l / bd)))
                  (addTerms (mapMulNatTerms (l / ad) ats) (mapMulNatTerms (l / bd) bts))
                  hl (sortedKeys_addTerms _ _ (sortedKeys_mapMulNatTerms _ ats wfa) (sortedKeys_mapMulNatTerms _ bts wfb))
                  ltac:(unfold intAdd, intMulNat; rewrite sumTerms_addTerms, !sumTerms_mapMulNatTerms; nia))
        as [hm hwf].
      exact (svWithLb_sound env _ _ (a + b) hlb' hm hwf).
Qed.

Lemma svSub_sound (env : N -> N) (va vb : SymVal) (a b : N) (hle : b <= a)
    (ha : evalSymVal env va a) (hb : evalSymVal env vb b)
    (wfa : SymValWF va) (wfb : SymValWF vb) :
  evalSymVal env (svSub va vb) (a - b) /\ SymValWF (svSub va vb).
Proof.
  destruct va as [x | ad ac ats alb]; destruct vb as [y | bd bc bts blb].
  - cbn [evalSymVal] in ha, hb. subst x y. cbn. split; [reflexivity | exact I].
  - cbn [evalSymVal] in ha. subst x. destruct hb as [hbd [_ hbeq]].
    cbn [svSub].
    apply mkSymVal_sound; [exact hbd | apply sortedKeys_mapNegTerms; exact wfb |].
    unfold intSub. rewrite sumTerms_mapNegTerms. nia.
  - cbn [evalSymVal] in hb. subst y. destruct ha as [had [hlb haeq]].
    cbn [svSub]. destruct (b =? 0) eqn:Hb0.
    + apply N.eqb_eq in Hb0. subst b. rewrite N.sub_0_r. split; [repeat split; assumption | exact wfa].
    + unfold intSub. split; [repeat split; first [lia | nia] | exact wfa].
  - destruct ha as [had [_ haeq]]. destruct hb as [hbd [_ hbeq]].
    cbn [svSub]. destruct (ad =? bd) eqn:Hd.
    + apply N.eqb_eq in Hd. subst bd.
      apply mkSymVal_sound; [exact had | apply sortedKeys_addTerms; [exact wfa | apply sortedKeys_mapNegTerms; exact wfb] |].
      unfold intSub. rewrite sumTerms_addTerms, sumTerms_mapNegTerms. nia.
    + destruct (lcm_pos_dvd ad bd had hbd) as [hl [hm1 hm2]].
      set (l := N.lcm ad bd) in *.
      apply mkSymVal_sound; [exact hl | apply sortedKeys_addTerms; [apply sortedKeys_mapMulNatTerms; exact wfa | apply sortedKeys_mapMulNatTerms, sortedKeys_mapNegTerms; exact wfb] |].
      unfold intSub, intMulNat. rewrite sumTerms_addTerms, !sumTerms_mapMulNatTerms, sumTerms_mapNegTerms.
      assert (h1 : Z.of_N (a * l) = (Z.of_N (a * ad) * Z.of_N (l / ad))%Z)
        by (rewrite <- N2Z.inj_mul, <- N.mul_assoc, hm1; reflexivity).
      assert (h2 : Z.of_N (b * l) = (Z.of_N (b * bd) * Z.of_N (l / bd))%Z)
        by (rewrite <- N2Z.inj_mul, <- N.mul_assoc, hm2; reflexivity).
      nia.
Qed.

Lemma svScale_sound (env : N -> N) (k : N) (v : SymVal) (a : N)
    (ha : evalSymVal env v a) (wf : SymValWF v) :
  evalSymVal env (svScale k v) (k * a) /\ SymValWF (svScale k v).
Proof.
  destruct v as [x | ad ac ats alb].
  - cbn [evalSymVal] in ha. subst x. cbn. split; [reflexivity | exact I].
  - destruct ha as [had [_ haeq]]. cbn [svScale]. destruct (k =? 0) eqn:Hk0.
    + apply N.eqb_eq in Hk0. subst k. cbn. split; [lia | exact I].
    + apply mkSymVal_sound; [exact had | apply sortedKeys_mapMulNatTerms; exact wf |].
      unfold intMulNat. rewrite sumTerms_mapMulNatTerms. nia.
Qed.

Lemma svAddNat_sound (env : N -> N) (v : SymVal) (a n : N)
    (ha : evalSymVal env v a) (wf : SymValWF v) :
  evalSymVal env (svAddNat v n) (a + n) /\ SymValWF (svAddNat v n).
Proof.
  unfold svAddNat. destruct (n =? 0) eqn:Hn0.
  - apply N.eqb_eq in Hn0. subst n. rewrite N.add_0_r. split; assumption.
  - destruct v as [x | ad ac ats alb].
    + cbn [evalSymVal] in ha. subst x. cbn. split; [reflexivity | exact I].
    + destruct ha as [had [hlb haeq]]. unfold intAdd.
      split; [repeat split; first [lia | nia] | exact wf].
Qed.

Lemma svSubNat_sound (env : N -> N) (v : SymVal) (a n : N) (hle : n <= a)
    (ha : evalSymVal env v a) (wf : SymValWF v) :
  evalSymVal env (svSubNat v n) (a - n) /\ SymValWF (svSubNat v n).
Proof.
  unfold svSubNat. destruct (n =? 0) eqn:Hn0.
  - apply N.eqb_eq in Hn0. subst n. rewrite N.sub_0_r. split; assumption.
  - destruct v as [x | ad ac ats alb].
    + cbn [evalSymVal] in ha. subst x. cbn. split; [reflexivity | exact I].
    + destruct ha as [had [hlb haeq]]. unfold intSub.
      split; [repeat split; first [lia | nia] | exact wf].
Qed.

(* ========================================================================== *)
(* Part 2B: ModCache, modEvalFuel/svDivMod, Dominance/Bounds, & Freshness Lt  *)
(* ========================================================================== *)

(* -------------------------------------------------------------------------- *)
(* 2B.1. ModCache, `modEvalFuel`, `svModFuel`, and `svDivMod` Soundness       *)
(* -------------------------------------------------------------------------- *)

Lemma bucketLookup_prune_ne {sid m s k w : N}
    (hm : 0 < m)
    (hmiss : ~ (s = sid /\ 1 < k /\ (k | m))) :
  forall xs : list ((N * N) * N),
    bucketLookup s k (bucketPrune sid m xs) = Some w ->
    bucketLookup s k xs = Some w.
Proof.
  induction xs as [| [[s0 k0] v0] rest IH]; intro h; [exact h |].
  cbn [bucketPrune] in h.
  destruct (((s0 =? sid) && (0 <? k0)) && (m mod k0 =? 0)) eqn:Hp.
  - apply andb_true_iff in Hp. destruct Hp as [H1 Hmk0].
    apply andb_true_iff in H1. destruct H1 as [Hs0 Hk0].
    apply N.eqb_eq in Hs0. apply N.ltb_lt in Hk0. apply N.eqb_eq in Hmk0.
    cbn [bucketLookup].
    destruct ((s0 =? s) && (1 <? k)) eqn:Hs1.
    + apply andb_true_iff in Hs1. destruct Hs1 as [Hs0s Hk1].
      apply N.eqb_eq in Hs0s. apply N.ltb_lt in Hk1.
      destruct (k0 =? k) eqn:Hk0k.
      * exfalso. apply N.eqb_eq in Hk0k. subst.
        apply N.Lcm0.mod_divide in Hmk0.
        apply hmiss. split; [reflexivity | split; [exact Hk1 | exact Hmk0]].
      * destruct ((k <=? k0) && (k0 mod k =? 0)) eqn:Hdiv.
        -- exfalso. apply andb_true_iff in Hdiv. destruct Hdiv as [_ Hk0m].
           apply N.eqb_eq in Hk0m.
           apply N.Lcm0.mod_divide in Hk0m. apply N.Lcm0.mod_divide in Hmk0.
           apply hmiss. split; [congruence | split; [exact Hk1 | eapply N.divide_trans; eassumption]].
        -- exact (IH h).
    + exact (IH h).
  - cbn [bucketLookup] in h |- *.
    destruct ((s0 =? s) && (1 <? k)); [| exact (IH h)].
    destruct (k0 =? k); [exact h |].
    destruct ((k <=? k0) && (k0 mod k =? 0)); [exact h | exact (IH h)].
Qed.

Lemma bucketLookup_cons {sid m s k v w : N} {xs : list ((N * N) * N)}
    (hm : 0 < m)
    (h : bucketLookup s k (((sid, m), v) :: bucketPrune sid m xs) = Some w) :
  (s = sid /\ 1 < k /\ (k | m) /\ (w = v mod k \/ (k = m /\ w = v))) \/
  bucketLookup s k xs = Some w.
Proof.
  cbn [bucketLookup] in h.
  destruct ((sid =? s) && (1 <? k)) eqn:Hsk.
  - apply andb_true_iff in Hsk. destruct Hsk as [Hs Hk1].
    apply N.eqb_eq in Hs. apply N.ltb_lt in Hk1.
    destruct (m =? k) eqn:Hmk.
    + apply N.eqb_eq in Hmk. inversion h; subst.
      left. split; [reflexivity | split; [exact Hk1 | split; [apply N.divide_refl | right; split; reflexivity]]].
    + destruct ((k <=? m) && (m mod k =? 0)) eqn:Hdiv.
      * apply andb_true_iff in Hdiv. destruct Hdiv as [_ Hmod].
        apply N.eqb_eq in Hmod. apply N.Lcm0.mod_divide in Hmod.
        inversion h; subst.
        left. split; [reflexivity | split; [exact Hk1 | split; [exact Hmod | left; reflexivity]]].
      * right.
        assert (hmiss : ~ (s = sid /\ 1 < k /\ (k | m))).
        { intros [_ [_ hdvd]].
          assert (hkle : k <= m) by exact (N.divide_pos_le k m hm hdvd).
          assert (hmod0 : m mod k = 0) by (apply N.Lcm0.mod_divide; exact hdvd).
          replace (k <=? m) with true in Hdiv by (symmetry; apply N.leb_le; exact hkle).
          replace (m mod k =? 0) with true in Hdiv by (symmetry; apply N.eqb_eq; exact hmod0).
          discriminate. }
        exact (bucketLookup_prune_ne hm hmiss xs h).
  - right.
    assert (hmiss : ~ (s = sid /\ 1 < k /\ (k | m))).
    { intros [hs [hk1 _]].
      replace (sid =? s) with true in Hsk by (symmetry; apply N.eqb_eq; congruence).
      replace (1 <? k) with true in Hsk by (symmetry; apply N.ltb_lt; exact hk1).
      discriminate. }
    exact (bucketLookup_prune_ne hm hmiss xs h).
Qed.

Lemma cacheLookupAux_empty (d : nat) (k1 s k : N) :
  cacheLookupAux d k1 s k MCEmpty = None.
Proof. destruct d; reflexivity. Qed.

Lemma cacheLookupAux_insertAux (d : nat) :
  forall k1 k2 sid m v s k w c,
    0 < m ->
    cacheLookupAux d k1 s k (cacheInsertAux d k2 sid m v c) = Some w ->
    (s = sid /\ 1 < k /\ (k | m) /\ (w = v mod k \/ (k = m /\ w = v))) \/
    cacheLookupAux d k1 s k c = Some w.
Proof.
  induction d as [| d IH]; intros k1 k2 sid m v s k w c hm h.
  - destruct c as [| xs | l r]; cbn [cacheInsertAux cacheLookupAux] in h |- *.
    + assert (h' : bucketLookup s k (((sid, m), v) :: bucketPrune sid m []) = Some w) by exact h.
      destruct (bucketLookup_cons hm h') as [h1 | h2]; [left; exact h1 | discriminate].
    + exact (bucketLookup_cons hm h).
    + discriminate.
  - destruct c as [| xs | l r]; cbn [cacheInsertAux] in h.
    + destruct (N.odd k2) eqn:Ho2; cbn [negb cacheLookupAux] in h;
        destruct (N.odd k1) eqn:Ho1; cbn [negb] in h;
        try (rewrite cacheLookupAux_empty in h; discriminate).
      * destruct (IH (N.div2 k1) (N.div2 k2) sid m v s k w MCEmpty hm h) as [hhit | hold];
          [left; exact hhit | rewrite cacheLookupAux_empty in hold; discriminate].
      * destruct (IH (N.div2 k1) (N.div2 k2) sid m v s k w MCEmpty hm h) as [hhit | hold];
          [left; exact hhit | rewrite cacheLookupAux_empty in hold; discriminate].
    + cbn [cacheLookupAux] in h. discriminate.
    + destruct (N.odd k2) eqn:Ho2; cbn [negb cacheLookupAux] in h |- *;
        destruct (N.odd k1) eqn:Ho1; cbn [negb] in h |- *.
      * destruct (IH (N.div2 k1) (N.div2 k2) sid m v s k w r hm h) as [hhit | hold];
          [left; exact hhit | right; exact hold].
      * right; exact h.
      * right; exact h.
      * destruct (IH (N.div2 k1) (N.div2 k2) sid m v s k w l hm h) as [hhit | hold];
          [left; exact hhit | right; exact hold].
Qed.

Lemma mod_mod_of_dvd (x m k : N) (hm : 0 < m) (hk : 0 < k) (hdvd : (k | m)) :
  (x mod m) mod k = x mod k.
Proof.
  destruct hdvd as [q hq].
  pose proof (N.div_mod x m ltac:(lia)) as hdm.
  assert (hrew : x = x mod m + (x / m * q) * k) by nia.
  rewrite hrew at 2. rewrite N.Div0.mod_add. reflexivity.
Qed.

Lemma cacheOk_cons {env : N -> N} {cache : ModCache} {sid m v : N}
    (hc : CacheOk env cache) (hm : 1 < m) (hv : env sid mod m = v) :
  CacheOk env (cacheInsert sid m v cache).
Proof.
  intros s k w hlk. unfold cacheLookup, cacheInsert in hlk.
  destruct (cacheLookupAux_insertAux 9%nat s sid sid m v s k w cache ltac:(lia) hlk)
    as [[-> [hk1 [hdvd [-> | [-> ->]]]]] | hold].
  - split; [exact hk1 |].
    rewrite <- hv, mod_mod_of_dvd; [reflexivity | lia | lia | exact hdvd].
  - split; [exact hk1 | exact hv].
  - exact (hc s k w hold).
Qed.

Lemma pow3_mod_of_carmichael {q qr lam m25 : N} (hm : 1 < m25)
    (hlam : 0 < lam)
    (h3lam : 3 ^ lam mod m25 = 1 mod m25) (hqr : q mod lam = qr) :
  3 ^ q mod m25 = 3 ^ qr mod m25.
Proof.
  pose proof (N.div_mod q lam ltac:(lia)) as hdiv.
  rewrite hqr in hdiv.
  rewrite hdiv at 1.
  rewrite N.pow_add_r, N.pow_mul_r.
  rewrite N.Div0.mul_mod.
  rewrite (pow_one_mod_of_one_mod h3lam), (N.mod_small 1 m25 ltac:(lia)).
  rewrite N.mul_1_l, N.Div0.mod_mod. reflexivity.
Qed.

Lemma crt_3_25 {val p3 m25 v25 invp m : N}
    (hm : m = p3 * m25) (hp3_pos : 0 < p3) (hm25 : 1 < m25)
    (hdvd : (p3 | val)) (hv25 : val mod m25 = v25) (hinv : (p3 * invp) mod m25 = 1) :
  val mod m = (p3 * ((v25 * invp) mod m25)) mod m.
Proof.
  destruct hdvd as [k hk]. subst val.
  assert (hk_mod : k mod m25 = (v25 * invp) mod m25).
  { rewrite <- (N.mul_1_l k) at 1.
    rewrite <- hinv.
    rewrite N.Div0.mul_mod_idemp_l.
    replace (p3 * invp * k) with ((k * p3) * invp) by lia.
    rewrite <- N.Div0.mul_mod_idemp_l.
    rewrite hv25. reflexivity. }
  rewrite hm. rewrite N.mul_comm at 1. rewrite N.Div0.mul_mod_distr_l, hk_mod.
  symmetry. apply N.mod_small.
  apply N.mul_lt_mono_pos_l; [exact hp3_pos | apply N.mod_lt; clear -hm25; lia].
Qed.

Definition ModReqSpec (env : N -> N) (req : ModReq) (r : N) : Prop :=
  match req with
  | MRZMod sid m => 0 < m -> env sid mod m = r
  | MRSVTerms lm acc ts => 0 < lm -> (Z.of_N lm | Z.of_N r - (Z.of_N acc + sumTerms env ts))%Z
  | MRSVMod v m => 0 < m -> forall val, evalSymVal env v val -> val mod m = r
  end.

Lemma modEvalFuel_sound (origLimit : N) (T env : N -> N) (defs : DefTable) (nextSid : N)
    (hdefs : DefsOk origLimit T env defs nextSid) :
  forall (fuel : nat) (cache : ModCache) (req : ModReq) (r : N) (cache' : ModCache),
    CacheOk env cache ->
    modEvalFuel fuel defs cache req = Some (r, cache') ->
    CacheOk env cache' /\ ModReqSpec env req r.
Proof.
  induction fuel as [| fuel IH]; intros cache req r cache' hcache h; [discriminate |].
  destruct req as [sid m | lm acc ts | v m].
  - (* MRZMod *)
    cbn [modEvalFuel] in h.
    destruct (m <=? 1) eqn:Hm1.
    + apply N.leb_le in Hm1. inversion h; subst; clear h.
      split; [exact hcache | intro hm0; replace m with 1 by lia; apply N.mod_1_r].
    + apply N.leb_gt in Hm1.
      destruct (cacheLookup sid m cache) as [v |] eqn:Hcl.
      * inversion h; subst; clear h.
        split; [exact hcache | intros _; exact (proj2 (hcache sid m r Hcl))].
      * destruct (lookupDef sid defs) as [[iv v3 q x dxh] |] eqn:Hlk; [| discriminate].
        destruct (11 <=? iv_hl iv) eqn:H11; [discriminate |]. apply N.leb_gt in H11.
        pose proof (proj2 hdefs sid (mkSymDef iv v3 q x dxh) Hlk) as [_ [_ [_ hform]]].
        cbn [sd_iv sd_v3 sd_q sd_x sd_dxh] in hform.
        destruct (hform H11) as [qVal [xVal [hqev [hxev [hv3 henv]]]]].
        destruct (split3 m) as [[p3 b] m25] eqn:Hsp.
        destruct (split3_sound m p3 b m25 Hsp) as [hp3_eq hm_eq].
        destruct (v3 <? b) eqn:Hvb; [discriminate |]. apply N.ltb_ge in Hvb.
        assert (hp3_dvd : (p3 | env sid)).
        { rewrite henv, hp3_eq. replace qVal with (b + (qVal - b)) by lia.
          rewrite N.pow_add_r. exists (3 ^ (qVal - b) * (xVal + dxh)). lia. }
        destruct (m25 =? 1) eqn:Hm25_1.
        -- apply N.eqb_eq in Hm25_1. subst m25. injection h as <- <-.
           assert (hmp3 : m = p3) by lia.
           assert (hmod0 : env sid mod m = 0) by (rewrite hmp3; apply N.Lcm0.mod_divide; exact hp3_dvd).
           split; [exact hcache | intros _; exact hmod0].
        -- apply N.eqb_neq in Hm25_1.
           destruct (cacheLookup sid m25 cache) as [v25 |] eqn:Hcm.
           ++ destruct (hcache sid m25 v25 Hcm) as [hm25_gt1 hv25_eq].
              destruct (p3 =? 1) eqn:Hp3_1.
              ** apply N.eqb_eq in Hp3_1. subst p3. injection h as <- <-.
                 assert (hm25_eq : m = m25) by lia.
                 split; [exact hcache | intros _; rewrite hm25_eq; exact hv25_eq].
              ** apply N.eqb_neq in Hp3_1.
                 destruct (split25 m25) as [[a c] rem] eqn:Hsp25.
                 destruct (rem =? 1) eqn:Hrem; [| discriminate]. cbn [negb] in h.
                 apply N.eqb_eq in Hrem. subst rem.
                 pose proof (split25_sound m25 a c 1 Hsp25) as hm25_fac. rewrite N.mul_1_r in hm25_fac.
                 destruct (invMod25Fast p3 a c) as [invp |] eqn:Hinv; [| discriminate].
                 destruct (mod25Opt a c (v25 * invp)) as [q25 |] eqn:Hq25; [| discriminate].
                 injection h as <- <-.
                 assert (hp3_pos : 0 < p3) by (rewrite hp3_eq; pose proof (pow3_pos b); lia).
                 pose proof (invMod25Fast_sound p3 a c invp ltac:(lia) Hinv) as hinv_ok.
                 rewrite <- hm25_fac in hinv_ok.
                 pose proof (mod25Opt_sound a c (v25 * invp) q25 Hq25) as hq25_eq.
                 rewrite <- hm25_fac in hq25_eq.
                 pose proof (crt_3_25 hm_eq hp3_pos hm25_gt1 hp3_dvd hv25_eq hinv_ok) as hcrt.
                 rewrite <- hq25_eq in hcrt.
                 assert (hq25_lt : q25 < m25) by (rewrite hq25_eq; apply N.mod_lt; clear -hm25_gt1; lia).
                 rewrite (N.mod_small (p3 * q25)) in hcrt by (rewrite hm_eq; apply N.mul_lt_mono_pos_l; assumption).
                 split; [exact (cacheOk_cons hcache Hm1 hcrt) | intros _; exact hcrt].
           ++ destruct (split25 m25) as [[a c] rem] eqn:Hsp25.
              destruct (rem =? 1) eqn:Hrem; [| discriminate]. cbn [negb] in h.
              apply N.eqb_eq in Hrem. subst rem.
              pose proof (split25_sound m25 a c 1 Hsp25) as hm25_fac. rewrite N.mul_1_r in hm25_fac.
              destruct (carmichael25_ab_sound a c) as [hlam_pos [hm25_pos h3lam]].
              rewrite <- hm25_fac in hm25_pos, h3lam.
              set (lam := N.lcm (if a <=? 1 then 1 else if a =? 2 then 2 else N.shiftl 1 (a - 2))
                                (if c =? 0 then 1 else 4 * 5 ^ (c - 1))) in *.
              assert (hm25_gt1 : 1 < m25) by lia.
              destruct (modEvalFuel fuel defs cache (MRSVMod x m25)) as [[xr cache1] |] eqn:Hxmod; [| discriminate].
              destruct (IH cache (MRSVMod x m25) xr cache1 hcache Hxmod) as [hc1 hxspec].
              assert (hxr : xVal mod m25 = xr) by exact (hxspec hm25_pos xVal hxev).
              destruct (modEvalFuel fuel defs cache1 (MRSVMod q lam)) as [[qr cache2] |] eqn:Hqmod; [| discriminate].
              destruct (IH cache1 (MRSVMod q lam) qr cache2 hc1 Hqmod) as [hc2 hqspec].
              assert (hqr : qVal mod lam = qr) by exact (hqspec hlam_pos qVal hqev).
              destruct (powMod25Opt a c 3 qr) as [pw |] eqn:Hpw; [| discriminate].
              pose proof (powMod25Opt_sound a c 3 qr pw Hpw) as hpweq.
              rewrite <- hm25_fac in hpweq.
              destruct (mod25Opt a c (pw * (xr + dxh))) as [v25 |] eqn:Hv25; [| discriminate].
              pose proof (mod25Opt_sound a c (pw * (xr + dxh)) v25 Hv25) as hv25_def.
              rewrite <- hm25_fac in hv25_def.
              assert (hv25_eq : env sid mod m25 = v25).
              { rewrite hv25_def.
                assert (hxd : (xVal + dxh) mod m25 = (xr + dxh) mod m25)
                  by (rewrite <- hxr, N.Div0.add_mod_idemp_l; reflexivity).
                rewrite henv, N.Div0.mul_mod.
                rewrite (pow3_mod_of_carmichael hm25_gt1 hlam_pos h3lam hqr), <- hpweq, hxd.
                rewrite N.Div0.mul_mod_idemp_r. reflexivity. }
              destruct (p3 =? 1) eqn:Hp3_1.
              ** apply N.eqb_eq in Hp3_1. subst p3. injection h as <- <-.
                 assert (hm25_eq : m = m25) by lia.
                 split; [exact (cacheOk_cons hc2 hm25_gt1 hv25_eq) | intros _; rewrite hm25_eq; exact hv25_eq].
              ** apply N.eqb_neq in Hp3_1.
                 destruct (invMod25Fast p3 a c) as [invp |] eqn:Hinv; [| discriminate].
                 destruct (mod25Opt a c (v25 * invp)) as [q25 |] eqn:Hq25; [| discriminate].
                 injection h as <- <-.
                 assert (hp3_pos : 0 < p3) by (rewrite hp3_eq; pose proof (pow3_pos b); lia).
                 pose proof (invMod25Fast_sound p3 a c invp ltac:(lia) Hinv) as hinv_ok.
                 rewrite <- hm25_fac in hinv_ok.
                 pose proof (mod25Opt_sound a c (v25 * invp) q25 Hq25) as hq25_eq.
                 rewrite <- hm25_fac in hq25_eq.
                 pose proof (crt_3_25 hm_eq hp3_pos hm25_gt1 hp3_dvd hv25_eq hinv_ok) as hcrt.
                 rewrite <- hq25_eq in hcrt.
                 assert (hq25_lt : q25 < m25) by (rewrite hq25_eq; apply N.mod_lt; clear -hm25_gt1; lia).
                 rewrite (N.mod_small (p3 * q25)) in hcrt by (rewrite hm_eq; apply N.mul_lt_mono_pos_l; assumption).
                 split; [exact (cacheOk_cons hc2 Hm1 hcrt) | intros _; exact hcrt].
  - (* MRSVTerms *)
    destruct ts as [| [s k] rest].
    + cbn [modEvalFuel] in h. inversion h; subst; clear h.
      split; [exact hcache | intros _; cbn [sumTerms]; exists 0%Z; lia].
    + cbn [modEvalFuel] in h.
      destruct (intModNat k lm =? 0) eqn:Hkm0.
      * apply N.eqb_eq in Hkm0.
        destruct (IH cache (MRSVTerms lm acc rest) r cache' hcache h) as [hc1 htspec].
        split; [exact hc1 | intro hlm].
        pose proof (htspec hlm) as [q1 hq1].
        destruct (intModNat_sound k lm hlm) as [_ [qk hqk]].
        rewrite Hkm0 in hqk.
        exists (q1 + qk * Z.of_N (env s))%Z. cbn [sumTerms]. clear -hq1 hqk. nia.
      * destruct (modEvalFuel fuel defs cache (MRZMod s lm)) as [[zm cache1] |] eqn:Hzm; [| discriminate].
        destruct (IH cache (MRZMod s lm) zm cache1 hcache Hzm) as [hc1 hzspec].
        set (acc' := (acc + intModNat k lm * zm) mod lm) in *.
        destruct (IH cache1 (MRSVTerms lm acc' rest) r cache' hc1 h) as [hc2 htspec].
        split; [exact hc2 | intro hlm].
        pose proof (htspec hlm) as [q1 hq1].
        pose proof (hzspec hlm) as hzm_eq.
        destruct (intModNat_sound k lm hlm) as [_ [qk hqk]].
        assert (hacc'_dvd : exists q2, (Z.of_N acc' - (Z.of_N acc + Z.of_N (intModNat k lm) * Z.of_N zm) = q2 * Z.of_N lm)%Z).
        { unfold acc'. pose proof (N.div_mod (acc + intModNat k lm * zm) lm ltac:(lia)) as hdm.
          exists (- Z.of_N ((acc + intModNat k lm * zm) / lm))%Z. nia. }
        destruct hacc'_dvd as [q2 hq2].
        assert (hz_dvd : exists q3, (Z.of_N zm - Z.of_N (env s) = q3 * Z.of_N lm)%Z).
        { pose proof (N.div_mod (env s) lm ltac:(lia)) as hdm.
          exists (- Z.of_N (env s / lm))%Z. nia. }
        destruct hz_dvd as [q3 hq3].
        exists (q1 + q2 + qk * Z.of_N zm + k * q3)%Z.
        cbn [sumTerms]. nia.
  - (* MRSVMod *)
    cbn [modEvalFuel] in h.
    destruct (m <=? 1) eqn:Hm1.
    + apply N.leb_le in Hm1. inversion h; subst; clear h.
      split; [exact hcache | intros hm0 val _; replace m with 1 by lia; apply N.mod_1_r].
    + apply N.leb_gt in Hm1.
      destruct v as [n | den c ts lb].
      * inversion h; subst; clear h.
        split; [exact hcache | intros _ val hv; cbn [evalSymVal] in hv; subst val; reflexivity].
      * set (lm := den * m) in *.
        destruct (modEvalFuel fuel defs cache (MRSVTerms lm (intModNat c lm) (List.rev ts))) as [[acc cache1] |] eqn:Htm; [| discriminate].
        destruct (acc mod den =? 0) eqn:Hdiv; [| discriminate]. apply N.eqb_eq in Hdiv.
        cbn [negb] in h. injection h as <- <-.
        destruct (IH cache (MRSVTerms lm (intModNat c lm) (List.rev ts)) acc cache1 hcache Htm) as [hc1 htspec].
        split; [exact hc1 | intros hm0 val [hden [_ hveq]]].
        assert (hlm_pos : 0 < lm) by nia.
        destruct (htspec hlm_pos) as [q1 hq1].
        rewrite sumTerms_rev in hq1.
        destruct (intModNat_sound c lm hlm_pos) as [_ [qc hqc]].
        pose proof (N.div_mod acc den ltac:(lia)) as hacc_dm.
        assert (hacc_eq : acc = den * (acc / den)) by lia.
        assert (htot : (Z.of_N (acc / den) - Z.of_N val = (q1 + qc) * Z.of_N m)%Z).
        { assert (hmul : ((Z.of_N (acc / den) - Z.of_N val) * Z.of_N den = ((q1 + qc) * Z.of_N m) * Z.of_N den)%Z).
          { unfold lm in hq1, hqc. nia. }
          nia. }
        assert (hmodz : (Z.of_N (acc / den) mod Z.of_N m = Z.of_N val mod Z.of_N m)%Z).
        { replace (Z.of_N (acc / den)) with (Z.of_N val + (q1 + qc) * Z.of_N m)%Z by lia.
          rewrite Z.mod_add by lia. reflexivity. }
        rewrite <- !N2Z.inj_mod in hmodz. lia.
Qed.

Lemma svModFuel_sound (origLimit : N) (T env : N -> N) (defs : DefTable) (nextSid : N)
    (hdefs : DefsOk origLimit T env defs nextSid)
    (fuel : nat) (cache : ModCache) (v : SymVal) (m r : N) (cache' : ModCache)
    (hcache : CacheOk env cache) (hm : 0 < m)
    (h : svModFuel fuel defs cache v m = Some (r, cache')) :
  CacheOk env cache' /\ forall val, evalSymVal env v val -> val mod m = r.
Proof.
  destruct (modEvalFuel_sound origLimit T env defs nextSid hdefs fuel cache (MRSVMod v m) r cache' hcache h) as [hc' hspec].
  split; [exact hc' | exact (hspec hm)].
Qed.

Lemma reduceTwo_sortedKeys (fuel : nat) :
  forall den c ts, SortedKeys ts -> SortedKeys (snd (reduceTwo fuel den c ts)).
Proof.
  induction fuel as [| fuel IH]; intros den c ts h; [exact h |].
  cbn [reduceTwo].
  destruct ((negb (N.odd den) && Z.even c) && allEvenTerms ts);
    [exact (IH (N.div2 den) (Z.quot2 c) (halfTerms ts) (sortedKeys_halfTerms ts h)) | exact h].
Qed.

Lemma svDivMod_sound (origLimit : N) (T env : N -> N) (defs : DefTable) (nextSid : N)
    (hdefs : DefsOk origLimit T env defs nextSid)
    (cache : ModCache) (v : SymVal) (d : N) (q : SymVal) (r : N) (cache' : ModCache)
    (hcache : CacheOk env cache) (wf : SymValWF v)
    (h : svDivMod defs cache v d = Some (q, r, cache')) :
  0 < d /\ CacheOk env cache' /\ SymValWF q /\
  forall val, evalSymVal env v val -> val mod d = r /\ evalSymVal env q (val / d).
Proof.
  unfold svDivMod in h.
  destruct (d =? 0) eqn:Hd0; [discriminate |]. apply N.eqb_neq in Hd0.
  assert (hd : 0 < d) by lia.
  destruct (svModFuel 2500%nat defs cache v d) as [[r0 cache1] |] eqn:Hm; [| discriminate].
  destruct (svModFuel_sound origLimit T env defs nextSid hdefs 2500%nat cache v d r0 cache1 hcache hd Hm) as [hc1 hmod].
  destruct v as [n | den c ts lb].
  - inversion h; subst; clear h.
    split; [exact hd | split; [exact hc1 | split; [exact I |]]].
    intros val hv. cbn [evalSymVal] in hv. subst val.
    pose proof (hmod n eq_refl) as hr. split; [exact hr |].
    cbn [evalSymVal]. pose proof (N.div_mod n d Hd0) as hdm. rewrite hr in hdm.
    replace (n - r) with ((n / d) * d) by (rewrite hdm at 2; rewrite N.add_sub, N.mul_comm; reflexivity).
    rewrite N.div_mul by exact Hd0. reflexivity.
  - inversion h; subst; clear h.
    split; [exact hd | split; [exact hc1 | split]].
    + destruct ts as [| ht tt]; unfold mkSymVal.
      * destruct (intSub c (Z.of_N (r * den))); exact I.
      * destruct (den * d <=? 1); [exact wf |].
        pose proof (reduceTwo_sortedKeys 40%nat (den * d) (intSub c (Z.of_N (r * den))) (ht :: tt) wf) as h2.
        destruct (reduceTwo 40%nat (den * d) (intSub c (Z.of_N (r * den))) (ht :: tt)) as [[d2 c2] ts2].
        cbn [snd] in h2.
        destruct (d2 <=? 1); [exact h2 |].
        pose proof (reducePrime_sortedKeys 40%nat 3 d2 c2 ts2 h2) as h3.
        destruct (reducePrime 40%nat 3 d2 c2 ts2) as [[d3 c3] ts3]. cbn [snd] in h3.
        destruct (d3 <=? 1); [exact h3 |].
        pose proof (reducePrime_sortedKeys 20%nat 5 d3 c3 ts3 h3) as h5.
        destruct (reducePrime 20%nat 5 d3 c3 ts3) as [[d5 c5] ts5]. cbn [snd] in h5. exact h5.
    + intros val hv. pose proof (hmod val hv) as hr. split; [exact hr |].
      destruct hv as [hden [_ hveq]].
      pose proof (N.div_mod val d Hd0) as hdm.
      assert (hsub : Z.of_N ((val / d) * (den * d)) = (intSub c (Z.of_N (r * den)) + sumTerms env ts)%Z)
        by (unfold intSub; nia).
      exact (proj1 (mkSymVal_sound env (den * d) (val / d) (intSub c (Z.of_N (r * den))) ts ltac:(nia) wf hsub)).
Qed.

(* -------------------------------------------------------------------------- *)
(* 2B.2. Dominance (`svDomSym`), Bounds (`svIvBounds`), `svIsGe`, `refresh`   *)
(* -------------------------------------------------------------------------- *)

Lemma reducePrime_int_sound (fuel : nat) :
  forall (p den : N) (c : Z) (ts : list (N * Z)) (env : N -> N) (z : Z),
    0 < p -> 0 < den -> (z * Z.of_N den = c + sumTerms env ts)%Z ->
    let '(d', c', ts') := reducePrime fuel p den c ts in
    0 < d' /\ (z * Z.of_N d' = c' + sumTerms env ts')%Z.
Proof.
  induction fuel as [| fuel IH]; intros p den c ts env z hp hd heq; [split; assumption |].
  cbn [reducePrime].
  destruct (((den mod p =? 0) && (intModNat c p =? 0)) && allDivNat p ts) eqn:Hc.
  - apply andb_true_iff in Hc. destruct Hc as [Hdc Hts].
    apply andb_true_iff in Hdc. destruct Hdc as [Hden Hc0].
    apply N.eqb_eq in Hden. apply N.eqb_eq in Hc0.
    pose proof (N.div_mod den p ltac:(lia)) as hdm.
    assert (hdmul : (den / p) * p = den) by lia.
    assert (hd' : 0 < den / p) by nia.
    pose proof (intDivByNat_exact c p hp Hc0) as hceq.
    pose proof (sumTerms_divTermsNat env p hp ts Hts) as htseq.
    assert (heq' : (z * Z.of_N (den / p) = intDivByNat c p + sumTerms env (divTermsNat p ts))%Z).
    { assert (hmul : ((z * Z.of_N (den / p)) * Z.of_N p =
                      (intDivByNat c p + sumTerms env (divTermsNat p ts)) * Z.of_N p)%Z) by nia.
      nia. }
    exact (IH p (den / p) (intDivByNat c p) (divTermsNat p ts) env z hp hd' heq').
  - split; assumption.
Qed.

Lemma reduceTwo_int_sound (fuel : nat) :
  forall (den : N) (c : Z) (ts : list (N * Z)) (env : N -> N) (z : Z),
    0 < den -> (z * Z.of_N den = c + sumTerms env ts)%Z ->
    let '(d', c', ts') := reduceTwo fuel den c ts in
    0 < d' /\ (z * Z.of_N d' = c' + sumTerms env ts')%Z.
Proof.
  induction fuel as [| fuel IH]; intros den c ts env z hd heq; [split; assumption |].
  cbn [reduceTwo].
  destruct ((negb (N.odd den) && Z.even c) && allEvenTerms ts) eqn:Hc.
  - apply andb_true_iff in Hc. destruct Hc as [Hdc Hts].
    apply andb_true_iff in Hdc. destruct Hdc as [Hden Hc0].
    pose proof (N_even_div2 den Hden) as hdm.
    assert (hd' : 0 < N.div2 den) by lia.
    pose proof (Z_even_quot2 c Hc0) as hceq.
    pose proof (sumTerms_halfTerms env ts Hts) as htseq.
    assert (heq' : (z * Z.of_N (N.div2 den) = Z.quot2 c + sumTerms env (halfTerms ts))%Z) by nia.
    exact (IH (N.div2 den) (Z.quot2 c) (halfTerms ts) env z hd' heq').
  - split; assumption.
Qed.

Lemma svSubDiff_sound (env : N -> N) (a b : SymVal) (aV bV : N)
    (ha : evalSymVal env a aV) (hb : evalSymVal env b bV)
    (den : N) (c : Z) (ts : list (N * Z))
    (h : svSubDiff a b = Some (den, c, ts)) :
  0 < den /\ ((Z.of_N aV - Z.of_N bV) * Z.of_N den = c + sumTerms env ts)%Z.
Proof.
  destruct a as [an | ad ac ats alb]; destruct b as [bn | bd bc bts blb].
  - discriminate.
  - cbn [evalSymVal] in ha. subst an. destruct hb as [hbd [_ hbeq]].
    cbn [svSubDiff] in h. inversion h; subst; clear h.
    unfold intSub. rewrite sumTerms_mapNegTerms. split; [exact hbd | nia].
  - cbn [evalSymVal] in hb. subst bn. destruct ha as [had [_ haeq]].
    cbn [svSubDiff] in h. inversion h; subst; clear h.
    unfold intSub. split; [exact had | nia].
  - destruct ha as [had [_ haeq]]. destruct hb as [hbd [_ hbeq]].
    cbn [svSubDiff] in h. destruct (ad =? bd) eqn:Hdb.
    + apply N.eqb_eq in Hdb. subst bd.
      destruct (addTerms ats (mapNegTerms bts)) as [| p pr] eqn:Hts; [discriminate |].
      assert (heq0 : ((Z.of_N aV - Z.of_N bV) * Z.of_N ad = intSub ac bc + sumTerms env (p :: pr))%Z).
      { rewrite <- Hts, sumTerms_addTerms, sumTerms_mapNegTerms. unfold intSub. nia. }
      destruct (ad <=? 1); [inversion h; subst; clear h; split; assumption |].
      pose proof (reduceTwo_int_sound 40%nat ad (intSub ac bc) (p :: pr) env (Z.of_N aV - Z.of_N bV)%Z had heq0) as h2.
      destruct (reduceTwo 40%nat ad (intSub ac bc) (p :: pr)) as [[d2 c2] ts2].
      destruct h2 as [hd2 heq2].
      destruct (d2 <=? 1); [inversion h; subst; clear h; split; assumption |].
      pose proof (reducePrime_int_sound 40%nat 3 d2 c2 ts2 env (Z.of_N aV - Z.of_N bV)%Z ltac:(lia) hd2 heq2) as h3.
      destruct (reducePrime 40%nat 3 d2 c2 ts2) as [[d3 c3] ts3].
      destruct h3 as [hd3 heq3].
      destruct (d3 <=? 1); [inversion h; subst; clear h; split; assumption |].
      pose proof (reducePrime_int_sound 20%nat 5 d3 c3 ts3 env (Z.of_N aV - Z.of_N bV)%Z ltac:(lia) hd3 heq3) as h5.
      destruct (reducePrime 20%nat 5 d3 c3 ts3) as [[d5 c5] ts5].
      inversion h; subst; clear h. exact h5.
    + set (l := N.lcm ad bd) in *.
      destruct (lcm_pos_dvd ad bd had hbd) as [hlpos [hm1 hm2]].
      fold l in hlpos, hm1, hm2.
      destruct (addTerms (mapMulNatTerms (l / ad) ats) (mapMulNatTerms (l / bd) (mapNegTerms bts))) as [| p pr] eqn:Hts;
        [discriminate |].
      assert (heq0 : ((Z.of_N aV - Z.of_N bV) * Z.of_N l =
                      intSub (intMulNat ac (l / ad)) (intMulNat bc (l / bd)) + sumTerms env (p :: pr))%Z).
      { rewrite <- Hts, sumTerms_addTerms, !sumTerms_mapMulNatTerms, sumTerms_mapNegTerms.
        unfold intSub, intMulNat.
        assert (ha1 : Z.of_N (aV * l) = (Z.of_N (aV * ad) * Z.of_N (l / ad))%Z)
          by (rewrite <- N2Z.inj_mul, <- N.mul_assoc, hm1; reflexivity).
        assert (hb1 : Z.of_N (bV * l) = (Z.of_N (bV * bd) * Z.of_N (l / bd))%Z)
          by (rewrite <- N2Z.inj_mul, <- N.mul_assoc, hm2; reflexivity).
        nia. }
      set (cc := intSub (intMulNat ac (l / ad)) (intMulNat bc (l / bd))) in *.
      destruct (l <=? 1); [inversion h; subst; clear h; split; assumption |].
      pose proof (reduceTwo_int_sound 40%nat l cc (p :: pr) env (Z.of_N aV - Z.of_N bV)%Z hlpos heq0) as h2.
      destruct (reduceTwo 40%nat l cc (p :: pr)) as [[d2 c2] ts2].
      destruct h2 as [hd2 heq2].
      destruct (d2 <=? 1); [inversion h; subst; clear h; split; assumption |].
      pose proof (reducePrime_int_sound 40%nat 3 d2 c2 ts2 env (Z.of_N aV - Z.of_N bV)%Z ltac:(lia) hd2 heq2) as h3.
      destruct (reducePrime 40%nat 3 d2 c2 ts2) as [[d3 c3] ts3].
      destruct h3 as [hd3 heq3].
      destruct (d3 <=? 1); [inversion h; subst; clear h; split; assumption |].
      pose proof (reducePrime_int_sound 20%nat 5 d3 c3 ts3 env (Z.of_N aV - Z.of_N bV)%Z ltac:(lia) hd3 heq3) as h5.
      destruct (reducePrime 20%nat 5 d3 c3 ts3) as [[d5 c5] ts5].
      inversion h; subst; clear h. exact h5.
Qed.

Lemma termsSortedFrom_sound : forall ts prev,
  termsSortedFrom prev ts = true ->
  (forall p, In p ts -> prev < fst p) /\ SortedKeys ts.
Proof.
  induction ts as [| [s k] rest IH]; intros prev h.
  - split; [intros ? [] | exact I].
  - cbn [termsSortedFrom] in h. apply andb_true_iff in h. destruct h as [Hlt Hrest].
    apply N.ltb_lt in Hlt. destruct (IH s Hrest) as [h1 h2].
    split; [| split; assumption].
    intros q [<- | hmr]; [cbn [fst]; exact Hlt | pose proof (h1 q hmr); lia].
Qed.

Lemma termsSortedB_sound (ts : list (N * Z)) (h : termsSortedB ts = true) : SortedKeys ts.
Proof.
  destruct ts as [| [s k] rest]; [exact I |].
  exact (termsSortedFrom_sound rest s h).
Qed.

Lemma symValWFB_sound (v : SymVal) (h : symValWFB v = true) : SymValWF v.
Proof.
  destruct v as [n | d c ts lb]; [exact I | exact (termsSortedB_sound ts h)].
Qed.

Lemma nat_ceil_div_mul (a b : N) (hb : 0 < b) : a <= ((a + b - 1) / b) * b.
Proof.
  pose proof (N.div_mod (a + b - 1) b ltac:(lia)) as hdm.
  pose proof (N.mod_lt (a + b - 1) b ltac:(lia)) as hml.
  nia.
Qed.

Lemma findBestSymAux_mem (defs : DefTable) :
  forall ts bs bk bhl bel,
    findBestSymAux defs bs bk bhl bel ts = (bs, bk) \/
    In (findBestSymAux defs bs bk bhl bel ts) ts.
Proof.
  induction ts as [| [s k] rest IH]; intros bs bk bhl bel.
  - left; reflexivity.
  - cbn [findBestSymAux].
    destruct (lookupDef s defs) as [[[shl sel _ _] _ _ _ _] |].
    + destruct (ivLtLex bhl bel shl sel).
      * destruct (IH s k shl sel) as [heq | hmem]; [right; left; symmetry; exact heq | right; right; exact hmem].
      * destruct (IH bs bk bhl bel) as [heq | hmem]; [left; exact heq | right; right; exact hmem].
    + destruct (IH bs bk bhl bel) as [heq | hmem]; [left; exact heq | right; right; exact hmem].
Qed.

Lemma findBestSym_mem (defs : DefTable) (ts : list (N * Z)) (bs : N) (bk : Z)
    (h : findBestSym defs ts = Some (bs, bk)) : In (bs, bk) ts.
Proof.
  destruct ts as [| [s0 k0] rest]; [discriminate |].
  cbn [findBestSym] in h.
  destruct (lookupDef s0 defs) as [[[h0 e0 _ _] _ _ _ _] |]; [| discriminate].
  inversion h as [Hfb].
  destruct (findBestSymAux_mem defs rest s0 k0 h0 e0) as [heq | hmem]; rewrite Hfb in *.
  - left; symmetry; exact heq.
  - right; exact hmem.
Qed.

Lemma findTop2SymAux_mem (defs : DefTable) :
  forall ts b1s b1k h1 e1 b2 p,
    In p (findTop2SymAux defs b1s b1k h1 e1 b2 ts) ->
    p = (b1s, b1k) \/
    (exists s2 k2 h2 e2, b2 = Some (s2, k2, h2, e2) /\ p = (s2, k2)) \/
    In p ts.
Proof.
  induction ts as [| [s k] rest IH]; intros b1s b1k h1 e1 b2 p hm.
  - destruct b2 as [[[[s2 k2] h2] e2] |]; cbn [findTop2SymAux In] in hm.
    + destruct hm as [<- | [<- | []]]; [left; reflexivity | right; left; exists s2, k2, h2, e2; split; reflexivity].
    + destruct hm as [<- | []]; left; reflexivity.
  - cbn [findTop2SymAux] in hm.
    destruct (lookupDef s defs) as [[[sh se _ _] _ _ _ _] |].
    + destruct (ivLtLex h1 e1 sh se).
      * destruct (IH s k sh se (Some (b1s, b1k, h1, e1)) p hm) as [h1e | [[s2 [k2 [h2 [e2 [hsome hpe]]]]] | hr]].
        -- right; right; left; symmetry; exact h1e.
        -- inversion hsome; subst; left; reflexivity.
        -- right; right; right; exact hr.
      * destruct b2 as [[[[s2 k2] h2] e2] |].
        -- destruct (ivLtLex h2 e2 sh se).
           ++ destruct (IH b1s b1k h1 e1 (Some (s, k, sh, se)) p hm) as [h1e | [[s3 [k3 [h3 [e3 [hsome hpe]]]]] | hr]].
              ** left; exact h1e.
              ** inversion hsome; subst; right; right; left; reflexivity.
              ** right; right; right; exact hr.
           ++ destruct (IH b1s b1k h1 e1 (Some (s2, k2, h2, e2)) p hm) as [h1e | [h2e | hr]].
              ** left; exact h1e.
              ** right; left; exact h2e.
              ** right; right; right; exact hr.
        -- destruct (IH b1s b1k h1 e1 (Some (s, k, sh, se)) p hm) as [h1e | [[s3 [k3 [h3 [e3 [hsome hpe]]]]] | hr]].
           ++ left; exact h1e.
           ++ inversion hsome; subst; right; right; left; reflexivity.
           ++ right; right; right; exact hr.
    + destruct (IH b1s b1k h1 e1 b2 p hm) as [h1e | [h2e | hr]];
        [left; exact h1e | right; left; exact h2e | right; right; right; exact hr].
Qed.

Lemma findTop2Sym_mem (defs : DefTable) (ts : list (N * Z)) (p : N * Z)
    (h : In p (findTop2Sym defs ts)) : In p ts.
Proof.
  destruct ts as [| [s0 k0] rest]; [cbn in h; contradiction |].
  cbn [findTop2Sym] in h.
  destruct (lookupDef s0 defs) as [[[h0 e0 _ _] _ _ _ _] |]; [| cbn in h; contradiction].
  destruct (findTop2SymAux_mem defs rest s0 k0 h0 e0 None p h) as [h1 | [[s2 [k2 [h2 [e2 [hnone _]]]]] | hr]].
  - left; symmetry; exact h1.
  - discriminate.
  - right; exact hr.
Qed.

Lemma abs_sum_other_le_bk (origLimit : N) (T env : N -> N) (hT : TierOk T)
    (defs : DefTable) (nextSid : N) (hdefs : DefsOk origLimit T env defs nextSid)
    (bs bkNat bhl bel factor : N) (hbk_pos : 0 < bkNat) :
  forall ts, SortedKeys ts -> allDomTerms defs bs bkNat bhl bel factor ts = true ->
    (forall k, In (bs, k) ts ->
      Z.abs_N (sumTerms env ts - k * Z.of_N (env bs)) * factor <= listLenN ts * (bkNat * scaleVal T bhl bel)) /\
    ((forall k, ~ In (bs, k) ts) ->
      Z.abs_N (sumTerms env ts) * factor <= listLenN ts * (bkNat * scaleVal T bhl bel)).
Proof.
  induction ts as [| [s k] rest IH]; intros hsk hall.
  - split; [intros _ [] | intros _; cbn; lia].
  - destruct hsk as [hlt hskr].
    cbn [allDomTerms] in hall. apply andb_true_iff in hall. destruct hall as [hok hrest].
    destruct (IH hskr hrest) as [ih1 ih2].
    assert (hnotmem : forall k', ~ In (s, k') rest) by (intros k' hm; pose proof (hlt (s, k') hm); cbn [fst] in *; lia).
    destruct (s =? bs) eqn:Hs.
    + apply N.eqb_eq in Hs. subst s.
      split.
      * intros k0 hm. destruct hm as [heq | hmr].
        -- inversion heq; subst k0; clear heq.
           cbn [sumTerms].
           replace (k * Z.of_N (env bs) + sumTerms env rest - k * Z.of_N (env bs))%Z with (sumTerms env rest) by lia.
           pose proof (ih2 hnotmem) as h1.
           assert (hlen : listLenN rest <= listLenN ((bs, k) :: rest)) by (unfold listLenN; cbn [List.length]; lia).
           eapply N.le_trans; [exact h1 | apply N.mul_le_mono_r; exact hlen].
        -- exfalso. exact (hnotmem k0 hmr).
      * intro hno. exfalso. exact (hno k (or_introl eq_refl)).
    + apply N.eqb_neq in Hs.
      destruct (lookupDef s defs) as [[[shl sel shh seh] v3 q x dxh] |] eqn:Hlk; [| discriminate].
      set (ratio := if bkNat =? 1 then intNatAbs k * factor else (intNatAbs k * factor + bkNat - 1) / bkNat) in *.
      set (mp := log3Ceil ratio) in *.
      pose proof (towerLeStrictRatio_sound T hT bhl bel shh seh mp hok) as hrat.
      pose proof (proj1 (proj2 (proj2 (proj2 hdefs s _ Hlk)))) as hs_le.
      cbn [sd_iv iv_hh iv_eh] in hs_le.
      assert (hceil : Z.abs_N k * factor <= ratio * bkNat).
      { unfold ratio, intNatAbs. destruct (bkNat =? 1) eqn:Hb1.
        - apply N.eqb_eq in Hb1. subst bkNat. lia.
        - exact (nat_ceil_div_mul (Z.abs_N k * factor) bkNat hbk_pos). }
      pose proof (log3Ceil_sound ratio) as hpow. fold mp in hpow.
      assert (hterm : Z.abs_N (k * Z.of_N (env s)) * factor <= bkNat * scaleVal T bhl bel).
      { rewrite Zabs2N.inj_mul, Zabs2N.id.
        replace (Z.abs_N k * env s * factor) with ((Z.abs_N k * factor) * env s) by ring.
        eapply N.le_trans; [apply N.mul_le_mono_r; exact hceil |].
        eapply N.le_trans; [apply N.mul_le_mono; [apply N.mul_le_mono_r; exact hpow | exact hs_le] |].
        replace (3 ^ mp * bkNat * scaleVal T shh seh) with (bkNat * (3 ^ mp * scaleVal T shh seh)) by ring.
        apply N.mul_le_mono_l; exact hrat. }
      assert (hlen : listLenN ((s, k) :: rest) = 1 + listLenN rest) by (unfold listLenN; cbn [List.length]; lia).
      set (M := bkNat * scaleVal T bhl bel) in *.
      split.
      * intros k0 hm. destruct hm as [heq | hmr]; [inversion heq; congruence |].
        pose proof (ih1 k0 hmr) as h1.
        cbn [sumTerms].
        replace (k * Z.of_N (env s) + sumTerms env rest - k0 * Z.of_N (env bs))%Z
          with (k * Z.of_N (env s) + (sumTerms env rest - k0 * Z.of_N (env bs)))%Z by lia.
        assert (htri : Z.abs_N (k * Z.of_N (env s) + (sumTerms env rest - k0 * Z.of_N (env bs))) <=
                       Z.abs_N (k * Z.of_N (env s)) + Z.abs_N (sumTerms env rest - k0 * Z.of_N (env bs))) by lia.
        nia.
      * intro hno.
        pose proof (ih2 (fun k0 hm => hno k0 (or_intror hm))) as h1.
        cbn [sumTerms].
        assert (htri : Z.abs_N (k * Z.of_N (env s) + sumTerms env rest) <=
                       Z.abs_N (k * Z.of_N (env s)) + Z.abs_N (sumTerms env rest)) by lia.
        nia.
Qed.

Lemma svDomSymBaseParts_int_sound (origLimit : N) (T env : N -> N) (hT : TierOk T)
    (defs : DefTable) (nextSid : N) (hdefs : DefsOk origLimit T env defs nextSid)
    (c : Z) (ts : list (N * Z)) (bs bk : N) (hsk : SortedKeys ts)
    (hdom : svDomSymBaseParts defs c ts = Some (bs, bk)) :
  0 < bk /\
  exists sd, lookupDef bs defs = Some sd /\
    scaleVal T (iv_hl (sd_iv sd)) (iv_el (sd_iv sd)) <= env bs /\
    env bs <= scaleVal T (iv_hh (sd_iv sd)) (iv_eh (sd_iv sd)) /\
    (Z.of_N (bk * env bs) <= 2 * (c + sumTerms env ts))%Z /\
    (2 * (c + sumTerms env ts) <= Z.of_N (3 * bk * env bs))%Z.
Proof.
  unfold svDomSymBaseParts in hdom.
  destruct (findBestSym defs ts) as [[bs0 bk0] |] eqn:Hfb; [| discriminate].
  destruct (intIsPos bk0) eqn:Hpos; [| discriminate]. cbn [negb] in hdom.
  destruct (lookupDef bs0 defs) as [[[bhl bel bhh beh] v3 q x dxh] |] eqn:Hlk; [| discriminate].
  set (bkNat := intNatAbs bk0) in *.
  set (factor := 2 * (listLenN ts + 1)) in *.
  set (okC := if intIsZero c then true
              else let cScaled := (intNatAbs c * factor + bkNat - 1) / bkNat in
                   let '(mkTowerIv _ _ chh ceh) := ivOfNat cScaled in
                   towerLeStrictRatio bhl bel chh ceh 0) in *.
  destruct (allDomTerms defs bs0 bkNat bhl bel factor ts && okC) eqn:Hok; [| discriminate].
  apply andb_true_iff in Hok. destruct Hok as [HokT HokC].
  inversion hdom; subst bs0 bk; clear hdom.
  apply intIsPos_iff in Hpos.
  assert (hbk_pos : 0 < bkNat) by (unfold bkNat, intNatAbs; lia).
  assert (hbk_eq : Z.of_N bkNat = bk0) by (unfold bkNat, intNatAbs; lia).
  pose proof (findBestSym_mem defs ts bs bk0 Hfb) as hmem.
  pose proof (proj1 (abs_sum_other_le_bk origLimit T env hT defs nextSid hdefs bs bkNat bhl bel factor hbk_pos ts hsk HokT) bk0 hmem) as hother.
  assert (hc_bnd : Z.abs_N c * factor <= bkNat * scaleVal T bhl bel).
  { unfold okC in HokC. destruct (intIsZero c) eqn:Hc0.
    - apply intIsZero_iff in Hc0. subst c. cbn. lia.
    - set (cScaled := (intNatAbs c * factor + bkNat - 1) / bkNat) in *.
      pose proof (ivOfNat_sound T cScaled) as hiv.
      destruct (ivOfNat cScaled) as [chl cel chh ceh].
      cbn [iv_hh iv_eh] in hiv.
      pose proof (towerLeStrictRatio_sound T hT bhl bel chh ceh 0 HokC) as hrat.
      rewrite N.pow_0_r, N.mul_1_l in hrat.
      pose proof (nat_ceil_div_mul (Z.abs_N c * factor) bkNat hbk_pos) as hceil.
      unfold intNatAbs in cScaled. fold cScaled in hceil.
      nia. }
  pose proof (proj2 hdefs bs _ Hlk) as [_ [hbs_lo [hbs_hi _]]].
  cbn [sd_iv iv_hl iv_el iv_hh iv_eh] in hbs_lo, hbs_hi.
  set (err := (c + (sumTerms env ts - bk0 * Z.of_N (env bs)))%Z).
  set (M := bkNat * scaleVal T bhl bel) in *.
  assert (herr_mul : Z.abs_N err * (2 * (listLenN ts + 1)) <= (listLenN ts + 1) * M).
  { assert (htri : Z.abs_N err <= Z.abs_N c + Z.abs_N (sumTerms env ts - bk0 * Z.of_N (env bs))) by (unfold err; lia).
    unfold factor in hc_bnd, hother. nia. }
  assert (herr_half : 2 * Z.abs_N err <= bkNat * env bs).
  { assert (hpos_len : 0 < listLenN ts + 1) by lia.
    assert (h1 : 2 * Z.abs_N err <= M) by nia.
    unfold M in h1. nia. }
  assert (hdecomp : (c + sumTerms env ts = Z.of_N (bkNat * env bs) + err)%Z) by (unfold err; nia).
  split; [exact hbk_pos |].
  exists (mkSymDef (mkTowerIv bhl bel bhh beh) v3 q x dxh).
  repeat split; [exact Hlk | exact hbs_lo | exact hbs_hi | nia | nia].
Qed.

Lemma ivFromDom_sound (origLimit : N) (T env : N -> N) (_hT : TierOk T)
    (defs : DefTable) (nextSid : N) (_hdefs : DefsOk origLimit T env defs nextSid)
    (den val bs bk : N) (iv : TowerIv) (hden_pos : 0 < den) (hbk_pos : 0 < bk)
    (sd : SymDef) (hlk : lookupDef bs defs = Some sd)
    (hlo_dom : bk * scaleVal T (iv_hl (sd_iv sd)) (iv_el (sd_iv sd)) <= 2 * (val * den))
    (hhi_dom : 2 * (val * den) <= 3 * bk * scaleVal T (iv_hh (sd_iv sd)) (iv_eh (sd_iv sd)))
    (h : ivFromDom defs den bs bk = Some iv) :
  scaleVal T (iv_hl iv) (iv_el iv) <= val /\ val <= scaleVal T (iv_hh iv) (iv_eh iv).
Proof.
  unfold ivFromDom in h. rewrite hlk in h.
  destruct sd as [[bhl bel bhh beh] v3 q x dxh].
  cbn [sd_iv iv_hl iv_el iv_hh iv_eh] in hlo_dom, hhi_dom, h.
  set (loOpt :=
    if bhl =? 1 then
      if 2 * den <=? bk then Some (1, bel + log3Floor (bk / (2 * den)))
      else let dDn := log3Ceil ((2 * den + bk - 1) / bk) in
           if dDn <? bel then Some (1, bel - dDn) else None
    else if bhl =? 11 then
      if (den <=? 100000000000000) && isTierLo bel then Some (11, bel - 1) else None
    else if 2 <=? bhl then
      if 2 * den <=? bk then Some (bhl, bel)
      else let dDn := log3Ceil ((2 * den + bk - 1) / bk) in
           if (2 <=? bel) && (dDn <=? (if 16 <=? bel then 14348907 else 3 ^ (bel - 1))) then
             Some (bhl, bel - 1)
           else None
    else None) in *.
  destruct loOpt as [[loh loe] |] eqn:HloO; [| discriminate].
  set (hiOpt :=
    if bhh =? 1 then
      if 3 * bk <=? 2 * den then
        let drop := log3Floor ((2 * den) / (3 * bk)) in Some (1, beh - drop)
      else let dUp := log3Ceil ((3 * bk + 2 * den - 1) / (2 * den)) in Some (1, beh + dUp)
    else if bhh =? 11 then
      if (bk <=? 100000000000000) && isTierHi beh then Some (11, beh + 1) else None
    else if 2 <=? bhh then
      if 3 * bk <=? 2 * den then Some (bhh, beh)
      else let dUp := log3Ceil ((3 * bk + 2 * den - 1) / (2 * den)) in
           if dUp <=? (if 15 <=? beh then 14348907 else 3 ^ beh) then Some (bhh, beh + 1) else None
    else None) in *.
  destruct hiOpt as [[hih hie] |] eqn:HhiO; [| discriminate].
  inversion h; subst iv; clear h. cbn [iv_hl iv_el iv_hh iv_eh].
  split.
  - (* Lower bound *)
    clear hiOpt HhiO hhi_dom. unfold loOpt in HloO; clear loOpt; cbv zeta in HloO.
    destruct (bhl =? 1) eqn:Hb1.
    + apply N.eqb_eq in Hb1. subst bhl.
      destruct (2 * den <=? bk) eqn:Hbig.
      * apply N.leb_le in Hbig. inversion HloO; subst loh loe; clear HloO.
        unfold scaleVal in hlo_dom |- *. change (1 =? 11) with false in hlo_dom |- *.
        rewrite !tower3_1 in hlo_dom |- *.
        assert (hqpos : 1 <= bk / (2 * den)) by (apply N.div_le_lower_bound; lia).
        pose proof (log3Floor_sound (bk / (2 * den)) hqpos) as hf3.
        pose proof (N.Div0.mul_div_le bk (2 * den)) as hmd.
        rewrite N.pow_add_r.
        assert (h1 : 2 * den * 3 ^ log3Floor (bk / (2 * den)) <= bk) by (clear -hf3 hmd; nia).
        assert (h2 : (2 * den) * (3 ^ bel * 3 ^ log3Floor (bk / (2 * den))) <= bk * 3 ^ bel)
          by (replace ((2 * den) * (3 ^ bel * 3 ^ log3Floor (bk / (2 * den))))
                with ((2 * den * 3 ^ log3Floor (bk / (2 * den))) * 3 ^ bel) by ring;
              apply N.mul_le_mono_r; exact h1).
        apply (proj2 (N.mul_le_mono_pos_l _ _ (2 * den) ltac:(lia))).
        eapply N.le_trans; [exact h2 | eapply N.le_trans; [exact hlo_dom | rewrite (N.mul_comm val den), N.mul_assoc; apply N.le_refl]].
      * set (dDn := log3Ceil ((2 * den + bk - 1) / bk)) in *.
        destruct (dDn <? bel) eqn:Hlt; [| discriminate]. apply N.ltb_lt in Hlt.
        inversion HloO; subst loh loe; clear HloO.
        unfold scaleVal in hlo_dom |- *. change (1 =? 11) with false in hlo_dom |- *.
        rewrite !tower3_1 in hlo_dom |- *.
        pose proof (nat_ceil_div_mul (2 * den) bk hbk_pos) as hceil.
        pose proof (log3Ceil_sound ((2 * den + bk - 1) / bk)) as hpow. fold dDn in hpow.
        assert (hpow_eq : 3 ^ (bel - dDn) * 3 ^ dDn = 3 ^ bel)
          by (rewrite <- N.pow_add_r; f_equal; lia).
        assert (h1 : 2 * den <= 3 ^ dDn * bk) by (clear -hceil hpow; nia).
        assert (h2 : (2 * den) * 3 ^ (bel - dDn) <= bk * 3 ^ bel)
          by (eapply N.le_trans; [apply N.mul_le_mono_r; exact h1 |
              rewrite <- hpow_eq; replace (3 ^ dDn * bk * 3 ^ (bel - dDn)) with (bk * (3 ^ (bel - dDn) * 3 ^ dDn)) by ring; apply N.le_refl]).
        apply (proj2 (N.mul_le_mono_pos_l _ _ (2 * den) ltac:(lia))).
        eapply N.le_trans; [exact h2 | eapply N.le_trans; [exact hlo_dom | rewrite (N.mul_comm val den), N.mul_assoc; apply N.le_refl]].
    + destruct (bhl =? 11) eqn:Hb11.
      * apply N.eqb_eq in Hb11. subst bhl.
        destruct ((den <=? 100000000000000) && isTierLo bel) eqn:Hok; [| discriminate].
        apply andb_true_iff in Hok. destruct Hok as [HdenB Htl]. apply N.leb_le in HdenB.
        inversion HloO; subst loh loe; clear HloO.
        unfold scaleVal in hlo_dom |- *. change (11 =? 11) with true in hlo_dom |- *.
        assert (h2den30 : 2 * den <= 3 ^ 30).
        { assert (hc : 200000000000000 <= 3 ^ 30) by (apply N.leb_le; vm_compute; reflexivity). lia. }
        assert (htstep : tierScale T (bel - 1) * 3 ^ 30 <= tierScale T bel).
        { unfold isTierLo in Htl. rewrite !orb_true_iff, !N.eqb_eq in Htl.
          destruct Htl as [[[[-> | ->] | ->] | ->] | ->];
            cbn [tierScale N.sub]; rewrite N.mul_comm; apply N.Div0.mul_div_le. }
        assert (h1 : (2 * den) * tierScale T (bel - 1) <= tierScale T bel) by (clear -h2den30 htstep; nia).
        assert (h2 : (2 * den) * tierScale T (bel - 1) <= bk * tierScale T bel) by (clear -h1 hbk_pos; nia).
        apply (proj2 (N.mul_le_mono_pos_l _ _ (2 * den) ltac:(lia))).
        eapply N.le_trans; [exact h2 | eapply N.le_trans; [exact hlo_dom | rewrite (N.mul_comm val den), N.mul_assoc; apply N.le_refl]].
      * destruct (2 <=? bhl) eqn:Hb2; [| discriminate]. apply N.leb_le in Hb2.
        destruct (2 * den <=? bk) eqn:Hbig.
        -- apply N.leb_le in Hbig. inversion HloO; subst loh loe; clear HloO.
           apply (proj2 (N.mul_le_mono_pos_l _ _ (2 * den) ltac:(lia))).
           eapply N.le_trans; [apply N.mul_le_mono_r; exact Hbig | eapply N.le_trans; [exact hlo_dom | rewrite (N.mul_comm val den), N.mul_assoc; apply N.le_refl]].
        -- set (dDn := log3Ceil ((2 * den + bk - 1) / bk)) in *.
           destruct ((2 <=? bel) && (dDn <=? (if 16 <=? bel then 14348907 else 3 ^ (bel - 1)))) eqn:Hok; [| discriminate].
           apply andb_true_iff in Hok. destruct Hok as [Hbel2 Hdd].
           apply N.leb_le in Hbel2. apply N.leb_le in Hdd.
           inversion HloO; subst loh loe; clear HloO.
           unfold scaleVal in hlo_dom |- *. rewrite Hb11 in hlo_dom |- *.
           assert (hdd3 : dDn <= 3 ^ (bel - 1)).
           { destruct (16 <=? bel) eqn:H16.
             - apply N.leb_le in H16.
               assert (h15 : 14348907 <= 3 ^ 15) by (apply N.leb_le; vm_compute; reflexivity).
               eapply N.le_trans; [exact Hdd | eapply N.le_trans; [exact h15 | apply N.pow_le_mono_r; lia]].
             - exact Hdd. }
           pose proof (nat_ceil_div_mul (2 * den) bk hbk_pos) as hceil.
           pose proof (log3Ceil_sound ((2 * den + bk - 1) / bk)) as hpow. fold dDn in hpow.
           assert (hstep : tower3 bhl (bel - 1) * 3 ^ dDn <= tower3 bhl bel).
           { pose proof (tower3_step_gap (bhl - 1) (bel - 1) ltac:(lia)) as hsg.
             replace (bel - 1 + 1) with bel in hsg by lia.
             set (bp := bhl - 1) in *. assert (hbhl' : bhl = bp + 1) by (unfold bp; lia).
             rewrite hbhl', !tower3_succ, <- N.pow_add_r. apply N.pow_le_mono_r; lia. }
           assert (h1 : 2 * den <= 3 ^ dDn * bk) by (clear -hceil hpow; nia).
           assert (h2 : (2 * den) * tower3 bhl (bel - 1) <= bk * tower3 bhl bel)
             by (eapply N.le_trans; [apply N.mul_le_mono_r; exact h1 |
                 replace (3 ^ dDn * bk * tower3 bhl (bel - 1)) with (bk * (tower3 bhl (bel - 1) * 3 ^ dDn)) by ring;
                 apply N.mul_le_mono_l; exact hstep]).
           apply (proj2 (N.mul_le_mono_pos_l _ _ (2 * den) ltac:(lia))).
           eapply N.le_trans; [exact h2 | eapply N.le_trans; [exact hlo_dom | rewrite (N.mul_comm val den), N.mul_assoc; apply N.le_refl]].
  - (* Upper bound *)
    clear loOpt HloO hlo_dom. unfold hiOpt in HhiO; clear hiOpt; cbv zeta in HhiO.
    destruct (bhh =? 1) eqn:Hb1.
    + apply N.eqb_eq in Hb1. subst bhh.
      destruct (3 * bk <=? 2 * den) eqn:Hdrop.
      * apply N.leb_le in Hdrop. inversion HhiO; subst hih hie; clear HhiO.
        unfold scaleVal in hhi_dom |- *. change (1 =? 11) with false in hhi_dom |- *.
        rewrite !tower3_1 in hhi_dom |- *.
        set (dr := log3Floor ((2 * den) / (3 * bk))) in *.
        assert (hqpos : 1 <= (2 * den) / (3 * bk)) by (apply N.div_le_lower_bound; lia).
        pose proof (log3Floor_sound ((2 * den) / (3 * bk)) hqpos) as hf3. fold dr in hf3.
        pose proof (N.Div0.mul_div_le (2 * den) (3 * bk)) as hmd.
        assert (hfac : 3 * bk * 3 ^ dr <= 2 * den) by (clear -hf3 hmd; nia).
        pose proof (pow3_pos dr) as h3dr.
        destruct (N.le_gt_cases dr beh) as [hdb | hdb].
        -- assert (hpow_eq : 3 ^ beh = 3 ^ (beh - dr) * 3 ^ dr)
             by (rewrite <- N.pow_add_r; f_equal; lia).
           assert (h1 : 2 * (val * den) <= (2 * den) * 3 ^ (beh - dr))
             by (eapply N.le_trans; [exact hhi_dom |
                 rewrite hpow_eq; replace (3 * bk * (3 ^ (beh - dr) * 3 ^ dr)) with ((3 * bk * 3 ^ dr) * 3 ^ (beh - dr)) by ring;
                 apply N.mul_le_mono_r; exact hfac]).
           apply (proj2 (N.mul_le_mono_pos_l _ _ (2 * den) ltac:(lia))).
           rewrite <- N.mul_assoc, (N.mul_comm den val). exact h1.
        -- assert (h0 : beh - dr = 0) by lia.
           assert (hval : val <= 3 ^ (beh - dr)).
           { rewrite h0, N.pow_0_r.
             pose proof (N.pow_le_mono_r 3 beh dr ltac:(lia) ltac:(lia)) as hlt.
             assert (h1 : 3 * bk * 3 ^ beh <= 3 * bk * 3 ^ dr) by (apply N.mul_le_mono_l; exact hlt).
             apply (proj2 (N.mul_le_mono_pos_l _ _ (2 * den) ltac:(lia))).
             rewrite N.mul_1_r, <- N.mul_assoc, (N.mul_comm den val).
             eapply N.le_trans; [exact hhi_dom | eapply N.le_trans; [exact h1 | exact hfac]]. }
           exact hval.
      * inversion HhiO; subst hih hie; clear HhiO.
        unfold scaleVal in hhi_dom |- *. change (1 =? 11) with false in hhi_dom |- *.
        rewrite !tower3_1 in hhi_dom |- *.
        set (dUp := log3Ceil ((3 * bk + 2 * den - 1) / (2 * den))) in *.
        pose proof (nat_ceil_div_mul (3 * bk) (2 * den) ltac:(lia)) as hceil.
        pose proof (log3Ceil_sound ((3 * bk + 2 * den - 1) / (2 * den))) as hpow. fold dUp in hpow.
        rewrite N.pow_add_r.
        assert (h1 : 3 * bk <= 3 ^ dUp * (2 * den)) by (clear -hceil hpow; nia).
        assert (h2 : 2 * (val * den) <= (2 * den) * (3 ^ beh * 3 ^ dUp))
          by (eapply N.le_trans; [exact hhi_dom |
              eapply N.le_trans; [apply N.mul_le_mono_r; exact h1 |
              replace (3 ^ dUp * (2 * den) * 3 ^ beh) with ((2 * den) * (3 ^ beh * 3 ^ dUp)) by ring; apply N.le_refl]]).
        apply (proj2 (N.mul_le_mono_pos_l _ _ (2 * den) ltac:(lia))).
        rewrite <- N.mul_assoc, (N.mul_comm den val). exact h2.
    + destruct (bhh =? 11) eqn:Hb11.
      * apply N.eqb_eq in Hb11. subst bhh.
        destruct ((bk <=? 100000000000000) && isTierHi beh) eqn:Hok; [| discriminate].
        apply andb_true_iff in Hok. destruct Hok as [HbkB Hth]. apply N.leb_le in HbkB.
        inversion HhiO; subst hih hie; clear HhiO.
        unfold scaleVal in hhi_dom |- *. change (11 =? 11) with true in hhi_dom |- *.
        assert (h3bk30 : 3 * bk <= 2 * 3 ^ 30).
        { assert (hc : 300000000000000 <= 2 * 3 ^ 30) by (apply N.leb_le; vm_compute; reflexivity). lia. }
        assert (htstep : 3 ^ 30 * tierScale T beh <= tierScale T (beh + 1)).
        { unfold isTierHi in Hth. rewrite !orb_true_iff, !N.eqb_eq in Hth.
          destruct Hth as [[[[-> | ->] | ->] | ->] | ->]; cbn [tierScale N.add]; apply N.le_refl. }
        assert (h1 : 3 * bk * tierScale T beh <= 2 * (3 ^ 30 * tierScale T beh))
          by (replace (2 * (3 ^ 30 * tierScale T beh)) with ((2 * 3 ^ 30) * tierScale T beh) by ring;
              apply N.mul_le_mono_r; exact h3bk30).
        assert (hfin : 2 * val <= 2 * tierScale T (beh + 1)).
        { eapply N.le_trans; [| eapply N.le_trans; [exact hhi_dom | eapply N.le_trans; [exact h1 | apply N.mul_le_mono_l; exact htstep]]].
          clear -hden_pos; nia. }
        lia.
      * destruct (2 <=? bhh) eqn:Hb2; [| discriminate]. apply N.leb_le in Hb2.
        destruct (3 * bk <=? 2 * den) eqn:Hsm.
        -- apply N.leb_le in Hsm. inversion HhiO; subst hih hie; clear HhiO.
           apply (proj2 (N.mul_le_mono_pos_l _ _ (2 * den) ltac:(lia))).
           rewrite <- N.mul_assoc, (N.mul_comm den val).
           eapply N.le_trans; [exact hhi_dom | apply N.mul_le_mono_r; exact Hsm].
        -- set (dUp := log3Ceil ((3 * bk + 2 * den - 1) / (2 * den))) in *.
           destruct (dUp <=? (if 15 <=? beh then 14348907 else 3 ^ beh)) eqn:Hdu; [| discriminate].
           apply N.leb_le in Hdu. inversion HhiO; subst hih hie; clear HhiO.
           unfold scaleVal in hhi_dom |- *. rewrite Hb11 in hhi_dom |- *.
           assert (hdu3 : dUp <= 3 ^ beh).
           { destruct (15 <=? beh) eqn:H15.
             - apply N.leb_le in H15.
               assert (h15 : 14348907 <= 3 ^ 15) by (apply N.leb_le; vm_compute; reflexivity).
               eapply N.le_trans; [exact Hdu | eapply N.le_trans; [exact h15 | apply N.pow_le_mono_r; lia]].
             - exact Hdu. }
           pose proof (nat_ceil_div_mul (3 * bk) (2 * den) ltac:(lia)) as hceil.
           pose proof (log3Ceil_sound ((3 * bk + 2 * den - 1) / (2 * den))) as hpow. fold dUp in hpow.
           assert (hstep : 3 ^ dUp * tower3 bhh beh <= tower3 bhh (beh + 1)).
           { pose proof (tower3_step_gap (bhh - 1) beh ltac:(lia)) as hsg.
             set (bp := bhh - 1) in *. assert (hbhh' : bhh = bp + 1) by (unfold bp; lia).
             rewrite hbhh', !tower3_succ, N.mul_comm, <- N.pow_add_r. apply N.pow_le_mono_r; lia. }
           assert (h1 : 3 * bk <= 3 ^ dUp * (2 * den)) by (clear -hceil hpow; nia).
           assert (h2 : 2 * (val * den) <= (2 * den) * tower3 bhh (beh + 1))
             by (eapply N.le_trans; [exact hhi_dom |
                 eapply N.le_trans; [apply N.mul_le_mono_r; exact h1 |
                 replace (3 ^ dUp * (2 * den) * tower3 bhh beh) with ((2 * den) * (3 ^ dUp * tower3 bhh beh)) by ring;
                 apply N.mul_le_mono_l; exact hstep]]).
           apply (proj2 (N.mul_le_mono_pos_l _ _ (2 * den) ltac:(lia))).
           rewrite <- N.mul_assoc, (N.mul_comm den val). exact h2.
Qed.

Lemma svIvBoundsBase_sound (origLimit : N) (T env : N -> N) (hT : TierOk T)
    (defs : DefTable) (nextSid : N) (hdefs : DefsOk origLimit T env defs nextSid)
    (v : SymVal) (val : N) (iv : TowerIv)
    (hv : evalSymVal env v val) (wf : SymValWF v)
    (h : svIvBoundsBase defs v = Some iv) :
  scaleVal T (iv_hl iv) (iv_el iv) <= val /\ val <= scaleVal T (iv_hh iv) (iv_eh iv).
Proof.
  destruct v as [n | den c ts lb].
  - cbn [evalSymVal] in hv. subst n. cbn [svIvBoundsBase] in h. inversion h; subst iv; clear h.
    pose proof (ivOfNat_sound T val) as [_ [_ [h1 h2]]]. split; assumption.
  - cbn [svIvBoundsBase] in h.
    destruct (svDomSymBase defs (SVSym den c ts lb)) as [[bs bk] |] eqn:Hdom; [| discriminate].
    destruct (svDomSymBaseParts_int_sound origLimit T env hT defs nextSid hdefs c ts bs bk wf Hdom)
      as [hbk_pos [sd [hlk [hlo [hhi [hlo_i hhi_i]]]]]].
    destruct hv as [hden_pos [_ hveq]].
    rewrite <- hveq in hlo_i, hhi_i.
    assert (hlo_n : bk * scaleVal T (iv_hl (sd_iv sd)) (iv_el (sd_iv sd)) <= 2 * (val * den)) by nia.
    assert (hhi_n : 2 * (val * den) <= 3 * bk * scaleVal T (iv_hh (sd_iv sd)) (iv_eh (sd_iv sd))) by nia.
    exact (ivFromDom_sound origLimit T env hT defs nextSid hdefs den val bs bk iv hden_pos hbk_pos sd hlk hlo_n hhi_n h).
Qed.

Lemma symStrictRatio1_sound (origLimit : N) (T env : N -> N) (hT : TierOk T)
    (defs : DefTable) (nextSid : N) (hdefs : DefsOk origLimit T env defs nextSid)
    (sa sb multPow3 : N)
    (h : symStrictRatio1 defs sa sb multPow3 = true) :
  3 ^ multPow3 * env sb <= env sa.
Proof.
  unfold symStrictRatio1 in h.
  destruct (sa =? sb) eqn:Hsame.
  - apply N.eqb_eq in Hsame. apply N.eqb_eq in h. subst. rewrite N.pow_0_r. lia.
  - destruct (lookupDef sa defs) as [[iva v3a qa xa dxa] |] eqn:Hlka; [| discriminate].
    destruct (lookupDef sb defs) as [[ivb v3b qb xb dxb] |] eqn:Hlkb; [| discriminate].
    destruct (towerLeStrictRatio (iv_hl iva) (iv_el iva) (iv_hh ivb) (iv_eh ivb) multPow3) eqn:Hfast.
    + pose proof (towerLeStrictRatio_sound T hT (iv_hl iva) (iv_el iva) (iv_hh ivb) (iv_eh ivb) multPow3 Hfast) as hrat.
      pose proof (proj1 (proj2 (proj2 hdefs sa _ Hlka))) as ha_lo.
      pose proof (proj1 (proj2 (proj2 (proj2 hdefs sb _ Hlkb)))) as hb_hi.
      cbn [sd_iv] in ha_lo, hb_hi. nia.
    + destruct (((iv_hl iva <? 11) && (iv_hl ivb <? 11)) && (0 <? dxa)) eqn:H11; [| discriminate].
      cbn [negb] in h.
      apply andb_true_iff in H11. destruct H11 as [H11ab Hdxa].
      apply andb_true_iff in H11ab. destruct H11ab as [Ha11 Hb11].
      apply N.ltb_lt in Ha11. apply N.ltb_lt in Hb11. apply N.ltb_lt in Hdxa.
      destruct ((iv_hh iva <? iv_hl ivb) || (iv_hh ivb <? iv_hl iva)) eqn:Hov; [discriminate |].
      destruct (symValWFB xb) eqn:Hwxb; [| discriminate]. cbn [negb] in h.
      destruct (svSubDiff qa qb) as [[[dend dc] dts] |] eqn:Hdiff; [| discriminate].
      destruct (svIvBoundsBase defs (svAddNat xb dxb)) as [[xbl xble xbh xbe] |] eqn:Hxiv; [| discriminate].
      destruct ((dend =? 0) || negb (termsSortedB dts)) eqn:Hds; [discriminate |].
      apply orb_false_iff in Hds. destruct Hds as [Hdn0 Hdsrt].
      apply negb_false_iff in Hdsrt.
      destruct (svDomSymBaseParts defs dc dts) as [[sdq kdq] |] eqn:Hdom; [| discriminate].
      destruct (lookupDef sdq defs) as [[[hl el shh seh] v3d qd xd dxd] |] eqn:Hlkd; [| discriminate].
      destruct (((2 <=? hl) && (hl <? 11)) && (2 <=? el)) eqn:Hhl; [| discriminate].
      cbn [negb] in h.
      apply andb_true_iff in Hhl. destruct Hhl as [Hhl211 Hel2].
      apply andb_true_iff in Hhl211. destruct Hhl211 as [Hhl2 Hhl11].
      apply N.leb_le in Hhl2. apply N.ltb_lt in Hhl11. apply N.leb_le in Hel2.
      set (lg := log3Ceil (2 * dend)) in *.
      destruct (lg <=? (if 16 <=? el then 14348907 else 3 ^ (el - 1))) eqn:Hlg; [| discriminate].
      cbn [negb] in h. apply N.leb_le in Hlg.
      destruct (proj2 (proj2 (proj2 (proj2 hdefs sa _ Hlka))) Ha11) as [qA [xA [hqA [_ [_ hea_eq]]]]].
      destruct (proj2 (proj2 (proj2 (proj2 hdefs sb _ Hlkb))) Hb11) as [qB [xB [hqB [hxB [_ heb_eq]]]]].
      cbn [sd_q sd_x sd_dxh] in hqA, hqB, hxB, hea_eq, heb_eq.
      destruct (svSubDiff_sound env qa qb qA qB hqA hqB dend dc dts Hdiff) as [hdend_pos hdiff_eq].
      destruct (svDomSymBaseParts_int_sound origLimit T env hT defs nextSid hdefs dc dts sdq kdq
                  (termsSortedB_sound dts Hdsrt) Hdom) as [hkdq_pos [sd_dom [hlk_d [hdom_lo [_ [hdom_i _]]]]]].
      rewrite Hlkd in hlk_d. inversion hlk_d; subst sd_dom; clear hlk_d.
      cbn [sd_iv iv_hl iv_el] in hdom_lo.
      unfold scaleVal in hdom_lo.
      replace (hl =? 11) with false in hdom_lo by (symmetry; apply N.eqb_neq; lia).
      assert (hlg3 : lg <= 3 ^ (el - 1)).
      { destruct (16 <=? el) eqn:H16.
        - apply N.leb_le in H16.
          assert (h15 : 14348907 <= 3 ^ 15) by (apply N.leb_le; vm_compute; reflexivity).
          eapply N.le_trans; [exact Hlg | eapply N.le_trans; [exact h15 | apply N.pow_le_mono_r; lia]].
        - exact Hlg. }
      pose proof (log3Ceil_sound (2 * dend)) as h2dend_le. fold lg in h2dend_le.
      assert (htower_step : tower3 hl (el - 1) * (2 * dend) <= kdq * env sdq).
      { assert (hstep : tower3 hl (el - 1) * 3 ^ lg <= tower3 hl el).
        { pose proof (tower3_step_gap (hl - 1) (el - 1) ltac:(lia)) as hsg.
          replace (el - 1 + 1) with el in hsg by lia.
          set (hp := hl - 1) in *. assert (hhl' : hl = hp + 1) by (unfold hp; lia).
          rewrite hhl', !tower3_succ, <- N.pow_add_r. apply N.pow_le_mono_r; lia. }
        assert (h1 : tower3 hl (el - 1) * (2 * dend) <= tower3 hl el)
          by (eapply N.le_trans; [apply N.mul_le_mono_l; exact h2dend_le | exact hstep]).
        clear -h1 hdom_lo hkdq_pos; nia. }
      assert (hq_sub : qB + tower3 hl (el - 1) <= qA) by (clear -htower_step hdom_i hdiff_eq hdend_pos; nia).
      destruct (svAddNat_sound env xb xB dxb hxB (symValWFB_sound xb Hwxb)) as [hxa_ev hxa_wf].
      pose proof (proj2 (svIvBoundsBase_sound origLimit T env hT defs nextSid hdefs (svAddNat xb dxb) (xB + dxb) _ hxa_ev hxa_wf Hxiv)) as hxb_hi.
      cbn [iv_hh iv_eh] in hxb_hi.
      assert (hxb_pow : exists pad : N, multPow3 + pad <= tower3 hl (el - 1) /\ xB + dxb <= 3 ^ pad).
      { destruct (xbh =? 0) eqn:Hx0.
        - apply N.eqb_eq in Hx0. subst xbh.
          pose proof (towerLeStrictRatio_sound T hT hl (el - 1) 0 (multPow3 + log3Ceil (xbe + 1)) 0 h) as hrt.
          unfold scaleVal in hrt, hxb_hi.
          replace (hl =? 11) with false in hrt by (symmetry; apply N.eqb_neq; lia).
          change (0 =? 11) with false in hrt, hxb_hi.
          rewrite tower3_0, N.pow_0_r, N.mul_1_l in hrt. rewrite tower3_0 in hxb_hi.
          exists (log3Ceil (xbe + 1)). split; [exact hrt |].
          eapply N.le_trans; [| apply log3Ceil_sound]; lia.
        - destruct (xbh =? 1) eqn:Hx1.
          + apply N.eqb_eq in Hx1. subst xbh.
            pose proof (towerLeStrictRatio_sound T hT hl (el - 1) 0 (multPow3 + xbe) 0 h) as hrt.
            unfold scaleVal in hrt, hxb_hi.
            replace (hl =? 11) with false in hrt by (symmetry; apply N.eqb_neq; lia).
            change (0 =? 11) with false in hrt. change (1 =? 11) with false in hxb_hi.
            rewrite tower3_0, N.pow_0_r, N.mul_1_l in hrt. rewrite tower3_1 in hxb_hi.
            exists xbe. split; [exact hrt | exact hxb_hi].
          + destruct ((xbh <? 11) && (multPow3 <=? 1000000)) eqn:Hx11; [| discriminate].
            apply andb_true_iff in Hx11. destruct Hx11 as [Hxl11 Hmle].
            apply N.ltb_lt in Hxl11. apply N.leb_le in Hmle.
            apply andb_true_iff in h. destruct h as [Hmp_ok Hrt_b].
            apply N.leb_le in Hmp_ok.
            apply N.eqb_neq in Hx0. apply N.eqb_neq in Hx1.
            assert (hmp_le : multPow3 + 1 <= 3 ^ xbe).
            { destruct (15 <=? xbe) eqn:H15.
              - apply N.leb_le in H15.
                assert (h15 : 14348907 <= 3 ^ 15) by (apply N.leb_le; vm_compute; reflexivity).
                eapply N.le_trans; [exact Hmp_ok | eapply N.le_trans; [exact h15 | apply N.pow_le_mono_r; lia]].
              - exact Hmp_ok. }
            pose proof (towerLeStrictRatio_sound T hT hl (el - 1) (xbh - 1) (xbe + 1) 0 Hrt_b) as hrt.
            unfold scaleVal in hrt, hxb_hi.
            replace (hl =? 11) with false in hrt by (symmetry; apply N.eqb_neq; lia).
            replace (xbh - 1 =? 11) with false in hrt by (symmetry; apply N.eqb_neq; lia).
            replace (xbh =? 11) with false in hxb_hi by (symmetry; apply N.eqb_neq; lia).
            rewrite N.pow_0_r, N.mul_1_l in hrt.
            pose proof (tower3_step_gap (xbh - 1) xbe ltac:(lia)) as hsg.
            exists (tower3 (xbh - 1) xbe). split; [lia |].
            replace xbh with ((xbh - 1) + 1) in hxb_hi by lia.
            rewrite tower3_succ in hxb_hi. exact hxb_hi. }
      destruct hxb_pow as [pad [hpad_le hxb_le]].
      rewrite hea_eq, heb_eq.
      assert (hpow_le : 3 ^ (qB + (multPow3 + pad)) <= 3 ^ qA)
        by (apply N.pow_le_mono_r; lia).
      rewrite !N.pow_add_r in hpow_le.
      eapply N.le_trans; [apply N.mul_le_mono_l; apply N.mul_le_mono_l; exact hxb_le |].
      replace (3 ^ multPow3 * (3 ^ qB * 3 ^ pad)) with (3 ^ qB * (3 ^ multPow3 * 3 ^ pad)) by ring.
      eapply N.le_trans; [exact hpow_le | clear -Hdxa; nia].
Qed.

Lemma abs_sum_other_le_rec1 (origLimit : N) (T env : N -> N) (hT : TierOk T)
    (defs : DefTable) (nextSid : N) (hdefs : DefsOk origLimit T env defs nextSid)
    (bs bkNat factor : N) (hbk_pos : 0 < bkNat) :
  forall ts, SortedKeys ts -> allDomTermsRec1 defs bs bkNat factor ts = true ->
    (forall k, In (bs, k) ts ->
      Z.abs_N (sumTerms env ts - k * Z.of_N (env bs)) * factor <= listLenN ts * (bkNat * env bs)) /\
    ((forall k, ~ In (bs, k) ts) ->
      Z.abs_N (sumTerms env ts) * factor <= listLenN ts * (bkNat * env bs)).
Proof.
  induction ts as [| [s k] rest IH]; intros hsk hall.
  - split; [intros _ [] | intros _; cbn; lia].
  - destruct hsk as [hlt hskr].
    cbn [allDomTermsRec1] in hall. apply andb_true_iff in hall. destruct hall as [hok hrest].
    destruct (IH hskr hrest) as [ih1 ih2].
    assert (hnotmem : forall k', ~ In (s, k') rest) by (intros k' hm; pose proof (hlt (s, k') hm); cbn [fst] in *; lia).
    destruct (s =? bs) eqn:Hs.
    + apply N.eqb_eq in Hs. subst s.
      split.
      * intros k0 hm. destruct hm as [heq | hmr].
        -- inversion heq; subst k0; clear heq.
           cbn [sumTerms].
           replace (k * Z.of_N (env bs) + sumTerms env rest - k * Z.of_N (env bs))%Z with (sumTerms env rest) by lia.
           pose proof (ih2 hnotmem) as h1.
           assert (hlen : listLenN rest <= listLenN ((bs, k) :: rest)) by (unfold listLenN; cbn [List.length]; lia).
           eapply N.le_trans; [exact h1 | apply N.mul_le_mono_r; exact hlen].
        -- exfalso. exact (hnotmem k0 hmr).
      * intro hno. exfalso. exact (hno k (or_introl eq_refl)).
    + apply N.eqb_neq in Hs.
      set (ratio := if bkNat =? 1 then intNatAbs k * factor else (intNatAbs k * factor + bkNat - 1) / bkNat) in *.
      set (mp := log3Ceil ratio) in *.
      pose proof (symStrictRatio1_sound origLimit T env hT defs nextSid hdefs bs s mp hok) as hrat.
      assert (hceil : Z.abs_N k * factor <= ratio * bkNat).
      { unfold ratio, intNatAbs. destruct (bkNat =? 1) eqn:Hb1.
        - apply N.eqb_eq in Hb1. subst bkNat. lia.
        - exact (nat_ceil_div_mul (Z.abs_N k * factor) bkNat hbk_pos). }
      pose proof (log3Ceil_sound ratio) as hpow. fold mp in hpow.
      assert (hterm : Z.abs_N (k * Z.of_N (env s)) * factor <= bkNat * env bs).
      { rewrite Zabs2N.inj_mul, Zabs2N.id.
        replace (Z.abs_N k * env s * factor) with ((Z.abs_N k * factor) * env s) by ring.
        eapply N.le_trans; [apply N.mul_le_mono_r; exact hceil |].
        eapply N.le_trans; [apply N.mul_le_mono_r; apply N.mul_le_mono_r; exact hpow |].
        replace (3 ^ mp * bkNat * env s) with (bkNat * (3 ^ mp * env s)) by ring.
        apply N.mul_le_mono_l; exact hrat. }
      assert (hlen : listLenN ((s, k) :: rest) = 1 + listLenN rest) by (unfold listLenN; cbn [List.length]; lia).
      set (M := bkNat * env bs) in *.
      split.
      * intros k0 hm. destruct hm as [heq | hmr]; [inversion heq; congruence |].
        pose proof (ih1 k0 hmr) as h1.
        cbn [sumTerms].
        replace (k * Z.of_N (env s) + sumTerms env rest - k0 * Z.of_N (env bs))%Z
          with (k * Z.of_N (env s) + (sumTerms env rest - k0 * Z.of_N (env bs)))%Z by lia.
        assert (htri : Z.abs_N (k * Z.of_N (env s) + (sumTerms env rest - k0 * Z.of_N (env bs))) <=
                       Z.abs_N (k * Z.of_N (env s)) + Z.abs_N (sumTerms env rest - k0 * Z.of_N (env bs))) by lia.
        nia.
      * intro hno.
        pose proof (ih2 (fun k0 hm => hno k0 (or_intror hm))) as h1.
        cbn [sumTerms].
        assert (htri : Z.abs_N (k * Z.of_N (env s) + sumTerms env rest) <=
                       Z.abs_N (k * Z.of_N (env s)) + Z.abs_N (sumTerms env rest)) by lia.
        nia.
Qed.

Lemma tryDomCands1_sound (origLimit : N) (T env : N -> N) (hT : TierOk T)
    (defs : DefTable) (nextSid : N) (hdefs : DefsOk origLimit T env defs nextSid)
    (c : Z) (ts : list (N * Z)) (hsk : SortedKeys ts) :
  forall cands bs bk,
    (forall p, In p cands -> In p ts) ->
    tryDomCands1 defs c ts (2 * (listLenN ts + 1)) cands = Some (bs, bk) ->
    0 < bk /\
    exists sd, lookupDef bs defs = Some sd /\
      scaleVal T (iv_hl (sd_iv sd)) (iv_el (sd_iv sd)) <= env bs /\
      env bs <= scaleVal T (iv_hh (sd_iv sd)) (iv_eh (sd_iv sd)) /\
      (Z.of_N (bk * env bs) <= 2 * (c + sumTerms env ts))%Z /\
      (2 * (c + sumTerms env ts) <= Z.of_N (3 * bk * env bs))%Z.
Proof.
  induction cands as [| [bs0 bk0] rest IH]; intros bs bk hsub h; [discriminate |].
  assert (hsub_r : forall p, In p rest -> In p ts) by (intros p hp; exact (hsub p (or_intror hp))).
  cbn [tryDomCands1] in h.
  destruct (intIsPos bk0) eqn:Hpos; [| exact (IH bs bk hsub_r h)].
  cbn [negb] in h.
  destruct (lookupDef bs0 defs) as [[[bhl bel bhh beh] v3 q x dxh] |] eqn:Hlk;
    [| exact (IH bs bk hsub_r h)].
  set (bkNat := intNatAbs bk0) in *.
  set (factor := 2 * (listLenN ts + 1)) in *.
  set (okC := if intIsZero c then true
              else let cScaled := (intNatAbs c * factor + bkNat - 1) / bkNat in
                   let '(mkTowerIv _ _ chh ceh) := ivOfNat cScaled in
                   towerLeStrictRatio bhl bel chh ceh 0) in *.
  destruct (okC && allDomTermsRec1 defs bs0 bkNat factor ts) eqn:Hok;
    [| exact (IH bs bk hsub_r h)].
  apply andb_true_iff in Hok. destruct Hok as [HokC HokT].
  inversion h; subst bs0 bk; clear h.
  apply intIsPos_iff in Hpos.
  assert (hbk_pos : 0 < bkNat) by (unfold bkNat, intNatAbs; lia).
  assert (hbk_eq : Z.of_N bkNat = bk0) by (unfold bkNat, intNatAbs; lia).
  pose proof (proj2 hdefs bs _ Hlk) as [_ [hbs_lo [hbs_hi _]]].
  cbn [sd_iv iv_hl iv_el iv_hh iv_eh] in hbs_lo, hbs_hi.
  assert (hmem : In (bs, bk0) ts) by exact (hsub (bs, bk0) (or_introl eq_refl)).
  pose proof (proj1 (abs_sum_other_le_rec1 origLimit T env hT defs nextSid hdefs bs bkNat factor hbk_pos ts hsk HokT) bk0 hmem) as hother.
  assert (hc_bnd : Z.abs_N c * factor <= bkNat * env bs).
  { unfold okC in HokC. destruct (intIsZero c) eqn:Hc0.
    - apply intIsZero_iff in Hc0. subst c. cbn. lia.
    - set (cScaled := (intNatAbs c * factor + bkNat - 1) / bkNat) in *.
      pose proof (ivOfNat_sound T cScaled) as hiv.
      destruct (ivOfNat cScaled) as [chl cel chh ceh].
      cbn [iv_hh iv_eh] in hiv.
      pose proof (towerLeStrictRatio_sound T hT bhl bel chh ceh 0 HokC) as hrat.
      rewrite N.pow_0_r, N.mul_1_l in hrat.
      pose proof (nat_ceil_div_mul (Z.abs_N c * factor) bkNat hbk_pos) as hceil.
      unfold intNatAbs in cScaled. fold cScaled in hceil.
      nia. }
  set (err := (c + (sumTerms env ts - bk0 * Z.of_N (env bs)))%Z).
  set (M := bkNat * env bs) in *.
  assert (herr_mul : Z.abs_N err * (2 * (listLenN ts + 1)) <= (listLenN ts + 1) * M).
  { assert (htri : Z.abs_N err <= Z.abs_N c + Z.abs_N (sumTerms env ts - bk0 * Z.of_N (env bs))) by (unfold err; lia).
    unfold factor in hc_bnd, hother. nia. }
  assert (herr_half : 2 * Z.abs_N err <= M) by nia.
  unfold M in herr_half.
  assert (hdecomp : (c + sumTerms env ts = Z.of_N (bkNat * env bs) + err)%Z) by (unfold err; nia).
  split; [exact hbk_pos |].
  exists (mkSymDef (mkTowerIv bhl bel bhh beh) v3 q x dxh).
  repeat split; [exact Hlk | exact hbs_lo | exact hbs_hi | nia | nia].
Qed.

Lemma svDomSym_sound (origLimit : N) (T env : N -> N) (hT : TierOk T)
    (defs : DefTable) (nextSid : N) (hdefs : DefsOk origLimit T env defs nextSid)
    (den : N) (c : Z) (ts : list (N * Z)) (lb val bs bk : N)
    (hv : evalSymVal env (SVSym den c ts lb) val) (hsk : SortedKeys ts)
    (hdom : svDomSym defs (SVSym den c ts lb) = Some (bs, bk)) :
  0 < bk /\
  exists sd, lookupDef bs defs = Some sd /\
    bk * env bs <= 2 * (val * den) /\
    2 * (val * den) <= 3 * bk * env bs /\
    bk * scaleVal T (iv_hl (sd_iv sd)) (iv_el (sd_iv sd)) <= 2 * (val * den) /\
    2 * (val * den) <= 3 * bk * scaleVal T (iv_hh (sd_iv sd)) (iv_eh (sd_iv sd)).
Proof.
  cbn [svDomSym] in hdom.
  destruct hv as [_ [_ hveq]].
  destruct (svDomSymBase defs (SVSym den c ts lb)) as [[bs0 bk0] |] eqn:Hbase.
  - inversion hdom; subst bs0 bk0; clear hdom.
    destruct (svDomSymBaseParts_int_sound origLimit T env hT defs nextSid hdefs c ts bs bk hsk Hbase)
      as [hbk_pos [sd [hlk [hlo [hhi [hlo_i hhi_i]]]]]].
    rewrite <- hveq in hlo_i, hhi_i.
    split; [exact hbk_pos |].
    exists sd. repeat split; first [exact hlk | nia].
  - destruct (tryDomCands1_sound origLimit T env hT defs nextSid hdefs c ts hsk
                (findTop2Sym defs ts) bs bk (findTop2Sym_mem defs ts) hdom)
      as [hbk_pos [sd [hlk [hlo [hhi [hlo_i hhi_i]]]]]].
    rewrite <- hveq in hlo_i, hhi_i.
    split; [exact hbk_pos |].
    exists sd. repeat split; first [exact hlk | nia].
Qed.

Lemma svIvBounds_sound (origLimit : N) (T env : N -> N) (hT : TierOk T)
    (defs : DefTable) (nextSid : N) (hdefs : DefsOk origLimit T env defs nextSid)
    (v : SymVal) (val : N) (iv : TowerIv)
    (hv : evalSymVal env v val) (wf : SymValWF v)
    (h : svIvBounds defs v = Some iv) :
  scaleVal T (iv_hl iv) (iv_el iv) <= val /\ val <= scaleVal T (iv_hh iv) (iv_eh iv).
Proof.
  destruct v as [n | den c ts lb].
  - cbn [evalSymVal] in hv. subst n. cbn [svIvBounds] in h. inversion h; subst iv; clear h.
    pose proof (ivOfNat_sound T val) as [_ [_ [h1 h2]]]. split; assumption.
  - cbn [svIvBounds] in h.
    destruct (svDomSym defs (SVSym den c ts lb)) as [[bs bk] |] eqn:Hdom; [| discriminate].
    destruct (svDomSym_sound origLimit T env hT defs nextSid hdefs den c ts lb val bs bk hv wf Hdom)
      as [hbk_pos [sd [hlk [_ [_ [hlo_s hhi_s]]]]]].
    exact (ivFromDom_sound origLimit T env hT defs nextSid hdefs den val bs bk iv (proj1 hv) hbk_pos sd hlk hlo_s hhi_s h).
Qed.

Lemma svIsGeSlow_sound (origLimit : N) (T env : N -> N) (hT : TierOk T)
    (defs : DefTable) (nextSid : N) (hdefs : DefsOk origLimit T env defs nextSid)
    (v : SymVal) (n val : N)
    (hv : evalSymVal env v val) (wf : SymValWF v)
    (h : svIsGeSlow defs v n = true) : n <= val.
Proof.
  unfold svIsGeSlow in h. destruct (n =? 0) eqn:Hn0; [apply N.eqb_eq in Hn0; lia |].
  destruct (svIvBounds defs v) as [[ihl iel ihh ieh] |] eqn:Hiv; [| discriminate].
  pose proof (proj1 (svIvBounds_sound origLimit T env hT defs nextSid hdefs v val _ hv wf Hiv)) as hlo.
  cbn [iv_hl iv_el] in hlo.
  pose proof (ivOfNat_sound T n) as hniv.
  destruct (ivOfNat n) as [nhl nel nhh neh].
  cbn [iv_hh iv_eh] in hniv.
  pose proof (towerLeStrictRatio_sound T hT ihl iel nhh neh 1 h) as hrat.
  change (3 ^ 1) with 3 in hrat. lia.
Qed.

Lemma svIsGe_sound (origLimit : N) (T env : N -> N) (hT : TierOk T)
    (defs : DefTable) (nextSid : N) (hdefs : DefsOk origLimit T env defs nextSid)
    (v : SymVal) (n val : N)
    (hv : evalSymVal env v val) (wf : SymValWF v)
    (h : svIsGe defs v n = true) : n <= val.
Proof.
  destruct v as [a | den c ts lb].
  - cbn [evalSymVal] in hv. subst a. cbn [svIsGe] in h. apply N.leb_le in h. exact h.
  - cbn [svIsGe] in h. destruct (n <=? lb) eqn:Hlb.
    + apply N.leb_le in Hlb. destruct hv as [_ [hlb _]]. lia.
    + exact (svIsGeSlow_sound origLimit T env hT defs nextSid hdefs _ n val hv wf h).
Qed.

Lemma refreshSymLb_sound (origLimit : N) (T env : N -> N) (hT : TierOk T)
    (defs : DefTable) (nextSid : N) (hdefs : DefsOk origLimit T env defs nextSid)
    (v v' : SymVal) (val : N)
    (hv : evalSymVal env v val) (wf : SymValWF v)
    (h : refreshSymLb defs v = Some v') :
  evalSymVal env v' val /\ SymValWF v'.
Proof.
  destruct v as [n | den c ts lb].
  - cbn [refreshSymLb] in h. inversion h; subst v'; clear h. split; assumption.
  - cbn [refreshSymLb] in h.
    destruct (svIvBounds defs (SVSym den c ts lb)) as [[ihl iel ihh ieh] |] eqn:Hiv; [| discriminate].
    pose proof (proj1 (svIvBounds_sound origLimit T env hT defs nextSid hdefs _ val _ hv wf Hiv)) as hlo.
    cbn [iv_hl iv_el] in hlo.
    destruct (towerLeStrictRatio ihl iel 0 hugeLb 1) eqn:Hh.
    + inversion h; subst v'; clear h.
      pose proof (towerLeStrictRatio_sound T hT ihl iel 0 hugeLb 1 Hh) as hr.
      unfold scaleVal in hlo, hr. change (0 =? 11) with false in hr. rewrite tower3_0 in hr. change (3 ^ 1) with 3 in hr.
      destruct hv as [h1 [_ h3]]. split; [repeat split; first [lia | assumption] | exact wf].
    + destruct (towerLeStrictRatio ihl iel 0 bigLb 1) eqn:Hb.
      * inversion h; subst v'; clear h.
        pose proof (towerLeStrictRatio_sound T hT ihl iel 0 bigLb 1 Hb) as hr.
        unfold scaleVal in hlo, hr. change (0 =? 11) with false in hr. rewrite tower3_0 in hr. change (3 ^ 1) with 3 in hr.
        destruct hv as [h1 [_ h3]]. split; [repeat split; first [lia | assumption] | exact wf].
      * destruct (towerLeStrictRatio ihl iel 0 1 1) eqn:H1; [| discriminate].
        inversion h; subst v'; clear h.
        pose proof (towerLeStrictRatio_sound T hT ihl iel 0 1 1 H1) as hr.
        unfold scaleVal in hlo, hr. change (0 =? 11) with false in hr. rewrite tower3_0 in hr. change (3 ^ 1) with 3 in hr.
        destruct hv as [h1 [_ h3]]. split; [repeat split; first [lia | assumption] | exact wf].
Qed.

Lemma refreshSymLb_sym_ge1 (defs : DefTable) (v : SymVal) (den : N) (c : Z) (ts : list (N * Z)) (lb : N)
    (h : refreshSymLb defs v = Some (SVSym den c ts lb)) : 1 <= lb.
Proof.
  destruct v as [n | d c0 t0 lb0]; [discriminate |].
  cbn [refreshSymLb] in h.
  destruct (svIvBounds defs (SVSym d c0 t0 lb0)) as [[ihl iel ihh ieh] |]; [| discriminate].
  destruct (towerLeStrictRatio ihl iel 0 hugeLb 1); [inversion h; unfold hugeLb; lia |].
  destruct (towerLeStrictRatio ihl iel 0 bigLb 1); [inversion h; unfold bigLb; lia |].
  destruct (towerLeStrictRatio ihl iel 0 1 1); [inversion h; lia | discriminate].
Qed.

Lemma refreshSymList_sound (origLimit : N) (T env : N -> N) (hT : TierOk T)
    (defs : DefTable) (nextSid : N) (hdefs : DefsOk origLimit T env defs nextSid) :
  forall (vs vs' : list SymVal) (vals : list N),
    Forall2 (evalSymVal env) vs vals ->
    (forall v, In v vs -> SymValWF v) ->
    refreshSymList defs vs = Some vs' ->
    Forall2 (evalSymVal env) vs' vals /\ (forall v, In v vs' -> SymValWF v).
Proof.
  induction vs as [| a rest IH]; intros vs' vals hfa hwf h.
  - inversion hfa; subst. cbn [refreshSymList] in h. inversion h; subst.
    split; [constructor | intros ? []].
  - inversion hfa as [| ? ? ? ? ha hrest]; subst.
    cbn [refreshSymList] in h.
    destruct (refreshSymLb defs a) as [a' |] eqn:Hr1; [| discriminate].
    destruct (refreshSymList defs rest) as [rest' |] eqn:Hr2; [| discriminate].
    inversion h; subst vs'; clear h.
    destruct (refreshSymLb_sound origLimit T env hT defs nextSid hdefs a a' _ ha (hwf a (or_introl eq_refl)) Hr1) as [ha' wfa'].
    destruct (IH rest' _ hrest (fun v hv => hwf v (or_intror hv)) eq_refl) as [hrest' hwfr'].
    split; [constructor; assumption |].
    intros v [<- | hm]; [exact wfa' | exact (hwfr' v hm)].
Qed.

(* -------------------------------------------------------------------------- *)
(* 2B.3. Fresh-Symbol Invariants (`*Lt`) & `env` Update Lifting               *)
(* -------------------------------------------------------------------------- *)

Definition TermsLt (n : N) (ts : list (N * Z)) : Prop :=
  forall p, In p ts -> fst p < n.

Definition SymValLt (n : N) (v : SymVal) : Prop :=
  match v with
  | SVConc _ => True
  | SVSym _ _ ts _ => TermsLt n ts
  end.

Definition SVTokLt (n : N) (t : SVTok) : Prop :=
  match t with
  | SVZ0 => True
  | SVD2 => True
  | SVP20 sv => SymValLt n sv
  end.

Fixpoint SVToksLt (n : N) (vs : list SVTok) : Prop :=
  match vs with
  | [] => True
  | t :: rest => SVTokLt n t /\ SVToksLt n rest
  end.

Definition DefsLt (n : N) (defs : DefTable) : Prop :=
  forall sid sd, lookupDef sid defs = Some sd -> sid < n /\ SymValLt n (sd_q sd) /\ SymValLt n (sd_x sd).

Definition CacheLt (n : N) (cache : ModCache) : Prop :=
  forall sid m v, cacheLookup sid m cache = Some v -> sid < n.

Lemma termsLt_mono {n1 n2 : N} (h : n1 <= n2) {ts : list (N * Z)} (ht : TermsLt n1 ts) : TermsLt n2 ts.
Proof. intros p hp. pose proof (ht p hp). lia. Qed.

Lemma symValLt_mono {n1 n2 : N} (h : n1 <= n2) {v : SymVal} (hv : SymValLt n1 v) : SymValLt n2 v.
Proof. destruct v; [exact I | exact (termsLt_mono h hv)]. Qed.

Lemma svToksLt_mono {n1 n2 : N} (h : n1 <= n2) : forall {vs : list SVTok}, SVToksLt n1 vs -> SVToksLt n2 vs.
Proof.
  induction vs as [| [| | sv] rest IH]; intros hlt; [exact I | | |];
    destruct hlt as [h1 hr]; split; [exact I | exact (IH hr) | exact I | exact (IH hr) | exact (symValLt_mono h h1) | exact (IH hr)].
Qed.

Lemma defsLt_mono {n1 n2 : N} (h : n1 <= n2) {defs : DefTable} (hd : DefsLt n1 defs) : DefsLt n2 defs.
Proof.
  intros sid sd hlk. destruct (hd sid sd hlk) as [hs [hq hx]].
  repeat split; [lia | exact (symValLt_mono h hq) | exact (symValLt_mono h hx)].
Qed.

Lemma cacheLt_mono {n1 n2 : N} (h : n1 <= n2) {cache : ModCache} (hc : CacheLt n1 cache) : CacheLt n2 cache.
Proof. intros sid m v hlk. pose proof (hc sid m v hlk). lia. Qed.

Lemma termsLt_divTermsNat (n p : N) : forall ts, TermsLt n ts -> TermsLt n (divTermsNat p ts).
Proof.
  intros ts ht q hq. destruct (divTermsNat_mem p ts q hq) as [k' hk'].
  exact (ht (fst q, k') hk').
Qed.

Lemma termsLt_reducePrime (n : N) (fuel : nat) :
  forall p den c ts, TermsLt n ts -> TermsLt n (snd (reducePrime fuel p den c ts)).
Proof.
  induction fuel as [| fuel IH]; intros p den c ts ht; [exact ht |].
  cbn [reducePrime].
  destruct (((den mod p =? 0) && (intModNat c p =? 0)) && allDivNat p ts).
  - exact (IH p (den / p) (intDivByNat c p) (divTermsNat p ts) (termsLt_divTermsNat n p ts ht)).
  - exact ht.
Qed.

Lemma termsLt_halfTerms (n : N) : forall ts, TermsLt n ts -> TermsLt n (halfTerms ts).
Proof.
  intros ts ht q hq. destruct (halfTerms_mem ts q hq) as [k' hk'].
  exact (ht (fst q, k') hk').
Qed.

Lemma termsLt_reduceTwo (n : N) (fuel : nat) :
  forall den c ts, TermsLt n ts -> TermsLt n (snd (reduceTwo fuel den c ts)).
Proof.
  induction fuel as [| fuel IH]; intros den c ts ht; [exact ht |].
  cbn [reduceTwo].
  destruct ((negb (N.odd den) && Z.even c) && allEvenTerms ts).
  - exact (IH (N.div2 den) (Z.quot2 c) (halfTerms ts) (termsLt_halfTerms n ts ht)).
  - exact ht.
Qed.

Lemma symValLt_mkSymVal (n den : N) (c : Z) (ts : list (N * Z)) (ht : TermsLt n ts) :
  SymValLt n (mkSymVal den c ts).
Proof.
  destruct ts as [| hd tl]; unfold mkSymVal.
  - destruct c; exact I.
  - destruct (den <=? 1); [exact ht |].
    pose proof (termsLt_reduceTwo n 40%nat den c (hd :: tl) ht) as h2.
    destruct (reduceTwo 40%nat den c (hd :: tl)) as [[d2 c2] ts2]. cbn [snd] in h2.
    destruct (d2 <=? 1); [exact h2 |].
    pose proof (termsLt_reducePrime n 40%nat 3 d2 c2 ts2 h2) as h3.
    destruct (reducePrime 40%nat 3 d2 c2 ts2) as [[d3 c3] ts3]. cbn [snd] in h3.
    destruct (d3 <=? 1); [exact h3 |].
    pose proof (termsLt_reducePrime n 20%nat 5 d3 c3 ts3 h3) as h5.
    destruct (reducePrime 20%nat 5 d3 c3 ts3) as [[d5 c5] ts5]. cbn [snd] in h5. exact h5.
Qed.

Lemma termsLt_addTerms (n : N) : forall a b, TermsLt n a -> TermsLt n b -> TermsLt n (addTerms a b).
Proof.
  intros a b ha hb p hp.
  destruct (addTerms_mem a b p hp) as [[k' hk'] | [k' hk']];
    [exact (ha (fst p, k') hk') | exact (hb (fst p, k') hk')].
Qed.

Lemma termsLt_mapMulNatTerms (n m : N) : forall ts, TermsLt n ts -> TermsLt n (mapMulNatTerms m ts).
Proof.
  intros ts ht q hq. destruct (mapMulNatTerms_mem m ts q hq) as [k' hk'].
  exact (ht (fst q, k') hk').
Qed.

Lemma termsLt_mapNegTerms (n : N) : forall ts, TermsLt n ts -> TermsLt n (mapNegTerms ts).
Proof.
  intros ts ht q hq. destruct (mapNegTerms_mem ts q hq) as [k' hk'].
  exact (ht (fst q, k') hk').
Qed.

Lemma symValLt_svWithLb {n lb : N} {v : SymVal} (hv : SymValLt n v) :
  SymValLt n (svWithLb lb v).
Proof. destruct v; exact hv. Qed.

Lemma symValLt_svAdd {n : N} {va vb : SymVal} (ha : SymValLt n va) (hb : SymValLt n vb) :
  SymValLt n (svAdd va vb).
Proof.
  destruct va as [a | ad ac ats alb]; destruct vb as [b | bd bc bts blb]; cbn [svAdd].
  - exact I.
  - destruct (a =? 0); exact hb.
  - destruct (b =? 0); exact ha.
  - destruct (ad =? bd).
    + apply symValLt_svWithLb, symValLt_mkSymVal, termsLt_addTerms; assumption.
    + apply symValLt_svWithLb, symValLt_mkSymVal, termsLt_addTerms; apply termsLt_mapMulNatTerms; assumption.
Qed.

Lemma symValLt_svSub {n : N} {va vb : SymVal} (ha : SymValLt n va) (hb : SymValLt n vb) :
  SymValLt n (svSub va vb).
Proof.
  destruct va as [a | ad ac ats alb]; destruct vb as [b | bd bc bts blb]; cbn [svSub].
  - exact I.
  - apply symValLt_mkSymVal, termsLt_mapNegTerms; exact hb.
  - destruct (b =? 0); exact ha.
  - destruct (ad =? bd).
    + apply symValLt_mkSymVal, termsLt_addTerms; [exact ha | apply termsLt_mapNegTerms; exact hb].
    + apply symValLt_mkSymVal, termsLt_addTerms; apply termsLt_mapMulNatTerms; [exact ha | apply termsLt_mapNegTerms; exact hb].
Qed.

Lemma symValLt_svScale {n k : N} {v : SymVal} (hv : SymValLt n v) : SymValLt n (svScale k v).
Proof.
  destruct v as [a | ad ac ats alb]; cbn [svScale]; [exact I |].
  destruct (k =? 0); [exact I | apply symValLt_mkSymVal, termsLt_mapMulNatTerms; exact hv].
Qed.

Lemma symValLt_svAddNat {n k : N} {v : SymVal} (hv : SymValLt n v) : SymValLt n (svAddNat v k).
Proof.
  unfold svAddNat. destruct (k =? 0); [exact hv |].
  destruct v; [exact I | exact hv].
Qed.

Lemma symValLt_svSubNat {n k : N} {v : SymVal} (hv : SymValLt n v) : SymValLt n (svSubNat v k).
Proof.
  unfold svSubNat. destruct (k =? 0); [exact hv |].
  destruct v; [exact I | exact hv].
Qed.

Lemma symValLt_refreshSymLb {n : N} {defs : DefTable} {v v' : SymVal}
    (hv : SymValLt n v) (h : refreshSymLb defs v = Some v') : SymValLt n v'.
Proof.
  destruct v as [a | d c t l]; cbn [refreshSymLb] in h.
  - inversion h; subst; exact I.
  - destruct (svIvBounds defs (SVSym d c t l)) as [[ihl iel ihh ieh] |]; [| discriminate].
    destruct (towerLeStrictRatio ihl iel 0 hugeLb 1); [inversion h; subst; exact hv |].
    destruct (towerLeStrictRatio ihl iel 0 bigLb 1); [inversion h; subst; exact hv |].
    destruct (towerLeStrictRatio ihl iel 0 1 1); [inversion h; subst; exact hv | discriminate].
Qed.

Lemma cacheLt_cons {n : N} {cache : ModCache} {sid m v : N}
    (hc : CacheLt n cache) (hm : 0 < m) (hs : sid < n) : CacheLt n (cacheInsert sid m v cache).
Proof.
  intros s k w hlk. unfold cacheLookup, cacheInsert in hlk.
  destruct (cacheLookupAux_insertAux 9%nat s sid sid m v s k w cache hm hlk) as [[-> _] | hold];
    [exact hs | exact (hc s k w hold)].
Qed.

Lemma modEvalFuel_cacheLt (n : N) (defs : DefTable) (hdefs : DefsLt n defs) :
  forall (fuel : nat) cache req r cache', CacheLt n cache ->
    modEvalFuel fuel defs cache req = Some (r, cache') -> CacheLt n cache'.
Proof.
  induction fuel as [| fuel IH]; intros cache req r cache' hc h; [discriminate |].
  destruct req as [sid m | lm acc ts | v m].
  - cbn [modEvalFuel] in h.
    destruct (m <=? 1) eqn:Hm1; [inversion h; subst; exact hc |].
    apply N.leb_gt in Hm1. assert (hm_pos : 0 < m) by lia.
    destruct (cacheLookup sid m cache); [inversion h; subst; exact hc |].
    destruct (lookupDef sid defs) as [[iv v3 q x dxh] |] eqn:Hlk; [| discriminate].
    pose proof (proj1 (hdefs sid _ Hlk)) as hsid.
    destruct (11 <=? iv_hl iv); [discriminate |].
    destruct (split3 m) as [[p3 b] m25] eqn:Hsp.
    destruct (split3_sound m p3 b m25 Hsp) as [_ hm_eq].
    destruct (v3 <? b); [discriminate |].
    destruct (m25 =? 1); [inversion h; subst; exact hc |].
    assert (hm25_pos : 0 < m25) by nia.
    destruct (cacheLookup sid m25 cache) as [v25 |].
    + destruct (p3 =? 1); [inversion h; subst; exact hc |].
      destruct (split25 m25) as [[a c] rem]. destruct (rem =? 1); [| discriminate].
      destruct (invMod25Fast p3 a c); [| discriminate].
      destruct (mod25Opt a c _); [inversion h; subst; exact (cacheLt_cons hc hm_pos hsid) | discriminate].
    + destruct (split25 m25) as [[a c] rem]. destruct (rem =? 1); [| discriminate].
      destruct (modEvalFuel fuel defs cache (MRSVMod x m25)) as [[xr c1] |] eqn:Hx; [| discriminate].
      pose proof (IH cache _ xr c1 hc Hx) as hc1.
      destruct (modEvalFuel fuel defs c1 (MRSVMod q _)) as [[qr c2] |] eqn:Hq; [| discriminate].
      pose proof (IH c1 _ qr c2 hc1 Hq) as hc2.
      destruct (powMod25Opt a c 3 qr); [| discriminate].
      destruct (mod25Opt a c _); [| discriminate].
      destruct (p3 =? 1); [inversion h; subst; exact (cacheLt_cons hc2 hm25_pos hsid) |].
      destruct (invMod25Fast p3 a c); [| discriminate].
      destruct (mod25Opt a c _); [inversion h; subst; exact (cacheLt_cons hc2 hm_pos hsid) | discriminate].
  - destruct ts as [| [s k] rest]; cbn [modEvalFuel] in h.
    + inversion h; subst; exact hc.
    + destruct (intModNat k lm =? 0); [exact (IH cache _ r cache' hc h) |].
      destruct (modEvalFuel fuel defs cache (MRZMod s lm)) as [[zm c1] |] eqn:Hzm; [| discriminate].
      pose proof (IH cache _ zm c1 hc Hzm) as hc1.
      exact (IH c1 _ r cache' hc1 h).
  - cbn [modEvalFuel] in h.
    destruct (m <=? 1); [inversion h; subst; exact hc |].
    destruct v as [a | den c ts lb]; [inversion h; subst; exact hc |].
    destruct (modEvalFuel fuel defs cache (MRSVTerms (den * m) (intModNat c (den * m)) (List.rev ts))) as [[acc c1] |] eqn:Htm; [| discriminate].
    pose proof (IH cache _ acc c1 hc Htm) as hc1.
    destruct (acc mod den =? 0); [inversion h; subst; exact hc1 | discriminate].
Qed.

Lemma svModFuel_cacheLt (n : N) (defs : DefTable) (hdefs : DefsLt n defs)
    (fuel : nat) (cache : ModCache) (v : SymVal) (m r : N) (cache' : ModCache)
    (hc : CacheLt n cache) (h : svModFuel fuel defs cache v m = Some (r, cache')) :
  CacheLt n cache'.
Proof. exact (modEvalFuel_cacheLt n defs hdefs fuel cache (MRSVMod v m) r cache' hc h). Qed.

Lemma svDivMod_lt {n : N} {defs : DefTable} {cache cache' : ModCache} {v q : SymVal} {d r : N}
    (hdefs : DefsLt n defs) (hc : CacheLt n cache) (hv : SymValLt n v)
    (h : svDivMod defs cache v d = Some (q, r, cache')) :
  CacheLt n cache' /\ SymValLt n q.
Proof.
  unfold svDivMod in h. destruct (d =? 0); [discriminate |].
  destruct (svModFuel 2500%nat defs cache v d) as [[r0 c1] |] eqn:Hm; [| discriminate].
  pose proof (svModFuel_cacheLt n defs hdefs 2500%nat cache v d r0 c1 hc Hm) as hc1.
  destruct v as [a | den c ts lb]; inversion h; subst; clear h.
  - split; [exact hc1 | exact I].
  - split; [exact hc1 | apply symValLt_mkSymVal; exact hv].
Qed.

Lemma sumTerms_eq_of_eq_lt {n : N} {env1 env2 : N -> N} (heq : forall s, s < n -> env1 s = env2 s) :
  forall ts, TermsLt n ts -> sumTerms env1 ts = sumTerms env2 ts.
Proof.
  induction ts as [| [s k] rest IH]; intro ht; [reflexivity |].
  cbn [sumTerms]. rewrite (heq s (ht (s, k) (or_introl eq_refl))), (IH (fun x hx => ht x (or_intror hx))).
  reflexivity.
Qed.

Lemma evalSymVal_of_eq_lt {n : N} {env1 env2 : N -> N} (heq : forall s, s < n -> env1 s = env2 s)
    {v : SymVal} {val : N} (hlt : SymValLt n v) (hv : evalSymVal env1 v val) :
  evalSymVal env2 v val.
Proof.
  destruct v as [a | den c ts lb]; [exact hv |].
  destruct hv as [hd [hlb he]]. repeat split; [exact hd | exact hlb |].
  rewrite <- (sumTerms_eq_of_eq_lt heq ts hlt). exact he.
Qed.

Lemma evalToks_of_eq_lt {n : N} {env1 env2 : N -> N} (heq : forall s, s < n -> env1 s = env2 s) :
  forall {sv : list SVTok} {ts : list VTok}, SVToksLt n sv -> EvalToks env1 sv ts -> EvalToks env2 sv ts.
Proof.
  induction sv as [| [| | sv0] sr IH]; intros [| [| | k0] tr] hlt he;
    cbn [SVToksLt SVTokLt EvalToks EvalTok] in hlt, he |- *;
    try exact I; try contradiction; destruct hlt as [h1 hlr]; destruct he as [he1 her];
    try contradiction;
    split; first [exact I | exact (evalSymVal_of_eq_lt heq h1 he1) | exact (IH tr hlr her)].
Qed.

Lemma cacheOk_of_eq_lt {n : N} {env1 env2 : N -> N} (heq : forall s, s < n -> env1 s = env2 s)
    {cache : ModCache} (hlt : CacheLt n cache) (hc : CacheOk env1 cache) : CacheOk env2 cache.
Proof.
  intros sid m v hlk.
  pose proof (hlt sid m v hlk) as hs.
  destruct (hc sid m v hlk) as [hm hmod].
  rewrite <- (heq sid hs). split; assumption.
Qed.

Definition envUpdate (env : N -> N) (k v : N) : N -> N :=
  fun s => if s =? k then v else env s.

Lemma defsOk_cons_fresh {origLimit nextSid : N} {T env : N -> N} {defs : DefTable}
    {tw : TowerIv} {v3 dxh qVal xVal : N} {qs xs : SymVal}
    (hdefs : DefsOk origLimit T env defs nextSid)
    (hdlt : DefsLt nextSid defs)
    (hqlt : SymValLt nextSid qs) (hxlt : SymValLt nextSid xs)
    (hqev : evalSymVal env qs qVal) (hxev : evalSymVal env xs xVal)
    (hv3 : v3 <= qVal) (htw_h1 : iv_hl tw < 11) (htw_h2 : iv_hh tw < 11)
    (htw_lo : tower3 (iv_hl tw) (iv_el tw) <= 3 ^ qVal * (xVal + dxh))
    (htw_hi : 3 ^ qVal * (xVal + dxh) <= tower3 (iv_hh tw) (iv_eh tw)) :
  let sd : SymDef := mkSymDef tw v3 qs xs dxh in
  let env' := envUpdate env nextSid (3 ^ qVal * (xVal + dxh)) in
  DefsOk origLimit T env' (insertDef nextSid sd defs) (nextSid + 1) /\
  DefsLt (nextSid + 1) (insertDef nextSid sd defs).
Proof.
  intros sd env'.
  assert (heq_lt : forall s, s < nextSid -> env s = env' s).
  { intros s hs. unfold env', envUpdate.
    replace (s =? nextSid) with false by (symmetry; apply N.eqb_neq; lia). reflexivity. }
  split.
  - split; [destruct hdefs as [ho _]; lia |].
    intros sid sd0 hlk.
    destruct (N.eq_dec sid nextSid) as [-> | hne].
    + rewrite lookupDef_insertDef_eq in hlk. inversion hlk; subst sd0; clear hlk.
      assert (henv_self : env' nextSid = 3 ^ qVal * (xVal + dxh))
        by (unfold env', envUpdate; rewrite N.eqb_refl; reflexivity).
      unfold sd. cbn [sd_iv sd_v3 sd_q sd_x sd_dxh].
      repeat split; [lia | | | intros _].
      * unfold scaleVal. replace (iv_hl tw =? 11) with false by (symmetry; apply N.eqb_neq; lia).
        rewrite henv_self. exact htw_lo.
      * unfold scaleVal. replace (iv_hh tw =? 11) with false by (symmetry; apply N.eqb_neq; lia).
        rewrite henv_self. exact htw_hi.
      * exists qVal, xVal. repeat split;
          [exact (evalSymVal_of_eq_lt heq_lt hqlt hqev)
          | exact (evalSymVal_of_eq_lt heq_lt hxlt hxev)
          | exact hv3 | exact henv_self].
    + rewrite lookupDef_insertDef_ne in hlk by exact hne.
      destruct (proj2 hdefs sid sd0 hlk) as [hs_lt [hlo [hhi hform]]].
      destruct (hdlt sid sd0 hlk) as [_ [hq0 hx0]].
      assert (henv_eq : env' sid = env sid) by (symmetry; exact (heq_lt sid hs_lt)).
      repeat split; [lia | rewrite henv_eq; exact hlo | rewrite henv_eq; exact hhi | intro h8].
      destruct (hform h8) as [qV [xV [hqe [hxe [hv30 he0]]]]].
      exists qV, xV. repeat split;
        [exact (evalSymVal_of_eq_lt heq_lt hq0 hqe)
        | exact (evalSymVal_of_eq_lt heq_lt hx0 hxe)
        | exact hv30 | rewrite henv_eq; exact he0].
  - intros sid sd0 hlk.
    destruct (N.eq_dec sid nextSid) as [-> | hne].
    + rewrite lookupDef_insertDef_eq in hlk. inversion hlk; subst sd0; clear hlk.
      unfold sd. cbn [sd_q sd_x].
      repeat split; [lia | exact (symValLt_mono (n1 := nextSid) (n2 := nextSid + 1) ltac:(lia) hqlt) | exact (symValLt_mono (n1 := nextSid) (n2 := nextSid + 1) ltac:(lia) hxlt)].
    + rewrite lookupDef_insertDef_ne in hlk by exact hne.
      destruct (hdlt sid sd0 hlk) as [hs_lt [hq0 hx0]].
      repeat split; [lia | exact (symValLt_mono (n1 := nextSid) (n2 := nextSid + 1) ltac:(lia) hq0) | exact (symValLt_mono (n1 := nextSid) (n2 := nextSid + 1) ltac:(lia) hx0)].
Qed.

(* ========================================================================== *)
(* Part 2C: Symbolic Stepper Soundness (`sStepTailV`, `sTry6Cycle`,           *)
(*          `sTryRollFast`, `sTryX3`, `stepTowerSym`, `runTowerSymPos`)       *)
(* ========================================================================== *)

Lemma progress_to_evstep {c c' : Q * tape} (h : c -[ tm ]->+ c') : c -[ tm ]->* c'.
Proof. induction h; [apply evstep_one; assumption | eapply evstep_step; eassumption]. Qed.

Lemma progress_evstep_trans {c1 c2 c3 : Q * tape}
    (h1 : c1 -[ tm ]->+ c2) (h2 : c2 -[ tm ]->* c3) : c1 -[ tm ]->+ c3.
Proof.
  induction h1.
  - eapply progress_intro; eassumption.
  - eapply progress_step; [eassumption | apply IHh1; exact h2].
Qed.

(* -------------------------------------------------------------------------- *)
(* 2C.1. `sPushP20`, `sOptPushP20`, `sPush2`, and `sStepTailV` Soundness      *)
(* -------------------------------------------------------------------------- *)

Lemma sPushP20_sound {n : N} {env : N -> N} {k : SymVal} {kv : N} {sv : list SVTok} {ts : list VTok}
    (hk : evalSymVal env k kv) (wfk : SymValWF k) (ltk : SymValLt n k)
    (ht : EvalToks env sv ts) (wft : SVToksWF sv) (ltt : SVToksLt n sv) :
  EvalToks env (sPushP20 k sv) (pushP20 kv ts) /\ SVToksWF (sPushP20 k sv) /\ SVToksLt n (sPushP20 k sv).
Proof.
  destruct sv as [| [| | m] tl]; destruct ts as [| [| | mv] tr];
    cbn [sPushP20 pushP20 EvalToks EvalTok SVToksWF SVTokWF SVToksLt SVTokLt] in *;
    try tauto; try (repeat split; tauto).
  destruct ht as [hm htr]. destruct wft as [wfm wftr]. destruct ltt as [ltm lttr].
  destruct (svAdd_sound env m k mv kv hm hk wfm wfk) as [hadd_ev hadd_wf].
  destruct (svAddNat_sound env (svAdd m k) (mv + kv) 1 hadd_ev hadd_wf) as [h1_ev h1_wf].
  pose proof (symValLt_svAddNat (k := 1) (symValLt_svAdd ltm ltk)) as h1_lt.
  replace (mv + kv + 1) with (kv + 1 + mv) in h1_ev by lia.
  cbn [sPushP20 pushP20 EvalToks EvalTok SVToksWF SVTokWF SVToksLt SVTokLt].
  repeat split; assumption.
Qed.

Lemma sOptPushP20_sound {n : N} {env : N -> N} {v : SymVal} {vv : N} {sv : list SVTok} {ts : list VTok}
    (hv : evalSymVal env v vv) (wfv : SymValWF v) (ltv : SymValLt n v)
    (hsym1 : forall d c t l, v = SVSym d c t l -> 1 <= vv)
    (ht : EvalToks env sv ts) (wft : SVToksWF sv) (ltt : SVToksLt n sv) :
  EvalToks env (sOptPushP20 v sv) (optPushP20 vv ts) /\ SVToksWF (sOptPushP20 v sv) /\ SVToksLt n (sOptPushP20 v sv).
Proof.
  unfold sOptPushP20, optPushP20.
  destruct (svIsEq v 0) eqn:H0.
  - pose proof (svIsEq_sound env v 0 vv H0 hv) as hvv0. subst vv.
    cbn [N.eqb]. repeat split; assumption.
  - assert (hvv1 : 1 <= vv).
    { destruct v as [a | d c t l].
      - cbn [evalSymVal] in hv. subst vv. cbn [svIsEq] in H0. apply N.eqb_neq in H0. lia.
      - exact (hsym1 d c t l eq_refl). }
    replace (vv =? 0) with false by (symmetry; apply N.eqb_neq; lia).
    destruct sv as [| [| | m] tl]; destruct ts as [| [| | mv] tr];
      cbn [EvalToks EvalTok] in ht; try tauto.
    + destruct (svSubNat_sound env v vv 1 hvv1 hv wfv) as [hse hsw].
      cbn [pushP20 EvalToks EvalTok SVToksWF SVTokWF SVToksLt SVTokLt].
      repeat split; [exact hse | exact hsw | exact (symValLt_svSubNat ltv)].
    + destruct (svSubNat_sound env v vv 1 hvv1 hv wfv) as [hse hsw].
      cbn [pushP20 EvalToks EvalTok SVToksWF SVTokWF SVToksLt SVTokLt] in *.
      repeat split; try tauto. exact (symValLt_svSubNat ltv).
    + destruct (svSubNat_sound env v vv 1 hvv1 hv wfv) as [hse hsw].
      cbn [pushP20 EvalToks EvalTok SVToksWF SVTokWF SVToksLt SVTokLt] in *.
      repeat split; try tauto. exact (symValLt_svSubNat ltv).
    + destruct ht as [hm htr]. destruct wft as [wfm wftr]. destruct ltt as [ltm lttr].
      destruct (svAdd_sound env m v mv vv hm hv wfm wfv) as [hae haw].
      replace (mv + vv) with (vv - 1 + 1 + mv) in hae by lia.
      cbn [pushP20 EvalToks EvalTok SVToksWF SVTokWF SVToksLt SVTokLt].
      repeat split; [exact hae | exact htr | exact haw | exact wftr | exact (symValLt_svAdd ltm ltv) | exact lttr].
Qed.

Lemma sPush2_sound {n : N} {env : N -> N} {sv : list SVTok} {ts : list VTok}
    (ht : EvalToks env sv ts) (wft : SVToksWF sv) (ltt : SVToksLt n sv) :
  EvalToks env (sPush2 sv) (push2 ts) /\ SVToksWF (sPush2 sv) /\ SVToksLt n (sPush2 sv).
Proof.
  destruct sv as [| [| | m] tl]; destruct ts as [| [| | mv] tr];
    cbn [sPush2 push2 EvalToks EvalTok SVToksWF SVTokWF SVToksLt SVTokLt] in *;
    try tauto; try (repeat split; tauto).
  destruct ht as [_ htr]. destruct wft as [_ wftr]. destruct ltt as [_ lttr].
  exact (sPushP20_sound (k := SVConc 0) (kv := 0) eq_refl I I htr wftr lttr).
Qed.

Lemma sStepTailV_sound (origLimit : N) (T env : N -> N) (hT : TierOk T)
    (defs : DefTable) (nextSid : N) (hdefs : DefsOk origLimit T env defs nextSid) :
  forall (sv : list SVTok) (ts : list VTok) (c e3 : bool) (sv' : list SVTok) (e3' cf : bool),
    EvalToks env sv ts -> SVToksWF sv -> SVToksLt nextSid sv ->
    sStepTailV defs c sv e3 = Some (sv', e3', cf) ->
    exists ts',
      stepTailVAux c ts e3 = TROk cf ts' e3' /\
      EvalToks env sv' ts' /\ SVToksWF sv' /\ SVToksLt nextSid sv'.
Proof.
  induction sv as [| [| | k] rest IH]; intros ts c e3 sv' e3' cf ht wft ltt h.
  - destruct ts as [| ? ?]; [| contradiction].
    destruct c, e3; cbn [sStepTailV] in h; try discriminate; inversion h; subst; clear h.
    + exists [VP20 0; VZ0]. repeat split; first [reflexivity | exact I].
    + exists [VP20 0]. repeat split; first [reflexivity | exact I].
    + exists (@nil VTok). repeat split; first [reflexivity | exact I].
  - destruct ts as [| [| | ?] tr]; cbn [EvalToks EvalTok] in ht; try tauto.
    destruct ht as [_ htr]. destruct wft as [_ wftr]. destruct ltt as [_ lttr].
    destruct c; cbn [sStepTailV] in h.
    + destruct (sStepTailV defs false rest e3) as [[[v2 e3r] cfr] |] eqn:Hrec; [| discriminate].
      inversion h; subst; clear h.
      destruct (IH tr false e3 v2 e3' cf htr wftr lttr Hrec) as [ts2 [hst2 [he2 [hw2 hl2]]]].
      destruct (sPushP20_sound (k := SVConc 0) (kv := 0) eq_refl I I he2 hw2 hl2) as [he [hw hl]].
      exists (pushP20 0 ts2). cbn [stepTailVAux]. rewrite hst2. repeat split; first [reflexivity | assumption].
    + inversion h; subst; clear h.
      destruct (sPush2_sound htr wftr lttr) as [he [hw hl]].
      exists (push2 tr). repeat split; first [reflexivity | assumption].
  - destruct ts as [| [| | ?] tr]; cbn [EvalToks EvalTok] in ht; try tauto.
    destruct ht as [_ htr]. destruct wft as [_ wftr]. destruct ltt as [_ lttr].
    destruct c; cbn [sStepTailV] in h.
    + destruct (sStepTailV defs false rest e3) as [[[v2 e3r] cfr] |] eqn:Hrec; [| discriminate].
      inversion h; subst; clear h.
      destruct (IH tr false e3 v2 e3' cf htr wftr lttr Hrec) as [ts2 [hst2 [he2 [hw2 hl2]]]].
      destruct (sPushP20_sound (k := SVConc 0) (kv := 0) (sv := SVZ0 :: v2) (ts := VZ0 :: ts2) eq_refl I I (conj I he2) (conj I hw2) (conj I hl2)) as [he [hw hl]].
      exists (pushP20 0 (push0 ts2)). cbn [stepTailVAux]. rewrite hst2. repeat split; first [reflexivity | assumption].
    + exact (IH tr true e3 sv' e3' cf htr wftr lttr h).
  - destruct ts as [| [| | kv] tr]; cbn [EvalToks EvalTok] in ht; try tauto.
    destruct ht as [hk htr]. destruct wft as [wfk wftr]. destruct ltt as [ltk lttr].
    destruct c; cbn [sStepTailV] in h.
    + destruct (svIsEq k 0) eqn:Hk0.
      * inversion h; subst; clear h.
        pose proof (svIsEq_sound env k 0 kv Hk0 hk) as hkv0. subst kv.
        destruct (sPush2_sound htr wftr lttr) as [he2 [hw2 hl2]].
        destruct (sPushP20_sound (k := SVConc 0) (kv := 0) (sv := SVZ0 :: sPush2 rest) (ts := VZ0 :: push2 tr) eq_refl I I (conj I he2) (conj I hw2) (conj I hl2)) as [he [hw hl]].
        exists (pushP20 0 (push0 (push2 tr))). repeat split; first [reflexivity | assumption].
      * destruct (svIsGe defs k 1) eqn:Hge1; [| discriminate]. cbn [negb] in h.
        inversion h; subst; clear h.
        pose proof (svIsGe_sound origLimit T env hT defs nextSid hdefs k 1 kv hk wfk Hge1) as hkv1.
        destruct (svSubNat_sound env k kv 1 hkv1 hk wfk) as [hse hsw].
        destruct (sPushP20_sound hse hsw (symValLt_svSubNat ltk) htr wftr lttr) as [he1 [hw1 hl1]].
        destruct (sPush2_sound he1 hw1 hl1) as [he2 [hw2 hl2]].
        destruct (sPushP20_sound (k := SVConc 0) (kv := 0) (sv := SVZ0 :: sPush2 (sPushP20 (svSubNat k 1) rest)) (ts := VZ0 :: push2 (pushP20 (kv - 1) tr)) eq_refl I I (conj I he2) (conj I hw2) (conj I hl2)) as [he [hw hl]].
        exists (pushP20 0 (push0 (push2 (pushP20 (kv - 1) tr)))).
        cbn [stepTailVAux]. replace (kv =? 0) with false by (symmetry; apply N.eqb_neq; lia).
        repeat split; first [reflexivity | assumption].
    + destruct (sStepTailV defs false rest e3) as [[[v2 e3r] cfr] |] eqn:Hrec; [| discriminate].
      inversion h; subst; clear h.
      destruct (IH tr false e3 v2 e3' cf htr wftr lttr Hrec) as [ts2 [hst2 [he2 [hw2 hl2]]]].
      destruct (sPushP20_sound hk wfk ltk he2 hw2 hl2) as [he [hw hl]].
      exists (pushP20 kv ts2). cbn [stepTailVAux]. rewrite hst2. repeat split; first [reflexivity | assumption].
Qed.

(* -------------------------------------------------------------------------- *)
(* 2C.2. List / Div Helpers & `sTry6Cycle_sound`                              *)
(* -------------------------------------------------------------------------- *)

Lemma ivLtDiv_mul3_sound (T : N -> N) (hT : TierOk T)
    (ivA : TowerIv) (divA : N) (ivB : TowerIv) (divB a b q : N)
    (hdivA : 0 < divA)
    (ha : a <= scaleVal T (iv_hh ivA) (iv_eh ivA))
    (hb : scaleVal T (iv_hl ivB) (iv_el ivB) <= b)
    (hq : divA * q <= a)
    (h : ivLtDiv ivA divA ivB divB = true) :
  3 * divB * q <= b.
Proof.
  destruct ivA as [ahl ael ahh aeh]. destruct ivB as [bhl bel bhh beh].
  cbn [iv_hl iv_el iv_hh iv_eh] in *. unfold ivLtDiv in h. cbn [iv_hl iv_el iv_hh iv_eh] in h.
  pose proof (towerLeStrictRatio_sound T hT bhl bel ahh aeh _ h) as hle.
  set (ratio := if divA <=? divB then (divB + divA - 1) / divA else 1) in *.
  assert (hrat : divB <= ratio * divA).
  { unfold ratio. destruct (divA <=? divB) eqn:Hdb.
    - apply N.leb_le in Hdb.
      pose proof (N.div_mod (divB + divA - 1) divA ltac:(lia)) as hdm.
      pose proof (N.mod_lt (divB + divA - 1) divA ltac:(lia)) as hml. nia.
    - apply N.leb_gt in Hdb. lia. }
  pose proof (log3Ceil_sound ratio) as h3r.
  assert (hpow : 3 * ratio <= 3 ^ (log3Ceil ratio + 1)) by (rewrite N.pow_add_r, N.pow_1_r; lia).
  nia.
Qed.

Lemma exprLtDiv_mul3_sound (origLimit : N) (T env : N -> N) (hT : TierOk T)
    (defs : DefTable) (nextSid : N) (hdefs : DefsOk origLimit T env defs nextSid)
    (ea eb : SymVal) (da db : N) (iva ivb : TowerIv) (a b aFull bFull q : N)
    (hda : 0 < da) (hea : evalSymVal env ea a) (hfa : SymValWF ea)
    (heb : evalSymVal env eb b) (hfb : SymValWF eb)
    (ha_le : a <= aFull) (hb_le : b <= bFull)
    (hiva : aFull <= scaleVal T (iv_hh iva) (iv_eh iva))
    (hivb : scaleVal T (iv_hl ivb) (iv_el ivb) <= bFull)
    (hq : da * q <= a)
    (h : exprLtDiv defs ea da iva eb db ivb = true) :
  3 * db * q <= bFull.
Proof.
  unfold exprLtDiv in h.
  destruct (ivLtDiv iva da ivb db) eqn:Hiv.
  - exact (ivLtDiv_mul3_sound T hT iva da ivb db aFull bFull q hda hiva hivb ltac:(lia) Hiv).
  - destruct ea as [| denA cA tA lbA]; [discriminate |].
    destruct eb as [| denB cB tB lbB]; [discriminate |].
    destruct (svDomSym defs (SVSym denA cA tA lbA)) as [[sa ka] |] eqn:Hda; [| discriminate].
    destruct (svDomSym defs (SVSym denB cB tB lbB)) as [[sb kb] |] eqn:Hdb; [| discriminate].
    destruct (svDomSym_sound origLimit T env hT defs nextSid hdefs denA cA tA lbA a sa ka hea hfa Hda)
      as [_ [_ [_ [_ [ha_hi [_ _]]]]]].
    destruct (svDomSym_sound origLimit T env hT defs nextSid hdefs denB cB tB lbB b sb kb heb hfb Hdb)
      as [hkb_pos [_ [_ [hb_lo [_ [_ _]]]]]].
    assert (hdenA_pos : 0 < denA) by exact (proj1 hea).
    assert (hdenB_pos : 0 < denB) by exact (proj1 heb).
    set (lhs := 9 * ka * denB * db) in *.
    set (rhs := kb * denA * da) in *.
    assert (hcmp : lhs * env sa <= rhs * env sb).
    { destruct (sa =? sb) eqn:Hsame.
      - apply N.eqb_eq in Hsame. subst sb. apply N.leb_le in h. nia.
      - assert (hrhs_pos : 0 < rhs) by (unfold rhs; nia).
        replace (rhs =? 0) with false in h by (symmetry; apply N.eqb_neq; lia).
        set (need := if lhs <=? rhs then 1 else (lhs + rhs - 1) / rhs) in *.
        pose proof (symStrictRatio1_sound origLimit T env hT defs nextSid hdefs sb sa (log3Ceil need) h) as hrat.
        assert (hneed_mul : lhs <= need * rhs).
        { unfold need. destruct (lhs <=? rhs) eqn:Hlr.
          - apply N.leb_le in Hlr. lia.
          - exact (nat_ceil_div_mul lhs rhs hrhs_pos). }
        pose proof (log3Ceil_sound need) as hpow.
        eapply N.le_trans; [apply N.mul_le_mono_r; exact hneed_mul |].
        eapply N.le_trans; [apply N.mul_le_mono_r; apply N.mul_le_mono_r; exact hpow |].
        replace (3 ^ log3Ceil need * rhs * env sa) with (rhs * (3 ^ log3Ceil need * env sa)) by ring.
        apply N.mul_le_mono_l; exact hrat. }
    assert (hmain : 3 * db * a <= da * b).
    { unfold lhs, rhs in hcmp.
      apply (proj2 (N.mul_le_mono_pos_l _ _ (2 * denA * denB) ltac:(clear -hdenA_pos hdenB_pos; nia))).
      replace (2 * denA * denB * (3 * db * a)) with ((3 * denB * db) * (2 * (a * denA))) by ring.
      eapply N.le_trans; [apply N.mul_le_mono_l; exact ha_hi |].
      replace (3 * denB * db * (3 * ka * env sa)) with (9 * ka * denB * db * env sa) by ring.
      eapply N.le_trans; [exact hcmp |].
      replace (kb * denA * da * env sb) with ((denA * da) * (kb * env sb)) by ring.
      eapply N.le_trans; [apply N.mul_le_mono_l; exact hb_lo |].
      replace (denA * da * (2 * (b * denB))) with (2 * denA * denB * (da * b)) by ring.
      apply N.le_refl. }
    apply (proj2 (N.mul_le_mono_pos_l _ _ da hda)).
    replace (da * (3 * db * q)) with (3 * db * (da * q)) by ring.
    eapply N.le_trans; [apply N.mul_le_mono_l; exact hq |].
    eapply N.le_trans; [exact hmain | apply N.mul_le_mono_l; exact hb_le].
Qed.

Lemma refreshSymList_lt {n : N} {defs : DefTable} :
  forall {vs vs' : list SymVal},
    (forall v, In v vs -> SymValLt n v) ->
    refreshSymList defs vs = Some vs' ->
    (forall v, In v vs' -> SymValLt n v) /\
    (forall v, In v vs' -> forall d c t l, v = SVSym d c t l -> 1 <= l).
Proof.
  induction vs as [| a rest IH]; intros vs' hlt h.
  - cbn [refreshSymList] in h. inversion h; subst. split; intros ? [].
  - cbn [refreshSymList] in h.
    destruct (refreshSymLb defs a) as [a' |] eqn:H1; [| discriminate].
    destruct (refreshSymList defs rest) as [rest' |] eqn:H2; [| discriminate].
    inversion h; subst vs'; clear h.
    pose proof (symValLt_refreshSymLb (hlt a (or_introl eq_refl)) H1) as ha'.
    destruct (IH rest' (fun v hv => hlt v (or_intror hv)) eq_refl) as [hr_lt hr_ge].
    split.
    + intros v [<- | hm]; [exact ha' | exact (hr_lt v hm)].
    + intros v [<- | hm] d c t l heq; [subst; exact (refreshSymLb_sym_ge1 defs a d c t l H1) | exact (hr_ge v hm d c t l heq)].
Qed.

Lemma minNatList_le : forall (xs : list N) (cur : N),
  minNatList cur xs <= cur /\ forall x, In x xs -> minNatList cur xs <= x.
Proof.
  induction xs as [| x xs IH]; intro cur; [cbn [minNatList]; split; [lia | intros ? []] |].
  cbn [minNatList]. destruct (IH (N.min cur x)) as [h1 h2].
  split; [lia | intros y [<- | hm]; [lia | exact (h2 y hm)]].
Qed.

Lemma forall2_length {A B : Type} {R : A -> B -> Prop} {l1 : list A} {l2 : list B}
    (h : Forall2 R l1 l2) : List.length l1 = List.length l2.
Proof. induction h; [reflexivity | simpl; lia]. Qed.

Lemma forall2_nth {A B : Type} {R : A -> B -> Prop} (da : A) (db : B)
    {l1 : list A} {l2 : list B} (h : Forall2 R l1 l2) :
  forall i : nat, (i < List.length l1)%nat -> R (nth i l1 da) (nth i l2 db).
Proof.
  induction h as [| a b l1 l2 h0 hr IH]; intros [| i'] hi; cbn [List.length] in hi; try lia.
  - exact h0.
  - exact (IH i' ltac:(lia)).
Qed.

Lemma forall2_append {A B : Type} {R : A -> B -> Prop} {l1 l1' : list A} {l2 l2' : list B}
    (h1 : Forall2 R l1 l2) (h2 : Forall2 R l1' l2') : Forall2 R (l1 ++ l1') (l2 ++ l2').
Proof. induction h1; [exact h2 | constructor; assumption]. Qed.

Definition NotHeadP20 (ts : list VTok) : Prop :=
  match ts with
  | VP20 _ :: _ => False
  | _ => True
  end.

Lemma optPushP20_succ_of_notHeadP20 (k : N) (ts : list VTok) (h : NotHeadP20 ts) :
  optPushP20 (k + 1) ts = VP20 k :: ts.
Proof.
  unfold optPushP20. replace (k + 1 =? 0) with false by (symmetry; apply N.eqb_neq; lia).
  replace (k + 1 - 1) with k by lia.
  destruct ts as [| [| | ?] tr]; try contradiction; reflexivity.
Qed.

Lemma parse6FwdAux_sound (n : N) (env : N -> N) (fuel : nat) :
  forall (sv : list SVTok) (ts : list VTok) (fwd : list SymVal) (fwdV : list N)
    (revA : list SymVal) (atgt : SymVal) (tail0 : list SVTok),
    EvalToks env sv ts -> SVToksWF sv -> SVToksLt n sv ->
    Forall2 (evalSymVal env) fwd fwdV ->
    (forall a, In a fwd -> SymValWF a /\ SymValLt n a) ->
    fwd <> [] ->
    parse6FwdAux fuel sv fwd = Some (revA, atgt, tail0) ->
    NotHeadP20 ts /\
    exists revAV atgtV ak svRest z tailRestV,
      tail0 = SVD2 :: SVP20 z :: SVD2 :: SVP20 ak :: svRest /\
      svIsEq z 0 = true /\
      evalSymVal env atgt atgtV /\ SymValWF atgt /\ SymValLt n atgt /\
      evalSymVal env ak (atgtV - 1) /\ SymValWF ak /\ SymValLt n ak /\
      EvalToks env svRest tailRestV /\ SVToksWF svRest /\ SVToksLt n svRest /\
      Forall2 (evalSymVal env) revA revAV /\
      (forall a, In a revA -> SymValWF a /\ SymValLt n a) /\
      revAV <> [] /\
      rebuildZeroChain fwdV ts =
        rebuildZeroChain revAV (VD2 :: VP20 0 :: VD2 :: VP20 (atgtV - 1) :: tailRestV).
Proof.
  induction fuel as [| fuel IH]; intros sv ts fwd fwdV revA atgt tail0 ht wft ltt hfwd hfwf hne h; [discriminate |].
  destruct sv as [| [| | ?] sr1]; [discriminate | | | discriminate].
  - (* SVZ0 :: sr1 *)
    destruct sr1 as [| [| | k] svRest]; try discriminate.
    destruct ts as [| [| | ?] ts1]; cbn [EvalToks EvalTok] in ht; try tauto.
    destruct ht as [_ ht1].
    destruct ts1 as [| [| | kv] restV]; cbn [EvalToks EvalTok] in ht1; try tauto.
    destruct ht1 as [hk ht2].
    cbn [parse6FwdAux] in h.
    destruct wft as [_ [wfk wf2]]. destruct ltt as [_ [ltk lt2]].
    destruct (svAddNat_sound env k kv 1 hk wfk) as [hk1_ev hk1_wf].
    assert (hfwf' : forall a, In a (svAddNat k 1 :: fwd) -> SymValWF a /\ SymValLt n a).
    { intros a [<- | hm]; [split; [exact hk1_wf | exact (symValLt_svAddNat ltk)] | exact (hfwf a hm)]. }
    destruct (IH svRest restV (svAddNat k 1 :: fwd) ((kv + 1) :: fwdV) revA atgt tail0
      ht2 wf2 lt2 (Forall2_cons _ _ hk1_ev hfwd) hfwf' ltac:(discriminate) h)
      as [hnp [revAV [atgtV [ak [sr [z [trV [h1 [h2 [h3 [h4 [h5 [h6 [h7 [h8 [h9 [h10 [h11 [h12 [h13 [h14 hreb]]]]]]]]]]]]]]]]]]]]].
    split; [exact I |].
    exists revAV, atgtV, ak, sr, z, trV.
    do 14 (split; [assumption |]).
    destruct fwdV as [| f0 fr]; [inversion hfwd; subst; contradiction |].
    cbn [rebuildZeroChain] in hreb |- *.
    rewrite (optPushP20_succ_of_notHeadP20 kv restV hnp) in hreb. exact hreb.
  - (* SVD2 :: sr1 *)
    destruct sr1 as [| [| | z] sr2]; try discriminate.
    destruct sr2 as [| [| | ?] sr3]; try discriminate.
    destruct sr3 as [| [| | ak] svRest]; try discriminate.
    destruct ts as [| [| | ?] ts1]; cbn [EvalToks EvalTok] in ht; try tauto; destruct ht as [_ ht1].
    destruct ts1 as [| [| | zv] ts2]; cbn [EvalToks EvalTok] in ht1; try tauto; destruct ht1 as [hz ht2].
    destruct ts2 as [| [| | ?] ts3]; cbn [EvalToks EvalTok] in ht2; try tauto; destruct ht2 as [_ ht3].
    destruct ts3 as [| [| | akv] tailRestV]; cbn [EvalToks EvalTok] in ht3; try tauto; destruct ht3 as [hak ht4].
    cbn [parse6FwdAux] in h.
    destruct (svIsEq z 0) eqn:Hz0; [| discriminate].
    inversion h; subst; clear h.
    destruct wft as [_ [wfz [_ [wfak wf4]]]].
    destruct ltt as [_ [ltz [_ [ltak lt4]]]].
    pose proof (svIsEq_sound env z 0 zv Hz0 hz) as hzv. subst zv.
    destruct (svAddNat_sound env ak akv 1 hak wfak) as [hat_ev hat_wf].
    assert (hneV : fwdV <> []) by (inversion hfwd; [subst; contradiction | discriminate]).
    split; [exact I |].
    exists fwdV, (akv + 1), ak, svRest, z, tailRestV.
    replace (akv + 1 - 1) with akv by lia.
    do 14 (split; [first [reflexivity | assumption | exact (symValLt_svAddNat ltak)] |]).
    reflexivity.
Qed.

Lemma rebuild6_sound {n : N} {env : N -> N} :
  forall (revA : list SymVal) (revAV : list N) (tail : list SVTok) (tailV : list VTok),
    Forall2 (evalSymVal env) revA revAV ->
    (forall a, In a revA -> SymValWF a /\ SymValLt n a) ->
    (forall a, In a revA -> forall d c t l, a = SVSym d c t l -> 1 <= l) ->
    EvalToks env tail tailV -> SVToksWF tail -> SVToksLt n tail ->
    EvalToks env (rebuild6 tail revA) (rebuildZeroChain revAV tailV) /\
    SVToksWF (rebuild6 tail revA) /\ SVToksLt n (rebuild6 tail revA).
Proof.
  induction revA as [| a rest IH]; intros revAV tail tailV hfa hawf hage ht hwf hlt.
  - inversion hfa; subst. repeat split; assumption.
  - inversion hfa as [| ? aV ? rV ha hr]; subst.
    destruct (hawf a (or_introl eq_refl)) as [wfa lta].
    assert (hsym1 : forall d c t l, a = SVSym d c t l -> 1 <= aV).
    { intros d c t l ->. pose proof (hage _ (or_introl eq_refl) d c t l eq_refl) as h1.
      destruct ha as [_ [h2 _]]. lia. }
    destruct rest as [| b rest'].
    + inversion hr; subst. cbn [rebuild6 rebuildZeroChain].
      exact (sOptPushP20_sound ha wfa lta hsym1 ht hwf hlt).
    + inversion hr; subst.
      destruct (sOptPushP20_sound ha wfa lta hsym1 ht hwf hlt) as [he1 [hw1 hl1]].
      cbn [rebuild6 rebuildZeroChain].
      exact (IH _ (SVZ0 :: sOptPushP20 a tail) (VZ0 :: optPushP20 aV tailV) hr
        (fun x hx => hawf x (or_intror hx)) (fun x hx => hage x (or_intror hx))
        (conj I he1) (conj I hw1) (conj I hl1)).
Qed.

Lemma apply6QAux_sound_gen {n : N} {env : N -> N} {qs : SymVal} {qV : N}
    (hqs : evalSymVal env qs qV) (wfq : SymValWF qs) (ltq : SymValLt n qs) :
  forall (revA : list SymVal) (pm : N) (revAV : list N),
    Forall2 (evalSymVal env) revA revAV ->
    (forall a, In a revA -> SymValWF a /\ SymValLt n a) ->
    (forall i : nat, (i + 1 < List.length revAV)%nat -> 2 * pm * 4 ^ N.of_nat i * qV <= nth i revAV 0) ->
    Forall2 (evalSymVal env) (apply6QAux qs pm revA) (subDeltaRev (pm * qV) revAV) /\
    (forall a, In a (apply6QAux qs pm revA) -> SymValWF a /\ SymValLt n a).
Proof.
  induction revA as [| a rest IH]; intros pm revAV hfa hwf hguard.
  - inversion hfa; subst. split; [constructor | intros ? []].
  - inversion hfa as [| ? aV ? rV ha hr]; subst.
    destruct (hwf a (or_introl eq_refl)) as [wfa lta].
    destruct rest as [| b rest'].
    + inversion hr; subst.
      destruct (svScale_sound env (2 * pm) qs qV hqs wfq) as [hsc_ev hsc_wf].
      destruct (svAdd_sound env a (svScale (2 * pm) qs) aV (2 * pm * qV) ha hsc_ev wfa hsc_wf) as [hadd_ev hadd_wf].
      replace (2 * pm * qV) with (2 * (pm * qV)) in hadd_ev by lia.
      cbn [apply6QAux subDeltaRev]. split; [constructor; [exact hadd_ev | constructor] |].
      intros x [<- | []]. split; [exact hadd_wf | exact (symValLt_svAdd lta (symValLt_svScale ltq))].
    + inversion hr as [| ? bV ? rV' hb hr']; subst.
      pose proof (hguard 0%nat ltac:(simpl; lia)) as h0.
      cbn [nth N.of_nat] in h0. rewrite N.pow_0_r, N.mul_1_r in h0.
      destruct (svScale_sound env (2 * pm) qs qV hqs wfq) as [hsc_ev hsc_wf].
      destruct (svSub_sound env a (svScale (2 * pm) qs) aV (2 * pm * qV) h0 ha hsc_ev wfa hsc_wf) as [hsub_ev hsub_wf].
      replace (2 * pm * qV) with (2 * (pm * qV)) in hsub_ev by lia.
      destruct (IH (4 * pm) (bV :: rV') hr (fun x hx => hwf x (or_intror hx))) as [ih_fa ih_wf].
      { intros i hi. pose proof (hguard (S i) ltac:(simpl in hi |- *; lia)) as h1.
        simpl nth in h1. rewrite pow4_succ_nat in h1.
        replace (2 * (4 * pm) * 4 ^ N.of_nat i * qV) with (2 * pm * (4 * 4 ^ N.of_nat i) * qV) by lia. exact h1. }
      replace (4 * pm * qV) with (4 * (pm * qV)) in ih_fa by lia.
      cbn [apply6QAux subDeltaRev].
      split; [constructor; assumption |].
      intros x [<- | hm]; [split; [exact hsub_wf | exact (symValLt_svSub lta (symValLt_svScale ltq))] | exact (ih_wf x hm)].
Qed.

Lemma apply6Q_sound {n : N} {env : N -> N} {qs : SymVal} {qV : N}
    (hqs : evalSymVal env qs qV) (wfq : SymValWF qs) (ltq : SymValLt n qs)
    (revA revA' : list SymVal) (revAV : list N)
    (hfa : Forall2 (evalSymVal env) revA revAV)
    (hwf : forall a, In a revA -> SymValWF a /\ SymValLt n a)
    (hguard : forall i : nat, (i + 1 < List.length revAV)%nat -> 1 + 3 * 4 ^ N.of_nat i * qV <= nth i revAV 0)
    (h : apply6Q qs revA = Some revA') :
  Forall2 (evalSymVal env) revA' (apply6DeltaRev qV revAV) /\
  (forall a, In a revA' -> SymValWF a /\ SymValLt n a).
Proof.
  destruct revA as [| a0 rest]; [discriminate |].
  inversion hfa as [| ? a0V ? rV ha0 hrest]; subst.
  destruct (hwf a0 (or_introl eq_refl)) as [wfa0 lta0].
  destruct rest as [| a1 rest'].
  - inversion hrest; subst. cbn [apply6Q] in h. inversion h; subst; clear h.
    destruct (svScale_sound env 3 qs qV hqs wfq) as [hsc_ev hsc_wf].
    destruct (svAdd_sound env a0 (svScale 3 qs) a0V (3 * qV) ha0 hsc_ev wfa0 hsc_wf) as [hadd_ev hadd_wf].
    cbn [apply6DeltaRev]. split; [constructor; [exact hadd_ev | constructor] |].
    intros x [<- | []]. split; [exact hadd_wf | exact (symValLt_svAdd lta0 (symValLt_svScale ltq))].
  - inversion hrest as [| ? a1V ? rV' ha1 hr']; subst.
    cbn [apply6Q] in h. inversion h; subst; clear h.
    pose proof (hguard 0%nat ltac:(simpl; lia)) as h0.
    cbn [nth N.of_nat] in h0. rewrite N.pow_0_r, N.mul_1_r in h0.
    destruct (svScale_sound env 3 qs qV hqs wfq) as [hsc_ev hsc_wf].
    destruct (svSub_sound env a0 (svScale 3 qs) a0V (3 * qV) ltac:(lia) ha0 hsc_ev wfa0 hsc_wf) as [hsub_ev hsub_wf].
    destruct (apply6QAux_sound_gen hqs wfq ltq (a1 :: rest') 6 (a1V :: rV') hrest (fun x hx => hwf x (or_intror hx))) as [ih_fa ih_wf].
    { intros i hi. pose proof (hguard (S i) ltac:(simpl in hi |- *; lia)) as h1.
      simpl nth in h1. rewrite pow4_succ_nat in h1.
      replace (2 * 6 * 4 ^ N.of_nat i * qV) with (3 * (4 * 4 ^ N.of_nat i) * qV) by ring.
      eapply N.le_trans; [| exact h1]. rewrite N.add_comm. apply N.le_add_r. }
    cbn [apply6DeltaRev]. split; [constructor; assumption |].
    intros x [<- | hm]; [split; [exact hsub_wf | exact (symValLt_svSub lta0 (symValLt_svScale ltq))] | exact (ih_wf x hm)].
Qed.

Lemma buildCands6_sound (origLimit : N) (T env : N -> N) (hT : TierOk T)
    (defs : DefTable) (nextSid : N) (hdefs : DefsOk origLimit T env defs nextSid) :
  forall (revA : list SymVal) (i p : N) (revAV : list N) (cs : list (N * N * SymVal)),
    Forall2 (evalSymVal env) revA revAV ->
    (forall a, In a revA -> SymValWF a /\ SymValLt nextSid a) ->
    buildCands6 defs i p revA = Some cs ->
    (forall idx d e, In (idx, d, e) cs ->
      exists j : nat, (j + 1 < List.length revAV)%nat /\ idx = i + N.of_nat j + 1 /\ d = p * 4 ^ N.of_nat j /\
        1 <= nth j revAV 0 /\ evalSymVal env e (nth j revAV 0 - 1) /\ SymValWF e /\ SymValLt nextSid e) /\
    (forall j : nat, (j + 1 < List.length revAV)%nat ->
      exists e, In (i + N.of_nat j + 1, p * 4 ^ N.of_nat j, e) cs /\
        1 <= nth j revAV 0 /\ evalSymVal env e (nth j revAV 0 - 1) /\ SymValWF e /\ SymValLt nextSid e).
Proof.
  induction revA as [| a rest IH]; intros i p revAV cs hfa hwf h.
  - inversion hfa; subst. cbn [buildCands6] in h. inversion h; subst.
    split; [intros ? ? ? [] | intros j hj; simpl in hj; lia].
  - inversion hfa as [| ? aV ? rV ha hr]; subst.
    destruct rest as [| b rest'].
    + inversion hr; subst. cbn [buildCands6] in h. inversion h; subst.
      split; [intros ? ? ? [] | intros j hj; simpl in hj; lia].
    + inversion hr; subst.
      change (buildCands6 defs i p (a :: b :: rest')) with
        (if negb (svIsGe defs a 1) then None
         else match buildCands6 defs (i + 1) (4 * p) (b :: rest') with
              | None => None
              | Some cs0 => Some ((i + 1, p, svSubNat a 1) :: cs0)
              end) in h.
      destruct (svIsGe defs a 1) eqn:Hge; [| discriminate]. cbn [negb] in h.
      destruct (buildCands6 defs (i + 1) (4 * p) (b :: rest')) as [cs' |] eqn:Hrec; [| discriminate].
      inversion h; subst cs; clear h.
      destruct (hwf a (or_introl eq_refl)) as [wfa lta].
      pose proof (svIsGe_sound origLimit T env hT defs nextSid hdefs a 1 aV ha wfa Hge) as ha1.
      destruct (svSubNat_sound env a aV 1 ha1 ha wfa) as [hsub_ev hsub_wf].
      pose proof (symValLt_svSubNat (k := 1) lta) as hsub_lt.
      destruct (IH (i + 1) (4 * p) _ cs' hr (fun x hx => hwf x (or_intror hx)) Hrec) as [ih1 ih2].
      split.
      * intros idx d e [heq | hmr].
        -- inversion heq; subst; clear heq. exists 0%nat.
           cbn [List.length nth N.of_nat]. rewrite N.pow_0_r, N.mul_1_r, N.add_0_r.
           repeat split; try lia; assumption.
        -- destruct (ih1 idx d e hmr) as [j [hj [hidx [hd [h1 [hev [hwfe hlte]]]]]]].
           exists (S j). simpl List.length in hj |- *. simpl nth. rewrite pow4_succ_nat.
           repeat split; first [lia | (rewrite hd; ring) | assumption].
      * intros [| j'] hj.
        -- exists (svSubNat a 1). cbn [nth N.of_nat]. rewrite N.pow_0_r, N.mul_1_r, N.add_0_r.
           repeat split; [left; reflexivity | exact ha1 | exact hsub_ev | exact hsub_wf | exact hsub_lt].
        -- simpl List.length in hj. destruct (ih2 j' ltac:(simpl List.length; lia)) as [e [hm [h1 [hev [hwfe hlte]]]]].
           exists e. simpl nth. rewrite pow4_succ_nat.
           replace (i + N.of_nat (S j') + 1) with (i + 1 + N.of_nat j' + 1) by lia.
           replace (p * (4 * 4 ^ N.of_nat j')) with (4 * p * 4 ^ N.of_nat j') by ring.
           repeat split; [right; exact hm | exact h1 | exact hev | exact hwfe | exact hlte].
Qed.

Lemma filterConcQs6_mem : forall (cands : list (N * N * SymVal)) (idx d n : N),
  In (idx, d, SVConc n) cands -> In (n / d) (filterConcQs6 cands).
Proof.
  induction cands as [| [[i0 d0] e0] rest IH]; intros idx d n hm; [contradiction |].
  destruct hm as [heq | hmr].
  - inversion heq; subst. left; reflexivity.
  - destruct e0; cbn [filterConcQs6]; [right |]; exact (IH idx d n hmr).
Qed.

Lemma checkDomConc6_mem (defs : DefTable) (qhh qeh : N) :
  forall (cands : list (N * N * SymVal)) (idx d den : N) (c : Z) (ts : list (N * Z)) (lb : N),
    checkDomConc6 defs qhh qeh cands = true ->
    In (idx, d, SVSym den c ts lb) cands ->
    exists iv, svIvBounds defs (SVSym den c ts lb) = Some iv /\
      towerLeStrictRatio (iv_hl iv) (iv_el iv) qhh qeh (log3Ceil d + 2) = true.
Proof.
  induction cands as [| [[i0 d0] e0] rest IH]; intros idx d den c ts lb hchk hm; [contradiction |].
  cbn [checkDomConc6] in hchk. apply andb_true_iff in hchk. destruct hchk as [hok hrest].
  destruct hm as [heq | hmr].
  - inversion heq; subst; clear heq.
    destruct (svIvBounds defs (SVSym den c ts lb)) as [[ehl eel ehh eeh] |] eqn:Hiv; [| discriminate].
    exists (mkTowerIv ehl eel ehh eeh). split; [reflexivity | exact hok].
  - exact (IH idx d den c ts lb hrest hmr).
Qed.

Lemma scoreCands6_mem (defs : DefTable) :
  forall (cands : list (N * N * SymVal)) (scored : list (N * N * SymVal * TowerIv)),
    scoreCands6 defs cands = Some scored ->
    (forall idx d e iv, In (idx, d, e, iv) scored -> In (idx, d, e) cands /\ svIvBounds defs e = Some iv) /\
    (forall idx d e, In (idx, d, e) cands -> exists iv, In (idx, d, e, iv) scored /\ svIvBounds defs e = Some iv).
Proof.
  induction cands as [| [[i0 d0] e0] rest IH]; intros scored h.
  - cbn [scoreCands6] in h. inversion h; subst. split; [intros ? ? ? ? [] | intros ? ? ? []].
  - cbn [scoreCands6] in h.
    destruct (svIvBounds defs e0) as [iv0 |] eqn:Hiv; [| discriminate].
    destruct (scoreCands6 defs rest) as [sr |] eqn:Hrec; [| discriminate].
    inversion h; subst scored; clear h.
    destruct (IH sr eq_refl) as [ih1 ih2].
    split.
    + intros idx d e iv [heq | hmr].
      * inversion heq; subst. split; [left; reflexivity | exact Hiv].
      * destruct (ih1 idx d e iv hmr) as [hc hi]. split; [right; exact hc | exact hi].
    + intros idx d e [heq | hmr].
      * inversion heq; subst. exists iv0. split; [left; reflexivity | exact Hiv].
      * destruct (ih2 idx d e hmr) as [iv [hs hi]]. exists iv. split; [right; exact hs | exact hi].
Qed.

Lemma findMinScored6_mem : forall rest cur, In (findMinScored6 cur rest) (cur :: rest).
Proof.
  induction rest as [| [[[i d] e] iv] tl IH]; intro cur; [left; reflexivity |].
  cbn [findMinScored6]. destruct cur as [[[ci cd] ce] biv].
  destruct ((iv_hl iv <? iv_hl biv) || ((iv_hl iv =? iv_hl biv) && (iv_el iv <? iv_el biv))).
  - right. exact (IH (i, d, e, iv)).
  - destruct (IH (ci, cd, ce, biv)) as [heq | hmr]; [left; exact heq | right; right; exact hmr].
Qed.

Lemma checkStrict6_mem (defs : DefTable) (bidx bdiv : N) (bexpr : SymVal) (biv : TowerIv) :
  forall scored idx d e iv, checkStrict6 defs bidx bdiv bexpr biv scored = true ->
    In (idx, d, e, iv) scored -> idx <> bidx -> exprLtDiv defs bexpr bdiv biv e d iv = true.
Proof.
  induction scored as [| [[[i0 d0] e0] iv0] rest IH]; intros idx d e iv hchk hm hne; [contradiction |].
  cbn [checkStrict6] in hchk. apply andb_true_iff in hchk. destruct hchk as [hok hrest].
  destruct hm as [heq | hmr].
  - inversion heq; subst; clear heq.
    replace (idx =? bidx) with false in hok by (symmetry; apply N.eqb_neq; exact hne). exact hok.
  - exact (IH idx d e iv hrest hmr hne).
Qed.

Lemma findStrict6_sound (defs : DefTable) (all : list (N * N * SymVal * TowerIv)) :
  forall l i d e iv, findStrict6 defs all l = Some (i, d, e, iv) ->
    In (i, d, e, iv) l /\ checkStrict6 defs i d e iv all = true.
Proof.
  induction l as [| [[[i0 d0] e0] iv0] rest IH]; intros i d e iv h; [discriminate |].
  cbn [findStrict6] in h.
  destruct (checkStrict6 defs i0 d0 e0 iv0 all) eqn:Hc.
  - inversion h; subst; clear h. split; [left; reflexivity | exact Hc].
  - destruct (IH i d e iv h) as [hm hok]. split; [right; exact hm | exact hok].
Qed.

Lemma sTry6Cycle_sound (origLimit : N) (T env : N -> N) (hT : TierOk T)
    (defs : DefTable) (nextSid : N) (hdefs : DefsOk origLimit T env defs nextSid)
    (hdlt : DefsLt nextSid defs)
    (cache cache' : ModCache) (hcache : CacheOk env cache) (hclt : CacheLt nextSid cache)
    (sv sv' : list SVTok) (ts : list VTok) (e3 : bool)
    (ht : EvalToks env sv ts) (wft : SVToksWF sv) (ltt : SVToksLt nextSid sv)
    (h : sTry6Cycle defs cache sv = Some (sv', cache')) :
  CacheOk env cache' /\ CacheLt nextSid cache' /\
  exists ts',
    encodeRaw (REra false ts e3) -[ tm ]->+ encodeRaw (REra false ts' e3) /\
    EvalToks env sv' ts' /\ SVToksWF sv' /\ SVToksLt nextSid sv'.
Proof.
  unfold sTry6Cycle in h.
  destruct (has6Pattern sv) eqn:Hp; [| discriminate]. cbn [negb] in h.
  set (split0 := match sv with SVP20 k :: r => ([svAddNat k 1], r) | _ => ([SVConc 0], sv) end) in *.
  assert (hsplit : exists fwd0 fwd0V rest0 rest0V,
    split0 = (fwd0, rest0) /\
    Forall2 (evalSymVal env) fwd0 fwd0V /\
    (forall a, In a fwd0 -> SymValWF a /\ SymValLt nextSid a) /\
    fwd0 <> [] /\
    EvalToks env rest0 rest0V /\ SVToksWF rest0 /\ SVToksLt nextSid rest0 /\
    (NotHeadP20 rest0V -> ts = rebuildZeroChain fwd0V rest0V)).
  { destruct sv as [| [| | k] tl]; destruct ts as [| [| | kv] tr];
      cbn [EvalToks EvalTok] in ht; try tauto.
    - discriminate Hp.
    - exists [SVConc 0], [0], (SVZ0 :: tl), (VZ0 :: tr).
      split; [reflexivity | split; [constructor; [reflexivity | constructor] | split; [intros a [<- | []]; split; exact I | split; [discriminate | split; [exact ht | split; [exact wft | split; [exact ltt | intros _; reflexivity]]]]]]].
    - exists [SVConc 0], [0], (SVD2 :: tl), (VD2 :: tr).
      split; [reflexivity | split; [constructor; [reflexivity | constructor] | split; [intros a [<- | []]; split; exact I | split; [discriminate | split; [exact ht | split; [exact wft | split; [exact ltt | intros _; reflexivity]]]]]]].
    - destruct ht as [hk ht2]. destruct wft as [wfk wf2]. destruct ltt as [ltk lt2].
      destruct (svAddNat_sound env k kv 1 hk wfk) as [hk1_ev hk1_wf].
      exists [svAddNat k 1], [kv + 1], tl, tr.
      split; [reflexivity | split; [constructor; [exact hk1_ev | constructor] | split; [intros a [<- | []]; split; [exact hk1_wf | exact (symValLt_svAddNat ltk)] | split; [discriminate | split; [exact ht2 | split; [exact wf2 | split; [exact lt2 | intro hnp; cbn [rebuildZeroChain]; symmetry; exact (optPushP20_succ_of_notHeadP20 kv tr hnp)]]]]]]]. }
  destruct hsplit as [fwd0 [fwd0V [rest0 [rest0V [Hsp0 [hfwd0 [hfwf0 [hfne0 [hrest_e [hrest_w [hrest_l hts_eq]]]]]]]]]]].
  rewrite Hsp0 in h.
  destruct (parse6Fwd rest0 fwd0) as [[[revA atgt] tail0] |] eqn:Hparse; [| discriminate].
  unfold parse6Fwd in Hparse.
  destruct (parse6FwdAux_sound nextSid env 200%nat rest0 rest0V fwd0 fwd0V revA atgt tail0
    hrest_e hrest_w hrest_l hfwd0 hfwf0 hfne0 Hparse)
    as [hnp [revAV [atgtV [ak [svRest [z [tailRestV [Htail0 [Hz0 [hat_ev [hat_wf [hat_lt
        [hak_ev [hak_wf [hak_lt [hsr_e [hsr_w [hsr_l [hrev_fa [hrev_wf [hrev_ne hreb_eq]]]]]]]]]]]]]]]]]]]]].
  subst tail0.
  assert (hts_reb : ts = rebuildZeroChain revAV (VD2 :: VP20 0 :: VD2 :: VP20 (atgtV - 1) :: tailRestV))
    by (transitivity (rebuildZeroChain fwd0V rest0V); [exact (hts_eq hnp) | exact hreb_eq]).
  destruct (svIsGe defs atgt 2) eqn:Hat2; [| discriminate]. cbn [negb] in h.
  pose proof (svIsGe_sound origLimit T env hT defs nextSid hdefs atgt 2 atgtV hat_ev hat_wf Hat2) as hatgt2.
  destruct (buildCands6 defs 0 3 revA) as [candsRest |] eqn:Hbc; [| discriminate].
  destruct (buildCands6_sound origLimit T env hT defs nextSid hdefs revA 0 3 revAV candsRest hrev_fa hrev_wf Hbc)
    as [hbc1 hbc2].
  set (cands := (0, 1, svSubNat atgt 1) :: candsRest) in *.
  destruct (svSubNat_sound env atgt atgtV 1 ltac:(lia) hat_ev hat_wf) as [hatm1_ev hatm1_wf].
  pose proof (symValLt_svSubNat (k := 1) hat_lt) as hatm1_lt.
  assert (hcands_info : forall idx d e, In (idx, d, e) cands ->
      0 < d /\ SymValWF e /\ SymValLt nextSid e /\
      exists eV, evalSymVal env e eV /\
        ((idx = 0 /\ d = 1 /\ eV = atgtV - 1) \/
         (exists j : nat, (j + 1 < List.length revAV)%nat /\ idx = N.of_nat j + 1 /\ d = 3 * 4 ^ N.of_nat j /\
            1 <= nth j revAV 0 /\ eV = nth j revAV 0 - 1))).
  { intros idx d e [heq | hmr].
    - inversion heq; subst; clear heq.
      split; [lia | split; [exact hatm1_wf | split; [exact hatm1_lt |]]].
      exists (atgtV - 1). split; [exact hatm1_ev | left; repeat split; reflexivity].
    - destruct (hbc1 idx d e hmr) as [j [hj [hidx [hd [h1 [hev [hwfe hlte]]]]]]].
      assert (hdpos : 0 < d) by (rewrite hd; pose proof (pow_pos_base 4 (N.of_nat j) ltac:(lia)); lia).
      split; [exact hdpos | split; [exact hwfe | split; [exact hlte |]]].
      exists (nth j revAV 0 - 1). split; [exact hev | right; exists j; repeat split; try lia; assumption]. }
  assert (hq_post : forall qs cache1 qV,
      CacheOk env cache1 -> CacheLt nextSid cache1 ->
      1 <= qV -> evalSymVal env qs qV -> SymValWF qs -> SymValLt nextSid qs ->
      (forall idx d e eV, In (idx, d, e) cands -> evalSymVal env e eV -> d * qV <= eV) ->
      match apply6Q qs revA with
      | None => None
      | Some revA' =>
          match refreshSymList defs revA' with
          | None => None
          | Some revA'' =>
              match refreshSymLb defs (svSub ak qs) with
              | None => None
              | Some ak' =>
                  Some (rebuild6 (SVD2 :: SVP20 z :: SVD2 :: SVP20 ak' :: svRest) revA'', cache1)
              end
          end
      end = Some (sv', cache') ->
      CacheOk env cache' /\ CacheLt nextSid cache' /\
      exists ts',
        encodeRaw (REra false ts e3) -[ tm ]->+ encodeRaw (REra false ts' e3) /\
        EvalToks env sv' ts' /\ SVToksWF sv' /\ SVToksLt nextSid sv').
  { intros qs cache1 qV hc1_ok hc1_lt hqV1 hqs_ev hqs_wf hqs_lt hq_all hpost.
    destruct (apply6Q qs revA) as [revA' |] eqn:Ha6; [| discriminate].
    destruct (refreshSymList defs revA') as [revA'' |] eqn:Href; [| discriminate].
    destruct (refreshSymLb defs (svSub ak qs)) as [ak' |] eqn:Hrak; [| discriminate].
    inversion hpost; subst sv' cache'; clear hpost.
    assert (hq_atgt : qV + 1 <= atgtV).
    { pose proof (hq_all 0 1 (svSubNat atgt 1) (atgtV - 1) (or_introl eq_refl) hatm1_ev). lia. }
    assert (hq_guard : forall i : nat, (i + 1 < List.length revAV)%nat -> 1 + 3 * 4 ^ N.of_nat i * qV <= nth i revAV 0).
    { intros i hi. destruct (hbc2 i hi) as [e [hm [h1 [hev _]]]].
      pose proof (hq_all _ _ e _ (or_intror hm) hev) as hle. lia. }
    destruct (apply6Q_sound hqs_ev hqs_wf hqs_lt revA revA' revAV hrev_fa hrev_wf hq_guard Ha6)
      as [hrev'_fa hrev'_wf].
    destruct (refreshSymList_sound origLimit T env hT defs nextSid hdefs revA' revA'' _ hrev'_fa
      (fun a ha => proj1 (hrev'_wf a ha)) Href) as [hrev''_fa hrev''_wf0].
    destruct (refreshSymList_lt (fun a ha => proj2 (hrev'_wf a ha)) Href) as [hrev''_lt hrev''_ge1].
    destruct (svSub_sound env ak qs (atgtV - 1) qV ltac:(lia) hak_ev hqs_ev hak_wf hqs_wf) as [haksub_ev haksub_wf].
    destruct (refreshSymLb_sound origLimit T env hT defs nextSid hdefs _ ak' (atgtV - 1 - qV) haksub_ev haksub_wf Hrak)
      as [hak'_ev hak'_wf].
    pose proof (symValLt_refreshSymLb (symValLt_svSub hak_lt hqs_lt) Hrak) as hak'_lt.
    replace (atgtV - 1 - qV) with (atgtV - qV - 1) in hak'_ev by lia.
    assert (hz_ev : evalSymVal env z 0) by (destruct z; [cbn [svIsEq] in Hz0; apply N.eqb_eq in Hz0; subst; reflexivity | discriminate]).
    assert (hz_wf : SymValWF z) by (destruct z; [exact I | discriminate]).
    assert (hz_lt : SymValLt nextSid z) by (destruct z; [exact I | discriminate]).
    destruct (rebuild6_sound revA'' (apply6DeltaRev qV revAV)
      (SVD2 :: SVP20 z :: SVD2 :: SVP20 ak' :: svRest)
      (VD2 :: VP20 0 :: VD2 :: VP20 (atgtV - qV - 1) :: tailRestV)
      hrev''_fa (fun a ha => conj (hrev''_wf0 a ha) (hrev''_lt a ha)) hrev''_ge1
      (conj I (conj hz_ev (conj I (conj hak'_ev hsr_e))))
      (conj I (conj hz_wf (conj I (conj hak'_wf hsr_w))))
      (conj I (conj hz_lt (conj I (conj hak'_lt hsr_l))))) as [hout_e [hout_w hout_l]].
    pose proof (sixCycle_iter_target_sound qV revAV atgtV tailRestV e3 hqV1 hq_atgt hrev_ne hq_guard) as hreach.
    rewrite <- hts_reb in hreach.
    split; [exact hc1_ok | split; [exact hc1_lt |]].
    exists (rebuildZeroChain (apply6DeltaRev qV revAV) (VD2 :: VP20 0 :: VD2 :: VP20 (atgtV - qV - 1) :: tailRestV)).
    repeat split; assumption. }
  destruct (filterConcQs6 cands) as [| q0 qr] eqn:Hfc.
  - destruct (scoreCands6 defs cands) as [[| s0 sr] |] eqn:Hsc; try discriminate.
    pose proof (findMinScored6_mem sr s0) as hmin_mem.
    destruct (findMinScored6 s0 sr) as [[[bidx0 bdiv0] bexpr0] biv0] eqn:Hmin.
    set (chosen :=
      if checkStrict6 defs bidx0 bdiv0 bexpr0 biv0 (s0 :: sr) then Some (bidx0, bdiv0, bexpr0, biv0)
      else findStrict6 defs (s0 :: sr) (s0 :: sr)) in *.
    destruct chosen as [[[[bidx bdiv] bexpr] biv] |] eqn:Hch; [| discriminate].
    assert (hchosen : In (bidx, bdiv, bexpr, biv) (s0 :: sr) /\
                      checkStrict6 defs bidx bdiv bexpr biv (s0 :: sr) = true).
    { unfold chosen in Hch.
      destruct (checkStrict6 defs bidx0 bdiv0 bexpr0 biv0 (s0 :: sr)) eqn:Hst.
      - inversion Hch; subst; clear Hch. split; [exact hmin_mem | exact Hst].
      - exact (findStrict6_sound defs (s0 :: sr) (s0 :: sr) bidx bdiv bexpr biv Hch). }
    destruct hchosen as [hmem_b hstr].
    destruct (svDivMod defs cache bexpr bdiv) as [[[qs0 rem0] c1] |] eqn:Hdm; [| discriminate].
    destruct (svIsGe defs qs0 1) eqn:Hq1; [| discriminate].
    destruct (scoreCands6_mem defs cands (s0 :: sr) Hsc) as [hsm1 hsm2].
    destruct (hsm1 bidx bdiv bexpr biv hmem_b) as [hb_c hb_iv].
    destruct (hcands_info bidx bdiv bexpr hb_c) as [hbdiv_pos [hbwf [hblt [beV [hbe_ev hb_or]]]]].
    destruct (svDivMod_sound origLimit T env defs nextSid hdefs cache bexpr bdiv qs0 rem0 c1 hcache hbwf Hdm)
      as [_ [hc1_ok [hqs_wf hdiv_spec]]].
    destruct (svDivMod_lt hdlt hclt hblt Hdm) as [hc1_lt hqs_lt].
    destruct (hdiv_spec beV hbe_ev) as [_ hqs_ev].
    pose proof (svIsGe_sound origLimit T env hT defs nextSid hdefs qs0 1 _ hqs_ev hqs_wf Hq1) as hqV1.
    pose proof (proj2 (svIvBounds_sound origLimit T env hT defs nextSid hdefs bexpr beV biv hbe_ev hbwf hb_iv)) as hb_hi.
    apply (hq_post qs0 c1 (beV / bdiv) hc1_ok hc1_lt hqV1 hqs_ev hqs_wf hqs_lt); [| exact h].
    intros idx d e eV hmc hev.
    destruct (N.eq_dec idx bidx) as [-> | hne].
    + destruct (hcands_info bidx d e hmc) as [_ [_ [_ [eV1 [he1 hc1_or]]]]].
      pose proof (evalSymVal_unique env e eV eV1 hev he1) as ->.
      assert (hsame : d = bdiv /\ eV1 = beV).
      { destruct hc1_or as [[h01 [-> ->]] | [j1 [hj1 [h1 [-> [_ ->]]]]]];
        destruct hb_or as [[h02 [-> ->]] | [j2 [hj2 [h2 [-> [_ ->]]]]]];
        try lia; try (split; reflexivity).
        replace j1 with j2 by lia. split; reflexivity. }
      destruct hsame as [-> ->]. apply N.Div0.mul_div_le.
    + destruct (hsm2 idx d e hmc) as [iv [hms hiv]].
      pose proof (checkStrict6_mem defs bidx bdiv bexpr biv (s0 :: sr) idx d e iv hstr hms hne) as hlt_div.
      destruct (hcands_info idx d e hmc) as [_ [he_wf _]].
      pose proof (proj1 (svIvBounds_sound origLimit T env hT defs nextSid hdefs e eV iv hev he_wf hiv)) as he_lo.
      pose proof (exprLtDiv_mul3_sound origLimit T env hT defs nextSid hdefs
        bexpr e bdiv d biv iv beV eV beV eV (beV / bdiv)
        hbdiv_pos hbe_ev hbwf hev he_wf (N.le_refl _) (N.le_refl _) hb_hi he_lo (N.Div0.mul_div_le beV bdiv) hlt_div) as h3.
      nia.
  - set (bestQ := minNatList q0 qr) in *.
    destruct (bestQ <? 1) eqn:Hbq1; [discriminate |]. apply N.ltb_ge in Hbq1.
    destruct (ivOfNat bestQ) as [qhl qel qhh qeh] eqn:Hivq.
    destruct (checkDomConc6 defs qhh qeh cands) eqn:Hdom; [| discriminate].
    apply (hq_post (SVConc bestQ) cache bestQ hcache hclt Hbq1 eq_refl I I); [| exact h].
    intros idx d e eV hmc hev.
    destruct e as [n | den c0 ts0 lb0].
    + cbn [evalSymVal] in hev. subst n.
      assert (hmem_q : In (eV / d) (q0 :: qr)) by (rewrite <- Hfc; exact (filterConcQs6_mem cands idx d eV hmc)).
      destruct (minNatList_le qr q0) as [hml0 hmlr].
      assert (hq_le : bestQ <= eV / d) by (destruct hmem_q as [<- | hm]; [exact hml0 | exact (hmlr _ hm)]).
      destruct (hcands_info idx d (SVConc eV) hmc) as [hdpos _].
      pose proof (N.Div0.mul_div_le eV d). nia.
    + destruct (checkDomConc6_mem defs qhh qeh cands idx d den c0 ts0 lb0 Hdom hmc) as [iv [hiv hrat_b]].
      destruct (hcands_info idx d (SVSym den c0 ts0 lb0) hmc) as [_ [he_wf _]].
      pose proof (proj1 (svIvBounds_sound origLimit T env hT defs nextSid hdefs _ eV iv hev he_wf hiv)) as he_lo.
      pose proof (ivOfNat_sound T bestQ) as hq_iv. rewrite Hivq in hq_iv.
      destruct hq_iv as [_ [_ [_ hq_hi]]]. cbn [iv_hh iv_eh] in hq_hi.
      pose proof (towerLeStrictRatio_sound T hT (iv_hl iv) (iv_el iv) qhh qeh (log3Ceil d + 2) hrat_b) as hrat.
      pose proof (log3Ceil_sound d) as hd_le.
      assert (hd_le2 : d <= 3 ^ (log3Ceil d + 2)) by (rewrite N.pow_add_r; change (3 ^ 2) with 9; lia).
      nia.
Qed.

(* -------------------------------------------------------------------------- *)
(* 2C.3. `sTryRollFast_sound`                                                 *)
(* -------------------------------------------------------------------------- *)

Fixpoint OpsEval (env : N -> N) (n : N) (ops : list (SymVal * N)) (opsV : list (N * N)) : Prop :=
  match ops, opsV with
  | [], [] => True
  | (sv, c1) :: r1, (v, c2) :: r2 =>
      evalSymVal env sv v /\ SymValWF sv /\ SymValLt n sv /\ c1 = c2 /\ OpsEval env n r1 r2
  | _, _ => False
  end.

Fixpoint OpsChainOk (ops : list (N * N)) (c : N) : Prop :=
  match ops with
  | [] => True
  | [(v0, _)] => 1 <= v0 + 2 * c
  | (vj, cj) :: rest => (2 * c + 1 <= vj) /\ OpsChainOk rest (4 * c + cj)
  end.

Definition OpsSafe (ops : list (N * N)) (hasInner hasCap : bool) (cap : N) : Prop :=
  (hasInner = false -> ops = [] /\ hasCap = false) /\
  (hasInner = true ->
    (hasCap = false -> exists v0 c0, ops = [(v0, c0)] /\ 1 <= v0) /\
    (hasCap = true -> forall c, c <= cap -> OpsChainOk ops c)).

Lemma opsSafe_chain0 {ops : list (N * N)} {hasCap : bool} {cap : N}
    (hs : OpsSafe ops true hasCap cap) : OpsChainOk ops 0.
Proof.
  destruct hs as [_ hT]. specialize (hT eq_refl). destruct hasCap.
  - exact (proj2 hT eq_refl 0 ltac:(lia)).
  - destruct (proj1 hT eq_refl) as [v0 [c0 [-> h1]]]. cbn [OpsChainOk]. lia.
Qed.

Lemma rebuildSRoll_sound {n : N} {env : N -> N} :
  forall (ops : list (SymVal * N)) (opsV : list (N * N)) (cAcc : N) (sv : list SVTok) (ts : list VTok),
    OpsEval env n ops opsV -> OpsChainOk opsV cAcc ->
    EvalToks env sv ts -> SVToksWF sv -> SVToksLt n sv ->
    EvalToks env (rebuildSRoll ops cAcc sv) (rebuildFastRoll opsV cAcc ts) /\
    SVToksWF (rebuildSRoll ops cAcc sv) /\ SVToksLt n (rebuildSRoll ops cAcc sv).
Proof.
  induction ops as [| [topA cC] rest IH]; intros opsV cAcc sv ts hev hok ht hw hl.
  - destruct opsV; [| contradiction]. repeat split; assumption.
  - destruct opsV as [| [vj cj] rV]; [contradiction |].
    destruct hev as [he1 [wfa [lta [hceq hrest]]]]. subst cj.
    destruct rest as [| [op2a op2b] rest']; destruct rV as [| [v2a v2b] vrest];
      cbn [OpsEval] in hrest; try contradiction.
    + cbn [rebuildSRoll rebuildFastRoll]. cbn [OpsChainOk] in hok.
      destruct (svAddNat_sound env topA vj (2 * cAcc) he1 wfa) as [hadd_ev hadd_wf].
      exact (sOptPushP20_sound hadd_ev hadd_wf (symValLt_svAddNat (k := 2 * cAcc) lta)
        (fun _ _ _ _ _ => hok) ht hw hl).
    + cbn [rebuildSRoll rebuildFastRoll]. cbn [OpsChainOk] in hok.
      destruct hok as [hge hokr].
      destruct (svSubNat_sound env topA vj (2 * cAcc) ltac:(lia) he1 wfa) as [hsub_ev hsub_wf].
      destruct (sOptPushP20_sound hsub_ev hsub_wf (symValLt_svSubNat (k := 2 * cAcc) lta)
        (fun _ _ _ _ _ => ltac:(lia)) ht hw hl) as [he' [hw' hl']].
      exact (IH ((v2a, v2b) :: vrest) (4 * cAcc + cC)
        (SVZ0 :: sOptPushP20 (svSubNat topA (2 * cAcc)) sv)
        (VZ0 :: optPushP20 (vj - 2 * cAcc) ts)
        hrest hokr (conj I he') (conj I hw') (conj I hl')).
Qed.

Definition sepOfNat (s : N) : Sep4 :=
  if s =? 3 then S3_sep
  else if s =? 2 then S2_sep
  else if s =? 1 then S1_sep
  else S0_sep.

Lemma sRollStep_sound (origLimit : N) (T env : N -> N) (hT : TierOk T)
    (defs : DefTable) (nextSid : N) (hdefs : DefsOk origLimit T env defs nextSid)
    (hasInner hasCap : bool) (cap : N) (top : SymVal) (ops : list (SymVal * N))
    (sep : N) (hsep : sep <= 3) (aNext : SymVal) (aNextV : N)
    (acc : FastRollAcc)
    (hhi : fra_hasInner acc = hasInner) (hhc : fra_hasCap acc = hasCap)
    (hcap : hasCap = true -> cap <= fra_cap acc)
    (htop_ev : evalSymVal env top (fra_top acc)) (htop_wf : SymValWF top) (htop_lt : SymValLt nextSid top)
    (hops_ev : OpsEval env nextSid ops (fra_ops acc)) (hsafe : OpsSafe (fra_ops acc) hasInner hasCap cap)
    (ha_ev : evalSymVal env aNext aNextV) (ha_wf : SymValWF aNext) (ha_lt : SymValLt nextSid aNext)
    (hi' hc' : bool) (cap' : N) (top' : SymVal) (ops' : list (SymVal * N))
    (h : sRollStep defs hasInner hasCap cap top ops sep aNext = Some (hi', hc', cap', top', ops')) :
  exists acc', stepFastRollAcc acc (sepOfNat sep) aNextV = Some acc' /\
    fra_hasInner acc' = hi' /\ hi' = true /\
    fra_hasCap acc' = hc' /\ (hc' = true -> cap' <= fra_cap acc') /\
    1 <= fra_top acc' /\
    evalSymVal env top' (fra_top acc') /\ SymValWF top' /\ SymValLt nextSid top' /\
    OpsEval env nextSid ops' (fra_ops acc') /\ OpsSafe (fra_ops acc') hi' hc' cap'.
Proof.
  unfold sRollStep in h.
  set (sRollCap := fun (cC : N) (topA : SymVal) =>
    match topA with
    | SVConc tv =>
        let capT := if tv <? 1 then 0 else N.div2 (tv - 1) in
        if negb hasCap then (true, capT)
        else (true, N.min capT (N.div2 (N.div2 (cap - cC))))
    | SVSym _ _ _ lb =>
        if hasCap then
          let cap4 := N.div2 (N.div2 (cap - cC)) in
          if N.succ_double cap4 <=? lb then (true, cap4)
          else
            let capT :=
              if svIsGe defs topA 10000000000000000000000000000000000000000 then
                4999999999999999999999999999999999999999
              else if 1 <=? lb then N.div2 (lb - 1)
              else if svIsGe defs topA bigLb then N.div2 (bigLb - 1)
              else if svIsGe defs topA 1000000 then 499999
              else 0 in
            (true, N.min capT cap4)
        else
          let capT :=
            if svIsGe defs topA 10000000000000000000000000000000000000000 then
              4999999999999999999999999999999999999999
            else if 1 <=? lb then N.div2 (lb - 1)
            else if svIsGe defs topA bigLb then N.div2 (bigLb - 1)
            else if svIsGe defs topA 1000000 then 499999
            else 0 in
          (true, capT)
    end).
  assert (hdiv4 : forall n, N.div2 (N.div2 n) = n / 4)
    by (intro n; rewrite !N.div2_div, N.Div0.div_div; reflexivity).
  assert (hcap_le_top : forall cC topA topAV,
      evalSymVal env topA topAV -> SymValWF topA ->
      fst (sRollCap cC topA) = true /\
      snd (sRollCap cC topA) <= (let capTop := if topAV <? 1 then 0 else (topAV - 1) / 2 in
                  if negb hasCap then capTop else N.min ((cap - cC) / 4) capTop)).
  { intros cC topA topAV hta_ev hta_wf. unfold sRollCap.
    destruct topA as [tv | den c ts lb].
    - cbn [evalSymVal] in hta_ev. subst tv.
      rewrite hdiv4, N.div2_div.
      destruct hasCap; cbn [fst snd negb]; (split; [reflexivity | try rewrite N.min_comm; apply N.le_refl]).
    - set (capT :=
        if svIsGe defs (SVSym den c ts lb) 10000000000000000000000000000000000000000 then
          4999999999999999999999999999999999999999
        else if 1 <=? lb then N.div2 (lb - 1)
        else if svIsGe defs (SVSym den c ts lb) bigLb then N.div2 (bigLb - 1)
        else if svIsGe defs (SVSym den c ts lb) 1000000 then 499999
        else 0).
      assert (hct_le : capT <= (if topAV <? 1 then 0 else (topAV - 1) / 2)).
      { unfold capT. rewrite !N.div2_div.
        destruct (svIsGe defs (SVSym den c ts lb) 10000000000000000000000000000000000000000) eqn:H40.
        - pose proof (svIsGe_sound origLimit T env hT defs nextSid hdefs _ _ topAV hta_ev hta_wf H40) as hge.
          replace (topAV <? 1) with false by (symmetry; apply N.ltb_ge; lia).
          apply N.div_le_lower_bound; lia.
        - destruct (1 <=? lb) eqn:H1.
          + apply N.leb_le in H1. destruct hta_ev as [_ [hlb _]].
            replace (topAV <? 1) with false by (symmetry; apply N.ltb_ge; lia).
            apply N.Div0.div_le_mono; lia.
          + destruct (svIsGe defs (SVSym den c ts lb) bigLb) eqn:Hbig.
            * pose proof (svIsGe_sound origLimit T env hT defs nextSid hdefs _ bigLb topAV hta_ev hta_wf Hbig) as hge.
              unfold bigLb in hge |- *. replace (topAV <? 1) with false by (symmetry; apply N.ltb_ge; lia).
              apply N.div_le_lower_bound; lia.
            * destruct (svIsGe defs (SVSym den c ts lb) 1000000) eqn:H1m.
              -- pose proof (svIsGe_sound origLimit T env hT defs nextSid hdefs _ 1000000 topAV hta_ev hta_wf H1m) as hge.
                 replace (topAV <? 1) with false by (symmetry; apply N.ltb_ge; lia).
                 apply N.div_le_lower_bound; lia.
              -- lia. }
      destruct hasCap.
      + rewrite hdiv4.
        destruct (N.succ_double ((cap - cC) / 4) <=? lb) eqn:Hle.
        * apply N.leb_le in Hle. rewrite N.succ_double_spec in Hle.
          destruct hta_ev as [_ [hlb _]].
          cbn [fst snd negb]. split; [reflexivity |].
          replace (topAV <? 1) with false by (symmetry; apply N.ltb_ge; lia).
          assert (hdiv : (cap - cC) / 4 <= (topAV - 1) / 2).
          { apply N.div_le_lower_bound; [lia | lia]. }
          cbv zeta. apply N.min_glb; [apply N.le_refl | exact hdiv].
        * fold capT. cbn [fst snd negb]. split; [reflexivity |].
          apply N.min_glb; [apply N.le_min_r | eapply N.le_trans; [apply N.le_min_l | exact hct_le]].
      + fold capT. cbn [fst snd negb]. split; [reflexivity | exact hct_le]. }
  assert (hmk_safe : forall topAV cC capN hasCapN,
      1 <= topAV ->
      (hasInner = false -> hasCapN = false) ->
      (hasInner = true -> hasCapN = true /\
        capN <= (let capTop := if topAV <? 1 then 0 else (topAV - 1) / 2 in
                 if negb hasCap then capTop else N.min ((cap - cC) / 4) capTop)) ->
      (hasInner = true -> hasCap = true -> cC <= cap) ->
      OpsSafe ((topAV, cC) :: fra_ops acc) true hasCapN capN).
  { intros topAV cC capN hasCapN h1 hfalse htrue hcC.
    split; [discriminate | intros _].
    destruct hasInner.
    - destruct (htrue eq_refl) as [hhcN hcapN_le].
      split; [rewrite hhcN; discriminate | intros _ c hc].
      replace (topAV <? 1) with false in hcapN_le by (symmetry; apply N.ltb_ge; lia).
      assert (hcapTop : capN <= (topAV - 1) / 2) by (destruct hasCap; cbn [negb] in hcapN_le; lia).
      assert (h2c1 : 2 * c + 1 <= topAV).
      { pose proof (N.Div0.mul_div_le (topAV - 1) 2). lia. }
      destruct hasCap.
      + pose proof (hcC eq_refl eq_refl) as hcC_le.
        cbn [negb] in hcapN_le.
        assert (h4c : 4 * c + cC <= cap).
        { pose proof (N.Div0.mul_div_le (cap - cC) 4). lia. }
        pose proof (proj2 (proj2 hsafe eq_refl) eq_refl (4 * c + cC) h4c) as hch.
        destruct (fra_ops acc); cbn [OpsChainOk]; [lia | split; assumption].
      + destruct (proj1 (proj2 hsafe eq_refl) eq_refl) as [v0 [c0 [hops_eq hv0]]].
        rewrite hops_eq. cbn [OpsChainOk]. split; [exact h2c1 | lia].
    - pose proof (hfalse eq_refl) as hhcN.
      destruct (proj1 hsafe eq_refl) as [hnil _]. rewrite hnil.
      split; [intros _; exists topAV, cC; split; [reflexivity | exact h1] | rewrite hhcN; discriminate]. }
  assert (hsep_cases : sep = 3 \/ sep = 2 \/ sep = 1 \/ sep = 0) by lia.
  destruct hsep_cases as [-> | [-> | [-> | ->]]].
  - (* sep = 3 *)
    cbn [N.eqb] in h. destruct (svIsGe defs aNext 1) eqn:Hok; [| discriminate]. cbn [negb] in h.
    pose proof (svIsGe_sound origLimit T env hT defs nextSid hdefs aNext 1 aNextV ha_ev ha_wf Hok) as ha1.
    destruct (svAddNat_sound env top (fra_top acc) 1 htop_ev htop_wf) as [htopA_ev htopA_wf].
    pose proof (symValLt_svAddNat (k := 1) htop_lt) as htopA_lt.
    pose proof (hcap_le_top 0 (svAddNat top 1) (fra_top acc + 1) htopA_ev htopA_wf) as hct.
    change ((let '(hasCapN, capN) := if negb hasInner then (false, 0) else sRollCap 0 (svAddNat top 1) in
      Some (true, hasCapN, capN, aNext, (svAddNat top 1, 0) :: ops)) = Some (hi', hc', cap', top', ops')) in h.
    destruct (if negb hasInner then (false, 0) else sRollCap 0 (svAddNat top 1)) as [hcn cn] eqn:Hcp.
    inversion h; subst hi' hc' cap' top' ops'; clear h.
    eexists. unfold stepFastRollAcc, sepOfNat.
    replace (1 <=? aNextV) with true by (symmetry; apply N.leb_le; lia).
    cbn [negb]. split; [reflexivity |].
    cbn [fra_hasInner fra_hasCap fra_cap fra_top fra_ops OpsEval].
    split; [reflexivity | split; [reflexivity | split; [| split; [| split; [lia | split; [exact ha_ev | split; [exact ha_wf | split; [exact ha_lt | split; [split; [exact htopA_ev | split; [exact htopA_wf | split; [exact htopA_lt | split; [reflexivity | exact hops_ev]]]] |]]]]]]]]].
    + destruct hasInner; [rewrite hhi; cbn [negb] in Hcp; rewrite Hcp in hct; exact (eq_sym (proj1 hct)) | rewrite hhi; inversion Hcp; reflexivity].
    + intro hh'. destruct hasInner; [| inversion Hcp; subst; discriminate].
      rewrite hhi, hhc. cbn [negb] in Hcp |- *. rewrite Hcp in hct.
      destruct hct as [_ hct2]. cbn [snd] in hct2.
      destruct hasCap; [| exact hct2].
      cbn [negb] in hct2 |- *.
      pose proof (N.Div0.div_le_mono (cap - 0) (fra_cap acc - 0) 4 ltac:(pose proof (hcap eq_refl); lia)). lia.
    + apply (hmk_safe (fra_top acc + 1) 0 cn hcn ltac:(lia));
        [intro hF; rewrite hF in Hcp; inversion Hcp; reflexivity
        | intro hT'; rewrite hT' in Hcp; cbn [negb] in Hcp; rewrite Hcp in hct; exact hct
        | intros _ _; lia].
  - (* sep = 2 *)
    cbn [N.eqb] in h.
    destruct (svIsGe defs aNext 1 && (negb hasInner || (svIsGe defs top 1 && (negb hasCap || (1 <=? cap))))) eqn:Hok; [| discriminate].
    cbn [negb] in h. apply andb_true_iff in Hok. destruct Hok as [Ha_b Hrest_ok].
    pose proof (svIsGe_sound origLimit T env hT defs nextSid hdefs aNext 1 aNextV ha_ev ha_wf Ha_b) as ha1.
    assert (htop1 : hasInner = true -> 1 <= fra_top acc).
    { intro hI. rewrite hI in Hrest_ok. cbn [negb orb] in Hrest_ok. apply andb_true_iff in Hrest_ok.
      exact (svIsGe_sound origLimit T env hT defs nextSid hdefs top 1 (fra_top acc) htop_ev htop_wf (proj1 Hrest_ok)). }
    assert (hcap1 : hasInner = true -> hasCap = true -> 1 <= cap).
    { intros hI hC. rewrite hI, hC in Hrest_ok. cbn [negb orb] in Hrest_ok. apply andb_true_iff in Hrest_ok.
      apply N.leb_le. exact (proj2 Hrest_ok). }
    set (topA := if hasInner then top else svAddNat top 1) in *.
    set (topAV := if fra_hasInner acc then fra_top acc else fra_top acc + 1) in *.
    assert (htopA_ok : evalSymVal env topA topAV /\ SymValWF topA /\ SymValLt nextSid topA /\ 1 <= topAV).
    { unfold topA, topAV. rewrite hhi. destruct hasInner.
      - repeat split; [exact htop_ev | exact htop_wf | exact htop_lt | exact (htop1 eq_refl)].
      - destruct (svAddNat_sound env top (fra_top acc) 1 htop_ev htop_wf) as [he hw].
        repeat split; [exact he | exact hw | exact (symValLt_svAddNat htop_lt) | lia]. }
    pose proof (hcap_le_top 1 topA topAV (proj1 htopA_ok) (proj1 (proj2 htopA_ok))) as hct.
    change ((let '(hasCapN, capN) := if negb hasInner then (false, 0) else sRollCap 1 topA in
      Some (true, hasCapN, capN, aNext, (topA, 1) :: ops)) = Some (hi', hc', cap', top', ops')) in h.
    destruct (if negb hasInner then (false, 0) else sRollCap 1 topA) as [hcn cn] eqn:Hcp.
    inversion h; subst hi' hc' cap' top' ops'; clear h.
    assert (hsf_ok : (1 <=? aNextV) && (negb (fra_hasInner acc) || ((1 <=? fra_top acc) && (negb (fra_hasCap acc) || (1 <=? fra_cap acc)))) = true).
    { rewrite hhi, hhc. rewrite andb_true_iff. split; [apply N.leb_le; lia |].
      destruct hasInner; [| reflexivity]. cbn [negb orb].
      rewrite andb_true_iff. split; [apply N.leb_le; exact (htop1 eq_refl) |].
      destruct hasCap; [| reflexivity]. cbn [negb orb].
      apply N.leb_le. pose proof (hcap1 eq_refl eq_refl). pose proof (hcap eq_refl). lia. }
    eexists. unfold stepFastRollAcc, sepOfNat. cbn [N.eqb]. rewrite hsf_ok. cbn [negb].
    split; [reflexivity |].
    cbn [fra_hasInner fra_hasCap fra_cap fra_top fra_ops OpsEval]. fold topAV.
    split; [reflexivity | split; [reflexivity | split; [| split; [| split; [lia | split; [exact ha_ev | split; [exact ha_wf | split; [exact ha_lt | split; [split; [exact (proj1 htopA_ok) | split; [exact (proj1 (proj2 htopA_ok)) | split; [exact (proj1 (proj2 (proj2 htopA_ok))) | split; [reflexivity | exact hops_ev]]]] |]]]]]]]]].
    + destruct hasInner; [rewrite hhi; cbn [negb] in Hcp; rewrite Hcp in hct; exact (eq_sym (proj1 hct)) | rewrite hhi; inversion Hcp; reflexivity].
    + intro hh'. destruct hasInner; [| inversion Hcp; subst; discriminate].
      rewrite hhi, hhc. cbn [negb] in Hcp |- *. rewrite Hcp in hct.
      destruct hct as [_ hct2]. cbn [snd] in hct2.
      destruct hasCap; [| exact hct2].
      cbn [negb] in hct2 |- *.
      pose proof (N.Div0.div_le_mono (cap - 1) (fra_cap acc - 1) 4 ltac:(pose proof (hcap eq_refl); lia)). lia.
    + apply (hmk_safe topAV 1 cn hcn (proj2 (proj2 (proj2 htopA_ok))));
        [intro hF; rewrite hF in Hcp; inversion Hcp; reflexivity
        | intro hT'; rewrite hT' in Hcp; cbn [negb] in Hcp; rewrite Hcp in hct; exact hct
        | exact hcap1].
  - (* sep = 1 *)
    cbn [N.eqb] in h.
    destruct (svIsGe defs aNext 2 && (negb hasInner || (svIsGe defs top 1 && (negb hasCap || (2 <=? cap))))) eqn:Hok; [| discriminate].
    cbn [negb] in h. apply andb_true_iff in Hok. destruct Hok as [Ha_b Hrest_ok].
    pose proof (svIsGe_sound origLimit T env hT defs nextSid hdefs aNext 2 aNextV ha_ev ha_wf Ha_b) as ha2.
    assert (htop1 : hasInner = true -> 1 <= fra_top acc).
    { intro hI. rewrite hI in Hrest_ok. cbn [negb orb] in Hrest_ok. apply andb_true_iff in Hrest_ok.
      exact (svIsGe_sound origLimit T env hT defs nextSid hdefs top 1 (fra_top acc) htop_ev htop_wf (proj1 Hrest_ok)). }
    assert (hcap2 : hasInner = true -> hasCap = true -> 2 <= cap).
    { intros hI hC. rewrite hI, hC in Hrest_ok. cbn [negb orb] in Hrest_ok. apply andb_true_iff in Hrest_ok.
      apply N.leb_le. exact (proj2 Hrest_ok). }
    set (topA := if hasInner then top else svAddNat top 2) in *.
    set (topAV := if fra_hasInner acc then fra_top acc else fra_top acc + 2) in *.
    assert (htopA_ok : evalSymVal env topA topAV /\ SymValWF topA /\ SymValLt nextSid topA /\ 1 <= topAV).
    { unfold topA, topAV. rewrite hhi. destruct hasInner.
      - repeat split; [exact htop_ev | exact htop_wf | exact htop_lt | exact (htop1 eq_refl)].
      - destruct (svAddNat_sound env top (fra_top acc) 2 htop_ev htop_wf) as [he hw].
        repeat split; [exact he | exact hw | exact (symValLt_svAddNat htop_lt) | lia]. }
    destruct (svSubNat_sound env aNext aNextV 1 ltac:(lia) ha_ev ha_wf) as [haOut_ev haOut_wf].
    pose proof (symValLt_svSubNat (k := 1) ha_lt) as haOut_lt.
    pose proof (hcap_le_top 2 topA topAV (proj1 htopA_ok) (proj1 (proj2 htopA_ok))) as hct.
    change ((let '(hasCapN, capN) := if negb hasInner then (false, 0) else sRollCap 2 topA in
      Some (true, hasCapN, capN, svSubNat aNext 1, (topA, 2) :: ops)) = Some (hi', hc', cap', top', ops')) in h.
    destruct (if negb hasInner then (false, 0) else sRollCap 2 topA) as [hcn cn] eqn:Hcp.
    inversion h; subst hi' hc' cap' top' ops'; clear h.
    assert (hsf_ok : (2 <=? aNextV) && (negb (fra_hasInner acc) || ((1 <=? fra_top acc) && (negb (fra_hasCap acc) || (2 <=? fra_cap acc)))) = true).
    { rewrite hhi, hhc. rewrite andb_true_iff. split; [apply N.leb_le; lia |].
      destruct hasInner; [| reflexivity]. cbn [negb orb].
      rewrite andb_true_iff. split; [apply N.leb_le; exact (htop1 eq_refl) |].
      destruct hasCap; [| reflexivity]. cbn [negb orb].
      apply N.leb_le. pose proof (hcap2 eq_refl eq_refl). pose proof (hcap eq_refl). lia. }
    eexists. unfold stepFastRollAcc, sepOfNat. cbn [N.eqb]. rewrite hsf_ok. cbn [negb].
    split; [reflexivity |].
    cbn [fra_hasInner fra_hasCap fra_cap fra_top fra_ops OpsEval]. fold topAV.
    split; [reflexivity | split; [reflexivity | split; [| split; [| split; [lia | split; [exact haOut_ev | split; [exact haOut_wf | split; [exact haOut_lt | split; [split; [exact (proj1 htopA_ok) | split; [exact (proj1 (proj2 htopA_ok)) | split; [exact (proj1 (proj2 (proj2 htopA_ok))) | split; [reflexivity | exact hops_ev]]]] |]]]]]]]]].
    + destruct hasInner; [rewrite hhi; cbn [negb] in Hcp; rewrite Hcp in hct; exact (eq_sym (proj1 hct)) | rewrite hhi; inversion Hcp; reflexivity].
    + intro hh'. destruct hasInner; [| inversion Hcp; subst; discriminate].
      rewrite hhi, hhc. cbn [negb] in Hcp |- *. rewrite Hcp in hct.
      destruct hct as [_ hct2]. cbn [snd] in hct2.
      destruct hasCap; [| exact hct2].
      cbn [negb] in hct2 |- *.
      pose proof (N.Div0.div_le_mono (cap - 2) (fra_cap acc - 2) 4 ltac:(pose proof (hcap eq_refl); lia)). lia.
    + apply (hmk_safe topAV 2 cn hcn (proj2 (proj2 (proj2 htopA_ok))));
        [intro hF; rewrite hF in Hcp; inversion Hcp; reflexivity
        | intro hT'; rewrite hT' in Hcp; cbn [negb] in Hcp; rewrite Hcp in hct; exact hct
        | exact hcap2].
  - (* sep = 0 *)
    cbn [N.eqb] in h.
    destruct (svIsGe defs aNext 2 && (negb hasInner || (svIsGe defs top 2 && (negb hasCap || (3 <=? cap))))) eqn:Hok; [| discriminate].
    cbn [negb] in h. apply andb_true_iff in Hok. destruct Hok as [Ha_b Hrest_ok].
    pose proof (svIsGe_sound origLimit T env hT defs nextSid hdefs aNext 2 aNextV ha_ev ha_wf Ha_b) as ha2.
    assert (htop2 : hasInner = true -> 2 <= fra_top acc).
    { intro hI. rewrite hI in Hrest_ok. cbn [negb orb] in Hrest_ok. apply andb_true_iff in Hrest_ok.
      exact (svIsGe_sound origLimit T env hT defs nextSid hdefs top 2 (fra_top acc) htop_ev htop_wf (proj1 Hrest_ok)). }
    assert (hcap3 : hasInner = true -> hasCap = true -> 3 <= cap).
    { intros hI hC. rewrite hI, hC in Hrest_ok. cbn [negb orb] in Hrest_ok. apply andb_true_iff in Hrest_ok.
      apply N.leb_le. exact (proj2 Hrest_ok). }
    set (topA := if hasInner then svSubNat top 1 else svAddNat top 2) in *.
    set (topAV := if fra_hasInner acc then fra_top acc - 1 else fra_top acc + 2) in *.
    assert (htopA_ok : evalSymVal env topA topAV /\ SymValWF topA /\ SymValLt nextSid topA /\ 1 <= topAV).
    { unfold topA, topAV. rewrite hhi. destruct hasInner.
      - pose proof (htop2 eq_refl) as ht2.
        destruct (svSubNat_sound env top (fra_top acc) 1 ltac:(lia) htop_ev htop_wf) as [he hw].
        repeat split; [exact he | exact hw | exact (symValLt_svSubNat htop_lt) | lia].
      - destruct (svAddNat_sound env top (fra_top acc) 2 htop_ev htop_wf) as [he hw].
        repeat split; [exact he | exact hw | exact (symValLt_svAddNat htop_lt) | lia]. }
    destruct (svSubNat_sound env aNext aNextV 1 ltac:(lia) ha_ev ha_wf) as [haOut_ev haOut_wf].
    pose proof (symValLt_svSubNat (k := 1) ha_lt) as haOut_lt.
    pose proof (hcap_le_top 3 topA topAV (proj1 htopA_ok) (proj1 (proj2 htopA_ok))) as hct.
    change ((let '(hasCapN, capN) := if negb hasInner then (false, 0) else sRollCap 3 topA in
      Some (true, hasCapN, capN, svSubNat aNext 1, (topA, 3) :: ops)) = Some (hi', hc', cap', top', ops')) in h.
    destruct (if negb hasInner then (false, 0) else sRollCap 3 topA) as [hcn cn] eqn:Hcp.
    inversion h; subst hi' hc' cap' top' ops'; clear h.
    assert (hsf_ok : (2 <=? aNextV) && (negb (fra_hasInner acc) || ((2 <=? fra_top acc) && (negb (fra_hasCap acc) || (3 <=? fra_cap acc)))) = true).
    { rewrite hhi, hhc. rewrite andb_true_iff. split; [apply N.leb_le; lia |].
      destruct hasInner; [| reflexivity]. cbn [negb orb].
      rewrite andb_true_iff. split; [apply N.leb_le; exact (htop2 eq_refl) |].
      destruct hasCap; [| reflexivity]. cbn [negb orb].
      apply N.leb_le. pose proof (hcap3 eq_refl eq_refl). pose proof (hcap eq_refl). lia. }
    eexists. unfold stepFastRollAcc, sepOfNat. cbn [N.eqb]. rewrite hsf_ok. cbn [negb].
    split; [reflexivity |].
    cbn [fra_hasInner fra_hasCap fra_cap fra_top fra_ops OpsEval]. fold topAV.
    split; [reflexivity | split; [reflexivity | split; [| split; [| split; [lia | split; [exact haOut_ev | split; [exact haOut_wf | split; [exact haOut_lt | split; [split; [exact (proj1 htopA_ok) | split; [exact (proj1 (proj2 htopA_ok)) | split; [exact (proj1 (proj2 (proj2 htopA_ok))) | split; [reflexivity | exact hops_ev]]]] |]]]]]]]]].
    + destruct hasInner; [rewrite hhi; cbn [negb] in Hcp; rewrite Hcp in hct; exact (eq_sym (proj1 hct)) | rewrite hhi; inversion Hcp; reflexivity].
    + intro hh'. destruct hasInner; [| inversion Hcp; subst; discriminate].
      rewrite hhi, hhc. cbn [negb] in Hcp |- *. rewrite Hcp in hct.
      destruct hct as [_ hct2]. cbn [snd] in hct2.
      destruct hasCap; [| exact hct2].
      cbn [negb] in hct2 |- *.
      pose proof (N.Div0.div_le_mono (cap - 3) (fra_cap acc - 3) 4 ltac:(pose proof (hcap eq_refl); lia)). lia.
    + apply (hmk_safe topAV 3 cn hcn (proj2 (proj2 (proj2 htopA_ok))));
        [intro hF; rewrite hF in Hcp; inversion Hcp; reflexivity
        | intro hT'; rewrite hT' in Hcp; cbn [negb] in Hcp; rewrite Hcp in hct; exact hct
        | exact hcap3].
Qed.

Lemma runFastRollSteps_append : forall s1 acc s2 acc1 acc2,
  runFastRollSteps acc s1 = Some acc1 ->
  runFastRollSteps acc1 s2 = Some acc2 ->
  runFastRollSteps acc (s1 ++ s2) = Some acc2.
Proof.
  intro s1. induction s1 as [| [sep a] r1 IH]; intros acc s2 acc1 acc2 h1 h2.
  - cbn [runFastRollSteps] in h1. inversion h1; subst; exact h2.
  - cbn [runFastRollSteps app] in h1 |- *.
    destruct (stepFastRollAcc acc sep a) as [acc' |] eqn:Hst; [| discriminate].
    exact (IH acc' s2 acc1 acc2 h1 h2).
Qed.

Lemma encSepChainAux_snoc : forall s revP aCur sep aNext tail,
  encSepChainAux revP aCur (s ++ [(sep, aNext)]) tail =
  encSepChainAux revP aCur s (sepDigits sep ++ rep20 aNext tail).
Proof.
  intro s. induction s as [| [sp an] rest IH]; intros revP aCur sep aNext tail; [reflexivity |].
  cbn [app encSepChainAux]. exact (IH ((aCur, sp) :: revP) an sep aNext tail).
Qed.

Lemma sTryRollLeaf_sound (origLimit : N) (T env : N -> N) (hT : TierOk T)
    (defs : DefTable) (nextSid : N) (hdefs : DefsOk origLimit T env defs nextSid)
    (a0 : N) (steps : list (Sep4 * N)) (ts : list VTok) (e3 : bool)
    (acc : FastRollAcc) (hasInner hasCap : bool) (cap : N) (top : SymVal) (ops : list (SymVal * N))
    (cur : list SVTok) (curV : list VTok)
    (hexp : expandV ts e3 = encSepChain a0 steps (expandV curV e3))
    (hsteps : runFastRollSteps (initFastRollAcc a0) steps = Some acc)
    (hhi : fra_hasInner acc = hasInner) (htop1 : hasInner = true -> 1 <= fra_top acc)
    (htop_ev : evalSymVal env top (fra_top acc)) (htop_wf : SymValWF top) (htop_lt : SymValLt nextSid top)
    (hops_ev : OpsEval env nextSid ops (fra_ops acc)) (hsafe : OpsSafe (fra_ops acc) hasInner hasCap cap)
    (hcur_e : EvalToks env cur curV) (hcur_w : SVToksWF cur) (hcur_l : SVToksLt nextSid cur)
    (sv' : list SVTok) (e3' cfX : bool)
    (h : sTryRollLeaf defs hasInner top ops cur e3 = Some (sv', e3', cfX)) :
  exists ts',
    encodeRaw (REra false ts e3) -[ tm ]->+ encodeRaw (REra cfX ts' e3') /\
    EvalToks env sv' ts' /\ SVToksWF sv' /\ SVToksLt nextSid sv'.
Proof.
  unfold sTryRollLeaf in h.
  destruct hasInner; [| discriminate]. cbn [negb] in h.
  destruct (sStepTailV defs false cur e3) as [[[v2 e3r] cfr] |] eqn:Hst; [| discriminate].
  inversion h; subst sv' e3' cfX; clear h.
  destruct (sStepTailV_sound origLimit T env hT defs nextSid hdefs cur curV false e3 v2 e3r cfr hcur_e hcur_w hcur_l Hst)
    as [Y [htail_ok [hv2_e [hv2_w hv2_l]]]].
  assert (hleaf : tryRollFastLeaf acc curV e3 = Some (REra cfr (rebuildFastRoll (fra_ops acc) 0 (VZ0 :: optPushP20 (fra_top acc) Y)) e3r)).
  { unfold tryRollFastLeaf, stepTailV. rewrite hhi, htail_ok. reflexivity. }
  pose proof (fastRollChain_target_sound a0 steps curV ts e3 acc _ hexp hsteps hleaf) as hreach.
  destruct (sOptPushP20_sound htop_ev htop_wf htop_lt (fun _ _ _ _ _ => htop1 eq_refl) hv2_e hv2_w hv2_l) as [he1 [hw1 hl1]].
  destruct (rebuildSRoll_sound ops (fra_ops acc) 0 (SVZ0 :: sOptPushP20 top v2) (VZ0 :: optPushP20 (fra_top acc) Y)
    hops_ev (opsSafe_chain0 hsafe) (conj I he1) (conj I hw1) (conj I hl1)) as [he2 [hw2 hl2]].
  exists (rebuildFastRoll (fra_ops acc) 0 (VZ0 :: optPushP20 (fra_top acc) Y)).
  repeat split; assumption.
Qed.

Lemma sTryRollRec_sound (origLimit : N) (T env : N -> N) (hT : TierOk T)
    (defs : DefTable) (nextSid : N) (hdefs : DefsOk origLimit T env defs nextSid)
    (a0 : N) (ts : list VTok) (e3 : bool) (fuel : nat) :
  forall (steps : list (Sep4 * N)) (acc : FastRollAcc)
    (hasInner hasCap : bool) (cap : N) (top : SymVal) (ops : list (SymVal * N))
    (cur : list SVTok) (curV : list VTok) (sv' : list SVTok) (e3' cfX : bool),
    expandV ts e3 = encSepChain a0 steps (expandV curV e3) ->
    runFastRollSteps (initFastRollAcc a0) steps = Some acc ->
    fra_hasInner acc = hasInner -> fra_hasCap acc = hasCap ->
    (hasCap = true -> cap <= fra_cap acc) ->
    (hasInner = true -> 1 <= fra_top acc) ->
    evalSymVal env top (fra_top acc) -> SymValWF top -> SymValLt nextSid top ->
    OpsEval env nextSid ops (fra_ops acc) -> OpsSafe (fra_ops acc) hasInner hasCap cap ->
    EvalToks env cur curV -> SVToksWF cur -> SVToksLt nextSid cur ->
    sTryRollRec defs e3 fuel hasInner hasCap cap top ops cur = Some (sv', e3', cfX) ->
    exists ts',
      encodeRaw (REra false ts e3) -[ tm ]->+ encodeRaw (REra cfX ts' e3') /\
      EvalToks env sv' ts' /\ SVToksWF sv' /\ SVToksLt nextSid sv'.
Proof.
  induction fuel as [| fuel IH]; intros steps acc hasInner hasCap cap top ops cur curV sv' e3' cfX
    hexp hsteps hhi hhc hcap htop1 htop_e htop_w htop_l hops_e hsafe hcur_e hcur_w hcur_l h.
  - exact (sTryRollLeaf_sound origLimit T env hT defs nextSid hdefs a0 steps ts e3 acc hasInner hasCap cap top ops cur curV
      hexp hsteps hhi htop1 htop_e htop_w htop_l hops_e hsafe hcur_e hcur_w hcur_l sv' e3' cfX h).
  - assert (hleaf_do : sTryRollLeaf defs hasInner top ops cur e3 = Some (sv', e3', cfX) ->
      exists ts', encodeRaw (REra false ts e3) -[ tm ]->+ encodeRaw (REra cfX ts' e3') /\
        EvalToks env sv' ts' /\ SVToksWF sv' /\ SVToksLt nextSid sv').
    { exact (sTryRollLeaf_sound origLimit T env hT defs nextSid hdefs a0 steps ts e3 acc hasInner hasCap cap top ops cur curV
        hexp hsteps hhi htop1 htop_e htop_w htop_l hops_e hsafe hcur_e hcur_w hcur_l sv' e3' cfX). }
    assert (hstep_do : forall sep aNext ntail aNextV ntailV,
        sep <= 3 ->
        evalSymVal env aNext aNextV -> SymValWF aNext -> SymValLt nextSid aNext ->
        EvalToks env ntail ntailV -> SVToksWF ntail -> SVToksLt nextSid ntail ->
        expandV curV e3 = sepDigits (sepOfNat sep) ++ rep20 aNextV (expandV ntailV e3) ->
        match sRollStep defs hasInner hasCap cap top ops sep aNext with
        | None => sTryRollLeaf defs hasInner top ops cur e3
        | Some (hi', hc', cap', top', ops') =>
            match sTryRollRec defs e3 fuel hi' hc' cap' top' ops' ntail with
            | Some res => Some res
            | None => sTryRollLeaf defs hasInner top ops cur e3
            end
        end = Some (sv', e3', cfX) ->
        exists ts', encodeRaw (REra false ts e3) -[ tm ]->+ encodeRaw (REra cfX ts' e3') /\
          EvalToks env sv' ts' /\ SVToksWF sv' /\ SVToksLt nextSid sv').
    { intros sep aNext ntail aNextV ntailV hsep ha_e ha_w ha_l hnt_e hnt_w hnt_l hexp_cur hstep.
      destruct (sRollStep defs hasInner hasCap cap top ops sep aNext) as [[[[[hi' hc'] cap'] top'] ops'] |] eqn:Hrs;
        [| exact (hleaf_do hstep)].
      destruct (sTryRollRec defs e3 fuel hi' hc' cap' top' ops' ntail) as [res |] eqn:Hrec;
        [| exact (hleaf_do hstep)].
      inversion hstep; subst res; clear hstep.
      destruct (sRollStep_sound origLimit T env hT defs nextSid hdefs hasInner hasCap cap top ops sep hsep aNext aNextV acc
        hhi hhc hcap htop_e htop_w htop_l hops_e hsafe ha_e ha_w ha_l hi' hc' cap' top' ops' Hrs)
        as [acc' [hsf [hhi' [_ [hhc' [hcap' [htop1' [htop_e' [htop_w' [htop_l' [hops_e' hsafe']]]]]]]]]]].
      assert (hsteps' : runFastRollSteps (initFastRollAcc a0) (steps ++ [(sepOfNat sep, aNextV)]) = Some acc').
      { apply (runFastRollSteps_append steps (initFastRollAcc a0) [(sepOfNat sep, aNextV)] acc acc' hsteps).
        cbn [runFastRollSteps]. rewrite hsf. reflexivity. }
      assert (hexp' : expandV ts e3 = encSepChain a0 (steps ++ [(sepOfNat sep, aNextV)]) (expandV ntailV e3)).
      { unfold encSepChain in hexp |- *. rewrite encSepChainAux_snoc, <- hexp_cur. exact hexp. }
      exact (IH (steps ++ [(sepOfNat sep, aNextV)]) acc' hi' hc' cap' top' ops' ntail ntailV sv' e3' cfX
        hexp' hsteps' hhi' hhc' hcap' (fun _ => htop1') htop_e' htop_w' htop_l' hops_e' hsafe' hnt_e hnt_w hnt_l Hrec). }
    cbn [sTryRollRec] in h.
    destruct cur as [| [| | ?] r1]; try exact (hleaf_do h).
    + (* SVZ0 :: r1 *)
      destruct r1 as [| [| | k] r2]; try exact (hleaf_do h).
      * (* SVZ0 :: SVD2 :: r2 *)
        destruct r2 as [| [| | k] r]; try exact (hleaf_do h).
        destruct curV as [| [| | ?] cV1]; cbn [EvalToks EvalTok] in hcur_e; try tauto; destruct hcur_e as [_ hcur_e1].
        destruct cV1 as [| [| | ?] cV2]; cbn [EvalToks EvalTok] in hcur_e1; try tauto; destruct hcur_e1 as [_ hcur_e2].
        destruct cV2 as [| [| | kv] ntailV]; cbn [EvalToks EvalTok] in hcur_e2; try tauto; destruct hcur_e2 as [hk hnt_e].
        destruct hcur_w as [_ [_ [wfk hnt_w]]]. destruct hcur_l as [_ [_ [ltk hnt_l]]].
        destruct (svAddNat_sound env k kv 1 hk wfk) as [he hw].
        exact (hstep_do 2 (svAddNat k 1) r (kv + 1) ntailV ltac:(lia) he hw (symValLt_svAddNat ltk) hnt_e hnt_w hnt_l eq_refl h).
      * (* SVZ0 :: SVP20 k :: r2 *)
        destruct curV as [| [| | ?] cV1]; cbn [EvalToks EvalTok] in hcur_e; try tauto; destruct hcur_e as [_ hcur_e1].
        destruct cV1 as [| [| | kv] ntailV]; cbn [EvalToks EvalTok] in hcur_e1; try tauto; destruct hcur_e1 as [hk hnt_e].
        destruct hcur_w as [_ [wfk hnt_w]]. destruct hcur_l as [_ [ltk hnt_l]].
        destruct (svAddNat_sound env k kv 1 hk wfk) as [he hw].
        exact (hstep_do 0 (svAddNat k 1) r2 (kv + 1) ntailV ltac:(lia) he hw (symValLt_svAddNat ltk) hnt_e hnt_w hnt_l eq_refl h).
    + (* SVD2 :: r1 *)
      destruct r1 as [| [| | k] r2]; try exact (hleaf_do h).
      * (* SVD2 :: SVD2 :: r2 *)
        destruct r2 as [| [| | k] r]; try exact (hleaf_do h).
        destruct curV as [| [| | ?] cV1]; cbn [EvalToks EvalTok] in hcur_e; try tauto; destruct hcur_e as [_ hcur_e1].
        destruct cV1 as [| [| | ?] cV2]; cbn [EvalToks EvalTok] in hcur_e1; try tauto; destruct hcur_e1 as [_ hcur_e2].
        destruct cV2 as [| [| | kv] ntailV]; cbn [EvalToks EvalTok] in hcur_e2; try tauto; destruct hcur_e2 as [hk hnt_e].
        destruct hcur_w as [_ [_ [wfk hnt_w]]]. destruct hcur_l as [_ [_ [ltk hnt_l]]].
        destruct (svAddNat_sound env k kv 1 hk wfk) as [he hw].
        exact (hstep_do 3 (svAddNat k 1) r (kv + 1) ntailV ltac:(lia) he hw (symValLt_svAddNat ltk) hnt_e hnt_w hnt_l eq_refl h).
      * (* SVD2 :: SVP20 k :: r2 *)
        destruct curV as [| [| | ?] cV1]; cbn [EvalToks EvalTok] in hcur_e; try tauto; destruct hcur_e as [_ hcur_e1].
        destruct cV1 as [| [| | kv] ntailV]; cbn [EvalToks EvalTok] in hcur_e1; try tauto; destruct hcur_e1 as [hk hnt_e].
        destruct hcur_w as [_ [wfk hnt_w]]. destruct hcur_l as [_ [ltk hnt_l]].
        destruct (svAddNat_sound env k kv 1 hk wfk) as [he hw].
        exact (hstep_do 1 (svAddNat k 1) r2 (kv + 1) ntailV ltac:(lia) he hw (symValLt_svAddNat ltk) hnt_e hnt_w hnt_l eq_refl h).
Qed.

Lemma sTryRollFast_sound (origLimit : N) (T env : N -> N) (hT : TierOk T)
    (defs : DefTable) (nextSid : N) (hdefs : DefsOk origLimit T env defs nextSid)
    (sv sv' : list SVTok) (ts : list VTok) (e3 e3' h4' : bool)
    (ht : EvalToks env sv ts) (wft : SVToksWF sv) (ltt : SVToksLt nextSid sv)
    (h : sTryRollFast defs sv e3 = Some (sv', e3', h4')) :
  exists ts',
    encodeRaw (REra false ts e3) -[ tm ]->+ encodeRaw (REra h4' ts' e3') /\
    EvalToks env sv' ts' /\ SVToksWF sv' /\ SVToksLt nextSid sv'.
Proof.
  destruct sv as [| [| | k] tl]; destruct ts as [| [| | kv] tr];
    cbn [EvalToks EvalTok] in ht; try tauto; cbn [sTryRollFast] in h.
  - exact (sTryRollRec_sound origLimit T env hT defs nextSid hdefs 0 [] e3 200%nat [] (initFastRollAcc 0)
      false false 0 (SVConc 0) [] [] [] sv' e3' h4' eq_refl eq_refl eq_refl eq_refl
      (fun hd : false = true => ltac:(discriminate hd)) (fun hd : false = true => ltac:(discriminate hd)) eq_refl I I I
      (conj (fun _ => conj eq_refl eq_refl) (fun hd : false = true => ltac:(discriminate hd))) ht wft ltt h).
  - exact (sTryRollRec_sound origLimit T env hT defs nextSid hdefs 0 (VZ0 :: tr) e3 200%nat [] (initFastRollAcc 0)
      false false 0 (SVConc 0) [] (SVZ0 :: tl) (VZ0 :: tr) sv' e3' h4' eq_refl eq_refl eq_refl eq_refl
      (fun hd : false = true => ltac:(discriminate hd)) (fun hd : false = true => ltac:(discriminate hd)) eq_refl I I I
      (conj (fun _ => conj eq_refl eq_refl) (fun hd : false = true => ltac:(discriminate hd))) ht wft ltt h).
  - exact (sTryRollRec_sound origLimit T env hT defs nextSid hdefs 0 (VD2 :: tr) e3 200%nat [] (initFastRollAcc 0)
      false false 0 (SVConc 0) [] (SVD2 :: tl) (VD2 :: tr) sv' e3' h4' eq_refl eq_refl eq_refl eq_refl
      (fun hd : false = true => ltac:(discriminate hd)) (fun hd : false = true => ltac:(discriminate hd)) eq_refl I I I
      (conj (fun _ => conj eq_refl eq_refl) (fun hd : false = true => ltac:(discriminate hd))) ht wft ltt h).
  - destruct ht as [hk ht2]. destruct wft as [wfk wf2]. destruct ltt as [ltk lt2].
    destruct (svAddNat_sound env k kv 1 hk wfk) as [hke hkw].
    exact (sTryRollRec_sound origLimit T env hT defs nextSid hdefs (kv + 1) (VP20 kv :: tr) e3 200%nat [] (initFastRollAcc (kv + 1))
      false false 0 (svAddNat k 1) [] tl tr sv' e3' h4' eq_refl eq_refl eq_refl eq_refl
      (fun hd : false = true => ltac:(discriminate hd)) (fun hd : false = true => ltac:(discriminate hd)) hke hkw (symValLt_svAddNat ltk) I
      (conj (fun _ => conj eq_refl eq_refl) (fun hd : false = true => ltac:(discriminate hd))) ht2 wf2 lt2 h).
Qed.

(* -------------------------------------------------------------------------- *)
(* 2C.4. `sTryX3_sound`, `EvalStateWF`, `stepTowerSym`, & `runTowerSymPos`    *)
(* -------------------------------------------------------------------------- *)

Lemma rebuildX3TailAux_head_z0 : forall revB tail,
  revB <> [] -> exists rest, rebuildX3TailAux revB tail = VZ0 :: rest.
Proof.
  intro revB. induction revB as [| a rest IH]; intros tail hne; [contradiction |].
  destruct rest as [| b rest'].
  - eexists; reflexivity.
  - destruct rest' as [| c rest''].
    + eexists; reflexivity.
    + exact (IH (VZ0 :: optPushP20 a tail) ltac:(discriminate)).
Qed.

Lemma parseX3TailAux_sound (n : N) (env : N -> N) (fuel : nat) :
  forall (rem : list SVTok) (remV : list VTok) (acc : list SymVal) (accV : list N) (revFront : list SymVal),
    EvalToks env rem remV -> SVToksWF rem -> SVToksLt n rem ->
    Forall2 (evalSymVal env) acc accV ->
    (forall a, In a acc -> SymValWF a /\ SymValLt n a) ->
    parseX3TailAux fuel rem acc = Some revFront ->
    NotHeadP20 remV /\
    exists revFrontV,
      Forall2 (evalSymVal env) revFront revFrontV /\
      (forall a, In a revFront -> SymValWF a /\ SymValLt n a) /\
      forall bPrevV bLastV,
        rebuildX3TailAux (revFrontV ++ [bPrevV; bLastV]) [VZ0] =
        rebuildX3TailAux (accV ++ [bPrevV; bLastV]) remV.
Proof.
  induction fuel as [| fuel IH]; intros rem remV acc accV revFront ht wft ltt hacc hawf h; [discriminate |].
  destruct rem as [| [| | ?] r1]; try discriminate.
  destruct r1 as [| [| | k] rest]; try discriminate.
  - destruct remV as [| [| | ?] rV1]; cbn [EvalToks EvalTok] in ht; try tauto; destruct ht as [_ ht1].
    destruct rV1 as [| ? ?]; cbn [EvalToks EvalTok] in ht1; try tauto.
    cbn [parseX3TailAux] in h. inversion h; subst; clear h.
    split; [exact I |]. exists accV. split; [exact hacc | split; [exact hawf | intros; reflexivity]].
  - destruct remV as [| [| | ?] rV1]; cbn [EvalToks EvalTok] in ht; try tauto; destruct ht as [_ ht1].
    destruct rV1 as [| [| | kv] restV]; cbn [EvalToks EvalTok] in ht1; try tauto; destruct ht1 as [hk ht2].
    cbn [parseX3TailAux] in h.
    destruct wft as [_ [wfk wf2]]. destruct ltt as [_ [ltk lt2]].
    destruct (svAddNat_sound env k kv 1 hk wfk) as [hk1_ev hk1_wf].
    assert (hawf' : forall a, In a (svAddNat k 1 :: acc) -> SymValWF a /\ SymValLt n a).
    { intros a [<- | hm]; [split; [exact hk1_wf | exact (symValLt_svAddNat ltk)] | exact (hawf a hm)]. }
    destruct (IH rest restV (svAddNat k 1 :: acc) ((kv + 1) :: accV) revFront
      ht2 wf2 lt2 (Forall2_cons _ _ hk1_ev hacc) hawf' h) as [hnp [revFrontV [hrf_fa [hrf_wf hreb]]]].
    split; [exact I |]. exists revFrontV. split; [exact hrf_fa | split; [exact hrf_wf |]].
    intros bPrevV bLastV. rewrite (hreb bPrevV bLastV).
    change (((kv + 1) :: accV) ++ [bPrevV; bLastV]) with ((kv + 1) :: (accV ++ [bPrevV; bLastV])).
    destruct accV as [| x [| y ys]]; cbn [app rebuildX3TailAux];
      rewrite (optPushP20_succ_of_notHeadP20 kv restV hnp); reflexivity.
Qed.

Lemma rebuildX3Aux_sound {n : N} {env : N -> N} :
  forall (revB : list SymVal) (revBV : list N) (m i : N) (nv : list SVTok) (nvV : list VTok),
    i + listLenN revB = m ->
    Forall2 (evalSymVal env) revB revBV ->
    (forall a, In a revB -> SymValWF a /\ SymValLt n a) ->
    (forall a, In a revB -> forall d c t l, a = SVSym d c t l -> 1 <= l) ->
    EvalToks env nv nvV -> SVToksWF nv -> SVToksLt n nv ->
    EvalToks env (rebuildX3Aux m i nv revB) (rebuildX3TailAux revBV nvV) /\
    SVToksWF (rebuildX3Aux m i nv revB) /\ SVToksLt n (rebuildX3Aux m i nv revB).
Proof.
  induction revB as [| a rest IH]; intros revBV m i nv nvV hm hfa hwf hge ht hw hl.
  - inversion hfa; subst. repeat split; assumption.
  - inversion hfa as [| ? aV ? rV ha hr]; subst revBV.
    destruct (hwf a (or_introl eq_refl)) as [wfa lta].
    assert (hsymA : forall d c t lb, a = SVSym d c t lb -> 1 <= aV).
    { intros d c t lb ->. pose proof (hge _ (or_introl eq_refl) d c t lb eq_refl) as h1.
      destruct ha as [_ [h2 _]]. lia. }
    destruct rest as [| b rest'].
    + inversion hr; subst rV. unfold listLenN in hm. cbn [List.length] in hm.
      destruct (sOptPushP20_sound ha wfa lta hsymA ht hw hl) as [he1 [hw1 hl1]].
      cbn [rebuildX3Aux rebuildX3TailAux].
      replace (i + 2 =? m) with false by (symmetry; apply N.eqb_neq; lia).
      replace (i + 1 =? m) with true by (symmetry; apply N.eqb_eq; lia).
      cbn [EvalToks EvalTok SVToksWF SVTokWF SVToksLt SVTokLt].
      repeat split; first [exact I | assumption].
    + inversion hr as [| ? bV ? rV' hb hr']; subst rV.
      destruct rest' as [| c rest''].
      * inversion hr'; subst rV'. unfold listLenN in hm. cbn [List.length] in hm.
        destruct (hwf b (or_intror (or_introl eq_refl))) as [wfb ltb].
        assert (hsymB : forall d c t lb, b = SVSym d c t lb -> 1 <= bV).
        { intros d c t lb ->. pose proof (hge _ (or_intror (or_introl eq_refl)) d c t lb eq_refl) as h1.
          destruct hb as [_ [h2 _]]. lia. }
        destruct (sOptPushP20_sound ha wfa lta hsymA ht hw hl) as [he1 [hw1 hl1]].
        destruct (sOptPushP20_sound hb wfb ltb hsymB
          (sv := SVD2 :: sOptPushP20 a nv) (ts := VD2 :: optPushP20 aV nvV)
          (conj I he1) (conj I hw1) (conj I hl1)) as [he2 [hw2 hl2]].
        cbn [rebuildX3Aux rebuildX3TailAux].
        replace (i + 2 =? m) with true by (symmetry; apply N.eqb_eq; lia).
        replace (i + 1 + 2 =? m) with false by (symmetry; apply N.eqb_neq; lia).
        replace (i + 1 + 1 =? m) with true by (symmetry; apply N.eqb_eq; lia).
        cbn [EvalToks EvalTok SVToksWF SVTokWF SVToksLt SVTokLt].
        repeat split; first [exact I | assumption].
      * inversion hr' as [| ? cV ? rV'' hc hr'']; subst rV'. unfold listLenN in hm. cbn [List.length] in hm.
        destruct (sOptPushP20_sound ha wfa lta hsymA ht hw hl) as [he1 [hw1 hl1]].
        change (rebuildX3Aux m i nv (a :: b :: c :: rest'')) with
          (rebuildX3Aux m (i + 1)
            (if i + 2 =? m then SVD2 :: sOptPushP20 a nv
             else if i + 1 =? m then SVZ0 :: SVD2 :: sOptPushP20 a nv
             else SVZ0 :: sOptPushP20 a nv)
            (b :: c :: rest'')).
        change (rebuildX3TailAux (aV :: bV :: cV :: rV'') nvV) with
          (rebuildX3TailAux (bV :: cV :: rV'') (VZ0 :: optPushP20 aV nvV)).
        replace (i + 2 =? m) with false by (symmetry; apply N.eqb_neq; lia).
        replace (i + 1 =? m) with false by (symmetry; apply N.eqb_neq; lia).
        exact (IH (bV :: cV :: rV'') m (i + 1) (SVZ0 :: sOptPushP20 a nv) (VZ0 :: optPushP20 aV nvV)
          ltac:(unfold listLenN; cbn [List.length]; lia) hr
          (fun x hx => hwf x (or_intror hx)) (fun x hx => hge x (or_intror hx))
          (conj I he1) (conj I hw1) (conj I hl1)).
Qed.

Lemma rebuildX3_sound {n : N} {env : N -> N} {xOut : SymVal} {xOutV : N}
    {revB : list SymVal} {revBV : list N}
    (hx_ev : evalSymVal env xOut xOutV) (hx_wf : SymValWF xOut) (hx_lt : SymValLt n xOut) (hx1 : 1 <= xOutV)
    (hfa : Forall2 (evalSymVal env) revB revBV)
    (hwf : forall a, In a revB -> SymValWF a /\ SymValLt n a)
    (hge : forall a, In a revB -> forall d c t l, a = SVSym d c t l -> 1 <= l)
    (hne : revBV <> []) :
  EvalToks env (rebuildX3 xOut revB) (rebuildX3State xOutV revBV) /\
  SVToksWF (rebuildX3 xOut revB) /\ SVToksLt n (rebuildX3 xOut revB).
Proof.
  unfold rebuildX3, rebuildX3State.
  destruct (rebuildX3Aux_sound revB revBV (listLenN revB) 0 [SVZ0] [VZ0]
    ltac:(lia) hfa hwf hge (conj I I) (conj I I) (conj I I)) as [hnv_e [hnv_w hnv_l]].
  destruct (rebuildX3TailAux_head_z0 revBV [VZ0] hne) as [restZ hz].
  destruct (sPushP20_sound (k := SVConc 0) (kv := 0) eq_refl I I hnv_e hnv_w hnv_l) as [hp1_e [hp1_w hp1_l]].
  assert (hpush1 : pushP20 0 (rebuildX3TailAux revBV [VZ0]) = VP20 0 :: rebuildX3TailAux revBV [VZ0])
    by (rewrite hz; reflexivity).
  rewrite hpush1 in hp1_e.
  destruct (sPushP20_sound (k := SVConc 0) (kv := 0)
    (sv := SVD2 :: sPushP20 (SVConc 0) (rebuildX3Aux (listLenN revB) 0 [SVZ0] revB))
    (ts := VD2 :: VP20 0 :: rebuildX3TailAux revBV [VZ0])
    eq_refl I I (conj I hp1_e) (conj I hp1_w) (conj I hp1_l)) as [hp2_e [hp2_w hp2_l]].
  exact (sOptPushP20_sound hx_ev hx_wf hx_lt (fun _ _ _ _ _ => hx1)
    (sv := SVD2 :: sPushP20 (SVConc 0) (SVD2 :: sPushP20 (SVConc 0) (rebuildX3Aux (listLenN revB) 0 [SVZ0] revB)))
    (ts := VD2 :: pushP20 0 (VD2 :: VP20 0 :: rebuildX3TailAux revBV [VZ0]))
    (conj I hp2_e) (conj I hp2_w) (conj I hp2_l)).
Qed.

Lemma scanBX3_sound (origLimit : N) (T env : N -> N) (hT : TierOk T)
    (defs : DefTable) (nextSid : N) (hdefs : DefsOk origLimit T env defs nextSid) :
  forall (revB : list SymVal) (p : N) (revBV : list N) (cqs : list N),
    Forall2 (evalSymVal env) revB revBV ->
    (forall a, In a revB -> SymValWF a) ->
    scanBX3 defs p revB = Some cqs ->
    (forall i : nat, (i < List.length revBV)%nat -> 3 <= nth i revBV 0) /\
    (forall (i : nat) (n : N), (i < List.length revB)%nat -> nth i revB (SVConc 0) = SVConc n ->
      In ((n - 3) / (15 * (p * 4 ^ N.of_nat i))) cqs).
Proof.
  induction revB as [| b rest IH]; intros p revBV cqs hfa hwf h.
  - inversion hfa; subst. cbn [scanBX3] in h. inversion h; subst.
    split; intros i; simpl; lia.
  - inversion hfa as [| ? bV ? restV hb hrest]; subst.
    cbn [scanBX3] in h.
    destruct (svIsGe defs b 3) eqn:Hge; [| discriminate]. cbn [negb] in h.
    pose proof (svIsGe_sound origLimit T env hT defs nextSid hdefs b 3 bV hb (hwf b (or_introl eq_refl)) Hge) as hb3.
    destruct (scanBX3 defs (4 * p) rest) as [cqs' |] eqn:Hrec; [| discriminate].
    destruct (IH (4 * p) restV cqs' hrest (fun x hx => hwf x (or_intror hx)) Hrec) as [ih3 ihc].
    destruct b as [m | den c ts lb]; inversion h; subst cqs; clear h; split.
    + intros [| i'] hi; [exact hb3 | exact (ih3 i' ltac:(simpl in hi; lia))].
    + intros [| i'] n hi hn.
      * cbn [nth N.of_nat] in hn |- *. inversion hn; subst m.
        rewrite N.pow_0_r, N.mul_1_r. left; reflexivity.
      * simpl in hi, hn. pose proof (ihc i' n ltac:(lia) hn) as hmem.
        rewrite pow4_succ_nat. replace (p * (4 * 4 ^ N.of_nat i')) with (4 * p * 4 ^ N.of_nat i') by lia.
        right; exact hmem.
    + intros [| i'] hi; [exact hb3 | exact (ih3 i' ltac:(simpl in hi; lia))].
    + intros [| i'] n hi hn; [discriminate |].
      simpl in hi, hn. pose proof (ihc i' n ltac:(lia) hn) as hmem.
      rewrite pow4_succ_nat. replace (p * (4 * 4 ^ N.of_nat i')) with (4 * p * 4 ^ N.of_nat i') by lia.
      exact hmem.
Qed.

Lemma checkDomConcX3_mem (defs : DefTable) (qhh qeh : N) :
  forall (revB : list SymVal) (p : N) (i : nat) (den : N) (c : Z) (ts : list (N * Z)) (lb : N),
    (i < List.length revB)%nat ->
    checkDomConcX3 defs qhh qeh p revB = true ->
    nth i revB (SVConc 0) = SVSym den c ts lb ->
    exists iv, svIvBounds defs (SVSym den c ts lb) = Some iv /\
      towerLeStrictRatio (iv_hl iv) (iv_el iv) qhh qeh (log3Ceil (15 * (p * 4 ^ N.of_nat i)) + 2) = true.
Proof.
  induction revB as [| b rest IH]; intros p i den c ts lb hi hchk heq; [simpl in hi; lia |].
  cbn [checkDomConcX3] in hchk. apply andb_true_iff in hchk. destruct hchk as [hok hrest].
  destruct i as [| i'].
  - cbn [nth] in heq. subst b.
    destruct (svIvBounds defs (SVSym den c ts lb)) as [[bhl bel bhh beh] |] eqn:Hiv; [| discriminate].
    exists (mkTowerIv bhl bel bhh beh). split; [reflexivity |].
    cbn [N.of_nat]. rewrite N.pow_0_r, N.mul_1_r. exact hok.
  - simpl in hi, heq.
    destruct (IH (4 * p) i' den c ts lb ltac:(lia) hrest heq) as [iv [hiv hrat]].
    exists iv. split; [exact hiv |].
    rewrite pow4_succ_nat. replace (p * (4 * 4 ^ N.of_nat i')) with (4 * p * 4 ^ N.of_nat i') by lia.
    exact hrat.
Qed.

Lemma subScaleX3_sound {n : N} {env : N -> N} {qs : SymVal} {qV : N}
    (hqs : evalSymVal env qs qV) (wfq : SymValWF qs) (ltq : SymValLt n qs) :
  forall (revB : list SymVal) (p : N) (revBV : list N),
    Forall2 (evalSymVal env) revB revBV ->
    (forall a, In a revB -> SymValWF a /\ SymValLt n a) ->
    (forall i : nat, (i < List.length revBV)%nat -> 15 * p * 4 ^ N.of_nat i * qV <= nth i revBV 0) ->
    Forall2 (evalSymVal env) (subScaleX3 qs p revB) (subX3Rev (15 * p * qV) revBV) /\
    (forall a, In a (subScaleX3 qs p revB) -> SymValWF a /\ SymValLt n a).
Proof.
  induction revB as [| b rest IH]; intros p revBV hfa hwf hguard.
  - inversion hfa; subst. split; [constructor | intros ? []].
  - inversion hfa as [| ? bV ? restV hb hrest]; subst.
    destruct (hwf b (or_introl eq_refl)) as [wfb ltb].
    pose proof (hguard 0%nat ltac:(simpl; lia)) as h0.
    cbn [nth N.of_nat] in h0. rewrite N.pow_0_r, N.mul_1_r in h0.
    destruct (svScale_sound env (15 * p) qs qV hqs wfq) as [hsc_ev hsc_wf].
    destruct (svSub_sound env b (svScale (15 * p) qs) bV (15 * p * qV) h0 hb hsc_ev wfb hsc_wf) as [hsub_ev hsub_wf].
    destruct (IH (4 * p) restV hrest (fun x hx => hwf x (or_intror hx))) as [ih_fa ih_wf].
    { intros i hi. pose proof (hguard (S i) ltac:(simpl in hi |- *; lia)) as h1.
      simpl nth in h1. rewrite pow4_succ_nat in h1.
      replace (15 * (4 * p) * 4 ^ N.of_nat i * qV) with (15 * p * (4 * 4 ^ N.of_nat i) * qV) by lia. exact h1. }
    replace (15 * (4 * p) * qV) with (4 * (15 * p * qV)) in ih_fa by lia.
    cbn [subScaleX3 subX3Rev]. split; [constructor; assumption |].
    intros x [<- | hm]; [split; [exact hsub_wf | exact (symValLt_svSub ltb (symValLt_svScale ltq))] | exact (ih_wf x hm)].
Qed.

Lemma scoreX3_mem (defs : DefTable) :
  forall (revB : list SymVal) (i p : N) (scored : list (N * N * SymVal * TowerIv * SymVal)),
    scoreX3 defs i p revB = Some scored ->
    (forall idx d e iv b, In (idx, d, e, iv, b) scored ->
      exists j : nat, (j < List.length revB)%nat /\ idx = i + N.of_nat j /\ d = 15 * (p * 4 ^ N.of_nat j) /\
        e = svSubNat (nth j revB (SVConc 0)) 3 /\ b = nth j revB (SVConc 0) /\ svIvBounds defs (nth j revB (SVConc 0)) = Some iv) /\
    (forall j : nat, (j < List.length revB)%nat ->
      exists iv, In (i + N.of_nat j, 15 * (p * 4 ^ N.of_nat j), svSubNat (nth j revB (SVConc 0)) 3, iv, nth j revB (SVConc 0)) scored /\
        svIvBounds defs (nth j revB (SVConc 0)) = Some iv).
Proof.
  induction revB as [| b rest IH]; intros i p scored h.
  - cbn [scoreX3] in h. inversion h; subst. split; [intros ? ? ? ? ? [] | intros j hj; simpl in hj; lia].
  - cbn [scoreX3] in h.
    destruct (svIvBounds defs b) as [iv0 |] eqn:Hiv; [| discriminate].
    destruct (scoreX3 defs (i + 1) (4 * p) rest) as [sr |] eqn:Hrec; [| discriminate].
    inversion h; subst scored; clear h.
    destruct (IH (i + 1) (4 * p) sr Hrec) as [ih1 ih2].
    split.
    + intros idx d e iv b0 [heq | hmr].
      * inversion heq; subst; clear heq. exists 0%nat.
        cbn [List.length nth N.of_nat]. rewrite N.pow_0_r, N.mul_1_r, N.add_0_r.
        repeat split; try lia; assumption.
      * destruct (ih1 idx d e iv b0 hmr) as [j [hj [hidx [hd [he [hb hiv']]]]]].
        exists (S j). simpl List.length in hj |- *. simpl nth. rewrite pow4_succ_nat.
        repeat split; first [lia | (rewrite hd; ring) | assumption].
    + intros [| j'] hj.
      * cbn [nth N.of_nat]. rewrite N.pow_0_r, N.mul_1_r, N.add_0_r.
        exists iv0. split; [left; reflexivity | exact Hiv].
      * simpl in hj. destruct (ih2 j' ltac:(lia)) as [iv [hms hiv']].
        exists iv. simpl nth. rewrite pow4_succ_nat.
        replace (i + N.of_nat (S j')) with (i + 1 + N.of_nat j') by lia.
        replace (15 * (p * (4 * 4 ^ N.of_nat j'))) with (15 * (4 * p * 4 ^ N.of_nat j')) by ring.
        split; [right; exact hms | exact hiv'].
Qed.

Lemma findMinX3_mem : forall rest cur, In (findMinX3 cur rest) (cur :: rest).
Proof.
  induction rest as [| [[[[i d] e] iv] b] tl IH]; intro cur; [left; reflexivity |].
  cbn [findMinX3]. destruct cur as [[[[ci cd] ce] biv] cb].
  destruct ((iv_hl iv <? iv_hl biv) || ((iv_hl iv =? iv_hl biv) && (iv_el iv <? iv_el biv))).
  - right. exact (IH (i, d, e, iv, b)).
  - destruct (IH (ci, cd, ce, biv, cb)) as [heq | hmr]; [left; exact heq | right; right; exact hmr].
Qed.

Lemma termsEqB_eq0 : forall t1 t2 : list (N * Z), termsEqB t1 t2 = true -> t1 = t2.
Proof.
  induction t1 as [| [s1 k1] r1 IH]; intros [| [s2 k2] r2] h; try discriminate; [reflexivity |].
  cbn [termsEqB] in h. rewrite !andb_true_iff in h. destruct h as [[Hs Hk] Hr].
  apply N.eqb_eq in Hs. unfold intEqB in Hk. apply Z.eqb_eq in Hk.
  subst. f_equal. exact (IH r2 Hr).
Qed.

Lemma symValEqNoLb_eval_eq (env : N -> N) (v1 v2 : SymVal) (n1 n2 : N)
    (heq : symValEqNoLb v1 v2 = true) (h1 : evalSymVal env v1 n1) (h2 : evalSymVal env v2 n2) :
  n1 = n2.
Proof.
  destruct v1 as [a | d1 c1 t1 lb1]; destruct v2 as [b | d2 c2 t2 lb2]; try discriminate.
  - cbn [symValEqNoLb] in heq. apply N.eqb_eq in heq. cbn [evalSymVal] in h1, h2. lia.
  - cbn [symValEqNoLb] in heq. rewrite !andb_true_iff in heq. destruct heq as [[Hd Hc] Ht].
    apply N.eqb_eq in Hd. unfold intEqB in Hc. apply Z.eqb_eq in Hc.
    apply termsEqB_eq0 in Ht. subst d2 c2 t2.
    destruct h1 as [hdpos [_ h1e]]. destruct h2 as [_ [_ h2e]]. nia.
Qed.

Lemma internDefLookup_sound (origLimit : N) (T env : N -> N) (defs : DefTable) (nextSid : N)
    (hdefs : DefsOk origLimit T env defs nextSid) (q x : SymVal) (dxh qV xV oldSid : N)
    (hq : evalSymVal env q qV) (hx : evalSymVal env x xV)
    (h : internDefLookup defs q x dxh = Some oldSid) :
  oldSid < nextSid /\ env oldSid = 3 ^ qV * (xV + dxh).
Proof.
  unfold internDefLookup in h.
  destruct (findSameDef q x dxh defs) as [s |] eqn:Hf; [| discriminate].
  destruct (lookupDef s defs) as [sd |] eqn:Hlk; [| discriminate].
  destruct ((((iv_hl (sd_iv sd) <? 11) && (sd_dxh sd =? dxh)) &&
             symValEqNoLb q (sd_q sd)) && symValEqNoLb x (sd_x sd)) eqn:Hcond; [| discriminate].
  inversion h; subst oldSid; clear h.
  rewrite !andb_true_iff in Hcond. destruct Hcond as [[[Hhl11 Hdx] Hqq] Hxx].
  apply N.ltb_lt in Hhl11. apply N.eqb_eq in Hdx.
  destruct (proj2 hdefs s sd Hlk) as [hs_lt [_ [_ hform]]].
  destruct (hform Hhl11) as [qV' [xV' [hq' [hx' [_ henv]]]]].
  pose proof (symValEqNoLb_eval_eq env q (sd_q sd) qV qV' Hqq hq hq') as hqeq.
  pose proof (symValEqNoLb_eval_eq env x (sd_x sd) xV xV' Hxx hx hx') as hxeq.
  split; [exact hs_lt | rewrite henv, hqeq, hxeq, Hdx; reflexivity].
Qed.

Lemma sTryX3_xOut_old (env : N -> N) (nextSid oldSid qV xV dxh : N)
    (hs_lt : oldSid < nextSid) (henv : env oldSid = 3 ^ qV * (xV + dxh)) (hx_pos : 1 <= xV) :
  let xOutV := 3 ^ qV * (xV + dxh) - dxh in
  1 <= xOutV /\
  evalSymVal env (SVSym 1 (intNeg (Z.of_N dxh)) [(oldSid, 1%Z)] 0) xOutV /\
  SymValWF (SVSym 1 (intNeg (Z.of_N dxh)) [(oldSid, 1%Z)] 0) /\
  SymValLt nextSid (SVSym 1 (intNeg (Z.of_N dxh)) [(oldSid, 1%Z)] 0).
Proof.
  intro xOutV.
  pose proof (pow3_pos qV) as h3p.
  assert (hge1 : dxh + 1 <= 3 ^ qV * (xV + dxh)) by nia.
  split; [unfold xOutV; lia | split; [split; [lia | split; [lia |]] | split; [cbn [SymValWF SortedKeys]; split; [intros ? [] | exact I] | intros p [<- | []]; cbn; exact hs_lt]]].
  cbn [sumTerms]. unfold intNeg, xOutV. rewrite henv. lia.
Qed.

Lemma checkStrictX3_mem (defs : DefTable) (mi mdiv : N) (mexpr : SymVal) (miv : TowerIv) :
  forall scored idx d e iv b, checkStrictX3 defs mi mdiv mexpr miv scored = true ->
    In (idx, d, e, iv, b) scored -> idx <> mi -> exprLtDiv defs mexpr mdiv miv e d iv = true.
Proof.
  induction scored as [| [[[[i0 d0] e0] iv0] b0] rest IH]; intros idx d e iv b hchk hm hne; [contradiction |].
  cbn [checkStrictX3] in hchk. apply andb_true_iff in hchk. destruct hchk as [hok hrest].
  destruct hm as [heq | hmr].
  - inversion heq; subst; clear heq.
    replace (idx =? mi) with false in hok by (symmetry; apply N.eqb_neq; exact hne). exact hok.
  - exact (IH idx d e iv b hrest hmr hne).
Qed.

Lemma findStrictX3_sound (defs : DefTable) (all : list (N * N * SymVal * TowerIv * SymVal)) :
  forall l i d e iv b, findStrictX3 defs all l = Some (i, d, e, iv, b) ->
    In (i, d, e, iv, b) l /\ checkStrictX3 defs i d e iv all = true.
Proof.
  induction l as [| [[[[i0 d0] e0] iv0] b0] rest IH]; intros i d e iv b h; [discriminate |].
  cbn [findStrictX3] in h.
  destruct (checkStrictX3 defs i0 d0 e0 iv0 all) eqn:Hc.
  - inversion h; subst; clear h. split; [left; reflexivity | exact Hc].
  - destruct (IH i d e iv b h) as [hm hok]. split; [right; exact hm | exact hok].
Qed.

Lemma sTryX3_xOut_raw (env : N -> N) (nextSid qV xV dxh : N) (hx_pos : 1 <= xV) :
  let env1 := envUpdate env nextSid (3 ^ qV * (xV + dxh)) in
  let xOutV := 3 ^ qV * (xV + dxh) - dxh in
  1 <= xOutV /\
  evalSymVal env1 (SVSym 1 (intNeg (Z.of_N dxh)) [(nextSid, 1%Z)] 0) xOutV /\
  SymValWF (SVSym 1 (intNeg (Z.of_N dxh)) [(nextSid, 1%Z)] 0) /\
  SymValLt (nextSid + 1) (SVSym 1 (intNeg (Z.of_N dxh)) [(nextSid, 1%Z)] 0).
Proof.
  intros env1 xOutV.
  pose proof (pow3_pos qV) as h3p.
  assert (hge1 : dxh + 1 <= 3 ^ qV * (xV + dxh)) by nia.
  split; [unfold xOutV; lia | split; [split; [lia | split; [lia |]] | split; [cbn [SymValWF SortedKeys]; split; [intros ? [] | exact I] | intros p [<- | []]; cbn; lia]]].
  cbn [sumTerms]. unfold env1, envUpdate, intNeg, xOutV. rewrite N.eqb_refl. lia.
Qed.

Lemma forall2_evalSymVal_lift {n : N} {env1 env2 : N -> N}
    (heq : forall s, s < n -> env1 s = env2 s) :
  forall l1 l2, Forall2 (evalSymVal env1) l1 l2 ->
    (forall a, In a l1 -> SymValLt n a) ->
    Forall2 (evalSymVal env2) l1 l2.
Proof.
  intros l1 l2 hfa. induction hfa as [| a b l1 l2 h0 hr IH]; intro hlt; [constructor |].
  constructor; [exact (evalSymVal_of_eq_lt heq (hlt a (or_introl eq_refl)) h0) | exact (IH (fun x hx => hlt x (or_intror hx)))].
Qed.

Lemma sTryX3_sound (matCap origLimit : N) (T env : N -> N) (hT : TierOk T)
    (defs defs' : DefTable) (nextSid nextSid' : N)
    (hdefs : DefsOk origLimit T env defs nextSid) (hdlt : DefsLt nextSid defs)
    (cache cache' : ModCache) (hcache : CacheOk env cache) (hclt : CacheLt nextSid cache)
    (sv sv' : list SVTok) (ts : list VTok) (e3 isDone : bool)
    (ht : EvalToks env sv ts) (wft : SVToksWF sv) (ltt : SVToksLt nextSid sv)
    (h : sTryX3 matCap origLimit defs nextSid cache sv e3 = Some (isDone, sv', defs', nextSid', cache')) :
  e3 = true /\ nextSid <= nextSid' /\
  exists env' ts',
    (forall s, s < nextSid -> env s = env' s) /\
    DefsOk origLimit T env' defs' nextSid' /\ DefsLt nextSid' defs' /\
    CacheOk env' cache' /\ CacheLt nextSid' cache' /\
    encodeRaw (REra false ts true) -[ tm ]->* encodeRaw (REra false ts' true) /\
    EvalToks env' sv' ts' /\ SVToksWF sv' /\ SVToksLt nextSid' sv'.
Proof.
  unfold sTryX3 in h.
  destruct e3; [| discriminate]. cbn [negb] in h.
  destruct sv as [| [| | xk] sv1]; try discriminate.
  destruct sv1 as [| [| | ?] sv2]; try discriminate.
  destruct sv2 as [| [| | z1] sv3]; try discriminate.
  destruct sv3 as [| [| | ?] sv4]; try discriminate.
  destruct sv4 as [| [| | z2] sv5]; try discriminate.
  destruct sv5 as [| [| | ?] sv6]; try discriminate.
  destruct sv6 as [| [| | ?] sv7]; try discriminate.
  destruct sv7 as [| [| | bLast] sv8]; try discriminate.
  destruct sv8 as [| [| | ?] sv9]; try discriminate.
  destruct sv9 as [| [| | bPrev] rem]; try discriminate.
  destruct ts as [| [| | xkV] ts1]; cbn [EvalToks EvalTok] in ht; try tauto; destruct ht as [hxk ht1].
  destruct ts1 as [| [| | ?] ts2]; cbn [EvalToks EvalTok] in ht1; try tauto; destruct ht1 as [_ ht2].
  destruct ts2 as [| [| | z1V] ts3]; cbn [EvalToks EvalTok] in ht2; try tauto; destruct ht2 as [hz1 ht3].
  destruct ts3 as [| [| | ?] ts4]; cbn [EvalToks EvalTok] in ht3; try tauto; destruct ht3 as [_ ht4].
  destruct ts4 as [| [| | z2V] ts5]; cbn [EvalToks EvalTok] in ht4; try tauto; destruct ht4 as [hz2 ht5].
  destruct ts5 as [| [| | ?] ts6]; cbn [EvalToks EvalTok] in ht5; try tauto; destruct ht5 as [_ ht6].
  destruct ts6 as [| [| | ?] ts7]; cbn [EvalToks EvalTok] in ht6; try tauto; destruct ht6 as [_ ht7].
  destruct ts7 as [| [| | bLastV] ts8]; cbn [EvalToks EvalTok] in ht7; try tauto; destruct ht7 as [hbL ht8].
  destruct ts8 as [| [| | ?] ts9]; cbn [EvalToks EvalTok] in ht8; try tauto; destruct ht8 as [_ ht9].
  destruct ts9 as [| [| | bPrevV] remV]; cbn [EvalToks EvalTok] in ht9; try tauto; destruct ht9 as [hbP hrem_e].
  destruct wft as [wfxk [_ [wfz1 [_ [wfz2 [_ [_ [wfbL [_ [wfbP hrem_w]]]]]]]]]].
  destruct ltt as [ltxk [_ [ltz1 [_ [ltz2 [_ [_ [ltbL [_ [ltbP hrem_l]]]]]]]]]].
  destruct (svIsEq z1 0 && svIsEq z2 0) eqn:Hz; [| discriminate].
  apply andb_true_iff in Hz. destruct Hz as [Hz1 Hz2]. cbn [negb] in h.
  pose proof (svIsEq_sound env z1 0 z1V Hz1 hz1) as hz1v.
  pose proof (svIsEq_sound env z2 0 z2V Hz2 hz2) as hz2v.
  subst z1V z2V.
  destruct (parseX3Tail rem []) as [revFront |] eqn:Hpt; [| discriminate].
  unfold parseX3Tail in Hpt.
  destruct (parseX3TailAux_sound nextSid env 200%nat rem remV [] [] revFront
    hrem_e hrem_w hrem_l (Forall2_nil _) (fun _ hw => match hw with end) Hpt)
    as [hnp [revFrontV [hrf_fa [hrf_wf hreb_tail]]]].
  set (revB := revFront ++ [svAddNat bPrev 1; svAddNat bLast 1]) in *.
  set (revBV := revFrontV ++ [bPrevV + 1; bLastV + 1]) in *.
  destruct (svAddNat_sound env bPrev bPrevV 1 hbP wfbP) as [hbp_e hbp_w].
  destruct (svAddNat_sound env bLast bLastV 1 hbL wfbL) as [hbl_e hbl_w].
  pose proof (forall2_append hrf_fa (Forall2_cons _ _ hbp_e (Forall2_cons _ _ hbl_e (Forall2_nil _)))) as hrevB_fa.
  fold revB revBV in hrevB_fa.
  assert (hrevB_wf : forall a, In a revB -> SymValWF a /\ SymValLt nextSid a).
  { intros a ha. apply in_app_or in ha. destruct ha as [hm1 | [<- | [<- | []]]];
      [exact (hrf_wf a hm1) | split; [exact hbp_w | exact (symValLt_svAddNat ltbP)] | split; [exact hbl_w | exact (symValLt_svAddNat ltbL)]]. }
  pose proof (forall2_length hrevB_fa) as hlen_eq.
  assert (hts_eq : VP20 xkV :: VD2 :: VP20 0 :: VD2 :: VP20 0 :: VZ0 :: VD2 :: VP20 bLastV :: VD2 :: VP20 bPrevV :: remV =
      rebuildX3State (xkV + 1) revBV).
  { unfold rebuildX3State, revBV. rewrite (hreb_tail (bPrevV + 1) (bLastV + 1)).
    cbn [app rebuildX3TailAux]. rewrite (optPushP20_succ_of_notHeadP20 bPrevV remV hnp).
    unfold optPushP20. replace (xkV + 1 =? 0) with false by (symmetry; apply N.eqb_neq; lia).
    replace (bLastV + 1 =? 0) with false by (symmetry; apply N.eqb_neq; lia).
    replace (xkV + 1 - 1) with xkV by lia. replace (bLastV + 1 - 1) with bLastV by lia. reflexivity. }
  destruct (listLenN revB <? 5) eqn:Hm5; [discriminate |]. apply N.ltb_ge in Hm5.
  assert (hm5V : (5 <= List.length revBV)%nat) by (unfold listLenN in Hm5; lia).
  set (x := svAddNat xk 1) in *. set (xV := xkV + 1) in *.
  destruct (svAddNat_sound env xk xkV 1 hxk wfxk) as [hx_e hx_w].
  pose proof (symValLt_svAddNat (k := 1) ltxk) as hx_l.
  set (m := listLenN revB) in *.
  set (p4h := 2 * 4 ^ (m - 1)) in *.
  set (p4 := 2 * p4h) in *.
  assert (hm_eq : m = N.of_nat (List.length revBV)) by (unfold m, listLenN; lia).
  assert (hp4_eq : p4 = 4 ^ N.of_nat (List.length revBV)).
  { unfold p4, p4h. rewrite hm_eq.
    replace (N.of_nat (List.length revBV)) with ((N.of_nat (List.length revBV) - 1) + 1) at 2 by lia.
    rewrite N.pow_add_r, N.pow_1_r. lia. }
  assert (hp4h_eq : p4h = x3Pow4Half (N.of_nat (List.length revBV))) by (unfold p4h, x3Pow4Half; rewrite hm_eq; reflexivity).
  destruct (svIsGe defs x (45 * p4 + 10) && svIsGe defs (headSym (SVConc 0) revB) 18) eqn:Hgx; [| discriminate].
  apply andb_true_iff in Hgx. destruct Hgx as [Hgx1 _]. cbn [negb] in h.
  pose proof (svIsGe_sound origLimit T env hT defs nextSid hdefs x (45 * p4 + 10) xV hx_e hx_w Hgx1) as hx_ge.
  rewrite hp4_eq in hx_ge.
  assert (hx_pos : 1 <= xV) by (pose proof (pow_pos_base 4 (N.of_nat (List.length revBV)) ltac:(lia)); lia).
  destruct (scanBX3 defs 1 revB) as [concQs |] eqn:Hsc; [| discriminate].
  destruct (scanBX3_sound origLimit T env hT defs nextSid hdefs revB 1 revBV concQs hrevB_fa (fun a ha => proj1 (hrevB_wf a ha)) Hsc)
    as [hge3 hconc_mem].
  assert (hdxh_eq : 24537 * p4h + 1725583 = x3Dxh (x3Pow4Half (N.of_nat (List.length revBV))))
    by (unfold x3Dxh; rewrite <- hp4h_eq; reflexivity).
  destruct concQs as [| q0 qr].
  - (* symbolic q *)
    destruct (scoreX3 defs 0 1 revB) as [[| s0 sr] |] eqn:Hscore; try discriminate.
    pose proof (findMinX3_mem sr s0) as hmin_mem.
    destruct (findMinX3 s0 sr) as [[[[mi0 mdiv0] mexpr0] miv0] mb0] eqn:Hmin.
    set (chosen :=
      if checkStrictX3 defs mi0 mdiv0 mexpr0 miv0 (s0 :: sr) then Some (mi0, mdiv0, mexpr0, miv0, mb0)
      else findStrictX3 defs (s0 :: sr) (s0 :: sr)) in *.
    destruct chosen as [[[[[mi mdiv] mexpr] miv] mb] |] eqn:Hch; [| discriminate].
    assert (hchosen : In (mi, mdiv, mexpr, miv, mb) (s0 :: sr) /\
                      checkStrictX3 defs mi mdiv mexpr miv (s0 :: sr) = true).
    { unfold chosen in Hch.
      destruct (checkStrictX3 defs mi0 mdiv0 mexpr0 miv0 (s0 :: sr)) eqn:Hst.
      - inversion Hch; subst; clear Hch. split; [exact hmin_mem | exact Hst].
      - exact (findStrictX3_sound defs (s0 :: sr) (s0 :: sr) mi mdiv mexpr miv mb Hch). }
    destruct hchosen as [hmem_m hstr].
    destruct (svDomSym defs mb) as [[domId domIv] |] eqn:Hdoms; [| discriminate].
    destruct (domId <? origLimit) eqn:Hdom_orig.
    + inversion h; subst isDone sv' defs' nextSid' cache'; clear h.
      split; [reflexivity | split; [lia |]].
      exists env, (VP20 xkV :: VD2 :: VP20 0 :: VD2 :: VP20 0 :: VZ0 :: VD2 :: VP20 bLastV :: VD2 :: VP20 bPrevV :: remV).
      split; [intros; reflexivity | split; [exact hdefs | split; [exact hdlt | split; [exact hcache | split; [exact hclt | split; [apply evstep_refl | split;
        [exact (conj hxk (conj I (conj hz1 (conj I (conj hz2 (conj I (conj I (conj hbL (conj I (conj hbP hrem_e))))))))))
        | split;
        [exact (conj wfxk (conj I (conj wfz1 (conj I (conj wfz2 (conj I (conj I (conj wfbL (conj I (conj wfbP hrem_w))))))))))
        | exact (conj ltxk (conj I (conj ltz1 (conj I (conj ltz2 (conj I (conj I (conj ltbL (conj I (conj ltbP hrem_l))))))))))]
        ]]]]]]].
    + destruct (svDivMod defs cache mexpr mdiv) as [[[qs rem0] cache1] |] eqn:Hdm; [| discriminate].
      set (dxh := 24537 * p4h + 1725583) in *.
      destruct (svIsGe defs qs 1000000) eqn:Hq1m; [| discriminate]. cbn [negb] in h.
      destruct (scoreX3_mem defs revB 0 1 (s0 :: sr) Hscore) as [hsm1 hsm2].
      destruct (hsm1 mi mdiv mexpr miv mb hmem_m) as [mj [hmj [hmi_eq [hmdiv_eq [hmexpr_eq [hmb_eq hmiv_eq]]]]]].
      assert (hmjV : (mj < List.length revBV)%nat) by lia.
      assert (hmb_e : evalSymVal env mb (nth mj revBV 0)) by (rewrite hmb_eq; exact (forall2_nth (SVConc 0) 0 hrevB_fa mj hmj)).
      assert (hmb_wf : SymValWF mb) by (rewrite hmb_eq; exact (proj1 (hrevB_wf _ (nth_In revB (SVConc 0) hmj)))).
      assert (hmb_lt : SymValLt nextSid mb) by (rewrite hmb_eq; exact (proj2 (hrevB_wf _ (nth_In revB (SVConc 0) hmj)))).
      pose proof (hge3 mj hmjV) as hmb3.
      destruct (svSubNat_sound env mb (nth mj revBV 0) 3 hmb3 hmb_e hmb_wf) as [hmexpr_e hmexpr_w].
      rewrite hmb_eq, <- hmexpr_eq in hmexpr_e, hmexpr_w.
      assert (hmexpr_l : SymValLt nextSid mexpr) by (rewrite hmexpr_eq, <- hmb_eq; exact (symValLt_svSubNat hmb_lt)).
      destruct (svDivMod_sound origLimit T env defs nextSid hdefs cache mexpr mdiv qs rem0 cache1 hcache hmexpr_w Hdm)
        as [_ [hc1_ok [hqs_wf hdiv_spec]]].
      destruct (svDivMod_lt hdlt hclt hmexpr_l Hdm) as [hc1_lt hqs_lt].
      destruct (hdiv_spec (nth mj revBV 0 - 3) hmexpr_e) as [_ hqs_e].
      set (qV := (nth mj revBV 0 - 3) / mdiv) in *.
      pose proof (svIsGe_sound origLimit T env hT defs nextSid hdefs qs 1000000 qV hqs_e hqs_wf Hq1m) as hqV_1m.
      assert (hmdiv_pos : 0 < mdiv) by (rewrite hmdiv_eq; pose proof (pow_pos_base 4 (N.of_nat mj) ltac:(lia)); lia).
      assert (hmb_hi : nth mj revBV 0 <= scaleVal T (iv_hh miv) (iv_eh miv)).
      { rewrite <- hmb_eq in hmiv_eq.
        exact (proj2 (svIvBounds_sound origLimit T env hT defs nextSid hdefs mb (nth mj revBV 0) miv hmb_e hmb_wf hmiv_eq)). }
      assert (hq_guard : forall i : nat, (i < List.length revBV)%nat -> 15 * qV * 4 ^ N.of_nat i + 3 <= nth i revBV 0).
      { intros i hi. destruct (Nat.eq_dec i mj) as [-> | hne].
        - pose proof (N.Div0.mul_div_le (nth mj revBV 0 - 3) mdiv) as hmd.
          rewrite hmdiv_eq in hmd. nia.
        - assert (hiB : (i < List.length revB)%nat) by lia.
          destruct (hsm2 i hiB) as [iv [hms hiv]].
          pose proof (checkStrictX3_mem defs mi mdiv mexpr miv (s0 :: sr) (0 + N.of_nat i) (15 * (1 * 4 ^ N.of_nat i))
            (svSubNat (nth i revB (SVConc 0)) 3) iv (nth i revB (SVConc 0)) hstr hms ltac:(lia)) as hlt_div.
          pose proof (forall2_nth (SVConc 0) 0 hrevB_fa i hiB) as hev_i.
          pose proof (proj1 (hrevB_wf _ (nth_In revB (SVConc 0) hiB))) as hwf_i.
          pose proof (proj1 (svIvBounds_sound origLimit T env hT defs nextSid hdefs _ (nth i revBV 0) iv hev_i hwf_i hiv)) as hi_lo.
          destruct (svSubNat_sound env (nth i revB (SVConc 0)) (nth i revBV 0) 3 (hge3 i hi) hev_i hwf_i) as [hsub_i_ev hsub_i_wf].
          pose proof (exprLtDiv_mul3_sound origLimit T env hT defs nextSid hdefs
            mexpr (svSubNat (nth i revB (SVConc 0)) 3) mdiv (15 * (1 * 4 ^ N.of_nat i)) miv iv
            (nth mj revBV 0 - 3) (nth i revBV 0 - 3) (nth mj revBV 0) (nth i revBV 0) qV
            hmdiv_pos hmexpr_e hmexpr_w hsub_i_ev hsub_i_wf ltac:(lia) ltac:(lia) hmb_hi hi_lo
            (N.Div0.mul_div_le (nth mj revBV 0 - 3) mdiv) hlt_div) as h3.
          pose proof (pow_pos_base 4 (N.of_nat i) ltac:(lia)). nia. }
      set (xOutV := 3 ^ qV * (xV + dxh) - dxh) in *.
      assert (hxOut_ge1 : 1 <= xOutV) by (unfold xOutV; pose proof (pow3_pos qV); nia).
      assert (hfinish : forall xOut defs1 nextSid1 env1,
          nextSid <= nextSid1 ->
          (forall s, s < nextSid -> env s = env1 s) ->
          DefsOk origLimit T env1 defs1 nextSid1 -> DefsLt nextSid1 defs1 ->
          evalSymVal env1 xOut xOutV -> SymValWF xOut -> SymValLt nextSid1 xOut ->
          match refreshSymList defs1 (subScaleX3 qs 1 revB) with
          | None => None
          | Some revB' => Some (false, rebuildX3 xOut revB', defs1, nextSid1, cache1)
          end = Some (isDone, sv', defs', nextSid', cache') ->
          true = true /\ nextSid <= nextSid' /\
          exists env' ts',
            (forall s, s < nextSid -> env s = env' s) /\
            DefsOk origLimit T env' defs' nextSid' /\ DefsLt nextSid' defs' /\
            CacheOk env' cache' /\ CacheLt nextSid' cache' /\
            encodeRaw (REra false (VP20 xkV :: VD2 :: VP20 0 :: VD2 :: VP20 0 :: VZ0 :: VD2 :: VP20 bLastV :: VD2 :: VP20 bPrevV :: remV) true) -[ tm ]->*
            encodeRaw (REra false ts' true) /\
            EvalToks env' sv' ts' /\ SVToksWF sv' /\ SVToksLt nextSid' sv').
      { intros xOut defs1 nextSid1 env1 hns_le heq_env hdefs1 hdlt1 hxO_e hxO_w hxO_l hpost.
        destruct (refreshSymList defs1 (subScaleX3 qs 1 revB)) as [revB' |] eqn:Href_b; [| discriminate].
        inversion hpost; subst isDone sv' defs' nextSid' cache'; clear hpost.
        pose proof (forall2_evalSymVal_lift heq_env revB revBV hrevB_fa (fun a ha => proj2 (hrevB_wf a ha))) as hrevB_fa1.
        assert (hrevB_wf1 : forall a, In a revB -> SymValWF a /\ SymValLt nextSid1 a)
          by (intros a ha; split; [exact (proj1 (hrevB_wf a ha)) | exact (symValLt_mono hns_le (proj2 (hrevB_wf a ha)))]).
        pose proof (evalSymVal_of_eq_lt heq_env hqs_lt hqs_e) as hqs_e1.
        pose proof (symValLt_mono hns_le hqs_lt) as hqs_l1.
        destruct (subScaleX3_sound hqs_e1 hqs_wf hqs_l1 revB 1 revBV hrevB_fa1 hrevB_wf1) as [hsub_fa hsub_wf].
        { intros i hi. pose proof (hq_guard i hi). lia. }
        destruct (refreshSymList_sound origLimit T env1 hT defs1 nextSid1 hdefs1 _ revB' _ hsub_fa (fun a ha => proj1 (hsub_wf a ha)) Href_b)
          as [hrev'_fa hrev'_w0].
        destruct (refreshSymList_lt (fun a ha => proj2 (hsub_wf a ha)) Href_b) as [hrev'_lt hrev'_ge1].
        assert (hsub_ne : subX3Rev (15 * 1 * qV) revBV <> []) by (destruct revBV; [simpl in hm5V; lia | discriminate]).
        destruct (rebuildX3_sound hxO_e hxO_w hxO_l hxOut_ge1 hrev'_fa
          (fun a ha => conj (hrev'_w0 a ha) (hrev'_lt a ha)) hrev'_ge1 hsub_ne) as [hout_e [hout_w hout_l]].
        pose proof (x3Drain_target_sound qV xV revBV ltac:(lia) hm5V hx_ge hq_guard) as hreach.
        rewrite <- hts_eq, <- hdxh_eq in hreach.
        replace (15 * 1 * qV) with (15 * qV) in hout_e by lia.
        split; [reflexivity | split; [exact hns_le |]].
        exists env1, (rebuildX3State xOutV (subX3Rev (15 * qV) revBV)).
        split; [exact heq_env | split; [exact hdefs1 | split; [exact hdlt1 | split; [exact (cacheOk_of_eq_lt heq_env hc1_lt hc1_ok) | split; [exact (cacheLt_mono hns_le hc1_lt) | split; [apply progress_to_evstep; exact hreach | split; [exact hout_e | split; [exact hout_w | exact hout_l]]]]]]]]. }
      destruct (internDefLookup defs qs x dxh) as [oldSid |] eqn:Hint.
      * destruct (refreshSymLb defs (SVSym 1 (intNeg (Z.of_N dxh)) [(oldSid, 1%Z)] 0)) as [xOut |] eqn:Href_x; [| discriminate].
        destruct (internDefLookup_sound origLimit T env defs nextSid hdefs qs x dxh qV xV oldSid hqs_e hx_e Hint) as [hs_lt henv_old].
        destruct (sTryX3_xOut_old env nextSid oldSid qV xV dxh hs_lt henv_old hx_pos) as [_ [hraw_e [hraw_w hraw_l]]].
        fold xOutV in hraw_e.
        destruct (refreshSymLb_sound origLimit T env hT defs nextSid hdefs _ xOut xOutV hraw_e hraw_w Href_x) as [hxO_e hxO_w].
        pose proof (symValLt_refreshSymLb hraw_l Href_x) as hxO_l.
        exact (hfinish xOut defs nextSid env (N.le_refl _) (fun _ _ => eq_refl) hdefs hdlt hxO_e hxO_w hxO_l h).
      * destruct (svIvBounds defs qs) as [qIv |] eqn:Hqiv; [| discriminate].
        destruct (svIvBounds defs x) as [xIv |] eqn:Hxiv; [| discriminate].
        destruct ((((iv_hl qIv <? 10) && (iv_hh qIv <? 10)) && (iv_hl xIv <? 11)) && (iv_hh xIv <? 11)) eqn:Hok; [| discriminate].
        cbn [negb] in h.
        rewrite !andb_true_iff in Hok. destruct Hok as [[[H1 H2] H3] H4].
        apply N.ltb_lt in H1. apply N.ltb_lt in H2. apply N.ltb_lt in H3. apply N.ltb_lt in H4.
        set (tw := towerMulPow3 qIv xIv dxh) in *.
        destruct ((iv_hl tw <? 11) && (iv_hh tw <? 11)) eqn:Htw11; [| discriminate]. cbn [negb] in h.
        apply andb_true_iff in Htw11. destruct Htw11 as [Htw1 Htw2].
        apply N.ltb_lt in Htw1. apply N.ltb_lt in Htw2.
        set (sd := mkSymDef tw 1000000 qs x dxh) in *.
        set (defs1 := insertDef nextSid sd defs) in *.
        destruct (refreshSymLb defs1 (SVSym 1 (intNeg (Z.of_N dxh)) [(nextSid, 1%Z)] 0)) as [xOut |] eqn:Href_x; [| discriminate].
        destruct (svIvBounds_sound origLimit T env hT defs nextSid hdefs qs qV qIv hqs_e hqs_wf Hqiv) as [hq_lo hq_hi].
        destruct (svIvBounds_sound origLimit T env hT defs nextSid hdefs x xV xIv hx_e hx_w Hxiv) as [hx_lo hx_hi].
        unfold scaleVal in hq_lo, hq_hi, hx_lo, hx_hi.
        replace (iv_hl qIv =? 11) with false in hq_lo by (symmetry; apply N.eqb_neq; lia).
        replace (iv_hh qIv =? 11) with false in hq_hi by (symmetry; apply N.eqb_neq; lia).
        replace (iv_hl xIv =? 11) with false in hx_lo by (symmetry; apply N.eqb_neq; lia).
        replace (iv_hh xIv =? 11) with false in hx_hi by (symmetry; apply N.eqb_neq; lia).
        destruct (towerMulPow3_sound qIv xIv dxh qV xV H1 H2 H3 H4 hq_lo hq_hi hx_lo hx_hi ltac:(lia)) as [htw_lo htw_hi].
        fold tw in htw_lo, htw_hi.
        destruct (defsOk_cons_fresh hdefs hdlt hqs_lt hx_l hqs_e hx_e hqV_1m Htw1 Htw2 htw_lo htw_hi) as [hdefs1 hdlt1].
        fold sd defs1 in hdefs1, hdlt1.
        set (env1 := envUpdate env nextSid (3 ^ qV * (xV + dxh))) in *.
        assert (heq_env : forall s, s < nextSid -> env s = env1 s)
          by (intros s hs; unfold env1, envUpdate; replace (s =? nextSid) with false by (symmetry; apply N.eqb_neq; lia); reflexivity).
        destruct (sTryX3_xOut_raw env nextSid qV xV dxh hx_pos) as [_ [hraw_e [hraw_w hraw_l]]].
        fold env1 xOutV in hraw_e.
        destruct (refreshSymLb_sound origLimit T env1 hT defs1 (nextSid + 1) hdefs1 _ xOut xOutV hraw_e hraw_w Href_x) as [hxO_e hxO_w].
        pose proof (symValLt_refreshSymLb hraw_l Href_x) as hxO_l.
        exact (hfinish xOut defs1 (nextSid + 1) env1 ltac:(lia) heq_env hdefs1 hdlt1 hxO_e hxO_w hxO_l h).
  - (* concrete qVal *)
    set (qVal := minNatList q0 qr) in *.
    destruct (qVal <? 1) eqn:Hq1; [discriminate |]. apply N.ltb_ge in Hq1.
    destruct (ivOfNat qVal) as [qhl qel qhh qeh] eqn:Hivq.
    cbn [iv_hl iv_hh] in h.
    destruct (checkDomConcX3 defs qhh qeh 1 revB) eqn:Hdom; [| discriminate]. cbn [negb] in h.
    assert (hq_guard : forall i : nat, (i < List.length revBV)%nat -> 15 * qVal * 4 ^ N.of_nat i + 3 <= nth i revBV 0).
    { intros i hi. assert (hiB : (i < List.length revB)%nat) by lia.
      pose proof (forall2_nth (SVConc 0) 0 hrevB_fa i hiB) as hev_i.
      pose proof (proj1 (hrevB_wf _ (nth_In revB (SVConc 0) hiB))) as hwf_i.
      destruct (nth i revB (SVConc 0)) as [mv | den c ts lb] eqn:Hbi.
      - cbn [evalSymVal] in hev_i. subst mv.
        pose proof (hconc_mem i (nth i revBV 0) hiB Hbi) as hmem_q.
        rewrite N.mul_1_l in hmem_q.
        destruct (minNatList_le qr q0) as [hml0 hmlr].
        assert (hq_le : qVal <= (nth i revBV 0 - 3) / (15 * 4 ^ N.of_nat i))
          by (destruct hmem_q as [<- | hm]; [exact hml0 | exact (hmlr _ hm)]).
        pose proof (N.Div0.mul_div_le (nth i revBV 0 - 3) (15 * 4 ^ N.of_nat i)) as hmd.
        pose proof (hge3 i hi). nia.
      - destruct (checkDomConcX3_mem defs qhh qeh revB 1 i den c ts lb hiB Hdom Hbi) as [iv [hiv hrat_b]].
        pose proof (proj1 (svIvBounds_sound origLimit T env hT defs nextSid hdefs _ (nth i revBV 0) iv hev_i hwf_i hiv)) as hb_lo.
        pose proof (ivOfNat_sound T qVal) as hq_iv. rewrite Hivq in hq_iv.
        destruct hq_iv as [_ [_ [_ hq_hi]]]. cbn [iv_hh iv_eh] in hq_hi.
        pose proof (towerLeStrictRatio_sound T hT (iv_hl iv) (iv_el iv) qhh qeh (log3Ceil (15 * (1 * 4 ^ N.of_nat i)) + 2) hrat_b) as hrat.
        pose proof (log3Ceil_sound (15 * (1 * 4 ^ N.of_nat i))) as hd_le.
        rewrite N.pow_add_r in hrat. change (3 ^ 2) with 9 in hrat.
        pose proof (pow_pos_base 4 (N.of_nat i) ltac:(lia)). nia. }
    set (dxh := 24537 * p4h + 1725583) in *.
    set (xOutV := 3 ^ qVal * (xV + dxh) - dxh) in *.
    assert (hxOut_ge1 : 1 <= xOutV) by (unfold xOutV; pose proof (pow3_pos qVal); nia).
    assert (hmk_post : forall xOut defs1 nextSid1 env1,
        nextSid <= nextSid1 ->
        (forall s, s < nextSid -> env s = env1 s) ->
        DefsOk origLimit T env1 defs1 nextSid1 -> DefsLt nextSid1 defs1 ->
        evalSymVal env1 xOut xOutV -> SymValWF xOut -> SymValLt nextSid1 xOut ->
        match refreshSymList defs1 (subScaleX3 (SVConc qVal) 1 revB) with
        | None => None
        | Some revB' => Some (false, rebuildX3 xOut revB', defs1, nextSid1, cache)
        end = Some (isDone, sv', defs', nextSid', cache') ->
        true = true /\ nextSid <= nextSid' /\
        exists env' ts',
          (forall s, s < nextSid -> env s = env' s) /\
          DefsOk origLimit T env' defs' nextSid' /\ DefsLt nextSid' defs' /\
          CacheOk env' cache' /\ CacheLt nextSid' cache' /\
          encodeRaw (REra false (VP20 xkV :: VD2 :: VP20 0 :: VD2 :: VP20 0 :: VZ0 :: VD2 :: VP20 bLastV :: VD2 :: VP20 bPrevV :: remV) true) -[ tm ]->*
          encodeRaw (REra false ts' true) /\
          EvalToks env' sv' ts' /\ SVToksWF sv' /\ SVToksLt nextSid' sv').
    { intros xOut defs1 nextSid1 env1 hns_le heq_env hdefs1 hdlt1 hxO_e hxO_w hxO_l hpost.
      destruct (refreshSymList defs1 (subScaleX3 (SVConc qVal) 1 revB)) as [revB' |] eqn:Href; [| discriminate].
      inversion hpost; subst isDone sv' defs' nextSid' cache'; clear hpost.
      pose proof (forall2_evalSymVal_lift heq_env revB revBV hrevB_fa (fun a ha => proj2 (hrevB_wf a ha))) as hrevB_fa1.
      assert (hrevB_wf1 : forall a, In a revB -> SymValWF a /\ SymValLt nextSid1 a)
        by (intros a ha; split; [exact (proj1 (hrevB_wf a ha)) | exact (symValLt_mono hns_le (proj2 (hrevB_wf a ha)))]).
      destruct (subScaleX3_sound (n := nextSid1) (env := env1) (qs := SVConc qVal) (qV := qVal)
        eq_refl I I revB 1 revBV hrevB_fa1 hrevB_wf1) as [hsub_fa hsub_wf].
      { intros i hi. pose proof (hq_guard i hi). lia. }
      destruct (refreshSymList_sound origLimit T env1 hT defs1 nextSid1 hdefs1 _ revB' _ hsub_fa (fun a ha => proj1 (hsub_wf a ha)) Href)
        as [hrev'_fa hrev'_w0].
      destruct (refreshSymList_lt (fun a ha => proj2 (hsub_wf a ha)) Href) as [hrev'_lt hrev'_ge1].
      assert (hsub_ne : subX3Rev (15 * 1 * qVal) revBV <> []) by (destruct revBV; [simpl in hm5V; lia | discriminate]).
      destruct (rebuildX3_sound hxO_e hxO_w hxO_l hxOut_ge1 hrev'_fa
        (fun a ha => conj (hrev'_w0 a ha) (hrev'_lt a ha)) hrev'_ge1 hsub_ne) as [hout_e [hout_w hout_l]].
      pose proof (x3Drain_target_sound qVal xV revBV Hq1 hm5V hx_ge hq_guard) as hreach.
      rewrite <- hts_eq, <- hdxh_eq in hreach.
      replace (15 * 1 * qVal) with (15 * qVal) in hout_e by lia.
      split; [reflexivity | split; [exact hns_le |]].
      exists env1, (rebuildX3State xOutV (subX3Rev (15 * qVal) revBV)).
      split; [exact heq_env | split; [exact hdefs1 | split; [exact hdlt1 | split; [exact (cacheOk_of_eq_lt heq_env hclt hcache) | split; [exact (cacheLt_mono hns_le hclt) | split; [apply progress_to_evstep; exact hreach | split; [exact hout_e | split; [exact hout_w | exact hout_l]]]]]]]]. }
    destruct ((qVal <=? matCap) && svIsConc x) eqn:Hmat.
    + apply andb_true_iff in Hmat. destruct Hmat as [_ Hxc].
      pose proof (svIsConc_sound env x xV Hxc hx_e) as hcv. rewrite hcv in h.
      exact (hmk_post (SVConc xOutV) defs nextSid env (N.le_refl _) (fun _ _ => eq_refl) hdefs hdlt eq_refl I I h).
    + destruct (svIvBounds defs x) as [xIv |] eqn:Hxiv; [| discriminate].
      destruct (internDefLookup defs (SVConc qVal) x dxh) as [oldSid |] eqn:Hint.
      * destruct (refreshSymLb defs (SVSym 1 (intNeg (Z.of_N dxh)) [(oldSid, 1%Z)] 0)) as [xOut |] eqn:Href_x; [| discriminate].
        destruct (internDefLookup_sound origLimit T env defs nextSid hdefs (SVConc qVal) x dxh qVal xV oldSid eq_refl hx_e Hint) as [hs_lt henv_old].
        destruct (sTryX3_xOut_old env nextSid oldSid qVal xV dxh hs_lt henv_old hx_pos) as [_ [hraw_e [hraw_w hraw_l]]].
        fold xOutV in hraw_e.
        destruct (refreshSymLb_sound origLimit T env hT defs nextSid hdefs _ xOut xOutV hraw_e hraw_w Href_x) as [hxO_e hxO_w].
        pose proof (symValLt_refreshSymLb hraw_l Href_x) as hxO_l.
        exact (hmk_post xOut defs nextSid env (N.le_refl _) (fun _ _ => eq_refl) hdefs hdlt hxO_e hxO_w hxO_l h).
      * destruct ((((qhl <? 10) && (qhh <? 10)) && (iv_hl xIv <? 11)) && (iv_hh xIv <? 11)) eqn:Hbnd; [| discriminate].
        cbn [negb] in h. rewrite !andb_true_iff in Hbnd. destruct Hbnd as [[[H1 H2] H3] H4].
        apply N.ltb_lt in H1. apply N.ltb_lt in H2. apply N.ltb_lt in H3. apply N.ltb_lt in H4.
        set (tw := towerMulPow3 (mkTowerIv qhl qel qhh qeh) xIv dxh) in *.
        destruct ((iv_hl tw <? 11) && (iv_hh tw <? 11)) eqn:Htw11; [| discriminate]. cbn [negb] in h.
        apply andb_true_iff in Htw11. destruct Htw11 as [Htw1 Htw2].
        apply N.ltb_lt in Htw1. apply N.ltb_lt in Htw2.
        set (sd := mkSymDef tw (N.min qVal 1000000) (SVConc qVal) x dxh) in *.
        set (defs1 := insertDef nextSid sd defs) in *.
        destruct (refreshSymLb defs1 (SVSym 1 (intNeg (Z.of_N dxh)) [(nextSid, 1%Z)] 0)) as [xOut |] eqn:Href_x; [| discriminate].
        pose proof (ivOfNat_sound T qVal) as hq_iv. rewrite Hivq in hq_iv.
        destruct hq_iv as [_ [_ [hq_lo hq_hi]]]. cbn [iv_hl iv_el iv_hh iv_eh] in hq_lo, hq_hi.
        destruct (svIvBounds_sound origLimit T env hT defs nextSid hdefs x xV xIv hx_e hx_w Hxiv) as [hx_lo hx_hi].
        unfold scaleVal in hq_lo, hq_hi, hx_lo, hx_hi.
        replace (qhl =? 11) with false in hq_lo by (symmetry; apply N.eqb_neq; lia).
        replace (qhh =? 11) with false in hq_hi by (symmetry; apply N.eqb_neq; lia).
        replace (iv_hl xIv =? 11) with false in hx_lo by (symmetry; apply N.eqb_neq; lia).
        replace (iv_hh xIv =? 11) with false in hx_hi by (symmetry; apply N.eqb_neq; lia).
        destruct (towerMulPow3_sound (mkTowerIv qhl qel qhh qeh) xIv dxh qVal xV H1 H2 H3 H4 hq_lo hq_hi hx_lo hx_hi ltac:(lia))
          as [htw_lo htw_hi].
        fold tw in htw_lo, htw_hi.
        destruct (defsOk_cons_fresh hdefs hdlt (qs := SVConc qVal) (xs := x) I hx_l eq_refl hx_e (N.le_min_l qVal 1000000) Htw1 Htw2 htw_lo htw_hi)
          as [hdefs1 hdlt1].
        fold sd defs1 in hdefs1, hdlt1.
        set (env1 := envUpdate env nextSid (3 ^ qVal * (xV + dxh))) in *.
        assert (heq_env : forall s, s < nextSid -> env s = env1 s)
          by (intros s hs; unfold env1, envUpdate; replace (s =? nextSid) with false by (symmetry; apply N.eqb_neq; lia); reflexivity).
        destruct (sTryX3_xOut_raw env nextSid qVal xV dxh hx_pos) as [_ [hraw_e [hraw_w hraw_l]]].
        fold env1 xOutV in hraw_e.
        destruct (refreshSymLb_sound origLimit T env1 hT defs1 (nextSid + 1) hdefs1 _ xOut xOutV hraw_e hraw_w Href_x) as [hxO_e hxO_w].
        pose proof (symValLt_refreshSymLb hraw_l Href_x) as hxO_l.
        exact (hmk_post xOut defs1 (nextSid + 1) env1 ltac:(lia) heq_env hdefs1 hdlt1 hxO_e hxO_w hxO_l h).
Qed.

Definition EvalStateWF (origLimit : N) (T env : N -> N) (st : TowerSymState) (r : RawState) : Prop :=
  DefsOk origLimit T env (ts_defs st) (ts_nextSid st) /\
  DefsLt (ts_nextSid st) (ts_defs st) /\
  CacheOk env (ts_cache st) /\
  CacheLt (ts_nextSid st) (ts_cache st) /\
  exists ts, r = REra (ts_head4 st) ts (ts_e3 st) /\
    EvalToks env (ts_v st) ts /\ SVToksWF (ts_v st) /\ SVToksLt (ts_nextSid st) (ts_v st).

Lemma stepTowerSym_sound (matCap origLimit : N) (T env : N -> N) (hT : TierOk T)
    (st st' : TowerSymState) (r : RawState)
    (hewf : EvalStateWF origLimit T env st r)
    (hstep : stepTowerSym matCap origLimit st = Some st') :
  ts_nextSid st <= ts_nextSid st' /\
  exists env' r',
    (forall s, s < ts_nextSid st -> env s = env' s) /\
    encodeRaw r -[ tm ]->* encodeRaw r' /\
    EvalStateWF origLimit T env' st' r'.
Proof.
  destruct st as [h4 v e3 defs nsid cache done].
  destruct hewf as [hdefs [hdlt [hcache [hclt [ts [hr [ht [wft ltt]]]]]]]].
  cbn [ts_defs ts_nextSid ts_cache ts_head4 ts_v ts_e3] in *. subst r.
  unfold stepTowerSym in hstep.
  destruct done.
  - inversion hstep; subst st'; clear hstep.
    split; [apply N.le_refl | exists env, (REra h4 ts e3)].
    split; [intros; reflexivity | split; [apply evstep_refl | split; [exact hdefs | split; [exact hdlt | split; [exact hcache | split; [exact hclt | exists ts; split; [reflexivity | split; [exact ht | split; [exact wft | exact ltt]]]]]]]]].
  - assert (hfallback :
      match sStepTailV defs false v e3 with
      | None => None
      | Some (v', e3', cf) =>
          let v'' := if h4 then SVZ0 :: v' else v' in
          Some (mkTowerSymState cf v'' e3' defs nsid cache false)
      end = Some st' ->
      nsid <= ts_nextSid st' /\
      exists env' r',
        (forall s, s < nsid -> env s = env' s) /\
        encodeRaw (REra h4 ts e3) -[ tm ]->* encodeRaw r' /\
        EvalStateWF origLimit T env' st' r').
    { intro hf. destruct (sStepTailV defs false v e3) as [[[v' e3'] cf] |] eqn:Hst; [| discriminate].
      inversion hf; subst st'; clear hf.
      destruct (sStepTailV_sound origLimit T env hT defs nsid hdefs v ts false e3 v' e3' cf ht wft ltt Hst)
        as [ts' [htail [hv'_e [hv'_w hv'_l]]]].
      assert (hera_eq : stepEraV h4 ts e3 = Some (REra cf (if h4 then push0 ts' else ts') e3'))
        by (unfold stepEraV, stepTailV; rewrite htail; reflexivity).
      pose proof (stepEraV_target_sound h4 ts e3 _ hera_eq) as hreach.
      split; [apply N.le_refl | exists env, (REra cf (if h4 then push0 ts' else ts') e3')].
      split; [intros; reflexivity | split; [apply progress_to_evstep; exact hreach | split; [exact hdefs | split; [exact hdlt | split; [exact hcache | split; [exact hclt |]]]]]].
      exists (if h4 then push0 ts' else ts').
      destruct h4; (split; [reflexivity | split; [cbn [EvalToks EvalTok push0]; try split; try exact I; exact hv'_e | split; [cbn [SVToksWF SVTokWF]; try split; try exact I; exact hv'_w | cbn [SVToksLt SVTokLt]; try split; try exact I; exact hv'_l]]]). }
    destruct h4; [exact (hfallback hstep) |].
    destruct (sTryX3 matCap origLimit defs nsid cache v e3) as [[[[[isDone v'] defs'] nsid'] cache'] |] eqn:Hx3.
    + destruct (sTryX3_sound matCap origLimit T env hT defs defs' nsid nsid' hdefs hdlt cache cache' hcache hclt
        v v' ts e3 isDone ht wft ltt Hx3) as [he3 [hns_le [env' [ts' [heq_env [hdefs' [hdlt' [hcache' [hclt' [hreach [hv'_e [hv'_w hv'_l]]]]]]]]]]]].
      subst e3. destruct isDone; inversion hstep; subst st'; clear hstep;
        (split; [exact hns_le | exists env', (REra false ts' true);
         split; [exact heq_env | split; [exact hreach | split; [exact hdefs' | split; [exact hdlt' | split; [exact hcache' | split; [exact hclt' | exists ts'; split; [reflexivity | split; [exact hv'_e | split; [exact hv'_w | exact hv'_l]]]]]]]]]]).
    + destruct (sTry6Cycle defs cache v) as [[v' cache'] |] eqn:H6.
      * inversion hstep; subst st'; clear hstep.
        destruct (sTry6Cycle_sound origLimit T env hT defs nsid hdefs hdlt cache cache' hcache hclt v v' ts e3 ht wft ltt H6)
          as [hc'_ok [hc'_lt [ts' [hreach [hv'_e [hv'_w hv'_l]]]]]].
        split; [apply N.le_refl | exists env, (REra false ts' e3);
          split; [intros; reflexivity | split; [apply progress_to_evstep; exact hreach | split; [exact hdefs | split; [exact hdlt | split; [exact hc'_ok | split; [exact hc'_lt | exists ts'; split; [reflexivity | split; [exact hv'_e | split; [exact hv'_w | exact hv'_l]]]]]]]]]].
      * destruct (sTryRollFast defs v e3) as [[[v' e3'] h4'] |] eqn:Hrl; [| exact (hfallback hstep)].
        inversion hstep; subst st'; clear hstep.
        destruct (sTryRollFast_sound origLimit T env hT defs nsid hdefs v v' ts e3 e3' h4' ht wft ltt Hrl)
          as [ts' [hreach [hv'_e [hv'_w hv'_l]]]].
        split; [apply N.le_refl | exists env, (REra h4' ts' e3');
          split; [intros; reflexivity | split; [apply progress_to_evstep; exact hreach | split; [exact hdefs | split; [exact hdlt | split; [exact hcache | split; [exact hclt | exists ts'; split; [reflexivity | split; [exact hv'_e | split; [exact hv'_w | exact hv'_l]]]]]]]]]].
Qed.

Lemma runTowerSymPos_sound (matCap origLimit : N) (T : N -> N) (hT : TierOk T) :
  forall (steps : positive) (env : N -> N) (st st' : TowerSymState) (r : RawState),
    EvalStateWF origLimit T env st r ->
    runTowerSymPos matCap origLimit steps st = Some st' ->
    ts_nextSid st <= ts_nextSid st' /\
    exists env' r',
      (forall s, s < ts_nextSid st -> env s = env' s) /\
      encodeRaw r -[ tm ]->* encodeRaw r' /\
      EvalStateWF origLimit T env' st' r'.
Proof.
  unfold runTowerSymPos.
  induction steps as [p IH | p IH |]; intros env st st' r hewf hrun; cbn [iter_opt_pos] in hrun.
  - destruct (iter_opt_pos (stepTowerSym matCap origLimit) p st) as [st1 |] eqn:H1; [| discriminate].
    destruct (iter_opt_pos (stepTowerSym matCap origLimit) p st1) as [st2 |] eqn:H2; [| discriminate].
    destruct (IH env st st1 r hewf H1) as [hle1 [env1 [r1 [heq1 [hr1 hewf1]]]]].
    destruct (IH env1 st1 st2 r1 hewf1 H2) as [hle2 [env2 [r2 [heq2 [hr2 hewf2]]]]].
    destruct (stepTowerSym_sound matCap origLimit T env2 hT st2 st' r2 hewf2 hrun) as [hle3 [env3 [r3 [heq3 [hr3 hewf3]]]]].
    split; [lia | exists env3, r3].
    split; [intros s hs; rewrite heq1, heq2, heq3 by lia; reflexivity
      | split; [eapply evstep_trans; [exact hr1 | eapply evstep_trans; [exact hr2 | exact hr3]] | exact hewf3]].
  - destruct (iter_opt_pos (stepTowerSym matCap origLimit) p st) as [st1 |] eqn:H1; [| discriminate].
    destruct (IH env st st1 r hewf H1) as [hle1 [env1 [r1 [heq1 [hr1 hewf1]]]]].
    destruct (IH env1 st1 st' r1 hewf1 hrun) as [hle2 [env2 [r2 [heq2 [hr2 hewf2]]]]].
    split; [lia | exists env2, r2].
    split; [intros s hs; rewrite heq1, heq2 by lia; reflexivity
      | split; [eapply evstep_trans; [exact hr1 | exact hr2] | exact hewf2]].
  - exact (stepTowerSym_sound matCap origLimit T env hT st st' r hewf hrun).
Qed.

(* ========================================================================== *)
(* Part 2D: InvM5 Checkers, Super-Cycle Induction, VM Traces, & Main Theorem  *)
(* ========================================================================== *)

(* -------------------------------------------------------------------------- *)
(* 2D.1. Elementary Tower Bounds & Dummy Tier Witness                         *)
(* -------------------------------------------------------------------------- *)

Lemma tower3_9_4500_ge_hugeLb : hugeLb <= tower3 9 4500.
Proof.
  assert (h1 : hugeLb <= 3 ^ 90) by (apply N.leb_le; vm_compute; reflexivity).
  assert (h2 : 3 ^ 90 <= 3 ^ 4500) by (apply N.pow_le_mono_r; clear; lia).
  eapply N.le_trans; [exact h1 |].
  eapply N.le_trans; [exact h2 |].
  rewrite <- tower3_1. apply tower3_mono_h. clear. lia.
Qed.

Lemma tower3_9_4500_ge_bigLb : bigLb <= tower3 9 4500.
Proof.
  assert (h1 : bigLb <= hugeLb) by (apply N.leb_le; vm_compute; reflexivity).
  exact (N.le_trans _ _ _ h1 tower3_9_4500_ge_hugeLb).
Qed.

Lemma tower3_9_succ_mul20 (e : N) : 20 * tower3 9 e + 20 <= tower3 9 (e + 1).
Proof.
  pose proof (tower3_mul2_le 8 e ltac:(clear; lia)) as h8.
  assert (h8_ge4 : 4 <= tower3 8 e).
  { assert (h0 : 4 <= tower3 3 0) by (apply N.leb_le; vm_compute; reflexivity).
    eapply N.le_trans; [exact h0 |].
    eapply N.le_trans; [apply tower3_mono_h with (h1 := 3) (h2 := 8); clear; lia |].
    apply tower3_mono_e. clear. lia. }
  assert (h8_add : tower3 8 e + 4 <= tower3 8 (e + 1)).
  { generalize (tower3 8 e) (tower3 8 (e + 1)) h8 h8_ge4. clear. lia. }
  change 9 with (8 + 1). rewrite !tower3_succ.
  pose proof (N.pow_le_mono_r 3 _ _ ltac:(clear; lia) h8_add) as hpow.
  rewrite N.pow_add_r in hpow. change (3 ^ 4) with 81 in hpow.
  pose proof (pow3_pos (tower3 8 e)) as hpos.
  generalize (3 ^ tower3 8 e) (3 ^ tower3 8 (e + 1)) hpow hpos. clear. lia.
Qed.

Definition tierDummy (k : N) : N := (3 ^ 100) ^ k * tower3 9 4500.

Lemma tierOk_dummy : TierOk tierDummy.
Proof. exact tierOk_default. Qed.

Lemma tower3_9_gap_4000 : 3 ^ 100 * tower3 9 4000 <= tower3 9 4500.
Proof. exact (tower3_9_gap 100 ltac:(clear; lia)). Qed.

Lemma tower3_9_gap_3600 : 3 ^ 100 * tower3 9 3600 <= tower3 9 4500.
Proof.
  eapply N.le_trans; [| exact tower3_9_gap_4000].
  apply N.mul_le_mono_l. apply tower3_mono_e. clear. lia.
Qed.

Lemma mkEntryStart_evalWF : EvalStateWF 0 tierDummy (fun _ => 0) mkEntryStart rawStart.
Proof.
  unfold EvalStateWF, mkEntryStart, rawStart. cbn.
  split; [split; [lia | intros sid sd hlk; unfold lookupDef in hlk; rewrite dtLookupPos_empty in hlk; discriminate] |].
  split; [intros sid sd hlk; unfold lookupDef in hlk; rewrite dtLookupPos_empty in hlk; discriminate |].
  split; [intros sid m v hlk; unfold cacheLookup in hlk; rewrite cacheLookupAux_empty in hlk; discriminate |].
  split; [intros sid m v hlk; unfold cacheLookup in hlk; rewrite cacheLookupAux_empty in hlk; discriminate |].
  exists (@nil VTok). split; [reflexivity | repeat split; exact I].
Qed.

(* -------------------------------------------------------------------------- *)
(* 2D.2. Strict Entry & Exit State Checker Soundness                          *)
(* -------------------------------------------------------------------------- *)

Lemma checkUpperTower9_sound (T : N -> N) (hT : TierOk T) (capE xhh xeh xV : N)
    (hxHi : xV <= scaleVal T xhh xeh)
    (hok : (((xhh =? 9) && (xeh <=? capE)) || towerLeStrictRatio 9 capE xhh xeh 0) = true) :
  xV <= tower3 9 capE.
Proof.
  apply orb_true_iff in hok. destruct hok as [hdirect | hrat].
  - apply andb_true_iff in hdirect. destruct hdirect as [H9 Hle].
    apply N.eqb_eq in H9. apply N.leb_le in Hle. subst xhh.
    unfold scaleVal in hxHi. change (9 =? 11) with false in hxHi.
    exact (N.le_trans _ _ _ hxHi (tower3_mono_e 9 xeh capE Hle)).
  - pose proof (towerLeStrictRatio_sound T hT 9 capE xhh xeh 0 hrat) as hr.
    unfold scaleVal in hr. change (9 =? 11) with false in hr.
    change (3 ^ 0) with 1 in hr. rewrite N.mul_1_l in hr.
    exact (N.le_trans _ _ _ hxHi hr).
Qed.

Lemma checkEntryInvM5StateStrict_sound (origLimit : N) (T env : N -> N) (hT : TierOk T)
    (st : TowerSymState) (r : RawState)
    (hewf : EvalStateWF origLimit T env st r)
    (hchk : checkEntryInvM5StateStrict st = true) :
  exists x t0 t1 t2 t3 t4, r = mkM5Raw x t0 t1 t2 t3 t4 /\ InvM5 x t0 t1 t2 t3 t4.
Proof.
  destruct st as [h4 v e3 defs nsid cache done].
  destruct hewf as [hdefs [hdlt [hcache [hclt [ts [hr [ht [wft ltt]]]]]]]].
  cbn [ts_defs ts_nextSid ts_cache ts_head4 ts_v ts_e3] in *. subst r.
  destruct h4; [discriminate hchk |].
  destruct v as [| [| | xk] v1]; try discriminate hchk.
  destruct v1 as [| [| | ?] v2]; try discriminate hchk.
  destruct v2 as [| [| | z1] v3]; try discriminate hchk.
  destruct v3 as [| [| | ?] v4]; try discriminate hchk.
  destruct v4 as [| [| | z2] v5]; try discriminate hchk.
  destruct v5 as [| [| | ?] v6]; try discriminate hchk.
  destruct v6 as [| [| | ?] v7]; try discriminate hchk.
  destruct v7 as [| [| | bLast] v8]; try discriminate hchk.
  destruct v8 as [| [| | ?] v9]; try discriminate hchk.
  destruct v9 as [| [| | bPrev] rem]; try discriminate hchk.
  destruct e3; [| discriminate hchk].
  destruct ts as [| [| | xkV] r0]; cbn [EvalToks EvalTok] in ht; try tauto; destruct ht as [hxk ht].
  destruct r0 as [| [| | ?] r1]; cbn [EvalToks EvalTok] in ht; try tauto; destruct ht as [_ ht].
  destruct r1 as [| [| | z1V] r2]; cbn [EvalToks EvalTok] in ht; try tauto; destruct ht as [hz1 ht].
  destruct r2 as [| [| | ?] r3]; cbn [EvalToks EvalTok] in ht; try tauto; destruct ht as [_ ht].
  destruct r3 as [| [| | z2V] r4]; cbn [EvalToks EvalTok] in ht; try tauto; destruct ht as [hz2 ht].
  destruct r4 as [| [| | ?] r5]; cbn [EvalToks EvalTok] in ht; try tauto; destruct ht as [_ ht].
  destruct r5 as [| [| | ?] r6]; cbn [EvalToks EvalTok] in ht; try tauto; destruct ht as [_ ht].
  destruct r6 as [| [| | bLastV] r7]; cbn [EvalToks EvalTok] in ht; try tauto; destruct ht as [hbLast ht].
  destruct r7 as [| [| | ?] r8]; cbn [EvalToks EvalTok] in ht; try tauto; destruct ht as [_ ht].
  destruct r8 as [| [| | bPrevV] remV]; cbn [EvalToks EvalTok] in ht; try tauto; destruct ht as [hbPrev ht].
  destruct wft as [wfxk [_ [wfz1 [_ [wfz2 [_ [_ [wfbLast [_ [wfbPrev wfrem]]]]]]]]]].
  destruct ltt as [ltxk [_ [ltz1 [_ [ltz2 [_ [_ [ltbLast [_ [ltbPrev ltrem]]]]]]]]]].
  cbn [checkEntryInvM5StateStrict] in hchk.
  destruct (svIsEq z1 0 && svIsEq z2 0) eqn:Hz; [| discriminate hchk].
  cbn [negb] in hchk.
  apply andb_true_iff in Hz. destruct Hz as [Hz1 Hz2].
  pose proof (svIsEq_sound env z1 0 z1V Hz1 hz1) as hz1v.
  pose proof (svIsEq_sound env z2 0 z2V Hz2 hz2) as hz2v.
  subst z1V z2V.
  destruct (parseX3Tail rem []) as [rf |] eqn:Hpt; [| discriminate hchk].
  destruct rf as [| b0 [| b1 [| b2 [| ? ?]]]]; try discriminate hchk.
  unfold parseX3Tail in Hpt.
  destruct (parseX3TailAux_sound nsid env 200%nat rem remV [] [] [b0; b1; b2]
    ht wfrem ltrem (Forall2_nil _) (fun _ hm => match hm with end) Hpt)
    as [hnp [revFrontV [hrf_fa [hrf_wf hreb_tail]]]].
  inversion hrf_fa as [| ? t0V ? rf1 hb0 hr1]; subst.
  inversion hr1 as [| ? t1V ? rf2 hb1 hr2]; subst.
  inversion hr2 as [| ? t2V ? rf3 hb2 hr3]; subst.
  inversion hr3; subst; clear hrf_fa hr1 hr2 hr3.
  set (x := svAddNat xk 1) in *.
  set (b3 := svAddNat bPrev 1) in *.
  set (b4 := svAddNat bLast 1) in *.
  destruct (svAddNat_sound env xk xkV 1 hxk wfxk) as [hx_e hx_w].
  destruct (svAddNat_sound env bPrev bPrevV 1 hbPrev wfbPrev) as [hb3_e hb3_w].
  destruct (svAddNat_sound env bLast bLastV 1 hbLast wfbLast) as [hb4_e hb4_w].
  pose proof (proj1 (hrf_wf b0 (or_introl eq_refl))) as hb0_w.
  pose proof (proj1 (hrf_wf b1 (or_intror (or_introl eq_refl)))) as hb1_w.
  pose proof (proj1 (hrf_wf b2 (or_intror (or_intror (or_introl eq_refl))))) as hb2_w.
  destruct (svIvBounds defs x) as [[xhl xel xhh xeh] |] eqn:Hivx; [| discriminate hchk].
  destruct (svIvBounds defs b0) as [[h0l e0l h0h e0h] |] eqn:Hiv0; [| discriminate hchk].
  destruct (svIvBounds defs b1) as [[h1l e1l h1h e1h] |] eqn:Hiv1; [| discriminate hchk].
  destruct (svIvBounds defs b2) as [[h2l e2l h2h e2h] |] eqn:Hiv2; [| discriminate hchk].
  destruct (svIvBounds defs b3) as [[h3l e3l h3h e3h] |] eqn:Hiv3; [| discriminate hchk].
  destruct (svIvBounds defs b4) as [[h4l e4l h4h e4h] |] eqn:Hiv4; [| discriminate hchk].
  apply andb_true_iff in hchk; destruct hchk as [hchk he4].
  apply andb_true_iff in hchk; destruct hchk as [hchk hh4].
  apply andb_true_iff in hchk; destruct hchk as [hchk hg34].
  apply andb_true_iff in hchk; destruct hchk as [hchk hg23].
  apply andb_true_iff in hchk; destruct hchk as [hchk hg12].
  apply andb_true_iff in hchk; destruct hchk as [hchk hg01].
  apply andb_true_iff in hchk; destruct hchk as [hchk he0].
  apply andb_true_iff in hchk; destruct hchk as [hchk hh0].
  apply andb_true_iff in hchk; destruct hchk as [hgx hux].
  assert (hraw : REra false (VP20 xkV :: VD2 :: VP20 0 :: VD2 :: VP20 0 :: VZ0 :: VD2 :: VP20 bLastV :: VD2 :: VP20 bPrevV :: remV) true =
      mkM5Raw (xkV + 1) t0V t1V t2V (bPrevV + 1) (bLastV + 1)).
  { unfold mkM5Raw, rebuildX3State. f_equal.
    pose proof (hreb_tail (bPrevV + 1) (bLastV + 1)) as hrt.
    cbn [app] in hrt. rewrite hrt.
    cbn [rebuildX3TailAux].
    rewrite (optPushP20_succ_of_notHeadP20 bPrevV remV hnp).
    unfold optPushP20.
    replace (xkV + 1 =? 0) with false by (symmetry; apply N.eqb_neq; clear; lia).
    replace (bLastV + 1 =? 0) with false by (symmetry; apply N.eqb_neq; clear; lia).
    replace (xkV + 1 - 1) with xkV by (clear; lia).
    replace (bLastV + 1 - 1) with bLastV by (clear; lia).
    reflexivity. }
  exists (xkV + 1), t0V, t1V, t2V, (bPrevV + 1), (bLastV + 1).
  split; [exact hraw |].
  pose proof (svIsGe_sound origLimit T env hT defs nsid hdefs x 92170 (xkV + 1) hx_e hx_w hgx) as hx_lo.
  pose proof (svIvBounds_sound origLimit T env hT defs nsid hdefs x (xkV + 1) _ hx_e hx_w Hivx) as [_ hx_iv2].
  pose proof (svIvBounds_sound origLimit T env hT defs nsid hdefs b0 t0V _ hb0 hb0_w Hiv0) as [h0_iv1 h0_iv2].
  pose proof (svIvBounds_sound origLimit T env hT defs nsid hdefs b1 t1V _ hb1 hb1_w Hiv1) as [h1_iv1 h1_iv2].
  pose proof (svIvBounds_sound origLimit T env hT defs nsid hdefs b2 t2V _ hb2 hb2_w Hiv2) as [h2_iv1 h2_iv2].
  pose proof (svIvBounds_sound origLimit T env hT defs nsid hdefs b3 (bPrevV + 1) _ hb3_e hb3_w Hiv3) as [h3_iv1 h3_iv2].
  pose proof (svIvBounds_sound origLimit T env hT defs nsid hdefs b4 (bLastV + 1) _ hb4_e hb4_w Hiv4) as [h4_iv1 h4_iv2].
  cbn [iv_hl iv_el iv_hh iv_eh] in hx_iv2, h0_iv1, h0_iv2, h1_iv1, h1_iv2, h2_iv1, h2_iv2, h3_iv1, h3_iv2, h4_iv1, h4_iv2.
  pose proof (checkUpperTower9_sound T hT 4000 xhh xeh (xkV + 1) hx_iv2 hux) as hx_hi.
  apply N.eqb_eq in hh0. apply N.leb_le in he0. apply N.eqb_eq in hh4. apply N.leb_le in he4.
  subst h0l h4h.
  unfold scaleVal in h0_iv1, h4_iv2.
  change (9 =? 11) with false in h0_iv1. change (10 =? 11) with false in h4_iv2.
  assert (ht0_lo : tower3 9 4500 <= t0V) by exact (N.le_trans _ _ _ (tower3_mono_e 9 4500 e0l he0) h0_iv1).
  pose proof (towerLeStrictRatio_sound T hT h1l e1l h0h e0h 105 hg01) as hr01.
  pose proof (towerLeStrictRatio_sound T hT h2l e2l h1h e1h 105 hg12) as hr12.
  pose proof (towerLeStrictRatio_sound T hT h3l e3l h2h e2h 105 hg23) as hr23.
  pose proof (towerLeStrictRatio_sound T hT h4l e4l h3h e3h 105 hg34) as hr34.
  assert (hgap01 : 3 ^ 101 * t0V <= t1V)
    by exact (N.le_trans _ _ _ (N.mul_le_mono _ _ _ _ (N.pow_le_mono_r 3 101 105 ltac:(clear; lia) ltac:(clear; lia)) h0_iv2) (N.le_trans _ _ _ hr01 h1_iv1)).
  assert (hgap12 : 3 ^ 102 * t1V <= t2V)
    by exact (N.le_trans _ _ _ (N.mul_le_mono _ _ _ _ (N.pow_le_mono_r 3 102 105 ltac:(clear; lia) ltac:(clear; lia)) h1_iv2) (N.le_trans _ _ _ hr12 h2_iv1)).
  assert (hgap23 : 3 ^ 103 * t2V <= bPrevV + 1)
    by exact (N.le_trans _ _ _ (N.mul_le_mono _ _ _ _ (N.pow_le_mono_r 3 103 105 ltac:(clear; lia) ltac:(clear; lia)) h2_iv2) (N.le_trans _ _ _ hr23 h3_iv1)).
  assert (hgap34 : 3 ^ 104 * (bPrevV + 1) <= bLastV + 1)
    by exact (N.le_trans _ _ _ (N.mul_le_mono _ _ _ _ (N.pow_le_mono_r 3 104 105 ltac:(clear; lia) ltac:(clear; lia)) h3_iv2) (N.le_trans _ _ _ hr34 h4_iv1)).
  assert (ht4_ub : bLastV + 1 <= 3 ^ (t0V / 20)).
  { change 10 with (9 + 1) in h4_iv2. rewrite tower3_succ in h4_iv2.
    assert (h20 : 20 * tower3 9 e4h <= t0V).
    { pose proof (tower3_9_succ_mul20 e4h) as hm20.
      pose proof (tower3_mono_e 9 (e4h + 1) e0l he4) as hmo.
      generalize (tower3 9 e4h) (tower3 9 (e4h + 1)) (tower3 9 e0l) hm20 hmo h0_iv1. clear. lia. }
    assert (hdiv20 : tower3 9 e4h <= t0V / 20).
    { apply N.div_le_lower_bound; [clear; lia | exact h20]. }
    exact (N.le_trans _ _ _ h4_iv2 (N.pow_le_mono_r 3 _ _ ltac:(clear; lia) hdiv20)). }
  unfold InvM5.
  split; [exact hx_lo | split; [exact hx_hi | split; [exact ht0_lo | split; [exact hgap01 | split; [exact hgap12 | split; [exact hgap23 | split; [exact hgap34 | exact ht4_ub]]]]]]].
Qed.

Lemma splitOrigTerm_sum (env : N -> N) (origK : N) :
  forall ts ck restTs, splitOrigTerm origK ts = Some (ck, restTs) ->
    sumTerms env ts = (ck * Z.of_N (env origK) + sumTerms env restTs)%Z.
Proof.
  induction ts as [| [s k] rest IH]; intros ck restTs h; [discriminate h |].
  cbn [splitOrigTerm] in h.
  destruct (s =? origK) eqn:Hs.
  - apply N.eqb_eq in Hs. subst s. inversion h; subst; clear h. reflexivity.
  - destruct (splitOrigTerm origK rest) as [[ck' r'] |] eqn:Hrec; [| discriminate h].
    inversion h; subst; clear h.
    cbn [sumTerms]. rewrite (IH ck r' eq_refl). lia.
Qed.

Lemma Z_abs_N_add_le (a b : Z) : Z.abs_N (a + b)%Z <= Z.abs_N a + Z.abs_N b.
Proof. lia. Qed.

Lemma checkInterSmallTerms_sound (origLimit : N) (T env : N -> N) (hT : TierOk T)
    (defs : DefTable) (nextSid : N) (hdefs : DefsOk origLimit T env defs nextSid) :
  forall ts, checkInterSmallTerms defs 9 3550 ts = true ->
    3 ^ 10 * Z.abs_N (sumTerms env ts) <= listLenN ts * tower3 9 3550.
Proof.
  induction ts as [| [s k] rest IH]; intro h.
  - cbn [sumTerms Z.abs_N listLenN List.length]. rewrite N.mul_0_r. lia.
  - cbn [checkInterSmallTerms] in h.
    apply andb_true_iff in h. destruct h as [_ hmatch].
    destruct (lookupDef s defs) as [[[shl sel shh seh] v3 q x dxh] |] eqn:Hlk; [| discriminate hmatch].
    apply andb_true_iff in hmatch. destruct hmatch as [hterm hrest].
    pose proof (towerLeStrictRatio_sound T hT 9 3550 shh seh (log3Ceil (intNatAbs k) + 10) hterm) as hrat.
    unfold scaleVal in hrat. change (9 =? 11) with false in hrat.
    pose proof (proj1 (proj2 (proj2 (proj2 hdefs s _ Hlk)))) as hs_hi.
    cbn [sd_iv iv_hh iv_eh] in hs_hi.
    pose proof (log3Ceil_sound (Z.abs_N k)) as hk_le.
    assert (hpow : 3 ^ 10 * Z.abs_N k <= 3 ^ (log3Ceil (intNatAbs k) + 10)).
    { unfold intNatAbs. rewrite N.pow_add_r, N.mul_comm. apply N.mul_le_mono_r. exact hk_le. }
    assert (hterm_le : 3 ^ 10 * Z.abs_N (k * Z.of_N (env s))%Z <= tower3 9 3550).
    { rewrite Zabs2N.inj_mul, Zabs2N.id, N.mul_assoc.
      exact (N.le_trans _ _ _ (N.mul_le_mono _ _ _ _ hpow hs_hi) hrat). }
    pose proof (IH hrest) as ih.
    pose proof (Z_abs_N_add_le (k * Z.of_N (env s))%Z (sumTerms env rest)) as htri.
    cbn [sumTerms]. unfold listLenN in ih |- *. cbn [List.length].
    rewrite Nat2N.inj_succ.
    set (B := tower3 9 3550) in *; clearbody B. clear -hterm_le ih htri.
    assert (h1 : 3 ^ 10 * Z.abs_N (k * Z.of_N (env s) + sumTerms env rest)%Z <=
        3 ^ 10 * Z.abs_N (k * Z.of_N (env s))%Z + 3 ^ 10 * Z.abs_N (sumTerms env rest)) by nia.
    nia.
Qed.

Lemma checkDiagSlot_sound (origLimit : N) (T env : N -> N) (hT : TierOk T)
    (defs : DefTable) (nextSid : N) (hdefs : DefsOk origLimit T env defs nextSid)
    (origK : N) (allow39 : bool) (sv : SymVal) (val : N)
    (hev : evalSymVal env sv val)
    (hchk : checkDiagSlot defs origK allow39 sv = true) :
  exists cMult : N, (cMult = 1 \/ (allow39 = true /\ (cMult = 3 \/ cMult = 9))) /\
    val <= cMult * env origK + tower3 9 3600 /\
    cMult * env origK <= val + tower3 9 3600.
Proof.
  destruct sv as [? | den c ts lb]; [discriminate hchk |].
  cbn [checkDiagSlot] in hchk.
  destruct (den =? 0) eqn:Hd0; [discriminate hchk |].
  apply N.eqb_neq in Hd0.
  destruct (splitOrigTerm origK ts) as [[ck restTs] |] eqn:Hsp; [| discriminate hchk].
  apply andb_true_iff in hchk. destruct hchk as [hchk hrest_all].
  apply andb_true_iff in hchk. destruct hchk as [hcoeff hc_ok].
  apply andb_true_iff in hrest_all. destruct hrest_all as [hlen_den hrest_ok].
  apply andb_true_iff in hlen_den. destruct hlen_den as [hlen_b _].
  apply N.leb_le in hlen_b.
  assert (hcm : exists cMult : N,
      (cMult = 1 \/ (allow39 = true /\ (cMult = 3 \/ cMult = 9))) /\ ck = Z.of_N (cMult * den)).
  { unfold intEqB in hcoeff. apply orb_true_iff in hcoeff.
    destruct hcoeff as [h1 | h39].
    - apply Z.eqb_eq in h1. exists 1. split; [left; reflexivity | rewrite N.mul_1_l; exact h1].
    - apply andb_true_iff in h39. destruct h39 as [ha h39].
      apply orb_true_iff in h39. destruct h39 as [h3 | h9]; apply Z.eqb_eq in h3 || apply Z.eqb_eq in h9.
      + exists 3. split; [right; split; [exact ha | left; reflexivity] | exact h3].
      + exists 9. split; [right; split; [exact ha | right; reflexivity] | exact h9]. }
  destruct hcm as [cMult [hcm_ok hck_eq]].
  assert (hc_le : 3 ^ 10 * Z.abs_N c <= tower3 9 3550).
  { destruct (intIsZero c) eqn:Hcz.
    - unfold intIsZero in Hcz. apply Z.eqb_eq in Hcz. subst c. cbn [Z.abs_N]. rewrite N.mul_0_r. apply N.le_0_l.
    - pose proof (ivOfNat_sound T (intNatAbs c)) as hc_iv.
      destruct (ivOfNat (intNatAbs c)) as [chl cel chh ceh].
      cbn [iv_hh iv_eh] in hc_iv. destruct hc_iv as [_ [_ [_ hc_hi]]].
      pose proof (towerLeStrictRatio_sound T hT 9 3550 chh ceh 10 hc_ok) as hrat.
      unfold scaleVal in hrat. change (9 =? 11) with false in hrat.
      unfold intNatAbs in hc_hi.
      exact (N.le_trans _ _ _ (N.mul_le_mono_l _ _ (3 ^ 10) hc_hi) hrat). }
  pose proof (checkInterSmallTerms_sound origLimit T env hT defs nextSid hdefs restTs hrest_ok) as hrest_le.
  assert (herr_le : Z.abs_N (c + sumTerms env restTs)%Z <= tower3 9 3550).
  { pose proof (Z_abs_N_add_le c (sumTerms env restTs)) as htri.
    set (B := tower3 9 3550) in *; clearbody B. clear -hc_le hrest_le hlen_b htri.
    change (3 ^ 10) with 59049 in hc_le, hrest_le.
    assert (h81 : 59049 * Z.abs_N (c + sumTerms env restTs)%Z <= 81 * B) by nia.
    lia. }
  pose proof (splitOrigTerm_sum env origK ts ck restTs Hsp) as hsum_eq.
  destruct hev as [_ [_ heq_v]].
  rewrite hsum_eq, hck_eq in heq_v.
  assert (hdiff_eq : ((Z.of_N val - Z.of_N (cMult * env origK)) * Z.of_N den = c + sumTerms env restTs)%Z).
  { rewrite !N2Z.inj_mul in heq_v |- *. clear -heq_v. lia. }
  assert (habs_le : Z.abs_N (Z.of_N val - Z.of_N (cMult * env origK))%Z <= tower3 9 3600).
  { assert (h1 : Z.abs_N (Z.of_N val - Z.of_N (cMult * env origK))%Z * den <= tower3 9 3550).
    { rewrite <- (Zabs2N.id den) at 1. rewrite <- Zabs2N.inj_mul, hdiff_eq. exact herr_le. }
    assert (h2 : Z.abs_N (Z.of_N val - Z.of_N (cMult * env origK))%Z <= tower3 9 3550).
    { eapply N.le_trans; [| exact h1].
      rewrite <- (N.mul_1_r (Z.abs_N _)) at 1. apply N.mul_le_mono_l. clear -Hd0. lia. }
    exact (N.le_trans _ _ _ h2 (tower3_mono_e 9 3550 3600 ltac:(clear; lia))). }
  exists cMult. split; [exact hcm_ok |].
  set (B3600 := tower3 9 3600) in *; clearbody B3600. clear -habs_le. lia.
Qed.

Lemma checkM5ExitStateStrict_sound (T env : N -> N) (hT : TierOk T)
    (st : TowerSymState) (r : RawState)
    (hewf : EvalStateWF 5 T env st r)
    (hchk : checkM5ExitStateStrict st = true) :
  exists x' t0' t1' t2' t3' t4' c4,
    r = mkM5Raw x' t0' t1' t2' t3' t4' /\
    92170 <= x' /\ x' <= tower3 9 3600 /\
    (c4 = 1 \/ c4 = 3 \/ c4 = 9) /\
    t0' <= env 0 + tower3 9 3600 /\ env 0 <= t0' + tower3 9 3600 /\
    t1' <= env 1 + tower3 9 3600 /\ env 1 <= t1' + tower3 9 3600 /\
    t2' <= env 2 + tower3 9 3600 /\ env 2 <= t2' + tower3 9 3600 /\
    t3' <= env 3 + tower3 9 3600 /\ env 3 <= t3' + tower3 9 3600 /\
    t4' <= c4 * env 4 + tower3 9 3600 /\ c4 * env 4 <= t4' + tower3 9 3600.
Proof.
  destruct st as [h4 v e3 defs nsid cache done].
  destruct hewf as [hdefs [hdlt [hcache [hclt [ts [hr [ht [wft ltt]]]]]]]].
  cbn [ts_defs ts_nextSid ts_cache ts_head4 ts_v ts_e3] in *. subst r.
  destruct h4; [discriminate hchk |].
  destruct v as [| [| | xk] v1]; try discriminate hchk.
  destruct v1 as [| [| | ?] v2]; try discriminate hchk.
  destruct v2 as [| [| | z1] v3]; try discriminate hchk.
  destruct v3 as [| [| | ?] v4]; try discriminate hchk.
  destruct v4 as [| [| | z2] v5]; try discriminate hchk.
  destruct v5 as [| [| | ?] v6]; try discriminate hchk.
  destruct v6 as [| [| | ?] v7]; try discriminate hchk.
  destruct v7 as [| [| | bLast] v8]; try discriminate hchk.
  destruct v8 as [| [| | ?] v9]; try discriminate hchk.
  destruct v9 as [| [| | bPrev] rem]; try discriminate hchk.
  destruct e3; [| discriminate hchk].
  destruct done; [| discriminate hchk].
  destruct ts as [| [| | xkV] r0]; cbn [EvalToks EvalTok] in ht; try tauto; destruct ht as [hxk ht].
  destruct r0 as [| [| | ?] r1]; cbn [EvalToks EvalTok] in ht; try tauto; destruct ht as [_ ht].
  destruct r1 as [| [| | z1V] r2]; cbn [EvalToks EvalTok] in ht; try tauto; destruct ht as [hz1 ht].
  destruct r2 as [| [| | ?] r3]; cbn [EvalToks EvalTok] in ht; try tauto; destruct ht as [_ ht].
  destruct r3 as [| [| | z2V] r4]; cbn [EvalToks EvalTok] in ht; try tauto; destruct ht as [hz2 ht].
  destruct r4 as [| [| | ?] r5]; cbn [EvalToks EvalTok] in ht; try tauto; destruct ht as [_ ht].
  destruct r5 as [| [| | ?] r6]; cbn [EvalToks EvalTok] in ht; try tauto; destruct ht as [_ ht].
  destruct r6 as [| [| | bLastV] r7]; cbn [EvalToks EvalTok] in ht; try tauto; destruct ht as [hbLast ht].
  destruct r7 as [| [| | ?] r8]; cbn [EvalToks EvalTok] in ht; try tauto; destruct ht as [_ ht].
  destruct r8 as [| [| | bPrevV] remV]; cbn [EvalToks EvalTok] in ht; try tauto; destruct ht as [hbPrev ht].
  destruct wft as [wfxk [_ [wfz1 [_ [wfz2 [_ [_ [wfbLast [_ [wfbPrev wfrem]]]]]]]]]].
  destruct ltt as [ltxk [_ [ltz1 [_ [ltz2 [_ [_ [ltbLast [_ [ltbPrev ltrem]]]]]]]]]].
  cbn [checkM5ExitStateStrict] in hchk.
  destruct (svIsEq z1 0 && svIsEq z2 0) eqn:Hz; [| discriminate hchk].
  cbn [negb] in hchk.
  apply andb_true_iff in Hz. destruct Hz as [Hz1 Hz2].
  pose proof (svIsEq_sound env z1 0 z1V Hz1 hz1) as hz1v.
  pose proof (svIsEq_sound env z2 0 z2V Hz2 hz2) as hz2v.
  subst z1V z2V.
  destruct (parseX3Tail rem []) as [rf |] eqn:Hpt; [| discriminate hchk].
  destruct rf as [| b0 [| b1 [| b2 [| ? ?]]]]; try discriminate hchk.
  unfold parseX3Tail in Hpt.
  destruct (parseX3TailAux_sound nsid env 200%nat rem remV [] [] [b0; b1; b2]
    ht wfrem ltrem (Forall2_nil _) (fun _ hm => match hm with end) Hpt)
    as [hnp [revFrontV [hrf_fa [_ hreb_tail]]]].
  inversion hrf_fa as [| ? t0V ? rf1 hb0 hr1]; subst.
  inversion hr1 as [| ? t1V ? rf2 hb1 hr2]; subst.
  inversion hr2 as [| ? t2V ? rf3 hb2 hr3]; subst.
  inversion hr3; subst; clear hrf_fa hr1 hr2 hr3.
  set (x := svAddNat xk 1) in *.
  set (b3 := svAddNat bPrev 1) in *.
  set (b4 := svAddNat bLast 1) in *.
  destruct (svAddNat_sound env xk xkV 1 hxk wfxk) as [hx_e hx_w].
  destruct (svAddNat_sound env bPrev bPrevV 1 hbPrev wfbPrev) as [hb3_e _].
  destruct (svAddNat_sound env bLast bLastV 1 hbLast wfbLast) as [hb4_e _].
  apply andb_true_iff in hchk; destruct hchk as [hchk hd4].
  apply andb_true_iff in hchk; destruct hchk as [hchk hd3].
  apply andb_true_iff in hchk; destruct hchk as [hchk hd2].
  apply andb_true_iff in hchk; destruct hchk as [hchk hd1].
  apply andb_true_iff in hchk; destruct hchk as [hchk hd0].
  apply andb_true_iff in hchk; destruct hchk as [hgx hux].
  destruct (svIvBounds defs x) as [[xhl xel xhh xeh] |] eqn:Hivx; [| discriminate hux].
  pose proof (svIsGe_sound 5 T env hT defs nsid hdefs x 92170 (xkV + 1) hx_e hx_w hgx) as hx_lo.
  pose proof (svIvBounds_sound 5 T env hT defs nsid hdefs x (xkV + 1) _ hx_e hx_w Hivx) as [_ hx_iv2].
  cbn [iv_hh iv_eh] in hx_iv2.
  pose proof (checkUpperTower9_sound T hT 3600 xhh xeh (xkV + 1) hx_iv2 hux) as hx_hi.
  destruct (checkDiagSlot_sound 5 T env hT defs nsid hdefs 0 false b0 t0V hb0 hd0) as [c0 [hc0 [h0a h0b]]].
  destruct (checkDiagSlot_sound 5 T env hT defs nsid hdefs 1 false b1 t1V hb1 hd1) as [c1 [hc1 [h1a h1b]]].
  destruct (checkDiagSlot_sound 5 T env hT defs nsid hdefs 2 false b2 t2V hb2 hd2) as [c2 [hc2 [h2a h2b]]].
  destruct (checkDiagSlot_sound 5 T env hT defs nsid hdefs 3 false b3 (bPrevV + 1) hb3_e hd3) as [c3 [hc3 [h3a h3b]]].
  destruct (checkDiagSlot_sound 5 T env hT defs nsid hdefs 4 true b4 (bLastV + 1) hb4_e hd4) as [c4 [hc4 [h4a h4b]]].
  destruct hc0 as [-> | [hf _]]; [| discriminate hf].
  destruct hc1 as [-> | [hf _]]; [| discriminate hf].
  destruct hc2 as [-> | [hf _]]; [| discriminate hf].
  destruct hc3 as [-> | [hf _]]; [| discriminate hf].
  rewrite !N.mul_1_l in h0a, h0b, h1a, h1b, h2a, h2b, h3a, h3b.
  assert (hc4' : c4 = 1 \/ c4 = 3 \/ c4 = 9) by (destruct hc4 as [-> | [_ h]]; [left; reflexivity | right; exact h]).
  assert (hraw : REra false (VP20 xkV :: VD2 :: VP20 0 :: VD2 :: VP20 0 :: VZ0 :: VD2 :: VP20 bLastV :: VD2 :: VP20 bPrevV :: remV) true =
      mkM5Raw (xkV + 1) t0V t1V t2V (bPrevV + 1) (bLastV + 1)).
  { unfold mkM5Raw, rebuildX3State. f_equal.
    pose proof (hreb_tail (bPrevV + 1) (bLastV + 1)) as hrt.
    cbn [app] in hrt. rewrite hrt.
    cbn [rebuildX3TailAux].
    rewrite (optPushP20_succ_of_notHeadP20 bPrevV remV hnp).
    unfold optPushP20.
    replace (xkV + 1 =? 0) with false by (symmetry; apply N.eqb_neq; clear; lia).
    replace (bLastV + 1 =? 0) with false by (symmetry; apply N.eqb_neq; clear; lia).
    replace (xkV + 1 - 1) with xkV by (clear; lia).
    replace (bLastV + 1 - 1) with bLastV by (clear; lia).
    reflexivity. }
  exists (xkV + 1), t0V, t1V, t2V, (bPrevV + 1), (bLastV + 1). exists c4.
  repeat split; assumption.
Qed.

(* -------------------------------------------------------------------------- *)
(* 2D.3. `mkM5Init_evalWF` and M5 Super-Cycle Arithmetic                      *)
(* -------------------------------------------------------------------------- *)

Lemma mkM5Init_evalWF (Z : N -> N) (hZ : TierOk Z) (rVal : N) :
  EvalStateWF 5 Z Z (mkM5Init rVal) (mkM5Raw (Z 4) rVal (Z 0) (Z 1) (Z 2) (Z 3)).
Proof.
  destruct hZ as [hZ0 [hZ01 [hZ12 [hZ23 hZ34]]]].
  pose proof (pow3_pos 100) as h3p.
  assert (hhuge0 : hugeLb <= Z 0) by exact (N.le_trans _ _ _ tower3_9_4500_ge_hugeLb hZ0).
  assert (hhuge1 : hugeLb <= Z 1) by (eapply N.le_trans; [exact hhuge0 | eapply N.le_trans; [rewrite <- (N.mul_1_l (Z 0)) at 1; apply N.mul_le_mono_r; exact h3p | exact hZ01]]).
  assert (hhuge2 : hugeLb <= Z 2) by (eapply N.le_trans; [exact hhuge1 | eapply N.le_trans; [rewrite <- (N.mul_1_l (Z 1)) at 1; apply N.mul_le_mono_r; exact h3p | exact hZ12]]).
  assert (hhuge3 : hugeLb <= Z 3) by (eapply N.le_trans; [exact hhuge2 | eapply N.le_trans; [rewrite <- (N.mul_1_l (Z 2)) at 1; apply N.mul_le_mono_r; exact h3p | exact hZ23]]).
  assert (hhuge4 : hugeLb <= Z 4) by (eapply N.le_trans; [exact hhuge3 | eapply N.le_trans; [rewrite <- (N.mul_1_l (Z 3)) at 1; apply N.mul_le_mono_r; exact h3p | exact hZ34]]).
  assert (hhuge1' : 1 <= hugeLb) by (clear; unfold hugeLb; lia).
  assert (hdefs : DefsOk 5 Z Z (ts_defs (mkM5Init rVal)) 5).
  { split; [clear; lia | intros sid sd hlk].
    unfold mkM5Init in hlk. cbn [ts_defs] in hlk.
    destruct (N.eq_dec sid 4) as [-> | h4].
    - rewrite lookupDef_insertDef_eq in hlk. inversion hlk; subst sd; clear hlk.
      cbn [sd_iv iv_hl iv_el iv_hh iv_eh].
      split; [clear; lia | split; [apply N.le_refl | split; [apply N.le_refl | intro h; clear -h; lia]]].
    - rewrite lookupDef_insertDef_ne in hlk by exact h4.
      destruct (N.eq_dec sid 3) as [-> | h3].
      + rewrite lookupDef_insertDef_eq in hlk. inversion hlk; subst sd; clear hlk.
        cbn [sd_iv iv_hl iv_el iv_hh iv_eh].
        split; [clear; lia | split; [apply N.le_refl | split; [apply N.le_refl | intro h; clear -h; lia]]].
      + rewrite lookupDef_insertDef_ne in hlk by exact h3.
        destruct (N.eq_dec sid 2) as [-> | h2].
        * rewrite lookupDef_insertDef_eq in hlk. inversion hlk; subst sd; clear hlk.
          cbn [sd_iv iv_hl iv_el iv_hh iv_eh].
          split; [clear; lia | split; [apply N.le_refl | split; [apply N.le_refl | intro h; clear -h; lia]]].
        * rewrite lookupDef_insertDef_ne in hlk by exact h2.
          destruct (N.eq_dec sid 1) as [-> | h1].
          -- rewrite lookupDef_insertDef_eq in hlk. inversion hlk; subst sd; clear hlk.
             cbn [sd_iv iv_hl iv_el iv_hh iv_eh].
             split; [clear; lia | split; [apply N.le_refl | split; [apply N.le_refl | intro h; clear -h; lia]]].
          -- rewrite lookupDef_insertDef_ne in hlk by exact h1.
             destruct (N.eq_dec sid 0) as [-> | h0].
             ++ rewrite lookupDef_insertDef_eq in hlk. inversion hlk; subst sd; clear hlk.
                cbn [sd_iv iv_hl iv_el iv_hh iv_eh].
                split; [clear; lia | split; [apply N.le_refl | split; [apply N.le_refl | intro h; clear -h; lia]]].
             ++ rewrite lookupDef_insertDef_ne in hlk by exact h0.
                unfold lookupDef in hlk. rewrite dtLookupPos_empty in hlk. discriminate hlk. }
  assert (hdlt : DefsLt 5 (ts_defs (mkM5Init rVal))).
  { intros sid sd hlk.
    unfold mkM5Init in hlk. cbn [ts_defs] in hlk.
    destruct (N.eq_dec sid 4) as [-> | h4];
      [rewrite lookupDef_insertDef_eq in hlk; inversion hlk; subst sd; repeat split; first [clear; lia | exact I] | rewrite lookupDef_insertDef_ne in hlk by exact h4].
    destruct (N.eq_dec sid 3) as [-> | h3];
      [rewrite lookupDef_insertDef_eq in hlk; inversion hlk; subst sd; repeat split; first [clear; lia | exact I] | rewrite lookupDef_insertDef_ne in hlk by exact h3].
    destruct (N.eq_dec sid 2) as [-> | h2];
      [rewrite lookupDef_insertDef_eq in hlk; inversion hlk; subst sd; repeat split; first [clear; lia | exact I] | rewrite lookupDef_insertDef_ne in hlk by exact h2].
    destruct (N.eq_dec sid 1) as [-> | h1];
      [rewrite lookupDef_insertDef_eq in hlk; inversion hlk; subst sd; repeat split; first [clear; lia | exact I] | rewrite lookupDef_insertDef_ne in hlk by exact h1].
    destruct (N.eq_dec sid 0) as [-> | h0];
      [rewrite lookupDef_insertDef_eq in hlk; inversion hlk; subst sd; repeat split; first [clear; lia | exact I] | rewrite lookupDef_insertDef_ne in hlk by exact h0].
    unfold lookupDef in hlk. rewrite dtLookupPos_empty in hlk. discriminate hlk. }
  assert (hzk : forall k, k < 5 -> hugeLb <= Z k ->
      evalSymVal Z (SVSym 1 0%Z [(k, 1%Z)] hugeLb) (Z k) /\
      SymValWF (SVSym 1 0%Z [(k, 1%Z)] hugeLb) /\
      SymValLt 5 (SVSym 1 0%Z [(k, 1%Z)] hugeLb)).
  { intros k hk hbk.
    split; [split; [clear; lia | split; [exact hbk | cbn [sumTerms]; clear; lia]]
      | split; [cbn [SymValWF SortedKeys]; split; [intros ? [] | exact I]
        | intros p [<- | []]; exact hk]]. }
  destruct (hzk 0 ltac:(clear; lia) hhuge0) as [hz0e [hz0w hz0l]].
  destruct (hzk 1 ltac:(clear; lia) hhuge1) as [hz1e [hz1w hz1l]].
  destruct (hzk 2 ltac:(clear; lia) hhuge2) as [hz2e [hz2w hz2l]].
  destruct (hzk 3 ltac:(clear; lia) hhuge3) as [hz3e [hz3w hz3l]].
  destruct (hzk 4 ltac:(clear; lia) hhuge4) as [hz4e [hz4w hz4l]].
  assert (hfa : Forall2 (evalSymVal Z)
      [SVConc rVal; SVSym 1 0%Z [(0, 1%Z)] hugeLb; SVSym 1 0%Z [(1, 1%Z)] hugeLb;
       SVSym 1 0%Z [(2, 1%Z)] hugeLb; SVSym 1 0%Z [(3, 1%Z)] hugeLb]
      [rVal; Z 0; Z 1; Z 2; Z 3]).
  { constructor; [reflexivity | constructor; [exact hz0e | constructor; [exact hz1e | constructor; [exact hz2e | constructor; [exact hz3e | constructor]]]]]. }
  assert (hall_wf : forall a, In a [SVConc rVal; SVSym 1 0%Z [(0, 1%Z)] hugeLb; SVSym 1 0%Z [(1, 1%Z)] hugeLb;
      SVSym 1 0%Z [(2, 1%Z)] hugeLb; SVSym 1 0%Z [(3, 1%Z)] hugeLb] -> SymValWF a /\ SymValLt 5 a).
  { intros a [<- | [<- | [<- | [<- | [<- | []]]]]];
      first [split; exact I | split; assumption]. }
  assert (hall_ge : forall a, In a [SVConc rVal; SVSym 1 0%Z [(0, 1%Z)] hugeLb; SVSym 1 0%Z [(1, 1%Z)] hugeLb;
      SVSym 1 0%Z [(2, 1%Z)] hugeLb; SVSym 1 0%Z [(3, 1%Z)] hugeLb] ->
      forall d c t l, a = SVSym d c t l -> 1 <= l).
  { intros a [<- | [<- | [<- | [<- | [<- | []]]]]] d c t l heq;
      try discriminate heq; inversion heq; subst l; exact hhuge1'. }
  destruct (rebuildX3_sound (n := 5) hz4e hz4w hz4l (N.le_trans _ _ _ hhuge1' hhuge4) hfa hall_wf hall_ge ltac:(discriminate))
    as [he [hw hl]].
  unfold EvalStateWF. cbn [ts_nextSid ts_cache ts_head4 ts_e3].
  split; [exact hdefs | split; [exact hdlt | split; [intros sid m v hlk; unfold cacheLookup in hlk; rewrite cacheLookupAux_empty in hlk; discriminate | split; [intros sid m v hlk; unfold cacheLookup in hlk; rewrite cacheLookupAux_empty in hlk; discriminate |]]]].
  exists (rebuildX3State (Z 4) [rVal; Z 0; Z 1; Z 2; Z 3]).
  split; [reflexivity | split; [exact he | split; [exact hw | exact hl]]].
Qed.

Lemma invM5_tierOk_arith (P100 T4500 r0 t0 t1 t2 t3 t4 Z0 Z1 Z2 Z3 Z4 : N)
    (hP : 1000 <= P100) (ht0 : T4500 <= t0) (hr : 15 * r0 <= t0)
    (h01 : 3 * P100 * t0 <= t1) (h12 : 9 * P100 * t1 <= t2)
    (h23 : 27 * P100 * t2 <= t3) (h34 : 81 * P100 * t3 <= t4)
    (hZ4 : 59049 * P100 * t4 <= Z4)
    (hZ0 : Z0 + 60 * r0 = t1) (hZ1 : Z1 + 240 * r0 = t2)
    (hZ2 : Z2 + 960 * r0 = t3) (hZ3 : Z3 + 3840 * r0 = t4) :
  T4500 <= Z0 /\ P100 * Z0 <= Z1 /\ P100 * Z1 <= Z2 /\ P100 * Z2 <= Z3 /\ P100 * Z3 <= Z4.
Proof.
  assert (hp0 : 1000 * t0 <= P100 * t0) by (apply N.mul_le_mono_r; exact hP).
  assert (hp1 : 1000 * t1 <= P100 * t1) by (apply N.mul_le_mono_r; exact hP).
  assert (hp2 : 1000 * t2 <= P100 * t2) by (apply N.mul_le_mono_r; exact hP).
  assert (hp3 : 1000 * t3 <= P100 * t3) by (apply N.mul_le_mono_r; exact hP).
  assert (h01' : 3 * (P100 * t0) <= t1) by (rewrite N.mul_assoc; exact h01).
  assert (h12' : 9 * (P100 * t1) <= t2) by (rewrite N.mul_assoc; exact h12).
  assert (h23' : 27 * (P100 * t2) <= t3) by (rewrite N.mul_assoc; exact h23).
  assert (h34' : 81 * (P100 * t3) <= t4) by (rewrite N.mul_assoc; exact h34).
  assert (hZ4' : 59049 * (P100 * t4) <= Z4) by (rewrite N.mul_assoc; exact hZ4).
  assert (hz0_le : P100 * Z0 <= P100 * t1) by (apply N.mul_le_mono_l; lia).
  assert (hz1_le : P100 * Z1 <= P100 * t2) by (apply N.mul_le_mono_l; lia).
  assert (hz2_le : P100 * Z2 <= P100 * t3) by (apply N.mul_le_mono_l; lia).
  assert (hz3_le : P100 * Z3 <= P100 * t4) by (apply N.mul_le_mono_l; lia).
  lia.
Qed.

Lemma invM5_next_arith (P100 T4500 D r0 t0 t1 t2 t3 t4 Z0 Z1 Z2 Z3 Z4 t0' t1' t2' t3' t4' c4 : N)
    (hP : 1000 <= P100) (ht0 : T4500 <= t0) (hr : 15 * r0 <= t0)
    (h01 : 3 * P100 * t0 <= t1) (h12 : 9 * P100 * t1 <= t2)
    (h23 : 27 * P100 * t2 <= t3) (h34 : 81 * P100 * t3 <= t4)
    (hZ4 : 59049 * P100 * t4 <= Z4) (hD : P100 * D <= t0) (hc4 : 1 <= c4)
    (hZ0 : Z0 + 60 * r0 = t1) (hZ1 : Z1 + 240 * r0 = t2)
    (hZ2 : Z2 + 960 * r0 = t3) (hZ3 : Z3 + 3840 * r0 = t4)
    (ht0'a : t0' <= Z0 + D) (ht0'b : Z0 <= t0' + D)
    (ht1'a : t1' <= Z1 + D) (ht1'b : Z1 <= t1' + D)
    (ht2'a : t2' <= Z2 + D) (ht2'b : Z2 <= t2' + D)
    (ht3'a : t3' <= Z3 + D) (ht3'b : Z3 <= t3' + D)
    (ht4'b : c4 * Z4 <= t4' + D) :
  T4500 <= t0' /\ 100 * t0 <= t0' /\
  3 * P100 * t0' <= t1' /\ 9 * P100 * t1' <= t2' /\ 27 * P100 * t2' <= t3' /\ 81 * P100 * t3' <= t4'.
Proof.
  assert (hZ4_le : Z4 <= c4 * Z4) by (rewrite <- (N.mul_1_l Z4) at 1; apply N.mul_le_mono_r; exact hc4).
  assert (hpD : 1000 * D <= P100 * D) by (apply N.mul_le_mono_r; exact hP).
  assert (hp0 : 1000 * t0 <= P100 * t0) by (apply N.mul_le_mono_r; exact hP).
  assert (hp1 : 1000 * t1 <= P100 * t1) by (apply N.mul_le_mono_r; exact hP).
  assert (hp2 : 1000 * t2 <= P100 * t2) by (apply N.mul_le_mono_r; exact hP).
  assert (hp3 : 1000 * t3 <= P100 * t3) by (apply N.mul_le_mono_r; exact hP).
  assert (hp4 : 1000 * t4 <= P100 * t4) by (apply N.mul_le_mono_r; exact hP).
  assert (h01' : 3 * (P100 * t0) <= t1) by (rewrite N.mul_assoc; exact h01).
  assert (h12' : 9 * (P100 * t1) <= t2) by (rewrite N.mul_assoc; exact h12).
  assert (h23' : 27 * (P100 * t2) <= t3) by (rewrite N.mul_assoc; exact h23).
  assert (h34' : 81 * (P100 * t3) <= t4) by (rewrite N.mul_assoc; exact h34).
  assert (hZ4' : 59049 * (P100 * t4) <= Z4) by (rewrite N.mul_assoc; exact hZ4).
  assert (hpt0' : P100 * t0' <= P100 * t1 + P100 * D) by (rewrite <- N.mul_add_distr_l; apply N.mul_le_mono_l; lia).
  assert (hpt1' : P100 * t1' <= P100 * t2 + P100 * D) by (rewrite <- N.mul_add_distr_l; apply N.mul_le_mono_l; lia).
  assert (hpt2' : P100 * t2' <= P100 * t3 + P100 * D) by (rewrite <- N.mul_add_distr_l; apply N.mul_le_mono_l; lia).
  assert (hpt3' : P100 * t3' <= P100 * t4 + P100 * D) by (rewrite <- N.mul_add_distr_l; apply N.mul_le_mono_l; lia).
  repeat split; try rewrite <- !N.mul_assoc; lia.
Qed.

Lemma invM5_z4_arith (t0 x dxh5 r0 t4 : N)
    (hx : 2 <= x) (hr0_gap : t0 / 20 + 110 <= r0) (ht4_ub : t4 <= 3 ^ (t0 / 20)) :
  59049 * 3 ^ 100 * t4 <= 3 ^ r0 * (x + dxh5) - dxh5.
Proof.
  assert (h3p110 : 3 ^ 110 = 59049 * 3 ^ 100).
  { change 110 with (10 + 100). rewrite N.pow_add_r. change (3 ^ 10) with 59049. reflexivity. }
  rewrite <- h3p110.
  assert (hpow : 3 ^ 110 * 3 ^ (t0 / 20) <= 3 ^ r0).
  { rewrite <- N.pow_add_r. apply N.pow_le_mono_r; [clear; lia | clear -hr0_gap; lia]. }
  assert (h1 : 3 ^ 110 * t4 <= 3 ^ r0) by exact (N.le_trans _ _ _ (N.mul_le_mono_l _ _ _ ht4_ub) hpow).
  pose proof (pow3_pos r0) as h3r1.
  set (P3r := 3 ^ r0) in *; clearbody P3r.
  clear -hx h1 h3r1. nia.
Qed.

Lemma invM5_ub_arith (T4000 D dxh5 x t0 t0' r0 Z4 t4' c4 : N)
    (hx_hi : x <= T4000) (hdxh5_le : dxh5 <= T4000) (h18 : 18 * T4000 <= t0)
    (hD_le_t0 : D <= t0) (hr0_le : r0 <= t0) (hZ4_le : Z4 <= 3 ^ r0 * (x + dxh5))
    (hc4_le9 : c4 <= 9) (ht4'a : t4' <= c4 * Z4 + D) (ht0'_100 : 100 * t0 <= t0') (ht0_pos : 1 <= t0) :
  t4' <= 3 ^ (t0' / 20).
Proof.
  assert (hlin : 9 * (x + dxh5) <= t0) by lia.
  assert (hlin_pow : 9 * (x + dxh5) <= 3 ^ t0) by exact (N.le_trans _ _ _ hlin (le_pow3 t0)).
  assert (hD_pow : D <= 3 ^ t0) by exact (N.le_trans _ _ _ hD_le_t0 (le_pow3 t0)).
  assert (h3r_le : 3 ^ r0 <= 3 ^ t0) by (apply N.pow_le_mono_r; [clear; lia | exact hr0_le]).
  assert (hterm1 : c4 * Z4 <= 3 ^ t0 * 3 ^ t0).
  { eapply N.le_trans; [apply N.mul_le_mono; [exact hc4_le9 | exact hZ4_le] |].
    replace (9 * (3 ^ r0 * (x + dxh5))) with (3 ^ r0 * (9 * (x + dxh5))) by lia.
    apply N.mul_le_mono; [exact h3r_le | exact hlin_pow]. }
  pose proof (pow3_pos t0) as hpos3.
  assert (hsum : t4' <= 3 ^ (2 * t0 + 1)).
  { assert (h2t : 3 ^ (2 * t0 + 1) = 3 * (3 ^ t0 * 3 ^ t0)).
    { rewrite N.pow_add_r, N.pow_1_r. replace (2 * t0) with (t0 + t0) by lia.
      rewrite N.pow_add_r. lia. }
    assert (hD_sq : D <= 3 ^ t0 * 3 ^ t0) by nia.
    rewrite h2t. lia. }
  assert (hexp : 2 * t0 + 1 <= t0' / 20).
  { apply N.div_le_lower_bound; [clear; lia | lia]. }
  exact (N.le_trans _ _ _ hsum (N.pow_le_mono_r 3 _ _ ltac:(clear; lia) hexp)).
Qed.

Lemma invM5_dxh5_eq : x3Dxh (x3Pow4Half 5) = 14288527.
Proof. vm_compute. reflexivity. Qed.

Lemma invM5_3p100_ge : 1000 <= 3 ^ 100.
Proof. apply N.leb_le. vm_compute. reflexivity. Qed.

Lemma invM5_3p101 : 3 ^ 101 = 3 * 3 ^ 100.
Proof. change 101 with (1 + 100). rewrite N.pow_add_r. reflexivity. Qed.

Lemma invM5_3p102 : 3 ^ 102 = 9 * 3 ^ 100.
Proof. change 102 with (2 + 100). rewrite N.pow_add_r. reflexivity. Qed.

Lemma invM5_3p103 : 3 ^ 103 = 27 * 3 ^ 100.
Proof. change 103 with (3 + 100). rewrite N.pow_add_r. reflexivity. Qed.

Lemma invM5_3p104 : 3 ^ 104 = 81 * 3 ^ 100.
Proof. change 104 with (4 + 100). rewrite N.pow_add_r. reflexivity. Qed.

Definition mkTier5 (z0 z1 z2 z3 z4 : N) (k : N) : N :=
  if k =? 0 then z0
  else if k =? 1 then z1
  else if k =? 2 then z2
  else if k =? 3 then z3
  else z4.

Lemma invM5_divmod_aux (t0 : N) (ht0 : 1000000 <= t0) :
  let r0 := (t0 - 3) / 15 in
  let rVal := (t0 - 3) mod 15 + 3 in
  1 <= r0 /\ 3 <= rVal /\ rVal <= 17 /\ 15 * r0 + rVal = t0 /\ t0 / 20 + 110 <= r0.
Proof.
  intros r0 rVal.
  pose proof (N.div_mod (t0 - 3) 15 ltac:(lia)) as hdm.
  pose proof (N.mod_lt (t0 - 3) 15 ltac:(lia)) as hml.
  pose proof (N.div_mod t0 20 ltac:(lia)) as hdm20.
  pose proof (N.mod_lt t0 20 ltac:(lia)) as hml20.
  unfold r0, rVal. lia.
Qed.

Lemma invM5_sub_guards (t0 t1 t2 t3 t4 r0 rVal : N)
    (ht0 : 1000000 <= t0) (hr0_eq : 15 * r0 + rVal = t0) (hrVal_lo : 3 <= rVal)
    (h3000 : 3000 * t0 <= t1) (h9000 : 9000 * t1 <= t2)
    (h27000 : 27000 * t2 <= t3) (h81000 : 81000 * t3 <= t4) :
  60 * r0 + 3 <= t1 /\ 240 * r0 + 3 <= t2 /\ 960 * r0 + 3 <= t3 /\ 3840 * r0 + 3 <= t4 /\
  (forall i : nat, (i < List.length [t0; t1; t2; t3; t4])%nat ->
    15 * r0 * 4 ^ N.of_nat i + 3 <= nth i [t0; t1; t2; t3; t4] 0) /\
  subX3Rev (15 * r0) [t0; t1; t2; t3; t4] = [rVal; t1 - 60 * r0; t2 - 240 * r0; t3 - 960 * r0; t4 - 3840 * r0].
Proof.
  split; [lia | split; [lia | split; [lia | split; [lia | split]]]].
  - intros i hi. cbn [List.length] in hi.
    destruct i as [| [| [| [| [| ?]]]]]; [| | | | | lia];
      cbn [nth N.of_nat]; change (4 ^ 0) with 1; change (4 ^ 1) with 4;
      change (4 ^ 2) with 16; change (4 ^ 3) with 64; change (4 ^ 4) with 256; lia.
  - cbn [subX3Rev].
    replace (t0 - 15 * r0) with rVal by lia.
    replace (4 * (15 * r0)) with (60 * r0) by lia.
    replace (4 * (60 * r0)) with (240 * r0) by lia.
    replace (4 * (240 * r0)) with (960 * r0) by lia.
    replace (4 * (960 * r0)) with (3840 * r0) by lia.
    reflexivity.
Qed.

Lemma invM5_step_phase1 (x t0 t1 t2 t3 t4 D5 : N)
    (hD5 : x3Dxh (x3Pow4Half 5) = D5) (hinv : InvM5 x t0 t1 t2 t3 t4) :
  exists (r0 rVal : N) (Z : N -> N),
    3 <= rVal /\ rVal <= 17 /\ 15 * r0 + rVal = t0 /\ 1000000 <= t0 /\
    59049 * 3 ^ 100 * t4 <= Z 4 /\ Z 4 <= 3 ^ r0 * (x + D5) /\
    Z 0 + 60 * r0 = t1 /\ Z 1 + 240 * r0 = t2 /\ Z 2 + 960 * r0 = t3 /\ Z 3 + 3840 * r0 = t4 /\
    TierOk Z /\
    encodeRaw (mkM5Raw x t0 t1 t2 t3 t4) -[ tm ]->+
      encodeRaw (mkM5Raw (Z 4) rVal (Z 0) (Z 1) (Z 2) (Z 3)).
Proof.
  set (r0 := (t0 - 3) / 15).
  set (rVal := (t0 - 3) mod 15 + 3).
  set (Z0 := t1 - 60 * r0).
  set (Z1 := t2 - 240 * r0).
  set (Z2 := t3 - 960 * r0).
  set (Z3 := t4 - 3840 * r0).
  set (Z4 := 3 ^ r0 * (x + D5) - D5).
  set (Z := mkTier5 Z0 Z1 Z2 Z3 Z4).
  destruct hinv as [hx_lo [_ [ht0_lo [h01 [h12 [h23 [h34 ht4_ub]]]]]]].
  assert (ht0_big : 1000000 <= t0).
  { assert (h1m : 1000000 <= bigLb) by (clear; unfold bigLb; lia).
    exact (N.le_trans _ _ _ h1m (N.le_trans _ _ _ tower3_9_4500_ge_bigLb ht0_lo)). }
  destruct (invM5_divmod_aux t0 ht0_big) as [hr0_pos [hrVal_lo [hrVal_hi [hr0_eq hr0_gap]]]].
  fold r0 rVal in hr0_pos, hrVal_lo, hrVal_hi, hr0_eq, hr0_gap.
  rewrite invM5_3p101 in h01. rewrite invM5_3p102 in h12.
  rewrite invM5_3p103 in h23. rewrite invM5_3p104 in h34.
  assert (h3000 : 3000 * t0 <= t1) by exact (N.le_trans _ _ _ (N.mul_le_mono_r _ _ t0 (N.mul_le_mono_l 1000 (3 ^ 100) 3 invM5_3p100_ge)) h01).
  assert (h9000 : 9000 * t1 <= t2) by exact (N.le_trans _ _ _ (N.mul_le_mono_r _ _ t1 (N.mul_le_mono_l 1000 (3 ^ 100) 9 invM5_3p100_ge)) h12).
  assert (h27000 : 27000 * t2 <= t3) by exact (N.le_trans _ _ _ (N.mul_le_mono_r _ _ t2 (N.mul_le_mono_l 1000 (3 ^ 100) 27 invM5_3p100_ge)) h23).
  assert (h81000 : 81000 * t3 <= t4) by exact (N.le_trans _ _ _ (N.mul_le_mono_r _ _ t3 (N.mul_le_mono_l 1000 (3 ^ 100) 81 invM5_3p100_ge)) h34).
  destruct (invM5_sub_guards t0 t1 t2 t3 t4 r0 rVal ht0_big hr0_eq hrVal_lo h3000 h9000 h27000 h81000)
    as [h60_le [h240_le [h960_le [h3840_le [hx3_guard hsub_eq]]]]].
  assert (hZ4_big : 59049 * 3 ^ 100 * t4 <= Z4)
    by exact (invM5_z4_arith t0 x D5 r0 t4 ltac:(clear -hx_lo; lia) hr0_gap ht4_ub).
  assert (hZ4_ub : Z4 <= 3 ^ r0 * (x + D5)) by (unfold Z4; apply N.le_sub_l).
  assert (hZ0_add : Z0 + 60 * r0 = t1) by (unfold Z0; clear -h60_le; lia).
  assert (hZ1_add : Z1 + 240 * r0 = t2) by (unfold Z1; clear -h240_le; lia).
  assert (hZ2_add : Z2 + 960 * r0 = t3) by (unfold Z2; clear -h960_le; lia).
  assert (hZ3_add : Z3 + 3840 * r0 = t4) by (unfold Z3; clear -h3840_le; lia).
  assert (hr0_le : 15 * r0 <= t0) by (clear -hr0_eq; lia).
  assert (hZ_ok : TierOk Z).
  { exact (invM5_tierOk_arith (3 ^ 100) (tower3 9 4500) r0 t0 t1 t2 t3 t4 Z0 Z1 Z2 Z3 Z4
      invM5_3p100_ge ht0_lo hr0_le h01 h12 h23 h34 hZ4_big hZ0_add hZ1_add hZ2_add hZ3_add). }
  assert (h45_x : 45 * 4 ^ N.of_nat (List.length [t0; t1; t2; t3; t4]) + 10 <= x).
  { cbn [List.length N.of_nat]. change (45 * 4 ^ 5 + 10) with 46090. clear -hx_lo. lia. }
  pose proof (x3Drain_target_sound r0 x [t0; t1; t2; t3; t4] hr0_pos ltac:(cbn [List.length]; clear; lia) h45_x hx3_guard) as hreach0.
  change (N.of_nat (List.length [t0; t1; t2; t3; t4])) with 5 in hreach0.
  rewrite hD5, hsub_eq in hreach0.
  exists r0, rVal, Z.
  split; [exact hrVal_lo | split; [exact hrVal_hi | split; [exact hr0_eq | split; [exact ht0_big |
    split; [exact hZ4_big | split; [exact hZ4_ub |
      split; [exact hZ0_add | split; [exact hZ1_add | split; [exact hZ2_add | split; [exact hZ3_add |
        split; [exact hZ_ok | exact hreach0]]]]]]]]]]].
Qed.

Lemma invM5_step_phase2 (x t0 t1 t2 t3 t4 r0 Z0 Z1 Z2 Z3 Z4 x' t0' t1' t2' t3' t4' c4 : N)
    (hinv : InvM5 x t0 t1 t2 t3 t4)
    (hr0_le : 15 * r0 <= t0) (ht0_pos : 1 <= t0)
    (hZ4_big : 59049 * 3 ^ 100 * t4 <= Z4)
    (hZ4_ub : Z4 <= 3 ^ r0 * (x + x3Dxh (x3Pow4Half 5)))
    (hZ0_add : Z0 + 60 * r0 = t1) (hZ1_add : Z1 + 240 * r0 = t2)
    (hZ2_add : Z2 + 960 * r0 = t3) (hZ3_add : Z3 + 3840 * r0 = t4)
    (hx'_lo : 92170 <= x') (hx'_hi : x' <= tower3 9 3600) (hc4 : c4 = 1 \/ c4 = 3 \/ c4 = 9)
    (ht0'a : t0' <= Z0 + tower3 9 3600) (ht0'b : Z0 <= t0' + tower3 9 3600)
    (ht1'a : t1' <= Z1 + tower3 9 3600) (ht1'b : Z1 <= t1' + tower3 9 3600)
    (ht2'a : t2' <= Z2 + tower3 9 3600) (ht2'b : Z2 <= t2' + tower3 9 3600)
    (ht3'a : t3' <= Z3 + tower3 9 3600) (ht3'b : Z3 <= t3' + tower3 9 3600)
    (ht4'a : t4' <= c4 * Z4 + tower3 9 3600) (ht4'b : c4 * Z4 <= t4' + tower3 9 3600) :
  InvM5 x' t0' t1' t2' t3' t4'.
Proof.
  destruct hinv as [_ [hx_hi [ht0_lo [h01 [h12 [h23 [h34 _]]]]]]].
  rewrite invM5_3p101 in h01. rewrite invM5_3p102 in h12.
  rewrite invM5_3p103 in h23. rewrite invM5_3p104 in h34.
  assert (hD_gap : 3 ^ 100 * tower3 9 3600 <= t0) by exact (N.le_trans _ _ _ tower3_9_gap_3600 ht0_lo).
  assert (hD4000_gap : 3 ^ 100 * tower3 9 4000 <= t0) by exact (N.le_trans _ _ _ tower3_9_gap_4000 ht0_lo).
  assert (hD_le_t0 : tower3 9 3600 <= t0).
  { eapply N.le_trans; [| exact hD_gap].
    rewrite <- (N.mul_1_l (tower3 9 3600)) at 1. apply N.mul_le_mono_r. exact (pow3_pos 100). }
  assert (h18 : 18 * tower3 9 4000 <= t0).
  { eapply N.le_trans; [| exact hD4000_gap].
    apply N.mul_le_mono_r. eapply N.le_trans; [| exact invM5_3p100_ge]. clear. lia. }
  assert (hdxh5_le : x3Dxh (x3Pow4Half 5) <= tower3 9 4000).
  { rewrite invM5_dxh5_eq.
    assert (h1 : 14288527 <= 3 ^ 35) by (apply N.leb_le; vm_compute; reflexivity).
    assert (h2 : 3 ^ 35 <= 3 ^ 4000) by (apply N.pow_le_mono_r; clear; lia).
    eapply N.le_trans; [exact h1 | eapply N.le_trans; [exact h2 | rewrite <- tower3_1; apply tower3_mono_h; clear; lia]]. }
  assert (hx'_hi4000 : x' <= tower3 9 4000)
    by exact (N.le_trans _ _ _ hx'_hi (tower3_mono_e 9 3600 4000 ltac:(clear; lia))).
  assert (hc4_ge1 : 1 <= c4) by (destruct hc4 as [-> | [-> | ->]]; clear; lia).
  assert (hc4_le9 : c4 <= 9) by (destruct hc4 as [-> | [-> | ->]]; clear; lia).
  destruct (invM5_next_arith (3 ^ 100) (tower3 9 4500) (tower3 9 3600) r0 t0 t1 t2 t3 t4 Z0 Z1 Z2 Z3 Z4 t0' t1' t2' t3' t4' c4
      invM5_3p100_ge ht0_lo hr0_le h01 h12 h23 h34 hZ4_big hD_gap hc4_ge1 hZ0_add hZ1_add hZ2_add hZ3_add
      ht0'a ht0'b ht1'a ht1'b ht2'a ht2'b ht3'a ht3'b ht4'b)
    as [ht0'_lo [ht0'_100 [h01' [h12' [h23' h34']]]]].
  rewrite <- invM5_3p101 in h01'. rewrite <- invM5_3p102 in h12'.
  rewrite <- invM5_3p103 in h23'. rewrite <- invM5_3p104 in h34'.
  assert (hr0_le_t0 : r0 <= t0) by (clear -hr0_le; lia).
  assert (ht4'_ub : t4' <= 3 ^ (t0' / 20))
    by exact (invM5_ub_arith (tower3 9 4000) (tower3 9 3600) (x3Dxh (x3Pow4Half 5)) x t0 t0' r0 Z4 t4' c4
      hx_hi hdxh5_le h18 hD_le_t0 hr0_le_t0 hZ4_ub hc4_le9 ht4'a ht0'_100 ht0_pos).
  unfold InvM5.
  split; [exact hx'_lo | split; [exact hx'_hi4000 | split; [exact ht0'_lo |
    split; [exact h01' | split; [exact h12' | split; [exact h23' | split; [exact h34' | exact ht4'_ub]]]]]]].
Qed.

Lemma invM5_step_of_cases
    (hcases : forall (rVal : N), 3 <= rVal -> rVal <= 17 ->
      forall (Z : N -> N), TierOk Z ->
        exists (stEnd : TowerSymState) (env' : N -> N) (rEnd : RawState),
          (forall s, s < 5 -> Z s = env' s) /\
          encodeRaw (mkM5Raw (Z 4) rVal (Z 0) (Z 1) (Z 2) (Z 3)) -[ tm ]->* encodeRaw rEnd /\
          EvalStateWF 5 Z env' stEnd rEnd /\
          checkM5ExitStateStrict stEnd = true)
    (x t0 t1 t2 t3 t4 : N) (hinv : InvM5 x t0 t1 t2 t3 t4) :
  exists x' t0' t1' t2' t3' t4',
    encodeRaw (mkM5Raw x t0 t1 t2 t3 t4) -[ tm ]->+ encodeRaw (mkM5Raw x' t0' t1' t2' t3' t4') /\
    InvM5 x' t0' t1' t2' t3' t4'.
Proof.
  destruct (invM5_step_phase1 x t0 t1 t2 t3 t4 (x3Dxh (x3Pow4Half 5)) eq_refl hinv)
    as [r0 [rVal [Z [hrVal_lo [hrVal_hi [hr0_eq [ht0_big [hZ4_big [hZ4_ub
      [hZ0_add [hZ1_add [hZ2_add [hZ3_add [hZ_ok hreach0]]]]]]]]]]]]]].
  destruct (hcases rVal hrVal_lo hrVal_hi Z hZ_ok)
    as [stEnd [env' [rEnd [heq5 [hreach1 [hewfEnd hchkEnd]]]]]].
  destruct (checkM5ExitStateStrict_sound Z env' hZ_ok stEnd rEnd hewfEnd hchkEnd)
    as [x' [t0' [t1' [t2' [t3' [t4' [c4 [hrEnd_eq [hx'_lo [hx'_hi [hc4
      [ht0'a [ht0'b [ht1'a [ht1'b [ht2'a [ht2'b [ht3'a [ht3'b [ht4'a ht4'b]]]]]]]]]]]]]]]]]]]].
  rewrite <- (heq5 0 ltac:(clear; lia)) in ht0'a, ht0'b.
  rewrite <- (heq5 1 ltac:(clear; lia)) in ht1'a, ht1'b.
  rewrite <- (heq5 2 ltac:(clear; lia)) in ht2'a, ht2'b.
  rewrite <- (heq5 3 ltac:(clear; lia)) in ht3'a, ht3'b.
  rewrite <- (heq5 4 ltac:(clear; lia)) in ht4'a, ht4'b.
  subst rEnd.
  assert (hr0_le : 15 * r0 <= t0) by (clear -hr0_eq; lia).
  assert (ht0_pos : 1 <= t0) by (clear -ht0_big; lia).
  pose proof (invM5_step_phase2 x t0 t1 t2 t3 t4 r0 (Z 0) (Z 1) (Z 2) (Z 3) (Z 4) x' t0' t1' t2' t3' t4' c4
    hinv hr0_le ht0_pos hZ4_big hZ4_ub hZ0_add hZ1_add hZ2_add hZ3_add
    hx'_lo hx'_hi hc4 ht0'a ht0'b ht1'a ht1'b ht2'a ht2'b ht3'a ht3'b ht4'a ht4'b) as hinv'.
  exists x', t0', t1', t2', t3', t4'.
  split; [exact (ps_trans hreach0 hreach1) | exact hinv'].
Qed.

(* -------------------------------------------------------------------------- *)
(* 2D.4. Zero-Checkpoint VM Runners & Main Non-Halting Theorem                *)
(* -------------------------------------------------------------------------- *)

Definition checkEntryRun (steps : positive) : bool :=
  match runTowerSymPos 500 0 steps mkEntryStart with
  | None => false
  | Some st => checkEntryInvM5StateStrict st
  end.

Definition checkM5Run (steps : positive) (rVal : N) : bool :=
  match runTowerSymPos 50 5 steps (mkM5Init rVal) with
  | None => false
  | Some st => checkM5ExitStateStrict st
  end.

Lemma checkEntryRun_sound (steps : positive) (h : checkEntryRun steps = true) :
  exists x t0 t1 t2 t3 t4,
    encodeRaw rawStart -[ tm ]->* encodeRaw (mkM5Raw x t0 t1 t2 t3 t4) /\
    InvM5 x t0 t1 t2 t3 t4.
Proof.
  unfold checkEntryRun in h.
  destruct (runTowerSymPos 500 0 steps mkEntryStart) as [stEnd |] eqn:Hrun; [| discriminate h].
  destruct (runTowerSymPos_sound 500 0 tierDummy tierOk_dummy steps (fun _ => 0) mkEntryStart stEnd rawStart
    mkEntryStart_evalWF Hrun) as [_ [env' [rEnd [_ [hreach hewf]]]]].
  destruct (checkEntryInvM5StateStrict_sound 0 tierDummy env' tierOk_dummy stEnd rEnd hewf h)
    as [x [t0 [t1 [t2 [t3 [t4 [hr hinv]]]]]]].
  subst rEnd. exists x, t0, t1, t2, t3, t4. split; assumption.
Qed.

Lemma checkM5Run_sound (steps : positive) (rVal : N) (Z : N -> N) (hZ : TierOk Z)
    (h : checkM5Run steps rVal = true) :
  exists stEnd env' rEnd,
    (forall s, s < 5 -> Z s = env' s) /\
    encodeRaw (mkM5Raw (Z 4) rVal (Z 0) (Z 1) (Z 2) (Z 3)) -[ tm ]->* encodeRaw rEnd /\
    EvalStateWF 5 Z env' stEnd rEnd /\
    checkM5ExitStateStrict stEnd = true.
Proof.
  unfold checkM5Run in h.
  destruct (runTowerSymPos 50 5 steps (mkM5Init rVal)) as [stEnd |] eqn:Hrun; [| discriminate h].
  destruct (runTowerSymPos_sound 50 5 Z hZ steps Z (mkM5Init rVal) stEnd
    (mkM5Raw (Z 4) rVal (Z 0) (Z 1) (Z 2) (Z 3)) (mkM5Init_evalWF Z hZ rVal) Hrun)
    as [_ [env' [rEnd [heq [hreach hewf]]]]].
  exists stEnd, env', rEnd.
  split; [exact heq | split; [exact hreach | split; [exact hewf | exact h]]].
Qed.

Lemma entry_run_ok : checkEntryRun 631912%positive = true.
Proof. vm_cast_no_check (eq_refl true). Qed.

Lemma m5_r3_ok  : checkM5Run 1020%positive 3 = true.   Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma m5_r4_ok  : checkM5Run 5883%positive 4 = true.   Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma m5_r5_ok  : checkM5Run 715%positive 5 = true.    Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma m5_r6_ok  : checkM5Run 19487%positive 6 = true.  Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma m5_r7_ok  : checkM5Run 99434%positive 7 = true.  Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma m5_r8_ok  : checkM5Run 30652%positive 8 = true.  Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma m5_r9_ok  : checkM5Run 1600%positive 9 = true.   Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma m5_r10_ok : checkM5Run 696%positive 10 = true.   Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma m5_r11_ok : checkM5Run 711%positive 11 = true.   Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma m5_r12_ok : checkM5Run 28392%positive 12 = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma m5_r13_ok : checkM5Run 514%positive 13 = true.   Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma m5_r14_ok : checkM5Run 495%positive 14 = true.   Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma m5_r15_ok : checkM5Run 957%positive 15 = true.   Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma m5_r16_ok : checkM5Run 835%positive 16 = true.   Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma m5_r17_ok : checkM5Run 1169%positive 17 = true.  Proof. vm_cast_no_check (eq_refl true). Qed.

Lemma m5_cases_all (rVal : N) (hlo : 3 <= rVal) (hhi : rVal <= 17)
    (Z : N -> N) (hZ : TierOk Z) :
  exists (stEnd : TowerSymState) (env' : N -> N) (rEnd : RawState),
    (forall s, s < 5 -> Z s = env' s) /\
    encodeRaw (mkM5Raw (Z 4) rVal (Z 0) (Z 1) (Z 2) (Z 3)) -[ tm ]->* encodeRaw rEnd /\
    EvalStateWF 5 Z env' stEnd rEnd /\
    checkM5ExitStateStrict stEnd = true.
Proof.
  assert (hc : rVal = 3 \/ rVal = 4 \/ rVal = 5 \/ rVal = 6 \/ rVal = 7 \/
               rVal = 8 \/ rVal = 9 \/ rVal = 10 \/ rVal = 11 \/ rVal = 12 \/
               rVal = 13 \/ rVal = 14 \/ rVal = 15 \/ rVal = 16 \/ rVal = 17) by (clear -hlo hhi; lia).
  destruct hc as [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]]]]]]]]].
  - exact (checkM5Run_sound 1020%positive 3 Z hZ m5_r3_ok).
  - exact (checkM5Run_sound 5883%positive 4 Z hZ m5_r4_ok).
  - exact (checkM5Run_sound 715%positive 5 Z hZ m5_r5_ok).
  - exact (checkM5Run_sound 19487%positive 6 Z hZ m5_r6_ok).
  - exact (checkM5Run_sound 99434%positive 7 Z hZ m5_r7_ok).
  - exact (checkM5Run_sound 30652%positive 8 Z hZ m5_r8_ok).
  - exact (checkM5Run_sound 1600%positive 9 Z hZ m5_r9_ok).
  - exact (checkM5Run_sound 696%positive 10 Z hZ m5_r10_ok).
  - exact (checkM5Run_sound 711%positive 11 Z hZ m5_r11_ok).
  - exact (checkM5Run_sound 28392%positive 12 Z hZ m5_r12_ok).
  - exact (checkM5Run_sound 514%positive 13 Z hZ m5_r13_ok).
  - exact (checkM5Run_sound 495%positive 14 Z hZ m5_r14_ok).
  - exact (checkM5Run_sound 957%positive 15 Z hZ m5_r15_ok).
  - exact (checkM5Run_sound 835%positive 16 Z hZ m5_r16_ok).
  - exact (checkM5Run_sound 1169%positive 17 Z hZ m5_r17_ok).
Qed.

Theorem nonhalt : ~ halts target_tm c0.
Proof.
  destruct (checkEntryRun_sound 631912%positive entry_run_ok)
    as [x0 [t0 [t1 [t2 [t3 [t4 [hrun hinv0]]]]]]].
  eapply multistep_nonhalt.
  - exact (evstep_trans target_tm _ _ _ entry_steps_9 (multistep_conjCfg _ _ hrun)).
  - eapply progress_nonhalt with (P := fun c =>
      exists x a0 a1 a2 a3 a4,
        c = conjCfg (encodeRaw (mkM5Raw x a0 a1 a2 a3 a4)) /\ InvM5 x a0 a1 a2 a3 a4).
    + intros c [x [a0 [a1 [a2 [a3 [a4 [-> hinv]]]]]]].
      destruct (invM5_step_of_cases m5_cases_all x a0 a1 a2 a3 a4 hinv)
        as [x' [a0' [a1' [a2' [a3' [a4' [hprog hinv']]]]]]].
      exists (conjCfg (encodeRaw (mkM5Raw x' a0' a1' a2' a3' a4'))).
      split; [exists x', a0', a1', a2', a3', a4'; split; [reflexivity | exact hinv'] | exact (progress_conjCfg _ _ hprog)].
    + exists x0, t0, t1, t2, t3, t4. split; [reflexivity | exact hinv0].
Qed.

End Internal.

Definition tm : TM := TM_from_str "1RB0LB_1LC1RE_1LA1LD_0RB1LF_1LA0RC_---1LC".

Theorem nonhalt : ~ halts tm c0.
Proof.
  exact Internal.nonhalt.
Qed.
