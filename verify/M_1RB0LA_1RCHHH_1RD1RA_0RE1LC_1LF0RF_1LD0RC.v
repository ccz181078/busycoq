(* 1RB0LA_1RC---_1RD1RA_0RE1LC_1LF0RF_1LD0RC never halts. *)

From Coq Require Import String Bool List Lists.Streams PeanoNat NArith PArith ZArith ZifyN Lia.
From BusyCoq Require Import Individual62.
Import ListNotations.

Set Default Goal Selector "!".

Definition tm : TM := TM_from_str "1RB0LA_1RC---_1RD1RA_0RE1LC_1LF0RF_1LD0RC".
Arguments tm _ : simpl never.

Module Internal.

Local Close Scope sym_scope.
Local Open Scope N_scope.
Local Open Scope bool_scope.
Local Open Scope list_scope.

(* ========================================================================== *)
(* Section 1: Mirrored / Conjugated Machine & Tape Isomorphism                *)
(* ========================================================================== *)

Definition permQ (q : Q) : Q :=
  match q with
  | A => E
  | B => F
  | C => D
  | D => C
  | E => A
  | F => B
  end.

Definition tm_mir : TM := fun '(q, s) =>
  match q, s with
  | A, S0 => Some (S1, R, B)
  | A, S1 => Some (S0, L, B)
  | B, S0 => Some (S1, R, C)
  | B, S1 => Some (S0, L, D)
  | C, S0 => Some (S0, L, A)
  | C, S1 => Some (S1, R, D)
  | D, S0 => Some (S1, L, C)
  | D, S1 => Some (S1, L, E)
  | E, S0 => Some (S1, L, F)
  | E, S1 => Some (S0, R, E)
  | F, S0 => Some (S1, L, D)
  | F, S1 => None
  end.
Arguments tm_mir _ : simpl never.

Definition mirrorTape (t : tape) : tape :=
  let '(l, s, r) := t in (r, s, l).

Definition mirrorCfg (c : Q * tape) : Q * tape :=
  let '(q, t) := c in (permQ q, mirrorTape t).

Lemma step_mirror : forall c1 c2,
  c1 -[ tm_mir ]-> c2 -> mirrorCfg c1 -[ tm ]-> mirrorCfg c2.
Proof.
  intros c1 c2 H.
  inversion H; subst; destruct q, s;
    cbv [tm_mir] in H0; try discriminate;
    inversion H0; subst; clear H0;
    unfold mirrorCfg, mirrorTape, move_left, move_right, permQ;
    try (apply step_left; reflexivity);
    try (apply step_right; reflexivity).
Qed.

Lemma evstep_mirror : forall c1 c2,
  c1 -[ tm_mir ]->* c2 -> mirrorCfg c1 -[ tm ]->* mirrorCfg c2.
Proof.
  intros c1 c2 H.
  induction H as [c | c c' c'' Hs Hrest IH].
  - apply evstep_refl.
  - eapply evstep_step; [apply step_mirror; exact Hs | exact IH].
Qed.

Lemma progress_mirror : forall c1 c2,
  c1 -[ tm_mir ]->+ c2 -> mirrorCfg c1 -[ tm ]->+ mirrorCfg c2.
Proof.
  intros c1 c2 H.
  induction H as [c c' Hs | c c' c'' Hs Hrest IH].
  - apply progress_base. apply step_mirror. exact Hs.
  - eapply progress_step; [apply step_mirror; exact Hs | exact IH].
Qed.

(* ========================================================================== *)
(* Section 2: Proof-Free Binary-N Data Structures (FChain, Stack, RTape, BS)  *)
(* ========================================================================== *)

Inductive FChain : Type :=
| FCBase : FChain
| FCG2 (m cOut : N) (tail : FChain) : FChain
| FCG4 (m cOut : N) (tail : FChain) : FChain.

Definition fcCOut (fc : FChain) : N :=
  match fc with
  | FCBase => 1
  | FCG2 _ c _ => c
  | FCG4 _ c _ => c
  end.

Definition fcTopAr (fc : FChain) : N :=
  match fc with
  | FCBase => 5
  | FCG2 _ _ _ => 5
  | FCG4 _ _ _ => 8
  end.

Definition fcTopRm1 (fc : FChain) : N :=
  match fc with
  | FCBase => 7
  | FCG2 _ _ _ => 7
  | FCG4 _ _ _ => 10
  end.

Fixpoint FChainOK (fc : FChain) : Prop :=
  match fc with
  | FCBase => True
  | FCG2 m cOut tail =>
      FChainOK tail /\
      (fcCOut tail + m) mod 2 = 0 /\
      cOut = (fcCOut tail + m) / 2
  | FCG4 m cOut tail =>
      FChainOK tail /\
      2 <= m /\
      (fcCOut tail + (m - 2)) mod 4 = 0 /\
      cOut = (fcCOut tail + (m - 2)) / 4
  end.

Definition fcPush2 (fc : FChain) (m : N) : FChain :=
  FCG2 m ((fcCOut fc + m) / 2) fc.

Definition fcPush4 (fc : FChain) (m : N) : FChain :=
  FCG4 m ((fcCOut fc + (m - 2)) / 4) fc.

Inductive Stack : Type :=
| SNil : Stack
| SBr (z a k : N) (tl : Stack) : Stack
| SWL (k : N) (tl : Stack) : Stack
| SWR (k : N) (tl : Stack) : Stack
| SFCR (fc : FChain) : Stack.

Inductive RTag : Type :=
| T41 | T14 | T44 | T71 | T17 | T74 | T47 | T101 | T110 | T1221.

Inductive RTape : Type :=
| RWall (km : N) : RTape
| RCons (tag : RTag) (m : N) (tl : RTape) : RTape
| RRaw (m : N) (s : Stack) : RTape.

Inductive BaseState : Type :=
| BSStart0 : BaseState
| BSSegEL (l1 rm1 : N) (Ls Rs : Stack) : BaseState
| BSSegAL (l1 : N) (Ls Rs : Stack) : BaseState
| BSHaltF1 (l1 r1 : N) (Ls Rs : Stack) : BaseState
| BSRt (fc : FChain) (tl : RTape) : BaseState.

Inductive PopRes : Type :=
| PopEmpty : PopRes
| PopOk (z a : N) (tl : Stack) : PopRes.

Record Run11Res : Type := mkRun11 {
  r11_cnt : N;
  r11_tl : Stack
}.

Inductive Bits : Type :=
| BNil : Bits
| BCons (b : bool) (tl : Bits) : Bits.

Record Carry1Out : Type := mkCarry1 {
  c1_ok : bool;
  c1_mOut : N;
  c1_tl : Stack
}.

Record CarryRes : Type := mkCarry {
  cr_used : N;
  cr_tl : Stack
}.

Inductive M4RRes : Type :=
| M4RNone : M4RRes
| M4RSome (km : N) (rest : Stack) : M4RRes.

Inductive M4LRes : Type :=
| M4LNone : M4LRes
| M4LSome (al m4 : N) (rest : Stack) : M4LRes.

Inductive OdomMode : Type :=
| OMNone : OdomMode
| OMPend (z1 a1 : N) : OdomMode
| OMEL3 (st : N) : OdomMode
| OMEL3_00 (st : N) : OdomMode.

Inductive LocalEL3Res : Type :=
| LELNone : LocalEL3Res
| LELOk (has00 : bool) (st : N) (Ls : Stack) : LocalEL3Res.

Inductive OdomStep1Res : Type :=
| OSCont (mode : OdomMode) (Ls : Stack) (moved : bool) : OdomStep1Res
| OSStop (mode : OdomMode) (Ls Rs : Stack) (moved : bool) : OdomStep1Res.

Record OdomOut : Type := mkOdomOut {
  od_mode : OdomMode;
  od_L : Stack;
  od_R : Stack;
  od_moved : bool
}.

Inductive WallL1RRes : Type :=
| WL1RNone : WallL1RRes
| WL1RSome (tail : Stack) : WallL1RRes.

Record SweepERes : Type := mkSweepE {
  swe_st : N;
  swe_L : Stack;
  swe_R : Stack;
  swe_moved : bool
}.

Record SweepRes : Type := mkSweep {
  sw_L : Stack;
  sw_R : Stack
}.

Record SweepAL258Res : Type := mkSweepAL258 {
  sw2_st : N;
  sw2_L : Stack;
  sw2_R : Stack
}.

Inductive StepOut : Type :=
| SOEL (l1 rm1 : N) (Ls Rs : Stack) : StepOut
| SOAL (l1 : N) (Ls Rs : Stack) : StepOut
| SOHalt (l1 r1 : N) (Ls Rs : Stack) : StepOut.

Record RipOut : Type := mkRipOut {
  ro_ok : bool;
  ro_tl : Stack
}.

Inductive RipMode : Type :=
| RMS0 (m cIn : N) : RipMode
| RMS1 (cIn : N) : RipMode
| RMS2 (cIn : N) : RipMode
| RMAfter14 (m cIn : N) : RipMode
| RMAfter12 (m cIn : N) : RipMode.

Inductive RMode : Type :=
| MDS0 (c : N) : RMode
| MDS1 (c : N) : RMode
| MDS2 (c : N) : RMode
| MDS3 (c : N) : RMode
| MDA41 (m c : N) : RMode
| MDA44 (m c : N) : RMode
| MDA14 (m c : N) : RMode
| MDA1414 (m c : N) : RMode
| MDA17 (m c : N) : RMode.

(* ========================================================================== *)
(* Section 3: Helper Equality Tests & Stack Primitives                        *)
(* ========================================================================== *)

Definition eq0 (n : N) : bool := (n =? 0)%N.
Definition eq1 (n : N) : bool := (n =? 1)%N.
Definition eq2 (n : N) : bool := (n =? 2)%N.
Definition eq3 (n : N) : bool := (n =? 3)%N.
Definition eq4 (n : N) : bool := (n =? 4)%N.
Definition eq5 (n : N) : bool := (n =? 5)%N.
Definition eq7 (n : N) : bool := (n =? 7)%N.
Definition eq8 (n : N) : bool := (n =? 8)%N.
Definition eq9 (n : N) : bool := (n =? 9)%N.

Definition wLWord : list Sym :=
  [S0; S0; S1; S1; S0; S0; S1; S1; S0; S0; S0; S0; S0; S1; S1; S0; S0; S1; S1; S0; S0; S1; S1; S1; S1; S1].

Definition wRWord : list Sym :=
  [S0; S0; S0; S1; S1; S1; S1; S0; S0; S0; S1; S0; S0; S0; S1; S0; S0; S0; S1; S1; S1; S1; S1; S1; S0; S1].

Definition pushWL (km : N) (s : Stack) : Stack :=
  match s with
  | SWL k ts => SWL (k + km + 1) ts
  | ts => SWL km ts
  end.

Definition pushWR (km : N) (s : Stack) : Stack :=
  match s with
  | SWR k ts => SWR (k + km + 1) ts
  | ts => SWR km ts
  end.

Definition coalBr (z a km : N) (s : Stack) : Stack :=
  match s with
  | SBr z' a' k ts =>
      if (z =? z') && (a =? a') then SBr z a (k + km + 1) ts
      else SBr z a km (SBr z' a' k ts)
  | ts => SBr z a km ts
  end.

Definition foldWL (s : Stack) : Stack :=
  match s with
  | SBr z0 a0 k0 (SBr z1 a1 k1 (SBr z2 a2 k2 (SBr z3 a3 rb ts))) =>
      if negb (eq0 k0) &&
         eq1 z0 && eq1 a0 &&
         eq4 z1 && eq1 a1 && eq0 k1 &&
         eq1 z2 && eq1 a2 && eq0 k2 &&
         eq1 z3 && eq4 a3 then
        let rt := k0 - 1 in
        let base := if eq0 rb then ts else SBr 1 4 (rb - 1) ts in
        let mid := pushWL 0 base in
        if eq0 rt then mid else SBr 1 1 (rt - 1) mid
      else s
  | ts => ts
  end.

Definition foldWR (s : Stack) : Stack :=
  match s with
  | SBr z0 a0 rt (SBr z1 a1 k1 (SBr z2 a2 k2 (SBr z3 a3 rb ts))) =>
      if eq2 z0 && eq3 a0 &&
         eq2 z1 && eq0 a1 && eq1 k1 &&
         eq2 z2 && eq5 a2 && eq0 k2 &&
         eq0 z3 && eq0 a3 then
        let base := if eq0 rb then ts else SBr 0 0 (rb - 1) ts in
        let mid := pushWR 0 base in
        if eq0 rt then mid else SBr 2 3 (rt - 1) mid
      else s
  | ts => ts
  end.

Definition pushBrL (z a km : N) (ts : Stack) : Stack :=
  if eq1 z && eq1 a then foldWL (coalBr z a km ts) else coalBr z a km ts.

Definition pushBrR (z a km : N) (ts : Stack) : Stack :=
  if eq2 z && eq3 a then foldWR (coalBr z a km ts) else coalBr z a km ts.

Definition coal14 (s : Stack) : Stack :=
  match s with
  | SBr z a k ts =>
      if eq1 z && eq4 a then SBr 1 4 (k + 1) ts
      else SBr 1 4 0 (SBr z a k ts)
  | ts => SBr 1 4 0 ts
  end.

Definition coal00 (s : Stack) : Stack :=
  match s with
  | SBr z a k ts =>
      if eq0 z && eq0 a then SBr 0 0 (k + 1) ts
      else SBr 0 0 0 (SBr z a k ts)
  | ts => SBr 0 0 0 ts
  end.

Definition popBr1 (s : Stack) : PopRes :=
  match s with
  | SNil => PopEmpty
  | SBr z a k ts =>
      if eq0 k then PopOk z a ts
      else PopOk z a (SBr z a (k - 1) ts)
  | SWL k ts =>
      if eq0 k then PopOk 1 1 (SBr 1 1 0 (SBr 4 1 0 (SBr 1 1 0 (coal14 ts))))
      else PopOk 1 1 (SBr 1 1 0 (SBr 4 1 0 (SBr 1 1 0 (SBr 1 4 0 (SWL (k - 1) ts)))))
  | SWR k ts =>
      if eq0 k then PopOk 2 3 (SBr 2 0 1 (SBr 2 5 0 (coal00 ts)))
      else PopOk 2 3 (SBr 2 0 1 (SBr 2 5 0 (SBr 0 0 0 (SWR (k - 1) ts))))
  | SFCR FCBase => PopOk 0 0 (SBr 2 0 0 (SBr 2 2 0 SNil))
  | SFCR (FCG2 m _ prev) =>
      if eq0 m then PopOk 0 (fcTopAr prev) (SFCR prev)
      else if eq1 m then PopOk 0 0 (SBr 2 (fcTopAr prev) 0 (SFCR prev))
      else PopOk 0 0 (SBr 2 0 (m - 2) (SBr 2 (fcTopAr prev) 0 (SFCR prev)))
  | SFCR (FCG4 m _ prev) =>
      let km := m - 2 in
      let rest :=
        if eq0 km then SBr 0 (fcTopAr prev) 0 (SFCR prev)
        else if eq1 km then SBr 0 0 0 (SBr 2 (fcTopAr prev) 0 (SFCR prev))
        else SBr 0 0 0 (SBr 2 0 (km - 2) (SBr 2 (fcTopAr prev) 0 (SFCR prev))) in
      PopOk 0 2 (SBr 0 2 0 rest)
  end.

Definition decTok (z a k : N) (ts : Stack) : Stack :=
  if eq0 k then ts else SBr z a (k - 1) ts.

Definition push11Count (n : N) (ts : Stack) : Stack :=
  if eq0 n then ts else coalBr 1 1 (n - 1) ts.

Fixpoint popRun11L (s : Stack) (acc : N) : Run11Res :=
  match s with
  | SBr z a k ts =>
      if eq1 z && eq1 a then popRun11L ts (acc + k + 1)
      else mkRun11 acc (SBr z a k ts)
  | SWL k ts =>
      if eq0 k then mkRun11 (acc + 2) (SBr 4 1 0 (SBr 1 1 0 (coal14 ts)))
      else mkRun11 (acc + 2) (SBr 4 1 0 (SBr 1 1 0 (SBr 1 4 0 (SWL (k - 1) ts))))
  | ts => mkRun11 acc ts
  end.

Definition pushDig2 (st : N) (tl : Stack) : Stack :=
  if eq0 st then coalBr 4 1 0 tl else coalBr 1 4 0 tl.

Definition pushDig4 (st : N) (tl : Stack) : Stack :=
  if eq0 st then coalBr 7 1 0 tl
  else if eq1 st then coalBr 1 2 0 (coalBr 2 1 0 tl)
  else if eq2 st then coalBr 4 4 0 tl
  else coalBr 1 7 0 tl.

Definition pushDig8 (st : N) (tl : Stack) : Stack :=
  if eq0 st then coalBr 10 1 0 tl
  else if eq1 st then coalBr 1 2 0 (coalBr 5 1 0 tl)
  else if eq2 st then coalBr 4 2 0 (coalBr 2 1 0 tl)
  else if eq3 st then coalBr 1 5 0 (coalBr 2 1 0 tl)
  else if eq4 st then coalBr 7 4 0 tl
  else if eq5 st then coalBr 1 2 0 (coalBr 2 4 0 tl)
  else if (st =? 6) then coalBr 4 7 0 tl
  else coalBr 1 10 0 tl.

Fixpoint bitsOfPos (p : positive) : Bits :=
  match p with
  | xH => BCons true BNil
  | xO p' => BCons false (bitsOfPos p')
  | xI p' => BCons true (bitsOfPos p')
  end.

Definition bitsOfN (x : N) : Bits :=
  match x with
  | N0 => BNil
  | Npos p => bitsOfPos p
  end.

Definition bitToN (b : bool) : N := if b then 1 else 0.

Definition unfoldWLRest (km : N) (ts : Stack) : Stack :=
  if eq0 km then SBr 1 1 0 (coal14 ts)
  else SBr 1 1 0 (SBr 1 4 0 (SWL (km - 1) ts)).

(* ========================================================================== *)
(* Section 4: Mixed-Radix Carry Adder (addCarry1Go, addCarryBits)             *)
(* ========================================================================== *)

Definition addCarry1Dig2 (z1 a1 m : N) (s : Stack) : Carry1Out :=
  match s with
  | SBr z2 a2 k2 tl2 =>
      if eq1 z1 && eq2 a1 then
        if eq2 z2 && eq1 a2 then mkCarry1 true m (pushDig4 2 (decTok 2 1 k2 tl2))
        else if eq5 z2 && eq1 a2 then mkCarry1 true m (pushDig8 2 (decTok 5 1 k2 tl2))
        else if eq2 z2 && eq4 a2 then mkCarry1 true m (pushDig8 6 (decTok 2 4 k2 tl2))
        else mkCarry1 false 0 SNil
      else if eq4 z1 && eq2 a1 && eq2 z2 && eq1 a2 then
        mkCarry1 true m (pushDig8 3 (decTok 2 1 k2 tl2))
      else if eq1 z1 && eq5 a1 && eq2 z2 && eq1 a2 then
        mkCarry1 true m (pushDig8 4 (decTok 2 1 k2 tl2))
      else mkCarry1 false 0 SNil
  | _ => mkCarry1 false 0 SNil
  end.

Fixpoint addCarry1Go (s : Stack) (atDig : bool) (m : N) : Carry1Out :=
  match s with
  | SNil | SWR _ _ | SFCR _ => mkCarry1 false 0 SNil
  | SWL km ts =>
      if atDig then mkCarry1 false 0 SNil
      else mkCarry1 true (m + 2) (pushDig2 1 (unfoldWLRest km ts))
  | SBr z a k ts =>
      if negb atDig && eq1 z && eq1 a then addCarry1Go ts false (m + k + 1)
      else if eq4 z && eq1 a then mkCarry1 true m (pushDig2 1 (decTok 4 1 k ts))
      else if eq7 z && eq1 a then mkCarry1 true m (pushDig4 1 (decTok 7 1 k ts))
      else if eq4 z && eq4 a then mkCarry1 true m (pushDig4 3 (decTok 4 4 k ts))
      else if (z =? 10) && eq1 a then mkCarry1 true m (pushDig8 1 (decTok 10 1 k ts))
      else if eq7 z && eq4 a then mkCarry1 true m (pushDig8 5 (decTok 7 4 k ts))
      else if eq4 z && eq7 a then mkCarry1 true m (pushDig8 7 (decTok 4 7 k ts))
      else if eq0 k && ((eq1 z && eq2 a) || (eq4 z && eq2 a) || (eq1 z && eq5 a)) then
        addCarry1Dig2 z a m ts
      else if eq1 z && eq4 a then
        match addCarry1Go ts false 0 with
        | mkCarry1 true mOut rtl => mkCarry1 true m (coalBr 4 1 k (push11Count mOut rtl))
        | mkCarry1 false _ _ => mkCarry1 false 0 SNil
        end
      else if eq1 z && eq7 a then
        match addCarry1Go ts false 0 with
        | mkCarry1 true mOut rtl => mkCarry1 true m (coalBr 7 1 k (push11Count mOut rtl))
        | mkCarry1 false _ _ => mkCarry1 false 0 SNil
        end
      else if eq1 z && (a =? 10) then
        match addCarry1Go ts false 0 with
        | mkCarry1 true mOut rtl => mkCarry1 true m (coalBr 10 1 k (push11Count mOut rtl))
        | mkCarry1 false _ _ => mkCarry1 false 0 SNil
        end
      else mkCarry1 false 0 SNil
  end.

Definition addCarry1 (s : Stack) : CarryRes :=
  match addCarry1Go s true 0 with
  | mkCarry1 true _ rtl => mkCarry 1 rtl
  | mkCarry1 false _ _ => mkCarry 0 s
  end.

Fixpoint addCarryBits (bs : Bits) (skip c K : N) (ts : Stack) : CarryRes :=
  match bs with
  | BNil => if eq0 c then mkCarry 0 ts else addCarry1 ts
  | BCons b0 bt =>
      if eq0 skip then
        if eq0 K then mkCarry 0 ts
        else if eq1 K then addCarry1 ts
        else
          match ts with
          | SBr z a k tl =>
              if (eq4 z && eq1 a) || (eq1 z && eq4 a) then
                let st := if eq4 z then 0 else 1 in
                let tail := decTok z a k tl in
                let tot := st + K in
                let cw := tot / 2 in
                let '(mkRun11 m ptl) := popRun11L tail 0 in
                let q := (st + bitToN b0 + c) / 2 in
                match addCarryBits bt 0 q cw ptl with
                | mkCarry 0 _ =>
                    if eq0 st then mkCarry 1 (pushDig2 1 tail) else mkCarry 0 ts
                | mkCarry cu rtl =>
                    let used := if (cu =? cw) then K else 2 * cu + (1 - st) in
                    let nst := if (cu =? cw) then tot mod 2 else 1 in
                    mkCarry used (pushDig2 nst (push11Count m rtl))
                end
              else if (eq7 z && eq1 a) || (eq4 z && eq4 a) || (eq1 z && eq7 a) then
                let st := if eq7 z then 0 else if eq4 z then 2 else 3 in
                let tail := decTok z a k tl in
                let tot := st + K in
                let cw := tot / 4 in
                if eq0 cw then mkCarry K (pushDig4 tot tail)
                else
                  let '(mkRun11 m ptl) := popRun11L tail 0 in
                  match addCarryBits bt 1 (st + bitToN b0 + c) cw ptl with
                  | mkCarry 0 _ =>
                      if eq3 st then mkCarry 0 ts
                      else mkCarry (3 - st) (pushDig4 3 tail)
                  | mkCarry cu rtl =>
                      let used := if (cu =? cw) then K else 4 * cu + (3 - st) in
                      let nst := if (cu =? cw) then tot mod 4 else 3 in
                      mkCarry used (pushDig4 nst (push11Count m rtl))
                  end
              else if ((z =? 10) && eq1 a) || (eq7 z && eq4 a) ||
                      (eq4 z && eq7 a) || (eq1 z && (a =? 10)) then
                let st := if (z =? 10) then 0 else if eq7 z then 4 else if eq4 z then 6 else 7 in
                let tail := decTok z a k tl in
                let tot := st + K in
                let cw := tot / 8 in
                if eq0 cw then mkCarry K (pushDig8 tot tail)
                else
                  let '(mkRun11 m ptl) := popRun11L tail 0 in
                  match addCarryBits bt 2 (st + bitToN b0 + c) cw ptl with
                  | mkCarry 0 _ =>
                      if eq7 st then mkCarry 0 ts
                      else mkCarry (7 - st) (pushDig8 7 tail)
                  | mkCarry cu rtl =>
                      let used := if (cu =? cw) then K else 8 * cu + (7 - st) in
                      let nst := if (cu =? cw) then tot mod 8 else 7 in
                      mkCarry used (pushDig8 nst (push11Count m rtl))
                  end
              else if eq0 k && ((eq1 z && eq2 a) || (eq4 z && eq2 a) || (eq1 z && eq5 a)) then
                match tl with
                | SBr z2 a2 k2 tl2 =>
                    if eq1 z && eq2 a && eq2 z2 && eq1 a2 then
                      let tail := decTok 2 1 k2 tl2 in
                      let tot := 1 + K in
                      let cw := tot / 4 in
                      if eq0 cw then mkCarry K (pushDig4 tot tail)
                      else
                        let '(mkRun11 m ptl) := popRun11L tail 0 in
                        match addCarryBits bt 1 (1 + bitToN b0 + c) cw ptl with
                        | mkCarry 0 _ => mkCarry 2 (pushDig4 3 tail)
                        | mkCarry cu rtl =>
                            let used := if (cu =? cw) then K else 4 * cu + 2 in
                            let nst := if (cu =? cw) then tot mod 4 else 3 in
                            mkCarry used (pushDig4 nst (push11Count m rtl))
                        end
                    else if (eq1 z && eq2 a && ((eq5 z2 && eq1 a2) || (eq2 z2 && eq4 a2))) ||
                            (eq4 z && eq2 a && eq2 z2 && eq1 a2) ||
                            (eq1 z && eq5 a && eq2 z2 && eq1 a2) then
                      let st := if eq1 z && eq2 a && eq5 z2 then 1
                                else if eq4 z then 2
                                else if eq1 z && eq5 a then 3
                                else 5 in
                      let tail := decTok z2 a2 k2 tl2 in
                      let tot := st + K in
                      let cw := tot / 8 in
                      if eq0 cw then mkCarry K (pushDig8 tot tail)
                      else
                        let '(mkRun11 m ptl) := popRun11L tail 0 in
                        match addCarryBits bt 2 (st + bitToN b0 + c) cw ptl with
                        | mkCarry 0 _ => mkCarry (7 - st) (pushDig8 7 tail)
                        | mkCarry cu rtl =>
                            let used := if (cu =? cw) then K else 8 * cu + (7 - st) in
                            let nst := if (cu =? cw) then tot mod 8 else 7 in
                            mkCarry used (pushDig8 nst (push11Count m rtl))
                        end
                    else mkCarry 0 ts
                | _ => mkCarry 0 ts
                end
              else mkCarry 0 ts
          | _ => mkCarry 0 ts
          end
      else if eq1 skip then addCarryBits bt 0 ((c + 2 * bitToN b0) / 4) K ts
      else if eq2 skip then addCarryBits bt 3 (c + 2 * bitToN b0) K ts
      else if eq3 skip then addCarryBits bt 0 ((c + 4 * bitToN b0) / 8) K ts
      else mkCarry 0 ts
  end.

(* ========================================================================== *)
(* Section 5: Micro-Steppers & Structural Sweeps                              *)
(* ========================================================================== *)

Definition pushRAfterEL1 (Rs : Stack) : Stack :=
  match popBr1 Rs with
  | PopEmpty => pushBrR 0 2 0 SNil
  | PopOk zr ar Rt =>
      if eq0 zr then pushBrR 0 (ar + 3) 0 Rt
      else pushBrR 0 2 0 (pushBrR (zr - 1) ar 0 Rt)
  end.

Definition stepMicroEL (l1 rm1 : N) (Ls Rs : Stack) : StepOut :=
  if eq0 l1 then
    let r1 := rm1 + 1 in
    match popBr1 Ls with
    | PopEmpty => SOAL 0 SNil (pushBrR 0 (r1 + 2) 0 Rs)
    | PopOk z a Ltl =>
        if eq0 z then SOHalt a (r1 + 1) Ltl Rs
        else if eq1 z then SOEL a (r1 + 2) Ltl Rs
        else if eq2 z then SOEL (a + 1) (r1 + 2) Ltl Rs
        else if eq3 z then SOAL (a + 1) Ltl (pushBrR 0 (r1 + 2) 0 Rs)
        else SOAL 0 (pushBrL (z - 4) a 0 Ltl) (pushBrR 0 (r1 + 2) 0 Rs)
    end
  else if eq1 l1 then
    let Rs' := pushRAfterEL1 Rs in
    if eq0 rm1 then
      match popBr1 Ls with
      | PopEmpty => SOAL 0 SNil Rs'
      | PopOk z a Ltl =>
          if eq0 z then SOAL (a + 1) Ltl Rs'
          else SOAL 0 (pushBrL (z - 1) a 0 Ltl) Rs'
      end
    else if eq1 rm1 then SOAL 0 Ls Rs'
    else
      let r3 := rm1 - 2 in
      match popBr1 Ls with
      | PopEmpty => SOAL 0 SNil Rs'
      | PopOk z a Ltl => SOAL 0 (pushBrL (z + r3 + 1) a 0 Ltl) Rs'
      end
  else
    let l2 := l1 - 2 in
    if eq0 rm1 then
      match popBr1 Rs with
      | PopEmpty => SOEL (l2 + 1) 2 Ls SNil
      | PopOk zr ar Rt =>
          if eq0 zr then SOEL (l2 + 1) (ar + 3) Ls Rt
          else SOEL (l2 + 1) 2 Ls (pushBrR (zr - 1) ar 0 Rt)
      end
    else if eq1 rm1 then SOAL (l2 + 1) Ls (pushRAfterEL1 Rs)
    else
      let r3 := rm1 - 2 in
      SOAL 0 (pushBrL r3 l2 0 Ls) (pushRAfterEL1 Rs).

Definition stepMicroAL (l1 : N) (Ls Rs : Stack) : StepOut :=
  if eq0 l1 then
    let '(p1, Ls') :=
      match popBr1 Ls with
      | PopEmpty => (0, SNil)
      | PopOk zl al Ltl =>
          if eq0 zl then (al + 1, Ltl)
          else (0, pushBrL (zl - 1) al 0 Ltl)
      end in
    match popBr1 Rs with
    | PopEmpty => SOAL (p1 + 2) Ls' SNil
    | PopOk zr ar Rt =>
        if negb (eq0 zr) then SOAL (p1 + 2) Ls' (pushBrR (zr - 1) ar 0 Rt)
        else if negb (eq0 ar) then SOEL (p1 + 3) (ar - 1) Ls' Rt
        else
          match popBr1 Rt with
          | PopEmpty => SOEL (p1 + 3) 0 Ls' SNil
          | PopOk zr2 ar2 Rt2 =>
              if eq0 zr2 then SOEL (p1 + 3) (ar2 + 1) Ls' Rt2
              else SOEL (p1 + 3) 0 Ls' (pushBrR (zr2 - 1) ar2 0 Rt2)
          end
    end
  else if eq1 l1 then
    match popBr1 Ls with
    | PopEmpty =>
        match popBr1 Rs with
        | PopEmpty => SOAL 1 SNil SNil
        | PopOk zr ar Rt => SOAL 1 SNil (pushBrR (zr + 1) ar 0 Rt)
        end
    | PopOk zl al Ltl =>
        match popBr1 Rs with
        | PopEmpty => SOAL (al + 2) Ltl SNil
        | PopOk zr ar Rt => SOAL (al + 2) Ltl (pushBrR (zr + zl + 1) ar 0 Rt)
        end
    end
  else if eq2 l1 then
    let R2 :=
      match popBr1 Rs with
      | PopEmpty => pushBrR 0 0 0 SNil
      | PopOk zr ar Rt => pushBrR 0 0 0 (pushBrR (zr + 2) ar 0 Rt)
      end in
    match popBr1 Ls with
    | PopEmpty => SOAL 0 SNil R2
    | PopOk zl al Ltl =>
        if eq0 zl then
          match popBr1 Rs with
          | PopEmpty => SOEL (al + 1) 0 Ltl SNil
          | PopOk zr ar Rt => SOEL (al + 1) 0 Ltl (pushBrR (zr + 2) ar 0 Rt)
          end
        else if eq1 zl then SOAL (al + 1) Ltl R2
        else SOAL 0 (pushBrL (zl - 2) al 0 Ltl) R2
    end
  else
    let l3 := l1 - 3 in
    match popBr1 Rs with
    | PopEmpty => SOEL l3 0 Ls SNil
    | PopOk zr ar Rt => SOEL l3 0 Ls (pushBrR (zr + 2) ar 0 Rt)
    end.

Definition rHeadZGe1 (s : Stack) : bool :=
  match s with
  | SBr z _ _ _ => negb (eq0 z)
  | SWL _ _ => true
  | SWR _ _ => true
  | SFCR _ => true
  | SNil => false
  end.

Definition parseM4R (s : Stack) : M4RRes :=
  match s with
  | SBr z1 a1 k1 (SBr z2 a2 k2 (SBr z3 a3 k3 (SWR km Rrest))) =>
      if eq0 z1 && eq0 a1 && eq0 k1 &&
         eq2 z2 && eq5 a2 && eq0 k2 &&
         eq0 z3 && eq0 a3 && eq0 k3 then M4RSome km Rrest
      else M4RNone
  | _ => M4RNone
  end.

Definition parseM4L (s : Stack) : M4LRes :=
  match s with
  | SBr z1 a1 k1 (SBr z2 a2 k2 (SBr z3 a3 k3 (SBr z4 a4 k4
      (SBr z5 a5 k5 (SBr z6 a6 k6 (SBr z7 al m4 Lrest)))))) =>
      if eq0 z1 && eq1 a1 && eq0 k1 &&
         eq1 z2 && eq1 a2 && eq0 k2 &&
         eq1 z3 && eq4 a3 && eq0 k3 &&
         eq1 z4 && eq1 a4 && eq1 k4 &&
         eq1 z5 && eq4 a5 && eq0 k5 &&
         eq1 z6 && eq1 a6 && eq0 k6 &&
         eq4 z7 then
        M4LSome al m4 Lrest
      else M4LNone
  | _ => M4LNone
  end.

Definition isM4Pre (s : Stack) : bool :=
  match s with
  | SBr z0 a0 k0 Rtl =>
      eq0 z0 && eq2 a0 && eq0 k0 &&
      match parseM4R Rtl with M4RSome _ _ => true | M4RNone => false end
  | _ => false
  end.

Definition hasBrHead (s : Stack) : bool :=
  match s with SBr _ _ _ _ => true | _ => false end.

Definition pushBrLOpt (z a k : N) (Ls : Stack) : Stack :=
  if eq0 k then Ls else pushBrL z a (k - 1) Ls.

Definition pushBrROpt (z a k : N) (Rs : Stack) : Stack :=
  if eq0 k then Rs else pushBrR z a (k - 1) Rs.

Definition pushWLOpt (k : N) (Ls : Stack) : Stack :=
  if eq0 k then Ls else pushWL (k - 1) Ls.

Definition pushWROpt (k : N) (Rs : Stack) : Stack :=
  if eq0 k then Rs else pushWR (k - 1) Rs.

Definition sweepRM1 (st : N) : N :=
  if eq0 st then 4
  else if eq1 st then 7
  else if eq2 st then 10
  else if eq3 st then 5
  else 2.

Fixpoint sweepE (Rs : Stack) (st : N) (Ls : Stack) (moved : bool) : SweepERes :=
  match Rs with
  | SBr zr ar k Rt =>
      if eq0 st then
        if eq0 zr && eq2 ar then
          sweepE Rt 0 (pushBrL 1 1 k Ls) true
        else if eq0 zr && eq5 ar then
          sweepE Rt 1 (pushBrLOpt 4 1 k (pushBrL 1 1 0 Ls)) true
        else if eq0 zr && eq8 ar then
          sweepE Rt 2 (pushBrLOpt 7 1 k (pushBrL 1 1 0 Ls)) true
        else if eq0 zr && eq3 ar then
          if eq0 k then sweepE Rt 3 (pushBrL 1 1 0 Ls) true
          else mkSweepE 3 (pushBrL 1 1 0 Ls) (SBr 0 3 (k - 1) Rt) true
        else mkSweepE 0 Ls Rs moved
      else if eq1 st then
        if eq0 zr && eq5 ar then
          sweepE Rt 1 (pushBrL 4 1 k Ls) true
        else if eq0 zr && eq2 ar then
          sweepE Rt 0 (pushBrLOpt 1 1 k (pushBrL 4 1 0 Ls)) true
        else if eq0 zr && eq8 ar then
          sweepE Rt 2 (pushBrLOpt 7 1 k (pushBrL 4 1 0 Ls)) true
        else if eq0 zr && eq3 ar then
          if eq0 k then sweepE Rt 3 (pushBrL 4 1 0 Ls) true
          else mkSweepE 3 (pushBrL 4 1 0 Ls) (SBr 0 3 (k - 1) Rt) true
        else mkSweepE 1 Ls Rs moved
      else if eq2 st then
        if eq0 zr && eq8 ar then
          sweepE Rt 2 (pushBrL 7 1 k Ls) true
        else if eq0 zr && eq2 ar then
          sweepE Rt 0 (pushBrLOpt 1 1 k (pushBrL 7 1 0 Ls)) true
        else if eq0 zr && eq5 ar then
          sweepE Rt 1 (pushBrLOpt 4 1 k (pushBrL 7 1 0 Ls)) true
        else if eq0 zr && eq3 ar then
          if eq0 k then sweepE Rt 3 (pushBrL 7 1 0 Ls) true
          else mkSweepE 3 (pushBrL 7 1 0 Ls) (SBr 0 3 (k - 1) Rt) true
        else mkSweepE 2 Ls Rs moved
      else if eq3 st then
        if eq2 zr && eq3 ar then
          sweepE Rt 3 (pushBrL 1 4 k Ls) true
        else if eq2 zr && eq2 ar then
          if eq0 k then sweepE Rt 0 (pushBrL 1 4 0 Ls) true
          else mkSweepE 0 (pushBrL 1 4 0 Ls) (SBr 2 2 (k - 1) Rt) true
        else if eq2 zr && eq5 ar then
          if eq0 k then sweepE Rt 1 (pushBrL 1 4 0 Ls) true
          else mkSweepE 1 (pushBrL 1 4 0 Ls) (SBr 2 5 (k - 1) Rt) true
        else if eq2 zr && eq8 ar then
          if eq0 k then sweepE Rt 2 (pushBrL 1 4 0 Ls) true
          else mkSweepE 2 (pushBrL 1 4 0 Ls) (SBr 2 8 (k - 1) Rt) true
        else if eq2 zr && eq0 ar then
          mkSweepE 4 (pushBrL 1 4 0 Ls) (decTok 2 0 k Rt) true
        else mkSweepE 3 Ls Rs moved
      else mkSweepE st Ls Rs moved
  | _ => mkSweepE st Ls Rs moved
  end.

Definition tryExitSweepE (st : N) (Ls Rs : Stack) : option StepOut :=
  if (st <=? 2) then
    match Rs with
    | SBr z0 a0 k0 Rtl =>
        if eq0 z0 && eq0 a0 && eq0 k0 && rHeadZGe1 Rtl then
          match popBr1 Rtl with
          | PopOk zr1 ar1 Rr =>
              if negb (eq0 zr1) then
                let lz := if eq0 st then 1 else if eq1 st then 4 else 7 in
                Some (SOAL 0 (pushBrL 0 1 0 (pushBrL lz 1 0 Ls))
                  (pushBrR 0 2 0 (pushBrR (zr1 - 1) ar1 0 Rr)))
              else None
          | PopEmpty => None
          end
        else None
    | _ => None
    end
  else if eq4 st && rHeadZGe1 Rs then
    match popBr1 Rs with
    | PopOk zr1 ar1 Rr =>
        if negb (eq0 zr1) then
          Some (SOAL 0 (pushBrL 0 1 0 Ls) (pushBrR 0 2 0 (pushBrR (zr1 - 1) ar1 0 Rr)))
        else None
    | PopEmpty => None
    end
  else None.

Definition stepELCore (l1 rm1 : N) (Ls Rs : Stack) : StepOut :=
  if eq3 l1 && (eq4 rm1 || eq7 rm1 || (rm1 =? 10) || eq5 rm1) then
    let st0 := if eq4 rm1 then 0 else if eq7 rm1 then 1 else if (rm1 =? 10) then 2 else 3 in
    let sw := sweepE Rs st0 Ls false in
    match tryExitSweepE sw.(swe_st) sw.(swe_L) sw.(swe_R) with
    | Some out => out
    | None =>
        if sw.(swe_moved) then SOEL 3 (sweepRM1 sw.(swe_st)) sw.(swe_L) sw.(swe_R)
        else stepMicroEL 3 (sweepRM1 sw.(swe_st)) sw.(swe_L) sw.(swe_R)
    end
  else if eq3 l1 && eq2 rm1 && rHeadZGe1 Rs then
    match popBr1 Rs with
    | PopOk zr1 ar1 Rr =>
        if negb (eq0 zr1) then
          SOAL 0 (pushBrL 0 1 0 Ls) (pushBrR 0 2 0 (pushBrR (zr1 - 1) ar1 0 Rr))
        else stepMicroEL l1 rm1 Ls Rs
    | PopEmpty => stepMicroEL l1 rm1 Ls Rs
    end
  else stepMicroEL l1 rm1 Ls Rs.

Definition rHead0ArGe2 (s : Stack) : bool :=
  match s with
  | SBr zr ar _ _ => eq0 zr && (2 <=? ar)
  | _ => false
  end.

Fixpoint sweepAL4 (Ls Rs : Stack) : SweepRes :=
  match Ls with
  | SBr zl al kl Lr =>
      match Rs with
      | SNil => mkSweep Ls SNil
      | _ =>
          if eq1 zl && eq1 al then
            sweepAL4 Lr (pushBrR 0 2 kl Rs)
          else if eq1 zl && eq4 al && negb (isM4Pre Rs) then
            sweepAL4 Lr (pushBrR 0 5 kl Rs)
          else if eq1 zl && eq7 al && rHead0ArGe2 Rs then
            sweepAL4 Lr (pushBrR 0 8 kl Rs)
          else mkSweep Ls Rs
      end
  | _ => mkSweep Ls Rs
  end.

Definition tryAbsAL4 (Ls Rs : Stack) : option StepOut :=
  match Rs with
  | SBr zr ar kr Rtl =>
      if eq0 zr && (2 <=? ar) then
        match Ls with
        | SBr zl al kl Lr =>
            if eq4 zl && eq1 al then
              Some (SOEL 3 (ar + 2) (pushBrL 1 4 0 (decTok 4 1 kl Lr)) (decTok 0 ar kr Rtl))
            else if eq4 zl && eq4 al then
              Some (SOEL 3 (ar + 2) (pushBrL 1 7 0 (decTok 4 4 kl Lr)) (decTok 0 ar kr Rtl))
            else if eq7 zl && eq1 al then
              Some (SOEL 3 (ar + 2) (pushBrL 1 2 0 (pushBrL 2 1 0 (decTok 7 1 kl Lr)))
                (decTok 0 ar kr Rtl))
            else if eq1 zl && eq2 al && eq0 kl then
              match Lr with
              | SBr z2 a2 k2 Lr2 =>
                  if eq2 z2 && eq1 a2 then
                    Some (SOEL 3 (ar + 2) (pushBrL 4 4 0 (decTok 2 1 k2 Lr2))
                      (decTok 0 ar kr Rtl))
                  else None
              | _ => None
              end
            else None
        | _ => None
        end
      else None
  | _ => None
  end.

Definition stepAL4Core (Ls Rs : Stack) : StepOut :=
  let sw := sweepAL4 Ls Rs in
  match tryAbsAL4 sw.(sw_L) sw.(sw_R) with
  | Some out => out
  | None => stepMicroAL 4 sw.(sw_L) sw.(sw_R)
  end.

Definition isR00_Z2 (s : Stack) : bool :=
  match s with
  | SBr z0 a0 k0 (SBr z1 _ _ _) => eq0 z0 && eq0 a0 && eq0 k0 && eq2 z1
  | SBr z0 a0 k0 (SWR _ _) => eq0 z0 && eq0 a0 && eq0 k0
  | _ => false
  end.

Definition isR00_20 (s : Stack) : bool :=
  match s with
  | SBr z0 a0 k0 (SBr z1 a1 _ _) => eq0 z0 && eq0 a0 && eq0 k0 && eq2 z1 && eq0 a1
  | _ => false
  end.

Definition isWallL1Tail (s : Stack) : bool :=
  match s with
  | SBr z1 a1 k1 (SBr z2 a2 k2 (SBr z3 a3 k3 (SBr z4 a4 k4 SNil))) =>
      eq1 z1 && eq1 a1 && eq1 k1 &&
      eq4 z2 && eq1 a2 && eq0 k2 &&
      eq1 z3 && eq1 a3 && eq0 k3 &&
      eq1 z4 && eq5 a4 && eq0 k4
  | _ => false
  end.

Fixpoint sweepAL258 (Ls : Stack) (st : N) (Rs : Stack) : SweepAL258Res :=
  match Ls with
  | SNil | SWR _ _ | SFCR _ => mkSweepAL258 st Ls Rs
  | SWL km Ltl =>
      if eq0 st then
        match popBr1 Rs with
        | PopOk zr ar Rr =>
            let R0 := coalBr 2 5 0 (coalBr 0 0 0 (coalBr (zr + 2) ar 0 Rr)) in
            let R1 := coalBr 0 0 0 (coalBr 2 0 1 R0) in
            if eq0 km then sweepAL258 Ltl 1 R1
            else
              let km' := km - 1 in
              let R1_tail := coalBr 2 0 1 (coalBr 2 5 0 (coalBr 0 0 0 (coalBr (zr + 2) ar 0 Rr))) in
              let R2 := pushBrR 2 3 0 R1_tail in
              let R3 := pushWROpt km' R2 in
              let R4 := coalBr 0 0 0 (coalBr 2 0 1 (coalBr 2 5 0 (coalBr 0 0 0 R3))) in
              sweepAL258 Ltl 1 R4
        | PopEmpty => mkSweepAL258 0 Ls Rs
        end
      else if eq1 st then
        match Rs with
        | SBr zr ar kr Rrest =>
            if eq0 zr && eq0 ar then
              let R0 := decTok 0 0 kr Rrest in
              let R1 := pushBrR 2 3 0 R0 in
              let R2 := pushWROpt km R1 in
              let R3 := coalBr 0 0 0 (coalBr 2 0 1 (coalBr 2 5 0 (coalBr 0 0 0 R2))) in
              sweepAL258 Ltl 1 R3
            else mkSweepAL258 1 Ls Rs
        | _ => mkSweepAL258 1 Ls Rs
        end
      else mkSweepAL258 st Ls Rs
  | SBr zl al kl Ltl =>
      if eq0 st then
        if eq1 zl && eq1 al then
          match popBr1 Rs with
          | PopEmpty => mkSweepAL258 0 Ls Rs
          | PopOk zr ar Rr =>
              let R1 := coalBr (zr + 2) ar 0 Rr in
              let R2 := pushBrROpt 2 0 kl R1 in
              sweepAL258 Ltl 0 (coalBr 0 0 0 R2)
          end
        else if eq4 zl && eq1 al && isR00_Z2 Rs then
          match Rs with
          | SBr _ _ _ Rtl =>
              match popBr1 Rtl with
              | PopOk zr1 ar Rr =>
                  if eq2 zr1 then
                    let R1 := coalBr 0 ar 0 Rr in
                    let R2 := pushBrROpt 0 5 kl R1 in
                    let R3 := coalBr 0 0 0 (coalBr 2 5 0 R2) in
                    sweepAL258 Ltl 0 R3
                  else mkSweepAL258 0 Ls Rs
              | PopEmpty => mkSweepAL258 0 Ls Rs
              end
          | _ => mkSweepAL258 0 Ls Rs
          end
        else if eq4 zl && (eq4 al || eq7 al) && eq0 kl && isR00_Z2 Rs then
          match Rs with
          | SBr _ _ _ Rtl =>
              match popBr1 Rtl with
              | PopOk zr1 ar Rr =>
                  if eq2 zr1 then
                    let R3 := coalBr 0 0 0 (coalBr 2 5 0 (coalBr 0 ar 0 Rr)) in
                    let nst := if eq4 al then 1 else 2 in
                    sweepAL258 Ltl nst R3
                  else mkSweepAL258 0 Ls Rs
              | PopEmpty => mkSweepAL258 0 Ls Rs
              end
          | _ => mkSweepAL258 0 Ls Rs
          end
        else if eq7 zl && (eq1 al || eq4 al || eq7 al) && eq0 kl then
          match Rs with
          | SBr z0 a0 k0 (SBr z1 a1 k1 Rtl1) =>
              if eq0 z0 && eq0 a0 && eq0 k0 && eq2 z1 && eq0 a1 && (1 <=? k1) then
                let R2 := if (k1 <=? 1) then Rtl1 else SBr 2 0 (k1 - 2) Rtl1 in
                match popBr1 R2 with
                | PopOk zr3 ar3 Rr =>
                    if eq2 zr3 then
                      let R3 := coalBr 0 0 0 (coalBr 2 8 0 (coalBr 0 2 1 (coalBr 0 ar3 0 Rr))) in
                      let nst := if eq1 al then 0 else if eq4 al then 1 else 2 in
                      sweepAL258 Ltl nst R3
                    else mkSweepAL258 0 Ls Rs
                | PopEmpty => mkSweepAL258 0 Ls Rs
                end
              else mkSweepAL258 0 Ls Rs
          | _ => mkSweepAL258 0 Ls Rs
          end
        else if eq1 zl && eq4 al && isR00_20 Rs then
          match Rs with
          | SBr _ _ _ (SBr _ _ kr2 Rr) =>
              if eq0 kl then
                if hasBrHead Ltl then
                  sweepAL258 Ltl 0 (coalBr 0 3 0 (SBr 2 0 (kr2 + 1) Rr))
                else
                  sweepAL258 Ltl 1 (coalBr 0 0 0 (coalBr 2 0 0 (SBr 2 0 kr2 Rr)))
              else
                mkSweepAL258 0 (SBr 1 4 (kl - 1) Ltl) (coalBr 0 3 0 (SBr 2 0 (kr2 + 1) Rr))
          | _ => mkSweepAL258 0 Ls Rs
          end
        else if eq1 zl && eq4 al then
          match popBr1 Rs with
          | PopEmpty => mkSweepAL258 1 (decTok 1 4 kl Ltl) (coalBr 0 0 0 SNil)
          | PopOk zr ar Rr =>
              if eq0 kl then sweepAL258 Ltl 1 (coalBr 0 0 0 (coalBr (zr + 2) ar 0 Rr))
              else sweepAL258 Ltl 1 (coalBr 0 0 0 (pushBrR 2 3 (kl - 1) (coalBr (zr + 2) ar 0 Rr)))
          end
        else if eq1 zl && eq7 al && eq0 kl then
          match popBr1 Rs with
          | PopEmpty => mkSweepAL258 2 Ltl (coalBr 0 0 0 SNil)
          | PopOk zr ar Rr => sweepAL258 Ltl 2 (coalBr 0 0 0 (coalBr (zr + 2) ar 0 Rr))
          end
        else mkSweepAL258 0 Ls Rs
      else if eq1 st then
        if eq1 zl && eq1 al && negb (isWallL1Tail Ls) then
          match Rs with
          | SBr zr ar kr Rr =>
              if eq0 zr && eq0 ar && eq0 kr then
                let R1 := pushBrR 2 3 0 Rr in
                let R2 :=
                  if eq0 kl then coalBr 0 0 0 R1
                  else coalBr 0 0 0 (pushBrROpt 2 0 (kl - 1) (coalBr 2 0 0 R1)) in
                sweepAL258 Ltl 0 R2
              else mkSweepAL258 1 Ls Rs
          | _ => mkSweepAL258 1 Ls Rs
          end
        else if eq1 zl && eq4 al then
          match Rs with
          | SBr zr ar kr Rr =>
              if eq0 zr && eq0 ar && eq0 kr then
                let R1 := coalBr 0 0 0 (pushBrR 2 3 kl Rr) in
                sweepAL258 Ltl 1 R1
              else mkSweepAL258 1 Ls Rs
          | _ => mkSweepAL258 1 Ls Rs
          end
        else if eq1 zl && eq7 al && eq0 kl then
          match Rs with
          | SBr zr ar kr Rr =>
              if eq0 zr && eq0 ar && eq0 kr then
                sweepAL258 Ltl 2 (coalBr 0 0 0 (pushBrR 2 3 0 Rr))
              else mkSweepAL258 1 Ls Rs
          | _ => mkSweepAL258 1 Ls Rs
          end
        else if eq4 zl && (eq1 al || eq4 al || eq7 al) && eq0 kl then
          match Rs with
          | SBr z0 a0 k0 Rtl0 =>
              if eq0 z0 && eq0 a0 && eq0 k0 then
                match popBr1 Rtl0 with
                | PopOk z1 a1 Rtl1 =>
                    if eq2 z1 && eq0 a1 then
                      match popBr1 Rtl1 with
                      | PopOk z2 a2 Rr =>
                          if eq2 z2 then
                            let nst := if eq1 al then 0 else if eq4 al then 1 else 2 in
                            let R_out := coalBr 0 0 0 (coalBr 2 8 0 (coalBr 0 2 0 (coalBr 0 a2 0 Rr))) in
                            sweepAL258 Ltl nst R_out
                          else mkSweepAL258 1 Ls Rs
                      | PopEmpty => mkSweepAL258 1 Ls Rs
                      end
                    else if eq2 z1 && eq3 a1 then
                      match popBr1 Rtl1 with
                      | PopOk z2 a2 Rtl2 =>
                          if eq2 z2 && eq0 a2 then
                            match popBr1 Rtl2 with
                            | PopOk z3 a3 Rr =>
                                if eq2 z3 then
                                  let nst := if eq1 al then 0 else if eq4 al then 1 else 2 in
                                  let R_out := coalBr 0 0 0 (coalBr 2 8 0 (pushBrR 0 5 0 (coalBr 0 2 0 (coalBr 0 a3 0 Rr)))) in
                                  sweepAL258 Ltl nst R_out
                                else mkSweepAL258 1 Ls Rs
                            | PopEmpty => mkSweepAL258 1 Ls Rs
                            end
                          else mkSweepAL258 1 Ls Rs
                      | PopEmpty => mkSweepAL258 1 Ls Rs
                      end
                    else mkSweepAL258 1 Ls Rs
                | PopEmpty => mkSweepAL258 1 Ls Rs
                end
              else mkSweepAL258 1 Ls Rs
          | _ => mkSweepAL258 1 Ls Rs
          end
        else mkSweepAL258 1 Ls Rs
      else if eq2 st then
        if eq1 zl && eq1 al then
          match Rs with
          | SBr zr0 ar0 kr0 (SBr zr1 ar1 kr1 Rt) =>
              if eq0 zr0 && eq0 ar0 && eq0 kr0 && eq2 zr1 && eq0 ar1 then
                let Rr := decTok 2 0 kr1 Rt in
                let R_base := coalBr 2 6 0 (coalBr 2 0 0 Rr) in
                let R2 :=
                  if eq0 kl then coalBr 0 0 0 R_base
                  else coalBr 0 0 0 (pushBrROpt 2 0 (kl - 1) (coalBr 2 0 0 R_base)) in
                sweepAL258 Ltl 0 R2
              else mkSweepAL258 2 Ls Rs
          | _ => mkSweepAL258 2 Ls Rs
          end
        else if eq1 zl && (eq4 al || eq7 al) && eq0 kl then
          match Rs with
          | SBr zr0 ar0 kr0 (SBr zr1 ar1 kr1 Rt) =>
              if eq0 zr0 && eq0 ar0 && eq0 kr0 && eq2 zr1 && eq0 ar1 then
                let Rr := decTok 2 0 kr1 Rt in
                let R_out := coalBr 0 0 0 (coalBr 2 6 0 (coalBr 2 0 0 Rr)) in
                let nst := if eq4 al then 1 else 2 in
                sweepAL258 Ltl nst R_out
              else mkSweepAL258 2 Ls Rs
          | _ => mkSweepAL258 2 Ls Rs
          end
        else mkSweepAL258 2 Ls Rs
      else mkSweepAL258 st Ls Rs
  end.

Definition stepMacroAL5 (Ls Rs : Stack) : StepOut :=
  let '(mkSweepAL258 swSt swL swR) := sweepAL258 Ls 1 Rs in
  let l1 := if eq0 swSt then 2 else if eq1 swSt then 5 else 8 in
  stepMicroAL l1 swL swR.

Definition stepAL2Core (Ls Rs : Stack) : StepOut :=
  let '(mkSweepAL258 swSt swL swR) := sweepAL258 Ls 0 Rs in
  let l1 := if eq0 swSt then 2 else if eq1 swSt then 5 else 8 in
  stepMicroAL l1 swL swR.

Definition isNonNilStack (s : Stack) : bool :=
  match s with SNil => false | _ => true end.

Fixpoint sweepAL4Local (Ls Rloc : Stack) : SweepRes :=
  match Ls with
  | SBr zl al kl Lr =>
      if eq1 zl && eq1 al then
        sweepAL4Local Lr (coalBr 0 2 kl Rloc)
      else if eq1 zl && eq4 al then
        sweepAL4Local Lr (coalBr 0 5 kl Rloc)
      else if eq1 zl && eq7 al && rHead0ArGe2 Rloc then
        sweepAL4Local Lr (coalBr 0 8 kl Rloc)
      else mkSweep Ls Rloc
  | SWL km Ltl =>
      mkSweep (SBr 4 1 0 (unfoldWLRest km Ltl)) (coalBr 0 2 1 Rloc)
  | _ => mkSweep Ls Rloc
  end.

Definition isOnlyBr000 (s : Stack) : bool :=
  match s with
  | SBr z a k SNil => eq0 z && eq0 a && eq0 k
  | _ => false
  end.

Definition finishLocalEL3 (Rloc2 : Stack) (st0 : N) (L3 : Stack) : LocalEL3Res :=
  let swE := sweepE Rloc2 st0 L3 true in
  match swE.(swe_R) with
  | SNil => LELOk false swE.(swe_st) swE.(swe_L)
  | _ =>
      if isOnlyBr000 swE.(swe_R) && (swE.(swe_st) <=? 2) then
        LELOk true swE.(swe_st) swE.(swe_L)
      else LELNone
  end.

Definition localAL4ToEL3 (Ltail : Stack) (z1 a1 : N) : LocalEL3Res :=
  let Rloc0 := coalBr 0 2 0 (SBr z1 a1 0 SNil) in
  let sw4 := sweepAL4Local Ltail Rloc0 in
  match sw4.(sw_L), sw4.(sw_R) with
  | SBr zl al kl Lr, SBr zr ar kr Rtl_loc =>
      if eq0 zr && (eq2 ar || eq5 ar || eq8 ar) then
        let Rloc2 := decTok 0 ar kr Rtl_loc in
        let st0 := if eq2 ar then 0 else if eq5 ar then 1 else 2 in
        if eq4 zl && eq1 al then
          finishLocalEL3 Rloc2 st0 (pushBrL 1 4 0 (decTok 4 1 kl Lr))
        else if eq4 zl && eq4 al then
          finishLocalEL3 Rloc2 st0 (pushBrL 1 7 0 (decTok 4 4 kl Lr))
        else if eq7 zl && eq1 al then
          finishLocalEL3 Rloc2 st0 (pushBrL 1 2 0 (pushBrL 2 1 0 (decTok 7 1 kl Lr)))
        else if eq1 zl && eq2 al && eq0 kl then
          match Lr with
          | SBr z2 a2 k2 Lr2 =>
              if eq2 z2 && eq1 a2 then
                finishLocalEL3 Rloc2 st0 (pushBrL 4 4 0 (decTok 2 1 k2 Lr2))
              else LELNone
          | _ => LELNone
          end
        else LELNone
      else LELNone
  | _, _ => LELNone
  end.

Definition drain20Node (k20 : N) (Rnext Ls : Stack) (moved : bool) : OdomStep1Res :=
  let '(mkRun11 m ptl) := popRun11L Ls 0 in
  match addCarryBits (bitsOfN k20) 0 1 (k20 + 1) ptl with
  | mkCarry 0 _ => OSStop (OMPend 0 0) Ls (SBr 2 0 k20 Rnext) moved
  | mkCarry used actl =>
      let L1 := push11Count (m + used) actl in
      let rLeft := (k20 + 1) - used in
      if eq0 rLeft then OSCont (OMPend 0 0) L1 true
      else OSStop (OMPend 0 0) L1 (coalBr 2 0 (rLeft - 1) Rnext) true
  end.

Definition odomStepEL3 (st zr ar kr : N) (Rnext Ls : Stack) (moved : bool) : OdomStep1Res :=
  if eq0 st then
    if eq0 zr && eq2 ar then OSCont (OMEL3 0) (pushBrL 1 1 kr Ls) true
    else if eq0 zr && eq5 ar then OSCont (OMEL3 1) (pushBrLOpt 4 1 kr (pushBrL 1 1 0 Ls)) true
    else if eq0 zr && eq8 ar then OSCont (OMEL3 2) (pushBrLOpt 7 1 kr (pushBrL 1 1 0 Ls)) true
    else if eq0 zr && eq3 ar && eq0 kr then OSCont (OMEL3 3) (pushBrL 1 1 0 Ls) true
    else if eq0 zr && eq0 ar && eq0 kr then OSCont (OMEL3_00 0) Ls moved
    else OSStop (OMEL3 0) Ls (SBr zr ar kr Rnext) moved
  else if eq1 st then
    if eq0 zr && eq5 ar then OSCont (OMEL3 1) (pushBrL 4 1 kr Ls) true
    else if eq0 zr && eq2 ar then OSCont (OMEL3 0) (pushBrLOpt 1 1 kr (pushBrL 4 1 0 Ls)) true
    else if eq0 zr && eq8 ar then OSCont (OMEL3 2) (pushBrLOpt 7 1 kr (pushBrL 4 1 0 Ls)) true
    else if eq0 zr && eq3 ar && eq0 kr then OSCont (OMEL3 3) (pushBrL 4 1 0 Ls) true
    else if eq0 zr && eq0 ar && eq0 kr then OSCont (OMEL3_00 1) Ls moved
    else OSStop (OMEL3 1) Ls (SBr zr ar kr Rnext) moved
  else if eq2 st then
    if eq0 zr && eq8 ar then OSCont (OMEL3 2) (pushBrL 7 1 kr Ls) true
    else if eq0 zr && eq2 ar then OSCont (OMEL3 0) (pushBrLOpt 1 1 kr (pushBrL 7 1 0 Ls)) true
    else if eq0 zr && eq5 ar then OSCont (OMEL3 1) (pushBrLOpt 4 1 kr (pushBrL 7 1 0 Ls)) true
    else if eq0 zr && eq3 ar && eq0 kr then OSCont (OMEL3 3) (pushBrL 7 1 0 Ls) true
    else if eq0 zr && eq0 ar && eq0 kr then OSCont (OMEL3_00 2) Ls moved
    else OSStop (OMEL3 2) Ls (SBr zr ar kr Rnext) moved
  else if eq3 st then
    if eq2 zr && eq3 ar then OSCont (OMEL3 3) (pushBrL 1 4 kr Ls) true
    else if eq2 zr && eq2 ar && eq0 kr then OSCont (OMEL3 0) (pushBrL 1 4 0 Ls) true
    else if eq2 zr && eq5 ar && eq0 kr then OSCont (OMEL3 1) (pushBrL 1 4 0 Ls) true
    else if eq2 zr && eq8 ar && eq0 kr then OSCont (OMEL3 2) (pushBrL 1 4 0 Ls) true
    else if eq2 zr && eq0 ar then
      let L2 := pushBrL 1 4 0 Ls in
      if eq0 kr then OSCont (OMEL3 4) L2 true
      else if eq1 kr then OSCont (OMPend 0 0) L2 true
      else drain20Node (kr - 2) Rnext L2 true
    else OSStop (OMEL3 3) Ls (SBr zr ar kr Rnext) moved
  else
    if eq0 kr && (2 <=? zr) then OSCont (OMPend (zr - 2) ar) Ls true
    else OSStop (OMEL3 st) Ls (SBr zr ar kr Rnext) moved.

Definition odomStepEL3_00 (st zr ar kr : N) (Rnext Ls : Stack) (moved : bool) : OdomStep1Res :=
  let lz := if eq0 st then 1 else if eq1 st then 4 else 7 in
  if eq0 kr then
    if (2 <=? zr) then OSCont (OMPend (zr - 2) ar) (pushBrL lz 1 0 Ls) true
    else OSStop (OMEL3_00 st) Ls (SBr zr ar 0 Rnext) moved
  else
    if eq2 zr && eq0 ar then drain20Node (kr - 1) Rnext (pushBrL lz 1 0 Ls) true
    else OSStop (OMEL3_00 st) Ls (SBr zr ar kr Rnext) moved.

Definition odomStep1 (mode : OdomMode) (zr ar kr : N) (Rnext Ls : Stack) (moved : bool) : OdomStep1Res :=
  match mode with
  | OMNone =>
      if eq0 kr && negb (eq0 zr) then OSCont (OMPend (zr - 1) ar) Ls moved
      else OSStop OMNone Ls (SBr zr ar kr Rnext) moved
  | OMPend z1 a1 =>
      if eq0 z1 && eq0 a1 && eq2 zr && eq0 ar then
        drain20Node kr Rnext Ls moved
      else
        match localAL4ToEL3 Ls z1 a1 with
        | LELNone => OSStop (OMPend z1 a1) Ls (SBr zr ar kr Rnext) moved
        | LELOk false stLoc LLoc => odomStepEL3 stLoc zr ar kr Rnext LLoc true
        | LELOk true stLoc LLoc => odomStepEL3_00 stLoc zr ar kr Rnext LLoc true
        end
  | OMEL3 st => odomStepEL3 st zr ar kr Rnext Ls moved
  | OMEL3_00 st => odomStepEL3_00 st zr ar kr Rnext Ls moved
  end.

Definition odomStepWR0 (mode : OdomMode) (Rnext Ls : Stack) (moved : bool) : OdomStep1Res :=
  let R3 := pushBrR 0 0 0 Rnext in
  let R2 := pushBrR 2 5 0 R3 in
  let R1 := pushBrR 2 0 1 R2 in
  match odomStep1 mode 2 3 0 R1 Ls moved with
  | OSStop m Ls' Rs' mv => OSStop m Ls' Rs' mv
  | OSCont m1 L1 mv1 =>
      match odomStep1 m1 2 0 1 R2 L1 mv1 with
      | OSStop m Ls' Rs' mv => OSStop m Ls' Rs' mv
      | OSCont m2 L2 mv2 =>
          match odomStep1 m2 2 5 0 R3 L2 mv2 with
          | OSStop m Ls' Rs' mv => OSStop m Ls' Rs' mv
          | OSCont m3 L3 mv3 => odomStep1 m3 0 0 0 Rnext L3 mv3
          end
      end
  end.

Fixpoint sweepOdom1 (Rs : Stack) (mode : OdomMode) (Ls : Stack) (moved : bool) : OdomOut :=
  match Rs with
  | SNil =>
      match mode with
      | OMPend z1 a1 =>
          match localAL4ToEL3 Ls z1 a1 with
          | LELNone => mkOdomOut (OMPend z1 a1) Ls SNil moved
          | LELOk false stLoc LLoc => mkOdomOut (OMEL3 stLoc) LLoc SNil true
          | LELOk true stLoc LLoc => mkOdomOut (OMEL3_00 stLoc) LLoc SNil true
          end
      | _ => mkOdomOut mode Ls SNil moved
      end
  | SBr zr ar kr Rnext =>
      match odomStep1 mode zr ar kr Rnext Ls moved with
      | OSCont mode' Ls' mv' => sweepOdom1 Rnext mode' Ls' mv'
      | OSStop mode' Ls' Rs' mv' => mkOdomOut mode' Ls' Rs' mv'
      end
  | SWR km Rnext =>
      if eq0 km then
        match odomStepWR0 mode Rnext Ls moved with
        | OSCont mode' Ls' mv' => sweepOdom1 Rnext mode' Ls' mv'
        | OSStop mode' Ls' Rs' mv' => mkOdomOut mode' Ls' Rs' mv'
        end
      else mkOdomOut mode Ls Rs moved
  | SWL _ _ => mkOdomOut mode Ls Rs moved
  | SFCR fc =>
      match mode with
      | OMPend z1 a1 =>
          match localAL4ToEL3 Ls z1 a1 with
          | LELNone => mkOdomOut (OMPend z1 a1) Ls (SFCR fc) moved
          | LELOk false stLoc LLoc => mkOdomOut (OMEL3 stLoc) LLoc (SFCR fc) true
          | LELOk true stLoc LLoc => mkOdomOut (OMEL3_00 stLoc) LLoc (SFCR fc) true
          end
      | _ => mkOdomOut mode Ls (SFCR fc) moved
      end
  end.

Definition materializeOdomOut (mode : OdomMode) (Ls Rs : Stack) : StepOut :=
  match mode with
  | OMNone => SOAL 0 (pushBrL 0 1 0 Ls) (pushBrR 0 2 0 Rs)
  | OMPend z1 a1 => SOAL 0 (pushBrL 0 1 0 Ls) (pushBrR 0 2 0 (pushBrR (z1 + 1) a1 0 Rs))
  | OMEL3 st => SOEL 3 (sweepRM1 st) Ls Rs
  | OMEL3_00 st => SOEL 3 (sweepRM1 st) Ls (pushBrR 0 0 0 Rs)
  end.

Definition isWallL1 (s : Stack) : bool :=
  match s with
  | SBr z1 a1 k1 (SBr z2 a2 k2 (SBr z3 a3 k3 (SBr z4 a4 k4 (SBr z5 a5 k5 SNil)))) =>
      eq2 z1 && eq1 a1 && eq0 k1 &&
      eq1 z2 && eq1 a2 && eq0 k2 &&
      eq4 z3 && eq1 a3 && eq0 k3 &&
      eq1 z4 && eq1 a4 && eq0 k4 &&
      eq1 z5 && eq5 a5 && eq0 k5
  | _ => false
  end.

Definition parseWallL1R (s : Stack) : WallL1RRes :=
  match s with
  | SBr z1 a1 k1 (SBr z2 a2 k2 (SBr z3 a3 k3 (SBr z4 a4 k4 (SBr z5 a5 k5 tail)))) =>
      if eq0 z1 && eq2 a1 && eq0 k1 &&
         eq0 z2 && eq0 a2 && eq0 k2 &&
         eq2 z3 && eq0 a3 && eq1 k3 &&
         eq2 z4 && eq5 a4 && eq0 k4 &&
         eq0 z5 && eq0 a5 && eq0 k5 then WL1RSome tail
      else WL1RNone
  | _ => WL1RNone
  end.

Definition m4ExitHead (al : N) (L0 : Stack) : Stack :=
  let tail := pushBrL 1 1 1 (pushBrL 4 1 0 (pushBrL 1 1 0 (pushBrL 1 (al + 3) 0 L0))) in
  pushBrL 0 1 0 (pushBrL 1 1 0 (pushBrL 4 1 0 (pushBrL 1 1 0 (pushBrL 4 1 0 tail)))).

Definition finishWallM4Exit (km_wR : N) (Rrest : Stack) : StepOut :=
  let R_out := pushBrR 0 2 0 (pushBrR 1 5 0 (pushBrR 0 0 0 Rrest)) in
  if eq0 km_wR then SOAL 0 (m4ExitHead 2 SNil) R_out
  else
    let km := km_wR - 1 in
    let L1 := pushBrL 1 1 1 (pushBrL 4 1 0 (pushBrL 1 1 0 (pushBrL 1 5 0 SNil))) in
    let L2 := pushWLOpt km L1 in
    SOAL 0 (m4ExitHead 1 L2) R_out.

Definition tryWallL1 (Ls Rs : Stack) : option StepOut :=
  if isWallL1 Ls then
    match parseWallL1R Rs with
    | WL1RSome (SWR km Rrest) => Some (finishWallM4Exit (km + 1) Rrest)
    | WL1RSome tail => Some (finishWallM4Exit 0 tail)
    | WL1RNone => None
    end
  else None.

Definition tryWallM4 (Ls Rs : Stack) : option StepOut :=
  match Ls, Rs with
  | SNil, SBr zr ar kr (SWR km Rrest) =>
      if eq0 zr && eq3 ar && eq0 kr && negb (eq0 km) then
        Some (finishWallM4Exit (km - 1) Rrest)
      else None
  | _, _ => None
  end.

Definition tryRetAL0 (Ls Rs : Stack) : option StepOut :=
  match Rs with
  | SBr zr0 ar0 kr0 R1 =>
      if eq0 zr0 && eq9 ar0 && eq0 kr0 then
        match Ls, R1 with
        | SBr zl0 al0 kl0 Ltl, SBr zr1 ar1 kr1 Rt =>
            if eq2 zl0 && eq1 al0 && eq0 kl0 && eq2 zr1 && eq0 ar1 then
              let Rb := decTok 2 0 kr1 Rt in
              let L_out := pushBrL 1 2 0 (pushBrL 2 1 0 (pushBrL 1 1 0 Ltl)) in
              Some (SOEL 3 2 L_out Rb)
            else None
        | _, _ => None
        end
      else if eq0 zr0 && eq2 ar0 && eq0 kr0 then
        match Ls, R1 with
        | SBr zl0 al0 kl0 (SBr zl1 al1 kl1 Ltl), SBr zr1 ar1 kr1 (SBr zr2 ar2 kr2 Rt) =>
            if eq3 zl0 && eq2 al0 && eq0 kl0 && eq1 zl1 &&
               eq1 zr1 && eq0 ar1 && eq0 kr1 && eq2 zr2 && eq0 ar2 then
              let Lb := decTok 1 al1 kl1 Ltl in
              let Rb := decTok 2 0 kr2 Rt in
              let R_out := pushBrR 0 0 0 (pushBrR 2 8 0 (pushBrR 0 2 0 (pushBrR 0 0 0 Rb))) in
              Some (SOAL (al1 + 1) Lb R_out)
            else None
        | _, _ => None
        end
      else if eq0 zr0 && eq0 ar0 && eq0 kr0 then
        match Ls with
        | SBr zl0 al0 kl0 L1 =>
            if eq2 zl0 && eq1 al0 && eq0 kl0 then
              match L1 with
              | SBr zl1 al1 kl1 Ltl =>
                  if eq1 zl1 then
                    let Lb := decTok 1 al1 kl1 Ltl in
                    match R1 with
                    | SBr zr1 ar1 kr1 (SBr zr2 ar2 k20 Rt) =>
                        if eq2 zr1 && eq3 ar1 && eq0 kr1 && eq2 zr2 && eq0 ar2 then
                          match popBr1 (decTok 2 0 k20 Rt) with
                          | PopOk zp ap Rr =>
                              if eq2 zp then
                                let R_out := pushBrR 0 0 0 (pushBrR 2 0 0 (pushBrR 2 8 0 (pushBrR 0 2 0 (pushBrR 0 ap 0 Rr)))) in
                                Some (SOAL (al1 + 1) Lb R_out)
                              else None
                          | PopEmpty => None
                          end
                        else if eq2 zr1 && eq5 ar1 && eq0 kr1 && eq0 zr2 && eq0 ar2 && eq0 k20 then
                          match Rt with
                          | SBr zr3 ar3 k20' Rt2 =>
                              if eq2 zr3 && eq0 ar3 then
                                match popBr1 (decTok 2 0 k20' Rt2) with
                                | PopOk zp ap Rr =>
                                    if eq2 zp then
                                      let R_out := pushBrR 0 0 0 (pushBrR 2 0 0 (pushBrR 2 8 0 (pushBrR 0 2 1 (pushBrR 0 ap 0 Rr)))) in
                                      Some (SOAL (al1 + 1) Lb R_out)
                                    else None
                                | PopEmpty => None
                                end
                              else None
                          | _ => None
                          end
                        else None
                    | _ => None
                    end
                  else None
              | _ => None
              end
            else if eq2 zl0 && eq4 al0 then
              match R1 with
              | SBr zr1 ar1 k20 Rt =>
                  if eq2 zr1 && eq0 ar1 then
                    match popBr1 (decTok 2 0 k20 Rt) with
                    | PopOk zp ap Rr =>
                        if eq2 zp then
                          let Lb := decTok 2 4 kl0 L1 in
                          let R_out := pushBrR 0 0 0 (pushBrR 2 5 0 (pushBrR 0 ap 0 Rr)) in
                          Some (SOAL 5 Lb R_out)
                        else None
                    | PopEmpty => None
                    end
                  else None
              | _ => None
              end
            else None
        | _ => None
        end
      else None
  | _ => None
  end.

Definition tryFastAL0 (Ls Rs : Stack) : option StepOut :=
  match tryWallL1 Ls Rs with
  | Some out => Some out
  | None =>
      match tryWallM4 Ls Rs with
      | Some out => Some out
      | None =>
          match tryRetAL0 Ls Rs with
          | Some out => Some out
          | None =>
              match Rs with
              | SBr zr ar kr Rtl =>
                  if eq0 zr && eq2 ar && eq2 kr then
                    match parseM4L Ls, parseM4R Rtl with
                    | M4LSome al m4 Lrest, M4RSome km Rrest =>
                        let L0 := decTok 4 al m4 Lrest in
                        let L1 := pushBrL 1 1 1 (pushBrL 4 1 0 (pushBrL 1 1 0 (pushBrL 1 (al + 3) 0 L0))) in
                        let L2 := pushWLOpt km L1 in
                        let Rs' := pushBrR 0 2 0 (pushBrR 1 5 0 (pushBrR 0 0 0 Rrest)) in
                        Some (SOAL 0 (m4ExitHead 1 L2) Rs')
                    | _, _ => None
                    end
                  else if eq0 zr && eq2 ar && eq0 kr then
                    match Ls with
                    | SBr zl0 al0 kl0 Ltail =>
                        if eq0 zl0 && eq1 al0 && eq0 kl0 && isNonNilStack Ltail then
                          let od := sweepOdom1 Rtl OMNone Ltail false in
                          if od.(od_moved) then
                            Some (materializeOdomOut od.(od_mode) od.(od_L) od.(od_R))
                          else if rHeadZGe1 Rtl then
                            match popBr1 Rtl with
                            | PopOk zr1 ar1 Rr =>
                                if negb (eq0 zr1) then
                                  Some (stepAL4Core Ltail (pushBrR 0 2 0 (pushBrR (zr1 - 1) ar1 0 Rr)))
                                else None
                            | PopEmpty => None
                            end
                          else None
                        else None
                    | _ => None
                    end
                  else None
              | _ => None
              end
          end
      end
  end.

Definition stepAL0Core (Ls Rs : Stack) : StepOut :=
  match tryFastAL0 Ls Rs with
  | Some out => out
  | None => stepMicroAL 0 Ls Rs
  end.

Definition stepMacroAL8 (Ls Rs : Stack) : StepOut :=
  match popBr1 Ls with
  | PopOk zl al Ltl =>
      if eq1 zl && eq1 al then
        match Rs with
        | SBr zr0 ar0 kr0 (SBr zr1 ar1 kr1 Rt) =>
            if eq0 zr0 && eq0 ar0 && eq0 kr0 && eq2 zr1 && eq0 ar1 then
              let Rr := decTok 2 0 kr1 Rt in
              let R_out := pushBrR 0 0 0 (pushBrR 2 6 0 (pushBrR 2 0 0 Rr)) in
              SOAL 2 Ltl R_out
            else stepMicroAL 8 Ls Rs
        | _ => stepMicroAL 8 Ls Rs
        end
      else stepMicroAL 8 Ls Rs
  | PopEmpty => stepMicroAL 8 Ls Rs
  end.

Definition outToBS (o : StepOut) : BaseState :=
  match o with
  | SOEL l1 rm1 Ls Rs => BSSegEL l1 rm1 Ls Rs
  | SOAL l1 Ls Rs => BSSegAL l1 Ls Rs
  | SOHalt l1 r1 Ls Rs => BSHaltF1 l1 r1 Ls Rs
  end.

(* ========================================================================== *)
(* Section 6: FChain Absorption & Single-Pass Ripple Transducer (stepRip)     *)
(* ========================================================================== *)

(* Try to absorb up to (k + 1) copies of (4, 1) from (SBr 4 1 k tl).
   Recurses structurally on the positive value p of fcCOut fc! *)
Fixpoint absorb41_go (p : positive) (fc : FChain) (k : N) : FChain * option N :=
  match p with
  | xO p' =>
      let fc' := fcPush2 fc 0 in
      match k with
      | N0 => (fc', None)
      | Npos _ => absorb41_go p' fc' (k - 1)
      end
  | _ => (fc, Some k)
  end.

Definition absorb41_all (fc : FChain) (k : N) : FChain * option N :=
  match fcCOut fc with
  | N0 => (fc, Some k)
  | Npos p => absorb41_go p fc k
  end.

Fixpoint absorbSlots (fc : FChain) (s : Stack) : FChain * Stack :=
  match s with
  | SBr z a km rest =>
      if eq1 z && eq1 a then
        match rest with
        | SBr z0 a0 k0 tl =>
            if eq4 z0 && eq1 a0 then
              let m := km + 1 in
              if eq0 ((fcCOut fc + m) mod 2) then
                let fc1 := fcPush2 fc m in
                if eq0 k0 then absorbSlots fc1 tl
                else
                  match absorb41_all fc1 (k0 - 1) with
                  | (fc2, None) => absorbSlots fc2 tl
                  | (fc2, Some rem) => (fc2, SBr 4 1 rem tl)
                  end
              else (fc, s)
            else if eq7 z0 && eq1 a0 then
              if (1 <=? km) then
                let m := km + 1 in
                if eq0 ((fcCOut fc + (m - 2)) mod 4) then
                  let fc1 := fcPush4 fc m in
                  if eq0 k0 then absorbSlots fc1 tl
                  else (fc1, SBr 7 1 (k0 - 1) tl)
                else (fc, s)
              else (fc, s)
            else (fc, s)
        | _ => (fc, s)
        end
      else if eq4 z && eq1 a then
        if eq0 ((fcCOut fc + 0) mod 2) then
          let fc1 := fcPush2 fc 0 in
          if eq0 km then absorbSlots fc1 rest
          else
            match absorb41_all fc1 (km - 1) with
            | (fc2, None) => absorbSlots fc2 rest
            | (fc2, Some rem) => (fc2, SBr 4 1 rem rest)
            end
        else (fc, s)
      else (fc, s)
  | _ => (fc, s)
  end.

Definition wallTail : Stack := SBr 1 1 1 (SBr 4 1 0 (SBr 1 1 0 (SBr 1 5 0 SNil))).

Definition isWallTail (s : Stack) : bool :=
  match s with
  | SBr z1 a1 k1 (SBr z2 a2 k2 (SBr z3 a3 k3 (SBr z4 a4 k4 SNil))) =>
      eq1 z1 && eq1 a1 && eq1 k1 &&
      eq4 z2 && eq1 a2 && eq0 k2 &&
      eq1 z3 && eq1 a3 && eq0 k3 &&
      eq1 z4 && eq5 a4 && eq0 k4
  | _ => false
  end.

Definition push11L (n : N) (tl : Stack) : Stack :=
  if eq0 n then tl else pushBrL 1 1 (n - 1) tl.

Fixpoint normWLLocal (s : Stack) : Stack :=
  match s with
  | SNil => SNil
  | SWL km wt => SWL km wt
  | SWR k t => SWR k t
  | SFCR fc => SFCR fc
  | SBr z a k t =>
      if eq1 z && eq1 a then pushBrL 1 1 k (normWLLocal t)
      else coalBr z a k (normWLLocal t)
  end.

Definition wallBaseSt1 (km : N) : Stack :=
  SBr 1 1 0 (SBr 1 4 0 (SBr 1 1 1 (SBr 1 4 0 (SBr 1 1 0 (SBr 4 1 0 (pushWLOpt km wallTail)))))).

Definition addCarryWall (c : N) (Ls : Stack) : RipOut :=
  if eq0 c then mkRipOut true (normWLLocal Ls)
  else
    let '(mkRun11 mL ptl) := popRun11L Ls 0 in
    let ac := addCarryBits (bitsOfN (c - 1)) 0 1 c ptl in
    if (ac.(cr_used) =? c) then
      mkRipOut true (normWLLocal (push11L mL ac.(cr_tl)))
    else mkRipOut false SNil.

Definition run41RipStep (st : N * list N) : N * list N :=
  let '(c, rs) := st in (c / 2, (c mod 2) :: rs).

Definition run41Rip (j c : N) : N * list N :=
  N.iter j run41RipStep (c, []).

Definition run14RipStep (st : N * list N) : N * list N :=
  let '(c, rs) := st in ((1 + c) / 2, ((1 + c) mod 2) :: rs).

Definition run14Rip (j c : N) : N * list N :=
  N.iter j run14RipStep (c, []).

Definition pushR2RevList (rs : list N) (s : Stack) : Stack :=
  fold_left (fun acc r => pushDig2 r acc) rs s.

Definition startsWith00 (s : Stack) : bool :=
  match s with
  | SBr z _ _ _ => (1 <=? z)
  | SWL _ _ => true
  | _ => false
  end.

Definition pushWLOutRev (rs : list (N * N)) (tl : Stack) : Stack :=
  fold_left (fun acc '(r0, r1) => push11L 1 (pushDig2 r0 (push11L 2 (pushDig2 r1 acc)))) rs tl.

Definition runWLRipStep (st : N * list (N * N)) : N * list (N * N) :=
  let '(c, rs) := st in
  let t0 := 1 + c in
  let c0 := t0 / 2 in
  let r0 := t0 mod 2 in
  let t1 := 3 + c0 in
  let c1 := t1 / 2 in
  let r1 := t1 mod 2 in
  (c1, (r0, r1) :: rs).

Definition runWLRip (j c : N) : N * list (N * N) :=
  N.iter j runWLRipStep (c, []).

Fixpoint stepRip (s : Stack) (mode : RipMode) : RipOut :=
  match s with
  | SNil | SWR _ _ | SFCR _ => mkRipOut false SNil
  | SWL km wt =>
      match mode with
      | RMAfter12 _ _ => mkRipOut false SNil
      | RMAfter14 m cIn =>
          let m' := m + 1 in
          let tot0 := 1 + m' + cIn in
          let c0 := tot0 / 2 in
          let r0 := tot0 mod 2 in
          if isWallTail wt then
            let aw := addCarryWall c0 (wallBaseSt1 km) in
            if aw.(ro_ok) then mkRipOut true (push11L m' (pushDig2 r0 aw.(ro_tl)))
            else mkRipOut false SNil
          else
            let '(cOut, rs) := runWLRip (km + 1) c0 in
            let sub := stepRip wt (RMS1 cOut) in
            if sub.(ro_ok) then mkRipOut true (push11L m' (pushDig2 r0 (pushWLOutRev rs sub.(ro_tl))))
            else mkRipOut false SNil
      | RMS0 m cIn =>
          if isWallTail wt then
            if eq0 km then mkRipOut false SNil
            else
              let km' := km - 1 in
              let m0 := m + 2 in
              let t0 := m0 + cIn in
              let c0 := t0 / 2 in
              let r0 := t0 mod 2 in
              let t1 := 3 + c0 in
              let c1 := t1 / 2 in
              let r1 := t1 mod 2 in
              let aw := addCarryWall c1 (wallBaseSt1 km') in
              if aw.(ro_ok) then
                mkRipOut true (push11L m0 (pushDig2 r0 (push11L 2 (pushDig2 r1 aw.(ro_tl)))))
              else mkRipOut false SNil
          else
            let m0 := m + 2 in
            let t0 := m0 + cIn in
            let c0 := t0 / 2 in
            let r0 := t0 mod 2 in
            let t1 := 3 + c0 in
            let c1 := t1 / 2 in
            let r1 := t1 mod 2 in
            let '(cOut, rs) := runWLRip km c1 in
            let sub := stepRip wt (RMS1 cOut) in
            if sub.(ro_ok) then
              mkRipOut true (push11L m0 (pushDig2 r0 (push11L 2 (pushDig2 r1 (pushWLOutRev rs sub.(ro_tl))))))
            else mkRipOut false SNil
      | RMS1 cIn =>
          if isWallTail wt then
            let aw := addCarryWall cIn (wallBaseSt1 km) in
            if aw.(ro_ok) then mkRipOut true aw.(ro_tl)
            else mkRipOut false SNil
          else
            let '(cOut, rs) := runWLRip (km + 1) cIn in
            let sub := stepRip wt (RMS1 cOut) in
            if sub.(ro_ok) then mkRipOut true (pushWLOutRev rs sub.(ro_tl))
            else mkRipOut false SNil
      | RMS2 cIn =>
          if isWallTail wt then
            if eq0 km then mkRipOut false SNil
            else
              let km' := km - 1 in
              let t0 := 1 + cIn in
              let c0 := t0 / 2 in
              let r0 := t0 mod 2 in
              let t1 := 3 + c0 in
              let c1 := t1 / 2 in
              let r1 := t1 mod 2 in
              let aw := addCarryWall c1 (wallBaseSt1 km') in
              if aw.(ro_ok) then
                mkRipOut true (push11L 1 (pushDig2 r0 (push11L 2 (pushDig2 r1 aw.(ro_tl)))))
              else mkRipOut false SNil
          else
            let t0 := 1 + cIn in
            let c0 := t0 / 2 in
            let r0 := t0 mod 2 in
            let t1 := 3 + c0 in
            let c1 := t1 / 2 in
            let r1 := t1 mod 2 in
            let '(cOut, rs) := runWLRip km c1 in
            let sub := stepRip wt (RMS1 cOut) in
            if sub.(ro_ok) then
              mkRipOut true (push11L 1 (pushDig2 r0 (push11L 2 (pushDig2 r1 (pushWLOutRev rs sub.(ro_tl))))))
            else mkRipOut false SNil
      end
  | SBr z a k rest =>
      match mode with
      | RMS0 m cIn =>
          if eq1 z && eq1 a then stepRip rest (RMS0 (m + k + 1) cIn)
          else if eq4 z && eq1 a then
            let tot0 := m + cIn in
            let c0 := tot0 / 2 in
            let r0 := tot0 mod 2 in
            if eq0 k then
              let sub := stepRip rest (RMS0 0 c0) in
              if sub.(ro_ok) then mkRipOut true (push11L m (pushDig2 r0 sub.(ro_tl)))
              else mkRipOut false SNil
            else
              let '(cOut, rs) := run41Rip k c0 in
              let sub := stepRip rest (RMS0 0 cOut) in
              if sub.(ro_ok) then
                mkRipOut true (push11L m (pushDig2 r0 (pushR2RevList rs sub.(ro_tl))))
              else mkRipOut false SNil
          else if eq4 z && eq4 a && eq0 k then
            let tot0 := m + cIn in
            let c0 := tot0 / 2 in
            let r0 := tot0 mod 2 in
            let tot1 := 1 + c0 in
            let c1 := tot1 / 2 in
            let r1 := tot1 mod 2 in
            let sub := stepRip rest (RMS1 c1) in
            if sub.(ro_ok) then mkRipOut true (push11L m (pushDig2 r0 (pushDig2 r1 sub.(ro_tl))))
            else mkRipOut false SNil
          else if eq1 z && eq4 a then
            if eq0 k then stepRip rest (RMAfter14 m cIn)
            else
              let m' := m + 1 in
              let tot0 := 1 + m' + cIn in
              let c0 := tot0 / 2 in
              let r0 := tot0 mod 2 in
              let '(cOut, rs) := run14Rip k c0 in
              let sub := stepRip rest (RMS1 cOut) in
              if sub.(ro_ok) then
                mkRipOut true (push11L m' (pushDig2 r0 (pushR2RevList rs sub.(ro_tl))))
              else mkRipOut false SNil
          else if eq7 z && eq1 a && eq0 k && (2 <=? m) then
            let km := m - 2 in
            let tot := km + cIn in
            let c0 := tot / 4 in
            let r0 := tot mod 4 in
            let sub := stepRip rest (RMS0 0 c0) in
            if sub.(ro_ok) then mkRipOut true (push11L m (pushDig4 r0 sub.(ro_tl)))
            else mkRipOut false SNil
          else if eq7 z && eq4 a && eq0 k && (2 <=? m) then
            let km := m - 2 in
            let tot := km + cIn in
            let c0 := tot / 4 in
            let r0 := tot mod 4 in
            let tot1 := 1 + c0 in
            let c1 := tot1 / 2 in
            let r1 := tot1 mod 2 in
            let sub := stepRip rest (RMS1 c1) in
            if sub.(ro_ok) then mkRipOut true (push11L m (pushDig4 r0 (pushDig2 r1 sub.(ro_tl))))
            else mkRipOut false SNil
          else if eq1 z && eq2 a && eq0 k then
            stepRip rest (RMAfter12 m cIn)
          else if eq1 z && eq7 a && eq0 k then
            let m' := m + 1 in
            let tot := 1 + m' + cIn in
            let c0 := tot / 4 in
            let r0 := tot mod 4 in
            let sub := stepRip rest (RMS2 c0) in
            if sub.(ro_ok) then mkRipOut true (push11L m' (pushDig4 r0 sub.(ro_tl)))
            else mkRipOut false SNil
          else mkRipOut false SNil
      | RMAfter14 m cIn =>
          if eq4 z && eq1 a then
            let tot := m + cIn in
            let c0 := tot / 4 in
            let r0 := tot mod 4 in
            if eq0 k then
              let sub := stepRip rest (RMS0 0 c0) in
              if sub.(ro_ok) then mkRipOut true (push11L (m + 1) (pushDig4 r0 sub.(ro_tl)))
              else mkRipOut false SNil
            else
              let '(cOut, rs) := run41Rip k c0 in
              let sub := stepRip rest (RMS0 0 cOut) in
              if sub.(ro_ok) then
                mkRipOut true (push11L (m + 1) (pushDig4 r0 (pushR2RevList rs sub.(ro_tl))))
              else mkRipOut false SNil
          else if eq4 z && eq4 a && eq0 k then
            let tot := m + cIn in
            let c0 := tot / 4 in
            let r0 := tot mod 4 in
            let tot1 := 1 + c0 in
            let c1 := tot1 / 2 in
            let r1 := tot1 mod 2 in
            let sub := stepRip rest (RMS1 c1) in
            if sub.(ro_ok) then
              mkRipOut true (push11L (m + 1) (pushDig4 r0 (pushDig2 r1 sub.(ro_tl))))
            else mkRipOut false SNil
          else
            let m' := m + 1 in
            let tot0 := 1 + m' + cIn in
            let c0 := tot0 / 2 in
            let r0 := tot0 mod 2 in
            if eq1 z && eq1 a then
              let sub := stepRip rest (RMS0 k c0) in
              if sub.(ro_ok) then mkRipOut true (push11L m' (pushDig2 r0 sub.(ro_tl)))
              else mkRipOut false SNil
            else if eq1 z && eq4 a then
              let '(cOut, rs) := run14Rip (k + 1) c0 in
              let sub := stepRip rest (RMS1 cOut) in
              if sub.(ro_ok) then
                mkRipOut true (push11L m' (pushDig2 r0 (pushR2RevList rs sub.(ro_tl))))
              else mkRipOut false SNil
            else mkRipOut false SNil
      | RMAfter12 m cIn =>
          if eq2 z && eq1 a && eq0 k then
            let '(mkRun11 n ptl) := popRun11L rest 0 in
            if (1 <=? n) || startsWith00 ptl then
              let kb := m + 3 in
              let ktot := kb + cIn in
              let ac := addCarryBits (bitsOfN (ktot - 1)) 0 1 ktot ptl in
              if (ac.(cr_used) =? ktot) then
                mkRipOut true (push11L (n + kb) ac.(cr_tl))
              else mkRipOut false SNil
            else mkRipOut false SNil
          else mkRipOut false SNil
      | RMS1 cIn =>
          if eq1 z && eq1 a then
            let sub := stepRip rest (RMS0 k cIn) in
            if sub.(ro_ok) then mkRipOut true sub.(ro_tl)
            else mkRipOut false SNil
          else if eq1 z && eq4 a then
            let '(cOut, rs) := run14Rip (k + 1) cIn in
            let sub := stepRip rest (RMS1 cOut) in
            if sub.(ro_ok) then mkRipOut true (pushR2RevList rs sub.(ro_tl))
            else mkRipOut false SNil
          else mkRipOut false SNil
      | RMS2 cIn =>
          if eq1 z && eq1 a then
            stepRip rest (RMS0 k cIn)
          else if eq1 z && eq4 a then
            let tot0 := 1 + cIn in
            let c0 := tot0 / 2 in
            let r0 := tot0 mod 2 in
            if eq0 k then
              let sub := stepRip rest (RMS1 c0) in
              if sub.(ro_ok) then mkRipOut true (pushDig2 r0 sub.(ro_tl))
              else mkRipOut false SNil
            else
              let '(cOut, rs) := run14Rip k c0 in
              let sub := stepRip rest (RMS1 cOut) in
              if sub.(ro_ok) then mkRipOut true (pushDig2 r0 (pushR2RevList rs sub.(ro_tl)))
              else mkRipOut false SNil
          else mkRipOut false SNil
      end
  end.

(* ========================================================================== *)
(* Section 7: Tag-Indexed RTape & applyRipRT / stepRT / stepMacro             *)
(* ========================================================================== *)

Definition tagToStack (tg : RTag) (s : Stack) : Stack :=
  match tg with
  | T41 => coalBr 4 1 0 s
  | T14 => coalBr 1 4 0 s
  | T44 => coalBr 4 4 0 s
  | T71 => coalBr 7 1 0 s
  | T17 => coalBr 1 7 0 s
  | T74 => coalBr 7 4 0 s
  | T47 => coalBr 4 7 0 s
  | T101 => coalBr 10 1 0 s
  | T110 => coalBr 1 10 0 s
  | T1221 => coalBr 1 2 0 (coalBr 2 1 0 s)
  end.

Fixpoint rtapeToStack (rt : RTape) : Stack :=
  match rt with
  | RWall km => SWL km wallTail
  | RCons t m tl => push11L m (tagToStack t (rtapeToStack tl))
  | RRaw m s => push11L m s
  end.

Definition pushRepTag0 (t : RTag) (k : N) (acc : RTape) : RTape :=
  N.iter k (RCons t 0) acc.

Definition pushRepTag (t : RTag) (m k : N) (acc : RTape) : RTape :=
  if eq0 k then acc else RCons t m (pushRepTag0 t (k - 1) acc).

Definition pushWLFlat0 (k : N) (acc : RTape) : RTape :=
  N.iter k (fun r => RCons T41 2 (RCons T14 1 r)) acc.

Definition pushWLFlat (mAcc k : N) (acc : RTape) : RTape :=
  if eq0 k then acc else RCons T41 (mAcc + 2) (RCons T14 1 (pushWLFlat0 (k - 1) acc)).

Fixpoint stackToRTape (mAcc : N) (s : Stack) : RTape :=
  match s with
  | SWL km wt =>
      if isWallTail wt then
        if eq0 mAcc then RWall km
        else RCons T41 (mAcc + 2) (RCons T14 1 (if eq0 km then RRaw 0 wallTail else RWall (km - 1)))
      else if (km <=? 16) then pushWLFlat mAcc (km + 1) (stackToRTape 0 wt)
      else RRaw mAcc (SWL km wt)
  | SBr z a k rest =>
      if eq1 z && eq1 a then stackToRTape (mAcc + k + 1) rest
      else if eq4 z && eq1 a && (k <=? 16) then pushRepTag T41 mAcc (k + 1) (stackToRTape 0 rest)
      else if eq1 z && eq4 a && (k <=? 16) then pushRepTag T14 mAcc (k + 1) (stackToRTape 0 rest)
      else if eq4 z && eq4 a && eq0 k then RCons T44 mAcc (stackToRTape 0 rest)
      else if eq7 z && eq1 a && eq0 k then RCons T71 mAcc (stackToRTape 0 rest)
      else if eq1 z && eq7 a && eq0 k then RCons T17 mAcc (stackToRTape 0 rest)
      else if eq7 z && eq4 a && eq0 k then RCons T74 mAcc (stackToRTape 0 rest)
      else if eq4 z && eq7 a && eq0 k then RCons T47 mAcc (stackToRTape 0 rest)
      else if (z =? 10) && eq1 a && eq0 k then RCons T101 mAcc (stackToRTape 0 rest)
      else if eq1 z && (a =? 10) && eq0 k then RCons T110 mAcc (stackToRTape 0 rest)
      else if eq1 z && eq2 a && eq0 k then
        match rest with
        | SBr z2 a2 k2 rest2 =>
            if eq2 z2 && eq1 a2 && eq0 k2 then RCons T1221 mAcc (stackToRTape 0 rest2)
            else RRaw mAcc (SBr 1 2 0 (SBr z2 a2 k2 rest2))
        | _ => RRaw mAcc (SBr 1 2 0 rest)
        end
      else RRaw mAcc (SBr z a k rest)
  | _ => RRaw mAcc s
  end.

Definition wallTailRT (km : N) : RTape :=
  if eq0 km then RRaw 0 wallTail else RWall (km - 1).

Definition mkD2 (r m : N) (tl : RTape) : RTape :=
  if eq0 r then
    if eq2 m then
      match tl with
      | RCons T14 m1 tl1 =>
          if eq1 m1 then
            match tl1 with
            | RWall km => RWall (km + 1)
            | RRaw n s =>
                if eq0 n && isWallTail s then RWall 0
                else RCons T41 2 (RCons T14 m1 (RRaw n s))
            | other => RCons T41 2 (RCons T14 m1 other)
            end
          else RCons T41 2 (RCons T14 m1 tl1)
      | other => RCons T41 2 other
      end
    else RCons T41 m tl
  else RCons T14 m tl.

Definition mkD4 (r m : N) (tl : RTape) : RTape :=
  if eq0 r then RCons T71 m tl
  else if eq1 r then RCons T1221 m tl
  else if eq2 r then RCons T44 m tl
  else RCons T17 m tl.

Definition mkD8 (r m : N) (tl : RTape) : RTape :=
  if eq0 r then RCons T101 m tl
  else if eq4 r then RCons T74 m tl
  else if (r =? 6) then RCons T47 m tl
  else if eq7 r then RCons T110 m tl
  else RRaw m (pushDig8 r (rtapeToStack tl)).

Definition splitHead11 (rt : RTape) : N * Stack :=
  match rt with
  | RCons tg k t2 => (k, tagToStack tg (rtapeToStack t2))
  | RWall km => (0, SWL km wallTail)
  | RRaw n s => (n, s)
  end.

Definition isRawSafe (rt : RTape) : bool :=
  match rt with
  | RCons _ _ _ => true
  | RWall _ => true
  | RRaw n s => (1 <=? n) || startsWith00 s
  end.

Definition canWallSt1 (c km : N) : bool :=
  (c <=? 4) || (addCarryWall c (wallBaseSt1 km)).(ro_ok).

Definition appWallSt1 (c km : N) : RTape :=
  if eq2 c then RCons T14 1 (RWall km)
  else if eq1 c then RCons T41 1 (RWall km)
  else if eq3 c then RCons T41 1 (RCons T14 2 (RCons T14 1 (wallTailRT km)))
  else if eq4 c then RCons T14 1 (RCons T14 2 (RCons T14 1 (wallTailRT km)))
  else if eq0 c then RCons T14 1 (RCons T14 2 (RCons T41 1 (wallTailRT km)))
  else stackToRTape 0 (addCarryWall c (wallBaseSt1 km)).(ro_tl).

Definition canS0Tag (go : RMode -> bool) (tag : RTag) (m c : N) (rest : RTape) : bool :=
  match tag with
  | T41 => go (MDA41 m c)
  | T14 => go (MDA14 m c)
  | T44 => go (MDA44 m c)
  | T71 => (2 <=? m) && go (MDS0 (((m - 2) + c) / 4))
  | T17 => go (MDA17 m c)
  | T74 => (2 <=? m) && go (MDS1 ((1 + ((m - 2) + c) / 4) / 2))
  | T47 => go (MDS2 ((1 + (m + c) / 2) / 4))
  | T101 => (6 <=? m) && go (MDS0 (((m - 6) + c) / 8))
  | T110 => go (MDS3 ((1 + (m + 1) + c) / 8))
  | T1221 =>
      if isRawSafe rest then
        let '(_, ptl) := splitHead11 rest in
        let ktot := m + 3 + c in
        ((addCarryBits (bitsOfN (ktot - 1)) 0 1 ktot ptl).(cr_used) =? ktot)
      else false
  end.

Definition canSkTag (go : RMode -> bool) (tag : RTag) (m c : N) (rest : RTape) : bool :=
  if negb (eq0 m) then canS0Tag go tag (m - 1) c rest
  else
    match tag with
    | T14 => go (MDS1 ((1 + c) / 2))
    | T17 => go (MDS2 ((1 + c) / 4))
    | T110 => go (MDS3 ((1 + c) / 8))
    | _ => false
    end.

Definition canWallS0 (c km : N) : bool :=
  if eq0 km then false
  else canWallSt1 ((3 + (2 + c) / 2) / 2) (km - 1).

Definition canWallS23 (c km : N) : bool :=
  if eq0 km then false
  else canWallSt1 ((3 + (1 + c) / 2) / 2) (km - 1).

Definition canA41Tag (go : RMode -> bool) (tag : RTag) (m ma c : N) (rest : RTape) : bool :=
  match tag with
  | T71 =>
      if eq0 m then if (4 <=? ma) then go (MDS0 ((((ma - 4) + c) / 2) / 4)) else false
      else if eq1 m then if (2 <=? ma) then go (MDS0 ((((ma - 2) + c) / 2) / 4)) else false
      else canS0Tag go T71 m ((ma + c) / 2) rest
  | T74 =>
      if eq0 m then if (4 <=? ma) then go (MDS1 ((1 + (((ma - 4) + c) / 2) / 4) / 2)) else false
      else if eq1 m then if (2 <=? ma) then go (MDS1 ((1 + (((ma - 2) + c) / 2) / 4) / 2)) else false
      else canS0Tag go T74 m ((ma + c) / 2) rest
  | _ => canS0Tag go tag m ((ma + c) / 2) rest
  end.

Definition canA44Tag (go : RMode -> bool) (tag : RTag) (m ma c : N) (rest : RTape) : bool :=
  match tag with
  | T41 =>
      if eq0 m then if (2 <=? ma) then go (MDS0 ((((ma - 2) + c) / 2) / 4)) else false
      else canSkTag go T41 m ((1 + (ma + c) / 2) / 2) rest
  | T44 =>
      if eq0 m then if (2 <=? ma) then go (MDS1 ((1 + (((ma - 2) + c) / 2) / 4) / 2)) else false
      else canSkTag go T44 m ((1 + (ma + c) / 2) / 2) rest
  | _ => canSkTag go tag m ((1 + (ma + c) / 2) / 2) rest
  end.

Definition canA14Tag (go : RMode -> bool) (tag : RTag) (m ma c : N) (rest : RTape) : bool :=
  match tag with
  | T41 =>
      if eq0 m then go (MDS0 ((ma + c) / 4))
      else canSkTag go T41 m ((1 + (ma + 1) + c) / 2) rest
  | T44 =>
      if eq0 m then go (MDS1 ((1 + (ma + c) / 4) / 2))
      else canSkTag go T44 m ((1 + (ma + 1) + c) / 2) rest
  | T47 =>
      if eq0 m then go (MDS2 ((1 + (ma + c) / 4) / 4))
      else canSkTag go T47 m ((1 + (ma + 1) + c) / 2) rest
  | T14 =>
      if eq0 m then go (MDA1414 ma c)
      else canSkTag go T14 m ((1 + (ma + 1) + c) / 2) rest
  | T71 =>
      if eq0 m then if (4 <=? ma) then go (MDS0 (((ma - 4) + c) / 8)) else false
      else if eq1 m then if (2 <=? ma) then go (MDS0 ((((ma - 2) + c) / 2) / 4)) else false
      else if eq2 m then go (MDS0 (((ma + c) / 2) / 4))
      else canSkTag go T71 m ((1 + (ma + 1) + c) / 2) rest
  | T74 =>
      if eq0 m then if (4 <=? ma) then go (MDS1 ((1 + ((ma - 4) + c) / 8) / 2)) else false
      else if eq1 m then if (2 <=? ma) then go (MDS1 ((1 + (((ma - 2) + c) / 2) / 4) / 2)) else false
      else if eq2 m then go (MDS1 ((1 + ((ma + c) / 2) / 4) / 2))
      else canSkTag go T74 m ((1 + (ma + 1) + c) / 2) rest
  | _ => canSkTag go tag m ((1 + (ma + 1) + c) / 2) rest
  end.

Definition canA1414Tag (go : RMode -> bool) (tag : RTag) (m ma c : N) (rest : RTape) : bool :=
  match tag with
  | T41 =>
      if eq0 m then go (MDS0 (((ma + c) / 2) / 4))
      else canSkTag go T41 m ((1 + (1 + (ma + 1) + c) / 2) / 2) rest
  | T44 =>
      if eq0 m then go (MDS1 ((1 + ((ma + c) / 2) / 4) / 2))
      else canSkTag go T44 m ((1 + (1 + (ma + 1) + c) / 2) / 2) rest
  | _ => canSkTag go tag m ((1 + (1 + (ma + 1) + c) / 2) / 2) rest
  end.

Definition canA17Tag (go : RMode -> bool) (tag : RTag) (m ma c : N) (rest : RTape) : bool :=
  match tag with
  | T41 =>
      if eq0 m then if (2 <=? ma) then go (MDS0 (((ma - 2) + c) / 8)) else false
      else canSkTag go T41 m ((1 + (ma + 1) + c) / 4) rest
  | T44 =>
      if eq0 m then if (2 <=? ma) then go (MDS1 ((1 + ((ma - 2) + c) / 8) / 2)) else false
      else canSkTag go T44 m ((1 + (ma + 1) + c) / 4) rest
  | _ => canSkTag go tag m ((1 + (ma + 1) + c) / 4) rest
  end.

Fixpoint canRipRT (rt : RTape) (mode : RMode) : bool :=
  match rt with
  | RWall km =>
      match mode with
      | MDS0 c => canWallS0 c km
      | MDS1 c => canWallSt1 c km
      | MDS2 c => canWallS23 c km
      | MDS3 c => canWallS23 c km
      | MDA41 m c => canWallS0 ((m + c) / 2) km
      | MDA44 m c => canWallSt1 ((1 + (m + c) / 2) / 2) km
      | MDA14 m c => canWallSt1 ((1 + (m + 1) + c) / 2) km
      | MDA1414 m c => canWallSt1 ((1 + (1 + (m + 1) + c) / 2) / 2) km
      | MDA17 m c => canWallS23 ((1 + (m + 1) + c) / 4) km
      end
  | RRaw m s =>
      match mode with
      | MDS0 c => (stepRip s (RMS0 m c)).(ro_ok)
      | MDS1 c => if eq0 m then (stepRip s (RMS1 c)).(ro_ok) else (stepRip s (RMS0 (m - 1) c)).(ro_ok)
      | MDS2 c => if eq0 m then false else (stepRip s (RMS0 (m - 1) c)).(ro_ok)
      | MDS3 c => if eq0 m then false else (stepRip s (RMS0 (m - 1) c)).(ro_ok)
      | MDA41 ma c => (stepRip s (RMS0 m ((ma + c) / 2))).(ro_ok)
      | MDA44 ma c =>
          let c1 := (1 + (ma + c) / 2) / 2 in
          if eq0 m then (stepRip s (RMS1 c1)).(ro_ok) else (stepRip s (RMS0 (m - 1) c1)).(ro_ok)
      | MDA14 ma c =>
          let c0 := (1 + (ma + 1) + c) / 2 in
          if eq0 m then (stepRip s (RMS1 c0)).(ro_ok) else (stepRip s (RMS0 (m - 1) c0)).(ro_ok)
      | MDA1414 ma c =>
          let c1 := (1 + (1 + (ma + 1) + c) / 2) / 2 in
          if eq0 m then (stepRip s (RMS1 c1)).(ro_ok) else (stepRip s (RMS0 (m - 1) c1)).(ro_ok)
      | MDA17 ma c =>
          let c0 := (1 + (ma + 1) + c) / 4 in
          if eq0 m then false else (stepRip s (RMS0 (m - 1) c0)).(ro_ok)
      end
  | RCons tag m rest =>
      let go := fun md => canRipRT rest md in
      match mode with
      | MDS0 c => canS0Tag go tag m c rest
      | MDS1 c => canSkTag go tag m c rest
      | MDS2 c => canSkTag go tag m c rest
      | MDS3 c => canSkTag go tag m c rest
      | MDA41 ma c => canA41Tag go tag m ma c rest
      | MDA44 ma c => canA44Tag go tag m ma c rest
      | MDA14 ma c => canA14Tag go tag m ma c rest
      | MDA1414 ma c => canA1414Tag go tag m ma c rest
      | MDA17 ma c => canA17Tag go tag m ma c rest
      end
  end.

Definition appS0Tag (go : RMode -> RTape) (tag : RTag) (m c : N) (rest : RTape) : RTape :=
  match tag with
  | T41 => go (MDA41 m c)
  | T14 => go (MDA14 m c)
  | T44 => go (MDA44 m c)
  | T71 =>
      let km := m - 2 in
      let tot := km + c in
      mkD4 (tot mod 4) m (go (MDS0 (tot / 4)))
  | T17 => go (MDA17 m c)
  | T74 =>
      let km := m - 2 in
      let tot := km + c in
      let c0 := tot / 4 in
      let r0 := tot mod 4 in
      let t1 := 1 + c0 in
      mkD4 r0 m (mkD2 (t1 mod 2) 0 (go (MDS1 (t1 / 2))))
  | T47 =>
      let tot := m + c in
      let c0 := tot / 2 in
      let r0 := tot mod 2 in
      let t1 := 1 + c0 in
      mkD2 r0 m (mkD4 (t1 mod 4) 0 (go (MDS2 (t1 / 4))))
  | T101 =>
      let km := m - 6 in
      let tot := km + c in
      mkD8 (tot mod 8) m (go (MDS0 (tot / 8)))
  | T110 =>
      let m' := m + 1 in
      let tot := 1 + m' + c in
      mkD8 (tot mod 8) m' (go (MDS3 (tot / 8)))
  | T1221 =>
      let '(n, ptl) := splitHead11 rest in
      let kb := m + 3 in
      let ktot := kb + c in
      let ac := addCarryBits (bitsOfN (ktot - 1)) 0 1 ktot ptl in
      stackToRTape (n + kb) ac.(cr_tl)
  end.

Definition appSkTag (go : RMode -> RTape) (tag : RTag) (m c : N) (rest : RTape) : RTape :=
  if negb (eq0 m) then appS0Tag go tag (m - 1) c rest
  else
    match tag with
    | T14 =>
        let t := 1 + c in
        mkD2 (t mod 2) 0 (go (MDS1 (t / 2)))
    | T17 =>
        let t := 1 + c in
        mkD4 (t mod 4) 0 (go (MDS2 (t / 4)))
    | T110 =>
        let t := 1 + c in
        mkD8 (t mod 8) 0 (go (MDS3 (t / 8)))
    | _ => RWall 0
    end.

Definition appWallS0 (c km : N) : RTape :=
  if eq0 km then RWall 0
  else
    let t0 := 2 + c in
    let c0 := t0 / 2 in
    let r0 := t0 mod 2 in
    let t1 := 3 + c0 in
    let c1 := t1 / 2 in
    let r1 := t1 mod 2 in
    mkD2 r0 2 (mkD2 r1 2 (appWallSt1 c1 (km - 1))).

Definition appWallS23 (c km : N) : RTape :=
  if eq0 km then RWall 0
  else
    let t0 := 1 + c in
    let c0 := t0 / 2 in
    let r0 := t0 mod 2 in
    let t1 := 3 + c0 in
    let c1 := t1 / 2 in
    let r1 := t1 mod 2 in
    mkD2 r0 1 (mkD2 r1 2 (appWallSt1 c1 (km - 1))).

Definition wrap41 (ma c : N) (sub : RTape) : RTape :=
  mkD2 ((ma + c) mod 2) ma sub.

Definition wrap44 (ma c : N) (sub : RTape) : RTape :=
  let tot0 := ma + c in
  let c0 := tot0 / 2 in
  let r0 := tot0 mod 2 in
  let t1 := 1 + c0 in
  mkD2 r0 ma (mkD2 (t1 mod 2) 0 sub).

Definition wrap14 (ma c : N) (sub : RTape) : RTape :=
  let m' := ma + 1 in
  mkD2 ((1 + m' + c) mod 2) m' sub.

Definition wrap1414 (ma c : N) (sub : RTape) : RTape :=
  let m' := ma + 1 in
  let tot0 := 1 + m' + c in
  let c0 := tot0 / 2 in
  let r0 := tot0 mod 2 in
  let t1 := 1 + c0 in
  mkD2 r0 m' (mkD2 (t1 mod 2) 0 sub).

Definition wrap17 (ma c : N) (sub : RTape) : RTape :=
  let m' := ma + 1 in
  mkD4 ((1 + m' + c) mod 4) m' sub.

Definition appR24 (km d g c : N) (go : RMode -> RTape) (isS1 : bool) : RTape :=
  let tot0 := km + c in
  let c0 := tot0 / 2 in
  let r0 := tot0 mod 2 in
  let c1 := c0 / 4 in
  let r1 := c0 mod 4 in
  match isS1 with
  | true =>
      let t2 := 1 + c1 in
      mkD2 r0 (km + d) (mkD4 r1 g (mkD2 (t2 mod 2) 0 (go (MDS1 (t2 / 2)))))
  | false =>
      mkD2 r0 (km + d) (mkD4 r1 g (go (MDS0 c1)))
  end.

Definition appA41Tag (go : RMode -> RTape) (tag : RTag) (m ma c : N) (rest : RTape) : RTape :=
  match tag with
  | T71 =>
      if eq0 m then if (4 <=? ma) then appR24 (ma - 4) 4 0 c go false else RWall 0
      else if eq1 m then if (2 <=? ma) then appR24 (ma - 2) 2 1 c go false else RWall 0
      else wrap41 ma c (appS0Tag go T71 m ((ma + c) / 2) rest)
  | T74 =>
      if eq0 m then if (4 <=? ma) then appR24 (ma - 4) 4 0 c go true else RWall 0
      else if eq1 m then if (2 <=? ma) then appR24 (ma - 2) 2 1 c go true else RWall 0
      else wrap41 ma c (appS0Tag go T74 m ((ma + c) / 2) rest)
  | _ => wrap41 ma c (appS0Tag go tag m ((ma + c) / 2) rest)
  end.

Definition appA44Tag (go : RMode -> RTape) (tag : RTag) (m ma c : N) (rest : RTape) : RTape :=
  match tag with
  | T41 =>
      if eq0 m then if (2 <=? ma) then appR24 (ma - 2) 2 0 c go false else RWall 0
      else wrap44 ma c (appSkTag go T41 m ((1 + (ma + c) / 2) / 2) rest)
  | T44 =>
      if eq0 m then if (2 <=? ma) then appR24 (ma - 2) 2 0 c go true else RWall 0
      else wrap44 ma c (appSkTag go T44 m ((1 + (ma + c) / 2) / 2) rest)
  | _ => wrap44 ma c (appSkTag go tag m ((1 + (ma + c) / 2) / 2) rest)
  end.

Definition appA14Tag (go : RMode -> RTape) (tag : RTag) (m ma c : N) (rest : RTape) : RTape :=
  match tag with
  | T41 =>
      if eq0 m then
        let tot := ma + c in
        mkD4 (tot mod 4) (ma + 1) (go (MDS0 (tot / 4)))
      else wrap14 ma c (appSkTag go T41 m ((1 + (ma + 1) + c) / 2) rest)
  | T44 =>
      if eq0 m then
        let tot := ma + c in
        let c0 := tot / 4 in
        let r0 := tot mod 4 in
        let t1 := 1 + c0 in
        mkD4 r0 (ma + 1) (mkD2 (t1 mod 2) 0 (go (MDS1 (t1 / 2))))
      else wrap14 ma c (appSkTag go T44 m ((1 + (ma + 1) + c) / 2) rest)
  | T47 =>
      if eq0 m then
        let tot := ma + c in
        let c0 := tot / 4 in
        let r0 := tot mod 4 in
        let t1 := 1 + c0 in
        mkD4 r0 (ma + 1) (mkD4 (t1 mod 4) 0 (go (MDS2 (t1 / 4))))
      else wrap14 ma c (appSkTag go T47 m ((1 + (ma + 1) + c) / 2) rest)
  | T14 =>
      if eq0 m then go (MDA1414 ma c)
      else wrap14 ma c (appSkTag go T14 m ((1 + (ma + 1) + c) / 2) rest)
  | T71 =>
      if eq0 m then
        if (4 <=? ma) then
          let tot := (ma - 4) + c in
          mkD8 (tot mod 8) (ma + 1) (go (MDS0 (tot / 8)))
        else RWall 0
      else if eq1 m then
        if (2 <=? ma) then appR24 (ma - 2) 3 0 c go false else RWall 0
      else if eq2 m then appR24 ma 1 1 c go false
      else wrap14 ma c (appSkTag go T71 m ((1 + (ma + 1) + c) / 2) rest)
  | T74 =>
      if eq0 m then
        if (4 <=? ma) then
          let tot := (ma - 4) + c in
          let c0 := tot / 8 in
          let r0 := tot mod 8 in
          let t1 := 1 + c0 in
          mkD8 r0 (ma + 1) (mkD2 (t1 mod 2) 0 (go (MDS1 (t1 / 2))))
        else RWall 0
      else if eq1 m then
        if (2 <=? ma) then appR24 (ma - 2) 3 0 c go true else RWall 0
      else if eq2 m then appR24 ma 1 1 c go true
      else wrap14 ma c (appSkTag go T74 m ((1 + (ma + 1) + c) / 2) rest)
  | _ => wrap14 ma c (appSkTag go tag m ((1 + (ma + 1) + c) / 2) rest)
  end.

Definition appA1414Tag (go : RMode -> RTape) (tag : RTag) (m ma c : N) (rest : RTape) : RTape :=
  match tag with
  | T41 =>
      if eq0 m then appR24 ma 1 0 c go false
      else wrap1414 ma c (appSkTag go T41 m ((1 + (1 + (ma + 1) + c) / 2) / 2) rest)
  | T44 =>
      if eq0 m then appR24 ma 1 0 c go true
      else wrap1414 ma c (appSkTag go T44 m ((1 + (1 + (ma + 1) + c) / 2) / 2) rest)
  | _ => wrap1414 ma c (appSkTag go tag m ((1 + (1 + (ma + 1) + c) / 2) / 2) rest)
  end.

Definition appA17Tag (go : RMode -> RTape) (tag : RTag) (m ma c : N) (rest : RTape) : RTape :=
  match tag with
  | T41 =>
      if eq0 m then
        if (2 <=? ma) then
          let tot := (ma - 2) + c in
          mkD8 (tot mod 8) (ma + 1) (go (MDS0 (tot / 8)))
        else RWall 0
      else wrap17 ma c (appSkTag go T41 m ((1 + (ma + 1) + c) / 4) rest)
  | T44 =>
      if eq0 m then
        if (2 <=? ma) then
          let tot := (ma - 2) + c in
          let c0 := tot / 8 in
          let r0 := tot mod 8 in
          let t1 := 1 + c0 in
          mkD8 r0 (ma + 1) (mkD2 (t1 mod 2) 0 (go (MDS1 (t1 / 2))))
        else RWall 0
      else wrap17 ma c (appSkTag go T44 m ((1 + (ma + 1) + c) / 4) rest)
  | _ => wrap17 ma c (appSkTag go tag m ((1 + (ma + 1) + c) / 4) rest)
  end.

Fixpoint applyRipRT (rt : RTape) (mode : RMode) : RTape :=
  match rt with
  | RWall km =>
      match mode with
      | MDS0 c => appWallS0 c km
      | MDS1 c => appWallSt1 c km
      | MDS2 c => appWallS23 c km
      | MDS3 c => appWallS23 c km
      | MDA41 ma c => wrap41 ma c (appWallS0 ((ma + c) / 2) km)
      | MDA44 ma c => wrap44 ma c (appWallSt1 ((1 + (ma + c) / 2) / 2) km)
      | MDA14 ma c => wrap14 ma c (appWallSt1 ((1 + (ma + 1) + c) / 2) km)
      | MDA1414 ma c => wrap1414 ma c (appWallSt1 ((1 + (1 + (ma + 1) + c) / 2) / 2) km)
      | MDA17 ma c => wrap17 ma c (appWallS23 ((1 + (ma + 1) + c) / 4) km)
      end
  | RRaw m s =>
      let doRawS1 (c : N) : RTape :=
        if eq0 m then stackToRTape 0 (stepRip s (RMS1 c)).(ro_tl)
        else stackToRTape 0 (stepRip s (RMS0 (m - 1) c)).(ro_tl) in
      match mode with
      | MDS0 c => stackToRTape 0 (stepRip s (RMS0 m c)).(ro_tl)
      | MDS1 c => doRawS1 c
      | MDS2 c => if eq0 m then RWall 0 else stackToRTape 0 (stepRip s (RMS0 (m - 1) c)).(ro_tl)
      | MDS3 c => if eq0 m then RWall 0 else stackToRTape 0 (stepRip s (RMS0 (m - 1) c)).(ro_tl)
      | MDA41 ma c => wrap41 ma c (stackToRTape 0 (stepRip s (RMS0 m ((ma + c) / 2))).(ro_tl))
      | MDA44 ma c => wrap44 ma c (doRawS1 ((1 + (ma + c) / 2) / 2))
      | MDA14 ma c => wrap14 ma c (doRawS1 ((1 + (ma + 1) + c) / 2))
      | MDA1414 ma c => wrap1414 ma c (doRawS1 ((1 + (1 + (ma + 1) + c) / 2) / 2))
      | MDA17 ma c =>
          if eq0 m then RWall 0
          else wrap17 ma c (stackToRTape 0 (stepRip s (RMS0 (m - 1) ((1 + (ma + 1) + c) / 4))).(ro_tl))
      end
  | RCons tag m rest =>
      let go := fun md => applyRipRT rest md in
      match mode with
      | MDS0 c => appS0Tag go tag m c rest
      | MDS1 c => appSkTag go tag m c rest
      | MDS2 c => appSkTag go tag m c rest
      | MDS3 c => appSkTag go tag m c rest
      | MDA41 ma c => appA41Tag go tag m ma c rest
      | MDA44 ma c => appA44Tag go tag m ma c rest
      | MDA14 ma c => appA14Tag go tag m ma c rest
      | MDA1414 ma c => appA1414Tag go tag m ma c rest
      | MDA17 ma c => appA17Tag go tag m ma c rest
      end
  end.

Fixpoint absorbRT (fc : FChain) (rt : RTape) : FChain * RTape :=
  match rt with
  | RCons T41 m tl =>
      if eq0 ((fcCOut fc + m) mod 2) then absorbRT (fcPush2 fc m) tl
      else (fc, RCons T41 m tl)
  | RCons T71 m tl =>
      if (2 <=? m) && eq0 ((fcCOut fc + (m - 2)) mod 4) then absorbRT (fcPush4 fc m) tl
      else (fc, RCons T71 m tl)
  | RRaw m s =>
      let '(fc', s') := absorbSlots fc (push11L m s) in
      (fc', stackToRTape 0 s')
  | t => (fc, t)
  end.

Definition tryFinishAtTop (fc : FChain) (Ls : Stack) : option BaseState :=
  let '(mkRun11 mL ptl) := popRun11L Ls 0 in
  let c := fcCOut fc in
  if eq0 c then None
  else
    let ac := addCarryBits (bitsOfN (c - 1)) 0 1 c ptl in
    if (ac.(cr_used) =? c) then
      let '(fc', s') := absorbSlots fc (push11Count mL ac.(cr_tl)) in
      Some (BSRt fc' (stackToRTape 0 s'))
    else None.

Definition liftBase (bs : BaseState) : BaseState :=
  match bs with
  | BSSegAL 0 (SBr 2 1 0 (SBr 1 1 1 (SBr 4 1 k0 tl))) (SBr 0 2 0 SNil) =>
      let tl0 := decTok 4 1 k0 tl in
      let '(fc', s') := absorbSlots FCBase tl0 in
      BSRt fc' (stackToRTape 0 s')
  | _ => bs
  end.

Definition stepRT (fc : FChain) (tl : RTape) : BaseState :=
  let c0 := fcCOut fc in
  if canRipRT tl (MDS0 c0) then
    let r := applyRipRT tl (MDS0 c0) in
    let '(fc', tl') := absorbRT fc r in
    BSRt fc' tl'
  else
    let sw := sweepAL258 (rtapeToStack tl) 0 (SBr 0 0 0 (SBr 2 (fcTopAr fc) 0 (SFCR fc))) in
    let l1 := if eq0 sw.(sw2_st) then 2 else if eq1 sw.(sw2_st) then 5 else 8 in
    BSSegAL l1 sw.(sw2_L) sw.(sw2_R).

Definition stepMacro (bs : BaseState) : option BaseState :=
  match bs with
  | BSHaltF1 _ _ _ _ => None
  | BSStart0 => Some (BSSegAL 0 SNil (SBr 0 2 0 SNil))
  | BSRt fc tl => Some (stepRT fc tl)
  | BSSegEL l1 rm1 Ls (SFCR fc) =>
      if eq3 l1 && (rm1 =? fcTopRm1 fc) then
        match tryFinishAtTop fc Ls with
        | Some d => Some d
        | None => Some (liftBase (outToBS (stepELCore l1 rm1 Ls (SFCR fc))))
        end
      else Some (liftBase (outToBS (stepELCore l1 rm1 Ls (SFCR fc))))
  | BSSegEL l1 rm1 Ls Rs => Some (liftBase (outToBS (stepELCore l1 rm1 Ls Rs)))
  | BSSegAL l1 Ls Rs =>
      if eq0 l1 then Some (liftBase (outToBS (stepAL0Core Ls Rs)))
      else if eq2 l1 then Some (liftBase (outToBS (stepAL2Core Ls Rs)))
      else if eq4 l1 then Some (liftBase (outToBS (stepAL4Core Ls Rs)))
      else if eq5 l1 then Some (liftBase (outToBS (stepMacroAL5 Ls Rs)))
      else if eq8 l1 then Some (liftBase (outToBS (stepMacroAL8 Ls Rs)))
      else Some (liftBase (outToBS (stepMicroAL l1 Ls Rs)))
  end.

(* ========================================================================== *)
(* Section 8: Fast Binary-Fuel Runner & Equality Checkers                     *)
(* ========================================================================== *)

Definition stepBSOpt (obs : option BaseState) : option BaseState :=
  match obs with
  | None => None
  | Some bs => stepMacro bs
  end.

Definition runBS (n : N) (bs : BaseState) : option BaseState :=
  N.iter n stepBSOpt (Some bs).

Definition beqRTag (t1 t2 : RTag) : bool :=
  match t1, t2 with
  | T41, T41 | T14, T14 | T44, T44 | T71, T71 | T17, T17
  | T74, T74 | T47, T47 | T101, T101 | T110, T110 | T1221, T1221 => true
  | _, _ => false
  end.

Fixpoint eqRTape (t1 t2 : RTape) : bool :=
  match t1, t2 with
  | RWall k1, RWall k2 => (k1 =? k2)
  | RCons g1 m1 r1, RCons g2 m2 r2 => beqRTag g1 g2 && (m1 =? m2) && eqRTape r1 r2
  | _, _ => false
  end.

Definition rtCycle (km : N) : RTape :=
  RCons T41 0 (RCons T41 0 (RCons T14 9 (RCons T14 1
    (RCons T1221 3 (RCons T14 2 (RCons T14 2 (RCons T14 1 (RWall km)))))))).

Fixpoint buildFC (fc : FChain) (xs : list (bool * N)) : FChain :=
  match xs with
  | [] => fc
  | (false, m) :: rest =>
      if eq0 ((fcCOut fc + m) mod 2) then buildFC (fcPush2 fc m) rest else fc
  | (true, m) :: rest =>
      if (2 <=? m) && eq0 ((fcCOut fc + (m - 2)) mod 4) then buildFC (fcPush4 fc m) rest else fc
  end.

Definition cycStart2000 : BaseState :=
  BSRt (FCG2 281 141 FCBase) (rtCycle 2000).

(* ========================================================================== *)
(* Section 9: Tape Encoding & Basic Specification Lemmas                      *)
(* ========================================================================== *)

Definition repWord (w : list Sym) (n : N) (s : side) : side :=
  N.iter n (fun r => w *> r) s.

Definition encBlk (z a : N) (s : side) : side :=
  repWord [S0] (z + 1) (repWord [S1] (a + 1) s).

Definition repBlk (z a n : N) (s : side) : side :=
  N.iter n (encBlk z a) s.

Definition encSlot2 (m prevTopAr : N) (rb : side) : side :=
  if eq0 m then encBlk 0 prevTopAr rb
  else encBlk 0 0 (repBlk 2 0 (m - 1) (encBlk 2 prevTopAr rb)).

Fixpoint encFCROnto (fc : FChain) (rb : side) : side :=
  match fc with
  | FCBase => encBlk 0 0 (repBlk 2 0 1 (encBlk 2 2 rb))
  | FCG2 m _ prev => encSlot2 m (fcTopAr prev) (encFCROnto prev rb)
  | FCG4 m _ prev => encBlk 0 2 (encBlk 0 2 (encSlot2 (m - 2) (fcTopAr prev) (encFCROnto prev rb)))
  end.

Definition encFCR (fc : FChain) : side := encFCROnto fc (const S0).

Fixpoint encFCL (fc : FChain) (lb : side) : side :=
  match fc with
  | FCBase => encBlk 2 1 (repBlk 1 1 2 (encBlk 4 1 lb))
  | FCG2 m _ prev => encFCL prev (repBlk 1 1 m (encBlk 4 1 lb))
  | FCG4 m _ prev => encFCL prev (repBlk 1 1 m (encBlk 7 1 lb))
  end.

Fixpoint encSide (s : Stack) : side :=
  match s with
  | SNil => const S0
  | SBr z a k ts => repBlk z a (k + 1) (encSide ts)
  | SWL k ts => repWord wLWord (k + 1) (encSide ts)
  | SWR k ts => repWord wRWord (k + 1) (encSide ts)
  | SFCR fc => encFCR fc
  end.

Definition cfgEL (l1 rm1 : N) (lb rb : side) : Q * tape :=
  (repWord [S1] l1 lb) <{{E}} (repWord [S1] (rm1 + 1) rb).

Definition cfgAL (l1 : N) (lb rb : side) : Q * tape :=
  (repWord [S1] l1 lb) <{{A}} rb.

Definition encodeBase (bs : BaseState) : Q * tape :=
  match bs with
  | BSStart0 => (const S0) <{{E}} (const S0)
  | BSSegEL l1 rm1 Ls Rs => cfgEL l1 rm1 (encSide Ls) (encSide Rs)
  | BSSegAL l1 Ls Rs => cfgAL l1 (encSide Ls) (encSide Rs)
  | BSHaltF1 l1 r1 Ls Rs =>
      (repWord [S1] l1 (encSide Ls)) {{F}}> (S1 >> repWord [S1] r1 (encSide Rs))
  | BSRt fc tl => cfgAL 0 (encFCL fc (encSide (rtapeToStack tl))) (encBlk 0 2 (const S0))
  end.

Fixpoint StackOK (s : Stack) : Prop :=
  match s with
  | SNil => True
  | SBr _ _ _ tl => StackOK tl
  | SWL _ tl => StackOK tl
  | SWR _ tl => StackOK tl
  | SFCR fc => FChainOK fc
  end.

Fixpoint RTapeOK (rt : RTape) : Prop :=
  match rt with
  | RWall _ => True
  | RCons _ _ tl => RTapeOK tl
  | RRaw _ s => StackOK s
  end.

Definition BaseStateOK (bs : BaseState) : Prop :=
  match bs with
  | BSStart0 => True
  | BSSegEL _ _ Ls Rs => StackOK Ls /\ StackOK Rs
  | BSSegAL _ Ls Rs => StackOK Ls /\ StackOK Rs
  | BSHaltF1 _ _ Ls Rs => StackOK Ls /\ StackOK Rs
  | BSRt fc tl => FChainOK fc /\ RTapeOK tl
  end.


(* ========================================================================== *)
(* Section 1: Arithmetic, Boolean, and Tape Helper Tactics & Lemmas           *)
(* ========================================================================== *)

Ltac abs_N_divmod_in t :=
  match t with
  | context [N.div ?a ?b] =>
      let q := fresh "q" in let r := fresh "r" in
      pose proof (N.div_mod a b ltac:(discriminate));
      pose proof (N.mod_lt a b ltac:(discriminate));
      set (q := a / b) in *; set (r := a mod b) in *;
      clearbody q r
  | context [N.modulo ?a ?b] =>
      let q := fresh "q" in let r := fresh "r" in
      pose proof (N.div_mod a b ltac:(discriminate));
      pose proof (N.mod_lt a b ltac:(discriminate));
      set (q := a / b) in *; set (r := a mod b) in *;
      clearbody q r
  end.

Ltac nlia :=
  repeat (
    match goal with
    | |- ?g => abs_N_divmod_in g
    | H : ?t |- _ => abs_N_divmod_in t
    | H := ?v : _ |- _ => abs_N_divmod_in v
    end);
  lia.

Lemma eq0_spec (x : N) : Bool.reflect (x = 0) (eq0 x). Proof. apply N.eqb_spec. Qed.
Lemma eq1_spec (x : N) : Bool.reflect (x = 1) (eq1 x). Proof. apply N.eqb_spec. Qed.
Lemma eq2_spec (x : N) : Bool.reflect (x = 2) (eq2 x). Proof. apply N.eqb_spec. Qed.
Lemma eq3_spec (x : N) : Bool.reflect (x = 3) (eq3 x). Proof. apply N.eqb_spec. Qed.
Lemma eq4_spec (x : N) : Bool.reflect (x = 4) (eq4 x). Proof. apply N.eqb_spec. Qed.

Lemma eq0_iff (x : N) : eq0 x = true <-> x = 0. Proof. apply N.eqb_eq. Qed.
Lemma eq1_iff (x : N) : eq1 x = true <-> x = 1. Proof. apply N.eqb_eq. Qed.
Lemma eq2_iff (x : N) : eq2 x = true <-> x = 2. Proof. apply N.eqb_eq. Qed.
Lemma eq3_iff (x : N) : eq3 x = true <-> x = 3. Proof. apply N.eqb_eq. Qed.
Lemma eq4_iff (x : N) : eq4 x = true <-> x = 4. Proof. apply N.eqb_eq. Qed.
Lemma eq5_iff (x : N) : eq5 x = true <-> x = 5. Proof. apply N.eqb_eq. Qed.
Lemma eq7_iff (x : N) : eq7 x = true <-> x = 7. Proof. apply N.eqb_eq. Qed.
Lemma eq8_iff (x : N) : eq8 x = true <-> x = 8. Proof. apply N.eqb_eq. Qed.
Lemma eq9_iff (x : N) : eq9 x = true <-> x = 9. Proof. apply N.eqb_eq. Qed.

Lemma s0_cons_const : @Cons Sym S0 (const S0) = const S0.
Proof. symmetry. apply const_unfold. Qed.

Lemma s0_cons_const_sym : @Cons sym S0 (const S0) = const S0.
Proof. symmetry. apply const_unfold. Qed.

Lemma repWord_0 w s : repWord w 0 s = s.
Proof. reflexivity. Qed.

Lemma repWord_1 w s : repWord w 1 s = w *> s.
Proof. reflexivity. Qed.

Lemma repWord_succ w n s : repWord w (N.succ n) s = w *> repWord w n s.
Proof. unfold repWord. apply N.iter_succ. Qed.

Lemma repWord_add1 w n s : repWord w (n + 1) s = w *> repWord w n s.
Proof. rewrite N.add_1_r. apply repWord_succ. Qed.

Lemma repWord_add w a b s : repWord w (a + b) s = repWord w a (repWord w b s).
Proof. unfold repWord. apply N.iter_add. Qed.

Lemma repWord_snoc (a : Sym) n s : repWord [a] n (a >> s) = repWord [a] (n + 1) s.
Proof.
  rewrite N.add_1_r. unfold repWord.
  symmetry. apply N.iter_succ_r.
Qed.

Lemma repWord_S0_const n : repWord [S0] n (const S0) = const S0.
Proof.
  induction n using N.peano_ind.
  - reflexivity.
  - rewrite repWord_succ. cbn [Str_app]. rewrite IHn. apply s0_cons_const.
Qed.

Lemma repBlk_0 z a s : repBlk z a 0 s = s.
Proof. reflexivity. Qed.

Lemma repBlk_1 z a s : repBlk z a 1 s = encBlk z a s.
Proof. reflexivity. Qed.

Lemma repBlk_succ z a n s : repBlk z a (N.succ n) s = encBlk z a (repBlk z a n s).
Proof. unfold repBlk. apply N.iter_succ. Qed.

Lemma repBlk_add1 z a n s : repBlk z a (n + 1) s = encBlk z a (repBlk z a n s).
Proof. rewrite N.add_1_r. apply repBlk_succ. Qed.

Lemma repBlk_add z a k1 k2 s : repBlk z a (k1 + k2) s = repBlk z a k1 (repBlk z a k2 s).
Proof. unfold repBlk. apply N.iter_add. Qed.

Lemma repBlk_comm1 z a k s : repBlk z a k (encBlk z a s) = encBlk z a (repBlk z a k s).
Proof.
  change (repBlk z a k (repBlk z a 1 s) = repBlk z a 1 (repBlk z a k s)).
  rewrite <- !repBlk_add, N.add_comm. reflexivity.
Qed.

Lemma repWord_comm1 w k s : repWord w k (w *> s) = w *> repWord w k s.
Proof.
  change (repWord w k (repWord w 1 s) = repWord w 1 (repWord w k s)).
  rewrite <- !repWord_add, N.add_comm. reflexivity.
Qed.

Lemma encBlk_unfold z a s :
  encBlk z a s = S0 >> repWord [S0] z (S1 >> repWord [S1] a s).
Proof.
  unfold encBlk. rewrite !repWord_add1. reflexivity.
Qed.

Lemma wLWord_eq lb :
  wLWord *> lb = encBlk 1 1 (encBlk 1 1 (encBlk 4 1 (encBlk 1 1 (encBlk 1 4 lb)))).
Proof. reflexivity. Qed.

Lemma wRWord_eq lb :
  wRWord *> lb = encBlk 2 3 (encBlk 2 0 (encBlk 2 0 (encBlk 2 5 (encBlk 0 0 lb)))).
Proof. reflexivity. Qed.

(* ========================================================================== *)
(* Section 2: Stack Encoding Lemmas                                           *)
(* ========================================================================== *)

Lemma encSide_pushWL km ts :
  encSide (pushWL km ts) = repWord wLWord (km + 1) (encSide ts).
Proof.
  destruct ts; try reflexivity.
  cbn [pushWL encSide].
  replace (k + km + 1 + 1) with ((km + 1) + (k + 1)) by lia.
  apply repWord_add.
Qed.

Lemma encSide_pushWR km ts :
  encSide (pushWR km ts) = repWord wRWord (km + 1) (encSide ts).
Proof.
  destruct ts; try reflexivity.
  cbn [pushWR encSide].
  replace (k + km + 1 + 1) with ((km + 1) + (k + 1)) by lia.
  apply repWord_add.
Qed.

Lemma encSide_coalBr z a km ts :
  encSide (coalBr z a km ts) = repBlk z a (km + 1) (encSide ts).
Proof.
  destruct ts; try reflexivity.
  cbn [coalBr].
  destruct (N.eqb_spec z z0); destruct (N.eqb_spec a a0); subst; cbn; try reflexivity.
  replace (k + km + 1 + 1) with ((km + 1) + (k + 1)) by lia.
  apply repBlk_add.
Qed.

Lemma encSide_decTok z a k ts :
  encBlk z a (encSide (decTok z a k ts)) = encSide (SBr z a k ts).
Proof.
  unfold decTok. destruct (eq0_spec k) as [->|Hne]; cbn [encSide].
  - reflexivity.
  - replace (k - 1 + 1) with k by lia. rewrite repBlk_add1. reflexivity.
Qed.

Lemma encSide_foldWL ts : encSide (foldWL ts) = encSide ts.
Proof.
  destruct ts as [|z0 a0 k0 ts1| | |]; try reflexivity.
  destruct ts1 as [|z1 a1 k1 ts2| | |]; try reflexivity.
  destruct ts2 as [|z2 a2 k2 ts3| | |]; try reflexivity.
  destruct ts3 as [|z3 a3 rb rest| | |]; try reflexivity.
  unfold foldWL.
  destruct (negb (eq0 k0) && eq1 z0 && eq1 a0 && eq4 z1 && eq1 a1 && eq0 k1 &&
            eq1 z2 && eq1 a2 && eq0 k2 && eq1 z3 && eq4 a3) eqn:Hcond; [| reflexivity].
  rewrite !andb_true_iff in Hcond.
  destruct Hcond as [[[[[[[[[[Hk0 Hz0] Ha0] Hz1] Ha1] Hk1] Hz2] Ha2] Hk2] Hz3] Ha3].
  apply negb_true_iff, N.eqb_neq in Hk0.
  apply N.eqb_eq in Hz0, Ha0, Hz1, Ha1, Hk1, Hz2, Ha2, Hk2, Hz3, Ha3.
  subst.
  assert (Hbase : encBlk 1 4 (encSide (if eq0 rb then rest else SBr 1 4 (rb - 1) rest)) =
                  encSide (SBr 1 4 rb rest)).
  { destruct (eq0_spec rb) as [->|Hr]; cbn [encSide].
    - reflexivity.
    - replace (rb - 1 + 1) with rb by lia. rewrite repBlk_add1. reflexivity. }
  destruct (eq0_spec (k0 - 1)) as [Hk01 | Hk0gt].
  - assert (k0 = 1) by lia. subst.
    rewrite encSide_pushWL, repWord_1, wLWord_eq, Hbase.
    cbn [encSide]. reflexivity.
  - cbn [encSide]. rewrite encSide_pushWL, repWord_1, wLWord_eq, Hbase.
    cbn [encSide].
    change (repBlk 1 1 (k0 - 1 - 1 + 1) (repBlk 1 1 2 (encBlk 4 1 (encBlk 1 1 (repBlk 1 4 (rb + 1) (encSide rest))))) =
            repBlk 1 1 (k0 + 1) (encBlk 4 1 (encBlk 1 1 (repBlk 1 4 (rb + 1) (encSide rest))))).
    rewrite <- repBlk_add. f_equal. lia.
Qed.

Lemma encSide_foldWR ts : encSide (foldWR ts) = encSide ts.
Proof.
  destruct ts as [|z0 a0 rt ts1| | |]; try reflexivity.
  destruct ts1 as [|z1 a1 k1 ts2| | |]; try reflexivity.
  destruct ts2 as [|z2 a2 k2 ts3| | |]; try reflexivity.
  destruct ts3 as [|z3 a3 rb rest| | |]; try reflexivity.
  unfold foldWR.
  destruct (eq2 z0 && eq3 a0 && eq2 z1 && eq0 a1 && eq1 k1 &&
            eq2 z2 && eq5 a2 && eq0 k2 && eq0 z3 && eq0 a3) eqn:Hcond; [| reflexivity].
  rewrite !andb_true_iff in Hcond.
  destruct Hcond as [[[[[[[[[Hz0 Ha0] Hz1] Ha1] Hk1] Hz2] Ha2] Hk2] Hz3] Ha3].
  apply N.eqb_eq in Hz0, Ha0, Hz1, Ha1, Hk1, Hz2, Ha2, Hk2, Hz3, Ha3.
  subst.
  assert (Hbase : encBlk 0 0 (encSide (if eq0 rb then rest else SBr 0 0 (rb - 1) rest)) =
                  encSide (SBr 0 0 rb rest)).
  { destruct (eq0_spec rb) as [->|Hr]; cbn [encSide].
    - reflexivity.
    - replace (rb - 1 + 1) with rb by lia. rewrite repBlk_add1. reflexivity. }
  destruct (eq0_spec rt) as [-> | Hrt].
  - rewrite encSide_pushWR, repWord_1, wRWord_eq, Hbase.
    cbn [encSide]. reflexivity.
  - cbn [encSide]. rewrite encSide_pushWR, repWord_1, wRWord_eq, Hbase.
    cbn [encSide].
    change (repBlk 2 3 (rt - 1 + 1) (repBlk 2 3 1 (encBlk 2 0 (encBlk 2 0 (encBlk 2 5 (repBlk 0 0 (rb + 1) (encSide rest)))))) =
            repBlk 2 3 (rt + 1) (encBlk 2 0 (encBlk 2 0 (encBlk 2 5 (repBlk 0 0 (rb + 1) (encSide rest)))))).
    rewrite <- repBlk_add. f_equal. lia.
Qed.

Lemma encSide_pushBrL z a km ts :
  encSide (pushBrL z a km ts) = repBlk z a (km + 1) (encSide ts).
Proof.
  unfold pushBrL. destruct (eq1 z && eq1 a).
  - rewrite encSide_foldWL, encSide_coalBr. reflexivity.
  - apply encSide_coalBr.
Qed.

Lemma encSide_pushBrR z a km ts :
  encSide (pushBrR z a km ts) = repBlk z a (km + 1) (encSide ts).
Proof.
  unfold pushBrR. destruct (eq2 z && eq3 a).
  - rewrite encSide_foldWR, encSide_coalBr. reflexivity.
  - apply encSide_coalBr.
Qed.

Lemma encSide_pushBrLOpt z a k Ls :
  encSide (pushBrLOpt z a k Ls) = repBlk z a k (encSide Ls).
Proof.
  unfold pushBrLOpt. destruct (eq0_spec k) as [->|Hk].
  - reflexivity.
  - rewrite encSide_pushBrL. replace (k - 1 + 1) with k by lia. reflexivity.
Qed.

Lemma encSide_pushBrROpt z a k Rs :
  encSide (pushBrROpt z a k Rs) = repBlk z a k (encSide Rs).
Proof.
  unfold pushBrROpt. destruct (eq0_spec k) as [->|Hk].
  - reflexivity.
  - rewrite encSide_pushBrR. replace (k - 1 + 1) with k by lia. reflexivity.
Qed.

Lemma encSide_pushWLOpt k Ls :
  encSide (pushWLOpt k Ls) = repWord wLWord k (encSide Ls).
Proof.
  unfold pushWLOpt. destruct (eq0_spec k) as [->|Hk].
  - reflexivity.
  - rewrite encSide_pushWL. replace (k - 1 + 1) with k by lia. reflexivity.
Qed.

Lemma encSide_pushWROpt k Rs :
  encSide (pushWROpt k Rs) = repWord wRWord k (encSide Rs).
Proof.
  unfold pushWROpt. destruct (eq0_spec k) as [->|Hk].
  - reflexivity.
  - rewrite encSide_pushWR. replace (k - 1 + 1) with k by lia. reflexivity.
Qed.

Lemma encSide_coal14 ts : encSide (coal14 ts) = encBlk 1 4 (encSide ts).
Proof.
  destruct ts; try reflexivity.
  cbn [coal14].
  destruct (eq1_spec z); destruct (eq4_spec a); subst; cbn; try reflexivity.
  rewrite repBlk_add1. reflexivity.
Qed.

Lemma encSide_coal00 ts : encSide (coal00 ts) = encBlk 0 0 (encSide ts).
Proof.
  destruct ts; try reflexivity.
  cbn [coal00].
  destruct (eq0_spec z); destruct (eq0_spec a); subst; cbn; try reflexivity.
  rewrite repBlk_add1. reflexivity.
Qed.

Lemma popBr1_empty_iff ts : popBr1 ts = PopEmpty <-> ts = SNil.
Proof.
  destruct ts as [|z a k tl|k tl|k tl|fc]; cbn [popBr1]; split; intro H; try discriminate; try reflexivity.
  - destruct (eq0 k); discriminate.
  - destruct (eq0 k); discriminate.
  - destruct (eq0 k); discriminate.
  - destruct fc as [|m c prev|m c prev]; [discriminate| |].
    + destruct (eq0 m); [discriminate | destruct (eq1 m); discriminate].
    + discriminate.
Qed.

Lemma popBr1_of_nonNil Rs : Rs <> SNil -> exists zr ar Rr, popBr1 Rs = PopOk zr ar Rr.
Proof.
  intro Hne. destruct (popBr1 Rs) as [|zr ar Rr] eqn:Hp.
  - exfalso. apply Hne, popBr1_empty_iff, Hp.
  - exists zr, ar, Rr. reflexivity.
Qed.

Lemma popBr1_ok_enc ts z a ts' :
  popBr1 ts = PopOk z a ts' -> encSide ts = encBlk z a (encSide ts').
Proof.
  intro H.
  destruct ts as [|zt at_ k rest|k rest|k rest|fc]; cbn [popBr1] in H; [discriminate| | | |].
  - destruct (eq0_spec k) as [->|Hk]; inversion H; subst; clear H; cbn [encSide].
    + reflexivity.
    + replace (k - 1 + 1) with k by lia. rewrite repBlk_add1. reflexivity.
  - destruct (eq0_spec k) as [->|Hk]; inversion H; subst; clear H; cbn [encSide].
    + rewrite repWord_1, wLWord_eq, encSide_coal14. reflexivity.
    + replace (k - 1 + 1) with k by lia. rewrite repWord_add1, wLWord_eq. reflexivity.
  - destruct (eq0_spec k) as [->|Hk]; inversion H; subst; clear H; cbn [encSide].
    + rewrite repWord_1, wRWord_eq, encSide_coal00. reflexivity.
    + replace (k - 1 + 1) with k by lia. rewrite repWord_add1, wRWord_eq. reflexivity.
  - destruct fc as [|m c prev|m c prev].
    + inversion H; subst. reflexivity.
    + destruct (eq0_spec m) as [->|Hm0].
      * inversion H; subst. reflexivity.
      * destruct (eq1_spec m) as [->|Hm1].
        -- inversion H; subst. reflexivity.
        -- inversion H; subst. cbn [encSide encFCR encFCROnto].
           unfold encSlot2. destruct (eq0_spec m); [lia|].
           replace (m - 2 + 1) with (m - 1) by lia. reflexivity.
    + inversion H; subst. clear H.
      cbn [encSide encFCR encFCROnto]. unfold encSlot2.
      destruct (eq0_spec (m - 2)) as [H0|H0].
      * reflexivity.
      * destruct (eq1_spec (m - 2)) as [H1|H1].
        -- cbn [encSide]. rewrite H1. reflexivity.
        -- cbn [encSide]. replace (m - 2 - 2 + 1) with (m - 2 - 1) by lia. reflexivity.
Qed.

Lemma encSide_head_zero ts : hd (encSide ts) = S0.
Proof.
  destruct ts as [|z a k tl|k tl|k tl|fc].
  - cbn. reflexivity.
  - cbn [encSide]. rewrite repBlk_add1, encBlk_unfold. reflexivity.
  - cbn [encSide]. rewrite repWord_add1. reflexivity.
  - cbn [encSide]. rewrite repWord_add1. reflexivity.
  - destruct fc as [|m c prev|m c prev].
    + cbn. reflexivity.
    + cbn [encSide encFCR encFCROnto]. unfold encSlot2.
      destruct (eq0 m); rewrite encBlk_unfold; reflexivity.
    + cbn [encSide encFCR encFCROnto]. rewrite encBlk_unfold. reflexivity.
Qed.

Lemma encSide_eq_zero_cons_tail Rs : encSide Rs = S0 >> tl (encSide Rs).
Proof.
  rewrite (Cons_unfold _ (encSide Rs)) at 1.
  rewrite encSide_head_zero. reflexivity.
Qed.

Lemma encSide_push11L n s : encSide (push11L n s) = repBlk 1 1 n (encSide s).
Proof.
  unfold push11L. destruct (eq0_spec n) as [->|Hn].
  - reflexivity.
  - rewrite encSide_pushBrL. replace (n - 1 + 1) with n by lia. reflexivity.
Qed.

Lemma encSide_push11Count n ts : encSide (push11Count n ts) = repBlk 1 1 n (encSide ts).
Proof.
  unfold push11Count. destruct (eq0_spec n) as [->|Hn].
  - reflexivity.
  - rewrite encSide_coalBr. replace (n - 1 + 1) with n by lia. reflexivity.
Qed.

Lemma popRun11L_enc ts : forall acc,
  repBlk 1 1 acc (encSide ts) = repBlk 1 1 (popRun11L ts acc).(r11_cnt) (encSide (popRun11L ts acc).(r11_tl)).
Proof.
  induction ts as [|z a k tl IH|k tl _|k tl _|fc]; intro acc; cbn [popRun11L]; try reflexivity.
  - destruct (eq1_spec z) as [->|Hz]; destruct (eq1_spec a) as [->|Ha]; cbn; try reflexivity.
    rewrite <- IH. cbn [encSide]. rewrite <- repBlk_add. f_equal. lia.
  - destruct (eq0_spec k) as [->|Hk]; cbn [encSide r11_cnt r11_tl].
    + rewrite repWord_1, wLWord_eq, encSide_coal14.
      change (repBlk 1 1 acc (repBlk 1 1 2 (encBlk 4 1 (encBlk 1 1 (encBlk 1 4 (encSide tl))))) =
              repBlk 1 1 (acc + 2) (encBlk 4 1 (encBlk 1 1 (encBlk 1 4 (encSide tl))))).
      symmetry. apply repBlk_add.
    + replace (k - 1 + 1) with k by lia. rewrite repWord_add1, wLWord_eq.
      change (repBlk 1 1 acc (repBlk 1 1 2 (encBlk 4 1 (encBlk 1 1 (encBlk 1 4 (repWord wLWord k (encSide tl)))))) =
              repBlk 1 1 (acc + 2) (encBlk 4 1 (encBlk 1 1 (encBlk 1 4 (repWord wLWord k (encSide tl)))))).
      symmetry. apply repBlk_add.
Qed.

Lemma encSide_pushRAfterEL1 Rs :
  encSide (pushRAfterEL1 Rs) = encBlk 0 2 (tl (encSide Rs)).
Proof.
  unfold pushRAfterEL1. destruct (popBr1 Rs) as [|zr ar Rt] eqn:Hp.
  - apply popBr1_empty_iff in Hp. subst.
    rewrite encSide_pushBrR. cbn [encSide]. rewrite (const_unfold _ S0) at 2. reflexivity.
  - rewrite (popBr1_ok_enc _ _ _ _ Hp).
    destruct (eq0_spec zr) as [->|Hzr].
    + rewrite encSide_pushBrR, repBlk_1, !encBlk_unfold. cbn [tl].
      rewrite !repWord_0. replace (ar + 3) with (3 + ar) by lia.
      rewrite repWord_add. reflexivity.
    + rewrite !encSide_pushBrR, !repBlk_1, !encBlk_unfold. cbn [tl].
      rewrite !repWord_0. replace zr with (1 + (zr - 1)) at 2 by lia.
      rewrite repWord_add. reflexivity.
Qed.

Definition encDig2 (st : N) (lb : side) : side :=
  if eq0 st then encBlk 4 1 lb else encBlk 1 4 lb.

Definition encDig4 (st : N) (lb : side) : side :=
  if eq0 st then encBlk 7 1 lb
  else if eq1 st then encBlk 1 2 (encBlk 2 1 lb)
  else if eq2 st then encBlk 4 4 lb
  else encBlk 1 7 lb.

Definition encDig8 (st : N) (lb : side) : side :=
  if eq0 st then encBlk 10 1 lb
  else if eq1 st then encBlk 1 2 (encBlk 5 1 lb)
  else if eq2 st then encBlk 4 2 (encBlk 2 1 lb)
  else if eq3 st then encBlk 1 5 (encBlk 2 1 lb)
  else if eq4 st then encBlk 7 4 lb
  else if eq5 st then encBlk 1 2 (encBlk 2 4 lb)
  else if (st =? 6) then encBlk 4 7 lb
  else encBlk 1 10 lb.

Lemma encSide_pushDig2 st tl : encSide (pushDig2 st tl) = encDig2 st (encSide tl).
Proof. unfold pushDig2, encDig2. destruct (eq0 st); rewrite encSide_coalBr; reflexivity. Qed.

Lemma encSide_pushDig4 st tl : encSide (pushDig4 st tl) = encDig4 st (encSide tl).
Proof.
  unfold pushDig4, encDig4.
  destruct (eq0 st); [rewrite encSide_coalBr; reflexivity|].
  destruct (eq1 st); [rewrite !encSide_coalBr; reflexivity|].
  destruct (eq2 st); rewrite encSide_coalBr; reflexivity.
Qed.

Lemma encSide_pushDig8 st tl : encSide (pushDig8 st tl) = encDig8 st (encSide tl).
Proof.
  unfold pushDig8, encDig8.
  repeat match goal with |- context [if ?b then _ else _] => destruct b end;
    rewrite !encSide_coalBr; reflexivity.
Qed.

Lemma encSide_wL_unfold km ts :
  encSide (SWL km ts) = repBlk 1 1 2 (encDig2 0 (encSide (unfoldWLRest km ts))).
Proof.
  unfold unfoldWLRest, encDig2. destruct (eq0_spec km) as [->|Hk]; cbn [encSide].
  - rewrite repWord_1, wLWord_eq, encSide_coal14. reflexivity.
  - replace (km - 1 + 1) with km by lia. rewrite repWord_add1, wLWord_eq. reflexivity.
Qed.

(* ========================================================================== *)
(* Section 3: Fast Raw-Step Tactics, Sweeps, & Micro-Step Soundness           *)
(* ========================================================================== *)

Definition ptrans {c1 c2 c3} (h1 : c1 -[ tm_mir ]->+ c2) (h2 : c2 -[ tm_mir ]->+ c3) :
    c1 -[ tm_mir ]->+ c3 := progress_trans tm_mir c1 c2 c3 h1 h2.

Definition ps_trans {c1 c2 c3} (h1 : c1 -[ tm_mir ]->+ c2) (h2 : c2 -[ tm_mir ]->* c3) :
    c1 -[ tm_mir ]->+ c3 := progress_evstep_trans tm_mir c1 c2 c3 h1 h2.

Definition sp_trans {c1 c2 c3} (h1 : c1 -[ tm_mir ]->* c2) (h2 : c2 -[ tm_mir ]->+ c3) :
    c1 -[ tm_mir ]->+ c3 := evstep_progress_trans tm_mir c1 c2 c3 h1 h2.

Definition ss_trans {c1 c2 c3} (h1 : c1 -[ tm_mir ]->* c2) (h2 : c2 -[ tm_mir ]->* c3) :
    c1 -[ tm_mir ]->* c3 := evstep_trans tm_mir c1 c2 c3 h1 h2.

Definition p_to_s {c1 c2} (h : c1 -[ tm_mir ]->+ c2) : c1 -[ tm_mir ]->* c2 :=
  progress_evstep tm_mir c1 c2 h.

Ltac mir_norm_head :=
  repeat match goal with
  | |- context [hd (const ?x)] => rewrite (const_unfold _ x)
  | |- context [tl (const ?x)] => rewrite (const_unfold _ x)
  end; cbn [hd tl].

Ltac mir_step_ev :=
  mir_norm_head;
  lazymatch goal with
  | |- (?q, (?l, ?s, ?r)) -[ tm_mir ]->* _ =>
      let res := eval cbv [tm_mir] in (tm_mir (q, s)) in
      lazymatch res with
      | Some (?s', L, ?q') => eapply evstep_step; [eapply step_left; reflexivity | unfold move_left]
      | Some (?s', R, ?q') => eapply evstep_step; [eapply step_right; reflexivity | unfold move_right]
      end
  end.

Ltac mir_step_prog :=
  mir_norm_head;
  lazymatch goal with
  | |- (?q, (?l, ?s, ?r)) -[ tm_mir ]->+ _ =>
      let res := eval cbv [tm_mir] in (tm_mir (q, s)) in
      lazymatch res with
      | Some (?s', L, ?q') => eapply progress_intro; [eapply step_left; reflexivity | unfold move_left]
      | Some (?s', R, ?q') => eapply progress_intro; [eapply step_right; reflexivity | unfold move_right]
      end
  end.

Ltac mir_finish :=
  mir_norm_head;
  repeat (rewrite s0_cons_const || rewrite s0_cons_const_sym);
  try apply evstep_refl.

Ltac mir_run0 := mir_step_prog; mir_finish.
Ltac mir_run2 := mir_step_prog; mir_step_ev; mir_step_ev; mir_finish.
Ltac mir_steps :=
  mir_step_prog;
  repeat (
    mir_norm_head;
    first [
      (repeat (rewrite s0_cons_const || rewrite s0_cons_const_sym); apply evstep_refl)
    | mir_step_ev
    ]
  ).

Ltac mir_auto :=
  mir_step_prog;
  repeat (
    mir_norm_head;
    first [
      (repeat rewrite s0_cons_const; apply evstep_refl; fail)
    | mir_step_ev
    ]
  ).

(* Helper: rewrite repWord [s] (n + k) where k is a concrete positive literal *)
Lemma repWord_plus2 a n s : repWord [a] (n + 2) s = a >> a >> repWord [a] n s.
Proof. replace (n + 2) with (2 + n) by lia. rewrite repWord_add. reflexivity. Qed.

Lemma repWord_plus3 a n s : repWord [a] (n + 3) s = a >> a >> a >> repWord [a] n s.
Proof. replace (n + 3) with (3 + n) by lia. rewrite repWord_add. reflexivity. Qed.

Lemma repWord_plus4 a n s : repWord [a] (n + 4) s = a >> a >> a >> a >> repWord [a] n s.
Proof. replace (n + 4) with (4 + n) by lia. rewrite repWord_add. reflexivity. Qed.

Lemma repWord_plus5 a n s : repWord [a] (n + 5) s = a >> a >> a >> a >> a >> repWord [a] n s.
Proof. replace (n + 5) with (5 + n) by lia. rewrite repWord_add. reflexivity. Qed.

Lemma repWord_2 a s : repWord [a] 2 s = a >> a >> s. Proof. reflexivity. Qed.
Lemma repWord_3 a s : repWord [a] 3 s = a >> a >> a >> s. Proof. reflexivity. Qed.
Lemma repWord_4 a s : repWord [a] 4 s = a >> a >> a >> a >> s. Proof. reflexivity. Qed.
Lemma repWord_5 a s : repWord [a] 5 s = a >> a >> a >> a >> a >> s. Proof. reflexivity. Qed.

Ltac norm_rep :=
  repeat (
    rewrite repWord_0
    || rewrite repWord_1
    || rewrite repWord_2
    || rewrite repWord_3
    || rewrite repWord_4
    || rewrite repWord_5
    || rewrite repWord_add1
    || rewrite repWord_plus2
    || rewrite repWord_plus3
    || rewrite repWord_plus4
    || rewrite repWord_plus5
    || (progress cbn [Str_app tl])
  ).

Lemma sweep_E1 k : forall l r,
  (l {{E}}> repWord [S1] k r) -[ tm_mir ]->* (repWord [S0] k l {{E}}> r).
Proof.
  induction k using N.peano_ind; intros l r.
  - apply evstep_refl.
  - rewrite repWord_succ. cbn [Str_app].
    eapply evstep_step; [mir_norm_head; eapply step_right; reflexivity|].
    unfold move_right.
    eapply ss_trans; [apply IHk|].
    rewrite repWord_snoc, N.add_1_r. apply evstep_refl.
Qed.

Lemma sweep_AL1 k : forall l r,
  ((S1 >> repWord [S0] k l) <{{A}} r) -[ tm_mir ]->* ((S1 >> l) <{{A}} repWord [S0] k r).
Proof.
  induction k using N.peano_ind; intros l r.
  - apply evstep_refl.
  - rewrite repWord_succ. cbn [Str_app].
    eapply ss_trans.
    + apply p_to_s. norm_rep; mir_run2.
    + eapply ss_trans; [apply IHk|].
      rewrite repWord_snoc, N.add_1_r. apply evstep_refl.
Qed.


Lemma cfgEL_sweep_gt1 (l1 rm1 : N) (lb rb : side) :
  1 <= l1 -> 2 <= rm1 -> hd rb = S0 ->
  cfgEL l1 rm1 lb rb -[ tm_mir ]->+
  cfgAL 0 (repWord [S0] (rm1 - 1) (repWord [S1] (l1 - 1) lb)) (encBlk 0 2 (tl rb)).
Proof.
  intros Hl Hr Hhd.
  remember (l1 - 1) as l1' eqn:Hl1'.
  assert (Hl1eq : l1 = l1' + 1) by lia. subst l1.
  unfold cfgEL, cfgAL.
  replace (l1' + 1 - 1) with l1' by lia.
  rewrite (repWord_add1 [S1] l1' lb). cbn [Str_app hd tl].
  eapply ps_trans.
  - eapply progress_intro; [eapply step_right; reflexivity | unfold move_right; apply evstep_refl].
  - eapply ss_trans; [apply (sweep_E1 (rm1 + 1))|].
    assert (Hle : repWord [S0] (rm1 + 1) (Cons (A:=Sym) S0 (repWord [S1] l1' lb)) =
                  S0 >> S0 >> S0 >> repWord [S0] (rm1 - 1) (repWord [S1] l1' lb)).
    { rewrite repWord_snoc. replace (rm1 + 1 + 1) with (3 + (rm1 - 1)) by lia.
      rewrite repWord_add. reflexivity. }
    rewrite Hle.
    rewrite (Cons_unfold _ rb) at 1. rewrite Hhd.
    rewrite encBlk_unfold. norm_rep.
    apply p_to_s. mir_steps.
Qed.

Lemma cfgAL_1_sweep (zl al : N) (lb rb : side) :
  cfgAL 1 (encBlk zl al lb) rb -[ tm_mir ]->+
  cfgAL (al + 2) lb (repWord [S0] (zl + 1) rb).
Proof.
  unfold cfgAL, encBlk.
  rewrite repWord_1. cbn [Str_app].
  replace (zl + 1) with (1 + zl) by lia. rewrite repWord_add, repWord_1. cbn [Str_app].
  eapply ps_trans.
  - mir_run2.
  - eapply ss_trans; [apply (sweep_AL1 zl)|].
    rewrite repWord_snoc. replace (zl + 1) with (1 + zl) by lia.
    rewrite repWord_plus2, repWord_add1. apply evstep_refl.
Qed.

Definition ValidOut (bs : BaseState) (o : StepOut) : Prop :=
  encodeBase bs -[ tm_mir ]->+ encodeBase (outToBS o).

Lemma stepStart0_sound :
  encodeBase BSStart0 -[ tm_mir ]->+ encodeBase (BSSegAL 0 SNil (SBr 0 2 0 SNil)).
Proof.
  unfold encodeBase, cfgAL, encSide, repBlk, encBlk, repWord. cbn.
  mir_steps.
Qed.

Lemma stepMicroEL_sound l1 rm1 Ls Rs :
  ValidOut (BSSegEL l1 rm1 Ls Rs) (stepMicroEL l1 rm1 Ls Rs).
Proof.
  unfold ValidOut, stepMicroEL.
  destruct (eq0_spec l1) as [->|Hl10].
  - destruct (popBr1 Ls) as [|z a Ltl] eqn:HpL.
    + apply popBr1_empty_iff in HpL. subst.
      cbn [outToBS encodeBase]. unfold cfgEL, cfgAL.
      rewrite encSide_pushBrR, repBlk_1, encBlk_unfold. cbn [encSide]. norm_rep. mir_steps.
    + pose proof (popBr1_ok_enc _ _ _ _ HpL) as HeL.
      destruct (eq0_spec z) as [->|Hz0].
      * cbn [outToBS encodeBase]. unfold cfgEL. rewrite HeL, encBlk_unfold. norm_rep. mir_run0.
      * destruct (eq1_spec z) as [->|Hz1].
        -- cbn [outToBS encodeBase]. unfold cfgEL. rewrite HeL, encBlk_unfold. norm_rep. mir_run2.
        -- destruct (eq2_spec z) as [->|Hz2].
           ++ cbn [outToBS encodeBase]. unfold cfgEL. rewrite HeL, encBlk_unfold. norm_rep. mir_steps.
           ++ destruct (eq3_spec z) as [->|Hz3].
              ** cbn [outToBS encodeBase]. unfold cfgEL, cfgAL.
                 rewrite HeL, encSide_pushBrR, repBlk_1, !encBlk_unfold. norm_rep. mir_steps.
              ** cbn [outToBS encodeBase]. unfold cfgEL, cfgAL.
                 rewrite HeL, encSide_pushBrL, encSide_pushBrR, !repBlk_1, !encBlk_unfold.
                 replace z with ((z - 4) + 4) at 1 by lia. norm_rep. mir_steps.
  - destruct (eq1_spec l1) as [->|Hl11].
    + destruct (eq0_spec rm1) as [->|Hr0].
      * destruct (popBr1 Ls) as [|z a Ltl] eqn:HpL.
        -- apply popBr1_empty_iff in HpL. subst.
           cbn [outToBS encodeBase]. unfold cfgEL, cfgAL.
           rewrite encSide_pushRAfterEL1, (encSide_eq_zero_cons_tail Rs), encBlk_unfold.
           cbn [encSide tl]. norm_rep. mir_steps.
        -- pose proof (popBr1_ok_enc _ _ _ _ HpL) as HeL.
           destruct (eq0_spec z) as [->|Hz0].
           ++ cbn [outToBS encodeBase]. unfold cfgEL, cfgAL.
              rewrite HeL, encSide_pushRAfterEL1, (encSide_eq_zero_cons_tail Rs), !encBlk_unfold.
              cbn [tl]. norm_rep. mir_steps.
           ++ cbn [outToBS encodeBase]. unfold cfgEL, cfgAL.
              rewrite HeL, encSide_pushBrL, encSide_pushRAfterEL1, (encSide_eq_zero_cons_tail Rs), repBlk_1, !encBlk_unfold.
              cbn [tl]. replace z with ((z - 1) + 1) at 1 by lia. norm_rep. mir_steps.
      * destruct (eq1_spec rm1) as [->|Hr1].
        -- cbn [outToBS encodeBase]. unfold cfgEL, cfgAL.
           rewrite encSide_pushRAfterEL1, (encSide_eq_zero_cons_tail Rs), (encSide_eq_zero_cons_tail Ls), encBlk_unfold.
           cbn [tl]. norm_rep. mir_steps.
        -- destruct (popBr1 Ls) as [|z a Ltl] eqn:HpL.
           ++ apply popBr1_empty_iff in HpL. subst.
              cbn [outToBS encodeBase]. rewrite encSide_pushRAfterEL1. cbn [encSide].
              eapply ps_trans; [apply cfgEL_sweep_gt1; [lia|lia|apply encSide_head_zero]|].
              rewrite repWord_0, repWord_S0_const. apply evstep_refl.
           ++ pose proof (popBr1_ok_enc _ _ _ _ HpL) as HeL.
              cbn [outToBS encodeBase]. rewrite HeL, encSide_pushBrL, encSide_pushRAfterEL1, repBlk_1.
              eapply ps_trans; [apply cfgEL_sweep_gt1; [lia|lia|apply encSide_head_zero]|].
              rewrite repWord_0. unfold encBlk. rewrite <- repWord_add.
              replace (rm1 - 1 + (z + 1)) with (z + (rm1 - 2) + 1 + 1) by lia. apply evstep_refl.
    + remember (l1 - 2) as l2 eqn:Hl2. assert (Hl1eq : l1 = l2 + 2) by lia. subst l1.
      replace (l2 + 2 - 2) with l2 by lia.
      destruct (eq0_spec rm1) as [->|Hr0].
      * destruct (popBr1 Rs) as [|zr ar Rt] eqn:HpR.
        -- apply popBr1_empty_iff in HpR. subst.
           cbn [outToBS encodeBase]. unfold cfgEL. cbn [encSide]. norm_rep. mir_steps.
        -- pose proof (popBr1_ok_enc _ _ _ _ HpR) as HeR.
           destruct (eq0_spec zr) as [->|Hzr].
           ++ cbn [outToBS encodeBase]. unfold cfgEL. rewrite HeR, encBlk_unfold. norm_rep. mir_steps.
           ++ remember (zr - 1) as zr' eqn:Hzr'. assert (Hzreq : zr = zr' + 1) by lia. subst zr.
              replace (zr' + 1 - 1) with zr' by lia.
              cbn [outToBS encodeBase]. unfold cfgEL.
              rewrite HeR, encSide_pushBrR, repBlk_1, !encBlk_unfold. norm_rep. mir_steps.
      * destruct (eq1_spec rm1) as [->|Hr1].
        -- cbn [outToBS encodeBase]. unfold cfgEL, cfgAL.
           rewrite encSide_pushRAfterEL1, (encSide_eq_zero_cons_tail Rs), encBlk_unfold.
           cbn [tl]. norm_rep. mir_steps.
        -- cbn [outToBS encodeBase].
           rewrite encSide_pushBrL, encSide_pushRAfterEL1, repBlk_1.
           eapply ps_trans; [apply cfgEL_sweep_gt1; [lia|lia|apply encSide_head_zero]|].
           unfold encBlk.
           replace (rm1 - 1) with (rm1 - 2 + 1) by lia.
           replace (l2 + 2 - 1) with (l2 + 1) by lia. apply evstep_refl.
Qed.

Lemma stepMicroAL_sound l1 Ls Rs :
  ValidOut (BSSegAL l1 Ls Rs) (stepMicroAL l1 Ls Rs).
Proof.
  unfold ValidOut, stepMicroAL.
  destruct (eq0_spec l1) as [->|Hl0].
  - assert (Hmain : forall p1 L',
      encSide Ls = S0 >> repWord [S1] p1 (encSide L') ->
      encodeBase (BSSegAL 0 Ls Rs) -[ tm_mir ]->+
      encodeBase (outToBS (
        match popBr1 Rs with
        | PopEmpty => SOAL (p1 + 2) L' SNil
        | PopOk zr ar Rt =>
            if negb (eq0 zr) then SOAL (p1 + 2) L' (pushBrR (zr - 1) ar 0 Rt)
            else if negb (eq0 ar) then SOEL (p1 + 3) (ar - 1) L' Rt
            else
              match popBr1 Rt with
              | PopEmpty => SOEL (p1 + 3) 0 L' SNil
              | PopOk zr2 ar2 Rt2 =>
                  if eq0 zr2 then SOEL (p1 + 3) (ar2 + 1) L' Rt2
                  else SOEL (p1 + 3) 0 L' (pushBrR (zr2 - 1) ar2 0 Rt2)
              end
        end))).
    { intros p1 L' HeL.
      destruct (popBr1 Rs) as [|zr ar Rt] eqn:HpR.
      - apply popBr1_empty_iff in HpR. subst.
        cbn [outToBS encodeBase]. unfold cfgAL. rewrite HeL. cbn [encSide]. norm_rep. mir_run2.
      - pose proof (popBr1_ok_enc _ _ _ _ HpR) as HeR.
        destruct (eq0_spec zr) as [->|Hzr]; cbn [negb].
        + destruct (eq0_spec ar) as [->|Har]; cbn [negb].
          * destruct (popBr1 Rt) as [|zr2 ar2 Rt2] eqn:HpR2.
            -- apply popBr1_empty_iff in HpR2. subst.
               cbn [outToBS encodeBase]. unfold cfgAL, cfgEL.
               rewrite HeL, HeR, encBlk_unfold. cbn [encSide]. norm_rep. mir_steps.
            -- pose proof (popBr1_ok_enc _ _ _ _ HpR2) as HeR2.
               destruct (eq0_spec zr2) as [->|Hzr2].
               ++ cbn [outToBS encodeBase]. unfold cfgAL, cfgEL.
                  rewrite HeL, HeR, HeR2, !encBlk_unfold. norm_rep. mir_steps.
               ++ remember (zr2 - 1) as zr2' eqn:Hz2'. assert (Hz2eq : zr2 = zr2' + 1) by lia. subst zr2.
                  replace (zr2' + 1 - 1) with zr2' by lia.
                  cbn [outToBS encodeBase]. unfold cfgAL, cfgEL.
                  rewrite HeL, HeR, HeR2, encSide_pushBrR, repBlk_1, !encBlk_unfold. norm_rep. mir_steps.
          * remember (ar - 1) as ar1 eqn:Har1. assert (Hareq : ar = ar1 + 1) by lia. subst ar.
            replace (ar1 + 1 - 1) with ar1 by lia.
            cbn [outToBS encodeBase]. unfold cfgAL, cfgEL.
            rewrite HeL, HeR, encBlk_unfold. norm_rep. mir_steps.
        + remember (zr - 1) as zr1 eqn:Hzr1. assert (Hzreq : zr = zr1 + 1) by lia. subst zr.
          replace (zr1 + 1 - 1) with zr1 by lia.
          cbn [outToBS encodeBase]. unfold cfgAL.
          rewrite HeL, HeR, encSide_pushBrR, repBlk_1, !encBlk_unfold. norm_rep. mir_run2. }
    destruct (popBr1 Ls) as [|zl al Ltl] eqn:HpL.
    + apply Hmain. apply popBr1_empty_iff in HpL. subst.
      cbn [encSide]. rewrite repWord_0. apply const_unfold.
    + pose proof (popBr1_ok_enc _ _ _ _ HpL) as HeL.
      destruct (eq0_spec zl) as [->|Hzl].
      * apply Hmain. rewrite HeL, encBlk_unfold, repWord_0, repWord_add1. reflexivity.
      * apply Hmain. rewrite HeL, encSide_pushBrL, repBlk_1, !encBlk_unfold, repWord_0.
        replace zl with ((zl - 1) + 1) at 1 by lia. rewrite repWord_add1. reflexivity.
  - destruct (eq1_spec l1) as [->|Hl1].
    + destruct (popBr1 Ls) as [|zl al Ltl] eqn:HpL.
      * apply popBr1_empty_iff in HpL. subst.
        destruct (popBr1 Rs) as [|zr ar Rt] eqn:HpR.
        -- apply popBr1_empty_iff in HpR. subst.
           cbn [outToBS encodeBase]. unfold cfgAL. cbn [encSide]. norm_rep. mir_run2.
        -- pose proof (popBr1_ok_enc _ _ _ _ HpR) as HeR.
           cbn [outToBS encodeBase]. unfold cfgAL.
           rewrite HeR, encSide_pushBrR, repBlk_1, !encBlk_unfold. cbn [encSide]. norm_rep. mir_run2.
      * pose proof (popBr1_ok_enc _ _ _ _ HpL) as HeL.
        destruct (popBr1 Rs) as [|zr ar Rt] eqn:HpR.
        -- apply popBr1_empty_iff in HpR. subst.
           cbn [outToBS encodeBase]. rewrite HeL. cbn [encSide].
           eapply ps_trans; [apply cfgAL_1_sweep|].
           rewrite repWord_S0_const. apply evstep_refl.
        -- pose proof (popBr1_ok_enc _ _ _ _ HpR) as HeR.
           cbn [outToBS encodeBase]. rewrite HeL, HeR, encSide_pushBrR, repBlk_1.
           eapply ps_trans; [apply cfgAL_1_sweep|].
           unfold encBlk. rewrite <- repWord_add.
           replace (zl + 1 + (zr + 1)) with (zr + zl + 1 + 1) by lia. apply evstep_refl.
    + destruct (eq2_spec l1) as [->|Hl2].
      * assert (HR2 : encSide (match popBr1 Rs with
                               | PopEmpty => pushBrR 0 0 0 SNil
                               | PopOk zr ar Rt => pushBrR 0 0 0 (pushBrR (zr + 2) ar 0 Rt)
                               end) = encBlk 0 0 (S0 >> S0 >> encSide Rs)).
        { destruct (popBr1 Rs) as [|zr ar Rt] eqn:HpR.
          - apply popBr1_empty_iff in HpR. subst.
            rewrite encSide_pushBrR, repBlk_1. cbn [encSide]. rewrite !s0_cons_const_sym. reflexivity.
          - rewrite (popBr1_ok_enc _ _ _ _ HpR), !encSide_pushBrR, !repBlk_1.
            unfold encBlk. norm_rep. reflexivity. }
        destruct (popBr1 Ls) as [|zl al Ltl] eqn:HpL.
        -- apply popBr1_empty_iff in HpL. subst.
           cbn [outToBS encodeBase]. unfold cfgAL. rewrite HR2, encBlk_unfold. cbn [encSide]. norm_rep. mir_steps.
        -- pose proof (popBr1_ok_enc _ _ _ _ HpL) as HeL.
           destruct (eq0_spec zl) as [->|Hzl0].
           ++ destruct (popBr1 Rs) as [|zr ar Rt] eqn:HpR.
              ** apply popBr1_empty_iff in HpR. subst.
                 cbn [outToBS encodeBase]. unfold cfgAL, cfgEL. rewrite HeL, encBlk_unfold. cbn [encSide]. norm_rep. mir_steps.
              ** pose proof (popBr1_ok_enc _ _ _ _ HpR) as HeR.
                 cbn [outToBS encodeBase]. unfold cfgAL, cfgEL.
                 rewrite HeL, HeR, encSide_pushBrR, repBlk_1, !encBlk_unfold. norm_rep. mir_steps.
           ++ destruct (eq1_spec zl) as [->|Hzl1].
              ** cbn [outToBS encodeBase]. unfold cfgAL. rewrite HeL, HR2, !encBlk_unfold. norm_rep. mir_steps.
              ** cbn [outToBS encodeBase]. unfold cfgAL.
                 rewrite HeL, encSide_pushBrL, repBlk_1, HR2, !encBlk_unfold.
                 replace zl with ((zl - 2) + 2) at 1 by lia. norm_rep. mir_steps.
      * remember (l1 - 3) as l3 eqn:Hl3. assert (Hl1eq : l1 = l3 + 3) by lia. subst l1.
        replace (l3 + 3 - 3) with l3 by lia.
        destruct (popBr1 Rs) as [|zr ar Rt] eqn:HpR.
        -- apply popBr1_empty_iff in HpR. subst.
           cbn [outToBS encodeBase]. unfold cfgAL, cfgEL. cbn [encSide]. norm_rep. mir_run2.
        -- pose proof (popBr1_ok_enc _ _ _ _ HpR) as HeR.
           cbn [outToBS encodeBase]. unfold cfgAL, cfgEL.
           rewrite HeR, encSide_pushBrR, repBlk_1, !encBlk_unfold. norm_rep. mir_run2.
Qed.


Lemma eq5_spec (x : N) : Bool.reflect (x = 5) (eq5 x).
Proof. unfold eq5. apply N.eqb_spec. Qed.
Lemma eq7_spec (x : N) : Bool.reflect (x = 7) (eq7 x).
Proof. unfold eq7. apply N.eqb_spec. Qed.
Lemma eq8_spec (x : N) : Bool.reflect (x = 8) (eq8 x).
Proof. unfold eq8. apply N.eqb_spec. Qed.
Lemma eq9_spec (x : N) : Bool.reflect (x = 9) (eq9 x).
Proof. unfold eq9. apply N.eqb_spec. Qed.

(* ========================================================================== *)
(* Section 1: Symbolic Linear-Expression RState Multi-Step Engine             *)
(* ========================================================================== *)

Inductive NExpr : Type :=
| NC (k : N) : NExpr
| NV (idx : nat) (k : N) : NExpr.

Definition evalNE (env : nat -> N) (e : NExpr) : N :=
  match e with
  | NC k => k
  | NV i k => env i + k
  end.

Definition neAddC (e : NExpr) (d : N) : NExpr :=
  match e with
  | NC k => NC (k + d)
  | NV i k => NV i (k + d)
  end.

Definition nePred (e : NExpr) : option NExpr :=
  match e with
  | NC k => if eq0 k then None else Some (NC (k - 1))
  | NV i k => if eq0 k then None else Some (NV i (k - 1))
  end.

Definition neSubC (e : NExpr) (d : N) : option NExpr :=
  match e with
  | NC k => if (d <=? k) then Some (NC (k - d)) else None
  | NV i k => if (d <=? k) then Some (NV i (k - d)) else None
  end.

Definition neIsZero (e : NExpr) : option bool :=
  match e with
  | NC k => Some (eq0 k)
  | NV _ k => if eq0 k then None else Some false
  end.

Definition neAdd (e1 e2 : NExpr) : option NExpr :=
  match e1, e2 with
  | NC k1, NC k2 => Some (NC (k1 + k2))
  | NC k1, NV i k2 => Some (NV i (k1 + k2))
  | NV i k1, NC k2 => Some (NV i (k1 + k2))
  | NV _ _, NV _ _ => None
  end.

Definition eqNE (e1 e2 : NExpr) : bool :=
  match e1, e2 with
  | NC k1, NC k2 => (k1 =? k2)
  | NV i1 k1, NV i2 k2 => Nat.eqb i1 i2 && (k1 =? k2)
  | _, _ => false
  end.

Inductive RState : Type :=
| RSEL (l1 rm1 : NExpr) (Ls Rs : list (NExpr * NExpr)) : RState
| RSAL (l1 : NExpr) (Ls Rs : list (NExpr * NExpr)) : RState.

Definition eqPairList (l1 l2 : list (NExpr * NExpr)) : bool :=
  (fix go a b :=
    match a, b with
    | [], [] => true
    | (x1, y1) :: t1, (x2, y2) :: t2 => eqNE x1 x2 && eqNE y1 y2 && go t1 t2
    | _, _ => false
    end) l1 l2.

Definition eqRState (s1 s2 : RState) : bool :=
  match s1, s2 with
  | RSEL l1 r1 L1 R1, RSEL l2 r2 L2 R2 =>
      eqNE l1 l2 && eqNE r1 r2 && eqPairList L1 L2 && eqPairList R1 R2
  | RSAL l1 L1 R1, RSAL l2 L2 R2 =>
      eqNE l1 l2 && eqPairList L1 L2 && eqPairList R1 R2
  | _, _ => false
  end.

Definition rstateAfterEL1 (zr ar : NExpr) (Rt : list (NExpr * NExpr)) : option (list (NExpr * NExpr)) :=
  match neIsZero zr with
  | Some true => Some ((NC 0, neAddC ar 3) :: Rt)
  | Some false =>
      match nePred zr with
      | Some zr' => Some ((NC 0, NC 2) :: (zr', ar) :: Rt)
      | None => None
      end
  | None => None
  end.

Definition stepRState (rs : RState) : option RState :=
  match rs with
  | RSEL l1 rm1 Ls Rs =>
      match l1 with
      | NC 0 =>
          match Ls with
          | (NC 1, a) :: Ltl => Some (RSEL a (neAddC rm1 3) Ltl Rs)
          | (NC 2, a) :: Ltl => Some (RSEL (neAddC a 1) (neAddC rm1 3) Ltl Rs)
          | (NC 3, a) :: Ltl => Some (RSAL (neAddC a 1) Ltl ((NC 0, neAddC rm1 3) :: Rs))
          | (z, a) :: Ltl =>
              match neSubC z 4 with
              | Some z4 => Some (RSAL (NC 0) ((z4, a) :: Ltl) ((NC 0, neAddC rm1 3) :: Rs))
              | None => None
              end
          | [] => None
          end
      | NC 1 =>
          match Rs with
          | (zr, ar) :: Rt =>
              match rstateAfterEL1 zr ar Rt with
              | None => None
              | Some R' =>
                  match rm1 with
                  | NC 0 =>
                      match Ls with
                      | (z, a) :: Ltl =>
                          match neIsZero z with
                          | Some true => Some (RSAL (neAddC a 1) Ltl R')
                          | Some false =>
                              match nePred z with
                              | Some z1 => Some (RSAL (NC 0) ((z1, a) :: Ltl) R')
                              | None => None
                              end
                          | None => None
                          end
                      | [] => None
                      end
                  | NC 1 => Some (RSAL (NC 0) Ls R')
                  | _ =>
                      match neSubC rm1 2, Ls with
                      | Some r3, (z, a) :: Ltl =>
                          match neAdd z r3 with
                          | Some zr3 => Some (RSAL (NC 0) ((neAddC zr3 1, a) :: Ltl) R')
                          | None => None
                          end
                      | _, _ => None
                      end
                  end
              end
          | [] => None
          end
      | _ =>
          match neSubC l1 2, Rs with
          | Some l2, (zr, ar) :: Rt =>
              match rm1 with
              | NC 0 =>
                  match neIsZero zr with
                  | Some true => Some (RSEL (neAddC l2 1) (neAddC ar 3) Ls Rt)
                  | Some false =>
                      match nePred zr with
                      | Some zr' => Some (RSEL (neAddC l2 1) (NC 2) Ls ((zr', ar) :: Rt))
                      | None => None
                      end
                  | None => None
                  end
              | NC 1 =>
                  match rstateAfterEL1 zr ar Rt with
                  | Some R' => Some (RSAL (neAddC l2 1) Ls R')
                  | None => None
                  end
              | _ =>
                  match neSubC rm1 2, rstateAfterEL1 zr ar Rt with
                  | Some r3, Some R' => Some (RSAL (NC 0) ((r3, l2) :: Ls) R')
                  | _, _ => None
                  end
              end
          | _, _ => None
          end
      end
  | RSAL l1 Ls Rs =>
      match l1 with
      | NC 0 =>
          match Ls, Rs with
          | (zl, al) :: Ltl, (zr, ar) :: Rt =>
              let pL :=
                match neIsZero zl with
                | Some true => Some (neAddC al 1, Ltl)
                | Some false =>
                    match nePred zl with
                    | Some zl1 => Some (NC 0, (zl1, al) :: Ltl)
                    | None => None
                    end
                | None => None
                end in
              match pL with
              | None => None
              | Some (p1, L') =>
                  match neIsZero zr with
                  | Some false =>
                      match nePred zr with
                      | Some zr1 => Some (RSAL (neAddC p1 2) L' ((zr1, ar) :: Rt))
                      | None => None
                      end
                  | Some true =>
                      match neIsZero ar with
                      | Some false =>
                          match nePred ar with
                          | Some ar1 => Some (RSEL (neAddC p1 3) ar1 L' Rt)
                          | None => None
                          end
                      | Some true =>
                          match Rt with
                          | (zr2, ar2) :: Rt2 =>
                              match neIsZero zr2 with
                              | Some true => Some (RSEL (neAddC p1 3) (neAddC ar2 1) L' Rt2)
                              | Some false =>
                                  match nePred zr2 with
                                  | Some zr2' => Some (RSEL (neAddC p1 3) (NC 0) L' ((zr2', ar2) :: Rt2))
                                  | None => None
                                  end
                              | None => None
                              end
                          | [] => None
                          end
                      | None => None
                      end
                  | None => None
                  end
              end
          | _, _ => None
          end
      | NC 1 =>
          match Ls, Rs with
          | (zl, al) :: Ltl, (zr, ar) :: Rt =>
              match neAdd zr zl with
              | Some zrzl => Some (RSAL (neAddC al 2) Ltl ((neAddC zrzl 1, ar) :: Rt))
              | None => None
              end
          | _, _ => None
          end
      | NC 2 =>
          match Ls, Rs with
          | (zl, al) :: Ltl, (zr, ar) :: Rt =>
              match zl with
              | NC 0 => Some (RSEL (neAddC al 1) (NC 0) Ltl ((neAddC zr 2, ar) :: Rt))
              | NC 1 => Some (RSAL (neAddC al 1) Ltl ((NC 0, NC 0) :: (neAddC zr 2, ar) :: Rt))
              | _ =>
                  match neSubC zl 2 with
                  | Some zl2 => Some (RSAL (NC 0) ((zl2, al) :: Ltl) ((NC 0, NC 0) :: (neAddC zr 2, ar) :: Rt))
                  | None => None
                  end
              end
          | _, _ => None
          end
      | _ =>
          match neSubC l1 3, Rs with
          | Some l3, (zr, ar) :: Rt =>
              Some (RSEL l3 (NC 0) Ls ((neAddC zr 2, ar) :: Rt))
          | _, _ => None
          end
      end
  end.

Fixpoint encRList (env : nat -> N) (tail : side) (xs : list (NExpr * NExpr)) : side :=
  match xs with
  | [] => tail
  | (z, a) :: rest => encBlk (evalNE env z) (evalNE env a) (encRList env tail rest)
  end.

Definition encRState (env : nat -> N) (ltail rtail : side) (rs : RState) : Q * tape :=
  match rs with
  | RSEL l1 rm1 Ls Rs => cfgEL (evalNE env l1) (evalNE env rm1) (encRList env ltail Ls) (encRList env rtail Rs)
  | RSAL l1 Ls Rs => cfgAL (evalNE env l1) (encRList env ltail Ls) (encRList env rtail Rs)
  end.

Lemma evalNE_addC env e d : evalNE env (neAddC e d) = evalNE env e + d.
Proof. destruct e; cbn; lia. Qed.

Lemma evalNE_pred env e e' : nePred e = Some e' -> evalNE env e = evalNE env e' + 1.
Proof.
  destruct e; cbn [nePred]; destruct (eq0_spec k); intro H; try discriminate;
    inversion H; subst; cbn; lia.
Qed.

Lemma evalNE_subC env e d e' : neSubC e d = Some e' -> evalNE env e = evalNE env e' + d.
Proof.
  destruct e; cbn [neSubC]; destruct (N.leb_spec d k); intro Heq; try discriminate;
    inversion Heq; subst; cbn; lia.
Qed.

Lemma evalNE_isZero_true env e : neIsZero e = Some true -> evalNE env e = 0.
Proof.
  destruct e; cbn [neIsZero].
  - destruct (eq0_spec k); intro H; [exact e | discriminate].
  - destruct (eq0 k); discriminate.
Qed.

Lemma evalNE_add env e1 e2 e3 : neAdd e1 e2 = Some e3 -> evalNE env e3 = evalNE env e1 + evalNE env e2.
Proof.
  destruct e1, e2; cbn; intro H; try discriminate; inversion H; subst; cbn; lia.
Qed.

Lemma eqNE_eq e1 e2 : eqNE e1 e2 = true -> e1 = e2.
Proof.
  destruct e1, e2; cbn; intro H; try discriminate.
  - apply N.eqb_eq in H. subst. reflexivity.
  - apply andb_true_iff in H. destruct H as [H1 H2].
    apply Nat.eqb_eq in H1. apply N.eqb_eq in H2. subst. reflexivity.
Qed.

Lemma eqPairList_eq l1 : forall l2, eqPairList l1 l2 = true -> l1 = l2.
Proof.
  induction l1 as [|[x1 y1] t1 IH]; intros [|[x2 y2] t2] H; cbn in H; try discriminate; try reflexivity.
  rewrite !andb_true_iff in H. destruct H as [[H1 H2] H3].
  rewrite (eqNE_eq _ _ H1), (eqNE_eq _ _ H2), (IH _ H3). reflexivity.
Qed.

Lemma eqRState_eq s1 s2 : eqRState s1 s2 = true -> s1 = s2.
Proof.
  destruct s1, s2; cbn; intro H; try discriminate; rewrite !andb_true_iff in H.
  - destruct H as [[[H1 H2] H3] H4].
    rewrite (eqNE_eq _ _ H1), (eqNE_eq _ _ H2), (eqPairList_eq _ _ H3), (eqPairList_eq _ _ H4). reflexivity.
  - destruct H as [[H1 H2] H3].
    rewrite (eqNE_eq _ _ H1), (eqPairList_eq _ _ H2), (eqPairList_eq _ _ H3). reflexivity.
Qed.

Lemma encRList_afterEL1 env rtail zr ar Rt R' :
  rstateAfterEL1 zr ar Rt = Some R' ->
  encRList env rtail R' = encBlk 0 2 (tl (encBlk (evalNE env zr) (evalNE env ar) (encRList env rtail Rt))).
Proof.
  unfold rstateAfterEL1. intro H.
  destruct (neIsZero zr) as [[]|] eqn:Hz; [| |discriminate].
  - inversion H; subst; clear H.
    rewrite (evalNE_isZero_true env _ Hz).
    cbn [encRList]. rewrite evalNE_addC, !encBlk_unfold. cbn [evalNE tl].
    rewrite !repWord_0. replace (evalNE env ar + 3) with (3 + evalNE env ar) by lia.
    rewrite repWord_add. reflexivity.
  - destruct (nePred zr) as [zr'|] eqn:Hp; [|discriminate].
    inversion H; subst; clear H.
    rewrite (evalNE_pred env _ _ Hp).
    cbn [encRList]. rewrite !encBlk_unfold. cbn [evalNE tl].
    rewrite !repWord_0. replace (evalNE env zr' + 1) with (1 + evalNE env zr') by lia.
    rewrite repWord_add. reflexivity.
Qed.

Ltac dopt e x Hname H :=
  destruct e as [x|] eqn:Hname; try rewrite Hname in H; [|discriminate].
Ltac dboolopt e Hname H :=
  destruct e as [[]|] eqn:Hname; try rewrite Hname in H; [| |discriminate].

Lemma stepRState_el_ge2 env ltail rtail l2 rm1 Ls zr ar Rt rs' :
  (match rm1 with
   | NC 0 =>
       match neIsZero zr with
       | Some true => Some (RSEL (neAddC l2 1) (neAddC ar 3) Ls Rt)
       | Some false => match nePred zr with Some zr' => Some (RSEL (neAddC l2 1) (NC 2) Ls ((zr', ar) :: Rt)) | None => None end
       | None => None
       end
   | NC 1 => match rstateAfterEL1 zr ar Rt with Some R' => Some (RSAL (neAddC l2 1) Ls R') | None => None end
   | _ => match neSubC rm1 2, rstateAfterEL1 zr ar Rt with Some r3, Some R' => Some (RSAL (NC 0) ((r3, l2) :: Ls) R') | _, _ => None end
   end) = Some rs' ->
  cfgEL (evalNE env l2 + 2) (evalNE env rm1) (encRList env ltail Ls)
        (encBlk (evalNE env zr) (evalNE env ar) (encRList env rtail Rt))
    -[ tm_mir ]->+ encRState env ltail rtail rs'.
Proof.
  assert (Hge2 : forall rm1' r3 R',
    neSubC rm1' 2 = Some r3 -> rstateAfterEL1 zr ar Rt = Some R' ->
    cfgEL (evalNE env l2 + 2) (evalNE env rm1') (encRList env ltail Ls)
          (encBlk (evalNE env zr) (evalNE env ar) (encRList env rtail Rt))
      -[ tm_mir ]->+ encRState env ltail rtail (RSAL (NC 0) ((r3, l2) :: Ls) R')).
  { intros rm1' r3 R' Hr3 HR'.
    cbn [encRState encRList]. rewrite (encRList_afterEL1 env rtail _ _ _ _ HR'), (evalNE_subC env _ _ _ Hr3).
    eapply ps_trans; [apply cfgEL_sweep_gt1; [lia|lia|rewrite encBlk_unfold; reflexivity]|].
    cbn [evalNE]. unfold encBlk at 1.
    replace (evalNE env r3 + 2 - 1) with (evalNE env r3 + 1) by lia.
    replace (evalNE env l2 + 2 - 1) with (evalNE env l2 + 1) by lia. apply evstep_refl. }
  destruct rm1 as [[|[p|p|]]|ir kr]; intro H.
  - dboolopt (neIsZero zr) Hz H.
    + inversion H; subst; clear H.
      cbn [encRState encRList]. unfold cfgEL.
      rewrite (evalNE_isZero_true env _ Hz), !evalNE_addC, encBlk_unfold. cbn [evalNE]. norm_rep. mir_steps.
    + dopt (nePred zr) zr' Hp H.
      inversion H; subst; clear H.
      cbn [encRState encRList]. unfold cfgEL.
      rewrite (evalNE_pred env _ _ Hp), !evalNE_addC, !encBlk_unfold. cbn [evalNE]. norm_rep. mir_steps.
  - dopt (neSubC (NC (N.pos p~1)) 2) r3 Hr3 H.
    dopt (rstateAfterEL1 zr ar Rt) R' HR' H.
    inversion H; subst. apply (Hge2 _ _ _ Hr3 eq_refl).
  - dopt (neSubC (NC (N.pos p~0)) 2) r3 Hr3 H.
    dopt (rstateAfterEL1 zr ar Rt) R' HR' H.
    inversion H; subst. apply (Hge2 _ _ _ Hr3 eq_refl).
  - dopt (rstateAfterEL1 zr ar Rt) R' HR' H.
    inversion H; subst; clear H.
    cbn [encRState encRList]. unfold cfgEL, cfgAL.
    rewrite (encRList_afterEL1 env rtail _ _ _ _ HR'), evalNE_addC, !encBlk_unfold.
    cbn [evalNE tl]. norm_rep. mir_steps.
  - dopt (neSubC (NV ir kr) 2) r3 Hr3 H.
    dopt (rstateAfterEL1 zr ar Rt) R' HR' H.
    inversion H; subst. apply (Hge2 _ _ _ Hr3 eq_refl).
Qed.

Lemma stepRState_el_1_ge2 env ltail rtail rm1 z a Ltl zr ar Rt r3 zr3 R' :
  neSubC rm1 2 = Some r3 -> neAdd z r3 = Some zr3 -> rstateAfterEL1 zr ar Rt = Some R' ->
  cfgEL 1 (evalNE env rm1) (encBlk (evalNE env z) (evalNE env a) (encRList env ltail Ltl))
        (encBlk (evalNE env zr) (evalNE env ar) (encRList env rtail Rt))
    -[ tm_mir ]->+ encRState env ltail rtail (RSAL (NC 0) ((neAddC zr3 1, a) :: Ltl) R').
Proof.
  intros Hr3 Hzr3 HR'.
  cbn [encRState encRList]. rewrite (encRList_afterEL1 env rtail _ _ _ _ HR'), (evalNE_subC env _ _ _ Hr3).
  eapply ps_trans; [apply cfgEL_sweep_gt1; [lia|lia|rewrite encBlk_unfold; reflexivity]|].
  cbn [evalNE]. rewrite repWord_0, evalNE_addC, (evalNE_add env _ _ _ Hzr3).
  unfold encBlk at 1 2. rewrite <- repWord_add.
  replace (evalNE env r3 + 2 - 1 + (evalNE env z + 1)) with (evalNE env z + evalNE env r3 + 1 + 1) by lia.
  apply evstep_refl.
Qed.

Lemma stepRState_sound env ltail rtail rs rs' :
  stepRState rs = Some rs' ->
  encRState env ltail rtail rs -[ tm_mir ]->+ encRState env ltail rtail rs'.
Proof.
  intro H.
  destruct rs as [l1 rm1 Ls Rs | l1 Ls Rs]; cbn [stepRState] in H.
  - (* RSEL *)
    destruct l1 as [[|[p1|p1|]]|i1 k1].
    + (* l1 = NC 0 *)
      destruct Ls as [|[z a] Ltl]; [discriminate|].
      assert (Hzge4 : forall z' z4, neSubC z' 4 = Some z4 ->
        encRState env ltail rtail (RSEL (NC 0) rm1 ((z', a) :: Ltl) Rs)
          -[ tm_mir ]->+ encRState env ltail rtail (RSAL (NC 0) ((z4, a) :: Ltl) ((NC 0, neAddC rm1 3) :: Rs))).
      { intros z' z4 Hs. cbn [encRState encRList]. unfold cfgEL, cfgAL.
        rewrite (evalNE_subC env _ _ _ Hs), !evalNE_addC, !encBlk_unfold. cbn [evalNE]. norm_rep. mir_steps. }
      destruct z as [[|[[p|p|]|[p|p|]|]]|iz kz].
      * discriminate.
      * dopt (neSubC (NC (N.pos p~1~1)) 4) z4 Hs H. inversion H; subst. apply (Hzge4 _ _ Hs).
      * dopt (neSubC (NC (N.pos p~0~1)) 4) z4 Hs H. inversion H; subst. apply (Hzge4 _ _ Hs).
      * inversion H; subst. cbn [encRState encRList]. unfold cfgEL, cfgAL.
        rewrite !evalNE_addC, !encBlk_unfold. cbn [evalNE]. norm_rep. mir_steps.
      * dopt (neSubC (NC (N.pos p~1~0)) 4) z4 Hs H. inversion H; subst. apply (Hzge4 _ _ Hs).
      * dopt (neSubC (NC (N.pos p~0~0)) 4) z4 Hs H. inversion H; subst. apply (Hzge4 _ _ Hs).
      * inversion H; subst. cbn [encRState encRList]. unfold cfgEL.
        rewrite !evalNE_addC, !encBlk_unfold. cbn [evalNE]. norm_rep. mir_steps.
      * inversion H; subst. cbn [encRState encRList]. unfold cfgEL.
        rewrite !evalNE_addC, !encBlk_unfold. cbn [evalNE]. norm_rep. mir_run2.
      * dopt (neSubC (NV iz kz) 4) z4 Hs H. inversion H; subst. apply (Hzge4 _ _ Hs).
    + dopt (neSubC (NC (N.pos p1~1)) 2) l2 Hl2 H.
      destruct Rs as [|[zr ar] Rt]; [discriminate|].
      cbn [encRState encRList]. rewrite (evalNE_subC env _ _ _ Hl2). apply stepRState_el_ge2, H.
    + dopt (neSubC (NC (N.pos p1~0)) 2) l2 Hl2 H.
      destruct Rs as [|[zr ar] Rt]; [discriminate|].
      cbn [encRState encRList]. rewrite (evalNE_subC env _ _ _ Hl2). apply stepRState_el_ge2, H.
    + (* l1 = NC 1 *)
      destruct Rs as [|[zr ar] Rt]; [discriminate|].
      dopt (rstateAfterEL1 zr ar Rt) R' HR' H.
      destruct rm1 as [[|[p|p|]]|ir kr].
      * destruct Ls as [|[z a] Ltl]; [discriminate|].
        dboolopt (neIsZero z) Hz H.
        -- inversion H; subst. cbn [encRState encRList]. unfold cfgEL, cfgAL.
           rewrite (encRList_afterEL1 env rtail _ _ _ _ HR'), (evalNE_isZero_true env _ Hz), evalNE_addC, !encBlk_unfold.
           cbn [evalNE tl]. norm_rep. mir_steps.
        -- dopt (nePred z) z1 Hp H.
           inversion H; subst. cbn [encRState encRList]. unfold cfgEL, cfgAL.
           rewrite (encRList_afterEL1 env rtail _ _ _ _ HR'), (evalNE_pred env _ _ Hp), !encBlk_unfold.
           cbn [evalNE tl]. norm_rep. mir_steps.
      * dopt (neSubC (NC (N.pos p~1)) 2) r3 Hr3 H.
        destruct Ls as [|[z a] Ltl]; [discriminate|].
        dopt (neAdd z r3) zr3 Hzr3 H.
        inversion H; subst. apply (stepRState_el_1_ge2 env ltail rtail _ z a Ltl zr ar Rt r3 zr3 R' Hr3 Hzr3 HR').
      * dopt (neSubC (NC (N.pos p~0)) 2) r3 Hr3 H.
        destruct Ls as [|[z a] Ltl]; [discriminate|].
        dopt (neAdd z r3) zr3 Hzr3 H.
        inversion H; subst. apply (stepRState_el_1_ge2 env ltail rtail _ z a Ltl zr ar Rt r3 zr3 R' Hr3 Hzr3 HR').
      * inversion H; subst. cbn [encRState encRList]. unfold cfgEL, cfgAL.
        rewrite (encRList_afterEL1 env rtail _ _ _ _ HR'), !encBlk_unfold.
        cbn [evalNE tl]. norm_rep. mir_steps.
      * dopt (neSubC (NV ir kr) 2) r3 Hr3 H.
        destruct Ls as [|[z a] Ltl]; [discriminate|].
        dopt (neAdd z r3) zr3 Hzr3 H.
        inversion H; subst. apply (stepRState_el_1_ge2 env ltail rtail _ z a Ltl zr ar Rt r3 zr3 R' Hr3 Hzr3 HR').
    + dopt (neSubC (NV i1 k1) 2) l2 Hl2 H.
      destruct Rs as [|[zr ar] Rt]; [discriminate|].
      cbn [encRState encRList]. rewrite (evalNE_subC env _ _ _ Hl2). apply stepRState_el_ge2, H.
  - (* RSAL *)
    assert (Hal_ge3 : forall l1' l3 zr ar Rt,
      neSubC l1' 3 = Some l3 -> Rs = (zr, ar) :: Rt ->
      encRState env ltail rtail (RSAL l1' Ls Rs)
        -[ tm_mir ]->+ encRState env ltail rtail (RSEL l3 (NC 0) Ls ((neAddC zr 2, ar) :: Rt))).
    { intros l1' l3 zr ar Rt Hl3 ->.
      cbn [encRState encRList]. unfold cfgAL, cfgEL.
      rewrite (evalNE_subC env _ _ _ Hl3), evalNE_addC, !encBlk_unfold. cbn [evalNE]. norm_rep. mir_run2. }
    destruct l1 as [[|[p1|p1|]]|i1 k1].
    + (* l1 = NC 0 *)
      destruct Ls as [|[zl al] Ltl]; [discriminate|].
      destruct Rs as [|[zr ar] Rt]; [discriminate|].
      assert (Hmain : forall p1 L',
        encBlk (evalNE env zl) (evalNE env al) (encRList env ltail Ltl) =
          S0 >> repWord [S1] (evalNE env p1) (encRList env ltail L') ->
        (match neIsZero zr with
         | Some false =>
             match nePred zr with
             | Some zr1 => Some (RSAL (neAddC p1 2) L' ((zr1, ar) :: Rt))
             | None => None
             end
         | Some true =>
             match neIsZero ar with
             | Some false =>
                 match nePred ar with
                 | Some ar1 => Some (RSEL (neAddC p1 3) ar1 L' Rt)
                 | None => None
                 end
             | Some true =>
                 match Rt with
                 | (zr2, ar2) :: Rt2 =>
                     match neIsZero zr2 with
                     | Some true => Some (RSEL (neAddC p1 3) (neAddC ar2 1) L' Rt2)
                     | Some false =>
                         match nePred zr2 with
                         | Some zr2' => Some (RSEL (neAddC p1 3) (NC 0) L' ((zr2', ar2) :: Rt2))
                         | None => None
                         end
                     | None => None
                     end
                 | [] => None
                 end
             | None => None
             end
         | None => None
         end) = Some rs' ->
        cfgAL 0 (encBlk (evalNE env zl) (evalNE env al) (encRList env ltail Ltl))
                (encBlk (evalNE env zr) (evalNE env ar) (encRList env rtail Rt))
          -[ tm_mir ]->+ encRState env ltail rtail rs').
      { intros p1 L' HeL Hr.
        dboolopt (neIsZero zr) Hzr Hr.
        - dboolopt (neIsZero ar) Har Hr.
          + destruct Rt as [|[zr2 ar2] Rt2]; [discriminate|].
            dboolopt (neIsZero zr2) Hzr2 Hr.
            * inversion Hr; subst. cbn [encRState encRList]. unfold cfgAL, cfgEL.
              rewrite HeL, (evalNE_isZero_true env _ Hzr), (evalNE_isZero_true env _ Har),
                      (evalNE_isZero_true env _ Hzr2), !evalNE_addC, !encBlk_unfold. norm_rep. mir_steps.
            * dopt (nePred zr2) zr2' Hp2 Hr.
              inversion Hr; subst. cbn [encRState encRList]. unfold cfgAL, cfgEL.
              rewrite HeL, (evalNE_isZero_true env _ Hzr), (evalNE_isZero_true env _ Har),
                      (evalNE_pred env _ _ Hp2), !evalNE_addC, !encBlk_unfold. cbn [evalNE]. norm_rep. mir_steps.
          + dopt (nePred ar) ar1 Hpa Hr.
            inversion Hr; subst. cbn [encRState encRList]. unfold cfgAL, cfgEL.
            rewrite HeL, (evalNE_isZero_true env _ Hzr), (evalNE_pred env _ _ Hpa), !evalNE_addC, !encBlk_unfold.
            norm_rep. mir_steps.
        - dopt (nePred zr) zr1 Hpz Hr.
          inversion Hr; subst. cbn [encRState encRList]. unfold cfgAL.
          rewrite HeL, (evalNE_pred env _ _ Hpz), !evalNE_addC, !encBlk_unfold. norm_rep. mir_run2. }
      cbn [encRState encRList].
      dboolopt (neIsZero zl) Hzl H.
      * eapply Hmain; [| exact H].
        rewrite (evalNE_isZero_true env _ Hzl), evalNE_addC, encBlk_unfold, repWord_0, repWord_add1. reflexivity.
      * dopt (nePred zl) zl1 Hpz H.
        eapply Hmain; [| exact H].
        rewrite (evalNE_pred env _ _ Hpz). cbn [evalNE encRList].
        rewrite !encBlk_unfold, repWord_0, repWord_add1. reflexivity.
    + dopt (neSubC (NC (N.pos p1~1)) 3) l3 Hl3 H.
      destruct Rs as [|[zr ar] Rt]; [discriminate|].
      inversion H; subst. apply (Hal_ge3 _ l3 zr ar Rt Hl3 eq_refl).
    + destruct p1 as [p2|p2|].
      * dopt (neSubC (NC (N.pos p2~1~0)) 3) l3 Hl3 H.
        destruct Rs as [|[zr ar] Rt]; [discriminate|].
        inversion H; subst. apply (Hal_ge3 _ l3 zr ar Rt Hl3 eq_refl).
      * dopt (neSubC (NC (N.pos p2~0~0)) 3) l3 Hl3 H.
        destruct Rs as [|[zr ar] Rt]; [discriminate|].
        inversion H; subst. apply (Hal_ge3 _ l3 zr ar Rt Hl3 eq_refl).
      * (* l1 = NC 2 *)
        destruct Ls as [|[zl al] Ltl]; [discriminate|].
        destruct Rs as [|[zr ar] Rt]; [discriminate|].
        assert (Hzl_ge2 : forall zl' zl2, neSubC zl' 2 = Some zl2 ->
          encRState env ltail rtail (RSAL (NC 2) ((zl', al) :: Ltl) ((zr, ar) :: Rt))
            -[ tm_mir ]->+ encRState env ltail rtail (RSAL (NC 0) ((zl2, al) :: Ltl) ((NC 0, NC 0) :: (neAddC zr 2, ar) :: Rt))).
        { intros zl' zl2 Hz2. cbn [encRState encRList]. unfold cfgAL.
          rewrite (evalNE_subC env _ _ _ Hz2), !evalNE_addC, !encBlk_unfold. cbn [evalNE]. norm_rep. mir_steps. }
        destruct zl as [[|[p|p|]]|iz kz].
        -- inversion H; subst. cbn [encRState encRList]. unfold cfgAL, cfgEL.
           rewrite !evalNE_addC, !encBlk_unfold. cbn [evalNE]. norm_rep. mir_steps.
        -- dopt (neSubC (NC (N.pos p~1)) 2) zl2 Hz2 H.
           inversion H; subst. apply (Hzl_ge2 _ _ Hz2).
        -- dopt (neSubC (NC (N.pos p~0)) 2) zl2 Hz2 H.
           inversion H; subst. apply (Hzl_ge2 _ _ Hz2).
        -- inversion H; subst. cbn [encRState encRList]. unfold cfgAL.
           rewrite !evalNE_addC, !encBlk_unfold. cbn [evalNE]. norm_rep. mir_steps.
        -- dopt (neSubC (NV iz kz) 2) zl2 Hz2 H.
           inversion H; subst. apply (Hzl_ge2 _ _ Hz2).
    + (* l1 = NC 1 *)
      destruct Ls as [|[zl al] Ltl]; [discriminate|].
      destruct Rs as [|[zr ar] Rt]; [discriminate|].
      dopt (neAdd zr zl) zrzl Ha H.
      inversion H; subst. cbn [encRState encRList].
      rewrite !evalNE_addC, (evalNE_add env _ _ _ Ha).
      eapply ps_trans; [apply cfgAL_1_sweep|].
      unfold encBlk. rewrite <- repWord_add.
      replace (evalNE env zl + 1 + (evalNE env zr + 1)) with (evalNE env zr + evalNE env zl + 1 + 1) by lia.
      apply evstep_refl.
    + dopt (neSubC (NV i1 k1) 3) l3 Hl3 H.
      destruct Rs as [|[zr ar] Rt]; [discriminate|].
      inversion H; subst. apply (Hal_ge3 _ l3 zr ar Rt Hl3 eq_refl).
Qed.

Fixpoint iterRState (n : nat) (rs : RState) : option RState :=
  match n with
  | O => Some rs
  | S n' =>
      match stepRState rs with
      | None => None
      | Some rs1 => iterRState n' rs1
      end
  end.

Definition checkRState (n : nat) (rs rs' : RState) : bool :=
  match iterRState (S n) rs with
  | Some r => eqRState r rs'
  | None => false
  end.

Lemma iterRState_sound n : forall env ltail rtail rs rs',
  iterRState (S n) rs = Some rs' ->
  encRState env ltail rtail rs -[ tm_mir ]->+ encRState env ltail rtail rs'.
Proof.
  induction n as [|n IH]; intros env ltail rtail rs rs' H; cbn [iterRState] in H.
  - destruct (stepRState rs) as [rs1|] eqn:Hs; [|discriminate].
    inversion H; subst. apply stepRState_sound, Hs.
  - destruct (stepRState rs) as [rs1|] eqn:Hs; [|discriminate].
    eapply ptrans; [apply stepRState_sound, Hs | apply IH, H].
Qed.

Lemma checkRState_sound n env ltail rtail rs rs' :
  checkRState n rs rs' = true ->
  encRState env ltail rtail rs -[ tm_mir ]->+ encRState env ltail rtail rs'.
Proof.
  unfold checkRState. destruct (iterRState (S n) rs) as [r|] eqn:Hi; [|discriminate].
  intro Heq. apply eqRState_eq in Heq. subst. apply (iterRState_sound n), Hi.
Qed.

(* Convenient environment builders for 0, 1, 2, 3 free N variables *)
Definition env0 : nat -> N := fun _ => 0.
Definition env1 (x0 : N) : nat -> N := fun i => match i with O => x0 | _ => 0 end.
Definition env2 (x0 x1 : N) : nat -> N := fun i => match i with O => x0 | S O => x1 | _ => 0 end.
Definition env3 (x0 x1 x2 : N) : nat -> N := fun i => match i with O => x0 | S O => x1 | S (S O) => x2 | _ => 0 end.

Ltac solve_rstate n env_e lb_e rb_e rs_e rs'_e :=
  refine (checkRState_sound n env_e lb_e rb_e rs_e rs'_e _);
  vm_cast_no_check (eq_refl true).

(* ========================================================================== *)
(* Section 2: Local Multi-Step Rules & Loops (via RState + vm_compute)        *)
(* ========================================================================== *)

Lemma rule_M1_one (zr ar : N) (lb rb : side) :
  cfgAL 4 (encBlk 1 1 lb) (encBlk zr ar rb) -[ tm_mir ]->+
  cfgAL 4 lb (encBlk 0 2 (encBlk zr ar rb)).
Proof.
  replace zr with (zr + 0) at 1 2 by lia. replace ar with (ar + 0) at 1 2 by lia.
  solve_rstate 3%nat (env2 zr ar) lb rb
    (RSAL (NC 4) [(NC 1, NC 1)] [(NV 0 0, NV 1 0)])
    (RSAL (NC 4) [] [(NC 0, NC 2); (NV 0 0, NV 1 0)]).
Qed.

Lemma rule_M1_loop k : forall (zr ar : N) (lb rb : side),
  cfgAL 4 (repBlk 1 1 k lb) (encBlk zr ar rb) -[ tm_mir ]->*
  cfgAL 4 lb (repBlk 0 2 k (encBlk zr ar rb)).
Proof.
  induction k using N.peano_ind; intros zr ar lb rb.
  - apply evstep_refl.
  - rewrite !repBlk_succ.
    eapply ss_trans; [apply p_to_s, rule_M1_one|].
    eapply ss_trans; [apply IHk|].
    rewrite repBlk_comm1. apply evstep_refl.
Qed.

Lemma rule_M7_one (zr ar : N) (lb rb : side) :
  cfgAL 4 (encBlk 1 4 lb) (encBlk zr ar rb) -[ tm_mir ]->+
  cfgAL 4 lb (encBlk 0 5 (encBlk zr ar rb)).
Proof.
  replace zr with (zr + 0) at 1 2 by lia. replace ar with (ar + 0) at 1 2 by lia.
  solve_rstate 8%nat (env2 zr ar) lb rb
    (RSAL (NC 4) [(NC 1, NC 4)] [(NV 0 0, NV 1 0)])
    (RSAL (NC 4) [] [(NC 0, NC 5); (NV 0 0, NV 1 0)]).
Qed.

Lemma rule_M7_loop k : forall (zr ar : N) (lb rb : side),
  cfgAL 4 (repBlk 1 4 k lb) (encBlk zr ar rb) -[ tm_mir ]->*
  cfgAL 4 lb (repBlk 0 5 k (encBlk zr ar rb)).
Proof.
  induction k using N.peano_ind; intros zr ar lb rb.
  - apply evstep_refl.
  - rewrite !repBlk_succ.
    eapply ss_trans; [apply p_to_s, rule_M7_one|].
    eapply ss_trans; [apply IHk|].
    rewrite repBlk_comm1. apply evstep_refl.
Qed.

Lemma rule_M6_one (zr ar : N) (lb rb : side) :
  cfgAL 2 (encBlk 1 1 lb) (encBlk zr ar rb) -[ tm_mir ]->+
  cfgAL 2 lb (encBlk 0 0 (encBlk (zr + 2) ar rb)).
Proof.
  replace zr with (zr + 0) at 1 by lia. replace ar with (ar + 0) at 1 2 by lia.
  solve_rstate 0%nat (env2 zr ar) lb rb
    (RSAL (NC 2) [(NC 1, NC 1)] [(NV 0 0, NV 1 0)])
    (RSAL (NC 2) [] [(NC 0, NC 0); (NV 0 2, NV 1 0)]).
Qed.

Lemma rule_M6_tail k : forall (lb r0 : side),
  cfgAL 2 (repBlk 1 1 k lb) (encBlk 0 0 r0) -[ tm_mir ]->*
  cfgAL 2 lb (encBlk 0 0 (repBlk 2 0 k r0)).
Proof.
  induction k using N.peano_ind; intros lb r0.
  - apply evstep_refl.
  - rewrite !repBlk_succ.
    eapply ss_trans; [apply p_to_s, rule_M6_one|].
    eapply ss_trans; [apply IHk|].
    rewrite repBlk_comm1. apply evstep_refl.
Qed.

Definition m4HeadL (lb : side) : side :=
  encBlk 0 1 (encBlk 1 1 (encBlk 1 4 (encBlk 1 1 (encBlk 1 1 (encBlk 1 4 (encBlk 1 1 lb)))))).

Definition m4HeadR (rb : side) : side :=
  encBlk 0 2 (encBlk 0 2 (encBlk 0 2 (encBlk 0 0 (encBlk 2 5 (encBlk 0 0 rb))))).

Lemma rule_M4_one (al : N) (lb rb : side) :
  cfgAL 0 (m4HeadL (encBlk 4 al lb)) (m4HeadR (wRWord *> rb)) -[ tm_mir ]->+
  cfgAL 0 (m4HeadL (encBlk 4 1 (encBlk 1 1 (encBlk 1 1 (encBlk 4 1 (encBlk 1 1 (encBlk 1 (al + 3) lb)))))))
          (m4HeadR rb).
Proof.
  unfold m4HeadL, m4HeadR. rewrite wRWord_eq.
  replace al with (al + 0) at 1 by lia.
  solve_rstate 122%nat (env1 al) lb rb
    (RSAL (NC 0) [(NC 0, NC 1); (NC 1, NC 1); (NC 1, NC 4); (NC 1, NC 1); (NC 1, NC 1); (NC 1, NC 4); (NC 1, NC 1); (NC 4, NV 0 0)]
      [(NC 0, NC 2); (NC 0, NC 2); (NC 0, NC 2); (NC 0, NC 0); (NC 2, NC 5); (NC 0, NC 0); (NC 2, NC 3); (NC 2, NC 0); (NC 2, NC 0); (NC 2, NC 5); (NC 0, NC 0)])
    (RSAL (NC 0) [(NC 0, NC 1); (NC 1, NC 1); (NC 1, NC 4); (NC 1, NC 1); (NC 1, NC 1); (NC 1, NC 4); (NC 1, NC 1); (NC 4, NC 1); (NC 1, NC 1); (NC 1, NC 1); (NC 4, NC 1); (NC 1, NC 1); (NC 1, NV 0 3)]
      [(NC 0, NC 2); (NC 0, NC 2); (NC 0, NC 2); (NC 0, NC 0); (NC 2, NC 5); (NC 0, NC 0)]).
Qed.

Lemma rule_M4_tail k : forall (l0 rb : side),
  cfgAL 0 (m4HeadL (encBlk 4 1 l0)) (m4HeadR (repWord wRWord k rb)) -[ tm_mir ]->*
  cfgAL 0 (m4HeadL (encBlk 4 1 (repWord wLWord k l0))) (m4HeadR rb).
Proof.
  induction k using N.peano_ind; intros l0 rb.
  - apply evstep_refl.
  - rewrite !repWord_succ.
    eapply ss_trans; [apply p_to_s, rule_M4_one|].
    rewrite <- wLWord_eq.
    eapply ss_trans; [apply IHk|].
    rewrite repWord_comm1. apply evstep_refl.
Qed.

Definition m5TailR (rb : side) : side :=
  encBlk 2 0 (encBlk 2 0 (encBlk 2 5 (encBlk 0 0 rb))).

Lemma rule_M5_one (lb rb : side) :
  cfgAL 5 (wLWord *> lb) (encBlk 0 0 rb) -[ tm_mir ]->+
  cfgAL 5 lb (encBlk 0 0 (m5TailR (encBlk 2 3 rb))).
Proof.
  unfold m5TailR. rewrite wLWord_eq.
  solve_rstate 22%nat env0 lb rb
    (RSAL (NC 5) [(NC 1, NC 1); (NC 1, NC 1); (NC 4, NC 1); (NC 1, NC 1); (NC 1, NC 4)] [(NC 0, NC 0)])
    (RSAL (NC 5) [] [(NC 0, NC 0); (NC 2, NC 0); (NC 2, NC 0); (NC 2, NC 5); (NC 0, NC 0); (NC 2, NC 3)]).
Qed.

Lemma rule_M5_tail k : forall (lb r0 : side),
  cfgAL 5 (repWord wLWord k lb) (encBlk 0 0 (m5TailR r0)) -[ tm_mir ]->*
  cfgAL 5 lb (encBlk 0 0 (m5TailR (repWord wRWord k r0))).
Proof.
  induction k using N.peano_ind; intros lb r0.
  - apply evstep_refl.
  - rewrite !repWord_succ.
    eapply ss_trans; [apply p_to_s, rule_M5_one|].
    change (encBlk 2 3 (m5TailR r0)) with (wRWord *> r0).
    eapply ss_trans; [apply IHk|].
    rewrite repWord_comm1. apply evstep_refl.
Qed.

Lemma odom_entry (lb rb : side) :
  cfgAL 0 (encBlk 0 1 lb) (encBlk 0 2 (encBlk 1 0 (encBlk 2 0 rb))) -[ tm_mir ]->+
  cfgAL 4 lb (encBlk 0 2 (encBlk 0 0 (encBlk 2 0 rb))).
Proof.
  solve_rstate 1%nat env0 lb rb
    (RSAL (NC 0) [(NC 0, NC 1)] [(NC 0, NC 2); (NC 1, NC 0); (NC 2, NC 0)])
    (RSAL (NC 4) [] [(NC 0, NC 2); (NC 0, NC 0); (NC 2, NC 0)]).
Qed.

Lemma odom_exit (lb rb : side) :
  cfgEL 3 4 lb (encBlk 0 0 (encBlk 2 0 rb)) -[ tm_mir ]->+
  cfgAL 0 (encBlk 0 1 (encBlk 1 1 lb)) (encBlk 0 2 (encBlk 1 0 rb)).
Proof.
  solve_rstate 2%nat env0 lb rb
    (RSEL (NC 3) (NC 4) [] [(NC 0, NC 0); (NC 2, NC 0)])
    (RSAL (NC 0) [(NC 0, NC 1); (NC 1, NC 1)] [(NC 0, NC 2); (NC 1, NC 0)]).
Qed.

Lemma odom_left_11 (ar' : N) (lb rb : side) :
  cfgAL 4 (encBlk 1 1 lb) (encBlk 0 (ar' + 2) rb) -[ tm_mir ]->+
  cfgAL 4 lb (encBlk 0 2 (encBlk 0 (ar' + 2) rb)).
Proof.
  solve_rstate 3%nat (env1 ar') lb rb
    (RSAL (NC 4) [(NC 1, NC 1)] [(NC 0, NV 0 2)])
    (RSAL (NC 4) [] [(NC 0, NC 2); (NC 0, NV 0 2)]).
Qed.

Lemma odom_left_14 (ar' : N) (lb rb : side) :
  cfgAL 4 (encBlk 1 4 lb) (encBlk 0 (ar' + 2) rb) -[ tm_mir ]->+
  cfgAL 4 lb (encBlk 0 5 (encBlk 0 (ar' + 2) rb)).
Proof.
  solve_rstate 8%nat (env1 ar') lb rb
    (RSAL (NC 4) [(NC 1, NC 4)] [(NC 0, NV 0 2)])
    (RSAL (NC 4) [] [(NC 0, NC 5); (NC 0, NV 0 2)]).
Qed.

Lemma odom_left_17 (ar' : N) (lb rb : side) :
  cfgAL 4 (encBlk 1 7 lb) (encBlk 0 (ar' + 2) rb) -[ tm_mir ]->+
  cfgAL 4 lb (encBlk 0 8 (encBlk 0 (ar' + 2) rb)).
Proof.
  solve_rstate 13%nat (env1 ar') lb rb
    (RSAL (NC 4) [(NC 1, NC 7)] [(NC 0, NV 0 2)])
    (RSAL (NC 4) [] [(NC 0, NC 8); (NC 0, NV 0 2)]).
Qed.

Lemma odom_abs_0 (ar' : N) (lb rb : side) :
  cfgAL 4 (encBlk 4 1 lb) (encBlk 0 (ar' + 2) rb) -[ tm_mir ]->+
  cfgEL 3 (ar' + 4) (encBlk 1 4 lb) rb.
Proof.
  solve_rstate 10%nat (env1 ar') lb rb
    (RSAL (NC 4) [(NC 4, NC 1)] [(NC 0, NV 0 2)])
    (RSEL (NC 3) (NV 0 4) [(NC 1, NC 4)] []).
Qed.

Lemma odom_abs_1 (ar' : N) (lb rb : side) :
  cfgAL 4 (encBlk 4 4 lb) (encBlk 0 (ar' + 2) rb) -[ tm_mir ]->+
  cfgEL 3 (ar' + 4) (encBlk 1 7 lb) rb.
Proof.
  solve_rstate 10%nat (env1 ar') lb rb
    (RSAL (NC 4) [(NC 4, NC 4)] [(NC 0, NV 0 2)])
    (RSEL (NC 3) (NV 0 4) [(NC 1, NC 7)] []).
Qed.

Lemma odom_abs_2 (ar' : N) (lb rb : side) :
  cfgAL 4 (encBlk 7 1 lb) (encBlk 0 (ar' + 2) rb) -[ tm_mir ]->+
  cfgEL 3 (ar' + 4) (encBlk 1 2 (encBlk 2 1 lb)) rb.
Proof.
  solve_rstate 10%nat (env1 ar') lb rb
    (RSAL (NC 4) [(NC 7, NC 1)] [(NC 0, NV 0 2)])
    (RSEL (NC 3) (NV 0 4) [(NC 1, NC 2); (NC 2, NC 1)] []).
Qed.

Lemma odom_abs_3 (ar' : N) (lb rb : side) :
  cfgAL 4 (encBlk 1 2 (encBlk 2 1 lb)) (encBlk 0 (ar' + 2) rb) -[ tm_mir ]->+
  cfgEL 3 (ar' + 4) (encBlk 4 4 lb) rb.
Proof.
  solve_rstate 15%nat (env1 ar') lb rb
    (RSAL (NC 4) [(NC 1, NC 2); (NC 2, NC 1)] [(NC 0, NV 0 2)])
    (RSEL (NC 3) (NV 0 4) [(NC 4, NC 4)] []).
Qed.

Lemma odom_ret_0 (ar' : N) (lb rb : side) :
  cfgEL 3 4 lb (encBlk 0 (ar' + 2) rb) -[ tm_mir ]->+
  cfgEL 3 (ar' + 4) (encBlk 1 1 lb) rb.
Proof.
  solve_rstate 1%nat (env1 ar') lb rb
    (RSEL (NC 3) (NC 4) [] [(NC 0, NV 0 2)])
    (RSEL (NC 3) (NV 0 4) [(NC 1, NC 1)] []).
Qed.

Lemma odom_ret_1 (ar' : N) (lb rb : side) :
  cfgEL 3 7 lb (encBlk 0 (ar' + 2) rb) -[ tm_mir ]->+
  cfgEL 3 (ar' + 4) (encBlk 4 1 lb) rb.
Proof.
  solve_rstate 1%nat (env1 ar') lb rb
    (RSEL (NC 3) (NC 7) [] [(NC 0, NV 0 2)])
    (RSEL (NC 3) (NV 0 4) [(NC 4, NC 1)] []).
Qed.

Lemma odom_ret_2 (ar' : N) (lb rb : side) :
  cfgEL 3 10 lb (encBlk 0 (ar' + 2) rb) -[ tm_mir ]->+
  cfgEL 3 (ar' + 4) (encBlk 7 1 lb) rb.
Proof.
  solve_rstate 1%nat (env1 ar') lb rb
    (RSEL (NC 3) (NC 10) [] [(NC 0, NV 0 2)])
    (RSEL (NC 3) (NV 0 4) [(NC 7, NC 1)] []).
Qed.

Lemma el37_05_loop km : forall (l0 rb : side),
  cfgEL 3 7 l0 (repBlk 0 5 km rb) -[ tm_mir ]->*
  cfgEL 3 7 (repBlk 4 1 km l0) rb.
Proof.
  induction km using N.peano_ind; intros l0 rb.
  - apply evstep_refl.
  - rewrite !repBlk_succ.
    eapply ss_trans; [apply p_to_s, (odom_ret_1 3 l0 (repBlk 0 5 km rb))|].
    eapply ss_trans; [apply IHkm|].
    rewrite repBlk_comm1. apply evstep_refl.
Qed.

Lemma el37_exit_00 (zr1 ar1 : N) (l0 rb : side) :
  cfgEL 3 7 l0 (encBlk 0 0 (encBlk (zr1 + 1) ar1 rb)) -[ tm_mir ]->+
  cfgAL 0 (encBlk 0 1 (encBlk 4 1 l0)) (encBlk 0 2 (encBlk zr1 ar1 rb)).
Proof.
  replace zr1 with (zr1 + 0) at 2 by lia. replace ar1 with (ar1 + 0) at 1 2 by lia.
  solve_rstate 2%nat (env2 zr1 ar1) l0 rb
    (RSEL (NC 3) (NC 7) [] [(NC 0, NC 0); (NV 0 1, NV 1 0)])
    (RSAL (NC 0) [(NC 0, NC 1); (NC 4, NC 1)] [(NC 0, NC 2); (NV 0 0, NV 1 0)]).
Qed.

Lemma rule_M8 (ar : N) (lb rb : side) :
  cfgAL 2 (encBlk 4 1 lb) (encBlk 0 0 (encBlk 2 ar rb)) -[ tm_mir ]->+
  cfgAL 2 (encBlk 1 1 lb) (encBlk 0 5 (encBlk 0 ar rb)).
Proof.
  replace ar with (ar + 0) at 1 2 by lia.
  solve_rstate 12%nat (env1 ar) lb rb
    (RSAL (NC 2) [(NC 4, NC 1)] [(NC 0, NC 0); (NC 2, NV 0 0)])
    (RSAL (NC 2) [(NC 1, NC 1)] [(NC 0, NC 5); (NC 0, NV 0 0)]).
Qed.

Lemma rule_M9 (zl2 al2 : N) (lb rb : side) :
  cfgAL 2 (encBlk 1 4 (encBlk zl2 al2 lb)) (encBlk 0 0 (encBlk 2 0 rb)) -[ tm_mir ]->+
  cfgAL 2 (encBlk zl2 al2 lb) (encBlk 0 3 (encBlk 2 0 (encBlk 2 0 rb))).
Proof.
  replace zl2 with (zl2 + 0) at 1 2 by lia. replace al2 with (al2 + 0) at 1 2 by lia.
  solve_rstate 5%nat (env2 zl2 al2) lb rb
    (RSAL (NC 2) [(NC 1, NC 4); (NV 0 0, NV 1 0)] [(NC 0, NC 0); (NC 2, NC 0)])
    (RSAL (NC 2) [(NV 0 0, NV 1 0)] [(NC 0, NC 3); (NC 2, NC 0); (NC 2, NC 0)]).
Qed.

Lemma el34_02_loop km : forall (l0 rb : side),
  cfgEL 3 4 l0 (repBlk 0 2 km rb) -[ tm_mir ]->*
  cfgEL 3 4 (repBlk 1 1 km l0) rb.
Proof.
  induction km using N.peano_ind; intros l0 rb.
  - apply evstep_refl.
  - rewrite !repBlk_succ.
    eapply ss_trans; [apply p_to_s, (odom_ret_0 0 l0 (repBlk 0 2 km rb))|].
    eapply ss_trans; [apply IHkm|].
    rewrite repBlk_comm1. apply evstep_refl.
Qed.

Lemma el310_08_loop km : forall (l0 rb : side),
  cfgEL 3 10 l0 (repBlk 0 8 km rb) -[ tm_mir ]->*
  cfgEL 3 10 (repBlk 7 1 km l0) rb.
Proof.
  induction km using N.peano_ind; intros l0 rb.
  - apply evstep_refl.
  - rewrite !repBlk_succ.
    eapply ss_trans; [apply p_to_s, (odom_ret_2 6 l0 (repBlk 0 8 km rb))|].
    eapply ss_trans; [apply IHkm|].
    rewrite repBlk_comm1. apply evstep_refl.
Qed.

Lemma el34_exit_00 (zr1 ar1 : N) (l0 rb : side) :
  cfgEL 3 4 l0 (encBlk 0 0 (encBlk (zr1 + 1) ar1 rb)) -[ tm_mir ]->+
  cfgAL 0 (encBlk 0 1 (encBlk 1 1 l0)) (encBlk 0 2 (encBlk zr1 ar1 rb)).
Proof.
  replace zr1 with (zr1 + 0) at 2 by lia. replace ar1 with (ar1 + 0) at 1 2 by lia.
  solve_rstate 2%nat (env2 zr1 ar1) l0 rb
    (RSEL (NC 3) (NC 4) [] [(NC 0, NC 0); (NV 0 1, NV 1 0)])
    (RSAL (NC 0) [(NC 0, NC 1); (NC 1, NC 1)] [(NC 0, NC 2); (NV 0 0, NV 1 0)]).
Qed.

Lemma el310_exit_00 (zr1 ar1 : N) (l0 rb : side) :
  cfgEL 3 10 l0 (encBlk 0 0 (encBlk (zr1 + 1) ar1 rb)) -[ tm_mir ]->+
  cfgAL 0 (encBlk 0 1 (encBlk 7 1 l0)) (encBlk 0 2 (encBlk zr1 ar1 rb)).
Proof.
  replace zr1 with (zr1 + 0) at 2 by lia. replace ar1 with (ar1 + 0) at 1 2 by lia.
  solve_rstate 2%nat (env2 zr1 ar1) l0 rb
    (RSEL (NC 3) (NC 10) [] [(NC 0, NC 0); (NV 0 1, NV 1 0)])
    (RSAL (NC 0) [(NC 0, NC 1); (NC 7, NC 1)] [(NC 0, NC 2); (NV 0 0, NV 1 0)]).
Qed.

Lemma el35_step (ar : N) (l0 rb : side) :
  cfgEL 3 5 l0 (encBlk 2 ar rb) -[ tm_mir ]->+
  cfgEL 3 (ar + 2) (encBlk 1 4 l0) rb.
Proof.
  replace ar with (ar + 0) at 1 by lia.
  solve_rstate 9%nat (env1 ar) l0 rb
    (RSEL (NC 3) (NC 5) [] [(NC 2, NV 0 0)])
    (RSEL (NC 3) (NV 0 2) [(NC 1, NC 4)] []).
Qed.

Lemma el35_23_loop km : forall (l0 rb : side),
  cfgEL 3 5 l0 (repBlk 2 3 km rb) -[ tm_mir ]->*
  cfgEL 3 5 (repBlk 1 4 km l0) rb.
Proof.
  induction km using N.peano_ind; intros l0 rb.
  - apply evstep_refl.
  - rewrite !repBlk_succ.
    eapply ss_trans; [apply p_to_s, (el35_step 3 l0 (repBlk 2 3 km rb))|].
    eapply ss_trans; [apply IHkm|].
    rewrite repBlk_comm1. apply evstep_refl.
Qed.

Lemma el32_exit (zr1 ar1 : N) (l0 rb : side) :
  cfgEL 3 2 l0 (encBlk (zr1 + 1) ar1 rb) -[ tm_mir ]->+
  cfgAL 0 (encBlk 0 1 l0) (encBlk 0 2 (encBlk zr1 ar1 rb)).
Proof.
  replace zr1 with (zr1 + 0) at 2 by lia. replace ar1 with (ar1 + 0) at 1 2 by lia.
  solve_rstate 0%nat (env2 zr1 ar1) l0 rb
    (RSEL (NC 3) (NC 2) [] [(NV 0 1, NV 1 0)])
    (RSAL (NC 0) [(NC 0, NC 1)] [(NC 0, NC 2); (NV 0 0, NV 1 0)]).
Qed.

Lemma odom_entry_gen (zr1 ar1 : N) (lb rb : side) :
  cfgAL 0 (encBlk 0 1 lb) (encBlk 0 2 (encBlk (zr1 + 1) ar1 rb)) -[ tm_mir ]->+
  cfgAL 4 lb (encBlk 0 2 (encBlk zr1 ar1 rb)).
Proof.
  replace zr1 with (zr1 + 0) at 2 by lia. replace ar1 with (ar1 + 0) at 1 2 by lia.
  solve_rstate 1%nat (env2 zr1 ar1) lb rb
    (RSAL (NC 0) [(NC 0, NC 1)] [(NC 0, NC 2); (NV 0 1, NV 1 0)])
    (RSAL (NC 4) [] [(NC 0, NC 2); (NV 0 0, NV 1 0)]).
Qed.

Lemma al4_17_loop k : forall (ar' : N) (lb rb : side),
  cfgAL 4 (repBlk 1 7 k lb) (encBlk 0 (ar' + 2) rb) -[ tm_mir ]->*
  cfgAL 4 lb (repBlk 0 8 k (encBlk 0 (ar' + 2) rb)).
Proof.
  induction k using N.peano_ind; intros ar' lb rb.
  - apply evstep_refl.
  - rewrite !repBlk_succ.
    eapply ss_trans; [apply p_to_s, odom_left_17|].
    eapply ss_trans; [apply (IHk 6)|].
    rewrite repBlk_comm1. apply evstep_refl.
Qed.

Lemma wall_pre_1 (rl : side) :
  cfgAL 0 (const S0) (encBlk 0 3 (encBlk 2 3 rl)) -[ tm_mir ]->+
  cfgAL 0 (encBlk 0 0 (const S0)) (encBlk 0 5 (encBlk 0 2 (encBlk 0 3 rl))).
Proof.
  unfold cfgAL, encBlk. norm_rep. mir_steps.
Qed.

Lemma wall_pre_2 (rb : side) :
  cfgAL 0 (encBlk 0 0 (const S0))
    (encBlk 0 5 (encBlk 0 2 (encBlk 0 3 (encBlk 2 0 (encBlk 2 0 (encBlk 2 5 (encBlk 0 0 (wRWord *> rb)))))))) -[ tm_mir ]->+
  cfgAL 0 (encBlk 0 2 (const S0))
    (encBlk 0 2 (encBlk 1 2 (encBlk 0 5 (encBlk 0 2 (encBlk 0 0 (encBlk 2 5 (encBlk 0 0 (wRWord *> rb)))))))).
Proof.
  rewrite wRWord_eq.
  solve_rstate 32%nat env0 (const S0) rb
    (RSAL (NC 0) [(NC 0, NC 0)]
      [(NC 0, NC 5); (NC 0, NC 2); (NC 0, NC 3); (NC 2, NC 0); (NC 2, NC 0); (NC 2, NC 5); (NC 0, NC 0);
       (NC 2, NC 3); (NC 2, NC 0); (NC 2, NC 0); (NC 2, NC 5); (NC 0, NC 0)])
    (RSAL (NC 0) [(NC 0, NC 2)]
      [(NC 0, NC 2); (NC 1, NC 2); (NC 0, NC 5); (NC 0, NC 2); (NC 0, NC 0); (NC 2, NC 5); (NC 0, NC 0);
       (NC 2, NC 3); (NC 2, NC 0); (NC 2, NC 0); (NC 2, NC 5); (NC 0, NC 0)]).
Qed.

Lemma wall_pre_3 (rl : side) :
  cfgAL 0 (encBlk 0 2 (const S0)) (encBlk 0 2 (encBlk 1 2 rl)) -[ tm_mir ]->+
  cfgAL 0 (encBlk 0 0 (const S0)) (encBlk 0 8 (encBlk 0 2 rl)).
Proof.
  unfold cfgAL, encBlk. norm_rep. mir_steps.
Qed.

Lemma wall_pre_4 (rb : side) :
  cfgAL 0 (encBlk 0 0 (const S0))
    (encBlk 0 8 (encBlk 0 2 (encBlk 0 5 (encBlk 0 2 (encBlk 0 0 (encBlk 2 5 (encBlk 0 0 (wRWord *> rb)))))))) -[ tm_mir ]->+
  cfgAL 0 (m4HeadL (encBlk 4 2 (const S0))) (m4HeadR rb).
Proof.
  unfold m4HeadL, m4HeadR. rewrite wRWord_eq.
  solve_rstate 68%nat env0 (const S0) rb
    (RSAL (NC 0) [(NC 0, NC 0)]
      [(NC 0, NC 8); (NC 0, NC 2); (NC 0, NC 5); (NC 0, NC 2); (NC 0, NC 0); (NC 2, NC 5); (NC 0, NC 0);
       (NC 2, NC 3); (NC 2, NC 0); (NC 2, NC 0); (NC 2, NC 5); (NC 0, NC 0)])
    (RSAL (NC 0) [(NC 0, NC 1); (NC 1, NC 1); (NC 1, NC 4); (NC 1, NC 1); (NC 1, NC 1); (NC 1, NC 4); (NC 1, NC 1); (NC 4, NC 2)]
      [(NC 0, NC 2); (NC 0, NC 2); (NC 0, NC 2); (NC 0, NC 0); (NC 2, NC 5); (NC 0, NC 0)]).
Qed.

Lemma rule_Wall_pre (rb : side) :
  cfgAL 0 (const S0) (encBlk 0 3 (wRWord *> wRWord *> rb)) -[ tm_mir ]->+
  cfgAL 0 (m4HeadL (encBlk 4 2 (const S0))) (m4HeadR rb).
Proof.
  rewrite (wRWord_eq (wRWord *> rb)).
  eapply ptrans; [apply wall_pre_1|].
  eapply ptrans; [apply wall_pre_2|].
  eapply ptrans; [apply wall_pre_3|].
  apply wall_pre_4.
Qed.

Lemma rule_M4_exit (al : N) (lb rb : side) :
  cfgAL 0 (m4HeadL (encBlk 4 al lb)) (m4HeadR rb) -[ tm_mir ]->+
  cfgAL 0
    (encBlk 0 1 (encBlk 1 1 (encBlk 4 1 (encBlk 1 1 (encBlk 4 1
      (encBlk 1 1 (encBlk 1 1 (encBlk 4 1 (encBlk 1 1 (encBlk 1 (al + 3) lb))))))))))
    (encBlk 0 2 (encBlk 1 5 (encBlk 0 0 rb))).
Proof.
  unfold m4HeadL, m4HeadR.
  replace al with (al + 0) at 1 by lia.
  solve_rstate 63%nat (env1 al) lb rb
    (RSAL (NC 0) [(NC 0, NC 1); (NC 1, NC 1); (NC 1, NC 4); (NC 1, NC 1); (NC 1, NC 1); (NC 1, NC 4); (NC 1, NC 1); (NC 4, NV 0 0)]
      [(NC 0, NC 2); (NC 0, NC 2); (NC 0, NC 2); (NC 0, NC 0); (NC 2, NC 5); (NC 0, NC 0)])
    (RSAL (NC 0) [(NC 0, NC 1); (NC 1, NC 1); (NC 4, NC 1); (NC 1, NC 1); (NC 4, NC 1); (NC 1, NC 1); (NC 1, NC 1); (NC 4, NC 1); (NC 1, NC 1); (NC 1, NV 0 3)]
      [(NC 0, NC 2); (NC 1, NC 5); (NC 0, NC 0)]).
Qed.

Lemma wall_L1_1 (rb : side) :
  cfgAL 0
    (encBlk 2 1 (encBlk 1 1 (encBlk 4 1 (encBlk 1 1 (encBlk 1 5 (const S0))))))
    (encBlk 0 2 (encBlk 0 0 (encBlk 2 0 (encBlk 2 0 (encBlk 2 5 (encBlk 0 0 rb)))))) -[ tm_mir ]->+
  cfgAL 6 (const S0)
    (encBlk 0 0 (encBlk 2 0 (encBlk 2 0 (encBlk 2 5 (encBlk 0 0 (wRWord *> rb)))))).
Proof.
  rewrite wRWord_eq.
  solve_rstate 19%nat env0 (const S0) rb
    (RSAL (NC 0) [(NC 2, NC 1); (NC 1, NC 1); (NC 4, NC 1); (NC 1, NC 1); (NC 1, NC 5)]
      [(NC 0, NC 2); (NC 0, NC 0); (NC 2, NC 0); (NC 2, NC 0); (NC 2, NC 5); (NC 0, NC 0)])
    (RSAL (NC 6) []
      [(NC 0, NC 0); (NC 2, NC 0); (NC 2, NC 0); (NC 2, NC 5); (NC 0, NC 0);
       (NC 2, NC 3); (NC 2, NC 0); (NC 2, NC 0); (NC 2, NC 5); (NC 0, NC 0)]).
Qed.

Lemma wall_L1_2 (rl : side) :
  cfgAL 6 (const S0) (encBlk 0 0 (encBlk 2 0 (encBlk 2 0 (encBlk 2 5 (encBlk 0 0 rl))))) -[ tm_mir ]->+
  cfgAL 0 (const S0) (encBlk 0 3 (wRWord *> rl)).
Proof.
  rewrite wRWord_eq. unfold cfgAL, encBlk.
  replace 6 with (1 + 5) by lia. rewrite repWord_add, repWord_1, repWord_5.
  norm_rep. mir_steps.
Qed.

Lemma rule_Wall_L1 (rb : side) :
  cfgAL 0
    (encBlk 2 1 (encBlk 1 1 (encBlk 4 1 (encBlk 1 1 (encBlk 1 5 (const S0))))))
    (encBlk 0 2 (encBlk 0 0 (encBlk 2 0 (encBlk 2 0 (encBlk 2 5 (encBlk 0 0 rb)))))) -[ tm_mir ]->+
  cfgAL 0 (const S0) (encBlk 0 3 (wRWord *> wRWord *> rb)).
Proof.
  eapply ptrans; [apply wall_L1_1 | apply wall_L1_2].
Qed.

Lemma rule_R24 (ap : N) (lb rb : side) :
  cfgAL 0 (encBlk 2 4 lb) (encBlk 0 0 (encBlk 2 0 (encBlk 2 ap rb))) -[ tm_mir ]->+
  cfgAL 5 lb (encBlk 0 0 (encBlk 2 5 (encBlk 0 ap rb))).
Proof.
  replace ap with (ap + 0) at 1 2 by lia.
  solve_rstate 12%nat (env1 ap) lb rb
    (RSAL (NC 0) [(NC 2, NC 4)] [(NC 0, NC 0); (NC 2, NC 0); (NC 2, NV 0 0)])
    (RSAL (NC 5) [] [(NC 0, NC 0); (NC 2, NC 5); (NC 0, NV 0 0)]).
Qed.

Lemma rule_AL8_11 (lb rb : side) :
  cfgAL 8 (encBlk 1 1 lb) (encBlk 0 0 (encBlk 2 0 rb)) -[ tm_mir ]->+
  cfgAL 2 lb (encBlk 0 0 (encBlk 2 6 (encBlk 2 0 rb))).
Proof.
  solve_rstate 10%nat env0 lb rb
    (RSAL (NC 8) [(NC 1, NC 1)] [(NC 0, NC 0); (NC 2, NC 0)])
    (RSAL (NC 2) [] [(NC 0, NC 0); (NC 2, NC 6); (NC 2, NC 0)]).
Qed.

Lemma odom_abs_r8_01 (ar' : N) (lb rb : side) :
  cfgAL 4 (encBlk 10 1 lb) (encBlk 0 (ar' + 2) rb) -[ tm_mir ]->+
  cfgEL 3 (ar' + 4) (encBlk 1 2 (encBlk 5 1 lb)) rb.
Proof.
  solve_rstate 10%nat (env1 ar') lb rb
    (RSAL (NC 4) [(NC 10, NC 1)] [(NC 0, NV 0 2)])
    (RSEL (NC 3) (NV 0 4) [(NC 1, NC 2); (NC 5, NC 1)] []).
Qed.

Lemma odom_abs_r8_12 (ar' : N) (lb rb : side) :
  cfgAL 4 (encBlk 1 2 (encBlk 5 1 lb)) (encBlk 0 (ar' + 2) rb) -[ tm_mir ]->+
  cfgEL 3 (ar' + 4) (encBlk 4 2 (encBlk 2 1 lb)) rb.
Proof.
  solve_rstate 15%nat (env1 ar') lb rb
    (RSAL (NC 4) [(NC 1, NC 2); (NC 5, NC 1)] [(NC 0, NV 0 2)])
    (RSEL (NC 3) (NV 0 4) [(NC 4, NC 2); (NC 2, NC 1)] []).
Qed.

Lemma odom_abs_r8_23 (ar' : N) (lb rb : side) :
  cfgAL 4 (encBlk 4 2 (encBlk 2 1 lb)) (encBlk 0 (ar' + 2) rb) -[ tm_mir ]->+
  cfgEL 3 (ar' + 4) (encBlk 1 5 (encBlk 2 1 lb)) rb.
Proof.
  solve_rstate 10%nat (env1 ar') lb rb
    (RSAL (NC 4) [(NC 4, NC 2); (NC 2, NC 1)] [(NC 0, NV 0 2)])
    (RSEL (NC 3) (NV 0 4) [(NC 1, NC 5); (NC 2, NC 1)] []).
Qed.

Lemma odom_abs_r8_34 (ar' : N) (lb rb : side) :
  cfgAL 4 (encBlk 1 5 (encBlk 2 1 lb)) (encBlk 0 (ar' + 2) rb) -[ tm_mir ]->+
  cfgEL 3 (ar' + 4) (encBlk 7 4 lb) rb.
Proof.
  solve_rstate 20%nat (env1 ar') lb rb
    (RSAL (NC 4) [(NC 1, NC 5); (NC 2, NC 1)] [(NC 0, NV 0 2)])
    (RSEL (NC 3) (NV 0 4) [(NC 7, NC 4)] []).
Qed.

Lemma odom_abs_r8_45 (ar' : N) (lb rb : side) :
  cfgAL 4 (encBlk 7 4 lb) (encBlk 0 (ar' + 2) rb) -[ tm_mir ]->+
  cfgEL 3 (ar' + 4) (encBlk 1 2 (encBlk 2 4 lb)) rb.
Proof.
  solve_rstate 10%nat (env1 ar') lb rb
    (RSAL (NC 4) [(NC 7, NC 4)] [(NC 0, NV 0 2)])
    (RSEL (NC 3) (NV 0 4) [(NC 1, NC 2); (NC 2, NC 4)] []).
Qed.

Lemma odom_abs_r8_56 (ar' : N) (lb rb : side) :
  cfgAL 4 (encBlk 1 2 (encBlk 2 4 lb)) (encBlk 0 (ar' + 2) rb) -[ tm_mir ]->+
  cfgEL 3 (ar' + 4) (encBlk 4 7 lb) rb.
Proof.
  solve_rstate 15%nat (env1 ar') lb rb
    (RSAL (NC 4) [(NC 1, NC 2); (NC 2, NC 4)] [(NC 0, NV 0 2)])
    (RSEL (NC 3) (NV 0 4) [(NC 4, NC 7)] []).
Qed.

Lemma odom_abs_r8_67 (ar' : N) (lb rb : side) :
  cfgAL 4 (encBlk 4 7 lb) (encBlk 0 (ar' + 2) rb) -[ tm_mir ]->+
  cfgEL 3 (ar' + 4) (encBlk 1 10 lb) rb.
Proof.
  solve_rstate 10%nat (env1 ar') lb rb
    (RSAL (NC 4) [(NC 4, NC 7)] [(NC 0, NV 0 2)])
    (RSEL (NC 3) (NV 0 4) [(NC 1, NC 10)] []).
Qed.

Lemma odom_left_110 (ar' : N) (lb rb : side) :
  cfgAL 4 (encBlk 1 10 lb) (encBlk 0 (ar' + 2) rb) -[ tm_mir ]->+
  cfgAL 4 lb (encBlk 0 11 (encBlk 0 (ar' + 2) rb)).
Proof.
  solve_rstate 18%nat (env1 ar') lb rb
    (RSAL (NC 4) [(NC 1, NC 10)] [(NC 0, NV 0 2)])
    (RSAL (NC 4) [] [(NC 0, NC 11); (NC 0, NV 0 2)]).
Qed.

Lemma odom_ret_3 (ar' : N) (lb rb : side) :
  cfgEL 3 13 lb (encBlk 0 (ar' + 2) rb) -[ tm_mir ]->+
  cfgEL 3 (ar' + 4) (encBlk 10 1 lb) rb.
Proof.
  solve_rstate 1%nat (env1 ar') lb rb
    (RSEL (NC 3) (NC 13) [] [(NC 0, NV 0 2)])
    (RSEL (NC 3) (NV 0 4) [(NC 10, NC 1)] []).
Qed.

Lemma rule_AL2_1a (a zr ar : N) (lb rb : side) :
  cfgAL 2 (encBlk 1 a lb) (encBlk zr ar rb) -[ tm_mir ]->+
  cfgAL (a + 1) lb (encBlk 0 0 (encBlk (zr + 2) ar rb)).
Proof.
  replace a with (a + 0) at 1 by lia. replace zr with (zr + 0) at 1 by lia. replace ar with (ar + 0) at 1 2 by lia.
  solve_rstate 0%nat (env3 a zr ar) lb rb
    (RSAL (NC 2) [(NC 1, NV 0 0)] [(NV 1 0, NV 2 0)])
    (RSAL (NV 0 1) [] [(NC 0, NC 0); (NV 1 2, NV 2 0)]).
Qed.

Lemma rule_AL5_1a (a : N) (lb rb : side) :
  cfgAL 5 (encBlk 1 a lb) (encBlk 0 0 rb) -[ tm_mir ]->+
  cfgAL (a + 1) lb (encBlk 0 0 (encBlk 2 3 rb)).
Proof.
  replace a with (a + 0) at 1 by lia.
  solve_rstate 5%nat (env1 a) lb rb
    (RSAL (NC 5) [(NC 1, NV 0 0)] [(NC 0, NC 0)])
    (RSAL (NV 0 1) [] [(NC 0, NC 0); (NC 2, NC 3)]).
Qed.

Lemma al5_14_loop k : forall (lb rb : side),
  cfgAL 5 (repBlk 1 4 k lb) (encBlk 0 0 rb) -[ tm_mir ]->*
  cfgAL 5 lb (encBlk 0 0 (repBlk 2 3 k rb)).
Proof.
  induction k using N.peano_ind; intros lb rb.
  - apply evstep_refl.
  - rewrite !repBlk_succ.
    eapply ss_trans; [apply p_to_s, rule_AL5_1a|].
    eapply ss_trans; [apply IHk|].
    rewrite repBlk_comm1. apply evstep_refl.
Qed.

Lemma rule_AL2_4a (a ar : N) (lb rb : side) :
  cfgAL 2 (encBlk 4 a lb) (encBlk 0 0 (encBlk 2 ar rb)) -[ tm_mir ]->+
  cfgAL (a + 1) lb (encBlk 0 0 (encBlk 2 5 (encBlk 0 ar rb))).
Proof.
  replace a with (a + 0) at 1 by lia. replace ar with (ar + 0) at 1 2 by lia.
  solve_rstate 13%nat (env2 a ar) lb rb
    (RSAL (NC 2) [(NC 4, NV 0 0)] [(NC 0, NC 0); (NC 2, NV 1 0)])
    (RSAL (NV 0 1) [] [(NC 0, NC 0); (NC 2, NC 5); (NC 0, NV 1 0)]).
Qed.

Lemma rule_AL2_7a (a ar : N) (lb rb : side) :
  cfgAL 2 (encBlk 7 a lb) (encBlk 0 0 (encBlk 2 0 (encBlk 2 0 (encBlk 2 ar rb)))) -[ tm_mir ]->+
  cfgAL (a + 1) lb (encBlk 0 0 (encBlk 2 8 (encBlk 0 2 (encBlk 0 2 (encBlk 0 ar rb))))).
Proof.
  replace a with (a + 0) at 1 by lia. replace ar with (ar + 0) at 1 2 by lia.
  solve_rstate 57%nat (env2 a ar) lb rb
    (RSAL (NC 2) [(NC 7, NV 0 0)] [(NC 0, NC 0); (NC 2, NC 0); (NC 2, NC 0); (NC 2, NV 1 0)])
    (RSAL (NV 0 1) [] [(NC 0, NC 0); (NC 2, NC 8); (NC 0, NC 2); (NC 0, NC 2); (NC 0, NV 1 0)]).
Qed.

Lemma rule_AL5_4a_20 (a ar : N) (lb rb : side) :
  cfgAL 5 (encBlk 4 a lb) (encBlk 0 0 (encBlk 2 0 (encBlk 2 ar rb))) -[ tm_mir ]->+
  cfgAL (a + 1) lb (encBlk 0 0 (encBlk 2 8 (encBlk 0 2 (encBlk 0 ar rb)))).
Proof.
  replace a with (a + 0) at 1 by lia. replace ar with (ar + 0) at 1 2 by lia.
  solve_rstate 37%nat (env2 a ar) lb rb
    (RSAL (NC 5) [(NC 4, NV 0 0)] [(NC 0, NC 0); (NC 2, NC 0); (NC 2, NV 1 0)])
    (RSAL (NV 0 1) [] [(NC 0, NC 0); (NC 2, NC 8); (NC 0, NC 2); (NC 0, NV 1 0)]).
Qed.

Lemma rule_AL5_4a_23 (a ar : N) (lb rb : side) :
  cfgAL 5 (encBlk 4 a lb) (encBlk 0 0 (encBlk 2 3 (encBlk 2 0 (encBlk 2 ar rb)))) -[ tm_mir ]->+
  cfgAL (a + 1) lb (encBlk 0 0 (encBlk 2 8 (encBlk 0 5 (encBlk 0 2 (encBlk 0 ar rb))))).
Proof.
  replace a with (a + 0) at 1 by lia. replace ar with (ar + 0) at 1 2 by lia.
  solve_rstate 56%nat (env2 a ar) lb rb
    (RSAL (NC 5) [(NC 4, NV 0 0)] [(NC 0, NC 0); (NC 2, NC 3); (NC 2, NC 0); (NC 2, NV 1 0)])
    (RSAL (NV 0 1) [] [(NC 0, NC 0); (NC 2, NC 8); (NC 0, NC 5); (NC 0, NC 2); (NC 0, NV 1 0)]).
Qed.

Lemma rule_AL8_1a (a : N) (lb rb : side) :
  cfgAL 8 (encBlk 1 a lb) (encBlk 0 0 (encBlk 2 0 rb)) -[ tm_mir ]->+
  cfgAL (a + 1) lb (encBlk 0 0 (encBlk 2 6 (encBlk 2 0 rb))).
Proof.
  replace a with (a + 0) at 1 by lia.
  solve_rstate 10%nat (env1 a) lb rb
    (RSAL (NC 8) [(NC 1, NV 0 0)] [(NC 0, NC 0); (NC 2, NC 0)])
    (RSAL (NV 0 1) [] [(NC 0, NC 0); (NC 2, NC 6); (NC 2, NC 0)]).
Qed.

Lemma rule_AL2_wL0 (zr ar : N) (lb rb : side) :
  cfgAL 2 (wLWord *> lb) (encBlk zr ar rb) -[ tm_mir ]->+
  cfgAL 5 lb (encBlk 0 0 (encBlk 2 0 (encBlk 2 0 (encBlk 2 5 (encBlk 0 0 (encBlk (zr + 2) ar rb)))))).
Proof.
  rewrite wLWord_eq.
  replace zr with (zr + 0) at 1 by lia. replace ar with (ar + 0) at 1 2 by lia.
  solve_rstate 17%nat (env2 zr ar) lb rb
    (RSAL (NC 2) [(NC 1, NC 1); (NC 1, NC 1); (NC 4, NC 1); (NC 1, NC 1); (NC 1, NC 4)] [(NV 0 0, NV 1 0)])
    (RSAL (NC 5) [] [(NC 0, NC 0); (NC 2, NC 0); (NC 2, NC 0); (NC 2, NC 5); (NC 0, NC 0); (NV 0 2, NV 1 0)]).
Qed.

Lemma rule_R09_gen (lb rb : side) :
  cfgAL 0 (encBlk 2 1 lb) (encBlk 0 9 (encBlk 2 0 rb)) -[ tm_mir ]->+
  cfgEL 3 2 (encBlk 1 2 (encBlk 2 1 (encBlk 1 1 lb))) rb.
Proof.
  solve_rstate 10%nat env0 lb rb
    (RSAL (NC 0) [(NC 2, NC 1)] [(NC 0, NC 9); (NC 2, NC 0)])
    (RSEL (NC 3) (NC 2) [(NC 1, NC 2); (NC 2, NC 1); (NC 1, NC 1)] []).
Qed.

Lemma rule_R23_gen (a ap : N) (lb rb : side) :
  cfgAL 0 (encBlk 2 1 (encBlk 1 a lb)) (encBlk 0 0 (encBlk 2 3 (encBlk 2 0 (encBlk 2 ap rb)))) -[ tm_mir ]->+
  cfgAL (a + 1) lb (encBlk 0 0 (encBlk 2 0 (encBlk 2 8 (encBlk 0 2 (encBlk 0 ap rb))))).
Proof.
  replace a with (a + 0) at 1 by lia. replace ap with (ap + 0) at 1 2 by lia.
  solve_rstate 32%nat (env2 a ap) lb rb
    (RSAL (NC 0) [(NC 2, NC 1); (NC 1, NV 0 0)] [(NC 0, NC 0); (NC 2, NC 3); (NC 2, NC 0); (NC 2, NV 1 0)])
    (RSAL (NV 0 1) [] [(NC 0, NC 0); (NC 2, NC 0); (NC 2, NC 8); (NC 0, NC 2); (NC 0, NV 1 0)]).
Qed.

Lemma rule_R25_gen (a ap : N) (lb rb : side) :
  cfgAL 0 (encBlk 2 1 (encBlk 1 a lb)) (encBlk 0 0 (encBlk 2 5 (encBlk 0 0 (encBlk 2 0 (encBlk 2 ap rb))))) -[ tm_mir ]->+
  cfgAL (a + 1) lb (encBlk 0 0 (encBlk 2 0 (encBlk 2 8 (encBlk 0 2 (encBlk 0 2 (encBlk 0 ap rb)))))).
Proof.
  replace a with (a + 0) at 1 by lia. replace ap with (ap + 0) at 1 2 by lia.
  solve_rstate 44%nat (env2 a ap) lb rb
    (RSAL (NC 0) [(NC 2, NC 1); (NC 1, NV 0 0)] [(NC 0, NC 0); (NC 2, NC 5); (NC 0, NC 0); (NC 2, NC 0); (NC 2, NV 1 0)])
    (RSAL (NV 0 1) [] [(NC 0, NC 0); (NC 2, NC 0); (NC 2, NC 8); (NC 0, NC 2); (NC 0, NC 2); (NC 0, NV 1 0)]).
Qed.

Lemma rule_R32_1a (a : N) (lb rb : side) :
  cfgAL 0 (encBlk 3 2 (encBlk 1 a lb)) (encBlk 0 2 (encBlk 1 0 (encBlk 2 0 rb))) -[ tm_mir ]->+
  cfgAL (a + 1) lb (encBlk 0 0 (encBlk 2 8 (encBlk 0 2 (encBlk 0 0 rb)))).
Proof.
  replace a with (a + 0) at 1 by lia.
  solve_rstate 26%nat (env1 a) lb rb
    (RSAL (NC 0) [(NC 3, NC 2); (NC 1, NV 0 0)] [(NC 0, NC 2); (NC 1, NC 0); (NC 2, NC 0)])
    (RSAL (NV 0 1) [] [(NC 0, NC 0); (NC 2, NC 8); (NC 0, NC 2); (NC 0, NC 0)]).
Qed.

Lemma al2_41_one (ar : N) (lb rb : side) :
  cfgAL 2 (encBlk 4 1 lb) (encBlk 0 0 (encBlk 2 ar rb)) -[ tm_mir ]->+
  cfgAL 2 lb (encBlk 0 0 (encBlk 2 5 (encBlk 0 ar rb))).
Proof.
  eapply ptrans; [apply rule_M8 | apply rule_M6_one].
Qed.

Lemma al2_41_loop k : forall (ar : N) (lb rb : side),
  cfgAL 2 (repBlk 4 1 (k + 1) lb) (encBlk 0 0 (encBlk 2 ar rb)) -[ tm_mir ]->+
  cfgAL 2 lb (encBlk 0 0 (encBlk 2 5 (repBlk 0 5 k (encBlk 0 ar rb)))).
Proof.
  induction k using N.peano_ind; intros ar lb rb.
  - rewrite repBlk_1, repBlk_0. apply al2_41_one.
  - rewrite N.add_succ_l, repBlk_succ.
    eapply ptrans; [apply al2_41_one|].
    eapply ps_trans; [apply (IHk 5 lb (encBlk 0 ar rb))|].
    rewrite repBlk_succ, <- repBlk_comm1. apply evstep_refl.
Qed.

(* ========================================================================== *)
(* Section 3: Cost-Free WaveRel / MultiWaveRel & addCarryBits_sound           *)
(* ========================================================================== *)

Definition WaveRel (x y : side) : Prop :=
  forall ar' rb,
    cfgAL 4 x (encBlk 0 (ar' + 2) rb) -[ tm_mir ]->+ cfgEL 3 (ar' + 4) y rb.

Lemma wave_11 m : forall x y,
  WaveRel x y -> WaveRel (repBlk 1 1 m x) (repBlk 1 1 m y).
Proof.
  induction m using N.peano_ind; intros x y Hw ar' rb.
  - apply Hw.
  - rewrite !repBlk_succ.
    eapply ptrans; [apply odom_left_11|].
    eapply ptrans; [apply (IHm _ _ Hw 0)|].
    apply odom_ret_0.
Qed.

Inductive MultiWaveRel : N -> side -> side -> Prop :=
| MW_zero (x : side) : MultiWaveRel 0 x x
| MW_step (u : N) (x mid y : side) :
    WaveRel x mid -> MultiWaveRel u mid y -> MultiWaveRel (u + 1) x y.

Lemma multiWave_cast {u1 u2 x y} (hu : u1 = u2) (h : MultiWaveRel u1 x y) :
  MultiWaveRel u2 x y.
Proof. subst. exact h. Qed.

Lemma multiWave_trans {u1 u2 x mid y}
    (h1 : MultiWaveRel u1 x mid) (h2 : MultiWaveRel u2 mid y) :
  MultiWaveRel (u1 + u2) x y.
Proof.
  induction h1 as [z | u x1 m1 y1 Hw _ IH].
  - exact h2.
  - apply (multiWave_cast (u1 := (u + u2) + 1)); [lia|].
    eapply MW_step; [exact Hw | apply IH, h2].
Qed.

Lemma multiWave_single {x y} (hw : WaveRel x y) : MultiWaveRel 1 x y.
Proof. exact (MW_step 0 x y y hw (MW_zero y)). Qed.

Lemma mw_one_inv {x y} (h : MultiWaveRel 1 x y) : WaveRel x y.
Proof.
  inversion h as [|u x0 mid y0 Hw Hrest Heq].
  assert (Hu : u = 0) by lia. subst u.
  inversion Hrest; [subst; exact Hw | lia].
Qed.

Lemma mw_dig2_01 z : MultiWaveRel 1 (encDig2 0 z) (encDig2 1 z).
Proof. apply multiWave_single. intros ar' r. apply odom_abs_0. Qed.

Lemma mw_dig2_10 m {x y} (hw : WaveRel x y) :
  MultiWaveRel 1 (encDig2 1 (repBlk 1 1 m x)) (encDig2 0 (repBlk 1 1 m y)).
Proof.
  apply multiWave_single. intros ar' r. unfold encDig2.
  eapply ptrans; [apply odom_left_14|].
  eapply ptrans; [apply (wave_11 m _ _ hw 3)|].
  apply odom_ret_1.
Qed.

Lemma mw_dig4_01 z : MultiWaveRel 1 (encDig4 0 z) (encDig4 1 z).
Proof. apply multiWave_single. intros ar' r. apply odom_abs_2. Qed.

Lemma mw_dig4_12 z : MultiWaveRel 1 (encDig4 1 z) (encDig4 2 z).
Proof. apply multiWave_single. intros ar' r. apply odom_abs_3. Qed.

Lemma mw_dig4_23 z : MultiWaveRel 1 (encDig4 2 z) (encDig4 3 z).
Proof. apply multiWave_single. intros ar' r. apply odom_abs_1. Qed.

Lemma mw_dig4_30 m {x y} (hw : WaveRel x y) :
  MultiWaveRel 1 (encDig4 3 (repBlk 1 1 m x)) (encDig4 0 (repBlk 1 1 m y)).
Proof.
  apply multiWave_single. intros ar' r. unfold encDig4.
  eapply ptrans; [apply odom_left_17|].
  eapply ptrans; [apply (wave_11 m _ _ hw 6)|].
  apply odom_ret_2.
Qed.

Lemma mw_cycle2 m {u x y} (h : MultiWaveRel u x y) :
  MultiWaveRel (2 * u) (encDig2 0 (repBlk 1 1 m x)) (encDig2 0 (repBlk 1 1 m y)).
Proof.
  induction h as [z | u x1 m1 y1 Hw _ IH].
  - apply MW_zero.
  - apply (multiWave_cast (u1 := (1 + 1) + 2 * u)); [lia|].
    eapply multiWave_trans; [| exact IH].
    eapply multiWave_trans; [apply mw_dig2_01 | apply mw_dig2_10, Hw].
Qed.

Lemma mw_cycle4 m {u x y} (h : MultiWaveRel u x y) :
  MultiWaveRel (4 * u) (encDig4 0 (repBlk 1 1 m x)) (encDig4 0 (repBlk 1 1 m y)).
Proof.
  induction h as [z | u x1 m1 y1 Hw _ IH].
  - apply MW_zero.
  - apply (multiWave_cast (u1 := (((1 + 1) + 1) + 1) + 4 * u)); [lia|].
    eapply multiWave_trans; [| exact IH].
    eapply multiWave_trans; [eapply multiWave_trans; [eapply multiWave_trans; [apply mw_dig4_01 | apply mw_dig4_12] | apply mw_dig4_23] | apply mw_dig4_30, Hw].
Qed.

Lemma mw_rad4_noCarry {st nst} z (hst : st < nst) (hnst : nst <= 3) :
  MultiWaveRel (nst - st) (encDig4 st z) (encDig4 nst z).
Proof.
  assert (Hst : st = 0 \/ st = 1 \/ st = 2) by lia.
  assert (Hnst : nst = 1 \/ nst = 2 \/ nst = 3) by lia.
  destruct Hst as [-> | [-> | ->]]; destruct Hnst as [-> | [-> | ->]]; try lia.
  - apply mw_dig4_01.
  - apply (multiWave_cast (u1 := 1 + 1)); [reflexivity|].
    eapply multiWave_trans; [apply mw_dig4_01 | apply mw_dig4_12].
  - apply (multiWave_cast (u1 := (1 + 1) + 1)); [reflexivity|].
    eapply multiWave_trans; [eapply multiWave_trans; [apply mw_dig4_01 | apply mw_dig4_12] | apply mw_dig4_23].
  - apply mw_dig4_12.
  - apply (multiWave_cast (u1 := 1 + 1)); [reflexivity|].
    eapply multiWave_trans; [apply mw_dig4_12 | apply mw_dig4_23].
  - apply mw_dig4_23.
Qed.

Lemma mw_rad4_prefix st m {x y} (hst : st <= 3) (hw : WaveRel x y) :
  MultiWaveRel (4 - st) (encDig4 st (repBlk 1 1 m x)) (encDig4 0 (repBlk 1 1 m y)).
Proof.
  assert (Hst : st = 0 \/ st = 1 \/ st = 2 \/ st = 3) by lia.
  destruct Hst as [-> | [-> | [-> | ->]]].
  - apply (multiWave_cast (u1 := (3 - 0) + 1)); [reflexivity|].
    eapply multiWave_trans; [apply (mw_rad4_noCarry (st:=0) (nst:=3) _ ltac:(lia) ltac:(lia)) | apply mw_dig4_30, hw].
  - apply (multiWave_cast (u1 := (3 - 1) + 1)); [reflexivity|].
    eapply multiWave_trans; [apply (mw_rad4_noCarry (st:=1) (nst:=3) _ ltac:(lia) ltac:(lia)) | apply mw_dig4_30, hw].
  - apply (multiWave_cast (u1 := (3 - 2) + 1)); [reflexivity|].
    eapply multiWave_trans; [apply (mw_rad4_noCarry (st:=2) (nst:=3) _ ltac:(lia) ltac:(lia)) | apply mw_dig4_30, hw].
  - apply mw_dig4_30, hw.
Qed.

Lemma mw_rad4_suffix nst z (hnst : nst <= 3) :
  MultiWaveRel nst (encDig4 0 z) (encDig4 nst z).
Proof.
  destruct (eq0_spec nst) as [->|Hne].
  - apply MW_zero.
  - apply (multiWave_cast (u1 := nst - 0)); [lia|]. apply mw_rad4_noCarry; lia.
Qed.

Lemma mw_rad2_full st m cp nst {x y} (hst : st <= 1) (hnst : nst <= 1)
    (hmw : MultiWaveRel (cp + 1) x y) :
  MultiWaveRel ((2 - st) + 2 * cp + nst)
    (encDig2 st (repBlk 1 1 m x)) (encDig2 nst (repBlk 1 1 m y)).
Proof.
  inversion hmw as [|u x0 mid y0 Hw Hrest Heq]; [lia|].
  assert (Hu : u = cp) by lia. subst u.
  assert (Hpre : MultiWaveRel (2 - st) (encDig2 st (repBlk 1 1 m x)) (encDig2 0 (repBlk 1 1 m mid))).
  { assert (st = 0 \/ st = 1) as [->| ->] by lia.
    - apply (multiWave_cast (u1 := 1 + 1)); [reflexivity|].
      eapply multiWave_trans; [apply mw_dig2_01 | apply mw_dig2_10, Hw].
    - apply mw_dig2_10, Hw. }
  assert (Hsuf : MultiWaveRel nst (encDig2 0 (repBlk 1 1 m y)) (encDig2 nst (repBlk 1 1 m y))).
  { assert (nst = 0 \/ nst = 1) as [->| ->] by lia; [apply MW_zero | apply mw_dig2_01]. }
  eapply multiWave_trans; [eapply multiWave_trans; [exact Hpre | apply mw_cycle2, Hrest] | exact Hsuf].
Qed.

Lemma mw_rad4_full st m cp nst {x y} (hst : st <= 3) (hnst : nst <= 3)
    (hmw : MultiWaveRel (cp + 1) x y) :
  MultiWaveRel ((4 - st) + 4 * cp + nst)
    (encDig4 st (repBlk 1 1 m x)) (encDig4 nst (repBlk 1 1 m y)).
Proof.
  inversion hmw as [|u x0 mid y0 Hw Hrest Heq]; [lia|].
  assert (Hu : u = cp) by lia. subst u.
  eapply multiWave_trans.
  - eapply multiWave_trans; [apply (mw_rad4_prefix st m hst Hw) | apply mw_cycle4, Hrest].
  - apply mw_rad4_suffix, hnst.
Qed.

Lemma mw_dig8_01 z : MultiWaveRel 1 (encDig8 0 z) (encDig8 1 z).
Proof. apply multiWave_single. intros ar' r. apply odom_abs_r8_01. Qed.
Lemma mw_dig8_12 z : MultiWaveRel 1 (encDig8 1 z) (encDig8 2 z).
Proof. apply multiWave_single. intros ar' r. apply odom_abs_r8_12. Qed.
Lemma mw_dig8_23 z : MultiWaveRel 1 (encDig8 2 z) (encDig8 3 z).
Proof. apply multiWave_single. intros ar' r. apply odom_abs_r8_23. Qed.
Lemma mw_dig8_34 z : MultiWaveRel 1 (encDig8 3 z) (encDig8 4 z).
Proof. apply multiWave_single. intros ar' r. apply odom_abs_r8_34. Qed.
Lemma mw_dig8_45 z : MultiWaveRel 1 (encDig8 4 z) (encDig8 5 z).
Proof. apply multiWave_single. intros ar' r. apply odom_abs_r8_45. Qed.
Lemma mw_dig8_56 z : MultiWaveRel 1 (encDig8 5 z) (encDig8 6 z).
Proof. apply multiWave_single. intros ar' r. apply odom_abs_r8_56. Qed.
Lemma mw_dig8_67 z : MultiWaveRel 1 (encDig8 6 z) (encDig8 7 z).
Proof. apply multiWave_single. intros ar' r. apply odom_abs_r8_67. Qed.

Lemma mw_dig8_70 m {x y} (hw : WaveRel x y) :
  MultiWaveRel 1 (encDig8 7 (repBlk 1 1 m x)) (encDig8 0 (repBlk 1 1 m y)).
Proof.
  apply multiWave_single. intros ar' r. unfold encDig8.
  eapply ptrans; [apply odom_left_110|].
  eapply ptrans; [apply (wave_11 m _ _ hw 9)|].
  apply odom_ret_3.
Qed.

Lemma mw_dig8_step st z (hst : st < 7) :
  MultiWaveRel 1 (encDig8 st z) (encDig8 (st + 1) z).
Proof.
  assert (H : st = 0 \/ st = 1 \/ st = 2 \/ st = 3 \/ st = 4 \/ st = 5 \/ st = 6) by lia.
  destruct H as [->|[->|[->|[->|[->|[->| ->]]]]]].
  - apply mw_dig8_01.
  - apply mw_dig8_12.
  - apply mw_dig8_23.
  - apply mw_dig8_34.
  - apply mw_dig8_45.
  - apply mw_dig8_56.
  - apply mw_dig8_67.
Qed.

Lemma mw_rad8_noCarry {st nst} z (hst : st < nst) (hnst : nst <= 7) :
  MultiWaveRel (nst - st) (encDig8 st z) (encDig8 nst z).
Proof.
  induction nst using N.peano_ind.
  - lia.
  - destruct (N.eq_dec st nst) as [->|Hne].
    + apply (multiWave_cast (u1 := 1)); [lia|]. rewrite <- N.add_1_r. apply mw_dig8_step; lia.
    + apply (multiWave_cast (u1 := (nst - st) + 1)); [lia|].
      eapply multiWave_trans; [apply IHnst; lia|].
      rewrite <- N.add_1_r. apply mw_dig8_step; lia.
Qed.

Lemma mw_rad8_suffix nst z (hnst : nst <= 7) :
  MultiWaveRel nst (encDig8 0 z) (encDig8 nst z).
Proof.
  destruct (eq0_spec nst) as [->|Hne]; [apply MW_zero|].
  apply (multiWave_cast (u1 := nst - 0)); [lia|]. apply mw_rad8_noCarry; lia.
Qed.

Lemma mw_rad8_prefix st m {x y} (hst : st <= 7) (hw : WaveRel x y) :
  MultiWaveRel (8 - st) (encDig8 st (repBlk 1 1 m x)) (encDig8 0 (repBlk 1 1 m y)).
Proof.
  destruct (N.eq_dec st 7) as [->|Hne].
  - apply mw_dig8_70, hw.
  - apply (multiWave_cast (u1 := (7 - st) + 1)); [lia|].
    eapply multiWave_trans; [apply (mw_rad8_noCarry (st:=st) (nst:=7) _ ltac:(lia) ltac:(lia)) | apply mw_dig8_70, hw].
Qed.

Lemma mw_cycle8 m {u x y} (h : MultiWaveRel u x y) :
  MultiWaveRel (8 * u) (encDig8 0 (repBlk 1 1 m x)) (encDig8 0 (repBlk 1 1 m y)).
Proof.
  induction h as [z | u x1 m1 y1 Hw _ IH].
  - apply MW_zero.
  - apply (multiWave_cast (u1 := (8 - 0) + 8 * u)); [lia|].
    eapply multiWave_trans; [apply (mw_rad8_prefix 0 m ltac:(lia) Hw) | exact IH].
Qed.

Lemma mw_rad8_full st m cp nst {x y} (hst : st <= 7) (hnst : nst <= 7)
    (hmw : MultiWaveRel (cp + 1) x y) :
  MultiWaveRel ((8 - st) + 8 * cp + nst)
    (encDig8 st (repBlk 1 1 m x)) (encDig8 nst (repBlk 1 1 m y)).
Proof.
  inversion hmw as [|u x0 mid y0 Hw Hrest Heq]; [lia|].
  assert (Hu : u = cp) by lia. subst u.
  eapply multiWave_trans.
  - eapply multiWave_trans; [apply (mw_rad8_prefix st m hst Hw) | apply mw_cycle8, Hrest].
  - apply mw_rad8_suffix, hnst.
Qed.

Lemma oneWave_outer m {x y} (rb : side) (hw : WaveRel x y) :
  cfgAL 0 (encBlk 0 1 (repBlk 1 1 m x)) (encBlk 0 2 (encBlk 1 0 (encBlk 2 0 rb))) -[ tm_mir ]->+
  cfgAL 0 (encBlk 0 1 (repBlk 1 1 (m + 1) y)) (encBlk 0 2 (encBlk 1 0 rb)).
Proof.
  eapply ptrans; [apply odom_entry|].
  eapply ptrans; [apply (wave_11 m _ _ hw 0)|].
  eapply ps_trans; [apply odom_exit|].
  rewrite repBlk_add1. apply evstep_refl.
Qed.

Lemma multiWave_outer {u x y} (hmw : MultiWaveRel u x y) :
  forall m (rb : side),
    cfgAL 0 (encBlk 0 1 (repBlk 1 1 m x)) (encBlk 0 2 (encBlk 1 0 (repBlk 2 0 u rb))) -[ tm_mir ]->*
    cfgAL 0 (encBlk 0 1 (repBlk 1 1 (m + u) y)) (encBlk 0 2 (encBlk 1 0 rb)).
Proof.
  induction hmw as [z | u x1 mid y1 Hw _ IH]; intros m rb.
  - rewrite repBlk_0, N.add_0_r. apply evstep_refl.
  - rewrite repBlk_add1.
    eapply ss_trans; [apply p_to_s, (oneWave_outer m _ Hw)|].
    eapply ss_trans; [apply (IH (m + 1) rb)|].
    replace (m + 1 + u) with (m + (u + 1)) by lia. apply evstep_refl.
Qed.

Lemma multiWave_outer_plus {u x y} (hu : 1 <= u) (hmw : MultiWaveRel u x y) :
  forall m (rb : side),
    cfgAL 0 (encBlk 0 1 (repBlk 1 1 m x)) (encBlk 0 2 (encBlk 1 0 (repBlk 2 0 u rb))) -[ tm_mir ]->+
    cfgAL 0 (encBlk 0 1 (repBlk 1 1 (m + u) y)) (encBlk 0 2 (encBlk 1 0 rb)).
Proof.
  inversion hmw as [|u' x1 mid y1 Hw Hrest Heq]; [lia|].
  intros m rb. rewrite repBlk_add1.
  eapply ps_trans; [apply (oneWave_outer m _ Hw)|].
  eapply ss_trans; [apply (multiWave_outer Hrest (m + 1) rb)|].
  replace (m + 1 + u') with (m + (u' + 1)) by lia. apply evstep_refl.
Qed.

(* ========================================================================== *)
(* Section 4: bitsVal, addCarry1Go_sound, addCarry1_sound, addCarryBits_sound *)
(* ========================================================================== *)

Fixpoint bitsVal (b : Bits) : N :=
  match b with
  | BNil => 0
  | BCons b0 tl => bitToN b0 + 2 * bitsVal tl
  end.

Lemma bitsVal_bitsOfPos p : bitsVal (bitsOfPos p) = Npos p.
Proof.
  induction p as [p IH|p IH|]; cbn [bitsOfPos bitsVal bitToN]; lia.
Qed.

Lemma bitsVal_bitsOfN x : bitsVal (bitsOfN x) = x.
Proof. destruct x; [reflexivity | apply bitsVal_bitsOfPos]. Qed.

Lemma bitToN_le b : bitToN b <= 1.
Proof. destruct b; cbn; lia. Qed.

Lemma mw_dig2_10_rep k : forall m {x y},
  MultiWaveRel 1 x y ->
  MultiWaveRel 1 (repBlk 1 4 (k + 1) (repBlk 1 1 m x)) (repBlk 4 1 (k + 1) (repBlk 1 1 m y)).
Proof.
  induction k using N.peano_ind; intros m x y Hmw.
  - rewrite !repBlk_1. exact (mw_dig2_10 m (mw_one_inv Hmw)).
  - rewrite N.add_succ_l, !repBlk_succ.
    pose proof (mw_dig2_10 0 (mw_one_inv (IHk m _ _ Hmw))) as H.
    unfold encDig2 in H. rewrite !repBlk_0 in H. exact H.
Qed.

Lemma mw_dig4_30_rep k : forall m {x y},
  MultiWaveRel 1 x y ->
  MultiWaveRel 1 (repBlk 1 7 (k + 1) (repBlk 1 1 m x)) (repBlk 7 1 (k + 1) (repBlk 1 1 m y)).
Proof.
  induction k using N.peano_ind; intros m x y Hmw.
  - rewrite !repBlk_1. exact (mw_dig4_30 m (mw_one_inv Hmw)).
  - rewrite N.add_succ_l, !repBlk_succ.
    pose proof (mw_dig4_30 0 (mw_one_inv (IHk m _ _ Hmw))) as H.
    unfold encDig4 in H. rewrite !repBlk_0 in H. exact H.
Qed.

Lemma mw_dig8_70_rep k : forall m {x y},
  MultiWaveRel 1 x y ->
  MultiWaveRel 1 (repBlk 1 10 (k + 1) (repBlk 1 1 m x)) (repBlk 10 1 (k + 1) (repBlk 1 1 m y)).
Proof.
  induction k using N.peano_ind; intros m x y Hmw.
  - rewrite !repBlk_1. exact (mw_dig8_70 m (mw_one_inv Hmw)).
  - rewrite N.add_succ_l, !repBlk_succ.
    pose proof (mw_dig8_70 0 (mw_one_inv (IHk m _ _ Hmw))) as H.
    unfold encDig8 in H. rewrite !repBlk_0 in H. exact H.
Qed.

Lemma addCarry1Go_sound s : forall atDig m,
  (addCarry1Go s atDig m).(c1_ok) = true ->
  (atDig = true -> (addCarry1Go s atDig m).(c1_mOut) = m) /\
  exists x : side,
    repBlk 1 1 m (encSide s) = repBlk 1 1 (addCarry1Go s atDig m).(c1_mOut) x /\
    MultiWaveRel 1 x (encSide (addCarry1Go s atDig m).(c1_tl)).
Proof.
  induction s as [|z a k ts IH|km ts _|km ts _|fc]; intros atDig m H; cbn [addCarry1Go] in H |- *;
    try discriminate.
  - destruct (negb atDig && eq1 z && eq1 a) eqn:H11.
    + destruct atDig; [discriminate|].
      rewrite !andb_true_iff in H11. destruct H11 as [[_ Hz] Ha].
      apply eq1_iff in Hz, Ha. subst.
      destruct (IH false (m + k + 1) H) as [_ [x [Hx Hmw]]].
      split; [discriminate|]. exists x. split; [|exact Hmw].
      cbn [encSide]. rewrite <- repBlk_add, N.add_assoc. exact Hx.
    + destruct (eq4 z && eq1 a) eqn:H41.
      { apply andb_true_iff in H41 as [Hz Ha]. apply eq4_iff in Hz; apply eq1_iff in Ha; subst.
        cbn [c1_mOut c1_tl]. split; [reflexivity|].
        exists (encDig2 0 (encSide (decTok 4 1 k ts))). split.
        - rewrite <- encSide_decTok. reflexivity.
        - rewrite encSide_pushDig2. apply mw_dig2_01. }
      destruct (eq7 z && eq1 a) eqn:H71.
      { apply andb_true_iff in H71 as [Hz Ha]. apply eq7_iff in Hz; apply eq1_iff in Ha; subst.
        cbn [c1_mOut c1_tl]. split; [reflexivity|].
        exists (encDig4 0 (encSide (decTok 7 1 k ts))). split.
        - rewrite <- encSide_decTok. reflexivity.
        - rewrite encSide_pushDig4. apply mw_dig4_01. }
      destruct (eq4 z && eq4 a) eqn:H44.
      { apply andb_true_iff in H44 as [Hz Ha]. apply eq4_iff in Hz, Ha; subst.
        cbn [c1_mOut c1_tl]. split; [reflexivity|].
        exists (encDig4 2 (encSide (decTok 4 4 k ts))). split.
        - rewrite <- encSide_decTok. reflexivity.
        - rewrite encSide_pushDig4. apply mw_dig4_23. }
      destruct ((z =? 10) && eq1 a) eqn:H101.
      { apply andb_true_iff in H101 as [Hz Ha]. apply N.eqb_eq in Hz; apply eq1_iff in Ha; subst.
        cbn [c1_mOut c1_tl]. split; [reflexivity|].
        exists (encDig8 0 (encSide (decTok 10 1 k ts))). split.
        - rewrite <- encSide_decTok. reflexivity.
        - rewrite encSide_pushDig8. apply mw_dig8_01. }
      destruct (eq7 z && eq4 a) eqn:H74.
      { apply andb_true_iff in H74 as [Hz Ha]. apply eq7_iff in Hz; apply eq4_iff in Ha; subst.
        cbn [c1_mOut c1_tl]. split; [reflexivity|].
        exists (encDig8 4 (encSide (decTok 7 4 k ts))). split.
        - rewrite <- encSide_decTok. reflexivity.
        - rewrite encSide_pushDig8. apply mw_dig8_45. }
      destruct (eq4 z && eq7 a) eqn:H47.
      { apply andb_true_iff in H47 as [Hz Ha]. apply eq4_iff in Hz; apply eq7_iff in Ha; subst.
        cbn [c1_mOut c1_tl]. split; [reflexivity|].
        exists (encDig8 6 (encSide (decTok 4 7 k ts))). split.
        - rewrite <- encSide_decTok. reflexivity.
        - rewrite encSide_pushDig8. apply mw_dig8_67. }
      destruct (eq0 k && ((eq1 z && eq2 a) || (eq4 z && eq2 a) || (eq1 z && eq5 a))) eqn:Hd2.
      { apply andb_true_iff in Hd2 as [Hk Hza]. apply eq0_iff in Hk; subst.
        destruct ts as [|z2 a2 k2 tl2| | |]; cbn [addCarry1Dig2] in H |- *; try discriminate.
        destruct (eq1 z && eq2 a) eqn:H12.
        - apply andb_true_iff in H12 as [Hz Ha]. apply eq1_iff in Hz; apply eq2_iff in Ha; subst.
          destruct (eq2 z2 && eq1 a2) eqn:H21.
          + apply andb_true_iff in H21 as [Hz2 Ha2]. apply eq2_iff in Hz2; apply eq1_iff in Ha2; subst.
            cbn [c1_mOut c1_tl]. split; [reflexivity|].
            exists (encDig4 1 (encSide (decTok 2 1 k2 tl2))). split.
            * unfold encDig4. rewrite encSide_decTok. cbn [encSide]. rewrite repBlk_1. reflexivity.
            * rewrite encSide_pushDig4. apply mw_dig4_12.
          + destruct (eq5 z2 && eq1 a2) eqn:H51.
            * apply andb_true_iff in H51 as [Hz2 Ha2]. apply eq5_iff in Hz2; apply eq1_iff in Ha2; subst.
              cbn [c1_mOut c1_tl]. split; [reflexivity|].
              exists (encDig8 1 (encSide (decTok 5 1 k2 tl2))). split.
              -- unfold encDig8. rewrite encSide_decTok. cbn [encSide]. rewrite repBlk_1. reflexivity.
              -- rewrite encSide_pushDig8. apply mw_dig8_12.
            * destruct (eq2 z2 && eq4 a2) eqn:H24; [|discriminate].
              apply andb_true_iff in H24 as [Hz2 Ha2]. apply eq2_iff in Hz2; apply eq4_iff in Ha2; subst.
              cbn [c1_mOut c1_tl]. split; [reflexivity|].
              exists (encDig8 5 (encSide (decTok 2 4 k2 tl2))). split.
              -- unfold encDig8. rewrite encSide_decTok. cbn [encSide]. rewrite repBlk_1. reflexivity.
              -- rewrite encSide_pushDig8. apply mw_dig8_56.
        - destruct (eq4 z && eq2 a && eq2 z2 && eq1 a2) eqn:H42.
          + rewrite !andb_true_iff in H42. destruct H42 as [[[Hz Ha] Hz2] Ha2].
            apply eq4_iff in Hz; apply eq2_iff in Ha, Hz2; apply eq1_iff in Ha2; subst.
            cbn [c1_mOut c1_tl]. split; [reflexivity|].
            exists (encDig8 2 (encSide (decTok 2 1 k2 tl2))). split.
            * unfold encDig8. rewrite encSide_decTok. cbn [encSide]. rewrite repBlk_1. reflexivity.
            * rewrite encSide_pushDig8. apply mw_dig8_23.
          + destruct (eq1 z && eq5 a && eq2 z2 && eq1 a2) eqn:H15; [|discriminate].
            rewrite !andb_true_iff in H15. destruct H15 as [[[Hz Ha] Hz2] Ha2].
            apply eq1_iff in Hz, Ha2; apply eq5_iff in Ha; apply eq2_iff in Hz2; subst.
            cbn [c1_mOut c1_tl]. split; [reflexivity|].
            exists (encDig8 3 (encSide (decTok 2 1 k2 tl2))). split.
            * unfold encDig8. rewrite encSide_decTok. cbn [encSide]. rewrite repBlk_1. reflexivity.
            * rewrite encSide_pushDig8. apply mw_dig8_34. }
      destruct (eq1 z && eq4 a) eqn:H14.
      { apply andb_true_iff in H14 as [Hz Ha]. apply eq1_iff in Hz; apply eq4_iff in Ha; subst.
        destruct (addCarry1Go ts false 0) as [[] mOut rtl] eqn:Hrec; [|discriminate].
        destruct (IH false 0 ltac:(rewrite Hrec; reflexivity)) as [_ [x [Hx Hmw]]].
        rewrite Hrec in Hx, Hmw. cbn [c1_mOut c1_tl] in Hx, Hmw |- *.
        rewrite repBlk_0 in Hx.
        split; [reflexivity|]. exists (repBlk 1 4 (k + 1) (encSide ts)). split; [reflexivity|].
        rewrite Hx, encSide_coalBr, encSide_push11Count. apply mw_dig2_10_rep, Hmw. }
      destruct (eq1 z && eq7 a) eqn:H17.
      { apply andb_true_iff in H17 as [Hz Ha]. apply eq1_iff in Hz; apply eq7_iff in Ha; subst.
        destruct (addCarry1Go ts false 0) as [[] mOut rtl] eqn:Hrec; [|discriminate].
        destruct (IH false 0 ltac:(rewrite Hrec; reflexivity)) as [_ [x [Hx Hmw]]].
        rewrite Hrec in Hx, Hmw. cbn [c1_mOut c1_tl] in Hx, Hmw |- *.
        rewrite repBlk_0 in Hx.
        split; [reflexivity|]. exists (repBlk 1 7 (k + 1) (encSide ts)). split; [reflexivity|].
        rewrite Hx, encSide_coalBr, encSide_push11Count. apply mw_dig4_30_rep, Hmw. }
      destruct (eq1 z && (a =? 10)) eqn:H110; [|discriminate].
      apply andb_true_iff in H110 as [Hz Ha]. apply eq1_iff in Hz; apply N.eqb_eq in Ha; subst.
      destruct (addCarry1Go ts false 0) as [[] mOut rtl] eqn:Hrec; [|discriminate].
      destruct (IH false 0 ltac:(rewrite Hrec; reflexivity)) as [_ [x [Hx Hmw]]].
      rewrite Hrec in Hx, Hmw. cbn [c1_mOut c1_tl] in Hx, Hmw |- *.
      rewrite repBlk_0 in Hx.
      split; [reflexivity|]. exists (repBlk 1 10 (k + 1) (encSide ts)). split; [reflexivity|].
      rewrite Hx, encSide_coalBr, encSide_push11Count. apply mw_dig8_70_rep, Hmw.
  - destruct atDig; [discriminate|].
    cbn [c1_mOut c1_tl]. split; [discriminate|].
    exists (encDig2 0 (encSide (unfoldWLRest km ts))). split.
    + rewrite encSide_wL_unfold, <- repBlk_add. reflexivity.
    + rewrite encSide_pushDig2. apply mw_dig2_01.
Qed.

Lemma addCarry1_sound ts :
  (addCarry1 ts).(cr_used) <= 1 /\
  (0 < (addCarry1 ts).(cr_used) ->
   MultiWaveRel (addCarry1 ts).(cr_used) (encSide ts) (encSide (addCarry1 ts).(cr_tl))).
Proof.
  unfold addCarry1.
  destruct (addCarry1Go ts true 0) as [[] mOut rtl] eqn:Hrec; [| cbn; split; lia].
  destruct (addCarry1Go_sound ts true 0 ltac:(rewrite Hrec; reflexivity)) as [Hm0 [x [Hx Hmw]]].
  rewrite Hrec in Hm0, Hx, Hmw. cbn [c1_mOut c1_tl] in Hm0, Hx, Hmw.
  rewrite (Hm0 eq_refl), !repBlk_0 in Hx. subst x.
  cbn [cr_used cr_tl]. split; [lia | intros _; exact Hmw].
Qed.

Lemma addCarryBits_sound b : forall skip c K ts,
  (skip = 0 -> c <= 1 /\ K = bitsVal b + c) ->
  (skip = 1 -> 4 <= c + 2 * bitsVal b /\ c <= 5 /\ K = (c + 2 * bitsVal b) / 4) ->
  (skip = 2 -> 8 <= c + 2 * bitsVal b /\ c <= 9 /\ K = (c + 2 * bitsVal b) / 8) ->
  (skip = 3 -> 8 <= c + 4 * bitsVal b /\ c <= 11 /\ K = (c + 4 * bitsVal b) / 8) ->
  skip <= 3 ->
  (addCarryBits b skip c K ts).(cr_used) <= K /\
  (0 < (addCarryBits b skip c K ts).(cr_used) ->
   MultiWaveRel (addCarryBits b skip c K ts).(cr_used) (encSide ts) (encSide (addCarryBits b skip c K ts).(cr_tl))).
Proof.
  induction b as [|b0 bt IH]; intros skip c K ts H0 H1 H2 H3 Hsk; cbn [addCarryBits bitsVal] in *.
  - destruct (eq0_spec c) as [->|Hc].
    + cbn. split; lia.
    + assert (HK1 : K = 1).
      { assert (skip = 0 \/ skip = 1 \/ skip = 2 \/ skip = 3) as [->|[->|[->| ->]]] by lia.
        - specialize (H0 eq_refl); lia.
        - specialize (H1 eq_refl); nlia.
        - specialize (H2 eq_refl); nlia.
        - specialize (H3 eq_refl); nlia. }
      subst K. apply addCarry1_sound.
  - pose proof (bitToN_le b0) as Hb0.
    destruct (eq0_spec skip) as [->|Hs0].
    + destruct (H0 eq_refl) as [Hc HK].
      destruct (eq0_spec K) as [->|HK0]; [cbn; split; lia|].
      destruct (eq1_spec K) as [->|HK1]; [apply addCarry1_sound|].
      destruct ts as [|z a k tl| | |]; try (cbn; split; lia).
      destruct ((eq4 z && eq1 a) || (eq1 z && eq4 a)) eqn:Hr2.
      * set (st := if eq4 z then 0 else 1).
        set (tail := decTok z a k tl).
        assert (Hst : st <= 1) by (unfold st; destruct (eq4 z); lia).
        assert (Henc : encSide (SBr z a k tl) = encDig2 st (encSide tail)).
        { unfold tail, st, encDig2. rewrite <- encSide_decTok.
          rewrite orb_true_iff, !andb_true_iff in Hr2.
          destruct Hr2 as [[Hz Ha]|[Hz Ha]];
            [apply eq4_iff in Hz; apply eq1_iff in Ha | apply eq1_iff in Hz; apply eq4_iff in Ha];
            subst; reflexivity. }
        set (tot := st + K). set (cw := tot / 2).
        pose proof (popRun11L_enc tail 0) as Hpenc.
        destruct (popRun11L tail 0) as [m ptl] eqn:Hp.
        cbn [r11_cnt r11_tl] in Hpenc. rewrite repBlk_0 in Hpenc.
        set (q := (st + bitToN b0 + c) / 2).
        destruct (IH 0 q cw ptl ltac:(intro; split; unfold q, cw, tot; nlia)
                    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as [Hcu_le Hcu_pos].
        destruct (addCarryBits bt 0 q cw ptl) as [cu rtl] eqn:Hrec.
        cbn [cr_used cr_tl] in Hcu_le, Hcu_pos.
        destruct (eq0_spec cu) as [->|Hcu].
        -- destruct (eq0_spec st) as [Hst0|Hst1].
           ++ cbn [cr_used cr_tl]. split; [lia|]. intros _.
              rewrite Henc, Hst0, encSide_pushDig2. apply mw_dig2_01.
           ++ cbn [cr_used cr_tl]. split; lia.
        -- destruct cu as [|cup]; [lia|].
           set (cu := Npos cup) in *.
           specialize (Hcu_pos ltac:(lia)).
           set (used := if (cu =? cw) then K else 2 * cu + (1 - st)).
           set (nst := if (cu =? cw) then tot mod 2 else 1).
           assert (Hu_le : used <= K) by (unfold used; destruct (N.eqb_spec cu cw); unfold cw, tot in *; nlia).
           assert (Hnst_le : nst <= 1) by (unfold nst; destruct (N.eqb_spec cu cw); nlia).
           assert (Hu_eq : used = (2 - st) + 2 * (cu - 1) + nst) by (unfold used, nst; destruct (N.eqb_spec cu cw); unfold cw, tot in *; nlia).
           cbn [cr_used cr_tl]. split; [exact Hu_le|]. intros _.
           rewrite Henc, Hpenc, encSide_pushDig2, encSide_push11Count, Hu_eq.
           apply mw_rad2_full; [exact Hst | exact Hnst_le |].
           apply (multiWave_cast (u1 := cu)); [lia | exact Hcu_pos].
      * destruct ((eq7 z && eq1 a) || (eq4 z && eq4 a) || (eq1 z && eq7 a)) eqn:Hr4.
        -- set (st := if eq7 z then 0 else if eq4 z then 2 else 3).
           set (tail := decTok z a k tl).
           assert (Hst : st <= 3) by (unfold st; destruct (eq7 z), (eq4 z); lia).
           assert (Henc : encSide (SBr z a k tl) = encDig4 st (encSide tail)).
           { unfold tail, st, encDig4. rewrite <- encSide_decTok.
             rewrite !orb_true_iff, !andb_true_iff in Hr4.
             destruct Hr4 as [[[Hz Ha]|[Hz Ha]]|[Hz Ha]];
               [apply eq7_iff in Hz; apply eq1_iff in Ha
               | apply eq4_iff in Hz, Ha
               | apply eq1_iff in Hz; apply eq7_iff in Ha]; subst; reflexivity. }
           set (tot := st + K). set (cw := tot / 4).
           destruct (eq0_spec cw) as [Hcw0|Hcw].
           ++ cbn [cr_used cr_tl]. split; [lia|]. intros _.
              rewrite Henc, encSide_pushDig4.
              apply (multiWave_cast (u1 := tot - st)); [unfold tot; lia|].
              apply mw_rad4_noCarry; unfold cw, tot in *; nlia.
           ++ pose proof (popRun11L_enc tail 0) as Hpenc.
              destruct (popRun11L tail 0) as [m ptl] eqn:Hp.
              cbn [r11_cnt r11_tl] in Hpenc. rewrite repBlk_0 in Hpenc.
              destruct (IH 1 (st + bitToN b0 + c) cw ptl
                          ltac:(lia) ltac:(intro; unfold cw, tot in *; nlia)
                          ltac:(lia) ltac:(lia) ltac:(lia)) as [Hcu_le Hcu_pos].
              destruct (addCarryBits bt 1 (st + bitToN b0 + c) cw ptl) as [cu rtl] eqn:Hrec.
              cbn [cr_used cr_tl] in Hcu_le, Hcu_pos.
              destruct (eq0_spec cu) as [->|Hcu].
              ** destruct (eq3_spec st) as [Hst3|Hst3]; [cbn; split; lia|].
                 cbn [cr_used cr_tl]. split; [unfold cw, tot in *; nlia|]. intros _.
                 rewrite Henc, encSide_pushDig4. apply mw_rad4_noCarry; lia.
              ** destruct cu as [|cup]; [lia|].
                 set (cu := Npos cup) in *.
                 specialize (Hcu_pos ltac:(lia)).
                 set (used := if (cu =? cw) then K else 4 * cu + (3 - st)).
                 set (nst := if (cu =? cw) then tot mod 4 else 3).
                 assert (Hu_le : used <= K) by (unfold used; destruct (N.eqb_spec cu cw); unfold cw, tot in *; nlia).
                 assert (Hnst_le : nst <= 3) by (unfold nst; destruct (N.eqb_spec cu cw); nlia).
                 assert (Hu_eq : used = (4 - st) + 4 * (cu - 1) + nst) by (unfold used, nst; destruct (N.eqb_spec cu cw); unfold cw, tot in *; nlia).
                 cbn [cr_used cr_tl]. split; [exact Hu_le|]. intros _.
                 rewrite Henc, Hpenc, encSide_pushDig4, encSide_push11Count, Hu_eq.
                 apply mw_rad4_full; [exact Hst | exact Hnst_le |].
                 apply (multiWave_cast (u1 := cu)); [lia | exact Hcu_pos].
        -- destruct (((z =? 10) && eq1 a) || (eq7 z && eq4 a) || (eq4 z && eq7 a) || (eq1 z && (a =? 10))) eqn:Hr8.
           ++ set (st := if (z =? 10) then 0 else if eq7 z then 4 else if eq4 z then 6 else 7).
              set (tail := decTok z a k tl).
              assert (Hst : st <= 7) by (unfold st; destruct (z =? 10), (eq7 z), (eq4 z); lia).
              assert (Henc : encSide (SBr z a k tl) = encDig8 st (encSide tail)).
              { unfold tail, st, encDig8. rewrite <- encSide_decTok.
                rewrite !orb_true_iff, !andb_true_iff in Hr8.
                destruct Hr8 as [[[[Hz Ha]|[Hz Ha]]|[Hz Ha]]|[Hz Ha]];
                  [apply N.eqb_eq in Hz; apply eq1_iff in Ha
                  | apply eq7_iff in Hz; apply eq4_iff in Ha
                  | apply eq4_iff in Hz; apply eq7_iff in Ha
                  | apply eq1_iff in Hz; apply N.eqb_eq in Ha]; subst; reflexivity. }
              set (tot := st + K). set (cw := tot / 8).
              destruct (eq0_spec cw) as [Hcw0|Hcw].
              ** cbn [cr_used cr_tl]. split; [lia|]. intros _.
                 rewrite Henc, encSide_pushDig8.
                 apply (multiWave_cast (u1 := tot - st)); [unfold tot; lia|].
                 apply mw_rad8_noCarry; unfold cw, tot in *; nlia.
              ** pose proof (popRun11L_enc tail 0) as Hpenc.
                 destruct (popRun11L tail 0) as [m ptl] eqn:Hp.
                 cbn [r11_cnt r11_tl] in Hpenc. rewrite repBlk_0 in Hpenc.
                 destruct (IH 2 (st + bitToN b0 + c) cw ptl
                             ltac:(lia) ltac:(lia) ltac:(intro; unfold cw, tot in *; nlia)
                             ltac:(lia) ltac:(lia)) as [Hcu_le Hcu_pos].
                 destruct (addCarryBits bt 2 (st + bitToN b0 + c) cw ptl) as [cu rtl] eqn:Hrec.
                 cbn [cr_used cr_tl] in Hcu_le, Hcu_pos.
                 destruct (eq0_spec cu) as [->|Hcu].
                 --- destruct (eq7_spec st) as [Hst7|Hst7]; [cbn; split; lia|].
                     cbn [cr_used cr_tl]. split; [unfold cw, tot in *; nlia|]. intros _.
                     rewrite Henc, encSide_pushDig8. apply mw_rad8_noCarry; lia.
                 --- destruct cu as [|cup]; [lia|].
                     set (cu := Npos cup) in *.
                     specialize (Hcu_pos ltac:(lia)).
                     set (used := if (cu =? cw) then K else 8 * cu + (7 - st)).
                     set (nst := if (cu =? cw) then tot mod 8 else 7).
                     assert (Hu_le : used <= K) by (unfold used; destruct (N.eqb_spec cu cw); unfold cw, tot in *; nlia).
                     assert (Hnst_le : nst <= 7) by (unfold nst; destruct (N.eqb_spec cu cw); nlia).
                     assert (Hu_eq : used = (8 - st) + 8 * (cu - 1) + nst) by (unfold used, nst; destruct (N.eqb_spec cu cw); unfold cw, tot in *; nlia).
                     cbn [cr_used cr_tl]. split; [exact Hu_le|]. intros _.
                     rewrite Henc, Hpenc, encSide_pushDig8, encSide_push11Count, Hu_eq.
                     apply mw_rad8_full; [exact Hst | exact Hnst_le |].
                     apply (multiWave_cast (u1 := cu)); [lia | exact Hcu_pos].
           ++ destruct (eq0 k && ((eq1 z && eq2 a) || (eq4 z && eq2 a) || (eq1 z && eq5 a))) eqn:Hd2; [|cbn; split; lia].
              apply andb_true_iff in Hd2 as [Hk _]. apply eq0_iff in Hk; subst k.
              destruct tl as [|z2 a2 k2 tl2| | |]; try (cbn; split; lia).
              destruct (eq1 z && eq2 a && eq2 z2 && eq1 a2) eqn:H24.
              ** rewrite !andb_true_iff in H24. destruct H24 as [[[Hz Ha] Hz2] Ha2].
                 apply eq1_iff in Hz, Ha2; apply eq2_iff in Ha, Hz2; subst z a z2 a2.
                 set (tail := decTok 2 1 k2 tl2).
                 assert (Henc : encSide (SBr 1 2 0 (SBr 2 1 k2 tl2)) = encDig4 1 (encSide tail)).
                 { unfold tail, encDig4. rewrite encSide_decTok. cbn [encSide]. rewrite repBlk_1. reflexivity. }
                 set (tot := 1 + K). set (cw := tot / 4).
                 destruct (eq0_spec cw) as [Hcw0|Hcw].
                 --- cbn [cr_used cr_tl]. split; [lia|]. intros _.
                     rewrite Henc, encSide_pushDig4.
                     apply (multiWave_cast (u1 := tot - 1)); [unfold tot; lia|].
                     apply mw_rad4_noCarry; unfold cw, tot in *; nlia.
                 --- pose proof (popRun11L_enc tail 0) as Hpenc.
                     destruct (popRun11L tail 0) as [m ptl] eqn:Hp.
                     cbn [r11_cnt r11_tl] in Hpenc. rewrite repBlk_0 in Hpenc.
                     destruct (IH 1 (1 + bitToN b0 + c) cw ptl
                                 ltac:(lia) ltac:(intro; unfold cw, tot in *; nlia)
                                 ltac:(lia) ltac:(lia) ltac:(lia)) as [Hcu_le Hcu_pos].
                     destruct (addCarryBits bt 1 (1 + bitToN b0 + c) cw ptl) as [cu rtl] eqn:Hrec.
                     cbn [cr_used cr_tl] in Hcu_le, Hcu_pos.
                     destruct (eq0_spec cu) as [->|Hcu].
                     +++ cbn [cr_used cr_tl]. split; [lia|]. intros _.
                         rewrite Henc, encSide_pushDig4. apply (mw_rad4_noCarry (st:=1) (nst:=3)); lia.
                     +++ destruct cu as [|cup]; [lia|].
                         set (cu := Npos cup) in *.
                         specialize (Hcu_pos ltac:(lia)).
                         set (used := if (cu =? cw) then K else 4 * cu + 2).
                         set (nst := if (cu =? cw) then tot mod 4 else 3).
                         assert (Hu_le : used <= K) by (unfold used; destruct (N.eqb_spec cu cw); unfold cw, tot in *; nlia).
                         assert (Hnst_le : nst <= 3) by (unfold nst; destruct (N.eqb_spec cu cw); nlia).
                         assert (Hu_eq : used = (4 - 1) + 4 * (cu - 1) + nst) by (unfold used, nst; destruct (N.eqb_spec cu cw); unfold cw, tot in *; nlia).
                         cbn [cr_used cr_tl]. split; [exact Hu_le|]. intros _.
                         rewrite Henc, Hpenc, encSide_pushDig4, encSide_push11Count, Hu_eq.
                         apply mw_rad4_full; [lia | exact Hnst_le |].
                         apply (multiWave_cast (u1 := cu)); [lia | exact Hcu_pos].
              ** destruct ((eq1 z && eq2 a && ((eq5 z2 && eq1 a2) || (eq2 z2 && eq4 a2))) ||
                           (eq4 z && eq2 a && eq2 z2 && eq1 a2) ||
                           (eq1 z && eq5 a && eq2 z2 && eq1 a2)) eqn:H28; [|cbn; split; lia].
                 set (st := if eq1 z && eq2 a && eq5 z2 then 1 else if eq4 z then 2 else if eq1 z && eq5 a then 3 else 5).
                 set (tail := decTok z2 a2 k2 tl2).
                 assert (Hst : st < 7) by (unfold st; destruct (eq1 z && eq2 a && eq5 z2), (eq4 z), (eq1 z && eq5 a); lia).
                 assert (Henc : encSide (SBr z a 0 (SBr z2 a2 k2 tl2)) = encDig8 st (encSide tail)).
                 { unfold tail, st, encDig8.
                   repeat (rewrite orb_true_iff in H28 || rewrite andb_true_iff in H28).
                   destruct H28 as [[[[Hz Ha] [[Hz2 Ha2]|[Hz2 Ha2]]] | [[[Hz Ha] Hz2] Ha2]] | [[[Hz Ha] Hz2] Ha2]];
                     [apply eq1_iff in Hz, Ha2; apply eq2_iff in Ha; apply eq5_iff in Hz2
                     | apply eq1_iff in Hz; apply eq2_iff in Ha, Hz2; apply eq4_iff in Ha2
                     | apply eq4_iff in Hz; apply eq2_iff in Ha, Hz2; apply eq1_iff in Ha2
                     | apply eq1_iff in Hz, Ha2; apply eq5_iff in Ha; apply eq2_iff in Hz2]; subst;
                     rewrite encSide_decTok; cbn [encSide]; rewrite repBlk_1; reflexivity. }
                 set (tot := st + K). set (cw := tot / 8).
                 destruct (eq0_spec cw) as [Hcw0|Hcw].
                 --- cbn [cr_used cr_tl]. split; [lia|]. intros _.
                     rewrite Henc, encSide_pushDig8.
                     apply (multiWave_cast (u1 := tot - st)); [unfold tot; lia|].
                     apply mw_rad8_noCarry; unfold cw, tot in *; nlia.
                 --- pose proof (popRun11L_enc tail 0) as Hpenc.
                     destruct (popRun11L tail 0) as [m ptl] eqn:Hp.
                     cbn [r11_cnt r11_tl] in Hpenc. rewrite repBlk_0 in Hpenc.
                     destruct (IH 2 (st + bitToN b0 + c) cw ptl
                                 ltac:(lia) ltac:(lia) ltac:(intro; unfold cw, tot in *; nlia)
                                 ltac:(lia) ltac:(lia)) as [Hcu_le Hcu_pos].
                     destruct (addCarryBits bt 2 (st + bitToN b0 + c) cw ptl) as [cu rtl] eqn:Hrec.
                     cbn [cr_used cr_tl] in Hcu_le, Hcu_pos.
                     destruct (eq0_spec cu) as [->|Hcu].
                     +++ cbn [cr_used cr_tl]. split; [unfold cw, tot in *; nlia|]. intros _.
                         rewrite Henc, encSide_pushDig8. apply mw_rad8_noCarry; lia.
                     +++ destruct cu as [|cup]; [lia|].
                         set (cu := Npos cup) in *.
                         specialize (Hcu_pos ltac:(lia)).
                         set (used := if (cu =? cw) then K else 8 * cu + (7 - st)).
                         set (nst := if (cu =? cw) then tot mod 8 else 7).
                         assert (Hu_le : used <= K) by (unfold used; destruct (N.eqb_spec cu cw); unfold cw, tot in *; nlia).
                         assert (Hnst_le : nst <= 7) by (unfold nst; destruct (N.eqb_spec cu cw); nlia).
                         assert (Hu_eq : used = (8 - st) + 8 * (cu - 1) + nst) by (unfold used, nst; destruct (N.eqb_spec cu cw); unfold cw, tot in *; nlia).
                         cbn [cr_used cr_tl]. split; [exact Hu_le|]. intros _.
                         rewrite Henc, Hpenc, encSide_pushDig8, encSide_push11Count, Hu_eq.
                         apply mw_rad8_full; [lia | exact Hnst_le |].
                         apply (multiWave_cast (u1 := cu)); [lia | exact Hcu_pos].
    + destruct (eq1_spec skip) as [->|Hs1].
      * destruct (H1 eq_refl) as [Hge [Hle HK]].
        apply IH; [intro; nlia | lia | lia | lia | lia].
      * destruct (eq2_spec skip) as [->|Hs2].
        -- destruct (H2 eq_refl) as [Hge [Hle HK]].
           apply IH; [lia | lia | lia | intro; nlia | lia].
        -- destruct (eq3_spec skip) as [->|Hs3]; [|lia].
           destruct (H3 eq_refl) as [Hge [Hle HK]].
           apply IH; [intro; nlia | lia | lia | lia | lia].
Qed.

Lemma parseM4R_some Rtl km Rrest :
  parseM4R Rtl = M4RSome km Rrest ->
  Rtl = SBr 0 0 0 (SBr 2 5 0 (SBr 0 0 0 (SWR km Rrest))).
Proof.
  destruct Rtl as [|z1 a1 k1 s1| | |]; try discriminate.
  destruct s1 as [|z2 a2 k2 s2| | |]; try discriminate.
  destruct s2 as [|z3 a3 k3 s3| | |]; try discriminate.
  destruct s3 as [| | |km' Rrest'|]; cbn [parseM4R]; try discriminate.
  destruct (eq0 z1 && eq0 a1 && eq0 k1 && eq2 z2 && eq5 a2 && eq0 k2 && eq0 z3 && eq0 a3 && eq0 k3) eqn:Hc; [|discriminate].
  intro H; inversion H; subst.
  rewrite !andb_true_iff in Hc.
  destruct Hc as [[[[[[[[Hz1 Ha1] Hk1] Hz2] Ha2] Hk2] Hz3] Ha3] Hk3].
  apply eq0_iff in Hz1, Ha1, Hk1, Hk2, Hz3, Ha3, Hk3. apply eq2_iff in Hz2. apply eq5_iff in Ha2.
  subst; reflexivity.
Qed.

Lemma parseM4L_some Ls al m4 Lrest :
  parseM4L Ls = M4LSome al m4 Lrest ->
  Ls = SBr 0 1 0 (SBr 1 1 0 (SBr 1 4 0 (SBr 1 1 1 (SBr 1 4 0 (SBr 1 1 0 (SBr 4 al m4 Lrest)))))).
Proof.
  destruct Ls as [|z1 a1 k1 s1| | |]; try discriminate.
  destruct s1 as [|z2 a2 k2 s2| | |]; try discriminate.
  destruct s2 as [|z3 a3 k3 s3| | |]; try discriminate.
  destruct s3 as [|z4 a4 k4 s4| | |]; try discriminate.
  destruct s4 as [|z5 a5 k5 s5| | |]; try discriminate.
  destruct s5 as [|z6 a6 k6 s6| | |]; try discriminate.
  destruct s6 as [|z7 al' m4' Lrest'| | |]; cbn [parseM4L]; try discriminate.
  destruct (eq0 z1 && eq1 a1 && eq0 k1 && eq1 z2 && eq1 a2 && eq0 k2 &&
            eq1 z3 && eq4 a3 && eq0 k3 && eq1 z4 && eq1 a4 && eq1 k4 &&
            eq1 z5 && eq4 a5 && eq0 k5 && eq1 z6 && eq1 a6 && eq0 k6 && eq4 z7) eqn:Hc; [|discriminate].
  intro H; inversion H; subst.
  rewrite !andb_true_iff in Hc.
  destruct Hc as [[[[[[[[[[[[[[[[[[Hz1 Ha1] Hk1] Hz2] Ha2] Hk2] Hz3] Ha3] Hk3] Hz4] Ha4] Hk4] Hz5] Ha5] Hk5] Hz6] Ha6] Hk6] Hz7].
  apply eq0_iff in Hz1, Hk1, Hk2, Hk3, Hk5, Hk6.
  apply eq1_iff in Ha1, Hz2, Ha2, Hz3, Hz4, Ha4, Hk4, Hz5, Hz6, Ha6.
  apply eq4_iff in Ha3, Ha5, Hz7. subst; reflexivity.
Qed.


(* ========================================================================== *)
(* Section 1: Boolean-Gated Reachability & encOnto Helpers                    *)
(* ========================================================================== *)

Definition relByBool (strict : bool) (c1 c2 : Q * tape) : Prop :=
  if strict then c1 -[ tm_mir ]->+ c2 else c1 -[ tm_mir ]->* c2.

Lemma relByBool_refl (c : Q * tape) : relByBool false c c.
Proof. apply evstep_refl. Qed.

Lemma relByBool_of_plus b c1 c2 :
  c1 -[ tm_mir ]->+ c2 -> relByBool b c1 c2.
Proof. destruct b; cbn; [exact id | apply p_to_s]. Qed.

Lemma relByBool_to_s b c1 c2 :
  relByBool b c1 c2 -> c1 -[ tm_mir ]->* c2.
Proof. destruct b; cbn; [apply p_to_s | exact id]. Qed.

Lemma relByBool_chain mv0 mv1 mv2 c0 c1 c2 :
  (mv0 = true -> mv1 = true) ->
  (mv1 = true -> mv2 = true) ->
  relByBool (negb mv0 && mv1) c0 c1 ->
  relByBool (negb mv1 && mv2) c1 c2 ->
  (mv0 = true -> mv2 = true) /\ relByBool (negb mv0 && mv2) c0 c2.
Proof.
  intros H01 H12 Hr1 Hr2.
  split; [intro H; exact (H12 (H01 H))|].
  destruct mv0, mv1, mv2; cbn in *;
    try (eapply ss_trans; [exact Hr1 | exact Hr2]);
    try (eapply sp_trans; [exact Hr1 | exact Hr2]);
    try (eapply ps_trans; [exact Hr1 | exact Hr2]);
    try (exfalso; discriminate (H12 eq_refl));
    try (exfalso; discriminate (H01 eq_refl)).
Qed.

Lemma ValidOut_prepend_s bs mid out :
  encodeBase bs -[ tm_mir ]->* encodeBase mid ->
  ValidOut mid out ->
  ValidOut bs out.
Proof. intros H1 H2. unfold ValidOut in *. eapply sp_trans; [exact H1 | exact H2]. Qed.

Lemma ValidOut_prepend_p bs mid out :
  encodeBase bs -[ tm_mir ]->+ encodeBase mid ->
  ValidOut mid out ->
  ValidOut bs out.
Proof. intros H1 H2. unfold ValidOut in *. eapply ptrans; [exact H1 | exact H2]. Qed.

Fixpoint encOnto (s : Stack) (rb : side) : side :=
  match s with
  | SNil => rb
  | SBr z a k ts => repBlk z a (k + 1) (encOnto ts rb)
  | SWL k ts => repWord wLWord (k + 1) (encOnto ts rb)
  | SWR k ts => repWord wRWord (k + 1) (encOnto ts rb)
  | SFCR fc => encFCROnto fc rb
  end.

Lemma encOnto_const s : encOnto s (const S0) = encSide s.
Proof.
  induction s; cbn [encOnto encSide]; try rewrite IHs; reflexivity.
Qed.

Lemma encOnto_coalBr z a km ts rb :
  encOnto (coalBr z a km ts) rb = repBlk z a (km + 1) (encOnto ts rb).
Proof.
  destruct ts; try reflexivity.
  cbn [coalBr]. destruct (N.eqb_spec z z0), (N.eqb_spec a a0); subst; cbn; try reflexivity.
  replace (k + km + 1 + 1) with ((km + 1) + (k + 1)) by lia.
  apply repBlk_add.
Qed.

Lemma encOnto_decTok z a k ts rb :
  encBlk z a (encOnto (decTok z a k ts) rb) = encOnto (SBr z a k ts) rb.
Proof.
  unfold decTok. destruct (eq0_spec k) as [->|Hne]; cbn [encOnto].
  - reflexivity.
  - replace (k - 1 + 1) with k by lia. rewrite repBlk_add1. reflexivity.
Qed.

Lemma hasBrHead_coalBr z a km ts : hasBrHead (coalBr z a km ts) = true.
Proof.
  destruct ts; cbn [coalBr hasBrHead]; try reflexivity.
  destruct ((z =? z0) && (a =? a0)); reflexivity.
Qed.

Lemma repBlk_2 z a s : repBlk z a 2 s = encBlk z a (encBlk z a s).
Proof. reflexivity. Qed.
Lemma repBlk_3 z a s : repBlk z a 3 s = encBlk z a (encBlk z a (encBlk z a s)).
Proof. reflexivity. Qed.
Lemma repWord_2_list w s : repWord w 2 s = w *> (w *> s).
Proof. reflexivity. Qed.
Lemma repWord_3_list w s : repWord w 3 s = w *> (w *> (w *> s)).
Proof. reflexivity. Qed.

(* Strict-progress (+) variants of loop lemmas for k + 1 iterations *)

Lemma el34_02_loop_plus k l0 rb :
  cfgEL 3 4 l0 (repBlk 0 2 (k + 1) rb) -[ tm_mir ]->+
  cfgEL 3 4 (repBlk 1 1 (k + 1) l0) rb.
Proof.
  rewrite !repBlk_add1, <- (repBlk_comm1 1 1).
  eapply ps_trans; [apply (odom_ret_0 0) | apply el34_02_loop].
Qed.

Lemma el37_05_loop_plus k l0 rb :
  cfgEL 3 7 l0 (repBlk 0 5 (k + 1) rb) -[ tm_mir ]->+
  cfgEL 3 7 (repBlk 4 1 (k + 1) l0) rb.
Proof.
  rewrite !repBlk_add1, <- (repBlk_comm1 4 1).
  eapply ps_trans; [apply (odom_ret_1 3) | apply el37_05_loop].
Qed.

Lemma el310_08_loop_plus k l0 rb :
  cfgEL 3 10 l0 (repBlk 0 8 (k + 1) rb) -[ tm_mir ]->+
  cfgEL 3 10 (repBlk 7 1 (k + 1) l0) rb.
Proof.
  rewrite !repBlk_add1, <- (repBlk_comm1 7 1).
  eapply ps_trans; [apply (odom_ret_2 6) | apply el310_08_loop].
Qed.

Lemma el35_23_loop_plus k l0 rb :
  cfgEL 3 5 l0 (repBlk 2 3 (k + 1) rb) -[ tm_mir ]->+
  cfgEL 3 5 (repBlk 1 4 (k + 1) l0) rb.
Proof.
  rewrite !repBlk_add1, <- (repBlk_comm1 1 4).
  eapply ps_trans; [apply (el35_step 3) | apply el35_23_loop].
Qed.

(* ========================================================================== *)
(* Section 2: sweepE, tryExitSweepE, stepELCore                               *)
(* ========================================================================== *)

Lemma sweepE_onto_sound rb Rs : forall st Ls mv,
  st <= 4 ->
  (sweepE Rs st Ls mv).(swe_st) <= 4 /\
  (mv = true -> (sweepE Rs st Ls mv).(swe_moved) = true) /\
  relByBool (negb mv && (sweepE Rs st Ls mv).(swe_moved))
    (cfgEL 3 (sweepRM1 st) (encSide Ls) (encOnto Rs rb))
    (cfgEL 3 (sweepRM1 (sweepE Rs st Ls mv).(swe_st))
       (encSide (sweepE Rs st Ls mv).(swe_L)) (encOnto (sweepE Rs st Ls mv).(swe_R) rb)).
Proof.
  induction Rs as [|zr ar k Rt IH|km Rt _|km Rt _|fc]; intros st Ls mv Hst;
    cbn [sweepE]; try (cbn; split; [exact Hst|]; split; [exact id|]; destruct mv; apply evstep_refl).
  destruct (eq0_spec st) as [->|Hs0].
  - destruct (eq0 zr && eq2 ar) eqn:H02.
    + apply andb_true_iff in H02 as [Hz Ha]; apply eq0_iff in Hz; apply eq2_iff in Ha; subst.
      destruct (IH 0 (pushBrL 1 1 k Ls) true ltac:(lia)) as [Hst' [Hmv Hr]].
      split; [exact Hst'|]. split; [intros _; exact (Hmv eq_refl)|].
      apply relByBool_of_plus.
      eapply ps_trans; [| exact (relByBool_to_s _ _ _ Hr)].
      cbn [sweepRM1 encOnto]. rewrite encSide_pushBrL. apply el34_02_loop_plus.
    + destruct (eq0 zr && eq5 ar) eqn:H05.
      * apply andb_true_iff in H05 as [Hz Ha]; apply eq0_iff in Hz; apply eq5_iff in Ha; subst.
        destruct (IH 1 (pushBrLOpt 4 1 k (pushBrL 1 1 0 Ls)) true ltac:(lia)) as [Hst' [Hmv Hr]].
        split; [exact Hst'|]. split; [intros _; exact (Hmv eq_refl)|].
        apply relByBool_of_plus.
        eapply ps_trans; [| exact (relByBool_to_s _ _ _ Hr)].
        cbn [sweepRM1 encOnto]. rewrite encSide_pushBrLOpt, encSide_pushBrL, repBlk_1, repBlk_add1.
        eapply ps_trans; [apply (odom_ret_0 3) | apply el37_05_loop].
      * destruct (eq0 zr && eq8 ar) eqn:H08.
        -- apply andb_true_iff in H08 as [Hz Ha]; apply eq0_iff in Hz; apply eq8_iff in Ha; subst.
           destruct (IH 2 (pushBrLOpt 7 1 k (pushBrL 1 1 0 Ls)) true ltac:(lia)) as [Hst' [Hmv Hr]].
           split; [exact Hst'|]. split; [intros _; exact (Hmv eq_refl)|].
           apply relByBool_of_plus.
           eapply ps_trans; [| exact (relByBool_to_s _ _ _ Hr)].
           cbn [sweepRM1 encOnto]. rewrite encSide_pushBrLOpt, encSide_pushBrL, repBlk_1, repBlk_add1.
           eapply ps_trans; [apply (odom_ret_0 6) | apply el310_08_loop].
        -- destruct (eq0 zr && eq3 ar) eqn:H03.
           ++ apply andb_true_iff in H03 as [Hz Ha]; apply eq0_iff in Hz; apply eq3_iff in Ha; subst.
              destruct (eq0_spec k) as [->|Hk0].
              ** destruct (IH 3 (pushBrL 1 1 0 Ls) true ltac:(lia)) as [Hst' [Hmv Hr]].
                 split; [exact Hst'|]. split; [intros _; exact (Hmv eq_refl)|].
                 apply relByBool_of_plus.
                 eapply ps_trans; [| exact (relByBool_to_s _ _ _ Hr)].
                 cbn [sweepRM1 encOnto]. rewrite encSide_pushBrL, !repBlk_1. apply (odom_ret_0 1).
              ** cbn [swe_st swe_L swe_R swe_moved sweepRM1 encOnto].
                 split; [lia|]. split; [reflexivity|].
                 apply relByBool_of_plus.
                 rewrite encSide_pushBrL, repBlk_1, repBlk_add1.
                 replace (k - 1 + 1) with k by lia. apply (odom_ret_0 1).
           ++ cbn; split; [lia|]; split; [exact id|]; destruct mv; apply evstep_refl.
  - destruct (eq1_spec st) as [->|Hs1].
    + destruct (eq0 zr && eq5 ar) eqn:H05.
      * apply andb_true_iff in H05 as [Hz Ha]; apply eq0_iff in Hz; apply eq5_iff in Ha; subst.
        destruct (IH 1 (pushBrL 4 1 k Ls) true ltac:(lia)) as [Hst' [Hmv Hr]].
        split; [exact Hst'|]. split; [intros _; exact (Hmv eq_refl)|].
        apply relByBool_of_plus.
        eapply ps_trans; [| exact (relByBool_to_s _ _ _ Hr)].
        cbn [sweepRM1 encOnto]. rewrite encSide_pushBrL. apply el37_05_loop_plus.
      * destruct (eq0 zr && eq2 ar) eqn:H02.
        -- apply andb_true_iff in H02 as [Hz Ha]; apply eq0_iff in Hz; apply eq2_iff in Ha; subst.
           destruct (IH 0 (pushBrLOpt 1 1 k (pushBrL 4 1 0 Ls)) true ltac:(lia)) as [Hst' [Hmv Hr]].
           split; [exact Hst'|]. split; [intros _; exact (Hmv eq_refl)|].
           apply relByBool_of_plus.
           eapply ps_trans; [| exact (relByBool_to_s _ _ _ Hr)].
           cbn [sweepRM1 encOnto]. rewrite encSide_pushBrLOpt, encSide_pushBrL, repBlk_1, repBlk_add1.
           eapply ps_trans; [apply (odom_ret_1 0) | apply el34_02_loop].
        -- destruct (eq0 zr && eq8 ar) eqn:H08.
           ++ apply andb_true_iff in H08 as [Hz Ha]; apply eq0_iff in Hz; apply eq8_iff in Ha; subst.
              destruct (IH 2 (pushBrLOpt 7 1 k (pushBrL 4 1 0 Ls)) true ltac:(lia)) as [Hst' [Hmv Hr]].
              split; [exact Hst'|]. split; [intros _; exact (Hmv eq_refl)|].
              apply relByBool_of_plus.
              eapply ps_trans; [| exact (relByBool_to_s _ _ _ Hr)].
              cbn [sweepRM1 encOnto]. rewrite encSide_pushBrLOpt, encSide_pushBrL, repBlk_1, repBlk_add1.
              eapply ps_trans; [apply (odom_ret_1 6) | apply el310_08_loop].
           ++ destruct (eq0 zr && eq3 ar) eqn:H03.
              ** apply andb_true_iff in H03 as [Hz Ha]; apply eq0_iff in Hz; apply eq3_iff in Ha; subst.
                 destruct (eq0_spec k) as [->|Hk0].
                 --- destruct (IH 3 (pushBrL 4 1 0 Ls) true ltac:(lia)) as [Hst' [Hmv Hr]].
                     split; [exact Hst'|]. split; [intros _; exact (Hmv eq_refl)|].
                     apply relByBool_of_plus.
                     eapply ps_trans; [| exact (relByBool_to_s _ _ _ Hr)].
                     cbn [sweepRM1 encOnto]. rewrite encSide_pushBrL, !repBlk_1. apply (odom_ret_1 1).
                 --- cbn [swe_st swe_L swe_R swe_moved sweepRM1 encOnto].
                     split; [lia|]. split; [reflexivity|].
                     apply relByBool_of_plus.
                     rewrite encSide_pushBrL, repBlk_1, repBlk_add1.
                     replace (k - 1 + 1) with k by lia. apply (odom_ret_1 1).
              ** cbn; split; [lia|]; split; [exact id|]; destruct mv; apply evstep_refl.
    + destruct (eq2_spec st) as [->|Hs2].
      * destruct (eq0 zr && eq8 ar) eqn:H08.
        -- apply andb_true_iff in H08 as [Hz Ha]; apply eq0_iff in Hz; apply eq8_iff in Ha; subst.
           destruct (IH 2 (pushBrL 7 1 k Ls) true ltac:(lia)) as [Hst' [Hmv Hr]].
           split; [exact Hst'|]. split; [intros _; exact (Hmv eq_refl)|].
           apply relByBool_of_plus.
           eapply ps_trans; [| exact (relByBool_to_s _ _ _ Hr)].
           cbn [sweepRM1 encOnto]. rewrite encSide_pushBrL. apply el310_08_loop_plus.
        -- destruct (eq0 zr && eq2 ar) eqn:H02.
           ++ apply andb_true_iff in H02 as [Hz Ha]; apply eq0_iff in Hz; apply eq2_iff in Ha; subst.
              destruct (IH 0 (pushBrLOpt 1 1 k (pushBrL 7 1 0 Ls)) true ltac:(lia)) as [Hst' [Hmv Hr]].
              split; [exact Hst'|]. split; [intros _; exact (Hmv eq_refl)|].
              apply relByBool_of_plus.
              eapply ps_trans; [| exact (relByBool_to_s _ _ _ Hr)].
              cbn [sweepRM1 encOnto]. rewrite encSide_pushBrLOpt, encSide_pushBrL, repBlk_1, repBlk_add1.
              eapply ps_trans; [apply (odom_ret_2 0) | apply el34_02_loop].
           ++ destruct (eq0 zr && eq5 ar) eqn:H05.
              ** apply andb_true_iff in H05 as [Hz Ha]; apply eq0_iff in Hz; apply eq5_iff in Ha; subst.
                 destruct (IH 1 (pushBrLOpt 4 1 k (pushBrL 7 1 0 Ls)) true ltac:(lia)) as [Hst' [Hmv Hr]].
                 split; [exact Hst'|]. split; [intros _; exact (Hmv eq_refl)|].
                 apply relByBool_of_plus.
                 eapply ps_trans; [| exact (relByBool_to_s _ _ _ Hr)].
                 cbn [sweepRM1 encOnto]. rewrite encSide_pushBrLOpt, encSide_pushBrL, repBlk_1, repBlk_add1.
                 eapply ps_trans; [apply (odom_ret_2 3) | apply el37_05_loop].
              ** destruct (eq0 zr && eq3 ar) eqn:H03.
                 --- apply andb_true_iff in H03 as [Hz Ha]; apply eq0_iff in Hz; apply eq3_iff in Ha; subst.
                     destruct (eq0_spec k) as [->|Hk0].
                     +++ destruct (IH 3 (pushBrL 7 1 0 Ls) true ltac:(lia)) as [Hst' [Hmv Hr]].
                         split; [exact Hst'|]. split; [intros _; exact (Hmv eq_refl)|].
                         apply relByBool_of_plus.
                         eapply ps_trans; [| exact (relByBool_to_s _ _ _ Hr)].
                         cbn [sweepRM1 encOnto]. rewrite encSide_pushBrL, !repBlk_1. apply (odom_ret_2 1).
                     +++ cbn [swe_st swe_L swe_R swe_moved sweepRM1 encOnto].
                         split; [lia|]. split; [reflexivity|].
                         apply relByBool_of_plus.
                         rewrite encSide_pushBrL, repBlk_1, repBlk_add1.
                         replace (k - 1 + 1) with k by lia. apply (odom_ret_2 1).
                 --- cbn; split; [lia|]; split; [exact id|]; destruct mv; apply evstep_refl.
      * destruct (eq3_spec st) as [->|Hs3].
        -- destruct (eq2 zr && eq3 ar) eqn:H23.
           ++ apply andb_true_iff in H23 as [Hz Ha]; apply eq2_iff in Hz; apply eq3_iff in Ha; subst.
              destruct (IH 3 (pushBrL 1 4 k Ls) true ltac:(lia)) as [Hst' [Hmv Hr]].
              split; [exact Hst'|]. split; [intros _; exact (Hmv eq_refl)|].
              apply relByBool_of_plus.
              eapply ps_trans; [| exact (relByBool_to_s _ _ _ Hr)].
              cbn [sweepRM1 encOnto]. rewrite encSide_pushBrL. apply el35_23_loop_plus.
           ++ destruct (eq2 zr && eq2 ar) eqn:H22.
              ** apply andb_true_iff in H22 as [Hz Ha]; apply eq2_iff in Hz; apply eq2_iff in Ha; subst.
                 destruct (eq0_spec k) as [->|Hk0].
                 --- destruct (IH 0 (pushBrL 1 4 0 Ls) true ltac:(lia)) as [Hst' [Hmv Hr]].
                     split; [exact Hst'|]. split; [intros _; exact (Hmv eq_refl)|].
                     apply relByBool_of_plus.
                     eapply ps_trans; [| exact (relByBool_to_s _ _ _ Hr)].
                     cbn [sweepRM1 encOnto]. rewrite encSide_pushBrL, !repBlk_1. apply (el35_step 2).
                 --- cbn [swe_st swe_L swe_R swe_moved sweepRM1 encOnto].
                     split; [lia|]. split; [reflexivity|].
                     apply relByBool_of_plus.
                     rewrite encSide_pushBrL, repBlk_1, repBlk_add1.
                     replace (k - 1 + 1) with k by lia. apply (el35_step 2).
              ** destruct (eq2 zr && eq5 ar) eqn:H25.
                 --- apply andb_true_iff in H25 as [Hz Ha]; apply eq2_iff in Hz; apply eq5_iff in Ha; subst.
                     destruct (eq0_spec k) as [->|Hk0].
                     +++ destruct (IH 1 (pushBrL 1 4 0 Ls) true ltac:(lia)) as [Hst' [Hmv Hr]].
                         split; [exact Hst'|]. split; [intros _; exact (Hmv eq_refl)|].
                         apply relByBool_of_plus.
                         eapply ps_trans; [| exact (relByBool_to_s _ _ _ Hr)].
                         cbn [sweepRM1 encOnto]. rewrite encSide_pushBrL, !repBlk_1. apply (el35_step 5).
                     +++ cbn [swe_st swe_L swe_R swe_moved sweepRM1 encOnto].
                         split; [lia|]. split; [reflexivity|].
                         apply relByBool_of_plus.
                         rewrite encSide_pushBrL, repBlk_1, repBlk_add1.
                         replace (k - 1 + 1) with k by lia. apply (el35_step 5).
                 --- destruct (eq2 zr && eq8 ar) eqn:H28.
                     +++ apply andb_true_iff in H28 as [Hz Ha]; apply eq2_iff in Hz; apply eq8_iff in Ha; subst.
                         destruct (eq0_spec k) as [->|Hk0].
                         *** destruct (IH 2 (pushBrL 1 4 0 Ls) true ltac:(lia)) as [Hst' [Hmv Hr]].
                             split; [exact Hst'|]. split; [intros _; exact (Hmv eq_refl)|].
                             apply relByBool_of_plus.
                             eapply ps_trans; [| exact (relByBool_to_s _ _ _ Hr)].
                             cbn [sweepRM1 encOnto]. rewrite encSide_pushBrL, !repBlk_1. apply (el35_step 8).
                         *** cbn [swe_st swe_L swe_R swe_moved sweepRM1 encOnto].
                             split; [lia|]. split; [reflexivity|].
                             apply relByBool_of_plus.
                             rewrite encSide_pushBrL, repBlk_1, repBlk_add1.
                             replace (k - 1 + 1) with k by lia. apply (el35_step 8).
                     +++ destruct (eq2 zr && eq0 ar) eqn:H20.
                         *** apply andb_true_iff in H20 as [Hz Ha]; apply eq2_iff in Hz; apply eq0_iff in Ha; subst.
                             cbn [swe_st swe_L swe_R swe_moved sweepRM1].
                             split; [lia|]. split; [reflexivity|].
                             apply relByBool_of_plus.
                             rewrite encSide_pushBrL, repBlk_1, <- encOnto_decTok. apply (el35_step 0).
                         *** cbn; split; [lia|]; split; [exact id|]; destruct mv; apply evstep_refl.
        -- cbn; split; [exact Hst|]; split; [exact id|]; destruct mv; apply evstep_refl.
Qed.

Lemma sweepE_sound Rs st Ls mv :
  st <= 4 ->
  (sweepE Rs st Ls mv).(swe_st) <= 4 /\
  (mv = true -> (sweepE Rs st Ls mv).(swe_moved) = true) /\
  relByBool (negb mv && (sweepE Rs st Ls mv).(swe_moved))
    (cfgEL 3 (sweepRM1 st) (encSide Ls) (encSide Rs))
    (cfgEL 3 (sweepRM1 (sweepE Rs st Ls mv).(swe_st))
       (encSide (sweepE Rs st Ls mv).(swe_L)) (encSide (sweepE Rs st Ls mv).(swe_R))).
Proof.
  intro Hst.
  pose proof (sweepE_onto_sound (const S0) Rs st Ls mv Hst) as H.
  rewrite !encOnto_const in H. exact H.
Qed.

Lemma tryExitSweepE_sound st Ls Rs out :
  tryExitSweepE st Ls Rs = Some out ->
  ValidOut (BSSegEL 3 (sweepRM1 st) Ls Rs) out.
Proof.
  unfold tryExitSweepE. intro H.
  destruct (N.leb_spec st 2) as [Hle2|Hgt2].
  - destruct Rs as [|z0 a0 k0 Rtl| | |]; try discriminate.
    destruct (eq0 z0 && eq0 a0 && eq0 k0 && rHeadZGe1 Rtl) eqn:Hz0; [|discriminate].
    rewrite !andb_true_iff in Hz0. destruct Hz0 as [[[Hz Ha] Hk] _].
    apply eq0_iff in Hz, Ha, Hk; subst z0 a0 k0.
    destruct (popBr1 Rtl) as [|zr1 ar1 Rr] eqn:Hp; [discriminate|].
    destruct (eq0_spec zr1) as [->|Hzr]; [cbn in H; discriminate|].
    cbn [negb] in H. inversion H; subst; clear H.
    unfold ValidOut. cbn [encodeBase outToBS encSide].
    rewrite repBlk_1, (popBr1_ok_enc _ _ _ _ Hp).
    rewrite !encSide_pushBrL, !encSide_pushBrR, !repBlk_1.
    replace zr1 with ((zr1 - 1) + 1) at 1 by lia.
    assert (Hst : st = 0 \/ st = 1 \/ st = 2) by lia.
    destruct Hst as [->|[->| ->]]; cbn [eq0 eq1 sweepRM1].
    + apply el34_exit_00.
    + apply el37_exit_00.
    + apply el310_exit_00.
  - destruct (eq4 st && rHeadZGe1 Rs) eqn:Hs4; [|discriminate].
    apply andb_true_iff in Hs4 as [Hs4 _]; apply eq4_iff in Hs4; subst st.
    destruct (popBr1 Rs) as [|zr1 ar1 Rr] eqn:Hp; [discriminate|].
    destruct (eq0_spec zr1) as [->|Hzr]; [cbn in H; discriminate|].
    cbn [negb] in H. inversion H; subst; clear H.
    unfold ValidOut. cbn [encodeBase outToBS sweepRM1].
    rewrite (popBr1_ok_enc _ _ _ _ Hp), !encSide_pushBrL, !encSide_pushBrR, !repBlk_1.
    replace zr1 with ((zr1 - 1) + 1) at 1 by lia.
    apply el32_exit.
Qed.

Lemma stepELCore_sound l1 rm1 Ls Rs :
  ValidOut (BSSegEL l1 rm1 Ls Rs) (stepELCore l1 rm1 Ls Rs).
Proof.
  unfold stepELCore.
  destruct (eq3 l1 && (eq4 rm1 || eq7 rm1 || (rm1 =? 10) || eq5 rm1)) eqn:Hsw.
  - apply andb_true_iff in Hsw as [Hl1 Hrm]. apply eq3_iff in Hl1; subst l1.
    set (st0 := if eq4 rm1 then 0 else if eq7 rm1 then 1 else if (rm1 =? 10) then 2 else 3).
    assert (Hst0 : st0 <= 4) by (unfold st0; destruct (eq4 rm1), (eq7 rm1), (rm1 =? 10); lia).
    assert (Hrm_eq : rm1 = sweepRM1 st0).
    { unfold st0. rewrite !orb_true_iff in Hrm.
      destruct Hrm as [[[H|H]|H]|H];
        [apply eq4_iff in H | apply eq7_iff in H | apply N.eqb_eq in H | apply eq5_iff in H];
        subst; reflexivity. }
    rewrite Hrm_eq.
    destruct (sweepE_sound Rs st0 Ls false Hst0) as [_ [_ Hr]].
    set (sw := sweepE Rs st0 Ls false) in *.
    destruct (tryExitSweepE sw.(swe_st) sw.(swe_L) sw.(swe_R)) as [out|] eqn:Hex.
    + apply (ValidOut_prepend_s _ (BSSegEL 3 (sweepRM1 sw.(swe_st)) sw.(swe_L) sw.(swe_R)));
        [exact (relByBool_to_s _ _ _ Hr) | apply tryExitSweepE_sound, Hex].
    + destruct sw.(swe_moved) eqn:Hmv.
      * cbn [negb andb relByBool] in Hr. exact Hr.
      * cbn [negb andb relByBool] in Hr.
        apply (ValidOut_prepend_s _ (BSSegEL 3 (sweepRM1 sw.(swe_st)) sw.(swe_L) sw.(swe_R)));
          [exact Hr | apply stepMicroEL_sound].
  - destruct (eq3 l1 && eq2 rm1 && rHeadZGe1 Rs) eqn:H32.
    + rewrite !andb_true_iff in H32. destruct H32 as [[Hl1 Hrm] _].
      apply eq3_iff in Hl1; apply eq2_iff in Hrm; subst l1 rm1.
      destruct (popBr1 Rs) as [|zr1 ar1 Rr] eqn:Hp; [apply stepMicroEL_sound|].
      destruct (eq0_spec zr1) as [->|Hzr]; [cbn; apply stepMicroEL_sound|].
      cbn [negb]. unfold ValidOut. cbn [encodeBase outToBS].
      rewrite (popBr1_ok_enc _ _ _ _ Hp), !encSide_pushBrL, !encSide_pushBrR, !repBlk_1.
      replace zr1 with ((zr1 - 1) + 1) at 1 by lia.
      apply el32_exit.
    + apply stepMicroEL_sound.
Qed.

(* ========================================================================== *)
(* Section 3: sweepAL4, tryAbsAL4, stepAL4Core                                *)
(* ========================================================================== *)

Lemma sweepAL4_sound Ls : forall Rs,
  encodeBase (BSSegAL 4 Ls Rs) -[ tm_mir ]->*
  encodeBase (BSSegAL 4 (sweepAL4 Ls Rs).(sw_L) (sweepAL4 Ls Rs).(sw_R)).
Proof.
  induction Ls as [|zl al kl Lr IH|km Lr _|km Lr _|fc]; intro Rs;
    cbn [sweepAL4]; try (cbn; apply evstep_refl).
  destruct Rs as [|zr ar kr Rr|kr Rr|kr Rr|fcr]; try (cbn; apply evstep_refl).
  - (* Rs = SBr *)
    assert (Henc : encSide (SBr zr ar kr Rr) = encBlk zr ar (encSide (decTok zr ar kr Rr)))
      by (rewrite encSide_decTok; reflexivity).
    destruct (eq1 zl && eq1 al) eqn:H11.
    + apply andb_true_iff in H11 as [Hz Ha]; apply eq1_iff in Hz, Ha; subst.
      eapply ss_trans; [| apply IH]. cbn [encodeBase].
      rewrite encSide_pushBrR, Henc. cbn [encSide]. apply rule_M1_loop.
    + destruct (eq1 zl && eq4 al && negb (isM4Pre (SBr zr ar kr Rr))) eqn:H14.
      * rewrite !andb_true_iff in H14. destruct H14 as [[Hz Ha] _].
        apply eq1_iff in Hz; apply eq4_iff in Ha; subst.
        eapply ss_trans; [| apply IH]. cbn [encodeBase].
        rewrite encSide_pushBrR, Henc. cbn [encSide]. apply rule_M7_loop.
      * destruct (eq1 zl && eq7 al && rHead0ArGe2 (SBr zr ar kr Rr)) eqn:H17; [|cbn; apply evstep_refl].
        cbn [rHead0ArGe2] in H17. rewrite !andb_true_iff in H17.
        destruct H17 as [[Hz Ha] [Hzr Har]].
        apply eq1_iff in Hz; apply eq7_iff in Ha; apply eq0_iff in Hzr; apply N.leb_le in Har; subst.
        eapply ss_trans; [| apply IH]. cbn [encodeBase].
        rewrite encSide_pushBrR, Henc. cbn [encSide].
        replace ar with ((ar - 2) + 2) by lia. apply al4_17_loop.
  - (* Rs = SWL *)
    destruct (popBr1_of_nonNil (SWL kr Rr) ltac:(discriminate)) as [zr0 [ar0 [R0 Hp]]].
    pose proof (popBr1_ok_enc _ _ _ _ Hp) as Henc.
    destruct (eq1 zl && eq1 al) eqn:H11.
    + apply andb_true_iff in H11 as [Hz Ha]; apply eq1_iff in Hz, Ha; subst.
      eapply ss_trans; [| apply IH]. cbn [encodeBase].
      rewrite encSide_pushBrR, Henc. cbn [encSide]. apply rule_M1_loop.
    + destruct (eq1 zl && eq4 al && negb (isM4Pre (SWL kr Rr))) eqn:H14.
      * rewrite !andb_true_iff in H14. destruct H14 as [[Hz Ha] _].
        apply eq1_iff in Hz; apply eq4_iff in Ha; subst.
        eapply ss_trans; [| apply IH]. cbn [encodeBase].
        rewrite encSide_pushBrR, Henc. cbn [encSide]. apply rule_M7_loop.
      * cbn [rHead0ArGe2]. rewrite andb_false_r. cbn. apply evstep_refl.
  - (* Rs = SWR *)
    destruct (popBr1_of_nonNil (SWR kr Rr) ltac:(discriminate)) as [zr0 [ar0 [R0 Hp]]].
    pose proof (popBr1_ok_enc _ _ _ _ Hp) as Henc.
    destruct (eq1 zl && eq1 al) eqn:H11.
    + apply andb_true_iff in H11 as [Hz Ha]; apply eq1_iff in Hz, Ha; subst.
      eapply ss_trans; [| apply IH]. cbn [encodeBase].
      rewrite encSide_pushBrR, Henc. cbn [encSide]. apply rule_M1_loop.
    + destruct (eq1 zl && eq4 al && negb (isM4Pre (SWR kr Rr))) eqn:H14.
      * rewrite !andb_true_iff in H14. destruct H14 as [[Hz Ha] _].
        apply eq1_iff in Hz; apply eq4_iff in Ha; subst.
        eapply ss_trans; [| apply IH]. cbn [encodeBase].
        rewrite encSide_pushBrR, Henc. cbn [encSide]. apply rule_M7_loop.
      * cbn [rHead0ArGe2]. rewrite andb_false_r. cbn. apply evstep_refl.
  - (* Rs = SFCR *)
    destruct (popBr1_of_nonNil (SFCR fcr) ltac:(discriminate)) as [zr0 [ar0 [R0 Hp]]].
    pose proof (popBr1_ok_enc _ _ _ _ Hp) as Henc.
    destruct (eq1 zl && eq1 al) eqn:H11.
    + apply andb_true_iff in H11 as [Hz Ha]; apply eq1_iff in Hz, Ha; subst.
      eapply ss_trans; [| apply IH]. cbn [encodeBase].
      rewrite encSide_pushBrR, Henc. cbn [encSide]. apply rule_M1_loop.
    + destruct (eq1 zl && eq4 al && negb (isM4Pre (SFCR fcr))) eqn:H14.
      * rewrite !andb_true_iff in H14. destruct H14 as [[Hz Ha] _].
        apply eq1_iff in Hz; apply eq4_iff in Ha; subst.
        eapply ss_trans; [| apply IH]. cbn [encodeBase].
        rewrite encSide_pushBrR, Henc. cbn [encSide]. apply rule_M7_loop.
      * cbn [rHead0ArGe2]. rewrite andb_false_r. cbn. apply evstep_refl.
Qed.

Lemma tryAbsAL4_sound Ls Rs out :
  tryAbsAL4 Ls Rs = Some out ->
  ValidOut (BSSegAL 4 Ls Rs) out.
Proof.
  unfold tryAbsAL4. intro H.
  destruct Rs as [|zr ar kr Rtl| | |]; try discriminate.
  destruct (eq0 zr && (2 <=? ar)) eqn:Hzr; [|discriminate].
  apply andb_true_iff in Hzr as [Hzr Har]. apply eq0_iff in Hzr; apply N.leb_le in Har; subst zr.
  destruct Ls as [|zl al kl Lr| | |]; try discriminate.
  assert (HRin : encSide (SBr 0 ar kr Rtl) = encBlk 0 ((ar - 2) + 2) (encSide (decTok 0 ar kr Rtl))).
  { replace ((ar - 2) + 2) with ar by lia. rewrite encSide_decTok. reflexivity. }
  assert (Har4 : ar + 2 = (ar - 2) + 4) by lia.
  destruct (eq4 zl && eq1 al) eqn:H41.
  - apply andb_true_iff in H41 as [Hz Ha]; apply eq4_iff in Hz; apply eq1_iff in Ha; subst.
    inversion H; subst; clear H. unfold ValidOut; cbn [encodeBase outToBS].
    rewrite HRin, Har4, <- encSide_decTok, encSide_pushBrL, repBlk_1. apply odom_abs_0.
  - destruct (eq4 zl && eq4 al) eqn:H44.
    + apply andb_true_iff in H44 as [Hz Ha]; apply eq4_iff in Hz, Ha; subst.
      inversion H; subst; clear H. unfold ValidOut; cbn [encodeBase outToBS].
      rewrite HRin, Har4, <- encSide_decTok, encSide_pushBrL, repBlk_1. apply odom_abs_1.
    + destruct (eq7 zl && eq1 al) eqn:H71.
      * apply andb_true_iff in H71 as [Hz Ha]; apply eq7_iff in Hz; apply eq1_iff in Ha; subst.
        inversion H; subst; clear H. unfold ValidOut; cbn [encodeBase outToBS].
        rewrite HRin, Har4, <- encSide_decTok, !encSide_pushBrL, !repBlk_1. apply odom_abs_2.
      * destruct (eq1 zl && eq2 al && eq0 kl) eqn:H120; [|discriminate].
        rewrite !andb_true_iff in H120. destruct H120 as [[Hz Ha] Hk].
        apply eq1_iff in Hz; apply eq2_iff in Ha; apply eq0_iff in Hk; subst.
        destruct Lr as [|z2 a2 k2 Lr2| | |]; try discriminate.
        destruct (eq2 z2 && eq1 a2) eqn:H21; [|discriminate].
        apply andb_true_iff in H21 as [Hz2 Ha2]; apply eq2_iff in Hz2; apply eq1_iff in Ha2; subst.
        inversion H; subst; clear H. unfold ValidOut; cbn [encodeBase outToBS].
        assert (HLin : encSide (SBr 1 2 0 (SBr 2 1 k2 Lr2)) = encBlk 1 2 (encBlk 2 1 (encSide (decTok 2 1 k2 Lr2)))).
        { rewrite encSide_decTok. cbn [encSide]. rewrite repBlk_1. reflexivity. }
        rewrite HLin, HRin, Har4, encSide_pushBrL, repBlk_1. apply odom_abs_3.
Qed.

Lemma stepAL4Core_sound Ls Rs :
  ValidOut (BSSegAL 4 Ls Rs) (stepAL4Core Ls Rs).
Proof.
  unfold stepAL4Core.
  pose proof (sweepAL4_sound Ls Rs) as Hsw.
  set (sw := sweepAL4 Ls Rs) in *.
  destruct (tryAbsAL4 sw.(sw_L) sw.(sw_R)) as [out|] eqn:Habs.
  - eapply ValidOut_prepend_s; [exact Hsw | apply tryAbsAL4_sound, Habs].
  - eapply ValidOut_prepend_s; [exact Hsw | apply stepMicroAL_sound].
Qed.

(* ========================================================================== *)
(* Section 4: sweepAL258, stepMacroAL5, stepAL2Core                           *)
(* ========================================================================== *)

Definition alStVal (st : N) : N :=
  if eq0 st then 2 else if eq1 st then 5 else 8.

Lemma sweepAL258_sound Ls : forall st Rs,
  st <= 2 ->
  (sweepAL258 Ls st Rs).(sw2_st) <= 2 /\
  encodeBase (BSSegAL (alStVal st) Ls Rs) -[ tm_mir ]->*
  encodeBase (BSSegAL (alStVal (sweepAL258 Ls st Rs).(sw2_st))
                (sweepAL258 Ls st Rs).(sw2_L) (sweepAL258 Ls st Rs).(sw2_R)).
Proof.
  induction Ls as [|zl al kl Ltl IH|km Ltl IH|km Ltl _|fc]; intros st Rs Hst;
    cbn [sweepAL258]; try (cbn; split; [exact Hst | apply evstep_refl]).
  - (* SBr zl al kl Ltl *)
    destruct (eq0_spec st) as [->|Hs0].
    + destruct (eq1 zl && eq1 al) eqn:H11.
      * apply andb_true_iff in H11 as [Hz Ha]; apply eq1_iff in Hz, Ha; subst.
        destruct (popBr1 Rs) as [|zr ar Rr] eqn:Hp; [cbn; split; [lia | apply evstep_refl]|].
        destruct (IH 0 (coalBr 0 0 0 (pushBrROpt 2 0 kl (coalBr (zr + 2) ar 0 Rr))) ltac:(lia)) as [Hst' Hr].
        split; [exact Hst'|]. eapply ss_trans; [| exact Hr].
        cbn [encodeBase alStVal eq0 encSide].
        rewrite (popBr1_ok_enc _ _ _ _ Hp), !encSide_coalBr, encSide_pushBrROpt, encSide_coalBr, !repBlk_1, repBlk_add1.
        eapply ss_trans; [apply p_to_s, rule_M6_one | apply rule_M6_tail].
      * destruct (eq4 zl && eq1 al && isR00_Z2 Rs) eqn:H41.
        -- rewrite !andb_true_iff in H41. destruct H41 as [[Hz Ha] Hrz2].
           apply eq4_iff in Hz; apply eq1_iff in Ha; subst zl al.
           destruct Rs as [|z0 a0 k0 Rtl| | |]; try discriminate.
           assert (H000 : z0 = 0 /\ a0 = 0 /\ k0 = 0).
           { destruct Rtl; cbn [isR00_Z2] in Hrz2; try discriminate;
               rewrite !andb_true_iff in Hrz2.
             - destruct Hrz2 as [[[H1 H2] H3] _]. apply eq0_iff in H1, H2, H3. auto.
             - destruct Hrz2 as [[H1 H2] H3]. apply eq0_iff in H1, H2, H3. auto. }
           destruct H000 as [-> [-> ->]].
           destruct (popBr1 Rtl) as [|zr1 ar Rr] eqn:Hp; [cbn; split; [lia | apply evstep_refl]|].
           destruct (eq2_spec zr1) as [->|Hzr2]; [|cbn; split; [lia | apply evstep_refl]].
           destruct (IH 0 (coalBr 0 0 0 (coalBr 2 5 0 (pushBrROpt 0 5 kl (coalBr 0 ar 0 Rr)))) ltac:(lia)) as [Hst' Hr].
           split; [exact Hst'|]. eapply ss_trans; [| exact Hr].
           cbn [encodeBase alStVal eq0 encSide].
           rewrite !encSide_coalBr, encSide_pushBrROpt, encSide_coalBr, !repBlk_1, (popBr1_ok_enc _ _ _ _ Hp).
           apply p_to_s, al2_41_loop.
        -- destruct (eq4 zl && (eq4 al || eq7 al) && eq0 kl && isR00_Z2 Rs) eqn:H4a.
           ++ rewrite !andb_true_iff in H4a. destruct H4a as [[[Hz Hal] Hk] Hrz2].
              apply eq4_iff in Hz; apply eq0_iff in Hk; subst zl kl.
              destruct Rs as [|z0 a0 k0 Rtl| | |]; try discriminate.
              assert (H000 : z0 = 0 /\ a0 = 0 /\ k0 = 0).
              { destruct Rtl; cbn [isR00_Z2] in Hrz2; try discriminate;
                  rewrite !andb_true_iff in Hrz2.
                - destruct Hrz2 as [[[H1 H2] H3] _]. apply eq0_iff in H1, H2, H3. auto.
                - destruct Hrz2 as [[H1 H2] H3]. apply eq0_iff in H1, H2, H3. auto. }
              destruct H000 as [-> [-> ->]].
              destruct (popBr1 Rtl) as [|zr1 ar Rr] eqn:Hp; [cbn; split; [lia | apply evstep_refl]|].
              destruct (eq2_spec zr1) as [->|Hzr2]; [|cbn; split; [lia | apply evstep_refl]].
              set (nst := if eq4 al then 1 else 2).
              assert (Hnst : nst <= 2) by (unfold nst; destruct (eq4 al); lia).
              assert (Hst_eq : alStVal nst = al + 1).
              { unfold nst, alStVal. apply orb_true_iff in Hal as [H|H]; [apply eq4_iff in H | apply eq7_iff in H]; subst; reflexivity. }
              destruct (IH nst (coalBr 0 0 0 (coalBr 2 5 0 (coalBr 0 ar 0 Rr))) Hnst) as [Hst' Hr].
              split; [exact Hst'|]. eapply ss_trans; [| exact Hr].
              rewrite Hst_eq. cbn [encodeBase alStVal eq0 encSide].
              rewrite !encSide_coalBr, !repBlk_1, (popBr1_ok_enc _ _ _ _ Hp).
              apply p_to_s, rule_AL2_4a.
           ++ destruct (eq7 zl && (eq1 al || eq4 al || eq7 al) && eq0 kl) eqn:H7a.
              ** rewrite !andb_true_iff in H7a. destruct H7a as [[Hz Hal] Hk].
                 apply eq7_iff in Hz; apply eq0_iff in Hk; subst zl kl.
                 destruct Rs as [|z0 a0 k0 [|z1 a1 k1 Rtl1| | |]| | |]; try (cbn; split; [lia | apply evstep_refl]).
                 destruct (eq0 z0 && eq0 a0 && eq0 k0 && eq2 z1 && eq0 a1 && (1 <=? k1)) eqn:Hr7; [|cbn; split; [lia | apply evstep_refl]].
                 rewrite !andb_true_iff in Hr7. destruct Hr7 as [[[[[Hz0 Ha0] Hk0] Hz1] Ha1] Hk1].
                 apply eq0_iff in Hz0, Ha0, Hk0, Ha1; apply eq2_iff in Hz1; apply N.leb_le in Hk1; subst z0 a0 k0 z1 a1.
                 set (R2 := if (k1 <=? 1) then Rtl1 else SBr 2 0 (k1 - 2) Rtl1).
                 assert (HR2 : encSide (SBr 2 0 k1 Rtl1) = encBlk 2 0 (encBlk 2 0 (encSide R2))).
                 { unfold R2. destruct (N.leb_spec k1 1) as [Hle1|Hgt1].
                   - assert (k1 = 1) by lia; subst. cbn [encSide]. rewrite repBlk_2. reflexivity.
                   - cbn [encSide]. replace (k1 - 2 + 1) with (k1 - 1) by lia.
                     replace (k1 + 1) with (2 + (k1 - 1)) by lia. rewrite repBlk_add, repBlk_2. reflexivity. }
                 destruct (popBr1 R2) as [|zr3 ar3 Rr] eqn:Hp; [cbn; split; [lia | apply evstep_refl]|].
                 destruct (eq2_spec zr3) as [->|Hzr3]; [|cbn; split; [lia | apply evstep_refl]].
                 set (nst := if eq1 al then 0 else if eq4 al then 1 else 2).
                 assert (Hnst : nst <= 2) by (unfold nst; destruct (eq1 al), (eq4 al); lia).
                 assert (Hst_eq : alStVal nst = al + 1).
                 { unfold nst, alStVal. rewrite !orb_true_iff in Hal.
                   destruct Hal as [[H|H]|H]; [apply eq1_iff in H | apply eq4_iff in H | apply eq7_iff in H]; subst; reflexivity. }
                 destruct (IH nst (coalBr 0 0 0 (coalBr 2 8 0 (coalBr 0 2 1 (coalBr 0 ar3 0 Rr)))) Hnst) as [Hst' Hr].
                 split; [exact Hst'|]. eapply ss_trans; [| exact Hr].
                 rewrite Hst_eq. cbn [encodeBase alStVal eq0].
                 change (encSide (SBr 0 0 0 (SBr 2 0 k1 Rtl1))) with (encBlk 0 0 (encSide (SBr 2 0 k1 Rtl1))).
                 rewrite HR2, (popBr1_ok_enc _ _ _ _ Hp).
                 cbn [encSide]. rewrite !encSide_coalBr, !repBlk_1, repBlk_2.
                 apply p_to_s, rule_AL2_7a.
              ** destruct (eq1 zl && eq4 al && isR00_20 Rs) eqn:H1420.
                 --- rewrite !andb_true_iff in H1420. destruct H1420 as [[Hz Ha] Hr20].
                     apply eq1_iff in Hz; apply eq4_iff in Ha; subst zl al.
                     destruct Rs as [|z0 a0 k0 [|z1 a1 kr2 Rr| | |]| | |]; try discriminate.
                     cbn [isR00_20] in Hr20. rewrite !andb_true_iff in Hr20.
                     destruct Hr20 as [[[[Hz0 Ha0] Hk0] Hz1] Ha1].
                     apply eq0_iff in Hz0, Ha0, Hk0, Ha1; apply eq2_iff in Hz1; subst z0 a0 k0 z1 a1.
                     destruct (eq0_spec kl) as [->|Hkl].
                     +++ destruct (hasBrHead Ltl) eqn:Hbr.
                         *** destruct Ltl as [|zl2 al2 kl2 Lt2| | |]; try discriminate.
                             destruct (IH 0 (coalBr 0 3 0 (SBr 2 0 (kr2 + 1) Rr)) ltac:(lia)) as [Hst' Hr].
                             split; [exact Hst'|]. eapply ss_trans; [| exact Hr].
                             cbn [encodeBase]. rewrite encSide_coalBr. cbn [encSide].
                             rewrite !repBlk_1, !repBlk_add1.
                             apply p_to_s, rule_M9.
                         *** destruct (IH 1 (coalBr 0 0 0 (coalBr 2 0 0 (SBr 2 0 kr2 Rr))) ltac:(lia)) as [Hst' Hr].
                             split; [exact Hst'|]. eapply ss_trans; [| exact Hr].
                             cbn [encodeBase]. rewrite !encSide_coalBr. cbn [encSide].
                             rewrite !repBlk_1.
                             apply p_to_s, (rule_AL2_1a 4 0 0).
                     +++ cbn [sw2_st sw2_L sw2_R]. split; [lia|].
                         cbn [encodeBase]. rewrite encSide_coalBr. cbn [encSide].
                         rewrite !repBlk_1.
                         replace (kl + 1) with ((kl - 1 + 1) + 1) by lia.
                         rewrite !repBlk_add1.
                         apply p_to_s, (rule_M9 1 4).
                 --- destruct (eq1 zl && eq4 al) eqn:H14.
                     +++ apply andb_true_iff in H14 as [Hz Ha]; apply eq1_iff in Hz; apply eq4_iff in Ha; subst zl al.
                         destruct (popBr1 Rs) as [|zr ar Rr] eqn:Hp.
                         *** apply popBr1_empty_iff in Hp; subst Rs.
                             cbn [sw2_st sw2_L sw2_R]. split; [lia|].
                             pose proof (stepMicroAL_sound 2 (SBr 1 4 kl Ltl) SNil) as Hm.
                             assert (Heq : stepMicroAL 2 (SBr 1 4 kl Ltl) SNil = SOAL 5 (decTok 1 4 kl Ltl) (pushBrR 0 0 0 SNil)).
                             { unfold stepMicroAL, popBr1, decTok.
                               destruct (eq0_spec kl) as [->|Hkl]; [reflexivity|].
                               cbn [eq0 eq1 eq2 N.eqb]. reflexivity. }
                             rewrite Heq in Hm. unfold ValidOut in Hm. cbn [encodeBase outToBS alStVal eq0 eq1] in Hm |- *.
                             rewrite encSide_coalBr. rewrite encSide_pushBrR in Hm. apply p_to_s, Hm.
                         *** destruct (eq0_spec kl) as [->|Hkl].
                             ---- destruct (IH 1 (coalBr 0 0 0 (coalBr (zr + 2) ar 0 Rr)) ltac:(lia)) as [Hst' Hr].
                                  split; [exact Hst'|]. eapply ss_trans; [| exact Hr].
                                  cbn [encodeBase alStVal eq0 eq1 encSide].
                                  rewrite !encSide_coalBr, !repBlk_1, (popBr1_ok_enc _ _ _ _ Hp).
                                  apply p_to_s, rule_AL2_1a.
                             ---- destruct (IH 1 (coalBr 0 0 0 (pushBrR 2 3 (kl - 1) (coalBr (zr + 2) ar 0 Rr))) ltac:(lia)) as [Hst' Hr].
                                  split; [exact Hst'|]. eapply ss_trans; [| exact Hr].
                                  cbn [encodeBase alStVal eq0 eq1 encSide].
                                  rewrite !encSide_coalBr, encSide_pushBrR, encSide_coalBr, !repBlk_1, (popBr1_ok_enc _ _ _ _ Hp).
                                  replace (kl - 1 + 1) with kl by lia. rewrite repBlk_add1.
                                  eapply ss_trans; [apply p_to_s, (rule_AL2_1a 4 zr ar) | apply al5_14_loop].
                     +++ destruct (eq1 zl && eq7 al && eq0 kl) eqn:H17; [|cbn; split; [lia | apply evstep_refl]].
                         rewrite !andb_true_iff in H17. destruct H17 as [[Hz Ha] Hk].
                         apply eq1_iff in Hz; apply eq7_iff in Ha; apply eq0_iff in Hk; subst zl al kl.
                         destruct (popBr1 Rs) as [|zr ar Rr] eqn:Hp.
                         *** apply popBr1_empty_iff in Hp; subst Rs.
                             cbn [sw2_st sw2_L sw2_R]. split; [lia|].
                             pose proof (stepMicroAL_sound 2 (SBr 1 7 0 Ltl) SNil) as Hm.
                             assert (Heq : stepMicroAL 2 (SBr 1 7 0 Ltl) SNil = SOAL 8 Ltl (pushBrR 0 0 0 SNil)) by reflexivity.
                             rewrite Heq in Hm. unfold ValidOut in Hm. cbn [encodeBase outToBS alStVal eq0 eq1] in Hm |- *.
                             rewrite encSide_coalBr. rewrite encSide_pushBrR in Hm. apply p_to_s, Hm.
                         *** destruct (IH 2 (coalBr 0 0 0 (coalBr (zr + 2) ar 0 Rr)) ltac:(lia)) as [Hst' Hr].
                             split; [exact Hst'|]. eapply ss_trans; [| exact Hr].
                             cbn [encodeBase alStVal eq0 eq1 encSide].
                             rewrite !encSide_coalBr, !repBlk_1, (popBr1_ok_enc _ _ _ _ Hp).
                             apply p_to_s, rule_AL2_1a.
    + destruct (eq1_spec st) as [->|Hs1].
      * destruct (eq1 zl && eq1 al && negb (isWallL1Tail (SBr zl al kl Ltl))) eqn:H11.
        -- rewrite !andb_true_iff in H11. destruct H11 as [[Hz Ha] _].
           apply eq1_iff in Hz, Ha; subst zl al.
           destruct Rs as [|zr ar kr Rr| | |]; try (cbn; split; [lia | apply evstep_refl]).
           destruct (eq0 zr && eq0 ar && eq0 kr) eqn:Hr0; [|cbn; split; [lia | apply evstep_refl]].
           rewrite !andb_true_iff in Hr0. destruct Hr0 as [[Hz Ha] Hk].
           apply eq0_iff in Hz, Ha, Hk; subst zr ar kr.
           set (R1 := pushBrR 2 3 0 Rr).
           set (R2 := if eq0 kl then coalBr 0 0 0 R1 else coalBr 0 0 0 (pushBrROpt 2 0 (kl - 1) (coalBr 2 0 0 R1))).
           assert (HR2 : encSide R2 = encBlk 0 0 (repBlk 2 0 kl (encBlk 2 3 (encSide Rr)))).
           { unfold R2, R1. destruct (eq0_spec kl) as [->|Hkl].
             - rewrite encSide_coalBr, encSide_pushBrR, !repBlk_1, repBlk_0. reflexivity.
             - rewrite encSide_coalBr, encSide_pushBrROpt, encSide_coalBr, encSide_pushBrR, !repBlk_1.
               rewrite repBlk_comm1, <- repBlk_add1. replace (kl - 1 + 1) with kl by lia. reflexivity. }
           destruct (IH 0 R2 ltac:(lia)) as [Hst' Hr].
           split; [exact Hst'|]. eapply ss_trans; [| exact Hr].
           cbn [encodeBase alStVal eq0 eq1]. rewrite HR2.
           cbn [encSide]. rewrite repBlk_1, repBlk_add1.
           eapply ss_trans; [apply p_to_s, (rule_AL5_1a 1) | apply rule_M6_tail].
        -- destruct (eq1 zl && eq4 al) eqn:H14.
           ++ apply andb_true_iff in H14 as [Hz Ha]; apply eq1_iff in Hz; apply eq4_iff in Ha; subst zl al.
              destruct Rs as [|zr ar kr Rr| | |]; try (cbn; split; [lia | apply evstep_refl]).
              destruct (eq0 zr && eq0 ar && eq0 kr) eqn:Hr0; [|cbn; split; [lia | apply evstep_refl]].
              rewrite !andb_true_iff in Hr0. destruct Hr0 as [[Hz Ha] Hk].
              apply eq0_iff in Hz, Ha, Hk; subst zr ar kr.
              destruct (IH 1 (coalBr 0 0 0 (pushBrR 2 3 kl Rr)) ltac:(lia)) as [Hst' Hr].
              split; [exact Hst'|]. eapply ss_trans; [| exact Hr].
              cbn [encodeBase alStVal eq0 eq1 encSide].
              rewrite encSide_coalBr, encSide_pushBrR, !repBlk_1. apply al5_14_loop.
           ++ destruct (eq1 zl && eq7 al && eq0 kl) eqn:H17.
              ** rewrite !andb_true_iff in H17. destruct H17 as [[Hz Ha] Hk].
                 apply eq1_iff in Hz; apply eq7_iff in Ha; apply eq0_iff in Hk; subst zl al kl.
                 destruct Rs as [|zr ar kr Rr| | |]; try (cbn; split; [lia | apply evstep_refl]).
                 destruct (eq0 zr && eq0 ar && eq0 kr) eqn:Hr0; [|cbn; split; [lia | apply evstep_refl]].
                 rewrite !andb_true_iff in Hr0. destruct Hr0 as [[Hz Ha] Hk].
                 apply eq0_iff in Hz, Ha, Hk; subst zr ar kr.
                 destruct (IH 2 (coalBr 0 0 0 (pushBrR 2 3 0 Rr)) ltac:(lia)) as [Hst' Hr].
                 split; [exact Hst'|]. eapply ss_trans; [| exact Hr].
                 cbn [encodeBase alStVal eq0 eq1 encSide].
                 rewrite encSide_coalBr, encSide_pushBrR, !repBlk_1. apply p_to_s, (rule_AL5_1a 7).
              ** destruct (eq4 zl && (eq1 al || eq4 al || eq7 al) && eq0 kl) eqn:H4a; [|cbn; split; [lia | apply evstep_refl]].
                 rewrite !andb_true_iff in H4a. destruct H4a as [[Hz Hal] Hk].
                 apply eq4_iff in Hz; apply eq0_iff in Hk; subst zl kl.
                 destruct Rs as [|z0 a0 k0 Rtl0| | |]; try (cbn; split; [lia | apply evstep_refl]).
                 destruct (eq0 z0 && eq0 a0 && eq0 k0) eqn:Hr0; [|cbn; split; [lia | apply evstep_refl]].
                 rewrite !andb_true_iff in Hr0. destruct Hr0 as [[Hz0 Ha0] Hk0].
                 apply eq0_iff in Hz0, Ha0, Hk0; subst z0 a0 k0.
                 destruct (popBr1 Rtl0) as [|z1 a1 Rtl1] eqn:Hp1; [cbn; split; [lia | apply evstep_refl]|].
                 destruct (eq2 z1 && eq0 a1) eqn:H20.
                 --- apply andb_true_iff in H20 as [Hz1 Ha1]; apply eq2_iff in Hz1; apply eq0_iff in Ha1; subst z1 a1.
                     destruct (popBr1 Rtl1) as [|z2 a2 Rr] eqn:Hp2; [cbn; split; [lia | apply evstep_refl]|].
                     destruct (eq2_spec z2) as [->|Hz2]; [|cbn; split; [lia | apply evstep_refl]].
                     set (nst := if eq1 al then 0 else if eq4 al then 1 else 2).
                     assert (Hnst : nst <= 2) by (unfold nst; destruct (eq1 al), (eq4 al); lia).
                     assert (Hst_eq : alStVal nst = al + 1).
                     { unfold nst, alStVal. rewrite !orb_true_iff in Hal.
                       destruct Hal as [[H|H]|H]; [apply eq1_iff in H | apply eq4_iff in H | apply eq7_iff in H]; subst; reflexivity. }
                     destruct (IH nst (coalBr 0 0 0 (coalBr 2 8 0 (coalBr 0 2 0 (coalBr 0 a2 0 Rr)))) Hnst) as [Hst' Hr].
                     split; [exact Hst'|]. eapply ss_trans; [| exact Hr].
                     rewrite Hst_eq. cbn [encodeBase alStVal eq0 eq1 encSide].
                     rewrite !encSide_coalBr, !repBlk_1, (popBr1_ok_enc _ _ _ _ Hp1), (popBr1_ok_enc _ _ _ _ Hp2).
                     apply p_to_s, rule_AL5_4a_20.
                 --- destruct (eq2 z1 && eq3 a1) eqn:H23; [|cbn; split; [lia | apply evstep_refl]].
                     apply andb_true_iff in H23 as [Hz1 Ha1]; apply eq2_iff in Hz1; apply eq3_iff in Ha1; subst z1 a1.
                     destruct (popBr1 Rtl1) as [|z2 a2 Rtl2] eqn:Hp2; [cbn; split; [lia | apply evstep_refl]|].
                     destruct (eq2 z2 && eq0 a2) eqn:H20'; [|cbn; split; [lia | apply evstep_refl]].
                     apply andb_true_iff in H20' as [Hz2 Ha2]; apply eq2_iff in Hz2; apply eq0_iff in Ha2; subst z2 a2.
                     destruct (popBr1 Rtl2) as [|z3 a3 Rr] eqn:Hp3; [cbn; split; [lia | apply evstep_refl]|].
                     destruct (eq2_spec z3) as [->|Hz3]; [|cbn; split; [lia | apply evstep_refl]].
                     set (nst := if eq1 al then 0 else if eq4 al then 1 else 2).
                     assert (Hnst : nst <= 2) by (unfold nst; destruct (eq1 al), (eq4 al); lia).
                     assert (Hst_eq : alStVal nst = al + 1).
                     { unfold nst, alStVal. rewrite !orb_true_iff in Hal.
                       destruct Hal as [[H|H]|H]; [apply eq1_iff in H | apply eq4_iff in H | apply eq7_iff in H]; subst; reflexivity. }
                     destruct (IH nst (coalBr 0 0 0 (coalBr 2 8 0 (pushBrR 0 5 0 (coalBr 0 2 0 (coalBr 0 a3 0 Rr))))) Hnst) as [Hst' Hr].
                     split; [exact Hst'|]. eapply ss_trans; [| exact Hr].
                     rewrite Hst_eq. cbn [encodeBase alStVal eq0 eq1 encSide].
                     rewrite !encSide_coalBr, encSide_pushBrR, !encSide_coalBr, !repBlk_1,
                             (popBr1_ok_enc _ _ _ _ Hp1), (popBr1_ok_enc _ _ _ _ Hp2), (popBr1_ok_enc _ _ _ _ Hp3).
                     apply p_to_s, rule_AL5_4a_23.
      * destruct (eq2_spec st) as [->|Hs2]; [|lia].
        destruct (eq1 zl && eq1 al) eqn:H11.
        -- apply andb_true_iff in H11 as [Hz Ha]; apply eq1_iff in Hz, Ha; subst zl al.
           destruct Rs as [|zr0 ar0 kr0 [|zr1 ar1 kr1 Rt| | |]| | |]; try (cbn; split; [lia | apply evstep_refl]).
           destruct (eq0 zr0 && eq0 ar0 && eq0 kr0 && eq2 zr1 && eq0 ar1) eqn:Hr; [|cbn; split; [lia | apply evstep_refl]].
           rewrite !andb_true_iff in Hr. destruct Hr as [[[[Hz0 Ha0] Hk0] Hz1] Ha1].
           apply eq0_iff in Hz0, Ha0, Hk0, Ha1; apply eq2_iff in Hz1; subst zr0 ar0 kr0 zr1 ar1.
           set (Rr := decTok 2 0 kr1 Rt).
           set (R_base := coalBr 2 6 0 (coalBr 2 0 0 Rr)).
           set (R2 := if eq0 kl then coalBr 0 0 0 R_base else coalBr 0 0 0 (pushBrROpt 2 0 (kl - 1) (coalBr 2 0 0 R_base))).
           assert (HR2 : encSide R2 = encBlk 0 0 (repBlk 2 0 kl (encBlk 2 6 (encBlk 2 0 (encSide Rr))))).
           { unfold R2, R_base. destruct (eq0_spec kl) as [->|Hkl].
             - rewrite !encSide_coalBr, !repBlk_1, repBlk_0. reflexivity.
             - rewrite encSide_coalBr, encSide_pushBrROpt, !encSide_coalBr, !repBlk_1.
               rewrite repBlk_comm1, <- repBlk_add1. replace (kl - 1 + 1) with kl by lia. reflexivity. }
           destruct (IH 0 R2 ltac:(lia)) as [Hst' Hr'].
           split; [exact Hst'|]. eapply ss_trans; [| exact Hr'].
           cbn [encodeBase alStVal eq0 eq1]. rewrite HR2.
           change (encSide (SBr 0 0 0 (SBr 2 0 kr1 Rt))) with (encBlk 0 0 (encSide (SBr 2 0 kr1 Rt))).
           rewrite <- (encSide_decTok 2 0 kr1 Rt). fold Rr.
           cbn [encSide]. rewrite repBlk_add1.
           eapply ss_trans; [apply p_to_s, (rule_AL8_1a 1) | apply rule_M6_tail].
        -- destruct (eq1 zl && (eq4 al || eq7 al) && eq0 kl) eqn:H1a; [|cbn; split; [lia | apply evstep_refl]].
           rewrite !andb_true_iff in H1a. destruct H1a as [[Hz Hal] Hk].
           apply eq1_iff in Hz; apply eq0_iff in Hk; subst zl kl.
           destruct Rs as [|zr0 ar0 kr0 [|zr1 ar1 kr1 Rt| | |]| | |]; try (cbn; split; [lia | apply evstep_refl]).
           destruct (eq0 zr0 && eq0 ar0 && eq0 kr0 && eq2 zr1 && eq0 ar1) eqn:Hr; [|cbn; split; [lia | apply evstep_refl]].
           rewrite !andb_true_iff in Hr. destruct Hr as [[[[Hz0 Ha0] Hk0] Hz1] Ha1].
           apply eq0_iff in Hz0, Ha0, Hk0, Ha1; apply eq2_iff in Hz1; subst zr0 ar0 kr0 zr1 ar1.
           set (Rr := decTok 2 0 kr1 Rt).
           set (nst := if eq4 al then 1 else 2).
           assert (Hnst : nst <= 2) by (unfold nst; destruct (eq4 al); lia).
           assert (Hst_eq : alStVal nst = al + 1).
           { unfold nst, alStVal. apply orb_true_iff in Hal as [H|H]; [apply eq4_iff in H | apply eq7_iff in H]; subst; reflexivity. }
           destruct (IH nst (coalBr 0 0 0 (coalBr 2 6 0 (coalBr 2 0 0 Rr))) Hnst) as [Hst' Hr'].
           split; [exact Hst'|]. eapply ss_trans; [| exact Hr'].
           rewrite Hst_eq. cbn [encodeBase alStVal eq0 eq1].
           change (encSide (SBr 0 0 0 (SBr 2 0 kr1 Rt))) with (encBlk 0 0 (encSide (SBr 2 0 kr1 Rt))).
           rewrite <- (encSide_decTok 2 0 kr1 Rt). fold Rr.
           cbn [encSide]. rewrite !encSide_coalBr, !repBlk_1.
           apply p_to_s, rule_AL8_1a.
  - (* SWL km Ltl *)
    destruct (eq0_spec st) as [->|Hs0].
    + destruct (popBr1 Rs) as [|zr ar Rr] eqn:Hp; [cbn; split; [lia | apply evstep_refl]|].
      destruct (eq0_spec km) as [->|Hkm].
      * destruct (IH 1 (coalBr 0 0 0 (coalBr 2 0 1 (coalBr 2 5 0 (coalBr 0 0 0 (coalBr (zr + 2) ar 0 Rr))))) ltac:(lia)) as [Hst' Hr].
        split; [exact Hst'|]. eapply ss_trans; [| exact Hr].
        cbn [encodeBase alStVal eq0 eq1 encSide].
        rewrite !encSide_coalBr, !repBlk_1, repBlk_2, (popBr1_ok_enc _ _ _ _ Hp), repWord_1.
        apply p_to_s, rule_AL2_wL0.
      * set (km' := km - 1).
        set (R1_tail := coalBr 2 0 1 (coalBr 2 5 0 (coalBr 0 0 0 (coalBr (zr + 2) ar 0 Rr)))).
        set (R4 := coalBr 0 0 0 (coalBr 2 0 1 (coalBr 2 5 0 (coalBr 0 0 0 (pushWROpt km' (pushBrR 2 3 0 R1_tail)))))).
        destruct (IH 1 R4 ltac:(lia)) as [Hst' Hr].
        split; [exact Hst'|]. eapply ss_trans; [| exact Hr].
        cbn [encodeBase alStVal eq0 eq1].
        assert (HR4 : encSide R4 = encBlk 0 0 (m5TailR (repWord wRWord km' (encBlk 2 3 (encSide R1_tail))))).
        { unfold R4, m5TailR. rewrite !encSide_coalBr, encSide_pushWROpt, encSide_pushBrR, !repBlk_1, repBlk_2. reflexivity. }
        assert (HR1t : encSide R1_tail = encBlk 2 0 (encBlk 2 0 (encBlk 2 5 (encBlk 0 0 (encBlk (zr + 2) ar (encSide Rr)))))).
        { unfold R1_tail. rewrite !encSide_coalBr, !repBlk_1, repBlk_2. reflexivity. }
        rewrite HR4, (popBr1_ok_enc _ _ _ _ Hp).
        cbn [encSide]. replace (km + 1) with (2 + km') by (unfold km'; lia).
        rewrite repWord_add, repWord_2_list.
        eapply ss_trans; [apply p_to_s, rule_AL2_wL0|].
        rewrite <- HR1t.
        eapply ss_trans; [apply p_to_s, rule_M5_one | apply rule_M5_tail].
    + destruct (eq1_spec st) as [->|Hs1]; [|cbn; split; [exact Hst | apply evstep_refl]].
      destruct Rs as [|zr ar kr Rrest| | |]; try (cbn; split; [lia | apply evstep_refl]).
      destruct (eq0 zr && eq0 ar) eqn:H00; [|cbn; split; [lia | apply evstep_refl]].
      apply andb_true_iff in H00 as [Hz Ha]; apply eq0_iff in Hz, Ha; subst zr ar.
      set (R0 := decTok 0 0 kr Rrest).
      set (R3 := coalBr 0 0 0 (coalBr 2 0 1 (coalBr 2 5 0 (coalBr 0 0 0 (pushWROpt km (pushBrR 2 3 0 R0)))))).
      destruct (IH 1 R3 ltac:(lia)) as [Hst' Hr].
      split; [exact Hst'|]. eapply ss_trans; [| exact Hr].
      cbn [encodeBase alStVal eq0 eq1].
      assert (HR3 : encSide R3 = encBlk 0 0 (m5TailR (repWord wRWord km (encBlk 2 3 (encSide R0))))).
      { unfold R3, m5TailR. rewrite !encSide_coalBr, encSide_pushWROpt, encSide_pushBrR, !repBlk_1, repBlk_2. reflexivity. }
      rewrite HR3, <- (encSide_decTok 0 0 kr Rrest). fold R0.
      cbn [encSide]. rewrite repWord_add1.
      eapply ss_trans; [apply p_to_s, rule_M5_one | apply rule_M5_tail].
Qed.

Lemma stepMacroAL5_sound Ls Rs :
  ValidOut (BSSegAL 5 Ls Rs) (stepMacroAL5 Ls Rs).
Proof.
  unfold stepMacroAL5.
  pose proof (sweepAL258_sound Ls 1 Rs ltac:(lia)) as Hsw.
  destruct (sweepAL258 Ls 1 Rs) as [swSt swL swR].
  destruct Hsw as [_ Hr]. cbn [sw2_st sw2_L sw2_R alStVal eq0 eq1] in Hr.
  eapply ValidOut_prepend_s; [exact Hr | apply stepMicroAL_sound].
Qed.

Lemma stepAL2Core_sound Ls Rs :
  ValidOut (BSSegAL 2 Ls Rs) (stepAL2Core Ls Rs).
Proof.
  unfold stepAL2Core.
  pose proof (sweepAL258_sound Ls 0 Rs ltac:(lia)) as Hsw.
  destruct (sweepAL258 Ls 0 Rs) as [swSt swL swR].
  destruct Hsw as [_ Hr]. cbn [sw2_st sw2_L sw2_R alStVal eq0] in Hr.
  eapply ValidOut_prepend_s; [exact Hr | apply stepMicroAL_sound].
Qed.

(* ========================================================================== *)
(* Section 5: Odometer Sweeper (sweepAL4Local, localAL4ToEL3, sweepOdom1)     *)
(* ========================================================================== *)

Definition odomModeOK (m : OdomMode) : Prop :=
  match m with
  | OMNone => True
  | OMPend _ _ => True
  | OMEL3 st => st <= 4
  | OMEL3_00 st => st <= 2
  end.

Definition odomCfg (m : OdomMode) (Ls Rs : Stack) : Q * tape :=
  match m with
  | OMNone => cfgAL 0 (encBlk 0 1 (encSide Ls)) (encBlk 0 2 (encSide Rs))
  | OMPend z1 a1 => cfgAL 0 (encBlk 0 1 (encSide Ls)) (encBlk 0 2 (encBlk (z1 + 1) a1 (encSide Rs)))
  | OMEL3 st => cfgEL 3 (sweepRM1 st) (encSide Ls) (encSide Rs)
  | OMEL3_00 st => cfgEL 3 (sweepRM1 st) (encSide Ls) (encBlk 0 0 (encSide Rs))
  end.

Lemma sweepAL4Local_sound rb Ls : forall Rloc,
  hasBrHead Rloc = true ->
  cfgAL 4 (encSide Ls) (encOnto Rloc rb) -[ tm_mir ]->*
  cfgAL 4 (encSide (sweepAL4Local Ls Rloc).(sw_L)) (encOnto (sweepAL4Local Ls Rloc).(sw_R) rb).
Proof.
  induction Ls as [|zl al kl Lr IH|km Ltl _|km Ltl _|fc]; intros Rloc Hbr;
    cbn [sweepAL4Local]; try (cbn; apply evstep_refl).
  - destruct Rloc as [|zr ar kr Rr| | |]; try discriminate.
    assert (HRenc : encOnto (SBr zr ar kr Rr) rb = encBlk zr ar (encOnto (decTok zr ar kr Rr) rb))
      by (rewrite encOnto_decTok; reflexivity).
    destruct (eq1 zl && eq1 al) eqn:H11.
    + apply andb_true_iff in H11 as [Hz Ha]; apply eq1_iff in Hz, Ha; subst.
      eapply ss_trans; [| apply IH, hasBrHead_coalBr].
      cbn [encSide]. rewrite encOnto_coalBr, HRenc. apply rule_M1_loop.
    + destruct (eq1 zl && eq4 al) eqn:H14.
      * apply andb_true_iff in H14 as [Hz Ha]; apply eq1_iff in Hz; apply eq4_iff in Ha; subst.
        eapply ss_trans; [| apply IH, hasBrHead_coalBr].
        cbn [encSide]. rewrite encOnto_coalBr, HRenc. apply rule_M7_loop.
      * destruct (eq1 zl && eq7 al && rHead0ArGe2 (SBr zr ar kr Rr)) eqn:H17; [|cbn; apply evstep_refl].
        cbn [rHead0ArGe2] in H17. rewrite !andb_true_iff in H17.
        destruct H17 as [[Hz Ha] [Hzr Har]].
        apply eq1_iff in Hz; apply eq7_iff in Ha; apply eq0_iff in Hzr; apply N.leb_le in Har; subst.
        eapply ss_trans; [| apply IH, hasBrHead_coalBr].
        cbn [encSide]. rewrite encOnto_coalBr, HRenc.
        replace ar with ((ar - 2) + 2) by lia. apply al4_17_loop.
  - destruct Rloc as [|zr ar kr Rr| | |]; try discriminate.
    cbn [sw_L sw_R]. rewrite encSide_wL_unfold, encOnto_coalBr, <- (encOnto_decTok zr ar kr Rr rb).
    apply (rule_M1_loop 2 zr ar).
Qed.

Lemma isOnlyBr000_eq s : isOnlyBr000 s = true -> s = SBr 0 0 0 SNil.
Proof.
  destruct s as [|z a k [| | | |]| | |]; cbn [isOnlyBr000]; try discriminate.
  rewrite !andb_true_iff. intros [[Hz Ha] Hk].
  apply eq0_iff in Hz, Ha, Hk; subst; reflexivity.
Qed.

Lemma finishLocalEL3_sound Rloc2 st0 L3 Rs has00 st Lout :
  st0 <= 4 ->
  finishLocalEL3 Rloc2 st0 L3 = LELOk has00 st Lout ->
  match has00 with
  | false =>
      st <= 4 /\
      cfgEL 3 (sweepRM1 st0) (encSide L3) (encOnto Rloc2 (encSide Rs)) -[ tm_mir ]->*
      odomCfg (OMEL3 st) Lout Rs
  | true =>
      st <= 2 /\
      cfgEL 3 (sweepRM1 st0) (encSide L3) (encOnto Rloc2 (encSide Rs)) -[ tm_mir ]->*
      odomCfg (OMEL3_00 st) Lout Rs
  end.
Proof.
  intros Hst0 H. unfold finishLocalEL3 in H.
  destruct (sweepE_onto_sound (encSide Rs) Rloc2 st0 L3 true Hst0) as [HstE [_ HrE]].
  cbn [negb andb relByBool] in HrE.
  set (swE := sweepE Rloc2 st0 L3 true) in *.
  destruct swE.(swe_R) eqn:HR.
  - inversion H; subst; clear H. cbn [encOnto] in HrE. split; [exact HstE | exact HrE].
  - destruct (isOnlyBr000 (SBr z a k s) && (swE.(swe_st) <=? 2)) eqn:H00; [|discriminate].
    apply andb_true_iff in H00 as [Honly Hle2]. apply N.leb_le in Hle2.
    apply isOnlyBr000_eq in Honly. inversion Honly; subst z a k s.
    inversion H; subst; clear H. cbn [encOnto] in HrE. rewrite repBlk_1 in HrE.
    split; [exact Hle2 | exact HrE].
  - cbn [isOnlyBr000 andb] in H; discriminate.
  - cbn [isOnlyBr000 andb] in H; discriminate.
  - cbn [isOnlyBr000 andb] in H; discriminate.
Qed.

Lemma localAL4ToEL3_sound Ltail z1 a1 Rs has00 st Lout :
  localAL4ToEL3 Ltail z1 a1 = LELOk has00 st Lout ->
  match has00 with
  | false =>
      st <= 4 /\
      odomCfg (OMPend z1 a1) Ltail Rs -[ tm_mir ]->+ odomCfg (OMEL3 st) Lout Rs
  | true =>
      st <= 2 /\
      odomCfg (OMPend z1 a1) Ltail Rs -[ tm_mir ]->+ odomCfg (OMEL3_00 st) Lout Rs
  end.
Proof.
  unfold localAL4ToEL3. intro H.
  set (Rloc0 := coalBr 0 2 0 (SBr z1 a1 0 SNil)) in *.
  assert (H11 : odomCfg (OMPend z1 a1) Ltail Rs -[ tm_mir ]->+
                cfgAL 4 (encSide Ltail) (encOnto Rloc0 (encSide Rs))).
  { unfold Rloc0, odomCfg. rewrite encOnto_coalBr. cbn [encOnto]. rewrite !repBlk_1.
    apply odom_entry_gen. }
  pose proof (sweepAL4Local_sound (encSide Rs) Ltail Rloc0 (hasBrHead_coalBr 0 2 0 _)) as Hr4.
  set (sw4 := sweepAL4Local Ltail Rloc0) in *.
  assert (Hpre4 : odomCfg (OMPend z1 a1) Ltail Rs -[ tm_mir ]->+
                  cfgAL 4 (encSide sw4.(sw_L)) (encOnto sw4.(sw_R) (encSide Rs)))
    by (eapply ps_trans; [exact H11 | exact Hr4]).
  destruct sw4.(sw_L) as [|zl al kl Lr| | |]; try discriminate.
  destruct sw4.(sw_R) as [|zr ar kr Rtl_loc| | |]; try discriminate.
  destruct (eq0 zr && (eq2 ar || eq5 ar || eq8 ar)) eqn:Hzar; [|discriminate].
  apply andb_true_iff in Hzar as [Hzr Har]. apply eq0_iff in Hzr; subst zr.
  set (Rloc2 := decTok 0 ar kr Rtl_loc) in *.
  set (st0 := if eq2 ar then 0 else if eq5 ar then 1 else 2) in *.
  assert (Hst0 : st0 <= 4) by (unfold st0; destruct (eq2 ar), (eq5 ar); lia).
  assert (Har2 : 2 <= ar).
  { rewrite !orb_true_iff in Har.
    destruct Har as [[Ha|Ha]|Ha]; [apply eq2_iff in Ha | apply eq5_iff in Ha | apply eq8_iff in Ha]; lia. }
  assert (Har_rm : sweepRM1 st0 = (ar - 2) + 4).
  { unfold st0. rewrite !orb_true_iff in Har.
    destruct Har as [[Ha|Ha]|Ha]; [apply eq2_iff in Ha | apply eq5_iff in Ha | apply eq8_iff in Ha]; subst; reflexivity. }
  assert (HRin : encOnto (SBr 0 ar kr Rtl_loc) (encSide Rs) = encBlk 0 ((ar - 2) + 2) (encOnto Rloc2 (encSide Rs))).
  { unfold Rloc2. replace ((ar - 2) + 2) with ar by lia. rewrite encOnto_decTok. reflexivity. }
  destruct (eq4 zl && eq1 al) eqn:H41.
  - apply andb_true_iff in H41 as [Hz Ha]; apply eq4_iff in Hz; apply eq1_iff in Ha; subst zl al.
    assert (Habs : cfgAL 4 (encSide (SBr 4 1 kl Lr)) (encOnto (SBr 0 ar kr Rtl_loc) (encSide Rs)) -[ tm_mir ]->+
                   cfgEL 3 (sweepRM1 st0) (encSide (pushBrL 1 4 0 (decTok 4 1 kl Lr))) (encOnto Rloc2 (encSide Rs))).
    { rewrite HRin, Har_rm, <- encSide_decTok, encSide_pushBrL, repBlk_1. apply odom_abs_0. }
    pose proof (finishLocalEL3_sound Rloc2 st0 _ Rs has00 st Lout Hst0 H) as Hfin.
    destruct has00; destruct Hfin as [Hs Hr]; split; [exact Hs | eapply ps_trans; [eapply ptrans; [exact Hpre4 | exact Habs] | exact Hr] | exact Hs | eapply ps_trans; [eapply ptrans; [exact Hpre4 | exact Habs] | exact Hr]].
  - destruct (eq4 zl && eq4 al) eqn:H44.
    + apply andb_true_iff in H44 as [Hz Ha]; apply eq4_iff in Hz, Ha; subst zl al.
      assert (Habs : cfgAL 4 (encSide (SBr 4 4 kl Lr)) (encOnto (SBr 0 ar kr Rtl_loc) (encSide Rs)) -[ tm_mir ]->+
                     cfgEL 3 (sweepRM1 st0) (encSide (pushBrL 1 7 0 (decTok 4 4 kl Lr))) (encOnto Rloc2 (encSide Rs))).
      { rewrite HRin, Har_rm, <- encSide_decTok, encSide_pushBrL, repBlk_1. apply odom_abs_1. }
      pose proof (finishLocalEL3_sound Rloc2 st0 _ Rs has00 st Lout Hst0 H) as Hfin.
      destruct has00; destruct Hfin as [Hs Hr]; split; [exact Hs | eapply ps_trans; [eapply ptrans; [exact Hpre4 | exact Habs] | exact Hr] | exact Hs | eapply ps_trans; [eapply ptrans; [exact Hpre4 | exact Habs] | exact Hr]].
    + destruct (eq7 zl && eq1 al) eqn:H71.
      * apply andb_true_iff in H71 as [Hz Ha]; apply eq7_iff in Hz; apply eq1_iff in Ha; subst zl al.
        assert (Habs : cfgAL 4 (encSide (SBr 7 1 kl Lr)) (encOnto (SBr 0 ar kr Rtl_loc) (encSide Rs)) -[ tm_mir ]->+
                       cfgEL 3 (sweepRM1 st0) (encSide (pushBrL 1 2 0 (pushBrL 2 1 0 (decTok 7 1 kl Lr)))) (encOnto Rloc2 (encSide Rs))).
        { rewrite HRin, Har_rm, <- encSide_decTok, !encSide_pushBrL, !repBlk_1. apply odom_abs_2. }
        pose proof (finishLocalEL3_sound Rloc2 st0 _ Rs has00 st Lout Hst0 H) as Hfin.
        destruct has00; destruct Hfin as [Hs Hr]; split; [exact Hs | eapply ps_trans; [eapply ptrans; [exact Hpre4 | exact Habs] | exact Hr] | exact Hs | eapply ps_trans; [eapply ptrans; [exact Hpre4 | exact Habs] | exact Hr]].
      * destruct (eq1 zl && eq2 al && eq0 kl) eqn:H120; [|discriminate].
        rewrite !andb_true_iff in H120. destruct H120 as [[Hz Ha] Hk].
        apply eq1_iff in Hz; apply eq2_iff in Ha; apply eq0_iff in Hk; subst zl al kl.
        destruct Lr as [|z2 a2 k2 Lr2| | |]; try discriminate.
        destruct (eq2 z2 && eq1 a2) eqn:H21; [|discriminate].
        apply andb_true_iff in H21 as [Hz2 Ha2]; apply eq2_iff in Hz2; apply eq1_iff in Ha2; subst z2 a2.
        assert (HLin : encSide (SBr 1 2 0 (SBr 2 1 k2 Lr2)) = encBlk 1 2 (encBlk 2 1 (encSide (decTok 2 1 k2 Lr2)))).
        { rewrite encSide_decTok. cbn [encSide]. rewrite repBlk_1. reflexivity. }
        assert (Habs : cfgAL 4 (encSide (SBr 1 2 0 (SBr 2 1 k2 Lr2))) (encOnto (SBr 0 ar kr Rtl_loc) (encSide Rs)) -[ tm_mir ]->+
                       cfgEL 3 (sweepRM1 st0) (encSide (pushBrL 4 4 0 (decTok 2 1 k2 Lr2))) (encOnto Rloc2 (encSide Rs))).
        { rewrite HLin, HRin, Har_rm, encSide_pushBrL, repBlk_1. apply odom_abs_3. }
        pose proof (finishLocalEL3_sound Rloc2 st0 _ Rs has00 st Lout Hst0 H) as Hfin.
        destruct has00; destruct Hfin as [Hs Hr]; split; [exact Hs | eapply ps_trans; [eapply ptrans; [exact Hpre4 | exact Habs] | exact Hr] | exact Hs | eapply ps_trans; [eapply ptrans; [exact Hpre4 | exact Habs] | exact Hr]].
Qed.

Definition odomStep1Valid (mv0 : bool) (c0 : Q * tape) (Rnext : Stack) (res : OdomStep1Res) : Prop :=
  match res with
  | OSCont mode' L' mv' =>
      odomModeOK mode' /\ (mv0 = true -> mv' = true) /\
      relByBool (negb mv0 && mv') c0 (odomCfg mode' L' Rnext)
  | OSStop mode' L' R' mv' =>
      odomModeOK mode' /\ (mv0 = true -> mv' = true) /\
      relByBool (negb mv0 && mv') c0 (odomCfg mode' L' R')
  end.

Lemma odomStep1Valid_shift_p mv0 c0 c1 Rnext res :
  c0 -[ tm_mir ]->+ c1 ->
  odomStep1Valid true c1 Rnext res ->
  odomStep1Valid mv0 c0 Rnext res.
Proof.
  intros H01 Hv. destruct res as [m' L' mv'|m' L' R' mv']; destruct Hv as [Hok [Hmv Hr]].
  - split; [exact Hok|]. split; [intros _; exact (Hmv eq_refl)|].
    apply relByBool_of_plus. eapply ps_trans; [exact H01 | exact (relByBool_to_s _ _ _ Hr)].
  - split; [exact Hok|]. split; [intros _; exact (Hmv eq_refl)|].
    apply relByBool_of_plus. eapply ps_trans; [exact H01 | exact (relByBool_to_s _ _ _ Hr)].
Qed.

Lemma odomStep1Valid_chain mv0 mv1 c0 c1 Rnext res :
  (mv0 = true -> mv1 = true) ->
  relByBool (negb mv0 && mv1) c0 c1 ->
  odomStep1Valid mv1 c1 Rnext res ->
  odomStep1Valid mv0 c0 Rnext res.
Proof.
  intros H01 Hr1 Hv. destruct res as [m' L' mv'|m' L' R' mv']; destruct Hv as [Hok [Hmv Hr2]];
    split; [exact Hok | apply (relByBool_chain mv0 mv1 mv' c0 c1 _ H01 Hmv Hr1 Hr2) | exact Hok | apply (relByBool_chain mv0 mv1 mv' c0 c1 _ H01 Hmv Hr1 Hr2)].
Qed.

Lemma drain20Node_sound k20 Rnext Ls mv :
  odomStep1Valid mv (odomCfg (OMPend 0 0) Ls (SBr 2 0 k20 Rnext)) Rnext
    (drain20Node k20 Rnext Ls mv).
Proof.
  unfold drain20Node.
  pose proof (popRun11L_enc Ls 0) as Hp_enc.
  destruct (popRun11L Ls 0) as [m ptl] eqn:Hp.
  cbn [r11_cnt r11_tl] in Hp_enc. rewrite repBlk_0 in Hp_enc.
  assert (HbVal : k20 + 1 = bitsVal (bitsOfN k20) + 1) by (rewrite bitsVal_bitsOfN; reflexivity).
  destruct (addCarryBits_sound (bitsOfN k20) 0 1 (k20 + 1) ptl
              (fun _ => conj (N.le_refl 1) HbVal) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as [Hu_le Hu_pos].
  destruct (addCarryBits (bitsOfN k20) 0 1 (k20 + 1) ptl) as [used actl] eqn:Hac.
  cbn [cr_used cr_tl] in Hu_le, Hu_pos.
  destruct (eq0_spec used) as [->|Hu0].
  - cbn [odomStep1Valid odomModeOK]. split; [exact I|]. split; [exact id|]. destruct mv; apply evstep_refl.
  - destruct used as [|up]; [lia|].
    set (used := Npos up) in *.
    specialize (Hu_pos ltac:(lia)).
    set (rLeft := k20 + 1 - used).
    destruct (eq0_spec rLeft) as [Hr0|Hrpos].
    + cbn [odomStep1Valid odomModeOK odomCfg encSide].
      split; [exact I|]. split; [reflexivity|].
      apply relByBool_of_plus.
      rewrite Hp_enc, encSide_push11Count.
      replace (k20 + 1) with used by (unfold rLeft in Hr0; lia).
      apply multiWave_outer_plus; [unfold used; lia | exact Hu_pos].
    + cbn [odomStep1Valid odomModeOK odomCfg encSide].
      split; [exact I|]. split; [reflexivity|].
      apply relByBool_of_plus.
      rewrite Hp_enc, encSide_push11Count.
      assert (HRsplit : repBlk 2 0 (k20 + 1) (encSide Rnext) =
                        repBlk 2 0 used (encSide (coalBr 2 0 (rLeft - 1) Rnext))).
      { rewrite encSide_coalBr, <- repBlk_add. f_equal. unfold rLeft in *. lia. }
      rewrite HRsplit.
      apply multiWave_outer_plus; [unfold used; lia | exact Hu_pos].
Qed.

Lemma odomStepEL3_sound st zr ar kr Rnext Ls mv :
  st <= 4 ->
  odomStep1Valid mv (odomCfg (OMEL3 st) Ls (SBr zr ar kr Rnext)) Rnext
    (odomStepEL3 st zr ar kr Rnext Ls mv).
Proof.
  intro Hst. unfold odomStepEL3.
  destruct (eq0_spec st) as [->|Hs0].
  - destruct (eq0 zr && eq2 ar) eqn:H02.
    + apply andb_true_iff in H02 as [Hz Ha]; apply eq0_iff in Hz; apply eq2_iff in Ha; subst.
      cbn [odomStep1Valid odomModeOK odomCfg sweepRM1 encSide].
      split; [lia|]. split; [reflexivity|]. apply relByBool_of_plus.
      rewrite encSide_pushBrL. apply el34_02_loop_plus.
    + destruct (eq0 zr && eq5 ar) eqn:H05.
      * apply andb_true_iff in H05 as [Hz Ha]; apply eq0_iff in Hz; apply eq5_iff in Ha; subst.
        cbn [odomStep1Valid odomModeOK odomCfg sweepRM1 encSide].
        split; [lia|]. split; [reflexivity|]. apply relByBool_of_plus.
        rewrite encSide_pushBrLOpt, encSide_pushBrL, repBlk_1, repBlk_add1.
        eapply ps_trans; [apply (odom_ret_0 3) | apply el37_05_loop].
      * destruct (eq0 zr && eq8 ar) eqn:H08.
        -- apply andb_true_iff in H08 as [Hz Ha]; apply eq0_iff in Hz; apply eq8_iff in Ha; subst.
           cbn [odomStep1Valid odomModeOK odomCfg sweepRM1 encSide].
           split; [lia|]. split; [reflexivity|]. apply relByBool_of_plus.
           rewrite encSide_pushBrLOpt, encSide_pushBrL, repBlk_1, repBlk_add1.
           eapply ps_trans; [apply (odom_ret_0 6) | apply el310_08_loop].
        -- destruct (eq0 zr && eq3 ar && eq0 kr) eqn:H03.
           ++ rewrite !andb_true_iff in H03. destruct H03 as [[Hz Ha] Hk].
              apply eq0_iff in Hz, Hk; apply eq3_iff in Ha; subst.
              cbn [odomStep1Valid odomModeOK odomCfg sweepRM1 encSide].
              split; [lia|]. split; [reflexivity|]. apply relByBool_of_plus.
              rewrite encSide_pushBrL, !repBlk_1. apply (odom_ret_0 1).
           ++ destruct (eq0 zr && eq0 ar && eq0 kr) eqn:H00.
              ** rewrite !andb_true_iff in H00. destruct H00 as [[Hz Ha] Hk].
                 apply eq0_iff in Hz, Ha, Hk; subst.
                 cbn [odomStep1Valid odomModeOK odomCfg encSide].
                 split; [lia|]. split; [exact id|]. rewrite repBlk_1. destruct mv; apply evstep_refl.
              ** cbn [odomStep1Valid odomModeOK]. split; [lia|]. split; [exact id|]. destruct mv; apply evstep_refl.
  - destruct (eq1_spec st) as [->|Hs1].
    + destruct (eq0 zr && eq5 ar) eqn:H05.
      * apply andb_true_iff in H05 as [Hz Ha]; apply eq0_iff in Hz; apply eq5_iff in Ha; subst.
        cbn [odomStep1Valid odomModeOK odomCfg sweepRM1 encSide].
        split; [lia|]. split; [reflexivity|]. apply relByBool_of_plus.
        rewrite encSide_pushBrL. apply el37_05_loop_plus.
      * destruct (eq0 zr && eq2 ar) eqn:H02.
        -- apply andb_true_iff in H02 as [Hz Ha]; apply eq0_iff in Hz; apply eq2_iff in Ha; subst.
           cbn [odomStep1Valid odomModeOK odomCfg sweepRM1 encSide].
           split; [lia|]. split; [reflexivity|]. apply relByBool_of_plus.
           rewrite encSide_pushBrLOpt, encSide_pushBrL, repBlk_1, repBlk_add1.
           eapply ps_trans; [apply (odom_ret_1 0) | apply el34_02_loop].
        -- destruct (eq0 zr && eq8 ar) eqn:H08.
           ++ apply andb_true_iff in H08 as [Hz Ha]; apply eq0_iff in Hz; apply eq8_iff in Ha; subst.
              cbn [odomStep1Valid odomModeOK odomCfg sweepRM1 encSide].
              split; [lia|]. split; [reflexivity|]. apply relByBool_of_plus.
              rewrite encSide_pushBrLOpt, encSide_pushBrL, repBlk_1, repBlk_add1.
              eapply ps_trans; [apply (odom_ret_1 6) | apply el310_08_loop].
           ++ destruct (eq0 zr && eq3 ar && eq0 kr) eqn:H03.
              ** rewrite !andb_true_iff in H03. destruct H03 as [[Hz Ha] Hk].
                 apply eq0_iff in Hz, Hk; apply eq3_iff in Ha; subst.
                 cbn [odomStep1Valid odomModeOK odomCfg sweepRM1 encSide].
                 split; [lia|]. split; [reflexivity|]. apply relByBool_of_plus.
                 rewrite encSide_pushBrL, !repBlk_1. apply (odom_ret_1 1).
              ** destruct (eq0 zr && eq0 ar && eq0 kr) eqn:H00.
                 --- rewrite !andb_true_iff in H00. destruct H00 as [[Hz Ha] Hk].
                     apply eq0_iff in Hz, Ha, Hk; subst.
                     cbn [odomStep1Valid odomModeOK odomCfg encSide].
                     split; [lia|]. split; [exact id|]. rewrite repBlk_1. destruct mv; apply evstep_refl.
                 --- cbn [odomStep1Valid odomModeOK]. split; [lia|]. split; [exact id|]. destruct mv; apply evstep_refl.
    + destruct (eq2_spec st) as [->|Hs2].
      * destruct (eq0 zr && eq8 ar) eqn:H08.
        -- apply andb_true_iff in H08 as [Hz Ha]; apply eq0_iff in Hz; apply eq8_iff in Ha; subst.
           cbn [odomStep1Valid odomModeOK odomCfg sweepRM1 encSide].
           split; [lia|]. split; [reflexivity|]. apply relByBool_of_plus.
           rewrite encSide_pushBrL. apply el310_08_loop_plus.
        -- destruct (eq0 zr && eq2 ar) eqn:H02.
           ++ apply andb_true_iff in H02 as [Hz Ha]; apply eq0_iff in Hz; apply eq2_iff in Ha; subst.
              cbn [odomStep1Valid odomModeOK odomCfg sweepRM1 encSide].
              split; [lia|]. split; [reflexivity|]. apply relByBool_of_plus.
              rewrite encSide_pushBrLOpt, encSide_pushBrL, repBlk_1, repBlk_add1.
              eapply ps_trans; [apply (odom_ret_2 0) | apply el34_02_loop].
           ++ destruct (eq0 zr && eq5 ar) eqn:H05.
              ** apply andb_true_iff in H05 as [Hz Ha]; apply eq0_iff in Hz; apply eq5_iff in Ha; subst.
                 cbn [odomStep1Valid odomModeOK odomCfg sweepRM1 encSide].
                 split; [lia|]. split; [reflexivity|]. apply relByBool_of_plus.
                 rewrite encSide_pushBrLOpt, encSide_pushBrL, repBlk_1, repBlk_add1.
                 eapply ps_trans; [apply (odom_ret_2 3) | apply el37_05_loop].
              ** destruct (eq0 zr && eq3 ar && eq0 kr) eqn:H03.
                 --- rewrite !andb_true_iff in H03. destruct H03 as [[Hz Ha] Hk].
                     apply eq0_iff in Hz, Hk; apply eq3_iff in Ha; subst.
                     cbn [odomStep1Valid odomModeOK odomCfg sweepRM1 encSide].
                     split; [lia|]. split; [reflexivity|]. apply relByBool_of_plus.
                     rewrite encSide_pushBrL, !repBlk_1. apply (odom_ret_2 1).
                 --- destruct (eq0 zr && eq0 ar && eq0 kr) eqn:H00.
                     +++ rewrite !andb_true_iff in H00. destruct H00 as [[Hz Ha] Hk].
                         apply eq0_iff in Hz, Ha, Hk; subst.
                         cbn [odomStep1Valid odomModeOK odomCfg encSide].
                         split; [lia|]. split; [exact id|]. rewrite repBlk_1. destruct mv; apply evstep_refl.
                     +++ cbn [odomStep1Valid odomModeOK]. split; [lia|]. split; [exact id|]. destruct mv; apply evstep_refl.
      * destruct (eq3_spec st) as [->|Hs3].
        -- destruct (eq2 zr && eq3 ar) eqn:H23.
           ++ apply andb_true_iff in H23 as [Hz Ha]; apply eq2_iff in Hz; apply eq3_iff in Ha; subst.
              cbn [odomStep1Valid odomModeOK odomCfg sweepRM1 encSide].
              split; [lia|]. split; [reflexivity|]. apply relByBool_of_plus.
              rewrite encSide_pushBrL. apply el35_23_loop_plus.
           ++ destruct (eq2 zr && eq2 ar && eq0 kr) eqn:H22.
              ** rewrite !andb_true_iff in H22. destruct H22 as [[Hz Ha] Hk].
                 apply eq2_iff in Hz, Ha; apply eq0_iff in Hk; subst.
                 cbn [odomStep1Valid odomModeOK odomCfg sweepRM1 encSide].
                 split; [lia|]. split; [reflexivity|]. apply relByBool_of_plus.
                 rewrite encSide_pushBrL, !repBlk_1. apply (el35_step 2).
              ** destruct (eq2 zr && eq5 ar && eq0 kr) eqn:H25.
                 --- rewrite !andb_true_iff in H25. destruct H25 as [[Hz Ha] Hk].
                     apply eq2_iff in Hz; apply eq5_iff in Ha; apply eq0_iff in Hk; subst.
                     cbn [odomStep1Valid odomModeOK odomCfg sweepRM1 encSide].
                     split; [lia|]. split; [reflexivity|]. apply relByBool_of_plus.
                     rewrite encSide_pushBrL, !repBlk_1. apply (el35_step 5).
                 --- destruct (eq2 zr && eq8 ar && eq0 kr) eqn:H28.
                     +++ rewrite !andb_true_iff in H28. destruct H28 as [[Hz Ha] Hk].
                         apply eq2_iff in Hz; apply eq8_iff in Ha; apply eq0_iff in Hk; subst.
                         cbn [odomStep1Valid odomModeOK odomCfg sweepRM1 encSide].
                         split; [lia|]. split; [reflexivity|]. apply relByBool_of_plus.
                         rewrite encSide_pushBrL, !repBlk_1. apply (el35_step 8).
                     +++ destruct (eq2 zr && eq0 ar) eqn:H20.
                         *** apply andb_true_iff in H20 as [Hz Ha]; apply eq2_iff in Hz; apply eq0_iff in Ha; subst.
                             destruct (eq0_spec kr) as [->|Hk0].
                             ---- cbn [odomStep1Valid odomModeOK odomCfg sweepRM1 encSide].
                                  split; [lia|]. split; [reflexivity|]. apply relByBool_of_plus.
                                  rewrite encSide_pushBrL, !repBlk_1. apply (el35_step 0).
                             ---- destruct (eq1_spec kr) as [->|Hk1].
                                  ++++ cbn [odomStep1Valid odomModeOK odomCfg sweepRM1 encSide].
                                       split; [exact I|]. split; [reflexivity|]. apply relByBool_of_plus.
                                       rewrite encSide_pushBrL, repBlk_1, repBlk_2.
                                       eapply ptrans; [apply (el35_step 0) | apply (el32_exit 1 0)].
                                  ++++ eapply odomStep1Valid_shift_p; [| apply drain20Node_sound].
                                       cbn [odomCfg sweepRM1 encSide]. rewrite encSide_pushBrL, repBlk_1.
                                       replace (kr + 1) with (2 + (kr - 2 + 1)) by lia.
                                       rewrite repBlk_add, repBlk_2.
                                       eapply ptrans; [apply (el35_step 0) | apply (el32_exit 1 0)].
                         *** cbn [odomStep1Valid odomModeOK]. split; [lia|]. split; [exact id|]. destruct mv; apply evstep_refl.
        -- assert (Hst4 : st = 4) by lia; subst st.
           destruct (eq0 kr && (2 <=? zr)) eqn:Hkr.
           ++ apply andb_true_iff in Hkr as [Hk Hzr]. apply eq0_iff in Hk; apply N.leb_le in Hzr; subst kr.
              cbn [odomStep1Valid odomModeOK odomCfg sweepRM1 encSide].
              split; [exact I|]. split; [reflexivity|]. apply relByBool_of_plus.
              rewrite repBlk_1.
              replace zr with ((zr - 2 + 1) + 1) at 1 by lia. apply el32_exit.
           ++ cbn [odomStep1Valid odomModeOK]. split; [lia|]. split; [exact id|]. destruct mv; apply evstep_refl.
Qed.

Lemma odomStepEL3_00_exit_lem st zr1 ar1 Ls rb :
  st <= 2 ->
  let lz := if eq0 st then 1 else if eq1 st then 4 else 7 in
  cfgEL 3 (sweepRM1 st) (encSide Ls) (encBlk 0 0 (encBlk (zr1 + 1) ar1 rb)) -[ tm_mir ]->+
  cfgAL 0 (encBlk 0 1 (encSide (pushBrL lz 1 0 Ls))) (encBlk 0 2 (encBlk zr1 ar1 rb)).
Proof.
  intro Hst.
  assert (H : st = 0 \/ st = 1 \/ st = 2) by lia.
  destruct H as [->|[->| ->]]; cbn [eq0 eq1 sweepRM1]; rewrite encSide_pushBrL, repBlk_1.
  - apply el34_exit_00.
  - apply el37_exit_00.
  - apply el310_exit_00.
Qed.

Lemma odomStepEL3_00_sound st zr ar kr Rnext Ls mv :
  st <= 2 ->
  odomStep1Valid mv (odomCfg (OMEL3_00 st) Ls (SBr zr ar kr Rnext)) Rnext
    (odomStepEL3_00 st zr ar kr Rnext Ls mv).
Proof.
  intro Hst. unfold odomStepEL3_00.
  destruct (eq0_spec kr) as [->|Hkr].
  - destruct (N.leb_spec 2 zr) as [Hz2|Hz2].
    + cbn [odomStep1Valid odomModeOK odomCfg encSide].
      split; [exact I|]. split; [reflexivity|]. apply relByBool_of_plus.
      rewrite repBlk_1. replace zr with ((zr - 2 + 1) + 1) at 1 by lia.
      apply odomStepEL3_00_exit_lem, Hst.
    + cbn [odomStep1Valid odomModeOK]. split; [exact Hst|]. split; [exact id|]. destruct mv; apply evstep_refl.
  - destruct (eq2 zr && eq0 ar) eqn:H20.
    + apply andb_true_iff in H20 as [Hz Ha]; apply eq2_iff in Hz; apply eq0_iff in Ha; subst.
      eapply odomStep1Valid_shift_p; [| apply drain20Node_sound].
      cbn [odomCfg encSide]. replace (kr + 1) with (1 + (kr - 1 + 1)) by lia.
      rewrite repBlk_add, repBlk_1.
      apply (odomStepEL3_00_exit_lem st 1 0 Ls _ Hst).
    + cbn [odomStep1Valid odomModeOK]. split; [exact Hst|]. split; [exact id|]. destruct mv; apply evstep_refl.
Qed.

Lemma odomStep1_sound mode zr ar kr Rnext Ls mv :
  odomModeOK mode ->
  odomStep1Valid mv (odomCfg mode Ls (SBr zr ar kr Rnext)) Rnext
    (odomStep1 mode zr ar kr Rnext Ls mv).
Proof.
  intro Hm. destruct mode as [|z1 a1|st|st]; cbn [odomStep1].
  - destruct (eq0 kr && negb (eq0 zr)) eqn:Hk.
    + apply andb_true_iff in Hk as [Hk Hz]. apply eq0_iff in Hk.
      destruct (eq0_spec zr) as [->|Hz0]; [discriminate|].
      subst kr. cbn [odomStep1Valid odomModeOK odomCfg encSide].
      split; [exact I|]. split; [exact id|].
      rewrite repBlk_1. replace (zr - 1 + 1) with zr by lia. destruct mv; apply evstep_refl.
    + cbn [odomStep1Valid odomModeOK]. split; [exact I|]. split; [exact id|]. destruct mv; apply evstep_refl.
  - destruct (eq0 z1 && eq0 a1 && eq2 zr && eq0 ar) eqn:Hd.
    + rewrite !andb_true_iff in Hd. destruct Hd as [[[Hz1 Ha1] Hzr] Har].
      apply eq0_iff in Hz1, Ha1, Har; apply eq2_iff in Hzr; subst.
      apply drain20Node_sound.
    + destruct (localAL4ToEL3 Ls z1 a1) as [|has00 stLoc LLoc] eqn:Hloc.
      * cbn [odomStep1Valid odomModeOK]. split; [exact I|]. split; [exact id|]. destruct mv; apply evstep_refl.
      * pose proof (localAL4ToEL3_sound Ls z1 a1 (SBr zr ar kr Rnext) has00 stLoc LLoc Hloc) as HlocR.
        destruct has00; destruct HlocR as [Hst Hr].
        -- eapply odomStep1Valid_shift_p; [exact Hr | apply odomStepEL3_00_sound, Hst].
        -- eapply odomStep1Valid_shift_p; [exact Hr | apply odomStepEL3_sound, Hst].
  - apply odomStepEL3_sound, Hm.
  - apply odomStepEL3_00_sound, Hm.
Qed.

Lemma odomCfg_R_congr mode Ls R1 R2 :
  encSide R1 = encSide R2 -> odomCfg mode Ls R1 = odomCfg mode Ls R2.
Proof. intro H. destruct mode; cbn [odomCfg]; rewrite H; reflexivity. Qed.

Lemma odomStepWR0_sound mode Rnext Ls mv :
  odomModeOK mode ->
  odomStep1Valid mv (odomCfg mode Ls (SWR 0 Rnext)) Rnext
    (odomStepWR0 mode Rnext Ls mv).
Proof.
  intro Hm. unfold odomStepWR0.
  set (R3 := pushBrR 0 0 0 Rnext).
  set (R2 := pushBrR 2 5 0 R3).
  set (R1 := pushBrR 2 0 1 R2).
  assert (H0 : odomCfg mode Ls (SWR 0 Rnext) = odomCfg mode Ls (SBr 2 3 0 R1)).
  { apply odomCfg_R_congr. unfold R1, R2, R3. cbn [encSide].
    rewrite repWord_1, wRWord_eq, !encSide_pushBrR, !repBlk_1, repBlk_2. reflexivity. }
  rewrite H0.
  pose proof (odomStep1_sound mode 2 3 0 R1 Ls mv Hm) as Hs1.
  destruct (odomStep1 mode 2 3 0 R1 Ls mv) as [m1 L1 mv1|m1 L1 R' mv1]; [|exact Hs1].
  destruct Hs1 as [Hm1 [Hmv1 Hr1]].
  assert (Hc1 : odomCfg m1 L1 R1 = odomCfg m1 L1 (SBr 2 0 1 R2))
    by (apply odomCfg_R_congr; unfold R1; rewrite encSide_pushBrR; reflexivity).
  rewrite Hc1 in Hr1.
  pose proof (odomStep1_sound m1 2 0 1 R2 L1 mv1 Hm1) as Hs2.
  destruct (odomStep1 m1 2 0 1 R2 L1 mv1) as [m2 L2 mv2|m2 L2 R' mv2].
  - destruct Hs2 as [Hm2 [Hmv2 Hr2]].
    destruct (relByBool_chain mv mv1 mv2 _ _ _ Hmv1 Hmv2 Hr1 Hr2) as [Hmv12 Hr12].
    assert (Hc2 : odomCfg m2 L2 R2 = odomCfg m2 L2 (SBr 2 5 0 R3))
      by (apply odomCfg_R_congr; unfold R2; rewrite encSide_pushBrR; reflexivity).
    rewrite Hc2 in Hr12.
    pose proof (odomStep1_sound m2 2 5 0 R3 L2 mv2 Hm2) as Hs3.
    destruct (odomStep1 m2 2 5 0 R3 L2 mv2) as [m3 L3 mv3|m3 L3 R' mv3].
    + destruct Hs3 as [Hm3 [Hmv3 Hr3]].
      destruct (relByBool_chain mv mv2 mv3 _ _ _ Hmv12 Hmv3 Hr12 Hr3) as [Hmv123 Hr123].
      assert (Hc3 : odomCfg m3 L3 R3 = odomCfg m3 L3 (SBr 0 0 0 Rnext))
        by (apply odomCfg_R_congr; unfold R3; rewrite encSide_pushBrR; reflexivity).
      rewrite Hc3 in Hr123.
      eapply odomStep1Valid_chain; [exact Hmv123 | exact Hr123 | apply odomStep1_sound, Hm3].
    + eapply odomStep1Valid_chain; [exact Hmv12 | exact Hr12 | exact Hs3].
  - eapply odomStep1Valid_chain; [exact Hmv1 | exact Hr1 | exact Hs2].
Qed.

Lemma sweepOdom1_sound Rtl : forall mode Ls mv,
  odomModeOK mode ->
  odomModeOK (sweepOdom1 Rtl mode Ls mv).(od_mode) /\
  (mv = true -> (sweepOdom1 Rtl mode Ls mv).(od_moved) = true) /\
  relByBool (negb mv && (sweepOdom1 Rtl mode Ls mv).(od_moved))
    (odomCfg mode Ls Rtl)
    (odomCfg (sweepOdom1 Rtl mode Ls mv).(od_mode)
       (sweepOdom1 Rtl mode Ls mv).(od_L) (sweepOdom1 Rtl mode Ls mv).(od_R)).
Proof.
  induction Rtl as [|zr ar kr Rnext IH|km Rnext _|km Rnext IH|fc]; intros mode Ls mv Hm;
    cbn [sweepOdom1].
  - (* SNil *)
    destruct mode as [|z1 a1|st|st]; try (cbn; split; [exact Hm|]; split; [exact id|]; destruct mv; apply evstep_refl).
    destruct (localAL4ToEL3 Ls z1 a1) as [|has00 stLoc LLoc] eqn:Hloc.
    + cbn; split; [exact I|]; split; [exact id|]; destruct mv; apply evstep_refl.
    + pose proof (localAL4ToEL3_sound Ls z1 a1 SNil has00 stLoc LLoc Hloc) as HlocR.
      destruct has00; destruct HlocR as [Hst Hr]; cbn [od_mode od_L od_R od_moved odomModeOK];
        (split; [exact Hst|]; split; [reflexivity|]; apply relByBool_of_plus, Hr).
  - (* SBr *)
    pose proof (odomStep1_sound mode zr ar kr Rnext Ls mv Hm) as H1.
    destruct (odomStep1 mode zr ar kr Rnext Ls mv) as [m' L' mv'|m' L' R' mv'].
    + destruct H1 as [Hm' [Hmv1 Hr1]].
      destruct (IH m' L' mv' Hm') as [Hm2 [Hmv2 Hr2]].
      split; [exact Hm2 | apply (relByBool_chain mv mv' _ _ _ _ Hmv1 Hmv2 Hr1 Hr2)].
    + exact H1.
  - (* SWL *)
    cbn; split; [exact Hm|]; split; [exact id|]; destruct mv; apply evstep_refl.
  - (* SWR *)
    destruct (eq0_spec km) as [->|Hkm]; [|cbn; split; [exact Hm|]; split; [exact id|]; destruct mv; apply evstep_refl].
    pose proof (odomStepWR0_sound mode Rnext Ls mv Hm) as H1.
    destruct (odomStepWR0 mode Rnext Ls mv) as [m' L' mv'|m' L' R' mv'].
    + destruct H1 as [Hm' [Hmv1 Hr1]].
      destruct (IH m' L' mv' Hm') as [Hm2 [Hmv2 Hr2]].
      split; [exact Hm2 | apply (relByBool_chain mv mv' _ _ _ _ Hmv1 Hmv2 Hr1 Hr2)].
    + exact H1.
  - (* SFCR *)
    destruct mode as [|z1 a1|st|st]; try (cbn; split; [exact Hm|]; split; [exact id|]; destruct mv; apply evstep_refl).
    destruct (localAL4ToEL3 Ls z1 a1) as [|has00 stLoc LLoc] eqn:Hloc.
    + cbn; split; [exact I|]; split; [exact id|]; destruct mv; apply evstep_refl.
    + pose proof (localAL4ToEL3_sound Ls z1 a1 (SFCR fc) has00 stLoc LLoc Hloc) as HlocR.
      destruct has00; destruct HlocR as [Hst Hr]; cbn [od_mode od_L od_R od_moved odomModeOK];
        (split; [exact Hst|]; split; [reflexivity|]; apply relByBool_of_plus, Hr).
Qed.

Lemma materializeOdomOut_cfg mode Ls Rs :
  encodeBase (outToBS (materializeOdomOut mode Ls Rs)) = odomCfg mode Ls Rs.
Proof.
  destruct mode; cbn [materializeOdomOut outToBS encodeBase odomCfg];
    rewrite ?encSide_pushBrL, ?encSide_pushBrR, ?repBlk_1; reflexivity.
Qed.

(* ========================================================================== *)
(* Section 6: tryWallL1, tryWallM4, tryRetAL0, tryFastAL0, stepAL0Core, AL8   *)
(* ========================================================================== *)

Lemma encSide_m4ExitHead al L0 :
  encSide (m4ExitHead al L0) =
    encBlk 0 1 (encBlk 1 1 (encBlk 4 1 (encBlk 1 1 (encBlk 4 1
      (encBlk 1 1 (encBlk 1 1 (encBlk 4 1 (encBlk 1 1 (encBlk 1 (al + 3) (encSide L0)))))))))).
Proof.
  unfold m4ExitHead. rewrite !encSide_pushBrL, !repBlk_1, repBlk_2. reflexivity.
Qed.

Lemma finishWallM4Exit_sound km_wR Rrest :
  cfgAL 0 (const S0) (encBlk 0 3 (repWord wRWord (km_wR + 2) (encSide Rrest))) -[ tm_mir ]->+
  encodeBase (outToBS (finishWallM4Exit km_wR Rrest)).
Proof.
  unfold finishWallM4Exit. destruct (eq0_spec km_wR) as [->|Hkm].
  - cbn [outToBS encodeBase]. rewrite encSide_m4ExitHead, !encSide_pushBrR, !repBlk_1.
    cbn [encSide]. rewrite repWord_2_list.
    eapply ptrans; [apply rule_Wall_pre | apply (rule_M4_exit 2)].
  - cbn [outToBS encodeBase]. rewrite encSide_m4ExitHead, encSide_pushWLOpt, !encSide_pushBrR, !repBlk_1.
    set (km := km_wR - 1).
    set (L1 := pushBrL 1 1 1 (pushBrL 4 1 0 (pushBrL 1 1 0 (pushBrL 1 5 0 SNil)))).
    assert (HL1 : encSide L1 = encBlk 1 1 (encBlk 1 1 (encBlk 4 1 (encBlk 1 1 (encBlk 1 5 (const S0)))))).
    { unfold L1. rewrite !encSide_pushBrL, !repBlk_1, repBlk_2. reflexivity. }
    replace (km_wR + 2) with (3 + km) by (unfold km; lia).
    rewrite repWord_add, repWord_3_list.
    eapply ptrans; [apply rule_Wall_pre|].
    eapply ptrans; [apply (rule_M4_one 2)|].
    change (2 + 3) with 5. rewrite <- HL1.
    eapply sp_trans; [apply rule_M4_tail | apply (rule_M4_exit 1)].
Qed.

Lemma isWallL1_eq Ls :
  isWallL1 Ls = true ->
  encSide Ls = encBlk 2 1 (encBlk 1 1 (encBlk 4 1 (encBlk 1 1 (encBlk 1 5 (const S0))))).
Proof.
  destruct Ls as [|z1 a1 k1 s1| | |]; try discriminate.
  destruct s1 as [|z2 a2 k2 s2| | |]; try discriminate.
  destruct s2 as [|z3 a3 k3 s3| | |]; try discriminate.
  destruct s3 as [|z4 a4 k4 s4| | |]; try discriminate.
  destruct s4 as [|z5 a5 k5 s5| | |]; try discriminate.
  destruct s5; cbn [isWallL1]; try discriminate.
  intro H. rewrite !andb_true_iff in H.
  destruct H as [[[[[[[[[[[[[[Hz1 Ha1] Hk1] Hz2] Ha2] Hk2] Hz3] Ha3] Hk3] Hz4] Ha4] Hk4] Hz5] Ha5] Hk5].
  apply eq0_iff in Hk1, Hk2, Hk3, Hk4, Hk5.
  apply eq1_iff in Ha1, Hz2, Ha2, Ha3, Hz4, Ha4, Hz5.
  apply eq2_iff in Hz1. apply eq4_iff in Hz3. apply eq5_iff in Ha5. subst.
  cbn [encSide]. rewrite !repBlk_1. reflexivity.
Qed.

Lemma parseWallL1R_some Rs tail :
  parseWallL1R Rs = WL1RSome tail ->
  encSide Rs = encBlk 0 2 (encBlk 0 0 (encBlk 2 0 (encBlk 2 0 (encBlk 2 5 (encBlk 0 0 (encSide tail)))))).
Proof.
  destruct Rs as [|z1 a1 k1 s1| | |]; try discriminate.
  destruct s1 as [|z2 a2 k2 s2| | |]; try discriminate.
  destruct s2 as [|z3 a3 k3 s3| | |]; try discriminate.
  destruct s3 as [|z4 a4 k4 s4| | |]; try discriminate.
  destruct s4 as [|z5 a5 k5 tail'| | |]; cbn [parseWallL1R]; try discriminate.
  destruct (eq0 z1 && eq2 a1 && eq0 k1 && eq0 z2 && eq0 a2 && eq0 k2 &&
            eq2 z3 && eq0 a3 && eq1 k3 && eq2 z4 && eq5 a4 && eq0 k4 &&
            eq0 z5 && eq0 a5 && eq0 k5) eqn:Hc; [|discriminate].
  intro H; inversion H; subst; clear H.
  rewrite !andb_true_iff in Hc.
  destruct Hc as [[[[[[[[[[[[[[Hz1 Ha1] Hk1] Hz2] Ha2] Hk2] Hz3] Ha3] Hk3] Hz4] Ha4] Hk4] Hz5] Ha5] Hk5].
  apply eq0_iff in Hz1, Hk1, Hz2, Ha2, Hk2, Ha3, Hk4, Hz5, Ha5, Hk5.
  apply eq1_iff in Hk3. apply eq2_iff in Ha1, Hz3, Hz4. apply eq5_iff in Ha4. subst.
  cbn [encSide]. rewrite !repBlk_1, repBlk_2. reflexivity.
Qed.

Lemma tryWallL1_sound Ls Rs out :
  tryWallL1 Ls Rs = Some out ->
  ValidOut (BSSegAL 0 Ls Rs) out.
Proof.
  unfold tryWallL1. intro H.
  destruct (isWallL1 Ls) eqn:HL; [|discriminate].
  destruct (parseWallL1R Rs) as [|tail] eqn:HR; [discriminate|].
  pose proof (isWallL1_eq _ HL) as HLenc.
  pose proof (parseWallL1R_some _ _ HR) as HRenc.
  destruct tail as [|z a k ts|km ts|km Rrest|fc]; inversion H; subst; clear H;
    unfold ValidOut; cbn [encodeBase]; rewrite HLenc, HRenc;
    (eapply ptrans; [apply rule_Wall_L1|]).
  - change (wRWord *> (wRWord *> encSide SNil)) with (repWord wRWord (0 + 2) (encSide SNil)). apply finishWallM4Exit_sound.
  - change (wRWord *> (wRWord *> encSide (SBr z a k ts))) with (repWord wRWord (0 + 2) (encSide (SBr z a k ts))). apply finishWallM4Exit_sound.
  - change (wRWord *> (wRWord *> encSide (SWL km ts))) with (repWord wRWord (0 + 2) (encSide (SWL km ts))). apply finishWallM4Exit_sound.
  - cbn [encSide].
    change (wRWord *> (wRWord *> repWord wRWord (km + 1) (encSide Rrest)))
      with (repWord wRWord 2 (repWord wRWord (km + 1) (encSide Rrest))).
    rewrite <- repWord_add. replace (2 + (km + 1)) with (km + 1 + 2) by lia.
    apply finishWallM4Exit_sound.
  - change (wRWord *> (wRWord *> encSide (SFCR fc))) with (repWord wRWord (0 + 2) (encSide (SFCR fc))). apply finishWallM4Exit_sound.
Qed.

Lemma tryWallM4_sound Ls Rs out :
  tryWallM4 Ls Rs = Some out ->
  ValidOut (BSSegAL 0 Ls Rs) out.
Proof.
  unfold tryWallM4. intro H.
  destruct Ls; try discriminate.
  destruct Rs as [|zr ar kr [| | |km Rrest|]| | |]; try discriminate.
  destruct (eq0 zr && eq3 ar && eq0 kr && negb (eq0 km)) eqn:Hc; [|discriminate].
  rewrite !andb_true_iff in Hc. destruct Hc as [[[Hz Ha] Hk] Hkm].
  apply eq0_iff in Hz, Hk; apply eq3_iff in Ha.
  destruct (eq0_spec km) as [->|Hkm0]; [discriminate|].
  subst zr ar kr. inversion H; subst; clear H.
  unfold ValidOut; cbn [encodeBase encSide]. rewrite repBlk_1.
  replace (km + 1) with (km - 1 + 2) by lia.
  apply finishWallM4Exit_sound.
Qed.

Lemma tryRetAL0_sound Ls Rs out :
  tryRetAL0 Ls Rs = Some out ->
  ValidOut (BSSegAL 0 Ls Rs) out.
Proof.
  unfold tryRetAL0. intro H.
  destruct Rs as [|zr0 ar0 kr0 R1| | |]; try discriminate.
  destruct (eq0 zr0 && eq9 ar0 && eq0 kr0) eqn:Hr09.
  - rewrite !andb_true_iff in Hr09. destruct Hr09 as [[Hz0 Ha0] Hk0].
    apply eq0_iff in Hz0, Hk0; apply eq9_iff in Ha0; subst zr0 ar0 kr0.
    destruct Ls as [|zl0 al0 kl0 Ltl| | |]; try discriminate.
    destruct R1 as [|zr1 ar1 kr1 Rt| | |]; try discriminate.
    destruct (eq2 zl0 && eq1 al0 && eq0 kl0 && eq2 zr1 && eq0 ar1) eqn:Hc; [|discriminate].
    rewrite !andb_true_iff in Hc. destruct Hc as [[[[Hzl Hal] Hkl] Hzr1] Har1].
    apply eq2_iff in Hzl, Hzr1; apply eq1_iff in Hal; apply eq0_iff in Hkl, Har1; subst.
    inversion H; subst; clear H. unfold ValidOut; cbn [encodeBase outToBS].
    change (encSide (SBr 0 9 0 (SBr 2 0 kr1 Rt))) with (encBlk 0 9 (encSide (SBr 2 0 kr1 Rt))).
    rewrite <- (encSide_decTok 2 0 kr1 Rt).
    cbn [encSide]. rewrite !encSide_pushBrL, !repBlk_1. apply rule_R09_gen.
  - destruct (eq0 zr0 && eq2 ar0 && eq0 kr0) eqn:Hr02.
    + rewrite !andb_true_iff in Hr02. destruct Hr02 as [[Hz0 Ha0] Hk0].
      apply eq0_iff in Hz0, Hk0; apply eq2_iff in Ha0; subst zr0 ar0 kr0.
      destruct Ls as [|zl0 al0 kl0 [|zl1 al1 kl1 Ltl| | |]| | |]; try discriminate.
      destruct R1 as [|zr1 ar1 kr1 [|zr2 ar2 kr2 Rt| | |]| | |]; try discriminate.
      destruct (eq3 zl0 && eq2 al0 && eq0 kl0 && eq1 zl1 &&
                eq1 zr1 && eq0 ar1 && eq0 kr1 && eq2 zr2 && eq0 ar2) eqn:Hc; [|discriminate].
      rewrite !andb_true_iff in Hc.
      destruct Hc as [[[[[[[[Hzl0 Hal0] Hkl0] Hzl1] Hzr1] Har1] Hkr1] Hzr2] Har2].
      apply eq3_iff in Hzl0; apply eq2_iff in Hal0, Hzr2; apply eq1_iff in Hzl1, Hzr1;
        apply eq0_iff in Hkl0, Har1, Hkr1, Har2; subst.
      inversion H; subst; clear H. unfold ValidOut; cbn [encodeBase outToBS].
      change (encSide (SBr 3 2 0 (SBr 1 al1 kl1 Ltl))) with (encBlk 3 2 (encSide (SBr 1 al1 kl1 Ltl))).
      change (encSide (SBr 0 2 0 (SBr 1 0 0 (SBr 2 0 kr2 Rt)))) with (encBlk 0 2 (encBlk 1 0 (encSide (SBr 2 0 kr2 Rt)))).
      rewrite <- (encSide_decTok 1 al1 kl1 Ltl), <- (encSide_decTok 2 0 kr2 Rt).
      rewrite !encSide_pushBrR, !repBlk_1. apply rule_R32_1a.
    + destruct (eq0 zr0 && eq0 ar0 && eq0 kr0) eqn:Hr0; [|discriminate].
      rewrite !andb_true_iff in Hr0. destruct Hr0 as [[Hz0 Ha0] Hk0].
      apply eq0_iff in Hz0, Ha0, Hk0; subst zr0 ar0 kr0.
      destruct Ls as [|zl0 al0 kl0 L1| | |]; try discriminate.
      destruct (eq2 zl0 && eq1 al0 && eq0 kl0) eqn:Hl21.
      * rewrite !andb_true_iff in Hl21. destruct Hl21 as [[Hzl0 Hal0] Hkl0].
        apply eq2_iff in Hzl0; apply eq1_iff in Hal0; apply eq0_iff in Hkl0; subst zl0 al0 kl0.
        destruct L1 as [|zl1 al1 kl1 Ltl| | |]; try discriminate.
        destruct (eq1_spec zl1) as [->|Hzl1]; [|discriminate].
        assert (HL : encSide (SBr 2 1 0 (SBr 1 al1 kl1 Ltl)) = encBlk 2 1 (encBlk 1 al1 (encSide (decTok 1 al1 kl1 Ltl)))).
        { change (encSide (SBr 2 1 0 (SBr 1 al1 kl1 Ltl))) with (encBlk 2 1 (encSide (SBr 1 al1 kl1 Ltl))).
          rewrite <- encSide_decTok. reflexivity. }
        destruct R1 as [|zr1 ar1 kr1 [|zr2 ar2 k20 Rt| | |]| | |]; try discriminate.
        destruct (eq2 zr1 && eq3 ar1 && eq0 kr1 && eq2 zr2 && eq0 ar2) eqn:Hr23.
        -- rewrite !andb_true_iff in Hr23. destruct Hr23 as [[[[Hz1 Ha1] Hk1] Hz2] Ha2].
           apply eq2_iff in Hz1, Hz2; apply eq3_iff in Ha1; apply eq0_iff in Hk1, Ha2; subst.
           destruct (popBr1 (decTok 2 0 k20 Rt)) as [|zp ap Rr] eqn:Hp; [discriminate|].
           destruct (eq2_spec zp) as [->|Hzp]; [|discriminate].
           inversion H; subst; clear H. unfold ValidOut; cbn [encodeBase outToBS].
           assert (HR : encSide (SBr 0 0 0 (SBr 2 3 0 (SBr 2 0 k20 Rt))) =
                        encBlk 0 0 (encBlk 2 3 (encBlk 2 0 (encBlk 2 ap (encSide Rr))))).
           { change (encSide (SBr 0 0 0 (SBr 2 3 0 (SBr 2 0 k20 Rt)))) with (encBlk 0 0 (encBlk 2 3 (encSide (SBr 2 0 k20 Rt)))).
             rewrite <- (encSide_decTok 2 0 k20 Rt), (popBr1_ok_enc _ _ _ _ Hp). reflexivity. }
           rewrite HL, HR, !encSide_pushBrR, !repBlk_1. apply rule_R23_gen.
        -- destruct (eq2 zr1 && eq5 ar1 && eq0 kr1 && eq0 zr2 && eq0 ar2 && eq0 k20) eqn:Hr25a; [|discriminate].
           rewrite !andb_true_iff in Hr25a. destruct Hr25a as [[[[[Hz1 Ha1] Hk1] Hz2] Ha2] Hk20].
           apply eq2_iff in Hz1; apply eq5_iff in Ha1; apply eq0_iff in Hk1, Hz2, Ha2, Hk20; subst.
           destruct Rt as [|zr3 ar3 k20' Rt2| | |]; try discriminate.
           destruct (eq2 zr3 && eq0 ar3) eqn:Hr25b; [|discriminate].
           apply andb_true_iff in Hr25b as [Hz3 Ha3]; apply eq2_iff in Hz3; apply eq0_iff in Ha3; subst.
           destruct (popBr1 (decTok 2 0 k20' Rt2)) as [|zp ap Rr] eqn:Hp; [discriminate|].
           destruct (eq2_spec zp) as [->|Hzp]; [|discriminate].
           inversion H; subst; clear H. unfold ValidOut; cbn [encodeBase outToBS].
           assert (HR : encSide (SBr 0 0 0 (SBr 2 5 0 (SBr 0 0 0 (SBr 2 0 k20' Rt2)))) =
                        encBlk 0 0 (encBlk 2 5 (encBlk 0 0 (encBlk 2 0 (encBlk 2 ap (encSide Rr)))))).
           { change (encSide (SBr 0 0 0 (SBr 2 5 0 (SBr 0 0 0 (SBr 2 0 k20' Rt2)))))
               with (encBlk 0 0 (encBlk 2 5 (encBlk 0 0 (encSide (SBr 2 0 k20' Rt2))))).
             rewrite <- (encSide_decTok 2 0 k20' Rt2), (popBr1_ok_enc _ _ _ _ Hp). reflexivity. }
           rewrite HL, HR, !encSide_pushBrR, !repBlk_1, repBlk_2. apply rule_R25_gen.
      * destruct (eq2 zl0 && eq4 al0) eqn:Hl24; [|discriminate].
        apply andb_true_iff in Hl24 as [Hzl0 Hal0]; apply eq2_iff in Hzl0; apply eq4_iff in Hal0; subst.
        destruct R1 as [|zr1 ar1 k20 Rt| | |]; try discriminate.
        destruct (eq2 zr1 && eq0 ar1) eqn:Hr24; [|discriminate].
        apply andb_true_iff in Hr24 as [Hz1 Ha1]; apply eq2_iff in Hz1; apply eq0_iff in Ha1; subst.
        destruct (popBr1 (decTok 2 0 k20 Rt)) as [|zp ap Rr] eqn:Hp; [discriminate|].
        destruct (eq2_spec zp) as [->|Hzp]; [|discriminate].
        inversion H; subst; clear H. unfold ValidOut; cbn [encodeBase outToBS].
        assert (HR : encSide (SBr 0 0 0 (SBr 2 0 k20 Rt)) = encBlk 0 0 (encBlk 2 0 (encBlk 2 ap (encSide Rr)))).
        { change (encSide (SBr 0 0 0 (SBr 2 0 k20 Rt))) with (encBlk 0 0 (encSide (SBr 2 0 k20 Rt))).
          rewrite <- (encSide_decTok 2 0 k20 Rt), (popBr1_ok_enc _ _ _ _ Hp). reflexivity. }
        rewrite <- (encSide_decTok 2 4 kl0 L1), HR, !encSide_pushBrR, !repBlk_1. apply rule_R24.
Qed.

Lemma tryFastAL0_sound Ls Rs out :
  tryFastAL0 Ls Rs = Some out ->
  ValidOut (BSSegAL 0 Ls Rs) out.
Proof.
  unfold tryFastAL0. intro H.
  destruct (tryWallL1 Ls Rs) as [o|] eqn:Hwl1.
  { inversion H; subst. apply tryWallL1_sound, Hwl1. }
  destruct (tryWallM4 Ls Rs) as [o|] eqn:Hw.
  { inversion H; subst. apply tryWallM4_sound, Hw. }
  destruct (tryRetAL0 Ls Rs) as [o|] eqn:Hr.
  { inversion H; subst. apply tryRetAL0_sound, Hr. }
  destruct Rs as [|zr ar kr Rtl| | |]; try discriminate.
  destruct (eq0 zr && eq2 ar && eq2 kr) eqn:Hm4.
  - rewrite !andb_true_iff in Hm4. destruct Hm4 as [[Hz Ha] Hk].
    apply eq0_iff in Hz; apply eq2_iff in Ha, Hk; subst zr ar kr.
    destruct (parseM4L Ls) as [|al m4 Lrest] eqn:HL; [discriminate|].
    destruct (parseM4R Rtl) as [|km Rrest] eqn:HR; [discriminate|].
    inversion H; subst; clear H.
    rewrite (parseM4L_some _ _ _ _ HL), (parseM4R_some _ _ _ HR).
    unfold ValidOut; cbn [encodeBase outToBS].
    assert (HLin : encSide (SBr 0 1 0 (SBr 1 1 0 (SBr 1 4 0 (SBr 1 1 1 (SBr 1 4 0 (SBr 1 1 0 (SBr 4 al m4 Lrest))))))) =
                   m4HeadL (encBlk 4 al (encSide (decTok 4 al m4 Lrest)))).
    { rewrite encSide_decTok. unfold m4HeadL. cbn [encSide]. rewrite !repBlk_1, repBlk_2. reflexivity. }
    assert (HRin : encSide (SBr 0 2 2 (SBr 0 0 0 (SBr 2 5 0 (SBr 0 0 0 (SWR km Rrest))))) =
                   m4HeadR (wRWord *> repWord wRWord km (encSide Rrest))).
    { unfold m4HeadR. cbn [encSide]. rewrite repBlk_3, !repBlk_1, repWord_add1. reflexivity. }
    set (L0 := decTok 4 al m4 Lrest).
    set (L1 := pushBrL 1 1 1 (pushBrL 4 1 0 (pushBrL 1 1 0 (pushBrL 1 (al + 3) 0 L0)))).
    assert (HL1 : encSide L1 = encBlk 1 1 (encBlk 1 1 (encBlk 4 1 (encBlk 1 1 (encBlk 1 (al + 3) (encSide L0)))))).
    { unfold L1. rewrite !encSide_pushBrL, !repBlk_1, repBlk_2. reflexivity. }
    rewrite HLin, HRin, encSide_m4ExitHead, encSide_pushWLOpt, !encSide_pushBrR, !repBlk_1.
    eapply ptrans; [apply (rule_M4_one al)|].
    fold L0. rewrite <- HL1.
    eapply sp_trans; [apply rule_M4_tail | apply (rule_M4_exit 1)].
  - destruct (eq0 zr && eq2 ar && eq0 kr) eqn:Hr020; [|discriminate].
    rewrite !andb_true_iff in Hr020. destruct Hr020 as [[Hz Ha] Hk].
    apply eq0_iff in Hz, Hk; apply eq2_iff in Ha; subst zr ar kr.
    destruct Ls as [|zl0 al0 kl0 Ltail| | |]; try discriminate.
    destruct (eq0 zl0 && eq1 al0 && eq0 kl0 && isNonNilStack Ltail) eqn:Hl010; [|discriminate].
    rewrite !andb_true_iff in Hl010. destruct Hl010 as [[[Hzl Hal] Hkl] _].
    apply eq0_iff in Hzl, Hkl; apply eq1_iff in Hal; subst zl0 al0 kl0.
    destruct (sweepOdom1_sound Rtl OMNone Ltail false I) as [_ [_ HodR]].
    set (od := sweepOdom1 Rtl OMNone Ltail false) in *.
    destruct od.(od_moved) eqn:Hmv.
    + inversion H; subst; clear H.
      cbn [negb andb relByBool odomCfg] in HodR.
      unfold ValidOut. rewrite materializeOdomOut_cfg.
      cbn [encodeBase encSide]. rewrite !repBlk_1. exact HodR.
    + destruct (rHeadZGe1 Rtl) eqn:Hrh; [|discriminate].
      destruct (popBr1 Rtl) as [|zr1 ar1 Rr] eqn:Hp; [discriminate|].
      destruct (eq0_spec zr1) as [->|Hzr]; [discriminate|].
      cbn [negb] in H. inversion H; subst; clear H.
      eapply ValidOut_prepend_p; [| apply stepAL4Core_sound].
      cbn [encodeBase encSide]. rewrite !repBlk_1, (popBr1_ok_enc _ _ _ _ Hp), !encSide_pushBrR, !repBlk_1.
      replace zr1 with ((zr1 - 1) + 1) at 1 by lia. apply odom_entry_gen.
Qed.

Lemma stepAL0Core_sound Ls Rs :
  ValidOut (BSSegAL 0 Ls Rs) (stepAL0Core Ls Rs).
Proof.
  unfold stepAL0Core. destruct (tryFastAL0 Ls Rs) as [out|] eqn:H.
  - apply tryFastAL0_sound, H.
  - apply stepMicroAL_sound.
Qed.

Lemma stepMacroAL8_sound Ls Rs :
  ValidOut (BSSegAL 8 Ls Rs) (stepMacroAL8 Ls Rs).
Proof.
  unfold stepMacroAL8.
  destruct (popBr1 Ls) as [|zl al Ltl] eqn:HpL; [apply stepMicroAL_sound|].
  destruct (eq1 zl && eq1 al) eqn:H11; [|apply stepMicroAL_sound].
  apply andb_true_iff in H11 as [Hz Ha]; apply eq1_iff in Hz, Ha; subst zl al.
  destruct Rs as [|zr0 ar0 kr0 [|zr1 ar1 kr1 Rt| | |]| | |]; try apply stepMicroAL_sound.
  destruct (eq0 zr0 && eq0 ar0 && eq0 kr0 && eq2 zr1 && eq0 ar1) eqn:Hr; [|apply stepMicroAL_sound].
  rewrite !andb_true_iff in Hr. destruct Hr as [[[[Hz0 Ha0] Hk0] Hz1] Ha1].
  apply eq0_iff in Hz0, Ha0, Hk0, Ha1; apply eq2_iff in Hz1; subst.
  unfold ValidOut; cbn [encodeBase outToBS].
  change (encSide (SBr 0 0 0 (SBr 2 0 kr1 Rt))) with (encBlk 0 0 (encSide (SBr 2 0 kr1 Rt))).
  rewrite (popBr1_ok_enc _ _ _ _ HpL), <- (encSide_decTok 2 0 kr1 Rt), !encSide_pushBrR, !repBlk_1.
  apply rule_AL8_11.
Qed.


(* ========================================================================== *)
(* Section 1: FChain Invariants, Determinism, wave_drop9 & Extra RState Rules *)
(* ========================================================================== *)

Lemma fcCOut_pos fc : FChainOK fc -> 0 < fcCOut fc.
Proof.
  induction fc as [|m cOut tail IH|m cOut tail IH]; intro Hok; cbn [FChainOK fcCOut] in *.
  - lia.
  - destruct Hok as [Ht [Hmod Hc]]. specialize (IH Ht). subst cOut. nlia.
  - destruct Hok as [Ht [Hm [Hmod Hc]]]. specialize (IH Ht). subst cOut. nlia.
Qed.

Lemma fcTopAr_ge2 fc : 2 <= fcTopAr fc.
Proof. destruct fc; cbn; lia. Qed.

Lemma fcPush2_ok fc m :
  FChainOK fc -> (fcCOut fc + m) mod 2 = 0 -> FChainOK (fcPush2 fc m).
Proof. intros H Hmod. cbn [fcPush2 FChainOK]. auto. Qed.

Lemma fcPush4_ok fc m :
  FChainOK fc -> 2 <= m -> (fcCOut fc + (m - 2)) mod 4 = 0 -> FChainOK (fcPush4 fc m).
Proof. intros H Hm Hmod. cbn [fcPush4 FChainOK]. auto. Qed.

Lemma mir_step_det c c1 c2 :
  c -[ tm_mir ]-> c1 -> c -[ tm_mir ]-> c2 -> c1 = c2.
Proof.
  intros H1 H2. inversion H1; inversion H2; subst; congruence.
Qed.

Lemma progress_drop_step c0 c1 c2 :
  c0 -[ tm_mir ]-> c1 -> c0 -[ tm_mir ]->+ c2 -> c1 -[ tm_mir ]->* c2.
Proof.
  intros Hs Hp. inversion Hp; subst.
  - pose proof (mir_step_det _ _ _ H Hs); subst. apply evstep_refl.
  - pose proof (mir_step_det _ _ _ H Hs); subst. apply progress_evstep. exact H0.
Qed.

Lemma evstep_drop_step c0 c1 c2 :
  c0 -[ tm_mir ]-> c1 -> c0 <> c2 -> c0 -[ tm_mir ]->* c2 -> c1 -[ tm_mir ]->* c2.
Proof.
  intros Hs Hne Hev. inversion Hev; subst.
  - exfalso; apply Hne; reflexivity.
  - pose proof (mir_step_det _ _ _ H Hs); subst. exact H0.
Qed.

Ltac neq_el34 :=
  intro Heq; inversion Heq;
  try discriminate;
  repeat match goal with
  | H : Cons ?x _ = Cons ?y _ |- _ => inversion H; clear H; try discriminate
  end.

Ltac mir_drop_one H :=
  lazymatch type of H with
  | (?q, (?l, ?s, ?r)) -[ tm_mir ]->+ _ =>
      let res := eval cbv [tm_mir] in (tm_mir (q, s)) in
      lazymatch res with
      | Some (?s', L, ?q') =>
          apply (progress_drop_step _ (q', move_left (l {{s'}} r))) in H;
            [unfold move_left in H; cbn [hd tl] in H | eapply step_left; reflexivity]
      | Some (?s', R, ?q') =>
          apply (progress_drop_step _ (q', move_right (l {{s'}} r))) in H;
            [unfold move_right in H; cbn [hd tl] in H | eapply step_right; reflexivity]
      end
  | (?q, (?l, ?s, ?r)) -[ tm_mir ]->* _ =>
      let res := eval cbv [tm_mir] in (tm_mir (q, s)) in
      lazymatch res with
      | Some (?s', L, ?q') =>
          apply (evstep_drop_step _ (q', move_left (l {{s'}} r))) in H;
            [unfold move_left in H; cbn [hd tl] in H | eapply step_left; reflexivity | neq_el34]
      | Some (?s', R, ?q') =>
          apply (evstep_drop_step _ (q', move_right (l {{s'}} r))) in H;
            [unfold move_right in H; cbn [hd tl] in H | eapply step_right; reflexivity | neq_el34]
      end
  end.

Lemma wave_drop9 z0 a0 lt r0 mid1 :
  cfgAL 4 (encBlk (z0 + 1) a0 lt) (encBlk 0 2 r0) -[ tm_mir ]->+ cfgEL 3 4 mid1 r0 ->
  cfgAL 0 (encBlk z0 a0 lt) (encBlk 0 2 (encBlk 1 2 r0)) -[ tm_mir ]->* cfgEL 3 4 mid1 r0.
Proof.
  intro H.
  unfold cfgAL, cfgEL in H |- *.
  rewrite !encBlk_unfold in H |- *.
  cbn [N.add] in H |- *.
  rewrite (repWord_add1 [S0] z0) in H.
  rewrite ?repWord_0, ?repWord_1, ?repWord_2, ?repWord_3, ?repWord_4, ?repWord_5 in H.
  rewrite ?repWord_0, ?repWord_1, ?repWord_2, ?repWord_3, ?repWord_4, ?repWord_5.
  cbn [Str_app hd tl] in H |- *.
  do 9 (mir_drop_one H).
  exact H.
Qed.

Lemma rule_base_al0_21 (lb : side) :
  cfgAL 0 (encBlk 2 1 lb) (encBlk 0 2 (const S0)) -[ tm_mir ]->+
  cfgAL 2 lb (encBlk 0 0 (encBlk 2 2 (const S0))).
Proof.
  unfold cfgAL. rewrite !encBlk_unfold. norm_rep. mir_steps.
Qed.

Lemma rule_el34_nil (lb : side) :
  cfgEL 3 4 lb (const S0) -[ tm_mir ]->+
  cfgAL 0 (encBlk 2 1 lb) (encBlk 0 2 (const S0)).
Proof.
  unfold cfgEL, cfgAL. rewrite !encBlk_unfold. norm_rep. mir_steps.
Qed.

Ltac solve_rstate_norm n env_e lb_e rb_e rs_e rs'_e :=
  let H := fresh "Hrs" in
  pose proof (checkRState_sound n env_e lb_e rb_e rs_e rs'_e ltac:(vm_cast_no_check (eq_refl true))) as H;
  cbn [encRState encRList evalNE env0 env1 env2 env3] in H;
  rewrite ?N.add_0_r in H;
  exact H.

Lemma rule_el38_20 (lb rb : side) :
  cfgEL 3 8 lb (encBlk 2 0 rb) -[ tm_mir ]->+
  cfgEL 3 2 (encBlk 1 2 (encBlk 2 1 lb)) rb.
Proof.
  solve_rstate_norm 9%nat env0 lb rb
    (RSEL (NC 3) (NC 8) [] [(NC 2, NC 0)])
    (RSEL (NC 3) (NC 2) [(NC 1, NC 2); (NC 2, NC 1)] []).
Qed.

Lemma rule_AL2_12_21_drop (z0 a0 ar : N) (lb rb : side) :
  cfgAL 2 (encBlk 1 2 (encBlk 2 1 (encBlk (z0 + 1) a0 lb))) (encBlk 0 0 (encBlk 2 ar rb)) -[ tm_mir ]->+
  cfgAL 0 (encBlk z0 a0 lb) (encBlk 0 2 (encBlk 1 2 (encBlk 0 0 (encBlk 2 0 (encBlk 2 ar rb))))).
Proof.
  solve_rstate_norm 7%nat (env3 z0 a0 ar) lb rb
    (RSAL (NC 2) [(NC 1, NC 2); (NC 2, NC 1); (NV 0 1, NV 1 0)] [(NC 0, NC 0); (NC 2, NV 2 0)])
    (RSAL (NC 0) [(NV 0 0, NV 1 0)] [(NC 0, NC 2); (NC 1, NC 2); (NC 0, NC 0); (NC 2, NC 0); (NC 2, NV 2 0)]).
Qed.

Lemma rule_wall_h2 (rb : side) :
  cfgAL 5 (encSide wallTail)
    (encBlk 0 0 (encBlk 2 0 (encBlk 2 0 (encBlk 2 5 (encBlk 0 0 rb))))) -[ tm_mir ]->+
  cfgAL 0
    (encBlk 2 1 (encBlk 1 1 (encBlk 4 1 (encBlk 1 1 (encBlk 1 5 (const S0))))))
    (encBlk 0 2 (encBlk 0 0 (encBlk 2 0 (encBlk 2 0 (encBlk 2 5 (encBlk 0 0 rb)))))).
Proof.
  unfold wallTail. cbn [encSide]. rewrite !repBlk_1, repBlk_2.
  solve_rstate_norm 2%nat env0 (const S0) rb
    (RSAL (NC 5) [(NC 1, NC 1); (NC 1, NC 1); (NC 4, NC 1); (NC 1, NC 1); (NC 1, NC 5)]
      [(NC 0, NC 0); (NC 2, NC 0); (NC 2, NC 0); (NC 2, NC 5); (NC 0, NC 0)])
    (RSAL (NC 0) [(NC 2, NC 1); (NC 1, NC 1); (NC 4, NC 1); (NC 1, NC 1); (NC 1, NC 5)]
      [(NC 0, NC 2); (NC 0, NC 0); (NC 2, NC 0); (NC 2, NC 0); (NC 2, NC 5); (NC 0, NC 0)]).
Qed.

Lemma rule_wall_h6 (lb rb : side) :
  cfgAL 0
    (encBlk 0 1 (encBlk 1 1 (encBlk 4 1 (encBlk 1 1 lb))))
    (encBlk 0 2 (encBlk 1 5 (encBlk 0 0 (encBlk 2 3 rb)))) -[ tm_mir ]->+
  cfgEL 3 5
    (encBlk 1 1 (encBlk 1 4 (encBlk 1 1 (encBlk 1 1 (encBlk 1 4 (encBlk 1 1 lb))))))
    rb.
Proof.
  solve_rstate_norm 38%nat env0 lb rb
    (RSAL (NC 0) [(NC 0, NC 1); (NC 1, NC 1); (NC 4, NC 1); (NC 1, NC 1)]
      [(NC 0, NC 2); (NC 1, NC 5); (NC 0, NC 0); (NC 2, NC 3)])
    (RSEL (NC 3) (NC 5) [(NC 1, NC 1); (NC 1, NC 4); (NC 1, NC 1); (NC 1, NC 1); (NC 1, NC 4); (NC 1, NC 1)] []).
Qed.

Lemma encSide_wallTail :
  encSide wallTail = encBlk 1 1 (encBlk 1 1 (encBlk 4 1 (encBlk 1 1 (encBlk 1 5 (const S0))))).
Proof. unfold wallTail. cbn [encSide]. rewrite !repBlk_1, repBlk_2. reflexivity. Qed.

Lemma encSide_wallBaseSt1 km :
  encSide (wallBaseSt1 km) =
    encBlk 1 1 (encBlk 1 4 (repBlk 1 1 2 (encBlk 1 4 (encBlk 1 1 (encBlk 4 1
      (repWord wLWord km (encSide wallTail))))))).
Proof.
  unfold wallBaseSt1. cbn [encSide]. rewrite encSide_pushWLOpt, !repBlk_1. reflexivity.
Qed.

Lemma rule_wall_st1 (km : N) (rb : side) :
  cfgAL 5 (repWord wLWord (km + 1) (encSide wallTail)) (encBlk 0 0 rb) -[ tm_mir ]->+
  cfgEL 3 5 (encSide (wallBaseSt1 km)) rb.
Proof.
  rewrite repWord_add1, encSide_wallBaseSt1.
  eapply ptrans; [apply rule_M5_one|].
  eapply sp_trans; [apply rule_M5_tail|].
  unfold m5TailR.
  eapply ptrans; [apply rule_wall_h2|].
  eapply ptrans; [apply rule_Wall_L1|].
  eapply ptrans; [apply rule_Wall_pre|].
  destruct (eq0_spec km) as [->|Hkm].
  - rewrite !repWord_0.
    eapply ptrans; [apply (rule_M4_exit 2)|].
    rewrite repBlk_2.
    change (2 + 3) with 5. rewrite <- encSide_wallTail. apply rule_wall_h6.
  - replace km with ((km - 1) + 1) by lia. rewrite repWord_add1.
    eapply ptrans; [apply (rule_M4_one 2)|].
    change (2 + 3) with 5. rewrite <- encSide_wallTail.
    eapply sp_trans; [apply rule_M4_tail|].
    eapply ptrans; [apply (rule_M4_exit 1)|].
    change (1 + 3) with 4.
    rewrite <- wLWord_eq, <- repWord_add1.
    rewrite repBlk_2. apply rule_wall_h6.
Qed.

Lemma rule_AL8_1a_gen (a : N) (lb rb : side) :
  cfgAL 8 (encBlk 1 a lb) (encBlk 0 0 rb) -[ tm_mir ]->+
  cfgAL (a + 1) lb (encBlk 0 0 (encBlk 2 6 rb)).
Proof.
  solve_rstate_norm 10%nat (env1 a) lb rb
    (RSAL (NC 8) [(NC 1, NV 0 0)] [(NC 0, NC 0)])
    (RSAL (NV 0 1) [] [(NC 0, NC 0); (NC 2, NC 6)]).
Qed.

Lemma rule_AL11_1a_gen (a : N) (lb rb : side) :
  cfgAL 11 (encBlk 1 a lb) (encBlk 0 0 rb) -[ tm_mir ]->+
  cfgAL (a + 1) lb (encBlk 0 0 (encBlk 2 9 rb)).
Proof.
  solve_rstate_norm 15%nat (env1 a) lb rb
    (RSAL (NC 11) [(NC 1, NV 0 0)] [(NC 0, NC 0)])
    (RSAL (NV 0 1) [] [(NC 0, NC 0); (NC 2, NC 9)]).
Qed.

Lemma el38_step (ar : N) (lb rb : side) :
  cfgEL 3 8 lb (encBlk 2 ar rb) -[ tm_mir ]->+
  cfgEL 3 (ar + 2) (encBlk 1 2 (encBlk 2 1 lb)) rb.
Proof.
  solve_rstate_norm 9%nat (env1 ar) lb rb
    (RSEL (NC 3) (NC 8) [] [(NC 2, NV 0 0)])
    (RSEL (NC 3) (NV 0 2) [(NC 1, NC 2); (NC 2, NC 1)] []).
Qed.

Lemma el311_step (ar : N) (lb rb : side) :
  cfgEL 3 11 lb (encBlk 2 ar rb) -[ tm_mir ]->+
  cfgEL 3 (ar + 2) (encBlk 1 2 (encBlk 5 1 lb)) rb.
Proof.
  solve_rstate_norm 9%nat (env1 ar) lb rb
    (RSEL (NC 3) (NC 11) [] [(NC 2, NV 0 0)])
    (RSEL (NC 3) (NV 0 2) [(NC 1, NC 2); (NC 5, NC 1)] []).
Qed.

Lemma rule_AL2_10a (a ar : N) (lb rb : side) :
  cfgAL 2 (encBlk 10 a lb) (encBlk 0 0 (repBlk 2 0 6 (encBlk 2 ar rb))) -[ tm_mir ]->+
  cfgAL (a + 1) lb (encBlk 0 0 (encBlk 2 11 (repBlk 0 2 6 (encBlk 0 ar rb)))).
Proof.
  change (repBlk 2 0 6 (encBlk 2 ar rb))
    with (encBlk 2 0 (encBlk 2 0 (encBlk 2 0 (encBlk 2 0 (encBlk 2 0 (encBlk 2 0 (encBlk 2 ar rb))))))).
  change (repBlk 0 2 6 (encBlk 0 ar rb))
    with (encBlk 0 2 (encBlk 0 2 (encBlk 0 2 (encBlk 0 2 (encBlk 0 2 (encBlk 0 2 (encBlk 0 ar rb))))))).
  solve_rstate_norm 217%nat (env2 a ar) lb rb
    (RSAL (NC 2) [(NC 10, NV 0 0)] [(NC 0, NC 0); (NC 2, NC 0); (NC 2, NC 0); (NC 2, NC 0); (NC 2, NC 0); (NC 2, NC 0); (NC 2, NC 0); (NC 2, NV 1 0)])
    (RSAL (NV 0 1) [] [(NC 0, NC 0); (NC 2, NC 11); (NC 0, NC 2); (NC 0, NC 2); (NC 0, NC 2); (NC 0, NC 2); (NC 0, NC 2); (NC 0, NC 2); (NC 0, NV 1 0)]).
Qed.

Lemma rule_AL5_7a (a ar : N) (lb rb : side) :
  cfgAL 5 (encBlk 7 a lb) (encBlk 0 0 (repBlk 2 0 5 (encBlk 2 ar rb))) -[ tm_mir ]->+
  cfgAL (a + 1) lb (encBlk 0 0 (encBlk 2 11 (repBlk 0 2 5 (encBlk 0 ar rb)))).
Proof.
  change (repBlk 2 0 5 (encBlk 2 ar rb))
    with (encBlk 2 0 (encBlk 2 0 (encBlk 2 0 (encBlk 2 0 (encBlk 2 0 (encBlk 2 ar rb)))))).
  change (repBlk 0 2 5 (encBlk 0 ar rb))
    with (encBlk 0 2 (encBlk 0 2 (encBlk 0 2 (encBlk 0 2 (encBlk 0 2 (encBlk 0 ar rb)))))).
  solve_rstate_norm 173%nat (env2 a ar) lb rb
    (RSAL (NC 5) [(NC 7, NV 0 0)] [(NC 0, NC 0); (NC 2, NC 0); (NC 2, NC 0); (NC 2, NC 0); (NC 2, NC 0); (NC 2, NC 0); (NC 2, NV 1 0)])
    (RSAL (NV 0 1) [] [(NC 0, NC 0); (NC 2, NC 11); (NC 0, NC 2); (NC 0, NC 2); (NC 0, NC 2); (NC 0, NC 2); (NC 0, NC 2); (NC 0, NV 1 0)]).
Qed.

Lemma rule_AL8_4a (a ar : N) (lb rb : side) :
  cfgAL 8 (encBlk 4 a lb) (encBlk 0 0 (repBlk 2 0 3 (encBlk 2 ar rb))) -[ tm_mir ]->+
  cfgAL (a + 1) lb (encBlk 0 0 (encBlk 2 11 (repBlk 0 2 3 (encBlk 0 ar rb)))).
Proof.
  rewrite !repBlk_3.
  solve_rstate_norm 98%nat (env2 a ar) lb rb
    (RSAL (NC 8) [(NC 4, NV 0 0)] [(NC 0, NC 0); (NC 2, NC 0); (NC 2, NC 0); (NC 2, NC 0); (NC 2, NV 1 0)])
    (RSAL (NV 0 1) [] [(NC 0, NC 0); (NC 2, NC 11); (NC 0, NC 2); (NC 0, NC 2); (NC 0, NC 2); (NC 0, NV 1 0)]).
Qed.

Lemma rule_AL5_4a_25 (a ar : N) (lb rb : side) :
  cfgAL 5 (encBlk 4 a lb) (encBlk 0 0 (encBlk 2 5 (encBlk 0 0 (encBlk 2 0 (encBlk 2 ar rb))))) -[ tm_mir ]->+
  cfgAL (a + 1) lb (encBlk 0 0 (encBlk 2 8 (encBlk 0 5 (encBlk 0 2 (encBlk 0 2 (encBlk 0 ar rb)))))).
Proof.
  solve_rstate_norm 68%nat (env2 a ar) lb rb
    (RSAL (NC 5) [(NC 4, NV 0 0)] [(NC 0, NC 0); (NC 2, NC 5); (NC 0, NC 0); (NC 2, NC 0); (NC 2, NV 1 0)])
    (RSAL (NV 0 1) [] [(NC 0, NC 0); (NC 2, NC 8); (NC 0, NC 5); (NC 0, NC 2); (NC 0, NC 2); (NC 0, NV 1 0)]).
Qed.

Lemma rule_AL2_7a_23_1 (a ar : N) (lb rb : side) :
  cfgAL 2 (encBlk 7 a lb) (encBlk 0 0 (encBlk 2 0 (encBlk 2 3 (encBlk 2 0 (encBlk 2 ar rb))))) -[ tm_mir ]->+
  cfgAL (a + 1) lb (encBlk 0 0 (encBlk 2 8 (encBlk 0 2 (encBlk 0 5 (encBlk 0 2 (encBlk 0 ar rb)))))).
Proof.
  solve_rstate_norm 76%nat (env2 a ar) lb rb
    (RSAL (NC 2) [(NC 7, NV 0 0)] [(NC 0, NC 0); (NC 2, NC 0); (NC 2, NC 3); (NC 2, NC 0); (NC 2, NV 1 0)])
    (RSAL (NV 0 1) [] [(NC 0, NC 0); (NC 2, NC 8); (NC 0, NC 2); (NC 0, NC 5); (NC 0, NC 2); (NC 0, NV 1 0)]).
Qed.

Lemma rule_AL2_7a_23_0 (a ar : N) (lb rb : side) :
  cfgAL 2 (encBlk 7 a lb) (encBlk 0 0 (encBlk 2 3 (encBlk 2 0 (encBlk 2 0 (encBlk 2 0 (encBlk 2 ar rb)))))) -[ tm_mir ]->+
  cfgAL (a + 1) lb (encBlk 0 0 (encBlk 2 8 (encBlk 0 5 (encBlk 0 2 (encBlk 0 2 (encBlk 0 2 (encBlk 0 ar rb))))))).
Proof.
  solve_rstate_norm 113%nat (env2 a ar) lb rb
    (RSAL (NC 2) [(NC 7, NV 0 0)] [(NC 0, NC 0); (NC 2, NC 3); (NC 2, NC 0); (NC 2, NC 0); (NC 2, NC 0); (NC 2, NV 1 0)])
    (RSAL (NV 0 1) [] [(NC 0, NC 0); (NC 2, NC 8); (NC 0, NC 5); (NC 0, NC 2); (NC 0, NC 2); (NC 0, NC 2); (NC 0, NV 1 0)]).
Qed.

Lemma rule_AL2_7a_25_1 (a ar : N) (lb rb : side) :
  cfgAL 2 (encBlk 7 a lb) (encBlk 0 0 (encBlk 2 0 (encBlk 2 5 (encBlk 0 0 (encBlk 2 0 (encBlk 2 ar rb)))))) -[ tm_mir ]->+
  cfgAL (a + 1) lb (encBlk 0 0 (encBlk 2 8 (encBlk 0 2 (encBlk 0 5 (encBlk 0 2 (encBlk 0 2 (encBlk 0 ar rb))))))).
Proof.
  solve_rstate_norm 88%nat (env2 a ar) lb rb
    (RSAL (NC 2) [(NC 7, NV 0 0)] [(NC 0, NC 0); (NC 2, NC 0); (NC 2, NC 5); (NC 0, NC 0); (NC 2, NC 0); (NC 2, NV 1 0)])
    (RSAL (NV 0 1) [] [(NC 0, NC 0); (NC 2, NC 8); (NC 0, NC 2); (NC 0, NC 5); (NC 0, NC 2); (NC 0, NC 2); (NC 0, NV 1 0)]).
Qed.

Lemma rule_AL2_7a_25_0 (a ar : N) (lb rb : side) :
  cfgAL 2 (encBlk 7 a lb) (encBlk 0 0 (encBlk 2 5 (encBlk 0 0 (encBlk 2 0 (encBlk 2 0 (encBlk 2 0 (encBlk 2 ar rb))))))) -[ tm_mir ]->+
  cfgAL (a + 1) lb (encBlk 0 0 (encBlk 2 8 (encBlk 0 5 (encBlk 0 2 (encBlk 0 2 (encBlk 0 2 (encBlk 0 2 (encBlk 0 ar rb)))))))).
Proof.
  solve_rstate_norm 137%nat (env2 a ar) lb rb
    (RSAL (NC 2) [(NC 7, NV 0 0)] [(NC 0, NC 0); (NC 2, NC 5); (NC 0, NC 0); (NC 2, NC 0); (NC 2, NC 0); (NC 2, NC 0); (NC 2, NV 1 0)])
    (RSAL (NV 0 1) [] [(NC 0, NC 0); (NC 2, NC 8); (NC 0, NC 5); (NC 0, NC 2); (NC 0, NC 2); (NC 0, NC 2); (NC 0, NC 2); (NC 0, NV 1 0)]).
Qed.

(* ========================================================================== *)
(* Section 2: Stack Helpers, MultiWaveRel Splitting & Cost-Free WaveSink      *)
(* ========================================================================== *)

Lemma encSide_normWLLocal s : encSide (normWLLocal s) = encSide s.
Proof.
  induction s as [|z a k t IH| | |]; cbn [normWLLocal]; try reflexivity.
  destruct (eq1 z && eq1 a) eqn:H11.
  - apply andb_true_iff in H11 as [Hz Ha]; apply eq1_iff in Hz, Ha; subst.
    rewrite encSide_pushBrL, IH. reflexivity.
  - rewrite encSide_coalBr, IH. reflexivity.
Qed.

Lemma isWallTail_eq s : isWallTail s = true -> s = wallTail.
Proof.
  destruct s as [|z1 a1 k1 s1| | |]; try discriminate.
  destruct s1 as [|z2 a2 k2 s2| | |]; try discriminate.
  destruct s2 as [|z3 a3 k3 s3| | |]; try discriminate.
  destruct s3 as [|z4 a4 k4 s4| | |]; try discriminate.
  destruct s4; cbn [isWallTail]; try discriminate.
  intro H. rewrite !andb_true_iff in H.
  destruct H as [[[[[[[[[[[Hz1 Ha1] Hk1] Hz2] Ha2] Hk2] Hz3] Ha3] Hk3] Hz4] Ha4] Hk4].
  apply eq0_iff in Hk2, Hk3, Hk4.
  apply eq1_iff in Hz1, Ha1, Hk1, Ha2, Hz3, Ha3, Hz4.
  apply eq4_iff in Hz2. apply eq5_iff in Ha4. subst. reflexivity.
Qed.

Lemma startsWith00_spec s :
  startsWith00 s = true -> exists z0 a0 lb, encSide s = encBlk (z0 + 1) a0 lb.
Proof.
  destruct s as [|z a k t|k t| |]; cbn [startsWith00]; try discriminate; intro H.
  - apply N.leb_le in H. exists (z - 1), a, (repBlk z a k (encSide t)).
    cbn [encSide]. rewrite repBlk_add1. replace (z - 1 + 1) with z by lia. reflexivity.
  - exists 0, 1, (encBlk 1 1 (encBlk 4 1 (encBlk 1 1 (encBlk 1 4 (repWord wLWord k (encSide t)))))).
    cbn [encSide]. rewrite repWord_add1, wLWord_eq. reflexivity.
Qed.

Lemma mw_lift_11 m {u x y} (h : MultiWaveRel u x y) :
  MultiWaveRel u (repBlk 1 1 m x) (repBlk 1 1 m y).
Proof.
  induction h as [z|u x1 mid y1 Hw _ IH].
  - apply MW_zero.
  - eapply MW_step; [apply wave_11, Hw | exact IH].
Qed.

Lemma multiWave_split u1 : forall u2 x y,
  MultiWaveRel (u1 + u2) x y ->
  exists mid, MultiWaveRel u1 x mid /\ MultiWaveRel u2 mid y.
Proof.
  induction u1 using N.peano_ind; intros u2 x y Hmw.
  - exists x. split; [apply MW_zero | exact Hmw].
  - assert (H' : MultiWaveRel ((u1 + u2) + 1) x y) by (apply (multiWave_cast (u1 := N.succ u1 + u2)); [lia | exact Hmw]).
    inversion H' as [|u' x0 mid y0 Hw Hrest Heq]; [lia|].
    assert (Hu : u' = u1 + u2) by lia; subst u'.
    destruct (IHu1 u2 mid y Hrest) as [mid2 [Hm1 Hm2]].
    exists mid2. split; [|exact Hm2].
    apply (multiWave_cast (u1 := u1 + 1)); [lia | eapply MW_step; [exact Hw | exact Hm1]].
Qed.

Lemma oneWave_to_ar m ar {x y} rb (hw : WaveRel x y) :
  cfgAL 0 (encBlk 0 1 (repBlk 1 1 m x)) (encBlk 0 2 (encBlk 1 0 (encBlk 2 ar rb))) -[ tm_mir ]->+
  cfgAL 0 (encBlk 0 1 (repBlk 1 1 (m + 1) y)) (encBlk 0 2 (encBlk 1 ar rb)).
Proof.
  eapply ptrans; [apply (odom_entry_gen 0 0)|].
  eapply ptrans; [apply (wave_11 m _ _ hw 0)|].
  eapply ps_trans; [apply (el34_exit_00 1 ar)|].
  rewrite repBlk_add1. apply evstep_refl.
Qed.

Lemma oneWave_last m ar (har : 2 <= ar) {x y} rb (hw : WaveRel x y) :
  cfgAL 0 (encBlk 0 1 (repBlk 1 1 m x)) (encBlk 0 2 (encBlk 1 ar rb)) -[ tm_mir ]->+
  cfgEL 3 (ar + 2) (repBlk 1 1 (m + 1) y) rb.
Proof.
  eapply ptrans; [apply (odom_entry_gen 0 ar)|].
  eapply ptrans; [apply (wave_11 m _ _ hw 0)|].
  pose proof (odom_ret_0 (ar - 2) (repBlk 1 1 m y) rb) as HR.
  replace (ar - 2 + 2) with ar in HR by lia.
  replace (ar - 2 + 4) with (ar + 2) in HR by lia.
  rewrite repBlk_add1. exact HR.
Qed.

Lemma runWaves_20_tail m0 k : forall ar (har : 2 <= ar) x y rb,
  MultiWaveRel (k + 1) x y ->
  cfgAL 0 (encBlk 0 1 (repBlk 1 1 m0 x))
    (encBlk 0 2 (if eq0 k then encBlk 1 ar rb
                 else encBlk 1 0 (repBlk 2 0 (k - 1) (encBlk 2 ar rb)))) -[ tm_mir ]->+
  cfgEL 3 (ar + 2) (repBlk 1 1 (m0 + k + 1) y) rb.
Proof.
  intros ar har x y rb Hmw.
  destruct (eq0_spec k) as [->|Hk].
  - rewrite N.add_0_r. apply oneWave_last; [exact har | apply mw_one_inv, Hmw].
  - set (j := k - 1).
    assert (Hjk : k = j + 1) by (unfold j; lia).
    destruct (multiWave_split j 2 x y ltac:(apply (multiWave_cast (u1 := k + 1)); [lia | exact Hmw])) as [mid1 [H1 H2]].
    destruct (multiWave_split 1 1 mid1 y H2) as [mid2 [Ha Hb]].
    eapply sp_trans; [apply (multiWave_outer H1 m0 (encBlk 2 ar rb))|].
    eapply ptrans; [apply (oneWave_to_ar (m0 + j) ar rb (mw_one_inv Ha))|].
    eapply ps_trans; [apply (oneWave_last (m0 + j + 1) ar har rb (mw_one_inv Hb))|].
    replace (m0 + j + 1 + 1) with (m0 + k + 1) by lia. apply evstep_refl.
Qed.

Definition WaveSink (c ar : N) (rb : side) (goal : side -> Q * tape) : Prop :=
  forall x y, MultiWaveRel c x y -> cfgEL 3 (ar + 2) x rb -[ tm_mir ]->+ goal y.

Lemma el37_slot2_waves {c ar} (har : 2 <= ar) m {rb goal} (hs : WaveSink c ar rb goal) :
  forall x y, MultiWaveRel (m + c) (encBlk 4 1 x) y ->
    cfgEL 3 7 x (encSlot2 m ar rb) -[ tm_mir ]->+ goal (repBlk 1 1 m y).
Proof.
  intros x y Hmw. unfold encSlot2. destruct (eq0_spec m) as [->|Hm].
  - rewrite repBlk_0.
    pose proof (odom_ret_1 (ar - 2) x rb) as HR.
    replace (ar - 2 + 2) with ar in HR by lia.
    replace (ar - 2 + 4) with (ar + 2) in HR by lia.
    eapply ptrans; [exact HR | apply hs, Hmw].
  - destruct (multiWave_split m c _ _ Hmw) as [mid [H1 H2]].
    set (km := m - 1). assert (Hkm : m = km + 1) by (unfold km; lia).
    eapply ptrans; [| apply hs, (mw_lift_11 m H2)].
    destruct (eq0_spec km) as [Hkm0|Hkm'].
    + rewrite Hkm0, repBlk_0.
      eapply ptrans; [apply (el37_exit_00 1 ar)|].
      pose proof (runWaves_20_tail 0 0 ar har _ _ rb ltac:(apply (multiWave_cast (u1 := m)); [lia | exact H1])) as Hrun.
      cbn [eq0 N.eqb] in Hrun. rewrite !repBlk_0 in Hrun.
      eapply ps_trans; [exact Hrun|]. replace m with (0 + 0 + 1) by lia. apply evstep_refl.
    + replace km with ((km - 1) + 1) by lia. rewrite repBlk_add1.
      eapply ptrans; [apply (el37_exit_00 1 0)|].
      pose proof (runWaves_20_tail 0 km ar har _ _ rb ltac:(apply (multiWave_cast (u1 := m)); [lia | exact H1])) as Hrun.
      destruct (eq0_spec km); [lia|]. rewrite repBlk_0 in Hrun.
      eapply ps_trans; [exact Hrun|]. replace (0 + km + 1) with m by lia. apply evstep_refl.
Qed.

Lemma el34_slot2_waves {c ar} (har : 2 <= ar) km {rb goal} (hs : WaveSink c ar rb goal) :
  forall x y, MultiWaveRel (km + c) (encBlk 1 1 x) y ->
    cfgEL 3 4 x (encSlot2 km ar rb) -[ tm_mir ]->+ goal (repBlk 1 1 km y).
Proof.
  intros x y Hmw. unfold encSlot2. destruct (eq0_spec km) as [->|Hkm].
  - rewrite repBlk_0.
    pose proof (odom_ret_0 (ar - 2) x rb) as HR.
    replace (ar - 2 + 2) with ar in HR by lia.
    replace (ar - 2 + 4) with (ar + 2) in HR by lia.
    eapply ptrans; [exact HR | apply hs, Hmw].
  - destruct (multiWave_split km c _ _ Hmw) as [mid [H1 H2]].
    set (k := km - 1). assert (Hk : km = k + 1) by (unfold k; lia).
    eapply ptrans; [| apply hs, (mw_lift_11 km H2)].
    destruct (eq0_spec k) as [Hk0|Hk'].
    + rewrite Hk0, repBlk_0.
      eapply ptrans; [apply (el34_exit_00 1 ar)|].
      pose proof (runWaves_20_tail 0 0 ar har _ _ rb ltac:(apply (multiWave_cast (u1 := km)); [lia | exact H1])) as Hrun.
      cbn [eq0 N.eqb] in Hrun. rewrite !repBlk_0 in Hrun.
      eapply ps_trans; [exact Hrun|]. replace km with (0 + 0 + 1) by lia. apply evstep_refl.
    + replace k with ((k - 1) + 1) by lia. rewrite repBlk_add1.
      eapply ptrans; [apply (el34_exit_00 1 0)|].
      pose proof (runWaves_20_tail 0 k ar har _ _ rb ltac:(apply (multiWave_cast (u1 := km)); [lia | exact H1])) as Hrun.
      destruct (eq0_spec k); [lia|]. rewrite repBlk_0 in Hrun.
      eapply ps_trans; [exact Hrun|]. replace (0 + k + 1) with km by lia. apply evstep_refl.
Qed.

Lemma el32_rep20_waves {c ar} (har : 2 <= ar) m {rb goal} (hs : WaveSink c ar rb goal) :
  forall x y, MultiWaveRel ((m + 1) + c) x y ->
    cfgEL 3 2 x (repBlk 2 0 m (encBlk 2 ar rb)) -[ tm_mir ]->+ goal (repBlk 1 1 (m + 1) y).
Proof.
  intros x y Hmw.
  destruct (multiWave_split (m + 1) c _ _ Hmw) as [mid [H1 H2]].
  eapply ptrans; [| apply hs, (mw_lift_11 (m + 1) H2)].
  destruct (eq0_spec m) as [->|Hm].
  - rewrite repBlk_0.
    eapply ptrans; [apply (el32_exit 1 ar)|].
    pose proof (runWaves_20_tail 0 0 ar har _ _ rb H1) as Hrun.
    cbn [eq0 N.eqb] in Hrun. rewrite !repBlk_0 in Hrun. exact Hrun.
  - replace m with ((m - 1) + 1) by lia. rewrite repBlk_add1.
    eapply ptrans; [apply (el32_exit 1 0)|].
    pose proof (runWaves_20_tail 0 (m - 1 + 1) ar har _ _ rb ltac:(apply (multiWave_cast (u1 := m + 1)); [lia | exact H1])) as Hrun.
    destruct (eq0_spec (m - 1 + 1)); [lia|]. rewrite repBlk_0 in Hrun.
    replace (m - 1 + 1 - 1) with (m - 1) in Hrun by lia.
    eapply ps_trans; [exact Hrun|]. replace (0 + (m - 1 + 1) + 1) with (m - 1 + 1 + 1) by lia. apply evstep_refl.
Qed.

Lemma waveSink_rad2_from0 {c ar} (har : 2 <= ar) m c' r {rb goal}
    (hs : WaveSink c ar rb goal) (hr : r <= 1) (hsum : 2 * c' + r = m + c) :
  WaveSink c' 5 (encSlot2 m ar rb) (fun y => goal (repBlk 1 1 m (encDig2 r y))).
Proof.
  intros x y Hmw.
  pose proof (mw_cycle2 0 Hmw) as Hcyc. rewrite !repBlk_0 in Hcyc.
  assert (Hsuf : MultiWaveRel r (encDig2 0 y) (encDig2 r y)).
  { assert (r = 0 \/ r = 1) as [->| ->] by lia; [apply MW_zero | apply mw_dig2_01]. }
  apply (el37_slot2_waves har m hs).
  apply (multiWave_cast (u1 := 2 * c' + r)); [exact hsum | eapply multiWave_trans; [exact Hcyc | exact Hsuf]].
Qed.

Lemma waveSink_rad4_from0 {c ar} (har : 2 <= ar) km c' r {rb goal}
    (hs : WaveSink c ar rb goal) (hr : r <= 3) (hsum : 4 * c' + r = km + c) :
  WaveSink c' 8 (encBlk 0 2 (encBlk 0 2 (encSlot2 km ar rb)))
    (fun y => goal (repBlk 1 1 (km + 2) (encDig4 r y))).
Proof.
  intros x y Hmw.
  pose proof (mw_cycle4 0 Hmw) as Hcyc. rewrite !repBlk_0 in Hcyc.
  pose proof (mw_rad4_suffix r y hr) as Hsuf.
  assert (Hmw4 : MultiWaveRel (km + c) (encBlk 7 1 x) (encDig4 r y))
    by (apply (multiWave_cast (u1 := 4 * c' + r)); [exact hsum | eapply multiWave_trans; [exact Hcyc | exact Hsuf]]).
  eapply ptrans; [apply (odom_ret_2 0)|].
  eapply ptrans; [apply (odom_ret_0 0)|].
  pose proof (el34_slot2_waves har km hs _ _ (mw_lift_11 2 Hmw4)) as Hel.
  rewrite repBlk_2 in Hel.
  eapply ps_trans; [exact Hel|].
  rewrite <- repBlk_2, <- repBlk_add. apply evstep_refl.
Qed.

Lemma waveSink_ruleA {c ar} (har : 2 <= ar) m c' r {rb goal}
    (hs : WaveSink c ar rb goal) (hr : r <= 3) (hsum : 4 * c' + r = m + c) :
  WaveSink c' 8 (encBlk 0 2 (encSlot2 m ar rb))
    (fun y => goal (repBlk 1 1 (m + 1) (encDig4 r y))).
Proof.
  intros x y Hmw.
  pose proof (mw_cycle4 0 Hmw) as Hcyc. rewrite !repBlk_0 in Hcyc.
  pose proof (mw_rad4_suffix r y hr) as Hsuf.
  assert (Hmw4 : MultiWaveRel (m + c) (encBlk 7 1 x) (encDig4 r y))
    by (apply (multiWave_cast (u1 := 4 * c' + r)); [exact hsum | eapply multiWave_trans; [exact Hcyc | exact Hsuf]]).
  eapply ptrans; [apply (odom_ret_2 0)|].
  pose proof (el34_slot2_waves har m hs _ _ (mw_lift_11 1 Hmw4)) as Hel.
  rewrite repBlk_1 in Hel.
  eapply ps_trans; [exact Hel|].
  rewrite <- repBlk_1, <- repBlk_add. apply evstep_refl.
Qed.

Lemma mw_rad2_from1 c' r {x y} (hr : r <= 1) (hge : 1 <= 2 * c' + r) (hmw : MultiWaveRel c' x y) :
  MultiWaveRel (2 * c' + r - 1) (encDig2 1 x) (encDig2 r y).
Proof.
  destruct (eq0_spec c') as [->|Hc].
  - inversion hmw; [|lia]. subst. assert (r = 1) by lia; subst. apply MW_zero.
  - pose proof (mw_rad2_full 1 0 (c' - 1) r ltac:(lia) hr ltac:(apply (multiWave_cast (u1 := c')); [lia | exact hmw])) as Hfull.
    rewrite !repBlk_0 in Hfull.
    apply (multiWave_cast (u1 := (2 - 1) + 2 * (c' - 1) + r)); [lia | exact Hfull].
Qed.

Lemma mw_rad4_from1 c0 r0 {x y} (hr : r0 <= 3) (hge : 1 <= 4 * c0 + r0) (hmw : MultiWaveRel c0 x y) :
  MultiWaveRel (4 * c0 + r0 - 1) (encDig4 1 x) (encDig4 r0 y).
Proof.
  destruct (eq0_spec c0) as [->|Hc].
  - inversion hmw; [|lia]. subst.
    destruct (eq1_spec r0) as [->|Hr1]; [apply MW_zero|].
    apply (multiWave_cast (u1 := r0 - 1)); [lia | apply mw_rad4_noCarry; lia].
  - pose proof (mw_rad4_full 1 0 (c0 - 1) r0 ltac:(lia) hr ltac:(apply (multiWave_cast (u1 := c0)); [lia | exact hmw])) as Hfull.
    rewrite !repBlk_0 in Hfull.
    apply (multiWave_cast (u1 := (4 - 1) + 4 * (c0 - 1) + r0)); [lia | exact Hfull].
Qed.

Lemma mw_rad8_from1 c0 r0 {x y} (hr : r0 <= 7) (hge : 1 <= 8 * c0 + r0) (hmw : MultiWaveRel c0 x y) :
  MultiWaveRel (8 * c0 + r0 - 1) (encDig8 1 x) (encDig8 r0 y).
Proof.
  destruct (eq0_spec c0) as [->|Hc].
  - inversion hmw; [|lia]. subst.
    destruct (eq1_spec r0) as [->|Hr1]; [apply MW_zero|].
    apply (multiWave_cast (u1 := r0 - 1)); [lia | apply mw_rad8_noCarry; lia].
  - pose proof (mw_rad8_full 1 0 (c0 - 1) r0 ltac:(lia) hr ltac:(apply (multiWave_cast (u1 := c0)); [lia | exact hmw])) as Hfull.
    rewrite !repBlk_0 in Hfull.
    apply (multiWave_cast (u1 := (8 - 1) + 8 * (c0 - 1) + r0)); [lia | exact Hfull].
Qed.

Lemma waveSink_step_rad2 {c ar rb goal} (hs : WaveSink c ar rb goal) :
  WaveSink ((1 + c) / 2) 3 (encBlk 2 ar rb) (fun y => goal (encDig2 ((1 + c) mod 2) y)).
Proof.
  intros x y Hmw.
  eapply ptrans; [apply el35_step | apply hs].
  apply (multiWave_cast (u1 := 2 * ((1 + c) / 2) + (1 + c) mod 2 - 1)); [nlia|].
  apply mw_rad2_from1; [nlia | nlia | exact Hmw].
Qed.

Lemma waveSink_step_rad4 {c ar rb goal} (hs : WaveSink c ar rb goal) :
  WaveSink ((1 + c) / 4) 6 (encBlk 2 ar rb) (fun y => goal (encDig4 ((1 + c) mod 4) y)).
Proof.
  intros x y Hmw.
  eapply ptrans; [apply el38_step | apply hs].
  apply (multiWave_cast (u1 := 4 * ((1 + c) / 4) + (1 + c) mod 4 - 1)); [nlia|].
  apply mw_rad4_from1; [nlia | nlia | exact Hmw].
Qed.

Lemma waveSink_step_rad8 {c ar rb goal} (hs : WaveSink c ar rb goal) :
  WaveSink ((1 + c) / 8) 9 (encBlk 2 ar rb) (fun y => goal (encDig8 ((1 + c) mod 8) y)).
Proof.
  intros x y Hmw.
  eapply ptrans; [apply el311_step | apply hs].
  apply (multiWave_cast (u1 := 8 * ((1 + c) / 8) + (1 + c) mod 8 - 1)); [nlia|].
  apply mw_rad8_from1; [nlia | nlia | exact Hmw].
Qed.

Lemma waveSink1_of_14m {c ar} (har : 2 <= ar) m {rb goal} (hs : WaveSink c ar rb goal) :
  WaveSink ((1 + (m + 1) + c) / 2) 3 (repBlk 2 0 (m + 1) (encBlk 2 ar rb))
    (fun y => goal (repBlk 1 1 (m + 1) (encDig2 ((1 + (m + 1) + c) mod 2) y))).
Proof.
  intros x y Hmw.
  rewrite (repBlk_add1 2 0).
  eapply ptrans; [apply (el35_step 0)|].
  apply (el32_rep20_waves har m hs).
  apply (multiWave_cast (u1 := 2 * ((1 + (m + 1) + c) / 2) + (1 + (m + 1) + c) mod 2 - 1)); [nlia|].
  apply mw_rad2_from1; [nlia | nlia | exact Hmw].
Qed.

Lemma waveSink_rad4_17m {c ar} (har : 2 <= ar) m {rb goal} (hs : WaveSink c ar rb goal) :
  WaveSink ((1 + (m + 1) + c) / 4) 6 (repBlk 2 0 (m + 1) (encBlk 2 ar rb))
    (fun y => goal (repBlk 1 1 (m + 1) (encDig4 ((1 + (m + 1) + c) mod 4) y))).
Proof.
  intros x y Hmw.
  rewrite (repBlk_add1 2 0).
  eapply ptrans; [apply (el38_step 0)|].
  apply (el32_rep20_waves har m hs).
  apply (multiWave_cast (u1 := 4 * ((1 + (m + 1) + c) / 4) + (1 + (m + 1) + c) mod 4 - 1)); [nlia|].
  apply mw_rad4_from1; [nlia | nlia | exact Hmw].
Qed.

Lemma waveSink_rad8_110m {c ar} (har : 2 <= ar) m {rb goal} (hs : WaveSink c ar rb goal) :
  WaveSink ((1 + (m + 1) + c) / 8) 9 (repBlk 2 0 (m + 1) (encBlk 2 ar rb))
    (fun y => goal (repBlk 1 1 (m + 1) (encDig8 ((1 + (m + 1) + c) mod 8) y))).
Proof.
  intros x y Hmw.
  rewrite (repBlk_add1 2 0).
  eapply ptrans; [apply (el311_step 0)|].
  apply (el32_rep20_waves har m hs).
  apply (multiWave_cast (u1 := 8 * ((1 + (m + 1) + c) / 8) + (1 + (m + 1) + c) mod 8 - 1)); [nlia|].
  apply mw_rad8_from1; [nlia | nlia | exact Hmw].
Qed.

Lemma waveSink_rad8_from0 {c ar} (har : 2 <= ar) km d c0 r0 {rb goal}
    (hs : WaveSink c ar rb goal) (hd : 1 <= d) (hr : r0 <= 7) (hsum : 8 * c0 + r0 = km + c) :
  WaveSink c0 11 (repBlk 0 2 d (encSlot2 km ar rb))
    (fun y => goal (repBlk 1 1 (km + d) (encDig8 r0 y))).
Proof.
  intros x y Hmw.
  pose proof (mw_cycle8 0 Hmw) as Hcyc. rewrite !repBlk_0 in Hcyc.
  pose proof (mw_rad8_suffix r0 y hr) as Hsuf.
  assert (Hmw8 : MultiWaveRel (km + c) (encBlk 10 1 x) (encDig8 r0 y))
    by (apply (multiWave_cast (u1 := 8 * c0 + r0)); [exact hsum | eapply multiWave_trans; [exact Hcyc | exact Hsuf]]).
  set (dm := d - 1). assert (Hd : d = dm + 1) by (unfold dm; lia).
  rewrite Hd, repBlk_add1.
  eapply ptrans; [apply (odom_ret_3 0)|].
  eapply sp_trans; [apply el34_02_loop|].
  pose proof (mw_lift_11 (dm + 1) Hmw8) as Hup. rewrite repBlk_add1 in Hup.
  pose proof (el34_slot2_waves har km hs _ _ Hup) as Hel.
  eapply ps_trans; [exact Hel|].
  rewrite <- repBlk_add. apply evstep_refl.
Qed.

Lemma waveSink_r24_g0 {c ar} (har : 2 <= ar) km d {rb goal}
    (hs : WaveSink c ar rb goal) (hd : 1 <= d) :
  WaveSink (((km + c) / 2) / 4) 8 (encBlk 0 5 (repBlk 0 2 d (encSlot2 km ar rb)))
    (fun y => goal (repBlk 1 1 (km + d) (encDig2 ((km + c) mod 2) (encDig4 (((km + c) / 2) mod 4) y)))).
Proof.
  intros x y Hmw.
  set (tot0 := km + c). set (c0 := tot0 / 2). set (r0 := tot0 mod 2).
  set (c1 := c0 / 4). set (r1 := c0 mod 4).
  pose proof (mw_cycle4 0 Hmw) as Hc4. rewrite !repBlk_0 in Hc4.
  assert (Hr1 : r1 <= 3) by (unfold r1; nlia).
  assert (Hmw4 : MultiWaveRel c0 (encBlk 7 1 x) (encDig4 r1 y)).
  { apply (multiWave_cast (u1 := 4 * c1 + r1)); [unfold c1, r1; nlia|].
    eapply multiWave_trans; [exact Hc4 | apply mw_rad4_suffix, Hr1]. }
  pose proof (mw_cycle2 0 Hmw4) as Hc2. rewrite !repBlk_0 in Hc2.
  assert (Hsuf2 : MultiWaveRel r0 (encDig2 0 (encDig4 r1 y)) (encDig2 r0 (encDig4 r1 y))).
  { assert (r0 = 0 \/ r0 = 1) as [Hr0|Hr0] by (unfold r0; nlia); rewrite Hr0; [apply MW_zero | apply mw_dig2_01]. }
  assert (Hmw2 : MultiWaveRel tot0 (encBlk 4 1 (encBlk 7 1 x)) (encDig2 r0 (encDig4 r1 y))).
  { apply (multiWave_cast (u1 := 2 * c0 + r0)); [unfold c0, r0; nlia | eapply multiWave_trans; [exact Hc2 | exact Hsuf2]]. }
  set (dm := d - 1). assert (Hd : d = dm + 1) by (unfold dm; lia).
  rewrite Hd.
  eapply ptrans; [apply (odom_ret_2 3)|].
  rewrite repBlk_add1.
  eapply ptrans; [apply (odom_ret_1 0)|].
  eapply sp_trans; [apply el34_02_loop|].
  pose proof (mw_lift_11 (dm + 1) Hmw2) as Hup. rewrite repBlk_add1 in Hup.
  pose proof (el34_slot2_waves har km hs _ _ Hup) as Hel.
  eapply ps_trans; [exact Hel|].
  rewrite <- repBlk_add. apply evstep_refl.
Qed.

Lemma waveSink_r24_g1 {c ar} (har : 2 <= ar) km d {rb goal}
    (hs : WaveSink c ar rb goal) (hd : 1 <= d) :
  WaveSink (((km + c) / 2) / 4) 8 (encBlk 0 2 (encBlk 0 5 (repBlk 0 2 d (encSlot2 km ar rb))))
    (fun y => goal (repBlk 1 1 (km + d) (encDig2 ((km + c) mod 2) (encBlk 1 1 (encDig4 (((km + c) / 2) mod 4) y))))).
Proof.
  intros x y Hmw.
  set (tot0 := km + c). set (c0 := tot0 / 2). set (r0 := tot0 mod 2).
  set (c1 := c0 / 4). set (r1 := c0 mod 4).
  pose proof (mw_cycle4 0 Hmw) as Hc4. rewrite !repBlk_0 in Hc4.
  assert (Hr1 : r1 <= 3) by (unfold r1; nlia).
  assert (Hmw4 : MultiWaveRel c0 (encBlk 7 1 x) (encDig4 r1 y)).
  { apply (multiWave_cast (u1 := 4 * c1 + r1)); [unfold c1, r1; nlia|].
    eapply multiWave_trans; [exact Hc4 | apply mw_rad4_suffix, Hr1]. }
  pose proof (mw_lift_11 1 Hmw4) as Hmw4L. rewrite !repBlk_1 in Hmw4L.
  pose proof (mw_cycle2 0 Hmw4L) as Hc2. rewrite !repBlk_0 in Hc2.
  assert (Hsuf2 : MultiWaveRel r0 (encDig2 0 (encBlk 1 1 (encDig4 r1 y))) (encDig2 r0 (encBlk 1 1 (encDig4 r1 y)))).
  { assert (r0 = 0 \/ r0 = 1) as [Hr0|Hr0] by (unfold r0; nlia); rewrite Hr0; [apply MW_zero | apply mw_dig2_01]. }
  assert (Hmw2 : MultiWaveRel tot0 (encBlk 4 1 (encBlk 1 1 (encBlk 7 1 x))) (encDig2 r0 (encBlk 1 1 (encDig4 r1 y)))).
  { apply (multiWave_cast (u1 := 2 * c0 + r0)); [unfold c0, r0; nlia | eapply multiWave_trans; [exact Hc2 | exact Hsuf2]]. }
  set (dm := d - 1). assert (Hd : d = dm + 1) by (unfold dm; lia).
  rewrite Hd.
  eapply ptrans; [apply (odom_ret_2 0)|].
  eapply ptrans; [apply (odom_ret_0 3)|].
  rewrite repBlk_add1.
  eapply ptrans; [apply (odom_ret_1 0)|].
  eapply sp_trans; [apply el34_02_loop|].
  pose proof (mw_lift_11 (dm + 1) Hmw2) as Hup. rewrite repBlk_add1 in Hup.
  pose proof (el34_slot2_waves har km hs _ _ Hup) as Hel.
  eapply ps_trans; [exact Hel|].
  rewrite <- repBlk_add. apply evstep_refl.
Qed.

Lemma waveSink_of_base :
  WaveSink 1 5 (encFCR FCBase) (fun y => cfgAL 0 (encFCL FCBase y) (encBlk 0 2 (const S0))).
Proof.
  intros x y Hmw.
  pose proof (mw_cycle2 0 Hmw) as Hcyc. rewrite !repBlk_0 in Hcyc.
  cbn [encFCR encFCROnto encFCL]. rewrite repBlk_1.
  eapply ptrans; [apply (el37_exit_00 1 0)|].
  pose proof (runWaves_20_tail 0 1 2 ltac:(lia) _ _ (const S0) Hcyc) as Hrun.
  cbn [eq0 N.eqb] in Hrun. rewrite !repBlk_0 in Hrun.
  eapply ptrans; [exact Hrun | apply rule_el34_nil].
Qed.

Lemma fcEntry_sound fc : forall lb, FChainOK fc ->
  cfgAL 0 (encFCL fc lb) (encBlk 0 2 (const S0)) -[ tm_mir ]->+
  cfgAL 2 lb (encBlk 0 0 (encBlk 2 (fcTopAr fc) (encFCR fc))).
Proof.
  induction fc as [|m cOut prev IH|m cOut prev IH]; intros lb Hok;
    cbn [encFCL encFCR encFCROnto fcTopAr FChainOK] in *.
  - eapply ptrans; [apply rule_base_al0_21|].
    eapply sp_trans; [apply rule_M6_tail|].
    rewrite repBlk_2. apply (rule_AL2_4a 1 0).
  - destruct Hok as [Hprev _].
    eapply ptrans; [apply (IH _ Hprev)|].
    unfold encSlot2. destruct (eq0_spec m) as [->|Hm].
    + rewrite repBlk_0. apply (rule_AL2_4a 1).
    + eapply sp_trans; [apply rule_M6_tail|].
      replace m with ((m - 1) + 1) at 1 by lia. rewrite repBlk_add1.
      apply (rule_AL2_4a 1 0).
  - destruct Hok as [Hprev [Hm _]].
    eapply ptrans; [apply (IH _ Hprev)|].
    eapply sp_trans; [apply rule_M6_tail|].
    unfold encSlot2. set (km := m - 2). assert (Hkm : m = 2 + km) by (unfold km; lia).
    rewrite Hkm, repBlk_add, repBlk_2.
    destruct (eq0_spec km) as [->|Hkm0].
    + rewrite repBlk_0. apply (rule_AL2_7a 1).
    + replace km with ((km - 1) + 1) at 1 by lia. rewrite repBlk_add1.
      apply (rule_AL2_7a 1 0).
Qed.

Lemma fcExit_sound fc : FChainOK fc ->
  WaveSink (fcCOut fc) (fcTopAr fc) (encFCR fc)
    (fun y => cfgAL 0 (encFCL fc y) (encBlk 0 2 (const S0))).
Proof.
  induction fc as [|m cOut prev IH|m cOut prev IH]; intro Hok; cbn [FChainOK fcCOut fcTopAr encFCR encFCROnto encFCL] in *.
  - apply waveSink_of_base.
  - destruct Hok as [Hprev [Hmod Hc]]. subst cOut.
    intros x y Hmw.
    apply (waveSink_rad2_from0 (fcTopAr_ge2 prev) m ((fcCOut prev + m) / 2) 0 (IH Hprev) ltac:(lia) ltac:(nlia) _ _ Hmw).
  - destruct Hok as [Hprev [Hm [Hmod Hc]]]. subst cOut.
    intros x y Hmw.
    pose proof (waveSink_rad4_from0 (fcTopAr_ge2 prev) (m - 2) ((fcCOut prev + (m - 2)) / 4) 0 (IH Hprev) ltac:(lia) ltac:(nlia) _ _ Hmw) as H.
    replace (m - 2 + 2) with m in H by lia. exact H.
Qed.

(* ========================================================================== *)
(* Section 3: absorb41_all, absorbSlots, run41/14/WLRip, stepRip_sound        *)
(* ========================================================================== *)

Lemma absorb41_go_spec p : forall fc k,
  FChainOK fc -> fcCOut fc = Npos p ->
  let '(fc', orem) := absorb41_go p fc k in
  FChainOK fc' /\
  match orem with
  | None => forall lb, encFCL fc' lb = encFCL fc (repBlk 4 1 (k + 1) lb)
  | Some rem => forall tl, encFCL fc' (encSide (SBr 4 1 rem tl)) = encFCL fc (repBlk 4 1 (k + 1) (encSide tl))
  end.
Proof.
  induction p as [p IH|p IH|]; intros fc k Hok Hc; cbn [absorb41_go].
  - split; [exact Hok | intro tl; reflexivity].
  - set (fc' := fcPush2 fc 0).
    assert (Hok' : FChainOK fc').
    { apply fcPush2_ok; [exact Hok | rewrite Hc; nlia]. }
    assert (Hc' : fcCOut fc' = Npos p).
    { unfold fc'. cbn [fcPush2 fcCOut]. rewrite Hc. nlia. }
    destruct k as [|kp].
    + split; [exact Hok'|]. intro lb. unfold fc'; cbn [fcPush2 encFCL]. rewrite repBlk_0, repBlk_1. reflexivity.
    + specialize (IH fc' (Npos kp - 1) Hok' Hc').
      destruct (absorb41_go p fc' (Npos kp - 1)) as [fc2 [rem|]] eqn:Hgo;
        destruct IH as [Hok2 Henc]; split; [exact Hok2 | | exact Hok2 |].
      * intro tl. rewrite Henc. unfold fc'; cbn [fcPush2 encFCL]. rewrite repBlk_0.
        replace (Npos kp - 1 + 1) with (Npos kp) by lia. rewrite <- repBlk_add1. reflexivity.
      * intro lb. rewrite Henc. unfold fc'; cbn [fcPush2 encFCL]. rewrite repBlk_0.
        replace (Npos kp - 1 + 1) with (Npos kp) by lia. rewrite <- repBlk_add1. reflexivity.
  - split; [exact Hok | intro tl; reflexivity].
Qed.

Lemma absorb41_all_spec fc k :
  FChainOK fc ->
  let '(fc', orem) := absorb41_all fc k in
  FChainOK fc' /\
  match orem with
  | None => forall lb, encFCL fc' lb = encFCL fc (repBlk 4 1 (k + 1) lb)
  | Some rem => forall tl, encFCL fc' (encSide (SBr 4 1 rem tl)) = encFCL fc (repBlk 4 1 (k + 1) (encSide tl))
  end.
Proof.
  intro Hok. unfold absorb41_all.
  destruct (fcCOut fc) as [|p] eqn:Hc.
  - pose proof (fcCOut_pos fc Hok). lia.
  - apply absorb41_go_spec; assumption.
Qed.

Fixpoint stackDepth (s : Stack) : nat :=
  match s with
  | SNil => O
  | SBr _ _ _ tl => S (stackDepth tl)
  | SWL _ tl => S (stackDepth tl)
  | SWR _ tl => S (stackDepth tl)
  | SFCR _ => O
  end.

Lemma absorbSlots_ok_enc_n n : forall s fc,
  (stackDepth s <= n)%nat ->
  FChainOK fc -> StackOK s ->
  FChainOK (fst (absorbSlots fc s)) /\
  StackOK (snd (absorbSlots fc s)) /\
  encFCL (fst (absorbSlots fc s)) (encSide (snd (absorbSlots fc s))) = encFCL fc (encSide s).
Proof.
  induction n as [|n IH]; intros s fc Hdep Hok Hsok.
  - destruct s; cbn [stackDepth] in Hdep; try lia; cbn [absorbSlots fst snd]; auto.
  - destruct s as [|z a km rest| | |]; try (cbn [absorbSlots fst snd]; auto).
    cbn [stackDepth] in Hdep. cbn [StackOK] in Hsok. cbn [absorbSlots].
    destruct (eq1 z && eq1 a) eqn:H11.
    + apply andb_true_iff in H11 as [Hz Ha]; apply eq1_iff in Hz, Ha; subst z a.
      destruct rest as [|z0 a0 k0 tl| | |]; try (cbn [fst snd]; auto).
      cbn [stackDepth] in Hdep. cbn [StackOK] in Hsok.
      destruct (eq4 z0 && eq1 a0) eqn:H41.
      * apply andb_true_iff in H41 as [Hz0 Ha0]; apply eq4_iff in Hz0; apply eq1_iff in Ha0; subst z0 a0.
        destruct (eq0_spec ((fcCOut fc + (km + 1)) mod 2)) as [Hmod|Hmod]; [|cbn [fst snd]; auto].
        set (fc1 := fcPush2 fc (km + 1)).
        assert (Hok1 : FChainOK fc1) by (apply fcPush2_ok; assumption).
        destruct (eq0_spec k0) as [->|Hk0].
        -- destruct (IH tl fc1 ltac:(lia) Hok1 Hsok) as [H1 [H2 H3]].
           split; [exact H1|]. split; [exact H2|].
           rewrite H3. unfold fc1; cbn [fcPush2 encFCL encSide]. rewrite repBlk_1. reflexivity.
        -- pose proof (absorb41_all_spec fc1 (k0 - 1) Hok1) as Ha.
           destruct (absorb41_all fc1 (k0 - 1)) as [fc2 [rem|]] eqn:Habs.
           ++ destruct Ha as [Hok2 Henc2]. cbn [fst snd StackOK].
              split; [exact Hok2|]. split; [exact Hsok|].
              rewrite Henc2. unfold fc1; cbn [fcPush2 encFCL encSide].
              replace (k0 - 1 + 1) with k0 by lia. rewrite <- repBlk_add1. reflexivity.
           ++ destruct Ha as [Hok2 Henc2].
              destruct (IH tl fc2 ltac:(lia) Hok2 Hsok) as [H1 [H2 H3]].
              split; [exact H1|]. split; [exact H2|].
              rewrite H3, Henc2. unfold fc1; cbn [fcPush2 encFCL encSide].
              replace (k0 - 1 + 1) with k0 by lia. rewrite <- repBlk_add1. reflexivity.
      * destruct (eq7 z0 && eq1 a0) eqn:H71; [|cbn [fst snd]; auto].
        apply andb_true_iff in H71 as [Hz0 Ha0]; apply eq7_iff in Hz0; apply eq1_iff in Ha0; subst z0 a0.
        destruct (N.leb_spec 1 km) as [Hkm1|Hkm1]; [|cbn [fst snd]; auto].
        destruct (eq0_spec ((fcCOut fc + (km + 1 - 2)) mod 4)) as [Hmod|Hmod]; [|cbn [fst snd]; auto].
        set (fc1 := fcPush4 fc (km + 1)).
        assert (Hok1 : FChainOK fc1) by (apply fcPush4_ok; [exact Hok | lia | exact Hmod]).
        destruct (eq0_spec k0) as [->|Hk0].
        -- destruct (IH tl fc1 ltac:(lia) Hok1 Hsok) as [H1 [H2 H3]].
           split; [exact H1|]. split; [exact H2|].
           rewrite H3. unfold fc1; cbn [fcPush4 encFCL encSide]. rewrite repBlk_1. reflexivity.
        -- cbn [fst snd StackOK]. split; [exact Hok1|]. split; [exact Hsok|].
           unfold fc1; cbn [fcPush4 encFCL encSide].
           replace (k0 - 1 + 1) with k0 by lia. rewrite <- repBlk_add1. reflexivity.
    + destruct (eq4 z && eq1 a) eqn:H41; [|cbn [fst snd]; auto].
      apply andb_true_iff in H41 as [Hz Ha]; apply eq4_iff in Hz; apply eq1_iff in Ha; subst z a.
      destruct (eq0_spec ((fcCOut fc + 0) mod 2)) as [Hmod|Hmod]; [|cbn [fst snd]; auto].
      set (fc1 := fcPush2 fc 0).
      assert (Hok1 : FChainOK fc1) by (apply fcPush2_ok; assumption).
      destruct (eq0_spec km) as [->|Hkm0].
      * destruct (IH rest fc1 ltac:(lia) Hok1 Hsok) as [H1 [H2 H3]].
        split; [exact H1|]. split; [exact H2|].
        rewrite H3. unfold fc1; cbn [fcPush2 encFCL encSide]. rewrite repBlk_0, repBlk_1. reflexivity.
      * pose proof (absorb41_all_spec fc1 (km - 1) Hok1) as Ha.
        destruct (absorb41_all fc1 (km - 1)) as [fc2 [rem|]] eqn:Habs.
        -- destruct Ha as [Hok2 Henc2]. cbn [fst snd StackOK].
           split; [exact Hok2|]. split; [exact Hsok|].
           rewrite Henc2. unfold fc1; cbn [fcPush2 encFCL encSide]. rewrite repBlk_0.
           replace (km - 1 + 1) with km by lia. rewrite <- repBlk_add1. reflexivity.
        -- destruct Ha as [Hok2 Henc2].
           destruct (IH rest fc2 ltac:(lia) Hok2 Hsok) as [H1 [H2 H3]].
           split; [exact H1|]. split; [exact H2|].
           rewrite H3, Henc2. unfold fc1; cbn [fcPush2 encFCL encSide]. rewrite repBlk_0.
           replace (km - 1 + 1) with km by lia. rewrite <- repBlk_add1. reflexivity.
Qed.

Lemma absorbSlots_ok_enc fc s :
  FChainOK fc -> StackOK s ->
  FChainOK (fst (absorbSlots fc s)) /\
  StackOK (snd (absorbSlots fc s)) /\
  encFCL (fst (absorbSlots fc s)) (encSide (snd (absorbSlots fc s))) = encFCL fc (encSide s).
Proof. intros Hok Hsok. apply (absorbSlots_ok_enc_n (stackDepth s)); auto. Qed.

Lemma encSide_pushR2RevList rs : forall tl,
  encSide (pushR2RevList rs tl) =
    fold_left (fun acc r => encDig2 r acc) rs (encSide tl).
Proof.
  induction rs as [|r rs' IH]; intro tl; cbn [pushR2RevList fold_left]; [reflexivity|].
  rewrite IH, encSide_pushDig2. reflexivity.
Qed.

Lemma encSide_pushWLOutRev rs : forall tl,
  encSide (pushWLOutRev rs tl) =
    fold_left (fun acc p => encBlk 1 1 (encDig2 (fst p) (repBlk 1 1 2 (encDig2 (snd p) acc)))) rs (encSide tl).
Proof.
  induction rs as [|[r0 r1] rs' IH]; intro tl; cbn [pushWLOutRev fold_left]; [reflexivity|].
  rewrite IH, encSide_push11L, encSide_pushDig2, encSide_push11L, encSide_pushDig2, repBlk_1. reflexivity.
Qed.

Lemma run41Rip_acc j : forall c acc,
  N.iter j run41RipStep (c, acc) = (fst (run41Rip j c), snd (run41Rip j c) ++ acc).
Proof.
  induction j using N.peano_ind; intros c acc.
  - unfold run41Rip. cbn. reflexivity.
  - unfold run41Rip. rewrite !N.iter_succ. fold (run41Rip j c).
    rewrite IHj. destruct (run41Rip j c) as [c' rs]. reflexivity.
Qed.

Lemma run41Rip_succ j c :
  run41Rip (N.succ j) c = (fst (run41Rip j (c / 2)), snd (run41Rip j (c / 2)) ++ [c mod 2]).
Proof.
  unfold run41Rip at 1. rewrite N.iter_succ_r. cbn [run41RipStep].
  apply run41Rip_acc.
Qed.

Lemma run14Rip_acc j : forall c acc,
  N.iter j run14RipStep (c, acc) = (fst (run14Rip j c), snd (run14Rip j c) ++ acc).
Proof.
  induction j using N.peano_ind; intros c acc.
  - unfold run14Rip. cbn. reflexivity.
  - unfold run14Rip. rewrite !N.iter_succ. fold (run14Rip j c).
    rewrite IHj. destruct (run14Rip j c) as [c' rs]. reflexivity.
Qed.

Lemma run14Rip_succ j c :
  run14Rip (N.succ j) c = (fst (run14Rip j ((1 + c) / 2)), snd (run14Rip j ((1 + c) / 2)) ++ [(1 + c) mod 2]).
Proof.
  unfold run14Rip at 1. rewrite N.iter_succ_r. cbn [run14RipStep].
  apply run14Rip_acc.
Qed.

Lemma runWLRip_acc j : forall c acc,
  N.iter j runWLRipStep (c, acc) = (fst (runWLRip j c), snd (runWLRip j c) ++ acc).
Proof.
  induction j using N.peano_ind; intros c acc.
  - unfold runWLRip. cbn. reflexivity.
  - unfold runWLRip. rewrite !N.iter_succ. fold (runWLRip j c).
    rewrite IHj. destruct (runWLRip j c) as [c' rs]. reflexivity.
Qed.

Lemma runWLRip_succ j c :
  runWLRip (N.succ j) c =
    (fst (runWLRip j ((3 + (1 + c) / 2) / 2)),
     snd (runWLRip j ((3 + (1 + c) / 2) / 2)) ++ [((1 + c) mod 2, (3 + (1 + c) / 2) mod 2)]).
Proof.
  unfold runWLRip at 1. rewrite N.iter_succ_r. cbn [runWLRipStep].
  apply runWLRip_acc.
Qed.

Lemma run41Rip_sound j : forall c ar rb goal tl,
  2 <= ar -> WaveSink c ar rb goal ->
  exists ar' rb', 2 <= ar' /\
    cfgAL 2 (repBlk 4 1 j tl) (encBlk 0 0 (encBlk 2 ar rb)) -[ tm_mir ]->*
    cfgAL 2 tl (encBlk 0 0 (encBlk 2 ar' rb')) /\
    WaveSink (fst (run41Rip j c)) ar' rb'
      (fun y => goal (fold_left (fun acc r => encDig2 r acc) (snd (run41Rip j c)) y)).
Proof.
  induction j using N.peano_ind; intros c ar rb goal tl har hs.
  - exists ar, rb. split; [exact har|]. split; [rewrite repBlk_0; apply evstep_refl | exact hs].
  - rewrite repBlk_succ, run41Rip_succ. cbn [fst snd].
    assert (Hs1 : WaveSink (c / 2) 5 (encBlk 0 ar rb) (fun y => goal (encDig2 (c mod 2) y))).
    { intros x y Hmw.
      pose proof (waveSink_rad2_from0 har 0 (c / 2) (c mod 2) hs ltac:(nlia) ltac:(nlia) _ _ Hmw) as H.
      unfold encSlot2 in H. cbn [eq0 N.eqb] in H. rewrite repBlk_0 in H. exact H. }
    destruct (IHj (c / 2) 5 (encBlk 0 ar rb) (fun y => goal (encDig2 (c mod 2) y)) tl ltac:(lia) Hs1)
      as [ar' [rb' [har' [HL Hws]]]].
    exists ar', rb'. split; [exact har'|]. split.
    + eapply ss_trans; [apply p_to_s, (rule_AL2_4a 1) | exact HL].
    + intros x y Hmw. rewrite fold_left_app. cbn [fold_left]. apply Hws, Hmw.
Qed.

Lemma run14Rip_sound j : forall c rb goal tl,
  WaveSink c 3 rb goal ->
  exists rb',
    cfgAL 5 (repBlk 1 4 j tl) (encBlk 0 0 rb) -[ tm_mir ]->*
    cfgAL 5 tl (encBlk 0 0 rb') /\
    WaveSink (fst (run14Rip j c)) 3 rb'
      (fun y => goal (fold_left (fun acc r => encDig2 r acc) (snd (run14Rip j c)) y)).
Proof.
  induction j using N.peano_ind; intros c rb goal tl hs.
  - exists rb. split; [rewrite repBlk_0; apply evstep_refl | exact hs].
  - rewrite repBlk_succ, run14Rip_succ. cbn [fst snd].
    pose proof (waveSink_step_rad2 hs) as Hs1.
    destruct (IHj ((1 + c) / 2) (encBlk 2 3 rb) (fun y => goal (encDig2 ((1 + c) mod 2) y)) tl Hs1)
      as [rb' [HL Hws]].
    exists rb'. split.
    + eapply ss_trans; [apply p_to_s, (rule_AL5_1a 4) | exact HL].
    + intros x y Hmw. rewrite fold_left_app. cbn [fold_left]. apply Hws, Hmw.
Qed.

Lemma runWLRip_sound j : forall c rb goal tl,
  WaveSink c 3 rb goal ->
  exists rb',
    cfgAL 5 (repWord wLWord j tl) (encBlk 0 0 rb) -[ tm_mir ]->*
    cfgAL 5 tl (encBlk 0 0 rb') /\
    WaveSink (fst (runWLRip j c)) 3 rb'
      (fun y => goal (fold_left (fun acc p => encBlk 1 1 (encDig2 (fst p) (repBlk 1 1 2 (encDig2 (snd p) acc))))
                        (snd (runWLRip j c)) y)).
Proof.
  induction j using N.peano_ind; intros c rb goal tl hs.
  - exists rb. split; [rewrite repWord_0; apply evstep_refl | exact hs].
  - rewrite repWord_succ, wLWord_eq, runWLRip_succ. cbn [fst snd].
    set (c0 := (1 + c) / 2). set (r0 := (1 + c) mod 2).
    set (c1 := (3 + c0) / 2). set (r1 := (3 + c0) mod 2).
    pose proof (waveSink_rad2_from0 (ar := 3) ltac:(lia) 1 c0 r0 hs ltac:(unfold r0; nlia) ltac:(unfold c0, r0; nlia)) as Hws0.
    pose proof (waveSink1_of_14m (ar := 5) ltac:(lia) 1 Hws0) as Hws1.
    assert (Hc1 : (1 + (1 + 1) + c0) / 2 = c1) by reflexivity.
    assert (Hr1 : (1 + (1 + 1) + c0) mod 2 = r1) by reflexivity.
    rewrite Hc1, Hr1 in Hws1.
    destruct (IHj c1 (repBlk 2 0 2 (encBlk 2 5 (encSlot2 1 3 rb))) _ tl Hws1) as [rb' [HL Hws']].
    exists rb'. split.
    + eapply ss_trans; [apply p_to_s, (rule_AL5_1a 1)|].
      eapply ss_trans; [apply p_to_s, (rule_M6_one 0 0)|].
      eapply ss_trans; [apply p_to_s, (rule_AL2_4a 1 0)|].
      eapply ss_trans; [apply p_to_s, (rule_M6_one 0 0)|].
      eapply ss_trans; [apply p_to_s, (rule_AL2_1a 4 0 0)|].
      unfold encSlot2 in HL. cbn [eq0 N.eqb] in HL. rewrite repBlk_0, (repBlk_2 2 0) in HL.
      exact HL.
    + intros x y Hmw. rewrite fold_left_app. cbn [fold_left fst snd].
      exact (Hws' _ _ Hmw).
Qed.

Lemma addCarryWall_sound c Ls :
  (addCarryWall c Ls).(ro_ok) = true ->
  MultiWaveRel c (encSide Ls) (encSide (addCarryWall c Ls).(ro_tl)).
Proof.
  unfold addCarryWall. destruct (eq0_spec c) as [->|Hc].
  - intros _. cbn [ro_tl]. rewrite encSide_normWLLocal. apply MW_zero.
  - pose proof (popRun11L_enc Ls 0) as Hp_enc.
    destruct (popRun11L Ls 0) as [mL ptl] eqn:Hp.
    cbn [r11_cnt r11_tl] in Hp_enc. rewrite repBlk_0 in Hp_enc.
    assert (Hbv : c = bitsVal (bitsOfN (c - 1)) + 1) by (rewrite bitsVal_bitsOfN; lia).
    destruct (addCarryBits_sound (bitsOfN (c - 1)) 0 1 c ptl
                (fun _ => conj (N.le_refl 1) Hbv) ltac:(intros; lia) ltac:(intros; lia) ltac:(intros; lia) ltac:(lia)) as [_ Hpos].
    destruct (N.eqb_spec (addCarryBits (bitsOfN (c - 1)) 0 1 c ptl).(cr_used) c) as [Hu|Hu]; [|discriminate].
    intros _. cbn [ro_tl]. rewrite Hp_enc, encSide_normWLLocal, encSide_push11L.
    specialize (Hpos ltac:(lia)). rewrite Hu in Hpos.
    apply mw_lift_11, Hpos.
Qed.

Lemma ruleC_waves m kb n c ar (har : 2 <= ar) (hkb : kb = m + 3) x y rb
    (hhd : exists zh ah lt, repBlk 1 1 n x = encBlk (zh + 1) ah lt)
    goal (hs : WaveSink c ar rb goal)
    (hmw : MultiWaveRel (kb + c) (repBlk 1 1 n x) (repBlk 1 1 n y)) :
  cfgAL 2 (repBlk 1 1 m (encBlk 1 2 (encBlk 2 1 (repBlk 1 1 n x)))) (encBlk 0 0 (encBlk 2 ar rb))
    -[ tm_mir ]->+ goal (repBlk 1 1 (n + kb) y).
Proof.
  eapply sp_trans; [apply rule_M6_tail|].
  destruct (multiWave_split 1 ((m + 2) + c) _ _ ltac:(apply (multiWave_cast (u1 := kb + c)); [lia | exact hmw]))
    as [mid1 [H1 H2]].
  pose proof (mw_one_inv H1) as Hw1.
  destruct hhd as [zh [ah [lt Hhd]]].
  assert (HDrop : forall ar0 rb0,
    cfgAL 2 (encBlk 1 2 (encBlk 2 1 (repBlk 1 1 n x))) (encBlk 0 0 (encBlk 2 ar0 rb0)) -[ tm_mir ]->+
    cfgEL 3 4 mid1 (encBlk 0 0 (encBlk 2 0 (encBlk 2 ar0 rb0)))).
  { intros ar0 rb0. rewrite Hhd.
    eapply ps_trans; [apply rule_AL2_12_21_drop|].
    apply wave_drop9.
    pose proof (Hw1 0 (encBlk 0 0 (encBlk 2 0 (encBlk 2 ar0 rb0)))) as Hw'.
    rewrite Hhd in Hw'. exact Hw'. }
  assert (HFirst : cfgAL 2 (encBlk 1 2 (encBlk 2 1 (repBlk 1 1 n x))) (encBlk 0 0 (repBlk 2 0 m (encBlk 2 ar rb)))
                     -[ tm_mir ]->+
                   cfgEL 3 4 mid1 (encBlk 0 0 (repBlk 2 0 (m + 1) (encBlk 2 ar rb)))).
  { destruct (eq0_spec m) as [->|Hm].
    - rewrite repBlk_0, repBlk_1. apply HDrop.
    - replace m with ((m - 1) + 1) by lia. rewrite !repBlk_add1. apply HDrop. }
  eapply ptrans; [exact HFirst|].
  rewrite repBlk_add1.
  eapply ptrans; [apply (el34_exit_00 1 0)|].
  destruct (multiWave_split (m + 2) c _ _ H2) as [mid2 [Ha Hb]].
  pose proof (runWaves_20_tail 1 (m + 1) ar har _ _ rb ltac:(apply (multiWave_cast (u1 := m + 2)); [lia | exact Ha])) as Hrun.
  destruct (eq0_spec (m + 1)); [lia|].
  replace (m + 1 - 1) with m in Hrun by lia.
  rewrite repBlk_1 in Hrun.
  eapply ptrans; [exact Hrun|].
  replace (1 + (m + 1) + 1) with (m + 3) by lia.
  pose proof (hs _ _ (mw_lift_11 (m + 3) Hb)) as Hsink.
  rewrite <- repBlk_add in Hsink. replace (m + 3 + n) with (n + kb) in Hsink by lia.
  exact Hsink.
Qed.

Definition RipModeRel (mode : RipMode) (s : Stack) (out : RipOut) : Prop :=
  match mode with
  | RMS0 m cIn =>
      forall ar rb goal, 2 <= ar -> WaveSink cIn ar rb goal ->
        cfgAL 2 (repBlk 1 1 m (encSide s)) (encBlk 0 0 (encBlk 2 ar rb)) -[ tm_mir ]->+
        goal (encSide out.(ro_tl))
  | RMS1 cIn =>
      forall rb goal, WaveSink cIn 3 rb goal ->
        cfgAL 5 (encSide s) (encBlk 0 0 rb) -[ tm_mir ]->+
        goal (encSide out.(ro_tl))
  | RMS2 cIn =>
      forall rb goal, WaveSink cIn 6 (encBlk 2 0 rb) goal ->
        cfgAL 8 (encSide s) (encBlk 0 0 (encBlk 2 0 rb)) -[ tm_mir ]->+
        goal (encSide out.(ro_tl))
  | RMAfter14 m cIn =>
      forall ar rb goal, 2 <= ar -> WaveSink cIn ar rb goal ->
        cfgAL 2 (repBlk 1 1 m (encBlk 1 4 (encSide s))) (encBlk 0 0 (encBlk 2 ar rb)) -[ tm_mir ]->+
        goal (encSide out.(ro_tl))
  | RMAfter12 m cIn =>
      forall ar rb goal, 2 <= ar -> WaveSink cIn ar rb goal ->
        cfgAL 2 (repBlk 1 1 m (encBlk 1 2 (encSide s))) (encBlk 0 0 (encBlk 2 ar rb)) -[ tm_mir ]->+
        goal (encSide out.(ro_tl))
  end.

Lemma stepRip_sound s : forall mode,
  (stepRip s mode).(ro_ok) = true -> RipModeRel mode s (stepRip s mode).
Proof.
  induction s as [|z a k rest IH|km wt IH|km wt _|fc]; intros mode;
    cbn [stepRip]; cbv zeta; try discriminate.
  - (* SBr z a k rest *)
    destruct mode as [m cIn|cIn|cIn|m cIn|m cIn].
    + (* RMS0 *)
      destruct (eq1 z && eq1 a) eqn:H11.
      * apply andb_true_iff in H11 as [Hz Ha]; apply eq1_iff in Hz, Ha; subst z a.
        intros H ar rb goal har hs.
        pose proof (IH (RMS0 (m + k + 1) cIn) H ar rb goal har hs) as Hrec.
        cbn [encSide]. rewrite <- repBlk_add, N.add_assoc. exact Hrec.
      * destruct (eq4 z && eq1 a) eqn:H41.
        -- apply andb_true_iff in H41 as [Hz Ha]; apply eq4_iff in Hz; apply eq1_iff in Ha; subst z a.
           set (c0 := (m + cIn) / 2). set (r0 := (m + cIn) mod 2).
           destruct (eq0_spec k) as [->|Hk0].
           ++ destruct (stepRip rest (RMS0 0 c0)) as [[] rtl] eqn:Hsub; [|discriminate].
              intros H ar rb goal har hs. cbn [ro_ok ro_tl encSide]. rewrite repBlk_1, encSide_push11L, encSide_pushDig2.
              eapply sp_trans; [apply rule_M6_tail|].
              assert (HL2 : cfgAL 2 (encBlk 4 1 (encSide rest)) (encBlk 0 0 (repBlk 2 0 m (encBlk 2 ar rb))) -[ tm_mir ]->+
                            cfgAL 2 (encSide rest) (encBlk 0 0 (encBlk 2 5 (encSlot2 m ar rb)))).
              { unfold encSlot2. destruct (eq0_spec m) as [->|Hm].
                - rewrite repBlk_0. apply (rule_AL2_4a 1).
                - replace m with ((m - 1) + 1) at 1 by lia. rewrite repBlk_add1. apply (rule_AL2_4a 1 0). }
              eapply ptrans; [exact HL2|].
              pose proof (IH (RMS0 0 c0) ltac:(rewrite Hsub; reflexivity) 5 (encSlot2 m ar rb) _ ltac:(lia)
                            (waveSink_rad2_from0 har m c0 r0 hs ltac:(unfold r0; nlia) ltac:(unfold c0, r0; nlia))) as Hrec.
              rewrite Hsub, repBlk_0 in Hrec. exact Hrec.
           ++ destruct (run41Rip k c0) as [cOut rs] eqn:Hrr.
              destruct (stepRip rest (RMS0 0 cOut)) as [[] rtl] eqn:Hsub; [|discriminate].
              intros H ar rb goal har hs. cbn [ro_ok ro_tl encSide].
              rewrite encSide_push11L, encSide_pushDig2, encSide_pushR2RevList.
              eapply sp_trans; [apply rule_M6_tail|].
              rewrite repBlk_add1.
              assert (HL2 : cfgAL 2 (encBlk 4 1 (repBlk 4 1 k (encSide rest))) (encBlk 0 0 (repBlk 2 0 m (encBlk 2 ar rb))) -[ tm_mir ]->+
                            cfgAL 2 (repBlk 4 1 k (encSide rest)) (encBlk 0 0 (encBlk 2 5 (encSlot2 m ar rb)))).
              { unfold encSlot2. destruct (eq0_spec m) as [->|Hm].
                - rewrite repBlk_0. apply (rule_AL2_4a 1).
                - replace m with ((m - 1) + 1) at 1 by lia. rewrite repBlk_add1. apply (rule_AL2_4a 1 0). }
              eapply ptrans; [exact HL2|].
              destruct (run41Rip_sound k c0 5 (encSlot2 m ar rb) _ (encSide rest) ltac:(lia)
                          (waveSink_rad2_from0 har m c0 r0 hs ltac:(unfold r0; nlia) ltac:(unfold c0, r0; nlia)))
                as [ar' [rb' [har' [HLr Hwsr]]]].
              rewrite Hrr in Hwsr; cbn [fst snd] in Hwsr.
              eapply sp_trans; [exact HLr|].
              pose proof (IH (RMS0 0 cOut) ltac:(rewrite Hsub; reflexivity) ar' rb' _ har' Hwsr) as Hrec.
              rewrite Hsub, repBlk_0 in Hrec. exact Hrec.
        -- destruct (eq4 z && eq4 a && eq0 k) eqn:H44.
           ++ rewrite !andb_true_iff in H44. destruct H44 as [[Hz Ha] Hk].
              apply eq4_iff in Hz, Ha; apply eq0_iff in Hk; subst z a k.
              set (c0 := (m + cIn) / 2). set (r0 := (m + cIn) mod 2).
              set (c1 := (1 + c0) / 2). set (r1 := (1 + c0) mod 2).
              destruct (stepRip rest (RMS1 c1)) as [[] rtl] eqn:Hsub; [|discriminate].
              intros H ar rb goal har hs. cbn [ro_ok ro_tl encSide].
              rewrite repBlk_1, encSide_push11L, !encSide_pushDig2.
              eapply sp_trans; [apply rule_M6_tail|].
              assert (HL2 : cfgAL 2 (encBlk 4 4 (encSide rest)) (encBlk 0 0 (repBlk 2 0 m (encBlk 2 ar rb))) -[ tm_mir ]->+
                            cfgAL 5 (encSide rest) (encBlk 0 0 (encBlk 2 5 (encSlot2 m ar rb)))).
              { unfold encSlot2. destruct (eq0_spec m) as [->|Hm].
                - rewrite repBlk_0. apply (rule_AL2_4a 4).
                - replace m with ((m - 1) + 1) at 1 by lia. rewrite repBlk_add1. apply (rule_AL2_4a 4 0). }
              eapply ptrans; [exact HL2|].
              pose proof (waveSink_step_rad2 (waveSink_rad2_from0 har m c0 r0 hs ltac:(unfold r0; nlia) ltac:(unfold c0, r0; nlia))) as Hws1.
              pose proof (IH (RMS1 c1) ltac:(rewrite Hsub; reflexivity) _ _ Hws1) as Hrec.
              rewrite Hsub in Hrec. exact Hrec.
           ++ destruct (eq1 z && eq4 a) eqn:H14.
              ** apply andb_true_iff in H14 as [Hz Ha]; apply eq1_iff in Hz; apply eq4_iff in Ha; subst z a.
                 destruct (eq0_spec k) as [->|Hk0].
                 --- intros H ar rb goal har hs.
                     cbn [encSide]. rewrite repBlk_1.
                     apply (IH (RMAfter14 m cIn) H ar rb goal har hs).
                 --- set (m' := m + 1). set (c0 := (1 + m' + cIn) / 2). set (r0 := (1 + m' + cIn) mod 2).
                     destruct (run14Rip k c0) as [cOut rs] eqn:Hrr.
                     destruct (stepRip rest (RMS1 cOut)) as [[] rtl] eqn:Hsub; [|discriminate].
                     intros H ar rb goal har hs. cbn [ro_ok ro_tl encSide].
                     rewrite repBlk_add1, encSide_push11L, encSide_pushDig2, encSide_pushR2RevList.
                     eapply sp_trans; [apply rule_M6_tail|].
                     eapply ptrans; [apply (rule_AL2_1a 4 0 0)|].
                     rewrite <- repBlk_add1. fold m'.
                     pose proof (waveSink1_of_14m har m hs) as Hws1.
                     destruct (run14Rip_sound k c0 _ _ (encSide rest) Hws1) as [rb' [HLr Hwsr]].
                     rewrite Hrr in Hwsr; cbn [fst snd] in Hwsr.
                     eapply sp_trans; [exact HLr|].
                     pose proof (IH (RMS1 cOut) ltac:(rewrite Hsub; reflexivity) rb' _ Hwsr) as Hrec.
                     rewrite Hsub in Hrec. exact Hrec.
              ** destruct (eq7 z && eq1 a && eq0 k && (2 <=? m)) eqn:H71.
                 --- rewrite !andb_true_iff in H71. destruct H71 as [[[Hz Ha] Hk] Hm2].
                     apply eq7_iff in Hz; apply eq1_iff in Ha; apply eq0_iff in Hk; apply N.leb_le in Hm2; subst z a k.
                     set (km := m - 2). set (c0 := (km + cIn) / 4). set (r0 := (km + cIn) mod 4).
                     destruct (stepRip rest (RMS0 0 c0)) as [[] rtl] eqn:Hsub; [|discriminate].
                     intros H ar rb goal har hs. cbn [ro_ok ro_tl encSide].
                     rewrite repBlk_1, encSide_push11L, encSide_pushDig4.
                     eapply sp_trans; [apply rule_M6_tail|].
                     assert (HL2 : cfgAL 2 (encBlk 7 1 (encSide rest)) (encBlk 0 0 (repBlk 2 0 m (encBlk 2 ar rb))) -[ tm_mir ]->+
                                   cfgAL 2 (encSide rest) (encBlk 0 0 (encBlk 2 8 (encBlk 0 2 (encBlk 0 2 (encSlot2 km ar rb)))))).
                     { replace m with (2 + km) by (unfold km; lia). rewrite repBlk_add, repBlk_2.
                       unfold encSlot2. destruct (eq0_spec km) as [->|Hkm].
                       - rewrite repBlk_0. apply (rule_AL2_7a 1).
                       - replace km with ((km - 1) + 1) at 1 by lia. rewrite repBlk_add1. apply (rule_AL2_7a 1 0). }
                     eapply ptrans; [exact HL2|].
                     pose proof (waveSink_rad4_from0 har km c0 r0 hs ltac:(unfold r0; nlia) ltac:(unfold c0, r0; nlia)) as Hws.
                     replace (km + 2) with m in Hws by (unfold km; lia).
                     pose proof (IH (RMS0 0 c0) ltac:(rewrite Hsub; reflexivity) 8 _ _ ltac:(lia) Hws) as Hrec.
                     rewrite Hsub, repBlk_0 in Hrec. exact Hrec.
                 --- destruct (eq7 z && eq4 a && eq0 k && (2 <=? m)) eqn:H74.
                     +++ rewrite !andb_true_iff in H74. destruct H74 as [[[Hz Ha] Hk] Hm2].
                         apply eq7_iff in Hz; apply eq4_iff in Ha; apply eq0_iff in Hk; apply N.leb_le in Hm2; subst z a k.
                         set (km := m - 2). set (c0 := (km + cIn) / 4). set (r0 := (km + cIn) mod 4).
                         set (c1 := (1 + c0) / 2). set (r1 := (1 + c0) mod 2).
                         destruct (stepRip rest (RMS1 c1)) as [[] rtl] eqn:Hsub; [|discriminate].
                         intros H ar rb goal har hs. cbn [ro_ok ro_tl encSide].
                         rewrite repBlk_1, encSide_push11L, encSide_pushDig4, encSide_pushDig2.
                         eapply sp_trans; [apply rule_M6_tail|].
                         assert (HL2 : cfgAL 2 (encBlk 7 4 (encSide rest)) (encBlk 0 0 (repBlk 2 0 m (encBlk 2 ar rb))) -[ tm_mir ]->+
                                       cfgAL 5 (encSide rest) (encBlk 0 0 (encBlk 2 8 (encBlk 0 2 (encBlk 0 2 (encSlot2 km ar rb)))))).
                         { replace m with (2 + km) by (unfold km; lia). rewrite repBlk_add, repBlk_2.
                           unfold encSlot2. destruct (eq0_spec km) as [->|Hkm].
                           - rewrite repBlk_0. apply (rule_AL2_7a 4).
                           - replace km with ((km - 1) + 1) at 1 by lia. rewrite repBlk_add1. apply (rule_AL2_7a 4 0). }
                         eapply ptrans; [exact HL2|].
                         pose proof (waveSink_rad4_from0 har km c0 r0 hs ltac:(unfold r0; nlia) ltac:(unfold c0, r0; nlia)) as Hws0.
                         replace (km + 2) with m in Hws0 by (unfold km; lia).
                         pose proof (waveSink_step_rad2 Hws0) as Hws1.
                         pose proof (IH (RMS1 c1) ltac:(rewrite Hsub; reflexivity) _ _ Hws1) as Hrec.
                         rewrite Hsub in Hrec. exact Hrec.
                     +++ destruct (eq1 z && eq2 a && eq0 k) eqn:H12.
                         *** rewrite !andb_true_iff in H12. destruct H12 as [[Hz Ha] Hk].
                             apply eq1_iff in Hz; apply eq2_iff in Ha; apply eq0_iff in Hk; subst z a k.
                             intros H ar rb goal har hs. cbn [encSide]. rewrite repBlk_1.
                             apply (IH (RMAfter12 m cIn) H ar rb goal har hs).
                         *** destruct (eq1 z && eq7 a && eq0 k) eqn:H17; [|discriminate].
                             rewrite !andb_true_iff in H17. destruct H17 as [[Hz Ha] Hk].
                             apply eq1_iff in Hz; apply eq7_iff in Ha; apply eq0_iff in Hk; subst z a k.
                             set (m' := m + 1). set (c0 := (1 + m' + cIn) / 4). set (r0 := (1 + m' + cIn) mod 4).
                             destruct (stepRip rest (RMS2 c0)) as [[] rtl] eqn:Hsub; [|discriminate].
                             intros H ar rb goal har hs. cbn [ro_ok ro_tl encSide].
                             rewrite repBlk_1, encSide_push11L, encSide_pushDig4.
                             eapply sp_trans; [apply rule_M6_tail|].
                             eapply ptrans; [apply (rule_AL2_1a 7 0 0)|].
                             pose proof (waveSink_rad4_17m har m hs) as Hws.
                             rewrite repBlk_add1 in Hws.
                             pose proof (IH (RMS2 c0) ltac:(rewrite Hsub; reflexivity) _ _ Hws) as Hrec.
                             rewrite Hsub in Hrec. exact Hrec.
    + (* RMS1 *)
      destruct (eq1 z && eq1 a) eqn:H11.
      * apply andb_true_iff in H11 as [Hz Ha]; apply eq1_iff in Hz, Ha; subst z a.
        destruct (stepRip rest (RMS0 k cIn)) as [[] rtl] eqn:Hsub; [|discriminate].
        intros H rb goal hs. cbn [ro_ok ro_tl encSide]. rewrite repBlk_add1.
        eapply ptrans; [apply (rule_AL5_1a 1)|].
        pose proof (IH (RMS0 k cIn) ltac:(rewrite Hsub; reflexivity) 3 rb goal ltac:(lia) hs) as Hrec.
        rewrite Hsub in Hrec. exact Hrec.
      * destruct (eq1 z && eq4 a) eqn:H14; [|discriminate].
        apply andb_true_iff in H14 as [Hz Ha]; apply eq1_iff in Hz; apply eq4_iff in Ha; subst z a.
        destruct (run14Rip (k + 1) cIn) as [cOut rs] eqn:Hrr.
        destruct (stepRip rest (RMS1 cOut)) as [[] rtl] eqn:Hsub; [|discriminate].
        intros H rb goal hs. cbn [ro_ok ro_tl encSide]. rewrite encSide_pushR2RevList.
        destruct (run14Rip_sound (k + 1) cIn rb goal (encSide rest) hs) as [rb' [HLr Hwsr]].
        rewrite Hrr in Hwsr; cbn [fst snd] in Hwsr.
        eapply sp_trans; [exact HLr|].
        pose proof (IH (RMS1 cOut) ltac:(rewrite Hsub; reflexivity) rb' _ Hwsr) as Hrec.
        rewrite Hsub in Hrec. exact Hrec.
    + (* RMS2 *)
      destruct (eq1 z && eq1 a) eqn:H11.
      * apply andb_true_iff in H11 as [Hz Ha]; apply eq1_iff in Hz, Ha; subst z a.
        intros H rb goal hs. cbn [encSide]. rewrite repBlk_add1.
        eapply ptrans; [apply (rule_AL8_1a 1)|].
        apply (IH (RMS0 k cIn) H 6 (encBlk 2 0 rb) goal ltac:(lia) hs).
      * destruct (eq1 z && eq4 a) eqn:H14; [|discriminate].
        apply andb_true_iff in H14 as [Hz Ha]; apply eq1_iff in Hz; apply eq4_iff in Ha; subst z a.
        set (c0 := (1 + cIn) / 2). set (r0 := (1 + cIn) mod 2).
        destruct (eq0_spec k) as [->|Hk0].
        -- destruct (stepRip rest (RMS1 c0)) as [[] rtl] eqn:Hsub; [|discriminate].
           intros H rb goal hs. cbn [ro_ok ro_tl encSide]. rewrite repBlk_1, encSide_pushDig2.
           eapply ptrans; [apply (rule_AL8_1a 4)|].
           pose proof (waveSink_step_rad2 hs) as Hws1.
           pose proof (IH (RMS1 c0) ltac:(rewrite Hsub; reflexivity) _ _ Hws1) as Hrec.
           rewrite Hsub in Hrec. exact Hrec.
        -- destruct (run14Rip k c0) as [cOut rs] eqn:Hrr.
           destruct (stepRip rest (RMS1 cOut)) as [[] rtl] eqn:Hsub; [|discriminate].
           intros H rb goal hs. cbn [ro_ok ro_tl encSide]. rewrite repBlk_add1, encSide_pushDig2, encSide_pushR2RevList.
           eapply ptrans; [apply (rule_AL8_1a 4)|].
           pose proof (waveSink_step_rad2 hs) as Hws1.
           destruct (run14Rip_sound k c0 _ _ (encSide rest) Hws1) as [rb' [HLr Hwsr]].
           rewrite Hrr in Hwsr; cbn [fst snd] in Hwsr.
           eapply sp_trans; [exact HLr|].
           pose proof (IH (RMS1 cOut) ltac:(rewrite Hsub; reflexivity) rb' _ Hwsr) as Hrec.
           rewrite Hsub in Hrec. exact Hrec.
    + (* RMAfter14 *)
      destruct (eq4 z && eq1 a) eqn:H41.
      * apply andb_true_iff in H41 as [Hz Ha]; apply eq4_iff in Hz; apply eq1_iff in Ha; subst z a.
        set (c0 := (m + cIn) / 4). set (r0 := (m + cIn) mod 4).
        destruct (eq0_spec k) as [->|Hk0].
        -- destruct (stepRip rest (RMS0 0 c0)) as [[] rtl] eqn:Hsub; [|discriminate].
           intros H ar rb goal har hs. cbn [ro_ok ro_tl encSide]. rewrite repBlk_1, encSide_push11L, encSide_pushDig4.
           eapply sp_trans; [apply rule_M6_tail|].
           eapply ptrans; [apply (rule_AL2_1a 4 0 0)|].
           assert (HL3 : cfgAL 5 (encBlk 4 1 (encSide rest)) (encBlk 0 0 (encBlk 2 0 (repBlk 2 0 m (encBlk 2 ar rb)))) -[ tm_mir ]->+
                         cfgAL 2 (encSide rest) (encBlk 0 0 (encBlk 2 8 (encBlk 0 2 (encSlot2 m ar rb))))).
           { unfold encSlot2. destruct (eq0_spec m) as [->|Hm].
             - rewrite repBlk_0. apply (rule_AL5_4a_20 1).
             - replace m with ((m - 1) + 1) at 1 by lia. rewrite repBlk_add1. apply (rule_AL5_4a_20 1 0). }
           eapply ptrans; [exact HL3|].
           pose proof (waveSink_ruleA har m c0 r0 hs ltac:(unfold r0; nlia) ltac:(unfold c0, r0; nlia)) as Hws.
           pose proof (IH (RMS0 0 c0) ltac:(rewrite Hsub; reflexivity) 8 _ _ ltac:(lia) Hws) as Hrec.
           rewrite Hsub, repBlk_0 in Hrec. exact Hrec.
        -- destruct (run41Rip k c0) as [cOut rs] eqn:Hrr.
           destruct (stepRip rest (RMS0 0 cOut)) as [[] rtl] eqn:Hsub; [|discriminate].
           intros H ar rb goal har hs. cbn [ro_ok ro_tl encSide]. rewrite repBlk_add1, encSide_push11L, encSide_pushDig4, encSide_pushR2RevList.
           eapply sp_trans; [apply rule_M6_tail|].
           eapply ptrans; [apply (rule_AL2_1a 4 0 0)|].
           assert (HL3 : cfgAL 5 (encBlk 4 1 (repBlk 4 1 k (encSide rest))) (encBlk 0 0 (encBlk 2 0 (repBlk 2 0 m (encBlk 2 ar rb)))) -[ tm_mir ]->+
                         cfgAL 2 (repBlk 4 1 k (encSide rest)) (encBlk 0 0 (encBlk 2 8 (encBlk 0 2 (encSlot2 m ar rb))))).
           { unfold encSlot2. destruct (eq0_spec m) as [->|Hm].
             - rewrite repBlk_0. apply (rule_AL5_4a_20 1).
             - replace m with ((m - 1) + 1) at 1 by lia. rewrite repBlk_add1. apply (rule_AL5_4a_20 1 0). }
           eapply ptrans; [exact HL3|].
           pose proof (waveSink_ruleA har m c0 r0 hs ltac:(unfold r0; nlia) ltac:(unfold c0, r0; nlia)) as Hws.
           destruct (run41Rip_sound k c0 8 _ _ (encSide rest) ltac:(lia) Hws) as [ar' [rb' [har' [HLr Hwsr]]]].
           rewrite Hrr in Hwsr; cbn [fst snd] in Hwsr.
           eapply sp_trans; [exact HLr|].
           pose proof (IH (RMS0 0 cOut) ltac:(rewrite Hsub; reflexivity) ar' rb' _ har' Hwsr) as Hrec.
           rewrite Hsub, repBlk_0 in Hrec. exact Hrec.
      * destruct (eq4 z && eq4 a && eq0 k) eqn:H44.
        -- rewrite !andb_true_iff in H44. destruct H44 as [[Hz Ha] Hk].
           apply eq4_iff in Hz, Ha; apply eq0_iff in Hk; subst z a k.
           set (c0 := (m + cIn) / 4). set (r0 := (m + cIn) mod 4).
           set (c1 := (1 + c0) / 2). set (r1 := (1 + c0) mod 2).
           destruct (stepRip rest (RMS1 c1)) as [[] rtl] eqn:Hsub; [|discriminate].
           intros H ar rb goal har hs. cbn [ro_ok ro_tl encSide]. rewrite repBlk_1, encSide_push11L, encSide_pushDig4, encSide_pushDig2.
           eapply sp_trans; [apply rule_M6_tail|].
           eapply ptrans; [apply (rule_AL2_1a 4 0 0)|].
           assert (HL3 : cfgAL 5 (encBlk 4 4 (encSide rest)) (encBlk 0 0 (encBlk 2 0 (repBlk 2 0 m (encBlk 2 ar rb)))) -[ tm_mir ]->+
                         cfgAL 5 (encSide rest) (encBlk 0 0 (encBlk 2 8 (encBlk 0 2 (encSlot2 m ar rb))))).
           { unfold encSlot2. destruct (eq0_spec m) as [->|Hm].
             - rewrite repBlk_0. apply (rule_AL5_4a_20 4).
             - replace m with ((m - 1) + 1) at 1 by lia. rewrite repBlk_add1. apply (rule_AL5_4a_20 4 0). }
           eapply ptrans; [exact HL3|].
           pose proof (waveSink_step_rad2 (waveSink_ruleA har m c0 r0 hs ltac:(unfold r0; nlia) ltac:(unfold c0, r0; nlia))) as Hws1.
           pose proof (IH (RMS1 c1) ltac:(rewrite Hsub; reflexivity) _ _ Hws1) as Hrec.
           rewrite Hsub in Hrec. exact Hrec.
        -- set (m' := m + 1). set (c0 := (1 + m' + cIn) / 2). set (r0 := (1 + m' + cIn) mod 2).
           destruct (eq1 z && eq1 a) eqn:H11.
           ++ apply andb_true_iff in H11 as [Hz Ha]; apply eq1_iff in Hz, Ha; subst z a.
              destruct (stepRip rest (RMS0 k c0)) as [[] rtl] eqn:Hsub; [|discriminate].
              intros H ar rb goal har hs. cbn [ro_ok ro_tl encSide]. rewrite repBlk_add1, encSide_push11L, encSide_pushDig2.
              eapply sp_trans; [apply rule_M6_tail|].
              eapply ptrans; [apply (rule_AL2_1a 4 0 0)|].
              rewrite <- (repBlk_add1 2 0). fold m'.
              eapply ptrans; [apply (rule_AL5_1a 1)|].
              pose proof (waveSink1_of_14m har m hs) as Hws1.
              pose proof (IH (RMS0 k c0) ltac:(rewrite Hsub; reflexivity) 3 _ _ ltac:(lia) Hws1) as Hrec.
              rewrite Hsub in Hrec. exact Hrec.
           ++ destruct (eq1 z && eq4 a) eqn:H14; [|discriminate].
              apply andb_true_iff in H14 as [Hz Ha]; apply eq1_iff in Hz; apply eq4_iff in Ha; subst z a.
              destruct (run14Rip (k + 1) c0) as [cOut rs] eqn:Hrr.
              destruct (stepRip rest (RMS1 cOut)) as [[] rtl] eqn:Hsub; [|discriminate].
              intros H ar rb goal har hs. cbn [ro_ok ro_tl encSide]. rewrite encSide_push11L, encSide_pushDig2, encSide_pushR2RevList.
              eapply sp_trans; [apply rule_M6_tail|].
              eapply ptrans; [apply (rule_AL2_1a 4 0 0)|].
              rewrite <- (repBlk_add1 2 0). fold m'.
              pose proof (waveSink1_of_14m har m hs) as Hws1.
              destruct (run14Rip_sound (k + 1) c0 _ _ (encSide rest) Hws1) as [rb' [HLr Hwsr]].
              rewrite Hrr in Hwsr; cbn [fst snd] in Hwsr.
              eapply sp_trans; [exact HLr|].
              pose proof (IH (RMS1 cOut) ltac:(rewrite Hsub; reflexivity) rb' _ Hwsr) as Hrec.
              rewrite Hsub in Hrec. exact Hrec.
    + (* RMAfter12 *)
      destruct (eq2 z && eq1 a && eq0 k) eqn:H21; [|discriminate].
      rewrite !andb_true_iff in H21. destruct H21 as [[Hz Ha] Hk].
      apply eq2_iff in Hz; apply eq1_iff in Ha; apply eq0_iff in Hk; subst z a k.
      pose proof (popRun11L_enc rest 0) as Hp_enc.
      destruct (popRun11L rest 0) as [n ptl] eqn:Hp.
      cbn [r11_cnt r11_tl] in Hp_enc. rewrite repBlk_0 in Hp_enc.
      destruct ((1 <=? n) || startsWith00 ptl) eqn:Hhd; [|discriminate].
      set (kb := m + 3). set (ktot := kb + cIn).
      destruct (N.eqb_spec (addCarryBits (bitsOfN (ktot - 1)) 0 1 ktot ptl).(cr_used) ktot) as [Hu|Hu]; [|discriminate].
      intros H ar rb goal har hs. cbn [ro_ok ro_tl encSide]. rewrite repBlk_1, Hp_enc, encSide_push11L.
      assert (Hbv : ktot = bitsVal (bitsOfN (ktot - 1)) + 1) by (rewrite bitsVal_bitsOfN; unfold ktot, kb; lia).
      destruct (addCarryBits_sound (bitsOfN (ktot - 1)) 0 1 ktot ptl
                  (fun _ => conj (N.le_refl 1) Hbv) ltac:(intros; lia) ltac:(intros; lia) ltac:(intros; lia) ltac:(lia)) as [_ Hpos].
      rewrite Hu in Hpos. specialize (Hpos ltac:(unfold ktot, kb; lia)).
      assert (Hhhd : exists zh ah lt, repBlk 1 1 n (encSide ptl) = encBlk (zh + 1) ah lt).
      { apply orb_true_iff in Hhd as [Hn|Hst].
        - apply N.leb_le in Hn. exists 0, 1, (repBlk 1 1 (n - 1) (encSide ptl)).
          replace n with ((n - 1) + 1) at 1 by lia. rewrite repBlk_add1. reflexivity.
        - destruct (startsWith00_spec _ Hst) as [z0 [a0 [lb He]]].
          destruct (eq0_spec n) as [->|Hn0].
          + rewrite repBlk_0. exists z0, a0, lb. exact He.
          + exists 0, 1, (repBlk 1 1 (n - 1) (encSide ptl)).
            replace n with ((n - 1) + 1) at 1 by lia. rewrite repBlk_add1. reflexivity. }
      apply (ruleC_waves m kb n cIn ar har eq_refl _ _ rb Hhhd goal hs (mw_lift_11 n Hpos)).
  - (* SWL km wt *)
    destruct mode as [m cIn|cIn|cIn|m cIn|m cIn]; try discriminate.
    + (* RMS0 *)
      destruct (isWallTail wt) eqn:Hwt.
      * apply isWallTail_eq in Hwt; subst wt.
        destruct (eq0_spec km) as [->|Hkm0]; [discriminate|].
        set (km' := km - 1). set (m0 := m + 2).
        set (c0 := (m0 + cIn) / 2). set (r0 := (m0 + cIn) mod 2).
        set (c1 := (3 + c0) / 2). set (r1 := (3 + c0) mod 2).
        destruct (addCarryWall c1 (wallBaseSt1 km')) as [[] awtl] eqn:Haw; [|discriminate].
        intros H ar rb goal har hs. cbn [ro_ok ro_tl encSide].
        repeat (rewrite encSide_push11L || rewrite encSide_pushDig2).
        replace (km + 1) with (1 + (km' + 1)) by (unfold km'; lia).
        rewrite repWord_add, repWord_1, wLWord_eq, <- repBlk_2, <- repBlk_add.
        replace (m + 2) with m0 by reflexivity.
        eapply sp_trans; [apply rule_M6_tail|].
        assert (HL2 : cfgAL 2 (encBlk 4 1 (encBlk 1 1 (encBlk 1 4 (repWord wLWord (km' + 1) (encSide wallTail)))))
                        (encBlk 0 0 (repBlk 2 0 m0 (encBlk 2 ar rb))) -[ tm_mir ]->+
                      cfgAL 2 (encBlk 1 1 (encBlk 1 4 (repWord wLWord (km' + 1) (encSide wallTail))))
                        (encBlk 0 0 (encBlk 2 5 (encSlot2 m0 ar rb)))).
        { unfold encSlot2, m0. destruct (eq0_spec (m + 2)); [lia|].
          replace (m + 2) with ((m + 2 - 1) + 1) at 1 by lia. rewrite repBlk_add1. apply (rule_AL2_4a 1 0). }
        eapply ptrans; [exact HL2|].
        eapply ptrans; [apply (rule_M6_one 0 0)|].
        eapply ptrans; [apply (rule_AL2_1a 4 0 0)|].
        eapply ptrans; [apply rule_wall_st1|].
        pose proof (waveSink_rad2_from0 har m0 c0 r0 hs ltac:(unfold r0; nlia) ltac:(unfold c0, r0; nlia)) as Hws0.
        pose proof (waveSink1_of_14m (ar := 5) ltac:(lia) 1 Hws0) as Hws1.
        assert (Hc1 : (1 + (1 + 1) + c0) / 2 = c1) by reflexivity.
        assert (Hr1 : (1 + (1 + 1) + c0) mod 2 = r1) by reflexivity.
        rewrite Hc1, Hr1, (repBlk_2 2 0) in Hws1.
        pose proof (addCarryWall_sound c1 (wallBaseSt1 km') ltac:(rewrite Haw; reflexivity)) as Hac.
        rewrite Haw in Hac; cbn [ro_tl] in Hac.
        apply Hws1, Hac.
      * set (m0 := m + 2). set (c0 := (m0 + cIn) / 2). set (r0 := (m0 + cIn) mod 2).
        set (c1 := (3 + c0) / 2). set (r1 := (3 + c0) mod 2).
        destruct (runWLRip km c1) as [cOut rs] eqn:Hrw.
        destruct (stepRip wt (RMS1 cOut)) as [[] rtl] eqn:Hsub; [|discriminate].
        intros H ar rb goal har hs. cbn [ro_ok ro_tl encSide].
        repeat (rewrite encSide_push11L || rewrite encSide_pushDig2 || rewrite encSide_pushWLOutRev).
        rewrite repWord_add1, wLWord_eq, <- repBlk_2, <- repBlk_add.
        replace (m + 2) with m0 by reflexivity.
        eapply sp_trans; [apply rule_M6_tail|].
        assert (HL2 : cfgAL 2 (encBlk 4 1 (encBlk 1 1 (encBlk 1 4 (repWord wLWord km (encSide wt)))))
                        (encBlk 0 0 (repBlk 2 0 m0 (encBlk 2 ar rb))) -[ tm_mir ]->+
                      cfgAL 2 (encBlk 1 1 (encBlk 1 4 (repWord wLWord km (encSide wt))))
                        (encBlk 0 0 (encBlk 2 5 (encSlot2 m0 ar rb)))).
        { unfold encSlot2, m0. destruct (eq0_spec (m + 2)); [lia|].
          replace (m + 2) with ((m + 2 - 1) + 1) at 1 by lia. rewrite repBlk_add1. apply (rule_AL2_4a 1 0). }
        eapply ptrans; [exact HL2|].
        eapply ptrans; [apply (rule_M6_one 0 0)|].
        eapply ptrans; [apply (rule_AL2_1a 4 0 0)|].
        pose proof (waveSink_rad2_from0 har m0 c0 r0 hs ltac:(unfold r0; nlia) ltac:(unfold c0, r0; nlia)) as Hws0.
        pose proof (waveSink1_of_14m (ar := 5) ltac:(lia) 1 Hws0) as Hws1.
        assert (Hc1 : (1 + (1 + 1) + c0) / 2 = c1) by reflexivity.
        assert (Hr1 : (1 + (1 + 1) + c0) mod 2 = r1) by reflexivity.
        rewrite Hc1, Hr1, (repBlk_2 2 0) in Hws1.
        destruct (runWLRip_sound km c1 _ _ (encSide wt) Hws1) as [rb' [HLw Hws']].
        rewrite Hrw in Hws'; cbn [fst snd] in Hws'.
        eapply sp_trans; [exact HLw|].
        pose proof (IH (RMS1 cOut) ltac:(rewrite Hsub; reflexivity) rb' _ Hws') as Hrec.
        rewrite Hsub in Hrec. exact Hrec.
    + (* RMS1 *)
      destruct (isWallTail wt) eqn:Hwt.
      * apply isWallTail_eq in Hwt; subst wt.
        destruct (addCarryWall cIn (wallBaseSt1 km)) as [[] awtl] eqn:Haw; [|discriminate].
        intros H rb goal hs. cbn [ro_ok ro_tl encSide].
        eapply ptrans; [apply rule_wall_st1|].
        pose proof (addCarryWall_sound cIn (wallBaseSt1 km) ltac:(rewrite Haw; reflexivity)) as Hac.
        rewrite Haw in Hac; cbn [ro_tl] in Hac. apply hs, Hac.
      * destruct (runWLRip (km + 1) cIn) as [cOut rs] eqn:Hrw.
        destruct (stepRip wt (RMS1 cOut)) as [[] rtl] eqn:Hsub; [|discriminate].
        intros H rb goal hs. cbn [ro_ok ro_tl encSide]. rewrite encSide_pushWLOutRev.
        destruct (runWLRip_sound (km + 1) cIn rb goal (encSide wt) hs) as [rb' [HLw Hws']].
        rewrite Hrw in Hws'; cbn [fst snd] in Hws'.
        eapply sp_trans; [exact HLw|].
        pose proof (IH (RMS1 cOut) ltac:(rewrite Hsub; reflexivity) rb' _ Hws') as Hrec.
        rewrite Hsub in Hrec. exact Hrec.
    + (* RMS2 *)
      destruct (isWallTail wt) eqn:Hwt.
      * apply isWallTail_eq in Hwt; subst wt.
        destruct (eq0_spec km) as [->|Hkm0]; [discriminate|].
        set (km' := km - 1).
        set (c0 := (1 + cIn) / 2). set (r0 := (1 + cIn) mod 2).
        set (c1 := (3 + c0) / 2). set (r1 := (3 + c0) mod 2).
        destruct (addCarryWall c1 (wallBaseSt1 km')) as [[] awtl] eqn:Haw; [|discriminate].
        intros H rb goal hs. cbn [ro_ok ro_tl encSide].
        repeat (rewrite encSide_push11L || rewrite encSide_pushDig2).
        replace (km + 1) with (1 + (km' + 1)) by (unfold km'; lia).
        rewrite repWord_add, repWord_1, wLWord_eq.
        eapply ptrans; [apply (rule_AL8_1a 1)|].
        eapply ptrans; [apply (rule_M6_one 0 0)|].
        eapply ptrans; [apply (rule_AL2_4a 1 0)|].
        eapply ptrans; [apply (rule_M6_one 0 0)|].
        eapply ptrans; [apply (rule_AL2_1a 4 0 0)|].
        eapply ptrans; [apply rule_wall_st1|].
        pose proof (waveSink_rad2_from0 (ar := 6) ltac:(lia) 1 c0 r0 hs ltac:(unfold r0; nlia) ltac:(unfold c0, r0; nlia)) as Hws0.
        pose proof (waveSink1_of_14m (ar := 5) ltac:(lia) 1 Hws0) as Hws1.
        assert (Hc1 : (1 + (1 + 1) + c0) / 2 = c1) by reflexivity.
        assert (Hr1 : (1 + (1 + 1) + c0) mod 2 = r1) by reflexivity.
        rewrite Hc1, Hr1, (repBlk_2 2 0) in Hws1. unfold encSlot2 in Hws1. cbn [eq0 N.eqb] in Hws1. rewrite repBlk_0 in Hws1.
        pose proof (addCarryWall_sound c1 (wallBaseSt1 km') ltac:(rewrite Haw; reflexivity)) as Hac.
        rewrite Haw in Hac; cbn [ro_tl] in Hac. apply Hws1, Hac.
      * set (c0 := (1 + cIn) / 2). set (r0 := (1 + cIn) mod 2).
        set (c1 := (3 + c0) / 2). set (r1 := (3 + c0) mod 2).
        destruct (runWLRip km c1) as [cOut rs] eqn:Hrw.
        destruct (stepRip wt (RMS1 cOut)) as [[] rtl] eqn:Hsub; [|discriminate].
        intros H rb goal hs. cbn [ro_ok ro_tl encSide].
        repeat (rewrite encSide_push11L || rewrite encSide_pushDig2 || rewrite encSide_pushWLOutRev).
        rewrite repWord_add1, wLWord_eq.
        eapply ptrans; [apply (rule_AL8_1a 1)|].
        eapply ptrans; [apply (rule_M6_one 0 0)|].
        eapply ptrans; [apply (rule_AL2_4a 1 0)|].
        eapply ptrans; [apply (rule_M6_one 0 0)|].
        eapply ptrans; [apply (rule_AL2_1a 4 0 0)|].
        pose proof (waveSink_rad2_from0 (ar := 6) ltac:(lia) 1 c0 r0 hs ltac:(unfold r0; nlia) ltac:(unfold c0, r0; nlia)) as Hws0.
        pose proof (waveSink1_of_14m (ar := 5) ltac:(lia) 1 Hws0) as Hws1.
        assert (Hc1 : (1 + (1 + 1) + c0) / 2 = c1) by reflexivity.
        assert (Hr1 : (1 + (1 + 1) + c0) mod 2 = r1) by reflexivity.
        rewrite Hc1, Hr1, (repBlk_2 2 0) in Hws1. unfold encSlot2 in Hws1. cbn [eq0 N.eqb] in Hws1. rewrite repBlk_0 in Hws1.
        destruct (runWLRip_sound km c1 _ _ (encSide wt) Hws1) as [rb' [HLw Hws']].
        rewrite Hrw in Hws'; cbn [fst snd] in Hws'.
        eapply sp_trans; [exact HLw|].
        pose proof (IH (RMS1 cOut) ltac:(rewrite Hsub; reflexivity) rb' _ Hws') as Hrec.
        rewrite Hsub in Hrec. exact Hrec.
    + (* RMAfter14 *)
      set (m' := m + 1). set (c0 := (1 + m' + cIn) / 2). set (r0 := (1 + m' + cIn) mod 2).
      destruct (isWallTail wt) eqn:Hwt.
      * apply isWallTail_eq in Hwt; subst wt.
        destruct (addCarryWall c0 (wallBaseSt1 km)) as [[] awtl] eqn:Haw; [|discriminate].
        intros H ar rb goal har hs. cbn [ro_ok ro_tl encSide].
        rewrite encSide_push11L, encSide_pushDig2.
        eapply sp_trans; [apply rule_M6_tail|].
        eapply ptrans; [apply (rule_AL2_1a 4 0 0)|].
        rewrite <- (repBlk_add1 2 0). fold m'.
        eapply ptrans; [apply rule_wall_st1|].
        pose proof (waveSink1_of_14m har m hs) as Hws1.
        pose proof (addCarryWall_sound c0 (wallBaseSt1 km) ltac:(rewrite Haw; reflexivity)) as Hac.
        rewrite Haw in Hac; cbn [ro_tl] in Hac. apply Hws1, Hac.
      * destruct (runWLRip (km + 1) c0) as [cOut rs] eqn:Hrw.
        destruct (stepRip wt (RMS1 cOut)) as [[] rtl] eqn:Hsub; [|discriminate].
        intros H ar rb goal har hs. cbn [ro_ok ro_tl encSide].
        rewrite encSide_push11L, encSide_pushDig2, encSide_pushWLOutRev.
        eapply sp_trans; [apply rule_M6_tail|].
        eapply ptrans; [apply (rule_AL2_1a 4 0 0)|].
        rewrite <- (repBlk_add1 2 0). fold m'.
        pose proof (waveSink1_of_14m har m hs) as Hws1.
        destruct (runWLRip_sound (km + 1) c0 _ _ (encSide wt) Hws1) as [rb' [HLw Hws']].
        rewrite Hrw in Hws'; cbn [fst snd] in Hws'.
        eapply sp_trans; [exact HLw|].
        pose proof (IH (RMS1 cOut) ltac:(rewrite Hsub; reflexivity) rb' _ Hws') as Hrec.
        rewrite Hsub in Hrec. exact Hrec.
Qed.


(* ========================================================================== *)
(* Section 1: RTape Encoding & Structural Lemmas                              *)
(* ========================================================================== *)

Definition encRTag (t : RTag) (lb : side) : side :=
  match t with
  | T41 => encBlk 4 1 lb
  | T14 => encBlk 1 4 lb
  | T44 => encBlk 4 4 lb
  | T71 => encBlk 7 1 lb
  | T17 => encBlk 1 7 lb
  | T74 => encBlk 7 4 lb
  | T47 => encBlk 4 7 lb
  | T101 => encBlk 10 1 lb
  | T110 => encBlk 1 10 lb
  | T1221 => encBlk 1 2 (encBlk 2 1 lb)
  end.

Fixpoint encRT (rt : RTape) : side :=
  match rt with
  | RWall km => repWord wLWord (km + 1) (encSide wallTail)
  | RCons t m tl => repBlk 1 1 m (encRTag t (encRT tl))
  | RRaw m s => repBlk 1 1 m (encSide s)
  end.

Lemma encSide_tagToStack t s : encSide (tagToStack t s) = encRTag t (encSide s).
Proof. destruct t; cbn [tagToStack encRTag]; rewrite !encSide_coalBr, !repBlk_1; reflexivity. Qed.

Lemma encSide_rtapeToStack rt : encSide (rtapeToStack rt) = encRT rt.
Proof.
  induction rt as [km|t m tl IH|m s]; cbn [rtapeToStack encRT].
  - reflexivity.
  - rewrite encSide_push11L, encSide_tagToStack, IH. reflexivity.
  - apply encSide_push11L.
Qed.

Lemma encRT_wallTailRT km : encRT (wallTailRT km) = repWord wLWord km (encSide wallTail).
Proof.
  unfold wallTailRT. destruct (eq0_spec km) as [->|Hkm].
  - cbn [encRT]. rewrite repBlk_0, repWord_0. reflexivity.
  - cbn [encRT]. replace (km - 1 + 1) with km by lia. reflexivity.
Qed.

Lemma encRT_pushRepTag0 t z a (ht : forall lb, encRTag t lb = encBlk z a lb) k : forall acc,
  encRT (pushRepTag0 t k acc) = repBlk z a k (encRT acc).
Proof.
  induction k using N.peano_ind; intro acc; unfold pushRepTag0 in *.
  - cbn [N.iter]; rewrite repBlk_0. reflexivity.
  - rewrite N.iter_succ, repBlk_succ. cbn [encRT]. rewrite repBlk_0, ht, IHk. reflexivity.
Qed.

Lemma encRT_pushRepTag t m k acc z a (ht : forall lb, encRTag t lb = encBlk z a lb) (hk : k <> 0) :
  encRT (pushRepTag t m k acc) = repBlk 1 1 m (repBlk z a k (encRT acc)).
Proof.
  unfold pushRepTag. destruct (eq0_spec k); [lia|].
  cbn [encRT]. rewrite ht, (encRT_pushRepTag0 t z a ht (k - 1) acc).
  replace k with ((k - 1) + 1) at 2 by lia. rewrite repBlk_add1. reflexivity.
Qed.

Lemma encRT_pushWLFlat0 k : forall acc,
  encRT (pushWLFlat0 k acc) = repWord wLWord k (encRT acc).
Proof.
  induction k using N.peano_ind; intro acc; unfold pushWLFlat0 in *.
  - cbn [N.iter]; rewrite repWord_0. reflexivity.
  - rewrite N.iter_succ, repWord_succ. cbn [encRT encRTag].
    rewrite repBlk_2, repBlk_1, IHk, wLWord_eq. reflexivity.
Qed.

Lemma encRT_pushWLFlat mAcc k acc (hk : k <> 0) :
  encRT (pushWLFlat mAcc k acc) = repBlk 1 1 mAcc (repWord wLWord k (encRT acc)).
Proof.
  unfold pushWLFlat. destruct (eq0_spec k); [lia|].
  cbn [encRT encRTag]. rewrite repBlk_1, encRT_pushWLFlat0.
  replace k with ((k - 1) + 1) at 2 by lia.
  rewrite repWord_add1, wLWord_eq, <- repBlk_2, <- repBlk_add. reflexivity.
Qed.

Lemma encRT_stackToRTape_n n : forall s mAcc,
  (stackDepth s <= n)%nat ->
  encRT (stackToRTape mAcc s) = repBlk 1 1 mAcc (encSide s).
Proof.
  induction n as [|n IH]; intros s mAcc Hdep.
  - destruct s; cbn [stackDepth] in Hdep; try lia; reflexivity.
  - destruct s as [|z a k rest|km wt|km wt|fc]; try reflexivity.
    + cbn [stackDepth] in Hdep. cbn [stackToRTape].
      destruct (eq1 z && eq1 a) eqn:H11.
      * apply andb_true_iff in H11 as [Hz Ha]; apply eq1_iff in Hz, Ha; subst z a.
        rewrite IH by lia. cbn [encSide]. rewrite <- repBlk_add, N.add_assoc. reflexivity.
      * destruct (eq4 z && eq1 a && (k <=? 16)) eqn:H41.
        -- rewrite !andb_true_iff in H41. destruct H41 as [[Hz Ha] _].
           apply eq4_iff in Hz; apply eq1_iff in Ha; subst z a.
           rewrite (encRT_pushRepTag T41 mAcc (k + 1) _ 4 1 (fun _ => eq_refl) ltac:(lia)).
           rewrite IH by lia. rewrite repBlk_0. reflexivity.
        -- destruct (eq1 z && eq4 a && (k <=? 16)) eqn:H14.
           ++ rewrite !andb_true_iff in H14. destruct H14 as [[Hz Ha] _].
              apply eq1_iff in Hz; apply eq4_iff in Ha; subst z a.
              rewrite (encRT_pushRepTag T14 mAcc (k + 1) _ 1 4 (fun _ => eq_refl) ltac:(lia)).
              rewrite IH by lia. rewrite repBlk_0. reflexivity.
           ++ destruct (eq4 z && eq4 a && eq0 k) eqn:H44.
              ** rewrite !andb_true_iff in H44; destruct H44 as [[Hz Ha] Hk];
                 apply eq4_iff in Hz, Ha; apply eq0_iff in Hk; subst z a k.
                 cbn [encRT encRTag encSide]. rewrite IH by lia. rewrite repBlk_0, repBlk_1. reflexivity.
              ** destruct (eq7 z && eq1 a && eq0 k) eqn:H71.
                 --- rewrite !andb_true_iff in H71; destruct H71 as [[Hz Ha] Hk];
                     apply eq7_iff in Hz; apply eq1_iff in Ha; apply eq0_iff in Hk; subst z a k.
                     cbn [encRT encRTag encSide]. rewrite IH by lia. rewrite repBlk_0, repBlk_1. reflexivity.
                 --- destruct (eq1 z && eq7 a && eq0 k) eqn:H17.
                     +++ rewrite !andb_true_iff in H17; destruct H17 as [[Hz Ha] Hk];
                         apply eq1_iff in Hz; apply eq7_iff in Ha; apply eq0_iff in Hk; subst z a k.
                         cbn [encRT encRTag encSide]. rewrite IH by lia. rewrite repBlk_0, repBlk_1. reflexivity.
                     +++ destruct (eq7 z && eq4 a && eq0 k) eqn:H74.
                         *** rewrite !andb_true_iff in H74; destruct H74 as [[Hz Ha] Hk];
                             apply eq7_iff in Hz; apply eq4_iff in Ha; apply eq0_iff in Hk; subst z a k.
                             cbn [encRT encRTag encSide]. rewrite IH by lia. rewrite repBlk_0, repBlk_1. reflexivity.
                         *** destruct (eq4 z && eq7 a && eq0 k) eqn:H47.
                             ---- rewrite !andb_true_iff in H47; destruct H47 as [[Hz Ha] Hk];
                                  apply eq4_iff in Hz; apply eq7_iff in Ha; apply eq0_iff in Hk; subst z a k.
                                  cbn [encRT encRTag encSide]. rewrite IH by lia. rewrite repBlk_0, repBlk_1. reflexivity.
                             ---- destruct ((z =? 10) && eq1 a && eq0 k) eqn:H101.
                                  ++++ rewrite !andb_true_iff in H101; destruct H101 as [[Hz Ha] Hk];
                                       apply N.eqb_eq in Hz; apply eq1_iff in Ha; apply eq0_iff in Hk; subst z a k.
                                       cbn [encRT encRTag encSide]. rewrite IH by lia. rewrite repBlk_0, repBlk_1. reflexivity.
                                  ++++ destruct (eq1 z && (a =? 10) && eq0 k) eqn:H110.
                                       **** rewrite !andb_true_iff in H110; destruct H110 as [[Hz Ha] Hk];
                                            apply eq1_iff in Hz; apply N.eqb_eq in Ha; apply eq0_iff in Hk; subst z a k.
                                            cbn [encRT encRTag encSide]. rewrite IH by lia. rewrite repBlk_0, repBlk_1. reflexivity.
                                       **** destruct (eq1 z && eq2 a && eq0 k) eqn:H12; [|reflexivity].
                                            rewrite !andb_true_iff in H12; destruct H12 as [[Hz Ha] Hk];
                                            apply eq1_iff in Hz; apply eq2_iff in Ha; apply eq0_iff in Hk; subst z a k.
                                            destruct rest as [|z2 a2 k2 rest2| | |]; try reflexivity.
                                            cbn [stackDepth] in Hdep.
                                            destruct (eq2 z2 && eq1 a2 && eq0 k2) eqn:H21; [|reflexivity].
                                            rewrite !andb_true_iff in H21; destruct H21 as [[Hz2 Ha2] Hk2];
                                            apply eq2_iff in Hz2; apply eq1_iff in Ha2; apply eq0_iff in Hk2; subst z2 a2 k2.
                                            cbn [encRT encRTag encSide]. rewrite IH by lia. rewrite repBlk_0, !repBlk_1. reflexivity.
    + cbn [stackDepth] in Hdep. cbn [stackToRTape].
      destruct (isWallTail wt) eqn:Hwt.
      * apply isWallTail_eq in Hwt; subst wt.
        destruct (eq0_spec mAcc) as [->|Hm].
        -- cbn [encRT encSide]. rewrite repBlk_0. reflexivity.
        -- cbn [encRT encRTag encSide]. rewrite repBlk_1, repWord_add1, wLWord_eq, <- repBlk_2, <- repBlk_add.
           destruct (eq0_spec km) as [->|Hkm].
           ++ cbn [encRT]. rewrite repBlk_0, repWord_0. reflexivity.
           ++ cbn [encRT]. replace (km - 1 + 1) with km by lia. reflexivity.
      * destruct (km <=? 16) eqn:Hk; [|reflexivity].
        rewrite (encRT_pushWLFlat mAcc (km + 1) _ ltac:(lia)), IH by lia.
        rewrite repBlk_0. reflexivity.
Qed.

Lemma encRT_stackToRTape s mAcc :
  encRT (stackToRTape mAcc s) = repBlk 1 1 mAcc (encSide s).
Proof. apply (encRT_stackToRTape_n (stackDepth s)); lia. Qed.

Lemma encRT_mkD2 r m tl :
  encRT (mkD2 r m tl) = repBlk 1 1 m (encDig2 r (encRT tl)).
Proof.
  unfold mkD2, encDig2. destruct (eq0_spec r) as [->|Hr]; [|reflexivity].
  destruct (eq2_spec m) as [->|Hm]; [|reflexivity].
  destruct tl as [|tg m1 tl1|]; try reflexivity.
  destruct tg; try reflexivity.
  destruct (eq1_spec m1) as [->|Hm1]; [|reflexivity].
  destruct tl1 as [km| |n s]; try reflexivity.
  - cbn [encRT encRTag]. rewrite repBlk_2, repBlk_1, repWord_add1, wLWord_eq. reflexivity.
  - destruct (eq0 n && isWallTail s) eqn:Hw; [|reflexivity].
    apply andb_true_iff in Hw as [Hn Hs]. apply eq0_iff in Hn; apply isWallTail_eq in Hs; subst n s.
    cbn [encRT encRTag]. rewrite repBlk_2, repBlk_1, repBlk_0, repWord_1, wLWord_eq. reflexivity.
Qed.

Lemma encRT_mkD4 r m tl :
  encRT (mkD4 r m tl) = repBlk 1 1 m (encDig4 r (encRT tl)).
Proof.
  unfold mkD4, encDig4.
  destruct (eq0 r); [reflexivity|].
  destruct (eq1 r); [reflexivity|].
  destruct (eq2 r); reflexivity.
Qed.

Lemma encRT_mkD8 r m tl :
  encRT (mkD8 r m tl) = repBlk 1 1 m (encDig8 r (encRT tl)).
Proof.
  unfold mkD8.
  destruct (eq0_spec r) as [->|H0]; [reflexivity|].
  destruct (eq4_spec r) as [->|H4]; [reflexivity|].
  destruct (N.eqb_spec r 6) as [->|H6]; [reflexivity|].
  destruct (eq7_spec r) as [->|H7]; [reflexivity|].
  cbn [encRT]. rewrite encSide_pushDig8, encSide_rtapeToStack. reflexivity.
Qed.

Lemma encRT_splitHead11 t :
  encRT t = repBlk 1 1 (fst (splitHead11 t)) (encSide (snd (splitHead11 t))).
Proof.
  destruct t as [km|tg k t2|n s]; cbn [splitHead11 fst snd encRT].
  - rewrite repBlk_0. reflexivity.
  - rewrite encSide_tagToStack, encSide_rtapeToStack. reflexivity.
  - reflexivity.
Qed.

Lemma encRT_head00 t :
  isRawSafe t = true ->
  exists z a lt, repBlk 1 1 (fst (splitHead11 t)) (encSide (snd (splitHead11 t))) = encBlk (z + 1) a lt.
Proof.
  destruct t as [km|tg k t2|n s]; cbn [isRawSafe splitHead11 fst snd]; intro H.
  - exists 0, 1, (encBlk 1 1 (encBlk 4 1 (encBlk 1 1 (encBlk 1 4 (repWord wLWord km (encSide wallTail)))))).
    cbn [encSide]. rewrite repBlk_0, repWord_add1, wLWord_eq. reflexivity.
  - destruct (eq0_spec k) as [->|Hk].
    + rewrite repBlk_0, encSide_tagToStack.
      destruct tg; cbn [encRTag].
      * exists 3, 1, (encSide (rtapeToStack t2)); reflexivity.
      * exists 0, 4, (encSide (rtapeToStack t2)); reflexivity.
      * exists 3, 4, (encSide (rtapeToStack t2)); reflexivity.
      * exists 6, 1, (encSide (rtapeToStack t2)); reflexivity.
      * exists 0, 7, (encSide (rtapeToStack t2)); reflexivity.
      * exists 6, 4, (encSide (rtapeToStack t2)); reflexivity.
      * exists 3, 7, (encSide (rtapeToStack t2)); reflexivity.
      * exists 9, 1, (encSide (rtapeToStack t2)); reflexivity.
      * exists 0, 10, (encSide (rtapeToStack t2)); reflexivity.
      * exists 0, 2, (encBlk 2 1 (encSide (rtapeToStack t2))); reflexivity.
    + exists 0, 1, (repBlk 1 1 (k - 1) (encSide (tagToStack tg (rtapeToStack t2)))).
      replace k with ((k - 1) + 1) at 1 by lia. rewrite repBlk_add1. reflexivity.
  - apply orb_true_iff in H as [Hn|Hst].
    + apply N.leb_le in Hn. exists 0, 1, (repBlk 1 1 (n - 1) (encSide s)).
      replace n with ((n - 1) + 1) at 1 by lia. rewrite repBlk_add1. reflexivity.
    + destruct (startsWith00_spec s Hst) as [z0 [a0 [lb He]]].
      destruct (eq0_spec n) as [->|Hn0].
      * rewrite repBlk_0. exists z0, a0, lb. exact He.
      * exists 0, 1, (repBlk 1 1 (n - 1) (encSide s)).
        replace n with ((n - 1) + 1) at 1 by lia. rewrite repBlk_add1. reflexivity.
Qed.

(* ========================================================================== *)
(* Section 2: Closed-Form Wall & Wrap Soundness                               *)
(* ========================================================================== *)

Lemma wave_dig2_10 m {x y} (hw : WaveRel x y) :
  WaveRel (encBlk 1 4 (repBlk 1 1 m x)) (encBlk 4 1 (repBlk 1 1 m y)).
Proof.
  intros ar' r.
  eapply ptrans; [apply odom_left_14|].
  eapply ptrans; [apply (wave_11 m _ _ hw 3)|].
  apply odom_ret_1.
Qed.

Lemma mw_wall_1 z :
  MultiWaveRel 1
    (encBlk 1 1 (encBlk 1 4 (repBlk 1 1 2 (encBlk 1 4 (encBlk 1 1 (encBlk 4 1 z))))))
    (encBlk 1 1 (encBlk 4 1 (wLWord *> z))).
Proof.
  assert (Hw0 : WaveRel (encBlk 4 1 z) (encBlk 1 4 z)) by (intros ar' r; apply odom_abs_0).
  pose proof (wave_dig2_10 1 Hw0) as Hw1. rewrite !repBlk_1 in Hw1.
  pose proof (mw_dig2_10 2 Hw1) as H2.
  pose proof (mw_lift_11 1 H2) as H3. rewrite !repBlk_1, repBlk_2 in H3.
  rewrite wLWord_eq. rewrite <- repBlk_2 in H3. exact H3.
Qed.

Lemma mw_wall_2 z :
  MultiWaveRel 2
    (encBlk 1 1 (encBlk 1 4 (repBlk 1 1 2 (encBlk 1 4 (encBlk 1 1 (encBlk 4 1 z))))))
    (encBlk 1 1 (encBlk 1 4 (wLWord *> z))).
Proof.
  apply (multiWave_cast (u1 := 1 + 1)); [lia|].
  eapply multiWave_trans; [apply mw_wall_1|].
  pose proof (mw_lift_11 1 (mw_dig2_01 (wLWord *> z))) as H2. rewrite !repBlk_1 in H2. exact H2.
Qed.

Lemma mw_wall_3 z :
  MultiWaveRel 3
    (encBlk 1 1 (encBlk 1 4 (repBlk 1 1 2 (encBlk 1 4 (encBlk 1 1 (encBlk 4 1 z))))))
    (encBlk 1 1 (encBlk 4 1 (repBlk 1 1 2 (encBlk 1 4 (encBlk 1 1 (encBlk 1 4 z)))))).
Proof.
  apply (multiWave_cast (u1 := 2 + 1)); [lia|].
  eapply multiWave_trans; [apply mw_wall_2|].
  rewrite wLWord_eq.
  assert (Hw0 : WaveRel (encBlk 4 1 (encBlk 1 1 (encBlk 1 4 z))) (encBlk 1 4 (encBlk 1 1 (encBlk 1 4 z))))
    by (intros ar' r; apply odom_abs_0).
  pose proof (mw_lift_11 1 (mw_dig2_10 2 Hw0)) as H3. rewrite !repBlk_1 in H3.
  rewrite repBlk_2 at 1. exact H3.
Qed.

Lemma mw_wall_4 z :
  MultiWaveRel 4
    (encBlk 1 1 (encBlk 1 4 (repBlk 1 1 2 (encBlk 1 4 (encBlk 1 1 (encBlk 4 1 z))))))
    (encBlk 1 1 (encBlk 1 4 (repBlk 1 1 2 (encBlk 1 4 (encBlk 1 1 (encBlk 1 4 z)))))).
Proof.
  apply (multiWave_cast (u1 := 3 + 1)); [lia|].
  eapply multiWave_trans; [apply mw_wall_3|].
  pose proof (mw_lift_11 1 (mw_dig2_01 (repBlk 1 1 2 (encBlk 1 4 (encBlk 1 1 (encBlk 1 4 z)))))) as H2.
  rewrite !repBlk_1 in H2. exact H2.
Qed.

Lemma appWallSt1_sound c km rb goal (hok : canWallSt1 c km = true) (hs : WaveSink c 3 rb goal) :
  cfgAL 5 (repWord wLWord (km + 1) (encSide wallTail)) (encBlk 0 0 rb) -[ tm_mir ]->+
  goal (encRT (appWallSt1 c km)).
Proof.
  eapply ptrans; [apply rule_wall_st1|].
  unfold appWallSt1.
  destruct (eq2_spec c) as [->|Hc2].
  - cbn [encRT encRTag]. rewrite repBlk_1, encSide_wallBaseSt1, repWord_add1.
    apply hs, mw_wall_2.
  - destruct (eq1_spec c) as [->|Hc1].
    + cbn [encRT encRTag]. rewrite repBlk_1, encSide_wallBaseSt1, repWord_add1.
      apply hs, mw_wall_1.
    + destruct (eq3_spec c) as [->|Hc3].
      * cbn [encRT encRTag]. rewrite !repBlk_1, encRT_wallTailRT, encSide_wallBaseSt1.
        apply hs, mw_wall_3.
      * destruct (eq4_spec c) as [->|Hc4].
        -- cbn [encRT encRTag]. rewrite !repBlk_1, encRT_wallTailRT, encSide_wallBaseSt1.
           apply hs, mw_wall_4.
        -- destruct (eq0_spec c) as [->|Hc0].
           ++ cbn [encRT encRTag]. rewrite !repBlk_1, encRT_wallTailRT, encSide_wallBaseSt1.
              apply hs, MW_zero.
           ++ unfold canWallSt1 in hok. apply orb_true_iff in hok as [Hle|Haw].
              ** apply N.leb_le in Hle. lia.
              ** rewrite encRT_stackToRTape, repBlk_0. apply hs, addCarryWall_sound, Haw.
Qed.

Lemma appWallS0_sound c km ar rb goal (har : 2 <= ar)
    (hok : canWallS0 c km = true) (hs : WaveSink c ar rb goal) :
  cfgAL 2 (encRT (RWall km)) (encBlk 0 0 (encBlk 2 ar rb)) -[ tm_mir ]->+
  goal (encRT (appWallS0 c km)).
Proof.
  unfold canWallS0 in hok. unfold appWallS0.
  destruct (eq0_spec km) as [->|Hkm]; [discriminate|].
  set (km' := km - 1).
  set (c0 := (2 + c) / 2). set (r0 := (2 + c) mod 2).
  set (c1 := (3 + c0) / 2). set (r1 := (3 + c0) mod 2).
  cbn [encRT].
  replace (km + 1) with (1 + (km' + 1)) by (unfold km'; lia).
  rewrite repWord_add, repWord_1, wLWord_eq, <- repBlk_2.
  eapply sp_trans; [apply rule_M6_tail|].
  rewrite (repBlk_2 2 0).
  eapply ptrans; [apply (rule_AL2_4a 1 0)|].
  eapply ptrans; [apply (rule_M6_one 0 0)|].
  eapply ptrans; [apply (rule_AL2_1a 4 0 0)|].
  rewrite !encRT_mkD2.
  pose proof (waveSink_rad2_from0 har 2 c0 r0 hs ltac:(unfold r0; nlia) ltac:(unfold c0, r0; nlia)) as Hws0.
  pose proof (waveSink1_of_14m (ar := 5) ltac:(lia) 1 Hws0) as Hws1.
  assert (Hc1 : (1 + (1 + 1) + c0) / 2 = c1) by reflexivity.
  assert (Hr1 : (1 + (1 + 1) + c0) mod 2 = r1) by reflexivity.
  rewrite Hc1, Hr1, (repBlk_2 2 0) in Hws1.
  unfold encSlot2 in Hws1. cbn [eq0 N.eqb] in Hws1. rewrite repBlk_1 in Hws1.
  apply (appWallSt1_sound c1 km' _ _ hok Hws1).
Qed.

Lemma appWallS23_sound arIn l1In c km rb goal
    (h1 : forall lb, cfgAL l1In (encBlk 1 1 lb) (encBlk 0 0 rb) -[ tm_mir ]->+
                     cfgAL 2 lb (encBlk 0 0 (encBlk 2 arIn rb)))
    (har : 2 <= arIn) (hok : canWallS23 c km = true) (hs : WaveSink c arIn rb goal) :
  cfgAL l1In (encRT (RWall km)) (encBlk 0 0 rb) -[ tm_mir ]->+
  goal (encRT (appWallS23 c km)).
Proof.
  unfold canWallS23 in hok. unfold appWallS23.
  destruct (eq0_spec km) as [->|Hkm]; [discriminate|].
  set (km' := km - 1).
  set (c0 := (1 + c) / 2). set (r0 := (1 + c) mod 2).
  set (c1 := (3 + c0) / 2). set (r1 := (3 + c0) mod 2).
  cbn [encRT].
  replace (km + 1) with (1 + (km' + 1)) by (unfold km'; lia).
  rewrite repWord_add, repWord_1, wLWord_eq.
  eapply ptrans; [apply h1|].
  eapply ptrans; [apply (rule_M6_one 0 0)|].
  eapply ptrans; [apply (rule_AL2_4a 1 0)|].
  eapply ptrans; [apply (rule_M6_one 0 0)|].
  eapply ptrans; [apply (rule_AL2_1a 4 0 0)|].
  rewrite !encRT_mkD2.
  pose proof (waveSink_rad2_from0 har 1 c0 r0 hs ltac:(unfold r0; nlia) ltac:(unfold c0, r0; nlia)) as Hws0.
  pose proof (waveSink1_of_14m (ar := 5) ltac:(lia) 1 Hws0) as Hws1.
  assert (Hc1 : (1 + (1 + 1) + c0) / 2 = c1) by reflexivity.
  assert (Hr1 : (1 + (1 + 1) + c0) mod 2 = r1) by reflexivity.
  rewrite Hc1, Hr1, (repBlk_2 2 0) in Hws1.
  unfold encSlot2 in Hws1. cbn [eq0 N.eqb] in Hws1. rewrite repBlk_0 in Hws1.
  apply (appWallSt1_sound c1 km' _ _ hok Hws1).
Qed.

Lemma wrap41_sound ma c ar rb rest goal (har : 2 <= ar) (hs : WaveSink c ar rb goal) (sub : RTape)
    (hsub : forall ar' rb' goal', 2 <= ar' -> WaveSink ((ma + c) / 2) ar' rb' goal' ->
      cfgAL 2 rest (encBlk 0 0 (encBlk 2 ar' rb')) -[ tm_mir ]->+ goal' (encRT sub)) :
  cfgAL 2 (repBlk 1 1 ma (encBlk 4 1 rest)) (encBlk 0 0 (encBlk 2 ar rb)) -[ tm_mir ]->+
  goal (encRT (wrap41 ma c sub)).
Proof.
  eapply sp_trans; [apply rule_M6_tail|].
  assert (HL2 : cfgAL 2 (encBlk 4 1 rest) (encBlk 0 0 (repBlk 2 0 ma (encBlk 2 ar rb))) -[ tm_mir ]->+
                cfgAL 2 rest (encBlk 0 0 (encBlk 2 5 (encSlot2 ma ar rb)))).
  { unfold encSlot2. destruct (eq0_spec ma) as [->|Hm].
    - rewrite repBlk_0. apply (rule_AL2_4a 1).
    - replace ma with ((ma - 1) + 1) at 1 by lia. rewrite repBlk_add1. apply (rule_AL2_4a 1 0). }
  eapply ptrans; [exact HL2|].
  unfold wrap41. rewrite encRT_mkD2.
  apply (hsub 5 (encSlot2 ma ar rb) _ ltac:(lia)
          (waveSink_rad2_from0 har ma ((ma + c) / 2) ((ma + c) mod 2) hs ltac:(nlia) ltac:(nlia))).
Qed.

Lemma wrap44_sound ma c ar rb rest goal (har : 2 <= ar) (hs : WaveSink c ar rb goal) (sub : RTape)
    (hsub : forall rb' goal', WaveSink ((1 + (ma + c) / 2) / 2) 3 rb' goal' ->
      cfgAL 5 rest (encBlk 0 0 rb') -[ tm_mir ]->+ goal' (encRT sub)) :
  cfgAL 2 (repBlk 1 1 ma (encBlk 4 4 rest)) (encBlk 0 0 (encBlk 2 ar rb)) -[ tm_mir ]->+
  goal (encRT (wrap44 ma c sub)).
Proof.
  eapply sp_trans; [apply rule_M6_tail|].
  assert (HL2 : cfgAL 2 (encBlk 4 4 rest) (encBlk 0 0 (repBlk 2 0 ma (encBlk 2 ar rb))) -[ tm_mir ]->+
                cfgAL 5 rest (encBlk 0 0 (encBlk 2 5 (encSlot2 ma ar rb)))).
  { unfold encSlot2. destruct (eq0_spec ma) as [->|Hm].
    - rewrite repBlk_0. apply (rule_AL2_4a 4).
    - replace ma with ((ma - 1) + 1) at 1 by lia. rewrite repBlk_add1. apply (rule_AL2_4a 4 0). }
  eapply ptrans; [exact HL2|].
  unfold wrap44. rewrite !encRT_mkD2, repBlk_0.
  apply (hsub _ _ (waveSink_step_rad2 (waveSink_rad2_from0 har ma ((ma + c) / 2) ((ma + c) mod 2) hs ltac:(nlia) ltac:(nlia)))).
Qed.

Lemma wrap14_sound ma c ar rb rest goal (har : 2 <= ar) (hs : WaveSink c ar rb goal) (sub : RTape)
    (hsub : forall rb' goal', WaveSink ((1 + (ma + 1) + c) / 2) 3 rb' goal' ->
      cfgAL 5 rest (encBlk 0 0 rb') -[ tm_mir ]->+ goal' (encRT sub)) :
  cfgAL 2 (repBlk 1 1 ma (encBlk 1 4 rest)) (encBlk 0 0 (encBlk 2 ar rb)) -[ tm_mir ]->+
  goal (encRT (wrap14 ma c sub)).
Proof.
  eapply sp_trans; [apply rule_M6_tail|].
  eapply ptrans; [apply (rule_AL2_1a 4 0 0)|].
  rewrite <- (repBlk_add1 2 0).
  unfold wrap14. rewrite encRT_mkD2.
  apply (hsub _ _ (waveSink1_of_14m har ma hs)).
Qed.

Lemma wrap1414_sound ma c ar rb rest goal (har : 2 <= ar) (hs : WaveSink c ar rb goal) (sub : RTape)
    (hsub : forall rb' goal', WaveSink ((1 + (1 + (ma + 1) + c) / 2) / 2) 3 rb' goal' ->
      cfgAL 5 rest (encBlk 0 0 rb') -[ tm_mir ]->+ goal' (encRT sub)) :
  cfgAL 2 (repBlk 1 1 ma (encBlk 1 4 (encBlk 1 4 rest))) (encBlk 0 0 (encBlk 2 ar rb)) -[ tm_mir ]->+
  goal (encRT (wrap1414 ma c sub)).
Proof.
  eapply sp_trans; [apply rule_M6_tail|].
  eapply ptrans; [apply (rule_AL2_1a 4 0 0)|].
  rewrite <- (repBlk_add1 2 0).
  eapply ptrans; [apply (rule_AL5_1a 4)|].
  unfold wrap1414. rewrite !encRT_mkD2, repBlk_0.
  apply (hsub _ _ (waveSink_step_rad2 (waveSink1_of_14m har ma hs))).
Qed.

Lemma wrap17_sound ma c ar rb rest goal (har : 2 <= ar) (hs : WaveSink c ar rb goal) (sub : RTape)
    (hsub : forall rb' goal', WaveSink ((1 + (ma + 1) + c) / 4) 6 rb' goal' ->
      cfgAL 8 rest (encBlk 0 0 rb') -[ tm_mir ]->+ goal' (encRT sub)) :
  cfgAL 2 (repBlk 1 1 ma (encBlk 1 7 rest)) (encBlk 0 0 (encBlk 2 ar rb)) -[ tm_mir ]->+
  goal (encRT (wrap17 ma c sub)).
Proof.
  eapply sp_trans; [apply rule_M6_tail|].
  eapply ptrans; [apply (rule_AL2_1a 7 0 0)|].
  rewrite <- (repBlk_add1 2 0).
  unfold wrap17. rewrite encRT_mkD4.
  apply (hsub _ _ (waveSink_rad4_17m har ma hs)).
Qed.

(* ========================================================================== *)
(* Section 3: RModeRel & applyRipRT_sound                                     *)
(* ========================================================================== *)

Definition RModeRel (md : RMode) (rt out : RTape) : Prop :=
  match md with
  | MDS0 c =>
      forall ar rb goal, 2 <= ar -> WaveSink c ar rb goal ->
        cfgAL 2 (encRT rt) (encBlk 0 0 (encBlk 2 ar rb)) -[ tm_mir ]->+ goal (encRT out)
  | MDS1 c =>
      forall rb goal, WaveSink c 3 rb goal ->
        cfgAL 5 (encRT rt) (encBlk 0 0 rb) -[ tm_mir ]->+ goal (encRT out)
  | MDS2 c =>
      forall rb goal, WaveSink c 6 rb goal ->
        cfgAL 8 (encRT rt) (encBlk 0 0 rb) -[ tm_mir ]->+ goal (encRT out)
  | MDS3 c =>
      forall rb goal, WaveSink c 9 rb goal ->
        cfgAL 11 (encRT rt) (encBlk 0 0 rb) -[ tm_mir ]->+ goal (encRT out)
  | MDA41 m c =>
      forall ar rb goal, 2 <= ar -> WaveSink c ar rb goal ->
        cfgAL 2 (repBlk 1 1 m (encBlk 4 1 (encRT rt))) (encBlk 0 0 (encBlk 2 ar rb)) -[ tm_mir ]->+ goal (encRT out)
  | MDA44 m c =>
      forall ar rb goal, 2 <= ar -> WaveSink c ar rb goal ->
        cfgAL 2 (repBlk 1 1 m (encBlk 4 4 (encRT rt))) (encBlk 0 0 (encBlk 2 ar rb)) -[ tm_mir ]->+ goal (encRT out)
  | MDA14 m c =>
      forall ar rb goal, 2 <= ar -> WaveSink c ar rb goal ->
        cfgAL 2 (repBlk 1 1 m (encBlk 1 4 (encRT rt))) (encBlk 0 0 (encBlk 2 ar rb)) -[ tm_mir ]->+ goal (encRT out)
  | MDA1414 m c =>
      forall ar rb goal, 2 <= ar -> WaveSink c ar rb goal ->
        cfgAL 2 (repBlk 1 1 m (encBlk 1 4 (encBlk 1 4 (encRT rt)))) (encBlk 0 0 (encBlk 2 ar rb)) -[ tm_mir ]->+ goal (encRT out)
  | MDA17 m c =>
      forall ar rb goal, 2 <= ar -> WaveSink c ar rb goal ->
        cfgAL 2 (repBlk 1 1 m (encBlk 1 7 (encRT rt))) (encBlk 0 0 (encBlk 2 ar rb)) -[ tm_mir ]->+ goal (encRT out)
  end.

Lemma appS0Tag_sound tag m c rest goB go
    (hgo : forall md, goB md = true -> RModeRel md rest (go md))
    (hok : canS0Tag goB tag m c rest = true) :
  forall ar rb goal, 2 <= ar -> WaveSink c ar rb goal ->
    cfgAL 2 (repBlk 1 1 m (encRTag tag (encRT rest))) (encBlk 0 0 (encBlk 2 ar rb)) -[ tm_mir ]->+
    goal (encRT (appS0Tag go tag m c rest)).
Proof.
  intros ar rb goal har hs.
  destruct tag; cbn [canS0Tag] in hok; cbn [appS0Tag encRTag].
  - exact (hgo (MDA41 m c) hok ar rb goal har hs).
  - exact (hgo (MDA14 m c) hok ar rb goal har hs).
  - exact (hgo (MDA44 m c) hok ar rb goal har hs).
  - apply andb_true_iff in hok as [Hm Hrec]. apply N.leb_le in Hm.
    set (km := m - 2). set (c0 := (km + c) / 4). set (r0 := (km + c) mod 4).
    eapply sp_trans; [apply rule_M6_tail|].
    assert (HL2 : cfgAL 2 (encBlk 7 1 (encRT rest)) (encBlk 0 0 (repBlk 2 0 m (encBlk 2 ar rb))) -[ tm_mir ]->+
                  cfgAL 2 (encRT rest) (encBlk 0 0 (encBlk 2 8 (encBlk 0 2 (encBlk 0 2 (encSlot2 km ar rb)))))).
    { replace m with (2 + km) by (unfold km; lia). rewrite repBlk_add, repBlk_2.
      unfold encSlot2. destruct (eq0_spec km) as [->|Hkm].
      - rewrite repBlk_0. apply (rule_AL2_7a 1).
      - replace km with ((km - 1) + 1) at 1 by lia. rewrite repBlk_add1. apply (rule_AL2_7a 1 0). }
    eapply ptrans; [exact HL2|].
    rewrite encRT_mkD4.
    pose proof (waveSink_rad4_from0 har km c0 r0 hs ltac:(unfold r0; nlia) ltac:(unfold c0, r0; nlia)) as Hws.
    replace (km + 2) with m in Hws by (unfold km; lia).
    exact (hgo (MDS0 c0) Hrec 8 _ _ ltac:(lia) Hws).
  - exact (hgo (MDA17 m c) hok ar rb goal har hs).
  - apply andb_true_iff in hok as [Hm Hrec]. apply N.leb_le in Hm.
    set (km := m - 2). set (c0 := (km + c) / 4). set (r0 := (km + c) mod 4).
    set (c1 := (1 + c0) / 2). set (r1 := (1 + c0) mod 2).
    eapply sp_trans; [apply rule_M6_tail|].
    assert (HL2 : cfgAL 2 (encBlk 7 4 (encRT rest)) (encBlk 0 0 (repBlk 2 0 m (encBlk 2 ar rb))) -[ tm_mir ]->+
                  cfgAL 5 (encRT rest) (encBlk 0 0 (encBlk 2 8 (encBlk 0 2 (encBlk 0 2 (encSlot2 km ar rb)))))).
    { replace m with (2 + km) by (unfold km; lia). rewrite repBlk_add, repBlk_2.
      unfold encSlot2. destruct (eq0_spec km) as [->|Hkm].
      - rewrite repBlk_0. apply (rule_AL2_7a 4).
      - replace km with ((km - 1) + 1) at 1 by lia. rewrite repBlk_add1. apply (rule_AL2_7a 4 0). }
    eapply ptrans; [exact HL2|].
    rewrite encRT_mkD4, encRT_mkD2, repBlk_0.
    pose proof (waveSink_rad4_from0 har km c0 r0 hs ltac:(unfold r0; nlia) ltac:(unfold c0, r0; nlia)) as Hws0.
    replace (km + 2) with m in Hws0 by (unfold km; lia).
    exact (hgo (MDS1 c1) Hrec _ _ (waveSink_step_rad2 Hws0)).
  - set (c0 := (m + c) / 2). set (r0 := (m + c) mod 2).
    set (c1 := (1 + c0) / 4). set (r1 := (1 + c0) mod 4).
    eapply sp_trans; [apply rule_M6_tail|].
    assert (HL2 : cfgAL 2 (encBlk 4 7 (encRT rest)) (encBlk 0 0 (repBlk 2 0 m (encBlk 2 ar rb))) -[ tm_mir ]->+
                  cfgAL 8 (encRT rest) (encBlk 0 0 (encBlk 2 5 (encSlot2 m ar rb)))).
    { unfold encSlot2. destruct (eq0_spec m) as [->|Hm].
      - rewrite repBlk_0. apply (rule_AL2_4a 7).
      - replace m with ((m - 1) + 1) at 1 by lia. rewrite repBlk_add1. apply (rule_AL2_4a 7 0). }
    eapply ptrans; [exact HL2|].
    rewrite encRT_mkD2, encRT_mkD4, repBlk_0.
    exact (hgo (MDS2 c1) hok _ _
      (waveSink_step_rad4 (waveSink_rad2_from0 har m c0 r0 hs ltac:(unfold r0; nlia) ltac:(unfold c0, r0; nlia)))).
  - apply andb_true_iff in hok as [Hm Hrec]. apply N.leb_le in Hm.
    set (km := m - 6). set (c0 := (km + c) / 8). set (r0 := (km + c) mod 8).
    eapply sp_trans; [apply rule_M6_tail|].
    assert (HL2 : cfgAL 2 (encBlk 10 1 (encRT rest)) (encBlk 0 0 (repBlk 2 0 m (encBlk 2 ar rb))) -[ tm_mir ]->+
                  cfgAL 2 (encRT rest) (encBlk 0 0 (encBlk 2 11 (repBlk 0 2 6 (encSlot2 km ar rb))))).
    { replace m with (6 + km) by (unfold km; lia). rewrite repBlk_add.
      unfold encSlot2. destruct (eq0_spec km) as [->|Hkm].
      - rewrite repBlk_0. apply (rule_AL2_10a 1).
      - replace km with ((km - 1) + 1) at 1 by lia. rewrite repBlk_add1. apply (rule_AL2_10a 1 0). }
    eapply ptrans; [exact HL2|].
    rewrite encRT_mkD8.
    pose proof (waveSink_rad8_from0 har km 6 c0 r0 hs ltac:(lia) ltac:(unfold r0; nlia) ltac:(unfold c0, r0; nlia)) as Hws.
    replace (km + 6) with m in Hws by (unfold km; lia).
    exact (hgo (MDS0 c0) Hrec 11 _ _ ltac:(lia) Hws).
  - set (m' := m + 1). set (c0 := (1 + m' + c) / 8). set (r0 := (1 + m' + c) mod 8).
    eapply sp_trans; [apply rule_M6_tail|].
    eapply ptrans; [apply (rule_AL2_1a 10 0 0)|].
    rewrite <- (repBlk_add1 2 0), encRT_mkD8.
    exact (hgo (MDS3 c0) hok _ _ (waveSink_rad8_110m har m hs)).
  - destruct (isRawSafe rest) eqn:Hsf; [|discriminate].
    pose proof (encRT_splitHead11 rest) as Hsh.
    pose proof (encRT_head00 rest Hsf) as Hhd.
    destruct (splitHead11 rest) as [n ptl] eqn:Hsp.
    cbn [fst snd] in Hsh, Hhd.
    set (kb := m + 3) in *. set (ktot := kb + c) in *.
    apply N.eqb_eq in hok.
    assert (Hbv : ktot = bitsVal (bitsOfN (ktot - 1)) + 1) by (rewrite bitsVal_bitsOfN; unfold ktot, kb; lia).
    destruct (addCarryBits_sound (bitsOfN (ktot - 1)) 0 1 ktot ptl
                (fun _ => conj (N.le_refl 1) Hbv) ltac:(intros; lia) ltac:(intros; lia) ltac:(intros; lia) ltac:(lia)) as [_ Hpos].
    rewrite hok in Hpos. specialize (Hpos ltac:(unfold ktot, kb; lia)).
    rewrite Hsh, encRT_stackToRTape.
    apply (ruleC_waves m kb n c ar har eq_refl _ _ rb Hhd goal hs (mw_lift_11 n Hpos)).
Qed.

Lemma appSkTag_sound arIn l1In tag m c rest goB go
    (hgo : forall md, goB md = true -> RModeRel md rest (go md))
    (hrule : forall a lb rb, cfgAL l1In (encBlk 1 a lb) (encBlk 0 0 rb) -[ tm_mir ]->+
                             cfgAL (a + 1) lb (encBlk 0 0 (encBlk 2 arIn rb)))
    (har : 2 <= arIn) (hok : canSkTag goB tag m c rest = true) :
  forall rb goal, WaveSink c arIn rb goal ->
    cfgAL l1In (repBlk 1 1 m (encRTag tag (encRT rest))) (encBlk 0 0 rb) -[ tm_mir ]->+
    goal (encRT (appSkTag go tag m c rest)).
Proof.
  intros rb goal hs. unfold canSkTag in hok. unfold appSkTag.
  destruct (eq0_spec m) as [->|Hm].
  - cbn [negb] in hok |- *. rewrite repBlk_0.
    destruct tag; try discriminate; cbn [encRTag].
    + eapply ptrans; [apply (hrule 4)|]. rewrite encRT_mkD2, repBlk_0.
      exact (hgo (MDS1 ((1 + c) / 2)) hok _ _ (waveSink_step_rad2 hs)).
    + eapply ptrans; [apply (hrule 7)|]. rewrite encRT_mkD4, repBlk_0.
      exact (hgo (MDS2 ((1 + c) / 4)) hok _ _ (waveSink_step_rad4 hs)).
    + eapply ptrans; [apply (hrule 10)|]. rewrite encRT_mkD8, repBlk_0.
      exact (hgo (MDS3 ((1 + c) / 8)) hok _ _ (waveSink_step_rad8 hs)).
  - cbn [negb] in hok |- *.
    replace m with ((m - 1) + 1) at 1 by lia. rewrite repBlk_add1.
    eapply ptrans; [apply (hrule 1)|].
    exact (appS0Tag_sound tag (m - 1) c rest goB go hgo hok arIn rb goal har hs).
Qed.

Lemma applyRipRT_sound rt : forall md,
  canRipRT rt md = true -> RModeRel md rt (applyRipRT rt md).
Proof.
  induction rt as [km|tag m rest IH|m s]; intros md hok;
    cbn [canRipRT] in hok; cbn [applyRipRT].
  - (* RWall km *)
    destruct md as [c|c|c|c|ma c|ma c|ma c|ma c|ma c]; cbn [RModeRel].
    + intros ar rb g har hs. exact (appWallS0_sound c km ar rb g har hok hs).
    + intros rb g hs. exact (appWallSt1_sound c km rb g hok hs).
    + intros rb g hs. exact (appWallS23_sound 6 8 c km rb g (fun lb => rule_AL8_1a_gen 1 lb rb) ltac:(lia) hok hs).
    + intros rb g hs. exact (appWallS23_sound 9 11 c km rb g (fun lb => rule_AL11_1a_gen 1 lb rb) ltac:(lia) hok hs).
    + intros ar rb g har hs.
      exact (wrap41_sound ma c ar rb _ g har hs _ (fun ar' rb' g' har' hs' => appWallS0_sound _ km ar' rb' g' har' hok hs')).
    + intros ar rb g har hs.
      exact (wrap44_sound ma c ar rb _ g har hs _ (fun rb' g' hs' => appWallSt1_sound _ km rb' g' hok hs')).
    + intros ar rb g har hs.
      exact (wrap14_sound ma c ar rb _ g har hs _ (fun rb' g' hs' => appWallSt1_sound _ km rb' g' hok hs')).
    + intros ar rb g har hs.
      exact (wrap1414_sound ma c ar rb _ g har hs _ (fun rb' g' hs' => appWallSt1_sound _ km rb' g' hok hs')).
    + intros ar rb g har hs.
      exact (wrap17_sound ma c ar rb _ g har hs _ (fun rb' g' hs' => appWallS23_sound 6 8 _ km rb' g' (fun lb => rule_AL8_1a_gen 1 lb rb') ltac:(lia) hok hs')).
  - (* RCons tag m rest *)
    destruct md as [c|c|c|c|ma c|ma c|ma c|ma c|ma c]; cbn [RModeRel encRT].
    + exact (appS0Tag_sound tag m c rest _ _ IH hok).
    + exact (appSkTag_sound 3 5 tag m c rest _ _ IH rule_AL5_1a ltac:(lia) hok).
    + exact (appSkTag_sound 6 8 tag m c rest _ _ IH rule_AL8_1a_gen ltac:(lia) hok).
    + exact (appSkTag_sound 9 11 tag m c rest _ _ IH rule_AL11_1a_gen ltac:(lia) hok).
    + (* MDA41 *)
      intros ar rb g har hs.
      assert (Hfb : canS0Tag (canRipRT rest) tag m ((ma + c) / 2) rest = true ->
        cfgAL 2 (repBlk 1 1 ma (encBlk 4 1 (repBlk 1 1 m (encRTag tag (encRT rest))))) (encBlk 0 0 (encBlk 2 ar rb)) -[ tm_mir ]->+
        g (encRT (wrap41 ma c (appS0Tag (applyRipRT rest) tag m ((ma + c) / 2) rest)))).
      { intro h. exact (wrap41_sound ma c ar rb _ g har hs _
          (fun ar' rb' g' har' hs' => appS0Tag_sound tag m ((ma + c) / 2) rest _ _ IH h ar' rb' g' har' hs')). }
      destruct tag; cbn [canA41Tag] in hok; cbn [appA41Tag]; try (exact (Hfb hok)).
      * (* T71 *)
        destruct (eq0_spec m) as [->|Hm0].
        -- destruct (N.leb_spec 4 ma) as [Hma|Hma]; [|discriminate].
           set (km := ma - 4). eapply sp_trans; [apply rule_M6_tail|].
           rewrite repBlk_0. cbn [encRTag].
           assert (H2 : cfgAL 2 (encBlk 4 1 (encBlk 7 1 (encRT rest))) (encBlk 0 0 (repBlk 2 0 ma (encBlk 2 ar rb))) -[ tm_mir ]->+
                        cfgAL 2 (encBlk 7 1 (encRT rest)) (encBlk 0 0 (encBlk 2 5 (encBlk 0 0 (repBlk 2 0 (km + 3) (encBlk 2 ar rb)))))).
           { replace ma with ((km + 3) + 1) by (unfold km; lia). rewrite repBlk_add1. apply (rule_AL2_4a 1 0). }
           eapply ptrans; [exact H2|].
           assert (H3 : cfgAL 2 (encBlk 7 1 (encRT rest)) (encBlk 0 0 (encBlk 2 5 (encBlk 0 0 (repBlk 2 0 (km + 3) (encBlk 2 ar rb))))) -[ tm_mir ]->+
                        cfgAL 2 (encRT rest) (encBlk 0 0 (encBlk 2 8 (encBlk 0 5 (repBlk 0 2 4 (encSlot2 km ar rb)))))).
           { replace (km + 3) with (3 + km) by lia. rewrite repBlk_add, repBlk_3.
             change (repBlk 0 2 4 (encSlot2 km ar rb)) with (encBlk 0 2 (encBlk 0 2 (encBlk 0 2 (encBlk 0 2 (encSlot2 km ar rb))))).
             unfold encSlot2. destruct (eq0_spec km) as [->|Hkm].
             - rewrite repBlk_0. apply (rule_AL2_7a_25_0 1).
             - replace km with ((km - 1) + 1) at 1 by lia. rewrite repBlk_add1. apply (rule_AL2_7a_25_0 1 0). }
           eapply ptrans; [exact H3|].
           unfold appR24. rewrite encRT_mkD2, encRT_mkD4, repBlk_0.
           exact (IH (MDS0 (((km + c) / 2) / 4)) hok 8 _ _ ltac:(lia) (waveSink_r24_g0 har km 4 hs ltac:(lia))).
        -- destruct (eq1_spec m) as [->|Hm1]; [|exact (Hfb hok)].
           destruct (N.leb_spec 2 ma) as [Hma|Hma]; [|discriminate].
           set (km := ma - 2). eapply sp_trans; [apply rule_M6_tail|].
           rewrite repBlk_1. cbn [encRTag].
           assert (H2 : cfgAL 2 (encBlk 4 1 (encBlk 1 1 (encBlk 7 1 (encRT rest)))) (encBlk 0 0 (repBlk 2 0 ma (encBlk 2 ar rb))) -[ tm_mir ]->+
                        cfgAL 2 (encBlk 1 1 (encBlk 7 1 (encRT rest))) (encBlk 0 0 (encBlk 2 5 (encBlk 0 0 (repBlk 2 0 (km + 1) (encBlk 2 ar rb)))))).
           { replace ma with ((km + 1) + 1) by (unfold km; lia). rewrite repBlk_add1. apply (rule_AL2_4a 1 0). }
           eapply ptrans; [exact H2|].
           eapply ptrans; [apply (rule_M6_one 0 0)|].
           assert (H4 : cfgAL 2 (encBlk 7 1 (encRT rest)) (encBlk 0 0 (encBlk 2 0 (encBlk 2 5 (encBlk 0 0 (repBlk 2 0 (km + 1) (encBlk 2 ar rb)))))) -[ tm_mir ]->+
                        cfgAL 2 (encRT rest) (encBlk 0 0 (encBlk 2 8 (encBlk 0 2 (encBlk 0 5 (repBlk 0 2 2 (encSlot2 km ar rb))))))).
           { rewrite repBlk_add1, repBlk_2. unfold encSlot2. destruct (eq0_spec km) as [->|Hkm].
             - rewrite repBlk_0. apply (rule_AL2_7a_25_1 1).
             - replace km with ((km - 1) + 1) at 1 by lia. rewrite repBlk_add1. apply (rule_AL2_7a_25_1 1 0). }
           eapply ptrans; [exact H4|].
           unfold appR24. rewrite encRT_mkD2, encRT_mkD4, repBlk_1.
           exact (IH (MDS0 (((km + c) / 2) / 4)) hok 8 _ _ ltac:(lia) (waveSink_r24_g1 har km 2 hs ltac:(lia))).
      * (* T74 *)
        destruct (eq0_spec m) as [->|Hm0].
        -- destruct (N.leb_spec 4 ma) as [Hma|Hma]; [|discriminate].
           set (km := ma - 4). eapply sp_trans; [apply rule_M6_tail|].
           rewrite repBlk_0. cbn [encRTag].
           assert (H2 : cfgAL 2 (encBlk 4 1 (encBlk 7 4 (encRT rest))) (encBlk 0 0 (repBlk 2 0 ma (encBlk 2 ar rb))) -[ tm_mir ]->+
                        cfgAL 2 (encBlk 7 4 (encRT rest)) (encBlk 0 0 (encBlk 2 5 (encBlk 0 0 (repBlk 2 0 (km + 3) (encBlk 2 ar rb)))))).
           { replace ma with ((km + 3) + 1) by (unfold km; lia). rewrite repBlk_add1. apply (rule_AL2_4a 1 0). }
           eapply ptrans; [exact H2|].
           assert (H3 : cfgAL 2 (encBlk 7 4 (encRT rest)) (encBlk 0 0 (encBlk 2 5 (encBlk 0 0 (repBlk 2 0 (km + 3) (encBlk 2 ar rb))))) -[ tm_mir ]->+
                        cfgAL 5 (encRT rest) (encBlk 0 0 (encBlk 2 8 (encBlk 0 5 (repBlk 0 2 4 (encSlot2 km ar rb)))))).
           { replace (km + 3) with (3 + km) by lia. rewrite repBlk_add, repBlk_3.
             change (repBlk 0 2 4 (encSlot2 km ar rb)) with (encBlk 0 2 (encBlk 0 2 (encBlk 0 2 (encBlk 0 2 (encSlot2 km ar rb))))).
             unfold encSlot2. destruct (eq0_spec km) as [->|Hkm].
             - rewrite repBlk_0. apply (rule_AL2_7a_25_0 4).
             - replace km with ((km - 1) + 1) at 1 by lia. rewrite repBlk_add1. apply (rule_AL2_7a_25_0 4 0). }
           eapply ptrans; [exact H3|].
           unfold appR24. rewrite encRT_mkD2, encRT_mkD4, encRT_mkD2, !repBlk_0.
           exact (IH (MDS1 _) hok _ _ (waveSink_step_rad2 (waveSink_r24_g0 har km 4 hs ltac:(lia)))).
        -- destruct (eq1_spec m) as [->|Hm1]; [|exact (Hfb hok)].
           destruct (N.leb_spec 2 ma) as [Hma|Hma]; [|discriminate].
           set (km := ma - 2). eapply sp_trans; [apply rule_M6_tail|].
           rewrite repBlk_1. cbn [encRTag].
           assert (H2 : cfgAL 2 (encBlk 4 1 (encBlk 1 1 (encBlk 7 4 (encRT rest)))) (encBlk 0 0 (repBlk 2 0 ma (encBlk 2 ar rb))) -[ tm_mir ]->+
                        cfgAL 2 (encBlk 1 1 (encBlk 7 4 (encRT rest))) (encBlk 0 0 (encBlk 2 5 (encBlk 0 0 (repBlk 2 0 (km + 1) (encBlk 2 ar rb)))))).
           { replace ma with ((km + 1) + 1) by (unfold km; lia). rewrite repBlk_add1. apply (rule_AL2_4a 1 0). }
           eapply ptrans; [exact H2|].
           eapply ptrans; [apply (rule_M6_one 0 0)|].
           assert (H4 : cfgAL 2 (encBlk 7 4 (encRT rest)) (encBlk 0 0 (encBlk 2 0 (encBlk 2 5 (encBlk 0 0 (repBlk 2 0 (km + 1) (encBlk 2 ar rb)))))) -[ tm_mir ]->+
                        cfgAL 5 (encRT rest) (encBlk 0 0 (encBlk 2 8 (encBlk 0 2 (encBlk 0 5 (repBlk 0 2 2 (encSlot2 km ar rb))))))).
           { rewrite repBlk_add1, repBlk_2. unfold encSlot2. destruct (eq0_spec km) as [->|Hkm].
             - rewrite repBlk_0. apply (rule_AL2_7a_25_1 4).
             - replace km with ((km - 1) + 1) at 1 by lia. rewrite repBlk_add1. apply (rule_AL2_7a_25_1 4 0). }
           eapply ptrans; [exact H4|].
           unfold appR24. rewrite encRT_mkD2, encRT_mkD4, encRT_mkD2, repBlk_1, repBlk_0.
           exact (IH (MDS1 _) hok _ _ (waveSink_step_rad2 (waveSink_r24_g1 har km 2 hs ltac:(lia)))).
    + (* MDA44 *)
      intros ar rb g har hs.
      assert (Hfb : canSkTag (canRipRT rest) tag m ((1 + (ma + c) / 2) / 2) rest = true ->
        cfgAL 2 (repBlk 1 1 ma (encBlk 4 4 (repBlk 1 1 m (encRTag tag (encRT rest))))) (encBlk 0 0 (encBlk 2 ar rb)) -[ tm_mir ]->+
        g (encRT (wrap44 ma c (appSkTag (applyRipRT rest) tag m ((1 + (ma + c) / 2) / 2) rest)))).
      { intro h. exact (wrap44_sound ma c ar rb _ g har hs _
          (fun rb' g' hs' => appSkTag_sound 3 5 tag m _ rest _ _ IH rule_AL5_1a ltac:(lia) h rb' g' hs')). }
      destruct tag; cbn [canA44Tag] in hok; cbn [appA44Tag]; try (exact (Hfb hok)).
      * (* T41 *)
        destruct (eq0_spec m) as [->|Hm0]; [|exact (Hfb hok)].
        destruct (N.leb_spec 2 ma) as [Hma|Hma]; [|discriminate].
        set (km := ma - 2). eapply sp_trans; [apply rule_M6_tail|].
        rewrite repBlk_0. cbn [encRTag].
        assert (H2 : cfgAL 2 (encBlk 4 4 (encBlk 4 1 (encRT rest))) (encBlk 0 0 (repBlk 2 0 ma (encBlk 2 ar rb))) -[ tm_mir ]->+
                     cfgAL 5 (encBlk 4 1 (encRT rest)) (encBlk 0 0 (encBlk 2 5 (encBlk 0 0 (repBlk 2 0 (km + 1) (encBlk 2 ar rb)))))).
        { replace ma with ((km + 1) + 1) by (unfold km; lia). rewrite repBlk_add1. apply (rule_AL2_4a 4 0). }
        eapply ptrans; [exact H2|].
        assert (H3 : cfgAL 5 (encBlk 4 1 (encRT rest)) (encBlk 0 0 (encBlk 2 5 (encBlk 0 0 (repBlk 2 0 (km + 1) (encBlk 2 ar rb))))) -[ tm_mir ]->+
                     cfgAL 2 (encRT rest) (encBlk 0 0 (encBlk 2 8 (encBlk 0 5 (repBlk 0 2 2 (encSlot2 km ar rb)))))).
        { rewrite repBlk_add1, repBlk_2. unfold encSlot2. destruct (eq0_spec km) as [->|Hkm].
          - rewrite repBlk_0. apply (rule_AL5_4a_25 1).
          - replace km with ((km - 1) + 1) at 1 by lia. rewrite repBlk_add1. apply (rule_AL5_4a_25 1 0). }
        eapply ptrans; [exact H3|].
        unfold appR24. rewrite encRT_mkD2, encRT_mkD4, repBlk_0.
        exact (IH (MDS0 _) hok 8 _ _ ltac:(lia) (waveSink_r24_g0 har km 2 hs ltac:(lia))).
      * (* T44 *)
        destruct (eq0_spec m) as [->|Hm0]; [|exact (Hfb hok)].
        destruct (N.leb_spec 2 ma) as [Hma|Hma]; [|discriminate].
        set (km := ma - 2). eapply sp_trans; [apply rule_M6_tail|].
        rewrite repBlk_0. cbn [encRTag].
        assert (H2 : cfgAL 2 (encBlk 4 4 (encBlk 4 4 (encRT rest))) (encBlk 0 0 (repBlk 2 0 ma (encBlk 2 ar rb))) -[ tm_mir ]->+
                     cfgAL 5 (encBlk 4 4 (encRT rest)) (encBlk 0 0 (encBlk 2 5 (encBlk 0 0 (repBlk 2 0 (km + 1) (encBlk 2 ar rb)))))).
        { replace ma with ((km + 1) + 1) by (unfold km; lia). rewrite repBlk_add1. apply (rule_AL2_4a 4 0). }
        eapply ptrans; [exact H2|].
        assert (H3 : cfgAL 5 (encBlk 4 4 (encRT rest)) (encBlk 0 0 (encBlk 2 5 (encBlk 0 0 (repBlk 2 0 (km + 1) (encBlk 2 ar rb))))) -[ tm_mir ]->+
                     cfgAL 5 (encRT rest) (encBlk 0 0 (encBlk 2 8 (encBlk 0 5 (repBlk 0 2 2 (encSlot2 km ar rb)))))).
        { rewrite repBlk_add1, repBlk_2. unfold encSlot2. destruct (eq0_spec km) as [->|Hkm].
          - rewrite repBlk_0. apply (rule_AL5_4a_25 4).
          - replace km with ((km - 1) + 1) at 1 by lia. rewrite repBlk_add1. apply (rule_AL5_4a_25 4 0). }
        eapply ptrans; [exact H3|].
        unfold appR24. rewrite encRT_mkD2, encRT_mkD4, encRT_mkD2, !repBlk_0.
        exact (IH (MDS1 _) hok _ _ (waveSink_step_rad2 (waveSink_r24_g0 har km 2 hs ltac:(lia)))).
    + (* MDA14 *)
      intros ar rb g har hs.
      assert (Hfb : canSkTag (canRipRT rest) tag m ((1 + (ma + 1) + c) / 2) rest = true ->
        cfgAL 2 (repBlk 1 1 ma (encBlk 1 4 (repBlk 1 1 m (encRTag tag (encRT rest))))) (encBlk 0 0 (encBlk 2 ar rb)) -[ tm_mir ]->+
        g (encRT (wrap14 ma c (appSkTag (applyRipRT rest) tag m ((1 + (ma + 1) + c) / 2) rest)))).
      { intro h. exact (wrap14_sound ma c ar rb _ g har hs _
          (fun rb' g' hs' => appSkTag_sound 3 5 tag m _ rest _ _ IH rule_AL5_1a ltac:(lia) h rb' g' hs')). }
      destruct tag; cbn [canA14Tag] in hok; cbn [appA14Tag]; try (exact (Hfb hok)).
      * (* T41 *)
        destruct (eq0_spec m) as [->|Hm0]; [|exact (Hfb hok)].
        eapply sp_trans; [apply rule_M6_tail|].
        rewrite repBlk_0. cbn [encRTag].
        eapply ptrans; [apply (rule_AL2_1a 4 0 0)|].
        assert (H3 : cfgAL 5 (encBlk 4 1 (encRT rest)) (encBlk 0 0 (encBlk 2 0 (repBlk 2 0 ma (encBlk 2 ar rb)))) -[ tm_mir ]->+
                     cfgAL 2 (encRT rest) (encBlk 0 0 (encBlk 2 8 (encBlk 0 2 (encSlot2 ma ar rb))))).
        { unfold encSlot2. destruct (eq0_spec ma) as [->|Hma].
          - rewrite repBlk_0. apply (rule_AL5_4a_20 1).
          - replace ma with ((ma - 1) + 1) at 1 by lia. rewrite repBlk_add1. apply (rule_AL5_4a_20 1 0). }
        eapply ptrans; [exact H3|].
        rewrite encRT_mkD4.
        exact (IH (MDS0 _) hok 8 _ _ ltac:(lia) (waveSink_ruleA har ma ((ma + c) / 4) ((ma + c) mod 4) hs ltac:(nlia) ltac:(nlia))).
      * (* T14 *)
        destruct (eq0_spec m) as [->|Hm0]; [|exact (Hfb hok)].
        rewrite repBlk_0. cbn [encRTag]. exact (IH (MDA1414 ma c) hok ar rb g har hs).
      * (* T44 *)
        destruct (eq0_spec m) as [->|Hm0]; [|exact (Hfb hok)].
        eapply sp_trans; [apply rule_M6_tail|].
        rewrite repBlk_0. cbn [encRTag].
        eapply ptrans; [apply (rule_AL2_1a 4 0 0)|].
        assert (H3 : cfgAL 5 (encBlk 4 4 (encRT rest)) (encBlk 0 0 (encBlk 2 0 (repBlk 2 0 ma (encBlk 2 ar rb)))) -[ tm_mir ]->+
                     cfgAL 5 (encRT rest) (encBlk 0 0 (encBlk 2 8 (encBlk 0 2 (encSlot2 ma ar rb))))).
        { unfold encSlot2. destruct (eq0_spec ma) as [->|Hma].
          - rewrite repBlk_0. apply (rule_AL5_4a_20 4).
          - replace ma with ((ma - 1) + 1) at 1 by lia. rewrite repBlk_add1. apply (rule_AL5_4a_20 4 0). }
        eapply ptrans; [exact H3|].
        rewrite encRT_mkD4, encRT_mkD2, repBlk_0.
        exact (IH (MDS1 _) hok _ _ (waveSink_step_rad2 (waveSink_ruleA har ma ((ma + c) / 4) ((ma + c) mod 4) hs ltac:(nlia) ltac:(nlia)))).
      * (* T71 *)
        destruct (eq0_spec m) as [->|Hm0].
        -- destruct (N.leb_spec 4 ma) as [Hma|Hma]; [|discriminate].
           set (km := ma - 4). set (c0 := (km + c) / 8). set (r0 := (km + c) mod 8).
           eapply sp_trans; [apply rule_M6_tail|].
           rewrite repBlk_0. cbn [encRTag].
           eapply ptrans; [apply (rule_AL2_1a 4 0 0)|].
           assert (H3 : cfgAL 5 (encBlk 7 1 (encRT rest)) (encBlk 0 0 (encBlk 2 0 (repBlk 2 0 ma (encBlk 2 ar rb)))) -[ tm_mir ]->+
                        cfgAL 2 (encRT rest) (encBlk 0 0 (encBlk 2 11 (repBlk 0 2 5 (encSlot2 km ar rb))))).
           { rewrite <- repBlk_add1. replace (ma + 1) with (5 + km) by (unfold km; lia). rewrite repBlk_add.
             unfold encSlot2. destruct (eq0_spec km) as [->|Hkm].
             - rewrite repBlk_0. apply (rule_AL5_7a 1).
             - replace km with ((km - 1) + 1) at 1 by lia. rewrite repBlk_add1. apply (rule_AL5_7a 1 0). }
           eapply ptrans; [exact H3|].
           rewrite encRT_mkD8.
           pose proof (waveSink_rad8_from0 har km 5 c0 r0 hs ltac:(lia) ltac:(unfold r0; nlia) ltac:(unfold c0, r0; nlia)) as Hws.
           replace (km + 5) with (ma + 1) in Hws by (unfold km; lia).
           exact (IH (MDS0 c0) hok 11 _ _ ltac:(lia) Hws).
        -- destruct (eq1_spec m) as [->|Hm1].
           ++ destruct (N.leb_spec 2 ma) as [Hma|Hma]; [|discriminate].
              set (km := ma - 2). eapply sp_trans; [apply rule_M6_tail|].
              rewrite repBlk_1. cbn [encRTag].
              eapply ptrans; [apply (rule_AL2_1a 4 0 0)|].
              eapply ptrans; [apply (rule_AL5_1a 1)|].
              assert (H4 : cfgAL 2 (encBlk 7 1 (encRT rest)) (encBlk 0 0 (encBlk 2 3 (encBlk 2 0 (repBlk 2 0 ma (encBlk 2 ar rb))))) -[ tm_mir ]->+
                           cfgAL 2 (encRT rest) (encBlk 0 0 (encBlk 2 8 (encBlk 0 5 (repBlk 0 2 3 (encSlot2 km ar rb)))))).
              { rewrite <- repBlk_add1. replace (ma + 1) with (3 + km) by (unfold km; lia). rewrite repBlk_add, !repBlk_3.
                unfold encSlot2. destruct (eq0_spec km) as [->|Hkm].
                - rewrite repBlk_0. apply (rule_AL2_7a_23_0 1).
                - replace km with ((km - 1) + 1) at 1 by lia. rewrite repBlk_add1. apply (rule_AL2_7a_23_0 1 0). }
              eapply ptrans; [exact H4|].
              unfold appR24. rewrite encRT_mkD2, encRT_mkD4, repBlk_0.
              exact (IH (MDS0 _) hok 8 _ _ ltac:(lia) (waveSink_r24_g0 har km 3 hs ltac:(lia))).
           ++ destruct (eq2_spec m) as [->|Hm2]; [|exact (Hfb hok)].
              eapply sp_trans; [apply rule_M6_tail|].
              rewrite repBlk_2. cbn [encRTag].
              eapply ptrans; [apply (rule_AL2_1a 4 0 0)|].
              eapply ptrans; [apply (rule_AL5_1a 1)|].
              eapply ptrans; [apply (rule_M6_one 0 0)|].
              assert (H5 : cfgAL 2 (encBlk 7 1 (encRT rest)) (encBlk 0 0 (encBlk 2 0 (encBlk 2 3 (encBlk 2 0 (repBlk 2 0 ma (encBlk 2 ar rb)))))) -[ tm_mir ]->+
                           cfgAL 2 (encRT rest) (encBlk 0 0 (encBlk 2 8 (encBlk 0 2 (encBlk 0 5 (repBlk 0 2 1 (encSlot2 ma ar rb))))))).
              { rewrite repBlk_1. unfold encSlot2. destruct (eq0_spec ma) as [->|Hma].
                - rewrite repBlk_0. apply (rule_AL2_7a_23_1 1).
                - replace ma with ((ma - 1) + 1) at 1 by lia. rewrite repBlk_add1. apply (rule_AL2_7a_23_1 1 0). }
              eapply ptrans; [exact H5|].
              unfold appR24. rewrite encRT_mkD2, encRT_mkD4, repBlk_1.
              exact (IH (MDS0 _) hok 8 _ _ ltac:(lia) (waveSink_r24_g1 har ma 1 hs ltac:(lia))).
      * (* T74 *)
        destruct (eq0_spec m) as [->|Hm0].
        -- destruct (N.leb_spec 4 ma) as [Hma|Hma]; [|discriminate].
           set (km := ma - 4). set (c0 := (km + c) / 8). set (r0 := (km + c) mod 8).
           eapply sp_trans; [apply rule_M6_tail|].
           rewrite repBlk_0. cbn [encRTag].
           eapply ptrans; [apply (rule_AL2_1a 4 0 0)|].
           assert (H3 : cfgAL 5 (encBlk 7 4 (encRT rest)) (encBlk 0 0 (encBlk 2 0 (repBlk 2 0 ma (encBlk 2 ar rb)))) -[ tm_mir ]->+
                        cfgAL 5 (encRT rest) (encBlk 0 0 (encBlk 2 11 (repBlk 0 2 5 (encSlot2 km ar rb))))).
           { rewrite <- repBlk_add1. replace (ma + 1) with (5 + km) by (unfold km; lia). rewrite repBlk_add.
             unfold encSlot2. destruct (eq0_spec km) as [->|Hkm].
             - rewrite repBlk_0. apply (rule_AL5_7a 4).
             - replace km with ((km - 1) + 1) at 1 by lia. rewrite repBlk_add1. apply (rule_AL5_7a 4 0). }
           eapply ptrans; [exact H3|].
           rewrite encRT_mkD8, encRT_mkD2, repBlk_0.
           pose proof (waveSink_rad8_from0 har km 5 c0 r0 hs ltac:(lia) ltac:(unfold r0; nlia) ltac:(unfold c0, r0; nlia)) as Hws.
           replace (km + 5) with (ma + 1) in Hws by (unfold km; lia).
           exact (IH (MDS1 _) hok _ _ (waveSink_step_rad2 Hws)).
        -- destruct (eq1_spec m) as [->|Hm1].
           ++ destruct (N.leb_spec 2 ma) as [Hma|Hma]; [|discriminate].
              set (km := ma - 2). eapply sp_trans; [apply rule_M6_tail|].
              rewrite repBlk_1. cbn [encRTag].
              eapply ptrans; [apply (rule_AL2_1a 4 0 0)|].
              eapply ptrans; [apply (rule_AL5_1a 1)|].
              assert (H4 : cfgAL 2 (encBlk 7 4 (encRT rest)) (encBlk 0 0 (encBlk 2 3 (encBlk 2 0 (repBlk 2 0 ma (encBlk 2 ar rb))))) -[ tm_mir ]->+
                           cfgAL 5 (encRT rest) (encBlk 0 0 (encBlk 2 8 (encBlk 0 5 (repBlk 0 2 3 (encSlot2 km ar rb)))))).
              { rewrite <- repBlk_add1. replace (ma + 1) with (3 + km) by (unfold km; lia). rewrite repBlk_add, !repBlk_3.
                unfold encSlot2. destruct (eq0_spec km) as [->|Hkm].
                - rewrite repBlk_0. apply (rule_AL2_7a_23_0 4).
                - replace km with ((km - 1) + 1) at 1 by lia. rewrite repBlk_add1. apply (rule_AL2_7a_23_0 4 0). }
              eapply ptrans; [exact H4|].
              unfold appR24. rewrite encRT_mkD2, encRT_mkD4, encRT_mkD2, !repBlk_0.
              exact (IH (MDS1 _) hok _ _ (waveSink_step_rad2 (waveSink_r24_g0 har km 3 hs ltac:(lia)))).
           ++ destruct (eq2_spec m) as [->|Hm2]; [|exact (Hfb hok)].
              eapply sp_trans; [apply rule_M6_tail|].
              rewrite repBlk_2. cbn [encRTag].
              eapply ptrans; [apply (rule_AL2_1a 4 0 0)|].
              eapply ptrans; [apply (rule_AL5_1a 1)|].
              eapply ptrans; [apply (rule_M6_one 0 0)|].
              assert (H5 : cfgAL 2 (encBlk 7 4 (encRT rest)) (encBlk 0 0 (encBlk 2 0 (encBlk 2 3 (encBlk 2 0 (repBlk 2 0 ma (encBlk 2 ar rb)))))) -[ tm_mir ]->+
                           cfgAL 5 (encRT rest) (encBlk 0 0 (encBlk 2 8 (encBlk 0 2 (encBlk 0 5 (repBlk 0 2 1 (encSlot2 ma ar rb))))))).
              { rewrite repBlk_1. unfold encSlot2. destruct (eq0_spec ma) as [->|Hma].
                - rewrite repBlk_0. apply (rule_AL2_7a_23_1 4).
                - replace ma with ((ma - 1) + 1) at 1 by lia. rewrite repBlk_add1. apply (rule_AL2_7a_23_1 4 0). }
              eapply ptrans; [exact H5|].
              unfold appR24. rewrite encRT_mkD2, encRT_mkD4, encRT_mkD2, repBlk_1, repBlk_0.
              exact (IH (MDS1 _) hok _ _ (waveSink_step_rad2 (waveSink_r24_g1 har ma 1 hs ltac:(lia)))).
      * (* T47 *)
        destruct (eq0_spec m) as [->|Hm0]; [|exact (Hfb hok)].
        eapply sp_trans; [apply rule_M6_tail|].
        rewrite repBlk_0. cbn [encRTag].
        eapply ptrans; [apply (rule_AL2_1a 4 0 0)|].
        assert (H3 : cfgAL 5 (encBlk 4 7 (encRT rest)) (encBlk 0 0 (encBlk 2 0 (repBlk 2 0 ma (encBlk 2 ar rb)))) -[ tm_mir ]->+
                     cfgAL 8 (encRT rest) (encBlk 0 0 (encBlk 2 8 (encBlk 0 2 (encSlot2 ma ar rb))))).
        { unfold encSlot2. destruct (eq0_spec ma) as [->|Hma].
          - rewrite repBlk_0. apply (rule_AL5_4a_20 7).
          - replace ma with ((ma - 1) + 1) at 1 by lia. rewrite repBlk_add1. apply (rule_AL5_4a_20 7 0). }
        eapply ptrans; [exact H3|].
        rewrite !encRT_mkD4, repBlk_0.
        exact (IH (MDS2 _) hok _ _ (waveSink_step_rad4 (waveSink_ruleA har ma ((ma + c) / 4) ((ma + c) mod 4) hs ltac:(nlia) ltac:(nlia)))).
    + (* MDA1414 *)
      intros ar rb g har hs.
      assert (Hfb : canSkTag (canRipRT rest) tag m ((1 + (1 + (ma + 1) + c) / 2) / 2) rest = true ->
        cfgAL 2 (repBlk 1 1 ma (encBlk 1 4 (encBlk 1 4 (repBlk 1 1 m (encRTag tag (encRT rest)))))) (encBlk 0 0 (encBlk 2 ar rb)) -[ tm_mir ]->+
        g (encRT (wrap1414 ma c (appSkTag (applyRipRT rest) tag m ((1 + (1 + (ma + 1) + c) / 2) / 2) rest)))).
      { intro h. exact (wrap1414_sound ma c ar rb _ g har hs _
          (fun rb' g' hs' => appSkTag_sound 3 5 tag m _ rest _ _ IH rule_AL5_1a ltac:(lia) h rb' g' hs')). }
      destruct tag; cbn [canA1414Tag] in hok; cbn [appA1414Tag]; try (exact (Hfb hok)).
      * (* T41 *)
        destruct (eq0_spec m) as [->|Hm0]; [|exact (Hfb hok)].
        eapply sp_trans; [apply rule_M6_tail|].
        rewrite repBlk_0. cbn [encRTag].
        eapply ptrans; [apply (rule_AL2_1a 4 0 0)|].
        eapply ptrans; [apply (rule_AL5_1a 4)|].
        assert (H4 : cfgAL 5 (encBlk 4 1 (encRT rest)) (encBlk 0 0 (encBlk 2 3 (encBlk 2 0 (repBlk 2 0 ma (encBlk 2 ar rb))))) -[ tm_mir ]->+
                     cfgAL 2 (encRT rest) (encBlk 0 0 (encBlk 2 8 (encBlk 0 5 (repBlk 0 2 1 (encSlot2 ma ar rb)))))).
        { rewrite repBlk_1. unfold encSlot2. destruct (eq0_spec ma) as [->|Hma].
          - rewrite repBlk_0. apply (rule_AL5_4a_23 1).
          - replace ma with ((ma - 1) + 1) at 1 by lia. rewrite repBlk_add1. apply (rule_AL5_4a_23 1 0). }
        eapply ptrans; [exact H4|].
        unfold appR24. rewrite encRT_mkD2, encRT_mkD4, repBlk_0.
        exact (IH (MDS0 _) hok 8 _ _ ltac:(lia) (waveSink_r24_g0 har ma 1 hs ltac:(lia))).
      * (* T44 *)
        destruct (eq0_spec m) as [->|Hm0]; [|exact (Hfb hok)].
        eapply sp_trans; [apply rule_M6_tail|].
        rewrite repBlk_0. cbn [encRTag].
        eapply ptrans; [apply (rule_AL2_1a 4 0 0)|].
        eapply ptrans; [apply (rule_AL5_1a 4)|].
        assert (H4 : cfgAL 5 (encBlk 4 4 (encRT rest)) (encBlk 0 0 (encBlk 2 3 (encBlk 2 0 (repBlk 2 0 ma (encBlk 2 ar rb))))) -[ tm_mir ]->+
                     cfgAL 5 (encRT rest) (encBlk 0 0 (encBlk 2 8 (encBlk 0 5 (repBlk 0 2 1 (encSlot2 ma ar rb)))))).
        { rewrite repBlk_1. unfold encSlot2. destruct (eq0_spec ma) as [->|Hma].
          - rewrite repBlk_0. apply (rule_AL5_4a_23 4).
          - replace ma with ((ma - 1) + 1) at 1 by lia. rewrite repBlk_add1. apply (rule_AL5_4a_23 4 0). }
        eapply ptrans; [exact H4|].
        unfold appR24. rewrite encRT_mkD2, encRT_mkD4, encRT_mkD2, !repBlk_0.
        exact (IH (MDS1 _) hok _ _ (waveSink_step_rad2 (waveSink_r24_g0 har ma 1 hs ltac:(lia)))).
    + (* MDA17 *)
      intros ar rb g har hs.
      assert (Hfb : canSkTag (canRipRT rest) tag m ((1 + (ma + 1) + c) / 4) rest = true ->
        cfgAL 2 (repBlk 1 1 ma (encBlk 1 7 (repBlk 1 1 m (encRTag tag (encRT rest))))) (encBlk 0 0 (encBlk 2 ar rb)) -[ tm_mir ]->+
        g (encRT (wrap17 ma c (appSkTag (applyRipRT rest) tag m ((1 + (ma + 1) + c) / 4) rest)))).
      { intro h. exact (wrap17_sound ma c ar rb _ g har hs _
          (fun rb' g' hs' => appSkTag_sound 6 8 tag m _ rest _ _ IH rule_AL8_1a_gen ltac:(lia) h rb' g' hs')). }
      destruct tag; cbn [canA17Tag] in hok; cbn [appA17Tag]; try (exact (Hfb hok)).
      * (* T41 *)
        destruct (eq0_spec m) as [->|Hm0]; [|exact (Hfb hok)].
        destruct (N.leb_spec 2 ma) as [Hma|Hma]; [|discriminate].
        set (km := ma - 2). set (c0 := (km + c) / 8). set (r0 := (km + c) mod 8).
        eapply sp_trans; [apply rule_M6_tail|].
        rewrite repBlk_0. cbn [encRTag].
        eapply ptrans; [apply (rule_AL2_1a 7 0 0)|].
        assert (H3 : cfgAL 8 (encBlk 4 1 (encRT rest)) (encBlk 0 0 (encBlk 2 0 (repBlk 2 0 ma (encBlk 2 ar rb)))) -[ tm_mir ]->+
                     cfgAL 2 (encRT rest) (encBlk 0 0 (encBlk 2 11 (repBlk 0 2 3 (encSlot2 km ar rb))))).
        { rewrite <- repBlk_add1. replace (ma + 1) with (3 + km) by (unfold km; lia). rewrite repBlk_add.
          unfold encSlot2. destruct (eq0_spec km) as [->|Hkm].
          - rewrite repBlk_0. apply (rule_AL8_4a 1).
          - replace km with ((km - 1) + 1) at 1 by lia. rewrite repBlk_add1. apply (rule_AL8_4a 1 0). }
        eapply ptrans; [exact H3|].
        rewrite encRT_mkD8.
        pose proof (waveSink_rad8_from0 har km 3 c0 r0 hs ltac:(lia) ltac:(unfold r0; nlia) ltac:(unfold c0, r0; nlia)) as Hws.
        replace (km + 3) with (ma + 1) in Hws by (unfold km; lia).
        exact (IH (MDS0 c0) hok 11 _ _ ltac:(lia) Hws).
      * (* T44 *)
        destruct (eq0_spec m) as [->|Hm0]; [|exact (Hfb hok)].
        destruct (N.leb_spec 2 ma) as [Hma|Hma]; [|discriminate].
        set (km := ma - 2). set (c0 := (km + c) / 8). set (r0 := (km + c) mod 8).
        eapply sp_trans; [apply rule_M6_tail|].
        rewrite repBlk_0. cbn [encRTag].
        eapply ptrans; [apply (rule_AL2_1a 7 0 0)|].
        assert (H3 : cfgAL 8 (encBlk 4 4 (encRT rest)) (encBlk 0 0 (encBlk 2 0 (repBlk 2 0 ma (encBlk 2 ar rb)))) -[ tm_mir ]->+
                     cfgAL 5 (encRT rest) (encBlk 0 0 (encBlk 2 11 (repBlk 0 2 3 (encSlot2 km ar rb))))).
        { rewrite <- repBlk_add1. replace (ma + 1) with (3 + km) by (unfold km; lia). rewrite repBlk_add.
          unfold encSlot2. destruct (eq0_spec km) as [->|Hkm].
          - rewrite repBlk_0. apply (rule_AL8_4a 4).
          - replace km with ((km - 1) + 1) at 1 by lia. rewrite repBlk_add1. apply (rule_AL8_4a 4 0). }
        eapply ptrans; [exact H3|].
        rewrite encRT_mkD8, encRT_mkD2, repBlk_0.
        pose proof (waveSink_rad8_from0 har km 3 c0 r0 hs ltac:(lia) ltac:(unfold r0; nlia) ltac:(unfold c0, r0; nlia)) as Hws.
        replace (km + 3) with (ma + 1) in Hws by (unfold km; lia).
        exact (IH (MDS1 _) hok _ _ (waveSink_step_rad2 Hws)).
  - (* RRaw m s *)
    assert (HdoS1 : forall c rb g,
      (if eq0 m then (stepRip s (RMS1 c)).(ro_ok) else (stepRip s (RMS0 (m - 1) c)).(ro_ok)) = true ->
      WaveSink c 3 rb g ->
      cfgAL 5 (repBlk 1 1 m (encSide s)) (encBlk 0 0 rb) -[ tm_mir ]->+
      g (encRT (if eq0 m then stackToRTape 0 (stepRip s (RMS1 c)).(ro_tl)
                else stackToRTape 0 (stepRip s (RMS0 (m - 1) c)).(ro_tl)))).
    { intros c rb g H hs. destruct (eq0_spec m) as [->|Hm].
      - rewrite repBlk_0, encRT_stackToRTape, repBlk_0. exact (stepRip_sound s (RMS1 c) H rb g hs).
      - replace m with ((m - 1) + 1) at 1 by lia. rewrite repBlk_add1, encRT_stackToRTape, repBlk_0.
        eapply ptrans; [apply (rule_AL5_1a 1)|].
        exact (stepRip_sound s (RMS0 (m - 1) c) H 3 rb g ltac:(lia) hs). }
    destruct md as [c|c|c|c|ma c|ma c|ma c|ma c|ma c]; cbn [RModeRel encRT].
    + intros ar rb g har hs. rewrite encRT_stackToRTape, repBlk_0.
      exact (stepRip_sound s (RMS0 m c) hok ar rb g har hs).
    + intros rb g hs. exact (HdoS1 c rb g hok hs).
    + intros rb g hs. destruct (eq0_spec m) as [->|Hm]; [discriminate|].
      replace m with ((m - 1) + 1) at 1 by lia. rewrite repBlk_add1, encRT_stackToRTape, repBlk_0.
      eapply ptrans; [apply (rule_AL8_1a_gen 1)|].
      exact (stepRip_sound s (RMS0 (m - 1) c) hok 6 rb g ltac:(lia) hs).
    + intros rb g hs. destruct (eq0_spec m) as [->|Hm]; [discriminate|].
      replace m with ((m - 1) + 1) at 1 by lia. rewrite repBlk_add1, encRT_stackToRTape, repBlk_0.
      eapply ptrans; [apply (rule_AL11_1a_gen 1)|].
      exact (stepRip_sound s (RMS0 (m - 1) c) hok 9 rb g ltac:(lia) hs).
    + intros ar rb g har hs.
      exact (wrap41_sound ma c ar rb _ g har hs _
        (fun ar' rb' g' har' hs' => ltac:(rewrite encRT_stackToRTape, repBlk_0; exact (stepRip_sound s (RMS0 m _) hok ar' rb' g' har' hs')))).
    + intros ar rb g har hs.
      exact (wrap44_sound ma c ar rb _ g har hs _ (fun rb' g' hs' => HdoS1 _ rb' g' hok hs')).
    + intros ar rb g har hs.
      exact (wrap14_sound ma c ar rb _ g har hs _ (fun rb' g' hs' => HdoS1 _ rb' g' hok hs')).
    + intros ar rb g har hs.
      exact (wrap1414_sound ma c ar rb _ g har hs _ (fun rb' g' hs' => HdoS1 _ rb' g' hok hs')).
    + intros ar rb g har hs. destruct (eq0_spec m) as [->|Hm]; [discriminate|].
      apply (wrap17_sound ma c ar rb _ g har hs _); intros rb' g' hs'.
      replace m with ((m - 1) + 1) at 1 by lia; rewrite repBlk_add1, encRT_stackToRTape, repBlk_0.
      eapply ptrans; [apply (rule_AL8_1a_gen 1)|].
      exact (stepRip_sound s (RMS0 (m - 1) _) hok 6 rb' g' ltac:(lia) hs').
Qed.

(* ========================================================================== *)
(* Section 4: StackOK / RTapeOK / BaseStateOK Preservation & absorbRT/liftBase*)
(* ========================================================================== *)

Definition StepOutOK (o : StepOut) : Prop := BaseStateOK (outToBS o).

Lemma coalBr_ok z a k s : StackOK s -> StackOK (coalBr z a k s).
Proof. destruct s; cbn [coalBr StackOK]; try tauto. destruct (_ && _); cbn; tauto. Qed.

Lemma coal14_ok s : StackOK s -> StackOK (coal14 s).
Proof. destruct s; cbn [coal14 StackOK]; try tauto. destruct (_ && _); cbn; tauto. Qed.

Lemma coal00_ok s : StackOK s -> StackOK (coal00 s).
Proof. destruct s; cbn [coal00 StackOK]; try tauto. destruct (_ && _); cbn; tauto. Qed.

Lemma decTok_ok z a k s : StackOK s -> StackOK (decTok z a k s).
Proof. unfold decTok; destruct (eq0 k); cbn [StackOK]; tauto. Qed.

Lemma pushWL_ok km s : StackOK s -> StackOK (pushWL km s).
Proof. destruct s; cbn [pushWL StackOK]; tauto. Qed.

Lemma pushWR_ok km s : StackOK s -> StackOK (pushWR km s).
Proof. destruct s; cbn [pushWR StackOK]; tauto. Qed.

Lemma foldWL_ok s : StackOK s -> StackOK (foldWL s).
Proof.
  destruct s as [|z0 a0 k0 s1| | |]; cbn [foldWL StackOK]; intro H; try exact H.
  destruct s1 as [|z1 a1 k1 s2| | |]; try exact H.
  destruct s2 as [|z2 a2 k2 s3| | |]; try exact H.
  destruct s3 as [|z3 a3 k3 ts| | |]; try exact H.
  destruct (_ && _); [|exact H].
  destruct (eq0 k3); destruct (eq0 (k0 - 1)); cbn [StackOK]; apply pushWL_ok; cbn [StackOK]; exact H.
Qed.

Lemma foldWR_ok s : StackOK s -> StackOK (foldWR s).
Proof.
  destruct s as [|z0 a0 k0 s1| | |]; cbn [foldWR StackOK]; intro H; try exact H.
  destruct s1 as [|z1 a1 k1 s2| | |]; try exact H.
  destruct s2 as [|z2 a2 k2 s3| | |]; try exact H.
  destruct s3 as [|z3 a3 k3 ts| | |]; try exact H.
  destruct (_ && _); [|exact H].
  destruct (eq0 k3); destruct (eq0 k0); cbn [StackOK]; apply pushWR_ok; cbn [StackOK]; exact H.
Qed.

Lemma pushBrL_ok z a k s : StackOK s -> StackOK (pushBrL z a k s).
Proof. intro H. unfold pushBrL. destruct (_ && _); [apply foldWL_ok | ]; apply coalBr_ok, H. Qed.

Lemma pushBrR_ok z a k s : StackOK s -> StackOK (pushBrR z a k s).
Proof. intro H. unfold pushBrR. destruct (_ && _); [apply foldWR_ok | ]; apply coalBr_ok, H. Qed.

Lemma pushBrLOpt_ok z a k s : StackOK s -> StackOK (pushBrLOpt z a k s).
Proof. intro H. unfold pushBrLOpt. destruct (eq0 k); [exact H | apply pushBrL_ok, H]. Qed.

Lemma pushBrROpt_ok z a k s : StackOK s -> StackOK (pushBrROpt z a k s).
Proof. intro H. unfold pushBrROpt. destruct (eq0 k); [exact H | apply pushBrR_ok, H]. Qed.

Lemma pushWLOpt_ok k s : StackOK s -> StackOK (pushWLOpt k s).
Proof. intro H. unfold pushWLOpt. destruct (eq0 k); [exact H | apply pushWL_ok, H]. Qed.

Lemma pushWROpt_ok k s : StackOK s -> StackOK (pushWROpt k s).
Proof. intro H. unfold pushWROpt. destruct (eq0 k); [exact H | apply pushWR_ok, H]. Qed.

Lemma push11L_ok n s : StackOK s -> StackOK (push11L n s).
Proof. intro H. unfold push11L. destruct (eq0 n); [exact H | apply pushBrL_ok, H]. Qed.

Lemma push11Count_ok n s : StackOK s -> StackOK (push11Count n s).
Proof. intro H. unfold push11Count. destruct (eq0 n); [exact H | apply coalBr_ok, H]. Qed.

Lemma pushDig2_ok st s : StackOK s -> StackOK (pushDig2 st s).
Proof. intro H. unfold pushDig2. destruct (eq0 st); apply coalBr_ok, H. Qed.

Lemma pushDig4_ok st s : StackOK s -> StackOK (pushDig4 st s).
Proof.
  intro H. unfold pushDig4.
  repeat match goal with |- context [if ?c then _ else _] => destruct c end;
    repeat apply coalBr_ok; exact H.
Qed.

Lemma pushDig8_ok st s : StackOK s -> StackOK (pushDig8 st s).
Proof.
  intro H. unfold pushDig8.
  repeat match goal with |- context [if ?c then _ else _] => destruct c end;
    repeat apply coalBr_ok; exact H.
Qed.

Lemma unfoldWLRest_ok km s : StackOK s -> StackOK (unfoldWLRest km s).
Proof. intro H. unfold unfoldWLRest. destruct (eq0 km); cbn [StackOK]; [apply coal14_ok, H | exact H]. Qed.

Lemma popBr1_ok s : StackOK s ->
  match popBr1 s with
  | PopEmpty => True
  | PopOk _ _ tl => StackOK tl
  end.
Proof.
  destruct s as [|z a k ts|k ts|k ts|fc]; cbn [popBr1 StackOK]; intro H; try exact I.
  - destruct (eq0 k); exact H.
  - destruct (eq0 k); cbn [StackOK]; [apply coal14_ok, H | exact H].
  - destruct (eq0 k); cbn [StackOK]; [apply coal00_ok, H | exact H].
  - destruct fc as [|m c prev|m c prev]; cbn [FChainOK] in H.
    + exact I.
    + destruct H as [Hp _]. destruct (eq0 m); [exact Hp | destruct (eq1 m); exact Hp].
    + destruct H as [Hp _]. destruct (eq0 (m - 2)); [exact Hp | destruct (eq1 (m - 2)); exact Hp].
Qed.

Lemma pushRAfterEL1_ok s : StackOK s -> StackOK (pushRAfterEL1 s).
Proof.
  intro H. unfold pushRAfterEL1. pose proof (popBr1_ok s H) as Hp.
  destruct (popBr1 s) as [|zr ar Rt].
  - apply pushBrR_ok; exact I.
  - destruct (eq0 zr); repeat apply pushBrR_ok; exact Hp.
Qed.

Lemma popRun11L_ok s : forall acc, StackOK s -> StackOK (popRun11L s acc).(r11_tl).
Proof.
  induction s as [|z a k ts IH|k ts _|k ts _|fc]; intros acc H; cbn [popRun11L StackOK] in *; try exact H.
  - destruct (eq1 z && eq1 a); [apply IH, H | exact H].
  - destruct (eq0 k); cbn [r11_tl StackOK]; [apply coal14_ok, H | exact H].
Qed.

Lemma addCarry1Dig2_ok z1 a1 m s : StackOK s -> StackOK (addCarry1Dig2 z1 a1 m s).(c1_tl).
Proof.
  destruct s as [|z2 a2 k2 tl2| | |]; cbn [addCarry1Dig2 StackOK]; intro H; try exact I.
  repeat match goal with |- context [if ?c then _ else _] => destruct c end;
    cbn [c1_tl]; first [exact I | apply pushDig4_ok, decTok_ok, H | apply pushDig8_ok, decTok_ok, H].
Qed.

Lemma addCarry1Go_ok s : forall atDig m, StackOK s -> StackOK (addCarry1Go s atDig m).(c1_tl).
Proof.
  induction s as [|z a k ts IH|km ts _|km ts _|fc]; intros atDig m H; cbn [addCarry1Go StackOK] in *; try exact I.
  - repeat match goal with |- context [if ?c then _ else _] => destruct c end;
      try (cbn [c1_tl]; first
        [ exact I
        | apply IH, H
        | apply pushDig2_ok, decTok_ok, H
        | apply pushDig4_ok, decTok_ok, H
        | apply pushDig8_ok, decTok_ok, H
        | apply addCarry1Dig2_ok, H ]).
    + pose proof (IH false 0 H) as Hrec. destruct (addCarry1Go ts false 0) as [[] mOut rtl]; cbn [c1_tl] in *; [apply coalBr_ok, push11Count_ok, Hrec | exact I].
    + pose proof (IH false 0 H) as Hrec. destruct (addCarry1Go ts false 0) as [[] mOut rtl]; cbn [c1_tl] in *; [apply coalBr_ok, push11Count_ok, Hrec | exact I].
    + pose proof (IH false 0 H) as Hrec. destruct (addCarry1Go ts false 0) as [[] mOut rtl]; cbn [c1_tl] in *; [apply coalBr_ok, push11Count_ok, Hrec | exact I].
  - destruct atDig; cbn [c1_tl]; [exact I | apply pushDig2_ok, unfoldWLRest_ok, H].
Qed.

Lemma addCarry1_ok s : StackOK s -> StackOK (addCarry1 s).(cr_tl).
Proof.
  intro H. unfold addCarry1. pose proof (addCarry1Go_ok s true 0 H) as H1.
  destruct (addCarry1Go s true 0) as [[] m rtl]; cbn [c1_tl cr_tl] in *; assumption.
Qed.

Local Ltac dest_acb bt IH Hp :=
  match goal with
  | |- context [addCarryBits bt ?sk ?c' ?K' ?p] =>
      specialize (IH sk c' K' p Hp);
      destruct (addCarryBits bt sk c' K' p) as [[|cu] rtl]; cbn [cr_tl] in *
  end.

Lemma addCarryBits_ok bs : forall skip c K ts,
  StackOK ts -> StackOK (addCarryBits bs skip c K ts).(cr_tl).
Proof.
  induction bs as [|b0 bt IH]; intros skip c K ts H; cbn [addCarryBits]; cbv zeta.
  - destruct (eq0 c); [exact H | apply addCarry1_ok, H].
  - destruct (eq0 skip); [| destruct (eq1 skip); [apply IH, H | destruct (eq2 skip); [apply IH, H | destruct (eq3 skip); [apply IH, H | exact H]]]].
    destruct (eq0 K); [exact H | destruct (eq1 K); [apply addCarry1_ok, H|]].
    destruct ts as [|z a k tl| | |]; try exact H.
    cbn [StackOK] in H.
    destruct ((eq4 z && eq1 a) || (eq1 z && eq4 a)).
    + assert (Ht : StackOK (decTok z a k tl)) by (apply decTok_ok, H).
      pose proof (popRun11L_ok (decTok z a k tl) 0 Ht) as Hp.
      destruct (popRun11L (decTok z a k tl) 0) as [m ptl]; cbn [r11_tl] in Hp.
      dest_acb bt IH Hp.
      * destruct (eq0 _); [apply pushDig2_ok, Ht | exact H].
      * apply pushDig2_ok, push11Count_ok, IH.
    + destruct ((eq7 z && eq1 a) || (eq4 z && eq4 a) || (eq1 z && eq7 a)).
      * assert (Ht : StackOK (decTok z a k tl)) by (apply decTok_ok, H).
        destruct (eq0 _); [apply pushDig4_ok, Ht|].
        pose proof (popRun11L_ok (decTok z a k tl) 0 Ht) as Hp.
        destruct (popRun11L (decTok z a k tl) 0) as [m ptl]; cbn [r11_tl] in Hp.
        dest_acb bt IH Hp.
        -- destruct (eq3 _); [exact H | apply pushDig4_ok, Ht].
        -- apply pushDig4_ok, push11Count_ok, IH.
      * destruct (((z =? 10) && eq1 a) || (eq7 z && eq4 a) || (eq4 z && eq7 a) || (eq1 z && (a =? 10))).
        -- assert (Ht : StackOK (decTok z a k tl)) by (apply decTok_ok, H).
           destruct (eq0 _); [apply pushDig8_ok, Ht|].
           pose proof (popRun11L_ok (decTok z a k tl) 0 Ht) as Hp.
           destruct (popRun11L (decTok z a k tl) 0) as [m ptl]; cbn [r11_tl] in Hp.
           dest_acb bt IH Hp.
           ++ destruct (eq7 _); [exact H | apply pushDig8_ok, Ht].
           ++ apply pushDig8_ok, push11Count_ok, IH.
        -- destruct (eq0 k && ((eq1 z && eq2 a) || (eq4 z && eq2 a) || (eq1 z && eq5 a))); [|exact H].
           destruct tl as [|z2 a2 k2 tl2| | |]; try exact H.
           cbn [StackOK] in H.
           destruct (eq1 z && eq2 a && eq2 z2 && eq1 a2).
           ++ assert (Ht : StackOK (decTok 2 1 k2 tl2)) by (apply decTok_ok, H).
              destruct (eq0 _); [apply pushDig4_ok, Ht|].
              pose proof (popRun11L_ok (decTok 2 1 k2 tl2) 0 Ht) as Hp.
              destruct (popRun11L (decTok 2 1 k2 tl2) 0) as [m ptl]; cbn [r11_tl] in Hp.
              dest_acb bt IH Hp; [apply pushDig4_ok, Ht | apply pushDig4_ok, push11Count_ok, IH].
           ++ destruct ((eq1 z && eq2 a && ((eq5 z2 && eq1 a2) || (eq2 z2 && eq4 a2))) ||
                        (eq4 z && eq2 a && eq2 z2 && eq1 a2) || (eq1 z && eq5 a && eq2 z2 && eq1 a2)); [|exact H].
              assert (Ht : StackOK (decTok z2 a2 k2 tl2)) by (apply decTok_ok, H).
              destruct (eq0 _); [apply pushDig8_ok, Ht|].
              pose proof (popRun11L_ok (decTok z2 a2 k2 tl2) 0 Ht) as Hp.
              destruct (popRun11L (decTok z2 a2 k2 tl2) 0) as [m ptl]; cbn [r11_tl] in Hp.
              dest_acb bt IH Hp; [apply pushDig8_ok, Ht | apply pushDig8_ok, push11Count_ok, IH].
Qed.

Lemma normWLLocal_ok s : StackOK s -> StackOK (normWLLocal s).
Proof.
  induction s as [|z a k t IH| | |]; cbn [normWLLocal StackOK]; intro H; try exact H.
  destruct (eq1 z && eq1 a); [apply pushBrL_ok | apply coalBr_ok]; apply IH, H.
Qed.

Lemma wallTail_ok : StackOK wallTail.
Proof. exact I. Qed.

Lemma wallBaseSt1_ok km : StackOK (wallBaseSt1 km).
Proof. unfold wallBaseSt1. cbn [StackOK]. apply pushWLOpt_ok, wallTail_ok. Qed.

Lemma addCarryWall_ok c s : StackOK s -> StackOK (addCarryWall c s).(ro_tl).
Proof.
  intro H. unfold addCarryWall. destruct (eq0 c); [apply normWLLocal_ok, H|].
  pose proof (popRun11L_ok s 0 H) as Hp.
  destruct (popRun11L s 0) as [mL ptl]; cbn [r11_tl] in Hp.
  destruct (_ =? _); cbn [ro_tl]; [apply normWLLocal_ok, push11L_ok, addCarryBits_ok, Hp | exact I].
Qed.

Lemma pushR2RevList_ok rs : forall s, StackOK s -> StackOK (pushR2RevList rs s).
Proof. induction rs as [|r rs' IH]; intros s H; [exact H | apply IH, pushDig2_ok, H]. Qed.

Lemma pushWLOutRev_ok rs : forall s, StackOK s -> StackOK (pushWLOutRev rs s).
Proof.
  induction rs as [|[r0 r1] rs' IH]; intros s H; [exact H|].
  apply IH, push11L_ok, pushDig2_ok, push11L_ok, pushDig2_ok, H.
Qed.

Local Ltac dest_rip IH H :=
  match goal with
  | |- context [stepRip ?r ?m] =>
      let Hr := fresh "Hr" in
      pose proof (IH m H) as Hr;
      destruct (stepRip r m) as [[] rtl]; cbn [ro_ok ro_tl] in *
  end.

Local Ltac dest_acw :=
  match goal with
  | |- context [addCarryWall ?c ?L] =>
      let Haw := fresh "Haw" in
      pose proof (addCarryWall_ok c L (wallBaseSt1_ok _)) as Haw;
      destruct (addCarryWall c L) as [[] awtl]; cbn [ro_ok ro_tl] in *
  end.

Lemma stepRip_ok s : forall md, StackOK s -> StackOK (stepRip s md).(ro_tl).
Proof.
  induction s as [|z a k rest IH|km wt IH|km wt _|fc]; intros md H;
    cbn [stepRip StackOK] in *; cbv zeta; try exact I.
  - destruct md as [m cIn|cIn|cIn|m cIn|m cIn].
    + destruct (eq1 z && eq1 a); [apply IH, H|].
      destruct (eq4 z && eq1 a).
      * destruct (eq0 k).
        -- dest_rip IH H; [apply push11L_ok, pushDig2_ok, Hr | exact I].
        -- destruct (run41Rip k _) as [cOut rs]. dest_rip IH H; [apply push11L_ok, pushDig2_ok, pushR2RevList_ok, Hr | exact I].
      * destruct (eq4 z && eq4 a && eq0 k).
        -- dest_rip IH H; [apply push11L_ok, pushDig2_ok, pushDig2_ok, Hr | exact I].
        -- destruct (eq1 z && eq4 a).
           ++ destruct (eq0 k); [apply IH, H|].
              destruct (run14Rip k _) as [cOut rs]. dest_rip IH H; [apply push11L_ok, pushDig2_ok, pushR2RevList_ok, Hr | exact I].
           ++ destruct (eq7 z && eq1 a && eq0 k && (2 <=? m)).
              ** dest_rip IH H; [apply push11L_ok, pushDig4_ok, Hr | exact I].
              ** destruct (eq7 z && eq4 a && eq0 k && (2 <=? m)).
                 --- dest_rip IH H; [apply push11L_ok, pushDig4_ok, pushDig2_ok, Hr | exact I].
                 --- destruct (eq1 z && eq2 a && eq0 k); [apply IH, H|].
                     destruct (eq1 z && eq7 a && eq0 k); [|exact I].
                     dest_rip IH H; [apply push11L_ok, pushDig4_ok, Hr | exact I].
    + destruct (eq1 z && eq1 a).
      * dest_rip IH H; [exact Hr | exact I].
      * destruct (eq1 z && eq4 a); [|exact I].
        destruct (run14Rip (k + 1) cIn) as [cOut rs]. dest_rip IH H; [apply pushR2RevList_ok, Hr | exact I].
    + destruct (eq1 z && eq1 a); [apply IH, H|].
      destruct (eq1 z && eq4 a); [|exact I].
      destruct (eq0 k).
      * dest_rip IH H; [apply pushDig2_ok, Hr | exact I].
      * destruct (run14Rip k _) as [cOut rs]. dest_rip IH H; [apply pushDig2_ok, pushR2RevList_ok, Hr | exact I].
    + destruct (eq4 z && eq1 a).
      * destruct (eq0 k).
        -- dest_rip IH H; [apply push11L_ok, pushDig4_ok, Hr | exact I].
        -- destruct (run41Rip k _) as [cOut rs]. dest_rip IH H; [apply push11L_ok, pushDig4_ok, pushR2RevList_ok, Hr | exact I].
      * destruct (eq4 z && eq4 a && eq0 k).
        -- dest_rip IH H; [apply push11L_ok, pushDig4_ok, pushDig2_ok, Hr | exact I].
        -- destruct (eq1 z && eq1 a).
           ++ dest_rip IH H; [apply push11L_ok, pushDig2_ok, Hr | exact I].
           ++ destruct (eq1 z && eq4 a); [|exact I].
              destruct (run14Rip (k + 1) _) as [cOut rs]. dest_rip IH H; [apply push11L_ok, pushDig2_ok, pushR2RevList_ok, Hr | exact I].
    + destruct (eq2 z && eq1 a && eq0 k); [|exact I].
      pose proof (popRun11L_ok rest 0 H) as Hp. destruct (popRun11L rest 0) as [n ptl]; cbn [r11_tl] in Hp.
      destruct ((1 <=? n) || startsWith00 ptl); [|exact I].
      destruct (_ =? _); cbn [ro_tl]; [apply push11L_ok, addCarryBits_ok, Hp | exact I].
  - destruct md as [m cIn|cIn|cIn|m cIn|m cIn]; try exact I.
    + destruct (isWallTail wt).
      * destruct (eq0 km); [exact I|].
        dest_acw; [apply push11L_ok, pushDig2_ok, push11L_ok, pushDig2_ok, Haw | exact I].
      * destruct (runWLRip km _) as [cOut rs]. dest_rip IH H; [apply push11L_ok, pushDig2_ok, push11L_ok, pushDig2_ok, pushWLOutRev_ok, Hr | exact I].
    + destruct (isWallTail wt).
      * dest_acw; [exact Haw | exact I].
      * destruct (runWLRip (km + 1) cIn) as [cOut rs]. dest_rip IH H; [apply pushWLOutRev_ok, Hr | exact I].
    + destruct (isWallTail wt).
      * destruct (eq0 km); [exact I|].
        dest_acw; [apply push11L_ok, pushDig2_ok, push11L_ok, pushDig2_ok, Haw | exact I].
      * destruct (runWLRip km _) as [cOut rs]. dest_rip IH H; [apply push11L_ok, pushDig2_ok, push11L_ok, pushDig2_ok, pushWLOutRev_ok, Hr | exact I].
    + destruct (isWallTail wt).
      * dest_acw; [apply push11L_ok, pushDig2_ok, Haw | exact I].
      * destruct (runWLRip (km + 1) _) as [cOut rs]. dest_rip IH H; [apply push11L_ok, pushDig2_ok, pushWLOutRev_ok, Hr | exact I].
Qed.

Lemma tagToStack_ok t s : StackOK s -> StackOK (tagToStack t s).
Proof. intro H. destruct t; cbn [tagToStack]; repeat apply coalBr_ok; exact H. Qed.

Lemma rtapeToStack_ok rt : RTapeOK rt -> StackOK (rtapeToStack rt).
Proof.
  induction rt as [km|t m tl IH|m s]; cbn [rtapeToStack RTapeOK]; intro H.
  - exact wallTail_ok.
  - apply push11L_ok, tagToStack_ok, IH, H.
  - apply push11L_ok, H.
Qed.

Lemma pushRepTag0_ok t k : forall acc, RTapeOK acc -> RTapeOK (pushRepTag0 t k acc).
Proof.
  induction k using N.peano_ind; intros acc H; unfold pushRepTag0 in *.
  - cbn [N.iter]. exact H.
  - rewrite N.iter_succ. apply IHk, H.
Qed.

Lemma pushRepTag_ok t m k acc : RTapeOK acc -> RTapeOK (pushRepTag t m k acc).
Proof. intro H. unfold pushRepTag. destruct (eq0 k); [exact H | apply pushRepTag0_ok, H]. Qed.

Lemma pushWLFlat0_ok k : forall acc, RTapeOK acc -> RTapeOK (pushWLFlat0 k acc).
Proof.
  induction k using N.peano_ind; intros acc H; unfold pushWLFlat0 in *.
  - cbn [N.iter]. exact H.
  - rewrite N.iter_succ. apply IHk, H.
Qed.

Lemma pushWLFlat_ok mAcc k acc : RTapeOK acc -> RTapeOK (pushWLFlat mAcc k acc).
Proof. intro H. unfold pushWLFlat. destruct (eq0 k); [exact H | apply pushWLFlat0_ok, H]. Qed.

Lemma stackToRTape_ok_n n : forall s mAcc,
  (stackDepth s <= n)%nat -> StackOK s -> RTapeOK (stackToRTape mAcc s).
Proof.
  induction n as [|n IH]; intros s mAcc Hdep H.
  - destruct s; cbn [stackDepth] in Hdep; try lia; exact H.
  - destruct s as [|z a k rest|km wt|km wt|fc]; try exact H.
    + cbn [stackDepth] in Hdep. cbn [StackOK] in H. cbn [stackToRTape].
      repeat match goal with |- context [if ?c then _ else _] => destruct c end;
        try first
          [ apply IH; [lia | exact H]
          | apply pushRepTag_ok, IH; [lia | exact H]
          | exact H ].
      destruct rest as [|z2 a2 k2 rest2| | |]; try exact H.
      cbn [stackDepth] in Hdep. cbn [StackOK] in H.
      destruct (eq2 z2 && eq1 a2 && eq0 k2); [apply IH; [lia | exact H] | exact H].
    + cbn [stackDepth] in Hdep. cbn [StackOK] in H. cbn [stackToRTape].
      destruct (isWallTail wt).
      * destruct (eq0 mAcc); [exact I | destruct (eq0 km); exact I].
      * destruct (km <=? 16); [apply pushWLFlat_ok, IH; [lia | exact H] | exact H].
Qed.

Lemma stackToRTape_ok mAcc s : StackOK s -> RTapeOK (stackToRTape mAcc s).
Proof. intro H. apply (stackToRTape_ok_n (stackDepth s)); [lia | exact H]. Qed.

Lemma wallTailRT_ok km : RTapeOK (wallTailRT km).
Proof. unfold wallTailRT. destruct (eq0 km); exact I. Qed.

Lemma mkD2_ok r m tl : RTapeOK tl -> RTapeOK (mkD2 r m tl).
Proof.
  intro H. unfold mkD2.
  destruct (eq0 r); [|exact H].
  destruct (eq2 m); [|exact H].
  destruct tl as [|tg m1 tl1|]; try exact H.
  destruct tg; try exact H.
  destruct (eq1 m1); [|exact H].
  destruct tl1 as [km|tg2 m2 tl2|n s]; [exact I | exact H | destruct (eq0 n && isWallTail s); [exact I | exact H]].
Qed.

Lemma mkD4_ok r m tl : RTapeOK tl -> RTapeOK (mkD4 r m tl).
Proof. intro H. unfold mkD4. repeat match goal with |- context [if ?c then _ else _] => destruct c end; exact H. Qed.

Lemma mkD8_ok r m tl : RTapeOK tl -> RTapeOK (mkD8 r m tl).
Proof.
  intro H. unfold mkD8.
  repeat match goal with |- context [if ?c then _ else _] => destruct c end;
    try exact H.
  apply pushDig8_ok, rtapeToStack_ok, H.
Qed.

Lemma splitHead11_ok rt : RTapeOK rt -> StackOK (snd (splitHead11 rt)).
Proof.
  destruct rt as [km|tg k t2|n s]; cbn [splitHead11 snd RTapeOK]; intro H.
  - exact wallTail_ok.
  - apply tagToStack_ok, rtapeToStack_ok, H.
  - exact H.
Qed.

Lemma appWallSt1_ok c km : RTapeOK (appWallSt1 c km).
Proof.
  unfold appWallSt1.
  repeat match goal with |- context [if ?c then _ else _] => destruct c end;
    try first [exact I | apply wallTailRT_ok | apply stackToRTape_ok, addCarryWall_ok, wallBaseSt1_ok].
Qed.

Lemma appWallS0_ok c km : RTapeOK (appWallS0 c km).
Proof. unfold appWallS0. destruct (eq0 km); [exact I | apply mkD2_ok, mkD2_ok, appWallSt1_ok]. Qed.

Lemma appWallS23_ok c km : RTapeOK (appWallS23 c km).
Proof. unfold appWallS23. destruct (eq0 km); [exact I | apply mkD2_ok, mkD2_ok, appWallSt1_ok]. Qed.

Lemma wrap41_ok ma c sub : RTapeOK sub -> RTapeOK (wrap41 ma c sub).
Proof. apply mkD2_ok. Qed.

Lemma wrap44_ok ma c sub : RTapeOK sub -> RTapeOK (wrap44 ma c sub).
Proof. intro H; apply mkD2_ok, mkD2_ok, H. Qed.

Lemma wrap14_ok ma c sub : RTapeOK sub -> RTapeOK (wrap14 ma c sub).
Proof. apply mkD2_ok. Qed.

Lemma wrap1414_ok ma c sub : RTapeOK sub -> RTapeOK (wrap1414 ma c sub).
Proof. intro H; apply mkD2_ok, mkD2_ok, H. Qed.

Lemma wrap17_ok ma c sub : RTapeOK sub -> RTapeOK (wrap17 ma c sub).
Proof. apply mkD4_ok. Qed.

Lemma appR24_ok km d g c go isS1 :
  (forall md, RTapeOK (go md)) -> RTapeOK (appR24 km d g c go isS1).
Proof.
  intro H. unfold appR24. destruct isS1.
  - apply mkD2_ok, mkD4_ok, mkD2_ok, H.
  - apply mkD2_ok, mkD4_ok, H.
Qed.

Lemma appS0Tag_ok go tag m c rest :
  RTapeOK rest -> (forall md, RTapeOK (go md)) -> RTapeOK (appS0Tag go tag m c rest).
Proof.
  intros Hr Hgo. destruct tag; cbn [appS0Tag].
  - apply Hgo.
  - apply Hgo.
  - apply Hgo.
  - apply mkD4_ok, Hgo.
  - apply Hgo.
  - apply mkD4_ok, mkD2_ok, Hgo.
  - apply mkD2_ok, mkD4_ok, Hgo.
  - apply mkD8_ok, Hgo.
  - apply mkD8_ok, Hgo.
  - pose proof (splitHead11_ok rest Hr) as Hs.
    destruct (splitHead11 rest) as [n ptl]; cbn [snd] in Hs.
    apply stackToRTape_ok, addCarryBits_ok, Hs.
Qed.

Lemma appSkTag_ok go tag m c rest :
  RTapeOK rest -> (forall md, RTapeOK (go md)) -> RTapeOK (appSkTag go tag m c rest).
Proof.
  intros Hr Hgo. unfold appSkTag. destruct (negb (eq0 m)); [apply appS0Tag_ok; assumption|].
  destruct tag; try exact I; [apply mkD2_ok | apply mkD4_ok | apply mkD8_ok]; apply Hgo.
Qed.

Lemma applyRipRT_ok rt : forall md, RTapeOK rt -> RTapeOK (applyRipRT rt md).
Proof.
  induction rt as [km|tag m rest IH|m s]; intros md H; cbn [applyRipRT RTapeOK] in *; cbv zeta.
  - destruct md; first
      [ apply appWallS0_ok
      | apply appWallSt1_ok
      | apply appWallS23_ok
      | apply wrap41_ok, appWallS0_ok
      | apply wrap44_ok, appWallSt1_ok
      | apply wrap14_ok, appWallSt1_ok
      | apply wrap1414_ok, appWallSt1_ok
      | apply wrap17_ok, appWallS23_ok ].
  - assert (Hgo : forall md', RTapeOK (applyRipRT rest md')) by (intro md'; apply IH, H).
    destruct md.
    + apply appS0Tag_ok; assumption.
    + apply appSkTag_ok; assumption.
    + apply appSkTag_ok; assumption.
    + apply appSkTag_ok; assumption.
    + destruct tag; cbn [appA41Tag]; repeat match goal with |- context [if ?c then _ else _] => destruct c end;
        first [exact I | apply appR24_ok, Hgo | apply wrap41_ok, appS0Tag_ok; assumption].
    + destruct tag; cbn [appA44Tag]; repeat match goal with |- context [if ?c then _ else _] => destruct c end;
        first [exact I | apply appR24_ok, Hgo | apply wrap44_ok, appSkTag_ok; assumption].
    + destruct tag; cbn [appA14Tag]; repeat match goal with |- context [if ?c then _ else _] => destruct c end;
        first
          [ exact I
          | apply Hgo
          | apply mkD4_ok, Hgo
          | apply mkD4_ok, mkD2_ok, Hgo
          | apply mkD4_ok, mkD4_ok, Hgo
          | apply mkD8_ok, Hgo
          | apply mkD8_ok, mkD2_ok, Hgo
          | apply appR24_ok, Hgo
          | apply wrap14_ok, appSkTag_ok; assumption ].
    + destruct tag; cbn [appA1414Tag]; repeat match goal with |- context [if ?c then _ else _] => destruct c end;
        first [exact I | apply appR24_ok, Hgo | apply wrap1414_ok, appSkTag_ok; assumption].
    + destruct tag; cbn [appA17Tag]; repeat match goal with |- context [if ?c then _ else _] => destruct c end;
        first
          [ exact I
          | apply mkD8_ok, Hgo
          | apply mkD8_ok, mkD2_ok, Hgo
          | apply wrap17_ok, appSkTag_ok; assumption ].
  - destruct md; repeat match goal with |- context [if ?c then _ else _] => destruct c end;
      try first
        [ exact I
        | apply stackToRTape_ok, stepRip_ok, H
        | apply wrap41_ok, stackToRTape_ok, stepRip_ok, H
        | apply wrap44_ok, stackToRTape_ok, stepRip_ok, H
        | apply wrap14_ok, stackToRTape_ok, stepRip_ok, H
        | apply wrap1414_ok, stackToRTape_ok, stepRip_ok, H
        | apply wrap17_ok, stackToRTape_ok, stepRip_ok, H ].
Qed.

Lemma absorbRT_ok_enc rt : forall fc,
  FChainOK fc -> RTapeOK rt ->
  FChainOK (fst (absorbRT fc rt)) /\
  RTapeOK (snd (absorbRT fc rt)) /\
  encFCL (fst (absorbRT fc rt)) (encRT (snd (absorbRT fc rt))) = encFCL fc (encRT rt).
Proof.
  induction rt as [km|tg m tl IH|m s]; intros fc Hok Hrt; cbn [absorbRT RTapeOK] in *.
  - cbn [fst snd]. auto.
  - destruct tg; try (cbn [fst snd]; auto).
    + destruct (eq0_spec ((fcCOut fc + m) mod 2)) as [Hmod|Hmod]; [|cbn [fst snd]; auto].
      destruct (IH (fcPush2 fc m) (fcPush2_ok fc m Hok Hmod) Hrt) as [H1 [H2 H3]].
      split; [exact H1|]. split; [exact H2|]. rewrite H3. reflexivity.
    + destruct (N.leb_spec 2 m) as [Hm2|Hm2]; cbn [andb]; [|cbn [fst snd]; auto].
      destruct (eq0_spec ((fcCOut fc + (m - 2)) mod 4)) as [Hmod|Hmod]; [|cbn [fst snd]; auto].
      destruct (IH (fcPush4 fc m) (fcPush4_ok fc m Hok Hm2 Hmod) Hrt) as [H1 [H2 H3]].
      split; [exact H1|]. split; [exact H2|]. rewrite H3. reflexivity.
  - pose proof (absorbSlots_ok_enc fc (push11L m s) Hok (push11L_ok m s Hrt)) as Habs.
    destruct (absorbSlots fc (push11L m s)) as [fc' s'] eqn:Heq; cbn [fst snd] in Habs |- *.
    destruct Habs as [H1 [H2 H3]].
    split; [exact H1|]. split; [apply stackToRTape_ok, H2|].
    rewrite encRT_stackToRTape, repBlk_0, H3, encSide_push11L. reflexivity.
Qed.

Lemma stepMicroEL_ok l1 rm1 Ls Rs :
  StackOK Ls -> StackOK Rs -> StepOutOK (stepMicroEL l1 rm1 Ls Rs).
Proof.
  intros HL HR. unfold StepOutOK, stepMicroEL; cbv zeta.
  pose proof (popBr1_ok Ls HL) as HpL.
  pose proof (popBr1_ok Rs HR) as HpR.
  pose proof (pushRAfterEL1_ok Rs HR) as HR1.
  destruct (eq0 l1).
  - destruct (popBr1 Ls) as [|z a Ltl]; [split; [exact I | apply pushBrR_ok, HR]|].
    repeat match goal with |- context [if ?c then _ else _] => destruct c end;
      cbn [outToBS BaseStateOK]; split;
      first [exact HpL | apply pushBrL_ok, HpL | exact HR | apply pushBrR_ok, HR].
  - destruct (eq1 l1).
    + destruct (eq0 rm1).
      * destruct (popBr1 Ls) as [|z a Ltl]; [split; [exact I | exact HR1]|].
        destruct (eq0 z); split; first [exact HpL | apply pushBrL_ok, HpL | exact HR1].
      * destruct (eq1 rm1); [split; assumption|].
        destruct (popBr1 Ls) as [|z a Ltl]; split; first [exact I | apply pushBrL_ok, HpL | exact HR1].
    + destruct (eq0 rm1).
      * destruct (popBr1 Rs) as [|zr ar Rt]; [split; [exact HL | exact I]|].
        destruct (eq0 zr); split; first [exact HL | exact HpR | apply pushBrR_ok, HpR].
      * destruct (eq1 rm1); split; first [exact HL | apply pushBrL_ok, HL | exact HR1].
Qed.

Lemma stepMicroAL_ok l1 Ls Rs :
  StackOK Ls -> StackOK Rs -> StepOutOK (stepMicroAL l1 Ls Rs).
Proof.
  intros HL HR. unfold StepOutOK, stepMicroAL; cbv zeta.
  pose proof (popBr1_ok Ls HL) as HpL.
  pose proof (popBr1_ok Rs HR) as HpR.
  destruct (eq0 l1).
  - assert (HL' : StackOK (snd match popBr1 Ls with PopEmpty => (0, SNil) | PopOk zl al Ltl => if eq0 zl then (al + 1, Ltl) else (0, pushBrL (zl - 1) al 0 Ltl) end)).
    { destruct (popBr1 Ls) as [|zl al Ltl]; [exact I | destruct (eq0 zl); [exact HpL | apply pushBrL_ok, HpL]]. }
    destruct (match popBr1 Ls with PopEmpty => (0, SNil) | PopOk zl al Ltl => if eq0 zl then (al + 1, Ltl) else (0, pushBrL (zl - 1) al 0 Ltl) end) as [p1 Ls'].
    cbn [snd] in HL'.
    destruct (popBr1 Rs) as [|zr ar Rt]; [split; [exact HL' | exact I]|].
    destruct (negb (eq0 zr)); [split; [exact HL' | apply pushBrR_ok, HpR]|].
    destruct (negb (eq0 ar)); [split; [exact HL' | exact HpR]|].
    pose proof (popBr1_ok Rt HpR) as HpR2.
    destruct (popBr1 Rt) as [|zr2 ar2 Rt2]; [split; [exact HL' | exact I]|].
    destruct (eq0 zr2); split; first [exact HL' | exact HpR2 | apply pushBrR_ok, HpR2].
  - destruct (eq1 l1).
    + destruct (popBr1 Ls) as [|zl al Ltl]; destruct (popBr1 Rs) as [|zr ar Rt];
        split; first [exact I | exact HpL | apply pushBrR_ok, HpR].
    + destruct (eq2 l1).
      * assert (HR2 : StackOK match popBr1 Rs with PopEmpty => pushBrR 0 0 0 SNil | PopOk zr ar Rt => pushBrR 0 0 0 (pushBrR (zr + 2) ar 0 Rt) end).
        { destruct (popBr1 Rs) as [|zr ar Rt]; repeat apply pushBrR_ok; first [exact I | exact HpR]. }
        destruct (popBr1 Ls) as [|zl al Ltl]; [split; [exact I | exact HR2]|].
        destruct (eq0 zl).
        -- destruct (popBr1 Rs) as [|zr ar Rt]; split; first [exact HpL | exact I | apply pushBrR_ok, HpR].
        -- destruct (eq1 zl); split; first [exact HpL | apply pushBrL_ok, HpL | exact HR2].
      * destruct (popBr1 Rs) as [|zr ar Rt]; split; first [exact HL | exact I | apply pushBrR_ok, HpR].
Qed.

Lemma sweepE_ok Rs : forall st Ls mv,
  StackOK Ls -> StackOK Rs ->
  StackOK (sweepE Rs st Ls mv).(swe_L) /\ StackOK (sweepE Rs st Ls mv).(swe_R).
Proof.
  induction Rs as [|zr ar k Rt IH| | |]; intros st Ls mv HL HR; cbn [sweepE StackOK] in *;
    try (split; assumption).
  repeat match goal with |- context [if ?c then _ else _] => destruct c end;
    try first
      [ split; assumption
      | apply IH; [repeat (apply pushBrL_ok || apply pushBrLOpt_ok); exact HL | exact HR]
      | split; [apply pushBrL_ok, HL | exact HR]
      | split; [apply pushBrL_ok, HL | apply decTok_ok, HR] ].
Qed.

Lemma tryExitSweepE_ok st Ls Rs out :
  StackOK Ls -> StackOK Rs -> tryExitSweepE st Ls Rs = Some out -> StepOutOK out.
Proof.
  intros HL HR H. unfold tryExitSweepE in H.
  destruct (st <=? 2).
  - destruct Rs as [|z0 a0 k0 Rtl| | |]; try discriminate. cbn [StackOK] in HR.
    destruct (eq0 z0 && eq0 a0 && eq0 k0 && rHeadZGe1 Rtl); [|discriminate].
    pose proof (popBr1_ok Rtl HR) as Hp.
    destruct (popBr1 Rtl) as [|zr1 ar1 Rr]; [discriminate|].
    destruct (negb (eq0 zr1)); [|discriminate].
    inversion H; subst; unfold StepOutOK; cbn [outToBS BaseStateOK].
    split; repeat (apply pushBrL_ok || apply pushBrR_ok); assumption.
  - destruct (eq4 st && rHeadZGe1 Rs); [|discriminate].
    pose proof (popBr1_ok Rs HR) as Hp.
    destruct (popBr1 Rs) as [|zr1 ar1 Rr]; [discriminate|].
    destruct (negb (eq0 zr1)); [|discriminate].
    inversion H; subst; unfold StepOutOK; cbn [outToBS BaseStateOK].
    split; repeat (apply pushBrL_ok || apply pushBrR_ok); assumption.
Qed.

Lemma stepELCore_ok l1 rm1 Ls Rs :
  StackOK Ls -> StackOK Rs -> StepOutOK (stepELCore l1 rm1 Ls Rs).
Proof.
  intros HL HR. unfold stepELCore; cbv zeta.
  destruct (eq3 l1 && (eq4 rm1 || eq7 rm1 || (rm1 =? 10) || eq5 rm1)).
  - pose proof (sweepE_ok Rs (if eq4 rm1 then 0 else if eq7 rm1 then 1 else if (rm1 =? 10) then 2 else 3) Ls false HL HR) as [HL' HR'].
    destruct (tryExitSweepE _ _ _) as [out|] eqn:Hex.
    + exact (tryExitSweepE_ok _ _ _ _ HL' HR' Hex).
    + destruct (swe_moved _); [split; [exact HL' | exact HR'] | apply stepMicroEL_ok; [exact HL' | exact HR']].
  - destruct (eq3 l1 && eq2 rm1 && rHeadZGe1 Rs); [|apply stepMicroEL_ok; assumption].
    pose proof (popBr1_ok Rs HR) as Hp.
    destruct (popBr1 Rs) as [|zr1 ar1 Rr]; [apply stepMicroEL_ok; assumption|].
    destruct (negb (eq0 zr1)); [|apply stepMicroEL_ok; assumption].
    split; repeat (apply pushBrL_ok || apply pushBrR_ok); assumption.
Qed.

Lemma sweepAL4_ok Ls : forall Rs,
  StackOK Ls -> StackOK Rs ->
  StackOK (sweepAL4 Ls Rs).(sw_L) /\ StackOK (sweepAL4 Ls Rs).(sw_R).
Proof.
  induction Ls as [|zl al kl Lr IH| | |]; intros Rs HL HR; cbn [sweepAL4 StackOK] in *;
    try (split; assumption).
  destruct Rs; try (split; assumption);
    repeat match goal with |- context [if ?c then _ else _] => destruct c end;
    try first [split; assumption | apply IH; [exact HL | apply pushBrR_ok, HR]].
Qed.

Lemma tryAbsAL4_ok Ls Rs out :
  StackOK Ls -> StackOK Rs -> tryAbsAL4 Ls Rs = Some out -> StepOutOK out.
Proof.
  intros HL HR H. unfold tryAbsAL4 in H.
  destruct Rs as [|zr ar kr Rtl| | |]; try discriminate; cbn [StackOK] in HR.
  destruct (eq0 zr && (2 <=? ar)); [|discriminate].
  destruct Ls as [|zl al kl Lr| | |]; try discriminate; cbn [StackOK] in HL.
  repeat match goal with H : context [if ?c then _ else _] |- _ => destruct c end;
    try discriminate;
    try (inversion H; subst; unfold StepOutOK; cbn [outToBS BaseStateOK];
         split; [repeat apply pushBrL_ok; apply decTok_ok, HL | apply decTok_ok, HR]).
  destruct Lr as [|z2 a2 k2 Lr2| | |]; try discriminate; cbn [StackOK] in HL.
  destruct (eq2 z2 && eq1 a2); [|discriminate].
  inversion H; subst; unfold StepOutOK; cbn [outToBS BaseStateOK].
  split; [apply pushBrL_ok, decTok_ok, HL | apply decTok_ok, HR].
Qed.

Lemma stepAL4Core_ok Ls Rs :
  StackOK Ls -> StackOK Rs -> StepOutOK (stepAL4Core Ls Rs).
Proof.
  intros HL HR. unfold stepAL4Core; cbv zeta.
  pose proof (sweepAL4_ok Ls Rs HL HR) as [HL' HR'].
  destruct (tryAbsAL4 _ _) as [out|] eqn:Habs.
  - exact (tryAbsAL4_ok _ _ _ HL' HR' Habs).
  - apply stepMicroAL_ok; [exact HL' | exact HR'].
Qed.

Lemma sweepAL258_ok Ls : forall st Rs,
  StackOK Ls -> StackOK Rs ->
  StackOK (sweepAL258 Ls st Rs).(sw2_L) /\ StackOK (sweepAL258 Ls st Rs).(sw2_R).
Proof.
  induction Ls as [|zl al kl Ltl IH|km Ltl IH|km Ltl _|fc]; intros st Rs HL HR;
    cbn [sweepAL258 StackOK] in *; cbv zeta; try (split; assumption).
  - destruct (eq0 st).
    + destruct (eq1 zl && eq1 al).
      * pose proof (popBr1_ok Rs HR) as Hp. destruct (popBr1 Rs) as [|zr ar Rr]; [split; assumption|].
        apply IH; [exact HL | apply coalBr_ok, pushBrROpt_ok, coalBr_ok, Hp].
      * destruct (eq4 zl && eq1 al && isR00_Z2 Rs).
        -- destruct Rs as [|zr0 ar0 kr0 Rtl| | |]; try (split; assumption); cbn [StackOK] in HR.
           pose proof (popBr1_ok Rtl HR) as Hp. destruct (popBr1 Rtl) as [|zr1 ar Rr]; [split; assumption|].
           destruct (eq2 zr1); [apply IH; [exact HL | repeat (apply coalBr_ok || apply pushBrROpt_ok); exact Hp] | split; assumption].
        -- destruct (eq4 zl && (eq4 al || eq7 al) && eq0 kl && isR00_Z2 Rs).
           ++ destruct Rs as [|zr0 ar0 kr0 Rtl| | |]; try (split; assumption); cbn [StackOK] in HR.
              pose proof (popBr1_ok Rtl HR) as Hp. destruct (popBr1 Rtl) as [|zr1 ar Rr]; [split; assumption|].
              destruct (eq2 zr1); [apply IH; [exact HL | repeat apply coalBr_ok; exact Hp] | split; assumption].
           ++ destruct (eq7 zl && (eq1 al || eq4 al || eq7 al) && eq0 kl).
              ** destruct Rs as [|z0 a0 k0 [|z1 a1 k1 Rtl1| | |]| | |]; try (split; assumption); cbn [StackOK] in HR.
                 destruct (eq0 z0 && eq0 a0 && eq0 k0 && eq2 z1 && eq0 a1 && (1 <=? k1)); [|split; assumption].
                 assert (HR2 : StackOK (if k1 <=? 1 then Rtl1 else SBr 2 0 (k1 - 2) Rtl1)) by (destruct (k1 <=? 1); exact HR).
                 pose proof (popBr1_ok _ HR2) as Hp. destruct (popBr1 _) as [|zr3 ar3 Rr]; [split; assumption|].
                 destruct (eq2 zr3); [apply IH; [exact HL | repeat apply coalBr_ok; exact Hp] | split; assumption].
              ** destruct (eq1 zl && eq4 al && isR00_20 Rs).
                 --- destruct Rs as [|zr0 ar0 kr0 [|zr1 ar1 kr2 Rr| | |]| | |]; try (split; assumption); cbn [StackOK] in HR.
                     destruct (eq0 kl).
                     +++ destruct (hasBrHead Ltl); apply IH; [exact HL | repeat apply coalBr_ok; exact HR | exact HL | repeat apply coalBr_ok; exact HR].
                     +++ split; [exact HL | apply coalBr_ok; exact HR].
                 --- destruct (eq1 zl && eq4 al).
                     +++ pose proof (popBr1_ok Rs HR) as Hp. destruct (popBr1 Rs) as [|zr ar Rr].
                         *** split; [apply decTok_ok, HL | apply coalBr_ok; exact I].
                         *** destruct (eq0 kl); apply IH; [exact HL | repeat (apply coalBr_ok || apply pushBrR_ok); exact Hp | exact HL | repeat (apply coalBr_ok || apply pushBrR_ok); exact Hp].
                     +++ destruct (eq1 zl && eq7 al && eq0 kl); [|split; assumption].
                         pose proof (popBr1_ok Rs HR) as Hp. destruct (popBr1 Rs) as [|zr ar Rr].
                         *** split; [exact HL | apply coalBr_ok; exact I].
                         *** apply IH; [exact HL | repeat apply coalBr_ok; exact Hp].
    + destruct (eq1 st).
      * destruct (eq1 zl && eq1 al && negb (isWallL1Tail (SBr zl al kl Ltl))).
        -- destruct Rs as [|zr ar kr Rr| | |]; try (split; assumption); cbn [StackOK] in HR.
           destruct (eq0 zr && eq0 ar && eq0 kr); [|split; assumption].
           apply IH; [exact HL | destruct (eq0 kl); repeat (apply coalBr_ok || apply pushBrR_ok || apply pushBrROpt_ok); exact HR].
        -- destruct (eq1 zl && eq4 al).
           ++ destruct Rs as [|zr ar kr Rr| | |]; try (split; assumption); cbn [StackOK] in HR.
              destruct (eq0 zr && eq0 ar && eq0 kr); [apply IH; [exact HL | apply coalBr_ok, pushBrR_ok, HR] | split; assumption].
           ++ destruct (eq1 zl && eq7 al && eq0 kl).
              ** destruct Rs as [|zr ar kr Rr| | |]; try (split; assumption); cbn [StackOK] in HR.
                 destruct (eq0 zr && eq0 ar && eq0 kr); [apply IH; [exact HL | apply coalBr_ok, pushBrR_ok, HR] | split; assumption].
              ** destruct (eq4 zl && (eq1 al || eq4 al || eq7 al) && eq0 kl); [|split; assumption].
                 destruct Rs as [|z0 a0 k0 Rtl0| | |]; try (split; assumption); cbn [StackOK] in HR.
                 destruct (eq0 z0 && eq0 a0 && eq0 k0); [|split; assumption].
                 pose proof (popBr1_ok Rtl0 HR) as Hp1. destruct (popBr1 Rtl0) as [|z1 a1 Rtl1]; [split; assumption|].
                 destruct (eq2 z1 && eq0 a1).
                 --- pose proof (popBr1_ok Rtl1 Hp1) as Hp2. destruct (popBr1 Rtl1) as [|z2 a2 Rr]; [split; assumption|].
                     destruct (eq2 z2); [apply IH; [exact HL | repeat apply coalBr_ok; exact Hp2] | split; assumption].
                 --- destruct (eq2 z1 && eq3 a1); [|split; assumption].
                     pose proof (popBr1_ok Rtl1 Hp1) as Hp2. destruct (popBr1 Rtl1) as [|z2 a2 Rtl2]; [split; assumption|].
                     destruct (eq2 z2 && eq0 a2); [|split; assumption].
                     pose proof (popBr1_ok Rtl2 Hp2) as Hp3. destruct (popBr1 Rtl2) as [|z3 a3 Rr]; [split; assumption|].
                     destruct (eq2 z3); [apply IH; [exact HL | repeat (apply coalBr_ok || apply pushBrR_ok); exact Hp3] | split; assumption].
      * destruct (eq2 st); [|split; assumption].
        destruct (eq1 zl && eq1 al).
        -- destruct Rs as [|zr0 ar0 kr0 [|zr1 ar1 kr1 Rt| | |]| | |]; try (split; assumption); cbn [StackOK] in HR.
           destruct (eq0 zr0 && eq0 ar0 && eq0 kr0 && eq2 zr1 && eq0 ar1); [|split; assumption].
           apply IH; [exact HL | destruct (eq0 kl); repeat (apply coalBr_ok || apply pushBrROpt_ok); apply decTok_ok, HR].
        -- destruct (eq1 zl && (eq4 al || eq7 al) && eq0 kl); [|split; assumption].
           destruct Rs as [|zr0 ar0 kr0 [|zr1 ar1 kr1 Rt| | |]| | |]; try (split; assumption); cbn [StackOK] in HR.
           destruct (eq0 zr0 && eq0 ar0 && eq0 kr0 && eq2 zr1 && eq0 ar1); [|split; assumption].
           apply IH; [exact HL | repeat apply coalBr_ok; apply decTok_ok, HR].
  - destruct (eq0 st).
    + pose proof (popBr1_ok Rs HR) as Hp. destruct (popBr1 Rs) as [|zr ar Rr]; [split; assumption|].
      destruct (eq0 km); apply IH; [exact HL | repeat apply coalBr_ok; exact Hp | exact HL | repeat (apply coalBr_ok || apply pushBrR_ok || apply pushWROpt_ok); exact Hp].
    + destruct (eq1 st); [|split; assumption].
      destruct Rs as [|zr ar kr Rrest| | |]; try (split; assumption); cbn [StackOK] in HR.
      destruct (eq0 zr && eq0 ar); [|split; assumption].
      apply IH; [exact HL | repeat (apply coalBr_ok || apply pushBrR_ok || apply pushWROpt_ok); apply decTok_ok, HR].
Qed.

Lemma stepMacroAL5_ok Ls Rs : StackOK Ls -> StackOK Rs -> StepOutOK (stepMacroAL5 Ls Rs).
Proof.
  intros HL HR. unfold stepMacroAL5.
  pose proof (sweepAL258_ok Ls 1 Rs HL HR) as [HL' HR'].
  destruct (sweepAL258 Ls 1 Rs); cbn [sw2_L sw2_R] in *.
  apply stepMicroAL_ok; assumption.
Qed.

Lemma stepAL2Core_ok Ls Rs : StackOK Ls -> StackOK Rs -> StepOutOK (stepAL2Core Ls Rs).
Proof.
  intros HL HR. unfold stepAL2Core.
  pose proof (sweepAL258_ok Ls 0 Rs HL HR) as [HL' HR'].
  destruct (sweepAL258 Ls 0 Rs); cbn [sw2_L sw2_R] in *.
  apply stepMicroAL_ok; assumption.
Qed.

Lemma sweepAL4Local_ok Ls : forall Rloc,
  StackOK Ls -> StackOK Rloc ->
  StackOK (sweepAL4Local Ls Rloc).(sw_L) /\ StackOK (sweepAL4Local Ls Rloc).(sw_R).
Proof.
  induction Ls as [|zl al kl Lr IH|km Ltl _| |]; intros Rloc HL HR; cbn [sweepAL4Local StackOK] in *;
    try (split; assumption).
  - repeat match goal with |- context [if ?c then _ else _] => destruct c end;
      try first [split; assumption | apply IH; [exact HL | apply coalBr_ok, HR]].
  - split; [apply unfoldWLRest_ok, HL | apply coalBr_ok, HR].
Qed.

Lemma finishLocalEL3_ok Rloc2 st0 L3 :
  StackOK Rloc2 -> StackOK L3 ->
  match finishLocalEL3 Rloc2 st0 L3 with
  | LELNone => True
  | LELOk _ _ Lout => StackOK Lout
  end.
Proof.
  intros HR HL. unfold finishLocalEL3; cbv zeta.
  pose proof (sweepE_ok Rloc2 st0 L3 true HL HR) as [HL' _].
  destruct (swe_R _); try (destruct (_ && _); [exact HL' | exact I]); exact HL'.
Qed.

Lemma localAL4ToEL3_ok Ltail z1 a1 :
  StackOK Ltail ->
  match localAL4ToEL3 Ltail z1 a1 with
  | LELNone => True
  | LELOk _ _ Lout => StackOK Lout
  end.
Proof.
  intro HL. unfold localAL4ToEL3; cbv zeta.
  pose proof (sweepAL4Local_ok Ltail (coalBr 0 2 0 (SBr z1 a1 0 SNil)) HL (coalBr_ok 0 2 0 (SBr z1 a1 0 SNil) I)) as [HL' HR'].
  destruct (sw_L _) as [|zl al kl Lr| | |]; try exact I.
  destruct (sw_R _) as [|zr ar kr Rtl_loc| | |]; try exact I.
  cbn [StackOK] in HL', HR'.
  destruct (eq0 zr && (eq2 ar || eq5 ar || eq8 ar)); [|exact I].
  destruct (eq4 zl && eq1 al); [apply finishLocalEL3_ok; [apply decTok_ok, HR' | apply pushBrL_ok, decTok_ok, HL']|].
  destruct (eq4 zl && eq4 al); [apply finishLocalEL3_ok; [apply decTok_ok, HR' | apply pushBrL_ok, decTok_ok, HL']|].
  destruct (eq7 zl && eq1 al); [apply finishLocalEL3_ok; [apply decTok_ok, HR' | repeat apply pushBrL_ok; apply decTok_ok, HL']|].
  destruct (eq1 zl && eq2 al && eq0 kl); [|exact I].
  destruct Lr as [|z2 a2 k2 Lr2| | |]; try exact I; cbn [StackOK] in HL'.
  destruct (eq2 z2 && eq1 a2); [apply finishLocalEL3_ok; [apply decTok_ok, HR' | apply pushBrL_ok, decTok_ok, HL'] | exact I].
Qed.

Lemma drain20Node_ok k20 Rnext Ls mv :
  StackOK Ls -> StackOK Rnext ->
  match drain20Node k20 Rnext Ls mv with
  | OSCont _ L' _ => StackOK L'
  | OSStop _ L' R' _ => StackOK L' /\ StackOK R'
  end.
Proof.
  intros HL HR. unfold drain20Node; cbv zeta.
  pose proof (popRun11L_ok Ls 0 HL) as Hp.
  destruct (popRun11L Ls 0) as [m ptl]; cbn [r11_tl] in Hp.
  pose proof (addCarryBits_ok (bitsOfN k20) 0 1 (k20 + 1) ptl Hp) as Hac.
  destruct (addCarryBits _ _ _ _ ptl) as [[|used] actl]; cbn [cr_tl] in Hac.
  - split; assumption.
  - destruct (eq0 _); [apply push11Count_ok, Hac | split; [apply push11Count_ok, Hac | apply coalBr_ok, HR]].
Qed.

Lemma odomStepEL3_ok st zr ar kr Rnext Ls mv :
  StackOK Ls -> StackOK Rnext ->
  match odomStepEL3 st zr ar kr Rnext Ls mv with
  | OSCont _ L' _ => StackOK L'
  | OSStop _ L' R' _ => StackOK L' /\ StackOK R'
  end.
Proof.
  intros HL HR. unfold odomStepEL3.
  repeat match goal with |- context [if ?c then _ else _] => destruct c end;
    try first
      [ split; assumption
      | repeat (apply pushBrL_ok || apply pushBrLOpt_ok); exact HL
      | apply drain20Node_ok; [apply pushBrL_ok, HL | exact HR] ].
Qed.

Lemma odomStepEL3_00_ok st zr ar kr Rnext Ls mv :
  StackOK Ls -> StackOK Rnext ->
  match odomStepEL3_00 st zr ar kr Rnext Ls mv with
  | OSCont _ L' _ => StackOK L'
  | OSStop _ L' R' _ => StackOK L' /\ StackOK R'
  end.
Proof.
  intros HL HR. unfold odomStepEL3_00.
  destruct (eq0 kr).
  - destruct (2 <=? zr); [apply pushBrL_ok, HL | split; assumption].
  - destruct (eq2 zr && eq0 ar); [apply drain20Node_ok; [apply pushBrL_ok, HL | exact HR] | split; assumption].
Qed.

Lemma odomStep1_ok mode zr ar kr Rnext Ls mv :
  StackOK Ls -> StackOK Rnext ->
  match odomStep1 mode zr ar kr Rnext Ls mv with
  | OSCont _ L' _ => StackOK L'
  | OSStop _ L' R' _ => StackOK L' /\ StackOK R'
  end.
Proof.
  intros HL HR. destruct mode as [|z1 a1|st|st]; cbn [odomStep1].
  - destruct (_ && _); [exact HL | split; assumption].
  - destruct (_ && _); [apply drain20Node_ok; assumption|].
    pose proof (localAL4ToEL3_ok Ls z1 a1 HL) as Hloc.
    destruct (localAL4ToEL3 Ls z1 a1) as [|[] stLoc LLoc].
    + split; assumption.
    + apply odomStepEL3_00_ok; assumption.
    + apply odomStepEL3_ok; assumption.
  - apply odomStepEL3_ok; assumption.
  - apply odomStepEL3_00_ok; assumption.
Qed.

Lemma odomStepWR0_ok mode Rnext Ls mv :
  StackOK Ls -> StackOK Rnext ->
  match odomStepWR0 mode Rnext Ls mv with
  | OSCont _ L' _ => StackOK L'
  | OSStop _ L' R' _ => StackOK L' /\ StackOK R'
  end.
Proof.
  intros HL HR. unfold odomStepWR0; cbv zeta.
  assert (HR3 : StackOK (pushBrR 0 0 0 Rnext)) by (apply pushBrR_ok, HR).
  assert (HR2 : StackOK (pushBrR 2 5 0 (pushBrR 0 0 0 Rnext))) by (apply pushBrR_ok, HR3).
  assert (HR1 : StackOK (pushBrR 2 0 1 (pushBrR 2 5 0 (pushBrR 0 0 0 Rnext)))) by (apply pushBrR_ok, HR2).
  pose proof (odomStep1_ok mode 2 3 0 _ Ls mv HL HR1) as H1.
  destruct (odomStep1 mode 2 3 0 _ Ls mv) as [m1 L1 mv1|m Ls' Rs' mv']; [|exact H1].
  pose proof (odomStep1_ok m1 2 0 1 _ L1 mv1 H1 HR2) as H2.
  destruct (odomStep1 m1 2 0 1 _ L1 mv1) as [m2 L2 mv2|m Ls' Rs' mv']; [|exact H2].
  pose proof (odomStep1_ok m2 2 5 0 _ L2 mv2 H2 HR3) as H3.
  destruct (odomStep1 m2 2 5 0 _ L2 mv2) as [m3 L3 mv3|m Ls' Rs' mv']; [|exact H3].
  apply odomStep1_ok; assumption.
Qed.

Lemma sweepOdom1_ok Rs : forall mode Ls mv,
  StackOK Ls -> StackOK Rs ->
  StackOK (sweepOdom1 Rs mode Ls mv).(od_L) /\ StackOK (sweepOdom1 Rs mode Ls mv).(od_R).
Proof.
  induction Rs as [|zr ar kr Rnext IH| |km Rnext IH|fc]; intros mode Ls mv HL HR;
    cbn [sweepOdom1 StackOK] in *.
  - destruct mode as [|z1 a1| |]; try (split; assumption).
    pose proof (localAL4ToEL3_ok Ls z1 a1 HL) as Hloc.
    destruct (localAL4ToEL3 Ls z1 a1) as [|[] stLoc LLoc]; split; assumption.
  - pose proof (odomStep1_ok mode zr ar kr Rnext Ls mv HL HR) as H1.
    destruct (odomStep1 mode zr ar kr Rnext Ls mv) as [m' L' mv'|m' L' R' mv']; [apply IH; assumption | exact H1].
  - split; assumption.
  - destruct (eq0 km); [|split; assumption].
    pose proof (odomStepWR0_ok mode Rnext Ls mv HL HR) as H1.
    destruct (odomStepWR0 mode Rnext Ls mv) as [m' L' mv'|m' L' R' mv']; [apply IH; assumption | exact H1].
  - destruct mode as [|z1 a1| |]; try (split; assumption).
    pose proof (localAL4ToEL3_ok Ls z1 a1 HL) as Hloc.
    destruct (localAL4ToEL3 Ls z1 a1) as [|[] stLoc LLoc]; split; assumption.
Qed.

Lemma materializeOdomOut_ok mode Ls Rs :
  StackOK Ls -> StackOK Rs -> StepOutOK (materializeOdomOut mode Ls Rs).
Proof.
  intros HL HR. destruct mode; unfold StepOutOK; cbn [materializeOdomOut outToBS BaseStateOK];
    split; repeat (apply pushBrL_ok || apply pushBrR_ok); assumption.
Qed.

Lemma m4ExitHead_ok al L0 : StackOK L0 -> StackOK (m4ExitHead al L0).
Proof. intro H. unfold m4ExitHead. repeat apply pushBrL_ok; exact H. Qed.

Lemma finishWallM4Exit_ok km Rrest :
  StackOK Rrest -> StepOutOK (finishWallM4Exit km Rrest).
Proof.
  intro HR. unfold StepOutOK, finishWallM4Exit.
  destruct (eq0 km); cbn [outToBS BaseStateOK]; split;
    first [apply m4ExitHead_ok; try (apply pushWLOpt_ok; repeat apply pushBrL_ok); exact I
          | repeat apply pushBrR_ok; exact HR].
Qed.

Lemma parseWallL1R_ok Rs tl : StackOK Rs -> parseWallL1R Rs = WL1RSome tl -> StackOK tl.
Proof.
  intros HR H. unfold parseWallL1R in H.
  destruct Rs as [|z1 a1 k1 [|z2 a2 k2 [|z3 a3 k3 [|z4 a4 k4 [|z5 a5 k5 tail| | |]| | |]| | |]| | |]| | |];
    try discriminate.
  destruct (_ && _); [inversion H; subst; exact HR | discriminate].
Qed.

Lemma tryWallL1_ok Ls Rs out :
  StackOK Ls -> StackOK Rs -> tryWallL1 Ls Rs = Some out -> StepOutOK out.
Proof.
  intros HL HR H. unfold tryWallL1 in H. destruct (isWallL1 Ls); [|discriminate].
  destruct (parseWallL1R Rs) as [|tl] eqn:Hp; [discriminate|].
  pose proof (parseWallL1R_ok Rs tl HR Hp) as Htl.
  destruct tl; inversion H; subst; apply finishWallM4Exit_ok, Htl.
Qed.

Lemma tryWallM4_ok Ls Rs out :
  StackOK Ls -> StackOK Rs -> tryWallM4 Ls Rs = Some out -> StepOutOK out.
Proof.
  intros HL HR H. unfold tryWallM4 in H.
  destruct Ls; try discriminate.
  destruct Rs as [|zr ar kr [| | |km Rrest|]| | |]; try discriminate.
  destruct (_ && _); [inversion H; subst; apply finishWallM4Exit_ok, HR | discriminate].
Qed.

Lemma tryRetAL0_ok Ls Rs out :
  StackOK Ls -> StackOK Rs -> tryRetAL0 Ls Rs = Some out -> StepOutOK out.
Proof.
  intros HL HR H. unfold tryRetAL0 in H; cbv zeta in H.
  destruct Rs as [|zr0 ar0 kr0 R1| | |]; try discriminate; cbn [StackOK] in HR.
  destruct (eq0 zr0 && eq9 ar0 && eq0 kr0).
  - destruct Ls as [|zl0 al0 kl0 Ltl| | |]; try discriminate.
    destruct R1 as [|zr1 ar1 kr1 Rt| | |]; try discriminate.
    destruct (_ && _); [|discriminate].
    inversion H; subst; unfold StepOutOK; cbn [outToBS BaseStateOK].
    split; [repeat apply pushBrL_ok; exact HL | apply decTok_ok, HR].
  - destruct (eq0 zr0 && eq2 ar0 && eq0 kr0).
    + destruct Ls as [|zl0 al0 kl0 [|zl1 al1 kl1 Ltl| | |]| | |]; try discriminate.
      destruct R1 as [|zr1 ar1 kr1 [|zr2 ar2 kr2 Rt| | |]| | |]; try discriminate.
      destruct (_ && _); [|discriminate].
      inversion H; subst; unfold StepOutOK; cbn [outToBS BaseStateOK].
      split; [apply decTok_ok, HL | repeat apply pushBrR_ok; apply decTok_ok, HR].
    + destruct (eq0 zr0 && eq0 ar0 && eq0 kr0); [|discriminate].
      destruct Ls as [|zl0 al0 kl0 L1| | |]; try discriminate; cbn [StackOK] in HL.
      destruct (eq2 zl0 && eq1 al0 && eq0 kl0).
      * destruct L1 as [|zl1 al1 kl1 Ltl| | |]; try discriminate; cbn [StackOK] in HL.
        destruct (eq1 zl1); [|discriminate].
        destruct R1 as [|zr1 ar1 kr1 [|zr2 ar2 k20 Rt| | |]| | |]; try discriminate; cbn [StackOK] in HR.
        destruct (eq2 zr1 && eq3 ar1 && eq0 kr1 && eq2 zr2 && eq0 ar2).
        -- pose proof (popBr1_ok _ (decTok_ok 2 0 k20 Rt HR)) as Hp.
           destruct (popBr1 _) as [|zp ap Rr]; [discriminate|].
           destruct (eq2 zp); [|discriminate].
           inversion H; subst; unfold StepOutOK; cbn [outToBS BaseStateOK].
           split; [apply decTok_ok, HL | repeat apply pushBrR_ok; exact Hp].
        -- destruct (eq2 zr1 && eq5 ar1 && eq0 kr1 && eq0 zr2 && eq0 ar2 && eq0 k20); [|discriminate].
           destruct Rt as [|zr3 ar3 k20' Rt2| | |]; try discriminate; cbn [StackOK] in HR.
           destruct (eq2 zr3 && eq0 ar3); [|discriminate].
           pose proof (popBr1_ok _ (decTok_ok 2 0 k20' Rt2 HR)) as Hp.
           destruct (popBr1 _) as [|zp ap Rr]; [discriminate|].
           destruct (eq2 zp); [|discriminate].
           inversion H; subst; unfold StepOutOK; cbn [outToBS BaseStateOK].
           split; [apply decTok_ok, HL | repeat apply pushBrR_ok; exact Hp].
      * destruct (eq2 zl0 && eq4 al0); [|discriminate].
        destruct R1 as [|zr1 ar1 k20 Rt| | |]; try discriminate; cbn [StackOK] in HR.
        destruct (eq2 zr1 && eq0 ar1); [|discriminate].
        pose proof (popBr1_ok _ (decTok_ok 2 0 k20 Rt HR)) as Hp.
        destruct (popBr1 _) as [|zp ap Rr]; [discriminate|].
        destruct (eq2 zp); [|discriminate].
        inversion H; subst; unfold StepOutOK; cbn [outToBS BaseStateOK].
        split; [apply decTok_ok, HL | repeat apply pushBrR_ok; exact Hp].
Qed.

Lemma parseM4L_ok Ls al m4 Lrest : StackOK Ls -> parseM4L Ls = M4LSome al m4 Lrest -> StackOK Lrest.
Proof.
  intros HL H. unfold parseM4L in H.
  destruct Ls as [|z1 a1 k1 [|z2 a2 k2 [|z3 a3 k3 [|z4 a4 k4 [|z5 a5 k5 [|z6 a6 k6 [|z7 al' m4' Lrest'| | |]| | |]| | |]| | |]| | |]| | |]| | |];
    try discriminate.
  destruct (_ && _); [inversion H; subst; exact HL | discriminate].
Qed.

Lemma parseM4R_ok Rs km Rrest : StackOK Rs -> parseM4R Rs = M4RSome km Rrest -> StackOK Rrest.
Proof.
  intros HR H. unfold parseM4R in H.
  destruct Rs as [|z1 a1 k1 [|z2 a2 k2 [|z3 a3 k3 [| | |km' Rrest'|]| | |]| | |]| | |];
    try discriminate.
  destruct (_ && _); [inversion H; subst; exact HR | discriminate].
Qed.

Lemma tryFastAL0_ok Ls Rs out :
  StackOK Ls -> StackOK Rs -> tryFastAL0 Ls Rs = Some out -> StepOutOK out.
Proof.
  intros HL HR H. unfold tryFastAL0 in H; cbv zeta in H.
  destruct (tryWallL1 Ls Rs) as [o|] eqn:H1; [inversion H; subst; exact (tryWallL1_ok _ _ _ HL HR H1)|].
  destruct (tryWallM4 Ls Rs) as [o|] eqn:H2; [inversion H; subst; exact (tryWallM4_ok _ _ _ HL HR H2)|].
  destruct (tryRetAL0 Ls Rs) as [o|] eqn:H3; [inversion H; subst; exact (tryRetAL0_ok _ _ _ HL HR H3)|].
  destruct Rs as [|zr ar kr Rtl| | |]; try discriminate; cbn [StackOK] in HR.
  destruct (eq0 zr && eq2 ar && eq2 kr).
  - destruct (parseM4L Ls) as [|al m4 Lrest] eqn:HmL; [discriminate|].
    destruct (parseM4R Rtl) as [|km Rrest] eqn:HmR; [discriminate|].
    inversion H; subst; unfold StepOutOK; cbn [outToBS BaseStateOK].
    split; [apply m4ExitHead_ok, pushWLOpt_ok; repeat apply pushBrL_ok; apply decTok_ok; exact (parseM4L_ok _ _ _ _ HL HmL)
          | repeat apply pushBrR_ok; exact (parseM4R_ok _ _ _ HR HmR)].
  - destruct (eq0 zr && eq2 ar && eq0 kr); [|discriminate].
    destruct Ls as [|zl0 al0 kl0 Ltail| | |]; try discriminate; cbn [StackOK] in HL.
    destruct (eq0 zl0 && eq1 al0 && eq0 kl0 && isNonNilStack Ltail); [|discriminate].
    pose proof (sweepOdom1_ok Rtl OMNone Ltail false HL HR) as [HoL HoR].
    destruct (od_moved _).
    + inversion H; subst. apply materializeOdomOut_ok; assumption.
    + destruct (rHeadZGe1 Rtl); [|discriminate].
      pose proof (popBr1_ok Rtl HR) as Hp.
      destruct (popBr1 Rtl) as [|zr1 ar1 Rr]; [discriminate|].
      destruct (negb (eq0 zr1)); [|discriminate].
      inversion H; subst. apply stepAL4Core_ok; [exact HL | repeat apply pushBrR_ok; exact Hp].
Qed.

Lemma stepAL0Core_ok Ls Rs : StackOK Ls -> StackOK Rs -> StepOutOK (stepAL0Core Ls Rs).
Proof.
  intros HL HR. unfold stepAL0Core.
  destruct (tryFastAL0 Ls Rs) as [out|] eqn:Hf; [exact (tryFastAL0_ok _ _ _ HL HR Hf) | apply stepMicroAL_ok; assumption].
Qed.

Lemma stepMacroAL8_ok Ls Rs : StackOK Ls -> StackOK Rs -> StepOutOK (stepMacroAL8 Ls Rs).
Proof.
  intros HL HR. unfold stepMacroAL8.
  pose proof (popBr1_ok Ls HL) as HpL.
  destruct (popBr1 Ls) as [|zl al Ltl]; [apply stepMicroAL_ok; assumption|].
  destruct (eq1 zl && eq1 al); [|apply stepMicroAL_ok; assumption].
  destruct Rs as [|zr0 ar0 kr0 [|zr1 ar1 kr1 Rt| | |]| | |]; try (apply stepMicroAL_ok; assumption).
  destruct (eq0 zr0 && eq0 ar0 && eq0 kr0 && eq2 zr1 && eq0 ar1); [|apply stepMicroAL_ok; assumption].
  split; [exact HpL | repeat apply pushBrR_ok; apply decTok_ok, HR].
Qed.

Lemma liftBase_ok_enc bs :
  BaseStateOK bs ->
  BaseStateOK (liftBase bs) /\ encodeBase (liftBase bs) = encodeBase bs.
Proof.
  intro Hok. unfold liftBase; cbv zeta.
  destruct bs as [|l1 rm1 Ls Rs|l1 Ls Rs|l1 r1 Ls Rs|fc tl]; try (split; [exact Hok | reflexivity]).
  destruct l1; try (split; [exact Hok | reflexivity]).
  repeat match goal with
  | |- context [match ?x with SNil => _ | _ => _ end] => destruct x; try (split; [exact Hok | reflexivity])
  | |- context [match ?x with N0 => _ | Npos _ => _ end] => destruct x; try (split; [exact Hok | reflexivity])
  | |- context [match ?x with xI _ => _ | xO _ => _ | xH => _ end] => destruct x; try (split; [exact Hok | reflexivity])
  end.
  cbn [BaseStateOK StackOK] in Hok. destruct Hok as [Htl _].
  match goal with
  | |- context [absorbSlots FCBase (decTok 4 1 ?k ?t)] =>
      pose proof (absorbSlots_ok_enc FCBase (decTok 4 1 k t) I (decTok_ok 4 1 k t Htl)) as Habs;
      destruct (absorbSlots FCBase (decTok 4 1 k t)) as [fc' s']; cbn [fst snd] in Habs
  end.
  destruct Habs as [Hfc [Hs Henc]].
  split.
  - cbn [BaseStateOK]. split; [exact Hfc | apply stackToRTape_ok, Hs].
  - cbn [encodeBase]. rewrite encSide_rtapeToStack, encRT_stackToRTape, repBlk_0, Henc.
    cbn [encFCL encSide]. rewrite encSide_decTok, !repBlk_1. reflexivity.
Qed.

(* ========================================================================== *)
(* Section 5: tryFinishAtTop, stepRT, stepMacro, runBS Soundness              *)
(* ========================================================================== *)

Lemma fcTopRm1_eq fc : fcTopRm1 fc = fcTopAr fc + 2.
Proof. destruct fc; reflexivity. Qed.

Lemma tryFinishAtTop_ok_sound fc Ls bs' :
  FChainOK fc -> StackOK Ls ->
  tryFinishAtTop fc Ls = Some bs' ->
  BaseStateOK bs' /\
  encodeBase (BSSegEL 3 (fcTopRm1 fc) Ls (SFCR fc)) -[ tm_mir ]->+ encodeBase bs'.
Proof.
  intros Hfc HL H. unfold tryFinishAtTop in H.
  pose proof (popRun11L_enc Ls 0) as Hp_enc.
  pose proof (popRun11L_ok Ls 0 HL) as Hp_ok.
  destruct (popRun11L Ls 0) as [mL ptl] eqn:Hp; cbn [r11_cnt r11_tl] in Hp_enc, Hp_ok.
  rewrite repBlk_0 in Hp_enc.
  destruct (eq0_spec (fcCOut fc)) as [Hc0|Hc0]; [discriminate|].
  destruct (N.eqb_spec (addCarryBits (bitsOfN (fcCOut fc - 1)) 0 1 (fcCOut fc) ptl).(cr_used) (fcCOut fc))
    as [Hu|Hu]; [|discriminate].
  pose proof (addCarryBits_ok (bitsOfN (fcCOut fc - 1)) 0 1 (fcCOut fc) ptl Hp_ok) as Hac_ok.
  pose proof (absorbSlots_ok_enc fc (push11Count mL (addCarryBits (bitsOfN (fcCOut fc - 1)) 0 1 (fcCOut fc) ptl).(cr_tl))
                Hfc (push11Count_ok mL _ Hac_ok)) as Habs.
  destruct (absorbSlots fc _) as [fc' s'] eqn:Habs_eq; cbn [fst snd] in Habs.
  destruct Habs as [Hfc' [Hs' Henc]].
  inversion H; subst bs'; clear H.
  split.
  - cbn [BaseStateOK]. split; [exact Hfc' | apply stackToRTape_ok, Hs'].
  - assert (Hbv : fcCOut fc = bitsVal (bitsOfN (fcCOut fc - 1)) + 1) by (rewrite bitsVal_bitsOfN; lia).
    destruct (addCarryBits_sound (bitsOfN (fcCOut fc - 1)) 0 1 (fcCOut fc) ptl
                (fun _ => conj (N.le_refl 1) Hbv) ltac:(intros; lia) ltac:(intros; lia) ltac:(intros; lia) ltac:(lia)) as [_ Hpos].
    rewrite Hu in Hpos. specialize (Hpos ltac:(lia)).
    cbn [encodeBase encSide].
    rewrite Hp_enc, fcTopRm1_eq, encSide_rtapeToStack, encRT_stackToRTape, repBlk_0, Henc, encSide_push11Count.
    apply (fcExit_sound fc Hfc _ _ (mw_lift_11 mL Hpos)).
Qed.

Lemma stepRT_ok_sound fc tl :
  FChainOK fc -> RTapeOK tl ->
  BaseStateOK (stepRT fc tl) /\
  encodeBase (BSRt fc tl) -[ tm_mir ]->+ encodeBase (stepRT fc tl).
Proof.
  intros Hfc Htl. unfold stepRT; cbv zeta.
  pose proof (fcEntry_sound fc (encRT tl) Hfc) as Hent.
  destruct (canRipRT tl (MDS0 (fcCOut fc))) eqn:Hcan.
  - pose proof (applyRipRT_ok tl (MDS0 (fcCOut fc)) Htl) as Hrip_ok.
    pose proof (absorbRT_ok_enc (applyRipRT tl (MDS0 (fcCOut fc))) fc Hfc Hrip_ok) as Habs.
    destruct (absorbRT fc (applyRipRT tl (MDS0 (fcCOut fc)))) as [fc' tl'] eqn:Habs_eq; cbn [fst snd] in Habs.
    destruct Habs as [Hfc' [Htl' Henc]].
    split; [split; assumption|].
    cbn [encodeBase]. rewrite !encSide_rtapeToStack, Henc.
    eapply ptrans; [exact Hent|].
    exact (applyRipRT_sound tl (MDS0 (fcCOut fc)) Hcan (fcTopAr fc) (encFCR fc) _
             (fcTopAr_ge2 fc) (fcExit_sound fc Hfc)).
  - pose proof (sweepAL258_ok (rtapeToStack tl) 0 (SBr 0 0 0 (SBr 2 (fcTopAr fc) 0 (SFCR fc)))
                  (rtapeToStack_ok tl Htl) Hfc) as [HL' HR'].
    pose proof (sweepAL258_sound (rtapeToStack tl) 0 (SBr 0 0 0 (SBr 2 (fcTopAr fc) 0 (SFCR fc))) ltac:(lia))
      as [Hst Hsw].
    split; [split; assumption|].
    cbn [encodeBase]. rewrite encSide_rtapeToStack.
    eapply ps_trans; [exact Hent|].
    unfold alStVal in Hsw; cbn [encodeBase encSide eq0 eq1 N.eqb N.add] in Hsw.
    rewrite !repBlk_1, encSide_rtapeToStack in Hsw.
    exact Hsw.
Qed.

Lemma stepMacro_sound bs bs' :
  BaseStateOK bs ->
  stepMacro bs = Some bs' ->
  BaseStateOK bs' /\ encodeBase bs -[ tm_mir ]->+ encodeBase bs'.
Proof.
  intros Hok H.
  assert (Hlift : forall o, StepOutOK o -> ValidOut bs o ->
    BaseStateOK (liftBase (outToBS o)) /\ encodeBase bs -[ tm_mir ]->+ encodeBase (liftBase (outToBS o))).
  { intros o Ho Hv. destruct (liftBase_ok_enc (outToBS o) Ho) as [Hlb Henc].
    split; [exact Hlb | rewrite Henc; exact Hv]. }
  destruct bs as [|l1 rm1 Ls Rs|l1 Ls Rs|l1 r1 Ls Rs|fc tl]; cbn [stepMacro] in H.
  - inversion H; subst; clear H. split; [split; exact I | exact stepStart0_sound].
  - cbn [BaseStateOK] in Hok. destruct Hok as [HL HR].
    destruct Rs as [|zr ar kr Rt|km Rt|km Rt|fc].
    + inversion H; subst; apply Hlift; [apply stepELCore_ok; assumption | apply stepELCore_sound].
    + inversion H; subst; apply Hlift; [apply stepELCore_ok; assumption | apply stepELCore_sound].
    + inversion H; subst; apply Hlift; [apply stepELCore_ok; assumption | apply stepELCore_sound].
    + inversion H; subst; apply Hlift; [apply stepELCore_ok; assumption | apply stepELCore_sound].
    + destruct (eq3 l1 && (rm1 =? fcTopRm1 fc)) eqn:Hcond.
      * apply andb_true_iff in Hcond as [Hl1 Hrm1]. apply eq3_iff in Hl1; apply N.eqb_eq in Hrm1; subst l1 rm1.
        destruct (tryFinishAtTop fc Ls) as [d|] eqn:Hfin.
        -- inversion H; subst d. apply tryFinishAtTop_ok_sound; assumption.
        -- inversion H; subst; apply Hlift; [apply stepELCore_ok; assumption | apply stepELCore_sound].
      * inversion H; subst; apply Hlift; [apply stepELCore_ok; assumption | apply stepELCore_sound].
  - cbn [BaseStateOK] in Hok. destruct Hok as [HL HR].
    destruct (eq0_spec l1) as [->|Hl0].
    + inversion H; subst; apply Hlift; [apply stepAL0Core_ok; assumption | apply stepAL0Core_sound].
    + destruct (eq2_spec l1) as [->|Hl2].
      * inversion H; subst; apply Hlift; [apply stepAL2Core_ok; assumption | apply stepAL2Core_sound].
      * destruct (eq4_spec l1) as [->|Hl4].
        -- inversion H; subst; apply Hlift; [apply stepAL4Core_ok; assumption | apply stepAL4Core_sound].
        -- destruct (eq5_spec l1) as [->|Hl5].
           ++ inversion H; subst; apply Hlift; [apply stepMacroAL5_ok; assumption | apply stepMacroAL5_sound].
           ++ destruct (eq8_spec l1) as [->|Hl8].
              ** inversion H; subst; apply Hlift; [apply stepMacroAL8_ok; assumption | apply stepMacroAL8_sound].
              ** inversion H; subst; apply Hlift; [apply stepMicroAL_ok; assumption | apply stepMicroAL_sound].
  - discriminate.
  - cbn [BaseStateOK] in Hok. destruct Hok as [Hfc Htl].
    inversion H; subst. apply stepRT_ok_sound; assumption.
Qed.

Lemma runBS_sound n : forall bs bs',
  BaseStateOK bs ->
  runBS n bs = Some bs' ->
  BaseStateOK bs' /\ encodeBase bs -[ tm_mir ]->* encodeBase bs'.
Proof.
  induction n using N.peano_ind; intros bs bs' Hok H; unfold runBS in H.
  - cbn [N.iter] in H. inversion H; subst. split; [exact Hok | apply evstep_refl].
  - rewrite N.iter_succ in H.
    destruct (N.iter n stepBSOpt (Some bs)) as [mid|] eqn:Hmid; [|discriminate].
    cbn [stepBSOpt] in H.
    destruct (IHn bs mid Hok Hmid) as [Hok_m Hev_m].
    destruct (stepMacro_sound mid bs' Hok_m H) as [Hok' Hp'].
    split; [exact Hok' | eapply ss_trans; [exact Hev_m | apply p_to_s, Hp']].
Qed.

Lemma runBS_sound_plus n bs bs' :
  1 <= n ->
  BaseStateOK bs ->
  runBS n bs = Some bs' ->
  BaseStateOK bs' /\ encodeBase bs -[ tm_mir ]->+ encodeBase bs'.
Proof.
  intros Hn Hok H.
  replace n with (N.succ (n - 1)) in H by lia.
  unfold runBS in H. rewrite N.iter_succ in H.
  destruct (N.iter (n - 1) stepBSOpt (Some bs)) as [mid|] eqn:Hmid; [|discriminate].
  cbn [stepBSOpt] in H.
  destruct (runBS_sound (n - 1) bs mid Hok Hmid) as [Hok_m Hev_m].
  destruct (stepMacro_sound mid bs' Hok_m H) as [Hok' Hp'].
  split; [exact Hok' | eapply sp_trans; [exact Hev_m | exact Hp']].
Qed.


(* ========================================================================== *)
(* Section 1: FChain Base Substitution (hasRefFC, deepRefFC, shiftFC)         *)
(* ========================================================================== *)

Fixpoint hasRefFC (fc : FChain) : bool :=
  match fc with
  | FCBase => false
  | FCG2 m c FCBase => (m =? 281) && (c =? 141)
  | FCG2 _ _ p => hasRefFC p
  | FCG4 _ _ p => hasRefFC p
  end.

Definition deepRefFC (fc : FChain) : bool :=
  match fc with
  | FCBase => false
  | FCG2 _ _ FCBase => false
  | FCG2 _ _ p => hasRefFC p
  | FCG4 _ _ p => hasRefFC p
  end.

Fixpoint shiftFC (fc0 fc : FChain) : FChain :=
  match fc with
  | FCBase => FCBase
  | FCG2 _ _ FCBase => fc0
  | FCG2 m _ p => fcPush2 (shiftFC fc0 p) m
  | FCG4 m _ p => fcPush4 (shiftFC fc0 p) m
  end.

Lemma hasRefFC_ne_base fc : hasRefFC fc = true -> fc <> FCBase.
Proof. destruct fc; [discriminate | intros _ H; discriminate | intros _ H; discriminate]. Qed.

Lemma hasRefFC_push2 fc m : hasRefFC fc = true -> hasRefFC (fcPush2 fc m) = true.
Proof. destruct fc; cbn [hasRefFC fcPush2]; [discriminate | exact id | exact id]. Qed.

Lemma hasRefFC_push4 fc m : hasRefFC fc = true -> hasRefFC (fcPush4 fc m) = true.
Proof. intros H. exact H. Qed.

Lemma shiftFC_g2_ne fc0 m c prev :
  prev <> FCBase ->
  shiftFC fc0 (FCG2 m c prev) = fcPush2 (shiftFC fc0 prev) m.
Proof.
  destruct prev; [intros H; exfalso; apply H; reflexivity | intros _; reflexivity | intros _; reflexivity].
Qed.

Lemma shiftFC_push2 fc0 fc m :
  hasRefFC fc = true ->
  shiftFC fc0 (fcPush2 fc m) = fcPush2 (shiftFC fc0 fc) m.
Proof.
  intros Href. apply shiftFC_g2_ne, hasRefFC_ne_base, Href.
Qed.

Lemma shiftFC_push4 fc0 fc m :
  shiftFC fc0 (fcPush4 fc m) = fcPush4 (shiftFC fc0 fc) m.
Proof. reflexivity. Qed.

Lemma shiftFC_props fc0
    (Hfc0 : FChainOK fc0) (Hc0 : fcCOut fc0 = 141)
    (Ha0 : fcTopAr fc0 = 5) (Hr0 : fcTopRm1 fc0 = 7) :
  forall fc, FChainOK fc -> hasRefFC fc = true ->
    FChainOK (shiftFC fc0 fc) /\
    fcCOut (shiftFC fc0 fc) = fcCOut fc /\
    fcTopAr (shiftFC fc0 fc) = fcTopAr fc /\
    fcTopRm1 (shiftFC fc0 fc) = fcTopRm1 fc.
Proof.
  induction fc as [|m c prev IH|m c prev IH]; intros Hok Href.
  - discriminate Href.
  - destruct prev as [|pm pc pp|pm pc pp].
    + cbn [hasRefFC] in Href. apply andb_true_iff in Href as [Hm Hc].
      apply N.eqb_eq in Hm. apply N.eqb_eq in Hc. subst m c.
      cbn [shiftFC fcCOut fcTopAr fcTopRm1].
      repeat split; assumption.
    + destruct Hok as [Hokp [Hmod HcEq]].
      assert (Hrefp : hasRefFC (FCG2 pm pc pp) = true) by exact Href.
      destruct (IH Hokp Hrefp) as [IHok [IHc _]].
      rewrite shiftFC_g2_ne by discriminate.
      assert (Hmod' : (fcCOut (shiftFC fc0 (FCG2 pm pc pp)) + m) mod 2 = 0) by (rewrite IHc; exact Hmod).
      split; [apply fcPush2_ok; assumption |].
      split; [cbn [fcPush2 fcCOut]; rewrite IHc, <- HcEq; reflexivity |].
      split; reflexivity.
    + destruct Hok as [Hokp [Hmod HcEq]].
      assert (Hrefp : hasRefFC (FCG4 pm pc pp) = true) by exact Href.
      destruct (IH Hokp Hrefp) as [IHok [IHc _]].
      rewrite shiftFC_g2_ne by discriminate.
      assert (Hmod' : (fcCOut (shiftFC fc0 (FCG4 pm pc pp)) + m) mod 2 = 0) by (rewrite IHc; exact Hmod).
      split; [apply fcPush2_ok; assumption |].
      split; [cbn [fcPush2 fcCOut]; rewrite IHc, <- HcEq; reflexivity |].
      split; reflexivity.
  - destruct Hok as [Hokp [Hm2 [Hmod HcEq]]].
    cbn [hasRefFC] in Href.
    destruct (IH Hokp Href) as [IHok [IHc _]].
    cbn [shiftFC].
    assert (Hmod' : (fcCOut (shiftFC fc0 prev) + (m - 2)) mod 4 = 0) by (rewrite IHc; exact Hmod).
    split; [apply fcPush4_ok; assumption |].
    split; [cbn [fcPush4 fcCOut]; rewrite IHc, <- HcEq; reflexivity |].
    split; reflexivity.
Qed.

(* ========================================================================== *)
(* Section 2: Stack / RTape / BaseState Shift Maps & Invariants               *)
(* ========================================================================== *)

Definition shiftK (base k : N) : N :=
  if (500 <=? k) then k + base else k.

Fixpoint shiftStack (base : N) (fc0 : FChain) (s : Stack) : Stack :=
  match s with
  | SNil => SNil
  | SBr z a k t => SBr z a k (shiftStack base fc0 t)
  | SWL k t => SWL (shiftK base k) (shiftStack base fc0 t)
  | SWR k t => SWR (shiftK base k) (shiftStack base fc0 t)
  | SFCR fc => SFCR (shiftFC fc0 fc)
  end.

Fixpoint shiftRT (base : N) (fc0 : FChain) (rt : RTape) : RTape :=
  match rt with
  | RWall km => RWall (shiftK base km)
  | RCons g m t => RCons g m (shiftRT base fc0 t)
  | RRaw m s => RRaw m (shiftStack base fc0 s)
  end.

Definition shiftBS (base : N) (fc0 : FChain) (bs : BaseState) : BaseState :=
  match bs with
  | BSStart0 => BSStart0
  | BSSegEL l1 rm1 Ls Rs => BSSegEL l1 rm1 (shiftStack base fc0 Ls) (shiftStack base fc0 Rs)
  | BSSegAL l1 Ls Rs => BSSegAL l1 (shiftStack base fc0 Ls) (shiftStack base fc0 Rs)
  | BSHaltF1 l1 r1 Ls Rs => BSHaltF1 l1 r1 (shiftStack base fc0 Ls) (shiftStack base fc0 Rs)
  | BSRt fc tl => BSRt (shiftFC fc0 fc) (shiftRT base fc0 tl)
  end.

Definition shiftPop (base : N) (fc0 : FChain) (p : PopRes) : PopRes :=
  match p with
  | PopEmpty => PopEmpty
  | PopOk z a t => PopOk z a (shiftStack base fc0 t)
  end.

Fixpoint GoodS (lo hi : N) (s : Stack) : Prop :=
  match s with
  | SNil => True
  | SBr _ _ _ t => GoodS lo hi t
  | SWL k t => (k <= lo \/ (hi <= k /\ isWallTail t = true)) /\ GoodS lo hi t
  | SWR k t => (k <= lo \/ hi <= k) /\ GoodS lo hi t
  | SFCR _ => True
  end.

Fixpoint AllSmall (lo : N) (s : Stack) : Prop :=
  match s with
  | SNil => True
  | SBr _ _ _ t => AllSmall lo t
  | SWL k t => k <= lo /\ AllSmall lo t
  | SWR k t => k <= lo /\ AllSmall lo t
  | SFCR _ => True
  end.

Fixpoint HasRefEnd (s : Stack) : Prop :=
  match s with
  | SNil => False
  | SBr _ _ _ t => HasRefEnd t
  | SWL _ t => HasRefEnd t
  | SWR _ t => HasRefEnd t
  | SFCR fc => hasRefFC fc = true
  end.

Fixpoint NoFCR (s : Stack) : Prop :=
  match s with
  | SNil => True
  | SBr _ _ _ t => NoFCR t
  | SWL _ t => NoFCR t
  | SWR _ t => NoFCR t
  | SFCR _ => False
  end.

Fixpoint stackLen (s : Stack) : N :=
  match s with
  | SNil => 0
  | SBr _ _ _ t => stackLen t + 1
  | SWL _ t => stackLen t + 1
  | SWR _ t => stackLen t + 1
  | SFCR _ => 0
  end.

Fixpoint bitsLen (b : Bits) : N :=
  match b with
  | BNil => 0
  | BCons _ bt => bitsLen bt + 1
  end.

Lemma GoodS_mono lo lo' hi hi' s :
  lo <= lo' -> hi' <= hi -> GoodS lo hi s -> GoodS lo' hi' s.
Proof.
  intros Hlo Hhi. induction s as [|z a k t IH|k t IH|k t IH|fc]; cbn [GoodS]; intros H; try exact I.
  - exact (IH H).
  - destruct H as [[H1|[H1 H2]] Ht].
    + split; [left; nlia | exact (IH Ht)].
    + split; [right; split; [nlia | exact H2] | exact (IH Ht)].
  - destruct H as [[H1|H1] Ht].
    + split; [left; nlia | exact (IH Ht)].
    + split; [right; nlia | exact (IH Ht)].
Qed.

Lemma AllSmall_mono lo lo' s :
  lo <= lo' -> AllSmall lo s -> AllSmall lo' s.
Proof.
  intros Hlo. induction s as [|z a k t IH|k t IH|k t IH|fc]; cbn [AllSmall]; intros H; try exact I.
  - exact (IH H).
  - destruct H as [Hk Ht]. split; [nlia | exact (IH Ht)].
  - destruct H as [Hk Ht]. split; [nlia | exact (IH Ht)].
Qed.

Lemma AllSmall_toGoodS lo hi s :
  AllSmall lo s -> GoodS lo hi s.
Proof.
  induction s as [|z a k t IH|k t IH|k t IH|fc]; cbn [AllSmall GoodS]; intros H; try exact I.
  - exact (IH H).
  - destruct H as [Hk Ht]. split; [left; exact Hk | exact (IH Ht)].
  - destruct H as [Hk Ht]. split; [left; exact Hk | exact (IH Ht)].
Qed.

Lemma AllSmall_of_isWallTail s :
  isWallTail s = true -> AllSmall 0 s.
Proof.
  destruct s as [|z1 a1 k1 [|z2 a2 k2 [|z3 a3 k3 [|z4 a4 k4 [| | | |]| | |]| | |]| | |]| | |];
    cbn [isWallTail AllSmall]; intros H; try discriminate; exact I.
Qed.

Lemma shiftK_of_ge base k : 500 <= k -> shiftK base k = k + base.
Proof.
  intros H. unfold shiftK. destruct (N.leb_spec0 500 k); [reflexivity | nlia].
Qed.

Lemma shiftK_of_lt base k : k < 500 -> shiftK base k = k.
Proof.
  intros H. unfold shiftK. destruct (N.leb_spec0 500 k); [nlia | reflexivity].
Qed.

Lemma shiftStack_ok base fc0
    (Hfc0 : FChainOK fc0) (Hc0 : fcCOut fc0 = 141)
    (Ha0 : fcTopAr fc0 = 5) (Hr0 : fcTopRm1 fc0 = 7) :
  forall s, StackOK s -> (NoFCR s \/ HasRefEnd s) -> StackOK (shiftStack base fc0 s).
Proof.
  induction s as [|z a k t IH|k t IH|k t IH|fc]; cbn [StackOK NoFCR HasRefEnd shiftStack];
    intros Hok H; try exact I; try (apply IH; assumption).
  destruct H as [Hf | Href]; [contradiction |].
  exact (proj1 (shiftFC_props fc0 Hfc0 Hc0 Ha0 Hr0 fc Hok Href)).
Qed.

Lemma isWallTail_shift base fc0 s :
  isWallTail (shiftStack base fc0 s) = isWallTail s.
Proof.
  destruct s as [|z1 a1 k1 [|z2 a2 k2 [|z3 a3 k3 [|z4 a4 k4 [| | | |]| | |]| | |]| | |]| | |]; reflexivity.
Qed.

Lemma isWallL1_shift base fc0 s :
  isWallL1 (shiftStack base fc0 s) = isWallL1 s.
Proof.
  destruct s as [|z1 a1 k1 [|z2 a2 k2 [|z3 a3 k3 [|z4 a4 k4 [|z5 a5 k5 [| | | |]| | |]| | |]| | |]| | |]| | |];
    reflexivity.
Qed.

Lemma isWallL1Tail_shift base fc0 s :
  isWallL1Tail (shiftStack base fc0 s) = isWallL1Tail s.
Proof.
  destruct s as [|z1 a1 k1 [|z2 a2 k2 [|z3 a3 k3 [|z4 a4 k4 [| | | |]| | |]| | |]| | |]| | |]; reflexivity.
Qed.

Lemma isOnlyBr000_shift base fc0 s :
  isOnlyBr000 (shiftStack base fc0 s) = isOnlyBr000 s.
Proof.
  destruct s as [|z a k [| | | |]| | |]; reflexivity.
Qed.

Lemma isNonNilStack_shift base fc0 s :
  isNonNilStack (shiftStack base fc0 s) = isNonNilStack s.
Proof. destruct s; reflexivity. Qed.

Lemma hasBrHead_shift base fc0 s :
  hasBrHead (shiftStack base fc0 s) = hasBrHead s.
Proof. destruct s; reflexivity. Qed.

Lemma rHeadZGe1_shift base fc0 s :
  rHeadZGe1 (shiftStack base fc0 s) = rHeadZGe1 s.
Proof. destruct s; reflexivity. Qed.

Lemma rHead0ArGe2_shift base fc0 s :
  rHead0ArGe2 (shiftStack base fc0 s) = rHead0ArGe2 s.
Proof. destruct s; reflexivity. Qed.

Lemma isR00_Z2_shift base fc0 s :
  isR00_Z2 (shiftStack base fc0 s) = isR00_Z2 s.
Proof. destruct s as [|z a k [| | | |]| | |]; reflexivity. Qed.

Lemma isR00_20_shift base fc0 s :
  isR00_20 (shiftStack base fc0 s) = isR00_20 s.
Proof. destruct s as [|z a k [| | | |]| | |]; reflexivity. Qed.

Lemma startsWith00_shift base fc0 s :
  startsWith00 (shiftStack base fc0 s) = startsWith00 s.
Proof. destruct s; reflexivity. Qed.

(* ========================================================================== *)
(* Section 3: Primitive Stack Commutation & Invariant Preservation            *)
(* ========================================================================== *)

Lemma HasRefEnd_coalBr z a km s :
  HasRefEnd (coalBr z a km s) <-> HasRefEnd s.
Proof.
  destruct s; cbn [coalBr HasRefEnd]; try tauto.
  destruct ((z =? z0) && (a =? a0)); cbn [HasRefEnd]; tauto.
Qed.

Lemma NoFCR_coalBr z a km s :
  NoFCR (coalBr z a km s) <-> NoFCR s.
Proof.
  destruct s; cbn [coalBr NoFCR]; try tauto.
  destruct ((z =? z0) && (a =? a0)); cbn [NoFCR]; tauto.
Qed.

Lemma HasRefEnd_decTok z a k s :
  HasRefEnd (decTok z a k s) <-> HasRefEnd s.
Proof. unfold decTok. destruct (eq0 k); cbn [HasRefEnd]; tauto. Qed.

Lemma NoFCR_decTok z a k s :
  NoFCR (decTok z a k s) <-> NoFCR s.
Proof. unfold decTok. destruct (eq0 k); cbn [NoFCR]; tauto. Qed.

Lemma HasRefEnd_pushWL km s :
  HasRefEnd (pushWL km s) <-> HasRefEnd s.
Proof. destruct s; cbn [pushWL HasRefEnd]; tauto. Qed.

Lemma NoFCR_pushWL km s :
  NoFCR (pushWL km s) <-> NoFCR s.
Proof. destruct s; cbn [pushWL NoFCR]; tauto. Qed.

Lemma HasRefEnd_pushWR km s :
  HasRefEnd (pushWR km s) <-> HasRefEnd s.
Proof. destruct s; cbn [pushWR HasRefEnd]; tauto. Qed.

Lemma NoFCR_pushWR km s :
  NoFCR (pushWR km s) <-> NoFCR s.
Proof. destruct s; cbn [pushWR NoFCR]; tauto. Qed.

Lemma HasRefEnd_foldWL s :
  HasRefEnd (foldWL s) <-> HasRefEnd s.
Proof.
  destruct s as [|z0 a0 k0 [|z1 a1 k1 [|z2 a2 k2 [|z3 a3 rb ts| | |]| | |]| | |]| | |];
    cbn [foldWL]; try tauto.
  cbv zeta. destruct (_ && _); [|tauto].
  destruct (eq0 (k0 - 1)); cbn [HasRefEnd]; rewrite HasRefEnd_pushWL;
    destruct (eq0 rb); cbn [HasRefEnd]; tauto.
Qed.

Lemma NoFCR_foldWL s :
  NoFCR (foldWL s) <-> NoFCR s.
Proof.
  destruct s as [|z0 a0 k0 [|z1 a1 k1 [|z2 a2 k2 [|z3 a3 rb ts| | |]| | |]| | |]| | |];
    cbn [foldWL]; try tauto.
  cbv zeta. destruct (_ && _); [|tauto].
  destruct (eq0 (k0 - 1)); cbn [NoFCR]; rewrite NoFCR_pushWL;
    destruct (eq0 rb); cbn [NoFCR]; tauto.
Qed.

Lemma HasRefEnd_foldWR s :
  HasRefEnd (foldWR s) <-> HasRefEnd s.
Proof.
  destruct s as [|z0 a0 rt [|z1 a1 k1 [|z2 a2 k2 [|z3 a3 rb ts| | |]| | |]| | |]| | |];
    cbn [foldWR]; try tauto.
  cbv zeta. destruct (_ && _); [|tauto].
  destruct (eq0 rt); cbn [HasRefEnd]; rewrite HasRefEnd_pushWR;
    destruct (eq0 rb); cbn [HasRefEnd]; tauto.
Qed.

Lemma NoFCR_foldWR s :
  NoFCR (foldWR s) <-> NoFCR s.
Proof.
  destruct s as [|z0 a0 rt [|z1 a1 k1 [|z2 a2 k2 [|z3 a3 rb ts| | |]| | |]| | |]| | |];
    cbn [foldWR]; try tauto.
  cbv zeta. destruct (_ && _); [|tauto].
  destruct (eq0 rt); cbn [NoFCR]; rewrite NoFCR_pushWR;
    destruct (eq0 rb); cbn [NoFCR]; tauto.
Qed.

Lemma HasRefEnd_pushBrL z a km s :
  HasRefEnd (pushBrL z a km s) <-> HasRefEnd s.
Proof.
  unfold pushBrL. destruct (eq1 z && eq1 a).
  - rewrite HasRefEnd_foldWL, HasRefEnd_coalBr; tauto.
  - apply HasRefEnd_coalBr.
Qed.

Lemma NoFCR_pushBrL z a km s :
  NoFCR (pushBrL z a km s) <-> NoFCR s.
Proof.
  unfold pushBrL. destruct (eq1 z && eq1 a).
  - rewrite NoFCR_foldWL, NoFCR_coalBr; tauto.
  - apply NoFCR_coalBr.
Qed.

Lemma HasRefEnd_pushBrR z a km s :
  HasRefEnd (pushBrR z a km s) <-> HasRefEnd s.
Proof.
  unfold pushBrR. destruct (eq2 z && eq3 a).
  - rewrite HasRefEnd_foldWR, HasRefEnd_coalBr; tauto.
  - apply HasRefEnd_coalBr.
Qed.

Lemma NoFCR_pushBrR z a km s :
  NoFCR (pushBrR z a km s) <-> NoFCR s.
Proof.
  unfold pushBrR. destruct (eq2 z && eq3 a).
  - rewrite NoFCR_foldWR, NoFCR_coalBr; tauto.
  - apply NoFCR_coalBr.
Qed.

Lemma HasRefEnd_pushBrLOpt z a k s :
  HasRefEnd (pushBrLOpt z a k s) <-> HasRefEnd s.
Proof. unfold pushBrLOpt. destruct (eq0 k); [tauto | apply HasRefEnd_pushBrL]. Qed.

Lemma NoFCR_pushBrLOpt z a k s :
  NoFCR (pushBrLOpt z a k s) <-> NoFCR s.
Proof. unfold pushBrLOpt. destruct (eq0 k); [tauto | apply NoFCR_pushBrL]. Qed.

Lemma HasRefEnd_pushBrROpt z a k s :
  HasRefEnd (pushBrROpt z a k s) <-> HasRefEnd s.
Proof. unfold pushBrROpt. destruct (eq0 k); [tauto | apply HasRefEnd_pushBrR]. Qed.

Lemma NoFCR_pushBrROpt z a k s :
  NoFCR (pushBrROpt z a k s) <-> NoFCR s.
Proof. unfold pushBrROpt. destruct (eq0 k); [tauto | apply NoFCR_pushBrR]. Qed.

Lemma HasRefEnd_pushWLOpt k s :
  HasRefEnd (pushWLOpt k s) <-> HasRefEnd s.
Proof. unfold pushWLOpt. destruct (eq0 k); [tauto | apply HasRefEnd_pushWL]. Qed.

Lemma NoFCR_pushWLOpt k s :
  NoFCR (pushWLOpt k s) <-> NoFCR s.
Proof. unfold pushWLOpt. destruct (eq0 k); [tauto | apply NoFCR_pushWL]. Qed.

Lemma HasRefEnd_pushWROpt k s :
  HasRefEnd (pushWROpt k s) <-> HasRefEnd s.
Proof. unfold pushWROpt. destruct (eq0 k); [tauto | apply HasRefEnd_pushWR]. Qed.

Lemma NoFCR_pushWROpt k s :
  NoFCR (pushWROpt k s) <-> NoFCR s.
Proof. unfold pushWROpt. destruct (eq0 k); [tauto | apply NoFCR_pushWR]. Qed.

Lemma HasRefEnd_coal14 s : HasRefEnd (coal14 s) <-> HasRefEnd s.
Proof.
  destruct s; cbn [coal14 HasRefEnd]; try tauto.
  destruct (eq1 z && eq4 a); cbn [HasRefEnd]; tauto.
Qed.

Lemma NoFCR_coal14 s : NoFCR (coal14 s) <-> NoFCR s.
Proof.
  destruct s; cbn [coal14 NoFCR]; try tauto.
  destruct (eq1 z && eq4 a); cbn [NoFCR]; tauto.
Qed.

Lemma HasRefEnd_coal00 s : HasRefEnd (coal00 s) <-> HasRefEnd s.
Proof.
  destruct s; cbn [coal00 HasRefEnd]; try tauto.
  destruct (eq0 z && eq0 a); cbn [HasRefEnd]; tauto.
Qed.

Lemma NoFCR_coal00 s : NoFCR (coal00 s) <-> NoFCR s.
Proof.
  destruct s; cbn [coal00 NoFCR]; try tauto.
  destruct (eq0 z && eq0 a); cbn [NoFCR]; tauto.
Qed.

Lemma HasRefEnd_popBr1 s z a t :
  popBr1 s = PopOk z a t -> HasRefEnd t ->
  HasRefEnd s /\ (forall fc, s = SFCR fc -> deepRefFC fc = true).
Proof.
  destruct s as [|z' a' k' r|k' r|k' r|fc]; cbn [popBr1]; intros Hp Ht.
  - discriminate Hp.
  - destruct (eq0 k'); inversion Hp; subst; cbn [HasRefEnd] in *;
      (split; [exact Ht | intros fc H; discriminate]).
  - destruct (eq0 k'); inversion Hp; subst; cbn [HasRefEnd] in *.
    + split; [apply HasRefEnd_coal14; exact Ht | intros fc H; discriminate].
    + split; [exact Ht | intros fc H; discriminate].
  - destruct (eq0 k'); inversion Hp; subst; cbn [HasRefEnd] in *.
    + split; [apply HasRefEnd_coal00; exact Ht | intros fc H; discriminate].
    + split; [exact Ht | intros fc H; discriminate].
  - destruct fc as [|m c prev|m c prev].
    + inversion Hp; subst; cbn [HasRefEnd] in Ht; contradiction.
    + assert (Hprev : hasRefFC prev = true).
      { destruct (eq0 m); [|destruct (eq1 m)]; inversion Hp; subst; cbn [HasRefEnd] in Ht; exact Ht. }
      destruct prev; [discriminate Hprev | |];
        (split; [exact Hprev | intros fc' H; inversion H; subst; exact Hprev]).
    + cbv zeta in Hp.
      assert (Hprev : hasRefFC prev = true).
      { destruct (eq0 (m - 2)); [|destruct (eq1 (m - 2))]; inversion Hp; subst;
          cbn [HasRefEnd] in Ht; exact Ht. }
      split; [exact Hprev | intros fc' H; inversion H; subst; exact Hprev].
Qed.

Lemma NoFCR_popBr1 s z a t :
  NoFCR s -> popBr1 s = PopOk z a t -> NoFCR t.
Proof.
  destruct s as [|z' a' k' r|k' r|k' r|fc]; cbn [NoFCR popBr1]; intros Hn Hp.
  - discriminate Hp.
  - destruct (eq0 k'); inversion Hp; subst; cbn [NoFCR]; exact Hn.
  - destruct (eq0 k'); inversion Hp; subst; cbn [NoFCR];
      [apply NoFCR_coal14; exact Hn | exact Hn].
  - destruct (eq0 k'); inversion Hp; subst; cbn [NoFCR];
      [apply NoFCR_coal00; exact Hn | exact Hn].
  - contradiction.
Qed.

Lemma coalBr_shift base fc0 z a km s :
  coalBr z a km (shiftStack base fc0 s) = shiftStack base fc0 (coalBr z a km s).
Proof.
  destruct s; cbn [shiftStack coalBr]; try reflexivity.
  destruct ((z =? z0) && (a =? a0)); reflexivity.
Qed.

Lemma decTok_shift base fc0 z a k s :
  decTok z a k (shiftStack base fc0 s) = shiftStack base fc0 (decTok z a k s).
Proof. unfold decTok. destruct (eq0 k); reflexivity. Qed.

Lemma coal14_shift base fc0 s :
  coal14 (shiftStack base fc0 s) = shiftStack base fc0 (coal14 s).
Proof.
  destruct s; cbn [shiftStack coal14]; try reflexivity.
  destruct (eq1 z && eq4 a); reflexivity.
Qed.

Lemma coal00_shift base fc0 s :
  coal00 (shiftStack base fc0 s) = shiftStack base fc0 (coal00 s).
Proof.
  destruct s; cbn [shiftStack coal00]; try reflexivity.
  destruct (eq0 z && eq0 a); reflexivity.
Qed.

Lemma push11Count_shift base fc0 n s :
  push11Count n (shiftStack base fc0 s) = shiftStack base fc0 (push11Count n s).
Proof. unfold push11Count. destruct (eq0 n); [reflexivity | apply coalBr_shift]. Qed.

Lemma pushDig2_shift base fc0 st s :
  pushDig2 st (shiftStack base fc0 s) = shiftStack base fc0 (pushDig2 st s).
Proof. unfold pushDig2. destruct (eq0 st); apply coalBr_shift. Qed.

Lemma pushDig4_shift base fc0 st s :
  pushDig4 st (shiftStack base fc0 s) = shiftStack base fc0 (pushDig4 st s).
Proof.
  unfold pushDig4.
  destruct (eq0 st); [|destruct (eq1 st); [|destruct (eq2 st)]]; rewrite !coalBr_shift; reflexivity.
Qed.

Lemma pushDig8_shift base fc0 st s :
  pushDig8 st (shiftStack base fc0 s) = shiftStack base fc0 (pushDig8 st s).
Proof.
  unfold pushDig8.
  destruct (eq0 st); [|destruct (eq1 st); [|destruct (eq2 st); [|destruct (eq3 st);
    [|destruct (eq4 st); [|destruct (eq5 st); [|destruct (st =? 6)]]]]]];
    rewrite !coalBr_shift; reflexivity.
Qed.

Lemma GoodS_coalBr lo hi z a km s : GoodS lo hi s -> GoodS lo hi (coalBr z a km s).
Proof.
  intros H. destruct s; cbn [coalBr GoodS]; try exact H.
  destruct ((z =? z0) && (a =? a0)); exact H.
Qed.

Lemma AllSmall_coalBr lo z a km s : AllSmall lo s -> AllSmall lo (coalBr z a km s).
Proof.
  intros H. destruct s; cbn [coalBr AllSmall]; try exact H.
  destruct ((z =? z0) && (a =? a0)); exact H.
Qed.

Lemma GoodS_decTok lo hi z a k s : GoodS lo hi s -> GoodS lo hi (decTok z a k s).
Proof. intros H. unfold decTok. destruct (eq0 k); exact H. Qed.

Lemma AllSmall_decTok lo z a k s : AllSmall lo s -> AllSmall lo (decTok z a k s).
Proof. intros H. unfold decTok. destruct (eq0 k); exact H. Qed.

Lemma GoodS_coal14 lo hi s : GoodS lo hi s -> GoodS lo hi (coal14 s).
Proof.
  intros H. destruct s; cbn [coal14 GoodS]; try exact H.
  destruct (eq1 z && eq4 a); exact H.
Qed.

Lemma AllSmall_coal14 lo s : AllSmall lo s -> AllSmall lo (coal14 s).
Proof.
  intros H. destruct s; cbn [coal14 AllSmall]; try exact H.
  destruct (eq1 z && eq4 a); exact H.
Qed.

Lemma GoodS_coal00 lo hi s : GoodS lo hi s -> GoodS lo hi (coal00 s).
Proof.
  intros H. destruct s; cbn [coal00 GoodS]; try exact H.
  destruct (eq0 z && eq0 a); exact H.
Qed.

Lemma AllSmall_coal00 lo s : AllSmall lo s -> AllSmall lo (coal00 s).
Proof.
  intros H. destruct s; cbn [coal00 AllSmall]; try exact H.
  destruct (eq0 z && eq0 a); exact H.
Qed.

Lemma GoodS_push11Count lo hi n s : GoodS lo hi s -> GoodS lo hi (push11Count n s).
Proof. intros H. unfold push11Count. destruct (eq0 n); [exact H | apply GoodS_coalBr, H]. Qed.

Lemma GoodS_pushDig2 lo hi st s : GoodS lo hi s -> GoodS lo hi (pushDig2 st s).
Proof. intros H. unfold pushDig2. destruct (eq0 st); apply GoodS_coalBr, H. Qed.

Lemma GoodS_pushDig4 lo hi st s : GoodS lo hi s -> GoodS lo hi (pushDig4 st s).
Proof.
  intros H. unfold pushDig4.
  destruct (eq0 st); [|destruct (eq1 st); [|destruct (eq2 st)]];
    repeat apply GoodS_coalBr; exact H.
Qed.

Lemma GoodS_pushDig8 lo hi st s : GoodS lo hi s -> GoodS lo hi (pushDig8 st s).
Proof.
  intros H. unfold pushDig8.
  destruct (eq0 st); [|destruct (eq1 st); [|destruct (eq2 st); [|destruct (eq3 st);
    [|destruct (eq4 st); [|destruct (eq5 st); [|destruct (st =? 6)]]]]]];
    repeat apply GoodS_coalBr; exact H.
Qed.

Lemma pushWL_shift base fc0 lo hi km s :
  GoodS lo hi s -> lo + km + 1 < 500 -> 500 <= hi ->
  pushWL km (shiftStack base fc0 s) = shiftStack base fc0 (pushWL km s) /\
  GoodS (lo + km + 1) hi (pushWL km s).
Proof.
  intros Hb Hlo Hhi.
  destruct s as [|z a k t|k t|k t|fc]; cbn [shiftStack pushWL].
  - rewrite (shiftK_of_lt base km) by nlia. cbn [GoodS]. split; [reflexivity | split; [left; nlia | exact I]].
  - rewrite (shiftK_of_lt base km) by nlia. cbn [GoodS].
    split; [reflexivity | split; [left; nlia | eapply GoodS_mono; [| |exact Hb]; nlia]].
  - cbn [GoodS] in *. destruct Hb as [[Hk|[Hk Hwt]] Ht].
    + rewrite !shiftK_of_lt by nlia.
      split; [reflexivity | split; [left; nlia | eapply GoodS_mono; [| |exact Ht]; nlia]].
    + rewrite !shiftK_of_ge by nlia.
      split; [f_equal; nlia | split; [right; split; [nlia | exact Hwt] | eapply GoodS_mono; [| |exact Ht]; nlia]].
  - rewrite (shiftK_of_lt base km) by nlia.
    split; [reflexivity | split; [left; nlia | eapply GoodS_mono; [| |exact Hb]; nlia]].
  - rewrite (shiftK_of_lt base km) by nlia. cbn [GoodS]. split; [reflexivity | split; [left; nlia | exact I]].
Qed.

Lemma AllSmall_pushWL lo km s :
  AllSmall lo s -> AllSmall (lo + km + 1) (pushWL km s).
Proof.
  intros H. destruct s as [|z a k t|k t|k t|fc]; cbn [pushWL].
  - cbn [AllSmall]. split; [nlia | exact I].
  - cbn [AllSmall] in *. split; [nlia | eapply AllSmall_mono; [|exact H]; nlia].
  - cbn [AllSmall] in *. destruct H as [Hk Ht]. split; [nlia | eapply AllSmall_mono; [|exact Ht]; nlia].
  - split; [nlia | eapply AllSmall_mono; [|exact H]; nlia].
  - cbn [AllSmall]. split; [nlia | exact I].
Qed.

Lemma pushWR_shift base fc0 lo hi km s :
  GoodS lo hi s -> lo + km + 1 < 500 -> 500 <= hi ->
  pushWR km (shiftStack base fc0 s) = shiftStack base fc0 (pushWR km s) /\
  GoodS (lo + km + 1) hi (pushWR km s).
Proof.
  intros Hb Hlo Hhi.
  destruct s as [|z a k t|k t|k t|fc]; cbn [shiftStack pushWR].
  - rewrite (shiftK_of_lt base km) by nlia. cbn [GoodS]. split; [reflexivity | split; [left; nlia | exact I]].
  - rewrite (shiftK_of_lt base km) by nlia. cbn [GoodS].
    split; [reflexivity | split; [left; nlia | eapply GoodS_mono; [| |exact Hb]; nlia]].
  - rewrite (shiftK_of_lt base km) by nlia.
    split; [reflexivity | split; [left; nlia | eapply GoodS_mono; [| |exact Hb]; nlia]].
  - cbn [GoodS] in *. destruct Hb as [[Hk|Hk] Ht].
    + rewrite !shiftK_of_lt by nlia.
      split; [reflexivity | split; [left; nlia | eapply GoodS_mono; [| |exact Ht]; nlia]].
    + rewrite !shiftK_of_ge by nlia.
      split; [f_equal; nlia | split; [right; nlia | eapply GoodS_mono; [| |exact Ht]; nlia]].
  - rewrite (shiftK_of_lt base km) by nlia. cbn [GoodS]. split; [reflexivity | split; [left; nlia | exact I]].
Qed.

Lemma AllSmall_pushWR lo km s :
  AllSmall lo s -> AllSmall (lo + km + 1) (pushWR km s).
Proof.
  intros H. destruct s as [|z a k t|k t|k t|fc]; cbn [pushWR].
  - cbn [AllSmall]. split; [nlia | exact I].
  - cbn [AllSmall] in *. split; [nlia | eapply AllSmall_mono; [|exact H]; nlia].
  - split; [nlia | eapply AllSmall_mono; [|exact H]; nlia].
  - cbn [AllSmall] in *. destruct H as [Hk Ht]. split; [nlia | eapply AllSmall_mono; [|exact Ht]; nlia].
  - cbn [AllSmall]. split; [nlia | exact I].
Qed.

Lemma pushWLOpt_shift_big base fc0 lo hi km s :
  AllSmall lo s -> hi <= km -> 501 <= hi -> isWallTail s = true ->
  pushWLOpt (km + base) (shiftStack base fc0 s) = shiftStack base fc0 (pushWLOpt km s) /\
  GoodS lo (hi - 1) (pushWLOpt km s).
Proof.
  intros Hs Hkm Hhi Hwt. unfold pushWLOpt.
  destruct (eq0_spec (km + base)) as [H0|H0]; [nlia|].
  destruct (eq0_spec km) as [H1|H1]; [nlia|].
  destruct s as [|z a k t|k t|k t|fc]; try discriminate Hwt.
  cbn [shiftStack pushWL GoodS].
  rewrite shiftK_of_ge by nlia.
  split; [f_equal; nlia | split; [right; split; [nlia | exact Hwt] | apply AllSmall_toGoodS, Hs]].
Qed.

Lemma pushWROpt_shift_big base fc0 lo hi km s :
  AllSmall lo s -> lo < 500 -> hi <= km -> 501 <= hi ->
  pushWROpt (km + base) (shiftStack base fc0 s) = shiftStack base fc0 (pushWROpt km s) /\
  GoodS lo (hi - 1) (pushWROpt km s).
Proof.
  intros Hs Hlo Hkm Hhi. unfold pushWROpt.
  destruct (eq0_spec (km + base)) as [H0|H0]; [nlia|].
  destruct (eq0_spec km) as [H1|H1]; [nlia|].
  destruct s as [|z a k t|k t|k t|fc]; cbn [shiftStack pushWR].
  - rewrite (shiftK_of_ge base (km - 1)) by nlia. cbn [GoodS].
    split; [f_equal; nlia | split; [right; nlia | exact I]].
  - rewrite (shiftK_of_ge base (km - 1)) by nlia. cbn [GoodS].
    split; [f_equal; nlia | split; [right; nlia | apply AllSmall_toGoodS, Hs]].
  - rewrite (shiftK_of_ge base (km - 1)) by nlia.
    split; [f_equal; nlia | split; [right; nlia | apply AllSmall_toGoodS, Hs]].
  - cbn [GoodS AllSmall] in *. destruct Hs as [Hk Ht].
    rewrite (shiftK_of_lt base k) by nlia. rewrite (shiftK_of_ge base (k + (km - 1) + 1)) by nlia.
    split; [f_equal; nlia | split; [right; nlia | apply AllSmall_toGoodS, Ht]].
  - rewrite (shiftK_of_ge base (km - 1)) by nlia. cbn [GoodS].
    split; [f_equal; nlia | split; [right; nlia | exact I]].
Qed.

Lemma foldWL_shift base fc0 lo hi s :
  GoodS lo hi s -> lo + 1 < 500 -> 500 <= hi ->
  foldWL (shiftStack base fc0 s) = shiftStack base fc0 (foldWL s) /\
  GoodS (lo + 1) hi (foldWL s).
Proof.
  intros Hb Hlo Hhi.
  destruct s as [|z0 a0 k0 [|z1 a1 k1 [|z2 a2 k2 [|z3 a3 rb ts| | |]| | |]| | |]| | |];
    cbn [shiftStack foldWL];
    try (split; [reflexivity | eapply GoodS_mono; [| |exact Hb]; nlia]).
  cbv zeta.
  destruct (_ && _); [|split; [reflexivity | eapply GoodS_mono; [| |exact Hb]; nlia]].
  assert (Hbase : GoodS lo hi (if eq0 rb then ts else SBr 1 4 (rb - 1) ts)).
  { destruct (eq0 rb); exact Hb. }
  destruct (pushWL_shift base fc0 lo hi 0 (if eq0 rb then ts else SBr 1 4 (rb - 1) ts)
              Hbase ltac:(nlia) Hhi) as [Hpw HpwG].
  assert (Hshb : (if eq0 rb then shiftStack base fc0 ts else SBr 1 4 (rb - 1) (shiftStack base fc0 ts)) =
                 shiftStack base fc0 (if eq0 rb then ts else SBr 1 4 (rb - 1) ts)).
  { destruct (eq0 rb); reflexivity. }
  rewrite Hshb, Hpw.
  destruct (eq0 (k0 - 1));
    (split; [reflexivity | eapply GoodS_mono; [| |exact HpwG]; nlia]).
Qed.

Lemma AllSmall_foldWL lo s :
  AllSmall lo s -> AllSmall (lo + 1) (foldWL s).
Proof.
  intros H.
  destruct s as [|z0 a0 k0 [|z1 a1 k1 [|z2 a2 k2 [|z3 a3 rb ts| | |]| | |]| | |]| | |];
    cbn [foldWL]; try (eapply AllSmall_mono; [|exact H]; nlia).
  cbv zeta. destruct (_ && _); [|eapply AllSmall_mono; [|exact H]; nlia].
  assert (Hbase : AllSmall lo (if eq0 rb then ts else SBr 1 4 (rb - 1) ts)).
  { destruct (eq0 rb); exact H. }
  pose proof (AllSmall_pushWL lo 0 _ Hbase) as Hpw.
  destruct (eq0 (k0 - 1)); (eapply AllSmall_mono; [|exact Hpw]; nlia).
Qed.

Lemma foldWR_shift base fc0 lo hi s :
  GoodS lo hi s -> lo + 1 < 500 -> 500 <= hi ->
  foldWR (shiftStack base fc0 s) = shiftStack base fc0 (foldWR s) /\
  GoodS (lo + 1) hi (foldWR s).
Proof.
  intros Hb Hlo Hhi.
  destruct s as [|z0 a0 rt [|z1 a1 k1 [|z2 a2 k2 [|z3 a3 rb ts| | |]| | |]| | |]| | |];
    cbn [shiftStack foldWR];
    try (split; [reflexivity | eapply GoodS_mono; [| |exact Hb]; nlia]).
  cbv zeta.
  destruct (_ && _); [|split; [reflexivity | eapply GoodS_mono; [| |exact Hb]; nlia]].
  assert (Hbase : GoodS lo hi (if eq0 rb then ts else SBr 0 0 (rb - 1) ts)).
  { destruct (eq0 rb); exact Hb. }
  destruct (pushWR_shift base fc0 lo hi 0 (if eq0 rb then ts else SBr 0 0 (rb - 1) ts)
              Hbase ltac:(nlia) Hhi) as [Hpw HpwG].
  assert (Hshb : (if eq0 rb then shiftStack base fc0 ts else SBr 0 0 (rb - 1) (shiftStack base fc0 ts)) =
                 shiftStack base fc0 (if eq0 rb then ts else SBr 0 0 (rb - 1) ts)).
  { destruct (eq0 rb); reflexivity. }
  rewrite Hshb, Hpw.
  destruct (eq0 rt);
    (split; [reflexivity | eapply GoodS_mono; [| |exact HpwG]; nlia]).
Qed.

Lemma AllSmall_foldWR lo s :
  AllSmall lo s -> AllSmall (lo + 1) (foldWR s).
Proof.
  intros H.
  destruct s as [|z0 a0 rt [|z1 a1 k1 [|z2 a2 k2 [|z3 a3 rb ts| | |]| | |]| | |]| | |];
    cbn [foldWR]; try (eapply AllSmall_mono; [|exact H]; nlia).
  cbv zeta. destruct (_ && _); [|eapply AllSmall_mono; [|exact H]; nlia].
  assert (Hbase : AllSmall lo (if eq0 rb then ts else SBr 0 0 (rb - 1) ts)).
  { destruct (eq0 rb); exact H. }
  pose proof (AllSmall_pushWR lo 0 _ Hbase) as Hpw.
  destruct (eq0 rt); (eapply AllSmall_mono; [|exact Hpw]; nlia).
Qed.

Lemma pushBrL_shift base fc0 lo hi z a km s :
  GoodS lo hi s -> lo + 1 < 500 -> 500 <= hi ->
  pushBrL z a km (shiftStack base fc0 s) = shiftStack base fc0 (pushBrL z a km s) /\
  GoodS (lo + 1) hi (pushBrL z a km s).
Proof.
  intros Hb Hlo Hhi. unfold pushBrL. rewrite coalBr_shift.
  destruct (eq1 z && eq1 a).
  - apply foldWL_shift; [apply GoodS_coalBr, Hb | exact Hlo | exact Hhi].
  - split; [reflexivity | eapply GoodS_mono; [| |apply GoodS_coalBr, Hb]; nlia].
Qed.

Lemma AllSmall_pushBrL lo z a km s :
  AllSmall lo s -> AllSmall (lo + 1) (pushBrL z a km s).
Proof.
  intros H. unfold pushBrL. destruct (eq1 z && eq1 a).
  - apply AllSmall_foldWL, AllSmall_coalBr, H.
  - eapply AllSmall_mono; [|apply AllSmall_coalBr, H]; nlia.
Qed.

Lemma pushBrR_shift base fc0 lo hi z a km s :
  GoodS lo hi s -> lo + 1 < 500 -> 500 <= hi ->
  pushBrR z a km (shiftStack base fc0 s) = shiftStack base fc0 (pushBrR z a km s) /\
  GoodS (lo + 1) hi (pushBrR z a km s).
Proof.
  intros Hb Hlo Hhi. unfold pushBrR. rewrite coalBr_shift.
  destruct (eq2 z && eq3 a).
  - apply foldWR_shift; [apply GoodS_coalBr, Hb | exact Hlo | exact Hhi].
  - split; [reflexivity | eapply GoodS_mono; [| |apply GoodS_coalBr, Hb]; nlia].
Qed.

Lemma AllSmall_pushBrR lo z a km s :
  AllSmall lo s -> AllSmall (lo + 1) (pushBrR z a km s).
Proof.
  intros H. unfold pushBrR. destruct (eq2 z && eq3 a).
  - apply AllSmall_foldWR, AllSmall_coalBr, H.
  - eapply AllSmall_mono; [|apply AllSmall_coalBr, H]; nlia.
Qed.

Lemma push11L_shift base fc0 lo hi n s :
  GoodS lo hi s -> lo + 1 < 500 -> 500 <= hi ->
  push11L n (shiftStack base fc0 s) = shiftStack base fc0 (push11L n s) /\
  GoodS (lo + 1) hi (push11L n s).
Proof.
  intros Hb Hlo Hhi. unfold push11L. destruct (eq0 n).
  - split; [reflexivity | eapply GoodS_mono; [| |exact Hb]; nlia].
  - apply pushBrL_shift; assumption.
Qed.

Lemma pushBrLOpt_shift base fc0 lo hi z a k s :
  GoodS lo hi s -> lo + 1 < 500 -> 500 <= hi ->
  pushBrLOpt z a k (shiftStack base fc0 s) = shiftStack base fc0 (pushBrLOpt z a k s) /\
  GoodS (lo + 1) hi (pushBrLOpt z a k s).
Proof.
  intros Hb Hlo Hhi. unfold pushBrLOpt. destruct (eq0 k).
  - split; [reflexivity | eapply GoodS_mono; [| |exact Hb]; nlia].
  - apply pushBrL_shift; assumption.
Qed.

Lemma pushBrROpt_shift base fc0 lo hi z a k s :
  GoodS lo hi s -> lo + 1 < 500 -> 500 <= hi ->
  pushBrROpt z a k (shiftStack base fc0 s) = shiftStack base fc0 (pushBrROpt z a k s) /\
  GoodS (lo + 1) hi (pushBrROpt z a k s).
Proof.
  intros Hb Hlo Hhi. unfold pushBrROpt. destruct (eq0 k).
  - split; [reflexivity | eapply GoodS_mono; [| |exact Hb]; nlia].
  - apply pushBrR_shift; assumption.
Qed.

Lemma AllSmall_pushBrROpt lo z a k s :
  AllSmall lo s -> AllSmall (lo + 1) (pushBrROpt z a k s).
Proof.
  intros H. unfold pushBrROpt. destruct (eq0 k).
  - eapply AllSmall_mono; [|exact H]; nlia.
  - apply AllSmall_pushBrR, H.
Qed.

Lemma unfoldWLRest_shift base fc0 lo hi km ts :
  GoodS lo hi (SWL km ts) -> lo < 500 -> 501 <= hi ->
  unfoldWLRest (shiftK base km) (shiftStack base fc0 ts) = shiftStack base fc0 (unfoldWLRest km ts) /\
  GoodS lo (hi - 1) (unfoldWLRest km ts).
Proof.
  intros [Hk Hbt] Hlo Hhi. unfold unfoldWLRest.
  destruct Hk as [Hklo | [Hkhi Hwt]].
  - rewrite shiftK_of_lt by nlia.
    destruct (eq0_spec km) as [->|Hkm0].
    + cbn [shiftStack GoodS]. rewrite coal14_shift.
      split; [reflexivity | apply GoodS_coal14; eapply GoodS_mono; [| |exact Hbt]; nlia].
    + cbn [shiftStack GoodS]. rewrite shiftK_of_lt by nlia.
      split; [reflexivity | split; [left; nlia | eapply GoodS_mono; [| |exact Hbt]; nlia]].
  - rewrite shiftK_of_ge by nlia.
    destruct (eq0_spec (km + base)) as [H0|H0]; [nlia|].
    destruct (eq0_spec km) as [H1|H1]; [nlia|].
    cbn [shiftStack GoodS]. rewrite shiftK_of_ge by nlia.
    split; [replace (km + base - 1) with (km - 1 + base) by nlia; reflexivity
           | split; [right; split; [nlia | exact Hwt] | eapply GoodS_mono; [| |exact Hbt]; nlia]].
Qed.

Lemma popBr1_shift base fc0
    (Hfc0 : FChainOK fc0) (Hc0 : fcCOut fc0 = 141)
    (Ha0 : fcTopAr fc0 = 5) (Hr0 : fcTopRm1 fc0 = 7)
    lo hi s (Hok : StackOK s) (Hb : GoodS lo hi s) (Hlo : lo < 500) (Hhi : 501 <= hi)
    (Hfc : forall fc, s = SFCR fc -> deepRefFC fc = true) :
  popBr1 (shiftStack base fc0 s) = shiftPop base fc0 (popBr1 s) /\
  (forall z a t, popBr1 s = PopOk z a t -> GoodS lo (hi - 1) t).
Proof.
  destruct s as [|z a k t|km t|km t|fc]; cbn [StackOK GoodS shiftStack] in *.
  - split; [reflexivity | intros z a t H; discriminate].
  - cbn [popBr1]. destruct (eq0 k);
      (split; [reflexivity | intros z' a' t' H; inversion H; subst; eapply GoodS_mono; [| |exact Hb]; nlia]).
  - destruct Hb as [[Hklo | [Hkhi Hwt]] Hbt].
    + rewrite shiftK_of_lt by nlia. cbn [popBr1].
      destruct (eq0_spec km) as [->|Hkm0].
      * cbn [shiftPop shiftStack]. rewrite coal14_shift.
        split; [reflexivity | intros z' a' t' H; inversion H; subst;
          cbn [GoodS]; apply GoodS_coal14; eapply GoodS_mono; [| |exact Hbt]; nlia].
      * cbn [shiftPop shiftStack]. rewrite shiftK_of_lt by nlia.
        split; [reflexivity | intros z' a' t' H; inversion H; subst;
          cbn [GoodS]; split; [left; nlia | eapply GoodS_mono; [| |exact Hbt]; nlia]].
    + rewrite shiftK_of_ge by nlia. cbn [popBr1].
      destruct (eq0_spec (km + base)) as [H0|H0]; [nlia|].
      destruct (eq0_spec km) as [H1|H1]; [nlia|].
      cbn [shiftPop shiftStack]. rewrite shiftK_of_ge by nlia.
      split; [replace (km + base - 1) with (km - 1 + base) by nlia; reflexivity | intros z' a' t' H; inversion H; subst;
        cbn [GoodS]; split; [right; split; [nlia | exact Hwt] | eapply GoodS_mono; [| |exact Hbt]; nlia]].
  - destruct Hb as [[Hklo | Hkhi] Hbt].
    + rewrite shiftK_of_lt by nlia. cbn [popBr1].
      destruct (eq0_spec km) as [->|Hkm0].
      * cbn [shiftPop shiftStack]. rewrite coal00_shift.
        split; [reflexivity | intros z' a' t' H; inversion H; subst;
          cbn [GoodS]; apply GoodS_coal00; eapply GoodS_mono; [| |exact Hbt]; nlia].
      * cbn [shiftPop shiftStack]. rewrite shiftK_of_lt by nlia.
        split; [reflexivity | intros z' a' t' H; inversion H; subst;
          cbn [GoodS]; split; [left; nlia | eapply GoodS_mono; [| |exact Hbt]; nlia]].
    + rewrite shiftK_of_ge by nlia. cbn [popBr1].
      destruct (eq0_spec (km + base)) as [H0|H0]; [nlia|].
      destruct (eq0_spec km) as [H1|H1]; [nlia|].
      cbn [shiftPop shiftStack]. rewrite shiftK_of_ge by nlia.
      split; [replace (km + base - 1) with (km - 1 + base) by nlia; reflexivity | intros z' a' t' H; inversion H; subst;
        cbn [GoodS]; split; [right; nlia | eapply GoodS_mono; [| |exact Hbt]; nlia]].
  - specialize (Hfc fc eq_refl).
    destruct fc as [|m c prev|m c prev].
    + discriminate Hfc.
    + destruct prev as [|pm pc pp|pm pc pp]; [discriminate Hfc | |];
        cbn [deepRefFC] in Hfc; destruct Hok as [Hokp _];
        destruct (shiftFC_props fc0 Hfc0 Hc0 Ha0 Hr0 _ Hokp Hfc) as [_ [_ [IHa _]]];
        rewrite shiftFC_g2_ne by discriminate; cbn [fcPush2 popBr1]; rewrite IHa;
        (destruct (eq0 m); [|destruct (eq1 m)]);
        (split; [reflexivity | intros z' a' t' H; inversion H; subst; exact I]).
    + cbn [deepRefFC] in Hfc. destruct Hok as [Hokp _].
      destruct (shiftFC_props fc0 Hfc0 Hc0 Ha0 Hr0 prev Hokp Hfc) as [_ [_ [IHa _]]].
      cbn [shiftFC fcPush4 popBr1]. cbv zeta. rewrite IHa.
      destruct (eq0 (m - 2)); [|destruct (eq1 (m - 2))];
        (split; [reflexivity | intros z' a' t' H; inversion H; subst; exact I]).
Qed.

Lemma AllSmall_popBr1 lo s z a t :
  AllSmall lo s -> popBr1 s = PopOk z a t -> AllSmall lo t.
Proof.
  destruct s as [|z' a' k' r|k' r|k' r|fc]; cbn [AllSmall popBr1]; intros Hs Hp.
  - discriminate Hp.
  - destruct (eq0 k'); inversion Hp; subst; exact Hs.
  - destruct Hs as [Hk Hr]. destruct (eq0_spec k') as [->|Hk0]; inversion Hp; subst; cbn [AllSmall].
    + apply AllSmall_coal14, Hr.
    + split; [nlia | exact Hr].
  - destruct Hs as [Hk Hr]. destruct (eq0_spec k') as [->|Hk0]; inversion Hp; subst; cbn [AllSmall].
    + apply AllSmall_coal00, Hr.
    + split; [nlia | exact Hr].
  - destruct fc as [|m c prev|m c prev].
    + inversion Hp; subst; exact I.
    + destruct (eq0 m); [|destruct (eq1 m)]; inversion Hp; subst; exact I.
    + cbv zeta in Hp. destruct (eq0 (m - 2)); [|destruct (eq1 (m - 2))]; inversion Hp; subst; exact I.
Qed.

Lemma popRun11L_shift base fc0 lo hi :
  forall s acc, GoodS lo hi s -> lo < 500 -> 501 <= hi ->
    (popRun11L (shiftStack base fc0 s) acc).(r11_cnt) = (popRun11L s acc).(r11_cnt) /\
    (popRun11L (shiftStack base fc0 s) acc).(r11_tl) = shiftStack base fc0 (popRun11L s acc).(r11_tl) /\
    GoodS lo (hi - 1) (popRun11L s acc).(r11_tl).
Proof.
  induction s as [|z a k ts IH|km ts _|km ts _|fc]; intros acc Hb Hlo Hhi;
    cbn [shiftStack popRun11L r11_cnt r11_tl].
  - repeat split.
  - cbn [GoodS] in Hb. destruct (eq1 z && eq1 a).
    + apply IH; assumption.
    + repeat split; cbn [GoodS]; eapply GoodS_mono; [| |exact Hb]; nlia.
  - cbn [GoodS] in Hb. destruct Hb as [[Hklo | [Hkhi Hwt]] Hbt].
    + rewrite shiftK_of_lt by nlia.
      destruct (eq0_spec km) as [->|Hkm0]; cbn [r11_cnt r11_tl shiftStack GoodS].
      * rewrite coal14_shift.
        repeat split; apply GoodS_coal14; eapply GoodS_mono; [| |exact Hbt]; nlia.
      * rewrite shiftK_of_lt by nlia.
        repeat split; [left; nlia | eapply GoodS_mono; [| |exact Hbt]; nlia].
    + rewrite shiftK_of_ge by nlia.
      destruct (eq0_spec (km + base)) as [H0|H0]; [nlia|].
      destruct (eq0_spec km) as [H1|H1]; [nlia|].
      cbn [r11_cnt r11_tl shiftStack GoodS]. rewrite shiftK_of_ge by nlia.
      repeat split; [replace (km + base - 1) with (km - 1 + base) by nlia; reflexivity | right; split; [nlia | exact Hwt] | eapply GoodS_mono; [| |exact Hbt]; nlia].
  - split; [reflexivity | split; [reflexivity | eapply GoodS_mono; [| |exact Hb]; nlia]].
  - repeat split.
Qed.

Lemma addCarry1Dig2_shift base fc0 lo hi z1 a1 m s :
  GoodS lo hi s ->
  (addCarry1Dig2 z1 a1 m (shiftStack base fc0 s)).(c1_ok) = (addCarry1Dig2 z1 a1 m s).(c1_ok) /\
  (addCarry1Dig2 z1 a1 m (shiftStack base fc0 s)).(c1_mOut) = (addCarry1Dig2 z1 a1 m s).(c1_mOut) /\
  (addCarry1Dig2 z1 a1 m (shiftStack base fc0 s)).(c1_tl) = shiftStack base fc0 (addCarry1Dig2 z1 a1 m s).(c1_tl) /\
  GoodS lo hi (addCarry1Dig2 z1 a1 m s).(c1_tl).
Proof.
  intros Hb. destruct s as [|z2 a2 k2 tl2| | |]; cbn [shiftStack addCarry1Dig2 GoodS] in *;
    try now repeat split.
  repeat match goal with
  | |- context [if ?b then _ else _] => destruct b
  end;
    cbn [c1_ok c1_mOut c1_tl];
    rewrite ?decTok_shift, ?pushDig4_shift, ?pushDig8_shift;
    repeat split;
    try exact I;
    try (apply GoodS_pushDig4, GoodS_decTok, Hb);
    try (apply GoodS_pushDig8, GoodS_decTok, Hb).
Qed.

Lemma addCarry1Go_shift base fc0 lo hi :
  forall s atDig m, GoodS lo hi s -> lo < 500 -> 501 <= hi ->
    (addCarry1Go (shiftStack base fc0 s) atDig m).(c1_ok) = (addCarry1Go s atDig m).(c1_ok) /\
    (addCarry1Go (shiftStack base fc0 s) atDig m).(c1_mOut) = (addCarry1Go s atDig m).(c1_mOut) /\
    (addCarry1Go (shiftStack base fc0 s) atDig m).(c1_tl) = shiftStack base fc0 (addCarry1Go s atDig m).(c1_tl) /\
    GoodS lo (hi - 1) (addCarry1Go s atDig m).(c1_tl).
Proof.
  induction s as [|z a k ts IH|km ts _|km ts _|fc]; intros atDig m Hb Hlo Hhi;
    cbn [shiftStack addCarry1Go];
    try now repeat split.
  - cbn [GoodS] in Hb. destruct (negb atDig && eq1 z && eq1 a).
    { apply IH; assumption. }
    destruct (eq4 z && eq1 a);
      [cbn [c1_ok c1_mOut c1_tl]; rewrite decTok_shift, pushDig2_shift;
       repeat split; apply GoodS_pushDig2, GoodS_decTok; eapply GoodS_mono; [| |exact Hb]; nlia|].
    destruct (eq7 z && eq1 a);
      [cbn [c1_ok c1_mOut c1_tl]; rewrite decTok_shift, pushDig4_shift;
       repeat split; apply GoodS_pushDig4, GoodS_decTok; eapply GoodS_mono; [| |exact Hb]; nlia|].
    destruct (eq4 z && eq4 a);
      [cbn [c1_ok c1_mOut c1_tl]; rewrite decTok_shift, pushDig4_shift;
       repeat split; apply GoodS_pushDig4, GoodS_decTok; eapply GoodS_mono; [| |exact Hb]; nlia|].
    destruct ((z =? 10) && eq1 a);
      [cbn [c1_ok c1_mOut c1_tl]; rewrite decTok_shift, pushDig8_shift;
       repeat split; apply GoodS_pushDig8, GoodS_decTok; eapply GoodS_mono; [| |exact Hb]; nlia|].
    destruct (eq7 z && eq4 a);
      [cbn [c1_ok c1_mOut c1_tl]; rewrite decTok_shift, pushDig8_shift;
       repeat split; apply GoodS_pushDig8, GoodS_decTok; eapply GoodS_mono; [| |exact Hb]; nlia|].
    destruct (eq4 z && eq7 a);
      [cbn [c1_ok c1_mOut c1_tl]; rewrite decTok_shift, pushDig8_shift;
       repeat split; apply GoodS_pushDig8, GoodS_decTok; eapply GoodS_mono; [| |exact Hb]; nlia|].
    destruct (eq0 k && ((eq1 z && eq2 a) || (eq4 z && eq2 a) || (eq1 z && eq5 a))).
    { destruct (addCarry1Dig2_shift base fc0 lo hi z a m ts Hb) as [H1 [H2 [H3 H4]]].
      repeat split; try assumption. eapply GoodS_mono; [| |exact H4]; nlia. }
    destruct (eq1 z && eq4 a); [|destruct (eq1 z && eq7 a); [|destruct (eq1 z && (a =? 10)); [|repeat split; exact I]]].
    all: pose proof (IH false 0 Hb Hlo Hhi) as Hih;
      destruct (addCarry1Go ts false 0) as [ok1 m1 tl1] eqn:Ha1;
      destruct (addCarry1Go (shiftStack base fc0 ts) false 0) as [ok2 m2 tl2] eqn:Ha2;
      cbn [c1_ok c1_mOut c1_tl] in Hih;
      destruct Hih as [-> [-> [-> Hgd]]];
      destruct ok1; cbn [c1_ok c1_mOut c1_tl];
      [rewrite push11Count_shift, coalBr_shift; repeat split; apply GoodS_coalBr, GoodS_push11Count, Hgd
      |repeat split; exact I].
  - destruct atDig; [repeat split; exact I|].
    destruct (unfoldWLRest_shift base fc0 lo hi km ts Hb Hlo Hhi) as [Hu HuG].
    cbn [c1_ok c1_mOut c1_tl]. rewrite Hu, pushDig2_shift.
    repeat split; apply GoodS_pushDig2, HuG.
Qed.

Lemma addCarry1_shift base fc0 lo hi s :
  GoodS lo hi s -> lo < 500 -> 501 <= hi ->
  (addCarry1 (shiftStack base fc0 s)).(cr_used) = (addCarry1 s).(cr_used) /\
  (addCarry1 (shiftStack base fc0 s)).(cr_tl) = shiftStack base fc0 (addCarry1 s).(cr_tl) /\
  GoodS lo (hi - 1) (addCarry1 s).(cr_tl).
Proof.
  intros Hb Hlo Hhi.
  pose proof (addCarry1Go_shift base fc0 lo hi s true 0 Hb Hlo Hhi) as H.
  unfold addCarry1.
  destruct (addCarry1Go s true 0) as [ok1 m1 tl1] eqn:H1.
  destruct (addCarry1Go (shiftStack base fc0 s) true 0) as [ok2 m2 tl2] eqn:H2.
  cbn [c1_ok c1_mOut c1_tl] in H. destruct H as [-> [-> [-> Hgd]]].
  destruct ok1; cbn [cr_used cr_tl];
    [repeat split; exact Hgd | repeat split; eapply GoodS_mono; [| |exact Hb]; nlia].
Qed.

Lemma addCarryBits_shift base fc0 :
  forall b skip c K lo hi ts,
    GoodS lo hi ts -> lo < 500 -> 500 + 2 * bitsLen b + 1 <= hi ->
    (addCarryBits b skip c K (shiftStack base fc0 ts)).(cr_used) = (addCarryBits b skip c K ts).(cr_used) /\
    (addCarryBits b skip c K (shiftStack base fc0 ts)).(cr_tl) = shiftStack base fc0 (addCarryBits b skip c K ts).(cr_tl) /\
    GoodS lo (hi - (2 * bitsLen b + 1)) (addCarryBits b skip c K ts).(cr_tl).
Proof.
  induction b as [|b0 bt IH]; intros skip c K lo hi ts Hb Hlo Hhi;
    cbn [addCarryBits bitsLen] in *.
  - destruct (eq0 c); cbn [cr_used cr_tl].
    + cbn [cr_used cr_tl]; repeat split; eapply GoodS_mono; [| |exact Hb]; nlia.
    + destruct (addCarry1_shift base fc0 lo hi ts Hb Hlo ltac:(nlia)) as [H1 [H2 H3]].
      repeat split; try assumption; try (eapply GoodS_mono; [| |exact H3]; nlia).
  - destruct (eq0 skip); [|
      destruct (eq1 skip); [|
        destruct (eq2 skip); [|
          destruct (eq3 skip)]]].
    + destruct (eq0 K); [cbn [cr_used cr_tl]; repeat split; eapply GoodS_mono; [| |exact Hb]; nlia|].
      destruct (eq1 K).
      { destruct (addCarry1_shift base fc0 lo hi ts Hb Hlo ltac:(nlia)) as [H1 [H2 H3]].
        repeat split; try assumption; try (eapply GoodS_mono; [| |exact H3]; nlia). }
      destruct ts as [|z a k tl| | |];
        cbn [shiftStack cr_used cr_tl];
        try now (split; [reflexivity | split; [reflexivity | eapply GoodS_mono; [| |exact Hb]; nlia]]).
      cbn [GoodS] in Hb.
      (* Branch 1: radix 2 *)
      destruct ((eq4 z && eq1 a) || (eq1 z && eq4 a)).
      { cbv zeta. rewrite decTok_shift.
        assert (Htail : GoodS lo hi (decTok z a k tl)) by (apply GoodS_decTok, Hb).
        pose proof (popRun11L_shift base fc0 lo hi (decTok z a k tl) 0 Htail Hlo ltac:(nlia)) as Hp.
        destruct (popRun11L (decTok z a k tl) 0) as [m1 ptl1] eqn:Hp1.
        destruct (popRun11L (shiftStack base fc0 (decTok z a k tl)) 0) as [m2 ptl2] eqn:Hp2.
        cbn [r11_cnt r11_tl] in Hp. destruct Hp as [-> [-> Hptl]].
        set (st := if eq4 z then 0 else 1).
        pose proof (IH 0 ((st + bitToN b0 + c) / 2) ((st + K) / 2) lo (hi - 1) ptl1 Hptl Hlo ltac:(nlia)) as Hih.
        destruct (addCarryBits bt 0 ((st + bitToN b0 + c) / 2) ((st + K) / 2) ptl1) as [u1 rtl1] eqn:Hr1.
        destruct (addCarryBits bt 0 ((st + bitToN b0 + c) / 2) ((st + K) / 2) (shiftStack base fc0 ptl1)) as [u2 rtl2] eqn:Hr2.
        cbn [cr_used cr_tl] in Hih. destruct Hih as [-> [-> Hrtl]].
        destruct u1 as [|cp]; cbn [cr_used cr_tl].
        - destruct (eq0 st); cbn [cr_used cr_tl].
          + rewrite pushDig2_shift.
            repeat split; eapply GoodS_mono; [| |apply GoodS_pushDig2, Htail]; nlia.
          + cbn [cr_used cr_tl]; repeat split; eapply GoodS_mono; [| |exact Hb]; nlia.
        - rewrite push11Count_shift, pushDig2_shift.
          repeat split; eapply GoodS_mono; [| |apply GoodS_pushDig2, GoodS_push11Count, Hrtl]; nlia. }
      (* Branch 2: radix 4 *)
      destruct ((eq7 z && eq1 a) || (eq4 z && eq4 a) || (eq1 z && eq7 a)).
      { cbv zeta. rewrite decTok_shift.
        assert (Htail : GoodS lo hi (decTok z a k tl)) by (apply GoodS_decTok, Hb).
        set (st := if eq7 z then 0 else if eq4 z then 2 else 3).
        destruct (eq0 ((st + K) / 4)); cbn [cr_used cr_tl].
        - rewrite pushDig4_shift.
          repeat split; eapply GoodS_mono; [| |apply GoodS_pushDig4, Htail]; nlia.
        - pose proof (popRun11L_shift base fc0 lo hi (decTok z a k tl) 0 Htail Hlo ltac:(nlia)) as Hp.
          destruct (popRun11L (decTok z a k tl) 0) as [m1 ptl1] eqn:Hp1.
          destruct (popRun11L (shiftStack base fc0 (decTok z a k tl)) 0) as [m2 ptl2] eqn:Hp2.
          cbn [r11_cnt r11_tl] in Hp. destruct Hp as [-> [-> Hptl]].
          pose proof (IH 1 (st + bitToN b0 + c) ((st + K) / 4) lo (hi - 1) ptl1 Hptl Hlo ltac:(nlia)) as Hih.
          destruct (addCarryBits bt 1 (st + bitToN b0 + c) ((st + K) / 4) ptl1) as [u1 rtl1] eqn:Hr1.
          destruct (addCarryBits bt 1 (st + bitToN b0 + c) ((st + K) / 4) (shiftStack base fc0 ptl1)) as [u2 rtl2] eqn:Hr2.
          cbn [cr_used cr_tl] in Hih. destruct Hih as [-> [-> Hrtl]].
          destruct u1 as [|cp]; cbn [cr_used cr_tl].
          + destruct (eq3 st); cbn [cr_used cr_tl].
            * repeat split; eapply GoodS_mono; [| |exact Hb]; nlia.
            * rewrite pushDig4_shift.
              repeat split; eapply GoodS_mono; [| |apply GoodS_pushDig4, Htail]; nlia.
          + rewrite push11Count_shift, pushDig4_shift.
            repeat split; eapply GoodS_mono; [| |apply GoodS_pushDig4, GoodS_push11Count, Hrtl]; nlia. }
      (* Branch 3: radix 8 *)
      destruct (((z =? 10) && eq1 a) || (eq7 z && eq4 a) || (eq4 z && eq7 a) || (eq1 z && (a =? 10))).
      { cbv zeta. rewrite decTok_shift.
        assert (Htail : GoodS lo hi (decTok z a k tl)) by (apply GoodS_decTok, Hb).
        set (st := if (z =? 10) then 0 else if eq7 z then 4 else if eq4 z then 6 else 7).
        destruct (eq0 ((st + K) / 8)); cbn [cr_used cr_tl].
        - rewrite pushDig8_shift.
          repeat split; eapply GoodS_mono; [| |apply GoodS_pushDig8, Htail]; nlia.
        - pose proof (popRun11L_shift base fc0 lo hi (decTok z a k tl) 0 Htail Hlo ltac:(nlia)) as Hp.
          destruct (popRun11L (decTok z a k tl) 0) as [m1 ptl1] eqn:Hp1.
          destruct (popRun11L (shiftStack base fc0 (decTok z a k tl)) 0) as [m2 ptl2] eqn:Hp2.
          cbn [r11_cnt r11_tl] in Hp. destruct Hp as [-> [-> Hptl]].
          pose proof (IH 2 (st + bitToN b0 + c) ((st + K) / 8) lo (hi - 1) ptl1 Hptl Hlo ltac:(nlia)) as Hih.
          destruct (addCarryBits bt 2 (st + bitToN b0 + c) ((st + K) / 8) ptl1) as [u1 rtl1] eqn:Hr1.
          destruct (addCarryBits bt 2 (st + bitToN b0 + c) ((st + K) / 8) (shiftStack base fc0 ptl1)) as [u2 rtl2] eqn:Hr2.
          cbn [cr_used cr_tl] in Hih. destruct Hih as [-> [-> Hrtl]].
          destruct u1 as [|cp]; cbn [cr_used cr_tl].
          + destruct (eq7 st); cbn [cr_used cr_tl].
            * repeat split; eapply GoodS_mono; [| |exact Hb]; nlia.
            * rewrite pushDig8_shift.
              repeat split; eapply GoodS_mono; [| |apply GoodS_pushDig8, Htail]; nlia.
          + rewrite push11Count_shift, pushDig8_shift.
            repeat split; eapply GoodS_mono; [| |apply GoodS_pushDig8, GoodS_push11Count, Hrtl]; nlia. }
      (* Branch 4: two-token digits *)
      destruct (eq0 k && ((eq1 z && eq2 a) || (eq4 z && eq2 a) || (eq1 z && eq5 a)));
        [|cbn [cr_used cr_tl]; repeat split; eapply GoodS_mono; [| |exact Hb]; nlia].
      assert (Hsb : GoodS lo hi (SBr z a k tl)) by exact Hb.
      destruct tl as [|z2 a2 k2 tl2| | |];
        cbn [shiftStack cr_used cr_tl];
        try now (split; [reflexivity | split; [reflexivity | eapply GoodS_mono; [| |exact Hsb]; nlia]]).
      cbn [GoodS] in Hb.
      destruct (eq1 z && eq2 a && eq2 z2 && eq1 a2).
      { cbv zeta. rewrite decTok_shift.
        assert (Htail : GoodS lo hi (decTok 2 1 k2 tl2)) by (apply GoodS_decTok, Hb).
        destruct (eq0 ((1 + K) / 4)); cbn [cr_used cr_tl].
        - rewrite pushDig4_shift.
          repeat split; eapply GoodS_mono; [| |apply GoodS_pushDig4, Htail]; nlia.
        - pose proof (popRun11L_shift base fc0 lo hi (decTok 2 1 k2 tl2) 0 Htail Hlo ltac:(nlia)) as Hp.
          destruct (popRun11L (decTok 2 1 k2 tl2) 0) as [m1 ptl1] eqn:Hp1.
          destruct (popRun11L (shiftStack base fc0 (decTok 2 1 k2 tl2)) 0) as [m2 ptl2] eqn:Hp2.
          cbn [r11_cnt r11_tl] in Hp. destruct Hp as [-> [-> Hptl]].
          pose proof (IH 1 (1 + bitToN b0 + c) ((1 + K) / 4) lo (hi - 1) ptl1 Hptl Hlo ltac:(nlia)) as Hih.
          destruct (addCarryBits bt 1 (1 + bitToN b0 + c) ((1 + K) / 4) ptl1) as [u1 rtl1] eqn:Hr1.
          destruct (addCarryBits bt 1 (1 + bitToN b0 + c) ((1 + K) / 4) (shiftStack base fc0 ptl1)) as [u2 rtl2] eqn:Hr2.
          cbn [cr_used cr_tl] in Hih. destruct Hih as [-> [-> Hrtl]].
          destruct u1 as [|cp]; cbn [cr_used cr_tl].
          + rewrite pushDig4_shift.
            repeat split; eapply GoodS_mono; [| |apply GoodS_pushDig4, Htail]; nlia.
          + rewrite push11Count_shift, pushDig4_shift.
            repeat split; eapply GoodS_mono; [| |apply GoodS_pushDig4, GoodS_push11Count, Hrtl]; nlia. }
      destruct ((eq1 z && eq2 a && ((eq5 z2 && eq1 a2) || (eq2 z2 && eq4 a2))) ||
                (eq4 z && eq2 a && eq2 z2 && eq1 a2) ||
                (eq1 z && eq5 a && eq2 z2 && eq1 a2));
        [|cbn [cr_used cr_tl]; split; [reflexivity | split; [reflexivity | eapply GoodS_mono; [| |exact Hsb]; nlia]]].
      cbv zeta. rewrite decTok_shift.
      assert (Htail : GoodS lo hi (decTok z2 a2 k2 tl2)) by (apply GoodS_decTok, Hb).
      set (st := if eq1 z && eq2 a && eq5 z2 then 1
                 else if eq4 z then 2 else if eq1 z && eq5 a then 3 else 5).
      destruct (eq0 ((st + K) / 8)); cbn [cr_used cr_tl].
      * rewrite pushDig8_shift.
        repeat split; eapply GoodS_mono; [| |apply GoodS_pushDig8, Htail]; nlia.
      * pose proof (popRun11L_shift base fc0 lo hi (decTok z2 a2 k2 tl2) 0 Htail Hlo ltac:(nlia)) as Hp.
        destruct (popRun11L (decTok z2 a2 k2 tl2) 0) as [m1 ptl1] eqn:Hp1.
        destruct (popRun11L (shiftStack base fc0 (decTok z2 a2 k2 tl2)) 0) as [m2 ptl2] eqn:Hp2.
        cbn [r11_cnt r11_tl] in Hp. destruct Hp as [-> [-> Hptl]].
        pose proof (IH 2 (st + bitToN b0 + c) ((st + K) / 8) lo (hi - 1) ptl1 Hptl Hlo ltac:(nlia)) as Hih.
        destruct (addCarryBits bt 2 (st + bitToN b0 + c) ((st + K) / 8) ptl1) as [u1 rtl1] eqn:Hr1.
        destruct (addCarryBits bt 2 (st + bitToN b0 + c) ((st + K) / 8) (shiftStack base fc0 ptl1)) as [u2 rtl2] eqn:Hr2.
        cbn [cr_used cr_tl] in Hih. destruct Hih as [-> [-> Hrtl]].
        destruct u1 as [|cp]; cbn [cr_used cr_tl].
        -- rewrite pushDig8_shift.
           repeat split; eapply GoodS_mono; [| |apply GoodS_pushDig8, Htail]; nlia.
        -- rewrite push11Count_shift, pushDig8_shift.
           repeat split; eapply GoodS_mono; [| |apply GoodS_pushDig8, GoodS_push11Count, Hrtl]; nlia.
    + destruct (IH 0 ((c + 2 * bitToN b0) / 4) K lo hi ts Hb Hlo ltac:(nlia)) as [H1 [H2 H3]].
      repeat split; try assumption; try (eapply GoodS_mono; [| |exact H3]; nlia).
    + destruct (IH 3 (c + 2 * bitToN b0) K lo hi ts Hb Hlo ltac:(nlia)) as [H1 [H2 H3]].
      repeat split; try assumption; try (eapply GoodS_mono; [| |exact H3]; nlia).
    + destruct (IH 0 ((c + 4 * bitToN b0) / 8) K lo hi ts Hb Hlo ltac:(nlia)) as [H1 [H2 H3]].
      repeat split; try assumption; try (eapply GoodS_mono; [| |exact H3]; nlia).
    + cbn [cr_used cr_tl]; repeat split; eapply GoodS_mono; [| |exact Hb]; nlia.
Qed.

Lemma normWLLocal_shift base fc0 :
  forall s lo hi, GoodS lo hi s -> lo + stackLen s < 500 -> 500 <= hi ->
    normWLLocal (shiftStack base fc0 s) = shiftStack base fc0 (normWLLocal s) /\
    GoodS (lo + stackLen s) hi (normWLLocal s).
Proof.
  induction s as [|z a k t IH|km t _|km t _|fc]; intros lo hi Hb Hlo Hhi;
    cbn [shiftStack normWLLocal stackLen] in *;
    try (split; [reflexivity | eapply GoodS_mono; [| |exact Hb]; nlia]).
  cbn [GoodS] in Hb.
  destruct (IH lo hi Hb ltac:(nlia) Hhi) as [Hih1 Hih2].
  rewrite Hih1. destruct (eq1 z && eq1 a).
  - destruct (pushBrL_shift base fc0 (lo + stackLen t) hi 1 1 k (normWLLocal t)
                Hih2 ltac:(nlia) Hhi) as [Hp1 Hp2].
    split; [exact Hp1 | eapply GoodS_mono; [| |exact Hp2]; nlia].
  - rewrite coalBr_shift.
    split; [reflexivity | eapply GoodS_mono; [| |apply GoodS_coalBr, Hih2]; nlia].
Qed.

Lemma wallBaseSt1_shift base fc0 hi km :
  hi <= km -> 501 <= hi ->
  wallBaseSt1 (km + base) = shiftStack base fc0 (wallBaseSt1 km) /\
  GoodS 0 (hi - 1) (wallBaseSt1 km).
Proof.
  intros Hkm Hhi.
  assert (Hwt : isWallTail wallTail = true) by reflexivity.
  assert (Has : AllSmall 0 wallTail) by (apply AllSmall_of_isWallTail, Hwt).
  destruct (pushWLOpt_shift_big base fc0 0 hi km wallTail Has Hkm Hhi Hwt) as [Hp1 Hp2].
  change (shiftStack base fc0 wallTail) with wallTail in Hp1.
  unfold wallBaseSt1; cbn [shiftStack GoodS]. rewrite Hp1.
  split; [reflexivity | exact Hp2].
Qed.

(* ========================================================================== *)
(* Section 4: bitsLen & stackLen Bounds + addCarryWall Shift Commutation      *)
(* ========================================================================== *)

Lemma bitsLen_bitsOfPos_le p : bitsLen (bitsOfPos p) <= N.pos p.
Proof.
  induction p as [p IH|p IH|]; cbn [bitsOfPos bitsLen]; nlia.
Qed.

Lemma bitsLen_bitsOfN_le n : bitsLen (bitsOfN n) <= n + 1.
Proof.
  destruct n as [|p]; cbn [bitsOfN bitsLen]; [nlia|].
  pose proof (bitsLen_bitsOfPos_le p). nlia.
Qed.

Lemma bitsLen_bitsOfPos_pow p : forall k, N.pos p < 2 ^ k -> bitsLen (bitsOfPos p) <= k.
Proof.
  induction p as [p IH|p IH|]; intros k Hk; cbn [bitsOfPos bitsLen].
  - destruct (eq0_spec k) as [->|Hk0]; [cbn in Hk; nlia|].
    replace k with (N.succ (k - 1)) in Hk by nlia.
    rewrite N.pow_succ_r in Hk by nlia.
    assert (Hsub : N.pos p < 2 ^ (k - 1)) by nlia.
    specialize (IH (k - 1) Hsub). nlia.
  - destruct (eq0_spec k) as [->|Hk0]; [cbn in Hk; nlia|].
    replace k with (N.succ (k - 1)) in Hk by nlia.
    rewrite N.pow_succ_r in Hk by nlia.
    assert (Hsub : N.pos p < 2 ^ (k - 1)) by nlia.
    specialize (IH (k - 1) Hsub). nlia.
  - destruct (eq0_spec k) as [->|Hk0]; [cbn in Hk; nlia | nlia].
Qed.

Lemma bitsLen_bitsOfN_pow k n : n < 2 ^ k -> bitsLen (bitsOfN n) <= k.
Proof.
  destruct n as [|p]; cbn [bitsOfN bitsLen]; [intros; nlia | apply bitsLen_bitsOfPos_pow].
Qed.

Lemma stackLen_coalBr z a km s : stackLen (coalBr z a km s) <= stackLen s + 1.
Proof.
  destruct s; cbn [coalBr stackLen]; try nlia.
  destruct ((z =? z0) && (a =? a0)); cbn [stackLen]; nlia.
Qed.

Lemma stackLen_decTok z a k s : stackLen (decTok z a k s) <= stackLen s + 1.
Proof. unfold decTok. destruct (eq0 k); cbn [stackLen]; nlia. Qed.

Lemma stackLen_push11Count n s : stackLen (push11Count n s) <= stackLen s + 1.
Proof. unfold push11Count. destruct (eq0 n); [nlia | apply stackLen_coalBr]. Qed.

Lemma stackLen_pushDig2 st s : stackLen (pushDig2 st s) <= stackLen s + 1.
Proof. unfold pushDig2. destruct (eq0 st); apply stackLen_coalBr. Qed.

Lemma stackLen_pushDig4 st s : stackLen (pushDig4 st s) <= stackLen s + 2.
Proof.
  unfold pushDig4.
  destruct (eq0 st); [|destruct (eq1 st); [|destruct (eq2 st)]].
  - pose proof (stackLen_coalBr 7 1 0 s). nlia.
  - pose proof (stackLen_coalBr 1 2 0 (coalBr 2 1 0 s)). pose proof (stackLen_coalBr 2 1 0 s). nlia.
  - pose proof (stackLen_coalBr 4 4 0 s). nlia.
  - pose proof (stackLen_coalBr 1 7 0 s). nlia.
Qed.

Lemma stackLen_pushDig8 st s : stackLen (pushDig8 st s) <= stackLen s + 2.
Proof.
  unfold pushDig8.
  repeat match goal with |- context [if ?b then _ else _] => destruct b end;
    match goal with
    | |- stackLen (coalBr ?z1 ?a1 ?k1 (coalBr ?z2 ?a2 ?k2 ?t)) <= _ =>
        pose proof (stackLen_coalBr z1 a1 k1 (coalBr z2 a2 k2 t));
        pose proof (stackLen_coalBr z2 a2 k2 t); nlia
    | |- stackLen (coalBr ?z ?a ?k ?t) <= _ =>
        pose proof (stackLen_coalBr z a k t); nlia
    end.
Qed.

Lemma stackLen_coal14 s : stackLen (coal14 s) <= stackLen s + 1.
Proof.
  destruct s; cbn [coal14 stackLen]; try nlia.
  destruct (eq1 z && eq4 a); cbn [stackLen]; nlia.
Qed.

Lemma stackLen_unfoldWLRest km ts : stackLen (unfoldWLRest km ts) <= stackLen ts + 3.
Proof.
  unfold unfoldWLRest. destruct (eq0 km); cbn [stackLen].
  - pose proof (stackLen_coal14 ts). nlia.
  - nlia.
Qed.

Lemma stackLen_popRun11L : forall s acc,
  stackLen (popRun11L s acc).(r11_tl) <= stackLen s + 4.
Proof.
  induction s as [|z a k ts IH|km ts _|km ts _|fc]; intros acc;
    cbn [popRun11L stackLen r11_tl]; try nlia.
  - destruct (eq1 z && eq1 a).
    + pose proof (IH (acc + k + 1)). nlia.
    + cbn [r11_tl stackLen]. nlia.
  - destruct (eq0 km); cbn [r11_tl stackLen];
      [pose proof (stackLen_coal14 ts); nlia | nlia].
Qed.

Lemma stackLen_addCarry1Dig2 z1 a1 m s :
  stackLen (addCarry1Dig2 z1 a1 m s).(c1_tl) <= stackLen s + 3.
Proof.
  destruct s as [|z2 a2 k2 tl2| | |]; cbn [addCarry1Dig2 c1_tl stackLen]; try nlia.
  repeat match goal with |- context [if ?b then _ else _] => destruct b end;
    cbn [c1_tl stackLen];
    try nlia;
    try (match goal with
         | |- context [pushDig4 ?st (decTok ?z ?a ?k ?t)] =>
             pose proof (stackLen_pushDig4 st (decTok z a k t));
             pose proof (stackLen_decTok z a k t); nlia
         | |- context [pushDig8 ?st (decTok ?z ?a ?k ?t)] =>
             pose proof (stackLen_pushDig8 st (decTok z a k t));
             pose proof (stackLen_decTok z a k t); nlia
         end).
Qed.

Lemma stackLen_addCarry1Go : forall s atDig m,
  stackLen (addCarry1Go s atDig m).(c1_tl) <= 2 * stackLen s + 4.
Proof.
  induction s as [|z a k ts IH|km ts _|km ts _|fc]; intros atDig m;
    cbn [addCarry1Go stackLen c1_tl]; try nlia.
  - destruct (negb atDig && eq1 z && eq1 a); [pose proof (IH false (m + k + 1)); nlia|].
    destruct (eq4 z && eq1 a);
      [cbn [c1_tl]; pose proof (stackLen_pushDig2 1 (decTok 4 1 k ts)); pose proof (stackLen_decTok 4 1 k ts); nlia|].
    destruct (eq7 z && eq1 a);
      [cbn [c1_tl]; pose proof (stackLen_pushDig4 1 (decTok 7 1 k ts)); pose proof (stackLen_decTok 7 1 k ts); nlia|].
    destruct (eq4 z && eq4 a);
      [cbn [c1_tl]; pose proof (stackLen_pushDig4 3 (decTok 4 4 k ts)); pose proof (stackLen_decTok 4 4 k ts); nlia|].
    destruct ((z =? 10) && eq1 a);
      [cbn [c1_tl]; pose proof (stackLen_pushDig8 1 (decTok 10 1 k ts)); pose proof (stackLen_decTok 10 1 k ts); nlia|].
    destruct (eq7 z && eq4 a);
      [cbn [c1_tl]; pose proof (stackLen_pushDig8 5 (decTok 7 4 k ts)); pose proof (stackLen_decTok 7 4 k ts); nlia|].
    destruct (eq4 z && eq7 a);
      [cbn [c1_tl]; pose proof (stackLen_pushDig8 7 (decTok 4 7 k ts)); pose proof (stackLen_decTok 4 7 k ts); nlia|].
    destruct (eq0 k && ((eq1 z && eq2 a) || (eq4 z && eq2 a) || (eq1 z && eq5 a)));
      [pose proof (stackLen_addCarry1Dig2 z a m ts); nlia|].
    destruct (eq1 z && eq4 a); [|destruct (eq1 z && eq7 a); [|destruct (eq1 z && (a =? 10))]];
      try (cbn [c1_tl stackLen]; nlia);
      pose proof (IH false 0) as Hih;
      destruct (addCarry1Go ts false 0) as [ok mOut rtl]; cbn [c1_tl] in Hih;
      destruct ok; cbn [c1_tl stackLen]; try nlia;
      match goal with |- stackLen (coalBr ?z' ?a' ?k' (push11Count ?m' ?r')) <= _ =>
        pose proof (stackLen_coalBr z' a' k' (push11Count m' r'));
        pose proof (stackLen_push11Count m' r'); nlia
      end.
  - destruct atDig; cbn [c1_tl stackLen]; [nlia|].
    pose proof (stackLen_pushDig2 1 (unfoldWLRest km ts)).
    pose proof (stackLen_unfoldWLRest km ts). nlia.
Qed.

Lemma stackLen_addCarry1 s : stackLen (addCarry1 s).(cr_tl) <= 2 * stackLen s + 4.
Proof.
  unfold addCarry1. pose proof (stackLen_addCarry1Go s true 0) as H.
  destruct (addCarry1Go s true 0) as [ok m rtl]. cbn [c1_tl] in H.
  destruct ok; cbn [cr_tl]; nlia.
Qed.

Lemma stackLen_addCarryBits : forall b skip c K ts,
  stackLen (addCarryBits b skip c K ts).(cr_tl) <= 2 * stackLen ts + 11 * bitsLen b + 4.
Proof.
  induction b as [|b0 bt IH]; intros skip c K ts; cbn [addCarryBits bitsLen].
  - destruct (eq0 c); cbn [cr_tl]; [nlia | pose proof (stackLen_addCarry1 ts); nlia].
  - destruct (eq0 skip); [|
      destruct (eq1 skip); [|
        destruct (eq2 skip); [|
          destruct (eq3 skip)]]];
      try (pose proof (IH 0 ((c + 2 * bitToN b0) / 4) K ts); nlia);
      try (pose proof (IH 3 (c + 2 * bitToN b0) K ts); nlia);
      try (pose proof (IH 0 ((c + 4 * bitToN b0) / 8) K ts); nlia);
      try (cbn [cr_tl]; nlia).
    destruct (eq0 K); [cbn [cr_tl]; nlia|].
    destruct (eq1 K); [pose proof (stackLen_addCarry1 ts); nlia|].
    destruct ts as [|z a k tl| | |]; try (cbn [cr_tl]; nlia).
    destruct ((eq4 z && eq1 a) || (eq1 z && eq4 a)).
    { cbv zeta.
      pose proof (stackLen_decTok z a k tl) as Hdt.
      pose proof (stackLen_popRun11L (decTok z a k tl) 0) as Hp.
      destruct (popRun11L (decTok z a k tl) 0) as [m1 ptl1]. cbn [r11_tl] in Hp.
      set (st := if eq4 z then 0 else 1).
      pose proof (IH 0 ((st + bitToN b0 + c) / 2) ((st + K) / 2) ptl1) as Hih.
      destruct (addCarryBits bt 0 ((st + bitToN b0 + c) / 2) ((st + K) / 2) ptl1) as [u1 rtl1].
      cbn [cr_tl] in Hih. destruct u1 as [|cp].
      - destruct (eq0 st); cbn [cr_tl stackLen];
          [pose proof (stackLen_pushDig2 1 (decTok z a k tl)); nlia | nlia].
      - cbn [cr_tl stackLen].
        match goal with |- stackLen (pushDig2 ?n (push11Count ?m ?r)) <= _ =>
          pose proof (stackLen_pushDig2 n (push11Count m r));
          pose proof (stackLen_push11Count m r); nlia
        end. }
    destruct ((eq7 z && eq1 a) || (eq4 z && eq4 a) || (eq1 z && eq7 a)).
    { cbv zeta.
      pose proof (stackLen_decTok z a k tl) as Hdt.
      set (st := if eq7 z then 0 else if eq4 z then 2 else 3).
      destruct (eq0 ((st + K) / 4)); cbn [cr_tl stackLen];
        [pose proof (stackLen_pushDig4 (st + K) (decTok z a k tl)); nlia|].
      pose proof (stackLen_popRun11L (decTok z a k tl) 0) as Hp.
      destruct (popRun11L (decTok z a k tl) 0) as [m1 ptl1]. cbn [r11_tl] in Hp.
      pose proof (IH 1 (st + bitToN b0 + c) ((st + K) / 4) ptl1) as Hih.
      destruct (addCarryBits bt 1 (st + bitToN b0 + c) ((st + K) / 4) ptl1) as [u1 rtl1].
      cbn [cr_tl] in Hih. destruct u1 as [|cp].
      - destruct (eq3 st); cbn [cr_tl stackLen];
          [nlia | pose proof (stackLen_pushDig4 3 (decTok z a k tl)); nlia].
      - cbn [cr_tl stackLen].
        match goal with |- stackLen (pushDig4 ?n (push11Count ?m ?r)) <= _ =>
          pose proof (stackLen_pushDig4 n (push11Count m r));
          pose proof (stackLen_push11Count m r); nlia
        end. }
    destruct (((z =? 10) && eq1 a) || (eq7 z && eq4 a) || (eq4 z && eq7 a) || (eq1 z && (a =? 10))).
    { cbv zeta.
      pose proof (stackLen_decTok z a k tl) as Hdt.
      set (st := if (z =? 10) then 0 else if eq7 z then 4 else if eq4 z then 6 else 7).
      destruct (eq0 ((st + K) / 8)); cbn [cr_tl stackLen];
        [pose proof (stackLen_pushDig8 (st + K) (decTok z a k tl)); nlia|].
      pose proof (stackLen_popRun11L (decTok z a k tl) 0) as Hp.
      destruct (popRun11L (decTok z a k tl) 0) as [m1 ptl1]. cbn [r11_tl] in Hp.
      pose proof (IH 2 (st + bitToN b0 + c) ((st + K) / 8) ptl1) as Hih.
      destruct (addCarryBits bt 2 (st + bitToN b0 + c) ((st + K) / 8) ptl1) as [u1 rtl1].
      cbn [cr_tl] in Hih. destruct u1 as [|cp].
      - destruct (eq7 st); cbn [cr_tl stackLen];
          [nlia | pose proof (stackLen_pushDig8 7 (decTok z a k tl)); nlia].
      - cbn [cr_tl stackLen].
        match goal with |- stackLen (pushDig8 ?n (push11Count ?m ?r)) <= _ =>
          pose proof (stackLen_pushDig8 n (push11Count m r));
          pose proof (stackLen_push11Count m r); nlia
        end. }
    destruct (eq0 k && ((eq1 z && eq2 a) || (eq4 z && eq2 a) || (eq1 z && eq5 a)));
      [|cbn [cr_tl]; nlia].
    destruct tl as [|z2 a2 k2 tl2| | |]; try (cbn [cr_tl]; nlia).
    destruct (eq1 z && eq2 a && eq2 z2 && eq1 a2).
    { cbv zeta.
      pose proof (stackLen_decTok 2 1 k2 tl2) as Hdt.
      destruct (eq0 ((1 + K) / 4)); cbn [cr_tl stackLen];
        [pose proof (stackLen_pushDig4 (1 + K) (decTok 2 1 k2 tl2)); nlia|].
      pose proof (stackLen_popRun11L (decTok 2 1 k2 tl2) 0) as Hp.
      destruct (popRun11L (decTok 2 1 k2 tl2) 0) as [m1 ptl1]. cbn [r11_tl] in Hp.
      pose proof (IH 1 (1 + bitToN b0 + c) ((1 + K) / 4) ptl1) as Hih.
      destruct (addCarryBits bt 1 (1 + bitToN b0 + c) ((1 + K) / 4) ptl1) as [u1 rtl1].
      cbn [cr_tl] in Hih. destruct u1 as [|cp]; cbn [cr_tl stackLen].
      - pose proof (stackLen_pushDig4 3 (decTok 2 1 k2 tl2)). nlia.
      - match goal with |- stackLen (pushDig4 ?n (push11Count ?m ?r)) <= _ =>
          pose proof (stackLen_pushDig4 n (push11Count m r));
          pose proof (stackLen_push11Count m r); nlia
        end. }
    destruct ((eq1 z && eq2 a && ((eq5 z2 && eq1 a2) || (eq2 z2 && eq4 a2))) ||
              (eq4 z && eq2 a && eq2 z2 && eq1 a2) ||
              (eq1 z && eq5 a && eq2 z2 && eq1 a2));
      [|cbn [cr_tl]; nlia].
    cbv zeta.
    pose proof (stackLen_decTok z2 a2 k2 tl2) as Hdt.
    set (st := if eq1 z && eq2 a && eq5 z2 then 1
               else if eq4 z then 2 else if eq1 z && eq5 a then 3 else 5).
    destruct (eq0 ((st + K) / 8)); cbn [cr_tl stackLen];
      [pose proof (stackLen_pushDig8 (st + K) (decTok z2 a2 k2 tl2)); nlia|].
    pose proof (stackLen_popRun11L (decTok z2 a2 k2 tl2) 0) as Hp.
    destruct (popRun11L (decTok z2 a2 k2 tl2) 0) as [m1 ptl1]. cbn [r11_tl] in Hp.
    pose proof (IH 2 (st + bitToN b0 + c) ((st + K) / 8) ptl1) as Hih.
    destruct (addCarryBits bt 2 (st + bitToN b0 + c) ((st + K) / 8) ptl1) as [u1 rtl1].
    cbn [cr_tl] in Hih. destruct u1 as [|cp]; cbn [cr_tl stackLen].
    + pose proof (stackLen_pushDig8 7 (decTok z2 a2 k2 tl2)). nlia.
    + match goal with |- stackLen (pushDig8 ?n (push11Count ?m ?r)) <= _ =>
        pose proof (stackLen_pushDig8 n (push11Count m r));
        pose proof (stackLen_push11Count m r); nlia
      end.
Qed.

Lemma stackLen_pushWL km s : stackLen (pushWL km s) <= stackLen s + 1.
Proof. destruct s; cbn [pushWL stackLen]; nlia. Qed.

Lemma stackLen_foldWL s : stackLen (foldWL s) <= stackLen s.
Proof.
  destruct s as [|z0 a0 k0 [|z1 a1 k1 [|z2 a2 k2 [|z3 a3 rb ts| | |]| | |]| | |]| | |];
    cbn [foldWL]; try nlia.
  cbv zeta. destruct (_ && _); [|nlia].
  destruct (eq0 rb); destruct (eq0 (k0 - 1));
    cbn [stackLen];
    try (pose proof (stackLen_pushWL 0 ts); nlia);
    try (pose proof (stackLen_pushWL 0 (SBr 1 4 (rb - 1) ts)); cbn [stackLen] in *; nlia).
Qed.

Lemma stackLen_push11L n s : stackLen (push11L n s) <= stackLen s + 1.
Proof.
  unfold push11L, pushBrL. destruct (eq0 n); [nlia|].
  destruct (eq1 1 && eq1 1); [|apply stackLen_coalBr].
  pose proof (stackLen_foldWL (coalBr 1 1 (n - 1) s)).
  pose proof (stackLen_coalBr 1 1 (n - 1) s). nlia.
Qed.

Lemma addCarryWall_shift base fc0 lo hi c L :
  GoodS lo hi L -> lo + 2 * stackLen L + 11 * c + 30 < 500 -> 500 + 2 * c + 4 <= hi ->
  (addCarryWall c (shiftStack base fc0 L)).(ro_ok) = (addCarryWall c L).(ro_ok) /\
  (addCarryWall c (shiftStack base fc0 L)).(ro_tl) = shiftStack base fc0 (addCarryWall c L).(ro_tl) /\
  GoodS (lo + 2 * stackLen L + 11 * c + 30) (hi - (2 * c + 4)) (addCarryWall c L).(ro_tl).
Proof.
  intros Hb Hlo Hhi. unfold addCarryWall; cbv zeta.
  destruct (eq0_spec c) as [->|Hc0]; cbn [ro_ok ro_tl].
  - destruct (normWLLocal_shift base fc0 L lo hi Hb ltac:(nlia) ltac:(nlia)) as [Hn1 Hn2].
    repeat split; [exact Hn1 | eapply GoodS_mono; [| |exact Hn2]; nlia].
  - pose proof (popRun11L_shift base fc0 lo hi L 0 Hb ltac:(nlia) ltac:(nlia)) as Hp.
    pose proof (stackLen_popRun11L L 0) as Hplen.
    destruct (popRun11L L 0) as [m1 ptl1] eqn:Hp1.
    destruct (popRun11L (shiftStack base fc0 L) 0) as [m2 ptl2] eqn:Hp2.
    cbn [r11_cnt r11_tl] in Hp, Hplen. destruct Hp as [-> [-> Hptl]].
    pose proof (bitsLen_bitsOfN_le (c - 1)) as Hbl.
    pose proof (addCarryBits_shift base fc0 (bitsOfN (c - 1)) 0 1 c lo (hi - 1) ptl1 Hptl ltac:(nlia) ltac:(nlia)) as Hac.
    pose proof (stackLen_addCarryBits (bitsOfN (c - 1)) 0 1 c ptl1) as Halen.
    destruct (addCarryBits (bitsOfN (c - 1)) 0 1 c ptl1) as [u1 rtl1] eqn:Ha1.
    destruct (addCarryBits (bitsOfN (c - 1)) 0 1 c (shiftStack base fc0 ptl1)) as [u2 rtl2] eqn:Ha2.
    cbn [cr_used cr_tl] in Hac, Halen. destruct Hac as [-> [-> Hrtl]].
    cbn [cr_used cr_tl]. destruct (u1 =? c); cbn [ro_ok ro_tl]; [|repeat split; exact I].
    destruct (push11L_shift base fc0 lo (hi - 1 - (2 * bitsLen (bitsOfN (c - 1)) + 1)) m1 rtl1
                Hrtl ltac:(nlia) ltac:(nlia)) as [Hp11 Hp11G].
    pose proof (stackLen_push11L m1 rtl1) as Hp11len.
    destruct (normWLLocal_shift base fc0 (push11L m1 rtl1) (lo + 1)
                (hi - 1 - (2 * bitsLen (bitsOfN (c - 1)) + 1)) Hp11G ltac:(nlia) ltac:(nlia)) as [Hn1 Hn2].
    rewrite Hp11, Hn1.
    repeat split; eapply GoodS_mono; [| |exact Hn2]; nlia.
Qed.

Lemma addCarryWall_shift_pow base fc0 lo hi c L :
  c < 65536 -> GoodS lo hi L -> lo + 2 * stackLen L + 195 < 500 -> 540 <= hi ->
  (addCarryWall c (shiftStack base fc0 L)).(ro_ok) = (addCarryWall c L).(ro_ok) /\
  (addCarryWall c (shiftStack base fc0 L)).(ro_tl) = shiftStack base fc0 (addCarryWall c L).(ro_tl) /\
  GoodS (lo + 2 * stackLen L + 195) (hi - 40) (addCarryWall c L).(ro_tl).
Proof.
  intros Hc Hb Hlo Hhi. unfold addCarryWall; cbv zeta.
  destruct (eq0_spec c) as [->|Hc0]; cbn [ro_ok ro_tl].
  - destruct (normWLLocal_shift base fc0 L lo hi Hb ltac:(nlia) ltac:(nlia)) as [Hn1 Hn2].
    repeat split; [exact Hn1 | eapply GoodS_mono; [| |exact Hn2]; nlia].
  - pose proof (popRun11L_shift base fc0 lo hi L 0 Hb ltac:(nlia) ltac:(nlia)) as Hp.
    pose proof (stackLen_popRun11L L 0) as Hplen.
    destruct (popRun11L L 0) as [m1 ptl1] eqn:Hp1.
    destruct (popRun11L (shiftStack base fc0 L) 0) as [m2 ptl2] eqn:Hp2.
    cbn [r11_cnt r11_tl] in Hp, Hplen. destruct Hp as [-> [-> Hptl]].
    pose proof (bitsLen_bitsOfN_pow 16 (c - 1) ltac:(nlia)) as Hbl.
    pose proof (addCarryBits_shift base fc0 (bitsOfN (c - 1)) 0 1 c lo (hi - 1) ptl1 Hptl ltac:(nlia) ltac:(nlia)) as Hac.
    pose proof (stackLen_addCarryBits (bitsOfN (c - 1)) 0 1 c ptl1) as Halen.
    destruct (addCarryBits (bitsOfN (c - 1)) 0 1 c ptl1) as [u1 rtl1] eqn:Ha1.
    destruct (addCarryBits (bitsOfN (c - 1)) 0 1 c (shiftStack base fc0 ptl1)) as [u2 rtl2] eqn:Ha2.
    cbn [cr_used cr_tl] in Hac, Halen. destruct Hac as [-> [-> Hrtl]].
    cbn [cr_used cr_tl]. destruct (u1 =? c); cbn [ro_ok ro_tl]; [|repeat split; exact I].
    destruct (push11L_shift base fc0 lo (hi - 1 - (2 * bitsLen (bitsOfN (c - 1)) + 1)) m1 rtl1
                Hrtl ltac:(nlia) ltac:(nlia)) as [Hp11 Hp11G].
    pose proof (stackLen_push11L m1 rtl1) as Hp11len.
    destruct (normWLLocal_shift base fc0 (push11L m1 rtl1) (lo + 1)
                (hi - 1 - (2 * bitsLen (bitsOfN (c - 1)) + 1)) Hp11G ltac:(nlia) ltac:(nlia)) as [Hn1 Hn2].
    rewrite Hp11, Hn1.
    repeat split; eapply GoodS_mono; [| |exact Hn2]; nlia.
Qed.


(* ========================================================================== *)
(* Section 1: absorb41 / absorbSlots Shift Commutation                        *)
(* ========================================================================== *)

Lemma absorb41_go_shift fc0 :
  forall p fc k, hasRefFC fc = true ->
    hasRefFC (fst (absorb41_go p fc k)) = true /\
    fst (absorb41_go p (shiftFC fc0 fc) k) = shiftFC fc0 (fst (absorb41_go p fc k)) /\
    snd (absorb41_go p (shiftFC fc0 fc) k) = snd (absorb41_go p fc k).
Proof.
  induction p as [p IH|p IH|]; intros fc k Href; cbn [absorb41_go fst snd];
    try (repeat split; exact Href).
  cbv zeta. destruct k as [|kp]; cbn [fst snd].
  - rewrite shiftFC_push2 by exact Href.
    split; [apply hasRefFC_push2, Href | split; reflexivity].
  - rewrite <- shiftFC_push2 by exact Href.
    apply IH, hasRefFC_push2, Href.
Qed.

Lemma absorb41_all_shift fc0
    (Hfc0 : FChainOK fc0) (Hc0 : fcCOut fc0 = 141)
    (Ha0 : fcTopAr fc0 = 5) (Hr0 : fcTopRm1 fc0 = 7)
    fc k (Hok : FChainOK fc) (Href : hasRefFC fc = true) :
  hasRefFC (fst (absorb41_all fc k)) = true /\
  FChainOK (fst (absorb41_all fc k)) /\
  fst (absorb41_all (shiftFC fc0 fc) k) = shiftFC fc0 (fst (absorb41_all fc k)) /\
  snd (absorb41_all (shiftFC fc0 fc) k) = snd (absorb41_all fc k).
Proof.
  pose proof (absorb41_all_spec fc k Hok) as Hspec.
  destruct (shiftFC_props fc0 Hfc0 Hc0 Ha0 Hr0 fc Hok Href) as [_ [IHc _]].
  unfold absorb41_all in *. rewrite IHc.
  destruct (fcCOut fc) as [|p]; cbn [fst snd].
  - destruct Hspec as [Hok' _]. repeat split; assumption.
  - destruct (absorb41_go p fc k) as [fc2 orem] eqn:Hgo.
    destruct Hspec as [Hok2 _].
    pose proof (absorb41_go_shift fc0 p fc k Href) as Hsh.
    rewrite Hgo in Hsh; cbn [fst snd] in Hsh.
    destruct Hsh as [H1 [H2 H3]].
    repeat split; assumption.
Qed.

Local Ltac abs_done :=
  cbn [shiftStack absorbSlots fst snd];
  split; [assumption | split; [assumption | split; [reflexivity | split; [reflexivity | intros ? ? H; exact H]]]].

Lemma absorbSlots_shift_n base fc0
    (Hfc0 : FChainOK fc0) (Hc0 : fcCOut fc0 = 141)
    (Ha0 : fcTopAr fc0 = 5) (Hr0 : fcTopRm1 fc0 = 7) :
  forall n s fc, (stackDepth s <= n)%nat ->
    FChainOK fc -> hasRefFC fc = true ->
    hasRefFC (fst (absorbSlots fc s)) = true /\
    FChainOK (fst (absorbSlots fc s)) /\
    fst (absorbSlots (shiftFC fc0 fc) (shiftStack base fc0 s)) = shiftFC fc0 (fst (absorbSlots fc s)) /\
    snd (absorbSlots (shiftFC fc0 fc) (shiftStack base fc0 s)) = shiftStack base fc0 (snd (absorbSlots fc s)) /\
    (forall lo hi, GoodS lo hi s -> GoodS lo hi (snd (absorbSlots fc s))).
Proof.
  induction n as [|n IH]; intros s fc Hdep Hok Href;
    destruct s as [|z a km rest| | |]; cbn [stackDepth] in Hdep;
    try lia;
    try now abs_done.
  destruct (shiftFC_props fc0 Hfc0 Hc0 Ha0 Hr0 fc Hok Href) as [_ [IHc _]].
  cbn [shiftStack absorbSlots].
  destruct (eq1 z && eq1 a).
  - destruct rest as [|z0 a0 k0 tl| | |]; cbn [stackDepth] in Hdep;
      try now abs_done.
    cbn [shiftStack].
    destruct (eq4 z0 && eq1 a0).
    + cbv zeta. rewrite IHc.
      destruct (eq0_spec ((fcCOut fc + (km + 1)) mod 2)) as [Hmod|Hmod];
        [|abs_done].
      assert (Hok1 : FChainOK (fcPush2 fc (km + 1))) by (apply fcPush2_ok; assumption).
      assert (Href1 : hasRefFC (fcPush2 fc (km + 1)) = true) by (apply hasRefFC_push2, Href).
      rewrite <- shiftFC_push2 by exact Href.
      destruct (eq0 k0).
      * exact (IH tl _ ltac:(lia) Hok1 Href1).
      * pose proof (absorb41_all_shift fc0 Hfc0 Hc0 Ha0 Hr0 (fcPush2 fc (km + 1)) (k0 - 1) Hok1 Href1) as Ha.
        destruct (absorb41_all (fcPush2 fc (km + 1)) (k0 - 1)) as [fc2 orem] eqn:Ha1.
        destruct (absorb41_all (shiftFC fc0 (fcPush2 fc (km + 1))) (k0 - 1)) as [fc2' orem'] eqn:Ha2.
        cbn [fst snd] in Ha. destruct Ha as [Href2 [Hok2 [Hfc2 Horem]]]. subst fc2' orem'.
        destruct orem as [rem|].
        -- abs_done.
        -- exact (IH tl _ ltac:(lia) Hok2 Href2).
    + destruct (eq7 z0 && eq1 a0); [|abs_done].
      destruct (N.leb_spec0 1 km) as [Hkm1|Hkm1]; [|abs_done].
      cbv zeta. rewrite IHc.
      destruct (eq0_spec ((fcCOut fc + (km + 1 - 2)) mod 4)) as [Hmod|Hmod]; [|abs_done].
      assert (Hok1 : FChainOK (fcPush4 fc (km + 1))) by (apply fcPush4_ok; [exact Hok | nlia | exact Hmod]).
      assert (Href1 : hasRefFC (fcPush4 fc (km + 1)) = true) by (apply hasRefFC_push4, Href).
      rewrite <- shiftFC_push4.
      destruct (eq0 k0).
      * exact (IH tl _ ltac:(lia) Hok1 Href1).
      * abs_done.
  - destruct (eq4 z && eq1 a); [|abs_done].
    cbv zeta. rewrite IHc.
    destruct (eq0_spec ((fcCOut fc + 0) mod 2)) as [Hmod|Hmod]; [|abs_done].
    assert (Hok1 : FChainOK (fcPush2 fc 0)) by (apply fcPush2_ok; assumption).
    assert (Href1 : hasRefFC (fcPush2 fc 0) = true) by (apply hasRefFC_push2, Href).
    rewrite <- shiftFC_push2 by exact Href.
    destruct (eq0 km).
    + exact (IH rest _ ltac:(lia) Hok1 Href1).
    + pose proof (absorb41_all_shift fc0 Hfc0 Hc0 Ha0 Hr0 (fcPush2 fc 0) (km - 1) Hok1 Href1) as Ha.
      destruct (absorb41_all (fcPush2 fc 0) (km - 1)) as [fc2 orem] eqn:Ha1.
      destruct (absorb41_all (shiftFC fc0 (fcPush2 fc 0)) (km - 1)) as [fc2' orem'] eqn:Ha2.
      cbn [fst snd] in Ha. destruct Ha as [Href2 [Hok2 [Hfc2 Horem]]]. subst fc2' orem'.
      destruct orem as [rem|].
      * abs_done.
      * exact (IH rest _ ltac:(lia) Hok2 Href2).
Qed.

Lemma absorbSlots_shift base fc0
    (Hfc0 : FChainOK fc0) (Hc0 : fcCOut fc0 = 141)
    (Ha0 : fcTopAr fc0 = 5) (Hr0 : fcTopRm1 fc0 = 7)
    s fc (Hok : FChainOK fc) (Href : hasRefFC fc = true) :
  hasRefFC (fst (absorbSlots fc s)) = true /\
  FChainOK (fst (absorbSlots fc s)) /\
  fst (absorbSlots (shiftFC fc0 fc) (shiftStack base fc0 s)) = shiftFC fc0 (fst (absorbSlots fc s)) /\
  snd (absorbSlots (shiftFC fc0 fc) (shiftStack base fc0 s)) = shiftStack base fc0 (snd (absorbSlots fc s)) /\
  (forall lo hi, GoodS lo hi s -> GoodS lo hi (snd (absorbSlots fc s))).
Proof.
  apply (absorbSlots_shift_n base fc0 Hfc0 Hc0 Ha0 Hr0 (stackDepth s)); auto.
Qed.

(* ========================================================================== *)
(* Section 2: GoodRT, RTape Conversions, absorbRT & tryFinishAtTop Shift      *)
(* ========================================================================== *)

Fixpoint GoodRT (lo hi : N) (rt : RTape) : Prop :=
  match rt with
  | RWall km => km <= lo \/ hi <= km
  | RCons _ _ tl => GoodRT lo hi tl
  | RRaw _ s => GoodS lo hi s
  end.

Fixpoint rtLen (rt : RTape) : N :=
  match rt with
  | RWall _ => 0
  | RCons _ _ tl => rtLen tl + 1
  | RRaw _ _ => 0
  end.

Lemma GoodRT_mono lo lo' hi hi' rt :
  lo <= lo' -> hi' <= hi -> GoodRT lo hi rt -> GoodRT lo' hi' rt.
Proof.
  intros Hlo Hhi. induction rt as [km|tg m tl IH|m s]; cbn [GoodRT]; intros H.
  - destruct H; [left; nlia | right; nlia].
  - exact (IH H).
  - eapply GoodS_mono; [exact Hlo | exact Hhi | exact H].
Qed.

Lemma tagToStack_shift base fc0 tg s :
  tagToStack tg (shiftStack base fc0 s) = shiftStack base fc0 (tagToStack tg s).
Proof. destruct tg; cbn [tagToStack]; rewrite !coalBr_shift; reflexivity. Qed.

Lemma GoodS_tagToStack lo hi tg s : GoodS lo hi s -> GoodS lo hi (tagToStack tg s).
Proof. intro H. destruct tg; cbn [tagToStack]; repeat apply GoodS_coalBr; exact H. Qed.

Lemma rtapeToStack_shift base fc0 :
  forall rt lo hi, GoodRT lo hi rt -> lo + rtLen rt + 1 < 500 -> 500 <= hi ->
    rtapeToStack (shiftRT base fc0 rt) = shiftStack base fc0 (rtapeToStack rt) /\
    GoodS (lo + rtLen rt + 1) hi (rtapeToStack rt).
Proof.
  induction rt as [km|tg m tl IH|m s]; intros lo hi Hrt Hlo Hhi;
    cbn [shiftRT rtapeToStack rtLen GoodRT] in *.
  - assert (Hwt : isWallTail wallTail = true) by reflexivity.
    assert (Has : AllSmall 0 wallTail) by (apply AllSmall_of_isWallTail, Hwt).
    cbn [shiftStack GoodS].
    split; [reflexivity|].
    split.
    + destruct Hrt; [left; nlia | right; split; [exact H | exact Hwt]].
    + apply AllSmall_toGoodS. eapply AllSmall_mono; [|exact Has]; nlia.
  - destruct (IH lo hi Hrt ltac:(nlia) Hhi) as [IH1 IH2].
    rewrite IH1, tagToStack_shift.
    pose proof (GoodS_tagToStack (lo + rtLen tl + 1) hi tg _ IH2) as Htg.
    destruct (push11L_shift base fc0 (lo + rtLen tl + 1) hi m _ Htg ltac:(nlia) Hhi) as [Hp1 Hp2].
    split; [exact Hp1 | eapply GoodS_mono; [| |exact Hp2]; nlia].
  - destruct (push11L_shift base fc0 lo hi m s Hrt ltac:(nlia) Hhi) as [Hp1 Hp2].
    split; [exact Hp1 | eapply GoodS_mono; [| |exact Hp2]; nlia].
Qed.

Lemma pushRepTag0_shift base fc0 t k :
  forall acc, pushRepTag0 t k (shiftRT base fc0 acc) = shiftRT base fc0 (pushRepTag0 t k acc).
Proof.
  unfold pushRepTag0. induction k using N.peano_ind; intro acc.
  - cbn [N.iter]. reflexivity.
  - rewrite !N.iter_succ. cbn [shiftRT]. f_equal. apply IHk.
Qed.

Lemma pushRepTag_shift base fc0 t m k acc :
  pushRepTag t m k (shiftRT base fc0 acc) = shiftRT base fc0 (pushRepTag t m k acc).
Proof.
  unfold pushRepTag. destruct (eq0 k); [reflexivity|].
  cbn [shiftRT]. f_equal. apply pushRepTag0_shift.
Qed.

Lemma pushWLFlat0_shift base fc0 k :
  forall acc, pushWLFlat0 k (shiftRT base fc0 acc) = shiftRT base fc0 (pushWLFlat0 k acc).
Proof.
  unfold pushWLFlat0. induction k using N.peano_ind; intro acc.
  - cbn [N.iter]. reflexivity.
  - rewrite !N.iter_succ. cbn [shiftRT]. repeat f_equal. apply IHk.
Qed.

Lemma pushWLFlat_shift base fc0 mAcc k acc :
  pushWLFlat mAcc k (shiftRT base fc0 acc) = shiftRT base fc0 (pushWLFlat mAcc k acc).
Proof.
  unfold pushWLFlat. destruct (eq0 k); [reflexivity|].
  cbn [shiftRT]. repeat f_equal. apply pushWLFlat0_shift.
Qed.

Lemma stackToRTape_shift_n base fc0 :
  forall n s mAcc lo hi, (stackDepth s <= n)%nat ->
    GoodS lo hi s -> lo < 500 -> 501 <= hi ->
    stackToRTape mAcc (shiftStack base fc0 s) = shiftRT base fc0 (stackToRTape mAcc s).
Proof.
  induction n as [|n IH]; intros s mAcc lo hi Hdep Hb Hlo Hhi;
    destruct s as [|z a k rest|km wt| |]; cbn [stackDepth] in Hdep;
    try lia;
    try (cbn [shiftStack stackToRTape shiftRT]; reflexivity).
  - cbn [GoodS] in Hb. cbn [shiftStack stackToRTape].
    destruct (eq1 z && eq1 a); [apply (IH _ _ lo hi); [lia | exact Hb | exact Hlo | exact Hhi]|].
    destruct (eq4 z && eq1 a && (k <=? 16));
      [rewrite (IH rest 0 lo hi ltac:(lia) Hb Hlo Hhi), pushRepTag_shift; reflexivity|].
    destruct (eq1 z && eq4 a && (k <=? 16));
      [rewrite (IH rest 0 lo hi ltac:(lia) Hb Hlo Hhi), pushRepTag_shift; reflexivity|].
    destruct (eq4 z && eq4 a && eq0 k);
      [cbn [shiftRT]; f_equal; apply (IH _ _ lo hi); [lia | exact Hb | exact Hlo | exact Hhi]|].
    destruct (eq7 z && eq1 a && eq0 k);
      [cbn [shiftRT]; f_equal; apply (IH _ _ lo hi); [lia | exact Hb | exact Hlo | exact Hhi]|].
    destruct (eq1 z && eq7 a && eq0 k);
      [cbn [shiftRT]; f_equal; apply (IH _ _ lo hi); [lia | exact Hb | exact Hlo | exact Hhi]|].
    destruct (eq7 z && eq4 a && eq0 k);
      [cbn [shiftRT]; f_equal; apply (IH _ _ lo hi); [lia | exact Hb | exact Hlo | exact Hhi]|].
    destruct (eq4 z && eq7 a && eq0 k);
      [cbn [shiftRT]; f_equal; apply (IH _ _ lo hi); [lia | exact Hb | exact Hlo | exact Hhi]|].
    destruct ((z =? 10) && eq1 a && eq0 k);
      [cbn [shiftRT]; f_equal; apply (IH _ _ lo hi); [lia | exact Hb | exact Hlo | exact Hhi]|].
    destruct (eq1 z && (a =? 10) && eq0 k);
      [cbn [shiftRT]; f_equal; apply (IH _ _ lo hi); [lia | exact Hb | exact Hlo | exact Hhi]|].
    destruct (eq1 z && eq2 a && eq0 k); [|reflexivity].
    destruct rest as [|z2 a2 k2 rest2| | |]; try reflexivity.
    cbn [stackDepth] in Hdep. cbn [GoodS] in Hb. cbn [shiftStack].
    destruct (eq2 z2 && eq1 a2 && eq0 k2); [|reflexivity].
    cbn [shiftRT]. f_equal. apply (IH _ _ lo hi); [lia | exact Hb | exact Hlo | exact Hhi].
  - cbn [GoodS] in Hb. destruct Hb as [Hk Hbt].
    cbn [shiftStack stackToRTape]. rewrite isWallTail_shift.
    destruct (isWallTail wt) eqn:Hwt.
    + destruct (eq0 mAcc); [reflexivity|].
      destruct Hk as [Hklo | [Hkhi _]].
      * rewrite shiftK_of_lt by nlia.
        destruct (eq0_spec km) as [->|Hkm0]; [reflexivity|].
        cbn [shiftRT]. rewrite shiftK_of_lt by nlia. reflexivity.
      * rewrite shiftK_of_ge by nlia.
        destruct (eq0_spec (km + base)) as [H0|H0]; [nlia|].
        destruct (eq0_spec km) as [H1|H1]; [nlia|].
        cbn [shiftRT]. rewrite shiftK_of_ge by nlia.
        replace (km + base - 1) with (km - 1 + base) by nlia. reflexivity.
    + assert (Hklo : km <= lo) by (destruct Hk as [H1 | [_ H2]]; [exact H1 | rewrite H2 in Hwt; discriminate]).
      rewrite shiftK_of_lt by nlia.
      destruct (km <=? 16).
      * rewrite (IH wt 0 lo hi ltac:(lia) Hbt Hlo Hhi), pushWLFlat_shift. reflexivity.
      * cbn [shiftRT shiftStack]. rewrite shiftK_of_lt by nlia. reflexivity.
Qed.

Lemma stackToRTape_shift base fc0 s mAcc lo hi :
  GoodS lo hi s -> lo < 500 -> 501 <= hi ->
  stackToRTape mAcc (shiftStack base fc0 s) = shiftRT base fc0 (stackToRTape mAcc s).
Proof.
  intros. apply (stackToRTape_shift_n base fc0 (stackDepth s) s mAcc lo hi); auto.
Qed.

Lemma wallTailRT_shift base fc0 lo hi km :
  (km <= lo \/ hi <= km) -> lo < 500 -> 501 <= hi ->
  wallTailRT (shiftK base km) = shiftRT base fc0 (wallTailRT km) /\
  GoodRT lo (hi - 1) (wallTailRT km).
Proof.
  intros Hk Hlo Hhi. unfold wallTailRT.
  destruct Hk as [Hklo | Hkhi].
  - rewrite shiftK_of_lt by nlia.
    destruct (eq0_spec km) as [->|Hkm0]; cbn [shiftRT GoodRT].
    + assert (Hwt : isWallTail wallTail = true) by reflexivity.
      split; [reflexivity | apply AllSmall_toGoodS; eapply AllSmall_mono; [|apply AllSmall_of_isWallTail, Hwt]; nlia].
    + rewrite shiftK_of_lt by nlia. split; [reflexivity | left; nlia].
  - rewrite shiftK_of_ge by nlia.
    destruct (eq0_spec (km + base)) as [H0|H0]; [nlia|].
    destruct (eq0_spec km) as [H1|H1]; [nlia|].
    cbn [shiftRT GoodRT]. rewrite shiftK_of_ge by nlia.
    split; [f_equal; nlia | right; nlia].
Qed.

Lemma mkD2_shift base fc0 lo hi r m tl :
  GoodRT lo hi tl -> lo + 1 < 500 -> 500 <= hi ->
  mkD2 r m (shiftRT base fc0 tl) = shiftRT base fc0 (mkD2 r m tl) /\
  GoodRT (lo + 1) hi (mkD2 r m tl).
Proof.
  intros Hrt Hlo Hhi. unfold mkD2.
  destruct (eq0 r); [|cbn [shiftRT GoodRT]; split; [reflexivity | eapply GoodRT_mono; [| |exact Hrt]; nlia]].
  destruct (eq2 m); [|cbn [shiftRT GoodRT]; split; [reflexivity | eapply GoodRT_mono; [| |exact Hrt]; nlia]].
  destruct tl as [km|tg m1 tl1|m1 s];
    try now (cbn [shiftRT]; split; [reflexivity | eapply GoodRT_mono; [| |exact Hrt]; nlia]).
  destruct tg;
    try now (cbn [shiftRT]; split; [reflexivity | eapply GoodRT_mono; [| |exact Hrt]; nlia]).
  cbn [shiftRT GoodRT] in *.
  destruct (eq1 m1);
    [|cbn [shiftRT]; split; [reflexivity | eapply GoodRT_mono; [| |exact Hrt]; nlia]].
  destruct tl1 as [km|tg2 m2 tl2|n s]; cbn [shiftRT GoodRT] in *.
  - destruct Hrt as [Hklo | Hkhi].
    + rewrite !shiftK_of_lt by nlia. split; [reflexivity | left; nlia].
    + rewrite !shiftK_of_ge by nlia. split; [f_equal; nlia | right; nlia].
  - split; [reflexivity | eapply GoodRT_mono; [| |exact Hrt]; nlia].
  - rewrite isWallTail_shift.
    destruct (eq0 n && isWallTail s); cbn [shiftRT GoodRT].
    + rewrite shiftK_of_lt by nlia. split; [reflexivity | left; nlia].
    + split; [reflexivity | eapply GoodS_mono; [| |exact Hrt]; nlia].
Qed.

Lemma mkD4_shift base fc0 lo hi r m tl :
  GoodRT lo hi tl ->
  mkD4 r m (shiftRT base fc0 tl) = shiftRT base fc0 (mkD4 r m tl) /\
  GoodRT lo hi (mkD4 r m tl).
Proof.
  intro Hrt. unfold mkD4.
  destruct (eq0 r); [|destruct (eq1 r); [|destruct (eq2 r)]];
    (cbn [shiftRT GoodRT]; split; [reflexivity | exact Hrt]).
Qed.

Lemma mkD8_shift base fc0 lo hi r m tl :
  GoodRT lo hi tl -> lo + rtLen tl + 1 < 500 -> 500 <= hi ->
  mkD8 r m (shiftRT base fc0 tl) = shiftRT base fc0 (mkD8 r m tl).
Proof.
  intros Hrt Hlo Hhi. unfold mkD8.
  destruct (eq0 r); [reflexivity|].
  destruct (eq4 r); [reflexivity|].
  destruct (r =? 6); [reflexivity|].
  destruct (eq7 r); [reflexivity|].
  cbn [shiftRT].
  rewrite (proj1 (rtapeToStack_shift base fc0 tl lo hi Hrt Hlo Hhi)), pushDig8_shift.
  reflexivity.
Qed.

Lemma splitHead11_shift base fc0 lo hi rt :
  GoodRT lo hi rt -> lo + rtLen rt + 1 < 500 -> 500 <= hi ->
  fst (splitHead11 (shiftRT base fc0 rt)) = fst (splitHead11 rt) /\
  snd (splitHead11 (shiftRT base fc0 rt)) = shiftStack base fc0 (snd (splitHead11 rt)) /\
  GoodS (lo + rtLen rt + 1) hi (snd (splitHead11 rt)).
Proof.
  intros Hrt Hlo Hhi. destruct rt as [km|tg k t2|n s]; cbn [shiftRT splitHead11 rtLen fst snd GoodRT] in *.
  - assert (Hwt : isWallTail wallTail = true) by reflexivity.
    assert (Has : AllSmall 0 wallTail) by (apply AllSmall_of_isWallTail, Hwt).
    cbn [shiftStack GoodS]. split; [reflexivity | split; [reflexivity | split]].
    + destruct Hrt; [left; nlia | right; split; [exact H | exact Hwt]].
    + apply AllSmall_toGoodS. eapply AllSmall_mono; [|exact Has]; nlia.
  - destruct (rtapeToStack_shift base fc0 t2 lo hi Hrt ltac:(nlia) Hhi) as [H1 H2].
    rewrite H1, tagToStack_shift.
    repeat split. eapply GoodS_mono; [| |apply GoodS_tagToStack, H2]; nlia.
  - repeat split. eapply GoodS_mono; [| |exact Hrt]; nlia.
Qed.

Lemma isRawSafe_shift base fc0 rt :
  isRawSafe (shiftRT base fc0 rt) = isRawSafe rt.
Proof. destruct rt; cbn [shiftRT isRawSafe]; try reflexivity. rewrite startsWith00_shift. reflexivity. Qed.

Lemma absorbRT_shift base fc0
    (Hfc0 : FChainOK fc0) (Hc0 : fcCOut fc0 = 141)
    (Ha0 : fcTopAr fc0 = 5) (Hr0 : fcTopRm1 fc0 = 7) :
  forall rt fc lo hi,
    FChainOK fc -> hasRefFC fc = true -> GoodRT lo hi rt -> lo + 1 < 500 -> 501 <= hi ->
    fst (absorbRT (shiftFC fc0 fc) (shiftRT base fc0 rt)) = shiftFC fc0 (fst (absorbRT fc rt)) /\
    snd (absorbRT (shiftFC fc0 fc) (shiftRT base fc0 rt)) = shiftRT base fc0 (snd (absorbRT fc rt)).
Proof.
  induction rt as [km|tg m tl IH|m s]; intros fc lo hi Hok Href Hrt Hlo Hhi;
    cbn [shiftRT absorbRT GoodRT] in *.
  - split; reflexivity.
  - destruct (shiftFC_props fc0 Hfc0 Hc0 Ha0 Hr0 fc Hok Href) as [_ [IHc _]].
    destruct tg; try (split; reflexivity).
    + rewrite IHc.
      destruct (eq0_spec ((fcCOut fc + m) mod 2)) as [Hmod|Hmod]; [|split; reflexivity].
      rewrite <- shiftFC_push2 by exact Href.
      apply (IH (fcPush2 fc m) lo hi);
        [apply fcPush2_ok; assumption | apply hasRefFC_push2, Href | exact Hrt | exact Hlo | exact Hhi].
    + rewrite IHc.
      destruct (N.leb_spec0 2 m) as [Hm2|Hm2]; [|cbn [andb]; split; reflexivity].
      cbn [andb].
      destruct (eq0_spec ((fcCOut fc + (m - 2)) mod 4)) as [Hmod|Hmod]; [|split; reflexivity].
      rewrite <- shiftFC_push4.
      apply (IH (fcPush4 fc m) lo hi);
        [apply fcPush4_ok; assumption | apply hasRefFC_push4, Href | exact Hrt | exact Hlo | exact Hhi].
  - destruct (push11L_shift base fc0 lo hi m s Hrt Hlo ltac:(nlia)) as [Hp1 Hp2].
    rewrite Hp1.
    pose proof (absorbSlots_shift base fc0 Hfc0 Hc0 Ha0 Hr0 (push11L m s) fc Hok Href) as Hab.
    destruct (absorbSlots fc (push11L m s)) as [fc' s'] eqn:Ha1.
    destruct (absorbSlots (shiftFC fc0 fc) (shiftStack base fc0 (push11L m s))) as [fc'' s''] eqn:Ha2.
    cbn [fst snd] in Hab. destruct Hab as [_ [_ [Hfc' [Hs' Hgs]]]].
    subst fc'' s''. cbn [fst snd].
    split; [reflexivity | apply (stackToRTape_shift base fc0 s' 0 (lo + 1) hi (Hgs _ _ Hp2) Hlo Hhi)].
Qed.

Lemma tryFinishAtTop_shift base fc0
    (Hfc0 : FChainOK fc0) (Hc0 : fcCOut fc0 = 141)
    (Ha0 : fcTopAr fc0 = 5) (Hr0 : fcTopRm1 fc0 = 7)
    lo hi fc L (Hok : FChainOK fc) (Href : hasRefFC fc = true)
    (Hcv : fcCOut fc < 65536) (Hb : GoodS lo hi L) (Hlo : lo < 500) (Hhi : 540 <= hi) :
  match tryFinishAtTop fc L, tryFinishAtTop (shiftFC fc0 fc) (shiftStack base fc0 L) with
  | None, None => True
  | Some d, Some d' => d' = shiftBS base fc0 d
  | _, _ => False
  end.
Proof.
  destruct (shiftFC_props fc0 Hfc0 Hc0 Ha0 Hr0 fc Hok Href) as [_ [IHc _]].
  unfold tryFinishAtTop; cbv zeta. rewrite IHc.
  pose proof (popRun11L_shift base fc0 lo hi L 0 Hb Hlo ltac:(nlia)) as Hp.
  destruct (popRun11L L 0) as [m1 ptl1] eqn:Hp1.
  destruct (popRun11L (shiftStack base fc0 L) 0) as [m2 ptl2] eqn:Hp2.
  cbn [r11_cnt r11_tl] in Hp. destruct Hp as [-> [-> Hptl]].
  destruct (eq0_spec (fcCOut fc)) as [Hc0'|Hc0']; [exact I|].
  pose proof (bitsLen_bitsOfN_pow 16 (fcCOut fc - 1) ltac:(nlia)) as Hbl.
  pose proof (addCarryBits_shift base fc0 (bitsOfN (fcCOut fc - 1)) 0 1 (fcCOut fc) lo (hi - 1) ptl1 Hptl Hlo ltac:(nlia)) as Hac.
  destruct (addCarryBits (bitsOfN (fcCOut fc - 1)) 0 1 (fcCOut fc) ptl1) as [u1 rtl1] eqn:Ha1.
  destruct (addCarryBits (bitsOfN (fcCOut fc - 1)) 0 1 (fcCOut fc) (shiftStack base fc0 ptl1)) as [u2 rtl2] eqn:Ha2.
  cbn [cr_used cr_tl] in Hac. destruct Hac as [-> [-> Hrtl]].
  cbn [cr_used cr_tl]. destruct (u1 =? fcCOut fc); [|exact I].
  rewrite push11Count_shift.
  pose proof (absorbSlots_shift base fc0 Hfc0 Hc0 Ha0 Hr0 (push11Count m1 rtl1) fc Hok Href) as Hab.
  destruct (absorbSlots fc (push11Count m1 rtl1)) as [fc1 s1] eqn:Hab1.
  destruct (absorbSlots (shiftFC fc0 fc) (shiftStack base fc0 (push11Count m1 rtl1))) as [fc2 s2] eqn:Hab2.
  cbn [fst snd] in Hab. destruct Hab as [_ [_ [-> [-> Hgs]]]].
  cbn [shiftBS]. f_equal.
  apply (stackToRTape_shift base fc0 s1 0 lo (hi - 1 - (2 * bitsLen (bitsOfN (fcCOut fc - 1)) + 1))
           (Hgs _ _ (GoodS_push11Count _ _ _ _ Hrtl)) Hlo ltac:(nlia)).
Qed.

(* ========================================================================== *)
(* Section 3: GoodRT & rtLen Bounds for stackToRTape / mkD2/4/8               *)
(* ========================================================================== *)

Lemma GoodRT_pushRepTag0 t lo hi k :
  forall acc, GoodRT lo hi acc -> GoodRT lo hi (pushRepTag0 t k acc).
Proof.
  unfold pushRepTag0. induction k using N.peano_ind; intros acc H.
  - cbn [N.iter]. exact H.
  - rewrite N.iter_succ. apply IHk, H.
Qed.

Lemma GoodRT_pushRepTag t m lo hi k acc :
  GoodRT lo hi acc -> GoodRT lo hi (pushRepTag t m k acc).
Proof. unfold pushRepTag. destruct (eq0 k); [exact id | apply GoodRT_pushRepTag0]. Qed.

Lemma GoodRT_pushWLFlat0 lo hi k :
  forall acc, GoodRT lo hi acc -> GoodRT lo hi (pushWLFlat0 k acc).
Proof.
  unfold pushWLFlat0. induction k using N.peano_ind; intros acc H.
  - cbn [N.iter]. exact H.
  - rewrite N.iter_succ. apply IHk, H.
Qed.

Lemma GoodRT_pushWLFlat mAcc lo hi k acc :
  GoodRT lo hi acc -> GoodRT lo hi (pushWLFlat mAcc k acc).
Proof. unfold pushWLFlat. destruct (eq0 k); [exact id | apply GoodRT_pushWLFlat0]. Qed.

Lemma GoodRT_stackToRTape_n lo hi :
  forall n s mAcc, (stackDepth s <= n)%nat ->
    GoodS lo hi s -> 1 <= hi -> GoodRT lo (hi - 1) (stackToRTape mAcc s).
Proof.
  induction n as [|n IH]; intros s mAcc Hdep H Hhi;
    destruct s as [|z a k rest|km wt|km wt|fc]; cbn [stackDepth] in Hdep;
    try lia;
    try (cbn [stackToRTape GoodRT]; exact I).
  - cbn [GoodS] in H. cbn [stackToRTape].
    destruct (eq1 z && eq1 a); [apply IH; [lia | exact H | exact Hhi]|].
    destruct (eq4 z && eq1 a && (k <=? 16)); [apply GoodRT_pushRepTag, IH; [lia | exact H | exact Hhi]|].
    destruct (eq1 z && eq4 a && (k <=? 16)); [apply GoodRT_pushRepTag, IH; [lia | exact H | exact Hhi]|].
    destruct (eq4 z && eq4 a && eq0 k); [apply IH; [lia | exact H | exact Hhi]|].
    destruct (eq7 z && eq1 a && eq0 k); [apply IH; [lia | exact H | exact Hhi]|].
    destruct (eq1 z && eq7 a && eq0 k); [apply IH; [lia | exact H | exact Hhi]|].
    destruct (eq7 z && eq4 a && eq0 k); [apply IH; [lia | exact H | exact Hhi]|].
    destruct (eq4 z && eq7 a && eq0 k); [apply IH; [lia | exact H | exact Hhi]|].
    destruct ((z =? 10) && eq1 a && eq0 k); [apply IH; [lia | exact H | exact Hhi]|].
    destruct (eq1 z && (a =? 10) && eq0 k); [apply IH; [lia | exact H | exact Hhi]|].
    destruct (eq1 z && eq2 a && eq0 k); [|cbn [GoodRT GoodS]; eapply GoodS_mono; [| |exact H]; nlia].
    destruct rest as [|z2 a2 k2 rest2| | |];
      try now exact (GoodS_mono lo lo hi (hi - 1) _ ltac:(nlia) ltac:(nlia) H).
    cbn [stackDepth] in Hdep. cbn [GoodS] in H.
    destruct (eq2 z2 && eq1 a2 && eq0 k2);
      [apply IH; [lia | exact H | exact Hhi] | exact (GoodS_mono lo lo hi (hi - 1) _ ltac:(nlia) ltac:(nlia) H)].
  - cbn [GoodS] in H. destruct H as [Hk Hbt]. cbn [stackToRTape].
    destruct (isWallTail wt).
    + destruct (eq0 mAcc); cbn [GoodRT].
      * destruct Hk as [H1 | [H1 _]]; [left; exact H1 | right; nlia].
      * destruct (eq0_spec km) as [->|Hkm0]; cbn [GoodRT].
        -- assert (Hwt : isWallTail wallTail = true) by reflexivity.
           apply AllSmall_toGoodS. eapply AllSmall_mono; [|apply AllSmall_of_isWallTail, Hwt]; nlia.
        -- destruct Hk as [H1 | [H1 _]]; [left; nlia | right; nlia].
    + destruct (km <=? 16).
      * apply GoodRT_pushWLFlat, IH; [lia | exact Hbt | exact Hhi].
      * cbn [GoodRT GoodS]. split; [destruct Hk as [H1 | [H1 H2]]; [left; exact H1 | discriminate] | eapply GoodS_mono; [| |exact Hbt]; nlia].
  - cbn [stackToRTape GoodRT]. eapply GoodS_mono; [| |exact H]; nlia.
Qed.

Lemma GoodRT_stackToRTape lo hi s mAcc :
  GoodS lo hi s -> 1 <= hi -> GoodRT lo (hi - 1) (stackToRTape mAcc s).
Proof. intros. apply (GoodRT_stackToRTape_n lo hi (stackDepth s)); auto. Qed.

Lemma rtLen_pushRepTag0 t k :
  forall acc, rtLen (pushRepTag0 t k acc) = rtLen acc + k.
Proof.
  unfold pushRepTag0. induction k using N.peano_ind; intro acc.
  - cbn [N.iter]. nlia.
  - rewrite N.iter_succ. cbn [rtLen]. rewrite IHk. nlia.
Qed.

Lemma rtLen_pushRepTag t m k acc :
  rtLen (pushRepTag t m k acc) = rtLen acc + k.
Proof.
  unfold pushRepTag. destruct (eq0_spec k) as [->|Hk0]; [nlia|].
  cbn [rtLen]. rewrite rtLen_pushRepTag0. nlia.
Qed.

Lemma rtLen_pushWLFlat0 k :
  forall acc, rtLen (pushWLFlat0 k acc) = rtLen acc + 2 * k.
Proof.
  unfold pushWLFlat0. induction k using N.peano_ind; intro acc.
  - cbn [N.iter]. nlia.
  - rewrite N.iter_succ. cbn [rtLen]. rewrite IHk. nlia.
Qed.

Lemma rtLen_pushWLFlat mAcc k acc :
  rtLen (pushWLFlat mAcc k acc) = rtLen acc + 2 * k.
Proof.
  unfold pushWLFlat. destruct (eq0_spec k) as [->|Hk0]; [nlia|].
  cbn [rtLen]. rewrite rtLen_pushWLFlat0. nlia.
Qed.

Lemma rtLen_mkD2 r m tl : rtLen (mkD2 r m tl) <= rtLen tl + 1.
Proof.
  unfold mkD2. destruct (eq0 r); [|cbn [rtLen]; nlia].
  destruct (eq2 m); [|cbn [rtLen]; nlia].
  destruct tl as [|tg m1 tl1|]; try (cbn [rtLen]; nlia).
  destruct tg; try (cbn [rtLen]; nlia).
  destruct (eq1 m1); [|cbn [rtLen]; nlia].
  destruct tl1 as [| |n s]; cbn [rtLen]; try nlia.
  destruct (eq0 n && isWallTail s); cbn [rtLen]; nlia.
Qed.

Lemma rtLen_mkD4 r m tl : rtLen (mkD4 r m tl) = rtLen tl + 1.
Proof. unfold mkD4. destruct (eq0 r); [|destruct (eq1 r); [|destruct (eq2 r)]]; reflexivity. Qed.

Lemma rtLen_mkD8 r m tl : rtLen (mkD8 r m tl) <= rtLen tl + 1.
Proof.
  unfold mkD8. destruct (eq0 r); [|destruct (eq4 r); [|destruct (r =? 6); [|destruct (eq7 r)]]];
    cbn [rtLen]; nlia.
Qed.

(* ========================================================================== *)
(* Section 4: pushR2RevList, pushWLOutRev, run*Rip & stepRip_shift            *)
(* ========================================================================== *)

Lemma pushR2RevList_shift base fc0 :
  forall rs s, pushR2RevList rs (shiftStack base fc0 s) = shiftStack base fc0 (pushR2RevList rs s).
Proof.
  induction rs as [|r rs IH]; intro s; cbn [pushR2RevList fold_left]; [reflexivity|].
  rewrite pushDig2_shift. apply IH.
Qed.

Lemma GoodS_pushR2RevList lo hi :
  forall rs s, GoodS lo hi s -> GoodS lo hi (pushR2RevList rs s).
Proof.
  induction rs as [|r rs IH]; intros s H; cbn [pushR2RevList fold_left]; [exact H|].
  apply IH, GoodS_pushDig2, H.
Qed.

Lemma push11L_pushDig2_shift base fc0 lo hi n st s :
  GoodS lo hi s -> lo + 1 < 500 -> 500 <= hi ->
  push11L n (pushDig2 st (shiftStack base fc0 s)) = shiftStack base fc0 (push11L n (pushDig2 st s)) /\
  GoodS (lo + 1) hi (push11L n (pushDig2 st s)).
Proof.
  intros Hb Hlo Hhi. rewrite pushDig2_shift.
  apply push11L_shift; [apply GoodS_pushDig2, Hb | exact Hlo | exact Hhi].
Qed.

Lemma push11L_pushDig4_shift base fc0 lo hi n st s :
  GoodS lo hi s -> lo + 1 < 500 -> 500 <= hi ->
  push11L n (pushDig4 st (shiftStack base fc0 s)) = shiftStack base fc0 (push11L n (pushDig4 st s)) /\
  GoodS (lo + 1) hi (push11L n (pushDig4 st s)).
Proof.
  intros Hb Hlo Hhi. rewrite pushDig4_shift.
  apply push11L_shift; [apply GoodS_pushDig4, Hb | exact Hlo | exact Hhi].
Qed.

Lemma push11L_pushDig22_shift base fc0 lo hi n st1 st2 s :
  GoodS lo hi s -> lo + 1 < 500 -> 500 <= hi ->
  push11L n (pushDig2 st1 (pushDig2 st2 (shiftStack base fc0 s))) =
    shiftStack base fc0 (push11L n (pushDig2 st1 (pushDig2 st2 s))) /\
  GoodS (lo + 1) hi (push11L n (pushDig2 st1 (pushDig2 st2 s))).
Proof.
  intros Hb Hlo Hhi. rewrite !pushDig2_shift.
  apply push11L_shift; [apply GoodS_pushDig2, GoodS_pushDig2, Hb | exact Hlo | exact Hhi].
Qed.

Lemma push11L_pushDig42_shift base fc0 lo hi n st1 st2 s :
  GoodS lo hi s -> lo + 1 < 500 -> 500 <= hi ->
  push11L n (pushDig4 st1 (pushDig2 st2 (shiftStack base fc0 s))) =
    shiftStack base fc0 (push11L n (pushDig4 st1 (pushDig2 st2 s))) /\
  GoodS (lo + 1) hi (push11L n (pushDig4 st1 (pushDig2 st2 s))).
Proof.
  intros Hb Hlo Hhi. rewrite pushDig2_shift, pushDig4_shift.
  apply push11L_shift; [apply GoodS_pushDig4, GoodS_pushDig2, Hb | exact Hlo | exact Hhi].
Qed.

Lemma push11L_d2_2_d2_shift base fc0 lo hi n st1 st2 s :
  GoodS lo hi s -> lo + 2 < 500 -> 500 <= hi ->
  push11L n (pushDig2 st1 (push11L 2 (pushDig2 st2 (shiftStack base fc0 s)))) =
    shiftStack base fc0 (push11L n (pushDig2 st1 (push11L 2 (pushDig2 st2 s)))) /\
  GoodS (lo + 2) hi (push11L n (pushDig2 st1 (push11L 2 (pushDig2 st2 s)))).
Proof.
  intros Hb Hlo Hhi.
  edestruct (push11L_pushDig2_shift base fc0 lo hi 2 st2 s Hb ltac:(nlia) Hhi) as [H1 H1G].
  rewrite H1.
  edestruct (push11L_pushDig2_shift base fc0 (lo + 1) hi n st1 _ H1G ltac:(nlia) Hhi) as [H2 H2G].
  split; [exact H2 | eapply GoodS_mono; [| |exact H2G]; nlia].
Qed.

Lemma pushWLOutRev_shift base fc0 :
  forall rs s lo hi,
    GoodS lo hi s -> lo + 2 * N.of_nat (length rs) < 500 -> 500 <= hi ->
    pushWLOutRev rs (shiftStack base fc0 s) = shiftStack base fc0 (pushWLOutRev rs s) /\
    GoodS (lo + 2 * N.of_nat (length rs)) hi (pushWLOutRev rs s).
Proof.
  induction rs as [|[r0 r1] rs IH]; intros s lo hi Hb Hlo Hhi;
    cbn [pushWLOutRev fold_left length] in *.
  - rewrite N.add_0_r. split; [reflexivity | exact Hb].
  - edestruct (push11L_d2_2_d2_shift base fc0 lo hi 1 r0 r1 s Hb ltac:(nlia) Hhi) as [H1 H1G].
    rewrite H1.
    destruct (IH _ (lo + 2) hi H1G ltac:(nlia) Hhi) as [H2 H2G].
    split; [exact H2 | eapply GoodS_mono; [| |exact H2G]; nlia].
Qed.

Lemma run41Rip_iter j : forall c rs,
  fst (N.iter j run41RipStep (c, rs)) <= c /\
  N.of_nat (length (snd (N.iter j run41RipStep (c, rs)))) = N.of_nat (length rs) + j.
Proof.
  induction j using N.peano_ind; intros c rs.
  - cbn [N.iter fst snd]. nlia.
  - rewrite N.iter_succ. destruct (IHj c rs) as [Hc Hl].
    destruct (N.iter j run41RipStep (c, rs)) as [c' rs'].
    cbn [run41RipStep fst snd length] in *. nlia.
Qed.

Lemma run41Rip_props j c :
  fst (run41Rip j c) <= c /\ N.of_nat (length (snd (run41Rip j c))) = j.
Proof.
  unfold run41Rip. destruct (run41Rip_iter j c []) as [H1 H2].
  cbn [length] in H2. split; nlia.
Qed.

Lemma run14Rip_iter j : forall c rs,
  fst (N.iter j run14RipStep (c, rs)) <= c + 1 /\
  N.of_nat (length (snd (N.iter j run14RipStep (c, rs)))) = N.of_nat (length rs) + j.
Proof.
  induction j using N.peano_ind; intros c rs.
  - cbn [N.iter fst snd]. nlia.
  - rewrite N.iter_succ. destruct (IHj c rs) as [Hc Hl].
    destruct (N.iter j run14RipStep (c, rs)) as [c' rs'].
    cbn [run14RipStep fst snd length] in *. nlia.
Qed.

Lemma run14Rip_props j c :
  fst (run14Rip j c) <= c + 1 /\ N.of_nat (length (snd (run14Rip j c))) = j.
Proof.
  unfold run14Rip. destruct (run14Rip_iter j c []) as [H1 H2].
  cbn [length] in H2. split; nlia.
Qed.

Lemma runWLRip_iter j : forall c rs,
  fst (N.iter j runWLRipStep (c, rs)) <= N.max c 2 /\
  N.of_nat (length (snd (N.iter j runWLRipStep (c, rs)))) = N.of_nat (length rs) + j.
Proof.
  induction j using N.peano_ind; intros c rs.
  - cbn [N.iter fst snd]. nlia.
  - rewrite N.iter_succ. destruct (IHj c rs) as [Hc Hl].
    destruct (N.iter j runWLRipStep (c, rs)) as [c' rs'].
    cbn [runWLRipStep fst snd length] in *. nlia.
Qed.

Lemma runWLRip_props j c :
  fst (runWLRip j c) <= N.max c 2 /\ N.of_nat (length (snd (runWLRip j c))) = j.
Proof.
  unfold runWLRip. destruct (runWLRip_iter j c []) as [H1 H2].
  cbn [length] in H2. split; nlia.
Qed.

Fixpoint ripCap (s : Stack) : N :=
  match s with
  | SNil => 0
  | SFCR _ => 0
  | SWR _ tl => ripCap tl + 1
  | SBr _ _ _ tl => ripCap tl + 2
  | SWL km tl => ripCap tl + (if isWallTail tl then 225 else 2 * km + 6)
  end.

Fixpoint sum11 (s : Stack) : N :=
  match s with
  | SNil => 0
  | SFCR _ => 0
  | SWR _ tl => sum11 tl
  | SWL _ tl => 2 + sum11 tl
  | SBr z a k tl => (if eq1 z && eq1 a then k + 1 else 0) + sum11 tl
  end.

Definition ripModeVal (m : RipMode) : N :=
  match m with
  | RMS0 m c => m + c
  | RMS1 c => c
  | RMS2 c => c
  | RMAfter14 m c => m + c
  | RMAfter12 m c => m + c
  end.

Lemma stackLen_wallBaseSt1 km : stackLen (wallBaseSt1 km) <= 11.
Proof.
  unfold wallBaseSt1, pushWLOpt. destruct (eq0 km); cbn [pushWL wallTail stackLen]; nlia.
Qed.

Lemma wallBaseSt1_shiftK base fc0 lo hi km :
  (km <= lo \/ hi <= km) -> lo < 500 -> 501 <= hi ->
  wallBaseSt1 (shiftK base km) = shiftStack base fc0 (wallBaseSt1 km) /\
  GoodS lo (hi - 1) (wallBaseSt1 km).
Proof.
  intros Hk Hlo Hhi. destruct Hk as [Hklo | Hkhi].
  - rewrite shiftK_of_lt by nlia.
    assert (Hwt : isWallTail wallTail = true) by reflexivity.
    assert (Has : AllSmall lo wallTail) by (eapply AllSmall_mono; [|apply AllSmall_of_isWallTail, Hwt]; nlia).
    unfold wallBaseSt1, pushWLOpt.
    destruct (eq0_spec km) as [->|Hkm0].
    + unfold wallTail; cbn [shiftStack GoodS]. split; [reflexivity | exact I].
    + unfold wallTail; cbn [pushWL shiftStack GoodS]. rewrite shiftK_of_lt by nlia.
      split; [reflexivity | split; [left; nlia | exact I]].
  - rewrite shiftK_of_ge by nlia.
    destruct (wallBaseSt1_shift base fc0 hi km Hkhi Hhi) as [H1 H2].
    split; [exact H1 | eapply GoodS_mono; [| |exact H2]; nlia].
Qed.

Lemma stepRip_shift base fc0 :
  forall s mode lo hi,
    GoodS lo hi s -> lo + ripCap s < 500 -> 550 <= hi ->
    ripModeVal mode + sum11 s + 4 * stackLen s < 16384 ->
    (stepRip (shiftStack base fc0 s) mode).(ro_ok) = (stepRip s mode).(ro_ok) /\
    (stepRip (shiftStack base fc0 s) mode).(ro_tl) = shiftStack base fc0 (stepRip s mode).(ro_tl) /\
    GoodS (lo + ripCap s) (hi - 45) (stepRip s mode).(ro_tl).
Proof.
  induction s as [|z a k rest IH|km wt IH|km wt _|fc]; intros mode lo hi Hb Hlo Hhi Hc;
    cbn [shiftStack ripCap sum11 stackLen] in *;
    try (cbn [stepRip ro_ok ro_tl]; repeat split; exact I).
  - (* SBr z a k rest *)
    cbn [GoodS] in Hb. cbn [stepRip].
    destruct mode as [m cIn|cIn|cIn|m cIn|m cIn]; cbn [ripModeVal] in Hc.
    + (* RMS0 m cIn *)
      destruct (eq1 z && eq1 a).
      { destruct (IH (RMS0 (m + k + 1) cIn) lo hi Hb ltac:(nlia) Hhi ltac:(cbn [ripModeVal]; nlia)) as [H1 [H2 H3]].
        repeat split; try assumption. eapply GoodS_mono; [| |exact H3]; nlia. }
      destruct (eq4 z && eq1 a).
      { cbv zeta. destruct (eq0 k).
        - destruct (IH (RMS0 0 ((m + cIn) / 2)) lo hi Hb ltac:(nlia) Hhi ltac:(cbn [ripModeVal]; nlia)) as [H1 [H2 H3]].
          rewrite H1. destruct (stepRip rest (RMS0 0 ((m + cIn) / 2))).(ro_ok); [|repeat split; exact I].
          cbn [ro_ok ro_tl]. rewrite H2.
          edestruct (push11L_pushDig2_shift base fc0 (lo + ripCap rest) (hi - 45) m ((m + cIn) mod 2) _ H3 ltac:(nlia) ltac:(nlia)) as [Hp1 Hp2].
          repeat split; [exact Hp1 | eapply GoodS_mono; [| |exact Hp2]; nlia].
        - pose proof (run41Rip_props k ((m + cIn) / 2)) as [Hrc _].
          destruct (run41Rip k ((m + cIn) / 2)) as [cOut rs]. cbn [fst] in Hrc.
          destruct (IH (RMS0 0 cOut) lo hi Hb ltac:(nlia) Hhi ltac:(cbn [ripModeVal]; nlia)) as [H1 [H2 H3]].
          rewrite H1. destruct (stepRip rest (RMS0 0 cOut)).(ro_ok); [|repeat split; exact I].
          cbn [ro_ok ro_tl]. rewrite H2, pushR2RevList_shift.
          edestruct (push11L_pushDig2_shift base fc0 (lo + ripCap rest) (hi - 45) m ((m + cIn) mod 2) _
                      (GoodS_pushR2RevList _ _ rs _ H3) ltac:(nlia) ltac:(nlia)) as [Hp1 Hp2].
          repeat split; [exact Hp1 | eapply GoodS_mono; [| |exact Hp2]; nlia]. }
      destruct (eq4 z && eq4 a && eq0 k).
      { cbv zeta.
        destruct (IH (RMS1 ((1 + (m + cIn) / 2) / 2)) lo hi Hb ltac:(nlia) Hhi ltac:(cbn [ripModeVal]; nlia)) as [H1 [H2 H3]].
        rewrite H1. destruct (stepRip rest _).(ro_ok); [|repeat split; exact I].
        cbn [ro_ok ro_tl]. rewrite H2.
        edestruct push11L_pushDig22_shift as [Hp1 Hp2]; [exact H3 | nlia | nlia |].
        repeat split; [exact Hp1 | eapply GoodS_mono; [| |exact Hp2]; nlia]. }
      destruct (eq1 z && eq4 a).
      { destruct (eq0 k).
        - destruct (IH (RMAfter14 m cIn) lo hi Hb ltac:(nlia) Hhi ltac:(cbn [ripModeVal]; nlia)) as [H1 [H2 H3]].
          repeat split; try assumption. eapply GoodS_mono; [| |exact H3]; nlia.
        - cbv zeta.
          pose proof (run14Rip_props k ((1 + (m + 1) + cIn) / 2)) as [Hrc _].
          destruct (run14Rip k ((1 + (m + 1) + cIn) / 2)) as [cOut rs]. cbn [fst] in Hrc.
          destruct (IH (RMS1 cOut) lo hi Hb ltac:(nlia) Hhi ltac:(cbn [ripModeVal]; nlia)) as [H1 [H2 H3]].
          rewrite H1. destruct (stepRip rest (RMS1 cOut)).(ro_ok); [|repeat split; exact I].
          cbn [ro_ok ro_tl]. rewrite H2, pushR2RevList_shift.
          edestruct push11L_pushDig2_shift as [Hp1 Hp2]; [apply GoodS_pushR2RevList, H3 | nlia | nlia |].
          repeat split; [exact Hp1 | eapply GoodS_mono; [| |exact Hp2]; nlia]. }
      destruct (eq7 z && eq1 a && eq0 k && (2 <=? m)).
      { cbv zeta.
        destruct (IH (RMS0 0 ((m - 2 + cIn) / 4)) lo hi Hb ltac:(nlia) Hhi ltac:(cbn [ripModeVal]; nlia)) as [H1 [H2 H3]].
        rewrite H1. destruct (stepRip rest _).(ro_ok); [|repeat split; exact I].
        cbn [ro_ok ro_tl]. rewrite H2.
        edestruct push11L_pushDig4_shift as [Hp1 Hp2]; [exact H3 | nlia | nlia |].
        repeat split; [exact Hp1 | eapply GoodS_mono; [| |exact Hp2]; nlia]. }
      destruct (eq7 z && eq4 a && eq0 k && (2 <=? m)).
      { cbv zeta.
        destruct (IH (RMS1 ((1 + (m - 2 + cIn) / 4) / 2)) lo hi Hb ltac:(nlia) Hhi ltac:(cbn [ripModeVal]; nlia)) as [H1 [H2 H3]].
        rewrite H1. destruct (stepRip rest _).(ro_ok); [|repeat split; exact I].
        cbn [ro_ok ro_tl]. rewrite H2.
        edestruct push11L_pushDig42_shift as [Hp1 Hp2]; [exact H3 | nlia | nlia |].
        repeat split; [exact Hp1 | eapply GoodS_mono; [| |exact Hp2]; nlia]. }
      destruct (eq1 z && eq2 a && eq0 k).
      { destruct (IH (RMAfter12 m cIn) lo hi Hb ltac:(nlia) Hhi ltac:(cbn [ripModeVal]; nlia)) as [H1 [H2 H3]].
        repeat split; try assumption. eapply GoodS_mono; [| |exact H3]; nlia. }
      destruct (eq1 z && eq7 a && eq0 k); [|repeat split; exact I].
      cbv zeta.
      destruct (IH (RMS2 ((1 + (m + 1) + cIn) / 4)) lo hi Hb ltac:(nlia) Hhi ltac:(cbn [ripModeVal]; nlia)) as [H1 [H2 H3]].
      rewrite H1. destruct (stepRip rest _).(ro_ok); [|repeat split; exact I].
      cbn [ro_ok ro_tl]. rewrite H2.
      edestruct push11L_pushDig4_shift as [Hp1 Hp2]; [exact H3 | nlia | nlia |].
      repeat split; [exact Hp1 | eapply GoodS_mono; [| |exact Hp2]; nlia].
    + (* RMS1 cIn *)
      destruct (eq1 z && eq1 a).
      { destruct (IH (RMS0 k cIn) lo hi Hb ltac:(nlia) Hhi ltac:(cbn [ripModeVal]; nlia)) as [H1 [H2 H3]].
        rewrite H1. destruct (stepRip rest _).(ro_ok); [|repeat split; exact I].
        cbn [ro_ok ro_tl]. repeat split; [exact H2 | eapply GoodS_mono; [| |exact H3]; nlia]. }
      destruct (eq1 z && eq4 a); [|repeat split; exact I].
      pose proof (run14Rip_props (k + 1) cIn) as [Hrc _].
      destruct (run14Rip (k + 1) cIn) as [cOut rs]. cbn [fst] in Hrc.
      destruct (IH (RMS1 cOut) lo hi Hb ltac:(nlia) Hhi ltac:(cbn [ripModeVal]; nlia)) as [H1 [H2 H3]].
      rewrite H1. destruct (stepRip rest (RMS1 cOut)).(ro_ok); [|repeat split; exact I].
      cbn [ro_ok ro_tl]. rewrite H2, pushR2RevList_shift.
      repeat split; eapply GoodS_mono; [| |apply GoodS_pushR2RevList, H3]; nlia.
    + (* RMS2 cIn *)
      destruct (eq1 z && eq1 a).
      { destruct (IH (RMS0 k cIn) lo hi Hb ltac:(nlia) Hhi ltac:(cbn [ripModeVal]; nlia)) as [H1 [H2 H3]].
        repeat split; try assumption. eapply GoodS_mono; [| |exact H3]; nlia. }
      destruct (eq1 z && eq4 a); [|repeat split; exact I].
      cbv zeta. destruct (eq0 k).
      * destruct (IH (RMS1 ((1 + cIn) / 2)) lo hi Hb ltac:(nlia) Hhi ltac:(cbn [ripModeVal]; nlia)) as [H1 [H2 H3]].
        rewrite H1. destruct (stepRip rest _).(ro_ok); [|repeat split; exact I].
        cbn [ro_ok ro_tl]. rewrite H2, pushDig2_shift.
        repeat split; eapply GoodS_mono; [| |apply GoodS_pushDig2, H3]; nlia.
      * pose proof (run14Rip_props k ((1 + cIn) / 2)) as [Hrc _].
        destruct (run14Rip k ((1 + cIn) / 2)) as [cOut rs]. cbn [fst] in Hrc.
        destruct (IH (RMS1 cOut) lo hi Hb ltac:(nlia) Hhi ltac:(cbn [ripModeVal]; nlia)) as [H1 [H2 H3]].
        rewrite H1. destruct (stepRip rest (RMS1 cOut)).(ro_ok); [|repeat split; exact I].
        cbn [ro_ok ro_tl]. rewrite H2, pushR2RevList_shift, pushDig2_shift.
        repeat split; eapply GoodS_mono; [| |apply GoodS_pushDig2, GoodS_pushR2RevList, H3]; nlia.
    + (* RMAfter14 m cIn *)
      destruct (eq4 z && eq1 a).
      { cbv zeta. destruct (eq0 k).
        - destruct (IH (RMS0 0 ((m + cIn) / 4)) lo hi Hb ltac:(nlia) Hhi ltac:(cbn [ripModeVal]; nlia)) as [H1 [H2 H3]].
          rewrite H1. destruct (stepRip rest _).(ro_ok); [|repeat split; exact I].
          cbn [ro_ok ro_tl]. rewrite H2.
          edestruct push11L_pushDig4_shift as [Hp1 Hp2]; [exact H3 | nlia | nlia |].
          repeat split; [exact Hp1 | eapply GoodS_mono; [| |exact Hp2]; nlia].
        - pose proof (run41Rip_props k ((m + cIn) / 4)) as [Hrc _].
          destruct (run41Rip k ((m + cIn) / 4)) as [cOut rs]. cbn [fst] in Hrc.
          destruct (IH (RMS0 0 cOut) lo hi Hb ltac:(nlia) Hhi ltac:(cbn [ripModeVal]; nlia)) as [H1 [H2 H3]].
          rewrite H1. destruct (stepRip rest (RMS0 0 cOut)).(ro_ok); [|repeat split; exact I].
          cbn [ro_ok ro_tl]. rewrite H2, pushR2RevList_shift.
          edestruct push11L_pushDig4_shift as [Hp1 Hp2]; [apply GoodS_pushR2RevList, H3 | nlia | nlia |].
          repeat split; [exact Hp1 | eapply GoodS_mono; [| |exact Hp2]; nlia]. }
      destruct (eq4 z && eq4 a && eq0 k).
      { cbv zeta.
        destruct (IH (RMS1 ((1 + (m + cIn) / 4) / 2)) lo hi Hb ltac:(nlia) Hhi ltac:(cbn [ripModeVal]; nlia)) as [H1 [H2 H3]].
        rewrite H1. destruct (stepRip rest _).(ro_ok); [|repeat split; exact I].
        cbn [ro_ok ro_tl]. rewrite H2.
        edestruct push11L_pushDig42_shift as [Hp1 Hp2]; [exact H3 | nlia | nlia |].
        repeat split; [exact Hp1 | eapply GoodS_mono; [| |exact Hp2]; nlia]. }
      cbv zeta. destruct (eq1 z && eq1 a).
      { destruct (IH (RMS0 k ((1 + (m + 1) + cIn) / 2)) lo hi Hb ltac:(nlia) Hhi ltac:(cbn [ripModeVal]; nlia)) as [H1 [H2 H3]].
        rewrite H1. destruct (stepRip rest _).(ro_ok); [|repeat split; exact I].
        cbn [ro_ok ro_tl]. rewrite H2.
        edestruct push11L_pushDig2_shift as [Hp1 Hp2]; [exact H3 | nlia | nlia |].
        repeat split; [exact Hp1 | eapply GoodS_mono; [| |exact Hp2]; nlia]. }
      destruct (eq1 z && eq4 a); [|repeat split; exact I].
      pose proof (run14Rip_props (k + 1) ((1 + (m + 1) + cIn) / 2)) as [Hrc _].
      destruct (run14Rip (k + 1) ((1 + (m + 1) + cIn) / 2)) as [cOut rs]. cbn [fst] in Hrc.
      destruct (IH (RMS1 cOut) lo hi Hb ltac:(nlia) Hhi ltac:(cbn [ripModeVal]; nlia)) as [H1 [H2 H3]].
      rewrite H1. destruct (stepRip rest (RMS1 cOut)).(ro_ok); [|repeat split; exact I].
      cbn [ro_ok ro_tl]. rewrite H2, pushR2RevList_shift.
      edestruct push11L_pushDig2_shift as [Hp1 Hp2]; [apply GoodS_pushR2RevList, H3 | nlia | nlia |].
      repeat split; [exact Hp1 | eapply GoodS_mono; [| |exact Hp2]; nlia].
    + (* RMAfter12 m cIn *)
      destruct (eq2 z && eq1 a && eq0 k); [|repeat split; exact I].
      pose proof (popRun11L_shift base fc0 lo hi rest 0 Hb ltac:(nlia) ltac:(nlia)) as Hp.
      destruct (popRun11L rest 0) as [n1 ptl1] eqn:Hp1.
      destruct (popRun11L (shiftStack base fc0 rest) 0) as [n2 ptl2] eqn:Hp2.
      cbn [r11_cnt r11_tl] in Hp. destruct Hp as [-> [-> Hptl]].
      rewrite startsWith00_shift.
      destruct ((1 <=? n1) || startsWith00 ptl1); [|repeat split; exact I].
      cbv zeta.
      pose proof (bitsLen_bitsOfN_pow 16 (m + 3 + cIn - 1) ltac:(nlia)) as Hbl.
      pose proof (addCarryBits_shift base fc0 (bitsOfN (m + 3 + cIn - 1)) 0 1 (m + 3 + cIn) lo (hi - 1) ptl1 Hptl ltac:(nlia) ltac:(nlia)) as Hac.
      destruct (addCarryBits (bitsOfN (m + 3 + cIn - 1)) 0 1 (m + 3 + cIn) ptl1) as [u1 rtl1] eqn:Ha1.
      destruct (addCarryBits (bitsOfN (m + 3 + cIn - 1)) 0 1 (m + 3 + cIn) (shiftStack base fc0 ptl1)) as [u2 rtl2] eqn:Ha2.
      cbn [cr_used cr_tl] in Hac. destruct Hac as [-> [-> Hrtl]].
      cbn [cr_used cr_tl]. destruct (u1 =? m + 3 + cIn); [|cbn [ro_ok ro_tl]; repeat split; exact I].
      cbn [ro_ok ro_tl].
      destruct (push11L_shift base fc0 lo (hi - 1 - (2 * bitsLen (bitsOfN (m + 3 + cIn - 1)) + 1)) (n1 + (m + 3)) rtl1
                  Hrtl ltac:(nlia) ltac:(nlia)) as [Hp11 Hp11G].
      repeat split; [exact Hp11 | eapply GoodS_mono; [| |exact Hp11G]; nlia].
  - (* SWL km wt *)
    cbn [GoodS] in Hb. destruct Hb as [Hk Hbt]. cbn [stepRip].
    destruct mode as [m cIn|cIn|cIn|m cIn|m cIn]; cbn [ripModeVal] in Hc;
      try (cbn [ro_ok ro_tl]; repeat split; exact I).
    + (* RMS0 m cIn *)
      rewrite isWallTail_shift. destruct (isWallTail wt) eqn:Hwt.
      * destruct Hk as [Hklo | [Hkhi _]].
        -- rewrite shiftK_of_lt by nlia.
           destruct (eq0_spec km) as [->|Hkm0]; [cbn [ro_ok ro_tl]; repeat split; exact I|].
           cbv zeta.
           destruct (wallBaseSt1_shiftK base fc0 lo hi (km - 1) ltac:(left; nlia) ltac:(nlia) ltac:(nlia)) as [Hwb HwbG].
           rewrite shiftK_of_lt in Hwb by nlia.
           pose proof (stackLen_wallBaseSt1 (km - 1)) as Hlen.
           pose proof (addCarryWall_shift_pow base fc0 lo (hi - 1) ((3 + (m + 2 + cIn) / 2) / 2) (wallBaseSt1 (km - 1))
                         ltac:(nlia) HwbG ltac:(nlia) ltac:(nlia)) as [Haw1 [Haw2 HawG]].
           rewrite <- Hwb in Haw1, Haw2.
           destruct (addCarryWall ((3 + (m + 2 + cIn) / 2) / 2) (wallBaseSt1 (km - 1))).(ro_ok);
             [|cbn [ro_ok ro_tl]; repeat split; exact I].
           cbn [ro_ok ro_tl].
           rewrite Haw2 at 1.
           edestruct push11L_d2_2_d2_shift as [Hp1 Hp2]; [exact HawG | nlia | nlia |].
           repeat split; [exact Hp1 | eapply GoodS_mono; [| |exact Hp2]; nlia].
        -- rewrite shiftK_of_ge by nlia.
           destruct (eq0_spec (km + base)) as [H0|H0]; [nlia|].
           destruct (eq0_spec km) as [H1|H1]; [nlia|].
           cbv zeta.
           replace (km + base - 1) with (shiftK base (km - 1)) by (rewrite shiftK_of_ge by nlia; nlia).
           destruct (wallBaseSt1_shiftK base fc0 lo (hi - 1) (km - 1) ltac:(right; nlia) ltac:(nlia) ltac:(nlia)) as [Hwb HwbG].
           pose proof (stackLen_wallBaseSt1 (km - 1)) as Hlen.
           rewrite Hwb.
           pose proof (addCarryWall_shift_pow base fc0 lo (hi - 1 - 1) ((3 + (m + 2 + cIn) / 2) / 2) (wallBaseSt1 (km - 1))
                         ltac:(nlia) HwbG ltac:(nlia) ltac:(nlia)) as [Haw1 [Haw2 HawG]].
           rewrite Haw1.
           destruct (addCarryWall ((3 + (m + 2 + cIn) / 2) / 2) (wallBaseSt1 (km - 1))).(ro_ok); [|cbn [ro_ok ro_tl]; repeat split; exact I].
           cbn [ro_ok ro_tl]. rewrite Haw2.
           edestruct push11L_d2_2_d2_shift as [Hp1 Hp2]; [exact HawG | nlia | nlia |].
           repeat split; [exact Hp1 | eapply GoodS_mono; [| |exact Hp2]; nlia].
      * assert (Hklo : km <= lo) by (destruct Hk as [H1 | [_ H2]]; [exact H1 | rewrite H2 in Hwt; discriminate]).
        rewrite shiftK_of_lt by nlia. cbv zeta.
        pose proof (runWLRip_props km ((3 + (m + 2 + cIn) / 2) / 2)) as [Hrc Hrl].
        destruct (runWLRip km ((3 + (m + 2 + cIn) / 2) / 2)) as [cOut rs]. cbn [fst snd] in Hrc, Hrl.
        destruct (IH (RMS1 cOut) lo hi Hbt ltac:(nlia) Hhi ltac:(cbn [ripModeVal]; nlia)) as [H1 [H2 H3]].
        rewrite H1. destruct (stepRip wt (RMS1 cOut)).(ro_ok); [|cbn [ro_ok ro_tl]; repeat split; exact I].
        cbn [ro_ok ro_tl]. rewrite H2.
        destruct (pushWLOutRev_shift base fc0 rs _ (lo + ripCap wt) (hi - 45) H3 ltac:(nlia) ltac:(nlia)) as [Hpw1 Hpw2].
        rewrite Hpw1.
        edestruct push11L_d2_2_d2_shift as [Hp1 Hp2]; [exact Hpw2 | nlia | nlia |].
        repeat split; [exact Hp1 | eapply GoodS_mono; [| |exact Hp2]; nlia].
    + (* RMS1 cIn *)
      rewrite isWallTail_shift. destruct (isWallTail wt) eqn:Hwt.
      * destruct (wallBaseSt1_shiftK base fc0 lo hi km (match Hk with or_introl h => or_introl h | or_intror (conj h _) => or_intror h end) ltac:(nlia) ltac:(nlia)) as [Hwb HwbG].
        pose proof (stackLen_wallBaseSt1 km) as Hlen.
        rewrite Hwb.
        pose proof (addCarryWall_shift_pow base fc0 lo (hi - 1) cIn (wallBaseSt1 km)
                      ltac:(nlia) HwbG ltac:(nlia) ltac:(nlia)) as [Haw1 [Haw2 HawG]].
        rewrite Haw1.
        destruct (addCarryWall cIn (wallBaseSt1 km)).(ro_ok); [|cbn [ro_ok ro_tl]; repeat split; exact I].
        cbn [ro_ok ro_tl]. repeat split; [exact Haw2 | eapply GoodS_mono; [| |exact HawG]; nlia].
      * assert (Hklo : km <= lo) by (destruct Hk as [H1 | [_ H2]]; [exact H1 | rewrite H2 in Hwt; discriminate]).
        rewrite shiftK_of_lt by nlia.
        pose proof (runWLRip_props (km + 1) cIn) as [Hrc Hrl].
        destruct (runWLRip (km + 1) cIn) as [cOut rs]. cbn [fst snd] in Hrc, Hrl.
        destruct (IH (RMS1 cOut) lo hi Hbt ltac:(nlia) Hhi ltac:(cbn [ripModeVal]; nlia)) as [H1 [H2 H3]].
        rewrite H1. destruct (stepRip wt (RMS1 cOut)).(ro_ok); [|cbn [ro_ok ro_tl]; repeat split; exact I].
        cbn [ro_ok ro_tl]. rewrite H2.
        destruct (pushWLOutRev_shift base fc0 rs _ (lo + ripCap wt) (hi - 45) H3 ltac:(nlia) ltac:(nlia)) as [Hpw1 Hpw2].
        repeat split; [exact Hpw1 | eapply GoodS_mono; [| |exact Hpw2]; nlia].
    + (* RMS2 cIn *)
      rewrite isWallTail_shift. destruct (isWallTail wt) eqn:Hwt.
      * destruct Hk as [Hklo | [Hkhi _]].
        -- rewrite shiftK_of_lt by nlia.
           destruct (eq0_spec km) as [->|Hkm0]; [cbn [ro_ok ro_tl]; repeat split; exact I|].
           cbv zeta.
           destruct (wallBaseSt1_shiftK base fc0 lo hi (km - 1) ltac:(left; nlia) ltac:(nlia) ltac:(nlia)) as [Hwb HwbG].
           rewrite shiftK_of_lt in Hwb by nlia.
           pose proof (stackLen_wallBaseSt1 (km - 1)) as Hlen.
           pose proof (addCarryWall_shift_pow base fc0 lo (hi - 1) ((3 + (1 + cIn) / 2) / 2) (wallBaseSt1 (km - 1))
                         ltac:(nlia) HwbG ltac:(nlia) ltac:(nlia)) as [Haw1 [Haw2 HawG]].
           rewrite <- Hwb in Haw1, Haw2.
           destruct (addCarryWall ((3 + (1 + cIn) / 2) / 2) (wallBaseSt1 (km - 1))).(ro_ok); [|cbn [ro_ok ro_tl]; repeat split; exact I].
           cbn [ro_ok ro_tl].
           rewrite Haw2 at 1.
           edestruct push11L_d2_2_d2_shift as [Hp1 Hp2]; [exact HawG | nlia | nlia |].
           repeat split; [exact Hp1 | eapply GoodS_mono; [| |exact Hp2]; nlia].
        -- rewrite shiftK_of_ge by nlia.
           destruct (eq0_spec (km + base)) as [H0|H0]; [nlia|].
           destruct (eq0_spec km) as [H1|H1]; [nlia|].
           cbv zeta.
           replace (km + base - 1) with (shiftK base (km - 1)) by (rewrite shiftK_of_ge by nlia; nlia).
           destruct (wallBaseSt1_shiftK base fc0 lo (hi - 1) (km - 1) ltac:(right; nlia) ltac:(nlia) ltac:(nlia)) as [Hwb HwbG].
           pose proof (stackLen_wallBaseSt1 (km - 1)) as Hlen.
           rewrite Hwb.
           pose proof (addCarryWall_shift_pow base fc0 lo (hi - 1 - 1) ((3 + (1 + cIn) / 2) / 2) (wallBaseSt1 (km - 1))
                         ltac:(nlia) HwbG ltac:(nlia) ltac:(nlia)) as [Haw1 [Haw2 HawG]].
           rewrite Haw1.
           destruct (addCarryWall ((3 + (1 + cIn) / 2) / 2) (wallBaseSt1 (km - 1))).(ro_ok); [|cbn [ro_ok ro_tl]; repeat split; exact I].
           cbn [ro_ok ro_tl]. rewrite Haw2.
           edestruct push11L_d2_2_d2_shift as [Hp1 Hp2]; [exact HawG | nlia | nlia |].
           repeat split; [exact Hp1 | eapply GoodS_mono; [| |exact Hp2]; nlia].
      * assert (Hklo : km <= lo) by (destruct Hk as [H1 | [_ H2]]; [exact H1 | rewrite H2 in Hwt; discriminate]).
        rewrite shiftK_of_lt by nlia. cbv zeta.
        pose proof (runWLRip_props km ((3 + (1 + cIn) / 2) / 2)) as [Hrc Hrl].
        destruct (runWLRip km ((3 + (1 + cIn) / 2) / 2)) as [cOut rs]. cbn [fst snd] in Hrc, Hrl.
        destruct (IH (RMS1 cOut) lo hi Hbt ltac:(nlia) Hhi ltac:(cbn [ripModeVal]; nlia)) as [H1 [H2 H3]].
        rewrite H1. destruct (stepRip wt (RMS1 cOut)).(ro_ok); [|cbn [ro_ok ro_tl]; repeat split; exact I].
        cbn [ro_ok ro_tl]. rewrite H2.
        destruct (pushWLOutRev_shift base fc0 rs _ (lo + ripCap wt) (hi - 45) H3 ltac:(nlia) ltac:(nlia)) as [Hpw1 Hpw2].
        rewrite Hpw1.
        edestruct push11L_d2_2_d2_shift as [Hp1 Hp2]; [exact Hpw2 | nlia | nlia |].
        repeat split; [exact Hp1 | eapply GoodS_mono; [| |exact Hp2]; nlia].
    + (* RMAfter14 m cIn *)
      cbv zeta. rewrite isWallTail_shift. destruct (isWallTail wt) eqn:Hwt.
      * destruct (wallBaseSt1_shiftK base fc0 lo hi km (match Hk with or_introl h => or_introl h | or_intror (conj h _) => or_intror h end) ltac:(nlia) ltac:(nlia)) as [Hwb HwbG].
        pose proof (stackLen_wallBaseSt1 km) as Hlen.
        rewrite Hwb.
        pose proof (addCarryWall_shift_pow base fc0 lo (hi - 1) ((1 + (m + 1) + cIn) / 2) (wallBaseSt1 km)
                      ltac:(nlia) HwbG ltac:(nlia) ltac:(nlia)) as [Haw1 [Haw2 HawG]].
        rewrite Haw1.
        destruct (addCarryWall ((1 + (m + 1) + cIn) / 2) (wallBaseSt1 km)).(ro_ok); [|cbn [ro_ok ro_tl]; repeat split; exact I].
        cbn [ro_ok ro_tl]. rewrite Haw2.
        edestruct push11L_pushDig2_shift as [Hp1 Hp2]; [exact HawG | nlia | nlia |].
        repeat split; [exact Hp1 | eapply GoodS_mono; [| |exact Hp2]; nlia].
      * assert (Hklo : km <= lo) by (destruct Hk as [H1 | [_ H2]]; [exact H1 | rewrite H2 in Hwt; discriminate]).
        rewrite shiftK_of_lt by nlia.
        pose proof (runWLRip_props (km + 1) ((1 + (m + 1) + cIn) / 2)) as [Hrc Hrl].
        destruct (runWLRip (km + 1) ((1 + (m + 1) + cIn) / 2)) as [cOut rs]. cbn [fst snd] in Hrc, Hrl.
        destruct (IH (RMS1 cOut) lo hi Hbt ltac:(nlia) Hhi ltac:(cbn [ripModeVal]; nlia)) as [H1 [H2 H3]].
        rewrite H1. destruct (stepRip wt (RMS1 cOut)).(ro_ok); [|cbn [ro_ok ro_tl]; repeat split; exact I].
        cbn [ro_ok ro_tl]. rewrite H2.
        destruct (pushWLOutRev_shift base fc0 rs _ (lo + ripCap wt) (hi - 45) H3 ltac:(nlia) ltac:(nlia)) as [Hpw1 Hpw2].
        rewrite Hpw1.
        edestruct push11L_pushDig2_shift as [Hp1 Hp2]; [exact Hpw2 | nlia | nlia |].
        repeat split; [exact Hp1 | eapply GoodS_mono; [| |exact Hp2]; nlia].
Qed.

(* ========================================================================== *)
(* Section 5: brWeight Bounds                                                 *)
(* ========================================================================== *)

Fixpoint brWeight (s : Stack) : N :=
  match s with
  | SNil => 0
  | SFCR _ => 0
  | SWR _ tl => brWeight tl
  | SWL km tl => if isWallTail tl then 2 else 2 * (km + 1) + brWeight tl
  | SBr z a k tl => if eq1 z && eq1 a then brWeight tl else k + 1 + brWeight tl
  end.

Lemma brWeight_coalBr z a k s :
  brWeight (coalBr z a k s) <= brWeight s + (if eq1 z && eq1 a then 0 else k + 1).
Proof.
  destruct s as [|z' a' k' tl| | |]; cbn [coalBr brWeight];
    try (destruct (eq1 z && eq1 a); nlia).
  destruct ((z =? z') && (a =? a')) eqn:Heq.
  - apply andb_true_iff in Heq as [Hz Ha]. apply N.eqb_eq in Hz; apply N.eqb_eq in Ha; subst z' a'.
    cbn [brWeight]. destruct (eq1 z && eq1 a); nlia.
  - cbn [brWeight]. destruct (eq1 z && eq1 a); destruct (eq1 z' && eq1 a'); nlia.
Qed.

Lemma brWeight_decTok z a k s :
  brWeight (decTok z a k s) <= brWeight (SBr z a k s).
Proof.
  unfold decTok. destruct (eq0_spec k) as [->|Hk0]; cbn [brWeight]; destruct (eq1 z && eq1 a); nlia.
Qed.

Lemma brWeight_push11Count m s : brWeight (push11Count m s) <= brWeight s.
Proof.
  unfold push11Count. destruct (eq0 m); [nlia|].
  pose proof (brWeight_coalBr 1 1 (m - 1) s) as H. cbn [eq1 N.eqb Pos.eqb andb] in H. nlia.
Qed.

Lemma brWeight_pushDig2 st s : brWeight (pushDig2 st s) <= brWeight s + 1.
Proof.
  unfold pushDig2. destruct (eq0 st).
  - pose proof (brWeight_coalBr 4 1 0 s) as H. cbn [eq1 N.eqb Pos.eqb andb] in H. nlia.
  - pose proof (brWeight_coalBr 1 4 0 s) as H. cbn [eq1 N.eqb Pos.eqb andb] in H. nlia.
Qed.

Lemma brWeight_pushDig4 st s : brWeight (pushDig4 st s) <= brWeight s + 2.
Proof.
  unfold pushDig4.
  destruct (eq0 st); [pose proof (brWeight_coalBr 7 1 0 s) as H; cbn [eq1 N.eqb Pos.eqb andb] in H; nlia|].
  destruct (eq1 st);
    [pose proof (brWeight_coalBr 1 2 0 (coalBr 2 1 0 s)) as H1;
     pose proof (brWeight_coalBr 2 1 0 s) as H2; cbn [eq1 N.eqb Pos.eqb andb] in H1, H2; nlia|].
  destruct (eq2 st);
    [pose proof (brWeight_coalBr 4 4 0 s) as H; cbn [eq1 N.eqb Pos.eqb andb] in H; nlia|].
  pose proof (brWeight_coalBr 1 7 0 s) as H; cbn [eq1 N.eqb Pos.eqb andb] in H; nlia.
Qed.

Lemma brWeight_pushDig8 st s : brWeight (pushDig8 st s) <= brWeight s + 2.
Proof.
  unfold pushDig8.
  repeat match goal with |- context [if ?b then _ else _] => destruct b end;
    match goal with
    | |- brWeight (coalBr ?z1 ?a1 ?k1 (coalBr ?z2 ?a2 ?k2 ?t)) <= _ =>
        pose proof (brWeight_coalBr z1 a1 k1 (coalBr z2 a2 k2 t)) as H1;
        pose proof (brWeight_coalBr z2 a2 k2 t) as H2;
        cbn [eq1 N.eqb Pos.eqb andb] in H1, H2; nlia
    | |- brWeight (coalBr ?z ?a ?k ?t) <= _ =>
        pose proof (brWeight_coalBr z a k t) as H1;
        cbn [eq1 N.eqb Pos.eqb andb] in H1; nlia
    end.
Qed.

Lemma brWeight_coal14 s : brWeight (coal14 s) <= brWeight s + 1.
Proof.
  destruct s as [|z a k tl| | |]; cbn [coal14 brWeight eq1 N.eqb Pos.eqb andb]; try nlia.
  destruct (eq1 z && eq4 a) eqn:Heq; cbn [brWeight].
  - apply andb_true_iff in Heq as [Hz Ha]. apply eq1_iff in Hz; apply eq4_iff in Ha; subst z a.
    cbn [eq1 N.eqb Pos.eqb andb]. nlia.
  - cbn [eq1 N.eqb Pos.eqb andb]. destruct (eq1 z && eq1 a); nlia.
Qed.

Lemma brWeight_of_isWallTail s : isWallTail s = true -> brWeight s = 2.
Proof.
  intro Hwt.
  destruct s as [|z1 a1 k1 [|z2 a2 k2 [|z3 a3 k3 [|z4 a4 k4 [| | | |]| | |]| | |]| | |]| | |];
    try discriminate Hwt.
  cbn [isWallTail] in Hwt.
  repeat match goal with H : (?a && ?b) = true |- _ => apply andb_true_iff in H as [? ?] end.
  repeat match goal with
  | H : eq0 _ = true |- _ => apply eq0_iff in H; subst
  | H : eq1 _ = true |- _ => apply eq1_iff in H; subst
  | H : eq4 _ = true |- _ => apply eq4_iff in H; subst
  | H : eq5 _ = true |- _ => apply eq5_iff in H; subst
  end.
  reflexivity.
Qed.

Lemma brWeight_unfoldWLRest km s :
  brWeight (unfoldWLRest km s) <= brWeight (SWL km s) + 2.
Proof.
  unfold unfoldWLRest. destruct (eq0_spec km) as [->|Hkm0]; cbn [brWeight eq1 N.eqb Pos.eqb andb].
  - pose proof (brWeight_coal14 s) as H1.
    destruct (isWallTail s) eqn:Hwt; [pose proof (brWeight_of_isWallTail s Hwt); nlia | nlia].
  - destruct (isWallTail s); nlia.
Qed.

Lemma brWeight_popRun11L : forall s acc,
  brWeight (popRun11L s acc).(r11_tl) <= brWeight s + 3.
Proof.
  induction s as [|z a k rest IH|km rest _| |]; intros acc; cbn [popRun11L r11_tl brWeight]; try nlia.
  - destruct (eq1 z && eq1 a) eqn:H11; [apply IH | cbn [r11_tl brWeight]; rewrite H11; nlia].
  - destruct (eq0_spec km) as [->|Hkm0]; cbn [r11_tl brWeight eq1 N.eqb Pos.eqb andb].
    + pose proof (brWeight_coal14 rest).
      destruct (isWallTail rest) eqn:Hwt; [pose proof (brWeight_of_isWallTail rest Hwt); nlia | nlia].
    + destruct (isWallTail rest); nlia.
Qed.

Lemma brWeight_addCarry1Dig2 z1 a1 m s :
  brWeight (addCarry1Dig2 z1 a1 m s).(c1_tl) <= brWeight s + 2.
Proof.
  destruct s as [|z2 a2 k2 tl2| | |]; cbn [addCarry1Dig2 c1_tl brWeight]; try nlia.
  destruct (eq1 z1 && eq2 a1).
  - destruct (eq2 z2 && eq1 a2) eqn:Heq.
    { apply andb_true_iff in Heq as [H1 H2]; apply eq2_iff in H1; apply eq1_iff in H2; subst.
      cbn [c1_tl]. pose proof (brWeight_pushDig4 2 (decTok 2 1 k2 tl2)). pose proof (brWeight_decTok 2 1 k2 tl2).
      cbn [brWeight eq1 N.eqb Pos.eqb andb] in *. nlia. }
    destruct (eq5 z2 && eq1 a2) eqn:Heq2.
    { apply andb_true_iff in Heq2 as [H1 H2]; apply eq5_iff in H1; apply eq1_iff in H2; subst.
      cbn [c1_tl]. pose proof (brWeight_pushDig8 2 (decTok 5 1 k2 tl2)). pose proof (brWeight_decTok 5 1 k2 tl2).
      cbn [brWeight eq1 N.eqb Pos.eqb andb] in *. nlia. }
    destruct (eq2 z2 && eq4 a2) eqn:Heq3.
    { apply andb_true_iff in Heq3 as [H1 H2]; apply eq2_iff in H1; apply eq4_iff in H2; subst.
      cbn [c1_tl]. pose proof (brWeight_pushDig8 6 (decTok 2 4 k2 tl2)). pose proof (brWeight_decTok 2 4 k2 tl2).
      cbn [brWeight eq1 N.eqb Pos.eqb andb] in *. nlia. }
    cbn [c1_tl brWeight]. nlia.
  - destruct (eq4 z1 && eq2 a1 && eq2 z2 && eq1 a2) eqn:Heq.
    { repeat match goal with H : (_ && _) = true |- _ => apply andb_true_iff in H as [? ?] end.
      repeat match goal with
      | H : eq2 z2 = true |- _ => apply eq2_iff in H; subst
      | H : eq1 a2 = true |- _ => apply eq1_iff in H; subst
      end.
      cbn [c1_tl]. pose proof (brWeight_pushDig8 3 (decTok 2 1 k2 tl2)). pose proof (brWeight_decTok 2 1 k2 tl2).
      cbn [brWeight eq1 N.eqb Pos.eqb andb] in *. nlia. }
    destruct (eq1 z1 && eq5 a1 && eq2 z2 && eq1 a2) eqn:Heq2.
    { repeat match goal with H : (_ && _) = true |- _ => apply andb_true_iff in H as [? ?] end.
      repeat match goal with
      | H : eq2 z2 = true |- _ => apply eq2_iff in H; subst
      | H : eq1 a2 = true |- _ => apply eq1_iff in H; subst
      end.
      cbn [c1_tl]. pose proof (brWeight_pushDig8 4 (decTok 2 1 k2 tl2)). pose proof (brWeight_decTok 2 1 k2 tl2).
      cbn [brWeight eq1 N.eqb Pos.eqb andb] in *. nlia. }
    cbn [c1_tl brWeight]. nlia.
Qed.

Lemma brWeight_addCarry1Go : forall s atDig m,
  brWeight (addCarry1Go s atDig m).(c1_tl) <= brWeight s + 3.
Proof.
  induction s as [|z a k ts IH|km ts _| |]; intros atDig m;
    cbn [addCarry1Go c1_tl brWeight]; try nlia.
  - destruct (negb atDig && eq1 z && eq1 a) eqn:H1.
    { repeat match goal with H : (_ && _) = true |- _ => apply andb_true_iff in H as [? ?] end.
      repeat match goal with
      | H : eq1 z = true |- _ => rewrite H
      | H : eq1 a = true |- _ => rewrite H
      end.
      cbn [andb]. apply IH. }
    destruct (eq4 z && eq1 a) eqn:H2.
    { apply andb_true_iff in H2 as [Hz Ha]; apply eq4_iff in Hz; apply eq1_iff in Ha; subst.
      cbn [c1_tl]. pose proof (brWeight_pushDig2 1 (decTok 4 1 k ts)). pose proof (brWeight_decTok 4 1 k ts).
      cbn [brWeight eq1 N.eqb Pos.eqb andb] in *. nlia. }
    destruct (eq7 z && eq1 a) eqn:H3.
    { apply andb_true_iff in H3 as [Hz Ha]; apply eq7_iff in Hz; apply eq1_iff in Ha; subst.
      cbn [c1_tl]. pose proof (brWeight_pushDig4 1 (decTok 7 1 k ts)). pose proof (brWeight_decTok 7 1 k ts).
      cbn [brWeight eq1 N.eqb Pos.eqb andb] in *. nlia. }
    destruct (eq4 z && eq4 a) eqn:H4.
    { apply andb_true_iff in H4 as [Hz Ha]; apply eq4_iff in Hz; apply eq4_iff in Ha; subst.
      cbn [c1_tl]. pose proof (brWeight_pushDig4 3 (decTok 4 4 k ts)). pose proof (brWeight_decTok 4 4 k ts).
      cbn [brWeight eq1 N.eqb Pos.eqb andb] in *. nlia. }
    destruct ((z =? 10) && eq1 a) eqn:H5.
    { apply andb_true_iff in H5 as [Hz Ha]; apply N.eqb_eq in Hz; apply eq1_iff in Ha; subst.
      cbn [c1_tl]. pose proof (brWeight_pushDig8 1 (decTok 10 1 k ts)). pose proof (brWeight_decTok 10 1 k ts).
      cbn [brWeight eq1 N.eqb Pos.eqb andb] in *. nlia. }
    destruct (eq7 z && eq4 a) eqn:H6.
    { apply andb_true_iff in H6 as [Hz Ha]; apply eq7_iff in Hz; apply eq4_iff in Ha; subst.
      cbn [c1_tl]. pose proof (brWeight_pushDig8 5 (decTok 7 4 k ts)). pose proof (brWeight_decTok 7 4 k ts).
      cbn [brWeight eq1 N.eqb Pos.eqb andb] in *. nlia. }
    destruct (eq4 z && eq7 a) eqn:H7.
    { apply andb_true_iff in H7 as [Hz Ha]; apply eq4_iff in Hz; apply eq7_iff in Ha; subst.
      cbn [c1_tl]. pose proof (brWeight_pushDig8 7 (decTok 4 7 k ts)). pose proof (brWeight_decTok 4 7 k ts).
      cbn [brWeight eq1 N.eqb Pos.eqb andb] in *. nlia. }
    destruct (eq0 k && ((eq1 z && eq2 a) || (eq4 z && eq2 a) || (eq1 z && eq5 a))).
    { pose proof (brWeight_addCarry1Dig2 z a m ts). destruct (eq1 z && eq1 a); nlia. }
    destruct (eq1 z && eq4 a) eqn:H9.
    { apply andb_true_iff in H9 as [Hz Ha]; apply eq1_iff in Hz; apply eq4_iff in Ha; subst.
      pose proof (IH false 0) as Hih. destruct (addCarry1Go ts false 0) as [ok mOut rtl].
      cbn [c1_tl] in Hih. destruct ok; cbn [c1_tl brWeight]; [|nlia].
      pose proof (brWeight_coalBr 4 1 k (push11Count mOut rtl)) as Hcb.
      pose proof (brWeight_push11Count mOut rtl). cbn [eq1 N.eqb Pos.eqb andb] in *. nlia. }
    destruct (eq1 z && eq7 a) eqn:H10.
    { apply andb_true_iff in H10 as [Hz Ha]; apply eq1_iff in Hz; apply eq7_iff in Ha; subst.
      pose proof (IH false 0) as Hih. destruct (addCarry1Go ts false 0) as [ok mOut rtl].
      cbn [c1_tl] in Hih. destruct ok; cbn [c1_tl brWeight]; [|nlia].
      pose proof (brWeight_coalBr 7 1 k (push11Count mOut rtl)) as Hcb.
      pose proof (brWeight_push11Count mOut rtl). cbn [eq1 N.eqb Pos.eqb andb] in *. nlia. }
    destruct (eq1 z && (a =? 10)) eqn:H11.
    { apply andb_true_iff in H11 as [Hz Ha]; apply eq1_iff in Hz; apply N.eqb_eq in Ha; subst.
      pose proof (IH false 0) as Hih. destruct (addCarry1Go ts false 0) as [ok mOut rtl].
      cbn [c1_tl] in Hih. destruct ok; cbn [c1_tl brWeight]; [|nlia].
      pose proof (brWeight_coalBr 10 1 k (push11Count mOut rtl)) as Hcb.
      pose proof (brWeight_push11Count mOut rtl). cbn [eq1 N.eqb Pos.eqb andb] in *. nlia. }
    cbn [c1_tl brWeight]. nlia.
  - destruct atDig; cbn [c1_tl brWeight]; [nlia|].
    pose proof (brWeight_pushDig2 1 (unfoldWLRest km ts)).
    pose proof (brWeight_unfoldWLRest km ts). cbn [brWeight eq1 N.eqb Pos.eqb andb] in *. nlia.
Qed.

Lemma brWeight_addCarry1 s : brWeight (addCarry1 s).(cr_tl) <= brWeight s + 3.
Proof.
  unfold addCarry1. pose proof (brWeight_addCarry1Go s true 0) as H.
  destruct (addCarry1Go s true 0) as [ok m rtl]. cbn [c1_tl] in H.
  destruct ok; cbn [cr_tl]; nlia.
Qed.

Lemma brWeight_addCarryBits : forall b skip c K ts,
  brWeight (addCarryBits b skip c K ts).(cr_tl) <= brWeight ts + 6 * bitsLen b + 4.
Proof.
  induction b as [|b0 bt IH]; intros skip c K ts; cbn [addCarryBits bitsLen].
  - destruct (eq0 c); cbn [cr_tl]; [nlia | pose proof (brWeight_addCarry1 ts); nlia].
  - destruct (eq0 skip); [|
      destruct (eq1 skip); [|
        destruct (eq2 skip); [|
          destruct (eq3 skip)]]];
      try (pose proof (IH 0 ((c + 2 * bitToN b0) / 4) K ts); nlia);
      try (pose proof (IH 3 (c + 2 * bitToN b0) K ts); nlia);
      try (pose proof (IH 0 ((c + 4 * bitToN b0) / 8) K ts); nlia);
      try (cbn [cr_tl]; nlia).
    destruct (eq0 K); [cbn [cr_tl]; nlia|].
    destruct (eq1 K); [pose proof (brWeight_addCarry1 ts); nlia|].
    destruct ts as [|z a k tl| | |]; try (cbn [cr_tl]; nlia).
    destruct ((eq4 z && eq1 a) || (eq1 z && eq4 a)).
    { cbv zeta.
      pose proof (brWeight_decTok z a k tl) as Hdt.
      pose proof (brWeight_popRun11L (decTok z a k tl) 0) as Hp.
      destruct (popRun11L (decTok z a k tl) 0) as [m1 ptl1]. cbn [r11_tl] in Hp.
      set (st := if eq4 z then 0 else 1).
      pose proof (IH 0 ((st + bitToN b0 + c) / 2) ((st + K) / 2) ptl1) as Hih.
      destruct (addCarryBits bt 0 ((st + bitToN b0 + c) / 2) ((st + K) / 2) ptl1) as [u1 rtl1].
      cbn [cr_tl] in Hih. destruct u1 as [|cp].
      - destruct (eq0 st); cbn [cr_tl]; [pose proof (brWeight_pushDig2 1 (decTok z a k tl)); nlia | nlia].
      - cbn [cr_tl].
        match goal with |- brWeight (pushDig2 ?n (push11Count ?m ?r)) <= _ =>
          pose proof (brWeight_pushDig2 n (push11Count m r));
          pose proof (brWeight_push11Count m r); nlia
        end. }
    destruct ((eq7 z && eq1 a) || (eq4 z && eq4 a) || (eq1 z && eq7 a)).
    { cbv zeta.
      pose proof (brWeight_decTok z a k tl) as Hdt.
      set (st := if eq7 z then 0 else if eq4 z then 2 else 3).
      destruct (eq0 ((st + K) / 4)); cbn [cr_tl];
        [pose proof (brWeight_pushDig4 (st + K) (decTok z a k tl)); nlia|].
      pose proof (brWeight_popRun11L (decTok z a k tl) 0) as Hp.
      destruct (popRun11L (decTok z a k tl) 0) as [m1 ptl1]. cbn [r11_tl] in Hp.
      pose proof (IH 1 (st + bitToN b0 + c) ((st + K) / 4) ptl1) as Hih.
      destruct (addCarryBits bt 1 (st + bitToN b0 + c) ((st + K) / 4) ptl1) as [u1 rtl1].
      cbn [cr_tl] in Hih. destruct u1 as [|cp].
      - destruct (eq3 st); cbn [cr_tl]; [nlia | pose proof (brWeight_pushDig4 3 (decTok z a k tl)); nlia].
      - cbn [cr_tl].
        match goal with |- brWeight (pushDig4 ?n (push11Count ?m ?r)) <= _ =>
          pose proof (brWeight_pushDig4 n (push11Count m r));
          pose proof (brWeight_push11Count m r); nlia
        end. }
    destruct (((z =? 10) && eq1 a) || (eq7 z && eq4 a) || (eq4 z && eq7 a) || (eq1 z && (a =? 10))).
    { cbv zeta.
      pose proof (brWeight_decTok z a k tl) as Hdt.
      set (st := if (z =? 10) then 0 else if eq7 z then 4 else if eq4 z then 6 else 7).
      destruct (eq0 ((st + K) / 8)); cbn [cr_tl];
        [pose proof (brWeight_pushDig8 (st + K) (decTok z a k tl)); nlia|].
      pose proof (brWeight_popRun11L (decTok z a k tl) 0) as Hp.
      destruct (popRun11L (decTok z a k tl) 0) as [m1 ptl1]. cbn [r11_tl] in Hp.
      pose proof (IH 2 (st + bitToN b0 + c) ((st + K) / 8) ptl1) as Hih.
      destruct (addCarryBits bt 2 (st + bitToN b0 + c) ((st + K) / 8) ptl1) as [u1 rtl1].
      cbn [cr_tl] in Hih. destruct u1 as [|cp].
      - destruct (eq7 st); cbn [cr_tl]; [nlia | pose proof (brWeight_pushDig8 7 (decTok z a k tl)); nlia].
      - cbn [cr_tl].
        match goal with |- brWeight (pushDig8 ?n (push11Count ?m ?r)) <= _ =>
          pose proof (brWeight_pushDig8 n (push11Count m r));
          pose proof (brWeight_push11Count m r); nlia
        end. }
    destruct (eq0 k && ((eq1 z && eq2 a) || (eq4 z && eq2 a) || (eq1 z && eq5 a))); [|cbn [cr_tl]; nlia].
    destruct tl as [|z2 a2 k2 tl2| | |]; try (cbn [cr_tl]; nlia).
    destruct (eq1 z && eq2 a && eq2 z2 && eq1 a2) eqn:H21.
    { repeat match goal with H : (_ && _) = true |- _ => apply andb_true_iff in H as [? ?] end.
      repeat match goal with
      | H : eq2 z2 = true |- _ => apply eq2_iff in H; subst z2
      | H : eq1 a2 = true |- _ => apply eq1_iff in H; subst a2
      end.
      cbv zeta.
      pose proof (brWeight_decTok 2 1 k2 tl2) as Hdt.
      assert (Hsub : brWeight (SBr 2 1 k2 tl2) <= brWeight (SBr z a k (SBr 2 1 k2 tl2)))
        by (cbn [brWeight]; destruct (eq1 z && eq1 a); nlia).
      destruct (eq0 ((1 + K) / 4)); cbn [cr_tl];
        [pose proof (brWeight_pushDig4 (1 + K) (decTok 2 1 k2 tl2)); nlia|].
      pose proof (brWeight_popRun11L (decTok 2 1 k2 tl2) 0) as Hp.
      destruct (popRun11L (decTok 2 1 k2 tl2) 0) as [m1 ptl1]. cbn [r11_tl] in Hp.
      pose proof (IH 1 (1 + bitToN b0 + c) ((1 + K) / 4) ptl1) as Hih.
      destruct (addCarryBits bt 1 (1 + bitToN b0 + c) ((1 + K) / 4) ptl1) as [u1 rtl1].
      cbn [cr_tl] in Hih. destruct u1 as [|cp]; cbn [cr_tl].
      - pose proof (brWeight_pushDig4 3 (decTok 2 1 k2 tl2)). nlia.
      - match goal with |- brWeight (pushDig4 ?n (push11Count ?m ?r)) <= _ =>
          pose proof (brWeight_pushDig4 n (push11Count m r));
          pose proof (brWeight_push11Count m r); nlia
        end. }
    destruct ((eq1 z && eq2 a && ((eq5 z2 && eq1 a2) || (eq2 z2 && eq4 a2))) ||
              (eq4 z && eq2 a && eq2 z2 && eq1 a2) ||
              (eq1 z && eq5 a && eq2 z2 && eq1 a2)); [|cbn [cr_tl]; nlia].
    cbv zeta.
    pose proof (brWeight_decTok z2 a2 k2 tl2) as Hdt.
    assert (Hsub : brWeight (SBr z2 a2 k2 tl2) <= brWeight (SBr z a k (SBr z2 a2 k2 tl2)))
      by (cbn [brWeight]; destruct (eq1 z && eq1 a); destruct (eq1 z2 && eq1 a2); nlia).
    set (st := if eq1 z && eq2 a && eq5 z2 then 1
               else if eq4 z then 2 else if eq1 z && eq5 a then 3 else 5).
    destruct (eq0 ((st + K) / 8)); cbn [cr_tl];
      [pose proof (brWeight_pushDig8 (st + K) (decTok z2 a2 k2 tl2)); nlia|].
    pose proof (brWeight_popRun11L (decTok z2 a2 k2 tl2) 0) as Hp.
    destruct (popRun11L (decTok z2 a2 k2 tl2) 0) as [m1 ptl1]. cbn [r11_tl] in Hp.
    pose proof (IH 2 (st + bitToN b0 + c) ((st + K) / 8) ptl1) as Hih.
    destruct (addCarryBits bt 2 (st + bitToN b0 + c) ((st + K) / 8) ptl1) as [u1 rtl1].
    cbn [cr_tl] in Hih. destruct u1 as [|cp]; cbn [cr_tl].
    + pose proof (brWeight_pushDig8 7 (decTok z2 a2 k2 tl2)). nlia.
    + match goal with |- brWeight (pushDig8 ?n (push11Count ?m ?r)) <= _ =>
        pose proof (brWeight_pushDig8 n (push11Count m r));
        pose proof (brWeight_push11Count m r); nlia
      end.
Qed.

Lemma brWeight_pushWL km s : brWeight (pushWL km s) <= brWeight s + 2 * (km + 1).
Proof.
  destruct s as [| |k tl| |]; cbn [pushWL brWeight]; destruct (isWallTail _) eqn:Hwt; nlia.
Qed.

Lemma brWeight_foldWL s : brWeight (foldWL s) <= brWeight s.
Proof.
  destruct s as [|z0 a0 k0 [|z1 a1 k1 [|z2 a2 k2 [|z3 a3 rb ts| | |]| | |]| | |]| | |];
    cbn [foldWL]; try nlia.
  cbv zeta. destruct (_ && _) eqn:Hcond; [|nlia].
  repeat match goal with H : (_ && _) = true |- _ => apply andb_true_iff in H as [? ?] end.
  repeat match goal with
  | H : eq0 _ = true |- _ => apply eq0_iff in H; subst
  | H : eq1 _ = true |- _ => apply eq1_iff in H; subst
  | H : eq4 _ = true |- _ => apply eq4_iff in H; subst
  end.
  destruct (eq0_spec rb) as [->|Hrb]; destruct (eq0 (k0 - 1)).
  - pose proof (brWeight_pushWL 0 ts). cbn [brWeight eq1 N.eqb Pos.eqb andb] in *. nlia.
  - pose proof (brWeight_pushWL 0 ts). cbn [brWeight eq1 N.eqb Pos.eqb andb] in *. nlia.
  - pose proof (brWeight_pushWL 0 (SBr 1 4 (rb - 1) ts)). cbn [brWeight eq1 N.eqb Pos.eqb andb] in *. nlia.
  - pose proof (brWeight_pushWL 0 (SBr 1 4 (rb - 1) ts)). cbn [brWeight eq1 N.eqb Pos.eqb andb] in *. nlia.
Qed.

Lemma brWeight_pushBrL11 k s : brWeight (pushBrL 1 1 k s) <= brWeight s.
Proof.
  unfold pushBrL. cbn [eq1 N.eqb Pos.eqb andb].
  pose proof (brWeight_foldWL (coalBr 1 1 k s)).
  pose proof (brWeight_coalBr 1 1 k s) as Hc. cbn [eq1 N.eqb Pos.eqb andb] in Hc. nlia.
Qed.

Lemma brWeight_push11L m s : brWeight (push11L m s) <= brWeight s.
Proof. unfold push11L. destruct (eq0 m); [nlia | apply brWeight_pushBrL11]. Qed.

Lemma brWeight_normWLLocal : forall s, brWeight (normWLLocal s) <= brWeight s.
Proof.
  induction s as [|z a k t IH| | |]; cbn [normWLLocal]; try nlia.
  destruct (eq1 z && eq1 a) eqn:H11.
  - cbn [brWeight]. rewrite H11. pose proof (brWeight_pushBrL11 k (normWLLocal t)). nlia.
  - cbn [brWeight]. rewrite H11. pose proof (brWeight_coalBr z a k (normWLLocal t)) as Hc. rewrite H11 in Hc. nlia.
Qed.

Lemma rtLen_stackToRTape_le_brWeight_n : forall n s mAcc,
  (stackDepth s <= n)%nat ->
  rtLen (stackToRTape mAcc s) <= brWeight s + 2.
Proof.
  induction n as [|n IH]; intros s mAcc Hdep;
    destruct s as [|z a k rest|km wt| |]; cbn [stackDepth] in Hdep;
    try lia;
    try (cbn [stackToRTape rtLen brWeight]; nlia).
  - cbn [stackToRTape brWeight].
    destruct (eq1 z && eq1 a); [apply IH; lia|].
    destruct (eq4 z && eq1 a && (k <=? 16)); [rewrite rtLen_pushRepTag; pose proof (IH rest 0 ltac:(lia)); nlia|].
    destruct (eq1 z && eq4 a && (k <=? 16)); [rewrite rtLen_pushRepTag; pose proof (IH rest 0 ltac:(lia)); nlia|].
    destruct (eq4 z && eq4 a && eq0 k); [cbn [rtLen]; pose proof (IH rest 0 ltac:(lia)); nlia|].
    destruct (eq7 z && eq1 a && eq0 k); [cbn [rtLen]; pose proof (IH rest 0 ltac:(lia)); nlia|].
    destruct (eq1 z && eq7 a && eq0 k); [cbn [rtLen]; pose proof (IH rest 0 ltac:(lia)); nlia|].
    destruct (eq7 z && eq4 a && eq0 k); [cbn [rtLen]; pose proof (IH rest 0 ltac:(lia)); nlia|].
    destruct (eq4 z && eq7 a && eq0 k); [cbn [rtLen]; pose proof (IH rest 0 ltac:(lia)); nlia|].
    destruct ((z =? 10) && eq1 a && eq0 k); [cbn [rtLen]; pose proof (IH rest 0 ltac:(lia)); nlia|].
    destruct (eq1 z && (a =? 10) && eq0 k); [cbn [rtLen]; pose proof (IH rest 0 ltac:(lia)); nlia|].
    destruct (eq1 z && eq2 a && eq0 k); [|cbn [rtLen]; nlia].
    destruct rest as [|z2 a2 k2 rest2| | |]; try (cbn [rtLen]; nlia).
    cbn [stackDepth] in Hdep.
    destruct (eq2 z2 && eq1 a2 && eq0 k2); [|cbn [rtLen]; nlia].
    cbn [rtLen brWeight]. pose proof (IH rest2 0 ltac:(lia)). destruct (eq1 z2 && eq1 a2); nlia.
  - cbn [stackToRTape brWeight]. destruct (isWallTail wt).
    + destruct (eq0 mAcc); [cbn [rtLen]; nlia|].
      destruct (eq0 km); cbn [rtLen]; nlia.
    + destruct (km <=? 16).
      * rewrite rtLen_pushWLFlat. pose proof (IH wt 0 ltac:(lia)). nlia.
      * cbn [rtLen]. nlia.
Qed.

Lemma rtLen_stackToRTape_le_brWeight s mAcc :
  rtLen (stackToRTape mAcc s) <= brWeight s + 2.
Proof. apply (rtLen_stackToRTape_le_brWeight_n (stackDepth s)); auto. Qed.

Lemma addCarryWall_shift_10 base fc0 lo hi c L :
  c < 1024 -> GoodS lo hi L -> lo + 2 * stackLen L + 125 < 500 -> 525 <= hi ->
  (addCarryWall c (shiftStack base fc0 L)).(ro_ok) = (addCarryWall c L).(ro_ok) /\
  (addCarryWall c (shiftStack base fc0 L)).(ro_tl) = shiftStack base fc0 (addCarryWall c L).(ro_tl) /\
  GoodS (lo + 2 * stackLen L + 125) (hi - 25) (addCarryWall c L).(ro_tl).
Proof.
  intros Hc Hb Hlo Hhi. unfold addCarryWall; cbv zeta.
  destruct (eq0_spec c) as [->|Hc0]; cbn [ro_ok ro_tl].
  - destruct (normWLLocal_shift base fc0 L lo hi Hb ltac:(nlia) ltac:(nlia)) as [Hn1 Hn2].
    repeat split; [exact Hn1 | eapply GoodS_mono; [| |exact Hn2]; nlia].
  - pose proof (popRun11L_shift base fc0 lo hi L 0 Hb ltac:(nlia) ltac:(nlia)) as Hp.
    pose proof (stackLen_popRun11L L 0) as Hplen.
    destruct (popRun11L L 0) as [m1 ptl1] eqn:Hp1.
    destruct (popRun11L (shiftStack base fc0 L) 0) as [m2 ptl2] eqn:Hp2.
    cbn [r11_cnt r11_tl] in Hp, Hplen. destruct Hp as [-> [-> Hptl]].
    pose proof (bitsLen_bitsOfN_pow 10 (c - 1) ltac:(nlia)) as Hbl.
    pose proof (addCarryBits_shift base fc0 (bitsOfN (c - 1)) 0 1 c lo (hi - 1) ptl1 Hptl ltac:(nlia) ltac:(nlia)) as Hac.
    pose proof (stackLen_addCarryBits (bitsOfN (c - 1)) 0 1 c ptl1) as Halen.
    destruct (addCarryBits (bitsOfN (c - 1)) 0 1 c ptl1) as [u1 rtl1] eqn:Ha1.
    destruct (addCarryBits (bitsOfN (c - 1)) 0 1 c (shiftStack base fc0 ptl1)) as [u2 rtl2] eqn:Ha2.
    cbn [cr_used cr_tl] in Hac, Halen. destruct Hac as [-> [-> Hrtl]].
    cbn [cr_used cr_tl]. destruct (u1 =? c); cbn [ro_ok ro_tl]; [|repeat split; exact I].
    destruct (push11L_shift base fc0 lo (hi - 1 - (2 * bitsLen (bitsOfN (c - 1)) + 1)) m1 rtl1
                Hrtl ltac:(nlia) ltac:(nlia)) as [Hp11 Hp11G].
    pose proof (stackLen_push11L m1 rtl1) as Hp11len.
    destruct (normWLLocal_shift base fc0 (push11L m1 rtl1) (lo + 1)
                (hi - 1 - (2 * bitsLen (bitsOfN (c - 1)) + 1)) Hp11G ltac:(nlia) ltac:(nlia)) as [Hn1 Hn2].
    rewrite Hp11, Hn1.
    repeat split; eapply GoodS_mono; [| |exact Hn2]; nlia.
Qed.

Lemma brWeight_addCarryWall_10 c L :
  c < 1024 -> brWeight (addCarryWall c L).(ro_tl) <= brWeight L + 68.
Proof.
  intro Hc. unfold addCarryWall; cbv zeta.
  destruct (eq0_spec c) as [->|Hc0]; cbn [ro_tl]; [pose proof (brWeight_normWLLocal L); nlia|].
  pose proof (brWeight_popRun11L L 0) as Hp.
  destruct (popRun11L L 0) as [mL ptl]. cbn [r11_tl] in Hp.
  pose proof (bitsLen_bitsOfN_pow 10 (c - 1) ltac:(nlia)) as Hbl.
  pose proof (brWeight_addCarryBits (bitsOfN (c - 1)) 0 1 c ptl) as Hac.
  destruct ((addCarryBits (bitsOfN (c - 1)) 0 1 c ptl).(cr_used) =? c); cbn [ro_tl brWeight]; [|nlia].
  pose proof (brWeight_normWLLocal (push11L mL (addCarryBits (bitsOfN (c - 1)) 0 1 c ptl).(cr_tl))).
  pose proof (brWeight_push11L mL (addCarryBits (bitsOfN (c - 1)) 0 1 c ptl).(cr_tl)).
  nlia.
Qed.

Lemma brWeight_pushR2RevList : forall rs s,
  brWeight (pushR2RevList rs s) <= brWeight s + N.of_nat (length rs).
Proof.
  induction rs as [|r rs IH]; intro s; cbn [pushR2RevList fold_left length]; [nlia|].
  rewrite Nat2N.inj_succ.
  pose proof (IH (pushDig2 r s)) as Hih. unfold pushR2RevList in Hih.
  pose proof (brWeight_pushDig2 r s). nlia.
Qed.

Lemma brWeight_pushWLOutRev : forall rs s,
  brWeight (pushWLOutRev rs s) <= brWeight s + 2 * N.of_nat (length rs).
Proof.
  induction rs as [|[r0 r1] rs IH]; intro s; cbn [pushWLOutRev fold_left length]; [nlia|].
  rewrite Nat2N.inj_succ.
  pose proof (IH (push11L 1 (pushDig2 r0 (push11L 2 (pushDig2 r1 s))))) as Hih.
  unfold pushWLOutRev in Hih.
  pose proof (brWeight_push11L 1 (pushDig2 r0 (push11L 2 (pushDig2 r1 s)))).
  pose proof (brWeight_pushDig2 r0 (push11L 2 (pushDig2 r1 s))).
  pose proof (brWeight_push11L 2 (pushDig2 r1 s)).
  pose proof (brWeight_pushDig2 r1 s). nlia.
Qed.

Lemma brWeight_wallBaseSt1 km : brWeight (wallBaseSt1 km) <= 6.
Proof.
  unfold wallBaseSt1, pushWLOpt. destruct (eq0 km);
    cbn [pushWL wallTail brWeight isWallTail eq0 eq1 eq4 eq5 N.eqb Pos.eqb andb]; nlia.
Qed.

Lemma brWeight_ite_ok (b : bool) t :
  brWeight (if b then mkRipOut true t else mkRipOut false SNil).(ro_tl) <= brWeight t.
Proof. destruct b; cbn [ro_tl brWeight]; nlia. Qed.

Lemma brWeight_p11_d2 m st s : brWeight (push11L m (pushDig2 st s)) <= brWeight s + 1.
Proof. pose proof (brWeight_push11L m (pushDig2 st s)). pose proof (brWeight_pushDig2 st s). nlia. Qed.

Lemma brWeight_p11_d4 m st s : brWeight (push11L m (pushDig4 st s)) <= brWeight s + 2.
Proof. pose proof (brWeight_push11L m (pushDig4 st s)). pose proof (brWeight_pushDig4 st s). nlia. Qed.

Lemma brWeight_p11_d2_d2 m s1 s2 s : brWeight (push11L m (pushDig2 s1 (pushDig2 s2 s))) <= brWeight s + 2.
Proof. pose proof (brWeight_p11_d2 m s1 (pushDig2 s2 s)). pose proof (brWeight_pushDig2 s2 s). nlia. Qed.

Lemma brWeight_p11_d4_d2 m s1 s2 s : brWeight (push11L m (pushDig4 s1 (pushDig2 s2 s))) <= brWeight s + 3.
Proof. pose proof (brWeight_p11_d4 m s1 (pushDig2 s2 s)). pose proof (brWeight_pushDig2 s2 s). nlia. Qed.

Lemma brWeight_p11_d2_2_d2 m s1 s2 s :
  brWeight (push11L m (pushDig2 s1 (push11L 2 (pushDig2 s2 s)))) <= brWeight s + 2.
Proof. pose proof (brWeight_p11_d2 m s1 (push11L 2 (pushDig2 s2 s))). pose proof (brWeight_p11_d2 2 s2 s). nlia. Qed.

Local Ltac bw_finish :=
  try match goal with H : (eq1 _ && eq1 _) = _ |- _ => rewrite H end;
  repeat (
    match goal with
    | |- context [brWeight (push11L ?m ?s)] =>
        lazymatch goal with H : brWeight (push11L m s) <= _ |- _ => fail | _ => pose proof (brWeight_push11L m s) end
    | |- context [brWeight (pushDig2 ?st ?s)] =>
        lazymatch goal with H : brWeight (pushDig2 st s) <= _ |- _ => fail | _ => pose proof (brWeight_pushDig2 st s) end
    | |- context [brWeight (pushDig4 ?st ?s)] =>
        lazymatch goal with H : brWeight (pushDig4 st s) <= _ |- _ => fail | _ => pose proof (brWeight_pushDig4 st s) end
    | |- context [brWeight (pushDig8 ?st ?s)] =>
        lazymatch goal with H : brWeight (pushDig8 st s) <= _ |- _ => fail | _ => pose proof (brWeight_pushDig8 st s) end
    | |- context [brWeight (pushR2RevList ?rs ?s)] =>
        lazymatch goal with H : brWeight (pushR2RevList rs s) <= _ |- _ => fail | _ => pose proof (brWeight_pushR2RevList rs s) end
    | |- context [brWeight (pushWLOutRev ?rs ?s)] =>
        lazymatch goal with H : brWeight (pushWLOutRev rs s) <= _ |- _ => fail | _ => pose proof (brWeight_pushWLOutRev rs s) end
    | H : context [brWeight (push11L ?m ?s)] |- _ =>
        lazymatch goal with H' : brWeight (push11L m s) <= _ |- _ => fail | _ => pose proof (brWeight_push11L m s) end
    | H : context [brWeight (pushDig2 ?st ?s)] |- _ =>
        lazymatch goal with H' : brWeight (pushDig2 st s) <= _ |- _ => fail | _ => pose proof (brWeight_pushDig2 st s) end
    | H : context [brWeight (pushDig4 ?st ?s)] |- _ =>
        lazymatch goal with H' : brWeight (pushDig4 st s) <= _ |- _ => fail | _ => pose proof (brWeight_pushDig4 st s) end
    | H : context [brWeight (pushDig8 ?st ?s)] |- _ =>
        lazymatch goal with H' : brWeight (pushDig8 st s) <= _ |- _ => fail | _ => pose proof (brWeight_pushDig8 st s) end
    | H : context [brWeight (pushR2RevList ?rs ?s)] |- _ =>
        lazymatch goal with H' : brWeight (pushR2RevList rs s) <= _ |- _ => fail | _ => pose proof (brWeight_pushR2RevList rs s) end
    | H : context [brWeight (pushWLOutRev ?rs ?s)] |- _ =>
        lazymatch goal with H' : brWeight (pushWLOutRev rs s) <= _ |- _ => fail | _ => pose proof (brWeight_pushWLOutRev rs s) end
    end);
  nlia.

Lemma brWeight_stepRip : forall s mode,
  ripModeVal mode + sum11 s + 4 * stackLen s < 1000 ->
  brWeight (stepRip s mode).(ro_tl) <= brWeight s + 3 * stackLen s + 80.
Proof.
  induction s as [|z a k rest IH|km wt IH| |]; intros mode Hc;
    cbn [sum11 stackLen] in Hc;
    try (cbn [stepRip ro_tl brWeight]; nlia).
  - (* SBr z a k rest *)
    cbn [stepRip]. destruct mode as [m cIn|cIn|cIn|m cIn|m cIn]; cbn [ripModeVal] in Hc.
    + destruct (eq1 z && eq1 a) eqn:H11.
      { cbn [brWeight stackLen]. rewrite H11.
        pose proof (IH (RMS0 (m + k + 1) cIn) ltac:(cbn [ripModeVal]; nlia)). nlia. }
      assert (Hbw : brWeight (SBr z a k rest) = k + 1 + brWeight rest) by (cbn [brWeight]; rewrite H11; reflexivity).
      cbn [stackLen].
      destruct (eq4 z && eq1 a).
      { cbv zeta. destruct (eq0 k).
        - pose proof (IH (RMS0 0 ((m + cIn) / 2)) ltac:(cbn [ripModeVal]; nlia)).
          destruct (stepRip rest _).(ro_ok); cbn [ro_tl brWeight]; bw_finish.
        - pose proof (run41Rip_props k ((m + cIn) / 2)) as [Hrc Hrl].
          destruct (run41Rip k ((m + cIn) / 2)) as [cOut rs]. cbn [fst snd] in Hrc, Hrl.
          pose proof (IH (RMS0 0 cOut) ltac:(cbn [ripModeVal]; nlia)).
          destruct (stepRip rest _).(ro_ok); cbn [ro_tl brWeight]; bw_finish. }
      destruct (eq4 z && eq4 a && eq0 k).
      { cbv zeta. pose proof (IH (RMS1 ((1 + (m + cIn) / 2) / 2)) ltac:(cbn [ripModeVal]; nlia)).
        destruct (stepRip rest _).(ro_ok); cbn [ro_tl brWeight]; bw_finish. }
      destruct (eq1 z && eq4 a).
      { destruct (eq0 k).
        - pose proof (IH (RMAfter14 m cIn) ltac:(cbn [ripModeVal]; nlia)). nlia.
        - cbv zeta. pose proof (run14Rip_props k ((1 + (m + 1) + cIn) / 2)) as [Hrc Hrl].
          destruct (run14Rip k ((1 + (m + 1) + cIn) / 2)) as [cOut rs]. cbn [fst snd] in Hrc, Hrl.
          pose proof (IH (RMS1 cOut) ltac:(cbn [ripModeVal]; nlia)).
          destruct (stepRip rest _).(ro_ok); cbn [ro_tl brWeight]; bw_finish. }
      destruct (eq7 z && eq1 a && eq0 k && (2 <=? m)).
      { cbv zeta. pose proof (IH (RMS0 0 ((m - 2 + cIn) / 4)) ltac:(cbn [ripModeVal]; nlia)).
        destruct (stepRip rest _).(ro_ok); cbn [ro_tl brWeight]; bw_finish. }
      destruct (eq7 z && eq4 a && eq0 k && (2 <=? m)).
      { cbv zeta. pose proof (IH (RMS1 ((1 + (m - 2 + cIn) / 4) / 2)) ltac:(cbn [ripModeVal]; nlia)).
        destruct (stepRip rest _).(ro_ok); cbn [ro_tl brWeight]; bw_finish. }
      destruct (eq1 z && eq2 a && eq0 k).
      { pose proof (IH (RMAfter12 m cIn) ltac:(cbn [ripModeVal]; nlia)). nlia. }
      destruct (eq1 z && eq7 a && eq0 k); [|cbn [ro_tl brWeight]; nlia].
      cbv zeta. pose proof (IH (RMS2 ((1 + (m + 1) + cIn) / 4)) ltac:(cbn [ripModeVal]; nlia)).
      destruct (stepRip rest _).(ro_ok); cbn [ro_tl brWeight]; bw_finish.
    + (* RMS1 *)
      destruct (eq1 z && eq1 a) eqn:H11.
      { cbn [brWeight stackLen]. rewrite H11.
        pose proof (IH (RMS0 k cIn) ltac:(cbn [ripModeVal]; nlia)).
        destruct (stepRip rest _).(ro_ok); cbn [ro_tl brWeight]; nlia. }
      assert (Hbw : brWeight (SBr z a k rest) = k + 1 + brWeight rest) by (cbn [brWeight]; rewrite H11; reflexivity).
      cbn [stackLen].
      destruct (eq1 z && eq4 a); [|cbn [ro_tl brWeight]; nlia].
      pose proof (run14Rip_props (k + 1) cIn) as [Hrc Hrl].
      destruct (run14Rip (k + 1) cIn) as [cOut rs]. cbn [fst snd] in Hrc, Hrl.
      pose proof (IH (RMS1 cOut) ltac:(cbn [ripModeVal]; nlia)).
      destruct (stepRip rest _).(ro_ok); cbn [ro_tl brWeight]; bw_finish.
    + (* RMS2 *)
      destruct (eq1 z && eq1 a) eqn:H11.
      { cbn [brWeight stackLen]. rewrite H11.
        pose proof (IH (RMS0 k cIn) ltac:(cbn [ripModeVal]; nlia)). nlia. }
      assert (Hbw : brWeight (SBr z a k rest) = k + 1 + brWeight rest) by (cbn [brWeight]; rewrite H11; reflexivity).
      cbn [stackLen].
      destruct (eq1 z && eq4 a); [|cbn [ro_tl brWeight]; nlia].
      cbv zeta. destruct (eq0 k).
      * pose proof (IH (RMS1 ((1 + cIn) / 2)) ltac:(cbn [ripModeVal]; nlia)).
        destruct (stepRip rest _).(ro_ok); cbn [ro_tl brWeight]; bw_finish.
      * pose proof (run14Rip_props k ((1 + cIn) / 2)) as [Hrc Hrl].
        destruct (run14Rip k ((1 + cIn) / 2)) as [cOut rs]. cbn [fst snd] in Hrc, Hrl.
        pose proof (IH (RMS1 cOut) ltac:(cbn [ripModeVal]; nlia)).
        destruct (stepRip rest _).(ro_ok); cbn [ro_tl brWeight]; bw_finish.
    + (* RMAfter14 *)
      cbn [stackLen].
      destruct (eq4 z && eq1 a) eqn:H41.
      { apply andb_true_iff in H41 as [Hz Ha]; apply eq4_iff in Hz; apply eq1_iff in Ha; subst.
        cbv zeta. cbn [brWeight eq1 N.eqb Pos.eqb andb]. destruct (eq0 k).
        - pose proof (IH (RMS0 0 ((m + cIn) / 4)) ltac:(cbn [ripModeVal]; nlia)).
          destruct (stepRip rest _).(ro_ok); cbn [ro_tl brWeight]; bw_finish.
        - pose proof (run41Rip_props k ((m + cIn) / 4)) as [Hrc Hrl].
          destruct (run41Rip k ((m + cIn) / 4)) as [cOut rs]. cbn [fst snd] in Hrc, Hrl.
          pose proof (IH (RMS0 0 cOut) ltac:(cbn [ripModeVal]; nlia)).
          destruct (stepRip rest _).(ro_ok); cbn [ro_tl brWeight]; bw_finish. }
      destruct (eq4 z && eq4 a && eq0 k).
      { cbv zeta. pose proof (IH (RMS1 ((1 + (m + cIn) / 4) / 2)) ltac:(cbn [ripModeVal]; nlia)).
        destruct (stepRip rest _).(ro_ok); cbn [ro_tl brWeight]; [destruct (eq1 z && eq1 a); bw_finish | nlia]. }
      cbv zeta. destruct (eq1 z && eq1 a) eqn:H11.
      { cbn [brWeight]. rewrite H11.
        pose proof (IH (RMS0 k ((1 + (m + 1) + cIn) / 2)) ltac:(cbn [ripModeVal]; nlia)).
        destruct (stepRip rest _).(ro_ok); cbn [ro_tl brWeight]; bw_finish. }
      destruct (eq1 z && eq4 a) eqn:H14; [|cbn [ro_tl brWeight]; nlia].
      cbn [brWeight]. rewrite H11.
      pose proof (run14Rip_props (k + 1) ((1 + (m + 1) + cIn) / 2)) as [Hrc Hrl].
      destruct (run14Rip (k + 1) ((1 + (m + 1) + cIn) / 2)) as [cOut rs]. cbn [fst snd] in Hrc, Hrl.
      pose proof (IH (RMS1 cOut) ltac:(cbn [ripModeVal]; nlia)).
      destruct (stepRip rest _).(ro_ok); cbn [ro_tl brWeight]; bw_finish.
    + (* RMAfter12 *)
      cbn [stackLen]. destruct (eq2 z && eq1 a && eq0 k); [|cbn [ro_tl brWeight]; nlia].
      pose proof (brWeight_popRun11L rest 0) as Hp.
      destruct (popRun11L rest 0) as [n1 ptl1]. cbn [r11_tl] in Hp.
      destruct ((1 <=? n1) || startsWith00 ptl1); [|cbn [ro_tl brWeight]; nlia].
      cbv zeta. pose proof (bitsLen_bitsOfN_pow 10 (m + 3 + cIn - 1) ltac:(nlia)) as Hbl.
      pose proof (brWeight_addCarryBits (bitsOfN (m + 3 + cIn - 1)) 0 1 (m + 3 + cIn) ptl1) as Hac.
      destruct ((addCarryBits _ 0 1 _ ptl1).(cr_used) =? _); cbn [ro_tl brWeight]; [|nlia].
      destruct (eq1 z && eq1 a); bw_finish.
  - (* SWL km wt *)
    cbn [stepRip brWeight stackLen]. destruct mode as [m cIn|cIn|cIn|m cIn|m cIn];
      cbn [ripModeVal] in Hc; try (cbn [ro_tl brWeight]; nlia).
    + destruct (isWallTail wt).
      * destruct (eq0 km); [cbn [ro_tl brWeight]; nlia|].
        cbv zeta.
        pose proof (brWeight_addCarryWall_10 ((3 + (m + 2 + cIn) / 2) / 2) (wallBaseSt1 (km - 1)) ltac:(nlia)).
        pose proof (brWeight_wallBaseSt1 (km - 1)).
        destruct (addCarryWall _ _).(ro_ok); cbn [ro_tl brWeight]; bw_finish.
      * cbv zeta. pose proof (runWLRip_props km ((3 + (m + 2 + cIn) / 2) / 2)) as [Hrc Hrl].
        destruct (runWLRip km ((3 + (m + 2 + cIn) / 2) / 2)) as [cOut rs]. cbn [fst snd] in Hrc, Hrl.
        pose proof (IH (RMS1 cOut) ltac:(cbn [ripModeVal]; nlia)).
        destruct (stepRip wt _).(ro_ok); cbn [ro_tl brWeight]; bw_finish.
    + destruct (isWallTail wt).
      * pose proof (brWeight_addCarryWall_10 cIn (wallBaseSt1 km) ltac:(nlia)).
        pose proof (brWeight_wallBaseSt1 km).
        destruct (addCarryWall _ _).(ro_ok); cbn [ro_tl brWeight]; nlia.
      * pose proof (runWLRip_props (km + 1) cIn) as [Hrc Hrl].
        destruct (runWLRip (km + 1) cIn) as [cOut rs]. cbn [fst snd] in Hrc, Hrl.
        pose proof (IH (RMS1 cOut) ltac:(cbn [ripModeVal]; nlia)).
        destruct (stepRip wt _).(ro_ok); cbn [ro_tl brWeight]; bw_finish.
    + destruct (isWallTail wt).
      * destruct (eq0 km); [cbn [ro_tl brWeight]; nlia|].
        cbv zeta.
        pose proof (brWeight_addCarryWall_10 ((3 + (1 + cIn) / 2) / 2) (wallBaseSt1 (km - 1)) ltac:(nlia)).
        pose proof (brWeight_wallBaseSt1 (km - 1)).
        destruct (addCarryWall _ _).(ro_ok); cbn [ro_tl brWeight]; bw_finish.
      * cbv zeta. pose proof (runWLRip_props km ((3 + (1 + cIn) / 2) / 2)) as [Hrc Hrl].
        destruct (runWLRip km ((3 + (1 + cIn) / 2) / 2)) as [cOut rs]. cbn [fst snd] in Hrc, Hrl.
        pose proof (IH (RMS1 cOut) ltac:(cbn [ripModeVal]; nlia)).
        destruct (stepRip wt _).(ro_ok); cbn [ro_tl brWeight]; bw_finish.
    + cbv zeta. destruct (isWallTail wt).
      * pose proof (brWeight_addCarryWall_10 ((1 + (m + 1) + cIn) / 2) (wallBaseSt1 km) ltac:(nlia)).
        pose proof (brWeight_wallBaseSt1 km).
        destruct (addCarryWall _ _).(ro_ok); cbn [ro_tl brWeight]; bw_finish.
      * pose proof (runWLRip_props (km + 1) ((1 + (m + 1) + cIn) / 2)) as [Hrc Hrl].
        destruct (runWLRip (km + 1) ((1 + (m + 1) + cIn) / 2)) as [cOut rs]. cbn [fst snd] in Hrc, Hrl.
        pose proof (IH (RMS1 cOut) ltac:(cbn [ripModeVal]; nlia)).
        destruct (stepRip wt _).(ro_ok); cbn [ro_tl brWeight]; bw_finish.
Qed.

(* ========================================================================== *)
(* Section 6: canRipRT_shift & applyRipRT_shift                               *)
(* ========================================================================== *)

Lemma brWeight_tagToStack tg s : brWeight (tagToStack tg s) <= brWeight s + 2.
Proof.
  destruct tg; cbn [tagToStack];
    try (match goal with |- brWeight (coalBr ?z ?a 0 s) <= _ =>
           pose proof (brWeight_coalBr z a 0 s) as H; cbn [eq1 N.eqb Pos.eqb andb] in H; nlia
         end).
  pose proof (brWeight_coalBr 1 2 0 (coalBr 2 1 0 s)) as H1.
  pose proof (brWeight_coalBr 2 1 0 s) as H2.
  cbn [eq1 N.eqb Pos.eqb andb] in H1, H2. nlia.
Qed.

Fixpoint rtRawBW (rt : RTape) : N :=
  match rt with
  | RWall _ => 2
  | RRaw _ s => brWeight s
  | RCons _ _ tl => rtRawBW tl
  end.

Lemma brWeight_rtapeToStack_le : forall rt,
  brWeight (rtapeToStack rt) <= 2 * rtLen rt + rtRawBW rt.
Proof.
  induction rt as [km|tg m tl IH|m s]; cbn [rtapeToStack rtLen rtRawBW].
  - cbn [brWeight wallTail isWallTail eq0 eq1 eq4 eq5 N.eqb Pos.eqb andb]. nlia.
  - pose proof (brWeight_push11L m (tagToStack tg (rtapeToStack tl))).
    pose proof (brWeight_tagToStack tg (rtapeToStack tl)). nlia.
  - pose proof (brWeight_push11L m s). nlia.
Qed.

Lemma brWeight_splitHead11 rt :
  brWeight (snd (splitHead11 rt)) <= 2 * rtLen rt + rtRawBW rt.
Proof.
  destruct rt as [km|tg m tl|m s]; cbn [splitHead11 snd rtLen rtRawBW].
  - cbn [brWeight wallTail isWallTail eq0 eq1 eq4 eq5 N.eqb Pos.eqb andb]. nlia.
  - pose proof (brWeight_tagToStack tg (rtapeToStack tl)).
    pose proof (brWeight_rtapeToStack_le tl). nlia.
  - nlia.
Qed.

Lemma canWallSt1_shift base (fc0 : FChain) lo hi c km :
  c < 65536 -> (km <= lo \/ hi <= km) -> lo + 220 < 500 -> 541 <= hi ->
  canWallSt1 c (shiftK base km) = canWallSt1 c km.
Proof.
  intros Hc Hk Hlo Hhi. unfold canWallSt1.
  destruct (wallBaseSt1_shiftK base fc0 lo hi km Hk ltac:(nlia) ltac:(nlia)) as [Hwb HwbG].
  pose proof (stackLen_wallBaseSt1 km) as Hlen.
  rewrite Hwb.
  destruct (addCarryWall_shift_pow base fc0 lo (hi - 1) c (wallBaseSt1 km) Hc HwbG ltac:(nlia) ltac:(nlia)) as [Haw1 _].
  rewrite Haw1. reflexivity.
Qed.

Lemma canWallS0_shift base (fc0 : FChain) lo hi c km :
  c < 65536 -> (km <= lo \/ hi <= km) -> lo + 220 < 500 -> 542 <= hi ->
  canWallS0 c (shiftK base km) = canWallS0 c km.
Proof.
  intros Hc Hk Hlo Hhi. destruct Hk as [Hklo | Hkhi].
  - rewrite shiftK_of_lt by nlia. reflexivity.
  - rewrite shiftK_of_ge by nlia. unfold canWallS0.
    destruct (eq0_spec (km + base)) as [H0|H0]; [nlia|].
    destruct (eq0_spec km) as [H1|H1]; [nlia|].
    replace (km + base - 1) with (shiftK base (km - 1)) by (rewrite shiftK_of_ge by nlia; nlia).
    apply (canWallSt1_shift base fc0 lo (hi - 1) ((3 + (2 + c) / 2) / 2) (km - 1) ltac:(nlia) ltac:(right; nlia) Hlo ltac:(nlia)).
Qed.

Lemma canWallS23_shift base (fc0 : FChain) lo hi c km :
  c < 65536 -> (km <= lo \/ hi <= km) -> lo + 220 < 500 -> 542 <= hi ->
  canWallS23 c (shiftK base km) = canWallS23 c km.
Proof.
  intros Hc Hk Hlo Hhi. destruct Hk as [Hklo | Hkhi].
  - rewrite shiftK_of_lt by nlia. reflexivity.
  - rewrite shiftK_of_ge by nlia. unfold canWallS23.
    destruct (eq0_spec (km + base)) as [H0|H0]; [nlia|].
    destruct (eq0_spec km) as [H1|H1]; [nlia|].
    replace (km + base - 1) with (shiftK base (km - 1)) by (rewrite shiftK_of_ge by nlia; nlia).
    apply (canWallSt1_shift base fc0 lo (hi - 1) ((3 + (1 + c) / 2) / 2) (km - 1) ltac:(nlia) ltac:(right; nlia) Hlo ltac:(nlia)).
Qed.

Definition rtModeVal (md : RMode) : N :=
  match md with
  | MDS0 c | MDS1 c | MDS2 c | MDS3 c => c
  | MDA41 m c | MDA44 m c | MDA14 m c | MDA1414 m c | MDA17 m c => m + c
  end.

Fixpoint rtMSum (rt : RTape) : N :=
  match rt with
  | RWall _ => 0
  | RRaw m s => m + sum11 s
  | RCons _ m tl => m + rtMSum tl
  end.

Fixpoint rtRawCap (rt : RTape) : N :=
  match rt with
  | RWall _ => 220
  | RRaw _ s => ripCap s
  | RCons _ _ tl => rtRawCap tl + 1
  end.

Fixpoint rtRawLen (rt : RTape) : N :=
  match rt with
  | RWall _ => 0
  | RRaw _ s => stackLen s
  | RCons _ _ tl => rtRawLen tl
  end.

Lemma canS0Tag_congr base fc0 lo hi go1 go2 tag m c rest :
  (forall md, rtModeVal md <= m + c + 2 -> go1 md = go2 md) ->
  GoodRT lo hi rest -> lo + rtLen rest + 1 < 500 -> 540 <= hi -> m + c < 16384 ->
  canS0Tag go1 tag m c (shiftRT base fc0 rest) = canS0Tag go2 tag m c rest.
Proof.
  intros Hgo Hrt Hlo Hhi Hc. destruct tag; cbn [canS0Tag].
  - apply Hgo; cbn [rtModeVal]; nlia.
  - apply Hgo; cbn [rtModeVal]; nlia.
  - apply Hgo; cbn [rtModeVal]; nlia.
  - f_equal. apply Hgo; cbn [rtModeVal]; nlia.
  - apply Hgo; cbn [rtModeVal]; nlia.
  - f_equal. apply Hgo; cbn [rtModeVal]; nlia.
  - apply Hgo; cbn [rtModeVal]; nlia.
  - f_equal. apply Hgo; cbn [rtModeVal]; nlia.
  - apply Hgo; cbn [rtModeVal]; nlia.
  - rewrite isRawSafe_shift. destruct (isRawSafe rest); [|reflexivity].
    pose proof (splitHead11_shift base fc0 lo hi rest Hrt Hlo ltac:(nlia)) as Hsp.
    destruct (splitHead11 rest) as [n1 ptl1] eqn:Hs1.
    destruct (splitHead11 (shiftRT base fc0 rest)) as [n2 ptl2] eqn:Hs2.
    cbn [fst snd] in Hsp. destruct Hsp as [-> [-> Hptl]]. cbv zeta.
    pose proof (bitsLen_bitsOfN_pow 16 (m + 3 + c - 1) ltac:(nlia)) as Hbl.
    pose proof (addCarryBits_shift base fc0 (bitsOfN (m + 3 + c - 1)) 0 1 (m + 3 + c)
                  (lo + rtLen rest + 1) hi ptl1 Hptl Hlo ltac:(nlia)) as [Hac _].
    rewrite Hac. reflexivity.
Qed.

Lemma canSkTag_congr base fc0 lo hi go1 go2 tag m c rest :
  (forall md, rtModeVal md <= m + c + 2 -> go1 md = go2 md) ->
  GoodRT lo hi rest -> lo + rtLen rest + 1 < 500 -> 540 <= hi -> m + c < 16384 ->
  canSkTag go1 tag m c (shiftRT base fc0 rest) = canSkTag go2 tag m c rest.
Proof.
  intros Hgo Hrt Hlo Hhi Hc. unfold canSkTag.
  destruct (eq0_spec m) as [->|Hm0]; cbn [negb].
  - destruct tag; try reflexivity; apply Hgo; cbn [rtModeVal]; nlia.
  - apply (canS0Tag_congr base fc0 lo hi go1 go2 tag (m - 1) c rest);
      [intros md Hmd; apply Hgo; nlia | exact Hrt | exact Hlo | exact Hhi | nlia].
Qed.

Lemma canRipRT_shift base fc0 :
  forall rt mode lo hi,
    GoodRT lo hi rt -> lo + rtRawCap rt + rtLen rt < 500 -> 550 <= hi ->
    rtModeVal mode + rtMSum rt + 4 * rtLen rt + 4 * rtRawLen rt < 16300 ->
    canRipRT (shiftRT base fc0 rt) mode = canRipRT rt mode.
Proof.
  induction rt as [km|tag m rest IH|m s]; intros mode lo hi Hrt Hlo Hhi Hc;
    cbn [shiftRT canRipRT rtRawCap rtLen rtMSum rtRawLen GoodRT] in *.
  - destruct mode; cbn [rtModeVal] in Hc;
      try (eapply (canWallS0_shift base fc0 lo hi); [nlia | exact Hrt | nlia | nlia]);
      try (eapply (canWallSt1_shift base fc0 lo hi); [nlia | exact Hrt | nlia | nlia]);
      try (eapply (canWallS23_shift base fc0 lo hi); [nlia | exact Hrt | nlia | nlia]).
  - cbv zeta.
    assert (Hih : forall md, rtModeVal md <= rtModeVal mode + m + 3 ->
              canRipRT (shiftRT base fc0 rest) md = canRipRT rest md).
    { intros md Hmd. apply (IH md lo hi Hrt ltac:(nlia) Hhi ltac:(nlia)). }
    destruct mode as [c|c|c|c|ma c|ma c|ma c|ma c|ma c]; cbn [rtModeVal] in Hc, Hih.
    + apply (canS0Tag_congr base fc0 lo hi _ _ tag m c rest);
        [intros md Hmd; apply Hih; nlia | exact Hrt | nlia | nlia | nlia].
    + apply (canSkTag_congr base fc0 lo hi _ _ tag m c rest);
        [intros md Hmd; apply Hih; nlia | exact Hrt | nlia | nlia | nlia].
    + apply (canSkTag_congr base fc0 lo hi _ _ tag m c rest);
        [intros md Hmd; apply Hih; nlia | exact Hrt | nlia | nlia | nlia].
    + apply (canSkTag_congr base fc0 lo hi _ _ tag m c rest);
        [intros md Hmd; apply Hih; nlia | exact Hrt | nlia | nlia | nlia].
    + unfold canA41Tag. destruct tag;
        try (apply (canS0Tag_congr base fc0 lo hi _ _ _ m ((ma + c) / 2) rest);
             [intros md Hmd; apply Hih; nlia | exact Hrt | nlia | nlia | nlia]);
        (destruct (eq0 m); [destruct (4 <=? ma); [apply Hih; cbn [rtModeVal]; nlia | reflexivity]|];
         destruct (eq1 m); [destruct (2 <=? ma); [apply Hih; cbn [rtModeVal]; nlia | reflexivity]|];
         apply (canS0Tag_congr base fc0 lo hi _ _ _ m ((ma + c) / 2) rest);
         [intros md Hmd; apply Hih; nlia | exact Hrt | nlia | nlia | nlia]).
    + unfold canA44Tag. destruct tag;
        try (apply (canSkTag_congr base fc0 lo hi _ _ _ m ((1 + (ma + c) / 2) / 2) rest);
             [intros md Hmd; apply Hih; nlia | exact Hrt | nlia | nlia | nlia]);
        (destruct (eq0 m); [destruct (2 <=? ma); [apply Hih; cbn [rtModeVal]; nlia | reflexivity]|];
         apply (canSkTag_congr base fc0 lo hi _ _ _ m ((1 + (ma + c) / 2) / 2) rest);
         [intros md Hmd; apply Hih; nlia | exact Hrt | nlia | nlia | nlia]).
    + unfold canA14Tag. destruct tag;
        try (apply (canSkTag_congr base fc0 lo hi _ _ _ m ((1 + (ma + 1) + c) / 2) rest);
             [intros md Hmd; apply Hih; nlia | exact Hrt | nlia | nlia | nlia]).
      * destruct (eq0 m); [apply Hih; cbn [rtModeVal]; nlia|].
        apply (canSkTag_congr base fc0 lo hi _ _ T41 m ((1 + (ma + 1) + c) / 2) rest);
          [intros md Hmd; apply Hih; nlia | exact Hrt | nlia | nlia | nlia].
      * destruct (eq0 m); [apply Hih; cbn [rtModeVal]; nlia|].
        apply (canSkTag_congr base fc0 lo hi _ _ T14 m ((1 + (ma + 1) + c) / 2) rest);
          [intros md Hmd; apply Hih; nlia | exact Hrt | nlia | nlia | nlia].
      * destruct (eq0 m); [apply Hih; cbn [rtModeVal]; nlia|].
        apply (canSkTag_congr base fc0 lo hi _ _ T44 m ((1 + (ma + 1) + c) / 2) rest);
          [intros md Hmd; apply Hih; nlia | exact Hrt | nlia | nlia | nlia].
      * destruct (eq0 m); [destruct (4 <=? ma); [apply Hih; cbn [rtModeVal]; nlia | reflexivity]|].
        destruct (eq1 m); [destruct (2 <=? ma); [apply Hih; cbn [rtModeVal]; nlia | reflexivity]|].
        destruct (eq2 m); [apply Hih; cbn [rtModeVal]; nlia|].
        apply (canSkTag_congr base fc0 lo hi _ _ T71 m ((1 + (ma + 1) + c) / 2) rest);
          [intros md Hmd; apply Hih; nlia | exact Hrt | nlia | nlia | nlia].
      * destruct (eq0 m); [destruct (4 <=? ma); [apply Hih; cbn [rtModeVal]; nlia | reflexivity]|].
        destruct (eq1 m); [destruct (2 <=? ma); [apply Hih; cbn [rtModeVal]; nlia | reflexivity]|].
        destruct (eq2 m); [apply Hih; cbn [rtModeVal]; nlia|].
        apply (canSkTag_congr base fc0 lo hi _ _ T74 m ((1 + (ma + 1) + c) / 2) rest);
          [intros md Hmd; apply Hih; nlia | exact Hrt | nlia | nlia | nlia].
      * destruct (eq0 m); [apply Hih; cbn [rtModeVal]; nlia|].
        apply (canSkTag_congr base fc0 lo hi _ _ T47 m ((1 + (ma + 1) + c) / 2) rest);
          [intros md Hmd; apply Hih; nlia | exact Hrt | nlia | nlia | nlia].
    + unfold canA1414Tag. destruct tag;
        try (apply (canSkTag_congr base fc0 lo hi _ _ _ m ((1 + (1 + (ma + 1) + c) / 2) / 2) rest);
             [intros md Hmd; apply Hih; nlia | exact Hrt | nlia | nlia | nlia]);
        (destruct (eq0 m); [apply Hih; cbn [rtModeVal]; nlia|];
         apply (canSkTag_congr base fc0 lo hi _ _ _ m ((1 + (1 + (ma + 1) + c) / 2) / 2) rest);
         [intros md Hmd; apply Hih; nlia | exact Hrt | nlia | nlia | nlia]).
    + unfold canA17Tag. destruct tag;
        try (apply (canSkTag_congr base fc0 lo hi _ _ _ m ((1 + (ma + 1) + c) / 4) rest);
             [intros md Hmd; apply Hih; nlia | exact Hrt | nlia | nlia | nlia]);
        (destruct (eq0 m); [destruct (2 <=? ma); [apply Hih; cbn [rtModeVal]; nlia | reflexivity]|];
         apply (canSkTag_congr base fc0 lo hi _ _ _ m ((1 + (ma + 1) + c) / 4) rest);
         [intros md Hmd; apply Hih; nlia | exact Hrt | nlia | nlia | nlia]).
  - destruct mode as [c|c|c|c|ma c|ma c|ma c|ma c|ma c]; cbn [rtModeVal] in Hc; cbv zeta;
      try (match goal with |- (stepRip _ ?rm).(ro_ok) = _ =>
             exact (proj1 (stepRip_shift base fc0 s rm lo hi Hrt ltac:(nlia) Hhi ltac:(cbn [ripModeVal]; nlia))) end);
      destruct (eq0 m); try reflexivity;
      match goal with |- (stepRip _ ?rm).(ro_ok) = _ =>
        exact (proj1 (stepRip_shift base fc0 s rm lo hi Hrt ltac:(nlia) Hhi ltac:(cbn [ripModeVal]; nlia))) end.
Qed.

Lemma appWallSt1_shift10 base fc0 lo hi c km :
  c < 1024 -> (km <= lo \/ hi <= km) -> lo + 230 < 500 -> 542 <= hi ->
  appWallSt1 c (shiftK base km) = shiftRT base fc0 (appWallSt1 c km) /\
  exists lo', GoodRT lo' (hi - 42) (appWallSt1 c km) /\ lo' + rtLen (appWallSt1 c km) <= lo + 225.
Proof.
  intros Hc Hk Hlo Hhi.
  destruct (wallTailRT_shift base fc0 lo hi km Hk ltac:(nlia) ltac:(nlia)) as [HwtEq HwtG].
  assert (HwtLen : rtLen (wallTailRT km) = 0) by (unfold wallTailRT; destruct (eq0 km); reflexivity).
  unfold appWallSt1.
  destruct (eq2 c).
  { split; [reflexivity | exists lo; cbn [GoodRT rtLen]; split; [destruct Hk; [left; exact H | right; nlia] | nlia]]. }
  destruct (eq1 c).
  { split; [reflexivity | exists lo; cbn [GoodRT rtLen]; split; [destruct Hk; [left; exact H | right; nlia] | nlia]]. }
  destruct (eq3 c).
  { cbn [shiftRT GoodRT rtLen]. rewrite HwtEq.
    split; [reflexivity | exists lo; split; [eapply GoodRT_mono; [| |exact HwtG]; nlia | nlia]]. }
  destruct (eq4 c).
  { cbn [shiftRT GoodRT rtLen]. rewrite HwtEq.
    split; [reflexivity | exists lo; split; [eapply GoodRT_mono; [| |exact HwtG]; nlia | nlia]]. }
  destruct (eq0 c).
  { cbn [shiftRT GoodRT rtLen]. rewrite HwtEq.
    split; [reflexivity | exists lo; split; [eapply GoodRT_mono; [| |exact HwtG]; nlia | nlia]]. }
  destruct (wallBaseSt1_shiftK base fc0 lo hi km Hk ltac:(nlia) ltac:(nlia)) as [Hwb HwbG].
  pose proof (stackLen_wallBaseSt1 km) as Hlen.
  pose proof (brWeight_wallBaseSt1 km) as Hbw.
  rewrite Hwb.
  destruct (addCarryWall_shift_10 base fc0 lo (hi - 1) c (wallBaseSt1 km) Hc HwbG ltac:(nlia) ltac:(nlia)) as [_ [Haw2 HawG]].
  pose proof (brWeight_addCarryWall_10 c (wallBaseSt1 km) Hc) as HawB.
  rewrite Haw2.
  split.
  - apply (stackToRTape_shift base fc0 _ 0 (lo + 2 * stackLen (wallBaseSt1 km) + 125) (hi - 1 - 25) HawG ltac:(nlia) ltac:(nlia)).
  - exists (lo + 2 * stackLen (wallBaseSt1 km) + 125).
    pose proof (GoodRT_stackToRTape _ _ (addCarryWall c (wallBaseSt1 km)).(ro_tl) 0 HawG ltac:(nlia)) as Hgt.
    pose proof (rtLen_stackToRTape_le_brWeight (addCarryWall c (wallBaseSt1 km)).(ro_tl) 0) as Hrl.
    split; [eapply GoodRT_mono; [| |exact Hgt]; nlia | nlia].
Qed.

Lemma mkD2_bud base fc0 hi' B r m tl tl' :
  tl' = shiftRT base fc0 tl ->
  (exists lo', GoodRT lo' hi' tl /\ lo' + rtLen tl <= B) ->
  B + 2 < 500 -> 500 <= hi' ->
  mkD2 r m tl' = shiftRT base fc0 (mkD2 r m tl) /\
  exists lo'', GoodRT lo'' hi' (mkD2 r m tl) /\ lo'' + rtLen (mkD2 r m tl) <= B + 2.
Proof.
  intros Heq [lo' [Hgood Hle]] HB Hhi'. subst tl'.
  destruct (mkD2_shift base fc0 lo' hi' r m tl Hgood ltac:(nlia) Hhi') as [Hm1 Hm2].
  pose proof (rtLen_mkD2 r m tl).
  split; [exact Hm1 | exists (lo' + 1); split; [exact Hm2 | nlia]].
Qed.

Lemma mkD4_bud base fc0 hi' B r m tl tl' :
  tl' = shiftRT base fc0 tl ->
  (exists lo', GoodRT lo' hi' tl /\ lo' + rtLen tl <= B) ->
  mkD4 r m tl' = shiftRT base fc0 (mkD4 r m tl) /\
  exists lo'', GoodRT lo'' hi' (mkD4 r m tl) /\ lo'' + rtLen (mkD4 r m tl) <= B + 1.
Proof.
  intros Heq [lo' [Hgood Hle]]. subst tl'.
  destruct (mkD4_shift base fc0 lo' hi' r m tl Hgood) as [Hm1 Hm2].
  pose proof (rtLen_mkD4 r m tl).
  split; [exact Hm1 | exists lo'; split; [exact Hm2 | nlia]].
Qed.

Lemma mkD8_bud base fc0 hi' B r m tl tl' :
  tl' = shiftRT base fc0 tl ->
  (exists lo', GoodRT lo' hi' tl /\ lo' + rtLen tl <= B) ->
  B + 1 < 500 -> 500 <= hi' ->
  mkD8 r m tl' = shiftRT base fc0 (mkD8 r m tl) /\
  exists lo'', GoodRT lo'' hi' (mkD8 r m tl) /\ lo'' + rtLen (mkD8 r m tl) <= B + 1.
Proof.
  intros Heq [lo' [Hgood Hle]] HB Hhi'. subst tl'.
  split; [apply (mkD8_shift base fc0 lo' hi' r m tl Hgood ltac:(nlia) Hhi')|].
  unfold mkD8.
  destruct (eq0 r); [exists lo'; cbn [GoodRT rtLen]; split; [exact Hgood | nlia]|].
  destruct (eq4 r); [exists lo'; cbn [GoodRT rtLen]; split; [exact Hgood | nlia]|].
  destruct (r =? 6); [exists lo'; cbn [GoodRT rtLen]; split; [exact Hgood | nlia]|].
  destruct (eq7 r); [exists lo'; cbn [GoodRT rtLen]; split; [exact Hgood | nlia]|].
  exists (lo' + rtLen tl + 1). cbn [GoodRT rtLen].
  split; [apply GoodS_pushDig8, (proj2 (rtapeToStack_shift 0 FCBase tl lo' hi' Hgood ltac:(nlia) Hhi')) | nlia].
Qed.

Lemma appWallS0_shift10 base fc0 lo hi c km :
  c < 1024 -> (km <= lo \/ hi <= km) -> lo + 235 < 500 -> 543 <= hi ->
  appWallS0 c (shiftK base km) = shiftRT base fc0 (appWallS0 c km) /\
  exists lo', GoodRT lo' (hi - 43) (appWallS0 c km) /\ lo' + rtLen (appWallS0 c km) <= lo + 229.
Proof.
  intros Hc Hk Hlo Hhi. destruct Hk as [Hklo | Hkhi].
  - rewrite shiftK_of_lt by nlia. unfold appWallS0; cbv zeta.
    destruct (eq0_spec km) as [->|Hkm0].
    + cbn [shiftRT GoodRT rtLen]. rewrite shiftK_of_lt by nlia.
      split; [reflexivity | exists lo; split; [left; nlia | nlia]].
    + destruct (appWallSt1_shift10 base fc0 lo hi ((3 + (2 + c) / 2) / 2) (km - 1)
                  ltac:(nlia) ltac:(left; nlia) ltac:(nlia) ltac:(nlia)) as [HwEq HwB].
      rewrite shiftK_of_lt in HwEq by nlia.
      edestruct (mkD2_bud base fc0 (hi - 42) (lo + 225) ((3 + (2 + c) / 2) mod 2) 2 _ _ HwEq HwB ltac:(nlia) ltac:(nlia)) as [H1Eq H1B].
      edestruct (mkD2_bud base fc0 (hi - 42) (lo + 225 + 2) ((2 + c) mod 2) 2 _ _ H1Eq H1B ltac:(nlia) ltac:(nlia)) as [H2Eq [lo' [Hg Hle]]].
      split; [exact H2Eq | exists lo'; split; [eapply GoodRT_mono; [| |exact Hg]; nlia | nlia]].
  - rewrite shiftK_of_ge by nlia. unfold appWallS0; cbv zeta.
    destruct (eq0_spec (km + base)) as [H0|H0]; [nlia|].
    destruct (eq0_spec km) as [H1|H1]; [nlia|].
    replace (km + base - 1) with (shiftK base (km - 1)) by (rewrite shiftK_of_ge by nlia; nlia).
    destruct (appWallSt1_shift10 base fc0 lo (hi - 1) ((3 + (2 + c) / 2) / 2) (km - 1)
                ltac:(nlia) ltac:(right; nlia) ltac:(nlia) ltac:(nlia)) as [HwEq HwB].
    edestruct (mkD2_bud base fc0 (hi - 1 - 42) (lo + 225) ((3 + (2 + c) / 2) mod 2) 2 _ _ HwEq HwB ltac:(nlia) ltac:(nlia)) as [H1Eq H1B].
    edestruct (mkD2_bud base fc0 (hi - 1 - 42) (lo + 225 + 2) ((2 + c) mod 2) 2 _ _ H1Eq H1B ltac:(nlia) ltac:(nlia)) as [H2Eq [lo' [Hg Hle]]].
    split; [exact H2Eq | exists lo'; split; [eapply GoodRT_mono; [| |exact Hg]; nlia | nlia]].
Qed.

Lemma appWallS23_shift10 base fc0 lo hi c km :
  c < 1024 -> (km <= lo \/ hi <= km) -> lo + 235 < 500 -> 543 <= hi ->
  appWallS23 c (shiftK base km) = shiftRT base fc0 (appWallS23 c km) /\
  exists lo', GoodRT lo' (hi - 43) (appWallS23 c km) /\ lo' + rtLen (appWallS23 c km) <= lo + 229.
Proof.
  intros Hc Hk Hlo Hhi. destruct Hk as [Hklo | Hkhi].
  - rewrite shiftK_of_lt by nlia. unfold appWallS23; cbv zeta.
    destruct (eq0_spec km) as [->|Hkm0].
    + cbn [shiftRT GoodRT rtLen]. rewrite shiftK_of_lt by nlia.
      split; [reflexivity | exists lo; split; [left; nlia | nlia]].
    + destruct (appWallSt1_shift10 base fc0 lo hi ((3 + (1 + c) / 2) / 2) (km - 1)
                  ltac:(nlia) ltac:(left; nlia) ltac:(nlia) ltac:(nlia)) as [HwEq HwB].
      rewrite shiftK_of_lt in HwEq by nlia.
      edestruct (mkD2_bud base fc0 (hi - 42) (lo + 225) ((3 + (1 + c) / 2) mod 2) 2 _ _ HwEq HwB ltac:(nlia) ltac:(nlia)) as [H1Eq H1B].
      edestruct (mkD2_bud base fc0 (hi - 42) (lo + 225 + 2) ((1 + c) mod 2) 1 _ _ H1Eq H1B ltac:(nlia) ltac:(nlia)) as [H2Eq [lo' [Hg Hle]]].
      split; [exact H2Eq | exists lo'; split; [eapply GoodRT_mono; [| |exact Hg]; nlia | nlia]].
  - rewrite shiftK_of_ge by nlia. unfold appWallS23; cbv zeta.
    destruct (eq0_spec (km + base)) as [H0|H0]; [nlia|].
    destruct (eq0_spec km) as [H1|H1]; [nlia|].
    replace (km + base - 1) with (shiftK base (km - 1)) by (rewrite shiftK_of_ge by nlia; nlia).
    destruct (appWallSt1_shift10 base fc0 lo (hi - 1) ((3 + (1 + c) / 2) / 2) (km - 1)
                ltac:(nlia) ltac:(right; nlia) ltac:(nlia) ltac:(nlia)) as [HwEq HwB].
    edestruct (mkD2_bud base fc0 (hi - 1 - 42) (lo + 225) ((3 + (1 + c) / 2) mod 2) 2 _ _ HwEq HwB ltac:(nlia) ltac:(nlia)) as [H1Eq H1B].
    edestruct (mkD2_bud base fc0 (hi - 1 - 42) (lo + 225 + 2) ((1 + c) mod 2) 1 _ _ H1Eq H1B ltac:(nlia) ltac:(nlia)) as [H2Eq [lo' [Hg Hle]]].
    split; [exact H2Eq | exists lo'; split; [eapply GoodRT_mono; [| |exact Hg]; nlia | nlia]].
Qed.

Lemma wrap41_bud base fc0 hi' B ma c sub sub' :
  sub' = shiftRT base fc0 sub ->
  (exists lo', GoodRT lo' hi' sub /\ lo' + rtLen sub <= B) ->
  B + 2 < 500 -> 500 <= hi' ->
  wrap41 ma c sub' = shiftRT base fc0 (wrap41 ma c sub) /\
  exists lo'', GoodRT lo'' hi' (wrap41 ma c sub) /\ lo'' + rtLen (wrap41 ma c sub) <= B + 2.
Proof. intros. apply mkD2_bud; assumption. Qed.

Lemma wrap44_bud base fc0 hi' B ma c sub sub' :
  sub' = shiftRT base fc0 sub ->
  (exists lo', GoodRT lo' hi' sub /\ lo' + rtLen sub <= B) ->
  B + 4 < 500 -> 500 <= hi' ->
  wrap44 ma c sub' = shiftRT base fc0 (wrap44 ma c sub) /\
  exists lo'', GoodRT lo'' hi' (wrap44 ma c sub) /\ lo'' + rtLen (wrap44 ma c sub) <= B + 4.
Proof.
  intros Heq Hbud HB Hhi'. unfold wrap44; cbv zeta.
  edestruct (mkD2_bud base fc0 hi' B ((1 + (ma + c) / 2) mod 2) 0 sub sub' Heq Hbud ltac:(nlia) Hhi') as [H1Eq H1B].
  edestruct (mkD2_bud base fc0 hi' (B + 2) ((ma + c) mod 2) ma _ _ H1Eq H1B ltac:(nlia) Hhi') as [H2Eq [lo'' [Hg Hle]]].
  split; [exact H2Eq | exists lo''; split; [exact Hg | nlia]].
Qed.

Lemma wrap14_bud base fc0 hi' B ma c sub sub' :
  sub' = shiftRT base fc0 sub ->
  (exists lo', GoodRT lo' hi' sub /\ lo' + rtLen sub <= B) ->
  B + 2 < 500 -> 500 <= hi' ->
  wrap14 ma c sub' = shiftRT base fc0 (wrap14 ma c sub) /\
  exists lo'', GoodRT lo'' hi' (wrap14 ma c sub) /\ lo'' + rtLen (wrap14 ma c sub) <= B + 2.
Proof. intros. unfold wrap14; cbv zeta. apply mkD2_bud; assumption. Qed.

Lemma wrap1414_bud base fc0 hi' B ma c sub sub' :
  sub' = shiftRT base fc0 sub ->
  (exists lo', GoodRT lo' hi' sub /\ lo' + rtLen sub <= B) ->
  B + 4 < 500 -> 500 <= hi' ->
  wrap1414 ma c sub' = shiftRT base fc0 (wrap1414 ma c sub) /\
  exists lo'', GoodRT lo'' hi' (wrap1414 ma c sub) /\ lo'' + rtLen (wrap1414 ma c sub) <= B + 4.
Proof.
  intros Heq Hbud HB Hhi'. unfold wrap1414; cbv zeta.
  edestruct (mkD2_bud base fc0 hi' B ((1 + (1 + (ma + 1) + c) / 2) mod 2) 0 sub sub' Heq Hbud ltac:(nlia) Hhi') as [H1Eq H1B].
  edestruct (mkD2_bud base fc0 hi' (B + 2) ((1 + (ma + 1) + c) mod 2) (ma + 1) _ _ H1Eq H1B ltac:(nlia) Hhi') as [H2Eq [lo'' [Hg Hle]]].
  split; [exact H2Eq | exists lo''; split; [exact Hg | nlia]].
Qed.

Lemma wrap17_bud base fc0 hi' B ma c sub sub' :
  sub' = shiftRT base fc0 sub ->
  (exists lo', GoodRT lo' hi' sub /\ lo' + rtLen sub <= B) ->
  wrap17 ma c sub' = shiftRT base fc0 (wrap17 ma c sub) /\
  exists lo'', GoodRT lo'' hi' (wrap17 ma c sub) /\ lo'' + rtLen (wrap17 ma c sub) <= B + 1.
Proof. intros. unfold wrap17; cbv zeta. apply mkD4_bud; assumption. Qed.

Lemma appR24_bud base fc0 hi' B km d g c go1 go2 isS1 :
  (forall md, rtModeVal md <= km + c + 2 ->
    go1 md = shiftRT base fc0 (go2 md) /\
    exists lo', GoodRT lo' hi' (go2 md) /\ lo' + rtLen (go2 md) <= B) ->
  B + 5 < 500 -> 500 <= hi' ->
  appR24 km d g c go1 isS1 = shiftRT base fc0 (appR24 km d g c go2 isS1) /\
  exists lo'', GoodRT lo'' hi' (appR24 km d g c go2 isS1) /\
    lo'' + rtLen (appR24 km d g c go2 isS1) <= B + 5.
Proof.
  intros Hgo HB Hhi'. unfold appR24; cbv zeta. destruct isS1.
  - destruct (Hgo (MDS1 ((1 + ((km + c) / 2) / 4) / 2)) ltac:(cbn [rtModeVal]; nlia)) as [HsEq HsB].
    edestruct (mkD2_bud base fc0 hi' B) as [H1Eq H1B]; [exact HsEq | exact HsB | nlia | exact Hhi' |].
    edestruct (mkD4_bud base fc0 hi' (B + 2)) as [H2Eq H2B]; [exact H1Eq | exact H1B |].
    edestruct (mkD2_bud base fc0 hi' (B + 2 + 1)) as [H3Eq [lo'' [Hg Hle]]]; [exact H2Eq | exact H2B | nlia | exact Hhi' |].
    split; [exact H3Eq | exists lo''; split; [exact Hg | nlia]].
  - destruct (Hgo (MDS0 (((km + c) / 2) / 4)) ltac:(cbn [rtModeVal]; nlia)) as [HsEq HsB].
    edestruct (mkD4_bud base fc0 hi' B) as [H2Eq H2B]; [exact HsEq | exact HsB |].
    edestruct (mkD2_bud base fc0 hi' (B + 1)) as [H3Eq [lo'' [Hg Hle]]]; [exact H2Eq | exact H2B | nlia | exact Hhi' |].
    split; [exact H3Eq | exists lo''; split; [exact Hg | nlia]].
Qed.

Lemma appS0Tag_bud base fc0 lo hi hi' B go1 go2 tag m c rest :
  (forall md, rtModeVal md <= m + c + 2 ->
    go1 md = shiftRT base fc0 (go2 md) /\
    exists lo', GoodRT lo' hi' (go2 md) /\ lo' + rtLen (go2 md) <= B) ->
  GoodRT lo hi rest -> lo + 3 * rtLen rest + rtRawBW rest + 75 <= B ->
  B + 3 < 500 -> 540 <= hi -> 500 <= hi' -> hi' <= hi - 26 -> m + c < 1000 ->
  appS0Tag go1 tag m c (shiftRT base fc0 rest) = shiftRT base fc0 (appS0Tag go2 tag m c rest) /\
  exists lo'', GoodRT lo'' hi' (appS0Tag go2 tag m c rest) /\
    lo'' + rtLen (appS0Tag go2 tag m c rest) <= B + 3.
Proof.
  intros Hgo Hrt Hlo HB Hhi Hhi' Hhile Hc. destruct tag; cbn [appS0Tag]; cbv zeta.
  - destruct (Hgo (MDA41 m c) ltac:(cbn [rtModeVal]; nlia)) as [H1 [lo'' [Hg Hle]]].
    split; [exact H1 | exists lo''; split; [exact Hg | nlia]].
  - destruct (Hgo (MDA14 m c) ltac:(cbn [rtModeVal]; nlia)) as [H1 [lo'' [Hg Hle]]].
    split; [exact H1 | exists lo''; split; [exact Hg | nlia]].
  - destruct (Hgo (MDA44 m c) ltac:(cbn [rtModeVal]; nlia)) as [H1 [lo'' [Hg Hle]]].
    split; [exact H1 | exists lo''; split; [exact Hg | nlia]].
  - destruct (Hgo (MDS0 ((m - 2 + c) / 4)) ltac:(cbn [rtModeVal]; nlia)) as [H1 H1B].
    edestruct (mkD4_bud base fc0 hi' B) as [H2 [lo'' [Hg Hle]]]; [exact H1 | exact H1B |].
    split; [exact H2 | exists lo''; split; [exact Hg | nlia]].
  - destruct (Hgo (MDA17 m c) ltac:(cbn [rtModeVal]; nlia)) as [H1 [lo'' [Hg Hle]]].
    split; [exact H1 | exists lo''; split; [exact Hg | nlia]].
  - destruct (Hgo (MDS1 ((1 + (m - 2 + c) / 4) / 2)) ltac:(cbn [rtModeVal]; nlia)) as [H1 H1B].
    edestruct (mkD2_bud base fc0 hi' B) as [H2 H2B]; [exact H1 | exact H1B | nlia | exact Hhi' |].
    edestruct (mkD4_bud base fc0 hi' (B + 2)) as [H3 [lo'' [Hg Hle]]]; [exact H2 | exact H2B |].
    split; [exact H3 | exists lo''; split; [exact Hg | nlia]].
  - destruct (Hgo (MDS2 ((1 + (m + c) / 2) / 4)) ltac:(cbn [rtModeVal]; nlia)) as [H1 H1B].
    edestruct (mkD4_bud base fc0 hi' B) as [H2 H2B]; [exact H1 | exact H1B |].
    edestruct (mkD2_bud base fc0 hi' (B + 1)) as [H3 [lo'' [Hg Hle]]]; [exact H2 | exact H2B | nlia | exact Hhi' |].
    split; [exact H3 | exists lo''; split; [exact Hg | nlia]].
  - destruct (Hgo (MDS0 ((m - 6 + c) / 8)) ltac:(cbn [rtModeVal]; nlia)) as [H1 H1B].
    edestruct (mkD8_bud base fc0 hi' B) as [H2 [lo'' [Hg Hle]]]; [exact H1 | exact H1B | nlia | exact Hhi' |].
    split; [exact H2 | exists lo''; split; [exact Hg | nlia]].
  - destruct (Hgo (MDS3 ((1 + (m + 1) + c) / 8)) ltac:(cbn [rtModeVal]; nlia)) as [H1 H1B].
    edestruct (mkD8_bud base fc0 hi' B) as [H2 [lo'' [Hg Hle]]]; [exact H1 | exact H1B | nlia | exact Hhi' |].
    split; [exact H2 | exists lo''; split; [exact Hg | nlia]].
  - pose proof (splitHead11_shift base fc0 lo hi rest Hrt ltac:(nlia) ltac:(nlia)) as Hsp.
    pose proof (brWeight_splitHead11 rest) as HspB.
    destruct (splitHead11 rest) as [n1 ptl1] eqn:Hs1.
    destruct (splitHead11 (shiftRT base fc0 rest)) as [n2 ptl2] eqn:Hs2.
    cbn [fst snd] in Hsp, HspB. destruct Hsp as [-> [-> Hptl]].
    pose proof (bitsLen_bitsOfN_pow 10 (m + 3 + c - 1) ltac:(nlia)) as Hbl.
    pose proof (addCarryBits_shift base fc0 (bitsOfN (m + 3 + c - 1)) 0 1 (m + 3 + c)
                  (lo + rtLen rest + 1) hi ptl1 Hptl ltac:(nlia) ltac:(nlia)) as [_ [Hac2 HacG]].
    pose proof (brWeight_addCarryBits (bitsOfN (m + 3 + c - 1)) 0 1 (m + 3 + c) ptl1) as HacB.
    rewrite Hac2.
    split.
    + apply (stackToRTape_shift base fc0 _ (n1 + (m + 3)) (lo + rtLen rest + 1)
               (hi - (2 * bitsLen (bitsOfN (m + 3 + c - 1)) + 1)) HacG ltac:(nlia) ltac:(nlia)).
    + exists (lo + rtLen rest + 1).
      pose proof (GoodRT_stackToRTape _ _ (addCarryBits (bitsOfN (m + 3 + c - 1)) 0 1 (m + 3 + c) ptl1).(cr_tl)
                    (n1 + (m + 3)) HacG ltac:(nlia)) as Hgt.
      pose proof (rtLen_stackToRTape_le_brWeight (addCarryBits (bitsOfN (m + 3 + c - 1)) 0 1 (m + 3 + c) ptl1).(cr_tl)
                    (n1 + (m + 3))) as Hrl.
      split; [eapply GoodRT_mono; [| |exact Hgt]; nlia | nlia].
Qed.

Lemma appSkTag_bud base fc0 lo hi hi' B go1 go2 tag m c rest :
  (forall md, rtModeVal md <= m + c + 2 ->
    go1 md = shiftRT base fc0 (go2 md) /\
    exists lo', GoodRT lo' hi' (go2 md) /\ lo' + rtLen (go2 md) <= B) ->
  GoodRT lo hi rest -> lo + 3 * rtLen rest + rtRawBW rest + 75 <= B ->
  B + 3 < 500 -> 540 <= hi -> 500 <= hi' -> hi' <= hi - 26 -> m + c < 1000 ->
  appSkTag go1 tag m c (shiftRT base fc0 rest) = shiftRT base fc0 (appSkTag go2 tag m c rest) /\
  exists lo'', GoodRT lo'' hi' (appSkTag go2 tag m c rest) /\
    lo'' + rtLen (appSkTag go2 tag m c rest) <= B + 3.
Proof.
  intros Hgo Hrt Hlo HB Hhi Hhi' Hhile Hc. unfold appSkTag.
  destruct (eq0_spec m) as [->|Hm0]; cbn [negb].
  - destruct tag; cbv zeta;
      try (cbn [shiftRT GoodRT rtLen]; rewrite shiftK_of_lt by nlia;
           split; [reflexivity | exists 0; split; [left; nlia | nlia]]).
    + destruct (Hgo (MDS1 ((1 + c) / 2)) ltac:(cbn [rtModeVal]; nlia)) as [H1 H1B].
      edestruct (mkD2_bud base fc0 hi' B) as [H2 [lo'' [Hg Hle]]]; [exact H1 | exact H1B | nlia | exact Hhi' |].
      split; [exact H2 | exists lo''; split; [exact Hg | nlia]].
    + destruct (Hgo (MDS2 ((1 + c) / 4)) ltac:(cbn [rtModeVal]; nlia)) as [H1 H1B].
      edestruct (mkD4_bud base fc0 hi' B) as [H2 [lo'' [Hg Hle]]]; [exact H1 | exact H1B |].
      split; [exact H2 | exists lo''; split; [exact Hg | nlia]].
    + destruct (Hgo (MDS3 ((1 + c) / 8)) ltac:(cbn [rtModeVal]; nlia)) as [H1 H1B].
      edestruct (mkD8_bud base fc0 hi' B) as [H2 [lo'' [Hg Hle]]]; [exact H1 | exact H1B | nlia | exact Hhi' |].
      split; [exact H2 | exists lo''; split; [exact Hg | nlia]].
  - apply (appS0Tag_bud base fc0 lo hi hi' B go1 go2 tag (m - 1) c rest);
      [intros md Hmd; apply Hgo; nlia | exact Hrt | exact Hlo | exact HB | exact Hhi | exact Hhi' | exact Hhile | nlia].
Qed.

Fixpoint rtOutBud (rt : RTape) : N :=
  match rt with
  | RWall _ => 235
  | RRaw _ s => ripCap s + brWeight s + 3 * stackLen s + 90
  | RCons _ _ tl => rtOutBud tl + 7
  end.

Lemma rtOutBud_ge rt : 3 * rtLen rt + rtRawBW rt + 75 <= rtOutBud rt.
Proof. induction rt; cbn [rtLen rtRawBW rtOutBud]; nlia. Qed.

Lemma applyRipRT_shift base fc0 :
  forall rt mode lo hi,
    GoodRT lo hi rt -> lo + rtOutBud rt < 495 -> 550 <= hi ->
    rtModeVal mode + rtMSum rt + 4 * rtLen rt + 4 * rtRawLen rt < 950 ->
    applyRipRT (shiftRT base fc0 rt) mode = shiftRT base fc0 (applyRipRT rt mode) /\
    exists lo', GoodRT lo' (hi - 46) (applyRipRT rt mode) /\
      lo' + rtLen (applyRipRT rt mode) <= lo + rtOutBud rt.
Proof.
  induction rt as [km|tag m rest IH|m s]; intros mode lo hi Hrt Hlo Hhi Hc;
    cbn [shiftRT applyRipRT rtOutBud rtMSum rtLen rtRawLen GoodRT] in *.
  - (* RWall km *)
    destruct mode as [c|c|c|c|ma c|ma c|ma c|ma c|ma c]; cbn [rtModeVal] in Hc.
    + destruct (appWallS0_shift10 base fc0 lo hi c km ltac:(nlia) Hrt ltac:(nlia) ltac:(nlia)) as [Heq [lo' [Hg Hle]]].
      split; [exact Heq | exists lo'; split; [eapply GoodRT_mono; [| |exact Hg]; nlia | nlia]].
    + destruct (appWallSt1_shift10 base fc0 lo hi c km ltac:(nlia) Hrt ltac:(nlia) ltac:(nlia)) as [Heq [lo' [Hg Hle]]].
      split; [exact Heq | exists lo'; split; [eapply GoodRT_mono; [| |exact Hg]; nlia | nlia]].
    + destruct (appWallS23_shift10 base fc0 lo hi c km ltac:(nlia) Hrt ltac:(nlia) ltac:(nlia)) as [Heq [lo' [Hg Hle]]].
      split; [exact Heq | exists lo'; split; [eapply GoodRT_mono; [| |exact Hg]; nlia | nlia]].
    + destruct (appWallS23_shift10 base fc0 lo hi c km ltac:(nlia) Hrt ltac:(nlia) ltac:(nlia)) as [Heq [lo' [Hg Hle]]].
      split; [exact Heq | exists lo'; split; [eapply GoodRT_mono; [| |exact Hg]; nlia | nlia]].
    + destruct (appWallS0_shift10 base fc0 lo hi ((ma + c) / 2) km ltac:(nlia) Hrt ltac:(nlia) ltac:(nlia)) as [H1 H1B].
      edestruct (wrap41_bud base fc0 (hi - 43) (lo + 229) ma c _ _ H1 H1B ltac:(nlia) ltac:(nlia)) as [H2 [lo' [Hg Hle]]].
      split; [exact H2 | exists lo'; split; [eapply GoodRT_mono; [| |exact Hg]; nlia | nlia]].
    + destruct (appWallSt1_shift10 base fc0 lo hi ((1 + (ma + c) / 2) / 2) km ltac:(nlia) Hrt ltac:(nlia) ltac:(nlia)) as [H1 H1B].
      edestruct (wrap44_bud base fc0 (hi - 42) (lo + 225) ma c _ _ H1 H1B ltac:(nlia) ltac:(nlia)) as [H2 [lo' [Hg Hle]]].
      split; [exact H2 | exists lo'; split; [eapply GoodRT_mono; [| |exact Hg]; nlia | nlia]].
    + destruct (appWallSt1_shift10 base fc0 lo hi ((1 + (ma + 1) + c) / 2) km ltac:(nlia) Hrt ltac:(nlia) ltac:(nlia)) as [H1 H1B].
      edestruct (wrap14_bud base fc0 (hi - 42) (lo + 225) ma c _ _ H1 H1B ltac:(nlia) ltac:(nlia)) as [H2 [lo' [Hg Hle]]].
      split; [exact H2 | exists lo'; split; [eapply GoodRT_mono; [| |exact Hg]; nlia | nlia]].
    + destruct (appWallSt1_shift10 base fc0 lo hi ((1 + (1 + (ma + 1) + c) / 2) / 2) km ltac:(nlia) Hrt ltac:(nlia) ltac:(nlia)) as [H1 H1B].
      edestruct (wrap1414_bud base fc0 (hi - 42) (lo + 225) ma c _ _ H1 H1B ltac:(nlia) ltac:(nlia)) as [H2 [lo' [Hg Hle]]].
      split; [exact H2 | exists lo'; split; [eapply GoodRT_mono; [| |exact Hg]; nlia | nlia]].
    + destruct (appWallS23_shift10 base fc0 lo hi ((1 + (ma + 1) + c) / 4) km ltac:(nlia) Hrt ltac:(nlia) ltac:(nlia)) as [H1 H1B].
      edestruct (wrap17_bud base fc0 (hi - 43) (lo + 229) ma c _ _ H1 H1B) as [H2 [lo' [Hg Hle]]].
      split; [exact H2 | exists lo'; split; [eapply GoodRT_mono; [| |exact Hg]; nlia | nlia]].
  - (* RCons tag m rest *)
    cbv zeta. pose proof (rtOutBud_ge rest) as HbudGe.
    assert (Hih : forall md, rtModeVal md <= rtModeVal mode + m + 3 ->
      applyRipRT (shiftRT base fc0 rest) md = shiftRT base fc0 (applyRipRT rest md) /\
      exists lo', GoodRT lo' (hi - 46) (applyRipRT rest md) /\
        lo' + rtLen (applyRipRT rest md) <= lo + rtOutBud rest).
    { intros md Hmd. apply (IH md lo hi Hrt ltac:(nlia) Hhi ltac:(nlia)). }
    assert (Htriv : RWall 0 = shiftRT base fc0 (RWall 0) /\
      exists lo', GoodRT lo' (hi - 46) (RWall 0) /\ lo' + rtLen (RWall 0) <= lo + (rtOutBud rest + 7)).
    { cbn [shiftRT GoodRT rtLen]. rewrite shiftK_of_lt by nlia.
      split; [reflexivity | exists 0; split; [left; nlia | nlia]]. }
    destruct mode as [c|c|c|c|ma c|ma c|ma c|ma c|ma c]; cbn [rtModeVal] in Hc, Hih.
    + edestruct (appS0Tag_bud base fc0 lo hi (hi - 46) (lo + rtOutBud rest) _ _ tag m c rest
                  (fun md Hmd => Hih md ltac:(nlia)) Hrt ltac:(nlia) ltac:(nlia) ltac:(nlia) ltac:(nlia) ltac:(nlia) ltac:(nlia))
        as [H1 [lo' [Hg Hle]]].
      split; [exact H1 | exists lo'; split; [exact Hg | eapply N.le_trans; [exact Hle | nlia]]].
    + edestruct (appSkTag_bud base fc0 lo hi (hi - 46) (lo + rtOutBud rest) _ _ tag m c rest
                  (fun md Hmd => Hih md ltac:(nlia)) Hrt ltac:(nlia) ltac:(nlia) ltac:(nlia) ltac:(nlia) ltac:(nlia) ltac:(nlia))
        as [H1 [lo' [Hg Hle]]].
      split; [exact H1 | exists lo'; split; [exact Hg | eapply N.le_trans; [exact Hle | nlia]]].
    + edestruct (appSkTag_bud base fc0 lo hi (hi - 46) (lo + rtOutBud rest) _ _ tag m c rest
                  (fun md Hmd => Hih md ltac:(nlia)) Hrt ltac:(nlia) ltac:(nlia) ltac:(nlia) ltac:(nlia) ltac:(nlia) ltac:(nlia))
        as [H1 [lo' [Hg Hle]]].
      split; [exact H1 | exists lo'; split; [exact Hg | eapply N.le_trans; [exact Hle | nlia]]].
    + edestruct (appSkTag_bud base fc0 lo hi (hi - 46) (lo + rtOutBud rest) _ _ tag m c rest
                  (fun md Hmd => Hih md ltac:(nlia)) Hrt ltac:(nlia) ltac:(nlia) ltac:(nlia) ltac:(nlia) ltac:(nlia) ltac:(nlia))
        as [H1 [lo' [Hg Hle]]].
      split; [exact H1 | exists lo'; split; [exact Hg | eapply N.le_trans; [exact Hle | nlia]]].
    + (* MDA41 ma c *)
      assert (Hwrap : forall t,
        wrap41 ma c (appS0Tag (fun md => applyRipRT (shiftRT base fc0 rest) md) t m ((ma + c) / 2) (shiftRT base fc0 rest)) =
          shiftRT base fc0 (wrap41 ma c (appS0Tag (fun md => applyRipRT rest md) t m ((ma + c) / 2) rest)) /\
        exists lo', GoodRT lo' (hi - 46) (wrap41 ma c (appS0Tag (fun md => applyRipRT rest md) t m ((ma + c) / 2) rest)) /\
          lo' + rtLen (wrap41 ma c (appS0Tag (fun md => applyRipRT rest md) t m ((ma + c) / 2) rest)) <= lo + (rtOutBud rest + 7)).
      { intro t.
        edestruct (appS0Tag_bud base fc0 lo hi (hi - 46) (lo + rtOutBud rest) _ _ t m ((ma + c) / 2) rest
                    (fun md Hmd => Hih md ltac:(nlia)) Hrt ltac:(nlia) ltac:(nlia) ltac:(nlia) ltac:(nlia) ltac:(nlia) ltac:(nlia)) as [H1 H1B].
        edestruct (wrap41_bud base fc0 (hi - 46) (lo + rtOutBud rest + 3) ma c _ _ H1 H1B ltac:(nlia) ltac:(nlia)) as [H2 [lo' [Hg Hle]]].
        split; [exact H2 | exists lo'; split; [exact Hg | eapply N.le_trans; [exact Hle | nlia]]]. }
      unfold appA41Tag. destruct tag; try apply Hwrap;
        (destruct (eq0 m); [destruct (4 <=? ma); [|exact Htriv];
           match goal with |- context [appR24 _ _ _ _ _ ?b] => edestruct (appR24_bud base fc0 (hi - 46) (lo + rtOutBud rest) (ma - 4) 4 0 c _ _ b
                       (fun md Hmd => Hih md ltac:(nlia)) ltac:(nlia) ltac:(nlia)) as [H1 [lo' [Hg Hle]]] end;
           split; [exact H1 | exists lo'; split; [exact Hg | eapply N.le_trans; [exact Hle | nlia]]]|];
         destruct (eq1 m); [destruct (2 <=? ma); [|exact Htriv];
           match goal with |- context [appR24 _ _ _ _ _ ?b] => edestruct (appR24_bud base fc0 (hi - 46) (lo + rtOutBud rest) (ma - 2) 2 1 c _ _ b
                       (fun md Hmd => Hih md ltac:(nlia)) ltac:(nlia) ltac:(nlia)) as [H1 [lo' [Hg Hle]]] end;
           split; [exact H1 | exists lo'; split; [exact Hg | eapply N.le_trans; [exact Hle | nlia]]]|];
         apply Hwrap).
    + (* MDA44 ma c *)
      assert (Hwrap : forall t,
        wrap44 ma c (appSkTag (fun md => applyRipRT (shiftRT base fc0 rest) md) t m ((1 + (ma + c) / 2) / 2) (shiftRT base fc0 rest)) =
          shiftRT base fc0 (wrap44 ma c (appSkTag (fun md => applyRipRT rest md) t m ((1 + (ma + c) / 2) / 2) rest)) /\
        exists lo', GoodRT lo' (hi - 46) (wrap44 ma c (appSkTag (fun md => applyRipRT rest md) t m ((1 + (ma + c) / 2) / 2) rest)) /\
          lo' + rtLen (wrap44 ma c (appSkTag (fun md => applyRipRT rest md) t m ((1 + (ma + c) / 2) / 2) rest)) <= lo + (rtOutBud rest + 7)).
      { intro t.
        edestruct (appSkTag_bud base fc0 lo hi (hi - 46) (lo + rtOutBud rest) _ _ t m ((1 + (ma + c) / 2) / 2) rest
                    (fun md Hmd => Hih md ltac:(nlia)) Hrt ltac:(nlia) ltac:(nlia) ltac:(nlia) ltac:(nlia) ltac:(nlia) ltac:(nlia)) as [H1 H1B].
        edestruct (wrap44_bud base fc0 (hi - 46) (lo + rtOutBud rest + 3) ma c _ _ H1 H1B ltac:(nlia) ltac:(nlia)) as [H2 [lo' [Hg Hle]]].
        split; [exact H2 | exists lo'; split; [exact Hg | eapply N.le_trans; [exact Hle | nlia]]]. }
      unfold appA44Tag. destruct tag; try apply Hwrap;
        (destruct (eq0 m); [destruct (2 <=? ma); [|exact Htriv];
           match goal with |- context [appR24 _ _ _ _ _ ?b] => edestruct (appR24_bud base fc0 (hi - 46) (lo + rtOutBud rest) (ma - 2) 2 0 c _ _ b
                       (fun md Hmd => Hih md ltac:(nlia)) ltac:(nlia) ltac:(nlia)) as [H1 [lo' [Hg Hle]]] end;
           split; [exact H1 | exists lo'; split; [exact Hg | eapply N.le_trans; [exact Hle | nlia]]]|];
         apply Hwrap).
    + (* MDA14 ma c *)
      assert (Hwrap : forall t,
        wrap14 ma c (appSkTag (fun md => applyRipRT (shiftRT base fc0 rest) md) t m ((1 + (ma + 1) + c) / 2) (shiftRT base fc0 rest)) =
          shiftRT base fc0 (wrap14 ma c (appSkTag (fun md => applyRipRT rest md) t m ((1 + (ma + 1) + c) / 2) rest)) /\
        exists lo', GoodRT lo' (hi - 46) (wrap14 ma c (appSkTag (fun md => applyRipRT rest md) t m ((1 + (ma + 1) + c) / 2) rest)) /\
          lo' + rtLen (wrap14 ma c (appSkTag (fun md => applyRipRT rest md) t m ((1 + (ma + 1) + c) / 2) rest)) <= lo + (rtOutBud rest + 7)).
      { intro t.
        edestruct (appSkTag_bud base fc0 lo hi (hi - 46) (lo + rtOutBud rest) _ _ t m ((1 + (ma + 1) + c) / 2) rest
                    (fun md Hmd => Hih md ltac:(nlia)) Hrt ltac:(nlia) ltac:(nlia) ltac:(nlia) ltac:(nlia) ltac:(nlia) ltac:(nlia)) as [H1 H1B].
        edestruct (wrap14_bud base fc0 (hi - 46) (lo + rtOutBud rest + 3) ma c _ _ H1 H1B ltac:(nlia) ltac:(nlia)) as [H2 [lo' [Hg Hle]]].
        split; [exact H2 | exists lo'; split; [exact Hg | eapply N.le_trans; [exact Hle | nlia]]]. }
      unfold appA14Tag. destruct tag; try apply Hwrap.
      * destruct (eq0 m); [|apply Hwrap]. cbv zeta.
        destruct (Hih (MDS0 ((ma + c) / 4)) ltac:(cbn [rtModeVal]; nlia)) as [H1 H1B].
        edestruct (mkD4_bud base fc0 (hi - 46) (lo + rtOutBud rest)) as [H2 [lo' [Hg Hle]]]; [exact H1 | exact H1B |].
        split; [exact H2 | exists lo'; split; [exact Hg | eapply N.le_trans; [exact Hle | nlia]]].
      * destruct (eq0 m); [|apply Hwrap].
        destruct (Hih (MDA1414 ma c) ltac:(cbn [rtModeVal]; nlia)) as [H1 [lo' [Hg Hle]]].
        split; [exact H1 | exists lo'; split; [exact Hg | eapply N.le_trans; [exact Hle | nlia]]].
      * destruct (eq0 m); [|apply Hwrap]. cbv zeta.
        destruct (Hih (MDS1 ((1 + (ma + c) / 4) / 2)) ltac:(cbn [rtModeVal]; nlia)) as [H1 H1B].
        edestruct (mkD2_bud base fc0 (hi - 46) (lo + rtOutBud rest)) as [H2 H2B]; [exact H1 | exact H1B | nlia | nlia |].
        edestruct (mkD4_bud base fc0 (hi - 46) (lo + rtOutBud rest + 2)) as [H3 [lo' [Hg Hle]]]; [exact H2 | exact H2B |].
        split; [exact H3 | exists lo'; split; [exact Hg | eapply N.le_trans; [exact Hle | nlia]]].
      * destruct (eq0 m).
        { destruct (4 <=? ma); [|exact Htriv]. cbv zeta.
          destruct (Hih (MDS0 ((ma - 4 + c) / 8)) ltac:(cbn [rtModeVal]; nlia)) as [H1 H1B].
          edestruct (mkD8_bud base fc0 (hi - 46) (lo + rtOutBud rest)) as [H2 [lo' [Hg Hle]]]; [exact H1 | exact H1B | nlia | nlia |].
          split; [exact H2 | exists lo'; split; [exact Hg | eapply N.le_trans; [exact Hle | nlia]]]. }
        destruct (eq1 m).
        { destruct (2 <=? ma); [|exact Htriv].
          edestruct (appR24_bud base fc0 (hi - 46) (lo + rtOutBud rest) (ma - 2) 3 0 c _ _ false
                      (fun md Hmd => Hih md ltac:(nlia)) ltac:(nlia) ltac:(nlia)) as [H1 [lo' [Hg Hle]]].
          split; [exact H1 | exists lo'; split; [exact Hg | eapply N.le_trans; [exact Hle | nlia]]]. }
        destruct (eq2 m); [|apply Hwrap].
        edestruct (appR24_bud base fc0 (hi - 46) (lo + rtOutBud rest) ma 1 1 c _ _ false
                    (fun md Hmd => Hih md ltac:(nlia)) ltac:(nlia) ltac:(nlia)) as [H1 [lo' [Hg Hle]]].
        split; [exact H1 | exists lo'; split; [exact Hg | eapply N.le_trans; [exact Hle | nlia]]].
      * destruct (eq0 m).
        { destruct (4 <=? ma); [|exact Htriv]. cbv zeta.
          destruct (Hih (MDS1 ((1 + (ma - 4 + c) / 8) / 2)) ltac:(cbn [rtModeVal]; nlia)) as [H1 H1B].
          edestruct (mkD2_bud base fc0 (hi - 46) (lo + rtOutBud rest)) as [H2 H2B]; [exact H1 | exact H1B | nlia | nlia |].
          edestruct (mkD8_bud base fc0 (hi - 46) (lo + rtOutBud rest + 2)) as [H3 [lo' [Hg Hle]]]; [exact H2 | exact H2B | nlia | nlia |].
          split; [exact H3 | exists lo'; split; [exact Hg | eapply N.le_trans; [exact Hle | nlia]]]. }
        destruct (eq1 m).
        { destruct (2 <=? ma); [|exact Htriv].
          edestruct (appR24_bud base fc0 (hi - 46) (lo + rtOutBud rest) (ma - 2) 3 0 c _ _ true
                      (fun md Hmd => Hih md ltac:(nlia)) ltac:(nlia) ltac:(nlia)) as [H1 [lo' [Hg Hle]]].
          split; [exact H1 | exists lo'; split; [exact Hg | eapply N.le_trans; [exact Hle | nlia]]]. }
        destruct (eq2 m); [|apply Hwrap].
        edestruct (appR24_bud base fc0 (hi - 46) (lo + rtOutBud rest) ma 1 1 c _ _ true
                    (fun md Hmd => Hih md ltac:(nlia)) ltac:(nlia) ltac:(nlia)) as [H1 [lo' [Hg Hle]]].
        split; [exact H1 | exists lo'; split; [exact Hg | eapply N.le_trans; [exact Hle | nlia]]].
      * destruct (eq0 m); [|apply Hwrap]. cbv zeta.
        destruct (Hih (MDS2 ((1 + (ma + c) / 4) / 4)) ltac:(cbn [rtModeVal]; nlia)) as [H1 H1B].
        edestruct (mkD4_bud base fc0 (hi - 46) (lo + rtOutBud rest)) as [H2 H2B]; [exact H1 | exact H1B |].
        edestruct (mkD4_bud base fc0 (hi - 46) (lo + rtOutBud rest + 1)) as [H3 [lo' [Hg Hle]]]; [exact H2 | exact H2B |].
        split; [exact H3 | exists lo'; split; [exact Hg | eapply N.le_trans; [exact Hle | nlia]]].
    + (* MDA1414 ma c *)
      assert (Hwrap : forall t,
        wrap1414 ma c (appSkTag (fun md => applyRipRT (shiftRT base fc0 rest) md) t m ((1 + (1 + (ma + 1) + c) / 2) / 2) (shiftRT base fc0 rest)) =
          shiftRT base fc0 (wrap1414 ma c (appSkTag (fun md => applyRipRT rest md) t m ((1 + (1 + (ma + 1) + c) / 2) / 2) rest)) /\
        exists lo', GoodRT lo' (hi - 46) (wrap1414 ma c (appSkTag (fun md => applyRipRT rest md) t m ((1 + (1 + (ma + 1) + c) / 2) / 2) rest)) /\
          lo' + rtLen (wrap1414 ma c (appSkTag (fun md => applyRipRT rest md) t m ((1 + (1 + (ma + 1) + c) / 2) / 2) rest)) <= lo + (rtOutBud rest + 7)).
      { intro t.
        edestruct (appSkTag_bud base fc0 lo hi (hi - 46) (lo + rtOutBud rest) _ _ t m ((1 + (1 + (ma + 1) + c) / 2) / 2) rest
                    (fun md Hmd => Hih md ltac:(nlia)) Hrt ltac:(nlia) ltac:(nlia) ltac:(nlia) ltac:(nlia) ltac:(nlia) ltac:(nlia)) as [H1 H1B].
        edestruct (wrap1414_bud base fc0 (hi - 46) (lo + rtOutBud rest + 3) ma c _ _ H1 H1B ltac:(nlia) ltac:(nlia)) as [H2 [lo' [Hg Hle]]].
        split; [exact H2 | exists lo'; split; [exact Hg | eapply N.le_trans; [exact Hle | nlia]]]. }
      unfold appA1414Tag. destruct tag; try apply Hwrap;
        (destruct (eq0 m); [|apply Hwrap];
         match goal with |- context [appR24 _ _ _ _ _ ?b] => edestruct (appR24_bud base fc0 (hi - 46) (lo + rtOutBud rest) ma 1 0 c _ _ b
                     (fun md Hmd => Hih md ltac:(nlia)) ltac:(nlia) ltac:(nlia)) as [H1 [lo' [Hg Hle]]] end;
         split; [exact H1 | exists lo'; split; [exact Hg | eapply N.le_trans; [exact Hle | nlia]]]).
    + (* MDA17 ma c *)
      assert (Hwrap : forall t,
        wrap17 ma c (appSkTag (fun md => applyRipRT (shiftRT base fc0 rest) md) t m ((1 + (ma + 1) + c) / 4) (shiftRT base fc0 rest)) =
          shiftRT base fc0 (wrap17 ma c (appSkTag (fun md => applyRipRT rest md) t m ((1 + (ma + 1) + c) / 4) rest)) /\
        exists lo', GoodRT lo' (hi - 46) (wrap17 ma c (appSkTag (fun md => applyRipRT rest md) t m ((1 + (ma + 1) + c) / 4) rest)) /\
          lo' + rtLen (wrap17 ma c (appSkTag (fun md => applyRipRT rest md) t m ((1 + (ma + 1) + c) / 4) rest)) <= lo + (rtOutBud rest + 7)).
      { intro t.
        edestruct (appSkTag_bud base fc0 lo hi (hi - 46) (lo + rtOutBud rest) _ _ t m ((1 + (ma + 1) + c) / 4) rest
                    (fun md Hmd => Hih md ltac:(nlia)) Hrt ltac:(nlia) ltac:(nlia) ltac:(nlia) ltac:(nlia) ltac:(nlia) ltac:(nlia)) as [H1 H1B].
        edestruct (wrap17_bud base fc0 (hi - 46) (lo + rtOutBud rest + 3) ma c _ _ H1 H1B) as [H2 [lo' [Hg Hle]]].
        split; [exact H2 | exists lo'; split; [exact Hg | eapply N.le_trans; [exact Hle | nlia]]]. }
      unfold appA17Tag. destruct tag; try apply Hwrap.
      * destruct (eq0 m); [|apply Hwrap]. destruct (2 <=? ma); [|exact Htriv]. cbv zeta.
        destruct (Hih (MDS0 ((ma - 2 + c) / 8)) ltac:(cbn [rtModeVal]; nlia)) as [H1 H1B].
        edestruct (mkD8_bud base fc0 (hi - 46) (lo + rtOutBud rest)) as [H2 [lo' [Hg Hle]]]; [exact H1 | exact H1B | nlia | nlia |].
        split; [exact H2 | exists lo'; split; [exact Hg | eapply N.le_trans; [exact Hle | nlia]]].
      * destruct (eq0 m); [|apply Hwrap]. destruct (2 <=? ma); [|exact Htriv]. cbv zeta.
        destruct (Hih (MDS1 ((1 + (ma - 2 + c) / 8) / 2)) ltac:(cbn [rtModeVal]; nlia)) as [H1 H1B].
        edestruct (mkD2_bud base fc0 (hi - 46) (lo + rtOutBud rest)) as [H2 H2B]; [exact H1 | exact H1B | nlia | nlia |].
        edestruct (mkD8_bud base fc0 (hi - 46) (lo + rtOutBud rest + 2)) as [H3 [lo' [Hg Hle]]]; [exact H2 | exact H2B | nlia | nlia |].
        split; [exact H3 | exists lo'; split; [exact Hg | eapply N.le_trans; [exact Hle | nlia]]].
  - (* RRaw m s *)
    assert (HdoRip : forall rmd, ripModeVal rmd + sum11 s + 4 * stackLen s < 960 ->
      stackToRTape 0 (stepRip (shiftStack base fc0 s) rmd).(ro_tl) =
        shiftRT base fc0 (stackToRTape 0 (stepRip s rmd).(ro_tl)) /\
      exists lo', GoodRT lo' (hi - 46) (stackToRTape 0 (stepRip s rmd).(ro_tl)) /\
        lo' + rtLen (stackToRTape 0 (stepRip s rmd).(ro_tl)) <= lo + ripCap s + brWeight s + 3 * stackLen s + 82).
    { intros rmd Hrmd.
      destruct (stepRip_shift base fc0 s rmd lo hi Hrt ltac:(nlia) Hhi ltac:(nlia)) as [_ [Hsr2 HsrG]].
      pose proof (brWeight_stepRip s rmd ltac:(nlia)) as Hbw.
      rewrite Hsr2.
      split.
      - apply (stackToRTape_shift base fc0 _ 0 (lo + ripCap s) (hi - 45) HsrG ltac:(nlia) ltac:(nlia)).
      - exists (lo + ripCap s).
        pose proof (GoodRT_stackToRTape _ _ (stepRip s rmd).(ro_tl) 0 HsrG ltac:(nlia)) as Hgt.
        pose proof (rtLen_stackToRTape_le_brWeight (stepRip s rmd).(ro_tl) 0) as Hrl.
        split; [eapply GoodRT_mono; [| |exact Hgt]; nlia | nlia]. }
    assert (Htriv : RWall 0 = shiftRT base fc0 (RWall 0) /\
      exists lo', GoodRT lo' (hi - 46) (RWall 0) /\ lo' + rtLen (RWall 0) <= lo + (ripCap s + brWeight s + 3 * stackLen s + 90)).
    { cbn [shiftRT GoodRT rtLen]. rewrite shiftK_of_lt by nlia.
      split; [reflexivity | exists 0; split; [left; nlia | nlia]]. }
    cbv zeta. destruct mode as [c|c|c|c|ma c|ma c|ma c|ma c|ma c]; cbn [rtModeVal] in Hc.
    + destruct (HdoRip (RMS0 m c) ltac:(cbn [ripModeVal]; nlia)) as [H1 [lo' [Hg Hle]]].
      split; [exact H1 | exists lo'; split; [exact Hg | eapply N.le_trans; [exact Hle | nlia]]].
    + destruct (eq0 m);
        [destruct (HdoRip (RMS1 c) ltac:(cbn [ripModeVal]; nlia)) as [H1 [lo' [Hg Hle]]]
        |destruct (HdoRip (RMS0 (m - 1) c) ltac:(cbn [ripModeVal]; nlia)) as [H1 [lo' [Hg Hle]]]];
        (split; [exact H1 | exists lo'; split; [exact Hg | eapply N.le_trans; [exact Hle | nlia]]]).
    + destruct (eq0 m); [exact Htriv|].
      destruct (HdoRip (RMS0 (m - 1) c) ltac:(cbn [ripModeVal]; nlia)) as [H1 [lo' [Hg Hle]]].
      split; [exact H1 | exists lo'; split; [exact Hg | eapply N.le_trans; [exact Hle | nlia]]].
    + destruct (eq0 m); [exact Htriv|].
      destruct (HdoRip (RMS0 (m - 1) c) ltac:(cbn [ripModeVal]; nlia)) as [H1 [lo' [Hg Hle]]].
      split; [exact H1 | exists lo'; split; [exact Hg | eapply N.le_trans; [exact Hle | nlia]]].
    + destruct (HdoRip (RMS0 m ((ma + c) / 2)) ltac:(cbn [ripModeVal]; nlia)) as [H1 H1B].
      edestruct (wrap41_bud base fc0 (hi - 46) (lo + ripCap s + brWeight s + 3 * stackLen s + 82) ma c _ _ H1 H1B ltac:(nlia) ltac:(nlia)) as [H2 [lo' [Hg Hle]]].
      split; [exact H2 | exists lo'; split; [exact Hg | eapply N.le_trans; [exact Hle | nlia]]].
    + destruct (eq0 m);
        [destruct (HdoRip (RMS1 ((1 + (ma + c) / 2) / 2)) ltac:(cbn [ripModeVal]; nlia)) as [H1 H1B]
        |destruct (HdoRip (RMS0 (m - 1) ((1 + (ma + c) / 2) / 2)) ltac:(cbn [ripModeVal]; nlia)) as [H1 H1B]];
        (edestruct (wrap44_bud base fc0 (hi - 46) (lo + ripCap s + brWeight s + 3 * stackLen s + 82) ma c _ _ H1 H1B ltac:(nlia) ltac:(nlia)) as [H2 [lo' [Hg Hle]]];
         split; [exact H2 | exists lo'; split; [exact Hg | eapply N.le_trans; [exact Hle | nlia]]]).
    + destruct (eq0 m);
        [destruct (HdoRip (RMS1 ((1 + (ma + 1) + c) / 2)) ltac:(cbn [ripModeVal]; nlia)) as [H1 H1B]
        |destruct (HdoRip (RMS0 (m - 1) ((1 + (ma + 1) + c) / 2)) ltac:(cbn [ripModeVal]; nlia)) as [H1 H1B]];
        (edestruct (wrap14_bud base fc0 (hi - 46) (lo + ripCap s + brWeight s + 3 * stackLen s + 82) ma c _ _ H1 H1B ltac:(nlia) ltac:(nlia)) as [H2 [lo' [Hg Hle]]];
         split; [exact H2 | exists lo'; split; [exact Hg | eapply N.le_trans; [exact Hle | nlia]]]).
    + destruct (eq0 m);
        [destruct (HdoRip (RMS1 ((1 + (1 + (ma + 1) + c) / 2) / 2)) ltac:(cbn [ripModeVal]; nlia)) as [H1 H1B]
        |destruct (HdoRip (RMS0 (m - 1) ((1 + (1 + (ma + 1) + c) / 2) / 2)) ltac:(cbn [ripModeVal]; nlia)) as [H1 H1B]];
        (edestruct (wrap1414_bud base fc0 (hi - 46) (lo + ripCap s + brWeight s + 3 * stackLen s + 82) ma c _ _ H1 H1B ltac:(nlia) ltac:(nlia)) as [H2 [lo' [Hg Hle]]];
         split; [exact H2 | exists lo'; split; [exact Hg | eapply N.le_trans; [exact Hle | nlia]]]).
    + destruct (eq0 m); [exact Htriv|].
      destruct (HdoRip (RMS0 (m - 1) ((1 + (ma + 1) + c) / 4)) ltac:(cbn [ripModeVal]; nlia)) as [H1 H1B].
      edestruct (wrap17_bud base fc0 (hi - 46) (lo + ripCap s + brWeight s + 3 * stackLen s + 82) ma c _ _ H1 H1B) as [H2 [lo' [Hg Hle]]].
      split; [exact H2 | exists lo'; split; [exact Hg | eapply N.le_trans; [exact Hle | nlia]]].
Qed.


(* ========================================================================== *)
(* Section 1: Non-RT Sweeps (Micro, sweepE, ELCore, AL4)                      *)
(* ========================================================================== *)

Definition sameOutShape (base : N) (fc0 : FChain) (o o' : StepOut) : Prop :=
  outToBS o' = shiftBS base fc0 (outToBS o).

Definition HasRefEndOut (o : StepOut) : Prop :=
  match o with
  | SOEL _ _ _ Rs => HasRefEnd Rs
  | SOAL _ _ Rs => HasRefEnd Rs
  | SOHalt _ _ _ Rs => HasRefEnd Rs
  end.

Lemma StackOK_of_NoFCR : forall s, NoFCR s -> StackOK s.
Proof.
  induction s; cbn [NoFCR StackOK]; intro H; try exact I; try exact (IHs H); contradiction.
Qed.

Lemma popBr1_ok_eq s z a t : StackOK s -> popBr1 s = PopOk z a t -> StackOK t.
Proof.
  intros Hok Hp. pose proof (popBr1_ok s Hok) as H. rewrite Hp in H. exact H.
Qed.

Lemma popBr1_fcR_ne_empty fc : popBr1 (SFCR fc) <> PopEmpty.
Proof.
  destruct fc as [|m c p|m c p]; cbn [popBr1]; try discriminate.
  destruct (eq0 m); [discriminate | destruct (eq1 m); discriminate].
Qed.

Lemma hnot2_popBr1_fcR fc z a t : popBr1 (SFCR fc) = PopOk z a t -> eq2 z = false.
Proof.
  destruct fc as [|m c p|m c p]; cbn [popBr1]; intro H.
  - inversion H; reflexivity.
  - destruct (eq0 m); [|destruct (eq1 m)]; inversion H; reflexivity.
  - inversion H; reflexivity.
Qed.

Lemma hnot0_popBr1_fcR_false fc z a t : popBr1 (SFCR fc) = PopOk z a t -> eq0 z = true.
Proof.
  destruct fc as [|m c p|m c p]; cbn [popBr1]; intro H.
  - inversion H; reflexivity.
  - destruct (eq0 m); [|destruct (eq1 m)]; inversion H; reflexivity.
  - inversion H; reflexivity.
Qed.

Lemma pushRAfterEL1_shift base fc0
    (Hfc0 : FChainOK fc0) (Hc0 : fcCOut fc0 = 141)
    (Ha0 : fcTopAr fc0 = 5) (Hr0 : fcTopRm1 fc0 = 7)
    lo hi R (HRok : StackOK R) (Hb : GoodS lo hi R)
    (Hlo : lo + 2 < 500) (Hhi : 501 <= hi)
    (HrefOut : HasRefEnd (pushRAfterEL1 R)) :
  pushRAfterEL1 (shiftStack base fc0 R) = shiftStack base fc0 (pushRAfterEL1 R).
Proof.
  unfold pushRAfterEL1 in *.
  destruct (popBr1 R) as [|zr ar Rt] eqn:Hp.
  - exfalso. apply HasRefEnd_pushBrR in HrefOut. exact HrefOut.
  - assert (HrtRef : HasRefEnd Rt).
    { destruct (eq0 zr).
      - apply HasRefEnd_pushBrR in HrefOut. exact HrefOut.
      - apply HasRefEnd_pushBrR, HasRefEnd_pushBrR in HrefOut. exact HrefOut. }
    destruct (HasRefEnd_popBr1 R zr ar Rt Hp HrtRef) as [_ Hdeep].
    destruct (popBr1_shift base fc0 Hfc0 Hc0 Ha0 Hr0 lo hi R HRok Hb ltac:(nlia) Hhi Hdeep) as [Hps1 Hps2].
    rewrite Hps1, Hp. cbn [shiftPop].
    pose proof (Hps2 zr ar Rt Hp) as Hgt.
    destruct (eq0 zr).
    + exact (proj1 (pushBrR_shift base fc0 lo (hi - 1) 0 (ar + 3) 0 Rt Hgt ltac:(nlia) ltac:(nlia))).
    + destruct (pushBrR_shift base fc0 lo (hi - 1) (zr - 1) ar 0 Rt Hgt ltac:(nlia) ltac:(nlia)) as [H1 H1G].
      rewrite H1.
      exact (proj1 (pushBrR_shift base fc0 (lo + 1) (hi - 1) 0 2 0 _ H1G ltac:(nlia) ltac:(nlia))).
Qed.

Lemma stepMicroEL_shift base fc0
    (Hfc0 : FChainOK fc0) (Hc0 : fcCOut fc0 = 141)
    (Ha0 : fcTopAr fc0 = 5) (Hr0 : fcTopRm1 fc0 = 7)
    lo hi l1 rm1 L R
    (HRok : StackOK R) (HL : GoodS lo hi L) (HR : GoodS lo hi R)
    (Hlo : lo + 3 < 500) (Hhi : 501 <= hi)
    (HLnf : NoFCR L) (HrefOut : HasRefEndOut (stepMicroEL l1 rm1 L R)) :
  sameOutShape base fc0 (stepMicroEL l1 rm1 L R)
    (stepMicroEL l1 rm1 (shiftStack base fc0 L) (shiftStack base fc0 R)).
Proof.
  assert (HLok : StackOK L) by (apply StackOK_of_NoFCR, HLnf).
  destruct (popBr1_shift base fc0 Hfc0 Hc0 Ha0 Hr0 lo hi L HLok HL ltac:(nlia) Hhi
              (fun fc Hfc => match eq_sym Hfc in _ = s return NoFCR s -> _ with eq_refl => fun H => False_rect _ H end HLnf))
    as [HpL1 HpL2].
  unfold stepMicroEL in HrefOut |- *.
  destruct (eq0 l1).
  - cbv zeta in *. rewrite HpL1.
    destruct (popBr1 L) as [|zl al Lt] eqn:H1.
    + unfold sameOutShape; cbn [shiftPop outToBS shiftBS shiftStack].
      rewrite (proj1 (pushBrR_shift base fc0 lo hi 0 (rm1 + 1 + 2) 0 R HR ltac:(nlia) ltac:(nlia))).
      reflexivity.
    + cbn [shiftPop]. pose proof (HpL2 zl al Lt eq_refl) as HgtL.
      destruct (eq0 zl); [reflexivity|].
      destruct (eq1 zl); [reflexivity|].
      destruct (eq2 zl); [reflexivity|].
      destruct (eq3 zl).
      * unfold sameOutShape; cbn [outToBS shiftBS].
        rewrite (proj1 (pushBrR_shift base fc0 lo hi 0 (rm1 + 1 + 2) 0 R HR ltac:(nlia) ltac:(nlia))).
        reflexivity.
      * unfold sameOutShape; cbn [outToBS shiftBS].
        rewrite (proj1 (pushBrL_shift base fc0 lo (hi - 1) (zl - 4) al 0 Lt HgtL ltac:(nlia) ltac:(nlia))),
                (proj1 (pushBrR_shift base fc0 lo hi 0 (rm1 + 1 + 2) 0 R HR ltac:(nlia) ltac:(nlia))).
        reflexivity.
  - destruct (eq1 l1).
    + cbv zeta in *.
      assert (HRref : HasRefEnd (pushRAfterEL1 R)).
      { destruct (eq0 rm1);
          [destruct (popBr1 L) as [|zl al Lt]; [exact HrefOut | destruct (eq0 zl); exact HrefOut]
          |destruct (eq1 rm1); [exact HrefOut | destruct (popBr1 L); exact HrefOut]]. }
      rewrite (pushRAfterEL1_shift base fc0 Hfc0 Hc0 Ha0 Hr0 lo hi R HRok HR ltac:(nlia) Hhi HRref).
      destruct (eq0 rm1).
      * rewrite HpL1. destruct (popBr1 L) as [|zl al Lt] eqn:H1; [reflexivity|].
        cbn [shiftPop]. pose proof (HpL2 zl al Lt eq_refl) as HgtL.
        destruct (eq0 zl); [reflexivity|].
        unfold sameOutShape; cbn [outToBS shiftBS].
        rewrite (proj1 (pushBrL_shift base fc0 lo (hi - 1) (zl - 1) al 0 Lt HgtL ltac:(nlia) ltac:(nlia))).
        reflexivity.
      * destruct (eq1 rm1); [reflexivity|].
        cbv zeta. rewrite HpL1. destruct (popBr1 L) as [|zl al Lt] eqn:H1; [reflexivity|].
        cbn [shiftPop]. pose proof (HpL2 zl al Lt eq_refl) as HgtL.
        unfold sameOutShape; cbn [outToBS shiftBS].
        rewrite (proj1 (pushBrL_shift base fc0 lo (hi - 1) (zl + (rm1 - 2) + 1) al 0 Lt HgtL ltac:(nlia) ltac:(nlia))).
        reflexivity.
    + cbv zeta in *. destruct (eq0 rm1).
      * destruct (popBr1 R) as [|zr ar Rt] eqn:H1; [exfalso; exact HrefOut|].
        assert (HrtRef : HasRefEnd Rt)
          by (destruct (eq0 zr); [exact HrefOut | apply HasRefEnd_pushBrR in HrefOut; exact HrefOut]).
        destruct (HasRefEnd_popBr1 R zr ar Rt H1 HrtRef) as [_ Hdeep].
        destruct (popBr1_shift base fc0 Hfc0 Hc0 Ha0 Hr0 lo hi R HRok HR ltac:(nlia) Hhi Hdeep) as [HpR1 HpR2].
        rewrite HpR1, H1. cbn [shiftPop]. pose proof (HpR2 zr ar Rt H1) as HgtR.
        destruct (eq0 zr); [reflexivity|].
        unfold sameOutShape; cbn [outToBS shiftBS].
        rewrite (proj1 (pushBrR_shift base fc0 lo (hi - 1) (zr - 1) ar 0 Rt HgtR ltac:(nlia) ltac:(nlia))).
        reflexivity.
      * destruct (eq1 rm1).
        -- unfold sameOutShape; cbn [outToBS shiftBS].
           rewrite (pushRAfterEL1_shift base fc0 Hfc0 Hc0 Ha0 Hr0 lo hi R HRok HR ltac:(nlia) Hhi HrefOut).
           reflexivity.
        -- cbv zeta in *. unfold sameOutShape; cbn [outToBS shiftBS].
           rewrite (proj1 (pushBrL_shift base fc0 lo hi (rm1 - 2) (l1 - 2) 0 L HL ltac:(nlia) ltac:(nlia))),
                   (pushRAfterEL1_shift base fc0 Hfc0 Hc0 Ha0 Hr0 lo hi R HRok HR ltac:(nlia) Hhi HrefOut).
           reflexivity.
Qed.

Lemma stepMicroAL_shift base fc0
    (Hfc0 : FChainOK fc0) (Hc0 : fcCOut fc0 = 141)
    (Ha0 : fcTopAr fc0 = 5) (Hr0 : fcTopRm1 fc0 = 7)
    lo hi l1 L R
    (HRok : StackOK R) (HL : GoodS lo hi L) (HR : GoodS lo hi R)
    (Hlo : lo + 3 < 500) (Hhi : 502 <= hi)
    (HLnf : NoFCR L) (HrefOut : HasRefEndOut (stepMicroAL l1 L R)) :
  sameOutShape base fc0 (stepMicroAL l1 L R)
    (stepMicroAL l1 (shiftStack base fc0 L) (shiftStack base fc0 R)).
Proof.
  assert (HLok : StackOK L) by (apply StackOK_of_NoFCR, HLnf).
  destruct (popBr1_shift base fc0 Hfc0 Hc0 Ha0 Hr0 lo hi L HLok HL ltac:(nlia) ltac:(nlia)
              (fun fc Hfc => match eq_sym Hfc in _ = s return NoFCR s -> _ with eq_refl => fun H => False_rect _ H end HLnf))
    as [HpL1 HpL2].
  unfold stepMicroAL in HrefOut |- *.
  destruct (eq0 l1).
  - rewrite HpL1.
    assert (HLpair :
      let '(p1, L') := match popBr1 L with PopEmpty => (0, SNil) | PopOk zl al Ltl => if eq0 zl then (al + 1, Ltl) else (0, pushBrL (zl - 1) al 0 Ltl) end in
      match shiftPop base fc0 (popBr1 L) with PopEmpty => (0, SNil) | PopOk zl al Ltl => if eq0 zl then (al + 1, Ltl) else (0, pushBrL (zl - 1) al 0 Ltl) end =
      (p1, shiftStack base fc0 L')).
    { destruct (popBr1 L) as [|zl al Lt] eqn:H1; [reflexivity|].
      cbn [shiftPop]. pose proof (HpL2 zl al Lt eq_refl) as HgtL.
      destruct (eq0 zl); [reflexivity|].
      f_equal. exact (proj1 (pushBrL_shift base fc0 lo (hi - 1) (zl - 1) al 0 Lt HgtL ltac:(nlia) ltac:(nlia))). }
    destruct (match popBr1 L with PopEmpty => (0, SNil) | PopOk zl al Ltl => if eq0 zl then (al + 1, Ltl) else (0, pushBrL (zl - 1) al 0 Ltl) end) as [p1 L'] eqn:HLp.
    rewrite HLpair.
    destruct (popBr1 R) as [|zr ar Rt] eqn:H1; [exfalso; exact HrefOut|].
    assert (HRtok : StackOK Rt) by (eapply popBr1_ok_eq; [exact HRok | exact H1]).
    assert (HrtRef : HasRefEnd Rt).
    { destruct (eq0 zr); cbn [negb] in HrefOut.
      - destruct (eq0 ar); cbn [negb] in HrefOut; [|exact HrefOut].
        destruct (popBr1 Rt) as [|zr2 ar2 Rt2] eqn:H2; [exfalso; exact HrefOut|].
        assert (Hrt2Ref : HasRefEnd Rt2)
          by (destruct (eq0 zr2); [exact HrefOut | apply HasRefEnd_pushBrR in HrefOut; exact HrefOut]).
        exact (proj1 (HasRefEnd_popBr1 Rt zr2 ar2 Rt2 H2 Hrt2Ref)).
      - apply HasRefEnd_pushBrR in HrefOut; exact HrefOut. }
    destruct (HasRefEnd_popBr1 R zr ar Rt H1 HrtRef) as [_ Hdeep].
    destruct (popBr1_shift base fc0 Hfc0 Hc0 Ha0 Hr0 lo hi R HRok HR ltac:(nlia) ltac:(nlia) Hdeep) as [HpR1 HpR2].
    rewrite HpR1, H1. cbn [shiftPop]. pose proof (HpR2 zr ar Rt H1) as HgtR.
    destruct (eq0 zr); cbn [negb] in HrefOut |- *.
    + destruct (eq0 ar); cbn [negb] in HrefOut |- *; [|reflexivity].
      destruct (popBr1 Rt) as [|zr2 ar2 Rt2] eqn:H2; [exfalso; exact HrefOut|].
      assert (Hrt2Ref : HasRefEnd Rt2)
        by (destruct (eq0 zr2); [exact HrefOut | apply HasRefEnd_pushBrR in HrefOut; exact HrefOut]).
      destruct (HasRefEnd_popBr1 Rt zr2 ar2 Rt2 H2 Hrt2Ref) as [_ Hdeep2].
      destruct (popBr1_shift base fc0 Hfc0 Hc0 Ha0 Hr0 lo (hi - 1) Rt HRtok HgtR ltac:(nlia) ltac:(nlia) Hdeep2) as [HpR21 HpR22].
      rewrite HpR21, H2. cbn [shiftPop]. pose proof (HpR22 zr2 ar2 Rt2 H2) as HgtR2.
      destruct (eq0 zr2); [reflexivity|].
      unfold sameOutShape; cbn [outToBS shiftBS].
      rewrite (proj1 (pushBrR_shift base fc0 lo (hi - 1 - 1) (zr2 - 1) ar2 0 Rt2 HgtR2 ltac:(nlia) ltac:(nlia))).
      reflexivity.
    + unfold sameOutShape; cbn [outToBS shiftBS].
      rewrite (proj1 (pushBrR_shift base fc0 lo (hi - 1) (zr - 1) ar 0 Rt HgtR ltac:(nlia) ltac:(nlia))).
      reflexivity.
  - destruct (eq1 l1).
    + rewrite HpL1.
      destruct (popBr1 L) as [|zl al Lt] eqn:H1; cbn [shiftPop];
        destruct (popBr1 R) as [|zr ar Rt] eqn:H2; try (exfalso; exact HrefOut).
      * apply HasRefEnd_pushBrR in HrefOut.
        destruct (HasRefEnd_popBr1 R zr ar Rt H2 HrefOut) as [_ Hdeep].
        destruct (popBr1_shift base fc0 Hfc0 Hc0 Ha0 Hr0 lo hi R HRok HR ltac:(nlia) ltac:(nlia) Hdeep) as [HpR1 HpR2].
        rewrite HpR1, H2. cbn [shiftPop]. unfold sameOutShape; cbn [outToBS shiftBS shiftStack].
        rewrite (proj1 (pushBrR_shift base fc0 lo (hi - 1) (zr + 1) ar 0 Rt (HpR2 zr ar Rt H2) ltac:(nlia) ltac:(nlia))).
        reflexivity.
      * apply HasRefEnd_pushBrR in HrefOut.
        destruct (HasRefEnd_popBr1 R zr ar Rt H2 HrefOut) as [_ Hdeep].
        destruct (popBr1_shift base fc0 Hfc0 Hc0 Ha0 Hr0 lo hi R HRok HR ltac:(nlia) ltac:(nlia) Hdeep) as [HpR1 HpR2].
        rewrite HpR1, H2. cbn [shiftPop]. unfold sameOutShape; cbn [outToBS shiftBS].
        rewrite (proj1 (pushBrR_shift base fc0 lo (hi - 1) (zr + zl + 1) ar 0 Rt (HpR2 zr ar Rt H2) ltac:(nlia) ltac:(nlia))).
        reflexivity.
    + destruct (eq2 l1).
      * cbv zeta in *.
        destruct (popBr1 R) as [|zr ar Rt] eqn:H2.
        -- exfalso. destruct (popBr1 L) as [|zl al Lt] eqn:H1.
           ++ apply HasRefEnd_pushBrR in HrefOut. exact HrefOut.
           ++ destruct (eq0 zl); [exact HrefOut | destruct (eq1 zl); apply HasRefEnd_pushBrR in HrefOut; exact HrefOut].
        -- assert (HrtRef : HasRefEnd Rt).
           { destruct (popBr1 L) as [|zl al Lt] eqn:H1.
             - apply HasRefEnd_pushBrR, HasRefEnd_pushBrR in HrefOut. exact HrefOut.
             - destruct (eq0 zl);
                 [apply HasRefEnd_pushBrR in HrefOut; exact HrefOut
                 |destruct (eq1 zl); apply HasRefEnd_pushBrR, HasRefEnd_pushBrR in HrefOut; exact HrefOut]. }
           destruct (HasRefEnd_popBr1 R zr ar Rt H2 HrtRef) as [_ Hdeep].
           destruct (popBr1_shift base fc0 Hfc0 Hc0 Ha0 Hr0 lo hi R HRok HR ltac:(nlia) ltac:(nlia) Hdeep) as [HpR1 HpR2].
           pose proof (HpR2 zr ar Rt H2) as HgtR.
           destruct (pushBrR_shift base fc0 lo (hi - 1) (zr + 2) ar 0 Rt HgtR ltac:(nlia) ltac:(nlia)) as [HR1 HR1G].
           destruct (pushBrR_shift base fc0 (lo + 1) (hi - 1) 0 0 0 _ HR1G ltac:(nlia) ltac:(nlia)) as [HR2 _].
           rewrite HpR1, H2, HpL1. cbn [shiftPop].
           destruct (popBr1 L) as [|zl al Lt] eqn:H1.
           ++ unfold sameOutShape; cbn [shiftPop outToBS shiftBS shiftStack]. rewrite HR1, HR2. reflexivity.
           ++ cbn [shiftPop]. pose proof (HpL2 zl al Lt eq_refl) as HgtL.
              destruct (eq0 zl).
              ** unfold sameOutShape; cbn [outToBS shiftBS]. rewrite HR1. reflexivity.
              ** destruct (eq1 zl).
                 --- unfold sameOutShape; cbn [outToBS shiftBS]. rewrite HR1, HR2. reflexivity.
                 --- unfold sameOutShape; cbn [outToBS shiftBS].
                     rewrite (proj1 (pushBrL_shift base fc0 lo (hi - 1) (zl - 2) al 0 Lt HgtL ltac:(nlia) ltac:(nlia))), HR1, HR2.
                     reflexivity.
      * cbv zeta in *.
        destruct (popBr1 R) as [|zr ar Rt] eqn:H2; [exfalso; exact HrefOut|].
        apply HasRefEnd_pushBrR in HrefOut.
        destruct (HasRefEnd_popBr1 R zr ar Rt H2 HrefOut) as [_ Hdeep].
        destruct (popBr1_shift base fc0 Hfc0 Hc0 Ha0 Hr0 lo hi R HRok HR ltac:(nlia) ltac:(nlia) Hdeep) as [HpR1 HpR2].
        rewrite HpR1, H2. cbn [shiftPop]. unfold sameOutShape; cbn [outToBS shiftBS].
        rewrite (proj1 (pushBrR_shift base fc0 lo (hi - 1) (zr + 2) ar 0 Rt (HpR2 zr ar Rt H2) ltac:(nlia) ltac:(nlia))).
        reflexivity.
Qed.

Local Ltac swe_stay :=
  cbn [swe_st swe_L swe_R swe_moved GoodS];
  split; [reflexivity | split; [reflexivity | split; [reflexivity | split; [reflexivity |
  split; [eapply GoodS_mono; [| |eassumption]; nlia |
  split; [eapply GoodS_mono; [| |eassumption]; nlia | exact id]]]]]].

Local Ltac swe_step1 z1 a1 k1 st' :=
  lazymatch goal with
  | |- context [NoFCR ?L -> _] =>
    lazymatch goal with
    | HL : GoodS ?lo ?hi L, HR : GoodS ?lo ?hi ?Rt,
      IH : forall (_ : N) (_ : Stack) (_ : bool) (_ _ : N), GoodS _ _ _ -> GoodS _ _ ?Rt -> _ |- context [shiftStack ?base ?fc0 _] =>
        let Hp1 := fresh "Hp1" in let Hp2 := fresh "Hp2" in
        let I1 := fresh "I1" in let I2 := fresh "I2" in let I3 := fresh "I3" in
        let I4 := fresh "I4" in let I5 := fresh "I5" in let I6 := fresh "I6" in let I7 := fresh "I7" in
        destruct (pushBrL_shift base fc0 lo hi z1 a1 k1 L HL ltac:(nlia) ltac:(nlia)) as [Hp1 Hp2];
        rewrite Hp1;
        destruct (IH st' (pushBrL z1 a1 k1 L) true (lo + 1) hi Hp2
                    (GoodS_mono lo (lo + 1) hi hi Rt ltac:(nlia) ltac:(nlia) HR) ltac:(nlia) ltac:(nlia))
          as [I1 [I2 [I3 [I4 [I5 [I6 I7]]]]]];
        split; [exact I1 | split; [exact I2 | split; [exact I3 | split; [exact I4 |
        split; [eapply GoodS_mono; [| |exact I5]; nlia |
        split; [eapply GoodS_mono; [| |exact I6]; nlia |
        intro; apply I7, NoFCR_pushBrL; assumption]]]]]]
    end
  end.

Local Ltac swe_step2 z1 a1 z2 a2 k2 st' :=
  lazymatch goal with
  | |- context [NoFCR ?L -> _] =>
    lazymatch goal with
    | HL : GoodS ?lo ?hi L, HR : GoodS ?lo ?hi ?Rt,
      IH : forall (_ : N) (_ : Stack) (_ : bool) (_ _ : N), GoodS _ _ _ -> GoodS _ _ ?Rt -> _ |- context [shiftStack ?base ?fc0 _] =>
        let Hp1 := fresh "Hp1" in let Hp1G := fresh "Hp1G" in
        let Hp2 := fresh "Hp2" in let Hp2G := fresh "Hp2G" in
        let I1 := fresh "I1" in let I2 := fresh "I2" in let I3 := fresh "I3" in
        let I4 := fresh "I4" in let I5 := fresh "I5" in let I6 := fresh "I6" in let I7 := fresh "I7" in
        destruct (pushBrL_shift base fc0 lo hi z1 a1 0 L HL ltac:(nlia) ltac:(nlia)) as [Hp1 Hp1G];
        destruct (pushBrLOpt_shift base fc0 (lo + 1) hi z2 a2 k2 (pushBrL z1 a1 0 L) Hp1G ltac:(nlia) ltac:(nlia)) as [Hp2 Hp2G];
        rewrite Hp1, Hp2;
        destruct (IH st' (pushBrLOpt z2 a2 k2 (pushBrL z1 a1 0 L)) true (lo + 1 + 1) hi Hp2G
                    (GoodS_mono lo (lo + 1 + 1) hi hi Rt ltac:(nlia) ltac:(nlia) HR) ltac:(nlia) ltac:(nlia))
          as [I1 [I2 [I3 [I4 [I5 [I6 I7]]]]]];
        split; [exact I1 | split; [exact I2 | split; [exact I3 | split; [exact I4 |
        split; [eapply GoodS_mono; [| |exact I5]; nlia |
        split; [eapply GoodS_mono; [| |exact I6]; nlia |
        intro; apply I7, NoFCR_pushBrLOpt, NoFCR_pushBrL; assumption]]]]]]
    end
  end.

Local Ltac swe_step0orStop z1 a1 k st' :=
  lazymatch goal with
  | |- context [NoFCR ?L -> _] =>
    lazymatch goal with
    | HL : GoodS ?lo ?hi L, HR : GoodS ?lo ?hi ?Rt,
      IH : forall (_ : N) (_ : Stack) (_ : bool) (_ _ : N), GoodS _ _ _ -> GoodS _ _ ?Rt -> _ |- context [shiftStack ?base ?fc0 _] =>
        let Hp1 := fresh "Hp1" in let Hp2 := fresh "Hp2" in
        let I1 := fresh "I1" in let I2 := fresh "I2" in let I3 := fresh "I3" in
        let I4 := fresh "I4" in let I5 := fresh "I5" in let I6 := fresh "I6" in let I7 := fresh "I7" in
        destruct (pushBrL_shift base fc0 lo hi z1 a1 0 L HL ltac:(nlia) ltac:(nlia)) as [Hp1 Hp2];
        destruct (eq0 k);
        [rewrite Hp1;
         destruct (IH st' (pushBrL z1 a1 0 L) true (lo + 1) hi Hp2
                     (GoodS_mono lo (lo + 1) hi hi Rt ltac:(nlia) ltac:(nlia) HR) ltac:(nlia) ltac:(nlia))
           as [I1 [I2 [I3 [I4 [I5 [I6 I7]]]]]];
         split; [exact I1 | split; [exact I2 | split; [exact I3 | split; [exact I4 |
         split; [eapply GoodS_mono; [| |exact I5]; nlia |
         split; [eapply GoodS_mono; [| |exact I6]; nlia |
         intro; apply I7, NoFCR_pushBrL; assumption]]]]]]
        |cbn [swe_st swe_L swe_R swe_moved shiftStack GoodS];
         split; [reflexivity | split; [exact Hp1 | split; [reflexivity | split; [reflexivity |
         split; [eapply GoodS_mono; [| |exact Hp2]; nlia |
         split; [eapply GoodS_mono; [| |exact HR]; nlia |
         intro; apply NoFCR_pushBrL; assumption]]]]]]]
    end
  end.

Lemma sweepE_shift base fc0 :
  forall R st L mv lo hi,
    GoodS lo hi L -> GoodS lo hi R -> lo + 2 * stackLen R < 500 -> 500 <= hi ->
    let sw := sweepE R st L mv in
    let sw' := sweepE (shiftStack base fc0 R) st (shiftStack base fc0 L) mv in
    sw'.(swe_st) = sw.(swe_st) /\
    sw'.(swe_L) = shiftStack base fc0 sw.(swe_L) /\
    sw'.(swe_R) = shiftStack base fc0 sw.(swe_R) /\
    sw'.(swe_moved) = sw.(swe_moved) /\
    GoodS (lo + 2 * stackLen R) hi sw.(swe_L) /\
    GoodS (lo + 2 * stackLen R) hi sw.(swe_R) /\
    (NoFCR L -> NoFCR sw.(swe_L)).
Proof.
  induction R as [|zr ar k Rt IH|km Rt _|km Rt _|fc]; intros st L mv lo hi HL HR Hlo Hhi;
    cbv zeta; cbn [shiftStack sweepE stackLen] in *;
    try now (cbn [swe_st swe_L swe_R swe_moved];
      split; [reflexivity | split; [reflexivity | split; [reflexivity | split; [reflexivity |
      split; [eapply GoodS_mono; [| |exact HL]; nlia |
      split; [eapply GoodS_mono; [| |exact HR]; nlia | exact id]]]]]]).
  cbn [GoodS] in HR.
  destruct (eq0 st).
  - destruct (eq0 zr && eq2 ar); [swe_step1 1 1 k 0|].
    destruct (eq0 zr && eq5 ar); [swe_step2 1 1 4 1 k 1|].
    destruct (eq0 zr && eq8 ar); [swe_step2 1 1 7 1 k 2|].
    destruct (eq0 zr && eq3 ar); [swe_step0orStop 1 1 k 3 | swe_stay].
  - destruct (eq1 st).
    + destruct (eq0 zr && eq5 ar); [swe_step1 4 1 k 1|].
      destruct (eq0 zr && eq2 ar); [swe_step2 4 1 1 1 k 0|].
      destruct (eq0 zr && eq8 ar); [swe_step2 4 1 7 1 k 2|].
      destruct (eq0 zr && eq3 ar); [swe_step0orStop 4 1 k 3 | swe_stay].
    + destruct (eq2 st).
      * destruct (eq0 zr && eq8 ar); [swe_step1 7 1 k 2|].
        destruct (eq0 zr && eq2 ar); [swe_step2 7 1 1 1 k 0|].
        destruct (eq0 zr && eq5 ar); [swe_step2 7 1 4 1 k 1|].
        destruct (eq0 zr && eq3 ar); [swe_step0orStop 7 1 k 3 | swe_stay].
      * destruct (eq3 st); [|swe_stay].
        destruct (eq2 zr && eq3 ar); [swe_step1 1 4 k 3|].
        destruct (eq2 zr && eq2 ar); [swe_step0orStop 1 4 k 0|].
        destruct (eq2 zr && eq5 ar); [swe_step0orStop 1 4 k 1|].
        destruct (eq2 zr && eq8 ar); [swe_step0orStop 1 4 k 2|].
        destruct (eq2 zr && eq0 ar); [|swe_stay].
        destruct (pushBrL_shift base fc0 lo hi 1 4 0 L HL ltac:(nlia) Hhi) as [Hp1 Hp2].
        cbn [swe_st swe_L swe_R swe_moved]. rewrite decTok_shift.
        split; [reflexivity | split; [exact Hp1 | split; [reflexivity | split; [reflexivity |
        split; [eapply GoodS_mono; [| |exact Hp2]; nlia |
        split; [eapply GoodS_mono; [| |apply GoodS_decTok, HR]; nlia |
        intro Hn; apply NoFCR_pushBrL, Hn]]]]]].
Qed.

Lemma tryExitSweepE_shift base fc0
    (Hfc0 : FChainOK fc0) (Hc0 : fcCOut fc0 = 141)
    (Ha0 : fcTopAr fc0 = 5) (Hr0 : fcTopRm1 fc0 = 7)
    lo hi st L R
    (HRok : StackOK R) (HL : GoodS lo hi L) (HR : GoodS lo hi R)
    (Hlo : lo + 3 < 500) (Hhi : 501 <= hi)
    (HrefOut : forall o, tryExitSweepE st L R = Some o -> HasRefEndOut o) :
  match tryExitSweepE st L R, tryExitSweepE st (shiftStack base fc0 L) (shiftStack base fc0 R) with
  | None, None => True
  | Some o, Some o' => sameOutShape base fc0 o o'
  | _, _ => False
  end.
Proof.
  unfold tryExitSweepE in HrefOut |- *.
  destruct (st <=? 2).
  - destruct R as [|z0 a0 k0 Rtl| | |]; try exact I.
    cbn [StackOK GoodS] in HRok, HR. cbn [shiftStack]. rewrite rHeadZGe1_shift.
    destruct (eq0 z0 && eq0 a0 && eq0 k0 && rHeadZGe1 Rtl) eqn:Hc; [|exact I].
    destruct (popBr1 Rtl) as [|zr1 ar1 Rr] eqn:Hp.
    + destruct (popBr1_shift base fc0 Hfc0 Hc0 Ha0 Hr0 lo hi Rtl HRok HR ltac:(nlia) Hhi
                  (fun fc Hfc => False_rect _ (popBr1_fcR_ne_empty fc (eq_trans (f_equal popBr1 (eq_sym Hfc)) Hp))))
        as [Hps1 _].
      rewrite Hps1, Hp. exact I.
    + destruct (eq0 zr1) eqn:Hz0; cbn [negb].
      * assert (Hrz : rHeadZGe1 Rtl = true)
          by (apply andb_true_iff in Hc as [_ H]; exact H).
        destruct Rtl as [|z a k t|k t|k t|fc]; try discriminate Hrz.
        -- cbn [rHeadZGe1] in Hrz. cbn [popBr1] in Hp.
           destruct (eq0 k); inversion Hp; subst; rewrite Hz0 in Hrz; discriminate.
        -- cbn [popBr1] in Hp. destruct (eq0 k); inversion Hp; subst; discriminate Hz0.
        -- cbn [popBr1] in Hp. destruct (eq0 k); inversion Hp; subst; discriminate Hz0.
        -- cbn [shiftStack].
           destruct (popBr1 (SFCR (shiftFC fc0 fc))) as [|z' a' t'] eqn:Hp'; [exact I|].
           rewrite (hnot0_popBr1_fcR_false _ _ _ _ Hp'). exact I.
      * specialize (HrefOut _ eq_refl). cbn [HasRefEndOut] in HrefOut.
        apply HasRefEnd_pushBrR, HasRefEnd_pushBrR in HrefOut.
        destruct (HasRefEnd_popBr1 Rtl zr1 ar1 Rr Hp HrefOut) as [_ Hdeep].
        destruct (popBr1_shift base fc0 Hfc0 Hc0 Ha0 Hr0 lo hi Rtl HRok HR ltac:(nlia) Hhi Hdeep) as [Hps1 Hps2].
        rewrite Hps1, Hp. cbn [shiftPop]. rewrite Hz0. cbn [negb].
        pose proof (Hps2 zr1 ar1 Rr Hp) as Hgt.
        unfold sameOutShape; cbn [outToBS shiftBS].
        destruct (pushBrL_shift base fc0 lo hi (if eq0 st then 1 else if eq1 st then 4 else 7) 1 0 L HL ltac:(nlia) ltac:(nlia)) as [HL1 HL1G].
        destruct (pushBrL_shift base fc0 (lo + 1) hi 0 1 0 _ HL1G ltac:(nlia) ltac:(nlia)) as [HL2 _].
        destruct (pushBrR_shift base fc0 lo (hi - 1) (zr1 - 1) ar1 0 Rr Hgt ltac:(nlia) ltac:(nlia)) as [HR1 HR1G].
        destruct (pushBrR_shift base fc0 (lo + 1) (hi - 1) 0 2 0 _ HR1G ltac:(nlia) ltac:(nlia)) as [HR2 _].
        rewrite HL1, HL2, HR1, HR2. reflexivity.
  - rewrite rHeadZGe1_shift.
    destruct (eq4 st && rHeadZGe1 R) eqn:Hc; [|exact I].
    destruct (popBr1 R) as [|zr1 ar1 Rr] eqn:Hp.
    + destruct (popBr1_shift base fc0 Hfc0 Hc0 Ha0 Hr0 lo hi R HRok HR ltac:(nlia) Hhi
                  (fun fc Hfc => False_rect _ (popBr1_fcR_ne_empty fc (eq_trans (f_equal popBr1 (eq_sym Hfc)) Hp))))
        as [Hps1 _].
      rewrite Hps1, Hp. exact I.
    + destruct (eq0 zr1) eqn:Hz0; cbn [negb].
      * assert (Hrz : rHeadZGe1 R = true)
          by (apply andb_true_iff in Hc as [_ H]; exact H).
        destruct R as [|z a k t|k t|k t|fc]; try discriminate Hrz.
        -- cbn [rHeadZGe1] in Hrz. cbn [popBr1] in Hp.
           destruct (eq0 k); inversion Hp; subst; rewrite Hz0 in Hrz; discriminate.
        -- cbn [popBr1] in Hp. destruct (eq0 k); inversion Hp; subst; discriminate Hz0.
        -- cbn [popBr1] in Hp. destruct (eq0 k); inversion Hp; subst; discriminate Hz0.
        -- cbn [shiftStack].
           destruct (popBr1 (SFCR (shiftFC fc0 fc))) as [|z' a' t'] eqn:Hp'; [exact I|].
           rewrite (hnot0_popBr1_fcR_false _ _ _ _ Hp'). exact I.
      * specialize (HrefOut _ eq_refl). cbn [HasRefEndOut] in HrefOut.
        apply HasRefEnd_pushBrR, HasRefEnd_pushBrR in HrefOut.
        destruct (HasRefEnd_popBr1 R zr1 ar1 Rr Hp HrefOut) as [_ Hdeep].
        destruct (popBr1_shift base fc0 Hfc0 Hc0 Ha0 Hr0 lo hi R HRok HR ltac:(nlia) Hhi Hdeep) as [Hps1 Hps2].
        rewrite Hps1, Hp. cbn [shiftPop]. rewrite Hz0. cbn [negb].
        pose proof (Hps2 zr1 ar1 Rr Hp) as Hgt.
        unfold sameOutShape; cbn [outToBS shiftBS].
        destruct (pushBrL_shift base fc0 lo hi 0 1 0 L HL ltac:(nlia) ltac:(nlia)) as [HL1 _].
        destruct (pushBrR_shift base fc0 lo (hi - 1) (zr1 - 1) ar1 0 Rr Hgt ltac:(nlia) ltac:(nlia)) as [HR1 HR1G].
        destruct (pushBrR_shift base fc0 (lo + 1) (hi - 1) 0 2 0 _ HR1G ltac:(nlia) ltac:(nlia)) as [HR2 _].
        rewrite HL1, HR1, HR2. reflexivity.
Qed.

Lemma stepELCore_shift base fc0
    (Hfc0 : FChainOK fc0) (Hc0 : fcCOut fc0 = 141)
    (Ha0 : fcTopAr fc0 = 5) (Hr0 : fcTopRm1 fc0 = 7)
    lo hi l1 rm1 L R
    (HRok : StackOK R) (HL : GoodS lo hi L) (HR : GoodS lo hi R)
    (Hlo : lo + 2 * stackLen R + 5 < 500) (Hhi : 501 <= hi)
    (HLnf : NoFCR L) (HrefOut : HasRefEndOut (stepELCore l1 rm1 L R)) :
  sameOutShape base fc0 (stepELCore l1 rm1 L R)
    (stepELCore l1 rm1 (shiftStack base fc0 L) (shiftStack base fc0 R)).
Proof.
  assert (HLok : StackOK L) by (apply StackOK_of_NoFCR, HLnf).
  unfold stepELCore in HrefOut |- *.
  destruct (eq3 l1 && (eq4 rm1 || eq7 rm1 || (rm1 =? 10) || eq5 rm1)).
  - cbv zeta in *.
    set (st0 := if eq4 rm1 then 0 else if eq7 rm1 then 1 else if (rm1 =? 10) then 2 else 3) in *.
    pose proof (sweepE_shift base fc0 R st0 L false lo hi HL HR ltac:(nlia) ltac:(nlia)) as Hsw.
    pose proof (sweepE_ok R st0 L false HLok HRok) as HswOk.
    destruct (sweepE R st0 L false) as [swSt swL swR swMv] eqn:Hs1.
    destruct (sweepE (shiftStack base fc0 R) st0 (shiftStack base fc0 L) false) as [swSt' swL' swR' swMv'] eqn:Hs2.
    cbn [swe_st swe_L swe_R swe_moved] in Hsw, HswOk, HrefOut |- *.
    destruct Hsw as [-> [-> [-> [-> [HswL [HswR HswNf]]]]]].
    destruct HswOk as [_ HswRok].
    pose proof (tryExitSweepE_shift base fc0 Hfc0 Hc0 Ha0 Hr0 (lo + 2 * stackLen R) hi swSt swL swR HswRok HswL HswR
                  ltac:(nlia) Hhi ltac:(intros o Ho; rewrite Ho in HrefOut; exact HrefOut)) as Hex.
    destruct (tryExitSweepE swSt swL swR) as [o1|] eqn:Hx1;
      destruct (tryExitSweepE swSt (shiftStack base fc0 swL) (shiftStack base fc0 swR)) as [o2|] eqn:Hx2;
      try contradiction; [exact Hex|].
    destruct swMv; [reflexivity|].
    exact (stepMicroEL_shift base fc0 Hfc0 Hc0 Ha0 Hr0 (lo + 2 * stackLen R) hi 3 (sweepRM1 swSt) swL swR
             HswRok HswL HswR ltac:(nlia) Hhi (HswNf HLnf) HrefOut).
  - rewrite rHeadZGe1_shift.
    destruct (eq3 l1 && eq2 rm1 && rHeadZGe1 R) eqn:H2.
    + destruct (popBr1 R) as [|zr1 ar1 Rr] eqn:Hp.
      * destruct (popBr1_shift base fc0 Hfc0 Hc0 Ha0 Hr0 lo hi R HRok HR ltac:(nlia) Hhi
                    (fun fc Hfc => False_rect _ (popBr1_fcR_ne_empty fc (eq_trans (f_equal popBr1 (eq_sym Hfc)) Hp))))
          as [Hps1 _].
        rewrite Hps1, Hp.
        exact (stepMicroEL_shift base fc0 Hfc0 Hc0 Ha0 Hr0 lo hi l1 rm1 L R HRok HL HR ltac:(nlia) Hhi HLnf HrefOut).
      * destruct (eq0 zr1) eqn:Hz0; cbn [negb] in HrefOut |- *.
        -- assert (Hrz : rHeadZGe1 R = true) by (apply andb_true_iff in H2 as [_ H]; exact H).
           destruct R as [|z a k t|k t|k t|fc]; try discriminate Hrz.
           ++ cbn [rHeadZGe1] in Hrz. cbn [popBr1] in Hp.
              destruct (eq0 k); inversion Hp; subst; rewrite Hz0 in Hrz; discriminate.
           ++ cbn [popBr1] in Hp. destruct (eq0 k); inversion Hp; subst; discriminate Hz0.
           ++ cbn [popBr1] in Hp. destruct (eq0 k); inversion Hp; subst; discriminate Hz0.
           ++ pose proof (stepMicroEL_shift base fc0 Hfc0 Hc0 Ha0 Hr0 lo hi l1 rm1 L (SFCR fc) HRok HL HR ltac:(nlia) Hhi HLnf HrefOut) as Hms.
              cbn [shiftStack] in Hms |- *.
              destruct (popBr1 (SFCR (shiftFC fc0 fc))) as [|z' a' t'] eqn:Hp'; [exact Hms|].
              rewrite (hnot0_popBr1_fcR_false _ _ _ _ Hp'). exact Hms.
        -- cbn [HasRefEndOut] in HrefOut. apply HasRefEnd_pushBrR, HasRefEnd_pushBrR in HrefOut.
           destruct (HasRefEnd_popBr1 R zr1 ar1 Rr Hp HrefOut) as [_ Hdeep].
           destruct (popBr1_shift base fc0 Hfc0 Hc0 Ha0 Hr0 lo hi R HRok HR ltac:(nlia) Hhi Hdeep) as [Hps1 Hps2].
           rewrite Hps1, Hp. cbn [shiftPop]. rewrite Hz0. cbn [negb].
           pose proof (Hps2 zr1 ar1 Rr Hp) as Hgt.
           unfold sameOutShape; cbn [outToBS shiftBS].
           destruct (pushBrL_shift base fc0 lo hi 0 1 0 L HL ltac:(nlia) ltac:(nlia)) as [HL1 _].
           destruct (pushBrR_shift base fc0 lo (hi - 1) (zr1 - 1) ar1 0 Rr Hgt ltac:(nlia) ltac:(nlia)) as [HR1 HR1G].
           destruct (pushBrR_shift base fc0 (lo + 1) (hi - 1) 0 2 0 _ HR1G ltac:(nlia) ltac:(nlia)) as [HR2 _].
           rewrite HL1, HR1, HR2. reflexivity.
    + exact (stepMicroEL_shift base fc0 Hfc0 Hc0 Ha0 Hr0 lo hi l1 rm1 L R HRok HL HR ltac:(nlia) Hhi HLnf HrefOut).
Qed.

Lemma parseM4R_shift base fc0 s :
  match parseM4R s, parseM4R (shiftStack base fc0 s) with
  | M4RNone, M4RNone => True
  | M4RSome km Rr, M4RSome km' Rr' => km' = shiftK base km /\ Rr' = shiftStack base fc0 Rr
  | _, _ => False
  end.
Proof.
  destruct s as [|z1 a1 k1 [|z2 a2 k2 [|z3 a3 k3 [| | |km Rr|]| | |]| | |]| | |];
    cbn [shiftStack parseM4R]; try exact I.
  destruct (_ && _); [split; reflexivity | exact I].
Qed.

Lemma isM4Pre_shift base fc0 s : isM4Pre (shiftStack base fc0 s) = isM4Pre s.
Proof.
  destruct s as [|z0 a0 k0 Rtl| | |]; cbn [shiftStack isM4Pre]; try reflexivity.
  pose proof (parseM4R_shift base fc0 Rtl) as Hp.
  destruct (parseM4R Rtl); destruct (parseM4R (shiftStack base fc0 Rtl)); try contradiction; reflexivity.
Qed.

Lemma sweepAL4_shift base fc0 :
  forall L R lo hi,
    GoodS lo hi L -> GoodS lo hi R -> lo + stackLen L < 500 -> 500 <= hi ->
    let sw := sweepAL4 L R in
    let sw' := sweepAL4 (shiftStack base fc0 L) (shiftStack base fc0 R) in
    sw'.(sw_L) = shiftStack base fc0 sw.(sw_L) /\
    sw'.(sw_R) = shiftStack base fc0 sw.(sw_R) /\
    GoodS (lo + stackLen L) hi sw.(sw_L) /\
    GoodS (lo + stackLen L) hi sw.(sw_R) /\
    (NoFCR L -> NoFCR sw.(sw_L)).
Proof.
  induction L as [|zl al kl Lr IH|km Lr _|km Lr _|fc]; intros R lo hi HL HR Hlo Hhi;
    cbn [shiftStack sweepAL4 stackLen] in *;
    try now (cbn [sw_L sw_R];
      split; [reflexivity | split; [reflexivity |
      split; [eapply GoodS_mono; [| |exact HL]; nlia |
      split; [eapply GoodS_mono; [| |exact HR]; nlia | exact id]]]]).
  cbn [GoodS] in HL.
  assert (Hbody : forall R1, GoodS lo hi R1 ->
    let o1 :=
      if eq1 zl && eq1 al then sweepAL4 Lr (pushBrR 0 2 kl R1)
      else if eq1 zl && eq4 al && negb (isM4Pre R1) then sweepAL4 Lr (pushBrR 0 5 kl R1)
      else if eq1 zl && eq7 al && rHead0ArGe2 R1 then sweepAL4 Lr (pushBrR 0 8 kl R1)
      else mkSweep (SBr zl al kl Lr) R1 in
    let o2 :=
      if eq1 zl && eq1 al then sweepAL4 (shiftStack base fc0 Lr) (pushBrR 0 2 kl (shiftStack base fc0 R1))
      else if eq1 zl && eq4 al && negb (isM4Pre (shiftStack base fc0 R1)) then sweepAL4 (shiftStack base fc0 Lr) (pushBrR 0 5 kl (shiftStack base fc0 R1))
      else if eq1 zl && eq7 al && rHead0ArGe2 (shiftStack base fc0 R1) then sweepAL4 (shiftStack base fc0 Lr) (pushBrR 0 8 kl (shiftStack base fc0 R1))
      else mkSweep (SBr zl al kl (shiftStack base fc0 Lr)) (shiftStack base fc0 R1) in
    o2.(sw_L) = shiftStack base fc0 o1.(sw_L) /\
    o2.(sw_R) = shiftStack base fc0 o1.(sw_R) /\
    GoodS (lo + (stackLen Lr + 1)) hi o1.(sw_L) /\
    GoodS (lo + (stackLen Lr + 1)) hi o1.(sw_R) /\
    (NoFCR (SBr zl al kl Lr) -> NoFCR o1.(sw_L))).
  { intros R1 HR1. rewrite isM4Pre_shift, rHead0ArGe2_shift.
    destruct (eq1 zl && eq1 al).
    - destruct (pushBrR_shift base fc0 lo hi 0 2 kl R1 HR1 ltac:(nlia) Hhi) as [Hp1 Hp2].
      rewrite Hp1.
      destruct (IH (pushBrR 0 2 kl R1) (lo + 1) hi
                  (GoodS_mono lo (lo + 1) hi hi Lr ltac:(nlia) ltac:(nlia) HL) Hp2 ltac:(nlia) Hhi)
        as [I1 [I2 [I3 [I4 I5]]]].
      split; [exact I1 | split; [exact I2 | split; [eapply GoodS_mono; [| |exact I3]; nlia |
      split; [eapply GoodS_mono; [| |exact I4]; nlia | intro Hn; apply I5, Hn]]]].
    - destruct (eq1 zl && eq4 al && negb (isM4Pre R1)).
      + destruct (pushBrR_shift base fc0 lo hi 0 5 kl R1 HR1 ltac:(nlia) Hhi) as [Hp1 Hp2].
        rewrite Hp1.
        destruct (IH (pushBrR 0 5 kl R1) (lo + 1) hi
                    (GoodS_mono lo (lo + 1) hi hi Lr ltac:(nlia) ltac:(nlia) HL) Hp2 ltac:(nlia) Hhi)
          as [I1 [I2 [I3 [I4 I5]]]].
        split; [exact I1 | split; [exact I2 | split; [eapply GoodS_mono; [| |exact I3]; nlia |
        split; [eapply GoodS_mono; [| |exact I4]; nlia | intro Hn; apply I5, Hn]]]].
      + destruct (eq1 zl && eq7 al && rHead0ArGe2 R1).
        * destruct (pushBrR_shift base fc0 lo hi 0 8 kl R1 HR1 ltac:(nlia) Hhi) as [Hp1 Hp2].
          rewrite Hp1.
          destruct (IH (pushBrR 0 8 kl R1) (lo + 1) hi
                      (GoodS_mono lo (lo + 1) hi hi Lr ltac:(nlia) ltac:(nlia) HL) Hp2 ltac:(nlia) Hhi)
            as [I1 [I2 [I3 [I4 I5]]]].
          split; [exact I1 | split; [exact I2 | split; [eapply GoodS_mono; [| |exact I3]; nlia |
          split; [eapply GoodS_mono; [| |exact I4]; nlia | intro Hn; apply I5, Hn]]]].
        * cbn [sw_L sw_R GoodS].
          split; [reflexivity | split; [reflexivity |
          split; [eapply GoodS_mono; [| |exact HL]; nlia |
          split; [eapply GoodS_mono; [| |exact HR1]; nlia | exact id]]]]. }
  destruct R as [|zR aR kR tR|kR tR|kR tR|fcR].
  - cbn [shiftStack sw_L sw_R GoodS].
    split; [reflexivity | split; [reflexivity | split; [eapply GoodS_mono; [| |exact HL]; nlia | split; [exact I | exact id]]]].
  - exact (Hbody (SBr zR aR kR tR) HR).
  - exact (Hbody (SWL kR tR) HR).
  - exact (Hbody (SWR kR tR) HR).
  - exact (Hbody (SFCR fcR) HR).
Qed.

Lemma tryAbsAL4_shift base fc0 lo hi L R
    (HL : GoodS lo hi L) (Hlo : lo + 2 < 500) (Hhi : 500 <= hi) :
  match tryAbsAL4 L R, tryAbsAL4 (shiftStack base fc0 L) (shiftStack base fc0 R) with
  | None, None => True
  | Some o, Some o' => sameOutShape base fc0 o o'
  | _, _ => False
  end.
Proof.
  destruct R as [|zr ar kr Rtl| | |]; try exact I.
  cbn [shiftStack tryAbsAL4].
  destruct (eq0 zr && (2 <=? ar)); [|exact I].
  destruct L as [|zl al kl Lr| | |]; try exact I.
  cbn [GoodS] in HL. cbn [shiftStack].
  destruct (eq4 zl && eq1 al).
  { unfold sameOutShape; cbn [outToBS shiftBS].
    rewrite !decTok_shift, (proj1 (pushBrL_shift base fc0 lo hi 1 4 0 _ (GoodS_decTok lo hi 4 1 kl Lr HL) ltac:(nlia) Hhi)).
    reflexivity. }
  destruct (eq4 zl && eq4 al).
  { unfold sameOutShape; cbn [outToBS shiftBS].
    rewrite !decTok_shift, (proj1 (pushBrL_shift base fc0 lo hi 1 7 0 _ (GoodS_decTok lo hi 4 4 kl Lr HL) ltac:(nlia) Hhi)).
    reflexivity. }
  destruct (eq7 zl && eq1 al).
  { unfold sameOutShape; cbn [outToBS shiftBS].
    rewrite !decTok_shift.
    destruct (pushBrL_shift base fc0 lo hi 2 1 0 _ (GoodS_decTok lo hi 7 1 kl Lr HL) ltac:(nlia) Hhi) as [Hp1 Hp1G].
    destruct (pushBrL_shift base fc0 (lo + 1) hi 1 2 0 _ Hp1G ltac:(nlia) Hhi) as [Hp2 _].
    rewrite Hp1, Hp2. reflexivity. }
  destruct (eq1 zl && eq2 al && eq0 kl); [|exact I].
  destruct Lr as [|z2 a2 k2 Lr2| | |]; try exact I.
  cbn [GoodS] in HL. cbn [shiftStack].
  destruct (eq2 z2 && eq1 a2); [|exact I].
  unfold sameOutShape; cbn [outToBS shiftBS].
  rewrite !decTok_shift, (proj1 (pushBrL_shift base fc0 lo hi 4 4 0 _ (GoodS_decTok lo hi 2 1 k2 Lr2 HL) ltac:(nlia) Hhi)).
  reflexivity.
Qed.

Lemma stepAL4Core_shift base fc0
    (Hfc0 : FChainOK fc0) (Hc0 : fcCOut fc0 = 141)
    (Ha0 : fcTopAr fc0 = 5) (Hr0 : fcTopRm1 fc0 = 7)
    lo hi L R
    (HRok : StackOK R) (HL : GoodS lo hi L) (HR : GoodS lo hi R)
    (Hlo : lo + stackLen L + 5 < 500) (Hhi : 502 <= hi)
    (HLnf : NoFCR L) (HrefOut : HasRefEndOut (stepAL4Core L R)) :
  sameOutShape base fc0 (stepAL4Core L R)
    (stepAL4Core (shiftStack base fc0 L) (shiftStack base fc0 R)).
Proof.
  assert (HLok : StackOK L) by (apply StackOK_of_NoFCR, HLnf).
  unfold stepAL4Core in HrefOut |- *.
  pose proof (sweepAL4_shift base fc0 L R lo hi HL HR ltac:(nlia) ltac:(nlia)) as Hsw.
  pose proof (sweepAL4_ok L R HLok HRok) as HswOk.
  destruct (sweepAL4 L R) as [swL swR] eqn:Hs1.
  destruct (sweepAL4 (shiftStack base fc0 L) (shiftStack base fc0 R)) as [swL' swR'] eqn:Hs2.
  cbn [sw_L sw_R] in Hsw, HswOk, HrefOut |- *.
  destruct Hsw as [-> [-> [HswL [HswR HswNf]]]].
  destruct HswOk as [_ HswRok].
  pose proof (tryAbsAL4_shift base fc0 (lo + stackLen L) hi swL swR HswL ltac:(nlia) ltac:(nlia)) as Hab.
  destruct (tryAbsAL4 swL swR) as [o1|] eqn:Ha1;
    destruct (tryAbsAL4 (shiftStack base fc0 swL) (shiftStack base fc0 swR)) as [o2|] eqn:Ha2;
    try contradiction; [exact Hab|].
  exact (stepMicroAL_shift base fc0 Hfc0 Hc0 Ha0 Hr0 (lo + stackLen L) hi 4 swL swR
           HswRok HswL HswR ltac:(nlia) Hhi (HswNf HLnf) HrefOut).
Qed.

(* ========================================================================== *)
(* Section 2: sweepAL258, AL5/AL2/AL8, and stepRT Shift Commutation           *)
(* ========================================================================== *)

Lemma HasRefEnd_sweepAL258 :
  forall L st R, HasRefEnd (sweepAL258 L st R).(sw2_R) -> HasRefEnd R.
Proof.
  induction L as [|zl al kl Lt IH|km Lt IH|km Lt _|fc]; intros st R H;
    cbn [sweepAL258 sw2_R] in H; try exact H.
  - (* SBr *)
    destruct (eq0 st).
    + destruct (eq1 zl && eq1 al).
      { destruct (popBr1 R) as [|zr ar Rr] eqn:Hp; [exact H|].
        apply IH in H. apply HasRefEnd_coalBr, HasRefEnd_pushBrROpt, HasRefEnd_coalBr in H.
        exact (proj1 (HasRefEnd_popBr1 R zr ar Rr Hp H)). }
      destruct (eq4 zl && eq1 al && isR00_Z2 R).
      { destruct R as [|z0 a0 k0 Rtl| | |]; try exact H.
        destruct (popBr1 Rtl) as [|zr1 ar Rr] eqn:Hp; [exact H|].
        destruct (eq2 zr1); [|exact H].
        apply IH in H. apply HasRefEnd_coalBr, HasRefEnd_coalBr, HasRefEnd_pushBrROpt, HasRefEnd_coalBr in H.
        exact (proj1 (HasRefEnd_popBr1 Rtl zr1 ar Rr Hp H)). }
      destruct (eq4 zl && (eq4 al || eq7 al) && eq0 kl && isR00_Z2 R).
      { destruct R as [|z0 a0 k0 Rtl| | |]; try exact H.
        destruct (popBr1 Rtl) as [|zr1 ar Rr] eqn:Hp; [exact H|].
        destruct (eq2 zr1); [|exact H].
        apply IH in H. apply HasRefEnd_coalBr, HasRefEnd_coalBr, HasRefEnd_coalBr in H.
        exact (proj1 (HasRefEnd_popBr1 Rtl zr1 ar Rr Hp H)). }
      destruct (eq7 zl && (eq1 al || eq4 al || eq7 al) && eq0 kl).
      { destruct R as [|z0 a0 k0 [|z1 a1 k1 Rtl1| | |]| | |]; try exact H.
        destruct (eq0 z0 && eq0 a0 && eq0 k0 && eq2 z1 && eq0 a1 && (1 <=? k1)); [|exact H].
        cbv zeta in H.
        destruct (k1 <=? 1);
          (destruct (popBr1 _) as [|zr3 ar3 Rr] eqn:Hp; [exact H|];
           destruct (eq2 zr3); [|exact H];
           apply IH in H;
           apply HasRefEnd_coalBr, HasRefEnd_coalBr, HasRefEnd_coalBr, HasRefEnd_coalBr in H;
           exact (proj1 (HasRefEnd_popBr1 _ zr3 ar3 Rr Hp H))). }
      destruct (eq1 zl && eq4 al && isR00_20 R).
      { destruct R as [|z0 a0 k0 [|z1 a1 kr2 Rr| | |]| | |]; try exact H.
        destruct (eq0 kl).
        - destruct (hasBrHead Lt); apply IH in H;
            [apply HasRefEnd_coalBr in H; exact H
            |apply HasRefEnd_coalBr, HasRefEnd_coalBr in H; exact H].
        - cbn [sw2_R] in H. apply HasRefEnd_coalBr in H. exact H. }
      destruct (eq1 zl && eq4 al).
      { destruct (popBr1 R) as [|zr ar Rr] eqn:Hp;
          [cbn [sw2_R] in H; apply HasRefEnd_coalBr in H; contradiction|].
        destruct (eq0 kl); apply IH in H;
          [apply HasRefEnd_coalBr, HasRefEnd_coalBr in H
          |apply HasRefEnd_coalBr, HasRefEnd_pushBrR, HasRefEnd_coalBr in H];
          exact (proj1 (HasRefEnd_popBr1 R zr ar Rr Hp H)). }
      destruct (eq1 zl && eq7 al && eq0 kl); [|exact H].
      destruct (popBr1 R) as [|zr ar Rr] eqn:Hp;
        [cbn [sw2_R] in H; apply HasRefEnd_coalBr in H; contradiction|].
      apply IH in H. apply HasRefEnd_coalBr, HasRefEnd_coalBr in H.
      exact (proj1 (HasRefEnd_popBr1 R zr ar Rr Hp H)).
    + destruct (eq1 st).
      * destruct (eq1 zl && eq1 al && negb (isWallL1Tail (SBr zl al kl Lt))).
        { destruct R as [|zr ar kr Rr| | |]; try exact H.
          destruct (eq0 zr && eq0 ar && eq0 kr); [|exact H].
          apply IH in H.
          destruct (eq0 kl);
            [apply HasRefEnd_coalBr, HasRefEnd_pushBrR in H; exact H
            |apply HasRefEnd_coalBr, HasRefEnd_pushBrROpt, HasRefEnd_coalBr, HasRefEnd_pushBrR in H; exact H]. }
        destruct (eq1 zl && eq4 al).
        { destruct R as [|zr ar kr Rr| | |]; try exact H.
          destruct (eq0 zr && eq0 ar && eq0 kr); [|exact H].
          apply IH in H. apply HasRefEnd_coalBr, HasRefEnd_pushBrR in H. exact H. }
        destruct (eq1 zl && eq7 al && eq0 kl).
        { destruct R as [|zr ar kr Rr| | |]; try exact H.
          destruct (eq0 zr && eq0 ar && eq0 kr); [|exact H].
          apply IH in H. apply HasRefEnd_coalBr, HasRefEnd_pushBrR in H. exact H. }
        destruct (eq4 zl && (eq1 al || eq4 al || eq7 al) && eq0 kl); [|exact H].
        destruct R as [|z0 a0 k0 Rtl0| | |]; try exact H.
        destruct (eq0 z0 && eq0 a0 && eq0 k0); [|exact H].
        destruct (popBr1 Rtl0) as [|z1 a1 Rtl1] eqn:Hp1; [exact H|].
        destruct (eq2 z1 && eq0 a1).
        { destruct (popBr1 Rtl1) as [|z2 a2 Rr] eqn:Hp2; [exact H|].
          destruct (eq2 z2); [|exact H].
          apply IH in H. apply HasRefEnd_coalBr, HasRefEnd_coalBr, HasRefEnd_coalBr, HasRefEnd_coalBr in H.
          exact (proj1 (HasRefEnd_popBr1 Rtl0 z1 a1 Rtl1 Hp1 (proj1 (HasRefEnd_popBr1 Rtl1 z2 a2 Rr Hp2 H)))). }
        destruct (eq2 z1 && eq3 a1); [|exact H].
        destruct (popBr1 Rtl1) as [|z2 a2 Rtl2] eqn:Hp2; [exact H|].
        destruct (eq2 z2 && eq0 a2); [|exact H].
        destruct (popBr1 Rtl2) as [|z3 a3 Rr] eqn:Hp3; [exact H|].
        destruct (eq2 z3); [|exact H].
        apply IH in H.
        apply HasRefEnd_coalBr, HasRefEnd_coalBr, HasRefEnd_pushBrR, HasRefEnd_coalBr, HasRefEnd_coalBr in H.
        exact (proj1 (HasRefEnd_popBr1 Rtl0 z1 a1 Rtl1 Hp1
                 (proj1 (HasRefEnd_popBr1 Rtl1 z2 a2 Rtl2 Hp2
                   (proj1 (HasRefEnd_popBr1 Rtl2 z3 a3 Rr Hp3 H)))))).
      * destruct (eq2 st); [|exact H].
        destruct (eq1 zl && eq1 al).
        { destruct R as [|zr0 ar0 kr0 [|zr1 ar1 kr1 Rt| | |]| | |]; try exact H.
          destruct (eq0 zr0 && eq0 ar0 && eq0 kr0 && eq2 zr1 && eq0 ar1); [|exact H].
          apply IH in H.
          destruct (eq0 kl);
            [apply HasRefEnd_coalBr, HasRefEnd_coalBr, HasRefEnd_coalBr, HasRefEnd_decTok in H; exact H
            |apply HasRefEnd_coalBr, HasRefEnd_pushBrROpt, HasRefEnd_coalBr, HasRefEnd_coalBr, HasRefEnd_coalBr, HasRefEnd_decTok in H; exact H]. }
        destruct (eq1 zl && (eq4 al || eq7 al) && eq0 kl); [|exact H].
        destruct R as [|zr0 ar0 kr0 [|zr1 ar1 kr1 Rt| | |]| | |]; try exact H.
        destruct (eq0 zr0 && eq0 ar0 && eq0 kr0 && eq2 zr1 && eq0 ar1); [|exact H].
        apply IH in H.
        apply HasRefEnd_coalBr, HasRefEnd_coalBr, HasRefEnd_coalBr, HasRefEnd_decTok in H. exact H.
  - (* SWL *)
    destruct (eq0 st).
    + destruct (popBr1 R) as [|zr ar Rr] eqn:Hp; [exact H|].
      destruct (eq0 km); apply IH in H.
      * apply HasRefEnd_coalBr, HasRefEnd_coalBr, HasRefEnd_coalBr, HasRefEnd_coalBr, HasRefEnd_coalBr in H.
        exact (proj1 (HasRefEnd_popBr1 R zr ar Rr Hp H)).
      * apply HasRefEnd_coalBr, HasRefEnd_coalBr, HasRefEnd_coalBr, HasRefEnd_coalBr,
              HasRefEnd_pushWROpt, HasRefEnd_pushBrR,
              HasRefEnd_coalBr, HasRefEnd_coalBr, HasRefEnd_coalBr, HasRefEnd_coalBr in H.
        exact (proj1 (HasRefEnd_popBr1 R zr ar Rr Hp H)).
    + destruct (eq1 st); [|exact H].
      destruct R as [|zr ar kr Rrest| | |]; try exact H.
      destruct (eq0 zr && eq0 ar); [|exact H].
      apply IH in H.
      apply HasRefEnd_coalBr, HasRefEnd_coalBr, HasRefEnd_coalBr, HasRefEnd_coalBr,
            HasRefEnd_pushWROpt, HasRefEnd_pushBrR, HasRefEnd_decTok in H. exact H.
Qed.

Lemma AllSmall_pushWROpt lo k s :
  AllSmall lo s -> AllSmall (lo + k) (pushWROpt k s).
Proof.
  intro H. unfold pushWROpt. destruct (eq0_spec k) as [->|Hk0].
  - eapply AllSmall_mono; [|exact H]; nlia.
  - eapply AllSmall_mono; [|apply AllSmall_pushWR, H]; nlia.
Qed.

Fixpoint al258Lo (s : Stack) : N :=
  match s with
  | SNil => 0
  | SFCR _ => 0
  | SBr _ _ _ tl => al258Lo tl + 2
  | SWR _ tl => al258Lo tl + 2
  | SWL km tl => al258Lo tl + (if (km <? 500) then km + 3 else 3)
  end.

Local Ltac sw2_stay HL HR :=
  cbn [sw2_st sw2_L sw2_R];
  split; [reflexivity | split; [reflexivity | split; [reflexivity |
  split; [first [exact I | eapply GoodS_mono; [| |exact HL]; try (destruct (_ <? 500)); nlia] |
  split; [first [exact I | eapply GoodS_mono; [| |exact HR]; try (destruct (_ <? 500)); nlia] | exact id]]]]].

Lemma sweepAL258_shift base fc0
    (Hfc0 : FChainOK fc0) (Hc0 : fcCOut fc0 = 141)
    (Ha0 : fcTopAr fc0 = 5) (Hr0 : fcTopRm1 fc0 = 7) :
  forall L st R lo hi,
    StackOK R -> GoodS lo hi L -> GoodS lo hi R -> (AllSmall lo L \/ AllSmall lo R) ->
    lo + al258Lo L < 500 -> 500 + 4 * stackLen L <= hi ->
    HasRefEnd (sweepAL258 L st R).(sw2_R) ->
    let sw := sweepAL258 L st R in
    let sw' := sweepAL258 (shiftStack base fc0 L) st (shiftStack base fc0 R) in
    sw'.(sw2_st) = sw.(sw2_st) /\
    sw'.(sw2_L) = shiftStack base fc0 sw.(sw2_L) /\
    sw'.(sw2_R) = shiftStack base fc0 sw.(sw2_R) /\
    GoodS (lo + al258Lo L) (hi - 4 * stackLen L) sw.(sw2_L) /\
    GoodS (lo + al258Lo L) (hi - 4 * stackLen L) sw.(sw2_R) /\
    (NoFCR L -> NoFCR sw.(sw2_L)).
Proof.
  induction L as [|zl al kl Lt IH|km Lt IH|km Lt _|fc]; intros st R lo hi HRok HL HR Hsm Hlo Hhi HrefOut;
    cbn [shiftStack sweepAL258 al258Lo stackLen] in *;
    try now sw2_stay HL HR.
  - (* SBr zl al kl Lt *)
    assert (HLt : GoodS lo hi Lt) by exact HL.
    destruct (eq0 st).
    + (* st = 0 on SBr *)
      destruct (eq1 zl && eq1 al).
      { destruct (popBr1 R) as [|zr ar Rr] eqn:Hp.
        - destruct (popBr1_shift base fc0 Hfc0 Hc0 Ha0 Hr0 lo hi R HRok HR ltac:(nlia) ltac:(nlia)
                      (fun fc Hfc => False_rect _ (popBr1_fcR_ne_empty fc (eq_trans (f_equal popBr1 (eq_sym Hfc)) Hp))))
            as [Hps1 _].
          rewrite Hps1, Hp. sw2_stay HL HR.
        - assert (HRrok : StackOK Rr) by (eapply popBr1_ok_eq; [exact HRok | exact Hp]).
          pose proof (HasRefEnd_sweepAL258 Lt 0 _ HrefOut) as H1ref.
          apply HasRefEnd_coalBr, HasRefEnd_pushBrROpt, HasRefEnd_coalBr in H1ref.
          destruct (HasRefEnd_popBr1 R zr ar Rr Hp H1ref) as [_ Hdeep].
          destruct (popBr1_shift base fc0 Hfc0 Hc0 Ha0 Hr0 lo hi R HRok HR ltac:(nlia) ltac:(nlia) Hdeep) as [Hps1 Hps2].
          rewrite Hps1, Hp. cbn [shiftPop]. rewrite coalBr_shift.
          assert (HR1 : GoodS lo (hi - 1) (coalBr (zr + 2) ar 0 Rr)) by (apply GoodS_coalBr, (Hps2 zr ar Rr Hp)).
          destruct (pushBrROpt_shift base fc0 lo (hi - 1) 2 0 kl _ HR1 ltac:(nlia) ltac:(nlia)) as [HR2 HR2G].
          rewrite HR2, coalBr_shift.
          set (R3 := coalBr 0 0 0 (pushBrROpt 2 0 kl (coalBr (zr + 2) ar 0 Rr))).
          assert (HR3ok : StackOK R3) by (apply coalBr_ok, pushBrROpt_ok, coalBr_ok, HRrok).
          assert (Hsm1 : AllSmall (lo + 1) Lt \/ AllSmall (lo + 1) R3).
          { destruct Hsm as [HsL|HsR]; [left; eapply AllSmall_mono; [|exact HsL]; nlia|].
            right. apply AllSmall_coalBr, AllSmall_pushBrROpt, AllSmall_coalBr.
            eapply AllSmall_popBr1; [exact HsR | exact Hp]. }
          destruct (IH 0 R3 (lo + 1) (hi - 1) HR3ok
                      (GoodS_mono lo (lo + 1) hi (hi - 1) Lt ltac:(nlia) ltac:(nlia) HLt)
                      (GoodS_coalBr _ _ _ _ _ _ HR2G) Hsm1 ltac:(nlia) ltac:(nlia) HrefOut)
            as [I1 [I2 [I3 [I4 [I5 I6]]]]].
          split; [exact I1 | split; [exact I2 | split; [exact I3 |
          split; [eapply GoodS_mono; [| |exact I4]; nlia |
          split; [eapply GoodS_mono; [| |exact I5]; nlia | intro Hn; apply I6, Hn]]]]]. }
      rewrite isR00_Z2_shift.
      destruct (eq4 zl && eq1 al && isR00_Z2 R) eqn:H2.
      { destruct R as [|z0 a0 k0 Rtl| | |]; try now sw2_stay HL HR.
        cbn [StackOK GoodS] in HRok, HR. cbn [shiftStack].
        destruct (popBr1 Rtl) as [|zr1 ar Rr] eqn:Hp.
        - destruct (popBr1_shift base fc0 Hfc0 Hc0 Ha0 Hr0 lo hi Rtl HRok HR ltac:(nlia) ltac:(nlia)
                      (fun fc Hfc => False_rect _ (popBr1_fcR_ne_empty fc (eq_trans (f_equal popBr1 (eq_sym Hfc)) Hp))))
            as [Hps1 _].
          rewrite Hps1, Hp. sw2_stay HL HR.
        - destruct (eq2 zr1) eqn:Hz.
          + assert (HRrok : StackOK Rr) by (eapply popBr1_ok_eq; [exact HRok | exact Hp]).
            pose proof (HasRefEnd_sweepAL258 Lt 0 _ HrefOut) as H1ref.
            apply HasRefEnd_coalBr, HasRefEnd_coalBr, HasRefEnd_pushBrROpt, HasRefEnd_coalBr in H1ref.
            destruct (HasRefEnd_popBr1 Rtl zr1 ar Rr Hp H1ref) as [_ Hdeep].
            destruct (popBr1_shift base fc0 Hfc0 Hc0 Ha0 Hr0 lo hi Rtl HRok HR ltac:(nlia) ltac:(nlia) Hdeep) as [Hps1 Hps2].
            rewrite Hps1, Hp. cbn [shiftPop]. rewrite Hz, coalBr_shift.
            assert (HR1 : GoodS lo (hi - 1) (coalBr 0 ar 0 Rr)) by (apply GoodS_coalBr, (Hps2 zr1 ar Rr Hp)).
            destruct (pushBrROpt_shift base fc0 lo (hi - 1) 0 5 kl _ HR1 ltac:(nlia) ltac:(nlia)) as [HR2 HR2G].
            rewrite HR2, !coalBr_shift.
            set (R3 := coalBr 0 0 0 (coalBr 2 5 0 (pushBrROpt 0 5 kl (coalBr 0 ar 0 Rr)))).
            assert (HR3ok : StackOK R3) by (apply coalBr_ok, coalBr_ok, pushBrROpt_ok, coalBr_ok, HRrok).
            assert (Hsm1 : AllSmall (lo + 1) Lt \/ AllSmall (lo + 1) R3).
            { destruct Hsm as [HsL|HsR]; [left; eapply AllSmall_mono; [|exact HsL]; nlia|].
              cbn [AllSmall] in HsR.
              right. apply AllSmall_coalBr, AllSmall_coalBr, AllSmall_pushBrROpt, AllSmall_coalBr.
              eapply AllSmall_popBr1; [exact HsR | exact Hp]. }
            destruct (IH 0 R3 (lo + 1) (hi - 1) HR3ok
                        (GoodS_mono lo (lo + 1) hi (hi - 1) Lt ltac:(nlia) ltac:(nlia) HLt)
                        (GoodS_coalBr _ _ _ _ _ _ (GoodS_coalBr _ _ _ _ _ _ HR2G)) Hsm1 ltac:(nlia) ltac:(nlia) HrefOut)
              as [I1 [I2 [I3 [I4 [I5 I6]]]]].
            split; [exact I1 | split; [exact I2 | split; [exact I3 |
            split; [eapply GoodS_mono; [| |exact I4]; nlia |
            split; [eapply GoodS_mono; [| |exact I5]; nlia | intro Hn; apply I6, Hn]]]]].
          + exfalso. apply andb_true_iff in H2 as [_ Hrz].
            destruct Rtl as [|z1 a1 k1 t1|k1 t1|k1 t1|fc1]; cbn [isR00_Z2] in Hrz; try discriminate Hrz.
            * apply andb_true_iff in Hrz as [_ Hz1]. cbn [popBr1] in Hp.
              destruct (eq0 k1); inversion Hp; subst; rewrite Hz1 in Hz; discriminate.
            * cbn [popBr1] in Hp. destruct (eq0 k1); inversion Hp; subst; discriminate Hz. }
      destruct (eq4 zl && (eq4 al || eq7 al) && eq0 kl && isR00_Z2 R) eqn:H3.
      { destruct R as [|z0 a0 k0 Rtl| | |]; try now sw2_stay HL HR.
        cbn [StackOK GoodS] in HRok, HR. cbn [shiftStack].
        destruct (popBr1 Rtl) as [|zr1 ar Rr] eqn:Hp.
        - destruct (popBr1_shift base fc0 Hfc0 Hc0 Ha0 Hr0 lo hi Rtl HRok HR ltac:(nlia) ltac:(nlia)
                      (fun fc Hfc => False_rect _ (popBr1_fcR_ne_empty fc (eq_trans (f_equal popBr1 (eq_sym Hfc)) Hp))))
            as [Hps1 _].
          rewrite Hps1, Hp. sw2_stay HL HR.
        - destruct (eq2 zr1) eqn:Hz.
          + assert (HRrok : StackOK Rr) by (eapply popBr1_ok_eq; [exact HRok | exact Hp]).
            pose proof (HasRefEnd_sweepAL258 Lt _ _ HrefOut) as H1ref.
            apply HasRefEnd_coalBr, HasRefEnd_coalBr, HasRefEnd_coalBr in H1ref.
            destruct (HasRefEnd_popBr1 Rtl zr1 ar Rr Hp H1ref) as [_ Hdeep].
            destruct (popBr1_shift base fc0 Hfc0 Hc0 Ha0 Hr0 lo hi Rtl HRok HR ltac:(nlia) ltac:(nlia) Hdeep) as [Hps1 Hps2].
            rewrite Hps1, Hp. cbn [shiftPop]. rewrite Hz, !coalBr_shift.
            set (R3 := coalBr 0 0 0 (coalBr 2 5 0 (coalBr 0 ar 0 Rr))).
            assert (HR3ok : StackOK R3) by (apply coalBr_ok, coalBr_ok, coalBr_ok, HRrok).
            assert (HR3 : GoodS lo (hi - 1) R3)
              by (apply GoodS_coalBr, GoodS_coalBr, GoodS_coalBr, (Hps2 zr1 ar Rr Hp)).
            assert (Hsm1 : AllSmall lo Lt \/ AllSmall lo R3).
            { destruct Hsm as [HsL|HsR]; [left; exact HsL|].
              cbn [AllSmall] in HsR.
              right. apply AllSmall_coalBr, AllSmall_coalBr, AllSmall_coalBr.
              eapply AllSmall_popBr1; [exact HsR | exact Hp]. }
            destruct (IH (if eq4 al then 1 else 2) R3 lo (hi - 1) HR3ok
                        (GoodS_mono lo lo hi (hi - 1) Lt ltac:(nlia) ltac:(nlia) HLt)
                        HR3 Hsm1 ltac:(nlia) ltac:(nlia) HrefOut)
              as [I1 [I2 [I3 [I4 [I5 I6]]]]].
            split; [exact I1 | split; [exact I2 | split; [exact I3 |
            split; [eapply GoodS_mono; [| |exact I4]; nlia |
            split; [eapply GoodS_mono; [| |exact I5]; nlia | intro Hn; apply I6, Hn]]]]].
          + exfalso. apply andb_true_iff in H3 as [_ Hrz].
            destruct Rtl as [|z1 a1 k1 t1|k1 t1|k1 t1|fc1]; cbn [isR00_Z2] in Hrz; try discriminate Hrz.
            * apply andb_true_iff in Hrz as [_ Hz1]. cbn [popBr1] in Hp.
              destruct (eq0 k1); inversion Hp; subst; rewrite Hz1 in Hz; discriminate.
            * cbn [popBr1] in Hp. destruct (eq0 k1); inversion Hp; subst; discriminate Hz. }
      destruct (eq7 zl && (eq1 al || eq4 al || eq7 al) && eq0 kl) eqn:H4.
      { destruct R as [|z0 a0 k0 [|z1 a1 k1 Rtl1| | |]| | |]; try now sw2_stay HL HR.
        cbn [shiftStack].
        destruct (eq0 z0 && eq0 a0 && eq0 k0 && eq2 z1 && eq0 a1 && (1 <=? k1)); [|sw2_stay HL HR].
        cbv zeta in HrefOut |- *.
        assert (HR2_eq : forall R2,
          StackOK R2 -> GoodS lo hi R2 ->
          (AllSmall lo (SBr z0 a0 k0 (SBr z1 a1 k1 Rtl1)) -> AllSmall lo R2) ->
          HasRefEnd (match popBr1 R2 with
            | PopOk zr3 ar3 Rr =>
                if eq2 zr3 then
                  sweepAL258 Lt (if eq1 al then 0 else if eq4 al then 1 else 2)
                    (coalBr 0 0 0 (coalBr 2 8 0 (coalBr 0 2 1 (coalBr 0 ar3 0 Rr))))
                else mkSweepAL258 0 (SBr zl al kl Lt) (SBr z0 a0 k0 (SBr z1 a1 k1 Rtl1))
            | PopEmpty => mkSweepAL258 0 (SBr zl al kl Lt) (SBr z0 a0 k0 (SBr z1 a1 k1 Rtl1))
            end).(sw2_R) ->
          let o1 := match popBr1 R2 with
            | PopOk zr3 ar3 Rr =>
                if eq2 zr3 then
                  sweepAL258 Lt (if eq1 al then 0 else if eq4 al then 1 else 2)
                    (coalBr 0 0 0 (coalBr 2 8 0 (coalBr 0 2 1 (coalBr 0 ar3 0 Rr))))
                else mkSweepAL258 0 (SBr zl al kl Lt) (SBr z0 a0 k0 (SBr z1 a1 k1 Rtl1))
            | PopEmpty => mkSweepAL258 0 (SBr zl al kl Lt) (SBr z0 a0 k0 (SBr z1 a1 k1 Rtl1))
            end in
          let o2 := match popBr1 (shiftStack base fc0 R2) with
            | PopOk zr3 ar3 Rr =>
                if eq2 zr3 then
                  sweepAL258 (shiftStack base fc0 Lt) (if eq1 al then 0 else if eq4 al then 1 else 2)
                    (coalBr 0 0 0 (coalBr 2 8 0 (coalBr 0 2 1 (coalBr 0 ar3 0 Rr))))
                else mkSweepAL258 0 (SBr zl al kl (shiftStack base fc0 Lt)) (SBr z0 a0 k0 (SBr z1 a1 k1 (shiftStack base fc0 Rtl1)))
            | PopEmpty => mkSweepAL258 0 (SBr zl al kl (shiftStack base fc0 Lt)) (SBr z0 a0 k0 (SBr z1 a1 k1 (shiftStack base fc0 Rtl1)))
            end in
          o2.(sw2_st) = o1.(sw2_st) /\
          o2.(sw2_L) = shiftStack base fc0 o1.(sw2_L) /\
          o2.(sw2_R) = shiftStack base fc0 o1.(sw2_R) /\
          GoodS (lo + (al258Lo Lt + 2)) (hi - 4 * (stackLen Lt + 1)) o1.(sw2_L) /\
          GoodS (lo + (al258Lo Lt + 2)) (hi - 4 * (stackLen Lt + 1)) o1.(sw2_R) /\
          (NoFCR (SBr zl al kl Lt) -> NoFCR o1.(sw2_L))).
        { intros R2 HR2ok HR2g HR2sm Href2.
          destruct (popBr1 R2) as [|zr3 ar3 Rr] eqn:Hp.
          - destruct (popBr1_shift base fc0 Hfc0 Hc0 Ha0 Hr0 lo hi R2 HR2ok HR2g ltac:(nlia) ltac:(nlia)
                        (fun fc Hfc => False_rect _ (popBr1_fcR_ne_empty fc (eq_trans (f_equal popBr1 (eq_sym Hfc)) Hp))))
              as [Hps1 _].
            rewrite Hps1, Hp. sw2_stay HL HR.
          - destruct (eq2 zr3) eqn:Hz.
            + assert (HRrok : StackOK Rr) by (eapply popBr1_ok_eq; [exact HR2ok | exact Hp]).
              pose proof (HasRefEnd_sweepAL258 Lt _ _ Href2) as H1ref.
              apply HasRefEnd_coalBr, HasRefEnd_coalBr, HasRefEnd_coalBr, HasRefEnd_coalBr in H1ref.
              destruct (HasRefEnd_popBr1 R2 zr3 ar3 Rr Hp H1ref) as [_ Hdeep].
              destruct (popBr1_shift base fc0 Hfc0 Hc0 Ha0 Hr0 lo hi R2 HR2ok HR2g ltac:(nlia) ltac:(nlia) Hdeep) as [Hps1 Hps2].
              rewrite Hps1, Hp. cbn [shiftPop]. rewrite Hz, !coalBr_shift.
              set (R3 := coalBr 0 0 0 (coalBr 2 8 0 (coalBr 0 2 1 (coalBr 0 ar3 0 Rr)))).
              assert (HR3ok : StackOK R3) by (apply coalBr_ok, coalBr_ok, coalBr_ok, coalBr_ok, HRrok).
              assert (HR3 : GoodS lo (hi - 1) R3)
                by (apply GoodS_coalBr, GoodS_coalBr, GoodS_coalBr, GoodS_coalBr, (Hps2 zr3 ar3 Rr Hp)).
              assert (Hsm1 : AllSmall lo Lt \/ AllSmall lo R3).
              { destruct Hsm as [HsL|HsR]; [left; exact HsL|].
                right. apply AllSmall_coalBr, AllSmall_coalBr, AllSmall_coalBr, AllSmall_coalBr.
                eapply AllSmall_popBr1; [apply HR2sm, HsR | exact Hp]. }
              destruct (IH (if eq1 al then 0 else if eq4 al then 1 else 2) R3 lo (hi - 1) HR3ok
                          (GoodS_mono lo lo hi (hi - 1) Lt ltac:(nlia) ltac:(nlia) HLt)
                          HR3 Hsm1 ltac:(nlia) ltac:(nlia) Href2)
                as [I1 [I2 [I3 [I4 [I5 I6]]]]].
              split; [exact I1 | split; [exact I2 | split; [exact I3 |
              split; [eapply GoodS_mono; [| |exact I4]; nlia |
              split; [eapply GoodS_mono; [| |exact I5]; nlia | intro Hn; apply I6, Hn]]]]].
            + destruct R2 as [| | | |fc2];
                try (destruct (popBr1_shift base fc0 Hfc0 Hc0 Ha0 Hr0 lo hi _ HR2ok HR2g ltac:(nlia) ltac:(nlia)
                                 (fun _ H => ltac:(discriminate H))) as [Hps1 _];
                     rewrite Hps1, Hp; cbn [shiftPop]; rewrite Hz; sw2_stay HL HR).
              cbn [shiftStack].
              destruct (popBr1 (SFCR (shiftFC fc0 fc2))) as [|z' a' t'] eqn:Hp'.
              * exfalso. exact (popBr1_fcR_ne_empty _ Hp').
              * rewrite (hnot2_popBr1_fcR _ _ _ _ Hp'). sw2_stay HL HR. }
        destruct (k1 <=? 1).
        - exact (HR2_eq Rtl1 HRok HR (fun h => h) HrefOut).
        - exact (HR2_eq (SBr 2 0 (k1 - 2) Rtl1) HRok HR (fun h => h) HrefOut). }
      rewrite isR00_20_shift.
      destruct (eq1 zl && eq4 al && isR00_20 R).
      { destruct R as [|z0 a0 k0 [|z1 a1 kr2 Rr| | |]| | |]; try now sw2_stay HL HR.
        cbn [StackOK GoodS] in HRok, HR. cbn [shiftStack].
        destruct (eq0 kl).
        - rewrite hasBrHead_shift. destruct (hasBrHead Lt).
          + change (SBr 2 0 (kr2 + 1) (shiftStack base fc0 Rr)) with (shiftStack base fc0 (SBr 2 0 (kr2 + 1) Rr)).
            rewrite coalBr_shift.
            set (R' := coalBr 0 3 0 (SBr 2 0 (kr2 + 1) Rr)).
            assert (HR'ok : StackOK R') by (apply coalBr_ok; exact HRok).
            assert (HR' : GoodS lo hi R') by (apply GoodS_coalBr; exact HR).
            assert (Hsm1 : AllSmall lo Lt \/ AllSmall lo R').
            { destruct Hsm as [HsL|HsR]; [left; exact HsL | right; apply AllSmall_coalBr; exact HsR]. }
            destruct (IH 0 R' lo hi HR'ok HLt HR' Hsm1 ltac:(nlia) ltac:(nlia) HrefOut) as [I1 [I2 [I3 [I4 [I5 I6]]]]].
            split; [exact I1 | split; [exact I2 | split; [exact I3 |
            split; [eapply GoodS_mono; [| |exact I4]; nlia |
            split; [eapply GoodS_mono; [| |exact I5]; nlia | intro Hn; apply I6, Hn]]]]].
          + change (SBr 2 0 kr2 (shiftStack base fc0 Rr)) with (shiftStack base fc0 (SBr 2 0 kr2 Rr)).
            rewrite !coalBr_shift.
            set (R' := coalBr 0 0 0 (coalBr 2 0 0 (SBr 2 0 kr2 Rr))).
            assert (HR'ok : StackOK R') by (apply coalBr_ok, coalBr_ok; exact HRok).
            assert (HR' : GoodS lo hi R') by (apply GoodS_coalBr, GoodS_coalBr; exact HR).
            assert (Hsm1 : AllSmall lo Lt \/ AllSmall lo R').
            { destruct Hsm as [HsL|HsR]; [left; exact HsL | right; apply AllSmall_coalBr, AllSmall_coalBr; exact HsR]. }
            destruct (IH 1 R' lo hi HR'ok HLt HR' Hsm1 ltac:(nlia) ltac:(nlia) HrefOut) as [I1 [I2 [I3 [I4 [I5 I6]]]]].
            split; [exact I1 | split; [exact I2 | split; [exact I3 |
            split; [eapply GoodS_mono; [| |exact I4]; nlia |
            split; [eapply GoodS_mono; [| |exact I5]; nlia | intro Hn; apply I6, Hn]]]]].
        - change (SBr 2 0 (kr2 + 1) (shiftStack base fc0 Rr)) with (shiftStack base fc0 (SBr 2 0 (kr2 + 1) Rr)).
          rewrite coalBr_shift.
          assert (HRc : GoodS lo hi (coalBr 0 3 0 (SBr 2 0 (kr2 + 1) Rr))) by (apply GoodS_coalBr; exact HR).
          cbn [sw2_st sw2_L sw2_R GoodS].
          split; [reflexivity | split; [reflexivity | split; [reflexivity |
          split; [eapply GoodS_mono; [| |exact HLt]; nlia |
          split; [eapply GoodS_mono; [| |exact HRc]; nlia | exact id]]]]]. }
      destruct (eq1 zl && eq4 al).
      { destruct (popBr1 R) as [|zr ar Rr] eqn:Hp;
          [cbn [sw2_R] in HrefOut; apply HasRefEnd_coalBr in HrefOut; contradiction|].
        assert (HRrok : StackOK Rr) by (eapply popBr1_ok_eq; [exact HRok | exact Hp]).
        assert (HRrRef : HasRefEnd Rr).
        { destruct (eq0 kl); apply HasRefEnd_sweepAL258 in HrefOut;
            [apply HasRefEnd_coalBr, HasRefEnd_coalBr in HrefOut; exact HrefOut
            |apply HasRefEnd_coalBr, HasRefEnd_pushBrR, HasRefEnd_coalBr in HrefOut; exact HrefOut]. }
        destruct (HasRefEnd_popBr1 R zr ar Rr Hp HRrRef) as [_ Hdeep].
        destruct (popBr1_shift base fc0 Hfc0 Hc0 Ha0 Hr0 lo hi R HRok HR ltac:(nlia) ltac:(nlia) Hdeep) as [Hps1 Hps2].
        rewrite Hps1, Hp. cbn [shiftPop]. pose proof (Hps2 zr ar Rr Hp) as HgtR.
        destruct (eq0 kl).
        - rewrite !coalBr_shift.
          set (R' := coalBr 0 0 0 (coalBr (zr + 2) ar 0 Rr)).
          assert (HR'ok : StackOK R') by (apply coalBr_ok, coalBr_ok, HRrok).
          assert (HR' : GoodS lo (hi - 1) R') by (apply GoodS_coalBr, GoodS_coalBr, HgtR).
          assert (Hsm1 : AllSmall lo Lt \/ AllSmall lo R').
          { destruct Hsm as [HsL|HsR]; [left; exact HsL | right; apply AllSmall_coalBr, AllSmall_coalBr; eapply AllSmall_popBr1; [exact HsR | exact Hp]]. }
          destruct (IH 1 R' lo (hi - 1) HR'ok (GoodS_mono lo lo hi (hi - 1) Lt ltac:(nlia) ltac:(nlia) HLt) HR' Hsm1 ltac:(nlia) ltac:(nlia) HrefOut)
            as [I1 [I2 [I3 [I4 [I5 I6]]]]].
          split; [exact I1 | split; [exact I2 | split; [exact I3 |
          split; [eapply GoodS_mono; [| |exact I4]; nlia |
          split; [eapply GoodS_mono; [| |exact I5]; nlia | intro Hn; apply I6, Hn]]]]].
        - rewrite coalBr_shift.
          destruct (pushBrR_shift base fc0 lo (hi - 1) 2 3 (kl - 1) _ (GoodS_coalBr _ _ (zr + 2) ar 0 _ HgtR) ltac:(nlia) ltac:(nlia)) as [HpR HpRG].
          rewrite HpR, coalBr_shift.
          set (R' := coalBr 0 0 0 (pushBrR 2 3 (kl - 1) (coalBr (zr + 2) ar 0 Rr))).
          assert (HR'ok : StackOK R') by (apply coalBr_ok, pushBrR_ok, coalBr_ok, HRrok).
          assert (Hsm1 : AllSmall (lo + 1) Lt \/ AllSmall (lo + 1) R').
          { destruct Hsm as [HsL|HsR]; [left; eapply AllSmall_mono; [|exact HsL]; nlia|].
            right. apply AllSmall_coalBr, AllSmall_pushBrR, AllSmall_coalBr.
            eapply AllSmall_popBr1; [exact HsR | exact Hp]. }
          destruct (IH 1 R' (lo + 1) (hi - 1) HR'ok (GoodS_mono lo (lo + 1) hi (hi - 1) Lt ltac:(nlia) ltac:(nlia) HLt)
                      (GoodS_coalBr _ _ _ _ _ _ HpRG) Hsm1 ltac:(nlia) ltac:(nlia) HrefOut)
            as [I1 [I2 [I3 [I4 [I5 I6]]]]].
          split; [exact I1 | split; [exact I2 | split; [exact I3 |
          split; [eapply GoodS_mono; [| |exact I4]; nlia |
          split; [eapply GoodS_mono; [| |exact I5]; nlia | intro Hn; apply I6, Hn]]]]]. }
      destruct (eq1 zl && eq7 al && eq0 kl); [|sw2_stay HL HR].
      destruct (popBr1 R) as [|zr ar Rr] eqn:Hp;
        [cbn [sw2_R] in HrefOut; apply HasRefEnd_coalBr in HrefOut; contradiction|].
      assert (HRrok : StackOK Rr) by (eapply popBr1_ok_eq; [exact HRok | exact Hp]).
      pose proof (HasRefEnd_sweepAL258 Lt 2 _ HrefOut) as H1ref.
      apply HasRefEnd_coalBr, HasRefEnd_coalBr in H1ref.
      destruct (HasRefEnd_popBr1 R zr ar Rr Hp H1ref) as [_ Hdeep].
      destruct (popBr1_shift base fc0 Hfc0 Hc0 Ha0 Hr0 lo hi R HRok HR ltac:(nlia) ltac:(nlia) Hdeep) as [Hps1 Hps2].
      rewrite Hps1, Hp. cbn [shiftPop]. rewrite !coalBr_shift.
      set (R' := coalBr 0 0 0 (coalBr (zr + 2) ar 0 Rr)).
      assert (HR'ok : StackOK R') by (apply coalBr_ok, coalBr_ok, HRrok).
      assert (HR' : GoodS lo (hi - 1) R') by (apply GoodS_coalBr, GoodS_coalBr, (Hps2 zr ar Rr Hp)).
      assert (Hsm1 : AllSmall lo Lt \/ AllSmall lo R').
      { destruct Hsm as [HsL|HsR]; [left; exact HsL | right; apply AllSmall_coalBr, AllSmall_coalBr; eapply AllSmall_popBr1; [exact HsR | exact Hp]]. }
      destruct (IH 2 R' lo (hi - 1) HR'ok (GoodS_mono lo lo hi (hi - 1) Lt ltac:(nlia) ltac:(nlia) HLt) HR' Hsm1 ltac:(nlia) ltac:(nlia) HrefOut)
        as [I1 [I2 [I3 [I4 [I5 I6]]]]].
      split; [exact I1 | split; [exact I2 | split; [exact I3 |
      split; [eapply GoodS_mono; [| |exact I4]; nlia |
      split; [eapply GoodS_mono; [| |exact I5]; nlia | intro Hn; apply I6, Hn]]]]].
    + destruct (eq1 st).
      * (* st = 1 on SBr *)
        replace (isWallL1Tail (SBr zl al kl (shiftStack base fc0 Lt))) with (isWallL1Tail (SBr zl al kl Lt))
          by (symmetry; exact (isWallL1Tail_shift base fc0 (SBr zl al kl Lt))).
        destruct (eq1 zl && eq1 al && negb (isWallL1Tail (SBr zl al kl Lt))).
        { destruct R as [|zr ar kr Rr| | |]; try now sw2_stay HL HR.
          cbn [StackOK GoodS] in HRok, HR. cbn [shiftStack].
          destruct (eq0 zr && eq0 ar && eq0 kr); [|sw2_stay HL HR].
          destruct (pushBrR_shift base fc0 lo hi 2 3 0 Rr HR ltac:(nlia) ltac:(nlia)) as [Hp1 Hp1G].
          rewrite Hp1. destruct (eq0 kl).
          - rewrite coalBr_shift.
            set (R' := coalBr 0 0 0 (pushBrR 2 3 0 Rr)).
            assert (HR'ok : StackOK R') by (apply coalBr_ok, pushBrR_ok, HRok).
            assert (Hsm1 : AllSmall (lo + 1) Lt \/ AllSmall (lo + 1) R').
            { destruct Hsm as [HsL|HsR]; [left; eapply AllSmall_mono; [|exact HsL]; nlia | right; apply AllSmall_coalBr, AllSmall_pushBrR; exact HsR]. }
            destruct (IH 0 R' (lo + 1) hi HR'ok (GoodS_mono lo (lo + 1) hi hi Lt ltac:(nlia) ltac:(nlia) HLt)
                        (GoodS_coalBr _ _ _ _ _ _ Hp1G) Hsm1 ltac:(nlia) ltac:(nlia) HrefOut)
              as [I1 [I2 [I3 [I4 [I5 I6]]]]].
            split; [exact I1 | split; [exact I2 | split; [exact I3 |
            split; [eapply GoodS_mono; [| |exact I4]; nlia |
            split; [eapply GoodS_mono; [| |exact I5]; nlia | intro Hn; apply I6, Hn]]]]].
          - rewrite coalBr_shift.
            destruct (pushBrROpt_shift base fc0 (lo + 1) hi 2 0 (kl - 1) _ (GoodS_coalBr _ _ 2 0 0 _ Hp1G) ltac:(nlia) ltac:(nlia)) as [Hp2 Hp2G].
            rewrite Hp2, coalBr_shift.
            set (R' := coalBr 0 0 0 (pushBrROpt 2 0 (kl - 1) (coalBr 2 0 0 (pushBrR 2 3 0 Rr)))).
            assert (HR'ok : StackOK R') by (apply coalBr_ok, pushBrROpt_ok, coalBr_ok, pushBrR_ok, HRok).
            assert (Hsm1 : AllSmall (lo + 1 + 1) Lt \/ AllSmall (lo + 1 + 1) R').
            { destruct Hsm as [HsL|HsR]; [left; eapply AllSmall_mono; [|exact HsL]; nlia | right; apply AllSmall_coalBr, AllSmall_pushBrROpt, AllSmall_coalBr, AllSmall_pushBrR; exact HsR]. }
            destruct (IH 0 R' (lo + 1 + 1) hi HR'ok (GoodS_mono lo (lo + 1 + 1) hi hi Lt ltac:(nlia) ltac:(nlia) HLt)
                        (GoodS_coalBr _ _ _ _ _ _ Hp2G) Hsm1 ltac:(nlia) ltac:(nlia) HrefOut)
              as [I1 [I2 [I3 [I4 [I5 I6]]]]].
            split; [exact I1 | split; [exact I2 | split; [exact I3 |
            split; [eapply GoodS_mono; [| |exact I4]; nlia |
            split; [eapply GoodS_mono; [| |exact I5]; nlia | intro Hn; apply I6, Hn]]]]]. }
        destruct (eq1 zl && eq4 al).
        { destruct R as [|zr ar kr Rr| | |]; try now sw2_stay HL HR.
          cbn [StackOK GoodS] in HRok, HR. cbn [shiftStack].
          destruct (eq0 zr && eq0 ar && eq0 kr); [|sw2_stay HL HR].
          destruct (pushBrR_shift base fc0 lo hi 2 3 kl Rr HR ltac:(nlia) ltac:(nlia)) as [Hp1 Hp1G].
          rewrite Hp1, coalBr_shift.
          set (R' := coalBr 0 0 0 (pushBrR 2 3 kl Rr)).
          assert (HR'ok : StackOK R') by (apply coalBr_ok, pushBrR_ok, HRok).
          assert (Hsm1 : AllSmall (lo + 1) Lt \/ AllSmall (lo + 1) R').
          { destruct Hsm as [HsL|HsR]; [left; eapply AllSmall_mono; [|exact HsL]; nlia | right; apply AllSmall_coalBr, AllSmall_pushBrR; exact HsR]. }
          destruct (IH 1 R' (lo + 1) hi HR'ok (GoodS_mono lo (lo + 1) hi hi Lt ltac:(nlia) ltac:(nlia) HLt)
                      (GoodS_coalBr _ _ _ _ _ _ Hp1G) Hsm1 ltac:(nlia) ltac:(nlia) HrefOut)
            as [I1 [I2 [I3 [I4 [I5 I6]]]]].
          split; [exact I1 | split; [exact I2 | split; [exact I3 |
          split; [eapply GoodS_mono; [| |exact I4]; nlia |
          split; [eapply GoodS_mono; [| |exact I5]; nlia | intro Hn; apply I6, Hn]]]]]. }
        destruct (eq1 zl && eq7 al && eq0 kl).
        { destruct R as [|zr ar kr Rr| | |]; try now sw2_stay HL HR.
          cbn [StackOK GoodS] in HRok, HR. cbn [shiftStack].
          destruct (eq0 zr && eq0 ar && eq0 kr); [|sw2_stay HL HR].
          destruct (pushBrR_shift base fc0 lo hi 2 3 0 Rr HR ltac:(nlia) ltac:(nlia)) as [Hp1 Hp1G].
          rewrite Hp1, coalBr_shift.
          set (R' := coalBr 0 0 0 (pushBrR 2 3 0 Rr)).
          assert (HR'ok : StackOK R') by (apply coalBr_ok, pushBrR_ok, HRok).
          assert (Hsm1 : AllSmall (lo + 1) Lt \/ AllSmall (lo + 1) R').
          { destruct Hsm as [HsL|HsR]; [left; eapply AllSmall_mono; [|exact HsL]; nlia | right; apply AllSmall_coalBr, AllSmall_pushBrR; exact HsR]. }
          destruct (IH 2 R' (lo + 1) hi HR'ok (GoodS_mono lo (lo + 1) hi hi Lt ltac:(nlia) ltac:(nlia) HLt)
                      (GoodS_coalBr _ _ _ _ _ _ Hp1G) Hsm1 ltac:(nlia) ltac:(nlia) HrefOut)
            as [I1 [I2 [I3 [I4 [I5 I6]]]]].
          split; [exact I1 | split; [exact I2 | split; [exact I3 |
          split; [eapply GoodS_mono; [| |exact I4]; nlia |
          split; [eapply GoodS_mono; [| |exact I5]; nlia | intro Hn; apply I6, Hn]]]]]. }
        destruct (eq4 zl && (eq1 al || eq4 al || eq7 al) && eq0 kl); [|sw2_stay HL HR].
        assert (HpopStop : forall s lo' hi', StackOK s -> GoodS lo' hi' s -> lo' < 500 -> 501 <= hi' ->
          match popBr1 s with PopEmpty => True | PopOk z _ _ => eq2 z = false end ->
          match popBr1 (shiftStack base fc0 s) with PopEmpty => True | PopOk z _ _ => eq2 z = false end).
        { intros s lo' hi' Hsok Hs Hlo' Hhi' Hst.
          destruct s as [| | | |fcs];
            try (destruct (popBr1_shift base fc0 Hfc0 Hc0 Ha0 Hr0 lo' hi' _ Hsok Hs Hlo' Hhi'
                             (fun _ H => ltac:(discriminate H))) as [Hps _];
                 rewrite Hps; destruct (popBr1 _); exact Hst).
          cbn [shiftStack]. destruct (popBr1 (SFCR (shiftFC fc0 fcs))) as [|z' a' t'] eqn:Hp'; [exact I|].
          exact (hnot2_popBr1_fcR _ _ _ _ Hp'). }
        destruct R as [|z0 a0 k0 Rtl0| | |]; try now sw2_stay HL HR.
        cbn [StackOK GoodS] in HRok, HR. cbn [shiftStack].
        destruct (eq0 z0 && eq0 a0 && eq0 k0); [|sw2_stay HL HR].
        destruct (popBr1 Rtl0) as [|z1 a1 Rtl1] eqn:Hp1.
        { destruct (popBr1_shift base fc0 Hfc0 Hc0 Ha0 Hr0 lo hi Rtl0 HRok HR ltac:(nlia) ltac:(nlia)
                      (fun fc Hfc => False_rect _ (popBr1_fcR_ne_empty fc (eq_trans (f_equal popBr1 (eq_sym Hfc)) Hp1))))
            as [Hps1 _].
          rewrite Hps1, Hp1. sw2_stay HL HR. }
        assert (HRtl1ok : StackOK Rtl1) by (eapply popBr1_ok_eq; [exact HRok | exact Hp1]).
        destruct (eq2 z1 && eq0 a1) eqn:Hc1.
        { assert (Hnefc1 : forall fc1, Rtl0 = SFCR fc1 -> deepRefFC fc1 = true).
          { intros fc1 Hfc1. exfalso. rewrite Hfc1 in Hp1.
            pose proof (hnot2_popBr1_fcR fc1 z1 a1 Rtl1 Hp1) as Hn2.
            apply andb_true_iff in Hc1 as [Hz1 _]. rewrite Hz1 in Hn2. discriminate. }
          destruct (popBr1_shift base fc0 Hfc0 Hc0 Ha0 Hr0 lo hi Rtl0 HRok HR ltac:(nlia) ltac:(nlia) Hnefc1) as [Hps11 Hps12].
          rewrite Hps11, Hp1. cbn [shiftPop]. rewrite Hc1.
          pose proof (Hps12 z1 a1 Rtl1 Hp1) as Hgt1.
          destruct (popBr1 Rtl1) as [|z2 a2 Rr] eqn:Hp2.
          - destruct (popBr1_shift base fc0 Hfc0 Hc0 Ha0 Hr0 lo (hi - 1) Rtl1 HRtl1ok Hgt1 ltac:(nlia) ltac:(nlia)
                        (fun fc Hfc => False_rect _ (popBr1_fcR_ne_empty fc (eq_trans (f_equal popBr1 (eq_sym Hfc)) Hp2))))
              as [Hps21 _].
            rewrite Hps21, Hp2. sw2_stay HL HR.
          - destruct (eq2 z2) eqn:Hz2.
            + assert (HRrok : StackOK Rr) by (eapply popBr1_ok_eq; [exact HRtl1ok | exact Hp2]).
              pose proof (HasRefEnd_sweepAL258 Lt _ _ HrefOut) as H1ref.
              apply HasRefEnd_coalBr, HasRefEnd_coalBr, HasRefEnd_coalBr, HasRefEnd_coalBr in H1ref.
              destruct (HasRefEnd_popBr1 Rtl1 z2 a2 Rr Hp2 H1ref) as [_ Hdeep2].
              destruct (popBr1_shift base fc0 Hfc0 Hc0 Ha0 Hr0 lo (hi - 1) Rtl1 HRtl1ok Hgt1 ltac:(nlia) ltac:(nlia) Hdeep2) as [Hps21 Hps22].
              rewrite Hps21, Hp2. cbn [shiftPop]. rewrite Hz2, !coalBr_shift.
              pose proof (Hps22 z2 a2 Rr Hp2) as Hgt2.
              set (R_out := coalBr 0 0 0 (coalBr 2 8 0 (coalBr 0 2 0 (coalBr 0 a2 0 Rr)))).
              assert (HRoutOk : StackOK R_out) by (apply coalBr_ok, coalBr_ok, coalBr_ok, coalBr_ok, HRrok).
              assert (HRout : GoodS lo (hi - 2) R_out)
                by (apply GoodS_coalBr, GoodS_coalBr, GoodS_coalBr, GoodS_coalBr; eapply GoodS_mono; [| |exact Hgt2]; nlia).
              assert (Hsm1 : AllSmall lo Lt \/ AllSmall lo R_out).
              { destruct Hsm as [HsL|HsR]; [left; exact HsL|].
                cbn [AllSmall] in HsR.
                right. apply AllSmall_coalBr, AllSmall_coalBr, AllSmall_coalBr, AllSmall_coalBr.
                eapply AllSmall_popBr1; [eapply AllSmall_popBr1; [exact HsR | exact Hp1] | exact Hp2]. }
              destruct (IH (if eq1 al then 0 else if eq4 al then 1 else 2) R_out lo (hi - 2) HRoutOk
                          (GoodS_mono lo lo hi (hi - 2) Lt ltac:(nlia) ltac:(nlia) HLt) HRout Hsm1 ltac:(nlia) ltac:(nlia) HrefOut)
                as [I1 [I2 [I3 [I4 [I5 I6]]]]].
              split; [exact I1 | split; [exact I2 | split; [exact I3 |
              split; [eapply GoodS_mono; [| |exact I4]; nlia |
              split; [eapply GoodS_mono; [| |exact I5]; nlia | intro Hn; apply I6, Hn]]]]].
            + pose proof (HpopStop Rtl1 lo (hi - 1) HRtl1ok Hgt1 ltac:(nlia) ltac:(nlia)
                            ltac:(rewrite Hp2; exact Hz2)) as Hs2.
              destruct (popBr1 (shiftStack base fc0 Rtl1)) as [|z2' a2' Rr'] eqn:Hp2'; [sw2_stay HL HR|].
              rewrite Hs2. sw2_stay HL HR. }
        destruct (eq2 z1 && eq3 a1) eqn:Hc1b.
        { assert (Hnefc1 : forall fc1, Rtl0 = SFCR fc1 -> deepRefFC fc1 = true).
          { intros fc1 Hfc1. exfalso. rewrite Hfc1 in Hp1.
            pose proof (hnot2_popBr1_fcR fc1 z1 a1 Rtl1 Hp1) as Hn2.
            apply andb_true_iff in Hc1b as [Hz1 _]. rewrite Hz1 in Hn2. discriminate. }
          destruct (popBr1_shift base fc0 Hfc0 Hc0 Ha0 Hr0 lo hi Rtl0 HRok HR ltac:(nlia) ltac:(nlia) Hnefc1) as [Hps11 Hps12].
          rewrite Hps11, Hp1. cbn [shiftPop]. rewrite Hc1, Hc1b.
          pose proof (Hps12 z1 a1 Rtl1 Hp1) as Hgt1.
          destruct (popBr1 Rtl1) as [|z2 a2 Rtl2] eqn:Hp2.
          - destruct (popBr1_shift base fc0 Hfc0 Hc0 Ha0 Hr0 lo (hi - 1) Rtl1 HRtl1ok Hgt1 ltac:(nlia) ltac:(nlia)
                        (fun fc Hfc => False_rect _ (popBr1_fcR_ne_empty fc (eq_trans (f_equal popBr1 (eq_sym Hfc)) Hp2))))
              as [Hps21 _].
            rewrite Hps21, Hp2. sw2_stay HL HR.
          - assert (HRtl2ok : StackOK Rtl2) by (eapply popBr1_ok_eq; [exact HRtl1ok | exact Hp2]).
            destruct (eq2 z2 && eq0 a2) eqn:Hc2.
            + assert (Hnefc2 : forall fc2, Rtl1 = SFCR fc2 -> deepRefFC fc2 = true).
              { intros fc2 Hfc2. exfalso. rewrite Hfc2 in Hp2.
                pose proof (hnot2_popBr1_fcR fc2 z2 a2 Rtl2 Hp2) as Hn2.
                apply andb_true_iff in Hc2 as [Hz2 _]. rewrite Hz2 in Hn2. discriminate. }
              destruct (popBr1_shift base fc0 Hfc0 Hc0 Ha0 Hr0 lo (hi - 1) Rtl1 HRtl1ok Hgt1 ltac:(nlia) ltac:(nlia) Hnefc2) as [Hps21 Hps22].
              rewrite Hps21, Hp2. cbn [shiftPop]. rewrite Hc2.
              pose proof (Hps22 z2 a2 Rtl2 Hp2) as Hgt2.
              destruct (popBr1 Rtl2) as [|z3 a3 Rr] eqn:Hp3.
              * destruct (popBr1_shift base fc0 Hfc0 Hc0 Ha0 Hr0 lo (hi - 1 - 1) Rtl2 HRtl2ok Hgt2 ltac:(nlia) ltac:(nlia)
                            (fun fc Hfc => False_rect _ (popBr1_fcR_ne_empty fc (eq_trans (f_equal popBr1 (eq_sym Hfc)) Hp3))))
                  as [Hps31 _].
                rewrite Hps31, Hp3. sw2_stay HL HR.
              * destruct (eq2 z3) eqn:Hz3.
                -- assert (HRrok : StackOK Rr) by (eapply popBr1_ok_eq; [exact HRtl2ok | exact Hp3]).
                   pose proof (HasRefEnd_sweepAL258 Lt _ _ HrefOut) as H1ref.
                   apply HasRefEnd_coalBr, HasRefEnd_coalBr, HasRefEnd_pushBrR, HasRefEnd_coalBr, HasRefEnd_coalBr in H1ref.
                   destruct (HasRefEnd_popBr1 Rtl2 z3 a3 Rr Hp3 H1ref) as [_ Hdeep3].
                   destruct (popBr1_shift base fc0 Hfc0 Hc0 Ha0 Hr0 lo (hi - 1 - 1) Rtl2 HRtl2ok Hgt2 ltac:(nlia) ltac:(nlia) Hdeep3) as [Hps31 Hps32].
                   rewrite Hps31, Hp3. cbn [shiftPop]. rewrite Hz3, !coalBr_shift.
                   pose proof (Hps32 z3 a3 Rr Hp3) as Hgt3.
                   destruct (pushBrR_shift base fc0 lo (hi - 1 - 1 - 1) 0 5 0 _
                               (GoodS_coalBr _ _ 0 2 0 _ (GoodS_coalBr _ _ 0 a3 0 _ Hgt3)) ltac:(nlia) ltac:(nlia)) as [HpR HpRG].
                   rewrite HpR, !coalBr_shift.
                   set (R_out := coalBr 0 0 0 (coalBr 2 8 0 (pushBrR 0 5 0 (coalBr 0 2 0 (coalBr 0 a3 0 Rr))))).
                   assert (HRoutOk : StackOK R_out) by (apply coalBr_ok, coalBr_ok, pushBrR_ok, coalBr_ok, coalBr_ok, HRrok).
                   assert (HRout : GoodS (lo + 1) (hi - 3) R_out)
                     by (apply GoodS_coalBr, GoodS_coalBr; eapply GoodS_mono; [| |exact HpRG]; nlia).
                   assert (Hsm1 : AllSmall (lo + 1) Lt \/ AllSmall (lo + 1) R_out).
                   { destruct Hsm as [HsL|HsR]; [left; eapply AllSmall_mono; [|exact HsL]; nlia|].
                     cbn [AllSmall] in HsR.
                     right. apply AllSmall_coalBr, AllSmall_coalBr, AllSmall_pushBrR, AllSmall_coalBr, AllSmall_coalBr.
                     eapply AllSmall_popBr1; [eapply AllSmall_popBr1; [eapply AllSmall_popBr1; [exact HsR | exact Hp1] | exact Hp2] | exact Hp3]. }
                   destruct (IH (if eq1 al then 0 else if eq4 al then 1 else 2) R_out (lo + 1) (hi - 3) HRoutOk
                               (GoodS_mono lo (lo + 1) hi (hi - 3) Lt ltac:(nlia) ltac:(nlia) HLt) HRout Hsm1 ltac:(nlia) ltac:(nlia) HrefOut)
                     as [I1 [I2 [I3 [I4 [I5 I6]]]]].
                   split; [exact I1 | split; [exact I2 | split; [exact I3 |
                   split; [eapply GoodS_mono; [| |exact I4]; nlia |
                   split; [eapply GoodS_mono; [| |exact I5]; nlia | intro Hn; apply I6, Hn]]]]].
                -- pose proof (HpopStop Rtl2 lo (hi - 1 - 1) HRtl2ok Hgt2 ltac:(nlia) ltac:(nlia)
                                 ltac:(rewrite Hp3; exact Hz3)) as Hs3.
                   destruct (popBr1 (shiftStack base fc0 Rtl2)) as [|z3' a3' Rr'] eqn:Hp3'; [sw2_stay HL HR|].
                   rewrite Hs3. sw2_stay HL HR.
            + destruct Rtl1 as [| | | |fc2];
                try (destruct (popBr1_shift base fc0 Hfc0 Hc0 Ha0 Hr0 lo (hi - 1) _ HRtl1ok Hgt1 ltac:(nlia) ltac:(nlia)
                                 (fun _ H => ltac:(discriminate H))) as [Hps2 _];
                     rewrite Hps2, Hp2; cbn [shiftPop]; rewrite Hc2; sw2_stay HL HR).
              cbn [shiftStack].
              destruct (popBr1 (SFCR (shiftFC fc0 fc2))) as [|z2' a2' t2'] eqn:Hp2'; [sw2_stay HL HR|].
              rewrite (hnot2_popBr1_fcR _ _ _ _ Hp2'). cbn [andb]. sw2_stay HL HR. }
        destruct Rtl0 as [| | | |fc1];
          try discriminate Hp1;
          try (destruct (popBr1_shift base fc0 Hfc0 Hc0 Ha0 Hr0 lo hi _ HRok HR ltac:(nlia) ltac:(nlia)
                           (fun _ H => ltac:(discriminate H))) as [Hps1 _];
               rewrite Hps1, Hp1; cbn [shiftPop]; rewrite Hc1, Hc1b; sw2_stay HL HR).
        cbn [shiftStack].
        destruct (popBr1 (SFCR (shiftFC fc0 fc1))) as [|z1' a1' t1'] eqn:Hp1'; [sw2_stay HL HR|].
        rewrite (hnot2_popBr1_fcR _ _ _ _ Hp1'). cbn [andb]. sw2_stay HL HR.
      * destruct (eq2 st); [|sw2_stay HL HR].
        (* st = 2 on SBr *)
        destruct (eq1 zl && eq1 al).
        { destruct R as [|zr0 ar0 kr0 [|zr1 ar1 kr1 Rt| | |]| | |]; try now sw2_stay HL HR.
          cbn [StackOK GoodS] in HRok, HR. cbn [shiftStack].
          destruct (eq0 zr0 && eq0 ar0 && eq0 kr0 && eq2 zr1 && eq0 ar1); [|sw2_stay HL HR].
          cbv zeta in HrefOut |- *. rewrite decTok_shift, !coalBr_shift.
          assert (HRb : GoodS lo hi (coalBr 2 6 0 (coalBr 2 0 0 (decTok 2 0 kr1 Rt))))
            by (apply GoodS_coalBr, GoodS_coalBr, GoodS_decTok, HR).
          assert (HRbok : StackOK (coalBr 2 6 0 (coalBr 2 0 0 (decTok 2 0 kr1 Rt))))
            by (apply coalBr_ok, coalBr_ok, decTok_ok, HRok).
          destruct (eq0 kl).
          - set (R' := coalBr 0 0 0 (coalBr 2 6 0 (coalBr 2 0 0 (decTok 2 0 kr1 Rt)))).
            assert (Hsm1 : AllSmall lo Lt \/ AllSmall lo R').
            { destruct Hsm as [HsL|HsR]; [left; exact HsL | right; apply AllSmall_coalBr, AllSmall_coalBr, AllSmall_coalBr, AllSmall_decTok; exact HsR]. }
            destruct (IH 0 R' lo hi (coalBr_ok _ _ _ _ HRbok) HLt (GoodS_coalBr _ _ _ _ _ _ HRb) Hsm1 ltac:(nlia) ltac:(nlia) HrefOut)
              as [I1 [I2 [I3 [I4 [I5 I6]]]]].
            split; [exact I1 | split; [exact I2 | split; [exact I3 |
            split; [eapply GoodS_mono; [| |exact I4]; nlia |
            split; [eapply GoodS_mono; [| |exact I5]; nlia | intro Hn; apply I6, Hn]]]]].
          - destruct (pushBrROpt_shift base fc0 lo hi 2 0 (kl - 1) _ (GoodS_coalBr _ _ 2 0 0 _ HRb) ltac:(nlia) ltac:(nlia)) as [Hp2 Hp2G].
            rewrite Hp2, coalBr_shift.
            set (R' := coalBr 0 0 0 (pushBrROpt 2 0 (kl - 1) (coalBr 2 0 0 (coalBr 2 6 0 (coalBr 2 0 0 (decTok 2 0 kr1 Rt)))))).
            assert (HR'ok : StackOK R') by (apply coalBr_ok, pushBrROpt_ok, coalBr_ok, HRbok).
            assert (Hsm1 : AllSmall (lo + 1) Lt \/ AllSmall (lo + 1) R').
            { destruct Hsm as [HsL|HsR]; [left; eapply AllSmall_mono; [|exact HsL]; nlia|].
              right. apply AllSmall_coalBr, AllSmall_pushBrROpt, AllSmall_coalBr, AllSmall_coalBr, AllSmall_coalBr, AllSmall_decTok; exact HsR. }
            destruct (IH 0 R' (lo + 1) hi HR'ok (GoodS_mono lo (lo + 1) hi hi Lt ltac:(nlia) ltac:(nlia) HLt)
                        (GoodS_coalBr _ _ _ _ _ _ Hp2G) Hsm1 ltac:(nlia) ltac:(nlia) HrefOut)
              as [I1 [I2 [I3 [I4 [I5 I6]]]]].
            split; [exact I1 | split; [exact I2 | split; [exact I3 |
            split; [eapply GoodS_mono; [| |exact I4]; nlia |
            split; [eapply GoodS_mono; [| |exact I5]; nlia | intro Hn; apply I6, Hn]]]]]. }
        destruct (eq1 zl && (eq4 al || eq7 al) && eq0 kl); [|sw2_stay HL HR].
        destruct R as [|zr0 ar0 kr0 [|zr1 ar1 kr1 Rt| | |]| | |]; try now sw2_stay HL HR.
        cbn [StackOK GoodS] in HRok, HR. cbn [shiftStack].
        destruct (eq0 zr0 && eq0 ar0 && eq0 kr0 && eq2 zr1 && eq0 ar1); [|sw2_stay HL HR].
        cbv zeta in HrefOut |- *. rewrite decTok_shift, !coalBr_shift.
        set (R' := coalBr 0 0 0 (coalBr 2 6 0 (coalBr 2 0 0 (decTok 2 0 kr1 Rt)))).
        assert (HR'ok : StackOK R') by (apply coalBr_ok, coalBr_ok, coalBr_ok, decTok_ok, HRok).
        assert (HR' : GoodS lo hi R') by (apply GoodS_coalBr, GoodS_coalBr, GoodS_coalBr, GoodS_decTok, HR).
        assert (Hsm1 : AllSmall lo Lt \/ AllSmall lo R').
        { destruct Hsm as [HsL|HsR]; [left; exact HsL | right; apply AllSmall_coalBr, AllSmall_coalBr, AllSmall_coalBr, AllSmall_decTok; exact HsR]. }
        destruct (IH (if eq4 al then 1 else 2) R' lo hi HR'ok HLt HR' Hsm1 ltac:(nlia) ltac:(nlia) HrefOut)
          as [I1 [I2 [I3 [I4 [I5 I6]]]]].
        split; [exact I1 | split; [exact I2 | split; [exact I3 |
        split; [eapply GoodS_mono; [| |exact I4]; nlia |
        split; [eapply GoodS_mono; [| |exact I5]; nlia | intro Hn; apply I6, Hn]]]]].
  - (* SWL km Lt *)
    assert (HL' : GoodS lo hi (SWL km Lt)) by exact HL.
    cbn [GoodS] in HL. destruct HL as [Hk HLt].
    destruct (eq0 st).
    + destruct (popBr1 R) as [|zr ar Rr] eqn:Hp.
      * destruct (popBr1_shift base fc0 Hfc0 Hc0 Ha0 Hr0 lo hi R HRok HR ltac:(nlia) ltac:(nlia)
                    (fun fc Hfc => False_rect _ (popBr1_fcR_ne_empty fc (eq_trans (f_equal popBr1 (eq_sym Hfc)) Hp))))
          as [Hps1 _].
        rewrite Hps1, Hp. sw2_stay HL' HR.
      * assert (HRrok : StackOK Rr) by (eapply popBr1_ok_eq; [exact HRok | exact Hp]).
        assert (HRrRef : HasRefEnd Rr).
        { destruct (eq0 km); apply HasRefEnd_sweepAL258 in HrefOut;
            [apply HasRefEnd_coalBr, HasRefEnd_coalBr, HasRefEnd_coalBr, HasRefEnd_coalBr, HasRefEnd_coalBr in HrefOut; exact HrefOut
            |apply HasRefEnd_coalBr, HasRefEnd_coalBr, HasRefEnd_coalBr, HasRefEnd_coalBr,
                   HasRefEnd_pushWROpt, HasRefEnd_pushBrR,
                   HasRefEnd_coalBr, HasRefEnd_coalBr, HasRefEnd_coalBr, HasRefEnd_coalBr in HrefOut; exact HrefOut]. }
        destruct (HasRefEnd_popBr1 R zr ar Rr Hp HRrRef) as [_ Hdeep].
        destruct (popBr1_shift base fc0 Hfc0 Hc0 Ha0 Hr0 lo hi R HRok HR ltac:(nlia) ltac:(nlia) Hdeep) as [Hps1 Hps2].
        pose proof (Hps2 zr ar Rr Hp) as HgtR.
        rewrite Hps1, Hp. cbn [shiftPop].
        destruct Hk as [Hklo | [Hkhi Hwt]].
        -- rewrite shiftK_of_lt by nlia.
           assert (Hlt500 : (km <? 500) = true) by (apply N.ltb_lt; nlia).
           rewrite Hlt500 in Hlo |- *.
           destruct (eq0_spec km) as [->|Hkm0].
           ++ rewrite !coalBr_shift.
              set (R1 := coalBr 0 0 0 (coalBr 2 0 1 (coalBr 2 5 0 (coalBr 0 0 0 (coalBr (zr + 2) ar 0 Rr))))).
              assert (HR1ok : StackOK R1) by (repeat apply coalBr_ok; exact HRrok).
              assert (HR1 : GoodS lo (hi - 1) R1) by (repeat apply GoodS_coalBr; exact HgtR).
              assert (Hsm1 : AllSmall lo Lt \/ AllSmall lo R1).
              { destruct Hsm as [HsL|HsR]; [left; exact (proj2 HsL) | right; repeat apply AllSmall_coalBr; eapply AllSmall_popBr1; [exact HsR | exact Hp]]. }
              destruct (IH 1 R1 lo (hi - 1) HR1ok (GoodS_mono lo lo hi (hi - 1) Lt ltac:(nlia) ltac:(nlia) HLt) HR1 Hsm1 ltac:(nlia) ltac:(nlia) HrefOut)
                as [I1 [I2 [I3 [I4 [I5 I6]]]]].
              split; [exact I1 | split; [exact I2 | split; [exact I3 |
              split; [eapply GoodS_mono; [| |exact I4]; nlia |
              split; [eapply GoodS_mono; [| |exact I5]; nlia | intro Hn; apply I6, Hn]]]]].
           ++ cbv zeta in HrefOut |- *. rewrite !coalBr_shift.
              set (R1t := coalBr 2 0 1 (coalBr 2 5 0 (coalBr 0 0 0 (coalBr (zr + 2) ar 0 Rr)))).
              assert (HR1tok : StackOK R1t) by (repeat apply coalBr_ok; exact HRrok).
              assert (HR1t : GoodS lo (hi - 1) R1t) by (repeat apply GoodS_coalBr; exact HgtR).
              destruct (pushBrR_shift base fc0 lo (hi - 1) 2 3 0 R1t HR1t ltac:(nlia) ltac:(nlia)) as [HR2 HR2G].
              rewrite HR2. set (R2t := pushBrR 2 3 0 R1t).
              assert (HR3 : pushWROpt (km - 1) (shiftStack base fc0 R2t) = shiftStack base fc0 (pushWROpt (km - 1) R2t) /\
                            GoodS (lo + 1 + (km - 1)) (hi - 1) (pushWROpt (km - 1) R2t)).
              { unfold pushWROpt. destruct (eq0_spec (km - 1)) as [Hk1|Hk1].
                - split; [reflexivity | eapply GoodS_mono; [| |exact HR2G]; nlia].
                - destruct (pushWR_shift base fc0 (lo + 1) (hi - 1) (km - 1 - 1) R2t HR2G ltac:(nlia) ltac:(nlia)) as [Hw1 Hw2].
                  split; [exact Hw1 | eapply GoodS_mono; [| |exact Hw2]; nlia]. }
              destruct HR3 as [HR3eq HR3G]. rewrite HR3eq, !coalBr_shift.
              set (R4t := coalBr 0 0 0 (coalBr 2 0 1 (coalBr 2 5 0 (coalBr 0 0 0 (pushWROpt (km - 1) R2t))))).
              assert (HR4ok : StackOK R4t) by (repeat apply coalBr_ok; apply pushWROpt_ok, pushBrR_ok, HR1tok).
              assert (HR4 : GoodS (lo + 1 + (km - 1)) (hi - 1) R4t) by (repeat apply GoodS_coalBr; exact HR3G).
              assert (Hsm1 : AllSmall (lo + 1 + (km - 1)) Lt \/ AllSmall (lo + 1 + (km - 1)) R4t).
              { destruct Hsm as [HsL|HsR]; [left; eapply AllSmall_mono; [|exact (proj2 HsL)]; nlia|].
                right. repeat apply AllSmall_coalBr. apply AllSmall_pushWROpt, AllSmall_pushBrR.
                repeat apply AllSmall_coalBr. eapply AllSmall_popBr1; [exact HsR | exact Hp]. }
              destruct (IH 1 R4t (lo + 1 + (km - 1)) (hi - 1) HR4ok
                          (GoodS_mono lo (lo + 1 + (km - 1)) hi (hi - 1) Lt ltac:(nlia) ltac:(nlia) HLt) HR4 Hsm1 ltac:(nlia) ltac:(nlia) HrefOut)
                as [I1 [I2 [I3 [I4 [I5 I6]]]]].
              split; [exact I1 | split; [exact I2 | split; [exact I3 |
              split; [eapply GoodS_mono; [| |exact I4]; nlia |
              split; [eapply GoodS_mono; [| |exact I5]; nlia | intro Hn; apply I6, Hn]]]]].
        -- assert (HRsmall : AllSmall lo R)
             by (destruct Hsm as [[Hkm _]|HsR]; [nlia | exact HsR]).
           pose proof (AllSmall_of_isWallTail Lt Hwt) as HLtsmall.
           assert (Hge500 : (km <? 500) = false) by (apply N.ltb_ge; nlia).
           rewrite Hge500 in Hlo |- *.
           rewrite shiftK_of_ge by nlia.
           destruct (eq0_spec (km + base)) as [H0|H0]; [nlia|].
           destruct (eq0_spec km) as [H1|H1]; [nlia|].
           cbv zeta in HrefOut |- *. rewrite !coalBr_shift.
           set (R1b := coalBr 2 0 1 (coalBr 2 5 0 (coalBr 0 0 0 (coalBr (zr + 2) ar 0 Rr)))).
           assert (HR1bok : StackOK R1b) by (repeat apply coalBr_ok; exact HRrok).
           assert (HR1b : GoodS lo (hi - 1) R1b) by (repeat apply GoodS_coalBr; exact HgtR).
           assert (HR1bsm : AllSmall lo R1b)
             by (repeat apply AllSmall_coalBr; eapply AllSmall_popBr1; [exact HRsmall | exact Hp]).
           destruct (pushBrR_shift base fc0 lo (hi - 1) 2 3 0 R1b HR1b ltac:(nlia) ltac:(nlia)) as [HR2 HR2G].
           pose proof (AllSmall_pushBrR lo 2 3 0 R1b HR1bsm) as HR2sm.
           rewrite HR2.
           replace (km + base - 1) with ((km - 1) + base) by nlia.
           destruct (pushWROpt_shift_big base fc0 (lo + 1) (hi - 1) (km - 1) _ HR2sm ltac:(nlia) ltac:(nlia) ltac:(nlia)) as [HR3 HR3G].
           rewrite HR3, !coalBr_shift.
           set (R4b := coalBr 0 0 0 (coalBr 2 0 1 (coalBr 2 5 0 (coalBr 0 0 0 (pushWROpt (km - 1) (pushBrR 2 3 0 R1b)))))).
           assert (HR4ok : StackOK R4b) by (repeat apply coalBr_ok; apply pushWROpt_ok, pushBrR_ok, HR1bok).
           assert (HR4 : GoodS (lo + 1) (hi - 2) R4b)
             by (repeat apply GoodS_coalBr; eapply GoodS_mono; [| |exact HR3G]; nlia).
           destruct (IH 1 R4b (lo + 1) (hi - 2) HR4ok
                       (GoodS_mono lo (lo + 1) hi (hi - 2) Lt ltac:(nlia) ltac:(nlia) HLt) HR4
                       (or_introl (AllSmall_mono 0 (lo + 1) Lt ltac:(nlia) HLtsmall)) ltac:(nlia) ltac:(nlia) HrefOut)
             as [I1 [I2 [I3 [I4 [I5 I6]]]]].
           split; [exact I1 | split; [exact I2 | split; [exact I3 |
           split; [eapply GoodS_mono; [| |exact I4]; nlia |
           split; [eapply GoodS_mono; [| |exact I5]; nlia | intro Hn; apply I6, Hn]]]]].
    + destruct (eq1 st); [|sw2_stay HL' HR].
      destruct R as [|zr ar kr Rrest| | |]; try now sw2_stay HL' HR.
      cbn [StackOK GoodS] in HRok, HR. cbn [shiftStack].
      destruct (eq0 zr && eq0 ar); [|sw2_stay HL' HR].
      cbv zeta in HrefOut |- *. rewrite decTok_shift.
      assert (HR0ok : StackOK (decTok 0 0 kr Rrest)) by (apply decTok_ok, HRok).
      assert (HR0 : GoodS lo hi (decTok 0 0 kr Rrest)) by (apply GoodS_decTok, HR).
      destruct (pushBrR_shift base fc0 lo hi 2 3 0 _ HR0 ltac:(destruct (km <? 500); nlia) ltac:(nlia)) as [HR1 HR1G].
      rewrite HR1. set (R1s := pushBrR 2 3 0 (decTok 0 0 kr Rrest)).
      destruct Hk as [Hklo | [Hkhi Hwt]].
      * rewrite shiftK_of_lt by nlia.
        assert (Hlt500 : (km <? 500) = true) by (apply N.ltb_lt; nlia).
        rewrite Hlt500 in Hlo |- *.
        assert (HR2 : pushWROpt km (shiftStack base fc0 R1s) = shiftStack base fc0 (pushWROpt km R1s) /\
                      GoodS (lo + 1 + km) hi (pushWROpt km R1s)).
        { unfold pushWROpt. destruct (eq0_spec km) as [->|Hkm0].
          - split; [reflexivity | eapply GoodS_mono; [| |exact HR1G]; nlia].
          - destruct (pushWR_shift base fc0 (lo + 1) hi (km - 1) R1s HR1G ltac:(nlia) ltac:(nlia)) as [Hw1 Hw2].
            split; [exact Hw1 | eapply GoodS_mono; [| |exact Hw2]; nlia]. }
        destruct HR2 as [HR2eq HR2G]. rewrite HR2eq, !coalBr_shift.
        set (R3s := coalBr 0 0 0 (coalBr 2 0 1 (coalBr 2 5 0 (coalBr 0 0 0 (pushWROpt km R1s))))).
        assert (HR3ok : StackOK R3s) by (repeat apply coalBr_ok; apply pushWROpt_ok, pushBrR_ok, HR0ok).
        assert (HR3 : GoodS (lo + 1 + km) hi R3s) by (repeat apply GoodS_coalBr; exact HR2G).
        assert (Hsm1 : AllSmall (lo + 1 + km) Lt \/ AllSmall (lo + 1 + km) R3s).
        { destruct Hsm as [HsL|HsR]; [left; eapply AllSmall_mono; [|exact (proj2 HsL)]; nlia|].
          right. repeat apply AllSmall_coalBr. apply AllSmall_pushWROpt, AllSmall_pushBrR, AllSmall_decTok; exact HsR. }
        destruct (IH 1 R3s (lo + 1 + km) hi HR3ok
                    (GoodS_mono lo (lo + 1 + km) hi hi Lt ltac:(nlia) ltac:(nlia) HLt) HR3 Hsm1 ltac:(nlia) ltac:(nlia) HrefOut)
          as [I1 [I2 [I3 [I4 [I5 I6]]]]].
        split; [exact I1 | split; [exact I2 | split; [exact I3 |
        split; [eapply GoodS_mono; [| |exact I4]; nlia |
        split; [eapply GoodS_mono; [| |exact I5]; nlia | intro Hn; apply I6, Hn]]]]].
      * assert (HRsmall : AllSmall lo (SBr zr ar kr Rrest))
          by (destruct Hsm as [[Hkm _]|HsR]; [nlia | exact HsR]).
        pose proof (AllSmall_of_isWallTail Lt Hwt) as HLtsmall.
        assert (Hge500 : (km <? 500) = false) by (apply N.ltb_ge; nlia).
        rewrite Hge500 in Hlo |- *.
        rewrite shiftK_of_ge by nlia.
        assert (HR1sm : AllSmall (lo + 1) R1s) by (apply AllSmall_pushBrR, AllSmall_decTok; exact HRsmall).
        destruct (pushWROpt_shift_big base fc0 (lo + 1) hi km R1s HR1sm ltac:(nlia) Hkhi ltac:(nlia)) as [HR2 HR2G].
        rewrite HR2, !coalBr_shift.
        set (R3b := coalBr 0 0 0 (coalBr 2 0 1 (coalBr 2 5 0 (coalBr 0 0 0 (pushWROpt km R1s))))).
        assert (HR3ok : StackOK R3b) by (repeat apply coalBr_ok; apply pushWROpt_ok, pushBrR_ok, HR0ok).
        assert (HR3 : GoodS (lo + 1) (hi - 1) R3b) by (repeat apply GoodS_coalBr; exact HR2G).
        destruct (IH 1 R3b (lo + 1) (hi - 1) HR3ok
                    (GoodS_mono lo (lo + 1) hi (hi - 1) Lt ltac:(nlia) ltac:(nlia) HLt) HR3
                    (or_introl (AllSmall_mono 0 (lo + 1) Lt ltac:(nlia) HLtsmall)) ltac:(nlia) ltac:(nlia) HrefOut)
          as [I1 [I2 [I3 [I4 [I5 I6]]]]].
        split; [exact I1 | split; [exact I2 | split; [exact I3 |
        split; [eapply GoodS_mono; [| |exact I4]; nlia |
        split; [eapply GoodS_mono; [| |exact I5]; nlia | intro Hn; apply I6, Hn]]]]].
Qed.

Lemma HasRefEnd_stepMicroAL l1 L R :
  HasRefEndOut (stepMicroAL l1 L R) -> HasRefEnd R.
Proof.
  intro H. unfold stepMicroAL in H.
  destruct (eq0 l1).
  - destruct (match popBr1 L with PopEmpty => (0, SNil) | PopOk zl al Ltl => if eq0 zl then (al + 1, Ltl) else (0, pushBrL (zl - 1) al 0 Ltl) end) as [p1 L'].
    destruct (popBr1 R) as [|zr ar Rt] eqn:H1; [contradiction|].
    destruct (eq0 zr); cbn [negb] in H.
    + destruct (eq0 ar); cbn [negb] in H; [|exact (proj1 (HasRefEnd_popBr1 R zr ar Rt H1 H))].
      destruct (popBr1 Rt) as [|zr2 ar2 Rt2] eqn:H2; [contradiction|].
      destruct (eq0 zr2);
        [exact (proj1 (HasRefEnd_popBr1 R zr ar Rt H1 (proj1 (HasRefEnd_popBr1 Rt zr2 ar2 Rt2 H2 H))))
        |apply HasRefEnd_pushBrR in H; exact (proj1 (HasRefEnd_popBr1 R zr ar Rt H1 (proj1 (HasRefEnd_popBr1 Rt zr2 ar2 Rt2 H2 H))))].
    + apply HasRefEnd_pushBrR in H. exact (proj1 (HasRefEnd_popBr1 R zr ar Rt H1 H)).
  - destruct (eq1 l1).
    + destruct (popBr1 L) as [|zl al Lt]; destruct (popBr1 R) as [|zr ar Rt] eqn:H2; try contradiction;
        apply HasRefEnd_pushBrR in H; exact (proj1 (HasRefEnd_popBr1 R zr ar Rt H2 H)).
    + destruct (eq2 l1).
      * cbv zeta in H. destruct (popBr1 R) as [|zr ar Rt] eqn:H2.
        -- exfalso. destruct (popBr1 L) as [|zl al Lt];
             [apply HasRefEnd_pushBrR in H; exact H
             |destruct (eq0 zl); [exact H | destruct (eq1 zl); apply HasRefEnd_pushBrR in H; exact H]].
        -- assert (Hrt : HasRefEnd Rt).
           { destruct (popBr1 L) as [|zl al Lt];
               [apply HasRefEnd_pushBrR, HasRefEnd_pushBrR in H; exact H
               |destruct (eq0 zl);
                 [apply HasRefEnd_pushBrR in H; exact H
                 |destruct (eq1 zl); apply HasRefEnd_pushBrR, HasRefEnd_pushBrR in H; exact H]]. }
           exact (proj1 (HasRefEnd_popBr1 R zr ar Rt H2 Hrt)).
      * cbv zeta in H. destruct (popBr1 R) as [|zr ar Rt] eqn:H2; [contradiction|].
        apply HasRefEnd_pushBrR in H. exact (proj1 (HasRefEnd_popBr1 R zr ar Rt H2 H)).
Qed.

Lemma stepMacroAL5_shift base fc0
    (Hfc0 : FChainOK fc0) (Hc0 : fcCOut fc0 = 141)
    (Ha0 : fcTopAr fc0 = 5) (Hr0 : fcTopRm1 fc0 = 7)
    lo hi L R
    (HRok : StackOK R) (HL : GoodS lo hi L) (HR : GoodS lo hi R)
    (Hsm : AllSmall lo L \/ AllSmall lo R)
    (Hlo : lo + al258Lo L + 4 < 500) (Hhi : 502 + 4 * stackLen L <= hi)
    (HLnf : NoFCR L) (HrefOut : HasRefEndOut (stepMacroAL5 L R)) :
  sameOutShape base fc0 (stepMacroAL5 L R)
    (stepMacroAL5 (shiftStack base fc0 L) (shiftStack base fc0 R)).
Proof.
  assert (HLok : StackOK L) by (apply StackOK_of_NoFCR, HLnf).
  unfold stepMacroAL5 in HrefOut |- *.
  pose proof (sweepAL258_ok L 1 R HLok HRok) as HswOk.
  destruct (sweepAL258 L 1 R) as [swSt swL swR] eqn:Hsw1.
  cbn [sw2_L sw2_R] in HswOk. destruct HswOk as [_ HswRok].
  assert (HRef : HasRefEnd (sweepAL258 L 1 R).(sw2_R))
    by (rewrite Hsw1; cbn [sw2_R]; eapply HasRefEnd_stepMicroAL, HrefOut).
  pose proof (sweepAL258_shift base fc0 Hfc0 Hc0 Ha0 Hr0 L 1 R lo hi HRok HL HR Hsm ltac:(nlia) ltac:(nlia) HRef) as Hsw.
  rewrite Hsw1 in Hsw.
  destruct (sweepAL258 (shiftStack base fc0 L) 1 (shiftStack base fc0 R)) as [swSt' swL' swR'] eqn:Hsw2.
  cbn [sw2_st sw2_L sw2_R] in Hsw. destruct Hsw as [-> [-> [-> [HswL [HswR HswNf]]]]].
  exact (stepMicroAL_shift base fc0 Hfc0 Hc0 Ha0 Hr0 (lo + al258Lo L) (hi - 4 * stackLen L)
           (if eq0 swSt then 2 else if eq1 swSt then 5 else 8) swL swR HswRok HswL HswR
           ltac:(nlia) ltac:(nlia) (HswNf HLnf) HrefOut).
Qed.

Lemma stepAL2Core_shift base fc0
    (Hfc0 : FChainOK fc0) (Hc0 : fcCOut fc0 = 141)
    (Ha0 : fcTopAr fc0 = 5) (Hr0 : fcTopRm1 fc0 = 7)
    lo hi L R
    (HRok : StackOK R) (HL : GoodS lo hi L) (HR : GoodS lo hi R)
    (Hsm : AllSmall lo L \/ AllSmall lo R)
    (Hlo : lo + al258Lo L + 4 < 500) (Hhi : 502 + 4 * stackLen L <= hi)
    (HLnf : NoFCR L) (HrefOut : HasRefEndOut (stepAL2Core L R)) :
  sameOutShape base fc0 (stepAL2Core L R)
    (stepAL2Core (shiftStack base fc0 L) (shiftStack base fc0 R)).
Proof.
  assert (HLok : StackOK L) by (apply StackOK_of_NoFCR, HLnf).
  unfold stepAL2Core in HrefOut |- *.
  pose proof (sweepAL258_ok L 0 R HLok HRok) as HswOk.
  destruct (sweepAL258 L 0 R) as [swSt swL swR] eqn:Hsw1.
  cbn [sw2_L sw2_R] in HswOk. destruct HswOk as [_ HswRok].
  assert (HRef : HasRefEnd (sweepAL258 L 0 R).(sw2_R))
    by (rewrite Hsw1; cbn [sw2_R]; eapply HasRefEnd_stepMicroAL, HrefOut).
  pose proof (sweepAL258_shift base fc0 Hfc0 Hc0 Ha0 Hr0 L 0 R lo hi HRok HL HR Hsm ltac:(nlia) ltac:(nlia) HRef) as Hsw.
  rewrite Hsw1 in Hsw.
  destruct (sweepAL258 (shiftStack base fc0 L) 0 (shiftStack base fc0 R)) as [swSt' swL' swR'] eqn:Hsw2.
  cbn [sw2_st sw2_L sw2_R] in Hsw. destruct Hsw as [-> [-> [-> [HswL [HswR HswNf]]]]].
  exact (stepMicroAL_shift base fc0 Hfc0 Hc0 Ha0 Hr0 (lo + al258Lo L) (hi - 4 * stackLen L)
           (if eq0 swSt then 2 else if eq1 swSt then 5 else 8) swL swR HswRok HswL HswR
           ltac:(nlia) ltac:(nlia) (HswNf HLnf) HrefOut).
Qed.

Lemma stepMacroAL8_shift base fc0
    (Hfc0 : FChainOK fc0) (Hc0 : fcCOut fc0 = 141)
    (Ha0 : fcTopAr fc0 = 5) (Hr0 : fcTopRm1 fc0 = 7)
    lo hi L R
    (HRok : StackOK R) (HL : GoodS lo hi L) (HR : GoodS lo hi R)
    (Hlo : lo + 4 < 500) (Hhi : 502 <= hi)
    (HLnf : NoFCR L) (HrefOut : HasRefEndOut (stepMacroAL8 L R)) :
  sameOutShape base fc0 (stepMacroAL8 L R)
    (stepMacroAL8 (shiftStack base fc0 L) (shiftStack base fc0 R)).
Proof.
  assert (HLok : StackOK L) by (apply StackOK_of_NoFCR, HLnf).
  destruct (popBr1_shift base fc0 Hfc0 Hc0 Ha0 Hr0 lo hi L HLok HL ltac:(nlia) ltac:(nlia)
              (fun fc Hfc => match eq_sym Hfc in _ = s return NoFCR s -> _ with eq_refl => fun H => False_rect _ H end HLnf))
    as [HpL1 _].
  unfold stepMacroAL8 in HrefOut |- *. rewrite HpL1.
  destruct (popBr1 L) as [|zl al Lt] eqn:H1;
    [exact (stepMicroAL_shift base fc0 Hfc0 Hc0 Ha0 Hr0 lo hi 8 L R HRok HL HR ltac:(nlia) Hhi HLnf HrefOut)|].
  cbn [shiftPop].
  destruct (eq1 zl && eq1 al);
    [|exact (stepMicroAL_shift base fc0 Hfc0 Hc0 Ha0 Hr0 lo hi 8 L R HRok HL HR ltac:(nlia) Hhi HLnf HrefOut)].
  destruct R as [|zr0 ar0 kr0 [|zr1 ar1 kr1 Rt| | |]| | |];
    try exact (stepMicroAL_shift base fc0 Hfc0 Hc0 Ha0 Hr0 lo hi 8 L _ HRok HL HR ltac:(nlia) Hhi HLnf HrefOut).
  cbn [shiftStack].
  destruct (eq0 zr0 && eq0 ar0 && eq0 kr0 && eq2 zr1 && eq0 ar1);
    [|exact (stepMicroAL_shift base fc0 Hfc0 Hc0 Ha0 Hr0 lo hi 8 L _ HRok HL HR ltac:(nlia) Hhi HLnf HrefOut)].
  unfold sameOutShape; cbn [outToBS shiftBS]. cbv zeta. rewrite decTok_shift.
  destruct (pushBrR_shift base fc0 lo hi 2 0 0 _ (GoodS_decTok lo hi 2 0 kr1 Rt HR) ltac:(nlia) ltac:(nlia)) as [H1' H1'G].
  destruct (pushBrR_shift base fc0 (lo + 1) hi 2 6 0 _ H1'G ltac:(nlia) ltac:(nlia)) as [H2' H2'G].
  destruct (pushBrR_shift base fc0 (lo + 1 + 1) hi 0 0 0 _ H2'G ltac:(nlia) ltac:(nlia)) as [H3' _].
  rewrite H1', H2', H3'. reflexivity.
Qed.

Lemma al258Lo_coalBr z a km s : al258Lo (coalBr z a km s) <= al258Lo s + 2.
Proof.
  destruct s; cbn [coalBr al258Lo]; try nlia.
  destruct ((z =? z0) && (a =? a0)); cbn [al258Lo]; nlia.
Qed.

Lemma al258Lo_pushWL km s : al258Lo (pushWL km s) <= al258Lo s + (km + 3).
Proof.
  destruct s as [| |k tl| |]; cbn [pushWL al258Lo];
    repeat match goal with |- context [?x <? 500] => destruct (N.ltb_spec0 x 500) end; nlia.
Qed.

Lemma al258Lo_foldWL s : al258Lo (foldWL s) <= al258Lo s.
Proof.
  destruct s as [|z0 a0 k0 [|z1 a1 k1 [|z2 a2 k2 [|z3 a3 rb ts| | |]| | |]| | |]| | |];
    cbn [foldWL]; try nlia.
  cbv zeta. destruct (_ && _); [|nlia].
  destruct (eq0 rb); destruct (eq0 (k0 - 1));
    [pose proof (al258Lo_pushWL 0 ts); cbn [al258Lo] in *; nlia
    |pose proof (al258Lo_pushWL 0 ts); cbn [al258Lo] in *; nlia
    |pose proof (al258Lo_pushWL 0 (SBr 1 4 (rb - 1) ts)); cbn [al258Lo] in *; nlia
    |pose proof (al258Lo_pushWL 0 (SBr 1 4 (rb - 1) ts)); cbn [al258Lo] in *; nlia].
Qed.

Lemma al258Lo_push11L n s : al258Lo (push11L n s) <= al258Lo s + 2.
Proof.
  unfold push11L, pushBrL. destruct (eq0 n); [nlia|].
  destruct (eq1 1 && eq1 1); [|apply al258Lo_coalBr].
  pose proof (al258Lo_foldWL (coalBr 1 1 (n - 1) s)).
  pose proof (al258Lo_coalBr 1 1 (n - 1) s). nlia.
Qed.

Lemma al258Lo_tagToStack tg s : al258Lo (tagToStack tg s) <= al258Lo s + 4.
Proof.
  destruct tg; cbn [tagToStack];
    try (match goal with |- al258Lo (coalBr ?z ?a 0 s) <= _ => pose proof (al258Lo_coalBr z a 0 s); nlia end).
  pose proof (al258Lo_coalBr 1 2 0 (coalBr 2 1 0 s)).
  pose proof (al258Lo_coalBr 2 1 0 s). nlia.
Qed.

Fixpoint rtAL258 (rt : RTape) : N :=
  match rt with
  | RWall km => if (km <? 500) then km + 12 else 12
  | RRaw _ s => al258Lo s + 2
  | RCons _ _ tl => rtAL258 tl + 6
  end.

Lemma al258Lo_rtapeToStack : forall rt, al258Lo (rtapeToStack rt) <= rtAL258 rt.
Proof.
  induction rt as [km|tg m tl IH|m s]; cbn [rtapeToStack rtAL258].
  - cbn [al258Lo wallTail]. destruct (km <? 500); nlia.
  - pose proof (al258Lo_push11L m (tagToStack tg (rtapeToStack tl))).
    pose proof (al258Lo_tagToStack tg (rtapeToStack tl)). nlia.
  - apply al258Lo_push11L.
Qed.

Lemma stackLen_tagToStack tg s : stackLen (tagToStack tg s) <= stackLen s + 2.
Proof.
  destruct tg; cbn [tagToStack];
    try (match goal with |- stackLen (coalBr ?z ?a 0 s) <= _ => pose proof (stackLen_coalBr z a 0 s); nlia end).
  pose proof (stackLen_coalBr 1 2 0 (coalBr 2 1 0 s)).
  pose proof (stackLen_coalBr 2 1 0 s). nlia.
Qed.

Lemma stackLen_rtapeToStack : forall rt, stackLen (rtapeToStack rt) <= 3 * rtLen rt + rtRawLen rt + 6.
Proof.
  induction rt as [km|tg m tl IH|m s]; cbn [rtapeToStack rtLen rtRawLen].
  - cbn [stackLen wallTail]. nlia.
  - pose proof (stackLen_push11L m (tagToStack tg (rtapeToStack tl))).
    pose proof (stackLen_tagToStack tg (rtapeToStack tl)). nlia.
  - pose proof (stackLen_push11L m s). nlia.
Qed.

Lemma stepRT_shift base fc0
    (Hfc0 : FChainOK fc0) (Hc0 : fcCOut fc0 = 141)
    (Ha0 : fcTopAr fc0 = 5) (Hr0 : fcTopRm1 fc0 = 7)
    lo hi fc tl (Hok : FChainOK fc) (Href : hasRefFC fc = true) (Hrt : GoodRT lo hi tl)
    (Hlo0 : lo + rtRawCap tl + rtLen tl < 500)
    (Hlo : canRipRT tl (MDS0 (fcCOut fc)) = true -> lo + rtOutBud tl < 495)
    (Hlo2 : lo + rtLen tl + 1 + rtAL258 tl + 4 < 500)
    (Hhi : 550 <= hi) (Hhi2 : 502 + 4 * (3 * rtLen tl + rtRawLen tl + 6) <= hi)
    (Hc : fcCOut fc + rtMSum tl + 4 * rtLen tl + 4 * rtRawLen tl < 950)
    (HrefOut : match stepRT fc tl with BSSegAL _ _ Rs => HasRefEnd Rs | _ => True end) :
  stepRT (shiftFC fc0 fc) (shiftRT base fc0 tl) = shiftBS base fc0 (stepRT fc tl).
Proof.
  destruct (shiftFC_props fc0 Hfc0 Hc0 Ha0 Hr0 fc Hok Href) as [_ [IHc [IHa _]]].
  unfold stepRT in HrefOut |- *. cbv zeta in *. rewrite IHc.
  rewrite (canRipRT_shift base fc0 tl (MDS0 (fcCOut fc)) lo hi Hrt Hlo0 Hhi ltac:(cbn [rtModeVal]; nlia)).
  destruct (canRipRT tl (MDS0 (fcCOut fc))) eqn:Hcr.
  - specialize (Hlo eq_refl).
    destruct (applyRipRT_shift base fc0 tl (MDS0 (fcCOut fc)) lo hi Hrt Hlo Hhi ltac:(cbn [rtModeVal]; nlia))
      as [HappEq [lo' [Hgood' Hle']]].
    rewrite HappEq.
    pose proof (absorbRT_shift base fc0 Hfc0 Hc0 Ha0 Hr0 (applyRipRT tl (MDS0 (fcCOut fc))) fc lo' (hi - 46)
                  Hok Href Hgood' ltac:(nlia) ltac:(nlia)) as [Hab1 Hab2].
    destruct (absorbRT fc (applyRipRT tl (MDS0 (fcCOut fc)))) as [fc1 tl1] eqn:Ha1.
    destruct (absorbRT (shiftFC fc0 fc) (shiftRT base fc0 (applyRipRT tl (MDS0 (fcCOut fc))))) as [fc2 tl2] eqn:Ha2.
    cbn [fst snd] in Hab1, Hab2. subst fc2 tl2. reflexivity.
  - rewrite IHa.
    destruct (rtapeToStack_shift base fc0 tl lo hi Hrt ltac:(nlia) ltac:(nlia)) as [Hrts1 Hrts2].
    rewrite Hrts1.
    pose proof (stackLen_rtapeToStack tl) as HLlen.
    pose proof (al258Lo_rtapeToStack tl) as HLal.
    assert (HRgood : GoodS (lo + rtLen tl + 1) hi (SBr 0 0 0 (SBr 2 (fcTopAr fc) 0 (SFCR fc)))) by exact I.
    assert (HRsmall : AllSmall (lo + rtLen tl + 1) (SBr 0 0 0 (SBr 2 (fcTopAr fc) 0 (SFCR fc)))) by exact I.
    assert (HRok : StackOK (SBr 0 0 0 (SBr 2 (fcTopAr fc) 0 (SFCR fc)))) by exact Hok.
    pose proof (sweepAL258_shift base fc0 Hfc0 Hc0 Ha0 Hr0 (rtapeToStack tl) 0
                  (SBr 0 0 0 (SBr 2 (fcTopAr fc) 0 (SFCR fc))) (lo + rtLen tl + 1) hi
                  HRok Hrts2 HRgood (or_intror HRsmall) ltac:(nlia) ltac:(nlia) HrefOut) as [H1 [H2 [H3 _]]].
    cbn [shiftStack shiftBS] in H1, H2, H3 |- *. rewrite H1, H2, H3. reflexivity.
Qed.


(* ========================================================================== *)
(* Section 3: Local AL4/EL3, Odometer Trace Bounds, and AL0 Shift Commutation *)
(* ========================================================================== *)

Lemma sweepAL4Local_shift base fc0 :
  forall L Rloc lo hi,
    GoodS lo hi L -> AllSmall 0 Rloc -> lo < 500 -> 501 <= hi ->
    let sw := sweepAL4Local L Rloc in
    let sw' := sweepAL4Local (shiftStack base fc0 L) Rloc in
    sw'.(sw_L) = shiftStack base fc0 sw.(sw_L) /\
    sw'.(sw_R) = sw.(sw_R) /\
    GoodS lo (hi - 1) sw.(sw_L) /\
    AllSmall 0 sw.(sw_R) /\
    stackLen sw.(sw_R) <= stackLen Rloc + stackLen L + 1.
Proof.
  induction L as [|zl al kl Lr IH|km Lt _|km Lt _|fc]; intros Rloc lo hi HL HR Hlo Hhi;
    cbn [shiftStack sweepAL4Local stackLen sw_L sw_R] in *;
    try now (split; [reflexivity | split; [reflexivity |
      split; [eapply GoodS_mono; [| |exact HL]; nlia | split; [exact HR | nlia]]]]).
  - cbn [GoodS] in HL.
    destruct (eq1 zl && eq1 al).
    + pose proof (stackLen_coalBr 0 2 kl Rloc).
      destruct (IH (coalBr 0 2 kl Rloc) lo hi HL (AllSmall_coalBr _ _ _ _ _ HR) Hlo Hhi) as [I1 [I2 [I3 [I4 I5]]]].
      split; [exact I1 | split; [exact I2 | split; [exact I3 | split; [exact I4 | nlia]]]].
    + destruct (eq1 zl && eq4 al).
      * pose proof (stackLen_coalBr 0 5 kl Rloc).
        destruct (IH (coalBr 0 5 kl Rloc) lo hi HL (AllSmall_coalBr _ _ _ _ _ HR) Hlo Hhi) as [I1 [I2 [I3 [I4 I5]]]].
        split; [exact I1 | split; [exact I2 | split; [exact I3 | split; [exact I4 | nlia]]]].
      * destruct (eq1 zl && eq7 al && rHead0ArGe2 Rloc).
        -- pose proof (stackLen_coalBr 0 8 kl Rloc).
           destruct (IH (coalBr 0 8 kl Rloc) lo hi HL (AllSmall_coalBr _ _ _ _ _ HR) Hlo Hhi) as [I1 [I2 [I3 [I4 I5]]]].
           split; [exact I1 | split; [exact I2 | split; [exact I3 | split; [exact I4 | nlia]]]].
        -- cbn [sw_L sw_R GoodS].
           split; [reflexivity | split; [reflexivity |
           split; [eapply GoodS_mono; [| |exact HL]; nlia | split; [exact HR | nlia]]]].
  - destruct (unfoldWLRest_shift base fc0 lo hi km Lt HL Hlo Hhi) as [Hu1 Hu2].
    rewrite Hu1. pose proof (stackLen_coalBr 0 2 1 Rloc).
    cbn [GoodS]. split; [reflexivity | split; [reflexivity |
    split; [exact Hu2 | split; [apply AllSmall_coalBr, HR | nlia]]]].
Qed.

Lemma shiftStack_of_AllSmall base fc0 lo (Hlo : lo < 500) :
  forall s, AllSmall lo s -> NoFCR s -> shiftStack base fc0 s = s.
Proof.
  induction s as [|z a k tl IH|km tl IH|km tl IH|fc]; cbn [AllSmall NoFCR shiftStack]; intros Hs Hnf.
  - reflexivity.
  - rewrite IH; [reflexivity | exact Hs | exact Hnf].
  - destruct Hs as [Hkm Htl]. rewrite shiftK_of_lt by nlia. rewrite IH; [reflexivity | exact Htl | exact Hnf].
  - destruct Hs as [Hkm Htl]. rewrite shiftK_of_lt by nlia. rewrite IH; [reflexivity | exact Htl | exact Hnf].
  - contradiction.
Qed.

Lemma NoFCR_sweepAL4LocalR : forall L Rloc, NoFCR Rloc -> NoFCR (sweepAL4Local L Rloc).(sw_R).
Proof.
  induction L as [|zl al kl Lr IH|km Lt _| |]; intros Rloc H; cbn [sweepAL4Local sw_R]; try exact H.
  - destruct (eq1 zl && eq1 al); [apply IH, NoFCR_coalBr, H|].
    destruct (eq1 zl && eq4 al); [apply IH, NoFCR_coalBr, H|].
    destruct (eq1 zl && eq7 al && rHead0ArGe2 Rloc); [apply IH, NoFCR_coalBr, H | exact H].
  - apply NoFCR_coalBr, H.
Qed.

Lemma finishLocalEL3_shift base fc0 lo hi Rloc2 st0 L3
    (HL : GoodS lo hi L3) (HRsm : AllSmall 0 Rloc2) (HRnf : NoFCR Rloc2)
    (Hlo : lo + 2 * stackLen Rloc2 < 500) (Hhi : 500 <= hi) :
  match finishLocalEL3 Rloc2 st0 L3, finishLocalEL3 Rloc2 st0 (shiftStack base fc0 L3) with
  | LELNone, LELNone => True
  | LELOk b1 st1 L1, LELOk b2 st2 L2 =>
      b2 = b1 /\ st2 = st1 /\ L2 = shiftStack base fc0 L1 /\
      GoodS (lo + 2 * stackLen Rloc2) hi L1
  | _, _ => False
  end.
Proof.
  pose proof (shiftStack_of_AllSmall base fc0 0 ltac:(nlia) Rloc2 HRsm HRnf) as HshR.
  assert (HRg : GoodS lo hi Rloc2) by (apply AllSmall_toGoodS; eapply AllSmall_mono; [|exact HRsm]; nlia).
  pose proof (sweepE_shift base fc0 Rloc2 st0 L3 true lo hi HL HRg Hlo Hhi) as Hsw.
  rewrite HshR in Hsw.
  unfold finishLocalEL3.
  destruct (sweepE Rloc2 st0 L3 true) as [s1 L1 R1 mv1] eqn:H1.
  destruct (sweepE Rloc2 st0 (shiftStack base fc0 L3) true) as [s2 L2 R2 mv2] eqn:H2.
  cbn [swe_st swe_L swe_R swe_moved] in Hsw |- *.
  destruct Hsw as [-> [-> [-> [_ [HL1g _]]]]].
  destruct R1 as [|z a k [| | | |]|k t|k t|fc]; cbn [shiftStack isOnlyBr000];
    try exact I.
  - split; [reflexivity | split; [reflexivity | split; [reflexivity | exact HL1g]]].
  - destruct ((eq0 z && eq0 a && eq0 k) && (s1 <=? 2));
      [split; [reflexivity | split; [reflexivity | split; [reflexivity | exact HL1g]]] | exact I].
Qed.

Lemma localAL4ToEL3_shift base fc0 lo hi Ltail z1 a1
    (HL : GoodS lo hi Ltail) (Hlo : lo + 2 * stackLen Ltail + 12 < 500) (Hhi : 501 <= hi) :
  match localAL4ToEL3 Ltail z1 a1, localAL4ToEL3 (shiftStack base fc0 Ltail) z1 a1 with
  | LELNone, LELNone => True
  | LELOk b1 st1 L1, LELOk b2 st2 L2 =>
      b2 = b1 /\ st2 = st1 /\ L2 = shiftStack base fc0 L1 /\
      GoodS (lo + 2 * stackLen Ltail + 10) (hi - 1) L1
  | _, _ => False
  end.
Proof.
  assert (HR0sm : AllSmall 0 (coalBr 0 2 0 (SBr z1 a1 0 SNil))) by (apply AllSmall_coalBr; exact I).
  assert (HR0nf : NoFCR (coalBr 0 2 0 (SBr z1 a1 0 SNil))) by (apply NoFCR_coalBr; exact I).
  assert (HR0len : stackLen (coalBr 0 2 0 (SBr z1 a1 0 SNil)) <= 2)
    by (pose proof (stackLen_coalBr 0 2 0 (SBr z1 a1 0 SNil)); cbn [stackLen] in *; nlia).
  pose proof (sweepAL4Local_shift base fc0 Ltail (coalBr 0 2 0 (SBr z1 a1 0 SNil)) lo hi HL HR0sm ltac:(nlia) Hhi) as Hsw4.
  pose proof (NoFCR_sweepAL4LocalR Ltail (coalBr 0 2 0 (SBr z1 a1 0 SNil)) HR0nf) as Hsw4nf.
  unfold localAL4ToEL3. cbv zeta.
  destruct (sweepAL4Local Ltail (coalBr 0 2 0 (SBr z1 a1 0 SNil))) as [swL swR] eqn:H1.
  destruct (sweepAL4Local (shiftStack base fc0 Ltail) (coalBr 0 2 0 (SBr z1 a1 0 SNil))) as [swL' swR'] eqn:H2.
  cbn [sw_L sw_R] in Hsw4, Hsw4nf |- *.
  destruct Hsw4 as [-> [-> [HswLg [HswRsm HswRlen]]]].
  destruct swL as [|zl al kl Lr| | |]; try exact I.
  destruct swR as [|zr ar kr Rtl_loc| | |]; try exact I.
  cbn [GoodS] in HswLg. cbn [shiftStack].
  destruct (eq0 zr && (eq2 ar || eq5 ar || eq8 ar)); [|exact I].
  set (Rloc2 := decTok 0 ar kr Rtl_loc).
  set (st0 := if eq2 ar then 0 else if eq5 ar then 1 else 2).
  assert (HR2sm : AllSmall 0 Rloc2) by (apply AllSmall_decTok, HswRsm).
  assert (HR2nf : NoFCR Rloc2) by (apply NoFCR_decTok, Hsw4nf).
  assert (HR2len : stackLen Rloc2 <= stackLen Ltail + 4)
    by (unfold Rloc2; pose proof (stackLen_decTok 0 ar kr Rtl_loc); cbn [stackLen] in HswRlen; nlia).
  destruct (eq4 zl && eq1 al).
  { rewrite decTok_shift.
    destruct (pushBrL_shift base fc0 lo (hi - 1) 1 4 0 _ (GoodS_decTok _ _ 4 1 kl Lr HswLg) ltac:(nlia) ltac:(nlia)) as [Hp1 Hp2].
    rewrite Hp1.
    pose proof (finishLocalEL3_shift base fc0 (lo + 1) (hi - 1) Rloc2 st0 _ Hp2 HR2sm HR2nf ltac:(nlia) ltac:(nlia)) as Hf.
    destruct (finishLocalEL3 Rloc2 st0 _) as [|b1 st1 L1];
      destruct (finishLocalEL3 Rloc2 st0 (shiftStack base fc0 _)) as [|b2 st2 L2];
      try exact I; try contradiction.
    destruct Hf as [-> [-> [-> Hg]]]. repeat split. eapply GoodS_mono; [| |exact Hg]; nlia. }
  destruct (eq4 zl && eq4 al).
  { rewrite decTok_shift.
    destruct (pushBrL_shift base fc0 lo (hi - 1) 1 7 0 _ (GoodS_decTok _ _ 4 4 kl Lr HswLg) ltac:(nlia) ltac:(nlia)) as [Hp1 Hp2].
    rewrite Hp1.
    pose proof (finishLocalEL3_shift base fc0 (lo + 1) (hi - 1) Rloc2 st0 _ Hp2 HR2sm HR2nf ltac:(nlia) ltac:(nlia)) as Hf.
    destruct (finishLocalEL3 Rloc2 st0 _) as [|b1 st1 L1];
      destruct (finishLocalEL3 Rloc2 st0 (shiftStack base fc0 _)) as [|b2 st2 L2];
      try exact I; try contradiction.
    destruct Hf as [-> [-> [-> Hg]]]. repeat split. eapply GoodS_mono; [| |exact Hg]; nlia. }
  destruct (eq7 zl && eq1 al).
  { rewrite decTok_shift.
    destruct (pushBrL_shift base fc0 lo (hi - 1) 2 1 0 _ (GoodS_decTok _ _ 7 1 kl Lr HswLg) ltac:(nlia) ltac:(nlia)) as [Hp1 Hp1G].
    destruct (pushBrL_shift base fc0 (lo + 1) (hi - 1) 1 2 0 _ Hp1G ltac:(nlia) ltac:(nlia)) as [Hp2 Hp2G].
    rewrite Hp1, Hp2.
    pose proof (finishLocalEL3_shift base fc0 (lo + 1 + 1) (hi - 1) Rloc2 st0 _ Hp2G HR2sm HR2nf ltac:(nlia) ltac:(nlia)) as Hf.
    destruct (finishLocalEL3 Rloc2 st0 _) as [|b1 st1 L1];
      destruct (finishLocalEL3 Rloc2 st0 (shiftStack base fc0 _)) as [|b2 st2 L2];
      try exact I; try contradiction.
    destruct Hf as [-> [-> [-> Hg]]]. repeat split. eapply GoodS_mono; [| |exact Hg]; nlia. }
  destruct (eq1 zl && eq2 al && eq0 kl); [|exact I].
  destruct Lr as [|z2 a2 k2 Lr2| | |]; try exact I.
  cbn [GoodS] in HswLg. cbn [shiftStack].
  destruct (eq2 z2 && eq1 a2); [|exact I].
  rewrite decTok_shift.
  destruct (pushBrL_shift base fc0 lo (hi - 1) 4 4 0 _ (GoodS_decTok _ _ 2 1 k2 Lr2 HswLg) ltac:(nlia) ltac:(nlia)) as [Hp1 Hp2].
  rewrite Hp1.
  pose proof (finishLocalEL3_shift base fc0 (lo + 1) (hi - 1) Rloc2 st0 _ Hp2 HR2sm HR2nf ltac:(nlia) ltac:(nlia)) as Hf.
  destruct (finishLocalEL3 Rloc2 st0 _) as [|b1 st1 L1];
    destruct (finishLocalEL3 Rloc2 st0 (shiftStack base fc0 _)) as [|b2 st2 L2];
    try exact I; try contradiction.
  destruct Hf as [-> [-> [-> Hg]]]. repeat split. eapply GoodS_mono; [| |exact Hg]; nlia.
Qed.

Definition maxN (a b : N) : N := if (a <=? b) then b else a.
Definition minN (a b : N) : N := if (a <=? b) then a else b.

Lemma le_maxN_left a b : a <= maxN a b.
Proof. unfold maxN. destruct (N.leb_spec0 a b); nlia. Qed.

Lemma le_maxN_right a b : b <= maxN a b.
Proof. unfold maxN. destruct (N.leb_spec0 a b); nlia. Qed.

Lemma minN_le_left a b : minN a b <= a.
Proof. unfold minN. destruct (N.leb_spec0 a b); nlia. Qed.

Lemma minN_le_right a b : minN a b <= b.
Proof. unfold minN. destruct (N.leb_spec0 a b); nlia. Qed.

Fixpoint maxSmallW (s : Stack) : N :=
  match s with
  | SNil => 0
  | SFCR _ => 0
  | SBr _ _ _ tl => maxSmallW tl
  | SWL km tl => maxN (if (km <? 500) then km else 0) (maxSmallW tl)
  | SWR km tl => maxN (if (km <? 500) then km else 0) (maxSmallW tl)
  end.

Fixpoint minBigW (s : Stack) : N :=
  match s with
  | SNil => 10000
  | SFCR _ => 10000
  | SBr _ _ _ tl => minBigW tl
  | SWL km tl => minN (if (500 <=? km) then km else 10000) (minBigW tl)
  | SWR km tl => minN (if (500 <=? km) then km else 10000) (minBigW tl)
  end.

Fixpoint bigWLWallOk (s : Stack) : bool :=
  match s with
  | SNil => true
  | SFCR _ => true
  | SBr _ _ _ tl => bigWLWallOk tl
  | SWL km tl => (if (500 <=? km) then isWallTail tl else true) && bigWLWallOk tl
  | SWR _ tl => bigWLWallOk tl
  end.

Lemma GoodS_of_computed : forall s, bigWLWallOk s = true -> GoodS (maxSmallW s) (minBigW s) s.
Proof.
  induction s as [|z a k tl IH|km tl IH|km tl IH|fc]; cbn [bigWLWallOk maxSmallW minBigW GoodS];
    intro H; try exact I; [exact (IH H)| |].
  - apply andb_true_iff in H as [H1 H2].
    split; [|eapply GoodS_mono; [apply le_maxN_right | apply minN_le_right | exact (IH H2)]].
    destruct (N.ltb_spec0 km 500) as [Hlt|Hge].
    + left. apply le_maxN_left.
    + right. assert (H500 : (500 <=? km) = true) by (apply N.leb_le; nlia).
      rewrite H500 in H1 |- *. split; [apply minN_le_left | exact H1].
  - split; [|eapply GoodS_mono; [apply le_maxN_right | apply minN_le_right | exact (IH H)]].
    destruct (N.ltb_spec0 km 500) as [Hlt|Hge].
    + left. apply le_maxN_left.
    + right. assert (H500 : (500 <=? km) = true) by (apply N.leb_le; nlia).
      rewrite H500. apply minN_le_left.
Qed.

Definition odomStepOk (Ls : Stack) (kr : N) : bool :=
  bigWLWallOk Ls && ((maxSmallW Ls + 2 * stackLen Ls + 20) <? 500) &&
  (541 <=? minBigW Ls) && (kr <? 65536).

Definition odomWR0Ok (mode : OdomMode) (Rnext Ls : Stack) (mv : bool) : bool :=
  odomStepOk Ls 0 &&
  match odomStep1 mode 2 3 0 (pushBrR 2 0 1 (pushBrR 2 5 0 (pushBrR 0 0 0 Rnext))) Ls mv with
  | OSStop _ _ _ _ => true
  | OSCont m1 L1 mv1 =>
      odomStepOk L1 1 &&
      match odomStep1 m1 2 0 1 (pushBrR 2 5 0 (pushBrR 0 0 0 Rnext)) L1 mv1 with
      | OSStop _ _ _ _ => true
      | OSCont m2 L2 mv2 =>
          odomStepOk L2 0 &&
          match odomStep1 m2 2 5 0 (pushBrR 0 0 0 Rnext) L2 mv2 with
          | OSStop _ _ _ _ => true
          | OSCont _ L3 _ => odomStepOk L3 0
          end
      end
  end.

Fixpoint odomTraceOk (Rs : Stack) (mode : OdomMode) (Ls : Stack) (mv : bool) : bool :=
  match Rs with
  | SNil => odomStepOk Ls 0
  | SFCR _ => odomStepOk Ls 0
  | SWL _ _ => true
  | SWR km Rnext =>
      if eq0 km then
        odomWR0Ok mode Rnext Ls mv &&
        match odomStepWR0 mode Rnext Ls mv with
        | OSCont mode' Ls' mv' => odomTraceOk Rnext mode' Ls' mv'
        | OSStop _ _ _ _ => true
        end
      else true
  | SBr zr ar kr Rnext =>
      odomStepOk Ls kr &&
      match odomStep1 mode zr ar kr Rnext Ls mv with
      | OSCont mode' Ls' mv' => odomTraceOk Rnext mode' Ls' mv'
      | OSStop _ _ _ _ => true
      end
  end.

Lemma drain20Node_shift base fc0 lo hi k20 Rnext L mv
    (HL : GoodS lo hi L) (Hlo : lo + 2 < 500) (Hhi : 540 <= hi) (Hk : k20 < 65536) :
  match drain20Node k20 Rnext L mv, drain20Node k20 (shiftStack base fc0 Rnext) (shiftStack base fc0 L) mv with
  | OSCont m1 L1 mv1, OSCont m2 L2 mv2 => m2 = m1 /\ L2 = shiftStack base fc0 L1 /\ mv2 = mv1
  | OSStop m1 L1 R1 mv1, OSStop m2 L2 R2 mv2 =>
      m2 = m1 /\ L2 = shiftStack base fc0 L1 /\ R2 = shiftStack base fc0 R1 /\ mv2 = mv1
  | _, _ => False
  end.
Proof.
  unfold drain20Node.
  pose proof (popRun11L_shift base fc0 lo hi L 0 HL ltac:(nlia) ltac:(nlia)) as Hp.
  destruct (popRun11L L 0) as [m1 ptl1] eqn:Hp1.
  destruct (popRun11L (shiftStack base fc0 L) 0) as [m2 ptl2] eqn:Hp2.
  cbn [r11_cnt r11_tl] in Hp. destruct Hp as [-> [-> Hptl]].
  pose proof (bitsLen_bitsOfN_pow 16 k20 Hk) as Hbl.
  pose proof (addCarryBits_shift base fc0 (bitsOfN k20) 0 1 (k20 + 1) lo (hi - 1) ptl1 Hptl ltac:(nlia) ltac:(nlia)) as Hac.
  destruct (addCarryBits (bitsOfN k20) 0 1 (k20 + 1) ptl1) as [u1 actl1] eqn:Ha1.
  destruct (addCarryBits (bitsOfN k20) 0 1 (k20 + 1) (shiftStack base fc0 ptl1)) as [u2 actl2] eqn:Ha2.
  cbn [cr_used cr_tl] in Hac. destruct Hac as [-> [-> _]].
  destruct u1 as [|up]; [repeat split|].
  cbv zeta. rewrite push11Count_shift.
  destruct (eq0 (k20 + 1 - N.pos up)); [repeat split | rewrite coalBr_shift; repeat split].
Qed.

Lemma odomStepEL3_shift base fc0 lo hi st zr ar kr Rnext L mv
    (HL : GoodS lo hi L) (Hlo : lo + 3 < 500) (Hhi : 540 <= hi) (Hk : kr < 65536) :
  match odomStepEL3 st zr ar kr Rnext L mv,
        odomStepEL3 st zr ar kr (shiftStack base fc0 Rnext) (shiftStack base fc0 L) mv with
  | OSCont m1 L1 mv1, OSCont m2 L2 mv2 => m2 = m1 /\ L2 = shiftStack base fc0 L1 /\ mv2 = mv1
  | OSStop m1 L1 R1 mv1, OSStop m2 L2 R2 mv2 =>
      m2 = m1 /\ L2 = shiftStack base fc0 L1 /\ R2 = shiftStack base fc0 R1 /\ mv2 = mv1
  | _, _ => False
  end.
Proof.
  unfold odomStepEL3.
  destruct (eq0 st).
  - destruct (eq0 zr && eq2 ar);
      [rewrite (proj1 (pushBrL_shift base fc0 lo hi 1 1 kr L HL ltac:(nlia) ltac:(nlia))); repeat split|].
    destruct (eq0 zr && eq5 ar);
      [destruct (pushBrL_shift base fc0 lo hi 1 1 0 L HL ltac:(nlia) ltac:(nlia)) as [Hp1 Hp1G];
       destruct (pushBrLOpt_shift base fc0 (lo + 1) hi 4 1 kr _ Hp1G ltac:(nlia) ltac:(nlia)) as [Hp2 _];
       rewrite Hp1, Hp2; repeat split|].
    destruct (eq0 zr && eq8 ar);
      [destruct (pushBrL_shift base fc0 lo hi 1 1 0 L HL ltac:(nlia) ltac:(nlia)) as [Hp1 Hp1G];
       destruct (pushBrLOpt_shift base fc0 (lo + 1) hi 7 1 kr _ Hp1G ltac:(nlia) ltac:(nlia)) as [Hp2 _];
       rewrite Hp1, Hp2; repeat split|].
    destruct (eq0 zr && eq3 ar && eq0 kr);
      [rewrite (proj1 (pushBrL_shift base fc0 lo hi 1 1 0 L HL ltac:(nlia) ltac:(nlia))); repeat split|].
    destruct (eq0 zr && eq0 ar && eq0 kr); repeat split.
  - destruct (eq1 st).
    + destruct (eq0 zr && eq5 ar);
        [rewrite (proj1 (pushBrL_shift base fc0 lo hi 4 1 kr L HL ltac:(nlia) ltac:(nlia))); repeat split|].
      destruct (eq0 zr && eq2 ar);
        [destruct (pushBrL_shift base fc0 lo hi 4 1 0 L HL ltac:(nlia) ltac:(nlia)) as [Hp1 Hp1G];
         destruct (pushBrLOpt_shift base fc0 (lo + 1) hi 1 1 kr _ Hp1G ltac:(nlia) ltac:(nlia)) as [Hp2 _];
         rewrite Hp1, Hp2; repeat split|].
      destruct (eq0 zr && eq8 ar);
        [destruct (pushBrL_shift base fc0 lo hi 4 1 0 L HL ltac:(nlia) ltac:(nlia)) as [Hp1 Hp1G];
         destruct (pushBrLOpt_shift base fc0 (lo + 1) hi 7 1 kr _ Hp1G ltac:(nlia) ltac:(nlia)) as [Hp2 _];
         rewrite Hp1, Hp2; repeat split|].
      destruct (eq0 zr && eq3 ar && eq0 kr);
        [rewrite (proj1 (pushBrL_shift base fc0 lo hi 4 1 0 L HL ltac:(nlia) ltac:(nlia))); repeat split|].
      destruct (eq0 zr && eq0 ar && eq0 kr); repeat split.
    + destruct (eq2 st).
      * destruct (eq0 zr && eq8 ar);
          [rewrite (proj1 (pushBrL_shift base fc0 lo hi 7 1 kr L HL ltac:(nlia) ltac:(nlia))); repeat split|].
        destruct (eq0 zr && eq2 ar);
          [destruct (pushBrL_shift base fc0 lo hi 7 1 0 L HL ltac:(nlia) ltac:(nlia)) as [Hp1 Hp1G];
           destruct (pushBrLOpt_shift base fc0 (lo + 1) hi 1 1 kr _ Hp1G ltac:(nlia) ltac:(nlia)) as [Hp2 _];
           rewrite Hp1, Hp2; repeat split|].
        destruct (eq0 zr && eq5 ar);
          [destruct (pushBrL_shift base fc0 lo hi 7 1 0 L HL ltac:(nlia) ltac:(nlia)) as [Hp1 Hp1G];
           destruct (pushBrLOpt_shift base fc0 (lo + 1) hi 4 1 kr _ Hp1G ltac:(nlia) ltac:(nlia)) as [Hp2 _];
           rewrite Hp1, Hp2; repeat split|].
        destruct (eq0 zr && eq3 ar && eq0 kr);
          [rewrite (proj1 (pushBrL_shift base fc0 lo hi 7 1 0 L HL ltac:(nlia) ltac:(nlia))); repeat split|].
        destruct (eq0 zr && eq0 ar && eq0 kr); repeat split.
      * destruct (eq3 st).
        -- destruct (eq2 zr && eq3 ar);
             [rewrite (proj1 (pushBrL_shift base fc0 lo hi 1 4 kr L HL ltac:(nlia) ltac:(nlia))); repeat split|].
           destruct (eq2 zr && eq2 ar && eq0 kr);
             [rewrite (proj1 (pushBrL_shift base fc0 lo hi 1 4 0 L HL ltac:(nlia) ltac:(nlia))); repeat split|].
           destruct (eq2 zr && eq5 ar && eq0 kr);
             [rewrite (proj1 (pushBrL_shift base fc0 lo hi 1 4 0 L HL ltac:(nlia) ltac:(nlia))); repeat split|].
           destruct (eq2 zr && eq8 ar && eq0 kr);
             [rewrite (proj1 (pushBrL_shift base fc0 lo hi 1 4 0 L HL ltac:(nlia) ltac:(nlia))); repeat split|].
           destruct (eq2 zr && eq0 ar); [|repeat split].
           cbv zeta. destruct (pushBrL_shift base fc0 lo hi 1 4 0 L HL ltac:(nlia) ltac:(nlia)) as [Hp1 Hp1G].
           rewrite Hp1.
           destruct (eq0 kr); [repeat split|].
           destruct (eq1 kr); [repeat split|].
           exact (drain20Node_shift base fc0 (lo + 1) hi (kr - 2) Rnext (pushBrL 1 4 0 L) true Hp1G ltac:(nlia) Hhi ltac:(nlia)).
        -- destruct (eq0 kr && (2 <=? zr)); repeat split.
Qed.

Lemma odomStepEL3_00_shift base fc0 lo hi st zr ar kr Rnext L mv
    (HL : GoodS lo hi L) (Hlo : lo + 3 < 500) (Hhi : 540 <= hi) (Hk : kr < 65536) :
  match odomStepEL3_00 st zr ar kr Rnext L mv,
        odomStepEL3_00 st zr ar kr (shiftStack base fc0 Rnext) (shiftStack base fc0 L) mv with
  | OSCont m1 L1 mv1, OSCont m2 L2 mv2 => m2 = m1 /\ L2 = shiftStack base fc0 L1 /\ mv2 = mv1
  | OSStop m1 L1 R1 mv1, OSStop m2 L2 R2 mv2 =>
      m2 = m1 /\ L2 = shiftStack base fc0 L1 /\ R2 = shiftStack base fc0 R1 /\ mv2 = mv1
  | _, _ => False
  end.
Proof.
  unfold odomStepEL3_00; cbv zeta.
  destruct (pushBrL_shift base fc0 lo hi (if eq0 st then 1 else if eq1 st then 4 else 7) 1 0 L HL ltac:(nlia) ltac:(nlia)) as [Hp1 Hp1G].
  destruct (eq0 kr).
  - destruct (2 <=? zr); [rewrite Hp1; repeat split | repeat split].
  - destruct (eq2 zr && eq0 ar); [|repeat split].
    rewrite Hp1.
    exact (drain20Node_shift base fc0 (lo + 1) hi (kr - 1) Rnext _ true Hp1G ltac:(nlia) Hhi ltac:(nlia)).
Qed.

Lemma odomStep1_shift base fc0 mode zr ar kr Rnext L mv
    (Hok : odomStepOk L kr = true) :
  match odomStep1 mode zr ar kr Rnext L mv,
        odomStep1 mode zr ar kr (shiftStack base fc0 Rnext) (shiftStack base fc0 L) mv with
  | OSCont m1 L1 mv1, OSCont m2 L2 mv2 => m2 = m1 /\ L2 = shiftStack base fc0 L1 /\ mv2 = mv1
  | OSStop m1 L1 R1 mv1, OSStop m2 L2 R2 mv2 =>
      m2 = m1 /\ L2 = shiftStack base fc0 L1 /\ R2 = shiftStack base fc0 R1 /\ mv2 = mv1
  | _, _ => False
  end.
Proof.
  unfold odomStepOk in Hok.
  apply andb_true_iff in Hok as [Hok Hkr].
  apply andb_true_iff in Hok as [Hok Hhi].
  apply andb_true_iff in Hok as [Hbw Hlo].
  apply N.ltb_lt in Hlo; apply N.leb_le in Hhi; apply N.ltb_lt in Hkr.
  pose proof (GoodS_of_computed L Hbw) as HL.
  destruct mode as [|z1 a1|st|st]; cbn [odomStep1].
  - destruct (eq0 kr && negb (eq0 zr)); repeat split.
  - destruct (eq0 z1 && eq0 a1 && eq2 zr && eq0 ar).
    + exact (drain20Node_shift base fc0 _ _ kr Rnext L mv HL ltac:(nlia) ltac:(nlia) Hkr).
    + pose proof (localAL4ToEL3_shift base fc0 _ _ L z1 a1 HL ltac:(nlia) ltac:(nlia)) as Hloc.
      destruct (localAL4ToEL3 L z1 a1) as [|b1 st1 L1];
        destruct (localAL4ToEL3 (shiftStack base fc0 L) z1 a1) as [|b2 st2 L2];
        try contradiction; [repeat split|].
      destruct Hloc as [-> [-> [-> HL1g]]].
      destruct b1.
      * exact (odomStepEL3_00_shift base fc0 _ _ st1 zr ar kr Rnext L1 true HL1g ltac:(nlia) ltac:(nlia) Hkr).
      * exact (odomStepEL3_shift base fc0 _ _ st1 zr ar kr Rnext L1 true HL1g ltac:(nlia) ltac:(nlia) Hkr).
  - exact (odomStepEL3_shift base fc0 _ _ st zr ar kr Rnext L mv HL ltac:(nlia) ltac:(nlia) Hkr).
  - exact (odomStepEL3_00_shift base fc0 _ _ st zr ar kr Rnext L mv HL ltac:(nlia) ltac:(nlia) Hkr).
Qed.

Lemma odomStepWR0_shift base fc0 loR hiR mode Rnext L mv
    (HR : GoodS loR hiR Rnext) (HloR : loR + 4 < 500) (HhiR : 500 <= hiR)
    (Hok : odomWR0Ok mode Rnext L mv = true) :
  match odomStepWR0 mode Rnext L mv,
        odomStepWR0 mode (shiftStack base fc0 Rnext) (shiftStack base fc0 L) mv with
  | OSCont m1 L1 mv1, OSCont m2 L2 mv2 => m2 = m1 /\ L2 = shiftStack base fc0 L1 /\ mv2 = mv1
  | OSStop m1 L1 R1 mv1, OSStop m2 L2 R2 mv2 =>
      m2 = m1 /\ L2 = shiftStack base fc0 L1 /\ R2 = shiftStack base fc0 R1 /\ mv2 = mv1
  | _, _ => False
  end.
Proof.
  destruct (pushBrR_shift base fc0 loR hiR 0 0 0 Rnext HR ltac:(nlia) HhiR) as [HR3 HR3G].
  destruct (pushBrR_shift base fc0 (loR + 1) hiR 2 5 0 _ HR3G ltac:(nlia) HhiR) as [HR2 HR2G].
  destruct (pushBrR_shift base fc0 (loR + 1 + 1) hiR 2 0 1 _ HR2G ltac:(nlia) HhiR) as [HR1 _].
  unfold odomStepWR0, odomWR0Ok in Hok |- *. cbv zeta in *.
  apply andb_true_iff in Hok as [Hok1 Hok2].
  rewrite HR3, HR2, HR1.
  pose proof (odomStep1_shift base fc0 mode 2 3 0 (pushBrR 2 0 1 (pushBrR 2 5 0 (pushBrR 0 0 0 Rnext))) L mv Hok1) as Hs1.
  destruct (odomStep1 mode 2 3 0 _ L mv) as [m1 L1 mv1|m1 L1 R1 mv1];
    destruct (odomStep1 mode 2 3 0 _ (shiftStack base fc0 L) mv) as [m1' L1' mv1'|m1' L1' R1' mv1'];
    try contradiction; [|exact Hs1].
  destruct Hs1 as [-> [-> ->]]. apply andb_true_iff in Hok2 as [Hok2a Hok2b].
  pose proof (odomStep1_shift base fc0 m1 2 0 1 (pushBrR 2 5 0 (pushBrR 0 0 0 Rnext)) L1 mv1 Hok2a) as Hs2.
  destruct (odomStep1 m1 2 0 1 _ L1 mv1) as [m2 L2 mv2|m2 L2 R2 mv2];
    destruct (odomStep1 m1 2 0 1 _ (shiftStack base fc0 L1) mv1) as [m2' L2' mv2'|m2' L2' R2' mv2'];
    try contradiction; [|exact Hs2].
  destruct Hs2 as [-> [-> ->]]. apply andb_true_iff in Hok2b as [Hok3a Hok3b].
  pose proof (odomStep1_shift base fc0 m2 2 5 0 (pushBrR 0 0 0 Rnext) L2 mv2 Hok3a) as Hs3.
  destruct (odomStep1 m2 2 5 0 _ L2 mv2) as [m3 L3 mv3|m3 L3 R3 mv3];
    destruct (odomStep1 m2 2 5 0 _ (shiftStack base fc0 L2) mv2) as [m3' L3' mv3'|m3' L3' R3' mv3'];
    try contradiction; [|exact Hs3].
  destruct Hs3 as [-> [-> ->]].
  exact (odomStep1_shift base fc0 m3 0 0 0 Rnext L3 mv3 Hok3b).
Qed.

Lemma sweepOdom1_shift base fc0 :
  forall R mode L mv loR hiR,
    GoodS loR hiR R -> loR + 4 < 500 -> 500 <= hiR ->
    odomTraceOk R mode L mv = true ->
    let o1 := sweepOdom1 R mode L mv in
    let o2 := sweepOdom1 (shiftStack base fc0 R) mode (shiftStack base fc0 L) mv in
    o2.(od_mode) = o1.(od_mode) /\
    o2.(od_L) = shiftStack base fc0 o1.(od_L) /\
    o2.(od_R) = shiftStack base fc0 o1.(od_R) /\
    o2.(od_moved) = o1.(od_moved).
Proof.
  induction R as [|zr ar kr Rnext IH|km Rnext _|km Rnext IH|fc];
    intros mode L mv loR hiR HR HloR HhiR Hok;
    cbn [shiftStack sweepOdom1 odomTraceOk] in Hok |- *.
  - destruct mode as [|z1 a1|st|st]; try now repeat split.
    unfold odomStepOk in Hok.
    apply andb_true_iff in Hok as [Hok _].
    apply andb_true_iff in Hok as [Hok Hhi].
    apply andb_true_iff in Hok as [Hbw Hlo].
    apply N.ltb_lt in Hlo; apply N.leb_le in Hhi.
    pose proof (localAL4ToEL3_shift base fc0 _ _ L z1 a1 (GoodS_of_computed L Hbw) ltac:(nlia) ltac:(nlia)) as Hloc.
    destruct (localAL4ToEL3 L z1 a1) as [|b1 st1 L1];
      destruct (localAL4ToEL3 (shiftStack base fc0 L) z1 a1) as [|b2 st2 L2];
      try contradiction; [repeat split|].
    destruct Hloc as [-> [-> [-> _]]]. destruct b1; repeat split.
  - cbn [GoodS] in HR. apply andb_true_iff in Hok as [Hok1 Hok2].
    pose proof (odomStep1_shift base fc0 mode zr ar kr Rnext L mv Hok1) as Hs.
    destruct (odomStep1 mode zr ar kr Rnext L mv) as [m1 L1 mv1|m1 L1 R1 mv1];
      destruct (odomStep1 mode zr ar kr (shiftStack base fc0 Rnext) (shiftStack base fc0 L) mv) as [m2 L2 mv2|m2 L2 R2 mv2];
      try contradiction; [|exact Hs].
    destruct Hs as [-> [-> ->]]. exact (IH m1 L1 mv1 loR hiR HR HloR HhiR Hok2).
  - repeat split.
  - cbn [GoodS] in HR. destruct HR as [Hk HRn].
    assert (H0 : eq0 (shiftK base km) = eq0 km).
    { destruct Hk as [Hklo|Hkhi]; [rewrite shiftK_of_lt by nlia; reflexivity|].
      rewrite shiftK_of_ge by nlia.
      destruct (eq0_spec (km + base)) as [Ha|Ha]; [nlia|].
      destruct (eq0_spec km) as [Hb|Hb]; [nlia | reflexivity]. }
    rewrite H0. destruct (eq0 km); [|repeat split].
    apply andb_true_iff in Hok as [Hok1 Hok2].
    pose proof (odomStepWR0_shift base fc0 loR hiR mode Rnext L mv HRn HloR HhiR Hok1) as Hs.
    destruct (odomStepWR0 mode Rnext L mv) as [m1 L1 mv1|m1 L1 R1 mv1];
      destruct (odomStepWR0 mode (shiftStack base fc0 Rnext) (shiftStack base fc0 L) mv) as [m2 L2 mv2|m2 L2 R2 mv2];
      try contradiction; [|exact Hs].
    destruct Hs as [-> [-> ->]]. exact (IH m1 L1 mv1 loR hiR HRn HloR HhiR Hok2).
  - destruct mode as [|z1 a1|st|st]; try now repeat split.
    unfold odomStepOk in Hok.
    apply andb_true_iff in Hok as [Hok _].
    apply andb_true_iff in Hok as [Hok Hhi].
    apply andb_true_iff in Hok as [Hbw Hlo].
    apply N.ltb_lt in Hlo; apply N.leb_le in Hhi.
    pose proof (localAL4ToEL3_shift base fc0 _ _ L z1 a1 (GoodS_of_computed L Hbw) ltac:(nlia) ltac:(nlia)) as Hloc.
    destruct (localAL4ToEL3 L z1 a1) as [|b1 st1 L1];
      destruct (localAL4ToEL3 (shiftStack base fc0 L) z1 a1) as [|b2 st2 L2];
      try contradiction; [repeat split|].
    destruct Hloc as [-> [-> [-> _]]]. destruct b1; repeat split.
Qed.

Lemma materializeOdomOut_shift base fc0 lo hi mode L R
    (HL : GoodS lo hi L) (HR : GoodS lo hi R) (Hlo : lo + 3 < 500) (Hhi : 500 <= hi) :
  sameOutShape base fc0 (materializeOdomOut mode L R)
    (materializeOdomOut mode (shiftStack base fc0 L) (shiftStack base fc0 R)).
Proof.
  destruct mode as [|z1 a1|st|st]; unfold materializeOdomOut, sameOutShape; cbn [outToBS shiftBS].
  - rewrite (proj1 (pushBrL_shift base fc0 lo hi 0 1 0 L HL ltac:(nlia) Hhi)),
            (proj1 (pushBrR_shift base fc0 lo hi 0 2 0 R HR ltac:(nlia) Hhi)). reflexivity.
  - destruct (pushBrR_shift base fc0 lo hi (z1 + 1) a1 0 R HR ltac:(nlia) Hhi) as [HR1 HR1G].
    destruct (pushBrR_shift base fc0 (lo + 1) hi 0 2 0 _ HR1G ltac:(nlia) Hhi) as [HR2 _].
    rewrite (proj1 (pushBrL_shift base fc0 lo hi 0 1 0 L HL ltac:(nlia) Hhi)), HR1, HR2. reflexivity.
  - reflexivity.
  - rewrite (proj1 (pushBrR_shift base fc0 lo hi 0 0 0 R HR ltac:(nlia) Hhi)). reflexivity.
Qed.

Lemma HasRefEnd_sweepAL4 : forall L R, HasRefEnd (sweepAL4 L R).(sw_R) -> HasRefEnd R.
Proof.
  induction L as [|zl al kl Lr IH| | |]; intros R H; cbn [sweepAL4 sw_R] in H; try exact H.
  destruct R; [exact H| | | |];
    (destruct (eq1 zl && eq1 al); [apply IH, HasRefEnd_pushBrR in H; exact H|];
     destruct (eq1 zl && eq4 al && negb (isM4Pre _)); [apply IH, HasRefEnd_pushBrR in H; exact H|];
     destruct (eq1 zl && eq7 al && rHead0ArGe2 _); [apply IH, HasRefEnd_pushBrR in H; exact H | exact H]).
Qed.

Lemma HasRefEnd_tryAbsAL4 L R o :
  tryAbsAL4 L R = Some o -> HasRefEndOut o -> HasRefEnd R.
Proof.
  intros Ht H. destruct R as [|zr ar kr Rtl| | |]; try discriminate Ht.
  cbn [tryAbsAL4] in Ht. destruct (eq0 zr && (2 <=? ar)); [|discriminate Ht].
  destruct L as [|zl al kl Lr| | |]; try discriminate Ht.
  destruct (eq4 zl && eq1 al); [inversion Ht; subst; apply HasRefEnd_decTok in H; exact H|].
  destruct (eq4 zl && eq4 al); [inversion Ht; subst; apply HasRefEnd_decTok in H; exact H|].
  destruct (eq7 zl && eq1 al); [inversion Ht; subst; apply HasRefEnd_decTok in H; exact H|].
  destruct (eq1 zl && eq2 al && eq0 kl); [|discriminate Ht].
  destruct Lr as [|z2 a2 k2 Lr2| | |]; try discriminate Ht.
  destruct (eq2 z2 && eq1 a2); [inversion Ht; subst; apply HasRefEnd_decTok in H; exact H | discriminate Ht].
Qed.

Lemma HasRefEnd_stepAL4Core L R : HasRefEndOut (stepAL4Core L R) -> HasRefEnd R.
Proof.
  intro H. unfold stepAL4Core in H.
  assert (HswR : HasRefEnd (sweepAL4 L R).(sw_R)).
  { destruct (tryAbsAL4 (sweepAL4 L R).(sw_L) (sweepAL4 L R).(sw_R)) as [o|] eqn:Ha.
    - exact (HasRefEnd_tryAbsAL4 _ _ o Ha H).
    - exact (HasRefEnd_stepMicroAL 4 _ _ H). }
  exact (HasRefEnd_sweepAL4 L R HswR).
Qed.

Lemma m4ExitHead_1_wL_shift base fc0 k (Hk : 500 <= k) tl :
  m4ExitHead 1 (SWL (k + base) (shiftStack base fc0 tl)) =
    shiftStack base fc0 (m4ExitHead 1 (SWL k tl)).
Proof.
  assert (H1 : forall km s, m4ExitHead 1 (SWL km s) =
    SBr 0 1 0 (SBr 1 1 0 (SBr 4 1 0 (SBr 1 1 0 (SBr 4 1 0 (SWL (km + 1) s))))))
    by (intros km s; unfold m4ExitHead; cbv zeta; change (1 + 3) with 4;
        cbn [pushBrL coalBr foldWL pushWL eq0 eq1 eq4 negb andb N.eqb Pos.eqb N.sub Pos.sub_mask];
        repeat f_equal; nlia).
  rewrite !H1. cbn [shiftStack]. rewrite shiftK_of_ge by nlia.
  do 6 f_equal. nlia.
Qed.

Lemma parseWallL1R_shift base fc0 s :
  match parseWallL1R s, parseWallL1R (shiftStack base fc0 s) with
  | WL1RNone, WL1RNone => True
  | WL1RSome t1, WL1RSome t2 => t2 = shiftStack base fc0 t1
  | _, _ => False
  end.
Proof.
  destruct s as [|z1 a1 k1 [|z2 a2 k2 [|z3 a3 k3 [|z4 a4 k4 [|z5 a5 k5 tail| | |]| | |]| | |]| | |]| | |];
    cbn [shiftStack parseWallL1R]; try exact I.
  destruct (_ && _); [reflexivity | exact I].
Qed.

Lemma m4ExitHead_shift base fc0 lo hi al L0
    (HL : GoodS lo hi L0) (Hlo : lo + 10 < 500) (Hhi : 500 <= hi) :
  m4ExitHead al (shiftStack base fc0 L0) = shiftStack base fc0 (m4ExitHead al L0).
Proof.
  unfold m4ExitHead; cbv zeta.
  destruct (pushBrL_shift base fc0 lo hi 1 (al + 3) 0 L0 HL ltac:(nlia) Hhi) as [H1 H1G].
  destruct (pushBrL_shift base fc0 (lo + 1) hi 1 1 0 _ H1G ltac:(nlia) Hhi) as [H2 H2G].
  destruct (pushBrL_shift base fc0 (lo + 1 + 1) hi 4 1 0 _ H2G ltac:(nlia) Hhi) as [H3 H3G].
  destruct (pushBrL_shift base fc0 (lo + 1 + 1 + 1) hi 1 1 1 _ H3G ltac:(nlia) Hhi) as [H4 H4G].
  destruct (pushBrL_shift base fc0 (lo + 1 + 1 + 1 + 1) hi 4 1 0 _ H4G ltac:(nlia) Hhi) as [H5 H5G].
  destruct (pushBrL_shift base fc0 (lo + 1 + 1 + 1 + 1 + 1) hi 1 1 0 _ H5G ltac:(nlia) Hhi) as [H6 H6G].
  destruct (pushBrL_shift base fc0 (lo + 1 + 1 + 1 + 1 + 1 + 1) hi 4 1 0 _ H6G ltac:(nlia) Hhi) as [H7 H7G].
  destruct (pushBrL_shift base fc0 (lo + 1 + 1 + 1 + 1 + 1 + 1 + 1) hi 1 1 0 _ H7G ltac:(nlia) Hhi) as [H8 H8G].
  destruct (pushBrL_shift base fc0 (lo + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) hi 0 1 0 _ H8G ltac:(nlia) Hhi) as [H9 _].
  rewrite H1, H2, H3, H4, H5, H6, H7, H8, H9. reflexivity.
Qed.

Lemma pushWLOpt_shift_big_eq base fc0 lo hi km s
    (Hs : AllSmall lo s) (Hlo : lo < 500) (Hkm : hi <= km) (Hhi : 501 <= hi) :
  pushWLOpt (km + base) (shiftStack base fc0 s) = shiftStack base fc0 (pushWLOpt km s).
Proof.
  unfold pushWLOpt.
  destruct (eq0_spec (km + base)) as [H0|H0]; [nlia|].
  destruct (eq0_spec km) as [H1|H1]; [nlia|].
  destruct s as [|z a k t|k t|k t|fc]; cbn [shiftStack pushWL].
  - rewrite (shiftK_of_ge base (km - 1)) by nlia. f_equal; nlia.
  - rewrite (shiftK_of_ge base (km - 1)) by nlia. f_equal; nlia.
  - cbn [AllSmall] in Hs. destruct Hs as [Hk _].
    rewrite (shiftK_of_lt base k) by nlia.
    rewrite (shiftK_of_ge base (k + (km - 1) + 1)) by nlia.
    f_equal; nlia.
  - rewrite (shiftK_of_ge base (km - 1)) by nlia. f_equal; nlia.
  - rewrite (shiftK_of_ge base (km - 1)) by nlia. f_equal; nlia.
Qed.

Lemma finishWallM4Exit_shift base fc0 lo hi km_wR Rrest
    (Hk : km_wR <= lo \/ hi <= km_wR) (HR : GoodS lo hi Rrest)
    (Hlo : lo + lo + 15 < 500) (Hhi : 502 <= hi) :
  sameOutShape base fc0 (finishWallM4Exit km_wR Rrest)
    (finishWallM4Exit (shiftK base km_wR) (shiftStack base fc0 Rrest)).
Proof.
  destruct (pushBrR_shift base fc0 lo hi 0 0 0 Rrest HR ltac:(nlia) ltac:(nlia)) as [HR1 HR1G].
  destruct (pushBrR_shift base fc0 (lo + 1) hi 1 5 0 _ HR1G ltac:(nlia) ltac:(nlia)) as [HR2 HR2G].
  destruct (pushBrR_shift base fc0 (lo + 1 + 1) hi 0 2 0 _ HR2G ltac:(nlia) ltac:(nlia)) as [HR3 _].
  assert (HL1eq : pushBrL 1 1 1 (pushBrL 4 1 0 (pushBrL 1 1 0 (pushBrL 1 5 0 SNil))) = wallTail) by reflexivity.
  assert (HL1sh : shiftStack base fc0 wallTail = wallTail) by reflexivity.
  assert (Hwt : isWallTail wallTail = true) by reflexivity.
  pose proof (AllSmall_of_isWallTail wallTail Hwt) as HL1sm.
  destruct Hk as [Hklo | Hkhi].
  - rewrite shiftK_of_lt by nlia. unfold finishWallM4Exit, sameOutShape; cbv zeta.
    destruct (eq0_spec km_wR) as [->|Hkm0]; cbn [outToBS shiftBS].
    + pose proof (m4ExitHead_shift base fc0 0 500 2 SNil I ltac:(nlia) ltac:(nlia)) as Hm4.
      cbn [shiftStack] in Hm4. rewrite HR1, HR2, HR3, Hm4. reflexivity.
    + rewrite HL1eq.
      assert (HL2 : pushWLOpt (km_wR - 1) wallTail = shiftStack base fc0 (pushWLOpt (km_wR - 1) wallTail) /\
                    GoodS km_wR hi (pushWLOpt (km_wR - 1) wallTail)).
      { unfold pushWLOpt. destruct (eq0_spec (km_wR - 1)) as [H1|H1].
        - split; [exact (eq_sym HL1sh) | apply AllSmall_toGoodS; eapply AllSmall_mono; [|exact HL1sm]; nlia].
        - destruct (pushWL_shift base fc0 0 hi (km_wR - 1 - 1) wallTail (AllSmall_toGoodS 0 hi wallTail HL1sm) ltac:(nlia) ltac:(nlia)) as [Hp1 Hp2].
          rewrite HL1sh in Hp1. split; [exact Hp1 | eapply GoodS_mono; [| |exact Hp2]; nlia]. }
      destruct HL2 as [HL2eq HL2G].
      pose proof (m4ExitHead_shift base fc0 km_wR hi 1 (pushWLOpt (km_wR - 1) wallTail) HL2G ltac:(nlia) ltac:(nlia)) as Hm4.
      rewrite HR1, HR2, HR3, <- Hm4, <- HL2eq. reflexivity.
  - rewrite shiftK_of_ge by nlia. unfold finishWallM4Exit, sameOutShape; cbv zeta.
    destruct (eq0_spec (km_wR + base)) as [H0|H0]; [nlia|].
    destruct (eq0_spec km_wR) as [H1|H1]; [nlia|].
    cbn [outToBS shiftBS]. rewrite HL1eq.
    replace (km_wR + base - 1) with ((km_wR - 1) + base) by nlia.
    destruct (pushWLOpt_shift_big base fc0 0 (hi - 1) (km_wR - 1) wallTail HL1sm ltac:(nlia) ltac:(nlia) Hwt) as [Hp1 Hp2].
    rewrite HL1sh in Hp1.
    pose proof (m4ExitHead_shift base fc0 0 (hi - 1 - 1) 1 (pushWLOpt (km_wR - 1) wallTail) Hp2 ltac:(nlia) ltac:(nlia)) as Hm4.
    rewrite Hp1, Hm4, HR1, HR2, HR3. reflexivity.
Qed.

Lemma tryWallL1_shift base fc0 lo hi L R
    (HR : GoodS lo hi R) (Hlo : lo + lo + 20 < 500) (Hhi : 502 <= hi) :
  match tryWallL1 L R, tryWallL1 (shiftStack base fc0 L) (shiftStack base fc0 R) with
  | None, None => True
  | Some o, Some o' => sameOutShape base fc0 o o'
  | _, _ => False
  end.
Proof.
  unfold tryWallL1. rewrite isWallL1_shift. destruct (isWallL1 L); [|exact I].
  pose proof (parseWallL1R_shift base fc0 R) as Hp.
  assert (HtailG : forall t, parseWallL1R R = WL1RSome t -> GoodS lo hi t).
  { intros t Ht.
    destruct R as [|z1 a1 k1 [|z2 a2 k2 [|z3 a3 k3 [|z4 a4 k4 [|z5 a5 k5 tl| | |]| | |]| | |]| | |]| | |];
      try discriminate Ht.
    cbn [parseWallL1R] in Ht. destruct (_ && _); [inversion Ht; subst; exact HR | discriminate Ht]. }
  destruct (parseWallL1R R) as [|t1] eqn:H1;
    destruct (parseWallL1R (shiftStack base fc0 R)) as [|t2] eqn:H2;
    try exact I; try contradiction.
  subst t2. pose proof (HtailG t1 eq_refl) as HtG.
  destruct t1 as [|z a k tl|km tl|km Rrest|fc]; cbn [shiftStack].
  - pose proof (finishWallM4Exit_shift base fc0 lo hi 0 SNil ltac:(left; nlia) HtG ltac:(nlia) Hhi) as Hf.
    rewrite shiftK_of_lt in Hf by nlia. exact Hf.
  - pose proof (finishWallM4Exit_shift base fc0 lo hi 0 (SBr z a k tl) ltac:(left; nlia) HtG ltac:(nlia) Hhi) as Hf.
    rewrite shiftK_of_lt in Hf by nlia. exact Hf.
  - pose proof (finishWallM4Exit_shift base fc0 lo hi 0 (SWL km tl) ltac:(left; nlia) HtG ltac:(nlia) Hhi) as Hf.
    rewrite shiftK_of_lt in Hf by nlia. exact Hf.
  - cbn [GoodS] in HtG. destruct HtG as [Hk HRr].
    replace (shiftK base km + 1) with (shiftK base (km + 1)).
    + exact (finishWallM4Exit_shift base fc0 (lo + 1) hi (km + 1) Rrest
               ltac:(destruct Hk; [left; nlia | right; nlia])
               (GoodS_mono lo (lo + 1) hi hi Rrest ltac:(nlia) ltac:(nlia) HRr) ltac:(nlia) Hhi).
    + destruct Hk as [Hklo|Hkhi];
        [rewrite !shiftK_of_lt by nlia; reflexivity
        |rewrite !shiftK_of_ge by nlia; nlia].
  - pose proof (finishWallM4Exit_shift base fc0 lo hi 0 (SFCR fc) ltac:(left; nlia) HtG ltac:(nlia) Hhi) as Hf.
    rewrite shiftK_of_lt in Hf by nlia. exact Hf.
Qed.

Lemma tryWallM4_shift base fc0 lo hi L R
    (HR : GoodS lo hi R) (Hlo : lo + lo + 20 < 500) (Hhi : 503 <= hi) :
  match tryWallM4 L R, tryWallM4 (shiftStack base fc0 L) (shiftStack base fc0 R) with
  | None, None => True
  | Some o, Some o' => sameOutShape base fc0 o o'
  | _, _ => False
  end.
Proof.
  destruct L; try exact I.
  destruct R as [|zr ar kr [| | |km Rrest|]| | |]; try exact I.
  cbn [GoodS] in HR. destruct HR as [Hk HRr].
  cbn [shiftStack tryWallM4].
  destruct Hk as [Hklo | Hkhi].
  - rewrite shiftK_of_lt by nlia.
    destruct (eq0 zr && eq3 ar && eq0 kr && negb (eq0 km)); [|exact I].
    pose proof (finishWallM4Exit_shift base fc0 lo hi (km - 1) Rrest ltac:(left; nlia) HRr ltac:(nlia) ltac:(nlia)) as Hf.
    rewrite shiftK_of_lt in Hf by nlia. exact Hf.
  - rewrite shiftK_of_ge by nlia.
    destruct (eq0_spec (km + base)) as [H0|H0]; [nlia|].
    destruct (eq0_spec km) as [H1|H1]; [nlia|].
    cbn [negb]. destruct (eq0 zr && eq3 ar && eq0 kr); cbn [andb]; [|exact I].
    replace (km + base - 1) with (shiftK base (km - 1)) by (rewrite shiftK_of_ge by nlia; nlia).
    exact (finishWallM4Exit_shift base fc0 lo (hi - 1) (km - 1) Rrest ltac:(right; nlia)
             (GoodS_mono lo lo hi (hi - 1) Rrest ltac:(nlia) ltac:(nlia) HRr) ltac:(nlia) ltac:(nlia)).
Qed.

Lemma popBr1_shift_ne2 base fc0
    (Hfc0 : FChainOK fc0) (Hc0 : fcCOut fc0 = 141)
    (Ha0 : fcTopAr fc0 = 5) (Hr0 : fcTopRm1 fc0 = 7)
    lo hi s (Hsok : StackOK s) (Hs : GoodS lo hi s) (Hlo : lo < 500) (Hhi : 501 <= hi)
    zp ap Rr (Hp : popBr1 s = PopOk zp ap Rr) (Hzp : eq2 zp = false) :
  match popBr1 (shiftStack base fc0 s) with
  | PopEmpty => True
  | PopOk z _ _ => eq2 z = false
  end.
Proof.
  destruct s as [| | | |fcd].
  - discriminate Hp.
  - destruct (popBr1_shift base fc0 Hfc0 Hc0 Ha0 Hr0 lo hi _ Hsok Hs Hlo Hhi ltac:(intros fc H; discriminate H)) as [Hps _].
    rewrite Hps, Hp. exact Hzp.
  - destruct (popBr1_shift base fc0 Hfc0 Hc0 Ha0 Hr0 lo hi _ Hsok Hs Hlo Hhi ltac:(intros fc H; discriminate H)) as [Hps _].
    rewrite Hps, Hp. exact Hzp.
  - destruct (popBr1_shift base fc0 Hfc0 Hc0 Ha0 Hr0 lo hi _ Hsok Hs Hlo Hhi ltac:(intros fc H; discriminate H)) as [Hps _].
    rewrite Hps, Hp. exact Hzp.
  - cbn [shiftStack]. destruct (popBr1 (SFCR (shiftFC fc0 fcd))) as [|z' a' t'] eqn:Hp'; [exact I|].
    exact (hnot2_popBr1_fcR _ _ _ _ Hp').
Qed.

Lemma tryRetAL0_shift base fc0
    (Hfc0 : FChainOK fc0) (Hc0 : fcCOut fc0 = 141)
    (Ha0 : fcTopAr fc0 = 5) (Hr0 : fcTopRm1 fc0 = 7)
    lo hi L R (HRok : StackOK R) (HL : GoodS lo hi L) (HR : GoodS lo hi R)
    (Hlo : lo + 6 < 500) (Hhi : 501 <= hi)
    (HrefOut : forall o, tryRetAL0 L R = Some o -> HasRefEndOut o) :
  match tryRetAL0 L R, tryRetAL0 (shiftStack base fc0 L) (shiftStack base fc0 R) with
  | None, None => True
  | Some o, Some o' => sameOutShape base fc0 o o'
  | _, _ => False
  end.
Proof.
  destruct R as [|zr0 ar0 kr0 R1| | |]; try exact I.
  cbn [StackOK GoodS] in HRok, HR. cbn [shiftStack tryRetAL0] in HrefOut |- *.
  destruct (eq0 zr0 && eq9 ar0 && eq0 kr0).
  { destruct L as [|zl0 al0 kl0 Lt| | |]; try exact I.
    destruct R1 as [|zr1 ar1 kr1 Rt| | |]; try exact I.
    cbn [GoodS] in HL. cbn [shiftStack].
    destruct (eq2 zl0 && eq1 al0 && eq0 kl0 && eq2 zr1 && eq0 ar1); [|exact I].
    unfold sameOutShape; cbn [outToBS shiftBS]; cbv zeta. rewrite decTok_shift.
    destruct (pushBrL_shift base fc0 lo hi 1 1 0 Lt HL ltac:(nlia) ltac:(nlia)) as [H1 H1G].
    destruct (pushBrL_shift base fc0 (lo + 1) hi 2 1 0 _ H1G ltac:(nlia) ltac:(nlia)) as [H2 H2G].
    destruct (pushBrL_shift base fc0 (lo + 1 + 1) hi 1 2 0 _ H2G ltac:(nlia) ltac:(nlia)) as [H3 _].
    rewrite H1, H2, H3. reflexivity. }
  destruct (eq0 zr0 && eq2 ar0 && eq0 kr0).
  { destruct L as [|zl0 al0 kl0 [|zl1 al1 kl1 Lt| | |]| | |]; try exact I.
    destruct R1 as [|zr1 ar1 kr1 [|zr2 ar2 kr2 Rt| | |]| | |]; try exact I.
    cbn [GoodS] in HR. cbn [shiftStack].
    destruct (eq3 zl0 && eq2 al0 && eq0 kl0 && eq1 zl1 && eq1 zr1 && eq0 ar1 && eq0 kr1 && eq2 zr2 && eq0 ar2); [|exact I].
    unfold sameOutShape; cbn [outToBS shiftBS]; cbv zeta. rewrite !decTok_shift.
    destruct (pushBrR_shift base fc0 lo hi 0 0 0 _ (GoodS_decTok lo hi 2 0 kr2 Rt HR) ltac:(nlia) ltac:(nlia)) as [H1 H1G].
    destruct (pushBrR_shift base fc0 (lo + 1) hi 0 2 0 _ H1G ltac:(nlia) ltac:(nlia)) as [H2 H2G].
    destruct (pushBrR_shift base fc0 (lo + 1 + 1) hi 2 8 0 _ H2G ltac:(nlia) ltac:(nlia)) as [H3 H3G].
    destruct (pushBrR_shift base fc0 (lo + 1 + 1 + 1) hi 0 0 0 _ H3G ltac:(nlia) ltac:(nlia)) as [H4 _].
    rewrite H1, H2, H3, H4. reflexivity. }
  destruct (eq0 zr0 && eq0 ar0 && eq0 kr0); [|exact I].
  destruct L as [|zl0 al0 kl0 L1| | |]; try exact I.
  cbn [shiftStack].
  destruct (eq2 zl0 && eq1 al0 && eq0 kl0).
  - destruct L1 as [|zl1 al1 kl1 Lt| | |]; try exact I.
    cbn [shiftStack]. destruct (eq1 zl1); [|exact I].
    destruct R1 as [|zr1 ar1 kr1 [|zr2 ar2 k20 Rt| | |]| | |]; try exact I.
    cbn [StackOK GoodS] in HRok, HR. cbn [shiftStack].
    destruct (eq2 zr1 && eq3 ar1 && eq0 kr1 && eq2 zr2 && eq0 ar2).
    + cbv zeta in HrefOut |- *.
      assert (HdtOk : StackOK (decTok 2 0 k20 Rt)) by (apply decTok_ok, HRok).
      assert (HdtG : GoodS lo hi (decTok 2 0 k20 Rt)) by (apply GoodS_decTok, HR).
      rewrite decTok_shift.
      destruct (popBr1 (decTok 2 0 k20 Rt)) as [|zp ap Rr] eqn:Hp.
      * destruct (popBr1_shift base fc0 Hfc0 Hc0 Ha0 Hr0 lo hi _ HdtOk HdtG ltac:(nlia) Hhi
                    (fun fc Hfc => False_rect _ (popBr1_fcR_ne_empty fc (eq_trans (f_equal popBr1 (eq_sym Hfc)) Hp))))
          as [Hps1 _].
        rewrite Hps1, Hp. exact I.
      * destruct (eq2 zp) eqn:Hzp.
        -- specialize (HrefOut _ eq_refl). cbn [HasRefEndOut] in HrefOut.
           repeat apply HasRefEnd_pushBrR in HrefOut.
           destruct (HasRefEnd_popBr1 _ zp ap Rr Hp HrefOut) as [_ Hdeep].
           destruct (popBr1_shift base fc0 Hfc0 Hc0 Ha0 Hr0 lo hi _ HdtOk HdtG ltac:(nlia) Hhi Hdeep) as [Hps1 Hps2].
           rewrite Hps1, Hp. cbn [shiftPop]. rewrite Hzp.
           unfold sameOutShape; cbn [outToBS shiftBS]. rewrite decTok_shift.
           destruct (pushBrR_shift base fc0 lo (hi - 1) 0 ap 0 Rr (Hps2 zp ap Rr Hp) ltac:(nlia) ltac:(nlia)) as [H1 H1G].
           destruct (pushBrR_shift base fc0 (lo + 1) (hi - 1) 0 2 0 _ H1G ltac:(nlia) ltac:(nlia)) as [H2 H2G].
           destruct (pushBrR_shift base fc0 (lo + 1 + 1) (hi - 1) 2 8 0 _ H2G ltac:(nlia) ltac:(nlia)) as [H3 H3G].
           destruct (pushBrR_shift base fc0 (lo + 1 + 1 + 1) (hi - 1) 2 0 0 _ H3G ltac:(nlia) ltac:(nlia)) as [H4 H4G].
           destruct (pushBrR_shift base fc0 (lo + 1 + 1 + 1 + 1) (hi - 1) 0 0 0 _ H4G ltac:(nlia) ltac:(nlia)) as [H5 _].
           rewrite H1, H2, H3, H4, H5. reflexivity.
        -- pose proof (popBr1_shift_ne2 base fc0 Hfc0 Hc0 Ha0 Hr0 lo hi _ HdtOk HdtG ltac:(nlia) Hhi zp ap Rr Hp Hzp) as Hst.
           destruct (popBr1 (shiftStack base fc0 (decTok 2 0 k20 Rt))) as [|z' a' t']; [exact I | rewrite Hst; exact I].
    + destruct (eq2 zr1 && eq5 ar1 && eq0 kr1 && eq0 zr2 && eq0 ar2 && eq0 k20); [|exact I].
      destruct Rt as [|zr3 ar3 k20' Rt2| | |]; try exact I.
      cbn [StackOK GoodS] in HRok, HR. cbn [shiftStack].
      destruct (eq2 zr3 && eq0 ar3); [|exact I].
      cbv zeta in HrefOut |- *.
      assert (HdtOk : StackOK (decTok 2 0 k20' Rt2)) by (apply decTok_ok, HRok).
      assert (HdtG : GoodS lo hi (decTok 2 0 k20' Rt2)) by (apply GoodS_decTok, HR).
      rewrite decTok_shift.
      destruct (popBr1 (decTok 2 0 k20' Rt2)) as [|zp ap Rr] eqn:Hp.
      * destruct (popBr1_shift base fc0 Hfc0 Hc0 Ha0 Hr0 lo hi _ HdtOk HdtG ltac:(nlia) Hhi
                    (fun fc Hfc => False_rect _ (popBr1_fcR_ne_empty fc (eq_trans (f_equal popBr1 (eq_sym Hfc)) Hp))))
          as [Hps1 _].
        rewrite Hps1, Hp. exact I.
      * destruct (eq2 zp) eqn:Hzp.
        -- specialize (HrefOut _ eq_refl). cbn [HasRefEndOut] in HrefOut.
           repeat apply HasRefEnd_pushBrR in HrefOut.
           destruct (HasRefEnd_popBr1 _ zp ap Rr Hp HrefOut) as [_ Hdeep].
           destruct (popBr1_shift base fc0 Hfc0 Hc0 Ha0 Hr0 lo hi _ HdtOk HdtG ltac:(nlia) Hhi Hdeep) as [Hps1 Hps2].
           rewrite Hps1, Hp. cbn [shiftPop]. rewrite Hzp.
           unfold sameOutShape; cbn [outToBS shiftBS]. rewrite decTok_shift.
           destruct (pushBrR_shift base fc0 lo (hi - 1) 0 ap 0 Rr (Hps2 zp ap Rr Hp) ltac:(nlia) ltac:(nlia)) as [H1 H1G].
           destruct (pushBrR_shift base fc0 (lo + 1) (hi - 1) 0 2 1 _ H1G ltac:(nlia) ltac:(nlia)) as [H2 H2G].
           destruct (pushBrR_shift base fc0 (lo + 1 + 1) (hi - 1) 2 8 0 _ H2G ltac:(nlia) ltac:(nlia)) as [H3 H3G].
           destruct (pushBrR_shift base fc0 (lo + 1 + 1 + 1) (hi - 1) 2 0 0 _ H3G ltac:(nlia) ltac:(nlia)) as [H4 H4G].
           destruct (pushBrR_shift base fc0 (lo + 1 + 1 + 1 + 1) (hi - 1) 0 0 0 _ H4G ltac:(nlia) ltac:(nlia)) as [H5 _].
           rewrite H1, H2, H3, H4, H5. reflexivity.
        -- pose proof (popBr1_shift_ne2 base fc0 Hfc0 Hc0 Ha0 Hr0 lo hi _ HdtOk HdtG ltac:(nlia) Hhi zp ap Rr Hp Hzp) as Hst.
           destruct (popBr1 (shiftStack base fc0 (decTok 2 0 k20' Rt2))) as [|z' a' t']; [exact I | rewrite Hst; exact I].
  - destruct (eq2 zl0 && eq4 al0); [|exact I].
    destruct R1 as [|zr1 ar1 k20 Rt| | |]; try exact I.
    cbn [StackOK GoodS] in HRok, HR. cbn [shiftStack].
    destruct (eq2 zr1 && eq0 ar1); [|exact I].
    assert (HdtOk : StackOK (decTok 2 0 k20 Rt)) by (apply decTok_ok, HRok).
    assert (HdtG : GoodS lo hi (decTok 2 0 k20 Rt)) by (apply GoodS_decTok, HR).
    rewrite decTok_shift.
    destruct (popBr1 (decTok 2 0 k20 Rt)) as [|zp ap Rr] eqn:Hp.
    + destruct (popBr1_shift base fc0 Hfc0 Hc0 Ha0 Hr0 lo hi _ HdtOk HdtG ltac:(nlia) Hhi
                  (fun fc Hfc => False_rect _ (popBr1_fcR_ne_empty fc (eq_trans (f_equal popBr1 (eq_sym Hfc)) Hp))))
        as [Hps1 _].
      rewrite Hps1, Hp. exact I.
    + destruct (eq2 zp) eqn:Hzp.
      * specialize (HrefOut _ eq_refl). cbn [HasRefEndOut] in HrefOut.
        repeat apply HasRefEnd_pushBrR in HrefOut.
        destruct (HasRefEnd_popBr1 _ zp ap Rr Hp HrefOut) as [_ Hdeep].
        destruct (popBr1_shift base fc0 Hfc0 Hc0 Ha0 Hr0 lo hi _ HdtOk HdtG ltac:(nlia) Hhi Hdeep) as [Hps1 Hps2].
        rewrite Hps1, Hp. cbn [shiftPop]. rewrite Hzp.
        unfold sameOutShape; cbn [outToBS shiftBS]; cbv zeta. rewrite decTok_shift.
        destruct (pushBrR_shift base fc0 lo (hi - 1) 0 ap 0 Rr (Hps2 zp ap Rr Hp) ltac:(nlia) ltac:(nlia)) as [H1 H1G].
        destruct (pushBrR_shift base fc0 (lo + 1) (hi - 1) 2 5 0 _ H1G ltac:(nlia) ltac:(nlia)) as [H2 H2G].
        destruct (pushBrR_shift base fc0 (lo + 1 + 1) (hi - 1) 0 0 0 _ H2G ltac:(nlia) ltac:(nlia)) as [H3 _].
        rewrite H1, H2, H3. reflexivity.
      * pose proof (popBr1_shift_ne2 base fc0 Hfc0 Hc0 Ha0 Hr0 lo hi _ HdtOk HdtG ltac:(nlia) Hhi zp ap Rr Hp Hzp) as Hst.
        destruct (popBr1 (shiftStack base fc0 (decTok 2 0 k20 Rt))) as [|z' a' t']; [exact I | rewrite Hst; exact I].
Qed.

Lemma parseM4L_shift base fc0 s :
  match parseM4L s, parseM4L (shiftStack base fc0 s) with
  | M4LNone, M4LNone => True
  | M4LSome al1 m41 L1, M4LSome al2 m42 L2 => al2 = al1 /\ m42 = m41 /\ L2 = shiftStack base fc0 L1
  | _, _ => False
  end.
Proof.
  destruct s as [|z1 a1 k1 [|z2 a2 k2 [|z3 a3 k3 [|z4 a4 k4 [|z5 a5 k5 [|z6 a6 k6 [|z7 al m4 Lrest| | |]| | |]| | |]| | |]| | |]| | |]| | |];
    cbn [shiftStack parseM4L]; try exact I.
  destruct (_ && _); [repeat split | exact I].
Qed.

Definition al0OdomOk (Ls Rs : Stack) : bool :=
  match Rs with
  | SBr zr ar kr Rtl =>
      if eq0 zr && eq2 ar && eq0 kr then
        match Ls with
        | SBr zl0 al0 kl0 Ltail =>
            if eq0 zl0 && eq1 al0 && eq0 kl0 && isNonNilStack Ltail then
              odomTraceOk Rtl OMNone Ltail false &&
              let od := sweepOdom1 Rtl OMNone Ltail false in
              bigWLWallOk od.(od_L) && bigWLWallOk od.(od_R) &&
              ((maxSmallW od.(od_L) + 10) <? 500) && ((maxSmallW od.(od_R) + 10) <? 500) &&
              (505 <=? minBigW od.(od_L)) && (505 <=? minBigW od.(od_R))
            else true
        | _ => true
        end
      else true
  | _ => true
  end.

Lemma tryFastAL0_shift base fc0
    (Hfc0 : FChainOK fc0) (Hc0 : fcCOut fc0 = 141)
    (Ha0 : fcTopAr fc0 = 5) (Hr0 : fcTopRm1 fc0 = 7)
    lo hi L R (HRok : StackOK R) (HL : GoodS lo hi L) (HR : GoodS lo hi R)
    (Hsm : AllSmall lo L \/ AllSmall lo R)
    (Hlo : lo + lo + stackLen L + 25 < 500) (Hhi : 505 <= hi)
    (HLnf : NoFCR L) (HodOk : al0OdomOk L R = true)
    (HrefOut : forall o, tryFastAL0 L R = Some o -> HasRefEndOut o) :
  match tryFastAL0 L R, tryFastAL0 (shiftStack base fc0 L) (shiftStack base fc0 R) with
  | None, None => True
  | Some o, Some o' => sameOutShape base fc0 o o'
  | _, _ => False
  end.
Proof.
  unfold tryFastAL0 in HrefOut |- *.
  pose proof (tryWallL1_shift base fc0 lo hi L R HR ltac:(nlia) ltac:(nlia)) as Hw1.
  destruct (tryWallL1 L R) as [o1|] eqn:H1;
    destruct (tryWallL1 (shiftStack base fc0 L) (shiftStack base fc0 R)) as [o1'|] eqn:H1';
    try contradiction; [exact Hw1|].
  pose proof (tryWallM4_shift base fc0 lo hi L R HR ltac:(nlia) ltac:(nlia)) as Hw4.
  destruct (tryWallM4 L R) as [o2|] eqn:H2;
    destruct (tryWallM4 (shiftStack base fc0 L) (shiftStack base fc0 R)) as [o2'|] eqn:H2';
    try contradiction; [exact Hw4|].
  pose proof (tryRetAL0_shift base fc0 Hfc0 Hc0 Ha0 Hr0 lo hi L R HRok HL HR ltac:(nlia) ltac:(nlia)
                ltac:(intros o Ho; apply HrefOut; rewrite Ho; reflexivity)) as Hret.
  destruct (tryRetAL0 L R) as [o3|] eqn:H3;
    destruct (tryRetAL0 (shiftStack base fc0 L) (shiftStack base fc0 R)) as [o3'|] eqn:H3';
    try contradiction; [exact Hret|].
  destruct R as [|zr ar kr Rtl| | |]; try exact I.
  cbn [StackOK GoodS] in HRok, HR. cbn [shiftStack].
  destruct (eq0 zr && eq2 ar && eq2 kr) eqn:Hm4.
  - pose proof (parseM4L_shift base fc0 L) as Hpl.
    pose proof (parseM4R_shift base fc0 Rtl) as Hpr.
    assert (HLrestG : forall al m4 Lrest, parseM4L L = M4LSome al m4 Lrest -> GoodS lo hi Lrest /\ (AllSmall lo L -> AllSmall lo Lrest)).
    { intros al m4 Lrest Hp.
      destruct L as [|z1 a1 k1 [|z2 a2 k2 [|z3 a3 k3 [|z4 a4 k4 [|z5 a5 k5 [|z6 a6 k6 [|z7 al' m4' lr| | |]| | |]| | |]| | |]| | |]| | |]| | |];
        try discriminate Hp.
      cbn [parseM4L] in Hp. destruct (_ && _) in Hp; [inversion Hp; subst; split; [exact HL | exact id] | discriminate Hp]. }
    assert (HRrestG : forall km Rrest, parseM4R Rtl = M4RSome km Rrest -> (km <= lo \/ hi <= km) /\ GoodS lo hi Rrest /\ (AllSmall lo (SBr zr ar kr Rtl) -> km <= lo)).
    { intros km Rrest Hp.
      destruct Rtl as [|z1 a1 k1 [|z2 a2 k2 [|z3 a3 k3 [| | |k rr|]| | |]| | |]| | |]; try discriminate Hp.
      cbn [parseM4R] in Hp. destruct (_ && _) in Hp; [|discriminate Hp].
      inversion Hp; subst. cbn [GoodS] in HR. destruct HR as [Hk Hrr].
      repeat split; [exact Hk | exact Hrr | intro Hs; exact (proj1 Hs)]. }
    destruct (parseM4L L) as [|al m4 Lrest] eqn:Hl1;
      destruct (parseM4L (shiftStack base fc0 L)) as [|al' m4' Lrest'] eqn:Hl2;
      try exact I; try contradiction.
    destruct Hpl as [-> [-> ->]].
    destruct (parseM4R Rtl) as [|km Rrest] eqn:Hr1;
      destruct (parseM4R (shiftStack base fc0 Rtl)) as [|km' Rrest'] eqn:Hr2;
      try exact I; try contradiction.
    destruct Hpr as [-> ->].
    destruct (HLrestG al m4 Lrest eq_refl) as [HLrg HLrs].
    destruct (HRrestG km Rrest eq_refl) as [Hkm [HRrg HRrs]].
    unfold sameOutShape; cbn [outToBS shiftBS]; cbv zeta. rewrite decTok_shift.
    assert (HL0g : GoodS lo hi (decTok 4 al m4 Lrest)) by (apply GoodS_decTok, HLrg).
    destruct (pushBrL_shift base fc0 lo hi 1 (al + 3) 0 _ HL0g ltac:(nlia) ltac:(nlia)) as [Hp1 Hp1G].
    destruct (pushBrL_shift base fc0 (lo + 1) hi 1 1 0 _ Hp1G ltac:(nlia) ltac:(nlia)) as [Hp2 Hp2G].
    destruct (pushBrL_shift base fc0 (lo + 1 + 1) hi 4 1 0 _ Hp2G ltac:(nlia) ltac:(nlia)) as [Hp3 Hp3G].
    destruct (pushBrL_shift base fc0 (lo + 1 + 1 + 1) hi 1 1 1 _ Hp3G ltac:(nlia) ltac:(nlia)) as [Hp4 Hp4G].
    rewrite Hp1, Hp2, Hp3, Hp4.
    destruct (pushBrR_shift base fc0 lo hi 0 0 0 Rrest HRrg ltac:(nlia) ltac:(nlia)) as [HR1 HR1G].
    destruct (pushBrR_shift base fc0 (lo + 1) hi 1 5 0 _ HR1G ltac:(nlia) ltac:(nlia)) as [HR2 HR2G].
    destruct (pushBrR_shift base fc0 (lo + 1 + 1) hi 0 2 0 _ HR2G ltac:(nlia) ltac:(nlia)) as [HR3 _].
    rewrite HR1, HR2, HR3.
    set (L1 := pushBrL 1 1 1 (pushBrL 4 1 0 (pushBrL 1 1 0 (pushBrL 1 (al + 3) 0 (decTok 4 al m4 Lrest))))).
    destruct Hkm as [Hklo | Hkhi].
    + rewrite shiftK_of_lt by nlia.
      assert (HL2 : pushWLOpt km (shiftStack base fc0 L1) = shiftStack base fc0 (pushWLOpt km L1) /\
                    GoodS (lo + 4 + km) hi (pushWLOpt km L1)).
      { unfold pushWLOpt. destruct (eq0_spec km) as [->|Hkm0].
        - split; [reflexivity | eapply GoodS_mono; [| |exact Hp4G]; nlia].
        - destruct (pushWL_shift base fc0 (lo + 1 + 1 + 1 + 1) hi (km - 1) L1 Hp4G ltac:(nlia) ltac:(nlia)) as [Hpw1 Hpw2].
          split; [exact Hpw1 | eapply GoodS_mono; [| |exact Hpw2]; nlia]. }
      destruct HL2 as [HL2eq HL2G].
      rewrite HL2eq, (m4ExitHead_shift base fc0 (lo + 4 + km) hi 1 (pushWLOpt km L1) HL2G ltac:(nlia) ltac:(nlia)).
      reflexivity.
    + assert (HLsm : AllSmall lo L) by (destruct Hsm as [HsmL|HsmR]; [exact HsmL | pose proof (HRrs HsmR); nlia]).
      assert (HL1sm : AllSmall (lo + 4) L1)
        by (eapply AllSmall_mono; [|apply AllSmall_pushBrL, AllSmall_pushBrL, AllSmall_pushBrL, AllSmall_pushBrL, AllSmall_decTok, HLrs, HLsm]; nlia).
      rewrite shiftK_of_ge by nlia.
      rewrite (pushWLOpt_shift_big_eq base fc0 (lo + 4) hi km L1 HL1sm ltac:(nlia) Hkhi ltac:(nlia)).
      unfold pushWLOpt. destruct (eq0_spec km) as [Hkm0|Hkm0]; [nlia|].
      clearbody L1.
      destruct L1 as [|z a k tl|k tl|k tl|fc1]; cbn [pushWL shiftStack].
      * rewrite (shiftK_of_ge base (km - 1)) by nlia.
        pose proof (m4ExitHead_1_wL_shift base fc0 (km - 1) ltac:(nlia) SNil) as Hw.
        cbn [shiftStack] in Hw. rewrite Hw. reflexivity.
      * rewrite (shiftK_of_ge base (km - 1)) by nlia.
        pose proof (m4ExitHead_1_wL_shift base fc0 (km - 1) ltac:(nlia) (SBr z a k tl)) as Hw.
        cbn [shiftStack] in Hw. rewrite Hw. reflexivity.
      * rewrite (shiftK_of_ge base (k + (km - 1) + 1)) by nlia.
        rewrite (m4ExitHead_1_wL_shift base fc0 (k + (km - 1) + 1) ltac:(nlia) tl). reflexivity.
      * rewrite (shiftK_of_ge base (km - 1)) by nlia.
        pose proof (m4ExitHead_1_wL_shift base fc0 (km - 1) ltac:(nlia) (SWR k tl)) as Hw.
        cbn [shiftStack] in Hw. rewrite Hw. reflexivity.
      * rewrite (shiftK_of_ge base (km - 1)) by nlia.
        pose proof (m4ExitHead_1_wL_shift base fc0 (km - 1) ltac:(nlia) (SFCR fc1)) as Hw.
        cbn [shiftStack] in Hw. rewrite Hw. reflexivity.
  - destruct (eq0 zr && eq2 ar && eq0 kr) eqn:Hod; [|exact I].
    destruct L as [|zl0 al0 kl0 Ltail| | |]; try exact I.
    cbn [GoodS NoFCR stackLen] in HL, HLnf, Hlo. cbn [shiftStack].
    rewrite isNonNilStack_shift.
    destruct (eq0 zl0 && eq1 al0 && eq0 kl0 && isNonNilStack Ltail) eqn:HL0; [|exact I].
    cbv zeta in HrefOut |- *.
    unfold al0OdomOk in HodOk. rewrite Hod, HL0 in HodOk. cbv zeta in HodOk.
    apply andb_true_iff in HodOk as [Htr HpostO].
    apply andb_true_iff in HpostO as [HpostO HhiR].
    apply andb_true_iff in HpostO as [HpostO HhiL].
    apply andb_true_iff in HpostO as [HpostO HloR].
    apply andb_true_iff in HpostO as [HpostO HloL].
    apply andb_true_iff in HpostO as [HbwL HbwR].
    apply N.leb_le in HhiR; apply N.leb_le in HhiL; apply N.ltb_lt in HloR; apply N.ltb_lt in HloL.
    pose proof (sweepOdom1_shift base fc0 Rtl OMNone Ltail false lo hi HR ltac:(nlia) ltac:(nlia) Htr) as Hsw.
    destruct (sweepOdom1 Rtl OMNone Ltail false) as [m1 L1 R1 mv1] eqn:Ho1.
    destruct (sweepOdom1 (shiftStack base fc0 Rtl) OMNone (shiftStack base fc0 Ltail) false) as [m2 L2 R2 mv2] eqn:Ho2.
    cbn [od_mode od_L od_R od_moved] in Hsw, HbwL, HbwR, HloL, HloR, HhiL, HhiR, HrefOut |- *.
    destruct Hsw as [-> [-> [-> ->]]].
    destruct mv1.
    + pose proof (GoodS_mono _ (maxN (maxSmallW L1) (maxSmallW R1)) _ (minN (minBigW L1) (minBigW R1)) L1
                    (le_maxN_left _ _) (minN_le_left _ _) (GoodS_of_computed L1 HbwL)) as HL1g.
      pose proof (GoodS_mono _ (maxN (maxSmallW L1) (maxSmallW R1)) _ (minN (minBigW L1) (minBigW R1)) R1
                    (le_maxN_right _ _) (minN_le_right _ _) (GoodS_of_computed R1 HbwR)) as HR1g.
      unfold maxN, minN in HL1g, HR1g.
      exact (materializeOdomOut_shift base fc0 _ _ m1 L1 R1 HL1g HR1g
               ltac:(destruct (maxSmallW L1 <=? maxSmallW R1); nlia)
               ltac:(destruct (minBigW L1 <=? minBigW R1); nlia)).
    + rewrite rHeadZGe1_shift. destruct (rHeadZGe1 Rtl) eqn:Hrz; [|exact I].
      destruct (popBr1 Rtl) as [|zr1 ar1 Rr] eqn:Hp.
      * destruct (popBr1_shift base fc0 Hfc0 Hc0 Ha0 Hr0 lo hi Rtl HRok HR ltac:(nlia) ltac:(nlia)
                    (fun fc Hfc => False_rect _ (popBr1_fcR_ne_empty fc (eq_trans (f_equal popBr1 (eq_sym Hfc)) Hp))))
          as [Hps1 _].
        rewrite Hps1, Hp. exact I.
      * destruct (eq0 zr1) eqn:Hz0; cbn [negb].
        -- destruct Rtl as [|z a k t|k t|k t|fc]; try discriminate Hrz.
           ++ cbn [rHeadZGe1] in Hrz. cbn [popBr1] in Hp.
              destruct (eq0 k); inversion Hp; subst; rewrite Hz0 in Hrz; discriminate.
           ++ cbn [popBr1] in Hp. destruct (eq0 k); inversion Hp; subst; discriminate Hz0.
           ++ cbn [popBr1] in Hp. destruct (eq0 k); inversion Hp; subst; discriminate Hz0.
           ++ cbn [shiftStack].
              destruct (popBr1 (SFCR (shiftFC fc0 fc))) as [|z' a' t'] eqn:Hp'; [exact I|].
              rewrite (hnot0_popBr1_fcR_false _ _ _ _ Hp'). exact I.
        -- assert (HRrok : StackOK Rr) by (eapply popBr1_ok_eq; [exact HRok | exact Hp]).
           specialize (HrefOut _ eq_refl).
           pose proof (HasRefEnd_stepAL4Core _ _ HrefOut) as HrrRef.
           apply HasRefEnd_pushBrR, HasRefEnd_pushBrR in HrrRef.
           destruct (HasRefEnd_popBr1 Rtl zr1 ar1 Rr Hp HrrRef) as [_ Hdeep].
           destruct (popBr1_shift base fc0 Hfc0 Hc0 Ha0 Hr0 lo hi Rtl HRok HR ltac:(nlia) ltac:(nlia) Hdeep) as [Hps1 Hps2].
           rewrite Hps1, Hp. cbn [shiftPop]. rewrite Hz0. cbn [negb].
           destruct (pushBrR_shift base fc0 lo (hi - 1) (zr1 - 1) ar1 0 Rr (Hps2 zr1 ar1 Rr Hp) ltac:(nlia) ltac:(nlia)) as [HR1 HR1G].
           destruct (pushBrR_shift base fc0 (lo + 1) (hi - 1) 0 2 0 _ HR1G ltac:(nlia) ltac:(nlia)) as [HR2 HR2G].
           rewrite HR1, HR2.
           exact (stepAL4Core_shift base fc0 Hfc0 Hc0 Ha0 Hr0 (lo + 1 + 1) (hi - 1) Ltail _
                    (pushBrR_ok _ _ _ _ (pushBrR_ok _ _ _ _ HRrok))
                    (GoodS_mono lo (lo + 1 + 1) hi (hi - 1) Ltail ltac:(nlia) ltac:(nlia) HL)
                    HR2G ltac:(nlia) ltac:(nlia) HLnf HrefOut).
Qed.

Lemma ne_br020_of_HasRefEnd R : HasRefEnd R -> R <> SBr 0 2 0 SNil.
Proof. intros H Heq. subst R. exact H. Qed.

Lemma shiftStack_ne_br020_of_HasRefEnd base fc0 R :
  HasRefEnd R -> shiftStack base fc0 R <> SBr 0 2 0 SNil.
Proof.
  intros H Heq. destruct R as [|z a k tl| | |]; try contradiction; try discriminate Heq.
  cbn [shiftStack] in Heq. injection Heq as _ _ _ Htl.
  destruct tl; cbn [shiftStack] in Htl; try contradiction; discriminate Htl.
Qed.

Lemma liftBase_eq_or_rt bs :
  (exists fc tl L0, liftBase bs = BSRt fc tl /\ bs = BSSegAL 0 L0 (SBr 0 2 0 SNil)) \/
  liftBase bs = bs.
Proof.
  destruct bs as [| |l1 Ls Rs| |]; try (right; reflexivity).
  unfold liftBase.
  repeat (
    cbv zeta;
    match goal with
    | |- _ \/ match ?x with _ => _ end = _ => destruct x; try (right; reflexivity)
    end).
  left. eexists; eexists; eexists; split; reflexivity.
Qed.

Lemma liftBase_eq_of_HasRefEndOut o : HasRefEndOut o -> liftBase (outToBS o) = outToBS o.
Proof.
  destruct o as [l1 rm1 L R|l1 L R|l1 r1 L R]; intro H; try reflexivity.
  cbn [HasRefEndOut] in H. pose proof (ne_br020_of_HasRefEnd R H) as Hne.
  destruct (liftBase_eq_or_rt (outToBS (SOAL l1 L R))) as [[fc [tl [L0 [_ Heq]]]] | Hid].
  - cbn [outToBS] in Heq. inversion Heq. contradiction.
  - exact Hid.
Qed.

Lemma stepAL0Core_shift base fc0
    (Hfc0 : FChainOK fc0) (Hc0 : fcCOut fc0 = 141)
    (Ha0 : fcTopAr fc0 = 5) (Hr0 : fcTopRm1 fc0 = 7)
    lo hi L R (HRok : StackOK R) (HL : GoodS lo hi L) (HR : GoodS lo hi R)
    (Hsm : AllSmall lo L \/ AllSmall lo R)
    (Hlo : lo + lo + stackLen L + 25 < 500) (Hhi : 505 <= hi)
    (HLnf : NoFCR L) (HodOk : al0OdomOk L R = true)
    (HrefOut : HasRefEndOut (stepAL0Core L R)) :
  sameOutShape base fc0 (stepAL0Core L R)
    (stepAL0Core (shiftStack base fc0 L) (shiftStack base fc0 R)).
Proof.
  unfold stepAL0Core in HrefOut |- *.
  pose proof (tryFastAL0_shift base fc0 Hfc0 Hc0 Ha0 Hr0 lo hi L R HRok HL HR Hsm Hlo Hhi HLnf HodOk
                ltac:(intros o Ho; rewrite Ho in HrefOut; exact HrefOut)) as Hf.
  destruct (tryFastAL0 L R) as [o1|] eqn:H1;
    destruct (tryFastAL0 (shiftStack base fc0 L) (shiftStack base fc0 R)) as [o2|] eqn:H2;
    try contradiction; [exact Hf|].
  exact (stepMicroAL_shift base fc0 Hfc0 Hc0 Ha0 Hr0 lo hi 0 L R HRok HL HR ltac:(nlia) ltac:(nlia) HLnf HrefOut).
Qed.

(* ========================================================================== *)
(* Section 4: Safety Checker, stepMacro_shift, runSafeBS_shift, Cycle Theorem *)
(* ========================================================================== *)

Fixpoint allSmallB (s : Stack) : bool :=
  match s with
  | SNil | SFCR _ => true
  | SBr _ _ _ tl => allSmallB tl
  | SWL km tl => (km <? 500) && allSmallB tl
  | SWR km tl => (km <? 500) && allSmallB tl
  end.

Lemma AllSmall_of_allSmallB : forall s, allSmallB s = true -> AllSmall (maxSmallW s) s.
Proof.
  induction s as [|z a k tl IH|km tl IH|km tl IH|fc]; cbn [allSmallB maxSmallW AllSmall]; intro H;
    try exact I; [exact (IH H)| |];
    (apply andb_true_iff in H as [Hlt Htl]; rewrite Hlt; apply N.ltb_lt in Hlt;
     split; [apply le_maxN_left | eapply AllSmall_mono; [apply le_maxN_right | exact (IH Htl)]]).
Qed.

Fixpoint noFCRB (s : Stack) : bool :=
  match s with
  | SNil => true
  | SFCR _ => false
  | SBr _ _ _ tl => noFCRB tl
  | SWL _ tl => noFCRB tl
  | SWR _ tl => noFCRB tl
  end.

Lemma NoFCR_of_noFCRB : forall s, noFCRB s = true -> NoFCR s.
Proof.
  induction s; cbn [noFCRB NoFCR]; intro H; try exact I; try exact (IHs H); discriminate.
Qed.

Fixpoint hasRefEndB (s : Stack) : bool :=
  match s with
  | SNil => false
  | SBr _ _ _ tl => hasRefEndB tl
  | SWL _ tl => hasRefEndB tl
  | SWR _ tl => hasRefEndB tl
  | SFCR fc => hasRefFC fc
  end.

Lemma HasRefEnd_of_hasRefEndB : forall s, hasRefEndB s = true -> HasRefEnd s.
Proof.
  induction s; cbn [hasRefEndB HasRefEnd]; intro H; try discriminate; try exact (IHs H); exact H.
Qed.

Fixpoint maxSmallRT (rt : RTape) : N :=
  match rt with
  | RWall km => if (km <? 500) then km else 0
  | RCons _ _ tl => maxSmallRT tl
  | RRaw _ s => maxSmallW s
  end.

Fixpoint minBigRT (rt : RTape) : N :=
  match rt with
  | RWall km => if (500 <=? km) then km else 10000
  | RCons _ _ tl => minBigRT tl
  | RRaw _ s => minBigW s
  end.

Fixpoint bigWLRTOk (rt : RTape) : bool :=
  match rt with
  | RWall _ => true
  | RCons _ _ tl => bigWLRTOk tl
  | RRaw _ s => bigWLWallOk s
  end.

Lemma GoodRT_of_computed : forall rt, bigWLRTOk rt = true -> GoodRT (maxSmallRT rt) (minBigRT rt) rt.
Proof.
  induction rt as [km|tg m tl IH|m s]; cbn [bigWLRTOk maxSmallRT minBigRT GoodRT]; intro H.
  - destruct (N.ltb_spec0 km 500) as [Hlt|Hge].
    + left. nlia.
    + right. assert (H500 : (500 <=? km) = true) by (apply N.leb_le; nlia). rewrite H500. nlia.
  - exact (IH H).
  - exact (GoodS_of_computed s H).
Qed.

Definition hasRefBS (bs : BaseState) : bool :=
  match bs with
  | BSStart0 | BSHaltF1 _ _ _ _ => false
  | BSRt fc _ => hasRefFC fc
  | BSSegEL _ _ _ Rs => hasRefEndB Rs
  | BSSegAL _ _ Rs => hasRefEndB Rs
  end.

Definition notRTBS (bs : BaseState) : bool :=
  match bs with
  | BSRt _ _ => false
  | _ => true
  end.

Lemma HasRefEndOut_of_liftBase o :
  notRTBS (liftBase (outToBS o)) = true ->
  hasRefBS (liftBase (outToBS o)) = true ->
  HasRefEndOut o.
Proof.
  destruct o as [l1 rm1 L R|l1 L R|l1 r1 L R]; intros Hnot Href.
  - exact (HasRefEnd_of_hasRefEndB R Href).
  - destruct (liftBase_eq_or_rt (outToBS (SOAL l1 L R))) as [[fc [tl [L0 [Hrt _]]]] | Hid].
    + rewrite Hrt in Hnot. discriminate Hnot.
    + rewrite Hid in Href. exact (HasRefEnd_of_hasRefEndB R Href).
  - discriminate Href.
Qed.

Definition stepSafeOk (bs d_bs : BaseState) : bool :=
  match bs with
  | BSRt _ _ => hasRefBS d_bs
  | BSSegEL l1 rm1 Ls (SFCR fc) =>
      if eq3 l1 && (rm1 =? fcTopRm1 fc) then
        match tryFinishAtTop fc Ls with
        | Some _ => hasRefBS d_bs
        | None => notRTBS d_bs && hasRefBS d_bs
        end
      else notRTBS d_bs && hasRefBS d_bs
  | _ => notRTBS d_bs && hasRefBS d_bs
  end.

Definition safeBS (bs : BaseState) : bool :=
  match bs with
  | BSStart0 | BSHaltF1 _ _ _ _ => false
  | BSRt fc tl =>
      hasRefFC fc && bigWLRTOk tl &&
      ((maxSmallRT tl + rtRawCap tl + rtLen tl) <? 500) &&
      (if canRipRT tl (MDS0 (fcCOut fc)) then ((maxSmallRT tl + rtOutBud tl) <? 495) else true) &&
      ((maxSmallRT tl + rtLen tl + 1 + rtAL258 tl + 4) <? 500) &&
      (550 <=? minBigRT tl) &&
      ((502 + 4 * (3 * rtLen tl + rtRawLen tl + 6)) <=? minBigRT tl) &&
      ((fcCOut fc + rtMSum tl + 4 * rtLen tl + 4 * rtRawLen tl) <? 950)
  | BSSegEL _ _ Ls Rs =>
      let lo := maxN (maxSmallW Ls) (maxSmallW Rs) in
      let hi := minN (minBigW Ls) (minBigW Rs) in
      bigWLWallOk Ls && bigWLWallOk Rs && noFCRB Ls &&
      ((lo + 2 * stackLen Rs + 5) <? 500) &&
      (540 <=? hi) &&
      (match Rs with SFCR fc => hasRefFC fc && (fcCOut fc <? 65536) | _ => true end)
  | BSSegAL _ Ls Rs =>
      let lo := maxN (maxSmallW Ls) (maxSmallW Rs) in
      let hi := minN (minBigW Ls) (minBigW Rs) in
      bigWLWallOk Ls && bigWLWallOk Rs && noFCRB Ls &&
      (allSmallB Ls || allSmallB Rs) &&
      ((lo + lo + stackLen Ls + 25) <? 500) &&
      ((lo + al258Lo Ls + 4) <? 500) &&
      (505 <=? hi) &&
      ((502 + 4 * stackLen Ls) <=? hi) &&
      al0OdomOk Ls Rs
  end.

Lemma stepMacro_shift base fc0
    (Hfc0 : FChainOK fc0) (Hc0 : fcCOut fc0 = 141)
    (Ha0 : fcTopAr fc0 = 5) (Hr0 : fcTopRm1 fc0 = 7)
    bs d (Hok : BaseStateOK bs) (Hsafe : safeBS bs = true)
    (Hstep : stepMacro bs = Some d) (Hpost : stepSafeOk bs d = true) :
  stepMacro (shiftBS base fc0 bs) = Some (shiftBS base fc0 d).
Proof.
  assert (Hfinish : forall o o',
    sameOutShape base fc0 o o' -> HasRefEndOut o ->
    liftBase (outToBS o') = shiftBS base fc0 (liftBase (outToBS o))).
  { intros o o' Hsh Hro. rewrite (liftBase_eq_of_HasRefEndOut o Hro).
    unfold sameOutShape in Hsh.
    destruct o' as [l1 rm1 L' R'|l1 L' R'|l1 r1 L' R']; try exact Hsh.
    assert (HRne : R' <> SBr 0 2 0 SNil).
    { destruct o as [|l0 L0 R0|]; cbn [outToBS shiftBS] in Hsh; try discriminate Hsh.
      injection Hsh as _ _ HReq. subst R'.
      exact (shiftStack_ne_br020_of_HasRefEnd base fc0 R0 Hro). }
    destruct (liftBase_eq_or_rt (outToBS (SOAL l1 L' R'))) as [[fc [tl [L0 [_ Heq]]]] | Hid].
    - cbn [outToBS] in Heq. inversion Heq. contradiction.
    - rewrite Hid. exact Hsh. }
  destruct bs as [|l1 rm1 L R|l1 L R| |fc tl]; try discriminate Hsafe.
  - (* BSSegEL *)
    cbn [BaseStateOK] in Hok. destruct Hok as [_ HRok].
    cbn [safeBS] in Hsafe. cbv zeta in Hsafe.
    apply andb_true_iff in Hsafe as [Hsafe HfcSafe].
    apply andb_true_iff in Hsafe as [Hsafe HhiB].
    apply andb_true_iff in Hsafe as [Hsafe HloB].
    apply andb_true_iff in Hsafe as [Hsafe HnfL].
    apply andb_true_iff in Hsafe as [HbwL HbwR].
    apply N.leb_le in HhiB; apply N.ltb_lt in HloB.
    set (lo := maxN (maxSmallW L) (maxSmallW R)) in *.
    set (hi := minN (minBigW L) (minBigW R)) in *.
    pose proof (GoodS_mono _ lo _ hi L (le_maxN_left _ _) (minN_le_left _ _) (GoodS_of_computed L HbwL)) as HLg.
    pose proof (GoodS_mono _ lo _ hi R (le_maxN_right _ _) (minN_le_right _ _) (GoodS_of_computed R HbwR)) as HRg.
    pose proof (NoFCR_of_noFCRB L HnfL) as HLnf.
    destruct R as [|z a k t|k t|k t|fc];
      try (cbn [shiftBS shiftStack stepMacro stepSafeOk] in Hstep, Hpost |- *;
           inversion Hstep; subst d; apply andb_true_iff in Hpost as [Hp1 Hp2];
           pose proof (HasRefEndOut_of_liftBase _ Hp1 Hp2) as Hro;
           f_equal; apply Hfinish;
           [exact (stepELCore_shift base fc0 Hfc0 Hc0 Ha0 Hr0 lo hi l1 rm1 L _ HRok HLg HRg HloB ltac:(nlia) HLnf Hro)
           |exact Hro]).
    cbn [StackOK] in HRok. apply andb_true_iff in HfcSafe as [Href Hcv]. apply N.ltb_lt in Hcv.
    destruct (shiftFC_props fc0 Hfc0 Hc0 Ha0 Hr0 fc HRok Href) as [_ [_ [_ IHr]]].
    cbn [shiftBS shiftStack stepMacro stepSafeOk] in Hstep, Hpost |- *.
    rewrite IHr.
    destruct (eq3 l1 && (rm1 =? fcTopRm1 fc)).
    + pose proof (tryFinishAtTop_shift base fc0 Hfc0 Hc0 Ha0 Hr0 lo hi fc L HRok Href Hcv HLg ltac:(nlia) HhiB) as Htf.
      destruct (tryFinishAtTop fc L) as [d1|] eqn:Ht1;
        destruct (tryFinishAtTop (shiftFC fc0 fc) (shiftStack base fc0 L)) as [d2|] eqn:Ht2;
        try contradiction.
      * inversion Hstep; subst d1. f_equal. exact Htf.
      * inversion Hstep; subst d. apply andb_true_iff in Hpost as [Hp1 Hp2].
        pose proof (HasRefEndOut_of_liftBase _ Hp1 Hp2) as Hro.
        f_equal. apply Hfinish;
          [exact (stepELCore_shift base fc0 Hfc0 Hc0 Ha0 Hr0 lo hi l1 rm1 L (SFCR fc) HRok HLg HRg HloB ltac:(nlia) HLnf Hro)
          |exact Hro].
    + inversion Hstep; subst d. apply andb_true_iff in Hpost as [Hp1 Hp2].
      pose proof (HasRefEndOut_of_liftBase _ Hp1 Hp2) as Hro.
      f_equal. apply Hfinish;
        [exact (stepELCore_shift base fc0 Hfc0 Hc0 Ha0 Hr0 lo hi l1 rm1 L (SFCR fc) HRok HLg HRg HloB ltac:(nlia) HLnf Hro)
        |exact Hro].
  - (* BSSegAL *)
    cbn [BaseStateOK] in Hok. destruct Hok as [_ HRok].
    cbn [safeBS] in Hsafe. cbv zeta in Hsafe.
    apply andb_true_iff in Hsafe as [Hsafe Hal0].
    apply andb_true_iff in Hsafe as [Hsafe Hhi4].
    apply andb_true_iff in Hsafe as [Hsafe Hhi505].
    apply andb_true_iff in Hsafe as [Hsafe Hal258].
    apply andb_true_iff in Hsafe as [Hsafe Hlo25].
    apply andb_true_iff in Hsafe as [Hsafe Hasm].
    apply andb_true_iff in Hsafe as [Hsafe HnfL].
    apply andb_true_iff in Hsafe as [HbwL HbwR].
    apply N.leb_le in Hhi4; apply N.leb_le in Hhi505; apply N.ltb_lt in Hal258; apply N.ltb_lt in Hlo25.
    apply orb_true_iff in Hasm.
    set (lo := maxN (maxSmallW L) (maxSmallW R)) in *.
    set (hi := minN (minBigW L) (minBigW R)) in *.
    pose proof (GoodS_mono _ lo _ hi L (le_maxN_left _ _) (minN_le_left _ _) (GoodS_of_computed L HbwL)) as HLg.
    pose proof (GoodS_mono _ lo _ hi R (le_maxN_right _ _) (minN_le_right _ _) (GoodS_of_computed R HbwR)) as HRg.
    pose proof (NoFCR_of_noFCRB L HnfL) as HLnf.
    assert (Hsm : AllSmall lo L \/ AllSmall lo R).
    { destruct Hasm as [HsL|HsR];
        [left; eapply AllSmall_mono; [apply le_maxN_left | apply AllSmall_of_allSmallB, HsL]
        |right; eapply AllSmall_mono; [apply le_maxN_right | apply AllSmall_of_allSmallB, HsR]]. }
    cbn [shiftBS stepMacro stepSafeOk] in Hstep, Hpost |- *.
    apply andb_true_iff in Hpost as [Hp1 Hp2].
    destruct (eq0 l1).
    { inversion Hstep; subst d. pose proof (HasRefEndOut_of_liftBase _ Hp1 Hp2) as Hro.
      f_equal. apply Hfinish;
        [exact (stepAL0Core_shift base fc0 Hfc0 Hc0 Ha0 Hr0 lo hi L R HRok HLg HRg Hsm Hlo25 Hhi505 HLnf Hal0 Hro) | exact Hro]. }
    destruct (eq2 l1).
    { inversion Hstep; subst d. pose proof (HasRefEndOut_of_liftBase _ Hp1 Hp2) as Hro.
      f_equal. apply Hfinish;
        [exact (stepAL2Core_shift base fc0 Hfc0 Hc0 Ha0 Hr0 lo hi L R HRok HLg HRg Hsm Hal258 Hhi4 HLnf Hro) | exact Hro]. }
    destruct (eq4 l1).
    { inversion Hstep; subst d. pose proof (HasRefEndOut_of_liftBase _ Hp1 Hp2) as Hro.
      f_equal. apply Hfinish;
        [exact (stepAL4Core_shift base fc0 Hfc0 Hc0 Ha0 Hr0 lo hi L R HRok HLg HRg ltac:(nlia) ltac:(nlia) HLnf Hro) | exact Hro]. }
    destruct (eq5 l1).
    { inversion Hstep; subst d. pose proof (HasRefEndOut_of_liftBase _ Hp1 Hp2) as Hro.
      f_equal. apply Hfinish;
        [exact (stepMacroAL5_shift base fc0 Hfc0 Hc0 Ha0 Hr0 lo hi L R HRok HLg HRg Hsm Hal258 Hhi4 HLnf Hro) | exact Hro]. }
    destruct (eq8 l1).
    { inversion Hstep; subst d. pose proof (HasRefEndOut_of_liftBase _ Hp1 Hp2) as Hro.
      f_equal. apply Hfinish;
        [exact (stepMacroAL8_shift base fc0 Hfc0 Hc0 Ha0 Hr0 lo hi L R HRok HLg HRg ltac:(nlia) ltac:(nlia) HLnf Hro) | exact Hro]. }
    inversion Hstep; subst d. pose proof (HasRefEndOut_of_liftBase _ Hp1 Hp2) as Hro.
    f_equal. apply Hfinish;
      [exact (stepMicroAL_shift base fc0 Hfc0 Hc0 Ha0 Hr0 lo hi l1 L R HRok HLg HRg ltac:(nlia) ltac:(nlia) HLnf Hro) | exact Hro].
  - (* BSRt *)
    cbn [BaseStateOK] in Hok. destruct Hok as [HfcOk _].
    cbn [safeBS] in Hsafe.
    apply andb_true_iff in Hsafe as [Hsafe Hc950].
    apply andb_true_iff in Hsafe as [Hsafe HhiLen].
    apply andb_true_iff in Hsafe as [Hsafe Hhi550].
    apply andb_true_iff in Hsafe as [Hsafe Hlo258].
    apply andb_true_iff in Hsafe as [Hsafe HcrBud].
    apply andb_true_iff in Hsafe as [Hsafe HloCap].
    apply andb_true_iff in Hsafe as [HrefFC HbwRT].
    apply N.ltb_lt in Hc950; apply N.leb_le in HhiLen; apply N.leb_le in Hhi550; apply N.ltb_lt in Hlo258; apply N.ltb_lt in HloCap.
    cbn [stepMacro stepSafeOk] in Hstep, Hpost |- *. inversion Hstep; subst d.
    assert (Hro : match stepRT fc tl with BSSegAL _ _ Rs => HasRefEnd Rs | _ => True end).
    { destruct (stepRT fc tl) as [| |l1 L R| |]; try exact I.
      exact (HasRefEnd_of_hasRefEndB R Hpost). }
    cbn [shiftBS stepMacro]. f_equal.
    exact (stepRT_shift base fc0 Hfc0 Hc0 Ha0 Hr0 _ _ fc tl HfcOk HrefFC (GoodRT_of_computed tl HbwRT) HloCap
             ltac:(intro Hcr; rewrite Hcr in HcrBud; apply N.ltb_lt; exact HcrBud)
             Hlo258 Hhi550 HhiLen Hc950 Hro).
Qed.

Definition stepSafeOpt (obs : option BaseState) : option BaseState :=
  match obs with
  | None => None
  | Some bs =>
      if safeBS bs then
        match stepMacro bs with
        | None => None
        | Some bs' => if stepSafeOk bs bs' then Some bs' else None
        end
      else None
  end.

Definition runSafeBS (n : N) (bs : BaseState) : option BaseState :=
  N.iter n stepSafeOpt (Some bs).

Lemma runSafeBS_shift base fc0
    (Hfc0 : FChainOK fc0) (Hc0 : fcCOut fc0 = 141)
    (Ha0 : fcTopAr fc0 = 5) (Hr0 : fcTopRm1 fc0 = 7) :
  forall n s0 s1,
    BaseStateOK s0 ->
    runSafeBS n s0 = Some s1 ->
    BaseStateOK s1 /\ runBS n (shiftBS base fc0 s0) = Some (shiftBS base fc0 s1).
Proof.
  induction n using N.peano_ind; intros s0 s1 Hok H; unfold runSafeBS, runBS in *.
  - cbn [N.iter] in H |- *. inversion H; subst. split; [exact Hok | reflexivity].
  - rewrite N.iter_succ in H |- *.
    destruct (N.iter n stepSafeOpt (Some s0)) as [mid|] eqn:Hmid; [|discriminate].
    cbn [stepSafeOpt] in H.
    destruct (safeBS mid) eqn:Hsf; [|discriminate].
    destruct (stepMacro mid) as [d|] eqn:Hst; [|discriminate].
    destruct (stepSafeOk mid d) eqn:Hpost; [|discriminate].
    inversion H; subst d.
    destruct (IHn s0 mid Hok Hmid) as [Hok_m Hrun_m].
    rewrite Hrun_m. cbn [stepBSOpt].
    split.
    + exact (proj1 (stepMacro_sound mid s1 Hok_m Hst)).
    + exact (stepMacro_shift base fc0 Hfc0 Hc0 Ha0 Hr0 mid s1 Hok_m Hsf Hst Hpost).
Qed.

Lemma beqRTag_eq t1 t2 : beqRTag t1 t2 = true -> t1 = t2.
Proof. destruct t1, t2; intro H; try reflexivity; discriminate H. Qed.

Lemma eqRTape_eq : forall t1 t2, eqRTape t1 t2 = true -> t1 = t2.
Proof.
  induction t1 as [k1|g1 m1 r1 IH|m1 s1]; destruct t2 as [k2|g2 m2 r2|m2 s2];
    cbn [eqRTape]; intro H; try discriminate H.
  - apply N.eqb_eq in H. subst. reflexivity.
  - apply andb_true_iff in H as [H12 Hr].
    apply andb_true_iff in H12 as [Hg Hm].
    apply beqRTag_eq in Hg; apply N.eqb_eq in Hm; subst.
    f_equal. exact (IH r2 Hr).
Qed.

Definition checkSafeCycle (n : N) (s0 : BaseState) (cOut ar rm1 : N) (rtEnd : RTape) : bool :=
  match runSafeBS n s0 with
  | Some (BSRt fc tl) =>
      hasRefFC fc && (fcCOut fc =? cOut) && (fcTopAr fc =? ar) &&
      (fcTopRm1 fc =? rm1) && eqRTape tl rtEnd
  | _ => false
  end.

Lemma shiftBS_cycStart2000 base fc0 :
  shiftBS base fc0 cycStart2000 = BSRt fc0 (rtCycle (2000 + base)).
Proof.
  cbn [shiftBS cycStart2000 rtCycle shiftRT shiftFC].
  rewrite shiftK_of_ge by nlia. reflexivity.
Qed.

Lemma shiftRT_rtCycle base fc0 km (Hk : 500 <= km) :
  shiftRT base fc0 (rtCycle km) = rtCycle (km + base).
Proof.
  cbn [rtCycle shiftRT]. rewrite shiftK_of_ge by exact Hk. reflexivity.
Qed.

Lemma BaseStateOK_cycStart2000 : BaseStateOK cycStart2000.
Proof.
  cbn [BaseStateOK cycStart2000 FChainOK RTapeOK rtCycle].
  repeat split; nlia.
Qed.

Lemma check_cyc_5762 : checkSafeCycle 5762 cycStart2000 141 5 7 (rtCycle 3907) = true.
Proof. vm_cast_no_check (eq_refl true). Qed.

Lemma checkSafeCycle_spec n s0 cOut ar rm1 rtEnd :
  checkSafeCycle n s0 cOut ar rm1 rtEnd = true ->
  exists fc,
    hasRefFC fc = true /\ fcCOut fc = cOut /\ fcTopAr fc = ar /\ fcTopRm1 fc = rm1 /\
    runSafeBS n s0 = Some (BSRt fc rtEnd).
Proof.
  intro Hchk. unfold checkSafeCycle in Hchk.
  destruct (runSafeBS n s0) as [s1|] eqn:Hrun; [|discriminate Hchk].
  destruct s1 as [| | | |fc tl]; try discriminate Hchk.
  apply andb_true_iff in Hchk as [Hchk HeqRT].
  apply andb_true_iff in Hchk as [Hchk Hrm1].
  apply andb_true_iff in Hchk as [Hchk Har].
  apply andb_true_iff in Hchk as [HrefFC Hcout].
  apply eqRTape_eq in HeqRT; subst tl.
  apply N.eqb_eq in Hrm1; apply N.eqb_eq in Har; apply N.eqb_eq in Hcout.
  exists fc.
  split; [exact HrefFC | split; [exact Hcout | split; [exact Har | split; [exact Hrm1 | exact eq_refl]]]].
Qed.

Lemma cycle_shift base fc0
    (Hfc0 : FChainOK fc0) (Hc0 : fcCOut fc0 = 141)
    (Ha0 : fcTopAr fc0 = 5) (Hr0 : fcTopRm1 fc0 = 7) :
  exists fc1,
    FChainOK fc1 /\ fcCOut fc1 = 141 /\ fcTopAr fc1 = 5 /\ fcTopRm1 fc1 = 7 /\
    runBS 5762 (BSRt fc0 (rtCycle (2000 + base))) = Some (BSRt fc1 (rtCycle (3907 + base))).
Proof.
  destruct (checkSafeCycle_spec 5762 cycStart2000 141 5 7 (rtCycle 3907) check_cyc_5762)
    as [fc [HrefFC [Hcout [Har [Hrm1 Hrun]]]]].
  destruct (runSafeBS_shift base fc0 Hfc0 Hc0 Ha0 Hr0 5762 cycStart2000 (BSRt fc (rtCycle 3907))
              BaseStateOK_cycStart2000 Hrun) as [[HfcOk _] Hsh].
  rewrite shiftBS_cycStart2000 in Hsh. cbn [shiftBS] in Hsh.
  rewrite shiftRT_rtCycle in Hsh by (clear; lia).
  destruct (shiftFC_props fc0 Hfc0 Hc0 Ha0 Hr0 fc HfcOk HrefFC) as [HshOk [HshC [HshA HshR]]].
  exists (shiftFC fc0 fc).
  split; [exact HshOk | split; [rewrite HshC; exact Hcout | split; [rewrite HshA; exact Har | split; [rewrite HshR; exact Hrm1 | exact Hsh]]]].
Qed.


Definition check_entry (bs : BaseState) : bool :=
  match bs with
  | BSRt fc tl =>
      (fcCOut fc =? 141) && (fcTopAr fc =? 5) && (fcTopRm1 fc =? 7) &&
      eqRTape tl (rtCycle (2000 + 60593))
  | _ => false
  end.

Definition check_prefix (n : N) : bool :=
  match runBS n BSStart0 with
  | Some bs => check_entry bs
  | None => false
  end.

Lemma prefix_269818 : check_prefix 269818 = true.
Proof. vm_cast_no_check (eq_refl true). Qed.

Lemma mirror_start0 : mirrorCfg (encodeBase BSStart0) = c0.
Proof.
  unfold encodeBase, mirrorCfg, mirrorTape, permQ, c0, tape0.
  cbn [hd tl]. reflexivity.
Qed.

Definition InvCycle (c : Q * tape) : Prop :=
  exists fc base,
    FChainOK fc /\ fcCOut fc = 141 /\ fcTopAr fc = 5 /\ fcTopRm1 fc = 7 /\
    c = mirrorCfg (encodeBase (BSRt fc (rtCycle (2000 + base)))).

Lemma InvCycle_step c : InvCycle c -> exists c', InvCycle c' /\ c -[ tm ]->+ c'.
Proof.
  intros [fc [base [Hfc [Hc [Ha [Hr ->]]]]]].
  destruct (cycle_shift base fc Hfc Hc Ha Hr) as [fc1 [Hfc1 [Hc1 [Ha1 [Hr1 Hrun]]]]].
  assert (Hok : BaseStateOK (BSRt fc (rtCycle (2000 + base)))) by (split; [exact Hfc | exact I]).
  destruct (runBS_sound_plus 5762 _ _ ltac:(clear; lia) Hok Hrun) as [_ Hprog].
  exists (mirrorCfg (encodeBase (BSRt fc1 (rtCycle (3907 + base))))).
  split.
  - exists fc1, (base + 1907).
    split; [exact Hfc1 | split; [exact Hc1 | split; [exact Ha1 | split; [exact Hr1 |]]]].
    do 4 f_equal. clear. lia.
  - exact (progress_mirror _ _ Hprog).
Qed.

Lemma check_prefix_spec n :
  check_prefix n = true ->
  exists fc,
    fcCOut fc = 141 /\ fcTopAr fc = 5 /\ fcTopRm1 fc = 7 /\
    runBS n BSStart0 = Some (BSRt fc (rtCycle (2000 + 60593))).
Proof.
  intro Hpre. unfold check_prefix in Hpre.
  destruct (runBS n BSStart0) as [bs|] eqn:Hrun; [|discriminate Hpre].
  destruct bs as [| | | |fc tl]; try discriminate Hpre.
  cbn [check_entry] in Hpre.
  apply andb_true_iff in Hpre as [Hpre HeqRT].
  apply andb_true_iff in Hpre as [Hpre Hrm1].
  apply andb_true_iff in Hpre as [Hcout Har].
  apply eqRTape_eq in HeqRT; subst tl.
  apply N.eqb_eq in Hcout; apply N.eqb_eq in Har; apply N.eqb_eq in Hrm1.
  exists fc.
  split; [exact Hcout | split; [exact Har | split; [exact Hrm1 | exact eq_refl]]].
Qed.

Theorem nonhalt_internal : ~ halts tm c0.
Proof.
  destruct (check_prefix_spec 269818 prefix_269818) as [fc [Hcout [Har [Hrm1 Hrun]]]].
  destruct (runBS_sound 269818 BSStart0 _ I Hrun) as [[HfcOk _] Hev].
  apply (evstep_mirror _ _) in Hev. rewrite mirror_start0 in Hev.
  eapply multistep_nonhalt; [exact Hev|].
  eapply progress_nonhalt; [exact InvCycle_step|].
  exists fc, 60593.
  split; [exact HfcOk | split; [exact Hcout | split; [exact Har | split; [exact Hrm1 | reflexivity]]]].
Qed.


End Internal.

Theorem nonhalt : ~ halts tm c0.
Proof.
  exact Internal.nonhalt_internal.
Qed.
