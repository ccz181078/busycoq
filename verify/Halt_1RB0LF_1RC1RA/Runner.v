(* BB(6), PR #60, checker for 1RB0LF_1RC1RA_0RD0RB_1LE---_0LA1LE_1RD1LA.
   The definitions from the PR are grouped here so the independent segment
   checks never depend on a proof script. Short circuit boolean operations;
   finish_try checks the range of raw lines before returning the envelope. *)
From Coq Require Import ZArith Lia Uint63 List Bool PArray.
Import ListNotations. Local Open Scope Z_scope. Local Notation phi := Uint63.to_Z.
Local Notation "x &&& y" := (if x then y else false) (at level 40, left associativity).
Local Notation "x ||| y" := (if x then true else y) (at level 50, left associativity).
Definition aStep (a b : Z) : option (Z * Z * Z) :=
  if b =? a+3 then None
  else if a+3 <? b then Some (2*a+6, b-a-3, -30*a+18)
  else if b =? 1 then
    if a mod 4 =? 2 then Some (6, a+7, 2*a*a+39*a+354)
    else Some (22, a-2, 2*a*a+39*a+250)
  else if b =? 3 then
    if a mod 4 =? 2 then Some (6, a+13, 2*a*a+63*a+774)
    else Some (a+8, 2, a+136)
  else if b mod 2 =? 1 then
    if b =? a+1 then Some (6, a+b+2, 8*a*a+30*a+174)
    else if (a-b+5) mod 4 =? 2 then Some (a-b+11, 2*b-4, 4*b*(a+b)-11*a+29*b+13)
    else Some (a-b+19, 2*b-8, 4*b*(a+b)-19*a+37*b-29)
  else if (a-b) mod 4 =? 2 then Some (6, a+b+7, 2*a*a+6*b*b+39*a-9*b+378)
  else Some (22, a+b-2, 2*a*a+6*b*b+39*a-9*b+274).
Record W := mkW { hi : int; lo : int }.
Notation P63 := 9223372036854775808%Z.
Notation P62 := 4611686018427387904%Z.
Notation P125 := 42535295865117307932921825928971026432%Z.
Notation P120 := 1329227995784915872903807060280344576%Z.
Definition sg (h : int) : Z := if phi h <? P62 then phi h else phi h - P63.
Definition val (x : W) : Z := sg (hi x) * P63 + phi (lo x).
Definition add (x y : W) : W :=
  let l := (lo x + lo y)%uint63 in
  if (l <? lo x)%uint63 then mkW (hi x + hi y + 1)%uint63 l else mkW (hi x + hi y + 0)%uint63 l.
Definition sub (x y : W) : W :=
  let l := (lo x - lo y)%uint63 in
  if (lo x <? lo y)%uint63 then mkW (hi x - hi y - 1)%uint63 l else mkW (hi x - hi y - 0)%uint63 l.
Definition flip (h : int) : int := (h + 4611686018427387904)%uint63.
Definition ltb (x y : W) : bool :=
  if (hi x =? hi y)%uint63 then (lo x <? lo y)%uint63 else (flip (hi x) <? flip (hi y))%uint63.
Definition leb (x y : W) : bool := negb (ltb y x).
Definition eqb (x y : W) : bool := (hi x =? hi y)%uint63 &&& (lo x =? lo y)%uint63.
Definition low2 (x : W) : int := (lo x land 3)%uint63.
Notation P118 := 332306998946228968225951765070086144%Z.
Notation P124 := 21267647932558653966460912964485513216%Z.
Definition fits (x : W) : bool := ((hi x + 36028797018963968) <? 72057594037927936)%uint63.
Definition wc (n : int) : W := mkW 0%uint63 n.
Definition P31 : Z := 2147483648.
Definition mulc31 (k b : int) : int * int :=
  let bl := (b land 2147483647)%uint63 in
  let bh := (b >> 31)%uint63 in
  let p0 := (k * bl)%uint63 in
  let t := (k * bh + (p0 >> 31))%uint63 in
  ((t >> 32)%uint63, (((t land 4294967295) << 31) + (p0 land 2147483647))%uint63).
Definition mulc2 (a b : int) : int * int :=
  if (a <? 2147483648)%uint63 then
    if (b <? 2147483648)%uint63 then (0%uint63, (a * b)%uint63) else mulc31 a b
  else if (b <? 2147483648)%uint63 then mulc31 b a
  else mulc a b.
Definition mul1 (x y : W) : option W :=
  if (hi y <? 4611686018427387904)%uint63 then
    let (p0, l0) := mulc2 (lo x) (lo y) in
    let (p1, l1) := mulc2 (lo x) (hi y) in
    let h := (l1 + p0)%uint63 in
    if (p1 =? 0)%uint63 then
      if (h <? l1)%uint63 then None
      else if (h <? 2305843009213693952)%uint63 then Some (mkW h l0) else None
    else None
  else None.
Definition mul_nn (x y : W) : option W :=
  if (hi x =? 0)%uint63 then mul1 x y
  else if (hi y =? 0)%uint63 then mul1 y x
  else None.
Definition neg (x : W) : W := sub (wc 0%uint63) x.
Definition is_neg (x : W) : bool := ltb x (wc 0%uint63).
Definition mul_s (x y : W) : option W :=
  if is_neg x then
    if fits x then
      match mul_nn (neg x) y with Some z => Some (neg z) | None => None end
    else None
  else mul_nn x y.
Definition mulk (k : int) (x : W) : W :=
  let (p, l) := mulc2 k (lo x) in mkW (k * hi x + p)%uint63 l.
Definition wmin (x y : W) : W := if ltb y x then y else x.
Definition tight (x : W) : bool := ((hi x + 70368744177664) <? 140737488355328)%uint63.
Definition mulq (x k : W) : option W :=
  if andb (andb (hi k =? 0)%uint63 (lo k <? 32768)%uint63) (tight x) then Some (mulk (lo k) x) else mul_s x k.
Notation TT := 1073741824%Z.
Notation PP := 268435456%Z.
Notation VO := 2305843009213693952%Z.
Definition shr (x : W) (e : int) : W :=
  mkW (hi x >> e)%uint63 ((lo x >> e) lor (hi x << (63 - e)))%uint63.
Definition adiv_slow (g m : W) : W :=
  if (hi m =? 0)%uint63 then
    let d := lo m in
    if (hi g =? 0)%uint63 then mkW 0%uint63 (lo g / d)%uint63
    else if (hi g <? d)%uint63 then
      let (q, _) := diveucl_21 (hi g) (lo g) d in mkW 0%uint63 q
    else
      let (qh, r) := diveucl (hi g) d in
      let (ql, _) := diveucl_21 r (lo g) d in mkW qh ql
  else
    let e := (64 - head0 (hi m))%uint63 in
    let d := (lo (shr m e) + 1)%uint63 in
    let g' := shr g e in
    let q0 := if (hi g' =? 0)%uint63 then (lo g' / d)%uint63
              else if (hi g' <? d)%uint63 then fst (diveucl_21 (hi g') (lo g') d) else 0%uint63 in
    let q := mkW 0%uint63 q0 in
    match mul_nn m q with
    | Some p => if leb m (sub g p) then add q (wc 1%uint63) else q
    | None => q
    end.
Definition adiv : W -> W -> W := adiv_slow.
Definition bnd (h B g sl : W) : W :=
  if is_neg sl then
    let m := neg sl in
    if ltb g m then B else
    let q := adiv g m in
    match mul_nn m q with
    | Some p => if leb p g then wmin h (add B q) else B
    | None => B
    end
  else h.
Record Line := mkLine { lt : int; lv : int }.
Record Ent := mkEnt {
  ec : int; era : int; erb : int; ez : int; ed2 : int;
  eW : int; eW1 : int; eW2 : int; elo : list Line; ehi : list Line;
  eY : int; elast : int; edet : bool; edlast : int; edres : int; eGm : int }.
Record Env := mkEnv { vz : int; vhas : bool; vd2 : int }.
Definition VOFF : int := 2305843009213693952.
Definition ONE : int := 268435456.
Definition TONE : int := 1073741824.
Definition Q1 : int := 268435456.
Definition max_ (a b : int) : int := if (a <? b)%uint63 then b else a.
Definition min_ (a b : int) : int := if (b <? a)%uint63 then b else a.
Definition kind_of (ra rb : int) : int := if (((ra + 8 + 5 - rb) land 3) =? 2)%uint63 then 1%uint63 else 2%uint63.
Definition ra_next (a b k : int) : int :=
  if (k =? 0)%uint63 then ((2 * a + 6) land 3)%uint63 else if (k =? 1)%uint63 then ((a + 4 - b + 11) land 3)%uint63 else ((a + 4 - b + 19) land 3)%uint63.
Definition rb_next (a b k : int) : int :=
  if (k =? 0)%uint63 then ((b + 8 - a - 3) land 3)%uint63 else if (k =? 1)%uint63 then ((2 * b + 4 - 4) land 3)%uint63 else ((2 * b + 8 - 8) land 3)%uint63.
Definition kcost (k : int) : int := if (k =? 0)%uint63 then 3%uint63 else if (k =? 1)%uint63 then 7%uint63 else 11%uint63.
Definition stop_rounds (b : Ent) (v : Env) (dl : bool) (beta : int) : option Ent :=
  let y := eY b in
  let ra := era b in let rb := erb b in
  let kind := if dl then 0%uint63 else kind_of ra rb in
  let cc := (ec b + kcost kind)%uint63 in
  let rae := ra_next ra rb kind in let rbe := rb_next ra rb kind in
  let e_ := if dl then 3%uint63 else 1%uint63 in
  let Wp := eW b in
  let lim := ((e_ * Wp) >> 2)%uint63 in
  if negb (((rbe land 1) =? 0)%uint63) ||| (negb dl &&& negb (((rb land 1) =? 1)%uint63)) ||| (cc <? 8)%uint63 ||| (1099511627776 <=? cc)%uint63
     ||| negb ((ez b =? vz v)%uint63) ||| negb ((ed2 b =? vd2 v)%uint63) then None else
  let isw := (((rae + 4 - rbe) land 3) =? 2)%uint63 in
  let z := if isw then 6%uint63 else 22%uint63 in
  let D1 := if isw then (cc + 7)%uint63 else (cc - 2)%uint63 in
  let direct := (z =? vz v)%uint63 &&& ((D1 land 3) =? 0)%uint63 in
  let det := negb direct &&& vhas v &&& (z + vz v =? 28)%uint63 &&& (((D1 + vd2 v) land 3) =? 0)%uint63 &&& (vd2 v <? 1099511627776)%uint63 in
  if direct ||| det then
    let DD := if direct then D1 else (D1 + vd2 v)%uint63 in
    let gapn := (lim + VOFF - beta - (y << 28) - 9)%uint63 in
    if (gapn <? VOFF)%uint63 then None else
    let T := (((gapn - VOFF) >> 28) / DD + 1)%uint63 in
    if (2097152 <=? T)%uint63 ||| (T =? 0)%uint63 then None else
    let ylast := (y + (T - 1) * DD)%uint63 in
    let Y' := (ylast + DD)%uint63 in
    if (1073741824 <=? Y')%uint63 then None else
    let hl := mkLine ((e_ * Q1)%uint63) (lim + VOFF - (ylast << 28) - 8)%uint63 in
    let lo1 := if dl then mkLine (2 * Q1)%uint63 (((2 * Wp + 3) >> 2) + VOFF - (y << 28) + 8)%uint63
               else mkLine 0%uint63 (VOFF + 16)%uint63 in
    let gneed := (ONE * (ylast + 64))%uint63 in
    let Gm := max_ (eGm b) gneed in
    if direct then
      Some (mkEnt (ec b) ra rb (ez b) (ed2 b) Wp (eW1 b) (eW2 b) (lo1 :: elo b) (hl :: ehi b) Y' ylast (edet b) (edlast b) (edres b) Gm)
    else
      let dr := (D1 land 3)%uint63 in
      if negb (edet b) ||| (edres b =? dr)%uint63 then
        Some (mkEnt (ec b) ra rb (ez b) (ed2 b) Wp (eW1 b) (eW2 b) (lo1 :: elo b) (hl :: ehi b) Y' ylast true (max_ (edlast b) (ylast + D1)%uint63) dr Gm)
      else None
  else None.
Definition pull_line (sg : bool) (e_ Wq r' yfx : int) (x : Line) : option Line :=
  let t' := lt x in
  let f := ((t' * (Wq - r')) >> 30)%uint63 in
  let vv := if sg then (lv x + f + 9 + e_ * Wq)%uint63 else (lv x + f + e_ * Wq)%uint63 in
  let sb := if sg then yfx else (yfx + 8)%uint63 in
  if (sb <=? vv)%uint63 &&& ((vv - sb) <? 4611686018427387904)%uint63 then
    Some (mkLine ((t' + e_ * TONE) >> 2)%uint63 (vv - sb)%uint63)
  else None.
Fixpoint pulls (sg : bool) (e_ Wq r' yfx : int) (l acc : list Line) : option (list Line) :=
  match l with
  | [] => Some acc
  | x :: t =>
    match pull_line sg e_ Wq r' yfx x with
    | Some y => pulls sg e_ Wq r' yfx t (y :: acc)
    | None => None
    end
  end.
Definition absv (u : int) : int := if (VOFF <=? u)%uint63 then (u - VOFF)%uint63 else (VOFF - u)%uint63.
Fixpoint maxv (l : list Line) (m : int) : int :=
  match l with [] => m | x :: t => maxv t (max_ m (absv (lv x))) end.
Definition absorb (b ch : Ent) (dl : bool) : option Ent :=
  let y := eY b in
  let ra := era b in let rb := erb b in
  let kind := if dl then 0%uint63 else kind_of ra rb in
  let e_ := if dl then 3%uint63 else 1%uint63 in
  let K2 := if dl then 6%uint63 else if (kind =? 1)%uint63 then 10%uint63 else 14%uint63 in
  let ra1 := ra_next ra rb kind in let rb1 := rb_next ra rb kind in
  let Wp := eW b in let Wq := (Wp >> 2)%uint63 in
  let r' := eW ch in
  let yfx := (y << 28)%uint63 in
  let Y' := (y + eY ch)%uint63 in
  if (ec ch =? ec b + K2)%uint63 &&& (era ch =? ra_next ra1 rb1 0)%uint63 &&& (erb ch =? rb_next ra1 rb1 0)%uint63
     &&& (ez ch =? ez b)%uint63 &&& (ed2 ch =? ed2 b)%uint63 &&& (dl ||| ((rb land 1) =? 1)%uint63)
     &&& (r' =? eW1 ch)%uint63 &&& (r' <=? Wq)%uint63 &&& ((Wq - r') <? 4294967296)%uint63 &&& (Y' <? 1073741824)%uint63 &&& (16 <=? eW2 ch)%uint63 then
    let lo0 := if dl then [mkLine (3 * Q1)%uint63 (((3 * Wp + 3) >> 2) + VOFF - yfx + 8)%uint63]
               else [mkLine Q1 (((Wp + 3) >> 2) + VOFF - yfx + 8)%uint63; mkLine 0%uint63 (VOFF + 16)%uint63] in
    let hi0 := if dl then [] else [mkLine (2 * Q1)%uint63 ((Wp >> 1) + VOFF - ((y + elast ch) << 28) - 8)%uint63] in
    match pulls true e_ Wq r' yfx (elo ch) (lo0 ++ elo b), pulls false e_ Wq r' yfx (ehi ch) (hi0 ++ ehi b) with
    | Some lo, Some hi =>
      let vm := maxv (elo ch) (maxv (ehi ch) 0%uint63) in
      let gneed := (ONE * (y + 64) + vm + r' + eW2 ch)%uint63 in
      let Gm := max_ (max_ (eGm b) gneed) ((eGm ch >> 2) + 2)%uint63 in
      let dlast1 := (y + edlast ch)%uint63 in
      if (gneed <? 2305843009213693952)%uint63 &&& (Gm <? 2305843009213693952)%uint63 &&& (dlast1 <? 2147483648)%uint63
         &&& (negb (edet ch) ||| negb (edet b) ||| (edres b =? edres ch)%uint63) then
        Some (mkEnt (ec b) ra rb (ez b) (ed2 b) Wp
                (max_ (eW1 b) (4 * eW1 ch)%uint63) (min_ (eW2 b) (4 * eW2 ch - 64)%uint63) lo hi
                Y' (y + elast ch)%uint63 (edet b ||| edet ch)
                (if edet ch then max_ (edlast b) dlast1 else edlast b) (if edet ch then edres ch else edres b) Gm)
      else None
    | _, _ => None
    end
  else None.
Definition st_b (e K a b : Z) : Z := 4 * b - e * (a + b) - K.
Definition st_a (e K K2 a b : Z) : Z := a + b + K2 - st_b e K a b.
Definition lo_at1 (Wp W1 : int) (x : Line) : int := (lv x - ((lt x * (Wp - W1)) >> 30))%uint63.
Definition lo_at2 (Wp W2 : int) (x : Line) : int := (lv x + ((lt x * (W2 - Wp)) >> 30) + 1)%uint63.
Definition hi_at1 (Wp W1 : int) (x : Line) : int := (lv x - ((lt x * (Wp - W1)) >> 30) - 1)%uint63.
Definition hi_at2 (Wp W2 : int) (x : Line) : int := (lv x + ((lt x * (W2 - Wp)) >> 30))%uint63.
Record L3v := mkL3 { kt : int; k1 : int; k2 : int }.
Fixpoint lo_dom (a1 a2 : int) (acc : list L3v) : bool :=
  match acc with [] => false | k :: t => ((a1 <=? k1 k)%uint63 &&& (a2 <=? k2 k)%uint63) ||| lo_dom a1 a2 t end.
Fixpoint lo_drop (a1 a2 : int) (acc : list L3v) : list L3v :=
  match acc with [] => [] | k :: t => if (k1 k <=? a1)%uint63 &&& (k2 k <=? a2)%uint63 then lo_drop a1 a2 t else k :: lo_drop a1 a2 t end.
Fixpoint lo_keep (Wp W1 W2 : int) (raw : list Line) (acc : list L3v) : list L3v :=
  match raw with
  | [] => acc
  | x :: t =>
    let a1 := (lo_at1 Wp W1 x + 2)%uint63 in let a2 := (lo_at2 Wp W2 x + 2)%uint63 in
    if lo_dom a1 a2 acc then lo_keep Wp W1 W2 t acc
    else lo_keep Wp W1 W2 t (mkL3 (lt x) a1 a2 :: lo_drop a1 a2 acc)
  end.
Fixpoint hi_dom (a1 a2 : int) (acc : list L3v) : bool :=
  match acc with [] => false | k :: t => ((k1 k <=? a1)%uint63 &&& (k2 k <=? a2)%uint63) ||| hi_dom a1 a2 t end.
Fixpoint hi_drop (a1 a2 : int) (acc : list L3v) : list L3v :=
  match acc with [] => [] | k :: t => if (a1 <=? k1 k)%uint63 &&& (a2 <=? k2 k)%uint63 then hi_drop a1 a2 t else k :: hi_drop a1 a2 t end.
Fixpoint hi_keep (Wp W1 W2 : int) (raw : list Line) (acc : list L3v) : list L3v :=
  match raw with
  | [] => acc
  | x :: t =>
    let a1 := (hi_at1 Wp W1 x - 2)%uint63 in let a2 := (hi_at2 Wp W2 x - 2)%uint63 in
    if hi_dom a1 a2 acc then hi_keep Wp W1 W2 t acc
    else hi_keep Wp W1 W2 t (mkL3 (lt x) a1 a2 :: hi_drop a1 a2 acc)
  end.
Fixpoint finL (k : list L3v) : list Line := match k with [] => [] | y :: t => mkLine (kt y) (k1 y) :: finL t end.
Definition line_okb (x : Line) : bool := (lt x <=? TONE)%uint63 &&& (lv x <? 4611686018427387904)%uint63.
Definition dom_lo_b (r W1 W2 : int) (k x : Line) : bool :=
  let f1 := ((lt x * (r - W1)) >> 30)%uint63 in
  let f2 := ((lt x * (W2 - r)) >> 30)%uint63 in
  let fk := ((lt k * (W2 - W1)) >> 30)%uint63 in
  (lv x <=? lv k + f1)%uint63 &&& (lv x + f2 + 1 <=? lv k + fk)%uint63.
Definition dom_hi_b (r W1 W2 : int) (k x : Line) : bool :=
  let f1 := ((lt x * (r - W1)) >> 30)%uint63 in
  let f2 := ((lt x * (W2 - r)) >> 30)%uint63 in
  let fk := ((lt k * (W2 - W1)) >> 30)%uint63 in
  (lv k + f1 + 1 <=? lv x)%uint63 &&& (lv k + fk + 1 <=? lv x + f2)%uint63.
Definition safe_line (x:Line) := (lv x - 1073741827 <? 4611686017353646075)%uint63.
Definition KF : nat := 6.
Fixpoint finish_try (f : nat) (b : Ent) (W W1 W2 : int) : option Ent :=
  match f with O => None | S f =>
    let Wp := eW b in
    let kl := lo_keep Wp W1 W2 (elo b) [] in let ku := hi_keep Wp W1 W2 (ehi b) [] in
    if (Nat.leb (List.length kl) KF) &&& (Nat.leb (List.length ku) KF) then
      let lo := finL kl in let hi := finL ku in
      if forallb safe_line (elo b) &&& forallb safe_line (ehi b) then
        Some (mkEnt (ec b) (era b) (erb b) (ez b) (ed2 b) W1 W1 W2 lo hi
               (eY b) (elast b) (edet b) (edlast b) (edres b) (eGm b))
      else None
    else finish_try f b W (W - ((W - W1) >> 1))%uint63 (W + ((W2 - W) >> 1))%uint63
  end.
Definition finish_w (b : Ent) (W : int) : option Ent :=
  let W1 := max_ (eW1 b) (if (1073741824 <=? W)%uint63 then (W - 1073741824)%uint63 else 0%uint63) in
  let W2 := min_ (eW2 b) (W + 1073741824)%uint63 in
  if (W1 <=? W)%uint63 &&& (W <=? W2)%uint63 &&& (W =? eW b)%uint63 &&& (W <=? 1152921504606846976)%uint63 then finish_try 4 b W W1 W2 else None.
Record Ctx := mkCtx { xc : int; xra : int; xrb : int }.
Inductive Tr := TL | TN (kc klo khi : int) (e : Ent) (l r : Tr).
Record Mem := mkMem { mt : array Tr; mn : int }.
Definition TSIZE : int := 1048576.
Definition TMASK : int := 1048575.
Definition LIMIT : int := 500000.
Definition mem0 (_ : int) : Mem := mkMem (PArray.make TSIZE TL) 0.
Definition octave (W : int) : int := (63 - head0 W)%uint63.
Definition wcell (W : int) : int := (W >> (let e := octave W in if (e <? 50)%uint63 then 28%uint63 else (28 - (e - 50))%uint63))%uint63.
Definition slot (v : Env) (x : Ctx) (W : int) : int :=
  ((((xc x * 2654435761 + xra x * 40503 + xrb x * 1000003 + octave W * 16777619 + vz v * 131 + vd2 v * 2147483659 + wcell W * 1000000007) * 1400714819323198485) >> 40) land TMASK)%uint63.
Definition keyok (v : Env) (x : Ctx) (e : Ent) : bool :=
  (ec e =? xc x)%uint63 &&& (era e =? xra x)%uint63 &&& (erb e =? xrb x)%uint63 &&& (ez e =? vz v)%uint63 &&& (ed2 e =? vd2 v)%uint63.
Fixpoint lo_ok (l : list Line) (dW beta : int) : bool :=
  match l with [] => true | x :: t => (lv x + ((lt x * dW) >> 30) + 2 <=? beta + VOFF)%uint63 &&& lo_ok t dW beta end.
Fixpoint hi_ok (l : list Line) (dW beta : int) : bool :=
  match l with [] => true | x :: t => (beta + VOFF + 1 <=? lv x + ((lt x * dW) >> 30))%uint63 &&& hi_ok t dW beta end.
Definition in_region (e : Ent) (beta W : int) : bool :=
  (eW1 e <=? W)%uint63 &&& (W <=? eW2 e)%uint63 &&& (let dW := (W - eW1 e)%uint63 in lo_ok (elo e) dW beta &&& hi_ok (ehi e) dW beta).
Fixpoint look (t : Tr) (v : Env) (x : Ctx) (beta W : int) : option Ent :=
  match t with
  | TL => None
  | TN k klo khi e l r =>
    if (beta <? klo)%uint63 then look l v x beta W
    else if (khi <? beta)%uint63 then look r v x beta W
    else if keyok v x e &&& in_region e beta W then Some e
    else if (beta <? k)%uint63 then look l v x beta W else look r v x beta W
  end.
Fixpoint ins (t : Tr) (k klo khi : int) (e : Ent) : Tr :=
  match t with
  | TL => TN k klo khi e TL TL
  | TN k' a b e' l r => if (k <? k')%uint63 then TN k' a b e' (ins l k klo khi e) r else TN k' a b e' l (ins r k klo khi e)
  end.
Fixpoint maxlo (l : list Line) (dW m : int) : int :=
  match l with [] => m | x :: t => maxlo t dW (let u := (lv x + ((lt x * dW) >> 30))%uint63 in if (m <? u)%uint63 then u else m) end.
Fixpoint minhi (l : list Line) (dW m : int) : int :=
  match l with [] => m | x :: t => minhi t dW (let u := (lv x + ((lt x * dW) >> 30))%uint63 in if (u <? m)%uint63 then u else m) end.
Definition bld0 (v : Env) (x : Ctx) (W : int) : Ent :=
  mkEnt (xc x) (xra x) (xrb x) (vz v) (vd2 v) W (if (2147483648 <=? W)%uint63 then (W - 2147483648)%uint63 else 0%uint63) (W + 2147483648)%uint63
        [] [] 0 0 false 0 4 0.
Definition finish (b : Ent) (beta W : int) : option Ent :=
  match finish_w b W with
  | Some e => if in_region e beta W then Some e else None
  | None => None
  end.
Definition WMIN : int := 274877906944.
Definition Lfuel : nat := 64.
Fixpoint sec_go (rec : Mem -> Ctx -> int -> int -> Mem * option Ent) (v : Env) (x11 x00 : Ctx) (beta W w4 w2 w34 : int)
    (g : nat) (m : Mem) (b : Ent) : Mem * option Ent :=
  match g with
  | O => (m, None)
  | S g' =>
    let pos := (beta + (eY b << 28))%uint63 in
    if (W + 64 <=? pos)%uint63 then (m, Some b)
    else if (W <=? pos + 64)%uint63 then (m, None)
    else if (pos + 64 <? w4)%uint63 then
      match stop_rounds b v false beta with
      | Some b2 => sec_go rec v x11 x00 beta W w4 w2 w34 g' m b2
      | None => (m, None)
      end
    else if (pos <? w4 + 64)%uint63 then (m, None)
    else if (pos + 64 <? w2)%uint63 then
      let '(m1, och) := rec m x11 (pos - w4)%uint63 w4 in
      match och with
      | None => (m1, None)
      | Some ch =>
        match absorb b ch false with
        | Some b2 => sec_go rec v x11 x00 beta W w4 w2 w34 g' m1 b2
        | None => (m1, None)
        end
      end
    else if (pos <? w2 + 64)%uint63 then (m, None)
    else if (pos + 64 <? w34)%uint63 then
      match stop_rounds b v true beta with
      | Some b2 => sec_go rec v x11 x00 beta W w4 w2 w34 g' m b2
      | None => (m, None)
      end
    else if (pos <? w34 + 64)%uint63 then (m, None)
    else
      let '(m1, och) := rec m x00 (pos - w34)%uint63 w4 in
      match och with
      | None => (m1, None)
      | Some ch =>
        match absorb b ch true with
        | Some b2 => sec_go rec v x11 x00 beta W w4 w2 w34 g' m1 b2
        | None => (m1, None)
        end
      end
  end.
Definition sec_loop (rec : Mem -> Ctx -> int -> int -> Mem * option Ent) (v : Env) (x : Ctx) (beta W : int) (g : nat) (m : Mem) (b : Ent) : Mem * option Ent :=
  let ra := xra x in let rb := xrb x in let c := xc x in
  let w4 := (W >> 2)%uint63 in
  let kind := kind_of ra rb in
  let ra1 := ra_next ra rb kind in let rb1 := rb_next ra rb kind in
  let c1 := (c + kcost kind)%uint63 in
  let ra0 := ra_next ra rb 0 in let rb0 := rb_next ra rb 0 in
  sec_go rec v (mkCtx (c1 + 3)%uint63 (ra_next ra1 rb1 0) (rb_next ra1 rb1 0)) (mkCtx (c + 6)%uint63 (ra_next ra0 rb0 0) (rb_next ra0 rb0 0))
    beta W w4 (W >> 1)%uint63 (3 * w4)%uint63 g m b.
Fixpoint bn (f : nat) (m : Mem) (v : Env) (x : Ctx) (beta W : int) : Mem * option Ent :=
  match f with
  | O => (m, None)
  | S f' =>
    if (beta <? 32)%uint63 ||| (W <? 8192)%uint63 ||| (1152921504606846976 <? W)%uint63 ||| (1099511627776 <=? xc x)%uint63 then (m, None) else
    let memo := (WMIN <=? W)%uint63 in
    let s := if memo then slot v x W else 0%uint63 in
    match (if memo then look (PArray.get (mt m) s) v x beta W else None) with
    | Some e => (m, Some e)
    | None =>
      let '(m1, ob) := sec_loop (fun m' x' b' W' => bn f' m' v x' b' W') v x beta W Lfuel m (bld0 v x W) in
      match ob with
      | None => (m1, None)
      | Some b =>
        match finish b beta W with
        | None => (m1, None)
        | Some e =>
          if memo then
            let dW := (W - eW1 e)%uint63 in
            let klo := (maxlo (elo e) dW 0 - VOFF)%uint63 in
            let khi := (minhi (ehi e) dW 4611686018427387903 - VOFF)%uint63 in
            let m2 := if (LIMIT <=? mn m1)%uint63 then mem0 0%uint63 else m1 in
            (mkMem (PArray.set (mt m2) s (ins (PArray.get (mt m2) s) ((klo + khi) >> 1)%uint63 klo khi e)) (mn m2 + 1)%uint63, Some e)
          else (m1, Some e)
        end
      end
    end
  end.
Record Lv := mkLv { la : W; lb : W; lg : W; lbase : W; lthr : W; lc : W }.
Definition lv_fits (L : Lv) : bool := fits (la L) &&& fits (lb L) &&& fits (lg L) &&& fits (lbase L) &&& fits (lthr L) &&& fits (lc L).
Definition eval (L : Lv) (B : W) : option (W * W) :=
  let y := sub B (lbase L) in
  match mul_nn (sub (lg L) (wc 1)) y, mul_nn (lg L) y with
  | Some p, Some q =>
    let a := sub (la L) p in let b := add (lb L) q in
    if fits p &&& fits q &&& fits a &&& fits b &&& leb (lthr L) a then Some (a, b) else None
  | _, _ => None
  end.
Definition childD (L : Lv) (a b B : W) : Lv :=
  mkLv (add (add a a) (wc 6)) (sub (sub b a) (wc 3)) (sub (add (lg L) (lg L)) (wc 1)) B
       (if eqb (lg L) (wc 1) then wc 0 else add (add (lthr L) (lthr L)) (wc 6)) (add (lc L) (wc 3)).
Definition childU (L : Lv) (a b B : W) : Lv :=
  mkLv (add (sub a b) (wc 11)) (sub (add b b) (wc 4)) (add (lg L) (lg L)) B (wc 12) (add (lc L) (wc 7)).
Definition childV (L : Lv) (a b B : W) : Lv :=
  mkLv (add (sub a b) (wc 19)) (sub (add b b) (wc 8)) (add (lg L) (lg L)) B (wc 20) (add (lc L) (wc 11)).
Record Term := mkT { tL : Lv; tna : int; tok : bool }.
Definition tD (t : Term) : W := if (tna t =? 6)%uint63 then add (lc (tL t)) (wc 7) else sub (lc (tL t)) (wc 2).
Definition term_of (L : Lv) : Term :=
  mkT L (if (low2 (sub (la L) (lb L)) =? 2)%uint63 then 6%uint63 else 22%uint63) true.
Definition noterm : Term := mkT (mkLv (wc 0) (wc 0) (wc 1) (wc 0) (wc 0) (wc 0)) 0%uint63 false.
Definition rebase (L : Lv) (a b B : W) : Lv := mkLv a b (lg L) B (lthr L) (lc L).
Definition maxq (a b g thr D : W) : W :=
  let gap := sub (add a (wc 2)) b in let m := sub (add g g) (wc 1) in let h := sub g (wc 1) in
  match mul_nn m D with
  | None => wc 0
  | Some md =>
    let q0 := if ltb gap md then wc 0 else adiv gap md in
    match mul_nn md q0, mul_nn D q0 with
    | Some p, Some yq =>
      match mul_nn h yq with
      | Some hy =>
        if fits p &&& fits hy &&& fits q0 &&& fits yq &&& leb (wc 0) q0 &&& leb p gap &&& leb (add (lthr (mkLv a b g a thr a)) hy) a then q0 else wc 0
      | None => wc 0
      end
    | _, _ => wc 0
    end
  end.
Record St := mkSt { sz : int; sB : W; sstat : int; sha : W; sd6 : Term; sd22 : Term; sm : Mem; sY : W }.
Definition set_stat (s : St) (k : int) : St := mkSt (sz s) (sB s) k (sha s) (sd6 s) (sd22 s) (sm s) (sY s).
Definition set_B (s : St) (B : W) (k : int) : St := mkSt (sz s) B k (sha s) (sd6 s) (sd22 s) (sm s) (sY s).
Definition set_hop (s : St) (z : int) (B : W) (k : int) : St := mkSt z B k (sha s) (sd6 s) (sd22 s) (sm s) (sY s).
Definition set_mem (s : St) (m : Mem) : St := mkSt (sz s) (sB s) (sstat s) (sha s) (sd6 s) (sd22 s) m (sY s).
Definition pick (B Y D q : W) : option (W * W) :=
  let T := add q (wc 1) in
  match mul_nn D T with
  | Some y =>
    if fits T &&& fits y &&& fits (add B y) &&& leb (add B y) Y then Some (T, y)
    else
      let T2 := adiv (sub Y B) D in
      match mul_nn D T2 with
      | Some y2 => if fits T2 &&& fits y2 &&& fits (add B y2) &&& leb (wc 1) T2 &&& leb T2 T &&& leb (add B y2) Y then Some (T2, y2) else None
      | None => None
      end
  | None => None
  end.
Definition root (z : int) (B : W) : Lv := mkLv (wc z) B (wc 1) B (wc 0) (wc z).
Fixpoint walk (f : nat) (L : Lv) : Term :=
  match f with
  | O => noterm
  | S f =>
    match eval L (lbase L) with
    | None => noterm
    | Some (a, b) =>
      if ltb (add a (wc 3)) b then
        let c := childD L a b (lbase L) in
        if lv_fits c then walk f c else noterm
      else if ltb b (wc 5) ||| negb (lv_fits (rebase L a b (lbase L))) ||| eqb (add a (wc 3)) b then noterm
      else if ((low2 b) land 1 =? 1)%uint63 then
        if eqb (add a (wc 1)) b ||| negb (leb (add b (wc 1)) a) ||| negb (eqb (lg L) (wc 1) ||| leb (lthr L) (add b (wc 1))) then noterm
        else
          let isu := (low2 (add (sub a b) (wc 5)) =? 2)%uint63 in
          let c := if isu then childU L a b (lbase L) else childV L a b (lbase L) in
          if lv_fits c then walk f c else noterm
      else
        let L' := rebase L a b (lbase L) in
        if fits (add (lc L) (wc 7)) &&& fits (sub (lc L) (wc 2)) &&& (ltb b (add a (wc 3))) then term_of L' else noterm
    end
  end.
Definition det_of (s : St) (z : int) : Term := if (z =? 6)%uint63 then sd6 s else sd22 s.
Definition put_det (s : St) (z : int) (t : Term) : St :=
  if (z =? 6)%uint63 then mkSt (sz s) (sB s) (sstat s) (sha s) t (sd22 s) (sm s) (sY s)
  else mkSt (sz s) (sB s) (sstat s) (sha s) (sd6 s) t (sm s) (sY s).
Definition Wfuel : nat := Nat.pow 2 12.
Definition det_usable (t : Term) (B1 : W) : option (W * W) :=
  if tok t &&& leb (lbase (tL t)) B1 &&& (low2 (lbase (tL t)) =? low2 B1)%uint63 then
    match eval (tL t) B1 with
    | Some (a, b) => if ltb b (add a (wc 3)) then Some (a, b) else None
    | None => None
    end
  else None.
Definition get_det (s : St) (z : int) (B1 : W) : St * Term * option (W * W) :=
  let t := det_of s z in
  match det_usable t B1 with
  | Some ab => (s, t, Some ab)
  | None =>
    let t2 := walk Wfuel (root z B1) in
    let s2 := put_det s z t2 in
    (s2, t2, det_usable t2 B1)
  end.
Definition do_stop (s : St) (L : Lv) : St :=
  let t := term_of L in
  let z := sz s in let B := sB s in let Y := sY s in
  let D1 := tD t in let B1 := add B D1 in let z1 := tna t in
  let a := la L in let b := lb L in let g := lg L in let thr := lthr L in
  if negb (fits B1) ||| negb (leb (wc 1) D1) then set_stat s 4 else
  if (z1 =? z)%uint63 &&& (low2 D1 =? 0)%uint63 then
    match pick B Y D1 (maxq a b g thr D1) with
    | Some (T, yT) =>
      let Bn := add B yT in
      set_B s Bn (if eqb Bn Y then 1%uint63 else 0%uint63)
    | None => set_hop s z1 B1 2
    end
  else
    let '(s0, d, oab) := get_det s z1 B1 in
    match oab with
    | Some (ad, bd) =>
      let Dt := add D1 (tD d) in
      if (tna d =? z)%uint63 &&& (low2 Dt =? 0)%uint63 &&& fits Dt &&& leb (wc 1) Dt then
        let q1 := maxq a b g thr Dt in
        let q2 := maxq ad bd (lg (tL d)) (lthr (tL d)) Dt in
        match pick B Y Dt (if ltb q1 q2 then q1 else q2) with
        | Some (T, yT) =>
          let Bn := add B yT in
          set_B s0 Bn (if eqb Bn Y then 1%uint63 else 0%uint63)
        | None => set_hop s0 z1 B1 2
        end
      else set_hop s0 z1 B1 2
    | None => set_hop s0 z1 B1 2
    end.
Definition blen (x : int) : int := (63 - head0 x)%uint63.
Definition fxdiv (x g : W) : int :=

  let gh := hi g in let gl := lo g in
  let s := if (gh =? 0)%uint63 then 0%uint63 else blen gh in
  let gt := if (gh =? 0)%uint63 then (gl >> 1)%uint63 else ((gh << (62 - s)) + (gl >> (1 + s)))%uint63 in

  let xh := hi x in let xl := lo x in
  let e := (1 + s)%uint63 in
  if (e <=? 28)%uint63 then
    let k := (28 - e)%uint63 in
    let l := (xl << k)%uint63 in
    let h := ((xh << k) + (xl >> (63 - k)))%uint63 in
    if (h <? gt)%uint63 then fst (diveucl_21 h l gt) else 0%uint63
  else
    let k := (e - 28)%uint63 in
    let l := ((xl >> k) + (xh << (63 - k)))%uint63 in
    let h := (xh >> k)%uint63 in
    if (h <? gt)%uint63 then fst (diveucl_21 h l gt) else 0%uint63.
Definition env_of (s : St) : Env * Term :=
  let z := sz s in
  let t := if (z =? 22)%uint63 then sd6 s else sd22 s in
  if tok t &&& (tna t =? z)%uint63 &&& leb (lbase (tL t)) (sB s) &&& (hi (tD t) =? 0)%uint63 then (mkEnv z true (lo (tD t)), t)
  else (mkEnv z false 0%uint63, t).
Definition TONEW : W := wc 268435456.
Definition bfuel : nat := 64.
Definition reg_exact (e : Ent) (bl bh wl wh : int) : bool :=
  (eW e =? eW1 e)%uint63 &&& (eW1 e <=? wl)%uint63 &&& (wl <=? wh)%uint63 &&& (wh <=? eW2 e)%uint63 &&
  lo_ok (elo e) (wh - eW1 e)%uint63 bl &&& hi_ok (ehi e) (wl - eW1 e)%uint63 bh.
Definition try_block (c : Lv) (s : St) : Mem * option St :=
  let B := sB s in let b := lb c in let a := la c in let g := lg c in let m := sm s in
  if negb (leb (wc 281474976710656) g) ||| negb (eqb (lbase c) B) ||| negb (((low2 b) land 1 =? 1)%uint63)
     ||| negb ((hi (lc c) =? 0)%uint63) then (m, None) else
  let S := add a b in
  if negb (leb (wc 0) b) ||| negb (leb S (mkW 8589934592 0)) ||| negb (leb (wc 0) S) ||| negb (leb b S) ||| negb (leb (wc 1) g) ||| negb (lv_fits c) then (m, None) else
  let w := fxdiv S g in let bt := fxdiv b g in
  if (288230376151711744 <=? w)%uint63 ||| (w <? 1099511627776)%uint63 ||| (bt <? 64)%uint63 ||| (1152921504606846976 <=? bt)%uint63 then (m, None) else
  let wl := (w - 2)%uint63 in let wh := (w + 2)%uint63 in let bl := (bt - 2)%uint63 in let bh := (bt + 2)%uint63 in
  let S28 := mulk 268435456 S in let b28 := mulk 268435456 b in
  match mul_nn (wc wl) g, mul_nn (wc wh) g, mul_nn (wc bl) g, mul_nn (wc bh) g with
  | Some p1, Some p2, Some p3, Some p4 =>
    if leb p1 S28 &&& leb S28 p2 &&& leb p3 b28 &&& leb b28 p4 then
      let '(v, t) := env_of s in
      let x := mkCtx (lo (lc c)) (low2 a) (low2 b) in
      let '(m1, oe) := bn bfuel m v x bt w in
      match oe with
      | None => (m1, None)
      | Some e =>
        let last := wc (elast e) in
        let Bn := add B (wc (eY e)) in
        if keyok v x e &&& negb (eY e =? 0)%uint63 &&& reg_exact e bl bh wl wh &&& leb (wc (eGm e)) g &&& fits Bn &&& leb Bn (sY s) &&& fits (add B (wc (edlast e))) then
          match mul_nn (sub g (wc 1)) last with
          | Some h =>
            if leb (add (lthr c) h) a &&& fits h &&& fits (add (lthr c) h) then
              let dok := negb (edet e) ||
                 (vhas v &&& (low2 (add (sub B (lbase (tL t))) (wc (edres e))) =? 0)%uint63 &&
                  match eval (tL t) (add B (wc (edlast e))) with
                  | Some (ad, bd) => ltb bd (add ad (wc 3))
                  | None => false
                  end) in
              if dok then (m1, Some (mkSt (sz s) Bn (if eqb Bn (sY s) then 1%uint63 else 0%uint63) (sha s) (sd6 s) (sd22 s) m1 (sY s))) else (m1, None)
            else (m1, None)
          | None => (m1, None)
          end
        else (m1, None)
      end
    else (m, None)
  | _, _, _, _ => (m, None)
  end.
Fixpoint zsweep (f : nat) (a b : Z) : option (Z * Z) :=
  match f with
  | O => None
  | S f =>
    match aStep a b with
    | None => None
    | Some (a1, b1, _) => if (a1 =? 6) ||| (a1 =? 22) then Some (a1, b1) else zsweep f a1 b1
    end
  end.
Definition w_of_z (z : Z) : W := mkW (of_Z (z / P63)) (of_Z (z mod P63)).
Definition slow_sweep (s : St) : St :=
  match zsweep Wfuel (phi (sz s)) (val (sB s)) with
  | Some (a1, b1) =>
    let B1 := w_of_z b1 in
    if (val B1 =? b1) &&& fits B1 then set_hop s (of_Z a1) B1 2 else set_stat s 4
  | None => set_stat s 4
  end.
Fixpoint node (f : nat) (L : Lv) (s : St) : St :=
  match f with
  | O => set_stat s 2
  | S f =>
    let run_child := fun (c : Lv) (s : St) =>
      if lv_fits c then
        let '(m, os) := try_block c s in
        match os with
        | Some s1 => s1
        | None => node f c (set_mem s m)
        end
      else slow_sweep s in
    match eval L (sB s) with
    | None => s
    | Some (a, b) =>
      let B := sB s in
      let a3 := add a (wc 3) in
      if ltb a3 b then
        let s1 := run_child (childD L a b B) s in
        if (sstat s1 =? 0)%uint63 then node f L s1 else s1
      else if eqb a3 b then mkSt (sz s) B 3 a (sd6 s) (sd22 s) (sm s) (sY s)
      else if ltb b (wc 5) then slow_sweep s
      else if ((low2 b) land 1 =? 1)%uint63 then
        if eqb (add a (wc 1)) b ||| negb (leb (add b (wc 1)) a) ||| negb (eqb (lg L) (wc 1) ||| leb (lthr L) (add b (wc 1))) then slow_sweep s
        else
          let isu := (low2 (add (sub a b) (wc 5)) =? 2)%uint63 in
          let s1 := run_child (if isu then childU L a b B else childV L a b B) s in
          if (sstat s1 =? 0)%uint63 then node f L s1 else s1
      else
        let L' := rebase L a b B in
        if lv_fits L' &&& fits (add (lc L) (wc 7)) &&& fits (sub (lc L) (wc 2)) then
          let s1 := do_stop s L' in
          if (sstat s1 =? 0)%uint63 then node f L s1 else s1
        else slow_sweep s
    end
  end.
Definition Nfuel : nat := Nat.pow 2 12.
Fixpoint top (f : nat) (s : St) : St :=
  match f with
  | O => s
  | S f =>
    let s1 := node Nfuel (root (sz s) (sB s)) (set_stat s 0) in
    if (sstat s1 =? 2)%uint63 then
      if leb (sY s1) (sB s1) then s1 else top f s1
    else s1
  end.
Definition start (z : int) (B Y : W) : St := mkSt z B 0 (wc 0) noterm noterm (mem0 0%uint63) Y.
Definition Tfuel : nat := Nat.pow 2 16.
Fixpoint top2 (f : nat) (s : St) : St :=
  match f with
  | O => s
  | S f =>
    let s1 := top Tfuel s in
    if (sstat s1 =? 2)%uint63 &&& ltb (sB s1) (sY s1) then top2 f s1 else s1
  end.
Definition run (z : int) (B Y : W) : St := top2 Tfuel (start z B Y).
Definition run_seg (z : int) (B : W) (z1 : int) (Y : W) : bool :=
  let s := run z B Y in (sz s =? z1)%uint63 &&& eqb (sB s) Y.
Definition zw (x : Z) : W := w_of_z x.
Definition result (s : St) := (phi (sstat s), phi (sz s), val (sB s), val (sha s), phi (mn (sm s))).
Definition good (z : int) (B : W) : bool := ((z =? 6)%uint63 ||| (z =? 22)%uint63) &&& fits B.
Definition run_halt (z : int) (B Y : W) : bool := (sstat (run z B Y) =? 3)%uint63.
Definition run_halt_at (z : int) (B Y a : W) : bool :=
  let s := run z B Y in (sstat s =? 3)%uint63 &&& eqb (sha s) a.
