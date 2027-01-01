(** Whole rounds of 1RB1LE_0RC0RA_0RD1RF_1LD1LA_0LA0LE_0LB---, many letters at a time: the program.  A chain is a list of rows of counters
    (RowTree.v) and irregular elements (El.v).  Whatever does not fit gives [None]. *)
From Coq Require Import NArith ZArith Uint63 PArray List Bool PrimString. Import ListNotations.
From Halt1RB1LE Require Import El RowTree.
Open Scope uint63_scope.
Notation "'let*' p := a 'in' b" := (match a with Some p => b | None => None end) (at level 200, p pattern, b at level 200).
Notation "'guard' a 'in' b" := (if a then b else None) (at level 200).

(** * Rows and words of letters: size, depth, tree *)
Definition big := 8796093022208.
Definition dp n := dep 50 32 n.
Definition refit (d D : nat) (t : T) := if Nat.leb D d then up (d - D) t else down (D - d) t.
Definition norw n D t := let d := dp n in mkrow n d (refit d D t).
Definition ofi n x := norw n 1 (Nd (Lf (x land mask)) (Lf (x >> 32))).
Definition toi (r : row) := let t := refit 1 (rd r) (rP r) in lf (lo t) lxor (lf (hi t) << 32).
Definition r0 := mkrow 0 0 Em.
Definition cat a b := if rn a =? 0 then Some b else if rn b =? 0 then Some a else
  guard (rn a <=? big) in guard (rn b <=? big) in let n := rn a + rn b in let D := dp n in
  Some (mkrow n D (fn D (32 << inat D) (refit D (rd a) (rP a)) Em (rn b) (refit D (rd b) (rP b)))).
Fixpoint lowb (d : nat) (sz : int) (t : T) (s : int) : T := match t with Em => Em | _ => match d with
  | O => if 32 <=? s then t else Lf (lf t land ((1 << s) - 1))
  | S d => let h := sz >> 1 in if s <=? h then nd (lowb d h (lo t) s) Em else nd (lo t) (lowb d h (hi t) (s - h)) end end.
Fixpoint zer t := match t with Em => true | Lf x => x =? 0 | Nd a b => if zer a then zer b else false end.
Definition l2 (x : int) : int :=
  let f k '(x, r) := if (1 << k) <=? x then (x >> k, r + k) else (x, r) in snd (f 1 (f 2 (f 4 (f 8 (f 16 (f 32 (x, 0))))))).
Fixpoint tl2 (d : nat) (sz : int) (t : T) : int := match d with O => l2 (lf t) | S d => let h := sz >> 1 in
  if zer (hi t) then tl2 d h (lo t) else h + tl2 d h (hi t) end.
Definition lowr D t s := norw s D (lowb D (32 << inat D) t s).
Definition shrr n D t s := norw (n - s) D (fn D (32 << inat D) Em t ((32 << inat D) - s) Em).
(** The front of a row with size at least [want], and the rest. *)
Fixpoint odd0 (d : nat) (t : T) : bool := match d with O => lf t land 1 =? 1 | S d => odd0 d (lo t) end.
Fixpoint isone (d : nat) (t : T) : bool := match d with O => lf t =? 1 | S d => if zer (hi t) then isone d (lo t) else false end.
Definition cut (g : row) (want : int) : row * row := let '(mkrow n D P) := g in
  if n <=? want + 64 then (g, r0) else let z := 32 << inat D in let s := tl2 D z (lowb D z P (n - want + 1)) in
  if if s <? n then if n <=? big then s <=? z else false else false then let a := shrr n D P s in if odd0 (rd a) (rP a) then (a, lowr D P s) else (g, r0) else (g, r0).
(** The first counter and the rest. *)
Definition pop (g : row) : option (int * row) := let '(mkrow n D P) := g in let z := 32 << inat D in let s := tl2 D z P in
  guard (n <=? big) in guard (s <? n) in guard (s <=? z) in let a := shrr n D P s in guard (isone (rd a) (rP a)) in Some (n - 1 - s, lowr D P s).
Definition iN (x : int) : N := Z.to_N (to_Z x).
Definition Ni (n : N) : int := of_Z (Z.of_N n).
Fixpoint unrow (f : nat) (r : row) : option (list N) := match f with O => None | S f => if rn r =? 0 then Some [] else
  let* (k, r) := pop r in let* l := unrow f r in Some (iN k :: l) end.

(** * Lists of letters *)
Fixpoint parse (u : list bool) : option (list bool) := match u with [] => Some []
  | false :: false :: false :: false :: t => let* l := parse t in Some (false :: l)
  | true :: false :: true :: false :: true :: false :: true :: true :: t => let* l := parse t in Some (true :: l)
  | _ => None end.
Fixpoint vl (l : list bool) : int := match l with [] => 0 | b :: l => (if b then 1 else 0) + (vl l << 1) end.
Fixpoint tol (n : nat) (x : int) : list bool := match n with O => [] | S n => (x land 1 =? 1) :: tol n (x >> 1) end.
Fixpoint tree (d : nat) (l : list bool) : T := match d with O => Lf (vl (firstn 32 l)) | S d =>
  let k := Nat.mul 32 (Nat.pow 2 d) in nd (tree d l) (tree d (skipn k l)) end.
Definition word l := let m := N.of_nat (List.length l) in if N.leb m 4096 then let n := Ni m in Some (mkrow n (dp n) (tree (dp n) l)) else None.
Fixpoint lst (d : nat) (t : T) : list bool := match d with O => tol 32 (lf t) | S d => lst d (lo t) ++ lst d (hi t) end.
Definition letters w := firstn (N.to_nat (iN (rn w))) (lst (rd w) (rP w)).

(** * Counters among elements *)
Definition isC (x : el) : option N := match x with mkel (F a) d [true] false => let k := (a / 3)%N in
  if N.eqb a (3 * k) then if Z.eqb d (-2 - 2 * Z.of_N k) then Some k else None else None | _ => None end.
Fixpoint front (l : list el) : list N * list el := match l with [] => ([], []) | x :: t => match isC x with
  | Some k => let '(a, b) := front t in (k :: a, b) | None => ([], l) end end.
Fixpoint back (l : list el) : list el * list N := match l with [] => ([], []) | x :: t => let '(m, k) := back t in
  match m, isC x with [], Some j => ([], j :: k) | _, _ => (x :: m, k) end end.
Fixpoint sizeN (l : list N) : N := match l with [] => 0 | a :: l => a + 1 + sizeN l end.
Fixpoint polN (l : list N) : N := match l with [] => 0 | _ :: l => N.lxor (2 ^ sizeN l) (polN l) end.
Definition one1 (k : N) : option row := if N.leb k 4398046511104 then let n := Ni (k + 1) in Some (mkrow n (dp n) (up (dp n) (Lf 1))) else None.
Fixpoint ofL (l : list N) : option row := match l with [] => Some r0 | k :: l => let* r := ofL l in let* a := one1 k in cat a r end.

(** * The table: what an irregular element does with at most three letters *)
Inductive ent := Un | No | Ent (m o xn xp d yn yp : int).
Record Tb := mkT { cnt : int; ids : array (list (list el * int)); xsof : array (list el); memo : array ent; app : array int }.
Definition newT (_ : unit) := mkT 0 (PArray.make 65536 []) (PArray.make 65536 []) (PArray.make 1048576 Un) (PArray.make 1048576 0).
Definition eqe (x y : el) : bool := let '(mkel e d p a) := x in let '(mkel e' d' p' a') := y in
  if match e, e' with F n, F m => N.eqb n m | Op n, Op m => N.eqb n m | _, _ => false end then if Z.eqb d d' then if Bool.eqb a a' then
    (fix go p q := match p, q with [], [] => true | x :: p, y :: q => if Bool.eqb x y then go p q else false | _, _ => false end) p p' else false else false else false.
Fixpoint eqs (a b : list el) : bool := match a, b with [], [] => true | x :: a, y :: b => if eqe x y then eqs a b else false | _, _ => false end.
Definition key (x : el) : int := let '(mkel e d p al) := x in
  (match e with F n => Ni n | Op n => Ni n + 1125899906842624 end) + (of_Z d << 20) + ((vl (true :: p) + (if al then 8 else 0)) << 52).
Fixpoint hsh (l : list el) (h : int) := match l with [] => (h >> 40) land 65535 | x :: l => hsh l ((h lxor key x) * 6364136223846793005 + 12345) end.
Fixpoint look (l : list (list el * int)) x := match l with [] => 0 | (y, i) :: l => if eqs x y then i else look l x end.
Definition intern (T : Tb) (x : list el) : option (int * Tb) := match x with [] => Some (0, T) | _ => let h := hsh x 1 in let '(mkT c J X M A) := T in let b := J.[h] in
  let i := look b x in if i =? 0 then guard (c <? 65000) in let c := c + 1 in Some (c, mkT c J.[h <- (x, c) :: b] X.[c <- x] M A) else Some (i, T) end.
Definition entry (F : nat) (T : Tb) (d c l : int) : option (ent * Tb) := match feedC F (xsof T).[d] (text (tol (N.to_nat (iN c)) l)) with None => Some (No, T) | Some (o, ys) =>
  match parse o with None => Some (No, T) | Some w => let m := N.of_nat (List.length w) in if N.ltb 8 m then Some (No, T) else
  let '(a, r) := front ys in let '(b, y) := back r in let sa := sizeN a in let sy := sizeN y in if N.leb sa 47 then if N.leb sy 47 then
  let* (i, T) := intern T b in Some (Ent (Ni m) (vl w) (Ni sa) (Ni (polN a)) i (Ni sy) (Ni (polN y)), T) else Some (No, T) else Some (No, T) end end.
Definition slot d c l := d * 16 + (1 << c) + l.
Definition ask F T d c l := let i := slot d c l in match (memo T).[i] with Un => let* (e, mkT c J X M A) := entry F T d c l in Some (e, mkT c J X M.[i <- e] A) | e => Some (e, T) end.
(** One counter more. *)
Definition more T d (k : int) := let x := (xsof T).[d] ++ [ctr (iN k)] in if 15 <? k then intern T x else let i := d * 16 + k in let r := (app T).[i] in
  if r =? 0 then let* (r, mkT c J X M A) := intern T x in Some (r, mkT c J X M A.[i <- r]) else Some (r, T).

(** * Small rows *)
Definition div8 (c S : int) : int :=
  let S := if c land 8 =? 0 then S else let y := S lxor (S >> 8) in let y := y lxor (y >> 16) in y lxor (y >> 32) in
  let S := if c land 4 =? 0 then S else let y := S lxor (S >> 4) in let y := y lxor (y >> 8) in let y := y lxor (y >> 16) in y lxor (y >> 32) in
  let S := if c land 2 =? 0 then S else let y := S lxor (S >> 2) in let y := y lxor (y >> 4) in let y := y lxor (y >> 8) in let y := y lxor (y >> 16) in y lxor (y >> 32) in
  if c land 1 =? 0 then S else let y := S lxor (S >> 1) in let y := y lxor (y >> 2) in let y := y lxor (y >> 4) in let y := y lxor (y >> 8) in let y := y lxor (y >> 16) in y lxor (y >> 32).

(** At most 64 letters, [x] and then [x2].  [X] has read all of them; then come the small row [x], the elements [d], the small row [y], and [Y],
    which has not read the letters [p]; [out]: what is written. *)
Record L := mkL { lX : row; xn : int; xp : int; ld : int; yn : int; yp : int; pl : int; p : int; lY : row; out : row; len : int; x : int; x2 : int }.
Section Run. Variable tab : array int. Variable F : nat.
Definition rdw (r w : row) : option (row * row) := guard (rn r <=? big) in guard (rn w <=? big) in
  let '(o, r') := read tab (rd w) (rn w) r (rP w) in Some (mkrow (rn w) (rd w) o, r').
Inductive smo := sm (o n P : int).
Definition small (c n P l : int) : smo := if n =? 0 then sm l 0 0 else
  let q := P lxor (P >> 32) in let q := q lxor (q >> 16) in let q := (q lxor (q >> 8)) land 255 in
  let '(ri o A B E Z) := u8 tab c q n l in let n' := n + E - Z in sm o n' (div8 c ((P << E) lxor A lxor (B << n')) >> c).
Definition flush s := let '(mkL X xn xp d yn yp pl p Y out len x x2) := s in if pl =? 0 then Some s else
  let* (o, Y) := rdw Y (ofi pl p) in let* out := cat o out in Some (mkL X xn xp d yn yp 0 0 Y out len x x2).
Definition spillY s := let* (mkL X xn xp d yn yp pl p Y out len x x2) := flush s in let* Y := cat (ofi yn yp) Y in Some (mkL X xn xp d 0 0 pl p Y out len x x2).
Definition spillX s := let '(mkL X xn xp d yn yp pl p Y out len x x2) := s in if xn =? 0 then Some s else
  let* (mkrow _ _ o, r) := rdw (ofi xn xp) (mkrow len 1 (Nd (Lf x) (Lf x2))) in let* X := cat X r in Some (mkL X 0 0 d yn yp pl p Y out len (lf (lo o)) (lf (hi o))).
Definition addX s n q := if n =? 0 then Some s else let '(mkL X xn xp d yn yp pl p Y out len x x2) := s in
  if n + xn <=? 47 then Some (mkL X (n + xn) ((xp << n) lxor q) d yn yp pl p Y out len x x2) else
  let* (mkL X _ _ d yn yp pl p Y out len x x2) := spillX s in Some (mkL X n q d yn yp pl p Y out len x x2).
Definition addY s n q := if n =? 0 then Some s else let '(mkL X xn xp d yn yp pl p Y out len x x2) := s in
  if n + yn <=? 47 then Some (mkL X xn xp d (n + yn) ((q << yn) lxor yp) pl p Y out len x x2) else
  let* (mkL X xn xp d _ _ pl p Y out len x x2) := spillY s in Some (mkL X xn xp d n q pl p Y out len x x2).
(** The next counter joins [d]. *)
Definition take T s := let '(mkL X xn xp d yn yp pl p Y out len x x2) := s in
  if negb (yn =? 0) then let t := l2 yp in guard (t <? yn) in guard (yp >> t =? 1) in let* (d, T) := more T d (yn - 1 - t) in Some (T, mkL X xn xp d t (yp lxor (1 << t)) pl p Y out len x x2) else
  let* (mkL X xn xp d yn yp pl p Y out len x x2) := flush s in
  if rn Y =? 0 then None else let '(a, b) := cut Y 32 in
  if rn a <=? 47 then let P := toi a in let t := l2 P in guard (t <? rn a) in guard (P >> t =? 1) in let* (d, T) := more T d (rn a - 1 - t) in Some (T, mkL X xn xp d t (P lxor (1 << t)) pl p b out len x x2)
  else let* (k, Y) := pop Y in let* (d, T) := more T d k in Some (T, mkL X xn xp d yn yp pl p Y out len x x2).
Definition fit s := let* s := if 47 <? xn s then spillX s else Some s in if 47 <? yn s then spillY s else Some s.
Definition adv c x x2 := (((x >> c) lxor (x2 << (32 - c))) land mask, x2 >> c).
Definition eat s c un uP (e : ent) := match e with
  | Ent m o exn exp d' eyn eyp => let '(mkL X xn xp d yn yp pl p Y out len x x2) := s in guard (pl <=? 48) in let '(sm wo wn wP) := small m yn yp o in
    let '(x, x2) := adv c x x2 in let s := mkL X un uP d' wn wP (pl + m) (p lxor (wo << pl)) Y out (len - c) x x2 in
    let* s := if 48 <? pl + m then flush s else Some s in let* s := addX s exn exp in addY s eyn eyp
  | _ => None end.
Fixpoint loop (f : nat) (T : Tb) (s : L) : option (Tb * row * row * int * row) := match f with O => None | S f =>
  if len s =? 0 then let* (mkL X xn xp d yn yp pl p Y out len x x2) := spillY s in let* X := cat X (ofi xn xp) in Some (T, out, X, d, Y) else
  if ld s =? 0 then let* s := spillX s in let* (mkL X xn xp d yn yp pl p Y out len x x2) := spillY s in
    let* (o, Y) := rdw Y (mkrow len 1 (Nd (Lf x) (Lf x2))) in let* o := cat o out in let* X := cat X Y in Some (T, o, X, 0, r0)
  else let* s := fit s in let c := if len s <? 3 then len s else 3 in
  let '(sm uo un uP) := small c (xn s) (xp s) (x s land ((1 << c) - 1)) in let* (e, T) := ask F T (ld s) c uo in match e with
  | Ent _ _ _ _ _ _ _ => let* s := eat s c un uP e in loop f T s
  | _ => let* (T, s) := take T s in loop f T s end end.
(** The halves of more than 64 letters. *)
Definition halves (w : row) : option (row * row) := let '(mkrow n D t) := w in match D with O => None | S d =>
  let h := 32 << inat d in guard (h <? n) in Some (mkrow h d (lo t), norw (n - h) d (hi t)) end.
Definition leaf T d Y (w : row) := let t := refit 1 (rd w) (rP w) in loop F T (mkL r0 0 0 d 0 0 0 0 Y r0 (rn w) (lf (lo t)) (lf (hi t))).
Fixpoint dfct (f : nat) (T : Tb) (d : int) (Y : row) (w : row) : option (Tb * row * row * int * row) := match f with O => None | S f =>
  if rn w <=? 64 then leaf T d Y w else let* (w1, w2) := halves w in let '(g, r) := cut Y (2 * rn w + 64) in
  let* (T, o1, X, d, Y1) := dfct f T d g w1 in let* (b, X) := rdw X w2 in let* (T, o2, X2, d, Y2) := dfct f T d Y1 b in
  let* o := cat o2 o1 in let* (q, r) := rdw r o in let* X := cat X X2 in let* Y := cat Y2 r in Some (T, q, X, d, Y) end.

(** * Chains; [acc] is backwards *)
Inductive it := Rw (r : row) | Df (d : int).
Definition addR c r := if rn r =? 0 then Some c else match c with Rw q :: t => let* q := cat q r in Some (Rw q :: t) | _ => Some (Rw r :: c) end.
Definition addD c d := if d =? 0 then c else Df d :: c.
Definition put3 acc X d Y := let* acc := addR acc X in addR (addD acc d) Y.
Fixpoint chain (T : Tb) (c acc : list it) (w : row) : option (Tb * list it * row) := match c with
  | [] => Some (T, rev acc, w)
  | Rw r :: c => let* (o, r) := rdw r w in let* acc := addR acc r in chain T c acc o
  | Df d :: Rw r :: c => let* (T, o, X, d, Y) := dfct 64 T d r w in let* acc := put3 acc X d Y in chain T c acc o
  | Df d :: c => let* (T, o, X, d, Y) := dfct 64 T d r0 w in let* acc := put3 acc X d Y in chain T c acc o end.
Fixpoint group (T : Tb) (l cur : list el) (run : list N) (nr : int) (acc : list it) : option (Tb * list it) := match l with
  | [] => let* (d, T) := intern T (rev cur) in let* r := ofL (rev run) in let* acc := addR (addD acc d) r in Some (T, acc)
  | x :: t => match isC x with Some k => group T t cur (k :: run) (nr + 1) acc | None =>
    if match cur with [] => true | _ => 16 <=? nr end then let* (d, T) := intern T (rev cur) in let* r := ofL (rev run) in let* acc := addR (addD acc d) r in group T t [x] [] 0 acc
    else group T t (x :: (map ctr run ++ cur)) [] 0 acc end end.
(** [xs] and as much of the row behind it as it takes until letters leave it. *)
Fixpoint wide (n : nat) (xs : list el) (r : row) (want : int) (u : list bool) : option (list bool * list el * row) := match n with O => None | S n =>
  let '(g, r') := cut r want in let* ks := unrow F g in let* (o, ys) := feedC F (xs ++ map ctr ks) u in
  if rn r' =? 0 then Some (o, ys, r0) else match parse o with Some l => let* w := word l in let* (a, r') := rdw r' w in Some (text (letters a), ys, r')
  | None => wide n xs r (4 * want) u end end.
Definition wide1 T xs r u acc := let* (o, ys, r) := wide 40 xs r (8 * Ni (N.of_nat (List.length u)) + 200) u in
  let* (T, acc) := group T ys [] [] 0 acc in let* acc := addR acc r in Some (T, acc, o).
Fixpoint raw (T : Tb) (c acc : list it) (u : list bool) : option (Tb * list it * list bool) := match c with
  | [] => Some (T, rev acc, u)
  | Rw r :: c => match parse u with
    | Some l => let* w := word l in let* (a, r) := rdw r w in let* acc := addR acc r in raw T c acc (text (letters a))
    | None => let* (T, acc, o) := wide1 T [] r u acc in raw T c acc o end
  | Df d :: Rw r :: c => let* (T, acc, o) := wide1 T (xsof T).[d] r u acc in raw T c acc o
  | Df d :: c => let* (T, acc, o) := wide1 T (xsof T).[d] r0 u acc in raw T c acc o end.

(** * A round as a stream: pieces of the word come in, pieces go out *)
Inductive Sg := Reg (w : row) | Raw (u : list bool).
Record St := mkS { sT : Tb; sc : list it; cap : int; calm : int }.
Definition out1 s (T : Tb) c n := if cap s <? 2 * n then if 1 <=? calm s then mkS T c (2 * cap s) 0 else mkS T c (cap s) (calm s + 1) else mkS T c (cap s) (calm s).
Fixpoint runL (f : nat) (s : St) (w : row) : option (St * list Sg) := match f with O => None | S f =>
  match sc s with [] => Some (s, [Reg w]) | _ => let n := rn w in
  let split s := let* (a, b) := halves w in let* (s, o) := runL f s a in let* (s, o') := runL f s b in Some (s, o ++ o') in
  if if 64 <? n then cap s <? n else false then split s else match chain (sT s) (sc s) [] w with
  | Some (T, c, o) => Some (out1 s T c n, [Reg o])
  | None => if 64 <? n then split (mkS (sT s) (sc s) (n >> 1) 0) else let* (T, c, o) := raw (sT s) (sc s) [] (text (letters w)) in Some (mkS T c 64 0, [Raw o]) end end end.
Fixpoint runR (f : nat) (s : St) (u : list bool) : option (St * list Sg) := match u with [] => Some (s, []) | _ => match f with O => None | S f =>
  match sc s with [] => Some (s, [Raw u]) | _ => let* (T, c, o) := raw (sT s) (sc s) [] (firstn 64 u) in
  let* (s, o') := runR f (mkS T c (cap s) (calm s)) (skipn 64 u) in Some (s, Raw o :: o') end end end.
(** A table that has become large is thrown away. *)
Fixpoint again X (T : Tb) (c : list it) : option (Tb * list it) := match c with [] => Some (T, []) | Rw r :: t => let* (T, t) := again X T t in Some (T, Rw r :: t)
  | Df d :: t => let* (d, T) := intern T X.[d] in let* (T, t) := again X T t in Some (T, Df d :: t) end.
Definition fresh s := if cnt (sT s) <? 16384 then Some s else let* (T, c) := again (xsof (sT s)) (newT tt) (sc s) in Some (mkS T c (cap s) (calm s)).
Fixpoint feed (s : St) (l : list Sg) : option (St * list Sg) := match l with [] => Some (s, []) | g :: l =>
  let* (s, o) := match g with Reg w => runL 200 s w | Raw u => runR F s u end in let* s := fresh s in let* (s, o') := feed s l in Some (s, o ++ o') end.
Definition start (_ : unit) := let* (d, T) := intern (newT tt) [x0] in Some (mkS T [Df d] 64 0).
End Run.
