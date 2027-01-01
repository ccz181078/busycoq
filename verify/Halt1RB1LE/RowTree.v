(** Rows of counters read many letters at once: the program.

    A number is a binary tree whose leaves hold 32 bits, low half first; [Em] is zero of any size.  A tree of depth [d] has [32 * 2^d] bits.
    Halves cost nothing, so the only work is xor and one shift, [fn]. *)
From Coq Require Import Uint63 PArray Bool.
Open Scope uint63_scope.

Inductive T := Em | Lf (x : int) | Nd (a b : T).

Definition mask := 4294967295.
Definition lo t := match t with Nd a _ => a | _ => Em end.
Definition hi t := match t with Nd _ b => b | _ => Em end.
Definition lf t := match t with Lf x => x | _ => 0 end.
Definition nd a b := match a, b with Em, Em => Em | _, _ => Nd a b end.

Fixpoint tx (d : nat) (a b : T) : T :=
  match a, b with
  | Em, _ => b
  | _, Em => a
  | _, _ => match d with
    | Datatypes.O => Lf (lf a lxor lf b)
    | S d => Nd (tx d (lo a) (lo b)) (tx d (hi a) (hi b))
    end
  end.

(** The high half of [(b + 2^sz a) * 2^s], xor [x]; [s <= sz]. *)
Fixpoint fn (d : nat) (sz : int) (a b : T) (s : int) (x : T) : T :=
  match a, b with
  | Em, Em => x
  | _, _ => match d with
    | Datatypes.O => Lf (((lf a << s) land mask) lxor (lf b >> (32 - s)) lxor lf x)
    | S d => let h := sz >> 1 in
      if s <=? h then nd (fn d h (lo a) (hi b) s (lo x)) (fn d h (hi a) (lo a) s (hi x))
      else nd (fn d h (hi b) (lo b) (s - h) (lo x)) (fn d h (lo a) (hi b) (s - h) (hi x))
    end
  end.

(** ** At most 32 letters *)
Inductive RI := ri (out A B E Z : int).

Definition one (c Q inp : int) : RI :=
  if c =? 0 then ri 0 0 0 0 0 else
  let l := inp land 1 in let o := l lxor Q in ri o (1 - o) (1 - l) (1 - o) (1 - l).

Definition step (h : int) (f : int -> int -> int -> int -> RI) (c Q v inp : int) : RI :=
  let M := (1 << h) - 1 in
  let q := (Q land M) lxor (Q >> h) in
  if c <=? h then f c q v inp else
  let '(ri o1 A1 B1 E1 Z1) := f h q v (inp land M) in
  let v1 := v + E1 - Z1 in
  let t := (Q << E1) lxor A1 lxor (B1 << (v1 land (2 * h - 1))) in
  let '(ri o2 A2 B2 E2 Z2) := f (c - h) ((t lxor (t >> (2 * h))) land M) v1 (inp >> h) in
  ri (o1 lxor (o2 << h)) ((A1 << E2) lxor A2 lxor (A2 << h)) ((B1 << Z2) lxor B2 lxor (B2 << h)) (E1 + E2) (Z1 + Z2).

Definition s8 := step 4 (step 2 (step 1 (fun c Q _ inp => one c Q inp))).

Definition pack '(ri o A B E Z) := o + A * 256 + B * 65536 + E * 16777216 + Z * 268435456.
Definition unpack t := ri (t land 255) ((t >> 8) land 255) ((t >> 16) land 255) ((t >> 24) land 15) (t >> 28).

Fixpoint lg2 (f : nat) (x : int) : int := match f with Datatypes.O => 0 | S f => if x <=? 1 then 0 else 1 + lg2 f (x >> 1) end.
Definition entry (i : int) := let r := i land 511 in let c := lg2 9 r in
  pack (s8 c (i >> 12) ((i >> 9) land 7) (r - (1 << c))).
Fixpoint fill (d : nat) (i : int) (a : array int) : array int :=
  match d with Datatypes.O => a.[i <- entry i] | S d => fill d (2 * i + 1) (fill d (2 * i) a) end.
Definition tab := fill 20 0 (make 1048576 0).

Definition u8 (tab : array int) (c Q v inp : int) : RI := unpack tab.[(Q << 12) + ((v land 7) << 9) + (1 << c) + inp].
Definition u32 tab := step 16 (step 8 (u8 tab)).

(** ** [32 * 2^d] letters *)
Inductive RT := rt (out A B : T) (E Z : int).

Fixpoint inat (n : nat) : int := match n with Datatypes.O => 0 | S n => 1 + inat n end.

Section Tab.
Variable tab : array int.

Fixpoint big (d : nat) (sz : int) (c : int) (Q : T) (v : int) (inp : T) : RT :=
  match d with
  | Datatypes.O => let '(ri o A B E Z) := u32 tab c (lf Q) v (lf inp) in rt (Lf o) (Lf A) (Lf B) E Z
  | S d => let h := sz >> 1 in
    let Q0 := lo Q in let Q1 := hi Q in
    let q := tx d Q0 Q1 in
    if c <=? h then let '(rt o A B E Z) := big d h c q v (lo inp) in rt (nd o Em) (nd A Em) (nd B Em) E Z else
    let '(rt o1 A1 B1 E1 Z1) := big d h h q v (lo inp) in
    let v1 := v + E1 - Z1 in
    let w := v1 land (sz - 1) in
    let N1 := fn d h Q0 Q1 E1 A1 in
    let N2 := if w <=? h then fn d h B1 Em w N1 else fn d h Em B1 (w - h) N1 in
    let '(rt o2 A2 B2 E2 Z2) := big d h (c - h) N2 v1 (hi inp) in
    rt (nd o1 o2) (nd (fn d h A1 Em E2 A2) (fn d h Em A1 E2 A2)) (nd (fn d h B1 Em Z2 B2) (fn d h Em B1 Z2 B2)) (E1 + E2) (Z1 + Z2)
  end.

(** ** Division by [1 + x^m] *)
(** [m] bits is the size of a tree [k] levels down; [u]: the sum of dividend and quotient, one piece higher. *)
Fixpoint dv (j k : nat) (t u : T) : T * T :=
  match t, u with Em, Em => (Em, Em) | _, _ =>
  match k with
  | Datatypes.O => (u, tx j t u)
  | S k => let '(b, u) := dv j k (hi t) u in let '(a, u) := dv j k (lo t) u in (nd a b, u)
  end end.

(** The same for [m < 32]. *)
Definition und (m y : int) : int :=
  let y := y lxor (y >> m) in let y := y lxor (y >> (2 * m)) in let y := y lxor (y >> (4 * m)) in
  let y := y lxor (y >> (8 * m)) in y lxor (y >> (16 * m)).
Fixpoint ds (m : int) (d : nat) (t : T) (u : int) : T * int :=
  match t with
  | Em => if u =? 0 then (Em, 0) else
    match d with
    | Datatypes.O => let y := und m ((u << (32 - m)) land mask) in (Lf y, y)
    | S d => let '(b, u) := ds m d Em u in let '(a, u) := ds m d Em u in (nd a b, u)
    end
  | _ => match d with
    | Datatypes.O => let y := und m ((lf t >> m) lxor ((u << (32 - m)) land mask)) in (Lf y, lf t lxor y)
    | S d => let '(b, u) := ds m d (hi t) u in let '(a, u) := ds m d (lo t) u in (nd a b, u)
    end
  end.

Definition bit c i := (c >> i) land 1 =? 1.

(** By [(1 + x^(32 * 2^j))] for the bits [5 + j] of [c], [j <= d]; the tree has depth [d + k]. *)
Fixpoint dvs (d k : nat) (i c : int) (t : T) : T :=
  let t := if bit c i then fst (dv d k t Em) else t in
  match d with Datatypes.O => t | S d => dvs d (S k) (i - 1) c t end.
Fixpoint dss (f : nat) (m : int) (d : nat) (c : int) (t : T) : T :=
  match f with Datatypes.O => t | S f =>
  dss f (2 * m) d (c >> 1) (if c land 1 =? 1 then fst (ds m d t 0) else t) end.

(** ** A row reads a block *)
Fixpoint dep (f : nat) (sz n : int) : nat := match f with Datatypes.O => Datatypes.O | S f => if n <=? sz then Datatypes.O else S (dep f (2 * sz) n) end.
Fixpoint up (k : nat) (t : T) := match k with Datatypes.O => t | S k => nd (up k t) Em end.
Fixpoint down (k : nat) (t : T) := match k with Datatypes.O => t | S k => down k (lo t) end.
Fixpoint foldt (d k : nat) (t : T) : T := match k with Datatypes.O => t | S k => foldt d k (tx (k + d) (lo t) (hi t)) end.
Fixpoint setx (d k : nat) (sz : int) (t : T) (o : int) (y : T) : T :=
  match k with
  | Datatypes.O => tx d t y
  | S k => let h := sz >> 1 in
    if o <? h then nd (setx d k h (lo t) o y) (hi t) else nd (lo t) (setx d k h (hi t) (o - h) y)
  end.

Record row := mkrow { rn : int; rd : nat; rP : T }.   (* the size, the depth of the tree, the polynomial *)

(** [c <= sz] letters, [sz = 32 * 2^d]. *)
Definition block (d : nat) (sz : int) (c : int) (r : row) (inp : T) : T * row :=
  let '(mkrow n D P) := r in
  let k := (D - d)%nat in let D := (k + d)%nat in
  let P := up (D - rd r) P in
  let '(rt o A B E Z) := big d sz c (foldt d k P) n inp in
  let n' := n + E - Z in
  let D' := dep 50 32 n' in
  let k' := Nat.max k (D' - d) in let F := (k' + d)%nat in
  let P := up (F - D) P in
  let sF := 32 << (inat F) in
  let S1 := nd (fn F sF P Em E (up k' A)) (fn F sF Em P E Em) in
  let r := n' land (sz - 1) in
  let S2 := setx d (S k') (2 * sF) S1 n' (fn d sz B Em r Em) in
  let S3 := if r =? 0 then S2 else setx d (S k') (2 * sF) S2 (n' + sz) (fn d sz Em B r Em) in
  let Q := dss 5 1 (S F) c (dvs d (S k') (5 + (inat d)) c S3) in
  (o, mkrow n' D' (down (S F - D') Q)).

Fixpoint go (e : nat) (k : nat) (sz : int) (len : int) (r : row) (inp : T) : T * row :=
  match k with
  | Datatypes.O => block e sz len r inp
  | S k => let h := sz >> 1 in
    if len <=? h then let '(o, r) := go e k h len r (lo inp) in (nd o Em, r) else
    let '(a, r) := go e k h h r (lo inp) in
    let '(b, r) := go e k h (len - h) r (hi inp) in (nd a b, r)
  end.

(** [d] is the depth of [inp]. *)
Definition read (d : nat) (len : int) (r : row) (inp : T) : T * row :=
  if (rn r =? 0) || (len =? 0) then (inp, r) else
  let e := Nat.min d (rd r) in go e (d - e) (32 << (inat d)) len r inp.
End Tab.
